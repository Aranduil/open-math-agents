import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1
import Mathlib
/- 根据 Liam Price 的 Planar89 改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89 -/
noncomputable section
section
open Finset Real Filter
open scoped Pointwise
abbrev qZ0:=@mul_le_mul_of_nonneg_right
abbrev qZ1:=@mul_le_mul_of_nonneg_left
abbrev qZ2:=@mem_filter
abbrev qZ3:=@mem_product
abbrev qZ4:=@filter_subset
abbrev qZ5:=@mem_image_of_mem
abbrev qZ6:=@card_le_card
abbrev qZ7:=@mem_image
abbrev qZ8:=@pow_le_pow_right₀
abbrev qZ9:=@le_of_mul_le_mul_right
abbrev qZ10:=@pow_le_pow_left₀
abbrev qZ11:=@mul_div_assoc
abbrev qZ12:=@sum_le_sum
abbrev qZ13:=@card_image_of_injective
abbrev qZ14:=@mem_offDiag
abbrev qZ15:=@card_product
abbrev qZ16:=@card_le_card_of_injOn
abbrev qZ17:=@card_eq_sum_card_fiberwise
abbrev qZ18:=@card_sdiff_add_card_eq_card
abbrev qZ19:=@sum_le_sum_of_subset_of_nonneg
abbrev qZ20:=@le_of_mul_le_mul_left
abbrev qZ21:=@div_le_iff₀
abbrev qZ22:=@card_filter_add_card_filter_not
abbrev qZ23:=@mul_assoc
abbrev qZ24:=@Finset.mem_sdiff
abbrev qZ25:=@le_div_iff₀
abbrev qZ26:=@sdiff_subset
abbrev qZ27:=@add_sub_add_right_eq_sub
abbrev qZ28:=@mul_le_mul
abbrev qZ29:=@sum_const
abbrev qZ30:=@le_self_pow₀
abbrev qZ31:=@filter_subset_filter
abbrev qZ32:=@sq_nonneg
abbrev qZ33:=@image_mono
abbrev qZ34:=@le_of_not_ge
abbrev qZ35:=@div_mul_eq_mul_div
abbrev qZ36:=@div_le_div_of_nonneg_left
abbrev qZ37:=@one_le_pow₀
abbrev qZ38:=@eq_empty_or_nonempty
abbrev qZ39:=@subset_union_left
abbrev qZ40:=@mem_powersetCard
abbrev qZ41:=@mem_powerset
abbrev qZ42:=@mul_nonneg
abbrev qZ43:=@le_add_of_nonneg_right
abbrev qZ44:=@add_le_add
abbrev qZ45:=@sum_add_distrib
abbrev qZ46:=@le_mul_of_one_le_right
abbrev qZ47:=@Finset.add_mem_add
abbrev qZ48:=@mem_union_left
abbrev qZ49:=@card_empty
abbrev qZ50:=@inter_subset_left
abbrev qZ51:=@sub_eq_zero
abbrev qZ52:=@inter_subset_right
abbrev qZ53:=@sum_nonneg
abbrev qZ54:=@image_subset_iff
abbrev qZ55:=@mem_union_right
abbrev qZ56:=@card_union_le
abbrev qZ57:=@exp_le_exp
abbrev qZ58:=@sum_mul_sq_le_sq_mul_sq
abbrev qZ59:=@mul_right_cancel₀
abbrev qZ60:=@mul_le_of_le_one_right
abbrev qZ61:=@div_eq_mul_inv
abbrev qZ62:=@eq_empty_iff_forall_notMem
abbrev qZ63:=@not_nonempty_iff_eq_empty
abbrev qZ64:=@sum_le_card_nsmul
abbrev qZ65:=@mem_insert_of_mem
abbrev qZ66:=@div_le_div_iff₀
abbrev qZ67:=@card_univ
end
section
section
open Finset
open scoped Classical
namespace E89
variable {α β:Type*} [DecidableEq β]
def comparisons (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=> f z.1=f z.2
lemma mem_comparisons {S:Finset α} {f:α→β} {z:α × α}:
  z∈comparisons S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [comparisons,qZ2,qZ3,and_assoc]
lemma comparisons_mono {S T:Finset α} (h:S⊆T) (f:α→β):
  comparisons S f⊆comparisons T f:=by
 intro z hz
 obtain ⟨hx,hy,e⟩:=mem_comparisons.mp hz
 exact mem_comparisons.mpr ⟨h hx,h hy,e⟩
lemma comparisons_fiber (S:Finset α) (f:α→β) (b:β):
  ((comparisons S f).filter fun z=> f z.1=b)=
   (S.filter (fun x=> f x=b)) ×ˢ (S.filter (fun x=> f x=b)):=by
 ext z
 simp only [qZ2,mem_comparisons,qZ3]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=> ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩=> ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma comparisons_card {S:Finset α} {f:α→β} {B:Finset β}
  (h:∀ x∈S,f x∈B):
  (comparisons S f).card=∑ b∈B,(S.filter fun x=> f x=b).card^2:=by
 rw [qZ17 (f:=fun z=> f z.1) (t:=B)
  (s:=comparisons S f) (fun z hz=> h z.1 (mem_comparisons.mp hz).1)]
 exact sum_congr rfl fun b _=> by rw [comparisons_fiber,qZ15,sq]
lemma comparisons_cs {S:Finset α} {f:α→β} {B:Finset β}
  (h:∀ x∈S,f x∈B):
  S.card^2≤B.card*(comparisons S f).card:=by
 rw [comparisons_card h,qZ17 (f:=f) (s:=S) (t:=B) h]
 exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
def energy (P:Finset X):ℕ:=(comparisons P.offDiag lengthOf).card
end Distances
end E89
end
end
section
section
open Finset
open scoped Classical ComplexConjugate
namespace E89
abbrev Seg:=ℂ × ℂ
abbrev Cmp:=Seg × Seg
def vec (p:Seg):ℂ:=p.2 - p.1
@[simp] lemma norm_vec (p:Seg):‖vec p‖=lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma vec_ne_zero {P:Finset ℂ} {p:Seg} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (qZ14.mp hp).2.2.symm
structure Motion where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace Motion
def act (g:Motion) (z:ℂ):ℂ:=g.u*z+g.v
def domain (P:Finset ℂ) (g:Motion):Finset ℂ:=
 P.filter fun z=> g.act z∈P
def k (P:Finset ℂ) (g:Motion):ℕ:=(domain P g).card
lemma mem_domain {P:Finset ℂ} {g:Motion} {z:ℂ}:
  z∈domain P g ↔ z∈P∧g.act z∈P:=qZ2
lemma k_le (P:Finset ℂ) (g:Motion):k P g≤P.card:=
 qZ6 (qZ4 ..)
lemma isometry {g:Motion} (hu:‖g.u‖=1):Isometry g.act:=by
 apply Isometry.of_dist_eq
 intro x y
 change dist (g.u*x+g.v) (g.u*y+g.v)=dist x y
 rw [dist_eq_norm,qZ27,← mul_sub,norm_mul,hu,one_mul,dist_eq_norm]
lemma eq_of_agree {g h:Motion} {x y:ℂ} (hxy:x≠y)
  (hx:g.act x=h.act x) (hy:g.act y=h.act y):g=h:=by
 have du:g.u=h.u:=by
  apply qZ59 (sub_ne_zero.mpr hxy)
  rw [mul_sub,mul_sub]
  unfold act at hx hy
  linear_combination hx - hy
 have dv:g.v=h.v:=by
  unfold act at hx
  rw [du] at hx
  exact add_left_cancel hx
 cases g
 cases h
 exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z:Cmp):Motion:=
 ⟨vec z.2/vec z.1,z.2.1 - (vec z.2/vec z.1)*z.1.1⟩
lemma first (z:Cmp):(ofPair z).act z.1.1=z.2.1:=by
 unfold act ofPair
 simp
lemma second {z:Cmp} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:=by
 have he:=div_mul_cancel₀ (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1 - vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:Cmp} (h:z∈comparisons P.offDiag lengthOf):
  ‖(ofPair z).u‖=1:=by
 obtain ⟨h₁,h₂,e⟩:=mem_comparisons.mp h
 have hp:lengthOf z.1≠0:=by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
 change ‖vec z.2/vec z.1‖=1
 rw [norm_div,norm_vec,norm_vec,← e,div_self hp]
lemma source_matches {P:Finset ℂ} {z:Cmp}
  (h:z∈comparisons P.offDiag lengthOf):
  z.1∈(domain P (ofPair z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=mem_comparisons.mp h
 obtain ⟨hx,hy,hne⟩:=qZ14.mp h₁
 obtain ⟨hx',hy',_⟩:=qZ14.mp h₂
 rw [qZ14,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma k_ge_two {P:Finset ℂ} {z:Cmp} (h:z∈comparisons P.offDiag lengthOf):
  2≤k P (ofPair z):=by
 obtain ⟨hx,hy,hne⟩:=qZ14.mp (source_matches h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
lemma source_injective {P:Finset ℂ} {E:Finset Cmp}
  (he:E⊆comparisons P.offDiag lengthOf) (g:Motion):
  Set.InjOn Prod.fst (↑(E.filter fun z=> ofPair z=g):Set Cmp):=by
 rintro z hz w hw hzw
 obtain ⟨hz,ez⟩:=qZ2.mp hz
 obtain ⟨hw,ew⟩:=qZ2.mp hw
 have hz':=vec_ne_zero (mem_comparisons.mp (he hz)).1
 have hw':=vec_ne_zero (mem_comparisons.mp (he hw)).1
 exact Prod.ext hzw (Prod.ext (by rw [← first z,← first w,ez,ew,hzw])
  (by rw [← second hz',← second hw',ez,ew,hzw]))
end Motion
end E89
end
end
section
section
open Finset
open scoped Classical
namespace E89.Motion
def matchesOf (E:Finset Seg) (g:Motion):=E.filter fun a=> g.act a.1=a.2
def pop (E:Finset Seg) (g:Motion):ℝ:=(matchesOf E g).card
def mass (P:Finset ℂ) (g:Motion):ℝ:=k P g
@[simp] lemma mem_matchesOf {E:Finset Seg} {g:Motion} {a:Seg}:
  a∈matchesOf E g ↔ a∈E∧g.act a.1=a.2:=qZ2
lemma pop_nonneg (E:Finset Seg) (g:Motion):0≤ pop E g:=Nat.cast_nonneg _
lemma mass_le (P:Finset ℂ) (g:Motion):mass P g≤(P.card:ℝ):=Nat.cast_le.mpr (k_le ..)
lemma pop_mono {E F:Finset Seg} (h:E⊆F) (g:Motion):
  pop E g≤ pop F g:=Nat.cast_le.mpr (qZ6 (qZ31 _ h))
lemma pop_full (P:Finset ℂ) (g:Motion):pop (P ×ˢ P) g=mass P g:=by
 have he:matchesOf (P ×ˢ P) g=(domain P g).image (fun x=> (x,g.act x)):=by
  ext a
  simp only [mem_matchesOf,qZ3,qZ7,mem_domain]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,qZ13 _ (fun x y h=> congrArg Prod.fst h)]
 rfl
lemma pop_le_mass {P:Finset ℂ} {E:Finset Seg} (h:E⊆P ×ˢ P) (g:Motion):
  pop E g≤ mass P g:=(pop_mono h g).trans_eq (pop_full P g)
def SparseCount (C:ℝ):Prop:=
 ∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀ (G:Finset Motion) (t N:ℝ),
  2≤t→t≤N→P.card≤N*t→E.card≤N^2→
  (∀ g∈G,‖g.u‖=1)→(∀ g∈G,t≤ pop E g)→
  (G.card:ℝ)*t^2≤C*N*E.card
lemma sparse_of_pairs (h:
  ∃ C:ℝ,1≤C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤t→t≤N→P.card≤N*t→E.card≤N^2→
  (∀ g∈G,‖g.1‖=1)→
  (∀ g∈G,t≤((E.filter fun p=> g.1*p.1+g.2=p.2).card:ℝ))→
  (G.card:ℝ)*t^2≤C*N*E.card):∃ C:ℝ,1≤C∧SparseCount C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:Motion):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [← qZ13 G inj]
 apply h P E hE _ t N ht hn hp he
 ·intro g hmem
  obtain ⟨a,ha,rfl⟩:=qZ7.mp hmem
  exact hu a ha
 intro g hmem
 obtain ⟨a,ha,rfl⟩:=qZ7.mp hmem
 exact hg a ha
end E89.Motion
end
end
section
section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace E89
def L (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def W (n:ℕ):ℝ:=Real.log (L n)
def ratio (P:Finset ℂ):ℝ:=
 (distinctDistances P:ℝ)*Real.sqrt (L P.card)/P.card
structure SF where
 K:Subfield ℂ
 [nf:NumberField K]
 stable:∀ z∈K,conj z∈K
instance (F:SF):NumberField F.K:=F.nf
structure Rlz (P:Finset ℂ) (F:SF) where
 u:ℂ
 v:ℂ
 hu:u≠0
 image:∀ z∈P,u*z+v∈F.K
end E89
end
end
section
section
open Finset
open scoped Classical
namespace E89.Motion
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1600000 in
lemma dyadic_aux (ha:0≤A) (hl:0 < l)
  (h:∀ H⊆G,∀ t,l≤t→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤A)
  (m:ℕ) (hg:∀ g∈G,l≤ f g∧f g < l*2^m):
  (∑ g∈G,f g^2)≤4*A*m∧(∑ g∈G,f g)*l≤4*A:=by
 induction m generalizing G l with
 | zero=>
  have:G=∅:=qZ62.mpr fun g h=> by
   have he:=hg g h
   simp only [pow_zero,mul_one] at he
   exact he.2.not_ge he.1
  simp [this,ha]
 | succ m ih=>
  let H:=G.filter fun g=> f g < l*2
  let J:=G.filter fun g=> ¬f g < l*2
  have hl':l≤ l*2:=by linarith
  have hn:=h H (qZ4 _ _) l le_rfl (fun g h=> (hg g (qZ2.mp h).1).1)
  have hm (g) (hh:g∈H):=(qZ2.mp hh).2.le
  have hp:=qZ64 H (fun g=> f g^2) ((l*2)^2)
   (fun g hh=> qZ10 (hl.le.trans (hg g (qZ2.mp hh).1).1) (hm g hh) 2)
  have hq:=qZ64 H f (l*2) hm
  rw [nsmul_eq_mul] at hp hq
  have hsub:J⊆G:=qZ4 ..
  obtain ⟨h₁,h₂⟩:=ih (G:=J) (l:=l*2) (hl.trans_le hl')
   (fun K hK t ht=> h _ (hK.trans hsub) t (hl'.trans ht)) (by
    intro g hj
    refine ⟨le_of_not_gt (qZ2.mp hj).2,?_⟩
    apply (hg g (hsub hj)).2.trans_eq
    rw [pow_succ]
    ring)
  have he (v:α→ℝ):∑ g∈G,v g=∑ g∈H,v g+∑ g∈J,v g:=
   (sum_filter_add_sum_filter_not ..).symm
  constructor
  ·rw [he,Nat.cast_succ]
   linarith only [hp,h₁,hn]
  ·rw [he]
   linarith only [qZ0 hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
lemma dyadic (ha:0≤A) (hl:0 < l) (hu:l≤u)
  (h:∀ H⊆G,∀ t,l≤t→t≤u→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤A)
  (hg:∀ g∈G,l≤ f g∧f g≤u):
  (∑ g∈G,f g^2)≤8*A*(1+Real.log u - Real.log l)∧
  (∑ g∈G,f g)*l≤4*A:=by
 have h₂:=Real.log_two_gt_d9
 have hu':=hl.trans_le hu
 let m:=⌊(Real.log u - Real.log l)/Real.log 2⌋₊+1
 have hlog:=Real.log_le_log hl hu
 have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):=by
  have hfloor:=Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
   div_nonneg (sub_nonneg.mpr hlog) (by linarith))
  have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):=by
   rw [qZ21 (by linarith:0 < Real.log 2)]
   nlinarith
  unfold m
  push_cast
  linarith
 have hmu:u < l*2^m:=by
  rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
   Real.log_pow]
  have he:(Real.log u-Real.log l)/Real.log 2 < (m:ℝ):=by
   unfold m
   push_cast
   exact Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by linarith:0 < Real.log 2)).mp he]
 have h' (H) (hh:H⊆G) (t) (ht:l≤t) (ht':∀ g∈H,t≤ f g):
   (H.card:ℝ)*t^2≤A:=by
  obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=dyadic_aux ha hl h' m
  (fun g hh=> ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((qZ1 hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
variable {C:ℝ} {G:Finset Motion} {P:Finset ℂ} {E:Finset Seg} {l u:ℝ}
lemma SparseCount.at_scale (hC:SparseCount C) (hE:E⊆P ×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) {t N:ℝ} (ht:2≤t) (htn:t≤N)
  (hn:(P.card:ℝ)≤N*t) (hg:∀ g∈G,t≤ pop E g):
  (G.card:ℝ)*t^2≤C*(N+Real.sqrt E.card)*E.card:=by
 have ht':0≤t:=by linarith
 have hn':=ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (qZ43 (Real.sqrt_nonneg _))) _ _ hu hg
 ·exact hn.trans (qZ0 (qZ43 (Real.sqrt_nonneg _)) ht')
 ·exact (Real.sq_sqrt (Nat.cast_nonneg E.card)).symm.le.trans
   (qZ10 (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
lemma SparseCount.band (hC:SparseCount C) (hc:0≤C) (hE:E⊆P ×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2≤ l) (hlu:l≤u)
  (hg:∀ g∈G,l≤ pop E g∧pop E g≤u):
  let D:=C*(u+P.card/l+Real.sqrt E.card)*E.card
  (∑ g∈G,pop E g^2)≤8*D*(1+Real.log u-Real.log l)∧
   (∑ g∈G,pop E g)*l≤4*D:=by
 have hl':0 < l:=by linarith
 have hu':=hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.at_scale hE (fun _ h=> hu _ (hH h)) (hl.trans ht)
  (ht'.trans (qZ43 (by positivity))) _ hG
 exact (qZ21 (hl'.trans_le ht)).mp
  ((qZ36 (Nat.cast_nonneg _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
lemma SparseCount.full_band (hC:SparseCount C) (hc:0≤C)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2≤ l) (hlu:l≤u)
  (hg:∀ g∈G,l≤ mass P g∧mass P g≤u):
  (∑ g∈G,mass P g^2)≤8*(C*P.card^3)*(1+Real.log u-Real.log l)∧
   (∑ g∈G,mass P g)*l≤4*(C*P.card^3):=by
 apply dyadic (by positivity) (by linarith:0 < l) hlu _ hg
 intro H hH t ht _ hG
 obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
 ·simp only [he,qZ49,Nat.cast_zero,zero_mul]
  positivity
 have ht':1≤t:=by linarith
 have hh:=hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
  ((hG g hg').trans (mass_le ..)) (qZ46 (Nat.cast_nonneg _) ht')
  (by rw [qZ15,Nat.cast_mul,sq]) (fun _ h=> hu _ (hH h))
  (fun g h=> (hG g h).trans_eq (pop_full P g).symm)
 rw [qZ15,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
set_option maxHeartbeats 1600000 in
lemma SparseCount.second (hC:SparseCount C) (hc:0≤C)
  (hu:∀ g∈G,‖g.u‖=1) (hg:∀ g∈G,2≤ mass P g):
  (∑ g∈G,mass P g^2)≤16*C*P.card^3*L P.card:=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty]
  by_cases h:P.card=0
  ·simp [h]
  have hl:0≤L P.card:=Real.log_nonneg (by
   have:(1:ℝ)≤P.card:=by exact_mod_cast Nat.pos_of_ne_zero h
   linarith)
  positivity
 have hn:=(hg g hg').trans (mass_le ..)
 have hn':0 < (P.card:ℝ):=by linarith
 have h:=(hC.full_band hc hu le_rfl hn (fun g h=> ⟨hg g h,mass_le ..⟩)).1
 apply h.trans
 have hh:1+Real.log P.card-Real.log 2≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ)≤P.card by linarith)]
 exact (qZ1 hh (by positivity:0≤8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end E89.Motion
end
end
section
section
open Finset
open scoped Classical ComplexConjugate
namespace E89.Spin
open Motion
variable {i:Bool} {P:Finset ℂ} {g:Motion} {x y u:ℂ} {r z:Cmp}
def twist (i:Bool) (x:ℂ):=if i then conj x else x
@[simp] lemma twist_twice (i:Bool) (x:ℂ):twist i (twist i x)=x:=by
 cases i <;> simp [twist]
@[simp] lemma twist_neg (i:Bool) (x:ℂ):twist (!i) x=conj (twist i x):=by
 cases i <;> simp [twist]
@[simp] lemma twist_norm (i:Bool) (x:ℂ):‖twist i x‖=‖x‖:=by
 cases i <;> simp [twist]
lemma twist_sub (i:Bool) (x y:ℂ):twist i (x-y)=twist i x - twist i y:=by
 cases i <;> simp [twist]
lemma twist_iso (i:Bool):Isometry (twist i):=by
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]
def reflect (i:Bool) (v:Seg):Seg:=(twist i v.1,twist i v.2)
def orient (i:Bool) (r:Cmp):Cmp:=(reflect i r.1,r.2)
def move (i:Bool) (r:Cmp):Motion:=ofPair (orient i r)
def send (i:Bool) (g:Motion) (x:ℂ):=g.act (twist i x)
def pool (i:Bool) (P:Finset ℂ):=P ∪ P.image (twist i)
def dom (i:Bool) (P:Finset ℂ) (g:Motion):=P.filter fun z=> send i g z∈P
def freq (i:Bool) (P:Finset ℂ) (g:Motion):=(dom i P g).card
abbrev All (P:Finset ℂ):=comparisons P.offDiag lengthOf
lemma orient_mem (i:Bool) (hr:r∈All P):orient i r∈All (pool i P):=by
 obtain ⟨hs,ht,he⟩:=mem_comparisons.mp hr
 obtain ⟨hx,hy,hne⟩:=qZ14.mp hs
 refine mem_comparisons.mpr ⟨qZ14.mpr ⟨qZ55 _ (qZ5 _ hx),
  qZ55 _ (qZ5 _ hy),(twist_iso i).injective.ne hne⟩,
  offDiag_mono (qZ39) ht,((twist_iso i).dist_eq ..).trans he⟩
lemma unit_move (i:Bool) (hr:r∈All P):‖(move i r).u‖=1:=
 Motion.unit (orient_mem i hr)
lemma send_fst (i:Bool) (r:Cmp):send i (move i r) r.1.1=r.2.1:=
 Motion.first (orient i r)
lemma send_snd (i:Bool) (hr:r∈All P):send i (move i r) r.1.2=r.2.2:=
 Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)
lemma fst_mem (i:Bool) (hr:r∈All P):r.1.1∈dom i P (move i r):=
 qZ2.mpr ⟨(qZ14.mp (mem_comparisons.mp hr).1).1,by
  rw [send_fst]; exact (qZ14.mp (mem_comparisons.mp hr).2.1).1⟩
lemma snd_mem (i:Bool) (hr:r∈All P):r.1.2∈dom i P (move i r):=
 qZ2.mpr ⟨(qZ14.mp (mem_comparisons.mp hr).1).2.1,by
  rw [send_snd i hr]; exact (qZ14.mp (mem_comparisons.mp hr).2.1).2.1⟩
lemma freq_two (i:Bool) (hr:r∈All P):2≤ freq i P (move i r):=
 one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(qZ14.mp (mem_comparisons.mp hr).1).2.2⟩
lemma pool_size (i:Bool) (P:Finset ℂ):(pool i P).card≤2*P.card:=
 (qZ56 ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
end E89.Spin
end
end
section
section
open Finset
open scoped Classical
namespace E89.Motion
variable {C H:ℝ} {P:Finset ℂ} {G:Finset Motion}
def Middle (P:Finset ℂ) (H:ℝ) (g:Motion):Prop:=
 ‖g.u‖=1∧H^2≤ mass P g∧mass P g≤P.card/H^2
lemma Middle.unit {g:Motion} (h:Middle P H g):‖g.u‖=1:=h.1
lemma middle_num {g:Motion} (hH:2≤ H) (h:Middle P H g):
  H≤ H^2∧H^2≤(P.card:ℝ)∧(P.card:ℝ)/H^2≤P.card/H∧
  (P.card:ℝ)/H≤P.card:=by
 have hh:H≤ H^2:=by nlinarith
 exact ⟨hh,h.2.1.trans (mass_le ..),
  qZ36 (Nat.cast_nonneg _) (by linarith) hh,
  div_le_self (Nat.cast_nonneg _) (by linarith)⟩
lemma log_scale {n:ℕ} (hn:(1:ℝ)≤n):1/2≤L n:=by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
 linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
lemma log_scale_nonneg (n:ℕ):0≤L n:=by
 by_cases hn:n=0
 ·simp [L,hn]
 exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))
set_option maxHeartbeats 1600000 in
lemma SparseCount.middle_high (hC:SparseCount C) (hc:0≤C)
  (hH:2≤ H) (hg:∀ g∈G,Middle P H g)
  {E:Finset Seg} (hE:E⊆P ×ˢ P) (he:∀ g∈G,H≤ pop E g):
  (∑ g∈G,pop E g^2)≤
   16*C*L P.card*(Real.sqrt E.card+2*(P.card/H))*E.card:=by
 have hl:=log_scale_nonneg P.card
 have hh:0 < H:=by linarith
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 obtain ⟨h₁,h₂,h₃,h₄⟩:=middle_num hH (hg _ hg')
 have hup (g) (h:g∈G):=(pop_le_mass hE g).trans ((hg _ h).2.2.trans h₃)
 have hn:=(he g hg').trans (hup g hg')
 have hu:=hh.trans_le hn
 have h:=(hC.band hc hE (fun g h=> (hg g h).unit) hH hn
  (fun g h=> ⟨he g h,hup g h⟩)).1
 have hlog:1+Real.log (P.card/H)-Real.log H≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
  linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1≤ H by linarith),
   Real.log_nonneg (show (1:ℝ)≤P.card by linarith)]
 apply h.trans
 apply (qZ1 hlog (by positivity)).trans_eq
 ring
end E89.Motion
end
end
section
section
open Finset
open scoped Classical
namespace E89.Motion
abbrev all (P:Finset ℂ):=comparisons P.offDiag lengthOf
def left (z:Cmp):=(z.1.1,z.2.1)
def right (z:Cmp):=(z.1.2,z.2.2)
variable {P:Finset ℂ} {S:Finset Cmp} {G:Finset Motion} {C H:ℝ}
lemma left_mem {z:Cmp} (h:z∈all P):
  left z∈matchesOf (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=mem_comparisons.mp h
 exact mem_matchesOf.mpr ⟨qZ3.mpr ⟨(qZ14.mp h₁).1,(qZ14.mp h₂).1⟩,first z⟩
lemma right_mem {z:Cmp} (h:z∈all P):
  right z∈matchesOf (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=mem_comparisons.mp h
 exact mem_matchesOf.mpr ⟨qZ3.mpr ⟨(qZ14.mp h₁).2.1,(qZ14.mp h₂).2.1⟩,
  second (vec_ne_zero h₁)⟩
set_option maxHeartbeats 1600000 in
lemma motion_fibers (hs:S⊆all P) (hg:∀ z∈S,ofPair z∈G)
  (E F:Motion→ Finset Seg) (he:∀ z∈S,left z∈E (ofPair z))
  (hf:∀ z∈S,right z∈F (ofPair z)):
  (S.card:ℝ)≤∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [qZ17 (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
 apply qZ12
 intro g _
 unfold pop
 rw [← Nat.cast_mul,← qZ15]
 apply Nat.cast_le.mpr
 apply qZ16 (fun z=> (left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=qZ2.mp hz
  have hz:z∈S:=hz'
  exact qZ3.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
   mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma count_motions (hs:S⊆all P):
  (S.card:ℝ)≤∑ g∈S.image ofPair,mass P g^2:=by
 have h:=motion_fibers hs (G:=S.image ofPair) (fun _ hz=> qZ5 _ hz)
  (fun _=> P ×ˢ P) (fun _=> P ×ˢ P)
  (fun _ hz=> (mem_matchesOf.mp (left_mem (hs hz))).1)
  (fun _ hz=> (mem_matchesOf.mp (right_mem (hs hz))).1)
 simpa only [pop_full,sq] using h
lemma image_scale (hs:S⊆all P) (g) (hg:g∈S.image ofPair):
  ‖g.u‖=1∧2≤ mass P g:=by
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
lemma SparseCount.energy_le (hC:SparseCount C) (hc:0≤C) (P:Finset ℂ):
  (energy P:ℝ)≤16*C*P.card^3*L P.card:=by
 have ht:=image_scale (Subset.refl (all P))
 exact (count_motions (Subset.refl (all P))).trans
  (hC.second hc (fun _ h=> (ht _ h).1) (fun _ h=> (ht _ h).2))
lemma SparseCount.cost_band (hC:SparseCount C) (hc:0≤C)
  (hs:S⊆all P) {l u:ℝ} (hl:2≤ l) (hu:l≤u)
  (hg:∀ z∈S,l≤ mass P (ofPair z)∧mass P (ofPair z)≤u):
  (S.card:ℝ)≤8*(C*P.card^3)*(1+Real.log u-Real.log l):=by
 apply (count_motions hs).trans
 apply (hC.full_band hc (fun g h=> (image_scale hs g h).1) hl hu _).1
 intro g h
 obtain ⟨z,hz,rfl⟩:=qZ7.mp h
 exact hg z hz
set_option maxHeartbeats 1600000 in
lemma SparseCount.outside (hC:SparseCount C) (hc:0≤C)
  (hH:2≤ H) (hs:S⊆all P) (hg:∀ z∈S,¬Middle P H (ofPair z)):
  (S.card:ℝ)≤64*C*P.card^3*Real.log H:=by
 have hh:0 < H:=by linarith
 have hl:=(Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hH))
 obtain he|⟨z,hz⟩:=S.eq_empty_or_nonempty
 ·have:0≤Real.log H:=by linarith
  rw [he,qZ49,Nat.cast_zero]
  positivity
 have hk (w) (hw:w∈S):2≤ mass P (ofPair w):=by
  unfold mass
  exact_mod_cast k_ge_two (hs hw)
 have hn:=(hk z hz).trans (mass_le ..)
 have hn':0 < (P.card:ℝ):=by linarith
 let B (w:Cmp):=mass P (ofPair w) < H^2
 let l:=max 2 ((P.card:ℝ)/H^2)
 have hl':2≤ l:=le_max_left ..
 have hln:l≤P.card:=max_le hn (div_le_self hn'.le (by nlinarith))
 have h1:=hC.cost_band hc ((qZ4 B S).trans hs) le_rfl
  (show 2≤ H^2 by nlinarith) (fun w h=> ⟨hk w (qZ2.mp h).1,(qZ2.mp h).2.le⟩)
 have h2:=hC.cost_band hc ((qZ4 (fun w=> ¬B w) S).trans hs) hl' hln (by
  intro w hw
  obtain ⟨hw',hb⟩:=qZ2.mp hw
  refine ⟨max_le (hk _ hw') (qZ34 fun he=> ?_),mass_le ..⟩
  exact hg w hw' ⟨unit (hs hw'),le_of_not_gt hb,he⟩)
 have h3:=Real.log_le_log (show 0 < (P.card:ℝ)/H^2 by positivity)
  (show (P.card:ℝ)/H^2≤ l from le_max_right ..)
 rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
 rw [Real.log_pow] at h1
 push_cast at h1 h3
 rw [← qZ22 (s:=S) B,Nat.cast_add]
 apply (qZ44 h1 h2).trans
 have h4:(1+2*Real.log H-Real.log 2)+(1+Real.log P.card-Real.log l)≤8*Real.log H:=
  by linarith [Real.log_two_gt_d9]
 linarith only [qZ1 h4 (by positivity:0≤8*(C*P.card^3))]
end E89.Motion
end
end
section
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace E89
lemma L_pos {n:ℕ} (hn:1≤n):0 < L n:=by
 apply Real.log_pos
 have:1≤(n:ℝ):=by exact_mod_cast hn
 linarith
lemma L_mono {n m:ℕ} (hn:1≤n) (h:n≤ m):L n≤L m:=by
 unfold L
 apply Real.log_le_log (by positivity)
 gcongr
lemma tendsto_L:Tendsto L atTop atTop:=
 Real.tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
lemma tendsto_W:Tendsto W atTop atTop:=
 Real.tendsto_log_atTop.comp tendsto_L
end E89
end
end
section
section
open Finset
open scoped Classical
namespace E89.Motion
variable {A B P:Finset ℂ} {G:Finset Motion} {C:ℝ}
def cross (A B:Finset ℂ):Finset Cmp:=
 (A.offDiag ×ˢ B.offDiag).filter fun z=> lengthOf z.1=lengthOf z.2
lemma mem_cross {z:Cmp}:
  z∈cross A B ↔ z.1∈A.offDiag∧z.2∈B.offDiag∧lengthOf z.1=lengthOf z.2:=by
 simp [cross,and_assoc]
lemma cross_cs (A B:Finset ℂ):
  (cross A B).card^2≤energy A*energy B:=by
 let S:=distanceSet A ∪ distanceSet B
 have ha:∀ p∈A.offDiag,lengthOf p∈S:=
  fun _ h=> qZ48 _ (qZ5 _ h)
 have hb:∀ p∈B.offDiag,lengthOf p∈S:=
  fun _ h=> qZ55 _ (qZ5 _ h)
 let f:=fun z:Cmp=> lengthOf z.1
 have hf:Set.MapsTo f ↑(cross A B) (↑S:Set ℝ):=fun _ h=> ha _ (mem_cross.mp h).1
 have he (d:ℝ):((cross A B).filter (fun z=> f z=d))=
   (A.offDiag.filter (fun p=> lengthOf p=d)) ×ˢ
    B.offDiag.filter (fun p=> lengthOf p=d):=by
  ext z
  simp only [qZ2,mem_cross,qZ3,f]
  grind
 unfold energy
 rw [comparisons_card ha,comparisons_card hb,qZ17 hf]
 simp_rw [he,qZ15]
 exact qZ58 S _ _
set_option maxHeartbeats 1600000 in
lemma matches_cross (A B:Finset ℂ) (g:Motion) (hg:‖g.u‖=1):
  (matchesOf (A ×ˢ B) g).offDiag.card≤
   ((cross A B).filter fun z=> ofPair z=g).card:=by
 apply qZ16 (fun z=> (left z,right z))
 ·rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
  obtain ⟨h₁,h₂,hne⟩:=qZ14.mp hz
  obtain ⟨h₁,e₁⟩:=mem_matchesOf.mp h₁
  obtain ⟨h₂,e₂⟩:=mem_matchesOf.mp h₂
  change g.act x=u at e₁
  change g.act y=v at e₂
  subst u v
  have hx:x≠y:=fun h=> hne (by simp [h])
  have hxy:(x,y)∈A.offDiag:=
   qZ14.mpr ⟨(qZ3.mp h₁).1,(qZ3.mp h₂).1,hx⟩
  apply qZ2.mpr
  refine ⟨mem_cross.mpr ⟨hxy,qZ14.mpr ⟨(qZ3.mp h₁).2,
   (qZ3.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
  apply eq_of_agree hx
  ·exact first ((x,y),(g.act x,g.act y))
  ·exact second (z:=((x,y),(g.act x,g.act y))) (vec_ne_zero hxy)
 ·intro z _ w _ h
  exact congrArg (fun z=> (left z,right z)) h
set_option maxHeartbeats 1600000 in
lemma cross_moment (A B:Finset ℂ) (hu:∀ g∈G,‖g.u‖=1):
  (∑ g∈G,if 2≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g^2 else 0)≤
   2*((cross A B).card:ℝ):=by
 have ht:=qZ17 (s:=cross A B) (f:=ofPair)
  (t:=G ∪ (cross A B).image ofPair) (fun z h=> qZ55 _ (qZ5 _ h))
 rw [ht,Nat.cast_sum,mul_sum]
 apply le_trans _ (qZ19 (qZ39 (s₂:=(cross A B).image ofPair))
  (fun _ _ _=> by positivity))
 apply qZ12
 intro g h
 have h':=matches_cross A B g (hu g h)
 rw [offDiag_card] at h'
 unfold pop
 split
 ·rename_i hj
  have hj':2≤(matchesOf (A ×ˢ B) g).card:=by exact_mod_cast hj
  exact_mod_cast (show (matchesOf (A ×ˢ B) g).card^2≤
   2*((cross A B).filter fun z=> ofPair z=g).card by
    rw [sq]
    have hm:=Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
    omega)
 positivity
lemma SparseCount.energy_sub (hC:SparseCount C) (hc:0≤C) (ha:A⊆P):
  (energy A:ℝ)≤16*C*A.card^3*L P.card:=by
 apply (hC.energy_le hc A).trans
 by_cases h:1≤A.card
 ·exact qZ1 (L_mono h (qZ6 ha)) (by positivity)
 have h':A.card=0:=by omega
 simp [h']
lemma SparseCount.cross_bound (hC:SparseCount C) (hc:0≤C)
  (ha:A⊆P) (hb:B⊆P):
  ((cross A B).card:ℝ)≤
   16*C*L P.card*((A.card:ℝ)*B.card)*Real.sqrt ((A.card:ℝ)*B.card):=by
 have hl:=log_scale_nonneg P.card
 apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply le_trans (b:=(energy A:ℝ)*energy B)
 ·exact_mod_cast cross_cs A B
 apply (qZ28 (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
 rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
 ring
def charge (A B:Finset ℂ) (g:Motion):ℝ:=
 (if 2≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g^2 else 0)/
  Real.sqrt ((A.card:ℝ)*B.card)
lemma charge_nonneg (A B:Finset ℂ) (g:Motion):0≤charge A B g:=by
 unfold charge
 split <;> positivity
lemma SparseCount.charge_le (hC:SparseCount C) (hc:0≤C)
  (ha:A⊆P) (hb:B⊆P) (hu:∀ g∈G,‖g.u‖=1):
  (∑ g∈G,charge A B g)≤32*C*L P.card*((A.card:ℝ)*B.card):=by
 unfold charge
 rw [← sum_div]
 have hl:=log_scale_nonneg P.card
 by_cases h:(A.card:ℝ)*B.card=0
 ·simp [h]
 rw [qZ21 (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)))]
 linarith [cross_moment A B hu,hC.cross_bound hc ha hb]
end E89.Motion
end
end
section
section
open Finset
open scoped Classical
namespace E89
open Motion
variable {α β:Type*} [DecidableEq β]
def freq (A:Finset α) (f:α→β) (y:β):ℝ:=(A.filter fun x=> f x=y).card
lemma freq_sum {A:Finset α} {B:Finset β} {f:α→β}
  (h:∀ x∈A,f x∈B):∑ y∈B,freq A f y=(A.card:ℝ):=by
 unfold freq
 rw [← Nat.cast_sum,← qZ17 h]
lemma freq_nonneg (A:Finset α) (f:α→β) (y:β):0≤ freq A f y:=
 Nat.cast_nonneg _
end E89
end
end
section
section
open Finset
open scoped Classical
namespace E89
open Motion
namespace Motion
def opposite (z:Cmp):Cmp:=(z.1,z.2.swap)
def backwards (z:Cmp):Cmp:=(z.1.swap,z.2.swap)
lemma opposite_mem {P:Finset ℂ} {z:Cmp} (h:z∈all P):
  opposite z∈all P:=by
 obtain ⟨ha,hb,he⟩:=mem_comparisons.mp h
 obtain ⟨hx,hy,hn⟩:=qZ14.mp hb
 exact mem_comparisons.mpr ⟨ha,qZ14.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
lemma backwards_mem {P:Finset ℂ} {z:Cmp} (h:z∈all P):
  backwards z∈all P:=by
 obtain ⟨ha,hb,he⟩:=mem_comparisons.mp (opposite_mem h)
 obtain ⟨hx,hy,hn⟩:=qZ14.mp ha
 exact mem_comparisons.mpr ⟨qZ14.mpr ⟨hy,hx,hn.symm⟩,hb,(dist_comm _ _).trans he⟩
lemma backwards_motion {P:Finset ℂ} {z:Cmp} (h:z∈all P):
  ofPair (backwards z)=ofPair z:=by
 apply eq_of_agree (qZ14.mp (mem_comparisons.mp h).1).2.2
 ·exact (second (vec_ne_zero (mem_comparisons.mp (backwards_mem h)).1)).trans (first z).symm
 ·exact (first (backwards z)).trans (second (vec_ne_zero (mem_comparisons.mp h).1)).symm
lemma opposite_injective:Function.Injective opposite:=
 Function.LeftInverse.injective (f:=opposite) (g:=opposite) (fun _=> rfl)
lemma backwards_injective:Function.Injective backwards:=
 Function.LeftInverse.injective (f:=backwards) (g:=backwards) (fun _=> rfl)
end Motion
end E89
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {s:ℝ} {x y:ℂ}
section Image
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {b c:ℝ}
lemma occupancy (hf:((T.image f).card:ℝ)≤ b) (hc:0≤c)
  (h:∀ x∈T,((T.filter fun y=> f y=f x).card:ℝ)≤c):
  (T.card:ℝ)≤ b*c:=by
 have he:=qZ17 (s:=T) (t:=T.image f) (f:=f)
  (fun x hx=> qZ5 _ hx)
 rw [he,Nat.cast_sum]
 apply le_trans _ (qZ0 hf hc)
 rw [← nsmul_eq_mul,← qZ29]
 exact qZ12 fun y hy=> by
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hy
  exact h x hx
end Image
end E89.Spatial
end
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {x y:ℂ}
variable {A:Finset Cmp}
lemma swap_counts {α β:Type*} (A:Finset α) (B:Finset β) (f:α→β→Prop):
  (∑ x∈A,((B.filter fun y=> f x y).card:ℝ))=
  ∑ y∈B,((A.filter fun x=> f x y).card:ℝ):=by
 simp only [card_filter,Nat.cast_sum]
 rw [sum_comm]
end E89.Spatial
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {P E:Finset ℂ}
variable {i:Bool} {g h:Motion}
def mass (i:Bool) (P:Finset ℂ) (g:Motion):ℝ:=Spin.freq i P g
lemma pool_sub (i:Bool) (h:E⊆P):
  E.image (twist i)⊆pool i P:=(qZ33 _ h).trans subset_union_right
end E89.Spatial
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {u v:ℝ} {y:ℂ}
variable {i:Bool} {g:Motion}
def inverse (i:Bool) (g:Motion) (y:ℂ):=twist i (g.u⁻¹*(y - g.v))
lemma undo (i:Bool) (hg:‖g.u‖=1) (y:ℂ):inverse i g (send i g y)=y:=by
 have hu:g.u≠0:=norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
 simp [inverse,send,act,hu]
end E89.Spatial
end
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {C:ℝ} {x y:ℂ}
variable {h:Motion} {p:Seg} {A:Finset Cmp}
variable {D:Finset Cmp}
lemma pay_count {α β γ:Type*} [DecidableEq γ] (A:Finset α) (I:Finset β)
  (f:α→γ) (p:α→β→Prop) (B C:ℝ)
  (hb:∀ x∈A,B≤((I.filter (p x)).card:ℝ))
  (hc:∀ y∈I,∀ T⊆A,Set.InjOn f T→(∀ x∈T,p x y)→(T.card:ℝ)≤C):
  (A.image f).card*B≤I.card*C:=by
 obtain ⟨D,hd,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=f) (A:Set α) (A.image f)
  (fun _ h=> by simpa using h)
 rw [← he,card_image_iff.mpr hi,← nsmul_eq_mul,← qZ29]
 apply (qZ12 fun _ h=> hb _ (hd h)).trans
 rw [swap_counts,← nsmul_eq_mul,← qZ29]
 exact qZ12 fun y hy=> hc y hy _ (fun _ h=> hd (qZ2.mp h).1)
  (hi.mono (qZ4 ..)) (fun _ h=> (qZ2.mp h).2)
end E89.Spatial
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace E89.Spatial
open Motion Spin
variable {a:ℝ} {x y:ℂ}
variable {g h:Motion}
variable {M:ℝ}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α→β} {d M:ℝ}
lemma count_by {I:Finset β} (h:∀ x∈T,f x∈I) (hi:(I.card:ℝ)≤ d)
  (hm:0≤M)
  (ht:∀ B⊆T,(∀ x∈B,∀ y∈B,f x=f y)→(B.card:ℝ)≤M):
  (T.card:ℝ)≤ d*M:=by
 have he:T.image f⊆I:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=qZ7.mp ha
  exact h x hx
 exact occupancy ((Nat.cast_le.mpr (qZ6 he)).trans hi) hm fun x _=>
  ht _ (qZ4 ..) (fun _ ha _ hb=> (qZ2.mp ha).2.trans (qZ2.mp hb).2.symm)
lemma image_by (g:α→γ) (h:((T.image f).card:ℝ)≤ d) (hm:0≤M)
  (ht:∀ B⊆T,(∀ x∈B,∀ y∈B,f x=f y)→((B.image g).card:ℝ)≤M):
  ((T.image g).card:ℝ)≤ d*M:=by
 obtain ⟨U,hu,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
  (fun _ h=> by simpa using h)
 rw [← he,card_image_iff.mpr hi]
 refine count_by (f:=f) (fun x hx=> qZ5 _ (hu hx)) h hm fun B hb hs=> ?_
 rw [← card_image_iff.mpr (hi.mono hb)]
 exact ht _ (fun _ h=> hu (hb h)) hs
end Generic
end E89.Spatial
end
end
section
section
open Real
namespace E89
structure Cap (x a:ℝ):Prop where
 nonneg:0≤x
 le:x≤exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (qZ57.mpr ha)⟩
abbrev _root_.pCa:=@E89.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:=@E89.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤exp b:=(h.mono ha).le
abbrev _root_.pCb:=@E89.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe:=@E89.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:=@E89.Cap.one
lemma small (hx:0≤x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤exp 1^100:=qZ10 (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [← Real.exp_nat_mul];norm_num
abbrev _root_.pCm:=@E89.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨qZ42 hx.nonneg hy.nonneg,(qZ28 hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:=@E89.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨pow_nonneg hx.nonneg _,(qZ10 hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:=@E89.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [← exp_neg];exact unit _
abbrev _root_.pCf:=@E89.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [qZ61,sub_eq_add_neg]
 exact hx.mul (neg b)
abbrev _root_.pCg:=@E89.Cap.div
lemma div_pow (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [← Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:=@E89.Cap.div_pow
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:=@E89.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (qZ44 (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [← mul_two,Real.exp_add]
 exact qZ1 (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:=@E89.Cap.add
end Cap
end E89
end
end
section
section
open Finset
open scoped Classical
namespace E89
open Motion
namespace Cells
def flip (x:Cmp):=backwards (opposite x)
lemma flip_inj:Function.Injective flip:=backwards_injective.comp opposite_injective
end Cells
end E89
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace E89.Additive
variable {α:Type*} [Fintype α] {f:α→ℝ} {t:ℝ}
lemma word_product {R:Type*} [CommSemiring R] (p:α→R) (k:ℕ):
  ∑ w:Fin k→α,∏ i,p (w i)=(∑ a,p a)^k:=by
 simpa using (Fintype.prod_sum (κ:=fun _:Fin k=> α) (fun _ x=> p x)).symm
lemma exp_moment (hf:∀ a,|f a|≤1) (hs:∑ a,f a=0)
  (ht:0≤t) (hu:t≤1):
  ∑ a,Real.exp (t*f a)≤Fintype.card α*Real.exp (t^2):=by
 have h (a:α):Real.exp (t*f a)≤Real.exp (t^2)+t*f a:=by
  have ha:|t*f a|≤t:=by
   rw [abs_mul,abs_of_nonneg ht]
   exact qZ60 ht (hf a)
  have hh:=le_abs_self (Real.exp (t*f a) - 1 - t*f a)
  have he:=Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
  have h₂:=qZ10 (abs_nonneg _) ha 2
  rw [sq_abs] at h₂
  linarith [Real.add_one_le_exp (t^2)]
 apply (qZ12 (s:=univ) (fun a _=> h a)).trans_eq
 simp [qZ45,← mul_sum,hs]
def highWords (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=> (k:ℝ)*t≤∑ i,f (w i)
set_option maxHeartbeats 1600000 in
lemma highWords_bound (hf:∀ a,|f a|≤1) (hs:∑ a,f a=0)
  (ht:0≤t) (hu:t≤1) (k:ℕ):
  ((highWords f k t).card:ℝ)≤(Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4):=by
 let u:=t/2
 have h₀:0≤u:=by unfold u; positivity
 have hm:=exp_moment hf hs h₀ (by unfold u; linarith)
 have h₁ (w:Fin k→α) (hw:w∈highWords f k t):
   Real.exp (u*(k*t))≤∏ i,Real.exp (u*f (w i)):=by
  rw [← Real.exp_sum,← mul_sum]
  exact Real.exp_le_exp.mpr (qZ1 (qZ2.mp hw).2 h₀)
 apply qZ9 _ (Real.exp_pos (u*(k*t)))
 rw [← nsmul_eq_mul,← qZ29]
 apply (qZ12 h₁).trans
 apply (qZ19 (subset_univ _) (fun w _ _=> prod_nonneg
  (fun _ _=> (Real.exp_pos _).le))).trans
 rw [word_product (fun a=> Real.exp (u*f a))]
 apply (qZ10 (qZ53 fun _ _=> (Real.exp_pos _).le) hm k).trans_eq
 rw [mul_pow,← Real.exp_nat_mul,qZ23,← Real.exp_add]
 unfold u
 ring_nf
def outliers (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=> (k:ℝ)*t < |∑ i,f (w i)|
lemma outliers_bound (hf:∀ a,|f a|≤1) (hs:∑ a,f a=0)
  (ht:0≤t) (hu:t≤1) (k:ℕ):
  ((outliers f k t).card:ℝ)≤2*((Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4)):=by
 have h:outliers f k t⊆highWords f k t ∪ highWords (-f) k t:=by
  intro w hw
  have hh:=(qZ2.mp hw).2
  simp only [mem_union,highWords,qZ2,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
  rcases lt_abs.mp hh with h|h
  ·exact Or.inl h.le
  exact Or.inr (by linarith)
 have he:=Nat.cast_le (α:=ℝ) |>.mpr ((qZ6 h).trans (qZ56 _ _))
 rw [Nat.cast_add] at he
 apply he.trans
 rw [two_mul]
 exact qZ44 (highWords_bound hf hs ht hu k)
  (highWords_bound (by simpa) (by simp [hs]) ht hu k)
end E89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace E89.Additive
variable {α β:Type*} [Fintype α] [Fintype β] {t m:ℝ} {k:ℕ}
def err (f:β→α→ℝ) (w:Fin k→α) (x:β):ℝ:=∑ i,f x (w i)
def badArgs (f:β→α→ℝ) (t:ℝ) (w:Fin k→α):Finset β:=
 univ.filter fun x=> k*t < |err f w x|
def accurate (f:β→α→ℝ) (k:ℕ) (t m:ℝ):Finset (Fin k→α):=
 univ.filter fun w=> ((badArgs f t w).card:ℝ)≤t*m
variable {f:β→α→ℝ}
lemma badArgs_sum (hf:∀ x a,|f x a|≤1) (hs:∀ x,∑ a,f x a=0)
  (ht:0≤t) (hu:t≤1) (k:ℕ):
  ∑ w:Fin k→α,((badArgs f t w).card:ℝ)≤
   Fintype.card β*(2*((Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4))):=by
 unfold badArgs
 simp_rw [← sum_boole]
 rw [sum_comm]
 conv_rhs=> rw [← qZ67,← nsmul_eq_mul,← qZ29]
 apply qZ12
 intro x _
 rw [sum_boole]
 exact outliers_bound (hf x) (hs x) ht hu k
set_option maxHeartbeats 1600000 in
lemma accurate_card (hf:∀ x a,|f x a|≤1) (hs:∀ x,∑ a,f x a=0)
  (ht:0 < t) (hu:t≤1) (hm:0 < m)
  (h:4*Fintype.card β*Real.exp (-(k:ℝ)*t^2/4)≤t*m):
  Fintype.card α^k≤2*(accurate f k t m).card:=by
 let S:=univ \ accurate f k t m
 have h₁:(S.card:ℝ)*(t*m)≤∑ w:Fin k→α,((badArgs f t w).card:ℝ):=by
  rw [← nsmul_eq_mul,← qZ29]
  apply le_trans _ (qZ19 (subset_univ S) (fun _ _ _=> Nat.cast_nonneg _))
  apply qZ12
  intro w hw
  exact qZ34 fun h'=> (qZ24.mp hw).2 (qZ2.mpr ⟨mem_univ _,h'⟩)
 have he:=h₁.trans (badArgs_sum hf hs ht.le hu k)
 have hp:=qZ0 h (show 0≤(Fintype.card α:ℝ)^k by positivity)
 have h₂:2*S.card≤Fintype.card α^k:=by
  suffices (2:ℝ)*S.card≤(Fintype.card α:ℝ)^k by exact_mod_cast this
  apply qZ20 _ (show 0 < t*m by positivity)
  linarith
 have h₃:S.card+(accurate f k t m).card=Fintype.card α^k:=by
  rw [show S=univ \ accurate f k t m by rfl,
   qZ18 (subset_univ _),qZ67,Fintype.card_fun,Fintype.card_fin]
 omega
end E89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k:ℕ}
variable {h:G→ℝ}
def correlate (A:Finset G) (h:G→ℝ) (x:G):=
 ∑ a∈A,∑ b∈A,h (x+a-b)
def centered (A:Finset G) (h:G→ℝ) (x:G) (a:A):=
 h (x-(a:G)) - (∑ b∈A,h (x-b))/A.card
omit [DecidableEq G] [Fintype G] in
lemma centered_sum (ha:A.Nonempty) (h:G→ℝ) (x:G):
  ∑ a,centered A h x a=0:=by
 have hp:(A.card:ℝ)≠0:=(Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
 simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a=> h (x-a)),qZ29,qZ67,
  Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
lemma centered_abs (ha:A.Nonempty) (hh:∀ x,0≤h x∧h x≤1) (x:G) (a:A):
  |centered A h x a|≤1:=by
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have h₀:(0:ℝ)≤∑ b∈A,h (x-b):=qZ53 (fun _ _=> (hh _).1)
 have h₁:(∑ b∈A,h (x-b))/A.card≤1:=by
  rw [qZ21 hp,one_mul]
  simpa using qZ64 A (fun b=> h (x-b)) 1 (fun _ _=> (hh _).2)
 rw [centered,abs_le]
 constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
def probeSum (h:G→ℝ) (w:Fin k→A) (x:G):=
 ∑ a∈A,∑ i,h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
lemma sum_err (A:Finset G) (w:Fin k→A) (h:G→ℝ) (x:G):
  (∑ a∈A,err (centered A h) w (x+a))=
   probeSum h w x - k*correlate A h x/A.card:=by
 simp only [err,centered,sum_sub_distrib,qZ29,qZ67,Fintype.card_fin,nsmul_eq_mul,
  probeSum,correlate,← mul_sum,← sum_div,qZ11]
end E89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A:Finset G} {m n:ℕ}
open Real
structure Small (A:Finset G) (k:ℕ):Prop where
 pos:0 < k
 nonempty:A.Nonempty
 diff:((A-A).card:ℝ)≤exp k*A.card
variable {k:ℕ}
lemma Small.growth (h:Small A k) (m n:ℕ):
  ((m • A - n • A).card:ℝ)≤exp (((m:ℝ)+n)*k)*A.card:=by
 have ha:(0:ℝ) < A.card:=by exact_mod_cast card_pos.mpr h.nonempty
 have hh:=(NNRat.cast_le (K:=ℝ)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
 push_cast at hh
 apply hh.trans
 rw [← Nat.cast_add,Real.exp_nat_mul]
 exact qZ0 (qZ10 (by positivity)
  ((qZ21 ha).mpr h.diff) _) ha.le
end E89.Additive
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H δ:ℝ} {D E:Finset Seg} {G:Finset Motion} {g:Motion} {ι:Type*} [DecidableEq ι]
def weight (P:Finset ℂ) (H:ℝ) (E:Finset Seg):=√E.card+2*(P.card/H)
def paid (P:Finset ℂ) (H:ℝ) (E:Finset Seg) (g:Motion):=
 if H≤ pop E g then pop E g^2/weight P H E else 0
lemma weight_pos (hn:0 < P.card) (hH:0 < H) (E:Finset Seg):
  0 < weight P H E:=by unfold weight; positivity
lemma paid_nn (hn:0 < P.card) (hH:0 < H) (E:Finset Seg) (g:Motion):
  0≤ paid P H E g:=by
 unfold paid
 have:=weight_pos hn hH E
 split <;> positivity
lemma paid_sum (hC:SparseCount C) (hc:0≤C) (hn:0 < P.card) (hH:2≤ H)
  (hg:∀ g∈G,Middle P H g) (he:E⊆P ×ˢ P):
  ∑ g∈G,paid P H E g≤16*C*L P.card*E.card:=by
 unfold paid
 rw [← sum_filter,← sum_div,qZ21 (weight_pos hn (by linarith:0 < H) _)]
 apply le_trans (hC.middle_high hc hH
  (fun _ h=> hg _ (qZ2.mp h).1) he (fun _ h=> (qZ2.mp h).2))
 unfold weight
 exact le_of_eq (by ring)
def bin (D:Finset Seg) (f:Seg→ι) (i:ι):=
 D.filter fun x=> f x=i
lemma pay_total (hC:SparseCount C) (hc:0≤C) (hn:0 < P.card) (hH:2≤ H)
  (hg:∀ g∈G,Middle P H g) (he:D⊆P ×ˢ P) (f:Seg→ι):
  ∑ g∈G,∑ i∈D.image f,paid P H (bin D f i) g≤16*C*L P.card*P.card^2:=by
 rw [sum_comm]
 refine (qZ12 fun i hi=> paid_sum hC hc hn hH hg
  (show bin D f i⊆P ×ˢ P from (qZ4 ..).trans he)).trans ?_
 rw [← mul_sum,← Nat.cast_sum]
 have hl:=log_scale_nonneg P.card
 apply qZ1 _ (by positivity)
 unfold bin
 rw [← qZ17 (fun _ hx=> qZ5 f hx)]
 exact (Nat.cast_le.mpr (qZ6 he)).trans_eq (by rw [qZ15,Nat.cast_mul,sq])
set_option maxHeartbeats 1600000 in
lemma pay_motion (hn:0 < P.card) (hH:2≤ H) (hg:Middle P H g)
  (f:Seg→ι) {I:Finset ι} (hi:I⊆D.image f)
  (hw:∑ i∈I,weight P H (bin D f i)≤δ*P.card)
  (hd:0≤δ) (hd':δ≤1):
  (∑ i∈I,pop (bin D f i) g)^2≤
   2*δ*(mass P g^2+P.card*∑ i∈D.image f,paid P H (bin D f i) g):=by
 have hp:0 < H:=by linarith
 let J:=I.filter fun i=> H≤ pop (bin D f i) g
 let K:=I.filter fun i=> ¬H≤ pop (bin D f i) g
 let w:=fun i=> weight P H (bin D f i)
 let y:=fun i=> paid P H (bin D f i) g
 have hw' (i):0≤w i:=(weight_pos hn hp _).le
 have hy' (i):0≤y i:=paid_nn hn hp _ _
 have hh:(∑ i∈J,pop (bin D f i) g)^2≤
   δ*P.card*∑ i∈D.image f,y i:=by
  have hd₀:(∑ i∈J,w i)≤δ*P.card:=
   (qZ19 (qZ4 ..) (fun _ _ _=> hw' _)).trans hw
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _=> hw' _)
   (fun _ _=> hy' _) ?_) (qZ28 hd₀ (qZ19
    ((qZ4 ..).trans hi) (fun _ _ _=> hy' _))
    (qZ53 (fun _ _=> hy' _)) (by positivity))
  intro i h
  unfold y paid w
  rw [if_pos (qZ2.mp h).2,mul_div_cancel₀ _ (weight_pos hn hp _).ne']
 have hK:(K.card:ℝ)*H≤δ*mass P g:=by
  have h₁:∑ _∈K,(P.card:ℝ)/H≤δ*P.card:=by
   refine le_trans (qZ12 (g:=w) ?_) ((qZ19
    (show K⊆I from qZ4 ..) (fun _ _ _=> hw' _)).trans hw)
   intro i hi
   unfold w weight
   linarith [Real.sqrt_nonneg (↑(bin D f i).card),show (0:ℝ)≤P.card/H by positivity]
  rw [qZ29,nsmul_eq_mul,← qZ11,qZ21 hp] at h₁
  have h₂:(K.card:ℝ)≤δ*H:=qZ9
   (by rwa [mul_right_comm δ] at h₁) (Nat.cast_pos.mpr hn)
  exact (qZ0 h₂ hp.le).trans
   (by rw [qZ23,← sq]; exact qZ1 hg.2.1 hd)
 have hs:(∑ i∈K,pop (bin D f i) g)^2≤δ*mass P g^2:=by
  have h₃:∑ i∈K,pop (bin D f i) g≤δ*mass P g:=by
   apply le_trans _ hK
   rw [← nsmul_eq_mul,← qZ29]
   exact qZ12 fun _ h=> qZ34 (qZ2.mp h).2
  apply (qZ10 (qZ53 fun _ _=> pop_nonneg ..) h₃ 2).trans
  rw [mul_pow]
  exact qZ0 (by nlinarith) (qZ32 _)
 rw [← sum_filter_add_sum_filter_not I (fun i=> H≤ pop (bin D f i) g)]
 change ((∑ i∈J,pop (bin D f i) g)+∑ i∈K,pop (bin D f i) g)^2≤
  2*δ*(mass P g^2+P.card*∑ i∈D.image f,y i)
 linarith only [hh,hs,qZ32 ((∑ i∈J,pop (bin D f i) g) -
  ∑ i∈K,pop (bin D f i) g)]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H s δ:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι:Type*} [DecidableEq ι]
def scale (P:Finset ℂ) (C:ℝ):=C*L P.card*P.card^3
lemma scale_nn (P:Finset ℂ) (hc:0≤C):0≤ scale P C:=by
 have:=log_scale_nonneg P.card
 unfold scale; positivity
def part (D:Finset Seg) (f:Seg→ι) (I:Finset ι):=
 D.filter fun p=> f p∈I
set_option maxHeartbeats 1600000 in
lemma part_cost (hC:SparseCount C) (hc:0≤C) (hn:0 < P.card) (hH:2≤ H)
  (hg:∀ g∈G,Middle P H g) (he:D⊆P ×ˢ P)
  (f:Seg→ι) (I:Motion→ Finset ι) (hi:∀ g∈G,I g⊆D.image f)
  (hw:∀ g∈G,∑ i∈I g,weight P H (bin D f i)≤δ*P.card)
  (hd:0≤δ) (hd':δ≤1):
  ∑ g∈G,pop (part D f (I g)) g^2≤64*δ*scale P C:=by
 have hs:=hC.second hc (fun _ h=> (hg _ h).1)
  (fun _ h=> (hH.trans (middle_num hH (hg _ h)).1).trans (hg _ h).2.1)
 have ht:=pay_total hC hc hn hH hg he f
 calc
  _≤∑ g∈G,2*δ*(mass P g^2+P.card*∑ i∈D.image f,paid P H (bin D f i) g):=by
   refine qZ12 fun g h=> ?_
   have eq:pop (part D f (I g)) g=∑ i∈I g,pop (bin D f i) g:=by
    unfold pop
    rw [qZ17 (s:=matchesOf (part D f (I g)) g)
      (t:=I g) (f:=f) (fun _ h=> (qZ2.mp (qZ2.mp h).1).2),Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    congr 2
    ext p
    simp only [matchesOf,bin,part,qZ2]
    grind
   rw [eq]
   exact pay_motion hn hH (hg _ h) f (hi _ h) (hw _ h) hd hd'
  _=2*δ*((∑ g∈G,mass P g^2)+
    P.card*∑ g∈G,∑ i∈D.image f,paid P H (bin D f i) g):=by
   rw [← mul_sum,qZ45,← mul_sum]
  _≤2*δ*(16*C*P.card^3*L P.card+P.card*(16*C*L P.card*P.card^2)):=by gcongr
  _=_:=by unfold scale; ring
def marked (A:Finset Cmp) (f:Seg→ι) (g:Motion):=
 (A.filter fun z=> ofPair z=g).image (fun z=> f (left z))
set_option maxHeartbeats 1600000 in
lemma marked_cost (hC:SparseCount C) (hc:0≤C) (hn:0 < P.card) (hH:2≤ H)
  (ha:A⊆all P) (hg:∀ z∈A,Middle P H (ofPair z)) (he:D⊆P ×ˢ P)
  (hl:∀ z∈A,left z∈D) (f:Seg→ι)
  (hw:∀ g∈A.image ofPair,∑ i∈marked A f g,weight P H (bin D f i)≤δ^2*P.card)
  (hd:0≤δ) (hd':δ≤1):(A.card:ℝ)≤32*δ*scale P C:=by
 let G:=A.image ofPair
 have hG (g) (h:g∈G):Middle P H g:=by
  obtain ⟨z,hz,rfl⟩:=qZ7.mp h
  exact hg z hz
 have hi (g) (_:g∈G):marked A f g⊆D.image f:=by
  intro i h
  obtain ⟨z,hz,rfl⟩:=qZ7.mp h
  exact qZ5 _ (hl z (qZ2.mp hz).1)
 have h₀:=part_cost hC hc hn hH hG he f (marked A f) hi hw (qZ32 _) (by nlinarith)
 have hs:=hC.second hc (fun _ h=> (hG _ h).1)
  (fun _ h=> (hH.trans (middle_num hH (hG _ h)).1).trans (hG _ h).2.1)
 have hm:=motion_fibers (G:=G) ha (fun _ h=> qZ5 _ h)
  (fun g=> part D f (marked A f g)) (fun _=> P ×ˢ P)
  (fun z hz=> qZ2.mpr ⟨hl z hz,qZ7.mpr ⟨z,qZ2.mpr ⟨hz,rfl⟩,rfl⟩⟩)
  (fun _ h=> (mem_matchesOf.mp (right_mem (ha h))).1)
 simp_rw [pop_full] at hm
 have hs':=scale_nn P hc
 apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (qZ10 (by positivity) hm 2).trans
 apply (qZ58 G _ _).trans
 exact (qZ28 h₀ hs (qZ53 fun _ _=> qZ32 _) (by positivity)).trans_eq
  (by unfold scale; ring)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {H T B R δ:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
lemma freq_sum_le {X:Type*} {U:Finset X} {f:X→ι}
  (I:Finset α) {u:α→ι} (hi:Set.InjOn u I):
  ∑ i∈I,freq U f (u i)≤U.card:=by
 rw [← sum_image hi]
 unfold freq
 rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
 exact Nat.cast_le.mpr (card_filter_le ..)
lemma sqrt_sum_le {T:Finset α} {x y:α→ℝ}
  (hx:∀ i,0≤x i) (hy:∀ i,0≤y i)
  (hs:∑ i∈T,x i≤B) (ht:∑ i∈T,y i≤R):
  ∑ i∈T,√(x i*y i)≤√B*√R:=by
 simp_rw [sqrt_mul (hx _)]
 exact (Real.sum_sqrt_mul_sqrt_le _ hx hy).trans (by gcongr)
lemma weight_sum (P:Finset ℂ) (hH:2≤ H) {f:Seg→α} {I:Finset α}
  (h₀:∑ i∈I,√(freq D f i)≤δ^2*P.card)
  (h₁:2*(I.card:ℝ)≤δ^2*H):
  ∑ i∈I,weight P H (bin D f i)≤(2*δ)^2*P.card:=by
 have hp:0 < H:=by linarith
 have h₂:(I.card:ℝ)*(2*(P.card/H))≤δ^2*P.card:=by
  rw [← qZ11,← qZ11,qZ21 hp]
  linarith only [qZ0 h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
 unfold weight
 rw [qZ45,qZ29,nsmul_eq_mul]
 change (∑ i∈I,√(freq D f i))+_≤_
 linarith only [h₀,h₂,show 0≤δ^2*P.card by positivity]
def aligned (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ):=
 ∀ z∈A,∀ t∈A,ofPair z=ofPair t→(X z.1.1=X t.1.1 ↔ Y z.2.1=Y t.2.1)
variable {X:ℂ→ι} {Y:ℂ→κ}
lemma aligned.mono (h:aligned A X Y) {A':Finset Cmp} (ha:A'⊆A):
  aligned A' X Y:=fun _ hx _ hy=> h _ (ha hx) _ (ha hy)
def joint (X:ℂ→ι) (Y:ℂ→κ) (k:Seg→α) (p:Seg):=
 ((X p.1,Y p.2),k p)
lemma marked_iff {f:Seg→α} {i:α}:
  i∈marked A f g ↔ ∃ z∈A,ofPair z=g∧f (left z)=i:=by
 simp [marked,and_assoc]
lemma aligned.injections (h:aligned A X Y) (k:Seg→α)
  (hk:∀ z∈A,∀ t∈A,ofPair z=ofPair t→X z.1.1=X t.1.1→k (left z)=k (left t))
  (g:Motion):
  let I:=marked A (joint X Y k) g
  Set.InjOn (fun i=> i.1.1) (I:Set ((ι × κ) × α))∧
  Set.InjOn (fun i=> i.1.2) (I:Set ((ι × κ) × α)):=by
 dsimp only
 constructor <;> intro i hi j hj he <;>
  obtain ⟨z,hz,rfl,rfl⟩:=marked_iff.mp hi <;>
  obtain ⟨t,ht,ht',rfl⟩:=marked_iff.mp hj
 ·exact Prod.ext (Prod.ext he ((h _ hz _ ht ht'.symm).mp he)) (hk _ hz _ ht ht'.symm he)
 ·have hh:=(h _ hz _ ht ht'.symm).mpr he
  exact Prod.ext (Prod.ext hh he) (hk _ hz _ ht ht'.symm hh)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {C H T B δ:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure Regular (P:Finset ℂ) (C H:ℝ):Prop where
 sparse:SparseCount C
 pos:0≤C
 nonempty:0 < P.card
 size:2≤ H
structure Good (P:Finset ℂ) (H:ℝ) (A:Finset Cmp):Prop where
 all:A⊆Motion.all P
 mid:∀ z∈A,Middle P H (ofPair z)
lemma Good.mono (h:Good P H A) {A':Finset Cmp} (ha:A'⊆A):Good P H A':=
 ⟨ha.trans h.all,fun _ hz=> h.mid _ (ha hz)⟩
lemma Good.mid_image (h:Good P H A) (g:Motion) (hg:g∈A.image ofPair):
  Middle P H g:=by
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 exact h.mid _ hz
lemma weights_add (r:Regular P C H) {f:Seg→α} {I:Finset α}
  (h₀:∑ i∈I,√(freq D f i)≤δ*P.card)
  (h₁:2*(I.card:ℝ)≤δ*H):
  ∑ i∈I,weight P H (bin D f i)≤(2*δ)*P.card:=by
 have hp:0 < H:=by linarith [r.size]
 have h₂:(I.card:ℝ)*(2*(P.card/H))≤δ*P.card:=by
  rw [← qZ11,← qZ11,qZ21 hp]
  linarith only [qZ0 h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
 unfold weight
 rw [qZ45,qZ29,nsmul_eq_mul]
 change (∑ i∈I,√(freq D f i))+_≤_
 linarith only [h₀,h₂]
lemma joint_le {X:ℂ→ι} {Y:ℂ→κ} {k:Seg→α}
  (i:(ι × κ) × α):
  freq (U ×ˢ V) (joint X Y k) i≤ freq U X i.1.1*freq V Y i.1.2:=by
 unfold freq
 rw [← Nat.cast_mul,← qZ15]
 apply Nat.cast_le.mpr (qZ6 _)
 intro p hp
 obtain ⟨h₀,h₁⟩:=qZ2.mp hp
 have h₂:=qZ3.mp h₀
 subst i
 exact qZ3.mpr ⟨qZ2.mpr ⟨h₂.1,rfl⟩,qZ2.mpr ⟨h₂.2,rfl⟩⟩
lemma few_rows {X:ℂ→ι} {Y:ℂ→κ} {k:Seg→α}
  {I:Finset ((ι × κ) × α)}
  (hu:U⊆P) (hv:V⊆P)
  (hi:Set.InjOn (fun i=> i.1.1) (↑I:Set ((ι × κ) × α)))
  (hj:Set.InjOn (fun i=> i.1.2) (↑I:Set ((ι × κ) × α)))
  (he:(I.card:ℝ)*B≤δ^2*P.card)
  (hx:∀ i∈I,freq U X i.1.1≤B) (hd:0≤δ):
  ∑ i∈I,√(freq (U ×ˢ V) (joint X Y k) i)≤δ*P.card:=by
 have hs:=sqrt_sum_le (T:=I) (x:=fun i=> freq U X i.1.1)
  (y:=fun i=> freq V Y i.1.2) (fun _=> freq_nonneg ..) (fun _=> freq_nonneg ..)
  ((qZ12 hx).trans ((show ∑ _∈I,B=(I.card:ℝ)*B by simp).le.trans he))
  ((freq_sum_le I hj).trans (Nat.cast_le.mpr (qZ6 hv)))
 rw [Real.sqrt_mul (qZ32 δ),Real.sqrt_sq hd,qZ23,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
 exact le_trans (qZ12 fun _ _=> Real.sqrt_le_sqrt (joint_le _)) hs
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {C H s δ:ℝ} {z:Cmp} {A:Finset Cmp} {g:Motion} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {X:ℂ→ι} {Y:ℂ→κ}
abbrev table (X:ℂ→ι) (Y:ℂ→κ):=joint X Y (fun _=> ())
lemma aligned.table_inj (h:aligned A X Y) (g:Motion):
  let I:=marked A (table X Y) g
  Set.InjOn (fun i=> i.1.1) (I:Set ((ι × κ) × Unit))∧
  Set.InjOn (fun i=> i.1.2) (I:Set ((ι × κ) × Unit)):=
 h.injections _ (by intros; rfl) g
structure Sides (P U V:Finset ℂ) (A:Finset Cmp):Prop where
 src:U⊆P
 tgt:V⊆P
 inside:∀ z∈A,z.1.1∈U∧z.2.1∈V
lemma Sides.mono (h:Sides P U V A) {A':Finset Cmp} (ha:A'⊆A):
  Sides P U V A':=⟨h.src,h.tgt,fun _ hz=> h.inside _ (ha hz)⟩
lemma Sides.left_mem (h:Sides P U V A) (z) (hz:z∈A):left z∈U ×ˢ V:=
 qZ3.mpr (h.inside z hz)
lemma Sides.sub (h:Sides P U V A):U ×ˢ V⊆P ×ˢ P:=
 product_subset_product h.src h.tgt
def skew (δ x y:ℝ):Prop:=x≤δ^4*y ∨ y≤δ^4*x
lemma skew.sqrt {x y:ℝ} (h:skew δ x y) (hx:0≤x) (hy:0≤y):
  √(x*y)≤δ^2*(x+y):=by
 rcases h with h|h
 ·apply le_trans (Real.sqrt_le_sqrt (qZ0 h hy))
  rw [qZ23,← sq,show δ^4=(δ^2)^2 by ring,← mul_pow,
   Real.sqrt_sq (qZ42 (qZ32 _) hy)]
  gcongr
  exact le_add_of_nonneg_left hx
 ·apply le_trans (Real.sqrt_le_sqrt (qZ1 h hx))
  rw [mul_comm x,qZ23,← sq,show δ^4=(δ^2)^2 by ring,← mul_pow,
   Real.sqrt_sq (qZ42 (qZ32 _) hx)]
  gcongr
  exact qZ43 hy
set_option maxHeartbeats 1600000 in
lemma skew_cost (r:Regular P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hd:0≤δ) (hd':2*δ≤1)
  (hm:∀ z∈A,skew δ (freq U X (X z.1.1)) (freq V Y (Y z.2.1)))
  (he:∀ z∈A,2*(P.card/H)≤δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))):
  (A.card:ℝ)≤64*δ*scale P C:=by
 rw [show 64*δ=32*(2*δ) by ring]
 apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
  _ (by positivity) hd'
 intro g _
 let I:=marked A (table X Y) g
 have hs:=(freq_sum_le I (U:=U) (f:=X) (b.table_inj g).1).trans
  (Nat.cast_le.mpr (qZ6 s.src))
 have ht:=(freq_sum_le I (U:=V) (f:=Y) (b.table_inj g).2).trans
  (Nat.cast_le.mpr (qZ6 s.tgt))
 calc
  _≤∑ i∈I,2*δ^2*(freq U X i.1.1+freq V Y i.1.2):=by
   apply qZ12
   intro i hi
   obtain ⟨z,hz,-,rfl⟩:=marked_iff.mp hi
   let j:=table X Y (left z)
   have h:=(Real.sqrt_le_sqrt (joint_le (U:=U) (V:=V) (X:=X) (Y:=Y)
    (k:=fun _=> ()) j)).trans ((hm z hz).sqrt (freq_nonneg ..) (freq_nonneg ..))
   change √(freq (U ×ˢ V) (table X Y) j)+_≤2*δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))
   rw [qZ23,two_mul (δ^2*_)]
   exact qZ44 h (he _ hz)
  _≤_:=by
   rw [← mul_sum,qZ45]
   exact (qZ1 (qZ44 hs ht) (by positivity:0≤2*δ^2)).trans_eq
    (by ring)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {U V:Finset ℂ} {G:Finset Motion} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {k:Seg→α}
structure Route (G:Finset Motion) (U V:Finset ℂ) (X:ℂ→ι) (Y:ℂ→κ)
  (k:Seg→α):Prop where
 equiv:∀ g∈G,∀ x∈U,g.act x∈V→∀ y∈U,g.act y∈V→
  (X x=X y ↔ Y (g.act x)=Y (g.act y))
 fixed:∀ g∈G,∀ x∈U,g.act x∈V→∀ y∈U,g.act y∈V→
  X x=X y→k (x,g.act x)=k (y,g.act y)
def used (U V:Finset ℂ) (f:Seg→α) (g:Motion):=
 (matchesOf (U ×ˢ V) g).image f
lemma used_iff {f:Seg→α} {i:α}:
  i∈used U V f g ↔ ∃ x∈U,g.act x∈V∧f (x,g.act x)=i:=by
 constructor
 ·intro h
  obtain ⟨⟨x,y⟩,hx,rfl⟩:=qZ7.mp h
  obtain ⟨h₁,h₂⟩:=mem_matchesOf.mp hx
  dsimp at h₂
  subst y
  exact ⟨x,(qZ3.mp h₁).1,(qZ3.mp h₁).2,rfl⟩
 ·rintro ⟨x,hx,hy,rfl⟩
  exact qZ7.mpr ⟨_,mem_matchesOf.mpr ⟨qZ3.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩
lemma Route.injections (b:Route G U V X Y k) (hg:g∈G):
  let I:=used U V (joint X Y k) g
  Set.InjOn (fun i=> i.1.1) (I:Set ((ι × κ) × α))∧
  Set.InjOn (fun i=> i.1.2) (I:Set ((ι × κ) × α)):=by
 dsimp only
 constructor <;> intro i hi j hj he <;>
  obtain ⟨x,hx,hx',rfl⟩:=used_iff.mp hi <;> obtain ⟨y,hy,hy',rfl⟩:=used_iff.mp hj
 ·exact Prod.ext (Prod.ext he ((b.equiv _ hg _ hx hx' _ hy hy').mp he))
   (b.fixed _ hg _ hx hx' _ hy hy' he)
 ·have hh:=(b.equiv _ hg _ hx hx' _ hy hy').mpr he
  exact Prod.ext (Prod.ext hh he) (b.fixed _ hg _ hx hx' _ hy hy' hh)
lemma Route.rows (b:Route G U V X Y k) (hg:g∈G):
  (used U V (joint X Y k) g).card≤(U.image X).card:=by
 rw [← card_image_iff.mpr (b.injections hg).1]
 apply qZ6
 intro i hi
 obtain ⟨j,hj,rfl⟩:=qZ7.mp hi
 obtain ⟨x,hx,-,rfl⟩:=used_iff.mp hj
 exact qZ5 _ hx
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H T R δ:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {G:Finset Motion} {g:Motion}
structure EndCost (P:Finset ℂ) (C:ℝ) (A:Finset Cmp)
  (f:Cmp→Seg) (δ:ℝ):Prop where
 pay:∃ D:Finset Seg,(∀ z∈A,f z∈D)∧
  ∑ g∈A.image ofPair,pop D g^2≤128*δ*scale P C
variable {f:Cmp→Seg}
lemma Good.full_cost (r:Regular P C H) (a:Good P H A)
  (h:∀ z∈A,f z∈P ×ˢ P):EndCost P C A f 1:=by
 refine ⟨_,h,?_⟩
 simp_rw [pop_full]
 have hs:=r.sparse.second r.pos (fun _ h=> (a.mid_image _ h).1)
  (fun _ h=> (r.size.trans (middle_num r.size (a.mid_image _ h)).1).trans (a.mid_image _ h).2.1)
 have hp:=scale_nn P r.pos
 unfold scale at*
 linarith only [hs,hp]
lemma cost_pair (r:Regular P C H) (a:Good P H A)
  (h:EndCost P C A left R) (h':EndCost P C A right T)
  (hr:0≤R) (hd:0≤δ) (hδ:R*T≤δ^2):
  (A.card:ℝ)≤128*δ*scale P C:=by
 obtain ⟨E,he,hs⟩:=h.pay
 obtain ⟨F,hf,ht⟩:=h'.pay
 have hb:=scale_nn P r.pos
 have hm:=motion_fibers (G:=A.image ofPair) a.all (fun _ h=> qZ5 _ h)
  (fun _=> E) (fun _=> F) he hf
 apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (qZ10 (by positivity) hm 2).trans
 apply (qZ58 _ _ _).trans
 exact (qZ28 hs ht (qZ53 fun _ _=> qZ32 _) (by positivity)).trans
  (by linarith only [qZ0 hδ (qZ32 (scale P C))])
lemma cost_first (r:Regular P C H) (a:Good P H A)
  (h:EndCost P C A left (δ^2)) (hd:0≤δ):
  (A.card:ℝ)≤128*δ*scale P C:=
 cost_pair r a h (a.full_cost r (fun _ hz=> (mem_matchesOf.mp (right_mem (a.all hz))).1))
  (qZ32 _) hd (by rw [mul_one])
lemma cost_both (r:Regular P C H) (a:Good P H A)
  (h:EndCost P C A left δ) (h':EndCost P C A right δ) (hd:0≤δ):
  (A.card:ℝ)≤128*δ*scale P C:=
 cost_pair r a h h' hd hd (by rw [sq])
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H B s:ℝ} {D E:Finset Seg} {G:Finset Motion} {g:Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {f:Seg→ι} {I:Finset ι}
lemma bins_pop (hi:I⊆D.image f) (g:Motion):
  ∑ i∈I,pop (bin D f i) g≤ pop D g:=by
 refine le_trans (qZ19 hi (fun _ _ _=> pop_nonneg _ g)) ?_
 unfold pop
 rw [qZ17 (s:=matchesOf D g) (t:=D.image f)
  (f:=f) (fun _ h=> qZ5 f (qZ2.mp h).1),Nat.cast_sum]
 exact qZ12 fun _ _=> Nat.cast_le.mpr (qZ6
  (fun _ h=> by simpa [matchesOf,bin,and_assoc,and_left_comm,and_comm] using h))
lemma square_cell (r:Regular P C H) (hb:1≤B*H)
  (he:√(E.card)≤B*P.card) (g:Motion):
  pop E g^2≤3*B*P.card*paid P H E g+H*pop E g:=by
 have hp:0 < H:=by linarith [r.size]
 have hn:=pop_nonneg E g
 have hh:(P.card:ℝ)/H≤B*P.card:=by
  rw [qZ21 hp]
  linarith only [qZ1 hb (Nat.cast_nonneg (α:=ℝ) P.card)]
 unfold paid
 split
 ·apply le_add_of_le_of_nonneg _ (by positivity)
  have h:weight P H E≤3*B*P.card:=by unfold weight; linarith
  nth_rw 1 [← mul_div_cancel₀ (pop E g^2) (weight_pos r.nonempty hp E).ne']
  exact qZ0 h (div_nonneg (qZ32 _) (weight_pos r.nonempty hp E).le)
 ·rw [mul_zero,zero_add,sq]
  exact qZ0 (by linarith) hn
def cells_sq (D:Finset Seg) (f:Seg→ι) (I:Finset ι) (g:Motion):=
 ∑ i∈I,pop (bin D f i) g^2
lemma cells_sq_nn (D:Finset Seg) (f:Seg→ι) (I:Finset ι) (g:Motion):
  0≤cells_sq D f I g:=qZ53 fun _ _=> qZ32 _
set_option maxHeartbeats 1600000 in
lemma square_bins (r:Regular P C H) (hb:1≤B*H)
  (hd:D⊆P ×ˢ P) (hi:I⊆D.image f)
  (he:∀ i∈I,√(freq D f i)≤B*P.card) (hg:Middle P H g):
  cells_sq D f I g≤3*B*(P.card*(∑ i∈D.image f,paid P H (bin D f i) g)+mass P g^2):=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0≤B:=nonneg_of_mul_nonneg_left (by linarith:0≤B*H) hp
 have hm:H≤B*mass P g:=by
  linarith only [qZ0 hb hp.le,qZ1 hg.2.1 hB]
 have hl:=(bins_pop hi g).trans ((pop_mono hd g).trans_eq (pop_full ..))
 unfold cells_sq
 refine le_trans (qZ12 fun i h=> square_cell (E:=bin D f i) r hb (he _ h) g) ?_
 rw [qZ45,← mul_sum,← mul_sum,mul_add,← qZ23]
 apply qZ44
 ·exact qZ1 (qZ19 hi
   (fun _ _ _=> paid_nn r.nonempty hp _ _)) (by positivity)
 ·have ht:=(qZ1 hl hp.le).trans
   (qZ0 hm (by unfold mass; positivity))
  linarith only [ht,qZ42 hB (qZ32 (mass P g))]
set_option maxHeartbeats 1600000 in
lemma square_total (r:Regular P C H) (hb:1≤B*H)
  (hd:D⊆P ×ˢ P) (I:Motion→ Finset ι)
  (hG:∀ g∈G,Middle P H g) (hi:∀ g∈G,I g⊆D.image f)
  (he:∀ g∈G,∀ i∈I g,√(freq D f i)≤B*P.card):
  ∑ g∈G,cells_sq D f (I g) g≤96*B*scale P C:=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0≤B:=nonneg_of_mul_nonneg_left (by linarith:0≤B*H) hp
 have hs:=r.sparse.second r.pos (fun _ h=> (hG _ h).1)
  (fun _ h=> (r.size.trans (middle_num r.size (hG _ h)).1).trans (hG _ h).2.1)
 have ht:=pay_total r.sparse r.pos r.nonempty r.size hG hd f
 refine (qZ12 fun g h=> square_bins r hb hd (hi _ h) (he _ h) (hG _ h)).trans ?_
 rw [← mul_sum,qZ45,← mul_sum]
 exact (qZ1 (qZ44 (qZ1 ht
  (Nat.cast_nonneg P.card)) hs) (by positivity:0≤3*B)).trans_eq (by unfold scale; ring)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H B s δ:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
def groupAt (A:Finset Cmp) (g:Motion):=A.filter fun z=> ofPair z=g
def patterns (A:Finset Cmp) (g:Motion) (f:Seg→ι) (k:Seg→κ):=
 (groupAt A g).image fun z=> (f (left z),k (right z))
variable {f:Seg→ι} {k:Seg→κ}
set_option maxHeartbeats 1600000 in
lemma pattern_cost (a:A⊆Motion.all P)
  (hl:∀ z∈A,left z∈D) (hr:∀ z∈A,right z∈E) (g:Motion):
  ((groupAt A g).card:ℝ)^2≤(patterns A g f k).card*
  (cells_sq D f (marked A f g) g*
   cells_sq E k ((groupAt A g).image fun z=> k (right z)) g):=by
 let I:=marked A f g
 let J:=(groupAt A g).image fun z=> k (right z)
 let F:=fun z=> (f (left z),k (right z))
 let M:=patterns A g f k
 have h₀:M⊆I ×ˢ J:=by
  intro i hi
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  exact qZ3.mpr ⟨qZ5 (fun z=> f (left z)) hz,qZ5 _ hz⟩
 have h₁:((groupAt A g).card:ℝ)≤
   ∑ i∈M,pop (bin D f i.1) g*pop (bin E k i.2) g:=by
  rw [qZ17 (s:=groupAt A g) (t:=M) (f:=F)
   (fun _ h=> qZ5 F h),Nat.cast_sum]
  apply qZ12
  intro i hi
  unfold pop
  rw [← Nat.cast_mul,← qZ15]
  apply Nat.cast_le.mpr
  apply qZ16 (fun z=> (left z,right z))
  ·intro z hz
   obtain ⟨hz₀,hz₁⟩:=qZ2.mp hz
   obtain ⟨hz₂,rfl⟩:=qZ2.mp hz₀
   subst i
   exact qZ3.mpr
    ⟨mem_matchesOf.mpr ⟨qZ2.mpr ⟨hl _ hz₂,rfl⟩,(mem_matchesOf.mp (left_mem (a hz₂))).2⟩,
     mem_matchesOf.mpr ⟨qZ2.mpr ⟨hr _ hz₂,rfl⟩,(mem_matchesOf.mp (right_mem (a hz₂))).2⟩⟩
  ·intro z _ w _ he
   simp only [left,right,Prod.mk.injEq] at he
   exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)
 have h₂:=sum_sq_le_sum_mul_sum_of_sq_le_mul M
  (r:=fun i=> pop (bin D f i.1) g*pop (bin E k i.2) g)
  (f:=fun _=> (1:ℝ)) (g:=fun i=> pop (bin D f i.1) g^2*pop (bin E k i.2) g^2)
  (fun _ _=> zero_le_one) (fun _ _=> by positivity) (fun _ _=> by rw [one_mul,mul_pow])
 rw [qZ29,nsmul_eq_mul,mul_one] at h₂
 refine ((qZ10 (by positivity) h₁ 2).trans h₂).trans ?_
 apply qZ1 _ (Nat.cast_nonneg _)
 unfold cells_sq
 rw [sum_mul_sum,← sum_product']
 exact qZ19 h₀ (fun _ _ _=> by positivity)
set_option maxHeartbeats 1600000 in
lemma patterns_cost (r:Regular P C H) (a:Good P H A)
  (hb:1≤B*H) (hd:0≤δ)
  (hs:D⊆P ×ˢ P) (ht:E⊆P ×ˢ P)
  (hl:∀ z∈A,left z∈D) (hr:∀ z∈A,right z∈E)
  (he:∀ z∈A,√(freq D f (f (left z)))≤B*P.card)
  (he':∀ z∈A,√(freq E k (k (right z)))≤B*P.card)
  (hm:∀ g∈A.image ofPair,((patterns A g f k).card:ℝ)*B^2≤δ^2):
  (A.card:ℝ)≤96*δ*scale P C:=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0 < B:=pos_of_mul_pos_left (by linarith:0 < B*H) hp.le
 let G:=A.image ofPair
 let I:=marked A f
 let J:=fun g=> (groupAt A g).image fun z=> k (right z)
 let X:=fun g=> cells_sq D f (I g) g
 let Y:=fun g=> cells_sq E k (J g) g
 have h₀:∑ g∈G,X g≤96*B*scale P C:=by
  apply square_total r hb hs I a.mid_image
  ·intro g _ i hi
   obtain ⟨z,hz,-,rfl⟩:=marked_iff.mp hi
   exact qZ5 _ (hl z hz)
  ·intro g _ i hi
   obtain ⟨z,hz,-,rfl⟩:=marked_iff.mp hi
   exact he z hz
 have h₁:∑ g∈G,Y g≤96*B*scale P C:=by
  apply square_total r hb ht J a.mid_image
  ·intro g _ i hi
   obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
   exact qZ5 _ (hr z (qZ2.mp hz).1)
  ·intro g _ i hi
   obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
   exact he' z (qZ2.mp hz).1
 have hn:=scale_nn P r.pos
 have h₂:(A.card:ℝ)^2≤(∑ g∈G,δ^2/B^2*X g)*∑ g∈G,Y g:=by
  rw [qZ17 (s:=A) (f:=ofPair) (t:=G)
   (fun _ h=> qZ5 _ h),Nat.cast_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
   (fun _ _=> qZ42 (by positivity) (cells_sq_nn ..)) (fun _ _=> cells_sq_nn ..)
  intro g hg
  rw [qZ23]
  exact (pattern_cost (f:=f) (k:=k) a.all hl hr g).trans (qZ0
   ((qZ25 (by positivity:0 < B^2)).mpr (hm _ hg))
   (qZ42 (cells_sq_nn ..) (cells_sq_nn ..)))
 rw [← mul_sum] at h₂
 apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply h₂.trans
 exact (qZ28 (qZ1 h₀ (by positivity)) h₁
  (qZ53 fun _ _=> cells_sq_nn ..) (by positivity)).trans_eq (by field_simp)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B s:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
lemma retain {β:Type*} {F:Finset β} {d:ℝ} (p:β→Prop)
  (h:∀ B⊆F,(∀ z∈B,¬p z)→(B.card:ℝ)≤ d):
  ∃ B⊆F,(∀ z∈B,p z)∧(F.card:ℝ)≤B.card+d:=by
 refine ⟨F.filter p,qZ4 ..,fun _ hz=> (qZ2.mp hz).2,?_⟩
 have hs:=h (F.filter fun z=> ¬p z) (qZ4 ..) fun _ hz=> (qZ2.mp hz).2
 have he:=congrArg Nat.cast (α:=ℕ) (β:=ℝ) (qZ22 (s:=F) p)
 rw [Nat.cast_add] at he
 exact he.symm.le.trans (qZ44 le_rfl hs)
lemma retain_image {β γ:Type*} [DecidableEq γ] {F:Finset β} {d:ℝ}
  {φ:β→γ} (hi:Function.Injective φ) (p:γ→Prop)
  (h:∀ B⊆F.image φ,(∀ z∈B,¬p z)→(B.card:ℝ)≤ d):
  ∃ B⊆F,(∀ z∈B,p (φ z))∧(F.card:ℝ)≤B.card+d:=by
 apply retain
 intro B hb hp
 rw [← qZ13 B hi]
 apply h _ (qZ33 _ hb)
 intro z hz
 obtain ⟨y,hy,rfl⟩:=qZ7.mp hz
 exact hp _ hy
lemma Good.back (h:Good P H A):Good P H (A.image backwards):=by
 constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩:=qZ7.mp hz
 ·exact backwards_mem (h.all ht)
 ·rw [backwards_motion (h.all ht)]
  exact h.mid _ ht
lemma Good.sides (h:Good P H A):Sides P P P A:=
 ⟨Subset.rfl,Subset.rfl,fun _ hz=> qZ3.mp (mem_matchesOf.mp (left_mem (h.all hz))).1⟩
def comparable (Z a b:ℝ):=a≤Z^4*b∧b≤Z^4*a
lemma skew_of_not_comparable {x y:ℝ} (h:¬comparable Z x y) (hz:0 < Z):
  skew Z⁻¹ x y:=by
 unfold skew
 rw [inv_pow]
 by_cases h₀:x≤Z^4*y
 ·exact Or.inl ((le_inv_mul_iff₀ (by positivity)).mpr (qZ34 fun h₁=> h ⟨h₀,h₁⟩))
 ·exact Or.inr ((le_inv_mul_iff₀ (by positivity)).mpr (qZ34 h₀))
lemma allowance {x y m:ℝ} (r:Regular P C H) (hz:0 < Z)
  (he:2*P.card*Z^2≤ H*m) (hm:m≤x+y):
  2*(P.card/H)≤(Z⁻¹)^2*(x+y):=by
 have hp:0 < H:=by linarith [r.size]
 rw [inv_pow,le_inv_mul_iff₀ (by positivity),← qZ11,← qZ11,qZ21 hp]
 linarith only [he,qZ1 hm hp.le]
lemma Zsmall (hz:2≤Z):2*Z⁻¹≤1:=by
 have:0 < Z:=by linarith
 rwa [← qZ61,qZ21 this,one_mul]
variable {X:ℂ→ι} {Y:ℂ→κ}
def fit (U V:Finset ℂ) (X:ℂ→ι) (Y:ℂ→κ) (Z:ℝ) (z:Cmp):=
 comparable Z (freq U X (X z.1.1)) (freq V Y (Y z.2.1))
lemma fit_exceptions (r:Regular P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y) (hz:2≤Z)
  (hm:∀ z∈A,2*P.card*Z^2≤ H*freq U X (X z.1.1))
  (he:∀ z∈A,¬fit U V X Y Z z):
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hp:0 < Z:=by linarith
 exact skew_cost r a s b (by positivity) (Zsmall hz)
  (fun _ h=> skew_of_not_comparable (he _ h) hp)
  (fun _ h=> allowance r hp (hm _ h) (qZ43 (freq_nonneg ..)))
lemma trim_fit (r:Regular P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y) (hz:2≤Z)
  (hm:∀ z∈A,2*P.card*Z^2≤ H*freq U X (X z.1.1)):
  ∃ D⊆A,(∀ z∈D,fit U V X Y Z z)∧(A.card:ℝ)≤D.card+64*Z⁻¹*scale P C:=
 retain _ fun _ h=> fit_exceptions r (a.mono h) (s.mono h) (b.mono h) hz (fun _ t=> hm _ (h t))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B R s:ℝ} {n:ℕ} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure Range (P:Finset ℂ) (H R Z:ℝ):Prop where
 base:2≤Z
 pos:0 < R
 size:2*R*Z^3≤ H
 card:0 < P.card
def balanced (R Z n a:ℝ):Prop:=n≤ a*(R*Z)∧R*a≤n*Z
variable {X:ℂ→ι} {Y:ℂ→κ}
lemma Range.zpos (h:Range P H R Z):0 < Z:=by linarith [h.base]
lemma Range.alloc (h:Range P H R Z) {x:ℝ} (hx:balanced R Z P.card x):
  2*P.card*Z^2≤ H*x:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hx':0≤x:=nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx.1) (by positivity)
 linarith only [qZ0 hx.1 (qZ32 Z),
  qZ0 h.size hx']
lemma Range.transfer (h:Range P H R Z) {x y:ℝ} (hx:balanced R Z P.card x)
  (he:comparable Z x y):balanced R (Z^5) P.card y:=by
 have hr:=h.pos
 have hz:=h.zpos
 constructor
 ·linarith only [hx.1,qZ0 he.1 (by positivity:0≤R*Z)]
 ·linarith only [qZ1 he.2 hr.le,
   qZ0 hx.2 (by positivity:0≤Z^4)]
lemma Range.cell_small (h:Range P H R Z) (h₀:balanced R Z P.card (freq U X (X z.1.1)))
  (he:fit U V X Y Z z):
  √(freq (U ×ˢ V) (table X Y) (table X Y (left z)))≤Z^5/R*P.card:=by
 have hz:=h.zpos
 have hr:=h.pos
 have h₁:=h.transfer h₀ he
 have hx:∀ {a},R*a≤(P.card:ℝ)*Z^5→a≤Z^5/R*P.card:=by
  intro a ha
  rw [qZ35,qZ25 hr]
  linarith
 apply le_trans (Real.sqrt_le_sqrt (joint_le _))
 apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
 rw [sq]
 exact qZ28 (hx (h₀.2.trans (qZ1
  (qZ30 (by linarith [h.base]:1≤Z) (by decide)) (Nat.cast_nonneg _)))) (hx h₁.2)
  (freq_nonneg ..) (by positivity)
lemma Range.bins (h:Range P H R Z):1≤Z^5/R*H:=by
 have hr:=h.pos
 have hz:=h.zpos
 have h₂:R≤ H:=by
  linarith [qZ1 (qZ37 (by linarith [h.base]:1≤Z) (n:=3)) hr.le,
   h.size]
 rw [qZ35,one_le_div hr]
 exact h₂.trans (le_mul_of_one_le_left (hr.le.trans h₂)
  (qZ37 (by linarith [h.base]:1≤Z)))
set_option maxHeartbeats 1600000 in
lemma Range.thin (h:Range P H R Z)
  (r:Regular P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hm:∀ z∈A,balanced R Z P.card (freq U X (X z.1.1)))
  (he:∀ g∈A.image ofPair,((marked A (table X Y) g).card:ℝ)*Z^5≤R):
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hp:=h.base
 rw [show 64*Z⁻¹=32*(2*Z⁻¹) by ring]
 apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
  _ (by positivity) (Zsmall hp)
 intro g hg
 obtain ⟨i,j⟩:=b.table_inj g
 have ht:=he g hg
 apply weight_sum P r.size
 ·refine few_rows (B:=P.card*Z/R) s.src s.tgt i j ?_ ?_ (qZ32 Z⁻¹)
  ·rw [← pow_mul,inv_pow,← qZ11,le_inv_mul_iff₀ (by positivity),← qZ11,
    qZ21 hr]
   norm_num
   linarith only [qZ0 ht (Nat.cast_nonneg (α:=ℝ) P.card)]
  ·intro l hl
   obtain ⟨z,hz,-,rfl⟩:=marked_iff.mp hl
   apply (qZ25 hr).mpr
   rw [mul_comm]
   exact (hm _ hz).2
 ·rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  have hh:=qZ1 (qZ8
   (by linarith:1≤Z) (show (2:ℕ)≤5 by decide))
   (Nat.cast_nonneg (α:=ℝ) (marked A (table X Y) g).card)
  linarith [h.size,qZ1 (qZ37
   (by linarith:1≤Z) (n:=3)) hr.le]
lemma Range.dense (h:Range P H R Z)
  (r:Regular P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hm:∀ z∈A,balanced R Z P.card (freq U X (X z.1.1))):
  ∃ D⊆A,(∀ z∈D,R≤((marked A (table X Y) (ofPair z)).card:ℝ)*Z^5)∧
   (A.card:ℝ)≤D.card+64*Z⁻¹*scale P C:=by
 apply retain
 intro B hb he
 apply h.thin r (a.mono hb) (s.mono hb) (b.mono hb) (fun _ hx=> hm _ (hb hx))
 intro g hg
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 have:=h.zpos
 apply le_trans _ (qZ34 (he z hz))
 gcongr
 exact qZ33 _ (qZ31 _ hb)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z H T B R s:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
lemma supported_card {β:Type*} {F:Finset β} {f:β→ι} {J:Finset ι} {N:ℝ}
  (hn:0 < N) (hF:(F.card:ℝ)≤N) (hr:0≤R)
  (he:∀ i∈J,N≤ freq F f i*R):
  (J.card:ℝ)≤R:=by
 apply qZ9 _ hn
 have h:=(freq_sum_le (U:=F) (f:=f) J (u:=id) (by exact Set.injOn_id _)).trans hF
 have hs:=qZ12 he
 rw [qZ29,nsmul_eq_mul,← sum_mul] at hs
 exact hs.trans ((qZ0 h hr).trans_eq (mul_comm _ _))
lemma priced_image {β γ:Type*} {F:Finset β} {i:β→ι} {keys:β→ Finset γ}
  {J:Finset γ} (h:∀ x∈F,keys x⊆J) (h₁:∀ x∈F,B≤((keys x).card:ℝ))
  (h₂:∀ x∈F,∀ y∈F,∀ k∈keys x,k∈keys y→i x=i y):
  ((F.image i).card:ℝ)*B≤J.card:=by
 rw [← mul_one (J.card:ℝ)]
 let p:=fun x k=> k∈keys x
 apply Spatial.pay_count F J i p
 ·intro x hx
  refine (h₁ _ hx).trans (Nat.cast_le.mpr (qZ6 ?_))
  intro k hk
  exact (@qZ2 _ (p x) (fun a=> Classical.propDecidable _) J k).mpr ⟨h _ hx hk,hk⟩
 ·intro k _ T ht hin ho
  exact_mod_cast card_le_one.mpr (fun x hx y hy=> hin hx hy
   (h₂ x (ht hx) y (ht hy) k (ho _ hx) (ho _ hy)))
variable {X:ℂ→ι} {Y:ℂ→κ}
def available (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ):=
 A.image (fun z=> table X Y (left z))
lemma marked.available (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ) (g:Motion):
  marked A (table X Y) g⊆Local.available A X Y:=qZ33 _ (qZ4 ..)
set_option maxHeartbeats 1600000 in
lemma Range.support (h:Range P H R Z) (s:Sides P U V A)
  (hm:∀ z∈A,balanced R Z P.card (freq U X (X z.1.1)))
  (he:∀ z∈A,fit U V X Y Z z):
  ((available A X Y).card:ℝ)≤(R*Z)*(R*Z^5):=by
 let I:=A.image (fun z=> X z.1.1)
 let J:=A.image (fun z=> Y z.2.1)
 have hr:=h.pos
 have hz:=h.zpos
 have hI:(I.card:ℝ)≤R*Z:=by
  apply supported_card (f:=X) (Nat.cast_pos.mpr h.card)
   (Nat.cast_le.mpr (qZ6 s.src)) (by positivity)
  intro i hi
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  exact (hm _ hz).1
 have hJ:(J.card:ℝ)≤R*Z^5:=by
  apply supported_card (f:=Y) (Nat.cast_pos.mpr h.card)
   (Nat.cast_le.mpr (qZ6 s.tgt)) (by positivity)
  intro i hi
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  exact (h.transfer (hm _ hz) (he _ hz)).1
 have hv:available A X Y⊆(I ×ˢ J) ×ˢ {()}:=by
  intro i hi
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  exact qZ3.mpr ⟨qZ3.mpr ⟨qZ5 _ hz,qZ5 _ hz⟩,
   mem_singleton_self _⟩
 apply (Nat.cast_le.mpr (qZ6 hv)).trans
 rw [qZ15,qZ15,card_singleton,mul_one,Nat.cast_mul]
 gcongr
def assigns (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ)
  (t:Cmp→α):Prop:=
 ∀ z∈A,∀ w∈A,ofPair z=ofPair w→
  ∀ a∈A,ofPair (opposite a)=ofPair (opposite z)→
  ∀ b∈A,ofPair (opposite b)=ofPair (opposite w)→
  X a.1.1=X b.1.1→Y a.2.2=Y b.2.2→t z=t w
set_option maxHeartbeats 1600000 in
lemma Range.keys (h:Range P H R Z)
  {F D:Finset Cmp} {t:Cmp→α}
  (s:Sides P U V D) (d:D⊆A.image opposite)
  (hm:∀ z∈D,balanced R Z P.card (freq U X (X z.1.1)))
  (he:∀ z∈D,fit U V X Y Z z)
  (ht:assigns A X Y t) (hf:F⊆A)
  (hg:∀ z∈F,∀ w∈F,ofPair z=ofPair w)
  (hh:∀ z∈F,R≤((marked D (table X Y) (ofPair (opposite z))).card:ℝ)*Z^5):
  ((F.image t).card:ℝ)≤R*Z^11:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hp:((F.image t).card:ℝ)*(R/Z^5)≤(R*Z)*(R*Z^5):=by
  apply le_trans _ (h.support s hm he)
  apply priced_image (keys:=fun z=> marked D (table X Y) (ofPair (opposite z)))
   (fun _ _=> marked.available ..) (fun _ hx=> (qZ21 (by positivity)).mpr (hh _ hx))
  intro z h₀ w h₁ i hi hj
  obtain ⟨a,ha,h₂,rfl⟩:=marked_iff.mp hi
  obtain ⟨b,hb,h₃,h₄⟩:=marked_iff.mp hj
  obtain ⟨a',ha',rfl⟩:=qZ7.mp (d ha)
  obtain ⟨b',hb',rfl⟩:=qZ7.mp (d hb)
  exact ht _ (hf h₀) _ (hf h₁) (hg _ h₀ _ h₁) _ ha' h₂ _ hb' h₃
   (congrArg (fun i=> i.1.1) h₄.symm) (congrArg (fun i=> i.1.2) h₄.symm)
 rw [← qZ11,qZ21 (by positivity)] at hp
 exact qZ9 (by linarith only [hp]) hr
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z H T R s:ℝ} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ}
structure Both (P:Finset ℂ) (H:ℝ) (A:Finset Cmp):Prop where
 direct:Good P H A
 other:Good P H (A.image opposite)
lemma Both.mono (b:Both P H A) {F} (hf:F⊆A):Both P H F:=
 ⟨b.direct.mono hf,b.other.mono (qZ33 _ hf)⟩
lemma Both.flip (b:Both P H A):Good P H (A.image Cells.flip):=by
 rw [show A.image Cells.flip=(A.image opposite).image backwards by rw [image_image]; rfl]
 exact b.other.back
structure Link (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ):Prop where
 direct:aligned A X Y
 back:aligned (A.image backwards) X Y
 other:aligned (A.image opposite) X Y
 flip:aligned (A.image Cells.flip) X Y
set_option maxHeartbeats 1600000 in
lemma Link.inj (b:Link A X Y) (ha:A⊆Motion.all P)
  {F:Finset Cmp} (hf:F⊆A)
  (hg:∀ z∈F,∀ w∈F,ofPair z=ofPair w):
  (F.image (fun z=> (table X Y (left z),table X Y (right z)))).card≤
   (F.image (fun z=> (X z.1.1,X z.1.2))).card:=by
 apply qZ16 (fun i=> (i.1.1.1,i.2.1.1))
 ·intro i hi
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  exact qZ5 _ hz
 ·intro i hi j hj he
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
  obtain ⟨w,hw,rfl⟩:=qZ7.mp hj
  change (X z.1.1,X z.1.2)=(X w.1.1,X w.1.2) at he
  obtain ⟨ex,ey⟩:=Prod.mk.inj he
  have h₀:=(b.direct _ (hf hz) _ (hf hw) (hg _ hz _ hw)).mp ex
  have h₁:=(b.back _ (qZ5 _ (hf hz)) _ (qZ5 _ (hf hw))
   (by rw [backwards_motion (ha (hf hz)),backwards_motion (ha (hf hw)),hg _ hz _ hw])).mp
   ey
  exact Prod.ext (Prod.ext (Prod.ext ex h₀) rfl)
   (Prod.ext (Prod.ext ey h₁) rfl)
def rare (A:Finset Cmp) (X:ℂ→ι) (t:Cmp→α) (M:ℝ):=
 ∀ F⊆A,(∀ x∈F,∀ y∈F,t x=t y)→
  ((F.image (fun z=> (X z.1.1,X z.1.2))).card:ℝ)≤M
set_option maxHeartbeats 1600000 in
lemma Range.patterns (h:Range P H R Z) (a:Good P H A)
  {F D:Finset Cmp} {t:Cmp→α} (b:Link A X Y)
  (s:Sides P U V D) (d:D⊆A.image opposite)
  (hm:∀ z∈D,balanced R Z P.card (freq U X (X z.1.1)))
  (he:∀ z∈D,fit U V X Y Z z)
  (ht:assigns A X Y t) (hf:F⊆A)
  (hh:∀ z∈F,R≤((marked D (table X Y) (ofPair (opposite z))).card:ℝ)*Z^5)
  (hw:rare A X t (R/Z^23)) (g:Motion):
  ((Local.patterns F g (table X Y) (table X Y)).card:ℝ)*(Z^5/R)^2≤(Z⁻¹)^2:=by
 have hr:=h.pos
 have hz:=h.zpos
 let J:=groupAt F g
 have hj:J⊆A:=(qZ4 ..).trans hf
 have h₁:∀ z∈J,∀ w∈J,ofPair z=ofPair w:=
  fun _ hx _ hy=> (qZ2.mp hx).2.trans (qZ2.mp hy).2.symm
 have hi:=h.keys s d hm he ht hj h₁ (fun _ hz=> hh _ (qZ2.mp hz).1)
 have hk:=Spatial.image_by (fun z=> (X z.1.1,X z.1.2)) hi (by positivity:0≤R/Z^23)
  (fun T hT=> hw T (hT.trans hj))
 have hl:=(Nat.cast_le.mpr (b.inj a.all hj h₁)).trans hk
 apply le_trans (qZ0 hl (qZ32 (Z^5/R)))
 exact le_of_eq (by field_simp)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H T R:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ}
lemma retain_sub {β γ:Type*} [DecidableEq γ] {F:Finset β} {J:Finset γ} {d:ℝ}
  {φ:β→γ} (hi:Function.Injective φ) (hj:J⊆F.image φ)
  (hb:((F.image φ).card:ℝ)≤J.card+d):
  ∃ T⊆F,(∀ z∈T,φ z∈J)∧(F.card:ℝ)≤T.card+d:=by
 refine ⟨F.filter fun x=> φ x∈J,qZ4 ..,fun _ hz=> (qZ2.mp hz).2,?_⟩
 rw [← qZ13 F hi]
 apply hb.trans
 rw [← qZ13 _ hi]
 gcongr
 intro y hy
 obtain ⟨x,hx,rfl⟩:=qZ7.mp (hj hy)
 exact qZ5 _ (qZ2.mpr ⟨hx,hy⟩)
set_option maxHeartbeats 1600000 in
lemma Range.rare_cost (h:Range P H R Z) (r:Regular P C H)
  (a:Both P H A) (b:Link A X Y)
  (hl:∀ z∈A,balanced R Z P.card (freq P X (X z.1.1)))
  (hr:∀ z∈A,balanced R Z P.card (freq P X (X z.1.2)))
  {t:Cmp→α} (ht:assigns A X Y t) (hw:rare A X t (R/Z^23)):
  (A.card:ℝ)≤352*Z⁻¹*scale P C:=by
 have hz:=h.zpos
 obtain ⟨D,hd,he,h₀⟩:=trim_fit r a.other a.other.sides b.other h.base
  (fun z hz=> by
   obtain ⟨w,hw,rfl⟩:=qZ7.mp hz
   exact h.alloc (hl w hw))
 have hm:∀ z∈D,balanced R Z P.card (freq P X (X z.1.1)):=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=qZ7.mp (hd hz)
  exact hl w hw
 obtain ⟨J,hj,hh,h₁⟩:=h.dense r (a.other.mono hd) (a.other.sides.mono hd) (b.other.mono hd) hm
 obtain ⟨T,hT,ht',h₂⟩:=retain_sub opposite_injective (hj.trans hd) (h₀.trans ((qZ44 h₁ le_rfl).trans_eq (add_assoc ..)))
 obtain ⟨E,hE,h₃,h₄⟩:=trim_fit r (a.direct.mono hT) (a.direct.sides.mono hT)
  (b.direct.mono hT) h.base (fun _ hx=> h.alloc (hl _ (hT hx)))
 have ha:=a.direct.mono (hE.trans hT)
 obtain ⟨F,hF,h₅,h₆⟩:=retain_image (F:=E) backwards_injective (fit P P X Y Z)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>
   fit_exceptions r (ha.back.mono hs) (ha.back.sides.mono hs)
    (b.back.mono (hs.trans (qZ33 _ (hE.trans hT)))) h.base (by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=qZ7.mp (hs hz)
      exact h.alloc (hr _ (hT (hE hw))))
 have hf:=hF.trans (hE.trans hT)
 have h₇:(F.card:ℝ)≤96*Z⁻¹*scale P C:=by
  have h₈:=(ha.mono hF).sides
  apply patterns_cost (f:=table X Y) (k:=table X Y) r (ha.mono hF) h.bins (by positivity)
   h₈.sub h₈.sub h₈.left_mem (fun _ hx=>
    (mem_matchesOf.mp (right_mem (a.direct.all (hf hx)))).1)
  ·exact fun _ hx=> h.cell_small (hl _ (hf hx)) (h₃ _ (hF hx))
  ·exact fun z hx=> h.cell_small (z:=backwards z) (hr _ (hf hx)) (h₅ _ hx)
  ·exact fun g _=> h.patterns a.direct b (a.other.sides.mono hd) hd hm he ht hf
    (fun _ hx=> hh _ (ht' _ (hE (hF hx)))) hw g
 linarith only [h₂,h₄,h₆,h₇]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {p:Seg} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {X Y:ℂ→ι}
structure Affine (A:Finset Cmp) (X Y:ℂ→ι) where
 linear:Motion→ι ≃+ι
 shift:Motion→ι
 first:∀ z∈A,Y z.2.1=linear (ofPair z) (X z.1.1)+shift (ofPair z)
 last:∀ z∈A,Y z.2.2=linear (ofPair z) (X z.1.2)+shift (ofPair z)
 across:∀ z∈A,Y z.2.2= -linear (ofPair z) (X z.1.1)+shift (ofPair (opposite z))
 cross:∀ z∈A,Y z.2.1= -linear (ofPair z) (X z.1.2)+shift (ofPair (opposite z))
 same:∀ z∈A,∀ w∈A,ofPair (opposite z)=ofPair (opposite w)→
  linear (ofPair z)=linear (ofPair w)
set_option maxHeartbeats 1600000 in
lemma Affine.link (a:Affine A X Y) (h:A⊆Motion.all P):Link A X Y:=by
 constructor
 ·intro z hz w hw he
  rw [a.first _ hz,a.first _ hw,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hz
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hw
  rw [backwards_motion (h hx),backwards_motion (h hy)] at he
  change X x.1.2=X y.1.2 ↔ Y x.2.2=Y y.2.2
  rw [a.last _ hx,a.last _ hy,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hz
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hw
  change X x.1.1=X y.1.1 ↔ Y x.2.2=Y y.2.2
  rw [a.across _ hx,a.across _ hy,a.same _ hx _ hy he,he,add_left_inj,
   neg_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hz
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hw
  rw [Cells.flip,Cells.flip,backwards_motion (opposite_mem (h hx)),
   backwards_motion (opposite_mem (h hy))] at he
  change X x.1.2=X y.1.2 ↔ Y x.2.1=Y y.2.1
  rw [a.cross _ hx,a.cross _ hy,a.same _ hx _ hy he,he,add_left_inj,
   neg_inj,EmbeddingLike.apply_eq_iff_eq]
def sumLabel (X:ℂ→ι) (z:Cmp):=X z.1.1+X z.1.2
lemma Affine.sum (a:Affine A X Y) (hz:z∈A):
  a.linear (ofPair z) (sumLabel X z)=
   a.shift (ofPair (opposite z)) - a.shift (ofPair z):=by
 unfold sumLabel
 rw [map_add]
 have h:=(a.first _ hz).symm.trans (a.cross _ hz)
 linear_combination (norm:=abel) h
lemma Affine.assigned (a:Affine A X Y):assigns A X Y (sumLabel X):=by
 intro z hz w hw he u hu hu' v hv hv' hx hy
 rw [a.across _ hu,a.across _ hv,a.same _ hu _ hz hu',a.same _ hv _ hw hv',hu',hv',he,hx,
  add_right_inj] at hy
 apply (a.linear (ofPair z)).injective
 rw [a.sum hz,he,a.sum hw,hy]
def popular (D E:Finset ι) (M:ℝ):=
 (D+E).filter fun t=> M≤ freq (D ×ˢ E) (fun p=> p.1+p.2) t
lemma rare_of_avoids {D E:Finset ι} {M:ℝ}
  (hx:∀ z∈A,X z.1.1∈D) (hy:∀ z∈A,X z.1.2∈E)
  (ht:∀ z∈A,sumLabel X z ∉ popular D E M) (hm:0≤M):
  rare A X (sumLabel X) M:=by
 intro F hf h
 rcases F.eq_empty_or_nonempty with hF|⟨z,hz⟩
 ·simpa [hF]
 have hh:freq (D ×ˢ E) (fun p=> p.1+p.2) (sumLabel X z)≤M:=
  qZ34 fun he=> ht _ (hf hz) (qZ2.mpr ⟨qZ47 (hx _ (hf hz))
   (hy _ (hf hz)),he⟩)
 apply le_trans _ hh
 apply Nat.cast_le.mpr
 apply qZ6
 intro i hi
 obtain ⟨w,hw,rfl⟩:=qZ7.mp hi
 exact qZ2.mpr ⟨qZ3.mpr ⟨hx _ (hf hw),hy _ (hf hw)⟩,h _ hw _ hz⟩
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {H:ℝ} {p:Seg} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι:Type*} [DecidableEq ι]
inductive Tiled:Finset Seg→ℝ→Prop where
 | rect (U V:Finset ℂ):Tiled (U ×ˢ V) 1
 | empty:Tiled ∅ 0
 | join {D E:Finset Seg} {x y:ℝ}:
   Tiled D x→Tiled E y→Disjoint D E→Tiled (D ∪ E) (x+y)
 | mono {D:Finset Seg} {x y:ℝ}:Tiled D x→x≤y→Tiled D y
variable {K Q W d:ℝ} {I:Finset ι} {F:ι→ Finset Seg}
lemma Tiled.biUnion (ho:(I:Set ι).PairwiseDisjoint F)
  (h:∀ i∈I,Tiled (F i) K):Tiled (I.biUnion F) (I.card*K):=by
 induction I using Finset.induction_on with
 | empty=> simpa using Tiled.empty
 | @insert i I hi ih=>
  rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  apply Tiled.join (h i (mem_insert_self ..))
   (ih (fun _ hx _ hy=> ho (qZ65 hx) (qZ65 hy)) (fun _ hx=> h _ (qZ65 hx)))
  rw [disjoint_biUnion_right]
  exact fun j hj=> ho (mem_insert_self ..) (qZ65 hj) (by rintro rfl; exact hi hj)
lemma Tiled.by_first (X:ℂ→ι) (p:ι→ℂ→Prop):
  Tiled ((U ×ˢ V).filter fun t=> p (X t.1) t.2) (U.image X).card:=by
 let F:=fun i=> (U.filter fun u=> X u=i) ×ˢ V.filter (p i)
 have ho:(U.image X:Set ι).PairwiseDisjoint F:=by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro t ht ht'
  exact hij (((qZ2.mp (qZ3.mp ht).1).2).symm.trans
   (qZ2.mp (qZ3.mp ht').1).2)
 have he:((U ×ˢ V).filter fun t=> p (X t.1) t.2)=(U.image X).biUnion F:=by
  ext t
  simp only [F,qZ2,qZ3,mem_biUnion]
  exact ⟨fun h=> ⟨_,qZ5 _ h.1.1,⟨h.1.1,rfl⟩,h.1.2,h.2⟩,
   by rintro ⟨i,-,⟨hx,rfl⟩,hy,hp⟩; exact ⟨⟨hx,hy⟩,hp⟩⟩
 rw [he]
 simpa only [mul_one] using Tiled.biUnion ho (fun _ _=> Tiled.rect _ _)
def Many (P:Finset ℂ) (H d:ℝ) (D E:Finset Seg):=
 ∃ A:Finset Cmp,Both P H A∧(∀ z∈A,z.1∈D)∧
  (∀ z∈A,z.2∈E)∧d < A.card
def RectLaw (P:Finset ℂ) (H K W d:ℝ):Prop:=
 ∀ D⊆P ×ˢ P,Tiled D K→(P.card:ℝ)^2≤W*D.card→Many P H d D D
def Tests (P:Finset ℂ) (H K Q d:ℝ) (D:Finset Seg)
  (I:Finset ι) (F:ι→ Finset Seg):=
 ∀ E⊆D,Tiled E K→(D.card:ℝ)≤Q*E.card→∃ j∈I,Many P H d E (F j)
lemma Both.target (b:Both P H A) {E F:Finset Seg}
  (hs:∀ z∈A,z.1∈E) (ht:∀ z∈A,z.2∈F)
  (h:¬Many P H d E F):(A.card:ℝ)≤ d:=
 le_of_not_gt fun he=> h ⟨A,b,hs,ht,he⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {H T B s:ℝ} {p:Seg} {z:Cmp} {E:Finset Seg} {A:Finset Cmp} {G:Finset Motion} {ι:Type*} [DecidableEq ι]
variable {M K Q W d J:ℝ} {I:Finset ι} {F F':ι→ Finset Seg}
lemma cover_cost {β:Type*} {T:Finset β}
  (p:ι→β→Prop) (hi:∀ x∈T,∃ i∈I,p i x)
  (he:∀ i∈I,∀ E⊆T,(∀ x∈E,p i x)→(E.card:ℝ)≤ d):
  (T.card:ℝ)≤I.card*d:=by
 let G i:=T.filter (p i)
 have hs:T⊆I.biUnion G:=by
  intro x hx
  obtain ⟨i,hj,hk⟩:=hi x hx
  exact mem_biUnion.mpr ⟨i,hj,qZ2.mpr ⟨hx,hk⟩⟩
 apply (Nat.cast_le.mpr ((qZ6 hs).trans card_biUnion_le)).trans
 rw [Nat.cast_sum,← nsmul_eq_mul,← qZ29]
 exact qZ12 fun i h=> he i h _ (qZ4 ..) (fun _ ht=> (qZ2.mp ht).2)
lemma Many.localize (h:Many P H M (I.biUnion F) (I.biUnion F'))
  (hm:(I.card:ℝ)^2*d≤M):
  ∃ i∈I,∃ j∈I,Many P H d (F i) (F' j):=by
 obtain ⟨A,a,hs,ht,ha⟩:=h
 by_contra! h
 apply ha.not_ge
 apply le_trans _ hm
 rw [sq,qZ23]
 apply cover_cost (fun i z=> z.1∈F i) (fun _ hz=> mem_biUnion.mp (hs _ hz))
 intro i hi B hb he
 apply cover_cost (fun j z=> z.2∈F' j) (fun _ hz=> mem_biUnion.mp (ht _ (hb hz)))
 intro j hj E hE h'
 exact (a.mono (hE.trans hb)).target (fun _ hz=> he _ (hE hz)) h' (h _ hi _ hj)
set_option maxHeartbeats 1600000 in
lemma RectLaw.select (l:RectLaw P H K W M)
  (ho:(I:Set ι).PairwiseDisjoint F)
  (hu:∀ i∈I,F i⊆P ×ˢ P)
  (hd:0≤ d) (hk:0≤J) (hw:0≤W) (hq:0 < Q)
  (h₁:(I.card:ℝ)^2*d≤M) (h₂:(I.card:ℝ)*J≤K)
  (hm:0≤B)
  (h₃:(P.card:ℝ)^2*Q≤W*(∑ i∈I,((F i).card:ℝ)) - W*I.card*B):
  ∃ i∈I,B≤(F i).card∧Tests P H J Q d (F i) I F:=by
 by_contra! h
 have h₀:∀ i∈I,∃ E⊆F i,Tiled E J∧(↑(F i).card:ℝ)≤Q*E.card+B∧
   ∀ j∈I,¬Many P H d E (F j):=by
  intro i hi
  by_cases hb:B≤(F i).card
  ·have hh:=h i hi hb
   unfold Tests at hh
   push Not at hh
   obtain ⟨E,hE,ht,he,hj⟩:=hh
   exact ⟨E,hE,ht,he.trans (qZ43 hm),hj⟩
  ·refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (qZ34 hb),?_⟩
   rintro j _ ⟨A,-,he,-,hA⟩
   have:=eq_empty_of_forall_notMem (s:=A) fun z hz=> notMem_empty _ (he z hz)
   rw [this,qZ49,Nat.cast_zero] at hA
   exact hd.not_gt hA
 choose! E he ht ha hj using h₀
 have ho':(I:Set ι).PairwiseDisjoint E:=ho.mono_on fun _ hi=> he _ hi
 have hs:I.biUnion E⊆P ×ˢ P:=
  biUnion_subset.mpr fun _ hi=> (he _ hi).trans (hu _ hi)
 have hx:=l _ hs ((Tiled.biUnion ho' ht).mono h₂)
 have ha':=qZ12 ha
 rw [qZ45,← mul_sum,qZ29,nsmul_eq_mul] at ha'
 have hf:(P.card:ℝ)^2≤W*(I.biUnion E).card:=by
  rw [card_biUnion ho',Nat.cast_sum]
  exact qZ9 (by linarith only [h₃,qZ1 ha' hw]) hq
 have hl:Many P H M (I.biUnion E) (I.biUnion F):=by
  obtain ⟨A,a,hu,hv,hA⟩:=hx hf
  exact ⟨A,a,hu,fun _ hz=> biUnion_mono he (hv _ hz),hA⟩
 obtain ⟨i,hi,j,hj',hij⟩:=hl.localize h₁
 exact hj i hi j hj' hij
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {C H B:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {α:Type*} [DecidableEq α]
variable {K W d:ℝ}
lemma Regular.trim (r:Regular P C H) (ha:A⊆Motion.all P):
  ∃ B⊆A,Both P H B∧(A.card:ℝ)≤B.card+128*C*P.card^3*log H:=by
 obtain ⟨F,hf,hf',hf''⟩:=retain (F:=A) (fun z=> Middle P H (ofPair z))
  (d:=64*C*P.card^3*log H) fun _ h=> r.sparse.outside r.pos r.size (h.trans ha)
 obtain ⟨B,hb,hb',hb''⟩:=retain_image (F:=F) opposite_injective
  (fun z=> Middle P H (ofPair z)) (d:=64*C*P.card^3*log H)
  (fun _ h=> r.sparse.outside r.pos r.size
   (fun _ hz=> by obtain ⟨z,hz',rfl⟩:=qZ7.mp (h hz); exact opposite_mem (ha (hf hz'))))
 refine ⟨B,hb.trans hf,⟨⟨(hb.trans hf).trans ha,fun _ h=> hf' _ (hb h)⟩,?_⟩,
  by linarith only [hf'',hb'']⟩
 constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩:=qZ7.mp hz
 ·exact opposite_mem (ha (hf (hb ht)))
 ·exact hb' _ ht
def Inner (P:Finset ℂ) (D:Finset Seg):=D ∩ P.offDiag
lemma many_of_bound (r:Regular P C H)
  (h:d+128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card):
  Many P H d D D:=by
 obtain ⟨A,ha,hb,hs⟩:=r.trim (comparisons_mono (qZ52 (s₁:=D) (s₂:=P.offDiag)) _)
 exact ⟨A,hb,fun _ hz=> (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
  fun _ hz=> (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩
lemma card_inner (hs:D⊆P ×ˢ P):
  (D.card:ℝ)≤(Inner P D).card+P.card:=by
 have hh:D \ P.offDiag⊆P.diag:=by
  intro p hp
  obtain ⟨hp,hn⟩:=qZ24.mp hp
  obtain ⟨hx,hy⟩:=qZ3.mp (hs hp)
  exact mem_diag.mpr ⟨hx,by_contra fun he=> hn (qZ14.mpr ⟨hx,hy,he⟩)⟩
 have h:=qZ6 hh
 rw [diag_card] at h
 unfold Inner
 have he:=card_sdiff_add_card_inter D P.offDiag
 exact_mod_cast (show D.card≤(D ∩ P.offDiag).card+P.card by omega)
set_option maxHeartbeats 1600000 in
lemma rectangle_cs (hn:0 < P.card) (hp:ratio P≤1)
  (hs:D⊆P ×ˢ P) (hw:0≤W)
  (ha:(P.card:ℝ)^2≤W*D.card) (hb:2*W≤P.card):
  (P.card:ℝ)^3*√(L P.card)≤4*W^2*(comparisons (Inner P D) lengthOf).card:=by
 have h₀:(P.card:ℝ)^2≤2*W*(Inner P D).card:=by
  linarith only [ha,qZ1 (card_inner hs) hw,
   qZ0 hb (Nat.cast_nonneg (α:=ℝ) P.card)]
 have h₁:=comparisons_cs (S:=Inner P D) (f:=lengthOf) (B:=distanceSet P)
  fun p h=> qZ5 _ (mem_inter.mp h).2
 have h₂:((Inner P D).card:ℝ)^2≤
   distinctDistances P*(comparisons (Inner P D) lengthOf).card:=by exact_mod_cast h₁
 unfold ratio at hp
 rw [qZ21 (by positivity),one_mul] at hp
 have h₃:=qZ0 (qZ10 (qZ32 _) h₀ 2) (sqrt_nonneg (L P.card))
 apply qZ20 _ (Nat.cast_pos.mpr hn:(0:ℝ) < P.card)
 linarith only [h₃,qZ0 h₂ (by positivity:0≤W^2*√(L P.card)),
  qZ0 hp
   (by positivity:0≤W^2*(comparisons (Inner P D) lengthOf).card)]
lemma Regular.first (r:Regular P C H) (hp:ratio P≤1)
  (hw:0≤W) (hb:2*W≤P.card)
  (he:4*W^2*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3*√(L P.card)):
  RectLaw P H K W d:=by
 intro D hs _ ha
 apply many_of_bound r
 exact lt_of_mul_lt_mul_left (he.trans_le (rectangle_cs r.nonempty hp hs hw ha hb)) (by positivity)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H B:ℝ} {p:Seg} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {x y t d:ℝ}
def shield (P:Finset ℂ) (H Z x y:ℝ):=
 2*P.card*Z^2≤ H*(x+y)→comparable Z x y
def near (P:Finset ℂ) (H Z x y:ℝ):=
 2*P.card*Z^6≤ H*x→x≤Z^8*y
lemma shield.near (r:Regular P C H) (hz:2≤Z) (hx:0≤x) (hy:0≤y)
  (ht:0≤t) (h:shield P H Z x t) (h':shield P H Z y t):near P H Z x y:=by
 have hp:0 < Z:=by linarith
 have hh:0 < H:=by linarith [r.size]
 intro ha
 have h₁:=(h (by
  linarith only [ha,qZ42 hh.le ht,
   qZ1 (qZ8 (by linarith:1≤Z) (show (2:ℕ)≤6 by decide))
    (Nat.cast_nonneg (α:=ℝ) P.card)])).1
 have h₂:=(h' (by
  apply qZ20 _ (by positivity:0 < Z^4)
  linarith only [ha,qZ1 h₁ hh.le,
   qZ42 (by positivity:0≤Z^4*H) hy])).2
 linarith only [h₁,qZ1 h₂ (by positivity:0≤Z^4)]
def protect (P:Finset ℂ) (H Z:ℝ) (X:ℂ→ι) (Y:ℂ→κ) (z:Cmp):=
 shield P H Z (freq P X (X z.1.1)) (freq P Y (Y z.2.1))
lemma protection_cost (r:Regular P C H) (a:Good P H A)
  (b:aligned A X Y) (hz:2≤Z)
  (he:∀ z∈A,¬protect P H Z X Y z):
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hp:0 < Z:=by linarith
 apply skew_cost r a a.sides b (by positivity) (Zsmall hz)
 ·exact fun _ hx=> skew_of_not_comparable (fun h=> he _ hx (fun _=> h)) hp
 ·intro z hx
  apply allowance r hp _ le_rfl
  exact of_not_not fun h=> he _ hx fun hc=> False.elim (h hc)
def close (P:Finset ℂ) (H Z:ℝ) (X:ℂ→ι) (p:Seg):=
 near P H Z (freq P X (X p.1)) (freq P X (X p.2))∧
 near P H Z (freq P X (X p.2)) (freq P X (X p.1))
lemma some_close (r:Regular P C H) (a:Both P H A) (b:Link A X Y)
  (hz:2≤Z) (h:128*Z⁻¹*scale P C < A.card):
  ∃ z∈A,close P H Z X z.1:=by
 obtain ⟨F,hF,he,h₀⟩:=retain (protect P H Z X Y) (F:=A)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>
   protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
 obtain ⟨B,hB,hf,h₁⟩:=retain_image
  (F:=F) Cells.flip_inj (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=> protection_cost r
   (a.flip.mono (hs.trans (qZ33 _ hF))) (b.flip.mono (hs.trans (qZ33 _ hF))) hz
 have hp:0 < (B.card:ℝ):=by linarith only [h,h₀,h₁]
 obtain ⟨z,hz'⟩:=card_pos.mp (Nat.cast_pos.mp hp)
 exact ⟨z,hF (hB hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..) (freq_nonneg ..)
  (he _ (hB hz')) (hf _ hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..)
   (freq_nonneg ..) (hf _ hz') (he _ (hB hz'))⟩
variable {K Q:ℝ} {I:Finset α} {F:α→ Finset Seg}
def AlignedOn (P:Finset ℂ) (H:ℝ) (D:Finset Seg) (X:ℂ→ι)
  (I:Finset α) (F:α→ Finset Seg):=
 ∀ i∈I,∀ A:Finset Cmp,Both P H A→(∀ z∈A,z.1∈D)→
  (∀ z∈A,z.2∈F i)→∃ Y:ℂ→ι,Link A X Y
lemma Tests.near (r:Regular P C H) (test:Tests P H K Q d D I F)
  (hb:AlignedOn P H D X I F) (hz:2≤Z) (h:128*Z⁻¹*scale P C≤ d)
  (he:E⊆D) (ht:Tiled E K) (ha:(D.card:ℝ)≤Q*E.card):
  ∃ p∈E,close P H Z X p:=by
 obtain ⟨i,hi,A,a,hl,hr,h₀⟩:=test E he ht ha
 obtain ⟨Y,b⟩:=hb i hi A a (fun _ hx=> he (hl _ hx)) hr
 obtain ⟨z,hz,hc⟩:=some_close r a b hz (h.trans_lt h₀)
 exact ⟨_,hl _ hz,hc⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {T R s:ℝ} {p:Seg} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {K Q M x:ℝ} {f:ι→ℝ} {I J:Finset ι}
structure Median (I:Finset ι) (f:ι→ℝ) (x:ℝ):Prop where
 value:x∈I.image f
 below:(I.card:ℝ)≤2*((I.filter fun i=> f i≤x).card:ℝ)
 above:(I.card:ℝ)≤2*((I.filter fun i=> x≤ f i).card:ℝ)
set_option maxHeartbeats 1600000 in
lemma exists_median (hi:I.Nonempty) (f:ι→ℝ):∃ x,Median I f x:=by
 let T:=I.filter fun i=> (I.card:ℝ)≤2*((I.filter fun j=> f i≤ f j).card:ℝ)
 have ht:T.Nonempty:=by
  obtain ⟨a,ha,h⟩:=I.exists_min_image f hi
  exact ⟨a,qZ2.mpr ⟨ha,by rw [filter_true_of_mem h]; linarith [Nat.cast_nonneg (α:=ℝ) I.card]⟩⟩
 obtain ⟨a,ha,h⟩:=T.exists_max_image f ht
 refine ⟨f a,qZ5 _ (qZ2.mp ha).1,?_,(qZ2.mp ha).2⟩
 by_contra! h'
 let J:=I.filter fun i=> ¬f i≤ f a
 have hj:(I.card:ℝ) < 2*(J.card:ℝ):=by
  have he:=congrArg (Nat.cast (R:=ℝ)) (qZ22 (s:=I) fun i=> f i≤ f a)
  rw [Nat.cast_add] at he
  unfold J
  linarith
 have hp:0 < (J.card:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) I.card]
 obtain ⟨b,hb,h₀⟩:=J.exists_min_image f (card_pos.mp (Nat.cast_pos.mp hp))
 apply (qZ2.mp hb).2
 apply h
 apply qZ2.mpr
 refine ⟨(qZ2.mp hb).1,hj.le.trans ?_⟩
 gcongr
 exact fun j hj=> qZ2.mpr ⟨(qZ2.mp hj).1,h₀ _ hj⟩
def Few (I:Finset ι) (Q M:ℝ) (p:ι→Prop):=
 ∀ J⊆I,(∀ i∈J,p i)→Q*J.card≤M*I.card
def Most (I:Finset ι) (Q M:ℝ) (p:ι→Prop):=
 Few I Q M (fun i=> ¬p i)
variable {p₁ p₂:ι→Prop}
lemma Few.mono (h:Few I Q M p₁) (he:∀ i∈I,p₂ i→p₁ i):Few I Q M p₂:=
 fun J hj ht=> h J hj fun i hi=> he i (hj hi) (ht i hi)
lemma Most.mono (h:Most I Q M p₁) (he:∀ i∈I,p₁ i→p₂ i):Most I Q M p₂:=
 Few.mono h fun i hi hn h=> hn (he _ hi h)
lemma Few.union (h:Few I Q M p₁) (h':Few I Q K p₂):
  Few I Q (M+K) (fun i=> p₁ i ∨ p₂ i):=by
 intro J hj h₀
 have ha:=h _ ((qZ4 p₁ J).trans hj) fun _ hx=> (qZ2.mp hx).2
 have hb:=h' _ ((qZ4 (fun i=> ¬p₁ i) J).trans hj)
  fun _ hx=> (h₀ _ (qZ2.mp hx).1).resolve_left (qZ2.mp hx).2
 rw [← qZ22 (s:=J) p₁,Nat.cast_add,mul_add,add_mul]
 exact qZ44 ha hb
lemma Most.inter (h:Most I Q M p₁) (h':Most I Q K p₂):
  Most I Q (M+K) (fun i=> p₁ i∧p₂ i):=
 (Few.union h h').mono fun _ _ hn=> or_iff_not_imp_left.mpr fun he h'=> hn ⟨of_not_not he,h'⟩
lemma Most.size (h:Most I Q M p₁) [DecidablePred p₁]:
  (Q-M)*I.card≤Q*(I.filter p₁).card:=by
 have hb:=h _ (qZ4 (fun i=> ¬p₁ i) I) fun _ hx=> (qZ2.mp hx).2
 have hh:=congrArg (Nat.cast (R:=ℝ)) (qZ22 (s:=I) p₁)
 rw [Nat.cast_add] at hh
 linarith only [hb,congrArg (Q*·) hh]
lemma Most.half (h:Most I Q M p₁) [DecidablePred p₁] (hq:0 < Q) (he:2*M≤Q):
  (I.card:ℝ)≤2*((I.filter p₁).card:ℝ):=
 qZ20 (by linarith only [h.size,qZ0 he (Nat.cast_nonneg (α:=ℝ) I.card)]) hq
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H T:ℝ} {D E:Finset Seg} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {f:ℂ→ℝ} {K Q d x v y:ℝ} {X:ℂ→ι} {I:Finset α} {F:α→ Finset Seg}
def hits (P U V:Finset ℂ) (H Z Q:ℝ) (f:ℂ→ℝ):=
 ∀ E⊆U,(U.card:ℝ)≤Q*E.card→
  ∀ T⊆V,(V.card:ℝ)≤Q*T.card→
  ∃ u∈E,∃ v∈T,near P H Z (f u) (f v)∧near P H Z (f v) (f u)
def loads (P:Finset ℂ) (X:ℂ→ι) (x:ℂ):=freq P X (X x)
lemma Tests.hits (r:Regular P C H) (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:AlignedOn P H (U ×ˢ V) X I F) (hz:2≤Z) (h:128*Z⁻¹*scale P C≤ d)
  (hk:1≤K) (hq:0≤Q):
  Local.hits P U V H Z Q (loads P X):=by
 intro E he he' T ht ht'
 have ha:((U ×ˢ V).card:ℝ)≤Q^2*(E ×ˢ T).card:=by
  simp only [qZ15,Nat.cast_mul]
  exact (qZ28 he' ht' (by positivity) (by positivity)).trans_eq (by ring)
 obtain ⟨⟨x,y⟩,hp,hc⟩:=test.near r hb hz h (product_subset_product he ht)
  ((Tiled.rect E T).mono hk) ha
 exact ⟨x,(qZ3.mp hp).1,y,(qZ3.mp hp).2,hc⟩
lemma hits.symm (h:hits P U V H Z Q f):hits P V U H Z Q f:=by
 intro E he he' T ht ht'
 obtain ⟨x,hx,y,hy,h₀,h₁⟩:=h T ht ht' E he he'
 exact ⟨y,hy,x,hx,h₁,h₀⟩
def Band (Z v x:ℝ):=v≤Z*x∧x≤Z*v
set_option maxHeartbeats 1600000 in
lemma hits.limits (h:hits P U V H Z Q f) (hh:0 < H)
  {E T:Finset ℂ} (he:E⊆U) (he':(U.card:ℝ)≤Q*E.card)
  (ht:T⊆U) (ht':(U.card:ℝ)≤Q*T.card)
  (hx:∀ u∈E,f u≤x) (hy:∀ u∈T,y≤ f u)
  (hy':2*P.card*Z^6≤ H*y) (hx':2*P.card*Z^6≤ H*(Z^8*x)):
  Most V Q 2 (fun u=> y≤Z^8*f u∧f u≤Z^8*x):=by
 have ha:Most V Q 1 (fun u=> y≤Z^8*f u):=by
  intro D hd hd'
  rw [one_mul]
  by_contra! ha
  obtain ⟨a,ha,b,hb,h₁,-⟩:=h T ht ht' D hd ha.le
  have h₂:=hy _ ha
  exact hd' _ hb (h₂.trans (h₁ (hy'.trans (qZ1 h₂ hh.le))))
 have hb:Most V Q 1 (fun u=> f u≤Z^8*x):=by
  intro D hd hd'
  rw [one_mul]
  by_contra! hb
  obtain ⟨a,ha,b,hb,-,h₁⟩:=h E he he' D hd hb.le
  have h₂:=qZ34 (hd' _ hb)
  exact hd' _ hb ((h₁ (hx'.trans (qZ1 h₂ hh.le))).trans
   (qZ1 (hx _ ha) (by positivity)))
 simpa only [one_add_one_eq_two] using ha.inter hb
set_option maxHeartbeats 1600000 in
lemma hits.bands (h:hits P U V H Z Q f) (hh:0 < H) (hz:2≤Z)
  (hq:4≤Q) (hf:Median U f v) (hv:2*P.card*Z^14≤ H*v):
  Most U Q 2 (fun u=> Band (Z^16) v (f u))∧
  Most V Q 2 (fun u=> Band (Z^16) v (f u)):=by
 have hp:0 < Z:=by linarith
 have hv':0≤v:=nonneg_of_mul_nonneg_right ((by positivity:0≤2*P.card*Z^14).trans hv) hh
 have hz':1≤Z:=by linarith
 have hx:2*P.card*Z^6≤ H*v:=le_trans (by gcongr; norm_num) hv
 have ht:∀ (k:ℕ),2*P.card*Z^6≤ H*(Z^k*v):=fun k=>
  hx.trans (qZ1 (le_mul_of_one_le_left hv' (qZ37 hz')) hh.le)
 have he:Most V Q 2 (fun u=> Band (Z^8) v (f u)):=
  h.limits hh (qZ4 ..)
   (hf.below.trans (qZ0 (by linarith:2≤Q) (Nat.cast_nonneg _)))
   (qZ4 ..) (hf.above.trans
    (qZ0 (by linarith:2≤Q) (Nat.cast_nonneg _)))
   (fun _ hx=> (qZ2.mp hx).2) (fun _ hx=> (qZ2.mp hx).2) hx (ht 8)
 have hV:=(he.half (by linarith) (by linarith)).trans
  (qZ0 (by linarith:2≤Q) (Nat.cast_nonneg _))
 have hx':2*P.card*Z^6≤ H*(v/Z^8):=by
  rw [← qZ11,qZ25 (by positivity)]
  linarith only [hv]
 have ht':2*P.card*Z^6≤ H*(Z^8*(Z^8*v)):=by rw [← qZ23 (Z^8),← pow_add]; exact ht _
 have h':=h.symm.limits hh (qZ4 ..) hV (qZ4 ..) hV
  (fun _ hx=> (qZ2.mp hx).2.2)
  (fun _ hx=> (qZ21 (by positivity:0 < Z^8)).mpr
   (by rw [mul_comm]; exact (qZ2.mp hx).2.1)) hx' ht'
 constructor
 ·apply h'.mono
  intro u _ hu
  exact ⟨by linarith only [(qZ21 (by positivity:0 < Z^8)).mp hu.1],
   by linarith only [hu.2]⟩
 ·apply he.mono
  intro u _ hu
  have hp':=qZ8 hz' (show (8:ℕ)≤16 by decide)
  have hn:=nonneg_of_mul_nonneg_right (hv'.trans hu.1) (by positivity:0 < Z^8)
  exact ⟨hu.1.trans (qZ0 hp' hn),
   hu.2.trans (qZ0 hp' hv')⟩
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A B:Finset G} {k:ℕ} {t:ℝ} {h:G→ℝ}
def valid (A B:Finset G) (h:G→ℝ) (k:ℕ) (t:ℝ):=
 accurate (fun x:B=> centered A h x) k t A.card
lemma valid_card (ha:A.Nonempty) (hh:∀ x,0≤h x∧h x≤1)
  (ht:0 < t) (hu:t≤1)
  (hd:4*B.card*Real.exp (-(k:ℝ)*t^2/4)≤t*A.card):
  A.card^k≤2*(valid A B h k t).card:=by
 have hv:=accurate_card (f:=fun x:B=> centered A h x) (fun _=> centered_abs ha hh _)
  (fun _=> centered_sum ha _ _) ht hu (Nat.cast_pos.mpr (card_pos.mpr ha))
  (k:=k) (by rw [Fintype.card_coe]; exact hd)
 rw [Fintype.card_coe] at hv
 exact hv
set_option maxHeartbeats 1600000 in
lemma valid_error (ha:A.Nonempty) (hh:∀ x,0≤h x∧h x≤1)
  (hb:∀ x ∉ B,∀ a∈A,h (x-a)=0)
  (ht:0 < t) {w:Fin k→A} (hw:w∈valid A B h k t)
  {S:Finset G} (hS:S.card=A.card):
  |∑ x∈S,err (centered A h) w x|≤2*k*t*A.card:=by
 let f:B→A→ℝ:=fun x=> centered A h x
 let J:=badArgs f t w
 let U:=J.image Subtype.val
 have hu:(U.card:ℝ)≤t*A.card:=by
  unfold U
  rw [qZ13 _ Subtype.val_injective]
  exact (qZ2.mp hw).2
 have he (x:G):|err (centered A h) w x|≤k*t+(if x∈U then (k:ℝ) else 0):=by
  split
  ·apply le_add_of_nonneg_of_le (by positivity)
   apply (abs_sum_le_sum_abs _ _).trans
   simpa using qZ64 univ (fun i=> |centered A h x (w i)|) 1
    (fun _ _=> centered_abs ha hh _ _)
  ·rename_i hx
   rw [add_zero]
   by_cases hx':x∈B
   ·exact le_of_not_gt fun h'=> hx (qZ7.mpr
      ⟨⟨x,hx'⟩,qZ2.mpr ⟨mem_univ _,h'⟩,rfl⟩)
   ·have hh:∀ a:A,centered A h x a=0:=by
      intro a
      unfold centered
      rw [hb _ hx' _ a.property,sum_eq_zero (fun a ha=> hb _ hx' a ha)]
      simp
    simp only [err,hh,sum_const_zero,abs_zero]
    positivity
 apply (abs_sum_le_sum_abs _ _).trans
 apply (qZ12 (fun x _=> he x)).trans
 rw [qZ45,qZ29,nsmul_eq_mul,hS,← sum_filter,qZ29,nsmul_eq_mul]
 have hle:S.filter (fun x=> x∈U)⊆U:=fun _ h=> (qZ2.mp h).2
 linarith [qZ0 ((Nat.cast_le.mpr (qZ6 hle)).trans hu)
  (Nat.cast_nonneg k)]
lemma local_probe (ha:A.Nonempty) (hh:∀ x,0≤h x∧h x≤1)
  (hb:∀ x ∉ B,∀ a∈A,h (x-a)=0)
  (ht:0 < t) {w:Fin k→A} (hw:w∈valid A B h k t) (x:G):
  |probeSum h w x - k*correlate A h x/A.card|≤2*k*t*A.card:=by
 let f:=fun a=> x+a
 have hi:Function.Injective f:=fun _ _ e=> add_left_cancel e
 have h':=valid_error ha hh hb ht hw (qZ13 A hi)
 rw [sum_image hi.injOn] at h'
 rw [← sum_err]
 exact h'
set_option maxHeartbeats 1600000 in
lemma local_shift (ha:A.Nonempty) (hh:∀ x,0≤h x∧h x≤1)
  (hb:∀ x ∉ B,∀ a∈A,h (x-a)=0) (hk:0 < k) (ht:0 < t)
  {v w:Fin k→A} (hv:v∈valid A B h k t) (hw:w∈valid A B h k t)
  {u:G} (hu:∀ i,(w i:G)=(v i:G)+u) (x:G):
  correlate A h x≤correlate A h (x+u)+4*t*A.card^2:=by
 have h₀:=local_probe ha hh hb ht hv x
 have h₁:=local_probe ha hh hb ht hw (x+u)
 have h₂:probeSum h w (x+u)=probeSum h v x:=by
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  rw [hu,add_right_comm x u a,qZ27]
 rw [h₂] at h₁
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have hk':=Nat.cast_pos (α:=ℝ) |>.mpr hk
 have he:(k:ℝ)*correlate A h x/A.card - k*correlate A h (x+u)/A.card≤
   4*k*t*A.card:=by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
 rw [← sub_div,qZ21 hp] at he
 apply qZ20 _ hk'
 linarith
end E89.Additive
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T:Finset G} {k:ℕ} {h:G→ℝ}
lemma pool {α β:Type*} [DecidableEq β] {D:Finset α} {I:Finset β}
  (f:α→β) (hi:I.Nonempty) (hf:∀ x∈D,f x∈I):
  ∃ F⊆D,D.card≤F.card*I.card∧∀ x∈F,∀ y∈F,f x=f y:=by
 obtain ⟨y,_,hy⟩:=I.exists_max_image (fun y=> (D.filter fun x=> f x=y).card) hi
 exact ⟨_,qZ4 ..,card_le_mul_card_image_of_maps_to hf _ hy,
  fun _ h _ h'=> (qZ2.mp h).2.trans (qZ2.mp h').2.symm⟩
set_option maxHeartbeats 1600000 in
lemma common_translates (ha:A.Nonempty) (W:Finset (Fin k→A)):
  ∃ T⊆A,W.card*A.card≤T.card*(A+A).card^k∧
  ∀ x∈T,∀ y∈T,∃ v∈W,∃ w∈W,∀ i,(w i:G)=(v i:G)+(x-y):=by
 let f:=fun z:(Fin k→A) × G=> fun i=> (z.1 i:G)+z.2
 let D:=W ×ˢ A
 let I:=Fintype.piFinset fun _:Fin k=> A+A
 have hi:I.Nonempty:=by
  obtain ⟨x,hx⟩:=ha
  exact ⟨fun _=> x+x,Fintype.mem_piFinset.mpr fun _=> qZ47 hx hx⟩
 have hf:∀ x∈D,f x∈I:=fun z hz=> Fintype.mem_piFinset.mpr fun i=>
  qZ47 (z.1 i).property (qZ3.mp hz).2
 obtain ⟨F,hF,hs,he⟩:=pool f hi hf
 have hin:Set.InjOn Prod.snd (↑F:Set ((Fin k→A) × G)):=by
  intro x hx y hy h
  refine Prod.ext ?_ h
  funext i
  apply Subtype.ext
  have hh:=congrFun (he x hx y hy) i
  simp only [f,h] at hh
  exact add_right_cancel hh
 refine ⟨F.image Prod.snd,?_,?_,?_⟩
 ·exact qZ54.mpr fun _ h=> (qZ3.mp (hF h)).2
 ·rw [card_image_iff.mpr hin]
  simpa [D,I,Fintype.card_piFinset] using hs
 ·intro x hx y hy
  obtain ⟨⟨v,x⟩,hv,rfl⟩:=qZ7.mp hx
  obtain ⟨⟨w,y⟩,hw,rfl⟩:=qZ7.mp hy
  refine ⟨v,(qZ3.mp (hF hv)).1,w,(qZ3.mp (hF hw)).1,?_⟩
  intro i
  have h:(w i:G)+y=(v i:G)+x:=congrFun (he _ hw _ hv) i
  change (w i:G)=(v i:G)+(x-y)
  rw [← add_sub_assoc,← h,add_sub_cancel_right]
set_option maxHeartbeats 1600000 in
lemma double_step (ha:A.Nonempty) (ht:T⊆A) (he:E⊆A):
  ∃ D⊆T,T.card*E.card≤D.card*(A+A-A).card∧
  ∀ x∈D,∀ y∈D,∃ a∈E,∃ b∈E,(2:ℕ) • (x-y)=a-b:=by
 let f:=fun z:G × G=> z.1+z.1-z.2
 have hf:∀ x∈T ×ˢ E,f x∈A+A-A:=fun z hz=>
  sub_mem_sub (qZ47 (ht (qZ3.mp hz).1) (ht (qZ3.mp hz).1))
   (he (qZ3.mp hz).2)
 obtain ⟨F,hF,hs,hq⟩:=pool f ((ha.add ha).sub ha) hf
 have hin:Set.InjOn Prod.fst (↑F:Set (G × G)):=by
  intro x hx y hy h
  refine Prod.ext h ?_
  have he:=hq _ hx _ hy
  simpa only [f,h,sub_right_inj] using he
 refine ⟨F.image Prod.fst,qZ54.mpr (fun _ h=> (qZ3.mp (hF h)).1),?_,?_⟩
 ·rw [card_image_iff.mpr hin]
  rwa [qZ15] at hs
 ·intro x hx y hy
  obtain ⟨⟨x,a⟩,ha,rfl⟩:=qZ7.mp hx
  obtain ⟨⟨y,b⟩,hb,rfl⟩:=qZ7.mp hy
  refine ⟨a,(qZ3.mp (hF ha)).2,b,(qZ3.mp (hF hb)).2,?_⟩
  have hh:x+x-a=y+y-b:=hq _ ha _ hb
  simp only [two_smul]
  linear_combination (norm:=abel) hh
end E89.Additive
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T B:Finset G} {m:ℕ} {t K:ℝ} {h:G→ℝ}
def steps (A:Finset G) (h:G→ℝ) (T:Finset G) (t:ℝ) (m:ℕ):=
 ∀ a∈T,∀ b∈T,∀ i:ℕ,i < 2^m→∀ x:G,
  correlate A h x≤correlate A h (x+i • (a-b))+m*(4*t*A.card^2)
lemma steps_succ (ht:0≤t)
  (hs:∀ a∈T,∀ b∈T,∀ x,correlate A h x≤correlate A h (x+(a-b))+4*t*A.card^2)
  (he:steps A h E t m) (hd:B⊆T)
  (hd':∀ x∈B,∀ y∈B,∃ a∈E,∃ b∈E,(2:ℕ) • (x-y)=a-b):
  steps A h B t (m+1):=by
 intro a ha b hb i hi x
 obtain ⟨u,hu,v,hv,h⟩:=hd' a ha b hb
 rw [pow_succ] at hi
 have h₀:=he _ hu _ hv (i/2) (by omega) x
 rw [← h,smul_smul] at h₀
 rw [Nat.cast_add,Nat.cast_one]
 rcases (show i=i/2*2 ∨ i=i/2*2+1 by omega) with h₁|h₁
 ·rw [← h₁] at h₀
  linarith only [h₀,qZ42 ht (qZ32 (A.card:ℝ))]
 ·have h₂:x+i • (a-b)=x+(i/2*2) • (a-b)+(a-b):=by
   nth_rw 1 [h₁]
   rw [add_smul,one_smul,add_assoc]
  rw [h₂]
  linarith only [h₀,hs _ (hd ha) _ (hd hb) (x+(i/2*2) • (a-b))]
set_option maxHeartbeats 1600000 in
lemma binary_periods (ha:A.Nonempty)
  (ht:0≤t) (hk:1≤K)
  (hs:T⊆A) (hc:(A.card:ℝ)≤K*T.card)
  (hd:((A+A-A).card:ℝ)≤K*A.card)
  (he:∀ a∈T,∀ b∈T,∀ x,correlate A h x≤correlate A h (x+(a-b))+4*t*A.card^2)
  (m:ℕ):
  ∃ E⊆A,(A.card:ℝ)≤K^(2*m)*E.card∧steps A h E t m:=by
 induction m with
 | zero=>
  refine ⟨A,Subset.rfl,by simp,?_⟩
  intro a _ b _ i hi x
  simp only [pow_zero,Nat.lt_one_iff] at hi
  simp [hi]
 | succ m ih=>
  obtain ⟨E,hE,hm,he'⟩:=ih
  obtain ⟨D,hD,h₀,h₁⟩:=double_step ha hs hE
  refine ⟨D,hD.trans hs,?_,steps_succ ht he he' hD h₁⟩
  have hpos:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hK:0 < K:=by linarith
  have h₂:(E.card:ℝ)≤K^2*D.card:=by
   apply qZ20 _ hpos
   have hh:(T.card:ℝ)*E.card≤D.card*(A+A-A).card:=by exact_mod_cast h₀
   apply (qZ0 hc (Nat.cast_nonneg (α:=ℝ) E.card)).trans
   rw [qZ23]
   apply (qZ1 (hh.trans (qZ1 hd
    (Nat.cast_nonneg D.card))) hK.le).trans_eq
   ring
  exact hm.trans ((qZ1 h₂ (by positivity:0≤K^(2*m))).trans_eq (by
   rw [Nat.mul_succ,pow_add]; ring))
def halo (A:Finset G) (x:G):ℝ:=if x∈A-A then 1 else 0
lemma halo_bound (A:Finset G) (x:G):0≤halo A x∧halo A x≤1:=by
 unfold halo
 split <;> norm_num
lemma halo_support (A:Finset G) (x:G) (hx:x ∉ A+A-A)
  (a:G) (ha:a∈A):halo A (x-a)=0:=by
 apply if_neg
 rintro h
 obtain ⟨u,hu,v,hv,h⟩:=mem_sub.mp h
 exact hx (mem_sub.mpr ⟨_,qZ47 hu ha,v,hv,by linear_combination (norm:=abel) h⟩)
lemma halo_zero (A:Finset G):correlate A (halo A) 0=(A.card:ℝ)^2:=by
 have hh (a) (ha:a∈A):(∑ b∈A,halo A (0+a-b))=(A.card:ℝ):=by
  rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← qZ29]
  exact sum_congr rfl fun b hb=> if_pos (by rw [zero_add]; exact sub_mem_sub ha hb)
 unfold correlate
 rw [sum_congr rfl hh,qZ29,nsmul_eq_mul,sq]
lemma halo_mem {x:G} (h:0 < correlate A (halo A) x):x∈(A+A)-(A+A):=by
 by_contra hn
 apply h.ne'
 apply sum_eq_zero
 intro a ha
 apply sum_eq_zero
 intro b hb
 apply if_neg
 intro h
 obtain ⟨u,hu,v,hv,h⟩:=mem_sub.mp h
 exact hn (mem_sub.mpr ⟨_,qZ47 hu hb,_,qZ47 hv ha,
  by linear_combination (norm:=abel) h⟩)
end E89.Additive
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A T:Finset G} {m:ℕ} {h:G→ℝ}
def tolerance (m:ℕ):=(8*(m:ℝ)^2)⁻¹
def samples (m:ℕ):=4096*m^5
lemma tolerance_pos (hm:1≤ m):0 < tolerance m:=by
 unfold tolerance
 have:0 < m:=by omega
 positivity
lemma tolerance_cost (hm:1≤ m):
  tolerance m≤1∧4*exp m*exp (-(samples m:ℝ)*(tolerance m)^2/4)≤tolerance m:=by
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have hp:(0:ℝ) < m:=by linarith
 unfold tolerance
 constructor
 ·exact inv_le_one_of_one_le₀ (by nlinarith)
 have he:-(samples m:ℝ)*((8*(m:ℝ)^2)⁻¹)^2/4= -16*(m:ℝ):=by
  unfold samples
  push_cast
  field_simp
  <;> ring
 rw [he,qZ23,← Real.exp_add,show (m:ℝ)+-16*m= -(15*m) by ring,Real.exp_neg,
  ← qZ61,← one_div,qZ66 (by positivity) (by positivity),one_mul]
 have h₀:6*(m:ℝ)≤exp (7*m):=by linarith [add_one_le_exp (7*m)]
 have h₁:=qZ10 (by positivity) h₀ 2
 rw [sq (exp _),← Real.exp_add] at h₁
 exact le_trans (by nlinarith) (Real.exp_le_exp.mpr (show 7*(m:ℝ)+7*m≤15*m by linarith))
set_option maxHeartbeats 1600000 in
lemma sampled (ha:A.Nonempty) (hm:1≤ m)
  (hc:((A+A).card:ℝ)≤exp m*A.card)
  (hd:((A+A-A).card:ℝ)≤exp m*A.card):
  ∃ T⊆A,(A.card:ℝ)≤exp (m*((samples m:ℝ)+1))*T.card∧
   ∀ a∈T,∀ b∈T,∀ x,correlate A (halo A) x≤
    correlate A (halo A) (x+(a-b))+4*tolerance m*A.card^2:=by
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have hk:0 < samples m:=by unfold samples; exact Nat.mul_pos (by decide) (pow_pos hm _)
 have hp:(0:ℝ) < A.card:=Nat.cast_pos.mpr (card_pos.mpr ha)
 let W:=valid A (A+A-A) (halo A) (samples m) (tolerance m)
 obtain ⟨hu,he⟩:=tolerance_cost hm
 have hs:A.card^samples m≤2*W.card:=by
  apply valid_card ha (halo_bound A) (tolerance_pos hm) hu
  have hh:=qZ0 hd
   (exp_pos (-(samples m:ℝ)*(tolerance m)^2/4)).le
  linarith only [hh,qZ0 he hp.le]
 obtain ⟨T,hT,h₁,h₂⟩:=common_translates ha W
 refine ⟨T,hT,?_,?_⟩
 ·have hs':(A.card:ℝ)^samples m≤2*(W.card:ℝ):=by exact_mod_cast hs
  have ht':(W.card:ℝ)*A.card≤T.card*((A+A).card:ℝ)^samples m:=by exact_mod_cast h₁
  have hl:2≤exp m:=by linarith [add_one_le_exp m]
  have hn:=ht'.trans (qZ1
   (qZ10 (by positivity) hc _) (Nat.cast_nonneg _))
  apply qZ20 _ (by positivity:0 < (A.card:ℝ)^samples m)
  calc
   _≤2*(W.card*(A.card:ℝ)):=by rw [← qZ23]; gcongr
   _≤exp m*(T.card*(exp m*A.card)^samples m):=by gcongr
   _=_:=by rw [mul_pow,mul_add,mul_one,mul_comm _ (samples m:ℝ),
    Real.exp_add,Real.exp_nat_mul]; ring
 ·intro a ha' b hb x
  obtain ⟨v,hv,w,hw,h⟩:=h₂ _ ha' _ hb
  exact local_shift ha (halo_bound A) (halo_support A) hk (tolerance_pos hm) hv hw h x
end E89.Additive
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T:Finset G} {k m:ℕ} {t:ℝ} {h:G→ℝ}
def binaryLoss (m:ℕ):=2*(m:ℝ)^2*((samples m:ℝ)+1)
lemma steps.total (hs:steps A h E t m)
  {ι:Type*} {I:Finset ι} {g:ι→G} {c:ι→ℕ}
  (hg:∀ i∈I,g i∈E-E) (hc:∀ i∈I,c i < 2^m):
  correlate A h 0≤correlate A h (∑ i∈I,c i • g i)+
   I.card*(m*(4*t*A.card^2)):=by
 induction I using Finset.induction_on with
 | empty=> simp
 | @insert i I hi ih=>
  have he:=ih (fun _ hj=> hg _ (qZ65 hj)) (fun _ hj=> hc _ (qZ65 hj))
  obtain ⟨a,ha,b,hb,h₁⟩:=mem_sub.mp (hg _ (mem_insert_self ..))
  have hv:=hs a ha b hb _ (hc _ (mem_insert_self ..)) (∑ j∈I,c j • g j)
  rw [h₁,add_comm _ (c i • g i)] at hv
  rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith only [he,hv]
lemma steps.long (ha:A.Nonempty) (hm:1≤ m)
  (hs:steps A (halo A) E (tolerance m) m)
  {ι:Type*} {I:Finset ι} {g:ι→G} {c:ι→ℕ} (hi:I.card≤ m)
  (hg:∀ i∈I,g i∈E-E) (hc:∀ i∈I,c i < 2^m):
  ∑ i∈I,c i • g i∈(A+A)-(A+A):=by
 have he:=hs.total hg hc
 rw [halo_zero] at he
 have hp:=tolerance_pos hm
 have hm':(0:ℝ) < m:=Nat.cast_pos.mpr hm
 have hh:(I.card:ℝ)*(m*(4*tolerance m*A.card^2))≤(A.card:ℝ)^2/2:=by
  apply (qZ0 (Nat.cast_le.mpr hi)
   (by positivity:0≤ m*(4*tolerance m*A.card^2))).trans_eq
  unfold tolerance
  field_simp
  <;> ring
 have hn:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
 apply halo_mem
 linarith only [he,hh,sq_pos_of_pos hn]
set_option maxHeartbeats 1600000 in
lemma Small.local_steps (h:Small A k) (hm:3*k≤ m):
  ∃ E⊆A,(A.card:ℝ)≤exp (binaryLoss m)*E.card∧
   steps A (halo A) E (tolerance m) m:=by
 have hp:=h.pos
 have hm':1≤ m:=by omega
 have h₀:((A+A-A).card:ℝ)≤exp m*A.card:=by
  have he:=h.growth 2 1
  rw [two_nsmul,one_nsmul] at he
  push_cast at he
  apply he.trans
  gcongr
  exact_mod_cast (show (2+1)*k≤ m by omega)
 have h₁:((A+A).card:ℝ)≤exp m*A.card:=by
  obtain ⟨x,hx⟩:=h.nonempty
  apply le_trans _ h₀
  apply Nat.cast_le.mpr
  exact qZ16 (fun a=> a-x) (fun _ ha=> sub_mem_sub ha hx)
   (fun _ _ _ _ e=> sub_left_inj.mp e)
 obtain ⟨T,hT,h₂,h₃⟩:=sampled h.nonempty hm' h₁ h₀
 have h₄:exp m≤exp (m*((samples m:ℝ)+1)):=by
  gcongr
  exact qZ46 (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) (samples m)])
 obtain ⟨E,hE,hc,he⟩:=binary_periods h.nonempty (tolerance_pos hm').le
  (Real.one_le_exp_iff.mpr (by positivity)) hT h₂
  (h₀.trans (qZ0 h₄ (Nat.cast_nonneg _))) h₃ m
 refine ⟨E,hE,hc.trans_eq ?_,he⟩
 rw [← Real.exp_nat_mul]
 unfold binaryLoss
 push_cast
 ring_nf
end E89.Additive
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T:Finset G} {k m:ℕ} {h:G→ℝ}
lemma reps {α β:Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
  (A:Finset α) (f:α→β):
  ∃ T⊆A,T.card=(A.image f).card∧Set.InjOn f (T:Set α):=by
 have hh:∀ y∈A.image f,∃ x∈A,f x=y:=fun _ h=> qZ7.mp h
 choose! g hg he using hh
 let T:=(A.image f).image g
 have eq:T.image f=A.image f:=by
  unfold T
  rw [image_image]
  exact (image_congr (g:=id) (fun y hy=> he y hy)).trans image_id
 have hc:T.card=(A.image f).card:=
  le_antisymm card_image_le (eq ▸ card_image_le (s:=T) (f:=f))
 exact ⟨T,qZ54.mpr hg,hc,card_image_iff.mp (eq ▸ hc.symm)⟩
variable {L:Type*} [AddCommGroup L] [DecidableEq L]
lemma diff_fiber (f:G→+L) (h:∀ x∈E,∀ y∈E,f x=f y):
  (A.image f).card*E.card≤(A-E).card:=by
 obtain ⟨T,ht,he,hi⟩:=reps A f
 rw [← he,← qZ15]
 apply qZ16 (fun p=> p.1-p.2)
 ·intro p hp
  exact sub_mem_sub (ht (qZ3.mp hp).1) (qZ3.mp hp).2
 ·intro p hp q hq he
  obtain ⟨a,b⟩:=qZ3.mp hp
  obtain ⟨c,d⟩:=qZ3.mp hq
  have h₀:=congrArg f he
  simp only [map_sub,h _ b _ d,sub_left_inj] at h₀
  have h₁:=hi a c h₀
  simp only [h₁,sub_right_inj] at he
  exact Prod.ext h₁ he
lemma Small.visible (h:Small A k) (f:G→+L)
  (hE:E⊆A) (hc:(A.card:ℝ)≤exp (binaryLoss m)*E.card)
  (hh:exp (binaryLoss m+k) < (A.image f).card):
  ∃ a∈E-E,f a≠0:=by
 by_contra! hf
 have he:=diff_fiber (A:=A) f (E:=E) (fun _ ha _ hb=>
  qZ51.mp ((map_sub f _ _).symm.trans (hf _ (sub_mem_sub ha hb))))
 have hs:((A.image f).card:ℝ)*E.card≤exp k*A.card:=by
  apply le_trans _ h.diff
  exact_mod_cast he.trans (qZ6 (Finset.sub_subset_sub Subset.rfl hE))
 have hn:(0:ℝ) < E.card:=pos_of_mul_pos_right
  ((Nat.cast_pos.mpr (card_pos.mpr h.nonempty)).trans_le hc) (exp_pos _).le
 rw [Real.exp_add] at hh
 linarith only [hs,mul_lt_mul_of_pos_right hh hn,qZ1 hc (exp_pos k).le]
end E89.Additive
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {U V:Finset ℂ} {B s:ℝ} {p:Seg} {z:Cmp} {D E:Finset Seg} {ι:Type*} [DecidableEq ι]
variable {U' V':Finset ℂ} {f:ℂ→ℂ→Prop} {J:Finset ι}
def miss (U V:Finset ℂ) (f:ℂ→ℂ→Prop):=
 (U ×ˢ V).filter fun t=> ¬f t.1 t.2
def keep (U V:Finset ℂ) (f:ℂ→ℂ→Prop):=
 U.filter fun x=> 3*V.card≤4*(V.filter (f x)).card
lemma miss_symm (U V:Finset ℂ) (f:ℂ→ℂ→Prop):
  (miss V U (fun y x=> f x y)).card=(miss U V f).card:=by
 apply card_bij' (fun p _=> p.swap) (fun p _=> p.swap) <;> simp [miss,and_comm]
set_option maxHeartbeats 1600000 in
lemma keep_size (h:16*(miss U V f).card < U.card*V.card):
  3*U.card≤4*(keep U V f).card:=by
 let bad:=U \ keep U V f
 have hb:bad.card*V.card≤4*(miss U V f).card:=by
  have h₀:∀ x∈bad,V.card≤4*(V.filter fun y=> ¬f x y).card:=by
   intro x hx
   obtain ⟨hx₁,hx₂⟩:=qZ24.mp hx
   have h₁:¬ 3*V.card≤4*(V.filter (f x)).card:=
    fun hh=> hx₂ (qZ2.mpr ⟨hx₁,hh⟩)
   have:=qZ22 (s:=V) (f x)
   omega
  have h₁:(∑ x∈U,(V.filter fun y=> ¬f x y).card)=(miss U V f).card:=by
   unfold miss
   simp_rw [card_filter]
   rw [sum_product]
  have he:=qZ12 h₀
  rw [qZ29,smul_eq_mul,← mul_sum] at he
  rw [← h₁]
  exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (qZ26)))
 have hc:bad.card+(keep U V f).card=U.card:=
  qZ18 (qZ4 ..)
 have hd:4*bad.card < U.card:=lt_of_mul_lt_mul_right
  (by linarith only [hb,h]:4*bad.card*V.card < U.card*V.card) (Nat.zero_le _)
 omega
lemma kept_many {x:ℂ} (h:x∈keep U V f):
  3*V.card≤4*(V.filter (f x)).card:=by
 have he:=(qZ2.mp h).2
 omega
lemma overlap {B D E:Finset ℂ} (hb:B⊆E) (hd:D⊆E)
  (h:3*E.card≤4*B.card) (h':3*E.card≤4*D.card):
  E.card≤2*(B ∩ D).card:=by
 have:=card_union_add_card_inter B D
 have:=qZ6 (union_subset hb hd)
 omega
set_option maxHeartbeats 1600000 in
lemma many_partners (h:16*(miss U V f).card < U.card*V.card):
  ∃ U'⊆U,∃ V'⊆V,U.card≤2*U'.card∧V.card≤2*V'.card∧
   (∀ x∈U',∀ y∈U',∃ J⊆V,V.card≤2*J.card∧∀ z∈J,f x z∧f y z)∧
   (∀ z∈V',∃ J⊆U',U.card≤2*J.card∧∀ x∈J,f x z):=by
 have he:=keep_size h
 have h':16*(miss V U (fun y x=> f x y)).card < V.card*U.card:=by
  rw [miss_symm,mul_comm V.card]; exact h
 have he':=keep_size h'
 refine ⟨keep U V f,qZ4 ..,keep V U (fun y x=> f x y),qZ4 ..,by omega,
  by omega,?_,?_⟩
 ·intro x hx y hy
  exact ⟨_,qZ50.trans (qZ4 ..),
   overlap (qZ4 ..) (qZ4 ..) (kept_many hx) (kept_many hy),
   fun _ hz=> ⟨(qZ2.mp (mem_inter.mp hz).1).2,(qZ2.mp (mem_inter.mp hz).2).2⟩⟩
 ·intro z hz
  exact ⟨_,qZ50,overlap (qZ4 ..) (qZ4 ..) he (kept_many hz),
   fun _ hx=> (qZ2.mp (mem_inter.mp hx).2).2⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z H T B R:ℝ} {p:Seg} {z:Cmp} {E:Finset Seg} {A:Finset Cmp} {ι:Type*} [DecidableEq ι]
structure Side (P U:Finset ℂ) (R Z:ℝ) (X:ℂ→ι):Prop where
 sub:U⊆P
 mass:(P.card:ℝ)≤Z*U.card
 bal:∀ x∈U,balanced R Z P.card (loads P X x)
variable {X:ℂ→ι} {U':Finset ℂ}
lemma Side.support (r:Range P H R Z) (a:Side P U R Z X):
  ((U.image X).card:ℝ)≤R*Z:=by
 have:=r.pos
 have:=r.zpos
 apply supported_card (f:=X) (Nat.cast_pos.mpr r.card)
  (le_refl (P.card:ℝ)) (qZ42 r.pos.le r.zpos.le)
 intro i hi
 obtain ⟨x,hx,rfl⟩:=qZ7.mp hi
 exact (a.bal _ hx).1
lemma Side.fiber (a:Side P U R Z X) {i:ι} (hi:i∈U.image X)
  (hs:U'⊆P) (hr:0≤R):R*freq U' X i≤P.card*Z:=by
 obtain ⟨x,hx,rfl⟩:=qZ7.mp hi
 exact le_trans (qZ1 (Nat.cast_le.mpr (qZ6
  (qZ31 _ hs))) hr) (a.bal _ hx).2
lemma Side.many (r:Range P H R Z) (a:Side P U R Z X)
  (hs:U'⊆U) (hm:U.card≤2*U'.card):
  R≤Z^3*(U'.image X).card:=by
 have hp:=r.pos
 have hz:=r.zpos
 have hb:R*U'.card≤((U'.image X).card:ℝ)*(P.card*Z):=by
  rw [← freq_sum (show ∀ x∈U',X x∈U'.image X from fun _ hx=> qZ5 _ hx),
   mul_sum,← nsmul_eq_mul,← qZ29]
  exact qZ12 fun _ h=> a.fiber (qZ33 _ hs h) (hs.trans a.sub) hp.le
 have hm':(U.card:ℝ)≤2*U'.card:=by exact_mod_cast hm
 have ha:(P.card:ℝ)≤Z^2*U'.card:=a.mass.trans (by
  rw [sq,qZ23]
  exact qZ1 (hm'.trans (qZ0 r.base
   (Nat.cast_nonneg _))) hz.le)
 apply qZ9 _ (Nat.cast_pos.mpr r.card:(0:ℝ) < P.card)
 linarith only [qZ1 ha hp.le,qZ1 hb (qZ32 Z)]
variable [AddCommGroup ι] {A B T:Finset ι} {M:ℝ}
lemma reps_bound {β:Type*} {E:Finset β} {f:β→ι} (h:∀ x∈A,M≤ freq E f x):
  (A.card:ℝ)*M≤E.card:=by
 rw [← nsmul_eq_mul,← qZ29]
 exact (qZ12 h).trans (freq_sum_le _ (u:=id) (Set.injOn_id _))
lemma popular_small (r:Range P H R Z) (hs:((A.card:ℝ))≤R*Z)
  (ht:(B.card:ℝ)≤R*Z):
  ((popular A B (R/Z^23)).card:ℝ)≤R*Z^25:=by
 have hp:=r.pos
 have hz:=r.zpos
 have he:=reps_bound (A:=popular A B (R/Z^23)) (E:=A ×ˢ B)
  (f:=fun p=> p.1+p.2) (M:=R/Z^23) fun _ h=> (qZ2.mp h).2
 rw [qZ15,Nat.cast_mul,← qZ11,qZ21 (by positivity)] at he
 have hv:=qZ28 hs ht (Nat.cast_nonneg _) (by positivity)
 exact qZ9
  (by linarith only [he,qZ0 hv (by positivity:0≤Z^23)]) hp
def linked (X:ℂ→ι) (T:Finset ι) (x y:ℂ):=X x+X y∈T
structure Links (A B T:Finset ι) (M:ℝ):Prop where
 pair:∀ a∈A,∀ b∈A,∃ J:Finset ι,M≤J.card∧
  ∀ y∈J,a+y∈T∧b+y∈T
 cross:∀ b∈B,∃ J⊆A,M≤J.card∧∀ x∈J,x+b∈T
set_option maxHeartbeats 1600000 in
lemma obtain_links (r:Range P H R Z) (a:Side P U R Z X) (b:Side P V R Z X)
  (h:16*(miss U V (linked X T)).card < U.card*V.card):
  ∃ U'⊆U,∃ V'⊆V,U.card≤2*U'.card∧V.card≤2*V'.card∧
   Links (U'.image X) (V'.image X) T (R/Z^3):=by
 have hz:=r.zpos
 obtain ⟨U',hu,V',hv,h₀,h₁,h₂,h₃⟩:=many_partners h
 refine ⟨_,hu,_,hv,h₀,h₁,⟨?_,?_⟩⟩
 ·intro i hi j hj
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hi
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hj
  obtain ⟨J,hJ,hs,he⟩:=h₂ x hx y hy
  refine ⟨J.image X,(div_le_iff₀' (by positivity)).mpr (b.many r hJ hs),?_⟩
  intro k hk
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hk
  exact he _ hz
 ·intro i hi
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hi
  obtain ⟨J,hJ,hs,he⟩:=h₃ y hy
  refine ⟨J.image X,qZ33 _ hJ,
   (div_le_iff₀' (by positivity)).mpr (a.many r (hJ.trans hu) hs),?_⟩
  intro k hk
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hk
  exact he _ hx
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {Z T R:ℝ} {p:Seg} {D E:Finset Seg} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {D E T:Finset ι} {M:ℝ}
lemma Links.differences (h:Links D E T M):
  ((D-D).card:ℝ)*M≤(T.card:ℝ)*T.card:=by
 rw [← Nat.cast_mul,← qZ15]
 apply reps_bound (f:=fun p=> p.1-p.2)
 intro i hi
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hi
 obtain ⟨J,hJ,he⟩:=h.pair _ ha _ hb
 apply hJ.trans
 apply Nat.cast_le.mpr
 apply qZ16 (fun y=> (a+y,b+y))
 ·exact fun y hy=> qZ2.mpr ⟨qZ3.mpr (he _ hy),qZ27 ..⟩
 ·exact fun _ _ _ _ e=> add_left_cancel (congrArg Prod.fst e)
lemma Links.sums (h:Links D E T M):
  ((E+D).card:ℝ)*M≤(T.card:ℝ)*(D-D).card:=by
 rw [← Nat.cast_mul,← qZ15]
 apply reps_bound (f:=fun p=> p.1+p.2)
 intro i hi
 obtain ⟨b,hb,a,ha,rfl⟩:=mem_add.mp hi
 obtain ⟨J,hJ,hJ',he⟩:=h.cross _ hb
 apply hJ'.trans
 apply Nat.cast_le.mpr
 apply qZ16 (fun x=> (x+b,a-x))
 ·exact fun x hx=> qZ2.mpr
   ⟨qZ3.mpr ⟨he x hx,sub_mem_sub ha (hJ hx)⟩,show x+b+(a-x)=b+a by abel⟩
 ·exact fun _ _ _ _ e=> add_right_cancel (congrArg Prod.fst e)
lemma combine_loss {c d a b:ℝ} {i j:ℕ}
  (hr:0 < R) (hz:0 < Z) (hc:0≤c) (hb:0≤ b)
  (hd:R≤Z^3*d) (ha:a≤R*Z^i) (hb':b≤R*Z^j) (he:c*d≤ a*b):
  c≤R*Z^(i+j+3):=by
 have hh:=he.trans (qZ28 ha hb' hb (by positivity))
 rw [pow_add,pow_add]
 exact qZ9
  (by linarith only [qZ1 hd hc,qZ1 hh (by positivity:0≤Z^3)]) hr
set_option maxHeartbeats 1600000 in
lemma Links.union_diff (h:Links D E T (R/Z^3))
  (hr:0 < R) (hz:2≤Z) (ht:(T.card:ℝ)≤R*Z^25) (hd:R≤Z^3*D.card):
  (((D ∪ E)-(D ∪ E)).card:ℝ)≤R*Z^279:=by
 have hp:0 < Z:=by linarith
 have hl:R≤Z^3*(R/Z^3):=(mul_div_cancel₀ R (by positivity:Z^3≠0)).symm.le
 have h₀:((D-D).card:ℝ)≤R*Z^53:=
  combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht ht h.differences
 have h₁:((E+D).card:ℝ)≤R*Z^81:=
  combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht h₀ h.sums
 have h₂:((E-D).card:ℝ)≤R*Z^137:=by
  apply combine_loss (i:=81) (j:=53) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₁ h₀
  exact_mod_cast ruzsa_triangle_inequality_sub_add_sub E D D
 have h₃:(((D ∪ E)-D).card:ℝ)≤R*Z^138:=by
  rw [union_sub]
  apply (Nat.cast_le.mpr (qZ56 _ _)).trans
  rw [Nat.cast_add,pow_succ Z 137]
  have hx:=qZ1 (qZ8 (by linarith:1≤Z)
   (show (53:ℕ)≤137 by decide)) hr.le
  linarith only [h₀,h₂,hx,qZ1 hz (by positivity:0≤R*Z^137)]
 apply combine_loss (i:=138) (j:=138) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₃ h₃
 exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub (D ∪ E) D (D ∪ E)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H T R:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q d:ℝ} [AddCommGroup ι] {X:ℂ→ι} {U₀ V₀:Finset ℂ} {T:Finset ι}
def compatible (P:Finset ℂ) (H:ℝ) (D:Finset Seg) (X:ℂ→ι)
  (I:Finset α) (F:α→ Finset Seg):=
 ∀ i∈I,∀ A:Finset Cmp,Both P H A→(∀ z∈A,z.1∈D)→
  (∀ z∈A,z.2∈F i)→∃ Y:ℂ→ι,Nonempty (Affine A X Y)
lemma compatible.aligned (h:compatible P H D X I F):AlignedOn P H D X I F:=by
 intro i hi A a hs ht
 obtain ⟨Y,⟨b⟩⟩:=h i hi A a hs ht
 exact ⟨Y,b.link a.direct.all⟩
set_option maxHeartbeats 1600000 in
lemma Tests.popular (r:Regular P C H) (h:Range P H R Z)
  (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:compatible P H (U ×ˢ V) X I F)
  (hk:R*Z≤K) (hq:8≤Q) (hc:352*Z⁻¹*scale P C≤ d)
  (u:U₀⊆U) (v:V₀⊆V)
  (hu:(U.card:ℝ)≤2*U₀.card) (hv:(V.card:ℝ)≤2*V₀.card)
  (a:Side P U₀ R Z X) (b:Side P V₀ R Z X):
  16*(miss U₀ V₀ (linked X (Local.popular (U₀.image X) (V₀.image X) (R/Z^23)))).card <
   U₀.card*V₀.card:=by
 let T:=Local.popular (U₀.image X) (V₀.image X) (R/Z^23)
 let E:=miss U₀ V₀ (linked X T)
 have hs:E⊆U ×ˢ V:=(qZ4 ..).trans (product_subset_product u v)
 have ht:Tiled E K:=by
  convert (Tiled.by_first (U:=U₀) (V:=V₀) X
   (fun i y=> ¬ (i+X y∈T))).mono ((a.support h).trans hk) using 1
  ext t
  simp only [E,miss,qZ2,linked]
  refine @qZ2 _ (fun t:Seg=> X t.1+X t.2 ∉ T) ?_ (U₀ ×ˢ V₀) t
 by_contra! hn
 have he:(U₀.card:ℝ)*V₀.card≤16*E.card:=by exact_mod_cast hn
 have ha:((U ×ˢ V).card:ℝ)≤Q^2*E.card:=by
  rw [qZ15,Nat.cast_mul]
  have hh:=qZ28 hu hv (Nat.cast_nonneg _) (by positivity)
  linarith only [hh,he,qZ0
   (qZ10 (by norm_num) hq 2) (Nat.cast_nonneg (α:=ℝ) E.card)]
 obtain ⟨i,hi,A,ha,hl,hr,hd⟩:=test _ hs ht ha
 obtain ⟨Y,⟨c⟩⟩:=hb i hi A ha (fun _ hz=> hs (hl _ hz)) hr
 have hz:=h.zpos
 have hR:=h.pos
 have hv (z) (hz:z∈A):=qZ3.mp (qZ2.mp (hl z hz)).1
 apply hd.not_ge
 apply le_trans _ hc
 exact h.rare_cost r ha (c.link ha.direct.all)
  (fun _ hx=> a.bal _ (hv _ hx).1) (fun _ hx=> b.bal _ (hv _ hx).2) c.assigned
  (rare_of_avoids (fun _ hx=> qZ5 _ (hv _ hx).1)
   (fun _ hx=> qZ5 _ (hv _ hx).2)
   (fun _ hx=> (qZ2.mp (hl _ hx)).2) (by positivity))
structure Patch (P U V:Finset ℂ) (R Z:ℝ) (X:ℂ→ι) (T:Finset ι):Prop where
 sub:U ∪ V⊆P
 used:(U ∪ V).image X⊆T
 lower:R≤Z^3*T.card
 upper:(T.card:ℝ)≤R*Z^2
 diff:((T-T).card:ℝ)≤R*Z^279
 heavy:∀ i∈T,balanced R Z P.card (freq P X i)
set_option maxHeartbeats 1600000 in
lemma Tests.patch (r:Regular P C H) (h:Range P H R Z)
  (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:compatible P H (U ×ˢ V) X I F)
  (hk:R*Z≤K) (hq:8≤Q) (hc:352*Z⁻¹*scale P C≤ d)
  (u:U₀⊆U) (v:V₀⊆V)
  (hu:(U.card:ℝ)≤2*U₀.card) (hv:(V.card:ℝ)≤2*V₀.card)
  (a:Side P U₀ R Z X) (b:Side P V₀ R Z X):
  ∃ U'⊆U₀,∃ V'⊆V₀,U₀.card≤2*U'.card∧V₀.card≤2*V'.card∧
   Patch P U' V' R Z X ((U' ∪ V').image X):=by
 obtain ⟨D,hD,E,hE,hl,hr,hL⟩:=obtain_links h a b (test.popular r h hb hk hq hc u v hu hv a b)
 have h₀:=a.many h hD hl
 have hp:=h.pos
 have hz:=h.zpos
 refine ⟨D,hD,E,hE,hl,hr,union_subset (hD.trans a.sub) (hE.trans b.sub),Subset.rfl,?_,?_,?_,?_⟩
 ·apply h₀.trans
  gcongr
  exact qZ39
 ·rw [image_union]
  have h₁:=(Nat.cast_le.mpr (qZ6 (qZ33 X hD))).trans (a.support h)
  have h₂:=(Nat.cast_le.mpr (qZ6 (qZ33 X hE))).trans (b.support h)
  apply (Nat.cast_le.mpr (qZ56 _ _)).trans
  rw [Nat.cast_add]
  linarith only [h₁,h₂,qZ1 h.base (by positivity:0≤R*Z)]
 ·rw [image_union]
  exact hL.union_diff hp h.base (popular_small h (a.support h) (b.support h)) h₀
 ·intro i hi
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hi
  exact (mem_union.mp hx).elim (fun he=> a.bal x (hD he)) (fun he=> b.bal x (hE he))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {C H T B δ:ℝ} {p:Seg} {z:Cmp} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {k:Seg→α}
def capAt (U V:Finset ℂ) (X:ℂ→ι) (k:Seg→α) (B:ℝ):=
 ∀ x∈U,∀ y∈V,freq U (fun a=> (X a,k (a,y))) (X x,k (x,y))≤B
lemma capAt.of_child {γ:Type*} [DecidableEq γ] {child:ℂ→γ}
  (hd:∀ x∈U,freq U child (child x)≤B)
  (hf:∀ x∈U,∀ z∈U,∀ y∈V,X x=X z→k (x,y)=k (z,y)→child x=child z):
  capAt U V X k B:=by
 intro x hx y hy
 apply le_trans _ (hd x hx)
 apply Nat.cast_le.mpr
 apply qZ6
 intro z hz
 obtain ⟨hz',he⟩:=qZ2.mp hz
 exact qZ2.mpr ⟨hz',hf _ hz' _ hx _ hy (congrArg Prod.fst he) (congrArg Prod.snd he)⟩
set_option maxHeartbeats 1600000 in
lemma capAt.small (h:capAt U V X k B) (hd:0≤B) (Y:ℂ→κ) (i:(ι × κ) × α):
  freq (U ×ˢ V) (joint X Y k) i≤B*freq V Y i.1.2:=by
 have hpos:=freq_nonneg U X i.1.1
 rw [mul_comm]
 apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y=> Y y=i.1.2)
  _ le_rfl (by positivity)
 ·intro T ht e
  rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  ·simp only [qZ49,Nat.cast_zero]
   positivity
  obtain ⟨hm,hp'⟩:=qZ2.mp (ht hp)
  subst i
  apply le_trans _ (h _ (qZ3.mp hm).1 _ (qZ3.mp hm).2)
  apply Nat.cast_le.mpr
  apply qZ16 Prod.fst
  ·intro q hq
   obtain ⟨ha,hb⟩:=qZ2.mp (ht hq)
   have hy:=e q hq p hp
   refine qZ2.mpr ⟨(qZ3.mp ha).1,Prod.ext (congrArg (fun u=> u.1.1) hb) ?_⟩
   dsimp only
   rw [show (q.1,p.2)=q from Prod.ext rfl hy.symm]
   exact congrArg Prod.snd hb
  ·intro x hx y hy he
   exact Prod.ext he (e x hx y hy)
 ·intro p hp
  obtain ⟨ha,hb⟩:=qZ2.mp hp
  subst i
  exact qZ2.mpr ⟨(qZ3.mp ha).2,rfl⟩
lemma Route.light (b:Route G U V X Y k) (hg:g∈G)
  (hv:V⊆P) (d:capAt U V X k B)
  (hd:0≤δ) (hb:0≤B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card):
  let f:=joint X Y k
  ∑ i∈used U V f g,√(freq (U ×ˢ V) f i)≤δ*P.card:=by
 let I:=used U V (joint X Y k) g
 have ht:∑ _∈I,B≤δ^2*P.card:=by
  rw [qZ29,nsmul_eq_mul]
  exact le_trans (qZ0 (Nat.cast_le.mpr (b.rows hg)) hb) hc
 have hs:=sqrt_sum_le (T:=I) (x:=fun _=> B)
  (y:=fun i=> freq V Y i.1.2) (fun _=> hb) (fun _=> freq_nonneg ..)
  ht ((freq_sum_le I (b.injections hg).2).trans (Nat.cast_le.mpr (qZ6 hv)))
 rw [Real.sqrt_mul (qZ32 δ),Real.sqrt_sq hd,qZ23,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
 exact le_trans (qZ12 fun _ _=> Real.sqrt_le_sqrt (d.small hb Y _)) hs
set_option maxHeartbeats 1600000 in
lemma Route.absolute (r:Regular P C H) (hG:∀ g∈G,Middle P H g)
  (hu:U⊆P) (hv:V⊆P) (b:Route G U V X Y k) (d:capAt U V X k B)
  (hb:0≤B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card)
  (hd:0≤δ) (hd':2*δ≤1)
  (hl:2*((U.image X).card:ℝ)≤δ*H):
  ∑ g∈G,pop (U ×ˢ V) g^2≤128*δ*scale P C:=by
 let f:=joint X Y k
 have hi (g) (_:g∈G):used U V f g⊆(U ×ˢ V).image f:=
  qZ33 _ (qZ4 ..)
 have he (g):pop (part (U ×ˢ V) f (used U V f g)) g=pop (U ×ˢ V) g:=by
  unfold pop
  congr 2
  ext p
  simp only [mem_matchesOf,part,qZ2]
  exact ⟨fun h=> ⟨h.1.1,h.2⟩,fun h=> ⟨⟨h.1,qZ5 f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
 simp_rw [← he]
 rw [show 128*δ=64*(2*δ) by ring]
 apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
  _ _ hi _ (by positivity) hd'
 intro g hg
 exact weights_add r (b.light hg hv d hd hb hc)
  ((qZ1 (Nat.cast_le.mpr (b.rows hg)) (by norm_num:(0:ℝ)≤2)).trans hl)
lemma Route.endpoint {f:Cmp→Seg}
  (r:Regular P C H) (a:Good P H A)
  (hu:U⊆P) (hv:V⊆P) (hf:∀ z∈A,f z∈U ×ˢ V)
  (b:Route (A.image ofPair) U V X Y k) (d:capAt U V X k B)
  (hb:0≤B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card)
  (hd:0≤δ) (hd':2*δ≤1)
  (hl:2*((U.image X).card:ℝ)≤δ*H):
  EndCost P C A f δ:=
 ⟨_,hf,b.absolute r a.mid_image hu hv d hb hc hd hd' hl⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {C H B s δ:ℝ} {p:Seg} {z:Cmp} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] {X Y:ℂ→ι} {φ:Motion→ι ≃+ι} [AddCommGroup κ] [AddCommGroup α] {pr:ι→+κ} {q:ι→+α}
def transports (G:Finset Motion) (U V:Finset ℂ) (X Y:ℂ→ι) (φ:Motion→ι ≃+ι):=
 ∀ g∈G,∀ x∈U,g.act x∈V→∀ y∈U,g.act y∈V→
  Y (g.act x) - Y (g.act y)=φ g (X x-X y)
def keeps (s:ι ≃+ι) (pr:ι→+κ):=
 ∀ x,pr (s x)=0 ↔ pr x=0
def agrees (pr:ι→+κ) (q:ι→+α) (s t:ι ≃+ι):=
 ∀ x,pr x=0→q (s x)=q (t x)
def digit (X Y:ℂ→ι) (q:ι→+α) (s:ι ≃+ι) (p:Seg):=
 q (Y p.2) - q (s (X p.1))
lemma transports.route (h:transports G U V X Y φ) (s:ι ≃+ι)
  (hk:∀ g∈G,keeps (φ g) pr) (hd:∀ g∈G,agrees pr q (φ g) s):
  Route G U V (pr ∘ X) (pr ∘ Y) (digit X Y q s):=by
 constructor
 ·intro g hg x hx hx' y hy hy'
  simp only [Function.comp_apply]
  rw [← qZ51 (a:=pr (Y _)),← map_sub,h _ hg _ hx hx' _ hy hy',hk _ hg,map_sub,qZ51]
 ·intro g hg x hx hx' y hy hy' he
  have ht:=hd _ hg (X x-X y) (by rw [map_sub,qZ51]; exact he)
  rw [← h _ hg _ hx hx' _ hy hy',map_sub,map_sub s,map_sub] at ht
  unfold digit
  dsimp only
  linear_combination (norm:=abel) ht
lemma capAt.digit_cap {s:ι ≃+ι} (hs:keeps s q)
  (hd:∀ x∈U,freq U (q ∘ X) (q (X x))≤B):
  capAt U V (pr ∘ X) (digit X Y q s) B:=by
 apply capAt.of_child (child:=q ∘ X) hd
 intro x hx z hz y hy _ he
 unfold digit at he
 dsimp only at he ⊢
 rw [sub_right_inj,← qZ51,← map_sub,← map_sub,hs] at he
 exact qZ51.mp ((map_sub q _ _).symm.trans he)
structure TestWindow (P U:Finset ℂ) (H δ:ℝ) (X:ℂ→ι) (pr:ι→+κ)
  (q:ι→+α):Prop where
 small:2*((U.image (pr ∘ X)).card:ℝ)≤δ*H
 thin:∀ x∈U,((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x))≤δ^2*P.card
set_option maxHeartbeats 1600000 in
lemma TestWindow.cost {f:Cmp→Seg}
  (r:Regular P C H) (a:Good P H A)
  (hu:U⊆P) (hv:V⊆P) (hf:∀ z∈A,f z∈U ×ˢ V)
  (h:transports (A.image ofPair) U V X Y φ)
  {s:ι ≃+ι} (hs:keeps s q)
  (hk:∀ g∈A.image ofPair,keeps (φ g) pr)
  (ha:∀ g∈A.image ofPair,agrees pr q (φ g) s)
  (w:TestWindow P U H δ X pr q) (hd:0≤δ) (hd':2*δ≤1):
  EndCost P C A f δ:=by
 rcases U.eq_empty_or_nonempty with hu'|hu'
 ·have he:A=∅:=eq_empty_of_forall_notMem fun z hz=> by
   have hh:=hf z hz
   simp [hu'] at hh
  refine ⟨∅,by simp [he],?_⟩
  have:=scale_nn P r.pos
  simp only [he,image_empty,sum_empty]; positivity
 obtain ⟨x,hx,he⟩:=U.exists_max_image (fun x=> freq U (q ∘ X) (q (X x))) hu'
 exact (h.route s hk ha).endpoint r a hu hv hf (capAt.digit_cap hs he)
  (freq_nonneg ..) (w.thin _ hx) hd hd' w.small
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z H T B:ℝ} {z:Cmp} {A:Finset Cmp} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {tag:Motion→α} {N:ℝ}
def determined (A:Finset Cmp) (X:ℂ→ι) (Y:ℂ→κ) (tag:Motion→α):=
 ∀ z∈A,∀ w∈A,X z.1.1=X w.1.1→X z.1.2=X w.1.2→
  Y z.2.1=Y w.2.1→Y z.2.2=Y w.2.2→tag (ofPair z)=tag (ofPair w)
def weighty (P:Finset ℂ) (X:ℂ→ι) (N:ℝ) (x:ℂ):=
 (P.card:ℝ)≤ loads P X x*N
def occupied (P:Finset ℂ) (X:ℂ→ι) (N:ℝ):=
 (P.image X).filter fun i=> (P.card:ℝ)≤ freq P X i*N
lemma occupied_card (hn:0 < P.card) (X:ℂ→ι) (hN:0≤N):
  ((occupied P X N).card:ℝ)≤N:=
 supported_card (Nat.cast_pos.mpr hn) le_rfl hN (fun _ hi=> (qZ2.mp hi).2)
lemma weighty.mem {x:ℂ} (h:weighty P X N x) (hx:x∈P):
  X x∈occupied P X N:=qZ2.mpr ⟨qZ5 _ hx,h⟩
lemma weighty.mono {x:ℂ} (h:weighty P X N x) (he:N≤B):
  weighty P X B x:=
 le_trans h (qZ1 he (freq_nonneg ..))
set_option maxHeartbeats 1600000 in
lemma codes (hn:0 < P.card) (a:A⊆Motion.all P)
  (t:determined A X Y tag) (hN:0≤N)
  (hf:∀ z∈A,weighty P X N z.1.1∧weighty P X N z.1.2∧
   weighty P Y N z.2.1∧weighty P Y N z.2.2):
  ((A.image fun z=> tag (ofPair z)).card:ℝ)≤N^4:=by
 let f:=fun z:Cmp=> ((X z.1.1,X z.1.2),(Y z.2.1,Y z.2.2))
 let U:=occupied P X N
 let V:=occupied P Y N
 have hh:A.image f⊆(U ×ˢ U) ×ˢ (V ×ˢ V):=by
  apply qZ54.mpr
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩:=hf z hz
  obtain ⟨hs,ht,_⟩:=mem_comparisons.mp (a hz)
  obtain ⟨hs₁,hs₂,-⟩:=qZ14.mp hs
  obtain ⟨ht₁,ht₂,-⟩:=qZ14.mp ht
  exact qZ3.mpr ⟨qZ3.mpr ⟨h₁.mem hs₁,h₂.mem hs₂⟩,
   qZ3.mpr ⟨h₃.mem ht₁,h₄.mem ht₂⟩⟩
 have hx:((A.image f).card:ℝ)≤N^4:=by
  apply (Nat.cast_le.mpr (qZ6 hh)).trans
  simp only [qZ15,Nat.cast_mul]
  rw [show N^4=N*N*(N*N) by ring]
  have:=occupied_card hn X hN
  have:=occupied_card hn Y hN
  exact qZ28 (qZ28 (occupied_card hn X hN) (occupied_card hn X hN)
   (Nat.cast_nonneg _) hN) (qZ28 (occupied_card hn Y hN) (occupied_card hn Y hN)
   (Nat.cast_nonneg _) hN) (by positivity) (by positivity)
 rw [← mul_one (N^4)]
 apply Spatial.image_by _ hx zero_le_one
 intro T ht he
 suffices (T.image fun z=> tag (ofPair z)).card≤1 by exact_mod_cast this
 apply card_le_one.mpr
 intro i hi j hj
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
 obtain ⟨w,hw,rfl⟩:=qZ7.mp hj
 have e:=he z hz w hw
 simp only [f,Prod.mk.injEq] at e
 exact t _ (ht hz) _ (ht hw) e.1.1 e.1.2 e.2.1 e.2.2
lemma weighty.alloc {x:ℂ} (h:weighty P X N x) (h₀:2*N*Z^2≤ H):
  2*P.card*Z^2≤ H*loads P X x:=by
 linarith only [qZ0 (show (P.card:ℝ)≤ loads P X x*N from h)
  (qZ32 Z),qZ0 h₀ (show 0≤ loads P X x from freq_nonneg ..)]
lemma weighty.fit {x y:ℂ} (h:weighty P X N x) (hN:0≤N)
  (e:comparable Z (loads P X x) (loads P Y y)):
  weighty P Y (N*Z^4) y:=by
 unfold weighty at*
 linarith only [h,qZ0 e.1 hN]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H δ:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {tag:Motion→α} {N:ℝ}
lemma weighty.move {x y:ℂ} (r:Regular P C H)
  (h:weighty P X N x) (hN:0≤N) (h₀:2*N*Z^2≤ H)
  (e:shield P H Z (loads P X x) (loads P Y y)):
  weighty P Y (N*Z^4) y:=
 h.fit hN (e ((h.alloc h₀).trans (qZ1
  (qZ43 (freq_nonneg ..)) (by linarith [r.size]:0≤ H))))
lemma shield.symm {a b:ℝ} (h:shield P H Z a b):shield P H Z b a:=by
 intro he
 rw [add_comm] at he
 exact ⟨(h he).2,(h he).1⟩
set_option maxHeartbeats 1600000 in
lemma tag_bound (r:Regular P C H) (a:Both P H A) (b:Link A X Y)
  (t:determined A X Y tag) (hz:2≤Z) (hN:0≤N)
  (h₀:2*N*Z^6≤ H) (hs:∀ z∈A,weighty P X N z.1.1):
  ∃ F⊆A,(A.card:ℝ)≤F.card+192*Z⁻¹*scale P C∧
   ((F.image fun z=> tag (ofPair z)).card:ℝ)≤(N*Z^8)^4:=by
 have hp:0 < Z:=by linarith
 have h₁:2*N*Z^2≤ H:=le_trans (by gcongr; linarith; norm_num) h₀
 have h₂:2*(N*Z^4)*Z^2≤ H:=by linarith only [h₀]
 have h₃:N≤N*Z^8:=qZ46 hN (qZ37 (by linarith))
 have h₄:N*Z^4≤N*Z^8:=by gcongr; linarith; norm_num
 obtain ⟨D,hd,he,he'⟩:=retain (protect P H Z X Y) (F:=A)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>
   protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
 obtain ⟨E,ht,hf,hf'⟩:=retain_image (F:=D) opposite_injective (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=> protection_cost r
   (a.other.mono (hs.trans (qZ33 _ hd))) (b.other.mono (hs.trans (qZ33 _ hd))) hz
 obtain ⟨F,hu,hg,hg'⟩:=retain_image (F:=E) Cells.flip_inj (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=> protection_cost r
   (a.flip.mono (hs.trans (qZ33 _ (ht.trans hd))))
   (b.flip.mono (hs.trans (qZ33 _ (ht.trans hd)))) hz
 have hv:=hu.trans (ht.trans hd)
 refine ⟨F,hv,by linarith only [he',hf',hg'],?_⟩
 apply codes r.nonempty (hv.trans a.direct.all)
  (show determined F X Y tag from fun _ h _ h'=> t _ (hv h) _ (hv h')) (by positivity)
 intro z hz
 have hx:=hs _ (hv hz)
 have hh:weighty P Y (N*Z^4) z.2.1:=hx.move r hN h₁ (he _ (ht (hu hz)))
 have hi:weighty P Y (N*Z^4) z.2.2:=hx.move r hN h₁ (hf _ (hu hz))
 refine ⟨hx.mono h₃,?_,hh.mono h₄,hi.mono h₄⟩
 rw [show N*Z^8=N*Z^4*Z^4 by ring]
 exact hh.move r (by positivity) h₂ (shield.symm (hg _ hz))
lemma tag_cost (r:Regular P C H) (a:Both P H A) (b:Link A X Y)
  (t:determined A X Y tag) (hz:2≤Z) (hN:0≤N)
  (h₀:2*N*Z^6≤ H) (hs:∀ z∈A,weighty P X N z.1.1)
  (hd:0≤δ)
  (hm:∀ F⊆A,(∀ z∈F,∀ w∈F,tag (ofPair z)=tag (ofPair w))→
   (F.card:ℝ)≤δ):
  (A.card:ℝ)≤(N*Z^8)^4*δ+192*Z⁻¹*scale P C:=by
 obtain ⟨F,hF,h₁,h₂⟩:=tag_bound r a b t hz hN h₀ hs
 exact h₁.trans (qZ44 (Spatial.count_by (f:=fun z=> tag (ofPair z))
  (fun _ hx=> qZ5 (fun z=> tag (ofPair z)) hx) h₂ hd (fun _ he=> hm _ (he.trans hF))) le_rfl)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B:ℝ} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
def threshold (P:Finset ℂ) (C Z:ℝ):=1024*Z⁻¹*scale P C
structure Bed (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset Seg)
  (C H K Q Z:ℝ):Prop extends Regular P C H where
 side₁:U⊆P
 side₂:V⊆P
 base:1024≤Z
 broad:256≤Q
 big₁:2*(P.card:ℝ)≤Z*U.card
 big₂:2*(P.card:ℝ)≤Z*V.card
 room:K^2≤ H
 cap:K≤P.card
 tests:Tests P H K (Q^2) (threshold P C Z) (U ×ˢ V) I F
structure Room (K Z B:ℝ):Prop where
 base:1024≤Z
 large:Z^1000≤B
 space:B^512≤K
lemma Room.zpos (h:Room K Z B):0 < Z:=by linarith [h.base]
lemma Room.pow (h:Room K Z B) {i:ℕ} (hi:i≤1000):Z^i≤B:=
 (qZ8 (by linarith [h.base]:1≤Z) hi).trans h.large
lemma Room.ge (h:Room K Z B):Z≤B:=by simpa using h.pow (i:=1) (by decide)
lemma Room.bpos (h:Room K Z B):0 < B:=h.zpos.trans_le h.ge
lemma Room.ble (h:Room K Z B):1024≤B:=h.base.trans h.ge
lemma Room.out (h:Room K Z B) {i:ℕ} (hi:i≤512):B^i≤K:=
 (qZ8 (by linarith [h.ble]:1≤B) hi).trans h.space
lemma Room.top (h:Room K Z B):B≤K:=by simpa using h.out (i:=1) (by decide)
lemma Room.kpos (h:Room K Z B):0 < K:=h.bpos.trans_le h.top
variable (a:Bed P U V I F C H K Q Z)
lemma Bed.zpos (a:Bed P U V I F C H K Q Z):0 < Z:=by linarith [a.base]
lemma Bed.npos (a:Bed P U V I F C H K Q Z):(0:ℝ) < P.card:=
 Nat.cast_pos.mpr a.nonempty
lemma Bed.first (a:Bed P U V I F C H K Q Z):U.Nonempty:=by
 apply card_pos.mp
 exact Nat.cast_pos.mp (pos_of_mul_pos_right
  ((by linarith [a.npos]:(0:ℝ) < 2*P.card).trans_le a.big₁) a.zpos.le)
lemma Bed.large (a:Bed P U V I F C H K Q Z) (h:Room K Z B):
  K≤ H:=(qZ30 (by linarith [h.ble,h.top]:1≤K) (by decide)).trans a.room
lemma Bed.lowCost (a:Bed P U V I F C H K Q Z) {M:ℝ} (hm:M≤1024):
  M*Z⁻¹*scale P C≤threshold P C Z:=
 qZ0 (qZ0 hm
  (inv_nonneg.mpr a.zpos.le)) (scale_nn P a.pos)
set_option maxHeartbeats 1600000 in
lemma Bed.mass (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {X:ℂ→ι} {v:ℝ} (hb:AlignedOn P H (U ×ˢ V) X I F)
  (hv:Median U (loads P X) v) (hm:(P.card:ℝ)*Z^16≤K*v):
  Most U Q 2 (fun x=> Band (Z^16) v (loads P X x))∧
  Most V Q 2 (fun x=> Band (Z^16) v (loads P X x)):=by
 have hz:=h.zpos
 have hp:0 < v:=pos_of_mul_pos_right
  ((mul_pos a.npos (pow_pos hz 16)).trans_le hm) h.kpos.le
 have hh:=a.tests.hits a.toRegular hb (by linarith [a.base]) (a.lowCost (by norm_num))
  (by linarith [h.ble,h.top]) (by linarith [a.broad])
 apply hh.bands (by linarith [a.size]) (by linarith [a.base]) (by linarith [a.broad]) hv
 apply le_trans _ (hm.trans (qZ0 (a.large h) hp.le))
 rw [show (16:ℕ)=2+14 by decide,pow_add,← qZ23]
 have:2≤Z^2:=by nlinarith [a.base]
 linarith only [qZ0 this (by positivity:0≤P.card*Z^14)]
lemma Bed.fire (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {U' V':Finset ℂ} (hu:U'⊆U) (hv:V'⊆V)
  (hs:U.card≤256*U'.card) (ht:V.card≤256*V'.card):
  ∃ i∈I,Many P H (threshold P C Z) (U' ×ˢ V') (F i):=by
 apply a.tests _ (product_subset_product hu hv) ((Tiled.rect _ _).mono (by linarith [h.ble,h.top]))
 have h₁:(U.card:ℝ)≤256*U'.card:=by exact_mod_cast hs
 have h₂:(V.card:ℝ)≤256*V'.card:=by exact_mod_cast ht
 rw [qZ15,qZ15,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
 exact qZ28 (h₁.trans (qZ0 a.broad (Nat.cast_nonneg _)))
  (h₂.trans (qZ0 a.broad (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  (qZ42 (by linarith [a.broad]) (Nat.cast_nonneg _))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B δ:ℝ} {z:Cmp} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y:ℂ→ι} {pr q:ι→+κ} {φ:Motion→ι ≃+ι} {N:ℝ}
lemma transports.mono (h:transports G U V X Y φ) {G':Finset Motion} {U' V':Finset ℂ}
  (hg:G'⊆G) (hu:U'⊆U) (hv:V'⊆V):transports G' U' V' X Y φ:=
 fun _ g _ x h₁ _ y h₂=> h _ (hg g) _ (hu x) (hv h₁) _ (hu y) (hv h₂)
lemma TestWindow.fixed (r:Regular P C H) (a:Good P H A) (w:TestWindow P U H (δ^2) X pr q)
  (hu:U⊆P) (hf:∀ z∈A,z.1.1∈U)
  (h:transports (A.image ofPair) U P X Y φ)
  (hk:∀ g∈A.image ofPair,keeps (φ g) pr)
  (hk':∀ g∈A.image ofPair,keeps (φ g) q)
  (ha:∀ z∈A,∀ y∈A,agrees pr q (φ (ofPair z)) (φ (ofPair y)))
  (hd:0≤δ) (hd':2*δ^2≤1):
  (A.card:ℝ)≤128*δ*scale P C:=by
 rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
 ·have:=scale_nn P r.pos
  simp only [qZ49,Nat.cast_zero]; positivity
 apply cost_first r a _ hd
 apply w.cost (f:=left) r a hu Subset.rfl
  (fun _ hz=> qZ3.mpr ⟨hf _ hz,(a.sides.inside _ hz).2⟩)
  h (hk' _ (qZ5 _ hy)) hk _ (qZ32 _) hd'
 intro g hg
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 exact ha _ hz _ hy
variable {X₀ Y₀:ℂ→κ} {tag:Motion→α}
set_option maxHeartbeats 1600000 in
lemma TestWindow.tagged (r:Regular P C H) (a:Both P H A) (w:TestWindow P U H (δ^2) X pr q)
  (hu:U⊆P) (hf:∀ z∈A,z.1.1∈U)
  (h:transports (A.image ofPair) U P X Y φ)
  (hk:∀ g∈A.image ofPair,keeps (φ g) pr)
  (hk':∀ g∈A.image ofPair,keeps (φ g) q)
  (b:Link A X₀ Y₀) (t:determined A X₀ Y₀ tag)
  (ha:∀ z∈A,∀ y∈A,tag (ofPair z)=tag (ofPair y)→
   agrees pr q (φ (ofPair z)) (φ (ofPair y)))
  (hz:2≤Z) (hN:0≤N) (h₀:2*N*Z^6≤ H)
  (hs:∀ z∈A,weighty P X₀ N z.1.1)
  (hd:0≤δ) (hd':2*δ^2≤1):
  (A.card:ℝ)≤(N*Z^8)^4*(128*δ*scale P C)+192*Z⁻¹*scale P C:=by
 have:=scale_nn P r.pos
 apply tag_cost r a b t hz hN h₀ hs (by positivity)
 intro F hF he
 have hh:=qZ33 ofPair hF
 exact w.fixed r (a.direct.mono hF) hu (fun _ hz=> hf _ (hF hz))
  (h.mono hh Subset.rfl Subset.rfl) (fun _ hg=> hk _ (hh hg))
  (fun _ hg=> hk' _ (hh hg)) (fun _ hx _ hy=> ha _ (hF hx) _ (hF hy) (he _ hx _ hy)) hd hd'
structure Ladder (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset Seg)
  (H B:ℝ) (X:ℕ→ℂ→ι) (pr:ι→+ι):Prop where
 step:∀ m,pr ∘ X (m+1)=X m
 first:((U.image (X 1)).card:ℝ)≤B
 deep:∀ᶠ m:ℕ in Filter.atTop,Set.InjOn (X m) (P:Set ℂ)
 align:∀ m,AlignedOn P H (U ×ˢ V) (X m) I F
 angles:∀ i∈I,∀ A:Finset Cmp,Both P H A→(∀ z∈A,z.1∈U ×ˢ V)→
  (∀ z∈A,z.2∈F i)→∀ m:ℕ,∃ (Y W:ℂ→ι) (φ:Motion→ι ≃+ι)
   (tag:Motion→ι→ι),Link A (X 1) Y∧determined A (X 1) Y tag∧
   transports (A.image ofPair) U P (X (m+1)) W φ∧
   (∀ g∈A.image ofPair,keeps (φ g) pr)∧
   ∀ z∈A,∀ y∈A,tag (ofPair z)=tag (ofPair y)→
    agrees pr (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair y))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B:ℝ} {n:ℕ} {p:Seg} {z:Cmp} {E:Finset Seg} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
variable {N:ℝ} {X:ℂ→ι}
lemma sum_loads (hu:U⊆P) (hn:0≤N)
  (he:∀ x∈U,loads P X x*N≤B):
  (U.card:ℝ)*N≤(U.image X).card*B:=by
 rw [← freq_sum (show ∀ x∈U,X x∈U.image X from fun _ h=> qZ5 _ h),
  sum_mul,← nsmul_eq_mul,← qZ29]
 apply qZ12
 intro i hi
 obtain ⟨x,hx,rfl⟩:=qZ7.mp hi
 exact le_trans (qZ0
  (Nat.cast_le.mpr (qZ6 (qZ31 _ hu))) hn) (he _ hx)
lemma Bed.many_heavy (a:Bed P U V I F C H K Q Z) (hn:0 < N)
  (he:8*Z*(U.image X).card≤N):Most U 16 1 (weighty P X N):=by
 intro E hE hh
 have hz:=a.zpos
 have hc:=sum_loads (X:=X) (hE.trans a.side₁) hn.le
  (B:=P.card) (fun _ h=> qZ34 (hh _ h))
 have ht:=Nat.cast_le (α:=ℝ) |>.mpr (qZ6 (qZ33 X hE))
 rw [one_mul]
 apply qZ9 _ hn
 linarith only [hc,qZ0 a.big₁ (Nat.cast_nonneg (α:=ℝ) (U.image X).card),
  qZ0 he (Nat.cast_nonneg (α:=ℝ) U.card),
  qZ0 ht (Nat.cast_nonneg (α:=ℝ) P.card)]
lemma last_index (p:ℕ→Prop) (h:p 1) (he:∀ᶠ m:ℕ in Filter.atTop,¬p m):
  ∃ m:ℕ,1≤ m∧p m∧¬p (m+1):=by
 obtain ⟨b,hb⟩:=Filter.eventually_atTop.mp he
 let n:=b+1
 have hn:1≤n:=by omega
 refine ⟨Nat.findGreatest p n,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
 by_cases hc:Nat.findGreatest p n+1≤n
 ·exact Nat.findGreatest_is_greatest (by omega) hc
 ·exact hb _ (by omega)
lemma Bed.median_min (a:Bed P U V I F C H K Q Z) {v:ℝ}
  (he:Most U 16 1 (weighty P X N)) (hn:0≤N)
  (hv:Median U (loads P X) v):(P.card:ℝ)≤v*N:=by
 by_contra! hs
 have hh:=he _ (qZ4 (fun i=> loads P X i≤v) U)
  (fun _ hx=> not_le.mpr (lt_of_le_of_lt (qZ0 (qZ2.mp hx).2 hn) hs))
 have:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr a.first)
 linarith only [hv.below,hh,this]
variable [AddCommGroup ι] {X:ℕ→ℂ→ι} {pr:ι→+ι}
lemma Ladder.light (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr):Most U 16 1 (weighty P (X 1) (B^2)):=by
 have hp:=h.bpos
 apply a.many_heavy (by positivity)
 rw [sq B]
 exact qZ28 ((by linarith [h.base,qZ1 h.base h.zpos.le]:8*Z≤Z^2).trans
  (h.pow (by decide))) l.first (Nat.cast_nonneg _) hp.le
set_option maxHeartbeats 1600000 in
lemma Ladder.last (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr):
  ∃ m:ℕ,1≤ m∧∃ v w:ℝ,Median U (loads P (X m)) v∧
   Median U (loads P (X (m+1))) w∧(P.card:ℝ)≤v*B^256∧w*B^256 < P.card:=by
 have hp:=h.bpos
 let p:=fun m=> ∃ v,Median U (loads P (X m)) v∧(P.card:ℝ)≤v*B^256
 have h₁:p 1:=by
  obtain ⟨v,hv⟩:=exists_median a.first (loads P (X 1))
  have hh:=a.median_min (l.light a h) (qZ32 _) hv
  have hv':0≤v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hh) (by positivity)
  exact ⟨_,hv,hh.trans (qZ1 (qZ8
   (by linarith [h.ble]:1≤B) (by decide)) hv')⟩
 have he:∀ᶠ m:ℕ in Filter.atTop,¬p m:=by
  filter_upwards [l.deep] with m hm
  rintro ⟨v,hv,hv'⟩
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hv.value
  have ht:loads P (X m) x≤1:=by
   unfold loads freq
   rw [Nat.cast_le_one]
   exact card_le_one.mpr fun y hy z hz=> hm (qZ2.mp hy).1 (qZ2.mp hz).1
    ((qZ2.mp hy).2.trans (qZ2.mp hz).2.symm)
  have hh:B^256 < B^512:=
   pow_lt_pow_right₀ (by linarith [h.ble]) (by decide)
  linarith only [hv',hh,h.space,a.cap,qZ0 ht (by positivity:0≤B^256)]
 obtain ⟨m,hm,⟨v,hv,hv'⟩,hh⟩:=last_index p h₁ he
 obtain ⟨w,hw⟩:=exists_median a.first (loads P (X (m+1)))
 exact ⟨m,hm,v,w,hv,hw,hv',lt_of_not_ge fun ht=> hh ⟨_,hw,ht⟩⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B:ℝ} {D E:Finset Seg} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
variable {v w:ℝ} {m:ℕ} {U':Finset ℂ} {X:ℕ→ℂ→ι} [AddCommGroup ι] {pr:ι→+ι}
lemma Bed.margin (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hv:(P.card:ℝ)≤v*B^256):(P.card:ℝ)*Z^16≤K*v:=by
 have hp:=h.bpos
 have h₀:0≤v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hv) (by positivity)
 calc
  _≤v*B^256*B:=qZ28 hv (h.pow (by decide)) (by positivity) (by positivity)
  _=B^257*v:=by rw [show (257:ℕ)=256+1 by decide,pow_succ]; ring
  _≤_:=qZ0 (h.out (by decide)) h₀
set_option maxHeartbeats 1600000 in
lemma Ladder.jump_set (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr) (hv:Median U (loads P (X m)) v)
  (hw:Median U (loads P (X (m+1))) w) (hx:(P.card:ℝ)≤v*B^256)
  (hy:w*B^256 < P.card) (hz:(P.card:ℝ)≤v*B^128):
  ∃ D⊆U,U.card≤4*D.card∧(∀ x∈D,weighty P (X 1) (B^2) x)∧
   (∀ x∈D,weighty P (X m) (B^129) x)∧
   (∀ x∈D,loads P (X (m+1)) x*B^256≤P.card):=by
 have hp:=h.bpos
 have hm:=(a.mass h (l.align _) hv (a.margin h hx)).1
 have ht:Most U 16 1 (weighty P (X m) (B^129)):=by
  intro D hd he
  have h₀:=hm D hd (by
   intro x hx' hb
   apply he _ hx'
   apply le_trans hz
   have h₁:=hb.1.trans (qZ0 (h.pow (by decide))
    (show 0≤ loads P (X m) x from freq_nonneg ..))
   rw [show (129:ℕ)=128+1 by decide,pow_succ]
   exact (qZ0 h₁ (by positivity:0≤B^128)).trans_eq (by ring))
  linarith only [h₀,qZ0 a.broad (Nat.cast_nonneg (α:=ℝ) D.card),
   Nat.cast_nonneg (α:=ℝ) D.card]
 let E:=U.filter fun x=> loads P (X (m+1)) x≤w
 let good:=fun x=> weighty P (X 1) (B^2) x∧weighty P (X m) (B^129) x
 let D:=E.filter good
 have h₁:D⊆U:=(qZ4 ..).trans (qZ4 ..)
 have h₂ (x) (hx:x∈D):good x:=(qZ2.mp hx).2
 refine ⟨D,h₁,?_,fun _ hx=> (h₂ _ hx).1,fun _ hx=> (h₂ _ hx).2,?_⟩
 ·have hh:=((l.light a h).inter ht) _ (qZ26.trans (qZ4 _ U):E \ D⊆U)
   fun x hx hg=> (qZ24.mp hx).2 (qZ2.mpr ⟨(qZ24.mp hx).1,hg⟩)
  have he:(U.card:ℝ)≤2*E.card:=hw.below
  have hd:=qZ18 (qZ4 good E)
  have h₃:((E \ D).card:ℝ)+D.card=E.card:=by exact_mod_cast hd
  suffices (U.card:ℝ)≤4*D.card by exact_mod_cast this
  linarith only [hh,he,h₃,Nat.cast_nonneg (α:=ℝ) U.card]
 ·intro x hx
  exact (qZ0 (qZ2.mp (qZ2.mp hx).1).2
   (by positivity:0≤B^256)).trans hy.le
set_option maxHeartbeats 1600000 in
lemma Ladder.window (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr) (hs:U'⊆U)
  (hx:∀ x∈U',weighty P (X m) (B^129) x)
  (hy:∀ x∈U',loads P (X (m+1)) x*B^256≤P.card):
  TestWindow P U' H ((B^16)⁻¹^2) (X (m+1)) pr (AddMonoidHom.id ι):=by
 have hp:=h.bpos
 have hb:1≤B:=by linarith [h.ble]
 have h₁:((U'.image (X m)).card:ℝ)≤B^129:=by
  apply supported_card (f:=X m) a.npos le_rfl (by positivity)
  intro i hi
  obtain ⟨x,hh,rfl⟩:=qZ7.mp hi
  exact hx _ hh
 constructor <;> rw [l.step]
 ·rw [inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
  calc
   _≤B^32*(B*B^129):=by gcongr <;> norm_num <;> linarith [h.ble]
   _=B^162:=by ring
   _≤ H:=(h.out (by decide)).trans (a.large h)
 ·intro x h'
  have hv:freq U' ((AddMonoidHom.id ι) ∘ X (m+1)) ((AddMonoidHom.id ι) (X (m+1) x))≤
    loads P (X (m+1)) x:=by
   change freq U' (X (m+1)) _≤_
   exact Nat.cast_le.mpr (qZ6 (qZ31 _ (hs.trans a.side₁)))
  rw [← pow_mul,inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
  apply le_trans _ (hy x h')
  apply le_trans (qZ1 (qZ28 h₁ hv (freq_nonneg ..)
   (by positivity)) (by positivity:0≤B^(16*(2*2))))
  rw [← qZ23,← pow_add,mul_comm _ (loads _ _ _)]
  exact qZ1 (qZ8 hb (by decide)) (freq_nonneg ..)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B s:ℝ} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
lemma Room.cost (h:Room K Z B) (hs:0≤ s):
  (B^2*Z^8)^4*(128*(B^16)⁻¹*s)+192*Z⁻¹*s≤1024*Z⁻¹*s:=by
 have hp:=h.bpos
 have hz:=h.zpos
 have he:(B^2*Z^8)^4*(B^16)⁻¹≤Z⁻¹:=by
  rw [← qZ61,← one_div,qZ66 (by positivity) hz,one_mul]
  calc
   _≤(B^2*B)^4*B:=by
    have:Z^8≤B:=h.pow (by decide)
    have:=h.ge
    gcongr
   _=B^13:=by ring
   _≤_:=qZ8 (by linarith [h.ble]) (by decide)
 linarith only [qZ0 he hs,qZ42 (inv_nonneg.mpr hz.le) hs]
variable {m:ℕ} {v w:ℝ} {X:ℕ→ℂ→ι} [AddCommGroup ι] {pr:ι→+ι}
set_option maxHeartbeats 1600000 in
lemma Ladder.smooth (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr) (hv:Median U (loads P (X m)) v)
  (hw:Median U (loads P (X (m+1))) w) (hx:(P.card:ℝ)≤v*B^256)
  (hy:w*B^256 < P.card):v*B^128 < P.card:=by
 by_contra! hz
 obtain ⟨D,hd,h₁,h₂,h₃,h₄⟩:=l.jump_set a h hv hw hx hy hz
 have hp:=h.bpos
 obtain ⟨i,hi,A,b,hs,ht,hA⟩:=a.fire h hd (show V⊆V from Subset.rfl) (by omega) (by omega)
 obtain ⟨Y,W,φ,t,hl,he,hf,hk,hh⟩:=l.angles _ hi A b
  (fun _ hz=> product_subset_product hd Subset.rfl (hs _ hz)) ht m
 have hf' (z) (hz:z∈A):=(qZ3.mp (hs z hz)).1
 have h₀:2*B^2*Z^6≤ H:=calc
  _≤B*B^2*B:=by
   have:Z^6≤B:=h.pow (by decide)
   have:2≤B:=by linarith [h.ble]
   gcongr
  _=B^4:=by ring
  _≤_:=(h.out (by decide)).trans (a.large h)
 have hv':2*((B^16)⁻¹)^2≤1:=by
  rw [inv_pow,← qZ61,qZ21 (by positivity),one_mul,← pow_mul]
  exact le_trans (by linarith [h.ble]:2≤B)
   (qZ30 (by linarith [h.ble]) (by decide))
 have ht':=(l.window a h hd h₃ h₄).tagged a.toRegular b (hd.trans a.side₁) hf'
  (hf.mono Subset.rfl hd Subset.rfl) hk
  (fun g _ x=> (map_eq_zero_iff (φ g) (φ g).injective)) hl he hh
  (by linarith [a.base]) (qZ32 B) h₀ (fun _ hz=> h₂ _ (hf' _ hz)) (by positivity) hv'
 exact hA.not_ge (ht'.trans (h.cost (scale_nn P a.pos)))
def depthRange (P:Finset ℂ) (B:ℝ) (X:ℂ→ι) (x:ℂ):=
 weighty P X (B^257) x∧loads P X x*B^127≤P.card
set_option maxHeartbeats 1600000 in
lemma Ladder.depth (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:Ladder P U V I F H B X pr):
  ∃ m:ℕ,1≤ m∧Most U Q 2 (depthRange P B (X m)):=by
 obtain ⟨m,hm,v,w,hv,hw,hx,hy⟩:=l.last a h
 have h₀:=l.smooth a h hv hw hx hy
 have hp:=h.bpos
 have hz:=h.zpos
 have hv':0≤v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hx) (by positivity)
 refine ⟨_,hm,((a.mass h (l.align _) hv (a.margin h hx)).1).mono ?_⟩
 intro x _ hh
 have hn:0≤ loads P (X m) x:=freq_nonneg ..
 constructor
 ·have ht:=hh.1.trans (qZ0 (h.pow (by decide)) hn)
  apply le_trans hx
  exact (qZ0 ht
   (by positivity:0≤B^256)).trans_eq (by ring)
 ·have ht:=hh.2.trans (qZ0 (h.pow (by decide)) hv')
  exact (qZ0 ht
   (by positivity:0≤B^127)).trans ((by ring:B*v*B^127=v*B^128).le.trans h₀.le)
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H T B:ℝ} {p:Seg} {D E:Finset Seg} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
variable {N M:ℝ} {J:Finset κ} {X:ℂ→ι} {v:ℝ}
lemma Most.all {p:κ→ℂ→Prop} (hq:0 < Q)
  (h:∀ i∈J,Most U Q M (p i)):
  Most U Q (J.card*M) (fun x=> ∀ i∈J,p i x):=by
 intro E he ho
 have h₀:(E.card:ℝ)≤J.card*(M*U.card/Q):=by
  apply cover_cost (fun i x=> ¬p i x)
  ·intro x hx
   simpa using ho x hx
  ·intro i hi T ht hh
   exact (le_div_iff₀' hq).mpr (h _ hi T (ht.trans he) hh)
 rw [← qZ11,le_div_iff₀' hq,← qZ23] at h₀
 exact h₀
set_option maxHeartbeats 1600000 in
lemma Bed.joint_min (a:Bed P U V I F C H K Q Z)
  (hv:Median U (loads P X) v)
  (h:∃ D⊆U,4*(U \ D).card≤U.card∧((D.image X).card:ℝ)≤N):
  (P.card:ℝ)≤2*Z*N*v:=by
 obtain ⟨D,hd,he,hh⟩:=h
 let T:=U.filter fun i=> loads P X i≤v
 have ht:T⊆U:=qZ4 ..
 have hs:T \ D⊆U \ D:=sdiff_subset_sdiff ht Subset.rfl
 have he':=qZ6 hs
 have hl:(U.card:ℝ)≤4*(T ∩ D).card:=by
  have ht':U.card≤2*T.card:=by exact_mod_cast hv.below
  have hc:=card_sdiff_add_card_inter T D
  exact_mod_cast (show U.card≤4*(T ∩ D).card by omega)
 have hn:0≤v:=by
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hv.value
  exact freq_nonneg ..
 have hp:=a.zpos
 have hc:=sum_loads (X:=X) ((qZ50 (s₂:=D)).trans (ht.trans a.side₁))
  (N:=1) zero_le_one (B:=v)
  (fun _ hx=> by rw [mul_one]; exact (qZ2.mp (mem_inter.mp hx).1).2)
 have hy:=(Nat.cast_le.mpr (qZ6 (qZ33 X (qZ52 (s₁:=T))))).trans hh
 rw [mul_one] at hc
 have h':=qZ1 (hc.trans (qZ0 hy hn))
  (by norm_num:(0:ℝ)≤4)
 linarith only [a.big₁,qZ1 (hl.trans h') hp.le]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B s:ℝ} {p:Seg} {D E:Finset Seg} {G:Finset Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
variable {β:Type*} [Fintype β] [DecidableEq β] {G:β→Type*} [∀ i,AddCommGroup (G i)] [∀ i,DecidableEq (G i)] {X:ℂ→∀ i,G i}
set_option maxHeartbeats 1600000 in
lemma joint_support (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hq:8*(Fintype.card β:ℝ)≤Q)
  (hx:∀ i,Most U Q 2 (depthRange P B (fun x=> X x i))):
  ∃ D⊆U,4*(U \ D).card≤U.card∧((D.image X).card:ℝ)≤(B^257)^(Fintype.card β):=by
 let p:=fun x=> ∀ i∈(univ:Finset β),depthRange P B (fun x=> X x i) x
 let D:=U.filter p
 have hp:Most U Q ((univ:Finset β).card*(2:ℝ)) p:=
  Most.all (by linarith [a.broad]) (fun _ _=> hx _)
 refine ⟨D,qZ4 ..,?_,?_⟩
 ·have he:=hp (U \ D) qZ26 fun x hh hx=>
   (qZ24.mp hh).2 (qZ2.mpr ⟨(qZ24.mp hh).1,hx⟩)
  rw [qZ67] at he
  suffices (4:ℝ)*(U \ D).card≤U.card by exact_mod_cast this
  have ht:0 < Q:=by linarith [a.broad]
  exact qZ20
   (by linarith only [he,qZ0 hq (Nat.cast_nonneg (α:=ℝ) U.card)]) ht
 ·let s:=fun i=> occupied P (fun x=> X x i) (B^257)
  have hs:D.image X⊆Fintype.piFinset s:=by
   intro y hy
   obtain ⟨x,hh,rfl⟩:=qZ7.mp hy
   obtain ⟨hu,h₀⟩:=qZ2.mp hh
   exact Fintype.mem_piFinset.mpr fun i=> (h₀ i (mem_univ _)).1.mem (a.side₁ hu)
  apply (Nat.cast_le.mpr (qZ6 hs)).trans
  rw [Fintype.card_piFinset,Nat.cast_prod,← qZ67,← prod_const]
  have:=h.bpos
  exact prod_le_prod (fun _ _=> Nat.cast_nonneg _) fun _ _=>
   occupied_card a.nonempty _ (by positivity)
set_option maxHeartbeats 1600000 in
lemma joint_wide (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {Y:ℂ→ι} (hY:Most U Q 2 (depthRange P B Y))
  {D:Finset ℂ} (hd:D⊆U) (he:U.card≤4*D.card):
  B^125≤(D.image Y).card:=by
 let E:=D.filter (depthRange P B Y)
 have h₀:=hY (D \ E) (qZ26.trans hd) fun _ hx hp=>
  (qZ24.mp hx).2 (qZ2.mpr ⟨(qZ24.mp hx).1,hp⟩)
 have h₁:(U.card:ℝ)≤8*E.card:=by
  have h₂:((D \ E).card:ℝ)+E.card=D.card:=by
   exact_mod_cast qZ18 (show E⊆D from qZ4 ..)
  have h₃:(U.card:ℝ)≤4*D.card:=by exact_mod_cast he
  linarith only [h₀,h₂,h₃,Nat.cast_nonneg (α:=ℝ) U.card,
   qZ0 a.broad (Nat.cast_nonneg (α:=ℝ) (D \ E).card)]
 have hz:=h.zpos
 have hp:=h.bpos
 have h₂:=sum_loads (X:=Y) ((show E⊆D from qZ4 ..).trans
  (hd.trans a.side₁)) (B:=P.card) (N:=B^127) (by positivity)
  (fun _ hx=> (qZ2.mp hx).2.2)
 have h₃:(P.card:ℝ)≤E.card*B^2:=by
  have h₄:4*Z≤B^2:=by nlinarith [h.ge,h.base]
  linarith only [a.big₁,qZ1 h₁ hz.le,
   qZ1 h₄ (Nat.cast_nonneg (α:=ℝ) E.card)]
 have h₅:((E.image Y).card:ℝ)≤(D.image Y).card:=
  Nat.cast_le.mpr (qZ6 (qZ33 _ (qZ4 ..)))
 exact qZ9 (by
  linarith only [h₂,qZ0 h₅ a.npos.le,
   qZ0 h₃ (by positivity:0≤B^125)]) a.npos
lemma simultaneous_depths (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (X:∀ i,ℕ→ℂ→G i) (pr:∀ i,G i→+G i)
  (hl:∀ i,Ladder P U V I F H B (X i) (pr i)):
  ∃ m:β→ℕ,(∀ i,1≤ m i)∧
   ∀ i,Most U Q 2 (depthRange P B (X i (m i))):=by
 choose m hm he using fun i=> (hl i).depth a h
 exact ⟨m,hm,he⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H B R s:ℝ} {D E:Finset Seg} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
variable {N v:ℝ} {X:ℂ→ι} {D:Finset ℂ}
lemma Room.median_room (h:Room K Z B) (hn:0≤N) (hs:B*N≤K)
  (hr:R≤2*Z*N) {i:ℕ} (hi:i≤998):
  Z^i*R≤K:=by
 have hz:=h.zpos
 have he:2*Z^i*Z≤B:=by
  calc
   _≤Z*Z^i*Z:=by
    have:2≤Z:=by linarith [h.base]
    gcongr
   _=Z^(i+2):=by rw [pow_add]; ring
   _≤_:=h.pow (by omega)
 exact (qZ1 hr (pow_nonneg hz.le i)).trans
  (by linarith only [qZ0 he hn,hs])
lemma Room.range (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hn:0≤N) (hs:B*N≤K) (hp:0 < R) (hr:R≤2*Z*N):
  Range P H R (Z^16):=by
 have hz:=h.zpos
 have hz':2≤Z:=by linarith [h.base]
 refine ⟨hz'.trans (qZ30 (by linarith) (by decide)),hp,?_,a.nonempty⟩
 calc
  _≤Z*R*(Z^16)^3:=by gcongr
  _=Z^49*R:=by ring
  _≤_:=(h.median_room hn hs hr (by decide)).trans (a.large h)
lemma Band.balanced (h:Band (Z^16) v s) (hv:0 < v):
  Local.balanced (P.card/v) (Z^16) P.card s:=by
 unfold Local.balanced
 rw [qZ35,← qZ11,qZ25 hv,qZ35,qZ21 hv]
 exact ⟨by linarith only [qZ1 h.1 (Nat.cast_nonneg (α:=ℝ) P.card)],
  by linarith only [qZ1 h.2 (Nat.cast_nonneg (α:=ℝ) P.card)]⟩
lemma band_side (h:Room K Z B) (hv:0 < v)
  (hu:D⊆P) (hs:2*(P.card:ℝ)≤Z*D.card)
  (he:Most D Q 2 (fun x=> Band (Z^16) v (loads P X x))) (hq:256≤Q):
  ∃ E⊆D,(D.card:ℝ)≤2*E.card∧Side P E (P.card/v) (Z^16) X:=by
 have hz:=h.zpos
 have h₀:=he.half (by linarith) (by linarith)
 refine ⟨_,qZ4 ..,h₀,(qZ4 ..).trans hu,?_,
  fun _ hx=> (qZ2.mp hx).2.balanced hv⟩
 have hh:=qZ1 h₀ hz.le
 exact le_trans (by linarith only [hs,hh]) (qZ0
  (qZ30 (by linarith [h.base]:1≤Z) (show (16:ℕ)≠0 by decide)) (Nat.cast_nonneg _))
variable [AddCommGroup ι]
set_option maxHeartbeats 1600000 in
lemma Bed.patch (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hb:compatible P H (U ×ˢ V) X I F)
  (h₀:∃ D⊆U,4*(U \ D).card≤U.card∧((D.image X).card:ℝ)≤N)
  (hn:0≤N) (hs:B*N≤K):
  ∃ U'⊆U,∃ V'⊆V,∃ R:ℝ,U.card≤4*U'.card∧V.card≤4*V'.card∧
   R≤2*Z*N∧Range P H R (Z^16)∧
   Patch P U' V' R (Z^16) X ((U' ∪ V').image X):=by
 obtain ⟨v,hv⟩:=exists_median a.first (loads P X)
 have hz:=h.zpos
 have hx:=a.joint_min hv h₀
 have hp:0 < v:=pos_of_mul_pos_right (a.npos.trans_le hx) (by positivity)
 have hr:=(qZ21 hp).mpr hx
 have hR:=h.range a hn hs (div_pos a.npos hp) hr
 have hm:(P.card:ℝ)*Z^16≤K*v:=by
  have he:=h.median_room hn hs hr (show 16≤998 by decide)
  rw [← qZ11,qZ21 hp,mul_comm (Z^16)] at he
  exact he
 obtain ⟨hU,hV⟩:=a.mass h hb.aligned hv hm
 obtain ⟨U₀,hu,hu',cu⟩:=band_side h hp a.side₁ a.big₁ hU a.broad
 obtain ⟨V₀,hv,hv',cv⟩:=band_side h hp a.side₂ a.big₂ hV a.broad
 have hcost:352*(Z^16)⁻¹*scale P C≤threshold P C Z:=by
  apply le_trans _ (a.lowCost (M:=352) (by norm_num))
  have:=scale_nn P a.pos
  gcongr
  exact qZ30 (by linarith [a.base]) (by decide)
 obtain ⟨D,hd,E,he,hl,ht,hp'⟩:=a.tests.patch a.toRegular hR hb (by rw [mul_comm]; exact h.median_room hn hs hr (by decide)) (by linarith [a.broad]) hcost hu hv hu' hv' cu cv
 have hh:U.card≤2*U₀.card:=by exact_mod_cast hu'
 have hh':V.card≤2*V₀.card:=by exact_mod_cast hv'
 exact ⟨D,hd.trans hu,E,he.trans hv,_,by omega,by omega,hr,hR,hp'⟩
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z H T B R:ℝ} {D:Finset Seg} {ι:Type*} [DecidableEq ι]
variable {K:ℝ}
variable [AddCommGroup ι] {X:ℂ→ι} {T:Finset ι} {M N:ℝ}
structure Cloud (P U:Finset ℂ) (X:ℂ→ι) (T:Finset ι) (K D:ℝ):Prop where
 large:2≤D
 nonempty:T.Nonempty
 size:(T.card:ℝ)≤K
 sub:U⊆P
 cover:U.image X⊆T
 diff:((T-T).card:ℝ)≤D*T.card
 cap:∀ i∈T,freq P X i*T.card≤D*P.card
set_option maxHeartbeats 1600000 in
lemma Patch.cloud (h:Room K Z B) (r:Range P H R (Z^16))
  (a:Patch P U V R (Z^16) X T)
  (hn:0≤N) (hs:B*N≤K) (hr:R≤2*Z*N):
  Cloud P (U ∪ V) X T K (Z^5000):=by
 have hd:=h.zpos
 have hz:1≤Z:=by linarith [h.base]
 have h₀:=a.lower
 have h₁:=a.upper
 rw [← pow_mul] at h₀ h₁
 have ht:(0:ℝ) < T.card:=pos_of_mul_pos_right (r.pos.trans_le h₀) (by positivity)
 refine ⟨le_trans (by linarith [h.base]:2≤Z) (qZ30 hz (by decide)),
  card_pos.mp (Nat.cast_pos.mp ht),h₁.trans ?_,a.sub,a.used,?_,?_⟩
 ·rw [mul_comm]
  exact h.median_room hn hs hr (by decide)
 ·apply a.diff.trans
  rw [← pow_mul]
  apply (qZ0 h₀ (by positivity)).trans
  rw [mul_right_comm,← pow_add]
  exact qZ0 (qZ8 hz (by decide)) ht.le
 ·intro i hi
  apply (qZ1 h₁ (freq_nonneg P X i)).trans
  rw [← qZ23,mul_comm _ R]
  apply (qZ0 (a.heavy i hi).2 (by positivity)).trans
  rw [qZ23,← pow_add,mul_comm]
  exact qZ0 (qZ8 hz (by decide)) (Nat.cast_nonneg _)
lemma Cloud.small (c:Cloud P U X T K M) {k:ℕ}
  (hk:0 < k) (hm:M≤exp k):Additive.Small T k:=
 ⟨hk,c.nonempty,c.diff.trans (qZ0 hm (Nat.cast_nonneg _))⟩
lemma Cloud.scalar (c:Cloud P U X T K M) (i:ι):
  freq U X i*T.card≤M*P.card:=by
 by_cases hi:i∈T
 ·exact le_trans (qZ0 (Nat.cast_le.mpr (qZ6
   (qZ31 _ c.sub))) (Nat.cast_nonneg _)) (c.cap _ hi)
 have he:U.filter (fun x=> X x=i)=∅:=by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact hi (c.cover (qZ7.mpr ⟨x,(qZ2.mp hx).1,(qZ2.mp hx).2⟩))
 have hm:0≤M:=by linarith [c.large]
 simp only [freq,he,qZ49,Nat.cast_zero,zero_mul]
 positivity
lemma Cloud.condense (c:Cloud P U X T K M) {W:Finset ℂ} (hw:W⊆U)
  {J:Finset ι} (ha:W.image X⊆J):
  (W.card:ℝ)*T.card≤J.card*(M*P.card):=by
 rw [← freq_sum (show ∀ x∈W,X x∈J from fun _ hx=> ha (qZ5 _ hx)),
  sum_mul,← nsmul_eq_mul,← qZ29]
 exact qZ12 fun _ _=> (qZ0 (Nat.cast_le.mpr
  (qZ6 (qZ31 _ hw))) (Nat.cast_nonneg _)).trans (c.scalar _)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {T s:ℝ} {z:Cmp} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {K:ℝ}
variable [AddCommGroup ι] {X:ℂ→ι} {T:Finset ι} {M:ℝ} {φ:ι ≃+ι}
def Mixed (T:Finset ι) (M:ℝ) (φ:ι ≃+ι):=
 ((T-T.image φ).card:ℝ)≤M^3*T.card
def block (T:Finset ι):=(T+T)-(T+T)
def spanTwo (T:Finset ι) (φ:ι ≃+ι):=block T+(block T).image φ
lemma Cloud.mixed_one (c:Cloud P U X T K M):Mixed T M (AddEquiv.refl ι):=by
 have he:T.image (AddEquiv.refl ι)=T:=image_id
 unfold Mixed
 rw [he]
 exact c.diff.trans (qZ0
  (qZ30 (by linarith [c.large]) (by decide)) (Nat.cast_nonneg _))
lemma block.subset (h:T.Nonempty) (φ:ι ≃+ι):
  block T⊆spanTwo T φ:=by
 obtain ⟨x,hx⟩:=h
 have he:(0:ι)∈block T:=mem_sub.mpr
  ⟨_,qZ47 hx hx,_,qZ47 hx hx,sub_self _⟩
 intro y hy
 exact mem_add.mpr ⟨y,hy,φ 0,qZ5 _ he,by rw [map_zero,add_zero]⟩
set_option maxHeartbeats 1600000 in
lemma spanTwo.subset (T:Finset ι) (φ:ι ≃+ι):
  let W:=T ∪ T.image φ
  T+spanTwo T φ - T⊆5 • W - 5 • W:=by
 intro W z hz
 obtain ⟨w,hw,b,hb,rfl⟩:=mem_sub.mp hz
 obtain ⟨a,ha,v,hv,rfl⟩:=mem_add.mp hw
 obtain ⟨u,hu,s,hs,rfl⟩:=mem_add.mp hv
 obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hu
 obtain ⟨t,ht,rfl⟩:=qZ7.mp hs
 obtain ⟨i,hi,j,hj,rfl⟩:=mem_sub.mp ht
 have h₀:∀ d∈T,∀ e∈T+T,∀ f∈T+T,d+(e+φ f)∈5 • W:=by
  intro d hd e he f hf
  have he':e∈W+W:=add_subset_add qZ39 qZ39 he
  have hf':φ f∈W+W:=by
   have hh:=qZ5 φ hf
   rw [Finset.image_add] at hh
   exact add_subset_add subset_union_right subset_union_right hh
  rw [show (5:ℕ)=1+(2+2) by rfl,add_smul,add_smul,one_smul,two_nsmul]
  exact qZ47 (qZ48 _ hd) (qZ47 he' hf')
 exact mem_sub.mpr ⟨_,h₀ a ha x hx i hi,_,h₀ b hb y hy j hj,by rw [map_sub]; abel⟩
set_option maxHeartbeats 1600000 in
lemma Cloud.growth (c:Cloud P U X T K M) (h:Mixed T M φ):
  ((T+spanTwo T φ - T).card:ℝ)≤M^40*T.card:=by
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
 have hm:1≤M:=by linarith [c.large]
 let W:=T ∪ T.image φ
 have hb:((T-W).card:ℝ)≤M^4*T.card:=by
  unfold W
  rw [sub_union]
  apply (Nat.cast_le.mpr (qZ56 _ _)).trans
  rw [Nat.cast_add]
  have h₀:=qZ0 (qZ30 hm (show (3:ℕ)≠0 by decide)) hp.le
  unfold Mixed at h
  linarith only [h₀,h,c.diff,qZ0 c.large
   (qZ42 (pow_nonneg (zero_le_one.trans hm) 3) hp.le)]
 have hh:=(NNRat.cast_le (K:=ℝ)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub c.nonempty W 5 5)
 push_cast at hh
 apply (Nat.cast_le.mpr (qZ6 (spanTwo.subset T φ))).trans
 apply hh.trans
 rw [show M^40=(M^4)^(5+5) by ring]
 exact qZ0 (qZ10 (by positivity)
  ((qZ21 hp).mpr hb) _) hp.le
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {H T s:ℝ} {z:Cmp} {D E:Finset Seg} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {K:ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X:ℂ→ι} {T J:Finset ι} {M N:ℝ} {pr q:ι→+κ}
def refines (q pr:ι→+κ):=∀ x y,q x=q y→pr x=pr y
structure Burst (T:Finset ι) (M:ℝ) (pr q:ι→+κ) (N:ℝ):Prop where
 ref:refines q pr
 dirs:∃ φ:ι ≃+ι,Mixed T M φ∧∃ D⊆spanTwo T φ,N≤D.card∧
  (∀ x∈D,pr x=0)∧Set.InjOn q (D:Set ι)
lemma additive_inj (h:refines q pr) {D E:Finset ι}
  (hd:∀ x∈D,pr x=0) (hi:Set.InjOn q (D:Set ι))
  (he:Set.InjOn pr (E:Set ι)) (hj:∀ x∈J,∀ y∈J,q x=q y):
  Set.InjOn (fun z=> z.1+z.2.1-z.2.2)
   (E ×ˢ D ×ˢ J:Set (ι × ι × ι)):=by
 rintro ⟨u,x,a⟩ hu ⟨v,y,b⟩ hv e
 obtain ⟨hu,hx,ha⟩:=hu
 obtain ⟨hv,hy,hb⟩:=hv
 dsimp only at hu hx ha hv hy hb
 change u+x-a=v+y-b at e
 have hh:=hj _ ha _ hb
 have hv':=congrArg pr e
 rw [map_sub,map_sub,map_add,map_add,hd _ hx,hd _ hy,h _ _ hh,add_zero,add_zero,sub_left_inj] at hv'
 have huv:=he hu hv hv'
 subst v
 have he':=congrArg q e
 rw [map_sub,map_sub,map_add,map_add,hh,sub_left_inj,add_right_inj] at he'
 have hxy:=hi hx hy he'
 subst y
 rw [sub_right_inj] at e
 rw [e]
lemma Burst.fiber (c:Cloud P U X T K M) (b:Burst T M pr q N)
  (hJ:J⊆T) (hj:∀ x∈J,∀ y∈J,q x=q y):
  ((T.image pr).card:ℝ)*N*J.card≤M^40*T.card:=by
 obtain ⟨φ,hφ,D,hd,hN,hx,hi⟩:=b.dirs
 obtain ⟨E,he,hh,hr⟩:=Additive.reps T pr
 have h₀:(E ×ˢ D ×ˢ J).card≤(T+spanTwo T φ - T).card:=by
  apply qZ16 (fun z=> z.1+z.2.1-z.2.2)
  ·intro z hz
   obtain ⟨u,s⟩:=qZ3.mp hz
   obtain ⟨v,w⟩:=qZ3.mp s
   exact sub_mem_sub (qZ47 (he u) (hd v)) (hJ w)
  ·simpa only [coe_product] using additive_inj b.ref hx hi hr hj
 rw [qZ15,qZ15,hh,← qZ23] at h₀
 apply le_trans _ (c.growth hφ)
 refine (qZ0 (qZ1 hN
  (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
 exact_mod_cast h₀
set_option maxHeartbeats 1600000 in
lemma Burst.points (c:Cloud P U X T K M) (b:Burst T M pr q N)
  (hN:0≤N) (x:ℂ):
  ((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x))*N≤M^41*P.card:=by
 let J:=T.filter fun z=> q z=q (X x)
 have hh:=b.fiber c (show J⊆T from qZ4 ..)
  fun _ hx _ hy=> (qZ2.mp hx).2.trans (qZ2.mp hy).2.symm
 let D:=U.filter fun y=> (q ∘ X) y=q (X x)
 have hs:D.image X⊆J:=by
  apply qZ54.mpr
  intro y hy
  exact qZ2.mpr ⟨c.cover (qZ5 _ (qZ2.mp hy).1),(qZ2.mp hy).2⟩
 have h₁:=c.condense (show D⊆U from qZ4 ..) hs
 have ht:(0:ℝ) < T.card:=Nat.cast_pos.mpr (card_pos.mpr c.nonempty)
 have hm:0 < M:=by linarith [c.large]
 have h₂:U.image (pr ∘ X)⊆T.image pr:=by rw [← image_image]; exact qZ33 _ c.cover
 change _*(D.card:ℝ)*N≤_
 apply le_trans (qZ0 (qZ0
  (Nat.cast_le.mpr (qZ6 h₂)) (Nat.cast_nonneg _)) hN)
 apply qZ9 _ ht
 linarith only [qZ0 hh (by positivity:0≤M*P.card),
  qZ1 h₁ (by positivity:0≤(T.image pr).card*N)]
lemma Burst.window (c:Cloud P U X T K M) (b:Burst T M pr q (N^2))
  (hN:0 < N) (hH:2*K*N≤ H):
  TestWindow P U H (M^21/N) X pr q:=by
 have hm:1≤M:=by linarith [c.large]
 have hk:0≤K:=(Nat.cast_nonneg _).trans c.size
 have hp:0≤ H:=(by positivity:0≤2*K*N).trans hH
 constructor
 ·have h₁:((U.image (pr ∘ X)).card:ℝ)≤K:=by
   rw [← image_image]
   exact (Nat.cast_le.mpr (card_image_le.trans (qZ6 c.cover))).trans c.size
  rw [qZ35,qZ25 hN]
  exact le_trans (by gcongr:_≤2*K*N) (hH.trans (le_mul_of_one_le_left hp (qZ37 hm)))
 ·intro x hx
  rw [div_pow,qZ35,qZ25 (by positivity),← pow_mul]
  apply (b.points c (qZ32 _) x).trans
  exact qZ0 (qZ8 hm (by decide)) (Nat.cast_nonneg _)
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {C H T δ:ℝ} {z:Cmp} {A:Finset Cmp} {G:Finset Motion} {g:Motion} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {K:ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y:ℂ→ι} {T:Finset ι} {M N:ℝ} {pr q:ι→+κ} {φ:Motion→ι ≃+ι}
lemma Good.trivial (r:Regular P C H) (a:Good P H A):
  (A.card:ℝ)≤128*scale P C:=by
 simpa using cost_first r a (δ:=1) (by
  rw [one_pow]
  exact a.full_cost r a.sides.left_mem) zero_le_one
structure Permitted (G:Finset Motion) (φ:Motion→ι ≃+ι)
  (pr q:ι→+κ):Prop where
 parent:∀ g∈G,keeps (φ g) pr
 child:∀ g∈G,keeps (φ g) q
def sameDigit (A:Finset Cmp) (φ:Motion→ι ≃+ι) (pr q:ι→+κ):=
 ∀ z∈A,∀ w∈A,agrees pr q (φ (ofPair z)) (φ (ofPair w))
set_option maxHeartbeats 1600000 in
lemma TestWindow.both (r:Regular P C H) (a:Good P H A)
  (w:TestWindow P U H δ X pr q)
  (hu:U⊆P) (hf:∀ z∈A,z.1∈U ×ˢ U)
  (h:transports (A.image ofPair) U P X Y φ)
  (hk:Permitted (A.image ofPair) φ pr q)
  (ha:sameDigit A φ pr q) (hd:0≤δ) (hd':2*δ≤1):
  (A.card:ℝ)≤128*δ*scale P C:=by
 rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
 ·have:=scale_nn P r.pos
  simp only [qZ49,Nat.cast_zero]; positivity
 have he:∀ g∈A.image ofPair,agrees pr q (φ g) (φ (ofPair y)):=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
  exact ha _ hz _ hy
 have hs:=hk.child _ (qZ5 ofPair hy)
 apply cost_both r a _ _ hd
 ·exact w.cost (f:=left) r a hu Subset.rfl (fun _ hz=> qZ3.mpr
   ⟨(qZ3.mp (hf _ hz)).1,(a.sides.inside _ hz).2⟩) h hs hk.parent he hd hd'
 ·exact w.cost (f:=right) r a hu Subset.rfl (fun _ hz=> qZ3.mpr
   ⟨(qZ3.mp (hf _ hz)).2,(qZ14.mp (mem_comparisons.mp (a.all hz)).2.1).2.1⟩)
   h hs hk.parent he hd hd'
lemma Burst.cost (r:Regular P C H) (a:Good P H A)
  (c:Cloud P U X T K M) (hf:∀ z∈A,z.1∈U ×ˢ U)
  (h:transports (A.image ofPair) U P X Y φ)
  (hk:Permitted (A.image ofPair) φ pr q)
  (b:Burst T M pr q (N^2)) (hN:0 < N) (hH:2*K*N≤ H)
  (ha:sameDigit A φ pr q):
  (A.card:ℝ)*N≤256*M^21*scale P C:=by
 have hs:=scale_nn P r.pos
 have hm:0 < M:=by linarith [c.large]
 by_cases hd:2*(M^21/N)≤1
 ·have he:=(b.window c hN hH).both r a c.sub hf h hk ha (by positivity) hd
  rw [← qZ11,qZ35,qZ25 hN] at he
  linarith only [he,show 0≤M^21*scale P C by positivity]
 ·rw [← qZ11,qZ21 hN,one_mul] at hd
  exact (qZ28 (a.trivial r) (qZ34 hd) hN.le (by positivity)).trans_eq (by ring)
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H T B R:ℝ} {p:Seg} {D E:Finset Seg} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K Q:ℝ}
open Additive
structure Reserves (K Z B M:ℝ) (k m:ℕ):Prop extends Room K Z B where
 extra:Z^5000≤M
 head:M≤exp k
 start:0 < k
 span:3*k≤ m
 spanLarge:M^50≤(2:ℝ)^m
 spanSmall:(2:ℝ)^m≤B
 slack:exp (binaryLoss m+k)≤B
variable {k m:ℕ} {M N:ℝ} {X:ℂ→ι} [AddCommGroup ι] {T E:Finset ι} {U' V':Finset ℂ}
lemma Reserves.zle (h:Reserves K Z B M k m) {i:ℕ} (hi:i≤5000):Z^i≤M:=
 (qZ8 (by linarith [h.base]:1≤Z) hi).trans h.extra
lemma Reserves.medium (h:Reserves K Z B M k m):Z≤M:=by
 simpa using h.zle (i:=1) (by decide)
lemma Reserves.huge (h:Reserves K Z B M k m):1024≤M:=h.base.trans h.medium
lemma Reserves.mpos (h:Reserves K Z B M k m):0 < M:=h.zpos.trans_le h.medium
lemma Reserves.cutoff (a:Bed P U V I F C H K Q Z)
  (h:Reserves K Z B M k m) (hn:N≤B):2*K*N≤ H:=by
 have ht:=h.kpos
 have hp:=h.bpos
 have hh:2*B≤K:=by
  apply le_trans _ (h.out (show 2≤512 by decide))
  nlinarith [h.ble]
 linarith only [a.room,qZ0 hn ht.le,qZ1 hh ht.le]
lemma Reserves.pos (h:Reserves K Z B M k m):1≤ m:=by
 have:=h.span
 have:=h.start
 omega
structure Chosen (P U V U' V':Finset ℂ) (K Z M B H:ℝ) (k m:ℕ)
  (X:ℂ→ι) (T E:Finset ι) (R:ℝ):Prop where
 sub₁:U'⊆U
 sub₂:V'⊆V
 large₁:U.card≤4*U'.card
 large₂:V.card≤4*V'.card
 whole:T=(U' ∪ V').image X
 bound:Range P H R (Z^16)
 patch:Patch P U' V' R (Z^16) X T
 scale:Reserves K Z B M k m
 cloud:Cloud P (U' ∪ V') X T K M
 small:Small T k
 subset:E⊆T
 loss:(T.card:ℝ)≤exp (binaryLoss m)*E.card
 long:steps T (halo T) E (tolerance m) m
lemma Bed.choose_labels (a:Bed P U V I F C H K Q Z)
  (h:Reserves K Z B M k m)
  (hb:compatible P H (U ×ˢ V) X I F)
  (h₀:∃ D⊆U,4*(U \ D).card≤U.card∧((D.image X).card:ℝ)≤N)
  (hn:0≤N) (hs:B*N≤K):
  ∃ U' V' T E R,Chosen P U V U' V' K Z M B H k m X T E R:=by
 obtain ⟨U',hu,V',hv,R,hl,hr,he,hR,hP⟩:=a.patch h.toRoom hb h₀ hn hs
 let T:=(U' ∪ V').image X
 have c:=hP.cloud h.toRoom hR hn hs he
 have hd:Cloud P (U' ∪ V') X T K M:=⟨c.large.trans h.extra,c.nonempty,c.size,c.sub,c.cover,
  c.diff.trans (qZ0 h.extra (Nat.cast_nonneg _)),
  fun _ hi=> (c.cap _ hi).trans (qZ0 h.extra (Nat.cast_nonneg _))⟩
 have hh:=hd.small h.start h.head
 obtain ⟨E,hE,hc,hs'⟩:=hh.local_steps h.span
 exact ⟨U',V',T,E,R,hu,hv,hl,hr,rfl,hR,hP,h,hd,hh,hE,hc,hs'⟩
lemma Chosen.visible (c:Chosen P U V U' V' K Z M B H k m X T E R)
  (a:Bed P U V I F C H K Q Z) [AddCommGroup κ] (p:ι→+κ)
  (hp:Most U Q 2 (depthRange P B (p ∘ X))):
  ∃ d∈E-E,p d≠0:=by
 have h:=c.scale
 have hw:=joint_wide a h.toRoom hp c.sub₁ c.large₁
 rw [← image_image] at hw
 have ht:U'.image X⊆T:=by rw [c.whole]; exact qZ33 X qZ39
 apply c.small.visible p c.subset c.loss
 exact (h.slack.trans_lt (lt_self_pow₀ (by linarith [h.ble]:1 < B)
  (show 1 < (125:ℕ) by decide))).trans_le
   (hw.trans (Nat.cast_le.mpr (qZ6 (qZ33 _ ht))))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {n:ℕ} {p:Seg} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {p:ι→+ι} {φ:ι ≃+ι} {d:ι}
def drop (p:ι→+ι):ℕ→(ι→+ι)
 | 0=> AddMonoidHom.id _
 | n+1=> p.comp (drop p n)
lemma drop_succ (p:ι→+ι) (n:ℕ) (x:ι):
  drop p (n+1) x=p (drop p n x):=rfl
lemma drop_add (p:ι→+ι) (m n:ℕ) (x:ι):
  drop p (m+n) x=drop p m (drop p n x):=by
 induction m with
 | zero=> rw [zero_add]; rfl
 | succ m ih=> rw [Nat.succ_add,drop_succ,ih,drop_succ]
lemma drop_vanish (h:drop p n d=0) {m:ℕ} (hm:n≤ m):
  drop p m d=0:=by
 rw [← Nat.sub_add_cancel hm,drop_add,h,map_zero]
def commutes (p:ι→+ι) (φ:ι ≃+ι):=∀ x,p (φ x)=φ (p x)
lemma commutes.iter (h : commutes p φ) (j : ℕ) : commutes (drop p j) φ := by
  intro x
  induction j with
  | zero => rfl
  | succ j ih => rw [drop_succ,drop_succ,ih,h]
lemma commutes.keeps (h:commutes p φ):keeps φ p:=by
 intro x
 rw [h,map_eq_zero_iff φ φ.injective]
lemma depth_vanish {X:ℕ→ℂ→ι} (step:∀ i,p ∘ X (i+1)=X i)
  (x:ℂ) (h:X 0 x=0) (j:ℕ):
  drop p j (X j x)=0:=by
 induction j with
 | zero=> exact h
 | succ j ih=>
  have hh:p (X (j+1) x)=X j x:=congrFun (step j) x
  rw [drop_add,show drop p 1 (X (j+1) x)=X j x from hh,ih]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {H B s:ℝ} {p:Seg} {z:Cmp} {A:Finset Cmp} {g:Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg}
variable [AddCommGroup ι] {p:ι→+ι} {X:ℕ→ℂ→ι} {m:ℕ}
structure ScalarData (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset Seg)
  (H B:ℝ) (X:ℕ→ℂ→ι) (p:ι→+ι):Prop where
 step:∀ j,p ∘ X (j+1)=X j
 deep:∀ᶠ j:ℕ in Filter.atTop,Set.InjOn (X j) (P:Set ℂ)
 base:∀ x∈U ∪ V,X 0 x=0
 first:((U.image (X 1)).card:ℝ)≤B
 affine:∀ j,compatible P H (U ×ˢ V) (X j) I F
 action:∀ i∈I,∀ A:Finset Cmp,Both P H A→(∀ z∈A,z.1∈U ×ˢ V)→
  (∀ z∈A,z.2∈F i)→∃ (Y:ℕ→ℂ→ι) (φ:Motion→ι ≃+ι) (tag:Motion→ι→ι),
   Link A (X 1) (Y 1)∧determined A (X 1) (Y 1) tag∧
   (∀ j,transports (A.image ofPair) (U ∪ V) P (X j) (Y j) φ)∧
   (∀ g∈A.image ofPair,commutes p (φ g))∧
   ∀ z∈A,∀ w∈A,tag (ofPair z)=tag (ofPair w)→
    agrees p (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair w))
lemma ScalarData.ladder (s:ScalarData P U V I F H B X p):
  Ladder P U V I F H B X p:=by
 refine ⟨s.step,s.first,s.deep,fun j=> (s.affine j).aligned,?_⟩
 intro i hi A a hs ht m
 obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩:=s.action _ hi _ a hs ht
 exact ⟨Y 1,Y (m+1),φ,t,h₁,h₂,(h₃ _).mono Subset.rfl qZ39 Subset.rfl,
  fun _ hg=> (h₄ _ hg).keeps,h₅⟩
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {B R s:ℝ} {D:Finset Seg} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
set_option maxHeartbeats 1600000 in
lemma set_overlap {I:Finset ι} {J:Finset κ} {F:ι→ Finset κ}
  (h:∀ i∈I,F i⊆J):
  (∑ i∈I,((F i).card:ℝ))^2≤
   J.card*∑ i∈I,∑ j∈I,((F i ∩ F j).card:ℝ):=by
 let d (k:κ):ℝ:=∑ i∈I,if k∈F i then 1 else 0
 have hc (D:Finset κ) (hD:D⊆J):
   (D.card:ℝ)=∑ k∈J,if k∈D then (1:ℝ) else 0:=by
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]
 have h₁:∑ i∈I,((F i).card:ℝ)=∑ k∈J,d k:=by
  unfold d
  rw [sum_comm (s:=J)]
  exact sum_congr rfl fun i hi=> hc _ (h i hi)
 have h₂:∑ i∈I,∑ j∈I,((F i ∩ F j).card:ℝ)=∑ k∈J,d k^2:=by
  simp only [d,sq,sum_mul_sum]
  rw [sum_comm (s:=J)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=J)]
  apply sum_congr rfl
  intro j _
  rw [hc _ (qZ50.trans (h _ hi))]
  simp [ite_and,inter_comm,inter_assoc,inter_left_comm]
 rw [h₁,h₂]
 have hs:=qZ58 J d (fun _=> (1:ℝ))
 simpa [mul_comm] using hs
set_option maxHeartbeats 1600000 in
lemma many_overlap {I:Finset ι} {J:Finset κ} {F:ι→ Finset κ}
  (h:∀ i∈I,F i⊆J) (hi:I.Nonempty)
  (hr:0 < R) (hb:2≤B)
  (h₁:∀ i∈I,R≤B*(F i).card)
  (h₂:(J.card:ℝ)≤B*R):
  ∃ i∈I,∃ D⊆I,(I.card:ℝ)≤B^5*D.card∧
   ∀ j∈D,R≤B^4*(F i ∩ F j).card:=by
 let v (i j:ι):ℝ:=(F i ∩ F j).card
 let W i:=∑ j∈I,v i j
 obtain ⟨i,hi',he⟩:=I.exists_max_image W hi
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hi)
 have hb':0 < B:=by linarith
 have h₃:(I.card:ℝ)*R≤B^3*W i:=by
  have hh:=qZ12 h₁
  rw [qZ29,nsmul_eq_mul,← mul_sum] at hh
  have hv:=qZ10 (by positivity) hh 2
  rw [mul_pow B] at hv
  have h₄:=qZ64 I W _ he
  rw [nsmul_eq_mul] at h₄
  have h₅:(∑ j∈I,((F j).card:ℝ))^2≤
    B*R*(I.card*W i):=
   (set_overlap h).trans (qZ28 h₂ h₄
    (qZ53 fun _ _=> qZ53 fun _ _=> Nat.cast_nonneg _) (by positivity))
  apply qZ20 _ (mul_pos hp hr)
  linarith only [hv,qZ1 h₅ (qZ32 B)]
 let D:=I.filter fun j=> R≤B^4*v i j
 refine ⟨i,hi',D,qZ4 ..,?_,fun _ hj=> (qZ2.mp hj).2⟩
 have h₄:B^4*W i≤(I.card:ℝ)*R+D.card*(B^5*R):=by
  unfold W
  rw [mul_sum,← nsmul_eq_mul,← qZ29,← nsmul_eq_mul,← qZ29]
  unfold D
  rw [sum_filter,← qZ45]
  apply qZ12
  intro j hj
  split
  ·have hv:v i j≤B*R:=
    (Nat.cast_le.mpr (qZ6 (qZ52.trans (h _ hj)))).trans h₂
   linarith only [hr,qZ1 hv (by positivity:0≤B^4)]
  ·rw [add_zero]
   exact qZ34 (by assumption)
 apply qZ9 _ hr
 linarith only [h₄,qZ1 h₃ hb'.le,
  qZ0 hb (by positivity:0≤I.card*R)]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {T:ℝ} {z:Cmp} {A:Finset Cmp} {g:Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable [AddCommGroup ι] {T J:Finset ι} {X Y:ℂ→ι} {M:ℝ} {φ ψ:ι ≃+ι} {x y:ι}
def translated (T:Finset ι) (φ:ι ≃+ι) (x:ι):=T.image (fun t=> φ t+x)
lemma translated_self (h:J⊆translated T φ x):
  (translated T φ x - J).card≤(T-T).card:=by
 have hs:translated T φ x - J⊆(T-T).image φ:=by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
  obtain ⟨a',ha',rfl⟩:=qZ7.mp ha
  obtain ⟨b',hb',rfl⟩:=qZ7.mp (h hb)
  exact qZ7.mpr ⟨_,sub_mem_sub ha' hb',by rw [map_sub,qZ27]⟩
 exact (qZ6 hs).trans card_image_le
def relative (φ ψ:ι ≃+ι):=ψ.trans φ.symm
lemma translated_pair (φ ψ:ι ≃+ι) (x y:ι):
  (T-T.image (relative φ ψ)).card≤(translated T φ x - translated T ψ y).card:=by
 apply qZ16 (fun z=> φ z+(x-y))
 ·intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp ht
  obtain ⟨b',hb',rfl⟩:=qZ7.mp hb
  refine mem_sub.mpr ⟨_,qZ5 (fun t=> φ t+x) ha,
   _,qZ5 (fun t=> ψ t+y) hb',?_⟩
  simp only [relative,AddEquiv.trans_apply,map_sub,AddEquiv.apply_symm_apply]
  abel
 ·exact fun _ _ _ _ e=> φ.injective (add_right_cancel e)
lemma mixed_of_overlap (hT:T.Nonempty) (hm:0≤M)
  (hd:((T-T).card:ℝ)≤M*T.card)
  (hx:J⊆translated T φ x) (hy:J⊆translated T ψ y)
  (hs:(T.card:ℝ)≤M*J.card):
  Mixed T M (relative φ ψ):=by
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
 have h₁:=(Nat.mul_le_mul_right J.card (translated_pair (T:=T) φ ψ x y)).trans
  ((ruzsa_triangle_inequality_sub_sub_sub _ _ _).trans
   (Nat.mul_le_mul (translated_self hx) (translated_self hy)))
 have h₂:((T-T.image (relative φ ψ)).card:ℝ)*J.card≤((T-T).card:ℝ)^2:=by
  rw [sq]; exact_mod_cast h₁
 have h₃:=h₂.trans (qZ10 (by positivity) hd 2)
 unfold Mixed
 apply qZ9 _ ht
 linarith only [qZ1 hs (Nat.cast_nonneg (α:=ℝ)
  (T-T.image (relative φ ψ)).card),qZ1 h₃ hm]
def markedY (A:Finset Cmp) (Y:ℂ→ι) (g:Motion):=
 (groupAt A g).image fun z=> Y z.2.1
lemma aligned.cardY (b:aligned A X Y) (g:Motion):
  (marked A (table X Y) g).card≤(markedY A Y g).card:=by
 apply qZ16 _ _ (b.table_inj g).2
 intro i hi
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hi
 exact qZ5 (fun z=> Y z.2.1) hz
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {Z C H T R:ℝ} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {T:Finset ι} {X Y:ℂ→ι} {φ:Motion→ι ≃+ι} {D:Finset Cmp}
lemma transports.on_source (a:Good P H A) (hs:∀ z∈A,z.1.1∈U)
  (h:transports (A.image ofPair) U P X Y φ)
  {z w} (hz:z∈A) (hw:w∈A) (he:ofPair z=ofPair w):
  Y z.2.1 - Y w.2.1=φ (ofPair z) (X z.1.1 - X w.1.1):=by
 have h₀:=h _ (qZ5 _ hz) _ (hs _ hz) (by rw [first]; exact (a.sides.inside _ hz).2)
  _ (hs _ hw) (by rw [he,first]; exact (a.sides.inside _ hw).2)
 rwa [first,he,first,← he] at h₀
lemma transports.aligned (a:Good P H A) (hs:∀ z∈A,z.1.1∈U)
  (h:transports (A.image ofPair) U P X Y φ):Local.aligned A X Y:=by
 intro z hz w hw he
 rw [← qZ51 (a:=Y _),h.on_source a hs hz hw he,map_eq_zero_iff _ (φ _).injective,
  qZ51]
def offset (X Y:ℂ→ι) (φ:Motion→ι ≃+ι) (z:Cmp):=
 Y z.2.1 - φ (ofPair z) (X z.1.1)
lemma transports.inside (a:Good P H A) (hs:∀ z∈A,z.1.1∈U)
  (h:transports (A.image ofPair) U P X Y φ) (hu:U.image X⊆T)
  (hd:D⊆A) (hz:z∈A):
  markedY D Y (ofPair z)⊆translated T (φ (ofPair z)) (offset X Y φ z):=by
 intro i hi
 obtain ⟨w,hw,rfl⟩:=qZ7.mp hi
 obtain ⟨hw',he⟩:=qZ2.mp hw
 have hx:=h.on_source a hs hz (hd hw') he.symm
 rw [map_sub] at hx
 exact qZ7.mpr ⟨_,hu (qZ5 _ (hs _ (hd hw'))),
  by unfold offset; linear_combination (norm:=abel) hx⟩
set_option maxHeartbeats 1600000 in
lemma Range.samples (r:Regular P C H) (a:Good P H A)
  (h:Range P H R Z)
  (hb:∀ z∈A,balanced R Z P.card (loads P X z.1.1))
  (b:aligned A X Y):
  ∃ D⊆A,∃ F⊆D,(A.card:ℝ)≤F.card+128*Z⁻¹*scale P C∧
   (∀ z∈F,R≤Z^5*(markedY D Y (ofPair z)).card)∧
   (∀ g,markedY D Y g⊆occupied P Y (R*Z^5)):=by
 have hz:=h.zpos
 obtain ⟨D,hD,h₀,h₁⟩:=trim_fit r a a.sides b h.base (fun _ hx=> h.alloc (hb _ hx))
 obtain ⟨F,hF,h₂,h₃⟩:=h.dense r (a.mono hD) (a.sides.mono hD) (b.mono hD)
  (fun _ hx=> hb _ (hD hx))
 refine ⟨_,hD,_,hF,by linarith only [h₁,h₃],?_,?_⟩
 ·intro z hz'
  rw [mul_comm]
  exact (h₂ z hz').trans (qZ0 (Nat.cast_le.mpr ((b.mono hD).cardY _))
   (by positivity))
 ·intro g i hi
  obtain ⟨z,hx,rfl⟩:=qZ7.mp hi
  have hh:=(qZ2.mp hx).1
  have ht:weighty P Y (R*Z^5) z.2.1:=(h.transfer (hb _ (hD hh)) (h₀ _ hh)).1
  exact ht.mem (a.sides.inside _ (hD hh)).2
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U V:Finset ℂ} {Z C H T B R:ℝ} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset Seg} {K:ℝ}
variable {U' V':Finset ℂ} {M:ℝ} {m k:ℕ} [AddCommGroup ι] {X Y:ℂ→ι} {T E:Finset ι} {φ:Motion→ι ≃+ι}
set_option maxHeartbeats 1600000 in
lemma Chosen.mixing (r:Regular P C H)
  (c:Chosen P U V U' V' K Z M B H k m X T E R)
  (a:Good P H A) (hc:threshold P C Z < A.card)
  (hs:∀ z∈A,z.1.1∈U' ∪ V')
  (h:transports (A.image ofPair) (U' ∪ V') P X Y φ):
  ∃ z₀∈A,∃ D⊆A,Local.scale P C < M*D.card∧
   ∀ z∈D,Mixed T M (relative (φ (ofPair z₀)) (φ (ofPair z))):=by
 have t:=c.scale
 have hz:=t.zpos
 have hz':1≤Z:=by linarith [t.base]
 have hh:=c.bound.pos
 have he:=scale_nn P r.pos
 have hb (z) (hz:z∈A):balanced R (Z^16) P.card (loads P X z.1.1):=
  c.patch.heavy _ (c.patch.used (qZ5 _ (hs _ hz)))
 obtain ⟨D,hD,J,hJ,h₁,h₂,h₃⟩:=c.bound.samples r a hb (h.aligned a hs)
 have hl:Local.scale P C < Z*J.card:=by
  have hx:128*(Z^16)⁻¹*Local.scale P C≤128*Z⁻¹*Local.scale P C:=by
   gcongr
   exact qZ30 hz' (show (16:ℕ)≠0 by decide)
  unfold threshold at hc
  apply lt_of_mul_lt_mul_left (a:=Z⁻¹) _ (by positivity)
  rw [← qZ23,inv_mul_cancel₀ hz.ne',one_mul]
  linarith only [h₁,hx,hc,qZ42 (inv_nonneg.mpr hz.le) he]
 have hj:J.Nonempty:=card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (he.trans_lt hl) hz.le))
 obtain ⟨z,hz₀,W,hW,hw,hq⟩:=many_overlap
  (F:=fun z=> markedY D Y (ofPair z)) (I:=J)
  (fun _ _=> h₃ _) hj hh (by
   have:=c.bound.base
   exact le_trans this (qZ30 (by linarith) (by decide:(5:ℕ)≠0)))
  h₂ (by
   rw [mul_comm]
   exact occupied_card r.nonempty Y (by positivity))
 have hd:=hJ.trans hD
 refine ⟨z,hd hz₀,W,hW.trans hd,hl.trans_le ?_,?_⟩
 ·apply (qZ1 hw hz.le).trans
  rw [← qZ23,← pow_mul,← pow_mul,← pow_succ']
  exact qZ0 (t.zle (by decide)) (Nat.cast_nonneg _)
 ·intro w h'
  have hh':=hq w h'
  have h₄:=h.inside a hs c.patch.used hD (hd hz₀)
  have h₅:=h.inside a hs c.patch.used hD (hd (hW h'))
  apply mixed_of_overlap c.cloud.nonempty t.mpos.le c.cloud.diff
   (qZ50.trans h₄) (qZ52.trans h₅)
  apply c.patch.upper.trans
  rw [mul_comm R]
  apply (qZ1 hh' (by positivity:0≤(Z^16)^2)).trans
  rw [← qZ23,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact qZ0 (t.zle (by decide)) (Nat.cast_nonneg _)
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {T s:ℝ} {p:Seg} {z:Cmp} {D E:Finset Seg} {A:Finset Cmp} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] [AddCommGroup κ] {T:Finset ι} {M K:ℝ} {X:ℂ→ι} {φ:ι ≃+ι}
def ties (T:Finset ι) (f:ι→κ):=(T ×ˢ T).filter fun p=> f p.1=f p.2
set_option maxHeartbeats 1600000 in
lemma Cloud.ties (c:Cloud P U X T K M) (p:ι→+κ):
  ((Local.ties T p).card:ℝ)*(T.image p).card≤M*(T.card:ℝ)^2:=by
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (c.nonempty.image p))
 have hm:0 < M:=by linarith [c.large]
 rw [mul_comm M,sq,qZ23,← qZ25 hp,qZ11]
 apply Spatial.count_by (f:=Prod.fst) (I:=T) _ le_rfl (by positivity)
 ·intro E he hh
  rw [qZ25 hp,mul_comm (E.card:ℝ),mul_comm (T.card:ℝ)]
  apply le_trans _ c.diff
  have h₀:E.image Prod.snd⊆T:=
   qZ54.mpr fun _ hx=> (qZ3.mp (qZ2.mp (he hx)).1).2
  have h₁:Set.InjOn Prod.snd (E:Set (ι × ι)):=
   fun _ hx _ hy e=> Prod.ext (hh _ hx _ hy) e
  have h₂:∀ a∈E.image Prod.snd,∀ b∈E.image Prod.snd,p a=p b:=by
   intro a ha b hb
   obtain ⟨x,hx,rfl⟩:=qZ7.mp ha
   obtain ⟨y,hy,rfl⟩:=qZ7.mp hb
   rw [← (qZ2.mp (he hx)).2,← (qZ2.mp (he hy)).2,hh _ hx _ hy]
  rw [← card_image_of_injOn h₁,← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Additive.diff_fiber p h₂).trans
   (qZ6 (sub_subset_sub Subset.rfl h₀)))
 ·exact fun _ hx=> (qZ3.mp (qZ2.mp hx).1).1
set_option maxHeartbeats 1600000 in
lemma Cloud.project (c:Cloud P U X T K M) (h:Mixed T M φ)
  (p:ι→+κ):
  (((T-T.image φ).image p).card:ℝ)≤M^40*(T.image p).card:=by
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
 have hm:0 < M:=by linarith [c.large]
 obtain ⟨J,hj,h₀,h₁⟩:=Additive.pool p (c.nonempty.image p)
  (D:=T) (fun _ hx=> qZ5 _ hx)
 have h₂:=Additive.diff_fiber (A:=T-T.image φ) p h₁
 obtain ⟨x,hx⟩:=c.nonempty
 have hh:((T-T.image φ)-J).card≤(T+spanTwo T φ - T).card:=by
  apply qZ16 (fun z=> z+φ x)
  ·intro z hz
   obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
   obtain ⟨u,hu,s,hs,rfl⟩:=mem_sub.mp ha
   obtain ⟨v,hv,rfl⟩:=qZ7.mp hs
   have he:0∈block T:=mem_sub.mpr ⟨_,qZ47 hx hx,_,qZ47 hx hx,sub_self _⟩
   have hf:x-v∈block T:=mem_sub.mpr ⟨_,qZ47 hx hx,_,qZ47 hv hx,
    qZ27 ..⟩
   exact mem_sub.mpr ⟨_,qZ47 hu (qZ47 he (qZ5 φ hf)),
    b,hj hb,by rw [map_sub]; abel⟩
  ·exact fun _ _ _ _ e=> add_right_cancel e
 have h₃:(((T-T.image φ).image p).card:ℝ)*J.card≤M^40*T.card:=by
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr (h₂.trans hh)).trans (c.growth h)
 have h₄:(T.card:ℝ)≤J.card*(T.image p).card:=by exact_mod_cast h₀
 apply qZ9 _ ht
 linarith only [qZ0 h₄
  (Nat.cast_nonneg (α:=ℝ) ((T-T.image φ).image p).card),
  qZ0 h₃ (Nat.cast_nonneg (α:=ℝ) (T.image p).card)]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {T B s:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] [AddCommGroup κ] {T:Finset ι} {M:ℝ} {S:Finset α} {φ:α→ι ≃+ι}
def tuples (S:Finset α) (T:Finset ι) (p:ι→+κ) (φ:α→ι ≃+ι):=
 (S ×ˢ (T ×ˢ T) ×ˢ T ×ˢ T).filter fun x=>
  p (x.2.1.1-φ x.1 x.2.2.1)=p (x.2.1.2-φ x.1 x.2.2.2)
set_option maxHeartbeats 1600000 in
lemma tuples_min (p:ι→+κ) (hm:0≤M)
  (h:∀ s∈S,(((T-T.image (φ s)).image p).card:ℝ)≤M):
  (S.card:ℝ)*T.card^4≤M*(tuples S T p φ).card:=by
 rw [qZ17 (s:=tuples S T p φ) (f:=Prod.fst) (t:=S)
  (fun _ hx=> (qZ3.mp (qZ2.mp hx).1).1),Nat.cast_sum,
  mul_sum,← nsmul_eq_mul,← qZ29]
 apply qZ12
 intro s hs
 let f:=fun x:ι × ι=> p (x.1 - φ s x.2)
 have hc:=comparisons_cs (S:=T ×ˢ T) (f:=f) (B:=(T-T.image (φ s)).image p)
  (fun x hx=> qZ5 p (sub_mem_sub (qZ3.mp hx).1
   (qZ5 _ (qZ3.mp hx).2)))
 rw [qZ15,← sq,← pow_mul,show (2:ℕ)*2=4 by decide] at hc
 apply le_trans (b:=(((T-T.image (φ s)).image p).card:ℝ)*(comparisons (T ×ˢ T) f).card)
  (by exact_mod_cast hc)
 apply qZ28 (h _ hs) _ (Nat.cast_nonneg _) hm
 apply Nat.cast_le.mpr
 apply qZ16 (fun z=> (s,(z.1.1,z.2.1),(z.1.2,z.2.2)))
 ·intro z hz
  obtain ⟨h₀,h₁,h₂⟩:=mem_comparisons.mp hz
  obtain ⟨ha,hb⟩:=qZ3.mp h₀
  obtain ⟨hc,hd⟩:=qZ3.mp h₁
  exact qZ2.mpr ⟨qZ2.mpr ⟨qZ3.mpr ⟨hs,qZ3.mpr
   ⟨qZ3.mpr ⟨ha,hc⟩,qZ3.mpr ⟨hb,hd⟩⟩⟩,h₂⟩,rfl⟩
 ·intro x _ y _ e
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (Prod.ext e.2.1.1 e.2.2.1) (Prod.ext e.2.1.2 e.2.2.2)
lemma tuples_max {D:Finset (α × (ι × ι) × ι × ι)} (p:ι→+κ)
  (h₁:∀ x∈D,x.2.1∈ties T p∧x.2.2∈ties T p)
  (hm:0≤M)
  (he:∀ F⊆D,(∀ x∈F,∀ y∈F,x.2=y.2)→(F.card:ℝ)≤M):
  (D.card:ℝ)≤((ties T p).card:ℝ)^2*M:=by
 apply Spatial.count_by (I:=ties T p ×ˢ ties T p) (f:=Prod.snd)
  (fun _ hx=> qZ3.mpr (h₁ _ hx)) _ hm he
 rw [qZ15,Nat.cast_mul,sq]
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {s:ℝ} {z:Cmp} {D:Finset Seg}
variable {r q t a b z d M:ℝ}
lemma collision_arith
  (hs:0 < s) (ht:0 < t) (hr:0 < r) (hq:0 < q) (hz:0 < z)
  (hm:0≤M) (hd:0≤ d)
  (h₁:s*t^4≤M*r*a)
  (h₂:a≤ b*M)
  (h₃:b≤ d^2*(M*s/q))
  (h₄:d*z≤M*t^2):
  z^2*q≤M^5*r:=by
 have hx:s*t^4≤M*r*(d^2*(M*s/q)*M):=
  h₁.trans (qZ1 (h₂.trans
   (qZ0 h₃ hm)) (by positivity))
 rw [← qZ11,qZ35,← qZ11,qZ25 hq] at hx
 have hy:=qZ10 (by positivity) h₄ 2
 apply qZ20 _ (by positivity:0 < s*t^4)
 linarith only [qZ0 hx (qZ32 z),
  qZ0 hy (by positivity:0≤M^3*r*s)]
lemma ratio_arith (hm:1≤M) (hq:0 < q)
  (hz:1≤z) (h₁:z^2*q≤M^5*r) (h₂:r≤q*z)
  (h₃:a≤M*z^8):q*a≤M^46*r:=by
 have hp:0 < z:=by linarith
 have hb:0 < M:=by linarith
 have h₄:z≤M^5:=
  qZ20 (by linarith only [h₁,qZ1 h₂ (by positivity:0≤M^5)]) (mul_pos hp hq)
 have h₅:a≤M^41:=h₃.trans
  ((qZ1 (qZ10 hp.le h₄ 8) hb.le).trans_eq (by ring))
 have h₆:q≤M^5*r:=le_trans (le_mul_of_one_le_left hq.le (qZ37 hz)) h₁
 exact (qZ1 h₅ hq.le).trans
  ((qZ0 h₆ (by positivity:0≤M^41)).trans_eq (by ring))
variable {β:Type*} [DecidableEq β] {L:Finset β} {value size:Finset β→ℝ}
set_option maxHeartbeats 1600000 in
lemma ratio_max (hm:1≤M) (h₀:∀ I⊆L,0 < value I)
  (h₁:∀ I⊆L,1≤ size I)
  (h₂:∀ J⊆L,∀ I⊆J,value (J \ I)*value I=value J)
  (h₃:∀ I⊆L,value I≤M*(size I)^8)
  (h₄:∀ J⊆L,∃ I⊆J,(size I)^2*value (J \ I)≤M^5*size J):
  value L≤M^46*size L:=by
 obtain ⟨J,hJ,he⟩:=L.powerset.exists_max_image (fun I=> value I/size I) (powerset_nonempty _)
 have hj:=qZ41.mp hJ
 obtain ⟨I,hi,hh⟩:=h₄ _ hj
 have hs (D) (hd:D⊆L):0 < size D:=zero_lt_one.trans_le (h₁ D hd)
 have ht:=he I (qZ41.mpr (hi.trans hj))
 rw [qZ66 (hs _ (hi.trans hj)) (hs _ hj),← h₂ _ hj _ hi] at ht
 have hu:=qZ20
  (by linarith only [ht]:value I*size J≤value I*(value (J \ I)*size I))
  (h₀ _ (hi.trans hj))
 apply (qZ21 (hs _ Subset.rfl)).mp
 apply (he L (qZ41.mpr Subset.rfl)).trans
 rw [qZ21 (hs _ hj),← h₂ _ hj _ hi]
 exact ratio_arith hm (h₀ _ (qZ26.trans hj)) (h₁ _ (hi.trans hj))
  hh hu (h₃ _ (hi.trans hj))
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {T s:ℝ} {p:Seg} {z:Cmp} {D:Finset Seg} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] [AddCommGroup κ] {T:Finset ι} {M:ℝ} {S:Finset α} {φ:α→ι ≃+ι} {β:Type*} [DecidableEq β] {L:Finset β} {p:Finset β→ι→+κ} {same:Finset β→α→α→Prop} {value:Finset β→ℝ}
structure SplitCollision (S:Finset α) (T:Finset ι)
  (φ:α→ι ≃+ι) (p:Finset β→ι→+κ)
  (same:Finset β→α→α→Prop) (J:Finset β) where
 color:(ι × ι)→ Finset β
 sub:∀ w,color w⊆J
 ties:∀ z∈tuples S T (p J) φ,z.2.1∈Local.ties T (p (color z.2.2))∧
  z.2.2∈Local.ties T (p (color z.2.2))
 code:∀ z∈tuples S T (p J) φ,∀ w∈tuples S T (p J) φ,
  z.2=w.2→same (J \ color z.2.2) z.1 w.1
structure CollisionLaw (S:Finset α) (T:Finset ι) (M:ℝ) (L:Finset β)
  (φ:α→ι ≃+ι) (p:Finset β→ι→+κ)
  (same:Finset β→α→α→Prop) (value:Finset β→ℝ):Prop where
 pos:1≤M
 cost:((2:ℝ)^L.card)≤M
 src:S.Nonempty
 tgt:T.Nonempty
 weight:∀ I⊆L,0 < value I
 mult:∀ J⊆L,∀ I⊆J,value (J \ I)*value I=value J
 freq:∀ I⊆L,((ties T (p I)).card:ℝ)*(T.image (p I)).card≤M*T.card^2
 mix:∀ I⊆L,∀ s∈S,
  (((T-T.image (φ s)).image (p I)).card:ℝ)≤M*(T.image (p I)).card
 atom:∀ I⊆L,∀ F⊆S,(∀ x∈F,∀ y∈F,same I x y)→
  (F.card:ℝ)*value I≤M*S.card
 split:∀ I⊆L,Nonempty (SplitCollision S T φ p same I)
set_option maxHeartbeats 1600000 in
lemma CollisionLaw.part (c:CollisionLaw S T M L φ p same value)
  (J) (hj:J⊆L):
  ∃ I⊆J,((T.image (p I)).card:ℝ)^2*value (J \ I)≤M^5*(T.image (p J)).card:=by
 obtain ⟨sp⟩:=c.split J hj
 let D:=tuples S T (p J) φ
 obtain ⟨W,hw,hc,he⟩:=Additive.pool (fun z=> sp.color z.2.2) (powerset_nonempty J)
  (D:=D) (fun _ _=> qZ41.mpr (sp.sub _))
 have hm:0 < M:=zero_lt_one.trans_le c.pos
 have h₀:=tuples_min (p J) (by positivity) (c.mix J hj)
 have h₁:(D.card:ℝ)≤W.card*M:=by
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  apply qZ1 _ (Nat.cast_nonneg _)
  exact (qZ8 (by norm_num:(1:ℝ)≤2) (qZ6 hj)).trans c.cost
 have hs:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.src)
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.tgt)
 have hp:=(by positivity:0 < (S.card:ℝ)*T.card^4).trans_le h₀
 have hd:(0:ℝ) < D.card:=pos_of_mul_pos_right hp (by positivity)
 have hh:=pos_of_mul_pos_left (hd.trans_le h₁) hm.le
 obtain ⟨z,hz⟩:=card_pos.mp (Nat.cast_pos.mp hh)
 let I:=sp.color z.2.2
 have hi:I⊆J:=sp.sub _
 have hi':=hi.trans hj
 have hj':J \ I⊆L:=qZ26.trans hj
 have hq:=c.weight _ hj'
 have h₂:(W.card:ℝ)≤((ties T (p I)).card:ℝ)^2*(M*S.card/value (J \ I)):=by
  apply tuples_max _ _ (by positivity)
  ·intro F hf hg
   rw [qZ25 hq]
   have hu:F.image Prod.fst⊆S:=qZ54.mpr fun _ hx=>
    (qZ3.mp (qZ2.mp (hw (hf hx))).1).1
   have hin:Set.InjOn Prod.fst (F:Set (α × (ι × ι) × ι × ι)):=
    fun _ hx _ hy h=> Prod.ext h (hg _ hx _ hy)
   rw [← card_image_of_injOn hin]
   apply c.atom _ hj' _ hu
   intro s hs t ht
   obtain ⟨x,hx,rfl⟩:=qZ7.mp hs
   obtain ⟨y,hy,rfl⟩:=qZ7.mp ht
   have h':=sp.code _ (hw (hf hx)) _ (hw (hf hy)) (hg _ hx _ hy)
   rw [he _ (hf hx) _ hz] at h'
   exact h'
  ·intro x hx
   have h':=sp.ties _ (hw hx)
   rw [he _ hx _ hz] at h'
   exact h'
 exact ⟨I,hi,collision_arith hs ht
  (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hq
  (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hm.le (Nat.cast_nonneg _)
  h₀ h₁ h₂ (c.freq I hi')⟩
lemma CollisionLaw.bound (c:CollisionLaw S T M L φ p same value)
  (h:∀ I⊆L,value I≤M*((T.image (p I)).card:ℝ)^8):
  value L≤M^46*(T.image (p L)).card:=
 ratio_max (size:=fun I=> (T.image (p I)).card) c.pos c.weight
  (fun _ _=> by exact_mod_cast card_pos.mpr (c.tgt.image _)) c.mult h c.part
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
structure Digits (β:Type) where
 G:β→Type
 R:β→Type
 [group:∀ i,AddCommGroup (G i)]
 [field:∀ i,Field (R i)]
 p:β→ℕ
 prime:∀ i,(p i).Prime
 inj:Function.Injective p
 [char:∀ i,CharP (R i) (p i)]
 step:∀ i,G i→+G i
 digit:∀ i,G i→R i
 zero:∀ i,digit i 0=0
 add:∀ i x y,step i x=0→step i y=0→digit i (x+y)=digit i x+digit i y
 faithful:∀ i x,step i x=0→digit i x=0→x=0
instance (d:Digits β) (i:β) : AddCommGroup (d.G i) := d.group i
instance (d:Digits β) (i:β) : Field (d.R i) := d.field i
instance (d:Digits β) (i:β) : CharP (d.R i) (d.p i) := d.char i
abbrev Digits.Space (d:Digits β):=(j:β × Bool)→d.G j.1
abbrev Digits.Scalars (d:Digits β):=(j:β × Bool)→d.R j.1
namespace Digits
variable (d:Digits β)
def moduli (J:Finset β):ℕ:=∏ i∈J,d.p i
lemma moduli_pos (J:Finset β):0 < d.moduli J:=
 prod_pos (fun i _=> (d.prime i).pos)
lemma moduli_le {I J:Finset β} (h:I⊆J):d.moduli I≤ d.moduli J:=
 prod_le_prod_of_subset_of_one_le' h (fun i _ _=> (d.prime i).pos)
lemma read_mul (i:β) {x:d.G i} (hx:d.step i x=0) (n:ℕ):
  d.digit i (n • x)=n*d.digit i x:=by
 induction n with
 | zero=> rw [zero_smul,d.zero,Nat.cast_zero,zero_mul]
 | succ n ih=>
  rw [succ_nsmul,d.add _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx,ih,Nat.cast_succ,add_mul,one_mul]
lemma read_sub (i:β) {x y:d.G i} (hx:d.step i x=0) (hy:d.step i y=0):
  d.digit i (x-y)=d.digit i x - d.digit i y:=by
 rw [eq_sub_iff_add_eq,← d.add _ _ _ (by rw [map_sub,hx,hy,sub_self]) hy,sub_add_cancel]
lemma equal (i:β) {x y:d.G i} (hx:d.step i x=0) (hy:d.step i y=0):
  d.digit i x=d.digit i y ↔ x=y:=by
 constructor
 ·intro e
  exact qZ51.mp (d.faithful _ _ (by rw [map_sub,hx,hy,sub_self])
   (by rw [d.read_sub i hx hy,e,sub_self]))
 exact congrArg _
def cut (S:β × Bool→Prop) (e:β × Bool→ℕ):d.Space→+d.Space where
 toFun x j:=if S j then drop (d.step j.1) (e j) (x j) else 0
 map_zero':=by ext; simp
 map_add':=by intro x y; ext; simp [ite_add_ite]
def atFirst (e:β × Bool→ℕ) (J:Finset β):=
 d.cut (fun j=> j.1∈J∧j.2=false) (fun j=> e j - 1)
def child (e:β × Bool→ℕ) (J:Finset β):=
 d.cut (fun j=> j.1∈J) e
def parent (e:β × Bool→ℕ) (J:Finset β):=
 d.cut (fun j=> j.1∈J) (fun j=> e j+1)
lemma child_refines (e:β × Bool→ℕ) (J:Finset β):
  refines (d.child e J) (d.parent e J):=by
 intro x y h
 ext j
 have he:=congrFun h j
 by_cases hj:j.1∈J
 ·simp [child,parent,cut,hj,drop_succ] at he ⊢
  rw [he]
 simp [parent,cut,hj]
end Digits
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {S:Finset Cmp} {J:Finset β} {T:Finset d.Space} {φ ψ:d.Space ≃+d.Space} {v w:d.Scalars} {e:β × Bool→ℕ} {x y:d.Space}
open E89.Local.Digits
def bottom (d:Digits β) (x:d.Space):=∀ j,d.step j.1 (x j)=0
def reciprocal (d:Digits β) (v:d.Scalars):=∀ i,v (i,false)*v (i,true)=1
structure Diagonal (d:Digits β) (φ:d.Space ≃+d.Space) (v:d.Scalars):Prop where
 all:∀ S e,commutes (d.cut S e) φ
 unit:∀ j,v j≠0
 digit:∀ x,bottom d x→∀ j,d.digit j.1 (φ x j)=v j*d.digit j.1 (x j)
lemma Diagonal.bottom_iff (h:Diagonal d φ v):
  bottom d (φ x) ↔ bottom d x:=by
 have hh (x:d.Space):d.cut (fun _=> True) (fun _=> 1) x=0 ↔ bottom d x:=by
  rw [funext_iff]
  simp only [cut,AddMonoidHom.coe_mk,ZeroHom.coe_mk,if_true,Pi.zero_apply,bottom]
  rfl
 rw [← hh,← hh,h.all,φ.map_eq_zero_iff]
lemma Diagonal.relative (h:Diagonal d φ v) (h':Diagonal d ψ w):
  Diagonal d (Local.relative φ ψ) (w/v):=by
 have he:∀ x,φ (Local.relative φ ψ x)=ψ x:=fun x=> φ.apply_symm_apply _
 constructor
 ·intro T e x
  apply φ.injective
  rw [← h.all,he,he,h'.all]
 ·exact fun j=> div_ne_zero (h'.unit j) (h.unit j)
 ·intro x hx j
  have h₀:bottom d (Local.relative φ ψ x):=
   h.bottom_iff.mp (by rw [he]; exact h'.bottom_iff.mpr hx)
  have h₁:=h.digit _ h₀ j
  rw [he,h'.digit _ hx] at h₁
  rw [Pi.div_apply,qZ35,eq_div_iff (h.unit j),mul_comm]
  exact h₁.symm
lemma reciprocal_of_pair (h:Diagonal d φ v) (h':Diagonal d ψ w)
  (he:∀ i,v (i,false)*v (i,true)=w (i,false)*w (i,true)):
  reciprocal d (w/v):=by
 intro i
 simp only [Pi.div_apply,div_mul_div_comm,he]
 exact div_self (mul_ne_zero (h'.unit _) (h'.unit _))
lemma bottom.of_parent (hx:d.parent e J x=0):bottom d (d.child e J x):=by
 intro j
 have hh:=congrFun hx j
 by_cases hj:j.1∈J
 ·simpa [parent,child,cut,hj,drop_succ] using hh
 simp [child,cut,hj]
lemma bottom.eq (hx:bottom d x) (hy:bottom d y)
  (he:∀ j,d.digit j.1 (x j)=d.digit j.1 (y j)):x=y:=
 funext fun j=> (d.equal _ (hx j) (hy j)).mp (he j)
lemma Diagonal.agree (h:Diagonal d φ v) (h':Diagonal d ψ w)
  (he:∀ i∈J,∀ t,v (i,t)=w (i,t)) (e):
  agrees (d.parent e J) (d.child e J) φ ψ:=by
 intro x hx
 have he':=bottom.of_parent hx
 have h₀:=h.bottom_iff.mpr he'
 have h₁:=h'.bottom_iff.mpr he'
 have hu:φ (d.child e J x)=ψ (d.child e J x):=by
  apply h₀.eq h₁
  rintro ⟨i,t⟩
  rw [h.digit _ he',h'.digit _ he']
  by_cases hi:i∈J
  ·rw [he _ hi]
  ·simp [child,cut,hi,d.zero]
 unfold child at*
 rw [h.all,h'.all,hu]
lemma reciprocal.both (hv:reciprocal d v) (hw:reciprocal d w)
  (he:∀ i∈J,v (i,false)=w (i,false)):
  ∀ i∈J,∀ t,v (i,t)=w (i,t):=by
 intro i hi t
 cases t
 ·exact he _ hi
 have hn:w (i,false)≠0:=left_ne_zero_of_mul_eq_one (hw i)
 exact mul_left_cancel₀ hn (by rw [← he i hi,hv,he i hi,hw])
lemma Diagonal.permit (h:Diagonal d φ v) (e) (J:Finset β):
  keeps φ (d.parent e J)∧keeps φ (d.child e J):=
 ⟨(h.all _ _).keeps,(h.all _ _).keeps⟩
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {S:Finset Cmp} {z:Cmp} {J:Finset β} {T:Finset d.Space} {φ:d.Space ≃+d.Space} {v w:d.Scalars} {e:β × Bool→ℕ} {x y:d.Space}
open E89.Local.Digits
def baseDigit (d:Digits β) (e:β × Bool→ℕ) (x:d.Space) (i:β):=
 d.digit i (drop (d.step i) (e (i,false) - 1) (x (i,false)))
def ground (d:Digits β) (e:β × Bool→ℕ) (x:d.Space):=
 ∀ i,d.step i (drop (d.step i) (e (i,false)-1) (x (i,false)))=0
lemma ground.bottom (hx:ground d e x) (J:Finset β):
  Local.bottom d (d.atFirst e J x):=by
 rintro ⟨i,t⟩
 by_cases h:i∈J∧t=false
 ·obtain ⟨hi,rfl⟩:=h
  simpa [atFirst,cut,hi] using hx i
 ·simp [atFirst,cut,h]
lemma base_eq {i:β} (hi:i∈J) (e:β × Bool→ℕ) (x:d.Space):
  d.digit i (d.atFirst e J x (i,false))=baseDigit d e x i:=by
 simp [atFirst,cut,baseDigit,hi]
lemma ground.proj (hx:ground d e x) (hy:ground d e y):
  d.atFirst e J x=d.atFirst e J y ↔
  ∀ i∈J,baseDigit d e x i=baseDigit d e y i:=by
 constructor
 ·intro h i hi
  rw [← base_eq hi,← base_eq hi,h]
 ·intro h
  apply (hx.bottom J).eq (hy.bottom J)
  rintro ⟨i,t⟩
  by_cases h':i∈J∧t=false
  ·obtain ⟨hi,rfl⟩:=h'
   exact (base_eq hi _ _).trans ((h i hi).trans (base_eq hi _ _).symm)
  ·simp [atFirst,cut,h']
lemma Diagonal.read (h:Diagonal d φ v) (hx:ground d e x) (hy:ground d e y)
  {i:β} (hi:i∈J):
  d.digit i (d.atFirst e J (x-φ y) (i,false))=
   baseDigit d e x i - v (i,false)*baseDigit d e y i:=by
 have hu:=h.bottom_iff.mpr (hy.bottom J)
 have he:d.atFirst e J (φ y)=φ (d.atFirst e J y):=h.all _ _ _
 rw [map_sub,he,Pi.sub_apply,d.read_sub i (hx.bottom J (i,false)) (hu (i,false)),
  h.digit _ (hy.bottom J) (i,false),base_eq hi,base_eq hi]
def sameOn (d:Digits β) (f:Cmp→d.Scalars) (J:Finset β)
  (z w:Cmp):=∀ i∈J,f z (i,false)=f w (i,false)
def vanishSet (d:Digits β) (e:β × Bool→ℕ) (J:Finset β) (w:d.Space × d.Space):=
 J.filter fun i=> baseDigit d e w.1 i=baseDigit d e w.2 i
variable {f:Cmp→d.Scalars} {r:Cmp→d.Space ≃+d.Space}
lemma collide_eq (hh:∀ z∈S,Diagonal d (r z) (f z)) (ht:∀ x∈T,ground d e x)
  {z} (hz:z∈tuples S T (d.atFirst e J) r) {i} (hi:i∈J):
  baseDigit d e z.2.1.1 i - baseDigit d e z.2.1.2 i=
   f z.1 (i,false)*(baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i):=by
 obtain ⟨hm,he⟩:=qZ2.mp hz
 simp only [qZ3] at hm
 have h:=hh _ hm.1
 have h₀:=congrArg (fun x:d.Space=> d.digit i (x (i,false))) he
 rw [h.read (ht _ hm.2.1.1) (ht _ hm.2.2.1) hi,h.read (ht _ hm.2.1.2) (ht _ hm.2.2.2) hi] at h₀
 linear_combination h₀
set_option maxHeartbeats 1600000 in
lemma split_proj (hh:∀ z∈S,Diagonal d (r z) (f z))
  (ht:∀ x∈T,ground d e x) (J:Finset β):
  Nonempty (SplitCollision S T r (d.atFirst e) (sameOn d f) J):=by
 refine ⟨⟨vanishSet d e J,fun _=> qZ4 ..,?_,?_⟩⟩
 ·intro z hz
  have hm:=(qZ2.mp hz).1
  simp only [qZ3] at hm
  refine ⟨qZ2.mpr ⟨qZ3.mpr hm.2.1,
    ((ht _ hm.2.1.1).proj (ht _ hm.2.1.2)).mpr ?_⟩,
   qZ2.mpr ⟨qZ3.mpr hm.2.2,
    ((ht _ hm.2.2.1).proj (ht _ hm.2.2.2)).mpr (fun _ hi=> (qZ2.mp hi).2)⟩⟩
  intro i hi
  obtain ⟨hi',he⟩:=qZ2.mp hi
  exact qZ51.mp ((collide_eq hh ht hz hi').trans (by rw [he,sub_self,mul_zero]))
 ·intro z hz w hw he i hi
  obtain ⟨hi',hn⟩:=qZ24.mp hi
  have hn':baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i≠0:=
   sub_ne_zero.mpr fun h=> hn (qZ2.mpr ⟨hi',h⟩)
  have hw':=collide_eq hh ht hw hi'
  rw [← he] at hw'
  exact qZ59 hn' ((collide_eq hh ht hz hi').symm.trans hw')
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {R:ℝ} {J:Finset β} {e:β × Bool→ℕ} {a:d.Space}
namespace Digits
abbrev Word (d:Digits β) (J:Finset β):=(i:J)→ Fin (d.p i)
lemma word_count (d:Digits β) (J:Finset β):Fintype.card (d.Word J)=d.moduli J:=by
 simp only [Word,Fintype.card_pi,Fintype.card_fin,moduli]
 exact (prod_subtype J (p:=fun i=> i∈J) (by simp) d.p).symm
def coef (d:Digits β) {J:Finset β} (c:d.Word J) (i:J):=
 (c i).val*d.moduli (J.erase i.val)
lemma coef_lt (d:Digits β) {J:Finset β} (c:d.Word J) (i:J):
  d.coef c i < d.moduli J:=
 (Nat.mul_lt_mul_of_pos_right (c i).isLt (d.moduli_pos _)).trans_eq (mul_prod_erase J d.p i.property)
lemma coef_away (d:Digits β) {J:Finset β} (c:d.Word J) {i j:J} (hne:j≠i):
  (d.coef c j:d.R i)=0:=by
 rw [CharP.cast_eq_zero_iff _ (d.p i)]
 exact dvd_mul_of_dvd_right (dvd_prod_of_mem d.p (mem_erase.mpr
  ⟨fun h=> hne (Subtype.ext h.symm),i.property⟩)) _
lemma coef_here (d:Digits β) {J:Finset β} {c c':d.Word J} {i:J}
  (he:(d.coef c i:d.R i)=d.coef c' i):c i=c' i:=by
 have hp:(d.moduli (J.erase i.val):d.R i)≠0:=by
  rw [Ne,CharP.cast_eq_zero_iff _ (d.p i),moduli,
   (Nat.prime_iff.mp (d.prime i)).dvd_finsetProd_iff]
  rintro ⟨a,ha,h⟩
  exact (mem_erase.mp ha).1
   (d.inj ((Nat.prime_dvd_prime_iff_eq (d.prime _) (d.prime _)).mp h).symm)
 unfold coef at he
 rw [Nat.cast_mul,Nat.cast_mul] at he
 exact Fin.ext (CharP.natCast_injOn_Iio (d.R i) (d.p i) (show (c i).val < _ from (c i).isLt)
  (show (c' i).val < _ from (c' i).isLt) (qZ59 hp he))
def wordSum (d:Digits β) {J:Finset β} (u:β→d.Space) (c:d.Word J):d.Space:=
 ∑ i:J,d.coef c i • u i
variable {u:β→d.Space}
lemma read_sum (d:Digits β) {e:β × Bool→ℕ} {J:Finset β} {u:β→d.Space}
  (hc:∀ i,d.parent e J (u i)=0)
  (c:d.Word J) (i:J) (t:Bool):
  d.child e J (d.wordSum u c) (i,t)=d.coef c i • d.child e J (u i) (i,t):=by
 rw [wordSum,map_sum,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
 ·rw [map_nsmul,Pi.smul_apply]
 ·intro j _ hj
  rw [map_nsmul,Pi.smul_apply]
  have hh:d.step i (d.child e J (u j) (i,t))=0:=bottom.of_parent (hc j) (i,t)
  apply d.faithful i
  ·rw [map_nsmul,hh,smul_zero]
  rw [d.read_mul _ hh,d.coef_away c hj,zero_mul]
lemma sum_parent (d:Digits β) {e:β × Bool→ℕ} {J:Finset β} {u:β→d.Space}
  (hc:∀ i,d.parent e J (u i)=0) (c:d.Word J):
  d.parent e J (d.wordSum u c)=0:=by
 simp only [wordSum,map_sum,map_nsmul,hc,smul_zero,sum_const_zero]
end Digits
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {R:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {m:ℕ} {z:Cmp} {J:Finset β} {T E:Finset d.Space} {v w:d.Scalars} {e:β × Bool→ℕ} {a b x y:d.Space}
def killed (d:Digits β) (e:β × Bool→ℕ) (E:Finset d.Space):=
 ∀ x∈E-E,∀ j,drop (d.step j.1) (e j+1) (x j)=0
def lit (d:Digits β) (e:β × Bool→ℕ) (x:d.Space) (j:β × Bool):=
 drop (d.step j.1) (e j) (x j)≠0
structure Directions (d:Digits β) (e:β × Bool→ℕ) (E:Finset d.Space):Prop where
 killed:Local.killed d e E
 active:∀ j,∃ x∈E-E,lit d e x j
lemma Directions.both (h:Directions d e E) (i:β):
  ∃ x∈E-E,∃ y∈E-E,∀ t,lit d e (x+y) (i,t):=by
 obtain ⟨x,hx,he⟩:=h.active (i,false)
 obtain ⟨y,hy,hf⟩:=h.active (i,true)
 have h₀:0∈E-E:=by
  obtain ⟨a,ha,-⟩:=mem_sub.mp hx
  exact mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩
 by_cases hh:lit d e x (i,true)
 ·exact ⟨x,hx,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
 by_cases hh':lit d e y (i,false)
 ·exact ⟨y,hy,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
 refine ⟨x,hx,y,hy,?_⟩
 unfold lit at*
 simp only [not_not,ne_eq] at hh hh'
 rintro (_|_) <;> simp only [Pi.add_apply,map_add,hh,hh',add_zero,zero_add] <;> assumption
structure Increments (d:Digits β) (T:Finset d.Space) (e:β × Bool→ℕ)
  (J:Finset β) where
 seq:d.Word J→d.Space
 into:∀ c,seq c∈block T
 zero:∀ c,d.parent e J (seq c)=0
 base:(i:J)→Bool→d.R i
 nonzero:∀ i t,base i t≠0
 read:∀ c (i:J) t,d.digit i (d.child e J (seq c) (i,t))=(d.coef c i:d.R i)*base i t
lemma word_in_block {u v:β→d.Space} (hu:∀ i,u i∈E-E) (hv:∀ i,v i∈E-E)
  (ht:T.Nonempty) (hl:Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
  (hm:1≤ m) (hj:2*J.card≤ m) (hp:d.moduli J≤2^m)
  (c:d.Word J):
  d.wordSum (fun i=> u i+v i) c∈block T:=by
 let f:=fun z:J × Bool=> if z.2 then v z.1 else u z.1
 have he:=hl.long ht hm (I:=univ) (g:=f) (c:=fun z=> d.coef c z.1)
  (by simp [Fintype.card_prod]; omega)
  (fun z _=> by unfold f; split; exact hv _; exact hu _)
  (fun z _=> (d.coef_lt c z.1).trans_le hp)
 rw [Fintype.sum_prod_type] at he
 simpa [block,Digits.wordSum,f,Fintype.sum_bool,smul_add,add_comm] using he
set_option maxHeartbeats 1600000 in
lemma Directions.increments (h:Directions d e E)
  (ht:T.Nonempty) (hl:Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
  (hm:1≤ m) (hj:2*J.card≤ m) (hp:d.moduli J≤2^m):
  Nonempty (Increments d T e J):=by
 choose u hu v hv he using h.both
 let w:=fun i=> u i+v i
 have h₀ (i):d.parent e J (w i)=0:=by
  ext j
  dsimp [w,Digits.parent,Digits.cut]
  split
  ·rw [map_add,h.killed _ (hu _),h.killed _ (hv _),zero_add]
  ·rfl
 let b:=fun (i:J) (t:Bool)=> d.digit i (d.child e J (w i) (i,t))
 refine ⟨⟨d.wordSum w,word_in_block hu hv ht hl hm hj hp,d.sum_parent h₀,b,?_,?_⟩⟩
 ·intro i t hz
  have hh:=d.faithful i _ (bottom.of_parent (h₀ i) (i,t)) hz
  have hx:=he i t
  apply hx
  simpa [Digits.child,Digits.cut,i.property,w] using hh
 ·intro c i t
  rw [d.read_sum h₀]
  exact d.read_mul _ (bottom.of_parent (h₀ i) (i,t)) _
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U:Finset ℂ} {K R M:ℝ} {α:Type*} [DecidableEq α] {F:α→ Finset Seg} {z:Cmp} {J:Finset β} {T:Finset d.Space} {φ:d.Space ≃+d.Space} {v w:d.Scalars} {e:β × Bool→ℕ} {a b x y:d.Space}
variable {χ:ℂ→d.Space}
lemma Increments.one (u:Increments d T e J)
  (c:Cloud P U χ T K M):Burst T M (d.parent e J) (d.child e J) (d.moduli J):=by
 have he:Function.Injective (d.child e J ∘ u.seq):=by
  intro x y h
  change d.child e J (u.seq x)=d.child e J (u.seq y) at h
  funext i
  have hh:=u.read x i false
  rw [h,u.read] at hh
  exact d.coef_here (qZ59 (u.nonzero i false) hh.symm)
 refine ⟨d.child_refines e J,AddEquiv.refl _,c.mixed_one,univ.image u.seq,?_,?_,?_,?_⟩
 ·exact qZ54.mpr fun x _=> block.subset c.nonempty _ (u.into x)
 ·rw [qZ13 _ (Function.Injective.of_comp he),qZ67,d.word_count]
 ·intro x hx
  obtain ⟨y,hy,rfl⟩:=qZ7.mp hx
  exact u.zero y
 ·intro x hx y hy h
  obtain ⟨a,ha,rfl⟩:=qZ7.mp hx
  obtain ⟨b,hb,rfl⟩:=qZ7.mp hy
  rw [he h]
lemma two_by_two {F:Type*} [Field F] {v w a b c f:F}
  (hne:v≠w) (h₁:a+v*b=c+v*f) (h₂:a+w*b=c+w*f):
  a=c∧b=f:=by
 have he:(v-w)*(b-f)=0:=by linear_combination h₁-h₂
 have h:=qZ51.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
 exact ⟨add_right_cancel (h ▸ h₁:a+v*f=c+v*f),h⟩
def Increments.combo (u:Increments d T e J) (φ:d.Space ≃+d.Space)
  (z:d.Word J × d.Word J):=u.seq z.1+φ (u.seq z.2)
lemma Increments.read_combo (u:Increments d T e J)
  (h:Diagonal d φ v) (z:d.Word J × d.Word J) (i:J) (t:Bool):
  d.digit i (d.child e J (u.combo φ z) (i,t))=
  ((d.coef z.1 i:d.R i)+v (i,t)*(d.coef z.2 i:d.R i))*u.base i t:=by
 have h₀:=bottom.of_parent (u.zero z.1)
 have h₁:=bottom.of_parent (u.zero z.2)
 have h₂:d.child e J (φ (u.seq z.2))=φ (d.child e J (u.seq z.2)):=h.all _ _ _
 rw [combo,map_add,h₂,Pi.add_apply,d.add i _ _ (h₀ (i,t)) (h.bottom_iff.mpr h₁ (i,t)),
  h.digit _ h₁ (i,t),u.read,u.read,add_mul,qZ23]
set_option maxHeartbeats 1600000 in
lemma Increments.two (u:Increments d T e J) (h:Diagonal d φ v)
  (h₀:Mixed T M φ) (h₁:∀ i∈J,v (i,false)≠v (i,true)):
  Burst T M (d.parent e J) (d.child e J) ((d.moduli J:ℝ)^2):=by
 have he:Function.Injective (d.child e J ∘ u.combo φ):=by
  intro x y he
  change d.child e J (u.combo φ x)=d.child e J (u.combo φ y) at he
  have hh (i:J) (t:Bool):
    (d.coef x.1 i:d.R i)+v (i,t)*d.coef x.2 i=(d.coef y.1 i:d.R i)+v (i,t)*d.coef y.2 i:=by
   have hx:=u.read_combo h x i t
   rw [he,u.read_combo h] at hx
   exact qZ59 (u.nonzero i t) hx.symm
  have h₃ (i:J):=two_by_two (h₁ i i.property) (hh i false) (hh i true)
  exact Prod.ext (funext fun i=> d.coef_here (h₃ i).1) (funext fun i=> d.coef_here (h₃ i).2)
 refine ⟨d.child_refines e J,φ,h₀,univ.image (u.combo φ),?_,?_,?_,?_⟩
 ·exact qZ54.mpr fun z _=> qZ47 (u.into z.1)
   (qZ5 _ (u.into z.2))
 ·rw [qZ13 _ (Function.Injective.of_comp he),qZ67,
   Fintype.card_prod,d.word_count,Nat.cast_mul,sq]
 ·intro x hx
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hx
  rw [combo,map_add,u.zero,(h.permit e J).1 _ |>.mpr (u.zero z.2),add_zero]
 ·intro x hx y hy h
  obtain ⟨a,ha,rfl⟩:=qZ7.mp hx
  obtain ⟨b,hb,rfl⟩:=qZ7.mp hy
  rw [he h]
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M N:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A S:Finset Cmp} {z:Cmp} {J:Finset β} {X Y:ℂ→d.Space} {T E:Finset d.Space} {w:d.Scalars} {e:β × Bool→ℕ} {a b x:d.Space}
open E89.Local.Digits
structure Reading (d:Digits β) (P U:Finset ℂ) (X:ℂ→d.Space)
  (e:β × Bool→ℕ) (A:Finset Cmp) where
 Y:ℂ→d.Space
 act:Affine A X Y
 coeff:Motion→d.Scalars
 diag:∀ g∈A.image ofPair,Diagonal d (act.linear g) (coeff g)
 pair:∀ z∈A,∀ w∈A,∀ i,
  coeff (ofPair z) (i,false)*coeff (ofPair z) (i,true)=
  coeff (ofPair w) (i,false)*coeff (ofPair w) (i,true)
 travel:transports (A.image ofPair) U P X Y act.linear
 under:∀ z∈A,ground d e (X z.1.1)∧ground d e (X z.1.2)
 apart:∀ z∈A,∀ i,baseDigit d e (X z.1.1) i≠baseDigit d e (X z.1.2) i
namespace Reading
variable (a:Reading d P U X e A) {z₀:Cmp}
def turn (z₀ z:Cmp):=
 relative (a.act.linear (ofPair z₀)) (a.act.linear (ofPair z))
def angles (z₀ z:Cmp):=a.coeff (ofPair z)/a.coeff (ofPair z₀)
lemma unit (hz:z∈A):
  Diagonal d (a.act.linear (ofPair z)) (a.coeff (ofPair z)):=
 a.diag _ (qZ5 _ hz)
lemma rel (h:z₀∈A) (hz:z∈A):
  Diagonal d (a.turn z₀ z) (a.angles z₀ z):=(a.unit h).relative (a.unit hz)
lemma opp (h:z₀∈A) (hz:z∈A):reciprocal d (a.angles z₀ z):=
 reciprocal_of_pair (a.unit h) (a.unit hz) (a.pair _ h _ hz)
lemma agree {w} (h:z₀∈A) (hz:z∈A) (hw:w∈A)
  (he:sameOn d (a.angles z₀) J z w):
  ∀ i∈J,∀ t,a.coeff (ofPair z) (i,t)=a.coeff (ofPair w) (i,t):=by
 intro i hi t
 have he':=reciprocal.both (a.opp h hz) (a.opp h hw) he i hi t
 exact (div_left_inj' ((a.unit h).unit (i,t))).mp he'
def tag (J:Finset β) (g:Motion):(i:J)→d.R i:=
 fun i=> a.coeff g (i,false)
lemma agree_tag {w} (h:z₀∈A) (hz:z∈A) (hw:w∈A)
  (he:a.tag J (ofPair z)=a.tag J (ofPair w)):
  ∀ i∈J,∀ t,a.coeff (ofPair z) (i,t)=a.coeff (ofPair w) (i,t):=by
 apply a.agree h hz hw
 intro i hi
 simp only [angles,Pi.div_apply]
 rw [show a.coeff (ofPair z) (i,false)=a.coeff (ofPair w) (i,false) from
  congrFun he ⟨i,hi⟩]
set_option maxHeartbeats 1600000 in
def project (J:Finset β):
  Affine A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) where
 linear:=a.act.linear
 shift:=(d.atFirst e J) ∘ a.act.shift
 first:=by
  intro z hz
  have h:commutes (d.atFirst e J) (a.act.linear (ofPair z)):=(a.unit hz).all _ _
  simp only [Function.comp_apply,a.act.first _ hz,map_add,h _]
 last:=by
  intro z hz
  have h:commutes (d.atFirst e J) (a.act.linear (ofPair z)):=(a.unit hz).all _ _
  simp only [Function.comp_apply,a.act.last _ hz,map_add,h _]
 across:=by
  intro z hz
  have h:commutes (d.atFirst e J) (a.act.linear (ofPair z)):=(a.unit hz).all _ _
  simp only [Function.comp_apply,a.act.across _ hz,map_add,map_neg,h _]
 cross:=by
  intro z hz
  have h:commutes (d.atFirst e J) (a.act.linear (ofPair z)):=(a.unit hz).all _ _
  simp only [Function.comp_apply,a.act.cross _ hz,map_add,map_neg,h _]
 same:=a.act.same
end Reading
namespace Reading
variable (a:Reading d P U X e A)
set_option maxHeartbeats 1600000 in
lemma determined (J:Finset β):
  Local.determined A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) (a.tag J):=by
 intro z hz w hw h₁ h₂ h₃ h₄
 let p:=d.atFirst e J
 let l:=p (X z.1.1) - p (X z.1.2)
 have eq:a.act.linear (ofPair z) l=a.act.linear (ofPair w) l:=by
  let f:=a.project J
  change f.linear (ofPair z) (((d.atFirst e J) ∘ X) z.1.1 -
   ((d.atFirst e J) ∘ X) z.1.2)=
   f.linear (ofPair w) (((d.atFirst e J) ∘ X) z.1.1 - ((d.atFirst e J) ∘ X) z.1.2)
  have h:=congrArg₂ (· - ·) h₃ h₄
  rw [f.first _ hz,f.last _ hz,f.first _ hw,f.last _ hw,h₁,h₂,
   qZ27,qZ27] at h
  rw [map_sub,map_sub,h₁,h₂]
  exact h
 obtain ⟨hu,hv⟩:=a.under _ hz
 have hl:bottom d l:=by
  intro j
  change d.step j.1 (p (X z.1.1) j - p (X z.1.2) j)=0
  rw [map_sub,hu.bottom J j,hv.bottom J j,sub_self]
 funext i
 have hn:d.digit i (l (i,false))≠0:=by
  change d.digit i (p (X z.1.1) (i,false) - p (X z.1.2) (i,false))≠0
  dsimp only [p]
  rw [d.read_sub i (hu.bottom J (i,false)) (hv.bottom J (i,false)),base_eq i.property,base_eq i.property]
  exact sub_ne_zero.mpr (a.apart _ hz i)
 apply qZ59 hn
 exact ((a.unit hz).digit l hl (i,false)).symm.trans
  ((congrArg (fun x:d.Space=> d.digit i (x (i,false))) eq).trans
   ((a.unit hw).digit l hl (i,false)))
variable {a:Reading d P (U ∪ V) X e A} {j:β × Bool→ℕ}
set_option maxHeartbeats 1600000 in
lemma cost (a:Reading d P (U ∪ V) X e A) (r:Bed P U V I F C H K Q Z)
  (c:Chosen P U V U' V' K Z M B H k m X T E R) (g:Good P H A)
  (hf:∀ z∈A,z.1∈U' ×ˢ V') (hs:S⊆A)
  (b:Burst T M (d.parent j J) (d.child j J) (N^2)) (hn:0 < N) (hn':N≤B)
  (he:∀ z∈S,∀ w∈S,∀ i∈J,∀ t,
   a.coeff (ofPair z) (i,t)=a.coeff (ofPair w) (i,t)):
  (S.card:ℝ)*N≤256*M^21*scale P C:=by
 have hsub:=qZ33 (f:=ofPair) hs
 refine b.cost r.toRegular (g.mono hs) c.cloud ?_ (a.travel.mono hsub
  (union_subset_union c.sub₁ c.sub₂) (Subset.refl _)) ?_ hn (c.scale.cutoff r hn') ?_
 ·intro z hz
  obtain ⟨hz₁,hz₂⟩:=qZ3.mp (hf _ (hs hz))
  exact qZ3.mpr ⟨qZ48 _ hz₁,qZ55 _ hz₂⟩
 ·exact ⟨fun g hg=> ((a.diag _ (hsub hg)).permit _ _).1,
       fun g hg=> ((a.diag _ (hsub hg)).permit _ _).2⟩
 ·intro z hz w hw
  exact (a.unit (hs hz)).agree (a.unit (hs hw)) (he z hz w hw) _
end Reading
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M N:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A S:Finset Cmp} {z:Cmp} {J L:Finset β} {X:ℂ→d.Space} {T E:Finset d.Space} {w:d.Scalars} {e:β × Bool→ℕ} {a b x:d.Space}
variable {j:β × Bool→ℕ}
structure Trial (d:Digits β) (P U V U' V':Finset ℂ) (I:Finset α)
  (F:α→ Finset Seg) (C H K Q Z B M:ℝ) (k m:ℕ)
  (X:ℂ→d.Space) (e j:β × Bool→ℕ) (T E:Finset d.Space) (R:ℝ):Prop where
 bed:Bed P U V I F C H K Q Z
 chosen:Chosen P U V U' V' K Z M B H k m X T E R
 size:2*Fintype.card β≤ m
 signs:(4:ℝ)^Fintype.card β≤M
 primes:d.moduli univ≤2^m
 dirs:Directions d j E
 under:∀ x∈T,ground d e x
 read:∀ i∈I,∀ A,Both P H A→(∀ z∈A,z.1∈U' ×ˢ V')→
  (∀ z∈A,z.2∈F i)→Nonempty (Reading d P (U ∪ V) X e A)
namespace Digits
def value (d:Digits β) (J:Finset β):=(d.moduli J:ℝ)
lemma val_pos (d:Digits β) (J:Finset β):0 < d.value J:=
 Nat.cast_pos.mpr (d.moduli_pos _)
lemma val_mono (d:Digits β) (hj:J⊆L):d.value J≤ d.value L:=
 Nat.cast_le.mpr (d.moduli_le hj)
lemma val_mul (d:Digits β) (hj:J⊆L):
  d.value (L \ J)*d.value J=d.value L:=by
 unfold value moduli
 rw [← Nat.cast_mul,prod_sdiff hj]
end Digits
namespace Trial
variable (t:Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t
lemma inc (J:Finset β):Nonempty (Increments d T j J):=
 t.dirs.increments t.chosen.cloud.nonempty t.chosen.long t.chosen.scale.pos
  ((Nat.mul_le_mul_left _ (card_le_univ J)).trans t.size)
  ((d.moduli_le (subset_univ _)).trans t.primes)
lemma top (J:Finset β):d.value J≤B:=by
 apply (d.val_mono (subset_univ J)).trans
 apply le_trans _ t.chosen.scale.spanSmall
 unfold Digits.value
 exact_mod_cast t.primes
lemma single (a:Reading d P (U ∪ V) X e A) (g:Good P H A)
  (hf:∀ z∈A,z.1∈U' ×ˢ V') (hs:S⊆A)
  (he:∀ z∈S,∀ w∈S,∀ i∈J,∀ b,
   a.coeff (ofPair z) (i,b)=a.coeff (ofPair w) (i,b))
  (hn:0 < N) (hn':N^2≤ d.value J):
  (S.card:ℝ)≤256*M^21*scale P C/N:=by
 have h:=d.val_pos J
 have h':1≤ d.value J:=by
  unfold Digits.value
  have hc:1≤ d.moduli J:=d.moduli_pos J
  exact_mod_cast hc
 have hl:N≤√(d.value J):=(Real.le_sqrt hn.le h.le).mpr hn'
 apply (qZ25 hn).mpr
 apply le_trans (qZ1 hl (Nat.cast_nonneg _))
 obtain ⟨u⟩:=t.inc J
 refine a.cost t.bed t.chosen g hf hs (j:=j) (J:=J) ?_ (by positivity) ?_ he
 ·rw [sq_sqrt h.le]
  exact u.one t.chosen.cloud
 ·exact (sqrt_le_iff.mpr ⟨h.le,qZ30 h' (by decide)⟩).trans (t.top J)
lemma tags (a:Reading d P (U ∪ V) X e A) (g:Good P H A)
  (hf:∀ z∈A,z.1∈U' ×ˢ V') (hs:S⊆A)
  (he:∀ z∈S,∀ w∈S,a.tag J (ofPair z)=a.tag J (ofPair w))
  (hn:0 < N) (hn':N^2≤ d.value J):
  (S.card:ℝ)≤256*M^21*scale P C/N:=
 t.single a g hf hs (fun _ hz _ hw=> a.agree_tag (hs hz) (hs hz) (hs hw) (he _ hz _ hw))
  hn hn'
end Trial
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A S:Finset Cmp} {z:Cmp} {J:Finset β} {X:ℂ→d.Space} {T E:Finset d.Space} {v w:d.Scalars} {e:β × Bool→ℕ} {a x y:d.Space}
variable {j:β × Bool→ℕ} {z₀:Cmp} {D:Finset Cmp}
def defects (d:Digits β) (v:d.Scalars):Finset β:=
 univ.filter fun i=> v (i,false)=v (i,true)
def signsAt (d:Digits β) (v:d.Scalars):β→Bool:=
 fun i=> decide (v (i,false)=1)
lemma def_sq (hr:reciprocal d v) {i} (hi:i∈defects d v):
  v (i,false)=1 ∨ v (i,false)= -1:=by
 apply sq_eq_one_iff.mp
 rw [sq]
 exact ((congrArg (v (i,false)*·) (qZ2.mp hi).2)).trans (hr i)
lemma def_sign (hv:reciprocal d v) (hw:reciprocal d w) (h:defects d v=defects d w)
  (he:signsAt d v=signsAt d w) {i} (hi:i∈defects d v):
  v (i,false)=w (i,false):=by
 have hh:v (i,false)=1 ↔ w (i,false)=1:=by
  simpa [signsAt] using congrFun he i
 by_cases h₁:v (i,false)=1
 ·exact h₁.trans (hh.mp h₁).symm
 exact ((def_sq hv hi).resolve_left h₁).trans
  ((def_sq hw (h ▸ hi)).resolve_left (mt hh.mpr h₁)).symm
lemma defect_arith {s r:ℝ} (hm:1024≤M) (hs:0≤ s)
  (h:s < M*r):M*(256*M^21*s/M^30) < r:=by
 have hp:0 < M:=by linarith
 apply lt_of_mul_lt_mul_left _ hp.le
 apply lt_of_le_of_lt _ h
 rw [← qZ11,← qZ11,qZ21 (by positivity)]
 have hh:256*M^23≤M^30:=calc
  _≤M*M^23:=qZ0 (by linarith) (by positivity)
  _=M^24:=by ring
  _≤_:=qZ8 (by linarith) (by decide)
 linarith only [qZ0 hh hs]
namespace Trial
variable (t:Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t
set_option maxHeartbeats 1600000 in
lemma split (a:Reading d P (U ∪ V) X e A) (g:Good P H A)
  (hf:∀ z∈A,z.1∈U' ×ˢ V') (h₀:z₀∈A) (hs:S⊆A)
  (ha:scale P C < M*S.card):
  ∃ z∈S,d.value (defects d (a.angles z₀ z))≤M^60:=by
 by_contra! hh
 let B₀:=(univ:Finset β).powerset ×ˢ (univ:Finset (β→Bool))
 let key (z:Cmp):=(defects d (a.angles z₀ z),signsAt d (a.angles z₀ z))
 have hc:(B₀.card:ℝ)≤M:=by
  unfold B₀
  rw [qZ15,card_powerset,qZ67,qZ67,Fintype.card_fun,Fintype.card_bool,
   ← mul_pow]
  norm_num
  exact t.signs
 have hp:=t.chosen.scale.mpos
 have hn:=scale_nn P t.bed.pos
 apply (defect_arith t.chosen.scale.huge hn ha).not_ge
 refine le_trans (cover_cost (I:=B₀) (fun i z=> key z=i)
  (fun z _=> ⟨key z,qZ3.mpr ⟨qZ41.mpr (subset_univ _),mem_univ _⟩,rfl⟩) ?_)
  (qZ0 hc (by positivity))
 intro i hi D hd he
 rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
 ·simp only [qZ49,Nat.cast_zero]; positivity
 have hs₁:=hd.trans hs
 apply t.single a g hf hs₁ (J:=defects d (a.angles z₀ z)) _ (by positivity)
 ·rw [← pow_mul]
  exact (hh z (hd hz)).le
 intro x hx y hy
 have hk:=(he x hx).trans (he y hy).symm
 apply a.agree h₀ (hs₁ hx) (hs₁ hy)
 intro j' hj'
 apply def_sign (a.opp h₀ (hs₁ hx)) (a.opp h₀ (hs₁ hy)) (congrArg Prod.fst hk)
  (congrArg Prod.snd hk)
 exact (show defects d (a.angles z₀ z)=defects d (a.angles z₀ x)
  from congrArg Prod.fst ((he z hz).trans (he x hx).symm)) ▸ hj'
end Trial
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A S:Finset Cmp} {z:Cmp} {J L:Finset β} {X:ℂ→d.Space} {T E:Finset d.Space} {w:d.Scalars} {e:β × Bool→ℕ} {a b:d.Space}
variable {j:β × Bool→ℕ} {z₀:Cmp} {D:Finset Cmp}
lemma val_sdiff (d:Digits β) (J L:Finset β):d.value J≤ d.value (J \ L)*d.value L:=by
 calc
  _=d.value (J \ (J ∩ L))*d.value (J ∩ L):=(d.val_mul qZ50).symm
  _≤_:=by
   rw [show J \ (J ∩ L)=J \ L by ext; simp]
   exact qZ1 (d.val_mono qZ52) (d.val_pos _).le
lemma atom_arith {s r:ℝ} (hm:1024≤M) (hs:0≤r) (h:s < M*r):
  256*M^21*s*M^60≤M^200*r:=by
 have hp:0 < M:=by linarith
 calc
  _≤M*M^21*(M*r)*M^60:=by
   apply qZ0 _ (by positivity)
   exact (qZ1 h.le (by positivity)).trans
    (qZ0 (qZ0 (by linarith)
      (by positivity)) (by positivity))
  _=M^83*r:=by ring
  _≤_:=qZ0 (qZ8 (by linarith) (by decide)) hs
namespace Trial
variable (t:Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t
set_option maxHeartbeats 1600000 in
lemma law (a:Reading d P (U ∪ V) X e A) (g:Good P H A)
  (hf:∀ z∈A,z.1∈U' ×ˢ V') (h₀:z₀∈A) (hs:S⊆A)
  (ha:scale P C < M*S.card) (hm:∀ z∈S,Mixed T M (a.turn z₀ z)):
  CollisionLaw S T (M^200) univ (a.turn z₀) (d.atFirst e)
   (sameOn d (a.angles z₀)) d.value:=by
 obtain ⟨z,hz,hsmall⟩:=t.split a g hf h₀ hs ha
 let L:=defects d (a.angles z₀ z)
 have hbig:=t.chosen.scale.huge
 have hp:=t.chosen.scale.mpos
 have h₁:1≤M:=by linarith
 have h₂:M≤M^200:=qZ30 h₁ (by decide)
 refine ⟨h₁.trans h₂,?_,⟨z,hz⟩,t.chosen.cloud.nonempty,fun _ _=> d.val_pos _,
  fun _ _ _ hj=> d.val_mul hj,?_,?_,?_,?_⟩
 ·rw [qZ67]
  exact (qZ10 (by norm_num) (by norm_num:(2:ℝ)≤4) _).trans
   (t.signs.trans h₂)
 ·intro J _
  exact (t.chosen.cloud.ties _).trans (qZ0 h₂ (qZ32 _))
 ·intro J _ w hw
  exact (t.chosen.cloud.project (hm _ hw) _).trans (qZ0
   (qZ8 h₁ (by decide)) (Nat.cast_nonneg _))
 ·intro J _ D hd he
  obtain ⟨u⟩:=t.inc (J \ L)
  have hn:∀ i∈J \ L,a.angles z₀ z (i,false)≠a.angles z₀ z (i,true):=by
   intro i hi hh
   exact (qZ24.mp hi).2 (qZ2.mpr ⟨mem_univ _,hh⟩)
  have b:=u.two (a.rel h₀ (hs hz)) (hm z hz) hn
  have h':=hd.trans hs
  have he':=a.cost t.bed t.chosen g hf h' b (d.val_pos _) (t.top (J \ L))
   (fun _ hx _ hy=> a.agree h₀ (h' hx) (h' hy)
    (fun i hi=> he _ hx _ hy i (qZ24.mp hi).1))
  calc
   _≤D.card*(d.value (J \ L)*M^60):=qZ1
    ((val_sdiff d J L).trans (qZ1 hsmall (d.val_pos _).le))
    (Nat.cast_nonneg _)
   _=D.card*d.value (J \ L)*M^60:=by ring
   _≤_:=(qZ0 he' (by positivity)).trans
    (atom_arith hbig (Nat.cast_nonneg _) ha)
 ·intro J _
  exact split_proj (fun _ hw=> a.rel h₀ (hs hw)) t.under J
end Trial
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U':Finset ℂ} {Z C H K Q B M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {Y:ℂ→d.Space} {a x:d.Space}
variable {D:Finset Cmp}
variable {s r:ℝ}
lemma Reserves.bigger_room (a:Bed P U V I F C H K Q Z)
  (h:Reserves K Z B M k m) (hr:r≤K):
  2*(Z^2*r)*Z^6≤ H:=by
 have hp:=h.zpos
 have ht:2*Z^8≤K:=by
  apply le_trans _ ((h.pow (show (9:ℕ)≤1000 by decide)).trans h.top)
  rw [pow_succ' Z 8]
  exact qZ0 (by linarith [h.base]) (by positivity)
 calc
  _=r*(2*Z^8):=by ring
  _≤K*K:=qZ28 hr ht (by positivity) h.kpos.le
  _≤_:=by rw [← sq]; exact a.room
lemma Reserves.first_cost (h:Reserves K Z B M k m) (hs:0≤ s) (hr:0 < r):
  (Z^2*r*Z^8)^4*(256*M^21*s/(M^25*r^4))+192*Z⁻¹*s≤1024*Z⁻¹*s:=by
 have hp:=h.mpos
 have hz:=h.zpos
 have hm:1≤M:=by linarith [h.huge]
 have ht:Z^40*M^21*Z≤M^25:=
  (qZ28 (qZ0 (h.zle (by decide)) (by positivity))
   h.medium hz.le (by positivity)).trans ((by ring:M*M^21*M=M^23).le.trans
    (qZ8 hm (by decide)))
 have he:(Z^2*r*Z^8)^4*(256*M^21*s/(M^25*r^4))≤256*Z⁻¹*s:=by
  rw [← qZ11,← qZ61,qZ35,
   qZ66 (by positivity) hz]
  linarith only [qZ0 ht (qZ42 hs (pow_nonneg hr.le 4))]
 linarith only [he,qZ42 (inv_nonneg.mpr hz.le) hs]
set_option maxHeartbeats 1600000 in
lemma Bed.weighted {ι:Type*} [DecidableEq ι] {Y:ℂ→ι}
  (a:Bed P U V I F C H K Q Z) (h:U'⊆U) (hl:U.card≤4*U'.card)
  (hr:0 < r) (he:((U'.image Y).card:ℝ)≤r):
  ∃ W⊆U',U.card≤256*W.card∧∀ x∈W,weighty P Y (Z^2*r) x:=by
 let p:=weighty P Y (Z^2*r)
 let W:=U'.filter p
 let D:=U' \ W
 have hz:=a.base
 have hp:0 < Z:=by linarith
 have hd:D⊆U':=qZ26
 have ht:(D.card:ℝ)*(Z^2*r)≤r*P.card:=by
  refine le_trans (sum_loads ((hd.trans h).trans a.side₁) (by positivity) ?_)
   (qZ0
    ((Nat.cast_le.mpr (qZ6 (qZ33 Y hd))).trans he) (by positivity))
  intro x hx
  have hh:=qZ24.mp hx
  exact qZ34 (fun hh'=> hh.2 (qZ2.mpr ⟨hh.1,hh'⟩))
 have h₁:(D.card:ℝ)*Z^2≤P.card:=
  qZ9 (by nlinarith only [ht]) hr
 have h₂:(D.card:ℝ)*Z*2≤U.card:=by
  apply qZ9 _ hp
  linarith only [a.big₁,h₁]
 have h₃:8*D.card≤U.card:=by
  have:(8:ℝ)*D.card≤U.card:=by
   linarith only [h₂,qZ0 (by linarith:4≤Z) (Nat.cast_nonneg D.card)]
  exact_mod_cast this
 have h₄:D.card+W.card=U'.card:=qZ18 (qZ4 _ _)
 exact ⟨W,qZ4 _ _,by omega,fun _ hx=> (qZ2.mp hx).2⟩
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A:Finset Cmp} {z:Cmp} {J:Finset β} {X:ℂ→d.Space} {T E:Finset d.Space} {e:β × Bool→ℕ} {a b:d.Space}
variable {j:β × Bool→ℕ} {z₀:Cmp} {D:Finset Cmp}
namespace Trial
variable (t:Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t
set_option maxHeartbeats 1600000 in
lemma support (J:Finset β):
  d.value J≤M^200*((T.image (d.atFirst e J)).card:ℝ)^8:=by
 let p:=d.atFirst e J
 let r:ℝ:=(T.image p).card
 have hr:0 < r:=Nat.cast_pos.mpr (card_pos.mpr (t.chosen.cloud.nonempty.image p))
 have he:((U'.image (p ∘ X)).card:ℝ)≤r:=by
  rw [← image_image]
  exact Nat.cast_le.mpr (qZ6 (qZ33 p
   ((qZ33 X qZ39).trans t.chosen.cloud.cover)))
 have a:=t.bed
 have c:=t.chosen
 have h:=c.scale
 have hm:=h.mpos
 have hz:=h.zpos
 have hp:=scale_nn P a.pos
 have hK:r≤K:=(Nat.cast_le.mpr card_image_le).trans c.cloud.size
 obtain ⟨W,hw,hl,hh⟩:=a.weighted c.sub₁ c.large₁ hr he
 obtain ⟨i,hi,A,ha,hs,ht,hA⟩:=a.fire h.toRoom (hw.trans c.sub₁) c.sub₂ hl
  (by have:=c.large₂; omega)
 have hu:=fun z hz'=> product_subset_product hw (Subset.refl V') (hs z hz')
 obtain ⟨b⟩:=t.read _ hi _ ha hu ht
 by_contra! hg
 apply hA.not_ge
 apply le_trans _ (h.first_cost hp hr)
 apply tag_cost a.toRegular ha ((b.project J).link ha.direct.all) (b.determined J)
  (by linarith [a.base]) (by positivity) (h.bigger_room a hK)
  (fun _ hx=> hh _ (qZ3.mp (hs _ hx)).1) (by positivity)
 intro D hd he'
 refine t.tags b ha.direct hu hd he' (by positivity) (le_trans ?_ hg.le)
 rw [mul_pow,← pow_mul,← pow_mul]
 exact qZ0 (qZ8 (by linarith [h.huge]) (by decide))
  (by positivity)
lemma projected:
  d.value univ≤M^9200*(T.image (d.atFirst e univ)).card:=by
 have c:=t.chosen
 obtain ⟨i,hi,A,ha,hs,ht,hA⟩:=t.bed.fire c.scale.toRoom c.sub₁ c.sub₂
  (by have:=c.large₁; omega) (by have:=c.large₂; omega)
 obtain ⟨b⟩:=t.read _ hi _ ha hs ht
 obtain ⟨z₀,h₀,D,hd,he,hm⟩:=c.mixing t.bed.toRegular ha.direct hA
  (fun _ hx=> qZ48 _ (qZ3.mp (hs _ hx)).1)
  (b.travel.mono Subset.rfl (union_subset_union c.sub₁ c.sub₂) Subset.rfl)
 have h:=(t.law b ha.direct hs h₀ hd he hm).bound (fun J _=> t.support J)
 rw [← pow_mul] at h
 exact h
end Trial
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {X:ℂ→d.Space} {T E:Finset d.Space} {e:β × Bool→ℕ} {a b x y:d.Space}
variable {j:β × Bool→ℕ} {D:Finset Cmp}
set_option maxHeartbeats 1600000 in
lemma Cloud.on_projection {W:Finset ℂ} (c:Cloud P U X T K M) (p:d.Space→+d.Space)
  (hw:W⊆U) (h:W.Nonempty):
  (W.card:ℝ)*(T.image p).card≤M^2*P.card*(W.image (p ∘ X)).card:=by
 have hm:0 < M:=by linarith [c.large]
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
 obtain ⟨D,hd,hb,he⟩:=Additive.pool (p ∘ X) (h.image (p ∘ X))
  (D:=W) (fun _ hx=> qZ5 _ hx)
 have h₀:D.image X⊆T:=(qZ33 X (hd.trans hw)).trans c.cover
 have h₁:∀ x∈D.image X,∀ y∈D.image X,p x=p y:=by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩:=qZ7.mp hx
  obtain ⟨b,hb',rfl⟩:=qZ7.mp hy
  exact he a ha b hb'
 have h₂:((T.image p).card:ℝ)*(D.image X).card≤M*T.card:=by
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr ((Additive.diff_fiber p h₁).trans
   (qZ6 (sub_subset_sub Subset.rfl h₀)))).trans c.diff
 have h₃:(D.card:ℝ)*(T.image p).card≤M^2*P.card:=by
  apply qZ9 _ ht
  linarith only [qZ0 h₂ (qZ42 hm.le (Nat.cast_nonneg P.card)),
   qZ0 (c.condense (hd.trans hw) Subset.rfl)
    (Nat.cast_nonneg (T.image p).card)]
 have h₄:=Nat.cast_le (α:=ℝ) |>.mpr hb
 rw [Nat.cast_mul] at h₄
 linarith only [qZ0 h₃ (Nat.cast_nonneg (W.image (p ∘ X)).card),
  qZ0 h₄ (Nat.cast_nonneg (T.image p).card)]
namespace Trial
variable (t:Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t
set_option maxHeartbeats 1600000 in
lemma on_left (p:d.Space→+d.Space):
  ((T.image p).card:ℝ)≤M^4*(U.image (p ∘ X)).card:=by
 have hn:=t.bed.npos
 have hz:=t.chosen.scale.zpos
 have hm:=t.chosen.scale.mpos
 have hu:(P.card:ℝ)≤2*Z*U'.card:=by
  have hl:(U.card:ℝ)≤4*U'.card:=by exact_mod_cast t.chosen.large₁
  linarith only [qZ1 hl hz.le,t.bed.big₁]
 have hp:0 < (U'.card:ℝ):=pos_of_mul_pos_right (hn.trans_le hu) (by positivity)
 have hr:2*Z*M^2≤M^4:=calc
  _≤M*M*M^2:=qZ0
   (qZ28 (by linarith [t.chosen.scale.huge]) t.chosen.scale.medium hz.le hm.le)
   (by positivity)
  _=M^4:=by ring
 have hh:=t.chosen.cloud.on_projection p qZ39
  (card_pos.mp (Nat.cast_pos.mp hp))
 apply qZ20 _ hp
 apply le_trans hh
 calc
  _≤M^2*(2*Z*U'.card)*(U.image (p ∘ X)).card:=by
   gcongr
   exact t.chosen.sub₁
  _=U'.card*(2*Z*M^2)*(U.image (p ∘ X)).card:=by ring
  _≤_:=by rw [qZ23 (U'.card:ℝ)]; gcongr
lemma value_left:
  d.value univ≤M^9204*(U.image ((d.atFirst e univ) ∘ X)).card:=by
 have hm:=t.chosen.scale.mpos
 exact t.projected.trans ((qZ1 (t.on_left _) (by positivity:
  0≤M^9200)).trans (by rw [← qZ23,← pow_add]))
end Trial
end E89.Local
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V:Finset ℂ} {Z H K Q B M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m n k:ℕ} {A:Finset Cmp} {z:Cmp} {X Y:ℂ→d.Space} {E:Finset d.Space} {e:β × Bool→ℕ} {a b x:d.Space}
abbrev Digits.Tower (d:Digits β):=(i:β × Bool)→ℕ→ℂ→d.G i.1
def jointDepth (d:Digits β) (X:d.Tower) (e:β × Bool→ℕ) (x:ℂ):d.Space:=
 fun i=> X i (e i) x
def initials (d:Digits β) (X:d.Tower) (x:ℂ):(i:β)→d.G i:=
 fun i=> X (i,false) 1 x
structure JointData (d:Digits β) (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset Seg)
  (H B:ℝ) (X:d.Tower):Prop where
 scalar:∀ i,ScalarData P U V I F H B (X i) (d.step i.1)
 read:∀ e,(∀ i,1≤e i)→∀ i∈I,∀ A,Both P H A→(∀ z∈A,z.1∈U ×ˢ V)→
  (∀ z∈A,z.2∈F i)→Nonempty (Reading d P (U ∪ V) (jointDepth d X e) e A)
structure JointRoom (d:Digits β) (K Q Z B M:ℝ) (k m:ℕ):Prop
  extends Reserves K Z B M k m where
 size:2*Fintype.card β≤ m
 signs:(4:ℝ)^Fintype.card β≤M
 primes:d.moduli univ≤2^m
 sample:8*(Fintype.card (β × Bool):ℝ)≤Q
 pack:B*(B^257)^Fintype.card (β × Bool)≤K
lemma choose_dirs (ht:∀ x∈E,∀ i,drop (d.step i.1) (e i) (x i)=0)
  (hv:∀ i,∃ x∈E-E,x i≠0):∃ j,Directions d j E:=by
 let Q (i:β × Bool) (r:ℕ):=∃ x∈E-E,drop (d.step i.1) r (x i)≠0
 let j (i):=Nat.findGreatest (Q i) (e i)
 refine ⟨j,?_,?_⟩
 ·intro x hx i
  by_cases h:j i+1≤e i
  ·exact of_not_not fun h'=> Nat.findGreatest_is_greatest (P:=Q i)
    (Nat.lt_succ_self (j i)) h ⟨x,hx,h'⟩
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hx
  refine drop_vanish (n:=e i) ?_ (by omega)
  change drop _ _ (a i - b i)=0
  rw [map_sub,ht a ha i,ht b hb i,sub_self]
 ·intro i
  have h:Q i 0:=hv i
  exact Nat.findGreatest_spec (Nat.zero_le (e i)) h
lemma depth_first {ι:Type*} [AddCommGroup ι] {Y:ℕ→ℂ→ι} {p:ι→+ι}
  (h:∀ i,p ∘ Y (i+1)=Y i) (x:ℂ) (he:1≤n):
  drop p (n-1) (Y n x)=Y 1 x:=by
 induction n,he using Nat.le_induction with
 | base=> rfl
 | succ n hn ih=>
  have hh:drop p 1 (Y (n+1) x)=Y n x:=congrFun (h n) x
  rw [show n+1-1=n-1+1 by omega,drop_add,hh,ih]
end E89.Local
end
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Local
open Motion
variable {β:Type} [DecidableEq β] [Fintype β]
variable {d:Digits β} {P U V U' V':Finset ℂ} {Z C H K Q B R M:ℝ} {α:Type*} [DecidableEq α] {I:Finset α} {F:α→ Finset Seg} {m k:ℕ} {A:Finset Cmp} {X Y:ℂ→d.Space} {T E:Finset d.Space} {e:β × Bool→ℕ} {a b x:d.Space}
namespace JointData
variable {X:d.Tower} (s:JointData d P U V I F H B X)
include s
lemma proj (he:∀ i,1≤e i):
  (U.image ((d.atFirst e univ) ∘ jointDepth d X e)).card≤(U.image (initials d X)).card:=by
 let f:((i:β)→d.G i)→d.Space:=fun x i=> if i.2 then 0 else x i.1
 have hh:(d.atFirst e univ) ∘ jointDepth d X e=f ∘ initials d X:=by
  funext x i
  rcases i with ⟨i,b⟩
  cases b
  ·simpa [Digits.atFirst,Digits.cut,jointDepth,initials,f] using
    depth_first (s.scalar (i,false)).step x (he (i,false))
  ·simp [Digits.atFirst,Digits.cut,f]
 rw [hh,← image_image]
 exact card_image_le
set_option maxHeartbeats 1600000 in
lemma trial (a:Bed P U V I F C H K Q Z) (h:JointRoom d K Q Z B M k m):
  ∃ e,(∀ i,1≤e i)∧∃ U' V' j T E R,
   Trial d P U V U' V' I F C H K Q Z B M k m (jointDepth d X e) e j T E R:=by
 obtain ⟨e,he,hd⟩:=simultaneous_depths (G:=fun i:β × Bool=> d.G i.1)
  a h.toRoom X (fun i=> d.step i.1) (fun i=> (s.scalar i).ladder)
 let Y:=jointDepth d X e
 have hb:compatible P H (U ×ˢ V) Y I F:=by
  intro i hi A ha hu hv
  obtain ⟨b⟩:=s.read e he _ hi _ ha hu hv
  exact ⟨_,⟨b.act⟩⟩
 have hp:=h.bpos
 have h₀:=joint_support (G:=fun i:β × Bool=> d.G i.1) (X:=Y)
  a h.toRoom h.sample hd
 obtain ⟨U',V',T,E,R,c⟩:=a.choose_labels h.toReserves hb h₀ (by positivity) h.pack
 have ht:∀ x∈T,∀ i,drop (d.step i.1) (e i) (x i)=0:=by
  intro x hx i
  rw [c.whole] at hx
  obtain ⟨u,hu,rfl⟩:=qZ7.mp hx
  exact depth_vanish (s.scalar i).step u
   ((s.scalar i).base _ (union_subset_union c.sub₁ c.sub₂ hu)) _
 have hv:∀ i,∃ x∈E-E,x i≠0:=fun i=>
  c.visible a (Pi.evalAddMonoidHom (fun i:β × Bool=> d.G i.1) i) (hd i)
 obtain ⟨j,hj⟩:=choose_dirs (fun _ hx=> ht _ (c.subset hx)) hv
 refine ⟨e,he,U',V',j,T,E,R,a,c,h.size,h.signs,h.primes,hj,?_,?_⟩
 ·intro x hx i
  rw [← drop_succ,Nat.sub_add_cancel (he (i,false))]
  exact ht _ hx (i,false)
 ·intro i hi A ha hu hw
  exact s.read e he _ hi _ ha (fun _ hx=> product_subset_product c.sub₁ c.sub₂
   (hu _ hx)) hw
lemma test (a:Bed P U V I F C H K Q Z) (h:JointRoom d K Q Z B M k m):
  (d.moduli univ:ℝ)≤M^9204*(U.image (initials d X)).card:=by
 obtain ⟨e,he,U',V',j,T,E,R,t⟩:=s.trial a h
 have hm:=h.mpos
 exact t.value_left.trans (qZ1 (Nat.cast_le.mpr (s.proj he))
  (by positivity))
end JointData
end E89.Local
end
end
section
section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace E89.Lattice
variable {K:Type} [Field K] [NumberField K]
abbrev Place (K:Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)
end E89.Lattice
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y:𝕜}
abbrev val (v:Place 𝕜):=v.valuation 𝕜
abbrev O (v:Place 𝕜):=(val v).valuationSubring
abbrev Res (v:Place 𝕜):=IsLocalRing.ResidueField (O v)
lemma integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x)≤1:=
 (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜→+*O v:=
 (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x=> integer v x)
lemma residue_eq {a b:O v}:
  IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1:=by
 rw [← qZ51,← map_sub,IsLocalRing.residue_eq_zero_iff,
  Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
 rfl
def reduce (v:Place 𝕜):(𝓞 𝕜 ⧸ v.asIdeal)→+*Res v:=
 Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
  intro a ha
  rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
   Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  exact (v.valuation_lt_one_iff_mem a).mpr ha)
lemma onto (v:Place 𝕜):Function.Surjective (reduce v):=by
 intro r
 obtain ⟨a,rfl⟩:=IsLocalRing.residue_surjective r
 have ha:val v a≤1:=a.property
 obtain ⟨x,hx⟩:=v.exists_valuation_sub_lt_of_integer ha 1
 refine ⟨Ideal.Quotient.mk _ x,?_⟩
 change IsLocalRing.residue _ (inc v x)=IsLocalRing.residue _ a
 rw [residue_eq]
 exact hx
lemma card_res (v:Place 𝕜):Nat.card (Res v)=Ideal.absNorm v.asIdeal:=by
 let _:v.asIdeal.IsMaximal:=v.isMaximal
 let _:=Ideal.Quotient.field v.asIdeal
 exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective,onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v):=
 Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):=ringChar (Res v)
lemma natPrime (v:Place 𝕜):Nat.Prime (prime v):=
 CharP.char_is_prime (Res v) _
def red (v:Place 𝕜) (x:𝕜):Res v:=
 if h:val v x≤1 then IsLocalRing.residue _ (⟨x,h⟩:O v) else 0
lemma red_eq (hx:val v x≤1):
  red v x=IsLocalRing.residue _ (⟨x,hx⟩:O v):=dif_pos hx
lemma red_zero_iff (hx:val v x≤1):red v x=0 ↔ val v x < 1:=by
 rw [red_eq hx,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
lemma red_ne (hx:val v x=1):red v x≠0:=
 mt (red_zero_iff hx.le).mp hx.not_lt
lemma red_iff (hx:val v x≤1) (hy:val v y≤1):
  red v x=red v y ↔ val v (x-y) < 1:=by
 rw [red_eq hx,red_eq hy,residue_eq]
lemma red_add (hx:val v x≤1) (hy:val v y≤1):
  red v (x+y)=red v x+red v y:=by
 rw [red_eq ((Valuation.map_add _ _ _).trans (max_le hx hy)),red_eq hx,red_eq hy,← map_add]
 rfl
lemma red_mul (hx:val v x≤1) (hy:val v y≤1):
  red v (x*y)=red v x*red v y:=by
 rw [red_eq (show val v (x*y)≤1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
   red_eq hx,red_eq hy]
 exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩:O v) (⟨y,hy⟩:O v)
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u:𝕜}
def uniform (v:Place 𝕜):𝕜:=algebraMap _ 𝕜 v.intValuation_exists_uniformizer.choose
lemma val_uniform (v:Place 𝕜):val v (uniform v)=WithZero.exp (-1:ℤ):=
 (v.valuation_of_algebraMap _).trans v.intValuation_exists_uniformizer.choose_spec
lemma upos (v:Place 𝕜):0 < val v (uniform v):=
 (val_uniform v).symm ▸ WithZero.exp_pos
lemma une (v:Place 𝕜):uniform v≠0:=(val v).ne_zero_iff.mp (upos v).ne'
lemma val_lt_one:val v x < 1 ↔ val v x≤val v (uniform v):=by
 by_cases h:val v x=0
 ·rw [h]; exact iff_of_true zero_lt_one (upos v).le
 rw [val_uniform,← WithZero.exp_log h,← WithZero.exp_zero (M:=ℤ),
  WithZero.exp_lt_exp,WithZero.exp_le_exp]
 omega
lemma val_uniform_mul:val v (uniform v*x) < 1 ↔ val v x≤1:=by
 rw [val_lt_one,map_mul,mul_le_iff_le_one_right (upos v)]
abbrev lattice (v:Place 𝕜):=(O v).toSubring.toAddSubgroup
abbrev Coset (v:Place 𝕜):=𝕜 ⧸ lattice v
def cls (v:Place 𝕜):𝕜→+Coset v:=QuotientAddGroup.mk' _
lemma reps (v:Place 𝕜):Function.Surjective (cls v):=
 QuotientAddGroup.mk'_surjective _
@[simp] lemma cls_zero:cls v x=0 ↔ val v x≤1:=
 QuotientAddGroup.eq_zero_iff _
lemma cls_eq:cls v x=cls v y ↔ val v (x-y)≤1:=by
 rw [← qZ51,← map_sub,cls_zero]
def times (h:val v u≤1):Coset v→+Coset v:=
 QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft u) (by
  intro x hx
  change val v (u*x)≤1
  rw [map_mul]
  exact mul_le_one₀ h zero_le hx)
@[simp] lemma times_cls (h:val v u≤1) (x:𝕜):
  times h (cls v x)=cls v (u*x):=rfl
lemma ult (v : Place 𝕜) : val v (uniform v) < 1 := by
 rw [val_uniform,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
 decide
def step (v:Place 𝕜):=times (ult v).le
@[simp] lemma step_cls (v:Place 𝕜) (x:𝕜):
  step v (cls v x)=cls v (uniform v*x):=rfl
lemma times_commute (h:val v u≤1) (x:Coset v):
  step v (times h x)=times h (step v x):=by
 obtain ⟨x,rfl⟩:=reps v x
 simp only [step_cls,times_cls,mul_left_comm (uniform v) u]
def repr (v:Place 𝕜) (x:Coset v):𝕜:=(reps v x).choose
@[simp] lemma cls_repr (v:Place 𝕜) (x:Coset v):cls v (repr v x)=x:=
 (reps v x).choose_spec
def digit (v:Place 𝕜) (x:Coset v):Res v:=red v (uniform v*repr v x)
lemma digit_cls (hx:val v (uniform v*x)≤1):
  digit v (cls v x)=red v (uniform v*x):=by
 have hr:val v (uniform v*repr v (cls v x))≤1:=by
  rw [← cls_zero,← step_cls,cls_repr,step_cls,cls_zero]
  exact hx
 apply (red_iff hr hx).mpr
 rw [← mul_sub,val_uniform_mul,← cls_eq,cls_repr]
@[simp] lemma red_zero (v:Place 𝕜):red v 0=0:=(red_zero_iff (by simp)).mpr (by simp)
@[simp] lemma digit_zero (v : Place 𝕜) : digit v 0 = 0 := by
  simpa using digit_cls (v := v) (x := 0) (by simp)
lemma digit_add (v:Place 𝕜) (a b:Coset v) (ha:step v a=0) (hb:step v b=0):
  digit v (a+b)=digit v a+digit v b:=by
 obtain ⟨x,rfl⟩:=reps v a
 obtain ⟨y,rfl⟩:=reps v b
 rw [step_cls,cls_zero] at ha hb
 rw [← map_add,digit_cls (by rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)),digit_cls ha,digit_cls hb,mul_add,red_add ha hb]
lemma faithful (v:Place 𝕜) (a:Coset v) (ha:step v a=0) (h:digit v a=0):
  a=0:=by
 obtain ⟨x,rfl⟩:=reps v a
 rw [step_cls,cls_zero] at ha
 rwa [digit_cls ha,red_zero_iff ha,val_uniform_mul,← cls_zero] at h
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u w:𝕜} {i:ℕ}
lemma val_ne (h:val v u=1):u≠0:=
 (val v).ne_zero_iff.mp (h.trans_ne one_ne_zero)
lemma times_bijective (h:val v u=1):Function.Bijective (times h.le):=by
 constructor
 ·apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,rfl⟩:=reps v a
  rwa [times_cls,cls_zero,map_mul,h,one_mul,← cls_zero] at ha
 ·intro a
  obtain ⟨x,rfl⟩:=reps v a
  exact ⟨cls v (x/u),by rw [times_cls,mul_div_cancel₀ _ (val_ne h)]⟩
def action (v:Place 𝕜) (u:𝕜):Coset v ≃+Coset v:=
 if hu:val v u=1 then AddEquiv.ofBijective _ (times_bijective hu) else AddEquiv.refl _
lemma action_apply (hu:val v u=1) (a:Coset v):
  action v u a=times hu.le a:=by rw [action,dif_pos hu]; rfl
lemma action_cls (hu:val v u=1) (x:𝕜):
  action v u (cls v x)=cls v (u*x):=by rw [action_apply hu,times_cls]
lemma action_commutes (hu:val v u=1):commutes (step v) (action v u):=by
 intro a
 rw [action_apply hu,action_apply hu,times_commute]
lemma action_digit (hu:val v u=1) {a:Coset v} (ha:step v a=0):
  digit v (action v u a)=red v u*digit v a:=by
 obtain ⟨x,rfl⟩:=reps v a
 rw [step_cls,cls_zero] at ha
 have h:val v (uniform v*(u*x))≤1:=by
  rw [mul_left_comm,map_mul,hu,one_mul]
  exact ha
 rw [action_cls hu,digit_cls h,digit_cls ha,mul_left_comm,red_mul hu.le ha]
lemma digit_eq {a b:Coset v} (ha:step v a=0) (hb:step v b=0)
  (he:digit v a=digit v b):a=b:=by
 apply qZ51.mp
 apply faithful v _ (by rw [map_sub,ha,hb,sub_self])
 have ht:=digit_add v (a-b) b (by rw [map_sub,ha,hb,sub_self]) hb
 rw [sub_add_cancel,he] at ht
 exact (add_right_cancel (ht.symm.trans (zero_add _).symm))
lemma action_agrees (hu:val v u=1) (hw:val v w=1) (he:red v u=red v w):
  agrees (step v) (AddMonoidHom.id _) (action v u) (action v w):=by
 intro a ha
 change action v u a=action v w a
 apply digit_eq
 ·rw [action_commutes hu _,ha,map_zero]
 ·rw [action_commutes hw _,ha,map_zero]
 ·rw [action_digit hu ha,action_digit hw ha,he]
def code (v:Place 𝕜) (i:ℕ):𝕜→+Coset v:=
 (cls v).comp (AddMonoidHom.mulRight (uniform v^i)⁻¹)
lemma code_eq (v:Place 𝕜) (i:ℕ) (x:𝕜):
  code v i x=cls v (x/uniform v^i):=by rw [qZ61]; rfl
lemma code_step (v:Place 𝕜) (i:ℕ) (x:𝕜):
  step v (code v (i+1) x)=code v i x:=by
 rw [code_eq,code_eq,step_cls,pow_succ']
 congr 1
 have h:=une v
 field_simp
lemma code_scale (hu:val v u=1) (i:ℕ) (x:𝕜):
  code v i (u*x)=action v u (code v i x):=by
 rw [code_eq,code_eq,action_cls hu,qZ11]
@[simp] lemma code_base (v:Place 𝕜) (x:𝕜):code v 0 x=cls v x:=by simp [code_eq]
lemma code_one (hx:val v x≤1):digit v (code v 1 x)=red v x:=by
 rw [code_eq,pow_one,digit_cls (by rw [mul_div_cancel₀ _ (une v)];exact hx),
  mul_div_cancel₀ _ (une v)]
lemma one_iff:code v 1 x=code v 1 y ↔ val v (x-y) < 1:=by
 rw [← qZ51,← map_sub,code_eq,pow_one,cls_zero,Valuation.map_div,
  div_le_one₀ (upos _),val_lt_one]
lemma one_res (hx:val v x≤1) (hy:val v y≤1):
  code v 1 x=code v 1 y ↔ red v x=red v y:=one_iff.trans (red_iff hx hy).symm
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u:𝕜} {i:ℕ}
open Filter
lemma deep_ne (v:Place 𝕜) (hx:x≠0):∀ᶠ i in atTop,code v i x≠0:=by
 have h:=(val v).ne_zero_iff.mpr hx
 filter_upwards [eventually_ge_atTop ((val v x).log.natAbs+1)] with i hi
 rw [code_eq,Ne,cls_zero,Valuation.map_div,map_pow,
  div_le_one₀ (pow_pos (upos _) _),val_uniform,← WithZero.exp_nsmul,← WithZero.exp_log h,
  WithZero.exp_le_exp,nsmul_eq_mul]
 omega
lemma separate {α:Type*} {P:Finset α} {X:α→𝕜} (v:Place 𝕜)
  (hx:Set.InjOn X P):
  ∀ᶠ i:ℕ in atTop,Set.InjOn (code v i ∘ X) P:=by
 suffices h:∀ᶠ i:ℕ in atTop,∀ x∈P,∀ y∈P,code v i (X x)=code v i (X y)→x=y
  from h.mono fun _ hi _ ha _ hb=> hi _ ha _ hb
 apply (eventually_all_finset P).mpr
 intro x ha
 apply (eventually_all_finset P).mpr
 intro y hb
 by_cases h:x=y
 ·exact Eventually.of_forall fun _ _=> h
 filter_upwards [deep_ne v (sub_ne_zero.mpr (mt (hx ha hb) h))] with i hi
 rw [map_sub,Ne,qZ51] at hi
 exact fun e=> (hi e).elim
variable {β:Type} [DecidableEq β] [Fintype β]
def system (V:β→Place 𝕜) (h:Function.Injective (prime ∘ V)):Digits β where
 G i:=Coset (V i)
 R i:=Res (V i)
 p i:=prime (V i)
 prime i:=natPrime (V i)
 inj:=h
 step i:=step (V i)
 digit i:=digit (V i)
 zero i:=digit_zero (V i)
 add i:=digit_add (V i)
 faithful i:=faithful (V i)
def diagonal {V:β→Place 𝕜} (h:Function.Injective (prime ∘ V)) (u:β × Bool→𝕜):
  (system V h).Space ≃+(system V h).Space:=
 AddEquiv.piCongrRight (Ms:=fun i:β × Bool=> Coset (V i.1))
  (Ns:=fun i:β × Bool=> Coset (V i.1)) (fun i=> action (V i.1) (u i))
lemma diagonals {V : β → Place 𝕜} (h : Function.Injective (prime ∘ V)) {u : β × Bool → 𝕜}
    (hu : ∀ i, val (V i.1) (u i) = 1) :
    Diagonal (system V h) (diagonal h u) (fun i => red (V i.1) (u i)) := by
  constructor
  · intro S e a
    funext i
    change (if S i then drop (step (V i.1)) (e i) (action (V i.1) (u i) (a i)) else 0) =
      action (V i.1) (u i) (if S i then drop (step (V i.1)) (e i) (a i) else 0)
    split
    · exact (action_commutes (hu i)).iter _ _
    · exact (map_zero _).symm
  · exact fun i => red_ne (hu i)
  · exact fun _ ha i => action_digit (hu i) (ha i)
end E89.FP
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u w:𝕜}
open Spin
variable {P:Finset ℂ} {F:SF} {b o:Bool} {x y:ℂ} {z w:Cmp} {g:Motion}
structure Axis (P:Finset ℂ) (F:SF) (b:Bool) where
 atPt:ℂ→ F.K
 ratio:ℂ
 nz:ratio≠0
 sub:∀ x∈P,∀ y∈P,((atPt x - atPt y:F.K):ℂ)=ratio*twist b (x-y)
def asField (F:SF) (z:ℂ):F.K:=if h:z∈F.K then ⟨z,h⟩ else 0
lemma asField_coe (h:x∈F.K):((asField F x:F.K):ℂ)=x:=by
 rw [asField,dif_pos h]
lemma twist_mul (b:Bool) (x y:ℂ):twist b (x*y)=twist b x*twist b y:=by
 cases b <;> simp [twist]
def side (o b:Bool):=if o then !b else b
lemma twist_xor (b o:Bool) (x:ℂ):twist (side o b) (twist o x)=twist b x:=by
 cases b <;> cases o <;> simp [twist,side]
namespace Axis
variable (X:Axis P F b) (Y:Axis P F (side o b))
def original (a:Rlz P F) (b:Bool):Axis P F b where
 atPt x:=asField F (twist b (a.u*x+a.v))
 ratio:=twist b a.u
 nz:=by cases b <;> simp [twist,a.hu]
 sub:=by
  intro x hx y hy
  have hh (t) (ht:t∈P):twist b (a.u*t+a.v)∈F.K:=by
   cases b
   ·exact a.image t ht
   ·exact F.stable _ (a.image t ht)
  change (asField F _:ℂ) - (asField F _:ℂ)=_
  rw [asField_coe (hh _ hx),asField_coe (hh _ hy),← twist_sub,
   qZ27,← mul_sub,twist_mul]
def adjust (u w:F.K) (hu:u≠0):Axis P F b where
 atPt x:=u*X.atPt x+w
 ratio:=u*X.ratio
 nz:=mul_ne_zero (by exact_mod_cast hu) X.nz
 sub:=by
  intro x hx y hy
  rw [qZ27,← mul_sub]
  change (u:ℂ)*((X.atPt x - X.atPt y:F.K):ℂ)=_
  rw [X.sub _ hx _ hy,qZ23]
lemma inj:Set.InjOn X.atPt P:=by
 intro x hx y hy he
 have h:=X.sub x hx y hy
 rw [he,sub_self] at h
 have hh:twist b (x-y)=0:=(mul_eq_zero.mp h.symm).resolve_left X.nz
 exact qZ51.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))
def delta (s:Seg):=X.atPt s.2 - X.atPt s.1
lemma delta_ne {s:Seg} (hs:s∈P.offDiag):X.delta s≠0:=
 sub_ne_zero.mpr (X.inj.ne (qZ14.mp hs).2.1 (qZ14.mp hs).1
  (qZ14.mp hs).2.2.symm)
def factor (g:Motion):ℂ:=Y.ratio/X.ratio*twist (side o b) g.u
lemma scale_eq (hx:x∈dom o P g) (hy:y∈dom o P g):
  ((Y.atPt (send o g x) - Y.atPt (send o g y):F.K):ℂ)=
  X.factor Y g*((X.atPt x - X.atPt y:F.K):ℂ):=by
 rw [Y.sub _ (qZ2.mp hx).2 _ (qZ2.mp hy).2,
  X.sub _ (qZ2.mp hx).1 _ (qZ2.mp hy).1]
 unfold send Motion.act factor
 rw [qZ27,← mul_sub,← twist_sub,twist_mul,twist_xor]
 field_simp [X.nz]
lemma valid (hg:2≤Spin.freq o P g):X.factor Y g∈F.K:=by
 obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp hg
 have h:=X.scale_eq Y hx hy
 have hx':=(qZ2.mp hx).1
 have hy':=(qZ2.mp hy).1
 have hn:((X.atPt x - X.atPt y:F.K):ℂ)≠0:=by
  exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
 rw [← (div_eq_iff hn).mpr h]
 exact F.K.div_mem (Subtype.property _) (Subtype.property _)
def slope (g:Motion):F.K:=asField F (X.factor Y g)
lemma slope_coe (hg:2≤Spin.freq o P g):(X.slope Y g:ℂ)=X.factor Y g:=
 asField_coe (X.valid Y hg)
lemma scale (hg:2≤Spin.freq o P g) (hx:x∈dom o P g) (hy:y∈dom o P g):
  Y.atPt (send o g x) - Y.atPt (send o g y)=X.slope Y g*(X.atPt x - X.atPt y):=by
 apply Subtype.ext
 change ((Y.atPt _ - Y.atPt _:F.K):ℂ)=(X.slope Y g:ℂ)*((X.atPt x - X.atPt y:F.K):ℂ)
 rw [X.slope_coe Y hg,X.scale_eq Y hx hy]
end Axis
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x u w:𝕜}
open Spin
variable {P:Finset ℂ} {F:SF} {b o:Bool} {x:ℂ} {z w:Cmp} {g:Motion} {p:Place F.K}
namespace Axis
variable (X:Axis P F b) (Y:Axis P F (side o b))
lemma moved (hz:z∈all P):
  Y.delta z.2=X.slope Y (move o z)*X.delta z.1:=by
 have h:=X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
 rw [send_snd o hz,send_fst] at h
 exact h
lemma slope_ne (hz:z∈all P):X.slope Y (move o z)≠0:=by
 intro he
 have h:=X.moved Y hz
 rw [he,zero_mul] at h
 exact Y.delta_ne (mem_comparisons.mp hz).2.1 h
lemma prod_factor (X':Axis P F (!b)) (Y':Axis P F (side o (!b))) (hg:‖g.u‖=1):
  X.factor Y g*X'.factor Y' g=Y.ratio/X.ratio*(Y'.ratio/X'.ratio):=by
 have he:side o (!b)=!(side o b):=by cases b <;> cases o <;> rfl
 have hh:twist (side o b) g.u*twist (side o (!b)) g.u=1:=by
  rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
  norm_num
 unfold factor
 rw [mul_mul_mul_comm,hh,mul_one]
lemma prod_slope (X':Axis P F (!b)) (Y':Axis P F (side o (!b))) (hg:‖g.u‖=1)
  (hg':2≤Spin.freq o P g):
  ((X.slope Y g*X'.slope Y' g:F.K):ℂ)=Y.ratio/X.ratio*(Y'.ratio/X'.ratio):=by
 change (X.slope Y g:ℂ)*(X'.slope Y' g:ℂ)=_
 rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]
lemma product_same (X':Axis P F (!b)) (Y':Axis P F (side o (!b))) (hz:z∈all P)
  (hw:w∈all P):
  X.slope Y (move o z)*X'.slope Y' (move o z)=
  X.slope Y (move o w)*X'.slope Y' (move o w):=by
 apply Subtype.ext
 exact (X.prod_slope Y X' Y' (unit_move _ hz) (freq_two _ hz)).trans
  (X.prod_slope Y X' Y' (unit_move _ hw) (freq_two _ hw)).symm
def anchor (P:Finset ℂ) (o:Bool) (g:Motion):=
 if h:(dom o P g).Nonempty then h.choose else 0
def trans (g:Motion):=
 Y.atPt (send o g (anchor P o g)) - X.slope Y g*X.atPt (anchor P o g)
lemma formula (hg:2≤Spin.freq o P g) (hx:x∈dom o P g):
  Y.atPt (send o g x)=X.slope Y g*X.atPt x+X.trans Y g:=by
 have ha:anchor P o g∈dom o P g:=by
  have hh:(dom o P g).Nonempty:=⟨x,hx⟩
  rw [anchor,dif_pos hh]
  exact hh.choose_spec
 have he:=X.scale Y hg hx ha
 unfold trans
 linear_combination he
variable (Y:Axis P F b)
abbrev coeff:=X.slope (o:=false) Y
abbrev shift:=X.trans (o:=false) Y
lemma opposite_coeff (hz:z∈all P):
  X.coeff Y (ofPair (opposite z))= - X.coeff Y (ofPair z):=by
 have h₁:=X.moved (o:=false) Y hz |>.symm
 have h₂:=X.moved (o:=false) Y (opposite_mem hz) |>.symm
 apply qZ59 (X.delta_ne (mem_comparisons.mp hz).1)
 rw [neg_mul]
 change X.coeff Y (ofPair (opposite z))*X.delta z.1=Y.delta (opposite z).2 at h₂
 change X.coeff Y (ofPair z)*X.delta z.1=Y.delta z.2 at h₁
 rw [h₂,h₁]
 exact (neg_sub _ _).symm
lemma coeff_unit (hz:z∈all P) (hs:val p (X.delta z.1)=1)
  (ht:val p (Y.delta z.2)=1):val p (X.coeff Y (ofPair z))=1:=by
 have h:Y.delta z.2=X.coeff Y (ofPair z)*X.delta z.1:=X.moved (o:=false) Y hz
 rw [h,map_mul,hs,mul_one] at ht
 exact ht
end Axis
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y w:𝕜} {n:ℕ}
open Spin
variable {P U:Finset ℂ} {F:SF} {b o:Bool} {x y:ℂ} {A:Finset Cmp} {z w:Cmp} {g:Motion} {p:Place F.K}
namespace Axis
variable (X Y:Axis P F b)
lemma first (hz:z∈all P):
  Y.atPt z.2.1=X.coeff Y (ofPair z)*X.atPt z.1.1+X.shift Y (ofPair z):=by
 have h:=X.formula (o:=false) Y (freq_two _ hz) (fst_mem _ hz)
 rw [send_fst] at h
 exact h
lemma last (hz:z∈all P):
  Y.atPt z.2.2=X.coeff Y (ofPair z)*X.atPt z.1.2+X.shift Y (ofPair z):=by
 have h:=X.formula (o:=false) Y (freq_two _ hz) (snd_mem _ hz)
 rw [send_snd _ hz] at h
 exact h
def labels (p:Place F.K) (n:ℕ):=code p n ∘ X.atPt
def linear (p:Place F.K) (g:Motion):=action p (X.coeff Y g)
def tag (p:Place F.K) (g:Motion):=red p (X.coeff Y g)
structure UnitPair (p:Place F.K) (A:Finset Cmp):Prop where
 sub:A⊆all P
 src:∀ z∈A,val p (X.delta z.1)=1
 tgt:∀ z∈A,val p (Y.delta z.2)=1
namespace UnitPair
variable {X Y:Axis P F b} (h:X.UnitPair Y p A)
include h in
lemma unit (hz:z∈A):val p (X.coeff Y (ofPair z))=1:=
 X.coeff_unit Y (h.sub hz) (h.src z hz) (h.tgt z hz)
include h in
lemma unit' (hg:g∈A.image ofPair):val p (X.coeff Y g)=1:=by
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 exact h.unit hz
set_option maxHeartbeats 1600000 in
def affine (h:X.UnitPair Y p A) (n:ℕ):
  Affine A (X.labels p n) (Y.labels p n) where
 linear:=X.linear Y p
 shift:=code p n ∘ X.shift Y
 first:=by
  intro z hz
  simp only [linear,labels,Function.comp_apply,X.first Y (h.sub hz),
   map_add,code_scale (h.unit hz)]
 last:=by
  intro z hz
  simp only [linear,labels,Function.comp_apply,X.last Y (h.sub hz),
   map_add,code_scale (h.unit hz)]
 across:=by
  intro z hz
  have he:=X.first Y (opposite_mem (h.sub hz))
  rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
  change code p n (Y.atPt (opposite z).2.1)=_
  rw [he,map_add,map_neg,code_scale (h.unit hz)]
  rfl
 cross:=by
  intro z hz
  have he:=X.last Y (opposite_mem (h.sub hz))
  rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
  change code p n (Y.atPt (opposite z).2.2)=_
  rw [he,map_add,map_neg,code_scale (h.unit hz)]
  rfl
 same:=by
  intro z hz w hw he
  have hh:=congrArg (X.coeff Y) he
  rw [X.opposite_coeff Y (h.sub hz),X.opposite_coeff Y (h.sub hw),neg_inj] at hh
  rw [linear,linear,hh]
include h
lemma travel (hu:U⊆P) (n:ℕ):
  transports (A.image ofPair) U P (X.labels p n) (Y.labels p n) (X.linear Y p):=by
 intro g hg x hx hx' y hy hy'
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
 have he:Y.atPt ((ofPair z).act x) - Y.atPt ((ofPair z).act y)=
   X.coeff Y (ofPair z)*(X.atPt x - X.atPt y):=
  X.scale (o:=false) Y (freq_two false (h.sub hz))
   (qZ2.mpr ⟨hu hx,hx'⟩) (qZ2.mpr ⟨hu hy,hy'⟩)
 simp only [linear,labels,Function.comp_apply,← map_sub,he,code_scale (h.unit hz)]
set_option maxHeartbeats 1600000 in
lemma determined:
  Local.determined A (X.labels p 1) (Y.labels p 1) (X.tag Y p):=by
 intro z hz w hw h₁ h₂ h₃ h₄
 have hs:red p (X.delta z.1)=red p (X.delta w.1):=by
  apply (one_res (h.src _ hz).le (h.src _ hw).le).mp
  unfold labels at h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [delta,delta,map_sub,map_sub,h₁,h₂]
 have ht:red p (Y.delta z.2)=red p (Y.delta w.2):=by
  apply (one_res (h.tgt _ hz).le (h.tgt _ hw).le).mp
  unfold labels at h₃ h₄
  simp only [Function.comp_apply] at h₃ h₄
  rw [delta,delta,map_sub,map_sub,h₃,h₄]
 have hh (z) (hz:z∈A):
   red p (Y.delta z.2)=X.tag Y p (ofPair z)*red p (X.delta z.1):=by
  rw [show Y.delta z.2=X.coeff Y (ofPair z)*X.delta z.1 from
   X.moved (o:=false) Y (h.sub hz)]
  exact red_mul (h.unit hz).le (h.src _ hz).le
 rw [hh _ hz,hh _ hw,hs] at ht
 exact qZ59 (red_ne (h.src _ hw)) ht
end UnitPair
end Axis
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y w:𝕜} {i n:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:SF} {b:Bool} {x y:ℂ} {A:Finset Cmp} {z w:Cmp} {g:Motion} {D:Finset Seg} {p:Place F.K}
variable {α:Type*} [DecidableEq α] {I:Finset α} {G:α→ Finset Seg} {H K B:ℝ}
namespace Axis
variable (X:Axis P F b)
def residue (p:Place F.K) (x:ℂ):=red p (X.atPt x)
def inside (p:Place F.K) (U:Finset ℂ):=∀ x∈U,val p (X.atPt x)≤1
def units (p:Place F.K) (D:Finset Seg):=∀ s∈D,val p (X.delta s)=1
structure Normal (p:Place F.K) (U V:Finset ℂ):Prop where
 bounded:X.inside p (U ∪ V)
 cut:X.units p (U ×ˢ V)
variable {X} {Y:Axis P F b}
lemma inside.labels_iff (h:X.inside p U) (hx:x∈U) (hy:y∈U):
  X.labels p 1 x=X.labels p 1 y ↔ X.residue p x=X.residue p y:=
 one_res (h _ hx) (h _ hy)
lemma inside.count (h:X.inside p U):
  (U.image (X.labels p 1)).card=(U.image (X.residue p)).card:=by
 have hi:Set.InjOn (digit p) (U.image (X.labels p 1)):=by
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩:=qZ7.mp hx
  obtain ⟨b,hb,rfl⟩:=qZ7.mp hy
  apply (h.labels_iff ha hb).mpr
  exact (code_one (h a ha)).symm.trans (he.trans (code_one (h b hb)))
 rw [← card_image_of_injOn hi,image_image]
 exact congrArg card (image_congr (fun x hx=> code_one (h _ hx)))
lemma inside.size (_h:X.inside p U):
  (U.image (X.residue p)).card≤Ideal.absNorm p.asIdeal:=by
 let _:=Fintype.ofFinite (Res p)
 rw [← card_res,Nat.card_eq_fintype_card]
 exact card_le_univ _
set_option maxHeartbeats 1600000 in
lemma Normal.scalar (h:X.Normal p U V) (hu:U⊆P) (hv:V⊆P)
  (he:((U.image (X.residue p)).card:ℝ)≤B)
  (ht:∀ i∈I,∃ Y:Axis P F b,Y.units p (G i)):
  ScalarData P U V I G H B (X.labels p) (step p):=by
 refine ⟨fun i=> funext (fun x=> code_step p i (X.atPt x)),separate p X.inj,?_,?_,?_,?_⟩
 ·intro x hx
  rw [labels,Function.comp_apply,code_base,cls_zero]
  exact h.bounded x hx
 ·rw [inside.count (X:=X) (p:=p) (U:=U)
    (fun _ hx=> h.bounded _ (qZ48 _ hx))]
  exact he
 ·intro n i hi A ha hs hg
  obtain ⟨Y,hh⟩:=ht _ hi
  have a:X.UnitPair Y p A:=
   ⟨ha.direct.all,fun _ hx=> h.cut _ (hs _ hx),fun _ hx=> hh _ (hg _ hx)⟩
  exact ⟨_,⟨a.affine n⟩⟩
 ·intro i hi A ha hs hg
  obtain ⟨Y,hh⟩:=ht _ hi
  have a:X.UnitPair Y p A:=
   ⟨ha.direct.all,fun _ hx=> h.cut _ (hs _ hx),fun _ hx=> hh _ (hg _ hx)⟩
  refine ⟨Y.labels p,X.linear Y p,(fun g x=> if step p x=0 then X.linear Y p g x else 0),
   (a.affine 1).link ha.direct.all,?_,a.travel (union_subset hu hv),fun _ hg=> action_commutes (a.unit' hg),?_⟩
  ·intro z hz w hw h₁ h₂ h₃ h₄
   have hh:=action_agrees (a.unit hz) (a.unit hw) (a.determined _ hz _ hw h₁ h₂ h₃ h₄)
   funext x
   dsimp only
   split
   ·exact hh x (by assumption)
   ·rfl
  ·intro z hz w hw he x hx
   simpa only [hx,if_true,AddMonoidHom.id_apply] using congrFun he x
end Axis
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x w:𝕜} {i j:ℕ}
open Spin
variable {P:Finset ℂ} {F:SF} {o:Bool} {x:ℂ} {A:Finset Cmp} {z w:Cmp} {g:Motion}
variable {K:ℝ}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool} {e:β × Bool→ℕ}
abbrev Axes (P:Finset ℂ) (F:SF) (colors:β→Bool):=
 (j:β × Bool)→Axis P F (side j.2 (colors j.1))
namespace Axes
variable (h:Function.Injective (prime ∘ places)) (X Y:Axes P F colors)
def levels:(system places h).Tower:=fun j=> (X j).labels (places j.1)
def vector (g:Motion):β × Bool→ F.K:=fun j=> (X j).coeff (Y j) g
def tags (g:Motion):(system places h).Scalars:=fun j=>
 (X j).tag (Y j) (places j.1) g
variable {X Y} (a:∀ j,(X j).UnitPair (Y j) (places j.1) A)
def changeAt (a:∀ j,(X j).UnitPair (Y j) (places j.1) A) (e:β × Bool→ℕ):
  Affine A (jointDepth _ (levels h X) e) (jointDepth _ (levels h Y) e) where
 linear g:=diagonal h (vector X Y g)
 shift g j:=((a j).affine (e j)).shift g
 first z hz:=funext fun j=> ((a j).affine (e j)).first z hz
 last z hz:=funext fun j=> ((a j).affine (e j)).last z hz
 across z hz:=funext fun j=> ((a j).affine (e j)).across z hz
 cross z hz:=funext fun j=> ((a j).affine (e j)).cross z hz
 same:=by
  intro z hz w hw he
  apply AddEquiv.ext
  intro x
  funext j
  exact DFunLike.congr_fun (((a j).affine (e j)).same z hz w hw he) (x j)
include a h in
lemma pair (hz:z∈A) (hw:w∈A) (i:β):
  tags h X Y (ofPair z) (i,false)*tags h X Y (ofPair z) (i,true)=
  tags h X Y (ofPair w) (i,false)*tags h X Y (ofPair w) (i,true):=by
 change red (places i) _*red (places i) _=red (places i) _*red (places i) _
 rw [← red_mul ((a (i,false)).unit hz).le ((a (i,true)).unit hz).le,
  ← red_mul ((a (i,false)).unit hw).le ((a (i,true)).unit hw).le]
 exact congrArg (red (places i)) ((X (i,false)).product_same (o:=false) (Y (i,false))
  (X (i,true)) (Y (i,true)) ((a (i,false)).sub hz) ((a (i,false)).sub hw))
lemma lowest (X : Axes P F colors) (he : ∀ i, 1 ≤ e i) (x : ℂ) (j : β × Bool) :
    drop ((system places h).step j.1) (e j - 1) (jointDepth _ (levels h X) e x j) =
      (X j).labels (places j.1) 1 x :=
  depth_first (Y := (X j).labels (places j.1)) (p := step (places j.1))
    (fun i => funext (fun y => code_step (places j.1) i ((X j).atPt y))) x (he j)

lemma groundAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) :
    ground _ e (jointDepth _ (levels h X) e x) := by
  intro i
  have hh := lowest h X he x (i,false)
  apply (congrArg (step (places i)) hh).trans
  change step (places i) (code (places i) (0+1) _) = 0
  rw [code_step,code_base,cls_zero]
  exact hu (i,false)

lemma readAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) (i : β) :
    baseDigit _ e (jointDepth _ (levels h X) e x) i =
      (X (i,false)).residue (places i) x :=
  (congrArg (digit (places i)) (lowest h X he x (i,false))).trans (code_one (hu (i,false)))
end Axes
end E89.FP
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u:𝕜} {i j k:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:SF} {x y:ℂ} {A:Finset Cmp} {z:Cmp} {g:Motion} {D:Finset Seg}
variable {α:Type*} [DecidableEq α] {I:Finset α} {G:α→ Finset Seg} {C H K Q Z B M:ℝ} {m:ℕ}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool} {e:β × Bool→ℕ}
namespace Axes
variable (h:Function.Injective (prime ∘ places)) {X Y:Axes P F colors}
set_option maxHeartbeats 1600000 in
def reading (he:∀ i,1≤e i) (a:∀ j,(X j).UnitPair (Y j) (places j.1) A)
  (hu:U ∪ V⊆P) (hx:∀ j,(X j).inside (places j.1) (U ∪ V))
  (hs:∀ z∈A,z.1∈U ×ˢ V):
  Reading (system places h) P (U ∪ V) (jointDepth _ (levels h X) e) e A where
 Y:=jointDepth _ (levels h Y) e
 act:=changeAt h a e
 coeff:=tags h X Y
 diag g hg:=diagonals h (u:=vector X Y g) (fun j=> (a j).unit' hg)
 pair _ hz _ hw:=pair h a hz hw
 travel:=by
  intro g hg x h₁ h₂ y h₃ h₄
  exact funext fun j=> (a j).travel hu (e j) g hg x h₁ h₂ y h₃ h₄
 under:=by
  intro z hz
  obtain ⟨h₁,h₂⟩:=qZ3.mp (hs z hz)
  exact ⟨groundAt h X he (fun j=> hx j _ (qZ48 _ h₁)),
   groundAt h X he (fun j=> hx j _ (qZ55 _ h₂))⟩
 apart:=by
  intro z hz i
  obtain ⟨h₁,h₂⟩:=qZ3.mp (hs z hz)
  have ha j:=hx j _ (qZ48 _ h₁)
  have hb j:=hx j _ (qZ55 _ h₂)
  rw [readAt h X he ha,readAt h X he hb]
  exact fun eq=> ((a (i,false)).src z hz).not_lt
   ((red_iff (hb (i,false)) (ha (i,false))).mp eq.symm)
set_option maxHeartbeats 1600000 in
lemma joint (hu:U⊆P) (hv:V⊆P)
  (hx:∀ j,(X j).Normal (places j.1) U V)
  (hc:∀ i,(Ideal.absNorm (places i).asIdeal:ℝ)≤B)
  (ht:∀ i∈I,∃ Y:Axes P F colors,∀ j,(Y j).units (places j.1) (G i)):
  JointData (system places h) P U V I G H B (levels h X):=by
 constructor
 ·intro j
  have hs:(X j).inside (places j.1) U:=fun _ hm=>
   (hx j).bounded _ (qZ48 _ hm)
  have hr:∀ i∈I,∃ Y:Axis P F (side j.2 (colors j.1)),Y.units (places j.1) (G i):=by
   intro i hi
   obtain ⟨Y,hy⟩:=ht _ hi
   exact ⟨Y j,hy j⟩
  convert! (hx j).scalar (H:=H) hu hv ((Nat.cast_le.mpr hs.size).trans (hc j.1)) hr using 1
 ·intro e he i hi A ha hs hg
  obtain ⟨Y,hy⟩:=ht _ hi
  have a:∀ j,(X j).UnitPair (Y j) (places j.1) A:=fun j=>
   ⟨ha.direct.all,fun _ hz=> (hx j).cut _ (hs _ hz),fun _ hz=> hy j _ (hg _ hz)⟩
  exact ⟨reading h he a (union_subset hu hv) (fun j=> (hx j).bounded) hs⟩
def pattern (places:β→Place F.K) (X:Axes P F colors) (x:ℂ):(i:β)→Res (places i):=
 fun i=> (X (i,false)).residue (places i) x
set_option maxHeartbeats 1600000 in
lemma test (a:Bed P U V I G C H K Q Z) (r:JointRoom (system places h) K Q Z B M k m)
  (hx:∀ j,(X j).Normal (places j.1) U V)
  (hc:∀ i,(Ideal.absNorm (places i).asIdeal:ℝ)≤B)
  (ht:∀ i∈I,∃ Y:Axes P F colors,∀ j,(Y j).units (places j.1) (G i)):
  (∏ i,(prime (places i):ℝ))≤M^9204*(U.image (pattern places X)).card:=by
 have hh:=(joint (H:=H) h a.side₁ a.side₂ hx hc ht).test a r
 have he:((U.image (initials _ (levels h X))).card:ℝ)≤(U.image (pattern places X)).card:=by
  rw [← mul_one (((U.image (pattern places X)).card):ℝ)]
  apply Spatial.image_by _ le_rfl (by norm_num)
  intro D hd eq
  have:(D.image (initials _ (levels h X))).card≤1:=by
   apply card_le_one.mpr
   intro x hx' y hy'
   obtain ⟨u,hu,rfl⟩:=qZ7.mp hx'
   obtain ⟨v,hv,rfl⟩:=qZ7.mp hy'
   funext i
   exact ((hx (i,false)).bounded.labels_iff (qZ48 _ (hd hu))
    (qZ48 _ (hd hv))).mpr (congrFun (eq _ hu _ hv) i)
  exact_mod_cast this
 have hm:=r.mpos
 have hl:=hh.trans (qZ1 he (by positivity))
 rw [Digits.moduli,Nat.cast_prod] at hl
 exact hl
end Axes
end E89.FP
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H B R:ℝ} {n:ℕ} {D:Finset Seg} {α:Type*} [DecidableEq α]
variable {R Y J N K Q:ℝ} {I:Finset α} {F:α→ Finset Seg} {X X':α→ Finset ℂ}
structure Stage (P:Finset ℂ) (C H R Y J N K Q Z:ℝ):Prop extends Regular P C H where
 base:1024≤Y
 broad:256≤Q
 small:1≤R
 density:R≤Y
 rows:Y^110≤J
 tests:J*K≤N
 units:J^2*1024*Y≤Z
 sides:4*R*J≤Z
 room:K^2≤ H
 cap:K≤P.card
 cut:Y^100≤ H
 law:RectLaw P H N (2*R*Q^2) (scale P C/Y)
namespace Stage
variable (a:Stage P C H R Y J N K Q Z)
include a
lemma yp:0 < Y:=by linarith [a.base]
lemma rp:0 < R:=by linarith [a.small]
lemma qp:0 < Q:=by linarith [a.broad]
lemma nn:0≤ scale P C:=scale_nn P a.pos
lemma np:0 < (P.card:ℝ):=Nat.cast_pos.mpr a.nonempty
lemma yp₁:1≤Y:=by linarith [a.base]
lemma toJ {n:ℕ} (hn:n≤110):Y^n≤J:=
 (qZ8 a.yp₁ hn).trans a.rows
lemma large:1≤J:=by simpa using a.toJ (n:=0) (by decide)
lemma jp:0 < J:=one_pos.trans_le a.large
lemma zp:0 < Z:=by have:=a.yp; have:=a.jp; exact lt_of_lt_of_le (by positivity) a.units
lemma spend (hi:(I.card:ℝ)≤J):
  (I.card:ℝ)^2*threshold P C Z≤ scale P C/Y:=by
 have hz:=a.zp
 have hp:=a.yp
 have h:(I.card:ℝ)^2*1024*Y≤Z:=by apply le_trans _ a.units; gcongr
 rw [threshold,← qZ61,qZ35,← qZ11,
  qZ66 hz hp]
 linarith only [qZ0 h a.nn]
lemma sum_ok (hi:(I.card:ℝ)≤J)
  (hs:(P.card:ℝ)^2≤R*∑ i∈I,((F i).card:ℝ)):
  (P.card:ℝ)^2*Q^2≤2*R*Q^2*(∑ i∈I,((F i).card:ℝ)) -
   (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2/Z):=by
 have hr:=a.rp
 have hi':4*R*I.card≤Z:=(qZ1 hi (by positivity)).trans a.sides
 have hq:=a.qp
 have hz:=a.zp
 have hl:(2*R*Q^2)*I.card*(2*(P.card:ℝ)^2/Z)≤(P.card:ℝ)^2*Q^2:=by
  rw [← qZ11,qZ21 hz]
  linarith only [qZ0 hi' (show 0≤(P.card:ℝ)^2*Q^2 by positivity)]
 linarith only [hl,qZ0 hs (qZ32 Q)]
set_option maxHeartbeats 1600000 in
lemma select (h:Room K Z B) (hi:(I.card:ℝ)≤J)
  (ho:(I:Set α).PairwiseDisjoint fun i=> X i ×ˢ X' i)
  (hu:∀ i∈I,X i⊆P) (hv:∀ i∈I,X' i⊆P)
  (hs:(P.card:ℝ)^2≤R*∑ i∈I,(((X i).card:ℝ)*(X' i).card)):
  ∃ i∈I,Bed P (X i) (X' i) I (fun i=> X i ×ˢ X' i) C H K Q Z:=by
 have hr:=a.rp
 have hq:=a.qp
 have hn:=a.nn
 have hz:=a.zp
 have hk:=h.kpos
 have hp:=a.np
 obtain ⟨i,hi,hb,he⟩:=a.law.select ho (fun _ hx=> product_subset_product (hu _ hx) (hv _ hx))
  (by unfold threshold; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
  ((qZ0 hi hk.le).trans a.tests)
  (by positivity) (a.sum_ok hi (by simpa only [qZ15,Nat.cast_mul] using hs))
 rw [qZ15,Nat.cast_mul,qZ21 hz] at hb
 refine ⟨i,hi,a.toRegular,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
 ·apply qZ20 _ hp
  linarith only [hb,qZ0
   (Nat.cast_le.mpr (qZ6 (hv i hi))) (show 0≤Z*(X i).card by positivity)]
 ·apply qZ20 _ hp
  linarith only [hb,qZ0
   (Nat.cast_le.mpr (qZ6 (hu i hi))) (show 0≤Z*(X' i).card by positivity)]
lemma compare (ht:Tiled D N) (hd:D⊆P ×ˢ P) (hs:(P.card:ℝ)^2≤R*D.card):
  Many P H (scale P C/Y) D D:=by
 apply a.law D hd ht
 apply hs.trans
 have hr:=a.rp
 have hq:1≤Q^2:=qZ37 (by linarith [a.broad])
 exact qZ0
  (by linarith only [hr,qZ1 hq hr.le]) (Nat.cast_nonneg _)
end Stage
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H:ℝ} {z:Cmp} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {ι:Type*} [DecidableEq ι]
set_option maxHeartbeats 1600000 in
lemma one_mark (r:Regular P C H) (a:Good P H A) (he:D⊆P ×ˢ P)
  (hl:∀ z∈A,left z∈D) (f:Seg→ι)
  (hf:∀ z∈A,∀ w∈A,ofPair z=ofPair w→f (left z)=f (left w))
  (hz:1024≤Z) (hh:Z^4≤ H)
  (hc:∀ i,((bin D f i).card:ℝ)*Z^8≤(P.card:ℝ)^2):
  (A.card:ℝ)≤ scale P C/Z:=by
 have hp:0 < Z:=by linarith
 have hr:1≤Z:=by linarith
 have hn:=scale_nn P r.pos
 have hs:2/Z^2≤1:=(div_le_one (by positivity)).mpr
  ((by linarith:2≤Z).trans (qZ30 hr (by decide)))
 refine (marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid he hl f ?_
  (by positivity) hs).trans ?_
 ·intro g hg
  have hcnt:(marked A f g).card≤1:=by
   apply card_le_one.mpr
   intro i hi j hj
   obtain ⟨z,hz,ez,rfl⟩:=marked_iff.mp hi
   obtain ⟨w,hw,ew,rfl⟩:=marked_iff.mp hj
   exact hf _ hz _ hw (ez.trans ew.symm)
  refine (qZ64 _ _ (((2:ℝ)/Z^2)^2*P.card) ?_).trans ?_
  ·intro i _
   have h₁:√((bin D f i).card:ℝ)≤P.card/Z^4:=by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,← pow_mul,qZ25 (by positivity)]
    exact hc i
   have h₂:(P.card:ℝ)/H≤P.card/Z^4:=
    qZ36 (Nat.cast_nonneg _) (by positivity) hh
   rw [weight,div_pow,← pow_mul,qZ35,qZ11,show 2*2=(4:ℕ) by rfl]
   linarith only [h₁,h₂,show 0≤(P.card:ℝ)/Z^4 by positivity]
  ·rw [nsmul_eq_mul]
   exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcnt)
 ·rw [← qZ11,qZ35,qZ66 (by positivity) hp]
  have he':64*Z≤Z^2:=by nlinarith
  linarith only [qZ0 he' hn]
lemma single_part (r:Regular P C H) (a:Good P H A) (he:D⊆P ×ˢ P)
  (hl:∀ z∈A,left z∈D)
  (hz:1024≤Z) (hh:Z^4≤ H)
  (hc:(D.card:ℝ)*Z^8≤(P.card:ℝ)^2):
  (A.card:ℝ)≤ scale P C/Z:=by
 apply one_mark r a he hl (fun _=> ()) (by intros; rfl) hz hh
 intro i
 exact (qZ0 (Nat.cast_le.mpr (qZ6 (qZ4 _ D)))
  (by positivity)).trans hc
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P U:Finset ℂ} {Z C H B:ℝ} {p:Seg} {z:Cmp} {A:Finset Cmp} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α}
set_option maxHeartbeats 1600000 in
lemma rare_cost [AddCommGroup ι] (r:Regular P C H) (a:Good P H A)
  (hz:1024≤Z) (hh:Z^4≤ H)
  (f:ℂ→ι) (hl:∀ z∈A,¬weighty P f (Z^8) z.1.1)
  (hf:∀ z∈A,∀ w∈A,ofPair z=ofPair w→
   f z.2.1 - f z.1.1=f w.2.1 - f w.1.1):
  (A.card:ℝ)≤ scale P C/Z:=by
 let U:=P.filter fun x=> ¬weighty P f (Z^8) x
 have hs:∀ z∈A,left z∈U ×ˢ P:=by
  intro z h
  obtain ⟨h₁,h₂,_⟩:=mem_comparisons.mp (a.all h)
  exact qZ3.mpr ⟨qZ2.mpr ⟨(qZ14.mp h₁).1,hl _ h⟩,
   (qZ14.mp h₂).1⟩
 have hp:0 < Z:=by linarith
 apply one_mark r a (product_subset_product (qZ4 _ _) Subset.rfl) hs
  (fun p=> f p.2 - f p.1) hf hz hh
 intro i
 rw [← qZ25 (by positivity:0 < Z^8)]
 rw [sq,qZ11]
 apply Spatial.count_by (I:=P) (f:=Prod.snd) _ le_rfl (by positivity)
 ·intro B hb he
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  ·simp only [qZ49,Nat.cast_zero]; positivity
  have h₁:¬weighty P f (Z^8) x.1:=
   (qZ2.mp (qZ3.mp (qZ2.mp (hb hx)).1).1).2
  unfold weighty loads at h₁
  apply le_trans _ ((qZ25 (by positivity)).mpr (qZ34 h₁))
  apply Nat.cast_le.mpr
  refine qZ16 Prod.fst ?_ ?_
  ·intro y hy
   obtain ⟨h',hf'⟩:=qZ2.mp (hb hy)
   refine qZ2.mpr ⟨(qZ2.mp (qZ3.mp h').1).1,?_⟩
   have hh:f y.2 - f y.1=f x.2 - f x.1:=
    hf'.trans (qZ2.mp (hb hx)).2.symm
   rw [show y.2=x.2 from he _ hy _ hx] at hh
   exact sub_right_inj.mp hh
  ·exact fun _ ha _ hb h=> Prod.ext h (he _ ha _ hb)
 ·exact fun _ hx=> (qZ3.mp (qZ2.mp hx).1).2
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {P:Finset ℂ} {Z C H B R:ℝ}
variable {R Y J N K Q:ℝ}
lemma Stage.budget (a:Stage P C H R Y J N K Q Z) (h:Room K Z B):J≤N:=by
 have hk:1≤K:=by linarith [h.ble,h.top]
 exact (qZ46 a.jp.le hk).trans a.tests
end E89.Local
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y:𝕜}
open Spin
variable {P U V:Finset ℂ} {F:SF} {b o:Bool} {x y:ℂ} {z:Cmp} {p:Place F.K}
variable {K:ℝ}
variable {q:ℤ}
namespace Axis
variable (X:Axis P F b)
def shell (p:Place F.K) (x:ℂ):=(val p (X.atPt x)).log
lemma shell_val (hx:1 < val p (X.atPt x)):
  val p (X.atPt x)=WithZero.exp (X.shell p x):=
 (WithZero.exp_log (zero_lt_one.trans hx).ne').symm
lemma outer {s:Seg} (h₁:1 < val p (X.atPt s.1)) (h₂:val p (X.atPt s.2)≤1):
  val p (X.delta s)=val p (X.atPt s.1):=
 (val p).map_sub_eq_of_lt_right (h₂.trans_lt h₁)
lemma outer_mark (hz:z∈all P) (h₁:1 < val p (X.atPt z.1.1))
  (h₂:val p (X.atPt z.1.2)≤1) (h₃:1 < val p (X.atPt z.2.1))
  (h₄:val p (X.atPt z.2.2)≤1):
  X.shell p z.2.1 - X.shell p z.1.1=(val p (X.coeff X (ofPair z))).log:=by
 have he:X.delta z.2=X.coeff X (ofPair z)*X.delta z.1:=
  X.moved (o:=false) X hz
 have hh:=congrArg (val p) he
 rw [map_mul,X.outer h₁ h₂,X.outer h₃ h₄] at hh
 have hn:val p (X.coeff X (ofPair z))≠0:=
  (val p).ne_zero_iff.mpr (X.slope_ne (o:=false) X hz)
 rw [shell,shell,hh,WithZero.log_mul hn (zero_lt_one.trans h₁).ne',add_sub_cancel_right]
set_option maxHeartbeats 1600000 in
lemma constant_outer (hu:U.Nonempty) (hu':∀ x∈U,1 < val p (X.atPt x))
  (hv:X.inside p V) (hc:∀ x∈U,X.shell p x=q):
  ∃ W:Axis P F b,W.Normal p V U∧∀ x∈V,∀ y∈V,W.residue p x=W.residue p y:=by
 obtain ⟨x,hx⟩:=hu
 have hp:=hu' x hx
 have hp':=zero_lt_one.trans hp
 have hn:X.atPt x≠0:=(val p).ne_zero_iff.mp hp'.ne'
 let W:=X.adjust (X.atPt x)⁻¹ 0 (inv_ne_zero hn)
 have hc' (y) (hy:y∈U):val p (X.atPt y)=val p (X.atPt x):=by
  rw [X.shell_val (hu' _ hy),X.shell_val hp,hc _ hx,hc _ hy]
 have h₁ (y) (hy:y∈V):val p (W.atPt y) < 1:=by
  change val p ((X.atPt x)⁻¹*X.atPt y+0) < 1
  rw [add_zero,map_mul,map_inv₀,inv_mul_lt_iff₀ hp',mul_one]
  exact (hv y hy).trans_lt hp
 have h₂ (y) (hy:y∈U):val p (W.atPt y)=1:=by
  change val p ((X.atPt x)⁻¹*X.atPt y+0)=1
  rw [add_zero,map_mul,map_inv₀,hc' _ hy,inv_mul_cancel₀ hp'.ne']
 refine ⟨W,⟨?_,?_⟩,?_⟩
 ·intro y hy
  exact (mem_union.mp hy).elim (fun h=> (h₁ y h).le) (fun h=> (h₂ y h).le)
 ·intro s hs
  obtain ⟨ha,hb⟩:=qZ3.mp hs
  exact ((val p).map_sub_eq_of_lt_left ((h₁ _ ha).trans_eq (h₂ _ hb).symm)).trans (h₂ _ hb)
 ·intro y hy z hz
  exact ((red_zero_iff (h₁ _ hy).le).mpr (h₁ _ hy)).trans
   ((red_zero_iff (h₁ _ hz).le).mpr (h₁ _ hz)).symm
end Axis
end E89.FP
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y u:𝕜} {i:ℕ}
open Spin
variable {P U:Finset ℂ} {F:SF} {b:Bool} {x y:ℂ} {D:Finset Seg} {p:Place F.K}
variable {K Z:ℝ}
namespace Axis
def interior (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):=
 U.filter fun x=> val p (X.atPt x)≤1
lemma inside_interior (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):
  X.inside p (X.interior p U):=fun _ hx=> (qZ2.mp hx).2
lemma outside {X:Axis P F b} (hx:x∈U \ X.interior p U):1 < val p (X.atPt x):=
 lt_of_not_ge fun h=> (qZ24.mp hx).2 (qZ2.mpr ⟨(qZ24.mp hx).1,h⟩)
lemma inside.unit {X:Axis P F b} (h:X.inside p U) {s:Seg}
  (ha:s.1∈U) (hb:s.2∈U) (he:X.residue p s.1≠X.residue p s.2):
  val p (X.delta s)=1:=by
 apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
 exact le_of_not_gt fun hc=> he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)
def radius (X:Axis P F b) (p:Place F.K) (s:Seg):=val p (X.delta s)
set_option maxHeartbeats 1600000 in
lemma scale_to (X:Axis P F b) (p:Place F.K) {s:Seg}
  (hs:0 < X.radius p s):
  ∃ Z:Axis P F b,
   (∀ x,val p (Z.atPt x)≤1 ↔ X.radius p (s.1,x)≤X.radius p s)∧
   ∀ t,val p (Z.delta t) < 1 ↔ X.radius p t < X.radius p s:=by
 have hn:=(val p).ne_zero_iff.mp (show val p (X.delta s)≠0 from hs.ne')
 let u:=(X.delta s)⁻¹
 let Z:=X.adjust u (-(u*X.atPt s.1)) (inv_ne_zero hn)
 refine ⟨Z,?_,?_⟩
 ·intro x
  change val p (u*_+- _)≤1 ↔ _
  rw [← sub_eq_add_neg,← mul_sub,map_mul]
  change (val p (X.delta s)⁻¹*X.radius p (s.1,x)≤1) ↔ _
  rw [map_inv₀,inv_mul_le_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
  rfl
 ·intro t
  change val p ((u*_+_) - (u*_+_)) < 1 ↔ _
  rw [qZ27,← mul_sub,map_mul]
  change (val p (X.delta s)⁻¹*X.radius p t < 1) ↔ _
  rw [map_inv₀,inv_mul_lt_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
  rfl
lemma large_pair {r:ℝ} (X:Axis P F b) (p:Place F.K)
  (hu:U⊆P) (hr:1 < r) (hc:r≤U.card):
  ∃ s∈U ×ˢ U,0 < X.radius p s∧∀ t∈U ×ˢ U,X.radius p t≤X.radius p s:=by
 have hh:1 < U.card:=by exact_mod_cast (hr.trans_le hc)
 obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp hh
 have ht:(x,y)∈U ×ˢ U:=qZ3.mpr ⟨hx,hy⟩
 obtain ⟨s,hs,hmax⟩:=exists_max_image _ (X.radius p) ⟨_,ht⟩
 refine ⟨s,hs,lt_of_lt_of_le ?_ (hmax _ ht),hmax⟩
 exact lt_of_le_of_ne zero_le ((val p).ne_zero_iff.mpr (X.delta_ne
  (qZ14.mpr ⟨hu hx,hu hy,hne⟩:(x,y)∈P.offDiag))).symm
set_option maxHeartbeats 1600000 in
lemma ball {r:ℝ} (X:Axis P F b) (p:Place F.K)
  (hu:U⊆P) (hr:1 < r) (hc:r≤U.card):
  ∃ Z:Axis P F b,r≤(Z.interior p U).card∧
   ∀ i,E89.freq (Z.interior p U) (Z.residue p) i < r:=by
 let good:=fun s=> 0 < X.radius p s∧
  r≤((U.filter fun x=> X.radius p (s.1,x)≤X.radius p s).card:ℝ)
 have hn:((U ×ˢ U).filter good).Nonempty:=by
  obtain ⟨s,hs,hp,hmax⟩:=X.large_pair p hu hr hc
  refine ⟨s,qZ2.mpr ⟨hs,hp,?_⟩⟩
  rw [filter_true_of_mem (fun x hx=> hmax (s.1,x) (qZ3.mpr ⟨(qZ3.mp hs).1,hx⟩))]
  exact hc
 obtain ⟨s,hs,hmin⟩:=exists_min_image _ (X.radius p) hn
 obtain ⟨Z,hz,hz'⟩:=X.scale_to p (qZ2.mp hs).2.1
 refine ⟨Z,?_,?_⟩
 ·simpa only [interior,hz] using (qZ2.mp hs).2.2
 intro i
 by_contra! hh
 let D:=(Z.interior p U).filter fun x=> Z.residue p x=i
 have hd:D⊆Z.interior p U:=qZ4 _ _
 have hd':D⊆U:=hd.trans (qZ4 _ _)
 obtain ⟨t,ht,hp,hmax⟩:=X.large_pair p (hd'.trans hu) hr hh
 obtain ⟨h₁,h₂⟩:=qZ3.mp ht
 have he:good t:=
  ⟨hp,le_trans hh (Nat.cast_le.mpr (qZ6 (show D⊆_ from
   fun x hx=> qZ2.mpr ⟨hd' hx,hmax _ (qZ3.mpr ⟨h₁,hx⟩)⟩)))⟩
 apply (hmin t (qZ2.mpr ⟨product_subset_product hd' hd' ht,he⟩)).not_gt
 apply (hz' t).mp
 exact (red_iff (qZ2.mp (hd h₂)).2 (qZ2.mp (hd h₁)).2).mp
  ((qZ2.mp h₂).2.trans (qZ2.mp h₁).2.symm)
end Axis
end E89.FP
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {p:Seg} {G:Finset Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {J:ℝ} {I:Finset α}
set_option maxHeartbeats 1600000 in
lemma quarter_cut (G:α→ Finset ι) (I:Finset α)
  (hc:∀ i∈I,4*(G i).card≤(I.biUnion G).card):
  ∃ J⊆I,(I.biUnion G).card≤4*(J.biUnion G).card∧
   2*(J.biUnion G).card≤(I.biUnion G).card:=by
 let p:=fun J:Finset α=> (I.biUnion G).card≤4*(J.biUnion G).card
 have hh:(I.powerset.filter p).Nonempty:=
  ⟨I,qZ2.mpr ⟨qZ41.mpr Subset.rfl,by unfold p; omega⟩⟩
 obtain ⟨J,hj,hmin⟩:=exists_min_image _ Finset.card hh
 obtain ⟨hs,hp⟩:=qZ2.mp hj
 have he:=qZ41.mp hs
 refine ⟨J,he,hp,?_⟩
 rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
 ·simp
 have hn:¬p (J.erase i):=fun h=> (card_erase_lt_of_mem hi).not_ge
  (hmin _ (qZ2.mpr ⟨qZ41.mpr ((erase_subset _ _).trans he),h⟩))
 have ht:(J.biUnion G).card≤(G i).card+((J.erase i).biUnion G).card:=by
  simpa only [← biUnion_insert,insert_erase hi] using qZ56 (G i) ((J.erase i).biUnion G)
 unfold p at hn
 have:=hc _ (he hi)
 omega
end E89.Local
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Local
open Motion
variable {T:ℝ} {D E:Finset Seg} {G:Finset Motion} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {J:ℝ} {S:Finset ℂ}
set_option maxHeartbeats 1600000 in
lemma distinct_labels {D E:Finset ι} (f:ι→α)
  (h:∀ i,4*(E.filter (fun x=> f x=i)).card≤E.card):
  ∃ S⊆D,∃ T⊆E,D.card≤2*S.card∧E.card≤4*T.card∧
   ∀ x∈S,∀ y∈T,f x≠f y:=by
 let G:=fun i=> E.filter fun x=> f x=i
 have he:(E.image f).biUnion G=E:=by
  ext x
  exact ⟨fun h=> by obtain ⟨_,_,hx⟩:=mem_biUnion.mp h;exact (qZ2.mp hx).1,
   fun hx=> mem_biUnion.mpr ⟨f x,qZ5 _ hx,qZ2.mpr ⟨hx,rfl⟩⟩⟩
 obtain ⟨J,hj,h₁,h₂⟩:=quarter_cut G (E.image f) (by
  rw [he];exact fun i _=> h i)
 rw [he] at h₁ h₂
 have h₃:J.biUnion G⊆E:=biUnion_subset.mpr fun _ _=> qZ4 _ _
 have ht:∀ x∈J.biUnion G,f x∈J:=by
  intro x hx
  obtain ⟨i,hi,hx⟩:=mem_biUnion.mp hx
  exact (qZ2.mp hx).2.symm ▸ hi
 have hu:∀ y∈E \ J.biUnion G,f y ∉ J:=by
  intro y hy hi
  obtain ⟨hy,hh⟩:=qZ24.mp hy
  exact hh (mem_biUnion.mpr ⟨_,hi,qZ2.mpr ⟨hy,rfl⟩⟩)
 let S:=D.filter fun x=> f x∈J
 have hs:S⊆D:=qZ4 _ _
 have hd:=qZ18 hs
 have hv:=qZ18 h₃
 by_cases hl:D.card≤2*S.card
 ·exact ⟨S,hs,_,qZ26,hl,by omega,fun _ hx _ hy he=>
   hu _ hy (he ▸ (qZ2.mp hx).2)⟩
 exact ⟨D \ S,qZ26,_,h₃,by omega,h₁,fun _ hx _ hy he=>
  (qZ24.mp hx).2 (qZ2.mpr ⟨(qZ24.mp hx).1,he.symm ▸ ht _ hy⟩)⟩
end E89.Local
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace E89.FP
open E89.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x:𝕜}
open Spin
variable {P U:Finset ℂ} {F:SF} {b o:Bool} {x:ℂ} {z:Cmp} {p:Place F.K}
variable {K:ℝ}
abbrev Pair (P:Finset ℂ) (F:SF):=(b:Bool)→Axis P F b
namespace Pair
variable (X:Pair P F)
def product (p:Place F.K) (s:Seg):=
 val p ((X false).delta s)*val p ((X true).delta s)
lemma both (p:Place F.K) (b:Bool) (s:Seg):
  product X p s=val p ((X b).delta s)*val p ((X (!b)).delta s):=by
 cases b
 ·rfl
 ·exact mul_comm _ _
lemma product_eq (p:Place F.K) (hz:z∈all P):
  product X p z.1=product X p z.2:=by
 have hp:(X false).coeff (X false) (ofPair z)*(X true).coeff (X true) (ofPair z)=1:=by
  apply Subtype.ext
  have hh:=(X false).prod_slope (o:=false) (X false) (X true) (X true)
   (unit_move _ hz) (freq_two _ hz)
  have hr (b):=div_self (X b).nz
  exact hh.trans (by rw [hr,hr,one_mul];rfl)
 have hs (b):(X b).delta z.2=(X b).coeff (X b) (ofPair z)*(X b).delta z.1:=
  (X b).moved (o:=false) (X b) hz
 unfold product
 rw [← map_mul,← map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]
def common (p:Place F.K) (S:Finset ℂ):=
 S.filter fun x=> ∀ b,val p ((X b).atPt x)≤1
def bad (p:Place F.K) (S:Finset ℂ):=S \ common X p S
variable {X}
lemma common_iff:x∈common X p U ↔ x∈U∧∀ b,val p ((X b).atPt x)≤1:=
 qZ2
lemma bad_iff:x∈bad X p U ↔ x∈U∧∃ b,1 < val p ((X b).atPt x):=by
 simp only [bad,qZ24,common_iff,not_and,not_forall,not_le]
 exact ⟨fun h=> ⟨h.1,h.2 h.1⟩,fun h=> ⟨h.1,fun _=> h.2⟩⟩
lemma within (h:U⊆common X p P) (b:Bool):(X b).inside p U:=
 fun _ hx=> (common_iff.mp (h hx)).2 b
lemma bound (h:U⊆common X p P) (b:Bool) {s:Seg}
  (hs:s∈U ×ˢ U):val p ((X b).delta s)≤1:=
 (Valuation.map_sub _ _ _).trans (max_le
  (within h b _ (qZ3.mp hs).2) (within h b _ (qZ3.mp hs).1))
lemma product_le {s:Seg} (hs:s∈common X p P ×ˢ common X p P):
  product X p s≤1:=
 mul_le_one₀ (bound Subset.rfl _ hs) zero_le (bound Subset.rfl _ hs)
lemma is_unit (b:Bool) (hz:z∈all P) (hu:z.2∈common X p P ×ˢ common X p P)
  (hs:product X p z.1=1):val p ((X b).delta z.2)=1:=by
 have h:=bound Subset.rfl b hu
 have ht:=bound Subset.rfl (!b) hu
 rw [product_eq X p hz,both X p b] at hs
 exact le_antisymm h (hs.ge.trans (qZ60 zero_le ht))
end Pair
end E89.FP
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Symmetry
open Spatial
abbrev Space {ι:Type*} (F:ι→Type*):=∀ i,F i
end E89.Symmetry
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Symmetry
open Spatial
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)]
lemma prime_pos (F:Type*) [Field F] [Fintype F]:0 < (ringChar F:ℝ):=
 Nat.cast_pos.mpr (CharP.prime_ringChar _).pos
end E89.Symmetry
end
end
section
section
open Finset Real
open scoped Classical Pointwise
namespace E89.Symmetry
open Spatial
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {i:ι}
variable {I:Finset ι}
def moduli (F:ι→Type*) [∀ i,Field (F i)] (I:Finset ι):ℝ:=
 ∏ i∈I,(ringChar (F i):ℝ)
end E89.Symmetry
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {E D A B:Finset ℂ} {g h:Motion} {G:Finset Motion} {o:Bool}
def hit (o:Bool) (A B:Finset ℂ) (g:Motion):=
 A.filter fun x=> send o g x∈B
def num (o:Bool) (A B:Finset ℂ) (g:Motion):ℝ:=(hit o A B g).card
lemma num_self (o:Bool) (A:Finset ℂ) (g:Motion):
  num o A A g=Spatial.mass o A g:=rfl
lemma num_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0≤num o A B g:=Nat.cast_nonneg _
lemma num_mono (ha:A⊆D) (hb:B⊆E) (o:Bool) (g:Motion):
  num o A B g≤num o D E g:=
 Nat.cast_le.mpr (qZ6 fun _ h=> qZ2.mpr
  ⟨ha (qZ2.mp h).1,hb (qZ2.mp h).2⟩)
lemma num_pop (o:Bool) (A B:Finset ℂ) (g:Motion):
  num o A B g=pop (A.image (twist o) ×ˢ B) g:=by
 apply congrArg Nat.cast
 refine card_bij (fun x _=> (twist o x,send o g x)) ?_ ?_ ?_
 ·intro x hx
  exact mem_matchesOf.mpr ⟨qZ3.mpr
   ⟨qZ5 _ (qZ2.mp hx).1,(qZ2.mp hx).2⟩,rfl⟩
 ·exact fun _ _ _ _ he=> (twist_iso o).injective (Prod.mk.inj he).1
 ·rintro ⟨a,b⟩ hab
  obtain ⟨h,h'⟩:=mem_matchesOf.mp hab
  obtain ⟨ha,hb⟩:=qZ3.mp h
  obtain ⟨x,hx,ha⟩:=qZ7.mp ha
  change twist o x=a at ha
  change g.act a=b at h'
  subst a b
  exact ⟨x,qZ2.mpr ⟨hx,hb⟩,rfl⟩
def back (o:Bool) (g:Motion):Motion:=
 ⟨twist o g.u⁻¹,twist o (-g.u⁻¹*g.v)⟩
lemma back_unit (o:Bool) (hg:‖g.u‖=1):‖(back o g).u‖=1:=by
 simp [back,hg]
lemma back_send (o:Bool) (g:Motion) (x:ℂ):
  send o (back o g) x=Spatial.inverse o g x:=by
 cases o <;> simp [back,Spatial.inverse,send,twist,act] <;> ring
lemma back_left (o:Bool) (hg:‖g.u‖=1) (x:ℂ):send o (back o g) (send o g x)=x:=by
 rw [back_send,Spatial.undo o hg]
lemma back_right (o:Bool) (hg:‖g.u‖=1) (x:ℂ):send o g (send o (back o g) x)=x:=by
 have he:g.u≠0:=norm_ne_zero_iff.mp (by rw [hg]; norm_num)
 rw [back_send]
 simp [Spatial.inverse,send,act,he]
lemma back_inj (o:Bool) (hu:∀ g∈G,‖g.u‖=1):Set.InjOn (back o) ↑G:=by
 intro g hg h hh he
 have he' (x):send o h x=send o g x:=by
  have h₁:=back_left o (hu g hg) x
  rw [he] at h₁
  exact (congrArg (send o h) h₁.symm).trans (back_right _ (hu h hh) _)
 have hv:=he' 0
 have hw:=he' 1
 have hs:twist o 0=0∧twist o 1=1:=by cases o <;> simp [twist]
 simp [send,act,hs] at hv hw
 have he₁:g.u=h.u:=by linear_combination hv - hw
 cases g; cases h; congr; exact hv.symm
lemma back_num (o:Bool) (A B:Finset ℂ) (hg:‖g.u‖=1):
  num o A B (back o g)=num o B A g:=by
 apply congrArg Nat.cast
 apply card_bij' (fun x _=> send o (back o g) x) (fun x _=> send o g x)
 ·intro x hx
  exact qZ2.mpr ⟨(qZ2.mp hx).2,by rw [back_right _ hg]; exact (qZ2.mp hx).1⟩
 ·intro x hx
  exact qZ2.mpr ⟨(qZ2.mp hx).2,by rw [back_left _ hg]; exact (qZ2.mp hx).1⟩
 ·exact fun _ _=> back_right _ hg _
 ·exact fun _ _=> back_left _ hg _
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U:Finset ℂ} {g:Motion} {G:Finset Motion} {o:Bool} {C Z w H:ℝ}
structure Board (P U:Finset ℂ) (C Z w H:ℝ) (o:Bool) (G:Finset Motion):Prop where
 sparse:SparseCount C
 one:1≤C
 base:1024≤Z
 far:Z^1024≤w
 room:w^80≤(P.card:ℝ)
 start:w^40≤ H
 sub:U⊆P
 unit:∀ g∈G,‖g.u‖=1
 lo:∀ g∈G,H≤num o U U g
 hi:∀ g∈G,num o U U g≤P.card/w^40
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma cp:0 < C:=zero_lt_one.trans_le v.one
lemma zp:0 < Z:=by linarith [v.base]
lemma z1:1≤Z:=by linarith [v.base]
lemma zw:Z≤w:=(qZ30 v.z1 (by decide)).trans v.far
lemma wp:0 < w:=v.zp.trans_le v.zw
lemma w1:1≤w:=v.z1.trans v.zw
lemma n1:1≤(P.card:ℝ):=(qZ37 v.w1).trans v.room
lemma np:0 < (P.card:ℝ):=zero_lt_one.trans_le v.n1
lemma lpos:0 < L P.card:=lt_of_lt_of_le (by norm_num) (log_scale v.n1)
lemma hp:0 < H:=(pow_pos v.wp _).trans_le v.start
lemma scale_pos:0 < Local.scale P C:=by
 have:=v.cp; have:=v.lpos; have:=v.np
 unfold Local.scale; positivity
lemma reverse:Board P U C Z w H o (G.image (back o)):=by
 refine ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,?_,?_,?_⟩
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=qZ7.mp hg
  exact back_unit _ (v.unit _ hu)
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=qZ7.mp hg
  rw [back_num _ _ _ (v.unit _ hu)]
  exact v.lo _ hu
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=qZ7.mp hg
  rw [back_num _ _ _ (v.unit _ hu)]
  exact v.hi _ hu
lemma pool_log:L (pool o P).card≤2*L P.card:=by
 have hh:(P.card:ℝ)≤(pool o P).card:=Nat.cast_le.mpr (qZ6 qZ39)
 have hl:=v.n1
 have he:((pool o P).card:ℝ)≤2*P.card:=by exact_mod_cast pool_size o P
 unfold L
 rw [two_mul (log _),← log_mul (by positivity) (by positivity)]
 exact log_le_log (by linarith) (by nlinarith)
lemma band_log:1+log (P.card/w^40) - log (w^40)≤4*L P.card:=by
 have hn:=v.np
 have hw:=v.wp
 have hw':=qZ37 v.w1 (n:=40)
 have hh:P.card/w^40≤2*(P.card:ℝ):=
  (div_le_self hn.le hw').trans (by linarith)
 have ht:=log_le_log (by positivity) hh
 change log _≤L P.card at ht
 linarith [log_nonneg hw',log_scale v.n1]
lemma band_ok:2≤w^40∧w^40≤P.card/w^40:=by
 have hw:=v.wp
 exact ⟨(show 2≤w by linarith [v.base,v.zw]).trans (qZ30 v.w1 (by decide)),
  (qZ25 (by positivity)).mpr (by rw [← pow_add]; exact v.room)⟩
end Board
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U:Finset ℂ} {g:Motion} {G:Finset Motion} {o:Bool} {C Z w H M:ℝ}
namespace Board
variable (v:Board P U C Z w H o G)
include v
set_option maxHeartbeats 1600000 in
lemma incidence {J:Finset Seg} (hJ:J⊆pool o P ×ˢ pool o P)
  (hm:0 < M) (hm':M≤w^40) (hj:(J.card:ℝ)≤(P.card/M)^2)
  (hg:∀ g∈G,w^40≤ pop J g∧pop J g≤P.card/w^40):
  ∑ g∈G,pop J g^2≤(128*C*L P.card*(P.card/M))*J.card:=by
 obtain ⟨hw,hk⟩:=v.band_ok
 have hb:=(v.sparse.band v.cp.le hJ v.unit hw hk hg).1
 have hc:=v.cp
 have hn:=v.np
 have hp:=v.wp
 have hl:=v.lpos
 have h₁:P.card/w^40≤P.card/M:=qZ36 hn.le hm hm'
 have h₂:(pool o P).card/w^40≤2*(P.card/M):=by
  rw [← qZ11]
  exact div_le_div₀ (by positivity) (by exact_mod_cast pool_size o P) hm hm'
 have h₃:√(J.card:ℝ)≤P.card/M:=sqrt_le_iff.mpr ⟨by positivity,hj⟩
 have h₄:P.card/w^40+(pool o P).card/w^40+√(J.card:ℝ)≤4*(P.card/M):=by
  linarith
 apply hb.trans
 calc
  _≤8*(C*(P.card/w^40+(pool o P).card/w^40+√(J.card:ℝ))*J.card)*
    (4*L P.card):=qZ1 v.band_log (by positivity)
  _≤8*(C*(4*(P.card/M))*J.card)*(4*L P.card):=by gcongr
  _=_:=by ring
lemma energy:∑ g∈G,num o U U g^2≤128*Local.scale P C:=by
 let J:=U.image (twist o) ×ˢ U
 have hJ:J⊆pool o P ×ˢ pool o P:=
  product_subset_product (Spatial.pool_sub _ v.sub) (v.sub.trans qZ39)
 have hh:(J.card:ℝ)≤(P.card:ℝ)^2:=by
  unfold J
  rw [qZ15,qZ13 _ (twist_iso o).injective,Nat.cast_mul,sq]
  have he:(U.card:ℝ)≤P.card:=Nat.cast_le.mpr (qZ6 v.sub)
  gcongr
 have hb:=v.incidence hJ (by norm_num:(0:ℝ) < 1) (qZ37 v.w1)
  (by rwa [div_one]) (fun g hg=> by
   unfold J
   rw [← num_pop]
   exact ⟨v.start.trans (v.lo _ hg),v.hi _ hg⟩)
 simp_rw [num_pop]
 apply hb.trans
 have hc:=v.cp; have hl:=v.lpos
 rw [div_one]
 exact le_trans (qZ1 hh (by positivity))
  (le_of_eq (by unfold Local.scale; ring))
lemma singletons:(∑ g∈G,num o U U g)*H≤128*Local.scale P C:=by
 rw [sum_mul]
 refine le_trans (qZ12 ?_) v.energy
 exact fun g hg=> by rw [sq]; exact qZ1 (v.lo g hg) (num_nn ..)
end Board
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {A:Finset ℂ} {h:Motion}
lemma sum_cover {α β:Type*} {A:Finset α} {I:Finset β} (q:α→β→Prop)
  {p:α→ℝ} (hp:∀ a,0≤ p a) (h:∀ a∈A,∃ i∈I,q a i):
  ∑ a∈A,p a≤∑ i∈I,∑ a∈A.filter (fun a=> q a i),p a:=by
 simp only [sum_filter]
 rw [sum_comm]
 refine qZ12 fun a ha=> ?_
 obtain ⟨i,hi,he⟩:=h _ ha
 refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x=> if q a x then p a else 0) ?_ hi)
 exact fun _ _=> by split <;> simp [hp]
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U:Finset ℂ} {g:Motion} {G:Finset Motion} {o:Bool} {C Z w H:ℝ}
namespace Board
variable (v:Board P U C Z w H o G)
include v
omit v in
lemma weight_cs {a b:Motion→ℝ} {u t:ℝ} (ha:∑ g∈G,a g^2≤u)
  (hb:∑ g∈G,b g^2≤t):
  (∑ g∈G,a g*b g)^2≤u*t:=
 (qZ58 G a b).trans (qZ28 ha hb (qZ53 fun _ _=> qZ32 _)
  ((qZ53 fun _ _=> qZ32 _).trans ha))
end Board
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U A B:Finset ℂ} {g h:Motion} {G:Finset Motion} {o:Bool} {C Z w H:ℝ}
def rep (o:Bool) (A B:Finset ℂ) (g:Motion):ℝ:=
 if 2≤num o A B g then num o A B g else 0
lemma rep_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0≤rep o A B g:=by
 unfold rep; split
 ·exact num_nn ..
 ·exact le_rfl
lemma num_le_rep (o:Bool) (A B:Finset ℂ) (g:Motion):
  num o A B g≤rep o A B g+2:=by
 unfold rep; split <;> linarith
def due (o:Bool) (A B:Finset ℂ) (g:Motion):=
 charge (A.image (twist o)) B g
lemma due_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0≤ due o A B g:=charge_nonneg ..
lemma due_eq (o:Bool) (A B:Finset ℂ) (g:Motion):
  rep o A B g^2=due o A B g*√((A.card:ℝ)*B.card):=by
 rw [due,charge,← num_pop,qZ13 _ (twist_iso _).injective,rep]
 split_ifs with h
 ·have ha:A.Nonempty:=by
   by_contra! ha
   norm_num [ha,num,hit] at h
  have hb:B.Nonempty:=by
   by_contra! hb
   norm_num [hb,num,hit] at h
  have ha':=card_pos.mpr ha
  have hb':=card_pos.mpr hb
  exact (div_mul_cancel₀ _ (by positivity)).symm
 ·simp
lemma Board.due_total (v:Board P U C Z w H o G) (ha:A⊆U) (hb:B⊆U):
  ∑ g∈G,due o A B g≤64*C*L P.card*(A.card*B.card):=by
 have hh:=v.sparse.charge_le v.cp.le (Spatial.pool_sub o (ha.trans v.sub))
  ((hb.trans v.sub).trans qZ39) v.unit
 rw [qZ13 _ (twist_iso o).injective] at hh
 have hc:=v.cp
 refine hh.trans ?_
 calc
  _≤32*C*(2*L P.card)*((A.card:ℝ)*B.card):=by gcongr; exact v.pool_log
  _=_:=by ring
lemma Board.rep_total (v:Board P U C Z w H o G) (ha:A⊆U) (hb:B⊆U):
  ∑ g∈G,rep o A B g^2≤
   64*C*L P.card*(A.card*B.card)*√((A.card:ℝ)*B.card):=by
 simp_rw [due_eq,← sum_mul]
 exact qZ0 (v.due_total ha hb) (sqrt_nonneg _)
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {E D A B:Finset ℂ} {g h:Motion} {o:Bool}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {x y:ℂ} {a:α} {b:β}
def bin (A:Finset ℂ) (X:ℂ→α) (a:α):=A.filter fun x=> X x=a
def Forced (o:Bool) (A B:Finset ℂ) (g:Motion) (Y:ℂ→β):=
 ∃ b,∀ x∈hit o A B g,Y (send o g x)=b
lemma bin_sub (A:Finset ℂ) (X:ℂ→α) (a:α):bin A X a⊆A:=qZ4 _ _
lemma mem_bin:x∈bin A X a ↔ x∈A∧X x=a:=qZ2
lemma bin_sum (A:Finset ℂ) (X:ℂ→α):
  ∑ a∈A.image X,((bin A X a).card:ℝ)=A.card:=by
 exact freq_sum (fun x h=> qZ5 X h)
lemma rep_restrict (hA:D⊆A) (hB:E⊆B)
  (hh:∀ x∈hit o A B g,x∈D∧send o g x∈E):
  rep o A B g=rep o D E g:=by
 have he:hit o A B g=hit o D E g:=by
  apply Subset.antisymm
  ·exact fun _ h=> qZ2.mpr (hh _ h)
  ·exact fun _ h=> qZ2.mpr ⟨hA (qZ2.mp h).1,hB (qZ2.mp h).2⟩
 simp only [rep,num,he]
 rfl
lemma Forced.rep_sum (h:Forced o A B g Y):
  rep o A B g^2≤∑ b∈B.image Y,rep o A (bin B Y b) g^2:=by
 by_cases he:(hit o A B g).Nonempty
 ·obtain ⟨b,hb⟩:=h
  obtain ⟨x,hx⟩:=he
  have hm:b∈B.image Y:=qZ7.mpr ⟨_,(qZ2.mp hx).2,hb _ hx⟩
  rw [rep_restrict (D:=A) Subset.rfl (bin_sub B Y b) (fun y hy=>
   ⟨(qZ2.mp hy).1,mem_bin.mpr ⟨(qZ2.mp hy).2,hb y hy⟩⟩)]
  exact single_le_sum (f:=fun b=> rep o A (bin B Y b) g^2) (fun _ _=> qZ32 _) hm
 ·have hn:rep o A B g=0:=by simp [rep,num,qZ63.mp he]
  rw [hn,zero_pow (by decide)]
  exact qZ53 fun _ _=> qZ32 _
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:Motion} {G:Finset Motion} {o:Bool} {C Z w H M:ℝ}
variable {β:Type*} [DecidableEq β] {Y:ℂ→β} {b:β}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma size (h:E⊆U):(E.card:ℝ)≤P.card:=
 Nat.cast_le.mpr (qZ6 (h.trans v.sub))
lemma one_target (ha:A⊆U) (he:E⊆U) (hg:∀ g∈G,Forced o A E g Y)
  (_hm:0≤M)
  (hs:∑ b∈E.image Y,(bin E Y b).card*√((A.card:ℝ)*(bin E Y b).card)≤P.card*M):
  ∑ g∈G,rep o A E g^2≤64*C*L P.card*A.card*P.card*M:=by
 have hc:=v.cp; have hl:=v.lpos
 refine le_trans (qZ12 (fun g h=> (hg _ h).rep_sum)) ?_
 rw [sum_comm]
 refine (qZ12 (fun b _=> v.rep_total ha ((bin_sub E Y b).trans he))).trans ?_
 have hh:=qZ1 hs
  (by positivity:0≤64*C*L P.card*(A.card:ℝ))
 rw [mul_sum] at hh
 rw [qZ23 _ (P.card:ℝ) M]
 refine le_trans ?_ hh
 exact qZ12 fun _ _=> le_of_eq (by ring)
lemma forced_simple (ha:A⊆U) (he:E⊆U) (hg:∀ g∈G,Forced o A E g Y)
  (_hm:0≤M) (hs:∀ b,((bin E Y b).card:ℝ)≤M):
  ∑ g∈G,rep o A E g^2≤64*C*L P.card*A.card*P.card*√(A.card*M):=by
 refine v.one_target ha he hg (sqrt_nonneg _) ?_
 refine le_trans ?_ (qZ0 (v.size he) (sqrt_nonneg _))
 rw [← bin_sum E Y,sum_mul]
 exact qZ12 fun b _=> qZ1
  (sqrt_le_sqrt (qZ1 (hs _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
end Board
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U:Finset ℂ} {h:Motion} {G:Finset Motion} {o:Bool} {C Z w H M:ℝ}
def pay (P:Finset ℂ) (C:ℝ) (m:ℝ):=C*L P.card*(P.card:ℝ)^2*m
lemma pay_id (P:Finset ℂ) (C:ℝ):pay P C P.card=Local.scale P C:=by
 unfold pay Local.scale; ring
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma pay_nn (h:0≤M):0≤ pay P C M:=by
 have:=v.cp; have:=v.lpos
 unfold pay; positivity
end Board
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {g h:Motion} {G:Finset Motion} {o:Bool} {C Z w H:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {x:ℂ} {a:α} {b:β}
def tax (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:Motion):=
 ∑ a∈A.image X,∑ b∈E.image Y,due o (bin A X a) (bin E Y b) g
lemma tax_nonneg (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:Motion):
  0≤tax o A E X Y g:=
 qZ53 fun _ _=> qZ53 fun _ _=> due_nn ..
lemma due_sum (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:Motion)
  (σ:α→β):
  ∑ a∈A.image X,due o (bin A X a) (bin E Y (σ a)) g≤tax o A E X Y g:=by
 refine qZ12 fun a _=> ?_
 by_cases h:σ a∈E.image Y
 ·exact single_le_sum (f:=fun b=> due o (bin A X a) (bin E Y b) g)
   (fun _ _=> due_nn ..) h
 ·have hh:bin E Y (σ a)=∅:=by
   refine qZ62.mpr fun x hx=> ?_
   exact h (qZ7.mpr ⟨x,(mem_bin.mp hx).1,(mem_bin.mp hx).2⟩)
  have he (D:Finset ℂ):due o D ∅ g=0:=by simp [due,charge]
  rw [hh,he]
  exact qZ53 fun _ _=> due_nn ..
lemma Board.tax_bound (v:Board P U C Z w H o G) (ha:A⊆U) (he:E⊆U)
  (X:ℂ→α) (Y:ℂ→β):
  (∑ g∈G,tax o A E X Y g)≤64*C*L P.card*(P.card:ℝ)^2:=by
 unfold tax
 rw [sum_comm]
 have hc:=v.cp; have hl:=v.lpos
 calc
  _≤∑ a∈A.image X,∑ b∈E.image Y,
    64*C*L P.card*((bin A X a).card*(bin E Y b).card):=by
   refine qZ12 fun a _=> ?_
   rw [sum_comm]
   exact qZ12 fun b _=> v.due_total ((bin_sub _ _ _).trans ha) ((bin_sub _ _ _).trans he)
  _=64*C*L P.card*((A.card:ℝ)*E.card):=by
   simp_rw [← mul_sum,bin_sum]
   rw [← sum_mul,bin_sum]
  _≤_:=by
   rw [sq]
   exact qZ1 (qZ28 (v.size ha) (v.size he)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
def Aligns (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β)
  (g:Motion) (σ:α→β):=
 ∀ x∈hit o A E g,Y (send o g x)=σ (X x)
variable {σ:α→β}
lemma Aligns.sum (h:Aligns o A E X Y g σ):
  (∑ a∈A.image X,num o (bin A X a) (bin E Y (σ a)) g)=num o A E g:=by
 have hh:(hit o A E g).image X⊆A.image X:=qZ33 _ (qZ4 _ _)
 have he (a):hit o (bin A X a) (bin E Y (σ a)) g=
   (hit o A E g).filter fun x=> X x=a:=by
  ext x
  simp only [hit,qZ2,mem_bin]
  exact ⟨fun h=> ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
   fun ⟨he,hx⟩=> ⟨⟨he.1,hx⟩,he.2,(h _ (qZ2.mpr he)).trans (congrArg _ hx)⟩⟩
 simp only [num,he]
 exact freq_sum (fun _ h=> hh (qZ5 _ h))
def area (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (σ:α→β):=
 ∑ a∈A.image X,√((bin A X a).card*(bin E Y (σ a)).card:ℝ)
set_option maxHeartbeats 1600000 in
lemma Aligns.sqrt (h:Aligns o A E X Y g σ):
  num o A E g≤2*(A.image X).card+√(tax o A E X Y g*area A E X Y σ):=by
 let p:=fun a=> due o (bin A X a) (bin E Y (σ a)) g
 let q:=fun a=> √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
 have hp (a):0≤ p a:=due_nn ..
 have hq (a):0≤q a:=sqrt_nonneg _
 have hb (a):num o (bin A X a) (bin E Y (σ a)) g≤2+√(p a)*√(q a):=by
  rw [← Real.sqrt_mul (hp a)]
  rw [show p a*q a=_ from (due_eq _ _ _ _).symm,sqrt_sq (rep_nn ..),add_comm]
  exact num_le_rep ..
 rw [← h.sum]
 refine (qZ12 (fun a _=> hb a)).trans ?_
 rw [qZ45,qZ29,nsmul_eq_mul,mul_comm _ (2:ℝ)]
 apply qZ44 le_rfl
 apply Real.le_sqrt_of_sq_le
 have hh:=qZ58 (A.image X) (fun a=> √(p a)) (fun a=> √(q a))
 simp only [sq_sqrt (hp _),sq_sqrt (hq _)] at hh
 exact hh.trans (qZ0 (due_sum o A E X Y g σ) (qZ53 fun _ _=> hq _))
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {U:Finset ℂ} {g:Motion} {o:Bool}
def Movable (o:Bool) (U:Finset ℂ) (g:Motion):=
 ‖g.u‖=1∧2≤num o U U g
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E:Finset ℂ} {g h:Motion} {o:Bool}
open FP E89.Lattice
variable {F:SF} {p:Place F.K} {T:Pair P F} {b:Bool} {x y:ℂ}
lemma hit_sub (he:E⊆U) (hx:x∈hit o E E g):x∈hit o U U g:=
 qZ2.mpr ⟨he (qZ2.mp hx).1,he (qZ2.mp hx).2⟩
lemma Movable.freq (h:Movable o U g) (hu:U⊆P):2≤Spin.freq o P g:=by
 have hh:=h.2.trans (num_mono hu hu o g)
 rw [num_self,Spatial.mass] at hh
 exact_mod_cast hh
def mult (T:Pair P F) (o:Bool) (g:Motion) (b:Bool):F.K:=
 (T b).slope (T (side o b)) g
def tilt (T:Pair P F) (p:Place F.K) (o:Bool) (g:Motion) (b:Bool):=
 val p (mult T o g b)
def Straight (T:Pair P F) (p:Place F.K) (o:Bool) (g:Motion):=
 ∀ b,tilt T p o g b=1
lemma mult_pair (T:Pair P F) (h:Movable o U g) (hu:U⊆P) (b:Bool):
  mult T o g b*mult T o g (!b)=1:=by
 apply Subtype.ext
 rw [show (↑(1:F.K):ℂ)=1 from rfl]
 unfold mult
 rw [Axis.prod_slope _ _ _ _ h.1 (h.freq hu)]
 have h0:=(T false).nz; have h1:=(T true).nz
 cases o <;> cases b
 ·change (T false).ratio/(T false).ratio*((T true).ratio/(T true).ratio)=1
  field_simp
 ·change (T true).ratio/(T true).ratio*((T false).ratio/(T false).ratio)=1
  field_simp
 ·change (T true).ratio/(T false).ratio*((T false).ratio/(T true).ratio)=1
  field_simp
 ·change (T false).ratio/(T true).ratio*((T true).ratio/(T false).ratio)=1
  field_simp
lemma tilt_pair (T:Pair P F) (p:Place F.K) (h:Movable o U g) (hu:U⊆P) (b:Bool):
  tilt T p o g b*tilt T p o g (!b)=1:=by
 unfold tilt
 rw [← map_mul,mult_pair T h hu,map_one]
lemma tilt_scale (T:Pair P F) (p:Place F.K) (h:Movable o U g) (hu:U⊆P) (b:Bool)
  (hx:x∈hit o U U g) (hy:y∈hit o U U g):
  val p ((T (side o b)).atPt (send o g x) - (T (side o b)).atPt (send o g y))=
   tilt T p o g b*val p ((T b).atPt x - (T b).atPt y):=by
 rw [Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy),map_mul]
 rfl
lemma tilt_cases (h:Movable o U g) (hu:U⊆P) (ht:¬ Straight T p o g):
  ∃ b,1 < tilt T p o g b∧tilt T p o g (!b) < 1:=by
 unfold Straight at ht
 push Not at ht
 obtain ⟨b,hb⟩:=ht
 have he:=tilt_pair T p h hu b
 rcases lt_or_gt_of_ne hb with hl|hl
 ·refine ⟨!b,?_,by simpa using hl⟩
  by_contra! h'
  have:=mul_le_mul_right h' (tilt T p o g b)
  rw [he,mul_one] at this
  exact hl.not_ge this
 ·refine ⟨b,hl,?_⟩
  by_contra! h'
  have:=mul_le_mul_right h' (tilt T p o g b)
  rw [he,mul_one] at this
  exact hl.not_ge this
lemma red_diff {a c:F.K} (ha:val p a≤1) (hc:val p c≤1):
  red p (a-c)=red p a - red p c:=by
 rw [eq_sub_iff_add_eq,← red_add ((val p).map_sub_le ha hc) hc,sub_add_cancel]
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P:Finset ℂ}
open FP E89.Lattice
variable {F:SF} {x:ℂ}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {c:ι→Bool}
abbrev Fields (ps:ι→Place F.K):=fun i=> Res (ps i)
def vec (axes:ι→Pair P F) (ps:ι→Place F.K) (c:ι→Bool) (x:ℂ):
  Space (Fields ps):=fun i=> (axes i (c i)).residue (ps i) x
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
open FP E89.Lattice
variable {F:SF}
variable {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {J K:Finset ι} {i:ι}
def prodP (ps:ι→Place F.K) (J:Finset ι):ℝ:=∏ j∈J,(prime (ps j):ℝ)
lemma prodP_restrict (K:Finset J):
  prodP ps (K.image Subtype.val)=moduli (Fields (fun i:J=> ps i)) K:=by
 unfold prodP
 rw [prod_image Subtype.val_injective.injOn]
 rfl
lemma prodP_all (ps:ι→Place F.K) (J:Finset ι):
  prodP ps J=moduli (Fields (fun i:J=> ps i)) univ:=by
 have:=prodP_restrict (ps:=ps) (univ:Finset J)
 rw [← attach_eq_univ,attach_image_val] at this
 exact this
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
open FP E89.Lattice
variable {F:SF}
variable {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {J K:Finset ι}
lemma prime_product_pos (ps:ι→Place F.K) (J:Finset ι):
  0 < prodP ps J:=by
 unfold prodP
 apply prod_pos
 intro j _
 let _:=Fintype.ofFinite (Res (ps j))
 exact Symmetry.prime_pos _
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
variable {d N W X:ℝ} {m p k:ℕ} {S:Finset ℕ}
variable {ι:Type*} [DecidableEq ι] {I J:Finset ι} {f:ι→ℕ} {w:ι→ℝ}
def frIx (I:Finset ι) (f:ι→ℕ) (J:Finset ι):=
 I.filter fun i=> f i ∉ J.image f
lemma increment (h:J⊆I) (hi:Set.InjOn f ↑J) {i:ι}
  (h':i∈frIx I f J):
  insert i J⊆I∧Set.InjOn f ↑(insert i J)∧i ∉ J:=by
 obtain ⟨hi',hn⟩:=qZ2.mp h'
 have he:i ∉ J:=fun hh=> hn (qZ5 f hh)
 refine ⟨insert_subset hi' h,?_,he⟩
 rw [coe_insert,Set.injOn_insert he]
 exact ⟨hi,by rw [← coe_image]; exact hn⟩
set_option maxHeartbeats 1600000 in
lemma grow_bound (g:Finset ι→ℝ) (hK:0≤X) (hN:0≤N)
  (hw:∀ i∈I,0≤w i) (hs:∑ i∈I,w i≤W)
  (hb:∀ J⊆I,Set.InjOn f ↑J→J.card=m→ g J≤N*∏ j∈J,w j)
  (hg:∀ J⊆I,Set.InjOn f ↑J→J.card < m→
   g J*X≤∑ i∈frIx I f J,g (insert i J))
  (hj:J⊆I) (hi:Set.InjOn f ↑J) (hk:J.card+k=m):
  g J*X^k≤(N*∏ j∈J,w j)*W^k:=by
 have hW:=(qZ53 hw).trans hs
 induction k generalizing J with
 | zero=>
  simp only [Nat.add_zero] at hk
  simpa only [pow_zero,mul_one] using hb J hj hi hk
 | succ k ih=>
  have hn:=prod_nonneg fun i (h:i∈J)=> hw i (hj h)
  have h₀:=hg J hj hi (by omega)
  rw [pow_succ',← qZ23]
  refine (qZ0 h₀ (pow_nonneg hK k)).trans ?_
  rw [sum_mul]
  have h₁ (i) (h:i∈frIx I f J):
    g (insert i J)*X^k≤N*(∏ j∈J,w j)*W^k*w i:=by
   obtain ⟨h1,h2,h3⟩:=increment hj hi h
   refine (ih h1 h2 (by rw [card_insert_of_notMem h3]; omega)).trans_eq ?_
   rw [prod_insert h3]; ring
  refine (qZ12 h₁).trans ?_
  rw [← mul_sum,pow_succ,← qZ23]
  exact qZ1 ((qZ19 (qZ4 _ _)
   (fun i h _=> hw i h)).trans hs) (by positivity)
def Mlyz (I:Finset ι) (f:ι→ℕ) (d:ℝ):=
 ∀ p,((I.filter fun i=> f i=p).card:ℝ)≤ d
lemma Mlyz.count (h:Mlyz I f d) (S:Finset ℕ):
  ((I.filter fun i=> f i∈S).card:ℝ)≤S.card*d:=by
 rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← qZ29]
 exact qZ12 fun p _=> h p
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
variable {d N W X:ℝ} {m:ℕ}
variable {ι α:Type*} [DecidableEq ι] {I J:Finset ι} {A:Finset α} {f:ι→ℕ} {w:ι→ℝ} {q:α→ι→Prop}
def part (A:Finset α) (q:α→ι→Prop) (J:Finset ι):=
 A.filter fun x=> ∀ i∈J,q x i
lemma left_over (hd:0≤ d) (hm:Mlyz I f d) (hj:J.card < m)
  (h:X+m*d≤((I.filter fun i=> q x i).card:ℝ)):
  X≤(((frIx I f J).filter fun i=> q x i).card:ℝ):=by
 let T:=I.filter fun i=> q x i
 have hb:=hm.count (J.image f)
 have hh:=hb.trans (qZ0 (Nat.cast_le.mpr
  (card_image_le.trans hj.le)) hd)
 have hs:T⊆((frIx I f J).filter fun i=> q x i) ∪
   I.filter fun i=> f i∈J.image f:=by
  intro i hi
  obtain ⟨hi,hq⟩:=qZ2.mp hi
  by_cases he:f i∈J.image f
  ·exact qZ55 _ (qZ2.mpr ⟨hi,he⟩)
  exact qZ48 _ (qZ2.mpr ⟨qZ2.mpr ⟨hi,he⟩,hq⟩)
 have hu:=Nat.cast_le (α:=ℝ) |>.mpr ((qZ6 hs).trans (qZ56 ..))
 rw [Nat.cast_add] at hu
 unfold T at hu
 linarith
set_option maxHeartbeats 1600000 in
lemma moment_bound (hK:0≤X) (hN:0≤N) (hd:0≤ d)
  (hm:Mlyz I f d) (hw:∀ i∈I,0≤w i) (hs:∑ i∈I,w i≤W)
  (hb:∀ J⊆I,Set.InjOn f ↑J→J.card=m→
   ((part A q J).card:ℝ)≤N*∏ j∈J,w j)
  (hg:∀ x∈A,X+m*d≤((I.filter fun i=> q x i).card:ℝ)):
  A.card*X^m≤N*W^m:=by
 let g:=fun J=> ((part A q J).card:ℝ)
 have hg' (J) (_:J⊆I) (_:Set.InjOn f ↑J) (hj:J.card < m):
   g J*X≤∑ i∈frIx I f J,g (insert i J):=by
  unfold g
  rw [← nsmul_eq_mul,← qZ29]
  have h1 (x) (hx:x∈part A q J):=left_over hd hm hj (hg x (qZ2.mp hx).1)
  refine (qZ12 h1).trans ?_
  rw [Spatial.swap_counts]
  refine qZ12 fun i _=> Nat.cast_le.mpr (qZ6 ?_)
  intro x hx
  obtain ⟨hx,hq⟩:=qZ2.mp hx
  obtain ⟨ha,ha'⟩:=qZ2.mp hx
  exact qZ2.mpr ⟨ha,by simpa using And.intro hq ha'⟩
 have hh:=grow_bound g hK hN hw hs hb hg' (empty_subset _) (by simp) (Nat.zero_add m)
 simpa [g,part] using hh
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P D:Finset ℂ} {h:Motion}
open FP E89.Lattice
variable {F:SF} {p:Place F.K} {T:Pair P F} {b:Bool} {x:ℂ}
variable {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I K:Finset ι} {i:ι}
variable {s:Seg} {D:Finset Seg}
lemma card_cover {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→Prop)
  (h:∀ x∈D,∃ i∈I,q x i):
  (D.card:ℝ)≤∑ i∈I,((D.filter fun x=> q x i).card:ℝ):=by
 simpa only [qZ29,nsmul_eq_mul,mul_one] using
  sum_cover q (p:=fun _=> 1) (fun _=> zero_le_one) h
def relates (T:Pair P F) (p:Place F.K) (s:Seg) (b:Bool):=
 (T b).residue p s.1=(T b).residue p s.2
def touched (axes:ι→Pair P F) (ps:ι→Place F.K) (s:Seg) (i:ι):=
 ∃ b,relates (axes i) (ps i) s b
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {D A:Finset ℂ} {h:Motion}
open FP E89.Lattice
variable {x:ℂ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
variable {D:Finset Seg} {X:ℝ}
lemma by_options {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→Prop)
  (h:∀ x∈D,∃ i∈I,q x i)
  (hc:∀ i∈I,∀ A⊆D,(∀ x∈A,q x i)→(A.card:ℝ)≤X):
  (D.card:ℝ)≤I.card*X:=by
 rw [← nsmul_eq_mul,← qZ29]
 exact (card_cover q h).trans (qZ12 fun i hi=>
  hc i hi _ (qZ4 _ _) (fun _ h'=> (qZ2.mp h').2))
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P:Finset ℂ}
open FP E89.Lattice
variable {F:SF}
variable {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {J K:Finset ι}
variable {s:Seg}
def hitsAt (axes:ι→Pair P F) (ps:ι→Place F.K) (J:Finset ι) (s:Seg):=
 J.filter (touched axes ps s)
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {D A:Finset ℂ} {h:Motion}
open FP E89.Lattice
variable {F:SF} {p:Place F.K} {x y:ℂ}
variable {s:Seg} {D:Finset Seg}
lemma card_or {α:Type*} {D:Finset α} (p q:α→Prop)
  (h:∀ s∈D,p s ∨ q s) {x y:ℝ}
  (h₁:∀ A⊆D,(∀ s∈A,p s)→(A.card:ℝ)≤x)
  (h₂:∀ A⊆D,(∀ s∈A,q s)→(A.card:ℝ)≤y):
  (D.card:ℝ)≤x+y:=by
 have hh:(D.card:ℝ)=((D.filter p).card:ℝ)+(D.filter (fun s=> ¬p s)).card:=by
  rw [← Nat.cast_add,qZ22]
 rw [hh]
 exact qZ44 (h₁ _ (qZ4 ..) fun _ hs=> (qZ2.mp hs).2)
  (h₂ _ (qZ4 ..) fun _ hs=> (h _ (qZ2.mp hs).1).resolve_left (qZ2.mp hs).2)
end E89.Classes
end
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {R N:ℝ}
open FP E89.Lattice
variable {ι:Type} [DecidableEq ι] {K:Finset ι} {i:ι}
def shortLists {α:Type*} [DecidableEq α] (S:Finset α) (R:ℝ):=
 (range (⌊R⌋₊+1)).biUnion fun i=> powersetCard i S
lemma mem_shortLists {α:Type*} [DecidableEq α] {K S:Finset α}
  (hs:K⊆S) (hr:(K.card:ℝ)≤R):K∈shortLists S R:=
 mem_biUnion.mpr ⟨K.card,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),
  qZ40.mpr ⟨hs,rfl⟩⟩
lemma card_shortLists {α:Type*} [DecidableEq α] {S:Finset α}
  (h1:1≤N) (hs:(S.card:ℝ)≤N) (R:ℝ):
  ((shortLists S R).card:ℝ)≤(⌊R⌋₊+1:ℕ)*N^⌊R⌋₊:=by
 refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
 rw [Nat.cast_sum,← nsmul_eq_mul]
 nth_rw 2 [← card_range (⌊R⌋₊+1)]
 rw [← qZ29]
 apply qZ12
 intro i hi
 rw [card_powersetCard]
 refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
 rw [Nat.cast_pow]
 exact (qZ10 (Nat.cast_nonneg _) hs _).trans
  (qZ8 h1 (Nat.le_of_lt_succ (mem_range.mp hi)))
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace E89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P:Finset ℂ}
open FP E89.Lattice
variable {F:SF} {p:Place F.K} {b:Bool}
variable {s z:Seg} {X:ℝ}
lemma same_order (X Y:Axis P F b) (hs:s∈P.offDiag) (hz:z∈P.offDiag)
  (hh:val p (X.delta s)=val p (X.delta z)):
  val p (Y.delta s)=val p (Y.delta z):=by
 have he:X.delta s*Y.delta z=X.delta z*Y.delta s:=by
  obtain ⟨hs₁,hs₂,_⟩:=qZ14.mp hs
  obtain ⟨hz₁,hz₂,_⟩:=qZ14.mp hz
  apply Subtype.ext
  change (↑(X.delta s):ℂ)*(↑(Y.delta z):ℂ)=
   (↑(X.delta z):ℂ)*(↑(Y.delta s):ℂ)
  unfold Axis.delta
  rw [X.sub _ hs₂ _ hs₁,Y.sub _ hz₂ _ hz₁,X.sub _ hz₂ _ hz₁,Y.sub _ hs₂ _ hs₁]
  ring
 have hh':=congrArg (val p) he
 rw [map_mul,map_mul,hh] at hh'
 exact mul_left_cancel₀ ((val p).ne_zero_iff.mpr (X.delta_ne hz)) hh'.symm
end E89.Classes
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S U' V':Finset ℂ} {F:SF} {Y K B:ℝ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {s:Seg} {ι:Type} [DecidableEq ι] {i:ι}
def Outside (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):=
 ∀ x∈U,1 < val p (X.atPt x)
def Separated (X:Axis P F b) (p:Place F.K) (U V:Finset ℂ):=
 X.Normal p U V ∨ (X.inside p U∧Outside X p V) ∨ (Outside X p U∧X.inside p V)
lemma interior_sub (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):
  X.interior p U⊆U:=qZ4 ..
lemma inside_sub (h:X.inside p U) (hs:S⊆U):X.inside p S:=
 fun _ hx=> h _ (hs hx)
lemma normal_sub (h:X.Normal p U V) (hu:U'⊆U) (hv:V'⊆V):
  X.Normal p U' V':=
 ⟨inside_sub h.bounded (union_subset_union hu hv),fun _ hs=> h.cut _
  (product_subset_product hu hv hs)⟩
lemma Outside.sub (h:Outside X p U) (hs:S⊆U):Outside X p S:=
 fun _ hx=> h _ (hs hx)
lemma Separated.sub (h:Separated X p U V) (hu:U'⊆U) (hv:V'⊆V):
  Separated X p U' V':=by
 rcases h with h|⟨hi,ho⟩|⟨ho,hi⟩
 ·exact .inl (normal_sub h hu hv)
 ·exact .inr (.inl ⟨inside_sub hi hu,ho.sub hv⟩)
 ·exact .inr (.inr ⟨ho.sub hu,inside_sub hi hv⟩)
lemma normal_of_distinct (hu:X.inside p U) (hv:X.inside p V)
  (hd:∀ x∈U,∀ y∈V,X.residue p x≠X.residue p y):
  X.Normal p U V:=by
 have hi:X.inside p (U ∪ V):=by
  intro x hx
  exact (mem_union.mp hx).elim (hu x) (hv x)
 refine ⟨hi,fun s hs=> ?_⟩
 obtain ⟨hx,hy⟩:=qZ3.mp hs
 exact hi.unit (qZ48 _ hx) (qZ55 _ hy) (hd _ hx _ hy)
lemma half_in_or_out (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):
  U.card≤2*(X.interior p U).card ∨ U.card≤2*(U \ X.interior p U).card:=by
 have:=qZ18 (interior_sub X p U)
 omega
set_option maxHeartbeats 1600000 in
lemma other_coordinate (X:Axis P F b) (p:Place F.K)
  (hu:U⊆P) (hc:16 < U.card) (V:Finset ℂ):
  ∃ U'⊆U,∃ V'⊆V,U.card≤16*U'.card∧V.card≤16*V'.card∧
   ∃ Y:Axis P F b,Separated Y p U' V':=by
 have hc':(16:ℝ) < U.card:=by exact_mod_cast hc
 obtain ⟨Y,hY,hf⟩:=X.ball p hu (by linarith:(1:ℝ) < U.card/16)
  (by linarith:(U.card:ℝ)/16≤U.card)
 have h₁:U.card≤16*(Y.interior p U).card:=
  by exact_mod_cast (by linarith:(U.card:ℝ)≤16*(Y.interior p U).card)
 have hx:=Y.inside_interior p U
 have hy:=Y.inside_interior p V
 rcases half_in_or_out Y p V with hv|hv
 ·rcases half_in_or_out Y p U with hw|hw
  ·have hf' (i):4*((Y.interior p U).filter fun x=> Y.residue p x=i).card≤
      (Y.interior p U).card:=by
    have ht:=hf i
    unfold freq at ht
    have hs:(U.card:ℝ)≤2*(Y.interior p U).card:=by exact_mod_cast hw
    exact_mod_cast (by linarith:(4:ℝ)*((Y.interior p U).filter
      fun x=> Y.residue p x=i).card≤(Y.interior p U).card)
   obtain ⟨B,hb,A,ha,hb',ha',hd⟩:=distinct_labels (D:=Y.interior p V) _ hf'
   exact ⟨A,ha.trans (interior_sub ..),B,hb.trans (interior_sub ..),by omega,by omega,Y,
    .inl (normal_of_distinct (inside_sub hx ha) (inside_sub hy hb)
      fun _ hx _ hy=> (hd _ hy _ hx).symm)⟩
  exact ⟨_,qZ26,_,interior_sub Y p V,by omega,by omega,Y,
   .inr (.inr ⟨fun _ hx=> Axis.outside hx,hy⟩)⟩
 exact ⟨_,interior_sub Y p U,_,qZ26,h₁,by omega,Y,
  .inr (.inl ⟨hx,fun _ hx=> Axis.outside hx⟩)⟩
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V U':Finset ℂ} {F:SF} {C H R Y J N K Q Z B w:ℝ} {a:ℕ} {x:ℂ} {D:Finset Seg} {A:Finset Cmp} {z:Cmp}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool} {X₀:FP.Axes P F colors}
def shells (U V:Finset ℂ) (X₀:FP.Axes P F colors) (places:β→Place F.K)
  (x:ℂ) (j:β × Bool):=
 if Outside (X₀ j) (places j.1) U∧(X₀ j).inside (places j.1) V
  then (X₀ j).shell (places j.1) x else 0
lemma shell_mark (X₀:FP.Axes P F colors) (places:β→Place F.K)
  (hz:z∈all P) (hs:z.1∈U ×ˢ V) (ht:z.2∈U ×ˢ V):
  shells U V X₀ places z.2.1 - shells U V X₀ places z.1.1=
   fun j=> if Outside (X₀ j) (places j.1) U∧(X₀ j).inside (places j.1) V
    then (val (places j.1) ((X₀ j).coeff (X₀ j) (ofPair z))).log else 0:=by
 funext j
 simp only [Pi.sub_apply,shells]
 split
 ·rename_i h
  exact (X₀ j).outer_mark hz (h.1 _ (qZ3.mp hs).1) (h.2 _ (qZ3.mp hs).2)
   (h.1 _ (qZ3.mp ht).1) (h.2 _ (qZ3.mp ht).2)
 ·exact sub_zero _
set_option maxHeartbeats 1600000 in
lemma freeze_side (a:Stage P C H R Y J N K Q Z) (r:Room K Z B)
  (X₀:FP.Axes P F colors) (places:β→Place F.K) (hu:U⊆P) (hv:V⊆P)
  (hh:3*(P.card:ℝ)^2≤R*U.card*V.card):
  ∃ U'⊆U,((U'.image (shells U V X₀ places)).card:ℝ)≤Y^8∧
   2*U.card≤3*U'.card:=by
 let f:=shells U V X₀ places
 let h:=weighty P f (Y^8)
 let D:=U.filter fun x=> ¬ h x
 have hd:D⊆P:=(qZ4 ..).trans hu
 have hc:R*D.card*V.card < (P.card:ℝ)^2:=by
  by_contra! hb
  rw [qZ23,← Nat.cast_mul,← qZ15] at hb
  obtain ⟨A,hA,h1,h2,hc⟩:=a.compare
   ((Tiled.rect _ _).mono (a.large.trans (a.budget r))) (product_subset_product hd hv) hb
  have h₁:∀ z∈A,z.1∈U ×ˢ V:=
   fun _ hz=> product_subset_product (qZ4 ..) (Subset.refl _) (h1 _ hz)
  have h₂:∀ z∈A,z.2∈U ×ˢ V:=
   fun _ hz=> product_subset_product (qZ4 ..) (Subset.refl _) (h2 _ hz)
  refine hc.not_ge (rare_cost a.toRegular hA.direct a.base
   ((qZ8 a.yp₁ (by decide)).trans a.cut) f
   (fun _ hz=> (qZ2.mp (qZ3.mp (h1 _ hz)).1).2) ?_)
  intro z hz w hw he
  unfold f
  rw [shell_mark X₀ places (hA.direct.all hz) (h₁ z hz) (h₂ z hz),
   shell_mark X₀ places (hA.direct.all hw) (h₁ w hw) (h₂ w hw),he]
 refine ⟨U.filter h,qZ4 ..,?_,?_⟩
 ·apply le_trans _ (occupied_card a.nonempty f (pow_nonneg a.yp.le 8))
  exact Nat.cast_le.mpr (qZ6 (qZ54.mpr fun _ hx=>
   weighty.mem (qZ2.mp hx).2 (hu (qZ2.mp hx).1)))
 ·have h₁:3*D.card < U.card:=by
   by_contra! h'
   have hp:=a.rp
   have he:(U.card:ℝ)≤3*D.card:=by exact_mod_cast h'
   have he':=qZ0 (qZ1 he hp.le)
    (Nat.cast_nonneg V.card)
   linarith
  have h₂:(U.filter h).card+D.card=U.card:=qZ22 h
  omega
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T:ℝ} {k m a:ℕ} {b:Bool} {X:Axis P F b} {x:ℂ} {g:Motion} {z:Cmp} {ι:Type} [DecidableEq ι] {i:ι}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool}
open Classes (bin_sub bin_sum)
variable {α:Type} [DecidableEq α]
set_option maxHeartbeats 1600000 in
lemma fiber_rectangle (a:Stage P C H R Y J N K Q Z) (r:Room K Z B)
  (hu:U⊆P) (hv:V⊆P) (f g:ℂ→α)
  (hf:((U.image f).card:ℝ)≤Y^8) (hg:((V.image g).card:ℝ)≤Y^8)
  (hh:(P.card:ℝ)^2≤R*U.card*V.card):
  ∃ t∈U.image f ×ˢ V.image g,
   Bed P (Classes.bin U f t.1) (Classes.bin V g t.2) (U.image f ×ˢ V.image g)
    (fun j=> Classes.bin U f j.1 ×ˢ Classes.bin V g j.2) C H K Q Z:=by
 refine a.select r ?_ ?_ (fun _ _=> (bin_sub ..).trans hu) (fun _ _=> (bin_sub ..).trans hv) ?_
 ·rw [qZ15,Nat.cast_mul]
  exact (qZ28 hf hg (Nat.cast_nonneg _) (by positivity)).trans
   ((pow_add Y 8 8).symm.le.trans (a.toJ (by decide)))
 ·intro i _ j _ hn
  refine disjoint_left.mpr fun z hi hj=> hn ?_
  obtain ⟨h₁,h₂⟩:=qZ3.mp hi
  obtain ⟨h₃,h₄⟩:=qZ3.mp hj
  exact Prod.ext ((Classes.mem_bin.mp h₁).2.symm.trans (Classes.mem_bin.mp h₃).2)
   ((Classes.mem_bin.mp h₂).2.symm.trans (Classes.mem_bin.mp h₄).2)
 ·rw [sum_product]
  simp only [← mul_sum,bin_sum,← sum_mul,qZ23]
  rwa [← qZ23]
def Usable (U V:Finset ℂ) (places:β→Place F.K) (colors:β→Bool) (T:ℝ):=
 ∃ X:FP.Axes P F colors,
  (∀ j,(X j).Normal (places j.1) U V)∧
  ((U.image (FP.Axes.pattern places X)).card:ℝ)≤T
lemma bin_nonempty {f:ℂ→α} {a:α} (h:a∈U.image f):(Classes.bin U f a).Nonempty:=by
 obtain ⟨x,hx,rfl⟩:=qZ7.mp h
 exact ⟨x,Classes.mem_bin.mpr ⟨hx,rfl⟩⟩
set_option maxHeartbeats 1600000 in
lemma many_patterns (a:Stage P C H R Y J N K Q Z)
  (ip:Function.Injective (prime ∘ places))
  (r:JointRoom (FP.system places ip) K Q Z B M k m)
  (hc:∀ i,(Ideal.absNorm (places i).asIdeal:ℝ)≤B)
  (hu:U⊆P) (hv:V⊆P) (f g:ℂ→α)
  (hf:((U.image f).card:ℝ)≤Y^8) (hg:((V.image g).card:ℝ)≤Y^8)
  (hh:(P.card:ℝ)^2≤R*U.card*V.card)
  (h:∀ i∈U.image f,∀ j∈V.image g,
   Usable (P:=P) (Classes.bin U f i) (Classes.bin V g j) places colors T):
  ∏ i,(prime (places i):ℝ)≤M^9204*T:=by
 obtain ⟨t,ht,bed⟩:=fiber_rectangle a r.toRoom hu hv f g hf hg hh
 obtain ⟨X,hX,hc'⟩:=h _ (qZ3.mp ht).1 _ (qZ3.mp ht).2
 refine (FP.Axes.test ip bed r hX hc ?_).trans
  (qZ1 hc' (by positivity))
 intro i hi
 obtain ⟨X',hX',_⟩:=h _ (qZ3.mp hi).1 _ (qZ3.mp hi).2
 exact ⟨X',fun j=> (hX' j).cut⟩
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V U' V':Finset ℂ} {F:SF} {K Z:ℝ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x y:ℂ} {s:Seg} {ι:Type} [DecidableEq ι] {i:ι}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool} {X₀:FP.Axes P F colors}
lemma normal_other (h:X.Normal p U V):X.Normal p V U:=by
 refine ⟨by rw [union_comm]; exact h.bounded,?_⟩
 intro s hs
 have hh:=h.cut s.swap (qZ3.mpr ⟨(qZ3.mp hs).2,(qZ3.mp hs).1⟩)
 unfold Axis.delta at hh ⊢
 rw [← neg_sub,Valuation.map_neg]
 exact hh
structure Divided (U V:Finset ℂ) (X₀:FP.Axes P F colors)
  (places:β→Place F.K):Prop where
 first:∀ i,(X₀ (i,false)).inside (places i) U∧Outside (X₀ (i,false)) (places i) V
 second:∀ i,Separated (X₀ (i,true)) (places i) U V
lemma frOu (hu:U'⊆U) (hv:V'⊆V) (hn:V'.Nonempty)
  (j:β × Bool) (h:(X₀ j).inside (places j.1) U∧Outside (X₀ j) (places j.1) V)
  {q:β × Bool→ℤ} (hq:∀ x∈V',shells V U X₀ places x=q):
  ∃ Z:Axis P F (side j.2 (colors j.1)),Z.Normal (places j.1) U' V'∧
   ∀ x∈U',∀ y∈U',Z.residue (places j.1) x=Z.residue (places j.1) y:=by
 refine (X₀ j).constant_outer (q:=q j) hn (h.2.sub hv) (inside_sub h.1 hu) ?_
 intro x hx
 have he:=congrFun (hq x hx) j
 simpa only [shells,if_pos (And.intro h.2 h.1)] using he
set_option maxHeartbeats 1600000 in
lemma Divided.fixed (h:Divided U V X₀ places)
  (hu:U'⊆U) (hv:V'⊆V) (hn:U'.Nonempty) (hm:V'.Nonempty)
  {q r:β × Bool→ℤ} (hq:∀ x∈U',shells U V X₀ places x=q)
  (hr:∀ x∈V',shells V U X₀ places x=r):
  Usable (P:=P) U' V' places colors 1:=by
 have hx (j:β × Bool):∃ Z:Axis P F (side j.2 (colors j.1)),Z.Normal (places j.1) U' V'∧
   (j.2=false→∀ x∈U',∀ y∈U',Z.residue (places j.1) x=Z.residue (places j.1) y):=by
  obtain ⟨i,c⟩:=j
  cases c
  ·obtain ⟨Z,hZ,hc⟩:=frOu hu hv hm (i,false) (h.first i) hr
   exact ⟨Z,hZ,fun _=> hc⟩
  ·have h':∃ Z:Axis P F (side true (colors i)),Z.Normal (places i) U' V':=by
    rcases h.second i with ht|ht|ht
    ·exact ⟨_,normal_sub ht hu hv⟩
    · obtain ⟨Z,hZ,_⟩:=frOu hu hv hm (i,true) ht hr
      exact ⟨Z,hZ⟩
    · obtain ⟨Z,hZ,_⟩:=frOu hv hu hn (i,true) ⟨ht.2,ht.1⟩ hq
      exact ⟨Z,normal_other hZ⟩
   obtain ⟨Z,hZ⟩:=h'
   exact ⟨Z,hZ,by simp⟩
 choose Z hz hc using hx
 refine ⟨Z,hz,?_⟩
 rw [Nat.cast_le_one,card_le_one]
 intro x hx y hy
 obtain ⟨x,hx',rfl⟩:=qZ7.mp hx
 obtain ⟨y,hy',rfl⟩:=qZ7.mp hy
 exact funext fun i=> hc (i,false) rfl _ hx' _ hy'
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S U' V':Finset ℂ} {F:SF} {C H R Y J N K Q Z B M:ℝ} {k m n a:ℕ} {x y:ℂ} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I O:Finset ι} {i:ι}
variable {β:Type} [DecidableEq β] [Fintype β] {places:β→Place F.K} {colors:β→Bool} {X₀:FP.Axes P F colors}
set_option maxHeartbeats 1600000 in
lemma Divided.bound (h:Divided U V X₀ places)
  (a:Stage P C H R Y J N K Q Z)
  (ip:Function.Injective (prime ∘ places))
  (r:JointRoom (FP.system places ip) K Q Z B M k m)
  (hc:∀ i,(Ideal.absNorm (places i).asIdeal:ℝ)≤B)
  (hu:U⊆P) (hv:V⊆P)
  (hh:3*(P.card:ℝ)^2≤R*U.card*V.card):
  ∏ i,(prime (places i):ℝ)≤M^9204:=by
 obtain ⟨U',hu',h₁,hc₁⟩:=freeze_side a r.toRoom X₀ places hu hv hh
 obtain ⟨V',hv',h₂,hc₂⟩:=freeze_side a r.toRoom X₀ places hv hu (by linarith)
 have ht:(P.card:ℝ)^2≤R*U'.card*V'.card:=by
  have hU:2*(U.card:ℝ)≤3*U'.card:=by exact_mod_cast hc₁
  have hV:2*(V.card:ℝ)≤3*V'.card:=by exact_mod_cast hc₂
  have hp:=qZ1 (qZ28 hU hV (by positivity) (by positivity)) a.rp.le
  nlinarith [qZ32 (P.card:ℝ)]
 rw [← mul_one (M^9204)]
 refine many_patterns (colors:=colors) a ip r hc (hu'.trans hu) (hv'.trans hv) _ _ h₁ h₂ ht ?_
 intro x hx y hy
 exact h.fixed ((Classes.bin_sub ..).trans hu') ((Classes.bin_sub ..).trans hv')
  (bin_nonempty hx) (bin_nonempty hy) (q:=x) (r:=y)
  (fun _ h=> (Classes.mem_bin.mp h).2) (fun _ h=> (Classes.mem_bin.mp h).2)
lemma one_pattern (a:Stage P C H R Y J N K Q Z)
  (ip:Function.Injective (prime ∘ places))
  (r:JointRoom (FP.system places ip) K Q Z B M k m)
  (hc:∀ i,(Ideal.absNorm (places i).asIdeal:ℝ)≤B)
  (hu:U⊆P) (hv:V⊆P) (hh:(P.card:ℝ)^2≤R*U.card*V.card)
  (hx:∀ j,(X₀ j).Normal (places j.1) U V):
  ∏ i,(prime (places i):ℝ)≤M^9204*((U.image (FP.Axes.pattern places X₀)).card:ℝ):=by
 have hb (S:Finset ℂ):((S.image (fun _=> ())).card:ℝ)≤Y^8:=by
  refine le_trans ?_ (qZ37 a.yp₁)
  rw [Nat.cast_le_one,card_le_one]
  exact fun _ _ _ _=> Subsingleton.elim ..
 refine many_patterns (colors:=colors) a ip r hc hu hv _ _ (hb U) (hb V) hh ?_
 intro i _ j _
 exact ⟨X₀,fun j=> normal_sub (hx j) (Classes.bin_sub ..) (Classes.bin_sub ..),
  Nat.cast_le.mpr (qZ6 (image_subset_image (Classes.bin_sub ..)))⟩
abbrev atList (ps:ι→Place F.K) (O:Finset ι):O→Place F.K:=fun i=> ps i
structure Campaign (P:Finset ℂ) (I:Finset ι) (ps:ι→Place F.K)
  (C H R Y J N K Q Z B M:ℝ) (k m n:ℕ):Prop where
 stage:Stage P C H R Y J N K Q Z
 ip:Set.InjOn (prime ∘ ps) ↑I
 norm:∀ i∈I,(Ideal.absNorm (ps i).asIdeal:ℝ)≤B
 joint:∀ O⊆I,O.card≤n→∀ ip:Function.Injective (prime ∘ atList ps O),
  JointRoom (FP.system (atList ps O) ip) K Q Z B M k m
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {F:SF} {K B u w:ℝ} {k m:ℕ} {p:Place F.K} {x y:ℂ} {A:Finset Cmp} {ι:Type} [DecidableEq ι] {I O:Finset ι} {i:ι}
variable {α:Type*} {L:Finset α} {f:ι→ℕ} {q:α→ι→Prop}
set_option maxHeartbeats 1600000 in
lemma crowded (hu:0 < u) (hi:0 < (I.card:ℝ))
  (h:∀ i∈I,(L.card:ℝ)≤u*((L.filter fun x=> q x i).card:ℝ)):
  ∃ A⊆L,(L.card:ℝ)≤2*u*A.card∧
   ∀ x∈A,(I.card:ℝ)/(2*u)≤(I.filter (q x)).card:=by
 let B:=fun x=> (I.card:ℝ)/(2*u)≤(I.filter (q x)).card
 refine ⟨L.filter B,qZ4 ..,?_,fun _ hx=> (qZ2.mp hx).2⟩
 have hh:=qZ12 h
 rw [qZ29,nsmul_eq_mul,← mul_sum,← Spatial.swap_counts L I q,
  ← sum_filter_add_sum_filter_not L B] at hh
 have hh₁:∑ x∈L.filter B,((I.filter (q x)).card:ℝ)≤
   ((L.filter B).card:ℝ)*I.card:=by
  rw [← nsmul_eq_mul,← qZ29]
  exact qZ12 fun _ _=> Nat.cast_le.mpr (card_filter_le _ _)
 have hh₂:∑ x∈L.filter (fun x=> ¬ B x),((I.filter (q x)).card:ℝ)≤
   (L.card:ℝ)*(I.card/(2*u)):=by
  refine (qZ64 _ _ _ (fun _ hx=> qZ34 (qZ2.mp hx).2):
   ∑ x∈L.filter (fun x=> ¬ B x),((I.filter (q x)).card:ℝ)≤
    (L.filter (fun x=> ¬ B x)).card • (I.card/(2*u))).trans ?_
  rw [nsmul_eq_mul]
  exact qZ0 (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)
 have he:=hh.trans (qZ1 (qZ44 hh₁ hh₂) hu.le)
 field_simp at he
 linarith
set_option maxHeartbeats 1600000 in
lemma joint_intersection (hu:0 < u) (hi:0 < (I.card:ℝ)) (hl:0 < (L.card:ℝ))
  (hf:Set.InjOn f ↑I) (hk:4*u*k≤I.card)
  (h:∀ i∈I,(L.card:ℝ)≤u*((L.filter fun x=> q x i).card:ℝ)):
  ∃ O⊆I,O.card=k∧(L.card:ℝ)≤(4*u)^(k+1)*(Classes.part L q O).card:=by
 obtain ⟨A,ha,hh,hq⟩:=crowded hu hi h
 have hm:Classes.Mlyz I f 1:=by
  intro p
  rw [Nat.cast_le_one,card_le_one]
  intro x hx y hy
  obtain ⟨hx,hx'⟩:=qZ2.mp hx
  obtain ⟨hy,hy'⟩:=qZ2.mp hy
  exact hf hx hy (hx'.trans hy'.symm)
 by_contra! h'
 have he:=Classes.moment_bound (A:=A) (q:=q) (m:=k) (w:=fun _=> 1)
  (by positivity:0≤(I.card:ℝ)/(4*u))
  (by positivity:0≤(L.card:ℝ)/(4*u)^(k+1)) zero_le_one hm
  (fun _ _=> zero_le_one) (show ∑ _∈I,(1:ℝ)≤I.card by simp)
 have h₁:∀ O⊆I,Set.InjOn f ↑O→O.card=k→
   ((Classes.part A q O).card:ℝ)≤(L.card:ℝ)/(4*u)^(k+1)*∏ _∈O,(1:ℝ):=by
  intro O ho _ hk'
  rw [prod_const_one,mul_one,qZ25 (by positivity),mul_comm]
  exact (qZ1 (Nat.cast_le.mpr (qZ6 (qZ31 _ ha)))
   (by positivity:0≤(4*u)^(k+1))).trans (h' O ho hk').le
 have h₂ (x) (hx:x∈A):(I.card:ℝ)/(4*u)+k*1≤((I.filter (q x)).card:ℝ):=by
  refine le_trans ?_ (hq x hx)
  field_simp; linarith
 have ht:=he h₁ h₂
 rw [div_pow,pow_succ] at ht
 have hp:0 < (4*u)^k:=by positivity
 field_simp at ht
 linarith
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S U' V':Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T u:ℝ} {k m n a:ℕ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I O:Finset ι} {i:ι}
def Split (P U V:Finset ℂ) (p:Place F.K):=
 ∃ (b:Bool) (X:Axis P F b) (Y:Axis P F (!b)),
  X.inside p U∧Outside X p V∧Separated Y p U V
lemma Split.sub (h:Split (F:=F) P U V p) (hu:U'⊆U) (hv:V'⊆V):
  Split (F:=F) P U' V' p:=by
 obtain ⟨b,X,Y,h₁,h₂,h₃⟩:=h
 exact ⟨b,X,Y,inside_sub h₁ hu,h₂.sub hv,h₃.sub hu hv⟩
lemma split_together (h:∀ i∈O,Split (F:=F) P U V (ps i)):
  ∃ (colors:O→Bool) (X:FP.Axes P F colors),Divided U V X (atList ps O):=by
 choose b X Y hx hy hz using fun i:O=> h i i.property
 let X₀:FP.Axes P F b:=fun j=>
  match j.2 with
  | false=> X j.1
  | true=> Y j.1
 exact ⟨b,X₀,fun i=> ⟨hx i,hy i⟩,hz⟩
lemma common_rectangle (P:Finset ℂ) (O:Finset ι) (X Y:ι→ Finset ℂ):
  let U:=P.filter fun x=> ∀ i∈O,x∈X i
  let V:=P.filter fun y=> ∀ i∈O,y∈Y i
  Classes.part (P ×ˢ P) (fun z i=> z∈X i ×ˢ Y i) O=U ×ˢ V:=by
 intros
 ext z
 simp only [Classes.part,qZ2,qZ3]
 grind
namespace Campaign
variable (c:Campaign P I ps C H R Y J N K Q Z B M k m n)
include c
lemma injective (ho:O⊆I):Function.Injective (prime ∘ atList ps O):=
 fun i j he=> Subtype.ext (c.ip (ho i.property) (ho j.property) he)
lemma one (ho:O⊆I) (hn:O.card≤n) (hu:U⊆P) (hv:V⊆P)
  (hh:3*(P.card:ℝ)^2≤R*U.card*V.card)
  (h:∀ i∈O,Split (F:=F) P U V (ps i)):
  Classes.prodP ps O≤M^9204:=by
 obtain ⟨_,X₀,hX⟩:=split_together h
 rw [Classes.prodP_all]
 exact hX.bound c.stage (c.injective ho) (c.joint _ ho hn _)
  (fun i=> c.norm i (ho i.property)) hu hv hh
def contains (X Y:ι→ Finset ℂ) (z:Seg) (i:ι):=z∈X i ×ˢ Y i
set_option maxHeartbeats 1600000 in
lemma no_family (ho:O⊆I) (hu:0 < u)
  (ha:1≤ a) (hn:a≤n) (hR:3*(4*u)^(a+1)≤R)
  (hbig:∀ D⊆I,D.card=a→M^9204 < Classes.prodP ps D)
  (h:∀ i∈O,∃ U⊆P,∃ V⊆P,(P.card:ℝ)^2≤u*U.card*V.card∧
   Split (F:=F) P U V (ps i)):(O.card:ℝ) < 4*u*a:=by
 by_contra! hlarge
 have h₁:=c.stage.np
 have h₂:0 < (a:ℝ):=by exact_mod_cast ha
 have hn':0 < (O.card:ℝ):=lt_of_lt_of_le (by positivity) hlarge
 choose! X hx Y hy hh hs using h
 let q:=contains X Y
 have hq i (hi:i∈O):
   ((P ×ˢ P).card:ℝ)≤u*(((P ×ˢ P).filter fun z=> q z i).card:ℝ):=by
  have he:X i ×ˢ Y i⊆(P ×ˢ P).filter fun z=> q z i:=
   fun _ h=> qZ2.mpr ⟨product_subset_product (hx i hi) (hy i hi) h,h⟩
  refine le_trans ?_ (qZ1 (Nat.cast_le.mpr (qZ6 he)) hu.le)
  simpa only [qZ15,Nat.cast_mul,sq,qZ23] using hh i hi
 obtain ⟨D,hd,hm,hc⟩:=joint_intersection (f:=prime ∘ ps) (L:=P ×ˢ P) (I:=O) (q:=q) (k:=a) hu hn'
  (by rw [qZ15,Nat.cast_mul]; positivity) (c.ip.mono ho) hlarge hq
 let S:=P.filter fun x=> ∀ i∈D,x∈X i
 let T:=P.filter fun y=> ∀ i∈D,y∈Y i
 have hD (i) (hi:i∈D):Split (F:=F) P S T (ps i):=
  (hs i (hd hi)).sub (fun _ h=> (qZ2.mp h).2 i hi)
   (fun _ h=> (qZ2.mp h).2 i hi)
 apply (hbig D (hd.trans ho) hm).not_ge
 apply c.one (hd.trans ho) (hm.le.trans hn) (qZ4 ..) (qZ4 ..) _ hD
 unfold q contains at hc
 rw [common_rectangle,qZ15,qZ15,Nat.cast_mul,Nat.cast_mul] at hc
 rw [sq]
 exact (qZ1 hc (by norm_num:(0:ℝ)≤3)).trans
  (by rw [← qZ23,← qZ23]; gcongr)
end Campaign
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M u:ℝ} {k m n a:ℕ} {b:Bool} {p:Place F.K} {X:Axis P F b} {D:Finset Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
structure Chosen (X:Axis P F b) (p:Place F.K) (u:ℝ):Prop where
 lower:P.card/u≤(X.interior p P).card
 diffuse:∀ t,freq (X.interior p P) (X.residue p) t < P.card/u
structure Typical (X:Axis P F b) (p:Place F.K) (u:ℝ):Prop extends Chosen X p u where
 outside:((P \ X.interior p P).card:ℝ) < P.card/u
def GoodAt (L:Pair P F) (p:Place F.K) (u:ℝ):=∀ b,Typical (L b) p u
lemma choose_all (h:Rlz P F) (ps:ι→Place F.K) (hu:1≤u)
  (hp:16*u < P.card):∃ axes:ι→Pair P F,∀ i b,Chosen (axes i b) (ps i) u:=by
 have hu':0 < u:=by linarith
 have hh (i:ι) (b):∃ X:Axis P F b,Chosen X (ps i) u:=by
  obtain ⟨X,h1,h2⟩:=(Axis.original h b).ball (ps i) (Subset.refl _)
   (by rw [lt_div_iff₀ hu']; linarith:(1:ℝ) < P.card/u)
   (div_le_self (Nat.cast_nonneg _) hu)
  exact ⟨X,h1,h2⟩
 choose axes hax using hh
 exact ⟨axes,hax⟩
set_option maxHeartbeats 1600000 in
lemma bad_rectangle (h:Rlz P F) (hu:1≤u) (hp:16*u < P.card)
  (hc:Chosen X p u) (hb:¬ Typical X p u):
  ∃ U⊆P,∃ V⊆P,(P.card:ℝ)^2≤(256*u^2)*U.card*V.card∧
   Split (F:=F) P U V p:=by
 let Q:=X.interior p P
 have h₁:P.card/u≤Q.card:=hc.lower
 have h₂:P.card/u≤(P \ Q).card:=le_of_not_gt fun h'=> hb ⟨hc,h'⟩
 have hu':0 < u:=by linarith
 have ht:16 < Q.card:=by
  exact_mod_cast (lt_of_lt_of_le ((lt_div_iff₀ hu').mpr hp) h₁)
 obtain ⟨U,hU,V,hV,hu₀,hv₀,Y,hsep⟩:=other_coordinate (Axis.original h (!b))
  p (interior_sub X p P) ht (P \ Q)
 refine ⟨U,hU.trans (interior_sub ..),V,hV.trans qZ26,?_,
  b,X,Y,inside_sub (X.inside_interior p P) hU,fun _ hx=> Axis.outside (hV hx),hsep⟩
 have h₃:(P.card:ℝ)/u≤16*U.card:=h₁.trans (by exact_mod_cast hu₀)
 have h₄:(P.card:ℝ)/u≤16*V.card:=h₂.trans (by exact_mod_cast hv₀)
 exact (sq (P.card:ℝ)).le.trans
  ((qZ28 ((qZ21 hu').mp h₃) ((qZ21 hu').mp h₄)
   (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
set_option maxHeartbeats 1600000 in
lemma Campaign.typical (c:Campaign P I ps C H R Y J N K Q Z B M k m n)
  (h:Rlz P F) (hu:1≤u) (hp:16*u < P.card)
  (ha:1≤ a) (hn:a≤n) (h₀:1024*(a:ℝ)≤u)
  (hR:3*(4*(256*u^2))^(a+1)≤R)
  (hbig:∀ D⊆I,D.card=a→M^9204 < Classes.prodP ps D):
  ∃ (axes:ι→Pair P F) (O:Finset ι),O⊆I∧((I \ O).card:ℝ)≤u^3∧
   ∀ i∈O,GoodAt (axes i) (ps i) u:=by
 obtain ⟨axes,ha'⟩:=choose_all h ps hu hp
 let O:=I.filter fun i=> GoodAt (axes i) (ps i) u
 refine ⟨axes,O,qZ4 ..,?_,fun _ hi=> (qZ2.mp hi).2⟩
 have hh:(I \ O).card < 4*(256*u^2)*a:=by
  apply c.no_family qZ26 (by positivity) ha hn hR hbig
  intro i hi
  obtain ⟨hi,hb⟩:=qZ24.mp hi
  obtain ⟨b,hb⟩:=not_forall.mp (fun h'=> hb (qZ2.mpr ⟨hi,h'⟩))
  exact bad_rectangle h hu hp (ha' i b) hb
 exact hh.le.trans (by nlinarith [qZ0 h₀ (qZ32 u)])
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S U' V':Finset ℂ} {F:SF} {K T u:ℝ} {m n:ℕ} {b:Bool} {x y:ℂ} {D:Finset Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
set_option maxHeartbeats 1600000 in
lemma separate_all {α:Type} {β:α→Type} [∀ j,DecidableEq (β j)]
  (D:Finset α) (f:∀ j,ℂ→β j)
  (h:∀ j∈D,∀ t,(4:ℝ)^D.card*freq V (f j) t≤V.card) (U:Finset ℂ):
  ∃ U'⊆U,∃ V'⊆V,(U.card:ℝ)≤4^D.card*U'.card∧
   (V.card:ℝ)≤4^D.card*V'.card∧
   ∀ j∈D,∀ x∈U',∀ y∈V',f j x≠f j y:=by
 classical
 induction D using Finset.induction_on with
 | empty=> exact ⟨U,Subset.refl _,V,Subset.refl _,by simp,by simp,by simp⟩
 | @insert j D hj ih=>
  rw [card_insert_of_notMem hj] at*
  have h':∀ i∈D,∀ t,(4:ℝ)^D.card*freq V (f i) t≤V.card:=by
   intro i hi t
   exact (qZ0 (qZ8 (by norm_num:(1:ℝ)≤4)
    (Nat.le_succ _)) (by unfold freq; positivity)).trans (h i (qZ65 hi) t)
  obtain ⟨U₁,hU₁,V₁,hV₁,hu,hv,hf⟩:=ih h'
  have hj' (t):4*(V₁.filter fun y=> f j y=t).card≤V₁.card:=by
   have he:(4:ℝ)^D.card*(4*freq V₁ (f j) t)≤(4:ℝ)^D.card*V₁.card:=by
    rw [← qZ23,← pow_succ]
    have hm:freq V₁ (f j) t≤ freq V (f j) t:=
      Nat.cast_le.mpr (qZ6 (qZ31 _ hV₁))
    exact (qZ1 hm (by positivity)).trans
      ((h j (mem_insert_self ..) t).trans hv)
   have he':=qZ20 he (by positivity)
   unfold freq at he'
   exact_mod_cast he'
  obtain ⟨S,hS,T,hT,h₁,h₂,h₃⟩:=distinct_labels (D:=U₁) (f j) hj'
  simp only [pow_succ,qZ23]
  refine ⟨S,hS.trans hU₁,T,hT.trans hV₁,hu.trans (qZ1 ?_ (by positivity)),
   hv.trans (qZ1 ?_ (by positivity)),?_⟩
  ·exact_mod_cast (show U₁.card≤4*S.card by omega)
  ·exact_mod_cast h₂
  intro i hi x hx y hy
  rcases mem_insert.mp hi with rfl|hi
  ·exact h₃ x hx y hy
  exact hf i hi x (hS hx) y (hT hy)
def overhead (n:ℕ):ℝ:=4^(2*n)
lemma overhead_mono (hn:m≤n):overhead m≤overhead n:=
 qZ8 (by norm_num) (by omega)
lemma overhead_one (n:ℕ):1≤overhead n:=qZ37 (by norm_num)
lemma overhead_card (n:ℕ):(n:ℝ)≤overhead n:=by
 have h:n≤(4:ℕ)^(2*n):=(Nat.lt_two_pow_self (n:=n)).le.trans
  ((Nat.pow_le_pow_left (by decide:2≤4) _).trans
   (Nat.pow_le_pow_right (by decide) (by omega)))
 unfold overhead
 exact_mod_cast h
def inside (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι):=
 P.filter fun x=> ∀ i∈O,x∈(axes i).common (ps i) P
lemma inside_sub_P:inside axes ps O⊆P:=qZ4 ..
lemma inside_anti (h:O⊆O'):inside axes ps O'⊆inside axes ps O:=
 fun _ hx=> qZ2.mpr ⟨inside_sub_P hx,fun _ hi=> (qZ2.mp hx).2 _ (h hi)⟩
lemma inside_axis (hi:i∈O) (b:Bool):
  (axes i b).inside (ps i) (inside axes ps O):=
 fun _ hx=> (Pair.common_iff.mp ((qZ2.mp hx).2 i hi)).2 b
lemma inside_interior (hi:i∈O) (b:Bool):
  inside axes ps O⊆(axes i b).interior (ps i) P:=
 fun _ hx=> qZ2.mpr ⟨inside_sub_P hx,inside_axis hi b _ hx⟩
structure GoodList (I:Finset ι) (ps:ι→Place F.K) (axes:ι→Pair P F)
  (u:ℝ) (n:ℕ):Prop where
 good:∀ i∈I,GoodAt (axes i) (ps i) u
 size:100*overhead n≤u
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S:Finset ℂ} {F:SF} {R K u:ℝ} {n:ℕ} {b:Bool} {X:Axis P F b} {x:ℂ} {D:Finset Seg} {A:Finset Cmp} {s:Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable (d:GoodList I ps axes u n)
include d
namespace GoodList
lemma big:100≤u:=by linarith [d.size,overhead_one n]
lemma up:0 < u:=by linarith [d.big]
lemma total (ho:O⊆I) (hn:O.card≤n)
  (bad:∀ i:ι,Bool→ℂ→Prop)
  (hb:∀ x∈S,∃ i∈O,∃ b,bad i b x)
  (hc:∀ i∈O,∀ b,∀ A⊆S,(∀ x∈A,bad i b x)→(A.card:ℝ)≤P.card/u):
  (S.card:ℝ)≤2*overhead n*(P.card/u):=by
 have he:(O.card:ℝ)≤overhead n:=(Nat.cast_le.mpr hn).trans (overhead_card n)
 have hu:=d.up
 apply (Classes.by_options (I:=O ×ˢ (univ:Finset Bool)) (X:=(P.card:ℝ)/u)
  (fun x j=> bad j.1 j.2 x) (D:=S) ?_ ?_).trans
 ·simp only [qZ15,qZ67,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact qZ0 (by linarith) (by positivity)
 ·intro x hx
  obtain ⟨i,hi,b,h⟩:=hb x hx
  exact ⟨(i,b),qZ3.mpr ⟨hi,mem_univ _⟩,h⟩
 ·exact fun j hj=> hc _ (qZ3.mp hj).1 _
lemma inside_loss (ho:O⊆I) (hn:O.card≤n):
  ((P \ inside axes ps O).card:ℝ)≤2*overhead n*(P.card/u):=by
 apply d.total ho hn (fun i b x=> x∈P \ (axes i b).interior (ps i) P)
 ·intro x hx
  obtain ⟨hx,h⟩:=qZ24.mp hx
  by_contra! he
  refine h (qZ2.mpr ⟨hx,fun i hi=> Pair.common_iff.mpr ⟨hx,fun b=> ?_⟩⟩)
  exact le_of_not_gt fun ht=>
   he i hi b (qZ24.mpr ⟨hx,fun hx'=> ht.not_ge (qZ2.mp hx').2⟩)
 ·intro i hi b A _ h
  exact (Nat.cast_le.mpr (qZ6 (show A⊆_ from fun x hx=> h x hx))).trans
   (d.good _ (ho hi) b).outside.le
lemma inside_size (ho:O⊆I) (hn:O.card≤n):
  (P.card:ℝ)≤2*(inside axes ps O).card:=by
 have h:=d.inside_loss ho hn
 have h1:(((P \ inside axes ps O).card:ℝ)+(inside axes ps O).card)=P.card:=by
  exact_mod_cast qZ18 (s:=inside axes ps O) inside_sub_P
 have he:2*overhead n*(P.card/u)≤(P.card:ℝ)/2:=by
  rw [← qZ11,qZ21 d.up]
  nlinarith [qZ0 d.size (Nat.cast_nonneg P.card:(0:ℝ)≤P.card),
   qZ42 (show 0≤overhead n by linarith [overhead_one n])
    (Nat.cast_nonneg P.card:(0:ℝ)≤P.card)]
 linarith
set_option maxHeartbeats 1600000 in
lemma separated (ho:O⊆I) (hn:O.card≤n)
  (hR:u^4≤R) (hU:U⊆inside axes ps O) (hc:(P.card:ℝ)/u≤U.card):
  ∃ S⊆U,∃ V⊆inside axes ps O,(P.card:ℝ)^2≤R*S.card*V.card∧
   ∀ i∈O,∀ b,(axes i b).Normal (ps i) S V:=by
 let D:=O ×ˢ (univ:Finset Bool)
 let f (j:ι × Bool):=(axes j.1 j.2).residue (ps j.1)
 have hu:=d.up
 have hv:=d.inside_size ho hn
 have hd:(4:ℝ)^D.card≤u/2:=by
  have h:(4:ℝ)^D.card=overhead O.card:=by
   simp [D,overhead,mul_comm]
  rw [h]
  linarith [overhead_mono hn,d.size]
 have hh:∀ j∈D,∀ t,(4:ℝ)^D.card*freq (inside axes ps O) (f j) t≤
   (inside axes ps O).card:=by
  rintro ⟨i,b⟩ hj t
  have hi:=(qZ3.mp hj).1
  have h₁:freq (inside axes ps O) (f (i,b)) t≤P.card/u:=
   (Nat.cast_le.mpr (qZ6 (qZ31 _ (inside_interior hi b)))).trans
    ((d.good i (ho hi) b).diffuse t).le
  exact (qZ28 hd h₁ (by unfold freq; positivity) (by positivity)).trans
   (by rw [show u/2*(P.card/u)=(P.card:ℝ)/2 by field_simp]; linarith)
 obtain ⟨S,hS,V,hV,hs,hv',he⟩:=separate_all D f hh U
 refine ⟨S,hS,V,hV,?_,fun i hi b=> normal_of_distinct
  (inside_sub (inside_axis hi b) (hS.trans hU)) (inside_sub (inside_axis hi b) hV)
  (he (i,b) (qZ3.mpr ⟨hi,mem_univ _⟩))⟩
 have hs₂:(P.card:ℝ)≤u^2*S.card:=((qZ21 hu).mp (hc.trans hs)).trans
  (by rw [mul_comm _ u,sq,qZ23]; gcongr; linarith)
 have hv₂:(P.card:ℝ)≤u^2*V.card:=hv.trans
  ((qZ1 hv' (by norm_num)).trans (by
   rw [← qZ23]
   exact qZ0 (by nlinarith [d.big]) (by positivity)))
 calc
  _≤u^2*S.card*(u^2*V.card):=by rw [sq (P.card:ℝ)]; gcongr
  _=u^4*S.card*V.card:=by ring
  _≤_:=by gcongr
end GoodList
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M u:ℝ} {k m n:ℕ} {b:Bool} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
abbrev code (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (t:O→Bool):=
 Classes.vec (fun i:O=> axes i.val) (atList ps O) t
def ThinAt (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (t:O→Bool)
  (M:ℝ) (x:ℂ):=
 freq (inside axes ps O) (code axes ps O t) (code axes ps O t x)*Classes.prodP ps O≤
  P.card*(2*M^9204)
def safe (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (M:ℝ):=
 (inside axes ps O).filter fun x=> ∀ D⊆O,∀ t,ThinAt axes ps D t M x
lemma safe_inside:safe axes ps O M⊆inside axes ps O:=qZ4 ..
lemma safe_anti (h:O⊆O'):safe axes ps O' M⊆safe axes ps O M:=by
 intro x hx
 obtain ⟨hx,h'⟩:=qZ2.mp hx
 exact qZ2.mpr ⟨inside_anti h hx,fun D hd=> h' D (hd.trans h)⟩
lemma safe_thin (hx:x∈safe axes ps O M) (t:O→Bool):ThinAt axes ps O t M x:=
 (qZ2.mp hx).2 O (Subset.refl _) t
namespace Campaign
variable (c:Campaign P I ps C H R Y J N K Q Z B M k m n)
include c
lemma sub (ho:O⊆I):Campaign P O ps C H R Y J N K Q Z B M k m n:=
 ⟨c.stage,c.ip.mono (coe_subset.mpr ho),fun _ hi=> c.norm _ (ho hi),
  fun D hd=> c.joint D (hd.trans ho)⟩
lemma reserves:Reserves K Z B M k m:=by
 have ho:(∅:Finset ι)⊆I:=empty_subset _
 exact (c.joint _ ho (by simp) (c.injective ho)).toReserves
lemma mp₁:1≤M:=
 (qZ37 (show 1≤Z by linarith [c.reserves.base])).trans c.reserves.extra
lemma mp:0 < M:=by linarith [c.mp₁]
lemma pattern_lower (ho:O⊆I) (hn:O.card≤n)
  (hu:U⊆P) (hv:V⊆P) (hs:(P.card:ℝ)^2≤R*U.card*V.card)
  (h:∀ i∈O,∀ b,(axes i b).Normal (ps i) U V) (t:O→Bool):
  Classes.prodP ps O≤M^9204*((U.image (code axes ps O t)).card:ℝ):=by
 let X₀:FP.Axes P F t:=fun j=> axes j.1.val _
 have h':∀ j:O × Bool,(X₀ j).Normal (atList ps O j.1) U V:=
  fun j=> h _ j.1.property _
 have hh:=one_pattern c.stage (c.injective ho) (c.joint _ ho hn _)
  (fun i=> c.norm _ (ho i.property)) hu hv hs h'
 unfold Classes.prodP
 rw [← prod_attach,← univ_eq_attach]
 exact hh
variable (d:GoodList I ps axes u n)
include d
set_option maxHeartbeats 1600000 in
lemma heavy (ho:O⊆I) (hn:O.card≤n) (hR:u^4≤R)
  (t:O→Bool) (hu:U⊆inside axes ps O)
  (hb:∀ x∈U,¬ ThinAt axes ps O t M x):
  (U.card:ℝ)≤P.card/u:=by
 by_contra! hh
 obtain ⟨S,hS,V,hV,hs,hf⟩:=d.separated ho hn hR hu hh.le
 have he:=c.pattern_lower ho hn (hS.trans (hu.trans inside_sub_P)) (hV.trans inside_sub_P)
  hs hf t
 have hm:=c.mp
 have hp:=Classes.prime_product_pos ps O
 let A:=inside axes ps O
 let f:=code axes ps O t
 have hm':0 < 2*M^9204:=by positivity
 have hsub:S.image f⊆occupied A f (Classes.prodP ps O/(2*M^9204)):=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hy
  refine qZ2.mpr ⟨qZ5 _ (hu (hS hx)),?_⟩
  rw [← qZ11,qZ25 hm']
  have ha:(A.card:ℝ)≤P.card:=Nat.cast_le.mpr (qZ6 inside_sub_P)
  exact (qZ0 ha hm'.le).trans (qZ34 (hb x (hS hx)))
 have ha:0 < A.card:=by
  have h':0 < (A.card:ℝ):=by linarith [c.stage.np,d.inside_size ho hn]
  exact_mod_cast h'
 have ht:=(Nat.cast_le.mpr (qZ6 hsub)).trans (occupied_card ha f (by positivity))
 have hf':=he.trans (qZ1 ht (by positivity))
 rw [← qZ11,qZ25 hm'] at hf'
 nlinarith only [hf',mul_pos hp (show 0 < M^9204 by positivity)]
end Campaign
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M u v:ℝ} {k m n:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
lemma loss_trans {α:Type} [DecidableEq α] {X Y Z:Finset α}
  (hx:((X \ Y).card:ℝ)≤u) (hy:((Y \ Z).card:ℝ)≤v):
  ((X \ Z).card:ℝ)≤u+v:=by
 have h:X \ Z⊆(X \ Y) ∪ (Y \ Z):=by
  intro x hx
  simp only [mem_union,qZ24] at*
  tauto
 exact (Nat.cast_le.mpr ((qZ6 h).trans (qZ56 _ _))).trans
  (by rw [Nat.cast_add]; exact qZ44 hx hy)
def partner (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (M:ℝ) (x:ℂ):=
 (safe axes ps O M).filter fun y=> ∀ i∈O,∀ b,
  (axes i b).residue (ps i) x≠(axes i b).residue (ps i) y
lemma partner_safe:partner axes ps O M x⊆safe axes ps O M:=qZ4 ..
lemma partner_ne (hy:y∈partner axes ps O M x) (hi:i∈O) (b:Bool):
  (axes i b).residue (ps i) x≠(axes i b).residue (ps i) y:=
 (qZ2.mp hy).2 i hi b
lemma partner_anti (h:O⊆O'):partner axes ps O' M x⊆partner axes ps O M x:=by
 intro y hy
 exact qZ2.mpr ⟨safe_anti h (partner_safe hy),fun _ hi=> partner_ne hy (h hi)⟩
namespace Campaign
variable (c:Campaign P I ps C H R Y J N K Q Z B M k m n)
variable (d:GoodList I ps axes u n)
include c d
set_option maxHeartbeats 1600000 in
lemma safe_loss (ho:O⊆I) (hn:O.card≤n) (hR:u^4≤R):
  ((P \ safe axes ps O M).card:ℝ)≤3*overhead n*(P.card/u):=by
 have hu:=d.up
 have hb:((inside axes ps O \ safe axes ps O M).card:ℝ)≤overhead n*(P.card/u):=by
  apply (Classes.by_options (I:=O.powerset)
   (fun x D=> ∃ t,¬ ThinAt axes ps D t M x) (X:=2^n*(P.card/u)) ?_ ?_).trans
  ·rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← qZ23]
   apply qZ0 _ (by positivity)
   calc (2:ℝ)^O.card*2^n
    _≤(2:ℝ)^n*2^n:=by gcongr; norm_num
    _=(2:ℝ)^(2*n):=by rw [two_mul,pow_add]
    _≤(4:ℝ)^(2*n):=by gcongr; norm_num
  ·intro x hx
   obtain ⟨hx,hx'⟩:=qZ24.mp hx
   by_contra! h
   exact hx' (qZ2.mpr ⟨hx,fun D hd=> h D (qZ41.mpr hd)⟩)
  intro D hd A hA h
  have hd:=qZ41.mp hd
  have hl:=(qZ6 hd).trans hn
  apply (Classes.by_options (I:=(univ:Finset (D→Bool))) (X:=(P.card:ℝ)/u)
   (fun x t=> ¬ ThinAt axes ps D t M x) (D:=A) ?_ ?_).trans
  ·simp only [qZ67,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_ofNat]
   gcongr
   norm_num
  ·intro x hx
   obtain ⟨t,ht⟩:=h x hx
   exact ⟨t,mem_univ _,ht⟩
  ·exact fun t _ S hS=> c.heavy d (hd.trans ho) hl hR t
    (hS.trans (hA.trans (qZ26.trans (inside_anti hd))))
 exact (loss_trans (d.inside_loss ho hn) hb).trans_eq (by ring)
set_option maxHeartbeats 1600000 in
lemma partner_loss (ho:O⊆I) (hn:O.card≤n) (hR:u^4≤R) (x:ℂ):
  ((P \ partner axes ps O M x).card:ℝ)≤5*overhead n*(P.card/u):=by
 have hb:((safe axes ps O M \ partner axes ps O M x).card:ℝ)≤
   2*overhead n*(P.card/u):=by
  apply d.total ho hn (fun i b y=> (axes i b).residue (ps i) y=(axes i b).residue (ps i) x)
  ·intro y hy
   obtain ⟨hy,hy'⟩:=qZ24.mp hy
   by_contra! h
   exact hy' (qZ2.mpr ⟨hy,fun i hi b=> (h i hi b).symm⟩)
  intro i hi b A hA h
  have he:A⊆((axes i b).interior (ps i) P).filter fun y=>
    (axes i b).residue (ps i) y=(axes i b).residue (ps i) x:=
   fun _ hy=> qZ2.mpr ⟨inside_interior hi b (safe_inside (qZ24.mp (hA hy)).1),h _ hy⟩
  exact (Nat.cast_le.mpr (qZ6 he)).trans ((d.good i (ho hi) b).diffuse _).le
 exact (loss_trans (c.safe_loss d ho hn hR) hb).trans_eq (by ring)
end Campaign
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P V W:Finset ℂ} {F:SF} {C H K Z B M w:ℝ} {x:ℂ} {D:Finset Seg} {A:Finset Cmp} {g:Motion} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {α:Type*} [DecidableEq α]
lemma last_mark (r:Regular P C H) (h:Good P H A)
  (hs:D⊆P ×ˢ P) (hd:∀ z∈A,right z∈D) (f:Seg→α)
  (he:∀ z∈A,∀ w∈A,ofPair z=ofPair w→f (right z)=f (right w))
  (hz:1024≤Z) (hh:Z^4≤ H)
  (hc:∀ i,((Local.bin D f i).card:ℝ)*Z^8≤(P.card:ℝ)^2):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 rw [← qZ13 _ backwards_injective]
 apply one_mark r h.back hs _ f _ hz hh hc
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  exact hd z hz'
 intro z hz w hw he'
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 obtain ⟨w,hw',rfl⟩:=qZ7.mp hw
 rw [backwards_motion (h.all hz'),backwards_motion (h.all hw')] at he'
 exact he z hz' w hw' he'
set_option maxHeartbeats 1600000 in
lemma rare_target (r:Regular P C H) (h:Good P H A)
  (hz:1024≤Z) (hh:Z^4≤ H) (f:ℂ→α)
  (hl:∀ z∈A,¬weighty P f (Z^8) z.2.1)
  (hf:∀ z∈A,∀ w∈A,ofPair z=ofPair w→f z.2.1=f w.2.1):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 let V:=P.filter fun x=> ¬weighty P f (Z^8) x
 have hs:∀ z∈A,left z∈P ×ˢ V:=fun z hz=> qZ3.mpr
  ⟨(h.sides.inside z hz).1,qZ2.mpr ⟨(h.sides.inside z hz).2,hl z hz⟩⟩
 apply one_mark r h (product_subset_product (Subset.refl _) (qZ4 ..))
  hs (fun s=> f s.2) hf hz hh
 intro i
 let W:=V.filter fun x=> f x=i
 have hV:(W.card:ℝ)*Z^8≤P.card:=by
  rcases qZ38 W with he|⟨x,hx⟩
  ·simp [he]
  obtain ⟨hx',rfl⟩:=qZ2.mp hx
  exact (qZ0
   (Nat.cast_le.mpr (qZ6 (qZ31 _ (show V⊆P from qZ4 ..))))
   (by positivity)).trans (qZ34 (qZ2.mp hx').2)
 have hb:Local.bin (P ×ˢ V) (fun s=> f s.2) i⊆P ×ˢ W:=by
  intro s hs
  obtain ⟨hs,hf⟩:=qZ2.mp hs
  exact qZ3.mpr ⟨(qZ3.mp hs).1,qZ2.mpr ⟨(qZ3.mp hs).2,hf⟩⟩
 apply (qZ0 (Nat.cast_le.mpr (qZ6 hb)) (by positivity)).trans
 rw [qZ15,Nat.cast_mul,qZ23,sq]
 exact qZ1 hV (Nat.cast_nonneg _)
set_option maxHeartbeats 1600000 in
lemma thin_mark (r:Regular P C H) (h:Good P H A)
  (hz:1024≤Z) (hh:Z^4≤ H)
  (t:O→Bool) (hp:2*M^9204*Z^8≤Classes.prodP ps O)
  (hs:∀ z∈A,z.1.2∈safe axes ps O M)
  (f:Seg→α)
  (he:∀ z∈A,∀ w∈A,ofPair z=ofPair w→f (right z)=f (right w))
  (hi:∀ s s':Seg,s.2=s'.2→f s=f s'→
   code axes ps O t s.1=code axes ps O t s'.1):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 let V:=safe axes ps O M
 have hV:V⊆P:=safe_inside.trans inside_sub_P
 have hd:∀ z∈A,right z∈V ×ˢ P:=by
  intro z hz
  exact qZ3.mpr ⟨hs z hz,(qZ14.mp (mem_comparisons.mp (h.all hz)).2.1).2.1⟩
 apply last_mark r h (product_subset_product hV (Subset.refl _)) hd f he hz hh
 have hz':0 < Z:=by linarith
 intro i
 rw [← qZ25 (by positivity:0 < Z^8),sq,qZ11]
 apply Spatial.count_by (f:=Prod.snd) (I:=P)
  (fun _ hx=> (qZ3.mp (qZ2.mp hx).1).2) le_rfl (by positivity)
 intro B hb he'
 rcases qZ38 B with rfl|⟨s,hs⟩
 ·rw [qZ49,Nat.cast_zero]; positivity
 have hf:=safe_thin (qZ3.mp (qZ2.mp (hb hs)).1).1 t
 let g:=code axes ps O t
 have hc:B.card≤((inside axes ps O).filter fun x=> g x=g s.1).card:=by
  apply qZ16 Prod.fst
  ·intro x hx
   obtain ⟨h',he⟩:=qZ2.mp (hb hx)
   exact qZ2.mpr ⟨safe_inside (qZ3.mp h').1,
    hi x s (he' x hx s hs) (he.trans (qZ2.mp (hb hs)).2.symm)⟩
  exact fun _ hx _ hy hh=> Prod.ext hh (he' _ hx _ hy)
 apply (Nat.cast_le.mpr hc).trans
 change freq (inside axes ps O) g (g s.1)≤(P.card:ℝ)/Z^8
 rw [qZ25 (by positivity:0 < Z^8)]
 have hq:=Classes.prime_product_pos ps O
 apply qZ9 _ hq
 rw [mul_right_comm]
 exact (qZ0 hf (by positivity)).trans
  (by rw [qZ23]; exact qZ1 hp (Nat.cast_nonneg _))
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {F:SF} {K:ℝ} {b:Bool} {p:Place F.K} {X:Axis P F b} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {O:Finset ι}
variable {r:Cmp} {t:O→Bool}
lemma movable (h:z∈all P):Classes.Movable false P (ofPair z):=by
 refine ⟨unit h,?_⟩
 rw [Classes.num_self,Spatial.mass]
 exact_mod_cast (show 2≤Spin.freq false P (ofPair z) from Spin.freq_two false h)
lemma end_diff (X:Axis P F b) (hz:z∈all P) (hr:r∈all P)
  (he:ofPair z=ofPair r):
  X.atPt z.2.2 - X.atPt r.2.2=
   X.coeff X (ofPair z)*(X.atPt z.1.2 - X.atPt r.1.2):=by
 rw [X.last X hz,X.last X hr,he]; ring
lemma forced_residue (hz:z∈all P) (hr:r∈all P)
  (he:ofPair z=ofPair r) (ht:1 < val p (X.coeff X (ofPair z)))
  (h₁:val p (X.atPt z.1.2)≤1) (h₂:val p (X.atPt r.1.2)≤1)
  (h₃:val p (X.atPt z.2.2)≤1) (h₄:val p (X.atPt r.2.2)≤1):
  X.residue p z.1.2=X.residue p r.1.2:=by
 apply (red_iff h₁ h₂).mpr
 have hb:=(val p).map_sub_le h₃ h₄
 rw [end_diff X hz hr he,map_mul] at hb
 by_contra! h
 have hq:=mul_le_mul_right h (val p (X.coeff X (ofPair z)))
 rw [mul_one] at hq
 exact ht.not_ge (hq.trans hb)
lemma end_tag (hz:z∈all P) (hr:r∈all P)
  (he:ofPair z=ofPair r) (ht:val p (X.coeff X (ofPair z))=1)
  (h₁:val p (X.atPt z.1.2)≤1) (h₂:val p (X.atPt r.1.2)≤1)
  (h₃:val p (X.atPt z.2.2)≤1) (h₄:val p (X.atPt r.2.2)≤1):
  X.residue p z.2.2 - X.tag X p (ofPair z)*X.residue p z.1.2=
   X.residue p r.2.2 - X.tag X p (ofPair z)*X.residue p r.1.2:=by
 have hh:=congrArg (red p) (end_diff X hz hr he)
 rw [Classes.red_diff h₃ h₄,red_mul ht.le ((val p).map_sub_le h₁ h₂),
  Classes.red_diff h₁ h₂] at hh
 unfold Axis.residue Axis.tag
 linear_combination hh
lemma first_coset (hz:z∈all P) (hr:r∈all P)
  (he:ofPair (opposite z)=ofPair (opposite r))
  (ht:val p (X.coeff X (ofPair z))=1)
  (h₁:val p (X.atPt z.2.2)≤1) (h₂:val p (X.atPt r.2.2)≤1):
  cls p (X.atPt z.1.1)=cls p (X.atPt r.1.1):=by
 have he':X.atPt z.2.2 - X.atPt r.2.2=
   X.coeff X (ofPair (opposite z))*(X.atPt z.1.1 - X.atPt r.1.1):=by
  change X.atPt (opposite z).2.1 - X.atPt (opposite r).2.1=_
  rw [X.first X (opposite_mem hz),X.first X (opposite_mem hr),he]
  simp only [opposite]; ring
 have hh:=(val p).map_sub_le h₁ h₂
 rw [he',map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul] at hh
 exact cls_eq.mpr hh
lemma next_coset (hz:z∈all P) (hr:r∈all P)
  (he:ofPair (opposite z)=ofPair (opposite r))
  (ht:val p (X.coeff X (ofPair z))=1)
  (h₁:val p (X.atPt z.1.2)≤1) (h₂:val p (X.atPt r.1.2)≤1):
  cls p (X.atPt z.2.1)=cls p (X.atPt r.2.1):=by
 apply cls_eq.mpr
 have he':X.atPt z.2.1 - X.atPt r.2.1=
   X.coeff X (ofPair (opposite z))*(X.atPt z.1.2 - X.atPt r.1.2):=
  end_diff X (opposite_mem hz) (opposite_mem hr) he
 rw [he',map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul]
 exact (val p).map_sub_le h₁ h₂
lemma far_delta {s:Seg} (h₁:1 < val p (X.atPt s.1)) (h₂:val p (X.atPt s.2)≤1):
  1 < val p (X.delta s):=by
 by_contra! h
 have:=(val p).map_sub_le h₂ h
 rw [Axis.delta,sub_sub_cancel] at this
 exact h₁.not_ge this
set_option maxHeartbeats 1600000 in
lemma same_tag (hz:z∈all P) (hr:r∈all P)
  (ht:val p (X.coeff X (ofPair z))=1) (ht':val p (X.coeff X (ofPair r))=1)
  (h₁:val p (X.atPt z.1.2)≤1) (h₂:val p (X.atPt r.1.2)≤1)
  (h₃:val p (X.atPt z.2.2)≤1) (h₄:val p (X.atPt r.2.2)≤1)
  (hx:1 < val p (X.atPt z.1.1))
  (hs:cls p (X.atPt z.1.1)=cls p (X.atPt r.1.1))
  (htg:cls p (X.atPt z.2.1)=cls p (X.atPt r.2.1)):
  X.tag X p (ofPair z)=X.tag X p (ofPair r):=by
 apply (red_iff ht.le ht'.le).mpr
 have hd {s t:Seg} (h:val p (X.atPt s.2)≤1) (h':val p (X.atPt t.2)≤1)
   (he:cls p (X.atPt s.1)=cls p (X.atPt t.1)):
   val p (X.delta s - X.delta t)≤1:=by
  convert (val p).map_sub_le ((val p).map_sub_le h h') (cls_eq.mp he) using 2
  unfold Axis.delta; ring
 have hb:val p (X.coeff X (ofPair r)*(X.delta z.1 - X.delta r.1))≤1:=by
  rw [map_mul,ht',one_mul]
  exact hd h₁ h₂ hs
 have he:=(val p).map_sub_le (hd h₃ h₄ htg) hb
 have he':X.delta z.2 - X.delta r.2 - X.coeff X (ofPair r)*(X.delta z.1 - X.delta r.1)=
   (X.coeff X (ofPair z) - X.coeff X (ofPair r))*X.delta z.1:=by
  rw [show X.delta z.2=X.coeff X (ofPair z)*X.delta z.1 from X.moved (o:=false) X hz,
   show X.delta r.2=X.coeff X (ofPair r)*X.delta r.1 from X.moved (o:=false) X hr]
  ring
 rw [he',map_mul] at he
 by_contra! h
 have hq:=mul_le_mul_left h (val p (X.delta z.1))
 rw [one_mul] at hq
 exact (far_delta hx h₁).not_ge (hq.trans he)
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {F:SF} {C H K Z M w:ℝ} {a:ℕ} {b:Bool} {X:Axis P F b} {x:ℂ} {A:Finset Cmp} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {O O':Finset ι} {i:ι}
variable {r:Cmp} {t:O→Bool}
def Ends (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (M:ℝ)
  (z:Cmp):=z.1.2∈safe axes ps O M∧z.2.2∈inside axes ps O
lemma Ends.sub (h:Ends axes ps O M z) (ho:O'⊆O):Ends axes ps O' M z:=
 ⟨safe_anti ho h.1,inside_anti ho h.2⟩
lemma Ends.left (h:Ends axes ps O M z) (i:O) (b:Bool):
  val (ps i) ((axes i b).atPt z.1.2)≤1:=inside_axis i.property b _ (safe_inside h.1)
lemma Ends.right (h:Ends axes ps O M z) (i:O) (b:Bool):
  val (ps i) ((axes i b).atPt z.2.2)≤1:=inside_axis i.property b _ h.2
def Rising (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (t:O→Bool)
  (z:Cmp):=
 ∀ i:O,1 < val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z))
def Level (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (t:O→Bool)
  (z:Cmp):=
 ∀ i:O,val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z))=1∧
  1 < val (ps i) ((axes i (t i)).atPt z.1.1)
def cosets (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (t:O→Bool)
  (x:ℂ):∀ i:O,Coset (ps i):=fun i=> cls (ps i) ((axes i (t i)).atPt x)
lemma rising_cost (r:Regular P C H) (h:Good P H A)
  (hz:1024≤Z) (hh:Z^4≤ H) (hp:2*M^9204*Z^8≤Classes.prodP ps O)
  (hs:∀ z∈A,Ends axes ps O M z) (ht:∀ z∈A,Rising axes ps O t z):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 apply thin_mark r h hz hh t hp (fun z hz=> (hs z hz).1)
  (fun s=> code axes ps O t s.1) _ (fun _ _ _ he=> he)
 intro z hz w hw he
 funext i
 exact forced_residue (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i)
  ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)
set_option maxHeartbeats 1600000 in
lemma tagged_cost (r:Regular P C H) (h:Good P H A)
  (hz:1024≤Z) (hh:Z^4≤ H) (hp:2*M^9204*Z^8≤Classes.prodP ps O)
  (hs:∀ z∈A,Ends axes ps O M z) (ht:∀ z∈A,Level axes ps O t z)
  (hf:∀ z∈A,∀ w∈A,
   cosets axes ps O t z.1.1=cosets axes ps O t w.1.1∧
   cosets axes ps O t z.2.1=cosets axes ps O t w.2.1):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 obtain rfl|⟨z₀,h₀⟩:=qZ38 A
 ·rw [qZ49,Nat.cast_zero]; exact div_nonneg (scale_nn _ r.pos) (by linarith)
 let a (i:O):=(axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z₀)
 let f (s:Seg):∀ i:O,Res (ps i):=fun i=>
  (axes i (t i)).residue (ps i) s.2 - a i*(axes i (t i)).residue (ps i) s.1
 apply thin_mark r h hz hh t hp (fun z hz=> (hs z hz).1) f
 ·intro z hz w hw he
  funext i
  have he':a i=(axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z):=
   same_tag (X:=axes i (t i)) (h.all h₀) (h.all hz) (ht z₀ h₀ i).1 (ht z hz i).1
    ((hs z₀ h₀).left i _) ((hs z hz).left i _) ((hs z₀ h₀).right i _) ((hs z hz).right i _)
    (ht z₀ h₀ i).2 (congrFun (hf z₀ h₀ z hz).1 i) (congrFun (hf z₀ h₀ z hz).2 i)
  unfold f
  rw [he']
  exact end_tag (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i).1
   ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)
 intro s s' he he'
 funext i
 have ha:a i≠0:=red_ne (ht z₀ h₀ i).1
 have hm:=congrFun he' i
 unfold f at hm
 rw [he] at hm
 exact mul_left_cancel₀ ha (sub_right_inj.mp hm)
lemma first_light (r:Regular P C H) (h:Both P H A)
  (hz:1024≤Z) (hh:Z^4≤ H)
  (hs:∀ z∈A,Ends axes ps O M z) (ht:∀ z∈A,Level axes ps O t z)
  (hl:∀ z∈A,¬weighty P (cosets axes ps O t) (Z^8) z.1.1):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 rw [← qZ13 _ opposite_injective]
 apply rare_cost r h.other hz hh (cosets axes ps O t)
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  exact hl z hz'
 intro z hz w hw he
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 obtain ⟨w,hw',rfl⟩:=qZ7.mp hw
 funext i
 have hc:=first_coset (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
  (ht z hz' i).1 ((hs z hz').right i _) ((hs w hw').right i _)
 have hc':=cls_eq.mpr ((val (ps i)).map_sub_le
  ((hs z hz').right i (t i)) ((hs w hw').right i (t i)))
 exact congrArg₂ (· - ·) hc' hc
lemma second_light (r:Regular P C H) (h:Both P H A)
  (hz:1024≤Z) (hh:Z^4≤ H)
  (hs:∀ z∈A,Ends axes ps O M z) (ht:∀ z∈A,Level axes ps O t z)
  (hl:∀ z∈A,¬weighty P (cosets axes ps O t) (Z^8) z.2.1):
  (A.card:ℝ)≤Local.scale P C/Z:=by
 rw [← qZ13 _ Cells.flip_inj]
 apply rare_target r h.flip hz hh (cosets axes ps O t)
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  exact hl z hz'
 intro z hz w hw he
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 obtain ⟨w,hw',rfl⟩:=qZ7.mp hw
 unfold Cells.flip at he
 rw [backwards_motion (opposite_mem (h.direct.all hz')),
  backwards_motion (opposite_mem (h.direct.all hw'))] at he
 funext i
 exact next_coset (z:=z) (r:=w) (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
  (ht z hz' i).1 ((hs z hz').left i _) ((hs w hw').left i _)
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {F:SF} {C H J K Z B M v w:ℝ} {a:ℕ} {b:Bool} {p:Place F.K} {x y:ℂ} {D E:Finset Seg} {A:Finset Cmp} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
variable {r:Cmp} {t:O→Bool}
set_option maxHeartbeats 1600000 in
lemma level_cost (r:Regular P C H) (h:Both P H A)
  (hz:1024≤Z) (hh:(Z^17)^4≤ H) (hp:2*M^9204*(Z^17)^8≤Classes.prodP ps O)
  (hs:∀ z∈A,Ends axes ps O M z) (ht:∀ z∈A,Level axes ps O t z):
  (A.card:ℝ)≤3*(Local.scale P C/Z):=by
 have hz₁:1≤Z:=by linarith
 have hz':0 < Z:=by linarith
 have hg:Z≤Z^17:=qZ30 hz₁ (by decide)
 have h₄:Z^4≤ H:=(qZ10 hz'.le hg _).trans hh
 let f:=cosets axes ps O t
 let p:=weighty P f (Z^8)
 let e:=Local.scale P C/Z
 have hn:=scale_nn P r.pos
 have hh':(A.card:ℝ)≤e+(e+e):=by
  apply Classes.card_or (D:=A) (x:=e) (y:=e+e) (fun z=> ¬p z.1.1) (fun z=> p z.1.1) (fun z _=> or_comm.mp (Classical.em (p z.1.1)))
  ·exact fun _ hB h₁=> first_light r (h.mono hB) hz h₄
    (fun _ hx=> hs _ (hB hx)) (fun _ hx=> ht _ (hB hx)) h₁
  intro B hB h₁
  apply Classes.card_or (D:=B) (x:=e) (y:=e) (fun z=> ¬p z.2.1) (fun z=> p z.2.1) (fun z _=> or_comm.mp (Classical.em (p z.2.1)))
  ·exact fun _ hE h₂=> second_light r (h.mono (hE.trans hB)) hz h₄
    (fun _ hx=> hs _ (hB (hE hx))) (fun _ hx=> ht _ (hB (hE hx))) h₂
  intro D hD h₂
  have hc:=occupied_card r.nonempty f (by positivity:0≤Z^8)
  let J:=occupied P f (Z^8)
  have hj:((J ×ˢ J).card:ℝ)≤Z^8*Z^8:=by
   rw [qZ15,Nat.cast_mul]
   exact qZ28 hc hc (Nat.cast_nonneg _) (by positivity)
  apply (Spatial.count_by (I:=J ×ˢ J) (f:=fun z:Cmp=> (f z.1.1,f z.2.1))
   (M:=Local.scale P C/(Z^17)) ?_ hj (by positivity) ?_).trans
  ·unfold e
   exact le_of_eq (by field_simp)
  ·intro z hz
   have hy:=h.direct.sides.inside z (hB (hD hz))
   exact qZ3.mpr ⟨qZ2.mpr ⟨qZ5 _ hy.1,h₁ _ (hD hz)⟩,
    qZ2.mpr ⟨qZ5 _ hy.2,h₂ _ hz⟩⟩
  intro E hE he
  have he':=hE.trans (hD.trans hB)
  exact tagged_cost r (h.direct.mono he') (hz.trans hg) hh hp
   (fun _ hx=> hs _ (he' hx)) (fun _ hx=> ht _ (he' hx))
   (fun z hz w hw=> Prod.mk.inj (he z hz w hw))
 exact hh'.trans_eq (by unfold e; ring)
lemma dichotomy (ho:2*a≤O.card) (p q:ι→Prop)
  (hc:∀ i∈O,p i ∨ q i):
  ∃ D∈O.powersetCard a,(∀ i∈D,p i) ∨ (∀ i∈D,q i):=by
 by_cases h:a≤(O.filter p).card
 ·obtain ⟨D,hD,hd⟩:=exists_subset_card_eq h
  exact ⟨D,qZ40.mpr ⟨hD.trans (qZ4 ..),hd⟩,
   Or.inl (fun i hi=> (qZ2.mp (hD hi)).2)⟩
 have h':a≤(O.filter fun i=> ¬p i).card:=by
  have:=qZ22 (s:=O) p
  omega
 obtain ⟨D,hD,hd⟩:=exists_subset_card_eq h'
 refine ⟨D,qZ40.mpr ⟨hD.trans (qZ4 ..),hd⟩,Or.inr ?_⟩
 intro i hi
 obtain ⟨hi,hpi⟩:=qZ2.mp (hD hi)
 exact (hc i hi).resolve_left hpi
def Out (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (x:ℂ):=
 ∀ i∈O,x∈(axes i).bad (ps i) P
lemma Out.sub (h:Out axes ps O x) (ho:O'⊆O):Out axes ps O' x:=
 fun _ hi=> h _ (ho hi)
lemma alternatives (ho:2*a≤O.card) (hz:z∈all P) (hx:Out axes ps O z.1.1):
  ∃ D∈O.powersetCard a,∃ t:D→Bool,Rising axes ps D t z ∨ Level axes ps D t z:=by
 let v i b:=val (ps i) ((axes i b).coeff (axes i b) (ofPair z))
 have h:∀ i∈O,(∃ b,1 < v i b) ∨ (∃ b,v i b=1∧
   1 < val (ps i) ((axes i b).atPt z.1.1)):=by
  intro i hi
  by_cases ht:Classes.Straight (axes i) (ps i) false (ofPair z)
  ·obtain ⟨b,hb⟩:=(Pair.bad_iff.mp (hx i hi)).2
   exact Or.inr ⟨b,ht b,hb⟩
  obtain ⟨b,hb,_⟩:=Classes.tilt_cases (movable hz) (Subset.refl _) ht
  exact Or.inl ⟨b,hb⟩
 obtain ⟨D,hd,hD|hD⟩:=dichotomy ho _ _ h
 ·exact ⟨D,hd,fun i=> (hD i i.property).choose,Or.inl fun i=> (hD i i.property).choose_spec⟩
 ·exact ⟨D,hd,fun i=> (hD i i.property).choose,Or.inr fun i=> (hD i i.property).choose_spec⟩
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P W:Finset ℂ} {F:SF} {C H K Z B M:ℝ} {n a:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D E:Finset Seg} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι}
lemma sublists_card (hn:O.card≤n) (a:ℕ):
  ((O.powersetCard a).card:ℝ)≤(2:ℝ)^n:=by
 have he:O.powersetCard a⊆O.powerset:=
  fun _ hx=> qZ41.mpr (qZ40.mp hx).1
 apply (Nat.cast_le.mpr (qZ6 he)).trans
 rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
 exact qZ8 (by norm_num) hn
lemma choices_le (hn:O.card≤n):(2:ℝ)^O.card≤overhead n:=
 (qZ8 (by norm_num:(1:ℝ)≤2) (show O.card≤2*n by omega)).trans
  (qZ10 (by norm_num) (by norm_num) _)
lemma choices_prod (n:ℕ):(2:ℝ)^n*2^n≤overhead n:=by
 unfold overhead
 rw [← pow_add,← two_mul]
 gcongr
 norm_num
set_option maxHeartbeats 1600000 in
lemma prescribed (r:Regular P C H) (h:Both P H A)
  (hz:1024≤Z) (hh:(Z^17)^4≤ H)
  (hp:∀ D∈O.powersetCard a,2*M^9204*(Z^17)^8≤Classes.prodP ps D)
  (ho:2*a≤O.card) (hn:O.card≤n)
  (hs:∀ z∈A,Ends axes ps O M z) (hx:∀ z∈A,Out axes ps O z.1.1):
  (A.card:ℝ)≤overhead n*(4*(Local.scale P C/Z)):=by
 have hz₁:1≤Z:=by linarith
 have hz':0 < Z:=by linarith
 have hg:Z≤Z^17:=qZ30 hz₁ (by decide)
 have h₄:Z^4≤ H:=(qZ10 hz'.le hg _).trans hh
 let e:=Local.scale P C/Z
 have he:0≤e:=div_nonneg (scale_nn _ r.pos) hz'.le
 apply (Classes.by_options (I:=O.powersetCard a) (D:=A) (X:=2^n*(4*e))
  (fun z D=> ∃ t:D→Bool,Rising axes ps D t z ∨ Level axes ps D t z)
  (fun z hz=> alternatives ho (h.direct.all hz) (hx z hz)) ?_).trans
 ·rw [← qZ23]
  exact qZ0 ((qZ0 (sublists_card hn a)
   (by positivity)).trans (choices_prod n)) (by positivity)
 intro D hd B hb ha
 have hD:=(qZ40.mp hd).1
 have hm:=(qZ6 hD).trans hn
 apply (Classes.by_options (I:=(univ:Finset (D→Bool))) (D:=B) (X:=4*e)
  (fun z t=> Rising axes ps D t z ∨ Level axes ps D t z) ?_ ?_).trans
 ·simp only [qZ67,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
   Nat.cast_pow,Nat.cast_ofNat]
  exact qZ0 (qZ8 (by norm_num) hm) (by positivity)
 ·intro z hz
  obtain ⟨t,ht⟩:=ha z hz
  exact ⟨t,mem_univ _,ht⟩
 intro t _ W hW ht
 have hf (z) (hz:z∈W):=(hs z (hb (hW hz))).sub hD
 apply (Classes.card_or (x:=e) (y:=3*e) _ _ ht ?_ ?_).trans_eq (by ring)
 ·intro E hE he
  have hp':2*M^9204*Z^8≤Classes.prodP ps D:=
   (qZ1 (qZ10 hz'.le hg _) (by positivity)).trans (hp D hd)
  exact rising_cost r (h.direct.mono (hE.trans (hW.trans hb))) hz h₄ hp'
   (fun z hz=> hf z (hE hz)) he
 ·intro E hE he
  exact level_cost r (h.mono (hE.trans (hW.trans hb))) hz hh (hp D hd)
   (fun z hz=> hf z (hE hz)) he
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {H T:ℝ} {D E:Finset Seg} {A:Finset Cmp} {s:Seg} {z:Cmp}
lemma traded (hz:z∈all P):z.swap∈all P:=by
 obtain ⟨h₁,h₂,h₃⟩:=mem_comparisons.mp hz
 exact mem_comparisons.mpr ⟨h₂,h₁,h₃.symm⟩
lemma trade_motion (hz:z∈all P):ofPair z.swap=Classes.back false (ofPair z):=by
 obtain ⟨h₁,h₂,_⟩:=mem_comparisons.mp hz
 apply eq_of_agree (qZ14.mp h₂).2.2
 ·have he:=(first z).symm
  have hh:(ofPair z.swap).act z.2.1=z.1.1:=first z.swap
  rw [hh,he]
  exact (Classes.back_left false (unit hz) z.1.1).symm
 ·have he:=(second (z:=z) (vec_ne_zero h₁)).symm
  have hh:(ofPair z.swap).act z.2.2=z.1.2:=second (z:=z.swap) (vec_ne_zero h₂)
  rw [hh,he]
  exact (Classes.back_left false (unit hz) z.1.2).symm
lemma trade_middle (hz:z∈all P) (hm:Middle P H (ofPair z)):
  Middle P H (ofPair z.swap):=by
 rw [trade_motion hz]
 have h:mass P (Classes.back false (ofPair z))=mass P (ofPair z):=
  Classes.back_num false P P (unit hz)
 exact ⟨Classes.back_unit false (unit hz),by rw [h]; exact hm.2⟩
lemma trade_both (h:Both P H A):Both P H (A.image Prod.swap):=by
 constructor
 ·constructor
  ·intro z hz
   obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
   exact traded (h.direct.all hz')
  intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  exact trade_middle (h.direct.all hz') (h.direct.mid z hz')
 constructor
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  obtain ⟨z,hz'',rfl⟩:=qZ7.mp hz'
  exact traded (z:=Cells.flip z) (h.flip.all (qZ5 Cells.flip hz''))
 intro z hz
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 obtain ⟨z,hz'',rfl⟩:=qZ7.mp hz'
 have he:=qZ5 Cells.flip hz''
 exact trade_middle (z:=Cells.flip z) (h.flip.all he) (h.flip.mid _ he)
lemma switch_both (h:Both P H A):Both P H (A.image opposite):=by
 refine ⟨h.other,?_⟩
 rw [image_image,show opposite ∘ opposite=id by rfl,image_id]
 exact h.direct
lemma ordered_compare (h:Many P H T D D) (f:ℂ→ℝ):
  ∃ A,Both P H A∧(∀ z∈A,z.1∈D∧z.2∈D∧f z.1.1≤ f z.2.1)∧
   T < 2*(A.card:ℝ):=by
 obtain ⟨A,ha,h₁,h₂,hh⟩:=h
 let q (z:Cmp):=f z.1.1≤ f z.2.1
 by_cases hq:T < 2*((A.filter q).card:ℝ)
 ·refine ⟨_,ha.mono (qZ4 q A),?_,hq⟩
  intro z hz
  obtain ⟨hz,hq⟩:=qZ2.mp hz
  exact ⟨h₁ _ hz,h₂ _ hz,hq⟩
 let E:=A.filter fun z=> ¬q z
 have he:((A.filter q).card:ℝ)+E.card=A.card:=by
  exact_mod_cast qZ22 (s:=A) q
 refine ⟨_,trade_both (ha.mono (show E⊆A from qZ4 ..)),?_,?_⟩
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  obtain ⟨hz'',hl⟩:=qZ2.mp hz'
  exact ⟨h₂ _ hz'',h₁ _ hz'',qZ34 hl⟩
 rw [qZ13 _ Prod.swap_injective]
 linarith
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U S:Finset ℂ} {F:SF} {R K M v:ℝ} {k:ℕ} {b:Bool} {x:ℂ} {D:Finset Seg} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ}
def outliers (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι) (x:ℂ):=
 I.filter fun i=> x∈(axes i).bad (ps i) P
structure Ranked (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι) (k:ℕ)
  (x:ℂ) (O:Finset ι) (v:ℝ):Prop where
 size:O.card=k
 sub:O⊆I
 out:Out axes ps O x
 low:∀ i∈O,(prime (ps i):ℝ)≤v
 fill:∀ i∈I,x∈(axes i).bad (ps i) P→(prime (ps i):ℝ)≤v→i∈O
set_option maxHeartbeats 1600000 in
lemma initial (hp:Set.InjOn (prime ∘ ps) ↑I) (hk:0 < k)
  (hx:k≤(outliers axes ps I x).card):
  ∃ O v,Ranked axes ps I k x O v:=by
 let S:=outliers axes ps I x
 let q (i:ι):ℝ:=prime (ps i)
 obtain ⟨O,hO,hmin⟩:=exists_min_image (S.powersetCard k) (fun D=> ∑ i∈D,q i)
  (powersetCard_nonempty.mpr hx)
 obtain ⟨hs,ho⟩:=qZ40.mp hO
 obtain ⟨j,hj,hmax⟩:=exists_max_image O q (card_pos.mp (ho.symm ▸ hk))
 have hsub:O⊆I:=hs.trans (qZ4 ..)
 refine ⟨O,q j,ho,hsub,fun i hi=> (qZ2.mp (hs hi)).2,hmax,?_⟩
 intro i hi he hle
 by_contra hn
 have h':i ∉ O.erase j:=notMem_mono (erase_subset ..) hn
 have ht:insert i (O.erase j)∈S.powersetCard k:=by
  refine qZ40.mpr ⟨insert_subset (qZ2.mpr ⟨hi,he⟩)
   ((erase_subset ..).trans hs),?_⟩
  rw [card_insert_of_notMem h',card_erase_of_mem hj,ho]
  omega
 have hm:=hmin _ ht
 rw [sum_insert h'] at hm
 have hl:q i≤q j:=hle
 have heq:q i=q j:=by linarith [sum_erase_add O q hj]
 have heq':prime (ps i)=prime (ps j):=Nat.cast_injective (R:=ℝ) heq
 exact hn ((hp hi (hsub hj) heq').symm ▸ hj)
lemma first_lists (hp:Set.InjOn (prime ∘ ps) ↑I) (hk:0 < k)
  (h:∀ x∈U,k≤(outliers axes ps I x).card):
  ∃ (L:ℂ→ Finset ι) (f:ℂ→ℝ),∀ x∈U,Ranked axes ps I k x (L x) (f x):=by
 have h' (x):∃ O v,x∈U→Ranked axes ps I k x O v:=by
  by_cases hx:x∈U
  ·obtain ⟨O,v,hv⟩:=initial hp hk (h x hx)
   exact ⟨O,v,fun _=> hv⟩
  ·exact ⟨∅,0,fun hu=> (hx hu).elim⟩
 choose L f hf using h'
 exact ⟨L,f,hf⟩
lemma large_product (hx:s.1∈(axes i).bad (ps i) P)
  (hy:s.2∈partner axes ps O M s.1) (hi:i∈O):
  1 < (axes i).product (ps i) s:=by
 obtain ⟨_,b,hb⟩:=Pair.bad_iff.mp hx
 have hm (b:Bool):=inside_axis hi b s.2 (safe_inside (partner_safe hy))
 rw [Pair.both (axes i) (ps i) b]
 have hq:1≤val (ps i) ((axes i (!b)).delta s):=by
  by_cases h:val (ps i) ((axes i (!b)).atPt s.1)≤1
  ·exact le_of_not_gt fun he=> partner_ne hy hi (!b)
    ((red_iff (hm (!b)) h).mpr he).symm
  exact (far_delta (lt_of_not_ge h) (hm (!b))).le
 have he:=mul_le_mul_right hq (val (ps i) ((axes i b).delta s))
 rw [mul_one] at he
 exact lt_of_lt_of_le (far_delta hb (hm b)) he
def SortedPair (L:ℂ→ Finset ι) (f:ℂ→ℝ) (axes:ι→Pair P F) (ps:ι→Place F.K)
  (M:ℝ) (U:Finset ℂ) (s:Seg):=
 s.1∈U∧s.2∈U∧f s.1≤ f s.2∧s.2∈partner axes ps (L s.1) M s.1
def Ordered (L:ℂ→ Finset ι) (f:ℂ→ℝ) (axes:ι→Pair P F) (ps:ι→Place F.K)
  (M:ℝ) (U:Finset ℂ) (z:Cmp):=
 SortedPair L f axes ps M U z.1∧SortedPair L f axes ps M U z.2∧f z.1.1≤ f z.2.1
lemma Ordered.overlap (h:Ordered L f axes ps M U z)
  (hl:∀ x∈U,Ranked axes ps I k x (L x) (f x))
  (hz:z∈all P) (hi:i∈L z.1.1):
  i∈L z.2.1 ∨ i∈L z.2.2:=by
 have h₁:=hl _ h.1.1
 have h₂:=hl _ h.2.1.1
 have h₃:=hl _ h.2.1.2.1
 have he:=large_product (s:=z.1) (h₁.out i hi) h.1.2.2.2 hi
 rw [Pair.product_eq _ _ hz] at he
 have hf:=(h₁.low _ hi).trans h.2.2
 obtain ⟨ha,hb,-⟩:=qZ14.mp (mem_comparisons.mp hz).2.1
 by_contra! hh
 exact he.not_ge (Pair.product_le (qZ3.mpr
  ⟨Classical.byContradiction fun h'=> hh.1 (h₂.fill _ (h₁.sub hi) (qZ24.mpr ⟨ha,h'⟩) hf),
   Classical.byContradiction fun h'=> hh.2 (h₃.fill _ (h₁.sub hi) (qZ24.mpr ⟨hb,h'⟩)
    (hf.trans h.2.1.2.2.1))⟩))
lemma Ordered.one_inside (h:Ordered L f axes ps M U z)
  (hl:∀ x∈U,Ranked axes ps I k x (L x) (f x))
  (hz:z∈all P) (hi:i∈L z.1.1):
  z.2.1∈(axes i).common (ps i) P ∨ z.2.2∈(axes i).common (ps i) P:=by
 refine or_iff_not_imp_left.mpr fun he=> ?_
 have hx:=(qZ14.mp (mem_comparisons.mp hz).2.1).1
 have h₁:=hl _ h.1.1
 have hi':=(hl _ h.2.1.1).fill i (h₁.sub hi) (qZ24.mpr ⟨hx,he⟩)
  ((h₁.low _ hi).trans h.2.2)
 exact (qZ2.mp (safe_inside (partner_safe h.2.1.2.2.2))).2 _ hi'
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M u v w:ℝ} {k m n:ℕ} {b:Bool} {p:Place F.K} {x y:ℂ} {D E:Finset Seg} {g:Motion} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {L:ℂ→ Finset ι}
structure Budget (I:Finset ι) (n:ℕ) (u v R B N:ℝ):Prop where
 places:(I.card:ℝ)≤B
 list:(n:ℝ)+1≤B
 count:B^(n+1)*B^(2*n)≤N
 slack:1000*overhead n*v≤u
 save:16≤v
 gain:u^4≤R
namespace Budget
variable (q:Budget I n u v R B N)
include q
lemma b1:1≤B:=by linarith [q.list,Nat.cast_nonneg (α:=ℝ) n]
lemma bp:0 < B:=by linarith [q.b1]
lemma vp:0 < v:=by linarith [q.save]
lemma ample:1000*v≤u:=
 (qZ0 (show 1000≤1000*overhead n by linarith [overhead_one n])
  q.vp.le).trans q.slack
lemma area:32*v^2≤R:=by
 have h:1≤u:=by linarith [q.save,q.ample]
 have:=q.vp
 have ht:=qZ10 (by positivity) q.ample 2
 exact (show 32*v^2≤u^2 by nlinarith).trans
  ((qZ8 h (by decide)).trans q.gain)
lemma range_bound (h:∀ x∈U,L x⊆I∧(L x).card≤n):
  ((U.image L).card:ℝ)≤B^(n+1):=by
 have hs:U.image L⊆Classes.shortLists I n:=by
  intro D hd
  obtain ⟨x,hx,rfl⟩:=qZ7.mp hd
  exact Classes.mem_shortLists (h x hx).1 (Nat.cast_le.mpr (h x hx).2)
 have ht:=Classes.card_shortLists q.b1 q.places (n:ℝ)
 rw [Nat.floor_natCast,Nat.cast_add,Nat.cast_one] at ht
 apply (Nat.cast_le.mpr (qZ6 hs)).trans (ht.trans ?_)
 rw [pow_succ',mul_comm B]
 have:=q.bp
 exact (qZ0 q.list (by positivity)).trans_eq (mul_comm ..)
variable (c:Campaign P I ps C H R Y J N K Q Z B M k m n)
include c
local instance resCount (p:Place F.K):Fintype (Res p):=Fintype.ofFinite _
lemma label_bound (ho:O⊆I) (hn:O.card≤n):
  (Fintype.card (∀ i:O × Bool,Res (ps i.1)):ℝ)≤B^(2*n):=by
 have:=q.bp
 rw [Fintype.card_pi,Nat.cast_prod]
 apply (Finset.prod_le_prod (g:=fun _=> B) (fun _ _=> Nat.cast_nonneg _) ?_).trans
 ·rw [prod_const,qZ67,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  exact qZ8 q.b1 (by omega)
 intro i hi
 rw [← Nat.card_eq_fintype_card,FP.card_res]
 exact c.norm _ (ho i.1.property)
set_option maxHeartbeats 1600000 in
lemma partner_count (h:∀ x∈U,L x⊆I∧(L x).card≤n):
  ((U.image (fun x=> partner axes ps (L x) M x)).card:ℝ)≤N:=by
 have:=q.bp
 apply (Spatial.image_by _ (q.range_bound h) (by positivity:0≤B^(2*n)) ?_).trans q.count
 intro W hw he
 obtain rfl|⟨x,hx⟩:=qZ38 W
 ·rw [image_empty,qZ49,Nat.cast_zero]; positivity
 let O:=L x
 let g (x:ℂ) (i:O × Bool):=(axes i.1 (i.2)).residue (ps i.1) x
 have hg:=(Nat.cast_le.mpr (card_le_univ (W.image g))).trans
  (q.label_bound c (h _ (hw hx)).1 (h _ (hw hx)).2)
 apply (Spatial.image_by _ hg (by norm_num:(0:ℝ)≤1) ?_).trans_eq (mul_one _)
 intro S hs hf
 apply Nat.cast_le_one.mpr
 apply card_le_one.mpr
 intro p hp p' hp'
 obtain ⟨y,hy,rfl⟩:=qZ7.mp hp
 obtain ⟨z,hz,rfl⟩:=qZ7.mp hp'
 rw [he y (hs hy) x hx,he z (hs hz) x hx]
 have hm (i) (hi:i∈O) (b):
   (axes i b).residue (ps i) y=(axes i b).residue (ps i) z:=
  congrFun (hf y hy z hz) (⟨i,hi⟩,b)
 ext w
 simp only [partner,qZ2]
 refine and_congr_right fun _=> forall_congr' fun i=> forall_congr' fun hi=>
  forall_congr' fun b=> ?_
 rw [hm i hi b]
def roads (axes:ι→Pair P F) (ps:ι→Place F.K) (L:ℂ→ Finset ι)
  (M:ℝ) (U V:Finset ℂ):=
 (U ×ˢ V).filter fun s=> s.2∈partner axes ps (L s.1) M s.1
lemma tiles (h:∀ x∈U,L x⊆I∧(L x).card≤n):
  Tiled (roads axes ps L M U V) N:=by
 convert (Tiled.by_first (V:=V) (fun x=> partner axes ps (L x) M x) (fun E y=> y∈E)).mono
  (q.partner_count c h) using 1
 ext
 simp [roads]
end Budget
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M u v:ℝ} {k m n a:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ}
namespace Budget
variable (q:Budget I n u v R B N) (c:Campaign P I ps C H R Y J N K Q Z B M k m n) (d:GoodList I ps axes u n)
include q c d
lemma missing (hv:V⊆P) (hv':(P.card:ℝ)≤4*v*V.card)
  (ho:O⊆I) (hn:O.card≤n) (x:ℂ):
  ((V \ partner axes ps O M x).card:ℝ)≤V.card/2:=by
 have hu:=d.up
 have hf:=c.partner_loss d ho hn q.gain x
 have hm:V \ partner axes ps O M x⊆P \ partner axes ps O M x:=
  sdiff_subset_sdiff hv (Subset.refl _)
 apply (Nat.cast_le.mpr (qZ6 hm)).trans (hf.trans ?_)
 rw [← qZ11,qZ21 hu]
 have hh:0≤overhead n:=by linarith [overhead_one n]
 calc
  _≤5*overhead n*(4*v*V.card):=by gcongr
  _=V.card/2*(40*overhead n*v):=by ring
  _≤_:=qZ1 (by nlinarith [q.vp,q.slack]) (by positivity)
set_option maxHeartbeats 1600000 in
lemma many (hu:U⊆P) (hv:V⊆P) (hu':(P.card:ℝ)≤4*v*U.card)
  (hv':(P.card:ℝ)≤4*v*V.card) (h:∀ x∈U,L x⊆I∧(L x).card≤n):
  Many P H (Local.scale P C/Y) (roads axes ps L M U V) (roads axes ps L M U V):=by
 let D:=roads axes ps L M U V
 have hd:D⊆U ×ˢ V:=qZ4 ..
 have he:(((U ×ˢ V) \ D).card:ℝ)≤U.card*((V.card:ℝ)/2):=by
  apply Spatial.count_by (f:=Prod.fst) (I:=U) (fun _ hs=>
   (qZ3.mp (qZ24.mp hs).1).1) le_rfl (by positivity)
  intro W hw hf
  obtain rfl|⟨s,hs⟩:=qZ38 W
  ·rw [qZ49,Nat.cast_zero]; positivity
  have hx:=(qZ3.mp (qZ24.mp (hw hs)).1).1
  apply le_trans _ (q.missing c d hv hv' (h _ hx).1 (h _ hx).2 s.1)
  apply Nat.cast_le.mpr
  apply qZ16 Prod.snd
  ·intro y hy
   obtain ⟨hy',hne⟩:=qZ24.mp (hw hy)
   apply qZ24.mpr
   refine ⟨(qZ3.mp hy').2,?_⟩
   rw [← hf _ hy _ hs]
   exact fun h'=> hne (qZ2.mpr ⟨hy',h'⟩)
  exact fun _ ha _ hb h=> Prod.ext (hf _ ha _ hb) h
 have ht:(((U ×ˢ V) \ D).card:ℝ)+D.card=(U.card:ℝ)*V.card:=by
  exact_mod_cast (qZ18 hd).trans (qZ15 ..)
 have hl:(U.card:ℝ)*V.card≤2*D.card:=by linarith
 apply c.stage.compare (q.tiles c h) (hd.trans (product_subset_product hu hv))
 have hv₀:=q.vp
 calc
  _≤4*v*U.card*(4*v*V.card):=by rw [sq]; gcongr
  _=16*v^2*((U.card:ℝ)*V.card):=by ring
  _≤16*v^2*(2*D.card):=by gcongr
  _=32*v^2*D.card:=by ring
  _≤R*D.card:=qZ0 q.area (by positivity)
set_option maxHeartbeats 1600000 in
lemma ordered (hu:U⊆P) (hu':(P.card:ℝ)≤2*v*U.card)
  (hl:∀ x∈U,Ranked axes ps I a x (L x) (f x)) (hn:a≤n):
  ∃ A,Both P H A∧(∀ z∈A,Ordered L f axes ps M U z)∧
   Local.scale P C/Y < 2*(A.card:ℝ):=by
 have hv:=q.vp
 have hU:U.Nonempty:=by
  by_contra h'
  rw [qZ63.mp h',qZ49,Nat.cast_zero,mul_zero] at hu'
  exact c.stage.np.not_ge hu'
 obtain ⟨t,ht⟩:=exists_median hU f
 let X:=U.filter fun x=> f x≤t
 let Y₁:=U.filter fun x=> t≤ f x
 have hs:X⊆U:=qZ4 ..
 have ht':Y₁⊆U:=qZ4 ..
 have hX:(P.card:ℝ)≤4*v*X.card:=hu'.trans
  ((qZ1 ht.below (by positivity)).trans_eq (by unfold X;ring))
 have hY:(P.card:ℝ)≤4*v*Y₁.card:=hu'.trans
  ((qZ1 ht.above (by positivity)).trans_eq (by unfold Y₁;ring))
 have h (x) (hx:x∈X):L x⊆I∧(L x).card≤n:=
  ⟨(hl _ (hs hx)).sub,(hl _ (hs hx)).size.le.trans hn⟩
 have he (s) (h:s∈roads axes ps L M X Y₁):SortedPair L f axes ps M U s:=by
  obtain ⟨h,h'⟩:=qZ2.mp h
  obtain ⟨ha,hb⟩:=qZ3.mp h
  exact ⟨hs ha,ht' hb,(qZ2.mp ha).2.trans (qZ2.mp hb).2,h'⟩
 obtain ⟨A,ha,hA,hc⟩:=ordered_compare (q.many c d (hs.trans hu) (ht'.trans hu) hX hY h) f
 exact ⟨A,ha,fun z hz=> ⟨he _ (hA z hz).1,he _ (hA z hz).2.1,(hA z hz).2.2⟩,hc⟩
end Budget
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W:Finset ℂ} {F:SF} {C H Y K B M T:ℝ} {n a l:ℕ} {b:Bool} {X:Axis P F b} {x:ℂ} {D:Finset Seg} {A:Finset Cmp} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ}
def records (P U:Finset ℂ) (L:ℂ→ Finset ι) (I:Finset ι) (l:ℕ) (Y:ℝ):=
 (I.powersetCard l).filter fun D=> P.card/Y^40≤((U.filter fun x=> D⊆L x).card:ℝ)
def noted (T:Finset (Finset ι)) (L:ℂ→ Finset ι) (x:ℂ):=∃ D∈T,D⊆L x
set_option maxHeartbeats 1600000 in
lemma record_count (hp:0 < P.card) (hu:U⊆P)
  (hl:∀ x∈U,(L x).card≤n) (hy:overhead n≤Y) (I:Finset ι) (l:ℕ):
  ((records P U L I l Y).card:ℝ)≤Y^41:=by
 let T:=records P U L I l Y
 have hy':0 < Y:=by linarith [overhead_one n]
 have hp':0 < (P.card:ℝ):=by exact_mod_cast hp
 have hb:(T.card:ℝ)*(P.card/Y^40)≤(P.card:ℝ)*Y:=by
  calc
   _=∑ _∈T,(P.card:ℝ)/Y^40:=by rw [qZ29,nsmul_eq_mul]
   _≤∑ D∈T,((U.filter fun x=> D⊆L x).card:ℝ):=
    qZ12 fun _ hd=> (qZ2.mp hd).2
   _=∑ x∈U,((T.filter fun D=> D⊆L x).card:ℝ):=by
    convert Spatial.swap_counts T U (fun D x=> D⊆L x) using 1 <;> congr!
   _≤∑ _∈U,Y:=by
    refine qZ12 fun x hx=> ?_
    have hs:(T.filter fun D=> D⊆L x)⊆(L x).powerset:=
      fun _ h=> qZ41.mpr (qZ2.mp h).2
    apply (Nat.cast_le.mpr (qZ6 hs)).trans
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact (choices_le (hl _ hx)).trans hy
   _≤_:=by
    rw [qZ29,nsmul_eq_mul]
    exact qZ0 (Nat.cast_le.mpr (qZ6 hu)) hy'.le
 apply qZ9 _ (by positivity:0 < (P.card:ℝ)/Y^40)
 exact hb.trans_eq (by field_simp)
lemma two_overhead (n:ℕ):(2:ℝ)^n≤overhead n:=
 (qZ8 (by norm_num:(1:ℝ)≤2) (show n≤2*n by omega)).trans
  (qZ10 (by norm_num) (by norm_num) _)
def shares (L:ℂ→ Finset ι) (l:ℕ) (s:Seg):=
 ∃ D∈(L s.1).powersetCard l,D⊆L s.2
set_option maxHeartbeats 1600000 in
lemma shares_bound (hu:U⊆V) (hv:V⊆P)
  (hl:∀ x∈U,L x⊆I∧(L x).card≤n)
  (hn:∀ x∈U,¬noted (records P V L I l Y) L x) (hy:overhead n≤Y):
  (((U ×ˢ U).filter (shares L l)).card:ℝ)*(Y^2)^8≤(P.card:ℝ)^2:=by
 have hy₁:1≤Y:=(overhead_one n).trans hy
 have hy':=zero_lt_one.trans_le hy₁
 have hb:(((U ×ˢ U).filter (shares L l)).card:ℝ)≤P.card*(Y*(P.card/Y^40)):=by
  apply Spatial.count_by (f:=Prod.fst) (I:=P)
   (fun _ hs=> hv (hu (qZ3.mp (qZ2.mp hs).1).1)) le_rfl (by positivity)
  intro B hb hf
  obtain rfl|⟨s,hs⟩:=qZ38 B
  ·rw [qZ49,Nat.cast_zero]; positivity
  have hx:=(qZ3.mp (qZ2.mp (hb hs)).1).1
  have he:=hl _ hx
  apply (Classes.by_options (I:=(L s.1).powersetCard l) (D:=B)
   (X:=P.card/Y^40) (fun t D=> D⊆L t.2) ?_ ?_).trans
  ·exact qZ0 ((sublists_card he.2 l).trans
    (two_overhead n |>.trans hy)) (by positivity)
  ·intro t ht
   rw [← hf _ ht _ hs]
   exact (qZ2.mp (hb ht)).2
  intro D hd W hw h
  obtain ⟨hd₁,hd₂⟩:=qZ40.mp hd
  have hc:((V.filter fun x=> D⊆L x).card:ℝ)≤P.card/Y^40:=
   qZ34 fun h'=> hn s.1 hx ⟨D,qZ2.mpr
    ⟨qZ40.mpr ⟨hd₁.trans he.1,hd₂⟩,h'⟩,hd₁⟩
  apply le_trans _ hc
  apply Nat.cast_le.mpr
  apply qZ16 Prod.snd
  ·exact fun t ht=> qZ2.mpr
    ⟨hu (qZ3.mp (qZ2.mp (hb (hw ht))).1).2,h t ht⟩
  exact fun _ h₁ _ h₂ h=> Prod.ext (hf _ (hw h₁) _ (hw h₂)) h
 apply (qZ0 hb (by positivity)).trans
 calc
  _=(P.card:ℝ)^2*(Y^17/Y^40):=by ring
  _≤_:=qZ60 (by positivity)
   ((div_le_one (by positivity)).mpr (qZ8 hy₁ (by decide)))
set_option maxHeartbeats 1600000 in
lemma rare_records (r:Regular P C H) (ha:Both P H A)
  (hl:∀ x∈U,Ranked axes ps I (8*a) x (L x) (f x))
  (ho:∀ z∈A,Ordered L f axes ps M U z)
  (hu:U⊆V) (hv:V⊆P) (hn:8*a≤n)
  (hf:∀ x∈U,¬noted (records P V L I (4*a) Y) L x)
  (hl₀:overhead n≤Y) (hy:1024≤Y) (hh:(Y^2)^4≤ H):
  (A.card:ℝ)≤2*(Local.scale P C/Y^2):=by
 let D:=(U ×ˢ U).filter (shares L (4*a))
 have hs:D⊆P ×ˢ P:=
  (qZ4 ..).trans (product_subset_product (hu.trans hv) (hu.trans hv))
 have hD:=shares_bound hu hv (fun x hx=> ⟨(hl x hx).sub,(hl x hx).size.le.trans hn⟩) hf hl₀
 have hY:1024≤Y^2:=hy.trans (qZ30 (by linarith) (by decide))
 have he (z) (hz:z∈A):left z∈D ∨ left (opposite z)∈D:=by
  have h:=ho _ hz
  have h':2*(4*a)≤(L z.1.1).card:=by rw [(hl _ h.1.1).size]; omega
  obtain ⟨O,hd,hO|hO⟩:=dichotomy h' _ _ (fun i hi=> h.overlap hl (ha.direct.all hz) hi)
  ·exact Or.inl (qZ2.mpr ⟨qZ3.mpr ⟨h.1.1,h.2.1.1⟩,O,hd,fun i hi=> hO i hi⟩)
  ·exact Or.inr (qZ2.mpr ⟨qZ3.mpr ⟨h.1.1,h.2.1.2.1⟩,O,hd,fun i hi=> hO i hi⟩)
 rw [two_mul]
 apply Classes.card_or _ _ he
 ·exact fun _ hb h=> single_part r (ha.direct.mono hb) hs h hY hh hD
 intro B hb h
 rw [← qZ13 _ opposite_injective]
 apply single_part r (ha.mono hb).other hs _ hY hh hD
 intro z hz
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 exact h z hz'
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U:Finset ℂ} {F:SF} {C H Y K B M:ℝ} {n a:ℕ} {b:Bool} {X:Axis P F b} {x:ℂ} {D:Finset Seg} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ} {T₀:Finset (Finset ι)}
structure Cutoffs (I:Finset ι) (ps:ι→Place F.K) (M Y H:ℝ) (n a:ℕ):Prop where
 base:1024≤Y
 factor:overhead n≤Y
 length:8*a≤n
 pos:0 < a
 height:((Y^64)^17)^4≤ H
 prices:∀ D⊆I,D.card=a→2*M^9204*((Y^64)^17)^8≤Classes.prodP ps D
namespace Cutoffs
variable (t:Cutoffs I ps M Y H n a)
include t
lemma yp:0 < Y:=by linarith [t.base]
lemma y1:1≤Y:=by linarith [t.base]
lemma small_height:(Y^2)^4≤ H:=by
 have hy:=t.yp
 have h:Y^2≤Y^64:=qZ8 t.y1 (by decide)
 exact (qZ10 (by positivity)
  (h.trans (qZ30 (qZ37 t.y1) (by decide))) _).trans t.height
lemma cost (r:Regular P C H) (ha:Both P H A)
  (ho:O⊆I) (hn:O.card=2*a)
  (hs:∀ z∈A,Ends axes ps O M z) (hx:∀ z∈A,Out axes ps O z.1.1):
  (A.card:ℝ)≤Y*(4*(Local.scale P C/Y^64)):=by
 have hp (D) (hd:D∈O.powersetCard a):=
  t.prices D ((qZ40.mp hd).1.trans ho) (qZ40.mp hd).2
 have hh:1024≤Y^64:=t.base.trans (qZ30 t.y1 (by decide))
 have h:=t.length
 have hy:=t.yp
 have he:=scale_nn P r.pos
 exact (prescribed (n:=n) r ha hh t.height hp hn.ge (by omega) hs hx).trans
  (qZ0 t.factor (by positivity))
lemma either (r:Regular P C H) (ha:Both P H A)
  (ho:O⊆I) (hn:O.card=2*a)
  (hs:∀ z∈A,Ends axes ps O M z ∨ Ends axes ps O M (opposite z))
  (hx:∀ z∈A,Out axes ps O z.1.1):
  (A.card:ℝ)≤2*(Y*(4*(Local.scale P C/Y^64))):=by
 rw [two_mul]
 apply Classes.card_or _ _ hs
 ·exact fun _ hb h=> t.cost r (ha.mono hb) ho hn h (fun z hz=> hx _ (hb hz))
 intro B hb h
 rw [← qZ13 _ opposite_injective]
 apply t.cost r (switch_both (ha.mono hb)) (axes:=axes) ho hn
 ·intro z hz
  obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
  exact h z hz'
 intro z hz
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 exact hx z (hb hz')
set_option maxHeartbeats 1600000 in
lemma on_record (r:Regular P C H) (ha:Both P H A)
  (hl:∀ x∈U,Ranked axes ps I (8*a) x (L x) (f x))
  (ho:∀ z∈A,Ordered L f axes ps M U z)
  (hs:O⊆I) (hn:O.card=4*a) (hx:∀ z∈A,O⊆L z.1.1):
  (A.card:ℝ)≤Y*(2*(Y*(4*(Local.scale P C/Y^64)))):=by
 apply (Classes.by_options (D:=A) (I:=O.powersetCard (2*a))
  (X:=2*(Y*(4*(Local.scale P C/Y^64))))
  (fun z D=> Ends axes ps D M z ∨ Ends axes ps D M (opposite z)) ?_ ?_).trans
 ·have h:=t.length
  have hy:=t.yp
  have he:=scale_nn P r.pos
  exact qZ0 ((sublists_card (n:=n) (O:=O) (by omega) _).trans
   ((two_overhead n).trans t.factor)) (by positivity)
 ·intro z hz
  have h:=ho z hz
  have hp:2*(2*a)≤O.card:=by omega
  have he (D:Finset ι) (hD:D∈O.powersetCard (2*a)):=
   safe_anti ((qZ40.mp hD).1.trans (hx z hz)) (partner_safe h.1.2.2.2)
  obtain ⟨D,hd,hD|hD⟩:=dichotomy hp _ _
   (fun i hi=> h.one_inside hl (ha.direct.all hz) (hx z hz hi))
  ·have hy:=(qZ14.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).1
   exact ⟨D,hd,Or.inr ⟨he D hd,qZ2.mpr ⟨hy,hD⟩⟩⟩
  ·have hy:=(qZ14.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).2.1
   exact ⟨D,hd,Or.inl ⟨he D hd,qZ2.mpr ⟨hy,hD⟩⟩⟩
 intro D hd B hb he
 obtain ⟨hd',hn'⟩:=qZ40.mp hd
 apply t.either r (ha.mono hb) (hd'.trans hs) hn' he
 exact fun z hz=> (hl _ (ho z (hb hz)).1.1).out.sub (hd'.trans (hx z (hb hz)))
set_option maxHeartbeats 1600000 in
lemma popular (r:Regular P C H) (ha:Both P H A)
  (hl:∀ x∈U,Ranked axes ps I (8*a) x (L x) (f x))
  (ho:∀ z∈A,Ordered L f axes ps M U z)
  (hs:(T₀.card:ℝ)≤Y^41) (hn:T₀⊆I.powersetCard (4*a))
  (hx:∀ x∈U,noted T₀ L x):
  (A.card:ℝ)≤2*(Local.scale P C/Y^2):=by
 have hy:=t.yp
 have he:=scale_nn P r.pos
 apply (Classes.by_options (D:=A) (I:=T₀)
  (X:=Y*(2*(Y*(4*(Local.scale P C/Y^64)))))
  (fun z D=> D⊆L z.1.1) (fun z hz=> hx _ (ho z hz).1.1) ?_).trans
 ·apply (qZ0 hs (by positivity)).trans
  have hh:4≤Y^19:=(show 4≤Y by linarith [t.base]).trans
   (qZ30 t.y1 (by decide))
  calc
   _=2*(Local.scale P C/Y^2)*(4/Y^19):=by field_simp
   _≤_:=qZ60 (by positivity) ((div_le_one (by positivity)).mpr hh)
 intro D hd B hb h'
 obtain ⟨h₁,h₂⟩:=qZ40.mp (hn hd)
 exact t.on_record r (ha.mono hb) hl (fun z hz=> ho _ (hb hz)) h₁ h₂ h'
end Cutoffs
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T u v:ℝ} {k m n a:ℕ} {x:ℂ} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I:Finset ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ}
namespace Budget
variable (q:Budget I n u v R B N) (c:Campaign P I ps C H R Y J N K Q Z B M k m n) (d:GoodList I ps axes u n)
include q c d
variable (t:Cutoffs I ps M Y H n a)
include t
lemma few (hu:U⊆P)
  (hl:∀ x∈U,Ranked axes ps I (8*a) x (L x) (f x))
  (hc:∀ A,Both P H A→(∀ z∈A,Ordered L f axes ps M U z)→
   (A.card:ℝ)≤2*(Local.scale P C/Y^2)):
  (U.card:ℝ)≤P.card/(2*v):=by
 have hv:=q.vp
 have hy:=t.yp
 rw [qZ25 (by positivity),mul_comm]
 by_contra! hh
 obtain ⟨A,hA,he,hgt⟩:=q.ordered c d hu hh.le hl t.length
 have hl':=scale_nn P c.stage.pos
 have hY:4≤Y:=by linarith [t.base]
 apply hgt.not_ge
 calc
  _≤2*(2*(Local.scale P C/Y^2)):=by gcongr; exact hc A hA he
  _=(Local.scale P C/Y)*(4/Y):=by ring
  _≤_:=qZ60 (by positivity) ((div_le_one hy).mpr hY)
set_option maxHeartbeats 1600000 in
lemma few_total (hv:V⊆P)
  (hl:∀ x∈V,Ranked axes ps I (8*a) x (L x) (f x)):(V.card:ℝ)≤P.card/v:=by
 let T:=records P V L I (4*a) Y
 have hc:(T.card:ℝ)≤Y^41:=record_count c.stage.nonempty hv
  (fun x hx=> (hl x hx).size.le.trans t.length) t.factor I (4*a)
 have hs:T⊆I.powersetCard (4*a):=qZ4 ..
 have he:(V.card:ℝ)≤P.card/(2*v)+P.card/(2*v):=by
  apply Classes.card_or (fun x=> noted T L x) (fun x=> ¬noted T L x)
   (fun x _=> Classical.em _)
  ·intro U hu h
   have hl':=fun x hx=> hl x (hu hx)
   apply q.few c d t (hu.trans hv) hl'
   exact fun A ha ho=> t.popular c.stage.toRegular ha hl' ho hc hs h
  intro U hu h
  have hl':=fun x hx=> hl x (hu hx)
  apply q.few c d t (hu.trans hv) hl'
  exact fun A ha ho=> rare_records c.stage.toRegular ha hl' ho hu hv t.length
   h t.factor t.base t.small_height
 exact he.trans_eq (by ring)
lemma bounded_outliers:
  ∃ S⊆P,((P \ S).card:ℝ)≤P.card/v∧
   ∀ x∈S,(outliers axes ps I x).card≤8*a:=by
 let S:=P.filter fun x=> (outliers axes ps I x).card≤8*a
 refine ⟨S,qZ4 ..,?_,fun _ hx=> (qZ2.mp hx).2⟩
 have hx (x) (h:x∈P \ S):8*a≤(outliers axes ps I x).card:=by
  obtain ⟨hx,hx'⟩:=qZ24.mp h
  exact qZ34 fun he=> hx' (qZ2.mpr ⟨hx,he⟩)
 obtain ⟨L,f,hl⟩:=first_lists c.ip (Nat.mul_pos (by decide) t.pos) hx
 exact q.few_total c d t qZ26 hl
end Budget
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V:Finset ℂ} {C H Z w:ℝ} {a:ℕ} {b:Bool} {x:ℂ} {g:Motion}
namespace Energy
open Classes
variable {G:Finset Motion} {o:Bool} {α β:Type*} [DecidableEq α] [DecidableEq β] {X₁:ℂ→α} {X₂:ℂ→β} {r:ℝ} {σ:α→β}
set_option maxHeartbeats 1600000 in
lemma area_thin (hu:U⊆P) (hr:0 < r) (hz:0 < Z)
  (hs:((U.image X₁).card:ℝ)≤r)
  (ht:∀ b,((Classes.bin V X₂ b).card:ℝ)≤P.card/(r*Z^16)) (σ:α→β):
  area U V X₁ X₂ σ≤P.card/Z^8:=by
 have hm:(U.card:ℝ)≤P.card:=Nat.cast_le.mpr (qZ6 hu)
 have hh:area U V X₁ X₂ σ^2≤(U.image X₁).card*
   ∑ a∈U.image X₁,((Classes.bin U X₁ a).card:ℝ)*(Classes.bin V X₂ (σ a)).card:=by
  unfold area
  apply le_trans sq_sum_le_card_mul_sum_sq
  simp_rw [sq_sqrt (by positivity:0≤((Classes.bin U X₁ _).card:ℝ)*
   (Classes.bin V X₂ _).card)]
  exact le_rfl
 apply le_of_sq_le_sq _ (by positivity)
 apply hh.trans
 calc
  _≤r*∑ a∈U.image X₁,((Classes.bin U X₁ a).card:ℝ)*(P.card/(r*Z^16)):=by
   gcongr
   apply ht
  _=r*(U.card*(P.card/(r*Z^16))):=by rw [← sum_mul,bin_sum]
  _≤r*(P.card*(P.card/(r*Z^16))):=by gcongr
  _=_:=by field_simp
lemma aligns_sq (h:Aligns o U V X₁ X₂ g σ)
  (hu:U⊆P) (hv:V⊆P) (hr:0 < r) (hz:0 < Z)
  (hs:((U.image X₁).card:ℝ)≤r)
  (ht:∀ b,((Classes.bin V X₂ b).card:ℝ)≤P.card/(r*Z^16)):
  num o U V g^2≤4*r*num o P P g+tax o U V X₁ X₂ g*(P.card/Z^8):=by
 have hw:=area_thin hu hr hz hs ht σ
 have hn:=num_nn o U V g
 have hm:=num_mono hu hv o g
 have hp:=tax_nonneg o U V X₁ X₂ g
 have hq:0≤ area U V X₁ X₂ σ:=qZ53 fun _ _=> sqrt_nonneg _
 let x:=tax o U V X₁ X₂ g*area U V X₁ X₂ σ
 have hh:2*num o U V g*√x≤num o U V g^2+x:=by
  have hx:0≤x:=qZ42 hp hq
  nlinarith [sq_sqrt hx,qZ32 (num o U V g-√x)]
 unfold x at hh
 linarith only [qZ1 h.sqrt hn,hh,qZ1 hw hp,
  qZ28 hs hm hn hr.le]
variable (j:Board P P C Z w H o G)
include j
set_option maxHeartbeats 1600000 in
lemma align_energy (hu:U⊆P) (hv:V⊆P) (hr:0 < r)
  (hh:r*Z^8≤ H) (hs:((U.image X₁).card:ℝ)≤r)
  (ht:∀ b,((Classes.bin V X₂ b).card:ℝ)≤P.card/(r*Z^16))
  (h:∀ g∈G,∃ σ,Aligns o U V X₁ X₂ g σ):
  ∑ g∈G,num o U V g^2≤1024*Local.scale P C/(Z^4)^2:=by
 have hz:=j.zp; have hc:=j.cp; have hl:=j.lpos; have hn:=j.np
 have he (g) (hg:g∈G):=aligns_sq (h g hg).choose_spec hu hv hr hz hs ht
 apply (qZ12 he).trans
 rw [qZ45,← mul_sum,← sum_mul]
 have hx:=j.scale_pos
 have hm:=((qZ25 j.hp).mpr j.singletons).trans
  (qZ36 (by positivity) (by positivity) hh)
 calc
  _≤4*r*(128*Local.scale P C/(r*Z^8))+
    64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^8):=
   qZ44 (qZ1 hm (by positivity))
    (qZ0 (j.tax_bound hu hv X₁ X₂) (by positivity))
  _=576*Local.scale P C/(Z^4)^2:=by unfold Local.scale; field_simp; ring
  _≤_:=by gcongr; norm_num
lemma back_energy (hu:U⊆P) (hv:V⊆P) (hr:0 < r)
  (hh:r*Z^8≤ H) (hs:((U.image X₁).card:ℝ)≤r)
  (ht:∀ b,((Classes.bin V X₂ b).card:ℝ)≤P.card/(r*Z^16))
  (h:∀ g∈G,∃ σ,Aligns o U V X₁ X₂ (back o g) σ):
  ∑ g∈G,num o V U g^2≤1024*Local.scale P C/(Z^4)^2:=by
 have he (g) (hg:g∈G.image (back o)):∃ σ,Aligns o U V X₁ X₂ g σ:=by
  obtain ⟨g,hg',rfl⟩:=qZ7.mp hg
  exact h g hg'
 have hh':=align_energy j.reverse hu hv hr hh hs ht he
 rw [sum_image (back_inj o j.unit)] at hh'
 exact le_trans (le_of_eq (sum_congr rfl fun g hg=> by rw [back_num o U V (j.unit g hg)])) hh'
end Energy
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S:Finset ℂ} {C H Z w:ℝ} {b:Bool} {A:Finset Cmp} {g:Motion} {z:Cmp}
namespace Energy
open Classes
variable {G:Finset Motion} {o:Bool} {α:Type*} [DecidableEq α] {X₁:ℂ→α} {e:ℝ}
set_option maxHeartbeats 1600000 in
lemma match_count (ha:A⊆Motion.all P)
  (hs:∀ z∈A,z.1.1∈S∧z.2.1∈W∧z.1.2∈U∧z.2.2∈V):
  (A.card:ℝ)≤∑ g∈A.image ofPair,num false S W g*num false U V g:=by
 rw [qZ17 (f:=ofPair) (t:=A.image ofPair)
  (fun _ hx=> qZ5 _ hx),Nat.cast_sum]
 apply qZ12
 intro g hg
 have hh:Set.MapsTo (Prod.fst:Cmp→Seg) (A.filter fun z=> ofPair z=g)
   (hit false S W g ×ˢ hit false U V g:Finset Seg):=by
  intro z hz
  obtain ⟨hz',he⟩:=qZ2.mp hz
  obtain ⟨h₁,h₂,h₃,h₄⟩:=hs z hz'
  have h₅:=vec_ne_zero (mem_comparisons.mp (ha hz')).1
  rw [← he]
  apply qZ3.mpr
  constructor
  ·exact qZ2.mpr ⟨h₁,show (ofPair z).act z.1.1∈W by rw [first]; exact h₂⟩
  ·exact qZ2.mpr ⟨h₃,show (ofPair z).act z.1.2∈V by rw [second h₅]; exact h₄⟩
 apply (Nat.cast_le.mpr (qZ16 Prod.fst hh (source_injective ha g))).trans
 rw [qZ15,Nat.cast_mul]
 exact le_rfl
variable (j:Board P P C Z w H o G)
include j
set_option maxHeartbeats 1600000 in
lemma press (hs:S⊆P) (hw:W⊆P) (hu:U⊆P) (hv:V⊆P)
  (hS:P.card*Z^2≤S.card*H)
  (hg:∀ g∈G,Forced o S W g X₁)
  (he:0 < e)
  (hm:∀ b,((Classes.bin W X₁ b).card:ℝ)≤S.card*(e^2/Z^4)^2)
  (h:∑ g∈G,num o U V g^2≤1024*Local.scale P C/e^2):
  ∑ g∈G,num o S W g*num o U V g≤ pay P C S.card/Z:=by
 have hh:=j.forced_simple hs hw hg (by positivity) hm
 have hz:=j.zp; have hc:=j.cp; have hl:=j.lpos; have hn:=j.np
 have hk:=j.pay_nn (Nat.cast_nonneg S.card)
 have ha:∑ g∈G,rep o S W g*num o U V g≤256*pay P C S.card/Z^2:=by
  apply le_of_sq_le_sq _ (by positivity)
  apply (Board.weight_cs hh h).trans
  rw [show (S.card:ℝ)*(S.card*(e^2/Z^4)^2)=(S.card*(e^2/Z^4))^2 by ring,
   Real.sqrt_sq (by positivity)]
  unfold pay Local.scale
  exact le_of_eq (by field_simp; ring)
 have hb:2*∑ g∈G,num o U V g≤256*pay P C S.card/Z^2:=by
  have hh:=((qZ25 j.hp).mpr j.singletons)
  apply (qZ1 ((qZ12 fun g _=> num_mono hu hv o g).trans hh)
   (by norm_num:(0:ℝ)≤2)).trans
  have h':=j.hp
  unfold Local.scale pay
  rw [← qZ11,qZ66 h' (by positivity)]
  linarith only [qZ1 hS
   (by positivity:0≤256*C*L P.card*(P.card:ℝ)^2)]
 have hsum (g) (hg:g∈G):=qZ0 (num_le_rep o S W g) (num_nn o U V g)
 apply (qZ12 hsum).trans
 simp_rw [add_mul,qZ45,← mul_sum]
 apply (qZ44 ha hb).trans
 rw [← add_div,qZ66 (by positivity) hz]
 nlinarith only [qZ0 (show 512≤Z by linarith [j.base])
  (qZ42 hk hz.le)]
end Energy
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V S:Finset ℂ} {F:SF} {K M u:ℝ} {a:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {g:Motion} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {O:Finset ι} {i:ι}
variable {t:O→Bool}
structure Across (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι)
  (M:ℝ) (z:Cmp):Prop where
 first:z.1.1∈inside axes ps O
 last:z.1.2∈partner axes ps O M z.1.1
 target:z.2.1∈inside axes ps O
 other:z.2.2∈inside axes ps O
lemma Across.swapped (h:Across axes ps O M z):Across axes ps O M (opposite z):=
 ⟨h.first,h.last,h.other,h.target⟩
lemma Across.flat (h:Across axes ps O M z) (hz:z∈all P) (hi:i∈O):
  Classes.Straight (axes i) (ps i) false (ofPair z):=by
 have hu (b:Bool):val (ps i) ((axes i b).delta z.1)=1:=
  (inside_axis hi b).unit h.first (safe_inside (partner_safe h.last)) (partner_ne h.last hi b)
 have he:(axes i).product (ps i) z.1=1:=by
  rw [Pair.both _ _ true,hu,hu,one_mul]
 have ht:z.2∈(axes i).common (ps i) P ×ˢ (axes i).common (ps i) P:=
  qZ3.mpr ⟨(qZ2.mp h.target).2 i hi,(qZ2.mp h.other).2 i hi⟩
 exact fun b=> (axes i b).coeff_unit _ hz (hu b) (Pair.is_unit b hz ht he)
structure MovesClass (D:Finset ℂ) {α:Type*} (X:ℂ→α) (g:Motion):Prop where
 iff:∀ x∈Classes.hit false D D g,∀ y∈Classes.hit false D D g,
  X x=X y ↔ X (Spin.send false g x)=X (Spin.send false g y)
set_option maxHeartbeats 1600000 in
lemma Across.moves (h:Across axes ps O M z) (hz:z∈all P) (t:O→Bool):
  MovesClass (inside axes ps O) (code axes ps O t) (ofPair z):=by
 constructor
 intro x hx y hy
 have he (i:O):(axes i (t i)).residue (ps i) x=(axes i (t i)).residue (ps i) y ↔
   (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) x)=
   (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) y):=by
  have hv:=inside_axis (axes:=axes) (ps:=ps) i.property (t i)
  have hh:=Classes.tilt_scale (axes i) (ps i) (movable hz) (Subset.refl _) (t i)
   (Classes.hit_sub inside_sub_P hx) (Classes.hit_sub inside_sub_P hy)
  rw [h.flat hz i.property (t i),one_mul] at hh
  unfold Axis.residue
  rw [red_iff (hv _ (qZ2.mp hx).1) (hv _ (qZ2.mp hy).1),
   red_iff (hv _ (qZ2.mp hx).2) (hv _ (qZ2.mp hy).2)]
  exact (congrArg (· < 1) hh).symm.to_iff
 exact ⟨fun h=> funext fun i=> (he i).mp (congrFun h i),
  fun h=> funext fun i=> (he i).mpr (congrFun h i)⟩
namespace MovesClass
variable {α:Type*} [DecidableEq α] [Nonempty α] {X:ℂ→α}
lemma forces (h:MovesClass U X g) (ha:S⊆U) (hb:V⊆U)
  (hs:∀ x∈S,∀ y∈S,X x=X y):
  Classes.Forced false S V g X:=by
 have he (x) (hx:x∈Classes.hit false S V g):x∈Classes.hit false U U g:=
  qZ2.mpr ⟨ha (qZ2.mp hx).1,hb (qZ2.mp hx).2⟩
 obtain h'|⟨x,hx⟩:=qZ38 (Classes.hit false S V g)
 ·exact ⟨Classical.arbitrary α,by simp [h']⟩
 exact ⟨X (Spin.send false g x),fun y hy=> (h.iff _ (he y hy) _ (he x hx)).mp
  (hs _ (qZ2.mp hy).1 _ (qZ2.mp hx).1)⟩
lemma inverse (h:MovesClass U X g) (hg:‖g.u‖=1) (ha:S⊆U) (hb:V⊆U):
  ∃ σ,Classes.Aligns false S V X X (Classes.back false g) σ:=by
 let D:=Classes.hit false S V (Classes.back false g)
 let j:=Spin.send false (Classes.back false g)
 have he (x) (hx:x∈D):j x∈Classes.hit false U U g:=by
  apply qZ2.mpr
  refine ⟨hb (qZ2.mp hx).2,?_⟩
  unfold j
  rw [Classes.back_right false hg]
  exact ha (qZ2.mp hx).1
 have hf (a:α):∃ b,∀ x∈D,X x=a→X (j x)=b:=by
  by_cases h':∃ x∈D,X x=a
  ·obtain ⟨x,hx,rfl⟩:=h'
   refine ⟨X (j x),fun y hy h'=> (h.iff _ (he y hy) _ (he x hx)).mpr ?_⟩
   unfold j
   rwa [Classes.back_right false hg,Classes.back_right false hg]
  exact ⟨Classical.arbitrary α,fun x hx he=> (h' ⟨x,hx,he⟩).elim⟩
 choose σ hs using hf
 exact ⟨σ,fun x hx=> hs _ x hx rfl⟩
end MovesClass
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S V':Finset ℂ} {C H Z:ℝ} {a:ℕ} {b:Bool} {x y:ℂ} {A:Finset Cmp} {g:Motion} {z:Cmp}
variable {α:Type} [DecidableEq α] [Nonempty α] {X₁:ℂ→α} {r:ℝ}
structure Contest (P:Finset ℂ) (C H Z:ℝ):Prop extends Regular P C H where
 one:1≤C
 base:1024≤Z
 room:(Z^1024)^80≤P.card
 height:(Z^1024)^40≤ H
namespace Contest
variable (j:Contest P C H Z)
include j
lemma z1:1≤Z:=by linarith [j.base]
lemma zp:0 < Z:=by linarith [j.base]
lemma board (h:Good P H A):Classes.Board P P C Z (Z^1024) H false (A.image ofPair):=by
 have hg (g) (hg:g∈A.image ofPair):Middle P H g:=by
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
  exact h.mid z hz
 have he (g):Classes.num false P P g=Motion.mass P g:=rfl
 have hh:H≤ H^2:=qZ30 (by linarith [j.size]) (by decide)
 refine ⟨j.sparse,j.one,j.base,le_rfl,j.room,j.height,Subset.refl _,
  fun g h=> (hg g h).1,fun g h=> hh.trans ((hg g h).2.1.trans_eq (he g).symm),?_⟩
 intro g h
 have:=j.zp
 rw [he]
 exact (hg g h).2.2.trans (qZ36 (by positivity)
  (by positivity) (j.height.trans hh))
set_option maxHeartbeats 1600000 in
lemma low (h:Good P H A) (hs:S⊆U) (hu:U⊆P) (hw:W⊆U)
  (hc:∀ x∈S,∀ y∈S,X₁ x=X₁ y)
  (hS:P.card*Z^2≤S.card*H)
  (hm:∀ b,((Classes.bin W X₁ b).card:ℝ)≤S.card/Z^8)
  (ht:∀ z∈A,z.1.1∈S∧z.2.1∈W∧MovesClass U X₁ (ofPair z)):
  (A.card:ℝ)≤Classes.pay P C S.card/Z:=by
 have b:=j.board h
 have hf (g) (hg:g∈A.image ofPair):Classes.Forced false S W g X₁:=by
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
  exact (ht z hz).2.2.forces hs hw hc
 have h' (z) (hz:z∈A):=h.back.sides.inside _ (qZ5 backwards hz)
 apply (Energy.match_count h.all (fun z hz=>
  ⟨(ht z hz).1,(ht z hz).2.1,(h' z hz).1,(h' z hz).2⟩)).trans
 apply Energy.press b (hs.trans hu) (hw.trans hu) (Subset.refl _) (Subset.refl _) hS hf
  (by norm_num:(0:ℝ) < 1)
 ·intro a
  exact (hm a).trans_eq (by ring)
 ·have:=b.scale_pos
  rw [one_pow,div_one]
  exact b.energy.trans (by gcongr; norm_num)
set_option maxHeartbeats 1600000 in
lemma high (h:Good P H A) (hs:S⊆U) (hu:U⊆P) (hw:W⊆U)
  (hv:V⊆U) (hv':V'⊆U)
  (hc:∀ x∈S,∀ y∈S,X₁ x=X₁ y)
  (hS:P.card*Z^2≤S.card*H)
  (hm:∀ b,((Classes.bin W X₁ b).card:ℝ)≤S.card*Z^8)
  (hr:0 < r) (hh:r*Z^8≤ H) (hi:((V'.image X₁).card:ℝ)≤r)
  (hd:∀ b,((Classes.bin V X₁ b).card:ℝ)≤P.card/(r*Z^16))
  (ht:∀ z∈A,z.1.1∈S∧z.2.1∈W∧z.1.2∈V∧z.2.2∈V'∧
   MovesClass U X₁ (ofPair z)):
  (A.card:ℝ)≤Classes.pay P C S.card/Z:=by
 have b:=j.board h
 have hf (g) (hg:g∈A.image ofPair):MovesClass U X₁ g:=by
  obtain ⟨z,hz,rfl⟩:=qZ7.mp hg
  exact (ht z hz).2.2.2.2
 have hz:=j.zp
 apply (Energy.match_count h.all (fun z hz=>
  ⟨(ht z hz).1,(ht z hz).2.1,(ht z hz).2.2.1,(ht z hz).2.2.2.1⟩)).trans
 apply Energy.press b (hs.trans hu) (hw.trans hu) (hv.trans hu) (hv'.trans hu) hS
  (fun g hg=> (hf g hg).forces hs hw hc) (by positivity:0 < Z^4)
 ·intro a
  exact (hm a).trans_eq (by field_simp)
 exact Energy.back_energy b (hv'.trans hu) (hv.trans hu) hr hh hi hd
  (fun g hg=> (hf g hg).inverse (b.unit g hg) hv' hv)
end Contest
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S:Finset ℂ} {C H Z B M:ℝ} {a:ℕ} {b:Bool} {x y:ℂ} {E:Finset Seg} {A:Finset Cmp} {z:Cmp}
variable {α:Type} [DecidableEq α] [Nonempty α] {X₁:ℂ→α} {r:ℝ}
lemma bin_cap {E:Finset ℂ} (hM:0≤M)
  (h:∀ x∈U,freq E X₁ (X₁ x)≤M) (hs:U⊆E) (a:α):
  ((Classes.bin U X₁ a).card:ℝ)≤M:=by
 obtain he|⟨x,hx⟩:=qZ38 (Classes.bin U X₁ a)
 ·rw [he,qZ49,Nat.cast_zero]; exact hM
 obtain ⟨hx',rfl⟩:=Classes.mem_bin.mp hx
 exact (Nat.cast_le.mpr (qZ6 (qZ31 _ hs))).trans (h x hx')
set_option maxHeartbeats 1600000 in
lemma Contest.cell (j:Contest P C H Z)
  (h:Both P H A) (hs:S⊆U) (hu:U⊆P) (hw:W⊆U) (hv:V⊆U)
  (hc:∀ x∈S,∀ y∈S,X₁ x=X₁ y)
  (hm:∀ b,((Classes.bin W X₁ b).card:ℝ)≤S.card*Z^8)
  (hr:0 < r) (hh:r*Z^8≤ H) (hS:P.card*Z^8≤S.card*r)
  (hd:∀ b,((Classes.bin V X₁ b).card:ℝ)≤P.card/(r*Z^16))
  (ht:∀ z∈A,z.1.1∈S∧z.1.2∈V∧z.2.1∈U∧z.2.2∈W∧
   MovesClass U X₁ (ofPair z)∧MovesClass U X₁ (ofPair (opposite z))):
  (A.card:ℝ)≤2*(Classes.pay P C S.card/Z):=by
 have hz:=j.zp
 have hl:(P.card:ℝ)*Z^2≤S.card*H:=by
  have he:r≤ H:=(qZ46 hr.le (qZ37 j.z1)).trans hh
  exact (qZ1 (qZ8 j.z1 (by decide))
   (Nat.cast_nonneg _)).trans (hS.trans (qZ1 he (Nat.cast_nonneg _)))
 let W₂:=U.filter fun x=> (P.card:ℝ)≤ freq U X₁ (X₁ x)*r
 let W₀:=U \ W₂
 have hs₀:W₀⊆U:=qZ26
 have hs₂:W₂⊆U:=qZ4 ..
 have hc₀ (a:α):((Classes.bin W₀ X₁ a).card:ℝ)≤S.card/Z^8:=by
  apply bin_cap (by positivity) _ hs₀
  intro x hx
  obtain ⟨hx,hx'⟩:=qZ24.mp hx
  have he:freq U X₁ (X₁ x)*r≤P.card:=
   qZ34 fun h'=> hx' (qZ2.mpr ⟨hx,h'⟩)
  rw [qZ25 (by positivity:0 < Z^8)]
  apply qZ9 _ hr
  rw [mul_right_comm]
  exact (qZ0 he (by positivity)).trans hS
 have hi:((W₂.image X₁).card:ℝ)≤r:=by
  apply supported_card (f:=X₁) (by exact_mod_cast j.nonempty:0 < (P.card:ℝ))
   (Nat.cast_le.mpr (qZ6 hu)) hr.le
  intro a ha
  obtain ⟨x,hx,rfl⟩:=qZ7.mp ha
  exact (qZ2.mp hx).2
 rw [two_mul]
 have he (z) (hz:z∈A):z.2.1∈W₀ ∨ z.2.1∈W₂:=by
  by_cases h':z.2.1∈W₂
  ·exact Or.inr h'
  exact Or.inl (qZ24.mpr ⟨(ht z hz).2.2.1,h'⟩)
 apply Classes.card_or _ _ he
 ·intro B hb h'
  exact j.low (h.direct.mono hb) hs hu hs₀ hc hl hc₀ fun z hz=>
   ⟨(ht z (hb hz)).1,h' z hz,(ht z (hb hz)).2.2.2.2.1⟩
 intro B hb h'
 rw [← qZ13 _ opposite_injective]
 apply j.high (h.mono hb).other hs hu hw hv hs₂ hc hl hm hr hh hi hd
 intro z hz
 obtain ⟨z,hz',rfl⟩:=qZ7.mp hz
 obtain ⟨h₁,h₂,_,h₃,_,h₄⟩:=ht z (hb hz')
 exact ⟨h₁,h₃,h₂,h' z hz',h₄⟩
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U W S:Finset ℂ} {F:SF} {C H Y K M T u:ℝ} {n a l:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
structure Uniform (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι)
  (U:Finset ℂ):Prop where
 inside:U⊆Small.inside axes ps O
 fixed:∃ t:O→Bool,∀ x∈U,∀ y∈U,code axes ps O t x=code axes ps O t y
lemma Uniform.sub (h:Uniform axes ps O U) (ho:O'⊆O):Uniform axes ps O' U:=by
 obtain ⟨t,ht⟩:=h.fixed
 refine ⟨h.inside.trans (inside_anti ho),fun i=> t ⟨i.val,ho i.property⟩,?_⟩
 exact fun x hx y hy=> funext fun i=> congrFun (ht x hx y hy) ⟨i.val,ho i.property⟩
lemma uniform_bin (h:U⊆inside axes ps O) (t:O→Bool) (a):
  Uniform axes ps O (Classes.bin U (code axes ps O t) a):=by
 exact ⟨(Classes.bin_sub ..).trans h,t,fun x hx y hy=>
  (Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm⟩
lemma Uniform.diffuse (h:Uniform axes ps O U) (d:GoodList I ps axes u n)
  (ho:O⊆I) (hi:O.Nonempty):(U.card:ℝ)≤P.card/u:=by
 have hu:=d.up
 obtain rfl|⟨x,hx⟩:=qZ38 U
 ·rw [qZ49,Nat.cast_zero]; positivity
 obtain ⟨i,hi⟩:=hi
 obtain ⟨t,ht⟩:=h.fixed
 let b:=t ⟨i,hi⟩
 let X:=axes i b
 have hs:U⊆Classes.bin (X.interior (ps i) P) (X.residue (ps i)) (X.residue (ps i) x):=
  fun y hy=> Classes.mem_bin.mpr
   ⟨inside_interior hi b (h.inside hy),congrFun (ht y hy x hx) ⟨i,hi⟩⟩
 exact (Nat.cast_le.mpr (qZ6 hs)).trans ((d.good i (ho hi) b).diffuse _).le
def Capped (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι)
  (n:ℕ) (W:Finset ℂ) (T:ℝ):=
 ∀ D⊆I,D.card≤n→∀ U⊆W,Uniform axes ps D U→
  U.card*Classes.prodP ps D≤T
structure Highest (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι)
  (n:ℕ) (W S:Finset ℂ) (O:Finset ι) (T:ℝ):Prop where
 places:O⊆I
 length:O.card≤n
 sub:S⊆W
 constant:Uniform axes ps O S
 heavy:P.card*T^64 < S.card*Classes.prodP ps O
 upper:Capped axes ps I n W (S.card*Classes.prodP ps O)
lemma choose_highest (h:¬ Capped axes ps I n W (P.card*T^64)):
  ∃ S O,Highest axes ps I n W S O T:=by
 unfold Capped at h
 push Not at h
 obtain ⟨D,hd,hl,U,hu,hf,hb⟩:=h
 let A:=(I.powerset ×ˢ W.powerset).filter fun e=>
  e.1.card≤n∧Uniform axes ps e.1 e.2
 have hm (O:Finset ι) (hO:O⊆I) (ho:O.card≤n) (S:Finset ℂ) (hs:S⊆W)
   (h:Uniform axes ps O S):(O,S)∈A:=
  qZ2.mpr ⟨qZ3.mpr ⟨qZ41.mpr hO,qZ41.mpr hs⟩,ho,h⟩
 obtain ⟨⟨O,S⟩,he,hmax⟩:=exists_max_image A
  (fun e=> e.2.card*Classes.prodP ps e.1) ⟨_,hm D hd hl U hu hf⟩
 obtain ⟨hs,ho,hc⟩:=qZ2.mp he
 obtain ⟨hO,hS⟩:=qZ3.mp hs
 exact ⟨S,O,qZ41.mp hO,ho,qZ41.mp hS,hc,
  hb.trans_le (hmax _ (hm D hd hl U hu hf)),
  fun D hd hl U hu hf=> hmax _ (hm D hd hl U hu hf)⟩
lemma Highest.nonempty (h:Highest axes ps I n W S O T):S.Nonempty:=by
 have he:=h.heavy
 by_contra hn
 rw [qZ63.mp hn,qZ49,Nat.cast_zero,zero_mul] at he
 exact he.not_ge (by positivity)
lemma Highest.size (h:Highest axes ps I n W S O T) (d:GoodList I ps axes u n)
  (ht:1≤T):(S.card:ℝ)≤P.card/u:=by
 apply h.constant.diffuse d h.places
 by_contra hn
 have he:=h.heavy
 rw [qZ63.mp hn,Classes.prodP,prod_empty,mul_one] at he
 have hs:=(Nat.cast_le (α:=ℝ)).mpr (qZ6 (h.constant.inside.trans inside_sub_P))
 exact he.not_ge (hs.trans (qZ46 (by positivity) (qZ37 ht)))
structure Grades (P:Finset ℂ) (I:Finset ι) (ps:ι→Place F.K)
  (C H T Y M:ℝ) (n l:ℕ):Prop extends Contest P C H T where
 omitted:∀ D⊆I,D.card≤2*l→Classes.prodP ps D≤T
 large:∀ D⊆I,D.card≤n→Classes.prodP ps D*T^8≤ H
 source:2*M^9204≤T^16
 saving:2*overhead n*Y≤T
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P W S:Finset ℂ} {F:SF} {C H Y K M T:ℝ} {n l:ℕ} {b:Bool} {x:ℂ} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι}
namespace Grades
variable (j:Grades P I ps C H T Y M n l)
include j
lemma omit_bound (ho:O⊆I) (he:O'⊆O) (hd:(O \ O').card≤2*l):
  Classes.prodP ps O≤T*Classes.prodP ps O':=by
 have h:=j.omitted _ (qZ26.trans ho) hd
 apply le_trans _ (qZ0 h (Classes.prime_product_pos ps O').le)
 exact (prod_sdiff he).ge
lemma remaining (h:Highest axes ps I n W S O T)
  (he:O'⊆O) (hd:(O \ O').card≤2*l)
  (t:O'→Bool) (b):
  ((Classes.bin (W ∩ inside axes ps O') (code axes ps O' t) b).card:ℝ)≤S.card*T^8:=by
 have hf:=uniform_bin (axes:=axes) (ps:=ps) (O:=O')
  (qZ52 (s₁:=W)) t b
 have hm:=h.upper O' (he.trans h.places) ((qZ6 he).trans h.length) _
  ((Classes.bin_sub ..).trans qZ50) hf
 have ht:=j.toContest.zp
 have hq:=Classes.prime_product_pos ps O'
 apply qZ9 _ hq
 apply hm.trans
 rw [qZ23]
 exact qZ1 ((j.omit_bound h.places he hd).trans
  (qZ0 (qZ30 j.toContest.z1 (by decide)) hq.le)) (Nat.cast_nonneg _)
lemma still_high (h:Highest axes ps I n W S O T)
  (he:O'⊆O) (hd:(O \ O').card≤2*l):
  (P.card:ℝ)*T^8≤S.card*(Classes.prodP ps O'/T^32):=by
 have ht:=j.toContest.zp
 have ht₁:=j.toContest.z1
 rw [← qZ11,qZ25 (by positivity:0 < T^32)]
 apply qZ9 _ ht
 calc
  _=(P.card:ℝ)*T^41:=by ring
  _≤(P.card:ℝ)*T^64:=by gcongr; norm_num
  _≤S.card*Classes.prodP ps O:=h.heavy.le
  _≤S.card*(T*Classes.prodP ps O'):=
   qZ1 (j.omit_bound h.places he hd) (by positivity)
  _=_:=by ring
lemma safe_cap (O:Finset ι) (t:O→Bool) (b):
  ((Classes.bin (safe axes ps O M) (code axes ps O t) b).card:ℝ)≤
   P.card/(Classes.prodP ps O/T^32*T^16):=by
 have ht:=j.toContest.zp
 have hp:=Classes.prime_product_pos ps O
 apply bin_cap (by positivity) _ safe_inside
 intro x hx
 have hf:=safe_thin hx t
 unfold ThinAt at hf
 rw [qZ25 (by positivity:0 < Classes.prodP ps O/T^32*T^16)]
 calc
  _=(freq (inside axes ps O) (code axes ps O t) (code axes ps O t x)*
    Classes.prodP ps O)/T^16:=by field_simp
  _≤_:=(qZ21 (by positivity)).mpr
   (hf.trans (qZ1 j.source (Nat.cast_nonneg _)))
set_option maxHeartbeats 1600000 in
lemma trimmed (h:Highest axes ps I n W S O T)
  (he:O'⊆O) (hd:(O \ O').card≤2*l)
  (ha:Both P H A)
  (hs:∀ z∈A,z.1.1∈S∧z.2.2∈W∧Across axes ps O' M z):
  (A.card:ℝ)≤2*(Classes.pay P C S.card/T):=by
 have ht:=j.toContest.zp
 have hp:=Classes.prime_product_pos ps O'
 have hc:=h.constant.sub he
 obtain ⟨t,ht'⟩:=hc.fixed
 have hh:Classes.prodP ps O'/T^32*T^8≤ H:=
  (qZ0 (div_le_self hp.le (qZ37 j.toContest.z1))
   (by positivity)).trans (j.large _ (he.trans h.places) ((qZ6 he).trans h.length))
 apply j.toContest.cell ha hc.inside inside_sub_P qZ52 safe_inside ht'
  (j.remaining h he hd t) (by positivity) hh (j.still_high h he hd) (j.safe_cap O' t)
 intro z hz
 obtain ⟨hs',hw,hz'⟩:=hs z hz
 exact ⟨hs',partner_safe hz'.last,hz'.target,mem_inter.mpr ⟨hw,hz'.other⟩,
  hz'.moves (ha.direct.all hz) t,hz'.swapped.moves (opposite_mem (ha.direct.all hz)) t⟩
end Grades
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S:Finset ℂ} {F:SF} {C H Y K B M T w:ℝ} {n l:ℕ} {b:Bool} {X:Axis P F b} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {L:ℂ→ Finset ι} {f:ℂ→ℝ}
def FewOut (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι) (l:ℕ)
  (U:Finset ℂ):=
 U⊆P∧∀ x∈U,(outliers axes ps I x).card≤ l
lemma FewOut.sub (h:FewOut axes ps I l U) (hv:V⊆U):FewOut axes ps I l V:=
 ⟨hv.trans h.1,fun _ hx=> h.2 _ (hv hx)⟩
set_option maxHeartbeats 1600000 in
lemma FewOut.trim (h:FewOut axes ps I l U) (ho:O⊆I) (ha:x∈U) (hb:y∈U):
  ∃ D⊆O,(O \ D).card≤2*l∧x∈inside axes ps D∧y∈inside axes ps D:=by
 let S:=outliers axes ps I x ∪ outliers axes ps I y
 have hs:S.card≤2*l:=(qZ56 ..).trans
  ((Nat.add_le_add (h.2 x ha) (h.2 y hb)).trans_eq (two_mul l).symm)
 have hm:O \ (O \ S)⊆S:=by
  intro i hi
  obtain ⟨hi,h'⟩:=qZ24.mp hi
  exact Classical.byContradiction (fun hn=> h' (qZ24.mpr ⟨hi,hn⟩))
 have he (w) (hw:w∈U) (hh:outliers axes ps I w⊆S):
   w∈inside axes ps (O \ S):=by
  refine qZ2.mpr ⟨h.1 hw,?_⟩
  intro i hi
  obtain ⟨hi,hi'⟩:=qZ24.mp hi
  exact Classical.byContradiction fun hn=>
   hi' (hh (qZ2.mpr ⟨ho hi,qZ24.mpr ⟨h.1 hw,hn⟩⟩))
 exact ⟨O \ S,qZ26,(qZ6 hm).trans hs,he x ha qZ39,
  he y hb subset_union_right⟩
def price (P:Finset ℂ) (C T:ℝ) (n:ℕ) (S:Finset ℂ):=
 overhead n*(2*(Classes.pay P C S.card/T))
lemma price_add {S':Finset ℂ} (h:Disjoint S S'):
  price P C T n (S ∪ S')=price P C T n S+price P C T n S':=by
 unfold price Classes.pay
 rw [card_union_of_disjoint h,Nat.cast_add]
 ring
def Priced (axes:ι→Pair P F) (ps:ι→Place F.K) (I:Finset ι)
  (n:ℕ) (C H M T:ℝ) (U S W:Finset ℂ):=
 ∃ L:ℂ→ Finset ι,(∀ x∈S,L x⊆I∧(L x).card≤n)∧
  ∀ A,Both P H A→(∀ z∈A,z.1.1∈S∧z.1.2∈partner axes ps (L z.1.1) M z.1.1∧
   z.2.1∈U∧z.2.2∈W)→(A.card:ℝ)≤ price P C T n S
lemma priced_empty:Priced axes ps I n C H M T U ∅ W:=by
 refine ⟨fun _=> ∅,by simp,?_⟩
 intro A ha h
 have he:A=∅:=qZ62.mpr fun z hz=> notMem_empty _ (h z hz).1
 simp [he,price,Classes.pay]
lemma Priced.sub (h:Priced axes ps I n C H M T U S W) (hv:V⊆W):
  Priced axes ps I n C H M T U S V:=by
 obtain ⟨L,hL,he⟩:=h
 exact ⟨L,hL,fun A ha h'=> he A ha fun z hz=>
  (h' _ hz).imp_right fun hh=> hh.imp_right fun ht=> ht.imp_right (fun h=> hv h)⟩
set_option maxHeartbeats 1600000 in
lemma Priced.join {S':Finset ℂ} (h:Priced axes ps I n C H M T U S W)
  (h':Priced axes ps I n C H M T U S' W) (hd:Disjoint S S'):
  Priced axes ps I n C H M T U (S ∪ S') W:=by
 obtain ⟨L,hL,he⟩:=h
 obtain ⟨L',hL',he'⟩:=h'
 let f (x):=if x∈S then L x else L' x
 have ha (x) (hx:x∈S):f x=L x:=if_pos hx
 have hb (x) (hx:x∈S'):f x=L' x:=if_neg (disjoint_right.mp hd hx)
 refine ⟨f,?_,?_⟩
 ·intro x hx
  rcases mem_union.mp hx with hx|hx
  ·rw [ha _ hx]; exact hL _ hx
  ·rw [hb _ hx]; exact hL' _ hx
 intro A hg h
 rw [price_add hd]
 apply Classes.card_or (fun z=> z.1.1∈S) (fun z=> z.1.1∈S')
  (fun z hz=> mem_union.mp (h z hz).1)
 ·intro B hB hm
  apply he _ (hg.mono hB)
  intro z hz
  rw [← ha _ (hm z hz)]
  exact ⟨hm z hz,(h z (hB hz)).2⟩
 intro B hB hm
 apply he' _ (hg.mono hB)
 intro z hz
 rw [← hb _ (hm z hz)]
 exact ⟨hm z hz,(h z (hB hz)).2⟩
set_option maxHeartbeats 1600000 in
lemma Grades.priced (j:Grades P I ps C H T Y M n l)
  (hu:FewOut axes ps I l U) (hw:W⊆U) (h:Highest axes ps I n W S O T):
  Priced axes ps I n C H M T U S W:=by
 refine ⟨fun _=> O,fun _ _=> ⟨h.places,h.length⟩,?_⟩
 intro A ha hs
 apply (Classes.by_options (D:=A) (I:=O.powerset) (X:=2*(Classes.pay P C S.card/T))
  (fun z D=> (O \ D).card≤2*l∧Across axes ps D M z) ?_ ?_).trans
 ·have:=j.toContest.zp
  have:=j.one
  have hL:0≤E89.L P.card:=(log_scale
   (by exact_mod_cast (show 1≤P.card from j.nonempty))).trans' (by norm_num)
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact qZ0 (choices_le h.length) (by unfold Classes.pay; positivity)
 ·intro z hz
  obtain ⟨hx,hy,hx',hy'⟩:=hs _ hz
  obtain ⟨D,hd,hl,h₁,h₂⟩:=hu.trim h.places hx' (hw hy')
  exact ⟨D,qZ41.mpr hd,hl,inside_anti hd (h.constant.inside hx),partner_anti hd hy,h₁,h₂⟩
 intro D hd B hB h'
 obtain rfl|⟨z,hz⟩:=qZ38 B
 ·have:=j.toContest.zp
  have:=j.one
  have hL:0≤E89.L P.card:=(log_scale
   (by exact_mod_cast (show 1≤P.card from j.nonempty))).trans' (by norm_num)
  rw [qZ49,Nat.cast_zero]
  unfold Classes.pay
  positivity
 apply j.trimmed h (qZ41.mp hd) (h' z hz).1 (ha.mono hB)
 intro w hw
 exact ⟨(hs w (hB hw)).1,(hs w (hB hw)).2.2.2,(h' w hw).2⟩
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V W S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T u v:ℝ} {k m n l:ℕ} {x:ℂ} {A:Finset Cmp} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι}
variable {L:ℂ→ Finset ι}
namespace Budget
variable (q:Budget I n u v R B N) (c:Campaign P I ps C H R Y J N K Q Z B M k m n) (d:GoodList I ps axes u n)
include q c d
variable (j:Grades P I ps C H T Y M n l)
include j
set_option maxHeartbeats 1600000 in
lemma paid (hu:U⊆P) (hs:S⊆U) (hw:W⊆U) (hw':(P.card:ℝ)≤4*v*W.card)
  (hp:Priced axes ps I n C H M T U S W):(S.card:ℝ)≤P.card/v:=by
 have hv:=q.vp
 have hy:=c.stage.yp
 have ht:=j.toContest.zp
 rw [qZ25 hv,mul_comm]
 by_contra! h
 obtain ⟨L,hL,he⟩:=hp
 have hs':(P.card:ℝ)≤4*v*S.card:=by linarith [qZ42 hv.le (Nat.cast_nonneg S.card)]
 obtain ⟨A,ha,h₁,h₂,hgt⟩:=q.many c d (hs.trans hu) (hw.trans hu) hs' hw' hL
 have hf:(A.card:ℝ)≤ price P C T n S:=by
  apply he _ ha
  intro z hz
  obtain ⟨hx,hy⟩:=qZ2.mp (h₁ z hz)
  obtain ⟨hx',_⟩:=qZ2.mp (h₂ z hz)
  exact ⟨(qZ3.mp hx).1,hy,hs (qZ3.mp hx').1,(qZ3.mp hx').2⟩
 apply hgt.not_ge
 apply hf.trans
 have hh:0≤E89.L P.card:=
  (log_scale (by exact_mod_cast (show 1≤P.card from j.nonempty))).trans' (by norm_num)
 have hc:=c.stage.pos
 have ho:0≤overhead n:=by linarith [overhead_one n]
 have hm:Classes.pay P C S.card≤Local.scale P C:=by
  rw [← Classes.pay_id]
  unfold Classes.pay
  exact qZ1 (Nat.cast_le.mpr (qZ6 (hs.trans hu))) (by positivity)
 unfold price
 rw [qZ25 hy]
 calc
  _=Classes.pay P C S.card*(2*overhead n*Y/T):=by ring
  _≤_:=(qZ60 (by unfold Classes.pay; positivity)
   ((div_le_one ht).mpr j.saving)).trans hm
set_option maxHeartbeats 1600000 in
lemma maintain (hu:FewOut axes ps I l U) (hu':((P \ U).card:ℝ)≤P.card/v)
  (hw:W⊆U) (hw':(P.card:ℝ)≤4*v*W.card)
  (hp:Priced axes ps I n C H M T U (U \ W) W)
  (h:Highest axes ps I n W S O T):
  (P.card:ℝ)≤4*v*(W \ S).card:=by
 have hs:=h.size d j.toContest.z1
 have h₁:=q.paid c d j hu.1 qZ26 hw hw' hp
 have h₂:=loss_trans hu' h₁
 have h₃:=q.vp
 have h₄:=q.save
 have h₅:(S.card:ℝ)≤P.card/v:=
  hs.trans (qZ36 (by positivity) h₃ (by linarith [q.ample]))
 have hh:((P \ W).card:ℝ)+W.card=P.card:=by
  exact_mod_cast qZ18 (hw.trans hu.1)
 have hh':((W \ S).card:ℝ)+S.card=W.card:=by
  exact_mod_cast qZ18 h.sub
 have hc:(P.card:ℝ) - (W \ S).card≤3*(P.card/v):=by linarith
 rw [← qZ11,qZ25 h₃] at hc
 linarith [qZ0 h₄ (Nat.cast_nonneg P.card:(0:ℝ)≤P.card),
  qZ42 h₃.le (Nat.cast_nonneg (W \ S).card)]
set_option maxHeartbeats 1600000 in
lemma finish (hu:FewOut axes ps I l U) (hu':((P \ U).card:ℝ)≤P.card/v)
  (hw:W⊆U) (hw':(P.card:ℝ)≤4*v*W.card)
  (hp:Priced axes ps I n C H M T U (U \ W) W):
  ∃ V⊆U,((U \ V).card:ℝ)≤P.card/v∧Capped axes ps I n V (P.card*T^64):=by
 induction W using Finset.strongInductionOn with
 | _ W ih=>
  by_cases he:Capped axes ps I n W (P.card*T^64)
  ·exact ⟨W,hw,q.paid c d j hu.1 qZ26 hw hw' hp,he⟩
  obtain ⟨S,O,h⟩:=choose_highest he
  have hss:W \ S ⊂ W:=by
   refine ⟨qZ26,fun h'=> ?_⟩
   obtain ⟨x,hx⟩:=h.nonempty
   exact (qZ24.mp (h' (h.sub hx))).2 hx
  apply ih _ hss (qZ26.trans hw) (q.maintain c d j hu hu' hw hw' hp h)
  rw [sdiff_sdiff_eq_sdiff_union (h.sub.trans hw)]
  exact (hp.join (j.priced hu hw h) (disjoint_left.mpr
   (fun x hx hx'=> (qZ24.mp hx).2 (h.sub hx')))).sub qZ26
lemma simultaneous (hu:FewOut axes ps I l U) (hu':((P \ U).card:ℝ)≤P.card/v):
  ∃ V⊆U,((P \ V).card:ℝ)≤2*(P.card/v)∧Capped axes ps I n V (P.card*T^64):=by
 have hv:=q.vp
 have hU:(P.card:ℝ)≤4*v*U.card:=by
  have hh:((P \ U).card:ℝ)+U.card=P.card:=by
   exact_mod_cast qZ18 hu.1
  have he:(P.card:ℝ)/v≤P.card/2:=
   qZ36 (by positivity) (by norm_num) (by linarith [q.save])
  nlinarith [q.save,Nat.cast_nonneg (α:=ℝ) U.card]
 have hp:Priced axes ps I n C H M T U (U \ U) U:=by rw [sdiff_self]; exact priced_empty
 obtain ⟨V,hV,h₁,h₂⟩:=q.finish c d j hu hu' (Subset.refl U) hU hp
 exact ⟨V,hV,(loss_trans hu' h₁).trans_eq (two_mul _).symm,h₂⟩
end Budget
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U S:Finset ℂ} {F:SF} {C H Y K M T:ℝ} {n l:ℕ} {b:Bool} {x y:ℂ} {D:Finset Seg} {A:Finset Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O O':Finset ι} {i:ι}
def Compatible (axes:ι→Pair P F) (ps:ι→Place F.K) (O:Finset ι) (S:Finset ℂ):=
 ∀ i∈O,∃ b,∀ x∈S,x∈(axes i).common (ps i) P→
  ∀ y∈S,y∈(axes i).common (ps i) P→
   (axes i b).residue (ps i) x=(axes i b).residue (ps i) y
lemma Compatible.uniform (h:Compatible axes ps O S) (hd:O'⊆O)
  (hs:U⊆S) (hi:U⊆inside axes ps O'):Uniform axes ps O' U:=by
 let t (i:O'):=(h i (hd i.property)).choose
 refine ⟨hi,t,?_⟩
 intro x hx y hy
 funext i
 exact (h i (hd i.property)).choose_spec x (hs hx) ((qZ2.mp (hi hx)).2 i i.property)
  y (hs hy) ((qZ2.mp (hi hy)).2 i i.property)
lemma FewOut.cover (h:FewOut axes ps I l U) (ho:O⊆I) (hx:x∈U):
  ∃ D∈O.powerset,(O \ D).card≤2*l∧x∈inside axes ps D:=by
 obtain ⟨D,hd,hl,hx',_⟩:=h.trim ho hx hx
 exact ⟨D,qZ41.mpr hd,hl,hx'⟩
structure Controlled (axes:ι→Pair P F) (ps:ι→Place F.K)
  (I:Finset ι) (U:Finset ℂ) (n l:ℕ) (T:ℝ):Prop where
 few:FewOut axes ps I l U
 cap:∀ O⊆I,O.card≤n→∀ S⊆U,Compatible axes ps O S→
  S.card*Classes.prodP ps O≤P.card*T^66
set_option maxHeartbeats 1600000 in
lemma Grades.control (j:Grades P I ps C H T Y M n l) (hY:1≤Y)
  (h:FewOut axes ps I l U) (hc:Capped axes ps I n U (P.card*T^64)):
  Controlled axes ps I U n l T:=by
 refine ⟨h,?_⟩
 intro O ho hn S hs he
 have ht:=j.toContest.zp
 have hp:=Classes.prime_product_pos ps O
 have hb:(S.card:ℝ)≤(O.powerset.card:ℝ)*(P.card*T^65/Classes.prodP ps O):=by
  apply Classes.by_options (fun x D=> (O \ D).card≤2*l∧x∈inside axes ps D)
   (fun x hx=> h.cover ho (hs hx))
  intro D hd A ha hD
  obtain rfl|⟨x,hx⟩:=qZ38 A
  ·rw [qZ49,Nat.cast_zero]; positivity
  have hd:=qZ41.mp hd
  have he':=hc D (hd.trans ho) ((qZ6 hd).trans hn) A (ha.trans hs)
   (he.uniform hd ha (fun _ hx=> (hD _ hx).2))
  rw [qZ25 hp]
  calc
   _≤A.card*(T*Classes.prodP ps D):=
    qZ1 (j.omit_bound ho hd (hD _ hx).1) (Nat.cast_nonneg _)
   _=A.card*Classes.prodP ps D*T:=by ring
   _≤P.card*T^64*T:=qZ0 he' ht.le
   _=_:=by ring
 have h₁:(O.powerset.card:ℝ)≤T:=by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact (choices_le hn).trans (le_trans (by nlinarith [overhead_one n]) j.saving)
 rw [← qZ25 hp]
 exact hb.trans ((qZ0 h₁ (by positivity)).trans_eq (by ring))
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U V:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T u v:ℝ} {k m n a:ℕ} {D:Finset Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
structure Schedule (P:Finset ℂ) (I:Finset ι) (ps:ι→Place F.K)
  (C H R Y J N K Q Z B M u v T:ℝ) (k m n a:ℕ):Prop where
 campaign:Campaign P I ps C H R Y J N K Q Z B M k m n
 budget:Budget I n u v R B N
 cuts:Cutoffs I ps M Y H n a
 grades:Grades P I ps C H T Y M n (8*a)
 size:16*u < P.card
 area:3*(4*(256*u^2))^(a+1)≤R
namespace Schedule
variable (s₀:Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
include s₀
lemma sub (ho:O⊆I):Schedule P O ps C H R Y J N K Q Z B M u v T k m n a where
 campaign:=s₀.campaign.sub ho
 budget:={s₀.budget with places:=
  (Nat.cast_le.mpr (qZ6 ho)).trans s₀.budget.places}
 cuts:={s₀.cuts with prices:=fun _ hd=> s₀.cuts.prices _ (hd.trans ho)}
 grades:={s₀.grades with
  omitted:=fun _ hd=> s₀.grades.omitted _ (hd.trans ho)
  large:=fun _ hd=> s₀.grades.large _ (hd.trans ho)}
 size:=s₀.size
 area:=s₀.area
lemma slack:1024*overhead n≤u:=
 le_trans (by nlinarith [s₀.budget.save,overhead_one n]) s₀.budget.slack
lemma big (ho:O⊆I) (hn:O.card=a):M^9204 < Classes.prodP ps O:=by
 have hm:=s₀.campaign.mp
 have hy:1≤((Y^64)^17)^8:=qZ37 (qZ37 (qZ37 s₀.cuts.y1))
 exact (show M^9204 < 2*M^9204 by linarith [show 0 < M^9204 by positivity]).trans_le
  ((qZ46 (by positivity) hy).trans (s₀.cuts.prices _ ho hn))
lemma from_axes (h:∀ i∈I,GoodAt (axes i) (ps i) u):
  ∃ V⊆P,((P \ V).card:ℝ)≤2*(P.card/v)∧Controlled axes ps I V n (8*a) T:=by
 have d:GoodList I ps axes u n:=⟨h,by linarith [s₀.slack,overhead_one n]⟩
 obtain ⟨U,hU,hc,ho⟩:=s₀.budget.bounded_outliers s₀.campaign d s₀.cuts
 have he:FewOut axes ps I (8*a) U:=⟨hU,ho⟩
 obtain ⟨V,hV,hv,ht⟩:=s₀.budget.simultaneous s₀.campaign d s₀.grades he hc
 exact ⟨V,hV.trans hU,hv,s₀.grades.control s₀.cuts.y1 (he.sub hV) ht⟩
lemma control (h:Rlz P F):
  ∃ (axes:ι→Pair P F) (O:Finset ι),O⊆I∧((I \ O).card:ℝ)≤u^3∧
   ∃ V⊆P,((P \ V).card:ℝ)≤2*(P.card/v)∧Controlled axes ps O V n (8*a) T:=by
 have hn:a≤n:=by have:=s₀.cuts.length; omega
 have hs:1024*(a:ℝ)≤u:=
  (qZ1 ((Nat.cast_le.mpr hn).trans (overhead_card n))
   (by norm_num)).trans s₀.slack
 obtain ⟨axes,O,ho,hc,hf⟩:=s₀.campaign.typical h
  (by linarith [s₀.slack,overhead_one n]) s₀.size s₀.cuts.pos hn hs s₀.area
  (fun D hd hl=> s₀.big hd hl)
 exact ⟨axes,O,ho,hc,(s₀.sub ho).from_axes hf⟩
end Schedule
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U:Finset ℂ} {F:SF} {R K B T u v w:ℝ} {n a l:ℕ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x y:ℂ} {D E:Finset Seg} {A:Finset Cmp} {s:Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
def SquareLaw (P:Finset ℂ) (E:Finset Seg) (w R:ℝ):=
 ∀ U⊆P,∀ D⊆E,D⊆U ×ˢ U→
  (D.card:ℝ)≤w*U.card*(U.card+P.card/R)
lemma squares (P:Finset ℂ) (E:Finset Seg) (hR:0 < R):
  SquareLaw P E 1 R:=by
 intro U _ D _ hd
 apply (Nat.cast_le.mpr (qZ6 hd)).trans
 rw [qZ15,Nat.cast_mul,one_mul]
 exact qZ1 (qZ43 (by positivity)) (Nat.cast_nonneg _)
namespace Controlled
variable (h:Controlled axes ps I U n l T)
include h
set_option maxHeartbeats 1600000 in
lemma one_code (ht:1≤T) (ho:O⊆I) (hn:O.card≤n)
  (hw:0≤w) (hr:Classes.prodP ps O≤R) (he:SquareLaw P E w R)
  (hd:D⊆E) (hu:D⊆U ×ˢ U) (t:O→Bool)
  (hc:∀ s∈D,code axes ps O t s.1=code axes ps O t s.2):
  (D.card:ℝ)≤w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O:=by
 let X:=code axes ps O t
 have hp:=Classes.prime_product_pos ps O
 have hh:0 < R:=hp.trans_le hr
 have h₀:=zero_lt_one.trans_le ht
 have hq:(P.card:ℝ)/R≤P.card*T^66/Classes.prodP ps O:=
  div_le_div₀ (by positivity) (qZ46 (Nat.cast_nonneg _) (qZ37 ht))
   hp hr
 have ht' (a):((Classes.bin U X a).card:ℝ)≤P.card*T^66/Classes.prodP ps O:=by
  apply (qZ25 hp).mpr
  apply h.cap O ho hn _ (Classes.bin_sub ..)
  intro i hi
  exact ⟨t ⟨i,hi⟩,fun x hx _ y hy _=> congrFun
   ((Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm) ⟨i,hi⟩⟩
 have he' (a) (_:a∈U.image X):
   ((D.filter fun s=> X s.1=a).card:ℝ)≤
    w*(Classes.bin U X a).card*(P.card*T^66/Classes.prodP ps O+P.card*T^66/Classes.prodP ps O):=by
  have hs:(D.filter fun s=> X s.1=a)⊆Classes.bin U X a ×ˢ Classes.bin U X a:=by
   intro s hs
   obtain ⟨hs',hx⟩:=qZ2.mp hs
   obtain ⟨ha,hb⟩:=qZ3.mp (hu hs')
   exact qZ3.mpr ⟨Classes.mem_bin.mpr ⟨ha,hx⟩,Classes.mem_bin.mpr
    ⟨hb,(hc s hs').symm.trans hx⟩⟩
  exact (he _ ((Classes.bin_sub ..).trans h.few.1) _ ((qZ4 ..).trans hd) hs).trans
   (qZ1 (qZ44 (ht' a) hq) (by positivity))
 have hf:(D.card:ℝ)≤∑ a∈U.image X,((D.filter fun s=> X s.1=a).card:ℝ):=
  (freq_sum (A:=D) (f:=fun s=> X s.1) (B:=U.image X)
   (fun s hs=> qZ5 X (qZ3.mp (hu hs)).1)).ge
 apply hf.trans ((qZ12 he').trans ?_)
 rw [← sum_mul,← mul_sum,Classes.bin_sum]
 apply (qZ0
  (qZ1 (Nat.cast_le.mpr (qZ6 h.few.1)) hw) (by positivity)).trans_eq
 ring
lemma touches (ht:1≤T) (ho:O⊆I) (hn:O.card≤n)
  (hw:0≤w) (hr:Classes.prodP ps O≤R) (he:SquareLaw P E w R)
  (hd:D⊆E) (hu:D⊆U ×ˢ U) (hc:∀ s∈D,∀ i∈O,Classes.touched axes ps s i):
  (D.card:ℝ)≤2^O.card*(w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O):=by
 let p (s:Seg) (t:O→Bool):=code axes ps O t s.1=code axes ps O t s.2
 have hh (s) (hs:s∈D):∃ t∈univ,p s t:=by
  choose t ht using fun i:O=> hc s hs i i.property
  exact ⟨t,mem_univ _,funext ht⟩
 have hh' (t) (_:t∈univ) (A) (ha:A⊆D) (hp:∀ s∈A,p s t):=
  h.one_code ht ho hn hw hr he (ha.trans hd) (ha.trans hu) t hp
 simpa only [qZ67,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
  Nat.cast_pow,Nat.cast_ofNat] using Classes.by_options p hh hh'
set_option maxHeartbeats 1600000 in
lemma moment (ht:1≤T) (hi:Set.InjOn (prime ∘ ps) ↑I)
  (hw:0≤w) (hr:∀ O⊆I,O.card=n→Classes.prodP ps O≤R)
  (he:SquareLaw P E w R) (hd:D⊆E) (hu:D⊆U ×ˢ U)
  (hv:0≤v) (hs:∑ i∈I,(prime (ps i):ℝ)⁻¹≤u)
  (hg:∀ s∈D,v+n≤((Classes.hitsAt axes ps I s).card:ℝ)):
  (D.card:ℝ)*v^n≤2^n*(w*(P.card:ℝ)^2*(2*T^66))*u^n:=by
 have hm:Classes.Mlyz I (prime ∘ ps) 1:=by
  intro p
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro i hi' j hj
  exact hi (qZ2.mp hi').1 (qZ2.mp hj).1
   ((qZ2.mp hi').2.trans (qZ2.mp hj).2.symm)
 apply Classes.moment_bound (q:=Classes.touched axes ps) hv (by positivity)
  (by norm_num) hm (fun _ _=> by positivity) hs
 ·intro O ho _ hn
  have hb:=h.touches ht ho hn.le hw (hr _ ho hn) he
   ((qZ4 _ _).trans hd) ((qZ4 _ _).trans hu)
   (fun s hs=> (qZ2.mp hs).2)
  rw [hn] at hb
  rw [prod_inv_distrib,← qZ61,qZ11 (2^n)]
  exact hb
 ·intro s hs
  rw [mul_one]
  exact hg _ hs
end Controlled
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U S:Finset ℂ} {F:SF} {K T v w:ℝ} {n l:ℕ} {p:Place F.K} {x y:ℂ} {D E:Finset Seg} {s:Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {r d t:ℝ}
lemma harmonic_cost (hi:Set.InjOn (prime ∘ ps) ↑I) (ht:1≤t)
  (hp:∀ i∈I,(prime (ps i):ℝ)≤t):
  ∑ i∈I,(prime (ps i):ℝ)⁻¹≤1+log t:=by
 have h:I.image (prime ∘ ps)⊆Icc 1 ⌊t⌋₊:=by
  intro p hp'
  obtain ⟨i,hi,rfl⟩:=qZ7.mp hp'
  exact mem_Icc.mpr ⟨(natPrime _).pos,Nat.le_floor (hp _ hi)⟩
 have he:=harmonic_floor_le_one_add_log t ht
 rw [harmonic_eq_sum_Icc] at he
 push_cast at he
 apply le_trans _ he
 exact (sum_image (f:=fun p:ℕ=> (p:ℝ)⁻¹) hi).ge.trans
  (qZ19 h (fun _ _ _=> by positivity))
structure PairUpper (P:Finset ℂ) (E:Finset Seg) (w r:ℝ):Prop where
 weight:0≤w
 positive:0 < r
 off:E⊆P.offDiag
 square:SquareLaw P E w r
 row:∀ U⊆P,∀ D⊆E,(∀ s∈D,s.1∈U ∨ s.2∈U)→
  (D.card:ℝ)≤2*w*P.card*(U.card+P.card/r)
lemma plain (P:Finset ℂ) (hr:0 < r):PairUpper P P.offDiag 1 r:=by
 refine ⟨zero_le_one,hr,Subset.refl _,squares _ _ hr,?_⟩
 intro U hu D he h
 apply (Classes.card_or (x:=(U.card:ℝ)*P.card) (y:=(P.card:ℝ)*U.card) _ _ h ?_ ?_).trans
 ·nlinarith [show 0≤(P.card:ℝ)*(P.card/r) by positivity]
 ·intro S hs hh
  have h':S⊆U ×ˢ P:=fun s h=> qZ3.mpr
   ⟨hh _ h,(qZ14.mp (he (hs h))).2.1⟩
  exact (Nat.cast_le.mpr (qZ6 h')).trans_eq (by rw [qZ15,Nat.cast_mul])
 ·intro S hs hh
  have h':S⊆P ×ˢ U:=fun s h=> qZ3.mpr
   ⟨(qZ14.mp (he (hs h))).1,hh _ h⟩
  exact (Nat.cast_le.mpr (qZ6 h')).trans_eq (by rw [qZ15,Nat.cast_mul])
lemma PairUpper.loss (p:PairUpper P E w r) (hu:((P \ U).card:ℝ)≤2*(P.card/v))
  (hv:0 < v) (hr:v≤r):
  ((E \ (U ×ˢ U)).card:ℝ)≤6*w*(P.card:ℝ)^2/v:=by
 have hw:=p.weight
 have he (s) (hs:s∈E \ (U ×ˢ U)):s.1∈P \ U ∨ s.2∈P \ U:=by
  obtain ⟨hs,hn⟩:=qZ24.mp hs
  obtain ⟨h₁,h₂,_⟩:=qZ14.mp (p.off hs)
  simp only [qZ24,qZ3] at*
  tauto
 have hh:=p.row _ qZ26 _ qZ26 he
 exact hh.trans ((qZ1
  (qZ44 hu (qZ36 (Nat.cast_nonneg _) hv hr)) (by positivity)).trans_eq
   (by ring))
lemma Controlled.loss (h:Controlled axes ps I U n l T) (ht:1≤T)
  (hi:Set.InjOn (prime ∘ ps) ↑I) (p:PairUpper P E w r)
  (hr:∀ O⊆I,O.card=n→Classes.prodP ps O≤r)
  (hd:D⊆E) (hu:D⊆U ×ˢ U) (hv:0 < v) (ht₁:1≤t)
  (hp:∀ i∈I,(prime (ps i):ℝ)≤t)
  (hd₁:0 < d) (hb:2^n*(2*T^66)*(1+log t)^n*v≤ d^n)
  (hg:∀ s∈D,d+n≤((Classes.hitsAt axes ps I s).card:ℝ)):
  (D.card:ℝ)≤w*(P.card:ℝ)^2/v:=by
 have he:=h.moment ht hi p.weight hr p.square hd hu hd₁.le (harmonic_cost hi ht₁ hp) hg
 have hw:=p.weight
 rw [qZ25 hv]
 apply qZ9 _ (show 0 < d^n by positivity)
 rw [mul_right_comm]
 exact (qZ0 he hv.le).trans
  ((le_of_eq (by ring)).trans (qZ1 hb (by positivity)))
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P U S:Finset ℂ} {F:SF} {C H R Y J N K Q Z B M T u v w:ℝ} {k m n a l:ℕ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x:ℂ} {D E:Finset Seg} {A:Finset Cmp} {s:Seg} {z:Cmp} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {axes:ι→Pair P F} {I O:Finset ι} {i:ι}
variable {r d t:ℝ} {Λ:ι→WithZero (Multiplicative ℤ)}
def RareAt (X:Axis P F b) (ps:ι→Place F.K) (I:Finset ι)
  (Λ:ι→WithZero (Multiplicative ℤ)) (d:ℝ) (s:Seg):=
 ∃ J⊆I,(J.card:ℝ)≤ d∧∀ i∈I,i ∉ J→val (ps i) (X.delta s)=Λ i
def MostlyFixed (X:Axis P F b) (ps:ι→Place F.K) (I:Finset ι)
  (E:Finset Seg) (u d:ℝ):=
 ∃ D⊆E,((E \ D).card:ℝ)≤u∧∃ Λ,∀ s∈D,RareAt X ps I Λ d s
lemma baseline (axes:ι→Pair P F) (ps:ι→Place F.K) (X:Axis P F b):
  ∃ Λ:ι→WithZero (Multiplicative ℤ),∀ i,∀ s∈P.offDiag,
   val (ps i) ((axes i b).delta s)=1→val (ps i) (X.delta s)=Λ i:=by
 have hh (i:ι):∃ x,∀ s∈P.offDiag,
   val (ps i) ((axes i b).delta s)=1→val (ps i) (X.delta s)=x:=by
  by_cases h:∃ z∈P.offDiag,val (ps i) ((axes i b).delta z)=1
  ·obtain ⟨z,hz,he⟩:=h
   exact ⟨_,fun s hs h=> Classes.same_order (axes i b) X hs hz (h.trans he.symm)⟩
  ·exact ⟨1,fun s hs h'=> (h ⟨s,hs,h'⟩).elim⟩
 exact Classical.axiomOfChoice hh
set_option maxHeartbeats 1600000 in
lemma FewOut.fixed (h:FewOut axes ps O l U) (ho:O⊆I)
  (hx:((I \ O).card:ℝ)≤u)
  (he:∀ i,∀ s∈P.offDiag,
   val (ps i) ((axes i b).delta s)=1→val (ps i) (X.delta s)=Λ i)
  (hs:s∈P.offDiag) (hu:s∈U ×ˢ U)
  (hh:((Classes.hitsAt axes ps O s).card:ℝ)≤ d):
  RareAt X ps I Λ (u+(l:ℝ)+l+d) s:=by
 let J:=(I \ O) ∪ outliers axes ps O s.1 ∪ outliers axes ps O s.2 ∪ Classes.hitsAt axes ps O s
 have hb {A B:Finset ι}:((A ∪ B).card:ℝ)≤(A.card:ℝ)+B.card:=
  by exact_mod_cast qZ56 A B
 have hc:(J.card:ℝ)≤u+(l:ℝ)+l+d:=by
  obtain ⟨ha,hb'⟩:=qZ3.mp hu
  exact hb.trans (qZ44 (hb.trans (qZ44
   (hb.trans (qZ44 hx (Nat.cast_le.mpr (h.2 _ ha))))
   (Nat.cast_le.mpr (h.2 _ hb')))) hh)
 refine ⟨J ∩ I,qZ52,(Nat.cast_le.mpr (qZ6 qZ50)).trans hc,?_⟩
 intro i hi hn
 have hn':i ∉ J:=fun hj=> hn (mem_inter.mpr ⟨hj,hi⟩)
 simp only [J,mem_union,not_or] at hn'
 have hm:i∈O:=Classical.byContradiction fun h'=>
  hn'.1.1.1 (qZ24.mpr ⟨hi,h'⟩)
 have ha (x) (hp:x∈P) (h:i ∉ outliers axes ps O x):
   x∈(axes i).common (ps i) P:=Classical.byContradiction fun h'=>
  h (qZ2.mpr ⟨hm,qZ24.mpr ⟨hp,h'⟩⟩)
 have ht:¬Classes.touched axes ps s i:=fun hc=> hn'.2 (qZ2.mpr ⟨hm,hc⟩)
 obtain ⟨h₁,h₂,_⟩:=qZ14.mp hs
 apply he i s hs
 exact (Pair.within (X:=axes i) (p:=ps i) (Subset.refl _) b).unit
  (ha _ h₁ hn'.1.1.2) (ha _ h₂ hn'.1.2) (fun h=> ht ⟨b,h⟩)
set_option maxHeartbeats 1600000 in
lemma Schedule.orders (c:Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
  (h:Rlz P F) (p:PairUpper P E w r)
  (hv:v≤r) (hr:∀ O⊆I,O.card=n→Classes.prodP ps O≤r)
  (ht:1≤t) (hp:∀ i∈I,(prime (ps i):ℝ)≤t)
  (hd:0 < d) (hb:2^n*(2*T^66)*(1+log t)^n*v≤ d^n)
  (X:Axis P F b):
  MostlyFixed X ps I E (7*w*(P.card:ℝ)^2/v) (u^3+((8*a:ℕ):ℝ)+(8*a:ℕ)+(d+n)):=by
 obtain ⟨axes,O,ho,h₁,U,hU,h₂,hs⟩:=c.control h
 let S:=E ∩ (U ×ˢ U)
 let D:=S.filter fun s=> ((Classes.hitsAt axes ps O s).card:ℝ)≤ d+n
 have he:S⊆E:=qZ50
 have hu:S⊆U ×ˢ U:=qZ52
 have hd':D⊆S:=qZ4 ..
 have h₃:((E \ S).card:ℝ)≤6*w*(P.card:ℝ)^2/v:=by
  rw [show E \ S=E \ (U ×ˢ U) from sdiff_inter_self_left ..]
  exact p.loss h₂ c.budget.vp hv
 have h₄:((S \ D).card:ℝ)≤w*(P.card:ℝ)^2/v:=by
  apply hs.loss c.grades.toContest.z1 (c.campaign.sub ho).ip p
   (fun _ hO=> hr _ (hO.trans ho)) (qZ26.trans he) (qZ26.trans hu)
   c.budget.vp ht (fun _ hi=> hp _ (ho hi)) hd hb
  intro s hs
  obtain ⟨hs',hn⟩:=qZ24.mp hs
  exact qZ34 fun h'=> hn (qZ2.mpr ⟨hs',h'⟩)
 obtain ⟨Λ,hΛ⟩:=baseline axes ps X
 refine ⟨D,hd'.trans he,(loss_trans h₃ h₄).trans_eq (by ring),Λ,?_⟩
 intro s hs'
 exact hs.few.fixed ho h₁ hΛ (p.off (he (hd' hs'))) (hu (hd' hs')) (qZ2.mp hs').2
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {F:SF} {J K B u v:ℝ} {k:ℕ} {b:Bool} {p:Place F.K} {X:Axis P F b} {x:ℂ} {D E:Finset Seg} {A:Finset Cmp} {s:Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I O:Finset ι} {i:ι}
variable {d t:ℝ} {Λ:ι→WithZero (Multiplicative ℤ)}
lemma RareAt.add {Λ':ι→WithZero (Multiplicative ℤ)}
  (h:RareAt X ps I Λ d s) (h':RareAt X ps O Λ' t s):
  RareAt X ps (I ∪ O) (fun i=> if i∈I then Λ i else Λ' i) (d+t) s:=by
 obtain ⟨J,hJ,hc,he⟩:=h
 obtain ⟨K,hK,hc',he'⟩:=h'
 refine ⟨J ∪ K,union_subset_union hJ hK,?_,?_⟩
 ·apply (Nat.cast_le.mpr (qZ56 _ _)).trans
  rw [Nat.cast_add]; exact qZ44 hc hc'
 intro i hi hn
 dsimp only
 split_ifs with h
 ·exact he i h (fun h=> hn (qZ48 _ h))
 ·exact he' i ((mem_union.mp hi).resolve_left h) (fun h=> hn (qZ55 _ h))
lemma MostlyFixed.add (h:MostlyFixed X ps I E u d) (h':MostlyFixed X ps O E v t):
  MostlyFixed X ps (I ∪ O) E (u+v) (d+t):=by
 obtain ⟨A,ha,h₁,Λ,hΛ⟩:=h
 obtain ⟨B,hb,h₂,Λ',hΛ'⟩:=h'
 refine ⟨A ∩ B,qZ50.trans ha,?_,_,fun s hs=>
  (hΛ s (mem_inter.mp hs).1).add (hΛ' s (mem_inter.mp hs).2)⟩
 rw [sdiff_inter_distrib_right]
 apply (Nat.cast_le.mpr (qZ56 _ _)).trans
 rw [Nat.cast_add]; exact qZ44 h₁ h₂
set_option maxHeartbeats 1600000 in
lemma thin_layer {f:ι→ℕ} (h:Classes.Mlyz I f ((k+1:ℕ):ℝ)):
  ∃ O⊆I,Set.InjOn f ↑O∧Classes.Mlyz (I \ O) f k:=by
 have hs:Set.SurjOn f ↑I ↑(I.image f):=by rw [coe_image]; exact Set.surjOn_image ..
 obtain ⟨O,ho,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn _ _ hs
 refine ⟨O,coe_subset.mp ho,hi,?_⟩
 intro p
 apply Nat.cast_le.mpr
 have hp:=Nat.cast_le.mp (h p)
 by_cases h':p∈I.image f
 ·rw [← he] at h'
  obtain ⟨i,hI,rfl⟩:=qZ7.mp h'
  have hh:((I \ O).filter fun j=> f j=f i) ⊂ I.filter fun j=> f j=f i:=
   ⟨qZ31 _ qZ26,fun h'=> (qZ24.mp (qZ2.mp
    (h' (qZ2.mpr ⟨ho hI,rfl⟩))).1).2 hI⟩
  have:=card_lt_card hh; omega
 have hz:((I \ O).filter fun i=> f i=p)=∅:=by
  apply qZ62.mpr
  intro i hi
  obtain ⟨hi,he⟩:=qZ2.mp hi
  exact h' (qZ7.mpr ⟨i,(qZ24.mp hi).1,he⟩)
 rw [hz,qZ49]
 exact Nat.zero_le _
lemma by_layers {f:ι→ℕ} (h:Classes.Mlyz I f k)
  (hc:∀ O⊆I,Set.InjOn f ↑O→MostlyFixed X ps O E u d):
  MostlyFixed X ps I E (k*u) (k*d):=by
 induction k generalizing I with
 | zero=>
  have hi:I=∅:=by
   apply qZ62.mpr
   intro i hi
   have he:=h (f i)
   rw [Nat.cast_zero] at he
   exact he.not_gt (Nat.cast_pos.mpr (card_pos.mpr ⟨i,qZ2.mpr ⟨hi,rfl⟩⟩))
  rw [hi,Nat.cast_zero,zero_mul,zero_mul]
  exact ⟨E,Subset.refl _,by simp,fun _=> 1,fun s _=> ⟨∅,Subset.refl _,by simp,by simp⟩⟩
 | succ k ih=>
  obtain ⟨O,ho,hf,hm⟩:=thin_layer h
  have he:=(ih hm (fun D hd=> hc _ (hd.trans qZ26))).add (hc _ ho hf)
  rwa [sdiff_union_of_subset ho,← add_one_mul,← add_one_mul,← Nat.cast_succ] at he
lemma small_size {f:ι→ℕ} (h:Classes.Mlyz I f d) (hd:0≤ d)
  (hf:∀ i∈I,(f i:ℝ)≤t) (ht:0≤t):
  (I.card:ℝ)≤(t+1)*d:=by
 apply Classes.by_options (I:=range (⌊t⌋₊+1)) (X:=d)
  (fun i p=> f i=p) (D:=I) ?_ ?_ |>.trans
 ·rw [card_range,Nat.cast_add,Nat.cast_one]
  exact qZ0 (add_le_add_left (Nat.floor_le ht) _) hd
 ·exact fun i hi=> ⟨f i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf i hi))),rfl⟩
 ·exact fun p _ A ha hA=> (Nat.cast_le.mpr (qZ6
   (show A⊆I.filter (fun x=> f x=p) from fun _ hx=> qZ2.mpr
    ⟨ha hx,hA _ hx⟩))).trans (h p)
end E89.Small
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Small
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {F:SF} {K:ℝ} {b:Bool} {X:Axis P F b} {E:Finset Seg} {s:Seg} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I:Finset ι}
variable {d:ℝ}
lemma mostly_trivial (X:Axis P F b) (ps:ι→Place F.K) (E:Finset Seg)
  (hi:(I.card:ℝ)≤ d):
  MostlyFixed X ps I E 0 d:=
 ⟨E,Subset.refl _,by simp,fun _=> 1,fun s _=> ⟨I,Subset.refl _,hi,fun _ hi hn=> (hn hi).elim⟩⟩
end E89.Small
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Levels
open E89.Lattice Motion Local FP
variable {p:Seg} {r:ℤ} {ι:Type} [DecidableEq ι] {I O:Finset ι}
open NumberField IsDedekindDomain
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜]
lemma prime_le_norm (p:Place 𝕜):prime p≤Ideal.absNorm p.asIdeal:=by
 let _:Fact (prime p).Prime:=⟨natPrime p⟩
 let f:=ZMod.castHom (dvd_refl (prime p)) (Res p)
 have h:=Nat.card_le_card_of_injective f f.injective
 rwa [FP.card_res,Nat.card_eq_fintype_card,ZMod.card] at h
lemma dvd_char (p:Place 𝕜):
  p.asIdeal ∣ Ideal.span {(prime p:𝓞 𝕜)}:=by
 let _:p.asIdeal.IsMaximal:=p.isMaximal
 let _:=Ideal.Quotient.field p.asIdeal
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
 apply (reduce p).injective
 rw [map_natCast,map_natCast,map_zero,CharP.cast_eq_zero (Res p)]
lemma norm_le_prime_pow (p:Place 𝕜):
  Ideal.absNorm p.asIdeal≤ prime p^Module.finrank ℚ 𝕜:=by
 have h:=map_dvd Ideal.absNorm (dvd_char p)
 rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
 exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
lemma multiplicity (I:Finset (Place 𝕜)):
  Classes.Mlyz I prime (Module.finrank ℚ 𝕜):=by
 intro l
 let O:=I.filter fun p=> prime p=l
 change (O.card:ℝ)≤_
 rw [Nat.cast_le]
 by_cases h:O.Nonempty
 ·obtain ⟨p,hp⟩:=h
  have hl:Nat.Prime l:=(qZ2.mp hp).2 ▸ natPrime p
  have hd:(∏ q∈O,q.asIdeal) ∣ Ideal.span {(l:𝓞 𝕜)}:=
   prod_dvd_of_coprime (fun q _ r _ hqr=> q.isCoprime_of_ne r hqr)
    (fun q hq=> by rw [← (qZ2.mp hq).2]; exact dvd_char q)
  have he:=map_dvd Ideal.absNorm hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at he
  apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
  apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
  rw [← prod_const]
  exact prod_le_prod' fun q hq=> (qZ2.mp hq).2 ▸ prime_le_norm q
 ·simp [qZ63.mp h]
end E89.Levels
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace E89.Levels
open E89.Lattice Motion Local FP
variable {P:Finset ℂ} {D E:Finset Seg} {A:Finset Cmp} {s p:Seg} {a:ℂ} {k r:ℤ} {C H R B M T Z u v d:ℝ} {ι:Type} [DecidableEq ι] {I O:Finset ι} {i:ι} {F:SF} {b:Bool} {X:Axis P F b}
open NumberField IsDedekindDomain
variable {ps:ι→Place F.K}
variable {G:Finset (Place F.K)} {t w r l:ℝ}
lemma prod_upper (ps:ι→Place F.K) (ht:1≤t) (hp:∀ i∈I,(prime (ps i):ℝ)≤t)
  {n:ℕ} (ho:O⊆I) (hc:O.card≤n):Classes.prodP ps O≤t^n:=by
 apply le_trans _ (qZ8 ht hc)
 unfold Classes.prodP
 rw [← prod_const]
 exact prod_le_prod (fun _ _=> by positivity) fun i h=> hp _ (ho h)
lemma prod_lower (ps:ι→Place F.K) (ht:0≤ l) (hp:∀ i∈I,l≤(prime (ps i):ℝ))
  {n:ℕ} (ho:O⊆I) (hc:O.card=n):l^n≤Classes.prodP ps O:=by
 rw [← hc,← prod_const]
 exact prod_le_prod (fun _ _=> ht) fun i h=> hp _ (ho h)
lemma fixed_mono (h:Small.MostlyFixed X ps I E u d) (hu:u≤v) (hd:d≤t):
  Small.MostlyFixed X ps I E v t:=by
 obtain ⟨D,hD,he,Λ,hΛ⟩:=h
 refine ⟨D,hD,he.trans hu,Λ,fun s hs=> ?_⟩
 obtain ⟨O,hO,hc,ho⟩:=hΛ s hs
 exact ⟨O,hO,hc.trans hd,ho⟩
lemma layered (hl:0≤ l)
  (hs:∀ O⊆G,Set.InjOn prime (O:Set (Place F.K))→
   (∀ i∈O,l≤(prime i:ℝ))→Small.MostlyFixed X id O E u d):
  Small.MostlyFixed X id G E (Module.finrank ℚ F.K*u)
   ((l+1)*Module.finrank ℚ F.K+Module.finrank ℚ F.K*d):=by
 let A:=G.filter fun i=> (prime i:ℝ) < l
 let B:=G.filter fun i=> ¬ (prime i:ℝ) < l
 have ha:=Small.small_size (multiplicity A) (by positivity)
  (fun i hi=> (qZ2.mp hi).2.le) hl
 have hb:Small.MostlyFixed X id B E (Module.finrank ℚ F.K*u)
   (Module.finrank ℚ F.K*d):=
  Small.by_layers (multiplicity B) (fun O ho ip=> hs O (ho.trans (qZ4 _ _)) ip
   (fun i hi=> le_of_not_gt (qZ2.mp (ho hi)).2))
 have e:A ∪ B=G:=filter_union_filter_not_eq _ _
 have hh:=(Small.mostly_trivial X id E ha).add hb
 rwa [zero_add,e] at hh
lemma from_schedule {Y J N K Q:ℝ} {k m n a:ℕ}
  (c:Small.Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
  (h:Rlz P F) (p:Small.PairUpper P E w r)
  (hv:v≤r) (hr:t^n≤r) (ht:1≤t)
  (hp:∀ i∈I,(prime (ps i):ℝ)≤t) (hd:0 < d)
  (hb:2^n*(2*T^66)*(1+log t)^n*v≤ d^n)
  (X:Axis P F b):
  Small.MostlyFixed X ps I E (7*w*P.card^2/v)
   (u^3+(8*a:ℕ)+(8*a:ℕ)+(d+n)):=
 c.orders h p hv (fun _ ho he=> (prod_upper ps ht hp ho he.le).trans hr) ht hp hd hb X
end E89.Levels
end
end
section
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b→∀ᶠ x in atTop,|f x|≤exp (b*x)
lemma grows (ha:0 < a) (t:ℝ):
  ∀ᶠ x in atTop,t≤exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
lemma Rate.lt (h:Rate f a) (hb:a < b):
  ∀ᶠ x in atTop,f x < exp (b*x):=by
 obtain ⟨c,ha,hc⟩:=exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:=@E89.Growth.Rate.lt
set_option maxHeartbeats 1600000 in
lemma Rate.le (h:Rate f a) (hb:a < b):
  ∀ᶠ x in atTop,f x≤exp (b*x):=(h.lt hb).mono fun _ h=> h.le
abbrev _root_.pRa:=@E89.Growth.Rate.le
set_option maxHeartbeats 1600000 in
lemma Rate.const (t:ℝ):Rate (fun _=> t) 0:=fun _ h=> grows h |t|
abbrev _root_.pRc:=@E89.Growth.Rate.const
set_option maxHeartbeats 1600000 in
lemma Rate.self:Rate (fun x=> x) 0:=by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [abs_of_nonneg hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤exp (b/2*x):=by linarith [add_one_le_exp (b/2*x)]
 exact le_trans (le_of_eq (show x=2/b*(b/2*x) by field_simp))
  (qZ28 hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:=@E89.Growth.Rate.self
set_option maxHeartbeats 1600000 in
lemma Rate.power (a:ℝ):Rate (fun x=> exp (a*x)) a:=by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact qZ57.mpr (qZ0 hb.le hx)
abbrev _root_.pRe:=@E89.Growth.Rate.power
set_option maxHeartbeats 1600000 in
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=> f x*g x) (a+b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact qZ28 hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:=@E89.Growth.Rate.mul
set_option maxHeartbeats 1600000 in
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=> f x/exp (b*x)) (a-b):=by
 simpa only [neg_mul,exp_neg,sub_eq_add_neg,qZ61] using h.mul (Rate.power (-b))
abbrev _root_.pRg:=@E89.Growth.Rate.div
set_option maxHeartbeats 1600000 in
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=> f x^n) (n*a):=by
 induction n with
 | zero=> simpa using Rate.const 1
 | succ n ih=>
  simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:=@E89.Growth.Rate.pow
set_option maxHeartbeats 1600000 in
lemma Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x=> f x+g x) (max a b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between hc
 filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
  grows (sub_pos.mpr hv) 2] with x hx hy hz
 calc
  _≤|f x|+|g x|:=abs_add_le _ _
  _≤exp (u*x)+exp (u*x):=qZ44 hx hy
  _≤exp (c*x):=by
   rw [← two_mul,show c*x=(c-u)*x+u*x by ring,exp_add]
   exact qZ0 hz (exp_pos _).le
abbrev _root_.pRi:=@E89.Growth.Rate.add
set_option maxHeartbeats 1600000 in
lemma Rate.mono (h:Rate f a) (hb:a≤ b):Rate f b:=
 fun c hc=> h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
lemma Rate.ceil (h:Rate f 0):Rate (fun x=> (⌈f x⌉₊:ℝ)) 0:=by
 intro c hc
 filter_upwards [h c hc,(Rate.const 2 |>.mul h).le (b:=c) (by simpa),
  grows hc 2] with x hx hy hz
 rw [abs_of_nonneg (by positivity)]
 by_cases hf:f x≤0
 ·simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
 ·linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
variable {f:ℝ→ℝ} {a b:ℝ}
set_option maxHeartbeats 1600000 in
lemma Rate.subpower (h:Rate f a) (hb:0 < b):
  ∀ᶠ x in atTop,f x≤exp (exp (b*x)):=by
 filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b:=b) (by simpa)]
  with x hx hy
 exact hx.trans (qZ57.mpr hy)
lemma pow_scale (a x:ℝ) (n:ℕ):
  exp (a*x)^n=exp ((n*a)*x):=by rw [qZ23,exp_nat_mul]
lemma pow_scale_le (x y:ℝ) (n:ℕ):exp x^n≤exp y ↔ (n:ℝ)*x≤y:=by
 rw [← exp_nat_mul,qZ57]
set_option maxHeartbeats 1600000 in
lemma double (ha:a < b) (n:ℕ):
  ∀ᶠ x in atTop,exp (exp (a*x))^n≤exp (exp (b*x)):=by
 simp_rw [pow_scale_le]
 exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
variable {a b c:ℝ}
open Local E89.Lattice FP Motion NumberField
variable {x C R δ:ℝ} {n:ℕ}
def big (δ x:ℝ):=exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
lemma big_ge (hd:0 < δ) (C:ℝ):∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
set_option maxHeartbeats 1600000 in
lemma big_bound (ha:0 < δ) (b:ℝ):
  ∀ᶠ x in atTop,exp (b*x)≤ big δ x:=(Rate.power b).subpower ha
lemma big_pow (ha:a < b) (n:ℕ):
  ∀ᶠ x in atTop,big a x^n≤ big b x:=double ha n
lemma big_mono (hx:0≤x) (ha:a≤ b):big a x≤ big b x:=
 qZ57.mpr (qZ57.mpr (qZ0 ha hx))
lemma big_one (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
def bins (c x:ℝ):=⌈c*x⌉₊
set_option maxHeartbeats 1600000 in
lemma bins_rate (c:ℝ):Rate (fun x=> (bins c x:ℝ)) 0:=
 Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))
set_option maxHeartbeats 1600000 in
lemma slack_rate (c:ℝ):Rate (fun x=>
  Additive.binaryLoss (200*bins c x)+bins c x) 0:=by
 unfold Additive.binaryLoss Additive.samples
 push_cast
 apply Rate.mono
 repeat' first | exact bins_rate c | apply Rate.const | apply Rate.mul | apply Rate.add | apply Rate.pow
 norm_num
set_option maxHeartbeats 1600000 in
lemma bin_choices (hc:0 < c) (hd:0 < δ) (n:ℕ):
  ∀ᶠ x in atTop,0 < bins c x∧2*n≤200*bins c x∧
   exp (c*x)≤exp (bins c x)∧exp (c*x)^50≤2^(200*bins c x)∧
   (2:ℝ)^(200*bins c x)≤ big δ x∧
   exp (Additive.binaryLoss (200*bins c x)+bins c x)≤ big δ x:=by
 have hm:∀ᶠ x in atTop,((200:ℝ)*bins c x)*log 2≤exp (δ*x):=by
  apply Rate.le
  ·exact ((Rate.const 200 |>.mul (bins_rate c)).mul (Rate.const _))
  ·simpa
 filter_upwards [hm,(slack_rate c).le hd,
  (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (2*(n:ℝ))),
  eventually_gt_atTop (0:ℝ)] with x h₁ h₂ h₃ hx
 have hk:c*x≤ bins c x:=Nat.le_ceil _
 have h₄:2*(n:ℝ)≤ bins c x:=le_trans h₃ hk
 have h₅:2*n≤ bins c x:=by exact_mod_cast h₄
 have h₆:0 < c*x:=mul_pos hc hx
 have he:(2:ℝ)^(200*bins c x)=exp ((200*bins c x)*log 2):=by
  rw [← Nat.cast_ofNat (n:=200) (R:=ℝ),← Nat.cast_mul,exp_nat_mul,exp_log (by norm_num)]
 refine ⟨Nat.ceil_pos.mpr h₆,by omega,qZ57.mpr hk,?_,?_,qZ57.mpr h₂⟩
 ·rw [he,← exp_nat_mul,qZ57]
  norm_num
  nlinarith [qZ1 log_two_gt_d9.le (Nat.cast_nonneg (bins c x):(0:ℝ)≤_)]
 ·rw [he]
  exact qZ57.mpr h₁
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
variable {a b c:ℝ}
open Local E89.Lattice FP Motion NumberField
variable {F:SF} {x K Q Z M B A T δ r:ℝ} {n k m:ℕ} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I O:Finset ι}
structure Space (K Q Z B M t:ℝ) (n:ℕ) (k m:ℕ) extends Reserves K Z B M k m where
 size:2*n≤ m
 signs:(4:ℝ)^n≤M
 primes:t^n≤2^m
 sample:8*((n:ℝ)*2)≤Q
 pack:B*(B^257)^(n*2)≤K
set_option maxHeartbeats 1600000 in
lemma space_choice (hd:0 < δ) (hz:0 < a) (hb:5000*a≤ b) (A:ℝ) (n:ℕ):
  ∀ᶠ x in atTop,∃ k m,Space (big (δ/2) x) (exp (0.001*x)) (exp (a*x))
   (big (δ/4) x) (exp (b*x)) (exp (A*x)) n k m:=by
 let c:=max b (n*A)
 have hc:b≤c:=le_max_left _ _
 have hc':n*A≤c:=le_max_right _ _
 have hb':0 < b:=by linarith
 have hd':0 < δ/4:=by positivity
 have hd'':δ/4 < δ/2:=by linarith
 filter_upwards [bin_choices (hb'.trans_le hc) hd' n,
  grows hz 1024,grows hb' (4^n),grows (show (0:ℝ) < 0.001 by norm_num) (8*(n*2)),
  (Rate.pow (Rate.power a) 1000).subpower hd',
  big_pow hd'' 512,big_pow hd'' (1+257*(n*2)),eventually_ge_atTop 0]
  with x h h₁ h₂ h₃ h₄ h₅ h₆ hx
 obtain ⟨hk,hl,he,hs,hu,hd⟩:=h
 have hm:exp (b*x)≤exp (c*x):=qZ57.mpr (qZ0 hc hx)
 refine ⟨bins c x,200*bins c x,
  ⟨⟨⟨h₁,h₄,h₅⟩,?_,hm.trans he,hk,by omega,(qZ10 (exp_pos _).le hm _).trans hs,
   hu,hd⟩,hl,h₂,?_,h₃,?_⟩⟩
 ·rw [pow_scale,qZ57]
  exact qZ0 (by norm_num; exact hb) hx
 ·apply le_trans _ hs
  rw [pow_scale,pow_scale,qZ57]
  apply qZ0 _ hx
  push_cast
  linarith
 ·rwa [pow_add,pow_one,pow_mul] at h₆
set_option maxHeartbeats 1600000 in
lemma Space.joint (r:Space K Q Z B M T n k m)
  (ht:1≤T) (hp:∀ i∈I,(prime (ps i):ℝ)≤T) (ho:O⊆I) (hc:O.card≤n)
  (ip:Function.Injective (prime ∘ Small.atList ps O)):
  JointRoom (system (Small.atList ps O) ip) K Q Z B M k m:=by
 have hb:1≤B:=le_trans (qZ37 (by linarith [r.base]:1≤Z)) r.large
 refine ⟨r.toReserves,?_,?_,?_,?_,?_⟩
 ·rw [Fintype.card_coe]
  exact (Nat.mul_le_mul_left _ hc).trans r.size
 ·rw [Fintype.card_coe]
  exact (qZ8 (by norm_num) hc).trans r.signs
 ·have h:=(Levels.prod_upper ps ht hp ho hc).trans r.primes
  unfold Digits.moduli system Small.atList
  rw [Finset.univ_eq_attach,prod_attach O (fun i=> prime (ps i))]
  unfold Classes.prodP at h
  exact_mod_cast h
 ·rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  push_cast
  exact (by gcongr:8*((O.card:ℝ)*2)≤8*((n:ℝ)*2)).trans r.sample
 ·rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  apply le_trans _ r.pack
  gcongr
  exact qZ37 hb
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
open Local E89.Lattice FP Motion NumberField
variable {P:Finset ℂ} {x C H N j δ:ℝ} {n:ℕ}
structure Region (P:Finset ℂ) (C H N δ x:ℝ) extends Regular P C H where
 one:1≤C
 cap:H≤P.card
 space:big δ x≤ H
 many:big δ x≤N
 law:RectLaw P H N (2*exp (0.001*x)*exp (0.001*x)^2)
  (Local.scale P C/exp (0.7*x))
set_option maxHeartbeats 1600000 in
lemma stage_choice (hd:0 < δ) (hj:100≤j):
  ∀ᶠ x in atTop,∀ {P C H N},Region P C H N δ x→
   Stage P C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
    (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)):=by
 have hs:∀ᶠ x in atTop,exp (j*x)^2*1024*exp (0.7*x)≤exp ((2*j+10)*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have ht:∀ᶠ x in atTop,4*exp (0.001*x)*exp (j*x)≤exp ((2*j+10)*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hr:∀ᶠ x in atTop,exp (0.7*x)^110≤exp (j*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hl:∀ᶠ x in atTop,exp (0.001*x)≤exp (0.7*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hs,ht,hr,hl,
  grows (show (0:ℝ) < 0.7 by norm_num) 1024,grows (show (0:ℝ) < 0.001 by norm_num) 4096,
  big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
  (Rate.pow (Rate.power 0.7) 100).subpower hd]
  with x hs ht hr hl hy hq hk hj' hu P C H N h
 have h₁:=big_one (δ/2) x
 have h₂:=(qZ30 h₁ (by decide:2≠0)).trans hk
 refine ⟨h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
  (h₂.trans h.space).trans h.cap,hu.trans h.space,h.law⟩
 apply le_trans _ (hk.trans h.many)
 rw [sq]
 exact qZ0 hj' (by linarith)
set_option maxHeartbeats 1600000 in
lemma region_first (C:ℝ) (hc:1≤C) (hC:SparseCount C):
  ∀ᶠ n in atTop,∀ P:Finset ℂ,P.card=n→ ratio P≤1→
   ∀ N,big 0.1 (W n)≤N→Region P C (big 0.15 (W n)) N 0.1 (W n):=by
 have he:∀ᶠ x in atTop,4*(2*exp (0.001*x)*exp (0.001*x)^2)^2*
   (C*exp (1*x)/exp (0.7*x)+128*C*exp (0.15*x)) < exp (0.5*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hu:∀ᶠ x in atTop,2*(2*exp (0.001*x)*exp (0.001*x)^2)≤ big 0.15 x:=by
  apply Rate.subpower
  ·(repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
  ·norm_num
 have hn:∀ᶠ x in atTop,2*big 0.15 x≤ big 1 x:=by
  filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
   big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
  exact le_trans (by rw [sq]; gcongr) hy
 filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
  tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
  tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
  with n he hu hn h₂ hx h₁ P hP hp N hN
 subst n
 have hw:exp (W P.card)=L P.card:=exp_log (L_pos h₁)
 have hn':big 0.15 (W P.card)≤P.card:=by
  have h:big 1 (W P.card)=2*(P.card:ℝ):=by
   rw [big,one_mul,hw,L,exp_log (by positivity)]
  rw [h] at hn
  linarith
 have hr:Regular P C (big 0.15 (W P.card)):=⟨hC,by linarith,h₁,h₂⟩
 refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,hr.first hp (by positivity) (hu.trans hn') ?_⟩
 rw [one_mul,hw,show (0.5:ℝ)*W P.card=W P.card/2 by ring,Real.exp_half,hw] at he
 unfold Local.scale big
 rw [log_exp]
 convert mul_lt_mul_of_pos_left he (by positivity:0 < (P.card:ℝ)^3) using 1
 ·rfl
 ·ring
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
open Local E89.Lattice FP Motion NumberField
variable {F:SF} {x K A:ℝ} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I:Finset ι}
lemma norm_estimate (hd:(Module.finrank ℚ F.K:ℝ)≤100*x^3)
  (hA:0≤A) (hx:0≤x) (h:∀ i∈I,(prime (ps i):ℝ)≤exp (A*x)) (i:ι)
  (hi:i∈I):
  (Ideal.absNorm (ps i).asIdeal:ℝ)≤exp (100*x^3*(A*x)):=by
 apply le_trans (Nat.cast_le.mpr (Levels.norm_le_prime_pow (ps i)))
 rw [Nat.cast_pow]
 apply le_trans (qZ10 (by positivity) (h i hi) _)
 rw [← exp_nat_mul,qZ57]
 exact qZ0 hd (by positivity)
end E89.Growth
end
end
section
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
open Local E89.Lattice FP Motion NumberField
variable {x A γ η:ℝ} {n l:ℕ}
structure Exponents (A γ η t:ℝ) (l n:ℕ):Prop where
 high:1≤A
 low:0 < γ
 start:0 < l
 cost:20000000000 < (l:ℝ)*γ
 base:20000000000 < t
 cover:(↑(2*(8*l)):ℝ)*A < t
 saving:0 < η
 margin:η < γ/100
 budget:4*((l:ℝ)+1)*η < 0.001
 length:8*l≤n
 moment:66*t+η < (n:ℝ)*γ
lemma exponents (hA:1≤A) (hg:0 < γ):
  ∃ η t l n,Exponents A γ η t l n:=by
 obtain ⟨l,hl⟩:=exists_nat_gt (20000000000/γ)
 have h:=(div_lt_iff₀ hg).mp hl
 have hp:(0:ℝ) < l:=(by positivity:(0:ℝ) < 20000000000/γ).trans hl
 have h₁:0 < 4*((l:ℝ)+1):=by positivity
 obtain ⟨η,he,hη⟩:=exists_between
  (show (0:ℝ) < min (γ/100) (0.001/(4*((l:ℝ)+1))) by positivity)
 let t:ℝ:=20000000001+↑(2*(8*l))*A
 obtain ⟨n,hn⟩:=exists_nat_gt (max ((66*t+η)/γ) (↑(8*l):ℝ))
 obtain ⟨ha,hb⟩:=max_lt_iff.mp hn
 refine ⟨η,t,l,n,hA,hg,Nat.cast_pos.mp hp,h,?_,?_,he,(lt_min_iff.mp hη).1,?_,
  (Nat.cast_lt.mp hb).le,(div_lt_iff₀ hg).mp ha⟩
 ·have hh:0≤(↑(2*(8*l)):ℝ)*A:=qZ42 (by positivity) (by linarith)
  unfold t
  linarith
 ·unfold t
  linarith
 ·rw [mul_comm]
  exact (lt_div_iff₀ h₁).mp (lt_min_iff.mp hη).2
variable {t:ℝ}
set_option maxHeartbeats 1600000 in
lemma Exponents.limits (h:Exponents A γ η t l n):
  ∀ᶠ x in atTop,2*exp (1260000*x)^9204*((exp (0.7*x)^64)^17)^8≤exp (γ*x)^l∧
   exp (A*x)^(2*(8*l))≤exp (t*x)∧
   2*exp (1260000*x)^9204≤exp (t*x)^16∧
   2*Small.overhead n*exp (0.7*x)≤exp (t*x)∧
   2^n*(2*exp (t*x)^66)*(1+A*x)^n*exp (η*x)≤exp (γ*x)^n:=by
 have hc:=h.cost
 have hb:=h.base
 have hm:=h.moment
 have hl:=h.cover
 simp_rw [pow_scale γ,pow_scale t _ 16]
 repeat' apply Eventually.and
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·exact (Rate.pow (Rate.power A) _).le hl
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
open Local E89.Lattice FP Motion NumberField
variable {x A δ γ η:ℝ} {n l:ℕ}
variable {t:ℝ} (h:Exponents A γ η t l n)
include h
set_option maxHeartbeats 1600000 in
lemma Exponents.area:
  ∀ᶠ x in atTop,1000*Small.overhead n*exp (η*x)≤exp ((2*η)*x)∧
   exp ((2*η)*x)^4≤exp (0.001*x)∧
   3*(4*(256*exp ((2*η)*x)^2))^(l+1)≤exp (0.001*x):=by
 have he:=h.saving
 have hb:=h.budget
 have hp:1≤ l:=h.start
 have hl:(1:ℝ)≤ l:=by exact_mod_cast hp
 repeat' apply Eventually.and
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  nlinarith
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
lemma Exponents.rates:
  ∀ᶠ x in atTop,
   100*x^3*(7/exp (η*x))≤exp ((-η/2)*x)∧
   (exp (γ*x)+1)*(100*x^3)+100*x^3*
    (exp ((2*η)*x)^3+(8*l:ℕ)+(8*l:ℕ)+(exp (γ*x)+n))≤exp ((2*γ)*x):=by
 have he:=h.saving
 have hb:=h.margin
 have hg:=h.low
 apply Eventually.and
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  exact ⟨⟨by linarith,hg⟩,by linarith,hg⟩
set_option maxHeartbeats 1600000 in
lemma Exponents.space (hd:0 < δ):
  ∀ᶠ x in atTop,(exp (A*x)+1)*(100*x^3)≤ big (δ/4) x∧
   exp (100*x^3*(A*x))≤ big (δ/4) x∧
   (big (δ/4) x)^(n+1)*(big (δ/4) x)^(2*n)≤ big δ x∧
   ((exp (0.7*x)^64)^17)^4≤ big δ x∧
   (exp (t*x)^1024)^80≤ big δ x∧(exp (t*x)^1024)^40≤ big δ x∧
   exp (A*x)^n*exp (t*x)^8≤ big δ x∧
   16*exp ((2*η)*x) < big δ x:=by
 repeat' apply Eventually.and
 ·apply Rate.subpower
  ·(repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
  ·positivity
 ·simp only [big,qZ57]
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 ·simp_rw [← pow_add]
  exact big_pow (by linarith) _
 ·apply Rate.subpower _ hd
  (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
 ·apply Rate.subpower _ hd
  (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
 ·apply Rate.subpower _ hd
  (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
 ·apply Rate.subpower _ hd
  (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
 ·filter_upwards [((Rate.const 17).mul (Rate.power (2*η))).subpower hd] with x hx
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)) hx
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
open Local E89.Lattice FP Motion NumberField
variable {P:Finset ℂ} {D:Finset Seg} {F:SF} {x C H N K A δ γ η:ℝ} {n k m l:ℕ} {ι:Type} [DecidableEq ι] {ps:ι→Place F.K} {I:Finset ι}
variable {t:ℝ} (h:Exponents A γ η t l n)
include h
set_option maxHeartbeats 1600000 in
lemma Exponents.schedule (hd:0 < δ):
  ∀ᶠ x in atTop,∀ {P C H N},Region P C H N δ x→
   ∀ {F:SF},(Module.finrank ℚ F.K:ℝ)≤100*x^3→
   ∀ I:Finset (Place F.K),Set.InjOn prime (I:Set (Place F.K))→
   (∀ i∈I,exp (γ*x)≤(prime i:ℝ))→(∀ i∈I,(prime i:ℝ)≤exp (A*x))→
   ∃ k m,Small.Schedule P I (F:=F) id C H (exp (0.001*x)) (exp (0.7*x))
    (exp (100*x)) N (big (δ/2) x) (exp (0.001*x)) (exp (210*x))
    (big (δ/4) x) (exp (1260000*x)) (exp ((2*η)*x)) (exp (η*x)) (exp (t*x)) k m n l:=by
 have st:=stage_choice hd (le_refl 100)
 rw [show (2:ℝ)*100+10=210 by norm_num] at st
 have ht:0 < t:=by linarith [h.base]
 have hA:0≤A:=by linarith [h.high]
 filter_upwards [st,space_choice hd (show (0:ℝ) < 210 by norm_num)
   (show (5000:ℝ)*210≤1260000 by norm_num) A n,
  h.limits,h.area,h.space hd,grows (show (0:ℝ) < 0.7 by norm_num) (Small.overhead n),
  grows h.saving 16,grows ht 1024,big_ge (show 0 < δ/4 by positivity) (n+1),
  eventually_ge_atTop (0:ℝ)] with x hs hr hl ha hd' hy hv ht' hb hx P C H N hP F hf I ip hlo hhi
 obtain ⟨h₁,h₂,h₃,h₄,_⟩:=hl
 obtain ⟨h₅,h₆,h₇⟩:=ha
 obtain ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩:=hd'
 obtain ⟨k,m,hr⟩:=hr
 have he:1≤exp (A*x):=one_le_exp_iff.mpr (qZ42 hA hx)
 have hz:=hP.space.trans hP.cap
 have hs':=hs hP
 have hi:(I.card:ℝ)≤ big (δ/4) x:=by
  apply le_trans (Small.small_size (Levels.multiplicity I) (by positivity) hhi (exp_pos _).le)
  exact le_trans (qZ1 hf (by positivity)) h₈
 refine ⟨k,m,⟨⟨hs',ip,fun i h=> ?_,fun _ ho hc=> hr.joint (ps:=id) he hhi ho hc⟩,
  ⟨hi,hb,h₁₀.trans hP.many,h₅,hv,h₆⟩,
  ⟨hs'.base,hy,h.length,h.start,h₁₁.trans hP.space,?_⟩,
  ⟨⟨hP.toRegular,hP.one,ht',h₁₂.trans hz,h₁₃.trans hP.space⟩,?_,?_,h₃,h₄⟩,
  h₁₅.trans_le hz,h₇⟩⟩
 ·exact (norm_estimate (ps:=id) hf hA hx hhi i h).trans h₉
 ·intro D ho hc
  exact h₁.trans (Levels.prod_lower id (exp_pos _).le hlo ho hc)
 ·intro D ho hc
  exact (Levels.prod_upper id he hhi ho hc).trans h₂
 ·intro D ho hc
  exact (qZ0 (Levels.prod_upper id he hhi ho hc)
   (by positivity)).trans (h₁₄.trans hP.space)
end E89.Growth
end
section
open Finset Real Filter
open scoped Classical
namespace E89.Growth
variable {c:ℝ}
open Local E89.Lattice FP Motion NumberField
variable {P:Finset ℂ} {E:Finset Seg} {F:SF} {x C H N K A δ γ η w r:ℝ} {n k m l:ℕ} {ι:Type} [DecidableEq ι] {I O:Finset ι}
variable {t:ℝ} (h:Exponents A γ η t l n)
include h
set_option maxHeartbeats 1600000 in
lemma Exponents.orders (hd:0 < δ):
  ∀ᶠ x in atTop,∀ {P C H N},Region P C H N δ x→
   ∀ {F:SF},Rlz P F→(Module.finrank ℚ F.K:ℝ)≤100*x^3→
   ∀ {E w r},Small.PairUpper P E w r→0≤w→exp ((n*A+η)*x)≤r→
   ∀ I:Finset (Place F.K),(∀ i∈I,(prime i:ℝ)≤exp (A*x))→
   ∀ {i:Bool} (X:Axis P F i),Small.MostlyFixed X id I E
    (exp ((-η/2)*x)*w*P.card^2) (exp ((2*γ)*x)):=by
 filter_upwards [h.schedule hd,h.limits,h.rates,eventually_ge_atTop (0:ℝ)]
  with x hs hl hb hx P C H N hP F hF hf E w r p hw hr I hi i X
 have hA:0≤A:=by linarith [h.high]
 have he:=h.saving
 have hv:exp (η*x)≤r:=le_trans (qZ57.mpr
  (qZ0 (le_add_of_nonneg_left (by positivity)) hx)) hr
 have ht:exp (A*x)^n≤r:=by
  rw [pow_scale]
  exact le_trans (qZ57.mpr
   (qZ0 (qZ43 he.le) hx)) hr
 have h₁:=hl.2.2.2.2
 rw [← log_exp (A*x)] at h₁
 have ho:=Levels.layered (X:=X) (G:=I) (exp_pos (γ*x)).le
  (fun O hO ip lo=> by
   have up:∀ i∈O,(prime i:ℝ)≤exp (A*x):=fun i h=> hi _ (hO h)
   obtain ⟨k,m,c⟩:=hs hP hf O ip lo up
   exact Levels.from_schedule c hF p hv ht (one_le_exp_iff.mpr (qZ42 hA hx))
    up (exp_pos _) h₁ X)
 apply Levels.fixed_mono ho
 ·calc
   _=(Module.finrank ℚ F.K:ℝ)*(7/exp (η*x))*w*P.card^2:=by ring
   _≤_:=by
    gcongr
    exact (qZ0 hf (by positivity)).trans hb.1
 ·apply le_trans _ hb.2
  gcongr
omit h in
lemma all_small (hd:0 < δ) (hA:1≤A) (hg:0 < γ):
  ∃ e:ℝ,0 < e∧∀ᶠ x in atTop,∀ {P C H N},Region P C H N δ x→
   ∀ {F:SF},Rlz P F→(Module.finrank ℚ F.K:ℝ)≤100*x^3→
   ∀ I:Finset (Place F.K),(∀ i∈I,(prime i:ℝ)≤exp (A*x))→
   ∀ {i:Bool} (X:Axis P F i),Small.MostlyFixed X id I P.offDiag
    (exp ((-e)*x)*P.card^2) (exp ((2*γ)*x)):=by
 obtain ⟨η,t,l,n,h⟩:=exponents hA hg
 refine ⟨η/2,half_pos h.saving,?_⟩
 filter_upwards [h.orders hd] with x hs P C H N hP F hF hf I hi i X
 simpa only [neg_div,mul_one] using
  hs hP hF hf (Small.plain P (exp_pos _)) zero_le_one le_rfl I hi X
end E89.Growth
end
end

open Filter Finset Real E89 E89.Growth E89.FP E89.Lattice
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1.H2:=by
 intro hsparse A γ hA hg
 obtain ⟨C,hc,hC⟩:=Motion.sparse_of_pairs hsparse
 obtain ⟨e,he,hs⟩:=Growth.all_small (δ:=0.1) (by norm_num) hA hg
 refine ⟨e,he,?_⟩
 filter_upwards [Growth.region_first C hc hC,tendsto_W.eventually hs]
  with n hr hs P hP hp K nf hK hd u v hu f hf I hI
 let F:SF:=⟨K,hK⟩
 let hF:Rlz P F:=⟨u,v,hu,fun z hz=> (hf z hz) ▸ (f z).property⟩
 let X:=Axis.original hF false
 have hpoint:∀ z∈P,X.atPt z=f z:=by
  intro z hz
  apply Subtype.ext
  change (asField F (u*z+v):ℂ)=(f z:ℂ)
  rw [asField_coe (hF.image z hz),hf z hz]
 have hh:=hs (hr P hP hp (big 0.1 (W n)) le_rfl) hF hd I hI X
 obtain ⟨D,hD,hcard,l,hl⟩:=hh
 refine ⟨D,hD,?_,l,?_⟩
 ·simpa only [hP,E89.W,E89.L] using hcard
 intro z hz
 obtain ⟨J,hJ,hsize,hval⟩:=hl z hz
 refine ⟨J,hJ,?_,?_⟩
 ·simpa only [qZ23,E89.W,E89.L] using hsize
 intro i hi hij
 have heq:X.delta z=f z.2-f z.1:=by
  rw [Axis.delta,hpoint z.2 (qZ14.mp (hD hz)).2.1,
   hpoint z.1 (qZ14.mp (hD hz)).1]
 have hv:=hval i hi hij
 change i.valuation K (X.delta z)=l i at hv
 rwa [heq] at hv
end
