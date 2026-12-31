import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/- 根据 Liam Price 的 Planar89 改编，Apache-2.0。https://github.com/Leeham06972452/erdos-89 -/
noncomputable section
open Finset Real Filter
open scoped Pointwise
abbrev a0:= @mul_le_mul_of_nonneg_right
abbrev a1:= @mul_le_mul_of_nonneg_left
abbrev a2:= @mem_filter
abbrev a3:= @add_one_le_exp
abbrev a4:= @exp_le_exp
abbrev a5:= @mem_product
abbrev a6:= @sum_le_sum
abbrev a7:= @sum_le_sum_of_subset_of_nonneg
abbrev a8:= @mem_image_of_mem
abbrev a9:= @pow_le_pow_left₀
abbrev a10:= @card_le_card
abbrev a11:= @mem_image
abbrev a12:= @mul_nonneg
abbrev a13:= @filter_subset
abbrev a14:= @sum_fiberwise_of_maps_to
abbrev a15:= @sum_congr
abbrev a16:= @sq_nonneg
abbrev a17:= @card_image_of_injective
abbrev a18:= @sum_filter_add_sum_filter_not
abbrev a19:= @mul_assoc
abbrev a20:= @exp_nat_mul
abbrev a21:= @mem_offDiag
abbrev a22:= @mem_nonZeroDivisors_iff_ne_zero
abbrev a23:= @le_of_mul_le_mul_right
abbrev a24:= @add_le_add
abbrev a25:= @mul_le_mul
abbrev a26:= @mul_le_of_le_one_left
abbrev a27:= @log_le_iff_le_exp
abbrev a28:= @sum_add_distrib
abbrev a29:= @mem_union_right
abbrev a30:= @sum_const
abbrev a31:= @le_add_of_nonneg_right
abbrev a32:= @mul_ne_zero
abbrev a33:= @eq_empty_iff_forall_notMem
abbrev a34:= @log_le_log
abbrev a35:= @sum_filter
abbrev a36:= @sub_eq_add_neg
abbrev a37:= @one_le_exp_iff
abbrev a38:= @norm_nonneg
abbrev a39:= @div_le_iff₀
abbrev a40:= @card_product
abbrev a41:= @sum_sub_distrib
abbrev a42:= @mem_union_left
abbrev a43:= @card_eq_sum_card_fiberwise
abbrev a44:= @mem_powersetCard
abbrev a45:= @zero_le_one
abbrev a46:= @lt_of_lt_of_le
abbrev a47:= @exp_le_one_iff
abbrev a48:= @div_eq_mul_inv
abbrev a49:= @abs_of_nonneg
abbrev a50:= @le_mul_of_one_le_left
abbrev a51:= @sum_nonneg
abbrev a52:= @norm_ne_zero_iff
abbrev a53:= @card_image_le
abbrev a54:= @one_div_le_one_div_of_le
abbrev a55:= @card_univ
abbrev a56:= @div_mul_cancel₀
abbrev a57:= @card_image_of_injOn
abbrev a58:= @prod_const
abbrev a59:= @mul_left_cancel₀
abbrev a60:= @mem_powerset
abbrev a61:= @le_mul_of_one_le_right
abbrev a62:= @log_le_sub_one_of_pos
abbrev a63:= @log_nonneg
abbrev a64:= @sum_empty
abbrev a65:= @lt_of_not_ge
abbrev a66:= @norm_sum_le
abbrev a67:= @sum_image
abbrev a68:= @mul_right_comm
abbrev a69:= @Nat.cast_nonneg
abbrev a70:= @Nat.cast_le
abbrev a71:= @Nat.cast_pos
abbrev a72:= @Nat.cast_mul
abbrev a73:= @Nat.cast_pow
abbrev a74:= @Nat.cast_one
section
section
open Filter Finset Asymptotics
open scoped Classical
namespace z3
variable {X:Type*} [MetricSpace X]
lemma z161 {P:Finset X} {r:ℝ}:
  r∈distanceSet P ↔ ∃ x∈P,∃ y∈P,x≠y∧dist x y=r:= by
 constructor
 ·intro hr
  obtain ⟨⟨x,y⟩,hp,e⟩:= a11.mp hr
  obtain ⟨hx,hy,h⟩:= a21.mp hp
  exact ⟨x,hx,y,hy,h,e⟩
 ·rintro ⟨x,hx,y,hy,h,rfl⟩
  exact a11.mpr ⟨(x,y),a21.mpr ⟨hx,hy,h⟩,rfl⟩
end z3
end
end
section
section
open Finset
open scoped Classical
namespace z3
variable {α β:Type*} [DecidableEq β]
def z57 (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z => f z.1=f z.2
lemma z160 {S:Finset α} {f:α→β} {z:α × α}:
  z∈z57 S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:= by
 simp only [z57,a2,a5,and_assoc]
lemma z61 {S T:Finset α} (h:S⊆T) (f:α→β):
  z57 S f⊆z57 T f:= by
 intro z hz
 obtain ⟨hx,hy,e⟩:= z160.mp hz
 exact z160.mpr ⟨h hx,h hy,e⟩
lemma z60 (S:Finset α) (f:α→β) (b:β):
  ((z57 S f).filter fun z => f z.1=b) =
   (S.filter (fun x => f x=b)) ×ˢ (S.filter (fun x => f x=b)):= by
 ext z
 simp only [a2,z160,a5]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma z58 {S:Finset α} {f:α→β} {B:Finset β}
  (h:∀ x∈S,f x∈B):
  (z57 S f).card=∑ b∈B,(S.filter fun x => f x=b).card^2:= by
 rw [a43 (f:= fun z => f z.1) (t:= B)
  (s:= z57 S f) (fun z hz => h z.1 (z160.mp hz).1)]
 exact a15 rfl fun b _ => by rw [z60,a40,sq]
lemma z59 {S:Finset α} {f:α→β} {B:Finset β}
  (h:∀ x∈S,f x∈B):
  S.card^2≤ B.card*(z57 S f).card:= by
 rw [z58 h,a43 (f:= f) (s:= S) (t:= B) h]
 exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:= dist p.1 p.2
end Distances
end z3
end
end
section
section
open Finset
open scoped Classical ComplexConjugate
namespace z3
abbrev Segment:= ℂ × ℂ
abbrev z0:= Segment × Segment
def vec (p:Segment):ℂ:= p.2 - p.1
@[simp] theorem norm_vec (p:Segment):‖vec p‖=lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma z314 {P:Finset ℂ} {p:Segment} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (a21.mp hp).2.2.symm
structure Motion where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace Motion
def act (g:Motion) (z:ℂ):ℂ:= g.u*z+g.v
def domain (P:Finset ℂ) (g:Motion):Finset ℂ:=
 P.filter fun z => g.act z∈P
def k (P:Finset ℂ) (g:Motion):ℕ:= (domain P g).card
lemma mem_domain {P:Finset ℂ} {g:Motion} {z:ℂ}:
  z∈domain P g ↔ z∈P∧g.act z∈P:= a2
lemma k_le (P:Finset ℂ) (g:Motion):k P g≤ P.card:=
 a10 (a13 ..)
lemma z88 {g h:Motion} {x y:ℂ} (hxy:x≠y)
  (hx:g.act x=h.act x) (hy:g.act y=h.act y):g=h:= by
 have du:g.u=h.u:= by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [mul_sub,mul_sub]
  unfold act at hx hy
  linear_combination hx - hy
 have dv:g.v=h.v:= by
  unfold act at hx
  rw [du] at hx
  exact add_left_cancel hx
 cases g
 cases h
 exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z:z0):Motion:=
 ⟨vec z.2 / vec z.1,z.2.1 - (vec z.2 / vec z.1)*z.1.1⟩
lemma first (z:z0):(ofPair z).act z.1.1=z.2.1:= by
 unfold act ofPair
 simp
lemma second {z:z0} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:= by
 have he:= a56 (vec z.2) h
 change vec z.2 / vec z.1*z.1.2+(z.2.1 - vec z.2 / vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:z0} (h:z∈z57 P.offDiag lengthOf):
  ‖(ofPair z).u‖=1:= by
 obtain ⟨h₁,h₂,e⟩:= z160.mp h
 have hp:lengthOf z.1≠0:= by rw [← norm_vec]; exact a52.mpr (z314 h₁)
 change ‖vec z.2 / vec z.1‖=1
 rw [norm_div,norm_vec,norm_vec,← e,div_self hp]
lemma z109 (P:Finset ℂ) (G:Finset Motion) (u:ℂ)
  (hu:∀ g∈G,g.u=u):∑ g∈G,k P g≤ P.card^2:= by
 unfold k
 rw [← card_sigma,sq,← a40]
 apply card_le_card_of_injOn (fun x:Σ _g:Motion,ℂ => (x.2,x.1.act x.2))
 ·intro x hx
  exact a5.mpr (mem_domain.mp (mem_sigma.mp hx).2)
 ·rintro ⟨g,x⟩ hx ⟨h,y⟩ hy e
  change (x,g.act x)=(y,h.act y) at e
  obtain ⟨rfl,ev⟩:= Prod.mk.inj e
  have eu:= (hu g (mem_sigma.mp hx).1).trans (hu h (mem_sigma.mp hy).1).symm
  unfold act at ev
  rw [eu] at ev
  have egh:g=h:= by
   cases g
   cases h
   exact (Motion.mk.injEq _ _ _ _).mpr ⟨eu,add_left_cancel ev⟩
  subst h
  rfl
end Motion
end z3
end
end
section
section
open Finset
open scoped Classical
namespace z3.Motion
def matchesOf (E:Finset Segment) (g:Motion):= E.filter fun a => g.act a.1=a.2
def pop (E:Finset Segment) (g:Motion):ℝ:= (matchesOf E g).card
def mass (P:Finset ℂ) (g:Motion):ℝ:= k P g
@[simp] theorem z162 {E:Finset Segment} {g:Motion} {a:Segment}:
  a∈matchesOf E g ↔ a∈E∧g.act a.1=a.2:= a2
lemma mass_le (P:Finset ℂ) (g:Motion):mass P g≤(P.card:ℝ):= a70.mpr (k_le ..)
lemma pop_full (P:Finset ℂ) (g:Motion):pop (P ×ˢ P) g=mass P g:= by
 have he:matchesOf (P ×ˢ P) g=(domain P g).image (fun x => (x,g.act x)):= by
  ext a
  simp only [z162,a5,a11,mem_domain]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,a17 _ (fun x y h => congrArg Prod.fst h)]
 rfl
lemma z206 (E:Finset Segment) (G:Finset Motion) (u:ℂ)
  (hu:∀ g∈G,g.u=u):∑ g∈G,pop E g≤(E.card:ℝ):= by
 unfold pop
 rw [← Nat.cast_sum,← card_sigma]
 apply a70.mpr
 apply card_le_card_of_injOn (fun a:Σ _g:Motion,Segment => a.2)
 ·exact fun a h => (z162.mp (mem_sigma.mp h).2).1
 ·rintro ⟨g,a⟩ hg ⟨h,b⟩ hh he
  change a=b at he
  subst b
  obtain ⟨hg,ha⟩:= mem_sigma.mp hg
  obtain ⟨hh,hb⟩:= mem_sigma.mp hh
  have he:= (z162.mp ha).2.trans (z162.mp hb).2.symm
  have hue:g.u=h.u:= (hu g hg).trans (hu h hh).symm
  unfold act at he
  rw [hue] at he
  have:g=h:= by
   cases g
   cases h
   exact (Motion.mk.injEq _ _ _ _).mpr ⟨hue,add_left_cancel he⟩
  subst h
  rfl
def SparseCount (C:ℝ):Prop:=
 ∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀ (G:Finset Motion) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
  (∀ g∈G,‖g.u‖=1)→(∀ g∈G,t≤ pop E g)→
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma sparse_of_pairs (h:
  ∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
  (∀ g∈G,‖g.1‖=1)→
  (∀ g∈G,t≤((E.filter fun p => g.1*p.1+g.2=p.2).card:ℝ))→
  (G.card:ℝ)*t^2≤ C*N*E.card):∃ C:ℝ,1≤ C∧SparseCount C:= by
 obtain ⟨C,hC,h⟩:= h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:Motion):= (g.u,g.v)
 have inj:Function.Injective f:= by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [← a17 G inj]
 apply h P E hE _ t N ht hn hp he
 ·intro g hmem
  obtain ⟨a,ha,rfl⟩:= a11.mp hmem
  exact hu a ha
 intro g hmem
 obtain ⟨a,ha,rfl⟩:= a11.mp hmem
 exact hg a ha
end z3.Motion
end
end
section
section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace z3
def L (n:ℕ):ℝ:= Real.log (2*(n:ℝ))
def W (n:ℕ):ℝ:= Real.log (L n)
def ratio (P:Finset ℂ):ℝ:=
 (distinctDistances P:ℝ)*Real.sqrt (L P.card) / P.card
structure StableField where
 K:Subfield ℂ
 [nf:NumberField K]
 stable:∀ z∈K,conj z∈K
instance (F:StableField):NumberField F.K:= F.nf
def StableField.degree (F:StableField):ℕ:= Module.finrank ℚ F.K
end z3
end
end
section
section
open Finset
open scoped Classical
namespace z3.Motion
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1600000 in
lemma dyadic_aux (ha:0≤ A) (hl:0 < l)
  (h:∀ H⊆G,∀ t,l≤ t→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (m:ℕ) (hg:∀ g∈G,l≤ f g∧f g < l*2^m):
  (∑ g∈G,f g^2)≤4*A*m∧(∑ g∈G,f g)*l≤4*A:= by
 induction m generalizing G l with
 | zero =>
  have:G=∅:= a33.mpr fun g h => by
   have he:= hg g h
   simp only [pow_zero,mul_one] at he
   exact he.2.not_ge he.1
  simp [this,ha]
 | succ m ih =>
  let H:= G.filter fun g => f g < l*2
  let J:= G.filter fun g => ¬f g < l*2
  have hl':l≤ l*2:= by linarith
  have hn:= h H (a13 _ _) l le_rfl (fun g h => (hg g (a2.mp h).1).1)
  have hm (g) (hh:g∈H):= (a2.mp hh).2.le
  have hp:= sum_le_card_nsmul H (fun g => f g^2) ((l*2)^2)
   (fun g hh => a9 (hl.le.trans (hg g (a2.mp hh).1).1) (hm g hh) 2)
  have hq:= sum_le_card_nsmul H f (l*2) hm
  rw [nsmul_eq_mul] at hp hq
  have hsub:J⊆G:= a13 ..
  obtain ⟨h₁,h₂⟩:= ih (G:=J) (l:=l*2) (hl.trans_le hl')
   (fun K hK t ht => h _ (hK.trans hsub) t (hl'.trans ht)) (by
     intro g hj
     refine ⟨le_of_not_gt (a2.mp hj).2,?_⟩
     apply (hg g (hsub hj)).2.trans_eq
     rw [pow_succ]
     ring)
  have he (v:α→ℝ):∑ g∈G,v g=∑ g∈H,v g+∑ g∈J,v g:=
   (a18 ..).symm
  constructor
  ·rw [he,Nat.cast_succ]
   linarith only [hp,h₁,hn]
  ·rw [he]
   linarith only [a0 hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
lemma dyadic (ha:0≤ A) (hl:0 < l) (hu:l≤ u)
  (h:∀ H⊆G,∀ t,l≤ t→ t≤ u→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (hg:∀ g∈G,l≤ f g∧f g≤ u):
  (∑ g∈G,f g^2)≤8*A*(1+Real.log u - Real.log l)∧
  (∑ g∈G,f g)*l≤4*A:= by
 have h₂:= Real.log_two_gt_d9
 have hu':= hl.trans_le hu
 let m:= ⌊(Real.log u - Real.log l)/Real.log 2⌋₊+1
 have hlog:= Real.log_le_log hl hu
 have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):= by
  have hfloor:= Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
   div_nonneg (sub_nonneg.mpr hlog) (by linarith))
  have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):= by
   rw [a39 (by linarith:0 < Real.log 2)]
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
 have h' (H) (hh:H⊆G) (t) (ht:l≤ t) (ht':∀ g∈H,t≤ f g):
   (H.card:ℝ)*t^2≤ A:= by
  obtain he|⟨g,hg'⟩:= H.eq_empty_or_nonempty
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:= dyadic_aux ha hl h' m
  (fun g hh => ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((a1 hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
variable {C:ℝ} {G:Finset Motion} {P:Finset ℂ} {E:Finset Segment} {l u:ℝ}
lemma SparseCount.at_scale (hC:SparseCount C) (hE:E⊆P ×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) {t N:ℝ} (ht:2≤ t) (htn:t≤ N)
  (hn:(P.card:ℝ)≤ N*t) (hg:∀ g∈G,t≤ pop E g):
  (G.card:ℝ)*t^2≤ C*(N+Real.sqrt E.card)*E.card:= by
 have ht':0≤ t:= by linarith
 have hn':= ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (a31 (Real.sqrt_nonneg _))) _ _ hu hg
 ·exact hn.trans (a0 (a31 (Real.sqrt_nonneg _)) ht')
 ·exact (Real.sq_sqrt (a69 E.card)).symm.le.trans
   (a9 (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
lemma SparseCount.band (hC:SparseCount C) (hc:0≤ C) (hE:E⊆P ×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2≤ l) (hlu:l≤ u)
  (hg:∀ g∈G,l≤ pop E g∧pop E g≤ u):
  let D:= C*(u+P.card/l+Real.sqrt E.card)*E.card
  (∑ g∈G,pop E g^2)≤8*D*(1+Real.log u-Real.log l)∧
   (∑ g∈G,pop E g)*l≤4*D:= by
 have hl':0 < l:= by linarith
 have hu':= hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.at_scale hE (fun _ h => hu _ (hH h)) (hl.trans ht)
  (ht'.trans (a31 (by positivity))) _ hG
 exact (a39 (hl'.trans_le ht)).mp
  ((div_le_div_of_nonneg_left (a69 _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
lemma SparseCount.full_band (hC:SparseCount C) (hc:0≤ C)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2≤ l) (hlu:l≤ u)
  (hg:∀ g∈G,l≤ mass P g∧mass P g≤ u):
  (∑ g∈G,mass P g^2)≤8*(C*P.card^3)*(1+Real.log u-Real.log l)∧
   (∑ g∈G,mass P g)*l≤4*(C*P.card^3):= by
 apply dyadic (by positivity) (by linarith:0 < l) hlu _ hg
 intro H hH t ht _ hG
 obtain he|⟨g,hg'⟩:= H.eq_empty_or_nonempty
 ·simp only [he,card_empty,Nat.cast_zero,zero_mul]
  positivity
 have ht':1≤ t:= by linarith
 have hh:= hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
  ((hG g hg').trans (mass_le ..)) (a61 (a69 _) ht')
  (by rw [a40,a72,sq]) (fun _ h => hu _ (hH h))
  (fun g h => (hG g h).trans_eq (pop_full P g).symm)
 rw [a40,a72] at hh
 exact hh.trans_eq (by ring)
end z3.Motion
end
end
section
section
open Finset
open scoped Classical ComplexConjugate
namespace z3.Spin
open Motion
variable {i:Bool} {P:Finset ℂ} {g:Motion} {x y u:ℂ} {r z:z0}
def twist (i:Bool) (x:ℂ):= if i then conj x else x
@[simp] theorem twist_norm (i:Bool) (x:ℂ):‖twist i x‖=‖x‖:= by
 cases i <;> simp [twist]
lemma twist_sub (i:Bool) (x y:ℂ):twist i (x-y)=twist i x - twist i y:= by
 cases i <;> simp [twist]
lemma twist_iso (i:Bool):Isometry (twist i):= by
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]
def reflect (i:Bool) (v:Segment):Segment:= (twist i v.1,twist i v.2)
def orient (i:Bool) (r:z0):z0:= (reflect i r.1,r.2)
def move (i:Bool) (r:z0):Motion:= ofPair (orient i r)
def send (i:Bool) (g:Motion) (x:ℂ):= g.act (twist i x)
def pool (i:Bool) (P:Finset ℂ):= P ∪ P.image (twist i)
def dom (i:Bool) (P:Finset ℂ) (g:Motion):= P.filter fun z => send i g z∈P
def freq (i:Bool) (P:Finset ℂ) (g:Motion):= (dom i P g).card
abbrev All (P:Finset ℂ):= z57 P.offDiag lengthOf
lemma orient_mem (i:Bool) (hr:r∈All P):orient i r∈All (pool i P):= by
 obtain ⟨hs,ht,he⟩:= z160.mp hr
 obtain ⟨hx,hy,hne⟩:= a21.mp hs
 refine z160.mpr ⟨a21.mpr ⟨a29 _ (a8 _ hx),
  a29 _ (a8 _ hy),(twist_iso i).injective.ne hne⟩,
  offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩
lemma unit_move (i:Bool) (hr:r∈All P):‖(move i r).u‖=1:=
 Motion.unit (orient_mem i hr)
lemma send_fst (i:Bool) (r:z0):send i (move i r) r.1.1=r.2.1:=
 Motion.first (orient i r)
lemma send_snd (i:Bool) (hr:r∈All P):send i (move i r) r.1.2=r.2.2:=
 Motion.second (z314 (z160.mp (orient_mem i hr)).1)
lemma fst_mem (i:Bool) (hr:r∈All P):r.1.1∈dom i P (move i r):=
 a2.mpr ⟨(a21.mp (z160.mp hr).1).1,by
  rw [send_fst]; exact (a21.mp (z160.mp hr).2.1).1⟩
lemma snd_mem (i:Bool) (hr:r∈All P):r.1.2∈dom i P (move i r):=
 a2.mpr ⟨(a21.mp (z160.mp hr).1).2.1,by
  rw [send_snd i hr]; exact (a21.mp (z160.mp hr).2.1).2.1⟩
lemma freq_two (i:Bool) (hr:r∈All P):2≤ freq i P (move i r):=
 one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(a21.mp (z160.mp hr).1).2.2⟩
end z3.Spin
end
section
open Finset
open scoped Classical ComplexConjugate
namespace z3.Spin
open Motion
variable {i:Bool} {P:Finset ℂ} {h:Motion} {u:ℂ} {r:z0}
lemma send_vec (i:Bool) (hr:r∈All P):
  vec r.2=(move i r).u*twist i (vec r.1):= by
 simp only [vec,twist_sub,mul_sub]
 have h:= send_snd i hr
 have h':= send_fst i r
 unfold send Motion.act at h h'
 linear_combination h' - h
end z3.Spin
end
section
open Finset
open scoped Classical ComplexConjugate
namespace z3.Spin
open Motion
variable {P:Finset ℂ} {x:ℂ} {B:ℕ}
def Joined (p:Segment) (x:ℂ):Prop:= ∃ t:ℝ,x - p.1=t*vec p
def LineCap (P:Finset ℂ) (B:ℕ) (p:Segment):Prop:=
 (P.filter (Joined p)).card≤ B
end z3.Spin
end
section
open Finset
open scoped Classical ComplexConjugate
namespace z3.Spin
open Motion
variable {i:Bool} {P:Finset ℂ} {r z:z0}
lemma move_ext (i:Bool) (hr:r∈All P) (hz:z∈All P)
  (hm:move i r=move i z) (hx:r.1.1=z.1.1) (hy:r.1.2=z.1.2):r=z:= by
 exact Prod.ext (Prod.ext hx hy) (Prod.ext
  (by rw [← send_fst i r,← send_fst i z,hm,hx])
  (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))
end z3.Spin
end
end
section
section
open Finset
open scoped Classical ComplexConjugate
namespace z3.Spin
open Motion
variable {i:Bool} {P:Finset ℂ} {g:Motion} {A:Finset z0} {r z:z0}
def fiber (i:Bool) (A:Finset z0) (g:Motion):=
 A.filter fun r => move i r=g
lemma mem_fiber:r∈fiber i A g ↔ r∈A∧move i r=g:= a2
lemma source_inj (ha:A⊆All P) (i:Bool) (g:Motion):
  Set.InjOn Prod.fst (↑(fiber i A g):Set z0):= by
 intro r hr z hz e
 obtain ⟨hr,he⟩:= mem_fiber.mp hr
 obtain ⟨hz,hg⟩:= mem_fiber.mp hz
 exact move_ext i (ha hr) (ha hz) (he.trans hg.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
end z3.Spin
end
end
section
section
open Finset
open scoped Classical
namespace z3.Motion
lemma log_scale {n:ℕ} (hn:(1:ℝ)≤ n):1/2≤ L n:= by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
 linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
end z3.Motion
end
end
section
section
open Finset
open scoped Classical
namespace z3.Motion
abbrev all (P:Finset ℂ):= z57 P.offDiag lengthOf
def left (z:z0):= (z.1.1,z.2.1)
def right (z:z0):= (z.1.2,z.2.2)
variable {P:Finset ℂ}
lemma left_mem {z:z0} (h:z∈all P):
  left z∈matchesOf (P ×ˢ P) (ofPair z):= by
 obtain ⟨h₁,h₂,-⟩:= z160.mp h
 exact z162.mpr ⟨a5.mpr ⟨(a21.mp h₁).1,(a21.mp h₂).1⟩,first z⟩
lemma right_mem {z:z0} (h:z∈all P):
  right z∈matchesOf (P ×ˢ P) (ofPair z):= by
 obtain ⟨h₁,h₂,-⟩:= z160.mp h
 exact z162.mpr ⟨a5.mpr ⟨(a21.mp h₁).2.1,(a21.mp h₂).2.1⟩,
  second (z314 h₁)⟩
end z3.Motion
end
end
section
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace z3
lemma L_pos {n:ℕ} (hn:1≤ n):0 < L n:= by
 apply Real.log_pos
 have:1≤(n:ℝ):= by exact_mod_cast hn
 linarith
lemma L_mono {n m:ℕ} (hn:1≤ n) (h:n≤ m):L n≤ L m:= by
 unfold L
 apply Real.log_le_log (by positivity)
 gcongr
end z3
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {P:Finset ℂ} {u s v H:ℝ} {x y:ℂ}
def disk (P:Finset ℂ) (x:ℂ) (u:ℝ):= P.filter fun y => ‖y-x‖≤ u
def Spread (P:Finset ℂ) (H v s:ℝ):Prop:=
 ∀ x:ℂ,∀ u:ℝ,v≤ u→((disk P x u).card:ℝ)≤ H*u^s
end z3.z11
end
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {F:ℝ} {n:ℕ}
variable {K:ℝ}
structure LowScale (K F:ℝ) (n:ℕ):Prop where
 big:100≤ F
 wide:F^400≤ K
 small:K^2≤ n
 logs:L n≤ F
end z3.z11
end
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {P:Finset ℂ} {r F:ℝ} {y:ℂ} {n:ℕ}
variable {K:ℝ}
def LowCost (M:ℝ):Prop:=
 ∀ {P:Finset ℂ} {A:Finset z0} {B n:ℕ} {K F:ℝ},
  LowScale K F n→ P.card≤ n→(∀ y∈P,‖y‖≤1)→ Spread P (n*F) K⁻¹ 1.05→
  A⊆All P→(∀ r∈A,LineCap P B r.1)→
  (∀ r∈A,∀ i,(Spin.freq i P (move i r):ℝ)≤ K*F^50)→
  (A.card:ℝ)≤ M*(B+1)*(1+log F)*n^3
end z3.z11
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {x y:ℂ}
namespace Beat
variable {α β:Type*} {A:Finset α} {T:Finset β}
lemma z178 (A:Finset α) (f:α→ℂ):
  ((‖∑ x∈A,f x‖^2:ℝ):ℂ)=∑ x∈A,∑ y∈A,f x*conj (f y):= by
 rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
lemma gram_sum (A:Finset α) (T:Finset β) (f:β→α→ℂ) (d:α→ℂ):
  ((∑ i∈T,‖∑ x∈A,d x*f i x‖^2:ℝ):ℂ) =
   ∑ x∈A,∑ y∈A,d x*conj (d y)*(∑ i∈T,f i x*conj (f i y)):= by
 rw [Complex.ofReal_sum]
 simp_rw [z178]
 rw [sum_comm]
 refine a15 rfl fun x hx => ?_
 rw [sum_comm]
 exact a15 rfl fun y hy => by
  rw [mul_sum]
  exact a15 rfl fun i hi => by rw [map_mul]; ring
end Beat
end z3.z11
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {s:ℝ} {x y:ℂ}
section Image
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {b c:ℝ}
lemma occupancy (hf:((T.image f).card:ℝ)≤ b) (hc:0≤ c)
  (h:∀ x∈T,((T.filter fun y => f y=f x).card:ℝ)≤ c):
  (T.card:ℝ)≤ b*c:= by
 have he:= a43 (s:=T) (t:=T.image f) (f:=f)
  (fun x hx => a8 _ hx)
 rw [he,Nat.cast_sum]
 apply le_trans _ (a0 hf hc)
 rw [← nsmul_eq_mul,← a30]
 exact a6 fun y hy => by
  obtain ⟨x,hx,rfl⟩:= a11.mp hy
  exact h x hx
end Image
end z3.z11
end
end
section
section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace z3.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
lemma det_update (x:V) (f:V→ₗ[ℂ] ℂ):
  LinearMap.det (LinearMap.id+f.smulRight x)=1+f x:= by
 let b:= Module.finBasis ℂ V
 let u:= fun i => b.repr x i
 let v:= fun i => f (b i)
 have he:LinearMap.toMatrix b b (f.smulRight x) =
   Matrix.replicateCol Unit u*Matrix.replicateRow Unit v:= by
  ext i j
  simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
 have h:v ⬝ᵥ u=f x:= by
  have h':= congrArg f (b.sum_repr x)
  rw [map_sum] at h'
  simpa [v,u,dotProduct,mul_comm] using h'
 rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
  Matrix.det_one_add_replicateCol_mul_replicateRow,h]
def shrink (x:V):V→ₗ[ℂ] V:= LinearMap.id+
 (innerₛₗ ℂ x).smulRight ((-1/2:ℂ) • x)
lemma det_shrink {x:V} (hx:‖x‖=1):
  LinearMap.det (shrink x)=1/2:= by
 rw [shrink,det_update,map_smul,smul_eq_mul]
 change 1+ -1 / 2*inner ℂ x x=(1:ℂ) / 2
 rw [inner_self_eq_norm_sq_to_K,hx]
 norm_num
omit [FiniteDimensional ℂ V] in
lemma z262 {x:V} (hx:‖x‖=1) (y:V):
  ‖shrink x y‖^2=‖y‖^2 - 3/4*‖inner ℂ x y‖^2:= by
 have he:shrink x y=y - (inner ℂ x y / 2) • x:= by
  change y+inner ℂ x y • ((-1/2:ℂ) • x)=_
  rw [smul_smul,a36,← neg_smul,show inner ℂ x y*(-1/2) =
   -(inner ℂ x y/2) by ring]
 rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
  div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
 simp [← Complex.ofReal_pow]
 ring
def rescale (d:ℕ):ℝ:= 2^((d:ℝ)⁻¹)
lemma z240 (d:ℕ):1≤ rescale d:=
 Real.one_le_rpow (by norm_num) (by positivity)
def step (x:V):V→ₗ[ℂ] V:= (rescale (Module.finrank ℂ V):ℂ) • shrink x
lemma step_det {x:V} (hx:‖x‖=1) (hd:0 < Module.finrank ℂ V):
  LinearMap.det (step x)=1:= by
 rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
  Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
 norm_num
def direction (y:V):= ((‖y‖:ℂ)⁻¹) • y
omit [FiniteDimensional ℂ V] in
lemma z175 {y:V} (hy:1≤‖y‖):‖direction y‖=1:= by
 rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (a38 _),
  inv_mul_cancel₀ (one_pos.trans_le hy).ne']
def cost (y:V):= Real.log (1+‖y‖^2)
omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
lemma z67 (y:V):0≤ cost y:=
 Real.log_nonneg (a31 (a16 _))
omit [FiniteDimensional ℂ V] in
lemma z261 {x:V} (hx:‖x‖=1) (y:V):
  cost (shrink x y) - cost y≤
   -(if 1≤‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4:= by
 unfold cost
 rw [← Real.log_div (by positivity) (by positivity)]
 apply (Real.log_le_sub_one_of_pos (by positivity)).trans
 rw [z262 hx,sub_le_iff_le_add,a39 (by positivity)]
 split
 ·rename_i hy
  have hy':= one_pos.trans_le hy
  rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
   Real.norm_of_nonneg (a38 _)]
  field_simp
  nlinarith only [a16 ‖inner ℂ x y‖,
   a12 (show 0≤‖y‖^2-1 by nlinarith) (a16 ‖inner ℂ x y‖)]
 ·linarith [a16 ‖inner ℂ x y‖]
omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 1600000 in
lemma step_cost {x:V} (hx:‖x‖=1) (y:V):
  cost (step x y) - cost y≤2 / (Module.finrank ℂ V:ℝ) -
   (if 1≤‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4:= by
 let d:= Module.finrank ℂ V
 have r:= z240 d
 have hr:= one_pos.trans_le r
 have hh:cost (step x y)≤2/(d:ℝ)+cost (shrink x y):= by
  have h₁:1+‖step x y‖^2≤(rescale d)^2*(1+‖shrink x y‖^2):= by
   rw [step,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
     mul_pow]
   nlinarith
  unfold cost
  apply (Real.log_le_log (by positivity) h₁).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,rescale,
   Real.log_rpow (by norm_num)]
  apply a24 _ le_rfl
  push_cast
  rw [a48]
  nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (a69 (α:=ℝ) d)]
 unfold d at hh
 linarith only [hh,z261 hx y]
end z3.Beck
end
end
section
section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace z3.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
lemma z27 {S:Set V} {x:V} (h:x∈Submodule.span ℂ S):
  ∃ R:ℝ,∀ A:V→ₗ[ℂ] V,(∀ y∈S,‖A y‖≤1)→‖A x‖≤ R:= by
 induction h using Submodule.span_induction with
 | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
 | zero => exact ⟨0,fun _ _ => by simp⟩
 | add x y _ _ hx hy =>
  obtain ⟨a,ha⟩:= hx
  obtain ⟨b,hb⟩:= hy
  refine ⟨a+b,fun A hA => ?_⟩
  rw [map_add]
  exact (norm_add_le ..).trans (a24 (ha _ hA) (hb _ hA))
 | smul c x _ hx =>
  obtain ⟨a,ha⟩:= hx
  refine ⟨‖c‖*a,fun A hA => ?_⟩
  rw [map_smul,norm_smul]
  exact a1 (ha A hA) (a38 _)
set_option maxHeartbeats 1600000 in
lemma det_bound (S:Set V):
  ∃ R:ℝ,∀ A:V→ₗ[ℂ] V,(∀ y∈S,‖A y‖≤1)→ Submodule.span ℂ S=⊤→
  ‖LinearMap.det A‖≤ R:= by
 by_cases hs:Submodule.span ℂ S=⊤
 ·let b:= stdOrthonormalBasis ℂ V
  have h (i):b i∈Submodule.span ℂ S:= by rw [hs]; exact Submodule.mem_top
  choose f hf using fun i => z27 (h i)
  obtain ⟨R,hR⟩:= Finite.exists_le f
  refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
   (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
  rw [← LinearMap.det_toMatrix b.toBasis]
  apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
  intro i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
   OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  change ‖inner ℂ (b i) (A (b j))‖≤ R
  apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
  rw [b.norm_eq_one,one_mul]
  exact (hf j A ha).trans (hR j)
 ·exact ⟨0,fun _ _ h => (hs h).elim⟩
variable {ι:Type}
lemma z91 (P:Finset ι) (v:ι→ V):
  ∃ R:ℝ,∀ A:V→ₗ[ℂ] V,R < ‖LinearMap.det A‖→
  Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1≤‖A (v i)‖):Set ι))≠⊤:= by
 choose f hf using (fun Q:↥P.powerset => det_bound (v '' (Q.val:Set ι)))
 obtain ⟨R,hR⟩:= Finite.exists_le f
 refine ⟨R,?_⟩
 intro A ha hs
 let Q:↥P.powerset:= ⟨P.filter (fun i => ¬1≤‖A (v i)‖),a60.mpr (a13 ..)⟩
 apply ha.not_ge
 apply le_trans _ (hR Q)
 apply hf Q A _ hs
 rintro _ ⟨i,hi,rfl⟩
 exact le_of_not_ge (a2.mp hi).2
set_option maxHeartbeats 1600000 in
lemma radial (P:Finset ι) (v:ι→ V) (hd:0 < Module.finrank ℂ V)
  (hp:P.Nonempty):
  ∃ (A:V→ₗ[ℂ] V) (G:Finset ι),G⊆P∧
   Submodule.span ℂ (v '' (↑(P \ G):Set ι))≠⊤∧
   (∀ i∈G,‖direction (A (v i))‖=1)∧
   ∀ x:V,‖x‖=1→(∑ i∈G,‖inner ℂ x (direction (A (v i)))‖^2)≤
     12*P.card / (Module.finrank ℂ V:ℝ):= by
 let d:= Module.finrank ℂ V
 obtain ⟨R,hR⟩:= z91 P v
 let Φ (A:V→ₗ[ℂ] V):= ∑ i∈P,cost (A (v i))
 let S:= Φ '' {A | R < ‖LinearMap.det A‖}
 have he:S.Nonempty:= by
  let r:= max R 1+1
  have hr:1≤ r:= by unfold r; linarith [le_max_right R 1]
  refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
  change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id:V→ₗ[ℂ] V)‖
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
   Real.norm_of_nonneg (a45.trans hr)]
  have hr':R < r:= by unfold r; linarith [le_max_left R 1]
  exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1≤ Module.finrank ℂ V from hd))
 have hb:BddBelow S:= by
  refine ⟨0,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact a51 (fun i _ => z67 _)
 have hε:0 < (P.card:ℝ) / d:= div_pos (a71.mpr (card_pos.mpr hp)) (a71.mpr hd)
 obtain ⟨_,⟨A,ha,rfl⟩,hA⟩:= exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
 let G:= P.filter fun i => 1≤‖A (v i)‖
 refine ⟨A,G,a13 ..,?_,fun _ hi => z175 (a2.mp hi).2,?_⟩
 ·have h:P \ G=P.filter fun i => ¬1≤‖A (v i)‖:= by
   ext i
   simp [G]
   tauto
  rw [h]
  exact hR A ha
 intro x hx
 let B:= (step x).comp A
 have hB:sInf S≤Φ B:= by
  apply csInf_le hb
  refine ⟨B,?_,rfl⟩
  change R < ‖LinearMap.det ((step x).comp A)‖
  rw [LinearMap.det_comp,step_det hx hd,one_mul]
  exact ha
 have hh:= a6 (s:=P) (fun i _ => step_cost hx (A (v i)))
 rw [a41,a41,a30,nsmul_eq_mul,← sum_div,← a35] at hh
 change Φ B - Φ A≤(P.card:ℝ)*(2/d) -
  (∑ i∈G,‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
 change _≤12*P.card / (d:ℝ)
 simp only [a48] at hA hh ⊢
 linarith only [hh,hA,hB]
end z3.Beck
end
end
section
section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace z3.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι:Type}
def frame (S:Finset ι) (v:ι→ V) (x:V):V:=
 ∑ i∈S,inner ℂ (v i) x • v i
omit [FiniteDimensional ℂ V] in
lemma mul_inner (x y:V):inner ℂ x y*inner ℂ y x=(‖inner ℂ x y‖:ℂ)^2:= by
 rw [← inner_conj_symm y x,RCLike.mul_conj]
 rfl
omit [FiniteDimensional ℂ V] in
lemma frame_diag (S:Finset ι) (v:ι→ V) (x:V):
  ‖inner ℂ (frame S v x) x‖=∑ i∈S,‖inner ℂ (v i) x‖^2:= by
 have he:inner ℂ (frame S v x) x=(↑(∑ i∈S,‖inner ℂ (v i) x‖^2):ℂ):= by
  rw [frame,sum_inner,Complex.ofReal_sum]
  apply a15 rfl
  intro i _
  rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
 rw [he,Complex.norm_real,Real.norm_of_nonneg (a51 fun _ _ => a16 _)]
omit [FiniteDimensional ℂ V] in
lemma frame_sum (S:Finset ι) (v:ι→ V) {α:Type} [Fintype α]
  (b:OrthonormalBasis α ℂ V):
  (∑ j,‖frame S v (b j)‖^2)=∑ i∈S,∑ k∈S,‖inner ℂ (v i) (v k)‖^2:= by
 apply Complex.ofReal_injective
 have hn (x:V):(‖x‖:ℂ)^2=inner ℂ x x:= (inner_self_eq_norm_sq_to_K x).symm
 simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
 simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
 rw [sum_comm]
 apply a15 rfl
 intro i _
 rw [sum_comm]
 apply a15 rfl
 intro k _
 calc
  _=(∑ j,inner ℂ (v k) (b j)*inner ℂ (b j) (v i))*inner ℂ (v i) (v k):= by
   rw [sum_mul]
   exact a15 rfl fun j _ => by ring
  _=_:= by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]
lemma welch (S:Finset ι) (v:ι→ V) (hv:∀ i∈S,‖v i‖=1):
  (S.card:ℝ)^2≤(Module.finrank ℂ V:ℝ)*(∑ i∈S,∑ k∈S,‖inner ℂ (v i) (v k)‖^2):= by
 let b:= stdOrthonormalBasis ℂ V
 have ht:(S.card:ℝ)=∑ j,‖inner ℂ (frame S v (b j)) (b j)‖:= by
  simp_rw [frame_diag]
  rw [sum_comm]
  simp_rw [b.sum_sq_norm_inner_left]
  rw [a15 rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
  simp
 conv_lhs => rw [ht]
 apply sq_sum_le_card_mul_sum_sq.trans
 rw [a55,Fintype.card_fin,← frame_sum S v b]
 apply a1 _ (a69 _)
 exact a6 fun j _ => a9 (a38 _)
  ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2
lemma z325 (S:Finset ι) (v:ι→ V) (hv:∀ i∈S,‖v i‖=1)
  (W:Submodule ℂ V) (hw:∀ i∈S,v i∈W):
  (S.card:ℝ)^2≤(Module.finrank ℂ W:ℝ)*(∑ i∈S,∑ k∈S,‖inner ℂ (v i) (v k)‖^2):= by
 let u:ι→ W:= fun i => if h:i∈S then ⟨v i,hw i h⟩ else 0
 have he (i) (hi:i∈S):(u i:V)=v i:= by simp [u,hi]
 have hh:= welch S u (fun i hi => by change ‖(u i:V)‖=_; rw [he i hi,hv i hi])
 apply hh.trans_eq
 congr 1
 apply a15 rfl
 intro i hi
 apply a15 rfl
 intro k hk
 change ‖inner ℂ (u i:V) (u k:V)‖^2=_
 rw [he i hi,he k hk]
def z65 (v:ι→ V) (a:ι × ι):ℝ:= ‖inner ℂ (v a.1) (v a.2)‖^2
set_option maxHeartbeats 1600000 in
lemma z324 (S:Finset ι) (v:ι→ V) (hv:∀ i∈S,‖v i‖=1)
  (W:Submodule ℂ V) (hw:∀ i∈S,v i∈W) {r:ℕ}
  (hr:Module.finrank ℂ W≤ r) (hs:2*r≤ S.card):
  (S.card:ℝ)^2≤2*r*∑ a∈S.offDiag,z65 v a:= by
 have h₁:= z325 S v hv W hw
 have he:(∑ i∈S,∑ k∈S,‖inner ℂ (v i) (v k)‖^2) =
   S.card+∑ a∈S.offDiag,z65 v a:= by
  have he':(∑ i∈S,∑ k∈S,‖inner ℂ (v i) (v k)‖^2) =
     ∑ a∈S ×ˢ S,z65 v a:= (sum_product S S (z65 v)).symm
  rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
  congr 1
  rw [a15 rfl (g:=fun _ => (1:ℝ)) (by
   intro i hi
   simp [z65,inner_self_eq_norm_sq_to_K,hv i hi])]
  simp
 have h₂:= h₁.trans (a0 (a70 (α:=ℝ) |>.mpr hr)
  (a51 (fun i _ => a51 (fun k _ => a16 _))))
 rw [he] at h₂
 have hs':2*(r:ℝ)≤ S.card:= by exact_mod_cast hs
 linarith only [h₂,a0 hs' (a69 S.card)]
omit [FiniteDimensional ℂ V] in
lemma z66 (S:Finset ι) (v:ι→ V) (hv:∀ i∈S,‖v i‖=1)
  {c:ℝ} (h:∀ x:V,‖x‖=1→(∑ i∈S,‖inner ℂ x (v i)‖^2)≤ c):
  ∑ a∈S ×ˢ S,z65 v a≤ S.card*c:= by
 rw [sum_product]
 exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)
end z3.Beck
end
end
section
section
open Finset Polynomial
open scoped Classical
namespace z3.Beck
abbrev Idx (t:ℕ):= Fin t × Fin t
abbrev Space (t:ℕ):= EuclideanSpace ℂ (Idx t)
variable {t:ℕ}
def basis (t:ℕ):= (EuclideanSpace.basisFun (Idx t) ℂ).toBasis
lemma dim_space (t:ℕ):Module.finrank ℂ (Space t)=t^2:= by
 rw [Module.finrank_eq_card_basis (basis t)]
 simp [Idx,sq]
def lift (t:ℕ) (x y:ℂ):Space t:=
 ∑ i:Idx t,(x^i.1.val*y^i.2.val) • basis t i
def linePoly (g:Motion) (i:Idx t):ℂ[X]:= X^i.1.val*(C g.u*X+C g.v)^i.2.val
lemma z147 (g:Motion) (i:Idx t):(linePoly g i).natDegree < 2*t:= by
 have h:(C g.u*X+C g.v).natDegree≤1:= by
  apply natDegree_add_le_of_degree_le
  ·apply natDegree_mul_le.trans
   simp
  ·simp
 refine lt_of_le_of_lt natDegree_mul_le ?_
 rw [natDegree_X_pow,natDegree_pow]
 have:= Nat.mul_le_mul_left i.2.val h
 omega
@[simp] theorem line_eval (g:Motion) (i:Idx t) (x:ℂ):
  (linePoly g i).eval x=x^i.1.val*(g.act x)^i.2.val:= by
 simp [linePoly,Motion.act]
def col (t:ℕ) (g:Motion) (k:ℕ):Space t:=
 ∑ i:Idx t,(linePoly g i).coeff k • basis t i
lemma expand (g:Motion) (x:ℂ):
  lift t x (g.act x)=∑ k∈range (2*t),x^k • col t g k:= by
 unfold col lift
 simp_rw [Finset.smul_sum]
 rw [sum_comm (s:=range (2*t))]
 apply a15 rfl
 intro i _
 rw [← line_eval,eval_eq_sum_range' (z147 g i),sum_smul]
 apply a15 rfl
 intro k _
 rw [smul_smul,mul_comm]
lemma line_space (A:Space t→ₗ[ℂ] Space t) (g:Motion):
  ∃ W:Submodule ℂ (Space t),Module.finrank ℂ W≤2*t∧
   ∀ x:ℂ,direction (A (lift t x (g.act x)))∈W:= by
 let S:= (range (2*t)).image (fun k => A (col t g k))
 let W:= Submodule.span ℂ (S:Set (Space t))
 have hs:S.card≤2*t:= a53.trans (card_range _).le
 refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
 intro x
 unfold direction
 apply W.smul_mem
 rw [expand,map_sum]
 apply W.sum_mem
 intro k hk
 rw [map_smul]
 exact W.smul_mem _ (Submodule.subset_span (a8 _ hk))
def testPoly (a:Space t→ₗ[ℂ] ℂ) (g:Motion):=
 ∑ i:Idx t,C (a (basis t i))*linePoly g i
lemma z296 (a:Space t→ₗ[ℂ] ℂ) (g:Motion) (ht:0 < t):
  (testPoly a g).natDegree < 2*t:= by
 apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_mul_le.trans
 rw [natDegree_C,zero_add]
 have:= z147 g i
 omega
lemma test_eval (a:Space t→ₗ[ℂ] ℂ) (g:Motion) (x:ℂ):
  (testPoly a g).eval x=a (lift t x (g.act x)):= by
 simp [testPoly,lift,eval_finsetSum,mul_comm]
lemma z121 (a:Space t→ₗ[ℂ] ℂ) (g:Motion)
  {S:Finset ℂ} (h:2*t < S.card) (ht:0 < t)
  (hS:∀ x∈S,a (lift t x (g.act x))=0) (z:ℂ):a (lift t z (g.act z))=0:= by
 have he:= eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
  (fun x hx => by rw [test_eval,hS x hx]) ((z296 a g ht).trans h)
 rw [← test_eval,he,eval_zero]
def series (f:Fin t→ℂ):ℂ[X]:= ∑ i,C (f i)*X^i.val
lemma z256 (f:Fin t→ℂ):(series f).natDegree≤ t:= by
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_mul_le.trans
 rw [natDegree_C,zero_add,natDegree_X_pow]
 exact i.isLt.le
lemma z255 {f:Fin t→ℂ} (h:series f=0) (i:Fin t):f i=0:= by
 have hh:= congrArg (fun p:ℂ[X] => p.coeff i.val) h
 simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
 rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
  if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
 exact hh
def rowPoly (a:Space t→ₗ[ℂ] ℂ) (j:Fin t):ℂ[X]:=
 series (fun i => a (basis t (i,j)))
def vertical (a:Space t→ₗ[ℂ] ℂ) (x:ℂ):ℂ[X]:=
 series (fun j => (rowPoly a j).eval x)
lemma z315 (a:Space t→ₗ[ℂ] ℂ) (x y:ℂ):
  (vertical a x).eval y=a (lift t x y):= by
 simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
  eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
 rw [sum_comm (f:= fun i:Fin t => fun j:Fin t =>
  x^i.val*y^j.val*a (basis t (i,j)))]
 apply a15 rfl
 intro j _
 rw [sum_mul]
 exact a15 rfl fun i _ => by ring
set_option maxHeartbeats 1600000 in
lemma z105 (a:Space t→ₗ[ℂ] ℂ) (ha:a≠0)
  {x y:ℂ} (G:Finset Motion) (hg:∀ g∈G,g.act x=y)
  (hz:∀ g∈G,∀ z,a (lift t z (g.act z))=0):G.card≤ t:= by
 by_contra! ht
 have hv (z:ℂ) (hzx:z≠x):vertical a z=0:= by
  let f (g:G):= g.val.act z
  have hinj:Function.Injective f:= by
   intro g h he
   exact Subtype.ext (Motion.z88 hzx he
     ((hg g.val g.property).trans (hg h.val h.property).symm))
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  ·intro g
   rw [z315]
   exact hz _ g.property z
  ·rw [Fintype.card_coe]
   exact lt_of_le_of_lt (z256 _) ht
 have hr (j:Fin t):rowPoly a j=0:= by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton x).infinite_compl.mono
  intro z hzx
  rw [Set.mem_ofPred,eval_zero]
  exact z255 (hv z hzx) j
 apply ha
 apply (basis t).ext
 rintro ⟨i,j⟩
 exact z255 (hr j) i
end z3.Beck
end
end
section
section
open Finset Polynomial
open scoped Classical
namespace z3.Beck
def sectionOf (P:Finset ℂ) (f:ℂ→ℂ) (g:Motion):=
 P.filter fun x => g.act x=f x
variable {P G:Finset ℂ} {f:ℂ→ℂ} {g:Motion} {x:ℂ} {t m:ℕ}
@[simp] theorem z163 {x}:x∈sectionOf P f g ↔ x∈P∧g.act x=f x:= a2
set_option maxHeartbeats 1600000 in
lemma many_good (A:Space t→ₗ[ℂ] Space t)
  (h:∀ x∈G,‖direction (A (lift t x (f x)))‖=1)
  (hsize:8*t≤(sectionOf P f g).card)
  (hb:(sectionOf (P \ G) f g).card≤2*t):
  ((sectionOf P f g).card:ℝ)^2≤16*t*∑ a∈(sectionOf G f g).offDiag,
   z65 (fun x => direction (A (lift t x (f x)))) a:= by
 have hh:sectionOf P f g⊆sectionOf (P \ G) f g ∪ sectionOf G f g:= by
  intro x hx
  obtain ⟨hx,he⟩:= z163.mp hx
  by_cases hg:x∈G
  ·exact a29 _ (z163.mpr ⟨hg,he⟩)
  exact a42 _ (z163.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
 have hc:= (a10 hh).trans (card_union_le ..)
 have hs:((sectionOf P f g).card:ℝ)≤2*(sectionOf G f g).card:= by
  exact_mod_cast (show (sectionOf P f g).card≤2*(sectionOf G f g).card by omega)
 obtain ⟨W,hw,hmem⟩:= line_space A g
 let u (x:ℂ):= direction (A (lift t x (f x)))
 have he (x) (hx:x∈sectionOf G f g):u x∈W:= by
  unfold u
  rw [← (z163.mp hx).2]
  exact hmem x
 have hp:= z324 (sectionOf G f g) u (fun x hx => h _ (z163.mp hx).1)
  W he hw (by omega)
 push_cast at hp
 apply (a9 (a69 _) hs 2).trans
 unfold u at hp
 linarith only [hp]
lemma line_sums (U:Finset Motion) (G:Finset ℂ) (f:ℂ→ℂ)
  (w:Segment→ℝ) (hw:∀ a,0≤ w a):
  (∑ g∈U,∑ a∈(sectionOf G f g).offDiag,w a)≤∑ a∈G ×ˢ G,w a:= by
 have hd:(U:Set Motion).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag):= by
  intro g _ h _ hne
  apply disjoint_left.mpr
  intro a ha ha'
  obtain ⟨hx,hy,hne'⟩:= a21.mp ha
  obtain ⟨hx',hy',-⟩:= a21.mp ha'
  exact hne (Motion.z88 hne'
   ((z163.mp hx).2.trans (z163.mp hx').2.symm)
   ((z163.mp hy).2.trans (z163.mp hy').2.symm))
 rw [← sum_biUnion hd]
 apply a7 _ (fun a _ _ => hw a)
 apply biUnion_subset.mpr
 intro g _ a ha
 obtain ⟨hx,hy,-⟩:= a21.mp ha
 exact a5.mpr ⟨(z163.mp hx).1,(z163.mp hy).1⟩
set_option maxHeartbeats 1600000 in
lemma bad_sums (U:Finset Motion) (ht:0 < t)
  (a:Space t→ₗ[ℂ] ℂ) (ha:a≠0) (hz:∀ x∈P \ G,a (lift t x (f x))=0)
  (hu:∀ g∈U,2*t < (sectionOf (P \ G) f g).card)
  (hm:∀ g∈U,(sectionOf P f g).card≤ m):
  (∑ g∈U,(sectionOf P f g).card^2)≤ m*(P.card*t):= by
 have hzero (g) (hg:g∈U) (z):a (lift t z (g.act z))=0:= by
  apply z121 a g (hu g hg) ht _ z
  intro y hy
  obtain ⟨hy,he⟩:= z163.mp hy
  rw [he]
  exact hz y hy
 have hn:∑ g∈U,(sectionOf P f g).card≤ P.card*t:= by
  unfold sectionOf
  simp_rw [card_filter]
  rw [sum_comm]
  apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
  intro x _
  rw [← card_filter]
  exact z105 a ha _ (fun _ h => (a2.mp h).2)
   (fun _ h => hzero _ (a2.mp h).1)
 apply le_trans _ (Nat.mul_le_mul_left m hn)
 rw [mul_sum]
 exact a6 fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)
set_option maxHeartbeats 1600000 in
lemma rich_lines (hp:P.Nonempty) (ht:0 < t) (U:Finset Motion)
  (hu:∀ g∈U,8*t≤(sectionOf P f g).card)
  (hm:∀ g∈U,(sectionOf P f g).card≤ m):
  (∑ g∈U,((sectionOf P f g).card:ℝ)^2)≤
   192*P.card^2 / t+m*((P.card:ℝ)*t):= by
 obtain ⟨A,G,hG,hbad,h₁,h₂⟩:= radial P (fun x => lift t x (f x))
  (by rw [dim_space]; positivity) hp
 let d (g:Motion):= (sectionOf (P \ G) f g).card≤2*t
 let I:= U.filter d
 let J:= U.filter (fun g => ¬d g)
 let u (x):= direction (A (lift t x (f x)))
 have hi:∑ g∈I,((sectionOf P f g).card:ℝ)^2≤192*P.card^2 / t:= by
  have hw:= z66 G u h₁ h₂
  rw [dim_space,a73] at hw
  have hle:(G.card:ℝ)≤ P.card:= a70.mpr (a10 hG)
  have ht':0 < (t:ℝ):= by exact_mod_cast ht
  calc
   _≤∑ g∈I,16*t*∑ a∈(sectionOf G f g).offDiag,z65 u a:=
     a6 fun g h => many_good A h₁ (hu g (a2.mp h).1) (a2.mp h).2
   _≤16*t*((G.card:ℝ)*(12*P.card/(t:ℝ)^2)):= by
     rw [← mul_sum]
     exact a1
      ((line_sums I G f _ (fun _ => a16 _)).trans hw) (by positivity)
   _≤ _:= by
     apply (a1 (a0 hle
      (by positivity:0≤12*P.card/(t:ℝ)^2)) (by positivity:0≤16*(t:ℝ))).trans_eq
     field_simp
     ring
 obtain ⟨a,ha,hker⟩:= Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
 have hj:∑ g∈J,((sectionOf P f g).card:ℝ)^2≤ m*((P.card:ℝ)*t):= by
  have hj':∑ g∈J,(sectionOf P f g).card^2≤ m*(P.card*t):=
   bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
     (fun g h => a65 (a2.mp h).2) (fun g h => hm g (a2.mp h).1)
  exact_mod_cast hj'
 rw [← a18 U d]
 exact a24 hi hj
def join (f:ℂ→ℂ) (p:Segment):= Motion.ofPair (p,(f p.1,f p.2))
lemma join_hits {p:Segment} (h:p∈P.offDiag) (f:ℂ→ℂ):
  p∈(sectionOf P f (join f p)).offDiag:= by
 obtain ⟨hx,hy,hxy⟩:= a21.mp h
 exact a21.mpr ⟨z163.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
  z163.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (z314 h)⟩,hxy⟩
set_option maxHeartbeats 1600000 in
lemma rich_pairs (hp:P.Nonempty) (ht:0 < t)
  (hm:∀ g,(sectionOf P f g).card≤ m):
  (((P.offDiag.filter fun p => 8*t≤(sectionOf P f (join f p)).card).card):ℝ)≤
   192*P.card^2 / t+m*((P.card:ℝ)*t):= by
 let S:= P.offDiag.filter fun p => 8*t≤(sectionOf P f (join f p)).card
 let U:= S.image (join f)
 have hu (g) (hg:g∈U):8*t≤(sectionOf P f g).card:= by
  obtain ⟨p,hp,rfl⟩:= a11.mp hg
  exact (a2.mp hp).2
 apply le_trans _ (rich_lines hp ht U hu (fun g _ => hm g))
 rw [a43 (s:=S) (t:=U) (f:=join f)
  (fun _ h => a8 _ h),Nat.cast_sum]
 apply a6
 intro g _
 have he:S.filter (fun p => join f p=g)⊆(sectionOf P f g).offDiag:= by
  intro p h
  obtain ⟨hp,rfl⟩:= a2.mp h
  exact join_hits (a2.mp hp).1 f
 have hc:= a10 he
 rw [offDiag_card] at hc
 exact_mod_cast hc.trans (show _≤(sectionOf P f g).card^2 by rw [sq]; omega)
end z3.Beck
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {P:Finset ℂ} {u a v:ℝ} {x y:ℂ}
variable {g h:Motion} {p:Segment}
open Beck
lemma joined_le (hp:p∈P.offDiag):
  P.filter (Spin.Joined p)⊆sectionOf P conj (Beck.join conj p):= by
 have ht:= Beck.join_hits hp (conj:ℂ→ℂ)
 obtain ⟨ha,hb,_⟩:= a21.mp ht
 let g:= Beck.join conj p
 have h₁:g.u*p.1+g.v=conj p.1:= (z163.mp ha).2
 have h₂:g.u*p.2+g.v=conj p.2:= (z163.mp hb).2
 intro x hx
 obtain ⟨hx,t,he⟩:= a2.mp hx
 have he':x=(t:ℂ)*(p.2-p.1)+p.1:= sub_eq_iff_eq_add.mp he
 apply z163.mpr
 refine ⟨hx,?_⟩
 change g.u*x+g.v=conj x
 rw [he',map_add,map_mul,map_sub,Complex.conj_ofReal]
 linear_combination (1-(t:ℂ))*h₁+t*h₂
lemma section_sq {a:ℂ} (hx:x∈sectionOf P conj g)
  (ha:a∈sectionOf P conj g):
  g.u*(x-a)^2=((dist x a:ℝ):ℂ)^2:= by
 have h₁:= (z163.mp hx).2
 have h₂:= (z163.mp ha).2
 unfold act at h₁ h₂
 rw [dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
 linear_combination (x-a)*h₁ - (x-a)*h₂
set_option maxHeartbeats 1600000 in
lemma z254 (P:Finset ℂ) (g:Motion):
  (sectionOf P conj g).card≤2*distinctDistances P+2:= by
 let T:= sectionOf P conj g
 obtain he | ⟨a,ha⟩:= T.eq_empty_or_nonempty
 ·exact le_trans (le_of_eq (show T.card=0 by simp [he])) (Nat.zero_le _)
 have he:T.image (fun x => dist x a)⊆insert 0 (distanceSet P):= by
  intro d hd
  obtain ⟨x,hx,rfl⟩:= a11.mp hd
  by_cases h:x=a
  ·simp [h]
  exact mem_insert_of_mem (z161.mpr
   ⟨x,(z163.mp hx).1,a,(z163.mp ha).1,h,rfl⟩)
 have ht:((T.image (fun x => dist x a)).card:ℝ)≤(distinctDistances P:ℝ)+1:=
  by exact_mod_cast (a10 he).trans (card_insert_le ..)
 have hs:(T.card:ℝ)≤(distinctDistances P+1:ℝ)*2:= by
  refine occupancy ht (by norm_num) fun x hx => ?_
  have hd:T.filter (fun y => dist y a=dist x a)⊆{x,a+a-x}:= by
   intro y hy
   obtain ⟨hy,he⟩:= a2.mp hy
   rw [mem_insert,mem_singleton]
   by_cases hu:g.u=0
   · apply Or.inl
     apply (starRingEnd ℂ).injective
     have h₁:= (z163.mp hx).2
     have h₂:= (z163.mp hy).2
     simp only [act,hu,zero_mul,zero_add] at h₁ h₂
     exact h₂.symm.trans h₁
   have hh:(y-a)^2=(x-a)^2:= by
     apply a59 hu
     rw [section_sq hy ha,section_sq hx ha,he]
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
   ·exact Or.inl (sub_left_inj.mp h)
   exact Or.inr (by linear_combination h)
  exact_mod_cast (a10 hd).trans ((card_insert_le ..).trans (by simp:
   ({a+a-x}:Finset ℂ).card+1≤2))
 have:T.card≤(distinctDistances P+1)*2:= by exact_mod_cast hs
 exact this.trans_eq (by ring)
lemma z148 (P:Finset ℂ) {b:ℕ} (hb:0 < b):
  ((P.offDiag.filter fun p => ¬ LineCap P (8*b) p).card:ℝ)≤
   192*P.card^2/b+(2*distinctDistances P+2:ℝ)*(P.card*(b:ℝ)):= by
 obtain he | hp:= P.eq_empty_or_nonempty
 ·simp [he]
 have hs:= rich_pairs hp hb (z254 P)
 push_cast at hs
 apply le_trans _ hs
 apply a70.mpr
 apply a10
 intro p hp
 obtain ⟨hp,h⟩:= a2.mp hp
 exact a2.mpr ⟨hp,(a65 h).le.trans (a10 (joined_le hp))⟩
end z3.z11
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {u:ℝ} {x y:ℂ}
variable {h:Motion}
variable {t:Bool}
lemma send_sub (t:Bool) (h:Motion) (x y:ℂ):
  send t h x - send t h y=h.u*twist t (x-y):= by
 rw [twist_sub,mul_sub]; simp [send,act]
end z3.z11
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {a:ℝ} {x y:ℂ}
variable {g h:Motion}
variable {M:ℝ}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α→β} {d M:ℝ}
lemma count_by {I:Finset β} (h:∀ x∈T,f x∈I) (hi:(I.card:ℝ)≤ d)
  (hm:0≤ M)
  (ht:∀ B⊆T,(∀ x∈B,∀ y∈B,f x=f y)→(B.card:ℝ)≤ M):
  (T.card:ℝ)≤ d*M:= by
 have he:T.image f⊆I:= by
  intro a ha
  obtain ⟨x,hx,rfl⟩:= a11.mp ha
  exact h x hx
 exact occupancy ((a70.mpr (a10 he)).trans hi) hm fun x _ =>
  ht _ (a13 ..) (fun _ ha _ hb => (a2.mp ha).2.trans (a2.mp hb).2.symm)
lemma image_by (g:α→γ) (h:((T.image f).card:ℝ)≤ d) (hm:0≤ M)
  (ht:∀ B⊆T,(∀ x∈B,∀ y∈B,f x=f y)→((B.image g).card:ℝ)≤ M):
  ((T.image g).card:ℝ)≤ d*M:= by
 obtain ⟨U,hu,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
  (fun _ h => by simpa using h)
 rw [← he,card_image_iff.mpr hi]
 refine count_by (f:=f) (fun x hx => a8 _ (hu hx)) h hm fun B hb hs => ?_
 rw [← card_image_iff.mpr (hi.mono hb)]
 exact ht _ (fun _ h => hu (hb h)) hs
end Generic
end z3.z11
end
end
section
section
open Real
namespace z3
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:= ⟨h.nonneg,h.le.trans (a4.mpr ha)⟩
abbrev _root_.pCa:= @z3.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:= h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:= @z3.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:= (h.mono ha).le
abbrev _root_.pCb:= @z3.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:= ⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe:= @z3.Cap.unit
lemma one:Cap 1 0:= ⟨a45,by simp⟩
abbrev _root_.pCd:= @z3.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:= by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:= by norm_num
  _≤ exp 1^100:= a9 (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:= by rw [← Real.exp_nat_mul];norm_num
abbrev _root_.pCm:= @z3.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨a12 hx.nonneg hy.nonneg,(a25 hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:= @z3.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨pow_nonneg hx.nonneg _,(a9 hx.nonneg hx.le n).trans_eq (a20 _ _).symm⟩
abbrev _root_.pCi:= @z3.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):= by rw [← exp_neg];exact unit _
abbrev _root_.pCf:= @z3.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x / exp b) (a-b):= by
 rw [a48,a36]
 exact hx.mul (neg b)
abbrev _root_.pCg:= @z3.Cap.div
lemma div_pow (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x / exp b^n) (a-n*b):= by
 rw [← Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:= @z3.Cap.div_pow
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:= @z3.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):= by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (a24 (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [← mul_two,Real.exp_add]
 exact a1 (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:= @z3.Cap.add
end Cap
end z3
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace z3.Additive
open Module
def interval (m:ℕ):= Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem z135 (m:ℕ):(interval m).card=2*m+1:= by
 rw [interval,Int.card_Icc]
 omega
end z3.Additive
end
end
section
section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace z3
lemma StableField.degree_pos (F:StableField):0 < F.degree:= Module.finrank_pos
section
variable {K:Type} [Field K] [NumberField K]
lemma z217 (R:(K→+*ℂ)→ℝ)
  (paired:∀ σ τ,(∀ z,τ z=conj (σ z))→ R σ=R τ):
  ∏ w:InfinitePlace K,R w.embedding^w.mult=∏ σ,R σ:= by
 have he (σ:K→+*ℂ):R (InfinitePlace.mk σ).embedding=R σ:= by
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
     with h|h
  ·rw [h]
  ·exact paired _ _ fun z => congrArg (fun f => f z) h.symm
 have hm:∀ σ∈(univ:Finset (K→+*ℂ)),InfinitePlace.mk σ∈univ:=
  fun _ _ => mem_univ _
 simpa only [a58,InfinitePlace.card_filter_mk_eq,he] using
  prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)
end
end z3
end
end
section
section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace z3
def StableField.evalC (F:StableField):𝓞 F.K→+*ℂ:=
 F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma StableField.z90 (F:StableField):Function.Injective F.evalC:=
 F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
def direct (u v:ℂ) (x:ℂ):= u*x+v
lemma z76 {u:ℂ} (hu:u≠0) (v:ℂ):
  Function.Injective (direct u v):=
 fun _ _ e => a59 hu (add_right_cancel e)
lemma z80 (u v x y:ℂ):
  dist (direct u v x) (direct u v y)=‖u‖*dist x y:= by
 rw [dist_eq_norm,dist_eq_norm,direct,direct,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
end z3
end
end
section
section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace z3.z11
open Motion Spin
variable {P:Finset ℂ} {u s:ℝ} {x y:ℂ}
variable {i:Bool} {h:Motion} {p:Segment} {z:z0}
variable {b:ℕ}
def push (d c:ℂ):Segment→ Segment:= Prod.map (direct d c) (direct d c)
def carry (d c:ℂ):z0→ z0:= Prod.map (push d c) (push d c)
variable {d c:ℂ}
lemma push_mem (hd:d≠0) (c:ℂ) (hp:p∈P.offDiag):
  push d c p∈(P.image (direct d c)).offDiag:= by
 obtain ⟨h₁,h₂,h₃⟩:= a21.mp hp
 exact a21.mpr ⟨a8 _ h₁,a8 _ h₂,
  (z76 hd c).ne h₃⟩
lemma push_vec (d c:ℂ) (p:Segment):vec (push d c p)=d*vec p:= by
 simp [push,direct,vec,mul_sub]
lemma carry_mem (hd:d≠0) (c:ℂ) (hz:z∈All P):
  carry d c z∈All (P.image (direct d c)):= by
 obtain ⟨h₁,h₂,h₃⟩:= z160.mp hz
 refine z160.mpr ⟨push_mem hd c h₁,push_mem hd c h₂,?_⟩
 simpa [lengthOf,carry,push,z80] using congrArg (fun x => ‖d‖*x) h₃
lemma push_cap (hd:d≠0) (c:ℂ) (hp:LineCap P b p):
  LineCap (P.image (direct d c)) b (push d c p):= by
 unfold LineCap
 apply le_trans _ hp
 apply le_trans _ (a53 (f:=direct d c) (s:=P.filter (Spin.Joined p)))
 apply a10
 intro x hx
 obtain ⟨hx,t,he⟩:= a2.mp hx
 obtain ⟨x,hx',rfl⟩:= a11.mp hx
 apply a8
 refine a2.mpr ⟨hx',t,a59 hd ?_⟩
 rw [push_vec] at he
 simp only [push,Prod.map_fst,direct] at he
 linear_combination he
lemma twist_prod (i:Bool) (x y:ℂ):twist i (x*y)=twist i x*twist i y:= by
 cases i <;> simp [twist]
lemma z37 (hd:d≠0) (c:ℂ) (hz:z∈All P) (i:Bool):
  (move i (carry d c z)).u*twist i d=d*(move i z).u:= by
 have hh:twist i (vec z.1)≠0:= by
  have hv:vec z.1≠0:= sub_ne_zero.mpr (a21.mp (z160.mp hz).1).2.2.symm
  exact a52.mp (by rw [twist_norm]; exact a52.mpr hv)
 apply mul_right_cancel₀ hh
 have he:= send_vec i (carry_mem hd c hz)
 change vec (push d c z.2)=_*twist i (vec (push d c z.1)) at he
 rw [push_vec,push_vec,twist_prod,send_vec i hz] at he
 rw [a19,a19]
 exact he.symm
lemma carry_send (hd:d≠0) (c:ℂ) (hz:z∈All P) (i:Bool) (x:ℂ):
  send i (move i (carry d c z)) (direct d c x)=direct d c (send i (move i z) x):= by
 have he:= send_sub i (move i (carry d c z)) (direct d c x) (carry d c z).1.1
 rw [send_fst] at he
 change _ - direct d c z.2.1=_*twist i (direct d c x - direct d c z.1.1) at he
 have he':= send_sub i (move i z) x z.1.1
 rw [send_fst] at he'
 rw [show direct d c x - direct d c z.1.1=d*(x-z.1.1) by simp [direct,mul_sub],
  twist_prod,← a19,z37 hd c hz,a19,← he'] at he
 rw [sub_eq_iff_eq_add.mp he]
 unfold direct
 ring
lemma carry_freq (hd:d≠0) (c:ℂ) (hz:z∈All P) (i:Bool):
  Spin.freq i (P.image (direct d c)) (move i (carry d c z))≤ Spin.freq i P (move i z):= by
 apply le_trans _ (a53 (f:=direct d c) (s:=dom i P (move i z)))
 apply a10
 intro y hy
 obtain ⟨hy,h⟩:= a2.mp hy
 obtain ⟨x,hx,rfl⟩:= a11.mp hy
 rw [carry_send hd c hz] at h
 obtain ⟨t,ht,he⟩:= a11.mp h
 exact a8 _ (a2.mpr ⟨hx,(z76 hd c he) ▸ ht⟩)
end z3.z11
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace z3.Local
open Motion
variable {U V:Finset ℂ} {D E:Finset Segment}
inductive Tiled:Finset Segment→ℝ→ Prop where
 | rect (U V:Finset ℂ):Tiled (U ×ˢ V) 1
 | empty:Tiled ∅ 0
 | join {D E:Finset Segment} {x y:ℝ}:
   Tiled D x→ Tiled E y→ Disjoint D E→ Tiled (D ∪ E) (x+y)
 | mono {D:Finset Segment} {x y:ℝ}:Tiled D x→ x≤ y→ Tiled D y
end z3.Local
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
def emb (σ:K→+*ℂ):𝓞 K→+*ℂ:= σ.comp (algebraMap (𝓞 K) K)
lemma finite_box (K:Type) [Field K] [NumberField K] (R:ℝ):
  {x:𝓞 K | ∀ σ:K→+*ℂ,‖emb σ x‖≤ R}.Finite:= by
 refine Set.Finite.of_injOn (f:= algebraMap (𝓞 K) K) ?_
  RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
 exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K:Type) [Field K] [NumberField K] (R:ℝ):Finset (𝓞 K):=
 (finite_box K R).toFinset
@[simp] theorem mem_box {R:ℝ} {x:𝓞 K}:
  x∈box K R ↔ ∀ σ:K→+*ℂ,‖emb σ x‖≤ R:=
 Set.Finite.mem_toFinset _
lemma sub_box {x y:𝓞 K} {R S:ℝ} (hx:x∈box K R) (hy:y∈box K S):
  x-y∈box K (R+S):= by
 refine mem_box.mpr fun σ => ?_
 rw [map_sub]
 exact (norm_sub_le ..).trans (a24 (mem_box.mp hx σ) (mem_box.mp hy σ))
lemma z235 {A:Finset (𝓞 K)} {R:ℝ} (h:A⊆box K R)
  {m:ℕ} (hm:2*R < (m:ℝ)):
  Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m:𝓞 K)})) (A:Set (𝓞 K)):= by
 intro x hx y hy e
 obtain ⟨v,hv⟩:= Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
 by_cases h0:v=0
 ·exact sub_eq_zero.mp (by simpa [h0] using hv)
 obtain ⟨σ,hσ⟩:∃ σ:K→+*ℂ,1≤‖emb σ v‖:= exists_conjugate_one_le_norm h0
 have hxy:= mem_box.mp (sub_box (h hx) (h hy)) σ
 rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
 have:= a61 (a69 m:(0:ℝ)≤ m) hσ
 linarith
lemma z33 {R:ℝ} (K:Type) [Field K] [NumberField K]
  {m:ℕ} (hm:2*R < (m:ℝ)) (hpos:m≠0):
  (box K R).card≤ m^Module.finrank ℚ K:= by
 let I:Ideal (𝓞 K):= Ideal.span {(m:𝓞 K)}
 have hc:Nat.card (𝓞 K ⧸ I)=m^Module.finrank ℚ K:= by
  change Ideal.absNorm I=_
  unfold I
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
 have:Finite (𝓞 K ⧸ I):= Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
 have hi:= z235 (K:= K) (A:= box K R) (Subset.refl _) hm
 have hcard:= Nat.card_le_card_of_injective
  (fun x:↥(box K R) => Ideal.Quotient.mk I x) (fun x y he =>
   Subtype.ext (hi x.property y.property he))
 rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
 exact hcard
lemma card_box (K:Type) [Field K] [NumberField K] {R:ℝ} (hr:0≤ R):
  ((box K R).card:ℝ)≤(2*R+1)^Module.finrank ℚ K:= by
 have hm:2*R < (↑(⌊2*R⌋₊+1):ℝ):= by push_cast; exact Nat.lt_floor_add_one _
 apply le_trans (a70.mpr (z33 K hm (Nat.succ_ne_zero _)))
 push_cast
 exact a9 (by positivity) (by linarith [Nat.floor_le (show 0≤2*R by positivity)]) _
end z3.Lattice
end
end
section
section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
abbrev Place (K:Type) [Field K] [NumberField K]:= HeightOneSpectrum (𝓞 K)
end z3.Lattice
end
end
section
section
open Finset NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors Topology
namespace z3.Lattice
abbrev NZ (K:Type) [Field K] [NumberField K]:= ↥(Ideal (𝓞 K))⁰
variable {K:Type} [Field K] [NumberField K]
def sizeI (I:NZ K):ℝ:= Ideal.absNorm (I:Ideal (𝓞 K))
lemma z183 (I:NZ K):1≤ sizeI I:= by
 unfold sizeI
 exact_mod_cast (show 1≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)
lemma sizeI_pos (I:NZ K):0 < sizeI I:= one_pos.trans_le (z183 I)
@[simp] theorem sizeI_one (K:Type) [Field K] [NumberField K]:
  sizeI (1:NZ K)=1:= by simp [sizeI]
lemma sizeI_mul (I J:NZ K):sizeI (I*J)=sizeI I*sizeI J:= by
 simp only [sizeI,Submonoid.coe_mul,map_mul,a72]
lemma z106 (K:Type) [Field K] [NumberField K] (X:ℝ):
  {I:NZ K | sizeI I≤ X}.Finite:= by
 apply (Ideal.finite_setOfPred_absNorm_le₀ (S:= 𝓞 K) ⌈X⌉₊).subset
 intro I hI
 exact a70 (α:= ℝ) |>.mp ((show sizeI I≤ X from hI).trans (Nat.le_ceil _))
def primeSize (p:Place K):ℝ:= Ideal.absNorm p.asIdeal
lemma z184 (p:Place K):1 < primeSize p:= by
 unfold primeSize
 exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
lemma z310 (p:Place K):2≤ primeSize p:= by
 unfold primeSize
 exact_mod_cast (show 2≤ Ideal.absNorm p.asIdeal from
  NumberField.HeightOneSpectrum.one_lt_absNorm p)
lemma z209 (p:Place K):0 < primeSize p:= one_pos.trans (z184 p)
def primeNZ (p:Place K):NZ K:= ⟨p.asIdeal,a22.mpr p.prime.ne_zero⟩
end z3.Lattice
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
lemma z208:Function.Injective (@primeNZ K _ _):= by
 intro p q h
 exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
lemma z107 (K:Type) [Field K] [NumberField K] (X:ℝ):
  {p:Place K | primeSize p≤ X}.Finite:=
 (z106 K X).preimage z208.injOn
def places (K:Type) [Field K] [NumberField K] (X:ℝ):= (z107 K X).toFinset
@[simp] theorem mem_places {X:ℝ} {p:Place K}:p∈places K X ↔ primeSize p≤ X:=
 Set.Finite.mem_toFinset _
lemma z280 (I:NZ K) (B:Finset (Place K)):
  (∑ p∈B with p.asIdeal ∣ I.val,Real.log (primeSize p))≤ Real.log (sizeI I):= by
 let S:= B.filter (fun p => p.asIdeal ∣ I.val)
 have hd:(∏ p∈S,p.asIdeal) ∣ I.val:=
  prod_dvd_of_coprime (fun p _ q _ hpq => p.isCoprime_of_ne q hpq)
   (fun _ h => (a2.mp h).2)
 have he:= Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
 have hh:(∏ p∈S,primeSize p)≤ sizeI I:= by
  rw [map_prod] at he
  unfold primeSize sizeI
  exact_mod_cast he
 rw [← Real.log_prod (fun p _ => (z209 p).ne')]
 exact Real.log_le_log (prod_pos fun p _ => z209 p) hh
end z3.Lattice
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
structure Exchange (K:Type) [Field K] [NumberField K] where
 act:Place K→ Place K
 inv:Function.Involutive act
 size:∀ p,primeSize (act p)=primeSize p
open Filter
end z3.Lattice
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
def principal (v:𝓞 K):Ideal (𝓞 K):= Ideal.span {v}
omit [NumberField K] in
@[simp] theorem z213 {v:𝓞 K}:principal v≠0 ↔ v≠0:=
 not_congr Ideal.span_singleton_eq_bot
lemma z131 (v:𝓞 K):
  (Ideal.absNorm (principal v):ℝ)=∏ σ:K→+*ℂ,‖emb σ v‖:= by
 have he:(Algebra.norm ℚ) (v:K)=algebraMap ℤ ℚ ((Algebra.norm ℤ) v):=
  Algebra.norm_localization (Rₘ:= ℚ) (Sₘ:= K) ℤ ℤ⁰ v
 rw [principal,Ideal.absNorm_span_singleton,← z217]
 ·have h:∀ w:InfinitePlace K,‖emb w.embedding v‖=w v:=
   fun w => InfinitePlace.norm_embedding_eq w _
  simp_rw [h]
  rw [InfinitePlace.prod_eq_abs_norm,he]
  simp
 ·intro σ τ h
  change ‖σ v‖=‖τ v‖
  rw [h]
  simp
lemma z212 {R:ℝ} {v:𝓞 K} (h:v∈box K R):
  (Ideal.absNorm (principal v):ℝ)≤ R^Module.finrank ℚ K:= by
 rw [z131]
 apply (prod_le_prod (fun σ _ => a38 _) (fun σ _ => mem_box.mp h σ)).trans_eq
 rw [a58,a55,Embeddings.card]
end z3.Lattice
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
lemma map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map f I) = Ideal.absNorm I :=
  Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
def mapped (f:𝓞 K ≃+*𝓞 K) (p:Place K):Place K where
 asIdeal:= Ideal.map f p.asIdeal
 isPrime:= by
  have:= p.isPrime
  exact Ideal.map_isPrime_of_equiv f
 ne_bot:= fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
lemma z156 {f:𝓞 K ≃+*𝓞 K} (hf:Function.Involutive f):
  Function.Involutive (mapped f):= by
 have h:f.toRingHom.comp f.toRingHom=RingHom.id _:= RingHom.ext fun x => hf x
 intro p
 apply IsDedekindDomain.HeightOneSpectrum.ext
 change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal)=_
 rw [Ideal.map_map,h,Ideal.map_id]
def ord (p:Place K) (I:Ideal (𝓞 K)):= _root_.multiplicity p.asIdeal I
lemma ord_ge (p:Place K) {I:Ideal (𝓞 K)} (hi:I≠0) {m:ℕ}:
  m≤ ord p I ↔ p.asIdeal^m ∣ I:=
 (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm
lemma ord_mul (p:Place K) {I J:Ideal (𝓞 K)} (hi:I≠0) (hj:J≠0):
  ord p (I*J)=ord p I+ord p J:=
 multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (a32 hi hj))
lemma z187 (f:𝓞 K ≃+*𝓞 K) (p:Place K) {v:𝓞 K} (hv:v≠0):
  ord (mapped f p) (principal (f v))=ord p (principal v):= by
 have hfv:= f.map_ne_zero_iff.mpr hv
 have h (m:ℕ):m≤ ord (mapped f p) (principal (f v)) ↔ m≤ ord p (principal v):= by
  rw [ord_ge _ (z213.mpr hfv),ord_ge _ (z213.mpr hv),
   principal,principal,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
  change f v∈Ideal.map f p.asIdeal^m ↔ _
  rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
  simp only [f.injective.eq_iff,exists_eq_right]
 exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
end z3.Lattice
open z3.Lattice
namespace z3.StableField
variable (F:StableField)
def conjHom:F.K→+*F.K:= (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
 (fun z => F.stable z z.property)
lemma z62 : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
def flip:𝓞 F.K ≃+*𝓞 F.K:= RingOfIntegers.mapRingEquiv
 (RingEquiv.ofBijective F.conjHom F.z62.bijective)
@[simp] theorem eval_flip (v:𝓞 F.K):F.evalC (F.flip v)=starRingEnd ℂ (F.evalC v):= rfl
lemma flip_inv:Function.Involutive F.flip:= by
 intro v
 apply F.z90
 rw [eval_flip,eval_flip,Complex.conj_conj]
def mirror:Exchange F.K where
 act:= mapped F.flip
 inv:= z156 F.flip_inv
 size p:= congrArg Nat.cast (map_size F.flip p.asIdeal)
end z3.StableField
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace z3.z5
open z3.Lattice Motion Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x:𝕜}
abbrev val (v:Place 𝕜):= v.valuation 𝕜
abbrev O (v:Place 𝕜):= (val v).valuationSubring
abbrev Res (v:Place 𝕜):= IsLocalRing.ResidueField (O v)
lemma integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x)≤1:=
 (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜→+*O v:=
 (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)
lemma residue_eq {a b:O v}:
  IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1:= by
 rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
  Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
 rfl
def reduce (v:Place 𝕜):(𝓞 𝕜 ⧸ v.asIdeal)→+*Res v:=
 Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
  intro a ha
  rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
   Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  exact (v.valuation_lt_one_iff_mem a).mpr ha)
lemma onto (v:Place 𝕜):Function.Surjective (reduce v):= by
 intro r
 obtain ⟨a,rfl⟩:= IsLocalRing.residue_surjective r
 have ha:val v a≤1:= a.property
 obtain ⟨x,hx⟩:= v.exists_valuation_sub_lt_of_integer ha 1
 refine ⟨Ideal.Quotient.mk _ x,?_⟩
 change IsLocalRing.residue _ (inc v x)=IsLocalRing.residue _ a
 rw [residue_eq]
 exact hx
lemma card_res (v:Place 𝕜):Nat.card (Res v)=Ideal.absNorm v.asIdeal:= by
 let _:v.asIdeal.IsMaximal:= v.isMaximal
 let _:= Ideal.Quotient.field v.asIdeal
 exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective,onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v):=
 Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):= ringChar (Res v)
lemma natPrime (v:Place 𝕜):Nat.Prime (prime v):=
 CharP.char_is_prime (Res v) _
end z3.z5
end
end
section
section
open Finset Real
open scoped Classical
namespace z3.Classes
variable {t:ℝ} {n p:ℕ} {S:Finset ℕ}
lemma z154 (h:∀ p∈S,Nat.Prime p) (n:ℕ):
  ∑ p∈S with p ∣ n+1,log (p:ℝ)≤ log ((n:ℝ)+1):= by
 have hs:S.filter (fun p => p ∣ n+1)⊆(n+1).primeFactors:= by
  intro p hp
  obtain ⟨hp,hd⟩:= a2.mp hp
  exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
 refine (a7 hs ?_).trans ?_
 ·exact fun p hp _ => a63 (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
 ·have h':∀ p∈(n+1).primeFactors,0 < (p:ℝ):=
   fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [← log_prod (fun p hp => (h' p hp).ne')]
  apply a34 (prod_pos h')
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))
lemma count_logs (h:∀ p∈S,Nat.Prime p) (n:ℕ):
  ∑ p∈S,(↑(n/p):ℝ)*log p≤(n:ℝ)*log n:= by
 calc
  _=∑ p∈S,∑ a∈range n,if p ∣ a+1 then log p else 0:= by
   refine a15 rfl fun p _ => ?_
   rw [← a35,a30,Nat.card_multiples,nsmul_eq_mul]
  _≤∑ _∈range n,log (n:ℝ):= by
   rw [sum_comm]
   refine a6 fun a ha => ?_
   rw [← a35]
   exact (z154 h a).trans (a34 (by positivity)
     (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
  _=_:= by simp
lemma z81 (hp:0 < p) (hn:p≤ n):
  (n:ℝ)*(p:ℝ)⁻¹≤2*(↑(n/p):ℝ):= by
 rw [← a48,a39 (by positivity)]
 have hp':= Nat.div_pos hn hp
 have hh:n < p*(n/p)+p:= by
  have hv:= Nat.div_add_mod n p
  have:= Nat.mod_lt n hp
  omega
 have hu:p≤ p*(n/p):= Nat.le_mul_of_pos_right p hp'
 have h:n≤2*(n/p)*p:= by rw [a19,mul_comm (n/p)]; omega
 exact_mod_cast h
set_option maxHeartbeats 1600000 in
lemma z137 (h:∀ p∈S,Nat.Prime p) (ht:1≤ t)
  (hs:∀ p∈S,t≤(p:ℝ)∧(p:ℝ)≤ t^2):
  ∑ p∈S,(p:ℝ)⁻¹≤4:= by
 rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
 ·simp [h0]
 have hp':= h p hp
 have ht':1 < t:= by
  by_contra! h'
  have hh:= le_antisymm h' ht
  have hq:= (hs p hp).2
  rw [hh,one_pow] at hq
  exact hp'.one_lt.not_ge (by exact_mod_cast hq)
 let n:= ⌊t^2⌋₊
 have hn (q) (hq:q∈S):q≤ n:= Nat.le_floor (hs q hq).2
 have hn':(0:ℝ) < n:= a71.mpr (hp'.pos.trans_le (hn p hp))
 have hl:= Real.log_pos ht'
 apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
 rw [mul_sum]
 have hu (p) (hp:p∈S):
   n*log t*(p:ℝ)⁻¹≤2*((↑(n/p):ℝ)*log p):= by
  rw [a68,← a19]
  exact a25 (z81 (h p hp).pos (hn _ hp))
   (a34 (by positivity) (hs p hp).1) hl.le (by positivity)
 refine (a6 hu).trans ?_
 rw [← mul_sum]
 have hu:= a34 hn' (Nat.floor_le (a16 t))
 rw [log_pow] at hu
 push_cast at hu
 linarith [count_logs h n,a1 hu hn'.le]
end z3.Classes
end
section
open Finset Real
open scoped Classical
namespace z3.Classes
variable {d:ℝ} {p:ℕ}
variable {ι:Type*} [DecidableEq ι] {I:Finset ι} {f:ι→ℕ}
def z8 (I:Finset ι) (f:ι→ℕ) (d:ℝ):=
 ∀ p,((I.filter fun i => f i=p).card:ℝ)≤ d
end z3.Classes
end
section
open Finset Real
open scoped Classical
namespace z3.Classes
variable {d t:ℝ} {p:ℕ}
variable {ι:Type*} [DecidableEq ι] {I:Finset ι} {f:ι→ℕ}
lemma z8.weight (hm:z8 I f d) (hd:0≤ d)
  (ht:1≤ t) (hf:∀ i∈I,Nat.Prime (f i))
  (h:∀ i∈I,t≤(f i:ℝ)∧(f i:ℝ)≤ t^2):
  ∑ i∈I,(f i:ℝ)⁻¹≤4*d:= by
 have hq:∑ p∈I.image f,(p:ℝ)⁻¹≤4:= by
  apply z137 _ ht
  ·rintro p hp
   obtain ⟨i,hi,rfl⟩:= a11.mp hp
   exact h i hi
  ·rintro p hp
   obtain ⟨i,hi,rfl⟩:= a11.mp hp
   exact hf i hi
 refine le_trans ?_ (a0 hq hd)
 rw [← a14 (fun i hi => a8 f hi),sum_mul]
 refine a6 fun p _ => ?_
 calc
  _=(I.filter fun i => f i=p).card*(p:ℝ)⁻¹:= by
   rw [← nsmul_eq_mul,← a30]
   exact a15 rfl fun i hi => by rw [(a2.mp hi).2]
  _≤ _:= by rw [mul_comm]; exact a1 (hm p) (by positivity)
end z3.Classes
end
end
section
section
open Finset Real
open scoped Classical
namespace z3.Classes
open Spin Motion
open scoped ComplexConjugate
variable {P U:Finset ℂ}
open z5 z3.Lattice
variable {s:Segment}
variable {cap:ℕ}
def lineCost (P:Finset ℂ) (cap:ℕ):=
 (P.card:ℝ)+(192*(P.card:ℝ)^2/cap+
  (2*(distinctDistances P:ℝ)+2)*(P.card*(cap:ℝ)))
def lineBad (U:Finset ℂ) (cap:ℕ):=
 U.diag ∪ U.offDiag.filter fun s => ¬ LineCap U (8*cap) s
lemma z144 (hu:U⊆P) (hn:0 < cap):
  ((lineBad U cap).card:ℝ)≤ lineCost P cap:= by
 refine (a70.mpr (card_union_le _ _)).trans ?_
 rw [diag_card,Nat.cast_add]
 have hh:distinctDistances U≤ distinctDistances P:=
  a10 (image_subset_image (offDiag_mono hu))
 have hc:= a10 hu
 unfold lineCost
 refine a24 (a70.mpr hc) ((z11.z148 U hn).trans ?_)
 gcongr
end z3.Classes
end
section
open Finset Real
open scoped Classical
namespace z3.Classes
open Spin Motion
open scoped ComplexConjugate
variable {D B:Finset ℂ} {g h:Motion}
open z5 z3.Lattice
variable {x y:ℂ}
variable {D:Finset Segment}
variable {ρ:Type*} [DecidableEq ρ] {f:Segment→ρ}
lemma z122 {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {D:Finset α}
  {f:α→β} {g:α→γ} (h:∀ x∈D,∀ y∈D,f x=f y→ g x=g y):
  (D.image g).card≤(D.image f).card:= by
 have hs:Set.SurjOn g ↑D ↑(D.image g):= by rw [coe_image]; exact Set.surjOn_image ..
 obtain ⟨B,hb,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn _ _ hs
 have hj:Set.InjOn f ↑B:= fun _ hx _ hy hh => hi hx hy (h _ (hb hx) _ (hb hy) hh)
 rw [← he,a57 hi,← a57 hj]
 exact a10 (image_subset_image hb)
end z3.Classes
end
end
section
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace z3.Levels
open z3.Lattice Motion Local z5
variable {p:Segment} {r:ℤ} {ι:Type} [DecidableEq ι] {I O:Finset ι}
open NumberField IsDedekindDomain
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜]
lemma z210 (p:Place 𝕜):prime p≤ Ideal.absNorm p.asIdeal:= by
 let _:Fact (prime p).Prime:= ⟨natPrime p⟩
 let f:= ZMod.castHom (dvd_refl (prime p)) (Res p)
 have h:= Nat.card_le_card_of_injective f f.injective
 rwa [z5.card_res,Nat.card_eq_fintype_card,ZMod.card] at h
lemma dvd_char (p:Place 𝕜):
  p.asIdeal ∣ Ideal.span {(prime p:𝓞 𝕜)}:= by
 let _:p.asIdeal.IsMaximal:= p.isMaximal
 let _:= Ideal.Quotient.field p.asIdeal
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
 apply (reduce p).injective
 rw [map_natCast,map_natCast,map_zero,CharP.cast_eq_zero (Res p)]
lemma z176 (p:Place 𝕜):
  Ideal.absNorm p.asIdeal≤ prime p^Module.finrank ℚ 𝕜:= by
 have h:= map_dvd Ideal.absNorm (dvd_char p)
 rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
 exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
lemma z171 (I:Finset (Place 𝕜)):
  Classes.z8 I prime (Module.finrank ℚ 𝕜):= by
 intro l
 let O:= I.filter fun p => prime p=l
 change (O.card:ℝ)≤ _
 rw [a70]
 by_cases h:O.Nonempty
 ·obtain ⟨p,hp⟩:= h
  have hl:Nat.Prime l:= (a2.mp hp).2 ▸ natPrime p
  have hd:(∏ q∈O,q.asIdeal) ∣ Ideal.span {(l:𝓞 𝕜)}:=
   prod_dvd_of_coprime (fun q _ r _ hqr => q.isCoprime_of_ne r hqr)
     (fun q hq => by rw [← (a2.mp hq).2]; exact dvd_char q)
  have he:= map_dvd Ideal.absNorm hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at he
  apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
  apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
  rw [← a58]
  exact prod_le_prod' fun q hq => (a2.mp hq).2 ▸ z210 q
 ·simp [not_nonempty_iff_eq_empty.mp h]
end z3.Levels
end
end
section
section
open Finset Real Filter
open scoped Classical
namespace z3.z6
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b→∀ᶠ x in atTop,|f x|≤ exp (b*x)
lemma grows (ha:0 < a) (t:ℝ):
  ∀ᶠ x in atTop,t≤ exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
lemma Rate.lt (h:Rate f a) (hb:a < b):
  ∀ᶠ x in atTop,f x < exp (b*x):= by
 obtain ⟨c,ha,hc⟩:= exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:= @z3.z6.Rate.lt
set_option maxHeartbeats 1600000 in
lemma Rate.le (h:Rate f a) (hb:a < b):
  ∀ᶠ x in atTop,f x≤ exp (b*x):= (h.lt hb).mono fun _ h => h.le
abbrev _root_.pRa:= @z3.z6.Rate.le
set_option maxHeartbeats 1600000 in
lemma Rate.const (t:ℝ):Rate (fun _ => t) 0:= fun _ h => grows h |t|
abbrev _root_.pRc:= @z3.z6.Rate.const
set_option maxHeartbeats 1600000 in
lemma Rate.self:Rate (fun x => x) 0:= by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [a49 hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤ exp (b/2*x):= by linarith [a3 (b/2*x)]
 exact le_trans (le_of_eq (show x=2/b*(b/2*x) by field_simp))
  (a25 hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:= @z3.z6.Rate.self
set_option maxHeartbeats 1600000 in
lemma Rate.power (a:ℝ):Rate (fun x => exp (a*x)) a:= by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact a4.mpr (a0 hb.le hx)
abbrev _root_.pRe:= @z3.z6.Rate.power
set_option maxHeartbeats 1600000 in
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x => f x*g x) (a+b):= by
 intro c hc
 obtain ⟨u,hu,hv⟩:= exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact a25 hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:= @z3.z6.Rate.mul
set_option maxHeartbeats 1600000 in
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x => f x / exp (b*x)) (a-b):= by
 simpa only [neg_mul,exp_neg,a36,a48] using h.mul (Rate.power (-b))
abbrev _root_.pRg:= @z3.z6.Rate.div
set_option maxHeartbeats 1600000 in
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x => f x^n) (n*a):= by
 induction n with
 | zero => simpa using Rate.const 1
 | succ n ih =>
  simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:= @z3.z6.Rate.pow
set_option maxHeartbeats 1600000 in
lemma Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x => f x+g x) (max a b):= by
 intro c hc
 obtain ⟨u,hu,hv⟩:= exists_between hc
 filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
  grows (sub_pos.mpr hv) 2] with x hx hy hz
 calc
  _≤|f x|+|g x|:= abs_add_le _ _
  _≤ exp (u*x)+exp (u*x):= a24 hx hy
  _≤ exp (c*x):= by
   rw [← two_mul,show c*x=(c-u)*x+u*x by ring,exp_add]
   exact a0 hz (exp_pos _).le
abbrev _root_.pRi:= @z3.z6.Rate.add
end z3.z6
end
section
open Finset Real Filter
open scoped Classical
namespace z3.z6
open Local z3.Lattice z5 Motion NumberField
variable {x δ:ℝ}
def big (δ x:ℝ):= exp (exp (δ*x))
end z3.z6
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.Progress
open Motion z3.Additive
variable {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
def sides (M:ι→ℕ):Finset (ι→ℤ):= Fintype.piFinset fun i => interval (M i)
lemma card_sides (M:ι→ℕ):(sides M).card=∏ i,(2*M i+1):= by
 simp [sides,Fintype.card_piFinset]
end z3.Progress
end
end
section
section
open Finset Real
open scoped Classical
namespace z3
variable {Ω:Type*}
structure Law (Ω:Type*) where
 space:Finset Ω
 wt:Ω→ℝ
 pos:∀ x∈space,0 < wt x
 total:∑ x∈space,wt x=1
end z3
end
end
section
section
open Finset Real
open scoped Classical
namespace z3
variable {Ω α:Type*}
namespace Law
variable (p:Law Ω) {x:Ω} {r:ℝ}
def branches (r:Ω→ Law α) (x:Ω):= (r x).space.image (Prod.mk x)
@[simp] theorem z159 {r : Ω → Law α} {z : Ω × α} :
    z ∈ branches r x ↔ z.1 = x ∧ z.2 ∈ (r x).space := by
  obtain ⟨y,a⟩ := z
  simp [branches,eq_comm,and_comm]

lemma z29 (r : Ω → Law α) (f : Ω × α → ℝ) :
    ∑ z ∈ p.space.biUnion (branches r), f z =
      ∑ x ∈ p.space, ∑ a ∈ (r x).space, f (x,a) := by
  have hd : (p.space : Set Ω).PairwiseDisjoint (branches r) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    exact fun z hx hy => h ((z159.mp hx).1.symm.trans (z159.mp hy).1)
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro x _
  exact sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
def extend (r:Ω→ Law α):Law (Ω × α) where
 space:= p.space.biUnion (branches r)
 wt z:= p.wt z.1*(r z.1).wt z.2
 pos z h:= by
  obtain ⟨x,hx,hz⟩:= mem_biUnion.mp h
  obtain ⟨rfl,h⟩:= z159.mp hz
  exact mul_pos (p.pos _ hx) ((r _).pos _ h)
 total:= by
  rw [z29]
  simp only [← mul_sum,total,mul_one]
end Law
end z3
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.Progress
open Motion z3.Additive
variable {x z:ℂ} {H K:ℝ} {F:StableField}
open Polynomial
def Capped (F:StableField) (x:ℂ) (H:ℝ):=
 ∃ z:F.K,(z:ℂ)=x∧∀ σ:F.K→+*ℂ,‖σ z‖≤ H
lemma Capped.mem (h:Capped F x H):x∈F.K:= by
 obtain ⟨z,rfl,_⟩:= h
 exact z.property
end z3.Progress
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.Progress
open Motion z3.Additive
variable {x z:ℂ} {H J K:ℝ} {n:ℕ} {F:StableField}
open Polynomial
lemma Capped.scale (h:Capped F x H) (n:ℕ):
  Capped F ((n:ℂ)*x) (n*H):= by
 obtain ⟨z,rfl,hz⟩:= h
 refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
 rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
 exact a1 (hz σ) (by positivity)
lemma Capped.mono (h:Capped F x H) (he:H≤ J):Capped F x J:= by
 obtain ⟨z,rfl,hz⟩:= h
 exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
end z3.Progress
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.Progress
open Motion z3.Additive
variable {x y:ℂ} {H J:ℝ} {k:ℕ} {F:StableField}
lemma Capped.add (h:Capped F x H) (k:Capped F y J):Capped F (x+y) (H+J):= by
 obtain ⟨a,rfl,ha⟩:= h
 obtain ⟨b,rfl,hb⟩:= k
 refine ⟨a+b,rfl,fun σ => ?_⟩
 rw [map_add]
 exact (norm_add_le _ _).trans (a24 (ha σ) (hb σ))
lemma Capped.sub (h:Capped F x H) (k:Capped F y J):Capped F (x-y) (H+J):= by
 obtain ⟨a,rfl,ha⟩:= h
 obtain ⟨b,rfl,hb⟩:= k
 refine ⟨a-b,rfl,fun σ => ?_⟩
 rw [map_sub]
 exact (norm_sub_le _ _).trans (a24 (ha σ) (hb σ))
def Whole (F:StableField) (x:ℂ) (H:ℝ):Prop:=
 IsIntegral ℤ x∧Capped F x H
lemma Whole.sub (h:Whole F x H) (k:Whole F y J):Whole F (x-y) (H+J):=
 ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Whole.mono (h:Whole F x H) (he:H≤ J):Whole F x J:=
 ⟨h.1,h.2.mono he⟩
end z3.Progress
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.Progress
open Motion z3.Additive
variable {P:Finset ℂ} {x y:ℂ} {H J:ℝ} {n:ℕ} {F:StableField}
open z6
variable {a b:ℝ}
lemma Whole.add (h:Whole F x H) (h':Whole F y J):Whole F (x+y) (H+J):=
 ⟨h.1.add h'.1,h.2.add h'.2⟩
lemma Whole.nsmul (h:∀ x∈P,Whole F x H) (hy:y∈n • P):
  Whole F y (n*H):= by
 induction n generalizing y with
 | zero =>
  rw [zero_smul,Finset.mem_zero] at hy
  subst y
  exact ⟨isIntegral_zero,0,by simp,fun σ => by simp⟩
 | succ n ih =>
  rw [succ_nsmul] at hy
  obtain ⟨a,ha,b,hb,rfl⟩:= mem_add.mp hy
  rw [Nat.cast_succ,add_mul,one_mul]
  exact (ih ha).add (h b hb)
end z3.Progress
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y z:ℂ} {H K:ℝ} {F:StableField}
variable {u v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
def inc (F:StableField):𝓞 F.K→+*ℂ:= F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma whole_box (F:StableField) (u:ℂ) (H:ℝ):
  Whole F u H ↔ ∃ v∈Lattice.box F.K H,inc F v=u:= by
 have he (x:F.K):IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x:=
  isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
 constructor
 ·rintro ⟨hi,x,rfl,hx⟩
  exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
 ·rintro ⟨v,hv,rfl⟩
  exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩
def pick (F:StableField) (x:ℂ):F.K:= if hx:x∈F.K then ⟨x,hx⟩ else 0
lemma pick_spec (hx:x∈F.K):(pick F x:ℂ)=x:= by simp [pick,hx]
@[simp] theorem pick_coe (x:F.K):pick F (x:ℂ)=x:= by simp [pick,x.property]
lemma pick_sub (hx:x∈F.K) (hy:y∈F.K):pick F (x-y)=pick F x - pick F y:= by
 apply Subtype.ext
 rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]
lemma pick_mul (hx:x∈F.K) (hy:y∈F.K):pick F (x*y)=pick F x*pick F y:= by
 apply Subtype.ext
 rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]
lemma pick_div (hx:x∈F.K) (hy:y∈F.K):pick F (x/y)=pick F x / pick F y:= by
 apply Subtype.ext
 rw [pick_spec (F.K.div_mem hx hy),Subfield.coe_div,pick_spec hx,pick_spec hy]
lemma pick_ne (hx:x∈F.K) (hz:x≠0):pick F x≠0:= by
 intro he
 exact hz ((pick_spec hx).symm.trans (by rw [he]; rfl))
lemma picked (h:Capped F x H) (σ:F.K→+*ℂ):‖σ (pick F x)‖≤ H:= by
 obtain ⟨z,rfl,hz⟩:= h
 simpa using hz σ
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma norm_pos {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (principal x):=
 Nat.pos_of_ne_zero fun h => (z213.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U:Finset ℂ} {x p:ℂ} {R K:ℝ} {F:StableField}
variable {u v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
open IsDedekindDomain z5
def rates (F:StableField) (x:ℂ) (p:Place F.K):= val p (pick F x)
def logs (F:StableField) (x:ℂ) (σ:F.K→+*ℂ):= log ‖σ (pick F x)‖
def flags (F:StableField) (x:ℂ) (σ:F.K→+*ℂ):= ⌊logs F x σ⌋
lemma log_ratio (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0)
  (he:flags F u=flags F v) (σ:F.K→+*ℂ):
  ‖σ (pick F u / pick F v)‖≤ exp 1:= by
 have ht:= congrFun he σ
 have h:logs F u σ≤1+logs F v σ:= by
  unfold flags at ht
  linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
 have hp:0 < ‖σ (pick F u)‖:= norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hu'))
 have hq:0 < ‖σ (pick F v)‖:= norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hv hv'))
 rw [map_div₀,norm_div,a39 hq,← log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
 exact h
set_option maxHeartbeats 1600000 in
lemma z188 (hh:∀ u∈U,u∈F.K∧u≠0)
  (hr:∀ u∈U,∀ v∈U,rates F u=rates F v)
  (hf:∀ u∈U,∀ v∈U,flags F u=flags F v):
  (U.card:ℝ)≤(2*exp 1+1)^F.degree:= by
 obtain rfl|⟨v,hv⟩:= U.eq_empty_or_nonempty
 ·simp only [card_empty,Nat.cast_zero]
  positivity
 obtain ⟨hm,hz⟩:= hh _ hv
 have hs:U⊆(Lattice.box F.K (exp 1)).image (fun x => inc F x*v):= by
  intro u hu
  obtain ⟨hn,hq⟩:= hh _ hu
  have ht (p:Place F.K):val p (pick F u / pick F v)≤1:= by
   have he:val p (pick F u)=val p (pick F v):= congrFun (hr _ hu _ hv) p
   rw [map_div₀,he,div_self (show val p (pick F v)≠0 by
     exact (map_ne_zero _).mpr (pick_ne hm hz))]
  obtain ⟨x,hx⟩:= HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
  refine a11.mpr ⟨x,Lattice.mem_box.mpr fun σ => ?_,?_⟩
  ·change ‖σ (algebraMap _ F.K x)‖≤ _
   rw [hx]
   exact log_ratio hn hm hq hz (hf _ hu _ hv) σ
  change (↑(algebraMap _ F.K x):ℂ)*v=u
  rw [hx,Subfield.coe_div,pick_spec hn,pick_spec hm,a56 _ hz]
 exact (a70.mpr ((a10 hs).trans a53)).trans (Lattice.card_box _ (exp_pos _).le)
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField}
variable {v:ℂ} {a:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
abbrev Idx (F:StableField):= Fin F.degree
structure Frame (F:StableField) (a:ℝ) where
 v:Idx F→𝓞 F.K
 basis:Module.Basis (Idx F) ℚ F.K
 agrees:∀ i,(v i:F.K)=basis i
 size:∀ i,v i∈Lattice.box F.K (exp a)
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma trace_cast (x:𝓞 L₀):(Algebra.trace ℤ (𝓞 L₀) x:ℚ)=Algebra.trace ℚ L₀ (x:L₀):=
 (Algebra.trace_localization (Rₘ:= ℚ) (Sₘ:= L₀) ℤ ℤ⁰ x).symm
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
open z3.z5
namespace PrimeCount
variable {I₀:Finset (Place L₀)}
lemma z285 {I:Ideal (𝓞 L₀)}
  (h:∀ p∈I₀,p.asIdeal ∣ I):
  ∏ p∈I₀,Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I:= by
 rw [← map_prod]
 apply map_dvd
 exact prod_dvd_of_coprime (fun p _ q _ he => p.isCoprime_of_ne q he) h
end PrimeCount
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {K:ℝ} {F:StableField}
variable {u:ℂ} {e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
open z3.z5 PrimeCount
lemma nz_of_unit (h:‖u‖=1):u≠0:= fun e => by simp [e] at h
lemma rates_ne (h:u∈F.K) (hu:u≠0) (p:Place F.K):
  rates F u p≠0:= (val p).ne_zero_iff.mpr (pick_ne h hu)
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D E:Finset Segment}
namespace Passing
def hits (D E:Finset Segment):ℝ:= (D ∩ E).card
end Passing
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {g:Motion} {k:ℕ}
variable {u:ℂ} {h:ℝ}
open Passing
variable {Γ:Finset Motion}
lemma z149 (P:Finset ℂ) (hh:∀ g∈Γ,g.u∈U):
  ∑ g∈Γ,mass P g≤(U.card:ℝ)*(P.card:ℝ)^2:= by
 have he:∑ g∈Γ,Motion.k P g≤ U.card*P.card^2:= by
  rw [← a14 (g:= Motion.u) hh]
  refine (a6 (g:= fun _ => P.card^2) ?_).trans ?_
  ·intro u _
   exact z109 _ _ u fun g h => (a2.mp h).2
  rw [a30,smul_eq_mul]
 unfold mass
 exact_mod_cast he
lemma domain_sub (P:Finset ℂ) (g:Motion):domain P g⊆P:= a13 ..
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {S:Finset z0} {g:Motion} {c:z0} {k:ℕ}
variable {d h:ℝ}
open Passing
variable {V₀:Motion→ Finset Segment}
lemma act_first (h:c∈Motion.all P):c.1.1∈domain P (ofPair c)∧
  (ofPair c).act c.1.1=c.2.1:= by
 obtain ⟨he,hh⟩:= z162.mp (left_mem h)
 obtain ⟨hl,hr⟩:= a5.mp he
 exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma act_second (h:c∈Motion.all P):c.1.2∈domain P (ofPair c)∧
  (ofPair c).act c.1.2=c.2.2:= by
 obtain ⟨he,hh⟩:= z162.mp (right_mem h)
 obtain ⟨hl,hr⟩:= a5.mp he
 exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma mass_lower (h:c∈Motion.all P):2≤ mass P (ofPair c):= by
 have hn:= (a21.mp (z160.mp h).1).2.2
 have hh:{c.1.1,c.1.2}⊆domain P (ofPair c):=
  insert_subset (act_first h).1 (singleton_subset_iff.mpr (act_second h).1)
 have he:= a10 hh
 rw [card_pair hn] at he
 unfold mass Motion.k
 exact_mod_cast he
lemma z245 {d:z0} (h:c∈Motion.all P) (h':d∈Motion.all P)
  (he:ofPair c=ofPair d) (hs:c.1=d.1):c=d:= by
 refine Prod.ext hs (Prod.ext ?_ ?_)
 ·rw [← (act_first h).2,he,hs,(act_first h').2]
 ·rw [← (act_second h).2,he,hs,(act_second h').2]
lemma z56 (hs:S⊆Motion.all P) (hd:∀ c∈S,c.1∈D)
  (hh:∀ c∈S,c.1∈V₀ (ofPair c)):
  (S.card:ℝ)≤∑ g∈S.image ofPair,hits D (V₀ g):= by
 have he:Set.MapsTo ofPair ↑S ↑(S.image ofPair):=
  fun _ h => a8 _ h
 rw [a43 he,Nat.cast_sum]
 apply a6
 intro g _
 refine a70.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
 ·intro c h
  obtain ⟨hc,rfl⟩:= a2.mp h
  exact mem_inter.mpr ⟨hd c hc,hh c hc⟩
 intro c hc d h' he'
 obtain ⟨hc,hec⟩:= a2.mp hc
 obtain ⟨hd,hed⟩:= a2.mp h'
 exact z245 (hs hc) (hs hd) (hec.trans hed.symm) he'
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {C X:ℝ}
variable {u v:ℂ} {h:ℝ}
open Passing
variable {Γ:Finset Motion}
lemma z155 (hC:SparseCount C) (hc:0≤ C) (hn:2≤ P.card)
  (hx:0≤ X) (hu:∀ g∈Γ,‖g.u‖=1)
  (hm:∀ g∈Γ,2≤ mass P g∧exp (-X)*P.card≤ mass P g):
  ∑ g∈Γ,mass P g^2≤8*C*(1+X)*(P.card:ℝ)^3:= by
 let v:= max 2 (exp (-X)*P.card)
 have hn':(2:ℝ)≤ P.card:= by exact_mod_cast hn
 have hv:v≤ P.card:= max_le hn'
  (a26 (a69 _) (a47.mpr (by linarith)))
 have he:= (hC.full_band hc hu (le_max_left ..) hv (fun g h => ⟨max_le (hm g h).1
  (hm g h).2,mass_le _ _⟩)).1
 have hpos:(0:ℝ) < P.card:= by linarith
 have ht:= a34 (by positivity:0 < exp (-X)*P.card) (le_max_right 2 _)
 rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
 have hl:1+log P.card-log v≤1+X:= by unfold v; linarith
 exact he.trans ((a1 hl (by positivity)).trans (le_of_eq (by ring)))
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {c:z0}
variable {u:ℂ}
open Passing
def rotation (c:z0):= (ofPair c).u
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {H K:ℝ} {n:ℕ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
lemma rank_bound (hn:0 < n) (hh:log n≤ H):
  (rankOfDiscrBdd n:ℝ)≤2*(H+3):= by
 have hn':(1:ℝ)≤ n:= by exact_mod_cast hn
 have hH:= (a63 hn').trans hh
 have hl:(1:ℝ)/2≤ log (3*π/4):=
  (by linarith [log_two_gt_d9]:(1:ℝ)/2≤ log 2).trans
   (a34 (by norm_num) (by linarith [pi_gt_three]))
 have hp:0 < log (3*π/4):= by linarith
 have hq:0≤ log (9/4*(n:ℝ)):= a63 (by linarith)
 rw [rankOfDiscrBdd,Nat.cast_max,a74]
 apply max_le (by linarith)
 refine (Nat.floor_le (div_nonneg hq hp.le)).trans ((a39 hp).mpr ?_)
 rw [log_mul (by norm_num) (by positivity)]
 nlinarith [a62 (by norm_num:(0:ℝ)<9/4)]
lemma z119 (hn:0 < n) (hh:log n≤ H):
  (boundOfDiscBdd n:ℝ)+1≤ exp (3*H+10):= by
 have hn':(1:ℝ)≤ n:= by exact_mod_cast hn
 have hH:= (a63 hn').trans hh
 have he:(n:ℝ)≤ exp H:= (a27 (by positivity)).mp hh
 have hs:√(n:ℝ)≤ exp H:= le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) he
 have hp:(2:ℝ)^rankOfDiscrBdd n≤ exp (2*(H+3)):= by
  refine (a9 (by norm_num)
   (by linarith [a3 1]:(2:ℝ)≤ exp 1) _).trans ?_
  rw [← a20,mul_one,a4]
  exact rank_bound hn hh
 have h:= a25 hs hp (by positivity) (exp_pos _).le
 rw [← exp_add] at h
 unfold boundOfDiscBdd
 push_cast
 rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
 nlinarith [a3 4,one_le_exp (by positivity:0≤ H+2*(H+3))]
lemma z77 (K:Type) [Field K] [NumberField K]:
  0≤ log |(NumberField.discr K:ℝ)|:= by
 apply a63
 exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {H K:ℝ} {n:ℕ} {F:StableField}
variable {v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
set_option maxHeartbeats 1600000 in
lemma generator (F:StableField) {B:ℝ≥0} (hB:minkowskiBound F.K 1 < B):
  ∃ v:𝓞 F.K,ℚ⟮(v:F.K)⟯=⊤∧∀ σ,‖emb σ v‖≤(B:ℝ)+1:= by
 rcases (InfinitePlace.mk F.K.subtype).isReal_or_isComplex with hr|hc
 ·have hl:(1:ℝ≥0∞)≤ convexBodyLTFactor F.K:=
   by exact_mod_cast one_le_convexBodyLTFactor F.K
  obtain ⟨v,hv,he⟩:= exists_primitive_element_lt_of_isReal F.K hr (B:= B)
   (hB.trans_le (a50 (by simp) hl))
  refine ⟨v,hv,?_⟩
  intro σ
  refine (he (InfinitePlace.mk σ)).le.trans ?_
  push_cast
  exact max_le (by linarith) (by simp)
 have hl:(1:ℝ≥0∞)≤ convexBodyLT'Factor F.K:=
  by exact_mod_cast one_le_convexBodyLT'Factor F.K
 obtain ⟨v,hv,he⟩:= exists_primitive_element_lt_of_isComplex F.K hc (B:= B)
  (hB.trans_le (a50 (by simp) hl))
 refine ⟨v,hv,?_⟩
 intro σ
 exact (he (InfinitePlace.mk σ)).le.trans
  (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [B.coe_nonneg]⟩)
lemma z113 (h:log |(NumberField.discr F.K:ℝ)|≤ H):
  ∃ v:𝓞 F.K,ℚ⟮(v:F.K)⟯=⊤∧∀ σ,‖emb σ v‖≤ exp (3*H+10):= by
 let n:= (NumberField.discr F.K).natAbs
 have hn:0 < n:= Int.natAbs_pos.mpr (discr_ne_zero _)
 have he:(n:ℝ)=|(NumberField.discr F.K:ℝ)|:= by
  rw [← Int.cast_natCast,show (n:ℤ)=|NumberField.discr F.K| by exact Int.natCast_natAbs _,Int.cast_abs]
 have hh:|NumberField.discr F.K|≤(n:ℤ):= by rw [Int.natCast_natAbs]
 obtain ⟨v,hv,hg⟩:= generator F (minkowskiBound_lt_boundOfDiscBdd hh)
 exact ⟨v,hv,fun σ => (hg σ).trans (z119 hn (he.symm ▸ h))⟩
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {x p:ℂ} {H K:ℝ} {m:ℕ} {F:StableField}
variable {v:ℂ} {a e h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
def height (F:StableField) (H:ℝ):= F.degree*(3*H+10)
set_option maxHeartbeats 1600000 in
lemma frame (h:log |(NumberField.discr F.K:ℝ)|≤ H):
  Nonempty (Frame F (height F H)):= by
 obtain ⟨v,hv,hg⟩:= z113 h
 have hi:IsIntegral ℚ (v:F.K):= Algebra.IsIntegral.isIntegral _
 have he:Algebra.adjoin ℚ {(v:F.K)}=⊤:= by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
   hv,IntermediateField.top_toSubalgebra]
 let p:= PowerBasis.ofAdjoinEqTop hi he
 let e:Fin p.dim ≃ Idx F:= finCongr p.finrank.symm
 have hH:= (z77 _).trans h
 refine ⟨⟨fun i => v^(e.symm i).val,p.basis.reindex e,?_,?_⟩⟩
 ·intro i
  rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen=(v:F.K) from
   PowerBasis.ofAdjoinEqTop_gen hi he]
  simp
 intro i
 apply mem_box.mpr
 intro σ
 rw [map_pow,norm_pow]
 refine (a9 (a38 _) (hg σ) _).trans ?_
 rw [← a20,height,a4]
 have ht:(e.symm i).val≤ F.degree:= (e.symm i).isLt.le.trans_eq p.finrank.symm
 gcongr
variable (B₀:Frame F a)
def sumDigit (f:Idx F→ Fin m):𝓞 F.K:=
 ∑ i,((f i).val:𝓞 F.K)*B₀.v i
lemma digit_cast (f:Idx F→ Fin m):
  (sumDigit B₀ f:F.K)=∑ i,((f i).val:ℚ) • B₀.basis i:= by
 have he (i):(algebraMap (𝓞 F.K) F.K) (B₀.v i)=B₀.basis i:= B₀.agrees _
 change algebraMap (𝓞 F.K) F.K (∑ i,_)=_
 rw [map_sum]
 refine a15 rfl fun i _ => ?_
 rw [map_mul,map_natCast,he,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
lemma digit_inj (m:ℕ):Function.Injective (sumDigit B₀ (m:= m)):= by
 intro f g h
 have he:= congrArg (fun x:𝓞 F.K => (x:F.K)) h
 change (sumDigit B₀ f:F.K)=sumDigit B₀ g at he
 rw [digit_cast,digit_cast] at he
 have hi:= Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
 ext i
 exact_mod_cast hi i
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ} {X K:ℝ} {m:ℕ} {F:StableField}
variable {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {v₀:𝓞 F.K}
variable (B₀:Frame F a)
def cube (m:ℕ):= (univ:Finset (Idx F→ Fin m)).image (sumDigit B₀)
lemma card_cube (m:ℕ):(cube B₀ m).card=m^F.degree:= by
 rw [cube,a17 _ (digit_inj B₀ m),a55,Fintype.card_fun]
 simp [Idx]
lemma cube_mem (hx:v₀∈cube B₀ m):
  v₀∈Lattice.box F.K (F.degree*m*exp a):= by
 obtain ⟨f,_,rfl⟩:= a11.mp hx
 apply mem_box.mpr
 intro σ
 rw [sumDigit,map_sum]
 refine (a66 _ _).trans ?_
 calc
  _≤∑ _:Idx F,(m:ℝ)*exp a:= by
   refine a6 fun i _ => ?_
   rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
   exact a25 (a70.mpr (f i).isLt.le) (mem_box.mp (B₀.size i) σ)
     (a38 _) (a69 _)
  _=_:= by rw [a30,a55,nsmul_eq_mul]; simp [Idx,a19]
def allowance (F:StableField) (a:ℝ):= F.degree*(F.degree+2+a)
set_option maxHeartbeats 1600000 in
lemma cube_diff {x y:𝓞 F.K} (hx:x∈cube B₀ m) (hy:y∈cube B₀ m)
  (hm:(m:ℝ)≤ exp (X/F.degree)+1) (hX:0≤ X):
  (Ideal.absNorm (principal (x-y)):ℝ)≤ exp (X+allowance F a):= by
 have he:1≤ exp (X/F.degree):= one_le_exp (by positivity)
 have hf:(F.degree:ℝ)≤ exp (F.degree:ℝ):= by linarith [a3 (F.degree:ℝ)]
 have hn:2*F.degree*m≤ exp (F.degree:ℝ)*exp 2*exp (X/F.degree):= by
  calc
   _≤2*exp (F.degree:ℝ)*(2*exp (X/F.degree)):= by gcongr; linarith
   _=exp (F.degree:ℝ)*(2*2)*exp (X/F.degree):= by ring
   _≤ _:= by gcongr; rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [a3 1]
 have ht:x-y∈Lattice.box F.K (exp (X/F.degree+(F.degree+2+a))):= by
  apply mem_box.mpr
  intro σ
  rw [map_sub]
  have hb:= (norm_sub_le (emb σ x) (emb σ y)).trans
   (a24 (mem_box.mp (cube_mem B₀ hx) σ) (mem_box.mp (cube_mem B₀ hy) σ))
  simp only [exp_add]
  exact hb.trans (by linarith only [a0 hn (exp_pos a).le])
 have hp:(F.degree:ℝ)≠0:= by exact_mod_cast F.degree_pos.ne'
 have h:= z212 ht
 rw [← a20,← StableField.degree,mul_add,mul_div_cancel₀ _ hp] at h
 exact h
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {S:Finset z0} {x y p t:ℂ} {X K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)}
variable {S₀:Finset (𝓞 F.K)}
def hits (S₀:Finset (𝓞 F.K)) (p:Place F.K):=
 S₀.offDiag.filter fun t => t.1 - t.2∈p.asIdeal
lemma lower_nat (S₀:Finset (𝓞 F.K)) (p:Place F.K):
  S₀.card^2≤ Ideal.absNorm p.asIdeal*((hits S₀ p).card+S₀.card):= by
 let:= Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
 let f:= Ideal.Quotient.mk p.asIdeal
 have h:= z59 (S:= S₀) (f:= f) (B:= univ) (fun x _ => mem_univ _)
 rw [a55,← Nat.card_eq_fintype_card] at h
 rw [Ideal.absNorm_apply]
 refine h.trans (Nat.mul_le_mul_left _ ?_)
 have he:z57 S₀ f⊆hits S₀ p ∪ S₀.diag:= by
  intro t ht
  obtain ⟨ht,he⟩:= a2.mp ht
  obtain ⟨h₁,h₂⟩:= a5.mp ht
  by_cases h:t.1=t.2
  ·exact a29 _ (mem_diag.mpr ⟨h₁,h⟩)
  exact a42 _ (a2.mpr ⟨a21.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
 simpa only [diag_card] using (a10 he).trans (card_union_le _ _)
set_option maxHeartbeats 1600000 in
lemma total_log (S₀:Finset (𝓞 F.K)) (I₀:Finset (Place F.K))
  (hs:∀ x∈S₀,∀ y∈S₀,(Ideal.absNorm (principal (x-y)):ℝ)≤ exp X)
  (hp:0≤ X):
  ∑ p∈I₀,log (primeSize p)*(hits S₀ p).card≤ X*S₀.card^2:= by
 simp only [hits,← nsmul_eq_mul',← a30,a35]
 rw [sum_comm]
 calc
  _≤∑ _∈S₀.offDiag,X:= by
   refine a6 fun t ht => ?_
   rw [← a35,← log_prod (fun p _ => (z209 p).ne')]
   apply (a27 (prod_pos fun p _ => z209 p)).mpr
   obtain ⟨h₁,h₂,hne⟩:= a21.mp ht
   refine le_trans ?_ (hs _ h₁ _ h₂)
   simp only [primeSize,← Nat.cast_prod]
   apply a70.mpr
   apply Nat.le_of_dvd (norm_pos (sub_ne_zero.mpr hne))
   exact PrimeCount.z285 fun p h =>
     Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (a2.mp h).2)
  _≤ _:= by
   rw [a30,nsmul_eq_mul,mul_comm X]
   gcongr
   rw [offDiag_card]
   rw [sq]
   exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y p:ℂ} {X Y K:ℝ} {m:ℕ} {F:StableField}
variable {a h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)} {p₀:Place F.K}
variable {S₀:Finset (𝓞 F.K)}
lemma z50 (h:primeSize p₀*(1+T)≤ S₀.card) (hT:0≤ T):
  (log (primeSize p₀) / primeSize p₀)*(S₀.card^2*T)≤
   log (primeSize p₀)*(hits S₀ p₀).card*(1+T):= by
 have hs:(S₀.card:ℝ)^2≤ primeSize p₀*((hits S₀ p₀).card+S₀.card):= by
  unfold primeSize
  exact_mod_cast lower_nat S₀ p₀
 rw [div_mul_eq_mul_div,a39 (z209 _)]
 have hl:= Real.log_pos (z184 p₀)
 have hd:(S₀.card:ℝ)^2*T≤(hits S₀ p₀).card*(1+T)*primeSize p₀:= by
  linarith only [a0 hs (show 0≤1+T by positivity),
   a0 h (a69 (α:= ℝ) S₀.card)]
 simpa only [← a19] using a1 hd hl.le
def logs (I₀:Finset (Place F.K)):= ∑ p∈I₀,log (primeSize p)/primeSize p
set_option maxHeartbeats 1600000 in
lemma weighted (B₀:Frame F a) (hY:1≤ Y) (ha:0≤ a)
  (h:∀ p∈I₀,log (primeSize p)≤ Y):
  logs I₀*√Y≤(Y+√Y+allowance F a)*(1+√Y):= by
 let X:= Y+√Y
 have hX:0≤ X:= by unfold X; positivity
 let m:= ⌈exp (X/F.degree)⌉₊
 let S₀:= cube B₀ m
 have hn:exp X≤ S₀.card:= by
  dsimp [S₀]
  rw [card_cube,a73]
  have hd:(F.degree:ℝ)≠0:= by exact_mod_cast F.degree_pos.ne'
  have hb:= a9 (exp_pos (X/F.degree)).le
   (Nat.le_ceil (exp (X/F.degree))) F.degree
  rwa [← a20,mul_div_cancel₀ _ hd] at hb
 have hl:0 < (S₀.card:ℝ):= (exp_pos _).trans_le hn
 have hm:(m:ℝ)≤ exp (X/F.degree)+1:= (Nat.ceil_lt_add_one (exp_pos _).le).le
 have he:= total_log S₀ I₀ (fun x hx y hy => cube_diff B₀ hx hy hm hX)
  (by unfold allowance; positivity)
 apply a23 _ (pow_pos hl 2)
 rw [a68 (logs _),a19 (logs _),a68 _ (1+√Y)]
 unfold logs
 rw [sum_mul]
 refine le_trans ?_ (a0 he (by positivity:0≤1+√Y))
 rw [sum_mul]
 refine a6 fun p hp => z50 (le_trans ?_ hn) (sqrt_nonneg _)
 rw [show X=Y+√Y from rfl,exp_add]
 exact a25 ((a27 (z209 _)).mp (h _ hp))
  (by linarith [a3 (√Y)]) (by positivity) (exp_pos _).le
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y p:ℂ} {Y K:ℝ} {F:StableField}
variable {a b h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)}
lemma logs_bound (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:allowance F a≤ Z)
  (hY:Z≤ Y) (h:∀ p∈I₀,log (primeSize p)≤ Y):
  logs I₀≤ Y+2*√Y+3*Z:= by
 have hy:= hZ.trans hY
 have hs:= Real.le_sqrt_of_sq_le (show (1:ℝ)^2≤ Y by simpa)
 have he:= weighted B₀ hy ha h
 apply a23 _ (show 0 < √Y by positivity)
 linarith only [he,a0 hz (show 0≤1+√Y by positivity),
  a1 hs (show 0≤ Z by positivity),
  a0 hZ (Real.sqrt_nonneg Y),Real.sq_sqrt (show 0≤ Y by positivity)]
lemma z308 (hb:0 < b) (hy:b≤ Y):
  √b*(1/b - 1/Y)≤2*(1/√b - 1/√Y):= by
 have hY:= hb.trans_le hy
 have h₁:= Real.sqrt_pos_of_pos hb
 have h₂:= Real.sqrt_pos_of_pos hY
 have hg:∀ x y:ℝ,0 < x→0 < y→
   x*(1/x^2 - 1/y^2)≤2*(1/x - 1/y):= by
  intro x y hx hy
  field_simp
  nlinarith [a16 (x-y)]
 simpa only [Real.sq_sqrt hb.le,Real.sq_sqrt hY.le] using hg _ _ h₁ h₂
def gain (Z Y:ℝ):=
 log (Y/Z)+4*(1/√Z - 1/√Y)+3*Z*(1/Z - 1/Y)
lemma transfer (hZ:0 < Z) (hb:Z≤ b) (hy:b≤ Y)
  (hK:K≤ b+2*√b+3*Z):K/b+gain Z b≤ K/Y+gain Z Y:= by
 have hp:= hZ.trans_le hb
 have hY:= hp.trans_le hy
 have he:b*(1/b - 1/Y)≤ log Y - log b:= by
  have ht:= a62 (div_pos hp hY)
  rw [log_div hp.ne' hY.ne'] at ht
  rw [mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
  linarith only [ht]
 have hg:= a0 hK (sub_nonneg.mpr (a54 hp hy))
 unfold gain
 rw [log_div hp.ne' hZ.ne',log_div hY.ne' hZ.ne',div_eq_mul_one_div K,
  div_eq_mul_one_div K Y]
 linarith only [hg,z308 hp hy,he]
end PrimeMass
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {S:Finset z0} {p:ℂ} {H Y K:ℝ} {F:StableField}
variable {a h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)}
set_option maxHeartbeats 1600000 in
lemma z199 (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:allowance F a≤ Z)
  (hY:Z≤ Y) (h:∀ p∈I₀,Z≤ log (primeSize p)∧log (primeSize p)≤ Y):
  ∑ p∈I₀,1 / primeSize p≤ logs I₀/Y+gain Z Y:= by
 have h₀:0 < Z:= by positivity
 induction I₀ using Finset.strongInductionOn generalizing Y with
 | _ S ih =>
  by_cases he:S.Nonempty
  ·obtain ⟨p,hp,hm⟩:= exists_max_image S (fun p => log (primeSize p)) he
   obtain ⟨hl,hu⟩:= h p hp
   have hi:= ih _ (erase_ssubset hp) hl (fun q hq => by
     have hq':= (mem_erase.mp hq).2
     exact ⟨(h _ hq').1,hm _ hq'⟩)
   refine le_trans ?_ (transfer h₀ hl hu (logs_bound B₀ ha hZ hz hl hm))
   have hd:logs S=logs (S.erase p)+log (primeSize p)/primeSize p:=
     (sum_erase_add S (fun q => log (primeSize q)/primeSize q) hp).symm
   rw [← sum_erase_add S _ hp,hd,add_div,div_right_comm _ (primeSize p),
     div_self (h₀.trans_le hl).ne']
   linarith
  rw [not_nonempty_iff_eq_empty.mp he,a64,logs,a64,zero_div,zero_add,
   ← show gain Z Z=0 by simp [gain,h₀.ne']]
  simpa only [zero_div,zero_add] using
   transfer h₀ (le_refl Z) hY (K:= 0) (by positivity)
def threshold (F:StableField) (H:ℝ):= allowance F (height F H)
set_option maxHeartbeats 1600000 in
lemma mertens (hd:log |(NumberField.discr F.K:ℝ)|≤ H)
  (hZ:1≤ Z) (hz:threshold F H≤ Z) (hY:Z≤ Y)
  (h:∀ p∈I₀,Z≤ log (primeSize p)∧log (primeSize p)≤ Y):
  ∑ p∈I₀,1 / primeSize p≤ log (Y/Z)+13:= by
 obtain ⟨B₀⟩:= frame hd
 have hH:= (z77 _).trans hd
 have ha:0≤ height F H:= by unfold height; positivity
 refine (z199 B₀ ha hZ hz hY h).trans ?_
 have h₁:0 < Z:= by positivity
 have h₂:= h₁.trans_le hY
 have hs:= Real.le_sqrt_of_sq_le (show (1:ℝ)^2≤ Z by simpa)
 have he:logs I₀/Y≤6:= by
  rw [a39 h₂]
  have ht:= logs_bound B₀ ha hZ hz hY (fun p hp => (h _ hp).2)
  have hg:= hs.trans (Real.sqrt_le_sqrt hY)
  nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
 have hf:1 / √Z≤1:= (a39 (by positivity:0 < √Z)).mpr (by simpa)
 unfold gain
 rw [mul_sub (3*Z),a19 (3:ℝ),mul_one_div_cancel h₁.ne']
 linarith only [he,hf,show 0≤3*Z*(1/Y) by positivity,show 0≤1/√Y by positivity]
end PrimeMass
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable (F)
def bar:F.K ≃ₐ[ℚ] F.K:=
 (RingEquiv.ofBijective F.conjHom F.z62.bijective).toRatAlgEquiv
def Nonreal:= bar F≠1
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {z:ℂ} {K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
def overlap (z:𝓞 F.K):= principal z ⊔ principal (F.flip z)
lemma z177 {I:Ideal (𝓞 L₀)} (h:I≠0):Ideal.absNorm I≠0:=
 mt Ideal.absNorm_eq_zero_iff.mp h
lemma overlap_ne (hv:v₀≠0):overlap v₀≠0:= by
 intro h
 apply z213.mpr hv
 exact le_bot_iff.mp ((le_sup_left:principal v₀≤ overlap v₀).trans_eq h)
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {R K:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J':Ideal (𝓞 L₀)}
def logN (I:Ideal (𝓞 L₀)):= log (Ideal.absNorm I)
def delta (K:Type) [Field K] [NumberField K]:= log |(NumberField.discr K:ℝ)|
def deg (K:Type) [Field K] [NumberField K]:ℝ:= Module.finrank ℚ K
lemma exp_logN (hi:I≠0):exp (logN I)=Ideal.absNorm I:=
 exp_log (by exact_mod_cast Nat.pos_of_ne_zero (z177 hi))
lemma z152 (hi:I≠0):0≤ logN I:=
 a63 (by exact_mod_cast Nat.pos_of_ne_zero (z177 hi))
lemma logN_mul (hi:I≠0) (hj:J'≠0):logN (I*J')=logN I+logN J':= by
 apply exp_injective
 rw [exp_logN (a32 hi hj),exp_add,exp_logN hi,exp_logN hj,map_mul,a72]
lemma exp_delta (K:Type) [Field K] [NumberField K]:exp (delta K)=|(NumberField.discr K:ℝ)|:=
 exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
lemma deg_pos (K:Type) [Field K] [NumberField K]:0 < deg K:= by
 unfold deg
 exact_mod_cast Module.finrank_pos (R:= ℚ) (M:= K)
def frac (hi:I≠0):(FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ:=
 Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
set_option maxHeartbeats 1600000 in
lemma z165 (hi:I≠0):
  (minkowskiBound L₀ (frac hi)).toReal < exp (logN I+delta L₀ / 2+2*deg L₀):= by
 have hv:= covolume_idealLattice L₀ (frac hi)
 rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
  MeasureTheory.measureReal_def] at hv
 have hf:FractionalIdeal.absNorm (frac hi).val=(Ideal.absNorm I:ℚ):=
  FractionalIdeal.coeIdeal_absNorm _
 rw [hf,Rat.cast_natCast] at hv
 rw [minkowskiBound,ENNReal.toReal_mul,ENNReal.toReal_pow,mixedEmbedding.finrank,
  ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
 have h1:= Nat.pos_of_ne_zero (z177 hi)
 have h2:= abs_pos.mpr (Int.cast_ne_zero (α:= ℝ) |>.mpr (discr_ne_zero L₀))
 refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
 ·apply a0 _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
 have hp:= deg_pos L₀
 have he:(2:ℝ)^Module.finrank ℚ L₀≤ exp (deg L₀):= by
  refine (a9 (by norm_num) (by linarith [a3 1]:
   (2:ℝ)≤ exp 1) _).trans_eq ?_
  rw [← a20,mul_one]; rfl
 exact he.trans_lt (exp_lt_exp.mpr (by linarith))
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {y:ℂ}
variable {u w:ℂ} {e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I:Ideal (𝓞 L₀)}
set_option maxHeartbeats 1600000 in
lemma z269 (hi:I≠0) (f:InfinitePlace L₀→ℝ)
  (hs:logN I+delta L₀/2+2*deg L₀≤∑ w,(w.mult:ℝ)*f w):
  ∃ y∈I,y≠0∧∀ w:InfinitePlace L₀,w (y:L₀)≤ exp (f w):= by
 let g (w:InfinitePlace L₀):ℝ≥0:= ⟨exp (f w),(exp_pos _).le⟩
 have hv:minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g):= by
  rw [convexBodyLT_volume]
  have he:(1:ℝ≥0∞)≤ convexBodyLTFactor L₀:= by
   exact_mod_cast one_le_convexBodyLTFactor L₀
  refine a46 ?_ (a50 (by simp) he)
  rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
   ENNReal.coe_toReal,NNReal.coe_prod]
  refine (z165 hi).trans_le ((a4.mpr hs).trans_eq ?_)
  rw [exp_sum]
  exact prod_congr rfl fun w _ => by rw [a20,NNReal.coe_pow]; rfl
 obtain ⟨u,hu,h₀,h⟩:= exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
 obtain ⟨y,hy,rfl⟩:= (FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I:= I)).mp hu
 exact ⟨y,hy,fun e => h₀ (by rw [e,map_zero]),fun w => (h w).le⟩
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ} {K:ℝ} {F:StableField}
variable {e:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K→+*ℂ}
namespace z2
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {v₁:𝓞 L₀}
def ell (σ:L₀→+*ℂ) (x:𝓞 L₀):= log ‖emb σ x‖
lemma ell_pos (σ:L₀→+*ℂ) (hv:v₁≠0):0 < ‖emb σ v₁‖:=
 norm_pos_iff.mpr (fun e => hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
  (e.trans (map_zero (emb σ)).symm)))
lemma ell_sum (hv:v₁≠0):∑ σ:L₀→+*ℂ,ell σ v₁=logN (principal v₁):= by
 rw [logN,z131,log_prod (fun σ _ => (ell_pos σ hv).ne')]
 rfl
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
lemma flip_ne (hz:v₀≠0):F.flip v₀≠0:= F.flip.map_ne_zero_iff.mpr hz
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {z:ℂ} {K:ℝ} {F:StableField}
variable {u:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
def Spins (z:𝓞 F.K) (u:ℂ):Prop:= F.evalC z=u*F.evalC (F.flip z)
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {x:ℂ} {c:z0} {N:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v w γ:ℂ} {h:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
namespace Packing
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {b₀:Module.Basis ι ℤ M₀}
def generated (S₀:Finset M₀):= Submodule.span ℤ (S₀:Set M₀)
def z306 (S₀:Finset M₀) (x:S₀):generated S₀:=
 ⟨x.val,Submodule.subset_span x.property⟩
lemma spans (S₀:Finset M₀):
  Submodule.span ℤ (Set.range (z306 S₀))=⊤:= by
 apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
 rw [Submodule.map_subtype_top,Submodule.map_span,← Set.range_comp]
 change Submodule.span ℤ (Set.range (Subtype.val:S₀→ M₀))=_
 rw [Subtype.range_val]
 rfl
set_option maxHeartbeats 1600000 in
lemma z93 (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (generated S₀)=Module.finrank ℤ M₀):
  ∃ v:ι→ S₀,b₀.det (fun i => (v i).val)≠0:= by
 by_contra! h
 let N:= generated S₀
 have he:Module.finrank ℤ N=Fintype.card ι:= hg.trans (Module.finrank_eq_card_basis b₀)
 let bN:= (Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
 let c:= b₀.det.toMultilinearMap.compLinearMap (M₁:= fun _ => N) (fun _ => N.subtype)
 have hz:c=0:= MultilinearMap.ext_of_span_eq_top
  (γ:= fun _:ι => S₀) (g:= fun {_} => z306 S₀) (fun _ => spans S₀) h
 have hf:= congrArg (fun f:MultilinearMap ℤ (fun _:ι => N) ℤ => f bN) hz
 change b₀.det (Subtype.val ∘ bN)=0 at hf
 let:= N.finiteQuotientOfFreeOfRankEq hg
 have hn:0 < Nat.card (M₀ ⧸ N):= Nat.card_pos
 rw [← Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
 exact (lt_irrefl _ hn)
lemma max_tuple (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (generated S₀)=Module.finrank ℤ M₀):
  ∃ v:ι→ M₀,(∀ i,v i∈S₀)∧b₀.det v≠0∧
   ∀ i,∀ x∈S₀,|b₀.det (Function.update v i x)|≤|b₀.det v|:= by
 obtain ⟨v,hv⟩:= z93 b₀ hg
 obtain ⟨w,_,hw⟩:= exists_max_image (univ:Finset (ι→ S₀))
  (fun v => |b₀.det (fun i => (v i).val)|) ⟨v,mem_univ _⟩
 refine ⟨fun i => (w i).val,fun i => (w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
 ·exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
 have he:Function.update (fun i => (w i).val) i x =
   fun j => (Function.update w i ⟨x,hx⟩ j).val:= by
  ext j
  by_cases h:j=i <;> simp [h]
 rw [he]
 exact hw _ (mem_univ _)
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ} {c:z0} {K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {a h:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
namespace Packing
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {b₀:Module.Basis ι ℤ M₀} {x₀ y₀:M₀} {v₀:ι→ M₀}
lemma coord (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) (a:ι→ℤ) (i:ι):
  b₀.det (Function.update v i (∑ j,a j • v j))=a i*b₀.det v:= by
 rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
  AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
 intro j _ h
 rw [AlternatingMap.map_update_smul,
  b₀.det.map_eq_zero_of_eq _ (i:= j) (j:= i) (by simp [h]) h,smul_zero]
lemma z126 (hb:b₀.det v₀≠0):LinearIndependent ℤ v₀:= by
 refine Fintype.linearIndependent_iff.mpr ?_
 intro a ha i
 have he:= coord b₀ v₀ a i
 rw [ha,AlternatingMap.map_update_zero] at he
 exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v:ι→ M₀) (i:ι):= (3:ℤ) • v i
lemma triple_det (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀):
  b₀.det (triple v)=3^Fintype.card ι*b₀.det v:= by
 unfold triple
 rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
  a58,a55,smul_eq_mul]
lemma separated (hb:b₀.det v₀≠0)
  (h:∀ i,∀ x∈S₀,|b₀.det (Function.update v₀ i x)|≤|b₀.det v₀|)
  (hx:x₀∈S₀) (hy:y₀∈S₀)
  (hd:x₀-y₀∈Submodule.span ℤ (Set.range (triple v₀))):
  x₀=y₀:= by
 obtain ⟨c,hc⟩:= (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
 simp only [triple,smul_smul] at hc
 have hz (i:ι):c i=0:= by
  have he:= coord b₀ v₀ (fun j => c j*3) i
  rw [hc,AlternatingMap.map_update_sub] at he
  have hu:= (abs_sub _ _).trans (a24 (h i x₀ hx) (h i y₀ hy))
  rw [he,abs_mul,abs_mul,a49 (by norm_num:(0:ℤ)≤3)] at hu
  by_contra hn
  nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
 apply sub_eq_zero.mp
 simpa [hz] using hc.symm
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ} {H N K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
namespace Packing
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀} {b₀:Module.Basis ι ℤ M₀} {v₀:ι→ M₀}
set_option maxHeartbeats 1600000 in
lemma count_rel {N:Submodule ℤ M₀} (hl:N≤ A₀) (hn:N.toAddSubgroup.index≠0)
  (ha:∀ x∈S₀,x∈A₀) (he:∀ x∈S₀,∀ y∈S₀,x-y∈N→ x=y):
  S₀.card*A₀.toAddSubgroup.index≤ N.toAddSubgroup.index:= by
 let K:= A₀.toAddSubgroup
 let H:= N.toAddSubgroup
 have eq:= AddSubgroup.relIndex_mul_index (show H≤ K from hl)
 have ht:H.relIndex K≠0:= left_ne_zero_of_mul (eq.symm ▸ hn:H.relIndex K*K.index≠0)
 let:= Nat.finite_of_card_ne_zero (α:= K ⧸ H.addSubgroupOf K) ht
 let f (x:S₀):K:= ⟨x.val,ha _ x.property⟩
 have hi:Function.Injective (fun x:S₀ => (↑(f x):K ⧸ H.addSubgroupOf K)):= by
  intro x y hh
  exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
 have hu:S₀.card≤ H.relIndex K:= by
  have H₁:= Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:= S₀),Fintype.card_coe] at H₁
  exact H₁
 exact (Nat.mul_le_mul_right _ hu).trans_eq eq
lemma z127 (h:b₀.det v₀≠0):
  (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index=(b₀.det v₀).natAbs:= by
 have he:= Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (z126 h))
 have hh:Subtype.val ∘ (Module.Basis.span (z126 h))=v₀:= by
  funext i
  rw [Function.comp_apply,Module.Basis.span_apply]
 rw [hh] at he
 exact he.symm
lemma pack_full (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (generated S₀)=Module.finrank ℤ M₀)
  (ha:∀ x∈S₀,x∈A₀):
  ∃ v:ι→ M₀,(∀ i,v i∈S₀)∧
   S₀.card*A₀.toAddSubgroup.index≤3^Fintype.card ι*(b₀.det v).natAbs:= by
 obtain ⟨v,hv,hb,h⟩:= max_tuple b₀ hg
 have:b₀.det (triple v)≠0:= by rw [triple_det]; exact a32 (by positivity) hb
 have hn:Submodule.span ℤ (Set.range (triple v))≤ A₀:= by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact A₀.smul_mem _ (ha _ (hv i))
 have hi:= z127 this
 have he:= count_rel hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
  (fun _ hx _ hy => separated hb h hx hy)
 rw [hi,triple_det,Int.natAbs_mul,Int.natAbs_pow] at he
 exact ⟨v,hv,he⟩
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y z:ℂ} {H K:ℝ} {m:ℕ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
namespace Packing
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀}
set_option maxHeartbeats 1600000 in
lemma pack_thin (hm:1≤ m) (hg:Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
  (ha:∀ x∈S₀,x∈A₀)
  (he:∀ x∈S₀,∀ y∈S₀,∀ z∈A₀,x-y=m • z→ x=y):
  S₀.card≤ m^(Module.finrank ℤ M₀-1):= by
 let H:= generated S₀
 have hl:H≤ A₀:= Submodule.span_le.mpr (fun x hx => ha _ hx)
 let K:AddSubgroup H:= (nsmulAddMonoidHom m).range
 have hk:K.index=m^Module.finrank ℤ H:= AddSubgroup.index_range_nsmul _ _
 have hn:K.index≠0:= hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
 let:= Nat.finite_of_card_ne_zero (α:= H ⧸ K) hn
 have hi:Function.Injective (fun x:S₀ => (↑(z306 S₀ x):H ⧸ K)):= by
  intro x y h
  obtain ⟨z,hz⟩:= QuotientAddGroup.eq_iff_sub_mem.mp h
  apply Subtype.ext
  apply he _ x.property _ y.property z.val (hl z.property)
  exact congrArg Subtype.val hz.symm
 have he':= Nat.card_le_card_of_injective _ hi
 rw [Nat.card_eq_fintype_card (α:= S₀),Fintype.card_coe] at he'
 exact (show S₀.card≤ K.index from he').trans (hk.le.trans
  (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K→+*ℂ}
namespace z2
open scoped IntermediateField
namespace Packing
abbrev Id (K:Type) [Field K]:= K→+*ℂ
def fullBasis (K:Type) [Field K] [NumberField K]:
  Module.Basis (Id K) ℤ (𝓞 K):=
 (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
  rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
   RingOfIntegers.rank,Embeddings.card]))
def cols (v:Id L₀→𝓞 L₀):Matrix (Id L₀) (Id L₀) ℂ:=
 Matrix.of fun i σ => emb σ (v i)
lemma discr_cast (v:ι→𝓞 L₀):
  (Algebra.discr ℤ v:ℚ)=Algebra.discr ℚ (fun i => (v i:L₀)):= by
 have he:(Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
   Algebra.traceMatrix ℚ (fun i => (v i:L₀)):= by
  ext i j
  change (Algebra.trace ℤ (𝓞 L₀) (v i*v j):ℚ)=_
  rw [trace_cast,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  rfl
 rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
 rfl
lemma det_eq (v:Id L₀→𝓞 L₀):
  ‖(cols v).det‖=((fullBasis L₀).det v).natAbs*exp (delta L₀/2):= by
 have ht:= Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
  (fun i => (v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
 have hc:= Algebra.discr_of_matrix_vecMul (fullBasis L₀) ((fullBasis L₀).toMatrix v)
 rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,← Module.Basis.det_apply] at hc
 rw [← discr_cast,hc] at ht
 have hh:(cols v).det^2=(((fullBasis L₀).det v:ℂ)^2*(NumberField.discr L₀:ℂ)):= by
  simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
  exact ht.symm
 rw [← sq_eq_sq₀ (by positivity) (by positivity),← norm_pow,hh,
  norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
  mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,exp_delta]
 simp
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ} {X K:ℝ} {F:StableField}
variable {v:ℂ} {h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K→+*ℂ}
namespace z2
open scoped IntermediateField
namespace Packing
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
set_option maxHeartbeats 1600000 in
lemma det_bound {v:Id L₀→𝓞 L₀} (h:∀ i σ,‖emb σ (v i)‖≤ exp (f σ)):
  ‖(cols v).det‖≤ exp (deg L₀^2+∑ σ,f σ):= by
 rw [Matrix.det_apply',exp_add,exp_sum]
 refine (a66 _ _).trans ?_
 calc
  _≤∑ _:Equiv.Perm (Id L₀),∏ σ,exp (f σ):= by
   refine a6 fun σ _ => ?_
   have hs:‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1:= by
     rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
   rw [norm_mul,hs,one_mul,norm_prod]
   exact prod_le_prod (fun _ _ => a38 _) fun i _ => h _ _
  _≤ _:= by
   rw [a30,nsmul_eq_mul,a55,Fintype.card_perm,Embeddings.card]
   gcongr
   refine (a70.mpr (Nat.factorial_le_pow _)).trans ?_
   rw [a73]
   have hp:deg L₀≤ exp (deg L₀):= by linarith [a3 (deg L₀)]
   exact (a9 (deg_pos L₀).le hp _).trans_eq (by rw [← a20,sq]; rfl)
def Contained (I:Ideal (𝓞 L₀)) (S₀:Finset (𝓞 L₀)) (f:Id L₀→ℝ):=
 ∀ x∈S₀,x∈I∧∀ σ,‖emb σ x‖≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma box_full (hi:I≠0) (hs:Contained I S₀ f) (hx:∑ σ,f σ≤ logN I+X)
  (h:Module.finrank ℤ (generated S₀)=Module.finrank ℤ (𝓞 L₀)):
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):= by
 obtain ⟨v,hv,hc⟩:= pack_full (fullBasis L₀) h (A₀:= I.restrictScalars ℤ)
  (fun x hx => (hs _ hx).1)
 rw [Embeddings.card] at hc
 have hp:(S₀.card:ℝ)*Ideal.absNorm I≤
   3^Module.finrank ℚ L₀*((fullBasis L₀).det v).natAbs:= by
  rw [Ideal.absNorm_apply]
  exact_mod_cast hc
 have hb:= det_bound (v:= v) (fun i σ => (hs _ (hv i)).2 σ)
 have h3:(3:ℝ)^Module.finrank ℚ L₀≤ exp (2*deg L₀):= by
  refine (a9 (by norm_num) (show (3:ℝ)≤ exp 2 by
   linarith [a3 2]) _).trans_eq ?_
  rw [← a20,mul_comm]; rfl
 apply a23 _ (exp_pos (logN I))
 apply a23 _ (exp_pos (delta L₀/2))
 calc
  _≤3^Module.finrank ℚ L₀*‖(cols v).det‖:= by
   rw [det_eq,← a19,exp_logN hi]
   exact a0 hp (exp_pos _).le
  _≤ exp (2*deg L₀)*exp (deg L₀^2+∑ σ,f σ):=
   a25 h3 hb (a38 _) (exp_pos _).le
  _≤ _:= by simp only [← exp_add,a4]; linarith
end Packing
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y z:ℂ} {s:Segment} {X K:ℝ} {m:ℕ} {F:StableField}
variable {v:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K→+*ℂ}
namespace z2
open scoped IntermediateField
namespace Packing
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
lemma norm_ideal {v:𝓞 L₀} (hv:v≠0) (hi:v∈I):
  (Ideal.absNorm I:ℝ)≤∏ σ:Id L₀,‖emb σ v‖:= by
 rw [← z131]
 apply a70.mpr
 exact Nat.le_of_dvd (z9.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1600000 in
lemma z252 (hi:I≠0) (hs:Contained I S₀ f) (hx:∑ σ,f σ≤ logN I+X)
  (hm:3*exp (X/deg L₀)≤ m) (x:𝓞 L₀) (h₁:x∈S₀) (y:𝓞 L₀) (h₂:y∈S₀)
  (z:𝓞 L₀) (hz:z∈I) (he:x-y=m • z):x=y:= by
 by_contra hne
 have hz':z≠0:= by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
 have hu (σ:Id L₀):exp (X/deg L₀)*‖emb σ z‖ < exp (f σ):= by
  have ht:= (norm_sub_le (emb σ x) (emb σ y)).trans
   (a24 ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
  rw [← map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  linarith only [ht,a0 hm (a38 (emb σ z)),exp_pos (f σ)]
 have ht:= prod_lt_prod_of_nonempty (s:= univ)
  (fun σ _ => mul_pos (exp_pos (X/deg L₀)) (ell_pos σ hz')) (fun σ _ => hu σ) univ_nonempty
 rw [prod_mul_distrib,a58,a55,Embeddings.card,← a20,← exp_sum,
  show (Module.finrank ℚ L₀:ℝ)=deg L₀ from rfl,mul_div_cancel₀ _ (deg_pos L₀).ne'] at ht
 have hh:= ht.trans_le (a4.mpr hx)
 rw [exp_add,exp_logN hi,mul_comm _ (exp X)] at hh
 exact hh.not_ge (a1 (norm_ideal hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
lemma box_bound (hi:I≠0) (hs:Contained I S₀ f) (hx:∑ σ,f σ≤ logN I+X)
  (hl:deg L₀*delta L₀/2≤ X):
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):= by
 rcases (generated S₀).finrank_le.eq_or_lt with hh|hh
 ·exact box_full hi hs hx hh
 have hd:= deg_pos L₀
 have hd':1≤ Module.finrank ℚ L₀:= Module.finrank_pos
 have hx':delta L₀/2≤ X/deg L₀:= (le_div_iff₀ hd).mpr (by linarith)
 have he:= one_le_exp (le_trans (div_nonneg (PrimeMass.z77 L₀) (by norm_num)) hx')
 let m:= ⌈3*exp (X/deg L₀)⌉₊
 have hm:3*exp (X/deg L₀)≤ m:= Nat.le_ceil _
 have hm':1≤ m:= by exact_mod_cast (show (1:ℝ)≤ m by linarith)
 have hk:(m:ℝ)≤ exp (2+X/deg L₀):= by
  have hu:(4:ℝ)≤ exp 2:= by
   rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [a3 1]
  rw [exp_add]
  exact (Nat.ceil_lt_add_one (by positivity:0≤3*exp (X/deg L₀))).le.trans
   (by linarith only [he,a0 hu (exp_pos (X/deg L₀)).le])
 have hb:= pack_thin hm' hh (A₀:= I.restrictScalars ℤ) (fun x hx => (hs _ hx).1)
  (z252 hi hs hx hm)
 rw [RingOfIntegers.rank] at hb
 refine (a70.mpr hb).trans ?_
 rw [a73]
 refine (a9 (a69 _) hk _).trans ?_
 rw [← a20,Nat.cast_sub hd',a74,a4]
 change (deg L₀-1)*(2+X/deg L₀)≤ _
 linarith only [mul_div_cancel₀ X hd.ne',hx',a16 (deg L₀)]
end Packing
end z2
end z3.z9
end
end
section
section
open Finset NumberField
open scoped Classical
namespace z3.Lattice
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
lemma z264 {J:NZ K} {I:Ideal (𝓞 K)} (hd:I ∣ J.val):
  (Ideal.absNorm I:ℝ)≤ sizeI J:=
 a70.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
  (map_dvd Ideal.absNorm hd))
lemma ord_log_le (J:NZ K) (p:Place K):
  (ord p J.val:ℝ)*Real.log (primeSize p)≤ Real.log (sizeI J):= by
 have hh:= z264 (J:= J) (pow_multiplicity_dvd p.asIdeal J.val)
 rw [map_pow,a73] at hh
 rw [← Real.log_pow]
 exact Real.log_le_log (pow_pos (z209 _) _) hh
def large (J:NZ K) (Y:ℝ):= (places K (sizeI J)).filter
 (fun p => Y < Real.log (primeSize p)∧p.asIdeal ∣ J.val)
lemma mem_large {p:Place K} {J:NZ K} {Y:ℝ}:
  p∈large J Y ↔ Y < Real.log (primeSize p)∧p.asIdeal ∣ J.val:= by
 rw [large,a2,mem_places]
 exact ⟨And.right,fun h => ⟨z264 h.2,h⟩⟩
lemma card_large {J:NZ K} {Y:ℝ} {m:ℕ} (hy:0 < Y)
  (h:Real.log (sizeI J)≤ m*Y):(large J Y).card≤ m:= by
 have hf:(large J Y).filter (fun p => p.asIdeal ∣ J.val)=large J Y:=
  filter_true_of_mem (fun p hp => (mem_large.mp hp).2)
 have hh:= z280 J (large J Y)
 rw [hf] at hh
 have ha:= a6 (s:= large J Y) (fun p hp => (mem_large.mp hp).1.le)
 rw [a30,nsmul_eq_mul] at ha
 exact a70 (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))
end z3.Lattice
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {p:ℂ} {c:z0} {J K:ℝ} {k:ℕ}
variable {e h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
namespace z1
variable {P₀:Finset (Place L₀)} {p₀:Place L₀} {A₀:Finset (Ideal (𝓞 L₀))} {I J':Ideal (𝓞 L₀)}
def Supported (P₀:Finset (Place L₀)) (I:Ideal (𝓞 L₀)):Prop:=
 I≠0∧∀ p:Place L₀,p.asIdeal ∣ I→ p∈P₀
lemma Supported.vanish (hi:Supported P₀ I) (hp:p₀ ∉ P₀):
  ord p₀ I=0:= multiplicity_eq_zero.mpr (mt (hi.2 _) hp)
lemma Supported.fact (hi:Supported P₀ I):∏ p∈P₀,p.asIdeal^ord p I=I:= by
 refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
 intro p hp
 by_contra hn
 exact hp (by simp only [hi.vanish hn,pow_zero])
lemma Supported.cost (hi:Supported P₀ I):
  logN I=∑ p∈P₀,(ord p I:ℝ)*log (primeSize p):= by
 have he:= congrArg (fun J:Ideal (𝓞 L₀) => (Ideal.absNorm J:ℝ)) hi.fact
 simp only [map_prod,map_pow,Nat.cast_prod,a73] at he
 rw [logN,← he,log_prod]
 ·simp only [log_pow,primeSize]
 exact fun p _ => pow_ne_zero _ (z209 p).ne'
lemma Supported.restr (hi:Supported P₀ I) (hj:Supported P₀ J')
  (he:∀ p∈P₀,ord p I=ord p J'):I=J':= by
 rw [← hi.fact,← hj.fact]
 exact prod_congr rfl fun p hp => by rw [he p hp]
set_option maxHeartbeats 1600000 in
lemma euler (h:∀ I∈A₀,Supported P₀ I) (f:Place L₀→ℕ→ℝ)
  (hf:∀ p i,0≤ f p i) (g:Place L₀→ℝ) (hg:∀ p∈P₀,
   ∀ k,∑ i∈range k,f p i≤ g p):
  ∑ I∈A₀,∏ p∈P₀,f p (ord p I)≤∏ p∈P₀,g p:= by
 let K:= A₀.sup fun I => P₀.sup fun p => ord p I
 let tag (I:Ideal (𝓞 L₀)) (p:P₀):= ord p.val I
 have ht:Set.InjOn tag A₀:= by
  intro I hi J hj e
  exact (h I hi).restr (h J hj) fun p hp => congrFun e ⟨p,hp⟩
 let weight (c:P₀→ℕ):= ∏ p,f p.val (c p)
 have he:∑ I∈A₀,∏ p∈P₀,f p (ord p I)=∑ c∈A₀.image tag,weight c:= by
  rw [a67 ht]
  exact a15 rfl fun I _ => prod_attach P₀ (fun p => f p (ord p I)) |>.symm
 rw [he,← prod_attach P₀ g]
 have hs:A₀.image tag⊆Fintype.piFinset (fun _:P₀ => range (K+1)):= by
  intro c hc
  obtain ⟨I,hi,rfl⟩:= a11.mp hc
  apply Fintype.mem_piFinset.mpr
  intro p
  exact mem_range.mpr (Nat.lt_succ_of_le
   ((Finset.le_sup (f:= fun q => ord q I) p.property).trans (Finset.le_sup (f:= fun J => P₀.sup fun q => ord q J) hi)))
 refine (a7 hs (fun _ _ _ => prod_nonneg fun _ _ => hf _ _)).trans ?_
 have hprod:= prod_univ_sum (fun _:P₀ => range (K+1)) (fun p i => f p.val i)
 rw [← hprod]
 exact prod_le_prod (fun _ _ => a51 fun _ _ => hf _ _) (fun p _ => hg _ p.property _)
end z1
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {X:ℝ} {k:ℕ}
variable {a h Z:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
namespace z1
variable {P₀:Finset (Place L₀)} {A₀:Finset (Ideal (𝓞 L₀))} {I:Ideal (𝓞 L₀)}
def debt (a:ℝ) (p:Place L₀):= 1/(exp (a*log (primeSize p))-1)
lemma log_prime (p:Place L₀):1/2≤ log (primeSize p):=
 (show 1/2≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
  (a34 (by norm_num) (z310 p))
lemma debt_pos (ha:0 < a) (p:Place L₀):0 < debt a p:= by
 have hp:= Real.log_pos (z184 p)
 exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha hp)))
lemma geo_bound (hz:0 < Z) (k:ℕ):
  ∑ j∈range k,exp (-Z)^j≤ exp (1/(exp Z-1)):= by
 have h₁:= sub_pos.mpr (one_lt_exp_iff.mpr hz)
 have h₂:= sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
 have h:= geom_sum_mul_neg (exp (-Z)) k
 refine le_trans ?_ (a3 _)
 apply a23 _ h₂
 rw [h]
 refine (sub_le_self _ (by positivity)).trans_eq ?_
 rw [exp_neg]
 have he:= exp_pos Z
 field_simp
 <;> ring
lemma z117 (hs:∀ I∈A₀,Supported P₀ I) (ha:0 < a):
  ∑ I∈A₀,exp (-a*logN I)≤ exp (∑ p∈P₀,debt a p):= by
 let f (p:Place L₀) (j:ℕ):= exp (-(a*log (primeSize p)))^j
 have hg:∀ p∈P₀,∀ k,∑ i∈range k,f p i≤ exp (debt a p):=
  fun p _ k => geo_bound (mul_pos ha (Real.log_pos (z184 p))) k
 rw [exp_sum]
 refine le_trans ?_ (euler hs f (fun _ _ => pow_nonneg (exp_pos _).le _) _ hg)
 refine a6 fun I hI => le_of_eq ?_
 rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
 exact prod_congr rfl fun p _ => by unfold f; rw [← a20]; congr 1; ring
lemma z307 (hs:∀ I∈A₀,Supported P₀ I) (ha:0 < a)
  (hx:∀ I∈A₀,logN I≤ X):
  (A₀.card:ℝ)≤ exp (a*X+∑ p∈P₀,debt a p):= by
 rw [exp_add]
 refine le_trans ?_ (a1 (z117 hs ha) (exp_pos _).le)
 rw [Finset.mul_sum]
 calc
  _=∑ _∈A₀,(1:ℝ):= by simp
  _≤ _:= a6 fun I hi => by
   rw [← exp_add]
   exact one_le_exp (by linarith only [a1 (hx I hi) ha.le])
end z1
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {Y:ℝ} {n:ℕ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
namespace z1
variable {P₀:Finset (Place L₀)}
open z3.z5
lemma z136 (h:∀ p∈P₀,Y≤ log (prime p)∧log (prime p)≤2*Y)
  (hy:0≤ Y):∑ p∈P₀,(prime p:ℝ)⁻¹≤4*deg L₀:= by
 refine (Levels.z171 P₀).weight (deg_pos L₀).le (one_le_exp hy)
  (fun p _ => natPrime p) fun p hp => ?_
 have h0:(0:ℝ) < prime p:= by exact_mod_cast (natPrime p).pos
 rw [sq,← exp_add,← two_mul]
 exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(a27 h0).mp (h p hp).2⟩
lemma z274 (n:ℕ) (h:∀ p∈P₀,log (prime p)≤(1/2)*2^n):
  ∑ p∈P₀,(prime p:ℝ)⁻¹≤ n*(4*deg L₀):= by
 induction n generalizing P₀ with
 | zero =>
  have he:P₀=∅:= eq_empty_of_forall_notMem (fun p hp => by
   have ht:= a34 (show (0:ℝ) < 2 by norm_num)
     (show (2:ℝ)≤ prime p by exact_mod_cast (natPrime p).two_le)
   linarith [h p hp,log_two_gt_d9])
  simp [he]
 | succ n ih =>
  rw [← a18 P₀ (fun p => log (prime p)≤(1/2)*2^n),
   Nat.cast_succ,add_mul,one_mul]
  refine a24 (ih (fun p hp => (a2.mp hp).2))
   (z136 (Y:= (1/2)*2^n) ?_ (by positivity))
  intro p hp
  obtain ⟨hp,he⟩:= a2.mp hp
  refine ⟨(a65 he).le,?_⟩
  rw [pow_succ] at h
  linarith [h p hp]
end z1
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {s:Segment} {X K:ℝ} {n:ℕ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
namespace z1
variable {P₀:Finset (Place L₀)} {A₀:Finset (Ideal (𝓞 L₀))} {I:Ideal (𝓞 L₀)}
open z3.z5
lemma prime_sum (hx:0≤ X) (h:∀ p∈P₀,log (prime p)≤ X):
  ∑ p∈P₀,(prime p:ℝ)⁻¹≤(12+8*log (X+1))*deg L₀:= by
 have hl:0≤ log (X+1):= a63 (by linarith)
 let n:= ⌈2*(1+log (X+1))⌉₊
 have hn:2*(1+log (X+1))≤ n:= Nat.le_ceil _
 have hn':(n:ℝ)≤2*(1+log (X+1))+1:= (Nat.ceil_lt_add_one (by positivity)).le
 have he:X≤1/2*2^n:= by
  have ht:log 2+log (X+1)≤ n*log 2:= by
   nlinarith [log_two_gt_d9,log_two_lt_d9]
  apply_fun Real.exp at ht using exp_monotone
  rw [exp_add,a20,exp_log (by norm_num:(0:ℝ) < 2),exp_log (by positivity)] at ht
  linarith only [ht]
 refine (z274 n (fun p hp => (h p hp).trans he)).trans ?_
 rw [← a19]
 exact a0 (by linarith) (deg_pos _).le
lemma rat_pos (p:Place L₀):(0:ℝ) < prime p:= by exact_mod_cast (natPrime p).pos
lemma rat_size (p:Place L₀):(prime p:ℝ)≤ primeSize p:=
 a70.mpr (Levels.z210 p)
lemma debt_one (p:Place L₀):debt 1 p≤2*(prime p:ℝ)⁻¹:= by
 rw [debt,one_mul,exp_log (z209 _),← a48,div_le_div_iff₀
  (sub_pos.mpr (z184 _)) (rat_pos p)]
 linarith only [rat_size p,z310 p]
def bonus (K:Type) [Field K] [NumberField K] (X:ℝ):= (24+16*log (X+1))*deg K
lemma z120 (hx:0≤ X) (h:∀ I∈A₀,I≠0∧logN I≤ X):
  (A₀.card:ℝ)≤ exp (X+bonus L₀ X):= by
 let B₀:= places L₀ (exp X)
 have hs (I) (hi:I∈A₀):Supported B₀ I:= by
  obtain ⟨hne,ht⟩:= h I hi
  refine ⟨hne,fun p hp => mem_places.mpr ?_⟩
  rw [← a27 (z209 _)]
  exact (a34 (z209 p) (a70.mpr (Nat.le_of_dvd
   (Nat.pos_of_ne_zero (z177 hne)) (map_dvd Ideal.absNorm hp)))).trans ht
 refine (z307 hs one_pos (fun I hi => (h I hi).2)).trans (a4.mpr ?_)
 rw [one_mul]
 apply add_le_add_right
 have ht:= prime_sum (P₀:= B₀) hx (fun p hp =>
  (a27 (rat_pos p)).mpr ((rat_size p).trans (mem_places.mp hp)))
 refine (a6 (s:= B₀) (fun p _ => debt_one p)).trans ?_
 rw [← Finset.mul_sum,bonus]
 linarith only [ht]
end z1
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open z1
lemma eval_ne (hv:v₀≠0):F.evalC v₀≠0:=
 fun h => hv (F.z90 (h.trans (map_zero _).symm))
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y z:ℂ} {K:ℝ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
open z3.z5
lemma z170 (hu:‖u‖=1):u*conj u=1:= by
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
 simp
lemma nonfix (h:Nonreal F):∃ z∈F.K,z≠conj z:= by
 by_contra! hf
 exact h (AlgEquiv.ext fun z => Subtype.ext (hf z z.property).symm)
lemma hilbert (h:Nonreal F) (hu:u∈F.K) (hn:‖u‖=1):
  ∃ z∈F.K,z≠0∧z=u*conj z:= by
 by_cases he:u=-1
 ·obtain ⟨z,hz,hz'⟩:= nonfix h
  refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
  rw [he,map_sub,Complex.conj_conj]
  ring
 refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz => he (eq_neg_of_add_eq_zero_left hz),?_⟩
 rw [map_add,map_one,mul_add,z170 hn,mul_one,add_comm]
lemma z130 (h:z∈F.K):
  ∃ x y:𝓞 F.K,y≠0∧F.evalC x=z*F.evalC y:= by
 obtain ⟨x,y,hy,he⟩:= IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
 have hn:= a22.mp hy
 refine ⟨x,y,hn,?_⟩
 have hh:F.evalC x / F.evalC y=z:= by
  change F.K.subtype ((x:F.K)/(y:F.K))=_
  rw [show (x:F.K)/(y:F.K)=pick F z from he]
  exact pick_spec h
 exact (div_eq_iff (eval_ne hn)).mp hh
lemma z273 (h:Nonreal F) (hu:u∈F.K) (hn:‖u‖=1):
  ∃ z:𝓞 F.K,z≠0∧Spins z u:= by
 obtain ⟨z,hz,hz',he⟩:= hilbert h hu hn
 obtain ⟨x,y,hy,hxy⟩:= z130 hz
 have hx:x≠0:= by
  rintro rfl
  exact (a32 hz' (eval_ne hy)) (hxy.symm.trans (map_zero _))
 refine ⟨x*F.flip y,a32 hx (flip_ne hy),?_⟩
 rw [Spins,map_mul F.flip,F.flip_inv,map_mul,map_mul,StableField.eval_flip,
  StableField.eval_flip,hxy,map_mul]
 calc
  _=u*conj z*F.evalC y*conj (F.evalC y):= by rw [← he]
  _=_:= by ring
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {K:ℝ} {F:StableField}
variable {u v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open z3.z5
variable {p₀:Place F.K} {w₀:𝓞 F.K}
def step (F:StableField) (u:ℂ) (p:Place F.K):ℤ:= -(rates F u p).log
def plus (F:StableField) (u:ℂ) (p:Place F.K):ℕ:= (step F u p).toNat
lemma step_iff (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0):
  step F u p₀=step F v p₀ ↔ rates F u p₀=rates F v p₀:= by
 rw [step,step,neg_inj]
 exact ⟨fun he => by rw [← WithZero.exp_log (rates_ne hu hu' p₀),he,WithZero.exp_log
  (rates_ne hv hv' p₀)],fun he => by rw [he]⟩
lemma step_mul (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0) (p:Place F.K):
  step F (u*v) p=step F u p+step F v p:= by
 have he:rates F (u*v) p=rates F u p*rates F v p:= by
  rw [rates,pick_mul hu hv,map_mul]; rfl
 rw [step,step,step,he,WithZero.log_mul (rates_ne hu hu' p) (rates_ne hv hv' p),neg_add]
lemma z153 (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0)
  (σ:F.K→+*ℂ):logs F (u*v) σ=logs F u σ+logs F v σ:= by
 rw [logs,pick_mul hu hv,map_mul,norm_mul,log_mul (a52.mpr
  ((map_ne_zero σ).mpr (pick_ne hu hu'))) (a52.mpr
  ((map_ne_zero σ).mpr (pick_ne hv hv')))]
 rfl
lemma step_eval (hz:v₀≠0) (p:Place F.K):
  step F (F.evalC v₀) p=(ord p (principal v₀):ℤ):= by
 have he:pick F (F.evalC v₀)=(v₀:F.K):=
  Subtype.ext (pick_spec (show F.evalC v₀∈F.K from (v₀:F.K).property))
 unfold step rates
 rw [he]
 change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log=_
 rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
  WithZero.log_exp,neg_neg]; rfl
lemma step_eq (hu:u∈F.K) (hu':u≠0) (hx:v₀≠0)
  (he:F.evalC w₀=u*F.evalC v₀) (p:Place F.K):
  step F u p=(ord p (principal w₀):ℤ) - ord p (principal v₀):= by
 have hw:w₀≠0:= by
  intro h
  exact (a32 hu' (eval_ne hx)) (he.symm.trans (by rw [h,map_zero]))
 rw [← step_eval hw,he,step_mul hu (show F.evalC v₀∈F.K from (v₀:F.K).property) hu' (eval_ne hx),step_eval hx,add_sub_cancel_right]
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p z:ℂ} {K:ℝ} {m:ℕ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open z3.z5
lemma ord_flip (hz:v₀≠0) (p:Place F.K):
  ord p (principal (F.flip v₀))=ord (F.mirror.act p) (principal v₀):= by
 have ht:= z187 F.flip (mapped F.flip p) hz
 rw [z156 F.flip_inv] at ht
 exact ht
lemma spin_eq (hu:u∈F.K) (hn:‖u‖=1) (hz:v₀≠0) (he:Spins v₀ u)
  (p:Place F.K):
  step F u p=(ord p (principal v₀):ℤ) - ord (F.mirror.act p) (principal v₀):= by
 rw [step_eq hu (nz_of_unit hn) (flip_ne hz) he p,ord_flip hz]
lemma z243 (h:Nonreal F) (hu:u∈F.K) (hn:‖u‖=1)
  (p:Place F.K):step F u (F.mirror.act p)=-step F u p:= by
 obtain ⟨z,hz,he⟩:= z273 h hu hn
 rw [spin_eq hu hn hz he,spin_eq hu hn hz he,F.mirror.inv]
 ring
lemma z186 (hz:v₀≠0) (p:Place F.K):
  ord p (overlap v₀) =
   min (ord p (principal v₀)) (ord (F.mirror.act p) (principal v₀)):= by
 rw [← ord_flip hz]
 have he (m:ℕ):m≤ ord p (overlap v₀) ↔
   m≤ min (ord p (principal v₀)) (ord p (principal (F.flip v₀))):= by
  rw [ord_ge _ (overlap_ne hz),le_min_iff,ord_ge _ (z213.mpr hz),
   ord_ge _ (z213.mpr (flip_ne hz)),Ideal.dvd_iff_le,overlap,sup_le_iff,
   Ideal.dvd_iff_le,Ideal.dvd_iff_le]
 exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
lemma z181 (h:Nonreal F) (hu:u∈F.K) (hn:‖u‖=1):
  ∃ (z:𝓞 F.K) (I:Ideal (𝓞 F.K)),z≠0∧Spins z u∧
   principal z=overlap z*I∧I≠0∧∀ p,ord p I=plus F u p:= by
 obtain ⟨z,hz,he⟩:= z273 h hu hn
 have hd:overlap z ∣ principal z:= Ideal.dvd_iff_le.mpr le_sup_left
 obtain ⟨I,hI⟩:= hd
 have hi:= right_ne_zero_of_mul (hI ▸ z213.mpr hz:overlap z*I≠0)
 refine ⟨z,I,hz,he,hI,hi,fun p => ?_⟩
 have ht:= congrArg (ord p) hI
 rw [ord_mul p (overlap_ne hz) hi,z186 hz] at ht
 rw [plus,spin_eq hu hn hz he]
 omega
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {S:Finset z0} {p:ℂ} {s:Segment} {n:ℕ}
variable {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z2
open scoped IntermediateField
open z3.z5
lemma ord_prime (p q:Place L₀):
  ord p q.asIdeal=if p=q then 1 else 0:= by
 by_cases h:p=q
 ·rw [if_pos h,h,ord,multiplicity_self]
 rw [if_neg h,ord,multiplicity_eq_zero]
 exact fun hd => p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)
lemma ord_one (p:Place L₀):ord p 1=0:=
 multiplicity_eq_zero.mpr fun h => p.prime.not_isUnit (isUnit_of_dvd_one h)
lemma ord_pow {I:Ideal (𝓞 L₀)} (hi:I≠0) (p:Place L₀) (n:ℕ):
  ord p (I^n)=n*ord p I:= by
 induction n with
 | zero => rw [pow_zero,ord_one,zero_mul]
 | succ n ih =>
  rw [pow_succ,ord_mul _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]
lemma ord_prod {α:Type} {A₀:Finset α} {f:α→ Ideal (𝓞 L₀)}
  (hf:∀ i∈A₀,f i≠0) (p:Place L₀):
  ord p (∏ i∈A₀,f i)=∑ i∈A₀,ord p (f i):= by
 induction A₀ using Finset.induction_on with
 | empty => rw [prod_empty,ord_one,a64]
 | @insert a s ha ih =>
  rw [forall_mem_insert] at hf
  rw [prod_insert ha,sum_insert ha,ord_mul _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]
lemma z185 (p:Place L₀) (A₀:Finset (Place L₀)) (f:Place L₀→ℕ):
  ord p (∏ q∈A₀,q.asIdeal^f q)=if p∈A₀ then f p else 0:= by
 rw [ord_prod (fun q _ => pow_ne_zero _ q.prime.ne_zero)]
 simp only [ord_pow (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,ord_prime,
  mul_ite,mul_one,mul_zero,sum_ite_eq]
def factors (S:Finset (Place L₀)):= ∏ p∈S,p.asIdeal
def price (S:Finset (Place L₀)):= ∑ p∈S,log (primeSize p)
lemma factors_ne (S:Finset (Place L₀)):factors S≠0:=
 prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero
lemma price_log (S:Finset (Place L₀)):logN (factors S)=price S:= by
 rw [logN,factors,map_prod,Nat.cast_prod]
 exact log_prod fun p _ => (z209 p).ne'
end z2
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {S:Finset z0} {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z2
open scoped IntermediateField
open z3.z5
def barred (F:StableField) (S:Finset (Place F.K)):= S ∪ S.image F.mirror.act
lemma z25 (S:Finset (Place F.K)):(barred F S).card≤2*S.card:=
 (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl a53)
end z2
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {Q A:Finset ℂ} {g:Motion} {x y t z:ℂ} {s:Segment} {C K:ℝ}
variable {u v:ℂ} {a T:ℝ} {i j:ℕ} {G:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type} {Q₀:Finset ι₀} {W₀:ι₀→ℝ}
structure Phase (A:AddSubgroup ℂ) (φ:ℂ→ℂ):Prop where
 unit:∀ z,‖φ z‖=1
 add:∀ x∈A,∀ y∈A,φ (x+y)=φ x*φ y
lemma two_term {s t u v:ℝ} (hs:0≤ s) (ht:0≤ t):
  2*(s*u)*(t*v)≤ s*u^2*t+t*v^2*s:= by
 linarith only [a12 (a12 hs ht) (a16 (u-v))]
set_option maxHeartbeats 1600000 in
lemma schur_sum {K:ι₀→ι₀→ℝ} (hw:∀ i∈Q₀,0≤ W₀ i)
  (hn:∀ i∈Q₀,∀ j∈Q₀,0≤ K i j)
  (hs:∀ i∈Q₀,∀ j∈Q₀,K i j=K j i)
  (hr:∀ i∈Q₀,∑ j∈Q₀,W₀ j*K i j≤ C)
  (v:ι₀→ℝ):
  ∑ i∈Q₀,∑ j∈Q₀,(W₀ i*v i)*(W₀ j*v j)*K i j≤
   C*∑ i∈Q₀,W₀ i*(v i)^2:= by
 let g i j:= W₀ i*(v i)^2*(W₀ j*K i j)
 have h₀:∑ i∈Q₀,∑ j∈Q₀,g i j≤ C*∑ i∈Q₀,W₀ i*(v i)^2:= by
  rw [Finset.mul_sum]
  apply a6
  intro i hi
  unfold g
  rw [← Finset.mul_sum,mul_comm C]
  exact a1 (hr _ hi) (a12 (hw _ hi) (a16 _))
 have h₁:2*(∑ i∈Q₀,∑ j∈Q₀,(W₀ i*v i)*(W₀ j*v j)*K i j)≤
   ∑ i∈Q₀,∑ j∈Q₀,(g i j+g j i):= by
  simp only [Finset.mul_sum]
  refine a6 fun i hi => a6 fun j hj => ?_
  unfold g
  rw [hs j hj i hi]
  linarith only [a0
   (two_term (u:= v i) (v:= v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
 simp only [a28] at h₁
 have he:= sum_comm (s:= Q₀) (t:= Q₀) (f:= g)
 linarith only [h₀,h₁,he]
def corr {α:Type} (G:Finset α) (f g:α→ℂ):=
 ∑ x∈G,f x*conj (g x)
lemma corr_swap {f g:α→ℂ} (G:Finset α):
  ‖corr G f g‖=‖corr G g f‖:= by
 rw [← Complex.norm_conj (corr G f g)]
 simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
def Energy (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ):=
 ∑ i∈Q,W i*‖a i‖^2
def blend (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ) (f:ι₀→α→ℂ) (x:α):=
 ∑ i∈Q,W i*a i*f i x
lemma schur {T:Finset α} {f:ι₀→α→ℂ} (hw:∀ i∈Q₀,0≤ W₀ i)
  (hr:∀ i∈Q₀,∑ j∈Q₀,W₀ j*‖corr T (f i) (f j)‖≤ C) (a:ι₀→ℂ):
  ∑ x∈T,‖blend Q₀ W₀ a f x‖^2≤ C*Energy Q₀ W₀ a:= by
 have he:= Beat.gram_sum Q₀ T (fun x i => f i x) (fun i => (W₀ i:ℂ)*a i)
 unfold blend
 rw [← a49 (by positivity:0≤∑ x∈T,‖∑ i∈Q₀,(W₀ i:ℂ)*a i*f i x‖^2),
  ← Real.norm_eq_abs,← Complex.norm_real,he]
 refine (a66 ..).trans (le_trans ?_ (schur_sum (K:= fun i j => ‖corr T (f i) (f j)‖)
  hw (fun _ _ _ _ => a38 _) (fun _ _ _ _ => corr_swap _) hr (fun i => ‖a i‖)))
 refine a6 fun i hi => (a66 ..).trans (a6 fun j hj => ?_)
 simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw i hi),
  Real.norm_of_nonneg (hw j hj)]
 exact le_rfl
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {x y t z:ℂ} {s:Segment} {m:ℕ}
variable {h T:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type} {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
lemma Phase.zero (h:Phase A₀ Ξ):Ξ 0=1:= by
 have ht:= h.add _ A₀.zero_mem _ A₀.zero_mem
 rw [zero_add] at ht
 exact (a59 (show Ξ 0≠0 from a52.mp (by rw [h.unit]; norm_num))
  (ht.symm.trans (mul_one _).symm))
lemma Phase.neg (h:Phase A₀ Ξ) (hx:x∈A₀):Ξ (-x)=conj (Ξ x):= by
 apply a59 (show Ξ x≠0 from a52.mp (by rw [h.unit]; norm_num))
 rw [← h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
  Complex.normSq_eq_norm_sq,h.unit]
 simp
lemma Phase.pairs (h:Phase A₀ Ξ) (h':Phase A₀ Ψ):
  Phase A₀ (fun z => Ξ z*conj (Ψ z)):=
 ⟨fun z => by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
  fun x hx y hy => by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩
def walk (t:Fin m→ B):= ∑ i,(t i).val
lemma walk_mem (t:Fin m→ B):walk t∈m • B:=
 mem_nsmul.mpr ⟨t,List.sum_ofFn⟩
lemma walk_in (hb:∀ z∈B,z∈A₀) (t:Fin m→ B):
  walk t∈A₀:= A₀.sum_mem fun i _ => hb _ (t i).property
lemma Phase.sum (h:Phase A₀ Ξ) {T:Finset α} {f:α→ℂ}
  (hf:∀ i∈T,f i∈A₀):
  Ξ (∑ i∈T,f i)=∏ i∈T,Ξ (f i):= by
 induction T using Finset.induction_on with
 | empty => simp [h.zero]
 | @insert i s hi ih =>
  rw [forall_mem_insert] at hf
  rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]
lemma walk_sum (m:ℕ) (h:Phase A₀ Ξ) (hb:∀ z∈B,z∈A₀) (hy:y∈A₀):
  ∑ t:Fin m→ B,Ξ (y+walk t)=Ξ y*(∑ z∈B,Ξ z)^m:= by
 have he (t:Fin m→ B):Ξ (y+walk t)=Ξ y*∏ i,Ξ (t i).val:= by
  rw [h.add _ hy _ (walk_in hb t),walk,h.sum (fun i _ => hb _ (t i).property)]
 simp_rw [he]
 rw [← Finset.mul_sum,← Fintype.prod_sum (fun _:Fin m => fun t:B => Ξ t.val),
  a58,a55,Fintype.card_fin,sum_coe_sort]
lemma walk_corr (m:ℕ) (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hb:∀ z∈B,z∈A₀) (hy:y∈A₀):
  ‖corr (univ:Finset (Fin m→ B)) (fun t => Ξ (y+walk t)) (fun t => Ψ (y+walk t))‖ =
   ‖corr B Ξ Ψ‖^m:= by
 have he:= walk_sum m (h.pairs h') hb hy
 simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {D:Finset Segment} {g:Motion} {x y t z:ℂ} {C:ℝ} {m:ℕ}
variable {a h T:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {ι₀:Type} {A₀:AddSubgroup ℂ} {Q₀:Finset ι₀} {W₀:ι₀→ℝ} {f₀:ι₀→ℂ→ℂ}
def Synthesis (P:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ)
  (f:ι₀→ℂ→ℂ) (C:ℝ):=
 ∀ a,∑ x∈P,‖blend Q₀ W₀ a f x‖^2≤ C*Energy Q₀ W₀ a
def Tested (B:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ) (f:ι₀→ℂ→ℂ)
  (m:ℕ) (C:ℝ):=
 ∀ i∈Q₀,∑ j∈Q₀,W₀ j*(‖corr B (f i) (f j)‖ / B.card)^m≤ C
lemma in_sumset (hb:∀ z∈B,z∈A₀) (hx:x∈m • B):x∈A₀:= by
 obtain ⟨t,ht⟩:= mem_nsmul.mp hx
 rw [List.sum_ofFn] at ht
 exact ht ▸ A₀.sum_mem fun i _ => hb _ (t i).property
lemma gain_shift (t:Fin m→ B) (f:ℂ→ℝ) (hf:∀ x,0≤ f x) (P:Finset ℂ):
  ∑ x∈P,f x≤∑ y∈P - m • B,f (y+walk t):= by
 let g (x:ℂ):= x - walk t
 have h:P.image g⊆P - m • B:= by
  exact image_subset_iff.mpr (fun x hx => sub_mem_sub hx (walk_mem t))
 refine le_trans ?_ (a7 h (fun y _ _ => hf _))
 rw [a67 (show Set.InjOn g ↑P from fun _ _ _ _ h => sub_left_inj.mp h)]
 simp [g]
set_option maxHeartbeats 1600000 in
lemma Tested.lift (h:Tested B Q₀ W₀ f₀ m C)
  (hw:∀ i∈Q₀,0≤ W₀ i) (he:∀ i∈Q₀,Phase A₀ (f₀ i))
  (hn:B.Nonempty) (hb:∀ z∈B,z∈A₀) (hp:∀ z∈P,z∈A₀):
  Synthesis P Q₀ W₀ f₀ ((P - m • B).card*C):= by
 have ht:(0:ℝ) < B.card:= by exact_mod_cast card_pos.mpr hn
 intro a
 let T:= (univ:Finset (Fin m→ B))
 let D:= P - m • B
 let g x:= ‖blend Q₀ W₀ a f₀ x‖^2
 have hg:∀ x,0≤ g x:= fun _ => a16 _
 have hc (y) (hy:y∈D):
   ∑ t∈T,g (y+walk t)≤(C*(B.card:ℝ)^m)*Energy Q₀ W₀ a:= by
  obtain ⟨x,hx,z,hz,rfl⟩:= mem_sub.mp hy
  have hs:= A₀.sub_mem (hp _ hx) (in_sumset hb hz)
  refine schur (f:= fun i t => f₀ i (x-z+walk t)) hw ?_ a
  intro i hi
  have hmul:= a0 (h i hi) (pow_nonneg ht.le m)
  rw [Finset.sum_mul] at hmul
  refine le_trans ?_ hmul
  refine a6 fun j hj => ?_
  rw [walk_corr m (he _ hi) (he _ hj) hb hs,div_pow,a19,a56 _ (pow_ne_zero _ ht.ne')]
 apply le_of_mul_le_mul_left _ (pow_pos ht m)
 change (B.card:ℝ)^m*(∑ x∈P,g x)≤ _
 calc
  _=∑ _∈T,∑ x∈P,g x:= by
   simp [T,nsmul_eq_mul]
  _≤∑ t∈T,∑ y∈D,g (y+walk t):= a6 fun t _ => gain_shift t g hg P
  _≤ _:= by
   rw [sum_comm]
   refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
   rw [nsmul_eq_mul]; unfold D; ring
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V:Finset ℂ} {x:ℂ} {C:ℝ}
variable {a d h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {ι₀:Type} {Q₀:Finset ι₀} {W₀:ι₀→ℝ} {f₀:ι₀→ℂ→ℂ}
lemma Energy.nonneg (hw:∀ i∈Q₀,0≤ W₀ i) (a:ι₀→ℂ):
  0≤ Energy Q₀ W₀ a:=
 a51 fun i hi => a12 (hw i hi) (a16 _)
lemma pairing {d:ℂ→ℂ}
  (a:ι₀→ℂ) (ha:∀ i,a i=conj (∑ x∈V,d x*f₀ i x)):
  ∑ x∈V,d x*blend Q₀ W₀ a f₀ x=(Energy Q₀ W₀ a:ℂ):= by
 simp only [blend,Finset.mul_sum,Energy,Complex.ofReal_sum]
 rw [sum_comm]
 refine a15 rfl fun i _ => ?_
 simp_rw [mul_left_comm (d _) ((W₀ i:ℂ)*a i)]
 rw [← Finset.mul_sum,ha,a19,mul_comm (conj _),Complex.mul_conj,
  Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]
set_option maxHeartbeats 1600000 in
lemma Synthesis.dual (h:Synthesis P Q₀ W₀ f₀ C)
  (hw:∀ i∈Q₀,0≤ W₀ i) (hc:0≤ C) (hv:V⊆P) (d:ℂ→ℂ):
  ∑ i∈Q₀,W₀ i*‖∑ x∈V,d x*f₀ i x‖^2≤ C*∑ x∈V,‖d x‖^2:= by
 let a i:= conj (∑ x∈V,d x*f₀ i x)
 have hp:= pairing (V:= V) (W₀:= W₀) (Q₀:= Q₀) (f₀:= f₀) (d:= d) a (fun i => rfl)
 have he:Energy Q₀ W₀ a=∑ i∈Q₀,W₀ i*‖∑ x∈V,d x*f₀ i x‖^2:= by
  simp only [Energy,a,Complex.norm_conj]
 have hn:= Energy.nonneg hw a
 have hl:Energy Q₀ W₀ a≤∑ x∈V,‖d x‖*‖blend Q₀ W₀ a f₀ x‖:= by
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← hp]
  simpa only [norm_mul] using a66 V (fun x => d x*blend Q₀ W₀ a f₀ x)
 rw [← he]
 by_cases hz:Energy Q₀ W₀ a=0
 ·rw [hz]; positivity
 apply a23 _ (lt_of_le_of_ne hn (Ne.symm hz))
 rw [← sq]
 refine (a9 hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
 rw [mul_comm C,a19]
 exact a1
  ((a7 hv (fun x _ _ => a16 _)).trans (h a))
  (a51 fun x _ => a16 _)
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {ψ:AddChar Γ ℂ}
def q (Γ:Type) [Fintype Γ]:ℝ:= Fintype.card Γ
lemma full_orth (x y:Γ):
  ∑ ψ:AddChar Γ ℂ,ψ x*conj (ψ y)=if x=y then (q Γ:ℂ) else 0:= by
 simp_rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← a36]
 rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
 simp [q]
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {A B:Finset ℂ} {x y:ℂ} {r:ℕ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ} {ψ:AddChar Γ ℂ}
def tone (r:ℂ→Γ) (ψ:AddChar Γ ℂ) (x:ℂ):= ψ (r x)
def Admits (A:AddSubgroup ℂ) (r:ℂ→Γ):Prop:=
 ∀ x∈A,∀ y∈A,r (x+y)=r x+r y
lemma Admits.phase (ha:Admits A₀ r₀) (ψ:AddChar Γ ℂ):Phase A₀ (tone r₀ ψ):=
 ⟨fun _ => ψ.norm_apply _,fun x hx y hy => by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩
def overlap (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):= ‖corr B Ξ Ψ‖ / B.card
lemma overlap_le (h:Phase A₀ Ξ) (h':Phase A₀ Ψ) (B:Finset ℂ):
  overlap B Ξ Ψ≤1:= by
 apply div_le_one_of_le₀ _ (by positivity)
 refine (a66 ..).trans_eq ?_
 simp [h.unit,h'.unit]
lemma z191 (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):0≤ overlap B Ξ Ψ:= by
 unfold overlap; positivity
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {V U B:Finset ℂ} {x y:ℂ}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {A₀:AddSubgroup ℂ} {Ξ:ℂ→ℂ}
lemma z278 (h:Phase A₀ Ξ) (hu:U⊆V):
  ‖(∑ x∈V,Ξ x) - ∑ x∈U,Ξ x‖≤(V.card:ℝ) - U.card:= by
 rw [← eq_sub_of_add_eq (sum_sdiff (f:= Ξ) hu)]
 refine (a66 ..).trans_eq ?_
 simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (a10 hu)]
lemma phase_move (h:Phase A₀ Ξ) (hb:∀ x∈B,x∈A₀) (hu:0∈U)
  (hy:y∈U) (hy':y∈A₀):
  ‖Ξ y - 1‖*‖∑ x∈B,Ξ x‖≤2*(((B+U).card:ℝ) - B.card):= by
 have h₀:B⊆B+U:= fun x hx => by simpa using add_mem_add hx hu
 let T:= B.image (fun x => y+x)
 have hi:Set.InjOn (fun x => y+x) (B:Set ℂ):= fun _ _ _ _ h => add_left_cancel h
 have ht:T⊆B+U:=
  image_subset_iff.mpr fun x hx => by rw [add_comm B]; exact Finset.add_mem_add hy hx
 have hm:Ξ y*(∑ x∈B,Ξ x)=∑ x∈T,Ξ x:= by
  rw [Finset.mul_sum,a67 hi]
  exact a15 rfl fun x hx => (h.add y hy' x (hb x hx)).symm
 rw [← norm_mul,sub_mul,hm,one_mul,two_mul]
 refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x∈B+U,Ξ x) _).trans ?_
 rw [norm_sub_rev (∑ x∈T,_)]
 refine a24 ?_ (z278 h h₀)
 simpa only [T,a57 hi] using z278 h ht
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
lemma Admits.zero (ha:Admits A₀ r₀):r₀ 0=0:= by
 have h:= ha _ A₀.zero_mem _ A₀.zero_mem
 rw [add_zero] at h
 exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma Admits.neg (ha:Admits A₀ r₀) (hx:x∈A₀):r₀ (-x)=-r₀ x:= by
 symm
 apply neg_eq_of_add_eq_zero_left
 rw [← ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]
lemma Admits.sub (ha:Admits A₀ r₀) (hx:x∈A₀) (hy:y∈A₀):
  r₀ (x-y)=r₀ x - r₀ y:= by
 rw [a36,ha _ hx _ (A₀.neg_mem hy),ha.neg hy,a36]
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y p z:ℂ} {H K:ℝ} {F:StableField}
variable {v:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
variable {ι₀:Type}
variable {I:Finset ι₀}
open z2 z3.z5
abbrev integral (F:StableField):AddSubgroup ℂ:= F.evalC.range.toAddSubgroup
lemma whole_in (hx:Whole F x H):x∈integral F:= by
 obtain ⟨v,_,he⟩:= (whole_box ..).mp hx
 exact ⟨v,he⟩
def reprZ (F:StableField):= Function.invFun F.evalC
lemma rep_eval (F:StableField) (z:𝓞 F.K):reprZ F (F.evalC z)=z:=
 Function.leftInverse_invFun F.z90 _
lemma eval_rep (hx:x∈integral F):F.evalC (reprZ F x)=x:= by
 obtain ⟨z,rfl⟩:= hx
 rw [rep_eval]
lemma in_K (hx:x∈integral F):x∈F.K:= by
 obtain ⟨z,rfl⟩:= hx
 exact (algebraMap (𝓞 F.K) F.K z).property
lemma reprZ_box (hx:Whole F x H):reprZ F x∈Lattice.box F.K H:= by
 obtain ⟨v,hv,he⟩:= (whole_box ..).mp hx
 change F.evalC v=x at he
 rw [← he,rep_eval]
 exact hv
lemma reprZ_ne (hx:x∈integral F) (hn:x≠0):reprZ F x≠0:=
 fun he => hn ((eval_rep hx).symm.trans (by rw [he,map_zero]))
lemma reprZ_ord (hx:x∈integral F) (hn:x≠0) (p:Place F.K):
  step F x p=(ord p (principal (reprZ F x)):ℤ):=
 (congrArg (fun z => step F z p) (eval_rep hx).symm).trans (step_eval (reprZ_ne hx hn) _)
lemma reprZ_add (hx:x∈integral F) (hy:y∈integral F):
  reprZ F (x+y)=reprZ F x+reprZ F y:= by
 apply F.z90
 rw [eval_rep ((integral F).add_mem hx hy),map_add,eval_rep hx,eval_rep hy]
abbrev Residues (I:NZ L₀):= (𝓞 L₀) ⧸ I.val
noncomputable instance resFintype (I:NZ L₀):Fintype (Residues I):=
 @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
  (a22.mp I.property))
lemma z242 (I:NZ L₀):Fintype.card (Residues I)=Ideal.absNorm I.val:= by
 rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
 rfl
lemma res_q (I:NZ L₀):q (Residues I)=sizeI I:= by rw [q,z242,sizeI]
def residue (F:StableField) (I:NZ F.K) (x:ℂ):Residues I:=
 Ideal.Quotient.mk I.val (reprZ F x)
lemma z16 (I:NZ F.K):Admits (integral F) (residue F I):=
 fun _ hx _ hy => by simp only [residue,reprZ_add hx hy,map_add]
lemma z241 (I:NZ F.K) (x:ℂ):
  residue F I x=0 ↔ I.val ∣ principal (reprZ F x):= by
 rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,Lattice.principal,
  Ideal.span_singleton_le_iff_mem]
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {n:ℕ}
variable {v:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
lemma lives (p:Place L₀):
  p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}):= by
 have hp:= Levels.dvd_char p
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
 rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
  map_natCast]
 exact hp
lemma z172 (p:Place L₀) (n:ℕ):
  (n:𝓞 L₀)∈p.asIdeal ↔ prime p ∣ n:= by
 rw [← Int.natCast_dvd_natCast,← Ideal.mem_span_singleton,
  (lives p).over,Ideal.mem_under,map_natCast]
lemma z213 {v:𝓞 L₀} (hv:v≠0):principal v≠0:= by
 rw [Lattice.principal,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
 exact hv
lemma z173 (p:Place L₀) (hn:n≠0):
  1≤ ord p (principal (n:𝓞 L₀)) ↔ prime p ∣ n:= by
 rw [ord_ge _ (z213 (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
  Lattice.principal,Ideal.span_singleton_le_iff_mem,z172]
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {m:ℕ}
variable {T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
def packet (T:Finset (Place L₀)) (m:ℕ):NZ L₀:=
 ⟨factors T^m,a22.mpr (pow_ne_zero _ (factors_ne _))⟩
lemma packet_val (T:Finset (Place L₀)) (m:ℕ):
  (packet T m).val=∏ p∈T,p.asIdeal^m:= (prod_pow _ _ _).symm
lemma z195 (T:Finset (Place L₀)) (m:ℕ) (p:Place L₀):
  ord p (packet T m).val=if p∈T then m else 0:= by
 rw [packet_val,z185]
lemma z197 (T:Finset (Place L₀)) (m:ℕ):
  sizeI (packet T m)=exp (m*price T):= by
 unfold sizeI packet
 simp only [map_pow,a73,Real.exp_nat_mul]
 have hp:0 < Ideal.absNorm (factors T):=
  Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,a22.mpr (factors_ne T)⟩:NZ L₀)
 rw [← price_log,logN,Real.exp_log (a71.mpr hp)]
lemma z196 (T:Finset (Place L₀)) (m:ℕ) {p:Place L₀} (hp:p∈T):
  p.asIdeal^m ∣ (packet T m).val:= by
 rw [packet_val]
 exact dvd_prod_of_mem _ hp
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y p:ℂ} {K:ℝ} {m:ℕ} {F:StableField}
variable {e h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
variable {ι₀:Type}
variable {I:Finset ι₀}
open z2 z3.z5
variable {T₀:Finset (Place F.K)}
def label (F:StableField) (m:ℕ) (T:Finset (Place F.K)):= residue F (packet T m)
lemma packet_iff {T:Finset (Place L₀)} {I:Ideal (𝓞 L₀)}:
  (packet T m).val ∣ I ↔ ∀ p∈T,p.asIdeal^m ∣ I:= by
 refine ⟨fun h _ hp => (z196 T m hp).trans h,fun h => ?_⟩
 rw [packet_val]
 refine prod_dvd_of_isRelPrime ?_ h
 intro p _ q _ hpq
 exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal≠q.asIdeal from
  fun e => hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow
lemma label_zero (hx:x∈integral F) (hn:x≠0):
  label F m T₀ x=0 ↔ ∀ p∈T₀,(m:ℤ)≤ step F x p:= by
 rw [label,z241,packet_iff]
 have hv:= z213 (reprZ_ne hx hn)
 refine forall_congr' fun p => forall_congr' fun _ => ?_
 rw [reprZ_ord hx hn,← ord_ge p hv]
 exact_mod_cast Iff.rfl
lemma label_eq (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y):
  label F m T₀ x=label F m T₀ y ↔ ∀ p∈T₀,(m:ℤ)≤ step F (x-y) p:= by
 rw [← label_zero ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
  (z16 _).sub hx hy,sub_eq_zero]
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x p:ℂ} {H K:ℝ} {m:ℕ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
def carrierI (F:StableField) (x:ℂ):NZ F.K:=
 if h:reprZ F x≠0 then
  ⟨principal (reprZ F x),a22.mpr (z213 h)⟩
 else 1
lemma z35 (hx:x∈integral F) (hn:x≠0):
  (carrierI F x).val=principal (reprZ F x):= by simp [carrierI,reprZ_ne hx hn]
def supp (F:StableField) (x:ℂ):= Lattice.large (carrierI F x) (1/4)
lemma mem_supp (hx:x∈integral F) (hn:x≠0):
  p₀∈supp F x ↔ 1≤ step F x p₀:= by
 have hh:1/4 < log (primeSize p₀):= by linarith only [z1.log_prime p₀]
 rw [supp,Lattice.mem_large,and_iff_right hh,z35 hx hn,reprZ_ord hx hn]
 have he:= ord_ge p₀ (m:= 1) (z213 (reprZ_ne hx hn))
 rw [pow_one] at he
 exact_mod_cast he.symm
lemma step_ge (hx:x∈integral F) (hn:x≠0) (p:Place F.K):
  0≤ step F x p:= by rw [reprZ_ord hx hn]; exact Int.natCast_nonneg _
lemma z36 (hx:Whole F x H) (hn:x≠0):
  log (sizeI (carrierI F x))≤ F.degree*log H:= by
 have he:sizeI (carrierI F x)≤ H^F.degree:= by
  rw [sizeI,z35 (whole_in hx) hn,z131]
  refine (prod_le_prod (fun _ _ => a38 _) (fun σ _ => Lattice.mem_box.mp (reprZ_box hx) σ)).trans_eq ?_
  rw [a58,a55,Embeddings.card,StableField.degree]
 exact (Real.log_le_log (sizeI_pos _) he).trans_eq (Real.log_pow _ _)
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ} {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
lemma single_one (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y):
  label F 1 {p₀} x=label F 1 {p₀} y ↔ p₀∈supp F (x-y):= by
 simp [label_eq hx hy hn,mem_supp ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x:ℂ}
variable {a:ℝ}
open z6
def dust (a x:ℝ):= exp (-exp (a*x))
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {n:ℕ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
lemma reprZ_nat (F:StableField) (n:ℕ):reprZ F (n:ℂ)=n:= by
 rw [← map_natCast F.evalC,rep_eval]
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {A B:Finset ℂ} {x p:ℂ} {C:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
lemma cover_sum {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h:∀ x∈A,∃ i∈I,p x i)
  (f:β→ℝ)
  (hc:∀ i∈I,∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ f i):
  (A.card:ℝ)≤∑ i∈I,f i:= by
 let B i:= A.filter fun x => p x i
 have he:A⊆I.biUnion B:= by
  intro x hx
  obtain ⟨i,hi,hp⟩:= h _ hx
  exact mem_biUnion.mpr ⟨i,hi,a2.mpr ⟨hx,hp⟩⟩
 refine (a70.mpr ((a10 he).trans card_biUnion_le)).trans ?_
 rw [Nat.cast_sum]
 exact a6 fun i hi => hc i hi (B i) (a13 ..) fun _ hx => (a2.mp hx).2
lemma cover_by {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h:∀ x∈A,∃ i∈I,p x i)
  (hc:∀ i∈I,∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ C):
  (A.card:ℝ)≤ I.card*C:= by
 simpa only [a30,nsmul_eq_mul] using cover_sum p h (fun _ => C) hc
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D:Finset Segment} {g:Motion} {s:Segment} {k:ℕ}
variable {a h T:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
lemma z95 {α:Type} {T:Finset α} {f:α→ℝ} (hf:∀ i∈T,0≤ f i):
  ∏ i∈T,(1+f i)≤ exp (∑ i∈T,f i):= by
 rw [exp_sum]
 refine prod_le_prod (fun _ hi => add_nonneg a45 (hf _ hi)) fun i _ => ?_
 rw [add_comm]
 exact a3 _
set_option maxHeartbeats 1600000 in
lemma z86 {α:Type} {T:Finset α} {D:Finset (Finset α)} {f:α→ℝ}
  (hf:∀ i∈T,0≤ f i) (h:∀ s∈D,s⊆T∧k≤ s.card) (ha:0≤ a):
  ∑ s∈D,∏ i∈s,f i≤ exp (exp a*(∑ i∈T,f i) - k*a):= by
 let g i:= exp a*f i
 have hg:∀ i∈T,0≤ g i:= fun _ hi => a12 (exp_pos _).le (hf _ hi)
 have he:= z95 hg
 rw [prod_one_add] at he
 rw [exp_sub,le_div_iff₀ (exp_pos _),Finset.sum_mul,Finset.mul_sum]
 refine le_trans ?_ he
 have hu:D⊆T.powerset:= fun _ hs => a60.mpr (h _ hs).1
 refine le_trans ?_ (a7 hu (fun s hs _ =>
  prod_nonneg fun i hi => hg _ (a60.mp hs hi)))
 refine a6 fun s hs => ?_
 unfold g
 rw [prod_mul_distrib,a58,mul_comm,← a20]
 exact a0 (a4.mpr
  (a0 (a70.mpr (h s hs).2) ha))
  (prod_nonneg fun i hi => hf _ ((h s hs).1 hi))
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {c:z0}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
lemma rot_vec (hc:c∈Motion.all P):rotation c*vec c.1=vec c.2:=
 a56 _ (z314 (z160.mp hc).1)
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U:Finset ℂ} {p:ℂ} {s:Segment} {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
def agrees (F:StableField) (s:Segment) (p:Place F.K):=
 label F 1 {p} s.1=label F 1 {p} s.2
def markedAt (F:StableField) (U:Finset (Place F.K)) (s:Segment):=
 U.filter (agrees F s)
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {J:ℝ}
variable {a h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
def prescribed (T:Finset (Place L₀)) (f:Place L₀→ℕ):NZ L₀:=
 ∏ p∈T,packet {p} (f p)
lemma z207 (T:Finset (Place L₀)) (f:Place L₀→ℕ) (p:Place L₀):
  ord p (prescribed T f)=if p∈T then f p else 0:= by
 induction T using Finset.induction_on with
 | empty =>
  have h:= ord_mul p (I:= 1) (J:= 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  rw [prescribed,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
  omega
 | @insert a T ha ih =>
  rw [prescribed,prod_insert ha,Submonoid.coe_mul]
  change ord p ((packet {a} (f a)).val*(prescribed T f).val)=_
  rw [ord_mul p (nonZeroDivisors.ne_zero
   (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (prescribed T f).property),
   z195,ih]
  by_cases hh:p=a
  ·subst p; simp [ha]
  simp [hh]
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
lemma packet_log (T:Finset (Place L₀)):
  logN (packet T 1).val=price T:= by
 change log (sizeI (packet T 1))=_
 rw [z197,log_exp,a74,one_mul]
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D E:Finset Segment} {S:Finset z0} {p:ℂ} {J:ℝ} {k:ℕ}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
namespace Bonferroni
variable [DecidableEq α] {I J:Finset α} {f:α→ℝ} {i₀:α}
def chunks (k:ℕ) (I:Finset α):= I.powerset.filter fun S => S.card < k
lemma mem_chunks:J∈chunks k I ↔ J⊆I∧J.card < k:= by simp [chunks]
lemma z46 (hi:i₀ ∉ I):
  chunks (k+1) (insert i₀ I)=chunks (k+1) I ∪ (chunks k I).image (insert i₀):= by
 unfold chunks
 rw [powerset_insert,filter_union,filter_image]
 congr 2
 exact filter_congr fun S hs => by
  have ha:i₀ ∉ S:= fun h => hi (a60.mp hs h)
  simp [card_insert_of_notMem ha]
def poly (D:Finset (Finset α)) (f:α→ℝ):ℝ:= ∑ S∈D,∏ p∈S,f p
lemma z205 {D E:Finset (Finset α)}
  (hi:i₀ ∉ I) (hd:∀ S∈D,S⊆I) (he:∀ S∈E,S⊆I) (f:α→ℝ):
  poly (D ∪ E.image (insert i₀)) f=poly D f+f i₀*poly E f:= by
 have hn:∀ S∈E,i₀ ∉ S:= fun S h hi' => hi (he _ h hi')
 have hm:Disjoint D (E.image (insert i₀)):= by
  rw [Finset.disjoint_left]
  intro S hs hh
  obtain ⟨_,_,rfl⟩:= a11.mp hh
  exact hi (hd _ hs (mem_insert_self ..))
 have hj:Set.InjOn (insert i₀) (E:Set (Finset α)):= by
  intro S hs T ht h
  simpa only [erase_insert (hn S hs),erase_insert (hn T ht)] using congrArg (·.erase i₀) h
 rw [poly,sum_union hm,a67 hj,poly,poly,Finset.mul_sum]
 exact congrArg (_+·) (a15 rfl fun _ h => prod_insert (hn _ h))
def approx (k:ℕ) (I:Finset α) (f:α→ℝ):= poly (chunks k I) (-f)
def level (k:ℕ) (I:Finset α) (f:α→ℝ):= poly (I.powersetCard k) f
lemma z21 (hi:i₀ ∉ I):
  approx (k+1) (insert i₀ I) f=approx (k+1) I f - f i₀*approx k I f:= by
 rw [approx,z46 hi,z205 hi (fun _ h => (mem_chunks.mp h).1)
  (fun _ h => (mem_chunks.mp h).1),Pi.neg_apply,neg_mul,a36]
 rfl
lemma z142 (hi:i₀ ∉ I):
  level (k+1) (insert i₀ I) f=level (k+1) I f+f i₀*level k I f:= by
 rw [level,powersetCard_succ_insert hi]
 exact z205 hi (fun _ h => (a44.mp h).1)
  (fun _ h => (a44.mp h).1) _
end Bonferroni
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {S:Finset z0} {p:ℂ} {k:ℕ}
variable {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
namespace Bonferroni
variable [DecidableEq α] {I:Finset α} {f:α→ℝ}
def avoid (I:Finset α) (f:α→ℝ):= ∏ p∈I,(1 - f p)
set_option maxHeartbeats 1600000 in
lemma bound (hf:∀ p∈I,f p∈Set.Icc 0 1) (k:ℕ):
  |avoid I f - approx k I f|≤ level k I f:= by
 induction I using Finset.induction_on generalizing k with
 | empty =>
  cases k with
  | zero => simp [avoid,approx,chunks,level,poly]
  | succ k =>
   have h:chunks (k+1) (∅:Finset α)={∅}:= by ext; simp [mem_chunks]; aesop
   have h':powersetCard (k+1) (∅:Finset α)=∅:= by
     ext; simp [a44]; aesop
   simp [avoid,approx,level,h,h',poly]
 | @insert i I hi ih =>
  cases k with
  | zero =>
   have hh:∀ p∈insert i I,0≤1-f p:= fun _ h => sub_nonneg.mpr (hf _ h).2
   simp only [avoid,approx,chunks,level,poly,Nat.not_lt_zero,filter_false,a64,
     sub_zero,powersetCard_zero,sum_singleton,prod_empty,a49 (prod_nonneg hh)]
   exact prod_le_one hh (fun _ h => sub_le_self _ (hf _ h).1)
  | succ k =>
   have hi':= (hf i (mem_insert_self ..)).1
   have ha:= ih (fun _ h => hf _ (mem_insert_of_mem h))
   have he:avoid (insert i I) f=(1-f i)*avoid I f:= prod_insert hi
   rw [he,z21 hi,z142 hi,show (1-f i)*avoid I f -
     (approx (k+1) I f - f i*approx k I f) =
     (avoid I f - approx (k+1) I f) - f i*(avoid I f - approx k I f) by ring]
   refine (abs_sub ..).trans (a24 (ha _) ?_)
   rw [abs_mul,a49 hi']
   exact a1 (ha _) hi'
lemma z143 (hf:∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1):
  level k I (fun i => a*f i)≤ exp (exp 1*∑ i∈I,f i - k*1):= by
 refine le_trans ?_ (z86 hf (fun _ h => (a44.mp h).imp_right
  (fun h => h.ge)) a45)
 refine a6 fun S hs => prod_le_prod ?_ ?_
 ·exact fun i hi => a12 ha (hf i ((a44.mp hs).1 hi))
 exact fun i hi => a26 (hf i ((a44.mp hs).1 hi)) ha'
set_option maxHeartbeats 1600000 in
lemma z96 (hf:∀ p∈I,f p∈Set.Icc 0 1):
  |avoid I f - exp (-(∑ p∈I,f p))|≤∑ p∈I,(f p)^2:= by
 induction I using Finset.induction_on with
 | empty => simp [avoid]
 | @insert i I hi ih =>
  have hh:= hf i (mem_insert_self ..)
  have ht:∀ p∈I,f p∈Set.Icc 0 1:= fun _ h => hf _ (mem_insert_of_mem h)
  have ha:= ih ht
  have hm:|1 - f i - exp (-f i)|≤(f i)^2:= by
   rw [abs_of_nonpos (by linarith only [a3 (-f i)])]
   have hs:= a3 (f i)
   have hl:exp (-f i)≤1:= a47.mpr (neg_nonpos.mpr hh.1)
   have hx:= a1 hs (sub_nonneg.mpr hh.2)
   have he:= a0 hx (exp_pos (-f i)).le
   rw [a19 (1-f i) (exp (f i)),← exp_add,add_neg_cancel,exp_zero,mul_one] at he
   nlinarith only [he,a0 hl (a16 (f i))]
  have hb:exp (-(∑ p∈I,f p))≤1:=
   a47.mpr (neg_nonpos.mpr (a51 (fun _ h => (ht _ h).1)))
  rw [sum_insert hi,sum_insert hi,neg_add,exp_add,show avoid (insert i I) f =
   (1-f i)*avoid I f from prod_insert hi]
  rw [show (1-f i)*avoid I f - exp (-f i)*exp (-(∑ p∈I,f p)) =
   (1-f i-exp (-f i))*exp (-(∑ p∈I,f p))+
   (1-f i)*(avoid I f-exp (-(∑ p∈I,f p))) by ring]
  refine (abs_add_le ..).trans (a24 ?_ ?_)
  ·rw [abs_mul,abs_of_pos (exp_pos _)]
   exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hm
  rw [abs_mul,a49 (sub_nonneg.mpr hh.2)]
  exact (a26 (abs_nonneg _) (sub_le_self _ hh.1)).trans ha
end Bonferroni
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D:Finset Segment} {S:Finset z0} {x p:ℂ} {R N:ℝ} {k:ℕ}
variable {w:ℂ} {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
variable {ε:ℝ}
namespace Bonferroni
variable {Ω:Type} [DecidableEq α] {I:Finset α} {R₀:Finset Ω} {f:α→ℝ}
variable {w:Ω→ℝ} {data:Ω→α→ℝ} {N₀:ℝ} {𝒟:Finset (Finset α)}
def scale (a:ℝ) (f:α→ℝ):= fun p => a*f p
lemma poly_scale (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
  (D:Finset (Finset α)) (a:ℝ) (R:Finset Ω):
  (∑ x∈R,w x*poly D (scale a (data x))) - N*poly D (scale a f) =
   ∑ S∈D,a^S.card*((∑ x∈R,w x*∏ p∈S,data x p) - N*∏ p∈S,f p):= by
 simp only [poly,scale,Finset.prod_mul_distrib,a58,Finset.mul_sum]
 rw [sum_comm,← a41]
 refine a15 rfl fun S _ => ?_
 rw [mul_sub,Finset.mul_sum]
 have hh:∑ x∈R,w x*(a^S.card*∏ p∈S,data x p) =
  ∑ x∈R,a^S.card*(w x*∏ p∈S,data x p):=
   a15 rfl fun x _ => mul_left_comm ..
 rw [hh,mul_left_comm N]
def totalError (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
  (D:Finset (Finset α)) (R:Finset Ω):=
 ∑ S∈D,|(∑ x∈R,w x*∏ p∈S,data x p) - N*∏ p∈S,f p|
lemma poly_error (ha:|a|≤1) (hd:𝒟⊆chunks (k+1) I)
  (he:totalError w data N₀ f (chunks (k+1) I) R₀≤ε):
  |(∑ x∈R₀,w x*poly 𝒟 (scale a (data x))) - N₀*poly 𝒟 (scale a f)|≤ε:= by
 rw [poly_scale]
 refine (abs_sum_le_sum_abs ..).trans ((a6 ?_).trans
  ((a7 hd (fun _ _ _ => abs_nonneg _)).trans he))
 intro S _
 rw [abs_mul,abs_pow]
 exact a26 (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
lemma z141 (hf:∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (he:totalError w data N₀ f (chunks (k+1) I) R₀≤ε):
  ∑ x∈R₀,w x*level k I (scale a (data x))≤
   N₀*exp (exp 1*∑ i∈I,f i - k)+ε:= by
 have hc:I.powersetCard k⊆chunks (k+1) I:= by
  intro S hs
  exact mem_chunks.mpr ((a44.mp hs).imp_right fun h => by omega)
 have hb:= (le_abs_self _).trans (poly_error (by rwa [a49 ha]) hc he)
 have hl:level k I (scale a f)≤ exp (exp 1*∑ i∈I,f i - k):= by
  have hh:= z143 (k:= k) hf ha ha'
  rw [mul_one] at hh
  exact hh
 have ht:= a1 hl hn
 unfold level at ht ⊢
 linarith only [ht,hb]
end Bonferroni
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {x p:ℂ} {k:ℕ}
variable {w:ℂ} {a h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
variable {ε:ℝ}
namespace Bonferroni
variable {Ω:Type} [DecidableEq α] {I:Finset α} {R₀:Finset Ω} {f g:α→ℝ}
variable {w:Ω→ℝ} {data:Ω→α→ℝ} {N₀:ℝ}
lemma z251 (hf:∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1):
  ∀ p∈I,scale a f p∈Set.Icc 0 1:= by
 intro p hp
 have h:= hf _ hp
 exact ⟨a12 ha h.1,mul_le_one₀ ha' h.1 h.2⟩
lemma z20 (ha:0≤ a) (ha':a≤1)
  (he:totalError w data N₀ f (chunks (k+1) I) R₀≤ε):
  |(∑ x∈R₀,w x*approx k I (scale a (data x))) - N₀*approx k I (scale a f)|≤ε:= by
 have hc:chunks k I⊆chunks (k+1) I:= fun _ hs =>
  mem_chunks.mpr ((mem_chunks.mp hs).imp_right fun h => by omega)
 have hs (g:α→ℝ):-scale a g=scale (-a) g:= by funext p; simp [scale]
 simp only [approx,hs]
 exact poly_error (by rwa [abs_neg,a49 ha]) hc he
end Bonferroni
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {J K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I J:Finset (Place F.K)}
def chance (p:Place L₀):= (primeSize p)⁻¹
def volume (I:Finset (Place L₀)):= ∑ p∈I,chance p
lemma chance_pos (p:Place L₀):0 < chance p:= inv_pos.mpr (z209 _)
lemma z39 (p:Place L₀):chance p∈Set.Icc (0:ℝ) 1:=
 ⟨(chance_pos _).le,inv_le_one_of_one_le₀ (z184 _).le⟩
lemma z319 (I:Finset (Place L₀)):0≤ volume I:=
 a51 fun _ _ => (chance_pos _).le
lemma z318 (h:I⊆J):volume I≤ volume J:=
 a7 h (fun _ _ _ => (chance_pos _).le)
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I:Finset (Place F.K)}
def z201 (I:Finset (Place L₀)):= exp (-volume I)
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {J K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I J:Finset (Place F.K)}
structure Paired (F:StableField) (I:Finset (Place F.K)):Prop where
 stable:∀ p∈I,F.mirror.act p∈I
 moved:∀ p∈I,F.mirror.act p≠p
structure Half (F:StableField) (J I:Finset (Place F.K)):Prop where
 separate:Disjoint I (I.image F.mirror.act)
 full:J=I ∪ I.image F.mirror.act
lemma Half.sub (h:Half F J I):I⊆J:= h.full ▸ subset_union_left
lemma Half.other (h:Half F J I) (hp:p₀∈J) (hn:p₀ ∉ I):F.mirror.act p₀∈I:= by
 rw [h.full] at hp
 obtain ⟨p,hp,rfl⟩:= a11.mp ((mem_union.mp hp).resolve_left hn)
 rwa [F.mirror.inv]
lemma z317 (F:StableField) (I:Finset (Place F.K)):
  volume (I.image F.mirror.act)=volume I:= by
 rw [volume,a67 F.mirror.inv.injective.injOn]
 exact a15 rfl fun _ _ => by rw [chance,F.mirror.size];rfl
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D:Finset Segment} {p:ℂ} {s:Segment} {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I:Finset (Place F.K)}
def passes (F:StableField) (I:Finset (Place F.K)) (s:Segment):=
 ∀ p∈I,¬ agrees F s p
def survivors (F:StableField) (I:Finset (Place F.K)) (D:Finset Segment):=
 D.filter (passes F I)
lemma z290:s∈survivors F I D ↔ s∈D∧passes F I s:= a2
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {J K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I J:Finset (Place F.K)}
set_option maxHeartbeats 1600000 in
lemma Paired.take_out (h:Paired F I) (hp:p₀∈I):
  ∃ J:Finset (Place F.K),Paired F J∧p₀ ∉ J∧F.mirror.act p₀ ∉ J∧
    I=insert p₀ (insert (F.mirror.act p₀) J)∧J.card < I.card:= by
 let J:= I \ {p₀,F.mirror.act p₀}
 have hx:∀ p∈J,p∈I∧p≠p₀∧p≠F.mirror.act p₀:= by
  intro p hp
  obtain ⟨ht,hn⟩:= mem_sdiff.mp hp
  exact ⟨ht,fun he => hn (mem_insert.mpr (.inl he)),
   fun he => hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
 have hk:p₀ ∉ J:= fun h => (hx _ h).2.1 rfl
 have hl:F.mirror.act p₀ ∉ J:= fun h => (hx _ h).2.2 rfl
 refine ⟨J,⟨?_,fun _ ht => h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
 ·intro p ht
  obtain ⟨ht,h₁,h₂⟩:= hx _ ht
  refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
  rcases mem_insert.mp he with he|he
  ·exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
  exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
 ·have hs:{p₀,F.mirror.act p₀}⊆I:=
   insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
  exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
 exact card_lt_card ⟨sdiff_subset,fun he => hk (he hp)⟩
lemma Half.extend (h:Half F J I)
  (hn:p₀ ∉ J) (hq:F.mirror.act p₀ ∉ J) (hne:F.mirror.act p₀≠p₀):
  Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I):= by
 constructor
 ·have hs:I.image F.mirror.act⊆J:= h.full ▸ subset_union_right
  rw [image_insert,disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun hp => (mem_insert.mp hp).elim hne.symm (fun hh => hn (hs hh)),
   fun hp => hq (h.sub hp),h.separate⟩
 rw [image_insert,h.full]
 ext p
 simp only [mem_insert,mem_union]
 tauto
lemma Half.extend' (h:Half F J I)
  (hn:p₀ ∉ J) (hq:F.mirror.act p₀ ∉ J) (hne:F.mirror.act p₀≠p₀):
  Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I):= by
 have hh:= h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
 rwa [F.mirror.inv,insert_comm] at hh
end z7
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D:Finset Segment} {x p:ℂ} {s:Segment} {J K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀ q₀:Place F.K}
open z6 z10 z2 z3.z5
namespace z7
open Bonferroni
variable {I J:Finset (Place F.K)}
def missing (F:StableField) (p:Place F.K) (D:Finset Segment):=
 D.filter fun s => ¬ agrees F s p
lemma z44 (F:StableField) (I:Finset (Place F.K)) (p:Place F.K)
  (D:Finset Segment):
  survivors F (insert p I) D=survivors F I (missing F p D):= by
 apply Finset.ext
 intro s
 simp only [z290,passes,forall_mem_insert,missing,a2]
 tauto
def halfWeight (F:StableField) (I:Finset (Place F.K)) (s:Segment):=
 (1/2:ℝ)^(markedAt F I s).card
lemma z115 (h:p₀ ∉ I):
  halfWeight F (insert p₀ I) s =
   if agrees F s p₀ then halfWeight F I s / 2 else halfWeight F I s:= by
 unfold halfWeight markedAt
 rw [filter_insert]
 have hn:p₀ ∉ I.filter (agrees F s):= fun hp => h (a2.mp hp).1
 split
 ·rw [card_insert_of_notMem hn,pow_succ]; ring
 rfl
lemma avoid_mid (hp:p₀ ∉ I) (hq:q₀ ∉ I) (hne:q₀≠p₀) (D:Finset Segment):
  (∑ s∈missing F p₀ D,halfWeight F I s)+(∑ s∈missing F q₀ D,halfWeight F I s)≤
   2*∑ s∈D,halfWeight F (insert p₀ (insert q₀ I)) s:= by
 have hn:p₀ ∉ insert q₀ I:= by simp [hp,hne.symm]
 rw [missing,missing,a35,a35,← a28,Finset.mul_sum]
 refine a6 fun s _ => ?_
 rw [z115 hn,z115 hq]
 have ht:0≤ halfWeight F I s:= by unfold halfWeight; positivity
 split_ifs <;> linarith
set_option maxHeartbeats 1600000 in
lemma z43 (h:Paired F I) (D:Finset Segment):
  ∃ J,Half F I J∧((survivors F J D).card:ℝ)≤∑ s∈D,halfWeight F I s:= by
 induction I using Finset.strongInductionOn generalizing D with
 | _ I ih =>
  rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  ·exact ⟨∅,⟨by simp,by simp⟩,by simp [survivors,halfWeight,markedAt]; exact card_filter_le ..⟩
  obtain ⟨K,hk,hn,hq,he,hl⟩:= h.take_out hp
  have ht:K ⊂ I:= ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
   ⟨p,hp,hn⟩
  have hm:= avoid_mid hn hq (h.moved _ hp) D
  rw [← he] at hm
  obtain ⟨J,hj,hj'⟩:= ih K ht hk (missing F p D)
  obtain ⟨J',ha,ha'⟩:= ih K ht hk (missing F (F.mirror.act p) D)
  rcases le_total ((survivors F J (missing F p D)).card:ℝ)
     (survivors F J' (missing F (F.mirror.act p) D)).card with hy|hy
  ·refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
   rw [z44]; linarith only [hm,hj',ha',hy]
  refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
  rw [z44]; linarith only [hm,hj',ha',hy]
end z7
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x y:ℂ} {H K:ℝ} {F:StableField}
variable {v:ℂ} {a b h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
variable {v₀:𝓞 F.K}
namespace Wide
open z6 z7
lemma z110 (q:ℚ):‖(q:ℂ) - ↑⌊q⌋‖≤1:= by
 rw [show (q:ℂ) - ↑⌊q⌋=↑(q - ↑⌊q⌋:ℚ) by push_cast; rfl,Complex.norm_ratCast]
 exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
  by linarith [Int.lt_floor_add_one q]⟩:|q - ↑⌊q⌋|≤1)
set_option maxHeartbeats 1600000 in
lemma rounded (B₁:Frame F a) (hv:v₀≠0) (hb:v₀∈Lattice.box F.K H)
  (x₀:𝓞 F.K):
  ∃ y₀∈Lattice.box F.K (F.degree*exp a*H),v₀ ∣ x₀ - y₀:= by
 let q:= B₁.basis.repr ((x₀:F.K) / (v₀:F.K))
 let y:= ∑ i:Idx F,(⌊q i⌋:𝓞 F.K)*B₁.v i
 refine ⟨x₀ - v₀*y,mem_box.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
 have hn:(v₀:F.K)≠0:= RingOfIntegers.coe_ne_zero_iff.mpr hv
 have hq:∑ i,(q i:ℂ)*emb σ (B₁.v i)=emb σ x₀ / emb σ v₀:= by
  have hr (x:ℚ):σ (algebraMap ℚ F.K x)=↑x:= by
   simpa only [Rat.cast_id,RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
  have h:= congrArg σ (B₁.basis.sum_repr ((x₀:F.K) / (v₀:F.K)))
  simp only [map_sum,Algebra.smul_def,map_mul,map_div₀,← B₁.agrees,hr] at h
  exact h
 have hy:emb σ (x₀ - v₀*y) =
   (∑ i,((q i:ℂ) - ↑⌊q i⌋)*emb σ (B₁.v i))*emb σ v₀:= by
  simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,a41,hq]
  rw [a56 _ (show emb σ v₀≠0 from (map_ne_zero σ).mpr hn)]
  ring
 rw [hy,norm_mul]
 refine a25 ?_ (mem_box.mp hb σ) (a38 _) (by positivity)
 refine (a66 _ _).trans ?_
 apply le_trans (b:= ∑ _:Idx F,exp a)
 ·apply a6
  intro i _
  rw [norm_mul]
  exact (a25 (z110 _) (mem_box.mp (B₁.size i) σ)
   (a38 _) a45).trans (one_mul _).le
 ·simp [Idx]
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {y:ℂ} {R K:ℝ} {r:ℕ} {F:StableField}
variable {v w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
structure Span (F:StableField) (M₀ Λ:ℝ):Prop where
 min:100≤ M₀
 disc:delta F.K≤ M₀
 dim:(F.degree:ℝ)≤ M₀
 wide:10000*M₀^4≤Λ
def stretch (F:StableField) (Λ:ℝ):= Λ / F.degree
def radius (F:StableField) (M₀ Λ:ℝ):= exp (M₀+stretch F Λ)
def reach (F:StableField) (Λ:ℝ):= exp (stretch F Λ / 4)
lemma dim_one (F:StableField):1≤(F.degree:ℝ):= by
 exact_mod_cast (show 1≤ F.degree from F.degree_pos)
lemma z277 (F:StableField) (Λ:ℝ):stretch F Λ*F.degree=Λ:=
 a56 Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')
namespace Span
variable (env:Span F M₀ Λ)
include env
lemma pos:0 < M₀:= by linarith [env.min]
lemma long:10000*M₀^3≤ stretch F Λ:= by
 apply (le_div_iff₀ (a71.mpr F.degree_pos)).mpr
 exact (a1 env.dim (by have:= env.pos; positivity:
  0≤10000*M₀^3)).trans (by linarith only [env.wide])
lemma square:10000*M₀^2≤ stretch F Λ:= by
 nlinarith [a12 (a16 M₀) (show 0≤ M₀-1 by linarith [env.min]),env.long]
lemma enough:10000*M₀≤ stretch F Λ:= by nlinarith [env.square,env.min]
lemma covered:10000*M₀^2≤Λ:= by
 nlinarith [env.square,z277 F Λ,dim_one F,env.enough,env.pos]
lemma large:1000000≤Λ:= by nlinarith [env.covered,env.min]
set_option maxHeartbeats 1600000 in
lemma small_reps (hi:I≠0) (hl:logN I≤Λ/8) (x₀:𝓞 F.K):
  ∃ y₀∈Lattice.box F.K (reach F Λ),x₀ - y₀∈I:= by
 let r:= stretch F Λ
 have ds:deg F.K=(F.degree:ℝ):= rfl
 have hs:logN I+delta F.K/2+2*deg F.K≤
   ∑ w:InfinitePlace F.K,(w.mult:ℝ)*(r/6):= by
  rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  change _≤ deg F.K*(stretch F Λ/6)
  rw [ds]
  nlinarith [env.dim,env.disc,env.covered,env.min,z277 F Λ]
 obtain ⟨v,hv,hv',h⟩:= z269 hi _ hs
 obtain ⟨B⟩:= PrimeMass.frame env.disc
 obtain ⟨y,hy,hd⟩:= rounded B hv' ((mem_box (R:= exp (r/6))).mpr
  (fun σ => h (InfinitePlace.mk σ))) x₀
 refine ⟨y,mem_box.mpr fun σ => (mem_box.mp hy σ).trans ?_,Ideal.mem_of_dvd _ hd hv⟩
 calc
  _≤ exp M₀*exp (PrimeMass.height F M₀)*exp (r/6):= by
   gcongr
   linarith [env.dim,a3 M₀]
  _≤ reach F Λ:= by
   rw [← exp_add,← exp_add,reach,a4]
   unfold r PrimeMass.height
   nlinarith [env.min,env.dim,env.square]
end Span
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {x t z:ℂ} {s:Segment} {J K:ℝ} {F:StableField}
variable {v w:ℂ} {a b e h ρ:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {v₀ w₀:𝓞 F.K} {I₀:NZ F.K}
namespace Wide
open z6 z7
variable {I J:Ideal (𝓞 F.K)}
abbrev Frequency (F:StableField):= AddChar (𝓞 F.K) ℂ
def periodic (I:Ideal (𝓞 F.K)) (χ:Frequency F):Prop:= ∀ x∈I,χ x=1
def extend (I₀:NZ F.K) (χ:AddChar (Residues I₀) ℂ):Frequency F:=
 χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom
def spectrum (I₀:NZ F.K):Finset (Frequency F):=
 univ.image (extend I₀)
def wave (χ:Frequency F) (z:ℂ):= χ (reprZ F z)
lemma nz (I₀:NZ F.K):I₀.val≠0:= nonZeroDivisors.ne_zero I₀.property
variable {χ:Frequency F}
lemma periodic.mono (h:periodic I χ) (hk:J≤ I):periodic J χ:=
 fun x hx => h x (hk hx)
lemma periodic.sup (h:periodic I χ) (h':periodic J χ):periodic (I ⊔ J) χ:= by
 intro x hx
 obtain ⟨a,ha,b,hb,rfl⟩:= Submodule.mem_sup.mp hx
 rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]
lemma periodic.eq (h:periodic I χ) (hv:v₀ - w₀∈I):χ v₀=χ w₀:= by
 calc
  _=χ (v₀ - w₀+w₀):= by rw [sub_add_cancel]
  _=_:= by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]
lemma ext_apply (I₀:NZ F.K) (f:AddChar (Residues I₀) ℂ) (v:𝓞 F.K):
  extend I₀ f v=f (Ideal.Quotient.mk I₀.val v):= rfl
lemma ext_inj (I₀:NZ F.K):Function.Injective (extend I₀):= by
 intro f g h
 apply AddChar.ext
 intro x
 obtain ⟨v,rfl⟩:= Ideal.Quotient.mk_surjective x
 exact congrArg (fun t:Frequency F => t v) h
lemma z164:χ∈spectrum I₀ ↔ periodic I₀.val χ:= by
 constructor
 ·intro h
  obtain ⟨f,_,rfl⟩:= a11.mp h
  intro x hx
  rw [ext_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
 ·intro h
  let ρ:= Ideal.Quotient.mk I₀.val
  let s:= Function.invFun ρ
  have hs (x:Residues I₀):ρ (s x)=x:=
   Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
  have e (v:𝓞 F.K):χ (s (ρ v))=χ v:=
   h.eq (Ideal.Quotient.eq.mp (hs _))
  let f:AddChar (Residues I₀) ℂ:=
   { toFun:= fun z => χ (s z)
     map_zero_eq_one':= by rw [← map_zero ρ,e,AddChar.map_zero_eq_one]
     map_add_eq_mul':= by
      intro a b
      conv_lhs => rw [← hs a,← hs b,← map_add,e,AddChar.map_add_eq_mul] }
  exact a11.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩
lemma z272 (h:χ∈spectrum I₀):Phase (integral F) (wave χ):= by
 obtain ⟨f,_,rfl⟩:= a11.mp h
 exact (z16 I₀).phase f
lemma fourier (I₀:NZ F.K) (v w:𝓞 F.K):
  ∑ χ∈spectrum I₀,χ v*conj (χ w) =
   if v - w∈I₀.val then (sizeI I₀:ℂ) else 0:= by
 rw [spectrum,a67 (ext_inj _).injOn]
 simp only [ext_apply]
 rw [full_orth,res_q,Ideal.Quotient.eq]
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x z:ℂ} {J K:ℝ} {F:StableField}
variable {v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {I₀:NZ F.K}
namespace Wide
open z6 z7
variable {I J:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
variable {χ ψ:Frequency F}
def Short (Λ:ℝ) (χ:Frequency F):Prop:=
 ∃ I₀:NZ F.K,logN I₀.val≤Λ/16∧χ∈spectrum I₀
lemma Short.phase (h:Short Λ χ):Phase (integral F) (wave χ):= by
 obtain ⟨_,_,hm⟩:= h
 exact z272 hm
lemma periodic.div (h:periodic I χ) (h':periodic J ψ):
  periodic (I*J) (χ/ψ):= by
 intro x hx
 rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
  h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]
lemma at_eval (χ:Frequency F) (x:𝓞 F.K):wave χ (F.evalC x)=χ x:= by
 rw [wave,rep_eval]
lemma eval_in (F:StableField) (x:𝓞 F.K):F.evalC x∈integral F:= ⟨x,rfl⟩
lemma sub_wave (h:Phase (integral F) (wave ψ)) (χ:Frequency F) (x:ℂ):
  wave (χ/ψ) x=wave χ x*conj (wave ψ x):= by
 have hm:= h.neg (eval_in F (reprZ F x))
 rw [← map_neg,at_eval,at_eval] at hm
 exact congrArg (fun z => χ (reprZ F x)*z) hm
lemma far {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {f:AddChar Γ ℂ} (hf:f≠1):
  ∃ x,1≤‖f x - 1‖:= by
 by_contra! h
 have hh:= (a66 (univ:Finset Γ) (fun x => f x - 1)).trans_lt
  (sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x))
 simpa [a41,AddChar.sum_eq_zero_of_ne_one hf] using hh
lemma Short.apart (env:Span F M₀ Λ) (h:Short Λ χ) (h':Short Λ ψ) (hne:χ≠ψ):
  Phase (integral F) (wave (χ/ψ))∧
  ∃ z∈Lattice.box F.K (reach F Λ),1≤‖wave (χ/ψ) (F.evalC z) - 1‖:= by
 obtain ⟨I,hi,hm⟩:= h
 obtain ⟨J,hj,hn⟩:= h'
 have hc:χ/ψ∈spectrum (I*J):=
  z164.mpr ((z164.mp hm).div (z164.mp hn))
 refine ⟨z272 hc,?_⟩
 obtain ⟨f,_,hf⟩:= a11.mp hc
 have hfn:f≠1:= by
  intro h
  apply hne
  apply div_eq_one.mp
  rw [← hf,h]
  exact AddChar.ext _ _ (fun x => rfl)
 obtain ⟨x,hx⟩:= far hfn
 obtain ⟨v,rfl⟩:= Ideal.Quotient.mk_surjective x
 have hs:logN (I*J).val≤Λ/8:= by
  change logN (I.val*J.val)≤ _
  rw [logN_mul (nz I) (nz J)]
  linarith
 obtain ⟨z,hz,hz'⟩:= env.small_reps (nz (I*J)) hs v
 refine ⟨z,hz,?_⟩
 rw [at_eval,← (z164.mp hc).eq hz',← hf,ext_apply]
 exact hx
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U B:Finset ℂ} {x y z:ℂ} {H J K:ℝ} {n r:ℕ} {F:StableField}
variable {v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {J:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
def cube (F:StableField) (H:ℝ):= (Lattice.box F.K H).image F.evalC
lemma mem_cube:x∈cube F H ↔ Whole F x H:= by
 constructor
 ·intro h
  obtain ⟨v,hv,rfl⟩:= a11.mp h
  exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom,v,rfl,mem_box.mp hv⟩
 ·intro h
  exact a11.mpr ⟨_,reprZ_box h,eval_rep (whole_in h)⟩
lemma cube_zero (F:StableField) (h:0≤ H):0∈cube F H:= by
 exact a11.mpr ⟨0,mem_box.mpr (by simpa),map_zero _⟩
lemma cube_in:∀ x∈cube F H,x∈integral F:=
 fun _ hx => whole_in (mem_cube.mp hx)
lemma cube_card (F:StableField) (h:0≤ H):
  ((cube F H).card:ℝ)≤(2*H+1)^F.degree:= by
 rw [cube,a17 _ F.z90]
 exact card_box _ h
lemma in_cube {J:ℝ} (h:U⊆cube F H) (hn:(n:ℝ)*H≤ J):
  n • U⊆cube F J:=
 fun _ hx => mem_cube.mpr ((Whole.nsmul (fun _ hu => mem_cube.mp (h hu)) hx).mono hn)
namespace Span
def bill (M₀ Λ:ℝ):= exp (Λ+2*M₀^2)
variable (env:Span F M₀ Λ)
include env
lemma rpos:1000000≤ stretch F Λ:= by linarith [env.enough,env.min]
lemma basis_card (h:P⊆cube F (radius F M₀ Λ)):
  (P.card:ℝ)≤ bill M₀ Λ:= by
 have hh:0≤ radius F M₀ Λ:= (exp_pos _).le
 apply (a70.mpr (a10 h)).trans
 apply (cube_card F hh).trans
 have hc:2*radius F M₀ Λ+1≤ exp (2*M₀+stretch F Λ):= by
  rw [radius,show 2*M₀+stretch F Λ=M₀+(M₀+stretch F Λ) by ring,exp_add M₀ (M₀+stretch F Λ)]
  have h1:1≤ exp (M₀+stretch F Λ):= a37.mpr (by linarith [env.min,env.rpos])
  nlinarith [a3 M₀,env.min]
 refine (a9 (by positivity) hc F.degree).trans ?_
 rw [← a20,bill,a4]
 nlinarith [env.dim,env.min,z277 F Λ]
set_option maxHeartbeats 1600000 in
lemma shift_card (h:P⊆cube F (radius F M₀ Λ)) (hb:B⊆cube F (exp (stretch F Λ))):
  ((P - (16*F.degree) • B).card:ℝ)≤ exp (Λ+3*M₀^2):= by
 let r:= stretch F Λ
 have eh:0≤ radius F M₀ Λ:= (exp_pos _).le
 have eb:exp r*(16*(F.degree:ℝ))≤ radius F M₀ Λ:= by
  rw [radius,add_comm,exp_add]
  apply a1 _ (exp_pos _).le
  have hh:= a3 (M₀/2)
  rw [show M₀=M₀/2+M₀/2 by ring,exp_add]
  nlinarith [env.min,env.dim]
 have hi:P - (16*F.degree) • B⊆cube F (2*radius F M₀ Λ):= by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩:= mem_sub.mp hx
  apply mem_cube.mpr
  refine ((mem_cube.mp (h hy)).sub (Whole.nsmul (fun _ hx => mem_cube.mp (hb hx)) hz)).mono ?_
  push_cast
  change _+16*(F.degree:ℝ)*exp r≤ _
  linarith
 apply (a70.mpr (a10 hi)).trans
 apply (cube_card F (show 0≤2*radius F M₀ Λ by positivity)).trans
 have hc:2*(2*radius F M₀ Λ)+1≤ exp (3*M₀+stretch F Λ):= by
  rw [radius,show 3*M₀+stretch F Λ=2*M₀+(M₀+stretch F Λ) by ring,exp_add (2*M₀)]
  have h1:1≤ exp (M₀+stretch F Λ):= a37.mpr (by linarith [env.min,env.rpos])
  nlinarith [a3 (2*M₀),env.min]
 refine (a9 (by positivity) hc F.degree).trans ?_
 rw [← a20,a4]
 nlinarith [env.dim,env.min,z277 F Λ]
end Span
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U B:Finset ℂ} {x:ℂ} {k n r:ℕ} {F:StableField}
variable {a e h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {M₀ Λ:ℝ}
lemma slow_step {a:ℝ} (ha:0 < a) (hb:a≤1/4)
  (h:((n • U).card:ℝ) < exp (n*a)):
  ∃ k < n,2*(((k • U+U).card:ℝ) - (k • U).card)≤4*a*(k • U).card:= by
 have e:exp a≤1+2*a:= (exp_bound_div_one_sub_of_interval ha.le
  (by linarith)).trans ((a39 (by linarith:0 < 1-a)).mpr (by nlinarith))
 by_contra! hn
 suffices hh:∀ i≤ n,exp (i*a)≤((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
 intro i hi
 induction i with
 | zero => simp
 | succ i ih =>
  have hi':i < n:= hi
  rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
  refine (a25 (ih hi'.le) e (exp_pos _).le (a69 _)).trans ?_
  linarith [hn i hi']
namespace Span
variable (env:Span F M₀ Λ)
include env
set_option maxHeartbeats 1600000 in
lemma cushion:
  ∃ B⊆cube F (exp (stretch F Λ)),B.Nonempty∧
   2*(((B+cube F (reach F Λ)).card:ℝ) - B.card)≤ exp (-(stretch F Λ/8))*B.card:= by
 let r:= stretch F Λ
 let U:= cube F (reach F Λ)
 let n:= ⌈16*Λ*exp (r/8)⌉₊
 let a:= exp (-(r/8))/4
 have hr:1000000≤ r:= env.rpos
 have hr':10000*(F.degree:ℝ)≤ r:= by unfold r; linarith [env.enough,env.dim]
 have hr2:r*F.degree=Λ:= z277 F Λ
 have hn:(n:ℝ)*reach F Λ≤ exp r:= by
  have hl:0 < Λ:= by linarith [env.large]
  have h1:(n:ℝ)≤(16*Λ+1)*exp (r/8):= by
   exact (Nat.ceil_lt_add_one (by positivity:0≤16*Λ*exp (r/8))).le.trans
     (by linarith [a3 (r/8)])
  have h2:16*Λ+1≤ exp (r/2):= by
   rw [show r/2=r/4+r/4 by ring,exp_add]
   nlinarith [a3 (r/4)]
  unfold reach
  change (n:ℝ)*exp (r/4)≤ _
  refine (a0 (h1.trans
   (a0 h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,a4]
  linarith
 have small (k:ℕ) (h:k≤ n):k • U⊆cube F (exp r):=
  in_cube (Subset.refl _) ((a0 (a70.mpr h)
   (exp_pos _).le).trans hn)
 have hh:(n:ℝ)*a≥4*Λ:= by
  calc
   _≥(16*Λ*exp (r/8))*a:=
     a0 (Nat.le_ceil _) (by unfold a; positivity)
   _=4*Λ:= by rw [show a=(exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
 have hw:((n • U).card:ℝ) < exp (n*a):= by
  have sub:n • U⊆cube F (radius F M₀ Λ):= fun x hx => mem_cube.mpr
   ((mem_cube.mp (small n le_rfl hx)).mono (a4.mpr (by unfold r; linarith [env.min])))
  apply (env.basis_card sub).trans_lt
  rw [bill,exp_lt_exp]
  linarith [env.covered,env.large]
 have ha:0 < a:= by unfold a; positivity
 have hb:a≤1/4:= by
  unfold a
  gcongr
  exact a47.mpr (by linarith)
 obtain ⟨k,hk,h⟩:= slow_step ha hb hw
 exact ⟨k • U,small k hk.le,
  ⟨0,Finset.zero_mem_nsmul (cube_zero F (exp_pos _).le)⟩,
  by rw [show exp (-(stretch F Λ/8))=4*a by unfold a r; ring]; exact h⟩
end Span
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U B:Finset ℂ} {x z:ℂ} {F:StableField}
variable {b d h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
namespace Wide
open z6 z7
variable {M₀ Λ:ℝ}
variable {χ ψ:Frequency F} {𝒳:Finset (Frequency F)}
namespace Span
variable (env:Span F M₀ Λ)
include env
lemma z71 (hb:B⊆cube F (exp (stretch F Λ))) (hn:B.Nonempty)
  (hm:2*(((B+cube F (reach F Λ)).card:ℝ) - B.card)≤ exp (-(stretch F Λ/8))*B.card)
  (h:Short Λ χ) (h':Short Λ ψ) (he:χ≠ψ):
  (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree)≤ exp (-2*Λ):= by
 obtain ⟨ha,z,hz,hf⟩:= h.apart env h' he
 have ht:= phase_move ha (fun x hx => cube_in x (hb hx))
  (cube_zero F (exp_pos _).le) (a8 F.evalC hz) (eval_in F z)
 have hc:corr B (wave χ) (wave ψ)=∑ x∈B,wave (χ/ψ) x:=
  a15 rfl (fun x _ => (sub_wave h'.phase χ x).symm)
 rw [hc]
 have hd:0 < (B.card:ℝ):= a71.mpr hn.card_pos
 have hl:= (a39 hd).mpr ((a50 (a38 _)
  hf).trans (ht.trans hm))
 apply (a9 (by positivity) hl _).trans
 rw [← a20,a4]
 push_cast
 linarith [z277 F Λ]
set_option maxHeartbeats 1600000 in
lemma test_box (hs:∀ χ∈𝒳,Short Λ χ):
  Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
   (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))):= by
 obtain ⟨B,hb,hn,hm⟩:= env.cushion
 have h:Tested B 𝒳 (fun _ => 1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)):= by
  intro χ hχ
  apply le_trans (b:= ∑ ψ∈𝒳,((if χ=ψ then (1:ℝ) else 0)+exp (-2*Λ)))
  ·apply a6
   intro ψ hψ
   rw [one_mul]
   split
   ·exact (pow_le_one₀ (z191 B _ _)
      (overlap_le (hs χ hχ).phase (hs ψ hψ).phase B)).trans
       (a31 (exp_pos _).le)
   · rename_i he
     rw [zero_add]
     exact env.z71 hb hn hm (hs χ hχ) (hs ψ hψ) he
  ·rw [a28,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,a30,nsmul_eq_mul]
 intro f
 apply (h.lift (fun _ _ => a45) (fun χ hχ => (hs χ hχ).phase)
  hn (fun x hx => cube_in x (hb hx)) cube_in f).trans
 exact a0 (a0
  (env.shift_card (Subset.refl _) hb) (by positivity))
  (Energy.nonneg (fun _ _ => a45) _)
set_option maxHeartbeats 1600000 in
lemma synthesis (hs:∀ χ∈𝒳,Short Λ χ):
  Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
   (exp (Λ+4*M₀^2)):= by
 have h:= env.test_box hs
 have h0:= h.dual (fun _ _ => a45) (by positivity)
  (singleton_subset_iff.mpr (cube_zero F (exp_pos _).le)) (fun _ => 1)
 have h1:∀ χ∈𝒳,wave χ 0=1:= fun χ hχ => (hs χ hχ).phase.zero
 simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at h0
 have hc:(𝒳.card:ℝ)≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)):= by
  have h':∑ χ∈𝒳,‖wave χ 0‖^2=∑ _∈𝒳,(1:ℝ):=
   a15 rfl (fun χ hχ => by rw [h1 χ hχ,norm_one,one_pow])
  rw [h'] at h0
  simpa using h0
 have hl:exp (Λ+3*M₀^2)*exp (-2*Λ)≤1/2:= by
  rw [← exp_add,show Λ+3*M₀^2+ -2*Λ=-(Λ-3*M₀^2) by ring,exp_neg]
  rw [inv_eq_one_div]
  gcongr
  linarith [env.large,env.covered,a3 (Λ-3*M₀^2)]
 have he:exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))≤ exp (Λ+4*M₀^2):= by
  apply le_trans (b:= exp (Λ+3*M₀^2)*2)
  ·linarith [a0 hl (a69 (α:= ℝ) 𝒳.card)]
  ·rw [show Λ+4*M₀^2=(Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
   gcongr
   nlinarith [a3 (M₀^2),env.min]
 exact fun f => (h f).trans (a0 he
  (Energy.nonneg (fun _ _ => a45) _))
lemma z270 (hs:∀ χ∈𝒳,Short Λ χ) (hu:U⊆cube F (radius F M₀ Λ))
  (d:ℂ→ℂ):
  ∑ χ∈𝒳,‖∑ x∈U,d x*wave χ x‖^2≤ exp (Λ+4*M₀^2)*∑ x∈U,‖d x‖^2:= by
 simpa only [one_mul] using
  (env.synthesis hs).dual (fun _ _ => a45) (exp_pos _).le hu d
end Span
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U A:Finset ℂ} {S:Finset z0} {p:ℂ} {K:ℝ} {F:StableField}
variable {e h T:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {I₀:NZ F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)} {Λ:ℝ}
variable {χ:Frequency F}
lemma z189 (h:p₀ ∉ T₀):IsCoprime p₀.asIdeal (factors T₀):= by
 apply IsCoprime.prod_right
 exact fun q hq => Ideal.isCoprime_iff_sup_eq.mpr
  (p₀.isMaximal.coprime_of_ne q.isMaximal
   (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))
set_option maxHeartbeats 1600000 in
lemma periodic.required (hm:periodic (I*factors S₀) χ) (h:¬periodic I χ):
  ∃ p∈S₀,∀ T,periodic (I*factors T) χ→ p∈T:= by
 induction S₀ using Finset.induction_on with
 | empty => simp [factors] at hm; exact (h hm).elim
 | @insert p A hp ih =>
  by_cases hA:periodic (I*factors A) χ
  ·obtain ⟨q,hq,hq'⟩:= ih hA
   exact ⟨q,mem_insert_of_mem hq,hq'⟩
  refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
  by_contra hpt
  have e:p.asIdeal ⊔ factors T=⊤:=
   Ideal.isCoprime_iff_sup_eq.mp (z189 hpt)
  have h1:periodic (I*factors A*p.asIdeal) χ:= by
   rw [a19,mul_comm (factors A)]
   simpa only [factors,prod_insert hp] using hm
  have h2:periodic (I*factors A*factors T) χ:= by
   rw [a68]
   exact ht.mono Ideal.mul_le_left
  have hh:= h1.sup h2
  rw [← Ideal.mul_sup,e,Ideal.mul_top] at hh
  exact hA hh
def attachI (I₀:NZ F.K) (T:Finset (Place F.K)):= I₀*packet T 1
lemma attach_val (I₀:NZ F.K) (T:Finset (Place F.K)):
  (attachI I₀ T).val=I₀.val*factors T:= by
 change I₀.val*(packet T 1).val=_
 simp only [packet_val,pow_one,factors]
lemma attach_log (I₀:NZ F.K) (T:Finset (Place F.K)):
  logN (attachI I₀ T).val=logN I₀.val+price T:= by
 change logN (I₀.val*(packet T 1).val)=_
 rw [logN_mul (nz _) (nz _),packet_log]
def prob (S₀:Finset (Place L₀)):= ∏ p∈S₀,chance p
lemma prob_pos (T:Finset (Place L₀)):0 < prob T:=
 prod_pos (fun _ _ => chance_pos _)
lemma prob_union {T U:Finset (Place L₀)} (h:Disjoint T U):
  prob (T ∪ U)=prob T*prob U:= prod_union h
lemma prob_val (T:Finset (Place L₀)):prob T=exp (-price T):= by
 simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (z209 _)]
lemma z214 (T:Finset (Place L₀)):
  ∑ S∈T.powerset,prob S≤ exp (volume T):= by
 rw [volume,exp_sum]
 unfold prob
 rw [← prod_one_add]
 apply prod_le_prod (fun i _ => add_nonneg a45 (chance_pos _).le)
 exact fun i _ => by linarith [a3 (chance i)]
lemma z22 (I₀:NZ F.K) (T:Finset (Place F.K)):
  (sizeI (attachI I₀ T))⁻¹=(sizeI I₀)⁻¹*prob T:= by
 rw [attachI,sizeI_mul,z197,prob_val,exp_neg,mul_inv,a74,one_mul]
def novel (I₀:NZ F.K) (T:Finset (Place F.K)):=
 spectrum (attachI I₀ T) \ spectrum I₀
lemma z180 (h:χ∈novel I₀ S₀):
  ∃ p∈S₀,∀ T,χ∈novel I₀ T→ p∈T:= by
 obtain ⟨hm,hn⟩:= mem_sdiff.mp h
 rw [z164,attach_val] at hm
 obtain ⟨p,hp,hh⟩:= hm.required (mt z164.mpr hn)
 exact ⟨p,hp,fun T ht => hh T (by
  rw [← attach_val,← z164]; exact (mem_sdiff.mp ht).1)⟩
lemma z179 (h:χ∈novel I₀ S₀)
  (hl:logN I₀.val+price S₀≤Λ/16):Short Λ χ:=
 ⟨_,by rwa [attach_log],(mem_sdiff.mp h).1⟩
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {A:Finset ℂ} {S:Finset z0} {g:Motion} {x y p t:ℂ} {s:Segment} {C Y K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {a b e h T:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {χ:Frequency F} {𝒳:Finset (Frequency F)}
variable {𝒟:Finset (Finset (Place F.K))}
lemma p_cost (hp:Y≤ log (primeSize p₀)):chance p₀≤ exp (-Y):= by
 rw [chance,exp_neg]
 exact (inv_le_inv₀ (z209 _) (exp_pos _)).mpr ((le_log_iff_exp_le (z209 _)).mp hp)
lemma z239 (h:𝒟⊆S₀.powerset) (hp:∀ T∈𝒟,p₀∈T):
  ∑ T∈𝒟,prob T≤ chance p₀*exp (volume S₀):= by
 let g:= fun T:Finset (Place F.K) => T.erase p₀
 have h1:Set.InjOn g (𝒟:Set (Finset (Place F.K))):= by
  intro x hx y hy e
  have he:= congrArg (insert p₀) e
  simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
 have h2:𝒟.image g⊆S₀.powerset:= by
  intro _ ht
  obtain ⟨T,hT,rfl⟩:= a11.mp ht
  exact a60.mpr ((erase_subset _ _).trans (a60.mp (h hT)))
 calc
  _=chance p₀*∑ T∈𝒟.image g,prob T:= by
   rw [a67 h1,mul_sum]
   exact a15 rfl (fun T hT => (mul_prod_erase T chance (hp T hT)).symm)
  _≤ _:= a1
   ((a7 h2 (fun T _ _ => (prob_pos T).le)).trans
     (z214 S₀)) (chance_pos _).le
lemma novel_mass (h:𝒟⊆S₀.powerset)
  (hp:∀ p∈S₀,Y≤ log (primeSize p)) (hc:χ∈𝒟.biUnion (novel I₀)):
  ∑ T∈𝒟 with χ∈novel I₀ T,prob T≤ exp (volume S₀ - Y):= by
 obtain ⟨T,hT,ht⟩:= mem_biUnion.mp hc
 obtain ⟨p,hp',hr⟩:= z180 ht
 have hy:= p_cost (hp p (a60.mp (h hT) hp'))
 rw [sub_eq_neg_add,exp_add]
 exact (z239 ((a13 _ _).trans h)
  (fun A hA => hr A (a2.mp hA).2)).trans
  (a0 hy (exp_pos _).le)
lemma z244 {ι ι':Type} (S:Finset ι) (t:ι→ Finset ι')
  (a:ι→ℝ) (b:ι'→ℝ):
  ∑ i∈S,a i*∑ j∈t i,b j =
  ∑ j∈S.biUnion t,(∑ i∈S with j∈t i,a i)*b j:= by
 simp only [a35,mul_sum,sum_mul,ite_mul,zero_mul]
 rw [sum_comm (s:= S.biUnion t)]
 refine a15 rfl fun i hi => ?_
 rw [← a35]
 have h:(S.biUnion t).filter (·∈t i)=t i:= by
  ext j
  exact a2.trans ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
 rw [h]
lemma z284 {f:Frequency F→ℝ} (hn:∀ χ,0≤ f χ)
  (hf:∀ 𝒳,(∀ χ∈𝒳,Short Λ χ)→∑ χ∈𝒳,f χ≤ C)
  (h:𝒟⊆S₀.powerset) (hp:∀ p∈S₀,Y≤ log (primeSize p))
  (hl:∀ T∈𝒟,logN I₀.val+price T≤Λ/16):
  ∑ T∈𝒟,prob T*∑ χ∈novel I₀ T,f χ≤ exp (volume S₀ - Y)*C:= by
 rw [z244]
 apply le_trans (b:= exp (volume S₀ - Y)*∑ χ∈𝒟.biUnion (novel I₀),f χ)
 ·rw [mul_sum]
  exact a6 fun χ hχ => a0 (novel_mass h hp hχ) (hn χ)
 apply a1 _ (exp_pos _).le
 apply hf
 intro χ hχ
 obtain ⟨T,hT,ht⟩:= mem_biUnion.mp hχ
 exact z179 ht (hl T hT)
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {A B:Finset ℂ} {x p t z:ℂ} {C H K:ℝ} {r:ℕ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type}
open z2 z3.z5
variable {I₀:NZ F.K}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
variable {χ:Frequency F} {𝒳:Finset (Frequency F)}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
def massAt (A:Finset α) (r:α→ℂ) (χ:Frequency F):ℂ:= ∑ x∈A,wave χ (r x)
def billAt (A:Finset α) (r:α→ℂ) (B:Finset ι₀) (t:ι₀→ℂ) (χ:Frequency F):=
 ‖massAt A r χ‖*‖massAt B t χ‖
def SumBound (F:StableField) (Λ C:ℝ) (A:Finset α) (r:α→ℂ) (B:Finset ι₀)
  (t:ι₀→ℂ):=
 ∀ 𝒳:Finset (Frequency F),(∀ χ∈𝒳,Short Λ χ)→∑ χ∈𝒳,billAt A r B t χ≤ C
def Classes (F:StableField) (Λ H:ℝ) (A:Finset α) (r:α→ℂ):=
 ∀ 𝒳:Finset (Frequency F),(∀ χ∈𝒳,Short Λ χ)→∑ χ∈𝒳,‖massAt A r χ‖^2≤ H
lemma Classes.pair (ha:Classes F Λ H A₁ r₁) (hb:Classes F Λ K B₁ r₂):
  SumBound F Λ (√H*√K) A₁ r₁ B₁ r₂:= by
 intro 𝒳 h𝒳
 apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
  (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
 exact a25 (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
  (sqrt_nonneg _) (sqrt_nonneg _)
lemma Span.classes (env:Span F M₀ Λ) (h:Set.InjOn r₁ ↑A₁)
  (hs:∀ x∈A₁,Whole F (r₁ x) (radius F M₀ Λ)):
  Classes F Λ (exp (Λ+4*M₀^2)*A₁.card) A₁ r₁:= by
 have hi:A₁.image r₁⊆cube F (radius F M₀ Λ):= by
  intro z hz
  obtain ⟨x,hx,rfl⟩:= a11.mp hz
  exact mem_cube.mpr (hs _ hx)
 intro 𝒳 h𝒳
 simpa only [one_mul,norm_one,one_pow,a30,nsmul_eq_mul,mul_one,
  a57 h,a67 h,massAt] using env.z270 h𝒳 hi (fun _ => 1)
lemma Span.pair (env:Span F M₀ Λ) (ha:Set.InjOn r₁ ↑A₁)
  (hs:∀ x∈A₁,Whole F (r₁ x) (radius F M₀ Λ))
  (hb:Set.InjOn r₂ ↑B₁) (ht:∀ x∈B₁,Whole F (r₂ x) (radius F M₀ Λ)):
  SumBound F Λ (exp (Λ+4*M₀^2)*(√(A₁.card:ℝ)*√(B₁.card:ℝ))) A₁ r₁ B₁ r₂:= by
 have h:= (env.classes ha hs).pair (env.classes hb ht)
 rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
  Real.mul_self_sqrt (exp_pos _).le] at h
 exact h
def collision (I:NZ F.K) (r:α→ℂ) (t:ι₀→ℂ) (x:α × ι₀):ℝ:=
 if reprZ F (r x.1) - reprZ F (t x.2)∈I.val then 1 else 0
def sample (F:StableField) (r:α→ℂ) (t:ι₀→ℂ) (x:α × ι₀) (p:Place F.K):ℝ:=
 if reprZ F (r x.1) - reprZ F (t x.2)∈p.asIdeal then 1 else 0
lemma z51 (I₀:NZ F.K) (x:α × ι₀):0≤ collision I₀ r₁ r₂ x:= by
 unfold collision; split <;> simp
lemma z247 (F:StableField) (x:α × ι₀) (p:Place F.K):
  sample F r₁ r₂ x p∈Set.Icc (0:ℝ) 1:= by unfold sample; split <;> simp
lemma z52 (I₀:NZ F.K) (A₁:Finset α) (r₁:α→ℂ)
  (B₁:Finset ι₀) (r₂:ι₀→ℂ):
  ((∑ x∈A₁ ×ˢ B₁,collision I₀ r₁ r₂ x:ℝ):ℂ) =
  (↑(sizeI I₀):ℂ)⁻¹*
   ∑ χ∈spectrum I₀,massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ):= by
 have he (χ:Frequency F):massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ) =
   ∑ x∈A₁ ×ˢ B₁,wave χ (r₁ x.1)*conj (wave χ (r₂ x.2)):= by
  rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
 simp_rw [he]
 rw [sum_comm,mul_sum,Complex.ofReal_sum]
 refine a15 rfl fun x _ => ?_
 unfold wave
 rw [fourier,collision]
 split
 ·rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sizeI_pos _).ne')]
 ·rw [Complex.ofReal_zero,mul_zero]
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {x p:ℂ} {C Y K:ℝ} {F:StableField}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type}
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {χ:Frequency F} {𝒳:Finset (Frequency F)}
variable {𝒟:Finset (Finset (Place F.K))}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
def incidence (I₀:NZ F.K) (A₁:Finset α) (r₁:α→ℂ)
  (B₁:Finset ι₀) (r₂:ι₀→ℂ):= ∑ x∈A₁ ×ˢ B₁,collision I₀ r₁ r₂ x
lemma z125 (I₀:NZ F.K):0≤ incidence I₀ A₁ r₁ B₁ r₂:=
 a51 (fun x _ => z51 I₀ x)
lemma z26 (χ:Frequency F):0≤ billAt A₁ r₁ B₁ r₂ χ:=
 a12 (a38 _) (a38 _)
lemma z174 (𝒳:Finset (Frequency F)):
  ‖∑ χ∈𝒳,massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ)‖≤
   ∑ χ∈𝒳,billAt A₁ r₁ B₁ r₂ χ:= by
 apply (a66 _ _).trans
 simp [billAt]
lemma SumBound.z124 (hb:SumBound F Λ C A₁ r₁ B₁ r₂)
  (hl:logN I₀.val≤Λ/16):incidence I₀ A₁ r₁ B₁ r₂≤(sizeI I₀)⁻¹*C:= by
 have hn:incidence I₀ A₁ r₁ B₁ r₂=‖(incidence I₀ A₁ r₁ B₁ r₂:ℂ)‖:= by
  rw [Complex.norm_real,Real.norm_eq_abs,a49 (z125 _)]
 rw [hn,incidence,z52,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos (sizeI_pos _)]
 exact a1 ((z174 _).trans
  (hb _ (fun _ h => ⟨_,hl,h⟩))) (inv_pos.mpr (sizeI_pos _)).le
lemma z271 (I₀:NZ F.K) (T:Finset (Place F.K)):
  spectrum I₀⊆spectrum (attachI I₀ T):=
 fun _ h => z164.mpr ((z164.mp h).mono Ideal.mul_le_left)
set_option maxHeartbeats 1600000 in
lemma z98 (I₀:NZ F.K) (T:Finset (Place F.K)):
  |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂*prob T|≤
   (sizeI I₀)⁻¹*(prob T*∑ χ∈novel I₀ T,billAt A₁ r₁ B₁ r₂ χ):= by
 let f:= fun χ:Frequency F => massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ)
 have he:((incidence (attachI I₀ T) A₁ r₁ B₁ r₂ -
   incidence I₀ A₁ r₁ B₁ r₂*prob T:ℝ):ℂ) =
   (↑((sizeI I₀)⁻¹*prob T):ℂ)*∑ χ∈novel I₀ T,f χ:= by
  rw [Complex.ofReal_sub,Complex.ofReal_mul,incidence,incidence,
   z52,z52,novel,sum_sdiff_eq_sub (z271 _ _),
   ← Complex.ofReal_inv,z22]
  unfold f
  push_cast
  ring
 rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos (mul_pos (inv_pos.mpr (sizeI_pos _)) (prob_pos _)),← a19]
 exact a1 (z174 _) (mul_pos (inv_pos.mpr
  (sizeI_pos _)) (prob_pos _)).le
lemma SumBound.extra (hb:SumBound F Λ C A₁ r₁ B₁ r₂)
  (h:𝒟⊆S₀.powerset) (hp:∀ p∈S₀,Y≤ log (primeSize p))
  (hl:∀ T∈𝒟,logN I₀.val+price T≤Λ/16):
  ∑ T∈𝒟,|incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂*prob T|≤
   ((sizeI I₀)⁻¹*C)*exp (volume S₀ - Y):= by
 apply (a6 (fun T _ => z98 (A₁:= A₁) (r₁:= r₁) (B₁:= B₁)
  (r₂:= r₂) I₀ T)).trans
 rw [← mul_sum,a19,mul_comm C]
 exact a1 (z284 z26 hb h hp hl)
  (inv_pos.mpr (sizeI_pos _)).le
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {V U:Finset ℂ} {S:Finset z0} {x y p:ℂ} {C R Y K:ℝ} {F:StableField}
variable {w:ℂ} {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type}
open z2 z3.z5
variable {v₀:𝓞 F.K} {I₀:NZ F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {𝒟:Finset (Finset (Place F.K))}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
open Bonferroni
variable {Ω:Type} {f:Ω→ Place F.K→ℝ}
lemma z103 {T:Finset (Place F.K)}:
  v₀∈factors T ↔ ∀ p∈T,v₀∈p.asIdeal:= by
 have hv:(packet T 1).val=factors T:= by simp only [packet_val,pow_one,factors]
 rw [← hv,← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,packet_iff]
 simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
def Free (I₀:NZ F.K) (S₀:Finset (Place F.K)):=
 ∀ p∈S₀,IsCoprime I₀.val p.asIdeal
lemma Free.mono (h:Free I₀ S₀) (ht:T₀⊆S₀):Free I₀ T₀:=
 fun _ hp => h _ (ht hp)
lemma Free.attach (h:Free I₀ S₀) (ht:Disjoint S₀ T₀):Free (attachI I₀ T₀) S₀:= by
 intro p hp
 rw [attach_val]
 exact (h _ hp).mul_left (z189 (disjoint_left.mp ht hp)).symm
lemma Free.product (h:Free I₀ S₀) (x:α × ι₀):
  collision I₀ r₁ r₂ x*∏ p∈S₀,sample F r₁ r₂ x p =
   collision (attachI I₀ S₀) r₁ r₂ x:= by
 have hh:IsCoprime I₀.val (factors S₀):= IsCoprime.prod_right h
 unfold sample collision
 rw [prod_boole,attach_val,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
  Submodule.mem_inf,z103]
 split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
def Flat (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (K C:ℝ) (w:Ω→ℝ):Prop:=
 ∀ (U V:Finset (Place F.K)),U⊆S→ V⊆S→ Disjoint U V→
  ∀ 𝒟⊆V.powerset,(∀ T∈𝒟,price U+price T≤ K)→
  ∀ Y,(∀ p∈V,Y≤ log (primeSize p))→
   totalError (fun x => w x*∏ p∈U,f x p) f
     (∑ x∈R,w x*∏ p∈U,f x p) chance 𝒟 R≤
     (C*prob U)*exp (volume V - Y)
structure Regular (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (K C:ℝ) (w:Ω→ℝ):Prop where
 flat:Flat R f S K C w
 nonneg:∀ x∈R,0≤ w x
 mass:∑ x∈R,w x≤ C
 data:∀ x∈R,∀ p∈S,f x p∈Set.Icc 0 1
lemma SumBound.regular (hb:SumBound F Λ C A₁ r₁ B₁ r₂) (hf:Free I₀ S₀)
  (hk:0≤ K) (hl:logN I₀.val+K≤Λ/16):
  Regular (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (collision I₀ r₁ r₂):= by
 refine ⟨?_,fun x _ => z51 _ x,hb.z124 (by linarith),
  fun x _ p _ => z247 _ x p⟩
 intro U V hu hv hd 𝒟 h𝒟 hs y hy
 have hl':∀ T∈𝒟,logN (attachI I₀ U).val+price T≤Λ/16:= by
  intro T hT
  rw [attach_log]
  linarith [hs T hT]
 have he:= hb.extra h𝒟 hy hl'
 have ft:= (hf.mono hv).attach hd.symm
 unfold totalError
 simp_rw [(hf.mono hu).product]
 rw [z22,a68 _ (prob U) C] at he
 refine (le_of_eq ?_).trans he
 refine a15 rfl fun T hT => ?_
 simp_rw [(ft.mono (a60.mp (h𝒟 hT))).product]
 rfl
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {V U:Finset ℂ} {D:Finset Segment} {S:Finset z0} {g:Motion} {x y p t:ℂ} {s:Segment} {c:z0} {C H R X K:ℝ} {F:StableField}
variable {w:ℂ} {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {𝒟:Finset (Finset (Place F.K))}
open Bonferroni
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
def moments (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (𝒟:Finset (Finset (Place F.K)))
  (w:Ω→ℝ):= totalError w f (∑ x∈R,w x) chance 𝒟 R
lemma z53 (R:Finset Ω) (f:Ω→ Place F.K→ℝ)
  (𝒟:Finset (Finset (Place F.K))) (U:Finset α) (c:α→ℝ)
  (g:α→Ω→ℝ) (hc:∀ i∈U,|c i|≤1):
  moments R f 𝒟 (fun x => ∑ i∈U,c i*g i x)≤
   ∑ i∈U,moments R f 𝒟 (g i):= by
 unfold moments totalError
 rw [sum_comm (s:= U)]
 refine a6 fun S _ => ?_
 have he:
   (∑ x∈R,(∑ i∈U,c i*g i x)*∏ p∈S,f x p) -
     (∑ x∈R,∑ i∈U,c i*g i x)*∏ p∈S,chance p =
     ∑ i∈U,c i*((∑ x∈R,g i x*∏ p∈S,f x p) -
     (∑ x∈R,g i x)*∏ p∈S,chance p):= by
  rw [sum_comm (s:= R) (t:= U)]
  simp only [sum_mul,mul_sub,a41,mul_sum,a19]
  rw [sum_comm (s:= R)]
 rw [he]
 apply (abs_sum_le_sum_abs _ _).trans
 exact a6 fun i hi => by
  rw [abs_mul]
  exact a26 (abs_nonneg _) (hc i hi)
set_option maxHeartbeats 1600000 in
lemma Flat.weigh (h:Flat R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (hc:0≤ C) (ha:|a|≤1) (hw:𝒟⊆S₀.powerset) (hk:∀ S∈𝒟,price S+H≤ K)
  (hb:volume S₀≤ X):
  Flat R₀ f T₀ H (C*exp X)
   (fun x => w₁ x*poly 𝒟 (Bonferroni.scale a (f x))):= by
 intro U V hu hv huv 𝒜 hs ht y hy
 let g:= fun (S:Finset (Place F.K)) (x:Ω) => w₁ x*∏ p∈S ∪ U,f x p
 let c:= fun (S:Finset (Place F.K)) => a^S.card
 have hsu (S) (hs:S∈𝒟):= a60.mp (hw hs)
 have he:(fun x => w₁ x*poly 𝒟 (Bonferroni.scale a (f x))*∏ p∈U,f x p) =
   fun x => ∑ S∈𝒟,c S*g S x:= by
  funext x
  rw [poly,mul_sum,sum_mul]
  apply a15 rfl
  intro S hS
  have hd':Disjoint S U:= hd.mono (hsu S hS) hu
  unfold c g Bonferroni.scale
  rw [prod_union hd',prod_mul_distrib,a58]
  ring
 have hh (S) (hS:S∈𝒟):
   moments R₀ f 𝒜 (g S)≤ prob S*((C*prob U)*exp (volume V - y)):= by
  have hh:= hsu S hS
  have hd':Disjoint S U:= hd.mono hh hu
  have hp (D) (hD:D∈𝒜):price (S ∪ U)+price D≤ K:= by
   rw [show price (S ∪ U)=price S+price U from sum_union hd']
   linarith [hk _ hS,ht _ hD]
  have ho:= h (S ∪ U) V (union_subset_union hh hu) (hv.trans subset_union_right)
   (disjoint_union_left.mpr ⟨hd.mono hh hv,huv⟩) 𝒜 hs hp y hy
  rw [prob_union hd'] at ho
  apply ho.trans
  exact le_of_eq (by ring)
 change moments R₀ f 𝒜 _≤ _
 rw [he]
 refine (z53 R₀ f 𝒜 𝒟 c g (fun S _ => ?_)).trans
  ((a6 hh).trans ?_)
 ·unfold c; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
 rw [← sum_mul]
 have hl:∑ S∈𝒟,prob S≤ exp X:=
  (a7 hw (fun S _ _ => (prob_pos S).le)).trans
   ((z214 _).trans (a4.mpr hb))
 exact (a0 hl (by have:= prob_pos U; positivity)).trans
  (le_of_eq (by ring))
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {V:Finset ℂ} {S:Finset z0} {K:ℝ} {k:ℕ} {F:StableField}
variable {a e h T:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
open Bonferroni
variable {Ω:Type} {f:Ω→ Place F.K→ℝ}
lemma avoid_ge {T:Finset α} {f:α→ℝ} (h:∀ i∈T,f i∈Set.Icc 0 1):
  0≤ avoid T f:= prod_nonneg fun i hi => sub_nonneg.mpr (h i hi).2
lemma bonf_sign {T:Finset α} {f:α→ℝ} (h:∀ i∈T,f i∈Set.Icc 0 1)
  (k:ℕ):0≤(-1:ℝ)^k*(avoid T f - approx k T f):= by
 induction T using Finset.induction_on generalizing k with
 | empty =>
  cases k <;> simp [approx,poly,chunks,avoid,filter_singleton]
 | @insert i T hi ih =>
  cases k with
  | zero =>
   have e:chunks 0 (insert i T)=∅:= by ext; simp [chunks]
   rw [pow_zero,one_mul,approx,e,poly,a64,sub_zero]
   exact avoid_ge h
  | succ k =>
   have hn:0≤ f i:= (h i (mem_insert_self _ _)).1
   have hh:∀ j∈T,f j∈Set.Icc 0 1:= fun _ hj => h _ (mem_insert_of_mem hj)
   rw [z21 hi,show avoid (insert i T) f=(1-f i)*avoid T f from prod_insert hi]
   have hs:= add_nonneg (ih hh (k+1)) (a12 hn (ih hh k))
   rw [pow_succ] at hs ⊢
   linarith
def order (j:ℕ):= 2*j+201
def upper (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ):=
 approx (order j) T (Bonferroni.scale a f)
def tail (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ):=
 level (order j) T (Bonferroni.scale a f)
def survive (a:ℝ) (T:Finset α) (f:α→ℝ):=
 avoid T (Bonferroni.scale a f)
lemma upper_poly (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ):
  upper j a T f=poly (chunks (order j) T) (Bonferroni.scale (-a) f):= by
 unfold upper approx Bonferroni.scale
 simp only [Pi.neg_def,neg_mul]
lemma z311 {T:Finset α} {f:α→ℝ} (h:∀ i∈T,f i∈Set.Icc 0 1)
  (ha:0≤ a) (ha':a≤1) (j:ℕ):
  0≤ survive a T f∧survive a T f≤ upper j a T f∧
   upper j a T f≤ survive a T f+tail j a T f:= by
 have h':= z251 h ha ha'
 have he:= bonf_sign h' (order j)
 rw [order,pow_add,pow_mul] at he
 norm_num at he
 refine ⟨avoid_ge h',?_,?_⟩
 ·exact he
 ·exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound h' (order j))).2
def model (a:ℝ) (S:Finset (Place L₀)):= exp (-(a*volume S))
lemma model_pos (a:ℝ) (S:Finset (Place L₀)):0 < model a S:= exp_pos _
lemma model_one (ha:0≤ a) (S:Finset (Place L₀)):model a S≤1:=
 a47.mpr (neg_nonpos.mpr (a12 ha (z319 _)))
lemma z166 (a:ℝ) (hs:Disjoint S₀ T₀):
  model a (S₀ ∪ T₀)=model a S₀*model a T₀:= by
 simp only [model,volume,sum_union hs,mul_add,neg_add,exp_add]
lemma z289 {T V:Finset α} (a:ℝ) (h:Disjoint T V) (f:α→ℝ):
  survive a (T ∪ V) f=survive a T f*survive a V f:=
 prod_union h
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {C N Y K:ℝ} {k:ℕ} {F:StableField}
variable {a h:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
open Bonferroni
structure Block (S₀:Finset (Place F.K)) (Y:ℝ):Prop where
 start:1000≤ Y
 half:∀ p∈S₀,Y≤ log (primeSize p)∧log (primeSize p)≤2*Y
 thin:volume S₀≤14
def slack (j:ℕ) (Y C N:ℝ):= exp (-(j:ℝ)-20)*N+exp (-3*Y/4)*C
lemma z265 (hc:0≤ C) (hn:0≤ N) (hm:N≤ C) (hy:1000≤ Y):
  slack j Y C N≤2*C:= by
 have h:exp (-(j:ℝ)-20)≤1:= a47.mpr (by linarith [a69 (α:= ℝ) j])
 have h':exp (-3*Y/4)≤1:= a47.mpr (by linarith)
 unfold slack
 nlinarith
namespace Block
variable (bl:Block S₀ Y)
include bl
lemma price_le (ht:T₀⊆S₀) (hk:T₀.card≤ k):
  price T₀≤ k*(2*Y):= by
 unfold price
 apply (a6 (fun p hp => (bl.half p (ht hp)).2)).trans
 rw [a30,nsmul_eq_mul]
 exact a0 (a70.mpr hk) (by linarith [bl.start])
lemma squares:∑ p∈S₀,chance p^2≤ exp (14-Y):= by
 calc
  _≤∑ p∈S₀,chance p*exp (-Y):= a6 fun p hp => by
   rw [sq]
   exact a1 (p_cost (bl.half _ hp).1) (chance_pos _).le
  _≤ _:= by
   rw [← sum_mul,a36,exp_add]
   exact a0 (bl.thin.trans (by linarith [a3 14]))
     (exp_pos _).le
set_option maxHeartbeats 1600000 in
lemma pay (ha:a≤1) (hn:0≤ N) (hm:N≤ C) (j:ℕ):
  C*exp (volume S₀-Y)+N*(exp (exp 1*volume S₀ - order j)+exp (14-Y))
≤ model a S₀*slack j Y C N:= by
 have h1:a*volume S₀≤14:= (a26 (z319 _) ha).trans bl.thin
 have hl:exp (exp 1*volume S₀ - order j)≤ model a S₀*exp (-(j:ℝ)-20):= by
  rw [model,← exp_add,a4,order]
  push_cast
  nlinarith [exp_one_lt_three,bl.thin,z319 S₀,a69 (α:= ℝ) j]
 have hh:2*exp (14-Y)≤ model a S₀*exp (-3*Y/4):= by
  apply (a0
   (by linarith [a3 1]:2≤ exp 1) (exp_pos _).le).trans
  rw [model,← exp_add,← exp_add,a4]
  linarith [bl.start]
 have hr:exp (volume S₀ - Y)≤ exp (14-Y):= a4.mpr (by linarith [bl.thin])
 have hc:= hn.trans hm
 unfold slack
 linarith [a1 hl hn,a1 hh hc,
  a1 hr hc,a0 hm (exp_pos (14-Y)).le]
lemma error (ha:0≤ a) (ha':a≤1) (j:ℕ):
  |upper j a S₀ chance - model a S₀|≤
   exp (exp 1*volume S₀ - order j)+exp (14-Y):= by
 have hf:= z251 (I:= S₀) (fun p _ => z39 p) ha ha'
 have hh:= z96 hf
 have he:(∑ i∈S₀,Bonferroni.scale a chance i)=a*volume S₀:= by
  rw [volume,mul_sum]; rfl
 rw [he] at hh
 apply (abs_sub_le (upper j a S₀ chance) (survive a S₀ chance) (model a S₀)).trans
 apply a24
 ·rw [abs_sub_comm]
  exact (bound hf (order j)).trans (by
   unfold Bonferroni.scale
   simpa only [mul_one,volume] using z143 (I:= S₀) (k:= order j) (fun p _ => (chance_pos p).le) ha ha')
 ·apply hh.trans
  refine (a6 ?_).trans bl.squares
  intro p _
  exact a9 (by have:= chance_pos p; positivity)
   (a26 (chance_pos p).le ha') _
end Block
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {D:Finset Segment} {x p:ℂ} {C H Y K:ℝ} {n:ℕ} {F:StableField}
variable {u v w:ℂ} {a e h:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
open Bonferroni
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
lemma Regular.total (h:Regular R₀ f S₀ K C w₁):0≤∑ x∈R₀,w₁ x:=
 a51 h.nonneg
lemma Regular.cost_pos (h:Regular R₀ f S₀ K C w₁):0≤ C:=
 h.total.trans h.mass
def applyTop (j:ℕ) (a:ℝ) (S₀:Finset (Place F.K)) (w:Ω→ℝ)
  (f:Ω→ Place F.K→ℝ) (x:Ω):= w x*upper j a S₀ (f x)
def applyTail (j:ℕ) (a:ℝ) (S₀:Finset (Place F.K)) (w:Ω→ℝ)
  (f:Ω→ Place F.K→ℝ) (x:Ω):= w x*tail j a S₀ (f x)
set_option maxHeartbeats 1600000 in
lemma Block.one_step (bl:Block S₀ Y) (ha:0≤ a) (ha':a≤1)
  (h:Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (hh:0≤ H) (hk:order j*(2*Y)+H≤ K):
  let u:= applyTop j a S₀ w₁ f
  let v:= applyTail j a S₀ w₁ f
  let q:= model a S₀
  let n:= ∑ x∈R₀,w₁ x
  |∑ x∈R₀,u x - n*q|≤ q*slack j Y C n∧
  ∑ x∈R₀,v x≤ q*slack j Y C n∧
  Regular R₀ f T₀ H (C*exp 14) u∧Regular R₀ f T₀ H (C*exp 14) v:= by
 let n:= ∑ x∈R₀,w₁ x
 let q:= model a S₀
 let u:= applyTop j a S₀ w₁ f
 let v:= applyTail j a S₀ w₁ f
 have hc:= h.cost_pos
 have hn:0≤ n:= h.total
 have hm:n≤ C:= h.mass
 have hb:∀ D∈chunks (order j+1) S₀,price D+H≤ K:= by
  intro D hD
  obtain ⟨h1,h2⟩:= mem_chunks.mp hD
  linarith [bl.price_le h1 (Nat.le_of_lt_succ h2)]
 have he:totalError w₁ f n chance (chunks (order j+1) S₀) R₀≤
   C*exp (volume S₀-Y):= by
  have he:= h.flat ∅ S₀ (empty_subset _) subset_union_left (disjoint_empty_left _)
   (chunks (order j+1) S₀) (a13 _ _)
   (fun D hD => by rw [price,a64,zero_add]; linarith [hb _ hD])
   Y (fun _ hp => (bl.half _ hp).1)
  simpa only [prob,prod_empty,mul_one] using he
 have hu:|∑ x∈R₀,u x - n*q|≤ q*slack j Y C n:= by
  apply (abs_sub_le _ (n*upper j a S₀ chance) _).trans
  rw [← mul_sub,abs_mul,a49 hn]
  exact (a24 (z20 ha ha' he)
   (a1 (bl.error ha ha' j) hn)).trans (bl.pay ha' hn hm j)
 have hv:∑ x∈R₀,v x≤ q*slack j Y C n:= by
  apply (z141 (fun p _ => (chance_pos p).le) ha ha' hn he).trans
  apply le_trans _ (bl.pay ha' hn hm j)
  unfold volume
  linarith [a12 hn (exp_pos (14-Y)).le]
 have hl:q*slack j Y C n≤2*C:= by
  have hs:0≤ slack j Y C n:= by unfold slack; positivity
  exact (a26 hs (model_one ha S₀)).trans
   (z265 hc hn hm bl.start)
 have hu':∑ x∈R₀,u x≤ C*exp 14:= by
  have hz:n*q≤ C:= (mul_le_of_le_one_right hn (model_one ha S₀)).trans hm
  linarith [le_trans (le_abs_self _) hu,
   a1 (a3 14) hc]
 have hv':∑ x∈R₀,v x≤ C*exp 14:= by
  linarith [a1 (a3 14) hc]
 have hm' (x) (hx:x∈R₀):= z311
  (fun i hi => h.data x hx i (a42 T₀ (show i∈S₀ from hi))) ha ha' j
 have hdata:∀ x∈R₀,∀ p∈T₀,f x p∈Set.Icc 0 1:=
  fun x hx p hp => h.data x hx p (a29 _ hp)
 have ha0:|a|≤1:= by rwa [a49 ha]
 refine ⟨hu,hv,⟨?_,?_,hu',hdata⟩,⟨?_,?_,hv',hdata⟩⟩
 ·unfold applyTop
  simp only [upper_poly]
  exact h.flat.weigh hd hc (by rwa [abs_neg]) (a13 _ _)
   (fun D hD => hb D (mem_chunks.mpr ⟨(mem_chunks.mp hD).1,
     (mem_chunks.mp hD).2.trans (Nat.lt_succ_self _)⟩)) bl.thin
 ·intro x hx
  obtain ⟨e,e',_⟩:= hm' x hx
  exact a12 (h.nonneg _ hx) (e.trans e')
 ·exact h.flat.weigh hd hc ha0 (fun _ hD => a60.mpr (a44.mp hD).1)
   (fun D hD => hb D (mem_chunks.mpr ⟨(a44.mp hD).1,
     by rw [(a44.mp hD).2]; exact Nat.lt_succ_self _⟩)) bl.thin
 ·intro x hx
  obtain ⟨_,e,e'⟩:= hm' x hx
  exact a12 (h.nonneg _ hx) (by linarith)
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {z:ℂ} {C N Y:ℝ}
variable {u v:ℂ} {b h:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type}
open z2 z3.z5
namespace Wide
open z6 z7
variable {μ ω:ℝ}
variable {r₁:α→ℂ} {r₂:ι₀→ℂ}
open Bonferroni
def margin (j:ℕ):= (1 - exp (-(j:ℝ))) / 20
lemma z158 (j:ℕ):0≤ margin j:=
 div_nonneg (sub_nonneg.mpr (a47.mpr (by simp))) (by norm_num)
lemma margin_le (j:ℕ):margin j≤1/20:= by
 unfold margin
 linarith [exp_pos (-(j:ℝ))]
lemma z157 (j:ℕ):margin j+5*exp (-(j:ℝ)-20)≤ margin (j+1):= by
 have he:exp 1≥2:= by linarith [a3 1]
 have h1:exp (-1)≤1/2:= by rw [exp_neg,inv_eq_one_div]; gcongr
 have h2:exp (-20)≤1/200:= by
  rw [exp_neg,inv_eq_one_div]
  gcongr
  apply le_trans (b:= (2:ℝ)^20)
  ·norm_num
  simpa only [← a20,Nat.cast_ofNat,mul_one] using
   a9 (by norm_num) he 20
 unfold margin
 rw [Nat.cast_succ,neg_add,exp_add,a36 (-(j:ℝ)) 20,exp_add (-(j:ℝ)) (-20)]
 linarith [a1 h1 (exp_pos (-(j:ℝ))).le,
  a1 h2 (exp_pos (-(j:ℝ))).le]
def allowance (j:ℕ) (Y C N:ℝ):= margin j*N+exp (-Y/2)*C
set_option maxHeartbeats 1600000 in
lemma slack_sum (hy:1000≤ Y) (hc:0≤ C) (hn:0≤ N)
  (hq:exp (-14)≤μ) (j:ℕ):
  margin j*(N*μ)+5*(μ*slack j Y C N)+2*(exp (-(2*Y)/2)*(C*exp 14))
≤μ*allowance (j+1) Y C N:= by
 have h1:5*exp (-3*Y/4)≤(1/2)*exp (-Y/2):= by
  have h:10*exp (-3*Y/4)≤ exp (-Y/2):= by
   refine (a0 (by linarith [a3 10]:10≤ exp 10)
     (exp_pos _).le).trans ?_
   rw [← exp_add,a4]; linarith
  linarith
 have h2:4*exp (-(2*Y)/2)*exp 14≤μ*exp (-Y/2):= by
  apply le_trans _ (a0 hq (exp_pos _).le)
  apply le_trans (b:= exp 4*exp (-(2*Y)/2)*exp 14)
  ·gcongr; linarith [a3 4]
  rw [← exp_add,← exp_add,← exp_add,a4]; linarith
 have hm:= (exp_pos _).le.trans hq
 unfold slack allowance
 linarith [a0 (z157 j) (a12 hn hm),
  a0 h1 (a12 hc hm),
  a0 h2 hc]
set_option maxHeartbeats 1600000 in
lemma z138 {u v z r₁ r₂:ℝ}
  (hy:1000≤ Y) (hc:0≤ C) (hn:0≤ N) (hq:exp (-14)≤μ) (hw:0≤ω)
  (hu:|u-N*μ|≤μ*slack j Y C N) (hv:v≤μ*slack j Y C N)
  (hr:|r₁-u*ω|≤ω*allowance j (2*Y) (C*exp 14) u)
  (ht:|r₂-v*ω|≤ω*allowance j (2*Y) (C*exp 14) v)
  (hr':z≤ r₁) (ht':r₁≤ z+r₂):
  |z-N*(μ*ω)|≤(μ*ω)*allowance (j+1) Y C N:= by
 have he:= slack_sum hy hc hn hq j
 have hz:= (abs_nonneg _).trans hu
 have hs:= z158 j
 have hs':margin j≤1:= by linarith [margin_le j]
 have hb:= a0 hs' hz
 have he':allowance j (2*Y) (C*exp 14) u+allowance j (2*Y) (C*exp 14) v+
   2*(μ*slack j Y C N)≤μ*allowance (j+1) Y C N:= by
  unfold allowance at*
  linarith [a1 (le_trans (le_abs_self _) hu) hs,
   a1 hv hs]
 have hep:= a0 he' hw
 obtain ⟨hr1,hr2⟩:= abs_le.mp hr
 have ht2:= (abs_le.mp ht).2
 obtain ⟨hu1,hu2⟩:= abs_le.mp hu
 apply abs_le.mpr
 constructor
 ·linarith [a0 hu1 hw,a0 hv hw]
 ·linarith [a0 hu2 hw,a12 hw hz,
   (abs_nonneg _).trans ht]
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {V U:Finset ℂ} {S:Finset z0} {x p z:ℂ} {C H R Y K:ℝ} {F:StableField}
variable {u v w:ℂ} {a h:ℝ} {i j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
open Bonferroni
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
def budget (j:ℕ) (Y:ℝ):= (408*(2:ℝ)^j - (4*j+408))*Y
lemma z31 (j:ℕ) (hy:0≤ Y):
  order j*(2*Y)+budget j (2*Y)≤ budget (j+1) Y:= by
 unfold order budget; rw [pow_succ]; push_cast
 linarith
lemma z30 (j:ℕ) (hy:0≤ Y):0≤ budget j Y:= by
 induction j generalizing Y with
 | zero => simp [budget]
 | succ j ih =>
  exact (add_nonneg (by positivity) (ih (by positivity))).trans (z31 j hy)
def measure (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (a:ℝ) (w:Ω→ℝ):=
 ∑ x∈R,w x*survive a S (f x)
set_option maxHeartbeats 1600000 in
lemma as_union (h:Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (ha:0≤ a) (ha':a≤1) (j:ℕ):
  let u:= measure R₀ f T₀ a (applyTop j a S₀ w₁ f)
  let v:= measure R₀ f T₀ a (applyTail j a S₀ w₁ f)
  let z:= measure R₀ f (S₀ ∪ T₀) a w₁
  z≤ u∧u≤ z+v:= by
 have ht (x) (hx:x∈R₀):0≤ w₁ x*survive a T₀ (f x):=
  a12 (h.nonneg x hx) (avoid_ge (z251
   (fun i hi => h.data x hx i (a29 _ hi)) ha ha'))
 have hs (x) (hx:x∈R₀):= (z311 (fun i hi =>
  h.data x hx i (a42 T₀ (show i∈S₀ from hi))) ha ha' j).2
 unfold measure
 simp only [applyTop,applyTail,z289 a hd,← a28]
 constructor
 ·apply a6; intro x hx
  linarith [a1 (hs x hx).1 (ht x hx)]
 ·apply a6; intro x hx
  linarith [a1 (hs x hx).2 (ht x hx)]
lemma vol_band (hd:delta F.K≤ H) (hy:1≤ Y) (ht:PrimeMass.threshold F H≤ Y)
  (hp:∀ p∈S₀,Y≤ log (primeSize p)∧log (primeSize p)≤2*Y):
  volume S₀≤14:= by
 have h:= PrimeMass.mertens hd hy ht (by linarith:Y≤2*Y) hp
 rw [mul_div_cancel_right₀ _ (show Y≠0 by linarith)] at h
 simp only [volume,chance,← one_div]
 linarith [log_two_lt_d9]
set_option maxHeartbeats 1600000 in
lemma Regular.blocks (j:ℕ) (hd:delta F.K≤ H) (hy:1000≤ Y)
  (ht:PrimeMass.threshold F H≤ Y) (ha:0≤ a) (ha':a≤1)
  (hp:∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤2^j*Y)
  (h:Regular R₀ f S₀ K C w₁) (hk:budget j Y≤ K):
  |measure R₀ f S₀ a w₁ - (∑ x∈R₀,w₁ x)*model a S₀|≤
   model a S₀*allowance j Y C (∑ x∈R₀,w₁ x):= by
 induction j generalizing Y S₀ K C w₁ with
 | zero =>
  have hs:S₀=∅:= by
   apply a33.mpr
   intro p h'
   have hh:= hp _ h'
   simp only [pow_zero,one_mul] at hh
   exact (not_lt.mpr hh.2) hh.1
  have hc:= h.cost_pos
  simp [hs,measure,survive,avoid,model,volume,allowance,margin]
  positivity
 | succ j ih =>
  let U:= S₀.filter fun p => log (primeSize p)≤2*Y
  let V:= S₀.filter fun p => 2*Y < log (primeSize p)
  have he:S₀=U ∪ V:= by
   ext p
   simp only [U,V,mem_union,a2]
   exact ⟨fun hx => (le_or_gt (log (primeSize p)) (2*Y)).imp (And.intro hx)
     (And.intro hx),fun h => h.elim And.left And.left⟩
  have ds:Disjoint U V:=
   disjoint_left.mpr (fun _ hu hv => (not_lt.mpr (a2.mp hu).2) (a2.mp hv).2)
  have hv (p) (h:p∈V):2*Y < log (primeSize p)∧log (primeSize p)≤2^j*(2*Y):= by
   obtain ⟨hs,hv⟩:= a2.mp h
   exact ⟨hv,by simpa only [pow_succ,a19] using (hp _ hs).2⟩
  have hu (p) (h:p∈U):Y≤ log (primeSize p)∧log (primeSize p)≤2*Y:=
   ⟨(hp p (a2.mp h).1).1.le,(a2.mp h).2⟩
  have bl:Block U Y:= ⟨hy,hu,vol_band hd (by linarith) ht hu⟩
  rw [he] at h ⊢
  obtain ⟨hu',hv',hu'',hv''⟩:= bl.one_step ha ha' h ds
   (z30 j (by linarith)) ((z31 j (by linarith)).trans hk)
  have hm:exp (-14)≤ model a U:= a4.mpr
   (neg_le_neg ((a26 (z319 _) ha').trans bl.thin))
  rw [z166 _ ds]
  obtain ⟨hz,hz'⟩:= as_union h ds ha ha' j
  exact z138 hy h.cost_pos h.total hm (model_pos _ _).le hu' hv'
   (ih (by linarith) (by linarith) hv hu'' le_rfl)
   (ih (by linarith) (by linarith) hv hv'' le_rfl) hz hz'
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {E:Finset Segment} {x p:ℂ} {C N Y K:ℝ} {F:StableField}
variable {a e h:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α ι₀:Type}
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ μ ε:ℝ}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
open Bonferroni
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
def limit (Λ:ℝ):= Λ / 1000000
structure Interval (S₀:Finset (Place F.K)) (Λ Y:ℝ):Prop where
 start:1000≤ Y
 good:PrimeMass.threshold F (delta F.K)≤ Y
 range:∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤ limit Λ
lemma Interval.depth (h:Interval S₀ Λ Y) (hl:0≤Λ):
  ∃ j,budget j Y≤Λ/32∧
   ∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤2^j*Y:= by
 by_cases hr:limit Λ < Y
 ·refine ⟨0,by simp [budget]; positivity,?_⟩
  intro p hp
  exact ((not_lt.mpr (h.range p hp).2) (hr.trans (h.range p hp).1)).elim
 have hy:0 < Y:= by linarith [h.start]
 obtain ⟨j,hj,hj'⟩:= exists_nat_pow_near
  ((one_le_div hy).mpr (not_lt.mp hr)) (by norm_num:(1:ℝ)<2)
 have hb:= (le_div_iff₀ hy).mp hj
 have hb':= (div_lt_iff₀ hy).mp hj'
 refine ⟨j+1,?_,fun p hp => ⟨(h.range _ hp).1,(h.range _ hp).2.trans hb'.le⟩⟩
 unfold limit at hb
 rw [budget,pow_succ]
 push_cast
 linarith [a12 (a69 (α:= ℝ) j) hy.le]
def Estimate (W N μ E:ℝ):= |W - N*μ|≤μ*(N/20+E)
lemma Estimate.upper {W:ℝ} (he:Estimate W N μ ε):
  W≤μ*(1.05*N+ε):= by unfold Estimate at he; linarith [(abs_le.mp he).2]
lemma Estimate.lower {W:ℝ} (he:Estimate W N μ ε):
  μ*(0.95*N-ε)≤ W:= by unfold Estimate at he; linarith [(abs_le.mp he).1]
lemma Estimate.weaken {W:ℝ} (he:Estimate W N μ ε) (hm:0≤μ) (h:ε≤ e):
  Estimate W N μ e:=
 he.trans (a1 (a24 le_rfl h) hm)
lemma Regular.sieve (h:Regular R₀ f S₀ (Λ/32) C w₁)
  (hd:Interval S₀ Λ Y) (hl:0≤Λ) (ha:0≤ a) (ha':a≤1):
  Estimate (measure R₀ f S₀ a w₁) (∑ x∈R₀,w₁ x) (model a S₀) (exp (-Y/2)*C):= by
 obtain ⟨j,hk,hp⟩:= hd.depth hl
 apply (h.blocks j le_rfl hd.start hd.good ha ha' hp hk).trans
 apply a1 _ (model_pos _ _).le
 unfold allowance
 linarith [a0 (margin_le j) h.total]
lemma SumBound.sieve (hb:SumBound F Λ C A₁ r₁ B₁ r₂)
  (hd:Interval S₀ Λ Y) (hf:Free I₀ S₀)
  (hi:logN I₀.val≤Λ/32) (ha:0≤ a) (ha':a≤1):
  Estimate (measure (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ a (collision I₀ r₁ r₂))
   (incidence I₀ A₁ r₁ B₁ r₂) (model a S₀) (exp (-Y/2)*((sizeI I₀)⁻¹*C)):= by
 have hl:0≤Λ:= by linarith [z152 (nz I₀)]
 exact (hb.regular hf (by positivity:0≤Λ/32) (by linarith)).sieve hd hl ha ha'
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
lemma free_unit (S₀:Finset (Place F.K)):Free 1 S₀:= by
 intro p _
 apply Ideal.isCoprime_iff_sup_eq.mpr
 change 1 ⊔ p.asIdeal=⊤
 rw [Ideal.one_eq_top,top_sup_eq]
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {x p:ℂ} {H Y K:ℝ} {k n:ℕ} {F:StableField}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {p₀:Place F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
structure Room (P:Finset ℂ) (F:StableField) (H:ℝ) where
 min:100≤ H
 dim:(F.degree:ℝ)≤ H
 disc:delta F.K≤ H
 den:ℂ→ℕ
 pos:∀ x∈P,0 < den x
 den_le:∀ x∈P,(den x:ℝ)≤ exp H
 ok:∀ x∈P,IsIntegral ℤ ((den x:ℂ)*x)
 cap:∀ x∈P,Capped F x (radius F H (L P.card))
def Ample (P:Finset ℂ) (H:ℝ):= 10000000*H^4≤ L P.card
def High (H Y:ℝ):= 100*H^4≤ Y
def Range (S₀:Finset (Place F.K)) (Λ Y:ℝ):=
 ∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤ limit Λ
lemma Range.mono (h:Range S₀ Λ Y) (hs:T₀⊆S₀):Range T₀ Λ Y:=
 fun _ hp => h _ (hs hp)
lemma High.large (h:High H Y) (hh:100≤ H):1000000*H^2≤ Y:= by
 unfold High at h
 nlinarith [a0 (show 10000≤ H^2 by nlinarith) (a16 H)]
lemma High.lower (h:High H Y) (hh:100≤ H):1000≤ Y:= by
 nlinarith [h.large hh]
lemma High.mono (h:High H Y) (hy:Y≤ T):High H T:= le_trans h hy
lemma z211 (p:Place F.K):
  log (primeSize p)≤(F.degree:ℝ)*log (prime p):= by
 have hp:0 < (prime p:ℝ):= a71.mpr (natPrime p).pos
 rw [← log_pow]
 exact a34 (z209 _) (by unfold primeSize StableField.degree; exact_mod_cast Levels.z176 p)
lemma exp_length (hn:0 < n):exp (L n)=2*n:=
 exp_log (by positivity)
namespace Room
variable (rm:Room P F H)
include rm
lemma field (hx:x∈P):x∈F.K:= (rm.cap x hx).mem
lemma lower:0 < H:= by linarith [rm.min]
lemma span (h:Ample P H):Span F (4*H) (L P.card):= by
 refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
 unfold Ample at h
 linarith [show 0≤ H^4 from by positivity]
lemma populated (h:Ample P H):0 < P.card:= by
 by_contra! hn
 have hl:= (rm.span h).large
 have hz:P.card=0:= by omega
 norm_num [L,hz] at hl
lemma threshold (hy:High H Y):PrimeMass.threshold F (delta F.K)≤ Y:= by
 apply le_trans _ hy
 unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
 have hm:= rm.min
 have hh:0≤ H:= rm.lower.le
 calc
  _≤ H*(H+2+H*(3*H+10)):= by
   refine (a1 ?_ (a69 (α:= ℝ) F.degree)).trans
     (a0 rm.dim (by positivity:0≤ H+2+H*(3*H+10)))
   · apply a24 (by linarith [rm.dim])
     exact (a1 (by linarith [rm.disc]:3*delta F.K+10≤3*H+10)
      (a69 _)).trans (a0 rm.dim (by positivity))
  _≤ _:= by
   have hl:H^3≤ H^4:= pow_le_pow_right₀ (by linarith:1≤ H) (by decide)
   have hk:H^2≤ H^3:= pow_le_pow_right₀ (by linarith:1≤ H) (by decide)
   nlinarith
lemma interval (hy:High H Y) (hr:Range S₀ Λ Y):Interval S₀ Λ Y:=
 ⟨hy.lower rm.min,rm.threshold hy,hr⟩
lemma high_unit (hy:High H Y) (hp:Y < log (primeSize p₀)):
  exp (3*H) < (prime p₀:ℝ):= by
 apply (lt_log_iff_exp_lt (a71.mpr (natPrime p₀).pos)).mp
 by_contra! h
 have hb:= a1 h (a69 (α:= ℝ) F.degree)
 nlinarith [hy.large rm.min,rm.min,rm.dim,z211 p₀]
end Room
def dil (n:ℕ) (x:ℂ):= (n:ℂ)*x
lemma dil_inj (hn:0 < n):Function.Injective (dil n):=
 fun _ _ h => a59 (Nat.cast_ne_zero.mpr hn.ne') h
lemma Room.cleared (rm:Room P F H) (hx:x∈P) (hd:rm.den x ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)):Whole F (dil n x) (radius F (4*H) (L P.card)):= by
 refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
 ·obtain ⟨k,rfl⟩:= hd
  rw [dil,a72,mul_comm (rm.den x:ℂ),a19]
  exact (isIntegral_natCast k).mul (rm.ok _ hx)
 ·apply (a0 hn (exp_pos _).le).trans
  simp only [radius]
  rw [← exp_add,a4]; linarith
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {S:Finset z0} {x y p:ℂ} {s:Segment} {K:ℝ} {m:ℕ} {F:StableField}
variable {a e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
namespace Wide
open z6 z7
lemma step_nat (p:Place F.K) (hm:0 < m):
  z2.step F (m:ℂ) p=↑(ord p (principal (m:𝓞 F.K))):= by
 simpa only [map_natCast] using step_eval (F:= F) (Nat.cast_ne_zero.mpr hm.ne':
  (m:𝓞 F.K)≠0) p
lemma nat_unit (hm:0 < m) (hu:m < prime p₀):z2.step F (m:ℂ) p₀=0:= by
 rw [step_nat _ hm]
 have h:¬1≤ ord p₀ (principal (m:𝓞 F.K)):=
  mt (z173 p₀ hm.ne').mp (fun h => (not_le.mpr hu) (Nat.le_of_dvd hm h))
 omega
lemma scale_step (hx:x∈F.K) (hn:x≠0) (hm:0 < m) (hu:m < prime p₀):
  z2.step F (dil m x) p₀=z2.step F x p₀:= by
 rw [dil,step_mul (show (m:ℂ)∈F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
  nat_unit hm hu,zero_add]
def Hit (F:StableField) (s:Segment) (p:Place F.K):Prop:=
 vec s=0 ∨ 1≤ z2.step F (vec s) p
def mark (F:StableField) (s:Segment) (p:Place F.K):ℝ:=
 if Hit F s p then 1 else 0
def value (F:StableField) (a:ℝ) (S:Finset (Place F.K)) (s:Segment):=
 survive a S (mark F s)
def Pass (F:StableField) (S:Finset (Place F.K)) (s:Segment):=
 ∀ p∈S,¬Hit F s p
def kept (F:StableField) (S:Finset (Place F.K)) (D:Finset Segment):=
 D.filter (Pass F S)
def pass (F:StableField) (S:Finset (Place F.K)) (P:Finset ℂ):=
 kept F S (P ×ˢ P)
lemma value_pass (F:StableField) (S:Finset (Place F.K)) (s:Segment):
  value F 1 S s=if Pass F S s then 1 else 0:= by
 have e (p:Place F.K):(1 - 1*mark F s p)=if ¬Hit F s p then 1 else 0:= by
  unfold mark; split <;> simp_all
 unfold value survive Bonferroni.avoid Bonferroni.scale
 simp_rw [e]
 rw [prod_boole]; exact if_congr Iff.rfl rfl rfl
lemma label_mark (hx:x∈integral F) (hy:y∈integral F) (p:Place F.K):
  reprZ F x - reprZ F y∈p.asIdeal ↔ Hit F (x,y) p:= by
 have e:(packet {p} 1).val=p.asIdeal:= by simp [packet_val]
 rw [← e,← Ideal.Quotient.eq,eq_comm]
 change z10.label F 1 {p} y=z10.label F 1 {p} x ↔ y-x=0 ∨ 1≤ z2.step F (y-x) p
 by_cases he:y=x
 ·simp [he]
 rw [single_one hy hx he,mem_supp ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
  or_iff_right (sub_ne_zero.mpr he)]
lemma z248 (hx:x∈F.K) (hy:y∈F.K)
  (hx':dil m x∈integral F) (hy':dil m y∈integral F)
  (hm:0 < m) (hu:m < prime p₀):
  sample F (dil m) (dil m) (x,y) p₀=mark F (x,y) p₀:= by
 have e:Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀:= by
  unfold Hit vec
  simp only [dil,← mul_sub]
  by_cases he:y-x=0
  ·simp [he]
  have h:(m:ℂ)≠0:= Nat.cast_ne_zero.mpr hm.ne'
  rw [or_iff_right (a32 h he),or_iff_right he]
  rw [show (m:ℂ)*(y-x)=dil m (y-x) from rfl,scale_step (F.K.sub_mem hy hx) he hm hu]
 unfold sample mark
 simp only [label_mark hx' hy',e]
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U:Finset ℂ} {g:Motion} {x y p:ℂ} {s:Segment} {H Y K:ℝ} {m n:ℕ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {a e h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)} {Λ μ ε:ℝ}
variable {rm:Room P F H}
lemma Estimate.collect {ι α:Type} [DecidableEq ι] {I:Finset ι} {U:Finset α}
  {g:α→ι} {f e:α→ℝ} (hg:∀ x∈U,g x∈I)
  (h:∀ i∈I,Estimate (∑ x∈U with g x=i,f x) (∑ x∈U with g x=i,e x) μ ε):
  Estimate (∑ x∈U,f x) (∑ x∈U,e x) μ (I.card*ε):= by
 unfold Estimate at*
 rw [← a14 hg f,← a14 hg e,sum_mul,
  ← a41]
 refine (abs_sum_le_sum_abs _ _).trans ((a6 h).trans ?_)
 rw [← mul_sum,a28,← sum_div,a30,nsmul_eq_mul]
def names (H:ℝ):= Icc 1 ⌊exp H⌋₊
lemma names_le (H:ℝ):((names H).card:ℝ)≤ exp H:= by
 simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
 exact Nat.floor_le (exp_pos _).le
lemma names_prop (h:m∈names H):0 < m∧(m:ℝ)≤ exp H:=
 ⟨(mem_Icc.mp h).1,(a70.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
variable (rm:Room P F H)
def sheet (U:Finset ℂ) (m:ℕ):= U.filter (rm.den ·=m)
def tag (s:Segment):= (rm.den s.1,rm.den s.2)
def common (s:Segment):= rm.den s.1*rm.den s.2
def clearedVec (s:Segment):= dil (rm.common s) (vec s)
def integer (s:Segment):= reprZ F (rm.clearedVec s)
def test (I₀:NZ F.K) (s:Segment):ℝ:= if rm.integer s∈I₀.val then 1 else 0
lemma z298 (I₀:NZ F.K) (s:Segment):0≤ rm.test I₀ s:= by
 unfold test; split <;> simp
lemma name (hx:x∈P):rm.den x∈names H:=
 mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩
lemma pair_name (hx:s∈P ×ˢ P):rm.tag s∈names H ×ˢ names H:=
 a5.mpr ⟨rm.name (a5.mp hx).1,rm.name (a5.mp hx).2⟩
lemma z221 (U:Finset ℂ) (m:ℕ):rm.sheet U m⊆U:= a13 _ _
lemma tag_split (U V:Finset ℂ) (i:ℕ × ℕ):
  ((U ×ˢ V).filter fun s => rm.tag s=i)=rm.sheet U i.1 ×ˢ rm.sheet V i.2:= by
 ext s
 simp only [sheet,tag,a2,a5,Prod.ext_iff]
 tauto
lemma z260 (hu:U⊆P) (hx:x∈rm.sheet U m) (hd:m ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)):
  Whole F (dil n x) (radius F (4*H) (L P.card)):=
 rm.cleared (hu (a2.mp hx).1) (by rwa [(a2.mp hx).2]) hn
lemma common_pos (hs:s∈P ×ˢ P):0 < rm.common s:=
 Nat.mul_pos (rm.pos _ (a5.mp hs).1) (rm.pos _ (a5.mp hs).2)
lemma common_le (hs:s∈P ×ˢ P):(rm.common s:ℝ)≤ exp (2*H):= by
 rw [common,a72,two_mul,exp_add]
 exact a25 (rm.den_le _ (a5.mp hs).1) (rm.den_le _ (a5.mp hs).2)
  (a69 _) (exp_pos _).le
lemma z246 (hy:High H Y) (hr:Range S₀ Λ Y) (hx:x∈P) (hy':y∈P)
  (h₁:rm.den x ∣ n) (h₂:rm.den y ∣ n) (hn:0 < n) (hl:(n:ℝ)≤ exp (3*H))
  (a:ℝ):
  survive a S₀ (sample F (dil n) (dil n) (x,y))=value F a S₀ (x,y):= by
 apply prod_congr rfl
 intro p hp
 have hs:n < prime p:= by exact_mod_cast hl.trans_lt (rm.high_unit hy (hr p hp).1)
 rw [Bonferroni.scale,Bonferroni.scale,z248 (rm.field hx) (rm.field hy')
  (whole_in (rm.cleared hx h₁ hl)) (whole_in (rm.cleared hy' h₂ hl)) hn hs]
lemma test_eq (hs:s∈P ×ˢ P) (hn:rm.common s=n) (I₀:NZ F.K):
  rm.test I₀ s=collision I₀ (dil n) (dil n) s:= by
 subst n
 obtain ⟨hx,hy⟩:= a5.mp hs
 have ht:(rm.common s:ℝ)≤ exp (3*H):=
  (rm.common_le hs).trans (a4.mpr (by linarith [rm.lower]))
 have xh:= whole_in (rm.cleared hx (dvd_mul_right _ _) ht)
 have yh:= whole_in (rm.cleared hy (dvd_mul_left _ _) ht)
 change dil (rm.common s) s.1∈integral F at xh
 change dil (rm.common s) s.2∈integral F at yh
 have e:rm.integer s=-(reprZ F (dil (rm.common s) s.1) -
   reprZ F (dil (rm.common s) s.2)):= by
  apply F.z90
  rw [integer,clearedVec,vec,dil,mul_sub]
  rw [map_neg,map_sub,eval_rep xh,eval_rep yh,neg_sub]
  exact eval_rep ((integral F).sub_mem yh xh)
 unfold test collision
 rw [e,Submodule.neg_mem_iff]
end Room
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U:Finset ℂ} {D:Finset Segment} {s:Segment} {H Y K:ℝ} {n:ℕ} {F:StableField}
variable {a b h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace Room
variable (rm:Room P F H)
set_option maxHeartbeats 1600000 in
lemma fixed (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hf:Free I₀ S₀) (hi:logN I₀.val≤ L P.card/32)
  (hu:U⊆P) (hv:V⊆P) {i:ℕ × ℕ} (hn:i∈names H ×ˢ names H):
  let D:= (U ×ˢ V).filter fun s => rm.tag s=i
  Estimate (∑ s∈D,rm.test I₀ s*value F a S₀ s)
   (∑ s∈D,rm.test I₀ s) (model a S₀)
   (exp (-Y/2)*((sizeI I₀)⁻¹*(exp (L P.card+4*(4*H)^2)*
     (√(U.card:ℝ)*√(V.card:ℝ))))):= by
 obtain ⟨hi₁,hi₂⟩:= a5.mp hn
 let n:= i.1*i.2
 have hp:0 < n:= Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
 have hl:(n:ℝ)≤ exp (3*H):= by
  unfold n; rw [a72]
  apply (a25 (names_prop hi₁).2 (names_prop hi₂).2 (a69 _) (exp_pos _).le).trans
  rw [← exp_add,a4]; linarith [rm.lower]
 have ha₁:i.1 ∣ n:= dvd_mul_right _ _
 have ha₂:i.2 ∣ n:= dvd_mul_left _ _
 have hb:= (rm.span hh).pair (dil_inj hp).injOn
  (fun _ hx => rm.z260 hu hx ha₁ hl) (dil_inj hp).injOn
  (fun _ hx => rm.z260 hv hx ha₂ hl)
 have hs:= hb.sieve (rm.interval hy hr) hf hi ha ha'
 let D:= rm.sheet U i.1 ×ˢ rm.sheet V i.2
 have he (s:Segment) (hs:s∈D):
   rm.test I₀ s=collision I₀ (dil n) (dil n) s∧
   value F a S₀ s=survive a S₀ (sample F (dil n) (dil n) s):= by
  obtain ⟨h₁,h₂⟩:= a5.mp hs
  obtain ⟨hx,hx'⟩:= a2.mp h₁
  obtain ⟨ht,ht'⟩:= a2.mp h₂
  exact ⟨rm.test_eq (a5.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
   (rm.z246 hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
 have he₁:(∑ s∈D,rm.test I₀ s*value F a S₀ s) =
   measure D (sample F (dil n) (dil n)) S₀ a (collision I₀ (dil n) (dil n)):=
  a15 rfl fun s hs => congrArg₂ (·*·) (he s hs).1 (he s hs).2
 have he₂:(∑ s∈D,rm.test I₀ s) =
   ∑ s∈D,collision I₀ (dil n) (dil n) s:=
  a15 rfl fun s hs => (he s hs).1
 rw [tag_split]
 dsimp only
 rw [he₁,he₂]
 apply hs.weaken (model_pos _ _).le
 have:= sizeI_pos I₀
 gcongr
 ·exact rm.z221 _ _
 ·exact rm.z221 _ _
include rm in
lemma pair_error (hh:Ample P H) (hy:High H Y):
  (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
≤ exp (-Y/3)*P.card:= by
 have hn:= (rm.span hh).large
 rw [a40,a72,exp_add,exp_length (rm.populated hh)]
 have hl:((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2≤
   exp (-Y/3):= by
  apply le_trans (b:= exp H*exp H*exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
  ·gcongr <;> first | exact names_le _ | linarith [a3 1]
  simp only [← exp_add,a4]
  nlinarith [hy.large rm.min,rm.min]
 linarith [a0 hl (a69 (α:= ℝ) P.card)]
lemma z99 (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hf:Free I₀ S₀) (hi:logN I₀.val≤ L P.card/32)
  (hu:U⊆P) (hv:V⊆P):
  Estimate (∑ s∈U ×ˢ V,rm.test I₀ s*value F a S₀ s)
   (∑ s∈U ×ˢ V,rm.test I₀ s) (model a S₀)
   (exp (-Y/3)*P.card*((sizeI I₀)⁻¹*(√(U.card:ℝ)*√(V.card:ℝ)))):= by
 apply (Estimate.collect (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
  (fun _ h => rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (model_pos _ _).le
 have:= sizeI_pos I₀
 exact le_trans (le_of_eq (by ring))
  (a0 (rm.pair_error hh hy) (by positivity))
lemma one (s:Segment):rm.test 1 s=1:= by
 unfold test
 change (if _∈(1:Ideal (𝓞 F.K)) then _ else _)=_
 rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
include rm in
lemma sieve (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hu:U⊆P) (hv:V⊆P):
  Estimate (∑ s∈U ×ˢ V,value F a S₀ s) (U.card*V.card) (model a S₀)
   (exp (-Y/3)*P.card*(√(U.card:ℝ)*√(V.card:ℝ))):= by
 have hi:logN (1:NZ F.K).val≤ L P.card/32:= by
  change logN (1:Ideal (𝓞 F.K))≤ _
  rw [logN,map_one,a74,log_one]
  linarith [(rm.span hh).large]
 simpa only [rm.one,one_mul,a30,nsmul_eq_mul,mul_one,sizeI_one,inv_one,
  a40,a72] using rm.z99 hh hy hr ha ha' (free_unit _) hi hu hv
end Room
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U:Finset ℂ} {D E:Finset Segment} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
lemma omega_pos (T:Finset (Place L₀)):0 < z201 T:= exp_pos _
lemma mem_kept:s∈kept F S₀ E ↔ s∈E∧Pass F S₀ s:= a2
lemma mem_pass:s∈pass F S₀ P ↔ s∈P ×ˢ P∧Pass F S₀ s:= a2
lemma kept_mono (hs:T₀⊆S₀) (he:E⊆D):
  kept F S₀ E⊆kept F T₀ D:= fun s h => by
 obtain ⟨ht,hh⟩:= mem_kept.mp h
 exact mem_kept.mpr ⟨he ht,fun _ hp => hh _ (hs hp)⟩
lemma value_sum (F:StableField) (S₀:Finset (Place F.K)) (E:Finset Segment):
  ∑ s∈E,value F 1 S₀ s=((kept F S₀ E).card:ℝ):= by
 simp only [value_pass,sum_boole,kept]
namespace Room
variable (rm:Room P F H)
include rm
lemma rectangle (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hu:U⊆P) (hv:V⊆P):
  Estimate ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (z201 S₀)
   (exp (-Y/3)*P.card*(√(U.card:ℝ)*√(V.card:ℝ))):= by
 simpa only [value_sum,model,one_mul,z201] using
  (sieve (rm:= rm) hh hy hr a45 le_rfl hu hv)
lemma plain (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y) (hu:U⊆P):
  Estimate ((pass F S₀ U).card:ℝ) (U.card^2) (z201 S₀)
   (exp (-Y/3)*P.card*U.card):= by
 have h:= rectangle (rm:= rm) hh hy hr hu hu
 rwa [Real.mul_self_sqrt (a69 _),← sq] at h
end Room
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {p z:ℂ} {H X Y K:ℝ} {F:StableField}
variable {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {rm:Room P F H}
def raiseTo (S₀:Finset (Place L₀)) (Z:ℝ):=
 S₀.filter fun p => Z < log (primeSize p)
lemma z15 (h:Range S₀ Λ Y) (Z:ℝ):
  Range (raiseTo S₀ Z) Λ Z:=
 fun _ hp => ⟨(a2.mp hp).2,(h _ (a2.mp hp).1).2⟩
lemma z316 (hd:PrimeMass.threshold F (delta F.K)≤ Y)
  (hy:1≤ Y) (hz:Y≤ Z)
  (h:∀ p∈S₀,Y≤ log (primeSize p)∧log (primeSize p)≤ Z):
  volume S₀≤ log (Z/Y)+13:= by
 simpa only [volume,chance,one_div] using PrimeMass.mertens le_rfl hy hd hz h
lemma z219 (hi:Interval S₀ Λ Y) (hz:Y≤ Z):
  z201 (raiseTo S₀ Z)≤ z201 S₀*(exp 13*(Z/Y)):= by
 have hl:1≤ Y:= by linarith [hi.start]
 have hm:∀ p∈S₀ \ raiseTo S₀ Z,Y≤ log (primeSize p)∧log (primeSize p)≤ Z:= by
  intro p hp
  obtain ⟨h,h'⟩:= mem_sdiff.mp hp
  exact ⟨(hi.range _ h).1.le,not_lt.mp fun he => h' (a2.mpr ⟨h,he⟩)⟩
 have hv:= z316 hi.good hl hz hm
 have he:volume (S₀ \ raiseTo S₀ Z)=volume S₀ - volume (raiseTo S₀ Z):=
  sum_sdiff_eq_sub (a13 _ _)
 have hp:0 < Z/Y:= div_pos (by linarith) (by linarith)
 rw [he] at hv
 unfold z201
 rw [← exp_log hp,← exp_add,← exp_add,a4]
 linarith
namespace Room
variable (rm:Room P F H)
include rm
set_option maxHeartbeats 1600000 in
lemma dense_pass (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hu:U⊆P) (hx:0≤ X) (hd:P.card*exp (-X)≤ U.card):
  ((pass F S₀ U).card:ℝ)≤ z201 S₀*(exp 16*(1+X/Y))*U.card^2:= by
 let Z:= Y+3*X
 have hz:Y≤ Z:= by unfold Z; linarith
 have hd':= plain (rm:= rm) hh (hy.mono hz) (z15 hr _) hu
 have hs:exp (-Z/3)*P.card≤ U.card:= by
  rw [mul_comm]
  apply le_trans _ hd
  apply a1 _ (a69 _)
  apply a4.mpr
  unfold Z
  linarith [hy.lower rm.min]
 have h₁:pass F S₀ U⊆pass F (raiseTo S₀ Z) U:=
  kept_mono (a13 _ _) (Subset.refl _)
 have h₂:1.05*(U.card:ℝ)^2+exp (-Z/3)*P.card*U.card≤3*U.card^2:= by
  linarith [a0 hs (a69 (α:= ℝ) U.card),
   a16 (U.card:ℝ)]
 apply (a70.mpr (a10 h₁)).trans
 apply hd'.upper.trans
 have hy':0 < Y:= by linarith [hy.lower rm.min]
 have hz':0 < Z:= hy'.trans_le hz
 apply (a25 (z219 (rm.interval hy hr) hz) h₂ (by positivity)
  (a12 (omega_pos _).le (by positivity))).trans
 have he:9*exp 13≤ exp 16:= by
  have h9:(9:ℝ)≤ exp 3:= by
   have ht:= a9 (by norm_num:(0:ℝ)≤2.5)
     (by linarith [exp_one_gt_d9]:(2.5:ℝ)≤ exp 1) 3
   rw [← a20] at ht
   norm_num at ht
   linarith
  rw [show (16:ℝ)=3+13 by norm_num,exp_add]
  gcongr
 have h₃:exp 13*(Z/Y)*3≤ exp 16*(1+X/Y):= by
  rw [show Z/Y=1+3*(X/Y) by unfold Z; field_simp]
  linarith [a0 he (div_nonneg hx hy'.le),exp_pos 13]
 linarith [a0 h₃ (a12 (omega_pos S₀).le (a16 (U.card:ℝ)))]
set_option maxHeartbeats 1600000 in
lemma thin_pass (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hu:U⊆P) (hx:0≤ X) (hd:(U.card:ℝ)≤ P.card*exp (-X)):
  ((pass F S₀ U).card:ℝ)≤ z201 S₀*exp (18-X/2)*P.card*U.card:= by
 by_cases hc:U.card=0
 ·have h0:= card_eq_zero.mp hc
  simp [h0,pass,kept]
 have hn:= rm.populated hh
 have hu':0 < (U.card:ℝ):= a71.mpr (Nat.pos_of_ne_zero hc)
 let Z:= log (P.card/U.card:ℝ)
 have hp:0 < (P.card/U.card:ℝ):= by positivity
 have he:(P.card:ℝ)*exp (-Z)=U.card:= by
  unfold Z; rw [exp_neg,exp_log hp]; field_simp
 have hz:X≤ Z:= by
  rw [← neg_le_neg_iff,← a4]
  exact le_of_mul_le_mul_left (he.le.trans hd) (a71.mpr hn)
 have hy':= hy.lower rm.min
 have ha:(1+Z/Y)*exp 16*exp (-Z)≤ exp (18-X/2):= by
  have hh:1+Z/Y≤2*exp (Z/2):= by
   linarith [div_le_self (hx.trans hz) (by linarith:1≤ Y),a3 (Z/2)]
  apply (a0 (a0 hh
   (exp_pos _).le) (exp_pos _).le).trans
  rw [a19,a19,← exp_add,← exp_add]
  apply (a0 (by linarith [a3 2]:2≤ exp 2)
   (exp_pos _).le).trans
  rw [← exp_add,a4]; linarith
 refine (dense_pass (rm:= rm) hh hy hr hu (hx.trans hz) he.le).trans ?_
 have hh':= a0 ha
  (show 0≤ z201 S₀*P.card*U.card by have:= omega_pos S₀; positivity)
 linarith [congrArg (fun z => z201 S₀*(1+Z/Y)*exp 16*U.card*z) he]
end Room
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p:ℂ} {H Y K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {rm:Room P F H}
lemma Interval.volume_le (hi:Interval S₀ Λ Y) (hl:Y≤Λ):
  volume S₀≤ log Λ - log Y+13:= by
 have hy:0 < Y:= by linarith [hi.start]
 rw [← log_div (hy.trans_le hl).ne' hy.ne']
 exact z316 hi.good (by linarith [hi.start]) hl (fun p hp =>
  ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)
lemma tiny_error (hy:1000≤ Y):exp (-Y/3)≤1/100:= by
 rw [show -Y/3=-(Y/3) by ring,exp_neg,inv_eq_one_div]
 gcongr
 linarith [a3 (Y/3)]
namespace Room
variable (rm:Room P F H)
include rm
lemma total (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y):
  0.9*z201 S₀*P.card^2≤((pass F S₀ P).card:ℝ)∧
   ((pass F S₀ P).card:ℝ)≤1.1*z201 S₀*P.card^2:= by
 have h:= plain (rm:= rm) hh hy hr (Subset.refl _)
 have hp:0≤ z201 S₀*P.card^2:= by have:= omega_pos S₀; positivity
 have he:= a0 (tiny_error (hy.lower rm.min)) hp
 constructor <;> linarith [h.lower,h.upper]
end Room
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {J Y K:ℝ} {n:ℕ} {F:StableField}
variable {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I J:Ideal (𝓞 F.K)} {Λ:ℝ}
namespace z12
open z1
def below (K:Type) [Field K] [NumberField K] (Y:ℝ):=
 places K (exp Y)
lemma below_iff {p:Place L₀}:p∈below L₀ Y ↔ log (primeSize p)≤ Y:=
 mem_places.trans (a27 (z209 p)).symm
def smooth (Y:ℝ) (I:Ideal (𝓞 L₀)):= Supported (below L₀ Y) I
def part (Y:ℝ) (I:Ideal (𝓞 L₀)):= prescribed (below L₀ Y) (fun p => ord p I)
lemma part_ord (Y:ℝ) (I:Ideal (𝓞 L₀)) (p:Place L₀):
  ord p (part Y I).val=if log (primeSize p)≤ Y then ord p I else 0:= by
 rw [part,z207]; simp only [below_iff]
lemma z198 (Y:ℝ) (I:Ideal (𝓞 L₀)):smooth Y (part Y I).val:= by
 refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
 intro p hp
 by_contra h
 have hz:ord p (part Y I).val=0:= by rw [part_ord,if_neg (mt below_iff.mpr h)]
 exact multiplicity_eq_zero.mp hz hp
lemma z63 {p q:Place L₀} (hp:p≠q):IsCoprime p.asIdeal q.asIdeal:=
 Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
  (fun he => hp (IsDedekindDomain.HeightOneSpectrum.ext he)))
lemma part_dvd (Y:ℝ) (I:Ideal (𝓞 L₀)):(part Y I).val ∣ I:= by
 rw [← (z198 Y I:Supported _ _).fact]
 refine prod_dvd_of_coprime (fun _ _ _ _ he => (z63 he).pow) ?_
 intro p hp
 rw [part_ord,if_pos (below_iff.mp hp)]
 exact pow_multiplicity_dvd _ _
lemma smooth.sub (hs:smooth Y I) (hj:J ∣ I):smooth Y J:=
 ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp => hs.2 p (hp.trans hj)⟩
lemma smooth.free (hs:smooth Y I₀.val) (hr:Range S₀ Λ Y):Free I₀ S₀:= by
 intro p hp
 have hh:p ∉ below F.K Y:= mt below_iff.mp (not_le.mpr (hr p hp).1)
 rw [← (hs:Supported _ _).fact]
 exact IsCoprime.prod_left fun q hq => (z63 (by rintro rfl; contradiction)).pow_left
set_option maxHeartbeats 1600000 in
lemma smooth.divisor (hs:smooth Y I) (hy:0≤ Y) (hz:0 < Z) (hb:Z≤ logN I):
  ∃ J₀:NZ F.K,J₀.val ∣ I∧smooth Y J₀.val∧Z≤ logN J₀.val∧logN J₀.val≤ Z+Y:= by
 induction hN:Ideal.absNorm I using Nat.strong_induction_on generalizing I with
 | h n ih =>
  by_cases ha:logN I≤ Z+Y
  ·exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
  have hd:∃ p∈below F.K Y,p.asIdeal ∣ I:= by
   by_contra! hu
   have h:logN I=0:= by
     rw [(hs:Supported _ _).cost]
     exact sum_eq_zero fun p hp => by rw [ord,multiplicity_eq_zero.mpr (hu p hp)]; simp
   linarith
  obtain ⟨p,hp,J,hj⟩:= hd
  have hdiv:J ∣ I:= hj.symm ▸ dvd_mul_left J p.asIdeal
  have ht:= hs.sub hdiv
  have hv:logN I=log (primeSize p)+logN J:= by
   rw [hj,logN_mul p.prime.ne_zero ht.1]; rfl
  have hu:Ideal.absNorm J < n:= by
   rw [← hN]
   apply Nat.cast_lt (α:= ℝ) |>.mp
   rw [← exp_logN hs.1,← exp_logN ht.1,exp_lt_exp]; linarith [log_prime p]
  obtain ⟨K',h₁,h₂,h₃,h₄⟩:= ih _ hu ht (by linarith [below_iff.mp hp]) rfl
  exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {A:Finset ℂ} {x p:ℂ} {J Y K:ℝ} {F:StableField}
variable {e h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {I J:Ideal (𝓞 F.K)}
namespace z12
open z1
variable {𝒜:Finset (NZ F.K)}
lemma z222 {p:Place L₀} (hy:2≤ Y) (hp:p∈below L₀ Y):
  debt (1-1/Y) p≤15*(prime p:ℝ)⁻¹:= by
 let x:= (1-1/Y)*log (primeSize p)
 have hy':0 < Y:= by linarith
 have ha:1/2≤1-1/Y:= by linarith [a54 (by norm_num) hy]
 have hx:1/4≤ x:= by unfold x; nlinarith [log_prime p]
 have ht:5/4≤ exp x:= by linarith [a3 x]
 have hx':log (primeSize p)≤1+x:= by
  unfold x
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [(div_le_one hy').mpr (below_iff.mp hp)]
 have hq:primeSize p≤3*exp x:= by
  apply le_trans ((a27 (z209 _)).mp hx')
  rw [exp_add]
  exact a0 exp_one_lt_three.le (exp_pos _).le
 change 1/(exp x-1)≤ _
 rw [← a48,(div_le_div_iff₀ (by linarith:0 < exp x - 1) (rat_pos p))]
 linarith [rat_size p]
set_option maxHeartbeats 1600000 in
lemma smooth_sum (hy:2≤ Y) (hs:∀ I∈𝒜,smooth Y I.val)
  (hz:∀ I∈𝒜,Z≤ logN I.val):
  ∑ I∈𝒜,(sizeI I)⁻¹≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y):= by
 have hy':0 < Y:= by linarith
 have ha:0 < 1 - 1/Y:= by linarith [a54 (by norm_num) hy]
 have hp:∀ p∈below F.K Y,log (prime p)≤ Y:= fun p hp =>
  (a34 (rat_pos _) (rat_size _)).trans (below_iff.mp hp)
 have h1:∑ p∈below F.K Y,debt (1-1/Y) p≤15*((12+8*log (Y+1))*deg F.K):= by
  apply (a6 (fun p h => z222 hy h)).trans
  rw [← mul_sum]
  exact a1 (prime_sum hy'.le hp) (by norm_num)
 let A:= 𝒜.image Subtype.val
 have hA:∀ I∈A,Supported (below F.K Y) I:= by
  intro I h
  obtain ⟨J,hJ,rfl⟩:= a11.mp h
  exact hs _ hJ
 have h2:= (z117 hA ha).trans (a4.mpr h1)
 unfold A at h2
 rw [a67 Subtype.val_injective.injOn] at h2
 rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
 apply le_trans _ h2
 refine a6 fun I hI => ?_
 have e:exp (logN I.val)=sizeI I:= exp_logN (nz I)
 rw [← e,← exp_neg,← exp_add,a4]
 rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
 linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {t:ℂ} {s:Segment} {H Y K:ℝ} {n:ℕ} {F:StableField}
variable {b e h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
set_option maxHeartbeats 1600000 in
lemma fixed_test (rm:Room P F H) (hh:Ample P H)
  (hi:logN I₀.val≤ L P.card/32) {i:ℕ × ℕ} (hn:i∈names H ×ˢ names H):
  ∑ s∈P ×ˢ P with rm.tag s=i,rm.test I₀ s≤
   (sizeI I₀)⁻¹*(exp (L P.card+4*(4*H)^2)*P.card):= by
 obtain ⟨hi₁,hi₂⟩:= a5.mp hn
 let n:= i.1*i.2
 have hp:0 < n:= Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
 have hl:(n:ℝ)≤ exp (3*H):= by
  unfold n; rw [a72]
  apply (a25 (names_prop hi₁).2 (names_prop hi₂).2 (a69 _) (exp_pos _).le).trans
  rw [← exp_add,a4]; linarith [rm.lower]
 have ha₁:i.1 ∣ n:= dvd_mul_right _ _
 have ha₂:i.2 ∣ n:= dvd_mul_left _ _
 have hb:= (rm.span hh).pair (dil_inj hp).injOn
  (fun _ hx => rm.z260 (Subset.refl P) hx ha₁ hl) (dil_inj hp).injOn
  (fun _ hx => rm.z260 (Subset.refl P) hx ha₂ hl)
 have hs:= hb.z124 (I₀:= I₀) (by linarith [(rm.span hh).large])
 have ht:∑ s∈P ×ˢ P with rm.tag s=i,rm.test I₀ s =
   incidence I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n):= by
  rw [incidence,← rm.tag_split]
  refine a15 rfl fun s h => rm.test_eq (a2.mp h).1 ?_ _
  exact congrArg (fun t => t.1*t.2) (a2.mp h).2
 rw [ht]
 apply hs.trans
 have:= sizeI_pos I₀
 have hh':(P.card:ℝ)=√(P.card:ℝ)*√(P.card:ℝ):= (Real.mul_self_sqrt (by positivity)).symm
 conv_rhs => rw [hh']
 gcongr <;> exact rm.z221 _ _
lemma all_test (rm:Room P F H) (hh:Ample P H)
  (hi:logN I₀.val≤ L P.card/32):
  ∑ s∈P ×ˢ P,rm.test I₀ s≤
   exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹:= by
 rw [← a14 (g:= rm.tag) (fun _ h => rm.pair_name h)]
 apply (a6 (fun i hi' => fixed_test rm hh hi hi')).trans
 rw [a30,nsmul_eq_mul,a40,a72,exp_add,exp_length (rm.populated hh)]
 have h:((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2≤ exp (70*H^2):= by
  apply le_trans (b:= exp H*exp H*exp (4*(4*H)^2)*exp 1)
  ·gcongr <;> first | exact names_le _ | linarith [a3 1]
  simp only [← exp_add,a4]
  nlinarith [rm.min]
 have:= sizeI_pos I₀
 linarith [a0 h (by positivity:0≤(P.card:ℝ)^2*(sizeI I₀)⁻¹)]
set_option maxHeartbeats 1600000 in
lemma pass_test (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hi:logN I₀.val≤ L P.card/32) (hf:Free I₀ S₀):
  ∑ s∈pass F S₀ P,rm.test I₀ s≤
   (z201 S₀*P.card^2)*exp (71*H^2)*(sizeI I₀)⁻¹:= by
 have hs:= (rm.z99 hh hy hr a45 le_rfl hf hi
  (Subset.refl _) (Subset.refl _)).upper
 have e:∑ s∈P ×ˢ P,rm.test I₀ s*value F 1 S₀ s =
   ∑ s∈pass F S₀ P,rm.test I₀ s:= by
  simp only [value_pass,mul_ite,mul_one,mul_zero,pass,kept,a35]
 rw [e,model,one_mul,Real.mul_self_sqrt (a69 _)] at hs
 have hp:0≤ z201 S₀:= (omega_pos _).le
 change _≤ z201 S₀*_ at hs
 apply hs.trans
 have h:1.05*exp (70*H^2)+exp (-Y/3)≤ exp (71*H^2):= by
  rw [show 71*H^2=H^2+70*H^2 by ring,exp_add]
  have he:3≤ exp (H^2):= by nlinarith [rm.min,a3 (H^2)]
  have he':1≤ exp (70*H^2):= a37.mpr (by positivity)
  nlinarith [tiny_error (hy.lower rm.min)]
 have:= sizeI_pos I₀
 linarith [a1 (all_test rm hh hi) hp,
  a0 h (by positivity:0≤ z201 S₀*P.card^2*(sizeI I₀)⁻¹)]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {x:ℂ} {s:Segment} {H R X Y K:ℝ} {F:StableField}
variable {b h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
variable {rm:Room P F H}
namespace z12
open z1
variable {𝒜:Finset (NZ F.K)}
def low (rm:Room P F H) (Y:ℝ) (s:Segment):= part Y (principal (rm.integer s))
set_option maxHeartbeats 1600000 in
lemma z23 (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hz:0 < Z) (hl:Z+Y≤ L P.card/32)
  (hs:D⊆pass F S₀ P) (hb:∀ s∈D,Z≤ logN (low rm Y s).val):
  (D.card:ℝ)≤ z201 S₀*P.card^2*
   exp (71*H^2+15*((12+8*log (Y+1))*deg F.K) - Z/Y):= by
 have hy':2≤ Y:= by linarith [hy.lower rm.min]
 have he (s:D):= (z198 Y (principal (rm.integer s.val))).divisor
  (by linarith) hz (hb s.val s.property)
 choose f hf using he
 let 𝒜:= D.attach.image f
 have ok (I) (hi:I∈𝒜):smooth Y I.val∧Z≤ logN I.val∧logN I.val≤ Z+Y:= by
  obtain ⟨s,_,rfl⟩:= a11.mp hi
  exact (hf s).2
 have all (s) (h:s∈D):∃ I∈𝒜,rm.test I s=1:= by
  let x:D:= ⟨s,h⟩
  have hi:(f x).val ∣ principal (rm.integer s):= (hf x).1.trans (part_dvd Y _)
  exact ⟨f x,a8 f (mem_attach D x),
   if_pos (Ideal.dvd_span_singleton.mp hi)⟩
 let R:= z201 S₀*P.card^2
 apply le_trans (b:= ∑ I∈𝒜,R*exp (71*H^2)*(sizeI I)⁻¹)
 ·apply cover_sum (fun s I => rm.test I s=1) all
  intro I hI D' hD' hd'
  obtain ⟨hi,_,hk⟩:= ok I hI
  have hd:(D'.card:ℝ)=∑ s∈D',rm.test I s:= by
   rw [a15 rfl hd',a30,nsmul_eq_mul,mul_one]
  rw [hd]
  exact (a7 (hD'.trans hs)
   (fun s _ _ => rm.z298 I s)).trans (pass_test rm hh hy hr (hk.trans hl) (hi.free hr))
 rw [← mul_sum,a36,add_assoc,exp_add (71*H^2),← a19]
 have h0:0≤ R:= a12 (omega_pos _).le (by positivity)
 exact a1
  (smooth_sum hy' (fun I hi => (ok I hi).1) (fun I hi => (ok I hi).2.1)) (by positivity)
lemma z268 (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hz:0 < Z) (hl:Z+Y≤ L P.card/32)
  (hgain:71*H^2+15*((12+8*log (Y+1))*deg F.K)+X≤ Z/Y):
  ((pass F S₀ P).filter (fun s => Z < logN (low rm Y s).val)).card≤
   z201 S₀*P.card^2*exp (-X):= by
 refine (z23 rm hh hy hr hz hl (a13 _ _)
  (fun _ h => (a2.mp h).2.le)).trans ?_
 exact a1 (a4.mpr (by linarith))
  (a12 (omega_pos _).le (by positivity))
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {x y t z:ℂ} {s:Segment} {H X K:ℝ} {m n r:ℕ} {F:StableField}
variable {b e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
def embAt (σ:F.K→+*ℂ) (z:ℂ):= σ (pick F z)
lemma embAt_sub (σ:F.K→+*ℂ) (hx:x∈F.K) (hy:y∈F.K):
  embAt σ (x-y)=embAt σ x - embAt σ y:= by
 rw [embAt,pick_sub hx hy,map_sub]; rfl
lemma embAt_mul (σ:F.K→+*ℂ) (hx:x∈F.K) (hy:y∈F.K):
  embAt σ (x*y)=embAt σ x*embAt σ y:= by
 rw [embAt,pick_mul hx hy,map_mul]; rfl
lemma embAt_cast (σ:F.K→+*ℂ) (n:ℕ):embAt σ n=n:= by
 have h:pick F (n:ℂ)=n:= F.K.subtype.injective
  ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
 rw [embAt,h,map_natCast]
lemma embAt_eval (σ:F.K→+*ℂ) (z:𝓞 F.K):embAt σ (F.evalC z)=emb σ z:= by
 have h:pick F (F.evalC z)=(z:F.K):=
  F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
 rw [embAt,h]; rfl
lemma embAt_dil (σ:F.K→+*ℂ) (hx:x∈F.K) (n:ℕ):
  embAt σ (dil n x)=n*embAt σ x:= by
 rw [dil,embAt_mul _ (by simp) hx,embAt_cast]
def Fits (F:StableField) (f:(F.K→+*ℂ)→ℝ) (U:Finset ℂ):=
 ∀ x∈U,∀ y∈U,∀ σ,‖embAt σ x - embAt σ y‖≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma z259 (rm:Room P F H) {f:(F.K→+*ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hm:m∈names H) (hs:∑ σ,f σ≤ X) (hx:0≤ X):
  ((rm.sheet U m).card:ℝ)≤ exp (X+4*H^2):= by
 by_cases hn:(rm.sheet U m).Nonempty
 swap
 ·rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact (exp_pos _).le
 obtain ⟨y,hy⟩:= hn
 let r:= fun x => reprZ F (dil m x - dil m y)
 have hh (x) (h:x∈rm.sheet U m):dil m x∈integral F:=
  whole_in (rm.z260 hu h dvd_rfl
   ((names_prop hm).2.trans (a4.mpr (by linarith [rm.min]))))
 have he (x) (h:x∈rm.sheet U m):F.evalC (r x)=dil m x - dil m y:=
  eval_rep ((integral F).sub_mem (hh x h) (hh y hy))
 have hi:Set.InjOn r ↑(rm.sheet U m):= by
  intro x hx z hz e
  have e':= congrArg F.evalC e
  rw [he x hx,he z hz] at e'
  exact dil_inj (names_prop hm).1 (sub_left_inj.mp e')
 have hb:Packing.Contained 1 ((rm.sheet U m).image r) (fun σ => H+f σ):= by
  intro z hz
  obtain ⟨x,hx,rfl⟩:= a11.mp hz
  refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
  rw [← embAt_eval,he x hx,embAt_sub _ (in_K (hh x hx)) (in_K (hh y hy)),
   embAt_dil _ (rm.field (hu (a2.mp hx).1)),
   embAt_dil _ (rm.field (hu (a2.mp hy).1)),← mul_sub,norm_mul,Complex.norm_natCast,exp_add]
  exact a25 (names_prop hm).2
   (h x (a2.mp hx).1 y (a2.mp hy).1 σ) (a38 _) (exp_pos _).le
 have hf:∑ σ:F.K→+*ℂ,(H+f σ)≤ logN (1:Ideal (𝓞 F.K))+(X+2*H^2):= by
  rw [a28,a30,a55,Embeddings.card,nsmul_eq_mul,logN,map_one,
   a74,log_one]
  change (F.degree:ℝ)*H+_≤ _
  nlinarith [rm.dim,rm.min]
 have heq:deg F.K=(F.degree:ℝ):= rfl
 have hv:deg F.K*delta F.K / 2≤ X+2*H^2:= by
  rw [heq]
  nlinarith [rm.dim,rm.disc,rm.min,dim_one F]
 have hbound:= Packing.box_bound one_ne_zero hb hf hv
 rw [a57 hi,heq] at hbound
 apply hbound.trans
 apply a4.mpr
 have hp:0≤ delta F.K:= PrimeMass.z77 _
 nlinarith [rm.min,rm.dim,dim_one F]
lemma occupancy (rm:Room P F H) {f:(F.K→+*ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hs:∑ σ,f σ≤ X) (hx:0≤ X):
  (U.card:ℝ)≤ exp (X+5*H^2):= by
 apply le_trans (b:= ((names H).card:ℝ)*exp (X+4*H^2))
 ·rw [← nsmul_eq_mul,← a30,a43
   (f:= rm.den) (t:= names H) (s:= U) (fun _ hx => rm.name (hu hx)),Nat.cast_sum]
  exact a6 (fun _ hm => z259 rm h hu hm hs hx)
 apply (a0 (names_le _) (exp_pos _).le).trans
 rw [← exp_add,a4]
 nlinarith [rm.min]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {x y z:ℂ} {s:Segment} {R:ℝ}
variable {a b h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
abbrev Key:= ℤ × ℤ
def nbr (z:ℤ):= Icc (z-1) (z+1)
def around (z:Key):= nbr z.1 ×ˢ nbr z.2
def locate (R:ℝ) (z:ℂ):Key:= (⌊z.re/R⌋,⌊z.im/R⌋)
def patch (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ) (i:Key):=
 P.filter fun x => i∈around (locate R (f x))
def keys (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ):= P.image (fun x => locate R (f x))
lemma near_floor {a b:ℝ} (h:|a-b|≤ R) (hr:0 < R):⌊a/R⌋∈nbr ⌊b/R⌋:= by
 have h₁:a/R≤ b/R+1:= by
  rw [← sub_le_iff_le_add',← sub_div]
  exact (div_le_one hr).mpr (abs_le.mp h).2
 have h₂:b/R≤ a/R+1:= by
  rw [← sub_le_iff_le_add',← sub_div]
  exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
 have he:= Int.floor_mono h₁
 have he':= Int.floor_mono h₂
 rw [Int.floor_add_one] at he he'
 exact mem_Icc.mpr ⟨by omega,he⟩
lemma near_cell (h:‖x-y‖≤ R) (hr:0 < R):
  locate R x∈around (locate R y):= by
 refine a5.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
 ·exact (Complex.abs_re_le_norm (x-y)).trans h
 ·exact (Complex.abs_im_le_norm (x-y)).trans h
lemma floor_diam {a b:ℝ} {i:ℤ} (h:i∈nbr ⌊a/R⌋) (h':i∈nbr ⌊b/R⌋)
  (hr:0 < R):|a-b|≤3*R:= by
 obtain ⟨ha,hA⟩:= mem_Icc.mp h
 obtain ⟨hb,hB⟩:= mem_Icc.mp h'
 have hl:(⌊a/R⌋:ℝ)≤⌊b/R⌋+2:= by exact_mod_cast (by omega:⌊a/R⌋≤⌊b/R⌋+2)
 have hu:(⌊b/R⌋:ℝ)≤⌊a/R⌋+2:= by exact_mod_cast (by omega:⌊b/R⌋≤⌊a/R⌋+2)
 have e₁:a/R - b/R≤3:= by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
 have e₂:b/R - a/R≤3:= by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
 rw [← sub_div,a39 hr] at e₁ e₂
 exact abs_le.mpr ⟨by linarith,e₁⟩
lemma patch_diam {f:ℂ→ℂ} {i:Key} (hr:0 < R)
  (hx:x∈patch P f R i) (hy:y∈patch P f R i):
  ‖f x - f y‖≤6*R:= by
 obtain ⟨hx₁,hx₂⟩:= a5.mp (a2.mp hx).2
 obtain ⟨hy₁,hy₂⟩:= a5.mp (a2.mp hy).2
 exact (Complex.norm_le_abs_re_add_abs_im _).trans
  ((a24 (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))
lemma z202 {f:ℂ→ℂ} (hr:0 < R) (hs:s∈P ×ˢ P)
  (hn:‖f s.1 - f s.2‖≤ R):
  ∃ i∈keys P f R,s∈patch P f R i ×ˢ patch P f R i:= by
 obtain ⟨hx,hy⟩:= a5.mp hs
 exact ⟨locate R (f s.1),a8 _ hx,
  a5.mpr ⟨a2.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
   a2.mpr ⟨hy,near_cell hn hr⟩⟩⟩
lemma patch_sum (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ):
  ∑ i∈keys P f R,((patch P f R i).card:ℝ)≤9*P.card:= by
 have he (z:ℤ):(nbr z).card=3:= by rw [nbr,Int.card_Icc]; omega
 have h (i:Key):((patch P f R i).card:ℝ) =
   ∑ x∈P,if i∈around (locate R (f x)) then (1:ℝ) else 0:= by
  rw [sum_boole]; rfl
 simp_rw [h]
 rw [sum_comm,mul_comm,← nsmul_eq_mul,← a30]
 apply a6
 intro x _
 rw [sum_boole]
 have hlo:(keys P f R).filter (·∈around (locate R (f x)))⊆around (locate R (f x)):=
  fun _ hi => (a2.mp hi).2
 exact a70 (α:= ℝ) |>.mpr (a10 hlo) |>.trans (by rw [around,a40,he,he]; norm_num)
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {D E:Finset Segment} {x y:ℂ} {s:Segment} {C H X Y K:ℝ} {F:StableField}
variable {a h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ τ:F.K→+*ℂ}
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
variable {rm:Room P F H}
namespace z12
open z1
def width (P:Finset ℂ) (F:StableField) (H X:ℝ):=
 radius F H (L P.card)*exp (-X)
def Close (F:StableField) (H X:ℝ) (P:Finset ℂ) (s:Segment):=
 ∃ σ:F.K→+*ℂ,‖embAt σ (vec s)‖≤ width P F H X
lemma width_pos (P:Finset ℂ) (F:StableField) (H X:ℝ):0 < width P F H X:=
 mul_pos (exp_pos _) (exp_pos _)
lemma diff_bound (rm:Room P F H) (hx:x∈P) (hy:y∈P)
  (σ:F.K→+*ℂ):
  ‖embAt σ x - embAt σ y‖≤2*radius F H (L P.card):= by
 apply (norm_sub_le _ _).trans
 rw [two_mul]
 exact a24 (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
lemma z218 (P:Finset ℂ) (F:StableField) (H:ℝ) (a:ℝ):
  a*radius F H (L P.card)≤ exp (H+stretch F (L P.card)+a):= by
 rw [radius,exp_add (H+stretch F _),mul_comm a]
 exact a1 (by linarith [a3 a]) (exp_pos _).le
set_option maxHeartbeats 1600000 in
lemma thin_patch (rm:Room P F H) (hp:0 < P.card) (hl:X≤ L P.card)
  (σ:F.K→+*ℂ) (i:Key):
  ((patch P (embAt σ) (width P F H X) i).card:ℝ)≤
   P.card*exp (10*H^2 - X):= by
 let U:= patch P (embAt σ) (width P F H X) i
 let f:(F.K→+*ℂ)→ℝ:=
  fun τ => H+stretch F (L P.card)+6 - (if τ=σ then X else 0)
 have hs:U⊆P:= a13 _ _
 have h:Fits F f U:= by
  intro x hx y hy τ
  unfold f
  split
  ·rename_i he
   subst τ
   apply (patch_diam (width_pos P F H X) hx hy).trans
   rw [width,← a19,a36,exp_add _ (-X)]
   exact a0 (z218 P F H 6) (exp_pos _).le
  ·rw [sub_zero]
   exact (diff_bound rm (hs hx) (hs hy) τ).trans
     ((z218 P F H 2).trans (a4.mpr (by linarith)))
 have hsum:∑ τ,f τ≤ L P.card+3*H^2-X:= by
  unfold f
  rw [a41,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
   a30,a55,Embeddings.card,nsmul_eq_mul]
  change (F.degree:ℝ)*_ - _≤ _
  nlinarith [rm.dim,rm.min,z277 F (L P.card)]
 have hv:= occupancy rm h hs hsum (by nlinarith)
 apply hv.trans
 calc
  _≤ exp (L P.card)*exp (10*H^2-X-1):= by
   rw [← exp_add,a4]
   nlinarith [rm.min]
  _≤ _:= by
   rw [exp_length hp,exp_sub]
   field_simp
   linarith [a3 1]
set_option maxHeartbeats 1600000 in
lemma close_at (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (hl:X≤ L P.card)
  (σ:F.K→+*ℂ) (hd:D⊆pass F S₀ P)
  (hn:∀ s∈D,‖embAt σ (vec s)‖≤ width P F H X):
  (D.card:ℝ)≤ z201 S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card*(9*P.card):= by
 let U:= patch P (embAt σ) (width P F H X)
 let I:= keys P (embAt σ) (width P F H X)
 let C:= z201 S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card
 have hpos:0≤ C:= by unfold C; have:= omega_pos S₀; positivity
 have hcov:∀ s∈D,∃ i∈I,s∈U i ×ˢ U i:= by
  intro s hs
  have ht:= (mem_pass.mp (hd hs)).1
  apply z202 (width_pos _ _ _ _) ht
  obtain ⟨ha,hb⟩:= a5.mp ht
  have he:= hn _ hs
  rw [vec,embAt_sub _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
  exact he
 apply le_trans _ (a1 (patch_sum P (embAt σ) (width P F H X)) hpos)
 rw [mul_sum]
 apply cover_sum (fun s i => s∈U i ×ˢ U i) hcov
 intro i _ E he hs
 have hsub:E⊆pass F S₀ (U i):= fun s h =>
  mem_pass.mpr ⟨hs s h,(mem_pass.mp (hd (he h))).2⟩
 have h1:= (Room.plain (rm:= rm) hh hy hr (show U i⊆P from a13 _ _)).upper
 apply (a70.mpr (a10 hsub)).trans
 apply h1.trans
 have h2:((U i).card:ℝ)≤ P.card*exp (10*H^2-X):=
  thin_patch rm (rm.populated hh) hl σ i
 unfold C
 linarith [a0 h2
  (a12 (omega_pos S₀).le (a69 (α:= ℝ) (U i).card))]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {D:Finset Segment} {s:Segment} {c:z0} {H X Y K:ℝ} {F:StableField}
variable {e h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
structure Scale (P:Finset ℂ) (H X Y Z:ℝ):Prop where
 ample:Ample P H
 high:High H Y
 enough:100*H^2≤ X
 span:X≤ Y
 log_cap:Y≤ limit (L P.card)
 zpos:0 < Z
 small:Z+Y≤ L P.card/32
 gain:71*H^2+15*((12+8*log (Y+1))*H)+X≤ Z/Y
 width:X≤ Z
set_option maxHeartbeats 1600000 in
lemma z47 (rm:Room P F H) (sc:Scale P H X Y Z)
  (hr:Range S₀ (L P.card) Y) (hd:D⊆pass F S₀ P)
  (hn:∀ s∈D,Close F H X P s):
  (D.card:ℝ)≤ z201 S₀*P.card^2*exp (-X/4):= by
 have hl:X≤ L P.card:= by linarith [sc.span,sc.small,sc.zpos,sc.enough,a16 H]
 have hh:1000000≤ X:= by nlinarith [rm.min,sc.enough]
 let c:= z201 S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card*(9*P.card)
 have h₁:(D.card:ℝ)≤(F.degree:ℝ)*c:= by
  rw [StableField.degree,← Embeddings.card F.K ℂ,← a55]
  apply cover_by (fun s σ => ‖embAt σ (vec s)‖≤ width P F H X)
  ·intro s hs
   obtain ⟨σ,hσ⟩:= hn _ hs
   exact ⟨σ,mem_univ _,hσ⟩
  ·intro σ _ A h h'
   exact close_at rm sc.ample sc.high hr hl σ (h.trans hd) h'
 have h₂:9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3))≤ exp (-X/4):= by
  have ht:1.05*exp (10*H^2-X)+exp (-Y/3)≤3*exp (-X/3):= by
   linarith [a4.mpr (by linarith [sc.enough]:10*H^2-X≤ -X/3),
     a4.mpr (by linarith [sc.span]:-Y/3≤ -X/3),exp_pos (-X/3)]
  have hd:27*(F.degree:ℝ)≤ exp (X/12):= by
   nlinarith [rm.min,rm.dim,sc.enough,a3 (X/12)]
  have he:exp (X/12)*exp (-X/3)=exp (-X/4):= by rw [← exp_add]; congr 1; ring
  linarith [a0 hd (exp_pos (-X/3)).le,
   a1 ht (a69 (α:= ℝ) F.degree)]
 unfold c at h₁
 linarith [a0 h₂ (a12 (omega_pos S₀).le
  (a16 (P.card:ℝ)))]
structure Good (rm:Room P F H) (X Y Z:ℝ) (s:Segment):Prop where
 mem:s∈P ×ˢ P
 spread:¬Close F H X P s
 small:logN (low rm Y s).val≤ Z
def chosen (rm:Room P F H) (S₀:Finset (Place F.K)) (X Y Z:ℝ):=
 (pass F S₀ P).filter (Good rm X Y Z)
lemma Good.ne (h:Good rm X Y Z s):vec s≠0:= by
 intro he
 apply h.spread
 refine ⟨F.K.subtype,?_⟩
 rw [he,show embAt (F:= F) F.K.subtype 0=0 by simpa using embAt_cast (F:= F) F.K.subtype 0]
 exact (norm_zero.trans_le (width_pos _ _ _ _).le)
lemma Good.off (h:Good rm X Y Z s):s∈P.offDiag:=
 a21.mpr ⟨(a5.mp h.mem).1,(a5.mp h.mem).2,fun e =>
  h.ne (sub_eq_zero.mpr e.symm)⟩
set_option maxHeartbeats 1600000 in
lemma cleanup (rm:Room P F H) (sc:Scale P H X Y Z) (hr:Range S₀ (L P.card) Y):
  ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ)≤
   z201 S₀*P.card^2*exp (-X/5):= by
 let D:= pass F S₀ P
 let A:= D.filter (Close F H X P)
 let B:= D.filter fun s => Z < logN (low rm Y s).val
 have hs:D \ chosen rm S₀ X Y Z⊆A ∪ B:= by
  intro s hs
  obtain ⟨h,h'⟩:= mem_sdiff.mp hs
  by_cases hc:Close F H X P s
  ·exact a42 _ (a2.mpr ⟨h,hc⟩)
  have hz:Z < logN (low rm Y s).val:=
   not_le.mp fun hh => h' (a2.mpr ⟨h,(⟨(mem_pass.mp h).1,hc,hh⟩:Good rm X Y Z s)⟩)
  exact a29 _ (a2.mpr ⟨h,hz⟩)
 have h₁:= z47 rm sc hr (show A⊆D from a13 _ _)
  (fun _ hs => (a2.mp hs).2)
 have hg:71*H^2+15*((12+8*log (Y+1))*deg F.K)+X≤ Z/Y:= by
  have ht:0≤ log (Y+1):= a63 (by linarith [sc.high.lower rm.min])
  apply le_trans _ sc.gain
  have hd:deg F.K≤ H:= rm.dim
  gcongr
 have h₂:= z268 rm sc.ample sc.high hr sc.zpos sc.small hg
 have h₃:exp (-X/4)+exp (-X)≤ exp (-X/5):= by
  have hx:100≤ X:= by nlinarith [sc.enough,rm.min]
  have hb:2*exp (-X/4)≤ exp (-X/5):= by
   apply (a0
     (by linarith [a3 1]:2≤ exp 1) (exp_pos _).le).trans
   rw [← exp_add,a4]
   linarith
  linarith [a4.mpr (by linarith:-X≤ -X/4)]
 apply (a70.mpr ((a10 hs).trans (card_union_le _ _))).trans
 rw [Nat.cast_add]
 exact (a24 h₁ h₂).trans (by
  rw [← mul_add]; exact a1 h₃
   (a12 (omega_pos S₀).le (a16 _)))
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p:ℂ} {s:Segment} {c:z0} {H X Y K:ℝ} {F:StableField}
variable {h Z T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {rm:Room P F H}
namespace z12
open z1
variable {s':Segment}
def swaps (F:StableField) (Λ Y:ℝ):=
 (below F.K (limit Λ)).filter fun p => Y < log (primeSize p)∧F.mirror.act p≠p
lemma swap_iff:p₀∈swaps F Λ Y ↔
  Y < log (primeSize p₀)∧log (primeSize p₀)≤ limit Λ∧F.mirror.act p₀≠p₀:= by
 rw [swaps,a2,below_iff]
 tauto
lemma swap_range (F:StableField) (Λ Y:ℝ):Range (swaps F Λ Y) Λ Y:=
 fun _ hp => ⟨(swap_iff.mp hp).1,(swap_iff.mp hp).2.1⟩
lemma z291 (F:StableField) (Λ Y:ℝ):Paired F (swaps F Λ Y):= by
 refine ⟨?_,fun _ hp => (swap_iff.mp hp).2.2⟩
 intro p hp
 obtain ⟨h₁,h₂,h₃⟩:= swap_iff.mp hp
 rw [swap_iff,F.mirror.size,F.mirror.inv p]
 exact ⟨h₁,h₂,Ne.symm h₃⟩
lemma select (F:StableField) (Λ Y:ℝ):∃ T,Half F (swaps F Λ Y) T:=
 (z43 (z291 F Λ Y) ∅).imp fun _ h => h.1
lemma vec_in (rm:Room P F H) (hs:s∈P ×ˢ P):vec s∈F.K:=
 F.K.sub_mem (rm.field (a5.mp hs).2) (rm.field (a5.mp hs).1)
lemma off_sub (P:Finset ℂ):P.offDiag⊆P ×ˢ P:= fun _ hs =>
 a5.mpr ⟨(a21.mp hs).1,(a21.mp hs).2.1⟩
lemma z55 (rm:Room P F H) (hc:c∈Motion.all P):rotation c∈F.K:= by
 obtain ⟨hs,hs',_⟩:= z160.mp hc
 exact F.K.div_mem (vec_in rm (off_sub _ hs'))
  (vec_in rm (off_sub _ hs))
lemma z32 (rm:Room P F H) (hc:c∈Motion.all P) (p:Place F.K):
  step F (rotation c) p=step F (vec c.2) p - step F (vec c.1) p:= by
 have ht:= (z160.mp hc).1
 rw [← rot_vec hc,step_mul (z55 rm hc)
  (vec_in rm (off_sub _ ht)) (nz_of_unit (Motion.unit hc)) (z314 ht),
  add_sub_cancel_right]
lemma by_length (rm:Room P F H) (h:Nonreal F) (hc:c∈Motion.all P) (p:Place F.K):
  step F (vec c.1) p+step F (vec c.1) (F.mirror.act p) =
  step F (vec c.2) p+step F (vec c.2) (F.mirror.act p):= by
 have hr:= z243 h (z55 rm hc) (Motion.unit hc) p
 rw [z32 rm hc,z32 rm hc] at hr
 omega
lemma z114 (hs:Good rm X Y Z s) (hs':Good rm X Y Z s')
  (he:lengthOf s=lengthOf s'):(s,s')∈Motion.all P:=
 z160.mpr ⟨hs.off,hs'.off,he⟩
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p:ℂ} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
lemma vec_bound (rm:Room P F H) (hs:s∈P ×ˢ P):
  Capped F (vec s) (2*radius F H (L P.card)):= by
 rw [two_mul]
 exact (rm.cap _ (a5.mp hs).2).sub (rm.cap _ (a5.mp hs).1)
lemma whole_vec (rm:Room P F H) (hs:s∈P ×ˢ P):
  Whole F (rm.clearedVec s) (radius F (4*H) (L P.card)):= by
 obtain ⟨hx,hy⟩:= a5.mp hs
 have hl:(rm.common s:ℝ)≤ exp (3*H):=
  (rm.common_le hs).trans (a4.mpr (by linarith [rm.min]))
 have h₁:= rm.cleared hx (dvd_mul_right _ _) hl
 have h₂:= rm.cleared hy (dvd_mul_left _ _) hl
 refine ⟨?_,((vec_bound rm hs).scale _).mono ?_⟩
 ·rw [Room.clearedVec,dil,vec,mul_sub]
  exact h₂.1.sub h₁.1
 have ht:2≤ exp H:= by linarith [a3 H,rm.min]
 rw [radius,radius]
 apply le_trans (b:= exp (2*H)*(exp H*exp (H+stretch F (L P.card))))
 ·exact a25 (rm.common_le hs) (a0 ht (exp_pos _).le)
   (by positivity) (exp_pos _).le
 rw [← exp_add,← exp_add,a4]; linarith
lemma wide_size (rm:Room P F H) (hh:Ample P H) (hs:s∈P ×ˢ P) (hn:vec s≠0):
  log (sizeI (carrierI F (rm.clearedVec s)))≤2*L P.card:= by
 have hn':rm.clearedVec s≠0:=
  a32 (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn
 apply (z36 (whole_vec rm hs) hn').trans
 rw [radius,log_exp]
 have hd:(F.degree:ℝ)≤ H:= rm.dim
 nlinarith [z277 F (L P.card),(rm.span hh).covered,rm.min]
lemma step_int (rm:Room P F H) (hs:s∈P ×ˢ P) (hn:vec s≠0) (p:Place F.K):
  (ord p (principal (rm.integer s)):ℤ) =
   step F (rm.common s) p+step F (vec s) p:= by
 have hm:(rm.common s:ℂ)≠0:= Nat.cast_ne_zero.mpr (rm.common_pos hs).ne'
 rw [Room.integer,← reprZ_ord (whole_in (whole_vec rm hs)) (a32 hm hn)]
 exact step_mul (by simp) (vec_in rm hs) hm hn _
lemma intact (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (primeSize p₀)):
  step F (vec s) p₀=↑(ord p₀ (carrierI F (rm.clearedVec s)).val):= by
 have hu:rm.common s < prime p₀:= by
  have ht:= (rm.common_le hs).trans ((a4.mpr (by linarith [rm.min]:2*H≤3*H)))
  exact_mod_cast ht.trans_lt (rm.high_unit hy hp)
 rw [z35 (whole_in (whole_vec rm hs))
  (a32 (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)]
 change _=(ord p₀ (principal (rm.integer s)):ℤ)
 rw [step_int rm hs hn,nat_unit (rm.common_pos hs) hu,zero_add]
lemma z276 (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (primeSize p₀)):0≤ step F (vec s) p₀:= by
 rw [intact rm hy hs hn hp]; omega
lemma z111 (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (primeSize p₀)) (ht:Pass F S₀ s) (hi:p₀∈S₀):
  step F (vec s) p₀=0:= by
 have hl:¬1≤ step F (vec s) p₀:= fun h => ht _ hi (Or.inr h)
 have:= z276 rm hy hs hn hp
 omega
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p:ℂ} {s:Segment} {H X Y K:ℝ} {m:ℕ} {F:StableField}
variable {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {p₀:Place F.K}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
variable {s':Segment}
def tall (P:Finset ℂ) (F:StableField) (s:Segment) (p:Place F.K):=
 if limit (L P.card) < log (primeSize p) then (step F (vec s) p).toNat else 0
def shade (P:Finset ℂ) (F:StableField) (s:Segment):=
 (lengthOf s,tall P F s)
lemma tall_small (sc:Scale P H X Y Z) (h:Good rm X Y Z s) (p:Place F.K):
  tall P F s p≤2000000:= by
 unfold tall
 split_ifs with hp
 ·rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
  have hl:= (ord_log_le (carrierI F (rm.clearedVec s)) p).trans
   (wide_size rm sc.ample h.mem h.ne)
  have hn:0 < L P.card:= L_pos (card_pos.mpr ⟨s.1,(a5.mp h.mem).1⟩)
  change L P.card / 1000000 < _ at hp
  apply a70 (α:=ℝ) |>.mp
  push_cast
  apply a23 _ (by linarith:0 < log (primeSize p))
  linarith
 exact Nat.zero_le _
def primeList (rm:Room P F H) (s:Segment):=
 barred F (large (carrierI F (rm.clearedVec s)) (limit (L P.card)))
lemma list_size (hh:Ample P H) (h:Good rm X Y Z s):
  (primeList rm s).card≤4000000:= by
 have hn:0 < L P.card:= L_pos (card_pos.mpr ⟨s.1,(a5.mp h.mem).1⟩)
 refine (z25 _).trans (Nat.mul_le_mul_left 2 (card_large (m:=2000000) ?_ ?_))
 ·unfold limit; positivity
 unfold limit; push_cast; linarith [wide_size rm hh h.mem h.ne]
lemma z140 (hy:High H Y) (h:Good rm X Y Z s)
  (hp:Y < log (primeSize p₀)) (hh:limit (L P.card) < log (primeSize p₀))
  (hi:1≤ step F (vec s) p₀):
  p₀∈large (carrierI F (rm.clearedVec s)) (limit (L P.card)):= by
 rw [intact rm hy h.mem h.ne hp] at hi
 refine mem_large.mpr ⟨hh,?_⟩
 simpa only [pow_one] using
  (ord_ge p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.clearedVec s)).property) (m:=1)).mp
   (by exact_mod_cast hi)
set_option maxHeartbeats 1600000 in
lemma z292 (sc:Scale P H X Y Z) (hr:Nonreal F)
  (h:Good rm X Y Z s) (h':Good rm X Y Z s') (he:lengthOf s=lengthOf s')
  (hn:p₀ ∉ primeList rm s'):tall P F s p₀=0:= by
 unfold tall
 split_ifs with hp
 ·have hv:= sc.log_cap.trans_lt hp
  have hp':limit (L P.card) < log (primeSize (F.mirror.act p₀)):= by
   rwa [F.mirror.size]
  have hv':= sc.log_cap.trans_lt hp'
  have ht:= by_length rm hr (z114 h h' he) p₀
  change step F (vec s) p₀+step F (vec s) (F.mirror.act p₀) =
   step F (vec s') p₀+step F (vec s') (F.mirror.act p₀) at ht
  have hm:= z276 rm sc.high h.mem h.ne hv'
  by_contra hx
  apply hn
  apply mem_union.mpr
  by_cases hl:1≤ step F (vec s') p₀
  ·exact Or.inl (z140 sc.high h' hv hp hl)
  exact Or.inr (a11.mpr ⟨_,z140 sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
 rfl
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {D:Finset Segment} {x y z:ℂ} {s:Segment} {c:z0} {H X Y K:ℝ} {m n:ℕ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {w:ℂ} {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
lemma z69 {α β:Type} [DecidableEq α] [DecidableEq β] {A:Finset α}
  (B:Finset β) {w:α→β→ℕ} (m:ℕ) (n:ℕ)
  (hc:B.card≤ n) (hw:∀ x∈A,∀ y,w x y≤ m)
  (hz:∀ x∈A,∀ y ∉ B,w x y=0):
  ((A.image w).card:ℝ)≤((m:ℝ)+1)^n:= by
 let f (x:α) (y:B):Fin (m+1):= ⟨min (w x y.val) m,by omega⟩
 have hi:(A.image w).card≤(A.image f).card:= by
  apply Classes.z122
  intro x hx z hz' he
  funext y
  by_cases hy:y∈B
  ·have h:= congrArg Fin.val (congrFun he ⟨y,hy⟩)
   simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
  rw [hz _ hx _ hy,hz _ hz' _ hy]
 refine (a70.mpr (hi.trans (card_le_univ _))).trans ?_
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 push_cast
 exact pow_le_pow_right₀ (by simp) hc
def shadeCost:ℝ:= (2000000+1:ℝ)^4000000
lemma shade_pos:0 < shadeCost:= by unfold shadeCost; positivity
lemma z258 (sc:Scale P H X Y Z) (hr:Nonreal F)
  (hd:∀ s∈D,Good rm X Y Z s):
  ((D.image (shade P F)).card:ℝ)≤ distinctDistances P*shadeCost:= by
 refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
 ·exact a70.mpr (a10 (image_mono lengthOf (show D⊆P.offDiag from fun s hs => (hd s hs).off)))
 intro B hb he
 obtain rfl|⟨s,hs⟩:= B.eq_empty_or_nonempty
 ·simpa using shade_pos.le
 have hi:(B.image (shade P F)).card≤(B.image (tall P F)).card:=
  Classes.z122 fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
 refine (a70.mpr hi).trans ?_
 apply z69 (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
 ·exact fun _ h => tall_small sc (hd _ (hb h))
 exact fun _ h _ hn => z292 sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn
lemma chosen_iff:s∈chosen rm S₀ X Y Z ↔ Good rm X Y Z s∧Pass F S₀ s:= by
 rw [chosen,pass,kept,a2,a2]
 exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.mem,h.2⟩,h.1⟩⟩
lemma shade_all (hd:∀ s∈D,Good rm X Y Z s):
  z57 D (shade P F)⊆Motion.all P:= by
 intro c hc
 obtain ⟨h₁,h₂,h₃⟩:= z160.mp hc
 exact z114 (hd _ h₁) (hd _ h₂) (congrArg Prod.fst h₃)
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {x:ℂ} {s:Segment} {H X Y K:ℝ} {F:StableField}
variable {u:ℂ} {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
variable {rm:Room P F H}
namespace z12
open z1
variable {s':Segment}
set_option maxHeartbeats 1600000 in
lemma high_match (sc:Scale P H X Y Z) (hr:Nonreal F)
  (ht:Half F (swaps F (L P.card) Y) S₀)
  (h:s∈chosen rm S₀ X Y Z) (h':s'∈chosen rm S₀ X Y Z)
  (he:shade P F s=shade P F s') (hp:Y < log (primeSize p₀)):
  step F (vec s) p₀=step F (vec s') p₀:= by
 obtain ⟨h,hs⟩:= chosen_iff.mp h
 obtain ⟨h',hs'⟩:= chosen_iff.mp h'
 by_cases hb:limit (L P.card) < log (primeSize p₀)
 ·have hl:tall P F s p₀=tall P F s' p₀:= congrFun (congrArg Prod.snd he) _
  rw [tall,if_pos hb,tall,if_pos hb] at hl
  have ha:= z276 rm sc.high h.mem h.ne hp
  have ha':= z276 rm sc.high h'.mem h'.ne hp
  omega
 have hg:= by_length rm hr (z114 h h' (congrArg Prod.fst he)) p₀
 change step F (vec s) p₀+step F (vec s) (F.mirror.act p₀) =
  step F (vec s') p₀+step F (vec s') (F.mirror.act p₀) at hg
 by_cases hf:F.mirror.act p₀=p₀
 ·rw [hf] at hg
  omega
 by_cases hm:p₀∈S₀
 ·rw [z111 rm sc.high h.mem h.ne hp hs hm,z111 rm sc.high h'.mem h'.ne hp hs' hm]
 have hi:= ht.other (swap_iff.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
 have hv:Y < log (primeSize (F.mirror.act p₀)):= by rwa [F.mirror.size]
 rw [z111 rm sc.high h.mem h.ne hv hs hi,z111 rm sc.high h'.mem h'.ne hv hs' hi] at hg
 exact add_right_cancel hg
def label (rm:Room P F H) (Y:ℝ) (s:Segment):=
 ((low rm Y s).val,rm.common s)
lemma low_match (h:Good rm X Y Z s) (h':Good rm X Y Z s')
  (he:label rm Y s=label rm Y s') (hp:log (primeSize p₀)≤ Y):
  step F (vec s) p₀=step F (vec s') p₀:= by
 obtain ⟨ha,hb⟩:= Prod.mk.inj he
 have hl:= congrArg (fun I => (ord p₀ I:ℤ)) ha
 simp only [low,part_ord,if_pos hp,step_int rm h.mem h.ne,step_int rm h'.mem h'.ne,hb] at hl
 exact add_left_cancel hl
lemma label_cost (hz:0≤ Z) (hd:∀ s∈D,Good rm X Y Z s):
  ((D.image (label rm Y)).card:ℝ)≤ exp (Z+bonus F.K Z)*exp (2*H):= by
 let f (s:Segment):= (low rm Y s).val
 have hf:((D.image f).card:ℝ)≤ exp (Z+bonus F.K Z):= by
  apply z120 hz
  intro I hi
  obtain ⟨x,hx,rfl⟩:= a11.mp hi
  exact ⟨nonZeroDivisors.ne_zero (low rm Y x).property,(hd _ hx).small⟩
 have hs:D.image (label rm Y)⊆D.image f ×ˢ Icc 1 ⌊exp (2*H)⌋₊:= by
  intro u hu
  obtain ⟨s,hs,rfl⟩:= a11.mp hu
  exact a5.mpr ⟨a8 f hs,mem_Icc.mpr ⟨rm.common_pos (hd _ hs).mem,
   Nat.le_floor (rm.common_le (hd _ hs).mem)⟩⟩
 refine (a70.mpr (a10 hs)).trans ?_
 rw [a40,a72]
 exact a25 hf (by simpa using Nat.floor_le (exp_pos (2*H)).le) (by positivity) (exp_pos _).le
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {x y:ℂ} {s:Segment} {c:z0} {H X Y K:ℝ} {m:ℕ} {F:StableField}
variable {u v:ℂ} {a b h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
set_option maxHeartbeats 1600000 in
lemma flags_card (ha:0≤ a) (h:∀ u∈U,∀ σ,|logs F u σ - b|≤ a):
  ((U.image (flags F)).card:ℝ)≤(2*(a+3)+1)^F.degree:= by
 let m:= ⌈a+2⌉₊
 let f (u:ℂ) (σ:F.K→+*ℂ):= flags F u σ - ⌊b⌋
 have hs:U.image f⊆sides (fun _ => m):= by
  intro v hv
  obtain ⟨u,hu,rfl⟩:= a11.mp hv
  apply Fintype.mem_piFinset.mpr
  intro σ
  apply mem_Icc.mpr
  have hb:a+2≤(m:ℝ):= Nat.le_ceil _
  have he:= abs_le.mp (h _ hu σ)
  have hh:= Int.lt_floor_add_one (logs F u σ)
  have hl:= Int.floor_le (logs F u σ)
  have h₁:= Int.floor_le b
  have h₂:= Int.lt_floor_add_one b
  unfold f flags
  exact_mod_cast (show -(m:ℝ)≤(⌊logs F u σ⌋:ℝ) - ⌊b⌋∧
   (⌊logs F u σ⌋:ℝ) - ⌊b⌋≤ m from ⟨by linarith,by linarith⟩)
 have hc:(U.image (flags F)).card≤(U.image f).card:= by
  apply Classes.z122
  intro x _ y _ he
  funext σ
  exact sub_left_inj.mp (congrFun he σ)
 apply (a70.mpr (hc.trans (a10 hs))).trans
 rw [card_sides,a58,a55,NumberField.Embeddings.card]
 push_cast
 have ht:(m:ℝ)≤ a+3:= by
  unfold m
  linarith [Nat.ceil_lt_add_one (show 0≤ a+2 by positivity)]
 unfold StableField.degree at*
 gcongr
lemma log_vec (h:Good rm X Y Z s) (σ:F.K→+*ℂ):
  log (radius F H (L P.card)) - X≤ logs F (vec s) σ∧
  logs F (vec s) σ≤ log (radius F H (L P.card))+2:= by
 have hl:width P F H X < ‖σ (pick F (vec s))‖:=
  a65 (fun he => h.spread ⟨σ,he⟩)
 have hu:= picked (vec_bound rm h.mem) σ
 have hr:0 < radius F H (L P.card):= exp_pos _
 have hp:0 < width P F H X:= mul_pos hr (exp_pos _)
 have ht:= a34 hp hl.le
 have hq:= a34 (hp.trans hl) hu
 rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
 rw [log_mul (by norm_num) hr.ne'] at hq
 unfold logs
 constructor <;> linarith [a62 (by norm_num:(0:ℝ) < 2)]
lemma log_rot (h:Good rm X Y Z c.1) (h':Good rm X Y Z c.2) (σ:F.K→+*ℂ):
  |logs F (rotation c) σ|≤ X+2:= by
 have hp (s:Segment) (hs:Good rm X Y Z s):‖σ (pick F (vec s))‖≠0:=
  (norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne (vec_in rm hs.mem) hs.ne))).ne'
 change |log ‖σ (pick F (vec c.2 / vec c.1))‖|≤ X+2
 rw [pick_div (vec_in rm h'.mem) (vec_in rm h.mem),map_div₀,
  norm_div,log_div (hp _ h') (hp _ h)]
 change |logs F (vec c.2) σ - logs F (vec c.1) σ|≤ X+2
 rw [abs_le]
 constructor <;> linarith [log_vec h σ,log_vec h' σ]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {x y p z:ℂ} {c:z0} {H X Y K:ℝ} {F:StableField}
variable {u:ℂ} {d h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
variable {c':z0}
def tickets (rm:Room P F H) (Y:ℝ) (c:z0):=
 (label rm Y c.1,label rm Y c.2)
def matched (rm:Room P F H) (S₀:Finset (Place F.K)) (X Y Z:ℝ):=
 z57 (chosen rm S₀ X Y Z) (shade P F)
lemma match_all:matched rm S₀ X Y Z⊆Motion.all P:=
 shade_all (fun _ h => (chosen_iff.mp h).1)
lemma z301 (hz:0≤ Z):
  (((matched rm S₀ X Y Z).image (tickets rm Y)).card:ℝ)≤
   (exp (Z+bonus F.K Z)*exp (2*H))^2:= by
 let B:= (chosen rm S₀ X Y Z).image (label rm Y)
 have hb:(B.card:ℝ)≤ exp (Z+bonus F.K Z)*exp (2*H):=
  label_cost hz fun _ hs => (chosen_iff.mp hs).1
 have hs:(matched rm S₀ X Y Z).image (tickets rm Y)⊆B ×ˢ B:= by
  intro z hz
  obtain ⟨c,hc,rfl⟩:= a11.mp hz
  obtain ⟨h₁,h₂,_⟩:= z160.mp hc
  exact a5.mpr ⟨a8 _ h₁,a8 _ h₂⟩
 refine (a70.mpr (a10 hs)).trans ?_
 rw [a40,a72,← sq]
 gcongr
set_option maxHeartbeats 1600000 in
lemma same_rates (sc:Scale P H X Y Z) (hr:Nonreal F)
  (ht:Half F (swaps F (L P.card) Y) S₀)
  (hc:c∈matched rm S₀ X Y Z) (hd:c'∈matched rm S₀ X Y Z)
  (he:tickets rm Y c=tickets rm Y c'):
  rates F (rotation c)=rates F (rotation c'):= by
 have hl:= match_all hc
 have hl':= match_all hd
 obtain ⟨h₁,h₂,he₁⟩:= z160.mp hc
 obtain ⟨h₃,h₄,he₂⟩:= z160.mp hd
 obtain ⟨ha,hb⟩:= Prod.mk.inj he
 funext p
 apply (step_iff (z55 rm hl) (z55 rm hl')
  (nz_of_unit (Motion.unit hl)) (nz_of_unit (Motion.unit hl'))).mp
 rw [z32 rm hl,z32 rm hl']
 rcases le_or_gt (log (primeSize p)) Y with hp|hp
 ·rw [low_match (chosen_iff.mp h₁).1 (chosen_iff.mp h₃).1 ha hp,
   low_match (chosen_iff.mp h₂).1 (chosen_iff.mp h₄).1 hb hp]
 rw [high_match sc hr ht h₁ h₂ he₁ hp,high_match sc hr ht h₃ h₄ he₂ hp,
  sub_self,sub_self]
def ratioCost (F:StableField) (H X Z:ℝ):=
 (exp (Z+bonus F.K Z)*exp (2*H))^2*
  ((2*(X+2+3)+1)^F.degree*(2*exp 1+1)^F.degree)
set_option maxHeartbeats 1600000 in
lemma ratio_list (sc:Scale P H X Y Z) (hr:Nonreal F)
  (ht:Half F (swaps F (L P.card) Y) S₀):
  (((matched rm S₀ X Y Z).image rotation).card:ℝ)≤ ratioCost F H X Z:= by
 have hx:0≤ X+2:= by nlinarith [sc.enough]
 refine image_by rotation (z301 sc.zpos.le) (by positivity) ?_
 intro B hb he
 have hf:∀ u∈B.image rotation,∀ σ,|logs F u σ - 0|≤ X+2:= by
  intro u hu σ
  obtain ⟨c,hc,rfl⟩:= a11.mp hu
  obtain ⟨h₁,h₂,_⟩:= z160.mp (hb hc)
  rw [sub_zero]
  exact log_rot (chosen_iff.mp h₁).1 (chosen_iff.mp h₂).1 σ
 refine count_by (fun x h => a8 (flags F) h)
  (flags_card hx hf) (by positivity) ?_
 intro A ha he'
 refine z188 ?_ ?_ he'
 ·intro x h
  obtain ⟨c,hc,rfl⟩:= a11.mp (ha h)
  exact ⟨z55 rm (match_all (hb hc)),nz_of_unit (Motion.unit (match_all (hb hc)))⟩
 intro x h y h'
 obtain ⟨c,hc,rfl⟩:= a11.mp (ha h)
 obtain ⟨d,hd,rfl⟩:= a11.mp (ha h')
 exact same_rates sc hr ht (hb hc) (hb hd) (he _ hc _ hd)
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {S:Finset z0} {g:Motion} {s:Segment} {c:z0} {C H X Y K:ℝ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
variable {rm:Room P F H}
namespace z12
open z1
lemma half_range (hr:Range S₀ Λ Y) (ht:Half F S₀ T₀):Range T₀ Λ Y:=
 hr.mono (by rw [ht.full]; exact subset_union_left)
lemma hit_pass (hu:U⊆P):
  Passing.hits (pass F S₀ P) (U ×ˢ U)=((pass F S₀ U).card:ℝ):= by
 unfold Passing.hits
 congr 2
 ext s
 simp only [pass,kept,mem_inter,a2,a5]
 exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨hu h.1.1,hu h.1.2⟩,h.2⟩,h.1⟩⟩
lemma z54 (hs:S⊆Motion.all P) (hd:∀ c∈S,c.1∈pass F S₀ P):
  (S.card:ℝ)≤∑ g∈S.image ofPair,((pass F S₀ (domain P g)).card:ℝ):= by
 refine (z56 (V₀:= fun g => domain P g ×ˢ domain P g) hs hd
  (fun c h => a5.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)).trans ?_
 exact le_of_eq (a15 rfl fun g _ => hit_pass (domain_sub P g))
lemma z266 {Γ:Finset Motion} (rm:Room P F H)
  (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hx:0≤ X)
  (h₁:∀ g∈Γ,Motion.mass P g≤ exp (-X)*P.card)
  (h₂:∀ g∈Γ,g.u∈U):
  ∑ g∈Γ,((pass F S₀ (domain P g)).card:ℝ)≤
   z201 S₀*(exp (18-X/2)*U.card)*(P.card:ℝ)^3:= by
 have hw:0 < z201 S₀:= exp_pos _
 calc
  _≤∑ g∈Γ,z201 S₀*exp (18-X/2)*P.card*Motion.mass P g:= by
   refine a6 fun g hg => Room.thin_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
   rw [mul_comm]; exact h₁ _ hg
  _≤ _:= by
   rw [← mul_sum]
   exact (a1 (z149 P h₂) (by positivity)).trans
     (le_of_eq (by ring))
def passCost (C X Y:ℝ):= exp 16*(1+X/Y)*(8*C*(1+X))
set_option maxHeartbeats 1600000 in
lemma z139 {Γ:Finset Motion} (rm:Room P F H)
  (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hC:SparseCount C) (hc:0≤ C) (hn:2≤ P.card)
  (hx:0≤ X) (hu:∀ g∈Γ,‖g.u‖=1)
  (hm:∀ g∈Γ,2≤ Motion.mass P g∧exp (-X)*P.card≤ Motion.mass P g):
  ∑ g∈Γ,((pass F S₀ (domain P g)).card:ℝ)≤
   z201 S₀*passCost C X Y*(P.card:ℝ)^3:= by
 have hw:0 < z201 S₀:= exp_pos _
 have hy':0≤ Y:= (by positivity:(0:ℝ)≤100*H^4).trans hy
 calc
  _≤∑ g∈Γ,z201 S₀*(exp 16*(1+X/Y))*Motion.mass P g^2:= by
   refine a6 fun g hg => Room.dense_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
   rw [mul_comm]; exact (hm _ hg).2
  _≤ _:= by
   rw [← mul_sum]
   exact (a1 (z155 hC hc hn hx hu hm) (by positivity)).trans
     (le_of_eq (by unfold passCost; ring))
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {S:Finset z0} {g:Motion} {s:Segment} {c:z0} {C H X Y K:ℝ} {F:StableField}
variable {u:ℂ} {b h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
set_option maxHeartbeats 1600000 in
lemma pass_count (rm:Room P F H)
  (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hC:SparseCount C) (hc:0≤ C) (hn:2≤ P.card)
  (hx:0≤ X) (hs:S⊆Motion.all P) (hd:∀ c∈S,c.1∈pass F S₀ P):
  (S.card:ℝ)≤ z201 S₀*(exp (18-X/2)*(S.image rotation).card+
   passCost C X Y)*(P.card:ℝ)^3:= by
 let Γ:= S.image ofPair
 let light (g:Motion):= Motion.mass P g≤ exp (-X)*P.card
 have ht:∀ g∈Γ,g.u∈S.image rotation∧‖g.u‖=1∧2≤ Motion.mass P g:= by
  intro g hg
  obtain ⟨c,hc,rfl⟩:= a11.mp hg
  exact ⟨a8 rotation hc,Motion.unit (hs hc),mass_lower (hs hc)⟩
 have ht₁:= z266 (Γ:=Γ.filter light) rm hh hy hr hx
  (fun _ h => (a2.mp h).2) (fun _ h => (ht _ (a2.mp h).1).1)
 have ht₂:= z139 (Γ:=Γ.filter fun g => ¬light g) rm hh hy hr hC hc hn hx
  (fun _ h => (ht _ (a2.mp h).1).2.1)
  (fun _ h => ⟨(ht _ (a2.mp h).1).2.2,le_of_not_ge (a2.mp h).2⟩)
 have hv:= a24 ht₁ ht₂
 rw [a18,← add_mul,← mul_add] at hv
 exact (z54 hs hd).trans hv
lemma z45 (rm:Room P F H) (sc:Scale P H X Y Z) (hr:Range S₀ (L P.card) Y):
  z201 S₀*(P.card:ℝ)^2 / 2≤(chosen rm S₀ X Y Z).card:= by
 have hw:0 < z201 S₀:= exp_pos _
 have he:exp (-X/5)≤1/4:= by
  rw [neg_div,exp_neg,inv_eq_one_div]
  exact a54 (by norm_num) (by nlinarith [rm.min,sc.enough,a3 (X/5)])
 have h₁:= (Room.total (rm:=rm) sc.ample sc.high hr).1
 have h₂:= (cleanup rm sc hr).trans (a1 he (by positivity))
 have h₃:((pass F S₀ P).card:ℝ)≤
   (pass F S₀ P \ chosen rm S₀ X Y Z).card+(chosen rm S₀ X Y Z).card:= by
  exact_mod_cast card_le_card_sdiff_add_card
 linarith [show 0≤ z201 S₀*(P.card:ℝ)^2 by positivity]
set_option maxHeartbeats 1600000 in
lemma z295 (rm:Room P F H) (sc:Scale P H X Y Z) (hr:Nonreal F)
  (ht:Half F (swaps F (L P.card) Y) S₀)
  (hC:SparseCount C) (hc:0≤ C) (hn:2≤ P.card)
  (hb:0≤ b) (hl:exp (18-b/2)*ratioCost F H X Z≤1):
  z201 S₀*P.card≤4*shadeCost*(1+passCost C b Y)*distinctDistances P:= by
 have hw:0 < z201 S₀:= exp_pos _
 have hp:0 < (P.card:ℝ):= by exact_mod_cast (by omega:0 < P.card)
 have hg:= half_range (swap_range F (L P.card) Y) ht
 let D:= chosen rm S₀ X Y Z
 have h₁:z201 S₀*(P.card:ℝ)^2 / 2≤ D.card:= z45 rm sc hg
 have h₂:(D.card:ℝ)^2≤(D.image (shade P F)).card*((matched rm S₀ X Y Z).card:ℝ):= by
  unfold matched
  exact_mod_cast z59 (fun s h => a8 (shade P F) (s:=D) h)
 have h₃:((D.image (shade P F)).card:ℝ)≤ distinctDistances P*shadeCost:=
  z258 sc hr (fun _ h => (chosen_iff.mp h).1)
 have h₄:((matched rm S₀ X Y Z).card:ℝ)≤
   z201 S₀*(1+passCost C b Y)*(P.card:ℝ)^3:= by
  refine (pass_count rm sc.ample sc.high hg hC hc hn hb match_all
   (fun c h => (a2.mp (z160.mp h).1).1)).trans ?_
  exact a0 (a1
   (add_le_add_left ((a1 (ratio_list sc hr ht) (exp_pos _).le).trans hl) _)
   hw.le) (by positivity)
 have he:= ((a9 (by positivity) h₁ 2).trans h₂).trans
  (a25 h₃ h₄ (by positivity) (a12 (by positivity) shade_pos.le))
 apply a23 _ (by positivity:0 < z201 S₀*(P.card:ℝ)^3)
 linarith only [he]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {t:ℂ} {X K:ℝ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
structure Conditions (P:Finset ℂ) (F:StableField) (θ:ℝ) where
 room:Room P F (exp (3*θ))
 many:2≤ P.card
 space:exp (1000000000000*θ)≤ L P.card
 few:ratio P≤1
 deg:(F.degree:ℝ)≤θ^3
 nonreal:Nonreal F
lemma log_plus (hx:0≤ X):log (exp X+1)≤ X+1:= by
 apply (a27 (by positivity)).mpr
 rw [exp_add]
 nlinarith [a37.mpr hx,a3 1]
set_option maxHeartbeats 1600000 in
lemma z249:
  ∀ᶠ t:ℝ in atTop,∀ P:Finset ℂ,exp (1000000000000*t)≤ L P.card→
   Scale P (exp (3*t)) (exp (10*t)) (exp (100*t)) (exp (111*t)):= by
 have h₁:∀ᶠ t:ℝ in atTop,10000000*exp (3*t)^4≤ exp (1000000000000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂:∀ᶠ t:ℝ in atTop,100*exp (3*t)^4≤ exp (100*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₃:∀ᶠ t:ℝ in atTop,100*exp (3*t)^2≤ exp (10*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₄:∀ᶠ t:ℝ in atTop,1000000*exp (100*t)+32*(exp (111*t)+exp (100*t))≤
   exp (1000000000000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₅:∀ᶠ t:ℝ in atTop,
   71*exp (3*t)^2+15*((12+8*(100*t+1))*exp (3*t))+exp (10*t)≤ exp (11*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop 0] with t h₁ h₂ h₃ h₄ h₅ ht P hl
 have h₆:= exp_pos (111*t)
 have h₇:= exp_pos (100*t)
 refine ⟨h₁.trans hl,h₂,h₃,a4.mpr (by linarith),
  by unfold limit; linarith,h₆,by linarith,?_,a4.mpr (by linarith)⟩
 rw [← exp_sub,show 111*t-100*t=11*t by ring]
 refine le_trans ?_ h₅
 have h₈:= log_plus (show 0≤100*t by positivity)
 gcongr
set_option maxHeartbeats 1600000 in
lemma z224:
  ∀ᶠ t:ℝ in atTop,∀ F:StableField,(F.degree:ℝ)≤ t^3→
   exp (18-exp (115*t)/2)*ratioCost F (exp (3*t)) (exp (10*t)) (exp (111*t))≤1:= by
 have hg:∀ᶠ t:ℝ in atTop,
   36+4*(exp (111*t)+(24+16*(111*t+1))*t^3+2*exp (3*t))+
     2*(t^3*(103+10*t)+t^3*102)≤ exp (115*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hg,eventually_ge_atTop 10] with t hg ht F hd
 unfold ratioCost
 rw [← exp_zero]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [exp_zero,max_eq_left (by linarith:100≤10*t),max_eq_left (by linarith:100≤10*t+1),
  max_eq_left (by linarith:0≤100+(10*t+1+1)),max_eq_left (by norm_num:(0:ℝ)≤100+1)]
 have hb:bonus F.K (exp (111*t))≤(24+16*(111*t+1))*t^3:= by
  change (24+16*log (exp (111*t)+1))*(F.degree:ℝ)≤ _
  exact a25 (by linarith [log_plus (show 0≤111*t by linarith)]) hd
   (by positivity) (by linarith)
 linarith only [hg,hb,a0 hd (by linarith:0≤103+10*t),hd]
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {t:ℂ} {C K:ℝ} {F:StableField}
variable {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
lemma z200 (C:ℝ):
  ∀ᶠ t:ℝ in atTop,4*shadeCost*(1+passCost C (exp (115*t)) (exp (100*t)))≤
   exp (160*t):= by
 have hg:∀ᶠ t:ℝ in atTop,
   4*shadeCost*(1+exp 16*(1+exp (15*t))*(8*C*(1+exp (115*t))))≤ exp (160*t):= by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hg] with t ht
 rwa [passCost,← exp_sub,show 115*t-100*t=15*t by ring]
lemma z116 (ht:Half F S₀ T₀):volume S₀=2*volume T₀:= by
 rw [ht.full,two_mul,← z317 F T₀]
 conv_lhs => rw [volume,sum_union ht.separate]
 rw [z317]
 change volume T₀+volume (T₀.image F.mirror.act)=_
 rw [z317]
def Main (P:Finset ℂ) (F:StableField) (θ:ℝ):=
 swaps F (L P.card) (exp (100*θ))
lemma z294 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},Conditions P F t→
  ∀ {T:Finset (Place F.K)},Half F (Main P F t) T→
   z201 T*P.card≤ exp (160*t)*distinctDistances P:= by
 obtain ⟨C,hc,hC⟩:= (Fact.out:(∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C))
 filter_upwards [z249,z224,z200 C] with t hsc hr hg P F hp T ht
 exact (z295 hp.room (hsc _ hp.space) hp.nonreal ht hC
  (by linarith) hp.many (exp_pos _).le (hr _ hp.deg)).trans
   (a0 hg (a69 _))
lemma Conditions.Lpos (ctx:Conditions P F θ):0 < L P.card:=
 (exp_pos _).trans_le ctx.space
lemma Conditions.npos (ctx:Conditions P F θ):0 < (P.card:ℝ):=
 by exact_mod_cast a46 (by decide:0 < 2) ctx.many
lemma Conditions.count (ctx:Conditions P F θ):
  (distinctDistances P:ℝ)*√(L P.card)≤ P.card:= by
 simpa only [one_mul] using (a39 ctx.npos).mp ctx.few
lemma abundance [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},Conditions P F t→
   W P.card - 320*t≤ volume (Main P F t):= by
 filter_upwards [z294] with t he P F hp
 obtain ⟨T,ht⟩:= select F (L P.card) (exp (100*t))
 have h:z201 T*√(L P.card)≤ exp (160*t):= by
  apply a23 _ hp.npos
  rw [a68]
  exact (a0 (he hp ht) (sqrt_nonneg _)).trans
   (by rw [a19]; exact a1 hp.count (exp_pos _).le)
 have hh:= a34 (mul_pos (omega_pos T) (sqrt_pos_of_pos hp.Lpos)) h
 rw [log_mul (omega_pos T).ne' (sqrt_pos_of_pos hp.Lpos).ne',
  log_sqrt hp.Lpos.le,z201,log_exp,log_exp] at hh
 rw [Main,z116 ht,W]
 linarith
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p t:ℂ} {C Y K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
lemma Conditions.large (ctx:Conditions P F θ):
  1000000000000*θ≤ W P.card:= by
 have h:= a34 (exp_pos _) ctx.space
 rwa [log_exp] at h
lemma Conditions.upper (ctx:Conditions P F θ) (hy:High (exp (3*θ)) Y)
  (hr:Range S₀ (L P.card) Y) (hl:Y≤ L P.card):
  volume S₀≤ W P.card+13:= by
 have hi:= ctx.room.interval hy hr
 refine (hi.volume_le hl).trans ?_
 have h:= a63 (by linarith [hi.start]:1≤ Y)
 unfold W
 linarith
def tests (P:Finset ℂ) (F:StableField) (θ:ℝ):=
 swaps F (L P.card) (exp (1000*θ))
lemma z300 (ht:0≤θ) (F:StableField) (P:Finset ℂ):
  tests P F θ=raiseTo (Main P F θ) (exp (1000*θ)):= by
 ext p
 rw [tests,swap_iff,raiseTo,a2,Main,swap_iff]
 have hl:exp (100*θ)≤ exp (1000*θ):= a4.mpr (by linarith)
 exact ⟨fun h => ⟨⟨hl.trans_lt h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
structure Abundant (P:Finset ℂ) (F:StableField) (θ:ℝ):Prop where
 at_least:1≤θ
 scale:Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ))
 many:W P.card - 1300*θ≤ volume (tests P F θ)
 upper:volume (tests P F θ)≤ W P.card+13
set_option maxHeartbeats 1600000 in
lemma abundant [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},Conditions P F t→
   Abundant P F t:= by
 filter_upwards [abundance,z249,eventually_ge_atTop 1] with t hm hsc ht P F hp
 have sc:= hsc P hp.space
 have hb:exp (100*t)≤ exp (1000*t):= a4.mpr (by linarith)
 have hr:Range (Main P F t) (L P.card) (exp (100*t)):= swap_range F (L P.card) _
 refine ⟨ht,sc,?_,hp.upper (le_trans sc.high hb) (swap_range F (L P.card) _)
  ((a4.mpr (by linarith)).trans hp.space)⟩
 have hu:= z219 (hp.room.interval sc.high hr) hb
 rw [← z300 (by linarith)] at hu
 have hl:= a34 (omega_pos _) hu
 rw [log_mul (omega_pos _).ne' (by positivity),log_mul (exp_pos _).ne' (by positivity),
  log_div (exp_pos _).ne' (exp_pos _).ne',z201,z201,
  log_exp,log_exp,log_exp,log_exp,log_exp] at hl
 linarith [hm hp]
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U:Finset ℂ} {D E:Finset Segment} {x y:ℂ} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {w:ℂ} {a h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {M₀ μ:ℝ}
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
lemma z303 (ht:Local.Tiled D K):0≤ K:= by
 induction ht with
 | rect => norm_num
 | empty => exact le_rfl
 | join _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
 | mono _ h h' => exact h'.trans h
set_option maxHeartbeats 1600000 in
lemma z302 {w:Segment→ℝ}
  (hμ:0≤μ) (hm:0≤ M₀)
  (h:∀ U⊆P,∀ V⊆P,Estimate (∑ s∈U ×ˢ V,w s) (U.card*V.card) μ M₀)
  (ht:Local.Tiled D K) (hd:D⊆P ×ˢ P):
  Estimate (∑ s∈D,w s) D.card μ (K*M₀):= by
 induction ht with
 | rect U V =>
  rw [a40,a72,one_mul]
  obtain h₁|h₁:= U.eq_empty_or_nonempty
  ·simp [Estimate,h₁,a12 hμ hm]
  obtain h₂|h₂:= V.eq_empty_or_nonempty
  ·simp [Estimate,h₂,a12 hμ hm]
  have hs (x y:ℂ) (hx:x∈U) (hy:y∈V):x∈P∧y∈P:=
   a5.mp (hd (show (x,y)∈U ×ˢ V from a5.mpr ⟨hx,hy⟩))
  exact h U (fun x hx => (hs x _ hx h₂.choose_spec).1)
   V (fun y hy => (hs _ y h₁.choose_spec hy).2)
 | empty => simp [Estimate]
 | @join D E x y ht₁ ht₂ hde ih₁ ih₂ =>
  have hh:= a24 (ih₁ (subset_union_left.trans hd)) (ih₂ (subset_union_right.trans hd))
  unfold Estimate
  rw [sum_union hde,card_union_of_disjoint hde,Nat.cast_add,add_mul,
   add_sub_add_comm]
  exact (abs_add_le _ _).trans (hh.trans (le_of_eq (by ring)))
 | mono _ h ih => exact (ih hd).weaken hμ (a0 h hm)
lemma z304 (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ha:0≤ a) (ha':a≤1)
  (ht:Local.Tiled D K) (hd:D⊆P ×ˢ P):
  Estimate (∑ s∈D,value F a S₀ s) D.card (model a S₀)
   (K*(exp (-Y/3)*(P.card:ℝ)^2)):= by
 refine z302 (model_pos ..).le (by positivity) ?_ ht hd
 intro U hu V hv
 apply (Room.sieve (rm:=rm) hh hy hr ha ha' hu hv).weaken (model_pos ..).le
 have hv₁:√(U.card:ℝ)*√(V.card:ℝ)≤ P.card:= by
  rw [← sqrt_mul (a69 _),← sqrt_sq (a69 P.card),
   sq (P.card:ℝ)]
  exact sqrt_le_sqrt (a25 (a70.mpr (a10 hu))
   (a70.mpr (a10 hv)) (by positivity) (by positivity))
 rw [a19,sq]
 gcongr
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {s:Segment} {Y K:ℝ} {F:StableField}
variable {a:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
namespace z12
open z1
namespace z14
open Spin
set_option maxHeartbeats 1600000 in
lemma z275 (j:ℕ) (hy:1000≤ Y)
  (ht:PrimeMass.threshold F (delta F.K)≤ Y)
  (hr:∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤2^j*Y):
  ∑ p∈S₀,chance p^2≤ exp (15-Y):= by
 induction j generalizing S₀ Y with
 | zero =>
  have he:S₀=∅:= a33.mpr fun p hp => by
   obtain ⟨h₁,h₂⟩:= hr _ hp
   simp only [pow_zero,one_mul] at h₂
   exact h₁.not_ge h₂
  rw [he,a64]; positivity
 | succ j ih =>
  let f (p:Place F.K):= log (primeSize p)≤2*Y
  have hb:∀ p∈S₀.filter f,Y≤ log (primeSize p)∧log (primeSize p)≤2*Y:=
   fun p hp => ⟨(hr _ (a2.mp hp).1).1.le,(a2.mp hp).2⟩
  have bl:Block (S₀.filter f) Y:=
   ⟨hy,hb,vol_band le_rfl (by linarith) ht hb⟩
  have hd:∀ p∈S₀.filter (fun p => ¬f p),
     2*Y < log (primeSize p)∧log (primeSize p)≤2^j*(2*Y):= by
   intro p hp
   rw [← a19,← pow_succ]
   exact ⟨a65 (a2.mp hp).2,(hr _ (a2.mp hp).1).2⟩
  rw [← a18 S₀ f]
  have he:exp (15-2*Y)≤ exp (14-Y):= a4.mpr (by linarith)
  refine (a24 bl.squares (ih (by linarith) (by linarith) hd)).trans ?_
  rw [show 15-Y=14-Y+1 by ring,exp_add]
  nlinarith [a3 1,exp_pos (14-Y)]
lemma z40 (hi:Interval S₀ Λ Y) (hl:0≤Λ):
  ∑ p∈S₀,chance p^2≤ exp (15-Y):= by
 obtain ⟨j,_,hj⟩:= hi.depth hl
 exact z275 _ hi.start hi.good hj
def hitList (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):=
 S₀.filter (Hit F s)
lemma value_eq (F:StableField) (a:ℝ) (S₀:Finset (Place F.K)) (s:Segment):
  value F a S₀ s=(1-a)^(hitList F S₀ s).card:= by
 rw [← a58,hitList,prod_filter]
 apply prod_congr rfl
 intro p _
 simp only [Bonferroni.scale,mark]
 split_ifs <;> simp
lemma val_nonneg (F:StableField) (ha:a≤1) (S₀:Finset (Place F.K)) (s:Segment):
  0≤ value F a S₀ s:= by rw [value_eq]; exact pow_nonneg (by linarith) _
lemma val_sub (ha:0≤ a) (ha':a≤1)
  (hs:T₀⊆S₀) (s:Segment):
  value F a S₀ s≤ value F a T₀ s:= by
 rw [value_eq,value_eq]
 exact pow_le_pow_of_le_one (by linarith) (by linarith)
  (a10 (filter_subset_filter _ hs))
lemma half_eq (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):
  value F 0.5 S₀ s=exp (-(log 2*(hitList F S₀ s).card)):= by
 rw [value_eq,mul_comm,exp_neg,a20,exp_log (by norm_num:(0:ℝ) < 2),← inv_pow]
 norm_num
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A:Finset ℂ} {p:ℂ} {s:Segment} {H Y K:ℝ} {m:ℕ} {F:StableField}
variable {a h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
set_option maxHeartbeats 1600000 in
lemma value_test (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1)
  (hi:logN I₀.val≤ L P.card/32) (hf:Free I₀ S₀):
  ∑ s∈P ×ˢ P,rm.test I₀ s*value F a S₀ s≤
   (model a S₀*P.card^2)*exp (71*H^2)*(sizeI I₀)⁻¹:= by
 have hs:= (rm.z99 hh hy hr ha ha' hf hi
  (Subset.refl _) (Subset.refl _)).upper
 rw [Real.mul_self_sqrt (a69 _)] at hs
 have hp:0≤ model a S₀:= (model_pos ..).le
 change _≤ model a S₀*_ at hs
 apply hs.trans
 have h:1.05*exp (70*H^2)+exp (-Y/3)≤ exp (71*H^2):= by
  rw [show 71*H^2=H^2+70*H^2 by ring,exp_add]
  have he:3≤ exp (H^2):= by nlinarith [rm.min,a3 (H^2)]
  have he':1≤ exp (70*H^2):= a37.mpr (by positivity)
  nlinarith [tiny_error (hy.lower rm.min)]
 have:= sizeI_pos I₀
 linarith [a1 (all_test rm hh hi) hp,
  a0 h (by positivity:0≤ model a S₀*P.card^2*(sizeI I₀)⁻¹)]
lemma hit_dvd (rm:Room P F H) (hy:High H Y) (hp:Y < log (primeSize p₀))
  (hs:s∈P ×ˢ P) (hh:Hit F s p₀):
  p₀.asIdeal ∣ principal (rm.integer s):= by
 by_cases hn:vec s=0
 ·exact Ideal.dvd_span_singleton.mpr (by
   have he:rm.clearedVec s=0:= by rw [Room.clearedVec,dil,hn,mul_zero]
   rw [Room.integer,he,show reprZ F 0=0 by simpa using reprZ_nat F 0]
   exact Ideal.zero_mem _)
 have h:= hh.resolve_left hn
 rw [intact rm hy hs hn hp,z35 (whole_in (whole_vec rm hs))
  (a32 (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)] at h
 have hz:rm.integer s≠0:= reprZ_ne (whole_in (whole_vec rm hs))
  (a32 (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)
 simpa only [pow_one] using (ord_ge p₀ (Lattice.z213.mpr hz) (m:=1)).mp (by exact_mod_cast h)
def pair (F:StableField) (p:Place F.K):= ({F.mirror.act p,p}:Finset (Place F.K))
lemma pair_sub (h:Paired F S₀) (hp:p₀∈S₀):pair F p₀⊆S₀:= by
 simp only [pair,insert_subset_iff,singleton_subset_iff]
 exact ⟨h.stable _ hp,hp⟩
lemma pair_value (hp:F.mirror.act p₀≠p₀):
  price (pair F p₀)=2*log (primeSize p₀)∧
  volume (pair F p₀)=2*chance p₀∧
  (sizeI (packet (pair F p₀) 1))⁻¹=chance p₀^2:= by
 have he:price (pair F p₀)=2*log (primeSize p₀):= by
  simp [price,pair,hp,F.mirror.size,two_mul]
 refine ⟨he,?_,?_⟩
 ·simp [volume,pair,chance,hp,F.mirror.size,two_mul]
 rw [z197,he,a74,one_mul,two_mul,exp_add,exp_log (z209 _),
  chance,inv_pow,sq]
lemma z194 {A:Finset (Place F.K)} (hd:Disjoint A S₀):Free (packet A 1) S₀:= by
 intro p hp
 change IsCoprime (factors A^1) _
 rw [pow_one]
 exact (z189 (disjoint_right.mp hd hp)).symm
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {p:ℂ} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
def Double (F:StableField) (s:Segment) (p:Place F.K):=
 Hit F s p∧Hit F s (F.mirror.act p)
def Single (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):=
 ∀ p∈S₀,¬Double F s p
set_option maxHeartbeats 1600000 in
lemma double_one (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ht:Paired F S₀) (hp:p₀∈S₀):
  ∑ s∈P ×ˢ P with Double F s p₀,value F 0.5 S₀ s≤
   model 0.5 S₀*P.card^2*exp (1+71*H^2)*chance p₀^2:= by
 let A:= pair F p₀
 let B:= S₀ \ A
 have hb:B⊆S₀:= sdiff_subset
 have hs:A⊆S₀:= pair_sub ht hp
 obtain ⟨he,he',hn⟩:= pair_value (ht.moved _ hp)
 have hi:logN (packet A 1).val≤ L P.card/32:= by
  rw [packet_log,he]
  have h:= (hr p₀ hp).2
  unfold limit at h
  have h':0≤ L P.card:= le_trans (by positivity) hh
  linarith
 have hf:Free (packet A 1) B:= z194 (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
 have hu:= value_test rm hh hy (hr.mono hb) (by norm_num:(0:ℝ)≤0.5)
  (by norm_num) hi hf
 have hm:model 0.5 B≤ model 0.5 S₀*exp 1:= by
  have he₁:volume B+volume A=volume S₀:= sum_sdiff hs
  unfold model
  rw [← exp_add,a4]
  change volume A=_ at he'
  linarith [(z39 p₀).2]
 refine le_trans ?_ (hu.trans ?_)
 ·rw [a35]
  apply a6
  intro s hs'
  split_ifs with hd
  ·have h:rm.test (packet A 1) s=1:= by
     apply if_pos
     apply Ideal.dvd_span_singleton.mp
     apply packet_iff.mpr
     intro q hq
     rw [pow_one]
     have h':Hit F s q:= by
      rcases mem_insert.mp hq with rfl|hj
      ·exact hd.2
      rw [mem_singleton.mp hj]
      exact hd.1
     exact hit_dvd rm hy (hr _ (hs hq)).1 hs' h'
   rw [h,one_mul]
   exact val_sub (by norm_num) (by norm_num) hb _
  exact a12 (rm.z298 ..) (val_nonneg _ (by norm_num) _ _)
 rw [hn,exp_add]
 exact (a0 (a0
  (a0 hm (by positivity)) (exp_pos _).le)
  (a16 _)).trans (le_of_eq (by ring))
set_option maxHeartbeats 1600000 in
lemma z85 (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ht:Paired F S₀):
  ∑ s∈P ×ˢ P with ¬Single F S₀ s,value F 0.5 S₀ s≤
   model 0.5 S₀*P.card^2*exp (-Y/2):= by
 have hl:0≤ L P.card:= le_trans (by positivity) hh
 have hw:= model_pos 0.5 S₀
 calc
  _≤∑ p∈S₀,∑ s∈P ×ˢ P with Double F s p,value F 0.5 S₀ s:= by
   simp only [a35]
   rw [sum_comm]
   refine a6 fun s hs => ?_
   have h (p:Place F.K) (_:p∈S₀):
      0≤ if Double F s p then value F 0.5 S₀ s else 0:= by
     split_ifs
     ·exact val_nonneg _ (by norm_num) _ _
     exact le_rfl
   by_cases hn:¬Single F S₀ s
   · rw [if_pos hn]
     unfold Single at hn
     push Not at hn
     obtain ⟨p,hp,hp'⟩:= hn
     simpa only [if_pos hp'] using single_le_sum h hp
   rw [if_neg hn]
   exact a51 h
  _≤∑ p∈S₀,model 0.5 S₀*P.card^2*exp (1+71*H^2)*chance p^2:=
   a6 fun _ hp => double_one rm hh hy hr ht hp
  _≤ _:= by
   rw [← mul_sum,a19]
   apply a1 _ (by positivity)
   refine (a1 (z40 (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
   rw [← exp_add,a4]
   unfold High at hy
   nlinarith [rm.min,a16 (H^2-2)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {x:ℂ} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {a h:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
def cutoff (S₀:Finset (Place F.K)):= exp (-0.342*volume S₀)
lemma tilt (h:cutoff S₀ < value F 0.5 S₀ s):
  value F 0.5 S₀ s≤ exp (0.002475*volume S₀)*value F 0.50249 S₀ s:= by
 let j:= (hitList F S₀ s).card
 rw [cutoff,half_eq,exp_lt_exp] at h
 have hm:(j:ℝ)≤0.495*volume S₀:= by
  change _ < -(log 2*(j:ℝ)) at h
  nlinarith [log_two_gt_d9,a69 (α:=ℝ) j,z319 S₀]
 have hp:1-0.5≤ exp 0.005*(1-0.50249):= by
  linarith [quadratic_le_exp_of_nonneg (by norm_num:(0:ℝ)≤0.005)]
 rw [value_eq,value_eq]
 refine (a9 (by norm_num) hp j).trans ?_
 rw [mul_pow,← a20]
 exact a0 (a4.mpr (by linarith))
  (pow_nonneg (by norm_num) _)
lemma z112 (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ha:0≤ a) (ha':a≤1):
  ∑ s∈P ×ˢ P,value F a S₀ s≤2*model a S₀*P.card^2:= by
 have h:= (Room.sieve (rm:=rm) hh hy hr ha ha' (Subset.refl _) (Subset.refl _)).upper
 rw [Real.mul_self_sqrt (a69 _)] at h
 refine h.trans ?_
 linarith only [a0 (tiny_error (hy.lower rm.min))
  (by have:= model_pos a S₀; positivity:0≤ model a S₀*P.card^2),
  show 0≤ model a S₀*P.card^2 by have:= model_pos a S₀; positivity]
set_option maxHeartbeats 1600000 in
lemma tilt_loss (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y):
  ∑ s∈P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s,value F 0.5 S₀ s≤
   model 0.5 S₀*P.card^2*(2*exp (-0.000015*volume S₀)):= by
 have hw:= z112 rm hh hy hr (by norm_num:(0:ℝ)≤0.50249) (by norm_num)
 calc
  _≤∑ s∈P ×ˢ P,exp (0.002475*volume S₀)*value F 0.50249 S₀ s:= by
   rw [a35]
   apply a6
   intro s _
   split_ifs with hs
   ·exact tilt hs
   exact a12 (exp_pos _).le (val_nonneg _ (by norm_num) _ _)
  _≤ _:= by
   rw [← mul_sum]
   refine (a1 hw (exp_pos _).le).trans (le_of_eq ?_)
   have he:exp (0.002475*volume S₀)*model 0.50249 S₀ =
      model 0.5 S₀*exp (-0.000015*volume S₀):= by
     rw [model,model,← exp_add,← exp_add]
     congr 1
     ring
   linarith only [congrArg (fun x:ℝ => x*P.card^2) he]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {R K:ℝ} {n:ℕ} {F:StableField}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
def lineLimit (n:ℕ):= ⌈exp (0.17*W n)⌉₊
lemma z146 (n:ℕ):0 < lineLimit n:= Nat.ceil_pos.mpr (exp_pos _)
lemma z145 (hw:0≤ W n):(lineLimit n:ℝ)≤2*exp (0.17*W n):= by
 unfold lineLimit
 linarith [Nat.ceil_lt_add_one (exp_pos (0.17*W n)).le,
  a37.mpr (by positivity:0≤0.17*W n)]
lemma exp_W (hl:0 < L n):exp (W n)=L n:= exp_log hl
lemma sqrt_W (hl:0 < L n):exp (W n/2)=√(L n):= by rw [exp_half,exp_W hl]
lemma exp_frac (ctx:Conditions P F θ):exp (W P.card/2)≤ P.card:= by
 rw [sqrt_W ctx.Lpos]
 have hp:= ctx.npos
 exact (Real.sqrt_le_iff.mpr ⟨hp.le,
  by unfold L; nlinarith [a16 ((P.card:ℝ)-1),a62 (show 0 < 2*(P.card:ℝ) by positivity)]⟩)
set_option maxHeartbeats 1600000 in
lemma line_cost (ctx:Conditions P F θ) (hw:0≤ W P.card):
  Classes.lineCost P (lineLimit P.card)≤201*P.card^2*exp (-(0.17*W P.card)):= by
 let R:= exp (0.17*W P.card)
 have hp:= ctx.npos
 have hh:R*R≤√(L P.card):= by
  rw [← sqrt_W ctx.Lpos]
  unfold R
  rw [← exp_add,a4]
  linarith
 have hn:R≤ P.card:=
  (a4.mpr (by linarith:0.17*W P.card≤ W P.card/2)).trans (exp_frac ctx)
 have hb:(2*distinctDistances P+2:ℝ)*R*R≤4*P.card:= by
  rw [a19]
  refine (a1 hh (by positivity)).trans ?_
  have hu:= exp_frac ctx
  rw [sqrt_W ctx.Lpos] at hu
  linarith [ctx.count]
 have hr:0 < R:= exp_pos _
 rw [Classes.lineCost,exp_neg,← a48,le_div_iff₀ hr]
 have ha:192*(P.card:ℝ)^2 / lineLimit P.card*R≤192*(P.card:ℝ)^2:= by
  have hc:R≤(lineLimit P.card:ℝ):= Nat.le_ceil _
  exact (a1 hc (by positivity)).trans
   (a56 _ (hr.trans_le hc).ne').le
 have hz:= a0 (z145 hw)
  (show 0≤(2*distinctDistances P+2:ℝ)*P.card*R by positivity)
 change (lineLimit P.card:ℝ)*_≤2*R*_ at hz
 linarith only [ha,hz,a0 hb hp.le,a1 hn hp.le]
lemma line_loss (ctx:Conditions P F θ) (hw:0≤ W P.card)
  (hu:volume S₀≤ W P.card+13):
  ((Classes.lineBad P (lineLimit P.card)).card:ℝ)*cutoff S₀≤
   model 0.5 S₀*P.card^2*(201*exp (3-0.012*W P.card)):= by
 have hh:= (Classes.z144 (P:=P) (Subset.refl _) (z146 _)).trans
  (line_cost ctx hw)
 refine (a0 hh (exp_pos _).le).trans ?_
 unfold model
 have he:exp (-(0.17*W P.card))*exp (-0.342*volume S₀)≤
   exp (-(0.5*volume S₀))*exp (3-0.012*W P.card):= by
  rw [← exp_add,← exp_add,a4]
  linarith
 linarith only [a0 he (a16 (P.card:ℝ))]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {D E:Finset Segment} {s:Segment} {K:ℝ} {F:StableField}
variable {v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
def usable (P:Finset ℂ) (F:StableField) (S₀:Finset (Place F.K)) (D:Finset Segment):=
 ((D.filter (Single F S₀)).filter fun s => ¬cutoff S₀ < value F 0.5 S₀ s) \
  Classes.lineBad P (lineLimit P.card)
lemma z313 (hd:D⊆P ×ˢ P) (hs:s∈usable P F S₀ D):
  s∈D∧Single F S₀ s∧value F 0.5 S₀ s≤ cutoff S₀∧
  s∈P.offDiag∧LineCap P (8*lineLimit P.card) s:= by
 obtain ⟨hx,hn⟩:= mem_sdiff.mp hs
 obtain ⟨hx,hv⟩:= a2.mp hx
 obtain ⟨hx,ht⟩:= a2.mp hx
 obtain ⟨ha,hb⟩:= a5.mp (hd hx)
 have he:s∈P.offDiag:= a21.mpr ⟨ha,hb,fun he =>
  hn (a42 _ (mem_diag.mpr ⟨ha,he⟩))⟩
 exact ⟨hx,ht,le_of_not_gt hv,he,by
  by_contra hg
  exact hn (a29 _ (a2.mpr ⟨he,hg⟩))⟩
lemma weight_off (hd:D⊆P ×ˢ P):usable P F S₀ D⊆P.offDiag:=
 fun _ hs => (z313 hd hs).2.2.2.1
set_option maxHeartbeats 1600000 in
lemma z312 (hd:D⊆P ×ˢ P):
  ∑ s∈D,value F 0.5 S₀ s≤(∑ s∈usable P F S₀ D,value F 0.5 S₀ s)+
   (∑ s∈P ×ˢ P with ¬Single F S₀ s,value F 0.5 S₀ s)+
   (∑ s∈P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s,value F 0.5 S₀ s)+
   ((Classes.lineBad P (lineLimit P.card)).card:ℝ)*cutoff S₀:= by
 let v:= value F 0.5 S₀
 let A:= D.filter (Single F S₀)
 let B:= A.filter fun s => ¬cutoff S₀ < v s
 let E:= Classes.lineBad P (lineLimit P.card)
 have hv (s:Segment):0≤ v s:= val_nonneg _ (by norm_num) _ _
 have h₁:= a18 D (Single F S₀) v
 have h₂:= a18 A (fun s => cutoff S₀ < v s) v
 have h₃:= sum_sdiff (f:=v) (inter_subset_left (s₁:=B) (s₂:=E))
 rw [show B \ (B ∩ E)=B \ E by ext; simp] at h₃
 have h₄:∑ s∈B ∩ E,v s≤(E.card:ℝ)*cutoff S₀:= by
  calc
   _≤∑ _∈B ∩ E,cutoff S₀:= a6 fun _ h =>
     le_of_not_gt (a2.mp (mem_inter.mp h).1).2
   _≤ _:= by
     rw [a30,nsmul_eq_mul]
     exact a0 (a70.mpr (a10 inter_subset_right))
      (exp_pos _).le
 have h₅:= a7 (f:=v)
  (filter_subset_filter (fun s => ¬Single F S₀ s) hd) (fun s _ _ => hv s)
 have h₆:= a7 (f:=v)
  (filter_subset_filter (fun s => cutoff S₀ < v s) ((a13 (Single F S₀) D).trans hd))
   (fun s _ _ => hv s)
 change ∑ s∈D,v s≤(∑ s∈B \ E,v s)+_+_+_
 simp only [B,E,A,v] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
 linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {t:ℂ} {s:Segment} {C K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
lemma test_range (F:StableField) (P:Finset ℂ) (θ:ℝ):
  Range (tests P F θ) (L P.card) (exp (1000*θ)):= swap_range _ _ _
lemma test_high (h:Abundant P F θ):High (exp (3*θ)) (exp (1000*θ)):=
 le_trans h.scale.high (a4.mpr (by linarith [h.at_least]))
lemma test_size (ctx:Conditions P F θ) (h:Abundant P F θ):
  999999990000*θ≤ volume (tests P F θ):= by
 linarith [ctx.large,h.many,h.at_least]
structure LargeFamily (P:Finset ℂ) (θ:ℝ) (D:Finset Segment):Prop where
 sub:D⊆P ×ˢ P
 tiled:Local.Tiled D (big 200 θ)
 area:exp (-(1000000*θ))*P.card^2≤ D.card
set_option maxHeartbeats 1600000 in
lemma z89:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→ Abundant P F t→
   big 200 t*exp (-exp (1000*t)/3)+exp (-exp (1000*t)/2)+
     2*exp (-0.000015*volume (tests P F t))+201*exp (3-0.012*W P.card)≤
   0.4*exp (-(1000000*t)):= by
 have hb:∀ᶠ t:ℝ in atTop,3*(exp (200*t)+2000000*t)≤ exp (1000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hb,eventually_ge_atTop 1] with t hb ht P F ctx h
 have he:big 200 t*exp (-exp (1000*t)/3)≤ exp (-(2000000*t)):= by
  rw [big,← exp_add,a4]
  linarith
 have he':exp (-exp (1000*t)/2)≤ exp (-(2000000*t)):=
  a4.mpr (by linarith [exp_pos (200*t)])
 have hl:exp (-0.000015*volume (tests P F t))≤ exp (-(2000000*t)):=
  a4.mpr (by linarith [test_size ctx h])
 have hl':exp (3-0.012*W P.card)≤ exp (-(2000000*t)):=
  a4.mpr (by linarith [ctx.large])
 have hm:205*exp (-(2000000*t))≤0.4*exp (-(1000000*t)):= by
  rw [show -(1000000*t)=1000000*t+ -(2000000*t) by ring,exp_add,← a19]
  exact a0 (by linarith [a3 (1000000*t)]) (exp_pos _).le
 linarith
set_option maxHeartbeats 1600000 in
lemma z320 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→
   model 0.5 (tests P F t)*(exp (-(1000000*t))*P.card^2) / 2≤
     ∑ s∈usable P F (tests P F t) D,value F 0.5 (tests P F t) s:= by
 filter_upwards [z89,abundant] with t he ha P F D ctx hd
 have h:= ha ctx
 have h₁:= z85 ctx.room h.scale.ample (test_high h) (test_range F P t) (z291 _ _ _)
 have h₂:= tilt_loss ctx.room h.scale.ample (test_high h) (test_range F P t)
 have h₃:= line_loss ctx (by linarith [ctx.large,h.at_least]) h.upper
 have h₄:= (z304 ctx.room h.scale.ample (test_high h) (test_range F P t)
  (by norm_num:(0:ℝ)≤0.5) (by norm_num) hd.tiled hd.sub).lower
 have h₅:= z312 (F:=F) (S₀:=tests P F t) hd.sub
 have hp:= model_pos 0.5 (tests P F t)
 linarith only [h₁,h₂,h₃,h₄,h₅,
  a1 hd.area hp.le,
  a1 (he ctx h) (by positivity:
   0≤ model 0.5 (tests P F t)*P.card^2),
  show 0≤ model 0.5 (tests P F t)*exp (-(1000000*t))*P.card^2 by positivity]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {s:Segment} {c:z0} {C K:ℝ} {F:StableField}
variable {w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
lemma z321 (hd:D⊆P.offDiag) (w:Segment→ℝ):
  (∑ s∈D,w s)^2≤ distinctDistances P*
   ∑ c∈z57 D lengthOf,w c.1*w c.2:= by
 have h:∀ s∈D,lengthOf s∈distanceSet P:=
  fun _ hs => a8 lengthOf (hd hs)
 have h':∀ c∈z57 D lengthOf,lengthOf c.1∈distanceSet P:=
  fun c hc => h _ (z160.mp hc).1
 have he:= sum_mul_sq_le_sq_mul_sq (distanceSet P) (fun _ => (1:ℝ))
  (fun t => ∑ s∈D with lengthOf s=t,w s)
 simp only [one_mul,one_pow,a30,nsmul_eq_mul,mul_one,a14 h] at he
 refine he.trans (le_of_eq ?_)
 rw [← a14 (g:=fun c:z0 => lengthOf c.1) h' (fun c:z0 => w c.1*w c.2)]
 congr 1
 apply a15 rfl
 intro t _
 rw [z60,sum_product,sq,sum_mul_sum]
def family (P:Finset ℂ) (F:StableField) (S₀:Finset (Place F.K)) (D:Finset Segment):=
 z57 (usable P F S₀ D) lengthOf
lemma family_all (hd:D⊆P ×ˢ P):family P F S₀ D⊆Motion.all P:=
 z61 (weight_off hd) _
def amount (F:StableField) (S₀:Finset (Place F.K)) (c:z0):=
 value F 0.5 S₀ c.1*value F 0.5 S₀ c.2
lemma z18 (F:StableField) (S₀:Finset (Place F.K)) (c:z0):
  0≤ amount F S₀ c:=
 a12 (val_nonneg _ (by norm_num) _ _) (val_nonneg _ (by norm_num) _ _)
lemma z250 (ctx:Conditions P F θ) (h:Abundant P F θ):
  model 1.5 (tests P F θ)*L P.card*exp (-(3000000*θ))≤
   (model 0.5 (tests P F θ)*exp (-(1000000*θ)))^2*√(L P.card) / 4:= by
 rw [← sqrt_W ctx.Lpos,← exp_W ctx.Lpos,model,model,le_div_iff₀ (by norm_num)]
 refine (a1 (by linarith [a3 4]:(4:ℝ)≤ exp 4)
  (by positivity)).trans ?_
 simp only [← exp_add,← a20,a4]
 push_cast
 linarith [h.many,h.at_least]
set_option maxHeartbeats 1600000 in
lemma z87 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→
   model 1.5 (tests P F t)*L P.card*exp (-(3000000*t))*P.card^3≤
     ∑ c∈family P F (tests P F t) D,amount F (tests P F t) c:= by
 filter_upwards [z320,abundant] with t hw ha P F D ctx hd
 let S₀:= tests P F t
 have hh:= (a9 (by have:= model_pos 0.5 S₀; unfold model; positivity)
  (hw ctx hd) 2).trans (z321 (weight_off hd.sub) (value F 0.5 S₀))
 have hn:0≤∑ c∈family P F S₀ D,amount F S₀ c:=
  a51 fun _ _ => z18 ..
 refine (a0 (z250 ctx (ha ctx)) (by positivity)).trans ?_
 apply a23 _ ctx.npos
 unfold amount family at hn ⊢
 simp only [S₀] at hh hn
 linarith only [a0 hh (sqrt_nonneg (L P.card)),
  a0 ctx.count hn]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {x p:ℂ} {c:z0} {H K:ℝ} {F:StableField}
variable {u v w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
lemma clear_frac (hx:x∈F.K):
  ∃ v w:𝓞 F.K,v≠0∧F.evalC w=x*F.evalC v:= by
 obtain ⟨w,v,hv,he⟩:= IsFractionRing.div_surjective (𝓞 F.K) (pick F x)
 have hn:= nonZeroDivisors.ne_zero hv
 refine ⟨v,w,hn,(div_eq_iff (eval_ne hn)).mp ?_⟩
 exact (congrArg F.K.subtype he).trans (pick_spec hx)
lemma step_conj (hx:x∈F.K) (hn:x≠0) (p:Place F.K):
  step F (conj x) p=step F x (F.mirror.act p):= by
 obtain ⟨v,w,hv,he⟩:= clear_frac hx
 have hw:w≠0:= fun h => a32 hn (eval_ne hv) (by rw [← he,h,map_zero])
 have hf:F.evalC (F.flip w)=conj x*F.evalC (F.flip v):= by
  rw [F.eval_flip,F.eval_flip,he,map_mul]
 rw [step_eq (F.stable x hx) ((map_ne_zero _).mpr hn) (flip_ne hv) hf,
  step_eq hx hn hv he,ord_flip hw,ord_flip hv]
def z236 (F:StableField) (o:Bool) (p:Place F.K):= if o then F.mirror.act p else p
lemma z237 (F:StableField) (o:Bool):
  Function.Involutive (z236 F o):= by
 intro p
 cases o
 ·rfl
 exact F.mirror.inv _
lemma twist_mem (hx:x∈F.K) (o:Bool):twist o x∈F.K:= by
 cases o
 ·exact hx
 exact F.stable _ hx
lemma twist_ne (hx:x≠0) (o:Bool):twist o x≠0:= by
 cases o
 ·exact hx
 exact (map_ne_zero (starRingEnd ℂ)).mpr hx
lemma step_twist (hx:x∈F.K) (hn:x≠0) (o:Bool) (p:Place F.K):
  step F (twist o x) p=step F x (z236 F o p):= by
 cases o
 ·rfl
 exact step_conj hx hn p
lemma move_mem (rm:Room P F H) (hc:c∈All P) (o:Bool):(move o c).u∈F.K:= by
 obtain ⟨h,h',_⟩:= z160.mp hc
 have he:(move o c).u=vec c.2 / twist o (vec c.1):=
  (eq_div_iff (twist_ne (z314 h) o)).mpr (send_vec o hc).symm
 rw [he]
 exact F.K.div_mem (vec_in rm (off_sub _ h')) (twist_mem (vec_in rm (off_sub _ h)) _)
lemma step_move (rm:Room P F H) (hc:c∈All P) (o:Bool) (p:Place F.K):
  step F (move o c).u p=step F (vec c.2) p - step F (vec c.1) (z236 F o p):= by
 have h:= (z160.mp hc).1
 have hn:= z314 h
 have hm:= vec_in rm (off_sub _ h)
 rw [send_vec o hc,step_mul (move_mem rm hc o) (twist_mem hm o) (nz_of_unit (unit_move o hc))
  (twist_ne hn o),step_twist hm hn,add_sub_cancel_right]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p:ℂ} {s:Segment} {c:z0} {H Y K:ℝ} {k:ℕ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u:ℂ} {h:ℝ} {i j l:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
def debt (F:StableField) (u:ℂ) (p:Place F.K):ℕ:=
 if step F u p < 0 then 1 else 0
def score (F:StableField) (s:Segment) (p:Place F.K):ℕ:=
 if Hit F s p then 1 else 0
def marked (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):=
 S₀.filter fun p => step F u p < 0
def Zed (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):=
 (0.25:ℝ)^(marked F S₀ u).card
lemma zed_pos (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):
  0 < Zed F S₀ u:= by unfold Zed; positivity
lemma zed_le (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):
  Zed F S₀ u≤1:= pow_le_one₀ (by norm_num) (by norm_num)
lemma z238 {M:Type} [AddCommMonoid M] (hp:Paired F S₀) (o:Bool)
  (f:Place F.K→ M):∑ p∈S₀,f (z236 F o p)=∑ p∈S₀,f p:= by
 have hm:∀ p∈S₀,z236 F o p∈S₀:= by
  intro p h
  cases o
  ·exact h
  exact hp.stable _ h
 exact sum_bij' (fun p _ => z236 F o p) (fun p _ => z236 F o p) hm hm
  (fun p _ => z237 ..) (fun p _ => z237 ..) (fun p _ => rfl)
lemma z34 (hp:Paired F S₀) (o:Bool) (u:ℂ):
  (marked F S₀ u).card=∑ p∈S₀,debt F u (z236 F o p):= by
 rw [z238 hp,marked,card_filter]
 rfl
lemma score_step (hn:vec s≠0) (p:Place F.K):
  score F s p=if 1≤ step F (vec s) p then 1 else 0:= by
 simp [score,Hit,hn]
lemma z253 {i j k l:ℤ} (hi:0≤ i) (hj:0≤ j) (hk:0≤ k) (hl:0≤ l)
  (he:i+j=k+l) (hs:¬(1≤ i∧1≤ j)) (ht:¬(1≤ k∧1≤ l)):
  ((if 1≤ i then 1 else 0):ℕ) =
   (if k-i < 0 then 1 else 0)+(if l-i < 0 then 1 else 0)∧
  ((if 1≤ l then 1 else 0):ℕ) =
   (if k-i < 0 then 1 else 0)+(if k-j < 0 then 1 else 0):= by
 split_ifs <;> omega
set_option maxHeartbeats 1600000 in
lemma score_pair (rm:Room P F H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hf:Nonreal F) (hc:c∈All P) (hs:Single F S₀ c.1) (ht:Single F S₀ c.2)
  (hp:p₀∈S₀):
  score F c.1 p₀ =
   debt F (move false c).u p₀+debt F (move true c).u (F.mirror.act p₀)∧
  score F c.2 (F.mirror.act p₀) =
   debt F (move false c).u p₀+debt F (move true c).u p₀:= by
 obtain ⟨h₁,h₂,_⟩:= z160.mp hc
 have h:= (hr p₀ hp).1
 have h':Y < log (primeSize (F.mirror.act p₀)):= by rwa [F.mirror.size]
 have h₃:= z314 h₁
 have h₄:= z314 h₂
 have ha:= hs _ hp
 have hb:= ht _ hp
 simp only [Double,Hit,h₃,h₄,false_or] at ha hb
 simp only [score_step h₃,score_step h₄,debt,step_move rm hc,z236,Bool.false_eq_true,
  if_false,if_true,F.mirror.inv _]
 exact z253 (z276 rm hy (off_sub _ h₁) h₃ h)
  (z276 rm hy (off_sub _ h₁) h₃ h')
  (z276 rm hy (off_sub _ h₂) h₄ h)
  (z276 rm hy (off_sub _ h₂) h₄ h') (by_length rm hf hc _) ha hb
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {p:ℂ} {s:Segment} {c:z0} {H Y K:ℝ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
lemma z41 (rm:Room P F H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hf:Nonreal F) (hc:c∈All P) (hs:Single F S₀ c.1) (ht:Single F S₀ c.2)
  (hp:p₀∈S₀) (o:Bool):
  score F c.1 p₀ =
   debt F (move o c).u (z236 F o p₀)+debt F (move (!o) c).u (z236 F (!o) p₀):= by
 have he:= (score_pair rm hy hr hf hc hs ht hp).1
 cases o
 ·exact he
 rw [add_comm]; exact he
lemma count_hits (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):
  (hitList F S₀ s).card=∑ p∈S₀,score F s p:= card_filter _ _
set_option maxHeartbeats 1600000 in
lemma allocation (rm:Room P F H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hp:Paired F S₀) (hf:Nonreal F) (hc:c∈All P)
  (hs:Single F S₀ c.1) (ht:Single F S₀ c.2) (o:Bool):
  amount F S₀ c=Zed F S₀ (move o c).u*Zed F S₀ (move (!o) c).u:= by
 have h₁:(hitList F S₀ c.1).card =
   (marked F S₀ (move false c).u).card+(marked F S₀ (move true c).u).card:= by
  rw [count_hits,z34 hp false,z34 hp true (move true c).u,← a28]
  exact a15 rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).1
 have h₂:(hitList F S₀ c.2).card =
   (marked F S₀ (move false c).u).card+(marked F S₀ (move true c).u).card:= by
  rw [count_hits,← z238 hp true,z34 hp false,
   z34 hp false (move true c).u,← a28]
  exact a15 rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).2
 rw [amount,value_eq,value_eq,h₁,h₂,← mul_pow,show (1-0.5:ℝ)*(1-0.5)=0.25 by norm_num,pow_add]
 cases o
 ·rfl
 rw [mul_comm]
 rfl
lemma unpaid (rm:Room P F H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hp:Paired F S₀) (hf:Nonreal F) (hc:c∈All P)
  (hs:Single F S₀ c.1) (ht:Single F S₀ c.2) (o:Bool)
  (hb:T₀⊆S₀) (hm:∀ p∈T₀,step F (move o c).u (z236 F o p)=0):
  Zed F S₀ (move (!o) c).u≤ value F 0.75 T₀ c.1:= by
 rw [Zed,value_eq,show (1:ℝ)-0.75=0.25 by norm_num]
 apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
 rw [count_hits,z34 hp (!o)]
 refine (a6 (s:=T₀) (g:=fun p => debt F (move (!o) c).u (z236 F (!o) p))
  ?_).trans (a7 hb fun _ _ _ => Nat.zero_le _)
 intro p h
 rw [z41 rm hy hr hf hc hs ht (hb h) o]
 have he:debt F (move o c).u (z236 F o p)=0:= by
  rw [debt,hm _ h,if_neg (lt_irrefl _)]
 rw [he,zero_add]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {x p:ℂ} {c:z0} {H R K:ℝ} {F:StableField}
variable {u v:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
structure Angle (F:StableField) (u:ℂ):Prop where
 field:u∈F.K
 unit:‖u‖=1
 nonreal:Nonreal F
lemma z19 (rm:Room P F H) (hf:Nonreal F) (hc:c∈All P) (o:Bool):
  Angle F (move o c).u:= ⟨move_mem rm hc o,unit_move o hc,hf⟩
lemma Angle.ne (hu:Angle F u):u≠0:= nz_of_unit hu.unit
lemma Angle.rev (hu:Angle F u) (p:Place F.K):
  step F u (F.mirror.act p)=-step F u p:= z243 hu.nonreal hu.field hu.unit p
lemma Angle.z73 (hu:Angle F u):
  ∃ B:NZ F.K,∀ p,ord p B.val=(-step F u p).toNat:= by
 obtain ⟨_,B,_,_,_,hb,he⟩:= z181 hu.nonreal (F.stable u hu.field)
  ((Complex.norm_conj _).trans hu.unit)
 refine ⟨⟨B,a22.mpr hb⟩,fun p => ?_⟩
 rw [he,plus,step_conj hu.field hu.ne,hu.rev]
def denom (F:StableField) (u:ℂ):NZ F.K:=
 if hu:Angle F u then hu.z73.choose else 1
lemma Angle.denom_ord (hu:Angle F u) (p:Place F.K):
  ord p (denom F u).val=(-step F u p).toNat:= by
 rw [denom,dif_pos hu]
 exact hu.z73.choose_spec _
lemma Angle.order (hu:Angle F u) (p:Place F.K):
  step F u p=(ord (F.mirror.act p) (denom F u).val:ℤ) - ord p (denom F u).val:= by
 rw [hu.denom_ord,hu.denom_ord,hu.rev]
 omega
lemma Angle.rates (hu:Angle F u) (hv:Angle F v) (he:denom F u=denom F v):
  z9.rates F u=z9.rates F v:= by
 funext p
 apply (step_iff hu.field hv.field hu.ne hv.ne).mp
 rw [hu.order,hv.order,he]
lemma z132 (hx:x∈F.K) (hn:x≠0) (hp:∀ p,0≤ step F x p):
  x∈integral F:= by
 have he (p:Place F.K):z9.rates F x p≤1:= by
  rw [← WithZero.exp_zero,← WithZero.log_le_iff_le_exp (rates_ne hx hn p)]
  exact neg_nonneg.mp (hp p)
 obtain ⟨v,hv⟩:= IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  (R:=𝓞 F.K) F.K (pick F x) he
 exact ⟨v,(congrArg F.K.subtype hv).trans (pick_spec hx)⟩
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {g:Motion} {H K:ℝ} {F:StableField}
variable {u w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
def growthAt (F:StableField) (u:ℂ) (σ:F.K→+*ℂ):= max 0 (logs F u σ)
def expansion (F:StableField) (u:ℂ):= ∑ σ,growthAt F u σ
lemma z97 (F:StableField) (u:ℂ):0≤ expansion F u:=
 a51 (fun _ _ => le_max_left ..)
lemma log_bound (F:StableField) (u:ℂ) (σ:F.K→+*ℂ):
  logs F u σ≤ expansion F u:=
 (le_max_right _ _).trans (single_le_sum (f:=growthAt F u)
  (fun _ _ => le_max_left ..) (mem_univ σ))
lemma pick_conj (hu:u∈F.K):pick F (conj u)=F.conjHom (pick F u):= by
 apply Subtype.ext
 rw [pick_spec (F.stable u hu)]
 change _=conj (pick F u:ℂ)
 rw [pick_spec hu]
lemma Angle.logs_le (hu:Angle F u) (σ:F.K→+*ℂ):
  |logs F u σ|≤ expansion F u:= by
 have hc:= z153 hu.field (F.stable u hu.field) hu.ne ((map_ne_zero _).mpr hu.ne) σ
 have he:logs F (conj u) σ=logs F u (σ.comp F.conjHom):= by
  rw [logs,pick_conj hu.field]; rfl
 have h:logs F 1 σ=0:= by
  have h₁:pick F 1=1:= Subtype.ext (pick_spec (one_mem F.K))
  rw [logs,h₁,map_one,norm_one,log_one]
 rw [z170 hu.unit,h,he] at hc
 exact abs_le.mpr ⟨by linarith [log_bound F u (σ.comp F.conjHom)],log_bound ..⟩
def charge (F:StableField) (u:ℂ):= expansion F u+logN (denom F u).val
lemma z279 (f:InfinitePlace L₀→ℝ):
  ∑ σ:L₀→+*ℂ,f (InfinitePlace.mk σ) =
   ∑ w:InfinitePlace L₀,(w.mult:ℝ)*f w:= by
 rw [← a14 (g:=InfinitePlace.mk)
  (fun σ (_:σ∈(univ:Finset (L₀→+*ℂ))) => mem_univ (InfinitePlace.mk σ))]
 refine a15 rfl fun w _ => ?_
 calc
  _=∑ _σ:L₀→+*ℂ with InfinitePlace.mk _σ=w,f w:=
   a15 rfl fun σ hσ => congrArg f (a2.mp hσ).2
  _=_:= by rw [a30,nsmul_eq_mul,InfinitePlace.card_filter_mk_eq]
def slope (F:StableField) (H:ℝ) (u:ℂ):= (3*H - charge F u) / F.degree
lemma slope_eq (F:StableField) (H:ℝ) (u:ℂ):
  (F.degree:ℝ)*slope F H u=3*H - charge F u:=
 mul_div_cancel₀ _ (by linarith [dim_one F])
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {x y p:ℂ} {s:Segment} {H J K:ℝ} {F:StableField}
variable {u v w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {v₀:𝓞 F.K}
namespace Wide
open z6 z7
variable {I J:Ideal (𝓞 F.K)}
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
def setting (F:StableField) (H:ℝ) (u:ℂ) (v:𝓞 F.K) (w:InfinitePlace F.K):=
 log (w (v:F.K))+growthAt F u w.embedding+slope F H u
lemma setting_eq (F:StableField) (H:ℝ) (u:ℂ) (v:𝓞 F.K) (σ:F.K→+*ℂ):
  setting F H u v (InfinitePlace.mk σ)=ell σ v+growthAt F u σ+slope F H u:= by
 simp only [setting,growthAt,logs,InfinitePlace.norm_embedding_eq]
 rfl
lemma z257 (hv:v₀≠0) (H:ℝ) (u:ℂ):
  ∑ w:InfinitePlace F.K,(w.mult:ℝ)*setting F H u v₀ w =
   logN (principal v₀) - logN (denom F u).val+3*H:= by
 rw [← z279]
 simp only [setting_eq,a28,ell_sum hv,a30,a55,
  Embeddings.card,nsmul_eq_mul]
 change _+expansion F u+(F.degree:ℝ)*slope F H u=_
 rw [slope_eq,charge]
 ring
structure Balanced (F:StableField) (H:ℝ) (u α:ℂ):Prop where
 field:α∈F.K
 ne:α≠0
 logs:∀ σ,z9.logs F α σ≤ growthAt F u σ+slope F H u
 places:∃ B:NZ F.K,logN B.val≤3*H∧
  ∀ p,step F α p+ord p (denom F u).val=(ord p B.val:ℤ)
set_option maxHeartbeats 1600000 in
lemma z24 (rm:Room P F H) (u:ℂ):∃ α:ℂ,Balanced F H u α:= by
 let I:= (denom F u).val
 have hi:= nz (denom F u)
 let v:𝓞 F.K:= (Ideal.absNorm I:𝓞 F.K)
 have hv:v≠0:= Nat.cast_ne_zero.mpr (fun h => hi (Ideal.absNorm_eq_zero_iff.mp h))
 obtain ⟨J,hj⟩:= Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem I)
 change principal v=(denom F u).val*J at hj
 have hj':J≠0:= fun h => Lattice.z213.mpr hv (by rw [hj,h,mul_zero])
 have h₁:logN (principal v)=logN (denom F u).val+logN J:= by
  rw [hj,logN_mul hi hj']
 have h₂:logN J+delta F.K/2+2*deg F.K≤
   ∑ w:InfinitePlace F.K,(w.mult:ℝ)*setting F H u v w:= by
  rw [z257 hv,h₁]
  have hd:deg F.K≤ H:= rm.dim
  linarith [rm.disc,rm.min]
 obtain ⟨y,hy,hy',he⟩:= z269 hj' _ h₂
 have h₃ (σ:F.K→+*ℂ):ell σ y≤ ell σ v+growthAt F u σ+slope F H u:= by
  rw [← setting_eq]
  exact (a27 (ell_pos _ hy')).mpr (he (InfinitePlace.mk σ))
 let α:= F.evalC y / F.evalC v
 have ha:α∈F.K:= F.K.div_mem (y:F.K).property (v:F.K).property
 have hn:α≠0:= div_ne_zero (eval_ne hy') (eval_ne hv)
 have h₄:F.evalC y=α*F.evalC v:= (a56 _ (eval_ne hv)).symm
 refine ⟨α,ha,hn,fun σ => ?_,?_⟩
 ·have h:= z153 ha (show F.evalC v∈F.K from (v:F.K).property) hn (eval_ne hv) σ
  have hp (x:𝓞 F.K):z9.logs F (F.evalC x) σ=ell σ x:= by
   rw [logs,show pick F (F.evalC x)=(x:F.K) from pick_coe _]
   rfl
  rw [← h₄,hp,hp] at h
  linarith [h₃ σ]
 obtain ⟨B,hb⟩:= Ideal.dvd_span_singleton.mpr hy
 change principal y=J*B at hb
 have hb':B≠0:= fun h => Lattice.z213.mpr hy' (by rw [hb,h,mul_zero])
 refine ⟨⟨B,a22.mpr hb'⟩,?_,fun p => ?_⟩
 ·have hg:= a6 (s:=univ) (fun σ _ => h₃ σ)
  simp only [a28,ell_sum hv,ell_sum hy',a30,a55,
   Embeddings.card,nsmul_eq_mul] at hg
  change logN (principal y)≤ logN (principal v)+expansion F u+
   (F.degree:ℝ)*slope F H u at hg
  rw [hb,logN_mul hj' hb',slope_eq,charge] at hg
  change logN B≤ _
  linarith
 rw [step_eq ha hn hv h₄,hj,hb,ord_mul _ hi hj',ord_mul _ hj' hb']
 change _=(ord p B:ℤ)
 omega
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {g:Motion} {x p z:ℂ} {H K:ℝ} {m r:ℕ} {F:StableField}
variable {u v:ℂ} {a b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
lemma Balanced.clear (ha:Balanced F H u r₀) (hu:Angle F u)
  (hx:x∈integral F) (hy:u*x∈integral F):r₀*x∈integral F:= by
 by_cases hn:x=0
 ·rw [hn,mul_zero]; exact AddSubgroup.zero_mem _
 have hm:x∈F.K:= by
  obtain ⟨v,rfl⟩:= hx
  exact (v:F.K).property
 apply z132 (F.K.mul_mem ha.field hm) (a32 ha.ne hn)
 obtain ⟨B,_,hp⟩:= ha.places
 intro p
 rw [step_mul ha.field hm ha.ne hn]
 have h:= step_ge hy (a32 hu.ne hn) p
 rw [step_mul hu.field hm hu.ne hn] at h
 have h':= hp p
 rw [hu.denom_ord] at h'
 have:= step_ge hx hn p
 omega
lemma Balanced.unramified (ha:Balanced F H u r₀) (hu:Angle F u)
  (hp:3*H < log (primeSize p₀)) (hi:step F u p₀=0):step F r₀ p₀=0:= by
 obtain ⟨B,hb,he⟩:= ha.places
 have hh:= he p₀
 rw [hu.denom_ord,hi] at hh
 have h:ord p₀ B.val=0:= by
  by_contra! ht
  have h₁:(1:ℝ)≤ ord p₀ B.val:= by exact_mod_cast (Nat.pos_of_ne_zero ht)
  have h₂:= ord_log_le B p₀
  change _≤ logN B.val at h₂
  have h₃:0≤ log (primeSize p₀):= by linarith [z152 (nz B)]
  exact hp.not_ge ((a50 h₃ h₁).trans (h₂.trans hb))
 omega
lemma z297 (hx:x∈integral F):IsIntegral ℤ x:= by
 obtain ⟨v,rfl⟩:= hx
 exact IsIntegral.map F.K.subtype.toIntAlgHom v.property
lemma z134 (hx:x∈integral F) (o:Bool):twist o x∈integral F:= by
 cases o
 ·exact hx
 obtain ⟨v,rfl⟩:= hx
 exact ⟨_,F.eval_flip v⟩
lemma z133 (hx:x∈integral F) (m:ℕ):(m:ℂ)*x∈integral F:= by
 obtain ⟨v,rfl⟩:= hx
 exact ⟨(m:𝓞 F.K)*v,by rw [map_mul,map_natCast]⟩
def recenter (o:Bool) (r z x:ℂ):= r*twist o (x-z)
lemma z230 (o:Bool) (hr:r₀≠0) (z:ℂ):
  Function.Injective (recenter o r₀ z):=
 fun _ _ he => sub_left_inj.mp ((twist_iso o).injective (a59 hr he))
set_option maxHeartbeats 1600000 in
lemma z229 (rm:Room P F H) (ha:Balanced F H g.u r₀)
  (hu:Angle F g.u) (hz:z∈dom o P g) (hx:x∈dom o P g):
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (4*H)∧IsIntegral ℤ ((m:ℂ)*recenter o r₀ z x):= by
 obtain ⟨h₁,h₂⟩:= a2.mp hz
 obtain ⟨h₃,h₄⟩:= a2.mp hx
 have hs:(z,x)∈P ×ˢ P:= a5.mpr ⟨h₁,h₃⟩
 have ht:(send o g z,send o g x)∈P ×ˢ P:= a5.mpr ⟨h₂,h₄⟩
 let a:= rm.common (z,x)
 let b:= rm.common (send o g z,send o g x)
 refine ⟨a*b,Nat.mul_pos (rm.common_pos hs) (rm.common_pos ht),?_,?_⟩
 ·rw [a72,show 4*H=2*H+2*H by ring,exp_add]
  exact a25 (rm.common_le hs) (rm.common_le ht) (by positivity) (by positivity)
 have ha':twist o ((a:ℂ)*(x-z))∈integral F:=
  z134 (whole_in (whole_vec rm hs)) _
 have hb':(b:ℂ)*(send o g x-send o g z)∈integral F:= whole_in (whole_vec rm ht)
 rw [twist_prod,show twist o (a:ℂ)=a by cases o <;> simp [twist]] at ha'
 rw [send_sub] at hb'
 rw [recenter,a72,mul_left_comm]
 apply z297
 apply ha.clear hu
 ·convert z133 ha' b using 1
  ring
 convert z133 hb' a using 1
 ring
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {x y z:ℂ} {s:Segment} {H R X K:ℝ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
lemma cap_twist (h:Capped F x R) (o:Bool):Capped F (twist o x) R:= by
 cases o
 ·exact h
 change Capped F (conj x) R
 refine ⟨pick F _,pick_spec (F.stable x h.mem),fun σ => ?_⟩
 rw [pick_conj h.mem]
 exact picked h (σ.comp F.conjHom)
set_option maxHeartbeats 1600000 in
lemma Balanced.cap (ha:Balanced F H u r₀) (hu:Angle F u)
  (hx:Capped F x (exp X)) (hy:Capped F (u*x) (exp X)):
  Capped F (r₀*x) (exp (X+slope F H u)):= by
 by_cases hn:x=0
 ·rw [hn,mul_zero]
  exact ⟨0,rfl,by simp [(exp_pos _).le]⟩
 have hm:= hx.mem
 refine ⟨pick F _,pick_spec (F.K.mul_mem ha.field hm),fun σ => ?_⟩
 have hlog {y:ℂ} (he:Capped F y (exp X)) (hn:y≠0):z9.logs F y σ≤ X:=
  (a27 (norm_pos_iff.mpr ((map_ne_zero _).mpr (pick_ne he.mem hn)))).mpr
   (picked he σ)
 have h₁:= hlog hx hn
 have h₂:= hlog hy (a32 hu.ne hn)
 rw [z153 hu.field hm hu.ne hn] at h₂
 have h₃:= ha.logs σ
 unfold growthAt at h₃
 apply (a27 (norm_pos_iff.mpr ((map_ne_zero _).mpr
  (pick_ne (F.K.mul_mem ha.field hm) (a32 ha.ne hn))))).mp
 change z9.logs F (r₀*x) σ≤ _
 rw [z153 ha.field hm ha.ne hn]
 rcases le_total 0 (z9.logs F u σ) with h|h
 ·rw [max_eq_right h] at h₃; linarith
 rw [max_eq_left h] at h₃; linarith
def z150 (F:StableField) (P:Finset ℂ) (H:ℝ) (u:ℂ):=
 radius F (5*H) (L P.card - charge F u)
set_option maxHeartbeats 1600000 in
lemma z228 (rm:Room P F H) (ha:Balanced F H g.u r₀)
  (hu:Angle F g.u) (hz:z∈dom o P g) (hx:x∈dom o P g):
  Capped F (recenter o r₀ z x) (z150 F P H g.u):= by
 have h (s:Segment) (hs:s∈P ×ˢ P):
   Capped F (vec s) (exp (2*H+stretch F (L P.card))):= by
  refine (vec_bound rm hs).mono ?_
  rw [radius,show 2*H+stretch F (L P.card)=H+(H+stretch F (L P.card)) by ring,
   exp_add H (H+_)]
  exact a0 (by linarith [rm.min,a3 H]) (exp_pos _).le
 have h₁:= h (z,x) (a5.mpr ⟨(a2.mp hz).1,(a2.mp hx).1⟩)
 have h₂:= h (send o g z,send o g x) (a5.mpr
  ⟨(a2.mp hz).2,(a2.mp hx).2⟩)
 change Capped F (send o g x-send o g z) _ at h₂
 rw [send_sub] at h₂
 refine (ha.cap hu (cap_twist h₁ _) h₂).mono ?_
 rw [z150,radius,a4]
 apply a23 _ (by linarith [dim_one F]:0 < (F.degree:ℝ))
 have h₃:= slope_eq F H g.u
 nlinarith [rm.min,dim_one F,z277 F (L P.card),z277 F (L P.card - charge F g.u)]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U A B:Finset ℂ} {g:Motion} {x y z:ℂ} {H:ℝ} {m:ℕ} {F:StableField}
variable {u:ℂ} {b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
structure DomainBox (F:StableField) (P:Finset ℂ) (H:ℝ) (u:ℂ) (U:Finset ℂ):Prop where
 clear:∀ x∈U,∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (4*H)∧IsIntegral ℤ ((m:ℂ)*x)
 cap:∀ x∈U,Capped F x (z150 F P H u)
 size:2≤ U.card
lemma z227 (rm:Room P F H) (ha:Balanced F H g.u r₀) (hu:Angle F g.u)
  (hz:z∈dom o P g) (hf:2≤ Spin.freq o P g):
  DomainBox F P H g.u ((dom o P g).image (recenter o r₀ z)):= by
 constructor
 ·intro x hx
  obtain ⟨y,hy,rfl⟩:= a11.mp hx
  exact z229 rm ha hu hz hy
 ·intro x hx
  obtain ⟨y,hy,rfl⟩:= a11.mp hx
  exact z228 rm ha hu hz hy
 rw [a17 _ (z230 _ ha.ne _)]
 exact hf
def boxWidth (F:StableField) (P:Finset ℂ) (H:ℝ) (u:ℂ):=
 exp (4*H)*z150 F P H u
lemma z28 (F:StableField) (P:Finset ℂ) (H:ℝ) (u:ℂ):
  boxWidth F P H u=exp (9*H+stretch F (L P.card - charge F u)):= by
 rw [boxWidth,z150,radius,← exp_add]
 congr 1
 ring
lemma DomainBox.to_cube (b:DomainBox F P H u U) (hx:x∈U):
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (4*H)∧(m:ℂ)*x∈cube F (boxWidth F P H u):= by
 obtain ⟨m,hm,hl,hi⟩:= b.clear _ hx
 exact ⟨m,hm,hl,mem_cube.mpr ⟨hi,((b.cap _ hx).scale _).mono
  (a0 hl (exp_pos _).le)⟩⟩
lemma DomainBox.lower (b:DomainBox F P H u U):1≤ boxWidth F P H u:= by
 obtain ⟨x,hx,hz⟩:∃ x∈U,x≠0:= by
  by_contra! h
  have hh:= card_le_one.mpr fun x hx y hy => (h x hx).trans (h y hy).symm
  have:= b.size
  omega
 obtain ⟨m,hm,_,hc⟩:= b.to_cube hx
 have h:= z36 (mem_cube.mp hc) (a32 (Nat.cast_ne_zero.mpr hm.ne') hz)
 have ha:0≤ log (sizeI (carrierI F ((m:ℂ)*x))):= z152 (nz _)
 have hb:0≤ log (boxWidth F P H u):=
  nonneg_of_mul_nonneg_right (ha.trans h) (by linarith [dim_one F]:0 < (F.degree:ℝ))
 rw [z28,log_exp] at hb
 rw [z28,a37]
 exact hb
lemma DomainBox.card (b:DomainBox F P H u U):
  (U.card:ℝ)≤ exp (4*H)*(2*boxWidth F P H u+1)^F.degree:= by
 let A:= Icc 1 ⌊exp (4*H)⌋₊
 let B:= cube F (boxWidth F P H u)
 have hs:U⊆(A ×ˢ B).image (fun z => z.2 / (z.1:ℂ)):= by
  intro x hx
  obtain ⟨m,hm,he,hv⟩:= b.to_cube hx
  exact a11.mpr ⟨(m,(m:ℂ)*x),a5.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor he⟩,hv⟩,
   mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')⟩
 refine (a70.mpr ((a10 hs).trans a53)).trans ?_
 rw [a40,a72]
 exact a25 (by simpa [A] using Nat.floor_le (exp_pos (4*H)).le)
  (cube_card F (a45.trans b.lower)) (a69 _) (exp_pos _).le
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {g:Motion} {z:ℂ} {H:ℝ} {k r:ℕ} {F:StableField}
variable {u:ℂ} {b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
def gap (F:StableField) (P:Finset ℂ) (u:ℂ) (k:ℕ):=
 max 0 (L P.card - charge F u - L k)
lemma gap_nonneg (F:StableField) (P:Finset ℂ) (u:ℂ) (k:ℕ):
  0≤ gap F P u k:= le_max_left ..
lemma DomainBox.log_bound (b:DomainBox F P H u U) (rm:Room P F H):
  L U.card≤ L P.card - charge F u+15*H^2:= by
 have hm:= rm.min
 have hh:2*boxWidth F P H u+1≤ exp (10*H+stretch F (L P.card-charge F u)):= by
  rw [show 10*H+stretch F (L P.card-charge F u) =
   H+(9*H+stretch F (L P.card-charge F u)) by ring,exp_add,← z28]
  nlinarith [b.lower,a3 H]
 apply a4.mp
 rw [exp_length (a46 (by decide:0 < 2) b.size)]
 calc
  _≤ exp H*(exp (4*H)*exp (10*H+stretch F (L P.card-charge F u))^F.degree):= by
   refine a25 (by linarith [a3 H]) (b.card.trans ?_) (by positivity) (exp_pos _).le
   have hp:= b.lower
   gcongr
  _≤ _:= by
   rw [← a20,← exp_add,← exp_add,a4]
   nlinarith [rm.dim,z277 F (L P.card-charge F u)]
lemma z82 (hf:2≤ Spin.freq o P g):(dom o P g).Nonempty:=
 card_pos.mp (a46 (by decide:0 < 2) hf)
lemma freq_log (rm:Room P F H) (hu:Angle F g.u) (hf:2≤ Spin.freq o P g):
  L (Spin.freq o P g)≤ L P.card - charge F g.u+15*H^2:= by
 obtain ⟨z,hz⟩:= z82 hf
 obtain ⟨r,ha⟩:= z24 rm g.u
 have h:= (z227 rm ha hu hz hf).log_bound rm
 rw [a17 _ (z230 _ ha.ne _)] at h
 exact h
lemma z74 (rm:Room P F H) (hh:Ample P H)
  (hu:Angle F g.u) (hf:2≤ Spin.freq o P g):
  logN (denom F g.u).val≤2*L P.card:= by
 have hl:= freq_log rm hu hf
 unfold charge at hl
 linarith [L_pos (show 1≤ Spin.freq o P g by omega),
  z97 F g.u,a16 H,(rm.span hh).covered]
lemma freq_cost (rm:Room P F H) (hu:Angle F g.u) (hf:2≤ Spin.freq o P g):
  (Spin.freq o P g:ℝ)≤ P.card*exp (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)):= by
 have hp:0 < P.card:= a46 (by decide:0 < 2)
  (hf.trans (a10 (a13 _ _)))
 have hh:L (Spin.freq o P g)≤ L P.card+
   (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)):= by
  rw [gap]
  rcases le_total (L P.card - charge F g.u - L (Spin.freq o P g)) 0 with h|h
  ·rw [max_eq_left h]; linarith [freq_log rm hu hf]
  rw [max_eq_right h]; nlinarith
 have he:= a4.mpr hh
 rw [exp_length (a46 (by decide:0 < 2) hf),exp_add,exp_length hp,a19] at he
 exact le_of_mul_le_mul_left he (by norm_num)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {g:Motion} {x z:ℂ} {s:Segment} {H K:ℝ} {m r:ℕ} {F:StableField}
variable {u:ℂ} {b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
lemma to_room (h:100≤ H) (hd:(F.degree:ℝ)≤ H) (hc:delta F.K≤ H)
  (hcap:∀ x∈U,Capped F x (radius F H (L U.card)))
  (hden:∀ x∈U,∃ m:ℕ,0 < m∧(m:ℝ)≤ exp H∧IsIntegral ℤ ((m:ℂ)*x)):
  Nonempty (Room U F H):= by
 choose! m hm he hi using hden
 exact ⟨⟨h,hd,hc,m,hm,he,hi,hcap⟩⟩
lemma DomainBox.room (b:DomainBox F P H u U) (rm:Room P F H):
  Nonempty (Room U F (5*H+gap F P u U.card)):= by
 have hm:= rm.min
 have hn:= gap_nonneg F P u U.card
 apply to_room (by linarith) (by linarith [rm.dim]) (by linarith [rm.disc])
 ·intro x hx
  apply (b.cap x hx).mono
  rw [z150,radius,radius,a4]
  apply a23 _ (by linarith [dim_one F]:0 < (F.degree:ℝ))
  have he:= a61 hn (dim_one F)
  have hf:L P.card - charge F u - L U.card≤ gap F P u U.card:= le_max_right ..
  linarith [z277 F (L P.card-charge F u),z277 F (L U.card)]
 intro x hx
 obtain ⟨m,h₁,h₂,h₃⟩:= b.clear _ hx
 exact ⟨m,h₁,h₂.trans (a4.mpr (by linarith)),h₃⟩
lemma z233 (o:Bool) (r z:ℂ) (s:Segment):
  vec (Prod.map (recenter o r z) (recenter o r z) s)=r*twist o (vec s):= by
 simp only [vec,Prod.map,recenter,twist_sub]
 ring
lemma z231 (ha:Balanced F H g.u r₀) (hu:Angle F g.u)
  (ho:vec s∈F.K) (hn:vec s≠0)
  (hp:3*H < log (primeSize p₀)) (hi:step F g.u p₀=0) (z:ℂ) (o:Bool):
  step F (vec (Prod.map (recenter o r₀ z) (recenter o r₀ z) s)) p₀ =
   step F (vec s) (z236 F o p₀):= by
 rw [z233,step_mul ha.field (twist_mem ho _) ha.ne (twist_ne hn _),
  ha.unramified hu hp hi,zero_add,step_twist ho hn]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {S:Finset z0} {p:ℂ} {X Y K:ℝ} {F:StableField}
variable {u:ℂ} {h Z T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
namespace z12
open z1
namespace z14
open Spin
def window (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ) (X Z:ℝ):=
 S₀.filter fun p => Z < log (primeSize p)∧log (primeSize p)≤ limit X∧step F u p=0
lemma window_iff:
  p₀∈window F S₀ u X Z ↔
   p₀∈S₀∧Z < log (primeSize p₀)∧log (primeSize p₀)≤ limit X∧step F u p₀=0:= a2
lemma z327 (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ) (X Z:ℝ):
  Range (window F S₀ u X Z) X Z:=
 fun _ h => ⟨(window_iff.mp h).2.1,(window_iff.mp h).2.2.1⟩
lemma z326 (h:Paired F S₀) (hu:Angle F u) (X Z:ℝ):
  Paired F (window F S₀ u X Z):= by
 refine ⟨?_,fun _ hp => h.moved _ (window_iff.mp hp).1⟩
 intro p hp
 obtain ⟨hp,h₁,h₂,h₃⟩:= window_iff.mp hp
 rw [window_iff,F.mirror.size,hu.rev,h₃,neg_zero]
 exact ⟨h.stable _ hp,h₁,h₂,rfl⟩
lemma vol_union (S T:Finset (Place F.K)):
  volume (S ∪ T)≤ volume S+volume T:= by
 have h:volume (S ∪ T)+volume (S ∩ T)=volume S+volume T:= sum_union_inter
 linarith [z319 (S ∩ T)]
def lowEnd (S:Finset (Place F.K)) (Z:ℝ):= S.filter fun p => log (primeSize p)≤ Z
def highEnd (S:Finset (Place F.K)) (X:ℝ):= S.filter fun p => limit X < log (primeSize p)
lemma low_end (hi:Interval S₀ Λ Y) (hz:Y≤ Z):
  volume (lowEnd S₀ Z)≤ log Z - log Y+13:= by
 have hy:= hi.start
 rw [← log_div (by linarith) (by linarith)]
 apply z316 hi.good (by linarith) hz
 exact fun _ h => ⟨(hi.range _ (a2.mp h).1).1.le,(a2.mp h).2⟩
set_option maxHeartbeats 1600000 in
lemma high_end (hi:Interval S₀ Λ Y) (hx:0 < X) (hl:X≤Λ):
  volume (highEnd S₀ X)≤ log Λ - log X+13:= by
 have h₀:= hi.start
 have h₁:0 < limit X:= by unfold limit; positivity
 have h₂:limit X≤ limit Λ:= by unfold limit; gcongr
 have h₃:= a34 hx hl
 rcases le_total Y (limit Λ) with h|h
 ·have hb:PrimeMass.threshold F (delta F.K)≤ max Y (limit X):= hi.good.trans (le_max_left ..)
  have hm:= z316 (S₀:=highEnd S₀ X) hb (by exact le_max_of_le_left (by linarith))
   (max_le h h₂) (fun _ hp => ⟨max_le (hi.range _ (a2.mp hp).1).1.le
     (a2.mp hp).2.le,(hi.range _ (a2.mp hp).1).2⟩)
  refine hm.trans (add_le_add_left ?_ _)
  rw [log_div (by linarith) (by positivity)]
  have he:log (limit Λ) - log (limit X)=log Λ - log X:= by
   unfold limit
   rw [log_div (by linarith) (by norm_num),log_div hx.ne' (by norm_num)]
   ring
  linarith [a34 h₁ (le_max_right Y (limit X))]
 have he:highEnd S₀ X=∅:= by
  refine a33.mpr fun p hp => ?_
  exact (hi.range _ (a2.mp hp).1).1.not_ge
   ((hi.range _ (a2.mp hp).1).2.trans h)
 rw [he,volume,a64]
 linarith
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {p t:ℂ} {s:Segment} {H X Y K:ℝ} {F:StableField}
variable {u:ℂ} {h Z T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
namespace z12
open z1
variable {θ:ℝ}
namespace z14
open Spin
def markedVol (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):=
 volume (marked F S₀ u)
lemma marked_nn (F:StableField) (S₀:Finset (Place F.K)) (u:ℂ):
  0≤ markedVol F S₀ u:= z319 _
set_option maxHeartbeats 1600000 in
lemma z328 (hi:Interval S₀ Λ Y) (h:Paired F S₀) (hu:Angle F u)
  (hx:0 < X) (hl:X≤Λ) (hz:Y≤ Z):
  volume S₀≤ volume (window F S₀ u X Z)+2*markedVol F S₀ u+
   (log Z-log Y)+(log Λ-log X)+26:= by
 let T:= window F S₀ u X Z
 let B:= marked F S₀ u
 have hs:S₀⊆(T ∪ (B ∪ B.image F.mirror.act)) ∪ (lowEnd S₀ Z ∪ highEnd S₀ X):= by
  intro p hp
  by_cases h₁:log (primeSize p)≤ Z
  ·exact a29 _ (a42 _ (a2.mpr ⟨hp,h₁⟩))
  by_cases h₂:limit X < log (primeSize p)
  ·exact a29 _ (a29 _ (a2.mpr ⟨hp,h₂⟩))
  apply a42
  rcases lt_trichotomy (step F u p) 0 with ha|ha|ha
  ·exact a29 _ (a42 _ (a2.mpr ⟨hp,ha⟩))
  ·exact a42 _ (window_iff.mpr ⟨hp,a65 h₁,le_of_not_gt h₂,ha⟩)
  have hb:F.mirror.act p∈B:= a2.mpr ⟨h.stable _ hp,by rw [hu.rev]; omega⟩
  exact a29 _ (a29 _ (a11.mpr ⟨_,hb,F.mirror.inv _⟩))
 refine (z318 hs).trans ((vol_union _ _).trans ?_)
 have ht:= vol_union B (B.image F.mirror.act)
 rw [z317] at ht
 unfold markedVol
 linarith only [ht,vol_union T (B ∪ B.image F.mirror.act),
  vol_union (lowEnd S₀ Z) (highEnd S₀ X),low_end hi hz,high_end hi hx hl]
def excess (θ s:ℝ):= max 0 (s - exp (10*θ)) / 100
lemma excess_nn (θ s:ℝ):0≤ excess θ s:=
 div_nonneg (le_max_left ..) (by norm_num)
def inner (H Y s:ℝ):= Y+100*(5*H+s)^4
lemma inner_high (H Y s:ℝ) (hy:0≤ Y):High (5*H+s) (inner H Y s):=
 le_add_of_nonneg_left hy
lemma z129 (H Y s:ℝ):Y≤ inner H Y s:=
 a31 (by positivity)
set_option maxHeartbeats 1600000 in
lemma z128:
  ∀ᶠ t:ℝ in atTop,∀ s:ℝ,0≤ s→
  log (inner (exp (3*t)) (exp (1000*t)) s) - log (exp (1000*t))≤1+excess t s:= by
 have h₀:∀ᶠ t:ℝ in atTop,100*(400*exp (10*t))^4≤ exp (1000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₀,eventually_ge_atTop 1] with t h₀ ht s hs
 have h₁:exp (3*t)≤ exp (10*t):= a4.mpr (by linarith)
 have h₂:s≤ exp (10*t)+100*excess t s:= by
  unfold excess; linarith [le_max_right 0 (s-exp (10*t))]
 have h₃:= excess_nn t s
 have h₄:1≤ exp (10*t):= a37.mpr (by linarith)
 have he:5*exp (3*t)+s≤400*exp (10*t)*exp (excess t s/4):= by
  nlinarith [a1 (a3 (excess t s/4)) (exp_pos (10*t)).le]
 have hb:100*(5*exp (3*t)+s)^4≤ exp (1000*t)*exp (excess t s):= by
  refine (a1 (a9 (by positivity) he 4) (by norm_num:
   (0:ℝ)≤100)).trans ?_
  rw [mul_pow,← a20,← a19,show (↑(4:ℕ):ℝ)*(excess t s/4)=excess t s by push_cast; ring]
  exact a0 h₀ (exp_pos _).le
 rw [sub_le_iff_le_add',a27 (by unfold inner; positivity),exp_add,exp_log
  (exp_pos _),exp_add]
 unfold inner
 nlinarith [a37.mpr h₃,exp_pos (1000*t),
  a0 (a3 1)
   (by positivity:0≤ exp (1000*t)*exp (excess t s))]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p t:ℂ} {C:ℝ} {k n:ℕ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
def qFactor (n k:ℕ):= exp (0.75*(W n-W k))
def EFactor (F:StableField) (P:Finset ℂ) (θ:ℝ) (u:ℂ) (k:ℕ):=
 exp (excess θ (gap F P u k)+2*markedVol F (tests P F θ) u)
def lowerCut (F:StableField) (P:Finset ℂ) (θ:ℝ) (u:ℂ) (k:ℕ):=
 inner (exp (3*θ)) (exp (1000*θ)) (gap F P u k)
def localTests (F:StableField) (P:Finset ℂ) (θ:ℝ) (u:ℂ) (k:ℕ):=
 window F (tests P F θ) u (L k) (lowerCut F P θ u k)
lemma z216 (n k:ℕ):0 < qFactor n k:= exp_pos _
lemma E_ge (F:StableField) (P:Finset ℂ) (θ:ℝ) (u:ℂ) (k:ℕ):
  1≤ EFactor F P θ u k:= a37.mpr (by
 linarith [excess_nn θ (gap F P u k),marked_nn F (tests P F θ) u])
lemma z299 (P:Finset ℂ) (F:StableField) (θ:ℝ):Paired F (tests P F θ):=
 z291 _ _ _
lemma z151 (hu:Angle F u) (P:Finset ℂ) (θ:ℝ) (k:ℕ):
  Paired F (localTests F P θ u k):= z326 (z299 ..) hu _ _
set_option maxHeartbeats 1600000 in
lemma q_model [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→∀ {u:ℂ},Angle F u→∀ {k:ℕ},1≤ k→ k≤ P.card→
   model 0.75 (localTests F P t u k)≤
     model 0.75 (tests P F t)*exp 21*qFactor P.card k*EFactor F P t u k:= by
 filter_upwards [z128,abundant] with t hi ha P F ctx u hu k hk hl
 have h:= ha ctx
 have h₁:= ctx.room.interval (test_high h) (test_range F P t)
 have hle:L k≤ L P.card:= by
  unfold L
  exact a34 (by have h:0 < k:= hk; positivity) (by gcongr)
 have h₂:= z328 h₁ (z299 ..) hu (L_pos hk) hle
  (z129 (exp (3*t)) _ (gap F P u k))
 have h₃:= hi _ (gap_nonneg F P u k)
 unfold localTests lowerCut model qFactor EFactor
 simp only [← exp_add,a4]
 unfold W at*
 linarith only [h₂,h₃,excess_nn t (gap F P u k),marked_nn F (tests P F t) u]
lemma z267 (h:limit (L k)≤ lowerCut F P θ u k):
  localTests F P θ u k=∅:= by
 refine a33.mpr fun p hp => ?_
 obtain ⟨_,h₁,h₂,_⟩:= window_iff.mp hp
 exact h₁.not_ge (h₂.trans h)
lemma z226 (h:lowerCut F P θ u k < limit (L k)):
  10000000*(5*exp (3*θ)+gap F P u k)^4≤ L k∧
  exp (1000*θ)*1000000≤ L k:= by
 have hi:= inner_high (exp (3*θ)) _ (gap F P u k) (exp_pos (1000*θ)).le
 have hl:= z129 (exp (3*θ)) (exp (1000*θ)) (gap F P u k)
 unfold limit lowerCut at h
 unfold High at hi
 constructor <;> linarith [exp_pos (1000*θ)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U A B:Finset ℂ} {D E:Finset Segment} {g:Motion} {x y:ℂ} {s:Segment} {H K:ℝ}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
set_option maxHeartbeats 1600000 in
lemma z123 {f:ℂ→ℂ} (hf:Function.Injective f) (hd:Local.Tiled D K):
  Local.Tiled (D.image (Prod.map f f)) K:= by
 induction hd with
 | rect U V =>
  have he:(U ×ˢ V).image (Prod.map f f)=U.image f ×ˢ V.image f:= by
   ext s
   constructor
   · intro h
     obtain ⟨x,hx,rfl⟩:= a11.mp h
     exact a5.mpr ⟨a8 _ (a5.mp hx).1,
      a8 _ (a5.mp hx).2⟩
   intro h
   obtain ⟨x,hx,he⟩:= a11.mp (a5.mp h).1
   obtain ⟨y,hy,he'⟩:= a11.mp (a5.mp h).2
   exact a11.mpr ⟨(x,y),a5.mpr ⟨hx,hy⟩,Prod.ext he he'⟩
  rw [he]
  exact .rect ..
 | empty => rw [image_empty]; exact .empty
 | join _ _ h ih₁ ih₂ =>
  rw [image_union]
  refine .join ih₁ ih₂ (disjoint_left.mpr ?_)
  intro s hs ht
  obtain ⟨x,hx,rfl⟩:= a11.mp hs
  obtain ⟨y,hy,he⟩:= a11.mp ht
  exact disjoint_left.mp h hx ((hf.prodMap hf he) ▸ hy)
 | mono _ h ih => exact ih.mono h
def z190 (f:ℂ→ℂ) (D E:Finset Segment):=
 D.filter fun s => Prod.map f f s∈E
lemma z192 (f:ℂ→ℂ) (U V:Finset ℂ) (he:Local.Tiled E K):
  Local.Tiled (z190 f (U ×ˢ V) E) K:= by
 induction he with
 | rect A B =>
  have he:z190 f (U ×ˢ V) (A ×ˢ B) =
     (U.filter (fun x => f x∈A)) ×ˢ (V.filter (fun x => f x∈B)):= by
   ext s
   simp only [z190,a2,a5,Prod.map]
   tauto
  rw [he]; exact .rect ..
 | empty => rw [show z190 f (U ×ˢ V) ∅=∅ by simp [z190]]; exact .empty
 | @join D E _ _ _ _ h ih₁ ih₂ =>
  have hx:z190 f (U ×ˢ V) (D ∪ E) =
     z190 f (U ×ˢ V) D ∪ z190 f (U ×ˢ V) E:= by
   simp only [z190,mem_union,filter_or]
  rw [hx]
  exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
   disjoint_left.mp h (a2.mp ha).2 (a2.mp hb).2)
 | mono _ h ih => exact ih.mono h
lemma z193 (f:ℂ→ℂ) (hd:Local.Tiled D H) (he:Local.Tiled E K):
  Local.Tiled (z190 f D E) (H*K):= by
 induction hd with
 | rect U V => rw [one_mul]; exact z192 _ _ _ he
 | empty => simp [z190,Local.Tiled.empty]
 | join _ _ h ih₁ ih₂ =>
  rw [z190,filter_union,add_mul]
  exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
   disjoint_left.mp h (a2.mp ha).1 (a2.mp hb).1)
 | mono _ h ih => exact ih.mono (a0 h (z303 he))
def drawn (o:Bool) (g:Motion) (D:Finset Segment):= z190 (send o g) D D
lemma drawn_sub (hd:D⊆P ×ˢ P):
  drawn o g D⊆dom o P g ×ˢ dom o P g:= by
 intro s hs
 obtain ⟨ha,hb⟩:= a2.mp hs
 exact a5.mpr
  ⟨a2.mpr ⟨(a5.mp (hd ha)).1,(a5.mp (hd hb)).1⟩,
   a2.mpr ⟨(a5.mp (hd ha)).2,(a5.mp (hd hb)).2⟩⟩
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {s:Segment} {c:z0} {K:ℝ} {F:StableField}
variable {u v:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
def raw (P:Finset ℂ) (D:Finset Segment):= z57 (D ∩ P.offDiag) lengthOf
lemma raw_sub (P:Finset ℂ) (D:Finset Segment):raw P D⊆All P:=
 z61 inter_subset_right _
lemma family_sub (hd:D⊆P ×ˢ P):family P F S₀ D⊆raw P D:=
 z61 (fun _ h => mem_inter.mpr ⟨(z313 hd h).1,weight_off hd h⟩) _
lemma raw_drawn (hc:c∈raw P D) (o:Bool):c.1∈drawn o (move o c) D:= by
 have he:Prod.map (send o (move o c)) (send o (move o c)) c.1=c.2:=
  Prod.ext (send_fst o c) (send_snd o (raw_sub _ _ hc))
 obtain ⟨h₁,h₂,_⟩:= z160.mp hc
 exact a2.mpr ⟨(mem_inter.mp h₁).1,he.symm ▸ (mem_inter.mp h₂).1⟩
lemma z169 (o:Bool) (g:Motion) (hs:vec s≠0):
  move o (s,Prod.map (send o g) (send o g) s)=g:= by
 have h:(send o g s.2-send o g s.1)/(twist o s.2-twist o s.1)=g.u:= by
  unfold vec at hs
  rw [send_sub,← twist_sub,mul_div_cancel_right₀ _ (twist_ne hs o)]
 change Motion.mk ((send o g s.2-send o g s.1)/(twist o s.2-twist o s.1))
  (send o g s.1-(send o g s.2-send o g s.1)/(twist o s.2-twist o s.1)*twist o s.1)=g
 rw [h,show send o g s.1=g.u*twist o s.1+g.v by rfl,add_sub_cancel_left]
set_option maxHeartbeats 1600000 in
lemma drawn_size (hd:D⊆P ×ˢ P) (o:Bool) (hu:‖g.u‖=1):
  (drawn o g D).card≤(fiber o (raw P D) g).card+Spin.freq o P g:= by
 have hs:drawn o g D⊆(fiber o (raw P D) g).image Prod.fst ∪ (dom o P g).diag:= by
  intro s hs
  by_cases he:s.1=s.2
  ·exact a29 _ (mem_diag.mpr ⟨(a5.mp (drawn_sub hd hs)).1,he⟩)
  apply a42
  obtain ⟨ha,hb⟩:= a2.mp hs
  have hx:= a5.mp (hd ha)
  have hy:= a5.mp (hd hb)
  have h₁:= a21.mpr (show s.1∈P∧s.2∈P∧s.1≠s.2 from ⟨hx.1,hx.2,he⟩)
  let t:= Prod.map (send o g) (send o g) s
  have hv:vec t=g.u*twist o (vec s):= send_sub ..
  have hn:= z314 (show s∈P.offDiag from h₁)
  have ht:t∈P.offDiag:= by
   refine a21.mpr ⟨hy.1,hy.2,fun h => ?_⟩
   have ha:vec t=0:= sub_eq_zero.mpr h.symm
   exact a32 (nz_of_unit hu) (twist_ne hn o) (hv.symm.trans ha)
  have hh:lengthOf s=lengthOf t:= by
   rw [← norm_vec,← norm_vec t,hv,norm_mul,hu,one_mul,twist_norm]
  exact a11.mpr ⟨(s,t),mem_fiber.mpr ⟨z160.mpr
   ⟨mem_inter.mpr ⟨ha,h₁⟩,mem_inter.mpr ⟨hb,ht⟩,hh⟩,z169 o g hn⟩,rfl⟩
 refine ((a10 hs).trans (card_union_le ..)).trans ?_
 rw [diag_card]
 exact Nat.add_le_add_right a53 _
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A:Finset ℂ} {D:Finset Segment} {g:Motion} {p t z:ℂ} {s:Segment} {c:z0} {H K:ℝ} {k:ℕ} {F:StableField}
variable {u:ℂ} {a h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
lemma z232 (ha:Balanced F H g.u r₀) (hu:Angle F g.u)
  (ho:vec s∈F.K) (hn:vec s≠0) (hp:Paired F T₀)
  (he:∀ p∈T₀,3*H < log (primeSize p)∧step F g.u p=0) (z:ℂ) (o:Bool):
  value F a T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) s)=value F a T₀ s:= by
 let t:= Prod.map (recenter o r₀ z) (recenter o r₀ z) s
 have ht:vec t≠0:= by
  rw [show vec t=r₀*twist o (vec s) from z233 ..]
  exact a32 ha.ne (twist_ne hn _)
 rw [value_eq,value_eq,count_hits,count_hits,← z238 hp o (score F s)]
 congr 1
 refine a15 rfl fun p h => ?_
 rw [score_step ht,score_step hn,z231 ha hu ho hn (he p h).1 (he p h).2]
def z70 (F:StableField) (S₀:Finset (Place F.K)) (o:Bool) (c:z0):=
 Zed F S₀ (move o c).u
def crossTotal (P:Finset ℂ) (F:StableField) (S₀:Finset (Place F.K))
  (D:Finset Segment) (o:Bool) (g:Motion):=
 ∑ c∈fiber o (family P F S₀ D) g,z70 F S₀ (!o) c
set_option maxHeartbeats 1600000 in
lemma z108 (ctx:Conditions P F θ) (h:Abundant P F θ) (hd:D⊆P ×ˢ P)
  (hu:Angle F g.u) (o:Bool) (k:ℕ):
  crossTotal P F (tests P F θ) D o g≤
   ∑ s∈drawn o g D,value F 0.75 (localTests F P θ g.u k) s:= by
 let T:= localTests F P θ g.u k
 let A:= family P F (tests P F θ) D
 have ha:A⊆All P:= family_all hd
 have hs:(fiber o A g).image Prod.fst⊆drawn o g D:= by
  intro s hs
  obtain ⟨c,hc,rfl⟩:= a11.mp hs
  obtain ⟨hca,hcg⟩:= mem_fiber.mp hc
  rw [← hcg]
  exact raw_drawn (family_sub hd hca) _
 refine le_trans ?_ (a7 hs
  (fun _ _ _ => val_nonneg _ (by norm_num) _ _))
 rw [a67 (source_inj ha _ _)]
 apply a6
 intro c hc
 obtain ⟨hc,he⟩:= mem_fiber.mp hc
 obtain ⟨h₁,h₂,_⟩:= z160.mp hc
 apply unpaid ctx.room (test_high h) (test_range _ _ _) (z299 ..)
  ctx.nonreal (ha hc) (z313 hd h₁).2.1 (z313 hd h₂).2.1 o (a13 _ _)
 intro p hp
 have hi:z236 F o p∈T:= by
  cases o
  ·exact hp
  exact (z151 hu P θ k).stable _ hp
 rw [he]
 exact (window_iff.mp hi).2.2.2
set_option maxHeartbeats 1600000 in
lemma z309 (ctx:Conditions P F θ) (h:Abundant P F θ) (hd:D⊆P ×ˢ P)
  (ha:Balanced F (exp (3*θ)) g.u r₀) (hu:Angle F g.u) (o:Bool) (k:ℕ) (z:ℂ):
  crossTotal P F (tests P F θ) D o g≤
   ∑ s∈(drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
     value F 0.75 (localTests F P θ g.u k) s:= by
 have hi:= z230 o ha.ne z
 rw [a67 (hi.prodMap hi).injOn]
 refine (z108 ctx h hd hu o k).trans (le_of_eq (a15 rfl ?_))
 intro s hs
 have hx:= vec_in ctx.room (hd (a2.mp hs).1)
 by_cases hn:vec s=0
 ·apply congrArg (survive _ _)
  funext p
  simp only [mark,Hit,z233,hn,show twist o 0=0 by cases o <;> simp [twist],
   mul_zero,true_or,if_true]
 symm
 apply z232 ha hu hx hn (z151 hu P θ k)
 intro p hp
 obtain ⟨hp,_,_,he⟩:= window_iff.mp hp
 have h₁:= (test_range F P θ p hp).1
 have h₂:= test_high h
 unfold High at h₂
 have hm:= ctx.room.min
 refine ⟨?_,he⟩
 nlinarith [a16 (exp (3*θ)^2-1)]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {D E:Finset Segment} {g:Motion} {t z:ℂ} {s:Segment} {C H N K:ℝ} {k r:ℕ} {F:StableField}
variable {u:ℂ} {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
def z182 (P:Finset ℂ) (D:Finset Segment) (o:Bool) (g:Motion):ℝ:=
 (fiber o (raw P D) g).card
lemma occ_nn (P:Finset ℂ) (D:Finset Segment) (o:Bool) (g:Motion):
  0≤ z182 P D o g:= a69 _
lemma cross_le (hd:D⊆P ×ˢ P) (o:Bool) (g:Motion):
  crossTotal P F S₀ D o g≤ z182 P D o g:= by
 refine (a6 (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
 rw [a30,nsmul_eq_mul,mul_one]
 exact a70.mpr (a10 (filter_subset_filter _ (family_sub hd)))
set_option maxHeartbeats 1600000 in
lemma errors:
  ∀ᶠ t:ℝ in atTop,∀ {k:ℕ} {Z C N:ℝ},0 < k→ exp (1000*t)*1000000≤ L k→
   exp (1000*t)≤ Z→0≤ C→ N≤ C+k→
   1.05*N+big 200 t*big 200 t*(exp (-Z/3)*k^2)≤
     4*(C+dust 999 t*(k:ℝ)^2):= by
 have h₁:∀ᶠ t:ℝ in atTop,3*(2*exp (200*t)+exp (999*t)+1)≤ exp (1000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁] with t h₁ k Z C N hk hl hz hc hn
 have h₂:big 200 t*big 200 t*exp (-Z/3)≤ dust 999 t:= by
  rw [big,dust,← exp_add,← exp_add,a4]
  linarith
 have h₃:1≤ dust 999 t*k:= by
  have h:exp (exp (999*t)+1)≤ exp (L k):=
   a4.mpr (by linarith [exp_pos (200*t),exp_pos (1000*t)])
  rw [exp_length hk,exp_add] at h
  rw [dust,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  nlinarith [a3 1,exp_pos (exp (999*t))]
 have h₄:= a0 h₃ (a69 (α:=ℝ) k)
 linarith only [h₄,hn,hc,a69 (α:=ℝ) k,
  a0 h₂ (a16 (k:ℝ))]
set_option maxHeartbeats 1600000 in
lemma z84 (ctx:Conditions P F θ) (hd:LargeFamily P θ D)
  (h:Abundant P F θ) (hu:Angle F g.u) (hf:2≤ Spin.freq o P g)
  (hl:lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))):
  let k:= Spin.freq o P g
  crossTotal P F (tests P F θ) D o g≤ model 0.75 (localTests F P θ g.u k)*
   (1.05*(drawn o g D).card+
     big 200 θ*big 200 θ*(exp (-lowerCut F P θ g.u k/3)*k^2)):= by
 intro k
 obtain ⟨z,hz⟩:= z82 hf
 obtain ⟨r,ha⟩:= z24 ctx.room g.u
 let f:= recenter o r z
 have hi:= z230 o ha.ne z
 let U:= (dom o P g).image f
 let E:= (drawn o g D).image (Prod.map f f)
 have hsub:E⊆U ×ˢ U:= by
  intro t ht
  obtain ⟨s,hs,rfl⟩:= a11.mp ht
  obtain ⟨hx,hy⟩:= a5.mp (drawn_sub hd.sub hs)
  exact a5.mpr ⟨a8 _ hx,a8 _ hy⟩
 have he:U.card=k:= a17 _ hi
 have he':E.card=(drawn o g D).card:= a17 _ (hi.prodMap hi)
 have hbox:DomainBox F P (exp (3*θ)) g.u U:= z227 ctx.room ha hu hz hf
 obtain ⟨rm⟩:= hbox.room ctx.room
 have hra:Range (localTests F P θ g.u k) (L U.card) (lowerCut F P θ g.u k):= by
  rw [he]; exact z327 _ _ _ _ _
 have hh:Ample U (5*exp (3*θ)+gap F P g.u U.card):= by
  rw [Ample,he]; exact (z226 hl).1
 have hy:High (5*exp (3*θ)+gap F P g.u U.card) (lowerCut F P θ g.u k):= by
  rw [he]; exact inner_high _ _ _ (exp_pos _).le
 have ht:Local.Tiled E (big 200 θ*big 200 θ):=
  z123 hi (z193 _ hd.tiled hd.tiled)
 have hv:= (z304 rm hh hy hra (by norm_num:(0:ℝ)≤0.75)
  (by norm_num) ht hsub).upper
 rw [he,he'] at hv
 exact (z309 ctx h hd.sub ha hu o k z).trans hv
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {C:ℝ} {k:ℕ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
set_option maxHeartbeats 1600000 in
lemma z83 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→∀ {g:Motion},Angle F g.u→
   ∀ {o:Bool},2≤ Spin.freq o P g→
   let k:= Spin.freq o P g
   crossTotal P F (tests P F t) D o g≤
     model 0.75 (tests P F t)*exp 23*
      (qFactor P.card k*EFactor F P t g.u k*
       (z182 P D o g+dust 999 t*(k:ℝ)^2)):= by
 filter_upwards [abundant,q_model,errors] with t ha hq he P F D ctx hd g hu o hf
 intro k
 have hk:1≤ k:= le_trans (by decide) hf
 have hl:k≤ P.card:= a10 (a13 _ _)
 have hh:= hq ctx hu hk hl
 let C:= z182 P D o g
 let V:= C+dust 999 t*(k:ℝ)^2
 have hc:0≤ C:= occ_nn ..
 have hv:C≤ V:= a31 (a12 (exp_pos _).le (a16 _))
 have hx:= hc.trans hv
 have h₁:crossTotal P F (tests P F t) D o g≤
   model 0.75 (localTests F P t g.u k)*(4*V):= by
  rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
  ·rw [z267 h,model,volume,a64,mul_zero,neg_zero,exp_zero,one_mul]
   exact (cross_le hd.sub o g).trans (by change C≤ _; linarith)
  refine (z84 ctx hd (ha ctx) hu hf h).trans ?_
  refine a1 (he hk (z226 h).2 (z129 _ _ _) hc ?_)
   (model_pos ..).le
  unfold C z182
  exact_mod_cast drawn_size hd.sub o hu.unit
 refine (h₁.trans (a0 hh (by positivity))).trans ?_
 have hq₁:= z216 P.card k
 have hq₂:0 < EFactor F P t g.u k:= exp_pos _
 have hq₃:= model_pos 0.75 (tests P F t)
 have h₂:exp 21*4≤ exp 23:= by
  rw [show (23:ℝ)=21+2 by norm_num,exp_add]
  exact a1
   (by linarith [quadratic_le_exp_of_nonneg (by norm_num:(0:ℝ)≤2)]) (exp_pos _).le
 change _≤ _*(qFactor P.card k*EFactor F P t g.u k*V)
 linarith only [a0 h₂
  (by positivity:0≤ model 0.75 (tests P F t)*qFactor P.card k*EFactor F P t g.u k*V)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {X K:ℝ} {k n:ℕ} {F:StableField}
variable {u:ℂ} {a b:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
namespace z12
open z1
namespace z14
open Spin
namespace z13
def z48 (S₀:Finset (Place F.K)) (a b:ℝ) (p:Place F.K):=
 if p∈S₀ then a*exp (b*chance p) else 1
def term (S₀:Finset (Place F.K)) (a b:ℝ) (p:Place F.K) (i:ℕ):=
 (if i=0 then 1 else z48 S₀ a b p)*exp (-log (primeSize p))^i
def selected (S₀:Finset (Place F.K)) (I:Ideal (𝓞 F.K)):=
 S₀.filter fun p => ord p I≠0
def weight (S₀:Finset (Place F.K)) (a b:ℝ) (I:Ideal (𝓞 F.K)):=
 a^(selected S₀ I).card*exp (b*volume (selected S₀ I))*exp (-logN I)
def factor (S₀:Finset (Place F.K)) (a b:ℝ) (p:Place F.K):=
 z48 S₀ a b p*z1.debt 1 p
lemma marked_eq (hu:Angle F u) (S₀:Finset (Place F.K)):
  selected S₀ (denom F u).val=marked F S₀ u:= by
 ext p
 rw [selected,marked,a2,a2,hu.denom_ord]
 exact and_congr_right fun _ => by omega
lemma z49 (ha:0≤ a) (S₀:Finset (Place F.K)) (b:ℝ) (p:Place F.K):
  0≤ z48 S₀ a b p:= by unfold z48; split_ifs <;> positivity
lemma weight_nn (ha:0≤ a) (S₀:Finset (Place F.K)) (b:ℝ) (I:Ideal (𝓞 F.K)):
  0≤ weight S₀ a b I:= by unfold weight; positivity
lemma geo_sum (hx:1 < X) (n:ℕ):
  ∑ i∈range n,X⁻¹^(i+1)≤1 / (X-1):= by
 have hx':0 < X:= zero_lt_one.trans hx
 rw [le_div_iff₀ (sub_pos.mpr hx),Finset.sum_mul]
 have hh (i:ℕ):X⁻¹^(i+1)*(X-1)=X⁻¹^i-X⁻¹^(i+1):= by
  rw [mul_sub,mul_one,pow_succ,a19,inv_mul_cancel₀ hx'.ne',mul_one]
 simp only [hh,sum_range_sub',pow_zero]
 exact sub_le_self _ (by positivity)
lemma z100 (ha:0≤ a) (S₀:Finset (Place F.K)) (b:ℝ) (p:Place F.K)
  (k:ℕ):∑ i∈range k,term S₀ a b p i≤ exp (factor S₀ a b p):= by
 cases k with
 | zero => rw [range_zero,a64]; positivity
 | succ k =>
  rw [sum_range_succ']
  simp only [term,Nat.succ_ne_zero,if_false,if_true,pow_zero,mul_one,
   exp_neg,exp_log (z209 _),← mul_sum]
  refine le_trans ?_ (a3 _)
  rw [factor,z1.debt,one_mul,exp_log (z209 _)]
  gcongr
  ·exact z49 ha _ _ _
  exact geo_sum (z184 p) k
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {K:ℝ} {k:ℕ} {F:StableField}
variable {a b h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
namespace z12
open z1
namespace z14
open Spin
namespace z13
variable {𝒥:Finset (Ideal (𝓞 F.K))}
lemma z215 (hi:Supported T₀ I) (hs:S₀⊆T₀) (a b:ℝ):
  weight S₀ a b I=∏ p∈T₀,term S₀ a b p (ord p I):= by
 have hm:selected S₀ I⊆T₀:= (a13 _ _).trans hs
 have h₁:∏ p∈T₀,(if ord p I=0 then 1 else z48 S₀ a b p) =
   a^(selected S₀ I).card*exp (b*volume (selected S₀ I)):= by
  rw [volume,Finset.mul_sum,exp_sum,← a58,← prod_mul_distrib]
  symm
  refine prod_subset_one_on_sdiff hm ?_ ?_
  case refine_2 =>
   intro p hp
   have h:= a2.mp hp
   rw [if_neg h.2,z48,if_pos h.1]
  intro p hp
  have hn:= (mem_sdiff.mp hp).2
  split_ifs with h
  ·rfl
  rw [z48,if_neg (fun h' => hn (a2.mpr ⟨h',h⟩))]
 simp only [term,prod_mul_distrib,h₁,weight,hi.cost,← sum_neg_distrib,exp_sum]
 congr 1
 exact prod_congr rfl fun p _ => by rw [← a20,mul_neg]
lemma z322 (hi:∀ I∈𝒥,Supported T₀ I) (hs:S₀⊆T₀) (ha:0≤ a)
  (b:ℝ):
  ∑ I∈𝒥,weight S₀ a b I≤ exp (∑ p∈T₀,factor S₀ a b p):= by
 rw [exp_sum]
 refine le_trans (le_of_eq (a15 rfl fun I hI => z215 (hi _ hI) hs a b)) ?_
 refine z1.euler hi _ ?_ _ (fun p _ k => z100 ha _ _ _ k)
 intro p i
 unfold term
 refine a12 ?_ (by positivity)
 split_ifs
 ·exact a45
 exact z49 ha _ _ _
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {X Y K:ℝ} {F:StableField}
variable {a b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
namespace z13
lemma z38 (p:Place F.K):chance p≤1/2:= by
 rw [chance,← one_div]
 exact a54 (by norm_num) (z310 p)
lemma debt_upper (p:Place F.K):
  z1.debt 1 p≤ chance p+2*chance p^2:= by
 have h:= z310 p
 rw [z1.debt,one_mul,exp_log (z209 _),chance]
 have h':0 < primeSize p - 1:= by linarith
 field_simp
 nlinarith [z209 p]
lemma exp_linear (hx:0≤ X) (hh:X≤1/2):exp X≤1+2*X:= by
 refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
 rw [a39 (by linarith:0 < 1-X)]
 nlinarith
set_option maxHeartbeats 1600000 in
lemma z305 (ha:0≤ a) (ha':a≤1) (hb:0≤ b) (p:Place F.K)
  (hh:b*chance p≤1/2):
  factor S₀ a b p≤ chance p - (if p∈S₀ then (1-a)*chance p else 0)+
     (2+4*b)*chance p^2:= by
 have hp:= chance_pos p
 have hg:= z38 p
 have h₀:= z1.debt_pos (L₀:=F.K) (by norm_num:(0:ℝ) < 1) p
 have h₁:z1.debt 1 p≤2*chance p:= (debt_upper _).trans (by nlinarith)
 unfold factor z48
 split_ifs
 ·have he:= exp_linear (a12 hb hp.le) hh
  have h₂:= a0 (a1 he ha) h₀.le
  have h₃:= a1 h₁ (show 0≤2*b*chance p by positivity)
  have h₄:= a1 (debt_upper p) ha
  have h₅:= a0 ha' (by positivity:
   0≤2*(chance p)^2+2*b*chance p*z1.debt 1 p)
  linarith only [h₂,h₃,h₄,h₅]
 linarith [debt_upper p,a12 hb (a16 (chance p))]
lemma z102 (h:∀ p∈T₀,log (primeSize p)≤ Y) (hy:0≤ Y)
  (hs:∀ p∈S₀,Y < log (primeSize p)):
  ∑ p∈T₀,factor S₀ a b p≤ bonus F.K Y:= by
 have hr:∀ p∈T₀,log (prime p)≤ Y:=
  fun p hp => (a34 (rat_pos p) (rat_size p)).trans (h p hp)
 calc
  _≤∑ p∈T₀,2*(prime p:ℝ)⁻¹:= by
   refine a6 fun p hp => ?_
   have hn:p ∉ S₀:= fun h' => (hs _ h').not_ge (h _ hp)
   rw [factor,z48,if_neg hn,one_mul]
   exact debt_one p
  _≤ _:= by rw [← mul_sum,bonus]; linarith only [prime_sum hy hr]
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {B:Finset ℂ} {p:ℂ} {X Y K:ℝ} {F:StableField}
variable {a b h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
namespace z12
open z1
namespace z14
open Spin
namespace z13
lemma z101 (ha:0≤ a) (ha':a≤1) (hb:0≤ b)
  (hi:Interval T₀ X Y) (hx:0≤ X) (hsub:S₀⊆T₀)
  (h₁:b*exp (-Y)≤1/2) (h₂:(2+4*b)*exp (15-Y)≤1):
  ∑ p∈T₀,factor S₀ a b p≤ volume T₀ - (1-a)*volume S₀+1:= by
 have he:T₀.filter (fun p => p∈S₀)=S₀:= by
  ext p
  simp only [a2]
  exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
 calc
  _≤∑ p∈T₀,(chance p - (if p∈S₀ then (1-a)*chance p else 0)+
     (2+4*b)*chance p^2):= a6 fun p hp =>
   z305 ha ha' hb p ((a1 (p_cost
     (hi.range p hp).1.le) hb).trans h₁)
  _≤ _:= by
   rw [a28,a41,← a35,he,← mul_sum,← mul_sum]
   exact a24 le_rfl
     ((a1 (z40 hi hx) (by positivity)).trans h₂)
set_option maxHeartbeats 1600000 in
lemma factor_all (ha:0≤ a) (ha':a≤1) (hb:0≤ b)
  (hi:Interval S₀ Λ Y) (hl:Y≤Λ)
  (h₁:b*exp (-Y)≤1/2) (h₂:(2+4*b)*exp (15-Y)≤1):
  ∑ p∈below F.K (2*Λ),factor S₀ a b p≤
   bonus F.K Y+log Λ+16 - (1-a)*volume S₀:= by
 have hy:= hi.start
 have h₀:0 < Λ:= by linarith
 let f (p:Place F.K):= log (primeSize p)≤ Y
 let B:= below F.K (2*Λ)
 let T:= B.filter fun p => ¬f p
 have ht:Interval T (2000000*Λ) Y:= by
  refine ⟨hy,hi.good,fun p h => ⟨a65 (a2.mp h).2,?_⟩⟩
  have hx:log (primeSize p)≤2*Λ:= below_iff.mp (a2.mp h).1
  unfold limit; linarith
 have hsub:S₀⊆T:= by
  intro p hp
  obtain ⟨h₃,h₄⟩:= hi.range p hp
  unfold limit at h₄
  exact a2.mpr ⟨below_iff.mpr (by linarith),not_le.mpr h₃⟩
 have hv:volume T≤ log Λ+14:= by
  have h:= z316 (S₀:=T) hi.good (by linarith) (by linarith:Y≤2*Λ)
   fun p hp => ⟨(ht.range p hp).1.le,below_iff.mp (a2.mp hp).1⟩
  rw [log_div (by positivity) (by linarith),log_mul (by norm_num) h₀.ne'] at h
  linarith [a63 (by linarith:1≤ Y),a62 (by norm_num:(0:ℝ) < 2)]
 rw [← a18 B f]
 have hc:= z102 (T₀:=B.filter f) (a:=a) (b:=b) (S₀:=S₀)
  (fun _ hp => (a2.mp hp).2) (by linarith:0≤ Y) (fun p h => (hi.range _ h).1)
 have hd:= z101 ha ha' hb ht (by positivity) hsub h₁ h₂
 change (∑ p∈B.filter f,factor S₀ a b p)+(∑ p∈T,factor S₀ a b p)≤ _
 linarith
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p t:ℂ} {C X K:ℝ} {F:StableField}
variable {a:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
namespace z13
variable {𝒥:Finset (Ideal (𝓞 F.K))}
def parameter (t:ℝ):= 10+exp (10*t)
lemma z75 (hi:I≠0) (hl:logN I≤ X):Supported (below F.K X) I:= by
 refine ⟨hi,fun p hp => below_iff.mpr ?_⟩
 have he:1≤ ord p I:= (ord_ge p hi).mpr (by simpa only [pow_one] using hp)
 have ht:log (primeSize p)≤(ord p I:ℝ)*log (primeSize p):=
  a50 (by linarith [log_prime p]) (by exact_mod_cast he)
 exact ht.trans ((ord_log_le ⟨I,a22.mpr hi⟩ p).trans hl)
set_option maxHeartbeats 1600000 in
lemma z283 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→∀ {a:ℝ},0≤ a→ a≤1→
   ∀ {𝒥:Finset (Ideal (𝓞 F.K))},(∀ I∈𝒥,I≠0∧logN I≤2*L P.card)→
   ∑ I∈𝒥,weight (tests P F t) a (parameter t) I≤
     big 1 t*L P.card*model (1-a) (tests P F t):= by
 have hm:∀ᶠ t:ℝ in atTop,100*(10+exp (10*t))+20≤ exp (1000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hn:∀ᶠ t:ℝ in atTop,(24+16*(1000*t+1))*t^3+16≤ exp (1*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hm,hn,abundant] with t hm hn ha P F ctx a h₁ h₂ 𝒥 hJ
 have ht:= (ha ctx).at_least
 have hx:0≤ parameter t:= by unfold parameter; positivity
 have hh:parameter t*exp (-exp (1000*t))≤1/2:= by
  rw [exp_neg,← a48,a39 (exp_pos _)]
  unfold parameter
  linarith [a3 (exp (1000*t)),exp_pos (10*t)]
 have hq:(2+4*parameter t)*exp (15-exp (1000*t))≤1:= by
  rw [← neg_sub,exp_neg,← a48,a39 (exp_pos _)]
  unfold parameter
  linarith [a3 (exp (1000*t)-15),exp_pos (10*t)]
 have hr:= ctx.room.interval (test_high (ha ctx)) (test_range F P t)
 have h₃:exp (1000*t)≤ L P.card:= (a4.mpr (by linarith)).trans ctx.space
 have hsub:tests P F t⊆below F.K (2*L P.card):= by
  intro p hp
  have hl:= (hr.range _ hp).2
  unfold limit at hl
  exact below_iff.mpr (by linarith [ctx.Lpos])
 have hs:∀ I∈𝒥,Supported (below F.K (2*L P.card)) I:=
  fun _ hi => z75 (hJ _ hi).1 (hJ _ hi).2
 have hc:= factor_all h₁ h₂ hx hr h₃ hh hq
 have hb:bonus F.K (exp (1000*t))≤(24+16*(1000*t+1))*t^3:=
  a25 (by linarith [log_plus (by linarith:0≤1000*t)]) ctx.deg
   (a69 _) (by linarith)
 refine (z322 hs hsub h₁ (parameter t)).trans ((a4.mpr hc).trans ?_)
 rw [big,model,← exp_log ctx.Lpos,← exp_add,← exp_add,log_exp,a4]
 linarith
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {U A:Finset ℂ} {X K:ℝ} {k m:ℕ} {F:StableField}
variable {u v:ℂ} {d h:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
namespace z13
set_option maxHeartbeats 1600000 in
lemma z94 (F:StableField) (hx:0≤ X):
  (2*(X+1+3)+1)^F.degree*(2*exp 1+1)^F.degree≤
   exp (20*(F.degree:ℝ)^2+X/2):= by
 let d:= (F.degree:ℝ)
 have hd:1≤ d:= dim_one F
 have hp:0 < d:= by linarith
 have ht:0≤ X/(2*d):= by positivity
 have h₁:2*(X+1+3)+1≤ exp (10*d+X/(2*d)):= by
  have h₂:= a1 (a3 (X/(2*d))) (exp_pos (10*d)).le
  have h₃:= a0 (a3 (10*d))
   (show 0≤ X/(2*d)+1 by positivity)
  rw [exp_add]
  have he:d*(X/(2*d))=X/2:= by field_simp
  linarith
 have h₂:2*exp 1+1≤ exp (10*d):= by
  refine le_trans ?_ (a4.mpr (by linarith:1+2≤10*d))
  rw [exp_add]
  nlinarith [a3 2,a3 1,exp_pos 1]
 refine (a25 (a9 (by positivity) h₁ F.degree)
  (a9 (by positivity) h₂ F.degree) (by positivity) (by positivity)).trans ?_
 rw [← a20,← a20,← exp_add,a4]
 have he:d*(X/(2*d))=X/2:= by field_simp
 change d*(10*d+X/(2*d))+d*(10*d)≤20*d^2+X/2
 linarith
set_option maxHeartbeats 1600000 in
lemma z72 (hu:∀ u∈U,Angle F u)
  (hh:∀ u∈U,∀ v∈U,denom F u=denom F v) (k:ℕ)
  (hk:∀ u∈U,⌊expansion F u⌋₊=k):
  ∑ u∈U,exp (-expansion F u)≤
   exp (20*(F.degree:ℝ)^2)*exp (-(1/2))^k:= by
 have hf:∀ u∈U,∀ σ,|logs F u σ - 0|≤ k+1:= by
  intro u h σ
  rw [sub_zero,← hk _ h]
  exact ((hu _ h).logs_le σ).trans (Nat.lt_floor_add_one _).le
 have hc:(U.card:ℝ)≤ exp (20*(F.degree:ℝ)^2+k/2):= by
  refine le_trans ?_ (z94 F (a69 k))
  refine count_by (fun u h => a8 (z9.flags F) h)
   (flags_card (by positivity) hf) (by positivity) ?_
  intro A ha he
  refine z188 (fun _ h => ⟨(hu _ (ha h)).field,(hu _ (ha h)).ne⟩) ?_ he
  exact fun _ h _ h' => (hu _ (ha h)).rates (hu _ (ha h')) (hh _ (ha h) _ (ha h'))
 calc
  _≤∑ _u∈U,exp (-(k:ℝ)):= a6 fun u h => by
   rw [← hk _ h]; exact a4.mpr (neg_le_neg (Nat.floor_le (z97 ..)))
  _≤ _:= by
   rw [a30,nsmul_eq_mul]
   refine (a0 hc (exp_pos _).le).trans ?_
   rw [← a20,← exp_add,← exp_add,a4]
   linarith
set_option maxHeartbeats 1600000 in
lemma angle_sum (hu:∀ u∈U,Angle F u)
  (hh:∀ u∈U,∀ v∈U,denom F u=denom F v):
  ∑ u∈U,exp (-expansion F u)≤ exp (20*(F.degree:ℝ)^2+2):= by
 let f (u:ℂ):= ⌊expansion F u⌋₊
 let m:= U.sup f+1
 have hf:∀ u∈U,f u∈range m:= fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
 rw [← a14 hf]
 have hb:1/(exp (1/2)-1)≤2:= by
  rw [a39 (by linarith [a3 (1/2)]:0 < exp (1/2)-1)]
  linarith [a3 (1/2)]
 calc
  _≤∑ j∈range m,exp (20*(F.degree:ℝ)^2)*exp (-(1/2))^j:=
   a6 fun k _ => z72 (fun u h => hu _ (a2.mp h).1)
     (fun u h v h' => hh _ (a2.mp h).1 _ (a2.mp h').1)
     k (fun _ h => (a2.mp h).2)
  _≤ _:= by
   rw [← mul_sum,exp_add]
   exact a1
     ((geo_bound (by norm_num:(0:ℝ) < 1/2) m).trans (a4.mpr hb)) (exp_pos _).le
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U B:Finset ℂ} {t:ℂ} {s:Segment} {C K:ℝ} {F:StableField}
variable {u:ℂ} {a b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {I:Ideal (𝓞 F.K)}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
namespace z13
def discount (S₀:Finset (Place F.K)) (a:ℝ) (u:ℂ):=
 a^(marked F S₀ u).card
def summand (S₀:Finset (Place F.K)) (a b:ℝ) (u:ℂ):=
 discount S₀ a u*exp (b*markedVol F S₀ u)*exp (-charge F u)
lemma summand_nn (ha:0≤ a) (S₀:Finset (Place F.K)) (b:ℝ) (u:ℂ):
  0≤ summand S₀ a b u:= by unfold summand discount; positivity
lemma summand_eq (hu:Angle F u) (S₀:Finset (Place F.K)) (a b:ℝ):
  summand S₀ a b u=weight S₀ a b (denom F u).val*exp (-expansion F u):= by
 rw [weight,marked_eq hu,summand,discount,markedVol,charge,neg_add,exp_add]
 ring
set_option maxHeartbeats 1600000 in
lemma z282 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→∀ {a:ℝ},0≤ a→ a≤1→
   ∀ {U:Finset ℂ},(∀ u∈U,Angle F u∧logN (denom F u).val≤2*L P.card)→
   ∑ u∈U,summand (tests P F t) a (parameter t) u≤
     big 2 t*L P.card*model (1-a) (tests P F t):= by
 have ht:∀ᶠ t:ℝ in atTop,20*(t^3)^2+2+exp (1*t)≤ exp (2*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [z283,ht] with t he ht P F ctx a ha ha' U hu
 let f (u:ℂ):= (denom F u).val
 let S₀:= tests P F t
 have hs:∀ I∈U.image f,I≠0∧logN I≤2*L P.card:= by
  intro I hi
  obtain ⟨u,h,rfl⟩:= a11.mp hi
  exact ⟨nz _,(hu _ h).2⟩
 have hh:= he ctx ha ha' hs
 rw [← a14 (fun u h => a8 (s:=U) f h)]
 calc
  _≤∑ I∈U.image f,exp (20*(F.degree:ℝ)^2+2)*weight S₀ a (parameter t) I:= by
   apply a6
   intro I _
   let B:= U.filter fun u => f u=I
   have h₁:∀ u∈B,Angle F u:= fun _ h => (hu _ (a2.mp h).1).1
   have h₂:∀ u∈B,f u=I:= fun _ h => (a2.mp h).2
   have hb:= angle_sum h₁ (fun _ h _ h' => Subtype.ext ((h₂ _ h).trans (h₂ _ h').symm))
   refine le_trans ?_ (a0 hb (weight_nn ha _ _ _))
   rw [Finset.sum_mul]
   exact le_of_eq (a15 rfl fun u h => by
     rw [summand_eq (h₁ _ h),mul_comm (exp (-expansion F u)),← h₂ u h])
  _≤ _:= by
   rw [← mul_sum]
   refine (a1 hh (exp_pos _).le).trans ?_
   rw [← a19,← a19]
   have hl:exp (20*(F.degree:ℝ)^2+2)*big 1 t≤ big 2 t:= by
     rw [big,big,← exp_add,a4]
     refine le_trans ?_ ht
     gcongr
     exact ctx.deg
   exact a0 (a0 hl ctx.Lpos.le)
     (model_pos ..).le
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {g:Motion} {x:ℂ} {s:Segment}
variable {u w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool} {Γ:Finset Motion}
namespace z13
def pairs (o:Bool) (P:Finset ℂ):= P.image (twist o) ×ˢ P
lemma pairs_sub (o:Bool) (P:Finset ℂ):pairs o P⊆pool o P ×ˢ pool o P:=
 fun _ hs => a5.mpr ⟨a29 _ (a5.mp hs).1,
  a42 _ (a5.mp hs).2⟩
lemma pairs_card (o:Bool) (P:Finset ℂ):(pairs o P).card=P.card^2:= by
 rw [pairs,a40,a17 _ (twist_iso o).injective,sq]
lemma pairs_pop (o:Bool) (P:Finset ℂ) (g:Motion):
  Motion.pop (pairs o P) g=Spin.freq o P g:= by
 let f (x:ℂ):= (twist o x,send o g x)
 have hf:Function.Injective f:= fun _ _ h => (twist_iso o).injective (congrArg Prod.fst h)
 have he:matchesOf (pairs o P) g=(dom o P g).image f:= by
  ext s
  constructor
  ·intro hs
   obtain ⟨hs,he⟩:= a2.mp hs
   obtain ⟨h₁,h₂⟩:= a5.mp hs
   obtain ⟨x,hx,hx'⟩:= a11.mp h₁
   have ht:send o g x=s.2:= by rw [send,hx',he]
   exact a11.mpr ⟨x,a2.mpr ⟨hx,ht.symm ▸ h₂⟩,Prod.ext hx' ht⟩
  intro hs
  obtain ⟨x,hx,rfl⟩:= a11.mp hs
  obtain ⟨hx,hx'⟩:= a2.mp hx
  exact a2.mpr ⟨a5.mpr ⟨a8 _ hx,hx'⟩,rfl⟩
 rw [Motion.pop,he,a17 _ hf]
 rfl
lemma freq_sum (o:Bool) (P:Finset ℂ) (hh:∀ g∈Γ,g.u=u):
  ∑ g∈Γ,(Spin.freq o P g:ℝ)≤(P.card:ℝ)^2:= by
 simpa only [pairs_pop,pairs_card,a73] using z206 (pairs o P) Γ u hh
lemma z323 (o:Bool) (P:Finset ℂ) (Γ:Finset Motion) {w:ℂ→ℝ}
  (hw:∀ u,0≤ w u):
  ∑ g∈Γ,w g.u*(Spin.freq o P g:ℝ)≤
   (∑ u∈Γ.image Motion.u,w u)*(P.card:ℝ)^2:= by
 rw [← a14 (fun g h => a8 (s:=Γ) Motion.u h),Finset.sum_mul]
 apply a6
 intro u _
 let B:= Γ.filter fun g => g.u=u
 have h:∀ g∈B,g.u=u:= fun _ h => (a2.mp h).2
 refine le_trans ?_ (a1 (freq_sum o P h) (hw u))
 rw [Finset.mul_sum]
 exact le_of_eq (a15 rfl fun g hg => by rw [h _ hg])
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {X K:ℝ} {k:ℕ} {F:StableField}
variable {u:ℂ} {a b d h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
namespace z13
structure Live (P:Finset ℂ) (F:StableField) (o:Bool) (g:Motion):Prop where
 angle:Angle F g.u
 freq:2≤ Spin.freq o P g
def z4 (P:Finset ℂ) (F:StableField) (θ:ℝ) (o:Bool) (g:Motion):=
 exp (10*θ) < gap F P g.u (Spin.freq o P g) ∨ 1 < markedVol F (tests P F θ) g.u
lemma ordinary (h:¬z4 P F θ o g):
  EFactor F P θ g.u (Spin.freq o P g)≤ exp 2:= by
 unfold z4 at h
 push Not at h
 rw [EFactor,a4,excess,max_eq_left (sub_nonpos.mpr h.1)]
 linarith [h.2]
lemma z286 (d:ℝ) (hs:0≤ X) (hb:0≤ b)
  (h:d≤0 ∨ (d≤ exp (10*θ)/2∧(exp (10*θ) < X ∨ 1 < b))):
  d+5*(excess θ X+2*b)≤ X+parameter θ*b:= by
 have hh:5*excess θ X≤ X/2:= by
  unfold excess
  rcases le_total 0 (X-exp (10*θ)) with h|h
  ·rw [max_eq_right h]; linarith [exp_pos (10*θ)]
  rw [max_eq_left h]; linarith
 unfold parameter
 rcases h with h|⟨h,h'|h'⟩ <;> nlinarith [exp_pos (10*θ)]
set_option maxHeartbeats 1600000 in
lemma damp (ctx:Conditions P F θ) (ha:0≤ a) (hl:Live P F o g)
  (hd:d≤0 ∨ (d≤ exp (10*θ)/2∧z4 P F θ o g)):
  let S₀:= tests P F θ
  let k:= Spin.freq o P g
  discount S₀ a g.u*(k:ℝ)^2*EFactor F P θ g.u k^5≤
   (P.card*exp (15*exp (3*θ)^2-d))*(summand S₀ a (parameter θ) g.u*k):= by
 intro S₀ k
 have h₁:= z286 d (gap_nonneg F P g.u k) (marked_nn F S₀ g.u) hd
 have hb:= freq_cost ctx.room hl.angle hl.freq
 have h₂:(k:ℝ)*EFactor F P θ g.u k^5≤ P.card*
   exp (15*exp (3*θ)^2-d)*exp (parameter θ*markedVol F S₀ g.u)*exp (-charge F g.u):= by
  refine (a0 hb (by unfold EFactor; positivity)).trans ?_
  rw [EFactor,← a20 _ 5,a19,← exp_add,a19,a19,← exp_add,← exp_add]
  refine a1 (a4.mpr ?_) (a69 _)
  push_cast
  unfold S₀ k at*
  linarith only [h₁]
 have h₃:0≤ discount S₀ a g.u*(k:ℝ):= by unfold discount; positivity
 rw [summand]
 linarith only [a1 h₂ h₃]
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {t:ℂ} {C K:ℝ} {F:StableField}
variable {u w:ℂ} {a d h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool} {Γ:Finset Motion}
namespace z13
def base (P:Finset ℂ):= L P.card*P.card^3
lemma base_pos (ctx:Conditions P F θ):0 < base P:=
 mul_pos ctx.Lpos (pow_pos ctx.npos _)
def priceOf (P:Finset ℂ) (F:StableField) (θ a:ℝ) (o:Bool) (g:Motion):=
 discount (tests P F θ) a g.u*(Spin.freq o P g:ℝ)^2*EFactor F P θ g.u (Spin.freq o P g)^5
set_option maxHeartbeats 1600000 in
lemma z17 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {a:ℝ}
   {o:Bool} {Γ:Finset Motion} {d:ℝ},
   Conditions P F t→0≤ a→ a≤1→(∀ g∈Γ,Live P F o g)→
   (∀ g∈Γ,d≤0 ∨ (d≤ exp (10*t)/2∧z4 P F t o g))→
   ∑ g∈Γ,priceOf P F t a o g≤
     base P*model (1-a) (tests P F t)*exp (exp (8*t)-d):= by
 have h₁:∀ᶠ t:ℝ in atTop,15*exp (3*t)^2+exp (2*t)≤ exp (8*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁,abundant,z282] with t h₁ h₂ h₃ P F a o Γ d ctx ha ha' hh hd
 have hl:∀ u∈Γ.image Motion.u,Angle F u∧logN (denom F u).val≤2*L P.card:= by
  intro u h
  obtain ⟨g,hg,rfl⟩:= a11.mp h
  have hv:= hh g hg
  exact ⟨hv.angle,z74 ctx.room (h₂ ctx).scale.ample hv.angle hv.freq⟩
 have h₄:= h₃ ctx ha ha' hl
 let S₀:= tests P F t
 let w:= summand S₀ a (parameter t)
 have h₅:= (z323 o P Γ (w:=w) (summand_nn ha _ _)).trans
  (a0 h₄ (a16 _))
 have hm:= model_pos (1-a) S₀
 have hp:= ctx.Lpos
 have hp':= ctx.npos
 calc
  _≤∑ g∈Γ,P.card*exp (15*exp (3*t)^2-d)*(w g.u*Spin.freq o P g):=
   a6 fun g hg => damp ctx ha (hh _ hg) (hd _ hg)
  _≤ _:= by
   rw [← mul_sum]
   refine (a1 h₅ (by positivity)).trans ?_
   have he:exp (15*exp (3*t)^2-d)*big 2 t≤ exp (exp (8*t)-d):= by
     rw [big,← exp_add,a4]; linarith
   unfold base
   unfold S₀ at hm
   linarith only [a0 he
     (by positivity:0≤ L P.card*P.card^3*model (1-a) (tests P F t))]
set_option maxHeartbeats 1600000 in
lemma z92 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {a:ℝ}
   {o:Bool} {Γ:Finset Motion},
   Conditions P F t→0≤ a→ a≤1→(∀ g∈Γ,Live P F o g)→
   (∑ g∈Γ,priceOf P F t a o g≤ base P*model (1-a) (tests P F t)*big 8 t)∧
   (∑ g∈Γ with z4 P F t o g,priceOf P F t a o g≤
     base P*model (1-a) (tests P F t)*dust 9 t):= by
 have ht:∀ᶠ t:ℝ in atTop,2*(exp (8*t)+exp (9*t))≤ exp (10*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [ht,z17] with t ht h P F a o Γ ctx ha ha' hl
 constructor
 ·simpa only [sub_zero,big] using h ctx ha ha' hl (d:=0) (fun _ _ => Or.inl le_rfl)
 have he:= h ctx ha ha' (o:=o) (Γ:=Γ.filter (z4 P F t o))
  (fun _ hg => hl _ (a2.mp hg).1)
  (d:=exp (10*t)/2) (fun _ hg => Or.inr ⟨le_rfl,(a2.mp hg).2⟩)
 exact he.trans (a1 (a4.mpr (by linarith))
  (mul_pos (base_pos ctx) (model_pos ..)).le)
end z13
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {C:ℝ} {k n:ℕ} {F:StableField}
variable {u:ℂ} {h Z:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool} {Γ:Finset Motion}
open z13
lemma freq_count (o:Bool) (P:Finset ℂ) (g:Motion):Spin.freq o P g≤ P.card:=
 a10 (a13 _ _)
set_option maxHeartbeats 1600000 in
lemma freq_cap (hC:SparseCount C) (hc:0≤ C) (hp:1≤ P.card)
  (hh:∀ g∈Γ,Live P F o g)
  (hz:0 < Z) (hm:∀ g∈Γ,L (Spin.freq o P g)≤ Z):
  ∑ g∈Γ,(Spin.freq o P g:ℝ)^2≤72*C*P.card^3*Z:= by
 obtain rfl|⟨g,hg⟩:= Γ.eq_empty_or_nonempty
 ·rw [a64]; positivity
 have hn:0 < (P.card:ℝ):= by exact_mod_cast hp
 let u:= min (P.card:ℝ) (exp Z)
 have h₀:∀ g∈Γ,2≤ Motion.pop (pairs o P) g∧Motion.pop (pairs o P) g≤ u:= by
  intro g hg
  have h:= (hh g hg).freq
  rw [pairs_pop]
  refine ⟨by exact_mod_cast h,le_min (a70.mpr (freq_count ..)) ?_⟩
  have ht:= a4.mpr (hm _ hg)
  rw [exp_length (by omega:0 < Spin.freq o P g)] at ht
  linarith [a69 (α:=ℝ) (Spin.freq o P g)]
 have h₁:2≤ u:= (h₀ _ hg).1.trans (h₀ _ hg).2
 have h₂:= (hC.band hc (pairs_sub o P) (fun g h => (hh _ h).angle.unit)
  (by norm_num:(2:ℝ)≤2) h₁ h₀).1
 simp only [pairs_pop,pairs_card,a73,sqrt_sq (a69 _)] at h₂
 have h₃:(Spin.pool o P).card≤2*P.card:= (card_union_le ..).trans
  (by rw [two_mul]; exact Nat.add_le_add_left a53 _)
 have h₄:u+(Spin.pool o P).card/2+P.card≤3*P.card:= by
  have ht:((Spin.pool o P).card:ℝ)≤2*P.card:= by exact_mod_cast h₃
  linarith [show u≤ P.card from min_le_left ..]
 have hv:1+log u-log 2≤3*Z:= by
  have h:= (a27 (by linarith:0 < u)).mpr (show u≤ exp Z from min_le_right ..)
  have h':= (hh g hg).freq
  have h'':(1:ℝ)≤ Spin.freq o P g:= by exact_mod_cast (by omega:1≤ Spin.freq o P g)
  linarith [log_two_gt_d9,(log_scale h'').trans (hm _ hg)]
 refine h₂.trans ?_
 rw [show 72*C*P.card^3*Z=8*(C*(3*P.card)*(P.card:ℝ)^2)*(3*Z) by ring]
 exact a25 (by gcongr) hv
  (by linarith [a34 (by norm_num:(0:ℝ) < 2) h₁]) (by positivity)
def qPower (n k:ℕ):= exp (0.9375*(W n-W k))
lemma W_smaller (h:1≤ k) (hl:k≤ n):W k≤ W n:=
 a34 (L_pos h) (L_mono h hl)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {g:Motion} {x:ℂ} {C:ℝ} {m:ℕ} {F:StableField}
variable {h:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool} {Γ:Finset Motion}
open z13
set_option maxHeartbeats 1600000 in
lemma q_slice (hC:SparseCount C) (hc:0≤ C) (hp:1≤ P.card)
  (hh:∀ g∈Γ,Live P F o g) (j:ℕ)
  (hj:∀ g∈Γ,⌊W P.card - W (Spin.freq o P g)⌋₊=j):
  ∑ g∈Γ,qPower P.card (Spin.freq o P g)*(Spin.freq o P g:ℝ)^2≤
   72*C*exp 1*z13.base P*exp (-(1/16))^j:= by
 have hp':= L_pos hp
 have hz:0 < L P.card*exp (-(j:ℝ)):= by positivity
 have hm:∀ g∈Γ,L (Spin.freq o P g)≤ L P.card*exp (-(j:ℝ)):= by
  intro g hg
  have hk:= le_trans (by decide:1≤2) (hh g hg).freq
  have h₁:= W_smaller hk (freq_count o P g)
  have h₂:(j:ℝ)≤ W P.card - W (Spin.freq o P g):= by
   rw [← hj g hg]; exact Nat.floor_le (by linarith)
  rw [← exp_W (L_pos hk),← exp_W hp',← exp_add,a4]
  linarith
 have h₀ (g:Motion) (hg:g∈Γ):qPower P.card (Spin.freq o P g)≤ exp (1+0.9375*j):= by
  rw [qPower,a4,← hj g hg]
  linarith [Nat.lt_floor_add_one (W P.card-W (Spin.freq o P g))]
 have he:= freq_cap hC hc hp hh hz hm
 calc
  _≤∑ g∈Γ,exp (1+0.9375*j)*(Spin.freq o P g:ℝ)^2:=
   a6 fun g hg => a0 (h₀ _ hg) (a16 _)
  _≤ _:= by
   rw [← mul_sum]
   refine (a1 he (exp_pos _).le).trans ?_
   have ha:exp (1+0.9375*j)*exp (-(j:ℝ))=exp 1*exp (-(1/16))^j:= by
     rw [← a20,← exp_add,← exp_add]; congr 1; ring
   unfold z13.base
   linarith only [congrArg (fun x:ℝ => x*(72*C*P.card^3*L P.card)) ha]
def momentCost (C:ℝ):= 72*C*exp 1*exp 16
set_option maxHeartbeats 1600000 in
lemma q_moment (hC:SparseCount C) (hc:0≤ C) (hp:1≤ P.card)
  (hh:∀ g∈Γ,Live P F o g):
  ∑ g∈Γ,qPower P.card (Spin.freq o P g)*(Spin.freq o P g:ℝ)^2≤ momentCost C*z13.base P:= by
 let f (g:Motion):= ⌊W P.card - W (Spin.freq o P g)⌋₊
 let m:= Γ.sup f+1
 have hf:∀ g∈Γ,f g∈range m:= fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
 rw [← a14 hf]
 have hb:1/(exp (1/16)-1)≤16:= by
  rw [a39 (by linarith [a3 (1/16)]:0 < exp (1/16)-1)]
  linarith [a3 (1/16)]
 have hp':0 < z13.base P:= by unfold z13.base; have:= L_pos hp; positivity
 calc
  _≤∑ j∈range m,72*C*exp 1*z13.base P*exp (-(1/16))^j:=
   a6 fun j _ => q_slice hC hc hp (fun _ hg => hh _ (a2.mp hg).1)
     j (fun _ hg => (a2.mp hg).2)
  _≤ _:= by
   rw [← mul_sum,momentCost,a68 _ (exp 16)]
   exact a1
     ((geo_bound (by norm_num:(0:ℝ) < 1/16) m).trans (a4.mpr hb)) (by positivity)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {p:ℂ} {Y K:ℝ} {F:StableField}
variable {Z:ℝ} {j:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {Λ:ℝ}
namespace z12
open z1
namespace z14
open Spin
open z13
set_option maxHeartbeats 1600000 in
lemma logSquares (j:ℕ) (hy:1000≤ Y)
  (ht:PrimeMass.threshold F (delta F.K)≤ Y)
  (hr:∀ p∈S₀,Y < log (primeSize p)∧log (primeSize p)≤2^j*Y):
  ∑ p∈S₀,log (primeSize p)*chance p^2≤ exp (15-Y/2):= by
 induction j generalizing S₀ Y with
 | zero =>
  have he:S₀=∅:= a33.mpr fun p hp => by
   obtain ⟨h₁,h₂⟩:= hr _ hp
   simp only [pow_zero,one_mul] at h₂
   exact h₁.not_ge h₂
  rw [he,a64]; positivity
 | succ j ih =>
  let f (p:Place F.K):= log (primeSize p)≤2*Y
  have hb:∀ p∈S₀.filter f,Y≤ log (primeSize p)∧log (primeSize p)≤2*Y:=
   fun p hp => ⟨(hr _ (a2.mp hp).1).1.le,(a2.mp hp).2⟩
  have bl:Block (S₀.filter f) Y:=
   ⟨hy,hb,vol_band le_rfl (by linarith) ht hb⟩
  have hd:∀ p∈S₀.filter (fun p => ¬f p),
     2*Y < log (primeSize p)∧log (primeSize p)≤2^j*(2*Y):= by
   intro p hp
   rw [← a19,← pow_succ]
   exact ⟨a65 (a2.mp hp).2,(hr _ (a2.mp hp).1).2⟩
  rw [← a18 S₀ f]
  have he:exp (15-2*Y/2)≤ exp (14-Y/2):= a4.mpr (by linarith)
  have hlog:∑ p∈S₀.filter f,log (primeSize p)*chance p^2≤ exp (14-Y/2):= by
   have h₁:2*Y≤ exp (Y/2):= by
     nlinarith [quadratic_le_exp_of_nonneg (show 0≤ Y/2 by linarith)]
   refine (a6 fun p hp =>
     a0 ((hb p hp).2.trans h₁) (a16 (chance p))).trans ?_
   rw [← mul_sum]
   refine (a1 bl.squares (exp_pos _).le).trans ?_
   rw [← exp_add,a4]; linarith
  refine (a24 hlog (ih (by linarith) (by linarith) hd)).trans ?_
  rw [show 15-Y/2=14-Y/2+1 by ring,exp_add]
  nlinarith [a3 1,exp_pos (14-Y/2)]
lemma log_square (hi:Interval S₀ Λ Y) (hl:0≤Λ):
  ∑ p∈S₀,log (primeSize p)*chance p^2≤ exp (15-Y/2):= by
 obtain ⟨j,_,hj⟩:= hi.depth hl
 exact logSquares _ hi.start hi.good hj
lemma z220 (hi:Interval S₀ Λ Y) (hz:Y≤ Z):
  model 0.75 (raiseTo S₀ Z)≤ model 0.75 S₀*exp 13*Z:= by
 have hy:= hi.start
 have hl:= low_end hi hz
 have hv:volume (lowEnd S₀ Z)+volume (raiseTo S₀ Z)=volume S₀:= by
  simpa only [volume,lowEnd,raiseTo,not_le] using
   a18 S₀ (fun p => log (primeSize p)≤ Z) chance
 have h₁:= a63 (show 1≤ Y by linarith)
 have h₂:= a63 (show 1≤ Z by linarith)
 have hz':0 < Z:= by linarith
 have he:-(0.75*volume (raiseTo S₀ Z))≤ -(0.75*volume S₀)+13+log Z:= by linarith
 simpa only [model,exp_add,exp_log hz'] using a4.mpr he
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {D:Finset Segment} {p:ℂ} {s:Segment} {H Y K:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
open z13
set_option maxHeartbeats 1600000 in
lemma last_one (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ht:Paired F S₀) (hp:p₀∈S₀):
  ∑ s∈P ×ˢ P with Double F s p₀,value F 0.75 (raiseTo S₀ (log (primeSize p₀))) s≤
   model 0.75 S₀*P.card^2*exp (13+71*H^2)*(log (primeSize p₀)*chance p₀^2):= by
 let A:= pair F p₀
 let B:= raiseTo S₀ (log (primeSize p₀))
 have hb:B⊆S₀:= a13 _ _
 have hs:A⊆S₀:= pair_sub ht hp
 obtain ⟨he,he',hn⟩:= pair_value (ht.moved _ hp)
 have hi:logN (packet A 1).val≤ L P.card/32:= by
  rw [packet_log,he]
  have h:= (hr p₀ hp).2
  unfold limit at h
  have h':0≤ L P.card:= le_trans (by positivity) hh
  linarith
 have hf:Free (packet A 1) B:= by
  apply z194
  refine disjoint_left.mpr ?_
  intro q hq hh'
  have hl:log (primeSize p₀) < log (primeSize q):= (a2.mp hh').2
  rcases mem_insert.mp hq with rfl|hj
  ·rw [F.mirror.size] at hl; exact lt_irrefl _ hl
  rw [mem_singleton.mp hj] at hl; exact lt_irrefl _ hl
 have hu:= value_test rm hh hy (hr.mono hb) (by norm_num:(0:ℝ)≤0.75)
  (by norm_num) hi hf
 have hm:= z220 (rm.interval hy hr) (hr _ hp).1.le
 refine le_trans ?_ (hu.trans ?_)
 ·rw [a35]
  apply a6
  intro s hs'
  split_ifs with hd
  ·have h:rm.test (packet A 1) s=1:= by
     apply if_pos
     apply Ideal.dvd_span_singleton.mp
     apply packet_iff.mpr
     intro q hq
     rw [pow_one]
     have h':Hit F s q:= by
      rcases mem_insert.mp hq with rfl|hj
      ·exact hd.2
      rw [mem_singleton.mp hj]
      exact hd.1
     exact hit_dvd rm hy (hr _ (hs hq)).1 hs' h'
   rw [h,one_mul]
  exact a12 (rm.z298 ..) (val_nonneg _ (by norm_num) _ _)
 rw [hn,exp_add]
 exact (a0 (a0
  (a0 hm (by positivity)) (exp_pos _).le)
  (a16 _)).trans (le_of_eq (by ring))
def surcharge (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):=
 ∑ p∈S₀ with Double F s p,value F 0.75 (raiseTo S₀ (log (primeSize p))) s
lemma z288 (F:StableField) (S₀:Finset (Place F.K)) (s:Segment):
  0≤ surcharge F S₀ s:= a51 fun _ _ => val_nonneg _ (by norm_num) _ _
lemma z287 (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (ht:Paired F S₀) (hd:D⊆P ×ˢ P):
  ∑ s∈D,surcharge F S₀ s≤ model 0.75 S₀*P.card^2*exp (-Y/3):= by
 have hl:0≤ L P.card:= le_trans (by positivity) hh
 have hw:= model_pos 0.75 S₀
 refine (a7 hd (fun _ _ _ => z288 ..)).trans ?_
 unfold surcharge
 simp only [a35]
 rw [sum_comm]
 have hs:= a6 fun p hp => last_one rm hh hy hr ht hp
 simp only [a35] at hs
 apply hs.trans
 rw [← mul_sum,a19]
 apply a1 _ (by positivity)
 refine (a1 (log_square (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
 rw [← exp_add,a4]
 unfold High at hy
 nlinarith [rm.min,a16 (H^2-4)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {p t z:ℂ} {s:Segment} {c:z0} {H K:ℝ} {F:StableField}
variable {u:ℂ} {b h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {p₀:Place F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
open z13
set_option maxHeartbeats 1600000 in
lemma z64 {b:ℝ}
  (h:∀ T⊆S₀,Paired F T→ Single F T s→ b≤ value F 0.75 T s)
  (ht:Paired F S₀):
  b≤ value F 0.75 S₀ s+surcharge F S₀ s:= by
 by_cases hn:Single F S₀ s
 ·exact (h _ (Subset.refl _) ht hn).trans (a31 (z288 ..))
 have he:(S₀.filter (Double F s)).Nonempty:= by
  unfold Single at hn
  push Not at hn
  obtain ⟨p,hp,hd⟩:= hn
  exact ⟨p,a2.mpr ⟨hp,hd⟩⟩
 obtain ⟨p,hp,hm⟩:= exists_max_image (S₀.filter (Double F s)) (fun q => log (primeSize q)) he
 have h₁:Paired F (raiseTo S₀ (log (primeSize p))):= by
  refine ⟨fun q hq => a2.mpr ⟨ht.stable _ (a2.mp hq).1,?_⟩,
   fun _ hq => ht.moved _ (a2.mp hq).1⟩
  rw [F.mirror.size]; exact (a2.mp hq).2
 have h₂:Single F (raiseTo S₀ (log (primeSize p))) s:= by
  intro q hq hd
  exact (hm q (a2.mpr ⟨(a2.mp hq).1,hd⟩)).not_gt (a2.mp hq).2
 refine (h _ (a13 _ _) h₁ h₂).trans ?_
 apply le_add_of_nonneg_of_le (val_nonneg _ (by norm_num) _ _)
 exact single_le_sum (f:=fun p => value F 0.75 (raiseTo S₀ (log (primeSize p))) s)
  (fun _ _ => val_nonneg _ (by norm_num) _ _) hp
set_option maxHeartbeats 1600000 in
lemma z234 (rm:Room P F H) (hc:c∈All P) (o:Bool)
  (ha:Balanced F H (move o c).u r₀) (hu:Angle F (move o c).u) (z:ℂ)
  (he:∀ p∈T₀,3*H < log (primeSize p)∧step F (move o c).u p=0)
  (ht:Paired F T₀) (hp:p₀∈T₀)
  (hs:Single F T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1)):
  score F (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1) p₀≤
   debt F (move (!o) c).u (F.mirror.act p₀):= by
 let t:= Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1
 have hn:= z314 (z160.mp hc).1
 have ho:= vec_in rm (off_sub _ (z160.mp hc).1)
 have ht':vec t≠0:= by
  rw [show vec t=r₀*twist o (vec c.1) from z233 ..]
  exact a32 ha.ne (twist_ne hn _)
 rw [score]
 split_ifs with hh
 ·have h₁:= hh.resolve_left ht'
  have h₂:¬1≤ step F (vec t) (F.mirror.act p₀):= fun h => hs p₀ hp ⟨hh,Or.inr h⟩
  have hm:= he _ (ht.stable p₀ hp)
  have hm':= hm.2
  rw [step_move rm hc] at hm'
  rw [z231 ha hu ho hn (he _ hp).1 (he _ hp).2] at h₁
  unfold t at h₂
  rw [z231 ha hu ho hn hm.1 hm.2] at h₂
  have hr:z236 F (!o) (F.mirror.act p₀)=z236 F o p₀:= by
   cases o
   ·exact F.mirror.inv _
   rfl
  rw [debt,step_move rm hc,hr,if_pos (by omega)]
 exact Nat.zero_le _
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {p z:ℂ} {s:Segment} {c:z0} {K:ℝ} {k:ℕ} {F:StableField}
variable {u:ℂ} {h T:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
variable {r₀:ℂ}
open z13
def rawTotal (P:Finset ℂ) (F:StableField) (S₀:Finset (Place F.K))
  (D:Finset Segment) (o:Bool) (g:Motion):=
 ∑ c∈fiber o (raw P D) g,z70 F S₀ (!o) c
lemma raw_le (P:Finset ℂ) (D:Finset Segment) (o:Bool) (g:Motion):
  rawTotal P F S₀ D o g≤ z182 P D o g:= by
 refine (a6 (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
 rw [a30,nsmul_eq_mul,mul_one]
 exact le_rfl
set_option maxHeartbeats 1600000 in
lemma z225 (ctx:Conditions P F θ) (h:Abundant P F θ)
  (ha:Balanced F (exp (3*θ)) g.u r₀) (hu:Angle F g.u) (o:Bool) (k:ℕ) (z:ℂ):
  rawTotal P F (tests P F θ) D o g≤
   ∑ s∈(drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
     (value F 0.75 (localTests F P θ g.u k) s+surcharge F (localTests F P θ g.u k) s):= by
 have hi:= z230 o ha.ne z
 have hs:(fiber o (raw P D) g).image Prod.fst⊆drawn o g D:= by
  intro s hs
  obtain ⟨c,hc,rfl⟩:= a11.mp hs
  obtain ⟨hca,hcg⟩:= mem_fiber.mp hc
  rw [← hcg]
  exact raw_drawn hca _
 rw [a67 (hi.prodMap hi).injOn]
 refine le_trans ?_ (a7 hs
  (fun _ _ _ => add_nonneg (val_nonneg _ (by norm_num) _ _) (z288 ..)))
 rw [a67 (source_inj (raw_sub _ _) _ _)]
 apply a6
 intro c hc
 obtain ⟨hc',rfl⟩:= mem_fiber.mp hc
 refine z64 ?_ (z151 hu P θ k)
 intro T hb ht hx
 have he:∀ p∈T,3*exp (3*θ) < log (primeSize p)∧step F (move o c).u p=0:= by
  intro p hp
  obtain ⟨hp,_,_,he⟩:= window_iff.mp (hb hp)
  have h₁:= (test_range F P θ p hp).1
  have h₂:= test_high h
  unfold High at h₂
  have hm:= ctx.room.min
  refine ⟨?_,he⟩
  nlinarith [a16 (exp (3*θ)^2-1)]
 rw [z70,Zed,value_eq,show (1:ℝ)-0.75=0.25 by norm_num]
 apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
 rw [count_hits,z34 (z299 ..) true]
 have ht':T⊆tests P F θ:= hb.trans (a13 _ _)
 exact (a6 (g:=fun p => debt F (move (!o) c).u (z236 F true p))
  (fun _ hp => z234 ctx.room (raw_sub _ _ hc') o ha hu z he ht hp hx)).trans
   (a7 ht' fun _ _ _ => Nat.zero_le _)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P V U:Finset ℂ} {D E:Finset Segment} {g:Motion} {t z:ℂ} {s:Segment} {C H:ℝ} {k r:ℕ} {F:StableField}
variable {u:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
set_option maxHeartbeats 1600000 in
lemma raw_sieve (ctx:Conditions P F θ) (hd:LargeFamily P θ D)
  (h:Abundant P F θ) (hu:Angle F g.u) (hf:2≤ Spin.freq o P g)
  (hl:lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))):
  let k:= Spin.freq o P g
  rawTotal P F (tests P F θ) D o g≤ model 0.75 (localTests F P θ g.u k)*
   (2*(1.05*(drawn o g D).card+
     big 200 θ*big 200 θ*(exp (-lowerCut F P θ g.u k/3)*k^2))):= by
 intro k
 obtain ⟨z,hz⟩:= z82 hf
 obtain ⟨r,ha⟩:= z24 ctx.room g.u
 let f:= recenter o r z
 have hi:= z230 o ha.ne z
 let U:= (dom o P g).image f
 let E:= (drawn o g D).image (Prod.map f f)
 have hsub:E⊆U ×ˢ U:= by
  intro t ht
  obtain ⟨s,hs,rfl⟩:= a11.mp ht
  obtain ⟨hx,hy⟩:= a5.mp (drawn_sub hd.sub hs)
  exact a5.mpr ⟨a8 _ hx,a8 _ hy⟩
 have he:U.card=k:= a17 _ hi
 have he':E.card=(drawn o g D).card:= a17 _ (hi.prodMap hi)
 have hbox:DomainBox F P (exp (3*θ)) g.u U:= z227 ctx.room ha hu hz hf
 obtain ⟨rm⟩:= hbox.room ctx.room
 have hra:Range (localTests F P θ g.u k) (L U.card) (lowerCut F P θ g.u k):= by
  rw [he]; exact z327 _ _ _ _ _
 have hh:Ample U (5*exp (3*θ)+gap F P g.u U.card):= by
  rw [Ample,he]; exact (z226 hl).1
 have hy:High (5*exp (3*θ)+gap F P g.u U.card) (lowerCut F P θ g.u k):= by
  rw [he]; exact inner_high _ _ _ (exp_pos _).le
 have ht:Local.Tiled E (big 200 θ*big 200 θ):=
  z123 hi (z193 _ hd.tiled hd.tiled)
 have hv:= (z304 rm hh hy hra (by norm_num:(0:ℝ)≤0.75)
  (by norm_num) ht hsub).upper
 rw [he,he'] at hv
 have hw:= z287 rm hh hy hra (z151 hu P θ k) hsub
 rw [he] at hw
 refine (z225 ctx h ha hu o k z).trans ?_
 rw [a28]
 have hb:1≤ big 200 θ:= a37.mpr (exp_pos _).le
 have h₁:= one_le_mul_of_one_le_of_one_le hb hb
 have h₂:= (model_pos 0.75 (localTests F P θ g.u k)).le
 have h₃:(0:ℝ)≤(drawn o g D).card:= a69 _
 linarith only [hv,hw,a12 h₂ h₃,a0 h₁
  (a12 h₂ (a12 (exp_pos (-lowerCut F P θ g.u k/3)).le (a16 (k:ℝ))))]
set_option maxHeartbeats 1600000 in
lemma raw_bound [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→∀ {g:Motion},Angle F g.u→
   ∀ {o:Bool},2≤ Spin.freq o P g→
   let k:= Spin.freq o P g
   rawTotal P F (tests P F t) D o g≤
     model 0.75 (tests P F t)*exp 24*
      (qFactor P.card k*EFactor F P t g.u k*
       (z182 P D o g+dust 999 t*(k:ℝ)^2)):= by
 filter_upwards [abundant,q_model,errors] with t ha hq he P F D ctx hd g hu o hf
 intro k
 have hk:1≤ k:= le_trans (by decide) hf
 have hl:k≤ P.card:= a10 (a13 _ _)
 have hh:= hq ctx hu hk hl
 let C:= z182 P D o g
 let V:= C+dust 999 t*(k:ℝ)^2
 have hc:0≤ C:= occ_nn ..
 have hv:C≤ V:= a31 (a12 (exp_pos _).le (a16 _))
 have hx:= hc.trans hv
 have h₁:rawTotal P F (tests P F t) D o g≤
   model 0.75 (localTests F P t g.u k)*(8*V):= by
  rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
  ·rw [z267 h,model,volume,a64,mul_zero,neg_zero,exp_zero,one_mul]
   exact (raw_le P D o g).trans (by change C≤ _; linarith)
  refine (raw_sieve ctx hd (ha ctx) hu hf h).trans ?_
  apply a1 _ (model_pos ..).le
  have hn:((drawn o g D).card:ℝ)≤ C+k:= by
   unfold C z182
   exact_mod_cast drawn_size hd.sub o hu.unit
  rw [show 8*V=2*(4*V) by ring]
  exact a1 (he hk (z226 h).2 (z129 _ _ _) hc hn)
   (by norm_num)
 refine (h₁.trans (a0 hh (by positivity))).trans ?_
 have hq₁:= z216 P.card k
 have hq₂:0 < EFactor F P t g.u k:= exp_pos _
 have hq₃:= model_pos 0.75 (tests P F t)
 have h₂:exp 21*8≤ exp 24:= by
  rw [show (24:ℝ)=21+3 by norm_num,exp_add]
  exact a1
   (by linarith [quadratic_le_exp_of_nonneg (by norm_num:(0:ℝ)≤3)]) (exp_pos _).le
 change _≤ _*(qFactor P.card k*EFactor F P t g.u k*V)
 linarith only [a0 h₂
  (by positivity:0≤ model 0.75 (tests P F t)*qFactor P.card k*EFactor F P t g.u k*V)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {s:Segment} {c:z0} {F:StableField}
variable {v w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
def motions (P:Finset ℂ) (D:Finset Segment) (o:Bool):= (raw P D).image (move o)
lemma z168 (ctx:Conditions P F θ) (hg:g∈motions P D o):
  Live P F o g:= by
 obtain ⟨c,hc,rfl⟩:= a11.mp hg
 have h:= raw_sub _ _ hc
 exact ⟨z19 ctx.room ctx.nonreal h o,freq_two o h⟩
lemma occ_le (P:Finset ℂ) (D:Finset Segment) (o:Bool) (g:Motion):
  z182 P D o g≤(Spin.freq o P g:ℝ)^2:= by
 have hs:(fiber o (raw P D) g).image Prod.fst⊆dom o P g ×ˢ dom o P g:= by
  intro s hs
  obtain ⟨c,hc,rfl⟩:= a11.mp hs
  obtain ⟨hca,rfl⟩:= mem_fiber.mp hc
  exact drawn_sub (show D ∩ P.offDiag⊆P ×ˢ P from
   inter_subset_right.trans (off_sub _))
   (raw_drawn (P:=P) (D:=D ∩ P.offDiag) (by simpa [raw] using hca) _)
 have h:= a10 hs
 rw [a57 (source_inj (raw_sub _ _) _ _),a40,← sq] at h
 unfold z182 Spin.freq
 exact_mod_cast h
lemma z281 (P:Finset ℂ) (D:Finset Segment) (o:Bool) (w:z0→ℝ):
  ∑ g∈motions P D o,∑ c∈fiber o (raw P D) g,w c=∑ c∈raw P D,w c:=
 a14 (fun _ hc => a8 (move o) hc) w
lemma z68 (P:Finset ℂ) (D:Finset Segment) (o:Bool) (v:Motion→ℝ):
  ∑ g∈motions P D o,v g*z182 P D o g=∑ c∈raw P D,v (move o c):= by
 refine Eq.trans ?_ (z281 P D o (fun c => v (move o c)))
 apply a15 rfl
 intro g hg
 rw [a15 rfl (show ∀ c∈fiber o (raw P D) g,v (move o c)=v g from
  fun c hc => congrArg v (mem_fiber.mp hc).2),a30,nsmul_eq_mul,mul_comm]
 rfl
lemma sum_occ (P:Finset ℂ) (D:Finset Segment) (o:Bool):
  ∑ g∈motions P D o,z182 P D o g=(raw P D).card:= by
 simpa using z68 P D o (fun _ => (1:ℝ))
def demand (P:Finset ℂ) (D:Finset Segment) (θ:ℝ) (o:Bool) (g:Motion):=
 z182 P D o g+dust 999 θ*(Spin.freq o P g:ℝ)^2
lemma demand_nn (P:Finset ℂ) (D:Finset Segment) (θ:ℝ) (o:Bool) (g:Motion):
  0≤ demand P D θ o g:=
 add_nonneg (occ_nn ..) (a12 (exp_pos _).le (a16 _))
lemma demand_le (P:Finset ℂ) (D:Finset Segment) (θ:ℝ) (o:Bool) (g:Motion):
  demand P D θ o g≤2*(Spin.freq o P g:ℝ)^2:= by
 rw [demand,two_mul]
 exact a24 (occ_le ..) (a26 (a16 _)
  (a47.mpr (neg_nonpos.mpr (exp_pos _).le)))
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A B:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {C:ℝ} {F:StableField}
variable {u:ℂ} {a h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool} {Γ:Finset Motion}
open z13
def tax (P:Finset ℂ) (F:StableField) (D:Finset Segment) (θ a:ℝ) (o:Bool)
  (g:Motion):=
 discount (tests P F θ) a g.u*EFactor F P θ g.u (Spin.freq o P g)^5*demand P D θ o g
set_option maxHeartbeats 1600000 in
lemma tax_bound (ha:0≤ a) (D:Finset Segment) (P:Finset ℂ)
  (F:StableField) (θ:ℝ) (o:Bool) (g:Motion):
  tax P F D θ a o g≤ exp 10*(discount (tests P F θ) a g.u*z182 P D o g)+
   (if z4 P F θ o g then priceOf P F θ a o g else 0)+
   dust 999 θ*priceOf P F θ a o g:= by
 let A:= discount (tests P F θ) a g.u
 let B:= EFactor F P θ g.u (Spin.freq o P g)
 have ha':0≤ A:= pow_nonneg ha _
 have hb:0 < B:= exp_pos _
 have ho:= occ_nn P D o g
 have he:tax P F D θ a o g=A*B^5*z182 P D o g+
   dust 999 θ*priceOf P F θ a o g:= by
  unfold tax demand priceOf A B
  ring
 rw [he]
 apply add_le_add_left
 split_ifs with h
 ·refine le_add_of_nonneg_of_le (by change 0≤ exp 10*(A*_); positivity) ?_
  refine (a1 (occ_le ..) (by positivity:0≤ A*B^5)).trans_eq ?_
  unfold A B priceOf; ring
 rw [add_zero]
 have he':B^5≤ exp 10:= by
  refine (a9 hb.le (z13.ordinary h) 5).trans ?_
  rw [← a20,a4]; norm_num
 change _≤ exp 10*(A*_)
 linarith only [a0 he' (a12 ha' ho)]
set_option maxHeartbeats 1600000 in
lemma tax_sum [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {a:ℝ}
   {o:Bool} {Γ:Finset Motion},
   Conditions P F t→0≤ a→ a≤1→(∀ g∈Γ,Live P F o g)→∀ D:Finset Segment,
   ∑ g∈Γ,tax P F D t a o g≤
     exp 10*(∑ g∈Γ,discount (tests P F t) a g.u*z182 P D o g)+
     z13.base P*model (1-a) (tests P F t)*exp (-(100000000*t)):= by
 have h₁:∀ᶠ t:ℝ in atTop,100000000*t+1≤ exp (9*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂:∀ᶠ t:ℝ in atTop,100000000*t+exp (8*t)+1≤ exp (999*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁,h₂,z92] with t h₁ h₂ h P F a o Γ ctx ha ha' hl D
 obtain ⟨hs,he⟩:= h ctx ha ha' hl
 have hw:= model_pos (1-a) (tests P F t)
 have hb:= base_pos ctx
 have hh:dust 9 t+dust 999 t*big 8 t≤ exp (-(100000000*t)):= by
  unfold dust big
  rw [← exp_add]
  have h₃:exp (-(100000000*t))=exp (-(100000000*t)-1)*exp 1:= by
   rw [← exp_add,sub_add_cancel]
  rw [h₃]
  nlinarith only [exp_pos (-(100000000*t)-1),a3 1,
   a4.mpr (show -exp (9*t)≤ -(100000000*t)-1 by linarith),
   a4.mpr (show -exp (999*t)+exp (8*t)≤ -(100000000*t)-1 by linarith)]
 refine (a6 fun g _ => tax_bound ha D P F t o g).trans ?_
 rw [a28,a28,← a35,← mul_sum,← mul_sum,add_assoc]
 apply add_le_add_right
 linarith only [he,a1 hs (by exact (exp_pos _).le:0≤ dust 999 t),
  a1 hh (a12 hb.le hw.le)]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {C X:ℝ} {k m n:ℕ} {F:StableField}
variable {u:ℂ} {e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
set_option maxHeartbeats 1600000 in
lemma z329 {e m:ℝ} (he:0≤ e) (hm:0≤ m) (hk:m≤2*(k:ℝ)^2)
  (X:ℝ) (n:ℕ):
  qFactor n k*e*m≤
   2*exp (-X)*(qPower n k*(k:ℝ)^2)+exp (4*X)*(e^5*m):= by
 have hq:= z216 n k
 have hp:0 < qPower n k:= exp_pos _
 rcases le_total e (exp (-X+0.1875*(W n-W k))) with h|h
 ·apply le_add_of_le_of_nonneg _ (by positivity)
  have hh:qFactor n k*exp (-X+0.1875*(W n-W k))=exp (-X)*qPower n k:= by
   rw [qPower,qFactor,← exp_add,← exp_add]; congr 1; ring
  refine (a25 (a1 h hq.le) hk hm (by positivity)).trans_eq ?_
  rw [hh]; ring
 apply le_add_of_nonneg_of_le (by positivity)
 have hh:qFactor n k≤ exp (4*X)*e^4:= by
  refine le_trans ?_ (a1 (a9 (exp_pos _).le h 4)
   (exp_pos _).le)
  rw [qFactor,← a20,← exp_add,a4]
  push_cast; linarith
 linarith only [a0 hh (a12 he hm)]
def Scarce (P:Finset ℂ) (D:Finset Segment) (θ:ℝ):=
 ((raw P D).card:ℝ)≤ z13.base P*exp (-(60000000*θ))
set_option maxHeartbeats 1600000 in
lemma tax_one [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ Scarce P D t→∀ o:Bool,
   ∑ g∈motions P D o,
     EFactor F P t g.u (Spin.freq o P g)^5*demand P D t o g≤
     z13.base P*exp (-(59000000*t)):= by
 filter_upwards [tax_sum,eventually_ge_atTop (1:ℝ)] with t h ht P F D ctx hd o
 have hh:= h ctx (by norm_num:(0:ℝ)≤1) le_rfl
  (fun g hg => z168 (D:=D) (o:=o) ctx hg) D
 simp only [tax,discount,one_pow,one_mul,sum_occ,sub_self,model,zero_mul,neg_zero,
  exp_zero,mul_one] at hh
 apply hh.trans
 refine (add_le_add_left (a1 hd (exp_pos _).le) _).trans ?_
 have hb:= base_pos ctx
 have he:exp 10*exp (-(60000000*t))+exp (-(100000000*t))≤ exp (-(59000000*t)):= by
  rw [← exp_add,show -(59000000*t)=-(59000000*t)-1+1 by ring,exp_add _ 1]
  nlinarith only [exp_pos (-(59000000*t)-1),a3 1,
   a4.mpr (show 10+ -(60000000*t)≤ -(59000000*t)-1 by linarith),
   a4.mpr (show -(100000000*t)≤ -(59000000*t)-1 by linarith)]
 linarith only [a1 he hb.le]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {c:z0} {C:ℝ} {F:StableField}
variable {u:ℂ} {e h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
lemma sum_cost {C:ℝ}:
  ∀ᶠ t:ℝ in atTop,2*exp (-(9000000*t))*C+
   exp (4*(9000000*t))*exp (-(59000000*t))≤ exp (-(8000000*t)):= by
 have h:∀ᶠ t:ℝ in atTop,2*C+1≤ exp (1000000*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht
 have he:exp (4*(9000000*t))*exp (-(59000000*t))≤ exp (-(9000000*t)):= by
  rw [← exp_add,a4]; linarith
 rw [show -(8000000*t)=1000000*t+ -(9000000*t) by ring,exp_add]
 linarith only [he,a0 h (exp_pos (-(9000000*t))).le]
set_option maxHeartbeats 1600000 in
lemma z167 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ Scarce P D t→∀ o:Bool,
   ∑ g∈motions P D o,
     qFactor P.card (Spin.freq o P g)*EFactor F P t g.u (Spin.freq o P g)*
      demand P D t o g≤ z13.base P*exp (-(8000000*t)):= by
 obtain ⟨C,hc,hC⟩:= (Fact.out:(∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C))
 filter_upwards [tax_one,sum_cost (C:=momentCost C)] with t h hs P F D ctx hd o
 have hh:= h ctx hd o
 have hq:= q_moment hC (by linarith) (le_trans (by decide) ctx.many)
  (fun g hg => z168 (D:=D) (o:=o) ctx hg)
 have hb:= base_pos ctx
 refine (a6 fun g _ => z329 (e:=EFactor F P t g.u (Spin.freq o P g))
  (exp_pos _).le (demand_nn P D t o g) (demand_le ..) (9000000*t) P.card).trans ?_
 rw [a28,← mul_sum,← mul_sum]
 refine (a24 (a1 hq (by positivity))
  (a1 hh (exp_pos _).le)).trans ?_
 linarith only [a1 hs hb.le]
set_option maxHeartbeats 1600000 in
lemma z263 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→ Scarce P D t→∀ o:Bool,
   ∑ c∈raw P D,z70 F (tests P F t) o c≤
     z13.base P*model 0.75 (tests P F t)*exp (-(7000000*t)):= by
 filter_upwards [z167,raw_bound,eventually_ge_atTop (1:ℝ)] with t hm hr ht P F D ctx hd hs o
 have hb:= base_pos ctx
 have hw:= model_pos 0.75 (tests P F t)
 have hh:= hm ctx hs (!o)
 have hx:∑ g∈motions P D (!o),rawTotal P F (tests P F t) D (!o) g =
   ∑ c∈raw P D,z70 F (tests P F t) o c:= by
  simp only [rawTotal,Bool.not_not,z281]
 rw [← hx]
 refine (a6 fun g hg => hr ctx hd (z168 ctx hg).angle
  (z168 ctx hg).freq).trans ?_
 rw [← mul_sum]
 refine (a1 hh (by positivity)).trans ?_
 have he:exp 24*exp (-(8000000*t))≤ exp (-(7000000*t)):= by
  rw [← exp_add,a4]; linarith
 linarith only [a1 he (mul_pos hb hw).le]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {C:ℝ} {k n:ℕ} {F:StableField}
variable {u:ℂ} {a h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
lemma large_q (hn₀:0 < n) (hk:2≤ k) (h:√(n:ℝ)≤ k):qFactor n k≤ exp 2:= by
 have hp:(2:ℝ)≤ k:= by exact_mod_cast hk
 have hl:0 < L k:= Real.log_pos (by linarith)
 have he:L n≤2*L k:= by
  apply a4.mp
  rw [two_mul,exp_add,exp_length (by omega:0 < k)]
  rw [exp_length hn₀]
  nlinarith [sq_sqrt (a69 n),sqrt_nonneg (n:ℝ)]
 have hw:W n≤2+W k:= by
  apply a4.mp
  rw [W,W,exp_add,exp_log hl]
  have hn':(1:ℝ)≤ n:= by exact_mod_cast (show 1≤ n by omega)
  rw [exp_log (show 0 < L n from Real.log_pos (by linarith))]
  exact he.trans (a0 (by linarith [a3 2]) hl.le)
 exact a4.mpr (by linarith)
set_option maxHeartbeats 1600000 in
lemma z293 [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→ Scarce P D t→∀ o:Bool,
   ∑ g∈motions P D o,tax P F D t 0.25 o g≤
     z13.base P*model 0.75 (tests P F t)*exp (-(6000000*t)):= by
 filter_upwards [tax_sum,z263,eventually_ge_atTop (1:ℝ)]
  with t h hs ht P F D ctx hd hlow o
 have hh:= h ctx (a:=0.25) (by norm_num) (by norm_num)
  (fun g hg => z168 (D:=D) (o:=o) ctx hg) D
 rw [show (1:ℝ)-0.25=0.75 by norm_num] at hh
 have he:= z68 P D o (fun g => discount (tests P F t) 0.25 g.u)
 apply hh.trans
 refine (add_le_add_left (a1 (he.le.trans (hs ctx hd hlow o))
  (exp_pos _).le) _).trans ?_
 have hd':exp 10*exp (-(7000000*t))+exp (-(100000000*t))≤ exp (-(6000000*t)):= by
  rw [← exp_add,show -(6000000*t)=-(6000000*t)-1+1 by ring,exp_add _ 1]
  nlinarith only [exp_pos (-(6000000*t)-1),a3 1,
   a4.mpr (show 10+ -(7000000*t)≤ -(6000000*t)-1 by linarith),
   a4.mpr (show -(100000000*t)≤ -(6000000*t)-1 by linarith)]
 linarith only [a1 hd'
  (mul_pos (base_pos ctx) (model_pos 0.75 (tests P F t))).le]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A:Finset ℂ} {D:Finset Segment} {g:Motion} {c:z0} {K:ℝ} {k:ℕ} {F:StableField}
variable {u w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
def Heavy (P:Finset ℂ) (o:Bool) (c:z0):=
 √(P.card:ℝ)≤ Spin.freq o P (move o c)
lemma z104 (hd:D⊆P ×ˢ P) (o:Bool) (w:z0→ℝ):
  ∑ c∈family P F S₀ D with Heavy P o c,w c =
   ∑ g∈motions P D o,∑ c∈fiber o (family P F S₀ D) g with Heavy P o c,w c:= by
 simp only [a35]
 symm
 exact a14 (fun c hc => a8 (move o) (family_sub hd hc)) _
set_option maxHeartbeats 1600000 in
lemma z118 (ctx:Conditions P F θ) (ha:Abundant P F θ) (hd:D⊆P ×ˢ P)
  (hl:Live P F o g)
  (h:crossTotal P F (tests P F θ) D o g≤
     model 0.75 (tests P F θ)*exp 23*
      (qFactor P.card (Spin.freq o P g)*EFactor F P θ g.u (Spin.freq o P g)*
       demand P D θ o g)):
  ∑ c∈fiber o (family P F (tests P F θ) D) g with Heavy P o c,amount F (tests P F θ) c≤
   model 0.75 (tests P F θ)*exp 25*tax P F D θ 0.25 o g:= by
 let S₀:= tests P F θ
 let A:= family P F S₀ D
 let k:= Spin.freq o P g
 have hm:= model_pos 0.75 S₀
 have hz:0 < discount S₀ 0.25 g.u:= zed_pos ..
 have he:0 < EFactor F P θ g.u k:= exp_pos _
 have hn:= demand_nn P D θ o g
 by_cases hk:√(P.card:ℝ)≤ k
 ·have heq:∑ c∈fiber o A g with Heavy P o c,amount F S₀ c =
     discount S₀ 0.25 g.u*crossTotal P F S₀ D o g:= by
   rw [crossTotal,mul_sum,a35]
   apply a15 rfl
   intro c hc
   obtain ⟨hc,hg⟩:= mem_fiber.mp hc
   obtain ⟨h₁,h₂,_⟩:= z160.mp hc
   have hh:Heavy P o c:= by unfold Heavy; rw [hg]; exact hk
   rw [if_pos hh,allocation ctx.room (test_high ha) (test_range F P θ) (z299 ..)
     ctx.nonreal (family_all hd hc) (z313 hd h₁).2.1 (z313 hd h₂).2.1 o,hg]
   rfl
  refine heq.le.trans ((a1 h hz.le).trans ?_)
  have hq:= large_q (le_trans (by decide) ctx.many:0 < P.card) hl.freq hk
  have h₁:EFactor F P θ g.u k≤ EFactor F P θ g.u k^5:= by
   simpa only [pow_one] using pow_le_pow_right₀ (E_ge F P θ g.u k) (by decide:1≤5)
  have hh:= a25 hq h₁ he.le (exp_pos _).le
  rw [show (25:ℝ)=23+2 by norm_num,exp_add]
  unfold tax
  linarith only [a1 hh
   (show 0≤ discount S₀ 0.25 g.u*model 0.75 S₀*exp 23*demand P D θ o g by positivity)]
 have heq:(fiber o A g).filter (Heavy P o)=∅:= by
  apply a33.mpr
  intro c hc
  obtain ⟨hc,hh⟩:= a2.mp hc
  unfold Heavy at hh
  rw [(mem_fiber.mp hc).2] at hh
  exact hk hh
 rw [heq,a64]
 exact a12 (a12 hm.le (exp_pos _).le)
  (a12 (a12 hz.le (pow_nonneg he.le _)) hn)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {g:Motion} {t:ℂ} {c:z0} {C:ℝ} {F:StableField}
variable {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
set_option maxHeartbeats 1600000 in
lemma heavy_cost [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→ Scarce P D t→∀ o:Bool,
   ∑ c∈family P F (tests P F t) D with Heavy P o c,amount F (tests P F t) c≤
     z13.base P*model 1.5 (tests P F t)*exp (-(5000000*t)):= by
 filter_upwards [z293,abundant,z83,eventually_ge_atTop (1:ℝ)]
  with t h ha hd ht P F D ctx hh hlow o
 have hb:= base_pos ctx
 have hm:= model_pos 0.75 (tests P F t)
 rw [z104 hh.sub]
 refine (a6 fun g hg => z118 ctx (ha ctx) hh.sub (z168 ctx hg)
  (hd ctx hh (z168 ctx hg).angle (z168 ctx hg).freq)).trans ?_
 rw [← mul_sum]
 refine (a1 (h ctx hh hlow o) (by positivity)).trans ?_
 have he:exp 25*exp (-(6000000*t))≤ exp (-(5000000*t)):= by
  rw [← exp_add,a4]; linarith
 have he':model 1.5 (tests P F t)=model 0.75 (tests P F t)^2:= by
  rw [model,model,sq,← exp_add]; congr 1; ring
 rw [he']
 linarith only [a1 he
  (show 0≤ z13.base P*model 0.75 (tests P F t)^2 by positivity)]
end z14
end z12
end Wide
end z10
end z3.z9
end
end
section
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {x y:ℂ} {H X K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {a b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
variable {σ τ:F.K→+*ℂ}
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
open z13
set_option maxHeartbeats 1600000 in
lemma two_radii (rm:Room P F H) (hp:0 < P.card) (hu:U⊆P)
  (hs:σ≠τ) (he:2*X≤ L P.card)
  (h:∀ x∈U,∀ y∈U,∀ ι:F.K→+*ℂ,ι=σ ∨ ι=τ→
   ‖embAt ι x - embAt ι y‖≤2*width P F H X):
  (U.card:ℝ)≤ P.card*exp (10*H^2 - 2*X):= by
 let f:(F.K→+*ℂ)→ℝ:=
  fun ι => H+stretch F (L P.card)+2 - (if ι=σ then X else 0) - (if ι=τ then X else 0)
 have hf:Fits F f U:= by
  intro x hx y hy ι
  by_cases hi:ι=σ ∨ ι=τ
  ·refine (h x hx y hy ι hi).trans ?_
   have he':f ι=H+stretch F (L P.card)+2-X:= by
     rcases hi with rfl|rfl <;> simp [f,hs,Ne.symm hs]
   rw [he',width,← a19,a36,exp_add _ (-X)]
   exact a0 (z218 P F H 2) (exp_pos _).le
  simp only [f,if_neg (not_or.mp hi).1,if_neg (not_or.mp hi).2,sub_zero]
  exact (diff_bound rm (hu hx) (hu hy) ι).trans (z218 P F H 2)
 have hsum:∑ ι,f ι≤ L P.card+3*H^2-2*X:= by
  unfold f
  rw [a41,a41,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
   sum_ite_eq_of_mem' _ τ (fun _ => X) (mem_univ _),
   a30,a55,Embeddings.card,nsmul_eq_mul]
  change (F.degree:ℝ)*_ - _ - _≤ _
  nlinarith [rm.dim,rm.min,z277 F (L P.card)]
 apply (occupancy rm hf hu hsum (by nlinarith)).trans
 calc
  _≤ exp (L P.card)*exp (10*H^2-2*X-1):= by
   rw [← exp_add,a4]
   nlinarith [rm.min]
  _≤ _:= by
   rw [exp_length hp,exp_sub]
   field_simp
   linarith [a3 1]
def physical (F:StableField):= F.K.subtype
def conjugated (F:StableField):= F.K.subtype.comp F.conjHom
lemma z203 (hf:Nonreal F):physical F≠conjugated F:= by
 intro he
 apply hf
 apply AlgEquiv.ext
 intro x
 exact Subtype.ext (DFunLike.congr_fun he x).symm
lemma z204 (hx:x∈F.K) (hy:y∈F.K) (h:σ=physical F ∨ σ=conjugated F):
  ‖embAt σ x - embAt σ y‖=‖x-y‖:= by
 let a:F.K:= ⟨x,hx⟩
 let b:F.K:= ⟨y,hy⟩
 rw [embAt,embAt,pick_coe a,pick_coe b]
 rcases h with rfl|rfl
 ·rfl
 change ‖conj x - conj y‖=_
 rw [← map_sub,Complex.norm_conj]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P U:Finset ℂ} {x y z:ℂ} {H:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {w:ℂ} {a b h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {rm:Room P F H}
namespace z12
open z1
namespace z14
open Spin
open z13
lemma z78 (rm:Room P F H) (hp:0 < P.card) (hf:Nonreal F)
  (hu:(√(P.card:ℝ))⁻¹≤ a) (hU:U⊆P)
  (hd:∀ x∈U,∀ y∈U,‖x-y‖≤2*radius F H (L P.card)*a):
  (U.card:ℝ)≤ P.card*exp (10*H^2)*a^2:= by
 have hp':(0:ℝ) < P.card:= by exact_mod_cast hp
 have ha:0 < a:= a46 (by positivity) hu
 have he:2*(-log a)≤ L P.card:= by
  have h:= Real.log_le_log (by positivity) hu
  rw [Real.log_inv,Real.log_sqrt hp'.le] at h
  unfold L
  linarith [Real.log_le_log hp' (show (P.card:ℝ)≤2*P.card by linarith)]
 have hx:= two_radii rm hp hU (z203 hf) he
 rw [a36,mul_neg,neg_neg,exp_add _ (2*_),
  two_mul (log a),exp_add,exp_log ha,← sq,← a19] at hx
 apply hx
 intro x hx y hy ι hi
 rw [z204 (rm.field (hU hx)) (rm.field (hU hy)) hi,width,neg_neg,exp_log ha,
  ← a19]
 exact hd x hx y hy
set_option maxHeartbeats 1600000 in
lemma z79 (rm:Room P F H) (hp:0 < P.card) (hf:Nonreal F)
  (hd:‖x‖=(radius F H (L P.card))⁻¹) (hb:exp (10*H^2)≤ b):
  Spread (P.image (direct x 0)) (P.card*b) (√(P.card:ℝ))⁻¹ 1.05:= by
 have hr:0 < radius F H (L P.card):= exp_pos _
 have hp':(0:ℝ) < P.card:= by exact_mod_cast hp
 have hb':1≤ b:= le_trans (a37.mpr (by positivity)) hb
 intro z a ha
 have ha':0 < a:= a46 (by positivity) ha
 let U:= P.filter fun y => ‖direct x 0 y - z‖≤ a
 have he:disk (P.image (direct x 0)) z a=U.image (direct x 0):= by
  rw [disk,filter_image]
 rw [he]
 refine (a70.mpr a53).trans ?_
 rcases le_total 1 a with h|h
 ·apply le_trans (a70.mpr (a10 (a13 _ _)))
  rw [a19]
  exact a61 hp'.le (one_le_mul_of_one_le_of_one_le hb'
   (Real.one_le_rpow h (by norm_num)))
 have hh:∀ y∈U,∀ w∈U,‖y-w‖≤2*radius F H (L P.card)*a:= by
  intro y hy w hw
  have hy':‖direct x 0 y-z‖≤ a:= (a2.mp hy).2
  have hw':‖direct x 0 w-z‖≤ a:= (a2.mp hw).2
  have h₁:= (norm_sub_le (direct x 0 y-z) (direct x 0 w-z)).trans (a24 hy' hw')
  rw [sub_sub_sub_cancel_right,direct,direct,add_zero,add_zero,← mul_sub,norm_mul,hd,
   inv_mul_le_iff₀ hr] at h₁
  linarith only [h₁]
 refine (z78 rm hp hf ha (a13 _ _) hh).trans ?_
 have hpow:a^2≤ a^(1.05:ℝ):= by
  rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge ha' h (by norm_num)
 exact a25 (a1 hb hp'.le) hpow (a16 _) (by positivity)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {t:ℂ} {m:ℕ} {F:StableField}
variable {w:ℂ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
open z13
lemma along_W {q:ℝ→ Prop} (hq:∀ᶠ w in atTop,q w):
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→ q (W P.card):= by
 obtain ⟨m,hm⟩:= eventually_atTop.1 hq
 filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop m] with t ht hm' P F ctx
 exact hm _ (by linarith [ctx.large])
set_option maxHeartbeats 1600000 in
lemma z42:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→
   LowScale (√(P.card:ℝ)) (big 0.002 (W P.card)) P.card∧
   exp (10*exp (3*t)^2)≤ big 0.002 (W P.card):= by
 have h₁:∀ᶠ w:ℝ in atTop,w+100≤ exp (0.002*w):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂:∀ᶠ w:ℝ in atTop,800*exp (0.002*w)+1≤ exp (1*w):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₃:∀ᶠ t:ℝ in atTop,10*exp (3*t)^2≤ exp (10*t):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [along_W h₁,along_W h₂,h₃,eventually_ge_atTop (0:ℝ)]
  with t h₁ h₂ h₃ ht P F ctx
 have hp:0 < P.card:= a46 (by decide) ctx.many
 have hw:= ctx.large
 have ha:= h₁ ctx
 have hb:= h₂ ctx
 rw [one_mul,exp_W ctx.Lpos] at hb
 refine ⟨⟨?_,?_,(sq_sqrt (a69 _)).le,?_⟩,a4.mpr (h₃.trans
  (a4.mpr (by linarith)))⟩
 ·unfold big
  linarith [a3 (exp (0.002*W P.card))]
 ·apply Real.le_sqrt_of_sq_le
  rw [← pow_mul,big,← a20]
  have he:= a4.mpr hb
  rw [exp_add,exp_length hp] at he
  norm_num
  nlinarith [a3 1,exp_pos (800*exp (0.002*W P.card))]
 ·calc
   L P.card=exp (W P.card):= (exp_W ctx.Lpos).symm
   _≤ _:= a4.mpr (by linarith)
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P B:Finset ℂ} {S:Finset z0} {x y z:ℂ} {c:z0} {R:ℝ} {F:StableField}
variable {u:ℂ} {b h:ℝ} {i:ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
namespace Wide
open z6 z7
variable {M₀:ℝ}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
variable {o:Bool}
open z13
def Rare (P:Finset ℂ) (c:z0):Prop:= ∀ o,¬Heavy P o c
set_option maxHeartbeats 1600000 in
lemma rare_count (hM:LowCost M₀) (ctx:Conditions P F θ) {B:ℕ}
  (h:LowScale (√(P.card:ℝ)) b P.card)
  (hb:exp (10*exp (3*θ)^2)≤ b)
  (hs:S⊆All P) (hc:∀ c∈S,LineCap P B c.1) (hr:∀ c∈S,Rare P c):
  (S.card:ℝ)≤ M₀*(B+1)*(1+log b)*P.card^3:= by
 let R:= radius F (exp (3*θ)) (L P.card)
 let x:ℂ:= R⁻¹
 have hp:0 < P.card:= a46 (by decide) ctx.many
 have hR:0 < R:= exp_pos _
 have hn:‖x‖=R⁻¹:= by simp [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
 have hx:x≠0:= a52.mp (hn.symm ▸ (inv_pos.mpr hR).ne')
 let f:= direct x 0
 have hf:Function.Injective f:= z76 hx _
 have hi:Function.Injective (carry x 0):= (hf.prodMap hf).prodMap (hf.prodMap hf)
 have hu (z:ℂ) (hz:z∈P.image f):‖z‖≤1:= by
  obtain ⟨y,hy,rfl⟩:= a11.mp hz
  rw [show f y=x*y+0 from rfl,add_zero,norm_mul,hn,inv_mul_le_iff₀ hR,mul_one]
  obtain ⟨z,hz,he⟩:= ctx.room.cap _ hy
  rw [← hz]
  exact he (physical F)
 rw [← a17 S hi]
 apply hM h a53 hu (z79 ctx.room hp ctx.nonreal hn hb)
 ·intro u hu
  obtain ⟨c,hc,rfl⟩:= a11.mp hu
  exact carry_mem hx _ (hs hc)
 ·intro u hu
  obtain ⟨c,hg,rfl⟩:= a11.mp hu
  exact push_cap hx _ (hc c hg)
 intro u hu i
 obtain ⟨c,hg,rfl⟩:= a11.mp hu
 refine (a70.mpr (carry_freq hx _ (hs hg) i)).trans ?_
 have h₁:(Spin.freq i P (move i c):ℝ) < √(P.card:ℝ):= a65 (hr _ hg i)
 exact h₁.le.trans (a61 (sqrt_nonneg _)
  (one_le_pow₀ (by linarith [h.big])))
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P A:Finset ℂ} {D:Finset Segment} {t:ℂ} {c:z0} {C K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {w:ℂ} {h:ℝ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
variable {α:Type}
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
variable {M₀:ℝ}
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
open z13
set_option maxHeartbeats 1600000 in
lemma z223 (hM:1≤ M₀):
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField},
   Conditions P F t→ Abundant P F t→
   M₀*(↑(8*lineLimit P.card)+1)*(1+log (big 0.002 (W P.card)))*
      cutoff (tests P F t)^2≤
     L P.card*model 1.5 (tests P F t)*exp (-(5000000*t)):= by
 have h:∀ᶠ w:ℝ in atTop,
   M₀*(8*(2*exp (0.17*w))+1)*(1+exp (0.002*w))≤ exp (0.175*w):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [along_W h] with t h P F ctx ha
 have hw:= ctx.large
 have ht:= ha.at_least
 have hm:0≤ M₀:= by linarith
 push_cast
 rw [big,log_exp]
 have he:= z145 (show 0≤ W P.card by linarith)
 have hh:= h ctx
 refine (a0 (le_trans ?_ hh) (a16 _)).trans ?_
 ·gcongr
 calc
  _≤ exp (W P.card)*model 1.5 (tests P F t)*exp (-(5000000*t)):= by
   rw [cutoff,sq,model,← exp_add,← exp_add,← exp_add,← exp_add,a4]
   linarith [ha.upper]
  _=_:= by rw [exp_W ctx.Lpos]
set_option maxHeartbeats 1600000 in
lemma rare_cost [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)] [Fact (∃ M:ℝ,1≤ M∧z3.z11.LowCost M)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→
   ∑ c∈family P F (tests P F t) D with Rare P c,amount F (tests P F t) c≤
     z13.base P*model 1.5 (tests P F t)*exp (-(5000000*t)):= by
 obtain ⟨M,hM,h⟩:= (Fact.out:(∃ M:ℝ,1≤ M∧z3.z11.LowCost M))
 filter_upwards [abundant,z42,z223 hM] with t ha hsc hcf P F D ctx hd
 let S₀:= tests P F t
 let A:= (family P F S₀ D).filter (Rare P)
 have hs:A⊆All P:= (a13 ..).trans (family_all hd.sub)
 have hc:∀ c∈A,LineCap P (8*lineLimit P.card) c.1:= by
  intro c h
  exact (z313 hd.sub (z160.mp (a2.mp h).1).1).2.2.2.2
 have hr:= rare_count h ctx (hsc ctx).1 (hsc ctx).2 hs hc (fun _ h => (a2.mp h).2)
 have hb:∀ c∈A,amount F S₀ c≤ cutoff S₀^2:= by
  intro c h
  obtain ⟨h₁,h₂,_⟩:= z160.mp (a2.mp h).1
  rw [amount,sq]
  exact a25 (z313 hd.sub h₁).2.2.1 (z313 hd.sub h₂).2.2.1
   (val_nonneg _ (by norm_num) _ _) (exp_pos _).le
 refine (a6 hb).trans ?_
 rw [a30,nsmul_eq_mul]
 refine (a0 hr (a16 _)).trans ?_
 unfold z13.base
 linarith only [a0 (hcf ctx (ha ctx))
  (pow_nonneg (a69 (α:=ℝ) P.card) 3)]
end z14
end z12
end Wide
end z10
end z3.z9
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace z3.z9
open Motion Progress z3.Additive
variable {P:Finset ℂ} {D:Finset Segment} {S:Finset z0} {t:ℂ} {c:z0} {C K:ℝ} {F:StableField} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open NumberField z3.Lattice
open scoped nonZeroDivisors
namespace z10
open z3.z11
open z2 z3.z5
variable {S₀:Finset (Place F.K)}
namespace Wide
open z6 z7
namespace z12
open z1
variable {θ:ℝ}
variable {ctx:Conditions P F θ}
namespace z14
open Spin
open z13
lemma cost_cases (P:Finset ℂ) (S:Finset z0) (F:StableField)
  (S₀:Finset (Place F.K)):
  ∑ c∈S,amount F S₀ c≤
   (∑ c∈S with Heavy P false c,amount F S₀ c)+
   (∑ c∈S with Heavy P true c,amount F S₀ c)+
   (∑ c∈S with Rare P c,amount F S₀ c):= by
 simp only [a35,← a28]
 apply a6
 intro c _
 have hh:Rare P c ↔ ¬Heavy P false c∧¬Heavy P true c:= by simp [Rare,Bool.forall_bool]
 have ha:= z18 F S₀ c
 split_ifs <;> first | linarith | tauto
set_option maxHeartbeats 1600000 in
lemma rectangle_bound [Fact (∃ C:ℝ,1≤ C∧z3.Motion.SparseCount C)] [Fact (∃ M:ℝ,1≤ M∧z3.z11.LowCost M)]:
  ∀ᶠ t:ℝ in atTop,∀ {P:Finset ℂ} {F:StableField} {D:Finset Segment},
   Conditions P F t→ LargeFamily P t D→
   z13.base P*exp (-(60000000*t)) < (raw P D).card:= by
 filter_upwards [z87,heavy_cost,rare_cost,eventually_ge_atTop (1:ℝ)]
  with t hf hh hr ht P F D ctx hd
 by_contra! hw
 have he:= (hf ctx hd).trans ((cost_cases ..).trans
  (a24 (a24 (hh ctx hd hw false) (hh ctx hd hw true)) (hr ctx hd)))
 have hg:3*exp (-(5000000*t)) < exp (-(3000000*t)):= by
  rw [show -(3000000*t)=2000000*t+ -(5000000*t) by ring,exp_add]
  exact mul_lt_mul_of_pos_right (by linarith [a3 (2000000*t)]) (exp_pos _)
 have hj:= mul_lt_mul_of_pos_left hg (mul_pos (base_pos ctx) (model_pos 1.5 (tests P F t)))
 unfold z13.base at he hj
 linarith only [he,hj]
end z14
end z12
end Wide
end z10
end z3.z9
end
end

open Filter Finset Real z3 z3.z9 z3.z11
open z3.z9.z10.Wide.z12
open z3.z9.z10.Wide.z12.z14
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2:= by
 intro hsparse hlow
 letI:Fact (∃ C:ℝ,1≤ C∧Motion.SparseCount C):= ⟨Motion.sparse_of_pairs hsparse⟩
 have hlo:∃ M:ℝ,1≤ M∧z11.LowCost M:= by
  obtain ⟨M,hM,hm⟩:= hlow
  refine ⟨M,hM,?_⟩
  intro P A B n k b h
  exact hm P A B n k b h.big h.wide h.small h.logs
 letI:Fact (∃ M:ℝ,1≤ M∧z11.LowCost M):= ⟨hlo⟩
 filter_upwards [z14.rectangle_bound,eventually_ge_atTop (100:ℝ)] with t hb ht P K nf hr
 obtain ⟨hK,⟨z,hz,hzr⟩,hdeg,hmany,hspace,hfew,hdisc,hden,hcap⟩ := hr
 let F : StableField := ⟨K,hK⟩
 have ctx : Conditions P F t := by
   have hn : z2.Nonreal F := by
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
 intro E hE harea htile
 exact hb ctx ⟨hE,htile Local.Tiled Local.Tiled.rect Local.Tiled.empty
  (fun _ _ _ _ h k d=> h.join k d) (fun _ _ _ h e=> h.mono e),harea⟩
end
