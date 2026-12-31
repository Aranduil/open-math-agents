import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/- 基于 Liam Price 的 Planar89，Apache-2.0。 -/
noncomputable section
open scoped Classical
alias ka := mul_le_mul_of_nonneg_left
alias kb := mul_le_mul_of_nonneg_right
open Finset renaming mem_filter → kc
open Fintype renaming card → kd
open Nat renaming cast_nonneg → ke
open Finset renaming mem_image_of_mem → kf
open Finset renaming mem_image → kg
alias kh := norm_nonneg
open Finset renaming filter_subset → ki
open Complex renaming norm_real → kj
open Nat renaming cast_le → kk
alias kl := le_trans
open Finset renaming card_le_card → km
open Real renaming exp_pos → kn
alias ko := pi_norm_le_iff_of_nonneg
open Finset renaming mem_product → kq
alias kr := add_le_add
alias ks := mul_assoc
open Finset renaming sum_le_sum → kt
alias ku := pow_le_pow_left₀
open Finset renaming sum_le_sum_of_subset_of_nonneg → kv
open Finset renaming mem_offDiag → kw
alias kx := nsmul_eq_mul
open Real renaming norm_eq_abs → ky
open Int renaming lt_floor_add_one → kz
open Nat renaming cast_pos → kA
open Real renaming exp_nat_mul → kB
open Finset renaming card_image_of_injective → kC
open Finset renaming sum_congr → kD
alias kE := mul_nonneg
alias kF := mul_pos
alias kG := one_le_pow₀
open Real renaming exp_le_exp → kH
open Real renaming exp_add → kI
open Real renaming exp_log → kJ
alias kK := abs_nonneg
alias kL := pow_nonneg
alias kM := add_nonneg
alias kN := abs_le
alias kO := mul_le_mul
alias kP := mul_comm
alias kQ := div_le_iff₀
alias kR := le_div_iff₀
alias kS := sub_nonneg
alias kT := div_nonneg
open MeasureTheory renaming IsProbabilityMeasure → kU
open ENNReal renaming ofReal → kV
section
section
open Finset
namespace qa
variable {α β:Type*} [DecidableEq β]
def qZ (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=>f z.1=f z.2
lemma qY {S:Finset α} {f:α→β} {z:α × α} :
  z∈qZ S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [qZ,kc,kq,and_assoc]
lemma jT {S T:Finset α} (h:S⊆T) (f:α→β) :
  qZ S f⊆qZ T f:=by
 intro z hz
 obtain ⟨hx,hy,e⟩:=qY.mp hz
 exact qY.mpr ⟨h hx,h hy,e⟩
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
def energy (P:Finset X):ℕ:=(qZ P.offDiag lengthOf).card
end Distances
end qa
end
section
open Finset
open scoped ComplexConjugate
namespace qa
abbrev qm:=ℂ × ℂ
abbrev qd:=qm × qm
def vec (p:qm):ℂ:=p.2 - p.1
@[simp] theorem qcv (p:qm) : ‖vec p‖ = lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma qaU {P:Finset ℂ} {p:qm} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (kw.mp hp).2.2.symm
structure qb where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace qb
def act (g:qb) (z:ℂ):ℂ:=g.u*z+g.v
def domain (P:Finset ℂ) (g:qb):Finset ℂ:=
 P.filter fun z=>g.act z∈P
def k (P:Finset ℂ) (g:qb):ℕ:=(domain P g).card
lemma qan {P:Finset ℂ} {g:qb} {z:ℂ} :
  z∈domain P g ↔ z∈P∧g.act z∈P:=kc
lemma k_le (P:Finset ℂ) (g:qb):k P g≤ P.card:=
 km (ki ..)
def ofPair (z:qd):qb:=
 ⟨vec z.2/vec z.1,z.2.1 - (vec z.2/vec z.1)*z.1.1⟩
lemma first (z:qd):(ofPair z).act z.1.1=z.2.1:=by
 unfold act ofPair
 simp
lemma second {z:qd} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:=by
 have he:=div_mul_cancel₀ (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1 - vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:qd} (h:z∈qZ P.offDiag lengthOf) :
  ‖(ofPair z).u‖ = 1:=by
 obtain ⟨h₁,h₂,e⟩:=qY.mp h
 have hp:lengthOf z.1≠0:=by rw [←qcv]; exact norm_ne_zero_iff.mpr (qaU h₁)
 change ‖vec z.2/vec z.1‖ = 1
 rw [norm_div,qcv,qcv, ←e,div_self hp]
lemma qjL {P:Finset ℂ} {z:qd}
  (h:z∈qZ P.offDiag lengthOf) :
  z.1∈(domain P (ofPair z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=qY.mp h
 obtain ⟨hx,hy,hne⟩:=kw.mp h₁
 obtain ⟨hx',hy',_⟩:=kw.mp h₂
 rw [kw,qan,qan,first,second (qaU h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma qfA {P:Finset ℂ} {z:qd} (h:z∈qZ P.offDiag lengthOf) :
  2≤ k P (ofPair z):=by
 obtain ⟨hx,hy,hne⟩:=kw.mp (qjL h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
end qb
end qa
end
section
open Finset
namespace qa.qb
def qv (E:Finset qm) (g:qb):=E.filter fun a=>g.act a.1=a.2
def pop (E:Finset qm) (g:qb):ℝ:=(qv E g).card
def mass (P:Finset ℂ) (g:qb):ℝ:=k P g
@[simp] theorem qx {E:Finset qm} {g:qb} {a:qm} :
  a∈qv E g ↔ a∈E∧g.act a.1=a.2:=kc
lemma qjt (E:Finset qm) (g:qb):0≤ pop E g:=ke _
lemma qO (P:Finset ℂ) (g:qb):0≤ mass P g:=ke _
lemma qae (P:Finset ℂ) (g:qb):mass P g≤(P.card:ℝ):=kk.mpr (k_le ..)
lemma qhT {E F:Finset qm} (h:E⊆F) (g:qb) :
  pop E g≤ pop F g:=kk.mpr (km (filter_subset_filter _ h))
lemma vv (P:Finset ℂ) (g:qb):pop (P ×ˢ P) g=mass P g:=by
 have he:qv (P ×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [qx,kq,kg,qan]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,kC _ (fun x y h=>congrArg Prod.fst h)]
 rfl
lemma qfn {P:Finset ℂ} {E:Finset qm} (h:E⊆P ×ˢ P) (g:qb) :
  pop E g≤ mass P g:=(qhT h g).trans_eq (vv P g)
def qj (C:ℝ):Prop:=
 ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset qb) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.u‖ = 1)→(∀ g∈G,t≤ pop E g) →
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma qsu (h :
  ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card) : ∃ C:ℝ,1≤ C∧qj C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:qb):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [←kC G inj]
 apply h P E hE _ t N ht hn hp he
 ·intro g hmem
  obtain ⟨a,ha,rfl⟩:=kg.mp hmem
  exact hu a ha
 intro g hmem
 obtain ⟨a,ha,rfl⟩:=kg.mp hmem
 exact hg a ha
end qa.qb
end
section
open Filter Finset Real NumberField
open scoped ComplexConjugate nonZeroDivisors
namespace qa
def L (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def W (n:ℕ):ℝ:=Real.log (L n)
end qa
end
section
open Finset
namespace qa.qb
variable {C:ℝ} {G:Finset qb} {P:Finset ℂ} {E:Finset qm} {l u:ℝ}
lemma qj.qjB (hC:qj C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) {t N:ℝ} (ht:2≤ t) (htn:t≤ N)
  (hn:(P.card:ℝ)≤ N*t) (hg : ∀ g∈G,t≤ pop E g) :
  (G.card:ℝ)*t^2≤ C*(N+Real.sqrt E.card)*E.card:=by
 have ht':0≤ t:=by linarith
 have hn':=ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _ _ hu hg
 ·exact hn.trans (kb (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht')
 ·exact (Real.sq_sqrt (ke E.card)).symm.le.trans
   (ku (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
lemma qj.band (hC:qj C) (hc:0≤ C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hl:2≤ l) (hlu:l≤ u)
  (hg : ∀ g∈G,l≤ pop E g∧pop E g≤ u) :
  let D:=C*(u+P.card/l+Real.sqrt E.card)*E.card
  (∑ g∈G,pop E g^2)≤8*D*(1+Real.log u-Real.log l) ∧
   (∑ g∈G,pop E g)*l≤4*D:=by
 have hl':0 < l:=by linarith
 have hu':=hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.qjB hE (fun _ h=>hu _ (hH h)) (hl.trans ht)
  (ht'.trans (le_add_of_nonneg_right (by positivity))) _ hG
 exact (kQ (hl'.trans_le ht)).mp
  ((div_le_div_of_nonneg_left (ke _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
lemma qj.qdR (hC:qj C) (hc:0≤ C)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hl:2≤ l) (hlu:l≤ u)
  (hg : ∀ g∈G,l≤ mass P g∧mass P g≤ u) :
  (∑ g∈G,mass P g^2)≤8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
   (∑ g∈G,mass P g)*l≤4*(C*P.card^3):=by
 apply dyadic (by positivity) (by linarith:0 < l) hlu _ hg
 intro H hH t ht _ hG
 obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
 ·simp only [he,card_empty,Nat.cast_zero,zero_mul]
  positivity
 have ht':1≤ t:=by linarith
 have hh:=hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
  ((hG g hg').trans (qae ..)) (le_mul_of_one_le_right (ke _) ht')
  (by rw [card_product,Nat.cast_mul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (vv P g).symm)
 rw [card_product,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
lemma qj.second (hC:qj C) (hc:0≤ C)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hg : ∀ g∈G,2≤ mass P g) :
  (∑ g∈G,mass P g^2)≤16*C*P.card^3*L P.card:=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty]
  by_cases h:P.card=0
  ·simp [h]
  have hl:0≤ L P.card:=Real.log_nonneg (by
   have:(1:ℝ)≤ P.card:=by exact_mod_cast Nat.pos_of_ne_zero h
   linarith)
  positivity
 have hn:=(hg g hg').trans (qae ..)
 have hn':0 < (P.card:ℝ):=by linarith
 have h:=(hC.qdR hc hu le_rfl hn (fun g h=>⟨hg g h,qae ..⟩)).1
 apply h.trans
 have hh:1+Real.log P.card-Real.log 2≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ)≤ P.card by linarith)]
 exact (ka hh (by positivity:0≤8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end qa.qb
namespace qa.qb
variable {C H:ℝ} {P:Finset ℂ} {G:Finset qb}
def qu (P:Finset ℂ) (H:ℝ) (g:qb):Prop:=
 ‖g.u‖ = 1∧H^2≤ mass P g∧mass P g≤ P.card/H^2
lemma qu.unit {g:qb} (h:qu P H g) : ‖g.u‖ = 1:=h.1
lemma qat {g:qb} (hH:2≤ H) (h:qu P H g) :
  H≤ H^2∧H^2≤(P.card:ℝ)∧(P.card:ℝ)/H^2≤ P.card/H ∧
  (P.card:ℝ)/H≤ P.card:=by
 have hh:H≤ H^2:=by nlinarith
 exact ⟨hh,h.2.1.trans (qae ..),
  div_le_div_of_nonneg_left (ke _) (by linarith) hh,
  div_le_self (ke _) (by linarith)⟩
lemma qj.qjG (hC:qj C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qu P H g) :
  (∑ g∈G,mass P g)*H^2≤4*(C*P.card^3):=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty,zero_mul]
  positivity
 obtain ⟨hh,hn,-⟩:=qat hH (hg _ hg')
 exact (hC.qdR hc (fun g h=>(hg g h).unit) (hH.trans hh) hn
  (fun g h=>⟨(hg g h).2.1,qae ..⟩)).2
lemma qaP {n:ℕ} (hn:(1:ℝ)≤ n):1/2≤ L n:=by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
 linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
lemma qam (n:ℕ):0≤ L n:=by
 by_cases hn:n=0
 ·simp [L,hn]
 exact kl (by norm_num) (qaP (by exact_mod_cast Nat.pos_of_ne_zero hn))
lemma qj.qjH (hC:qj C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qu P H g)
  {E:Finset qm} (hE:E⊆P ×ˢ P) (he : ∀ g∈G,H≤ pop E g) :
  (∑ g∈G,pop E g^2) ≤
   16*C*L P.card*(Real.sqrt E.card+2*(P.card/H))*E.card:=by
 have hl:=qam P.card
 have hh:0 < H:=by linarith
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 obtain ⟨h₁,h₂,h₃,h₄⟩:=qat hH (hg _ hg')
 have hup (g) (h:g∈G):=(qfn hE g).trans ((hg _ h).2.2.trans h₃)
 have hn:=(he g hg').trans (hup g hg')
 have hu:=hh.trans_le hn
 have h:=(hC.band hc hE (fun g h=>(hg g h).unit) hH hn
  (fun g h=>⟨he g h,hup g h⟩)).1
 have hlog:1+Real.log (P.card/H)-Real.log H≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
  linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1≤ H by linarith),
   Real.log_nonneg (show (1:ℝ)≤ P.card by linarith)]
 apply h.trans
 apply (ka hlog (by positivity)).trans_eq
 ring
set_option maxHeartbeats 2000000 in
lemma qj.selected (hC:qj C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qu P H g)
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qm)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qb→ι) (hm : ∀ g∈G,mark g∈I) :
  (∑ g∈G,pop (E (mark g)) g^2) ≤
   4*(C*P.card^3)/H+16*C*L P.card *
     ∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card:=by
 have hh:0 < H:=by linarith
 let Y:=G.filter fun g=>H≤ pop (E (mark g)) g
 let Z:=G.filter fun g=> ¬H≤ pop (E (mark g)) g
 have hlo : ∑ g∈Z,pop (E (mark g)) g^2≤4*(C*P.card^3)/H:=by
  have h₁:=hC.qjG hc hH (fun g h=>hg g ((ki _ _:Z⊆G) h))
  calc
   _ ≤ ∑ g∈Z,mass P g*H:=by
     apply kt
     intro g h
     obtain ⟨ha,hb⟩:=kc.mp h
     rw [sq]
     exact kO (qfn (hE _ (hm g ha)) g) (le_of_not_ge hb)
      (qjt ..) (qO ..)
   _≤_:=by rw [←sum_mul,kR hh,ks,←sq]; exact h₁
 have hhi : ∑ g∈Y,pop (E (mark g)) g^2 ≤
   16*C*L P.card * ∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card:=by
  rw [←sum_fiberwise_of_maps_to (g:=mark) (t:=I)
   (fun g h=>hm g (kc.mp h).1),mul_sum]
  apply kt
  intro i hi
  let U:=Y.filter fun g=> mark g=i
  have hU (g) (h:g∈U):g∈Y∧mark g=i:=kc.mp h
  calc
   _ = ∑ g∈U,pop (E i) g^2:=
     kD rfl fun g h=>by rw [(hU g h).2]
   _≤_:=by
     rw [←ks]
     apply hC.qjH hc hH (fun g h=>hg g (kc.mp (hU g h).1).1) (hE i hi)
     intro g h
     rw [←(hU g h).2]
     exact (kc.mp (hU g h).1).2
 rw [←sum_filter_add_sum_filter_not G (fun g=>H≤ pop (E (mark g)) g),add_comm]
 exact kr hlo hhi
set_option maxHeartbeats 2000000 in
lemma qj.qjK (hC:qj C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qu P H g)
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qm)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qb→ι) (hm : ∀ g∈G,mark g∈I)
  (hsize : ∑ i∈I,(E i).card≤ P.card^2)
  {δ:ℝ} (hd:1/H≤δ) (he : ∀ i∈I,((E i).card:ℝ)≤(δ*P.card)^2) :
  (∑ g∈G,pop (E (mark g)) g^2)≤64*δ*C*P.card^3*L P.card:=by
 have hh:0 < H:=by linarith
 have hδ:0≤δ:=kl (by positivity) hd
 have hl:=qam P.card
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 have hn:1/2≤ L P.card:=qaP (by linarith [(qat hH (hg _ hg')).2.1,
  (qat hH (hg _ hg')).1])
 have ht:(P.card:ℝ)/H≤δ*P.card:=by
  simpa [div_eq_mul_inv,kP] using kb hd
   (ke (α:=ℝ) P.card)
 have hm':(∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card) ≤
   (3*(δ*P.card))*P.card^2:=by
  have hct : ∑ i∈I,((E i).card:ℝ)≤(P.card:ℝ)^2:=by exact_mod_cast hsize
  apply kl _ (ka hct (by positivity:0≤3*(δ*P.card)))
  rw [mul_sum]
  apply kt
  intro i hi
  have he':=Real.sqrt_le_sqrt (he _ hi)
  rw [Real.sqrt_sq (by positivity)] at he'
  exact kb (by linarith) (ke _)
 have hh':4*(C*P.card^3)/H≤16*δ*C*P.card^3*L P.card:=by
  have hδ':1/H≤4*δ*L P.card:=by nlinarith
  rw [one_div] at hδ'
  rw [div_eq_mul_inv]
  linarith only [kb hδ' (by positivity:0≤4*(C*P.card^3))]
 apply (hC.selected hc hH hg E hE mark hm).trans
 linarith only [hh',ka hm' (by positivity:0≤16*C*L P.card)]
end qa.qb
namespace qa.qb
abbrev all (P:Finset ℂ):=qZ P.offDiag lengthOf
def left (z:qd):=(z.1.1,z.2.1)
def right (z:qd):=(z.1.2,z.2.2)
variable {P:Finset ℂ} {S:Finset qd} {G:Finset qb} {C H:ℝ}
lemma qI {z:qd} (h:z∈all P) :
  left z∈qv (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qY.mp h
 exact qx.mpr ⟨kq.mpr ⟨(kw.mp h₁).1,(kw.mp h₂).1⟩,first z⟩
lemma vQ {z:qd} (h:z∈all P) :
  right z∈qv (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qY.mp h
 exact qx.mpr ⟨kq.mpr ⟨(kw.mp h₁).2.1,(kw.mp h₂).2.1⟩,
  second (qaU h₁)⟩
lemma qda (hs:S⊆all P) (hg : ∀ z∈S,ofPair z∈G)
  (E F:qb→ Finset qm) (he : ∀ z∈S,left z∈E (ofPair z))
  (hf : ∀ z∈S,right z∈F (ofPair z)) :
  (S.card:ℝ) ≤ ∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
 apply kt
 intro g _
 unfold pop
 rw [←Nat.cast_mul,←card_product]
 apply kk.mpr
 apply card_le_card_of_injOn (fun z=>(left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=kc.mp hz
  have hz:z∈S:=hz'
  exact kq.mpr ⟨qx.mpr ⟨he z hz,(qx.mp (qI (hs hz))).2⟩,
   qx.mpr ⟨hf z hz,(qx.mp (vQ (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma qfj (hs:S⊆all P) :
  (S.card:ℝ) ≤ ∑ g∈S.image ofPair,mass P g^2:=by
 have h:=qda hs (G:=S.image ofPair) (fun _ hz=>kf _ hz)
  (fun _=>P ×ˢ P) (fun _=>P ×ˢ P)
  (fun _ hz=>(qx.mp (qI (hs hz))).1)
  (fun _ hz=>(qx.mp (vQ (hs hz))).1)
 simpa only [vv,sq] using h
set_option maxHeartbeats 2000000 in
lemma qj.marked (hC:qj C) (hc:0≤ C)
  (hH:2≤ H) (hs:S⊆all P) (hg : ∀ z∈S,qu P H (ofPair z))
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qm)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qb→ι)
  (hm : ∀ z∈S,mark (ofPair z)∈I∧left z∈E (mark (ofPair z)))
  (hsize : ∑ i∈I,(E i).card≤ P.card^2)
  {δ:ℝ} (hd:1/H≤δ^2) (hd':0≤δ) (he : ∀ i∈I,((E i).card:ℝ)≤(δ^2*P.card)^2) :
  (S.card:ℝ)≤32*δ*C*P.card^3*L P.card:=by
 let G:=S.image ofPair
 have hG (g) (h:g∈G):qu P H g∧mark g∈I:=by
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  exact ⟨hg z hz,(hm z hz).1⟩
 have h:=qda hs (G:=G) (fun _ hz=>kf _ hz)
  (fun g=>E (mark g)) (fun _=>P ×ˢ P) (fun z hz=>(hm z hz).2)
  (fun _ hz=>(qx.mp (vQ (hs hz))).1)
 simp_rw [vv] at h
 have h₁:=hC.qjK hc hH (fun g hg=>(hG g hg).1) E hE mark
  (fun g hg=>(hG g hg).2) hsize hd he
 have h₂:=hC.second hc (G:=G) (P:=P) (fun g hg=>(hG g hg).1.unit)
  (fun g hg=>(show 2≤ H^2 by nlinarith).trans (hG g hg).1.2.1)
 have hl:=qam P.card
 apply (pow_le_pow_iff_left₀ (ke _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (ku (ke _) h 2).trans
 apply (sum_mul_sq_le_sq_mul_sq G (fun g=>pop (E (mark g)) g) (mass P)).trans
 exact (kO h₁ h₂ (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)).trans_eq (by ring)
lemma qfm (hs:S⊆all P) (g) (hg:g∈S.image ofPair) :
  ‖g.u‖ = 1∧2≤ mass P g:=by
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact ⟨unit (hs hz),by unfold mass; exact_mod_cast qfA (hs hz)⟩
lemma qj.qjE (hC:qj C) (hc:0≤ C) (P:Finset ℂ) :
  (energy P:ℝ)≤16*C*P.card^3*L P.card:=by
 have ht:=qfm (Subset.refl (all P))
 exact (qfj (Subset.refl (all P))).trans
  (hC.second hc (fun _ h=>(ht _ h).1) (fun _ h=>(ht _ h).2))
end qa.qb
namespace qa
open qb
variable {V ι:Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
structure Axes (V ι:Type*) [NormedAddCommGroup V] where
 coord:ι→(V →+ ℝ)
 proj : ∀ i x, |coord i x| ≤ ‖x‖
 norm : ∀ x r,0≤ r→(∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r
namespace Axes
variable (e:Axes V ι)
def realAxes (ι:Type*) [Fintype ι]:Axes (ι→ℝ) ι where
 coord i:=AddMonoidHom.mk' (fun x=>x i) (fun _ _=>rfl)
 proj i x:=by simpa using norm_le_pi_norm x i
 norm x r hr h:=(ko (by linarith:0≤2*r)).mpr
  fun i=>by have ht : |x i| ≤ r:=h i; rw [ky]; linarith
def cell (x:V):ι→ℤ:=fun i=> ⌊e.coord i x⌋
end Axes
def qaq (ι:Type*) [Fintype ι] (m:ℕ):ℝ:=(2*(m:ℝ)+1)^(kd ι)
lemma qfw (ι:Type*) [Fintype ι] (m:ℕ):1≤ qaq ι m:=
 kG (by linarith [ke (α:=ℝ) m])
lemma qdd {A:Finset (ι→ℤ)} {m:ℕ}
  (h : ∀ x∈A, ∀ y∈A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
  (A.card:ℝ)≤ qaq ι m:=by
 rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
 ·rw [he,card_empty,Nat.cast_zero]
  exact zero_le_one.trans (qfw _ _)
 let I:=fun i=>Icc (y i - (m:ℤ)) (y i+m)
 have hs:A⊆Fintype.piFinset I:=by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have he : |x i-y i| ≤ (m:ℤ):=by exact_mod_cast h x hx y hy i
  have:=kN.mp he
  apply mem_Icc.mpr
  omega
 have hc (i):(I i).card=2*m+1:=by
  unfold I
  rw [Int.card_Icc]
  omega
 apply (kk.mpr (km hs)).trans_eq
 rw [Fintype.card_piFinset]
 simp only [hc,prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 rfl
end qa
end
section
open Real
namespace qa
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (kH.mpr ha)⟩
abbrev _root_.pCa:= @qa.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:= @qa.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:=(h.mono ha).le
abbrev _root_.pCb:= @qa.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(kn x).le,le_rfl⟩
abbrev _root_.pCe:= @qa.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:= @qa.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤ exp 1^100:=ku (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [←Real.exp_nat_mul];norm_num
abbrev _root_.pCm:= @qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨kE hx.nonneg hy.nonneg,(kO hx.le hy.le hy.nonneg (kn _).le).trans_eq
  (kI _ _).symm⟩
abbrev _root_.pCj:= @qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨kL hx.nonneg _,(ku hx.nonneg hx.le n).trans_eq (kB _ _).symm⟩
abbrev _root_.pCi:= @qa.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [←exp_neg];exact unit _
abbrev _root_.pCf:= @qa.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [div_eq_mul_inv,sub_eq_add_neg]
 exact hx.mul (neg b)
abbrev _root_.pCg:= @qa.Cap.div
lemma vt (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:= @qa.Cap.vt
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:= @qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨kM hx.nonneg hy.nonneg,?_⟩
 apply (kr (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [←mul_two,Real.exp_add]
 exact ka (by linarith [Real.exp_one_gt_d9]) (kn _).le
abbrev _root_.pCl:= @qa.Cap.add
lemma ceil (hx:Cap x a) (ha:0≤ a):Cap (⌈x⌉₊:ℝ) (a+1):=by
 have h:=hx.add one
 rw [max_eq_left ha] at h
 exact ⟨ke _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end qa
end
section
open Finset
namespace qa
open qb
variable {V:Type*} [NormedAddCommGroup V]
namespace Axes
variable {z w:ℂ→ V} {U:Finset ℂ} {g:qb} {M:V →+ V} {K:ℝ}
structure Acts (U:Finset ℂ) (z w:ℂ→ V) (g:qb) (M:V →+ V) (K:ℝ):Prop where
 pos:0≤ K
 upper : ∀ x, ‖M x‖ ≤ K * ‖x‖
 lower : ∀ x, ‖x‖ ≤ K * ‖M x‖
 diff : ∀ a∈qv (U ×ˢ U) g, ∀ b∈qv (U ×ˢ U) g,
  w a.2 - w b.2=M (z a.1 - z b.1)
end Axes
end qa
namespace qa.Scale
open qb Real
variable {C:ℝ}
open qa.qs
variable {q:ℝ} {N:ℕ}
def middle (q:ℝ):=exp (exp (8*q))
def jH (q:ℝ):=(100*q)^3
structure Large (N:ℕ) (q:ℝ) (C:ℝ):Prop where
 pos:0 < N
 size:10^15≤ q
 log:L N=exp (100*q)
 scale:exp (8*q) < Real.log N
 const:Cap C q
open Filter
lemma Large.ge (h:Large N q C):1≤ q:=by linarith [h.size]
lemma Large.posq (h:Large N q C):0 < q:=by linarith [h.ge]
lemma Large.num (h:Large N q C):Cap N (Real.log N):=
 ⟨ke _,(kJ (kA.mpr h.pos)).symm.le⟩
lemma Large.qeg (h:Large N q C):2≤ middle q:=by
 unfold middle
 linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]
lemma Large.Hδ (h:Large N q C):1/middle q≤ exp (-200*q)^2:=by
 unfold middle
 rw [←Real.exp_nat_mul]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 have ht:=Real.add_one_le_exp (4*q)
 have he:exp (8*q)=exp (4*q)*exp (4*q):=by rw [←Real.exp_add]; ring_nf
 nlinarith [h.size]
end qa.Scale
namespace qa.Scale
open qb Real
open qa.qs
variable {q:ℝ}
def Band (q:ℝ) (c:ℂ):Prop:=
 ‖c‖ ≤ exp (1000*jH q)∧1 ≤ ‖c‖ * exp (1000*jH q)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:Finset ℂ} {C:ℝ}
open qa.qs
variable {q:ℝ}
structure qP (P:Finset ℂ) (q C:ℝ):Prop extends Large P.card q C where
 incidences:qj C
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:Finset ℂ} {C:ℝ}
open qa.qs
variable {q:ℝ} {N:ℕ}
def level (q j:ℝ):=exp (j*q/10000)
def toll (P:Finset ℂ):=(P.card:ℝ)^3
lemma qk (q j:ℝ):0 < level q j:=kn _
lemma qbQ (q i j:ℝ):level q (i+j)=level q i*level q j:=by
 unfold level;rw [←kI];ring_nf
variable {j k:ℝ}
lemma Large.qdh (h:Large N q C):Cap q (q/1000000):=by
 refine ⟨h.posq.le,?_⟩
 rw [show q/1000000=q/2000000+q/2000000 by ring,Real.exp_add]
 have ht:=Real.add_one_le_exp (q/2000000)
 nlinarith [h.size]
lemma Large.next (h:Large N q C) (j:ℝ) :
  10^12*level q j≤ level q (j+1):=by
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.size]
lemma Large.qt (h:Large N q C) (hj:j≤ k):level q j≤ level q k:=
 Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)
lemma Large.jC (h:Large N q C) (hj:1≤ j):10^12*q≤ level q j:=by
 apply kl _ (h.qt hj)
 have:=h.qdh
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
lemma Large.step (h:Large N q C) (hj:j+1≤ k) :
  10^12*level q j≤ level q k:=(h.next j).trans (h.qt hj)
lemma Large.qdQ (h:Large N q C):10000*jH q≤ level q 1:=by
 have hq:=h.qdh
 unfold jH level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
end qa.Scale
namespace qa.Scale
open qb Real
open qa.qs
variable {q:ℝ}
variable {ι:Type*} [Fintype ι]
def Size (q:ℝ) (ι:Type*) [Fintype ι]:=Cap (kd ι) (q/10000)
end qa.Scale
end
section
open Finset
open scoped ComplexConjugate
namespace qa.Scale
open qb Real
namespace jf
def count (n:ℕ):=⌈W n^2⌉₊
end jf
end qa.Scale
end
section
open Finset qa.qs Real
namespace qa.Scale
open qb
variable {q T:ℝ} {κ:Type*} [Fintype κ] {z:ℂ→κ→ℝ}
def dilate (z:ℂ→κ→ℝ) (T:ℝ) (x:ℂ):=exp T • z x
def stamps (z:ℂ→κ→ℝ) (T:ℝ):=(Axes.realAxes κ).cell ∘ dilate z T
def qaT (q:ℝ):=4*exp (level q 1)
end qa.Scale
namespace qa.Scale
open qb
variable {κ:Type*} [Fintype κ]
def corner (κ:Type*):(κ→ℤ) →+ (κ→ℝ):=
 AddMonoidHom.mk' (fun x i=>(x i:ℝ)) (by simp [funext_iff])
end qa.Scale
namespace qa.Scale
open qb
variable {q C:ℝ}
variable {N:ℕ}
lemma Large.tall (h:Large N q C) {j:ℝ} (hj:1≤ j):10^20≤ level q j:=by
 linarith [h.jC hj,h.size]
end qa.Scale
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.Scale
open qb
variable {κ:Type*} [Fintype κ] {c:κ→ℂ}
def readings (c:κ→ℂ):(κ→ℝ)→ₗ[ℝ] ℂ where
 toFun x:= ∑ j,c j*(x j:ℂ)
 map_add':=by intros;simp [mul_add,sum_add_distrib]
 map_smul':=by
  intro r x
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
   Complex.real_smul,mul_sum]
  exact kD rfl fun _ _=> mul_left_comm ..
end qa.Scale
namespace qa.Scale
open qb
variable {G:qb→ Prop} {ι κ:Type*} [Fintype ι] [Fintype κ] {b:ι→ℂ} {g:qb} {M:qb→ Module.End ℝ (κ→ℝ)}
namespace qi
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ→ℕ} {i:γ} {j:β} {B:γ→ qb→β→β→ℂ}
def matrix (b:κ→κ→ℂ):Module.End ℝ (κ→ℝ):=
 LinearMap.pi (fun i=>Complex.reLm.comp (readings (b i)))
def part (x:γ × β→ℝ) (i:γ) (j:β):=x (i,j)
lemma qev (x:γ × β→ℝ) (i:γ) : ‖part x i‖ ≤ ‖x‖:=
 (ko (kh x)).mpr fun j=>norm_le_pi_norm x (i,j)
structure Stair (t:γ→ℕ) (G:qb→ Prop)
  (B:γ→ qb→β→β→ℂ) (M:qb→ Module.End ℝ (γ × β→ℝ)) (ε:ℝ):Prop where
 close : ∀ g,G g → ∀ i x, ‖part (M g x) i - matrix (B i g) (part x i)‖ ≤ ε * ‖x‖
 lower : ∀ g,G g → ∀ i x,(∀ j,t j < t i→ part x j=0) →
  part (M g x) i=matrix (B i g) (part x i)
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {q:ℝ} {ι:Type*} [Fintype ι]
namespace qi
lemma qfs (hd:Size q ι):(kd ι:ℝ)≤ level q 1:=by
 rw [level,one_mul]
 exact hd.le
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {ι:Type*} [Fintype ι]
namespace qi
variable {γ:Type*} [Fintype γ] {i:γ}
variable {x y:ι→ℂ}
def two {X:Type*} (x y:X) (i:Bool):=if i then x else y
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {κ:Type*} [Fintype κ] {c:κ→ℂ}
namespace qi
def line (c:ℂ) (_ _:Unit):=c
def plane (c:ℂ):Bool→ Bool→ℂ:=
 two (two c.re (-c.im:ℂ)) (two c.im c.re)
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {q:ℝ} {κ:Type*} [Fintype κ] {c:κ→ℂ}
namespace qi
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β}
structure Near (q:ℝ) (c:ℂ) (A:Bool→ Bool→ℂ):Prop where
 real : ∀ i j,(A i j).im=0
 diag : ∀ i, ‖A i i - c‖ ≤ exp (-level q 800)
 top : ‖A true false‖ ≤ exp (-level q 800)
 bot : ‖A false true‖ ≤ exp (-level q 115)
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {ι κ:Type*} [Fintype ι] [Fintype κ] {b:ι→ℂ} {c:κ→ℂ}
namespace qi
variable {β:Type*} [Fintype β] {j:β}
def blocks (b c:β→β→ℂ):β ⊕ β→β ⊕ β→ℂ:=
 Sum.elim (fun j=>Sum.elim (b j) 0) (fun j=>Sum.elim 0 (c j))
end qi
end qa.Scale
namespace qa.Scale
open qb
variable {q:ℝ} {ι κ:Type*} [Fintype ι] [Fintype κ] {b:ι→ℂ} {c:κ→ℂ}
namespace qi
variable {γ β:Type*} [Fintype γ] [Fintype β] {B:γ→ qb→β→β→ℂ}
variable {d:ι→ℂ}
def qdj (q:ℝ) (c d:ℂ) (B:Bool ⊕ Bool→ Bool ⊕ Bool→ℂ):=
 ∃ b b',Near q c b∧Near q d b'∧B=blocks b b'
end qi
end qa.Scale
namespace qa.Scale
open qb qi
namespace jf
variable {q:ℝ} {G:qb→ Prop} {g:qb}
variable {γ β:Type} {p:ℝ} {c d:γ→ qb→ℂ} {B:γ→ qb→β→β→ℂ}
inductive Shape (q:ℝ) (G:qb→ Prop) (c d:γ→ qb→ℂ) :
  {β:Type} → ℝ→(γ→ qb→β→β→ℂ)→ Prop where
 | real (hr : ∀ i g,(c i g).im=0) :
   Shape q G c d 250 (fun i g=>blocks (line (c i g)) (line (d i g)))
 | compact (hc : ∀ i g,G g → |‖c i g‖-1| ≤ exp (-level q 1000)) :
   Shape q G c d 250 (fun i g=>plane (c i g))
 | near {B:γ→ qb→ Bool ⊕ Bool→ Bool ⊕ Bool→ℂ}
   (hn : ∀ i g,G g → |(c i g).im| ≤ exp (-level q 1000) ∧
     qdj q (c i g) (d i g) (B i g)) :
   Shape q G c d 250 B
 | separated:Shape q G c d 2100 (fun i g=>blocks (plane (c i g)) (plane (d i g)))
lemma Shape.bounds (h:Shape q G c d p B):250≤ p∧p≤2100:=by
 cases h <;> norm_num
lemma Shape.axes (h:Shape q G c d p B):Nonempty β:=by
 cases h <;> infer_instance
end jf
end qa.Scale
namespace qa.Scale
open qb qi
open jf
structure jj (P:Finset ℂ) (q:ℝ) where
 γ:Type
 β:Type
 [finγ:Fintype γ]
 [finβ:Fintype β]
 number:kd γ=jf.count P.card
 size:Size q (γ × β)
 order:γ→ℕ
 inj:Function.Injective order
 p:ℝ
 T:ℝ
 qbS:T=level q (p+200)
 E:Finset ℂ
 sub:E⊆P
 A:Finset qb
 mid : ∀ g∈A,qu P (middle q) g
 z:ℂ→γ × β→ℝ
 M:qb→ Module.End ℝ (γ × β→ℝ)
 acts : ∀ g∈A, ∀ a∈qv (E ×ˢ E) g, ∀ b∈qv (E ×ˢ E) g,
  z a.2-z b.2=M g (z a.1-z b.1)
 diameter : ∀ x∈E, ∀ y∈E, ‖z x-z y‖ ≤ exp (T/level q 100)
 qcW : ∀ t:γ × β→ℤ,((E.filter fun x=>stamps z T x=t).card:ℝ) ≤
  exp (2*(T/level q 60) - kd (γ × β)*T)*P.card
 c:γ→ qb→ℂ
 d:γ→ qb→ℂ
 B:γ→ qb→β→β→ℂ
 band : ∀ i g,g∈A→ Band q (c i g)
 inv : ∀ i g,g∈A→ d i g=(c i g)⁻¹
 shape:Shape q (fun g=>g∈A) c d p B
 stair:Stair order (fun g=>g∈A) B M (exp (-level q 140))
instance {P:Finset ℂ} {q:ℝ} (d:jj P q):Fintype d.γ:=d.finγ
instance {P:Finset ℂ} {q:ℝ} (d:jj P q):Fintype d.β:=d.finβ
end qa.Scale
end
section
open Finset Real
namespace qa.Scale
open qb
variable {P E:Finset ℂ} {R:Finset qd} {q C:ℝ} {A:Finset qb} {z:qd}
def qab (P:Finset ℂ) (q:ℝ) (R:Finset qd):=
 (P ×ˢ P).filter fun a=>exp (1000*q)*P.card < ((R.filter (fun z=>left z=a)).card:ℝ)
lemma qnj (hr:qP P q C) (hR:R⊆all P) :
  ((qab P q R).card:ℝ)≤(exp (-200*q)^2*P.card)^2:=by
 let T:=qab P q R
 have hb:T.card*(exp (1000*q)*P.card)≤(R.card:ℝ):=by
  rw [←kx,←sum_const]
  apply kl (kt fun a ha=>(kc.mp (show a∈qab P q R from ha)).2.le)
  rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact kk.mpr (km (ki ..))
 have hn:0 < (P.card:ℝ):=kA.mpr hr.pos
 have hu:=kk (α:=ℝ) |>.mpr (km hR)
 apply le_of_mul_le_mul_right _ (by positivity:0 < exp (1000*q)*P.card)
 apply hb.trans
 apply (hu.trans (hr.incidences.qjE hr.const.nonneg _)).trans
 rw [hr.log]
 have he:16*C*exp (100*q)≤ exp (-200*q)^4*exp (1000*q):=by
  rw [←kB,←kI]
  have hc:=hr.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hr.size]
 convert kb he (kL hn.le 3) using 1 <;> ring
structure qr (P E:Finset ℂ) (q:ℝ) (A:Finset qb) (R:Finset qd):Prop where
 all_mem:R⊆all E
 motions : ∀ z∈R,ofPair z∈A
 large:toll P/2 < R.card
 light : ∀ a,((R.filter (fun z=>left z=a)).card:ℝ)≤ exp (1000*q)*P.card
end qa.Scale
namespace qa
variable {Ω α:Type*}
structure Law (Ω:Type*) where
 space:Finset Ω
 wt:Ω→ℝ
 pos : ∀ x∈space,0 < wt x
 total : ∑ x∈space,wt x=1
namespace Law
def uniform (s:Finset Ω) (h:s.Nonempty):Law Ω where
 space:=s
 wt _:=(s.card:ℝ)⁻¹
 pos _ _:=inv_pos.mpr (kA.mpr (card_pos.mpr h))
 total:=by rw [sum_const,kx,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')]
variable (p:Law Ω) {f g:Ω→ℝ} {X:Ω→α} {x:Ω}
def avg (f:Ω→ℝ):=∑ x∈p.space,p.wt x*f x
def values (X:Ω→α):=p.space.image X
def fiber (X:Ω→α) (i:α):=p.space.filter (fun x=>X x=i)
def mass (X:Ω→α) (i:α):=∑ x∈p.fiber X i,p.wt x
lemma nonempty:p.space.Nonempty:=by
 by_contra! he
 have hh:=p.total
 simp [he] at hh
lemma jK (h : ∀ x∈p.space,f x≤ g x):p.avg f≤ p.avg g:=
 kt fun x hx=>ka (h _ hx) (p.pos x hx).le
lemma jo (h : ∀ x∈p.space,f x=g x):p.avg f=p.avg g:=
 kD rfl fun x hx=>by rw [h _ hx]
lemma qw (r:ℝ):p.avg (fun _=>r)=r:=by rw [avg,←sum_mul,p.total,one_mul]
lemma qfh {r:ℝ} (h : ∀ x∈p.space,f x≤ r):p.avg f≤ r:=
 (p.jK h).trans_eq (p.qw _)
lemma qcq {r:ℝ} (h : ∀ x∈p.space,r≤ f x):r≤ p.avg f:=
 (p.qw _).symm.trans_le (p.jK h)
lemma qbi (h : ∀ x∈p.space,0≤ f x):0≤ p.avg f:=p.qcq h
lemma qQ (f g:Ω→ℝ) :
  p.avg (fun x=>f x+g x)=p.avg f+p.avg g:=by simp only [avg,mul_add,sum_add_distrib]
lemma qbh (f:Ω→ℝ) :
  p.avg (fun x=> -f x) = -p.avg f:=by simp only [avg,mul_neg,sum_neg_distrib]
lemma qR (f g:Ω→ℝ) :
  p.avg (fun x=>f x - g x)=p.avg f - p.avg g:=by simp only [avg,mul_sub,sum_sub_distrib]
lemma vg (r:ℝ) (f:Ω→ℝ) :
  p.avg (fun x=>r*f x)=r*p.avg f:=by
 rw [avg,avg,mul_sum]
 exact kD rfl fun _ _=> mul_left_comm ..
lemma vR (r:ℝ) (f:Ω→ℝ) :
  p.avg (fun x=>f x/r)=p.avg f/r:=by simp only [avg,←mul_div_assoc,sum_div]
lemma qfO (s:Finset α) (f:Ω→α→ℝ) :
  p.avg (fun x=> ∑ i∈s,f x i) = ∑ i∈s,p.avg (fun x=>f x i):=by
 simp only [avg,mul_sum]
 rw [sum_comm]
lemma qA {i:α} : i∈p.values X ↔ ∃ x∈p.space,X x=i:=kg
lemma jp {i:α} : x∈p.fiber X i ↔ x∈p.space∧X x=i:=kc
lemma qC (X:Ω→α) (hx:x∈p.space):X x∈p.values X:=
 kf _ hx
lemma qgL (X:Ω→α) (hx:x∈p.space):x∈p.fiber X (X x):=
 kc.mpr ⟨hx,rfl⟩
lemma qO (X:Ω→α) (i:α):0≤ p.mass X i:=
 sum_nonneg fun _ h=>(p.pos _ (p.jp.mp h).1).le
lemma qG {i:α} (hi:i∈p.values X):0 < p.mass X i:=by
 obtain ⟨x,hx,rfl⟩:=p.qA.mp hi
 exact sum_pos (fun _ h=>p.pos _ (p.jp.mp h).1) ⟨x,p.qgL X hx⟩
lemma observed (X:Ω→α) (hx:x∈p.space):0 < p.mass X (X x):=
 p.qG (p.qC X hx)
lemma qeQ (X:Ω→α) (f:Ω→ℝ) :
  ∑ i∈p.values X, ∑ x∈p.fiber X i,f x = ∑ x∈p.space,f x:=
 sum_fiberwise_of_maps_to (fun _ hx=>p.qC X hx) f
lemma qaf (X:Ω→α) : ∑ i∈p.values X,p.mass X i=1:=
 (p.qeQ X p.wt).trans p.total
lemma qbY (X:Ω→α) (f:α→ℝ) :
  p.avg (fun x=>f (X x)) = ∑ i∈p.values X,p.mass X i*f i:=by
 rw [avg,←p.qeQ X]
 apply kD rfl
 intro i _
 rw [mass,sum_mul]
 exact kD rfl fun x hx=>by rw [(p.jp.mp hx).2]
lemma qiU {s:Finset Ω} (h:s.Nonempty) (X:Ω→α) (i:α) :
  (uniform s h).mass X i=((s.filter fun x=>X x=i).card:ℝ)/s.card:=by
 simp only [mass,fiber,uniform,sum_const,kx,div_eq_mul_inv]
lemma qho {B:ℝ} (hB:0 < B) (hf : ∀ x∈p.space,0 < f x)
  (hb:p.avg f≤ B):p.avg (fun x=>log (f x))≤ log B:=by
 have hh:p.avg (fun x=>log (f x)-log B)≤ p.avg (fun x=>f x/B - 1):=by
  apply p.jK
  intro x hx
  rw [←log_div (hf _ hx).ne' hB.ne']
  exact log_le_sub_one_of_pos (div_pos (hf _ hx) hB)
 rw [qR,qw,qR,qw,vR] at hh
 linarith [(div_le_one hB).mpr hb]
end Law
end qa
namespace qa
variable {Ω α β:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {x:Ω} {i:α} {r:ℝ}
def joint (X:Ω→α) (Y:Ω→β):=fun x=>(X x,Y x)
def ent (X:Ω→α):ℝ:=p.avg (fun x=> -log (p.mass X (X x)))
def cond (X:Ω→α) (Y:Ω→β):ℝ:=p.ent (joint X Y) - p.ent Y
def info (X:Ω→α) (Y:Ω→β):ℝ:=p.ent X+p.ent Y - p.ent (joint X Y)
def jV (X:Ω→α) (Y:Ω→β):=
 ∀ x∈p.space, ∀ y∈p.space,X x=X y→ Y x=Y y
lemma qoc {j:β} (hs:p.fiber X i⊆p.fiber Y j):p.mass X i≤ p.mass Y j:=
 kv hs (fun _ h _=>(p.pos _ (p.jp.mp h).1).le)
lemma vD (h:p.jV X Y):p.ent Y≤ p.ent X:=by
 apply p.jK
 intro x hx
 apply neg_le_neg
 apply log_le_log (p.observed X hx)
 apply p.qoc
 intro y hy
 obtain ⟨hy,he⟩:=p.jp.mp hy
 exact p.jp.mpr ⟨hy,h y hy x hx he⟩
lemma vC (h : ∀ x∈p.space, ∀ y∈p.space,X x=X y ↔ Y x=Y y) :
  p.ent X=p.ent Y:=
 le_antisymm (p.vD (fun _ ha _ hb=>(h _ ha _ hb).mpr))
  (p.vD (fun _ ha _ hb=>(h _ ha _ hb).mp))
lemma qmn (X:Ω→α) (g:α→β):p.ent (fun x=>g (X x))≤ p.ent X:=
 p.vD fun _ _ _ _ h=>congrArg g h
lemma qgD (i:α):p.ent (fun _=>i)=0:=by
 have he:p.mass (fun _=>i) i=1:=by simp [mass,fiber,p.total]
 simp only [ent,he,log_one,neg_zero,qw]
lemma qmo (X:Ω→α):0≤ p.ent X:=
 (p.qgD ()).symm.trans_le (p.qmn X fun _=>())
lemma qbl (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)=p.ent (joint Y X):=
 p.vC (by simp [joint,and_comm])
lemma chain (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)=p.ent Y+p.cond X Y:=
 by rw [cond,add_sub_cancel]
lemma qlt (X:Ω→α) (Y:Ω→β) :
  p.cond X Y=p.avg (fun x=>log (p.mass Y (Y x)) - log (p.mass (joint X Y) (X x,Y x))):=by
 rw [cond,qR,ent,ent,qbh,qbh]
 unfold joint
 abel
lemma coding {B:ℝ} {F:α→ℝ} (hB:0 < B)
  (hf : ∀ i∈p.values X,0 < F i) (hb : ∑ i∈p.values X,F i≤ B) :
  p.ent X≤ log B+p.avg (fun x=> -log (F (X x))):=by
 let u (i:α):=F i/p.mass X i
 have hu (i) (hi:i∈p.values X):0 < u i:=div_pos (hf _ hi) (p.qG hi)
 have ht:p.avg (fun x=>u (X x))≤ B:=by
  rw [qbY]
  apply kl _ hb
  exact kt fun i hi=>le_of_eq (mul_div_cancel₀ _ (p.qG hi).ne')
 have hv:=p.qho hB (fun x hx=>hu _ (p.qC _ hx)) ht
 have he:p.avg (fun x=>log (u (X x)))=p.avg (fun x=>log (F (X x)))+p.ent X:=by
  rw [ent,←qQ]
  apply p.jo
  intro x hx
  exact log_div (hf _ (p.qC X hx)).ne' (p.observed X hx).ne'
 rw [he] at hv
 rw [qbh]
 linarith
lemma qgC (X:Ω→α):p.ent X≤ log (p.values X).card:=by
 obtain ⟨x,hx⟩:=p.nonempty
 have hn:0 < ((p.values X).card:ℝ):=kA.mpr (card_pos.mpr ⟨_,p.qC _ hx⟩)
 simpa [qw] using p.coding (X:=X) (F:=fun _=>1) hn (by simp) (by simp)
lemma qdN (h : ∀ x∈p.space,p.mass X (X x)≤ exp (-r)):r≤ p.ent X:=by
 apply p.qcq
 intro x hx
 exact le_neg.mpr ((log_le_iff_le_exp (p.observed _ hx)).mpr (h _ hx))
end Law
end qa
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {i:α}
def after (X:Ω→α) (Y:Ω→β) (j:β):=(p.fiber Y j).image X
lemma qV {j:β} :
  i∈p.after X Y j ↔ ∃ x∈p.space,Y x=j∧X x=i:=by
 simp only [after,kg,jp,and_assoc]
lemma qks (X:Ω→α) (Y:Ω→β) (j):p.after X Y j⊆p.values X:=
 image_subset_image (ki ..)
lemma qqT {j:β} {k:γ} (h:p.fiber Y j⊆p.fiber Z k) (X:Ω→α) :
  p.after X Y j⊆p.after X Z k:=image_subset_image h
lemma qkr (X:Ω→α) (Y:Ω→β) (j:β) :
  (p.values (joint X Y)).filter (fun a=>a.2=j) =
   (p.after X Y j).image (fun i=>(i,j)):=by
 ext ⟨i,l⟩
 simp only [kc,qA,joint,Prod.mk.injEq,kg,qV]
 aesop
lemma qeX (X:Ω→α) (Y:Ω→β) (j:β) :
  ∑ i∈p.after X Y j,p.mass (joint X Y) (i,j)=p.mass Y j:=by
 simp only [mass]
 have he (i):p.fiber (joint X Y) (i,j)=(p.fiber Y j).filter fun x=>X x=i:=by
  ext x
  simp [joint,fiber,and_comm,and_assoc]
 simp_rw [he]
 exact sum_fiberwise_of_maps_to (fun _ hx=>kf _ hx) _
lemma qkN (X:Ω→α) (Y:Ω→β) (F:α→β→ℝ) :
  ∑ a∈p.values (joint X Y),F a.1 a.2 =
   ∑ j∈p.values Y, ∑ i∈p.after X Y j,F i j:=by
 have hm : ∀ a∈p.values (joint X Y),Prod.snd a∈p.values Y:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=p.qA.mp ha
  exact p.qC _ hx
 rw [←sum_fiberwise_of_maps_to hm]
 apply kD rfl
 intro j _
 rw [p.qkr,sum_image (fun i _ l _ h=>(Prod.mk.inj h).1)]
lemma qaz {F:α→β→ℝ} {B:ℝ} (hB:0 < B)
  (hf : ∀ x∈p.space,0 < F (X x) (Y x))
  (hb : ∀ j∈p.values Y, ∑ i∈p.after X Y j,F i j≤ B) :
  p.cond X Y≤ log B+p.avg (fun x=> -log (F (X x) (Y x))):=by
 let G (a:α × β):=F a.1 a.2*p.mass Y a.2
 have hg : ∑ a∈p.values (joint X Y),G a≤ B:=by
  unfold G
  rw [p.qkN X Y (fun i j=>F i j*p.mass Y j)]
  apply kl _ (show ∑ j∈p.values Y,B*p.mass Y j=B by
   rw [←mul_sum,p.qaf,mul_one]).le
  apply kt
  intro j hj
  rw [←sum_mul]
  exact kb (hb j hj) (p.qO _ _)
 have ht (a) (ha:a∈p.values (joint X Y)):0 < G a:=by
  obtain ⟨x,hx,rfl⟩:=p.qA.mp ha
  exact kF (hf x hx) (p.observed _ hx)
 have he:p.avg (fun x=> -log (G (joint X Y x))) =
   p.avg (fun x=> -log (F (X x) (Y x)))+p.ent Y:=by
  rw [ent,←qQ]
  apply p.jo
  intro x hx
  simp only [G,joint,log_mul (hf _ hx).ne' (p.observed Y hx).ne',neg_add]
 have hu:=p.coding hB ht hg
 rw [he] at hu
 unfold cond
 linarith
lemma qgj {B:ℝ} (hB:0 < B)
  (hb : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ B) :
  p.cond X Y≤ log B:=by
 simpa [qw] using p.qaz (X:=X) (Y:=Y) (F:=fun _ _=>1)
  hB (by simp) (fun j hj=>by simpa using hb j hj)
lemma qlw (X:Ω→α) (Y:Ω→β):p.cond X Y≤ p.ent X:=by
 have ht (j) (_:j∈p.values Y) : ∑ i∈p.after X Y j,p.mass X i≤1:=
  (kv (p.qks _ _ _) (fun _ _ _=>p.qO _ _)).trans_eq
   (p.qaf X)
 simpa [ent] using p.qaz (X:=X) (Y:=Y) (F:=fun i _=>p.mass X i)
  zero_lt_one (fun _ hx=>p.observed _ hx) ht
lemma subadd (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)≤ p.ent X+p.ent Y:=
 sub_le_iff_le_add.mp (p.qlw _ _)
lemma qno (X:Ω→α) (Y:Ω→β):0≤ p.info X Y:=
 kS.mpr (p.subadd ..)
lemma qgX (X:Ω→α) (Y:Ω→β):p.info X Y=p.info Y X:=by
 rw [info,info,p.qbl,add_comm]
set_option maxHeartbeats 2000000 in
lemma jM (X:Ω→α) (h:p.jV Y Z):p.cond X Y≤ p.cond X Z:=by
 obtain ⟨g,hg⟩ : ∃ g:β→γ, ∀ x∈p.space,Z x=g (Y x):=by
  obtain ⟨x,hx⟩:=p.nonempty
  have:Nonempty Ω:=⟨x⟩
  choose! f hf he using fun i hi=>(p.qA (X:=Y) (i:=i)).mp hi
  exact ⟨fun i=>Z (f i),fun y hy =>
   h y hy _ (hf _ (p.qC Y hy)) (he _ (p.qC Y hy)).symm⟩
 let F (i:α) (j:β):=p.mass (joint X Z) (i,g j)/p.mass Z (g j)
 have hf (x) (hx:x∈p.space):0 < F (X x) (Y x):=by
  unfold F
  rw [←hg _ hx]
  exact div_pos (p.observed (joint X Z) hx) (p.observed Z hx)
 have ht (j) (hj:j∈p.values Y) : ∑ i∈p.after X Y j,F i j≤1:=by
  obtain ⟨x,hx,rfl⟩:=p.qA.mp hj
  unfold F
  rw [←sum_div,←hg _ hx,div_le_one (p.observed Z hx),←p.qeX X Z (Z x)]
  have hs:p.fiber Y (Y x)⊆p.fiber Z (Z x):=by
   intro y hy
   obtain ⟨hy,he⟩:=p.jp.mp hy
   exact p.jp.mpr ⟨hy,h _ hy _ hx he⟩
  exact kv (p.qqT hs X) (fun _ _ _=>p.qO _ _)
 apply (p.qaz zero_lt_one hf ht).trans_eq
 rw [log_one,zero_add,p.qlt]
 apply p.jo
 intro x hx
 unfold F
 rw [←hg _ hx,log_div (show p.mass (joint X Z) (X x,Z x)≠0 from (p.observed (joint X Z) hx).ne') (p.observed Z hx).ne',neg_sub]
end Law
end qa
namespace qa
variable {Ω α β γ δ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {W:Ω→δ} {x:Ω} {i:α} {r:ℝ}
lemma qcm (X:Ω→α) (Y:Ω→β):p.info X Y=p.ent X - p.cond X Y:=by
 unfold info cond
 abel
lemma qnm (h:p.jV X Z) (h':p.jV Y W) :
  p.info Z W≤ p.info X Y:=by
 calc
  _≤ p.info Z Y:=by
   rw [p.qcm,p.qcm]
   exact sub_le_sub_left (p.jM _ h') _
  _≤_:=by
   rw [p.qgX,p.qgX X,p.qcm,p.qcm]
   exact sub_le_sub_left (p.jM _ h) _
lemma qlu (X:Ω→α) (h:p.jV Y Z) (h':p.jV Z Y) :
  p.cond X Y=p.cond X Z:=le_antisymm (p.jM X h) (p.jM X h')
lemma qcj {s:Finset α} (h : ∀ x∈p.space,X x∈s):p.ent X≤ log s.card:=by
 obtain ⟨x,hx⟩:=p.nonempty
 apply (p.qgC _).trans
 apply log_le_log (kA.mpr (card_pos.mpr ⟨_,p.qC X hx⟩))
 apply kk.mpr (km _)
 intro i hi
 obtain ⟨x,hx,rfl⟩:=p.qA.mp hi
 exact h _ hx
lemma qgE (h : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ exp r) :
  p.ent X≤ p.ent Y+r:=by
 have hu:=p.vD (Y:=X) (X:=joint X Y) fun _ _ _ _ e=>congrArg Prod.fst e
 rw [p.chain] at hu
 exact hu.trans (kr le_rfl ((p.qgj (kn _) h).trans_eq (log_exp _)))
lemma qdP {s:Finset Ω} (hs:s.Nonempty) :
  (uniform s hs).ent id=log s.card:=by
 have hh : ∀ x∈(uniform s hs).space, -log ((uniform s hs).mass id (id x))=log s.card:=by
  intro x hx
  have he:s.filter (fun y=>id y=id x) = {x}:=by
   exact filter_eq' _ _ |>.trans (if_pos (show x∈s from hx))
  rw [qiU,he,card_singleton,Nat.cast_one,one_div,log_inv,neg_neg]
 exact ((uniform s hs).jo hh).trans ((uniform s hs).qw _)
lemma qmV {s:Finset Ω} (hs:s.Nonempty) (X:Ω→α)
  (h : ∀ i,((s.filter fun x=>X x=i).card:ℝ)≤ exp r) :
  log s.card - r≤(uniform s hs).ent X:=by
 apply (uniform s hs).qdN
 intro x hx
 rw [qiU,neg_sub,exp_sub,kJ (kA.mpr (card_pos.mpr hs))]
 exact div_le_div_of_nonneg_right (h _) (ke _)
end Law
end qa
namespace qa.Scale
open qb
variable {P E:Finset ℂ} {R:Finset qd} {q C:ℝ} {A:Finset qb} {z:qd}
open Law
namespace qr
variable (s:qr P E q A R)
include s in
lemma nonempty:R.Nonempty:=by
 have hh:0≤ toll P/2:=by unfold toll; positivity
 exact card_pos.mp (kA (α:=ℝ) |>.mp (hh.trans_lt s.large))
def law:=Law.uniform R s.nonempty
def source (z:qd):=z.1.1
def target (z:qd):=z.2.1
include s in
lemma qI (hz:z∈R):left z∈E ×ˢ E:=
 (qx.mp (qb.qI (s.all_mem hz))).1
include s in
lemma full (hr:Large P.card q C):3*log P.card - q≤ log R.card:=by
 have hn:0 < (P.card:ℝ):=kA.mpr hr.pos
 have hh:0 < toll P/2:=by unfold toll; positivity
 apply kl _ (log_le_log hh s.large.le)
 rw [toll,log_div (by positivity) (by norm_num),log_pow]
 push_cast
 linarith [hr.size,Real.log_two_lt_d9]
lemma pair (hr:Large P.card q C):2*log P.card - 1001*q≤ s.law.ent left:=by
 have hn:0 < (P.card:ℝ):=kA.mpr hr.pos
 apply kl _ (qmV (r:=1000*q+log P.card) s.nonempty left ?_)
 ·linarith [s.full hr]
 intro a
 rw [kI,kJ hn]
 exact qjO (s.light a)
lemma qlT (hr:Large P.card q C) (he:E⊆P) :
  s.law.info source target≤1001*q:=by
 have h₁:s.law.ent source≤ log P.card:=
  s.law.qcj fun _ hz=>he (kq.mp (s.qI hz)).1
 have h₂:s.law.ent target≤ log P.card:=
  s.law.qcj fun _ hz=>he (kq.mp (s.qI hz)).2
 have h₃:2*log P.card - 1001*q≤ s.law.ent (joint source target):=s.pair hr
 unfold Law.info
 linarith
variable {α:Type*}
lemma qmr (hr:Large P.card q C) (X:ℂ→α) {d:ℝ}
  (hb : ∀ a,((E.filter fun x=>X x=a).card:ℝ)≤ exp (-d)*P.card) :
  2*d - 1001*q≤ s.law.ent (joint (X ∘ source) (X ∘ target)):=by
 let Y:=joint (X ∘ source) (X ∘ target)
 have hn:0 < (P.card:ℝ):=kA.mpr hr.pos
 have he : ∀ j∈s.law.values Y,
   ((s.law.after left Y j).card:ℝ)≤ exp (2*(-d+log P.card)):=by
  rintro ⟨a,b⟩ _
  have hs:s.law.after left Y (a,b) ⊆
     (E.filter fun x=>X x=a) ×ˢ (E.filter fun x=>X x=b):=by
   intro m hm
   obtain ⟨z,hz,hy,rfl⟩:=s.law.qV.mp hm
   have hh:=kq.mp (s.qI hz)
   exact kq.mpr ⟨kc.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
     kc.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
  apply (kk.mpr (km hs)).trans
  rw [card_product,Nat.cast_mul,two_mul,kI,kI,kJ hn]
  exact kO (hb _) (hb _) (ke _) (by positivity)
 have hh:=(s.pair hr).trans (s.law.qgE he)
 change _≤ s.law.ent Y
 linarith
end qr
open qr
lemma jj.qoL (D:jj P q) (hr:Large P.card q C)
  (s:qr P D.E q D.A R) :
  2*kd (D.γ × D.β)*D.T - 4*(D.T/level q 60) - 1001*q ≤
   s.law.ent (joint (stamps D.z D.T ∘ source) (stamps D.z D.T ∘ qr.target)):=by
 have hv:=s.qmr hr (stamps D.z D.T)
  (d:=kd (D.γ × D.β)*D.T - 2*(D.T/level q 60))
  (fun a=>by
   rw [neg_sub]
   exact qjO (D.qcW a))
 linarith
end qa.Scale
namespace qa.Scale
open Law qb
namespace Mesh
variable {Ω α β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {u v:ι→ℝ} {t s b r a:ℝ} {m:ℕ}
def bin (t a:ℝ) (x:ι→ℝ) (i:ι):=⌊exp t*x i+a⌋
omit [Fintype ι] in
lemma gap (u v:ι→ℝ) (i:ι) (t a:ℝ) :
  |((bin t a u i - bin t a v i:ℤ):ℝ)| ≤ exp t * |u i - v i| + 1:=by
 simp only [bin,Int.cast_sub]
 have hh : |exp t*u i - exp t*v i| = exp t * |u i - v i|:=by
  rw [←mul_sub,abs_mul,abs_of_pos (kn _)]
 rw [←hh,kN]
 constructor <;> linarith [Int.floor_le (exp t*u i+a),kz (exp t*u i+a),
  Int.floor_le (exp t*v i+a),kz (exp t*v i+a),
  le_abs_self (exp t*u i-exp t*v i),neg_le_abs (exp t*u i-exp t*v i)]
omit [Fintype ι] in
lemma qaM (h:bin t a u=bin t a v) (i:ι) :
  exp t * |u i - v i| ≤ 1:=by
 have he : ⌊exp t*u i+a⌋ = ⌊exp t*v i+a⌋:=congrFun h i
 have h₁:=Int.floor_le (exp t*u i+a)
 have h₂:=kz (exp t*u i+a)
 rw [he] at h₁ h₂
 rw [←abs_of_pos (kn t),←abs_mul,kN]
 constructor <;> linarith [Int.floor_le (exp t*v i+a),kz (exp t*v i+a)]
lemma cardinal {A:Finset (ι→ℤ)} (hr:0≤ r)
  (h : ∀ x∈A, ∀ y∈A, ∀ i, |((x i-y i:ℤ):ℝ)| ≤ exp r+1) :
  (A.card:ℝ)≤ exp (kd ι*(r+10)):=by
 let m:= ⌈exp r+1⌉₊
 have hm:2*(m:ℝ)+1≤ exp (r+10):=by
  rw [kI]
  have he:7≤ exp 10:=by linarith [add_one_le_exp 10]
  unfold m
  linarith [Nat.ceil_lt_add_one (by positivity:0≤ exp r+1),
   one_le_exp hr,ka he (kn r).le]
 rw [kB]
 apply kl _ (ku (by positivity) hm (kd ι))
 exact qdd (fun x hx y hy i=>(h x hx y hy i).trans (Nat.le_ceil _))
lemma bound (hr:0≤ r)
  (hx : ∀ x∈p.space, ∀ y∈p.space, ∀ i,exp t * |X x i-X y i| ≤ exp r) (a:ℝ) :
  p.ent (bin t a ∘ X)≤ kd ι*(r+10):=by
 have hh:((p.values (bin t a ∘ X)).card:ℝ)≤ exp (kd ι*(r+10)):=by
  apply cardinal hr
  intro i hi j hj k
  obtain ⟨x,hx',rfl⟩:=p.qA.mp hi
  obtain ⟨y,hy',rfl⟩:=p.qA.mp hj
  exact (gap ..).trans (kr (hx x hx' y hy' k) le_rfl)
 obtain ⟨x,hx⟩:=p.nonempty
 exact (p.qgC _).trans ((log_le_iff_le_exp
  (kA.mpr (card_pos.mpr ⟨_,p.qC _ hx⟩))).mpr hh)
lemma change (p:Law Ω) (X:Ω→ι→ℝ) (ht:t≤ s) (a b:ℝ) :
  p.ent (bin t a ∘ X)≤ p.ent (bin s b ∘ X)+kd ι*(0+10:ℝ):=by
 apply p.qgE
 intro j _
 apply cardinal le_rfl
 intro i hi l hl k
 obtain ⟨x,_,hx,rfl⟩:=p.qV.mp hi
 obtain ⟨y,_,hy,rfl⟩:=p.qV.mp hl
 have he:bin s b (X x)=bin s b (X y):=hx.trans hy.symm
 rw [exp_zero]
 exact (gap ..).trans (kr ((kb
  (kH.mpr ht) (kK _)).trans (qaM he k)) le_rfl)
lemma qmg (p:Law Ω) (V:Ω→β) (D:ℕ→Ω→α)
  (hm:0 < m)
  (hh:m*r≤ p.ent (D m) - p.ent (D 0) - p.ent V) :
  ∃ i < m,r≤ p.cond (D (i+1)) (joint (D i) V):=by
 have ht : ∑ _i∈range m,r ≤ ∑ i∈range m,p.cond (D (i+1)) (joint (D i) V):=by
  rw [sum_const,card_range,kx]
  apply hh.trans
  have he:p.ent (D m)≤ p.ent (joint (D m) V):=
   p.vD fun _ _ _ _ h=>congrArg Prod.fst h
  apply kl _ (show ∑ i∈range m,(p.ent (joint (D (i+1)) V) -
     p.ent (joint (D i) V))≤_ from ?_)
  ·rw [sum_range_sub (fun i=>p.ent (joint (D i) V))]
   linarith [p.subadd (D 0) V]
  apply kt
  intro i _
  rw [Law.cond]
  apply sub_le_sub_right
  apply p.vD
  exact fun _ _ _ _ e=>Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
 obtain ⟨i,hi,hv⟩:=exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') ht
 exact ⟨i,mem_range.mp hi,hv⟩
end Mesh
namespace Mesh
variable {Ω α ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {u:ι→ℝ} {t s b ρ w a:ℝ} {N:ℕ}
def edge (ρ x:ℝ):Prop:= ∃ z:ℤ, |x-z| < ρ
def nearEdge (ρ t a:ℝ) (u:ι→ℝ):Prop:= ∃ i,edge ρ (exp t*u i+a)
lemma qmf (hρ:0≤ρ) (hN:2*ρ*N≤1) (x:ℝ) :
  ((range N).filter fun i:ℕ=>edge ρ (x+2*ρ*i)).card≤1:=by
 have hn {i j:ℕ} (hi:i < j) (hj:j < N) :
   2*ρ≤2*ρ*j - 2*ρ*i∧2*ρ*j - 2*ρ*i≤1 - 2*ρ:=by
  have h₁:(i:ℝ)+1≤ j:=by exact_mod_cast hi
  have h₂:(j:ℝ)+1≤ N:=by exact_mod_cast hj
  constructor <;> nlinarith [kE hρ (ke (α:=ℝ) i)]
 have he {i j:ℕ} (hi:i < j) (hj:j < N)
   (he:edge ρ (x+2*ρ*i)) (he':edge ρ (x+2*ρ*j)):False:=by
  obtain ⟨z,hz⟩:=he
  obtain ⟨w,hw⟩:=he'
  obtain ⟨h₁,h₂⟩:=hn hi hj
  rw [abs_lt] at hz hw
  have h₃:z < w:=Int.cast_lt (R:=ℝ) |>.mp (by linarith)
  have h₄:w < z+1:=Int.cast_lt (R:=ℝ) |>.mp (by push_cast;linarith)
  omega
 rw [card_le_one]
 intro i hi j hj
 obtain ⟨hi,he₁⟩:=kc.mp hi
 obtain ⟨hj,he₂⟩:=kc.mp hj
 exact le_antisymm (le_of_not_gt fun h=>he h (mem_range.mp hi) he₂ he₁)
  (le_of_not_gt fun h=>he h (mem_range.mp hj) he₁ he₂)
lemma qkD (hρ:0≤ρ) (hN:2*ρ*N≤1) (t:ℝ) (u:ι→ℝ) :
  ∑ j∈range N,(if nearEdge ρ t (2*ρ*j) u then (1:ℝ) else 0)≤ kd ι:=by
 rw [sum_boole]
 apply kk.mpr
 let B:=fun i=>(range N).filter fun j:ℕ=>edge ρ (exp t*u i+2*ρ*j)
 apply kl (b:=(univ.biUnion B).card)
 ·apply km
  intro j hj
  obtain ⟨hj,i,he⟩:=kc.mp hj
  exact mem_biUnion.mpr ⟨i,mem_univ _,kc.mpr ⟨hj,he⟩⟩
 apply card_biUnion_le.trans
 simpa [B] using (kt (s:=univ) (fun i _=>qmf hρ hN (exp t*u i)))
lemma shift (p:Law Ω) (X:Ω→ι→ℝ) (hρ:0≤ρ)
  (hn:0 < N) (hN:2*ρ*N≤1) (t:ℝ) :
  ∃ a:ℝ,0≤ a∧a≤1 ∧
  p.avg (fun x=>if nearEdge ρ t a (X x) then 1 else 0)≤ kd ι/(N:ℝ):=by
 have hh:=p.qfh (f:=fun x=> ∑ j∈range N,
  (if nearEdge ρ t (2*ρ*j) (X x) then (1:ℝ) else 0)) (fun x _=>qkD hρ hN t (X x))
 rw [p.qfO] at hh
 have he:(kd ι:ℝ) = ∑ _j∈range N,(kd ι:ℝ)/(N:ℝ):=by
  rw [sum_const,kx,card_range,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
 obtain ⟨j,hj,hj'⟩:=exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') (hh.trans_eq he)
 exact ⟨_,by positivity,(ka (kk.mpr (mem_range.mp hj).le)
  (by positivity:0≤2*ρ)).trans hN,hj'⟩
end Mesh
namespace Mesh
variable {Ω β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {t b r w T a q C:ℝ} {m N:ℕ}
set_option maxHeartbeats 2000000 in
lemma spare (h:Large N q C) (ht:level q 400≤ T)
  (hd:r≤ level q 2) :
  r*(level q 30+20+T/level q 100)+4*(T/level q 60)+1001*q +
   level q 40≤ T/level q 30:=by
 have hp:=(qk ..).trans_le ht
 have h₁:level q 40≤ T/level q 60:=by
  rw [kR (qk ..),←qbQ]
  exact (h.qt (by norm_num)).trans ht
 have h₂:r*(level q 30+20)≤ T/level q 60:=by
  apply kl _ h₁
  apply (kO hd (show level q 30+20≤ level q 31 by
   linarith [h.step (show (30:ℝ)+1≤31 by norm_num),h.tall (show (1:ℝ)≤30 by norm_num)])
   (by linarith [qk q 30]) (qk ..).le).trans
  rw [←qbQ]
  exact h.qt (by norm_num)
 have h₃:r*(T/level q 100)≤ T/level q 60:=by
  rw [←mul_div_assoc,div_le_div_iff₀ (qk ..) (qk ..)]
  rw [kP r,ks]
  apply ka _ hp.le
  apply (kb hd (qk ..).le).trans
  rw [←qbQ]
  exact h.qt (by norm_num)
 have h₄:1001*q≤ level q 40:=by
  linarith [h.jC (show (1:ℝ)≤40 by norm_num),h.ge]
 have h₅:8*(T/level q 60)≤ T/level q 30:=by
  rw [←mul_div_assoc,div_le_div_iff₀ (qk ..) (qk ..),kP 8,ks]
  apply ka _ hp.le
  linarith [h.step (show (30:ℝ)+1≤60 by norm_num),qk q 30]
 linarith
lemma steps (h:Large N q C) (ht:level q 400≤ T)
  (hd:r≤ level q 2) (hr:0≤ r) :
  (⌈T/level q 30⌉₊:ℝ)*(r*level q 30-1) ≤
   (r*T - 4*(T/level q 60) - 1001*q - r*10) -
     r*(T/level q 100+10) - level q 40:=by
 have hp:=(qk ..).trans_le ht
 have hh:=Nat.ceil_lt_add_one (kT hp.le (qk q 30).le)
 have hv:=kb hh.le (qk q 30).le
 rw [add_mul,div_mul_cancel₀ _ (qk ..).ne',one_mul] at hv
 linarith [spare h ht hd,ka hv hr,Nat.le_ceil (T/level q 30)]
lemma shifts (p:Law Ω) (X:Ω→ι→ℝ) (h:Large N q C)
  (hd:(kd ι:ℝ)≤ level q 2) (t:ℝ) :
  ∃ a:ℝ,0≤ a∧a≤1 ∧
   p.avg (fun x=>if nearEdge (exp (-level q 30/4)) t a (X x) then 1 else 0)
     ≤ exp (-level q 30/8):=by
 let m:= ⌈exp (level q 30/6)⌉₊
 have hm:0 < m:=Nat.ceil_pos.mpr (kn _)
 have hv:=h.tall (show (1:ℝ)≤30 by norm_num)
 have hu:2*exp (-level q 30/4)*m≤1:=by
  apply kl _ exp_zero.le
  have he:Cap (m:ℝ) (level q 30/6+1):=
   (Cap.unit _).ceil (by linarith)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith
 obtain ⟨a,ha,ha',ht⟩:=shift p X (kn _).le hm hu t
 refine ⟨a,ha,ha',ht.trans ?_⟩
 rw [kQ (kA.mpr hm)]
 apply hd.trans
 apply kl _ (ka (Nat.le_ceil (exp (level q 30/6))) (kn _).le)
 rw [←kI,show level q 2=exp (2*q/10000) from rfl,kH]
 linarith [h.jC (show (1:ℝ)≤30 by norm_num),h.ge]
def qfG (p:Law Ω) (X:Ω→ι→ℝ) (V:Ω→β)
  (T w t a b:ℝ):Prop:=
 0≤ t∧t < T∧0≤ a∧a≤1∧0≤ b∧b≤1 ∧
 p.avg (fun x=>if nearEdge (exp (-w/4)) t a (X x) then 1 else 0)≤ exp (-w/8) ∧
 kd ι*w - 1≤ p.cond (bin (t+w) b ∘ X) (joint (bin t a ∘ X) V)
end Mesh
namespace Mesh
variable {Ω β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {t s b w T a q C:ℝ} {m N:ℕ}
set_option maxHeartbeats 2000000 in
lemma qld (h:Large N q C) (hT:level q 400≤ T)
  (hd:(kd ι:ℝ)≤ level q 2)
  (hx : ∀ x∈p.space, ∀ y∈p.space, ∀ i, |X x i-X y i| ≤ exp (T/level q 100))
  (hv:p.ent V≤ level q 40)
  (hl:kd ι*T - 4*(T/level q 60) - 1001*q≤ p.ent (bin T 0 ∘ X)) :
  ∃ t a b,qfG p X V T (level q 30) t a b:=by
 let w:=level q 30
 have hw:0 < w:=qk ..
 have ht:=(qk ..).trans_le hT
 let m:= ⌈T/w⌉₊
 have hm:0 < m:=Nat.ceil_pos.mpr (div_pos ht hw)
 choose a h₁ h₂ he using fun j:ℕ=>shifts p X h hd (j*w)
 let D:=fun j:ℕ=>bin (j*w) (a j) ∘ X
 have hb:p.ent (D 0)≤ kd ι*(T/level q 100+10):=by
  apply bound (kT ht.le (qk ..).le)
  intro x hx' y hy' i
  rw [Nat.cast_zero,zero_mul,exp_zero,one_mul]
  exact hx _ hx' _ hy' _
 have hh:=change p X (t:=T) (s:=m*w)
  ((kQ hw).mp (Nat.le_ceil _)) 0 (a m)
 have he':kd ι*T - 4*(T/level q 60) - 1001*q -
   kd ι*10≤ p.ent (D m):=by
  rw [zero_add] at hh
  exact sub_le_iff_le_add.mpr (hl.trans hh)
 have hk:(m:ℝ)*(kd ι*w - 1)≤ p.ent (D m) - p.ent (D 0) - p.ent V:=
  (steps h hT hd (ke _)).trans (sub_le_sub (sub_le_sub he' hb) hv)
 obtain ⟨i,hi,hi'⟩:=qmg p V D hm hk
 refine ⟨i*w,a i,a (i+1),kE (ke _) hw.le,
  (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hi),h₁ _,h₂ _,h₁ _,h₂ _,he i,?_⟩
 unfold D at hi'
 rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hi'
 exact hi'
end Mesh
open Mesh
namespace jj
variable {P:Finset ℂ} {q C:ℝ} {R:Finset qd} (D:jj P q)
abbrev Space:=D.γ × D.β
def point (z:qd):D.Space ⊕ D.Space→ℝ:=
 Sum.elim (D.z (qr.source z)) (D.z (qr.target z))
lemma qrb (h:Large P.card q C) (s:qr P D.E q D.A R) :
  kd (D.Space ⊕ D.Space)*D.T - 4*(D.T/level q 60) - 1001*q ≤
   s.law.ent (Mesh.bin D.T 0 ∘ D.point):=by
 rw [Fintype.card_sum,Nat.cast_add,←two_mul]
 apply (D.qoL h s).trans
 apply s.law.vD
 intro x _ y _ he
 apply Prod.ext
 ·ext1 i
  change ⌊exp D.T*D.z (qr.source x) i⌋ = ⌊exp D.T*D.z (qr.source y) i⌋
  simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inl,add_zero] using
   congrFun he (Sum.inl i)
 ext1 i
 change ⌊exp D.T*D.z (qr.target x) i⌋ = ⌊exp D.T*D.z (qr.target y) i⌋
 simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inr,add_zero] using
  congrFun he (Sum.inr i)
end jj
end qa.Scale
namespace qa.qb
variable {P:Finset ℂ} {A:Finset qb} {F:Finset qm} {H C b v:ℝ} {N:ℕ} {g:qb} {u:qm→ℝ}
lemma qj.qy (h:qj C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qu P H g)
  (hf:F⊆P ×ˢ P) :
  (∑ g∈A,pop F g^2)≤64*C*L P.card*((√F.card)^3+P.card^3/H):=by
 have hs:=h.selected hc hh ha (I:={()}) (fun _=>F)
  (fun _ _=>hf) (fun _=>()) (by simp)
 rw [sum_singleton] at hs
 apply hs.trans
 have hH:0 < H:=by linarith
 have hL:=qaP (show (1:ℝ)≤ P.card by exact_mod_cast hn)
 have hL':0≤ L P.card:=by linarith
 have hp:=kk (α:=ℝ) |>.mpr (km hf)
 rw [card_product,Nat.cast_mul] at hp
 have hu:=ka hp
  (by positivity:0≤32*C*L P.card*(P.card/H))
 have hv:=kb hL (by positivity:0≤8*C*P.card^3/H)
 rw [pow_succ (√(F.card:ℝ)) 2,Real.sq_sqrt (by positivity)]
 simp only [div_eq_mul_inv] at hu hv ⊢
 linarith only [hu,hv,show 0≤ C*L P.card*P.card^3*H⁻¹ by positivity,
  show 0≤ C*L P.card*F.card*√F.card by positivity]
def fourth (P:Finset ℂ) (u:qm→ℝ):=∑ a∈P ×ˢ P,(u a)^4
def above (P:Finset ℂ) (u:qm→ℝ) (v:ℝ):=
 (P ×ˢ P).filter fun a=>v≤ u a
lemma qhP (hf:F⊆P ×ˢ P) (hv:0≤ v) (hu : ∀ a∈F,v≤ u a) :
  v^6*(√F.card)^3≤(√(fourth P u))^3:=by
 have hl:v^2*√F.card ≤ √(fourth P u):=by
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (by positivity),kP,←kx,←sum_const]
  apply kl _ (kv (f:=fun a=>(u a)^4) hf
   (fun _ _ _=>by positivity))
  apply kt
  intro a ha
  rw [←pow_mul]
  exact ku hv (hu a ha) 4
 simpa only [mul_pow,←pow_mul] using ku (by positivity) hl 3
lemma qmO (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a)
  (hh:exp (6*(N:ℝ))≤ H) (hv:v≤ b*exp N) (hp:0≤ v) :
  v^6*(P.card^3/H)≤(√(fourth P u))^3:=by
 have hH:=(kn ..).trans_le hh
 apply kl _ (qhP Subset.rfl hb.le hu)
 rw [card_product,Nat.cast_mul,←sq,sqrt_sq (by positivity)]
 calc
  _≤(b*exp N)^6*(P.card^3/H):=by gcongr
  _=b^6*P.card^3*(exp (6*(N:ℝ))/H):=by
   rw [mul_pow,←kB]; push_cast; ring
  _≤ b^6*(P.card:ℝ)^3*1:=by
   exact ka (div_le_one_of_le₀ hh hH.le) (by positivity)
  _=_:=mul_one _
lemma qj.layer (h:qj C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qu P H g)
  (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a)
  (he:exp (6*(N:ℝ))≤ H) (hv:v≤ b*exp N) (hp:0≤ v) :
  (∑ g∈A,((3*v)^3*pop (above P u v) g)^2) ≤
   10^5*C*L P.card*(√(fourth P u))^3:=by
 have hs:above P u v⊆P ×ˢ P:=ki ..
 have hl:=qam P.card
 have hu':=qhP hs hp (u:=u) (fun _ ha=>(kc.mp ha).2)
 have hv':=qmO hb hu he hv hp
 simp_rw [mul_pow ((3*v)^3)]
 rw [←mul_sum]
 apply (ka (h.qy hc hh hn ha hs) (sq_nonneg _)).trans
 linarith only [ka hu' (show 0≤ C*L P.card by positivity),
  ka hv' (show 0≤ C*L P.card by positivity),
  show 0≤ C*L P.card*(√(fourth P u))^3 by positivity]
end qa.qb
namespace qa.qb
variable {P:Finset ℂ} {A:Finset qb} {F:Finset qm} {H C b:ℝ} {N:ℕ} {g:qb} {u:qm→ℝ}
def cubic (P:Finset ℂ) (u:qm→ℝ) (g:qb):=
 ∑ a∈qv (P ×ˢ P) g,(u a)^3
lemma qlL (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a∧u a≤ b*exp N)
  (g:qb) :
  cubic P u g ≤ ∑ i∈range (N+1),
   (3*(b*exp (i:ℝ)))^3*pop (above P u (b*exp i)) g:=by
 let F:=qv (P ×ˢ P) g
 let V:=fun i:ℕ=>b*exp (i:ℝ)
 let d:=fun (i:ℕ) (a:qm)=>if V i≤ u a then (3*V i)^3 else 0
 calc
  cubic P u g ≤ ∑ a∈F, ∑ i∈range (N+1),d i a:=by
   apply kt
   intro a ha
   obtain ⟨hl,hr⟩:=hu a (qx.mp ha).1
   obtain ⟨i,hi,hv,hv'⟩:=qsK hb hl hr
   apply kl _ (single_le_sum (f:=fun j=>d j a) ?_ hi)
   ·rw [show d i a=(3*V i)^3 from if_pos hv]
    exact ku (hb.le.trans hl) hv' 3
   intro j _
   unfold d V
   split <;> positivity
  _=_:=by
   rw [sum_comm]
   apply kD rfl
   intro i _
   unfold d
   rw [←sum_filter,sum_const,kx,kP]
   have he:F.filter (fun a=>V i≤ u a)=qv (above P u (V i)) g:=by
     ext a
     simp only [F,above,qv,kc]
     tauto
   rw [he]
   rfl
def fee (n N:ℕ) (C:ℝ):=((N:ℝ)+1)^2*10^5*C*L n
set_option maxHeartbeats 2000000 in
lemma qj.weighted (h:qj C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qu P H g)
  (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a∧u a≤ b*exp N)
  (he:exp (6*(N:ℝ))≤ H) :
  (∑ g∈A,cubic P u g^2)≤ fee P.card N C*(√(fourth P u))^3:=by
 let d:=fun (g:qb) (i:ℕ) =>
  (3*(b*exp (i:ℝ)))^3*pop (above P u (b*exp i)) g
 have ht (g:qb):0≤ cubic P u g:=by
  apply sum_nonneg
  exact fun a ha=>kL (hb.le.trans (hu a (qx.mp ha).1).1) _
 calc
  _ ≤ ∑ g∈A,(((range (N+1)).card:ℝ) * ∑ i∈range (N+1),d g i^2):=
   kt fun g _ =>
     (ku (ht g) (qlL hb hu g) 2).trans sq_sum_le_card_mul_sum_sq
  _=((N:ℝ)+1) * ∑ i∈range (N+1), ∑ g∈A,d g i^2:=by
   rw [←mul_sum,card_range,Nat.cast_add,Nat.cast_one,sum_comm]
  _≤((N:ℝ)+1) * ∑ _i∈range (N+1),
     10^5*C*L P.card*(√(fourth P u))^3:=by
   apply ka _ (by positivity)
   apply kt
   intro i hi
   exact h.layer hc hh hn ha hb (fun _ ha=>(hu _ ha).1) he
     (ka (exp_monotone
      (kk.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hb.le) (by positivity)
  _=_:=by
   rw [sum_const,kx,card_range,Nat.cast_add,Nat.cast_one,fee]
   ring
end qa.qb
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {i:α}
lemma code {B:ℝ} {F:α→ℝ} (hB:0 < B)
  (hf : ∀ i∈p.values X,0 < F i) (hb : ∑ i∈p.values X,F i≤ B) :
  p.ent X+p.avg (fun x=>log (F (X x)))≤ log B:=by
 have h:=p.coding hB hf hb
 rw [qbh] at h
 linarith
lemma subcode {F:α→β→ℝ} {K:β→ℝ}
  (hf : ∀ x∈p.space,0 < F (X x) (Y x))
  (hb : ∀ j∈p.values Y, ∑ i∈p.after X Y j,F i j≤ K j) :
  p.cond X Y+p.avg (fun x=>log (F (X x) (Y x))) ≤
   p.avg (fun x=>log (K (Y x))):=by
 have hk (j) (hj:j∈p.values Y):0 < K j:=by
  obtain ⟨x,hx,rfl⟩:=p.qA.mp hj
  have hv (i) (hi:i∈p.after X Y (Y x)):0 < F i (Y x):=by
   obtain ⟨y,hy,he,rfl⟩:=p.qV.mp hi
   rw [←he]
   exact hf y hy
  exact (sum_pos hv ⟨X x,p.qV.mpr ⟨_,hx,rfl,rfl⟩⟩).trans_le (hb _ hj)
 have h:=p.qaz (X:=X) (Y:=Y) (F:=fun i j=>F i j/K j) zero_lt_one
  (fun x hx=>div_pos (hf _ hx) (hk _ (p.qC _ hx)))
  (fun j hj=>by rw [←sum_div]; exact (div_le_one (hk _ hj)).mpr (hb _ hj))
 have he:p.avg (fun x=> -log (F (X x) (Y x)/K (Y x))) =
   p.avg (fun x=>log (K (Y x))) - p.avg (fun x=>log (F (X x) (Y x))):=by
  rw [←qR]
  apply p.jo
  intro x hx
  rw [log_div (hf _ hx).ne' (hk _ (p.qC _ hx)).ne']
  abel
 rw [log_one,zero_add,he] at h
 linarith
lemma qlx {F:β→ℝ}
  (hf : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ F j) :
  p.cond X Y≤ p.avg (fun x=>log (F (Y x))):=by
 simpa only [log_one,qw,add_zero] using
  p.subcode (X:=X) (Y:=Y) (F:=fun _ _=>1) (K:=F) (by simp)
   (by intro j hj; simpa using hf _ hj)
lemma qgl (X:Ω→α) (Y:Ω→β) (Z:Ω→γ) :
  p.cond X (joint Y Z)+p.cond Z Y=p.cond X Y+p.cond Z (joint X Y):=by
 have h:=p.vC (X:=joint X (joint Y Z)) (Y:=joint Z (joint X Y))
  (by simp only [joint,Prod.mk.injEq]; tauto)
 unfold cond
 rw [p.qbl Y Z] at *
 linarith
lemma qoo {F:α→β→γ→ℝ} {M:β→γ→ℝ}
  {K:γ→ℝ}
  (hp : ∀ x∈p.space,0 < F (X x) (Y x) (Z x))
  (hf : ∀ j∈p.values (joint Y Z), ∑ i∈p.after X (joint Y Z) j,F i j.1 j.2≤ M j.1 j.2)
  (hm : ∀ x∈p.space,0 < M (Y x) (Z x))
  (hs : ∀ k∈p.values Z, ∑ j∈p.after Y Z k,(M j k)^2≤ K k) :
  2*p.cond X (joint Y Z)+p.cond Y Z +
   2*p.avg (fun x=>log (F (X x) (Y x) (Z x)))≤ p.avg (fun x=>log (K (Z x))):=by
 have h₁:=p.subcode (X:=X) (Y:=joint Y Z)
  (F:=fun i j=>F i j.1 j.2) (K:=fun j=>M j.1 j.2) hp hf
 have h₂:=p.subcode (X:=Y) (Y:=Z) (F:=fun j k=>(M j k)^2)
  (fun x hx=>pow_pos (hm _ hx) _) hs
 simp only [log_pow,Nat.cast_ofNat,vg] at h₂
 simp only [joint] at h₁ ⊢
 linarith
end Law
end qa
namespace qa.qb
open Law
variable {Ω ι:Type*} {P:Finset ℂ} {H C b B:ℝ} {N:ℕ} {p:Law Ω} {G:Ω→ qb} {X:Ω→ qm} {I:Ω→ι} {u:ι→ qm→ℝ}
lemma qiK (hn:0 < P.card) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (i) (hi:i∈p.values I):0 < fourth P (u i):=by
 have h:=card_pos.mp hn
 exact sum_pos (fun _ ha=>pow_pos (hb.trans_le (hu i hi _ ha).1) _)
  (h.product h)
lemma qqU (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈qv (P ×ˢ P) (G x))
  (j) (hj:j∈p.values (joint G I)) :
  ∑ a∈p.after X (joint G I) j,(u j.2 a)^3≤ cubic P (u j.2) j.1:=by
 have hi:j.2∈p.values I:=by
  obtain ⟨x,hx,rfl⟩:=p.qA.mp hj
  exact p.qC _ hx
 apply kv _ (fun a ha _ =>
  kL (hb.le.trans (hu _ hi _ (qx.mp ha).1).1) _)
 intro a ha
 obtain ⟨x,hx',rfl,rfl⟩:=p.qV.mp ha
 exact hx x hx'
set_option maxHeartbeats 2000000 in
lemma qj.qrc (h:qj C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ x∈p.space,qu P H (G x))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈qv (P ×ˢ P) (G x)) :
  2*p.cond X (joint G I)+p.cond G I +
   2*p.avg (fun x=>log ((u (I x) (X x))^3)) ≤
   log (fee P.card N C)+(3/2)*p.avg (fun x=>log (fourth P (u (I x)))):=by
 let K:=fun i=>fee P.card N C*(√(fourth P (u i)))^3
 have hl:0 < L P.card:=by
  linarith [qaP (show (1:ℝ)≤ P.card by exact_mod_cast hn)]
 have hv:0 < fee P.card N C:=by unfold fee; positivity
 have hp (x) (hx':x∈p.space):0 < u (I x) (X x):=
  hb.trans_le (hu _ (p.qC _ hx') _ (qx.mp (hx _ hx')).1).1
 have hm (x) (hx':x∈p.space):0 < cubic P (u (I x)) (G x):=
  sum_pos (fun _ h=>pow_pos
   (hb.trans_le (hu _ (p.qC _ hx') _ (qx.mp h).1).1) _) ⟨_,hx _ hx'⟩
 have hf (i) (hi:i∈p.values I) :
   ∑ g∈p.after G I i,(cubic P (u i) g)^2≤ K i:=by
  apply h.weighted hc.le hh hn _ hb (hu i hi) he
  intro g hg
  obtain ⟨x,hx',-,rfl⟩:=p.qV.mp hg
  exact ha x hx'
 apply kl (p.qoo (X:=X) (Y:=G) (Z:=I) (F:=fun a _ i=>(u i a)^3)
  (M:=fun g i=>cubic P (u i) g) (K:=K) (fun x hx'=>pow_pos (hp _ hx') _)
   (qqU hb hu hx) hm hf)
 rw [←p.vg,←p.qw (log (fee P.card N C)),←p.qQ]
 apply p.jK
 intro x hx'
 have hw:=qiK hn hb hu _ (p.qC _ hx')
 unfold K
 rw [log_mul hv.ne' (by positivity),log_pow,log_sqrt hw.le]
 push_cast
 linarith
lemma qj.test (h:qj C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ x∈p.space,qu P H (G x))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈qv (P ×ˢ P) (G x))
  (hB:0 < B) (hs : ∑ i∈p.values I,fourth P (u i)≤ B) :
  p.ent G+2*p.cond X G+p.ent I/2 +
   2*(p.cond I (joint X G)+p.avg (fun x=>log ((u (I x) (X x))^3))) ≤
     p.cond I G+log (fee P.card N C)+(3/2)*log B:=by
 have h₁:=h.qrc hc hh hn ha he hb hu hx
 have h₂:=p.code hB (qiK hn hb hu) hs
 have h₃:=p.qgl X G I
 linarith only [h₁,h₂,h₃,p.chain G I,p.chain I G,p.qbl G I]
end qa.qb
namespace qa.qb
open Law
variable {Ω ι:Type*} {P:Finset ℂ} {H C b B:ℝ} {N:ℕ} {p:Law Ω} {G:Ω→ qb} {X:Ω→ qm} {I:Ω→ι} {u:ι→ qm→ℝ}
variable {Z:Ω→ qd}
lemma qoe (hz : ∀ x∈p.space,Z x∈all P) :
  p.ent Z≤ p.ent (ofPair ∘ Z)+p.cond (left ∘ Z) (ofPair ∘ Z) +
   p.avg (fun x=>log (qb.mass P (ofPair (Z x)))):=by
 let F:=joint (left ∘ Z) (ofPair ∘ Z)
 have he:p.ent Z≤ p.ent (joint (right ∘ Z) F):=by
  apply p.vD
  intro x _ y _ h
  simp only [F,joint,Function.comp_apply,Prod.mk.injEq,left,right] at h
  exact Prod.ext (Prod.ext h.2.1.1 h.1.1) (Prod.ext h.2.1.2 h.1.2)
 have hk:=p.qlx (X:=right ∘ Z) (Y:=F) (F:=fun j=>qb.mass P j.2)
 apply he.trans
 rw [p.chain,show p.ent F=_ from p.chain (left ∘ Z) (ofPair ∘ Z)]
 apply kr le_rfl
 apply hk
 intro j _
 rw [←vv]
 apply kk.mpr
 apply km
 intro a ha
 obtain ⟨x,hx,rfl,rfl⟩:=p.qV.mp ha
 exact vQ (hz x hx)
lemma qj.qof (h:qj C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz : ∀ x∈p.space,Z x∈all P)
  (ha : ∀ x∈p.space,qu P H (ofPair (Z x))) :
  2*p.ent Z - log (16*C*P.card^3*L P.card) ≤
   p.ent (ofPair ∘ Z)+2*p.cond (left ∘ Z) (ofPair ∘ Z):=by
 let G:=ofPair ∘ Z
 have hm (g) (hg:g∈p.values G):qu P H g:=by
  obtain ⟨x,hx,rfl⟩:=p.qA.mp hg
  exact ha x hx
 have hv (g) (hg:g∈p.values G):2≤ qb.mass P g:=
  hh.trans (((qat hh (hm g hg)).1).trans (hm g hg).2.1)
 have hl:0 < L P.card:=by
  linarith [qaP (show (1:ℝ)≤ P.card by exact_mod_cast hn)]
 have he:=h.second hc.le (fun _ hg=>(hm _ hg).unit) hv
 have hd:=p.code (X:=G) (F:=fun g=>qb.mass P g^2) (by positivity)
  (fun g hg=>pow_pos (by linarith [hv _ hg]) _) he
 simp only [log_pow,Nat.cast_ofNat,vg,G,Function.comp_apply] at hd
 linarith only [hd,qoe hz]
lemma qj.channel (h:qj C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz : ∀ x∈p.space,Z x∈all P)
  (ha : ∀ x∈p.space,qu P H (ofPair (Z x)))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hB:0 < B) (hs : ∑ i∈p.values I,fourth P (u i)≤ B) :
  2*p.ent Z+p.ent I/2 +
   2*(p.cond I Z+p.avg (fun x=>log ((u (I x) (left (Z x)))^3))) ≤
     p.cond I (ofPair ∘ Z)+log (fee P.card N C) +
      log (16*C*P.card^3*L P.card)+(3/2)*log B:=by
 have ht:=h.test (G:=ofPair ∘ Z) (X:=left ∘ Z) hc hh hn ha he hb hu
  (fun x hx=>qI (hz x hx)) hB hs
 have hd:=p.jM (Y:=Z) (Z:=joint (left ∘ Z) (ofPair ∘ Z)) I
  (fun _ _ _ _ e=>by simp only [joint,Function.comp_apply,e])
 simp only [Function.comp_apply] at ht
 linarith only [ht,hd,h.qof hc hh hn hz ha]
end qa.qb
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {x:Ω} {i:α} {r:ℝ}
def branches (r:Ω→ Law α) (x:Ω):=(r x).space.image (Prod.mk x)
@[simp] theorem qcs {r:Ω→ Law α} {z:Ω × α} :
  z∈branches r x ↔ z.1=x∧z.2∈(r x).space:=by
 obtain ⟨y,a⟩:=z
 simp [branches,eq_comm,and_comm]
lemma qgc (r:Ω→ Law α) (f:Ω × α→ℝ) :
  ∑ z∈p.space.biUnion (branches r),f z =
   ∑ x∈p.space, ∑ a∈(r x).space,f (x,a):=by
 have hd:(p.space:Set Ω).PairwiseDisjoint (branches r):=by
  intro x _ y _ h
  apply disjoint_left.mpr
  exact fun z hx hy=>h ((qcs.mp hx).1.symm.trans (qcs.mp hy).1)
 rw [sum_biUnion hd]
 apply kD rfl
 intro x _
 exact sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).2)
def extend (r:Ω→ Law α):Law (Ω × α) where
 space:=p.space.biUnion (branches r)
 wt z:=p.wt z.1*(r z.1).wt z.2
 pos z h:=by
  obtain ⟨x,hx,hz⟩:=mem_biUnion.mp h
  obtain ⟨rfl,h⟩:=qcs.mp hz
  exact kF (p.pos _ hx) ((r _).pos _ h)
 total:=by
  rw [qgc]
  simp only [←mul_sum,total,mul_one]
variable {r₀:Ω→ Law α} {z:Ω × α}
@[simp] theorem vq:z∈(p.extend r₀).space ↔
  z.1∈p.space∧z.2∈(r₀ z.1).space:=by
 simp only [extend,mem_biUnion,qcs]
 aesop
lemma qbg (r:Ω→ Law α) (f:Ω × α→ℝ) :
  (p.extend r).avg f=p.avg (fun x=>(r x).avg (fun y=>f (x,y))):=by
 simp only [avg,extend,qgc,mul_sum,ks]
lemma qdt (r:Ω→ Law α) (f:Ω→ℝ) :
  (p.extend r).avg (fun z=>f z.1)=p.avg f:=by
 simp only [qbg,qw]
lemma qcr (X:Ω→α) (i:α) :
  p.mass X i=p.avg (fun x=>if X x=i then 1 else 0):=by
 simp only [mass,fiber,sum_filter,avg,mul_ite,mul_one,mul_zero]
@[simp] theorem qob (r:Ω→ Law β) (X:Ω→α) (i:α) :
  (p.extend r).mass (fun z=>X z.1) i=p.mass X i:=by
 rw [qcr,qcr]
 exact p.qdt r (fun x=>if X x=i then 1 else 0)
@[simp] theorem vX (r:Ω→ Law β) (X:Ω→α) :
  (p.extend r).ent (fun z=>X z.1)=p.ent X:=by
 simp only [ent,p.qob,p.qbg,qw]
@[simp] theorem qlv (r:Ω→ Law γ) (X:Ω→α) (Y:Ω→β) :
  (p.extend r).cond (fun z=>X z.1) (fun z=>Y z.1)=p.cond X Y:=by
 exact congrArg₂ (·- ·) (p.vX r (joint X Y)) (p.vX r Y)
lemma qdM:p.ent id=p.avg (fun x=> -log (p.wt x)):=by
 apply p.jo
 intro x hx
 have he:p.fiber id x = {x}:=by
  ext a
  simp only [jp,id_eq,mem_singleton]
  exact and_iff_right_of_imp (by rintro rfl; exact hx)
 simp only [mass,id_eq,he,sum_singleton]
lemma qdL (r:Ω→ Law α) :
  (p.extend r).ent id=p.ent id+p.avg (fun x=>(r x).ent id):=by
 simp only [qdM]
 rw [←p.qdt r (fun x=> -log (p.wt x)),←p.qbg r (fun z=> -log ((r z.1).wt z.2)),
  ←qQ]
 apply jo
 intro z hz
 obtain ⟨hx,ha⟩:=p.vq.mp hz
 change -log (p.wt z.1*(r z.1).wt z.2)=_
 rw [log_mul (p.pos _ hx).ne' ((r z.1).pos _ ha).ne']
 abel
lemma qhe (r:Ω→ Law α) :
  (p.extend r).cond Prod.snd Prod.fst=p.avg (fun x=>(r x).ent id):=by
 have he:(p.extend r).ent Prod.fst=p.ent id:=p.vX r id
 rw [cond,qbl,he]
 change (p.extend r).ent id - _=_
 rw [qdL,add_sub_cancel_left]
end Law
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {r:ℝ}
lemma qms {X:Ω→α} (h:Function.Injective X) :
  p.ent X=p.ent id:=p.vC (by simp [h.eq_iff])
lemma qgk {X':Ω→γ}
  (h : ∀ x∈p.space, ∀ y∈p.space,Y x=Y y→(X x=X y ↔ X' x=X' y)) :
  p.cond X Y=p.cond X' Y:=by
 apply congrArg (·- p.ent Y)
 apply p.vC
 intro x hx y hy
 simp only [joint,Prod.mk.injEq]
 exact ⟨fun ⟨hx',he⟩=>⟨(h _ hx _ hy he).mp hx',he⟩,
  fun ⟨hx',he⟩=>⟨(h _ hx _ hy he).mpr hx',he⟩⟩
lemma qgm {r:Ω→ Law α} (F:β→ Law α) (Y:Ω→β)
  (hr : ∀ x∈p.space,r x=F (Y x)) :
  (p.extend r).cond Prod.snd (fun z=>Y z.1)=p.avg (fun x=>(r x).ent id):=by
 have hb:=(p.extend r).jM (Y:=Prod.fst) (Z:=fun z=>Y z.1) Prod.snd
  (fun _ _ _ _ e=>congrArg Y e)
 rw [p.qhe] at hb
 refine le_antisymm ?_ hb
 have hh:=(p.extend r).qaz (X:=Prod.snd) (Y:=fun z=>Y z.1)
  (F:=fun a j=>(F j).wt a) zero_lt_one
 rw [log_one] at hh
 refine (hh ?_ ?_).trans ?_
 ·intro z hz
  obtain ⟨hx,ha⟩:=p.vq.mp hz
  rw [←hr _ hx]
  exact (r z.1).pos _ ha
 ·intro j _
  rw [←(F j).total]
  apply kv _ (fun a ha _=>((F j).pos _ ha).le)
  intro a ha
  obtain ⟨z,hz,rfl,rfl⟩:=(p.extend r).qV.mp ha
  obtain ⟨hx,ha⟩:=p.vq.mp hz
  rw [←hr _ hx]
  exact ha
 rw [zero_add,qbg]
 apply le_of_eq
 apply p.jo
 intro x hx
 dsimp only
 rw [←hr _ hx,qdM]
lemma qgG {r:Ω→ Law α} (F:β→ Law α) (Y:Ω→β)
  (hr : ∀ x∈p.space,r x=F (Y x)) :
  (p.extend r).ent (fun z=>(z.2,Y z.1)) =
   p.ent Y+p.avg (fun x=>(r x).ent id):=by
 exact (chain _ Prod.snd (fun z=>Y z.1)).trans
  (congrArg₂ (·+ ·) (p.vX r _) (p.qgm F Y hr))
lemma qqA [AddCommGroup α] (r:Ω→ Law α) (X:Ω→α) (Y:Ω→β)
  (F:β→ Law α) (hr : ∀ x∈p.space,r x=F (Y x)) :
  p.cond X Y≤(p.extend r).cond (fun z=>X z.1+z.2) (fun z=>Y z.1):=by
 let q:=p.extend r
 let U:=fun z:Ω × α=>X z.1+z.2
 let V:=fun z:Ω × α=>Y z.1
 have ha:q.ent (joint Prod.snd (joint U V)) =
   q.ent (fun z=>(z.2,joint X Y z.1)):=by
  apply q.vC
  intro x _ y _
  simp only [joint,U,V,Prod.mk.injEq]
  by_cases h:x.2=y.2 <;> simp [h]
 have he:=p.qgG (r:=r) (fun j:α × β=>F j.2) (joint X Y) hr
 have hk:=p.qgm F Y hr
 have hu:=q.jM Prod.snd (Y:=joint U V) (Z:=V)
  (fun _ _ _ _ e=>congrArg Prod.snd e)
 rw [cond,ha,he,hk] at hu
 change _≤ q.ent (joint U V) - q.ent V
 rw [show q.ent V=p.ent Y from p.vX _ _,cond]
 linarith
end Law
end qa
namespace qa.Law
namespace Noise
variable {Ω α β γ:Type*} [AddCommGroup α] (p:Law Ω) (F:Ω→α) (v:Law α) (Q:γ→α→ Law α) (V:Ω→γ) (C:Ω→β)
def first:=p.extend (fun _=>v)
def y (z:Ω × α):=F z.1+z.2
def kernel (z:Ω × α):=Q (V z.1) (y F z)
def second:=(first p v).extend (kernel F Q V)
def k (z:(Ω × α) × α):=F z.1.1+z.2
def out (z:(Ω × α) × α):=(y F z.1,k F z)
omit [AddCommGroup α] in
@[simp] theorem jq {z:Ω × α} :
  z∈(first p v).space ↔ z.1∈p.space∧z.2∈v.space:=p.vq
@[simp] theorem qbu {z:(Ω × α) × α} :
  z∈(second p F v Q V).space ↔ z.1∈(first p v).space∧z.2∈(kernel F Q V z.1).space:=
 (first p v).vq
omit [AddCommGroup α] in
lemma qci (X:Ω→β):(first p v).ent (fun z=>X z.1)=p.ent X:=
 p.vX _ _
lemma qdO (X:Ω × α→β) :
  (second p F v Q V).ent (fun z=>X z.1)=(first p v).ent X:=
 (first p v).vX _ _
lemma qmI :
  (first p v).cond (y F) Prod.fst=v.ent id:=by
 have h:=p.qhe (fun _=>v)
 rw [qw] at h
 apply Eq.trans _ h
 apply qgk
 intro a _ b _ e
 simp [y,e]
lemma qmm :
  (second p F v Q V).cond (out F) (fun z=>z.1.1) =
   v.ent id+(first p v).avg (fun z=>(kernel F Q V z).ent id):=by
 let r:=second p F v Q V
 have h₁:r.ent (joint (out F) (fun z=>z.1.1))=r.ent id:=by
  apply r.qms
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y'⟩,d⟩ h
  simp only [joint,out,y,k,Prod.mk.injEq] at h
  rcases h with ⟨⟨h₁,h₂⟩,rfl⟩
  rw [add_left_cancel h₁,add_left_cancel h₂]
 have h₂:r.ent (fun z=>z.1.1)=p.ent id:=
  (qdO p F v Q V Prod.fst).trans (qci p v id)
 rw [cond,h₁,h₂,show r.ent id=_ from (first p v).qdL (kernel F Q V),
  show (first p v).ent id=_ from p.qdL (fun _=>v),p.qw]
 abel
lemma qqo :
  (first p v).cond (fun z=>F z.1) (joint (y F) (fun z=>(C z.1,V z.1))) ≤
   (second p F v Q V).cond (k F) (fun z=>y F z.1):=by
 let D:=joint (y F) (fun z=>(C z.1,V z.1))
 apply kl ((first p v).qqA (kernel F Q V) (fun z=>F z.1) D
  (fun j=>Q j.2.2 j.1) (by intros; rfl))
 exact jM _ _ (fun _ _ _ _ e=>(Prod.mk.inj e).1)
lemma qmJ :
  p.cond F (joint C V)+v.ent id ≤
   (first p v).cond (y F) (fun z=>C z.1) +
   (first p v).cond (fun z=>F z.1) (joint (y F) (fun z=>(C z.1,V z.1))):=by
 let r:=first p v
 let X:=fun z:Ω × α=>F z.1
 let D:=fun z:Ω × α=>(C z.1,V z.1)
 have h₁:=r.qgl X D (y F)
 have he:r.cond X (joint D (y F))=r.cond X (joint (y F) D):=by
  apply r.qlu <;> intro a _ b _ e <;> exact Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
 rw [he] at h₁
 have h₂:=r.jM (y F) (Y:=D) (Z:=fun z=>C z.1)
  (fun _ _ _ _ e=>(Prod.mk.inj e).1)
 have h₃:v.ent id≤ r.cond (y F) (joint X D):=
  (qmI p F v).symm.trans_le (r.jM (y F) (Y:=Prod.fst) (Z:=joint X D)
   (fun _ _ _ _ e=>congrArg (joint F (joint C V)) e))
 rw [show r.cond X D=p.cond F (joint C V) from p.qlv (fun _=>v) F (joint C V)] at h₁
 exact (kr le_rfl h₃).trans (by rw [←h₁,add_comm]; exact kr h₂ le_rfl)
lemma qdN {d:ℝ}
  (hd:(first p v).cond (y F) (fun z=>C z.1)≤ p.cond F (joint C V)+d) :
  (first p v).ent (y F)+v.ent id - d≤(second p F v Q V).ent (out F):=by
 let r:=second p F v Q V
 let Y:=fun z:(Ω × α) × α=>y F z.1
 have he:r.ent (out F)=(first p v).ent (y F)+r.cond (k F) Y:=by
  change r.ent (joint Y (k F))=_
  rw [r.qbl,r.chain,show r.ent Y=_ from qdO p F v Q V (y F)]
 rw [he]
 linarith only [hd,qmJ p F v V C,qqo p F v Q V C]
end Noise
namespace Noise
variable {Ω α γ δ:Type*} [AddCommGroup α] (p:Law Ω) (F:Ω→α) (v:Law α) (Q:γ→α→ Law α) (V:Ω→γ)
def cost (F:Ω→α) (Q:γ→α→ Law α) (V:Ω→γ) (z:(Ω × α) × α):=
 -log ((kernel F Q V z.1).wt z.2)
lemma qlb :
  (second p F v Q V).cond (out F) (fun z=>z.1.1) =
   v.ent id+(second p F v Q V).avg (cost F Q V):=by
 rw [qmm,second,qbg]
 simp only [cost,qdM]
set_option maxHeartbeats 2000000 in
lemma dual (G:Ω→δ) (W:(Ω × α) × α→ℝ) (gain:Ω × α→ℝ)
  (R:α × α→δ→ℝ) {B:ℝ} (hB:0 < B)
  (hR : ∀ g∈p.values G,
   ∑ i∈(second p F v Q V).after (out F) (fun z=>G z.1.1) g,R i g≤ B)
  (hw : ∀ z∈(second p F v Q V).space,0 < W z)
  (hp : ∀ z∈(second p F v Q V).space,
   exp (gain z.1)*((kernel F Q V z.1).wt z.2)^2 ≤
     R (out F z) (G z.1.1)*W z^2) :
  (second p F v Q V).cond (out F) (fun z=>G z.1.1)+(first p v).avg gain +
     2*v.ent id≤ log B +
   2*((second p F v Q V).cond (out F) (fun z=>z.1.1) +
      (second p F v Q V).avg (fun z=>log (W z))):=by
 let r:=second p F v Q V
 let J:=fun z:(Ω × α) × α=>G z.1.1
 let L:=fun z=> -log (R (out F z) (J z))
 have hq (z) (hz:z∈r.space):0 < (kernel F Q V z.1).wt z.2:=
  (kernel F Q V z.1).pos _ ((qbu p F v Q V).mp hz).2
 have ht (z) (hz:z∈r.space):0 < R (out F z) (J z):=
  pos_of_mul_pos_left ((kF (kn _) (pow_pos (hq _ hz) _)).trans_le (hp _ hz))
   (sq_nonneg _)
 have hc:r.cond (out F) J≤ log B+r.avg L:=by
  apply r.qaz (F:=R) hB ht
  intro g hg
  apply hR
  obtain ⟨z,hz,rfl⟩:=r.qA.mp hg
  exact p.qC G ((jq p v).mp ((qbu p F v Q V).mp hz).1).1
 have he:r.avg L+(first p v).avg gain ≤
   2*(r.avg (cost F Q V)+r.avg (fun z=>log (W z))):=by
  rw [←(first p v).qdt (kernel F Q V) gain]
  change r.avg L+r.avg (fun z=>gain z.1)≤_
  rw [←r.qQ,←r.qQ,←r.vg]
  apply r.jK
  intro z hz
  have hl:=log_le_log (kF (kn _) (pow_pos (hq _ hz) _)) (hp _ hz)
  change _≤ log (R (out F z) (J z)*W z^2) at hl
  rw [log_mul (kn _).ne' (pow_pos (hq _ hz) _).ne',log_exp,
   log_mul (ht _ hz).ne' (pow_pos (hw _ hz) _).ne',log_pow,log_pow] at hl
  push_cast at hl
  change -log (R (out F z) (J z))+_≤2*(-log ((kernel F Q V z.1).wt z.2)+_)
  linarith only [hl]
 rw [qlb]
 linarith only [hc,he]
end Noise
end qa.Law
namespace qa.qb
open Law Law.Noise
variable {α β γ:Type*} [AddCommGroup α] {P:Finset ℂ} {H C b h d e:ℝ} {N:ℕ} {p:Law qd} {F:qd→α} {v:Law α} {Q:γ→α→ Law α} {V:qd→γ} {J:qd→β} {u:α × α→ qm→ℝ} {R:α × α→ qb→ℝ} {s:qd × α→ℝ}
def loss (n N:ℕ) (C t:ℝ):=
 log (fee n N C)+log (16*C*n^3*L n)+3*log n - 2*t
set_option maxHeartbeats 2000000 in
lemma qj.qnu (hC:qj C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz:p.space⊆all P)
  (ha : ∀ x∈p.space,qu P H (ofPair x))
  (hn':exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hd:(Noise.first p v).cond (y F) (fun z=>J z.1)≤ p.cond F (joint J V)+d)
  (hu : ∀ i∈(Noise.second p F v Q V).values (out F),
   ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hs : ∑ i∈(Noise.second p F v Q V).values (out F),fourth P (u i) ≤
   P.card^2*exp (v.ent id+h))
  (hR : ∀ g∈p.values ofPair,
   ∑ i∈(Noise.second p F v Q V).after (out F) (fun z=>ofPair z.1.1) g,R i g≤ exp e)
  (hp : ∀ z∈(Noise.second p F v Q V).space,
   exp (s z.1 - v.ent id)*((kernel F Q V z.1).wt z.2)^2 ≤
     R (out F z) (ofPair z.1.1)*((u (out F z) (left z.1.1))^3)^2) :
  (Noise.first p v).ent (y F)/2+(Noise.first p v).avg s ≤
   loss P.card N C (p.ent id)+e+d/2+3*h/2:=by
 let r:=Noise.second p F v Q V
 let Z:=fun z:(qd × α) × α=>z.1.1
 have hz' (z) (hz:z∈r.space):Z z∈p.space:=
  ((jq p v).mp ((qbu p F v Q V).mp hz).1).1
 have hx (z) (h:z∈r.space):Z z∈all P:=hz (hz' z h)
 have h₁:=hC.channel (Z:=Z) hc hh hn hx (fun z h=>ha _ (hz' z h))
  hn' hb hu (by positivity) hs
 have hw (z) (h:z∈r.space):0 < (u (out F z) (left z.1.1))^3:=
  pow_pos (hb.trans_le (hu _ (r.qC _ h) _
   (qx.mp (qI (hx z h))).1).1) _
 have h₂:=Noise.dual p F v Q V ofPair (fun z=>(u (out F z) (left z.1.1))^3)
  (fun z=>s z - v.ent id) R (kn e) hR hw hp
 have h₃:=Noise.qdN p F v Q V J hd
 have he:r.ent Z=p.ent id:=
  (qdO p F v Q V Prod.fst).trans (qci p v id)
 rw [he,log_mul (by positivity) (kn _).ne',log_pow,log_exp] at h₁
 rw [log_exp,qR,qw] at h₂
 push_cast at h₁
 unfold loss
 simp only [Z,Function.comp_def] at h₁
 linarith only [h₁,h₂,h₃]
end qa.qb
end
section
open Finset Real MeasureTheory Filter Polynomial
open scoped Topology
namespace qa.qc
def d4 (f:ℤ→ℝ) (i:ℤ):=
 f (i+4) - 4*f (i+3)+6*f (i+2) - 4*f (i+1)+f i
lemma qmR {f:ℤ→ℝ} (h : ∀ i,d4 f i=0)
  (h₀:f 0=0) (h₁:f 1=0) (h₂:f 2=0) (h₃:f 3=0) : ∀ i,f i=0:=by
 have ht (i:ℤ):f i=0∧f (i+1)=0∧f (i+2)=0∧f (i+3)=0:=by
  induction i using Int.induction_on with
  | zero=>exact ⟨h₀,h₁,h₂,h₃⟩
  | succ i ih =>
   simp only [add_assoc]
   exact ⟨ih.2.1,ih.2.2.1,ih.2.2.2,by
     have he:=h i
     unfold d4 at he
     change f ((i:ℤ)+4)=_
     linarith⟩
  | pred i ih =>
   have he:=h (-(i:ℤ)-1)
   unfold d4 at he
   simp only [sub_add_cancel,sub_add_eq_add_sub,show ∀ a:ℤ,a+2-1=a+1 from by omega,
     show ∀ a:ℤ,a+3-1=a+2 from by omega,show ∀ a:ℤ,a+4-1=a+3 from by omega] at he ⊢
   exact ⟨by linarith,ih.1,ih.2.1,ih.2.2.1⟩
 exact fun i=>(ht i).1
lemma qlM (f:ℤ→ℝ) (h : ∀ i,d4 f i=0) :
  ∃ p:ℝ[X],p.natDegree≤3 ∧ ∀ i:ℤ,p.eval (i:ℝ)=f i:=by
 let a:=(f 3 - 3*f 2+3*f 1 - f 0)/6
 let b:=(f 2 - 2*f 1+f 0)/2
 let p:ℝ[X]:=C (f 0)+X*(C (f 1-f 0)+(X - 1)*(C b+(X-C 2)*C a))
 have he (t:ℝ) :
   p.eval t=f 0+t*(f 1-f 0+(t-1)*(b+(t-2)*a)):=by
  simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
 refine ⟨p,by unfold p; compute_degree!,?_⟩
 let g:=fun n:ℤ=>p.eval (n:ℝ) - f n
 have hh (i:ℤ):d4 g i=0:=by
  have hi:=h i
  simp only [d4,g,he] at hi ⊢
  push_cast
  linarith only [hi]
 have hz : ∀ i,g i=0:=by
  apply qmR hh <;> simp [g,he,a,b] <;> ring
 exact fun i=>sub_eq_zero.mp (hz i)
variable {E:Type*} [AddCommGroup E] {f g:E→ℝ} {a b:E}
def diff (a:E) (f:E→ℝ) (z:E):=f (z+a)-f z
lemma qlV (a b:E) (f:E→ℝ):diff a (diff b f)=diff b (diff a f):=by
 ext z
 simp only [diff,add_right_comm z a b]
 ring
def run:List E→(E→ℝ)→ E→ℝ
 | [],f=>f
 | a::l,f=>diff a (run l f)
lemma qqe (l:List E) (a:E) (f:E→ℝ):run l (diff a f)=diff a (run l f):=by
 induction l with
 | nil=>rfl
 | cons b l ih=>rw [run,ih,run,qlV]
lemma qil (l:List E) (f g:E→ℝ) :
  run l (fun z=>f z+g z)=fun z=>run l f z+run l g z:=by
 induction l with
 | nil=>rfl
 | cons b l ih =>
  rw [run,ih]
  ext z
  simp only [run,diff]
  ring
lemma qin (l:List E) (s:ℝ) (f:E→ℝ) :
  run l (fun z=>s*f z)=fun z=>s*run l f z:=by
 induction l with
 | nil=>rfl
 | cons b l ih =>
  rw [run,ih]
  ext z
  simp only [run,diff,mul_sub]
lemma qqh (l:List E):run l (fun _=>0)=fun _=>0:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>simp [run,ih,diff,funext_iff]
lemma qqd (l:List E) (ha:a∈l) (h : ∀ z,f (z+a)=f z) :
  run l f=fun _=>0:=by
 induction l with
 | nil=>contradiction
 | cons b l ih =>
  rcases List.mem_cons.mp ha with rfl|hx
  ·rw [run,←qqe,show diff a f=_ from
     (funext fun z=>sub_eq_zero.mpr (h z):diff a f=fun _=>0),qqh]
  rw [run,ih hx]
  ext z
  simp [diff]
lemma qim {D:Type*} [AddCommGroup D] (n:E →+ D) (g:D→ℝ)
  (l:List E) (z:E):run l (g ∘ n) z=run (l.map n) g (n z):=by
 induction l generalizing z with
 | nil=>rfl
 | cons a l ih=>simp only [List.map_cons,run,diff,ih,map_add]
lemma qqf (a:E) (f:E→ℝ) (z:E) (i:ℤ) :
  run [a,a,a,a] f (z+i • a)=d4 (fun j=>f (z+j • a)) i:=by
 have e₂:(2:ℤ) • a=a+a:=by module
 have e₃:(3:ℤ) • a=a+a+a:=by module
 have e₄:(4:ℤ) • a=a+a+a+a:=by module
 simp only [d4,run,diff,add_smul,one_smul,e₂,e₃,e₄,add_assoc]
 ring
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
abbrev Row (K:Type):=K × K
abbrev Mat (K:Type):=Row K × Row K
def normal (t:K):Mat K →+ Row K where
 toFun z:=z.2 - t • z.1
 map_zero':=by simp
 map_add' _ _:=by simp [smul_add]; abel
@[simp] theorem qB (t:K) (z:Mat K):normal t z=z.2 - t • z.1:=rfl
def tangent (t:K) (x:Row K):Mat K:=(x,t • x)
@[simp] theorem qeq (t u:K) (x:Row K) :
  normal t (tangent u x)=(u-t) • x:=by
 simp [tangent,sub_smul]
lemma qdE {t u:K} (h:u≠t) (v:Mat K) :
  ∃ a,normal u a=0∧normal t a=normal t v:=by
 refine ⟨tangent u ((u-t)⁻¹ • normal t v),by simp [tangent],?_⟩
 rw [qeq,smul_inv_smul₀ (sub_ne_zero.mpr h)]
structure Form (K:Type) where
 a:ℝ
 b:K
 c:ℝ
namespace Form
open RCLike
def q (f:Form K) (t:K):ℝ:=
 f.a+2*(re f.b*re t+im f.b*im t)+f.c * ‖t‖^2
def det (f:Form K):=f.a*f.c - ‖f.b‖^2
def scale (f:Form K) (x:ℝ):Form K:=⟨x*f.a,x • f.b,x*f.c⟩
lemma qey (f:Form K) (x:ℝ) (t:K):(f.scale x).q t=x*f.q t:=by
 simp only [scale,q,smul_re,smul_im]
 ring
lemma qcd (f:Form K) (x:ℝ):(f.scale x).det=x^2*f.det:=by
 simp only [det,scale,norm_smul,mul_pow,ky,sq_abs]
 ring
lemma qmB (f:Form K) (t:K):f.q t =
  3*f.q (t+1)+(-3)*f.q (t+2)+f.q (t+3):=by
 norm_num [q,norm_sq_eq_def]
 ring
lemma qdF (f:Form K) (t:K) :
  (f.q (t+1)+f.q (t+(-1))-2*f.q t)/2=f.c:=by
 norm_num [q,norm_sq_eq_def]
 ring
lemma qdo (f:Form K) (t:K) :
  (f.q (t+1)-f.q (t+(-1)))/4=re f.b+f.c*re t:=by
 norm_num [q,norm_sq_eq_def]
 ring
lemma qdn (f:Form K) (t:K) :
  (f.q (t+I)-f.q (t+(-I)))/4=im f.b+f.c*im t:=by
 simp only [q,norm_sq_eq_def,map_add,map_neg,I_re]
 linear_combination I_im f.b+f.c*(I_im t)
lemma qfl (f:Form K) (t:K):f.det =
  f.q t*f.c - (re f.b+f.c*re t)^2 - (im f.b+f.c*im t)^2:=by
 simp only [q,det,norm_sq_eq_def]
 ring
lemma qjS (f:Form K) (t:K):f.det≤ f.q t*f.c:=by
 rw [qfl f t]
 nlinarith only [sq_nonneg (re f.b+f.c*re t),sq_nonneg (im f.b+f.c*im t)]
end Form
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
scoped instance rowHaar:(volume:Measure (Row K)).IsAddHaarMeasure:=
 Measure.prod.instIsAddHaarMeasure (volume:Measure K) (volume:Measure K)
scoped instance matHaar:(volume:Measure (Mat K)).IsAddHaarMeasure:=
 Measure.prod.instIsAddHaarMeasure (volume:Measure (Row K)) (volume:Measure (Row K))
section Translate
variable {E:Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ:Measure E} [μ.IsAddRightInvariant] {f g:E→ℝ} {a:E}
lemma qeI (l:List E) (h:f=ᵐ[μ] g):run l f=ᵐ[μ] run l g:=by
 induction l with
 | nil=>exact h
 | cons a l ih =>
  filter_upwards [ih,qM (p:=fun z=>run l f z=run l g z) ih a] with z hz hz'
  exact congrArg₂ (·- ·) hz' hz
end Translate
def qD (F:Mat K→ Form K) (t:K):=
 ∃ g:Row K→ℝ,(fun z=>(F z).q t)=ᵐ[volume] g ∘ normal t
def jE (f:Mat K→ℝ) (a:Mat K) (z:Mat K):=
 ∃ P:ℝ[X],P.natDegree≤3 ∧ ∀ i:ℤ,P.eval (i:ℝ)=f (z+i • a)
variable {F:Mat K→ Form K} {t:K}
lemma qD.zero (h:qD F t) (l:List (Mat K))
  {a} (ha:a∈l) (ht:normal t a=0) :
  run l (fun z=>(F z).q t)=ᵐ[volume] fun _=>0:=by
 obtain ⟨g,hg⟩:=h
 apply (qeI l hg).trans
 rw [qqd l ha (f:=g ∘ normal t) (by
  intro z
  simp only [Function.comp_apply,map_add,ht,add_zero])]
lemma qD.same (h:qD F t) {a:Mat K} (ha:normal t a=0) :
  ∀ᵐ z ∂volume, ∀ i:ℤ,(F (z+i • a)).q t=(F z).q t:=by
 obtain ⟨g,hg⟩:=h
 filter_upwards [hg,qaW (p:=fun z=>(F z).q t=g (normal t z)) hg a]
  with z hz hz' i
 rw [hz' i,map_add,map_zsmul,ha,smul_zero,add_zero]
 exact hz.symm
lemma qD.qqg (h:qD F t) (h₁:qD F (t+1))
  (h₂:qD F (t+2)) (h₃:qD F (t+3)) (v:Mat K) :
  run [v,v,v,v] (fun z=>(F z).q t)=ᵐ[volume] fun _=>0:=by
 obtain ⟨a,ha,ha'⟩:=qdE (t:=t) (u:=t+1) (by simp) v
 obtain ⟨b,hb,hb'⟩:=qdE (t:=t) (u:=t+2) (by simp) v
 obtain ⟨c,hc,hc'⟩:=qdE (t:=t) (u:=t+3) (by simp) v
 let l:=[a,b,c,a]
 let f:=fun x z=>(F z).q x
 have hz:run l (f t)=ᵐ[volume] fun _=>0:=by
  have e:f t=fun z=>3*f (t+1) z+(-3)*f (t+2) z+f (t+3) z:=
   funext fun z=>(F z).qmB t
  rw [e,qil,qil,qin,qin]
  filter_upwards [h₁.zero l (by simp [l]) ha,h₂.zero l (by simp [l]) hb,
   h₃.zero l (by simp [l]) hc] with z h₁ h₂ h₃
  unfold f
  rw [h₁,h₂,h₃]
  ring
 obtain ⟨g,hg⟩:=h
 apply (qeI [v,v,v,v] hg).trans
 have he:run [v,v,v,v] (g ∘ normal t)=run l (g ∘ normal t):=by
  ext z
  rw [qim,qim]
  simp only [l,List.map_cons,List.map_nil,ha',hb',hc']
 rw [he]
 exact (qeI l hg.symm).trans hz
lemma qD.cubic (h:qD F t) (h₁:qD F (t+1))
  (h₂:qD F (t+2)) (h₃:qD F (t+3)) (v:Mat K) :
  ∀ᵐ z ∂volume,jE (fun z=>(F z).q t) v z:=by
 let f:=fun z=>(F z).q t
 filter_upwards [qaW (p:=fun z=>run [v,v,v,v] f z=0)
  (h.qqg h₁ h₂ h₃ v) v] with z hz
 exact qlM (fun i=>f (z+i • v)) (fun i=>(qqf v f z i).symm.trans (hz i))
lemma qlK (hf : ∀ᵐ t ∂volume,qD F t) (v:Mat K) :
  ∀ᵐ t ∂volume, ∀ᵐ z ∂volume,jE (fun z=>(F z).q t) v z:=by
 filter_upwards [hf,qM hf 1,qM hf 2,qM hf 3] with t h₀ h₁ h₂ h₃
 exact h₀.cubic h₁ h₂ h₃ v
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open RCLike
def qfI (f:Mat K→ℝ) (a z:Mat K):=
 ∃ p:ℝ[X], ∀ i:ℤ,p.eval (i:ℝ)=f (z+i • a)
variable {F:Mat K→ Form K} {t:K} {v z:Mat K}
lemma qgq
  (h:jE (fun z=>(F z).q t) v z)
  (h₁:jE (fun z=>(F z).q (t+1)) v z)
  (h₂:jE (fun z=>(F z).q (t+(-1))) v z) :
  jE (fun z=>(F z).c) v z:=by
 obtain ⟨p,hp,ep⟩:=h
 obtain ⟨q,hq,eq⟩:=h₁
 obtain ⟨r,hr,er⟩:=h₂
 refine ⟨C (1/2)*(q+r+C (-2)*p),?_,?_⟩
 ·apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_add_le ..).trans
  exact max_le ((natDegree_add_le ..).trans (max_le hq hr))
   ((natDegree_C_mul_le ..).trans hp)
 intro i
 simp only [eval_mul,eval_C,eval_add,ep,eq,er]
 linarith only [(F (z+i • v)).qdF t]
lemma qoX
  (h:jE (fun z=>(F z).q t) v z)
  (h₁:jE (fun z=>(F z).q (t+1)) v z)
  (h₂:jE (fun z=>(F z).q (t+(-1))) v z)
  (h₃:jE (fun z=>(F z).q (t+I)) v z)
  (h₄:jE (fun z=>(F z).q (t+(-I))) v z) :
  qfI (fun z=>(F z).det) v z:=by
 obtain ⟨r,-,er⟩:=qgq h h₁ h₂
 obtain ⟨p,-,ep⟩:=h
 obtain ⟨p₁,-,e₁⟩:=h₁
 obtain ⟨p₂,-,e₂⟩:=h₂
 obtain ⟨p₃,-,e₃⟩:=h₃
 obtain ⟨p₄,-,e₄⟩:=h₄
 refine ⟨p*r - (C (1/4)*(p₁-p₂))^2 - (C (1/4)*(p₃-p₄))^2,?_⟩
 intro i
 simp only [eval_pow,eval_mul,eval_C,eval_sub,ep,er,e₁,e₂,e₃,e₄]
 rw [(F (z+i • v)).qfl t,←Form.qdo,←Form.qdn]
 ring
lemma qdG (hf : ∀ᵐ t ∂volume,qD F t) (v:Mat K) :
  ∀ᵐ z ∂volume,jE (fun z=>(F z).c) v z ∧
   qfI (fun z=>(F z).det) v z:=by
 have h:=qlK hf v
 obtain ⟨t,ha,hb,hc,hd,he⟩:=
  (h.and ((qM h 1).and ((qM h (-1)).and
   ((qM h I).and (qM h (-I)))))).exists
 filter_upwards [ha,hb,hc,hd,he] with z a b c d e
 exact ⟨qgq a b c,qoX a b c d e⟩
lemma qlP (hf : ∀ᵐ t ∂volume,qD F t) (h:qD F t)
  (hv:normal t v=0) :
  ∀ᵐ z ∂volume, ∃ P:ℝ[X],P.natDegree≤3 ∧
   ∀ i:ℤ,(F (z+i • v)).det≤ P.eval (i:ℝ):=by
 filter_upwards [qdG hf v,h.same hv] with z hz he
 obtain ⟨p,hp,e⟩:=hz.1
 refine ⟨C ((F z).q t)*p,(natDegree_C_mul_le ..).trans hp,?_⟩
 intro i
 rw [eval_mul,eval_C,e,←he i]
 exact Form.qjS _ _
end qa.qc
namespace qa.qc
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [μ.IsAddRightInvariant] {f:E→ℝ} {a b:E}
def window (x:E):=(1+‖x‖)⁻¹
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma vc (x:E):0 < window x:=by unfold window; positivity
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma qcT (x:E):window x≤1:=
 inv_le_one_of_one_le₀ (by linarith [kh x])
omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
lemma qjf (a:E):AEStronglyMeasurable (fun z=>window (z-a)) μ:=by
 apply Continuous.aestronglyMeasurable
 exact (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
  (fun z=>(vc (z-a) |> inv_pos.mp).ne')
omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
lemma qfe (hf:Integrable f μ) :
  Integrable (fun z=>f z*window z) μ:=by
 apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by simpa using qjf (μ:=μ) (0:E)))
 filter_upwards with z
 rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (vc _).le]
 exact mul_le_of_le_one_right (kh _) (qcT _)
omit [MeasurableSpace E] [BorelSpace E] in
lemma qrL (ha:a≠0) (z:E) :
  Tendsto (fun n:ℕ=>window (z-n • a)) atTop (𝓝 0):=by
 have h:Tendsto (fun n:ℕ=> ‖z-n • a‖) atTop atTop:=by
  apply tendsto_atTop_mono _
   (tendsto_atTop_add_const_right atTop (-‖z‖)
     ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (norm_pos_iff.mpr ha)))
  intro n
  rw [norm_sub_rev,←sub_eq_add_neg]
  apply kl _ (norm_sub_norm_le _ _)
  rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
 exact (tendsto_atTop_add_const_left atTop 1 h).inv_tendsto_atTop
lemma qis (hf:Integrable f μ) (ha:a≠0) :
  Tendsto (fun n:ℕ=> ∫ z,f (z+n • a)*window z ∂μ) atTop (𝓝 0):=by
 have h:Tendsto (fun n:ℕ=> ∫ z,f z*window (z-n • a) ∂μ) atTop
   (𝓝 (∫ _:E,(0:ℝ) ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun z=> ‖f z‖)
   (fun _=>hf.aestronglyMeasurable.mul (qjf _)) hf.norm
  ·intro n
   filter_upwards with z
   rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (vc _).le]
   exact mul_le_of_le_one_right (kh _) (qcT _)
  filter_upwards with z
  simpa using (qrL ha z).const_mul (f z)
 rw [integral_zero] at h
 apply h.congr
 intro n
 rw [←integral_add_right_eq_self (μ:=μ) (fun z=>f z*window (z-n • a)) (n • a)]
 simp
lemma qov [NeZero μ] (hf:Integrable f μ) (hp : ∀ᵐ z ∂μ,0 < f z)
  (ha:a≠0) (hb:b≠0)
  (h : ∀ᵐ z ∂μ,(∀ i:ℤ,f (z+i • a)=f z) ∨ (∀ i:ℤ,f (z+i • b)=f z)) :
  False:=by
 have hw:=qfe hf
 have hv:=(qis hf ha).add (qis hf hb)
 have ht:(∫ z,f z*window z ∂μ)≤0+0:=by
  apply ge_of_tendsto hv
  filter_upwards with n
  have h₁:=qfe (hf.comp_add_right (n • a))
  have h₂:=qfe (hf.comp_add_right (n • b))
  rw [←integral_add h₁ h₂]
  apply integral_mono_ae hw (h₁.add h₂)
  filter_upwards [h,qM hp (n • a),qM hp (n • b)] with z hz h₁ h₂
  rw [Pi.add_apply,←add_mul]
  apply kb _ (vc z).le
  rcases hz with h|h
  ·simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_right h₂.le)
  simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_left h₁.le)
 have hn:0≤ᵐ[μ] fun z=>f z*window z:=
  hp.mono fun z hz=>(kF hz (vc _)).le
 have he:=(integral_eq_zero_iff_of_nonneg_ae hn hw).mp
  (le_antisymm (by simpa using ht) (integral_nonneg_of_ae hn))
 obtain ⟨z,hz,he⟩:=(hp.and he).exists
 exact (kF hz (vc _)).ne' he
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {F:Mat K→ Form K} {t:K} {u v:Mat K} {f:Mat K→ℝ}
lemma qoT (hf : ∀ᵐ t ∂volume,qD F t)
  (hp : ∀ᵐ z ∂volume,0 < (F z).det)
  (h:qD F t) (hv:normal t (u+v)=0)
  (hm : ∀ i:ℤ, ∀ᵐ z ∂volume,
   (F (z+i • u)).det*(F (z+i • v)).det =
     (F z).det*(F (z+i • (u+v))).det) :
  ∀ᵐ z ∂volume,(∀ i:ℤ,(F (z+i • u)).det=(F z).det) ∨
   (∀ i:ℤ,(F (z+i • v)).det=(F z).det):=by
 filter_upwards [ae_all_iff.mpr hm,hp,qaW hp u,qaW hp v,
  qdG hf u,qdG hf v,qlP hf h hv] with z he hz hu hv' h₁ h₂ h₃
 obtain ⟨P,hP⟩:=h₁.2
 obtain ⟨Q,hQ⟩:=h₂.2
 obtain ⟨S,hs,hS⟩:=h₃
 by_contra! e
 obtain ⟨⟨i,hi⟩,j,hj⟩:=e
 apply qsM (P:=P) (Q:=Q) (S:=C (F z).det*S)
 ·intro n
  rw [hP]
  exact hu n
 ·intro n
  rw [hQ]
  exact hv' n
 ·refine ⟨i,?_⟩
  rw [hP,←Int.cast_zero (R:=ℝ),hP,zero_smul,add_zero]
  exact hi
 ·refine ⟨j,?_⟩
  rw [hQ,←Int.cast_zero (R:=ℝ),hQ,zero_smul,add_zero]
  exact hj
 ·exact (natDegree_C_mul_le ..).trans hs
 intro n
 rw [eval_mul,eval_C,hP,hQ,he]
 exact ka (hS n) hz.le
lemma qoz (hf : ∀ᵐ t ∂volume,qD F t)
  (hp : ∀ᵐ z ∂volume,0 < (F z).det) (hf':Integrable f volume)
  (hp' : ∀ᵐ z ∂volume,0 < f z) {G:ℝ→ℝ} (hg : ∀ᵐ z ∂volume,f z=G (F z).det)
  (h:qD F t) (hu:u≠0) (hv:v≠0) (ht:normal t (u+v)=0)
  (hm : ∀ i:ℤ, ∀ᵐ z ∂volume,
   (F (z+i • u)).det*(F (z+i • v)).det =
     (F z).det*(F (z+i • (u+v))).det):False:=by
 apply qov hf' hp' hu hv
 filter_upwards [qoT hf hp h ht hm,hg,qaW hg u,qaW hg v]
  with z hz he hu hv
 rcases hz with h|h
 ·exact Or.inl fun i=>by rw [hu i,h i,he]
 exact Or.inr fun i=>by rw [hv i,h i,he]
lemma qra (A:Mat K →+ Mat K) {s t:K} (he:s≠t)
  (hs : ∀ x,A (tangent s x)=0)
  (ht : ∀ x,A (tangent t x)=0):A=0:=by
 ext1 z
 let x:=(s-t)⁻¹ • normal t z
 have hh:normal t (tangent s x)=normal t z:=by
  rw [qeq,show x=_ from rfl,smul_inv_smul₀ (sub_ne_zero.mpr he)]
 have eq:z=tangent s x+tangent t (z.1-x):=by
  change s • x - t • x=z.2 - t • z.1 at hh
  apply Prod.ext
  ·simp [tangent]
  simp only [tangent,Prod.snd_add,smul_sub]
  linear_combination (norm:=abel) -hh
 rw [eq,map_add,hs,ht,add_zero]
 rfl
lemma qhp {A:Mat K →+ Mat K} (ha:A≠0) :
  ∀ᵐ t ∂volume, ∃ x,A (tangent t x)≠0:=by
 by_cases h : ∃ s, ∀ x,A (tangent s x)=0
 ·obtain ⟨s,hs⟩:=h
  have hu : ∀ᵐ t ∂volume,t≠s:=by simp [ae_iff]
  filter_upwards [hu] with t ht
  by_contra! he
  exact ha (qra _ ht he hs)
 push Not at h
 exact Eventually.of_forall h
lemma qqO {A B:Mat K →+ Mat K} (ha:A≠0) (hb:B≠0) :
  ∀ᵐ t ∂volume, ∃ z,normal t z=0∧A z≠0∧B z≠0:=by
 filter_upwards [qhp ha,qhp hb] with t hx hy
 obtain ⟨x,hx⟩:=hx
 obtain ⟨y,hy⟩:=hy
 have h (x):normal t (tangent t x)=0:=by rw [qeq,sub_self,zero_smul]
 by_cases he:B (tangent t x)=0
 ·by_cases he':A (tangent t y)=0
  ·refine ⟨tangent t x+tangent t y,?_,?_,?_⟩ <;> simp only [map_add,h,he,he',add_zero,zero_add]
   ·exact hx
   exact hy
  exact ⟨_,h y,he',hy⟩
 exact ⟨_,h x,hx,he⟩
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {U W:Type*} [AddCommGroup U] [AddCommGroup W] [Nontrivial U] [Nontrivial W] {F:Mat K→ Form K} {t:K} {u v:Mat K} {f:Mat K→ℝ}
lemma qqZ (A:Mat K ≃+ U × W) :
  ∀ᵐ t ∂volume, ∃ u v,u≠0∧v≠0∧normal t (u+v)=0 ∧
   (A u).2=0∧(A v).1=0:=by
 let X:Mat K →+ Mat K:=A.symm.toAddMonoidHom.comp
  (((AddMonoidHom.fst U W).prod (0:U × W →+ W)).comp A.toAddMonoidHom)
 let Y:Mat K →+ Mat K:=A.symm.toAddMonoidHom.comp
  (((0:U × W →+ U).prod (AddMonoidHom.snd U W)).comp A.toAddMonoidHom)
 have hx (z):A (X z)=((A z).1,0):=A.apply_symm_apply _
 have hy (z):A (Y z)=(0,(A z).2):=A.apply_symm_apply _
 have h₁:X≠0:=by
  obtain ⟨x,hx'⟩:=exists_ne (0:U)
  intro he
  have h:=hx (A.symm (x,0))
  apply hx'
  simpa [he] using congrArg Prod.fst h.symm
 have h₂:Y≠0:=by
  obtain ⟨y,hy'⟩:=exists_ne (0:W)
  intro he
  have h:=hy (A.symm (0,y))
  apply hy'
  simpa [he] using congrArg Prod.snd h.symm
 filter_upwards [qqO h₁ h₂] with t ht
 obtain ⟨z,hz,hx',hy'⟩:=ht
 have he:X z+Y z=z:=A.injective (by simp [hx,hy])
 exact ⟨_,_,hx',hy',he.symm ▸ hz,congrArg Prod.snd (hx z),congrArg Prod.fst (hy z)⟩
omit [Nontrivial U] [Nontrivial W] in
lemma qpe (A:Mat K ≃+ U × W) {l:U→ℝ} {r:W→ℝ}
  (h : ∀ᵐ z ∂volume,f z=l (A z).1*r (A z).2)
  (hu:(A u).2=0) (hv:(A v).1=0) (i:ℤ) :
  ∀ᵐ z ∂volume,f (z+i • u)*f (z+i • v)=f z*f (z+i • (u+v)):=by
 filter_upwards [h,qM h (i • u),qM h (i • v),qM h (i • (u+v))]
  with z hz hx hy hw
 rw [hz,hx,hy,hw]
 simp only [map_add,map_zsmul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,hu,hv,
  smul_zero,zero_add,add_zero]
 ring
lemma qlS {n:ℕ} {c:ℝ} (hn:n≠0) (hc:0 < c)
  (hd : ∀ᵐ z ∂volume,0 < (F z).det)
  (he : ∀ᵐ z ∂volume,f z=c/(F z).det^n)
  (h : ∀ᵐ z ∂volume,f (z+u)*f (z+v)=f z*f (z+(u+v))) :
  ∀ᵐ z ∂volume,(F (z+u)).det*(F (z+v)).det=(F z).det*(F (z+(u+v))).det:=by
 filter_upwards [hd,qM hd u,qM hd v,qM hd (u+v),
  he,qM he u,qM he v,qM he (u+v),h]
  with z hz hu hv hw ez eu ev ew h
 rw [ez,eu,ev,ew,div_mul_div_comm,div_mul_div_comm] at h
 apply (pow_left_inj₀ (kF hu hv).le (kF hz hw).le hn).mp
 rw [mul_pow,mul_pow]
 exact (mul_left_cancel₀ (kF hc hc).ne'
  ((div_eq_div_iff (by positivity) (by positivity)).mp h)).symm
lemma qou {n:ℕ} {c:ℝ} (hn:n≠0) (hc:0 < c)
  (hf : ∀ᵐ t ∂volume,qD F t) (hd : ∀ᵐ z ∂volume,0 < (F z).det)
  (hi:Integrable f volume) (he : ∀ᵐ z ∂volume,f z=c/(F z).det^n)
  (A:Mat K ≃+ U × W) {l:U→ℝ} {r:W→ℝ}
  (h : ∀ᵐ z ∂volume,f z=l (A z).1*r (A z).2):False:=by
 obtain ⟨t,ht,u,v,hu,hv,ht',hx,hy⟩:=(hf.and (qqZ A)).exists
 have hp : ∀ᵐ z ∂volume,0 < f z:=by
  filter_upwards [he,hd] with z hz hd
  rw [hz]
  exact div_pos hc (pow_pos hd _)
 apply qoz (G:=fun x=>c/x^n) hf hd hi hp he ht hu hv ht'
 intro i
 rw [smul_add]
 exact qlS hn hc hd he (by simpa only [smul_add] using qpe A h hx hy i)
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {X Y Z W:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W] {μ:Measure X} {ν:Measure Y} {ρ:Measure Z} {κ:Measure W}
def qg (μ:Measure X) (f:X→ Y) (ν:Measure Y):=
 ∀ p:Y→ Prop,MeasurableSet {y | p y} → ((∀ᵐ x ∂μ,p (f x)) ↔ ∀ᵐ y ∂ν,p y)
namespace qg
variable {f:X→ Y} {g:Y→ Z}
lemma qhA (h:MeasurePreserving f μ ν):qg μ f ν:=by
 intro p hp
 rw [ae_iff,ae_iff]
 change μ (f ⁻¹' ({y | p y})ᶜ)=0 ↔ _
 rw [h.measure_preimage hp.compl.nullMeasurableSet]
 rfl
lemma comp (h:qg μ f ν) (k:qg ν g ρ) (hg:Measurable g) :
  qg μ (g ∘ f) ρ:=by
 intro p hp
 exact (h (p ∘ g) (hg hp)).trans (k p hp)
lemma congr (h:qg μ f ν) {f':X→ Y} (he : ∀ᵐ x ∂μ,f x=f' x) :
  qg μ f' ν:=by
 intro p hp
 rw [←h p hp]
 apply eventually_congr
 filter_upwards [he] with x hx
 rw [hx]
lemma prod [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite κ] {g:Z→ W}
  (h:qg μ f ν) (k:qg ρ g κ) (hf:Measurable f) (hg:Measurable g) :
  qg (μ.prod ρ) (Prod.map f g) (ν.prod κ):=by
 intro p hp
 have hfg:Measurable (Prod.map f g):=hf.prodMap hg
 rw [Measure.ae_prod_iff_ae_ae (p:=fun x=>p (Prod.map f g x)) (hfg hp),Measure.ae_prod_iff_ae_ae hp]
 refine Iff.trans ?_ (h (fun y=> ∀ᵐ w ∂κ,p (y,w)) (qar hp))
 apply eventually_congr
 filter_upwards with x
 exact k (fun w=>p (f x,w)) (measurable_prodMk_left hp)
end qg
end qa.qc
namespace qa.qc
variable {X Y Z:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ:Measure X} {ν:Measure Y} {ρ:Measure Z}
namespace qg
lemma refl (μ:Measure X):qg μ id μ:=by intro _ _; rfl
lemma map {f:X→ Y} (hf:Measurable f) :
  qg μ f (μ.map f):=qhA ⟨hf,rfl⟩
lemma cancel {f:X→ Y} {g:Y→ Z} (h:qg μ f ν)
  (k:qg μ (g ∘ f) ρ) (hg:Measurable g):qg ν g ρ:=by
 intro p hp
 exact (h (p ∘ g) (hg hp)).symm.trans (k p hp)
lemma qgK [SFinite ν] [SFinite ρ] {f:X→ Y→ Z}
  (h:qg (μ.prod ν) (fun z=>(z.1,f z.1 z.2)) (μ.prod ρ))
  (hf:Measurable (fun z:X × Y=>f z.1 z.2)) {p:X × Z→ Prop}
  (hp:MeasurableSet {z | p z}) :
  ∀ᵐ x ∂μ,(∀ᵐ y ∂ν,p (x,f x y)) ↔ (∀ᵐ z ∂ρ,p (x,z)):=by
 let l:=fun x=> ∀ᵐ y ∂ν,p (x,f x y)
 let r:=fun x=> ∀ᵐ z ∂ρ,p (x,z)
 have hp':MeasurableSet {z:X × Y | p (z.1,f z.1 z.2)}:=
  (measurable_fst.prodMk hf) hp
 have hl:MeasurableSet {x | l x}:=
  qar (p:=fun z=>p (z.1,f z.1 z.2)) hp'
 have hr:MeasurableSet {x | r x}:=qar hp
 have he (q:X→ Prop) (hq:MeasurableSet {x | q x}) :
   (∀ᵐ x ∂μ,q x→ l x) ↔ ∀ᵐ x ∂μ,q x→ r x:=by
  have h₁:=qjr (p:=fun z:X × Y=>q z.1) (measurable_fst hq) hp'
  have h₂:=qjr (p:=fun z:X × Z=>q z.1) (measurable_fst hq) hp
  have hw:=h (fun z=>q z.1→ p z) h₂
  rw [Measure.ae_prod_iff_ae_ae h₁,Measure.ae_prod_iff_ae_ae h₂] at hw
  simp only [eventually_imp_distrib_left] at hw
  exact hw
 filter_upwards [(he l hl).mp (by simp),(he r hr).mpr (by simp)] with x hx hy
 exact ⟨hx,hy⟩
end qg
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {μ ν:Measure (Row K)} {r s:K} {p:Row K→ Prop}
def Shear (μ ν:Measure (Row K)) (r:K):Prop:=
 ∃ ρ:Measure (Row K),SFinite ρ ∧
  qg (μ.prod ν) (fun z=>(z.1,z.2+r • z.1)) (μ.prod ρ)
abbrev Pair (K:Type):=Row K × Row K
def delta (x:Pair K):=x.1 - x.2
lemma qtu:Continuous (delta (K:=K)):=continuous_fst.sub continuous_snd
lemma Shear.qrq [SFinite ν] (h:Shear μ ν r)
  (hp:MeasurableSet {b | p b}) :
  ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,(∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (b+r • (y-x))):=by
 obtain ⟨ρ,hρ,h⟩:=h
 have hm:Measurable (fun z:Pair K=>z.2+r • z.1):=by fun_prop
 have hi:=h.qgK (f:=fun a b=>b+r • a) hm (p:=fun z=>p (z.2-r • z.1))
  ((show Measurable (fun z:Pair K=>z.2-r • z.1) by fun_prop) hp)
 filter_upwards [hi] with x hx
 have hu:=h.qgK (f:=fun a b=>b+r • a) hm (p:=fun z=>p (z.2-r • x))
  ((show Measurable (fun z:Pair K=>z.2-r • x) by fun_prop) hp)
 filter_upwards [hu] with y hy
 simp only [add_sub_cancel_right] at hx
 rw [hx,←hy]
 simp only [smul_sub,add_sub_assoc]
lemma Shear.single [SFinite μ] [SFinite ν] (h:Shear μ ν r)
  (hp:MeasurableSet {b | p b}) :
  ∀ᵐ x ∂μ.prod μ,(∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (b+r • delta x)):=by
 have hm:MeasurableSet {x:Pair K | (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (b+r • delta x))}:=by
  refine qfx (MeasurableSet.const _) ?_
  apply qar (p:=fun z:Pair K × Row K=>p (z.2+r • delta z.1))
  exact (show Measurable (fun z:Pair K × Row K=>z.2+r • delta z.1) by unfold delta; fun_prop) hp
 apply (Measure.ae_prod_iff_ae_ae hm).mpr
 exact (Measure.ae_ae_comm hm).mpr (h.qrq hp)
abbrev Quad (K:Type):=Pair K × Pair K
def shift (a:Row K) (d:Quad K) (b:Row K):=
 b+a.2 • delta d.2+a.1 • delta d.1
lemma Shear.double [SFinite μ] [SFinite ν] (h:Shear μ ν r) (k:Shear μ ν s)
  (hp:MeasurableSet {b | p b}) :
  ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
   (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (shift (r,s) d b)):=by
 have hm:MeasurableSet {d:Quad K |
   (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (shift (r,s) d b))}:=by
  refine qfx (MeasurableSet.const _) ?_
  apply qar (p:=fun z:Quad K × Row K=>p (shift (r,s) z.1 z.2))
  exact (show Measurable (fun z:Quad K × Row K=>shift (r,s) z.1 z.2) by
   unfold shift delta; fun_prop) hp
 apply (Measure.ae_prod_iff_ae_ae hm).mpr
 filter_upwards [h.single hp] with x hx
 filter_upwards [k.single (p:=fun b=>p (b+r • delta x))
  ((show Measurable (fun b=>b+r • delta x) by unfold delta; fun_prop) hp)] with y hy
 exact hx.trans hy
set_option maxHeartbeats 2000000 in
lemma qku [SFinite μ] [SFinite ν] (h : ∀ᵐ r ∂volume,Shear μ ν r)
  (hp:MeasurableSet {b | p b}) :
  ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),(∀ᵐ b ∂ν,p b) ↔
   (∀ᵐ a ∂(volume:Measure (Row K)), ∀ᵐ b ∂ν,p (shift a d b)):=by
 have hm:MeasurableSet {z:Row K × Quad K |
   (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (shift z.1 z.2 b))}:=by
  refine qfx (MeasurableSet.const _) ?_
  apply qar (p:=fun z:(Row K × Quad K) × Row K=>p (shift z.1.1 z.1.2 z.2))
  exact (show Measurable (fun z:(Row K × Quad K) × Row K=>shift z.1.1 z.1.2 z.2) by
   unfold shift delta; fun_prop) hp
 have hh : ∀ᵐ a ∂(volume:Measure (Row K)), ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
   (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (shift a d b)):=by
  have hh':MeasurableSet {a:Row K | ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
     (∀ᵐ b ∂ν,p b) ↔ (∀ᵐ b ∂ν,p (shift a d b))}:=qar hm
  apply (Measure.ae_prod_iff_ae_ae hh').mpr
  filter_upwards [h] with r hr
  filter_upwards [h] with s hs
  exact hr.double hs hp
 filter_upwards [(Measure.ae_ae_comm (p:=fun a d=>(∀ᵐ b ∂ν,p b) ↔
  (∀ᵐ b ∂ν,p (shift a d b))) hm).mp hh] with d hd
 exact eventually_const.symm.trans (eventually_congr hd)
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {μ ν:Measure (Row K)} {r:K} {p:Row K→ Prop}
section Haar
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {m₀:Measure E} [m₀.IsAddHaarMeasure]
lemma qg.linear (e:E ≃ₗ[ℝ] E):qg m₀ e m₀:=
 fun _ _=>qsn e
end Haar
def Full (μ:Measure (Row K)):=
 ∀ f:Row K→ₗ[K] K,f≠0 → ∀ c:K, ¬∀ᵐ x ∂μ,f x=c
lemma Full.choose [SFinite μ] [NeZero μ] (h:Full μ) {p:Pair K→ Prop}
  (hp : ∀ᵐ x ∂μ.prod μ,p x) (f:Row K→ₗ[K] K) (hf:f≠0) :
  ∃ x,p x∧f (delta x)≠0:=by
 by_contra! he
 obtain ⟨x,hx⟩:=(Measure.ae_ae_of_ae_prod hp).exists
 apply h f hf (f x)
 filter_upwards [hx] with y hy
 exact (sub_eq_zero.mp ((map_sub f x y).symm.trans (he _ hy))).symm
def area (x:Row K):Row K→ₗ[K] K where
 toFun y:=x.1*y.2 - x.2*y.1
 map_add':=by intros; simp; ring
 map_smul':=by intros; simp; ring
lemma area_apply (x y:Row K) : area x y=x.1*y.2-x.2*y.1:=rfl
lemma qfM {x:Row K} (hx:x≠0):area x≠0:=by
 intro he
 have h₁:=DFunLike.congr_fun he (0,1)
 have h₂:=DFunLike.congr_fun he (1,0)
 simp [area] at h₁ h₂
 exact hx (Prod.ext h₁ h₂)
lemma Full.qlW [SFinite μ] [NeZero μ] (h:Full μ) {p:Quad K→ Prop}
  (hp : ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),p d) :
  ∃ d,p d∧area (delta d.1) (delta d.2)≠0:=by
 obtain ⟨x,hx,h₁⟩:=h.choose (Measure.ae_ae_of_ae_prod hp)
  (area (1,0)) (qfM (by simp))
 have hn:delta x≠0:=fun he=>h₁ (by rw [he,map_zero])
 obtain ⟨y,hy,h₂⟩:=h.choose hx (area (delta x)) (qfM hn)
 exact ⟨(x,y),hy,h₂⟩
def combine (x y:Row K):Row K→ₗ[K] Row K where
 toFun a:=a.2 • y+a.1 • x
 map_add':=by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
 map_smul':=by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]
lemma qlo {x y:Row K} (h:area x y≠0) :
  Function.Bijective (combine x y):=by
 suffices hh:Function.Injective (combine x y) from ⟨hh,LinearMap.surjective_of_injective hh⟩
 rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro a ha
 have e₁:=congrArg (area y) ha
 have e₂:=congrArg (area x) ha
 change area y (a.2 • y+a.1 • x)=area y 0 at e₁
 change area x (a.2 • y+a.1 • x)=area x 0 at e₂
 have e (z:Row K):area z z=0:=sub_eq_zero.mpr (kP ..)
 have h':area y x≠0:=by
  rw [show area y x = -(area x y) from by simp [area]; ring]
  exact neg_ne_zero.mpr h
 simp only [map_add,map_smul,map_zero,e,mul_zero,zero_add,add_zero,smul_eq_mul] at e₁ e₂
 exact Prod.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero h' e₁)
  (eq_zero_of_ne_zero_of_mul_right_eq_zero h e₂)
lemma qnb {d:Quad K} (hd:area (delta d.1) (delta d.2)≠0)
  (b:Row K):qg volume (fun a=>shift a d b) volume:=by
 let e:=(LinearEquiv.ofBijective _ (qlo hd)).restrictScalars ℝ
 have hh:=(qg.linear (m₀:=volume) e).comp
  (qg.qhA (measurePreserving_add_left volume b))
  (measurable_const.add measurable_id)
 apply hh.congr
 filter_upwards with a
 change b+(a.2 • delta d.2+a.1 • delta d.1)=_
 rw [shift,add_assoc]
lemma Full.volume [SFinite μ] [SFinite ν] [NeZero μ] [NeZero ν] (h:Full μ)
  (hs : ∀ᵐ r ∂volume,Shear μ ν r):qg ν id volume:=by
 intro p hp
 obtain ⟨d,he,hd⟩:=h.qlW (qku hs hp)
 have hs':MeasurableSet {z:Row K × Row K | p (shift z.1 d z.2)}:=
  (show Measurable (fun z:Row K × Row K=>shift z.1 d z.2) by unfold shift delta; fun_prop) hp
 apply he.trans
 rw [Measure.ae_ae_comm hs']
 refine Iff.trans ?_ (eventually_const (f:=ae ν))
 apply eventually_congr
 filter_upwards with b
 exact qnb hd b p hp
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {μ:Measure (Mat K)} {t u v:K}
def offsets (u v:K) (z:Mat K):=(normal u z,normal v z)
def marginal (μ:Measure (Mat K)) (u:K):=μ.map (normal u)
lemma qaJ (u:K):Continuous (normal u):=
 show Continuous (fun z:Mat K=>z.2-u • z.1) by fun_prop
lemma qaL (u v:K):Continuous (offsets u v):=
 (qaJ u).prodMk (qaJ v)
instance marginalFinite [IsFiniteMeasure μ]:IsFiniteMeasure (marginal μ u):=by
 unfold marginal
 infer_instance
instance marginalNz [NeZero μ]:NeZero (marginal μ u):=
 ⟨(Measure.map_ne_zero_iff (qaJ u).measurable.aemeasurable).mpr (NeZero.ne _)⟩
def vT (μ:Measure (Mat K)) (u v:K):=
 qg μ (offsets u v) ((marginal μ u).prod (marginal μ v))
def jm (μ:Measure (Mat K)):=
 ∀ f:Row K→ₗ[K] K,f≠0 → ∀ a b:K, ¬∀ᵐ z ∂μ,f z.1=a∧f z.2=b
lemma qox (u v t:K) (z:Mat K) :
  (v-u) • normal t z=(v-t) • normal u z+(t-u) • normal v z:=by
 simp only [qB]
 module
lemma qhq {p:Row K→ Prop} (hp:MeasurableSet {x | p x}) :
  (∀ᵐ x ∂marginal μ t,p x) ↔ ∀ᵐ z ∂μ,p (normal t z):=
 ae_map_iff (qaJ t).measurable.aemeasurable hp
lemma qio (f:Row K→ₗ[K] K) (t:K) (z:Mat K) :
  f (normal t z)=f z.2 - t*f z.1:=by rw [qB,map_sub,map_smul,smul_eq_mul]
lemma qlZ (h:jm μ) (f:Row K→ₗ[K] K) (hf:f≠0)
  (htu:u≠t) {a b:K} (ha : ∀ᵐ z ∂μ,f (normal t z)=a)
  (hb : ∀ᵐ z ∂μ,f (normal u z)=b):False:=by
 apply h f hf ((a-b)/(u-t)) (a+t*((a-b)/(u-t)))
 filter_upwards [ha,hb] with z ha hb
 rw [qio] at ha hb
 have he:f z.1=(a-b)/(u-t):=by
  rw [eq_div_iff (sub_ne_zero.mpr htu)]
  linear_combination ha - hb
 exact ⟨he,by rw [←he]; linear_combination ha⟩
set_option maxHeartbeats 2000000 in
lemma qmW [IsFiniteMeasure μ] [NeZero μ]
  (h:jm μ) (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume,vT μ u v) (t:K) :
  Full (marginal μ t):=by
 obtain ⟨u,hu,htu⟩:=(ht.and (vd t)).exists
 obtain ⟨v,hv,htv⟩:=(hu.and (vd t)).exists
 intro f hf c hc
 have hm:=f.continuous_of_finiteDimensional.measurable
 have hh:=(qhq (μ:=μ) (t:=t) (p:=fun x=>f x=c)
  (measurableSet_eq_fun hm measurable_const)).mp hc
 let P:=fun x:Mat K=>(v-u)*c=(v-t)*f x.1+(t-u)*f x.2
 have he : ∀ᵐ x ∂(marginal μ u).prod (marginal μ v),P x:=by
  apply (hv P (measurableSet_eq_fun measurable_const (by fun_prop))).mp
  filter_upwards [hh] with z hz
  have h':=congrArg f (qox u v t z)
  simp only [map_add,map_smul,smul_eq_mul,hz] at h'
  exact h'
 obtain ⟨y,hy⟩:=(Measure.ae_ae_of_ae_prod
  (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)).exists
 let b:=((v-u)*c - (t-u)*f y)/(v-t)
 apply qlZ h f hf htu (b:=b) hh
 apply (qhq (μ:=μ) (t:=u) (p:=fun x=>f x=b)
  (measurableSet_eq_fun hm measurable_const)).mp
 filter_upwards [hy] with x hx
 change (v-u)*c=(v-t)*f x+(t-u)*f y at hx
 rw [show b=_ from rfl,eq_div_iff (sub_ne_zero.mpr htv),kP]
 exact (eq_sub_iff_add_eq.mpr hx.symm)
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {μ:Measure (Mat K)} {u v r:K}
lemma qqx (u v:K) (hr:1+r≠0) (z:Mat K) :
  normal v z+r • normal u z=(1+r) • normal ((v+r*u)/(1+r)) z:=by
 simp only [qB,smul_sub,smul_smul]
 rw [mul_div_cancel₀ _ hr]
 module
lemma qqy [IsFiniteMeasure μ] (h:vT μ u v)
  (hr:1+r≠0) (h':vT μ u ((v+r*u)/(1+r))) :
  Shear (marginal μ u) (marginal μ v) r:=by
 let w:=(v+r*u)/(1+r)
 let f:=fun x:Row K=>(1+r) • x
 have hf:Measurable f:=by unfold f; fun_prop
 let ρ:=(marginal μ w).map f
 refine ⟨ρ,by unfold ρ; infer_instance,?_⟩
 let g:=fun z:Mat K=>(z.1,z.2+r • z.1)
 apply qg.cancel (g:=g) h _ (by unfold g; fun_prop)
 have ht:=(qg.refl (marginal μ u)).prod
  (qg.map (μ:=marginal μ w) hf) measurable_id hf
 apply (qg.comp h' ht (measurable_id.prodMap hf)).congr
 filter_upwards with z
 exact Prod.ext rfl (qqx u v hr z).symm
lemma qhD [IsFiniteMeasure μ] [NeZero μ] (h:jm μ)
  (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume,vT μ u v) :
  ∀ᵐ v ∂volume,qg (marginal μ v) id volume:=by
 obtain ⟨u,hu⟩:=ht.exists
 filter_upwards [hu,qsL u hu] with v hv hh
 apply (qmW h ht u).volume
 filter_upwards [hh,vd (-1:K)] with r hr he
 exact qqy hv (by simpa [add_comm] using sub_ne_zero.mpr he) hr
def qhJ (u v:K):Mat K→ₗ[K] Mat K where
 toFun:=offsets u v
 map_add':=by intro x y; simp only [offsets,map_add];rfl
 map_smul':=by
  intro r z
  simp only [offsets,qB,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module
lemma pairBij (h:u≠v):Function.Bijective (qhJ u v):=by
 suffices hi:Function.Injective (qhJ u v) from ⟨hi,LinearMap.surjective_of_injective hi⟩
 rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro z hz
 have hu:z.2=u • z.1:=sub_eq_zero.mp (congrArg Prod.fst hz)
 have hv:z.2=v • z.1:=sub_eq_zero.mp (congrArg Prod.snd hz)
 have hx:(u-v) • z.1=0:=by rw [sub_smul,←hu,←hv,sub_self]
 have he:=(smul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
 exact Prod.ext he (hu.trans (by rw [he,smul_zero];rfl))
def qgn (h:u≠v):=(LinearEquiv.ofBijective _ (pairBij h)).restrictScalars ℝ
lemma qoV [IsFiniteMeasure μ] [NeZero μ] (h:jm μ)
  (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume,vT μ u v) :
  qg μ id volume:=by
 have hv:=qhD h ht
 obtain ⟨u,hu,hu'⟩:=(ht.and hv).exists
 obtain ⟨v,hv,hv',he⟩:=(hu.and (hv.and (vd u))).exists
 let e:=qgn he.symm
 have hp:qg μ e volume:=
  qg.comp (f:=offsets u v) (g:=Prod.map id id) hv
   (hu'.prod hv' measurable_id measurable_id) (measurable_id.prodMap measurable_id)
 have hk:=hp.comp (qg.linear e.symm) e.symm.continuous_of_finiteDimensional.measurable
 exact hk.congr (Eventually.of_forall e.symm_apply_apply)
section Density
variable {X:Type*} [MeasurableSpace X] {m n:Measure X}
lemma qg.ac (h:qg m id n):m ≪ n:=by
 apply Measure.AbsolutelyContinuous.mk
 intro s hs he
 have hf:=h (fun x=>x ∉ s) hs.compl
 simpa [ae_iff] using hf.mpr (by simpa [ae_iff] using he)
lemma qg.reverse (h:qg m id n):qg n id m:=
 fun p hp=>(h p hp).symm
def density (m n:Measure X) (x:X):=(m.rnDeriv n x).toReal
lemma qlR [IsFiniteMeasure m]:Integrable (density m n) n:=
 Measure.integrable_toReal_rnDeriv
end Density
end qa.qc
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X}
open MeasurableSpace
def tests (X:Type*) [MeasurableSpace X] [CountablyGenerated X]:=
 generateSetAlgebra (countableGeneratingSet X)
lemma qeS (X:Type*) [MeasurableSpace X] [CountablyGenerated X] :
  (tests X).Countable:=countable_generateSetAlgebra countable_countableGeneratingSet
lemma qeT (X:Type*) [m:MeasurableSpace X] [CountablyGenerated X] :
  generateFrom (tests X)=m:=by
 rw [tests,generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
lemma qeU [CountablyGenerated X] {A:Set X} (h:A∈tests X):MeasurableSet A:=by
 rw [←qeT X]
 exact measurableSet_generateFrom h
lemma qeV [CountablyGenerated X]:IsPiSystem (tests X):=
 fun _ hs _ ht _=>isSetAlgebra_generateSetAlgebra.inter_mem hs ht
lemma qcO [CountablyGenerated X]:univ∈tests X:=
 isSetAlgebra_generateSetAlgebra.univ_mem
lemma qre [CountablyGenerated X] {m n:Measure X} (hm:m univ ≠ ∞)
  (he : ∀ A∈tests X,m A=n A):m=n:=
 Measure.ext_of_generateFrom_of_iUnion (tests X) (fun _=>univ)
  (qeT X).symm qeV (Set.iUnion_const _) (fun _=>qcO) (fun _=>hm) he
lemma qrf [CountablyGenerated X] {m n:Measure (X × X)}
  (hm:m univ ≠ ∞)
  (he : ∀ A∈tests X, ∀ B∈tests X,m (A ×ˢ B)=n (A ×ˢ B)):m=n:=by
 have hs:IsCountablySpanning (tests X):=⟨fun _=>univ,fun _=>qcO,Set.iUnion_const _⟩
 have hg:=generateFrom_prod_eq hs hs
 rw [qeT] at hg
 apply Measure.ext_of_generateFrom_of_iUnion _ (fun _=>univ) hg (qeV.prod qeV)
  (Set.iUnion_const _) _ (fun _=>hm)
 ·intro s h
  obtain ⟨A,hA,B,hB,rfl⟩:=h
  exact he A hA B hB
 exact fun _=>⟨univ,qcO,univ,qcO,univ_prod_univ⟩
lemma qkn [CountablyGenerated Y] {M N:X→ Measure Y}
  (hf : ∀ᵐ x ∂μ,M x univ ≠ ∞)
  (h : ∀ A,MeasurableSet A → ∀ᵐ x ∂μ,M x A=N x A) :
  M=ᵐ[μ] N:=by
 have ht : ∀ᵐ x ∂μ, ∀ A∈tests Y,M x A=N x A:=
  (ae_ball_iff (qeS Y)).mpr fun _ ha=>h _ (qeU ha)
 filter_upwards [hf,ht] with x hx ht
 exact qre hx ht
lemma qko [CountablyGenerated Y] {M N:X→ Measure (Y × Y)}
  (hf : ∀ᵐ x ∂μ,M x univ ≠ ∞)
  (h : ∀ A,MeasurableSet A → ∀ B,MeasurableSet B →
   ∀ᵐ x ∂μ,M x (A ×ˢ B)=N x (A ×ˢ B)) :
  M=ᵐ[μ] N:=by
 have ht : ∀ᵐ x ∂μ, ∀ A∈tests Y, ∀ B∈tests Y,
   M x (A ×ˢ B)=N x (A ×ˢ B):=by
  rw [ae_ball_iff (qeS Y)]
  intro A hA
  rw [ae_ball_iff (qeS Y)]
  exact fun _ hB=>h _ (qeU hA) _ (qeU hB)
 filter_upwards [hf,ht] with x hx ht
 exact qrf hx ht
def qJ (μ:Measure X) (L:Measure (X × Y)) (A:X→ Measure Y):Prop:=
 ∀ s:Set Y,MeasurableSet s→ Measurable (fun t=>A t s) ∧
  ∀ U:Set X,MeasurableSet U→ L (U ×ˢ s) = ∫⁻ t in U,A t s ∂μ
variable {L:Measure (X × Y)} {A:X→ Measure Y} {B:X × X→ Measure (Y × Y)}
lemma qJ.total (h:qJ μ L A) (s:Set Y) (hs:MeasurableSet s) :
  (∫⁻ t,A t s ∂μ)=L (univ ×ˢ s):=by
 simpa using ((h s hs).2 univ MeasurableSet.univ).symm
lemma qJ.finite [IsFiniteMeasure L] (h:qJ μ L A) :
  ∀ᵐ t ∂μ,IsFiniteMeasure (A t):=by
 have h':=ae_lt_top (μ:=μ) (h univ MeasurableSet.univ).1 (by
  rw [h.total _ MeasurableSet.univ]
  exact measure_ne_top _ _)
 exact h'.mono fun _ ht=>⟨ht⟩
def vF (z:(X × Y) × (X × Y)):=((z.1.1,z.2.1),(z.1.2,z.2.2))
lemma qdZ :
  Measurable (vF (X:=X) (Y:=Y)):=by unfold vF; fun_prop
lemma qJ.rect [SFinite μ] [IsFiniteMeasure L] (h:qJ μ L A)
  (h':qJ (μ.prod μ) ((L.prod L).map vF) B)
  (s t:Set Y) (hs:MeasurableSet s) (ht:MeasurableSet t) :
  ∀ᵐ x ∂μ.prod μ,A x.1 s*A x.2 t=B x (s ×ˢ t):=by
 have hm:=(h s hs).1
 have hn:=(h t ht).1
 have hh:=(hm.comp measurable_fst).mul (hn.comp measurable_snd)
 apply ae_eq_of_setLIntegral_prod_eq (μ:=μ.prod μ) (f:=fun x=>A x.1 s*A x.2 t)
  (g:=fun x=>B x (s ×ˢ t)) hh.aemeasurable (h' _ (hs.prod ht)).1.aemeasurable
 ·rw [lintegral_prod_mul hm.aemeasurable hn.aemeasurable,h.total s hs,h.total t ht]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
 intro U hU V hV
 rw [←(h' _ (hs.prod ht)).2 _ (hU.prod hV),Measure.map_apply qdZ
  ((hU.prod hV).prod (hs.prod ht))]
 have he:vF ⁻¹' ((U ×ˢ V) ×ˢ s ×ˢ t)=(U ×ˢ s) ×ˢ V ×ˢ t:=by
  ext z
  simp only [mem_preimage,vF,mem_prod]
  tauto
 rw [he,Measure.prod_prod,(h s hs).2 _ hU,(h t ht).2 _ hV,←Measure.prod_restrict]
 exact lintegral_prod_mul hm.aemeasurable hn.aemeasurable
lemma qJ.pairs [SFinite μ] [IsFiniteMeasure L] [CountablyGenerated Y]
  (h:qJ μ L A) (h':qJ (μ.prod μ) ((L.prod L).map vF) B) :
  ∀ᵐ x ∂μ.prod μ,(A x.1).prod (A x.2)=B x:=by
 have hx : ∀ᵐ x ∂μ.prod μ,IsFiniteMeasure (A x.1)∧IsFiniteMeasure (A x.2):=
  (Measure.quasiMeasurePreserving_fst.ae h.finite).and
   (Measure.quasiMeasurePreserving_snd.ae h.finite)
 refine qko (M:=fun x:X × X=>(A x.1).prod (A x.2)) (N:=B) ?_ ?_
 ·filter_upwards [hx] with x hh
  obtain ⟨h₁,h₂⟩:=hh
  exact measure_ne_top _ _
 intro s hs t ht
 filter_upwards [hx,h.rect h' s t hs ht] with x hx he
 obtain ⟨h₁,h₂⟩:=hx
 exact (Measure.prod_prod ..).trans he
end qa.qc
namespace qa.qc
variable {X Y Z:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ:Measure X} {ν:Measure Y} {ρ:Measure Z}
def slice (ρ:Measure Z) (g:X × Z→ Y) (w:X × Z→ℝ≥0∞) (t:X):=
 (ρ.withDensity (fun z=>w (t,z))).map (fun z=>g (t,z))
def labeled (μ:Measure X) (ρ:Measure Z) (g:X × Z→ Y) (w:X × Z→ℝ≥0∞):=
 ((μ.prod ρ).withDensity w).map (fun x=>(x.1,g x))
variable {g:X × Z→ Y} {w:X × Z→ℝ≥0∞}
lemma qcI (hg:Measurable g) (t:X) {s:Set Y} (hs:MeasurableSet s) :
  slice ρ g w t s = ∫⁻ z,(g ⁻¹' s).indicator w (t,z) ∂ρ:=by
 have hm:Measurable (fun z=>g (t,z)):=hg.comp measurable_prodMk_left
 rw [slice,Measure.map_apply hm hs,withDensity_apply _ (hm hs),←lintegral_indicator (hm hs)]
 rfl
lemma qhh [SFinite μ] [SFinite ρ] (hg:Measurable g) (hw:Measurable w) :
  qJ μ (labeled μ ρ g w) (slice ρ g w):=by
 intro s hs
 have he:(fun t=>slice ρ g w t s) =
   fun t=> ∫⁻ z,(g ⁻¹' s).indicator w (t,z) ∂ρ:=funext fun _=>qcI hg _ hs
 have hm:=hw.indicator (hg hs)
 refine ⟨he.symm ▸ hm.lintegral_prod_right',?_⟩
 intro U hU
 have h:Measurable (fun x=>(x.1,g x)):=measurable_fst.prodMk hg
 rw [labeled,Measure.map_apply h (hU.prod hs),withDensity_apply _ (h (hU.prod hs))]
 have he':(fun x=>(x.1,g x)) ⁻¹' (U ×ˢ s)=(g ⁻¹' s) ∩ (U ×ˢ univ):=by
  ext x
  simp [and_comm]
 rw [he',←Measure.restrict_restrict (hg hs),←lintegral_indicator (hg hs),
  setLIntegral_prod _ hm.aemeasurable]
 simp only [Measure.restrict_univ,qcI hg _ hs]
lemma qg.weight {w:X→ℝ≥0∞}
  (hw:Measurable w) (hp : ∀ᵐ x ∂μ,w x≠0) :
  qg μ id (μ.withDensity w):=by
 intro p _
 exact ⟨fun h=>(withDensity_absolutelyContinuous μ w).ae_le h,
  fun h=>(withDensity_absolutelyContinuous' hw.aemeasurable hp).ae_le h⟩
lemma qiy (t:X) (hg:Measurable g) (hw:Measurable w)
  (hp : ∀ᵐ z ∂ρ,w (t,z)≠0) :
  qg ρ (fun z=>g (t,z)) (slice ρ g w t):=by
 have hm:Measurable (fun z=>g (t,z)):=hg.comp measurable_prodMk_left
 have h:Measurable (fun z=>w (t,z)):=hw.comp measurable_prodMk_left
 exact (qg.weight h hp).comp (qg.map hm) hm
lemma qg.transfer {f:X→ Y} {m:Measure Y} (h:qg μ f ν)
  (h':qg μ f m):qg ν id m:=
 fun p hp=>(h p hp).symm.trans (h' p hp)
lemma qg.qrk {f:X→ Y} (h:qg μ f ν)
  (hf:Measurable f):qg ν id (μ.map f):=
 h.transfer (qg.map hf)
lemma qg.trans {f:X→ Y} {m:Measure Y} (h:qg μ f ν)
  (h':qg ν id m):qg μ f m:=
 fun p hp=>(h p hp).trans (h' p hp)
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {Z:Ω→ Mat K} {w:K × Ω→ℝ≥0∞} {j:Row K × Ω→ℝ≥0∞}
def qcG (Z:Ω→ Mat K) (x:K × Ω):=normal x.1 (Z x.2)
def qaB (Z:Ω→ Mat K) (x:Row K × Ω):=
 offsets x.1.1 x.1.2 (Z x.2)
lemma qcH (hz:Measurable Z):Measurable (qcG Z):=by
 unfold qcG
 simp only [qB]
 fun_prop
lemma qce (hz:Measurable Z):Measurable (qaB Z):=by
 unfold qaB offsets
 simp only [qB]
 fun_prop
def labels (m:Measure Ω) (Z:Ω→ Mat K) (w:K × Ω→ℝ≥0∞):=
 labeled volume m (qcG Z) w
def qaN (m:Measure Ω) (Z:Ω→ Mat K) (w:K × Ω→ℝ≥0∞):=
 slice m (qcG Z) w
def qgv (m:Measure Ω) (Z:Ω→ Mat K) (j:Row K × Ω→ℝ≥0∞):=
 slice m (qaB Z) j
structure jh (m:Measure Ω) (Z:Ω→ Mat K) (w:K × Ω→ℝ≥0∞)
  (j:Row K × Ω→ℝ≥0∞):Prop where
 point:Measurable Z
 one:Measurable w
 two:Measurable j
 nonzero : ∀ᵐ x ∂(volume:Measure K).prod m,w x≠0
 nonzero₂ : ∀ᵐ x ∂(volume:Measure (Row K)).prod m,j x≠0
 finite:IsFiniteMeasure (labels m Z w)
 product:labeled volume m (qaB Z) j =
  ((labels m Z w).prod (labels m Z w)).map vF
namespace jh
variable [IsFiniteMeasure m] (h:jh m Z w j)
include h
lemma slices:qJ volume (labels m Z w) (qaN m Z w):=
 qhh (qcH h.point) h.one
lemma cut :
  ∀ᵐ t ∂(volume:Measure (Row K)),
   (qaN m Z w t.1).prod (qaN m Z w t.2)=qgv m Z j t:=by
 have:=h.finite
 apply h.slices.pairs
 rw [←h.product]
 exact qhh (qce h.point) h.two
lemma qee : ∀ᵐ t ∂volume,IsFiniteMeasure (qaN m Z w t) ∧
  qg (qaN m Z w t) id (marginal (m.map Z) t):=by
 have:=h.finite
 filter_upwards [h.slices.finite,Measure.ae_ae_of_ae_prod h.nonzero] with t ht he
 refine ⟨ht,?_⟩
 rw [marginal,Measure.map_map (qaJ t).measurable h.point]
 exact (qiy t (qcH h.point) h.one he).qrk
  ((qaJ _).measurable.comp h.point)
lemma qgs : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume,vT (m.map Z) u v:=by
 apply Measure.ae_ae_of_ae_prod (p:=fun x:Row K=>vT (m.map Z) x.1 x.2)
 filter_upwards [h.cut,Measure.ae_ae_of_ae_prod h.nonzero₂,
  Measure.quasiMeasurePreserving_fst.ae h.qee,
  Measure.quasiMeasurePreserving_snd.ae h.qee] with t ht hj hu hv
 obtain ⟨h₁,hu⟩:=hu
 obtain ⟨h₂,hv⟩:=hv
 have hs:qg m (offsets t.1 t.2 ∘ Z) (qgv m Z j t):=
  qiy t (qce h.point) h.two hj
 rw [←ht] at hs
 have he:=hs.trans (hu.prod hv measurable_id measurable_id)
 exact (qg.map h.point).cancel he (qaL _ _).measurable
lemma qfa [NeZero m] (hz:jm (m.map Z)):qg (m.map Z) id volume:=by
 have:NeZero (m.map Z):=⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
 exact qoV hz h.qgs
end jh
end qa.qc
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {X Y Z:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ:Measure X} {ν:Measure Y} {ρ:Measure Z}
variable {L:Measure (X × Y)} {A:X→ Measure Y}
lemma qJ.unique [SigmaFinite μ] [IsFiniteMeasure L]
  [MeasurableSpace.CountablyGenerated Y] {B:X→ Measure Y}
  (h:qJ μ L A) (h':qJ μ L B):A=ᵐ[μ] B:=by
 apply qkn (h.finite.mono fun x hx=> measure_ne_top _ _)
 intro s hs
 apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h s hs).1 (h' s hs).1
 intro t ht _
 rw [←(h s hs).2 t ht,←(h' s hs).2 t ht]
lemma qJ.density [SFinite μ] [SFinite ν] {f:X × Y→ℝ≥0∞} (hf:Measurable f) :
  qJ μ ((μ.prod ν).withDensity f) (fun x=>ν.withDensity (fun y=>f (x,y))):=by
 intro s hs
 constructor
 ·simp only [withDensity_apply _ hs]
  exact hf.lintegral_prod_right'
 intro U hU
 rw [withDensity_apply f (hU.prod hs),setLIntegral_prod _ hf.aemeasurable]
 simp only [withDensity_apply _ hs]
lemma qnJ [SFinite μ] [SFinite ρ]
  {g:X × Z→ Y} {w:X × Z→ℝ≥0∞} (hg:Measurable g) (hw:Measurable w)
  {s:Set (X × Y)} (hs:MeasurableSet s) :
  labeled μ ρ g w s = ∫⁻ t,slice ρ g w t (Prod.mk t ⁻¹' s) ∂μ:=by
 let f:=fun x:X × Z=>(x.1,g x)
 have hf:Measurable f:=measurable_fst.prodMk hg
 rw [labeled,Measure.map_apply hf hs,withDensity_apply _ (hf hs),
  ←lintegral_indicator (hf hs),lintegral_prod _ (hw.indicator (hf hs)).aemeasurable]
 apply lintegral_congr
 intro x
 rw [qcI hg x (measurable_prodMk_left hs)]
 rfl
lemma qnI [SFinite μ] [SFinite ν] [SFinite ρ]
  {g:X × Z→ Y} {w:X × Z→ℝ≥0∞} (hg:Measurable g) (hw:Measurable w)
  (he : ∀ᵐ t ∂μ,qg (slice ρ g w t) id ν) :
  qg (labeled μ ρ g w) id (μ.prod ν):=by
 intro p hp
 simp only [id_eq,ae_iff]
 change labeled μ ρ g w {y | p y}ᶜ=0 ↔ (μ.prod ν) {y | p y}ᶜ=0
 rw [qnJ hg hw hp.compl,Measure.prod_apply hp.compl]
 let b:=fun t:X=>Prod.mk t ⁻¹' {y | p y}ᶜ
 have hs:Measurable (fun t=>slice ρ g w t (b t)):=by
  have hf:Measurable (fun z=>(z.1,g z)):=measurable_fst.prodMk hg
  have h:=(hw.indicator (hf hp.compl)).lintegral_prod_right' (ν:=ρ)
  unfold b
  simp only [qcI hg _ (measurable_prodMk_left hp.compl)]
  exact h
 rw [lintegral_eq_zero_iff hs,lintegral_eq_zero_iff (measurable_measure_prodMk_left hp.compl)]
 apply eventually_congr
 filter_upwards [he] with t ht
 have hh:=ht (fun y=>p (t,y)) (measurable_prodMk_left hp)
 simp only [id_eq,ae_iff] at hh
 exact hh
lemma qJ.rn [SigmaFinite μ] [SigmaFinite ν] [IsFiniteMeasure L]
  [MeasurableSpace.CountablyGenerated Y] (h:qJ μ L A) (he:qg L id (μ.prod ν)) :
  ∀ᵐ t ∂μ,A t=ν.withDensity (fun a=>L.rnDeriv (μ.prod ν) (t,a)):=by
 apply h.unique
 have hs:=qJ.density (μ:=μ) (ν:=ν) (Measure.measurable_rnDeriv L (μ.prod ν))
 rwa [Measure.withDensity_rnDeriv_eq _ _ he.ac] at hs
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {u v:K}
abbrev dim (K:Type) [RCLike K]:=Module.finrank ℝ K
def jac (u v:K):=kV (‖u-v‖^(2*dim K))
lemma qha (h:u≠v):0 < jac u v:=
 ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _)
lemma qbw (c:K) (hc:c≠0) :
  MeasurePreserving (fun x:K=>c*x)
   (kV (‖c‖^dim K) • volume) volume:=by
 have hn:0 < ‖c‖:=norm_pos_iff.mpr hc
 let d:= ‖c‖⁻¹ • c
 have hd : ‖d‖ = 1:=by
  rw [show d=_ from rfl,norm_smul,ky,abs_of_pos (inv_pos.mpr hn),
   inv_mul_cancel₀ hn.ne']
 have hs:MeasurePreserving (fun x:K=> ‖c‖ • x)
   (kV (‖c‖^dim K) • volume) volume:=by
  refine ⟨by fun_prop,?_⟩
  rw [Measure.map_smul,Measure.map_addHaar_smul _ hn.ne',abs_of_pos (by positivity),
   smul_smul,←ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
   ENNReal.ofReal_one,one_smul]
 have he:(fun x:K=>c*x)=(fun x:K=> ‖c‖ • x) ∘ (fun x=>d*x):=by
  ext1 x
  simp only [Function.comp_apply,d,smul_mul_assoc,smul_inv_smul₀ hn.ne']
 rw [he]
 exact hs.comp ((qtg d hd).smul_measure _)
lemma qcD (c:K) (hc:c≠0) :
  MeasurePreserving (fun x:Row K=>c • x)
   (kV (‖c‖^(2*dim K)) • volume) volume:=by
 have h:=(qbw c hc).prod (qbw c hc)
 rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,←ENNReal.ofReal_mul
  (by positivity),←pow_add,←two_mul] at h
 exact h
lemma qeL (u:K) :
  MeasurePreserving (fun z:Mat K=>(normal u z,z.1)) volume volume:=by
 have h:MeasurePreserving (fun z:Mat K=>(z.1,normal u z)) volume volume:=by
  apply (MeasurePreserving.id (volume:Measure (Row K))).skew_product
   (μc:=volume) (g:=fun x y=>y-u • x)
  ·unfold Function.uncurry
   fun_prop
  filter_upwards with a
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right _ _).map_eq
 exact Measure.measurePreserving_swap.comp h
lemma qhE (h:u≠v) :
  MeasurePreserving (offsets u v) (jac u v • volume) volume:=by
 have hs:=(MeasurePreserving.id (volume:Measure (Row K))).prod
  (qcD (u-v) (sub_ne_zero.mpr h))
 rw [Measure.prod_smul_right] at hs
 have he:offsets u v=(fun z:Mat K=>(z.1,z.1+z.2)) ∘
   Prod.map id (fun x:Row K=>(u-v) • x) ∘ (fun z=>(normal u z,z.1)):=by
  ext1 z
  refine Prod.ext rfl ?_
  change normal v z=normal u z+(u-v) • z.1
  rw [qB,qB,sub_smul]
  abel
 rw [he]
 exact (measurePreserving_prod_add volume volume).comp
  (hs.comp ((qeL u).smul_measure (jac u v)))
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {Z:Ω→ Mat K} {w:K × Ω→ℝ≥0∞} {j:Row K × Ω→ℝ≥0∞}
def labelPDF (L:Measure (K × Row K)) (t:K) (z:Mat K):=
 L.rnDeriv volume (t,normal t z)
lemma qbs (L:Measure (K × Row K)) :
  Measurable (Function.uncurry (labelPDF L)):=by
 apply (Measure.measurable_rnDeriv ..).comp
 simp only [qB]
 fun_prop
lemma qhg (L:Measure (K × Row K)) (t:K) :
  Measurable (labelPDF L t):=(qbs L).comp measurable_prodMk_left
lemma qlA {u v:K} (h:u≠v) (L:Measure (K × Row K)) :
  (volume.withDensity (fun z:Mat K =>
   jac u v*(labelPDF L u z*labelPDF L v z))).map (offsets u v) =
     ((volume:Measure (Row K)).withDensity (fun a=>L.rnDeriv volume (u,a))).prod
     ((volume:Measure (Row K)).withDensity (fun a=>L.rnDeriv volume (v,a))):=by
 have h₁ (u:K):Measurable (fun a=>L.rnDeriv volume (u,a)):=
  (Measure.measurable_rnDeriv ..).comp measurable_prodMk_left
 rw [prod_withDensity (h₁ u) (h₁ v)]
 have hw:Measurable (fun x:Mat K=>L.rnDeriv volume (u,x.1)*L.rnDeriv volume (v,x.2)):=
  ((h₁ u).comp measurable_fst).mul ((h₁ v).comp measurable_snd)
 have he:=qde (qhE h) hw
 rw [withDensity_smul_measure,←withDensity_smul _
  (hw.comp (qaL _ _).measurable)] at he
 exact he
namespace jh
variable [IsFiniteMeasure m] [NeZero m] (h:jh m Z w j)
include h
lemma qhi (hz:jm (m.map Z)):qg (labels m Z w) id volume:=by
 have:NeZero (m.map Z):=⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
 apply qnI (qcH h.point) h.one
 filter_upwards [h.qee,qhD hz h.qgs] with t ht he
 exact ht.2.trans he
lemma qhj (hz:jm (m.map Z)) :
  ∀ᵐ t ∂volume,qaN m Z w t =
   volume.withDensity (fun a=>(labels m Z w).rnDeriv volume (t,a)):=by
 have:=h.finite
 exact h.slices.rn (h.qhi hz)
lemma qoM (hz:jm (m.map Z)) :
  ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   (m.withDensity (fun a=>j ((t,u),a))).map Z =
     volume.withDensity (fun z:Mat K =>
      jac t u*(labelPDF (labels m Z w) t z*labelPDF (labels m Z w) u z)):=by
 filter_upwards [Measure.ae_ae_of_ae_prod h.cut,h.qhj hz] with t ht he
 filter_upwards [ht,h.qhj hz,vd t] with u hu hu' hne
 rw [he,hu'] at hu
 apply ((qaL t u).measurableEmbedding (qgn hne.symm).injective).map_injective
 rw [qlA hne.symm,hu,Measure.map_map (qaL ..).measurable h.point]
 rfl
end jh
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m] {g:K × Ω→ℝ≥0∞} {c:ℝ≥0∞}
def qaE {E:Type*} [MeasurableSpace E] (X:Ω→ E)
  (m:Measure Ω) [IsFiniteMeasure m]:Kernel E Ω:=
 (m.map (fun a=>(X a,id a))).condKernel
instance {E:Type*} [MeasurableSpace E] (X:Ω→ E) : IsMarkovKernel (qaE X m) := by unfold qaE; infer_instance
lemma qrI {E:Type*} [MeasurableSpace E] {X:Ω→ E} {f:Ω→ℝ≥0∞}
  (hX:Measurable X) (hf:Measurable f) :
  (m.withDensity f).map X =
  (m.map X).withDensity (fun z=> ∫⁻ a,f a ∂qaE X m z):=by
 let ρ:=m.map (fun a=>(X a,id a))
 ext s hs
 rw [Measure.map_apply hX hs,withDensity_apply _ (hX hs),withDensity_apply _ hs]
 have he:=Measure.setLIntegral_condKernel (ρ:=ρ) (hf.comp measurable_snd) hs
  MeasurableSet.univ
 simp only [Measure.restrict_univ,Function.comp_apply] at he
 have hρ:ρ.fst=m.map X:=Measure.fst_map_prodMk measurable_id
 rw [hρ] at he
 change _ = ∫⁻ z in s, ∫⁻ a,f a ∂ρ.condKernel z ∂m.map X
 rw [he]
 unfold ρ
 rw [setLIntegral_map (hs.prod MeasurableSet.univ)
  (show Measurable (fun z:E × Ω=>f z.2) from hf.comp measurable_snd)
  (hX.prodMk measurable_id)]
 rw [show (fun a=>(X a,id a)) ⁻¹' s ×ˢ (univ:Set Ω)=X ⁻¹' s by ext; simp]
 rfl
lemma qrH {E:Type*} [MeasurableSpace E] {X:Ω→ E} {f:Ω→ℝ≥0∞}
  {ν:Measure E} [SigmaFinite ν] (hX:Measurable X)
  (hf:Measurable f) (ha:m.map X ≪ ν) :
  (m.withDensity f).map X=ν.withDensity (fun z =>
   (m.map X).rnDeriv ν z * ∫⁻ a,f a ∂qaE X m z):=by
 rw [qrI hX hf]
 exact (withDensity_mul ν (Measure.measurable_rnDeriv _ _) (hf.lintegral_kernel
  (κ:=qaE X m)) |>.trans (by rw [Measure.withDensity_rnDeriv_eq _ _ ha])).symm
def vn (g:K × Ω→ℝ≥0∞) (c:ℝ≥0∞) (x:Row K × Ω):=
 jac x.1.1 x.1.2*(c*(g (x.1.1,x.2)*g (x.1.2,x.2)))
def qcp (κ:Kernel (Mat K) Ω) (g:K × Ω→ℝ≥0∞) (z:Mat K) (t u:K):=
 ∫⁻ a,g (t,a)*g (u,a) ∂κ z
omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma qng (κ:Kernel (Mat K) Ω) [IsMarkovKernel κ] (hg:Measurable g) :
  Measurable (fun x:Mat K × Row K=>qcp κ g x.1 x.2.1 x.2.2):=by
 have h:Measurable (fun y:(Mat K × Row K) × Ω =>
   g (y.1.2.1,y.2)*g (y.1.2.2,y.2)):=by fun_prop
 exact h.lintegral_kernel_prod_right' (κ:=κ.comap Prod.fst measurable_fst)
def qe (x:ℝ≥0∞):=0 < x∧x < ∞
lemma qpM:MeasurableSet {x | qe x}:=
 (measurableSet_lt measurable_const measurable_id).inter
  (measurableSet_lt measurable_id measurable_const)
lemma qih {E:Type*} [MeasurableSpace E] {μ ν:Measure E}
  [SigmaFinite μ] [SigmaFinite ν] (h:qg μ id ν) :
  ∀ᵐ x ∂ν,qe (μ.rnDeriv ν x):=
 Eventually.and (h.reverse.ac.ae_le (Measure.rnDeriv_pos h.ac)) (Measure.rnDeriv_lt_top _ _)
lemma qnH {L:Measure (K × Row K)} [IsFiniteMeasure L]
  (h:qg L id volume) : ∀ᵐ z ∂volume, ∀ᵐ t ∂volume,qe (labelPDF L t z):=by
 refine (Measure.ae_ae_comm (p:=fun t z=>qe (labelPDF L t z))
  ((qbs L) qpM)).mp ?_
 filter_upwards [Measure.ae_ae_of_ae_prod (qih h)] with t ht
 exact (qeL t).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ht)
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {Z:Ω→ Mat K} {w:K × Ω→ℝ≥0∞}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m] {g:K × Ω→ℝ≥0∞} {c:ℝ≥0∞}
namespace jh
variable [NeZero m] (h:jh m Z w (vn g c))
include h
set_option maxHeartbeats 2000000 in
lemma qnc {t u:K} (hz:jm (m.map Z)) (hg:Measurable g) (hu:t≠u)
  (ht:(m.withDensity (fun a=>vn g c ((t,u),a))).map Z =
   volume.withDensity (fun z:Mat K=>jac t u *
     (labelPDF (labels m Z w) t z*labelPDF (labels m Z w) u z))) :
  ∀ᵐ z ∂volume,((m.map Z).rnDeriv volume z*c)*qcp (qaE Z m) g z t u =
   labelPDF (labels m Z w) t z*labelPDF (labels m Z w) u z:=by
 have hm:Measurable (fun a=>vn g c ((t,u),a)):=
  h.two.comp measurable_prodMk_left
 rw [qrH h.point hm (h.qfa hz).ac] at ht
 have hp:=(withDensity_eq_iff_of_sigmaFinite
  ((Measure.measurable_rnDeriv ..).mul hm.lintegral_kernel).aemeasurable
  (measurable_const.mul ((qhg _ _).mul (qhg _ _))).aemeasurable).mp ht
 filter_upwards [hp] with z he
 apply (ENNReal.mul_right_inj (qha hu).ne' ENNReal.ofReal_ne_top).mp
 simp only [vn,Pi.mul_apply] at he
 have hm':Measurable (fun a=>g (t,a)*g (u,a)):=
  (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
 rw [lintegral_const_mul _ (show Measurable (fun a=>c*(g (t,a)*g (u,a))) from
  measurable_const.mul hm'),lintegral_const_mul _ hm'] at he
 rw [←he]
 unfold qcp
 ac_rfl
lemma qly (hz:jm (m.map Z)) (hg:Measurable g) :
  ∀ᵐ z ∂volume, ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   ((m.map Z).rnDeriv volume z*c)*qcp (qaE Z m) g z t u =
     labelPDF (labels m Z w) t z*labelPDF (labels m Z w) u z:=by
 refine qsx ?_ ?_
 ·have hl:=qbs (labels m Z w)
  apply measurableSet_eq_fun
  ·exact (((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
     measurable_const).mul (qng _ hg)
  exact (hl.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
   (hl.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
 filter_upwards [h.qoM hz] with t ht
 filter_upwards [ht,vd t] with u he htu
 exact h.qnc hz hg htu.symm he
end jh
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {p:K→ℝ≥0∞} {g:K × Ω→ℝ≥0∞} {d:ℝ≥0∞}
lemma qe.inv {a:ℝ≥0∞} (h:qe a):qe a⁻¹:=
 ⟨ENNReal.inv_pos.mpr h.2.ne,ENNReal.inv_lt_top.mpr h.1⟩
lemma qe.mul {a b:ℝ≥0∞} (h:qe a) (h':qe b):qe (a*b):=
 ⟨ENNReal.mul_pos h.1.ne' h'.1.ne',ENNReal.mul_lt_top h.2 h'.2⟩
def adjusted (g:K × Ω→ℝ≥0∞) (p:K→ℝ≥0∞) (t:K) (a:Ω):=
 (p t)⁻¹*g (t,a)
lemma qbe (hg:Measurable g) (p:K→ℝ≥0∞) (t:K) :
  Measurable (adjusted g p t):=measurable_const.mul (hg.comp measurable_prodMk_left)
lemma qkm (hg:Measurable g) {t u:K} (hd:qe d)
  (ht:qe (p t)) (hu:qe (p u))
  (he:d*(∫⁻ a,g (t,a)*g (u,a) ∂m)=p t*p u) :
  ∫⁻ a,adjusted g p t a*adjusted g p u a ∂m=d⁻¹:=by
 have hh:Measurable (fun a=>g (t,a)*g (u,a)):=
  (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
 apply (ENNReal.mul_right_inj hd.1.ne' hd.2.ne).mp
 simp only [adjusted,mul_mul_mul_comm (p t)⁻¹ _ (p u)⁻¹,lintegral_const_mul _ hh]
 rw [mul_left_comm d,he,mul_mul_mul_comm,ENNReal.inv_mul_cancel ht.1.ne' ht.2.ne,
  ENNReal.inv_mul_cancel hu.1.ne' hu.2.ne,one_mul,ENNReal.mul_inv_cancel hd.1.ne' hd.2.ne]
set_option maxHeartbeats 2000000 in
lemma qkl (hg:Measurable g) (hp:Measurable p)
  (hgc : ∀ a,Continuous fun t=>g (t,a)) (hgr : ∀ t a,qe (g (t,a)))
  (hpr : ∀ᵐ t ∂volume,qe (p t))
  (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   ∫⁻ a,adjusted g p t a*adjusted g p u a ∂m=d) :
  ∀ᵐ t ∂volume, ∫⁻ a,adjusted g p t a*adjusted g p t a ∂m≤ d:=by
 filter_upwards [qsy (measurable_id.prodMk hp) volume,he,hpr] with t hs ht hr
 obtain ⟨u,hu,hl⟩:=hs _ ht
 have h₁:Tendsto u atTop (𝓝 t):=hl.fst_nhds
 have h₂:Tendsto (fun i=>p (u i)) atTop (𝓝 (p t)):=hl.snd_nhds
 let F:=fun (i:ℕ) a=>adjusted g p t a*adjusted g p (u i) a
 have hF : ∀ i,Measurable (F i):=fun i =>
  (qbe hg _ _).mul (qbe hg _ _)
 have hf (a:Ω):Tendsto (fun i=>F i a) atTop
   (𝓝 (adjusted g p t a*adjusted g p t a)):=by
  have h:=hr.inv.mul (hgr t a)
  apply ENNReal.Tendsto.mul tendsto_const_nhds (.inl h.1.ne') _ (.inr h.2.ne)
  exact ENNReal.Tendsto.mul h₂.inv (.inl hr.inv.1.ne') (((hgc a).tendsto t).comp h₁)
   (.inr hr.inv.2.ne)
 have hv:Tendsto (fun i=> ∫⁻ a,F i a ∂m) atTop (𝓝 d):=
  tendsto_const_nhds.congr (fun i=>(hu i).symm)
 have h:=lintegral_liminf_le (μ:=m) (u:=atTop) hF
 simpa only [fun a=>(hf a).liminf_eq,hv.liminf_eq] using h
lemma qiE {a b:ℝ≥0∞} (ha:qe a) (hb:qe b) :
  a*b+a*b≤ a*a+b*b∧(a*b+a*b=a*a+b*b→ a=b):=by
 have h₁:=(ha.mul hb).2.ne
 have h₂:=(ha.mul ha).2.ne
 have h₃:=(hb.mul hb).2.ne
 rw [←ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
   (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
  ←ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
   (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
  ←ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne,
  ENNReal.toReal_add h₁ h₁,ENNReal.toReal_add h₂ h₃]
 simp only [ENNReal.toReal_mul]
 constructor
 ·nlinarith [sq_nonneg (a.toReal-b.toReal)]
 intro h
 nlinarith [sq_nonneg (a.toReal-b.toReal)]
lemma qlU {f k:Ω→ℝ≥0∞}
  (hf:Measurable f) (hk:Measurable k) (hfr : ∀ a,qe (f a))
  (hkr : ∀ a,qe (k a)) (hd:d < ∞)
  (h₁ : ∫⁻ a,f a*f a ∂m≤ d) (h₂ : ∫⁻ a,k a*k a ∂m≤ d)
  (h₃ : ∫⁻ a,f a*k a ∂m=d):f=ᵐ[m] k:=by
 let F:=fun a=>f a*k a+f a*k a
 let G:=fun a=>f a*f a+k a*k a
 have hFG:F≤ᵐ[m] G:=Eventually.of_forall (fun a=>(qiE (hfr a) (hkr a)).1)
 have hF : ∫⁻ a,F a ∂m=d+d:=by
  unfold F
  rw [lintegral_add_left (show Measurable (fun a=>f a*k a) from hf.mul hk),h₃]
 have hG : ∫⁻ a,G a ∂m ≤ ∫⁻ a,F a ∂m:=by
  unfold G
  rw [lintegral_add_left (show Measurable (fun a=>f a*f a) from hf.mul hf),hF]
  exact kr h₁ h₂
 have hn : ∫⁻ a,F a ∂m ≠ ∞:=by rw [hF]; exact ENNReal.add_ne_top.mpr ⟨hd.ne,hd.ne⟩
 have he:=ae_eq_of_ae_le_of_lintegral_le hFG hn
  ((hf.mul hf).add (hk.mul hk)).aemeasurable hG
 exact he.mono (fun a ha=>(qiE (hfr a) (hkr a)).2 ha)
set_option maxHeartbeats 2000000 in
lemma qpk [SFinite m] (hg:Measurable g) (hp:Measurable p) (hd:qe d)
  (hgc : ∀ a,Continuous fun t=>g (t,a)) (hgr : ∀ t a,qe (g (t,a)))
  (hpr : ∀ᵐ t ∂volume,qe (p t))
  (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   d*(∫⁻ a,g (t,a)*g (u,a) ∂m)=p t*p u) :
  ∃ f:Ω→ℝ≥0∞, (∀ a,qe (f a))∧(∫⁻ a,f a*f a ∂m=d⁻¹) ∧
   ∀ᵐ a ∂m, ∀ᵐ t ∂volume,g (t,a)=p t*f a:=by
 have hc : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   ∫⁻ a,adjusted g p t a*adjusted g p u a ∂m=d⁻¹:=by
  filter_upwards [he,hpr] with t ht hr
  filter_upwards [ht,hpr] with u hu hs
  exact qkm hg hd hr hs hu
 have hdiag:=qkl hg hp hgc hgr hpr hc
 obtain ⟨s,⟨hs,hds⟩,hrs⟩:=((hc.and hdiag).and hpr).exists
 let f:=adjusted g p s
 have hfr : ∀ a,qe (f a):=fun a=>hrs.inv.mul (hgr s a)
 have hall : ∀ᵐ t ∂volume,f=ᵐ[m] adjusted g p t:=by
  filter_upwards [hs,hpr,hdiag] with t ht hr hdt
  exact qlU (qbe hg _ _) (qbe hg _ _) hfr
   (fun a=>hr.inv.mul (hgr t a)) hd.inv.2 hds hdt ht
 refine ⟨f,hfr,?_,?_⟩
 ·obtain ⟨t,ht,he⟩:=(hs.and hall).exists
  exact (lintegral_congr_ae (he.mono (fun a ha=>congrArg (f a * ·) ha))).trans ht
 have hf:Measurable f:=qbe hg _ _
 apply (Measure.ae_ae_comm (p:=fun t a=>g (t,a)=p t*f a)
  (measurableSet_eq_fun hg ((hp.comp measurable_fst).mul (hf.comp measurable_snd)))).mp
 filter_upwards [hall,hpr] with t ht hr
 filter_upwards [ht] with a ha
 change f a=(p t)⁻¹*g (t,a) at ha
 rw [ha,←ks,ENNReal.mul_inv_cancel hr.1.ne' hr.2.ne,one_mul]
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {H:Ω→ Form K} {n:ℕ}
lemma qe.real {a:ℝ≥0∞} (h:qe a):0 < a.toReal:=
 ENNReal.toReal_pos h.1.ne' h.2.ne
lemma Form.cont (F:Form K):Continuous F.q:=by
 unfold q
 fun_prop
lemma Form.ext_q {F G:Form K} (h:F.q=ᵐ[volume] G.q):F=G:=by
 have he:=Measure.eq_of_ae_eq h F.cont G.cont
 have ha:F.a=G.a:=by simpa [q] using congrFun he 0
 have hc:F.c=G.c:=by rw [←F.qdF 0, ←G.qdF 0,he]
 have hb:F.b=G.b:=by
  apply RCLike.ext
  ·simpa using (show RCLike.re F.b+F.c*RCLike.re (0:K) =
     RCLike.re G.b+G.c*RCLike.re (0:K) by
     rw [←F.qdo,←G.qdo,he])
  simpa using (show RCLike.im F.b+F.c*RCLike.im (0:K) =
     RCLike.im G.b+G.c*RCLike.im (0:K) by
     rw [←F.qdn,←G.qdn,he])
 cases F
 cases G
 congr
structure qao (F:Form K):Prop where
 det:F.det=1
 pos : ∀ t,0 < F.q t
structure jn (H:Ω→ Form K):Prop where
 a:Measurable (fun a=>(H a).a)
 b:Measurable (fun a=>(H a).b)
 c:Measurable (fun a=>(H a).c)
 good : ∀ a,qao (H a)
def inverseQ (H:Ω→ Form K) (n:ℕ) (x:K × Ω):=
 kV (((H x.2).q x.1^n)⁻¹)
lemma jn.meas (h:jn H) (n:ℕ):Measurable (inverseQ H n):=by
 have ha:Measurable (fun x:K × Ω=>(H x.2).a):=h.a.comp measurable_snd
 have hb:Measurable (fun x:K × Ω=>(H x.2).b):=h.b.comp measurable_snd
 have hc:Measurable (fun x:K × Ω=>(H x.2).c):=h.c.comp measurable_snd
 unfold inverseQ Form.q
 fun_prop
lemma jn.cont (h:jn H) (n:ℕ) (a:Ω) :
  Continuous (fun t=>inverseQ H n (t,a)):=
 ENNReal.continuous_ofReal.comp (((H a).cont.pow n).inv₀
  (fun t=>(pow_pos ((h.good a).pos t) n).ne'))
lemma jn.reg (h:jn H) (n:ℕ) (t:K) (a:Ω) :
  qe (inverseQ H n (t,a)):=
 ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos ((h.good a).pos t) n)),ENNReal.ofReal_lt_top⟩
def root (n:ℕ) (a:ℝ≥0∞):=a.toReal^(n:ℝ)⁻¹
lemma qah (hn:n≠0) (a:ℝ≥0∞):root n a^n=a.toReal:=
 Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn
lemma qe.vL {a:ℝ≥0∞} (h:qe a) (n:ℕ):0 < root n a:=
 Real.rpow_pos_of_pos h.real _
lemma jn.qpS (h:jn H) (hn:n≠0) {a:Ω} {r s:ℝ≥0∞}
  (hr:qe r) (hs:qe s) {t:K} (he:inverseQ H n (t,a)=r*s) :
  ((H a).scale (root n s)).q t=root n r⁻¹:=by
 rw [Form.qey, ←pow_left_inj₀ (kF (hs.vL n) ((h.good a).pos t)).le
  (hr.inv.vL _).le hn,mul_pow,qah hn,qah hn,ENNReal.toReal_inv]
 have hq:=pow_pos ((h.good a).pos t) n
 have hv:((H a).q t^n)⁻¹=r.toReal*s.toReal:=by
  rw [←ENNReal.toReal_mul,←he]
  exact (ENNReal.toReal_ofReal (inv_pos.mpr hq).le).symm
 apply (mul_left_cancel₀ hr.real.ne')
 rw [←ks,←hv,inv_mul_cancel₀ hq.ne',mul_inv_cancel₀ hr.real.ne']
lemma qpl {F G:Form K} {a b:ℝ≥0∞} (ha:qe a) (hb:qe b)
  (hf:qao F) (hg:qao G) (hn:n≠0)
  (h:(F.scale (root n a)).q=ᵐ[volume] (G.scale (root n b)).q):a=b∧F=G:=by
 have hs:=Form.ext_q h
 have hd:=congrArg Form.det hs
 rw [Form.qcd,Form.qcd,hf.det,hg.det,mul_one,mul_one,
  sq_eq_sq₀ (ha.vL _).le (hb.vL _).le] at hd
 refine ⟨?_,?_⟩
 ·apply (ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne).mp
  rw [←qah hn,←qah hn b,hd]
 apply Form.ext_q
 filter_upwards [h] with t ht
 rw [Form.qey,Form.qey,hd] at ht
 exact mul_left_cancel₀ (hb.vL n).ne' ht
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {p:K→ℝ≥0∞} {g:K × Ω→ℝ≥0∞} {d:ℝ≥0∞} {H:Ω→ Form K} {n:ℕ}
def meanForm (m:Measure Ω) (H:Ω→ Form K):Form K:=
 ⟨∫ a,(H a).a ∂m,∫ a,(H a).b ∂m,∫ a,(H a).c ∂m⟩
def fitted (m:Measure Ω) (H:Ω→ Form K) (d:ℝ≥0∞) (n:ℕ):Form K:=
 (meanForm m H).scale (root (2*n) d⁻¹)
lemma qmM {E:Type*} [MeasurableSpace E] (h:jn H)
  (κ:ProbabilityTheory.Kernel E Ω) {D:E→ℝ≥0∞} (hD:Measurable D) (n:ℕ) :
  Measurable (fun x:E × K=>(fitted (κ x.1) H (D x.1) n).q x.2):=by
 have ha:Measurable (fun x:E × K=>(meanForm (κ x.1) H).a):=
  (h.a.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
 have hb:Measurable (fun x:E × K=>(meanForm (κ x.1) H).b):=
  (h.b.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
 have hc:Measurable (fun x:E × K=>(meanForm (κ x.1) H).c):=
  (h.c.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
 simp only [fitted,Form.q,root]
 fun_prop
lemma qoh [kU m] {F:Form K}
  (he : ∀ᵐ a ∂m,H a=F):meanForm m H=F:=by
 have eq {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   (f:Form K→ E) : ∫ a,f (H a) ∂m=f F:=by
  rw [integral_congr_ae (g:=fun _=>f F) (he.mono fun a ha=>congrArg f ha)]
  simp
 unfold meanForm
 rw [eq Form.a,eq Form.b,eq Form.c]
set_option maxHeartbeats 2000000 in
lemma qne [kU m] (hn:n≠0) (h:jn H)
  (hp:Measurable p) (hd:qe d) (hpr : ∀ᵐ t ∂volume,qe (p t))
  (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
   d*(∫⁻ a,inverseQ H n (t,a)*inverseQ H n (u,a) ∂m)=p t*p u) :
  0 < (fitted m H d n).det∧(fitted m H d n).det^n=(d⁻¹).toReal ∧
   ∀ᵐ t ∂volume,(fitted m H d n).q t=root n (p t)⁻¹:=by
 obtain ⟨f,hf,h2,hg⟩:=qpk (h.meas n) hp hd (h.cont n) (h.reg n) hpr he
 have hall : ∀ᵐ a ∂m,((H a).scale (root n (f a))).q=ᵐ[volume]
   fun t=>root n (p t)⁻¹:=by
  filter_upwards [hg] with a ha
  filter_upwards [ha,hpr] with t ht hr
  exact h.qpS hn hr (hf a) ht
 obtain ⟨a,ha⟩:=hall.exists
 have hh : ∀ᵐ b ∂m,f b=f a∧H b=H a:=
  hall.mono (fun b hb=>qpl (hf b) (hf a) (h.good b) (h.good a)
   hn (hb.trans ha.symm))
 have heq:f a*f a=d⁻¹:=by
  rw [lintegral_congr_ae (g:=fun _=>f a*f a)
   (hh.mono fun b hb=>congrArg (fun x=>x*x) hb.1)] at h2
  simpa using h2
 have hpn:2*n≠0:=by omega
 have hscale:root (2*n) d⁻¹=root n (f a):=by
  apply (pow_left_inj₀ (hd.inv.vL _).le ((hf a).vL _).le hpn).mp
  rw [qah hpn,kP 2,pow_mul,qah hn,sq,←ENNReal.toReal_mul,heq]
 rw [fitted,qoh (hh.mono fun b hb=>hb.2),hscale]
 refine ⟨?_,?_,ha⟩
 ·rw [Form.qcd,(h.good a).det,mul_one]
  exact pow_pos ((hf a).vL n) _
 rw [Form.qcd,(h.good a).det,mul_one,←pow_mul,hscale.symm,qah hpn]
end qa.qc
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω} {Z:Ω→ Mat K} {w:K × Ω→ℝ≥0∞}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m] {c:ℝ≥0∞}
variable [NeZero m] {H:Ω→ Form K} {n:ℕ}
namespace jh
variable (h:jh m Z w (vn (inverseQ H n) c))
include h
set_option maxHeartbeats 2000000 in
lemma qoW (hz:jm (m.map Z)) (hH:jn H) (hn:n≠0)
  (hc:qe c) :
  ∃ F:Mat K→ Form K,(∀ᵐ t ∂volume,qD F t) ∧
   (∀ᵐ z ∂volume,0 < (F z).det) ∧
   ∀ᵐ z ∂volume,density (m.map Z) volume z=c.toReal⁻¹/(F z).det^n:=by
 let L:=labels m Z w
 let D:=fun z=>(m.map Z).rnDeriv volume z*c
 let F:=fun z=>fitted (qaE Z m z) H (D z) n
 have hm:Measurable D:=(Measure.measurable_rnDeriv ..).mul measurable_const
 have hL:IsFiniteMeasure L:=h.finite
 have hall : ∀ᵐ z ∂volume,0 < (F z).det ∧
   (F z).det^n=((D z)⁻¹).toReal ∧
   ∀ᵐ t ∂volume,(F z).q t=root n (labelPDF L t z)⁻¹:=by
  filter_upwards [qih (h.qfa hz),qnH (h.qhi hz),
   h.qly hz (hH.meas n)] with z hr hp he
  exact qne (p:=fun t=>labelPDF L t z) hn hH
   ((qbs L).comp measurable_prodMk_right) (hr.mul hc) hp he
 refine ⟨F,?_,hall.mono (fun _ hz=>hz.1),?_⟩
 ·have he : ∀ᵐ t ∂volume, ∀ᵐ z ∂volume,(F z).q t=root n (labelPDF L t z)⁻¹:=by
   refine (Measure.ae_ae_comm (p:=fun z t =>
     (F z).q t=root n (labelPDF L t z)⁻¹) ?_).mp (hall.mono fun _ h=>h.2.2)
   apply measurableSet_eq_fun (qmM hH _ hm n)
   have:Measurable (fun x:Mat K × K=>labelPDF L x.2 x.1):=
     (qbs L).comp measurable_swap
   unfold root
   fun_prop
  filter_upwards [he] with t ht
  exact ⟨fun y=>root n (L.rnDeriv volume (t,y))⁻¹,ht⟩
 filter_upwards [hall] with z he
 rw [he.2.1,ENNReal.toReal_inv,div_inv_eq_mul]
 unfold density D
 rw [ENNReal.toReal_mul,mul_left_comm,inv_mul_cancel₀ hc.real.ne',mul_one]
lemma excluded (hz:jm (m.map Z)) (hH:jn H) (hn:n≠0)
  (hc:qe c) {U W:Type*} [AddCommGroup U] [AddCommGroup W]
  [Nontrivial U] [Nontrivial W] (A:Mat K ≃+ U × W) {l:U→ℝ} {r:W→ℝ}
  (hp : ∀ᵐ z ∂volume,density (m.map Z) volume z=l (A z).1*r (A z).2):False:=by
 obtain ⟨F,hf,hd,he⟩:=h.qoW hz hH hn hc
 exact qou hn (inv_pos.mpr hc.real) hf hd qlR he A hp
end jh
end qa.qc
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K] {μ:Measure (Mat K)} [IsFiniteMeasure μ] {A B:Mat K→ₗ[ℝ] Row K}
def Split (μ:Measure (Mat K)) (A B:Mat K→ₗ[ℝ] Row K):=
 μ.map (A.prod B)=(μ.map A).prod (μ.map B)
lemma Split.surj (h:Split μ A B) (hμ:volume ≪ μ)
  (hA:Function.Surjective A) (hB:Function.Surjective B) :
  Function.Surjective (A.prod B):=by
 have ha:=A.continuous_of_finiteDimensional
 have hb:=B.continuous_of_finiteDimensional
 let S:=(LinearMap.range (A.prod B):Set (Mat K))
 have hS:IsClosed S:=(LinearMap.range (A.prod B)).closed_of_finiteDimensional
 have hs : ∀ᵐ z ∂μ.map (A.prod B),z∈S:=by
  apply (ae_map_iff (A.prod B).continuous_of_finiteDimensional.measurable.aemeasurable
   hS.measurableSet).mpr
  exact Eventually.of_forall fun z=>⟨z,rfl⟩
 unfold Split at h
 rw [h,Measure.map_prod_map _ _ ha.measurable hb.measurable] at hs
 have H : ∀ᵐ z ∂(volume:Measure (Mat K × Mat K)),Prod.map A B z∈S:=
  (hμ.prod hμ).ae_le (ae_of_ae_map (ha.prodMap hb).measurable.aemeasurable hs)
 have hc:=(hS.preimage (ha.prodMap hb)).closure_eq
 rintro ⟨u,v⟩
 obtain ⟨x,rfl⟩:=hA u
 obtain ⟨y,rfl⟩:=hB v
 have hxy:(x,y)∈(Prod.map A B) ⁻¹' S:=by
  rw [←hc]
  exact Measure.dense_of_ae H (x,y)
 exact hxy
def qea (E:Mat K ≃ₗ[ℝ] Mat K):=kV |LinearMap.det E.symm.toLinearMap|
lemma qad (E:Mat K ≃ₗ[ℝ] Mat K) :
  MeasurePreserving E volume (qea E • volume):=by
 have hm:=E.toLinearMap.continuous_of_finiteDimensional.measurable
 refine ⟨hm,?_⟩
 ext s hs
 rw [Measure.map_apply (show Measurable E from hm) hs]
 exact Measure.addHaar_preimage_linearEquiv _ E s
omit [IsFiniteMeasure μ] in
lemma Split.qmE (hμ:μ ≪ volume) (E:Mat K ≃ₗ[ℝ] Mat K)
  (he:E.toLinearMap=A.prod B):Measure.AbsolutelyContinuous (μ.map A) volume∧Measure.AbsolutelyContinuous (μ.map B) volume:=by
 have hm:μ.map E ≪ volume:=
  ((hμ.map (qad E).measurable).trans (by
   rw [(qad E).map_eq]
   exact Measure.smul_absolutelyContinuous))
 have hf:=(hm.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
 have hs:=(hm.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
 rw [Measure.map_map measurable_fst (qad E).measurable] at hf
 rw [Measure.map_map measurable_snd (qad E).measurable] at hs
 rw [show (E:Mat K→ Mat K) = ⇑(A.prod B) from congrArg DFunLike.coe he] at hf hs
 exact ⟨hf,hs⟩
lemma qnQ (E:Mat K ≃ₗ[ℝ] Mat K) (hμ:μ ≪ volume)
  {f:Mat K→ℝ≥0∞} (hf:Measurable f) (hp:μ.map E=volume.withDensity f) :
  ∀ᵐ z ∂volume,μ.rnDeriv volume z=qea E.symm*f (E z):=by
 have he:=(qad E).measurable
 have ht:=qde (qad E.symm) (hf.comp he)
 rw [show (f ∘ E) ∘ E.symm=f by ext1 z; simp,
  ←hp,Measure.map_map (qad E.symm).measurable he,
  show (E.symm ∘ E)=id by ext1 z; simp,Measure.map_id,withDensity_smul_measure,
  ←withDensity_smul _ (hf.comp he)] at ht
 have hd:=qfz hμ
 exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv ..).aemeasurable
  (measurable_const.mul (hf.comp he)).aemeasurable).mp (hd.trans ht)
set_option maxHeartbeats 2000000 in
lemma Split.factor (h:Split μ A B) (hμ:qg μ id volume)
  (hA:Function.Surjective A) (hB:Function.Surjective B) :
  ∃ (E:Mat K ≃+ Mat K) (l r:Row K→ℝ),
   ∀ᵐ z ∂volume,density μ volume z=l (E z).1*r (E z).2:=by
 have hs:=h.surj hμ.reverse.ac hA hB
 let E:=LinearEquiv.ofBijective (A.prod B) ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
 obtain ⟨ha,hb⟩:=Split.qmE (A:=A) (B:=B) hμ.ac E rfl
 have hp:μ.map E=volume.withDensity (fun z:Mat K =>
   (μ.map A).rnDeriv volume z.1*(μ.map B).rnDeriv volume z.2):=by
  have e:=prod_withDensity (μ:=volume) (ν:=volume)
   (Measure.measurable_rnDeriv (μ.map A) volume) (Measure.measurable_rnDeriv (μ.map B) volume)
  rw [qfz ha,qfz hb] at e
  exact Eq.trans h e
 refine ⟨E.toAddEquiv,fun u=>(qea E.symm).toReal*density (μ.map A) volume u,
  density (μ.map B) volume,?_⟩
 filter_upwards [qnQ E hμ.ac
  (show Measurable (fun z:Mat K =>
   (μ.map A).rnDeriv volume z.1*(μ.map B).rnDeriv volume z.2) from
   ((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
     ((Measure.measurable_rnDeriv ..).comp measurable_snd)) hp] with z he
 unfold density
 rw [he,ENNReal.toReal_mul,ENNReal.toReal_mul,←ks]
 rfl
variable {Ω:Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {m:Measure Ω} [IsFiniteMeasure m] [NeZero m] {Z:Ω→ Mat K} {w:K × Ω→ℝ≥0∞} {H:Ω→ Form K} {n:ℕ} {c:ℝ≥0∞}
lemma jh.qem
  (h:jh m Z w (vn (inverseQ H n) c))
  (hz:jm (m.map Z)) (hH:jn H) (hn:n≠0) (hc:qe c)
  (hA:Function.Surjective A) (hB:Function.Surjective B) (hi:Split (m.map Z) A B) :
  False:=by
 obtain ⟨E,l,r,he⟩:=hi.factor (h.qfa hz) hA hB
 exact h.excluded hz hH hn hc E he
end qa.qc
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qc
variable {X Y ι κ:Type*} [MeasurableSpace X] [MeasurableSpace Y] {l:Filter ι} {k:Filter κ} {m n:ι→ Measure X} {μ:Measure X}
def Below (l:Filter ι) (m n:ι→ Measure X):Prop:=
 ∃ e:ι→ℝ≥0∞, Tendsto e l (𝓝 0) ∧
  ∀ᶠ i in l, ∀ s,MeasurableSet s→ m i s≤ n i s+e i
lemma Below.comp (h:Below l m n) {φ:κ→ι} (hφ:Tendsto φ k l) :
  Below k (m ∘ φ) (n ∘ φ):=by
 obtain ⟨e,he,hh⟩:=h
 exact ⟨_,he.comp hφ,hφ.eventually hh⟩
lemma Below.map (h:Below l m n) {f:ι→ X→ Y} (hf : ∀ i,Measurable (f i)) :
  Below l (fun i=>(m i).map (f i)) (fun i=>(n i).map (f i)):=by
 obtain ⟨e,he,hh⟩:=h
 refine ⟨e,he,?_⟩
 filter_upwards [hh] with i hi s hs
 rw [Measure.map_apply (hf i) hs,Measure.map_apply (hf i) hs]
 exact hi _ (hf i hs)
variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [OpensMeasurableSpace Y]
def asProb (μ:Measure X) (hp:kU μ):ProbabilityMeasure X:=⟨μ,hp⟩
structure Weak (l:Filter ι) (m:ι→ Measure X) (μ:Measure X):Prop where
 prob : ∀ i,kU (m i)
 limit:kU μ
 tendsto:Tendsto (fun i=>asProb (m i) (prob i))
  l (𝓝 (asProb μ limit))
lemma Weak.comp (h:Weak l m μ) {φ:κ→ι} (hφ:Tendsto φ k l) :
  Weak k (m ∘ φ) μ:=⟨fun i=>h.prob (φ i),h.limit,h.tendsto.comp hφ⟩
lemma Weak.same (h:Weak l m μ) (he:m=ᶠ[l] n) (hp : ∀ i,kU (n i)) :
  Weak l n μ:=by
 refine ⟨hp,h.limit,h.tendsto.congr' ?_⟩
 exact he.mono fun _ hi=>ProbabilityMeasure.toMeasure_injective hi
lemma Weak.unique [T2Space (ProbabilityMeasure X)] [l.NeBot]
  (h:Weak l m μ) {ν:Measure X} (h':Weak l m ν):μ=ν:=
 congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h.tendsto h'.tendsto)
lemma Weak.test (h:Weak l m μ) (f:BoundedContinuousFunction X ℝ) :
  Tendsto (fun i=> ∫ x,f x ∂m i) l (𝓝 (∫ x,f x ∂μ)):=
 ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto f
variable [HasOuterApproxClosed X]
lemma Weak.qes (h:Weak l m μ) {s:Set X} (hs:IsOpen s) :
  μ s≤ liminf (fun i=> m i s) l:=
 ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs
lemma Weak.qli (h:Weak l m μ) {s:Set X} (hs:IsClosed s) :
  limsup (fun i=> m i s) l≤μ s:=
 ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs
variable [l.IsCountablyGenerated]
lemma Weak.qcw (h:Weak l m μ) (hb:Below l m n)
  (hp : ∀ i,kU (n i)):Weak l n μ:=by
 obtain ⟨e,he,hh⟩:=hb
 refine ⟨hp,h.limit,tendsto_of_forall_isOpen_le_liminf' ?_⟩
 intro s hs
 change μ s≤ liminf (fun i=>n i s) l
 rw [←ENNReal.liminf_add_of_right_tendsto_zero he]
 exact (h.qes hs).trans (liminf_le_liminf (hh.mono fun i hi=>hi s hs.measurableSet))
lemma Weak.map (h:Weak l m μ) {f:X→ Y} (hf:Measurable f)
  (hc : ∀ᵐ x ∂μ,ContinuousAt f x) :
  Weak l (fun i=>(m i).map f) (μ.map f):=by
 refine ⟨fun i=>jw (h.prob i) hf,jw h.limit hf,
  tendsto_of_forall_isOpen_le_liminf' ?_⟩
 intro s hs
 change μ.map f s≤ liminf (fun i=>(m i).map f s) l
 simp only [Measure.map_apply hf hs.measurableSet]
 refine kl ?_ ((h.qes (isOpen_interior (s:=f ⁻¹' s))).trans
  (liminf_le_liminf (Eventually.of_forall fun i=> measure_mono interior_subset)))
 apply measure_mono_ae
 filter_upwards [hc] with x hx hxs
 exact mem_interior_iff_mem_nhds.mpr (hx (hs.mem_nhds hxs))
end qa.qc
namespace qa.qc
variable {X Y Z ι:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {l:Filter ι} {m:ι→ Measure X} {μ:Measure X}
variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
lemma Weak.prod {p:ι→ Measure Y} {ν:Measure Y} (h:Weak l m μ) (h':Weak l p ν) :
  Weak l (fun i=>(m i).prod (p i)) (μ.prod ν):=by
 exact ⟨fun i=>(ProbabilityMeasure.prod (asProb _ (h.prob i))
  (asProb _ (h'.prob i))).2,(ProbabilityMeasure.prod (asProb _ h.limit)
   (asProb _ h'.limit)).2,(ProbabilityMeasure.continuous_prod.tendsto _).comp
     (h.tendsto.prodMk_nhds h'.tendsto)⟩
omit [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] in
lemma qrD {u:ι→ X} {a:X} (h:Tendsto u l (𝓝 a)) :
  Weak l (fun i=>Measure.dirac (u i)) (Measure.dirac a):=
 ⟨fun _=>inferInstance,inferInstance,(continuous_diracProba.tendsto _).comp h⟩
lemma Weak.constant (h:Weak l m μ) {u:ι→ Y} {a:Y} (hu:Tendsto u l (𝓝 a)) :
  Weak l (fun i=>(m i).map (fun x=>(x,u i))) (μ.map (fun x=>(x,a))):=by
 have:=h.limit
 have : ∀ i,kU (m i):=h.prob
 simpa only [Measure.prod_dirac] using h.prod (qrD hu)
variable [l.IsCountablyGenerated]
lemma Weak.vary [PseudoMetricSpace Z] [BorelSpace Z]
  (h:Weak l m μ) {u:ι→ Y} {a:Y} (hu:Tendsto u l (𝓝 a))
  {f:X × Y→ Z} (hf:Measurable f)
  (hc : ∀ᵐ x ∂μ,ContinuousAt f (x,a)) :
  Weak l (fun i=>(m i).map (fun x=>f (x,u i))) (μ.map (fun x=>f (x,a))):=by
 have hc' : ∀ᵐ z ∂μ.map (fun x=>(x,a)),ContinuousAt f z:=
  (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
   (measurableSet_of_continuousAt f)).mpr hc
 have he (p:Measure X) (b:Y) :
   (p.map (fun x=>(x,b))).map f=p.map (fun x=>f (x,b)):=
  Measure.map_map hf (measurable_id.prodMk measurable_const)
 simpa only [he] using (h.constant hu).map hf hc'
variable {M:ι→ Measure (X × Y)} {P:Measure (X × Y)} {v:ι→ Measure Y}
lemma Weak.qaY [l.NeBot] (h:Weak l M P) (hm : ∀ i,kU (m i))
  (hv : ∀ i,kU (v i))
  (hb:Below l M (fun i=>(m i).prod (v i))) :
  Weak l m P.fst∧Weak l v P.snd∧P=P.fst.prod P.snd:=by
 have : ∀ i,kU (m i):=hm
 have : ∀ i,kU (v i):=hv
 have h₁:Weak l m P.fst:=by
  apply (h.map measurable_fst (Eventually.of_forall (fun _=>continuous_fst.continuousAt))).qcw _ hm
  have hb':=hb.map (f:=fun _=>Prod.fst) (fun _=> measurable_fst)
  simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hb'
 have h₂:Weak l v P.snd:=by
  apply (h.map measurable_snd (Eventually.of_forall (fun _=>continuous_snd.continuousAt))).qcw _ hv
  have hb':=hb.map (f:=fun _=>Prod.snd) (fun _=> measurable_snd)
  simpa only [Measure.map_snd_prod,measure_univ,one_smul] using hb'
 exact ⟨h₁,h₂,(h.qcw hb (fun i=>by infer_instance)).unique (h₁.prod h₂)⟩
lemma Weak.iid [l.NeBot] {M:ι→ Measure (X × X)} {P:Measure (X × X)}
  (h:Weak l M P) (hm : ∀ i,kU (m i))
  (hb:Below l M (fun i=>(m i).prod (m i))) :
  Weak l m P.fst∧P=P.fst.prod P.fst:=by
 obtain ⟨h₁,h₂,he⟩:=h.qaY hm hm hb
 rw [←h₁.unique h₂] at he
 exact ⟨h₁,he⟩
end qa.qc
namespace qa.qc
variable {X Y ι:Type*} [MeasurableSpace X] [MeasurableSpace Y] {l:Filter ι} {m:ι→ Measure X} {μ:Measure X}
variable [TopologicalSpace X] [BorelSpace X]
lemma qfd [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] {m:ℕ→ Measure X}
  (hm : ∀ i,kU (m i)) {s:Set X} (hs:IsCompact s)
  (hs' : ∀ i, ∀ᵐ x ∂m i,x∈s) :
  ∃ (μ:Measure X) (φ:ℕ→ℕ),StrictMono φ∧Weak atTop (m ∘ φ) μ:=by
 let u:=fun i=>asProb _ (hm i)
 have hc:IsCompact (closure (range u)):=by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  refine fun ε _=>⟨s,hs,?_⟩
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact (show m i sᶜ=0 from hs' i).le.trans bot_le
 obtain ⟨ν,_,φ,hφ,ht⟩:=hc.tendsto_subseq (x:=u) (fun i=>subset_closure (mem_range_self i))
 exact ⟨ν,φ,hφ,fun i=>hm (φ i),ν.2,ht⟩
variable [TopologicalSpace.PseudoMetrizableSpace X] [l.NeBot]
lemma Weak.qhF (h:Weak l m μ) {s:Set X} (hs:IsOpen s)
  {a:ℝ≥0∞} (ha : ∀ᶠ i in l,m i s≤ a):μ s≤ a:=
 (h.qes hs).trans (liminf_le_of_frequently_le ha.frequently)
lemma Weak.qgg (h:Weak l m μ) {s:Set X} (hs:IsClosed s)
  {a:ℝ≥0∞} (ha : ∀ᶠ i in l,a≤ m i s):a≤μ s:=
 (le_limsup_of_frequently_le ha.frequently).trans (h.qli hs)
lemma Weak.support (h:Weak l m μ) {s:Set X} (hs:IsClosed s)
  (ha : ∀ᶠ i in l, ∀ᵐ x ∂m i,x∈s) : ∀ᵐ x ∂μ,x∈s:=by
 apply le_bot_iff.mp
 exact h.qhF hs.isOpen_compl (ha.mono fun i hi=>(show m i sᶜ=0 from hi).le)
omit [l.NeBot] in
lemma Weak.qnY [l.IsCountablyGenerated]
  [TopologicalSpace Y] [BorelSpace Y]
  (h:Weak l m μ) {f:X→ Y} (hf:Continuous f) :
  Weak l (fun i=>(m i).map f) (μ.map f):=
 h.map hf.measurable (Eventually.of_forall fun _=>hf.continuousAt)
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Pack (E:Type*):=ℝ × E
def pack (x:E):Pack E:=(window x,window x • x)
def unpack (p:Pack E):E:=p.1⁻¹ • p.2
def shell (E:Type*) [NormedAddCommGroup E]:=
 {p:Pack E | 0≤ p.1∧p.1 + ‖p.2‖ = 1}
omit [NormedSpace ℝ E] in
lemma vb:Continuous (window (E:=E)):=
 (continuous_const.add continuous_norm).inv₀ (fun x=>by change (1:ℝ)+‖x‖ ≠ 0; positivity)
lemma qcy:Continuous (pack (E:=E)):=
 vb.prodMk (vb.smul continuous_id)
@[simp] theorem qrw (x:E):unpack (pack x)=x:=
 inv_smul_smul₀ (vc x).ne' _
lemma qhI (x:E):pack x∈shell E:=by
 refine ⟨(vc x).le,?_⟩
 simp only [pack,norm_smul,Real.norm_of_nonneg (vc x).le]
 conv_lhs=>lhs; rw [←mul_one (window x)]
 rw [←mul_add]
 exact inv_mul_cancel₀ (by positivity:(1:ℝ)+‖x‖ ≠ 0)
omit [NormedSpace ℝ E] in
lemma qcE:IsClosed (shell E):=
 (isClosed_le continuous_const continuous_fst).inter
  (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)
omit [NormedSpace ℝ E] in
lemma qir [ProperSpace E]:IsCompact (shell E):=by
 apply (isCompact_closedBall (0:Pack E) 1).of_isClosed_subset qcE
 rintro ⟨a,x⟩ ⟨ha,he⟩
 simp only [mem_closedBall,dist_zero_right,Prod.norm_def,ky,
  abs_of_nonneg ha,max_le_iff]
 constructor <;> linarith [kh x]
lemma qiW {p:Pack E} (h:p.1≠0):ContinuousAt unpack p:=
 (continuous_fst.continuousAt.inv₀ h).smul continuous_snd.continuousAt
lemma qcS [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]:Measurable (unpack (E:=E)):=
 measurable_fst.inv.smul measurable_snd
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
lemma qoF [ProperSpace E] (m:ℕ→ Measure E) [∀ i,kU (m i)] :
  ∃ (μ:Measure (Pack E)) (φ:ℕ→ℕ),StrictMono φ ∧
   Weak atTop (fun i=>(m (φ i)).map pack) μ ∧ ∀ᵐ p ∂μ,p∈shell E:=by
 have ha (i:ℕ) : ∀ᵐ p ∂(m i).map pack,p∈shell E:=
  (ae_map_iff qcy.measurable.aemeasurable qcE.measurableSet).mpr
   (Eventually.of_forall qhI)
 obtain ⟨μ,φ,hφ,h⟩:=qfd (m:=fun i=>(m i).map pack)
  (fun i=>jw (by infer_instance) qcy.measurable) qir ha
 exact ⟨μ,φ,hφ,h,h.support qcE (Eventually.of_forall fun i=>ha _)⟩
lemma Weak.expand {m:ℕ→ Measure E} {μ:Measure (Pack E)}
  (h:Weak atTop (fun i=>(m i).map pack) μ) (ha : ∀ᵐ p ∂μ,p.1≠0) :
  Weak atTop m (μ.map unpack):=by
 have he:unpack (E:=E) ∘ pack=id:=funext qrw
 simpa only [Measure.map_map qcS qcy.measurable,he,Measure.map_id] using
  h.map qcS (ha.mono fun _ hp=>qiW hp)
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
abbrev Label (K:Type):=K × Row K
abbrev Line (K:Type):=Label K × Label K
abbrev jk (K:Type):=Pack (Line K)
def onLine (a:Line K) (t:K):=a.1+t • a.2
def evaluate (z:Line K × Row K):Label K × Label K:=
 (onLine z.1 z.2.1,onLine z.1 z.2.2)
def jZ (a:jk K) (t:K):=a.1/(a.1 + ‖onLine a.2 t‖)
def jO (z:jk K × Row K):ℝ × ℝ:=
 (jZ z.1 z.2.1,jZ z.1 z.2.2)
def record (z:Line K × Row K):jk K × Row K:=(pack z.1,z.2)
lemma vj:Continuous (evaluate (K:=K)):=by
 unfold evaluate onLine
 fun_prop
lemma qeD:Continuous (record (K:=K)):=by
 unfold record
 have:=qcy (E:=Line K)
 fun_prop
lemma qcn:Measurable (jO (K:=K)):=by
 unfold jO jZ onLine
 fun_prop
lemma qoB (a:Line K) (r:ℝ) (t:K) :
  onLine (r • a) t=r • onLine a t:=by
 simp only [onLine,Prod.smul_fst,Prod.smul_snd,smul_add,smul_comm t r]
lemma qpb (a:Line K) (t:K):jZ (pack a) t=window (onLine a t):=by
 have hp:=vc a
 simp only [jZ,pack,qoB,norm_smul,Real.norm_of_nonneg hp.le]
 rw [show window a+window a * ‖onLine a t‖ = window a*(1+‖onLine a t‖) by ring,
  kP (window a),div_mul_eq_div_div_swap,div_self hp.ne',one_div]
 rfl
lemma qns (z:Line K × Row K) :
  jO (record z)=Prod.map window window (evaluate z):=by
 simp [jO,record,evaluate,qpb]
lemma qoC {a:Line K} (ha:a≠0) :
  ∀ᵐ t ∂volume,onLine a t≠0:=by
 by_cases h : ∃ t,onLine a t=0
 ·obtain ⟨s,hs⟩:=h
  filter_upwards [vd s] with t ht he
  have hv:(t-s) • a.2=0:=by
   rw [sub_smul]
   unfold onLine at hs he
   exact sub_eq_zero.mpr (add_left_cancel (he.trans hs.symm))
  have hv':=(smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ht)
  rw [onLine,hv',smul_zero,add_zero] at hs
  exact ha (Prod.ext hs hv')
 exact Eventually.of_forall fun t ht=>h ⟨t,ht⟩
def validAt (a:jk K) (t:K):Prop:=a.1 + ‖onLine a.2 t‖ ≠ 0
lemma qrx {a:jk K} (ha:a∈shell (Line K)) :
  ∀ᵐ t ∂volume,validAt a t:=by
 by_cases h:a.1=0
 ·have h₂:a.2≠0:=by
   intro he
   have:=ha.2
   simp [h,he] at this
  filter_upwards [qoC h₂] with t ht
  simpa [validAt,h] using ht
 exact Eventually.of_forall fun t =>
  ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha.1 (Ne.symm h)) (kh _))
lemma qnq {z:jk K × Row K}
  (h:validAt z.1 z.2.1∧validAt z.1 z.2.2):ContinuousAt jO z:=by
 unfold jO jZ onLine
 apply ContinuousAt.prodMk
 ·exact continuous_fst.fst.continuousAt.div (by fun_prop) h.1
 exact continuous_fst.fst.continuousAt.div (by fun_prop) h.2
lemma qgY {μ:Measure (jk K)} {ν:Measure (Row K)}
  [kU ν] (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume) :
  ∀ᵐ z ∂μ.prod ν,validAt z.1 z.2.1∧validAt z.1 z.2.2:=by
 apply (Measure.ae_prod_iff_ae_ae ?_).mpr
 ·filter_upwards [hμ] with a ha
  have h:=qrx ha
  exact hν.ae_le (Eventually.and (Measure.quasiMeasurePreserving_fst.ae h)
   (Measure.quasiMeasurePreserving_snd.ae h))
 unfold validAt onLine
 apply MeasurableSet.inter <;> exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
set_option maxHeartbeats 2000000 in
lemma qnr {μ:Measure (jk K)} {ν:Measure (Row K)}
  [kU μ] [kU ν] {ρ:Measure ℝ} [kU ρ]
  (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume)
  (h:(μ.prod ν).map jO=ρ.prod ρ)
  (hp:0 < ρ (Ici (1/2))) :
  ∀ᵐ a ∂μ,a.1≠0:=by
 have ha:=qgY hμ hν
 have he : ∀ᵐ z ∂ρ.prod ρ,z.1≠0→ z.2≠0:=by
  rw [←h]
  apply (ae_map_iff qcn.aemeasurable ?_).mpr
  ·filter_upwards [ha] with z hz
   change jZ z.1 z.2.1≠0→ jZ z.1 z.2.2≠0
   simp only [jZ,ne_eq,div_eq_zero_iff,validAt] at *
   tauto
  simp only [imp_iff_not_or,not_not]
  exact (measurableSet_eq_fun measurable_fst measurable_const).union
   (measurableSet_eq_fun measurable_snd measurable_const).compl
 have hb : ∀ᵐ r ∂ρ,r≠0:=
  qjU (s:={r | r≠0}) he (hp.trans_le (measure_mono (fun x hx=>by
   change 1/2≤ x at hx
   exact ne_of_gt (by linarith))))
 have he' : ∀ᵐ z ∂μ.prod ν,(jO z).1≠0:=by
  apply ae_of_ae_map qcn.aemeasurable (p:=fun z=>z.1≠0)
  rw [h]
  exact Measure.quasiMeasurePreserving_fst.ae hb
 filter_upwards [Measure.ae_ae_of_ae_prod he'] with a haa
 obtain ⟨z,hz⟩:=haa.exists
 intro e
 simp [jO,jZ,e] at hz
def qau (m:Measure (Label K)):=
 (1:ℝ≥0∞)/4≤ m (closedBall 0 1)
lemma qau.qcT {m:Measure (Label K)} (h:qau m) :
  (1:ℝ≥0∞)/4≤ m.map window (Ici (1/2)):=by
 rw [Measure.map_apply vb.measurable measurableSet_Ici]
 apply h.trans (measure_mono _)
 intro x hx
 simp only [mem_closedBall,dist_zero_right] at hx
 change 1/2≤(1+‖x‖)⁻¹
 rw [←one_div]
 exact one_div_le_one_div_of_le (by positivity) (by linarith)
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {μ:Measure (jk K)} {ν:Measure (Row K)}
lemma Below.qpn (h:Below atTop (fun i=>(M i).map evaluate)
  (fun i=>(m i).prod (m i))) [∀ i,kU (m i)] :
  Below atTop (fun i=>((M i).map record).map jO)
   (fun i=>((m i).map window).prod ((m i).map window)):=by
 have he:=h.map (f:=fun _=>Prod.map window window) (fun _ =>
  vb.measurable.prodMap vb.measurable)
 have hh:jO ∘ (record (K:=K))=(Prod.map window window) ∘ evaluate:=
  funext qns
 simpa only [Measure.map_map qcn qeD.measurable,hh,
  Measure.map_map (vb.measurable.prodMap vb.measurable)
   vj.measurable,Measure.map_prod_map _ _ vb.measurable
   vb.measurable] using he
lemma qot [kU μ] [kU ν]
  [∀ i,kU (m i)]
  (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume)
  (h:Weak atTop (fun i=>(M i).map record) (μ.prod ν))
  (hm : ∀ᶠ i in atTop,qau (m i))
  (hb:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))) :
  ∀ᵐ a ∂μ,a.1≠0:=by
 have hw:=h.map qcn ((qgY hμ hν).mono fun z hz=>qnq hz)
 obtain ⟨hv,he⟩:=hw.iid (fun i=>jw (μ:=m i) (by infer_instance)
  vb.measurable) hb.qpn
 have:=hv.limit
 exact qnr hμ hν he ((by norm_num:(0:ℝ≥0∞)<1/4).trans_le
  (hv.qgg isClosed_Ici (hm.mono fun _ hi=>hi.qcT)))
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {μ:Measure (jk K)} {ν:Measure (Row K)}
def restore (z:jk K × Row K):Line K × Row K:=(unpack z.1,z.2)
lemma Weak.qpQ [kU μ] [kU ν]
  (h:Weak atTop (fun i=>(M i).map record) (μ.prod ν)) (hp : ∀ᵐ p ∂μ,p.1≠0) :
  Weak atTop M ((μ.map unpack).prod ν):=by
 have hm:Measurable (restore (K:=K)):=(qcS.comp measurable_fst).prodMk measurable_snd
 have hc : ∀ᵐ x ∂μ.prod ν,ContinuousAt restore x:=by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with x hx
  exact ((qiW hx).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
 have he:restore ∘ record (K:=K)=id:=by
  ext1 z
  simp [Function.comp,restore,record]
 have he':(μ.prod ν).map restore=(μ.map unpack).prod ν:=by
  change (μ.prod ν).map (Prod.map unpack id)=_
  simpa only [Measure.map_id] using
   (Measure.map_prod_map μ ν qcS measurable_id).symm
 simpa only [Measure.map_map hm qeD.measurable,he,Measure.map_id,he'] using h.map hm hc
def qdm (M:ℕ→ Measure (Line K × Row K)) (ν:Measure (Row K)):=
 ∀ (φ:ℕ→ℕ),StrictMono φ → ∀ μ:Measure (jk K),
  Weak atTop (fun i=>(M (φ i)).fst.map pack) μ →
  Weak atTop (fun i=>(M (φ i)).map record) (μ.prod ν)
structure vS (M:ℕ→ Measure (Line K × Row K)) (m:ℕ→ Measure (Label K))
  (ν:Measure (Row K)):Prop where
 prob : ∀ i,kU (M i)
 label : ∀ i,kU (m i)
 slope:kU ν
 ac:ν ≪ volume
 limit:qdm M ν
 bound : ∀ᶠ i in atTop,qau (m i)
 joint:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))
lemma vS.converge (h:vS M m ν) :
  ∃ (φ:ℕ→ℕ) (ρ:Measure (Line K)) (P:Measure (Label K)),
   StrictMono φ∧kU ρ ∧
   Weak atTop (fun i=>(M (φ i)).fst) ρ∧Weak atTop (m ∘ φ) P ∧
   (ρ.prod ν).map evaluate=P.prod P:=by
 have:=h.prob
 have:=h.slope
 obtain ⟨μ,φ,hφ,hw,hs⟩:=qoF (fun i=>(M i).fst)
 change Weak atTop (fun i=>(M (φ i)).fst.map pack) μ at hw
 have hh:kU μ:=hw.limit
 have hl:=h.limit φ hφ μ hw
 have hm : ∀ i,kU ((m ∘ φ) i):=fun i=>h.label (φ i)
 have hb:Below atTop (fun i=>(M (φ i)).map evaluate)
   (fun i=>((m ∘ φ) i).prod ((m ∘ φ) i)):=h.joint.comp hφ.tendsto_atTop
 have hp:=qot (m:=m ∘ φ) hs h.ac hl (hφ.tendsto_atTop.eventually h.bound) hb
 have ha:=hw.expand hp
 have hf:=(hl.qpQ hp).qnY vj
 obtain ⟨hP,he⟩:=hf.iid hm hb
 exact ⟨φ,_,_,hφ,ha.limit,ha,hP,he⟩
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)} {ν:Measure (Row K)}
def Wide (m:Measure (Label K)):=
 ∀ f:Label K→ₗ[K] K,f≠0 → ∀ c, ¬∀ᵐ z ∂m,f z=c
def qbb (m:ℕ→ Measure (Label K)):=
 ∀ f:Label K→ₗ[K] K,f≠0 → ∀ c, ∃ r:ℝ,0 < r ∧
  ∃ b:ℝ≥0∞, b < 1 ∧ ∀ᶠ i in atTop,m i {z | ‖f z - c‖ < r} ≤ b
lemma qbb.wide {m:ℕ→ Measure (Label K)}
  (h:qbb m) {φ:ℕ→ℕ} (hφ:StrictMono φ)
  (hw:Weak atTop (m ∘ φ) P):Wide P:=by
 have:=hw.limit
 intro f hf c he
 obtain ⟨r,hr,b,hb,hs⟩:=h f hf c
 have hl:=hw.qhF (isOpen_lt (f.continuous_of_finiteDimensional.sub
  (continuous_const (y:=c))).norm continuous_const) (hφ.tendsto_atTop.eventually hs)
 have hp:P univ≤ P {z | ‖f z-c‖ < r}:=by
  apply measure_mono_ae
  filter_upwards [he] with z hz _
  change ‖f z - c‖ < r
  simpa [hz] using hr
 rw [measure_univ] at hp
 exact hb.not_ge (hp.trans hl)
def decode (a:Line K):Mat K:=
 let x:= -a.2.1⁻¹ • a.2.2
 (x,a.1.2+a.1.1 • x)
def goodLine (a:Line K):Prop:=a.2.1≠0
lemma qlO {a:Line K} (ha:goodLine a):ContinuousAt decode a:=by
 unfold decode
 have hh:ContinuousAt (fun a:Line K=>a.2.1⁻¹) a:=
  continuous_snd.fst.continuousAt.inv₀ ha
 exact (hh.neg.smul continuous_snd.snd.continuousAt).prodMk
  (continuous_fst.snd.continuousAt.add
   (continuous_fst.fst.continuousAt.smul (hh.neg.smul continuous_snd.snd.continuousAt)))
lemma vi:Measurable (decode (K:=K)):=by
 unfold decode
 fun_prop
lemma qeo {a:Line K} (ha:goodLine a) (t:K) :
  normal (onLine a t).1 (decode a)=(onLine a t).2:=by
 simp only [qB,onLine,decode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
  Prod.smul_snd,smul_eq_mul,add_smul,mul_smul,neg_smul,smul_neg,smul_inv_smul₀
   (show a.2.1≠0 from ha)]
 abel
structure jF (ρ:Measure (Line K)) (P:Measure (Label K)) (ν:Measure (Row K)) :
  Prop where
 source:kU ρ
 label:kU P
 slope:kU ν
 diffuse:ν ≪ volume
 law:(ρ.prod ν).map evaluate=P.prod P
 wide:Wide P
namespace jF
variable (h:jF ρ P ν)
include h
set_option maxHeartbeats 2000000 in
lemma avoid (c:K) : ∀ᵐ z ∂P,z.1≠c:=by
 have:=h.label
 have:=h.slope
 have hp : ∀ᵐ z ∂P.prod P,z.1.1=c→ z.2.1=c:=by
  rw [←h.law]
  apply (ae_map_iff vj.measurable.aemeasurable ?_).mpr
  ·apply (Measure.ae_prod_iff_ae_ae ?_).mpr
   ·filter_upwards with a
    by_cases ha:a.2.1=0
    ·filter_upwards with x
     simp [evaluate,onLine,ha]
    have hu:=vd ((c-a.1.1)/a.2.1)
    filter_upwards [h.diffuse.ae_le (Measure.quasiMeasurePreserving_fst.ae hu)] with z hz he
    exact False.elim (hz ((eq_div_iff ha).mpr (by
     change a.1.1+z.1*a.2.1=c at he
     linear_combination he)))
   simp only [imp_iff_not_or]
   apply MeasurableSet.union
   ·exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
   exact measurableSet_eq_fun (by fun_prop) measurable_const
  simp only [imp_iff_not_or]
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
   (measurableSet_eq_fun (by fun_prop) measurable_const)
 by_contra ha
 have h₀:0 < P {z | z.1=c}:=by simpa [ae_iff,pos_iff_ne_zero] using ha
 exact h.wide (LinearMap.fst K K _) (by
  intro he
  have hh:=LinearMap.congr_fun he ((1,0):Label K)
  exact one_ne_zero hh) c (qjU (s:={z:Label K | z.1=c}) hp h₀)
lemma regular : ∀ᵐ a ∂ρ,goodLine a:=by
 have:=h.label
 have:=h.slope
 have he : ∀ᵐ z ∂P.prod P,z.2.1≠z.1.1:=by
  apply (Measure.ae_prod_iff_ae_ae
   (isOpen_ne_fun continuous_snd.fst continuous_fst.fst).measurableSet).mpr
  exact Eventually.of_forall fun x=>h.avoid x.1
 rw [←h.law] at he
 have hp:=ae_of_ae_map vj.measurable.aemeasurable he
 filter_upwards [Measure.ae_ae_of_ae_prod hp] with a ha
 obtain ⟨z,hz⟩:=ha.exists
 intro e
 simp [evaluate,onLine,e] at hz
end jF
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)} {ν:Measure (Row K)}
lemma jF.nonflat (h:jF ρ P ν):jm (ρ.map decode):=by
 have:=h.label
 have:=h.slope
 intro f hf a b hh
 let l:Label K→ₗ[K] K:=
  f.comp (LinearMap.snd K K (Row K))+a • (LinearMap.fst K K (Row K))
 have hl (z:Label K):l z=f z.2+a*z.1:=rfl
 have hn:l≠0:=by
  intro he
  apply hf
  apply LinearMap.ext
  intro x
  simpa [hl] using LinearMap.congr_fun he ((0,x):Label K)
 apply h.wide l hn b
 have he : ∀ᵐ z ∂ρ.prod ν,l (evaluate z).1=b:=by
  have hd:=ae_of_ae_map vi.aemeasurable hh
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.regular.and hd)] with z hz
  rw [hl]
  change f (onLine z.1 z.2.1).2+a*(onLine z.1 z.2.1).1=b
  rw [←qeo hz.1,qio,hz.2.1,hz.2.2,kP a,sub_add_cancel]
 have hp : ∀ᵐ z ∂P.prod P,l z.1=b:=by
  rw [←h.law]
  exact (ae_map_iff vj.measurable.aemeasurable
   (measurableSet_eq_fun (l.continuous_of_finiteDimensional.measurable.comp
     measurable_fst) measurable_const)).mpr he
 filter_upwards [Measure.ae_ae_of_ae_prod hp] with z hz
 exact hz.exists.choose_spec
lemma vS.qnN
  {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)}
  (h:vS M m ν) (hd:qbb m) :
  ∃ (φ:ℕ→ℕ) (ρ:Measure (Line K)) (P:Measure (Label K)),
   StrictMono φ∧jF ρ P ν ∧
   Weak atTop (fun i=>(M (φ i)).fst.map decode) (ρ.map decode):=by
 obtain ⟨φ,ρ,P,hφ,hρ,hw,hP,he⟩:=h.converge
 have hl:jF ρ P ν:=
  ⟨hρ,hP.limit,h.slope,h.ac,he,hd.wide hφ hP⟩
 exact ⟨φ,ρ,P,hφ,hl,hw.map vi (hl.regular.mono fun z hz=>qlO hz)⟩
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
def radial (n:ℕ) (s:K):=kV (((1+‖s‖^2)^n)⁻¹)
def qeN (c:ℝ≥0∞) (z:Row K):=
 jac z.1 z.2*(c*(radial (2*dim K) z.1*radial (2*dim K) z.2))
def qW (K:Type) [RCLike K] (c:ℝ≥0∞):Measure (Row K):=
 volume.withDensity (qeN c)
def stretch (a:Line K):=if a.2.1=0 then (1:K) else a.2.1
lemma qqS (a:Line K):stretch a≠0:=by unfold stretch; split <;> simp_all
lemma qqR:Measurable (stretch (K:=K)):=
 Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
  measurable_const (measurable_fst.comp measurable_snd)
def qay (b:K) (r:ℝ):Form K:=
 ⟨r+r⁻¹*‖b‖^2,(-r⁻¹) • b,r⁻¹⟩
lemma qgf (b t:K) (r:ℝ):(qay b r).q t=r+r⁻¹*‖t-b‖^2:=by
 simp only [qay,Form.q,RCLike.smul_re,RCLike.smul_im,RCLike.norm_sq_eq_def,map_sub]
 ring
lemma qlc (b:K) {r:ℝ} (hr:0 < r):qao (qay b r):=by
 constructor
 ·simp only [qay,Form.det,norm_smul,ky,abs_neg,abs_of_pos (inv_pos.mpr hr)]
  field_simp
  ring
 intro t
 rw [qgf]
 positivity
def pattern (a:Line K):Form K:=qay a.1.1 ‖stretch a‖
lemma qcz:jn (pattern (K:=K)):=by
 have hh:Measurable (fun a:Line K=> ‖stretch a‖):=qqR.norm
 refine ⟨?_,?_,?_,fun a=>qlc _ (norm_pos_iff.mpr (qqS a))⟩ <;>
  unfold pattern qay <;> fun_prop
def slope (a:Line K) (s:K):=(onLine a s).1
def slopes (a:Line K):=Prod.map (slope a) (slope a)
lemma qcK (a:Line K) (s:K):slope a s=a.1.1+a.2.1*s:=by
 simp [slope,onLine,kP]
lemma qiB {a:Line K} (ha:goodLine a) :
  MeasurePreserving (slopes a)
   (kV (‖a.2.1‖^(2*dim K)) • volume) volume:=by
 have hs:=(measurePreserving_add_left volume (a.1.1,a.1.1)).comp (qcD _ ha)
 have he:slopes a=(fun x=>(a.1.1,a.1.1)+x) ∘ (fun x=>a.2.1 • x):=by
  ext1 z
  simp [slopes,Prod.ext_iff,qcK]
 rwa [he]
lemma qnx {a:Line K} (ha:goodLine a) (s:K) (n:ℕ) :
  kV (‖a.2.1‖^n)*inverseQ pattern n (slope a s,a)=radial n s:=by
 have hr:=norm_pos_iff.mpr (show a.2.1≠0 from ha)
 have hq:(pattern a).q (slope a s) = ‖a.2.1‖ * (1+‖s‖^2):=by
  rw [pattern,qgf,qcK,add_sub_cancel_left,norm_mul,stretch,if_neg ha]
  field_simp
 unfold inverseQ radial
 rw [←ENNReal.ofReal_mul (by positivity),hq,mul_pow,mul_inv,←ks,
  mul_inv_cancel₀ (by positivity),one_mul]
lemma qnz (a:Line K) (s t:K) :
  jac (slope a s) (slope a t)=kV (‖a.2.1‖^(2*dim K))*jac s t:=by
 rw [jac,jac,qcK,qcK,add_sub_add_left_eq_sub,←mul_sub,
  norm_mul,mul_pow,ENNReal.ofReal_mul (by positivity)]
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)}
variable {c:ℝ≥0∞}
def jd (c:ℝ≥0∞):=vn (inverseQ (pattern (K:=K)) (2*dim K)) c
lemma qbG (c:ℝ≥0∞):Measurable (jd (K:=K) c):=by
 have hg:=qcz.meas (K:=K) (2*dim K)
 unfold jd vn jac
 fun_prop
lemma qjc (hc:qe c) {s t:K} (h:s≠t) (a:Line K) :
  qe (jd c ((s,t),a)):=
 qe.mul ⟨qha h,ENNReal.ofReal_lt_top⟩ (hc.mul
  ((qcz.reg _ _ _).mul (qcz.reg _ _ _)))
lemma qrF {a:Line K} (ha:goodLine a) (c:ℝ≥0∞) :
  (qW K c).map (slopes a)=volume.withDensity (fun z=>jd c (z,a)):=by
 have hm:Measurable (fun z=>jd c (z,a)):=
  (qbG c).comp measurable_prodMk_right
 have he:=qde (qiB ha) hm
 rw [withDensity_smul_measure,←withDensity_smul _
  (hm.comp (qiB ha).measurable)] at he
 apply Eq.trans _ he
 unfold qW
 congr 2
 ext1 z
 simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,slopes,Prod.map,
  jd,vn,qeN,qnz,←qnx ha]
 ac_rfl
def qeK (z:Line K × Row K):=(slopes z.1 z.2,z.1)
lemma qiq:Continuous (qeK (K:=K)):=by
 unfold qeK slopes Prod.map slope onLine
 fun_prop
lemma jF.qqM (h:jF ρ P (qW K c)) :
  (ρ.prod (qW K c)).map qeK=(volume.prod ρ).withDensity (jd c):=by
 have:=h.slope
 have:=h.source
 have hm:Measurable (Function.uncurry (slopes (K:=K))):=
  qiq.measurable.fst
 exact qsU hm (qbG c) (h.regular.mono (fun _ ha=>qrF ha c))
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)}
def qbp {X A:Type*} (z:(X × X) × A):=(z.1.1,z.2)
lemma qaF {X A:Type*} [MeasurableSpace X] [MeasurableSpace A] :
  Measurable (qbp (X:=X) (A:=A)):=
 (measurable_fst.comp measurable_fst).prodMk measurable_snd
def vY {X A:Type*} [MeasurableSpace X] (μ:Measure X)
  (q:(X × X) × A→ℝ≥0∞) (x:X × A):=
 ∫⁻ t,q ((x.1,t),x.2) ∂μ
lemma qgM {X A:Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ:Measure X) [SFinite μ] {q:(X × X) × A→ℝ≥0∞} (hq:Measurable q) :
  Measurable (vY μ q):=
 Measurable.lintegral_prod_right' (f:=fun x:(X × A) × X=>q ((x.1.1,x.2),x.1.2))
  (by fun_prop)
lemma qmH {X A:Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ:Measure X) (m:Measure A) [SFinite μ] [SFinite m]
  {q:(X × X) × A→ℝ≥0∞} (hq:Measurable q) :
  (((μ.prod μ).prod m).withDensity q).map qbp =
   (μ.prod m).withDensity (vY μ q):=by
 ext s hs
 rw [Measure.map_apply qaF hs,withDensity_apply _ (qaF hs),
  withDensity_apply _ hs,←lintegral_indicator (qaF hs),
  ←lintegral_indicator hs,lintegral_prod_symm _
   (hq.indicator (qaF hs)).aemeasurable,
  lintegral_prod_symm _ ((qgM μ hq).indicator hs).aemeasurable]
 apply lintegral_congr
 intro a
 have hm:Measurable (fun z=>(qbp ⁻¹' s).indicator q (z,a)):=
  (hq.indicator (qaF hs)).comp measurable_prodMk_right
 rw [lintegral_prod _ hm.aemeasurable]
 apply lintegral_congr
 intro x
 by_cases hx:(x,a)∈s
 ·simp [indicator,qbp,vY,hx]
 simp [indicator,qbp,hx]
variable {c:ℝ≥0∞}
lemma qrK (hc:qe c) [kU ρ] :
  (∀ᵐ x ∂(volume:Measure K).prod ρ,vY volume (jd c) x≠0) ∧
  (∀ᵐ z ∂(volume:Measure (Row K)).prod ρ,jd c z≠0):=by
 constructor
 ·filter_upwards with x he
  have hm:Measurable (fun t=>jd c ((x.1,t),x.2)):=(qbG c).comp (by fun_prop)
  obtain ⟨t,ht,h⟩:=((vd x.1).and ((lintegral_eq_zero_iff hm).mp he)).exists
  exact (qjc hc ht.symm x.2).1.ne' h
 have h : ∀ᵐ z:Row K ∂volume,z.2≠z.1:=
  (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).mpr
   (Eventually.of_forall vd)
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
 exact (qjc hc hz.symm z.2).1.ne'
lemma qmK [kU ρ]
  (c:ℝ≥0∞) :
  labels ρ decode (vY volume (jd c)) =
   (labeled volume ρ (qaB decode) (jd c)).map
     (fun z=>(z.1.1,z.2.1)):=by
 unfold labels labeled
 rw [←qmH volume ρ (qbG c),
  Measure.map_map (measurable_fst.prodMk (qcH vi)) qaF,
  Measure.map_map (show Measurable (fun z:Row K × Mat K=>(z.1.1,z.2.1))
   by fun_prop) (measurable_fst.prodMk (qce vi))]
 rfl
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)}
namespace jF
variable {c:ℝ≥0∞} (h:jF ρ P (qW K c))
include h
lemma qhK :
  labeled volume ρ (qaB decode) (jd c)=(P.prod P).map vF:=by
 have:=h.slope
 unfold labeled
 rw [←h.qqM,←h.law,Measure.map_map
  (measurable_fst.prodMk (qce vi)) qiq.measurable,
  Measure.map_map qdZ vj.measurable]
 apply Measure.map_congr
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.regular] with z hz
 refine Prod.ext rfl (Prod.ext ?_ ?_)
 ·exact qeo hz z.2.1
 exact qeo hz z.2.2
lemma qiw :
  labels ρ decode (vY volume (jd c))=P:=by
 have:=h.source
 have:=h.label
 rw [qmK,h.qhK,Measure.map_map (show Measurable
  (fun z:Row K × Mat K=>(z.1.1,z.2.1)) by fun_prop) qdZ]
 exact Measure.fst_prod
lemma graphs (hc:qe c) :
  jh ρ decode (vY volume (jd c)) (jd c):=by
 have:=h.source
 obtain ⟨h₁,h₂⟩:=qrK (ρ:=ρ) hc
 refine ⟨vi,qgM _ (qbG c),qbG c,h₁,h₂,?_,?_⟩
 ·have:=h.label
  rw [h.qiw]
  infer_instance
 rw [h.qiw,h.qhK]
lemma qem (hc:qe c)
  {A B:Mat K→ₗ[ℝ] Row K} (ha:Function.Surjective A) (hb:Function.Surjective B)
  (hi:Split (ρ.map decode) A B):False:=by
 have:=h.source
 have hsb:StandardBorelSpace (Line K):=⟨⟨inferInstance,inferInstance,PolishSpace.mk⟩⟩
 have hn:2*dim K≠0:=mul_ne_zero (by decide) Module.finrank_pos.ne'
 exact (h.graphs hc).qem h.nonflat qcz hn hc ha hb hi
end jF
end qa.qc
end
section
open MeasureTheory Filter Set Metric Module
open scoped ENNReal Topology InnerProductSpace
namespace qa.qc
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {A B:ℕ→ E→ₗ[ℝ] F} {m:ℕ→ Measure E}
def ja (m:ℕ→ Measure E) (A B:ℕ→ E→ₗ[ℝ] F):=
 Below atTop (fun i=>(m i).map ((A i).prod (B i)))
  (fun i=>((m i).map (A i)).prod ((m i).map (B i)))
set_option maxHeartbeats 2000000 in
lemma ja.qE (h:ja m A B)
  [∀ i,kU (m i)]
  {φ:ℕ→ℕ} (hφ:StrictMono φ)
  {U V:ℕ→ E→L[ℝ] F} {d e:ℕ→ F→ₗ[ℝ] F}
  (hu : ∀ i x,U i x=d i (A (φ i) x))
  (hv : ∀ i x,V i x=e i (B (φ i) x)) :
  Below atTop (fun i=>(m (φ i)).map (fun x=>(U i x,V i x)))
   (fun i=>((m (φ i)).map (U i)).prod ((m (φ i)).map (V i))):=by
 have hm (f:E→ₗ[ℝ] F):=f.continuous_of_finiteDimensional.measurable
 have hn (f:F→ₗ[ℝ] F):=f.continuous_of_finiteDimensional.measurable
 have ht:=(Below.comp h hφ.tendsto_atTop).map (f:=fun i=>Prod.map (d i) (e i))
  (fun i=>(hn _).prodMap (hn _))
 have hl (i):((m (φ i)).map ((A (φ i)).prod (B (φ i)))).map
   (Prod.map (d i) (e i))=(m (φ i)).map (fun x=>(U i x,V i x)):=by
  rw [Measure.map_map ((hn _).prodMap (hn _))
   (LinearMap.continuous_of_finiteDimensional _).measurable]
  congr 1
  ext1 x
  exact Prod.ext (hu i x).symm (hv i x).symm
 have hr (i):(((m (φ i)).map (A (φ i))).prod ((m (φ i)).map (B (φ i)))).map
   (Prod.map (d i) (e i)) =
   ((m (φ i)).map (U i)).prod ((m (φ i)).map (V i)):=by
  rw [←Measure.map_prod_map _ _ (hn _) (hn _),Measure.map_map (hn _) (hm _),
   Measure.map_map (hn _) (hm _),funext (hu i),funext (hv i)]
  rfl
 simpa only [Function.comp_apply,hl,hr] using ht
end qa.qc
namespace qa.qc
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {A B:ℕ→ E→ₗ[ℝ] F} {m:ℕ→ Measure E} {μ:Measure E}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F] in
lemma ja.comp (h:ja m A B) {φ:ℕ→ℕ} (hφ:StrictMono φ) :
  ja (m ∘ φ) (A ∘ φ) (B ∘ φ):=Below.comp h hφ.tendsto_atTop
set_option maxHeartbeats 2000000 in
lemma ja.limit (h:ja m A B) (hw:Weak atTop m μ)
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i)) :
  ∃ U V:E→ₗ[ℝ] F,Function.Surjective U∧Function.Surjective V ∧
   μ.map (U.prod V)=(μ.map U).prod (μ.map V):=by
 have hprob:=hw.prob
 obtain ⟨φ,U,u,d,hφ,hu,hu',hu''⟩:=qjZ A ha
 obtain ⟨ψ,V,v,e,hψ,hv,hv',hv''⟩:=qjZ (B ∘ φ) (fun i=>hb _)
 have ht:=h.qE (hφ.comp hψ) (U:=u ∘ ψ) (d:=d ∘ ψ) (fun i=>hu'' _)
  (V:=v) (e:=e) hv''
 let f:=fun z:E × (E→L[ℝ] F) × (E→L[ℝ] F)=>(z.2.1 z.1,z.2.2 z.1)
 have hf:Continuous f:=
  (continuous_snd.fst.clm_apply continuous_fst).prodMk
   (continuous_snd.snd.clm_apply continuous_fst)
 have hl:=(hw.comp (hφ.comp hψ).tendsto_atTop).vary
  ((hu'.comp hψ.tendsto_atTop).prodMk_nhds hv') hf.measurable
  (Eventually.of_forall fun _=>hf.continuousAt)
 obtain ⟨_,_,he⟩:=hl.qaY
  (fun i=>jw (hprob _) (u _).measurable)
  (fun i=>jw (hprob _) (v _).measurable) ht
 have he':μ.map (fun x=>(U x,V x))=(μ.map (fun x=>(U x,V x))).fst.prod
   (μ.map (fun x=>(U x,V x))).snd:=he
 unfold Measure.fst Measure.snd at he'
 rw [Measure.map_map measurable_fst (U.measurable.prodMk V.measurable),
  Measure.map_map measurable_snd (U.measurable.prodMk V.measurable)] at he'
 exact ⟨U.toLinearMap,V.toLinearMap,hu,hv,he'⟩
lemma vS.vk {K:Type} [RCLike K] {c:ℝ≥0∞} (hc:qe c)
  {M:ℕ→ Measure (Line K × Row K)} {p:ℕ→ Measure (Label K)}
  (h:vS M p (qW K c)) (hd:qbb p)
  {U V:ℕ→ Mat K→ₗ[ℝ] Row K}
  (ha : ∀ i,Function.Surjective (U i)) (hb : ∀ i,Function.Surjective (V i))
  (hs:ja (fun i=>(M i).fst.map decode) U V):False:=by
 obtain ⟨φ,ρ,P,hφ,hl,hw⟩:=h.qnN hd
 obtain ⟨A,B,hA,hB,hi⟩:=(hs.comp hφ).limit hw (fun _=>ha _) (fun _=>hb _)
 exact hl.qem hc hA hB hi
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
abbrev Coeff (K:Type):=K × Label K
def qn (p:Coeff K) (z:Label K):=
 p.1+p.2.1*z.1+p.2.2.1*z.2.1+p.2.2.2*z.2.2
def Thin (P:Measure (Label K)):Prop:=
 ∀ p:Coeff K,p≠0→ P {z | qn p z=0} < (7:ℝ≥0∞)/8
def ve (P:Measure (Label K)) (p:Coeff K):=
 (7:ℝ≥0∞)/8≤ P {z | ‖qn p z‖ ≤ 1}
lemma qfL (c:ℝ) (p:Coeff K) (z:Label K) :
  qn (c • p) z=c • qn p z:=by
 simp only [qn,Prod.smul_fst,Prod.smul_snd,smul_add,smul_mul_assoc]
set_option maxHeartbeats 2000000 in
lemma Thin.bounded [kU P] (h:Thin P) :
  ∃ C:ℝ, ∀ p,ve P p → ‖p‖ ≤ C:=by
 by_contra! he
 choose p hp hg using fun i:ℕ=>he i
 let r:=fun i=> ‖p i‖⁻¹
 let d:=fun i=>r i • p i
 have hn (i):0 < ‖p i‖:=lt_of_le_of_lt (ke i) (hg i)
 have hr (i):0 < r i:=inv_pos.mpr (hn i)
 have hd (i):d i∈sphere 0 1:=by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (hr i).le]
  exact inv_mul_cancel₀ (hn i).ne'
 obtain ⟨a,ha,φ,hφ,ht⟩:=(isCompact_sphere _ _).tendsto_subseq hd
 have hx:Tendsto r atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
  (tendsto_atTop_mono (fun i=>(hg i).le) tendsto_natCast_atTop_atTop)
 have hh:=ht.prodMk_nhds (hx.comp hφ.tendsto_atTop)
 let f:=fun z:Label K × Coeff K × ℝ=> ‖qn z.2.1 z.1‖ - z.2.2
 have hf:Continuous f:=by unfold f qn; fun_prop
 have hw:Weak (atTop:Filter ℕ) (fun _=>P) P:=by
  exact ⟨fun _=>inferInstance,inferInstance,tendsto_const_nhds⟩
 have hw':=hw.vary hh hf.measurable (Eventually.of_forall fun _=>hf.continuousAt)
 have hb:(7:ℝ≥0∞)/8≤ P {z | qn a z=0}:=by
  have hle:=hw'.qgg (a:=(7:ℝ≥0∞)/8) (s:=Iic 0) isClosed_Iic
  have hm (t:Coeff K × ℝ):Measurable (fun z=>f (z,t)):=
   hf.measurable.comp measurable_prodMk_right
  simp only [Measure.map_apply (hm _) measurableSet_Iic] at hle
  convert hle _ using 2
  ·ext z; simp [f]
  filter_upwards with i
  apply (hp (φ i)).trans
  apply measure_mono
  intro z hz
  change ‖qn (p (φ i)) z‖ ≤ 1 at hz
  change ‖qn (r (φ i) • p (φ i)) z‖ - r (φ i)≤0
  rw [qfL,norm_smul,Real.norm_of_nonneg (hr _).le,sub_nonpos]
  exact mul_le_of_le_one_right (hr _).le hz
 exact (h a (by intro h'; simp [h'] at ha)).not_ge hb
def qav (P:Measure (Label K)) (A:Coeff K→ Prop) (g:Coeff K→ K) (p:Coeff K):=
 A p∧ve P p∧g p≠0 ∧
  ∀ b,A b→ ve P b → ‖g b‖ ≤ 2 * ‖g p‖
lemma Thin.maximal [kU P] (h:Thin P)
  (A:Coeff K→ Prop) (g:Coeff K→ K) (hg : ∀ b, ‖g b‖ ≤ ‖b‖)
  (u:K→ Coeff K) (f:Label K→ K)
  (hu : ∀ r,A (u r)) (he : ∀ r,g (u r)=r)
  (hf : ∀ r z,qn (u r) z=r*f z) :
  ∃ p,qav P A g p:=by
 let s:= {x | ∃ p,A p∧ve P p ∧ ‖g p‖ = x}
 obtain ⟨C,hC⟩:=h.bounded
 have hb:BddAbove s:=⟨C,by
  rintro _ ⟨p,_,hp,rfl⟩
  exact (hg p).trans (hC p hp)⟩
 obtain ⟨r,hr,hm⟩:=qsN P f
 let a:=(r:K)⁻¹
 have ha : ‖a‖ = r⁻¹:=by simp [a,abs_of_pos hr]
 have hs : ‖a‖ ∈ s:=by
  refine ⟨u a,hu _,hm.trans (measure_mono ?_),by rw [he]⟩
  intro z hz
  change ‖qn (u a) z‖ ≤ 1
  rw [hf,norm_mul,ha]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using (show ‖f z‖ ≤ r from hz))
 have hx:0 < sSup s:=lt_of_lt_of_le (by rw [ha];positivity) (le_csSup hb hs)
 obtain ⟨_,⟨p,hp,hp',rfl⟩,ht⟩:=exists_lt_of_lt_csSup ⟨_,hs⟩ (half_lt_self hx)
 refine ⟨p,hp,hp',norm_pos_iff.mp (by linarith),?_⟩
 intro b h₁ h₂
 have hh : ‖g b‖ ≤ sSup s:=le_csSup hb ⟨b,h₁,h₂,rfl⟩
 linarith
structure Gauge (P:Measure (Label K)) where
 u:Coeff K
 v:Coeff K
 w:Coeff K
 first:qav P (fun b=>b.2.2=0) (fun b=>b.2.1) u
 second:qav P (fun b=>b.2.2.2=0) (fun b=>b.2.2.1) v
 last:qav P (fun _=>True) (fun b=>b.2.2.2) w
lemma Thin.gauge [kU P] (h:Thin P):Nonempty (Gauge P):=by
 obtain ⟨u,hu⟩:=h.maximal (fun b=>b.2.2=0) (fun b=>b.2.1)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,t,0,0)) Prod.fst
  (fun _=>rfl) (fun _=>rfl) (by simp [qn])
 obtain ⟨v,hv⟩:=h.maximal (fun b=>b.2.2.2=0) (fun b=>b.2.2.1)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,0,t,0)) (fun z=>z.2.1)
  (fun _=>rfl) (fun _=>rfl) (by simp [qn])
 obtain ⟨w,hw⟩:=h.maximal (fun _=>True) (fun b=>b.2.2.2)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,0,0,t)) (fun z=>z.2.2)
  (fun _=>trivial) (fun _=>rfl) (by simp [qn])
 exact ⟨u,v,w,hu,hv,hw⟩
lemma ve.tail [kU P] {p:Coeff K} (h:ve P p) :
  P.real {z | ‖qn p z‖ ≤ 1}ᶜ≤1/8:=by
 have hm:MeasurableSet {z | ‖qn p z‖ ≤ 1}:=
  (isClosed_le (by unfold qn;fun_prop) continuous_const).measurableSet
 rw [probReal_compl_eq_one_sub hm]
 have ht:=ENNReal.toReal_mono (measure_ne_top _ _) h
 norm_num [ENNReal.toReal_div] at ht
 unfold Measure.real
 linarith
namespace Gauge
variable (G:Gauge P)
def apply (z:Label K):=(qn G.u z,qn G.v z,qn G.w z)
lemma cont:Continuous G.apply:=by unfold apply qn; fun_prop
lemma u0:G.u.2.2=0:=G.first.1
lemma v0:G.v.2.2.2=0:=G.second.1
lemma u_ne:G.u.2.1≠0:=G.first.2.2.1
lemma anchored [kU P]:qau (P.map G.apply):=by
 let s:=G.apply ⁻¹' closedBall 0 1
 let B:=fun p:Coeff K=> {z | ‖qn p z‖ ≤ 1}ᶜ
 have hs:sᶜ⊆B G.u ∪ B G.v ∪ B G.w:=by
  intro z
  simp only [s,mem_compl_iff,mem_preimage,mem_closedBall,dist_zero_right,apply,Prod.norm_def,
   max_le_iff,mem_union,B,mem_ofPred_eq]
  tauto
 have hh:=(measureReal_mono (μ:=P) hs).trans
  ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
 have hm:MeasurableSet s:=G.cont.measurable measurableSet_closedBall
 rw [probReal_compl_eq_one_sub hm] at hh
 unfold qau
 rw [Measure.map_apply G.cont.measurable measurableSet_closedBall,
  ←ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)]
 norm_num [ENNReal.toReal_div]
 change _≤ P.real s
 have h₁:P.real (B G.u)≤1/8:=G.first.2.1.tail
 have h₂:P.real (B G.v)≤1/8:=G.second.2.1.tail
 have h₃:P.real (B G.w)≤1/8:=G.last.2.1.tail
 linarith
end Gauge
lemma qkp (a b:Coeff K) (z:Label K) :
  qn (a+b) z=qn a z+qn b z:=by
 simp only [qn,Prod.fst_add,Prod.snd_add]
 ring
lemma qkq (c:K) (a:Coeff K) (z:Label K) :
  qn (c • a) z=c*qn a z:=by
 simp only [qn,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
 ring
lemma ve.qkO {r:ℝ} (hr:0 < r) {p:Coeff K}
  (h:(7:ℝ≥0∞)/8≤ P {z | ‖qn p z‖ < r}) :
  ve P (r⁻¹ • p):=by
 apply h.trans
 apply measure_mono
 intro z hz
 change ‖qn (r⁻¹ • p) z‖ ≤ 1
 rw [qfL,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
 exact le_of_lt hz
lemma qav.blocks {A:Coeff K→ Prop} {g:Coeff K→ K} {p b:Coeff K}
  (h:qav P A g p) {a:K} (ha:a≠0)
  (hb:A ((‖a‖/4)⁻¹ • b))
  (he:g ((‖a‖/4)⁻¹ • b)=(‖a‖/4)⁻¹ • (a*g p)) :
  P {z | ‖qn b z‖ < ‖a‖/4} ≤ (7:ℝ≥0∞)/8:=by
 have hr:=norm_pos_iff.mpr ha
 have hs:0 < ‖a‖/4:=by positivity
 by_contra! hi
 have hh:=h.2.2.2 _ hb (ve.qkO hs hi.le)
 rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,norm_mul,inv_mul_le_iff₀ hs] at hh
 nlinarith [kF hr (norm_pos_iff.mpr h.2.2.1)]
lemma qhn (f:Label K→ₗ[K] K) (z:Label K) :
  f z=f (1,0,0)*z.1+f (0,1,0)*z.2.1+f (0,0,1)*z.2.2:=by
 have he:z.1 • ((1,0,0):Label K)+z.2.1 • ((0,1,0):Label K) +
   z.2.2 • ((0,0,1):Label K)=z:=by simp
 simpa only [map_add,map_smul,smul_eq_mul,kP] using congrArg f he.symm
namespace Gauge
variable (G:Gauge P)
def mix (a b d c:K):Coeff K:=a • G.u+b • G.v+d • G.w+(-c,0,0,0)
lemma qoj (f:Label K→ₗ[K] K) (c:K) (z:Label K) :
  qn (G.mix (f (1,0,0)) (f (0,1,0)) (f (0,0,1)) c) z=f (G.apply z)-c:=by
 rw [qhn f (G.apply z)]
 simp only [mix,qkp,qkq,apply]
 simp [qn,sub_eq_add_neg]
def radius (a b d:K):=if d≠0 then ‖d‖/4 else if b≠0 then ‖b‖/4 else ‖a‖/4
lemma spread (a b d c:K) (h:a≠0 ∨ b≠0 ∨ d≠0) :
  P {z | ‖qn (G.mix a b d c) z‖ < radius a b d} ≤ (7:ℝ≥0∞)/8:=by
 by_cases hd:d≠0
 ·rw [radius,if_pos hd]
  exact G.last.blocks hd trivial (by simp [mix,G.u0,G.v0])
 have hd':=not_not.mp hd
 subst d
 by_cases hb:b≠0
 ·rw [radius,if_neg hd,if_pos hb]
  apply G.second.blocks hb
  ·simp [mix,G.u0,G.v0]
  simp [mix,G.u0]
 have hb':=not_not.mp hb
 subst b
 rw [radius,if_neg hd,if_neg hb]
 apply G.first.blocks (by simpa using h:a≠0)
 ·simp [mix,G.u0]
 simp [mix]
lemma qlY {m:ℕ→ Measure (Label K)} (G : ∀ i,Gauge (m i)) :
  qbb (fun i=>(m i).map (G i).apply):=by
 intro f hf c
 let a:=f (1,0,0)
 let b:=f (0,1,0)
 let d:=f (0,0,1)
 have hn:a≠0 ∨ b≠0 ∨ d≠0:=by
  by_contra! he
  apply hf
  apply LinearMap.ext
  intro z
  rw [qhn f z]
  unfold a b d at he
  simp [he.1,he.2.1,he.2.2]
 refine ⟨radius a b d,?_,(7:ℝ≥0∞)/8,?_,?_⟩
 ·unfold radius
  split_ifs with hd hb
  ·positivity
  ·positivity
  exact div_pos (norm_pos_iff.mpr (hn.resolve_right (not_or.mpr ⟨hb,hd⟩))) (by norm_num)
 ·rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
 filter_upwards with i
 have hm:MeasurableSet {z | ‖f z - c‖ < radius a b d}:=
  (isOpen_lt (f.continuous_of_finiteDimensional.sub continuous_const).norm
   continuous_const).measurableSet
 rw [Measure.map_apply (G i).cont.measurable hm]
 simpa only [a,b,d,qoj,preimage_ofPred_eq] using (G i).spread a b d c hn
def lower:Row K→ₗ[K] Row K where
 toFun r:=(G.v.2.2.1*r.1,G.w.2.2.1*r.1+G.w.2.2.2*r.2)
 map_add' _ _:=by ext1 <;> simp <;> ring
 map_smul' _ _:=by ext1 <;> simp <;> ring
lemma v_ne : G.v.2.2.1 ≠ 0 := G.second.2.2.1
lemma w_ne : G.w.2.2.2 ≠ 0 := G.last.2.2.1
theorem lower_injective : Function.Injective G.lower := by
  intro x y h
  have h₁ := mul_left_cancel₀ G.v_ne (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  change G.w.2.2.1 * x.1 + G.w.2.2.2 * x.2 = G.w.2.2.1 * y.1 + G.w.2.2.2 * y.2 at h₂
  change x.1 = y.1 at h₁
  rw [h₁] at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ G.w_ne (add_left_cancel h₂))
def shear:Row K:=(G.v.2.1,G.w.2.1)
def shift:Row K:=(G.v.1,G.w.1)
lemma qdr (z:Label K):(G.apply z).1=G.u.1+G.u.2.1*z.1:=by
 simp [apply,qn,G.u0]
lemma qds (z:Label K):(G.apply z).2 =
  G.shift+z.1 • G.shear+G.lower z.2:=by
 ext1 <;> simp [apply,qn,lower,shear,shift,G.v0] <;> ring
def lift (a:Line K):Line K:=
 (G.apply a.1,(G.u.2.1*a.2.1,a.2.1 • G.shear+G.lower a.2.2))
lemma vl:Continuous G.lift:=by
 have:=G.lower.continuous_of_finiteDimensional
 unfold lift apply qn
 fun_prop
lemma qhl (a:Line K) (t:K) :
  onLine (G.lift a) t=G.apply (onLine a t):=by
 apply Prod.ext
 ·rw [qdr]
  simp only [onLine,lift,Prod.fst_add,Prod.smul_fst,smul_eq_mul,qdr]
  ring
 rw [qds]
 simp only [onLine,lift,Prod.snd_add,Prod.smul_snd,qds,smul_add,map_add,map_smul,
  Prod.fst_add,Prod.smul_fst,add_smul,smul_assoc]
 abel
def act:Mat K→ₗ[K] Mat K where
 toFun z:=
  let u:=G.u.2.1⁻¹ • G.lower z.1
  (u,G.lower z.2+G.u.1 • u)
 map_add' x y:=by ext1 <;> simp [smul_add]; abel
 map_smul' t x:=by
  ext1 <;> simp [smul_add,smul_comm G.u.2.1⁻¹ t,smul_comm G.u.1 t]
theorem act_injective : Function.Injective G.act := by
  intro x y h
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change G.u.2.1⁻¹ • G.lower x.1 = G.u.2.1⁻¹ • G.lower y.1 at hu
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,hu] at hv
  exact Prod.ext (G.lower_injective (smul_right_injective _ (inv_ne_zero G.u_ne) hu))
    (G.lower_injective (add_right_cancel hv))
def equiv:Mat K ≃ₗ[K] Mat K:=LinearEquiv.ofBijective G.act
 ⟨G.act_injective,LinearMap.injective_iff_surjective.mp G.act_injective⟩
def delta:Mat K:=
 let x:= -(G.u.2.1⁻¹ • G.shear)
 (x,G.shift+G.u.1 • x)
lemma qgr {a:Line K} (ha:goodLine a):(decode (G.lift a)).1 =
  G.u.2.1⁻¹ • G.lower (decode a).1 - G.u.2.1⁻¹ • G.shear:=by
 simp only [decode,lift,neg_smul,smul_add,map_neg,map_smul,mul_inv,mul_smul,
  inv_smul_smul₀ (show a.2.1≠0 from ha),smul_neg]
 abel
lemma qnL {a:Line K} (ha:goodLine a) :
  decode (G.lift a)=G.equiv (decode a)+G.delta:=by
 refine Prod.ext ?_ ?_
 ·rw [G.qgr ha,sub_eq_add_neg]
  rfl
 change (G.apply a.1).2+(G.apply a.1).1 • (decode (G.lift a)).1 =
  G.lower (a.1.2+a.1.1 • (decode a).1) +
   G.u.1 • (G.u.2.1⁻¹ • G.lower (decode a).1)+(G.shift+G.u.1 • -(G.u.2.1⁻¹ • G.shear))
 rw [G.qgr ha,G.qds,G.qdr,add_smul,
  kP G.u.2.1,mul_smul,smul_sub,smul_sub,smul_inv_smul₀ G.u_ne,
  smul_inv_smul₀ G.u_ne,map_add,map_smul,smul_neg,smul_sub]
 abel
end Gauge
set_option maxHeartbeats 2000000 in
lemma ja.affine {m n:ℕ→ Measure (Mat K)}
  [∀ i,kU (m i)] {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
  (hs:ja m A B) (T:ℕ→ Mat K ≃ₗ[ℝ] Mat K) (d:ℕ→ Mat K)
  (he : ∀ i,n i=(m i).map (fun z=>T i z+d i)) :
  ja n (fun i=>(A i).comp (T i).symm.toLinearMap)
   (fun i=>(B i).comp (T i).symm.toLinearMap):=by
 let f:=fun i (z:Mat K)=>T i z+d i
 let shift:=fun (L:ℕ→ Mat K→ₗ[ℝ] Row K) i (x:Row K) =>
  x+L i ((T i).symm (d i))
 have hm (i):Measurable (f i):=
  ((T i).toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
 have hL (l:Mat K→ₗ[ℝ] Row K):=l.continuous_of_finiteDimensional.measurable
 have ha (L:ℕ→ Mat K→ₗ[ℝ] Row K) (i):Measurable (shift L i):=
  measurable_id.add measurable_const
 have hu (L:ℕ→ Mat K→ₗ[ℝ] Row K) (i) (x) :
   (L i).comp (T i).symm.toLinearMap (f i x)=shift L i (L i x):=by
  simp [f,shift]
 let U:=fun i=>(A i).comp (T i).symm.toLinearMap
 let V:=fun i=>(B i).comp (T i).symm.toLinearMap
 have h₁ (i):(n i).map ((U i).prod (V i)) =
   ((m i).map ((A i).prod (B i))).map (Prod.map (shift A i) (shift B i)):=by
  rw [he,Measure.map_map (U i |>.prod (V i)).continuous_of_finiteDimensional.measurable
   (hm i),Measure.map_map ((ha A i).prodMap (ha B i))
     ((A i).prod (B i)).continuous_of_finiteDimensional.measurable]
  congr 1
  exact funext fun x=>Prod.ext (hu A i x) (hu B i x)
 have h₂ (i):((n i).map (U i)).prod ((n i).map (V i)) =
   (((m i).map (A i)).prod ((m i).map (B i))).map (Prod.map (shift A i) (shift B i)):=by
  rw [he,Measure.map_map (hL _) (hm i),Measure.map_map (hL _) (hm i),
   ←Measure.map_prod_map _ _ (ha A i) (ha B i),Measure.map_map (ha A i) (hL _),
   Measure.map_map (ha B i) (hL _)]
  congr 2
  ·exact funext (hu A i)
  exact funext (hu B i)
 change ja n U V
 unfold ja
 simp only [h₁,h₂]
 exact Below.map hs (f:=fun i=>Prod.map (shift A i) (shift B i))
  (fun i=>(ha A i).prodMap (ha B i))
namespace Gauge
variable (G:Gauge P) (M:Measure (Line K × Row K))
def redraw:=M.map (Prod.map G.lift id)
lemma qid:(G.redraw M).fst=M.fst.map G.lift:=by
 rw [redraw,Measure.fst,Measure.fst,Measure.map_map measurable_fst
  (G.vl.measurable.prodMap measurable_id),Measure.map_map G.vl.measurable
  measurable_fst]
 rfl
lemma qpI:(G.redraw M).map evaluate =
  (M.map evaluate).map (Prod.map G.apply G.apply):=by
 rw [redraw,Measure.map_map vj.measurable
  (G.vl.measurable.prodMap measurable_id),
  Measure.map_map (G.cont.measurable.prodMap G.cont.measurable) vj.measurable]
 congr 1
 ext1 z
 exact Prod.ext (G.qhl _ _) (G.qhl _ _)
lemma qpH (h : ∀ᵐ a ∂M.fst,goodLine a) :
  (G.redraw M).fst.map decode =
   (M.fst.map decode).map (fun z=>G.equiv z+G.delta):=by
 rw [G.qid,Measure.map_map vi G.vl.measurable,
  Measure.map_map (show Measurable (fun z=>G.equiv z+G.delta) from
   (G.equiv.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable)
   vi]
 exact Measure.map_congr (h.mono fun _ ha=>G.qnL ha)
end Gauge
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {ν:Measure (Row K)} {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
structure qbd (M:ℕ→ Measure (Line K × Row K)) (m:ℕ→ Measure (Label K))
  (ν:Measure (Row K)):Prop where
 prob : ∀ i,kU (M i)
 label : ∀ i,kU (m i)
 slope:kU ν
 ac:ν ≪ volume
 valid : ∀ i, ∀ᵐ a ∂(M i).fst,goodLine a
 thin : ∀ i,Thin (m i)
 limit : ∀ G : ∀ i,Gauge (m i),qdm (fun i=>(G i).redraw (M i)) ν
 joint:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))
lemma qbd.coupled (h:qbd M m ν) (G : ∀ i,Gauge (m i)) :
  vS (fun i=>(G i).redraw (M i)) (fun i=>(m i).map (G i).apply) ν:=by
 have:=h.label
 refine ⟨fun i=>jw (h.prob i) ((G i).vl.measurable.prodMap measurable_id),
  fun i=>jw (h.label i) (G i).cont.measurable,h.slope,h.ac,h.limit G,
  Eventually.of_forall fun i=>(G i).anchored,?_⟩
 simp only [Gauge.qpI,Measure.map_prod_map _ _ (G _).cont.measurable
  (G _).cont.measurable]
 exact h.joint.map (fun i=>(G i).cont.measurable.prodMap (G i).cont.measurable)
lemma qbd.vk {c:ℝ≥0∞} (hc:qe c)
  (h:qbd M m (qW K c))
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i))
  (hs:ja (fun i=>(M i).fst.map decode) A B):False:=by
 have:=h.label
 have:=h.prob
 let G:=fun i=>(h.thin i).gauge.some
 let T:=fun i=>(G i).equiv.restrictScalars ℝ
 have hp : ∀ i,kU ((M i).fst.map decode):=
  fun i=>jw (by infer_instance) vi
 have ht:=hs.affine (n:=fun i=>((G i).redraw (M i)).fst.map decode)
  T (fun i=>(G i).delta) (fun i=>(G i).qpH _ (h.valid i))
 exact (h.coupled G).vk hc (Gauge.qlY G)
  (U:=fun i=>(A i).comp (T i).symm.toLinearMap)
  (V:=fun i=>(B i).comp (T i).symm.toLinearMap)
  (fun i=>(ha i).comp (T i).symm.surjective)
  (fun i=>(hb i).comp (T i).symm.surjective) ht
end qa.qc
end
section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] (p:Law Ω) {m:Ω→ Measure X} {ν:Measure Y}
def mix (p:Law Ω) (m:Ω→ Measure X):Measure X:=
 ∑ x∈p.space,kV (p.wt x) • m x
lemma jP (m:Ω→ Measure X) (s:Set X) :
  p.mix m s = ∑ x∈p.space,kV (p.wt x)*m x s:=by
 simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
lemma qbv (h : ∀ x∈p.space,kU (m x)) :
  kU (p.mix m):=by
 constructor
 rw [jP]
 have he : ∀ x∈p.space,kV (p.wt x)*m x Set.univ =
   kV (p.wt x):=by
  intro x hx
  have:=h x hx
  rw [measure_univ,mul_one]
 rw [Finset.sum_congr rfl he,←ENNReal.ofReal_sum_of_nonneg (fun x hx=>(p.pos x hx).le),
  p.total,ENNReal.ofReal_one]
lemma vH (m:Ω→ Measure X) {f:X→ Y} (hf:Measurable f) :
  (p.mix m).map f=p.mix (fun x=>(m x).map f):=by
 ext s hs
 simp only [Measure.map_apply hf hs,jP]
lemma qei (m:Ω→ Measure X) (f:X→ℝ≥0∞) :
  ∫⁻ a,f a ∂p.mix m = ∑ x∈p.space,
   kV (p.wt x) * ∫⁻ a,f a ∂m x:=by
 simp only [mix,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]
lemma qeh (m:Ω→ Measure X) (f:X→ℝ)
  (hf : ∀ x∈p.space,Integrable f (m x)) :
  ∫ a,f a ∂p.mix m=p.avg (fun x=> ∫ a,f a ∂m x):=by
 rw [mix,integral_finsetSum_measure,avg]
 ·apply Finset.sum_congr rfl
  intro x hx
  rw [integral_smul_measure,ENNReal.toReal_ofReal (p.pos x hx).le,smul_eq_mul]
 exact fun x hx=>(hf x hx).smul_measure ENNReal.ofReal_ne_top
lemma qhv (m:Ω→ Measure X) (ν:Measure Y) [SFinite ν] :
  (p.mix m).prod ν=p.mix (fun x=>(m x).prod ν):=by
 ext s hs
 rw [Measure.prod_apply hs,qei,jP]
 exact Finset.sum_congr rfl fun _ _=>by rw [Measure.prod_apply hs]
lemma qpc (m:Ω→ Measure X) (ν:Measure Y) [SFinite ν] [∀ x,kU (m x)] :
  ν.prod (p.mix m)=p.mix (fun x=>ν.prod (m x)):=by
 have:=p.qbv (m:=m) (fun _ _=>inferInstance)
 ext s hs
 rw [Measure.prod_apply_symm hs,qei,jP]
 exact Finset.sum_congr rfl fun _ _=>by rw [Measure.prod_apply_symm hs]
lemma qcu {m n:Ω→ Measure X} (he : ∀ x∈p.space,m x=n x) :
  p.mix m=p.mix n:=
 Finset.sum_congr rfl fun x hx=>by rw [he _ hx]
lemma qfK {s:X→ Prop} (h : ∀ x∈p.space, ∀ᵐ a ∂m x,s a) :
  ∀ᵐ a ∂p.mix m,s a:=by
 rw [ae_iff,jP]
 exact Finset.sum_eq_zero fun x hx=>by rw [ae_iff.mp (h x hx),mul_zero]
lemma qhu (m:Ω→ Measure X) (n:Ω→ Measure Y)
  (h : ∀ x∈p.space,kU (n x)) :
  (p.mix fun x=>(m x).prod (n x)).fst=p.mix m:=by
 rw [Measure.fst,vH _ _ measurable_fst]
 apply qcu
 intro x hx
 have:=h x hx
 exact Measure.fst_prod
lemma qol (m:Ω→ Measure X) (n:Ω→ Measure Y)
  (hm : ∀ x∈p.space,kU (m x))
  (h : ∀ x∈p.space,kU (n x)) {Z:Type*} [MeasurableSpace Z]
  {f:X→ Z} (hf:Measurable f) :
  (p.mix fun x=>(m x).prod (n x)).map (Prod.map f id) =
   p.mix (fun x=>((m x).map f).prod (n x)):=by
 rw [vH _ _ (hf.prodMap measurable_id)]
 apply qcu
 intro x hx
 have:=h x hx
 have:=hm x hx
 rw [←Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
end qa.Law
namespace qa.Law
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e f: ∀ i,Ω i→ℝ}
lemma qki {X:Type*} (p:Law X) (f:X→ℝ) :
  |p.avg f| ≤ p.avg (fun x=> |f x|):=by
 refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
 exact fun x hx=>by rw [abs_mul,abs_of_pos (p.pos x hx)]
structure jJ (p : ∀ i,Law (Ω i)) (e : ∀ i,Ω i→ℝ):Prop where
 nonneg : ∀ i, ∀ x∈(p i).space,0≤ e i x
 small:Tendsto (fun i=>(p i).avg (e i)) atTop (𝓝 0)
lemma jJ.comp (h:jJ p e) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop) :
  jJ (fun i=>p (φ i)) (fun i=>e (φ i)):=
 ⟨fun i=>h.nonneg (φ i),h.small.comp hφ⟩
lemma jJ.uniform (h:jJ p e)
  (hf : ∀ (φ:ℕ→ℕ),Tendsto φ atTop atTop →
   ∀ x : ∀ i,Ω (φ i),(∀ i,x i∈(p (φ i)).space) →
   Tendsto (fun i=>e (φ i) (x i)) atTop (𝓝 0) →
   Tendsto (fun i=>f (φ i) (x i)) atTop (𝓝 0))
  {ε:ℝ} (hε:0 < ε) :
  ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ x∈(p i).space,e i x < δ → |f i x| < ε:=by
 simp only [eventually_atTop]
 by_contra! hc
 choose φ hφ x hx he hh using fun j:ℕ =>
  hc (1/((j:ℝ)+1)) (by positivity) j
 have ht:=tendsto_atTop_mono hφ tendsto_id
 have h0:=tendsto_of_tendsto_of_tendsto_of_le_of_le
  tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  (fun i=>h.nonneg _ _ (hx i)) (fun i=>(he i).le)
 obtain ⟨i,hi⟩:=(Metric.tendsto_nhds.mp (hf φ ht x hx h0) _ hε).exists
 simp only [Real.dist_eq,sub_zero] at hi
 exact (hh i).not_gt hi
set_option maxHeartbeats 2000000 in
lemma jJ.test (h:jJ p e) {B:ℝ} (hb:0≤ B)
  (hB : ∀ i, ∀ x∈(p i).space, |f i x| ≤ B)
  (hf : ∀ (φ:ℕ→ℕ),Tendsto φ atTop atTop →
   ∀ x : ∀ i,Ω (φ i),(∀ i,x i∈(p (φ i)).space) →
   Tendsto (fun i=>e (φ i) (x i)) atTop (𝓝 0) →
   Tendsto (fun i=>f (φ i) (x i)) atTop (𝓝 0)) :
  Tendsto (fun i=>(p i).avg (f i)) atTop (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun ε hε=> ?_
 obtain ⟨δ,hδ,hd⟩:=h.uniform hf (half_pos hε)
 have ht:Tendsto (fun i=>B/δ*(p i).avg (e i)) atTop (𝓝 0):=by
  simpa using h.small.const_mul (B/δ)
 filter_upwards [hd,ht.eventually_lt_const (half_pos hε)] with i hi hi'
 rw [Real.dist_eq,sub_zero]
 apply lt_of_le_of_lt (qki _ _)
 have ha:(p i).avg (fun x=> |f i x|) ≤
   (p i).avg (fun x=>ε/2+B/δ*e i x):=by
  apply jK
  intro x hx
  by_cases he:e i x < δ
  ·exact (hi x hx he).le.trans (le_add_of_nonneg_right
     (kE (kT hb hδ.le) (h.nonneg i x hx)))
  apply (hB i x hx).trans (le_add_of_nonneg_of_le (half_pos hε).le _)
  exact (div_mul_cancel₀ B hδ.ne').symm.le.trans
   (ka (le_of_not_gt he) (kT hb hδ.le))
 rw [qQ,qw,vg] at ha
 exact ha.trans_lt (by linarith)
end qa.Law
namespace qa.Law
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e f: ∀ i,Ω i→ℝ}
open qa.qc
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] {m: ∀ i,Ω i→ Measure X} {g: ∀ i,Ω i→ Measure Y} {μ:Measure X} {ν:Measure Y}
def vw (p : ∀ i,Law (Ω i)) (e : ∀ i,Ω i→ℝ)
  (g : ∀ i,Ω i→ Measure Y) (ν:Measure Y):Prop:=
 ∀ (φ:ℕ→ℕ),Tendsto φ atTop atTop →
  ∀ x : ∀ i,Ω (φ i),(∀ i,x i∈(p (φ i)).space) →
  Tendsto (fun i=>e (φ i) (x i)) atTop (𝓝 0) →
  Weak atTop (fun i=>g (φ i) (x i)) ν
omit [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] in
lemma vw.comp (h:vw p e g ν) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop) :
  vw (fun i=>p (φ i)) (fun i=>e (φ i)) (fun i=>g (φ i)) ν:=
 fun ψ hψ x hx he=>h (φ ∘ ψ) (hφ.comp hψ) x hx he
set_option maxHeartbeats 2000000 in
lemma vw.joint [kU ν] (h:vw p e g ν) (he:jJ p e)
  (hg : ∀ i, ∀ x∈(p i).space,kU (g i x))
  (hm : ∀ i, ∀ x∈(p i).space,kU (m i x))
  {s:Set X} (hs:IsCompact s) (hx : ∀ i, ∀ x∈(p i).space, ∀ᵐ z ∂m i x,z∈s)
  (hw:Weak atTop (fun i=>(p i).mix (m i)) μ) :
  Weak atTop (fun i=>(p i).mix (fun x=>(m i x).prod (g i x))) (μ.prod ν):=by
 have:=hw.limit
 refine ⟨fun i=>(p i).qbv ?_,inferInstance,?_⟩
 ·intro x h'
  have:=hg i x h'
  have:=hm i x h'
  exact inferInstanceAs (kU ((m i x).prod (g i x)))
 apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
 intro f
 let D:=fun i x =>
  (∫ z,f z ∂(m i x).prod (g i x)) - ∫ z,f z ∂(m i x).prod ν
 have hu : ∀ i, ∀ x∈(p i).space, |D i x| ≤ ‖f‖+‖f‖:=by
  intro i x h'
  have:=hg i x h'
  have:=hm i x h'
  rw [←ky]
  exact (norm_sub_le _ _).trans (kr (f.norm_integral_le_norm _)
   (f.norm_integral_le_norm _))
 have hν:Weak (atTop:Filter ℕ) (fun _=>ν) ν:=
  ⟨fun _=>inferInstance,inferInstance,tendsto_const_nhds⟩
 have hD:Tendsto (fun i=>(p i).avg (D i)) atTop (𝓝 0):=by
  refine he.test (by positivity) hu ?_
  intro φ hφ x hh he'
  have h':=h φ hφ x hh he'
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨ξ,θ,hθ,hξ⟩:=qfd
   (m:=fun i=> m (φ (ψ i)) (x (ψ i))) (fun i=>hm _ _ (hh _)) hs
   (fun i=>hx _ _ (hh _))
  refine ⟨θ,?_⟩
  have ht:=(hξ.prod (h'.comp (hψ.comp hθ.tendsto_atTop))).test f
  have ht':=(hξ.prod hν).test f
  rw [←sub_self (∫ z,f z ∂ξ.prod ν)]
  exact ht.sub ht'
 have ht:=hD.add ((hw.prod hν).test f)
 rw [zero_add] at ht
 refine ht.congr (fun i=> ?_)
 change (p i).avg (D i)+(∫ z,f z ∂((p i).mix (m i)).prod ν) =
  ∫ z,f z ∂(p i).mix (fun x=>(m i x).prod (g i x))
 rw [qhv,qeh,qeh]
 ·unfold D
  rw [qR,sub_add_cancel]
 ·intro x h'
  have:=hm i x h'
  have:=hg i x h'
  exact f.integrable _
 intro x h'
 have:=hm i x h'
 exact f.integrable _
end qa.Law
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e: ∀ i,Ω i→ℝ} {m: ∀ i,Ω i→ Measure (Line K)} {g: ∀ i,Ω i→ Measure (Row K)} {ν:Measure (Row K)} {P:ℕ→ Measure (Label K)}
def jG {X:Type*} (p:Law X) (m:X→ Measure (Line K)) (g:X→ Measure (Row K)):=
 p.mix (fun x=>(m x).prod (g x))
lemma qet:Measurable (pack:Line K→ jk K):=
 (show Continuous (pack:Line K→ jk K) from qcy).measurable
lemma qpG {X:Type*} (q:Law X) (M:X→ Measure (Line K)) (G:X→ Measure (Row K))
  (hm : ∀ x∈q.space,kU (M x))
  (hg : ∀ x∈q.space,kU (G x))
  {r:Measure (Label K)} (T:Gauge r) :
  (T.redraw (jG q M G)).map record =
   q.mix (fun x=>((M x).map (pack ∘ T.lift)).prod (G x)):=by
 unfold Gauge.redraw jG
 rw [Measure.map_map qeD.measurable (T.vl.measurable.prodMap measurable_id)]
 exact q.qol M G hm hg (qet.comp T.vl.measurable)
lemma qqP [kU ν] (h:Law.vw p e g ν)
  (he:Law.jJ p e)
  (hm : ∀ i, ∀ x∈(p i).space,kU (m i x))
  (hg : ∀ i, ∀ x∈(p i).space,kU (g i x))
  (G : ∀ i,Gauge (P i)) :
  qdm (fun i=>(G i).redraw (jG (p i) (m i) (g i))) ν:=by
 intro φ hφ μ hw
 have hf (i):Measurable (pack ∘ (G i).lift):=
  qet.comp (G i).vl.measurable
 let u : ∀ i,Ω i→ Measure (jk K):=fun i x=>(m i x).map (pack ∘ (G i).lift)
 have hq (i):((G i).redraw (jG (p i) (m i) (g i))).fst.map pack =
   (p i).mix (u i):=by
  rw [Gauge.qid,jG,Law.qhu _ _ _ (hg i),
   Measure.map_map qet (G i).vl.measurable]
  exact (p i).vH _ (hf i)
 simp only [hq] at hw
 simp only [qpG _ _ _ (hm _) (hg _)]
 have hp : ∀ i, ∀ x∈(p i).space,kU (u i x):=
  fun i x hx=>jw (hm i x hx) (hf i)
 have hs (i) (x) : ∀ᵐ z ∂u i x,z∈shell (Line K):=
  (ae_map_iff (hf i).aemeasurable (show IsClosed (shell (Line K)) from qcE).measurableSet).mpr
   (Eventually.of_forall fun _=>qhI _)
 exact (h.comp hφ.tendsto_atTop).joint (he.comp hφ.tendsto_atTop)
  (fun i=>hg (φ i)) (fun i=>hp (φ i)) qir (fun i x _=>hs (φ i) x) hw
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
def vr (m:Measure (Label K)):=
 ∀ s:Set (Label K),MeasurableSet s →
  (∀ t:K, ∀ᵐ b ∂volume,(t,b) ∉ s)→ m s=0
def vB (K:Type):={z:Label K × Label K | z.1.1≠z.2.1}
lemma qgt:MeasurableSet (vB K):=
 (isOpen_ne_fun continuous_fst.fst continuous_snd.fst).measurableSet
lemma qqH {a:Coeff K} (ha:a.2.2≠0) (t:K) :
  ∀ᵐ b ∂volume,qn a (t,b)≠0:=by
 by_cases h:a.2.2.2=0
 ·have hn:a.2.2.1≠0:=fun e=>ha (Prod.ext e h)
  have hs:=qjP (fun x=>a.1+a.2.1*t+a.2.2.1*x)
   (fun _ _ he=> mul_left_cancel₀ hn (add_left_cancel he))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with x hx
  simpa [qn,h] using hx
 apply (Measure.ae_prod_iff_ae_ae ?_).mpr
 ·filter_upwards with x
  exact qjP (fun y=>qn a (t,(x,y)))
   (fun _ _ he=> mul_left_cancel₀ h (add_left_cancel he))
 exact (isOpen_ne_fun (by unfold qn; fun_prop) continuous_const).measurableSet
variable {m:Measure (Label K)} [kU m]
lemma qrg (hd:(1:ℝ≥0∞)/2≤ m.prod m (vB K)) (c:K) :
  m {z | z.1=c} < (7:ℝ≥0∞)/8:=by
 let s:= {z:Label K | z.1=c}
 have hm:MeasurableSet s:=measurableSet_eq_fun measurable_fst measurable_const
 have h:vB K⊆sᶜ ×ˢ univ ∪ univ ×ˢ sᶜ:=by
  intro z hz
  by_cases he:z.1.1=c
  ·exact Or.inr ⟨mem_univ _,fun he'=>hz (he.trans (Eq.symm he'))⟩
  exact Or.inl ⟨he,mem_univ _⟩
 have hi:=(measureReal_mono (μ:=m.prod m) h).trans (measureReal_union_le _ _)
 rw [measureReal_prod_prod,measureReal_prod_prod,probReal_compl_eq_one_sub hm] at hi
 have hu:m.real univ=1:=by simp [Measure.real]
 rw [hu] at hi
 have hl:=ENNReal.toReal_mono (measure_ne_top _ _) hd
 rw [←ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)]
 norm_num [ENNReal.toReal_div] at hl ⊢
 change 1/2≤(m.prod m).real (vB K) at hl
 change m.real s < 7/8
 linarith
lemma vr.thin (h:vr m) (hd:(1:ℝ≥0∞)/2≤ m.prod m (vB K)) :
  Thin m:=by
 intro a ha
 by_cases he:a.2.2=0
 ·by_cases hf:a.2.1=0
  ·have hn:a.1≠0:=fun e=>ha (Prod.ext e (Prod.ext hf he))
   simp [qn,he,hf,hn]
  apply lt_of_le_of_lt _ (qrg hd (-a.1/a.2.1))
  apply measure_mono
  intro z hz
  simp only [mem_ofPred_eq,qn,he,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] at hz
  exact (eq_div_iff hf).mpr (by linear_combination hz)
 rw [h _ (measurableSet_eq_fun (by unfold qn;fun_prop) measurable_const)
  (fun t=>qqH he t)]
 norm_num
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e: ∀ i,Ω i→ℝ} {m: ∀ i,Ω i→ Measure (Line K)} {g: ∀ i,Ω i→ Measure (Row K)} {P:ℕ→ Measure (Label K)}
lemma qgH {X:Type*} {q:Law X} {M:X→ Measure (Line K)}
  {G:X→ Measure (Row K)}
  (hm : ∀ x∈q.space,kU (M x))
  (hg : ∀ x∈q.space,kU (G x)) :
  kU (jG q M G):=by
 apply Law.qbv
 intro x hx
 have:=hm x hx
 have:=hg x hx
 infer_instance
lemma qmz {X:Type*} {q:Law X} {M:X→ Measure (Line K)}
  {G:X→ Measure (Row K)}
  (hm : ∀ x∈q.space,kU (M x))
  (hg : ∀ x∈q.space,kU (G x))
  (hv : ∀ x∈q.space, ∀ᵐ a ∂M x,goodLine a)
  (hd : ∀ x∈q.space, ∀ᵐ z ∂G x,z.1≠z.2) :
  (jG q M G).map evaluate (vB K)=1:=by
 have:=qgH hm hg
 rw [Measure.map_apply vj.measurable qgt,
  ←measure_univ (μ:=jG q M G)]
 apply measure_congr
 apply q.qfK
 intro x hx
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hv x hx),
  Measure.quasiMeasurePreserving_snd.ae (hd x hx)] with z ha ht
 have hne:z∈evaluate ⁻¹' vB K:=by
  intro e
  change z.1.1.1+z.2.1*z.1.2.1=z.1.1.1+z.2.2*z.1.2.1 at e
  exact ht (mul_right_cancel₀ ha (add_left_cancel e))
 exact propext (iff_of_true hne (mem_univ z))
lemma Below.qky {M:ℕ→ Measure (Label K × Label K)}
  (h:Below atTop M (fun i=>(P i).prod (P i)))
  (hp : ∀ i,kU (P i)) (hd : ∀ i,vr (P i))
  (hm : ∀ i,M i (vB K)=1) : ∀ᶠ i in atTop,Thin (P i):=by
 obtain ⟨e,he,hh⟩:=h
 have ht:Tendsto (fun i=>(1:ℝ≥0∞)/2+e i) atTop (𝓝 ((1:ℝ≥0∞)/2)):=by
  simpa using he.const_add ((1:ℝ≥0∞)/2)
 have hs:(1:ℝ≥0∞)/2 < 1:=by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num
 filter_upwards [hh,ht.eventually_lt_const hs] with i hi hi'
 apply (hd i).thin
 have hle:=hi _ qgt
 rw [hm i] at hle
 by_contra! hf
 exact hi'.not_ge (hle.trans (add_le_add_left hf.le _))
set_option maxHeartbeats 2000000 in
lemma qmG {c:ℝ≥0∞} (hc:qe c) [kU (qW K c)]
  (h:Law.vw p e g (qW K c)) (he:Law.jJ p e)
  (hm : ∀ i, ∀ x∈(p i).space,kU (m i x))
  (hg : ∀ i, ∀ x∈(p i).space,kU (g i x))
  (hv : ∀ i, ∀ x∈(p i).space, ∀ᵐ a ∂m i x,goodLine a)
  (hd : ∀ i, ∀ x∈(p i).space, ∀ᵐ z ∂g i x,z.1≠z.2)
  (hp : ∀ i,kU (P i)) (hf : ∀ i,vr (P i))
  (hj:Below atTop (fun i=>(jG (p i) (m i) (g i)).map evaluate)
   (fun i=>(P i).prod (P i)))
  {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i))
  (hs:ja (fun i=>((p i).mix (m i)).map decode) A B):False:=by
 obtain ⟨N,hN⟩:=eventually_atTop.mp (hj.qky hp hf
  (fun i=>qmz (hm i) (hg i) (hv i) (hd i)))
 let φ:=fun i:ℕ=>i+N
 have hφ:StrictMono φ:=fun i j hij=>Nat.add_lt_add_right hij N
 have ht:=hφ.tendsto_atTop
 let M:=fun i=>jG (p i) (m i) (g i)
 have hM (i):(M i).fst=(p i).mix (m i):=
  (p i).qhu _ _ (hg i)
 have hx:qbd (M ∘ φ) (P ∘ φ) (qW K c):=by
  refine ⟨fun i=>qgH (hm _) (hg _),fun _=>hp _,inferInstance,
   withDensity_absolutelyContinuous _ _,?_,fun i=>hN _ (Nat.le_add_left _ _),
   qqP (h.comp ht) (he.comp ht) (fun i=>hm (φ i)) (fun i=>hg (φ i)),
   hj.comp ht⟩
  intro i
  rw [Function.comp_apply,hM]
  exact (p _).qfK (hv _)
 have hs':ja (fun i=>((M ∘ φ) i).fst.map decode) (A ∘ φ) (B ∘ φ):=by
  simp only [Function.comp_apply,hM]
  exact hs.comp hφ
 exact hx.vk hc (fun i=>ha (φ i)) (fun i=>hb (φ i)) hs'
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
def rowSq (x:Row K):=‖x.1‖^2 + ‖x.2‖^2
lemma qK (x:Row K):0≤ rowSq x:=by unfold rowSq; positivity
lemma qbz:Continuous (rowSq (K:=K)):=by unfold rowSq; fun_prop
lemma jA (K:Type) [RCLike K]:dim K=1 ∨ dim K=2:=by
 have hp:0 < dim K:=Module.finrank_pos
 have hb:dim K≤2:=RCLike.finrank_le_two _
 omega
lemma qbA (x:Row K) (r:ℝ):rowSq (r • x)=r^2*rowSq x:=by
 simp only [rowSq,Prod.smul_fst,Prod.smul_snd,norm_smul,mul_pow,ky,sq_abs,mul_add]
def rowUnit (K:Type) [RCLike K]:=
 volume {x:Row K | rowSq x < 1}
lemma qpW (K:Type) [RCLike K]:qe (rowUnit K):=by
 constructor
 ·exact (isOpen_lt qbz continuous_const).measure_pos _ ⟨0,by simp [rowSq]⟩
 refine lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0:Row K) 1) < ∞ from
  measure_closedBall_lt_top)
 intro x hx
 simp only [rowSq,mem_ofPred_eq] at hx
 simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
 constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]
lemma qpU {a:ℝ} (ha:0 < a) :
  volume {x:Row K | rowSq x < a} =
   kV (a^dim K)*rowUnit K:=by
 let r:=Real.sqrt a
 have hr:0 < r:=Real.sqrt_pos.mpr ha
 have e:r^2=a:=Real.sq_sqrt ha.le
 have he : {x:Row K | rowSq x < a} =
   (fun x=>r⁻¹ • x) ⁻¹' {x:Row K | rowSq x < 1}:=by
  ext x
  simp only [mem_ofPred_eq,mem_preimage,qbA,inv_pow,e,inv_mul_lt_iff₀ ha,mul_one]
 rw [he,Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'),inv_pow,inv_inv,
  abs_of_pos (pow_pos hr _),Module.finrank_prod,←two_mul,pow_mul,e]
 rfl
def qN (K:Type) [RCLike K] (s:ℝ):=
 ∫⁻ x:Row K,kV ((1+rowSq x)^(-s))
set_option maxHeartbeats 2000000 in
lemma qpr (K:Type) [RCLike K] {s:ℝ} (hs:0 < s) :
  qN K s=(∫⁻ t:ℝ in Ioi 1,kV ((s*t^(-s-1)) *
   (t-1)^(dim K)))*rowUnit K:=by
 let f:=fun (x:Row K) (t:ℝ)=>if 1+rowSq x < t then
  kV (s*t^(-s-1)) else 0
 have hm:Measurable (Function.uncurry f):=by
  apply Measurable.ite (measurableSet_lt
   (measurable_const.add (qbz.measurable.comp measurable_fst)) measurable_snd)
   _ measurable_const
  fun_prop
 have he (x:Row K):kV ((1+rowSq x)^(-s)) = ∫⁻ t:ℝ in Ioi 1,f x t:=by
  have hq:=qK x
  have hh:Ioi (1+rowSq x)⊆Ioi 1:=Ioi_subset_Ioi (by linarith)
  rw [←qtc hs (by linarith:0 < 1+rowSq x)]
  change _ = ∫⁻ t in Ioi 1,(Ioi (1+rowSq x)).indicator
   (fun t=>kV (s*t^(-s-1))) t
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
   inter_eq_left.mpr hh]
 unfold qN
 simp only [he]
 rw [lintegral_lintegral_swap hm.aemeasurable,←lintegral_mul_const _
  (show Measurable (fun t:ℝ=>kV (s*t^(-s-1)*(t-1)^dim K)) by fun_prop)]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':1 < t:=ht
 have h0:0 < t:=by linarith
 let U:= {x:Row K | rowSq x < t-1}
 have hU:MeasurableSet U:=(isOpen_lt qbz continuous_const).measurableSet
 have hf (x:Row K):f x t=U.indicator (fun _=>kV (s*t^(-s-1))) x:=by
  simp only [f,U,indicator,mem_ofPred_eq,lt_sub_iff_add_lt,add_comm (rowSq x)]
 simp only [hf,lintegral_indicator_const hU]
 unfold U
 rw [qpU (by linarith:0 < t-1),←ks,←ENNReal.ofReal_mul (by positivity)]
abbrev beta (K:Type) [RCLike K]:ℝ:=dim K
lemma qfU (K:Type) [RCLike K]:beta K=1 ∨ beta K=2:=by
 rcases jA K with h | h <;> simp [beta,h]
lemma jc (K:Type) [RCLike K]:0 < beta K:=by
 rcases qfU K with h | h <;> rw [h] <;> norm_num
lemma qez (K:Type) [RCLike K] {s:ℝ} (hs:beta K < s) :
  qN K s =
   kV (if dim K=1 then 1/(s-1) else 2/((s-1)*(s-2)))*rowUnit K:=by
 rw [qpr K ((jc K).trans hs)]
 unfold beta at hs
 rcases jA K with h | h
 ·rw [h,Nat.cast_one] at hs
  rw [h,oneLayer hs,if_pos rfl]
 rw [h,Nat.cast_ofNat] at hs
 rw [h,twoLayer hs,if_neg (by decide)]
lemma qhZ (K:Type) [RCLike K] {s:ℝ} (hs:beta K < s) :
  qe (qN K s):=by
 rw [qez K hs]
 refine qe.mul ⟨ENNReal.ofReal_pos.mpr ?_,ENNReal.ofReal_lt_top⟩ (qpW K)
 unfold beta at hs
 rcases jA K with h | h
 ·rw [h,Nat.cast_one] at hs
  rw [if_pos h]
  exact div_pos zero_lt_one (sub_pos.mpr hs)
 rw [h,Nat.cast_ofNat] at hs
 rw [if_neg (by omega)]
 exact div_pos (by norm_num) (kF (by linarith) (sub_pos.mpr hs))
lemma qpt (K:Type) [RCLike K] :
  qN K (3*beta K/2) =
  kV (beta K+1)*qN K (2*beta K):=by
 have hp:=jc K
 rw [qez K (by linarith),qez K (by linarith:beta K < 2*beta K),
  ←ks,←ENNReal.ofReal_mul (by positivity:0≤ beta K+1)]
 unfold beta
 rcases jA K with h | h <;> norm_num [h]
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
section Pair
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace K E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [SFinite (volume:Measure E)] [(volume:Measure E).IsAddLeftInvariant]
def block (a b c d:K) (z:E × E):=(a • z.1+b • z.2,c • z.1+d • z.2)
variable {n:ℕ} (hscale: ∀ r:K,r≠0→ MeasurePreserving (fun x:E=>r • x) (kV (‖r‖^n) • volume) volume)
include hscale
lemma qfY {a b c d:K} (ha:a≠0) (hd : ‖a*d-b*c‖ = 1) :
  MeasurePreserving (block (E:=E) a b c d) volume volume:=by
 let r:=(a*d-b*c)/a
 have he:a*r=a*d-b*c:=mul_div_cancel₀ _ ha
 have hr:r≠0:=by
  intro h
  rw [←he,h,mul_zero,norm_zero] at hd
  exact zero_ne_one hd
 have h:=(hscale a ha).prod (hscale r hr)
 rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,←ENNReal.ofReal_mul
  (by positivity),←mul_pow,←norm_mul] at h
 rw [he,hd,one_pow,ENNReal.ofReal_one,one_smul] at h
 have heq:block (E:=E) a b c d=(fun z=>(z.1,(c/a) • z.1+z.2)) ∘
   (fun z=>(a • z.1,r • z.2)) ∘ (fun z:E × E=>(z.1+(b/a) • z.2,z.2)):=by
  ext1 z
  simp only [Function.comp_apply,block,smul_add,smul_smul,mul_div_cancel₀ _ ha,
   div_mul_cancel₀ _ ha]
  refine Prod.ext rfl ?_
  rw [add_assoc,←add_smul,show c/a*b+r=d by unfold r; field_simp;ring]
 rw [heq]
 exact (qss _).comp (h.comp (shearTop _))
lemma qdz {a b c d:K} (hd : ‖a*d-b*c‖ = 1) :
  MeasurePreserving (block (E:=E) a b c d) volume volume:=by
 by_cases ha:a=0
 ·have hb:b≠0:=by intro h; simp [ha,h] at hd
  have he : ‖b*c-a*d‖ = 1:=by rw [norm_sub_rev,hd]
  have hh:=(qfY hscale hb he).comp Measure.measurePreserving_swap
  simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,block,add_comm] at hh
  exact hh
 exact qfY hscale ha hd
end Pair
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def gram (z:Mat K):=1+rowSq z.1+rowSq z.2 + ‖area z.1 z.2‖^2
lemma qgT:Continuous (gram (K:=K)):=by
 unfold gram rowSq
 simp only [area_apply]
 fun_prop
lemma vZ (z:Mat K):0 < gram z:=
 add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
  (qK _)) (qK _)) (sq_nonneg _)
def ju (u:Row K) (z:Mat K):=u.1 • z.2 - u.2 • z.1
def turn (u:Row K):=block (E:=K) (conj u.1) (conj u.2) (-u.2) u.1
def turnMat (u:Row K):=block (E:=Row K) (conj u.1) (conj u.2) (-u.2) u.1
lemma qiT (u x:Row K):(turn u x).2=area u x:=by
 simp [turn,block,area,sub_eq_neg_add]
lemma qiR (u:Row K) (z:Mat K):(turnMat u z).2=ju u z:=by
 simp [turnMat,block,ju,sub_eq_neg_add]
lemma qeZ (u:Row K) :
  conj u.1*u.1 - conj u.2*(-u.2)=(rowSq u:K):=by
 simp [rowSq,RCLike.conj_mul]
lemma qrt {u:Row K} (hu:rowSq u=1) :
  MeasurePreserving (turn u) volume volume:=by
 apply qdz (n:=dim K) (fun r hr=>qbw r hr)
 rw [qeZ,hu,RCLike.ofReal_one,norm_one]
lemma qeY {u:Row K} (hu:rowSq u=1) :
  MeasurePreserving (turnMat u) volume volume:=by
 apply qdz (n:=2*dim K) qcD
 rw [qeZ,hu,RCLike.ofReal_one,norm_one]
lemma qcQ (u x:Row K):rowSq (turn u x)=rowSq u*rowSq x:=by
 apply RCLike.ofReal_injective (K:=K)
 simp only [rowSq,turn,block,smul_eq_mul,
  RCLike.ofReal_pow,←RCLike.mul_conj,map_add,map_mul,map_neg,starRingEnd_self_apply]
 ring
lemma qrs (u:Row K) (z:Mat K) :
  area (turnMat u z).1 (turnMat u z).2=(rowSq u:K)*area z.1 z.2:=by
 rw [←qeZ]
 simp only [turnMat,block,area_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
  smul_eq_mul]
 ring
lemma qiS {u:Row K} (hu:rowSq u=1) (z:Mat K) :
  gram (turnMat u z)=gram z:=by
 have h₁:=qcQ u (z.1.1,z.2.1)
 have h₂:=qcQ u (z.1.2,z.2.2)
 rw [hu,one_mul] at h₁ h₂
 unfold gram
 rw [qrs,hu,RCLike.ofReal_one,one_mul]
 simp only [rowSq,turnMat,turn,block,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
  smul_eq_mul] at h₁ h₂ ⊢
 linarith only [h₁,h₂]
lemma qpV {y:Row K} (h:rowSq y=0):y=0:=by
 unfold rowSq at h
 apply Prod.ext <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖y.1‖,sq_nonneg ‖y.2‖]
lemma qrv (y:Row K) :
  ∃ (u:Row K) (a:ℝ),rowSq u=1∧y=a • u:=by
 by_cases h:rowSq y=0
 ·exact ⟨(1,0),0,by simp [rowSq],by rw [qpV h,zero_smul]⟩
 have hp:=lt_of_le_of_ne (qK y) (Ne.symm h)
 have hs:=Real.sqrt_pos.mpr hp
 exact ⟨(Real.sqrt (rowSq y))⁻¹ • y,Real.sqrt (rowSq y),by
  rw [qbA,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ h],
  (smul_inv_smul₀ hs.ne' y).symm⟩
lemma qkx (x u:Row K) (a:ℝ) :
  ‖area x (a • u)‖^2=a^2 * ‖area u x‖^2:=by
 have he:area x (a • u)=a • -(area u x):=by
  simp only [area_apply,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul]
  ring
 rw [he,norm_smul,norm_neg,mul_pow,ky,sq_abs]
def damp (a:ℝ) (x:Row K):=((Real.sqrt a)⁻¹ • x.1,x.2)
lemma qlN {a:ℝ} (ha:0 < a) :
  MeasurePreserving (damp (K:=K) a)
   (kV (a^(-(beta K/2))) • volume) volume:=by
 have hp:=(Real.sqrt_pos.mpr ha)
 have hm:=(qbw (K:=K) ((↑(Real.sqrt a))⁻¹)
  (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hp.ne'))).prod
  (MeasurePreserving.id (volume:Measure K))
 rw [Measure.prod_smul_left,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_pow] at hm
 rw [Real.rpow_neg ha.le,Real.rpow_div_two_eq_sqrt _ ha.le,beta,Real.rpow_natCast]
 have hd:damp (K:=K) a=Prod.map (fun x:K=>(↑(Real.sqrt a))⁻¹*x) id:=by
  ext1 x
  simp [damp,Prod.map,RCLike.real_smul_eq_coe_mul]
 rw [hd]
 exact hm
lemma qnd (y:Row K) :
  ∃ D:Row K→ Row K,
   MeasurePreserving D
     (kV ((1+rowSq y)^(-(beta K/2))) • volume) volume ∧
   ∀ x,gram (x,y)=(1+rowSq y)*(1+rowSq (D x)):=by
 obtain ⟨u,a,hu,hy⟩:=qrv y
 have hp:0 < 1+rowSq y:=add_pos_of_pos_of_nonneg zero_lt_one (qK y)
 refine ⟨damp (1+rowSq y) ∘ turn u,(qlN hp).comp
  ((qrt hu).smul_measure _),?_⟩
 intro x
 have hq:rowSq (turn u x)=rowSq x:=by rw [qcQ,hu,one_mul]
 have hr:rowSq y=a^2:=by rw [hy,qbA,hu,mul_one]
 have he : ‖area x y‖^2=rowSq y * ‖(turn u x).2‖^2:=by
  rw [hr,hy,qiT,qkx]
 change 1+rowSq x+rowSq y + ‖area x y‖^2=_
 rw [he,←hq]
 have hD (z:Row K):rowSq (damp (1+rowSq y) z) =
   (1+rowSq y)⁻¹ * ‖z.1‖^2 + ‖z.2‖^2:=by
  rw [rowSq]
  simp only [damp,norm_smul,mul_pow,ky,sq_abs,inv_pow,Real.sq_sqrt hp.le]
 rw [Function.comp_apply,hD]
 change 1+(‖(turn u x).1‖^2 + ‖(turn u x).2‖^2)+_+_=_
 field_simp
 ring
lemma qgU (y:Row K) (s:ℝ) :
  ∫⁻ x:Row K,kV ((gram (x,y))^(-s)) =
   kV ((1+rowSq y)^(beta K/2 - s))*qN K s:=by
 obtain ⟨D,hD,he⟩:=qnd y
 have hm:Measurable (fun x:Row K=>kV ((1+rowSq x)^(-s))):=by unfold rowSq; fun_prop
 have hh:=hD.lintegral_comp hm
 rw [lintegral_smul_measure,smul_eq_mul] at hh
 have hp:0 < 1+rowSq y:=add_pos_of_pos_of_nonneg zero_lt_one (qK y)
 unfold qN
 rw [←hh,←ks,←ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
  ←Real.rpow_add hp,show beta K/2-s+-(beta K/2) = -s by ring,
  ←lintegral_const_mul _ (show Measurable
   (fun x=>kV ((1+rowSq (D x))^(-s))) from hm.comp hD.measurable)]
 apply lintegral_congr
 intro x
 rw [he,Real.mul_rpow hp.le (kM zero_le_one (qK _)),
  ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]
def base (z:Mat K):=gram z^(-(beta K/2))
def qF (x:Row K):=(1+rowSq x)^(-(beta K))
def kernelAt (u:Row K) (z:Mat K):=qF (ju u z)
lemma jL (z:Mat K):0 < base z:=Real.rpow_pos_of_pos (vZ z) _
lemma jQ (x:Row K):0 < qF x:=
 Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (qK _)) _
lemma qpT (x:Row K):qF x≤1:=
 Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (qK x))
  (neg_nonpos.mpr (jc K).le)
lemma qca:Continuous (base (K:=K)):=
 qgT.rpow_const (fun z=>Or.inl (vZ z).ne')
lemma qtV:Continuous (qF (K:=K)):=
 (continuous_const.add qbz).rpow_const (fun x =>
  Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (qK x)).ne')
lemma qnE:Continuous (Function.uncurry (kernelAt (K:=K))):=by
 unfold Function.uncurry kernelAt ju
 have:=qtV (K:=K)
 fun_prop
lemma qik (K:Type) [RCLike K] :
  ∫⁻ x:Row K,kV ((qF x)^2)=qN K (2*beta K):=by
 unfold qN qF
 apply lintegral_congr
 intro x
 rw [←Real.rpow_mul_natCast (kM zero_le_one (qK _))]
 norm_num
 ring_nf
lemma qkG (K:Type) [RCLike K] :
  ∫⁻ z:Mat K,kV ((base z)^4) =
   qN K (2*beta K)*qN K (3*beta K/2):=by
 have he (z:Mat K):(base z)^4=gram z^(-(2*beta K)):=by
  rw [base,←Real.rpow_mul_natCast (vZ _).le]
  norm_num
  ring_nf
 simp only [he]
 have hm:Measurable (fun z:Mat K=>kV (gram z^(-(2*beta K)))):=by have:=(qgT (K:=K)).measurable; fun_prop
 rw [show (volume:Measure (Mat K))=volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
 simp only [qgU,show beta K/2-2*beta K=-(3*beta K/2) by ring]
 rw [lintegral_mul_const _ (show Measurable
  (fun y:Row K=>kV ((1+rowSq y)^(-(3*beta K/2)))) by unfold rowSq; fun_prop),kP]
 rfl
lemma qkI (y:Row K) :
  ∫⁻ x:Row K,kV ((base (x,y))^3) =
   kV (qF y)*qN K (3*beta K/2):=by
 have he (z:Mat K):(base z)^3=gram z^(-(3*beta K/2)):=by
  rw [base,←Real.rpow_mul_natCast (vZ _).le]
  norm_num
  ring_nf
 simp only [he,qgU,show beta K/2-3*beta K/2= -beta K by ring]
 rfl
def normMass (K:Type) [RCLike K]:=
 qN K (2*beta K)*qN K (3*beta K/2)
def qX (K:Type) [RCLike K]:=(normMass K).toReal
def qag (K:Type) [RCLike K]:=(qN K (2*beta K)).toReal
lemma qer (K:Type) [RCLike K]:qe (qN K (2*beta K)):=
 qhZ K (by linarith [jc K])
lemma qen (K:Type) [RCLike K]:qe (normMass K):=
 (qer K).mul (qhZ K (by linarith [jc K]))
lemma qec (K:Type) [RCLike K]:0 < qX K:=(qen K).real
lemma qcx (K:Type) [RCLike K]:0 < qag K:=(qer K).real
lemma qnC (K:Type) [RCLike K] :
  qX K=(beta K+1)*(qag K)^2:=by
 unfold qX normMass qag
 rw [qpt,ENNReal.toReal_mul,ENNReal.toReal_mul,
  ENNReal.toReal_ofReal (by linarith [jc K])]
 ring
lemma qpY (K:Type) [RCLike K] :
  ∫⁻ z:Mat K,kV (base z^3*qF z.2)=normMass K:=by
 have hm:Measurable (fun z:Mat K=>kV (base z^3*qF z.2)):=by
  have:=(qca (K:=K)).measurable; have:=(qtV (K:=K)).measurable; fun_prop
 rw [show (volume:Measure (Mat K))=volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
 have hi (y:Row K) : ∫⁻ x:Row K,kV (base (x,y)^3*qF y) =
   kV (qF y^2)*qN K (3*beta K/2):=by
  simp only [ENNReal.ofReal_mul (kL (jL _).le 3)]
  rw [lintegral_mul_const _ (show Measurable
   (fun x:Row K=>kV (base (x,y)^3)) by have:=(qca (K:=K)).measurable; fun_prop),
   qkI,sq,ENNReal.ofReal_mul (jQ _).le]
  ring
 simp only [hi]
 rw [lintegral_mul_const _ (show Measurable
  (fun y:Row K=>kV (qF y^2)) by have:=(qtV (K:=K)).measurable; fun_prop),qik]
 rfl
lemma qco (u:Row K):Continuous (kernelAt u):=
 by unfold kernelAt ju; have:=qtV (K:=K); fun_prop
lemma qbq (z:Mat K):Continuous (fun u=>kernelAt u z):=
 by unfold kernelAt ju; have:=qtV (K:=K); fun_prop
lemma qnD {u:Row K} (hu:rowSq u=1) :
  ∫⁻ z:Mat K,kV (base z^3*kernelAt u z)=normMass K:=by
 rw [←qpY,←(qeY hu).lintegral_comp
  (show Measurable (fun z=>kV (base z^3*qF z.2)) by have:=(qca (K:=K)).measurable; have:=(qtV (K:=K)).measurable; fun_prop)]
 simp only [qiR,base,qiS hu,kernelAt]
lemma qeC {X:Type} [MeasurableSpace X] {μ:Measure X} {f:X→ℝ}
  {a:ℝ≥0∞} (ha:qe a) (hm:Measurable f) (hp : ∀ x,0≤ f x)
  (he : ∫⁻ x,kV (f x) ∂μ=a) :
  Integrable f μ ∧ ∫ x,f x ∂μ=a.toReal:=by
 have h:0≤ᵐ[μ] f:=Eventually.of_forall hp
 exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr (he ▸ ha.2)⟩,
  by rw [integral_eq_lintegral_of_nonneg_ae h hm.aestronglyMeasurable,he]⟩
lemma core37b_area_apply (x y:Row K):area x y=x.1*y.2-x.2*y.1:=rfl
lemma qhf (K:Type) [RCLike K] :
  Integrable (fun y:Row K=>qF y^2) volume ∧
  ∫ y:Row K,qF y^2=qag K:=
 qeC (qer K) (by have:=(qtV (K:=K)).measurable; fun_prop) (fun _=>sq_nonneg _) (qik K)
lemma qdy (K:Type) [RCLike K] :
  Integrable (fun z:Mat K=>base z^4) volume ∧
  ∫ z:Mat K,base z^4=qX K:=
 qeC (qen K) (by have:=(qca (K:=K)).measurable; fun_prop) (fun _=>kL (jL _).le _)
  (qkG K)
lemma qcR {u:Row K} (hu:rowSq u=1) :
  Integrable (fun z=>base z^3*kernelAt u z) volume ∧
  ∫ z,base z^3*kernelAt u z=qX K:=
 qeC (qen K) (by have:=(qca (K:=K)).measurable; have:=(qco u).measurable; fun_prop)
  (fun _=>kE (kL (jL _).le _) (jQ _).le) (qnD hu)
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qeG (x:Row K) : ‖x‖^2≤ rowSq x:=by
 rw [Prod.norm_def,rowSq]
 rcases le_total ‖x.1‖ ‖x.2‖ with h|h
 ·rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
 rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
lemma qnf (z:Mat K) : ‖z‖^2≤ gram z:=by
 rw [Prod.norm_def,gram]
 rcases le_total ‖z.1‖ ‖z.2‖ with h|h
 ·rw [max_eq_right h]
  linarith [qeG z.2,qK z.1,sq_nonneg ‖area z.1 z.2‖]
 rw [max_eq_left h]
 linarith [qeG z.1,qK z.2,sq_nonneg ‖area z.1 z.2‖]
lemma qak (K:Type) [RCLike K]:IsCompact {u:Row K | rowSq u=1}:=by
 refine (isCompact_closedBall (0:Row K) 1).of_isClosed_subset
  (isClosed_eq qbz continuous_const) ?_
 intro x hx
 rw [mem_closedBall,dist_zero_right]
 change rowSq x=1 at hx
 nlinarith [qeG x]
lemma qbr (u:Row K) (z:Mat K) : ‖kernelAt u z‖ ≤ 1:=by
 rw [kernelAt,ky,abs_of_pos (jQ _)]
 exact qpT _
def capture (f:Mat K→ℝ) (u:Row K):=∫ z,f z*kernelAt u z
lemma vA {f:Mat K→ℝ} (hi:Integrable f volume) (u:Row K) :
  Integrable (fun z=>f z*kernelAt u z) volume:=by
 simpa only [kP] using hi.bdd_mul (qco u).aestronglyMeasurable
  (Eventually.of_forall (qbr u))
lemma qgd {f:Mat K→ℝ} (hi:Integrable f volume) :
  Continuous (capture f):=by
 rw [continuous_iff_seqContinuous]
 intro s a ha
 apply tendsto_integral_of_dominated_convergence (fun z=> ‖f z‖)
  (fun n=>(vA hi (s n)).aestronglyMeasurable) hi.norm
 ·intro n
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_of_le_one_right (kh _) (qbr _ _)
 filter_upwards with z
 exact tendsto_const_nhds.mul (((qbq z).tendsto _).comp ha)
structure qq (K:Type) [RCLike K] where
 v:Mat K→ℝ
 cont:Continuous v
 supp:HasCompactSupport v
 nn : ∀ z,0≤ v z
 pos:0 < v 0
namespace qq
variable (T:qq K)
def mass:= ∫ z,T.v z^4
def signal:=capture (fun z=>T.v z^3)
lemma qac {n:ℕ} (hn:n≠0) :
  Integrable (fun z=>T.v z^n) volume:=
 (T.cont.pow n).integrable_of_hasCompactSupport
  (T.supp.comp_left (g:=fun x=>x^n) (zero_pow hn))
lemma qG:0 < T.mass:=
 integral_pos_of_integrable_nonneg_nonzero (T.cont.pow 4) (T.qac (by decide))
  (fun _=>kL (T.nn _) _) (pow_ne_zero _ T.pos.ne')
lemma qcF (u:Row K):0 < T.signal u:=
 integral_pos_of_integrable_nonneg_nonzero ((T.cont.pow 3).mul (qco u))
  (vA (T.qac (by decide)) u)
  (fun _=>kE (kL (T.nn _) _) (jQ _).le)
  (mul_ne_zero (pow_ne_zero _ T.pos.ne') (jQ _).ne')
lemma qqF:Continuous T.signal:=
 qgd (T.qac (by decide))
def gain (u:Row K):=Real.log (T.signal u) -
 3/4*Real.log T.mass - 1/4*Real.log (qX K)
lemma qdS:Continuous T.gain:=
 ((T.qqF.log (fun u=>(T.qcF u).ne')).sub continuous_const).sub continuous_const
end qq
def crop (N:ℕ) (z:Mat K):=min 1 (max 0 ((N:ℝ)+1-gram z))
lemma qgp (N:ℕ):Continuous (crop (K:=K) N):=by
 unfold crop
 have:=qgT (K:=K)
 fun_prop
lemma qdD (N:ℕ):HasCompactSupport (crop (K:=K) N):=by
 apply HasCompactSupport.intro (isCompact_closedBall 0 (N+2:ℝ))
 intro z hz
 rw [mem_closedBall,dist_zero_right,not_le] at hz
 have h:N+1-gram z≤0:=by nlinarith [qnf z,ke (α:=ℝ) N]
 simp [crop,max_eq_left h]
lemma qaA (N:ℕ) (z:Mat K):crop N z∈Icc (0:ℝ) 1:=
 ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
lemma qcc {N:ℕ} {z:Mat K} (h:gram z≤ N):crop N z=1:=
 min_eq_left (le_max_of_le_right (by linarith))
lemma qlG {φ:Mat K→ℝ} (hφ:HasCompactSupport φ) :
  ∀ᶠ N:ℕ in atTop, ∀ z,φ z≠0→ crop N z=1:=by
 obtain ⟨C,hC⟩:=hφ.isCompact.exists_bound_of_continuousOn qgT.continuousOn
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN z hz
 exact qcc ((kl (le_abs_self _) (hC z (subset_tsupport _ hz))).trans hN)
lemma qlH (N:ℕ) {u:Row K} (hu:rowSq u=1) :
  capture (fun z=>(base z*crop N z)^3) u =
  capture (fun z=>(base z*crop N z)^3) ((1,0):Row K):=by
 let f:=fun z:Mat K=>(base z*crop N z)^3*qF z.2
 have hf:Continuous f:=by unfold f; have:=qca (K:=K); have:=qgp (K:=K) N; have:=qtV (K:=K); fun_prop
 have he : ∫ z,f (turnMat u z) = ∫ z,f z:=by
  rw [←integral_map (qeY hu).measurable.aemeasurable hf.aestronglyMeasurable,
   (qeY hu).map_eq]
 simpa only [capture,f,base,crop,qiS hu,qiR,kernelAt,ju,
  one_smul,zero_smul,sub_zero] using he
lemma qkR (K:Type) [RCLike K] :
  Tendsto (fun N=>capture (fun z:Mat K=>(base z*crop N z)^3) (1,0))
   atTop (𝓝 (qX K)):=by
 let u:Row K:=(1,0)
 have hu:rowSq u=1:=by simp [rowSq,u]
 rw [←(qcR hu).2]
 apply tendsto_integral_of_dominated_convergence _ _ (qcR hu).1
 ·intro N
  filter_upwards with z
  have hb:=jL z
  have hc:=qaA N z
  have hk:0 < kernelAt u z:=jQ _
  rw [ky,abs_of_nonneg (kE
   (kL (kE hb.le hc.1) _) hk.le)]
  exact kb (ku (kE hb.le hc.1)
   (mul_le_of_le_one_right hb.le hc.2) _) hk.le
 ·filter_upwards with z
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (gram z))]
   with N hN
  simp only [qcc (N:=N) (z:=z) hN,mul_one,u]
 intro N
 exact (show Continuous
  (fun z=>(base z*crop N z)^3*kernelAt u z) by have:=qca (K:=K); have:=qgp (K:=K) N; have:=qco u; fun_prop).aestronglyMeasurable
lemma qkQ {φ:Mat K→ℝ} (hφ:HasCompactSupport φ) {ε:ℝ} (hε:0 < ε) :
  ∃ N:ℕ,crop N (0:Mat K)=1∧(∀ z,φ z≠0→ crop N z=1) ∧
   ∀ u:Row K,rowSq u=1 →
   qX K - ε≤ capture (fun z=>(base z*crop N z)^3) u:=by
 obtain ⟨N,h₀,h₁,h₂⟩:=((tendsto_natCast_atTop_atTop.eventually
  (eventually_ge_atTop (gram (0:Mat K)))).and ((qlG hφ).and
   ((qkR K).eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
 exact ⟨N,qcc h₀,h₁,fun u hu=>(qlH N hu).symm ▸ le_of_lt h₂⟩
structure jl (K:Type) [RCLike K] where
 φ:Mat K→ℝ
 cont:Continuous φ
 supp:HasCompactSupport φ
 bounds : ∀ z,φ z∈Icc (0:ℝ) 1
namespace jl
variable (B:jl K)
def tilt (t:ℝ) (ht:0 < t) (N:ℕ) (hN:crop N (0:Mat K)=1) :
  qq K where
 v z:=base z*(crop N z+t*B.φ z)
 cont:=qca.mul ((qgp N).add (continuous_const.mul B.cont))
 supp:=by
  have hs:HasCompactSupport (fun z=>t*B.φ z):=
   B.supp.comp_left (g:=fun x=>t*x) (mul_zero t)
  exact HasCompactSupport.mul_left ((qdD N).add hs)
 nn z:=kE (jL _).le
  (kM (qaA N _).1 (kE ht.le (B.bounds z).1))
 pos:=kF (jL _) (add_pos_of_pos_of_nonneg (by rw [hN]; norm_num)
  (kE ht.le (B.bounds _).1))
def testFn (z:Mat K):=base z^3*B.φ z
def moment:= ∫ z,B.testFn z*base z
def response:=capture B.testFn
lemma qbj:Continuous B.testFn:=(qca.pow _).mul B.cont
lemma qcM:HasCompactSupport B.testFn:=HasCompactSupport.mul_left B.supp
lemma qcN:Integrable B.testFn volume:=
 B.qbj.integrable_of_hasCompactSupport B.qcM
lemma qiJ (z:Mat K):0≤ B.testFn z:=
 kE (kL (jL _).le _) (B.bounds _).1
lemma qek:Integrable (fun z=>B.testFn z*base z) volume:=
 (B.qbj.mul qca).integrable_of_hasCompactSupport B.qcM.mul_right
lemma qig {u:Row K} (hu:rowSq u=1) :
  B.response u∈Icc (0:ℝ) (qX K):=by
 refine ⟨integral_nonneg (fun z=>kE (B.qiJ _) (jQ _).le),?_⟩
 rw [←(qcR hu).2]
 exact integral_mono (vA B.qcN u) (qcR hu).1 (fun z =>
  kb
   (mul_le_of_le_one_right (kL (jL _).le _) (B.bounds _).2)
   (jQ _).le)
lemma qrh {t:ℝ} (ht:0 < t) (hle:t≤1) {N:ℕ}
  (hN:crop N (0:Mat K)=1) :
  (B.tilt t ht N hN).mass≤(1+11*t^2)*qX K+4*t*B.moment:=by
 rw [←(qdy K).2,moment,←integral_const_mul,←integral_const_mul,
  ←integral_add ((qdy K).1.const_mul _) (B.qek.const_mul _)]
 refine integral_mono ((B.tilt t ht N hN).qac (by decide))
  (((qdy K).1.const_mul _).add (B.qek.const_mul _)) ?_
 intro z
 simp only [tilt,testFn,mul_pow]
 linarith only [ka
  (fourth_bound (qaA N z) (B.bounds z) ht hle) (kL (jL z).le 4)]
lemma qri {t:ℝ} (ht:0 < t) {N:ℕ} (hN:crop N (0:Mat K)=1)
  (hc : ∀ z,B.φ z≠0→ crop N z=1) (u:Row K) :
  capture (fun z=>(base z*crop N z)^3) u+3*t*B.response u ≤
   (B.tilt t ht N hN).signal u:=by
 have hi:Integrable (fun z:Mat K=>(base z*crop N z)^3) volume:=
  by
   apply Continuous.integrable_of_hasCompactSupport (by have:=qca (K:=K); have:=qgp (K:=K) N; fun_prop)
   refine HasCompactSupport.intro (qdD (K:=K) N).isCompact ?_
   intro z hz
   have h0:crop N z=0:=by
     by_contra h
     exact hz (subset_tsupport _ h)
   simp [h0]
 have hj:=(vA B.qcN u).const_mul (3*t)
 rw [response,capture,capture,←integral_const_mul,←integral_add (vA hi u) hj]
 refine integral_mono ((vA hi u).add hj)
  (vA ((B.tilt t ht N hN).qac (by decide)) u) ?_
 intro z
 simp only [tilt,testFn]
 by_cases hz:B.φ z=0
 ·simp [hz]
 rw [hc _ hz]
 have hp:=kE ht.le (B.bounds z).1
 have h:1+3*t*B.φ z≤(1+t*B.φ z)^3:=by
  linarith only [sq_nonneg (t*B.φ z),kL hp 3]
 linarith only [kb (ka h
  (kL (jL z).le 3)) (show 0≤ kernelAt u z from (jQ _).le)]
end jl
lemma jl.qiY (B:jl K) {t:ℝ} (ht:0 < t) (hle:t≤1/4) :
  ∃ T:qq K, ∀ u:Row K,rowSq u=1 →
   3*t*((B.response u-B.moment)/qX K) - 28*t^2≤ T.gain u:=by
 have hJ:=qec K
 obtain ⟨N,hN,hc,hb⟩:=qkQ B.supp (kF (sq_pos_of_pos ht) hJ)
 let T:=B.tilt t ht N hN
 refine ⟨T,fun u hu=> ?_⟩
 have h₁:=qsX hJ (T.qcF u) (B.qig hu) ht hle
  ((add_le_add_left (hb _ hu) _).trans (B.qri ht hN hc u))
 have h₂:=qsR hJ T.qG (B.qrh ht (by linarith) hN)
 rw [qq.gain,sub_div]
 linarith only [h₁,h₂,sq_nonneg t]
lemma qru (K:Type) [RCLike K] {ε:ℝ} (hε:0 < ε) :
  ∃ T:qq K, ∀ u,rowSq u=1 → -ε≤ T.gain u:=by
 let B:jl K:=⟨fun _=>0,continuous_const,HasCompactSupport.zero,
  fun _=>⟨le_rfl,zero_le_one⟩⟩
 let t:=min (1/4:ℝ) (ε/28)
 have ht:0 < t:=by unfold t; positivity
 obtain ⟨T,hT⟩:=B.qiY ht (min_le_left _ _)
 have h:28*t^2≤ε:=by
  nlinarith [show t≤1/4 from min_le_left _ _,show t≤ε/28 from min_le_right _ _]
 refine ⟨T,fun u hu=>kl ?_ (hT u hu)⟩
 have hm:B.moment=0:=by simp [B,jl.moment,jl.testFn]
 have hr:=kT (B.qig hu).1 (qec K).le
 rw [hm,sub_zero]
 linarith only [h,kE ht.le hr]
structure qL (ν:Measure (Row K)):Prop where
 prob:kU ν
 unit : ∀ᵐ u ∂ν,rowSq u=1
 tests : ∀ T:qq K, ∫ u,T.gain u ∂ν≤0
def kbar (ν:Measure (Row K)) (z:Mat K):=∫ u,kernelAt u z ∂ν
lemma qhd (ν:Measure (Row K)) [IsFiniteMeasure ν] :
  Continuous (kbar ν):=by
 rw [continuous_iff_seqContinuous]
 intro s a ha
 apply tendsto_integral_of_dominated_convergence (fun _=>1)
  (fun n=>(qbq (s n)).aestronglyMeasurable) (integrable_const _)
  (fun _=>Eventually.of_forall fun _=>qbr _ _)
 filter_upwards with u
 exact ((qco u).tendsto _).comp ha
lemma qiV {ν:Measure (Row K)} [IsFiniteMeasure ν]
  (hu : ∀ᵐ u ∂ν,rowSq u=1) {f:Row K→ℝ} (hf:Continuous f) :
  Integrable f ν:=by
 obtain ⟨C,hC⟩:=(qak K).exists_bound_of_continuousOn hf.continuousOn
 exact (integrable_const C).mono' hf.aestronglyMeasurable (hu.mono fun u h=>hC _ h)
lemma qL.qon {ν:Measure (Row K)} (h:qL ν) (B:jl K) :
  ∫ u,B.response u ∂ν≤ B.moment:=by
 have:=h.prob
 have hi:Integrable B.response ν:=qiV h.unit (qgd B.qcN)
 by_contra! hlt
 let a:=((∫ u,B.response u ∂ν)-B.moment)/qX K
 have ha:0 < a:=div_pos (sub_pos.mpr hlt) (qec K)
 let t:=min (1/4:ℝ) (a/28)
 have ht:0 < t:=by unfold t; positivity
 obtain ⟨T,hT⟩:=B.qiY ht (min_le_left _ _)
 have h₁:=(integral_mono_ae
  ((((hi.sub (integrable_const B.moment)).div_const (qX K)).const_mul (3*t)).sub
   (integrable_const (28*t^2)))
  (qiV h.unit T.qdS) (h.unit.mono hT)).trans (h.tests T)
 simp only [Pi.sub_apply] at h₁
 have hj:Integrable (fun x=>3*t*((B.response x-B.moment)/qX K)) ν:=
  ((hi.sub (integrable_const B.moment)).div_const (qX K)).const_mul _
 rw [integral_sub hj
  (integrable_const _),integral_const_mul,integral_div,integral_sub hi (integrable_const _),
  integral_const,integral_const,probReal_univ,one_smul,one_smul] at h₁
 change 3*t*a - 28*t^2≤0 at h₁
 nlinarith [show t≤ a/28 from min_le_right _ _]
lemma jl.qnt (B:jl K) (ν:Measure (Row K))
  [IsFiniteMeasure ν] :
  ∫ u,B.response u ∂ν = ∫ z,B.testFn z*kbar ν z:=by
 let f (u:Row K) (z:Mat K):=B.testFn z*kernelAt u z
 have hm:Continuous (Function.uncurry f):=
  (B.qbj.comp continuous_snd).mul qnE
 have hi:Integrable (Function.uncurry f) (ν.prod volume):=by
  refine (B.qcN.norm.comp_snd ν).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖B.testFn x.2*kernelAt x.1 x.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (kh _) (qbr _ _)
 change (∫ u, ∫ z,f u z ∂volume ∂ν)=_
 rw [integral_integral_swap hi]
 simp only [f,integral_const_mul,kbar]
lemma qL.weighted {ν:Measure (Row K)} (h:qL ν) (B:jl K) :
  ∫ z,B.testFn z*(kbar ν z - base z)≤0:=by
 have:=h.prob
 have hi:Integrable (fun z=>B.testFn z*kbar ν z) volume:=
  (B.qbj.mul (qhd ν)).integrable_of_hasCompactSupport B.qcM.mul_right
 simp only [mul_sub,integral_sub hi B.qek,←B.qnt]
 exact sub_nonpos.mpr (h.qon B)
set_option maxHeartbeats 2000000 in
lemma qL.bound {ν:Measure (Row K)} (h:qL ν) (z:Mat K) :
  kbar ν z≤ base z:=by
 have:=h.prob
 by_contra! hl
 obtain ⟨N,hN⟩:=exists_nat_ge (gram z)
 let F:=fun x=>kbar ν x - base x
 have hc:Continuous F:=(qhd ν).sub qca
 let g:=fun x=> min 1 (max 0 (F x))
 let B:jl K:=
  { φ:=fun x=>crop N x*g x
    cont:=(qgp N).mul (continuous_const.min (continuous_const.max hc))
    supp:=HasCompactSupport.mul_right (qdD N)
    bounds:=fun x=>⟨kE (qaA N _).1
     (le_min zero_le_one (le_max_left _ _)),(mul_le_of_le_one_right (qaA N x).1
      (min_le_left _ _)).trans (qaA N _).2⟩ }
 have hnn:0≤(fun x=>B.testFn x*F x):=by
  intro x
  rcases le_total 0 (F x) with hp|hp
  ·exact kE (B.qiJ _) hp
  change 0≤ B.testFn x*F x
  simp [jl.testFn,B,g,max_eq_left hp]
 have hp:0 < F z:=sub_pos.mpr hl
 have hz:B.testFn z*F z≠0:=by
  have hg:0 < g z:=lt_min one_pos (lt_max_of_lt_right hp)
  exact (kF (kF (pow_pos (jL _) _)
   (kF (show 0 < crop N z by rw [qcc hN]; exact one_pos) hg)) hp).ne'
 have ht:=B.qbj.mul hc
 exact (h.weighted B).not_gt (integral_pos_of_integrable_nonneg_nonzero ht
  (ht.integrable_of_hasCompactSupport B.qcM.mul_right) hnn hz)
def ratioDir (u:Row K):K:=u.2/u.1
def rootRad (v:K):=(Real.sqrt (1+‖v‖^2)^dim K)⁻¹
lemma qby:Measurable (ratioDir (K:=K)):=by unfold ratioDir; fun_prop
lemma qpu {u:Row K} (h:u.1≠0) :
  ContinuousAt ratioDir u:=continuous_snd.continuousAt.div continuous_fst.continuousAt h
lemma qii:Continuous (rootRad (K:=K)):=by
 unfold rootRad
 exact Continuous.inv₀ (by fun_prop) (fun _=>by positivity)
lemma qeF (v:K):0 < rootRad v:=by unfold rootRad; positivity
lemma qcC (v:K):rootRad v^2=((1+‖v‖^2)^dim K)⁻¹:=by
 unfold rootRad
 rw [inv_pow,←pow_mul,kP (dim K),pow_mul,Real.sq_sqrt (by positivity)]
lemma qpR {u:Row K} (hu:rowSq u=1) (h:u.1≠0) :
  rootRad (ratioDir u) = ‖u.1‖ ^ dim K:=by
 have hp:=norm_pos_iff.mpr h
 have he:1+‖ratioDir u‖^2=(‖u.1‖^2)⁻¹:=by
  rw [ratioDir,norm_div,div_pow]
  field_simp
  exact hu
 rw [rootRad,he,Real.sqrt_inv,Real.sqrt_sq hp.le,inv_pow,inv_inv]
lemma qij (K:Type) [RCLike K] :
  Integrable (fun v:K=>rootRad v^2) volume:=by
 simp only [qcC]
 have hi:=integrable_rpow_neg_one_add_norm_sq (E:=K) (μ:=volume) (r:=2*beta K)
  (show beta K < 2*beta K by linarith [jc K])
 have he (v:K):(1+‖v‖^2)^(-(2*beta K)/2)=((1+‖v‖^2)^dim K)⁻¹:=by
  rw [show -(2*beta K)/2 = -beta K by ring,Real.rpow_neg (by positivity),beta,Real.rpow_natCast]
 simpa only [he] using hi
def vf (K:Type) [RCLike K]:=∫⁻ v:K,radial (dim K) v
lemma qcB (v:K):radial (dim K) v=kV (rootRad v^2):=by
 rw [qcC,radial]
lemma vz (K:Type) [RCLike K]:qe (vf K):=by
 have hp:=integral_pos_of_integrable_nonneg_nonzero (qii.pow 2) (qij K)
  (fun _=>sq_nonneg _) (x:=0) (pow_ne_zero _ (qeF 0).ne')
 unfold vf
 simp only [qcB]
 rw [←ofReal_integral_eq_lintegral_ofReal (qij K) (Eventually.of_forall fun x =>
  sq_nonneg _)]
 exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩
lemma qkH (z:Mat K):base z=(Real.sqrt (gram z)^dim K)⁻¹:=by
 rw [base,Real.rpow_neg (vZ z).le,show beta K/2=1/2*beta K by ring,
  Real.rpow_mul_natCast (vZ z).le,Real.sqrt_eq_rpow]
lemma qL.lbound {ν:Measure (Row K)} (h:qL ν) (z:Mat K) :
  ∫⁻ u,kV (kernelAt u z) ∂ν≤ kV (base z):=by
 have:=h.prob
 have hi:=(integrable_const (μ:=ν) (1:ℝ)).mono' (qbq z).aestronglyMeasurable
  (Eventually.of_forall fun u=>qbr u z)
 rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u=>(jQ _).le)]
 exact ENNReal.ofReal_le_ofReal (h.bound z)
lemma qfS (z:Mat K) {r a:ℝ} (hr:0 < r) (ha:0 < a)
  (hz:r^2*a≤ gram z):r^dim K*base z≤(Real.sqrt a^dim K)⁻¹:=by
 have hs:=Real.sqrt_le_sqrt hz
 rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le] at hs
 have h:=ku (kE hr.le (Real.sqrt_nonneg _)) hs (dim K)
 rw [mul_pow] at h
 rw [qkH]
 have hp:=vZ z
 field_simp
 exact h
lemma qL.qhz {ν:Measure (Row K)} (h:qL ν) :
  ∀ᵐ u ∂ν,u.1≠0:=by
 have hn:dim K≠0:=by rcases jA K with h | h <;> omega
 rw [ae_iff]
 simp only [ne_eq,not_not]
 apply le_bot_iff.mp
 have hl:=ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
  (tendsto_pow_atTop (α:=ℝ) hn))
 rw [ENNReal.ofReal_zero] at hl
 apply ge_of_tendsto hl
 filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
 let z:Mat K:=(0,(↑r,0))
 have hb:r^2*1≤ gram z:=by
  simp only [z,gram,rowSq,Prod.fst_zero,Prod.snd_zero,norm_zero,RCLike.norm_ofReal,sq_abs]
  linarith [sq_nonneg ‖area (0:Row K) ((↑r:K),0)‖]
 have hh:=qfS z hr zero_lt_one hb
 simp only [Real.sqrt_one,one_pow,inv_one] at hh
 have hu:base z≤(r^dim K)⁻¹:=by
  rw [←one_div,kR (by positivity),kP]; exact hh
 refine kl ?_ ((h.lbound z).trans (ENNReal.ofReal_le_ofReal hu))
 rw [←setLIntegral_one]
 apply kl _ (setLIntegral_le_lintegral (s:={u:Row K | u.1=0}) _)
 apply setLIntegral_mono (qbq z).measurable.ennreal_ofReal
 intro u hu
 change u.1=0 at hu
 simp [kernelAt,ju,hu,z,qF,rowSq]
def column (r:ℝ) (v:K):Mat K:=((↑r,0),(↑r*v,0))
lemma qkF {r:ℝ} (hr:0 < r) (v:K) :
  r^dim K*base (column r v)≤ rootRad v:=by
 apply qfS _ hr (by positivity)
 simp only [gram,rowSq,column,core37b_area_apply,zero_mul,mul_zero,sub_zero,norm_zero,norm_mul,
  RCLike.norm_ofReal,mul_pow,sq_abs]
 linarith
lemma qnF (r:ℝ) (v:K) (u:Row K) :
  kV (kernelAt u (column r v)) =
   radial (dim K) ((↑r:K)*(u.1*v-u.2)):=by
 have he:ju u (column r v)=((↑r:K)*(u.1*v-u.2),0):=by
  ext1 <;> simp [ju,column]
  ring
 rw [kernelAt,he,qF,Real.rpow_neg (kM zero_le_one (qK _)),beta,Real.rpow_natCast,radial]
 simp [rowSq]
def ray (r:ℝ) (u:Row K) (v:K):=
 kV (r^dim K*rootRad v)*radial (dim K) ((↑r:K)*(u.1*v-u.2))
lemma qeA (r:ℝ):Measurable (Function.uncurry (ray (K:=K) r)):=by
 unfold Function.uncurry ray radial
 have:=(qii (K:=K)).measurable
 fun_prop
lemma qL.qpC {ν:Measure (Row K)} (h:qL ν)
  {r:ℝ} (hr:0 < r) (v:K) :
  ∫⁻ u,ray r u v ∂ν≤ radial (dim K) v:=by
 simp only [ray,←qnF]
 rw [lintegral_const_mul _ (qbq _).measurable.ennreal_ofReal,qcB]
 refine kl (mul_le_mul_right (h.lbound _) _) ?_
 rw [←ENNReal.ofReal_mul (kE (kL hr.le _) (qeF v).le),sq,
  mul_right_comm]
 exact ENNReal.ofReal_le_ofReal
  (kb (qkF hr v) (qeF _).le)
lemma qL.lray {ν:Measure (Row K)} (h:qL ν)
  {r:ℝ} (hr:0 < r) (s:Set K) :
  ∫⁻ u, ∫⁻ v in s,ray r u v ∂volume ∂ν ≤ ∫⁻ v in s,radial (dim K) v:=by
 have:=h.prob
 rw [lintegral_lintegral_swap (qeA r).aemeasurable]
 exact lintegral_mono (h.qpC hr)
def zoom (r:ℝ) (u:Row K) (x:K):=
 ratioDir u+((↑r:K)*u.1)⁻¹*x
lemma qji (u:Row K) (x:K) :
  Tendsto (fun r=>zoom r u x) atTop (𝓝 (ratioDir u)):=by
 have ht:Tendsto (fun r:ℝ=>(↑r:K)⁻¹) atTop (𝓝 0):=by
  simpa only [Function.comp_def,RCLike.ofReal_inv,RCLike.ofReal_zero] using
   (RCLike.continuous_ofReal (K:=K)).continuousAt.tendsto.comp
     (tendsto_inv_atTop_zero (𝕜:=ℝ))
 simpa only [zoom,mul_inv,zero_mul,add_zero] using
  (tendsto_const_nhds (x:=ratioDir u)).add ((ht.mul (tendsto_const_nhds
   (x:=u.1⁻¹))).mul (tendsto_const_nhds (x:=x)))
lemma qrP {r:ℝ} (hr:0 < r) {u:Row K} (hu:u.1≠0) :
  MeasurePreserving (zoom r u)
   (kV (((r*‖u.1‖)⁻¹)^dim K) • volume) volume:=by
 have h:=(measurePreserving_add_left (volume:Measure K) (ratioDir u)).comp
  (qbw ((↑r:K)*u.1)⁻¹ (inv_ne_zero (mul_ne_zero
   (RCLike.ofReal_ne_zero.mpr hr.ne') hu)))
 rwa [norm_inv,norm_mul,RCLike.norm_ofReal,abs_of_pos hr] at h
lemma qrN {r:ℝ} (hr:0 < r) {u:Row K} (hu:u.1≠0) (x:K) :
  kV (((r*‖u.1‖)⁻¹)^dim K)*ray r u (zoom r u x) =
   kV (((‖u.1‖^dim K)⁻¹)*rootRad (zoom r u x))*radial (dim K) x:=by
 have hn:(↑r:K)≠0:=RCLike.ofReal_ne_zero.mpr hr.ne'
 have he:(↑r:K)*(u.1*zoom r u x-u.2)=x:=by
  unfold zoom ratioDir
  field_simp
  ring
 rw [ray,he,←ks,←ENNReal.ofReal_mul (by positivity)]
 congr 2
 rw [inv_pow,mul_pow]
 field_simp
lemma qrO {u:Row K} (hu:rowSq u=1) (hn:u.1≠0)
  {s:Set K} (hs:IsOpen s) (hm:ratioDir u∈s) (x:K) :
  Tendsto (fun r:ℝ=>kV (((r*‖u.1‖)⁻¹)^dim K) *
   s.indicator (ray r u) (zoom r u x)) atTop (𝓝 (radial (dim K) x)):=by
 have hh:=(tendsto_const_nhds (x:=(‖u.1‖^dim K)⁻¹)).mul
  ((qii.tendsto _).comp (qji u x))
 rw [qpR hu hn,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))] at hh
 have ht:=ENNReal.Tendsto.mul_const (b:=radial (dim K) x) (ENNReal.tendsto_ofReal hh)
  (Or.inl (by simp))
 rw [ENNReal.ofReal_one,one_mul] at ht
 apply ht.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ),(qji u x).eventually (hs.mem_nhds hm)]
  with r hr hr'
 rw [indicator_of_mem hr',qrN hr hn]
 rfl
lemma qpD {u:Row K} (hu:rowSq u=1) (hn:u.1≠0)
  {s:Set K} (hs:IsOpen s) (hm:ratioDir u∈s) :
  vf K≤ liminf (fun r=> ∫⁻ v in s,ray r u v) atTop:=by
 let f:=fun (r:ℝ) (x:K)=>kV (((r*‖u.1‖)⁻¹)^dim K) *
   s.indicator (ray r u) (zoom r u x)
 have hf (r:ℝ):Measurable (s.indicator (ray r u)):=
  ((qeA r).comp (measurable_const.prodMk measurable_id)).indicator hs.measurableSet
 have hz (r:ℝ):Measurable (zoom r u):=by unfold zoom; fun_prop
 have he : ∀ᶠ r in atTop,(∫⁻ x,f r x) = ∫⁻ v in s,ray r u v:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [←lintegral_indicator hs.measurableSet,←(qrP hr hn).lintegral_comp (hf r),
   lintegral_smul_measure,smul_eq_mul,←lintegral_const_mul _ (show Measurable (fun x=>s.indicator (ray r u) (zoom r u x)) from (hf r).comp (hz r))]
 rw [←liminf_congr he]
 refine kl ?_ (lintegral_liminf_le (f:=f)
  (fun r=> measurable_const.mul ((hf r).comp (hz r))))
 exact lintegral_mono (fun x=>(qrO hu hn hs hm x).liminf_eq.ge)
lemma qL.qpx {ν:Measure (Row K)} (h:qL ν)
  {s:Set K} (hs:IsOpen s) :
  vf K*ν.map ratioDir s ≤ ∫⁻ v in s,radial (dim K) v:=by
 have:=h.prob
 rw [Measure.map_apply qby hs.measurableSet,←setLIntegral_const,
  ←lintegral_indicator (qby hs.measurableSet)]
 have hm (r:ℝ):Measurable (fun u:Row K=> ∫⁻ v in s,ray r u v):=
  (qeA r).lintegral_prod_right
 refine kl ?_ ((lintegral_liminf_le (μ:=ν) (u:=atTop) hm).trans
  (kl (liminf_le_limsup (f:=atTop)) (limsup_le_of_le (h:=?_))))
 ·refine lintegral_mono_ae ?_
  filter_upwards [h.unit,h.qhz] with u hu hn
  by_cases hx:ratioDir u∈s
  ·rw [indicator_of_mem (mem_preimage.mpr hx)]
   exact qpD hu hn hs hx
  rw [indicator_of_notMem (show u ∉ ratioDir ⁻¹' s from hx)]
  exact bot_le
 filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
 exact h.lray hr s
def dirMass (K:Type) [RCLike K]:Measure K:=
 volume.withDensity (radial (dim K))
def vO (K:Type) [RCLike K]:Measure K:=
 (vf K)⁻¹ • dirMass K
lemma qgu (K:Type) [RCLike K]:dirMass K univ=vf K:=by
 rw [dirMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
 rfl
instance dirMass_fin (K:Type) [RCLike K]:IsFiniteMeasure (dirMass K):=
 ⟨by rw [qgu]; exact (vz K).2⟩
instance standardDir_prob (K:Type) [RCLike K]:kU (vO K):=
 ⟨by rw [vO,Measure.smul_apply,smul_eq_mul,qgu,
  ENNReal.inv_mul_cancel (vz K).1.ne' (vz K).2.ne]⟩
lemma qL.standard {ν:Measure (Row K)} (h:qL ν) :
  ν.map ratioDir=vO K:=by
 have:=h.prob
 have:=jw h.prob qby
 apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
 refine Measure.le_iff.mpr (fun s _=> ?_)
 rw [s.measure_eq_iInf_isOpen (vO K)]
 refine le_iInf fun U=>le_iInf fun hs=>le_iInf fun hU =>
  (measure_mono hs).trans ?_
 rw [vO,Measure.smul_apply,smul_eq_mul,dirMass,withDensity_apply _ hU.measurableSet]
 have hh:=mul_le_mul_right (h.qpx hU) (vf K)⁻¹
 rwa [ENNReal.inv_mul_cancel_left (vz K).1.ne' (vz K).2.ne] at hh
def joinWt (u v:Row K):ℝ:= ‖area u v‖^(2*dim K)
def unitDir (s:K):Row K:=(Real.sqrt (1+‖s‖^2))⁻¹ • ((1,s):Row K)
def slopeWt (z:Row K):=joinWt (unitDir z.1) (unitDir z.2)
lemma qbE (s:K):rowSq (unitDir s)=1:=by
 rw [unitDir,qbA,inv_pow,Real.sq_sqrt (by positivity)]
 simp only [rowSq,norm_one,one_pow]
 exact inv_mul_cancel₀ (by positivity)
lemma qpz (s:K):ratioDir (unitDir s)=s:=by
 have hp:0 < Real.sqrt (1+‖s‖^2):=by positivity
 simp only [ratioDir,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,
  mul_one,RCLike.ofReal_inv]
 have hn:=RCLike.ofReal_ne_zero (K:=K) |>.mpr hp.ne'
 field_simp
lemma qaj:Continuous (unitDir (K:=K)):=by
 have hh:Continuous (fun s:K=>(Real.sqrt (1+‖s‖^2))⁻¹):=
  Continuous.inv₀ (by fun_prop) (fun _=>by positivity)
 exact hh.smul (continuous_const.prodMk continuous_id)
lemma qcJ:Continuous (slopeWt (K:=K)):=by
 unfold slopeWt joinWt
 simp only [core37b_area_apply]
 have hs:Continuous (fun z:Row K=>unitDir z.1):=qaj.comp continuous_fst
 have ht:Continuous (fun z:Row K=>unitDir z.2):=qaj.comp continuous_snd
 exact ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)).norm.pow _
lemma qhc (u v:Row K):0≤ joinWt u v:=kL (kh _) _
lemma qnB {u v:Row K} (hu:rowSq u=1) (hv:rowSq v=1) :
  joinWt u v≤1:=by
 have h:=qcQ u v
 rw [hu,hv,one_mul,rowSq,qiT] at h
 have hh : ‖area u v‖ ≤ 1:=by nlinarith [sq_nonneg ‖(turn u v).1‖]
 exact pow_le_one₀ (kh _) hh
lemma qqL (z:Row K):slopeWt z≤1:=
 qnB (qbE _) (qbE _)
lemma qiz (z:Row K) :
  slopeWt z = ‖z.1-z.2‖^(2*dim K)*(rootRad z.1^2*rootRad z.2^2):=by
 let a:=(Real.sqrt (1+‖z.1‖^2))⁻¹
 let b:=(Real.sqrt (1+‖z.2‖^2))⁻¹
 have ha:0 < a:=by unfold a; positivity
 have hb:0 < b:=by unfold b; positivity
 have he:area (unitDir z.1) (unitDir z.2)=(a:K)*(b:K)*(z.2-z.1):=by
  simp only [core37b_area_apply,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,a,b]
  ring
 rw [slopeWt,joinWt,he,norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,
  abs_of_pos ha,abs_of_pos hb,norm_sub_rev,mul_pow,mul_pow]
 rw [kP 2 (dim K),pow_mul a,pow_mul b]
 simp only [a,b,inv_pow,rootRad]
 ring
lemma qqK (z:Row K) :
  kV (slopeWt z)=jac z.1 z.2 *
   (radial (dim K) z.1*radial (dim K) z.2):=by
 rw [qiz,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
  jac,qcB,qcB]
lemma qps (s:K) :
  radial (2*dim K) s=radial (dim K) s^2:=by
 rw [radial,radial,kP 2,pow_mul,←inv_pow,ENNReal.ofReal_pow (by positivity)]
def pairLaw (μ:Measure K) (a:ℝ):=
 (μ.prod μ).withDensity (fun z=>kV (a*slopeWt z))
def vJ (K:Type) [RCLike K]:=
 kV (beta K+1)*((vf K)⁻¹*(vf K)⁻¹)
lemma qoI (K:Type) [RCLike K]:qe (vJ K):=by
 have hr:=(vz K).inv
 exact qe.mul ⟨ENNReal.ofReal_pos.mpr (by linarith [jc K]),ENNReal.ofReal_lt_top⟩
  (hr.mul hr)
lemma qoQ (K:Type) [RCLike K] :
  pairLaw (vO K) (beta K+1)=qW K (vJ K):=by
 have hr:Measurable (radial (K:=K) (dim K)):=by unfold radial; fun_prop
 have hm:Measurable (fun z:Row K=>kV ((beta K+1)*slopeWt z)):=
  (measurable_const.mul qcJ.measurable).ennreal_ofReal
 unfold pairLaw vO
 rw [Measure.prod_smul_left,Measure.prod_smul_right,dirMass,prod_withDensity hr hr,
  withDensity_smul_measure,withDensity_smul_measure,
  ←withDensity_mul _ (show Measurable (fun z:Row K=>radial (dim K) z.1*radial (dim K) z.2) from (hr.comp measurable_fst).mul (hr.comp measurable_snd)) hm,
  ←withDensity_smul' _ _ (vz K).inv.2.ne,
  ←withDensity_smul' _ _ (vz K).inv.2.ne]
 unfold qW
 apply withDensity_congr_ae
 filter_upwards with z
 simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,qeN,vJ,
  ENNReal.ofReal_mul (show 0≤ beta K+1 by linarith [jc K]),qqK,qps]
 ring
lemma qrE {X:Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] {m:ℕ→ Measure X} {μ:Measure X}
  (hm : ∀ i,kU (m i))
  (h : ∀ f:BoundedContinuousFunction X ℝ,
   Tendsto (fun i=> ∫ x,f x ∂m i) atTop (𝓝 (∫ x,f x ∂μ))) :
  Weak atTop m μ:=by
 have hp:kU μ:=by
  have ht:=h 1
  have : ∀ i,kU (m i):=hm
  change Tendsto (fun i=> ∫ _:X,(1:ℝ) ∂m i) atTop (𝓝 (∫ _:X,(1:ℝ) ∂μ)) at ht
  simp only [integral_const,smul_eq_mul,mul_one,
   probReal_univ] at ht
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp (tendsto_nhds_unique ht tendsto_const_nhds)⟩
 exact ⟨hm,hp,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h⟩
lemma qhL (μ:Measure K) {a:ℝ} (ha:0≤ a) (f:Row K→ℝ) :
  ∫ z,f z ∂pairLaw μ a=a * ∫ z,slopeWt z*f z ∂μ.prod μ:=by
 have hm:Measurable (fun z:Row K=>kV (a*slopeWt z)):=
  (measurable_const.mul qcJ.measurable).ennreal_ofReal
 rw [pairLaw,integral_withDensity_eq_integral_toReal_smul hm
  (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top),←integral_const_mul]
 apply integral_congr_ae
 filter_upwards with z
 rw [ENNReal.toReal_ofReal (kE ha (show 0≤ slopeWt z from qhc _ _)),smul_eq_mul,ks]
lemma Weak.pair {μ:ℕ→ Measure K} {P:Measure K} (h:Weak atTop μ P)
  {a:ℕ→ℝ} {b:ℝ} (ha : ∀ i,0≤ a i) (ht:Tendsto a atTop (𝓝 b))
  (hp : ∀ i,kU (pairLaw (μ i) (a i))) :
  Weak atTop (fun i=>pairLaw (μ i) (a i)) (pairLaw P b):=by
 apply qrE hp
 intro f
 have hb:=ge_of_tendsto ht (Eventually.of_forall ha)
 have hf (z:Row K) : ‖slopeWt z*f z‖ ≤ ‖f‖:=by
  rw [norm_mul,ky,abs_of_nonneg (show 0≤ slopeWt z from qhc _ _)]
  exact (mul_le_of_le_one_left (kh _) (qqL _)).trans (f.norm_coe_le_norm _)
 let F:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>slopeWt z*f z)
  (qcJ.mul f.continuous) ‖f‖ hf
 simp only [qhL _ (ha _),qhL _ hb]
 exact ht.mul ((h.prod h).test F)
set_option maxHeartbeats 2000000 in
lemma Weak.qrd {μ:ℕ→ Measure (Row K)} {P:Measure (Row K)}
  (h:Weak atTop μ P) (hu : ∀ i, ∀ᵐ z ∂μ i,rowSq z=1)
  {f:Row K→ℝ} (hf:Continuous f) :
  Tendsto (fun i=> ∫ z,f z ∂μ i) atTop (𝓝 (∫ z,f z ∂P)):=by
 obtain ⟨C,hC⟩:=(qak K).exists_bound_of_continuousOn hf.continuousOn
 have hp:0≤ C:=(kh _).trans (hC (1,0) (by simp [rowSq]))
 let g:=fun z=> max (-C) (min C (f z))
 have hg:Continuous g:=continuous_const.max (continuous_const.min hf)
 have hb (z:Row K) : ‖g z‖ ≤ C:=by
  rw [ky,kN]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
 have he (q:Measure (Row K)) (hu' : ∀ᵐ z ∂q,rowSq z=1) :
   (∫ z,g z ∂q) = ∫ z,f z ∂q:=by
  apply integral_congr_ae
  filter_upwards [hu'] with z hz
  have hh:=kN.mp (hC z hz)
  exact (congrArg (max (-C)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
 have ht:Tendsto (fun i=> ∫ z,g z ∂μ i) atTop (𝓝 (∫ z,g z ∂P)):=
  h.test (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb)
 have hP : ∀ᵐ z ∂P,rowSq z=1:=h.support (qak K).isClosed (Eventually.of_forall hu)
 simpa only [he _ hP,he _ (hu _)] using ht
def qq.value (T:qq K) (s:K):=T.gain (unitDir s)
def vy (m:ℕ→ Measure K):=
 ∀ T:qq K, ∀ ε:ℝ,0 < ε → ∀ᶠ i in atTop, ∫ s,T.value s ∂m i≤ε
lemma vy.angular {m:ℕ→ Measure K}
  (h:vy m) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop)
  {P:Measure (Row K)} (hw:Weak atTop (fun i=>(m (φ i)).map unitDir) P) :
  qL P:=by
 have hu (i:ℕ) : ∀ᵐ z ∂(m (φ i)).map unitDir,rowSq z=1:=by
  rw [ae_map_iff qaj.measurable.aemeasurable (qak K).measurableSet]
  exact Eventually.of_forall qbE
 refine ⟨hw.limit,hw.support (qak K).isClosed (Eventually.of_forall hu),?_⟩
 intro T
 by_contra! hpos
 have hl:=hw.qrd hu T.qdS
 have hn:=hφ.eventually (h T _ (half_pos hpos))
 obtain ⟨i,hi,hi'⟩:=(hn.and (hl.eventually_const_lt (half_lt_self hpos))).exists
 rw [integral_map qaj.measurable.aemeasurable T.qdS.aestronglyMeasurable] at hi'
 exact hi'.not_ge hi
lemma vy.converge {m:ℕ→ Measure K} (h:vy m)
  (hp : ∀ i,kU (m i)) :
  Weak atTop m (vO K):=by
 refine ⟨hp,inferInstance,tendsto_of_subseq_tendsto ?_⟩
 intro ns hns
 obtain ⟨P,ms,hms,hw⟩:=qfd
  (fun i=>jw (hp (ns i)) qaj.measurable) (qak K) (by
   intro i
   simp only [mem_ofPred_eq]
   rw [ae_map_iff qaj.measurable.aemeasurable (qak K).measurableSet]
   exact Eventually.of_forall qbE)
 have ha:=h.angular (hns.comp hms.tendsto_atTop) hw
 have hl:=hw.map qby (ha.qhz.mono fun _ hx=>qpu hx)
 have he:ratioDir ∘ unitDir (K:=K)=id:=funext qpz
 simp only [Function.comp_apply,Measure.map_map qby qaj.measurable,he,
  Measure.map_id,ha.standard] at hl
 exact ⟨ms,hl.tendsto⟩
lemma vy.qoO {m μ:ℕ→ Measure K} (h:vy m)
  (hp : ∀ i,kU (m i)) (hp' : ∀ i,kU (μ i))
  (hb:Below atTop m μ) {a:ℕ→ℝ} (ha : ∀ i,0≤ a i)
  (ht:Tendsto a atTop (𝓝 (beta K+1)))
  (hm : ∀ i,kU (pairLaw (μ i) (a i))) :
  Weak atTop (fun i=>pairLaw (μ i) (a i)) (qW K (vJ K)):=by
 rw [←qoQ]
 exact ((h.converge hp).qcw hb hp').pair ha ht hm
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
def gaugeQ (b:K) (r:ℝ) (t:K):=r+r⁻¹ * ‖t-b‖^2
def gaugeZ (b:K) (r:ℝ) (t:K):=r - r⁻¹ * ‖t-b‖^2
def gaugeX (b t:K):=2*RCLike.re (t-b)
def gaugeY (b t:K):=2*RCLike.im (t-b)
lemma qcZ (b:K) {r:ℝ} (hr:0 < r) (t:K):r≤ gaugeQ b r t:=
 le_add_of_nonneg_right (kE (inv_pos.mpr hr).le (sq_nonneg _))
lemma vP (b:K) {r:ℝ} (hr:0 < r) (t:K):0 < gaugeQ b r t:=
 hr.trans_le (qcZ _ hr _)
lemma qdT (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  gaugeQ b r t=r*(1+‖r⁻¹ • (t-b)‖^2):=by
 rw [gaugeQ,norm_smul,ky,mul_pow,sq_abs]
 field_simp
lemma qdU (b:K) {r:ℝ} (hr:0 < r) (t u:K) :
  2*‖t-u‖^2=gaugeQ b r t*gaugeQ b r u - gaugeX b t*gaugeX b u -
   gaugeY b t*gaugeY b u - gaugeZ b r t*gaugeZ b r u:=by
 simp only [gaugeQ,gaugeX,gaugeY,gaugeZ,RCLike.norm_sq_eq_def,map_sub]
 field_simp
 ring
lemma qmY (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  gaugeQ b r t^2=gaugeX b t^2+gaugeY b t^2+gaugeZ b r t^2:=by
 have h:=qdU b hr t t
 rw [sub_self,norm_zero] at h
 linarith only [h]
lemma qqC (b v t:K) (r x:ℝ) :
  gaugeQ (b+x•v) r t =
   gaugeQ b r t+r⁻¹*(-2*RCLike.re (conj v*(t-b))*x + ‖v‖^2*x^2):=by
 simp only [gaugeQ,RCLike.norm_sq_eq_def,map_sub,map_add,RCLike.smul_re,RCLike.smul_im,
  RCLike.mul_re,RCLike.conj_re,RCLike.conj_im]
 ring
lemma qmX (b v t:K) (r:ℝ) :
  HasDerivAt (fun x:ℝ=>gaugeQ (b+x•v) r t)
   (-r⁻¹*(2*RCLike.re (conj v*(t-b)))) 0:=by
 simp only [qqC]
 convert! (hasDerivAt_const (0:ℝ) (gaugeQ b r t)).add
  ((((hasDerivAt_id' (0:ℝ)).const_mul (-2*RCLike.re (conj v*(t-b)))).add
   (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul (‖v‖^2))).const_mul r⁻¹) using 1
 norm_num
lemma qqi (b t:K) {r:ℝ} (hr:0 < r) :
  HasDerivAt (fun x:ℝ=>gaugeQ b x t) (r⁻¹*gaugeZ b r t) r:=by
 convert! (hasDerivAt_id' r).add
  (((hasDerivAt_id' r).inv hr.ne').mul_const (‖t-b‖^2)) using 1
 unfold gaugeZ
 field_simp
 ring
structure Cloud (Ω:Type*) (K:Type) where
 s:Finset Ω
 w:Ω→ℝ
 t:Ω→ K
namespace Cloud
variable (C:Cloud Ω K)
def total (f:K→ℝ):=∑ i∈C.s,C.w i*f (C.t i)
def cost (b:K) (r:ℝ):=C.total (fun t=>gaugeQ b r t^dim K)
def pairCost:=C.total (fun t=>C.total (fun u=> ‖t-u‖^(2*dim K)))
def vs (b:K) (r:ℝ):=
 ∀ b':K, ∀ r':ℝ,0 < r'→ C.cost b r≤ C.cost b' r'
def qaZ (b:K) (r:ℝ):=
 C.total (fun t=>gaugeQ b r t^(dim K-1)*gaugeX b t)=0 ∧
 C.total (fun t=>gaugeQ b r t^(dim K-1)*gaugeY b t)=0 ∧
 C.total (fun t=>gaugeQ b r t^(dim K-1)*gaugeZ b r t)=0
end Cloud
namespace Cloud
variable {C:Cloud Ω K} {b:K} {r:ℝ}
lemma qiN {f:K→ℝ→ℝ} {g:K→ℝ} {a d:ℝ}
  (hd:d≠0) (h:IsLocalMin (fun x=>C.total (fun t=>f t x^dim K)) a)
  (hf : ∀ t,HasDerivAt (f t) (d*g t) a) :
  C.total (fun t=>f t a^(dim K-1)*g t)=0:=by
 have ht:=h.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=C.s)
  (fun i _=>((hf (C.t i)).fun_pow (dim K)).const_mul (C.w i)))
 apply (mul_eq_zero.mp (show beta K*d*C.total
  (fun t=>f t a^(dim K-1)*g t)=0 from ?_)).resolve_left
  (mul_ne_zero (jc K).ne' hd)
 rw [←ht,total,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 unfold beta
 ring
lemma vs.balanced (h:C.vs b r) (hr:0 < r):C.qaZ b r:=by
 have hs (v:K) :
   C.total (fun t=>gaugeQ b r t^(dim K-1)*(2*RCLike.re (conj v*(t-b))))=0:=by
  have hm:IsLocalMin (fun x:ℝ=>C.cost (b+x•v) r) 0:=by
   filter_upwards with x
   simp only [zero_smul,add_zero]
   exact h _ _ hr
  simpa only [zero_smul,add_zero] using
   (qiN (C:=C) (f:=fun t x=>gaugeQ (b+x•v) r t)
     (g:=fun t=>2*RCLike.re (conj v*(t-b)))
     (neg_ne_zero.mpr (inv_ne_zero hr.ne')) hm (fun t=>qmX b v t r))
 refine ⟨?_,?_,?_⟩
 ·simpa only [gaugeX,map_one,one_mul] using hs 1
 ·simpa only [gaugeY,RCLike.conj_I,neg_mul,map_neg,RCLike.I_mul_re,neg_neg]
   using hs RCLike.I
 have hm:IsLocalMin (fun x:ℝ=>C.cost b x) r:=by
  filter_upwards [lt_mem_nhds hr] with x hx
  exact h _ _ hx
 exact qiN (C:=C) (f:=fun t x=>gaugeQ b x t) (g:=gaugeZ b r)
  (inv_ne_zero hr.ne') hm (fun t=>qqi b t hr)
variable (C)
def duo (f:K→ K→ℝ):=C.total (fun t=>C.total (f t))
omit [RCLike K] in
lemma qgz (f g:K→ K→ℝ) :
  C.duo (fun t u=>f t u - g t u)=C.duo f - C.duo g:=by
 simp only [duo,total,mul_sub,Finset.sum_sub_distrib]
omit [RCLike K] in
lemma qgy (f g:K→ K→ℝ) :
  C.duo (fun t u=>f t u+g t u)=C.duo f+C.duo g:=by
 simp only [duo,total,mul_add,Finset.sum_add_distrib]
omit [RCLike K] in
lemma qcg (a:ℝ) (f:K→ K→ℝ) :
  C.duo (fun t u=>a*f t u)=a*C.duo f:=by
 simp only [duo,total,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
omit [RCLike K] in
lemma jN (f:K→ℝ) :
  C.duo (fun t u=>f t*f u)=C.total f^2:=by
 simp only [duo,total,sq,Finset.sum_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
end Cloud
namespace Cloud
variable {C:Cloud Ω K} {b:K} {r:ℝ}
omit [RCLike K] in
lemma qnp (X Y Z:K→ℝ) (C:Cloud Ω K) :
  C.total (fun t=>X t^2+Y t^2+Z t^2)^2 ≤
   3*C.duo (fun t u=>(X t*X u+Y t*Y u+Z t*Z u)^2):=by
 have he (t u:K):(X t*X u+Y t*Y u+Z t*Z u)^2 =
   X t^2*X u^2+Y t^2*Y u^2+Z t^2*Z u^2 +
   2*((X t*Y t)*(X u*Y u)+(Y t*Z t)*(Y u*Z u)+(X t*Z t)*(X u*Z u)):=by ring
 have ha:C.total (fun t=>X t^2+Y t^2+Z t^2) =
   C.total (fun t=>X t^2)+C.total (fun t=>Y t^2)+C.total (fun t=>Z t^2):=by
  simp only [total,mul_add,Finset.sum_add_distrib]
 simp only [he,ha,qgy,qcg]
 rw [jN C (fun t=>X t^2),jN C (fun t=>Y t^2),jN C (fun t=>Z t^2),
  jN C (fun t=>X t*Y t),jN C (fun t=>Y t*Z t),jN C (fun t=>X t*Z t)]
 nlinarith only [sq_nonneg (C.total (fun t=>X t^2) - C.total (fun t=>Y t^2)),
  sq_nonneg (C.total (fun t=>Y t^2) - C.total (fun t=>Z t^2)),
  sq_nonneg (C.total (fun t=>X t^2) - C.total (fun t=>Z t^2)),
  sq_nonneg (C.total (fun t=>X t*Y t)),sq_nonneg (C.total (fun t=>Y t*Z t)),
  sq_nonneg (C.total (fun t=>X t*Z t))]
lemma qaZ.one (h:C.qaZ b r) (hr:0 < r) (hd:dim K=1) :
  C.cost b r^2=2*C.pairCost:=by
 obtain ⟨hx,hy,hz⟩:=h
 simp only [hd,Nat.sub_self,pow_zero,one_mul] at hx hy hz
 unfold cost pairCost
 rw [hd,mul_one]
 change _=2*C.duo (fun t u=> ‖t-u‖^2)
 rw [←qcg]
 simp only [qdU b hr,pow_one,qgz,jN,hx,hy,hz,ne_eq,OfNat.ofNat_ne_zero,
  not_false_eq_true,zero_pow,sub_zero]
lemma qaZ.two (h:C.qaZ b r) (hr:0 < r) (hd:dim K=2) :
  C.cost b r^2≤3*C.pairCost:=by
 obtain ⟨hx,hy,hz⟩:=h
 simp only [hd,show (2:ℕ)-1=1 from rfl,pow_one] at hx hy hz
 let Q:=gaugeQ b r
 let X:=gaugeX b
 let Y:=gaugeY b
 let Z:=gaugeZ b r
 have hh (t u:K):4*‖t-u‖^4 =
   Q t^2*Q u^2+(X t*X u+Y t*Y u+Z t*Z u)^2 -
   2*((Q t*X t)*(Q u*X u)+(Q t*Y t)*(Q u*Y u)+(Q t*Z t)*(Q u*Z u)):=by
  have he:2*‖t-u‖^2=Q t*Q u-X t*X u-Y t*Y u-Z t*Z u:=qdU b hr _ _
  linarith only [congrArg (fun x:ℝ=>x^2) he]
 have he:4*C.pairCost =
   C.total (fun t=>Q t^2)^2 +
     C.duo (fun t u=>(X t*X u+Y t*Y u+Z t*Z u)^2):=by
  rw [pairCost,hd,show (2:ℕ)*2=4 from rfl]
  change 4*C.duo (fun t u=> ‖t-u‖^4)=_
  rw [←qcg]
  simp only [hh,qgz,qgy,qcg]
  rw [jN C (fun t=>Q t^2),jN C (fun t=>Q t*X t),jN C (fun t=>Q t*Y t),
   jN C (fun t=>Q t*Z t)]
  simp [Q,X,Y,Z,hx,hy,hz]
 have hi:=qnp X Y Z C
 have hQ (t):X t^2+Y t^2+Z t^2=Q t^2:=(qmY b hr t).symm
 simp only [hQ] at hi
 rw [cost,hd]
 change C.total (fun t=>Q t^2)^2≤_
 linarith only [hi,he]
lemma vs.bound (h:C.vs b r) (hr:0 < r) :
  C.cost b r^2≤(beta K+1)*C.pairCost:=by
 have hh:=h.balanced hr
 unfold beta
 rcases jA K with hd | hd
 ·rw [hh.one hr hd,hd]; norm_num
 rw [hd,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]
 exact hh.two hr hd
end Cloud
namespace Cloud
variable (C:Cloud Ω K)
def extra (ε:ℝ) (x:K):Cloud (Option Ω) K where
 s:=insert none (C.s.image some)
 w:=fun a=>Option.elim a ε C.w
 t:=fun a=>Option.elim a x C.t
def padded (ε:ℝ):=(C.extra ε 0).extra ε 1
omit [RCLike K] in
lemma qck (ε:ℝ) (x:K) (f:K→ℝ) :
  (C.extra ε x).total f=ε*f x+C.total f:=by
 unfold total
 simp only [extra,Finset.sum_insert (show none ∉ C.s.image some by simp),
  Finset.sum_image (show InjOn (@some Ω) ↑C.s from fun _ _ _ _=>Option.some.inj)]
 rfl
lemma qoH (ε:ℝ) (f:K→ℝ) :
  (C.padded ε).total f=C.total f+ε*f 0+ε*f 1:=by
 rw [padded,qck,qck]
 ring
omit [RCLike K] in
lemma qrl (f g:K→ℝ) :
  C.total (fun t=>f t+g t)=C.total f+C.total g:=by
 simp only [total,mul_add,Finset.sum_add_distrib]
omit [RCLike K] in
lemma qrm (a:ℝ) (f:K→ℝ) :
  C.total (fun t=>a*f t)=a*C.total f:=by
 simp only [total,Finset.mul_sum]
 exact Finset.sum_congr rfl fun i _=> mul_left_comm ..
lemma qgI (ε:ℝ) (x:K) :
  (C.extra ε x).pairCost=C.pairCost +
   2*ε*C.total (fun t=> ‖t-x‖^(2*dim K)):=by
 have hn:2*dim K≠0:=by rcases jA K with h|h <;> omega
 unfold pairCost
 simp only [qck,sub_self,norm_zero,zero_pow hn,mul_zero,zero_add,qrl,qrm]
 have he:(fun u=> ‖x-u‖^(2*dim K))=fun u=> ‖u-x‖^(2*dim K):=
  funext fun u=>congrArg (fun v=>v^(2*dim K)) (norm_sub_rev x u)
 rw [he]
 ring
lemma qoG (ε:ℝ) :
  (C.padded ε).pairCost=C.pairCost +
   2*ε*(C.total (fun t=> ‖t-0‖^(2*dim K)) +
     C.total (fun t=> ‖t-1‖^(2*dim K))+ε):=by
 rw [padded,qgI,qgI,qck,zero_sub,norm_neg,norm_one,one_pow]
 ring
def qaw:= ∀ i∈C.s,0≤ C.w i
omit [RCLike K] in
lemma qrn (hn:C.qaw) {f:K→ℝ} (hf : ∀ t,0≤ f t):0≤ C.total f:=
 Finset.sum_nonneg fun i hi=>kE (hn i hi) (hf _)
omit [RCLike K] in
lemma qiO (hn:C.qaw) {f:K→ℝ} {a:ℝ}
  (hf : ∀ i∈C.s,f (C.t i)≤ a) :
  C.total f≤ a*C.total (fun _=>1):=by
 simp only [total,mul_one,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i hi
 rw [kP a]
 exact ka (hf i hi) (hn _ hi)
lemma qcb (hn:C.qaw) (b:K) {r:ℝ} (hr:0 < r):0≤ C.cost b r:=
 C.qrn hn (fun _=>kL (vP _ hr _).le _)
lemma qdC (ε:ℝ) (b:K) (r:ℝ) :
  (C.padded ε).cost b r =
   C.cost b r+ε*gaugeQ b r 0^dim K+ε*gaugeQ b r 1^dim K:=
 C.qoH _ _
end Cloud
namespace Cloud
variable {C:Cloud Ω K} {ε H:ℝ}
lemma qqG {x:ℝ} (hH:1≤ H) (hx:x^dim K≤ H):x≤ H:=by
 by_cases h:1≤ x
 ·exact (le_self_pow₀ h (by rcases jA K with h|h <;> omega)).trans hx
 exact (le_of_not_ge h).trans hH
private theorem bounds_at {b:K} {r:ℝ} (hH:1≤ H) (hr:0 < r)
  (hz:gaugeQ b r 0≤ H) (ho:gaugeQ b r 1≤ H) :
  ‖b‖ ≤ H∧(4*H)⁻¹≤ r∧r≤ H:=by
 have hr':=(qcZ _ hr _).trans hz
 have hs (t:K) (ht:gaugeQ b r t≤ H) : ‖t-b‖^2≤ H*r:=by
  have hh:=(le_add_of_nonneg_left hr.le).trans ht
  rw [inv_mul_le_iff₀ hr,kP] at hh
  exact hh
 have h₀:=hs 0 hz
 rw [zero_sub,norm_neg] at h₀
 have h₁:=hs 1 ho
 have hn:=norm_le_insert b (1:K)
 rw [norm_one,norm_sub_rev] at hn
 refine ⟨by nlinarith,?_,hr'⟩
 rw [inv_le_iff_one_le_mul₀ (by linarith:0 < 4*H)]
 nlinarith [sq_nonneg (‖b‖-‖1-b‖)]
lemma coercive (hn:C.qaw) (he:0 < ε) (hH:1≤ H)
  {b:K} {r:ℝ} (hr:0 < r) (hc:(C.padded ε).cost b r≤ε*H) :
  ‖b‖ ≤ H∧(4*H)⁻¹≤ r∧r≤ H:=by
 rw [qdC] at hc
 have h₀:=kE he.le (kL (vP b hr (0:K)).le (dim K))
 have h₁:=kE he.le (kL (vP b hr (1:K)).le (dim K))
 apply bounds_at hH hr <;> apply qqG (K:=K) hH <;>
  apply (mul_le_mul_iff_right₀ he).mp <;> linarith only [hc,h₀,h₁,C.qcb hn b hr]
lemma qlz (C:Cloud Ω K) {s:Set (K × ℝ)} (h : ∀ x∈s,0 < x.2) :
  ContinuousOn (fun x=>C.cost x.1 x.2) s:=by
 unfold cost total
 apply continuousOn_finsetSum
 intro i _
 have hi:ContinuousOn (fun x:K × ℝ=>x.2⁻¹) s:=
  continuous_snd.continuousOn.inv₀ (fun x hx=>(h x hx).ne')
 unfold gaugeQ
 exact continuousOn_const.mul
  ((continuous_snd.continuousOn.add (hi.mul
   ((continuousOn_const.sub continuous_fst.continuousOn).norm.pow _))).pow _)
lemma minimize (hn:C.qaw) (he:0 < ε) (hH:1≤ H)
  (hc:(C.padded ε).cost 0 1≤ε*H) :
  ∃ (b:K) (r:ℝ),0 < r ∧ ‖b‖ ≤ H∧r≤ H∧r⁻¹≤4*H ∧
   (C.padded ε).vs b r:=by
 let s:=closedBall (0:K) H ×ˢ Icc ((4*H)⁻¹) H
 have hp:0 < (4*H)⁻¹:=inv_pos.mpr (by linarith)
 have hs:IsCompact s:=(isCompact_closedBall _ _).prod isCompact_Icc
 have hm {b:K} {r:ℝ} (hr:0 < r) (hc':(C.padded ε).cost b r≤ε*H) :
   (b,r)∈s:=by
  obtain ⟨hb,hr₁,hr₂⟩:=coercive hn he hH hr hc'
  exact ⟨mem_closedBall.mpr (by simpa using hb),hr₁,hr₂⟩
 obtain ⟨⟨b,r⟩,hx,hmin⟩:=hs.exists_isMinOn ⟨_,hm zero_lt_one hc⟩
  ((C.padded ε).qlz (fun x hx=>hp.trans_le hx.2.1))
 have hr:0 < r:=hp.trans_le hx.2.1
 refine ⟨b,r,hr,by simpa using mem_closedBall.mp hx.1,hx.2.2,?_,?_⟩
 ·simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hp hx.2.1 |>.trans_eq
   (show 1/(4*H)⁻¹=4*H by simp)
 intro a t ht
 rcases le_total ((C.padded ε).cost a t) (ε*H) with hk|hk
 ·exact hmin (hm ht hk)
 exact (hmin (hm zero_lt_one hc)).trans (hc.trans hk)
end Cloud
namespace Cloud
variable {C:Cloud Ω K} {L:ℝ}
structure jD (C:Cloud Ω K) (L:ℝ):Prop where
 large:100≤ L
 nn:C.qaw
 sum:C.total (fun _=>1)≤ L
 range : ∀ i∈C.s, ‖C.t i‖ ≤ L
lemma jD.start (h:C.jD L):C.cost 0 1≤4*L^5:=by
 have hp:1≤ L:=by linarith [h.large]
 have hs:1≤ L^2:=kG hp
 calc
  _≤(2*L^2)^2*C.total (fun _=>1):=by
   apply C.qiO h.nn
   intro i hi
   have hu:=ku (kh _) (h.range i hi) 2
   simp only [gaugeQ,inv_one,sub_zero,one_mul]
   apply (ku (by positivity:0≤1 + ‖C.t i‖^2)
     (show 1 + ‖C.t i‖^2≤2*L^2 by linarith) _).trans
   exact pow_le_pow_right₀ (by linarith) (by rcases jA K with h|h <;> omega)
  _≤(2*L^2)^2*L:=ka h.sum (sq_nonneg _)
  _=_:=by ring
lemma jD.moment (h:C.jD L) (v:K) (hv : ‖v‖ ≤ 1) :
  C.total (fun t=> ‖t-v‖^(2*dim K))≤16*L^5:=by
 have hp:1≤ L:=by linarith [h.large]
 calc
  _≤(2*L)^4*C.total (fun _=>1):=by
   apply C.qiO h.nn
   intro i hi
   have hx : ‖C.t i-v‖ ≤ 2*L:=(norm_sub_le _ _).trans (by linarith [h.range i hi])
   exact (ku (kh _) hx _).trans
     (pow_le_pow_right₀ (by linarith) (by rcases jA K with h|h <;> omega))
  _≤(2*L)^4*L:=ka h.sum (by positivity)
  _=_:=by ring
lemma jD.qhQ (h:C.jD L) :
  (C.padded ((L^8)⁻¹)).cost 0 1≤(L^8)⁻¹*L^14 ∧
  (C.padded ((L^8)⁻¹)).pairCost≤ C.pairCost+L⁻¹:=by
 have hn:=h.large
 have hp:1≤ L:=by linarith
 have ht:0 < L:=by linarith
 have hε:(L^8)⁻¹≤1:=inv_le_one_of_one_le₀ (kG hp)
 have hs:1≤ L^5:=kG hp
 constructor
 ·rw [qdC,show (L^8)⁻¹*L^14=L^6 by field_simp]
  simp only [gaugeQ,inv_one,one_mul,sub_zero,norm_zero,norm_one,one_pow,
   show (0:ℝ)^2=0 by norm_num,add_zero,mul_one]
  have h₂:((1:ℝ)+1)^dim K≤4:=by rcases jA K with hd|hd <;> norm_num [hd]
  linarith only [h.start,hε,hs,ka h₂
   (show 0≤(L^8)⁻¹ by positivity),
   kb hn (show 0≤ L^5 by positivity)]
 rw [qoG]
 apply add_le_add_right
 have he:2*(C.total (fun t=> ‖t-0‖^(2*dim K)) +
   C.total (fun t=> ‖t-1‖^(2*dim K))+(L^8)⁻¹)≤ L^7:=by
  have hq:66≤ L^2:=by nlinarith
  linarith only [h.moment 0 (by simp),h.moment 1 (by simp),hε,hs,
   kb hq (show 0≤ L^5 by positivity)]
 rw [kP 2,ks,inv_mul_le_iff₀ (by positivity)]
 convert! he using 1
 field_simp
lemma jD.center (h:C.jD L) :
  ∃ (b:K) (r:ℝ),0 < r ∧ ‖b‖ ≤ L^15∧r≤ L^15∧r⁻¹≤ L^15 ∧
   C.cost b r^2≤(beta K+1)*(C.pairCost+L⁻¹):=by
 have hn:=h.large
 have hp:1≤ L:=by linarith
 have ht:0 < L:=by linarith
 have he:0 < (L^8)⁻¹:=by positivity
 obtain ⟨b,r,hr,hb,hr₁,hr₂,ho⟩:=minimize h.nn he (kG hp) h.qhQ.1
 have hs:L^14≤ L^15:=pow_le_pow_right₀ hp (by decide)
 refine ⟨b,r,hr,hb.trans hs,hr₁.trans hs,hr₂.trans ?_,?_⟩
 ·rw [pow_succ L 14,kP (L^14) L]
  exact kb (by linarith) (by positivity)
 have hc:C.cost b r≤(C.padded ((L^8)⁻¹)).cost b r:=by
  rw [qdC]
  exact (le_add_of_nonneg_right (kE he.le
   (kL (vP _ hr _).le _))).trans (le_add_of_nonneg_right
   (kE he.le (kL (vP _ hr _).le _)))
 exact (ku (C.qcb h.nn b hr) hc _).trans
  ((ho.bound hr).trans (ka h.qhQ.2
   (by linarith [jc K])))
end Cloud
end qa.qc
end
section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X:Type*} [MeasurableSpace X]
def slack (x:ℝ):=x - 1 - log x
def shortage (x:ℝ):=max (1-x) 0
lemma qbC {x:ℝ} (hx:0 < x):0≤ slack x:=
 kS.mpr (log_le_sub_one_of_pos hx)
lemma qix {x:ℝ} (hx:0 < x):(√x-1)^2≤ slack x:=by
 have h:=log_le_sub_one_of_pos (sqrt_pos.mpr hx)
 rw [log_sqrt hx.le] at h
 unfold slack
 linarith only [h,sq_sqrt hx.le]
lemma qqE {x:ℝ} (hx:0 < x):shortage x^2≤4*slack x:=by
 have h:=qix hx
 unfold shortage
 rcases le_total 1 x with hl|hl
 ·rw [max_eq_right (by linarith)]
  linarith [qbC hx]
 rw [max_eq_left (by linarith)]
 have hh:1 - x≤2*(1 - √x):=by
  linarith only [sq_sqrt hx.le,sq_nonneg (√x-1)]
 linarith only [ku (kS.mpr hl) hh 2,h]
lemma qeM (x:ℝ):0≤ shortage x:=le_max_right _ _
lemma qkj (x:ℝ):1≤ x+shortage x:=by
 linarith [show 1-x≤ shortage x from le_max_left _ _]
lemma qqI {x:ℕ→ℝ} (hx : ∀ i,0 < x i)
  (h:Tendsto (fun i=>slack (x i)) atTop (𝓝 0)) :
  Tendsto x atTop (𝓝 1):=by
 have hs:Tendsto (fun i=> √(x i)) atTop (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_lt_const (sq_pos_of_pos hε)] with i hi
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact (qix (hx i)).trans_lt hi)
 simpa only [sq_sqrt (hx _).le,one_pow] using hs.pow 2
variable (p:Law Ω)
def draw (f:Ω→ X):Measure X:=p.mix (fun x=>Measure.dirac (f x))
instance draw_prob (f:Ω→ X):kU (p.draw f):=
 p.qbv (fun _ _=>inferInstance)
lemma qmb (f:Ω→ X) [MeasurableSingletonClass X] (g:X→ℝ) :
  ∫ x,g x ∂p.draw f=p.avg (fun x=>g (f x)):=by
 rw [draw,qeh _ (fun x=>Measure.dirac (f x)) g (fun _ _=>integrable_dirac (by simp))]
 simp only [integral_dirac]
lemma qgx (f:Ω→ X) [MeasurableSingletonClass X] (g:X→ℝ≥0∞) :
  ∫⁻ x,g x ∂p.draw f = ∑ x∈p.space,kV (p.wt x)*g (f x):=by
 rw [draw,qei]
 simp only [lintegral_dirac]
lemma qkC (f:Ω→ℝ):p.avg f^2≤ p.avg (fun x=>f x^2):=by
 have hh:=p.qbi (f:=fun x=>f x^2 - (2*p.avg f)*f x+p.avg f^2)
  (fun x _=>by linarith [sq_nonneg (f x - p.avg f)])
 rw [qQ,qR,vg,qw] at hh
 linarith
lemma qkA {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) :
  p.avg (fun x=>shortage (w x))≤2 * √(p.avg (fun x=>slack (w x))):=by
 have he:=p.jK (f:=fun x=>shortage (w x)^2) (g:=fun x=>4*slack (w x))
  (fun x hx=>qqE (hw x hx))
 rw [p.vg] at he
 have hn:=p.qbi (f:=fun x=>slack (w x)) (fun x hx=>qbC (hw x hx))
 apply le_of_sq_le_sq _ (by positivity)
 rw [mul_pow,Real.sq_sqrt hn]
 linarith [p.qkC (fun x=>shortage (w x))]
end qa.Law
namespace qa.Law
variable {Ω X:Type*} [MeasurableSpace X]
variable (p:Law Ω)
lemma qhs {m:Ω→ Measure X}
  (hm : ∀ x∈p.space,kU (m x)) {w:Ω→ℝ}
  (hw : ∀ x∈p.space,0≤ w x) (s:Set X) :
  p.mix m s≤(∑ x∈p.space,kV (p.wt x*w x)*m x s) +
   kV (p.avg (fun x=>shortage (w x))):=by
 rw [jP,avg,ENNReal.ofReal_sum_of_nonneg (fun x hx =>
  kE (p.pos _ hx).le (qeM _)),←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro x hx
 have:=hm x hx
 have hp:=(p.pos x hx).le
 have hh:=ENNReal.ofReal_le_ofReal (ka (qkj (w x)) hp)
 rw [mul_one,mul_add,ENNReal.ofReal_add (kE hp (hw x hx))
  (kE hp (qeM _))] at hh
 refine (mul_le_mul_left hh (m x s)).trans ?_
 rw [add_mul]
 exact add_le_add_right (mul_le_of_le_one_right bot_le (prob_le_one)) _
lemma qhw {m:Ω→ Measure X}
  (hm : ∀ x∈p.space,kU (m x)) {w:Ω→ℝ}
  (hw : ∀ x∈p.space,0 < w x) (s:Set X) :
  p.mix m s≤(∑ x∈p.space,kV (p.wt x*w x)*m x s) +
   kV (2 * √(p.avg (fun x=>slack (w x)))):=
 (p.qhs hm (fun _ hx=>(hw _ hx).le) s).trans
  (add_le_add_right (ENNReal.ofReal_le_ofReal (p.qkA hw)) _)
lemma qap {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x):0 < p.avg w:=
 Finset.sum_pos (fun x hx=>kF (p.pos x hx) (hw x hx)) p.nonempty
lemma qkB {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) :
  p.avg (fun x=>slack (w x/p.avg w)) =
   log (p.avg w) - p.avg (fun x=>log (w x)):=by
 have hp:=p.qap hw
 have he:p.avg (fun x=>log (w x/p.avg w))=p.avg (fun x=>log (w x)-log (p.avg w)):=
  p.jo fun x hx=>log_div (hw x hx).ne' hp.ne'
 unfold slack
 rw [qR,he,qR,qR,vR,qw,qw,div_self hp.ne']
 ring
def tilt (w:Ω→ℝ) (hw : ∀ x∈p.space,0 < w x):Law Ω where
 space:=p.space
 wt x:=p.wt x*(w x/p.avg w)
 pos x hx:=kF (p.pos x hx) (div_pos (hw _ hx) (p.qap hw))
 total:=by
  change p.avg (fun x=>w x/p.avg w)=1
  rw [vR,div_self (p.qap hw).ne']
lemma qmd (f:Ω→ X) {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) (s:Set X) :
  p.draw f s≤(p.tilt w hw).draw f s +
   kV (2 * √(log (p.avg w) - p.avg (fun x=>log (w x)))):=by
 rw [←qkB _ hw,draw,draw,jP (p.tilt w hw)]
 exact p.qhw (fun x _=>inferInstance)
  (fun x hx=>div_pos (hw x hx) (p.qap hw)) s
lemma qfT {m n:ℕ→ Measure X} {e:ℕ→ℝ} (he:Tendsto e atTop (𝓝 0))
  (h : ∀ i, ∀ s:Set X,MeasurableSet s →
   m i s≤ n i s+kV (2 * √(e i))) :
  qa.qc.Below atTop m n:=by
 refine ⟨_,?_,Eventually.of_forall h⟩
 simpa only [Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using
  ENNReal.tendsto_ofReal (he.sqrt.const_mul 2)
end qa.Law
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
structure qh (K:Type) [RCLike K] where
 p:Law K
 a:K→ℝ
 pos : ∀ t∈p.space,0 < a t
 b:K
 r:ℝ
 scale:0 < r
def angle (b:K) (r:ℝ) (t:K):=r⁻¹ • (t-b)
lemma qdq (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  b+(↑r:K)*angle b r t=t:=by
 rw [angle,←RCLike.real_smul_eq_coe_mul,smul_inv_smul₀ hr.ne',add_sub_cancel]
lemma qkw (b:K) {r:ℝ} (hr:0 < r) (t u:K) :
  gaugeQ b r t^dim K*gaugeQ b r u^dim K *
   slopeWt (angle b r t,angle b r u) = ‖t-u‖^(2*dim K):=by
 have hs : ‖angle b r t - angle b r u‖ = r⁻¹ * ‖t-u‖:=by
  rw [angle,angle,←smul_sub,sub_sub_sub_cancel_right,norm_smul,ky,
   abs_of_pos (inv_pos.mpr hr)]
 rw [qiz,hs,qcC,qcC,qdT _ hr,qdT _ hr]
 simp only [angle,mul_pow,inv_pow,pow_mul]
 have ht:0 < 1 + ‖r⁻¹ • (t-b)‖^2:=by positivity
 have hu:0 < 1 + ‖r⁻¹ • (u-b)‖^2:=by positivity
 field_simp
 ring
namespace qh
variable (D:qh K)
def s:=angle D.b D.r
def q:=gaugeQ D.b D.r
def weight (t:K):=D.a t*D.q t^dim K
def B:=D.p.avg D.weight
def coef (t:K):=D.p.wt t*D.a t
def cross (t u:K):=D.coef t*D.coef u * ‖t-u‖^(2*dim K)
def mass:= ∑ t∈D.p.space, ∑ u∈D.p.space,D.cross t u
lemma q_pos (t:K):0 < D.q t:=vP _ D.scale _
lemma jv (t:K) (ht:t∈D.p.space):0 < D.weight t:=
 kF (D.pos t ht) (pow_pos (D.q_pos _) _)
lemma B_pos:0 < D.B:=D.p.qap D.jv
lemma qdB (t:K) (ht:t∈D.p.space):0 < D.coef t:=
 kF (D.p.pos _ ht) (D.pos _ ht)
lemma qbk {t u:K} (ht:t∈D.p.space) (hu:u∈D.p.space) :
  0≤ D.cross t u:=
 kE (kE (D.qdB _ ht).le (D.qdB _ hu).le)
  (kL (kh _) _)
lemma qbt:0≤ D.mass:=
 Finset.sum_nonneg (fun _ ht=>Finset.sum_nonneg (fun _ hu=>D.qbk ht hu))
def original:=D.p.draw D.s
def changed:=(D.p.tilt D.weight D.jv).draw D.s
instance original_prob:kU D.original:=Law.draw_prob _ _
instance changed_prob:kU D.changed:=Law.draw_prob _ _
def factor:=D.B^2/D.mass
def pairs:=if 0 < D.mass then pairLaw D.changed D.factor
 else Measure.dirac ((0,1):Row K)
lemma qmD:0≤ D.factor:=kT (sq_nonneg _) D.qbt
lemma qmv {t u:K} (hm:0 < D.mass) :
  D.mass*((D.p.tilt D.weight D.jv).wt t *
   ((D.p.tilt D.weight D.jv).wt u*(D.factor*slopeWt (D.s t,D.s u)))) =
  D.cross t u:=by
 have hb:=D.B_pos
 have he:D.q t^dim K*D.q u^dim K*slopeWt (D.s t,D.s u) = ‖t-u‖^(2*dim K):=
  qkw D.b D.scale _ _
 change D.mass*(D.p.wt t*(D.weight t/D.B) *
  (D.p.wt u*(D.weight u/D.B)*(D.factor*_)))=_
 rw [factor,cross,←he,coef,coef,weight,weight]
 field_simp
end qh
lemma qoK (p:Law K) (s:K→ K) (a:ℝ) {f:Row K→ℝ≥0∞} (hf:Measurable f) :
  ∫⁻ z,f z ∂pairLaw (p.draw s) a =
   ∑ t∈p.space,kV (p.wt t) * ∑ u∈p.space,kV (p.wt u) *
     (kV (a*slopeWt (s t,s u))*f (s t,s u)):=by
 have hm:Measurable (fun z:Row K=>kV (a*slopeWt z)):=
  (measurable_const.mul qcJ.measurable).ennreal_ofReal
 rw [pairLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,
  lintegral_prod _ (hm.mul hf).aemeasurable,Law.qgx]
 simp only [Law.qgx,Pi.mul_apply]
namespace qh
variable (D:qh K)
lemma qlI (hm:D.mass=0) (t:K) (ht:t∈D.p.space)
  (u:K) (hu:u∈D.p.space):D.cross t u=0:=by
 have hh:=(Finset.sum_eq_zero_iff_of_nonneg
  (fun _ ht=>Finset.sum_nonneg fun _ hu=>D.qbk ht hu)).mp hm t ht
 exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ hu=>D.qbk ht hu)).mp hh u hu
lemma qeu {f:Row K→ℝ≥0∞} (hf:Measurable f) :
  kV D.mass*(∫⁻ z,f z ∂D.pairs) =
  ∑ t∈D.p.space, ∑ u∈D.p.space,kV (D.cross t u)*f (D.s t,D.s u):=by
 by_cases hm:0 < D.mass
 ·let p:=D.p.tilt D.weight D.jv
  rw [pairs,if_pos hm,changed,qoK _ _ _ hf,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht=> ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu=> ?_
  rw [←ks,←ks,←ks,
   ←ENNReal.ofReal_mul hm.le,←ENNReal.ofReal_mul (kE hm.le (p.pos t ht).le),
   ←ENNReal.ofReal_mul (kE (kE hm.le (p.pos t ht).le) (p.pos u hu).le)]
  rw [←D.qmv hm]
  simp only [p,ks]
 have he:=le_antisymm (le_of_not_gt hm) D.qbt
 rw [he,ENNReal.ofReal_zero,zero_mul]
 symm
 exact Finset.sum_eq_zero fun t ht=>Finset.sum_eq_zero fun u hu=>by
  rw [D.qlI he t ht u hu,ENNReal.ofReal_zero,zero_mul]
lemma qoR {s:Set (Row K)} (hs:MeasurableSet s) :
  kV D.mass*D.pairs s =
  ∑ t∈D.p.space, ∑ u∈D.p.space,kV (D.cross t u) *
   s.indicator 1 (D.s t,D.s u):=by
 simpa only [lintegral_indicator hs,Pi.one_apply,setLIntegral_one] using
  D.qeu (measurable_one.indicator hs)
instance pairs_prob:kU D.pairs:=by
 by_cases hm:0 < D.mass
 ·constructor
  have hh:=D.qeu (f:=(1:Row K→ℝ≥0∞)) measurable_one
  simp only [Pi.one_apply,lintegral_one,mul_one] at hh
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  rw [hh,mul_one]
  unfold mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ ht =>
   Finset.sum_nonneg fun _ hu=>D.qbk ht hu)]
  exact Finset.sum_congr rfl fun _ ht =>
   (ENNReal.ofReal_sum_of_nonneg (fun _ hu=>D.qbk ht hu)).symm
 rw [pairs,if_neg hm]
 infer_instance
lemma qoS : ∀ᵐ z ∂D.pairs,z.1≠z.2:=by
 by_cases hm:0 < D.mass
 ·rw [ae_iff]
  simp only [ne_eq,not_not]
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  rw [qoR _ (measurableSet_eq_fun measurable_fst measurable_snd),mul_zero]
  refine Finset.sum_eq_zero fun t _=>Finset.sum_eq_zero fun u _=> ?_
  by_cases hs:D.s t=D.s u
  ·have he:t=u:=by
     rw [←qdq D.b D.scale t,←qdq D.b D.scale u]
     exact congrArg (fun x=>D.b+(↑D.r:K)*x) hs
   have hn:2*dim K≠0:=by rcases jA K with h|h <;> omega
   rw [cross,he,sub_self,norm_zero,(show (0:ℝ)^(2*dim K)=0 from zero_pow hn),mul_zero,ENNReal.ofReal_zero,zero_mul]
  rw [indicator_of_notMem (show (D.s t,D.s u) ∉ {z:Row K | z.1=z.2} from hs),mul_zero]
 rw [pairs,if_neg hm]
 simp
end qh
structure Menu (K:Type) [RCLike K] where
 allows:qq K→ Prop
 err:ℝ
 pos:0 < err
 base : ∃ T,allows T ∧ ∀ u:Row K,rowSq u=1 → -err≤ T.gain u
def jI (A:ℕ→ Menu K):=
 Tendsto (fun i=>(A i).err) atTop (𝓝 0) ∧ ∀ T, ∀ᶠ i in atTop,(A i).allows T
lemma jI.comp {A:ℕ→ Menu K} (h:jI A)
  {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop):jI (A ∘ φ):=
 ⟨h.1.comp hφ,fun T=>hφ.eventually (h.2 T)⟩
structure qo (K:Type) [RCLike K] where
 b:K
 r:ℝ
 scale:0 < r
 T:qq K
def qo.score (U:qo K) (t:K):=
 2*U.T.value (angle U.b U.r t)+log (beta K+1)/2 - log (gaugeQ U.b U.r t^dim K)
def qo.Valid (U:qo K) (A:Menu K) (L:ℝ):=
 ‖U.b‖ ≤ L^15∧U.r≤ L^15∧U.r⁻¹≤ L^15∧A.allows U.T
namespace qh
variable (D:qh K)
def award (T:qq K):=D.p.avg (fun t=>T.value (D.s t))
def test (T:qq K):qo K:=⟨D.b,D.r,D.scale,T⟩
structure qaR (A:Menu K) (T:qq K):Prop where
 ok:A.allows T
 floor : -A.err≤ D.award T
 good : ∀ U,A.allows U→ min 1 (D.award U)≤ D.award T+A.err
lemma choose (A:Menu K) : ∃ T,D.qaR A T:=by
 obtain ⟨B,hB,hb⟩:=A.base
 have hh : -A.err≤ D.award B:=D.p.qcq fun _ _=>hb _ (qbE _)
 let s:=(fun T=> min 1 (D.award T)) '' {T | A.allows T}
 have hs:s.Nonempty:=⟨_,B,hB,rfl⟩
 have hb':BddAbove s:=by
  refine ⟨1,?_⟩
  rintro _ ⟨T,_,rfl⟩
  exact min_le_left _ _
 obtain ⟨_,⟨T,hT,rfl⟩,ht⟩:=exists_lt_of_lt_csSup hs (sub_lt_self _ A.pos)
 have hu (U) (hU:A.allows U):min 1 (D.award U)≤ D.award T+A.err:=by
  have he:min 1 (D.award U)≤ sSup s:=le_csSup hb' ⟨U,hU,rfl⟩
  linarith only [he,ht,min_le_right (1:ℝ) (D.award T)]
 rcases le_total (D.award B) (D.award T) with hk|hk
 ·exact ⟨T,hT,hh.trans hk,hu⟩
 exact ⟨B,hB,hh,fun U hU=>(hu U hU).trans (add_le_add_left hk _)⟩
def jensen:=log D.B - D.p.avg (fun t=>log (D.weight t))
def target:=D.B^2/(beta K+1)
def defect (A:Menu K) (L:ℝ) (T:qq K):=D.mass+L⁻¹ - 1 +
 2*D.p.avg (fun t=>(D.test T).score t - log (D.a t))+4*A.err
lemma qeb:0≤ D.jensen:=kS.mpr
 (D.p.qho D.B_pos D.jv le_rfl)
lemma qeR:0 < D.target:=
 div_pos (sq_pos_of_pos D.B_pos) (by linarith [jc K])
lemma qql (T:qq K) :
  D.p.avg (fun t=>(D.test T).score t - log (D.a t)) =
   2*D.award T+log (beta K+1)/2 - D.p.avg (fun t=>log (D.weight t)):=by
 rw [award,←D.p.vg,←D.p.qw (log (beta K+1)/2),
  ←D.p.qQ,←D.p.qR]
 apply D.p.jo
 intro t ht
 rw [weight,log_mul (D.pos t ht).ne' (pow_pos (D.q_pos _) _).ne']
 unfold test qo.score s q
 ring
lemma qqN (A:Menu K) (L:ℝ) (T:qq K) :
  D.defect A L T=(D.mass+L⁻¹ - D.target)+Law.slack D.target +
   2*D.jensen+4*(D.award T+A.err):=by
 have hp:0 < beta K+1:=by linarith [jc K]
 rw [defect,qql,jensen,Law.slack,target,
  log_div (sq_pos_of_pos D.B_pos).ne' hp.ne',log_pow]
 push_cast
 ring
end qh
namespace qh
variable {D:qh K} {A:Menu K} {L:ℝ} {T:qq K}
structure Fit (D:qh K) (A:Menu K) (L:ℝ) (T:qq K):Prop where
 valid:(D.test T).Valid A L
 chosen:D.qaR A T
 balanced:D.target≤ D.mass+L⁻¹
lemma Fit.parts (h:D.Fit A L T) :
  D.mass+L⁻¹ - D.target≤ D.defect A L T∧Law.slack D.target≤ D.defect A L T ∧
  D.jensen≤ D.defect A L T∧D.award T+A.err≤ D.defect A L T:=by
 rw [qqN]
 have h₁:=h.balanced
 have h₂:=Law.qbC D.qeR
 have h₃:=D.qeb
 have h₄:=h.chosen.floor
 refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
lemma Fit.nn (h:D.Fit A L T):0≤ D.defect A L T:=D.qeb.trans h.parts.2.2.1
lemma Fit.compete (h:D.Fit A L T) (U:qq K) (hU:A.allows U) :
  min 1 (D.award U)≤ D.defect A L T:=
 (h.chosen.good _ hU).trans h.parts.2.2.2
lemma qmL (A:Menu K) (p:Law K) (a:K→ℝ) (hL:100≤ L)
  (hp : ∀ t∈p.space,0 < a t) (ha : ∀ t∈p.space,a t≤ L)
  (hr : ∀ t∈p.space, ‖t‖ ≤ L) :
  ∃ (D:qh K) (T:qq K),D.p=p∧D.a=a∧D.Fit A L T:=by
 let C:Cloud K K:=⟨p.space,fun t=>p.wt t*a t,id⟩
 have hc:C.jD L:=by
  refine ⟨hL,fun t ht=>kE (p.pos t ht).le (hp t ht).le,?_,hr⟩
  simpa only [Cloud.total,C,mul_one,Law.avg] using p.qfh ha
 obtain ⟨b,r,hr,hb,hr₁,hr₂,hc'⟩:=hc.center
 let D:qh K:=⟨p,a,hp,b,r,hr⟩
 obtain ⟨T,hT⟩:=D.choose A
 refine ⟨D,T,rfl,rfl,⟨hb,hr₁,hr₂,hT.ok⟩,hT,?_⟩
 have hs:C.cost b r=D.B:=by
  simp only [Cloud.cost,Cloud.total,C,id,qh.B,Law.avg,D,weight,q,ks]
 have hm:C.pairCost=D.mass:=by
  simp only [Cloud.pairCost,Cloud.total,C,id,qh.mass,D,cross,coef,
   Finset.mul_sum,ks]
 rw [hs,hm,kP (beta K+1)] at hc'
 exact (kQ (by linarith [jc K]:0 < beta K+1)).mpr hc'
end qh
namespace qh
variable {D:ℕ→ qh K} {A:ℕ→ Menu K} {L:ℕ→ℝ} {T:ℕ→ qq K}
structure Tight (D:ℕ→ qh K) (A:ℕ→ Menu K)
  (L:ℕ→ℝ) (T:ℕ→ qq K):Prop where
 fit : ∀ i,(D i).Fit (A i) (L i) (T i)
 cap:Tendsto L atTop atTop
 tests:jI A
 loss:Tendsto (fun i=>(D i).defect (A i) (L i) (T i)) atTop (𝓝 0)
lemma Tight.sharp (h:Tight D A L T):vy (fun i=>(D i).original):=by
 intro U ε hε
 filter_upwards [h.tests.2 U,h.loss.eventually_lt_const (lt_min one_pos hε)] with i hi hl
 rw [original,Law.qmb]
 have hh:=((h.fit i).compete U hi).trans_lt hl
 rcases lt_min_iff.mp hh with ⟨h₁,h₂⟩
 exact le_of_lt (by
  change (D i).award U < ε
  rw [min_eq_right ((min_lt_iff.mp h₁).resolve_left (lt_irrefl _)).le] at h₂
  exact h₂)
lemma Tight.below (h:Tight D A L T) :
  Below atTop (fun i=>(D i).original) (fun i=>(D i).changed):=by
 have hj:Tendsto (fun i=>(D i).jensen) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
   (fun i=>(D i).qeb) (fun i=>(h.fit i).parts.2.2.1)
 exact Law.qfT hj fun i s _=>(D i).p.qmd _ (D i).jv s
lemma Tight.target (h:Tight D A L T) :
  Tendsto (fun i=>(D i).target) atTop (𝓝 1):=
 Law.qqI (fun i=>(D i).qeR)
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
   (fun i=>Law.qbC (D i).qeR) (fun i=>(h.fit i).parts.2.1))
lemma Tight.mass (h:Tight D A L T):Tendsto (fun i=>(D i).mass) atTop (𝓝 1):=by
 have he:Tendsto (fun i=>(D i).mass+(L i)⁻¹ - (D i).target) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
   (fun i=>kS.mpr (h.fit i).balanced) (fun i=>(h.fit i).parts.1)
 simpa only [sub_add_cancel,add_sub_cancel_right,zero_add,sub_zero,Function.comp_apply] using
  (he.add h.target).sub (tendsto_inv_atTop_zero.comp h.cap)
lemma Tight.factors (h:Tight D A L T) :
  Tendsto (fun i=>(D i).factor) atTop (𝓝 (beta K+1)):=by
 have hp:beta K+1≠0:=by linarith [jc K]
 have ht:=(h.target.mul_const (beta K+1)).div h.mass one_ne_zero
 rw [one_mul,div_one] at ht
 apply ht.congr'
 filter_upwards with i
 simp only [Pi.div_apply,qh.target,div_mul_cancel₀ _ hp,factor]
lemma Tight.converge (h:Tight D A L T) :
  Weak atTop (fun i=>(D i).pairs) (qW K (vJ K)):=by
 obtain ⟨N,hN⟩:=eventually_atTop.mp (h.mass.eventually_const_lt zero_lt_one)
 have he (i:ℕ):(D (i+N)).pairs=pairLaw (D (i+N)).changed (D (i+N)).factor:=
  if_pos (hN _ (Nat.le_add_left _ _))
 have ht:=tendsto_add_atTop_nat N
 have hs:vy (fun i=>(D (i+N)).original):=
  fun U ε hε=>ht.eventually (h.sharp U ε hε)
 have hw:=hs.qoO (μ:=fun i=>(D (i+N)).changed) (a:=fun i=>(D (i+N)).factor)
  (fun i=>inferInstance) (fun i=>inferInstance) (h.below.comp ht)
  (fun i=>(D (i+N)).qmD) (h.factors.comp ht) (fun i=>he i ▸ (D (i+N)).pairs_prob)
 have hw':Weak atTop (fun i=>(D (i+N)).pairs) (qW K (vJ K)):=
  hw.same (Eventually.of_forall fun i=>(he i).symm) (fun i=>inferInstance)
 exact ⟨fun _=>inferInstance,hw'.limit,(tendsto_add_atTop_iff_nat N).mp hw'.tendsto⟩
end qh
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {Ω:Type}
def qas (m:Measure (Line K)) (D:qh K):=
 (m.prod D.pairs).map evaluate
lemma qaC:Measurable (evaluate (K:=K)):=by
 unfold evaluate onLine
 fun_prop
def qfr (p:Law Ω) (m:Ω→ Measure (Line K)) (D:Ω→ qh K)
  (P:Measure (Label K)) (δ:ℝ):=
 ∀ s,MeasurableSet s →
  (∑ x∈p.space,kV (p.wt x*(D x).mass)*qas (m x) (D x) s) ≤
   P.prod P s+kV δ
def qcY (μ:Measure (Mat K)) (U V:Mat K→ₗ[ℝ] Row K) (I:ℝ):=
 ∀ s,MeasurableSet s→μ.map (U.prod V) s≤(μ.map U).prod (μ.map V) s +
  kV (2*√I)
structure Batch (A:Menu K) (L δ:ℝ) where
 X:Type
 p:Law X
 D:X→ qh K
 T:X→ qq K
 m:X→ Measure (Line K)
 P:Measure (Label K)
 U:Mat K→ₗ[ℝ] Row K
 V:Mat K→ₗ[ℝ] Row K
 I:ℝ
 pos:0≤ I
 fit : ∀ x∈p.space,(D x).Fit A L (T x)
 sample : ∀ x∈p.space,kU (m x)
 line : ∀ x∈p.space, ∀ᵐ a ∂m x,goodLine a
 prob:kU P
 diffuse:vr P
 raw:qfr p m D P δ
 left:Function.Surjective U
 right:Function.Surjective V
 qaY:qcY ((p.mix m).map decode) U V I
namespace Batch
variable {A:Menu K} {L δ:ℝ} (B:Batch A L δ)
def err (x:B.X):=(B.D x).defect A L (B.T x)
def loss:=B.p.avg B.err+B.I
def income:=B.p.avg (fun x=>(B.D x).p.avg (fun t =>
 ((B.D x).test (B.T x)).score t - log ((B.D x).a t)))
lemma qbm (x:B.X) (hx:x∈B.p.space):0≤ B.err x:=
 (B.fit _ hx).nn
lemma qnV:0≤ B.loss:=kM (B.p.qbi B.qbm) B.pos
lemma qhG (x:B.X) (hx:x∈B.p.space) :
  kU (qas (B.m x) (B.D x)):=by
 have:=B.sample _ hx
 exact jw (by infer_instance) qaC
lemma qkz (hδ:0≤δ) :
  B.p.avg (fun x=>(B.D x).mass)≤1+δ:=by
 have:=B.prob
 apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
 rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,Law.avg,
  ENNReal.ofReal_sum_of_nonneg (fun x hx=>kE (B.p.pos _ hx).le (B.D x).qbt)]
 have hr:=B.raw _ MeasurableSet.univ
 rw [measure_univ] at hr
 refine kl ?_ hr
 refine Finset.sum_le_sum fun x hx=> ?_
 have:=B.qhG x hx
 rw [measure_univ,mul_one]
lemma qnU (hδ:0≤δ) :
  B.loss≤2*B.income+B.I+δ+L⁻¹+4*A.err:=by
 unfold loss err qh.defect income
 rw [Law.qQ,Law.qQ,Law.qR,Law.qQ,Law.qw,Law.qw,Law.vg,
  Law.qw]
 linarith only [B.qkz hδ]
lemma compare (s:Set (Label K × Label K)) (hs:MeasurableSet s) :
  (jG B.p B.m (fun x=>(B.D x).pairs)).map evaluate s ≤
   B.P.prod B.P s+(kV δ +
     kV (B.p.avg (fun x=>Law.shortage (B.D x).mass))):=by
 rw [jG,Law.vH _ _ qaC,←add_assoc]
 exact (B.p.qhs B.qhG (fun x _=>(B.D x).qbt) s).trans
  (add_le_add_left (B.raw s hs) _)
end Batch
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace Batch
variable {A:ℕ→ Menu K} {L δ:ℕ→ℝ} {B: ∀ i,Batch (A i) (L i) (δ i)}
lemma small (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0)) :
  Law.jJ (fun i=>(B i).p) (fun i=>(B i).err):=
 ⟨fun i=>(B i).qbm,
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun i=>(B i).p.qbi (B i).qbm)
   (fun i=>le_add_of_nonneg_right (B i).pos)⟩
lemma qqD (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jI A) :
  Tendsto (fun i=>(B i).p.avg (fun x=>Law.shortage ((B i).D x).mass)) atTop (𝓝 0):=by
 apply (small h).test (f:=fun i x=>Law.shortage ((B i).D x).mass) zero_le_one
 ·intro i x _
  rw [abs_of_nonneg (Law.qeM _)]
  exact max_le (sub_le_self _ ((B i).D x).qbt) zero_le_one
 intro φ hφ x hx he
 have ht:qh.Tight (fun i=>(B (φ i)).D (x i)) (A ∘ φ) (L ∘ φ)
   (fun i=>(B (φ i)).T (x i)):=
  ⟨fun i=>(B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
 simpa only [Law.shortage,sub_self,max_self] using
  ((tendsto_const_nhds (x:=(1:ℝ))).sub ht.mass).max (tendsto_const_nhds (x:=(0:ℝ)))
lemma atSmall (hL:Tendsto L atTop atTop) (hA:jI A) :
  Law.vw (fun i=>(B i).p) (fun i=>(B i).err)
   (fun i x=>((B i).D x).pairs) (qW K (vJ K)):=by
 intro φ hφ x hx he
 exact qh.Tight.converge (A:=A ∘ φ) (L:=L ∘ φ) (D:=fun i=>(B (φ i)).D (x i))
  (T:=fun i=>(B (φ i)).T (x i))
  ⟨fun i=>(B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
lemma qnO (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jI A) :
  kU (qW K (vJ K)):=by
 have hx (i) : ∃ x∈(B i).p.space,(B i).err x≤(B i).p.avg (B i).err:=by
  by_contra! hc
  have hh:=(B i).p.qap (w:=fun x=>(B i).err x - (B i).p.avg (B i).err)
   (fun _ hx=>sub_pos.mpr (hc _ hx))
  rw [Law.qR,Law.qw,sub_self] at hh
  exact lt_irrefl _ hh
 choose x hx he using hx
 have ht:=tendsto_of_tendsto_of_tendsto_of_le_of_le
  tendsto_const_nhds (small h).small (fun i=>(B i).qbm _ (hx i)) he
 exact (atSmall (B:=B) hL hA id tendsto_id x hx ht).limit
lemma vk (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jI A) (hδ:Tendsto δ atTop (𝓝 0)):False:=by
 have:=qnO h hL hA
 refine qmG (qoI K) (atSmall (B:=B) hL hA) (small h)
  (fun i=>(B i).sample) (fun _ _ _=>inferInstance) (fun i=>(B i).line)
  (fun _ _ _=>qh.qoS _) (fun i=>(B i).prob)
  (fun i=>(B i).diffuse) ?_ (fun i=>(B i).left) (fun i=>(B i).right) ?_
 ·refine ⟨_,?_,Eventually.of_forall fun i=>(B i).compare⟩
  simpa only [ENNReal.ofReal_zero,add_zero] using (ENNReal.tendsto_ofReal hδ).add
   (ENNReal.tendsto_ofReal (qqD h hL hA))
 have hi:Tendsto (fun i=>(B i).I) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun i=>(B i).pos) (fun i=>le_add_of_nonneg_left ((B i).p.qbi (B i).qbm))
 exact Law.qfT hi (fun i=>(B i).qaY)
end Batch
lemma qkJ {A:ℕ→ Menu K} {L δ:ℕ→ℝ}
  (hL:Tendsto L atTop atTop) (hA:jI A) (hδ:Tendsto δ atTop (𝓝 0)) :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ i in atTop,
   ∀ B:Batch (A i) (L i) (δ i),c≤ B.loss:=by
 simp only [eventually_atTop]
 by_contra! hc
 choose φ hφ B hB using fun j:ℕ=>hc (1/((j:ℝ)+1)) (by positivity) j
 have ht:=tendsto_atTop_mono hφ tendsto_id
 have he:=tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (fun i=>(B i).qnV)
  (fun i=>(hB i).le)
 exact Batch.vk (A:=A ∘ φ) (L:=L ∘ φ) (δ:=δ ∘ φ) (B:=B)
  he (hL.comp ht) (hA.comp ht) (hδ.comp ht)
lemma qnk {A:ℕ→ Menu K} {L δ:ℕ→ℝ}
  (hL:Tendsto L atTop atTop) (hA:jI A) (hδ:Tendsto δ atTop (𝓝 0)) :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ i in atTop,0≤δ i →
   ∀ B:Batch (A i) (L i) (δ i),c≤ B.income+B.I/2:=by
 obtain ⟨c,hc,h⟩:=qkJ hL hA hδ
 have he:Tendsto (fun i=>δ i+(L i)⁻¹+4*(A i).err) atTop (𝓝 0):=by
  simpa only [Function.comp_apply,mul_zero,add_zero] using
   (hδ.add (tendsto_inv_atTop_zero.comp hL)).add (hA.1.const_mul 4)
 refine ⟨c/4,by positivity,?_⟩
 filter_upwards [h,he.eventually_lt_const (half_pos hc)] with i hi he' hd B
 linarith only [hi B,B.qnU hd,he']
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def qaa (t u:K) (z:Mat K):Label K × Label K:=
 ((t,normal t z),(u,normal u z))
lemma qgV (t u:K):Measurable (qaa t u):=by
 unfold qaa
 simp only [qB]
 fun_prop
def qh.frame (D:qh K) (z:Mat K):Line K:=
 ((D.b,normal D.b z),(↑D.r,-((↑D.r:K) • z.1)))
lemma qh.qcl (D:qh K):Measurable D.frame:=by
 unfold frame
 simp only [qB]
 fun_prop
lemma qh.qmT (D:qh K) (z:Mat K):goodLine (D.frame z):=
 RCLike.ofReal_ne_zero.mpr D.scale.ne'
lemma qh.qmS (D:qh K) (z:Mat K):decode (D.frame z)=z:=by
 have hn:=RCLike.ofReal_ne_zero (K:=K) |>.mpr D.scale.ne'
 simp only [decode,frame,qB,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hn,sub_add_cancel]
lemma qh.qgP (D:qh K) (z:Mat K) (t:K) :
  onLine (D.frame z) (D.s t)=(t,normal t z):=by
 have ht:D.b+D.s t*(↑D.r:K)=t:=by
  rw [kP]; exact qdq _ D.scale _
 simp only [onLine,frame,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,ht,
  smul_neg,smul_smul,qB]
 conv_rhs=>rhs; rw [←ht,add_smul]
 congr 1
 abel
def cellLine (D:qh K) (E:Set (Mat K)):Measure (Line K):=
 (volume.restrict E).map D.frame
lemma qkT (D:qh K) {E:Set (Mat K)} (h:volume E=1) :
  kU (cellLine D E):=
 jw ⟨by rwa [Measure.restrict_apply_univ]⟩ D.qcl
lemma qkU (D:qh K) (E:Set (Mat K)) :
  ∀ᵐ a ∂cellLine D E,goodLine a:=by
 simp only [goodLine]
 rw [cellLine,ae_map_iff D.qcl.aemeasurable
  (isOpen_ne_fun continuous_snd.fst continuous_const).measurableSet]
 exact Eventually.of_forall D.qmT
lemma qkS (D:qh K) (E:Set (Mat K)) :
  (cellLine D E).map decode=volume.restrict E:=by
 have hm:Measurable (decode (K:=K)):=by unfold decode; fun_prop
 have he:decode ∘ D.frame=id:=funext D.qmS
 rw [cellLine,Measure.map_map hm D.qcl,he,Measure.map_id]
lemma qkW (D:qh K) (E:Set (Mat K))
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  kV D.mass*qas (cellLine D E) D s =
   ∑ t∈D.p.space, ∑ u∈D.p.space,kV (D.cross t u) *
     volume.restrict E (qaa t u ⁻¹' s):=by
 have:SFinite (cellLine D E):=by unfold cellLine; infer_instance
 rw [qas,Measure.map_apply qaC hs,Measure.prod_apply_symm (qaC hs),
  D.qeu (measurable_measure_prodMk_right (qaC hs))]
 refine Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun u _=> ?_
 rw [cellLine,Measure.map_apply D.qcl
  (measurable_prodMk_right (qaC hs))]
 have he:(fun z=>evaluate (D.frame z,D.s t,D.s u))=qaa t u:=by
  ext1 z
  rw [evaluate,D.qgP,D.qgP,qaa]
 rw [←preimage_comp,←preimage_comp]
 exact congrArg (fun f=>kV (D.cross t u)*volume.restrict E (f ⁻¹' s)) he
structure jy (K:Type) [RCLike K] where
 slopes:Finset K
 f:K→ Row K→ℝ≥0∞
 meas : ∀ t,Measurable (f t)
 finite : ∀ t,(∫⁻ x,f t x) < ∞
namespace jy
variable (R:jy K)
def sliceLaw (t:K):=(volume.withDensity (R.f t)).map (Prod.mk t)
def labelLaw:= ∑ t∈R.slopes,R.sliceLaw t
instance finite_slice (t:K):IsFiniteMeasure (R.sliceLaw t):=by
 have:=isFiniteMeasure_withDensity (R.finite t).ne
 unfold sliceLaw
 infer_instance
instance finite_label:IsFiniteMeasure R.labelLaw:=by
 unfold labelLaw
 infer_instance
lemma total :
  R.labelLaw univ = ∑ t∈R.slopes, ∫⁻ x,R.f t x:=by
 simp only [labelLaw,Measure.finsetSum_apply,sliceLaw,
  Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ,
  withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
lemma diffuse:vr R.labelLaw:=by
 intro s hs ha
 rw [labelLaw,Measure.finsetSum_apply]
 apply Finset.sum_eq_zero
 intro t _
 rw [sliceLaw,Measure.map_apply measurable_prodMk_left hs]
 apply withDensity_absolutelyContinuous _ _
 simpa only [ae_iff,not_not] using! ha t
lemma iid {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  R.labelLaw.prod R.labelLaw s =
   ∑ t∈R.slopes, ∑ u∈R.slopes,(R.sliceLaw t).prod (R.sliceLaw u) s:=by
 rw [Measure.prod_apply hs]
 unfold labelLaw
 rw [lintegral_finsetSum_measure]
 apply Finset.sum_congr rfl
 intro t _
 rw [←Measure.prod_apply hs,Measure.prod_apply_symm hs,lintegral_finsetSum_measure]
 exact Finset.sum_congr rfl fun u _=>(Measure.prod_apply_symm hs).symm
def pairMap (t u:K):Measure (Mat K):=
 volume.withDensity (fun z=>jac t u*(R.f t (normal t z)*R.f u (normal u z)))
lemma qoJ {t u:K} (h:t≠u) :
  (R.pairMap t u).map (offsets t u) =
   (volume.withDensity (R.f t)).prod (volume.withDensity (R.f u)):=by
 rw [prod_withDensity (R.meas t) (R.meas u)]
 have hw:Measurable (fun x:Mat K=>R.f t x.1*R.f u x.2):=
  ((R.meas t).comp measurable_fst).mul ((R.meas u).comp measurable_snd)
 have he:=qde (qhE h) hw
 rw [withDensity_smul_measure,←withDensity_smul _
  (hw.comp (qaL _ _).measurable)] at he
 exact he
lemma qoN (t u:K) {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  R.pairMap t u (qaa t u ⁻¹' s)≤(R.sliceLaw t).prod (R.sliceLaw u) s:=by
 by_cases h:t=u
 ·have hn:2*dim K≠0:=by rcases jA K with h|h <;> omega
  simp [pairMap,h,jac,hn]
 have:=isFiniteMeasure_withDensity (R.finite t).ne
 have:=isFiniteMeasure_withDensity (R.finite u).ne
 have hm:Measurable (Prod.map (Prod.mk t) (Prod.mk u):Mat K→ Label K × Label K):=
  measurable_prodMk_left.prodMap measurable_prodMk_left
 rw [sliceLaw,sliceLaw,Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
  ←R.qoJ h,Measure.map_apply hm hs,
  Measure.map_apply (qaL _ _).measurable (hm hs)]
 exact le_rfl
end jy
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type}
structure Cells (Ω:Type) (K:Type) [RCLike K] where
 box:Ω→ Set (Mat K)
 meas : ∀ y,MeasurableSet (box y)
 unit : ∀ y,volume (box y)=1
 disjoint : ∀ ⦃y z⦄, y≠z→ Disjoint (box y) (box z)
namespace Cells
variable (C:Cells Ω K)
def lines (D:Ω→ qh K) (y:Ω):=cellLine (D y) (C.box y)
lemma qnR (D:Ω→ qh K) (y:Ω):kU (C.lines D y):=
 qkT _ (C.unit y)
def cloud (p:Law Ω):=p.mix (fun y=>volume.restrict (C.box y))
lemma qlj (p:Law Ω) (D:Ω→ qh K) :
  (p.mix (C.lines D)).map decode=C.cloud p:=by
 have hm:Measurable (decode (K:=K)):=by unfold decode; fun_prop
 rw [Law.vH _ _ hm]
 exact p.qcu fun x _=>qkS _ _
lemma qkY (S:Finset Ω) (μ:Measure (Mat K)) {s:Set (Mat K)} (hs:MeasurableSet s) :
  ∑ y∈S,μ (s ∩ C.box y)≤μ s:=by
 have hd:(S:Set Ω).PairwiseDisjoint (fun y=>s ∩ C.box y):=
  fun _ _ _ _ hn=>(C.disjoint hn).mono inter_subset_right inter_subset_right
 rw [←measure_biUnion_finset hd (fun y _=>hs.inter (C.meas y))]
 exact measure_mono (iUnion₂_subset fun _ _=>inter_subset_left)
end Cells
namespace jy
variable (R:jy K)
def jR (D:qh K) (E:Set (Mat K)) (w:ℝ):=
 D.p.space⊆R.slopes ∧ ∀ t∈D.p.space, ∀ z∈E,
  kV (Real.sqrt w*D.coef t)≤ R.f t (normal t z)
lemma qmC {D:qh K} {E:Set (Mat K)} {w:ℝ}
  (h:R.jR D E w) (hw:0 < w) {t u:K} (ht:t∈D.p.space) (hu:u∈D.p.space)
  {z:Mat K} (hz:z∈E) :
  kV w*kV (D.cross t u) ≤
   jac t u*(R.f t (normal t z)*R.f u (normal u z)):=by
 refine kl ?_ (mul_le_mul_right (mul_le_mul' (h.2 t ht _ hz) (h.2 u hu _ hz)) _)
 rw [jac,←ENNReal.ofReal_mul hw.le,
  ←ENNReal.ofReal_mul (kE (Real.sqrt_nonneg _) (D.qdB _ ht).le),
  ←ENNReal.ofReal_mul (kL (kh _) _)]
 apply le_of_eq
 congr 1
 unfold qh.cross
 linear_combination -D.coef t*D.coef u * ‖t-u‖^(2*dim K)*(Real.sq_sqrt hw.le)
lemma qkX {D:qh K} {E:Set (Mat K)} {w:ℝ}
  (h:R.jR D E w) (hE:MeasurableSet E) (hw:0 < w)
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  kV (w*D.mass)*qas (cellLine D E) D s ≤
   ∑ t∈R.slopes, ∑ u∈R.slopes,R.pairMap t u (qaa t u ⁻¹' s ∩ E):=by
 rw [ENNReal.ofReal_mul hw.le,ks,qkW D E hs,Finset.mul_sum]
 refine kl ?_ (Finset.sum_le_sum_of_subset h.1)
 refine Finset.sum_le_sum fun t ht=> ?_
 rw [Finset.mul_sum]
 refine kl ?_ (Finset.sum_le_sum_of_subset h.1)
 refine Finset.sum_le_sum fun u hu=> ?_
 have hm:=qgV t u hs
 rw [Measure.restrict_apply hm,←ks,pairMap,withDensity_apply _ (hm.inter hE),
  ←setLIntegral_const]
 apply setLIntegral_mono' (hm.inter hE)
 exact fun z hz=>R.qmC h hw ht hu hz.2
lemma qkZ {D:Ω→ qh K} {C:Cells Ω K} {p:Law Ω}
  (h : ∀ y∈p.space,R.jR (D y) (C.box y) (p.wt y))
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  (∑ y∈p.space,kV (p.wt y*(D y).mass) *
   qas (C.lines D y) (D y) s)≤ R.labelLaw.prod R.labelLaw s:=by
 refine (Finset.sum_le_sum fun y hy =>
  R.qkX (h y hy) (C.meas y) (p.pos y hy) hs).trans ?_
 rw [R.iid hs,Finset.sum_comm]
 refine Finset.sum_le_sum fun t _=> ?_
 rw [Finset.sum_comm]
 exact Finset.sum_le_sum fun u _=>(C.qkY _ _ (qgV _ _ hs)).trans
  (R.qoN t u hs)
end jy
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
namespace jy
variable {Ω:Type} {R:jy K} {H δ:ℝ}
lemma qoy (hc:R.labelLaw univ=kV H) (hp:0 < H) :
  ∃ P:Measure (Label K),kU P∧vr P ∧
   R.labelLaw=kV H • P:=by
 have hn:=(ENNReal.ofReal_pos.mpr hp).ne'
 refine ⟨(kV H)⁻¹ • R.labelLaw,⟨?_⟩,?_,?_⟩
 ·rw [Measure.smul_apply,smul_eq_mul,hc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]
 ·intro s hs hh
  rw [Measure.smul_apply,R.diffuse s hs hh,smul_zero]
 rw [smul_smul,ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top,one_smul]
lemma qpA {D:Ω→ qh K} {C:Cells Ω K} {p:Law Ω}
  (h : ∀ y∈p.space,R.jR (D y) (C.box y) (p.wt y))
  (hc:R.labelLaw univ=kV H) (hp:0 < H)
  (hd:H^2≤1+δ) (hδ:0≤δ) :
  ∃ P:Measure (Label K),kU P∧vr P ∧
   qfr p (C.lines D) D P δ:=by
 obtain ⟨P,hP,hf,he⟩:=qoy hc hp
 refine ⟨P,hP,hf,?_⟩
 intro s hs
 refine (R.qkZ h hs).trans ?_
 have:IsFiniteMeasure (kV H • P):=Measure.smul_finite _ ENNReal.ofReal_ne_top
 rw [he,Measure.prod_smul_left,Measure.prod_smul_right,
  Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,←ks,
  ←ENNReal.ofReal_mul hp.le,←sq]
 refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans ?_
 rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,add_mul,one_mul]
 exact add_le_add_right (mul_le_of_le_one_right bot_le prob_le_one) _
end jy
variable {Ω:Type} {A:Menu K} {L δ:ℝ}
def jt (A:Menu K) (L δ c:ℝ):=
 ∀ B:Batch A L δ,c≤ B.income+B.I/2
lemma jt.cells {c:ℝ} (h:jt A L δ c)
  {p:Law Ω} {C:Cells Ω K} {R:jy K}
  {D:Ω→ qh K} {T:Ω→ qq K}
  (ht : ∀ y∈p.space,(D y).Fit A L (T y))
  (hm : ∀ y∈p.space,R.jR (D y) (C.box y) (p.wt y))
  {H:ℝ} (hc:R.labelLaw univ=kV H) (hp:0 < H)
  (hd:H^2≤1+δ) (hδ:0≤δ)
  {U V:Mat K→ₗ[ℝ] Row K} (hu:Function.Surjective U) (hv:Function.Surjective V)
  {I:ℝ} (hi:0≤ I) (he:qcY (C.cloud p) U V I) :
  c≤ p.avg (fun y=>(D y).p.avg (fun t =>
   ((D y).test (T y)).score t - Real.log ((D y).a t)))+I/2:=by
 obtain ⟨P,hP,hf,hr⟩:=jy.qpA hm hc hp hd hδ
 rw [←C.qlj p D] at he
 exact h ⟨Ω,p,D,T,C.lines D,P,U,V,I,hi,ht,fun y _=>C.qnR D y,
  fun _ _=>qkU _ _,hP,hf,hr,hu,hv,he⟩
end qa.qc
end
section
open Finset Real
namespace qa.Law
variable {Ω α β:Type*} (p:Law Ω)
def marginal (X:Ω→α):Law α:=
 ⟨p.values X,p.mass X,fun _ h=>p.qG h,p.qaf X⟩
lemma qbZ (X:Ω→α) (f:α→ℝ) :
  (p.marginal X).avg f=p.avg (fun z=>f (X z)):=
 (p.qbY X f).symm
lemma qnZ (X:Ω→α) (Y:α→β) (j:β) :
  (p.marginal X).mass Y j=p.mass (fun z=>Y (X z)) j:=by
 rw [qcr,qbZ,←qcr]
def given (Y:Ω→β) (j:β):Law Ω:=
 if h:j∈p.values Y then
  {space:=p.fiber Y j
   wt:=fun z=>p.wt z/p.mass Y j
   pos:=fun _ hz=>div_pos (p.pos _ (p.jp.mp hz).1) (p.qG h)
   total:=by
     rw [←Finset.sum_div]
     exact div_self (p.qG h).ne' }
 else p
lemma qbn {Y:Ω→β} {j:β} (h:j∈p.values Y) :
  (p.given Y j).space=p.fiber Y j:=by simp [given,h]
lemma qgS {Y:Ω→β} {j:β} (h:j∈p.values Y) (z:Ω) :
  (p.given Y j).wt z=p.wt z/p.mass Y j:=by simp [given,h]
lemma qgR {Y:Ω→β} {j:β} (h:j∈p.values Y) (X:Ω→α) (i:α) :
  (p.given Y j).mass X i=p.mass (joint X Y) (i,j)/p.mass Y j:=by
 simp only [mass,fiber,qbn _ h,qgS _ h,←sum_div,filter_filter,joint,
  Prod.mk.injEq,and_comm]
lemma qna {Y:Ω→β} {j:β} (h:j∈p.values Y) (X:Ω→α) :
  (p.given Y j).values X=p.after X Y j:=by rw [values,qbn _ h]; rfl
lemma qdu (Y:Ω→β) (f:β→Ω→ℝ) :
  (p.marginal Y).avg (fun j=>(p.given Y j).avg (f j))=p.avg (fun z=>f (Y z) z):=by
 unfold avg marginal
 dsimp only
 rw [←p.qeQ Y (fun z=>p.wt z*f (Y z) z)]
 apply kD rfl
 intro j hj
 rw [qbn _ hj,mul_sum]
 refine kD rfl fun z hz=> ?_
 rw [qgS _ hj,(p.jp.mp hz).2,←ks,mul_div_cancel₀ _ (p.qG hj).ne']
lemma qfN (X:Ω→α) (Y:Ω→β) (g:β→α→ℝ) :
  (p.marginal Y).avg (fun j=>((p.given Y j).marginal X).avg (g j)) =
   p.avg (fun z=>g (Y z) (X z)):=by
 simp only [qbZ (p.given _ _)]
 exact p.qdu Y (fun j z=>g j (X z))
lemma qmq (X:Ω→α) (Y:Ω→β) :
  (p.marginal Y).avg (fun j=>(p.given Y j).ent X)=p.cond X Y:=by
 unfold cond ent
 rw [p.qdu,←p.qR]
 apply p.jo
 intro z hz
 rw [p.qgR (p.qC Y hz),log_div (show p.mass (joint X Y) (X z,Y z)≠0 from (p.observed (joint X Y) hz).ne') (p.observed Y hz).ne']
 unfold joint
 ring
end qa.Law
namespace qa.Law
variable {Ω α β:Type*} (p:Law Ω)
variable (X:Ω→α) (Y:Ω→β)
def jB (z:α × β):=p.mass X z.1*p.mass Y z.2
def vE (z:α × β):=p.jB X Y z/p.mass (joint X Y) z
lemma vG :
  p.values (joint X Y)⊆p.values X ×ˢ p.values Y:=by
 intro z hz
 obtain ⟨x,hx,rfl⟩:=p.qA.mp hz
 exact kq.mpr ⟨p.qC X hx,p.qC Y hx⟩
lemma qpd (z:α × β):0≤ p.jB X Y z:=
 kE (p.qO _ _) (p.qO _ _)
lemma qhW {z:α × β} (hz:z∈p.values (joint X Y)) :
  0 < p.jB X Y z:=by
 obtain ⟨h₁,h₂⟩:=kq.mp (p.vG X Y hz)
 exact kF (p.qG h₁) (p.qG h₂)
lemma qia {z:α × β} (hz:z∈p.values (joint X Y)) :
  0 < p.vE X Y z:=div_pos (p.qhW X Y hz) (p.qG hz)
lemma qdA {z:α × β} (hz:z∈p.values (joint X Y)) :
  p.mass (joint X Y) z*p.vE X Y z=p.jB X Y z:=
 mul_div_cancel₀ _ (p.qG hz).ne'
lemma qpw :
  (p.marginal (joint X Y)).avg (p.vE X Y)≤1:=by
 unfold avg marginal
 dsimp only
 rw [kD rfl (fun _ hz=>p.qdA X Y hz)]
 have hs:=kv (f:=p.jB X Y)
  (p.vG X Y) (fun i _ _=>p.qpd X Y i)
 simp only [sum_product,jB,←mul_sum,p.qaf,mul_one] at hs
 exact hs
lemma qpv :
  (p.marginal (joint X Y)).avg (fun z=>log (p.vE X Y z)) = -p.info X Y:=by
 rw [qbZ,info,ent,ent,ent,←qQ,←qR,←qbh]
 apply p.jo
 intro z hz
 rw [vE,log_div (p.qhW X Y (p.qC (joint X Y) hz)).ne'
  (p.observed (joint X Y) hz).ne',jB]
 simp only [joint,log_mul (p.observed X hz).ne' (p.observed Y hz).ne']
 ring
lemma qib :
  (p.marginal (joint X Y)).avg (fun z=>slack (p.vE X Y z))≤ p.info X Y:=by
 unfold slack
 rw [qR,p.qpv,qR,qw]
 linarith only [p.qpw X Y]
end qa.Law
end
section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {α β:Type*} (p:Law Ω) (A:Ω→α) (B:Ω→β) (M:α→ Measure X) (N:β→ Measure Y) [∀ i,kU (M i)] [∀ j,kU (N j)]
lemma qom (s:Set (X × Y)) :
  ((p.marginal A).mix M).prod ((p.marginal B).mix N) s =
   ∑ z∈p.values A ×ˢ p.values B,
     kV (p.jB A B z)*(M z.1).prod (N z.2) s:=by
 have:=(p.marginal B).qbv (m:=N) (fun _ _=>inferInstance)
 rw [qhv,jP,Finset.sum_product]
 apply Finset.sum_congr rfl
 intro i hi
 rw [qpc,jP,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [jB,ENNReal.ofReal_mul (p.qO _ _),ks]
 rfl
lemma qok (s:Set (X × Y)) :
  ((p.marginal (joint A B)).mix (fun z=>(M z.1).prod (N z.2))) s ≤
   ((p.marginal A).mix M).prod ((p.marginal B).mix N) s +
     kV (2 * √(p.info A B)):=by
 have h:=(p.marginal (joint A B)).qhw
  (m:=fun z=>(M z.1).prod (N z.2)) (fun _ _=>inferInstance)
  (w:=p.vE A B) (fun _ hz=>p.qia _ _ hz) s
 rw [qom]
 refine h.trans (kr ?_ (ENNReal.ofReal_le_ofReal
  (ka (sqrt_le_sqrt (p.qib A B)) (by norm_num))))
 refine kl ?_ (Finset.sum_le_sum_of_subset (p.vG A B))
 exact le_of_eq (Finset.sum_congr rfl fun z hz=>by
  dsimp only [marginal]
  rw [p.qdA _ _ hz])
omit [∀ j,kU (N j)] in
lemma qht {γ:Type*} (Z:Ω→γ) (f:γ→α) :
  (p.marginal Z).mix (fun z=>M (f z))=(p.marginal (fun z=>f (Z z))).mix M:=by
 ext s _
 rw [jP,jP]
 have he:=(p.marginal Z).qbY f (fun i=>(M i).real s)
 have hs:(p.marginal Z).values f=p.values (fun z=>f (Z z)):=by
  simp only [marginal,values,Finset.image_image,Function.comp_def]
 rw [hs] at he
 simp only [qnZ] at he
 have hh:=congrArg kV he
 rw [avg,ENNReal.ofReal_sum_of_nonneg (fun _ hz =>
  kE ((p.marginal Z).pos _ hz).le measureReal_nonneg),
  ENNReal.ofReal_sum_of_nonneg (fun _ _=>kE (p.qO _ _) measureReal_nonneg)] at hh
 simpa only [marginal,ENNReal.ofReal_mul (p.qO _ _),
  Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
end qa.Law
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
namespace Cells
variable {α β Ω:Type} {C:Cells (α × β) K} {U V:Mat K→ₗ[ℝ] Row K}
structure qbV (C:Cells (α × β) K) (U V:Mat K→ₗ[ℝ] Row K):Prop where
 left:Function.Surjective U
 right:Function.Surjective V
 split : ∃ (M:α→ Measure (Row K)) (N:β→ Measure (Row K)),
  (∀ i,kU (M i))∧(∀ j,kU (N j)) ∧
  ∀ z,(volume.restrict (C.box z)).map (U.prod V)=(M z.1).prod (N z.2)
lemma qbV.control (h:C.qbV U V) (p:Law Ω) (X:Ω→α) (Y:Ω→β) :
  qcY (C.cloud (p.marginal (Law.joint X Y))) U V (p.info X Y):=by
 obtain ⟨M,N,hM,hN,he⟩:=h.split
 let μ:=C.cloud (p.marginal (Law.joint X Y))
 have hm:=(U.prod V).continuous_of_finiteDimensional.measurable
 have hj:μ.map (U.prod V) =
   (p.marginal (Law.joint X Y)).mix (fun z=>(M z.1).prod (N z.2)):=by
  unfold μ cloud
  rw [Law.vH _ _ hm]
  exact Law.qcu _ fun z _=>he z
 have hl:μ.map U=(p.marginal X).mix M:=by
  change μ.map (Prod.fst ∘ (U.prod V))=_
  rw [←Measure.map_map measurable_fst hm,hj,Law.vH _ _ measurable_fst]
  simp only [Measure.map_fst_prod,measure_univ,one_smul]
  exact p.qht M (Law.joint X Y) Prod.fst
 have hr:μ.map V=(p.marginal Y).mix N:=by
  change μ.map (Prod.snd ∘ (U.prod V))=_
  rw [←Measure.map_map measurable_snd hm,hj,Law.vH _ _ measurable_snd]
  simp only [Measure.map_snd_prod,measure_univ,one_smul]
  exact p.qht N (Law.joint X Y) Prod.snd
 intro s _
 change μ.map (U.prod V) s≤(μ.map U).prod (μ.map V) s+_
 rw [hj,hl,hr]
 exact p.qok X Y M N s
end Cells
end qa.qc
namespace qa.qc
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J:Type}
structure qT (Ω X K J:Type) where
 p:Law Ω
 y:Ω→ X
 t:Ω→ K
 key:X→ K→ J
 N:ℝ
 pos:0 < N
namespace qT
variable (B:qT Ω X K J)
def bin (x:Ω):=B.key (B.y x) (B.t x)
def label:=joint B.bin B.t
def prior:=B.p.marginal B.y
def post (y:X):=(B.p.given B.y y).marginal B.t
def weight (y:X) (t:K):=B.p.mass (joint B.t B.y) (t,y)
def density (k:J) (t:K):=B.p.mass B.label (k,t)/B.N
def raw (y:X) (t:K):=
 B.density (B.key y t) t * √(B.prior.wt y)/B.weight y t
def cost (y:X) (t:K):=B.weight y t/B.density (B.key y t) t
def seen (y:X) (t:K):=(t,y)∈B.p.values (joint B.t B.y)
lemma vW (k:J) (t:K):0≤ B.density k t:=
 kT (B.p.qO _ _) B.pos.le
lemma qal (y:X) (t:K):0≤ B.weight y t:=B.p.qO _ _
lemma qcb (y:X) (t:K):0≤ B.cost y t:=
 kT (B.qal _ _) (B.vW _ _)
lemma qbf {y:X} (hy:y∈B.prior.space) {t:K} :
  t∈(B.post y).space ↔ B.seen y t:=by
 change t∈(B.p.given B.y y).values B.t ↔ _
 rw [B.p.qna hy,B.p.qV,seen,B.p.qA]
 simp only [joint,Prod.mk.injEq,and_comm]
lemma qai {y:X} {t:K} (h:B.seen y t):y∈B.prior.space:=
 (Finset.mem_product.mp (B.p.vG _ _ h)).2
lemma qeJ {y:X} {t:K} (h:B.seen y t):t∈B.p.values B.t:=
 (Finset.mem_product.mp (B.p.vG _ _ h)).1
lemma obs (x:Ω) (hx:x∈B.p.space):B.seen (B.y x) (B.t x):=
 B.p.qC (joint B.t B.y) hx
lemma qqs {y:X} {t:K} (h:B.seen y t) :
  B.key y t∈B.p.after B.bin B.t t:=by
 obtain ⟨x,hx,he⟩:=B.p.qA.mp h
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.t x,B.y x)=(t,y) from he)
 exact B.p.qV.mpr ⟨x,hx,rfl,rfl⟩
lemma jv {y:X} {t:K} (h:B.seen y t):0 < B.weight y t:=
 B.p.qG h
lemma qdH {y:X} {t:K} (h:B.seen y t) :
  0 < B.density (B.key y t) t:=by
 obtain ⟨x,hx,he⟩:=B.p.qA.mp h
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.t x,B.y x)=(t,y) from he)
 exact div_pos (B.p.observed B.label hx) B.pos
lemma qic {y:X} {t:K} (h:B.seen y t):0 < B.raw y t:=
 div_pos (kF (B.qdH h) (sqrt_pos.mpr (B.prior.pos _ (B.qai h))))
  (B.jv h)
lemma qlC {y:X} {t:K} (h:B.seen y t):0 < B.cost y t:=
 div_pos (B.jv h) (B.qdH h)
lemma qpB {y:X} {t:K} (h:B.seen y t) :
  √(B.prior.wt y)*((B.post y).wt t*B.raw y t)=B.density (B.key y t) t:=by
 have hp:=B.prior.pos _ (B.qai h)
 have hw:=B.jv h
 have he:(B.post y).wt t=B.weight y t/B.prior.wt y:=B.p.qgR (B.qai h) B.t t
 rw [he,raw]
 field_simp
 rw [Real.sq_sqrt hp.le]
lemma qnT {y:X} {t:K} (h:B.seen y t) :
  log (B.cost y t) - log (B.prior.wt y)/2 = -log (B.raw y t):=by
 have hp:=B.prior.pos _ (B.qai h)
 have hw:=B.jv h
 have hd:=B.qdH h
 rw [cost,raw,log_div hw.ne' hd.ne',
  log_div (kF hd (sqrt_pos.mpr hp)).ne' hw.ne',
  log_mul hd.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le]
 ring
lemma qoa (k:J) (t:K) :
  ∑ y∈B.p.after B.y B.label (k,t),B.weight y t=B.p.mass B.label (k,t):=by
 rw [←B.p.qeX B.y B.label (k,t)]
 refine Finset.sum_congr rfl fun y hy=> ?_
 obtain ⟨a,ha,he,rfl⟩:=B.p.qV.mp hy
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.bin a,B.t a)=(k,t) from he)
 unfold weight mass
 congr 1
 ext z
 simp only [jp,joint,label,Prod.mk.injEq,bin]
 constructor
 ·rintro ⟨hz,ht,hy⟩
  exact ⟨hz,hy,by rw [hy,ht],ht⟩
 exact fun ⟨hz,hy,_,ht⟩=>⟨hz,ht,hy⟩
lemma qlB (t:K) (k:J) (E:Finset X)
  (hk : ∀ y∈E,B.key y t=k) :
  ∑ y∈E,B.cost y t≤ B.N:=by
 have hs : ∑ y∈E,B.weight y t≤ B.p.mass B.label (k,t):=by
  rw [←B.qoa]
  rw [←Finset.sum_filter_ne_zero E]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  ·intro y hym
   obtain ⟨hy,hn⟩:=Finset.mem_filter.mp hym
   have hne:(B.p.fiber (joint B.t B.y) (t,y)).Nonempty:=by
     by_contra! hempty
     exact hn (by simp [weight,mass,hempty])
   obtain ⟨z,hz⟩:=hne
   obtain ⟨hz,he⟩:=B.p.jp.mp hz
   obtain ⟨ht,hy'⟩:=Prod.mk.inj (show (B.t z,B.y z)=(t,y) from he)
   exact B.p.qV.mpr ⟨z,hz,Prod.ext (by
     change B.key (B.y z) (B.t z)=k
     rw [ht,hy',hk _ hy]) ht,hy'⟩
  exact fun _ _ _=>B.qal _ _
 have he (y) (hy:y∈E):B.cost y t=B.weight y t/B.density k t:=by
  rw [cost,hk _ hy]
 rw [Finset.sum_congr rfl he,←Finset.sum_div]
 rcases (B.vW k t).eq_or_lt with h|h
 ·rw [←h,div_zero]; exact B.pos.le
 rw [kQ h,density,mul_div_cancel₀ _ B.pos.ne']
 exact hs
lemma qqm (W:X→ K→ℝ) :
  B.p.ent B.y/2 +
   B.p.avg (fun z=>W (B.y z) (B.t z)+log (B.cost (B.y z) (B.t z))) =
   B.prior.avg (fun y=>(B.post y).avg (fun t=>W y t - log (B.raw y t))):=by
 unfold prior post
 rw [B.p.qfN B.t B.y (fun y t=>W y t - log (B.raw y t)),ent,←vR,←qQ]
 apply B.p.jo
 intro z hz
 have he:=B.qnT (B.obs z hz)
 change _ - log (B.p.mass B.y (B.y z))/2=_ at he
 linarith only [he]
end qT
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J:Type}
namespace qT
variable (B:qT Ω X K J) (E:J→ Set (Row K))
def overlay (t:K) (x:Row K):=
 ∑ k∈B.p.after B.bin B.t t,(E k).indicator
  (fun _=>kV (B.density k t)) x
lemma qoE (hm : ∀ j,MeasurableSet (E j)) (t:K) :
  Measurable (B.overlay E t):=
 Finset.measurable_sum _ fun j _=> measurable_const.indicator (hm j)
lemma qhH {H:ℝ} (hp:0 < H)
  (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=kV (B.N*H)) (t:K) :
  ∫⁻ x,B.overlay E t x=kV (B.p.mass B.t t*H):=by
 rw [←B.p.qeX B.bin B.t t,Finset.sum_mul,
  ENNReal.ofReal_sum_of_nonneg (fun _ _=>kE (B.p.qO _ _) hp.le)]
 unfold overlay
 rw [lintegral_finsetSum _ (fun j _=> measurable_const.indicator (hm j))]
 apply Finset.sum_congr rfl
 intro k _
 rw [lintegral_indicator (hm k),setLIntegral_const,hv,
  ←ENNReal.ofReal_mul (B.vW _ _),density,←ks,
  div_mul_cancel₀ _ B.pos.ne']
 rfl
def envelope {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=kV (B.N*H)):jy K where
 slopes:=B.p.values B.t
 f:=B.overlay E
 meas:=B.qoE E hm
 finite t:=by rw [B.qhH E hp hm hv]; exact ENNReal.ofReal_lt_top
lemma qmu {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=kV (B.N*H)) :
  (B.envelope E hp hm hv).labelLaw univ=kV H:=by
 rw [jy.total]
 simp only [envelope,B.qhH E hp hm hv]
 rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>kE (B.p.qO _ _) hp.le),
  ←Finset.sum_mul,B.p.qaf,one_mul]
lemma qmt {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=kV (B.N*H)) {C:Cells X K}
  (he : ∀ y t,B.seen y t → ∀ z∈C.box y,normal t z∈E (B.key y t))
  {y:X} (hy:y∈B.prior.space) {D:qh K}
  (hd:D.p=B.post y) (ha : ∀ t,D.a t≤ B.raw y t) :
  (B.envelope E hp hm hv).jR D (C.box y) (B.prior.wt y):=by
 constructor
 ·rw [hd]
  exact fun t ht=>B.qeJ ((B.qbf hy).mp ht)
 intro t ht z hz
 have h:=(B.qbf hy).mp (hd ▸ ht)
 have hh:D.coef t≤(B.post y).wt t*B.raw y t:=by
  unfold qh.coef
  rw [hd]
  exact ka (ha t) ((B.post y).pos t ((B.qbf hy).mpr h)).le
 refine kl (ENNReal.ofReal_le_ofReal (ka hh
  (sqrt_nonneg _))) ?_
 rw [B.qpB h]
 have hf:=Finset.single_le_sum (f:=fun k=>(E k).indicator
  (fun _=>kV (B.density k t)) (normal t z))
  (fun _ _=>bot_le) (B.qqs h)
 rw [indicator_of_mem (he _ _ h z hz)] at hf
 exact hf
end qT
end qa.qc
namespace qa.qc
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J α γ:Type}
namespace qT
variable (B:qT Ω (α × γ) K J)
def left (x:Ω):=(B.y x).1
def right (x:Ω):=(B.y x).2
def vU (W:ℝ):=
 ∀ t∈B.p.values B.t, ∀ k:J, ∀ F:Finset (α × γ),
  (∀ y∈F,B.key y t=k) →
  (∀ a:α,((F.filter (fun y=>y.1=a)).card:ℝ)≤ W*B.N) ∧
  (∀ b:γ,((F.filter (fun y=>y.2=b)).card:ℝ)≤ W*B.N)
lemma qgo {ι ρ:Type} (p:Law Ω) (X:Ω→ι) (F:Finset ρ) (v:ρ→ι)
  (h : ∀ y∈F,v y∈p.values X) {M:ℝ}
  (hc : ∀ i,((F.filter (fun y=>v y=i)).card:ℝ)≤ M) :
  ∑ y∈F,p.mass X (v y)≤ M:=by
 rw [←Finset.sum_fiberwise_of_maps_to h,←mul_one M,←p.qaf X,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i _
 have he : ∑ y∈F.filter (fun y=>v y=i),p.mass X (v y) =
   ∑ _y∈F.filter (fun y=>v y=i),p.mass X i:=by
  exact Finset.sum_congr rfl fun y hy=>by rw [(Finset.mem_filter.mp hy).2]
 rw [he,Finset.sum_const,kx]
 exact kb (hc i) (p.qO _ _)
lemma qlF {F:Finset (α × γ)} {k:J} {t:K} {W:ℝ}
  (hc:B.vU W) (ht:t∈B.p.values B.t)
  (hf : ∀ y∈F,B.seen y t∧B.key y t=k) :
  ∑ y∈F, √(B.p.jB B.left B.right y)≤ W*B.N:=by
 obtain ⟨ha,hb⟩:=hc t ht k F fun y hy=>(hf y hy).2
 have hm (y) (hy:y∈F):y∈B.p.values (joint B.left B.right):=B.qai (hf y hy).1
 have h₁:=qgo B.p B.left F Prod.fst (fun y hy =>
  (Finset.mem_product.mp (B.p.vG _ _ (hm y hy))).1) ha
 have h₂:=qgo B.p B.right F Prod.snd (fun y hy =>
  (Finset.mem_product.mp (B.p.vG _ _ (hm y hy))).2) hb
 calc
  _ ≤ ∑ y∈F,(B.p.mass B.left y.1+B.p.mass B.right y.2)/2:=by
   apply Finset.sum_le_sum
   intro y _
   rw [jB,Real.sqrt_mul (B.p.qO _ _)]
   linarith only [sq_nonneg (√(B.p.mass B.left y.1) - √(B.p.mass B.right y.2)),
     Real.sq_sqrt (B.p.qO B.left y.1),Real.sq_sqrt (B.p.qO B.right y.2)]
  _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib]; linarith
set_option maxHeartbeats 2000000 in
lemma qlE {W:ℝ} (hc:B.vU W) :
  ∑ z∈B.p.values (joint B.t B.y),B.density (B.key z.2 z.1) z.1 *
   √(B.p.jB B.left B.right z.2)≤ W:=by
 let f:=fun z:K × (α × γ)=>(B.key z.2 z.1,z.1)
 let S:=B.p.values (joint B.t B.y)
 have hf : ∀ z∈S,f z∈B.p.values B.label:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=B.p.qA.mp hz
  exact B.p.qC B.label hx
 rw [←Finset.sum_fiberwise_of_maps_to hf,←one_mul W,←B.p.qaf B.label,
  Finset.sum_mul]
 refine Finset.sum_le_sum ?_
 rintro ⟨k,t⟩ hk
 let G:=S.filter (fun z=>f z=(k,t))
 have he (z) (hz:z∈G):z.1=t∧B.key z.2 z.1=k:=by
  have ⟨h₁,h₂⟩:=Prod.mk.inj (Finset.mem_filter.mp hz).2
  exact ⟨h₂,h₁⟩
 let F:=G.image Prod.snd
 have hi:InjOn Prod.snd (G:Set (K × (α × γ))):=
  fun x hx y hy h=>Prod.ext ((he x hx).1.trans (he y hy).1.symm) h
 have hm (y) (hy:y∈F):B.seen y t∧B.key y t=k:=by
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  rw [←(he z hz).1]
  exact ⟨(Finset.mem_filter.mp hz).1,(he z hz).2⟩
 have ht:=(Finset.mem_product.mp (B.p.vG _ _ hk)).2
 have ha:=B.qlF hc ht hm
 unfold F at ha
 rw [Finset.sum_image hi] at ha
 have hb:=ka ha (B.vW k t)
 rw [Finset.mul_sum,kP W,←ks,density,div_mul_cancel₀ _ B.pos.ne'] at hb
 refine kl ?_ hb
 exact le_of_eq (Finset.sum_congr rfl fun z hz=>by
  rw [(he _ hz).2,(he _ hz).1,density])
end qT
end qa.qc
namespace qa.qc
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω J α γ:Type}
lemma qlg {a L r:ℝ} (ha:0 < a) (hL:0 < L) (hr:0 < r) :
  log a - log (min L a)≤ a*√r/L+Law.slack r/2:=by
 rcases le_total a L with h|h
 ·rw [min_eq_right h,sub_self]
  have:=Law.qbC hr
  positivity
 rw [min_eq_left h]
 have hs:=sqrt_pos.mpr hr
 have he:=log_le_sub_one_of_pos (div_pos (kF ha hs) hL)
 rw [log_div (kF ha hs).ne' hL.ne',log_mul ha.ne' hs.ne',log_sqrt hr.le] at he
 unfold Law.slack
 linarith
namespace qT
variable (B:qT Ω (α × γ) K J)
def ratio (y:α × γ):=B.p.vE B.left B.right y
def info:=B.p.info B.left B.right
lemma qnn:0≤ B.info:=B.p.qno _ _
lemma qpy {y:α × γ} (hy:y∈B.prior.space):0 < B.ratio y:=
 B.p.qia _ _ hy
lemma qnl :
  B.p.avg (fun x=>Law.slack (B.ratio (B.y x)))≤ B.info:=by
 rw [←qbZ B.p B.y (fun y=>Law.slack (B.ratio y))]
 exact B.p.qib B.left B.right
lemma qkk {y:α × γ} (hy:y∈B.prior.space) :
  √(B.prior.wt y)*√(B.ratio y) = √(B.p.jB B.left B.right y):=by
 rw [←sqrt_mul (B.prior.pos _ hy).le]
 exact congrArg Real.sqrt (B.p.qdA B.left B.right hy)
lemma qlD {W:ℝ} (hc:B.vU W) :
  B.p.avg (fun x=>B.raw (B.y x) (B.t x) * √(B.ratio (B.y x)))≤ W:=by
 refine kl (B.p.qbY (joint B.t B.y)
  (fun z=>B.raw z.2 z.1 * √(B.ratio z.2))).le ?_
 apply kl _ (B.qlE hc)
 apply le_of_eq
 apply Finset.sum_congr rfl
 rintro ⟨t,y⟩ h
 change B.weight y t*(B.raw y t * √(B.ratio y))=_
 rw [raw,←ks,mul_div_cancel₀ _ (B.jv h).ne',ks,B.qkk (B.qai h)]
lemma qle {W L:ℝ} (hc:B.vU W) (hL:0 < L) :
  B.prior.avg (fun y=>(B.post y).avg (fun t=>log (B.raw y t) - log (min L (B.raw y t))))
   ≤ W/L+B.info/2:=by
 unfold prior post
 rw [B.p.qfN B.t B.y (fun y t=>log (B.raw y t) - log (min L (B.raw y t)))]
 refine kl (B.p.jK fun x hx=>qlg (B.qic (B.obs x hx)) hL
  (B.qpy (B.qai (B.obs x hx)))) ?_
 rw [qQ,vR,vR]
 exact kr (div_le_div_of_nonneg_right (B.qlD hc) hL.le)
  (div_le_div_of_nonneg_right B.qnl (by norm_num))
lemma qqk {W L:ℝ} (hc:B.vU W) (hL:0 < L) (F:α × γ→ K→ℝ) :
  B.prior.avg (fun y=>(B.post y).avg (fun t=>F y t - log (min L (B.raw y t)))) ≤
   B.p.ent B.y/2+B.p.avg (fun x=>F (B.y x) (B.t x)+log (B.cost (B.y x) (B.t x))) +
   (W/L+B.info/2):=by
 rw [B.qqm]
 refine kl ?_ (add_le_add_right (B.qle hc hL) _)
 rw [←qQ]
 apply B.prior.jK
 intro y _
 rw [←qQ]
 exact (B.post y).jK fun t _=>by linarith
end qT
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J α γ:Type}
namespace qT
variable (B:qT Ω X K J) {c L W H δ:ℝ} {A:Menu K}
def jD (L:ℝ):=∀ x∈B.p.space, ‖B.t x‖ ≤ L
lemma prepare (hA:Menu K) (hL:100≤ L) (hB:B.jD L) :
  ∃ (D:X→ qh K) (T:X→ qq K),
   (∀ y,((D y).test (T y)).Valid hA L) ∧
   ∀ y∈B.prior.space,(D y).p=B.post y ∧
     (D y).a=(fun t=> min L (B.raw y t))∧(D y).Fit hA L (T y):=by
 have hx (y) (hy:y∈B.prior.space):=
  qh.qmL hA (B.post y) (fun t=> min L (B.raw y t)) hL
   (fun _ ht=>lt_min (by linarith) (B.qic ((B.qbf hy).mp ht)))
   (fun _ _=> min_le_left _ _) (fun t ht=>by
     obtain ⟨x,hx,rfl⟩:=B.p.qA.mp (B.qeJ ((B.qbf hy).mp ht))
     exact hB x hx)
 obtain ⟨z,hz⟩:=B.prior.nonempty
 let v:X→ X:=fun y=>if y∈B.prior.space then y else z
 have hv (y):v y∈B.prior.space:=by unfold v; split <;> assumption
 choose D T h using fun y=>hx (v y) (hv y)
 refine ⟨D,T,fun y=>(h y).2.2.valid,?_⟩
 intro y hy
 simpa only [v,if_pos hy] using h y
variable (F:qT Ω (α × γ) K J)
set_option maxHeartbeats 2000000 in
lemma qlX (h:jt A L δ c) (hL:100≤ L) (hB:F.jD L)
  (hn:F.vU W) {C:Cells (α × γ) K} {U V:Mat K→ₗ[ℝ] Row K}
  (he:C.qbV U V)
  {E:J→ Set (Row K)} (hH:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=kV (F.N*H))
  (hf : ∀ y t,F.seen y t → ∀ z∈C.box y,normal t z∈E (F.key y t))
  (hd:H^2≤1+δ) (hδ:0≤δ) :
  ∃ G:α × γ→ qo K,(∀ y,(G y).Valid A L) ∧
   c≤ F.p.ent F.y/2 +
     F.p.avg (fun x=>(G (F.y x)).score (F.t x)+log (F.cost (F.y x) (F.t x))) +
     W/L+F.info:=by
 obtain ⟨D,T,hg,hf'⟩:=F.prepare A hL hB
 let G:=fun y=>(D y).test (T y)
 refine ⟨G,hg,?_⟩
 have hr (y) (hy:y∈F.prior.space) :
   (F.envelope E hH hm hv).jR (D y) (C.box y) (F.prior.wt y):=by
  obtain ⟨ha,hb,_⟩:=hf' y hy
  exact F.qmt E hH hm hv hf hy ha (fun t=>by rw [hb]; exact min_le_right _ _)
 have hs:=h.cells (T:=T) (fun y hy=>(hf' y hy).2.2) hr
  (F.qmu E hH hm hv) hH hd hδ he.left he.right F.qnn
  (he.control F.p F.left F.right)
 have hh:=F.qqk hn (by linarith:0 < L) (fun y=>(G y).score)
 have hx:F.prior.avg (fun y=>(D y).p.avg (fun t =>
   ((D y).test (T y)).score t - log ((D y).a t))) =
   F.prior.avg (fun y=>(F.post y).avg (fun t =>
     (G y).score t - log (min L (F.raw y t)))):=by
  apply F.prior.jo
  intro y hy
  rw [(hf' y hy).1,(hf' y hy).2.1]
 rw [hx] at hs
 linarith only [hs,hh]
end qT
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace qo
variable (A:qo K)
def q (t:K):=gaugeQ A.b A.r t
def dir (t:K):=unitDir (angle A.b A.r t)
lemma q_pos (t:K):0 < A.q t:=vP _ A.scale _
def qE (z:Mat K):Mat K:=
 (√A.r • z.1,(√A.r)⁻¹ • normal A.b z)
lemma transform_cont:Continuous A.qE:=by
 unfold qE
 simp only [qB]
 fun_prop
lemma qcP:MeasurePreserving A.qE volume volume:=by
 let a:=(↑(√A.r):K)
 have hn:a≠0:=RCLike.ofReal_ne_zero.mpr (sqrt_pos.mpr A.scale).ne'
 have he:A.qE=block (E:=Row K) a 0 (-(a⁻¹*A.b)) a⁻¹:=by
  ext1 z
  simp only [qE,qB,block,a,zero_smul,zero_add,neg_smul,
   ←RCLike.ofReal_inv,mul_smul,←RCLike.algebraMap_eq_ofReal,algebraMap_smul,
   smul_add,sub_eq_add_neg,smul_neg,add_comm]
 rw [he]
 apply qdz (n:=2*dim K) qcD
 rw [zero_mul,sub_zero,mul_inv_cancel₀ hn,norm_one]
lemma qrp (t:K) (z:Mat K) :
  ju (A.dir t) (A.qE z)=(√(A.q t))⁻¹ • normal t z:=by
 let s:=angle A.b A.r t
 have hr:=A.scale
 have hp:=sqrt_pos.mpr hr
 have he:normal s (A.qE z)=(√A.r)⁻¹ • normal t z:=by
  have hx:A.r • s=t - A.b:=smul_inv_smul₀ hr.ne' _
  simp only [qB,qE]
  rw [←smul_right_inj (show √A.r≠0 from hp.ne'),smul_inv_smul₀ hp.ne',
   smul_sub,smul_inv_smul₀ hp.ne',smul_comm s,smul_smul,
   ←sq,sq_sqrt hr.le,←smul_assoc,hx,sub_smul]
  abel
 have hz:A.q t=A.r*(1+‖s‖^2):=qdT A.b hr t
 have hn:ju (unitDir s) (A.qE z) =
   (√(1+‖s‖^2))⁻¹ • normal s (A.qE z):=by
  simp only [ju,unitDir,Prod.smul_fst,Prod.smul_snd,smul_assoc,one_smul,
   qB,smul_sub]
 rw [dir,hn,he,hz,sqrt_mul hr.le,mul_inv,smul_smul,kP]
def profile (t:K) (x:Row K):=qF ((√(A.q t))⁻¹ • x)
lemma qhX (t:K) (x:Row K):0 < A.profile t x:=jQ _
lemma qtO (t:K):Continuous (A.profile t):=
 by unfold profile; have:=qtV (K:=K); fun_prop
lemma qpg (t:K) (x:Row K) :
  A.profile t x=(A.q t/(A.q t+rowSq x))^dim K:=by
 have hp:=A.q_pos t
 have hs:=qK x
 rw [profile,qF,Real.rpow_neg (kM zero_le_one (qK _)),beta,
  Real.rpow_natCast,qbA,inv_pow,Real.sq_sqrt hp.le,←inv_pow]
 congr 1
 field_simp
lemma qpi (t:K) (z:Mat K) (S:ℝ) :
  A.profile t (S⁻¹ • normal t z) =
   kernelAt (A.dir t) (A.qE (S⁻¹ • z)):=by
 rw [kernelAt,qrp,profile]
 congr 2
 simp only [qB,Prod.smul_snd,Prod.smul_fst,smul_sub,smul_comm t S⁻¹]
end qo
lemma qeH (K:Type) [RCLike K] :
  Module.finrank ℝ (Row K)=2*dim K:=by
 rw [Module.finrank_prod,two_mul]
lemma qod (K:Type) [RCLike K] :
  Module.finrank ℝ (Mat K)=4*dim K:=by
 rw [Module.finrank_prod,qeH]
 omega
namespace qo
variable (A:qo K) {S:ℝ}
def vI (t:K):=√(A.q t^dim K*qag K)
lemma qaK (t:K):0 < A.vI t:=
 sqrt_pos.mpr (kF (pow_pos (A.q_pos _) _) (qcx _))
def wave (S:ℝ) (t:K) (x:Row K):=
 A.profile t (S⁻¹ • x)/(S^dim K*A.vI t)
lemma que (S:ℝ) (t:K):Continuous (A.wave S t):=by
 unfold wave
 have:=A.qtO t
 fun_prop
lemma qbF (hs:0 < S) (t:K) (x:Row K):0 < A.wave S t x:=
 div_pos (A.qhX _ _) (kF (pow_pos hs _) (A.qaK _))
lemma qph (t:K) :
  Integrable (fun x=>A.profile t x^2) volume:=
 (qhf K).1.comp_smul (inv_ne_zero (sqrt_pos.mpr (A.q_pos t)).ne')
lemma qpj (t:K) : ∫ x,A.profile t x^2=A.vI t^2:=by
 have hp:=A.q_pos t
 unfold profile vI
 rw [Measure.integral_comp_smul_of_nonneg volume (fun x:Row K=>qF x^2) _
  (hR:=(inv_pos.mpr (sqrt_pos.mpr hp)).le),qeH,smul_eq_mul,inv_pow,inv_inv,pow_mul,
  sq_sqrt hp.le,(qhf K).2,sq_sqrt (kE (kL hp.le _) (qcx _).le)]
lemma qrz (hs:0 < S) (t:K) :
  Integrable (fun x=>A.wave S t x^2) volume:=by
 simp only [wave,div_pow]
 exact ((A.qph t).comp_smul (inv_ne_zero hs.ne')).div_const _
lemma qrC (hs:0 < S) (t:K) : ∫ x,A.wave S t x^2=1:=by
 have hp:=A.qaK t
 simp only [wave,div_pow]
 rw [integral_div,Measure.integral_comp_smul_of_nonneg volume (fun x=>A.profile t x^2)
  S⁻¹ (hR:=(inv_pos.mpr hs).le),qeH,smul_eq_mul,inv_pow,inv_inv,
  A.qpj,kP 2 (dim K),pow_mul,mul_pow,div_self (by positivity)]
lemma qrB (hs:0 < S) (t:K) :
  ∫⁻ x,kV (A.wave S t x^2)=1:=by
 rw [←ofReal_integral_eq_lintegral_ofReal (A.qrz hs t)
  (Eventually.of_forall fun _=>sq_nonneg _),A.qrC hs,ENNReal.ofReal_one]
def qz (S:ℝ) (z:Mat K):=
 A.T.v (A.qE (S⁻¹ • z))/(S^dim K * √(√A.T.mass))
lemma amplitude_cont (S:ℝ):Continuous (A.qz S):=by
 have := A.T.cont
 have := A.transform_cont
 unfold qz
 fun_prop
lemma qbX (hs:0 < S) (z:Mat K):0≤ A.qz S z:=
 kT (A.T.nn _) (by positivity)
lemma qiQ {f:Mat K→ℝ} (hf:Continuous f) (hs:0 < S) :
  ∫ z:Mat K,f (A.qE (S⁻¹ • z))=(S^dim K)^4 * ∫ z,f z:=by
 rw [Measure.integral_comp_smul_of_nonneg volume (fun z=>f (A.qE z)) _
  (hR:=(inv_pos.mpr hs).le),qod,inv_pow,inv_inv,kP 4,pow_mul,smul_eq_mul,
  ←integral_map A.qcP.measurable.aemeasurable hf.aestronglyMeasurable,
  A.qcP.map_eq]
lemma qkv (hs:0 < S) : ∫ z,A.qz S z^4=1:=by
 have hm:=A.T.qG
 simp only [qz,div_pow]
 rw [integral_div,A.qiQ (f:=fun x=>A.T.v x^4) (A.T.cont.pow 4) hs,mul_pow]
 change ((S^dim K)^4*A.T.mass)/_=_
 rw [show (√(√A.T.mass))^4=A.T.mass by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hm.le]]
 exact div_self (by positivity)
def strength (t:K):=A.T.signal (A.dir t) /
 ((√(√A.T.mass))^3*A.vI t)
def weighted (S:ℝ) (t:K) (z:Mat K):=
 A.qz S z^3*A.wave S t (normal t z)
lemma qeP (t:K):0 < A.strength t:=
 div_pos (A.T.qcF _) (kF
  (pow_pos (sqrt_pos.mpr (sqrt_pos.mpr A.T.qG)) _) (A.qaK _))
lemma qbW (hs:0 < S) {n:ℕ} (hn:n≠0) :
  Integrable (fun z=>A.qz S z^n) volume:=by
 simp only [qz,div_pow]
 exact ((A.qcP.integrable_comp_of_integrable
  (A.T.qac hn)).comp_smul (inv_ne_zero hs.ne')).div_const _
lemma qjd (S:ℝ) (t:K) (z:Mat K) :
  A.weighted S t z =
   (A.T.v (A.qE (S⁻¹ • z))^3 *
     kernelAt (A.dir t) (A.qE (S⁻¹ • z))) /
     ((S^dim K)^4*((√(√A.T.mass))^3*A.vI t)):=by
 rw [weighted,qz,wave,qpi,div_pow,div_mul_div_comm,mul_pow]
 congr 1
 ring
lemma qje (hs:0 < S) (t:K) :
  Integrable (A.weighted S t) volume:=by
 simp only [funext (A.qjd S t)]
 exact ((A.qcP.integrable_comp_of_integrable
  (vA (A.T.qac (n:=3) (by decide)) (A.dir t))).comp_smul
   (inv_ne_zero hs.ne')).div_const _
lemma qrJ (hs:0 < S) (t:K) :
  ∫ z,A.weighted S t z=A.strength t:=by
 have hc:Continuous (fun z=>A.T.v z^3*kernelAt (A.dir t) z):=
  (A.T.cont.pow 3).mul (qco _)
 simp only [A.qjd]
 rw [integral_div,A.qiQ hc hs,mul_div_mul_left _ _ (by positivity)]
 rfl
lemma qqn (t:K):A.score t=2*log (A.strength t):=by
 have hp:=A.T.qG
 have hq:=pow_pos (A.q_pos t) (dim K)
 have ho:=qcx K
 have hb:0 < beta K+1:=by linarith [jc K]
 have he:log (qX K)=log (beta K+1)+2*log (qag K):=by
  rw [qnC,log_mul hb.ne' (sq_pos_of_pos ho).ne',log_pow]
  norm_num
 rw [score,strength,log_div (A.T.qcF _).ne'
  (kF (by positivity) (A.qaK t)).ne',
  log_mul (by positivity) (A.qaK t).ne',log_pow _ 3,log_sqrt (sqrt_nonneg _),
  log_sqrt hp.le,vI,log_sqrt (kF hq ho).le,log_mul hq.ne' ho.ne']
 unfold qq.value qq.gain dir q
 rw [he]
 push_cast
 ring
lemma qmx (t:K):exp (A.score t)=A.strength t^2:=by
 rw [qqn,←show ((2:ℕ):ℝ)=2 by norm_num,kB,kJ (A.qeP _)]
end qo
lemma qpZ {x y:Row K} {η d:ℝ} (hη:0 < η) (hd : ‖x-y‖ ≤ d) :
  rowSq x≤(1+η)*rowSq y+2*(1+η⁻¹)*d^2:=by
 rw [Prod.norm_def] at hd
 unfold rowSq
 linarith only [norm_shift (a:=x.1) (b:=y.1) hη (le_of_max_le_left hd),
  norm_shift (a:=x.2) (b:=y.2) hη (le_of_max_le_right hd)]
namespace qo
variable {A:qo K} {B:Menu K} {k:ℝ}
lemma Valid.qfQ (h:A.Valid B (exp k)) : ‖A.b‖ ≤ exp (15*k):=by
 simpa only [←kB,Nat.cast_ofNat] using h.1
lemma Valid.qpq (h:A.Valid B (exp k)):A.r≤ exp (15*k):=by
 simpa only [←kB,Nat.cast_ofNat] using h.2.1
lemma Valid.qeE (h:A.Valid B (exp k)):A.r⁻¹≤ exp (15*k):=by
 simpa only [←kB,Nat.cast_ofNat] using h.2.2.1
lemma Valid.qpp (h:A.Valid B (exp k)) (t:K) :
  exp (-(15*k))≤ A.q t:=by
 rw [exp_neg]
 exact (inv_le_of_inv_le₀ A.scale h.qeE).trans (qcZ _ A.scale _)
lemma Valid.qpo (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
  A.q t≤ A.q u+exp (-50*k):=by
 have hb:=h.qfQ
 have hr:=h.qeE
 have h₁:=(norm_sub_le t A.b).trans (kr ht hb)
 have h₂:=(norm_sub_le u A.b).trans (kr hu hb)
 have hd : ‖t-A.b‖ - ‖u-A.b‖ ≤ exp (-100*k):=by
  refine (norm_sub_norm_le _ _).trans ?_
  rwa [sub_sub_sub_cancel_right]
 apply sub_le_iff_le_add'.mp
 rw [q,q,gaugeQ,gaugeQ,add_sub_add_left_eq_sub,←mul_sub,sq_sub_sq]
 apply kl (ka
  (ka hd (kM (kh _) (kh _)))
  (inv_pos.mpr A.scale).le)
 refine (kO hr (kb (kr h₁ h₂)
  (kn _).le) (by positivity) (kn _).le).trans ?_
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right (show k≤15*k by linarith),max_self]
 linarith
end qo
namespace qo
variable {A:qo K} {B:Menu K} {k S:ℝ}
lemma Valid.qiP (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
  {x y:Row K} (hd : ‖x-y‖ ≤ exp (-100*k)) :
  A.q t+rowSq x≤ exp (exp (-k))*(A.q u+rowSq y):=by
 have hh:exp (-50*k)+2*(1+(exp (-k))⁻¹)*exp (-100*k)^2 ≤
   exp (-k)*A.q u:=by
  refine kl ?_ (ka (h.qpp _) (kn _).le)
  rw [←kI]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [neg_neg,max_eq_right (show 0≤ k by linarith)]
  rw [max_eq_left (by linarith)]
  linarith
 have hy:=kb (add_one_le_exp (exp (-k)))
  (kM (A.q_pos u).le (qK y))
 linarith only [hh,hy,h.qpo hk ht hu he,qpZ (kn (-k)) hd]
lemma Valid.q_log (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
  log (A.q t)≤ exp (-k)+log (A.q u):=by
 have hh:=h.qiP hk ht hu he (x:=0) (y:=0) (by simpa using (kn (-100*k)).le)
 have hz:rowSq (0:Row K)=0:=by simp [rowSq]
 rw [hz,add_zero,add_zero] at hh
 have hl:=log_le_log (A.q_pos _) hh
 rwa [log_mul (kn _).ne' (A.q_pos _).ne',log_exp] at hl
lemma qja (A:qo K) (hS:0 < S) (t:K) (x:Row K) :
  log (A.wave S t x)=beta K/2*log (A.q t) -
   beta K*log (A.q t+rowSq (S⁻¹ • x)) - beta K*log S - log (qag K)/2:=by
 have hp:=A.q_pos t
 have hn:=A.qaK t
 have hr:=qK (S⁻¹ • x)
 have ho:=qcx K
 rw [wave,log_div (A.qhX _ _).ne' (kF (pow_pos hS _) hn).ne',
  qpg,log_pow,log_div hp.ne' (by positivity),
  log_mul (pow_pos hS _).ne' hn.ne',log_pow,vI,log_sqrt (by positivity),
  log_mul (pow_pos hp _).ne' ho.ne',log_pow,beta]
 ring
lemma Valid.qrA (h:A.Valid B (exp k)) (hk:1000≤ k) (hS:0 < S)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
  {x y:Row K} (hd : ‖x-y‖ ≤ S*exp (-100*k)) :
  A.wave S t x≤ exp (3*exp (-k))*A.wave S u y:=by
 have hh : ‖S⁻¹ • y - S⁻¹ • x‖ ≤ exp (-100*k):=by
  rw [←smul_sub,norm_smul,ky,abs_of_pos (inv_pos.mpr hS),norm_sub_rev,
   inv_mul_le_iff₀ hS]
  exact hd
 have ha:=h.qiP hk hu ht (by rwa [norm_sub_rev]) hh
 have hb:=h.q_log hk ht hu he
 have hl:=log_le_log (add_pos_of_pos_of_nonneg (A.q_pos _) (qK _)) ha
 rw [log_mul (kn _).ne' (add_pos_of_pos_of_nonneg (A.q_pos _) (qK _)).ne',
  log_exp] at hl
 rw [←log_le_log_iff (A.qbF hS t x) (kF (kn _) (A.qbF hS u y)),
  log_mul (kn _).ne' (A.qbF hS _ _).ne',log_exp,
  A.qja hS,A.qja hS]
 rcases qfU K with he'|he' <;> rw [he'] <;> linarith only [hb,hl,kn (-k)]
end qo
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
abbrev Coord (ι:Type):=ι→ℝ
abbrev Index (ι:Type):=ι→ℤ
abbrev Tile (ι:Type):=Index ι × Index ι
abbrev Block (ι:Type):=Coord ι × Coord ι
def value (a:Index ι):Coord ι:=fun i=>a i
def point (u:Tile ι):Block ι:=(value u.1,value u.2)
omit [Fintype ι] in
@[simp] theorem qiX (a b:Index ι):value (a-b)=value a - value b:=by
 ext i; simp [value]
omit [Fintype ι] in
@[simp] theorem qry (a b:Index ι):value (a+b)=value a+value b:=by
 ext i; simp [value]
@[simp] theorem qbx (a b:Tile ι):point (a-b)=point a - point b:=by
 simp only [point,Prod.fst_sub,Prod.snd_sub,qiX,Prod.mk_sub_mk]
@[simp] theorem qhS (a b:Tile ι):point (a+b)=point a+point b:=by
 simp only [point,Prod.fst_add,Prod.snd_add,qry,Prod.mk_add_mk]
def voxel (a:Index ι):Set (Coord ι):=
 Set.univ.pi (fun i=>Set.Ico (value a i) (value a i+1))
lemma qaO (a:Index ι):MeasurableSet (voxel a):=
 MeasurableSet.univ_pi (fun _=> measurableSet_Ico)
lemma qfc (a:Index ι):volume (voxel a)=1:=by
 simp [voxel,Real.volume_pi_Ico]
lemma qiZ {x:Coord ι} {a:Index ι} (h:x∈voxel a) :
  ‖x-value a‖ ≤ 1:=by
 apply (ko zero_le_one).mpr
 intro i
 have hi:=Set.mem_univ_pi.mp h i
 rw [Pi.sub_apply,ky,kN]
 exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
def cellId (x:Coord ι):Index ι:=fun i=> ⌊x i⌋
omit [Fintype ι] in
lemma qfb (x:Coord ι):x∈voxel (cellId x):=
 Set.mem_univ_pi.mpr fun _=>⟨Int.floor_le _,kz _⟩
omit [Fintype ι] in
lemma qbo {x:Coord ι} {a:Index ι} (h:x∈voxel a) :
  cellId x=a:=
 funext fun i=>Int.floor_eq_iff.mpr (Set.mem_univ_pi.mp h i)
def vN (ι:Type) [Fintype ι] (m:ℕ):Finset (Index ι):=
 Finset.Icc (fun _=> -(m:ℤ)) (fun _=>(m:ℤ))
def tileCube (ι:Type) [Fintype ι] (m:ℕ):Finset (Tile ι):=
 vN ι m ×ˢ vN ι m
lemma qef {a:Index ι} {m:ℕ} :
  a∈vN ι m ↔ ‖value a‖ ≤ m:=by
 rw [vN,Finset.mem_Icc,ko (ke _)]
 simp only [Pi.le_def,ky,kN,value,forall_and]
 norm_cast
lemma vm {x:Tile ι} {m:ℕ} :
  x∈tileCube ι m ↔ ‖point x‖ ≤ m:=by
 rw [tileCube,Finset.mem_product,qef,qef,point,Prod.norm_def,max_le_iff]
lemma qiv (ι:Type) [Fintype ι] (m:ℕ) :
  ((vN ι m).card:ℝ)=(2*(m:ℝ)+1)^kd ι:=by
 have he:((m:ℤ)+1+(m:ℤ)).toNat=2*m+1:=by omega
 simp [vN,Pi.card_Icc,Int.card_Icc,he]
lemma qeW (ι:Type) [Fintype ι] (m:ℕ) :
  ((tileCube ι m).card:ℝ)=((2*(m:ℝ)+1)^kd ι)^2:=by
 rw [tileCube,Finset.card_product,Nat.cast_mul,qiv,sq]
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
structure ql (K ι:Type) [RCLike K] [Fintype ι] where
 axes:Coord ι ≃ₗ[ℝ] Row K
 frame:Block ι ≃ₗ[ℝ] Mat K
 avol:MeasurePreserving axes
 fvol:MeasurePreserving frame
 aup : ∀ x, ‖axes x‖ ≤ 100*‖x‖
 alo : ∀ x, ‖axes.symm x‖ ≤ 100*‖x‖
 fup : ∀ x, ‖frame x‖ ≤ 100*‖x‖
 flo : ∀ x, ‖frame.symm x‖ ≤ 100*‖x‖
 size:kd ι≤4
namespace ql
variable (L:ql K ι)
lemma avol':MeasurePreserving L.axes.symm:=
 MeasurePreserving.symm L.axes.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.avol
lemma fvol':MeasurePreserving L.frame.symm:=
 MeasurePreserving.symm L.frame.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.fvol
def cells:Cells (Tile ι) K where
 box y:=L.frame.symm ⁻¹' (voxel y.1 ×ˢ voxel y.2)
 meas y:=((qaO _).prod (qaO _)).preimage L.fvol'.measurable
 unit y:=by
  rw [L.fvol'.measure_preimage ((qaO _).prod (qaO _)).nullMeasurableSet,
   Measure.volume_eq_prod,Measure.prod_prod,qfc,qfc,one_mul]
 disjoint:=by
  intro y z hyz
  apply Set.disjoint_left.mpr
  intro p hp hp'
  exact hyz (Prod.ext ((qbo hp.1).symm.trans (qbo hp'.1))
   ((qbo hp.2).symm.trans (qbo hp'.2)))
def atPoint (z:Mat K):Tile ι:=(cellId (L.frame.symm z).1,cellId (L.frame.symm z).2)
lemma covers (z:Mat K):z∈L.cells.box (L.atPoint z):=
 ⟨qfb _,qfb _⟩
def center (y:Tile ι):Mat K:=L.frame (point y)
@[simp] theorem qla (x y:Tile ι):L.center (x+y)=L.center x+L.center y:=by
 rw [center,qhS,map_add]; rfl
@[simp] theorem qge (x y:Tile ι):L.center (x-y)=L.center x - L.center y:=by
 rw [center,qbx,map_sub]; rfl
@[simp] theorem qmU (y:Tile ι):L.frame.symm (L.center y)=point y:=
 L.frame.symm_apply_apply _
lemma qgb {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y) :
  ‖L.frame.symm z - point y‖ ≤ 1:=by
 rw [Prod.norm_def,max_le_iff]
 exact ⟨qiZ hz.1,qiZ hz.2⟩
lemma qel {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y) :
  ‖z - L.center y‖ ≤ 100:=by
 have h:=(L.fup _).trans (ka (L.qgb hz) (by norm_num))
 rwa [map_sub,L.frame.apply_symm_apply,mul_one] at h
def left:Mat K→ₗ[ℝ] Row K:=
 L.axes.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp L.frame.symm.toLinearMap)
def right:Mat K→ₗ[ℝ] Row K:=
 L.axes.toLinearMap.comp ((LinearMap.snd ℝ _ _).comp L.frame.symm.toLinearMap)
set_option maxHeartbeats 2000000 in
lemma qmi:L.cells.qbV L.left L.right:=by
 let M:Index ι→ Measure (Row K):=fun i=>(volume.restrict (voxel i)).map L.axes
 have hm (i:Index ι):kU (M i):=by
  constructor
  rw [show M i=_ from rfl,Measure.map_apply L.avol.measurable MeasurableSet.univ,
   preimage_univ,Measure.restrict_apply_univ,qfc]
 refine ⟨?_,?_,M,M,hm,hm,?_⟩
 ·intro z
  refine ⟨L.frame (L.axes.symm z,0),?_⟩
  change L.axes (L.frame.symm _).1=_
  rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
 ·intro z
  refine ⟨L.frame (0,L.axes.symm z),?_⟩
  change L.axes (L.frame.symm _).2=_
  rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
 intro y
 have h:(volume.restrict (L.cells.box y)).map L.frame.symm =
   volume.restrict (voxel y.1 ×ˢ voxel y.2):=
  (L.fvol'.restrict_preimage ((qaO _).prod (qaO _))).map_eq
 change _=((volume.restrict _).map L.axes).prod ((volume.restrict _).map L.axes)
 rw [Measure.map_prod_map _ _ L.avol.measurable L.avol.measurable,
  Measure.prod_restrict,←Measure.volume_eq_prod,←h,
  Measure.map_map (L.avol.measurable.prodMap L.avol.measurable) L.fvol'.measurable]
 rfl
end ql
lemma qaI (t:K) (z:Mat K) : ‖normal t z‖ ≤ (1+‖t‖)*‖z‖:=by
 change ‖z.2 - t • z.1‖ ≤ _
 rw [add_mul,one_mul]
 exact (norm_sub_le _ _).trans <| kr (norm_snd_le _)
  ((norm_smul_le _ _).trans (ka (norm_fst_le _) (kh _)))
namespace ql
variable (L:ql K ι)
def cube (r:ℝ):=L.frame.symm ⁻¹' Metric.closedBall 0 r
lemma qoi {z:Mat K} {r:ℝ} : z∈L.cube r ↔ ‖L.frame.symm z‖ ≤ r:=by
 rw [cube,mem_preimage,mem_closedBall,dist_zero_right]
lemma qlJ {r:ℝ} (hr:0≤ r) :
  volume (L.cube r)=kV (((2*r)^kd ι)^2):=by
 rw [cube,L.fvol'.measure_preimage measurableSet_closedBall.nullMeasurableSet,
  show (0:Block ι)=(0,0) from rfl,←closedBall_prod_same,Measure.volume_eq_prod,
  Measure.prod_prod,Real.volume_pi_closedBall _ hr,
  ENNReal.ofReal_pow (by positivity:0≤(2*r)^kd ι),sq]
def bin (T d:ℝ) (j:Index ι):Set (Row K):=
 L.axes.symm ⁻¹' univ.pi (fun i=>Ico (T*value j i - d) (T*(value j i+1)+d))
lemma qfW (T d:ℝ) (j:Index ι):MeasurableSet (L.bin T d j):=
 (MeasurableSet.univ_pi fun _=> measurableSet_Ico).preimage L.avol'.measurable
lemma qfX {T d:ℝ} (hT:0 < T) (hd:0≤ d) (j:Index ι) :
  volume (L.bin T d j)=kV ((T+2*d)^kd ι):=by
 rw [bin,L.avol'.measure_preimage
  (MeasurableSet.univ_pi fun _=> measurableSet_Ico).nullMeasurableSet,
  Real.volume_pi_Ico,ENNReal.ofReal_pow (by positivity:0≤ T+2*d)]
 simp_rw [show ∀ x:ℝ,T*(x+1)+d-(T*x-d)=T+2*d by intro x; ring]
 simp
def number (T:ℝ) (x:Row K):Index ι:=cellId (T⁻¹ • L.axes.symm x)
lemma qaG {x:Row K} {T:ℝ} {j:Index ι} (hT:0 < T) :
  x∈L.bin T 0 j ↔ L.number T x=j:=by
 have he:x∈L.bin T 0 j ↔ T⁻¹ • L.axes.symm x∈voxel j:=by
  rw [bin,mem_preimage,voxel,Set.mem_univ_pi,Set.mem_univ_pi]
  simp only [mem_Ico,sub_zero,add_zero,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hT,
   inv_mul_lt_iff₀ hT]
 rw [he]
 exact ⟨qbo,fun h=>h ▸ qfb _⟩
lemma qaM {x y:Row K} {T:ℝ} (hT:0 < T)
  (h:L.number T x=L.number T y) : ‖x-y‖ ≤ 100*T:=by
 have hx:=(L.qaG hT).mpr h
 have hy:=(L.qaG hT (x:=y)).mpr rfl
 have hb : ‖L.axes.symm (x-y)‖ ≤ T:=by
  rw [map_sub]
  apply (ko hT.le).mpr
  intro i
  have hi:=Set.mem_univ_pi.mp hx i
  have hj:=Set.mem_univ_pi.mp hy i
  rw [Pi.sub_apply,ky,kN]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
 exact (L.axes.apply_symm_apply (x-y)) ▸
  ((L.aup _).trans (ka hb (by norm_num)))
lemma qnK {x y:Row K} {T d:ℝ} (hT:0 < T)
  (h:100*‖x-y‖ ≤ d):x∈L.bin T d (L.number T y):=by
 have hy:=(L.qaG hT (x:=y)).mpr rfl
 have ha:=(L.alo _).trans h
 rw [map_sub] at ha
 apply Set.mem_univ_pi.mpr
 intro i
 have hj:=Set.mem_univ_pi.mp hy i
 have hi:=(norm_le_pi_norm _ i).trans ha
 rw [Pi.sub_apply,ky,kN] at hi
 constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
def key (T:ℝ) (y:Tile ι) (t:K):=L.number T (normal t (L.center y))
end ql
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
structure qf where
 k:ℝ
 w:ℝ
 high:100000≤ k
 wide:10^8*k≤ w
namespace qf
variable (D:qf)
def δ:=exp (-D.k)
def L:=exp D.k
def W:=exp (D.k/2)
def T:=exp (D.w/16)
def S:=exp (D.w/4)
def R:= ⌈exp (D.w/2)⌉₊
def U:= ⌈exp (D.w/3)⌉₊
def E:=exp (2*D.w/5)
def d:=exp (3*D.k)
def H (ι:Type) [Fintype ι]:=(1+2*D.d/D.T)^kd ι
def V (ι:Type) [Fintype ι]:=((tileCube ι D.R).card:ℝ)
lemma big:1000≤ D.k:=by linarith [D.high]
lemma kp:0 < D.k:=by linarith [D.high]
lemma wp:0 < D.w:=by linarith [D.high,D.wide]
lemma dp:0 < D.δ:=kn _
lemma dle:D.δ≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr D.kp.le)
lemma Lb:100≤ D.L:=by
 unfold L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high]
lemma Wp:0 < D.W:=kn _
lemma Tp:0 < D.T:=kn _
lemma Sp:0 < D.S:=kn _
lemma Hp (ι:Type) [Fintype ι]:0 < D.H ι:=by unfold H d T; positivity
lemma Vp (ι:Type) [Fintype ι]:0 < D.V ι:=by rw [V,qeW]; positivity
lemma Rlo:exp (D.w/2)≤ D.R:=Nat.le_ceil _
lemma Ulo:exp (D.w/3)≤ D.U:=Nat.le_ceil _
lemma Rhi:Cap D.R (D.w/2+1):=(Cap.unit _).ceil (by linarith [D.wp])
lemma Uhi:Cap D.U (D.w/3+1):=(Cap.unit _).ceil (by linarith [D.wp])
lemma Rp:0 < (D.R:ℝ):=(kn _).trans_le D.Rlo
lemma qdf {a:ℝ} (ha:0≤ a) (ha':16*a≤ D.δ)
  (hi:kd ι≤4) :
  ((1+a)^kd ι)^2≤ exp (D.δ/2):=by
 have hb:(kd ι:ℝ)≤4:=by exact_mod_cast hi
 rw [←pow_mul]
 apply kl (ku (by positivity) ((add_comm (1:ℝ) a).le.trans (add_one_le_exp a)) _)
 rw [←kB,kH]
 push_cast
 nlinarith
lemma Hle (hi:kd ι≤4):(D.H ι)^2≤1+D.δ:=by
 have hb:16*(2*D.d/D.T)≤ D.δ:=by
  unfold d T δ
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.wide,D.high]
 apply kl (D.qdf (by unfold d T; positivity) hb hi)
 apply kl (exp_bound_div_one_sub_of_interval
  (by linarith [D.dp]) (by linarith [D.dle]))
 rw [kQ (by linarith [D.dle])]
 nlinarith [D.dle,D.dp]
lemma expand (hi:kd ι≤4) :
  ((2*(D.R+D.E))^kd ι)^2≤ exp D.δ*D.V ι:=by
 have hp:=D.Rp
 have he:16*(D.E/D.R)≤ D.δ:=by
  apply kl (ka
   (div_le_div_of_nonneg_left (kn _).le (kn _) D.Rlo) (by norm_num))
  unfold δ
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.wide,D.high]
 have h:=D.qdf (by unfold E; positivity) he hi
 rw [V,qeW,show 2*((D.R:ℝ)+D.E)=(1+D.E/D.R)*(2*D.R) by field_simp,
  mul_pow,mul_pow]
 exact kO (h.trans (kH.mpr (by linarith [D.dp])))
  (ku (by positivity) (ku (by positivity) (by linarith) _) _)
  (by positivity) (kn _).le
end qf
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω:Type}
namespace ql
variable (L:ql K ι) (D:qf)
structure qe (t:K):Prop where
 norm : ‖t‖ ≤ D.L
 lower : ∀ v:Block ι,v.1=0 ∨ v.2=0 →
  ‖v‖ ≤ exp (D.k/100)*‖normal t (L.frame v)‖
def data (p:Law Ω) (y:Ω→ Tile ι) (t:Ω→ K) :
  qT Ω (Tile ι) K (Index ι) where
 p:=p
 y:=y
 t:=t
 key:=L.key D.T
 N:=D.T^kd ι
 pos:=pow_pos D.Tp _
variable {L D}
lemma qe.diam {t:K} (h:L.qe D t) {x y:Tile ι}
  (he:L.key D.T x t=L.key D.T y t) (hf:x.1=y.1 ∨ x.2=y.2) :
  ‖point x - point y‖ ≤ exp (D.k/100)*(100*D.T):=by
 refine (h.lower _ ?_).trans ?_
 ·rcases hf with hf|hf
  ·left; simp [point,hf]
  ·right; simp [point,hf]
 rw [map_sub,map_sub]
 exact ka (L.qaM D.Tp he) (kn _).le
variable (L D)
include L in
set_option maxHeartbeats 2000000 in
lemma qgJ {α:Type} (F:Finset α) (f:α→ Index ι)
  (hi:Set.InjOn f (F:Set α))
  (hd : ∀ x∈F, ∀ y∈F, ‖value (f x) - value (f y)‖ ≤ exp (D.k/100)*(100*D.T)) :
  (F.card:ℝ)≤ D.W*D.T^kd ι:=by
 have ht:=D.Tp
 have hw:=D.Wp
 obtain h0|⟨y,hy⟩:=F.eq_empty_or_nonempty
 ·simp only [h0,Finset.card_empty,Nat.cast_zero]; positivity
 let r:=exp (D.k/100)*(100*D.T)
 have hr:0≤ r:=by unfold r; positivity
 have hc:F.card≤(vN ι ⌈r⌉₊).card:=by
  apply Finset.card_le_card_of_injOn (fun x=>f x-f y)
  ·intro x hx
   apply qef.mpr
   rw [qiX]
   exact (hd x hx y hy).trans (Nat.le_ceil r)
  intro a ha b hb h
  exact hi ha hb (sub_left_inj.mp h)
 have h₁:2*(⌈r⌉₊:ℝ)+1≤ exp (D.k/10)*D.T:=by
  apply kl (add_le_add_left (ka
   (Nat.ceil_lt_add_one hr).le (by norm_num:(0:ℝ)≤2)) 1)
  unfold r qf.T
  rw [←kI]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [max_eq_left (show 0≤ D.k/100+(100+D.w/16) by linarith [D.kp,D.wp])]
  rw [max_eq_left (by linarith [D.kp,D.wp])]
  linarith [D.high]
 apply kl (kk.mpr hc)
 rw [qiv]
 apply kl (ku (by positivity) h₁ _)
 rw [mul_pow,←kB]
 refine kb (kH.mpr ?_) (by positivity)
 have hs:(kd ι:ℝ)≤4:=by exact_mod_cast L.size
 nlinarith [D.kp]
lemma narrow {p:Law Ω} {X:Ω→ Tile ι} {t:Ω→ K}
  (h : ∀ x∈p.space,L.qe D (t x)) :
  (L.data D p X t).vU D.W:=by
 classical
 intro u hu j F hF
 obtain ⟨z,hz,rfl⟩:=p.qA.mp hu
 constructor
 ·intro a
  apply L.qgJ D _ Prod.snd
  ·intro x hx y hy hxy
   simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
   exact Prod.ext ((hx).2.trans (hy).2.symm) hxy
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  obtain ⟨hx,ex⟩:=hx
  obtain ⟨hy,ey⟩:=hy
  exact (norm_snd_le (point x - point y)).trans
   ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inl (ex.trans ey.symm)))
 ·intro b
  apply L.qgJ D _ Prod.fst
  ·intro x hx y hy hxy
   simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
   exact Prod.ext hxy ((hx).2.trans (hy).2.symm)
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  obtain ⟨hx,ex⟩:=hx
  obtain ⟨hy,ey⟩:=hy
  exact (norm_fst_le (point x - point y)).trans
   ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inr (ex.trans ey.symm)))
lemma qml (j:Index ι) :
  volume (L.bin D.T D.d j)=kV (D.T^kd ι*D.H ι):=by
 have ht:=D.Tp
 rw [L.qfX ht (show 0≤ D.d from (kn _).le),qf.H,←mul_pow,
  show D.T*(1+2*D.d/D.T)=D.T+2*D.d by field_simp]
lemma qkL {t:K} (ht : ‖t‖ ≤ D.L) {y:Tile ι} {z:Mat K}
  (hz:z∈L.cells.box y):normal t z∈L.bin D.T D.d (L.key D.T y t):=by
 apply L.qnK D.Tp
 rw [←map_sub]
 apply kl (ka ((qaI _ _).trans
  (kO (add_le_add_right ht _) (L.qel hz) (kh _)
   (by unfold qf.L; positivity))) (by norm_num))
 unfold qf.d qf.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right D.kp.le]
 linarith [D.high]
lemma gain {p:Law Ω} {y:Ω→ Tile ι} {t:Ω→ K}
  (h : ∀ x∈p.space,L.qe D (t x)) {A:Menu K} {c:ℝ}
  (hg:jt A D.L D.δ c) :
  ∃ G:Tile ι→ qo K,(∀ z,(G z).Valid A D.L) ∧
   c≤ p.ent y/2+p.avg (fun x=>(G (y x)).score (t x) +
     log ((L.data D p y t).cost (y x) (t x))) +
     D.W/D.L+p.info (fun x=>(y x).1) (fun x=>(y x).2):=by
 apply (L.data D p y t).qlX hg D.Lb (fun x hx=>(h x hx).norm)
  (L.narrow D h) L.qmi (D.Hp ι) (L.qfW _ _) (L.qml D)
  _ (D.Hle L.size) D.dp.le
 intro a u hu z hz
 obtain ⟨x,hx,rfl⟩:=p.qA.mp ((L.data D p y t).qeJ hu)
 exact L.qkL D (h x hx).norm hz
end ql
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
def qq.Fits (T:qq K) (R:ℝ):=
 ∀ z,T.v z≠0 → ‖z‖ ≤ R
lemma qq.qgN (T:qq K) : ∀ᶠ R in atTop,T.Fits R:=by
 obtain ⟨C,hC⟩:=T.supp.isCompact.isBounded.exists_norm_le
 exact (eventually_ge_atTop C).mono fun R hR z hz =>
  (hC z (subset_tsupport _ hz)).trans hR
def Menu.Fits (A:Menu K) (R:ℝ):=∀ T,A.allows T→ T.Fits R
set_option maxHeartbeats 2000000 in
lemma qnS (K:Type) [RCLike K] :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ k:ℝ in atTop,
   ∃ A:Menu K,A.Fits (exp k)∧jt A (exp k) (exp (-k)) c:=by
 let ε:ℕ→ℝ:=fun i=>1/(i+1:ℝ)
 have hp (i):0 < ε i:=by unfold ε; positivity
 have he:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 choose T hT using fun i=>qru K (hp i)
 by_contra hn
 have hc (i:ℕ) : ∃ k:ℝ,i≤ k∧(T i).Fits (exp k) ∧
   ¬ ∃ A:Menu K,A.Fits (exp k)∧jt A (exp k) (exp (-k)) (ε i):=by
  have hf:=not_eventually.mp (fun h=>hn ⟨ε i,hp i,h⟩)
  exact ((((hf.and_eventually (tendsto_exp_atTop.eventually (T i).qgN))).and_eventually
   (eventually_ge_atTop (i:ℝ))).exists.imp (fun k ⟨⟨a,b⟩,c⟩=>⟨c,b,a⟩))
 choose k h₁ h₂ h₃ using hc
 let A:ℕ→ Menu K:=fun i =>
  ⟨fun V=>V.Fits (exp (k i)),ε i,hp i,T i,h₂ i,hT i⟩
 have hk:Tendsto k atTop atTop:=tendsto_atTop_mono h₁ tendsto_natCast_atTop_atTop
 have hL:=tendsto_exp_atTop.comp hk
 have hA:jI A:=⟨he,fun V=>hL.eventually V.qgN⟩
 obtain ⟨c,hc',hg⟩:=qnk hL hA (tendsto_exp_neg_atTop_nhds_zero.comp hk)
 obtain ⟨i,hi,hi'⟩:=(hg.and (he.eventually (gt_mem_nhds hc'))).exists
 exact h₃ i ⟨A i,fun _ h=>h,fun B=>hi'.le.trans (hi (kn _).le B)⟩
def qo.Ready (A:qo K) (D:qf):=
 ∃ B:Menu K,A.Valid B D.L∧B.Fits D.L
lemma qo.Ready.supp {A:qo K} {D:qf} (h:A.Ready D) :
  A.T.Fits D.L:=by
 obtain ⟨B,hB,hf⟩:=h
 exact hf _ hB.2.2.2
lemma qo.Ready.compare {A:qo K} {D:qf} (h:A.Ready D)
  {t u:K} (ht : ‖t‖ ≤ D.L) (hu : ‖u‖ ≤ D.L) (he : ‖t-u‖ ≤ exp (-100*D.k))
  {x y:Row K} (hd : ‖x-y‖ ≤ D.S*exp (-100*D.k)) :
  A.wave D.S t x≤ exp (3*D.δ)*A.wave D.S u y:=by
 obtain ⟨B,hB,_⟩:=h
 exact qo.Valid.qrA (k:=D.k) hB D.big D.Sp ht hu he hd
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qf} {A:qo K}
set_option maxHeartbeats 2000000 in
lemma qo.Ready.pullback (h:A.Ready D) {z:Mat K} (hz : ‖A.qE z‖ ≤ D.L) :
  ‖z‖ ≤ exp (30*D.k):=by
 obtain ⟨B,hB,_⟩:=h
 have hs:=sqrt_pos.mpr A.scale
 have hu:Cap (√A.r) (15*D.k/2):=
  (show Cap A.r (15*D.k) from ⟨A.scale.le,qo.Valid.qpq (k:=D.k) hB⟩).sqrt
 have hv:Cap (√A.r)⁻¹ (15*D.k/2):=by
  rw [←sqrt_inv]
  exact (show Cap A.r⁻¹ (15*D.k) from
   ⟨(inv_pos.mpr A.scale).le,qo.Valid.qeE (k:=D.k) hB⟩).sqrt
 have h₁ : ‖z.1‖ ≤ exp (10*D.k):=by
  have he:z.1=(√A.r)⁻¹ • (A.qE z).1:=(inv_smul_smul₀ hs.ne' _).symm
  rw [he,norm_smul,ky,abs_of_pos (inv_pos.mpr hs)]
  apply kl (ka ((norm_fst_le _).trans hz) (inv_pos.mpr hs).le)
  unfold qf.L
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.kp]
 have h₂ : ‖normal A.b z‖ ≤ exp (10*D.k):=by
  have he:normal A.b z = √A.r • (A.qE z).2:=(smul_inv_smul₀ hs.ne' _).symm
  rw [he,norm_smul,ky,abs_of_pos hs]
  apply kl (ka ((norm_snd_le _).trans hz) hs.le)
  unfold qf.L
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.kp]
 rw [Prod.norm_def]
 apply max_le (h₁.trans (kH.mpr (by linarith [D.kp])))
 rw [show z.2=normal A.b z+A.b • z.1 by rw [qB,sub_add_cancel]]
 refine (norm_add_le _ _).trans ((kr h₂ ((norm_smul_le _ _).trans
  (kO (qo.Valid.qfQ (k:=D.k) hB) h₁ (kh _) (kn _).le))).trans ?_)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right (by linarith [D.kp])]
 linarith [D.high]
lemma qo.Ready.radius (h:A.Ready D) {z:Mat K}
  (hz:A.qz D.S z≠0) : ‖z‖ ≤ D.S*exp (30*D.k):=by
 have hp:A.T.v (A.qE (D.S⁻¹ • z))≠0:=by
  intro he
  exact hz (by rw [qz,he,zero_div])
 have hu:=h.pullback (h.supp _ hp)
 rwa [norm_smul,ky,abs_of_pos (inv_pos.mpr D.Sp),inv_mul_le_iff₀ D.Sp] at hu
namespace ql
variable {L:ql K ι} {a:Tile ι} {z:Mat K}
lemma qdX (h:A.Ready D) (hz:z∈L.cells.box a) (ha:A.qz D.S z≠0) :
  ‖L.center a‖ ≤ D.S*exp (40*D.k):=by
 refine (norm_le_insert z _).trans ((kr (h.radius ha) (L.qel hz)).trans ?_)
 unfold qf.S
 rw [←kI (D.w/4) (40*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [D.high,D.wp])]
 linarith [D.high]
lemma qgW (h:A.Ready D) (hz:z∈L.cells.box a) (ha:A.qz D.S z≠0) :
  a∈tileCube ι D.U:=by
 rw [vm,←L.qmU]
 refine (L.flo _).trans ((ka (qdX h hz ha)
  (by norm_num:(0:ℝ)≤100)).trans (kl ?_ D.Ulo))
 unfold qf.S
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high,D.wide]
end ql
structure Coded (D:qf) (t u:K):Prop where
 bound : ‖t‖ ≤ D.L
 rep : ‖u‖ ≤ D.L
 close : ‖t-u‖ ≤ exp (-2000*D.k)
namespace Coded
variable {t u:K}
lemma self (ht : ‖t‖ ≤ D.L):Coded D t t:=
 ⟨ht,ht,by rw [sub_self,norm_zero]; exact (kn _).le⟩
lemma fine (h:Coded D t u) : ‖t-u‖ ≤ exp (-100*D.k):=
 h.close.trans (kH.mpr (by linarith [D.kp]))
lemma change (h:Coded D t u) {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) :
  ‖normal t z - normal u z‖ ≤ D.S*exp (-500*D.k):=by
 rw [qB,qB,sub_sub_sub_cancel_left,←sub_smul]
 refine (norm_smul_le _ _).trans ((kO (by rw [norm_sub_rev]; exact h.close : ‖u-t‖ ≤ exp (-2000*D.k))
  ((norm_fst_le _).trans hz) (kh _) (kn _).le).trans ?_)
 unfold qf.S
 rw [←kI (D.w/4) (-500*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.kp]
lemma combined {V:Type} [NormedAddCommGroup V] {x y z:V}
  (hx : ‖x-y‖ ≤ D.S*exp (-500*D.k)) (hz : ‖y-z‖ ≤ D.S*exp (-500*D.k)) :
  ‖x-z‖ ≤ D.S*exp (-100*D.k):=by
 refine (norm_sub_le_norm_sub_add_norm_sub x y z).trans ((kr hx hz).trans ?_)
 unfold qf.S
 rw [←kI (D.w/4) (-100*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_self]
 linarith [D.big]
lemma small:exp (5*D.k)≤ D.S*exp (-500*D.k):=by
 rw [qf.S,←kI,kH]
 linarith [D.wide,D.kp]
lemma qfi {L:ql K ι} {z:Mat K} {y:Tile ι}
  (ht : ‖t‖ ≤ D.L) (hz:z∈L.cells.box y) :
  ‖normal t z - normal t (L.center y)‖ ≤ D.S*exp (-500*D.k):=by
 rw [←map_sub]
 refine (qaI _ _).trans ((kO (add_le_add_right ht _)
  (L.qel hz) (kh _) (by unfold qf.L; positivity)).trans (kl ?_ small))
 unfold qf.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right D.kp.le]
 linarith [D.big]
lemma qlq (h:Coded D t u) (ha:A.Ready D)
  {L:ql K ι} {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y)
  (hp:A.qz D.S z≠0) :
  A.wave D.S t (normal t z)≤ exp (3*D.δ)*A.wave D.S u (normal u (L.center y)):=
 ha.compare h.bound h.rep h.fine
  (combined (qfi h.bound hz) (h.change (ql.qdX ha hz hp)))
lemma qlr (h:Coded D t u) (ha:A.Ready D)
  {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) {x:Row K}
  (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
  A.wave D.S u (normal u z)≤ exp (3*D.δ)*A.wave D.S t x:=
 ha.compare h.rep h.bound (by rw [norm_sub_rev]; exact h.fine)
  (combined (by rw [norm_sub_rev]; exact h.change hz) hx)
lemma qor (ht : ‖t‖ ≤ D.L) {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k))
  {x:Row K} (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
  ‖x‖ ≤ D.S*exp (80*D.k):=by
 apply (norm_le_insert (normal t z) x).trans
 apply kl (kr ((qaI _ _).trans (kO (add_le_add_right ht _) hz
  (kh _) (by unfold qf.L; positivity))) hx)
 unfold qf.S qf.L
 rw [←kI (D.w/4) (80*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right D.kp.le]
 rw [max_eq_left (by linarith [D.big])]
 linarith [D.big]
end Coded
namespace ql
variable (L:ql K ι) (D:qf) (A:qo K)
def energy (a:Tile ι):=√(√(∫ z in L.cells.box a,A.qz D.S z^4))
lemma qch (a:Tile ι):0≤ L.energy D A a:=sqrt_nonneg _
lemma qdK (a:Tile ι) :
  L.energy D A a^4 = ∫ z in L.cells.box a,A.qz D.S z^4:=by
 rw [energy,show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),
  sq_sqrt (integral_nonneg (fun _=>by exact kL (A.qbX D.Sp _) _))]
lemma qgB {a:Tile ι} (hh:0 < L.energy D A a) :
  ∃ z∈L.cells.box a,A.qz D.S z≠0:=by
 by_contra! hn
 have hx:(∫ z in L.cells.box a,A.qz D.S z^4) =
   ∫ _z in L.cells.box a,(0:ℝ):=
  setIntegral_congr_fun (L.cells.meas _) (fun z hz=>by simp [hn z hz])
 rw [←L.qdK,integral_zero] at hx
 exact (pow_pos hh 4).ne' hx
lemma qiF {f:Mat K→ℝ} (hf:Integrable f volume) (F:Finset (Tile ι)) :
  ∑ a∈F, ∫ z in L.cells.box a,f z = ∫ z in ⋃ a∈F,L.cells.box a,f z:=
 (integral_biUnion_finset F (fun _ _=>L.cells.meas _)
  (fun _ _ _ _ he=>L.cells.disjoint he) (fun _ _=>hf.integrableOn)).symm
lemma qmj (F:Finset (Tile ι)) : ∑ a∈F,L.energy D A a^4≤1:=by
 simp_rw [L.qdK]
 have hi:=A.qbW D.Sp (n:=4) (by decide)
 rw [L.qiF hi F,←A.qkv D.Sp]
 exact setIntegral_le_integral hi (Eventually.of_forall fun _=>kL (A.qbX D.Sp _) _)
set_option maxHeartbeats 2000000 in
lemma qmk (a:Tile ι) :
  (∫ z in L.cells.box a,A.qz D.S z^3)≤ L.energy D A a^3:=by
 let v:=L.energy D A a
 have hv:0≤ v:=L.qch D A a
 have h₃:=(A.qbW D.Sp (n:=3) (by decide)).integrableOn (s:=L.cells.box a)
 have h₄:=(A.qbW D.Sp (n:=4) (by decide)).integrableOn (s:=L.cells.box a)
 have he:v^4 = ∫ z in L.cells.box a,A.qz D.S z^4:=L.qdK D A a
 rcases hv.eq_or_lt with h|h
 ·have hf:=(integral_eq_zero_iff_of_nonneg
   (fun z=>kL (A.qbX D.Sp z) 4) h₄).mp
   (he.symm.trans (by rw [←h]; norm_num))
  have hg:(fun z=>A.qz D.S z^3)=ᵐ[volume.restrict (L.cells.box a)] 0:=by
   filter_upwards [hf] with z hz
   have hh:A.qz D.S z^4=0:=hz
   simp [eq_zero_of_pow_eq_zero hh]
  simp only [integral_congr_ae hg,Pi.zero_apply,integral_zero]
  exact kL hv _
 have hc:IntegrableOn (fun _z=>v^4) (L.cells.box a) volume:=
  integrableOn_const (by rw [L.cells.unit]; simp)
 have hu : ∀ z,A.qz D.S z^3*(4*v)≤3*A.qz D.S z^4+v^4:=by
  intro z
  generalize A.qz D.S z=x
  linarith only [kE (sq_nonneg (x-v))
   (show 0≤3*x^2+2*x*v+v^2 by nlinarith [sq_nonneg (x+v),sq_nonneg x])]
 have hh:=integral_mono (h₃.integrable.mul_const (4*v))
  ((h₄.integrable.const_mul 3).add hc) hu
 simp only [Pi.add_apply,integral_mul_const,integral_add (h₄.integrable.const_mul _) hc,integral_const_mul,
  setIntegral_const,Measure.real_def,L.cells.unit,ENNReal.toReal_one,one_smul,←he] at hh
 apply (mul_le_mul_iff_left₀ (show 0 < 4*v by positivity)).mp
 change _≤ v^3*(4*v)
 linarith only [hh]
def active:=(tileCube ι D.U).filter fun a=>0 < L.energy D A a
def pulse (u:K) (a:Tile ι):=
 L.energy D A a^3*A.wave D.S u (normal u (L.center a))
lemma pulse_pos (u:K) {a:Tile ι} (ha:a∈L.active D A):0<L.pulse D A u a:=
 kF (pow_pos (Finset.mem_filter.mp ha).2 _) (A.qbF D.Sp _ _)
def qcA (u:K):=∑ a∈L.active D A,L.pulse D A u a
variable {D A}
lemma qkV (ha:A.Ready D) {t u:K} (h:Coded D t u) (a:Tile ι) :
  (∫ z in L.cells.box a,A.weighted D.S t z)≤ exp (3*D.δ)*L.pulse D A u a:=by
 let B:=exp (3*D.δ)*A.wave D.S u (normal u (L.center a))
 have hb:0 < B:=kF (kn _) (A.qbF D.Sp _ _)
 have he : ∀ z∈L.cells.box a,A.weighted D.S t z≤ A.qz D.S z^3*B:=by
  intro z hz
  unfold qo.weighted
  by_cases hp:A.qz D.S z=0
  ·simp [hp]
  exact ka (h.qlq ha hz hp)
   (kL (A.qbX D.Sp _) _)
 apply kl (setIntegral_mono_on (A.qje D.Sp t).integrableOn
  ((A.qbW D.Sp (n:=3) (by decide)).mul_const B).integrableOn
  (L.cells.meas _) he)
 rw [integral_mul_const]
 apply kl (kb (L.qmk D A a) hb.le)
 unfold pulse B
 exact (mul_left_comm _ _ _).le
lemma qhY (ha:A.Ready D) {t u:K} (h:Coded D t u) :
  A.strength t≤ exp (3*D.δ)*L.qcA D A u:=by
 let C:=tileCube ι D.U
 have he : ∀ z ∉ ⋃ a∈C,L.cells.box a,A.weighted D.S t z=0:=by
  intro z hz
  have hp:A.qz D.S z=0:=by
   by_contra hp
   exact hz (mem_iUnion.mpr ⟨L.atPoint z,mem_iUnion.mpr
     ⟨qgW ha (L.covers z) hp,L.covers z⟩⟩)
  simp [qo.weighted,hp]
 have hsum:L.qcA D A u = ∑ a∈C,L.pulse D A u a:=by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a hx hn
  have hz:L.energy D A a=0:=le_antisymm (le_of_not_gt
   (fun h'=>hn (Finset.mem_filter.mpr ⟨hx,h'⟩))) (L.qch _ _ _)
  simp [pulse,hz]
 rw [←A.qrJ D.Sp,←setIntegral_eq_integral_of_forall_compl_eq_zero he,
  ←L.qiF (A.qje D.Sp t),hsum,Finset.mul_sum]
 exact Finset.sum_le_sum (fun _ _=>L.qkV ha h _)
lemma qG (ha:A.Ready D) {u:K} (hu : ‖u‖ ≤ D.L):0 < L.qcA D A u:=
 pos_of_mul_pos_right ((A.qeP u).trans_le (L.qhY ha (.self hu))) (kn _).le
def second (ha:A.Ready D) {u:K} (hu : ‖u‖ ≤ D.L):Law (Tile ι) where
 space:=L.active D A
 wt a:=L.pulse D A u a/L.qcA D A u
 pos _ h:=div_pos (L.pulse_pos D A u h) (L.qG ha hu)
 total:=by rw [←Finset.sum_div]; exact div_self (L.qG ha hu).ne'
lemma qqp (ha:A.Ready D) {t u:K} (h:Coded D t u) {a:Tile ι}
  (hx:a∈(L.second ha h.rep).space) :
  A.strength t*(L.second ha h.rep).wt a≤ exp (3*D.δ)*L.pulse D A u a:=by
 apply kl (kb (L.qhY ha h)
  ((L.second ha h.rep).pos _ hx).le)
 rw [ks]
 apply le_of_eq
 exact congrArg _ (mul_div_cancel₀ _ (L.qG ha h.rep).ne')
variable (D A)
def off (t:K) (b:Row K) (x:Tile ι):=normal t (L.center x) - b
def density (t:K) (b:Row K) (x:Tile ι):=A.wave D.S t (L.off t b x)^2
def vK (t:K) (b:Row K) (y x:Tile ι):=
 ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U ∧ ‖L.off t b x‖ ≤ D.S*exp (80*D.k)
lemma vW (t:K) (b:Row K) (x:Tile ι):0≤ L.density D A t b x:=
 sq_nonneg _
variable {D A L} {u t:K} {a b':Tile ι} {b:Row K}
lemma qhB (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
  ‖L.center a‖ ≤ D.S*exp (40*D.k) ∧
  ‖normal t (L.center a) - L.off t b (b'+a)‖ ≤ D.S*exp (-500*D.k):=by
 obtain ⟨z,hz,hp⟩:=L.qgB D A (Finset.mem_filter.mp hx).2
 refine ⟨qdX ha hz hp,?_⟩
 rw [off,L.qla,map_add,add_comm,add_sub_assoc,sub_add_cancel_left,norm_neg]
 exact hb
lemma qoU (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) {v:Tile ι} (hv:v∈tileCube ι D.R) :
  L.vK D t b (b'+v) (b'+a):=by
 obtain ⟨hz,hd⟩:=qhB ha h hx hb
 refine ⟨?_,Coded.qor h.bound hz hd⟩
 rw [add_sub_add_left_eq_sub,qbx,norm_sub_rev]
 exact norm_sub_le_of_le (vm.mp hv) (vm.mp (Finset.mem_filter.mp hx).1)
lemma qpm (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
  exp (A.score t)*(L.second ha h.rep).wt a^2 ≤
   exp (12*D.δ)*L.density D A t b (b'+a)*(L.energy D A a^3)^2:=by
 obtain ⟨hz,hd⟩:=qhB ha h hx hb
 have hl:=L.qqp ha h hx
 have hu:=h.qlr ha hz hd
 have he:=L.qch D A a
 rw [A.qmx,←mul_pow]
 apply kl (ku
  (kF (A.qeP t) ((L.second ha h.rep).pos _ hx)).le
  (hl.trans (ka
   (ka hu (kL he 3)) (kn _).le)) 2)
 unfold density
 rw [show 12*D.δ=4*(3*D.δ) by ring,
  show exp (4*(3*D.δ))=exp (3*D.δ)^4 by
   rw [←kB]; norm_num]
 exact le_of_eq (by ring)
end ql
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
namespace ql
variable (L:ql K ι) (D:qf) (t:K) (b:Row K)
def vM (j:Index ι):Set (Row K):=
 ⋂ v∈L.bin D.T 0 j, {x | ‖L.frame.symm (x,t • x+(b-v))‖ ≤ (D.R:ℝ)+D.E}
lemma qqq (j:Index ι):MeasurableSet (L.vM D t b j):=by
 have h:=L.frame.symm.continuous_of_finiteDimensional
 apply IsClosed.measurableSet
 apply isClosed_biInter
 intro v _
 apply isClosed_le _ continuous_const
 exact (h.comp (show Continuous (fun x:Row K=>(x,t • x+(b-v))) by fun_prop)).norm
def prism (j:Index ι):=L.bin D.T 0 j ×ˢ L.vM D t b j
lemma qhU (j:Index ι):MeasurableSet (L.prism D t b j):=
 (L.qfW _ _ _).prod (L.qqq _ _ _ _)
lemma qoZ {i j:Index ι} (hne:i≠j) :
  Disjoint (L.prism D t b i) (L.prism D t b j):=by
 refine Set.disjoint_left.mpr fun z hz hz'=>hne ?_
 exact ((L.qaG D.Tp).mp hz.1).symm.trans ((L.qaG D.Tp).mp hz'.1)
lemma qpL:MeasurePreserving (fun z:Mat K=>(b-normal t z,z.1)):=by
 have hn:MeasurePreserving (fun x:Row K=> -x) volume volume:=
  ⟨measurable_neg,Measure.map_neg_eq_self _⟩
 have hu:=((measurePreserving_add_left volume b).comp hn).prod
  (MeasurePreserving.id (volume:Measure (Row K)))
 rw [←Measure.volume_eq_prod] at hu
 simp only [sub_eq_add_neg]
 exact hu.comp (qeL t)
lemma qpa (j:Index ι) :
  (fun z:Mat K=>(b-normal t z,z.1)) ⁻¹' L.prism D t b j⊆L.cube (D.R+D.E):=by
 intro z hz
 have he:=mem_iInter₂.mp hz.2 _ hz.1
 rw [L.qoi]
 change ‖L.frame.symm (z.1,t • z.1+(b-(b-normal t z)))‖ ≤ _ at he
 rwa [sub_sub_cancel,qB,add_sub_cancel] at he
lemma qhV (J:Finset (Index ι)) :
  ∑ j∈J,volume (L.prism D t b j)≤ kV (exp D.δ*D.V ι):=by
 have hd:(J:Set (Index ι)).PairwiseDisjoint (L.prism D t b):=
  fun _ _ _ _ h=>L.qoZ D t b h
 have hm:MeasurableSet (⋃ j∈J,L.prism D t b j):=MeasurableSet.biUnion J.countable_toSet
  (fun j _=>L.qhU D t b j)
 have hr:0≤(D.R:ℝ)+D.E:=by unfold qf.E; positivity
 rw [←measure_biUnion_finset hd (fun _ _=>L.qhU D t b _),
  ←(qpL t b).measure_preimage hm.nullMeasurableSet]
 apply kl _ ((L.qlJ hr).le.trans (ENNReal.ofReal_le_ofReal (D.expand L.size)))
 apply measure_mono
 rw [Set.preimage_iUnion₂]
 exact iUnion₂_subset (fun j _=>L.qpa D t b j)
lemma qff (j:Index ι) :
  volume (L.bin D.T 0 j)=kV (D.T^kd ι):=by
 rw [L.qfX D.Tp le_rfl,mul_zero,add_zero]
lemma qip (j:Index ι):volume (L.vM D t b j) ≠ ∞:=by
 have he:=L.qhV D t b {j}
 rw [Finset.sum_singleton,prism,Measure.volume_eq_prod,Measure.prod_prod,L.qff] at he
 intro h
 exact (he.trans_lt ENNReal.ofReal_lt_top).ne
  (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr (pow_pos D.Tp _)).ne',h⟩))
lemma qqr (J:Finset (Index ι)) :
  ∑ j∈J,D.T^kd ι*volume.real (L.vM D t b j) ≤
   exp D.δ*D.V ι:=by
 have hu:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (L.qhV D t b J)
 have hp:=D.Tp
 have hv:=D.Vp ι
 have hf (j) (_:j∈J):volume (L.prism D t b j) ≠ ∞:=by
  rw [prism,Measure.volume_eq_prod,Measure.prod_prod,L.qff]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L.qip D t b j)
 rw [ENNReal.toReal_sum hf,ENNReal.toReal_ofReal (by positivity)] at hu
 apply kl _ hu
 apply Finset.sum_le_sum
 intro j _
 rw [prism,Measure.volume_eq_prod (Row K) (Row K),Measure.prod_prod,L.qff,ENNReal.toReal_mul,
  ENNReal.toReal_ofReal (by positivity),Measure.real_def]
def fog (A:qo K) (y:Tile ι) (z:Mat K):=
 kV (A.wave D.S t (normal t z+L.off t b y)^2)
lemma qmQ (A:qo K) (y:Tile ι) (X:Set (Row K)) :
  ∫⁻ z in X ×ˢ (univ:Set (Row K)),L.fog D t b A y z=volume X:=by
 have hm:Measurable (L.fog D t b A y):=by
  unfold fog
  simp only [qB]
  have:=(A.que D.S t).measurable
  fun_prop
 rw [Measure.volume_eq_prod (Row K) (Row K),←Measure.prod_restrict,
  Measure.restrict_univ,lintegral_prod _ hm.aemeasurable]
 have he (x:Row K) : ∫⁻ l,L.fog D t b A y (x,l)=1:=by
  simp only [fog,qB]
  rw [lintegral_sub_right_eq_self
   (fun l=>kV (A.wave D.S t (l+L.off t b y)^2)) (t • x),
   lintegral_add_right_eq_self (fun l=>kV (A.wave D.S t l^2)),A.qrB D.Sp]
 simp only [he,lintegral_const,Measure.restrict_apply_univ,one_mul]
lemma qmP (A:qo K) (y:Tile ι) (F:Finset (Tile ι))
  (X:Set (Row K)) (h : ∀ x∈F, ∀ z∈L.cells.box (x-y),z.1∈X) :
  ∑ x∈F, ∫⁻ z in L.cells.box (x-y),L.fog D t b A y z≤ volume X:=by
 have hd:(F:Set (Tile ι)).PairwiseDisjoint (fun x=>L.cells.box (x-y)):=
  fun _ _ _ _ hn=>L.cells.disjoint (fun h'=>hn (sub_left_inj.mp h'))
 rw [←lintegral_biUnion_finset hd (fun _ _=>L.cells.meas _),
  ←L.qmQ D t b A y X]
 apply lintegral_mono_set
 exact iUnion₂_subset fun x hx _ hz=>⟨h x hx _ hz,mem_univ _⟩
variable {L D t b}
lemma qqB :
  (D.U:ℝ)+(1+100*(D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T))≤ D.E:=by
 have hu:=D.Uhi
 unfold qf.S qf.T qf.E
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right (show D.w/4+-500*D.k≤ D.w/4+80*D.k by linarith [D.kp])]
 simp only [max_eq_left (show 100+D.w/16≤ D.w/4+80*D.k+1 by linarith [D.wp,D.high])]
 simp only [max_eq_right (show 0≤100+(D.w/4+80*D.k+1+1) by linarith [D.wp,D.high])]
 rw [max_eq_left (by linarith [D.wide,D.high])]
 linarith [D.wide,D.high]
lemma qgO (ht : ‖t‖ ≤ D.L) {y x:Tile ι} {z:Mat K}
  (hz:z∈L.cells.box (x-y)) :
  ‖normal t z+L.off t b y - L.off t b x‖ ≤ D.S*exp (-500*D.k):=by
 rw [show normal t z+L.off t b y - L.off t b x =
  normal t z - normal t (L.center (x-y)) by simp only [off,qge,map_sub]; abel]
 exact Coded.qfi ht hz
set_option maxHeartbeats 2000000 in
lemma qqz (ht : ‖t‖ ≤ D.L) {y x:Tile ι}
  (hx:L.vK D t b y x) {z:Mat K} (hz:z∈L.cells.box (x-y)) :
  z.1∈L.vM D t b (L.key D.T y t):=by
 apply mem_iInter₂.mpr
 intro v hv
 have h₁:=L.qaM D.Tp ((L.qaG D.Tp).mp hv)
 have h₂:=(norm_le_insert (L.off t b x) (normal t z+L.off t b y)).trans
  (kr hx.2 ((norm_sub_rev _ _).le.trans (qgO ht hz)))
 have h₃ : ‖normal t z - (b-v)‖ ≤
   D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T:=by
  rw [show normal t z - (b-v) =
   (normal t z+L.off t b y)+(v-normal t (L.center y)) by unfold off; abel]
  exact (norm_add_le _ _).trans (kr (h₂.trans_eq (add_comm _ _)) h₁)
 let z':Mat K:=(z.1,t • z.1+(b-v))
 have h₄ : ‖z-z'‖ = ‖normal t z - (b-v)‖:=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
   max_eq_right (kh _),qB,sub_sub]
 have h₅:=(norm_le_insert (point (x-y)) (L.frame.symm z)).trans
  (kr hx.1 ((norm_sub_rev _ _).le.trans (L.qgb hz)))
 change ‖L.frame.symm z'‖ ≤ _
 apply (norm_le_insert (L.frame.symm z) _).trans
 rw [←map_sub]
 have h₆:=(L.flo (z-z')).trans (ka (h₄.le.trans h₃) (by norm_num))
 linarith only [h₅,h₆,qqB (D:=D)]
end ql
namespace ql
variable (L:ql K ι) (D:qf) (t:K) (b:Row K)
variable {L D t b} {A:qo K}
lemma qlQ (ha:A.Ready D) (ht : ‖t‖ ≤ D.L) (b:Row K)
  (y x:Tile ι) :
  kV ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤
   ∫⁻ z in L.cells.box (x-y),L.fog D t b A y z:=by
 have hh : ∀ z∈L.cells.box (x-y),
   kV ((exp (6*D.δ))⁻¹*L.density D A t b x)≤ L.fog D t b A y z:=by
  intro z hz
  have hd:=qgO (b:=b) ht hz
  have hh:=ha.compare ht ht (Coded.self ht).fine
   (combined' hd)
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (kn _),density,
   show 6*D.δ=3*D.δ+3*D.δ by ring,kI,←sq,←mul_pow]
  exact ku (A.qbF D.Sp _ _).le hh _
 have he:=setLIntegral_mono' (μ:=volume) (L.cells.meas _) hh
 rwa [lintegral_const,Measure.restrict_apply_univ,L.cells.unit,mul_one] at he
where
 combined' {v w:Row K} (hv : ‖v-w‖ ≤ D.S*exp (-500*D.k)) :
   ‖w-v‖ ≤ D.S*exp (-100*D.k):=by
  rw [norm_sub_rev]
  exact hv.trans (ka
   (kH.mpr (by linarith [D.kp])) D.Sp.le)
lemma qqJ (ha:A.Ready D) (ht : ‖t‖ ≤ D.L)
  {y:Tile ι} (F:Finset (Tile ι)) (h : ∀ x∈F,L.vK D t b y x) :
  ∑ x∈F,L.density D A t b x ≤
   exp (6*D.δ)*volume.real (L.vM D t b (L.key D.T y t)):=by
 rw [←inv_mul_le_iff₀ (kn _),Measure.real_def,
  ←ENNReal.ofReal_le_iff_le_toReal (L.qip _ _ _ _),Finset.mul_sum,
  ENNReal.ofReal_sum_of_nonneg (fun x _ =>
   kE (inv_pos.mpr (kn _)).le (L.vW _ _ _ _ _))]
 exact (Finset.sum_le_sum fun _ _=>qlQ ha ht b y _).trans
  (L.qmP D t b A y F _ (fun x hx _ hz=>qqz ht (h x hx) hz))
end ql
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω:Type} {L:ql K ι} {D:qf}
structure jz (L:ql K ι) (D:qf) where
 test:Tile ι→ qo K
 ready : ∀ y,(test y).Ready D
 cost:Tile ι→ K→ℝ
 nn : ∀ y t,0≤ cost y t
 budget : ∀ (t:K) j (F:Finset (Tile ι)),
  (∀ y∈F,L.key D.T y t=j) → ∑ y∈F,cost y t≤ D.T^kd ι
namespace jz
variable (B:jz L D)
def earn (y:Tile ι) (t:K):=(B.test y).score t+log (B.cost y t)
def weight (y a:Tile ι):=L.energy D (B.test y) a
def refWt (t:K) (b:Row K) (y x:Tile ι):=
 exp (12*D.δ)*(B.cost y t*L.density D (B.test y) t b x)/D.V ι
def draw (y:Tile ι) {u:K} (hu : ‖u‖ ≤ D.L):=L.second (B.ready y) hu
lemma qal (y a:Tile ι):0≤ B.weight y a:=L.qch _ _ _
lemma qjb (y:Tile ι) (F:Finset (Tile ι)) : ∑ a∈F,B.weight y a^4≤1:=
 L.qmj _ _ _
lemma qrG (y a:Tile ι):B.weight y a≤1:=by
 have he:=B.qjb y {a}
 rw [Finset.sum_singleton] at he
 exact le_of_not_gt fun hh=>he.not_gt (one_lt_pow₀ hh (by decide))
lemma qie (t:K) (b:Row K) (y x:Tile ι):0≤ B.refWt t b y x:=
 kT (kE (kn _).le (kE (B.nn y t) (L.vW _ _ _ _ _)))
  (D.Vp ι).le
lemma qmc {y a:Tile ι} {u:K} {hu : ‖u‖ ≤ D.L}
  (ha:a∈(B.draw y hu).space):a∈tileCube ι D.U:=
 (Finset.mem_filter.mp ha).1
lemma step {v a f:Tile ι} {t u:K} (ht:Coded D t u)
  (hv:v∈tileCube ι D.R) (ha:a∈(B.draw (f+v) ht.rep).space)
  (hp:0 < B.cost (f+v) t)
  {b:Row K} (hb : ‖L.off t b f‖ ≤ D.S*exp (-500*D.k)) :
  L.vK D t b (f+v) (f+a) ∧
   exp (B.earn (f+v) t)/D.V ι*(B.draw (f+v) ht.rep).wt a^2 ≤
     B.refWt t b (f+v) (f+a)*(B.weight (f+v) a^3)^2:=by
 refine ⟨ql.qoU (B.ready _) ht ha hb hv,?_⟩
 have he:=ka (ql.qpm (B.ready _) ht ha hb)
  (div_pos hp (D.Vp ι)).le
 rw [earn,kI,kJ hp,refWt,weight,draw]
 exact kl (le_of_eq (by ring:_=_/_*(_*_))) (he.trans_eq (by ring))
lemma qmw {A:Menu K} {c:ℝ} (hg:jt A D.L D.δ c)
  (hA:A.Fits D.L) {p:Law Ω} {X:Ω→ Tile ι} {s:Ω→ K}
  (h : ∀ x∈p.space,L.qe D (s x)) :
  ∃ B:jz L D,(∀ x∈p.space,0 < B.cost (X x) (s x)) ∧
   c≤ p.ent X/2+p.avg (fun x=>B.earn (X x) (s x))+D.W/D.L +
     p.info (fun x=>(X x).1) (fun x=>(X x).2):=by
 let F:=L.data D p X s
 obtain ⟨G,hG,hi⟩:=L.gain D (y:=X) h hg
 exact ⟨⟨G,fun y=>⟨A,hG y,hA⟩,F.cost,F.qcb,F.qlB⟩,
  fun x hx=>F.qlC (F.obs x hx),hi⟩
end jz
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {L:ql K ι} {D:qf}
namespace jz
variable (B:jz L D)
lemma grouped (t:K) (b:Row K) (F:Finset (Tile ι)) :
  ∑ y∈F,B.cost y t*volume.real (L.vM D t b (L.key D.T y t)) ≤
   exp D.δ*D.V ι:=by
 let k:=fun y=>L.key D.T y t
 let J:=F.image k
 have hm : ∀ y∈F,k y∈J:=fun y hy=>Finset.mem_image_of_mem k hy
 rw [←Finset.sum_fiberwise_of_maps_to hm]
 apply kl _ (L.qqr D t b J)
 apply Finset.sum_le_sum
 intro j _
 have hh (y) (hy:y∈F.filter (fun y=>k y=j)):L.key D.T y t=j:=
  (Finset.mem_filter.mp hy).2
 apply kl _ (kb (B.budget t j _ hh) measureReal_nonneg)
 rw [Finset.sum_mul]
 exact Finset.sum_le_sum fun y hy=>by rw [hh _ hy]
lemma coverage {t:K} (ht : ‖t‖ ≤ D.L) (b:Row K)
  (Y:Finset (Tile ι)) (X:Tile ι→ Finset (Tile ι))
  (hp : ∀ y∈Y, ∀ x∈X y,L.vK D t b y x) :
  ∑ y∈Y, ∑ x∈X y,B.refWt t b y x≤ exp (19*D.δ):=by
 have hs (y) (hy:y∈Y) :
   ∑ x∈X y,B.refWt t b y x ≤
     (exp (18*D.δ)/D.V ι)*(B.cost y t*volume.real (L.vM D t b (L.key D.T y t))):=by
  simp only [refWt,←Finset.sum_div,←Finset.mul_sum]
  apply kl (div_le_div_of_nonneg_right (ka
   (ka (ql.qqJ (B.ready _) ht (X y) (hp y hy))
     (B.nn y t)) (kn _).le) (D.Vp ι).le)
  rw [show 18*D.δ=12*D.δ+6*D.δ by ring,kI]
  exact le_of_eq (by ring)
 refine (Finset.sum_le_sum hs).trans ?_
 rw [←Finset.mul_sum]
 apply kl (ka (B.grouped t b Y)
  (div_pos (kn _) (D.Vp ι)).le)
 have hv:=D.Vp ι
 rw [show 19*D.δ=18*D.δ+D.δ by ring,kI]
 exact le_of_eq (by field_simp)
lemma qpJ {t:K} (ht : ‖t‖ ≤ D.L) (b:Row K)
  (F:Finset (Tile ι × Tile ι)) (hp : ∀ z∈F,L.vK D t b z.1 z.2) :
  ∑ z∈F,B.refWt t b z.1 z.2≤ exp (19*D.δ):=by
 let Y:=F.image Prod.fst
 let Z:=fun y=>F.filter (fun z=>z.1=y)
 let X:=fun y=>(Z y).image Prod.snd
 have hh (y) (_:y∈Y) (x) (hx:x∈X y):L.vK D t b y x:=by
  obtain ⟨⟨y',x'⟩,hz,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hz',he⟩:=Finset.mem_filter.mp hz
  rw [←he]
  exact hp _ hz'
 rw [←Finset.sum_fiberwise_of_maps_to (fun z hz=>Finset.mem_image_of_mem Prod.fst hz)]
 apply kl _ (B.coverage ht b Y X hh)
 apply Finset.sum_le_sum
 intro y _
 have hi:InjOn Prod.snd (Z y:Set (Tile ι × Tile ι)):=by
  intro x hx z hz he
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
 rw [show X y=_ from rfl,Finset.sum_image hi]
 exact Finset.sum_le_sum fun z hz=>by rw [(Finset.mem_filter.mp hz).2]
end jz
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
abbrev Panel (γ ι:Type):=γ→ Tile ι
abbrev jb (γ ι:Type):=γ→ Index ι
abbrev qU (γ ι:Type):=Panel γ ι × Panel γ ι
def sideA (x:Panel γ ι):jb γ ι:=fun i=>(x i).1
def sideB (x:Panel γ ι):jb γ ι:=fun i=>(x i).2
def pick (i:γ) (z:qU γ ι):Tile ι × Tile ι:=(z.1 i,z.2 i)
omit [Fintype γ] [Fintype ι] in
lemma qhR {z w:qU γ ι} (h : ∀ i,pick i z=pick i w):z=w:=
 Prod.ext (funext fun i=>congrArg Prod.fst (h i)) (funext fun i=>congrArg Prod.snd (h i))
omit [Fintype γ] [Fintype ι] in
lemma qiu {x y:Panel γ ι} (h₁:sideA x=sideA y) (h₂:sideB x=sideB y) :
  x=y:=funext (fun i=>Prod.ext (congrFun h₁ i) (congrFun h₂ i))
def lawPi (p:γ→ Law α):Law (γ→α) where
 space:=Fintype.piFinset fun i=>(p i).space
 wt z:= ∏ i,(p i).wt (z i)
 pos _ hz:=Finset.prod_pos fun i _=>(p i).pos _ (Fintype.mem_piFinset.mp hz i)
 total:=by
  rw [←Finset.prod_univ_sum (fun i=>(p i).space) (fun i=>(p i).wt)]
  simp [Law.total]
lemma qhk {p:γ→ Law α} {z:γ→α} :
  z∈(lawPi p).space ↔ ∀ i,z i∈(p i).space:=
 Fintype.mem_piFinset
def panels (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ):Finset (Panel γ ι):=
 Fintype.piFinset fun _=>tileCube ι m
def streams (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ):Finset (jb γ ι):=
 Fintype.piFinset fun _=>vN ι m
lemma panels_ne (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ):(panels γ ι m).Nonempty:=by
 refine ⟨0, Fintype.mem_piFinset.mpr ?_⟩
 intro i
 change (0,0)∈vN ι m ×ˢ vN ι m
 simp [vN,Finset.mem_Icc,Pi.le_def]
lemma qhO (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ) :
  (panels γ ι m).card=(tileCube ι m).card^kd γ:=by
 simp [panels,Fintype.card_piFinset]
lemma qqQ (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ) :
  (panels γ ι m).card=(streams γ ι m).card^2:=by
 simp [qhO,streams,tileCube,Fintype.card_piFinset,mul_pow,sq]
lemma qct {y:Panel γ ι} {m:ℕ} :
  y∈panels γ ι m ↔ ∀ i,y i∈tileCube ι m:=Fintype.mem_piFinset
namespace qf
variable (D:qf)
def firstLaw (γ ι:Type) [Fintype γ] [Fintype ι]:Law (Panel γ ι):=
 Law.uniform _ (panels_ne γ ι D.R)
lemma qaD {v:Panel γ ι} : v∈(D.firstLaw γ ι).space ↔
  ∀ i,v i∈tileCube ι D.R:=qct
lemma entropy (γ ι:Type) [Fintype γ] [Fintype ι] :
  (D.firstLaw γ ι).ent id=kd γ*log (D.V ι):=by
 rw [firstLaw,Law.qdP,qhO,Nat.cast_pow,log_pow,V]
lemma qmp (γ ι:Type) [Fintype γ] [Fintype ι] :
  (D.firstLaw γ ι).ent id=2*log (streams γ ι D.R).card:=by
 rw [firstLaw,Law.qdP,qqQ,Nat.cast_pow,log_pow,Nat.cast_ofNat]
end qf
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {β:Type}
set_option maxHeartbeats 2000000 in
lemma qow (D:qf) (p:Law Ω)
  (F:Ω→ Panel γ ι) (X:Ω→α) (Y:Ω→β)
  (hl:p.jV X (sideA ∘ F)) (hr:p.jV Y (sideB ∘ F)) :
  (first p (D.firstLaw γ ι)).info (sideA ∘ y F) (sideB ∘ y F)≤ p.info X Y:=by
 let v:=D.firstLaw γ ι
 let q:=first p v
 let a:Ω × Panel γ ι→ jb γ ι:=fun z=>sideA z.2
 let b:Ω × Panel γ ι→ jb γ ι:=fun z=>sideB z.2
 let l:=joint a (fun z=>X z.1)
 let r:=joint b (fun z=>Y z.1)
 have h₁:q.jV l (sideA ∘ y F):=by
  intro z hz w hw he
  obtain ⟨ha,he'⟩:=Prod.mk.inj he
  have hx:=hl z.1 ((jq p v).mp hz).1 w.1 ((jq p v).mp hw).1 he'
  change sideA (F z.1)+a z=sideA (F w.1)+a w
  exact congrArg₂ (·+ ·) hx ha
 have h₂:q.jV r (sideB ∘ y F):=by
  intro z hz w hw he
  obtain ⟨hb,he'⟩:=Prod.mk.inj he
  have hx:=hr z.1 ((jq p v).mp hz).1 w.1 ((jq p v).mp hw).1 he'
  change sideB (F z.1)+b z=sideB (F w.1)+b w
  exact congrArg₂ (·+ ·) hx hb
 apply kl (q.qnm h₁ h₂)
 have hs (z) (hz:z∈q.space) (i:γ):=
  Finset.mem_product.mp ((D.qaD.mp ((jq p v).mp hz).2) i)
 have ha:q.ent a≤ log (streams γ ι D.R).card:=
  q.qcj (fun z hz=>Fintype.mem_piFinset.mpr fun i=>(hs z hz i).1)
 have hb:q.ent b≤ log (streams γ ι D.R).card:=
  q.qcj (fun z hz=>Fintype.mem_piFinset.mpr fun i=>(hs z hz i).2)
 have hl':q.ent l≤ q.ent a+p.ent X:=
  (q.subadd _ _).trans_eq (congrArg _ (qci p v X))
 have hr':q.ent r≤ q.ent b+p.ent Y:=
  (q.subadd _ _).trans_eq (congrArg _ (qci p v Y))
 have he:q.ent (joint l r)=p.ent (joint X Y)+v.ent id:=by
  have h:=p.qgG (r:=fun _=>v) (fun _=>v) (joint X Y) (fun _ _=>rfl)
  rw [p.qw] at h
  apply Eq.trans _ h
  apply q.vC
  intro z _ w _
  simp only [joint,l,r,a,b,Prod.mk.injEq]
  exact ⟨fun ⟨⟨ha,hx⟩,hb,hy⟩=>⟨qiu ha hb,hx,hy⟩,
   fun ⟨hv,hx,hy⟩=>⟨⟨congrArg _ hv,hx⟩,congrArg _ hv,hy⟩⟩
 rw [info,info,he,show v.ent id=_ from D.qmp γ ι]
 linarith only [hl',hr',ha,hb]
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {β:Type} (p:Law Ω) (o:γ→ℕ)
def before [Zero α] (i:γ) (z:γ→α):γ→α:=
 fun j=>if o j < o i then z j else 0
omit [Fintype γ] in
lemma qax [Zero α] {z w:γ→α} {i:γ} :
  before o i z=before o i w ↔ ∀ j,o j < o i→ z j=w j:=by
 constructor
 ·intro h j hj
  simpa [before,hj] using congrFun h j
 intro h
 ext1 j
 unfold before
 split
 ·apply h; assumption
 rfl
set_option maxHeartbeats 2000000 in
lemma qgF [Zero α] (ho:Function.Injective o) (Z:Ω→γ→α) :
  ∑ i,p.cond (fun z=>Z z i) (before o i ∘ Z)=p.ent Z:=by
 let showAt:=fun (s:Finset γ) (z:Ω) (i:γ)=>if i∈s then Z z i else 0
 suffices h : ∀ s:Finset γ,(∀ i∈s, ∀ j,o j < o i→ j∈s) →
   ∑ i∈s,p.cond (fun z=>Z z i) (before o i ∘ Z)=p.ent (showAt s) by
  simpa only [showAt,Finset.mem_univ,if_true] using h Finset.univ (fun _ _ _ _=>Finset.mem_univ _)
 intro s
 induction s using Finset.strongInductionOn with
 | _ s ih =>
  intro hs
  rcases s.eq_empty_or_nonempty with rfl|hne
  ·simp only [Finset.sum_empty,showAt,Finset.notMem_empty,if_false,p.qgD]
  obtain ⟨i,hi,hm⟩:=s.exists_max_image o hne
  have h' (j):j∈s.erase i ↔ o j < o i:=by
   rw [Finset.mem_erase]
   exact ⟨fun ⟨hn,hj⟩=>lt_of_le_of_ne (hm _ hj) (fun h=>hn (ho h)),
     fun h=>⟨by rintro rfl; exact lt_irrefl _ h,hs _ hi _ h⟩⟩
  have he:showAt (s.erase i)=before o i ∘ Z:=by
   funext z j
   simp only [showAt,before,Function.comp_apply,h']
  rw [←Finset.sum_erase_add _ _ hi,ih _ (Finset.erase_ssubset hi)
   (fun j hj k hk=>(h' _).mpr (hk.trans ((h' _).mp hj))),he,←p.chain]
  apply p.vC
  intro z _ w _
  simp only [joint,Prod.mk.injEq,Function.comp_apply,qax]
  constructor
  ·rintro ⟨ei,e⟩
   ext1 j
   unfold showAt
   split
   ·by_cases hji:j=i
    ·subst j; exact ei
    exact e j ((h' j).mp (Finset.mem_erase.mpr ⟨hji,by assumption⟩))
   rfl
  intro e
  exact ⟨by simpa [showAt,hi] using congrFun e i,fun j hj=>by
   simpa [showAt,hs i hi j hj] using congrFun e j⟩
lemma qit [Zero α] [Zero β] (ho:Function.Injective o) (Z:Ω→γ→α)
  (a:α→β) :
  ∑ i,p.cond (fun z=>a (Z z i)) (before o i ∘ Z)≤ p.ent (fun z i=>a (Z z i)):=by
 rw [←qgF p o ho (fun z i=>a (Z z i))]
 apply Finset.sum_le_sum
 intro i _
 apply p.jM
 intro z _ w _ h
 exact (qax o).mpr fun j hj=>congrArg a ((qax o).mp h j hj)
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
structure ji (L:ql K ι) (D:qf) (o:γ→ℕ) where
 table:γ→ Panel γ ι→ jz L D
namespace ji
variable (B:ji L D o)
def get (i:γ) (z:Panel γ ι):=B.table i (before o i z)
def total (z:Panel γ ι) (t:γ→ K):=∑ i,(B.get i z).earn (z i) (t i)
omit [Fintype γ] in
lemma qmZ {z w:Panel γ ι} {i:γ} (h : ∀ j,o j < o i→ z j=w j) :
  B.get i z=B.get i w:=by rw [get,get,(qax o).mpr h]
lemma qoD {A:Menu K} {c:ℝ} (hg:jt A D.L D.δ c) (hA:A.Fits D.L)
  {p:Law Ω} {s:Ω→ K} (hr : ∀ x∈p.space,L.qe D (s x))
  (X:Ω→ Tile ι) (Y:Ω→α) :
  ∃ T:α→ jz L D,
   (∀ x∈p.space,0 < (T (Y x)).cost (X x) (s x)) ∧
   c≤ p.cond X Y/2+p.avg (fun x=>(T (Y x)).earn (X x) (s x))+D.W/D.L +
     (p.cond (fun x=>(X x).1) Y+p.cond (fun x=>(X x).2) Y - p.cond X Y):=by
 have hsub (j:α):(p.given Y j).space⊆p.space:=by
  by_cases hj:j∈p.values Y
  ·rw [p.qbn hj]
   exact Finset.filter_subset _ _
  simp [Law.given,hj]
 choose T ht h using fun j=>jz.qmw hg hA (p:=p.given Y j) (X:=X)
  (fun x hx=>hr x (hsub j hx))
 refine ⟨T,fun x hx=>ht _ x ?_,?_⟩
 ·rw [p.qbn (p.qC Y hx)]
  exact p.qgL _ hx
 have hu:=(p.marginal Y).qcq (fun j _=>h j)
 simp only [info,Law.qQ,Law.qR,Law.vR,Law.qw,p.qmq] at hu
 exact kl hu (by
  rw [p.qdu]
  exact le_rfl)
set_option maxHeartbeats 2000000 in
lemma choose {A:Menu K} {c:ℝ} (hg:jt A D.L D.δ c) (hA:A.Fits D.L)
  {p:Law Ω} {s:Ω→γ→ K} (hr : ∀ x∈p.space, ∀ i,L.qe D (s x i))
  (ho:Function.Injective o) (X:Ω→ Panel γ ι) :
  ∃ B:ji L D o,
   (∀ x∈p.space, ∀ i,0 < (B.get i (X x)).cost (X x i) (s x i)) ∧
   kd γ*c≤ p.ent X/2+p.avg (fun x=>B.total (X x) (s x)) +
     kd γ*(D.W/D.L)+p.info (sideA ∘ X) (sideB ∘ X):=by
 choose T ht h using fun i=>qoD hg hA (p:=p) (fun x hx=>hr x hx i)
  (fun x=>X x i) (before o i ∘ X)
 refine ⟨⟨T⟩,fun x hx i=>ht i x hx,?_⟩
 have hu:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
 simp only [Finset.sum_const,Finset.card_univ,kx,Finset.sum_add_distrib,
  Finset.sum_sub_distrib,←Finset.sum_div,qgF p o ho X] at hu
 have h₁:=qit p o ho X Prod.fst
 have h₂:=qit p o ho X Prod.snd
 apply hu.trans
 rw [info]
 have hm:joint (sideA ∘ X) (sideB ∘ X)=fun z=>(sideA (X z),sideB (X z)):=rfl
 have he:p.ent (joint (sideA ∘ X) (sideB ∘ X))=p.ent X:=by
  apply p.vC
  intro x _ y _
  rw [hm,Prod.mk.injEq]
  exact ⟨fun ⟨a,b⟩=>qiu a b,fun h'=>by rw [h']; simp⟩
 simp only [total,Law.qfO,get,Function.comp_apply,he]
 exact kr le_rfl (sub_le_sub (kr h₁ h₂) le_rfl)
end ji
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
namespace ji
variable (B:ji L D o)
def law {u:γ→ K} (hu : ∀ i, ‖u i‖ ≤ D.L) (z:Panel γ ι):Law (Panel γ ι):=
 lawPi fun i=>(B.get i z).draw (z i) (hu i)
def jY (z:qU γ ι) (f:Panel γ ι):=
 ∏ i,(B.get i z.1).weight (z.1 i) (z.2 i - f i)
def response (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι):=
 ∏ i,(B.get i z.1).refWt (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)
def qdk (L:ql K ι) (D:qf) (o:γ→ℕ)
  (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι):=
 ∀ i,L.vK D (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)
lemma qdY (z:qU γ ι) (f:Panel γ ι):0≤ B.jY z f:=
 Finset.prod_nonneg fun i _=>(B.get i _).qal _ _
lemma qnw (z:qU γ ι) (f:Panel γ ι):B.jY z f≤1:=
 Finset.prod_le_one (fun i _=>(B.get i _).qal _ _)
  (fun i _=>(B.get i _).qrG _ _)
lemma qpP (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι) :
  0≤ B.response t b z:=Finset.prod_nonneg fun i _=>(B.get i _).qie _ _ _ _
lemma qpO {t:γ→ K} (ht : ∀ i, ‖t i‖ ≤ D.L) (b:γ→ Panel γ ι→ Row K)
  (F:Finset (qU γ ι)) (h : ∀ z∈F,qdk L D o t b z) :
  ∑ z∈F,B.response t b z≤ exp (kd γ*(19*D.δ)):=by
 rw [kB]
 unfold response
 apply qjX F o pick _ (kn _).le (fun _ _ _ _ he=>qhR he)
 intro i z _ E hE hp
 let f:=fun w:Tile ι × Tile ι =>
  (B.get i z.1).refWt (t i) (b i (before o i z.1)) w.1 w.2
 have he (w) (hw:w∈E):before o i w.1=before o i z.1:=
  (qax o).mpr (fun j hj=>congrArg Prod.fst (hp w hw j hj))
 refine ⟨f,?_,fun _ _=>(B.get i z.1).qie _ _ _ _,?_⟩
 ·intro w hw
  simp only [f,pick,get,he w hw]
 apply (B.get i z.1).qpJ (ht i) _
 intro x hx
 obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
 rw [←he w hw]
 exact h w (hE hw) i
lemma qma {u:γ→ K} {hu : ∀ i, ‖u i‖ ≤ D.L} {z a:Panel γ ι}
  (h:a∈(B.law hu z).space):a∈panels γ ι D.U:=
 qct.mpr fun i=>(B.get i z).qmc (qhk.mp h i)
lemma qpf {v a f:Panel γ ι} {t u:γ→ K} (h : ∀ i,Coded D (t i) (u i))
  (hv:v∈(D.firstLaw γ ι).space)
  (ha:a∈(B.law (fun i=>(h i).rep) (f+v)).space)
  (hp : ∀ i,0 < (B.get i (f+v)).cost ((f+v) i) (t i))
  (b:γ→ Panel γ ι→ Row K)
  (hb : ∀ i, ‖L.off (t i) (b i (before o i (f+v))) (f i)‖ ≤ D.S*exp (-500*D.k)) :
  qdk L D o t b (f+v,f+a) ∧
   exp (B.total (f+v) t - (D.firstLaw γ ι).ent id) *
     (B.law (fun i=>(h i).rep) (f+v)).wt a^2 ≤
     B.response t b (f+v,f+a)*(B.jY (f+v,f+a) f^3)^2:=by
 have hs (i):=(B.get i (f+v)).step (h i) (D.qaD.mp hv i)
  (qhk.mp ha i) (hp i) (hb i)
 refine ⟨fun i=>(hs i).1,?_⟩
 have hh:=Finset.prod_le_prod (s:=Finset.univ)
  (fun i _=>kE (div_pos (kn _) (D.Vp ι)).le (sq_nonneg _))
  (fun i _=>(hs i).2)
 simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
  Finset.card_univ,Finset.prod_pow] at hh
 simp only [qf.entropy,exp_sub,kB,kJ (D.Vp ι),total,exp_sum,
  law,lawPi,response,jY,Pi.add_apply,add_sub_cancel_left]
 exact hh
end ji
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
open Law.Noise
variable {L:ql K ι} {D:qf}
namespace qf
lemma qmy (D:qf) (hi:kd ι≤4) :
  ((tileCube ι (D.R+2*D.U)).card:ℝ)≤ exp D.δ*D.V ι:=by
 have he:4*(D.U:ℝ)+1≤ D.E:=by
  have h:=D.Uhi
  unfold E
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.wide,D.high]
 have hp:0 < D.E:=kn _
 apply kl _ (D.expand hi)
 rw [qeW]
 push_cast
 exact ku (by positivity) (ku (by positivity) (by linarith) _) _
end qf
namespace jz
variable (B:jz L D)
lemma qop {y x f:Tile ι} (he : ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U)
  (hp:B.weight y (x-f)^4≠0) :
  y-f∈tileCube ι (D.R+2*D.U):=by
 have hh:=(B.qal y (x-f)).lt_of_ne fun hz=>hp (by rw [←hz]; norm_num)
 obtain ⟨z,hz,h₀⟩:=L.qgB D (B.test y) hh
 have hu:=vm.mp (ql.qgW (B.ready y) hz h₀)
 rw [vm,show y-f=(x-f)-(x-y) by abel,qbx]
 push_cast
 exact (norm_sub_le_of_le hu he).trans (by linarith)
set_option maxHeartbeats 2000000 in
lemma fourth (f:Tile ι) (F:Finset (Tile ι × Tile ι))
  (hf : ∀ z∈F, ‖point (z.2-z.1)‖ ≤ (D.R:ℝ)+D.U) :
  ∑ z∈F,B.weight z.1 (z.2-f)^4≤ exp D.δ*D.V ι:=by
 let E:=F.filter fun z=>z.1-f∈tileCube ι (D.R+2*D.U)
 have he : ∑ z∈E,B.weight z.1 (z.2-f)^4 = ∑ z∈F,B.weight z.1 (z.2-f)^4:=
  Finset.sum_filter_of_ne (fun z hz h=>B.qop (hf z hz) h)
 let Y:=E.image Prod.fst
 have hc:Y.card≤(tileCube ι (D.R+2*D.U)).card:=by
  apply Finset.card_le_card_of_injOn (fun y=>y-f)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (Finset.mem_filter.mp hz).2
  exact fun _ _ _ _ h=>sub_left_inj.mp h
 rw [←he,←Finset.sum_fiberwise_of_maps_to
  (show ∀ z∈E,z.1∈Y from fun z hz=>Finset.mem_image_of_mem Prod.fst hz)]
 apply kl _ ((kk.mpr hc).trans (D.qmy L.size))
 conv_rhs=>rw [←mul_one (Y.card:ℝ),←kx,←Finset.sum_const]
 apply Finset.sum_le_sum
 intro y _
 let Z:=E.filter fun z=>z.1=y
 let g:=fun z:Tile ι × Tile ι=>z.2-f
 have hi:InjOn g (Z:Set (Tile ι × Tile ι)):=by
  intro z hz w hw h
  exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
   (sub_left_inj.mp h)
 apply kl _ (B.qjb y (Z.image g))
 rw [Finset.sum_image hi]
 exact Finset.sum_le_sum fun z hz=>by rw [(Finset.mem_filter.mp hz).2]
end jz
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
namespace ji
variable (B:ji L D o)
lemma qnv (f:Panel γ ι) (F:Finset (qU γ ι))
  (h : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U) :
  ∑ z∈F,B.jY z f^4≤ exp ((D.firstLaw γ ι).ent id+kd γ*D.δ):=by
 have hp:=D.Vp ι
 have he:exp ((D.firstLaw γ ι).ent id+kd γ*D.δ) =
   (exp D.δ*D.V ι)^kd γ:=by
  rw [D.entropy,add_comm,kI,kB,kB,kJ hp,mul_pow]
 rw [he]
 simp only [jY,←Finset.prod_pow]
 apply qjX F o pick _ (by positivity) (fun _ _ _ _ he'=>qhR he')
 intro i z _ E hE hx
 let g:=fun w:Tile ι × Tile ι=>(B.get i z.1).weight w.1 (w.2-f i)^4
 refine ⟨g,?_,fun _ _=>kL ((B.get i z.1).qal _ _) _,?_⟩
 ·intro w hw
  rw [B.qmZ (z:=w.1) (w:=z.1) (fun j hj=>congrArg Prod.fst (hx w hw j hj))]
  rfl
 apply (B.get i z.1).fourth (f i)
 intro v hv
 obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
 exact h w (hE hw) i
def clipped (N:ℕ) (z:qU γ ι) (f:Panel γ ι):=
 max (exp (-(N:ℝ))) (B.jY z f)
lemma qlh (N:ℕ) (z:qU γ ι) (f:Panel γ ι) :
  exp (-(N:ℝ))≤ B.clipped N z f∧B.clipped N z f≤ exp (-(N:ℝ))*exp N:=by
 rw [←kI,neg_add_cancel,exp_zero]
 exact ⟨le_max_left _ _,max_le (exp_le_one_iff.mpr (by simp)) (B.qnw _ _)⟩
lemma qlf (f:Panel γ ι) (F:Finset (qU γ ι))
  (h : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
  {N:ℕ} (hN:(F.card:ℝ)≤ exp N) :
  ∑ z∈F,B.clipped N z f^4 ≤
   exp ((D.firstLaw γ ι).ent id+(1+kd γ*D.δ)):=by
 have hs (z:qU γ ι):B.clipped N z f^4 ≤
   exp (-(N:ℝ))^4+B.jY z f^4:=by
  unfold clipped
  rcases max_choice (exp (-(N:ℝ))) (B.jY z f) with he|he <;> rw [he] <;>
   linarith only [kL (B.qdY z f) 4,kL (kn (-(N:ℝ))).le 4]
 have hc:(F.card:ℝ)*exp (-(N:ℝ))^4≤1:=by
  apply kl (kb hN (by positivity))
  rw [←kB,←kI,exp_le_one_iff]
  push_cast
  linarith [ke (α:=ℝ) N]
 apply kl (Finset.sum_le_sum fun z _=>hs z)
 rw [Finset.sum_add_distrib,Finset.sum_const,kx]
 apply kl (kr hc (B.qnv f F h))
 rw [show ∀ x y:ℝ,x+(1+y)=1+(x+y) by intros; ring,kI 1]
 have hu:=one_le_exp_iff.mpr (kM ((D.firstLaw γ ι).qmo id)
  (kE (ke (α:=ℝ) (kd γ)) D.dp.le))
 nlinarith only [hu,Real.exp_one_gt_d9]
end ji
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
open qb
variable {β:Type} {p:Law qd} {f:ℂ→ jb γ ι} {t:qb→γ→ K} {V:qd→β}
def paired (f:ℂ→ jb γ ι) (a:qm):Panel γ ι:=
 fun i=>(f a.1 i,f a.2 i)
def fine (f:ℂ→ jb γ ι) (x:qd):=paired f (left x)
structure Trial (L:ql K ι) (D:qf) (o:γ→ℕ) (p:Law qd)
  (f:ℂ→ jb γ ι) (t:qb→γ→ K) (V:qd→β):Prop where
 ordered:Function.Injective o
 regular : ∀ x∈p.space, ∀ i,L.qe D (t (ofPair x) i)
 code : ∀ x∈p.space, ∀ z∈p.space,V x=V z →
  ∀ i, ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*D.k)
 motion : ∀ x∈p.space, ∀ z∈p.space,ofPair x=ofPair z →
  ∀ i,(∀ j,o j < o i → ‖point (fine f x j - fine f z j)‖ ≤ 2*D.R) →
   ‖normal (t (ofPair x) i) (L.center (fine f x i - fine f z i))‖ ≤ exp (5*D.k)
namespace Trial
variable (h:Trial L D o p f t V)
include h
lemma qfD :
  ∃ u:β→γ→ K,(∀ j i, ‖u j i‖ ≤ D.L) ∧
   ∀ z∈p.space, ∀ i,Coded D (t (ofPair z) i) (u (V z) i):=by
 have he (j:β) : ∃ u:γ→ K,(∀ i, ‖u i‖ ≤ D.L) ∧
   ∀ z∈p.space,V z=j → ∀ i,Coded D (t (ofPair z) i) (u i):=by
  by_cases hj:j∈p.values V
  ·obtain ⟨x,hx,rfl⟩:=p.qA.mp hj
   exact ⟨t (ofPair x),fun i=>(h.regular x hx i).norm,fun z hz he i =>
     ⟨(h.regular _ hz i).norm,(h.regular _ hx i).norm,h.code _ hz _ hx he i⟩⟩
  exact ⟨0,fun i=>by rw [Pi.zero_apply,norm_zero]; exact (kn _).le,
   fun z hz he=>False.elim (hj (p.qA.mpr ⟨z,hz,he⟩))⟩
 choose u hu he' using he
 exact ⟨u,hu,fun z hz=>he' _ z hz rfl⟩
set_option maxHeartbeats 2000000 in
lemma predict :
  ∃ b:qb→γ→ Panel γ ι→ Row K,
   ∀ z∈(first p (D.firstLaw γ ι)).space, ∀ i,
   ‖L.off (t (ofPair z.1) i) (b (ofPair z.1) i (before o i (y (fine f) z)))
     (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k):=by
 let q:=first p (D.firstLaw γ ι)
 let obs:=fun (i:γ) (z:qd × Panel γ ι)=>before o i (y (fine f) z)
 have aux (g:qb) (i:γ) (a:Panel γ ι) : ∃ b:Row K,
   ∀ z∈q.space,ofPair z.1=g→ obs i z=a →
   ‖L.off (t (ofPair z.1) i) b (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k):=by
  let P:=fun z:qd × Panel γ ι =>
   z∈q.space∧ofPair z.1=g∧obs i z=a
  by_cases hv : ∃ w,P w
  ·obtain ⟨w,hw,rfl,rfl⟩:=hv
   obtain ⟨hw,hv⟩:=(jq p (D.firstLaw γ ι)).mp hw
   refine ⟨normal (t (ofPair w.1) i) (L.center (fine f w.1 i)),?_⟩
   intro z hz he hu
   obtain ⟨hz,hv'⟩:=(jq p (D.firstLaw γ ι)).mp hz
   rw [ql.off,←he,←map_sub,←L.qge]
   apply kl (h.motion _ hz _ hw he i _) Coded.small
   intro j hj
   have hh:fine f z.1 j+z.2 j=fine f w.1 j+w.2 j:=
     (qax o).mp hu j hj
   rw [show fine f z.1 j - fine f w.1 j=w.2 j - z.2 j by
     apply sub_eq_sub_iff_add_eq_add.mpr; rw [hh,add_comm],qbx,two_mul]
   exact norm_sub_le_of_le (vm.mp (D.qaD.mp hv j))
     (vm.mp (D.qaD.mp hv' j))
  exact ⟨0,fun z hz hg ha=>False.elim (hv ⟨z,hz,hg,ha⟩)⟩
 choose b hb using aux
 exact ⟨b,fun z hz i=>hb _ _ _ z hz rfl rfl⟩
end Trial
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
open qb
variable {β:Type} {p:Law qd} {f:ℂ→ jb γ ι} {t:qb→γ→ K} {V:qd→β}
namespace Trial
variable (h:Trial L D o p f t V)
def qba (D:qf) (p:Law qd) (f:ℂ→ jb γ ι) (N:ℕ):=
 ∀ F:Finset (qU γ ι),
  (∀ z∈F, ∃ x∈p.space, ∃ v∈panels γ ι D.R, ∃ a∈panels γ ι D.U,
   z=(fine f x+v,fine f x+a))→(F.card:ℝ)≤ exp N
lemma qkt (B:ji L D o) (P:Finset ℂ) (F:Finset (qU γ ι))
  {N:ℕ} (hN:(F.card:ℝ)≤ exp N)
  (hh : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
  (f:ℂ→ jb γ ι) :
  ∑ z∈F,fourth P (fun a=>B.clipped N z (paired f a)) ≤
   P.card^2*exp ((D.firstLaw γ ι).ent id+(1+kd γ*D.δ)):=by
 simp only [fourth]
 rw [Finset.sum_comm]
 have hh':=Finset.sum_le_card_nsmul (P ×ˢ P) _ _
  (fun a _=>B.qlf (paired f a) F hh hN)
 rwa [Finset.card_product,kx,Nat.cast_mul,←sq] at hh'
include h
lemma lower {A:Menu K} {c:ℝ} (hg:jt A D.L D.δ c) (hA:A.Fits D.L) :
  ∃ B:ji L D o,
   (∀ z∈(first p (D.firstLaw γ ι)).space, ∀ i,
     0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) ∧
   kd γ*c ≤
     (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
     (first p (D.firstLaw γ ι)).avg (fun z=>B.total (y (fine f) z) (t (ofPair z.1))) +
     kd γ*(D.W/D.L)+p.info Scale.qr.source Scale.qr.target:=by
 obtain ⟨B,h₁,h₂⟩:=ji.choose hg hA (p:=first p (D.firstLaw γ ι))
  (s:=fun z=>t (ofPair z.1))
  (fun z hz=>h.regular _ ((jq _ _).mp hz).1) h.ordered (y (fine f))
 refine ⟨B,h₁,h₂.trans (kr le_rfl ?_)⟩
 exact qow D p (fine f) _ _ (fun _ _ _ _ he=>congrArg f he)
  (fun _ _ _ _ he=>congrArg f he)
set_option maxHeartbeats 2000000 in
lemma upper {P:Finset ℂ} {H C d:ℝ} {N:ℕ}
  (hC:qj C) (hc:0 < C) (hh:2≤ H) (hn:0 < P.card)
  (hz:p.space⊆qb.all P) (ha : ∀ x∈p.space,qu P H (ofPair x))
  (hn':exp (6*(N:ℝ))≤ H) (hN:qba D p f N)
  {α:Type} (J:qd→α)
  (hd:(first p (D.firstLaw γ ι)).cond (y (fine f)) (fun z=>J z.1) ≤
   p.cond (fine f) (joint J V)+d)
  (B:ji L D o) (hB : ∀ z∈(first p (D.firstLaw γ ι)).space, ∀ i,
     0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) :
  (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
     (first p (D.firstLaw γ ι)).avg (fun z=>B.total (y (fine f) z) (t (ofPair z.1))) ≤
   loss P.card N C (p.ent id)+kd γ*(19*D.δ)+d/2 +
     3*(1+kd γ*D.δ)/2:=by
 obtain ⟨u,hu,hc'⟩:=h.qfD
 obtain ⟨b,hb⟩:=h.predict
 let Q:=fun j=>B.law (hu j)
 let v:=D.firstLaw γ ι
 let F:=fine f
 let r:=second p F v Q V
 let s:=fun z=>B.total (y F z) (t (ofPair z.1))
 let R:=fun z g=>B.response (t g) (b g) z
 have step (z) (h':z∈r.space) :
   ji.qdk L D o (t (ofPair z.1.1)) (b (ofPair z.1.1)) (out F z) ∧
   exp (s z.1 - v.ent id)*(kernel F Q V z.1).wt z.2^2 ≤
     R (out F z) (ofPair z.1.1)*(B.jY (out F z) (F z.1.1)^3)^2:=by
  obtain ⟨hy,hk⟩:=(qbu p F v Q V).mp h'
  obtain ⟨hx,hv⟩:=(jq p v).mp hy
  exact B.qpf (hc' _ hx) hv hk (hB _ hy) _ (hb _ hy)
 apply hC.qnu (N:=N) (V:=V) (J:=J) (s:=s) (Q:=Q) (R:=R)
  (u:=fun z a=>B.clipped N z (paired f a)) hc hh hn hz ha hn' (kn (-(N:ℝ))) hd
 ·exact fun _ _ _ _=>B.qlh _ _ _
 ·apply qkt B P _ (hN _ ?_) _ f
  ·intro z hz'
   obtain ⟨w,hw,rfl⟩:=r.qA.mp hz'
   obtain ⟨hy,hk⟩:=(qbu p F v Q V).mp hw
   obtain ⟨hx,hv⟩:=(jq p v).mp hy
   exact ⟨_,hx,_,hv,_,B.qma (hu:=hu (V w.1.1)) (z:=y F w.1) hk,rfl⟩
  intro z hz' i
  obtain ⟨w,hw,rfl⟩:=r.qA.mp hz'
  exact ((step w hw).1 i).1
 ·intro g hg
  obtain ⟨x,hx,rfl⟩:=p.qA.mp hg
  apply B.qpO (fun i=>(h.regular x hx i).norm)
  intro z hz'
  obtain ⟨w,hw,he,rfl⟩:=r.qV.mp hz'
  rw [←he]
  exact (step w hw).1
 ·intro z hz'
  apply (step z hz').2.trans
  exact ka
   (ku (kL (B.qdY _ _) _)
     (ku (B.qdY _ _) (le_max_right _ _) _) _)
   (B.qpP _ _ _)
end Trial
end qa.qc
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ:Type}
open Law.Noise
variable [Fintype γ]
def qS (γ ι:Type) [Fintype γ] [Fintype ι]:=kd γ*(2*kd ι)
def flatten (z:Panel γ ι) (i:γ × (ι ⊕ ι)):ℤ:=
 Sum.elim (z i.1).1 (z i.1).2 i.2
omit [Fintype γ] [Fintype ι] in
lemma qmN:Function.Injective (flatten (γ:=γ) (ι:=ι)):=by
 intro z w h
 exact funext fun i=>Prod.ext (funext fun j=>congrFun h (i,.inl j))
  (funext fun j=>congrFun h (i,.inr j))
lemma qhN {F:Finset (Panel γ ι)} {r:ℝ} (hr:0≤ r)
  (h : ∀ x∈F, ∀ y∈F, ∀ i, ‖point (x i - y i)‖ ≤ r) :
  (F.card:ℝ)≤(r+1)^qS γ ι:=by
 rw [show qS γ ι=kd (γ × (ι ⊕ ι)) by
  rw [qS,Fintype.card_prod,Fintype.card_sum,two_mul]]
 apply qsQ F _ qmN hr
 rintro x hx y hy ⟨i,j|j⟩
 ·have hu:=(norm_le_pi_norm (value (x i - y i).1) j).trans
   ((norm_fst_le (point (x i - y i))).trans (h x hx y hy i))
  simp only [ky,value,Prod.fst_sub,Pi.sub_apply,Int.cast_sub] at hu
  exact (le_abs_self _).trans hu
 have hu:=(norm_le_pi_norm (value (x i - y i).2) j).trans
  ((norm_snd_le (point (x i - y i))).trans (h x hx y hy i))
 simp only [ky,value,Prod.snd_sub,Pi.sub_apply,Int.cast_sub] at hu
 exact (le_abs_self _).trans hu
end qa.qc
namespace qa.qc
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
lemma qhb {v w f g:Tile ι} {m:ℕ}
  (hv:v∈tileCube ι m) (hw:w∈tileCube ι m)
  {r:ℝ} (h : ‖point (f-g)‖ ≤ r) :
  ‖point ((f+v)-(g+w))‖ ≤ r+2*m:=by
 rw [add_sub_add_comm,qhS,qbx v w,two_mul]
 exact (norm_add_le _ _).trans (kr h
  (norm_sub_le_of_le (vm.mp hv) (vm.mp hw)))
namespace qf
variable (D:qf)
lemma budget :
  exp D.w+1+2*(D.R:ℝ)+1≤ exp (D.w+D.δ):=by
 have hr:=D.Rhi
 have h:2*(D.R:ℝ)+2≤ exp D.w*D.δ:=by
  rw [δ,←kI]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.wide,D.high]
 rw [kI]
 linarith only [h,ka (add_one_le_exp D.δ) (kn D.w).le]
lemma qnA {p:Law Ω} {X:Ω→ Panel γ ι} {J:Ω→α}
  (h : ∀ x∈p.space, ∀ z∈p.space,J x=J z →
   ∀ i, ‖point (X x i - X z i)‖ ≤ exp D.w+1) :
  (first p (D.firstLaw γ ι)).cond (y X) (fun z=>J z.1) ≤
   qS γ ι*(D.w+D.δ):=by
 let q:=first p (D.firstLaw γ ι)
 apply kl (q.qgj (kn (qS γ ι*(D.w+D.δ))) _) (log_exp _).le
 intro j _
 rw [kB]
 apply kl _ (ku (by positivity) D.budget _)
 apply qhN (by positivity)
 intro a ha b hb i
 obtain ⟨x,hx,ex,rfl⟩:=q.qV.mp ha
 obtain ⟨z,hz,ez,rfl⟩:=q.qV.mp hb
 obtain ⟨hx,hv⟩:=(jq p (D.firstLaw γ ι)).mp hx
 obtain ⟨hz,hw⟩:=(jq p (D.firstLaw γ ι)).mp hz
 exact qhb (D.qaD.mp hv i) (D.qaD.mp hw i)
  (h _ hx _ hz (ex.trans ez.symm) i)
lemma U_le:D.U≤ D.R:=
 Nat.ceil_mono (kH.mpr (by linarith [D.wp]))
lemma qkK {M:ℝ} (hm:D.w≤ M) :
  exp M+1+2*(D.R:ℝ)+1≤ exp (M+200):=by
 have hr:=D.Rhi
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_left (show 0≤ M by linarith [D.wp])]
 simp only [max_eq_left (show 100+(D.w/2+1)≤ M+1 by linarith [D.high,D.wide])]
 rw [max_eq_left (by linarith [D.wp])]
 linarith
end qf
set_option maxHeartbeats 2000000 in
lemma qkP {D:qf} {p:Law qd}
  {f:ℂ→ jb γ ι} {M:ℝ} {N:ℕ} (hm:D.w≤ M)
  (hh : ∀ x∈p.space, ∀ z∈p.space, ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp M+1)
  (hN:2*qS γ ι*(M+200)≤(N:ℝ)):Trial.qba D p f N:=by
 intro F hF
 have count (g:qU γ ι→ Panel γ ι) (m:ℕ) (h:m≤ D.R)
   (hg : ∀ z∈F, ∃ x∈p.space, ∃ v∈panels γ ι m,g z=fine f x+v) :
   ((F.image g).card:ℝ)≤ exp (qS γ ι*(M+200)):=by
  rw [kB]
  apply kl _ (ku (by positivity) (D.qkK hm) _)
  apply qhN (by positivity)
  intro u hu v hv i
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨a,ha,u,hu,eu⟩:=hg _ hz
  obtain ⟨b,hb,v,hv,ev⟩:=hg _ hw
  rw [eu,ev]
  apply kl (qhb (qct.mp hu i) (qct.mp hv i) (hh a ha b hb i))
  gcongr
 have h₁:=count Prod.fst D.R le_rfl (by
  intro z hz
  obtain ⟨x,hx,v,hv,a,_,rfl⟩:=hF _ hz
  exact ⟨_,hx,_,hv,rfl⟩)
 have h₂:=count Prod.snd D.U D.U_le (by
  intro z hz
  obtain ⟨x,hx,v,_,a,ha,rfl⟩:=hF _ hz
  exact ⟨_,hx,_,ha,rfl⟩)
 have hs:F⊆F.image Prod.fst ×ˢ F.image Prod.snd:=fun z hz =>
  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
 apply kl (kk.mpr (Finset.card_le_card hs))
 rw [Finset.card_product,Nat.cast_mul]
 apply kl (kO h₁ h₂ (by positivity) (by positivity))
 rw [←kI,kH]
 linarith
end qa.qc
namespace qa.qc
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:ql K ι} {D:qf} {o:γ→ℕ}
open qb
variable {β:Type} {p:Law qd} {f:ℂ→ jb γ ι} {t:qb→γ→ K} {V:qd→β}
namespace Trial
variable (h:Trial L D o p f t V)
include h in
lemma bound {A:Menu K} {c:ℝ} (hg:jt A D.L D.δ c) (hA:A.Fits D.L)
  {P:Finset ℂ} {H C:ℝ} {N:ℕ}
  (hC:qj C) (hc:0 < C) (hh:2≤ H) (hn:0 < P.card)
  (hz:p.space⊆qb.all P) (ha : ∀ x∈p.space,qu P H (ofPair x))
  (hn':exp (6*(N:ℝ))≤ H) (hN:qba D p f N)
  {α:Type} (J:qd→α)
  (hJ : ∀ x∈p.space, ∀ z∈p.space,J x=J z →
   ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp D.w+1)
  (hd:qS γ ι*D.w - 1≤ p.cond (fine f) (joint J V)) :
  kd γ*(c - (30*D.δ+D.W/D.L)) ≤
   loss P.card N C (p.ent id)+p.info Scale.qr.source Scale.qr.target+2:=by
 obtain ⟨B,hB,hl⟩:=h.lower hg hA
 have hu:=h.upper hC hc hh hn hz ha hn' hN J (d:=1+qS γ ι*D.δ)
  ((D.qnA hJ).trans (by linarith only [hd])) B hB
 have hn'':(qS γ ι:ℝ)≤ kd γ*8:=by
  rw [qS,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  gcongr
  exact_mod_cast (show 2*kd ι≤8 by have:=L.size; omega)
 linarith only [hl,hu,kb hn'' D.dp.le,
  kE (ke (α:=ℝ) (kd γ)) D.dp.le]
end Trial
end qa.qc
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {A:Finset qb}
def Large.widths (h:Large n q C):qf where
 k:=level q 10
 w:=level q 30
 high:=by linarith [h.tall (show (1:ℝ)≤10 by norm_num)]
 wide:=by linarith [h.step (show (10:ℝ)+1≤30 by norm_num),qk q 10]
def GapAt (K:Type) [RCLike K] (q:ℝ):=
 ∃ A:Menu K,A.Fits (exp (level q 10)) ∧
  jt A (exp (level q 10)) (exp (-level q 10))
   (1/q+(30*exp (-level q 10)+exp (-(level q 10/2))))
lemma qgQ (K:Type) [RCLike K] : ∀ᶠ q in atTop,GapAt K q:=by
 obtain ⟨c,hc,h⟩:=qnS K
 have hk:Tendsto (fun q=>level q 10) atTop atTop:=
  tendsto_exp_atTop.comp (((tendsto_id:Tendsto (id:ℝ→ℝ) atTop atTop).const_mul_atTop
   (show (0:ℝ) < 10 by norm_num)).atTop_div_const (by norm_num:(0:ℝ)<10000))
 have he:Tendsto (fun q=>1/q+(30*exp (-level q 10)+exp (-(level q 10/2))))
   atTop (𝓝 0):=by
  simpa only [Function.comp_apply,one_div,mul_zero,add_zero] using
   (tendsto_inv_atTop_zero (𝕜:=ℝ)).add
     (((tendsto_exp_neg_atTop_nhds_zero.comp hk).const_mul 30).add
      (tendsto_exp_neg_atTop_nhds_zero.comp (hk.atTop_div_const (by norm_num:(0:ℝ)<2))))
 filter_upwards [hk.eventually h,he.eventually (gt_mem_nhds hc)] with q hq hq'
 obtain ⟨A,hA,hA'⟩:=hq
 exact ⟨A,hA,fun B=>hq'.le.trans (hA' B)⟩
lemma GapAt.get (g:GapAt K q) (h:Large n q C) :
  ∃ A:Menu K,A.Fits h.widths.L ∧
   jt A h.widths.L h.widths.δ (1/q+(30*h.widths.δ+h.widths.W/h.widths.L)):=by
 have he:h.widths.W/h.widths.L=exp (-(level q 10/2)):=by
  rw [qf.W,qf.L,←exp_sub]
  change exp (level q 10/2-level q 10)=_
  congr 1; ring
 rw [he]
 exact g
def binLimit (q:ℝ):=⌈exp (2*q)⌉₊
lemma Large.qfV (h:Large n q C):Cap (binLimit q) (2*q+1):=
 (Cap.unit _).ceil (by linarith [h.ge])
lemma Large.qnM (h:Large n q C):exp (6*(binLimit q:ℝ))≤ middle q:=by
 have:=h.qfV
 rw [middle,kH]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.size]
set_option maxHeartbeats 2000000 in
lemma Large.charge (h:Large n q C) {a:ℝ} (hc:0 < C)
  (ha:3*Real.log n-q≤ a):loss n (binLimit q) C a≤302*q:=by
 have hn:=kA (α:=ℝ) |>.mpr h.pos
 have hb:=h.qfV
 have he:=h.const
 have hf:fee n (binLimit q) C≤ exp (150*q):=by
  rw [fee,h.log]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [h.ge])]
  linarith [h.size]
 have hf':0 < fee n (binLimit q) C:=by rw [fee,h.log]; positivity
 have hg:16*C*(n:ℝ)^3*L n≤ exp (150*q+3*Real.log n):=by
  rw [h.log]
  have:=h.num
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
 have hg':0 < 16*C*(n:ℝ)^3*L n:=by rw [h.log]; positivity
 unfold loss
 linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (150*q),log_exp (150*q+3*Real.log n)]
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {P E:Finset ℂ} {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ ι β:Type} [Fintype γ] [Fintype ι] [Fintype β] {R:Finset qd} {A:Finset qb}
omit [Fintype β] in
set_option maxHeartbeats 2000000 in
lemma qr.vk {L:ql K ι} {o:γ→ℕ}
  {f:ℂ→ qc.jb γ ι} {t:qb→γ→ K} {V:qd→β}
  (s:qr P E q A R) (h:qP P q C) (hc:0 < C)
  (hE:E⊆P) (hA : ∀ g∈A,qu P (middle q) g)
  (hg:GapAt K q) (hb:jf.count P.card≤ kd γ)
  (hp:Trial L h.widths o s.law f t V)
  (hN:Trial.qba h.widths s.law f (binLimit q))
  {α:Type} (J:qd→α)
  (hJ : ∀ x∈s.law.space, ∀ z∈s.law.space,J x=J z →
   ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
  (hd:qS γ ι*level q 30 - 1≤ s.law.cond (fine f) (joint J V)) :
  False:=by
 obtain ⟨B,hB,hg'⟩:=hg.get h.toLarge
 have ht:=hp.bound hg' hB h.incidences hc h.qeg h.pos
  (s.all_mem.trans (jT (Finset.offDiag_mono hE) _))
  (fun x hx=>hA _ (s.motions x hx)) h.qnM hN J hJ hd
 rw [add_sub_cancel_right] at ht
 have hu:=h.charge hc (a:=s.law.ent id)
  (by rw [qr.law,Law.qdP]; exact s.full h.toLarge)
 have hl:(100*q)^2≤(kd γ:ℝ):=by
  have hw:W P.card=100*q:=by rw [W,h.log,log_exp]
  rw [←hw]
  exact (Nat.le_ceil _).trans (kk.mpr hb)
 have h₁:10000*q≤ kd γ*(1/q):=by
  rw [←mul_div_assoc,kR h.posq]
  linarith only [hl]
 linarith only [ht,hu,h₁,s.qlT h.toLarge hE,h.ge]
lemma Large.qnP (h:Large n q C) {r:ℝ} (hr:r≤ level q 2300)
  (hd:(qS γ ι:ℝ)≤ level q 2) :
  2*qS γ ι*(3*r+200)≤(binLimit q:ℝ):=by
 apply kl _ (Nat.le_ceil _)
 apply kl (ka (add_le_add_left
  (ka hr (by norm_num:(0:ℝ)≤3)) 200) (by positivity))
 have hc:Cap (qS γ ι) (2*q/10000):=⟨ke _,hd⟩
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [h.ge])]
 linarith [h.size]
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ:Type} [Fintype γ]
def vh (t:qb→γ→ K) (x:qd) (i:γ × Bool):=
 if i.2 then RCLike.re (t (ofPair x) i.1) else RCLike.im (t (ofPair x) i.1)
def qbD (q:ℝ) (t:qb→γ→ K):=
 Mesh.bin (level q 20) 0 ∘ vh t
omit [Fintype γ] in
lemma qgi (t:qb→γ→ K) (x:qd) (i:γ × Bool) :
  |vh t x i| ≤ ‖t (ofPair x) i.1‖:=by
 unfold vh
 split
 ·exact RCLike.abs_re_le_norm _
 exact RCLike.abs_im_le_norm _
omit [Fintype γ] in
set_option maxHeartbeats 2000000 in
lemma qlk (h:Large n q C) {t:qb→γ→ K} {x z:qd}
  (he:qbD q t x=qbD q t z) (i:γ) :
  ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*level q 10):=by
 have hb (j:Bool):=Mesh.qaM (u:=vh t x) (v:=vh t z)
  (t:=level q 20) (a:=0) he (i,j)
 let w:=t (ofPair x) i - t (ofPair z) i
 have hr : |RCLike.re w| ≤ exp (-level q 20):=by
  rw [exp_neg,←one_div,kR (kn _),kP]
  simpa [w,vh,map_sub] using hb true
 have hi : |RCLike.im w| ≤ exp (-level q 20):=by
  rw [exp_neg,←one_div,kR (kn _),kP]
  simpa [w,vh,map_sub] using hb false
 have hu : ‖w‖ ≤ 2*exp (-level q 20):=by
  have h₁:=ku (kK _) hr 2
  have h₂:=ku (kK _) hi 2
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁,h₂,RCLike.norm_sq_eq_def (z:=w),sq_nonneg (exp (-level q 20)),
   kh w,kn (-level q 20)]
 apply hu.trans
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.step (show (10:ℝ)+1≤20 by norm_num),h.tall (show (1:ℝ)≤10 by norm_num)]
set_option maxHeartbeats 2000000 in
lemma qll (h:Large n q C) (hd:(kd γ:ℝ)≤ level q 2)
  {p:Law qd} {t:qb→γ→ K}
  (ht : ∀ x∈p.space, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
  p.ent (qbD q t)≤ level q 40:=by
 have hb (x) (hx:x∈p.space) (z) (hz:z∈p.space) (i:γ × Bool) :
   exp (level q 20) * |vh t x i - vh t z i| ≤ exp (level q 21):=by
  refine (ka ((abs_sub _ _).trans
   (kr ((qgi t x i).trans (ht _ hx _))
     ((qgi t z i).trans (ht _ hz _)))) (kn _).le).trans ?_
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_self]
  linarith [h.qt (show (10:ℝ)≤20 by norm_num),
   h.step (show (20:ℝ)+1≤21 by norm_num),h.tall (show (1:ℝ)≤20 by norm_num)]
 apply kl (Mesh.bound (qk q 21).le hb 0)
 rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
 have hc:Cap (kd γ) (2*q/10000):=⟨ke _,hd⟩
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [h.size])]
 linarith [h.size]
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {γ ι:Type} [Fintype γ] [Fintype ι]
variable {X:Type} (e:γ × ι ≃ X)
def rowAt (x:X→ℝ) (i:γ):Coord ι:=fun j=>x (e (i,j))
def tags (z:ℂ→ X→ℝ) (s b:ℝ) (a:ℂ):qc.jb γ ι:=
 fun i j=>Mesh.bin s b (z a) (e (i,j))
def joined (z:ℂ→ X→ℝ) (x:qd):=
 Sum.elim (z (qr.source x)) (z (qr.target x))
omit [Fintype γ] [Fintype ι] in
lemma qqY {z:ℂ→ X→ℝ} {s b:ℝ} {x y:qd} :
  fine (tags e z s b) x=fine (tags e z s b) y ↔
  (Mesh.bin s b ∘ joined z) x=(Mesh.bin s b ∘ joined z) y:=by
 constructor
 ·intro h
  ext1 k
  cases k with
  | inl l =>
   obtain ⟨⟨i,j⟩,rfl⟩:=e.surjective l
   exact congrFun (congrArg Prod.fst (congrFun h i)) j
  | inr l =>
   obtain ⟨⟨i,j⟩,rfl⟩:=e.surjective l
   exact congrFun (congrArg Prod.snd (congrFun h i)) j
 intro h
 exact funext fun i=>Prod.ext (funext fun j=>congrFun h (.inl (e (i,j))))
  (funext fun j=>congrFun h (.inr (e (i,j))))
omit [Fintype γ] in
lemma qiI (z:ℂ→ X→ℝ) (s b:ℝ) (x y:ℂ) (i:γ) :
  ‖value (tags e z s b x i - tags e z s b y i) -
   rowAt e (exp s • (z x - z y)) i‖ ≤ 1:=by
 apply (ko zero_le_one).mpr
 intro j
 let k:=e (i,j)
 simp only [Pi.sub_apply,ky,kN,value,Int.cast_sub,tags,rowAt,
  Mesh.bin,Pi.smul_apply,smul_eq_mul]
 constructor <;> linarith only [Int.floor_le (exp s*z x k+b),Int.floor_le (exp s*z y k+b),
  kz (exp s*z x k+b),kz (exp s*z y k+b)]
omit [Fintype γ] in
lemma qoP (z:ℂ→ X→ℝ) (s b:ℝ) (x y:qd) (i:γ) :
  ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i) -
   (rowAt e (exp s • (z (qr.source x) - z (qr.source y))) i,
    rowAt e (exp s • (z (qr.target x) - z (qr.target y))) i)‖ ≤ 1:=by
 rw [Prod.norm_def,max_le_iff]
 exact ⟨qiI e z s b _ _ _,qiI e z s b _ _ _⟩
omit [Fintype γ] in
lemma qiH {z:ℂ→ X→ℝ} {s b r:ℝ} {x y:qd}
  (hr:0≤ r) (hh : ∀ k,exp s * |joined z x k - joined z y k| ≤ r) (i:γ) :
  ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i)‖ ≤ r+1:=by
 rw [Prod.norm_def,max_le_iff]
 constructor <;> apply (ko (by linarith:0≤ r+1)).mpr
 ·intro j
  rw [ky]
  exact (Mesh.gap (joined z x) (joined z y) (.inl (e (i,j))) s b).trans
   (add_le_add_left (hh _) 1)
 intro j
 rw [ky]
 exact (Mesh.gap (joined z x) (joined z y) (.inr (e (i,j))) s b).trans
  (add_le_add_left (hh _) 1)
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {K:Type} [RCLike K] {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qd}
variable {X:Type} {e:γ × ι ≃ X} {o:γ→ℕ} {t:qb→γ→ K} {L:ql K ι}
variable [Fintype X] in
structure jX (L:ql K ι) (D:qf) (o:γ→ℕ)
  (e:γ × ι ≃ X) (T:ℝ) (t:γ→ K) (M:Module.End ℝ (X→ℝ)) :
  Prop where
 regular : ∀ i,L.qe D (t i)
 graph : ∀ x, ‖x‖ ≤ exp (3*T) →
  ∀ i,(∀ j,o j < o i → ‖rowAt e x j‖ ≤ exp D.w) →
  ‖normal (t i) (L.frame (rowAt e x i,rowAt e (M x) i))‖ ≤ 1
namespace jX
variable [Fintype X] {T:ℝ} {D:qf} {M:Module.End ℝ (X→ℝ)} {u:γ→ K}
lemma scales (D:qf):2*(D.R:ℝ)+1≤ exp D.w:=by
 have:=D.Rhi
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [D.wp])]
 linarith [D.high,D.wide]
set_option maxHeartbeats 2000000 in
lemma rounded (h:jX L D o e T u M)
  {a:X→ℝ} (ha : ‖a‖ ≤ exp (3*T)) {v:Panel γ ι}
  (hv : ∀ i, ‖point (v i) - (rowAt e a i,rowAt e (M a) i)‖ ≤ 1)
  (i:γ) (hp : ∀ j,o j < o i → ‖point (v j)‖ ≤ 2*D.R) :
  ‖normal (u i) (L.center (v i))‖ ≤ exp (5*D.k):=by
 let Z:=fun j=>(rowAt e a j,rowAt e (M a) j)
 have hz (j) (hj:o j < o i) : ‖rowAt e a j‖ ≤ exp D.w:=
  (norm_fst_le (Z j)).trans (((norm_le_insert (point (v j)) _).trans
   (kr (hp j hj) (hv j))).trans (scales D))
 have hh:=h.graph a ha i hz
 have hg : ‖L.frame (Z i) - L.center (v i)‖ ≤ 100:=by
  rw [ql.center,norm_sub_rev,←map_sub]
  exact (L.fup _).trans (by linarith only [show ‖point (v i) - Z i‖ ≤ 1 from hv i])
 apply (norm_le_insert (normal (u i) (L.frame (Z i))) _).trans
 rw [←map_sub]
 apply kl (kr hh ((qaI _ _).trans
  (kO (add_le_add_right (h.regular i).norm _) hg (kh _)
   (by unfold qf.L; positivity))))
 unfold qf.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right D.kp.le]
 rw [max_eq_right (by linarith [D.kp])]
 linarith [D.big]
end jX
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {P E:Finset ℂ} {q C:ℝ} {K:Type} [RCLike K] {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qd} {A:Finset qb}
namespace jj
variable (D:jj P q) {e:γ × ι ≃ D.Space} {t:qb→γ→ K}
lemma qbB (h:Large P.card q C) :
  level q 400≤ D.T∧D.T≤ level q 2300:=by
 rw [D.qbS]
 exact ⟨h.qt (by linarith [D.shape.bounds.1]),
  h.qt (by linarith [D.shape.bounds.2])⟩
lemma qdw (h:Large P.card q C) :
  (kd (D.Space ⊕ D.Space):ℝ)≤ level q 2:=by
 rw [Fintype.card_sum,Nat.cast_add]
 have hn:(kd D.Space:ℝ)≤ level q 1:=qi.qfs D.size
 linarith [h.step (show (1:ℝ)+1≤2 by norm_num),qk q 1]
lemma qdv (e:γ × ι ≃ D.Space) :
  qS γ ι=kd (D.Space ⊕ D.Space):=by
 rw [qS,Fintype.card_sum,←Fintype.card_congr e,Fintype.card_prod]
 ring
lemma qgA (s:qr P D.E q D.A R)
  (x) (hx:x∈s.law.space) (z) (hz:z∈s.law.space) (i) :
  |D.point x i - D.point z i| ≤ exp (D.T/level q 100):=by
 have hx':=Finset.mem_product.mp (s.qI hx)
 have hz':=Finset.mem_product.mp (s.qI hz)
 rw [←ky]
 cases i with
 | inl j =>
  exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.1 _ hz'.1)
 | inr j =>
  exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.2 _ hz'.2)
lemma room (h:Large P.card q C) {d:ℝ} (hd:d < D.T) :
  exp (d+level q 30)*exp (D.T/level q 100)≤ exp (3*D.T):=by
 have ht:=(qk ..).trans_le (D.qbB h).1
 have h₁:=h.qt (show (30:ℝ)≤400 by norm_num)
 have h₂:D.T/level q 100≤ D.T:=div_le_self ht.le
  (by linarith [h.tall (show (1:ℝ)≤100 by norm_num)])
 rw [←kI,kH]
 linarith [(D.qbB h).1]
lemma qmh [Nonempty ι] (h:Large P.card q C) (s:qr P D.E q D.A R)
  (e:γ × ι ≃ D.Space) (ht : ∀ x∈R, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
  ∃ d a b,Mesh.qfG s.law D.point (qbD q t) D.T (level q 30) d a b:=by
 have hγ:(kd γ:ℝ)≤ level q 2:=by
  apply kl _ (D.qdw h)
  rw [←D.qdv e,qS]
  exact_mod_cast Nat.le_mul_of_pos_right _ (by have:=Fintype.card_pos (α:=ι); omega)
 exact Mesh.qld h (D.qbB h).1 (D.qdw h)
  (D.qgA s) (qll h hγ (p:=s.law) ht) (D.qrb h s)
end jj
namespace jj
variable (D:jj P q) {o:γ→ℕ} {e:γ × ι ≃ D.Space} {t:qb→γ→ K} {L:ql K ι}
omit [Fintype γ] in
lemma qqW (h:Large P.card q C) (s:qr P D.E q D.A R)
  (e:γ × ι ≃ D.Space) {d:ℝ} (hd:d < D.T) (b:ℝ)
  (x) (hx:x∈s.law.space) (z) (hz:z∈s.law.space) (i:γ) :
  ‖qc.point (fine (tags e D.z (d+level q 30) b) x i -
   fine (tags e D.z (d+level q 30) b) z i)‖ ≤ exp (3*D.T)+1:=
 qiH e (kn _).le (fun k =>
  (ka (D.qgA s x hx z hz k) (kn _).le).trans
   (D.room h hd)) _
set_option maxHeartbeats 2000000 in
lemma qqX (h:Large P.card q C) (s:qr P D.E q D.A R)
  (ho:Function.Injective o)
  (hg : ∀ x∈R,jX L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x)))
  {d:ℝ} (hd:d < D.T) (b:ℝ) :
  Trial L h.widths o s.law (tags e D.z (d+level q 30) b) t (qbD q t):=by
 refine ⟨ho,fun x hx=>(hg _ hx).regular,fun _ _ _ _ hc=>qlk h hc,?_⟩
 intro x hx z hz he i hp
 let r:=d+level q 30
 let X:=exp r • (D.z (qr.source x) - D.z (qr.source z))
 have hb : ‖X‖ ≤ exp (3*D.T):=by
  have hu:=D.diameter _ (Finset.mem_product.mp (s.qI hx)).1
   _ (Finset.mem_product.mp (s.qI hz)).1
  rw [show X=_ from rfl,norm_smul,ky,abs_of_pos (kn _)]
  exact (ka hu (kn _).le).trans (D.room h hd)
 have hm:D.M (ofPair x) X=exp r • (D.z (qr.target x) - D.z (qr.target z)):=by
  unfold X
  rw [map_smul]
  have hx':=qb.qI (s.all_mem hx)
  have hz':=qb.qI (s.all_mem hz)
  rw [←he] at hz'
  exact congrArg (exp r • ·) (D.acts _ (s.motions _ hx) _ hx' _ hz').symm
 let f:=tags e D.z r b
 let v:Panel γ ι:=fine f x - fine f z
 have hv (j:γ) : ‖qc.point (v j) -
   (rowAt e X j,rowAt e (D.M (ofPair x) X) j)‖ ≤ 1:=by
  rw [hm]
  exact qoP e D.z r b x z j
 exact (hg x hx).rounded hb hv i hp
lemma exclude [Nonempty ι] (h:qP P q C) (hc:0 < C) (g:GapAt K q)
  (s:qr P D.E q D.A R) (hn:jf.count P.card≤ kd γ)
  (ho:Function.Injective o)
  (hg : ∀ x∈R,jX L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x))) :
  False:=by
 obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩:=D.qmh h.toLarge s e (t:=t)
  (fun x hx i=>((hg x hx).regular i).norm)
 let w:=level q 30
 let f:=tags e D.z (d+w) b
 let J:=Mesh.bin d a ∘ D.point
 have hs:=D.qqX h.toLarge s ho hg hd b
 have h₁:Trial.qba h.widths s.law f (binLimit q):=by
  apply qkP (M:=3*D.T) _ (D.qqW h.toLarge s e hd b)
  ·apply h.qnP (D.qbB h.toLarge).2
   rw [D.qdv e]; exact D.qdw h.toLarge
  change level q 30≤3*D.T
  linarith [(D.qbB h.toLarge).1,
   h.qt (show (30:ℝ)≤400 by norm_num),qk q 30]
 refine s.vk h hc D.sub D.mid g hn hs h₁ J ?_ ?_
 ·intro x _ z _ he i
  apply qiH e (kn _).le _ i
  intro j
  rw [kI,kP (exp d),ks]
  exact mul_le_of_le_one_right (kn _).le
   (Mesh.qaM (t:=d) (a:=a) (u:=D.point x) (v:=D.point z) he j)
 rw [D.qdv e]
 apply hk.trans_eq
 exact s.law.qgk (fun _ _ _ _ _=>(qqY e).symm)
end jj
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {K:Type} [RCLike K] {β:Type} [Fintype β]
namespace qH
open qi
structure jg (K β:Type) [RCLike K] [Fintype β] where
 map:Coord β ≃ₗ[ℝ] K
 vol:MeasurePreserving map
 up : ∀ x, ‖map x‖ ≤ 2*‖x‖
 lo : ∀ x, ‖x‖ ≤ ‖map x‖
 size:kd β≤2
namespace jg
variable (a:jg K β)
def double:Coord (β ⊕ β) ≃ₗ[ℝ] Row K:=
 (LinearEquiv.sumPiEquivProdPi ℝ β β (fun _=>ℝ)).trans (a.map.prodCongr a.map)
lemma qdI (x:Coord (β ⊕ β)) :
  a.double x=(a.map (x ∘ Sum.inl),a.map (x ∘ Sum.inr)):=rfl
lemma qcf:MeasurePreserving a.double:=
 (a.vol.prod a.vol).comp (volume_measurePreserving_sumPiEquivProdPi (fun _:β ⊕ β=>ℝ))
lemma double_up (x:Coord (β ⊕ β)):‖a.double x‖≤2*‖x‖:=by
  have hh (e:β→β ⊕ β):‖x ∘ e‖≤‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i=>norm_le_pi_norm x (e i)
  rw [qdI,Prod.norm_def]
  exact max_le ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))
    ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))
lemma qdJ (x:Coord (β ⊕ β)) : ‖x‖ ≤ ‖a.double x‖:=by
 apply (ko (kh _)).mpr
 rintro (j|j)
 ·exact (norm_le_pi_norm (x ∘ Sum.inl) j).trans ((a.lo _).trans (norm_fst_le (a.double x)))
 exact (norm_le_pi_norm (x ∘ Sum.inr) j).trans ((a.lo _).trans (norm_snd_le (a.double x)))
end jg
def axisR:jg ℝ Unit where
 map:=LinearEquiv.piUnique ℝ (fun _=>ℝ)
 vol:=volume_preserving_piUnique (fun _:Unit=>ℝ)
 up x:=(norm_le_pi_norm x default).trans (by linarith [kh x])
 lo x:=(ko (kh _)).mpr fun _=>le_rfl
 size:=by simp
def qiD:Bool ≃ Unit ⊕ Unit where
 toFun b:=if b then Sum.inl () else Sum.inr ()
 invFun:=Sum.elim (fun _=>true) (fun _=>false)
 left_inv b:=by cases b <;> rfl
 right_inv s:=by cases s <;> rfl
def axisPair:Coord Bool ≃ₗ[ℝ] Row ℝ:=
 (LinearEquiv.piCongrLeft ℝ (fun _=>ℝ) qiD).trans axisR.double
lemma qhM:MeasurePreserving axisPair:=
 axisR.qcf.comp (volume_measurePreserving_piCongrLeft (fun _=>ℝ) qiD)
lemma pair_norm (x:Coord Bool):‖axisPair x‖=‖x‖:=by
 change ‖(x true,x false)‖=‖x‖
 rw [Prod.norm_def]
 apply le_antisymm (max_le (norm_le_pi_norm x true) (norm_le_pi_norm x false))
 apply (ko (le_max_of_le_left (kh _))).mpr
 intro i
 cases i
 ·exact le_max_right _ _
 exact le_max_left _ _
def axisC:jg ℂ Bool where
 map:=axisPair.trans Complex.equivRealProdCLM.symm.toLinearEquiv
 vol:=(MeasurePreserving.symm Complex.measurableEquivRealProd
  Complex.volume_preserving_equiv_real_prod).comp qhM
 up x:=by
  let y:=Complex.equivRealProdCLM.symm (axisPair x)
  change ‖y‖ ≤ _
  refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
  have he:(y.re,y.im)=axisPair x:=Complex.equivRealProdCLM.apply_symm_apply _
  rw [←pair_norm,←he,Prod.norm_def,ky,ky,two_mul]
  exact kr (le_max_left _ _) (le_max_right _ _)
 lo x:=by
  let y:=Complex.equivRealProdCLM.symm (axisPair x)
  change ‖x‖ ≤ ‖y‖
  have he:(y.re,y.im)=axisPair x:=Complex.equivRealProdCLM.apply_symm_apply _
  rw [←pair_norm,←he,Prod.norm_def,ky,ky]
  exact max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)
 size:=by simp
lemma qfP (x:Coord Bool) :
  axisC.map x=(x true:ℂ)+(x false:ℂ)*Complex.I:=
 Complex.equivRealProdCLM_symm_apply (x true,x false)
def trade:Mat K→ₗ[ℝ] Mat K where
 toFun z:=((z.1.1,z.2.2),(z.2.1,z.1.2))
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma qro (z:Mat K):trade (trade z)=z:=rfl
lemma trade_vol:MeasurePreserving (trade (K:=K)):=by
  let T:=trade (K:=K)
  have he:T ∘ₗ T=LinearMap.id:=LinearMap.ext qro
  have hd:=congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have hu:|T.det|=1:=by
    rcases mul_self_eq_one_iff.mp hd with h|h <;> rw [h] <;> simp
  have hn:T.det ≠ 0:=fun h=>by simp [h] at hu
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  change volume.map T=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hu]
  simp
lemma trade_norm (z:Mat K):‖trade z‖=‖z‖:=by
  change ‖((z.1.1,z.2.2),(z.2.1,z.1.2))‖=‖z‖
  simp only [Prod.norm_def]
  exact le_antisymm (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))
    (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))
namespace jg
variable (a:jg K β)
def swapped:Block (β ⊕ β) ≃ₗ[ℝ] Mat K:=
 (a.double.prodCongr a.double).trans (LinearEquiv.ofInvolutive trade qro)
lemma swapped_norm (z:Block (β ⊕ β)) :
    ‖z‖≤‖a.swapped z‖ ∧ ‖a.swapped z‖≤2*‖z‖:=by
  change ‖z‖≤‖trade (a.double z.1,a.double z.2)‖ ∧
    ‖trade (a.double z.1,a.double z.2)‖≤_
  rw [trade_norm,Prod.norm_def,Prod.norm_def]
  exact ⟨max_le_max (a.qdJ _) (a.qdJ _),
    max_le ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩
def grid:ql K (β ⊕ β) where
 axes:=a.double
 frame:=a.swapped
 avol:=a.qcf
 fvol:=trade_vol.comp (a.qcf.prod a.qcf)
 aup x:=(a.double_up x).trans (by linarith [kh x])
 alo x:=by
  have h:=a.qdJ (a.double.symm x)
  rw [a.double.apply_symm_apply] at h
  linarith [kh x]
 fup x:=(a.swapped_norm x).2.trans (by linarith [kh x])
 flo x:=by
  have h:=(a.swapped_norm (a.swapped.symm x)).1
  rw [a.swapped.apply_symm_apply] at h
  linarith [kh x]
 size:=by rw [Fintype.card_sum]; have:=a.size; omega
lemma qep (u:K) (z:Block (β ⊕ β)) :
  normal u (a.grid.frame z) =
   ((a.double z.2).1-u*(a.double z.1).1,(a.double z.1).2-u*(a.double z.2).2):=rfl
end jg
namespace jg
variable (a:jg K β) {D:qf} {u:K}
lemma qnh (hu : ‖u‖ ≤ D.L) (hl:1≤ exp (D.k/100)*‖u‖) :
  a.grid.qe D u:=by
 have hp:1≤ exp (D.k/100):=one_le_exp_iff.mpr (by linarith [D.kp])
 have h₁ (x:K) : ‖x‖ ≤ exp (D.k/100) * ‖x‖:=
  le_mul_of_one_le_left (kh _) hp
 have h₂ (x:K) : ‖x‖ ≤ exp (D.k/100)*(‖u‖ * ‖x‖):=by
  rw [←ks]
  exact le_mul_of_one_le_left (kh _) hl
 refine ⟨hu,?_⟩
 rintro ⟨x,y⟩ (he|he)
 ·change x=0 at he
  subst x
  rw [a.qep]
  simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
   sub_zero,zero_sub,norm_neg,norm_mul,max_eq_right (kh _)]
  apply (a.qdJ y).trans
  rw [Prod.norm_def]
  exact max_le ((h₁ _).trans (ka (le_max_left _ _) (kn _).le))
   ((h₂ _).trans (ka (le_max_right _ _) (kn _).le))
 change y=0 at he
 subst y
 rw [a.qep]
 simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
  sub_zero,zero_sub,norm_neg,norm_mul,max_eq_left (kh _)]
 apply (a.qdJ x).trans
 rw [Prod.norm_def]
 exact max_le ((h₂ _).trans (ka (le_max_left _ _) (kn _).le))
  ((h₁ _).trans (ka (le_max_right _ _) (kn _).le))
lemma qdW {x y:Coord (β ⊕ β)} (hu:u≠0)
  (h:a.double y=(u*(a.double x).1,u⁻¹*(a.double x).2)) :
  normal u (a.grid.frame (x,y))=0:=by
 rw [a.qep]
 simp only [h,sub_self,mul_inv_cancel_left₀ hu,Prod.mk_zero_zero]
lemma qdV {x y y':Coord (β ⊕ β)} (hu : ‖u‖ ≤ D.L)
  (h:normal u (a.grid.frame (x,y'))=0) (he : ‖y-y'‖ ≤ exp (-4*D.k)) :
  ‖normal u (a.grid.frame (x,y))‖ ≤ 1:=by
 rw [←sub_zero (normal u _),←h,←map_sub,←map_sub]
 have hb : ‖(x,y)-(x,y')‖ ≤ exp (-4*D.k):=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
  exact max_le (kn _).le he
 refine (qaI _ _).trans ((kO (add_le_add_right hu _)
  (((a.grid).fup _).trans (ka hb (by norm_num)))
  (kh _) (by unfold qf.L; positivity)).trans ?_)
 unfold qf.L
 apply kl _ exp_zero.le
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right D.kp.le]
 linarith [D.big]
end jg
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ β:Type} [Fintype γ] [Fintype β]
namespace qH
open qi
set_option maxHeartbeats 2000000 in
lemma qcL {o:γ→ℕ} {G:qb→ Prop} {M:qb→ Module.End ℝ (γ × β→ℝ)}
  {B:γ→ qb→β→β→ℂ}
  (h:Large n q C) (hs:Stair o G B M (exp (-level q 140)))
  {g:qb} (hg:G g) (i:γ) (x:γ × β→ℝ)
  (hh : ∀ j,o j < o i → ‖qi.part x j‖ ≤ exp (level q 30)) :
  ‖qi.part (M g x) i - matrix (B i g) (qi.part x i)‖ ≤ exp (-level q 130):=by
 let y:γ × β→ℝ:=fun p=>if o p.1 < o i then x p else 0
 have hy : ‖y‖ ≤ exp (level q 30):=by
  apply (ko (kn _).le).mpr
  rintro ⟨j,k⟩
  by_cases hji:o j < o i
  ·exact (show y (j,k)=qi.part x j k by simp [y,qi.part,hji]) ▸
     ((norm_le_pi_norm (qi.part x j) k).trans (hh j hji))
  simp [y,hji,(kn _).le]
 have hn : ∀ j,o j < o i→ qi.part (x-y) j=0:=by
  intro j hj
  ext1 k; simp [y,hj,qi.part]
 have he:=hs.lower g hg i (x-y) hn
 have hi:qi.part y i=0:=by ext1 k; simp [qi.part,y]
 have hm : ∀ u v:γ × β→ℝ,qi.part (u-v) i=qi.part u i - qi.part v i:=fun _ _=>rfl
 rw [map_sub,hm,hm,hi,sub_zero] at he
 have hc:=hs.close g hg i y
 rw [hi,map_zero,sub_zero] at hc
 rw [←he,sub_sub_cancel]
 refine hc.trans ((ka hy (kn _).le).trans ?_)
 rw [←kI,kH]
 linarith [h.step (show (130:ℝ)+1≤140 by norm_num),
  h.qt (show (30:ℝ)≤130 by norm_num),qk q 130]
lemma vp {κ:Type} [Fintype κ] (b:κ→κ→ℂ) (x:κ→ℝ) (i:κ):matrix b x i=(readings (b i) x).re:=rfl
lemma jU {κ:Type} [Fintype κ] (c:κ→ℂ) (x:κ→ℝ):readings c x=∑ j,c j*(x j:ℂ):=rfl
lemma qfZ (b d:β→β→ℂ) (x:Coord (β ⊕ β)) :
  matrix (blocks b d) x ∘ Sum.inl=matrix b (x ∘ Sum.inl):=by
 ext1 i
 simp [vp,jU,Fintype.sum_sum_type,blocks]
lemma qga (b d:β→β→ℂ) (x:Coord (β ⊕ β)) :
  matrix (blocks b d) x ∘ Sum.inr=matrix d (x ∘ Sum.inr):=by
 ext1 i
 simp [vp,jU,Fintype.sum_sum_type,blocks]
lemma qgw (a:jg K β) (b d:β→β→ℂ) (x:Coord (β ⊕ β)) :
  a.double (matrix (blocks b d) x) =
   (a.map (matrix b (x ∘ Sum.inl)),a.map (matrix d (x ∘ Sum.inr))):=by
 rw [a.qdI,qfZ,qga]
lemma qew (c:ℂ) (x:Coord Bool) :
  axisC.map (matrix (plane c) x)=c*axisC.map x:=by
 rw [qfP,qfP]
 apply Complex.ext <;>
  simp [vp,jU,plane,two] <;> ring
lemma qhm (c:ℂ) (x:Coord Unit) :
  axisR.map (matrix (line c) x)=c.re*axisR.map x:=by
 change matrix (line c) x ()=c.re*x ()
 simp [vp,jU,line]
def qbc (q:ℝ) (u:K):=
 ‖u‖ ≤ exp (level q 10)∧1≤ exp (level q 10/100)*‖u‖
lemma qaH {u:K} (h:qbc q u):u≠0:=by
 rintro rfl
 have:=h.2
 simp at this
 norm_num at this
lemma qej (a:jg K β) (h:Large n q C)
  {u:K} (hu:qbc q u):a.grid.qe h.widths u:=
 a.qnh hu.1 hu.2
lemma qkE (h:Large n q C) {c:ℂ} (hb:Band q c) :
  ‖c‖ ≤ exp (level q 10/1000):=by
 apply hb.1.trans
 rw [kH]
 linarith [h.qdQ,h.step (show (1:ℝ)+1≤10 by norm_num),qk q 1]
lemma qfR (h:Large n q C) {c:ℂ} (hb:Band q c) :
  exp (-(level q 10/1000)) ≤ ‖c‖:=by
 rw [exp_neg,←one_div,kQ (kn _)]
 apply hb.2.trans
 apply ka _ (kh _)
 rw [kH]
 linarith [h.qdQ,h.step (show (1:ℝ)+1≤10 by norm_num),qk q 1]
lemma qdx (h:Large n q C) {c:ℂ} (hb:Band q c):qbc q c:=by
 constructor
 ·exact (qkE h hb).trans (kH.mpr (by linarith [qk q 10]))
 apply kl _ (ka (qfR h hb) (kn _).le)
 rw [←kI,one_le_exp_iff]
 linarith [qk q 10]
lemma qeB (h:Large n q C) {c:ℂ} (hb:Band q c)
  (hi : |c.im| ≤ exp (-level q 1000)):qbc q c.re:=by
 constructor
 ·exact (Complex.abs_re_le_norm c).trans (qdx h hb).1
 have he:2*exp (-level q 1000)≤ exp (-(level q 10/1000)):=by
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.step (show (10:ℝ)+1≤1000 by norm_num),h.tall (show (1:ℝ)≤10 by norm_num)]
 have hn:exp (-(level q 10/1000))/2 ≤ ‖c.re‖:=by
  rw [ky]
  linarith [Complex.norm_le_abs_re_add_abs_im c,qfR h hb]
 apply kl _ (ka hn (kn _).le)
 rw [←mul_div_assoc,←kI,kR (by norm_num)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.tall (show (1:ℝ)≤10 by norm_num)]
lemma qiL (h:Large n q C):exp (-level q 130)≤ exp (-4*h.widths.k):=by
 change _≤ exp (-4*level q 10)
 rw [kH]
 linarith [h.step (show (10:ℝ)+1≤130 by norm_num),qk q 10]
variable {o:γ→ℕ} {G:qb→ Prop} {g:qb} {T:ℝ} {c d:γ→ qb→ℂ}
lemma qpF (h:Large n q C)
  {M:qb→ Module.End ℝ (γ × (Unit ⊕ Unit)→ℝ)}
  (hs:Stair o G (fun i g=>blocks (line (c i g)) (line (d i g))) M
   (exp (-level q 140))) (hg:G g)
  (hb : ∀ i,Band q (c i g)) (hinv : ∀ i,d i g=(c i g)⁻¹)
  (hr : ∀ i,(c i g).im=0) :
  jX axisR.grid h.widths o (Equiv.refl _) T (fun i=>(c i g).re) (M g):=by
 have hu (i):=qeB h (hb i) (by rw [hr,abs_zero]; exact (kn _).le)
 refine ⟨fun i=>qej _ h (hu i),?_⟩
 intro x _ i hp
 have he:=(qcL h hs hg i x hp).trans (qiL h)
 apply axisR.qdV (D:=h.widths) (hu i).1 _ he
 apply axisR.qdW (qaH (hu i))
 have hc:((c i g).re:ℂ)=c i g:=Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr i))
 have hd:(d i g).re=(c i g).re⁻¹:=by
  rw [hinv,←hc,←Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_re]
 rw [qgw,qhm,qhm,hd,jg.qdI]
 rfl
lemma qqv (h:Large n q C)
  {M:qb→ Module.End ℝ (γ × (Bool ⊕ Bool)→ℝ)}
  (hs:Stair o G (fun i g=>blocks (plane (c i g)) (plane (d i g))) M
   (exp (-level q 140))) (hg:G g)
  (hb : ∀ i,Band q (c i g)) (hinv : ∀ i,d i g=(c i g)⁻¹) :
  jX axisC.grid h.widths o (Equiv.refl _) T (fun i=>c i g) (M g):=by
 have hu (i):=qdx h (hb i)
 refine ⟨fun i=>qej _ h (hu i),?_⟩
 intro x _ i hp
 have he:=(qcL h hs hg i x hp).trans (qiL h)
 apply axisC.qdV (D:=h.widths) (hu i).1 _ he
 apply axisC.qdW (qaH (hu i))
 rw [qgw,qew,qew,hinv,jg.qdI]
 rfl
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K]
namespace qH
open qi
lemma qgZ {u:K} (h:qbc q u) : ‖u⁻¹‖ ≤ exp (level q 10/100):=by
 rw [norm_inv,←one_div,kQ (norm_pos_iff.mpr (qaH h))]
 exact h.2
lemma qny (h:Large n q C) {c:ℂ} (hb:Band q c)
  (hi : |c.im| ≤ exp (-level q 1000)) :
  ‖c⁻¹ - (↑(c.re⁻¹):ℂ)‖ ≤ exp (-level q 790):=by
 have hu:=qeB h hb hi
 have hc:=qdx h hb
 rw [Complex.ofReal_inv,inv_sub_inv' (qaH hc)
  (Complex.ofReal_ne_zero.mpr (qaH hu)),norm_mul,norm_mul,norm_sub_rev,
  qfC,←Complex.ofReal_inv,kj]
 apply kl (kO (kO (qgZ hc) hi (kK _) (kn _).le)
  (qgZ hu) (kh _) (by positivity))
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.step (show (790:ℝ)+1≤1000 by norm_num),qk q 790,
  h.qt (show (10:ℝ)≤790 by norm_num)]
lemma qkM (B:Bool→ Bool→ℂ) (x:Coord Bool) (j:Bool) :
  matrix B x j=(B j j).re*x j+(B j (!j)).re*x (!j):=by
 cases j <;> simp [vp,jU,add_comm]
set_option maxHeartbeats 2000000 in
lemma qhx (h:Large n q C) {c:ℂ} {u:ℝ} {B:Bool→ Bool→ℂ}
  (hB:Near q c B) (hu : ‖c-(u:ℂ)‖ ≤ exp (-level q 790))
  (j:Bool) (x:Coord Bool)
  (hx : ∀ l, ‖x l‖ ≤ exp (3*level q 450))
  (hp:j=false → ‖x true‖ ≤ exp (level q 30)) :
  ‖matrix B x j - u*x j‖ ≤ exp (-level q 100):=by
 have hd : ‖(B j j).re-u‖ ≤ exp (-level q 780):=by
  have hz:=Complex.abs_re_le_norm (B j j-(u:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hz
  rw [ky]
  apply hz.trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
  apply kl (kr (hB.diag j) hu)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_right (by linarith [h.qt (show (790:ℝ)≤800 by norm_num)])]
  linarith [h.step (show (780:ℝ)+1≤790 by norm_num),h.tall (show (1:ℝ)≤780 by norm_num)]
 have he : ‖(B j j).re - u‖ * ‖x j‖ ≤ exp (-level q 110):=by
  apply kl (kO hd (hx _) (kh _) (kn _).le)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.step (show (450:ℝ)+1≤780 by norm_num),qk q 450,
   h.qt (show (110:ℝ)≤450 by norm_num)]
 have hf : ‖(B j (!j)).re‖ * ‖x (!j)‖ ≤ exp (-level q 110):=by
  rw [ky]
  apply kl (kb (Complex.abs_re_le_norm _) (kh _))
  cases j
  ·apply kl (kO hB.bot (hp rfl) (kh _) (kn _).le)
   ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
   linarith [h.step (show (110:ℝ)+1≤115 by norm_num),qk q 110,
     h.qt (show (30:ℝ)≤110 by norm_num)]
  apply kl (kO hB.top (hx false) (kh _) (kn _).le)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.step (show (450:ℝ)+1≤800 by norm_num),qk q 450,
   h.qt (show (110:ℝ)≤450 by norm_num)]
 rw [qkM,add_sub_right_comm,←sub_mul]
 apply (norm_add_le _ _).trans
 rw [norm_mul,norm_mul]
 apply kl (kr he hf)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_self]
 linarith [h.step (show (100:ℝ)+1≤110 by norm_num),h.tall (show (1:ℝ)≤100 by norm_num)]
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {γ:Type} [Fintype γ]
namespace qH
open qi
def va (o:γ→ℕ) (i:γ × Bool):=2*o i.1+if i.2 then 0 else 1
def vo (γ:Type) :
  ((γ × Bool) × (Unit ⊕ Unit)) ≃ (γ × (Bool ⊕ Bool)) where
 toFun z:=(z.1.1,Sum.elim (fun _=>Sum.inl z.1.2) (fun _=>Sum.inr z.1.2) z.2)
 invFun z:=Sum.elim (fun j=>((z.1,j),Sum.inl ())) (fun j=>((z.1,j),Sum.inr ())) z.2
 left_inv:=by rintro ⟨⟨i,j⟩,_|_⟩ <;> rfl
 right_inv:=by rintro ⟨i,_|_⟩ <;> rfl
omit [Fintype γ] in
lemma qpK {o:γ→ℕ} (ho:Function.Injective o) :
  Function.Injective (va o):=by
 rintro ⟨x,a⟩ ⟨y,b⟩ h
 simp only [va] at h
 have he:o x=o y:=by split_ifs at h <;> omega
 have hb:a=b:=by cases a <;> cases b <;> simp_all
 exact Prod.ext (ho he) hb
omit [Fintype γ] in
lemma qif {o:γ→ℕ} {i k:γ} (h:o k < o i) (j l:Bool) :
  va o (k,l) < va o (i,j):=by
 simp only [va]
 split_ifs <;> omega
omit [Fintype γ] in
lemma qme {o:γ→ℕ} {x:γ × (Bool ⊕ Bool)→ℝ} {i:γ} {j:Bool} {w:ℝ}
  (hp : ∀ k,va o k < va o (i,j) →
   ‖rowAt (vo γ) x k‖ ≤ exp w)
  (k:γ) (h:o k < o i) : ‖qi.part x k‖ ≤ exp w:=by
 apply (ko (kn _).le).mpr
 rintro (l|l)
 ·exact (norm_le_pi_norm (rowAt (vo γ) x (k,l)) (Sum.inl ())).trans
   (hp _ (qif h j l))
 exact (norm_le_pi_norm (rowAt (vo γ) x (k,l)) (Sum.inr ())).trans
  (hp _ (qif h j l))
def qiG (u:ℝ) (x:Coord (Unit ⊕ Unit)):Coord (Unit ⊕ Unit):=
 Sum.elim (fun j=>u*x (.inl j)) (fun j=>u⁻¹*x (.inr j))
lemma qqV (u:ℝ) (x:Coord (Unit ⊕ Unit)) :
  axisR.double (qiG u x)=(u*(axisR.double x).1,u⁻¹*(axisR.double x).2):=rfl
lemma qiM (h:Large n q C) {x y z:ℝ}
  (h₁ : ‖x-y‖ ≤ exp (-level q 130)) (h₂ : ‖y-z‖ ≤ exp (-level q 100)) :
  ‖x-z‖ ≤ exp (-4*h.widths.k):=by
 apply (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
 apply kl (kr h₁ h₂)
 change _≤ exp (-4*level q 10)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right (by linarith [h.qt (show (100:ℝ)≤130 by norm_num)])]
 linarith [h.step (show (10:ℝ)+1≤100 by norm_num),h.tall (show (1:ℝ)≤10 by norm_num)]
set_option maxHeartbeats 2000000 in
lemma qoq {o:γ→ℕ} {G:qb→ Prop} {g:qb}
  {c d:γ→ qb→ℂ} {B:γ→ qb→ Bool ⊕ Bool→ Bool ⊕ Bool→ℂ}
  {M:qb→ Module.End ℝ (γ × (Bool ⊕ Bool)→ℝ)}
  (h:Large n q C) (hs:Stair o G B M (exp (-level q 140))) (hg:G g)
  (hb : ∀ i,Band q (c i g)) (hinv : ∀ i,d i g=(c i g)⁻¹)
  (hr : ∀ i, |(c i g).im| ≤ exp (-level q 1000) ∧
   qdj q (c i g) (d i g) (B i g)) :
  jX axisR.grid h.widths (va o) (vo γ)
   (level q 450) (fun i=>(c i.1 g).re) (M g):=by
 have hu (i):=qeB h (hb i) (hr i).1
 refine ⟨fun i=>qej _ h (hu i.1),?_⟩
 rintro x hx ⟨i,j⟩ hp
 let a:=qi.part x i
 let u:=(c i g).re
 have hh : ‖qi.part (M g x) i - matrix (B i g) a‖ ≤ exp (-level q 130):=
  qcL h hs hg i x (qme hp)
 obtain ⟨hi,b,d',h₁,h₂,he⟩:=hr i
 rw [he] at hh
 have hwide (k) : ‖a k‖ ≤ exp (3*level q 450):=
  (norm_le_pi_norm a k).trans ((qi.qev x i).trans hx)
 have hpast (hj:j=false) :
   ‖rowAt (vo γ) x (i,true)‖ ≤ exp (level q 30):=by
  apply hp
  rw [hj]
  simp [va]
 have hd : ‖d i g - (↑(u⁻¹):ℂ)‖ ≤ exp (-level q 790):=by
  rw [hinv]
  exact qny h (hb i) hi
 have hc : ‖c i g - (u:ℂ)‖ ≤ exp (-level q 790):=by
  rw [show u=_ from rfl,qfC]
  exact hi.trans (kH.mpr (by linarith [h.qt (show (790:ℝ)≤1000 by norm_num)]))
 apply axisR.qdV (D:=h.widths) (y':=qiG u (rowAt (vo γ) x (i,j))) (hu i).1
 ·exact axisR.qdW (qaH (hu i)) (qqV _ _)
 apply (ko (kn _).le).mpr
 rintro (⟨⟩|⟨⟩)
 ·have ha:=(norm_le_pi_norm _ (Sum.inl j)).trans hh
  rw [Pi.sub_apply,show matrix (blocks b d') a (.inl j) =
     matrix b (a ∘ Sum.inl) j from congrFun (qfZ b d' a) j] at ha
  exact qiM h ha (qhx h h₁ hc j (a ∘ Sum.inl)
   (fun k=>hwide _) (fun hj =>
     (norm_le_pi_norm (rowAt (vo γ) x (i,true)) (.inl ())).trans (hpast hj)))
 have ha:=(norm_le_pi_norm _ (Sum.inr j)).trans hh
 rw [Pi.sub_apply,show matrix (blocks b d') a (.inr j) =
   matrix d' (a ∘ Sum.inr) j from congrFun (qga b d' a) j] at ha
 exact qiM h ha (qhx h h₂ hd j (a ∘ Sum.inr)
  (fun k=>hwide _) (fun hj =>
   (norm_le_pi_norm (rowAt (vo γ) x (i,true)) (.inr ())).trans (hpast hj)))
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
namespace qH
open qi
namespace jx
open Complex (I)
variable {h:ℝ}
def low (a x:ℂ):=I/2*(a-x)
def high (h:ℝ) (a x:ℂ):=a+x+h*low a x
def pair (h:ℝ):Row ℂ→ₗ[ℝ] Row ℂ where
 toFun z:=(high h z.1 z.2,low z.1 z.2)
 map_add' z w:=by ext1 <;> simp [high,low] <;> ring
 map_smul' r z:=by ext1 <;> simp [high,low,Complex.real_smul] <;> ring
lemma pair_preserves (h:ℝ):MeasurePreserving (pair h):=by
 let u:ℂ:=I/2
 have he : ⇑(pair h)=block (E:=ℂ) (1+h*u) (1-h*u) u (-u):=by
   funext z
   change (high h z.1 z.2,low z.1 z.2)=_
   ext1 <;> simp only [block,smul_eq_mul,high,low,u] <;> ring
 rw [he]
 apply qdz (n:=dim ℂ) (fun x hx=>qbw x hx)
 rw [show (1+h*u)*(-u) - (1-h*u)*u = -I by unfold u; ring,norm_neg,Complex.norm_I]
lemma qeO (h:ℝ) (a x:ℂ) :
  a=(high h a x - h*low a x)/2 - I*low a x:=by
 rw [high,add_sub_cancel_right,low,←ks I,show I*(I/2) = -1/2 by
  rw [←mul_div_assoc,Complex.I_mul_I]]
 ring
lemma solve_right (h:ℝ) (a x:ℂ):x=(high h a x-h*low a x)/2+I*low a x:=by
 rw [high,add_sub_cancel_right,low,←mul_assoc I,show I*(I/2)=-1/2 by rw [←mul_div_assoc,Complex.I_mul_I]]
 ring
def turn (h:ℝ):Row ℂ ≃ₗ[ℝ] Row ℂ:=
 LinearEquiv.ofInjectiveEndo (pair h) (by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  change (high h a x,low a x)=(high h b y,low b y) at he
  obtain ⟨hu,hv⟩:=Prod.mk.inj he
  exact Prod.ext ((qeO h a x).trans (by rw [hu,hv,←qeO]))
   ((solve_right h a x).trans (by rw [hu,hv,←solve_right])))
lemma qnW (a x:ℂ) : ‖low a x‖ = 1/2*‖a-x‖:=by
 rw [low,norm_mul,norm_div,Complex.norm_I]
 norm_num
lemma turn_up (hh : |h| ≤ 1) (z:Row ℂ) : ‖turn h z‖ ≤ 3*‖z‖:=by
 have h₁ : ‖low z.1 z.2‖ ≤ ‖z‖:=by
   rw [qnW]
   linarith [norm_sub_le_of_le (norm_fst_le z) (norm_snd_le z)]
 have h₂ : ‖(h:ℂ)*low z.1 z.2‖ ≤ ‖z‖:=by
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
 change ‖(high h z.1 z.2,low z.1 z.2)‖ ≤ _
 rw [Prod.norm_def,high]
 refine max_le ((norm_add_le _ _).trans ?_) (by linarith [norm_nonneg z])
 linarith [norm_add_le z.1 z.2,norm_fst_le z,norm_snd_le z]
lemma turn_lo (hh : |h| ≤ 1) (z:Row ℂ) : ‖z‖ ≤ 2*‖turn h z‖:=by
 let r:=‖turn h z‖
 have h₁ : ‖low z.1 z.2‖ ≤ r:=norm_snd_le (turn h z)
 have h₂ : ‖high h z.1 z.2‖ ≤ r:=norm_fst_le (turn h z)
 have h₃ : ‖(h:ℂ)*low z.1 z.2‖ ≤ r:=by
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
 have h₄ : ‖(high h z.1 z.2 - h*low z.1 z.2)/2‖ ≤ r:=by
   rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
   linarith only [norm_sub_le_of_le h₂ h₃]
 have h₅ : ‖I*low z.1 z.2‖ ≤ r:=by rw [norm_mul,Complex.norm_I,one_mul]; exact h₁
 rw [Prod.norm_def,two_mul]
 apply max_le
 ·exact (congrArg norm (qeO h z.1 z.2)).le.trans (norm_sub_le_of_le h₄ h₅)
 exact (congrArg norm (solve_right h z.1 z.2)).le.trans
   ((norm_add_le _ _).trans (add_le_add h₄ h₅))
def toRow:ℂ ≃ₗ[ℝ] Row ℝ:=Complex.equivRealProdCLM.toLinearEquiv
def readPair:Block Bool ≃ₗ[ℝ] Row ℂ:=axisC.map.prodCongr axisC.map
def qjg:Row ℂ ≃ₗ[ℝ] Mat ℝ:=toRow.prodCongr toRow
def frame (h:ℝ):Block Bool ≃ₗ[ℝ] Mat ℝ:=(readPair.trans (turn h)).trans qjg
lemma qqa (x:ℂ) : ‖toRow x‖ ≤ ‖x‖:=by
 change ‖(x.re,x.im)‖ ≤ _
 rw [Prod.norm_def,ky,ky]
 exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
lemma qpX (x:ℂ) : ‖x‖ ≤ 2*‖toRow x‖:=by
 change _≤2*‖(x.re,x.im)‖
 rw [Prod.norm_def,ky,ky,two_mul]
 exact (Complex.norm_le_abs_re_add_abs_im _).trans
  (kr (le_max_left _ _) (le_max_right _ _))
lemma qpE (z:Block Bool) : ‖z‖ ≤ ‖readPair z‖:=by
 rw [Prod.norm_def,Prod.norm_def]
 exact max_le_max (axisC.lo _) (axisC.lo _)
lemma read_up (z:Block Bool) : ‖readPair z‖ ≤ 2*‖z‖:=by
 rw [Prod.norm_def]
 exact max_le ((axisC.up z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by norm_num)))
   ((axisC.up z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by norm_num)))
lemma write_up (z:Row ℂ) : ‖qjg z‖ ≤ ‖z‖:=by
 rw [Prod.norm_def,Prod.norm_def]
 exact max_le_max (qqa _) (qqa _)
lemma write_lo (z:Row ℂ) : ‖z‖ ≤ 2*‖qjg z‖:=by
 rw [Prod.norm_def]
 exact max_le ((qpX z.1).trans (mul_le_mul_of_nonneg_left
   (norm_fst_le (qjg z)) (by norm_num)))
   ((qpX z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (qjg z)) (by norm_num)))
lemma frame_lo (hh : |h| ≤ 1) (z:Block Bool) : ‖z‖ ≤ 4*‖frame h z‖:=by
 change _≤4*‖qjg (turn h (readPair z))‖
 linarith only [qpE z,turn_lo hh (readPair z),write_lo (turn h (readPair z))]
def grid (hh : |h| ≤ 1):ql ℝ Bool where
 axes:=axisPair
 frame:=frame h
 avol:=qhM
 fvol:=(Complex.volume_preserving_equiv_real_prod.prod
  Complex.volume_preserving_equiv_real_prod).comp
  ((pair_preserves h).comp (axisC.vol.prod axisC.vol))
 aup x:=by rw [pair_norm]; linarith [kh x]
 alo x:=by
  have he:=pair_norm (axisPair.symm x)
  rw [axisPair.apply_symm_apply] at he
  linarith [kh x]
 fup x:=by
  change ‖qjg (turn h (readPair x))‖ ≤ _
  linarith only [write_up (turn h (readPair x)),turn_up hh (readPair x),
   read_up x,kh x]
 flo x:=by
  have hu:=frame_lo hh ((frame h).symm x)
  rw [LinearEquiv.apply_symm_apply] at hu
  linarith [kh x]
 size:=by simp
lemma qhC (hh : |h| ≤ 1) (t:ℝ) (x y:Coord Bool) :
  normal t ((grid hh).frame (x,y)) =
   toRow (low (axisC.map x) (axisC.map y) -
     t*high h (axisC.map x) (axisC.map y)):=by
 rw [←Complex.real_smul,map_sub,map_smul]
 rfl
def coeff (h t:ℝ):ℂ:=I/2 - t*(1+h*(I/2))
lemma qgh (hh : |h| ≤ 1) (t:ℝ):1≤3*‖coeff h t‖:=by
 have hr:=Complex.abs_re_le_norm (coeff h t)
 have hi:=Complex.abs_im_le_norm (coeff h t)
 simp [coeff] at hr hi
 unfold coeff
 have hx:=(abs_mul t h).le.trans (ka hh (kK _))
 have hb:=(le_abs_self _).trans hi
 linarith [le_abs_self (t*h)]
lemma qlm (h t:ℝ) (a:ℂ) :
  low a 0 - t*high h a 0=coeff h t*a:=by unfold coeff high low; ring
lemma qln (h t:ℝ) (x:ℂ) :
  low 0 x - t*high h 0 x=conj (coeff h t)*x:=by
 simp [coeff,high,low,map_ofNat]
 ring
lemma qoA (hh : |h| ≤ 1) (t:ℝ) (z:Block Bool) (hz:z.1=0 ∨ z.2=0) :
  ‖z‖ ≤ 6*‖normal t ((grid hh).frame z)‖:=by
 obtain ⟨x,y⟩:=z
 rw [qhC]
 apply (qpE _).trans
 rw [show (6:ℝ)=3*2 by norm_num,ks]
 apply kl _ (ka (qpX _) (by norm_num:(0:ℝ)≤3))
 change ‖(axisC.map x,axisC.map y)‖ ≤ _
 rcases hz with hz|hz
 ·change x=0 at hz
  subst x
  rw [map_zero,qln,Prod.norm_def,norm_zero,max_eq_right (kh _),
   norm_mul,RCLike.norm_conj,←ks]
  exact le_mul_of_one_le_left (kh _) (qgh hh t)
 change y=0 at hz
 subst y
 rw [map_zero,qlm,Prod.norm_def,norm_zero,max_eq_left (kh _),
  norm_mul,←ks]
 exact le_mul_of_one_le_left (kh _) (qgh hh t)
lemma regular (hh : |h| ≤ 1) {D:qf} {t:ℝ} (ht : ‖t‖ ≤ D.L) :
  (grid hh).qe D t:=by
 refine ⟨ht,fun z hz=>(qoA hh t z hz).trans
  (kb ?_ (kh _))⟩
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high]
end jx
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ}
namespace qH
open qi
namespace jx
open Complex (I)
variable {h:ℝ}
def safe (q h:ℝ) (c:ℂ):=exp (-level q 5) ≤ ‖high h 1 c‖
def slope (h:ℝ) (c:ℂ):=(low 1 c/high h 1 c).re
variable {c:ℂ}
lemma safe.nz (hs:safe q h c):high h 1 c≠0:=
 norm_pos_iff.mp ((kn _).trans_le hs)
lemma qiC (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖c‖ ≤ 2:=by
 have h₁:=exp_le_one_iff.mpr (neg_nonpos.mpr (qk q 1000).le)
 linarith [(kN.mp hc).2]
lemma safe.qiA (hs:safe q h c) (hn:Large n q C)
  (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖slope h c‖ ≤ hn.widths.L:=by
 rw [slope,ky]
 apply (Complex.abs_re_le_norm _).trans
 rw [norm_div]
 have h₁ : ‖low 1 c‖ ≤ 2:=by
  rw [qnW]
  linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ),qiC hc]
 apply kl (div_le_div₀ (by norm_num) h₁ (kn _) hs)
 change _≤ exp (level q 10)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [hn.step (show (5:ℝ)+1≤10 by norm_num),hn.tall (show (1:ℝ)≤5 by norm_num)]
lemma area (h:ℝ) (c:ℂ) :
  (low 1 c).im*(high h 1 c).re - (low 1 c).re*(high h 1 c).im =
   (1-‖c‖^2)/2:=by
 rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
 simp [low,high]
 ring
lemma safe.qpN (hs:safe q h c) :
  ‖low 1 c - slope h c*high h 1 c‖ = |1-‖c‖^2|/2/‖high h 1 c‖:=by
 have hp:=norm_pos_iff.mpr hs.nz
 rw [show low 1 c - slope h c*high h 1 c =
   (low 1 c/high h 1 c - ↑(slope h c))*high h 1 c by
     rw [sub_mul,div_mul_cancel₀ _ hs.nz],
  norm_mul,slope,qfC,Complex.div_im,←sub_div,area,Complex.normSq_eq_norm_sq,
  abs_div,abs_div,abs_of_nonneg (sq_nonneg ‖high h 1 c‖),abs_of_pos (by norm_num:(0:ℝ)<2)]
 field_simp
lemma safe.residual (hs:safe q h c) (hn:Large n q C)
  (hc : |‖c‖-1| ≤ exp (-level q 1000)) :
  ‖low 1 c - slope h c*high h 1 c‖ ≤ exp (-level q 900):=by
 have h₁ : |1-‖c‖^2| ≤ exp (-level q 1000)*3:=by
  rw [abs_sub_comm,show ‖c‖^2-1=(‖c‖-1)*(‖c‖+1) by ring,abs_mul,
   abs_of_pos (by positivity:0 < ‖c‖+1)]
  exact kO hc (by linarith [qiC hc]) (by positivity) (kn _).le
 rw [hs.qpN]
 apply kl (div_le_div₀ (by positivity) (kl (half_le_self (kK _)) h₁)
  (kn _) hs)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [hn.step (show (900:ℝ)+1≤1000 by norm_num),
  hn.qt (show (5:ℝ)≤900 by norm_num),hn.tall (show (1:ℝ)≤900 by norm_num)]
end jx
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {γ:Type} [Fintype γ]
namespace qH
open qi
namespace jx
open Complex (I)
variable {h:ℝ}
variable {c:ℂ}
lemma safe.action (hs:safe q h c) (hn:Large n q C) (hh : |h| ≤ 1)
  (hc : |‖c‖-1| ≤ exp (-level q 1000))
  {x:Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450)) :
  ‖normal (slope h c) ((grid hh).frame (x,matrix (plane c) x))‖ ≤ 1/2:=by
 rw [qhC,qew]
 apply (qqa _).trans
 have he (a:ℂ):low a (c*a) - slope h c*high h a (c*a) =
   (low 1 c - slope h c*high h 1 c)*a:=by unfold high low; ring
 rw [he,norm_mul]
 apply kl (kO (hs.residual hn hc)
  ((axisC.up x).trans (ka hx (by norm_num))) (kh _) (kn _).le)
 rw [kR (by norm_num)]
 apply kl _ exp_zero.le
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [hn.step (show (450:ℝ)+1≤900 by norm_num),hn.tall (show (1:ℝ)≤450 by norm_num)]
set_option maxHeartbeats 2000000 in
lemma safe.shift (hs:safe q h c) (hn:Large n q C) (hh : |h| ≤ 1)
  (hc : |‖c‖-1| ≤ exp (-level q 1000))
  {x y:Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450))
  (hy : ‖y - matrix (plane c) x‖ ≤ exp (-level q 130)) :
  ‖normal (slope h c) ((grid hh).frame (x,y))‖ ≤ 1:=by
 let z:=(x,matrix (plane c) x)
 have hz : ‖z - (x,y)‖ ≤ exp (-level q 130):=by
  rw [norm_sub_rev,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
  exact max_le (kn _).le hy
 have hb : ‖slope h c‖ ≤ exp (level q 10):=hs.qiA hn hc
 apply (norm_le_insert (normal (slope h c) ((grid hh).frame z)) _).trans
 rw [←map_sub,←map_sub]
 refine (kr (hs.action hn hh hc hx) ((qaI _ _).trans
  (kO (add_le_add_right hb _) (((grid hh).fup _).trans
   (ka hz (by norm_num))) (kh _) (by positivity)))).trans ?_
 suffices he:(1+exp (level q 10))*(100*exp (-level q 130))*2≤1 by linarith
 apply kl _ exp_zero.le
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right (qk q 10).le]
 linarith [hn.step (show (10:ℝ)+1≤130 by norm_num),hn.tall (show (1:ℝ)≤10 by norm_num)]
lemma qlp {o:γ→ℕ} {G:qb→ Prop} {g:qb}
  {c:γ→ qb→ℂ} {M:qb→ Module.End ℝ (γ × Bool→ℝ)}
  (hn:Large n q C) (hs:Stair o G (fun i g=>plane (c i g)) M (exp (-level q 140)))
  (hg:G g) (hh : |h| ≤ 1)
  (hr : ∀ i, |‖c i g‖-1| ≤ exp (-level q 1000))
  (hu : ∀ i,safe q h (c i g)) :
  jX (grid hh) hn.widths o (Equiv.refl _) (level q 450)
   (fun i=>slope h (c i g)) (M g):=by
 refine ⟨fun i=>regular hh ((hu i).qiA hn (hr i)),?_⟩
 intro x hx i hp
 exact (hu i).shift hn hh (hr i) ((qi.qev x i).trans hx) (qcL hn hs hg i x hp)
end jx
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ}
namespace qH
open qi
namespace jx
open Complex (I)
variable {h:ℝ}
lemma qnX (hn:Large n q C) {c:ℂ} (hh : |h| ≤ 1) (hu : ¬safe q h c) :
  1/2 ≤ ‖low 1 c‖:=by
 have h₁ : ‖high h 1 c‖ ≤ 1/4:=by
  apply (lt_of_not_ge hu).le.trans
  rw [kR (by norm_num)]
  apply kl _ exp_zero.le
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hn.tall (show (1:ℝ)≤5 by norm_num)]
 have h₂ : ‖(h:ℂ)*low 1 c‖ ≤ ‖low 1 c‖:=by
  rw [norm_mul,kj,ky]
  exact mul_le_of_le_one_left (kh _) hh
 have h₃:=(congrArg norm (qeO h 1 c)).le.trans (norm_sub_le _ _)
 rw [norm_one,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,norm_mul,Complex.norm_I,one_mul] at h₃
 linarith only [h₃,norm_sub_le_of_le h₁ h₂]
def je (N j:ℕ):=(j:ℝ)/N
lemma qhr {N j:ℕ} (hj:j < N) : |je N j| ≤ 1:=by
 have hp:0 < N:=by omega
 rw [je,abs_of_nonneg (by positivity),kQ (by positivity),one_mul]
 exact_mod_cast hj.le
lemma qos {N j k:ℕ} (hn:0 < N) (h:j < k) :
  1/(N:ℝ) ≤ |je N k - je N j|:=by
 apply kl _ (le_abs_self _)
 rw [je,je,←sub_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw [le_sub_iff_add_le,add_comm]
 exact_mod_cast h
set_option maxHeartbeats 2000000 in
lemma qhy (hn:Large n q C) {N:ℕ} (hN:(N:ℝ)≤ level q 2)
  {j k:ℕ} (hj:j < N) (h:j < k)
  (c:ℂ) (hu : ¬safe q (je N j) c) (hv : ¬safe q (je N k) c) :
  False:=by
 have hp:0 < N:=by omega
 have hlo:=qnX hn (qhr hj) hu
 have hs:=kO (qos hp h) hlo (by norm_num) (kK _)
 rw [←ky,←kj,Complex.ofReal_sub,←norm_mul,
  show ((je N k:ℂ) - (je N j:ℂ))*low 1 c =
   high (je N k) 1 c - high (je N j) 1 c by unfold high; ring] at hs
 have hb:=hs.trans (norm_sub_le_of_le (lt_of_not_ge hv).le (lt_of_not_ge hu).le)
 have he:(exp (-level q 5)+exp (-level q 5))*level q 2*2 < 1:=by
  apply lt_of_lt_of_le _ exp_zero.le
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_self]
  have ht:=hn.jC (show (1:ℝ)≤5 by norm_num)
  unfold level at ht
  linarith [hn.size]
 have hb':=kO hb hN (by positivity) (by positivity)
 have hz:1/(N:ℝ)*(1/2)*(N:ℝ)=1/2:=by field_simp
 linarith only [he,hb',hz]
end jx
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {γ:Type} [Fintype γ] {R:Finset qd}
namespace qH
open qi
namespace jx
open Complex (I)
variable {h:ℝ}
open Finset
lemma qmF (hn:Large n q C) {N:ℕ} (hN:(N:ℝ)≤ level q 2) (c:γ→ℂ) :
  ((Finset.range N).filter (fun j=> ¬ ∀ i,safe q (je N j) (c i))).card ≤
  kd γ:=by
 let bad:=fun i=>(Finset.range N).filter fun j=> ¬ safe q (je N j) (c i)
 have hc (i):(bad i).card≤1:=by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj,hj'⟩:=kc.mp hj
  obtain ⟨hk,hk'⟩:=kc.mp hk
  rcases lt_trichotomy j k with h|h|h
  ·exact False.elim (qhy hn hN (mem_range.mp hj) h _ hj' hk')
  ·exact h
  exact False.elim (qhy hn hN (mem_range.mp hk) h _ hk' hj')
 apply kl _ ((card_biUnion_le (s:=Finset.univ) (t:=bad)).trans
  (by simpa using (kt (s:=Finset.univ) (fun i _=>hc i))))
 apply Finset.card_le_card
 intro j hj
 obtain ⟨hj,hj'⟩:=kc.mp hj
 obtain ⟨i,hi⟩:=not_forall.mp hj'
 exact mem_biUnion.mpr ⟨i,Finset.mem_univ _,kc.mpr ⟨hj,hi⟩⟩
set_option maxHeartbeats 2000000 in
lemma qqu (hn:Large n q C) (hd:(kd γ:ℝ)≤ level q 1)
  (c:γ→ qb→ℂ) (R:Finset qd) :
  ∃ h:ℝ, |h| ≤ 1 ∧ ∃ U⊆R,3*R.card≤4*U.card ∧
   ∀ z∈U, ∀ i,safe q h (c i (ofPair z)):=by
 let N:=4*kd γ+1
 have hN:(N:ℝ)≤ level q 2:=by
  unfold N
  push_cast
  linarith [hn.step (show (1:ℝ)+1≤2 by norm_num),hn.tall (le_refl 1)]
 let good:=fun j z=> ∀ i,safe q (je N j) (c i (ofPair z))
 let F:=Finset.range N
 have hc (z):(F.filter fun j=> ¬good j z).card≤ kd γ:=
  qmF hn hN (fun i=>c i (ofPair z))
 have hu : ∑ j∈F,4*(R.filter fun z=> ¬good j z).card ≤ ∑ _j∈F,R.card:=by
  rw [←Finset.mul_sum]
  have he : ∑ j∈F,(R.filter fun z=> ¬good j z).card =
     ∑ z∈R,(F.filter fun j=> ¬good j z).card:=by
   simp only [card_filter]
   rw [Finset.sum_comm]
  rw [he]
  apply kl (Nat.mul_le_mul_left 4 (kt (s:=R) fun z _=>hc z))
  simp only [sum_const,smul_eq_mul,F,card_range,N]
  nlinarith
 obtain ⟨j,hj,h⟩:=exists_le_of_sum_le (show F.Nonempty from ⟨0,mem_range.mpr (by unfold N; omega)⟩) hu
 refine ⟨je N j,qhr (mem_range.mp hj),R.filter (good j),ki ..,?_,
  fun _ hz=>(kc.mp hz).2⟩
 have he:=card_filter_add_card_filter_not (s:=R) (good j)
 omega
end jx
end qH
end qa.Scale
end
section
open Filter Finset
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb
variable {P E:Finset ℂ} {q C:ℝ} {R:Finset qd} {A:Finset qb}
lemma qni (hr:qP P q C) (hR:R⊆all P)
  (hG : ∀ z∈R,qu P (middle q) (ofPair z)) :
  ((R.filter (fun z=>left z∈qab P q R)).card:ℝ)≤ toll P/4:=by
 let T:=qab P q R
 have ht:T⊆P ×ˢ P:=ki ..
 have hc:T.card≤ P.card^2:=by simpa [sq] using km ht
 let U:=R.filter fun z=>left z∈T
 have hu:U⊆R:=ki ..
 have hb:=hr.incidences.marked hr.const.nonneg hr.qeg (hu.trans hR)
  (fun _ hz=>hG _ (hu hz)) (I:={Unit.unit}) (fun _=>T)
  (fun _ _=>ht) (fun _=>()) (fun _ hz=>⟨by simp,(kc.mp hz).2⟩)
  (by simpa) hr.Hδ (kn _).le (fun _ _=>qnj hr hR)
 apply hb.trans
 rw [hr.log,toll]
 have he:32*exp (-200*q)*C*exp (100*q)≤1/4:=by
  rw [kR (by norm_num:(0:ℝ)<4)]
  apply kl _ exp_zero.le
  have hc':=hr.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hr.size]
 convert kb he (kL (ke P.card) 3) using 1 <;> ring
lemma qrr (hr:qP P q C) (hp:E⊆P) (hR:R⊆all E)
  (hG : ∀ z∈R,ofPair z∈A) (hm : ∀ g∈A,qu P (middle q) g)
  (hb:3*toll P < 4*R.card) : ∃ U⊆R,qr P E q A U:=by
 let U:=R.filter (fun z=>left z ∉ qab P q R)
 have hu:U⊆R:=ki ..
 refine ⟨U,hu,hu.trans hR,fun _ hz=>hG _ (hu hz),?_,?_⟩
 ·have hR':=hR.trans (jT (offDiag_mono hp) _)
  have hh:=qni hr hR' (fun _ hz=>hm _ (hG _ hz))
  have ht:=congrArg (Nat.cast (R:=ℝ))
   (card_filter_add_card_filter_not (s:=R) (fun z=>left z∈qab P q R))
  rw [Nat.cast_add] at ht
  unfold U
  linarith
 intro a
 by_cases h : ∃ z∈U,left z=a
 ·obtain ⟨z,hz,rfl⟩:=h
  have hl:=(qx.mp (qI (hR (hu hz)))).1
  refine (kk.mpr (km (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
  intro he
  exact (kc.mp hz).2 (kc.mpr ⟨product_subset_product hp hp hl,he⟩)
 push Not at h
 rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
 positivity
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qc Law qb
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ ι β:Type} [Fintype γ] [Fintype ι] [ft:Fintype β] {R:Finset qd}
namespace qH
open qi
def qkd (D:qf) (q T:ℝ) (M:qb→ Module.End ℝ (γ × β→ℝ))
  (R:Finset qd):Prop:=
 ∀ {K:Type} [RCLike K] {α ι:Type} [Fintype α] [Fintype ι] [Nonempty ι]
  (L:ql K ι) (o:α→ℕ) (e:α × ι ≃ γ × β)
  (t:qb→α→ K) (U:Finset qd),
  GapAt K q→ U⊆R→3*R.card≤4*U.card→ kd γ≤ kd α →
  Function.Injective o→(∀ x∈U,jX L D o e T (t (ofPair x)) (M (ofPair x)))→ False
set_option maxHeartbeats 2000000 in
lemma qqt {p:ℝ} {G:qb→ Prop} {o:γ→ℕ}
  {c d:γ→ qb→ℂ} {B:γ→ qb→β→β→ℂ}
  {M:qb→ Module.End ℝ (γ × β→ℝ)}
  (hn:Large n q C) (g₁:GapAt ℝ q) (g₂:GapAt ℂ q)
  (hd:(kd γ:ℝ)≤ level q 1) (ho:Function.Injective o)
  (hR : ∀ x∈R,G (ofPair x))
  (hb : ∀ i g,G g→ Band q (c i g)) (hi : ∀ i g,G g→ d i g=(c i g)⁻¹)
  (hs:Stair o G B M (exp (-level q 140)))
  (shape:jf.Shape q G c d p B) : ¬ qkd hn.widths q (level q (p+200)) M R:=by
 intro hbad
 have hr:3*R.card≤4*R.card:=by omega
 cases shape with
 | real h =>
  cases Subsingleton.elim ft (instFintypeSum Unit Unit)
  apply hbad axisR.grid o (Equiv.refl _) (fun g i=>(c i g).re) R g₁
   (Finset.Subset.refl _) hr le_rfl ho
  intro x hx
  exact qpF hn hs (hR _ hx) (fun i=>hb i _ (hR _ hx))
   (fun i=>hi i _ (hR _ hx)) (fun i=>h i _)
 | separated =>
  cases Subsingleton.elim ft (instFintypeSum Bool Bool)
  apply hbad axisC.grid o (Equiv.refl _) (fun g i=>c i g) R g₂
   (Finset.Subset.refl _) hr le_rfl ho
  intro x hx
  exact qqv hn hs (hR _ hx) (fun i=>hb i _ (hR _ hx))
   (fun i=>hi i _ (hR _ hx))
 | compact h =>
  cases Subsingleton.elim ft Bool.fintype
  obtain ⟨a,ha,U,hu,hcard,hgood⟩:=jx.qqu hn hd c R
  apply hbad (jx.grid ha) o (Equiv.refl _) (fun g i=>jx.slope a (c i g))
   U g₁ hu hcard le_rfl ho
  intro x hx
  rw [show (250:ℝ)+200=450 by norm_num]
  exact jx.qlp hn hs (hR _ (hu hx)) ha
   (fun i=>h i _ (hR _ (hu hx))) (hgood _ hx)
 | near h =>
  cases Subsingleton.elim ft (instFintypeSum Bool Bool)
  have hm:kd γ≤ kd (γ × Bool):=by
   rw [Fintype.card_prod,Fintype.card_bool]; omega
  apply hbad axisR.grid (va o) (vo γ)
   (fun g i=>(c i.1 g).re) R g₁ (Finset.Subset.refl _) hr hm (qpK ho)
  intro x hx
  rw [show (250:ℝ)+200=450 by norm_num]
  exact qoq hn hs (hR _ hx) (fun i=>hb i _ (hR _ hx))
   (fun i=>hi i _ (hR _ hx)) (fun i=>h i _ (hR _ hx))
end qH
end qa.Scale
namespace qa.Scale
open Real qc Law qb
variable {P E:Finset ℂ} {q C:ℝ} {K:Type} [RCLike K] {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qd} {A:Finset qb}
lemma jj.vk (D:jj P q) (h:qP P q C) (hc:0 < C)
  (g₁:GapAt ℝ q) (g₂:GapAt ℂ q)
  (R:Finset qd) (hR:R⊆all D.E) (hA : ∀ a∈R,ofPair a∈D.A)
  (hb:toll P < (R.card:ℝ)):False:=by
 have hd:(kd D.γ:ℝ)≤ level q 1:=by
  apply kl _ (qi.qfs D.size)
  rw [Fintype.card_prod]
  exact kk.mpr (Nat.le_mul_of_pos_right _
   (Fintype.card_pos_iff.mpr D.shape.axes))
 have hh:=qH.qqt h.toLarge g₁ g₂ hd D.inj hA
  D.band D.inv D.stair D.shape
 rw [←D.qbS] at hh
 apply hh
 intro K _ α ι _ _ _ L o e t U hgap hu hcard hα ho hg
 have hl:3*toll P < 4*(U.card:ℝ):=
  (mul_lt_mul_of_pos_left hb (by norm_num:(0:ℝ)<3)).trans_le (by exact_mod_cast hcard)
 obtain ⟨W,hW,hS⟩:=qrr h D.sub (hu.trans hR) (fun _ hz=>hA _ (hu hz)) D.mid hl
 exact D.exclude h hc hgap hS (D.number ▸ hα) ho (e:=e) (t:=t) (L:=L)
  (fun _ hz=>hg _ (hW hz))
end qa.Scale
end
end
namespace qa.Scale.qi
variable {κ:Type*} [Fintype κ]
lemma vp (b:κ→κ→ℂ) (x:κ→ℝ) (i:κ) :
  matrix b x i=(readings (b i) x).re:=rfl
end qa.Scale.qi
namespace qa.Scale
variable {κ:Type*} [Fintype κ]
lemma jU (c:κ→ℂ) (x:κ→ℝ) :
  readings c x = ∑ j,c j*(x j:ℂ):=rfl
end qa.Scale
open Filter Finset Real
open Filter Finset Real qa qa.Scale qa.Scale.qi
open qa.Scale.jf qa.qb
section
lemma qog {C:ℝ} (hs : ∀ (P:Finset ℂ) (E:Finset (ℂ × ℂ)),E⊆P×ˢ P→∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),
 2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→
 (∀ g∈G,t≤((E.filter fun a=>g.1*a.1+g.2=a.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card):qj C:=by
 intro P E he G t N ht hn hp hE hu hg
 let f (g:qb):ℂ × ℂ:=(g.u,g.v)
 have hi:Function.Injective f:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact congrArg₂ qb.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
 have hh:=hs P E he (G.image f) t N ht hn hp hE
  (by rintro p hh; obtain ⟨g,hg,rfl⟩:=kg.mp hh; exact hu g hg)
  (by rintro g hh; obtain ⟨g,hg',rfl⟩:=kg.mp hh; exact hg g hg')
 rwa [kC _ hi] at hh
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
 intro C hc hs
 have hC:=qog hs
 filter_upwards [Scale.qgQ ℝ,Scale.qgQ ℂ] with q g1 g2
 dsimp only
 intro P E he hn hq hlog hscale hconst γ fγ o ho hnum hsize A z M hmid hact hdiam hpop c hband b hshape hclose hlower R hR hb
 let pack (g:qb):ℂ × ℂ:=(g.u,g.v)
 let unpack (g:ℂ × ℂ):qb:=⟨g.1,g.2⟩
 have mem (g:qb) (hg:g∈A.image unpack):pack g∈A:=by
  obtain ⟨a,ha,rfl⟩:=kg.mp hg
  exact ha
 have h:qP P q C:=⟨⟨hn,hq,hlog,hscale,⟨hc.le,hconst⟩⟩,hC⟩
 have hnumber:kd γ=jf.count P.card:=by
  simpa only [jf.count,W,h.log,log_exp] using hnum
 have hacts : ∀ g∈A.image unpack, ∀ a∈qv (E×ˢ E) g, ∀ b∈qv (E×ˢ E) g,
   z a.2-z b.2=M (pack g) (z a.1-z b.1):=by
  intro g hg a ha b hb
  obtain ⟨ha,hax⟩:=kc.mp ha
  obtain ⟨hb,hbx⟩:=kc.mp hb
  obtain ⟨ha₁,ha₂⟩:=kq.mp ha
  obtain ⟨hb₁,hb₂⟩:=kq.mp hb
  change g.u*a.1+g.v=a.2 at hax
  change g.u*b.1+g.v=b.2 at hbx
  have hh:=hact (pack g) (mem g hg) a.1 ha₁ b.1 hb₁
   (by simpa only [pack,hax] using ha₂) (by simpa only [pack,hbx] using hb₂)
  change z (g.u*a.1+g.v)-z (g.u*b.1+g.v)=_ at hh
  simpa only [hax,hbx] using hh
 let B:γ→ qb→ Bool⊕Bool→ Bool⊕Bool→ℂ:=fun i g=>blocks (b true i (pack g)) (b false i (pack g))
 let Q (i:γ) (g:ℂ × ℂ) (x:Bool⊕Bool→ℝ):Bool⊕Bool→ℝ:=Sum.elim (fun j=>(∑ k,b true i g j k*(x (.inl k):ℂ)).re) (fun j=>(∑ k,b false i g j k*(x (.inr k):ℂ)).re)
 have eqQ (i:γ) (g:qb) (x:Bool⊕Bool→ℝ):matrix (B i g) x=Q i (pack g) x:=by
  ext j
  cases j <;> simp [B,Q,vp,jU,blocks,Fintype.sum_sum_type]
 have hshape:Shape q (fun g=>g∈A.image unpack)
   (fun i g=>c i (pack g)) (fun i g=>(c i (pack g))⁻¹) 250 B:=by
  apply Shape.near
  intro i g hg
  have hh:=hshape i (pack g) (mem g hg)
  have htrue:=hh.2 true
  have hfalse:=hh.2 false
  refine ⟨hh.1,b true i (pack g),b false i (pack g),?_,?_,rfl⟩
  ·exact ⟨htrue.1,htrue.2.1,htrue.2.2.1,htrue.2.2.2⟩
  ·exact ⟨hfalse.1,hfalse.2.1,hfalse.2.2.1,hfalse.2.2.2⟩
 let D:jj P q:={
  γ:=γ
  β:=Bool⊕Bool
  number:=hnumber
  size:=⟨ke _,hsize⟩
  order:=o
  inj:=ho
  p:=250
  T:=level q 450
  qbS:=by norm_num
  E:=E
  sub:=he
  A:=A.image unpack
  mid:=fun g hg=>hmid (pack g) (mem g hg)
  z:=z
  M:=fun g=>M (pack g)
  acts:=hacts
  diameter:=hdiam
  qcW:=hpop
  c:=fun i g=>c i (pack g)
  d:=fun i g=>(c i (pack g))⁻¹
  B:=B
  band:=fun i g hg=>hband i (pack g) (mem g hg)
  inv:=fun _ _ _=>rfl
  shape:=hshape
  stair:={
   close:=by
     intro g hg i x
     rw [eqQ]
     exact hclose (pack g) (mem g hg) i x
   lower:=by
     intro g hg i x hx
     rw [eqQ]
     exact hlower (pack g) (mem g hg) i x hx } }
 apply D.vk h hc g1 g2 R ?_ ?_ hb
 ·intro a ha
  exact qY.mpr ⟨(hR a ha).1,(hR a ha).2.1,(hR a ha).2.2.1⟩
 ·intro a ha
  exact kf unpack (hR a ha).2.2.2
end
end
