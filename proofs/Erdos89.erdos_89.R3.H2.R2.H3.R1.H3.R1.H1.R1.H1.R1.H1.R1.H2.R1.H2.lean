import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/- 按 Liam Price 的 Planar89 改编，Apache-2.0。 -/
noncomputable section
open scoped Classical
alias ka := mul_le_mul_of_nonneg_left
alias kb := mul_le_mul_of_nonneg_right
open Finset renaming mem_filter → kc
open Fintype renaming card → kd
open Nat renaming cast_nonneg → ke
open Finset renaming mem_image_of_mem → kf
open Finset renaming mem_image → kg
open Finset renaming filter_subset → kh
open Nat renaming cast_le → ki
alias kj := le_trans
open Finset renaming card_le_card → kk
open Real renaming exp_pos → kl
open Finset renaming card_eq_sum_card_fiberwise → km
open Finset renaming mem_product → kn
alias ko := add_le_add
alias kp := mul_assoc
open Finset renaming sum_le_sum → kq
alias kr := pow_le_pow_left₀
open Finset renaming sum_le_sum_of_subset_of_nonneg → ks
alias kt := le_of_mul_le_mul_left
open Finset renaming mem_offDiag → ku
alias kv := nsmul_eq_mul
open Nat renaming cast_pos → kw
open Real renaming exp_nat_mul → kx
alias ky := le_of_mul_le_mul_right
open Finset renaming card_image_of_injective → kA
open Finset renaming sum_congr → kB
alias kC := mul_nonneg
alias kD := mul_pos
open Finset renaming sum_nonneg → kE
alias kF := one_le_pow₀
open Real renaming exp_le_exp → kG
alias kH := abs_nonneg
alias kI := pow_nonneg
alias kJ := mul_le_mul
alias kK := mul_comm
alias kL := div_le_iff₀
alias kM := le_div_iff₀
alias kN := div_nonneg
section
namespace OMA
open Finset MvPolynomial
private def partitionDegree:ℕ→ℕ
 | 0=>0
 | j+1=>partitionDegree j+3*2^(j/3+1)
end OMA
section
open Finset
namespace qa
variable {α β:Type*} [DecidableEq β]
def qF (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=>f z.1=f z.2
lemma qm {S:Finset α} {f:α→β} {z:α × α} :
  z∈qF S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [qF,kc,kn,and_assoc]
lemma qfi (S:Finset α) (f:α→β) (b:β) :
  ((qF S f).filter fun z=>f z.1=b) =
   (S.filter (fun x=>f x=b)) ×ˢ (S.filter (fun x=>f x=b)):=by
 ext z
 simp only [kc,qm,kn]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=>⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩=>⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma qbr {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  (qF S f).card = ∑ b∈B,(S.filter fun x=>f x=b).card^2:=by
 rw [km (f:=fun z=>f z.1) (t:=B)
  (s:=qF S f) (fun z hz=>h z.1 (qm.mp hz).1)]
 exact kB rfl fun b _=>by rw [qfi,card_product,sq]
lemma qfh {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  S.card^2≤ B.card*(qF S f).card:=by
 rw [qbr h,km (f:=f) (s:=S) (t:=B) h]
 exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
def energy (P:Finset X):ℕ:=(qF P.offDiag lengthOf).card
end Distances
end qa
end
section
open Finset
open scoped ComplexConjugate
namespace qa
abbrev qc:=ℂ × ℂ
abbrev qd:=qc × qc
def vec (p:qc):ℂ:=p.2 - p.1
@[simp] theorem qbB (p:qc) : ‖vec p‖ = lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma je {P:Finset ℂ} {p:qc} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (ku.mp hp).2.2.symm
structure qb where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace qb
def act (g:qb) (z:ℂ):ℂ:=g.u*z+g.v
def domain (P:Finset ℂ) (g:qb):Finset ℂ:=
 P.filter fun z=>g.act z∈P
def k (P:Finset ℂ) (g:qb):ℕ:=(domain P g).card
lemma qbA {P:Finset ℂ} {g:qb} {z:ℂ} :
  z∈domain P g ↔ z∈P∧g.act z∈P:=kc
lemma k_le (P:Finset ℂ) (g:qb):k P g≤ P.card:=
 kk (kh ..)
lemma isometry {g:qb} (hu : ‖g.u‖ = 1):Isometry g.act:=by
 apply Isometry.of_dist_eq
 intro x y
 change dist (g.u*x+g.v) (g.u*y+g.v)=dist x y
 rw [dist_eq_norm,add_sub_add_right_eq_sub, ←mul_sub,norm_mul,hu,one_mul,dist_eq_norm]
lemma qcg {g h:qb} {x y:ℂ} (hxy:x≠y)
  (hx:g.act x=h.act x) (hy:g.act y=h.act y):g=h:=by
 have du:g.u=h.u:=by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [mul_sub,mul_sub]
  unfold act at hx hy
  linear_combination hx - hy
 have dv:g.v=h.v:=by
  unfold act at hx
  rw [du] at hx
  exact add_left_cancel hx
 cases g
 cases h
 exact qb.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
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
lemma unit {P:Finset ℂ} {z:qd} (h:z∈qF P.offDiag lengthOf) :
  ‖(ofPair z).u‖ = 1:=by
 obtain ⟨h₁,h₂,e⟩:=qm.mp h
 have hp:lengthOf z.1≠0:=by rw [←qbB]; exact norm_ne_zero_iff.mpr (je h₁)
 change ‖vec z.2/vec z.1‖ = 1
 rw [norm_div,qbB,qbB, ←e,div_self hp]
lemma qgO {P:Finset ℂ} {z:qd}
  (h:z∈qF P.offDiag lengthOf) :
  z.1∈(domain P (ofPair z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=qm.mp h
 obtain ⟨hx,hy,hne⟩:=ku.mp h₁
 obtain ⟨hx',hy',_⟩:=ku.mp h₂
 rw [ku,qbA,qbA,first,second (je h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma qfY {P:Finset ℂ} {z:qd} (h:z∈qF P.offDiag lengthOf) :
  2≤ k P (ofPair z):=by
 obtain ⟨hx,hy,hne⟩:=ku.mp (qgO h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
end qb
end qa
end
section
open Finset
namespace qa.qb
def qG (E:Finset qc) (g:qb):=E.filter fun a=>g.act a.1=a.2
def pop (E:Finset qc) (g:qb):ℝ:=(qG E g).card
def mass (P:Finset ℂ) (g:qb):ℝ:=k P g
@[simp] theorem qr {E:Finset qc} {g:qb} {a:qc} :
  a∈qG E g ↔ a∈E∧g.act a.1=a.2:=kc
lemma qbF (E:Finset qc) (g:qb):0≤ pop E g:=ke _
lemma vY (P:Finset ℂ) (g:qb):mass P g≤(P.card:ℝ):=ki.mpr (k_le ..)
lemma qdn {E F:Finset qc} (h:E⊆F) (g:qb) :
  pop E g≤ pop F g:=ki.mpr (kk (filter_subset_filter _ h))
lemma vc (P:Finset ℂ) (g:qb):pop (P ×ˢ P) g=mass P g:=by
 have he:qG (P ×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [qr,kn,kg,qbA]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,kA _ (fun x y h=>congrArg Prod.fst h)]
 rfl
lemma qgz {P:Finset ℂ} {E:Finset qc} (h:E⊆P ×ˢ P) (g:qb) :
  pop E g≤ mass P g:=(qdn h g).trans_eq (vc P g)
def qq (C:ℝ):Prop:=
 ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset qb) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.u‖ = 1)→(∀ g∈G,t≤ pop E g) →
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma qoO (h :
  ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card) : ∃ C:ℝ,1≤ C∧qq C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:qb):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [←kA G inj]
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
structure ql where
 K:Subfield ℂ
 [nf:NumberField K]
 stable : ∀ z∈K,conj z∈K
instance (F:ql):NumberField F.K:=F.nf
structure jD (P:Finset ℂ) (F:ql) where
 u:ℂ
 v:ℂ
 hu:u≠0
 image : ∀ z∈P,u*z+v∈F.K
end qa
end
section
open Finset
namespace qa.qb
variable {C:ℝ} {G:Finset qb} {P:Finset ℂ} {E:Finset qc} {l u:ℝ}
lemma qq.qeM (hC:qq C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) {t N:ℝ} (ht:2≤ t) (htn:t≤ N)
  (hn:(P.card:ℝ)≤ N*t) (hg : ∀ g∈G,t≤ pop E g) :
  (G.card:ℝ)*t^2≤ C*(N+Real.sqrt E.card)*E.card:=by
 have ht':0≤ t:=by linarith
 have hn':=ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _ _ hu hg
 ·exact hn.trans (kb (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht')
 ·exact (Real.sq_sqrt (ke E.card)).symm.le.trans
   (kr (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
lemma qq.band (hC:qq C) (hc:0≤ C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hl:2≤ l) (hlu:l≤ u)
  (hg : ∀ g∈G,l≤ pop E g∧pop E g≤ u) :
  let D:=C*(u+P.card/l+Real.sqrt E.card)*E.card
  (∑ g∈G,pop E g^2)≤8*D*(1+Real.log u-Real.log l) ∧
   (∑ g∈G,pop E g)*l≤4*D:=by
 have hl':0 < l:=by linarith
 have hu':=hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.qeM hE (fun _ h=>hu _ (hH h)) (hl.trans ht)
  (ht'.trans (le_add_of_nonneg_right (by positivity))) _ hG
 exact (kL (hl'.trans_le ht)).mp
  ((div_le_div_of_nonneg_left (ke _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
lemma qq.qee (hC:qq C) (hc:0≤ C)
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
  ((hG g hg').trans (vY ..)) (le_mul_of_one_le_right (ke _) ht')
  (by rw [card_product,Nat.cast_mul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (vc P g).symm)
 rw [card_product,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
lemma qq.second (hC:qq C) (hc:0≤ C)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hg : ∀ g∈G,2≤ mass P g) :
  (∑ g∈G,mass P g^2)≤16*C*P.card^3*L P.card:=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty]
  by_cases h:P.card=0
  · simp [h]
  have hl:0≤ L P.card:=Real.log_nonneg (by
   have:(1:ℝ)≤ P.card:=by exact_mod_cast Nat.pos_of_ne_zero h
   linarith)
  positivity
 have hn:=(hg g hg').trans (vY ..)
 have hn':0 < (P.card:ℝ):=by linarith
 have h:=(hC.qee hc hu le_rfl hn (fun g h=>⟨hg g h,vY ..⟩)).1
 apply h.trans
 have hh:1+Real.log P.card-Real.log 2≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ)≤ P.card by linarith)]
 exact (ka hh (by positivity:0≤8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end qa.qb
end
section
open Finset
open scoped ComplexConjugate
namespace qa.Spin
open qb
variable {i:Bool} {P:Finset ℂ} {g:qb} {x y u:ℂ} {r z:qd}
def twist (i:Bool) (x:ℂ):=if i then conj x else x
@[simp] theorem qeA (i:Bool) (x:ℂ):twist i (twist i x)=x:=by
 cases i <;> simp [twist]
@[simp] theorem qhj (i:Bool) (x:ℂ):twist (!i) x=conj (twist i x):=by
 cases i <;> simp [twist]
@[simp] theorem qdE (i:Bool) (x:ℂ) : ‖twist i x‖ = ‖x‖:=by
 cases i <;> simp [twist]
lemma qbK (i:Bool) (x y:ℂ):twist i (x-y)=twist i x - twist i y:=by
 cases i <;> simp [twist]
lemma jK (i:Bool):Isometry (twist i):=by
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,←qbK,qdE,dist_eq_norm]
def reflect (i:Bool) (v:qc):qc:=(twist i v.1,twist i v.2)
def orient (i:Bool) (r:qd):qd:=(reflect i r.1,r.2)
def move (i:Bool) (r:qd):qb:=ofPair (orient i r)
def send (i:Bool) (g:qb) (x:ℂ):=g.act (twist i x)
def pool (i:Bool) (P:Finset ℂ):=P ∪ P.image (twist i)
def dom (i:Bool) (P:Finset ℂ) (g:qb):=P.filter fun z=>send i g z∈P
def freq (i:Bool) (P:Finset ℂ) (g:qb):=(dom i P g).card
abbrev All (P:Finset ℂ):=qF P.offDiag lengthOf
lemma qdh (i:Bool) (hr:r∈All P):orient i r∈All (pool i P):=by
 obtain ⟨hs,ht,he⟩:=qm.mp hr
 obtain ⟨hx,hy,hne⟩:=ku.mp hs
 refine qm.mpr ⟨ku.mpr ⟨mem_union_right _ (kf _ hx),
  mem_union_right _ (kf _ hy),(jK i).injective.ne hne⟩,
  offDiag_mono (subset_union_left) ht,((jK i).dist_eq ..).trans he⟩
lemma qdF (i:Bool) (hr:r∈All P) : ‖(move i r).u‖ = 1:=
 qb.unit (qdh i hr)
lemma qco (i:Bool) (r:qd):send i (move i r) r.1.1=r.2.1:=
 qb.first (orient i r)
lemma qcp (i:Bool) (hr:r∈All P):send i (move i r) r.1.2=r.2.2:=
 qb.second (je (qm.mp (qdh i hr)).1)
lemma qci (i:Bool) (hr:r∈All P):r.1.1∈dom i P (move i r):=
 kc.mpr ⟨(ku.mp (qm.mp hr).1).1,by
  rw [qco]; exact (ku.mp (qm.mp hr).2.1).1⟩
lemma qcr (i:Bool) (hr:r∈All P):r.1.2∈dom i P (move i r):=
 kc.mpr ⟨(ku.mp (qm.mp hr).1).2.1,by
  rw [qcp i hr]; exact (ku.mp (qm.mp hr).2.1).2.1⟩
lemma vl (i:Bool) (hr:r∈All P):2≤ freq i P (move i r):=
 one_lt_card.mpr ⟨_,qci i hr,_,qcr i hr,(ku.mp (qm.mp hr).1).2.2⟩
lemma qdm (i:Bool) (P:Finset ℂ):(pool i P).card≤2*P.card:=
 (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
end qa.Spin
end
section
open Finset
namespace qa.qb
variable {C H:ℝ} {P:Finset ℂ} {G:Finset qb}
def qz (P:Finset ℂ) (H:ℝ) (g:qb):Prop:=
 ‖g.u‖ = 1∧H^2≤ mass P g∧mass P g≤ P.card/H^2
lemma qz.unit {g:qb} (h:qz P H g) : ‖g.u‖ = 1:=h.1
lemma vm {g:qb} (hH:2≤ H) (h:qz P H g) :
  H≤ H^2∧H^2≤(P.card:ℝ)∧(P.card:ℝ)/H^2≤ P.card/H ∧
  (P.card:ℝ)/H≤ P.card:=by
 have hh:H≤ H^2:=by nlinarith
 exact ⟨hh,h.2.1.trans (vY ..),
  div_le_div_of_nonneg_left (ke _) (by linarith) hh,
  div_le_self (ke _) (by linarith)⟩
lemma qq.qme (hC:qq C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qz P H g) :
  (∑ g∈G,mass P g)*H^2≤4*(C*P.card^3):=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty,zero_mul]
  positivity
 obtain ⟨hh,hn,-⟩:=vm hH (hg _ hg')
 exact (hC.qee hc (fun g h=>(hg g h).unit) (hH.trans hh) hn
  (fun g h=>⟨(hg g h).2.1,vY ..⟩)).2
lemma vH {n:ℕ} (hn:(1:ℝ)≤ n):1/2≤ L n:=by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
 linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
lemma vI (n:ℕ):0≤ L n:=by
 by_cases hn:n=0
 · simp [L,hn]
 exact kj (by norm_num) (vH (by exact_mod_cast Nat.pos_of_ne_zero hn))
lemma qq.qgh (hC:qq C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qz P H g)
  {E:Finset qc} (hE:E⊆P ×ˢ P) (he : ∀ g∈G,H≤ pop E g) :
  (∑ g∈G,pop E g^2) ≤
   16*C*L P.card*(Real.sqrt E.card+2*(P.card/H))*E.card:=by
 have hl:=vI P.card
 have hh:0 < H:=by linarith
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 obtain ⟨h₁,h₂,h₃,h₄⟩:=vm hH (hg _ hg')
 have hup (g) (h:g∈G):=(qgz hE g).trans ((hg _ h).2.2.trans h₃)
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
end qa.qb
namespace qa.qb
abbrev all (P:Finset ℂ):=qF P.offDiag lengthOf
def left (z:qd):=(z.1.1,z.2.1)
def right (z:qd):=(z.1.2,z.2.2)
variable {P:Finset ℂ} {S:Finset qd} {G:Finset qb} {C:ℝ}
lemma jk {z:qd} (h:z∈all P) :
  left z∈qG (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qm.mp h
 exact qr.mpr ⟨kn.mpr ⟨(ku.mp h₁).1,(ku.mp h₂).1⟩,first z⟩
lemma vd {z:qd} (h:z∈all P) :
  right z∈qG (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qm.mp h
 exact qr.mpr ⟨kn.mpr ⟨(ku.mp h₁).2.1,(ku.mp h₂).2.1⟩,
  second (je h₁)⟩
lemma qaS (hs:S⊆all P) (hg : ∀ z∈S,ofPair z∈G)
  (E F:qb→ Finset qc) (he : ∀ z∈S,left z∈E (ofPair z))
  (hf : ∀ z∈S,right z∈F (ofPair z)) :
  (S.card:ℝ) ≤ ∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [km (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
 apply kq
 intro g _
 unfold pop
 rw [←Nat.cast_mul,←card_product]
 apply ki.mpr
 apply card_le_card_of_injOn (fun z=>(left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=kc.mp hz
  have hz:z∈S:=hz'
  exact kn.mpr ⟨qr.mpr ⟨he z hz,(qr.mp (jk (hs hz))).2⟩,
   qr.mpr ⟨hf z hz,(qr.mp (vd (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma qfm (hs:S⊆all P) :
  (S.card:ℝ) ≤ ∑ g∈S.image ofPair,mass P g^2:=by
 have h:=qaS hs (G:=S.image ofPair) (fun _ hz=>kf _ hz)
  (fun _=>P ×ˢ P) (fun _=>P ×ˢ P)
  (fun _ hz=>(qr.mp (jk (hs hz))).1)
  (fun _ hz=>(qr.mp (vd (hs hz))).1)
 simpa only [vc,sq] using h
lemma qfQ (hs:S⊆all P) (g) (hg:g∈S.image ofPair) :
  ‖g.u‖ = 1∧2≤ mass P g:=by
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact ⟨unit (hs hz),by unfold mass; exact_mod_cast qfY (hs hz)⟩
lemma qq.qfF (hC:qq C) (hc:0≤ C) (P:Finset ℂ) :
  (energy P:ℝ)≤16*C*P.card^3*L P.card:=by
 have ht:=qfQ (Subset.refl (all P))
 exact (qfm (Subset.refl (all P))).trans
  (hC.second hc (fun _ h=>(ht _ h).1) (fun _ h=>(ht _ h).2))
end qa.qb
end
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace qa
lemma L_pos {n:ℕ} (hn:1≤ n):0 < L n:=by
 apply Real.log_pos
 have:1≤(n:ℝ):=by exact_mod_cast hn
 linarith
lemma qeG {n m:ℕ} (hn:1≤ n) (h:n≤ m):L n≤ L m:=by
 unfold L
 apply Real.log_le_log (by positivity)
 gcongr
end qa
end
section
open Finset
namespace qa.qb
variable {A B P:Finset ℂ} {G:Finset qb} {C:ℝ}
def cross (A B:Finset ℂ):Finset qd:=
 (A.offDiag ×ˢ B.offDiag).filter fun z=>lengthOf z.1=lengthOf z.2
lemma qbz {z:qd} :
  z∈cross A B ↔ z.1∈A.offDiag∧z.2∈B.offDiag∧lengthOf z.1=lengthOf z.2:=by
 simp [cross,and_assoc]
lemma qfo (A B:Finset ℂ) :
  (cross A B).card^2≤ energy A*energy B:=by
 let S:=distanceSet A ∪ distanceSet B
 have ha : ∀ p∈A.offDiag,lengthOf p∈S:=
  fun _ h=>mem_union_left _ (kf _ h)
 have hb : ∀ p∈B.offDiag,lengthOf p∈S:=
  fun _ h=>mem_union_right _ (kf _ h)
 let f:=fun z:qd=>lengthOf z.1
 have hf:Set.MapsTo f ↑(cross A B) (↑S:Set ℝ):=fun _ h=>ha _ (qbz.mp h).1
 have he (d:ℝ):((cross A B).filter (fun z=>f z=d)) =
   (A.offDiag.filter (fun p=>lengthOf p=d)) ×ˢ
     B.offDiag.filter (fun p=>lengthOf p=d):=by
  ext z
  simp only [kc,qbz,kn,f]
  grind
 unfold energy
 rw [qbr ha,qbr hb,km hf]
 simp_rw [he,card_product]
 exact sum_mul_sq_le_sq_mul_sq S _ _
lemma qge (A B:Finset ℂ) (g:qb) (hg : ‖g.u‖ = 1) :
  (qG (A ×ˢ B) g).offDiag.card ≤
   ((cross A B).filter fun z=>ofPair z=g).card:=by
 apply card_le_card_of_injOn (fun z=>(left z,right z))
 ·rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
  obtain ⟨h₁,h₂,hne⟩:=ku.mp hz
  obtain ⟨h₁,e₁⟩:=qr.mp h₁
  obtain ⟨h₂,e₂⟩:=qr.mp h₂
  change g.act x=u at e₁
  change g.act y=v at e₂
  subst u v
  have hx:x≠y:=fun h=>hne (by simp [h])
  have hxy:(x,y)∈A.offDiag:=
   ku.mpr ⟨(kn.mp h₁).1,(kn.mp h₂).1,hx⟩
  apply kc.mpr
  refine ⟨qbz.mpr ⟨hxy,ku.mpr ⟨(kn.mp h₁).2,
   (kn.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
  apply qcg hx
  ·exact first ((x,y),(g.act x,g.act y))
  ·exact second (z:=((x,y),(g.act x,g.act y))) (je hxy)
 ·intro z _ w _ h
  exact congrArg (fun z=>(left z,right z)) h
lemma qfp (A B:Finset ℂ) (hu : ∀ g∈G, ‖g.u‖ = 1) :
  (∑ g∈G,if 2≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g^2 else 0) ≤
   2*((cross A B).card:ℝ):=by
 have ht:=km (s:=cross A B) (f:=ofPair)
  (t:=G ∪ (cross A B).image ofPair) (fun z h=>mem_union_right _ (kf _ h))
 rw [ht,Nat.cast_sum,mul_sum]
 apply kj _ (ks (subset_union_left (s₂:=(cross A B).image ofPair))
  (fun _ _ _=>by positivity))
 apply kq
 intro g h
 have h':=qge A B g (hu g h)
 rw [offDiag_card] at h'
 unfold pop
 split
 ·rename_i hj
  have hj':2≤(qG (A ×ˢ B) g).card:=by exact_mod_cast hj
  exact_mod_cast (show (qG (A ×ˢ B) g).card^2 ≤
   2*((cross A B).filter fun z=>ofPair z=g).card by
     rw [sq]
     have hm:=Nat.mul_le_mul_left (qG (A ×ˢ B) g).card hj'
     omega)
 positivity
lemma qq.qcT (hC:qq C) (hc:0≤ C) (ha:A⊆P) :
  (energy A:ℝ)≤16*C*A.card^3*L P.card:=by
 apply (hC.qfF hc A).trans
 by_cases h:1≤ A.card
 ·exact ka (qeG h (kk ha)) (by positivity)
 have h':A.card=0:=by omega
 simp [h']
lemma qq.qfn (hC:qq C) (hc:0≤ C)
  (ha:A⊆P) (hb:B⊆P) :
  ((cross A B).card:ℝ) ≤
   16*C*L P.card*((A.card:ℝ)*B.card)*Real.sqrt ((A.card:ℝ)*B.card):=by
 have hl:=vI P.card
 apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply kj (b:=(energy A:ℝ)*energy B)
 ·exact_mod_cast qfo A B
 apply (kJ (hC.qcT hc ha) (hC.qcT hc hb) (by positivity) (by positivity)).trans_eq
 rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
 ring
def charge (A B:Finset ℂ) (g:qb):ℝ:=
 (if 2≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g^2 else 0) /
  Real.sqrt ((A.card:ℝ)*B.card)
lemma qfa (A B:Finset ℂ) (g:qb):0≤ charge A B g:=by
 unfold charge
 split <;> positivity
lemma qq.qeZ (hC:qq C) (hc:0≤ C)
  (ha:A⊆P) (hb:B⊆P) (hu : ∀ g∈G, ‖g.u‖ = 1) :
  (∑ g∈G,charge A B g)≤32*C*L P.card*((A.card:ℝ)*B.card):=by
 unfold charge
 rw [←sum_div]
 have hl:=vI P.card
 by_cases h:(A.card:ℝ)*B.card=0
 · simp [h]
 rw [kL (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)))]
 linarith [qfp A B hu,hC.qfn hc ha hb]
end qa.qb
namespace qa
open qb
variable {α β:Type*} [DecidableEq β]
def freq (A:Finset α) (f:α→β) (y:β):ℝ:=(A.filter fun x=>f x=y).card
lemma vk {A:Finset α} {B:Finset β} {f:α→β}
  (h : ∀ x∈A,f x∈B) : ∑ y∈B,freq A f y=(A.card:ℝ):=by
 unfold freq
 rw [←Nat.cast_sum,←km h]
lemma qs (A:Finset α) (f:α→β) (y:β):0≤ freq A f y:=
 ke _
end qa
namespace qa
open qb
namespace qb
def opposite (z:qd):qd:=(z.1,z.2.swap)
def qP (z:qd):qd:=(z.1.swap,z.2.swap)
lemma qY {P:Finset ℂ} {z:qd} (h:z∈all P) :
  opposite z∈all P:=by
 obtain ⟨ha,hb,he⟩:=qm.mp h
 obtain ⟨hx,hy,hn⟩:=ku.mp hb
 exact qm.mpr ⟨ha,ku.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
lemma qca {P:Finset ℂ} {z:qd} (h:z∈all P) :
  qP z∈all P:=by
 obtain ⟨ha,hb,he⟩:=qm.mp (qY h)
 obtain ⟨hx,hy,hn⟩:=ku.mp ha
 exact qm.mpr ⟨ku.mpr ⟨hy,hx,hn.symm⟩,hb,(dist_comm _ _).trans he⟩
lemma jh {P:Finset ℂ} {z:qd} (h:z∈all P) :
  ofPair (qP z)=ofPair z:=by
 apply qcg (ku.mp (qm.mp h).1).2.2
 ·exact (second (je (qm.mp (qca h)).1)).trans (first z).symm
 ·exact (first (qP z)).trans (second (je (qm.mp h).1)).symm
lemma vK:Function.Injective opposite:=
 Function.LeftInverse.injective (f:=opposite) (g:=opposite) (fun _=>rfl)
lemma qbZ:Function.Injective qP:=
 Function.LeftInverse.injective (f:=qP) (g:=qP) (fun _=>rfl)
end qb
end qa
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.qg
open qb Spin
variable {P E:Finset ℂ} {a:ℝ} {x:ℂ}
variable {i:Bool} {g h:qb} {p:qc}
def flipX (i:Bool) (a:qc):qc:=(twist i a.1,a.2)
lemma qaO (i:Bool):Function.Injective (flipX i):=
 Function.LeftInverse.injective (g:=flipX i) (fun a=>by simp [flipX])
def mass (i:Bool) (P:Finset ℂ) (g:qb):ℝ:=Spin.freq i P g
lemma qkd {E:Finset qc} (he:E⊆P ×ˢ P)
  (h : ∀ x∈dom i P g,(x,send i g x)∈E) :
  pop (E.image (flipX i)) g=mass i P g:=by
 unfold pop mass Spin.freq
 congr 1
 apply card_bij' (fun a _=>twist i a.1)
  (fun x _=>(twist i x,send i g x))
 ·intro a ha
  obtain ⟨ha,he'⟩:=qr.mp ha
  obtain ⟨p,hp,rfl⟩:=kg.mp ha
  have hm:=kn.mp (he hp)
  simp only [flipX,qeA]
  have e:send i g p.1=p.2:=he'
  exact kc.mpr ⟨hm.1,e.symm ▸ hm.2⟩
 ·intro x hx
  exact qr.mpr ⟨kf (flipX i) (h x hx),rfl⟩
 ·intro a ha
  simp only [qeA,send,(qr.mp ha).2]
 ·exact fun x _=>qeA i x
lemma vn (i:Bool) (h:E⊆P) :
  E.image (twist i)⊆pool i P:=(image_mono _ h).trans subset_union_right
lemma qke {T:Finset qc} (i:Bool) (he:T⊆P ×ˢ P) :
  T.image (flipX i)⊆pool i P ×ˢ pool i P:=by
 intro a ha
 obtain ⟨p,hp,rfl⟩:=kg.mp ha
 obtain ⟨hx,hy⟩:=kn.mp (he hp)
 exact kn.mpr ⟨vn i Subset.rfl (kf _ hx),mem_union_left _ hy⟩
end qa.qg
namespace qa.qg
open qb Spin
variable {u v:ℝ} {y:ℂ}
variable {i:Bool} {g:qb}
def inverse (i:Bool) (g:qb) (y:ℂ):=twist i (g.u⁻¹*(y - g.v))
lemma undo (i:Bool) (hg : ‖g.u‖ = 1) (y:ℂ):inverse i g (send i g y)=y:=by
 have hu:g.u≠0:=norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
 simp [inverse,send,act,hu]
end qa.qg
namespace qa.qg
open qb Spin
variable {a:ℝ} {x y:ℂ}
variable {h:qb}
variable {S:Finset qc}
section Generic
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {d:ℝ}
def atKey (T:Finset α) (f:α→β) (a:β):=T.filter fun x=>f x=a
lemma qhO {U:Finset β} (h : ∀ y∈U,d≤((atKey T f y).card:ℝ)) :
  U.card*d≤(T.card:ℝ):=by
 let S:=T.filter fun x=>f x∈U
 have hs : ∀ x∈S,f x∈U:=fun x hx=>(kc.mp hx).2
 rw [←kv,←sum_const]
 apply (kq h).trans
 apply kj _ (ki.mpr (kk (show S⊆T from kh ..)))
 rw [km hs,Nat.cast_sum]
 exact kq fun a ha=>ki.mpr (kk fun x hx =>
  kc.mpr ⟨kc.mpr ⟨(kc.mp hx).1,(kc.mp hx).2.symm ▸ ha⟩,
   (kc.mp hx).2⟩)
end Generic
end qa.qg
end
section
open Finset Real
open scoped Pointwise
namespace qa.qg
namespace BSG
variable {α β:Type*} [DecidableEq α] [DecidableEq β]
variable {X:Finset α} {Y:Finset β} {R:Finset (α × β)} {K M:ℝ}
def left (R:Finset (α × β)) (X:Finset α) (y:β):=
 X.filter fun x=>(x,y)∈R
def common (R:Finset (α × β)) (Y:Finset β) (p:α × α):=
 Y.filter fun y=>(p.1,y)∈R∧(p.2,y)∈R
def bad (R:Finset (α × β)) (Y:Finset β) (t:ℝ) (p:α × α):=
 ((common R Y p).card:ℝ) < t
def faults (R:Finset (α × β)) (X:Finset α) (Y:Finset β) (t:ℝ):=
 (X ×ˢ X).filter (bad R Y t)
lemma qlK (hr:R⊆X ×ˢ Y) :
  ∑ y∈Y,((left R X y).card:ℝ)=R.card:=by
 have he:(X ×ˢ Y).filter (· ∈ R)=R:=by
  ext x; simp only [kc,and_iff_right_iff_imp]; exact fun h=>hr h
 conv_rhs=>rw [←he]
 simp only [left,card_filter,Nat.cast_sum]
 rw [sum_product_right]
lemma qkR {t:ℝ} (R:Finset (α × β)) (X:Finset α) (Y:Finset β) (ht:0≤ t) :
  ∑ y∈Y,((faults R (left R X y) Y t).card:ℝ)≤(X.card:ℝ)^2*t:=by
 let S:=faults R X Y t
 have he (y:β):faults R (left R X y) Y t =
   S.filter (fun p=>(p.1,y)∈R∧(p.2,y)∈R):=by
  ext p; simp only [faults,S,left,kc,kn]; tauto
 have hh:(∑ y∈Y,((faults R (left R X y) Y t).card:ℝ)) =
   ∑ p∈S,((common R Y p).card:ℝ):=by
  simp only [he,common,card_filter,Nat.cast_sum]
  rw [sum_comm]
 rw [hh]
 apply (sum_le_card_nsmul S _ t (fun p hp=>le_of_lt (kc.mp hp).2)).trans
 rw [kv]
 have hs:S.card≤ X.card^2:=(card_filter_le ..).trans_eq (by rw [card_product,sq])
 exact kb (by exact_mod_cast hs) ht
set_option maxHeartbeats 1800000 in
lemma qmn (hm:0 < M) (hk:10≤ K)
  (hx:(X.card:ℝ)≤ M*K) (hy:(Y.card:ℝ)≤ M*K) (hr:R⊆X ×ˢ Y)
  (he:M^2/K≤ R.card) :
  ∃ U⊆X,M/K^3≤ U.card∧((faults R U Y (M/K^10)).card:ℝ)≤(U.card:ℝ)^2/100:=by
 have hk':0 < K:=by linarith
 let t:=M/K^10
 let d:=M/K^3
 have hd:0 < d:=by unfold d; positivity
 have ht:0 < t:=by unfold t; positivity
 let U:=left R X
 let E (y):ℝ:=(faults R (U y) Y t).card
 have hE (y):0≤ E y:=ke _
 have hh : ∑ y∈Y,(d+100*E y/d) < ∑ y∈Y,((U y).card:ℝ):=by
  rw [sum_add_distrib,sum_const,kv,←sum_div,←mul_sum]
  apply lt_of_lt_of_le _ (he.trans_eq (qlK hr).symm)
  calc
   _≤ M*K*d+100*((M*K)^2*t)/d:=by
     have hs:(∑ y∈Y,E y)≤(M*K)^2*t:=
       (qkR R X Y ht.le).trans (by gcongr)
     gcongr
   _=M^2/K*(1/K+100/K^4):=by unfold d t; field_simp
   _ < M^2/K:=by
     apply mul_lt_of_lt_one_right (by positivity)
     have hh₁:=div_le_div_of_nonneg_left zero_le_one (by norm_num) hk
     have hh₂:=div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤100)
       (by norm_num) (kr (by norm_num) hk 4)
     norm_num at hh₁ hh₂ ⊢
     linarith
 obtain ⟨y,hy',h⟩:=exists_lt_of_sum_lt hh
 have h₁:d≤((U y).card:ℝ):=kj
  (le_add_of_nonneg_right (by have:=hE y; positivity)) h.le
 refine ⟨U y,kh ..,h₁,?_⟩
 have h₂:100*E y/d≤((U y).card:ℝ):=by linarith
 rw [kM (by norm_num),kK,sq]
 exact ((kL hd).mp h₂).trans (ka h₁ (by positivity))
def damaged (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) (x:α):=
 U.filter fun z=>bad R Y t (x,z)
lemma qkQ (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) :
  ∑ x∈U,((damaged R U Y t x).card:ℝ)=(faults R U Y t).card:=by
 simp only [damaged,faults,card_filter,Nat.cast_sum,sum_product]
set_option maxHeartbeats 1800000 in
lemma core {t:ℝ} (hu:((faults R X Y t).card:ℝ)≤(X.card:ℝ)^2/100)
  (hx:0 < (X.card:ℝ)) :
  ∃ A⊆X,(X.card:ℝ)/2≤ A.card ∧ ∀ x∈A, ∀ y∈A,
   ∃ Z⊆X,(X.card:ℝ)/2≤ Z.card ∧
     ∀ z∈Z,t≤((common R Y (x,z)).card:ℝ)∧t≤((common R Y (y,z)).card:ℝ):=by
 let D:=damaged R X Y t
 let A:=X.filter fun x=>((D x).card:ℝ)≤(X.card:ℝ)/4
 have ha (x) (h:x∈A):((D x).card:ℝ)≤(X.card:ℝ)/4:=(kc.mp h).2
 refine ⟨A,kh ..,?_,?_⟩
 ·have hd:((X\A).card:ℝ)*(X.card/4:ℝ)≤(X.card:ℝ)^2/100:=by
   rw [←kv,←sum_const]
   apply kj _ ((qkQ R X Y t).le.trans hu)
   refine kj (b:= ∑ x∈X\A,((D x).card:ℝ)) (kq fun x h =>
     le_of_not_ge fun he=>(mem_sdiff.mp h).2 (kc.mpr ⟨(mem_sdiff.mp h).1,he⟩)) ?_
   exact ks sdiff_subset (fun _ _ _=>ke _)
  have hh:(X.card:ℝ)≤((X\A).card:ℝ)+A.card:=
   by exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=A))
  apply kt _ hx
  linarith [ka hh hx.le,sq_nonneg (X.card:ℝ)]
 intro x hx y hy
 let B:=D x ∪ D y
 have hh:(X.card:ℝ)≤((X\B).card:ℝ)+(D x).card+(D y).card:=by
  rw [add_assoc]
  exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=B)).trans
   (Nat.add_le_add_left (card_union_le ..) _)
 refine ⟨X\B,sdiff_subset,by linarith [ha x hx,ha y hy],?_⟩
 intro z hz
 obtain ⟨hz,hb⟩:=mem_sdiff.mp hz
 exact ⟨le_of_not_gt fun h=>hb (mem_union_left _ (kc.mpr ⟨hz,h⟩)),
  le_of_not_gt fun h=>hb (mem_union_right _ (kc.mpr ⟨hz,h⟩))⟩
end BSG
end qa.qg
end
section
open Real
namespace qa
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (kG.mpr ha)⟩
abbrev _root_.pCa:=@qa.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:=@qa.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:=(h.mono ha).le
abbrev _root_.pCb:=@qa.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(kl x).le,le_rfl⟩
abbrev _root_.pCe:=@qa.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:=@qa.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤ exp 1^100:=kr (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [←Real.exp_nat_mul];norm_num
abbrev _root_.pCm:=@qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨kC hx.nonneg hy.nonneg,(kJ hx.le hy.le hy.nonneg (kl _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:=@qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨kI hx.nonneg _,(kr hx.nonneg hx.le n).trans_eq (kx _ _).symm⟩
abbrev _root_.pCi:=@qa.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [←exp_neg];exact unit _
abbrev _root_.pCf:=@qa.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [div_eq_mul_inv,sub_eq_add_neg]
 exact hx.mul (neg b)
abbrev _root_.pCg:=@qa.Cap.div
lemma vi (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:=@qa.Cap.vi
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:=@qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (ko (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [←mul_two,Real.exp_add]
 exact ka (by linarith [Real.exp_one_gt_d9]) (kl _).le
abbrev _root_.pCl:=@qa.Cap.add
end Cap
end qa
end
section
open Finset
namespace qa
open qb
namespace Cells
def flip (x:qd):=qP (opposite x)
lemma qaO:Function.Injective flip:=qbZ.comp vK
end Cells
end qa
end
section
open Finset
open scoped Pointwise
namespace qa.qn
variable {α:Type*} [Fintype α] {f:α→ℝ} {t:ℝ}
def vF (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=>(k:ℝ)*t ≤ ∑ i,f (w i)
lemma qcX (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ((vF f k t).card:ℝ)≤(kd α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4):=by
 let u:=t/2
 have h₀:0≤ u:=by unfold u; positivity
 have hm:=qhY hf hs h₀ (by unfold u; linarith)
 have h₁ (w:Fin k→α) (hw:w∈vF f k t) :
   Real.exp (u*(k*t)) ≤ ∏ i,Real.exp (u*f (w i)):=by
  rw [←Real.exp_sum,←mul_sum]
  exact Real.exp_le_exp.mpr (ka (kc.mp hw).2 h₀)
 apply ky _ (Real.exp_pos (u*(k*t)))
 rw [←kv,←sum_const]
 apply (kq h₁).trans
 apply (ks (subset_univ _) (fun w _ _=>prod_nonneg
  (fun _ _=>(Real.exp_pos _).le))).trans
 rw [qjk (fun a=>Real.exp (u*f a))]
 apply (kr (kE fun _ _=>(Real.exp_pos _).le) hm k).trans_eq
 rw [mul_pow,←Real.exp_nat_mul,kp,←Real.exp_add]
 unfold u
 ring_nf
def outliers (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=>(k:ℝ)*t < |∑ i,f (w i)|
lemma qgr (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ((outliers f k t).card:ℝ)≤2*((kd α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4)):=by
 have h:outliers f k t⊆vF f k t ∪ vF (-f) k t:=by
  intro w hw
  have hh:=(kc.mp hw).2
  simp only [mem_union,vF,kc,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
  rcases lt_abs.mp hh with h|h
  ·exact Or.inl h.le
  exact Or.inr (by linarith)
 have he:=ki (α:=ℝ) |>.mpr ((kk h).trans (card_union_le _ _))
 rw [Nat.cast_add] at he
 apply he.trans
 rw [two_mul]
 exact ko (qcX hf hs ht hu k)
  (qcX (by simpa) (by simp [hs]) ht hu k)
end qa.qn
namespace qa.qn
variable {α β:Type*} [Fintype α] [Fintype β] {t m:ℝ} {k:ℕ}
def err (f:β→α→ℝ) (w:Fin k→α) (x:β):ℝ:=∑ i,f x (w i)
def badArgs (f:β→α→ℝ) (t:ℝ) (w:Fin k→α):Finset β:=
 univ.filter fun x=>k*t < |err f w x|
def accurate (f:β→α→ℝ) (k:ℕ) (t m:ℝ):Finset (Fin k→α):=
 univ.filter fun w=>((badArgs f t w).card:ℝ)≤ t*m
variable {f:β→α→ℝ}
lemma qeO (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a,f x a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ∑ w:Fin k→α,((badArgs f t w).card:ℝ) ≤
   kd β*(2*((kd α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4))):=by
 unfold badArgs
 simp_rw [←sum_boole]
 rw [sum_comm]
 conv_rhs=>rw [←card_univ,←kv,←sum_const]
 apply kq
 intro x _
 rw [sum_boole]
 exact qgr (hf x) (hs x) ht hu k
lemma qeJ (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a,f x a=0)
  (ht:0 < t) (hu:t≤1) (hm:0 < m)
  (h:4*kd β*Real.exp (-(k:ℝ)*t^2/4)≤ t*m) :
  kd α^k≤2*(accurate f k t m).card:=by
 let S:=univ \ accurate f k t m
 have h₁:(S.card:ℝ)*(t*m) ≤ ∑ w:Fin k→α,((badArgs f t w).card:ℝ):=by
  rw [←kv,←sum_const]
  apply kj _ (ks (subset_univ S) (fun _ _ _=>ke _))
  apply kq
  intro w hw
  exact le_of_not_ge fun h'=>(mem_sdiff.mp hw).2 (kc.mpr ⟨mem_univ _,h'⟩)
 have he:=h₁.trans (qeO hf hs ht.le hu k)
 have hp:=kb h (show 0≤(kd α:ℝ)^k by positivity)
 have h₂:2*S.card≤ kd α^k:=by
  suffices (2:ℝ)*S.card≤(kd α:ℝ)^k by exact_mod_cast this
  apply kt _ (show 0 < t*m by positivity)
  linarith
 have h₃:S.card+(accurate f k t m).card=kd α^k:=by
  rw [show S=univ \ accurate f k t m by rfl,
   card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
 omega
end qa.qn
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k:ℕ}
variable {h:G→ℝ}
def qv (A:Finset G) (h:G→ℝ) (x:G):=
 ∑ a∈A, ∑ b∈A,h (x+a-b)
def centered (A:Finset G) (h:G→ℝ) (x:G) (a:A):=
 h (x-(a:G)) - (∑ b∈A,h (x-b))/A.card
omit [DecidableEq G] [Fintype G] in
lemma qeX (ha:A.Nonempty) (h:G→ℝ) (x:G) :
  ∑ a,centered A h x a=0:=by
 have hp:(A.card:ℝ)≠0:=(kw.mpr (card_pos.mpr ha)).ne'
 simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a=>h (x-a)),sum_const,card_univ,
  Fintype.card_coe,kv,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
lemma qcK (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1) (x:G) (a:A) :
  |centered A h x a| ≤ 1:=by
 have hp:=kw (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have h₀:(0:ℝ) ≤ ∑ b∈A,h (x-b):=kE (fun _ _=>(hh _).1)
 have h₁:(∑ b∈A,h (x-b))/A.card≤1:=by
  rw [kL hp,one_mul]
  simpa using sum_le_card_nsmul A (fun b=>h (x-b)) 1 (fun _ _=>(hh _).2)
 rw [centered,abs_le]
 constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,kN h₀ hp.le]
def probeSum (h:G→ℝ) (w:Fin k→ A) (x:G):=
 ∑ a∈A, ∑ i,h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
lemma qgY (A:Finset G) (w:Fin k→ A) (h:G→ℝ) (x:G) :
  (∑ a∈A,err (centered A h) w (x+a)) =
   probeSum h w x - k*qv A h x/A.card:=by
 simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,kv,
  probeSum,qv,←mul_sum,←sum_div,mul_div_assoc]
end qa.qn
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A:Finset G} {m n:ℕ}
open Real
structure Small (A:Finset G) (k:ℕ):Prop where
 pos:0 < k
 nonempty:A.Nonempty
 diff:((A-A).card:ℝ)≤ exp k*A.card
variable {k:ℕ}
lemma Small.growth (h:Small A k) (m n:ℕ) :
  ((m • A - n • A).card:ℝ)≤ exp (((m:ℝ)+n)*k)*A.card:=by
 have ha:(0:ℝ) < A.card:=by exact_mod_cast card_pos.mpr h.nonempty
 have hh:=(NNRat.cast_le (K:=ℝ)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
 push_cast at hh
 apply hh.trans
 rw [←Nat.cast_add,Real.exp_nat_mul]
 exact kb (kr (by positivity)
  ((kL ha).mpr h.diff) _) ha.le
end qa.qn
end
section
open Finset qa.qn Real
namespace qa.Scale
open qb
variable {κ:Type*} [Fintype κ]
def corner (κ:Type*):(κ→ℤ) →+ (κ→ℝ):=
 AddMonoidHom.mk' (fun x i=>(x i:ℝ)) (by simp [funext_iff])
end qa.Scale
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {C H T B s δ:ℝ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
def weight (P:Finset ℂ) (H:ℝ) (E:Finset qc):=√E.card+2*(P.card/H)
def paid (P:Finset ℂ) (H:ℝ) (E:Finset qc) (g:qb):=
 if H≤ pop E g then pop E g^2/weight P H E else 0
lemma vf (hn:0 < P.card) (hH:0 < H) (E:Finset qc) :
  0 < weight P H E:=by unfold weight; positivity
lemma qdi (hn:0 < P.card) (hH:0 < H) (E:Finset qc) (g:qb) :
  0≤ paid P H E g:=by
 unfold paid
 have:=vf hn hH E
 split <;> positivity
lemma qgs (hC:qq C) (hc:0≤ C) (hn:0 < P.card) (hH:2≤ H)
  (hg : ∀ g∈G,qz P H g) (he:E⊆P ×ˢ P) :
  ∑ g∈G,paid P H E g≤16*C*L P.card*E.card:=by
 unfold paid
 rw [←sum_filter,←sum_div,kL (vf hn (by linarith:0 < H) _)]
 apply kj (hC.qgh hc hH
  (fun _ h=>hg _ (kc.mp h).1) he (fun _ h=>(kc.mp h).2))
 unfold weight
 exact le_of_eq (by ring)
def bin (D:Finset qc) (f:qc→ι) (i:ι):=
 D.filter fun x=>f x=i
lemma qdl (hC:qq C) (hc:0≤ C) (hn:0 < P.card) (hH:2≤ H)
  (hg : ∀ g∈G,qz P H g) (he:D⊆P ×ˢ P) (f:qc→ι) :
  ∑ g∈G, ∑ i∈D.image f,paid P H (bin D f i) g≤16*C*L P.card*P.card^2:=by
 rw [sum_comm]
 refine (kq fun i hi=>qgs hC hc hn hH hg
  (show bin D f i⊆P ×ˢ P from (kh ..).trans he)).trans ?_
 rw [←mul_sum,←Nat.cast_sum]
 have hl:=vI P.card
 apply ka _ (by positivity)
 unfold bin
 rw [←km (fun _ hx=>kf f hx)]
 exact (ki.mpr (kk he)).trans_eq (by rw [card_product,Nat.cast_mul,sq])
set_option maxHeartbeats 1800000 in
lemma qgw (hn:0 < P.card) (hH:2≤ H) (hg:qz P H g)
  (f:qc→ι) {I:Finset ι} (hi:I⊆D.image f)
  (hw : ∑ i∈I,weight P H (bin D f i)≤δ*P.card)
  (hd:0≤δ) (hd':δ≤1) :
  (∑ i∈I,pop (bin D f i) g)^2 ≤
   2*δ*(mass P g^2+P.card * ∑ i∈D.image f,paid P H (bin D f i) g):=by
 have hp:0 < H:=by linarith
 let J:=I.filter fun i=>H≤ pop (bin D f i) g
 let K:=I.filter fun i => ¬H≤ pop (bin D f i) g
 let w:=fun i=>weight P H (bin D f i)
 let y:=fun i=>paid P H (bin D f i) g
 have hw' (i):0≤ w i:=(vf hn hp _).le
 have hy' (i):0≤ y i:=qdi hn hp _ _
 have hh:(∑ i∈J,pop (bin D f i) g)^2 ≤
   δ*P.card * ∑ i∈D.image f,y i:=by
  have hd₀:(∑ i∈J,w i)≤δ*P.card:=
   (ks (kh ..) (fun _ _ _=>hw' _)).trans hw
  refine kj (sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _=>hw' _)
   (fun _ _=>hy' _) ?_) (kJ hd₀ (ks
     ((kh ..).trans hi) (fun _ _ _=>hy' _))
     (kE (fun _ _=>hy' _)) (by positivity))
  intro i h
  unfold y paid w
  rw [if_pos (kc.mp h).2,mul_div_cancel₀ _ (vf hn hp _).ne']
 have hK:(K.card:ℝ)*H≤δ*mass P g:=by
  have h₁ : ∑ _∈K,(P.card:ℝ)/H≤δ*P.card:=by
   refine kj (kq (g:=w) ?_) ((ks
     (show K⊆I from kh ..) (fun _ _ _=>hw' _)).trans hw)
   intro i hi
   unfold w weight
   linarith [Real.sqrt_nonneg (↑(bin D f i).card),show (0:ℝ)≤ P.card/H by positivity]
  rw [sum_const,kv,←mul_div_assoc,kL hp] at h₁
  have h₂:(K.card:ℝ)≤δ*H:=ky
   (by rwa [mul_right_comm δ] at h₁) (kw.mpr hn)
  exact (kb h₂ hp.le).trans
   (by rw [kp,←sq]; exact ka hg.2.1 hd)
 have hs:(∑ i∈K,pop (bin D f i) g)^2≤δ*mass P g^2:=by
  have h₃ : ∑ i∈K,pop (bin D f i) g≤δ*mass P g:=by
   apply kj _ hK
   rw [←kv,←sum_const]
   exact kq fun _ h=>le_of_not_ge (kc.mp h).2
  apply (kr (kE fun _ _=>qbF ..) h₃ 2).trans
  rw [mul_pow]
  exact kb (by nlinarith) (sq_nonneg _)
 rw [←sum_filter_add_sum_filter_not I (fun i=>H≤ pop (bin D f i) g)]
 change ((∑ i∈J,pop (bin D f i) g) + ∑ i∈K,pop (bin D f i) g)^2 ≤
  2*δ*(mass P g^2+P.card * ∑ i∈D.image f,y i)
 linarith only [hh,hs,sq_nonneg ((∑ i∈J,pop (bin D f i) g) -
  ∑ i∈K,pop (bin D f i) g)]
def scale (P:Finset ℂ) (C:ℝ):=C*L P.card*P.card^3
lemma qw (P:Finset ℂ) (hc:0≤ C):0≤ scale P C:=by
 have:=vI P.card
 unfold scale; positivity
def part (D:Finset qc) (f:qc→ι) (I:Finset ι):=
 D.filter fun p=>f p∈I
set_option maxHeartbeats 1800000 in
lemma qdj (hC:qq C) (hc:0≤ C) (hn:0 < P.card) (hH:2≤ H)
  (hg : ∀ g∈G,qz P H g) (he:D⊆P ×ˢ P)
  (f:qc→ι) (I:qb→ Finset ι) (hi : ∀ g∈G,I g⊆D.image f)
  (hw : ∀ g∈G, ∑ i∈I g,weight P H (bin D f i)≤δ*P.card)
  (hd:0≤δ) (hd':δ≤1) :
  ∑ g∈G,pop (part D f (I g)) g^2≤64*δ*scale P C:=by
 have hs:=hC.second hc (fun _ h=>(hg _ h).1)
  (fun _ h=>(hH.trans (vm hH (hg _ h)).1).trans (hg _ h).2.1)
 have ht:=qdl hC hc hn hH hg he f
 calc
  _ ≤ ∑ g∈G,2*δ*(mass P g^2+P.card * ∑ i∈D.image f,paid P H (bin D f i) g):=by
   refine kq fun g h => ?_
   have eq:pop (part D f (I g)) g = ∑ i∈I g,pop (bin D f i) g:=by
     unfold pop
     rw [km (s:=qG (part D f (I g)) g)
       (t:=I g) (f:=f) (fun _ h=>(kc.mp (kc.mp h).1).2),Nat.cast_sum]
     apply kB rfl
     intro i hi
     congr 2
     ext p
     simp only [qG,bin,part,kc]
     grind
   rw [eq]
   exact qgw hn hH (hg _ h) f (hi _ h) (hw _ h) hd hd'
  _=2*δ*((∑ g∈G,mass P g^2) +
     P.card * ∑ g∈G, ∑ i∈D.image f,paid P H (bin D f i) g):=by
   rw [←mul_sum,sum_add_distrib,←mul_sum]
  _≤2*δ*(16*C*P.card^3*L P.card+P.card*(16*C*L P.card*P.card^2)):=by gcongr
  _=_:=by unfold scale; ring
def marked (A:Finset qd) (f:qc→ι) (g:qb):=
 (A.filter fun z=>ofPair z=g).image (fun z=>f (left z))
set_option maxHeartbeats 1800000 in
lemma qby (hC:qq C) (hc:0≤ C) (hn:0 < P.card) (hH:2≤ H)
  (ha:A⊆all P) (hg : ∀ z∈A,qz P H (ofPair z)) (he:D⊆P ×ˢ P)
  (hl : ∀ z∈A,left z∈D) (f:qc→ι)
  (hw : ∀ g∈A.image ofPair, ∑ i∈marked A f g,weight P H (bin D f i)≤δ^2*P.card)
  (hd:0≤δ) (hd':δ≤1):(A.card:ℝ)≤32*δ*scale P C:=by
 let G:=A.image ofPair
 have hG (g) (h:g∈G):qz P H g:=by
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  exact hg z hz
 have hi (g) (_:g∈G):marked A f g⊆D.image f:=by
  intro i h
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  exact kf _ (hl z (kc.mp hz).1)
 have h₀:=qdj hC hc hn hH hG he f (marked A f) hi hw (sq_nonneg _) (by nlinarith)
 have hs:=hC.second hc (fun _ h=>(hG _ h).1)
  (fun _ h=>(hH.trans (vm hH (hG _ h)).1).trans (hG _ h).2.1)
 have hm:=qaS (G:=G) ha (fun _ h=>kf _ h)
  (fun g=>part D f (marked A f g)) (fun _=>P ×ˢ P)
  (fun z hz=>kc.mpr ⟨hl z hz,kg.mpr ⟨z,kc.mpr ⟨hz,rfl⟩,rfl⟩⟩)
  (fun _ h=>(qr.mp (vd (ha h))).1)
 simp_rw [vc] at hm
 have hs':=qw P hc
 apply (pow_le_pow_iff_left₀ (ke _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (kr (by positivity) hm 2).trans
 apply (sum_mul_sq_le_sq_mul_sq G _ _).trans
 exact (kJ h₀ hs (kE fun _ _=>sq_nonneg _) (by positivity)).trans_eq
  (by unfold scale; ring)
lemma jZ {X:Type*} {U:Finset X} {f:X→ι}
  (I:Finset α) {u:α→ι} (hi:Set.InjOn u I) :
  ∑ i∈I,freq U f (u i)≤ U.card:=by
 rw [←sum_image hi]
 unfold freq
 rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
 exact ki.mpr (card_filter_le ..)
lemma qhq (P:Finset ℂ) (hH:2≤ H) {f:qc→α} {I:Finset α}
  (h₀ : ∑ i∈I, √(freq D f i)≤δ^2*P.card)
  (h₁:2*(I.card:ℝ)≤δ^2*H) :
  ∑ i∈I,weight P H (bin D f i)≤(2*δ)^2*P.card:=by
 have hp:0 < H:=by linarith
 have h₂:(I.card:ℝ)*(2*(P.card/H))≤δ^2*P.card:=by
  rw [←mul_div_assoc,←mul_div_assoc,kL hp]
  linarith only [kb h₁ (ke (α:=ℝ) P.card)]
 unfold weight
 rw [sum_add_distrib,sum_const,kv]
 change (∑ i∈I, √(freq D f i))+_≤_
 linarith only [h₀,h₂,show 0≤δ^2*P.card by positivity]
def aligned (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ):=
 ∀ z∈A, ∀ t∈A,ofPair z=ofPair t→(X z.1.1=X t.1.1 ↔ Y z.2.1=Y t.2.1)
variable {X:ℂ→ι} {Y:ℂ→κ}
lemma aligned.mono (h:aligned A X Y) {A':Finset qd} (ha:A'⊆A) :
  aligned A' X Y:=fun _ hx _ hy=>h _ (ha hx) _ (ha hy)
def joint (X:ℂ→ι) (Y:ℂ→κ) (k:qc→α) (p:qc):=
 ((X p.1,Y p.2),k p)
lemma qX {f:qc→α} {i:α} :
  i∈marked A f g ↔ ∃ z∈A,ofPair z=g∧f (left z)=i:=by
 simp [marked,and_assoc]
lemma aligned.qaq (h:aligned A X Y) (k:qc→α)
  (hk : ∀ z∈A, ∀ t∈A,ofPair z=ofPair t→ X z.1.1=X t.1.1→ k (left z)=k (left t))
  (g:qb) :
  let I:=marked A (joint X Y k) g
  Set.InjOn (fun i=>i.1.1) (I:Set ((ι × κ) × α)) ∧
  Set.InjOn (fun i=>i.1.2) (I:Set ((ι × κ) × α)):=by
 dsimp only
 constructor <;> intro i hi j hj he <;>
  obtain ⟨z,hz,rfl,rfl⟩:=qX.mp hi <;>
  obtain ⟨t,ht,ht',rfl⟩:=qX.mp hj
 ·exact Prod.ext (Prod.ext he ((h _ hz _ ht ht'.symm).mp he)) (hk _ hz _ ht ht'.symm he)
 ·have hh:=(h _ hz _ ht ht'.symm).mpr he
  exact Prod.ext (Prod.ext hh he) (hk _ hz _ ht ht'.symm hh)
structure qi (P:Finset ℂ) (C H:ℝ):Prop where
 sparse:qq C
 pos:0≤ C
 nonempty:0 < P.card
 size:2≤ H
structure Good (P:Finset ℂ) (H:ℝ) (A:Finset qd):Prop where
 all:A⊆qb.all P
 mid : ∀ z∈A,qz P H (ofPair z)
lemma Good.mono (h:Good P H A) {A':Finset qd} (ha:A'⊆A):Good P H A':=
 ⟨ha.trans h.all,fun _ hz=>h.mid _ (ha hz)⟩
lemma Good.jP (h:Good P H A) (g:qb) (hg:g∈A.image ofPair) :
  qz P H g:=by
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact h.mid _ hz
lemma qhr (r:qi P C H) {f:qc→α} {I:Finset α}
  (h₀ : ∑ i∈I, √(freq D f i)≤δ*P.card)
  (h₁:2*(I.card:ℝ)≤δ*H) :
  ∑ i∈I,weight P H (bin D f i)≤(2*δ)*P.card:=by
 have hp:0 < H:=by linarith [r.size]
 have h₂:(I.card:ℝ)*(2*(P.card/H))≤δ*P.card:=by
  rw [←mul_div_assoc,←mul_div_assoc,kL hp]
  linarith only [kb h₁ (ke (α:=ℝ) P.card)]
 unfold weight
 rw [sum_add_distrib,sum_const,kv]
 change (∑ i∈I, √(freq D f i))+_≤_
 linarith only [h₀,h₂]
lemma qbw {X:ℂ→ι} {Y:ℂ→κ} {k:qc→α}
  (i:(ι × κ) × α) :
  freq (U ×ˢ V) (joint X Y k) i≤ freq U X i.1.1*freq V Y i.1.2:=by
 unfold freq
 rw [←Nat.cast_mul,←card_product]
 apply ki.mpr (kk _)
 intro p hp
 obtain ⟨h₀,h₁⟩:=kc.mp hp
 have h₂:=kn.mp h₀
 subst i
 exact kn.mpr ⟨kc.mpr ⟨h₂.1,rfl⟩,kc.mpr ⟨h₂.2,rfl⟩⟩
lemma qfI {X:ℂ→ι} {Y:ℂ→κ} {k:qc→α}
  {I:Finset ((ι × κ) × α)}
  (hu:U⊆P) (hv:V⊆P)
  (hi:Set.InjOn (fun i=>i.1.1) (↑I:Set ((ι × κ) × α)))
  (hj:Set.InjOn (fun i=>i.1.2) (↑I:Set ((ι × κ) × α)))
  (he:(I.card:ℝ)*B≤δ^2*P.card)
  (hx : ∀ i∈I,freq U X i.1.1≤ B) (hd:0≤δ) :
  ∑ i∈I, √(freq (U ×ˢ V) (joint X Y k) i)≤δ*P.card:=by
 have hs:=qew (T:=I) (x:=fun i=>freq U X i.1.1)
  (y:=fun i=>freq V Y i.1.2) (fun _=>qs ..) (fun _=>qs ..)
  ((kq hx).trans ((show ∑ _∈I,B=(I.card:ℝ)*B by simp).le.trans he))
  ((jZ I hj).trans (ki.mpr (kk hv)))
 rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,kp,Real.mul_self_sqrt (ke _)] at hs
 exact kj (kq fun _ _=>Real.sqrt_le_sqrt (qbw _)) hs
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {C H s δ:ℝ} {z:qd} {A:Finset qd} {g:qb} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {X:ℂ→ι} {Y:ℂ→κ}
abbrev table (X:ℂ→ι) (Y:ℂ→κ):=joint X Y (fun _=>())
lemma aligned.qaZ (h:aligned A X Y) (g:qb) :
  let I:=marked A (table X Y) g
  Set.InjOn (fun i=>i.1.1) (I:Set ((ι × κ) × Unit)) ∧
  Set.InjOn (fun i=>i.1.2) (I:Set ((ι × κ) × Unit)):=
 h.qaq _ (by intros; rfl) g
structure Sides (P U V:Finset ℂ) (A:Finset qd):Prop where
 src:U⊆P
 tgt:V⊆P
 inside : ∀ z∈A,z.1.1∈U∧z.2.1∈V
lemma Sides.mono (h:Sides P U V A) {A':Finset qd} (ha:A'⊆A) :
  Sides P U V A':=⟨h.src,h.tgt,fun _ hz=>h.inside _ (ha hz)⟩
lemma Sides.jk (h:Sides P U V A) (z) (hz:z∈A):left z∈U ×ˢ V:=
 kn.mpr (h.inside z hz)
lemma Sides.sub (h:Sides P U V A):U ×ˢ V⊆P ×ˢ P:=
 product_subset_product h.src h.tgt
def skew (δ x y:ℝ):Prop:=x≤δ^4*y ∨ y≤δ^4*x
lemma skew.sqrt {x y:ℝ} (h:skew δ x y) (hx:0≤ x) (hy:0≤ y) :
  √(x*y)≤δ^2*(x+y):=by
 rcases h with h|h
 ·apply kj (Real.sqrt_le_sqrt (kb h hy))
  rw [kp,←sq,show δ^4=(δ^2)^2 by ring,←mul_pow,
   Real.sqrt_sq (kC (sq_nonneg _) hy)]
  gcongr
  exact le_add_of_nonneg_left hx
 ·apply kj (Real.sqrt_le_sqrt (ka h hx))
  rw [kK x,kp,←sq,show δ^4=(δ^2)^2 by ring,←mul_pow,
   Real.sqrt_sq (kC (sq_nonneg _) hx)]
  gcongr
  exact le_add_of_nonneg_right hy
set_option maxHeartbeats 1800000 in
lemma qdz (r:qi P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hd:0≤δ) (hd':2*δ≤1)
  (hm : ∀ z∈A,skew δ (freq U X (X z.1.1)) (freq V Y (Y z.2.1)))
  (he : ∀ z∈A,2*(P.card/H)≤δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))) :
  (A.card:ℝ)≤64*δ*scale P C:=by
 rw [show 64*δ=32*(2*δ) by ring]
 apply qby r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.jk (table X Y)
  _ (by positivity) hd'
 intro g _
 let I:=marked A (table X Y) g
 have hs:=(jZ I (U:=U) (f:=X) (b.qaZ g).1).trans
  (ki.mpr (kk s.src))
 have ht:=(jZ I (U:=V) (f:=Y) (b.qaZ g).2).trans
  (ki.mpr (kk s.tgt))
 calc
  _ ≤ ∑ i∈I,2*δ^2*(freq U X i.1.1+freq V Y i.1.2):=by
   apply kq
   intro i hi
   obtain ⟨z,hz,-,rfl⟩:=qX.mp hi
   let j:=table X Y (left z)
   have h:=(Real.sqrt_le_sqrt (qbw (U:=U) (V:=V) (X:=X) (Y:=Y)
     (k:=fun _=>()) j)).trans ((hm z hz).sqrt (qs ..) (qs ..))
   change √(freq (U ×ˢ V) (table X Y) j)+_≤2*δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))
   rw [kp,two_mul (δ^2*_)]
   exact ko h (he _ hz)
  _≤_:=by
   rw [←mul_sum,sum_add_distrib]
   exact (ka (ko hs ht) (by positivity:0≤2*δ^2)).trans_eq
     (by ring)
end qa.Local
namespace qa.Local
open qb
variable {U V:Finset ℂ} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {k:qc→α}
structure Route (G:Finset qb) (U V:Finset ℂ) (X:ℂ→ι) (Y:ℂ→κ)
  (k:qc→α):Prop where
 equiv : ∀ g∈G, ∀ x∈U,g.act x∈V → ∀ y∈U,g.act y∈V →
  (X x=X y ↔ Y (g.act x)=Y (g.act y))
 fixed : ∀ g∈G, ∀ x∈U,g.act x∈V → ∀ y∈U,g.act y∈V →
  X x=X y→ k (x,g.act x)=k (y,g.act y)
def used (U V:Finset ℂ) (f:qc→α) (g:qb):=
 (qG (U ×ˢ V) g).image f
lemma qbL {f:qc→α} {i:α} :
  i∈used U V f g ↔ ∃ x∈U,g.act x∈V∧f (x,g.act x)=i:=by
 constructor
 ·intro h
  obtain ⟨⟨x,y⟩,hx,rfl⟩:=kg.mp h
  obtain ⟨h₁,h₂⟩:=qr.mp hx
  dsimp at h₂
  subst y
  exact ⟨x,(kn.mp h₁).1,(kn.mp h₁).2,rfl⟩
 ·rintro ⟨x,hx,hy,rfl⟩
  exact kg.mpr ⟨_,qr.mpr ⟨kn.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩
lemma Route.qaq (b:Route G U V X Y k) (hg:g∈G) :
  let I:=used U V (joint X Y k) g
  Set.InjOn (fun i=>i.1.1) (I:Set ((ι × κ) × α)) ∧
  Set.InjOn (fun i=>i.1.2) (I:Set ((ι × κ) × α)):=by
 dsimp only
 constructor <;> intro i hi j hj he <;>
  obtain ⟨x,hx,hx',rfl⟩:=qbL.mp hi <;> obtain ⟨y,hy,hy',rfl⟩:=qbL.mp hj
 ·exact Prod.ext (Prod.ext he ((b.equiv _ hg _ hx hx' _ hy hy').mp he))
   (b.fixed _ hg _ hx hx' _ hy hy' he)
 ·have hh:=(b.equiv _ hg _ hx hx' _ hy hy').mpr he
  exact Prod.ext (Prod.ext hh he) (b.fixed _ hg _ hx hx' _ hy hy' hh)
lemma Route.rows (b:Route G U V X Y k) (hg:g∈G) :
  (used U V (joint X Y k) g).card≤(U.image X).card:=by
 rw [←card_image_iff.mpr (b.qaq hg).1]
 apply kk
 intro i hi
 obtain ⟨j,hj,rfl⟩:=kg.mp hi
 obtain ⟨x,hx,-,rfl⟩:=qbL.mp hj
 exact kf _ hx
end qa.Local
namespace qa.Local
open qb
variable {P:Finset ℂ} {C H T R δ:ℝ} {z:qd} {D E:Finset qc} {A:Finset qd} {G:Finset qb} {g:qb}
structure js (P:Finset ℂ) (C:ℝ) (A:Finset qd)
  (f:qd→ qc) (δ:ℝ):Prop where
 pay : ∃ D:Finset qc,(∀ z∈A,f z∈D) ∧
  ∑ g∈A.image ofPair,pop D g^2≤128*δ*scale P C
variable {f:qd→ qc}
lemma Good.qcV (r:qi P C H) (a:Good P H A)
  (h : ∀ z∈A,f z∈P ×ˢ P):js P C A f 1:=by
 refine ⟨_,h,?_⟩
 simp_rw [vc]
 have hs:=r.sparse.second r.pos (fun _ h=>(a.jP _ h).1)
  (fun _ h=>(r.size.trans (vm r.size (a.jP _ h)).1).trans (a.jP _ h).2.1)
 have hp:=qw P r.pos
 unfold scale at *
 linarith only [hs,hp]
lemma qcN (r:qi P C H) (a:Good P H A)
  (h:js P C A left R) (h':js P C A right T)
  (hr:0≤ R) (hd:0≤δ) (hδ:R*T≤δ^2) :
  (A.card:ℝ)≤128*δ*scale P C:=by
 obtain ⟨E,he,hs⟩:=h.pay
 obtain ⟨F,hf,ht⟩:=h'.pay
 have hb:=qw P r.pos
 have hm:=qaS (G:=A.image ofPair) a.all (fun _ h=>kf _ h)
  (fun _=>E) (fun _=>F) he hf
 apply (pow_le_pow_iff_left₀ (ke _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (kr (by positivity) hm 2).trans
 apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
 exact (kJ hs ht (kE fun _ _=>sq_nonneg _) (by positivity)).trans
  (by linarith only [kb hδ (sq_nonneg (scale P C))])
lemma qcM (r:qi P C H) (a:Good P H A)
  (h:js P C A left (δ^2)) (hd:0≤δ) :
  (A.card:ℝ)≤128*δ*scale P C:=
 qcN r a h (a.qcV r (fun _ hz=>(qr.mp (vd (a.all hz))).1))
  (sq_nonneg _) hd (by rw [mul_one])
lemma qfl (r:qi P C H) (a:Good P H A)
  (h:js P C A left δ) (h':js P C A right δ) (hd:0≤δ) :
  (A.card:ℝ)≤128*δ*scale P C:=
 qcN r a h h' hd hd (by rw [sq])
end qa.Local
namespace qa.Local
open qb
variable {P:Finset ℂ} {C H B s:ℝ} {D E:Finset qc} {G:Finset qb} {g:qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {f:qc→ι} {I:Finset ι}
lemma qeU (hi:I⊆D.image f) (g:qb) :
  ∑ i∈I,pop (bin D f i) g≤ pop D g:=by
 refine kj (ks hi (fun _ _ _=>qbF _ g)) ?_
 unfold pop
 rw [km (s:=qG D g) (t:=D.image f)
  (f:=f) (fun _ h=>kf f (kc.mp h).1),Nat.cast_sum]
 exact kq fun _ _=>ki.mpr (kk
  (fun _ h=>by simpa [qG,bin,and_assoc,and_left_comm,and_comm] using h))
lemma qgT (r:qi P C H) (hb:1≤ B*H)
  (he : √(E.card)≤ B*P.card) (g:qb) :
  pop E g^2≤3*B*P.card*paid P H E g+H*pop E g:=by
 have hp:0 < H:=by linarith [r.size]
 have hn:=qbF E g
 have hh:(P.card:ℝ)/H≤ B*P.card:=by
  rw [kL hp]
  linarith only [ka hb (ke (α:=ℝ) P.card)]
 unfold paid
 split
 ·apply le_add_of_le_of_nonneg _ (by positivity)
  have h:weight P H E≤3*B*P.card:=by unfold weight; linarith
  nth_rw 1 [←mul_div_cancel₀ (pop E g^2) (vf r.nonempty hp E).ne']
  exact kb h (kN (sq_nonneg _) (vf r.nonempty hp E).le)
 ·rw [mul_zero,zero_add,sq]
  exact kb (by linarith) hn
def jj (D:Finset qc) (f:qc→ι) (I:Finset ι) (g:qb):=
 ∑ i∈I,pop (bin D f i) g^2
lemma vC (D:Finset qc) (f:qc→ι) (I:Finset ι) (g:qb) :
  0≤ jj D f I g:=kE fun _ _=>sq_nonneg _
lemma qgS (r:qi P C H) (hb:1≤ B*H)
  (hd:D⊆P ×ˢ P) (hi:I⊆D.image f)
  (he : ∀ i∈I, √(freq D f i)≤ B*P.card) (hg:qz P H g) :
  jj D f I g≤3*B*(P.card*(∑ i∈D.image f,paid P H (bin D f i) g)+mass P g^2):=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0≤ B:=nonneg_of_mul_nonneg_left (by linarith:0≤ B*H) hp
 have hm:H≤ B*mass P g:=by
  linarith only [kb hb hp.le,ka hg.2.1 hB]
 have hl:=(qeU hi g).trans ((qdn hd g).trans_eq (vc ..))
 unfold jj
 refine kj (kq fun i h=>qgT (E:=bin D f i) r hb (he _ h) g) ?_
 rw [sum_add_distrib,←mul_sum,←mul_sum,mul_add,←kp]
 apply ko
 ·exact ka (ks hi
   (fun _ _ _=>qdi r.nonempty hp _ _)) (by positivity)
 ·have ht:=(ka hl hp.le).trans
   (kb hm (by unfold mass; positivity))
  linarith only [ht,kC hB (sq_nonneg (mass P g))]
lemma qdB (r:qi P C H) (hb:1≤ B*H)
  (hd:D⊆P ×ˢ P) (I:qb→ Finset ι)
  (hG : ∀ g∈G,qz P H g) (hi : ∀ g∈G,I g⊆D.image f)
  (he : ∀ g∈G, ∀ i∈I g, √(freq D f i)≤ B*P.card) :
  ∑ g∈G,jj D f (I g) g≤96*B*scale P C:=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0≤ B:=nonneg_of_mul_nonneg_left (by linarith:0≤ B*H) hp
 have hs:=r.sparse.second r.pos (fun _ h=>(hG _ h).1)
  (fun _ h=>(r.size.trans (vm r.size (hG _ h)).1).trans (hG _ h).2.1)
 have ht:=qdl r.sparse r.pos r.nonempty r.size hG hd f
 refine (kq fun g h=>qgS r hb hd (hi _ h) (he _ h) (hG _ h)).trans ?_
 rw [←mul_sum,sum_add_distrib,←mul_sum]
 exact (ka (ko (ka ht
  (ke P.card)) hs) (by positivity:0≤3*B)).trans_eq (by unfold scale; ring)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B R s δ:ℝ} {n:ℕ} {z:qd} {D E:Finset qc} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
def groupAt (A:Finset qd) (g:qb):=A.filter fun z=>ofPair z=g
def patterns (A:Finset qd) (g:qb) (f:qc→ι) (k:qc→κ):=
 (groupAt A g).image fun z=>(f (left z),k (right z))
variable {f:qc→ι} {k:qc→κ}
set_option maxHeartbeats 1800000 in
lemma qgu (a:A⊆qb.all P)
  (hl : ∀ z∈A,left z∈D) (hr : ∀ z∈A,right z∈E) (g:qb) :
  ((groupAt A g).card:ℝ)^2≤(patterns A g f k).card *
  (jj D f (marked A f g) g *
   jj E k ((groupAt A g).image fun z=>k (right z)) g):=by
 let I:=marked A f g
 let J:=(groupAt A g).image fun z=>k (right z)
 let F:=fun z=>(f (left z),k (right z))
 let M:=patterns A g f k
 have h₀:M⊆I ×ˢ J:=by
  intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  exact kn.mpr ⟨kf (fun z=>f (left z)) hz,kf _ hz⟩
 have h₁:((groupAt A g).card:ℝ) ≤
   ∑ i∈M,pop (bin D f i.1) g*pop (bin E k i.2) g:=by
  rw [km (s:=groupAt A g) (t:=M) (f:=F)
   (fun _ h=>kf F h),Nat.cast_sum]
  apply kq
  intro i hi
  unfold pop
  rw [←Nat.cast_mul,←card_product]
  apply ki.mpr
  apply card_le_card_of_injOn (fun z=>(left z,right z))
  ·intro z hz
   obtain ⟨hz₀,hz₁⟩:=kc.mp hz
   obtain ⟨hz₂,rfl⟩:=kc.mp hz₀
   subst i
   exact kn.mpr
     ⟨qr.mpr ⟨kc.mpr ⟨hl _ hz₂,rfl⟩,(qr.mp (jk (a hz₂))).2⟩,
      qr.mpr ⟨kc.mpr ⟨hr _ hz₂,rfl⟩,(qr.mp (vd (a hz₂))).2⟩⟩
  ·intro z _ w _ he
   simp only [left,right,Prod.mk.injEq] at he
   exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)
 have h₂:=sum_sq_le_sum_mul_sum_of_sq_le_mul M
  (r:=fun i=>pop (bin D f i.1) g*pop (bin E k i.2) g)
  (f:=fun _=>(1:ℝ)) (g:=fun i=>pop (bin D f i.1) g^2*pop (bin E k i.2) g^2)
  (fun _ _=>zero_le_one) (fun _ _=>by positivity) (fun _ _=>by rw [one_mul,mul_pow])
 rw [sum_const,kv,mul_one] at h₂
 refine ((kr (by positivity) h₁ 2).trans h₂).trans ?_
 apply ka _ (ke _)
 unfold jj
 rw [sum_mul_sum,←sum_product']
 exact ks h₀ (fun _ _ _=>by positivity)
set_option maxHeartbeats 1800000 in
lemma qgv (r:qi P C H) (a:Good P H A)
  (hb:1≤ B*H) (hd:0≤δ)
  (hs:D⊆P ×ˢ P) (ht:E⊆P ×ˢ P)
  (hl : ∀ z∈A,left z∈D) (hr : ∀ z∈A,right z∈E)
  (he : ∀ z∈A, √(freq D f (f (left z)))≤ B*P.card)
  (he' : ∀ z∈A, √(freq E k (k (right z)))≤ B*P.card)
  (hm : ∀ g∈A.image ofPair,((patterns A g f k).card:ℝ)*B^2≤δ^2) :
  (A.card:ℝ)≤96*δ*scale P C:=by
 have hp:0 < H:=by linarith [r.size]
 have hB:0 < B:=pos_of_mul_pos_left (by linarith:0 < B*H) hp.le
 let G:=A.image ofPair
 let I:=marked A f
 let J:=fun g=>(groupAt A g).image fun z=>k (right z)
 let X:=fun g=>jj D f (I g) g
 let Y:=fun g=>jj E k (J g) g
 have h₀ : ∑ g∈G,X g≤96*B*scale P C:=by
  apply qdB r hb hs I a.jP
  ·intro g _ i hi
   obtain ⟨z,hz,-,rfl⟩:=qX.mp hi
   exact kf _ (hl z hz)
  ·intro g _ i hi
   obtain ⟨z,hz,-,rfl⟩:=qX.mp hi
   exact he z hz
 have h₁ : ∑ g∈G,Y g≤96*B*scale P C:=by
  apply qdB r hb ht J a.jP
  ·intro g _ i hi
   obtain ⟨z,hz,rfl⟩:=kg.mp hi
   exact kf _ (hr z (kc.mp hz).1)
  ·intro g _ i hi
   obtain ⟨z,hz,rfl⟩:=kg.mp hi
   exact he' z (kc.mp hz).1
 have hn:=qw P r.pos
 have h₂:(A.card:ℝ)^2≤(∑ g∈G,δ^2/B^2*X g) * ∑ g∈G,Y g:=by
  rw [km (s:=A) (f:=ofPair) (t:=G)
   (fun _ h=>kf _ h),Nat.cast_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
   (fun _ _=>kC (by positivity) (vC ..)) (fun _ _=>vC ..)
  intro g hg
  rw [kp]
  exact (qgu (f:=f) (k:=k) a.all hl hr g).trans (kb
   ((kM (by positivity:0 < B^2)).mpr (hm _ hg))
   (kC (vC ..) (vC ..)))
 rw [←mul_sum] at h₂
 apply (pow_le_pow_iff_left₀ (ke _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply h₂.trans
 exact (kJ (ka h₀ (by positivity)) h₁
  (kE fun _ _=>vC ..) (by positivity)).trans_eq (by field_simp)
lemma Good.back (h:Good P H A):Good P H (A.image qP):=by
 constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩:=kg.mp hz
 ·exact qca (h.all ht)
 ·rw [jh (h.all ht)]
  exact h.mid _ ht
lemma Good.sides (h:Good P H A):Sides P P P A:=
 ⟨Subset.rfl,Subset.rfl,fun _ hz=>kn.mp (qr.mp (jk (h.all hz))).1⟩
def vE (Z a b:ℝ):=a≤ Z^4*b∧b≤ Z^4*a
lemma qdA {x y:ℝ} (h : ¬vE Z x y) (hz:0 < Z) :
  skew Z⁻¹ x y:=by
 unfold skew
 rw [inv_pow]
 by_cases h₀:x≤ Z^4*y
 ·exact Or.inl ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge fun h₁=>h ⟨h₀,h₁⟩))
 ·exact Or.inr ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge h₀))
lemma jG {x y m:ℝ} (r:qi P C H) (hz:0 < Z)
  (he:2*P.card*Z^2≤ H*m) (hm:m≤ x+y) :
  2*(P.card/H)≤(Z⁻¹)^2*(x+y):=by
 have hp:0 < H:=by linarith [r.size]
 rw [inv_pow,le_inv_mul_iff₀ (by positivity),←mul_div_assoc,←mul_div_assoc,kL hp]
 linarith only [he,ka hm hp.le]
variable {X:ℂ→ι} {Y:ℂ→κ}
def fit (U V:Finset ℂ) (X:ℂ→ι) (Y:ℂ→κ) (Z:ℝ) (z:qd):=
 vE Z (freq U X (X z.1.1)) (freq V Y (Y z.2.1))
lemma qcU (r:qi P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y) (hz:2≤ Z)
  (hm : ∀ z∈A,2*P.card*Z^2≤ H*freq U X (X z.1.1))
  (he : ∀ z∈A, ¬fit U V X Y Z z) :
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hp:0 < Z:=by linarith
 exact qdz r a s b (by positivity) (qbY hz)
  (fun _ h=>qdA (he _ h) hp)
  (fun _ h=>jG r hp (hm _ h) (le_add_of_nonneg_right (qs ..)))
lemma qcu (r:qi P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y) (hz:2≤ Z)
  (hm : ∀ z∈A,2*P.card*Z^2≤ H*freq U X (X z.1.1)) :
  ∃ D⊆A,(∀ z∈D,fit U V X Y Z z)∧(A.card:ℝ)≤ D.card+64*Z⁻¹*scale P C:=
 retain _ fun _ h=>qcU r (a.mono h) (s.mono h) (b.mono h) hz (fun _ t=>hm _ (h t))
structure Range (P:Finset ℂ) (H R Z:ℝ):Prop where
 base:2≤ Z
 pos:0 < R
 size:2*R*Z^3≤ H
 card:0 < P.card
def balanced (R Z n a:ℝ):Prop:=n≤ a*(R*Z)∧R*a≤ n*Z
variable {X:ℂ→ι} {Y:ℂ→κ}
lemma Range.zpos (h:Range P H R Z):0 < Z:=by linarith [h.base]
lemma Range.alloc (h:Range P H R Z) {x:ℝ} (hx:balanced R Z P.card x) :
  2*P.card*Z^2≤ H*x:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hx':0≤ x:=nonneg_of_mul_nonneg_left ((ke _).trans hx.1) (by positivity)
 linarith only [kb hx.1 (sq_nonneg Z),
  kb h.size hx']
lemma Range.transfer (h:Range P H R Z) {x y:ℝ} (hx:balanced R Z P.card x)
  (he:vE Z x y):balanced R (Z^5) P.card y:=by
 have hr:=h.pos
 have hz:=h.zpos
 constructor
 · linarith only [hx.1,kb he.1 (by positivity:0≤ R*Z)]
 · linarith only [ka he.2 hr.le,
   kb hx.2 (by positivity:0≤ Z^4)]
lemma Range.qcJ (h:Range P H R Z) (h₀:balanced R Z P.card (freq U X (X z.1.1)))
  (he:fit U V X Y Z z) :
  √(freq (U ×ˢ V) (table X Y) (table X Y (left z)))≤ Z^5/R*P.card:=by
 have hz:=h.zpos
 have hr:=h.pos
 have h₁:=h.transfer h₀ he
 have hx : ∀ {a}, R*a≤(P.card:ℝ)*Z^5→ a≤ Z^5/R*P.card:=by
  intro a ha
  rw [div_mul_eq_mul_div,kM hr]
  linarith
 apply kj (Real.sqrt_le_sqrt (qbw _))
 apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
 rw [sq]
 exact kJ (hx (h₀.2.trans (ka
  (le_self_pow₀ (by linarith [h.base]:1≤ Z) (by decide)) (ke _)))) (hx h₁.2)
  (qs ..) (by positivity)
lemma Range.bins (h:Range P H R Z):1≤ Z^5/R*H:=by
 have hr:=h.pos
 have hz:=h.zpos
 have h₂:R≤ H:=by
  linarith [ka (kF (by linarith [h.base]:1≤ Z) (n:=3)) hr.le,
   h.size]
 rw [div_mul_eq_mul_div,one_le_div hr]
 exact h₂.trans (le_mul_of_one_le_left (hr.le.trans h₂)
  (kF (by linarith [h.base]:1≤ Z)))
set_option maxHeartbeats 1800000 in
lemma Range.thin (h:Range P H R Z)
  (r:qi P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hm : ∀ z∈A,balanced R Z P.card (freq U X (X z.1.1)))
  (he : ∀ g∈A.image ofPair,((marked A (table X Y) g).card:ℝ)*Z^5≤ R) :
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hp:=h.base
 rw [show 64*Z⁻¹=32*(2*Z⁻¹) by ring]
 apply qby r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.jk (table X Y)
  _ (by positivity) (qbY hp)
 intro g hg
 obtain ⟨i,j⟩:=b.qaZ g
 have ht:=he g hg
 apply qhq P r.size
 ·refine qfI (B:=P.card*Z/R) s.src s.tgt i j ?_ ?_ (sq_nonneg Z⁻¹)
  ·rw [←pow_mul,inv_pow,←mul_div_assoc,le_inv_mul_iff₀ (by positivity),←mul_div_assoc,
     kL hr]
   norm_num
   linarith only [kb ht (ke (α:=ℝ) P.card)]
  ·intro l hl
   obtain ⟨z,hz,-,rfl⟩:=qX.mp hl
   apply (kM hr).mpr
   rw [kK]
   exact (hm _ hz).2
 ·rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  have hh:=ka (pow_le_pow_right₀
   (by linarith:1≤ Z) (show (2:ℕ)≤5 by decide))
   (ke (α:=ℝ) (marked A (table X Y) g).card)
  linarith [h.size,ka (kF
   (by linarith:1≤ Z) (n:=3)) hr.le]
lemma Range.dense (h:Range P H R Z)
  (r:qi P C H) (a:Good P H A)
  (s:Sides P U V A) (b:aligned A X Y)
  (hm : ∀ z∈A,balanced R Z P.card (freq U X (X z.1.1))) :
  ∃ D⊆A,(∀ z∈D,R≤((marked A (table X Y) (ofPair z)).card:ℝ)*Z^5) ∧
   (A.card:ℝ)≤ D.card+64*Z⁻¹*scale P C:=by
 apply retain
 intro B hb he
 apply h.thin r (a.mono hb) (s.mono hb) (b.mono hb) (fun _ hx=>hm _ (hb hx))
 intro g hg
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 have:=h.zpos
 apply kj _ (le_of_not_ge (he z hz))
 gcongr
 exact image_mono _ (filter_subset_filter _ hb)
lemma ve {β:Type*} {F:Finset β} {f:β→ι} {J:Finset ι} {N:ℝ}
  (hn:0 < N) (hF:(F.card:ℝ)≤ N) (hr:0≤ R)
  (he : ∀ i∈J,N≤ freq F f i*R) :
  (J.card:ℝ)≤ R:=by
 apply ky _ hn
 have h:=(jZ (U:=F) (f:=f) J (u:=id) (by exact Set.injOn_id _)).trans hF
 have hs:=kq he
 rw [sum_const,kv,←sum_mul] at hs
 exact hs.trans ((kb h hr).trans_eq (kK _ _))
variable {X:ℂ→ι} {Y:ℂ→κ}
def vB (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ):=
 A.image (fun z=>table X Y (left z))
lemma marked.vB (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ) (g:qb) :
  marked A (table X Y) g⊆Local.vB A X Y:=image_mono _ (kh ..)
lemma Range.support (h:Range P H R Z) (s:Sides P U V A)
  (hm : ∀ z∈A,balanced R Z P.card (freq U X (X z.1.1)))
  (he : ∀ z∈A,fit U V X Y Z z) :
  ((vB A X Y).card:ℝ)≤(R*Z)*(R*Z^5):=by
 let I:=A.image (fun z=>X z.1.1)
 let J:=A.image (fun z=>Y z.2.1)
 have hr:=h.pos
 have hz:=h.zpos
 have hI:(I.card:ℝ)≤ R*Z:=by
  apply ve (f:=X) (kw.mpr h.card)
   (ki.mpr (kk s.src)) (by positivity)
  intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  exact (hm _ hz).1
 have hJ:(J.card:ℝ)≤ R*Z^5:=by
  apply ve (f:=Y) (kw.mpr h.card)
   (ki.mpr (kk s.tgt)) (by positivity)
  intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  exact (h.transfer (hm _ hz) (he _ hz)).1
 have hv:vB A X Y⊆(I ×ˢ J) ×ˢ {()}:=by
  intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  exact kn.mpr ⟨kn.mpr ⟨kf _ hz,kf _ hz⟩,
   mem_singleton_self _⟩
 apply (ki.mpr (kk hv)).trans
 rw [card_product,card_product,card_singleton,mul_one,Nat.cast_mul]
 gcongr
def assigns (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ)
  (t:qd→α):Prop:=
 ∀ z∈A, ∀ w∈A,ofPair z=ofPair w →
  ∀ a∈A,ofPair (opposite a)=ofPair (opposite z) →
  ∀ b∈A,ofPair (opposite b)=ofPair (opposite w) →
  X a.1.1=X b.1.1→ Y a.2.2=Y b.2.2→ t z=t w
set_option maxHeartbeats 1800000 in
lemma Range.keys (h:Range P H R Z)
  {F D:Finset qd} {t:qd→α}
  (s:Sides P U V D) (d:D⊆A.image opposite)
  (hm : ∀ z∈D,balanced R Z P.card (freq U X (X z.1.1)))
  (he : ∀ z∈D,fit U V X Y Z z)
  (ht:assigns A X Y t) (hf:F⊆A)
  (hg : ∀ z∈F, ∀ w∈F,ofPair z=ofPair w)
  (hh : ∀ z∈F,R≤((marked D (table X Y) (ofPair (opposite z))).card:ℝ)*Z^5) :
  ((F.image t).card:ℝ)≤ R*Z^11:=by
 have hr:=h.pos
 have hz:=h.zpos
 have hp:((F.image t).card:ℝ)*(R/Z^5)≤(R*Z)*(R*Z^5):=by
  apply kj _ (h.support s hm he)
  apply qiB (keys:=fun z=>marked D (table X Y) (ofPair (opposite z)))
   (fun _ _=>marked.vB ..) (fun _ hx=>(kL (by positivity)).mpr (hh _ hx))
  intro z h₀ w h₁ i hi hj
  obtain ⟨a,ha,h₂,rfl⟩:=qX.mp hi
  obtain ⟨b,hb,h₃,h₄⟩:=qX.mp hj
  obtain ⟨a',ha',rfl⟩:=kg.mp (d ha)
  obtain ⟨b',hb',rfl⟩:=kg.mp (d hb)
  exact ht _ (hf h₀) _ (hf h₁) (hg _ h₀ _ h₁) _ ha' h₂ _ hb' h₃
   (congrArg (fun i=>i.1.1) h₄.symm) (congrArg (fun i=>i.1.2) h₄.symm)
 rw [←mul_div_assoc,kL (by positivity)] at hp
 exact ky (by linarith only [hp]) hr
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T R s:ℝ} {z:qd} {D E:Finset qc} {A:Finset qd} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ}
structure Both (P:Finset ℂ) (H:ℝ) (A:Finset qd):Prop where
 direct:Good P H A
 other:Good P H (A.image opposite)
lemma Both.mono (b:Both P H A) {F} (hf:F⊆A):Both P H F:=
 ⟨b.direct.mono hf,b.other.mono (image_mono _ hf)⟩
lemma Both.flip (b:Both P H A):Good P H (A.image Cells.flip):=by
 rw [show A.image Cells.flip=(A.image opposite).image qP by rw [image_image]; rfl]
 exact b.other.back
structure Link (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ):Prop where
 direct:aligned A X Y
 back:aligned (A.image qP) X Y
 other:aligned (A.image opposite) X Y
 flip:aligned (A.image Cells.flip) X Y
lemma Link.inj (b:Link A X Y) (ha:A⊆qb.all P)
  {F:Finset qd} (hf:F⊆A)
  (hg : ∀ z∈F, ∀ w∈F,ofPair z=ofPair w) :
  (F.image (fun z=>(table X Y (left z),table X Y (right z)))).card ≤
   (F.image (fun z=>(X z.1.1,X z.1.2))).card:=by
 apply card_le_card_of_injOn (fun i=>(i.1.1.1,i.2.1.1))
 ·intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  exact kf _ hz
 ·intro i hi j hj he
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  obtain ⟨w,hw,rfl⟩:=kg.mp hj
  change (X z.1.1,X z.1.2)=(X w.1.1,X w.1.2) at he
  obtain ⟨ex,ey⟩:=Prod.mk.inj he
  have h₀:=(b.direct _ (hf hz) _ (hf hw) (hg _ hz _ hw)).mp ex
  have h₁:=(b.back _ (kf _ (hf hz)) _ (kf _ (hf hw))
   (by rw [jh (ha (hf hz)),jh (ha (hf hw)),hg _ hz _ hw])).mp
   ey
  exact Prod.ext (Prod.ext (Prod.ext ex h₀) rfl)
   (Prod.ext (Prod.ext ey h₁) rfl)
def rare (A:Finset qd) (X:ℂ→ι) (t:qd→α) (M:ℝ):=
 ∀ F⊆A,(∀ x∈F, ∀ y∈F,t x=t y) →
  ((F.image (fun z=>(X z.1.1,X z.1.2))).card:ℝ)≤ M
lemma Range.patterns (h:Range P H R Z) (a:Good P H A)
  {F D:Finset qd} {t:qd→α} (b:Link A X Y)
  (s:Sides P U V D) (d:D⊆A.image opposite)
  (hm : ∀ z∈D,balanced R Z P.card (freq U X (X z.1.1)))
  (he : ∀ z∈D,fit U V X Y Z z)
  (ht:assigns A X Y t) (hf:F⊆A)
  (hh : ∀ z∈F,R≤((marked D (table X Y) (ofPair (opposite z))).card:ℝ)*Z^5)
  (hw:rare A X t (R/Z^23)) (g:qb) :
  ((Local.patterns F g (table X Y) (table X Y)).card:ℝ)*(Z^5/R)^2≤(Z⁻¹)^2:=by
 have hr:=h.pos
 have hz:=h.zpos
 let J:=groupAt F g
 have hj:J⊆A:=(kh ..).trans hf
 have h₁ : ∀ z∈J, ∀ w∈J,ofPair z=ofPair w:=
  fun _ hx _ hy=>(kc.mp hx).2.trans (kc.mp hy).2.symm
 have hi:=h.keys s d hm he ht hj h₁ (fun _ hz=>hh _ (kc.mp hz).1)
 have hk:=qg.qaP (fun z=>(X z.1.1,X z.1.2)) hi (by positivity:0≤ R/Z^23)
  (fun T hT=>hw T (hT.trans hj))
 have hl:=(ki.mpr (b.inj a.all hj h₁)).trans hk
 apply kj (kb hl (sq_nonneg (Z^5/R)))
 exact le_of_eq (by field_simp)
set_option maxHeartbeats 1800000 in
lemma Range.qaV (h:Range P H R Z) (r:qi P C H)
  (a:Both P H A) (b:Link A X Y)
  (hl : ∀ z∈A,balanced R Z P.card (freq P X (X z.1.1)))
  (hr : ∀ z∈A,balanced R Z P.card (freq P X (X z.1.2)))
  {t:qd→α} (ht:assigns A X Y t) (hw:rare A X t (R/Z^23)) :
  (A.card:ℝ)≤352*Z⁻¹*scale P C:=by
 have hz:=h.zpos
 obtain ⟨D,hd,he,h₀⟩:=qcu r a.other a.other.sides b.other h.base
  (fun z hz=>by
   obtain ⟨w,hw,rfl⟩:=kg.mp hz
   exact h.alloc (hl w hw))
 have hm : ∀ z∈D,balanced R Z P.card (freq P X (X z.1.1)):=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=kg.mp (hd hz)
  exact hl w hw
 obtain ⟨J,hj,hh,h₁⟩:=h.dense r (a.other.mono hd) (a.other.sides.mono hd) (b.other.mono hd) hm
 obtain ⟨T,hT,ht',h₂⟩:=qiK vK (hj.trans hd) (h₀.trans ((ko h₁ le_rfl).trans_eq (add_assoc ..)))
 obtain ⟨E,hE,h₃,h₄⟩:=qcu r (a.direct.mono hT) (a.direct.sides.mono hT)
  (b.direct.mono hT) h.base (fun _ hx=>h.alloc (hl _ (hT hx)))
 have ha:=a.direct.mono (hE.trans hT)
 obtain ⟨F,hF,h₅,h₆⟩:=qaX (F:=E) qbZ (fit P P X Y Z)
  (d:=64*Z⁻¹*scale P C) fun _ hs =>
   qcU r (ha.back.mono hs) (ha.back.sides.mono hs)
     (b.back.mono (hs.trans (image_mono _ (hE.trans hT)))) h.base (by
       intro z hz
       obtain ⟨w,hw,rfl⟩:=kg.mp (hs hz)
       exact h.alloc (hr _ (hT (hE hw))))
 have hf:=hF.trans (hE.trans hT)
 have h₇:(F.card:ℝ)≤96*Z⁻¹*scale P C:=by
  have h₈:=(ha.mono hF).sides
  apply qgv (f:=table X Y) (k:=table X Y) r (ha.mono hF) h.bins (by positivity)
   h₈.sub h₈.sub h₈.jk (fun _ hx =>
     (qr.mp (vd (a.direct.all (hf hx)))).1)
  ·exact fun _ hx=>h.qcJ (hl _ (hf hx)) (h₃ _ (hF hx))
  ·exact fun z hx=>h.qcJ (z:=qP z) (hr _ (hf hx)) (h₅ _ hx)
  ·exact fun g _=>h.patterns a.direct b (a.other.sides.mono hd) hd hm he ht hf
     (fun _ hx=>hh _ (ht' _ (hE (hF hx)))) hw g
 linarith only [h₂,h₄,h₆,h₇]
end qa.Local
namespace qa.Local
open qb
variable {P:Finset ℂ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {X Y:ℂ→ι}
structure ja (A:Finset qd) (X Y:ℂ→ι) where
 linear:qb→ι ≃+ ι
 shift:qb→ι
 first : ∀ z∈A,Y z.2.1=linear (ofPair z) (X z.1.1)+shift (ofPair z)
 last : ∀ z∈A,Y z.2.2=linear (ofPair z) (X z.1.2)+shift (ofPair z)
 across : ∀ z∈A,Y z.2.2 = -linear (ofPair z) (X z.1.1)+shift (ofPair (opposite z))
 cross : ∀ z∈A,Y z.2.1 = -linear (ofPair z) (X z.1.2)+shift (ofPair (opposite z))
 same : ∀ z∈A, ∀ w∈A,ofPair (opposite z)=ofPair (opposite w) →
  linear (ofPair z)=linear (ofPair w)
lemma ja.link (a:ja A X Y) (h:A⊆qb.all P):Link A X Y:=by
 constructor
 ·intro z hz w hw he
  rw [a.first _ hz,a.first _ hw,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=kg.mp hz
  obtain ⟨y,hy,rfl⟩:=kg.mp hw
  rw [jh (h hx),jh (h hy)] at he
  change X x.1.2=X y.1.2 ↔ Y x.2.2=Y y.2.2
  rw [a.last _ hx,a.last _ hy,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=kg.mp hz
  obtain ⟨y,hy,rfl⟩:=kg.mp hw
  change X x.1.1=X y.1.1 ↔ Y x.2.2=Y y.2.2
  rw [a.across _ hx,a.across _ hy,a.same _ hx _ hy he,he,add_left_inj,
   neg_inj,EmbeddingLike.apply_eq_iff_eq]
 ·intro z hz w hw he
  obtain ⟨x,hx,rfl⟩:=kg.mp hz
  obtain ⟨y,hy,rfl⟩:=kg.mp hw
  rw [Cells.flip,Cells.flip,jh (qY (h hx)),
   jh (qY (h hy))] at he
  change X x.1.2=X y.1.2 ↔ Y x.2.1=Y y.2.1
  rw [a.cross _ hx,a.cross _ hy,a.same _ hx _ hy he,he,add_left_inj,
   neg_inj,EmbeddingLike.apply_eq_iff_eq]
def sumLabel (X:ℂ→ι) (z:qd):=X z.1.1+X z.1.2
lemma ja.sum (a:ja A X Y) (hz:z∈A) :
  a.linear (ofPair z) (sumLabel X z) =
   a.shift (ofPair (opposite z)) - a.shift (ofPair z):=by
 unfold sumLabel
 rw [map_add]
 have h:=(a.first _ hz).symm.trans (a.cross _ hz)
 linear_combination (norm:=abel) h
lemma ja.assigned (a:ja A X Y):assigns A X Y (sumLabel X):=by
 intro z hz w hw he u hu hu' v hv hv' hx hy
 rw [a.across _ hu,a.across _ hv,a.same _ hu _ hz hu',a.same _ hv _ hw hv',hu',hv',he,hx,
  add_right_inj] at hy
 apply (a.linear (ofPair z)).injective
 rw [a.sum hz,he,a.sum hw,hy]
def popular (D E:Finset ι) (M:ℝ):=
 (D+E).filter fun t=>M≤ freq (D ×ˢ E) (fun p=>p.1+p.2) t
lemma qgF {D E:Finset ι} {M:ℝ}
  (hx : ∀ z∈A,X z.1.1∈D) (hy : ∀ z∈A,X z.1.2∈E)
  (ht : ∀ z∈A,sumLabel X z ∉ popular D E M) (hm:0≤ M) :
  rare A X (sumLabel X) M:=by
 intro F hf h
 rcases F.eq_empty_or_nonempty with hF|⟨z,hz⟩
 ·simpa [hF]
 have hh:freq (D ×ˢ E) (fun p=>p.1+p.2) (sumLabel X z)≤ M:=
  le_of_not_ge fun he=>ht _ (hf hz) (kc.mpr ⟨add_mem_add (hx _ (hf hz))
   (hy _ (hf hz)),he⟩)
 apply kj _ hh
 apply ki.mpr
 apply kk
 intro i hi
 obtain ⟨w,hw,rfl⟩:=kg.mp hi
 exact kc.mpr ⟨kn.mpr ⟨hx _ (hf hw),hy _ (hf hw)⟩,h _ hw _ hz⟩
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {H:ℝ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {ι:Type*} [DecidableEq ι]
inductive Tiled:Finset qc→ℝ→ Prop where
 | rect (U V:Finset ℂ):Tiled (U ×ˢ V) 1
 | empty:Tiled ∅ 0
 | join {D E:Finset qc} {x y:ℝ} :
   Tiled D x→ Tiled E y→ Disjoint D E→ Tiled (D ∪ E) (x+y)
 | mono {D:Finset qc} {x y:ℝ} : Tiled D x→ x≤ y→ Tiled D y
variable {K Q W d:ℝ} {I:Finset ι} {F:ι→ Finset qc}
lemma Tiled.biUnion (ho:(I:Set ι).PairwiseDisjoint F)
  (h : ∀ i∈I,Tiled (F i) K):Tiled (I.biUnion F) (I.card*K):=by
 induction I using Finset.induction_on with
 | empty=>simpa using Tiled.empty
 | @insert i I hi ih =>
  rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  apply Tiled.join (h i (mem_insert_self ..))
   (ih (fun _ hx _ hy=>ho (mem_insert_of_mem hx) (mem_insert_of_mem hy)) (fun _ hx=>h _ (mem_insert_of_mem hx)))
  rw [disjoint_biUnion_right]
  exact fun j hj=>ho (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
lemma Tiled.qdY (X:ℂ→ι) (p:ι→ℂ→ Prop) :
  Tiled ((U ×ˢ V).filter fun t=>p (X t.1) t.2) (U.image X).card:=by
 let F:=fun i=>(U.filter fun u=>X u=i) ×ˢ V.filter (p i)
 have ho:(U.image X:Set ι).PairwiseDisjoint F:=by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro t ht ht'
  exact hij (((kc.mp (kn.mp ht).1).2).symm.trans
   (kc.mp (kn.mp ht').1).2)
 have he:((U ×ˢ V).filter fun t=>p (X t.1) t.2)=(U.image X).biUnion F:=by
  ext t
  simp only [F,kc,kn,mem_biUnion]
  exact ⟨fun h=>⟨_,kf _ h.1.1,⟨h.1.1,rfl⟩,h.1.2,h.2⟩,
   by rintro ⟨i,-,⟨hx,rfl⟩,hy,hp⟩; exact ⟨⟨hx,hy⟩,hp⟩⟩
 rw [he]
 simpa only [mul_one] using Tiled.biUnion ho (fun _ _=>Tiled.rect _ _)
def Many (P:Finset ℂ) (H d:ℝ) (D E:Finset qc):=
 ∃ A:Finset qd,Both P H A∧(∀ z∈A,z.1∈D) ∧
  (∀ z∈A,z.2∈E)∧d < A.card
def vg (P:Finset ℂ) (H K W d:ℝ):Prop:=
 ∀ D⊆P ×ˢ P,Tiled D K→(P.card:ℝ)^2≤ W*D.card→ Many P H d D D
def Tests (P:Finset ℂ) (H K Q d:ℝ) (D:Finset qc)
  (I:Finset ι) (F:ι→ Finset qc):=
 ∀ E⊆D,Tiled E K→(D.card:ℝ)≤ Q*E.card → ∃ j∈I,Many P H d E (F j)
lemma Both.target (b:Both P H A) {E F:Finset qc}
  (hs : ∀ z∈A,z.1∈E) (ht : ∀ z∈A,z.2∈F)
  (h : ¬Many P H d E F):(A.card:ℝ)≤ d:=
 le_of_not_gt fun he=>h ⟨A,b,hs,ht,he⟩
end qa.Local
namespace qa.Local
open qb
variable {P:Finset ℂ} {H B s:ℝ} {z:qd} {E:Finset qc} {A:Finset qd} {ι:Type*} [DecidableEq ι]
variable {M K Q W d J:ℝ} {I:Finset ι} {F F':ι→ Finset qc}
lemma Many.localize (h:Many P H M (I.biUnion F) (I.biUnion F'))
  (hm:(I.card:ℝ)^2*d≤ M) :
  ∃ i∈I, ∃ j∈I,Many P H d (F i) (F' j):=by
 obtain ⟨A,a,hs,ht,ha⟩:=h
 by_contra! h
 apply ha.not_ge
 apply kj _ hm
 rw [sq,kp]
 apply qbs (fun i z=>z.1∈F i) (fun _ hz=>mem_biUnion.mp (hs _ hz))
 intro i hi B hb he
 apply qbs (fun j z=>z.2∈F' j) (fun _ hz=>mem_biUnion.mp (ht _ (hb hz)))
 intro j hj E hE h'
 exact (a.mono (hE.trans hb)).target (fun _ hz=>he _ (hE hz)) h' (h _ hi _ hj)
set_option maxHeartbeats 1800000 in
lemma vg.select (l:vg P H K W M)
  (ho:(I:Set ι).PairwiseDisjoint F)
  (hu : ∀ i∈I,F i⊆P ×ˢ P)
  (hd:0≤ d) (hk:0≤ J) (hw:0≤ W) (hq:0 < Q)
  (h₁:(I.card:ℝ)^2*d≤ M) (h₂:(I.card:ℝ)*J≤ K)
  (hm:0≤ B)
  (h₃:(P.card:ℝ)^2*Q≤ W*(∑ i∈I,((F i).card:ℝ)) - W*I.card*B) :
  ∃ i∈I,B≤(F i).card∧Tests P H J Q d (F i) I F:=by
 by_contra! h
 have h₀ : ∀ i∈I, ∃ E⊆F i,Tiled E J∧(↑(F i).card:ℝ)≤ Q*E.card+B ∧
   ∀ j∈I, ¬Many P H d E (F j):=by
  intro i hi
  by_cases hb:B≤(F i).card
  ·have hh:=h i hi hb
   unfold Tests at hh
   push Not at hh
   obtain ⟨E,hE,ht,he,hj⟩:=hh
   exact ⟨E,hE,ht,he.trans (le_add_of_nonneg_right hm),hj⟩
  ·refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (le_of_not_ge hb),?_⟩
   rintro j _ ⟨A,-,he,-,hA⟩
   have:=eq_empty_of_forall_notMem (s:=A) fun z hz=>notMem_empty _ (he z hz)
   rw [this,card_empty,Nat.cast_zero] at hA
   exact hd.not_gt hA
 choose! E he ht ha hj using h₀
 have ho':(I:Set ι).PairwiseDisjoint E:=ho.mono_on fun _ hi=>he _ hi
 have hs:I.biUnion E⊆P ×ˢ P:=
  biUnion_subset.mpr fun _ hi=>(he _ hi).trans (hu _ hi)
 have hx:=l _ hs ((Tiled.biUnion ho' ht).mono h₂)
 have ha':=kq ha
 rw [sum_add_distrib,←mul_sum,sum_const,kv] at ha'
 have hf:(P.card:ℝ)^2≤ W*(I.biUnion E).card:=by
  rw [card_biUnion ho',Nat.cast_sum]
  exact ky (by linarith only [h₃,ka ha' hw]) hq
 have hl:Many P H M (I.biUnion E) (I.biUnion F):=by
  obtain ⟨A,a,hu,hv,hA⟩:=hx hf
  exact ⟨A,a,hu,fun _ hz=>biUnion_mono he (hv _ hz),hA⟩
 obtain ⟨i,hi,j,hj',hij⟩:=hl.localize h₁
 exact hj i hi j hj' hij
end qa.Local
namespace qa.Local
open qb
variable {P:Finset ℂ} {Z C H B:ℝ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {x y t d:ℝ}
def shield (P:Finset ℂ) (H Z x y:ℝ):=
 2*P.card*Z^2≤ H*(x+y)→ vE Z x y
def near (P:Finset ℂ) (H Z x y:ℝ):=
 2*P.card*Z^6≤ H*x→ x≤ Z^8*y
lemma shield.near (r:qi P C H) (hz:2≤ Z) (hx:0≤ x) (hy:0≤ y)
  (ht:0≤ t) (h:shield P H Z x t) (h':shield P H Z y t):near P H Z x y:=by
 have hp:0 < Z:=by linarith
 have hh:0 < H:=by linarith [r.size]
 intro ha
 have h₁:=(h (by
  linarith only [ha,kC hh.le ht,
   ka (pow_le_pow_right₀ (by linarith:1≤ Z) (show (2:ℕ)≤6 by decide))
     (ke (α:=ℝ) P.card)])).1
 have h₂:=(h' (by
  apply kt _ (by positivity:0 < Z^4)
  linarith only [ha,ka h₁ hh.le,
   kC (by positivity:0≤ Z^4*H) hy])).2
 linarith only [h₁,ka h₂ (by positivity:0≤ Z^4)]
def protect (P:Finset ℂ) (H Z:ℝ) (X:ℂ→ι) (Y:ℂ→κ) (z:qd):=
 shield P H Z (freq P X (X z.1.1)) (freq P Y (Y z.2.1))
lemma vM (r:qi P C H) (a:Good P H A)
  (b:aligned A X Y) (hz:2≤ Z)
  (he : ∀ z∈A, ¬protect P H Z X Y z) :
  (A.card:ℝ)≤64*Z⁻¹*scale P C:=by
 have hp:0 < Z:=by linarith
 apply qdz r a a.sides b (by positivity) (qbY hz)
 ·exact fun _ hx=>qdA (fun h=>he _ hx (fun _=>h)) hp
 ·intro z hx
  apply jG r hp _ le_rfl
  exact of_not_not fun h=>he _ hx fun hc=>False.elim (h hc)
def close (P:Finset ℂ) (H Z:ℝ) (X:ℂ→ι) (p:qc):=
 near P H Z (freq P X (X p.1)) (freq P X (X p.2)) ∧
 near P H Z (freq P X (X p.2)) (freq P X (X p.1))
lemma qgN (r:qi P C H) (a:Both P H A) (b:Link A X Y)
  (hz:2≤ Z) (h:128*Z⁻¹*scale P C < A.card) :
  ∃ z∈A,close P H Z X z.1:=by
 obtain ⟨F,hF,he,h₀⟩:=retain (protect P H Z X Y) (F:=A)
  (d:=64*Z⁻¹*scale P C) fun _ hs =>
   vM r (a.direct.mono hs) (b.direct.mono hs) hz
 obtain ⟨B,hB,hf,h₁⟩:=qaX
  (F:=F) Cells.qaO (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>vM r
   (a.flip.mono (hs.trans (image_mono _ hF))) (b.flip.mono (hs.trans (image_mono _ hF))) hz
 have hp:0 < (B.card:ℝ):=by linarith only [h,h₀,h₁]
 obtain ⟨z,hz'⟩:=card_pos.mp (kw.mp hp)
 exact ⟨z,hF (hB hz'),shield.near r hz (qs ..) (qs ..) (qs ..)
  (he _ (hB hz')) (hf _ hz'),shield.near r hz (qs ..) (qs ..)
   (qs ..) (hf _ hz') (he _ (hB hz'))⟩
variable {K Q:ℝ} {I:Finset α} {F:α→ Finset qc}
def vq (P:Finset ℂ) (H:ℝ) (D:Finset qc) (X:ℂ→ι)
  (I:Finset α) (F:α→ Finset qc):=
 ∀ i∈I, ∀ A:Finset qd,Both P H A→(∀ z∈A,z.1∈D) →
  (∀ z∈A,z.2∈F i) → ∃ Y:ℂ→ι,Link A X Y
lemma Tests.near (r:qi P C H) (test:Tests P H K Q d D I F)
  (hb:vq P H D X I F) (hz:2≤ Z) (h:128*Z⁻¹*scale P C≤ d)
  (he:E⊆D) (ht:Tiled E K) (ha:(D.card:ℝ)≤ Q*E.card) :
  ∃ p∈E,close P H Z X p:=by
 obtain ⟨i,hi,A,a,hl,hr,h₀⟩:=test E he ht ha
 obtain ⟨Y,b⟩:=hb i hi A a (fun _ hx=>he (hl _ hx)) hr
 obtain ⟨z,hz,hc⟩:=qgN r a b hz (h.trans_lt h₀)
 exact ⟨_,hl _ hz,hc⟩
end qa.Local
namespace qa.Local
open qb
variable {T R s:ℝ} {p:qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {K Q M x:ℝ} {f:ι→ℝ} {I J:Finset ι}
structure qN (I:Finset ι) (f:ι→ℝ) (x:ℝ):Prop where
 value:x∈I.image f
 below:(I.card:ℝ)≤2*((I.filter fun i=>f i≤ x).card:ℝ)
 above:(I.card:ℝ)≤2*((I.filter fun i=>x≤ f i).card:ℝ)
lemma qaN (hi:I.Nonempty) (f:ι→ℝ) : ∃ x,qN I f x:=by
 let T:=I.filter fun i=>(I.card:ℝ)≤2*((I.filter fun j=>f i≤ f j).card:ℝ)
 have ht:T.Nonempty:=by
  obtain ⟨a,ha,h⟩:=I.exists_min_image f hi
  exact ⟨a,kc.mpr ⟨ha,by rw [filter_true_of_mem h]; linarith [ke (α:=ℝ) I.card]⟩⟩
 obtain ⟨a,ha,h⟩:=T.exists_max_image f ht
 refine ⟨f a,kf _ (kc.mp ha).1,?_,(kc.mp ha).2⟩
 by_contra! h'
 let J:=I.filter fun i => ¬f i≤ f a
 have hj:(I.card:ℝ) < 2*(J.card:ℝ):=by
  have he:=congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) fun i=>f i≤ f a)
  rw [Nat.cast_add] at he
  unfold J
  linarith
 have hp:0 < (J.card:ℝ):=by linarith [ke (α:=ℝ) I.card]
 obtain ⟨b,hb,h₀⟩:=J.exists_min_image f (card_pos.mp (kw.mp hp))
 apply (kc.mp hb).2
 apply h
 apply kc.mpr
 refine ⟨(kc.mp hb).1,hj.le.trans ?_⟩
 gcongr
 exact fun j hj=>kc.mpr ⟨(kc.mp hj).1,h₀ _ hj⟩
def Few (I:Finset ι) (Q M:ℝ) (p:ι→ Prop):=
 ∀ J⊆I,(∀ i∈J,p i)→ Q*J.card≤ M*I.card
def Most (I:Finset ι) (Q M:ℝ) (p:ι→ Prop):=
 Few I Q M (fun i => ¬p i)
variable {p₁ p₂:ι→ Prop}
lemma Few.mono (h:Few I Q M p₁) (he : ∀ i∈I,p₂ i→ p₁ i):Few I Q M p₂:=
 fun J hj ht=>h J hj fun i hi=>he i (hj hi) (ht i hi)
lemma Most.mono (h:Most I Q M p₁) (he : ∀ i∈I,p₁ i→ p₂ i):Most I Q M p₂:=
 Few.mono h fun i hi hn h=>hn (he _ hi h)
lemma Few.union (h:Few I Q M p₁) (h':Few I Q K p₂) :
  Few I Q (M+K) (fun i=>p₁ i ∨ p₂ i):=by
 intro J hj h₀
 have ha:=h _ ((kh p₁ J).trans hj) fun _ hx=>(kc.mp hx).2
 have hb:=h' _ ((kh (fun i => ¬p₁ i) J).trans hj)
  fun _ hx=>(h₀ _ (kc.mp hx).1).resolve_left (kc.mp hx).2
 rw [←card_filter_add_card_filter_not (s:=J) p₁,Nat.cast_add,mul_add,add_mul]
 exact ko ha hb
lemma Most.inter (h:Most I Q M p₁) (h':Most I Q K p₂) :
  Most I Q (M+K) (fun i=>p₁ i∧p₂ i):=
 (Few.union h h').mono fun _ _ hn=>or_iff_not_imp_left.mpr fun he h'=>hn ⟨of_not_not he,h'⟩
lemma Most.size (h:Most I Q M p₁) [DecidablePred p₁] :
  (Q-M)*I.card≤ Q*(I.filter p₁).card:=by
 have hb:=h _ (kh (fun i => ¬p₁ i) I) fun _ hx=>(kc.mp hx).2
 have hh:=congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) p₁)
 rw [Nat.cast_add] at hh
 linarith only [hb,congrArg (Q * ·) hh]
lemma Most.half (h:Most I Q M p₁) [DecidablePred p₁] (hq:0 < Q) (he:2*M≤ Q) :
  (I.card:ℝ)≤2*((I.filter p₁).card:ℝ):=
 kt (by linarith only [h.size,kb he (ke (α:=ℝ) I.card)]) hq
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T:ℝ} {D E:Finset qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {f:ℂ→ℝ} {K Q d x v y:ℝ} {X:ℂ→ι} {I:Finset α} {F:α→ Finset qc}
def hits (P U V:Finset ℂ) (H Z Q:ℝ) (f:ℂ→ℝ):=
 ∀ E⊆U,(U.card:ℝ)≤ Q*E.card →
  ∀ T⊆V,(V.card:ℝ)≤ Q*T.card →
  ∃ u∈E, ∃ v∈T,near P H Z (f u) (f v)∧near P H Z (f v) (f u)
def loads (P:Finset ℂ) (X:ℂ→ι) (x:ℂ):=freq P X (X x)
lemma Tests.hits (r:qi P C H) (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:vq P H (U ×ˢ V) X I F) (hz:2≤ Z) (h:128*Z⁻¹*scale P C≤ d)
  (hk:1≤ K) (hq:0≤ Q) :
  Local.hits P U V H Z Q (loads P X):=by
 intro E he he' T ht ht'
 have ha:((U ×ˢ V).card:ℝ)≤ Q^2*(E ×ˢ T).card:=by
  simp only [card_product,Nat.cast_mul]
  exact (kJ he' ht' (by positivity) (by positivity)).trans_eq (by ring)
 obtain ⟨⟨x,y⟩,hp,hc⟩:=test.near r hb hz h (product_subset_product he ht)
  ((Tiled.rect E T).mono hk) ha
 exact ⟨x,(kn.mp hp).1,y,(kn.mp hp).2,hc⟩
lemma hits.symm (h:hits P U V H Z Q f):hits P V U H Z Q f:=by
 intro E he he' T ht ht'
 obtain ⟨x,hx,y,hy,h₀,h₁⟩:=h T ht ht' E he he'
 exact ⟨y,hy,x,hx,h₁,h₀⟩
def Band (Z v x:ℝ):=v≤ Z*x∧x≤ Z*v
lemma hits.limits (h:hits P U V H Z Q f) (hh:0 < H)
  {E T:Finset ℂ} (he:E⊆U) (he':(U.card:ℝ)≤ Q*E.card)
  (ht:T⊆U) (ht':(U.card:ℝ)≤ Q*T.card)
  (hx : ∀ u∈E,f u≤ x) (hy : ∀ u∈T,y≤ f u)
  (hy':2*P.card*Z^6≤ H*y) (hx':2*P.card*Z^6≤ H*(Z^8*x)) :
  Most V Q 2 (fun u=>y≤ Z^8*f u∧f u≤ Z^8*x):=by
 have ha:Most V Q 1 (fun u=>y≤ Z^8*f u):=by
  intro D hd hd'
  rw [one_mul]
  by_contra! ha
  obtain ⟨a,ha,b,hb,h₁,-⟩:=h T ht ht' D hd ha.le
  have h₂:=hy _ ha
  exact hd' _ hb (h₂.trans (h₁ (hy'.trans (ka h₂ hh.le))))
 have hb:Most V Q 1 (fun u=>f u≤ Z^8*x):=by
  intro D hd hd'
  rw [one_mul]
  by_contra! hb
  obtain ⟨a,ha,b,hb,-,h₁⟩:=h E he he' D hd hb.le
  have h₂:=le_of_not_ge (hd' _ hb)
  exact hd' _ hb ((h₁ (hx'.trans (ka h₂ hh.le))).trans
   (ka (hx _ ha) (by positivity)))
 simpa only [one_add_one_eq_two] using ha.inter hb
set_option maxHeartbeats 1800000 in
lemma hits.bands (h:hits P U V H Z Q f) (hh:0 < H) (hz:2≤ Z)
  (hq:4≤ Q) (hf:qN U f v) (hv:2*P.card*Z^14≤ H*v) :
  Most U Q 2 (fun u=>Band (Z^16) v (f u)) ∧
  Most V Q 2 (fun u=>Band (Z^16) v (f u)):=by
 have hp:0 < Z:=by linarith
 have hv':0≤ v:=nonneg_of_mul_nonneg_right ((by positivity:0≤2*P.card*Z^14).trans hv) hh
 have hz':1≤ Z:=by linarith
 have hx:2*P.card*Z^6≤ H*v:=kj (by gcongr; norm_num) hv
 have ht : ∀ (k:ℕ),2*P.card*Z^6≤ H*(Z^k*v):=fun k =>
  hx.trans (ka (le_mul_of_one_le_left hv' (kF hz')) hh.le)
 have he:Most V Q 2 (fun u=>Band (Z^8) v (f u)):=
  h.limits hh (kh ..)
   (hf.below.trans (kb (by linarith:2≤ Q) (ke _)))
   (kh ..) (hf.above.trans
     (kb (by linarith:2≤ Q) (ke _)))
   (fun _ hx=>(kc.mp hx).2) (fun _ hx=>(kc.mp hx).2) hx (ht 8)
 have hV:=(he.half (by linarith) (by linarith)).trans
  (kb (by linarith:2≤ Q) (ke _))
 have hx':2*P.card*Z^6≤ H*(v/Z^8):=by
  rw [←mul_div_assoc,kM (by positivity)]
  linarith only [hv]
 have ht':2*P.card*Z^6≤ H*(Z^8*(Z^8*v)):=by rw [←kp (Z^8),←pow_add]; exact ht _
 have h':=h.symm.limits hh (kh ..) hV (kh ..) hV
  (fun _ hx=>(kc.mp hx).2.2)
  (fun _ hx=>(kL (by positivity:0 < Z^8)).mpr
   (by rw [kK]; exact (kc.mp hx).2.1)) hx' ht'
 constructor
 ·apply h'.mono
  intro u _ hu
  exact ⟨by linarith only [(kL (by positivity:0 < Z^8)).mp hu.1],
   by linarith only [hu.2]⟩
 ·apply he.mono
  intro u _ hu
  have hp':=pow_le_pow_right₀ hz' (show (8:ℕ)≤16 by decide)
  have hn:=nonneg_of_mul_nonneg_right (hv'.trans hu.1) (by positivity:0 < Z^8)
  exact ⟨hu.1.trans (kb hp' hn),
   hu.2.trans (kb hp' hv')⟩
end qa.Local
end
section
open Finset Real
open scoped Pointwise
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T B:Finset G} {k m:ℕ} {t K:ℝ} {h:G→ℝ}
def valid (A B:Finset G) (h:G→ℝ) (k:ℕ) (t:ℝ):=
 accurate (fun x:B=>centered A h x) k t A.card
lemma qhn (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1)
  (ht:0 < t) (hu:t≤1)
  (hd:4*B.card*Real.exp (-(k:ℝ)*t^2/4)≤ t*A.card) :
  A.card^k≤2*(valid A B h k t).card:=by
 have hv:=qeJ (f:=fun x:B=>centered A h x) (fun _=>qcK ha hh _)
  (fun _=>qeX ha _ _) ht hu (kw.mpr (card_pos.mpr ha))
  (k:=k) (by rw [Fintype.card_coe]; exact hd)
 rw [Fintype.card_coe] at hv
 exact hv
set_option maxHeartbeats 1800000 in
lemma qho (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1)
  (hb : ∀ x ∉ B, ∀ a∈A,h (x-a)=0)
  (ht:0 < t) {w:Fin k→ A} (hw:w∈valid A B h k t)
  {S:Finset G} (hS:S.card=A.card) :
  |∑ x∈S,err (centered A h) w x| ≤ 2*k*t*A.card:=by
 let f:B→ A→ℝ:=fun x=>centered A h x
 let J:=badArgs f t w
 let U:=J.image Subtype.val
 have hu:(U.card:ℝ)≤ t*A.card:=by
  unfold U
  rw [kA _ Subtype.val_injective]
  exact (kc.mp hw).2
 have he (x:G) : |err (centered A h) w x| ≤ k*t+(if x∈U then (k:ℝ) else 0):=by
  split
  ·apply le_add_of_nonneg_of_le (by positivity)
   apply (abs_sum_le_sum_abs _ _).trans
   simpa using sum_le_card_nsmul univ (fun i => |centered A h x (w i)|) 1
     (fun _ _=>qcK ha hh _ _)
  ·rename_i hx
   rw [add_zero]
   by_cases hx':x∈B
   ·exact le_of_not_gt fun h'=>hx (kg.mpr
       ⟨⟨x,hx'⟩,kc.mpr ⟨mem_univ _,h'⟩,rfl⟩)
   · have hh : ∀ a:A,centered A h x a=0:=by
       intro a
       unfold centered
       rw [hb _ hx' _ a.property,sum_eq_zero (fun a ha=>hb _ hx' a ha)]
       simp
     simp only [err,hh,sum_const_zero,abs_zero]
     positivity
 apply (abs_sum_le_sum_abs _ _).trans
 apply (kq (fun x _=>he x)).trans
 rw [sum_add_distrib,sum_const,kv,hS,←sum_filter,sum_const,kv]
 have hle:S.filter (fun x=>x∈U)⊆U:=fun _ h=>(kc.mp h).2
 linarith [kb ((ki.mpr (kk hle)).trans hu)
  (ke k)]
lemma qdc (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1)
  (hb : ∀ x ∉ B, ∀ a∈A,h (x-a)=0)
  (ht:0 < t) {w:Fin k→ A} (hw:w∈valid A B h k t) (x:G) :
  |probeSum h w x - k*qv A h x/A.card| ≤ 2*k*t*A.card:=by
 let f:=fun a=>x+a
 have hi:Function.Injective f:=fun _ _ e=>add_left_cancel e
 have h':=qho ha hh hb ht hw (kA A hi)
 rw [sum_image hi.injOn] at h'
 rw [←qgY]
 exact h'
lemma qga (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1)
  (hb : ∀ x ∉ B, ∀ a∈A,h (x-a)=0) (hk:0 < k) (ht:0 < t)
  {v w:Fin k→ A} (hv:v∈valid A B h k t) (hw:w∈valid A B h k t)
  {u:G} (hu : ∀ i,(w i:G)=(v i:G)+u) (x:G) :
  qv A h x≤ qv A h (x+u)+4*t*A.card^2:=by
 have h₀:=qdc ha hh hb ht hv x
 have h₁:=qdc ha hh hb ht hw (x+u)
 have h₂:probeSum h w (x+u)=probeSum h v x:=by
  apply kB rfl
  intro a _
  apply kB rfl
  intro i _
  rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
 rw [h₂] at h₁
 have hp:=kw (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have hk':=kw (α:=ℝ) |>.mpr hk
 have he:(k:ℝ)*qv A h x/A.card - k*qv A h (x+u)/A.card ≤
   4*k*t*A.card:=by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
 rw [←sub_div,kL hp] at he
 apply kt _ hk'
 linarith
def steps (A:Finset G) (h:G→ℝ) (T:Finset G) (t:ℝ) (m:ℕ):=
 ∀ a∈T, ∀ b∈T, ∀ i:ℕ,i < 2^m → ∀ x:G,
  qv A h x≤ qv A h (x+i • (a-b))+m*(4*t*A.card^2)
lemma qgV (ht:0≤ t)
  (hs : ∀ a∈T, ∀ b∈T, ∀ x,qv A h x≤ qv A h (x+(a-b))+4*t*A.card^2)
  (he:steps A h E t m) (hd:B⊆T)
  (hd' : ∀ x∈B, ∀ y∈B, ∃ a∈E, ∃ b∈E,(2:ℕ) • (x-y)=a-b) :
  steps A h B t (m+1):=by
 intro a ha b hb i hi x
 obtain ⟨u,hu,v,hv,h⟩:=hd' a ha b hb
 rw [pow_succ] at hi
 have h₀:=he _ hu _ hv (i/2) (by omega) x
 rw [←h,smul_smul] at h₀
 rw [Nat.cast_add,Nat.cast_one]
 rcases (show i=i/2*2 ∨ i=i/2*2+1 by omega) with h₁|h₁
 ·rw [←h₁] at h₀
  linarith only [h₀,kC ht (sq_nonneg (A.card:ℝ))]
 ·have h₂:x+i • (a-b)=x+(i/2*2) • (a-b)+(a-b):=by
   nth_rw 1 [h₁]
   rw [add_smul,one_smul,add_assoc]
  rw [h₂]
  linarith only [h₀,hs _ (hd ha) _ (hd hb) (x+(i/2*2) • (a-b))]
set_option maxHeartbeats 1800000 in
lemma qeT (ha:A.Nonempty)
  (ht:0≤ t) (hk:1≤ K)
  (hs:T⊆A) (hc:(A.card:ℝ)≤ K*T.card)
  (hd:((A+A-A).card:ℝ)≤ K*A.card)
  (he : ∀ a∈T, ∀ b∈T, ∀ x,qv A h x≤ qv A h (x+(a-b))+4*t*A.card^2)
  (m:ℕ) :
  ∃ E⊆A,(A.card:ℝ)≤ K^(2*m)*E.card∧steps A h E t m:=by
 induction m with
 | zero =>
  refine ⟨A,Subset.rfl,by simp,?_⟩
  intro a _ b _ i hi x
  simp only [pow_zero,Nat.lt_one_iff] at hi
  simp [hi]
 | succ m ih =>
  obtain ⟨E,hE,hm,he'⟩:=ih
  obtain ⟨D,hD,h₀,h₁⟩:=qhV ha hs hE
  refine ⟨D,hD.trans hs,?_,qgV ht he he' hD h₁⟩
  have hpos:=kw (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hK:0 < K:=by linarith
  have h₂:(E.card:ℝ)≤ K^2*D.card:=by
   apply kt _ hpos
   have hh:(T.card:ℝ)*E.card≤ D.card*(A+A-A).card:=by exact_mod_cast h₀
   apply (kb hc (ke (α:=ℝ) E.card)).trans
   rw [kp]
   apply (ka (hh.trans (ka hd
     (ke D.card))) hK.le).trans_eq
   ring
  exact hm.trans ((ka h₂ (by positivity:0≤ K^(2*m))).trans_eq (by
   rw [Nat.mul_succ,pow_add]; ring))
def halo (A:Finset G) (x:G):ℝ:=if x∈A-A then 1 else 0
lemma qcW (A:Finset G) (x:G):0≤ halo A x∧halo A x≤1:=by
 unfold halo
 split <;> norm_num
lemma qfN (A:Finset G) (x:G) (hx:x ∉ A+A-A)
  (a:G) (ha:a∈A):halo A (x-a)=0:=by
 apply if_neg
 rintro h
 obtain ⟨u,hu,v,hv,h⟩:=mem_sub.mp h
 exact hx (mem_sub.mpr ⟨_,add_mem_add hu ha,v,hv,by linear_combination (norm:=abel) h⟩)
lemma qfO (A:Finset G):qv A (halo A) 0=(A.card:ℝ)^2:=by
 have hh (a) (ha:a∈A):(∑ b∈A,halo A (0+a-b))=(A.card:ℝ):=by
  rw [←mul_one (A.card:ℝ),←kv,←sum_const]
  exact kB rfl fun b hb=>if_pos (by rw [zero_add]; exact sub_mem_sub ha hb)
 unfold qv
 rw [kB rfl hh,sum_const,kv,sq]
lemma qfM {x:G} (h:0 < qv A (halo A) x):x∈(A+A)-(A+A):=by
 by_contra hn
 apply h.ne'
 apply sum_eq_zero
 intro a ha
 apply sum_eq_zero
 intro b hb
 apply if_neg
 intro h
 obtain ⟨u,hu,v,hv,h⟩:=mem_sub.mp h
 exact hn (mem_sub.mpr ⟨_,add_mem_add hu hb,_,add_mem_add hv ha,
  by linear_combination (norm:=abel) h⟩)
def qB (m:ℕ):=(8*(m:ℝ)^2)⁻¹
def samples (m:ℕ):=4096*m^5
lemma qaz (hm:1≤ m):0 < qB m:=by
 unfold qB
 have:0 < m:=by omega
 positivity
lemma qhi (hm:1≤ m) :
  qB m≤1∧4*exp m*exp (-(samples m:ℝ)*(qB m)^2/4)≤ qB m:=by
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have hp:(0:ℝ) < m:=by linarith
 unfold qB
 constructor
 ·exact inv_le_one_of_one_le₀ (by nlinarith)
 have he : -(samples m:ℝ)*((8*(m:ℝ)^2)⁻¹)^2/4 = -16*(m:ℝ):=by
  unfold samples
  push_cast
  field_simp
  <;> ring
 rw [he,kp,←Real.exp_add,show (m:ℝ)+ -16*m = -(15*m) by ring,Real.exp_neg,
  ←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have h₀:6*(m:ℝ)≤ exp (7*m):=by linarith [add_one_le_exp (7*m)]
 have h₁:=kr (by positivity) h₀ 2
 rw [sq (exp _),←Real.exp_add] at h₁
 exact kj (by nlinarith) (Real.exp_le_exp.mpr (show 7*(m:ℝ)+7*m≤15*m by linarith))
set_option maxHeartbeats 1800000 in
lemma sampled (ha:A.Nonempty) (hm:1≤ m)
  (hc:((A+A).card:ℝ)≤ exp m*A.card)
  (hd:((A+A-A).card:ℝ)≤ exp m*A.card) :
  ∃ T⊆A,(A.card:ℝ)≤ exp (m*((samples m:ℝ)+1))*T.card ∧
   ∀ a∈T, ∀ b∈T, ∀ x,qv A (halo A) x ≤
     qv A (halo A) (x+(a-b))+4*qB m*A.card^2:=by
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have hk:0 < samples m:=by unfold samples; exact Nat.mul_pos (by decide) (pow_pos hm _)
 have hp:(0:ℝ) < A.card:=kw.mpr (card_pos.mpr ha)
 let W:=valid A (A+A-A) (halo A) (samples m) (qB m)
 obtain ⟨hu,he⟩:=qhi hm
 have hs:A.card^samples m≤2*W.card:=by
  apply qhn ha (qcW A) (qaz hm) hu
  have hh:=kb hd
   (kl (-(samples m:ℝ)*(qB m)^2/4)).le
  linarith only [hh,kb he hp.le]
 obtain ⟨T,hT,h₁,h₂⟩:=qhJ ha W
 refine ⟨T,hT,?_,?_⟩
 ·have hs':(A.card:ℝ)^samples m≤2*(W.card:ℝ):=by exact_mod_cast hs
  have ht':(W.card:ℝ)*A.card≤ T.card*((A+A).card:ℝ)^samples m:=by exact_mod_cast h₁
  have hl:2≤ exp m:=by linarith [add_one_le_exp m]
  have hn:=ht'.trans (ka
   (kr (by positivity) hc _) (ke _))
  apply kt _ (by positivity:0 < (A.card:ℝ)^samples m)
  calc
   _≤2*(W.card*(A.card:ℝ)):=by rw [←kp]; gcongr
   _≤ exp m*(T.card*(exp m*A.card)^samples m):=by gcongr
   _=_:=by rw [mul_pow,mul_add,mul_one,kK _ (samples m:ℝ),
     Real.exp_add,Real.exp_nat_mul]; ring
 ·intro a ha' b hb x
  obtain ⟨v,hv,w,hw,h⟩:=h₂ _ ha' _ hb
  exact qga ha (qcW A) (qfN A) hk (qaz hm) hv hw h x
def ji (m:ℕ):=2*(m:ℝ)^2*((samples m:ℝ)+1)
lemma steps.total (hs:steps A h E t m)
  {ι:Type*} {I:Finset ι} {g:ι→ G} {c:ι→ℕ}
  (hg : ∀ i∈I,g i∈E-E) (hc : ∀ i∈I,c i < 2^m) :
  qv A h 0≤ qv A h (∑ i∈I,c i • g i) +
   I.card*(m*(4*t*A.card^2)):=by
 induction I using Finset.induction_on with
 | empty=>simp
 | @insert i I hi ih =>
  have he:=ih (fun _ hj=>hg _ (mem_insert_of_mem hj)) (fun _ hj=>hc _ (mem_insert_of_mem hj))
  obtain ⟨a,ha,b,hb,h₁⟩:=mem_sub.mp (hg _ (mem_insert_self ..))
  have hv:=hs a ha b hb _ (hc _ (mem_insert_self ..)) (∑ j∈I,c j • g j)
  rw [h₁,add_comm _ (c i • g i)] at hv
  rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith only [he,hv]
lemma steps.long (ha:A.Nonempty) (hm:1≤ m)
  (hs:steps A (halo A) E (qB m) m)
  {ι:Type*} {I:Finset ι} {g:ι→ G} {c:ι→ℕ} (hi:I.card≤ m)
  (hg : ∀ i∈I,g i∈E-E) (hc : ∀ i∈I,c i < 2^m) :
  ∑ i∈I,c i • g i∈(A+A)-(A+A):=by
 have he:=hs.total hg hc
 rw [qfO] at he
 have hp:=qaz hm
 have hm':(0:ℝ) < m:=kw.mpr hm
 have hh:(I.card:ℝ)*(m*(4*qB m*A.card^2))≤(A.card:ℝ)^2/2:=by
  apply (kb (ki.mpr hi)
   (by positivity:0≤ m*(4*qB m*A.card^2))).trans_eq
  unfold qB
  field_simp
  <;> ring
 have hn:=kw (α:=ℝ) |>.mpr (card_pos.mpr ha)
 apply qfM
 linarith only [he,hh,sq_pos_of_pos hn]
set_option maxHeartbeats 1800000 in
lemma Small.qgb (h:Small A k) (hm:3*k≤ m) :
  ∃ E⊆A,(A.card:ℝ)≤ exp (ji m)*E.card ∧
   steps A (halo A) E (qB m) m:=by
 have hp:=h.pos
 have hm':1≤ m:=by omega
 have h₀:((A+A-A).card:ℝ)≤ exp m*A.card:=by
  have he:=h.growth 2 1
  rw [two_nsmul,one_nsmul] at he
  push_cast at he
  apply he.trans
  gcongr
  exact_mod_cast (show (2+1)*k≤ m by omega)
 have h₁:((A+A).card:ℝ)≤ exp m*A.card:=by
  obtain ⟨x,hx⟩:=h.nonempty
  apply kj _ h₀
  apply ki.mpr
  exact card_le_card_of_injOn (fun a=>a-x) (fun _ ha=>sub_mem_sub ha hx)
   (fun _ _ _ _ e=>sub_left_inj.mp e)
 obtain ⟨T,hT,h₂,h₃⟩:=sampled h.nonempty hm' h₁ h₀
 have h₄:exp m≤ exp (m*((samples m:ℝ)+1)):=by
  gcongr
  exact le_mul_of_one_le_right (ke _) (by linarith [ke (α:=ℝ) (samples m)])
 obtain ⟨E,hE,hc,he⟩:=qeT h.nonempty (qaz hm').le
  (Real.one_le_exp_iff.mpr (by positivity)) hT h₂
  (h₀.trans (kb h₄ (ke _))) h₃ m
 refine ⟨E,hE,hc.trans_eq ?_,he⟩
 rw [←Real.exp_nat_mul]
 unfold ji
 push_cast
 ring_nf
end qa.qn
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E:Finset G} {k m:ℕ} {h:G→ℝ}
variable {L:Type*} [AddCommGroup L] [DecidableEq L]
lemma Small.visible (h:Small A k) (f:G →+ L)
  (hE:E⊆A) (hc:(A.card:ℝ)≤ exp (ji m)*E.card)
  (hh:exp (ji m+k) < (A.image f).card) :
  ∃ a∈E-E,f a≠0:=by
 by_contra! hf
 have he:=qcO (A:=A) f (E:=E) (fun _ ha _ hb =>
  sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf _ (sub_mem_sub ha hb))))
 have hs:((A.image f).card:ℝ)*E.card≤ exp k*A.card:=by
  apply kj _ h.diff
  exact_mod_cast he.trans (kk (Finset.sub_subset_sub Subset.rfl hE))
 have hn:(0:ℝ) < E.card:=pos_of_mul_pos_right
  ((kw.mpr (card_pos.mpr h.nonempty)).trans_le hc) (kl _).le
 rw [Real.exp_add] at hh
 linarith only [hs,mul_lt_mul_of_pos_right hh hn,ka hc (kl k).le]
lemma steps.single (ha:A.Nonempty) (hm:1≤ m)
  (hs:steps A (halo A) E (qB m) m) {x:G} (hx:x∈E-E)
  (i:ℕ) (hi:i < 2^m) :
  i • x∈(A+A)-(A+A):=by
 simpa using hs.long ha hm (I:={0}) (g:=fun _:ℕ=>x) (c:=fun _=>i)
  (by simpa) (fun _ _=>hx) (fun _ _=>hi)
end qa.qn
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {U V:Finset ℂ} {s:ℝ} {p:qc} {z:qd} {ι:Type*} [DecidableEq ι]
variable {U' V':Finset ℂ} {f:ℂ→ℂ→ Prop} {J:Finset ι}
def miss (U V:Finset ℂ) (f:ℂ→ℂ→ Prop):=
 (U ×ˢ V).filter fun t => ¬f t.1 t.2
def keep (U V:Finset ℂ) (f:ℂ→ℂ→ Prop):=
 U.filter fun x=>3*V.card≤4*(V.filter (f x)).card
lemma qgi (U V:Finset ℂ) (f:ℂ→ℂ→ Prop) :
  (miss V U (fun y x=>f x y)).card=(miss U V f).card:=by
 apply card_bij' (fun p _=>p.swap) (fun p _=>p.swap) <;> simp [miss,and_comm]
lemma qcZ (h:16*(miss U V f).card < U.card*V.card) :
  3*U.card≤4*(keep U V f).card:=by
 let bad:=U \ keep U V f
 have hb:bad.card*V.card≤4*(miss U V f).card:=by
  have h₀ : ∀ x∈bad,V.card≤4*(V.filter fun y => ¬f x y).card:=by
   intro x hx
   obtain ⟨hx₁,hx₂⟩:=mem_sdiff.mp hx
   have h₁ : ¬ 3*V.card≤4*(V.filter (f x)).card:=
     fun hh=>hx₂ (kc.mpr ⟨hx₁,hh⟩)
   have:=card_filter_add_card_filter_not (s:=V) (f x)
   omega
  have h₁:(∑ x∈U,(V.filter fun y => ¬f x y).card)=(miss U V f).card:=by
   unfold miss
   simp_rw [card_filter]
   rw [sum_product]
  have he:=kq h₀
  rw [sum_const,smul_eq_mul,←mul_sum] at he
  rw [←h₁]
  exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sdiff_subset)))
 have hc:bad.card+(keep U V f).card=U.card:=
  card_sdiff_add_card_eq_card (kh ..)
 have hd:4*bad.card < U.card:=lt_of_mul_lt_mul_right
  (by linarith only [hb,h]:4*bad.card*V.card < U.card*V.card) (Nat.zero_le _)
 omega
lemma qbx {x:ℂ} (h:x∈keep U V f) :
  3*V.card≤4*(V.filter (f x)).card:=by
 have he:=(kc.mp h).2
 omega
lemma qgd (h:16*(miss U V f).card < U.card*V.card) :
  ∃ U'⊆U, ∃ V'⊆V,U.card≤2*U'.card∧V.card≤2*V'.card ∧
   (∀ x∈U', ∀ y∈U', ∃ J⊆V,V.card≤2*J.card ∧ ∀ z∈J,f x z∧f y z) ∧
   (∀ z∈V', ∃ J⊆U',U.card≤2*J.card ∧ ∀ x∈J,f x z):=by
 have he:=qcZ h
 have h':16*(miss V U (fun y x=>f x y)).card < V.card*U.card:=by
  rw [qgi,kK V.card]; exact h
 have he':=qcZ h'
 refine ⟨keep U V f,kh ..,keep V U (fun y x=>f x y),kh ..,by omega,
  by omega,?_,?_⟩
 ·intro x hx y hy
  exact ⟨_,inter_subset_left.trans (kh ..),
   overlap (kh ..) (kh ..) (qbx hx) (qbx hy),
   fun _ hz=>⟨(kc.mp (mem_inter.mp hz).1).2,(kc.mp (mem_inter.mp hz).2).2⟩⟩
 ·intro z hz
  exact ⟨_,inter_subset_left,overlap (kh ..) (kh ..) he (qbx hz),
   fun _ hx=>(kc.mp (mem_inter.mp hx).2).2⟩
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z H T B R:ℝ} {p:qc} {z:qd} {E:Finset qc} {A:Finset qd} {ι:Type*} [DecidableEq ι]
structure Side (P U:Finset ℂ) (R Z:ℝ) (X:ℂ→ι):Prop where
 sub:U⊆P
 mass:(P.card:ℝ)≤ Z*U.card
 bal : ∀ x∈U,balanced R Z P.card (loads P X x)
variable {X:ℂ→ι} {U':Finset ℂ}
lemma Side.support (r:Range P H R Z) (a:Side P U R Z X) :
  ((U.image X).card:ℝ)≤ R*Z:=by
 have:=r.pos
 have:=r.zpos
 apply ve (f:=X) (kw.mpr r.card)
  (le_refl (P.card:ℝ)) (kC r.pos.le r.zpos.le)
 intro i hi
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 exact (a.bal _ hx).1
lemma Side.fiber (a:Side P U R Z X) {i:ι} (hi:i∈U.image X)
  (hs:U'⊆P) (hr:0≤ R):R*freq U' X i≤ P.card*Z:=by
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 exact kj (ka (ki.mpr (kk
  (filter_subset_filter _ hs))) hr) (a.bal _ hx).2
lemma Side.many (r:Range P H R Z) (a:Side P U R Z X)
  (hs:U'⊆U) (hm:U.card≤2*U'.card) :
  R≤ Z^3*(U'.image X).card:=by
 have hp:=r.pos
 have hz:=r.zpos
 have hb:R*U'.card≤((U'.image X).card:ℝ)*(P.card*Z):=by
  rw [←vk (show ∀ x∈U',X x∈U'.image X from fun _ hx=>kf _ hx),
   mul_sum,←kv,←sum_const]
  exact kq fun _ h=>a.fiber (image_mono _ hs h) (hs.trans a.sub) hp.le
 have hm':(U.card:ℝ)≤2*U'.card:=by exact_mod_cast hm
 have ha:(P.card:ℝ)≤ Z^2*U'.card:=a.mass.trans (by
  rw [sq,kp]
  exact ka (hm'.trans (kb r.base
   (ke _))) hz.le)
 apply ky _ (kw.mpr r.card:(0:ℝ) < P.card)
 linarith only [ka ha hp.le,ka hb (sq_nonneg Z)]
variable [AddCommGroup ι] {A B T:Finset ι} {M:ℝ}
lemma qbI {β:Type*} {E:Finset β} {f:β→ι} (h : ∀ x∈A,M≤ freq E f x) :
  (A.card:ℝ)*M≤ E.card:=by
 rw [←kv,←sum_const]
 exact (kq h).trans (jZ _ (u:=id) (Set.injOn_id _))
lemma qgA (r:Range P H R Z) (hs:((A.card:ℝ))≤ R*Z)
  (ht:(B.card:ℝ)≤ R*Z) :
  ((popular A B (R/Z^23)).card:ℝ)≤ R*Z^25:=by
 have hp:=r.pos
 have hz:=r.zpos
 have he:=qbI (A:=popular A B (R/Z^23)) (E:=A ×ˢ B)
  (f:=fun p=>p.1+p.2) (M:=R/Z^23) fun _ h=>(kc.mp h).2
 rw [card_product,Nat.cast_mul,←mul_div_assoc,kL (by positivity)] at he
 have hv:=kJ hs ht (ke _) (by positivity)
 exact ky
  (by linarith only [he,kb hv (by positivity:0≤ Z^23)]) hp
def linked (X:ℂ→ι) (T:Finset ι) (x y:ℂ):=X x+X y∈T
structure Links (A B T:Finset ι) (M:ℝ):Prop where
 pair : ∀ a∈A, ∀ b∈A, ∃ J:Finset ι,M≤ J.card ∧
  ∀ y∈J,a+y∈T∧b+y∈T
 cross : ∀ b∈B, ∃ J⊆A,M≤ J.card ∧ ∀ x∈J,x+b∈T
lemma qgl (r:Range P H R Z) (a:Side P U R Z X) (b:Side P V R Z X)
  (h:16*(miss U V (linked X T)).card < U.card*V.card) :
  ∃ U'⊆U, ∃ V'⊆V,U.card≤2*U'.card∧V.card≤2*V'.card ∧
   Links (U'.image X) (V'.image X) T (R/Z^3):=by
 have hz:=r.zpos
 obtain ⟨U',hu,V',hv,h₀,h₁,h₂,h₃⟩:=qgd h
 refine ⟨_,hu,_,hv,h₀,h₁,⟨?_,?_⟩⟩
 ·intro i hi j hj
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  obtain ⟨y,hy,rfl⟩:=kg.mp hj
  obtain ⟨J,hJ,hs,he⟩:=h₂ x hx y hy
  refine ⟨J.image X,(div_le_iff₀' (by positivity)).mpr (b.many r hJ hs),?_⟩
  intro k hk
  obtain ⟨z,hz,rfl⟩:=kg.mp hk
  exact he _ hz
 ·intro i hi
  obtain ⟨y,hy,rfl⟩:=kg.mp hi
  obtain ⟨J,hJ,hs,he⟩:=h₃ y hy
  refine ⟨J.image X,image_mono _ hJ,
   (div_le_iff₀' (by positivity)).mpr (a.many r (hJ.trans hu) hs),?_⟩
  intro k hk
  obtain ⟨x,hx,rfl⟩:=kg.mp hk
  exact he _ hx
end qa.Local
namespace qa.Local
open qb
variable {Z T R:ℝ} {p:qc} {D E:Finset qc} {ι:Type*} [DecidableEq ι]
variable [AddCommGroup ι] {D E T:Finset ι} {M:ℝ}
lemma Links.qfv (h:Links D E T M) :
  ((D-D).card:ℝ)*M≤(T.card:ℝ)*T.card:=by
 rw [←Nat.cast_mul,←card_product]
 apply qbI (f:=fun p=>p.1-p.2)
 intro i hi
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hi
 obtain ⟨J,hJ,he⟩:=h.pair _ ha _ hb
 apply hJ.trans
 apply ki.mpr
 apply card_le_card_of_injOn (fun y=>(a+y,b+y))
 ·exact fun y hy=>kc.mpr ⟨kn.mpr (he _ hy),add_sub_add_right_eq_sub ..⟩
 ·exact fun _ _ _ _ e=>add_left_cancel (congrArg Prod.fst e)
lemma Links.sums (h:Links D E T M) :
  ((E+D).card:ℝ)*M≤(T.card:ℝ)*(D-D).card:=by
 rw [←Nat.cast_mul,←card_product]
 apply qbI (f:=fun p=>p.1+p.2)
 intro i hi
 obtain ⟨b,hb,a,ha,rfl⟩:=mem_add.mp hi
 obtain ⟨J,hJ,hJ',he⟩:=h.cross _ hb
 apply hJ'.trans
 apply ki.mpr
 apply card_le_card_of_injOn (fun x=>(x+b,a-x))
 ·exact fun x hx=>kc.mpr
   ⟨kn.mpr ⟨he x hx,sub_mem_sub ha (hJ hx)⟩,show x+b+(a-x)=b+a by abel⟩
 ·exact fun _ _ _ _ e=>add_right_cancel (congrArg Prod.fst e)
set_option maxHeartbeats 1800000 in
lemma Links.qhl (h:Links D E T (R/Z^3))
  (hr:0 < R) (hz:2≤ Z) (ht:(T.card:ℝ)≤ R*Z^25) (hd:R≤ Z^3*D.card) :
  (((D ∪ E)-(D ∪ E)).card:ℝ)≤ R*Z^279:=by
 have hp:0 < Z:=by linarith
 have hl:R≤ Z^3*(R/Z^3):=(mul_div_cancel₀ R (by positivity:Z^3≠0)).symm.le
 have h₀:((D-D).card:ℝ)≤ R*Z^53:=
  qaK hr hp (ke _) (ke _) hl ht ht h.qfv
 have h₁:((E+D).card:ℝ)≤ R*Z^81:=
  qaK hr hp (ke _) (ke _) hl ht h₀ h.sums
 have h₂:((E-D).card:ℝ)≤ R*Z^137:=by
  apply qaK (i:=81) (j:=53) hr hp (ke _) (ke _) hd h₁ h₀
  exact_mod_cast ruzsa_triangle_inequality_sub_add_sub E D D
 have h₃:(((D ∪ E)-D).card:ℝ)≤ R*Z^138:=by
  rw [union_sub]
  apply (ki.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add,pow_succ Z 137]
  have hx:=ka (pow_le_pow_right₀ (by linarith:1≤ Z)
   (show (53:ℕ)≤137 by decide)) hr.le
  linarith only [h₀,h₂,hx,ka hz (by positivity:0≤ R*Z^137)]
 apply qaK (i:=138) (j:=138) hr hp (ke _) (ke _) hd h₃ h₃
 exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub (D ∪ E) D (D ∪ E)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T R:ℝ} {z:qd} {D E:Finset qc} {A:Finset qd} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q d:ℝ} [AddCommGroup ι] {X:ℂ→ι} {U₀ V₀:Finset ℂ} {T:Finset ι}
def qx (P:Finset ℂ) (H:ℝ) (D:Finset qc) (X:ℂ→ι)
  (I:Finset α) (F:α→ Finset qc):=
 ∀ i∈I, ∀ A:Finset qd,Both P H A→(∀ z∈A,z.1∈D) →
  (∀ z∈A,z.2∈F i) → ∃ Y:ℂ→ι,Nonempty (ja A X Y)
lemma qx.aligned (h:qx P H D X I F):vq P H D X I F:=by
 intro i hi A a hs ht
 obtain ⟨Y,⟨b⟩⟩:=h i hi A a hs ht
 exact ⟨Y,b.link a.direct.all⟩
set_option maxHeartbeats 1800000 in
lemma Tests.popular (r:qi P C H) (h:Range P H R Z)
  (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:qx P H (U ×ˢ V) X I F)
  (hk:R*Z≤ K) (hq:8≤ Q) (hc:352*Z⁻¹*scale P C≤ d)
  (u:U₀⊆U) (v:V₀⊆V)
  (hu:(U.card:ℝ)≤2*U₀.card) (hv:(V.card:ℝ)≤2*V₀.card)
  (a:Side P U₀ R Z X) (b:Side P V₀ R Z X) :
  16*(miss U₀ V₀ (linked X (Local.popular (U₀.image X) (V₀.image X) (R/Z^23)))).card <
   U₀.card*V₀.card:=by
 let T:=Local.popular (U₀.image X) (V₀.image X) (R/Z^23)
 let E:=miss U₀ V₀ (linked X T)
 have hs:E⊆U ×ˢ V:=(kh ..).trans (product_subset_product u v)
 have ht:Tiled E K:=by
  convert (Tiled.qdY (U:=U₀) (V:=V₀) X
   (fun i y => ¬ (i+X y∈T))).mono ((a.support h).trans hk) using 1
  ext t
  simp only [E,miss,kc,linked]
  refine @kc _ (fun t:qc=>X t.1+X t.2 ∉ T) ?_ (U₀ ×ˢ V₀) t
 by_contra! hn
 have he:(U₀.card:ℝ)*V₀.card≤16*E.card:=by exact_mod_cast hn
 have ha:((U ×ˢ V).card:ℝ)≤ Q^2*E.card:=by
  rw [card_product,Nat.cast_mul]
  have hh:=kJ hu hv (ke _) (by positivity)
  linarith only [hh,he,kb
   (kr (by norm_num) hq 2) (ke (α:=ℝ) E.card)]
 obtain ⟨i,hi,A,ha,hl,hr,hd⟩:=test _ hs ht ha
 obtain ⟨Y,⟨c⟩⟩:=hb i hi A ha (fun _ hz=>hs (hl _ hz)) hr
 have hz:=h.zpos
 have hR:=h.pos
 have hv (z) (hz:z∈A):=kn.mp (kc.mp (hl z hz)).1
 apply hd.not_ge
 apply kj _ hc
 exact h.qaV r ha (c.link ha.direct.all)
  (fun _ hx=>a.bal _ (hv _ hx).1) (fun _ hx=>b.bal _ (hv _ hx).2) c.assigned
  (qgF (fun _ hx=>kf _ (hv _ hx).1)
   (fun _ hx=>kf _ (hv _ hx).2)
   (fun _ hx=>(kc.mp (hl _ hx)).2) (by positivity))
structure Patch (P U V:Finset ℂ) (R Z:ℝ) (X:ℂ→ι) (T:Finset ι):Prop where
 sub:U ∪ V⊆P
 used:(U ∪ V).image X⊆T
 lower:R≤ Z^3*T.card
 upper:(T.card:ℝ)≤ R*Z^2
 diff:((T-T).card:ℝ)≤ R*Z^279
 heavy : ∀ i∈T,balanced R Z P.card (freq P X i)
set_option maxHeartbeats 1800000 in
lemma Tests.patch (r:qi P C H) (h:Range P H R Z)
  (test:Tests P H K (Q^2) d (U ×ˢ V) I F)
  (hb:qx P H (U ×ˢ V) X I F)
  (hk:R*Z≤ K) (hq:8≤ Q) (hc:352*Z⁻¹*scale P C≤ d)
  (u:U₀⊆U) (v:V₀⊆V)
  (hu:(U.card:ℝ)≤2*U₀.card) (hv:(V.card:ℝ)≤2*V₀.card)
  (a:Side P U₀ R Z X) (b:Side P V₀ R Z X) :
  ∃ U'⊆U₀, ∃ V'⊆V₀,U₀.card≤2*U'.card∧V₀.card≤2*V'.card ∧
   Patch P U' V' R Z X ((U' ∪ V').image X):=by
 obtain ⟨D,hD,E,hE,hl,hr,hL⟩:=qgl h a b (test.popular r h hb hk hq hc u v hu hv a b)
 have h₀:=a.many h hD hl
 have hp:=h.pos
 have hz:=h.zpos
 refine ⟨D,hD,E,hE,hl,hr,union_subset (hD.trans a.sub) (hE.trans b.sub),Subset.rfl,?_,?_,?_,?_⟩
 ·apply h₀.trans
  gcongr
  exact subset_union_left
 ·rw [image_union]
  have h₁:=(ki.mpr (kk (image_mono X hD))).trans (a.support h)
  have h₂:=(ki.mpr (kk (image_mono X hE))).trans (b.support h)
  apply (ki.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  linarith only [h₁,h₂,ka h.base (by positivity:0≤ R*Z)]
 ·rw [image_union]
  exact hL.qhl hp h.base (qgA h (a.support h) (b.support h)) h₀
 ·intro i hi
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  exact (mem_union.mp hx).elim (fun he=>a.bal x (hD he)) (fun he=>b.bal x (hE he))
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {C H T B δ:ℝ} {p:qc} {z:qd} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {k:qc→α}
def capAt (U V:Finset ℂ) (X:ℂ→ι) (k:qc→α) (B:ℝ):=
 ∀ x∈U, ∀ y∈V,freq U (fun a=>(X a,k (a,y))) (X x,k (x,y))≤ B
lemma capAt.qgm {γ:Type*} [DecidableEq γ] {child:ℂ→γ}
  (hd : ∀ x∈U,freq U child (child x)≤ B)
  (hf : ∀ x∈U, ∀ z∈U, ∀ y∈V,X x=X z→ k (x,y)=k (z,y)→ child x=child z) :
  capAt U V X k B:=by
 intro x hx y hy
 apply kj _ (hd x hx)
 apply ki.mpr
 apply kk
 intro z hz
 obtain ⟨hz',he⟩:=kc.mp hz
 exact kc.mpr ⟨hz',hf _ hz' _ hx _ hy (congrArg Prod.fst he) (congrArg Prod.snd he)⟩
lemma capAt.small (h:capAt U V X k B) (hd:0≤ B) (Y:ℂ→κ) (i:(ι × κ) × α) :
  freq (U ×ˢ V) (joint X Y k) i≤ B*freq V Y i.1.2:=by
 have hpos:=qs U X i.1.1
 rw [kK]
 apply qg.jO (f:=Prod.snd) (I:=V.filter fun y=>Y y=i.1.2)
  _ le_rfl (by positivity)
 ·intro T ht e
  rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  ·simp only [card_empty,Nat.cast_zero]
   positivity
  obtain ⟨hm,hp'⟩:=kc.mp (ht hp)
  subst i
  apply kj _ (h _ (kn.mp hm).1 _ (kn.mp hm).2)
  apply ki.mpr
  apply card_le_card_of_injOn Prod.fst
  ·intro q hq
   obtain ⟨ha,hb⟩:=kc.mp (ht hq)
   have hy:=e q hq p hp
   refine kc.mpr ⟨(kn.mp ha).1,Prod.ext (congrArg (fun u=>u.1.1) hb) ?_⟩
   dsimp only
   rw [show (q.1,p.2)=q from Prod.ext rfl hy.symm]
   exact congrArg Prod.snd hb
  ·intro x hx y hy he
   exact Prod.ext he (e x hx y hy)
 ·intro p hp
  obtain ⟨ha,hb⟩:=kc.mp hp
  subst i
  exact kc.mpr ⟨(kn.mp ha).2,rfl⟩
lemma Route.light (b:Route G U V X Y k) (hg:g∈G)
  (hv:V⊆P) (d:capAt U V X k B)
  (hd:0≤δ) (hb:0≤ B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card) :
  let f:=joint X Y k
  ∑ i∈used U V f g, √(freq (U ×ˢ V) f i)≤δ*P.card:=by
 let I:=used U V (joint X Y k) g
 have ht : ∑ _∈I,B≤δ^2*P.card:=by
  rw [sum_const,kv]
  exact kj (kb (ki.mpr (b.rows hg)) hb) hc
 have hs:=qew (T:=I) (x:=fun _=>B)
  (y:=fun i=>freq V Y i.1.2) (fun _=>hb) (fun _=>qs ..)
  ht ((jZ I (b.qaq hg).2).trans (ki.mpr (kk hv)))
 rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,kp,Real.mul_self_sqrt (ke _)] at hs
 exact kj (kq fun _ _=>Real.sqrt_le_sqrt (d.small hb Y _)) hs
lemma Route.absolute (r:qi P C H) (hG : ∀ g∈G,qz P H g)
  (hu:U⊆P) (hv:V⊆P) (b:Route G U V X Y k) (d:capAt U V X k B)
  (hb:0≤ B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card)
  (hd:0≤δ) (hd':2*δ≤1)
  (hl:2*((U.image X).card:ℝ)≤δ*H) :
  ∑ g∈G,pop (U ×ˢ V) g^2≤128*δ*scale P C:=by
 let f:=joint X Y k
 have hi (g) (_:g∈G):used U V f g⊆(U ×ˢ V).image f:=
  image_mono _ (kh ..)
 have he (g):pop (part (U ×ˢ V) f (used U V f g)) g=pop (U ×ˢ V) g:=by
  unfold pop
  congr 2
  ext p
  simp only [qr,part,kc]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,kf f (qr.mpr h)⟩,h.2⟩⟩
 simp_rw [←he]
 rw [show 128*δ=64*(2*δ) by ring]
 apply qdj r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
  _ _ hi _ (by positivity) hd'
 intro g hg
 exact qhr r (b.light hg hv d hd hb hc)
  ((ka (ki.mpr (b.rows hg)) (by norm_num:(0:ℝ)≤2)).trans hl)
lemma Route.endpoint {f:qd→ qc}
  (r:qi P C H) (a:Good P H A)
  (hu:U⊆P) (hv:V⊆P) (hf : ∀ z∈A,f z∈U ×ˢ V)
  (b:Route (A.image ofPair) U V X Y k) (d:capAt U V X k B)
  (hb:0≤ B) (hc:((U.image X).card:ℝ)*B≤δ^2*P.card)
  (hd:0≤δ) (hd':2*δ≤1)
  (hl:2*((U.image X).card:ℝ)≤δ*H) :
  js P C A f δ:=
 ⟨_,hf,b.absolute r a.jP hu hv d hb hc hd hd' hl⟩
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {C H B s δ:ℝ} {p:qc} {z:qd} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] {X Y:ℂ→ι} {φ:qb→ι ≃+ ι} [AddCommGroup κ] [AddCommGroup α] {pr:ι →+ κ} {q:ι →+ α}
def qA (G:Finset qb) (U V:Finset ℂ) (X Y:ℂ→ι) (φ:qb→ι ≃+ ι):=
 ∀ g∈G, ∀ x∈U,g.act x∈V → ∀ y∈U,g.act y∈V →
  Y (g.act x) - Y (g.act y)=φ g (X x-X y)
def keeps (s:ι ≃+ ι) (pr:ι →+ κ):=
 ∀ x,pr (s x)=0 ↔ pr x=0
def agrees (pr:ι →+ κ) (q:ι →+ α) (s t:ι ≃+ ι):=
 ∀ x,pr x=0→ q (s x)=q (t x)
def digit (X Y:ℂ→ι) (q:ι →+ α) (s:ι ≃+ ι) (p:qc):=
 q (Y p.2) - q (s (X p.1))
lemma qA.route (h:qA G U V X Y φ) (s:ι ≃+ ι)
  (hk : ∀ g∈G,keeps (φ g) pr) (hd : ∀ g∈G,agrees pr q (φ g) s) :
  Route G U V (pr ∘ X) (pr ∘ Y) (digit X Y q s):=by
 constructor
 ·intro g hg x hx hx' y hy hy'
  simp only [Function.comp_apply]
  rw [←sub_eq_zero (a:=pr (Y _)),←map_sub,h _ hg _ hx hx' _ hy hy',hk _ hg,map_sub,sub_eq_zero]
 ·intro g hg x hx hx' y hy hy' he
  have ht:=hd _ hg (X x-X y) (by rw [map_sub,sub_eq_zero]; exact he)
  rw [←h _ hg _ hx hx' _ hy hy',map_sub,map_sub s,map_sub] at ht
  unfold digit
  dsimp only
  linear_combination (norm:=abel) ht
lemma capAt.qfw {s:ι ≃+ ι} (hs:keeps s q)
  (hd : ∀ x∈U,freq U (q ∘ X) (q (X x))≤ B) :
  capAt U V (pr ∘ X) (digit X Y q s) B:=by
 apply capAt.qgm (child:=q ∘ X) hd
 intro x hx z hz y hy _ he
 unfold digit at he
 dsimp only at he ⊢
 rw [sub_right_inj,←sub_eq_zero,←map_sub,←map_sub,hs] at he
 exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)
structure qW (P U:Finset ℂ) (H δ:ℝ) (X:ℂ→ι) (pr:ι →+ κ)
  (q:ι →+ α):Prop where
 small:2*((U.image (pr ∘ X)).card:ℝ)≤δ*H
 thin : ∀ x∈U,((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x))≤δ^2*P.card
lemma qW.cost {f:qd→ qc}
  (r:qi P C H) (a:Good P H A)
  (hu:U⊆P) (hv:V⊆P) (hf : ∀ z∈A,f z∈U ×ˢ V)
  (h:qA (A.image ofPair) U V X Y φ)
  {s:ι ≃+ ι} (hs:keeps s q)
  (hk : ∀ g∈A.image ofPair,keeps (φ g) pr)
  (ha : ∀ g∈A.image ofPair,agrees pr q (φ g) s)
  (w:qW P U H δ X pr q) (hd:0≤δ) (hd':2*δ≤1) :
  js P C A f δ:=by
 rcases U.eq_empty_or_nonempty with hu'|hu'
 ·have he:A = ∅:=eq_empty_of_forall_notMem fun z hz=>by
   have hh:=hf z hz
   simp [hu'] at hh
  refine ⟨∅,by simp [he],?_⟩
  have:=qw P r.pos
  simp only [he,image_empty,sum_empty]; positivity
 obtain ⟨x,hx,he⟩:=U.exists_max_image (fun x=>freq U (q ∘ X) (q (X x))) hu'
 exact (h.route s hk ha).endpoint r a hu hv hf (capAt.qfw hs he)
  (qs ..) (w.thin _ hx) hd hd' w.small
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T B δ:ℝ} {z:qd} {D E:Finset qc} {A:Finset qd} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X:ℂ→ι} {Y:ℂ→κ} {tag:qb→α} {N:ℝ}
def qQ (A:Finset qd) (X:ℂ→ι) (Y:ℂ→κ) (tag:qb→α):=
 ∀ z∈A, ∀ w∈A,X z.1.1=X w.1.1→ X z.1.2=X w.1.2 →
  Y z.2.1=Y w.2.1→ Y z.2.2=Y w.2.2→ tag (ofPair z)=tag (ofPair w)
def weighty (P:Finset ℂ) (X:ℂ→ι) (N:ℝ) (x:ℂ):=
 (P.card:ℝ)≤ loads P X x*N
def occupied (P:Finset ℂ) (X:ℂ→ι) (N:ℝ):=
 (P.image X).filter fun i=>(P.card:ℝ)≤ freq P X i*N
lemma jl (hn:0 < P.card) (X:ℂ→ι) (hN:0≤ N) :
  ((occupied P X N).card:ℝ)≤ N:=
 ve (kw.mpr hn) le_rfl hN (fun _ hi=>(kc.mp hi).2)
lemma weighty.mem {x:ℂ} (h:weighty P X N x) (hx:x∈P) :
  X x∈occupied P X N:=kc.mpr ⟨kf _ hx,h⟩
lemma weighty.mono {x:ℂ} (h:weighty P X N x) (he:N≤ B) :
  weighty P X B x:=
 kj h (ka he (qs ..))
set_option maxHeartbeats 1800000 in
lemma codes (hn:0 < P.card) (a:A⊆qb.all P)
  (t:qQ A X Y tag) (hN:0≤ N)
  (hf : ∀ z∈A,weighty P X N z.1.1∧weighty P X N z.1.2 ∧
   weighty P Y N z.2.1∧weighty P Y N z.2.2) :
  ((A.image fun z=>tag (ofPair z)).card:ℝ)≤ N^4:=by
 let f:=fun z:qd=>((X z.1.1,X z.1.2),(Y z.2.1,Y z.2.2))
 let U:=occupied P X N
 let V:=occupied P Y N
 have hh:A.image f⊆(U ×ˢ U) ×ˢ (V ×ˢ V):=by
  apply image_subset_iff.mpr
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩:=hf z hz
  obtain ⟨hs,ht,_⟩:=qm.mp (a hz)
  obtain ⟨hs₁,hs₂,-⟩:=ku.mp hs
  obtain ⟨ht₁,ht₂,-⟩:=ku.mp ht
  exact kn.mpr ⟨kn.mpr ⟨h₁.mem hs₁,h₂.mem hs₂⟩,
   kn.mpr ⟨h₃.mem ht₁,h₄.mem ht₂⟩⟩
 have hx:((A.image f).card:ℝ)≤ N^4:=by
  apply (ki.mpr (kk hh)).trans
  simp only [card_product,Nat.cast_mul]
  rw [show N^4=N*N*(N*N) by ring]
  have:=jl hn X hN
  have:=jl hn Y hN
  exact kJ (kJ (jl hn X hN) (jl hn X hN)
   (ke _) hN) (kJ (jl hn Y hN) (jl hn Y hN)
   (ke _) hN) (by positivity) (by positivity)
 rw [←mul_one (N^4)]
 apply qg.qaP _ hx zero_le_one
 intro T ht he
 suffices (T.image fun z=>tag (ofPair z)).card≤1 by exact_mod_cast this
 apply card_le_one.mpr
 intro i hi j hj
 obtain ⟨z,hz,rfl⟩:=kg.mp hi
 obtain ⟨w,hw,rfl⟩:=kg.mp hj
 have e:=he z hz w hw
 simp only [f,Prod.mk.injEq] at e
 exact t _ (ht hz) _ (ht hw) e.1.1 e.1.2 e.2.1 e.2.2
lemma weighty.alloc {x:ℂ} (h:weighty P X N x) (h₀:2*N*Z^2≤ H) :
  2*P.card*Z^2≤ H*loads P X x:=by
 linarith only [kb (show (P.card:ℝ)≤ loads P X x*N from h)
  (sq_nonneg Z),kb h₀ (show 0≤ loads P X x from qs ..)]
lemma weighty.fit {x y:ℂ} (h:weighty P X N x) (hN:0≤ N)
  (e:vE Z (loads P X x) (loads P Y y)) :
  weighty P Y (N*Z^4) y:=by
 unfold weighty at *
 linarith only [h,kb e.1 hN]
lemma weighty.move {x y:ℂ} (r:qi P C H)
  (h:weighty P X N x) (hN:0≤ N) (h₀:2*N*Z^2≤ H)
  (e:shield P H Z (loads P X x) (loads P Y y)) :
  weighty P Y (N*Z^4) y:=
 h.fit hN (e ((h.alloc h₀).trans (ka
  (le_add_of_nonneg_right (qs ..)) (by linarith [r.size]:0≤ H))))
lemma shield.symm {a b:ℝ} (h:shield P H Z a b):shield P H Z b a:=by
 intro he
 rw [add_comm] at he
 exact ⟨(h he).2,(h he).1⟩
set_option maxHeartbeats 1800000 in
lemma qha (r:qi P C H) (a:Both P H A) (b:Link A X Y)
  (t:qQ A X Y tag) (hz:2≤ Z) (hN:0≤ N)
  (h₀:2*N*Z^6≤ H) (hs : ∀ z∈A,weighty P X N z.1.1) :
  ∃ F⊆A,(A.card:ℝ)≤ F.card+192*Z⁻¹*scale P C ∧
   ((F.image fun z=>tag (ofPair z)).card:ℝ)≤(N*Z^8)^4:=by
 have hp:0 < Z:=by linarith
 have h₁:2*N*Z^2≤ H:=kj (by gcongr; linarith; norm_num) h₀
 have h₂:2*(N*Z^4)*Z^2≤ H:=by linarith only [h₀]
 have h₃:N≤ N*Z^8:=le_mul_of_one_le_right hN (kF (by linarith))
 have h₄:N*Z^4≤ N*Z^8:=by gcongr; linarith; norm_num
 obtain ⟨D,hd,he,he'⟩:=retain (protect P H Z X Y) (F:=A)
  (d:=64*Z⁻¹*scale P C) fun _ hs =>
   vM r (a.direct.mono hs) (b.direct.mono hs) hz
 obtain ⟨E,ht,hf,hf'⟩:=qaX (F:=D) vK (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>vM r
   (a.other.mono (hs.trans (image_mono _ hd))) (b.other.mono (hs.trans (image_mono _ hd))) hz
 obtain ⟨F,hu,hg,hg'⟩:=qaX (F:=E) Cells.qaO (protect P H Z X Y)
  (d:=64*Z⁻¹*scale P C) fun _ hs=>vM r
   (a.flip.mono (hs.trans (image_mono _ (ht.trans hd))))
   (b.flip.mono (hs.trans (image_mono _ (ht.trans hd)))) hz
 have hv:=hu.trans (ht.trans hd)
 refine ⟨F,hv,by linarith only [he',hf',hg'],?_⟩
 apply codes r.nonempty (hv.trans a.direct.all)
  (show qQ F X Y tag from fun _ h _ h'=>t _ (hv h) _ (hv h')) (by positivity)
 intro z hz
 have hx:=hs _ (hv hz)
 have hh:weighty P Y (N*Z^4) z.2.1:=hx.move r hN h₁ (he _ (ht (hu hz)))
 have hi:weighty P Y (N*Z^4) z.2.2:=hx.move r hN h₁ (hf _ (hu hz))
 refine ⟨hx.mono h₃,?_,hh.mono h₄,hi.mono h₄⟩
 rw [show N*Z^8=N*Z^4*Z^4 by ring]
 exact hh.move r (by positivity) h₂ (shield.symm (hg _ hz))
lemma qdC (r:qi P C H) (a:Both P H A) (b:Link A X Y)
  (t:qQ A X Y tag) (hz:2≤ Z) (hN:0≤ N)
  (h₀:2*N*Z^6≤ H) (hs : ∀ z∈A,weighty P X N z.1.1)
  (hd:0≤δ)
  (hm : ∀ F⊆A,(∀ z∈F, ∀ w∈F,tag (ofPair z)=tag (ofPair w)) →
   (F.card:ℝ)≤δ) :
  (A.card:ℝ)≤(N*Z^8)^4*δ+192*Z⁻¹*scale P C:=by
 obtain ⟨F,hF,h₁,h₂⟩:=qha r a b t hz hN h₀ hs
 exact h₁.trans (ko (qg.jO (f:=fun z=>tag (ofPair z))
  (fun _ hx=>kf (fun z=>tag (ofPair z)) hx) h₂ hd (fun _ he=>hm _ (he.trans hF))) le_rfl)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B:ℝ} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
def jd (P:Finset ℂ) (C Z:ℝ):=1024*Z⁻¹*scale P C
structure Bed (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset qc)
  (C H K Q Z:ℝ):Prop extends qi P C H where
 side₁:U⊆P
 side₂:V⊆P
 base:1024≤ Z
 broad:256≤ Q
 big₁:2*(P.card:ℝ)≤ Z*U.card
 big₂:2*(P.card:ℝ)≤ Z*V.card
 room:K^2≤ H
 cap:K≤ P.card
 tests:Tests P H K (Q^2) (jd P C Z) (U ×ˢ V) I F
structure Room (K Z B:ℝ):Prop where
 base:1024≤ Z
 large:Z^1000≤ B
 space:B^512≤ K
lemma Room.zpos (h:Room K Z B):0 < Z:=by linarith [h.base]
lemma Room.pow (h:Room K Z B) {i:ℕ} (hi:i≤1000):Z^i≤ B:=
 (pow_le_pow_right₀ (by linarith [h.base]:1≤ Z) hi).trans h.large
lemma Room.ge (h:Room K Z B):Z≤ B:=by simpa using h.pow (i:=1) (by decide)
lemma Room.bpos (h:Room K Z B):0 < B:=h.zpos.trans_le h.ge
lemma Room.ble (h:Room K Z B):1024≤ B:=h.base.trans h.ge
lemma Room.out (h:Room K Z B) {i:ℕ} (hi:i≤512):B^i≤ K:=
 (pow_le_pow_right₀ (by linarith [h.ble]:1≤ B) hi).trans h.space
lemma Room.top (h:Room K Z B):B≤ K:=by simpa using h.out (i:=1) (by decide)
lemma Room.kpos (h:Room K Z B):0 < K:=h.bpos.trans_le h.top
variable (a:Bed P U V I F C H K Q Z)
lemma Bed.zpos (a:Bed P U V I F C H K Q Z):0 < Z:=by linarith [a.base]
lemma Bed.npos (a:Bed P U V I F C H K Q Z):(0:ℝ) < P.card:=
 kw.mpr a.nonempty
lemma Bed.first (a:Bed P U V I F C H K Q Z):U.Nonempty:=by
 apply card_pos.mp
 exact kw.mp (pos_of_mul_pos_right
  ((by linarith [a.npos]:(0:ℝ) < 2*P.card).trans_le a.big₁) a.zpos.le)
lemma Bed.large (a:Bed P U V I F C H K Q Z) (h:Room K Z B) :
  K≤ H:=(le_self_pow₀ (by linarith [h.ble,h.top]:1≤ K) (by decide)).trans a.room
lemma Bed.lowCost (a:Bed P U V I F C H K Q Z) {M:ℝ} (hm:M≤1024) :
  M*Z⁻¹*scale P C≤ jd P C Z:=
 kb (kb hm
  (inv_nonneg.mpr a.zpos.le)) (qw P a.pos)
lemma Bed.mass (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {X:ℂ→ι} {v:ℝ} (hb:vq P H (U ×ˢ V) X I F)
  (hv:qN U (loads P X) v) (hm:(P.card:ℝ)*Z^16≤ K*v) :
  Most U Q 2 (fun x=>Band (Z^16) v (loads P X x)) ∧
  Most V Q 2 (fun x=>Band (Z^16) v (loads P X x)):=by
 have hz:=h.zpos
 have hp:0 < v:=pos_of_mul_pos_right
  ((kD a.npos (pow_pos hz 16)).trans_le hm) h.kpos.le
 have hh:=a.tests.hits a.toqi hb (by linarith [a.base]) (a.lowCost (by norm_num))
  (by linarith [h.ble,h.top]) (by linarith [a.broad])
 apply hh.bands (by linarith [a.size]) (by linarith [a.base]) (by linarith [a.broad]) hv
 apply kj _ (hm.trans (kb (a.large h) hp.le))
 rw [show (16:ℕ)=2+14 by decide,pow_add,←kp]
 have:2≤ Z^2:=by nlinarith [a.base]
 linarith only [kb this (by positivity:0≤ P.card*Z^14)]
lemma Bed.fire (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {U' V':Finset ℂ} (hu:U'⊆U) (hv:V'⊆V)
  (hs:U.card≤256*U'.card) (ht:V.card≤256*V'.card) :
  ∃ i∈I,Many P H (jd P C Z) (U' ×ˢ V') (F i):=by
 apply a.tests _ (product_subset_product hu hv) ((Tiled.rect _ _).mono (by linarith [h.ble,h.top]))
 have h₁:(U.card:ℝ)≤256*U'.card:=by exact_mod_cast hs
 have h₂:(V.card:ℝ)≤256*V'.card:=by exact_mod_cast ht
 rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
 exact kJ (h₁.trans (kb a.broad (ke _)))
  (h₂.trans (kb a.broad (ke _))) (ke _)
  (kC (by linarith [a.broad]) (ke _))
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B δ:ℝ} {z:qd} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y:ℂ→ι} {pr q:ι →+ κ} {φ:qb→ι ≃+ ι} {N:ℝ}
lemma qA.mono (h:qA G U V X Y φ) {G':Finset qb} {U' V':Finset ℂ}
  (hg:G'⊆G) (hu:U'⊆U) (hv:V'⊆V):qA G' U' V' X Y φ:=
 fun _ g _ x h₁ _ y h₂=>h _ (hg g) _ (hu x) (hv h₁) _ (hu y) (hv h₂)
lemma qW.fixed (r:qi P C H) (a:Good P H A) (w:qW P U H (δ^2) X pr q)
  (hu:U⊆P) (hf : ∀ z∈A,z.1.1∈U)
  (h:qA (A.image ofPair) U P X Y φ)
  (hk : ∀ g∈A.image ofPair,keeps (φ g) pr)
  (hk' : ∀ g∈A.image ofPair,keeps (φ g) q)
  (ha : ∀ z∈A, ∀ y∈A,agrees pr q (φ (ofPair z)) (φ (ofPair y)))
  (hd:0≤δ) (hd':2*δ^2≤1) :
  (A.card:ℝ)≤128*δ*scale P C:=by
 rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
 ·have:=qw P r.pos
  simp only [card_empty,Nat.cast_zero]; positivity
 apply qcM r a _ hd
 apply w.cost (f:=left) r a hu Subset.rfl
  (fun _ hz=>kn.mpr ⟨hf _ hz,(a.sides.inside _ hz).2⟩)
  h (hk' _ (kf _ hy)) hk _ (sq_nonneg _) hd'
 intro g hg
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact ha _ hz _ hy
variable {X₀ Y₀:ℂ→κ} {tag:qb→α}
lemma qW.tagged (r:qi P C H) (a:Both P H A) (w:qW P U H (δ^2) X pr q)
  (hu:U⊆P) (hf : ∀ z∈A,z.1.1∈U)
  (h:qA (A.image ofPair) U P X Y φ)
  (hk : ∀ g∈A.image ofPair,keeps (φ g) pr)
  (hk' : ∀ g∈A.image ofPair,keeps (φ g) q)
  (b:Link A X₀ Y₀) (t:qQ A X₀ Y₀ tag)
  (ha : ∀ z∈A, ∀ y∈A,tag (ofPair z)=tag (ofPair y) →
   agrees pr q (φ (ofPair z)) (φ (ofPair y)))
  (hz:2≤ Z) (hN:0≤ N) (h₀:2*N*Z^6≤ H)
  (hs : ∀ z∈A,weighty P X₀ N z.1.1)
  (hd:0≤δ) (hd':2*δ^2≤1) :
  (A.card:ℝ)≤(N*Z^8)^4*(128*δ*scale P C)+192*Z⁻¹*scale P C:=by
 have:=qw P r.pos
 apply qdC r a b t hz hN h₀ hs (by positivity)
 intro F hF he
 have hh:=image_mono ofPair hF
 exact w.fixed r (a.direct.mono hF) hu (fun _ hz=>hf _ (hF hz))
  (h.mono hh Subset.rfl Subset.rfl) (fun _ hg=>hk _ (hh hg))
  (fun _ hg=>hk' _ (hh hg)) (fun _ hx _ hy=>ha _ (hF hx) _ (hF hy) (he _ hx _ hy)) hd hd'
structure qH (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset qc)
  (H B:ℝ) (X:ℕ→ℂ→ι) (pr:ι →+ ι):Prop where
 step : ∀ m,pr ∘ X (m+1)=X m
 first:((U.image (X 1)).card:ℝ)≤ B
 deep : ∀ᶠ m:ℕ in Filter.atTop,Set.InjOn (X m) (P:Set ℂ)
 align : ∀ m,vq P H (U ×ˢ V) (X m) I F
 angles : ∀ i∈I, ∀ A:Finset qd,Both P H A→(∀ z∈A,z.1∈U ×ˢ V) →
  (∀ z∈A,z.2∈F i) → ∀ m:ℕ, ∃ (Y W:ℂ→ι) (φ:qb→ι ≃+ ι)
   (tag:qb→ι→ι),Link A (X 1) Y∧qQ A (X 1) Y tag ∧
   qA (A.image ofPair) U P (X (m+1)) W φ ∧
   (∀ g∈A.image ofPair,keeps (φ g) pr) ∧
   ∀ z∈A, ∀ y∈A,tag (ofPair z)=tag (ofPair y) →
     agrees pr (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair y))
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B:ℝ} {p:qc} {z:qd} {E:Finset qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable {N:ℝ} {X:ℂ→ι}
lemma qaY (hu:U⊆P) (hn:0≤ N)
  (he : ∀ x∈U,loads P X x*N≤ B) :
  (U.card:ℝ)*N≤(U.image X).card*B:=by
 rw [←vk (show ∀ x∈U,X x∈U.image X from fun _ h=>kf _ h),
  sum_mul,←kv,←sum_const]
 apply kq
 intro i hi
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 exact kj (kb
  (ki.mpr (kk (filter_subset_filter _ hu))) hn) (he _ hx)
lemma Bed.qgc (a:Bed P U V I F C H K Q Z) (hn:0 < N)
  (he:8*Z*(U.image X).card≤ N):Most U 16 1 (weighty P X N):=by
 intro E hE hh
 have hz:=a.zpos
 have hc:=qaY (X:=X) (hE.trans a.side₁) hn.le
  (B:=P.card) (fun _ h=>le_of_not_ge (hh _ h))
 have ht:=ki (α:=ℝ) |>.mpr (kk (image_mono X hE))
 rw [one_mul]
 apply ky _ hn
 linarith only [hc,kb a.big₁ (ke (α:=ℝ) (U.image X).card),
  kb he (ke (α:=ℝ) U.card),
  kb ht (ke (α:=ℝ) P.card)]
lemma Bed.qgg (a:Bed P U V I F C H K Q Z) {v:ℝ}
  (he:Most U 16 1 (weighty P X N)) (hn:0≤ N)
  (hv:qN U (loads P X) v):(P.card:ℝ)≤ v*N:=by
 by_contra! hs
 have hh:=he _ (kh (fun i=>loads P X i≤ v) U)
  (fun _ hx=>not_le.mpr (lt_of_le_of_lt (kb (kc.mp hx).2 hn) hs))
 have:=kw (α:=ℝ) |>.mpr (card_pos.mpr a.first)
 linarith only [hv.below,hh,this]
variable [AddCommGroup ι] {X:ℕ→ℂ→ι} {pr:ι →+ ι}
lemma qH.light (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr):Most U 16 1 (weighty P (X 1) (B^2)):=by
 have hp:=h.bpos
 apply a.qgc (by positivity)
 rw [sq B]
 exact kJ ((by linarith [h.base,ka h.base h.zpos.le]:8*Z≤ Z^2).trans
  (h.pow (by decide))) l.first (ke _) hp.le
set_option maxHeartbeats 1800000 in
lemma qH.last (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr) :
  ∃ m:ℕ,1≤ m ∧ ∃ v w:ℝ,qN U (loads P (X m)) v ∧
   qN U (loads P (X (m+1))) w∧(P.card:ℝ)≤ v*B^256∧w*B^256 < P.card:=by
 have hp:=h.bpos
 let p:=fun m => ∃ v,qN U (loads P (X m)) v∧(P.card:ℝ)≤ v*B^256
 have h₁:p 1:=by
  obtain ⟨v,hv⟩:=qaN a.first (loads P (X 1))
  have hh:=a.qgg (l.light a h) (sq_nonneg _) hv
  have hv':0≤ v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hh) (by positivity)
  exact ⟨_,hv,hh.trans (ka (pow_le_pow_right₀
   (by linarith [h.ble]:1≤ B) (by decide)) hv')⟩
 have he : ∀ᶠ m:ℕ in Filter.atTop, ¬p m:=by
  filter_upwards [l.deep] with m hm
  rintro ⟨v,hv,hv'⟩
  obtain ⟨x,hx,rfl⟩:=kg.mp hv.value
  have ht:loads P (X m) x≤1:=by
   unfold loads freq
   rw [Nat.cast_le_one]
   exact card_le_one.mpr fun y hy z hz=>hm (kc.mp hy).1 (kc.mp hz).1
     ((kc.mp hy).2.trans (kc.mp hz).2.symm)
  have hh:B^256 < B^512:=
   pow_lt_pow_right₀ (by linarith [h.ble]) (by decide)
  linarith only [hv',hh,h.space,a.cap,kb ht (by positivity:0≤ B^256)]
 obtain ⟨m,hm,⟨v,hv,hv'⟩,hh⟩:=qig p h₁ he
 obtain ⟨w,hw⟩:=qaN a.first (loads P (X (m+1)))
 exact ⟨m,hm,v,w,hv,hw,hv',lt_of_not_ge fun ht=>hh ⟨_,hw,ht⟩⟩
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B:ℝ} {D E:Finset qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable {v w:ℝ} {m:ℕ} {U':Finset ℂ} {X:ℕ→ℂ→ι} [AddCommGroup ι] {pr:ι →+ ι}
lemma Bed.margin (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hv:(P.card:ℝ)≤ v*B^256):(P.card:ℝ)*Z^16≤ K*v:=by
 have hp:=h.bpos
 have h₀:0≤ v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hv) (by positivity)
 calc
  _≤ v*B^256*B:=kJ hv (h.pow (by decide)) (by positivity) (by positivity)
  _=B^257*v:=by rw [show (257:ℕ)=256+1 by decide,pow_succ]; ring
  _≤_:=kb (h.out (by decide)) h₀
set_option maxHeartbeats 1800000 in
lemma qH.qfX (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr) (hv:qN U (loads P (X m)) v)
  (hw:qN U (loads P (X (m+1))) w) (hx:(P.card:ℝ)≤ v*B^256)
  (hy:w*B^256 < P.card) (hz:(P.card:ℝ)≤ v*B^128) :
  ∃ D⊆U,U.card≤4*D.card∧(∀ x∈D,weighty P (X 1) (B^2) x) ∧
   (∀ x∈D,weighty P (X m) (B^129) x) ∧
   (∀ x∈D,loads P (X (m+1)) x*B^256≤ P.card):=by
 have hp:=h.bpos
 have hm:=(a.mass h (l.align _) hv (a.margin h hx)).1
 have ht:Most U 16 1 (weighty P (X m) (B^129)):=by
  intro D hd he
  have h₀:=hm D hd (by
   intro x hx' hb
   apply he _ hx'
   apply kj hz
   have h₁:=hb.1.trans (kb (h.pow (by decide))
     (show 0≤ loads P (X m) x from qs ..))
   rw [show (129:ℕ)=128+1 by decide,pow_succ]
   exact (kb h₁ (by positivity:0≤ B^128)).trans_eq (by ring))
  linarith only [h₀,kb a.broad (ke (α:=ℝ) D.card),
   ke (α:=ℝ) D.card]
 let E:=U.filter fun x=>loads P (X (m+1)) x≤ w
 let good:=fun x=>weighty P (X 1) (B^2) x∧weighty P (X m) (B^129) x
 let D:=E.filter good
 have h₁:D⊆U:=(kh ..).trans (kh ..)
 have h₂ (x) (hx:x∈D):good x:=(kc.mp hx).2
 refine ⟨D,h₁,?_,fun _ hx=>(h₂ _ hx).1,fun _ hx=>(h₂ _ hx).2,?_⟩
 ·have hh:=((l.light a h).inter ht) _ (sdiff_subset.trans (kh _ U):E \ D⊆U)
   fun x hx hg=>(mem_sdiff.mp hx).2 (kc.mpr ⟨(mem_sdiff.mp hx).1,hg⟩)
  have he:(U.card:ℝ)≤2*E.card:=hw.below
  have hd:=card_sdiff_add_card_eq_card (kh good E)
  have h₃:((E \ D).card:ℝ)+D.card=E.card:=by exact_mod_cast hd
  suffices (U.card:ℝ)≤4*D.card by exact_mod_cast this
  linarith only [hh,he,h₃,ke (α:=ℝ) U.card]
 ·intro x hx
  exact (kb (kc.mp (kc.mp hx).1).2
   (by positivity:0≤ B^256)).trans hy.le
set_option maxHeartbeats 1800000 in
lemma qH.window (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr) (hs:U'⊆U)
  (hx : ∀ x∈U',weighty P (X m) (B^129) x)
  (hy : ∀ x∈U',loads P (X (m+1)) x*B^256≤ P.card) :
  qW P U' H ((B^16)⁻¹^2) (X (m+1)) pr (AddMonoidHom.id ι):=by
 have hp:=h.bpos
 have hb:1≤ B:=by linarith [h.ble]
 have h₁:((U'.image (X m)).card:ℝ)≤ B^129:=by
  apply ve (f:=X m) a.npos le_rfl (by positivity)
  intro i hi
  obtain ⟨x,hh,rfl⟩:=kg.mp hi
  exact hx _ hh
 constructor <;> rw [l.step]
 ·rw [inv_pow,←pow_mul,le_inv_mul_iff₀ (by positivity)]
  calc
   _≤ B^32*(B*B^129):=by gcongr <;> norm_num <;> linarith [h.ble]
   _=B^162:=by ring
   _≤ H:=(h.out (by decide)).trans (a.large h)
 ·intro x h'
  have hv:freq U' ((AddMonoidHom.id ι) ∘ X (m+1)) ((AddMonoidHom.id ι) (X (m+1) x)) ≤
     loads P (X (m+1)) x:=by
   change freq U' (X (m+1)) _≤_
   exact ki.mpr (kk (filter_subset_filter _ (hs.trans a.side₁)))
  rw [←pow_mul,inv_pow,←pow_mul,le_inv_mul_iff₀ (by positivity)]
  apply kj _ (hy x h')
  apply kj (ka (kJ h₁ hv (qs ..)
   (by positivity)) (by positivity:0≤ B^(16*(2*2))))
  rw [←kp,←pow_add,kK _ (loads _ _ _)]
  exact ka (pow_le_pow_right₀ hb (by decide)) (qs ..)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B s:ℝ} {z:qd} {D:Finset qc} {A:Finset qd} {g:qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
lemma Room.cost (h:Room K Z B) (hs:0≤ s) :
  (B^2*Z^8)^4*(128*(B^16)⁻¹*s)+192*Z⁻¹*s≤1024*Z⁻¹*s:=by
 have hp:=h.bpos
 have hz:=h.zpos
 have he:(B^2*Z^8)^4*(B^16)⁻¹≤ Z⁻¹:=by
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) hz,one_mul]
  calc
   _≤(B^2*B)^4*B:=by
     have:Z^8≤ B:=h.pow (by decide)
     have:=h.ge
     gcongr
   _=B^13:=by ring
   _≤_:=pow_le_pow_right₀ (by linarith [h.ble]) (by decide)
 linarith only [kb he hs,kC (inv_nonneg.mpr hz.le) hs]
variable {m:ℕ} {v w:ℝ} {X:ℕ→ℂ→ι} [AddCommGroup ι] {pr:ι →+ ι}
set_option maxHeartbeats 1800000 in
lemma qH.smooth (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr) (hv:qN U (loads P (X m)) v)
  (hw:qN U (loads P (X (m+1))) w) (hx:(P.card:ℝ)≤ v*B^256)
  (hy:w*B^256 < P.card):v*B^128 < P.card:=by
 by_contra! hz
 obtain ⟨D,hd,h₁,h₂,h₃,h₄⟩:=l.qfX a h hv hw hx hy hz
 have hp:=h.bpos
 obtain ⟨i,hi,A,b,hs,ht,hA⟩:=a.fire h hd (show V⊆V from Subset.rfl) (by omega) (by omega)
 obtain ⟨Y,W,φ,t,hl,he,hf,hk,hh⟩:=l.angles _ hi A b
  (fun _ hz=>product_subset_product hd Subset.rfl (hs _ hz)) ht m
 have hf' (z) (hz:z∈A):=(kn.mp (hs z hz)).1
 have h₀:2*B^2*Z^6≤ H:=calc
  _≤ B*B^2*B:=by
   have:Z^6≤ B:=h.pow (by decide)
   have:2≤ B:=by linarith [h.ble]
   gcongr
  _=B^4:=by ring
  _≤_:=(h.out (by decide)).trans (a.large h)
 have hv':2*((B^16)⁻¹)^2≤1:=by
  rw [inv_pow,←div_eq_mul_inv,kL (by positivity),one_mul,←pow_mul]
  exact kj (by linarith [h.ble]:2≤ B)
   (le_self_pow₀ (by linarith [h.ble]) (by decide))
 have ht':=(l.window a h hd h₃ h₄).tagged a.toqi b (hd.trans a.side₁) hf'
  (hf.mono Subset.rfl hd Subset.rfl) hk
  (fun g _ x=>(map_eq_zero_iff (φ g) (φ g).injective)) hl he hh
  (by linarith [a.base]) (sq_nonneg B) h₀ (fun _ hz=>h₂ _ (hf' _ hz)) (by positivity) hv'
 exact hA.not_ge (ht'.trans (h.cost (qw P a.pos)))
def jY (P:Finset ℂ) (B:ℝ) (X:ℂ→ι) (x:ℂ):=
 weighty P X (B^257) x∧loads P X x*B^127≤ P.card
lemma qH.depth (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (l:qH P U V I F H B X pr) :
  ∃ m:ℕ,1≤ m∧Most U Q 2 (jY P B (X m)):=by
 obtain ⟨m,hm,v,w,hv,hw,hx,hy⟩:=l.last a h
 have h₀:=l.smooth a h hv hw hx hy
 have hp:=h.bpos
 have hz:=h.zpos
 have hv':0≤ v:=nonneg_of_mul_nonneg_left (a.npos.le.trans hx) (by positivity)
 refine ⟨_,hm,((a.mass h (l.align _) hv (a.margin h hx)).1).mono ?_⟩
 intro x _ hh
 have hn:0≤ loads P (X m) x:=qs ..
 constructor
 ·have ht:=hh.1.trans (kb (h.pow (by decide)) hn)
  apply kj hx
  exact (kb ht
   (by positivity:0≤ B^256)).trans_eq (by ring)
 ·have ht:=hh.2.trans (kb (h.pow (by decide)) hv')
  exact (kb ht
   (by positivity:0≤ B^127)).trans ((by ring:B*v*B^127=v*B^128).le.trans h₀.le)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T B:ℝ} {D:Finset qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable {N:ℝ} {X:ℂ→ι} {v:ℝ}
set_option maxHeartbeats 1800000 in
lemma Bed.qfV (a:Bed P U V I F C H K Q Z)
  (hv:qN U (loads P X) v)
  (h : ∃ D⊆U,4*(U \ D).card≤ U.card∧((D.image X).card:ℝ)≤ N) :
  (P.card:ℝ)≤2*Z*N*v:=by
 obtain ⟨D,hd,he,hh⟩:=h
 let T:=U.filter fun i=>loads P X i≤ v
 have ht:T⊆U:=kh ..
 have hs:T \ D⊆U \ D:=sdiff_subset_sdiff ht Subset.rfl
 have he':=kk hs
 have hl:(U.card:ℝ)≤4*(T ∩ D).card:=by
  have ht':U.card≤2*T.card:=by exact_mod_cast hv.below
  have hc:=card_sdiff_add_card_inter T D
  exact_mod_cast (show U.card≤4*(T ∩ D).card by omega)
 have hn:0≤ v:=by
  obtain ⟨x,hx,rfl⟩:=kg.mp hv.value
  exact qs ..
 have hp:=a.zpos
 have hc:=qaY (X:=X) ((inter_subset_left (s₂:=D)).trans (ht.trans a.side₁))
  (N:=1) zero_le_one (B:=v)
  (fun _ hx=>by rw [mul_one]; exact (kc.mp (mem_inter.mp hx).1).2)
 have hy:=(ki.mpr (kk (image_mono X (inter_subset_right (s₁:=T))))).trans hh
 rw [mul_one] at hc
 have h':=ka (hc.trans (kb hy hn))
  (by norm_num:(0:ℝ)≤4)
 linarith only [a.big₁,ka (hl.trans h') hp.le]
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B:ℝ} {D E:Finset qc} {G:Finset qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable {β:Type*} [Fintype β] [DecidableEq β] {G:β→ Type*} [∀ i,AddCommGroup (G i)] [∀ i,DecidableEq (G i)] {X:ℂ → ∀ i,G i}
set_option maxHeartbeats 1800000 in
lemma qfW (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  {Y:ℂ→ι} (hY:Most U Q 2 (jY P B Y))
  {D:Finset ℂ} (hd:D⊆U) (he:U.card≤4*D.card) :
  B^125≤(D.image Y).card:=by
 let E:=D.filter (jY P B Y)
 have h₀:=hY (D \ E) (sdiff_subset.trans hd) fun _ hx hp =>
  (mem_sdiff.mp hx).2 (kc.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
 have h₁:(U.card:ℝ)≤8*E.card:=by
  have h₂:((D \ E).card:ℝ)+E.card=D.card:=by
   exact_mod_cast card_sdiff_add_card_eq_card (show E⊆D from kh ..)
  have h₃:(U.card:ℝ)≤4*D.card:=by exact_mod_cast he
  linarith only [h₀,h₂,h₃,ke (α:=ℝ) U.card,
   kb a.broad (ke (α:=ℝ) (D \ E).card)]
 have hz:=h.zpos
 have hp:=h.bpos
 have h₂:=qaY (X:=Y) ((show E⊆D from kh ..).trans
  (hd.trans a.side₁)) (B:=P.card) (N:=B^127) (by positivity)
  (fun _ hx=>(kc.mp hx).2.2)
 have h₃:(P.card:ℝ)≤ E.card*B^2:=by
  have h₄:4*Z≤ B^2:=by nlinarith [h.ge,h.base]
  linarith only [a.big₁,ka h₁ hz.le,
   ka h₄ (ke (α:=ℝ) E.card)]
 have h₅:((E.image Y).card:ℝ)≤(D.image Y).card:=
  ki.mpr (kk (image_mono _ (kh ..)))
 exact ky (by
  linarith only [h₂,kb h₅ a.npos.le,
   kb h₃ (by positivity:0≤ B^125)]) a.npos
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H B R s:ℝ} {D E:Finset qc} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable {N v:ℝ} {X:ℂ→ι} {D:Finset ℂ} [AddCommGroup ι]
lemma Room.qas (h:Room K Z B) (hn:0≤ N) (hs:B*N≤ K)
  (hr:R≤2*Z*N) {i:ℕ} (hi:i≤998) :
  Z^i*R≤ K:=by
 have hz:=h.zpos
 have he:2*Z^i*Z≤ B:=by
  calc
   _≤ Z*Z^i*Z:=by
     have:2≤ Z:=by linarith [h.base]
     gcongr
   _=Z^(i+2):=by rw [pow_add]; ring
   _≤_:=h.pow (by omega)
 exact (ka hr (kI hz.le i)).trans
  (by linarith only [kb he hn,hs])
lemma Room.range (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hn:0≤ N) (hs:B*N≤ K) (hp:0 < R) (hr:R≤2*Z*N) :
  Range P H R (Z^16):=by
 have hz:=h.zpos
 have hz':2≤ Z:=by linarith [h.base]
 refine ⟨hz'.trans (le_self_pow₀ (by linarith) (by decide)),hp,?_,a.nonempty⟩
 calc
  _≤ Z*R*(Z^16)^3:=by gcongr
  _=Z^49*R:=by ring
  _≤_:=(h.qas hn hs hr (by decide)).trans (a.large h)
lemma Band.balanced (h:Band (Z^16) v s) (hv:0 < v) :
  Local.balanced (P.card/v) (Z^16) P.card s:=by
 unfold Local.balanced
 rw [div_mul_eq_mul_div,←mul_div_assoc,kM hv,div_mul_eq_mul_div,kL hv]
 exact ⟨by linarith only [ka h.1 (ke (α:=ℝ) P.card)],
  by linarith only [ka h.2 (ke (α:=ℝ) P.card)]⟩
lemma qcH (h:Room K Z B) (hv:0 < v)
  (hu:D⊆P) (hs:2*(P.card:ℝ)≤ Z*D.card)
  (he:Most D Q 2 (fun x=>Band (Z^16) v (loads P X x))) (hq:256≤ Q) :
  ∃ E⊆D,(D.card:ℝ)≤2*E.card∧Side P E (P.card/v) (Z^16) X:=by
 have hz:=h.zpos
 have h₀:=he.half (by linarith) (by linarith)
 refine ⟨_,kh ..,h₀,(kh ..).trans hu,?_,
  fun _ hx=>(kc.mp hx).2.balanced hv⟩
 have hh:=ka h₀ hz.le
 exact kj (by linarith only [hs,hh]) (kb
  (le_self_pow₀ (by linarith [h.base]:1≤ Z) (show (16:ℕ)≠0 by decide)) (ke _))
set_option maxHeartbeats 1800000 in
lemma Bed.patch (a:Bed P U V I F C H K Q Z) (h:Room K Z B)
  (hb:qx P H (U ×ˢ V) X I F)
  (h₀ : ∃ D⊆U,4*(U \ D).card≤ U.card∧((D.image X).card:ℝ)≤ N)
  (hn:0≤ N) (hs:B*N≤ K) :
  ∃ U'⊆U, ∃ V'⊆V, ∃ R:ℝ,U.card≤4*U'.card∧V.card≤4*V'.card ∧
   R≤2*Z*N∧Range P H R (Z^16) ∧
   Patch P U' V' R (Z^16) X ((U' ∪ V').image X):=by
 obtain ⟨v,hv⟩:=qaN a.first (loads P X)
 have hz:=h.zpos
 have hx:=a.qfV hv h₀
 have hp:0 < v:=pos_of_mul_pos_right (a.npos.trans_le hx) (by positivity)
 have hr:=(kL hp).mpr hx
 have hR:=h.range a hn hs (div_pos a.npos hp) hr
 have hm:(P.card:ℝ)*Z^16≤ K*v:=by
  have he:=h.qas hn hs hr (show 16≤998 by decide)
  rw [←mul_div_assoc,kL hp,kK (Z^16)] at he
  exact he
 obtain ⟨hU,hV⟩:=a.mass h hb.aligned hv hm
 obtain ⟨U₀,hu,hu',cu⟩:=qcH h hp a.side₁ a.big₁ hU a.broad
 obtain ⟨V₀,hv,hv',cv⟩:=qcH h hp a.side₂ a.big₂ hV a.broad
 have hcost:352*(Z^16)⁻¹*scale P C≤ jd P C Z:=by
  apply kj _ (a.lowCost (M:=352) (by norm_num))
  have:=qw P a.pos
  gcongr
  exact le_self_pow₀ (by linarith [a.base]) (by decide)
 obtain ⟨D,hd,E,he,hl,ht,hp'⟩:=a.tests.patch a.toqi hR hb (by rw [kK]; exact h.qas hn hs hr (by decide)) (by linarith [a.broad]) hcost hu hv hu' hv' cu cv
 have hh:U.card≤2*U₀.card:=by exact_mod_cast hu'
 have hh':V.card≤2*V₀.card:=by exact_mod_cast hv'
 exact ⟨D,hd.trans hu,E,he.trans hv,_,by omega,by omega,hr,hR,hp'⟩
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z H T B R:ℝ} {D:Finset qc} {ι:Type*} [DecidableEq ι]
variable {K:ℝ}
variable [AddCommGroup ι] {X:ℂ→ι} {T:Finset ι} {M N:ℝ}
structure Cloud (P U:Finset ℂ) (X:ℂ→ι) (T:Finset ι) (K D:ℝ):Prop where
 large:2≤ D
 nonempty:T.Nonempty
 size:(T.card:ℝ)≤ K
 sub:U⊆P
 cover:U.image X⊆T
 diff:((T-T).card:ℝ)≤ D*T.card
 cap : ∀ i∈T,freq P X i*T.card≤ D*P.card
lemma Patch.cloud (h:Room K Z B) (r:Range P H R (Z^16))
  (a:Patch P U V R (Z^16) X T)
  (hn:0≤ N) (hs:B*N≤ K) (hr:R≤2*Z*N) :
  Cloud P (U ∪ V) X T K (Z^5000):=by
 have hd:=h.zpos
 have hz:1≤ Z:=by linarith [h.base]
 have h₀:=a.lower
 have h₁:=a.upper
 rw [←pow_mul] at h₀ h₁
 have ht:(0:ℝ) < T.card:=pos_of_mul_pos_right (r.pos.trans_le h₀) (by positivity)
 refine ⟨kj (by linarith [h.base]:2≤ Z) (le_self_pow₀ hz (by decide)),
  card_pos.mp (kw.mp ht),h₁.trans ?_,a.sub,a.used,?_,?_⟩
 ·rw [kK]
  exact h.qas hn hs hr (by decide)
 ·apply a.diff.trans
  rw [←pow_mul]
  apply (kb h₀ (by positivity)).trans
  rw [mul_right_comm,←pow_add]
  exact kb (pow_le_pow_right₀ hz (by decide)) ht.le
 ·intro i hi
  apply (ka h₁ (qs P X i)).trans
  rw [←kp,kK _ R]
  apply (kb (a.heavy i hi).2 (by positivity)).trans
  rw [kp,←pow_add,kK]
  exact kb (pow_le_pow_right₀ hz (by decide)) (ke _)
lemma Cloud.small (c:Cloud P U X T K M) {k:ℕ}
  (hk:0 < k) (hm:M≤ exp k):qn.Small T k:=
 ⟨hk,c.nonempty,c.diff.trans (kb hm (ke _))⟩
lemma Cloud.scalar (c:Cloud P U X T K M) (i:ι) :
  freq U X i*T.card≤ M*P.card:=by
 by_cases hi:i∈T
 ·exact kj (kb (ki.mpr (kk
   (filter_subset_filter _ c.sub))) (ke _)) (c.cap _ hi)
 have he:U.filter (fun x=>X x=i) = ∅:=by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact hi (c.cover (kg.mpr ⟨x,(kc.mp hx).1,(kc.mp hx).2⟩))
 have hm:0≤ M:=by linarith [c.large]
 simp only [freq,he,card_empty,Nat.cast_zero,zero_mul]
 positivity
lemma Cloud.condense (c:Cloud P U X T K M) {W:Finset ℂ} (hw:W⊆U)
  {J:Finset ι} (ha:W.image X⊆J) :
  (W.card:ℝ)*T.card≤ J.card*(M*P.card):=by
 rw [←vk (show ∀ x∈W,X x∈J from fun _ hx=>ha (kf _ hx)),
  sum_mul,←kv,←sum_const]
 exact kq fun _ _=>(kb (ki.mpr
  (kk (filter_subset_filter _ hw))) (ke _)).trans (c.scalar _)
end qa.Local
namespace qa.Local
open qb
variable {P U:Finset ℂ} {T s:ℝ} {z:qd} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {K:ℝ}
variable [AddCommGroup ι] {X:ℂ→ι} {T:Finset ι} {M:ℝ} {φ:ι ≃+ ι}
def Mixed (T:Finset ι) (M:ℝ) (φ:ι ≃+ ι):=
 ((T-T.image φ).card:ℝ)≤ M^3*T.card
def block (T:Finset ι):=(T+T)-(T+T)
def spanTwo (T:Finset ι) (φ:ι ≃+ ι):=block T+(block T).image φ
lemma Cloud.qgj (c:Cloud P U X T K M):Mixed T M (AddEquiv.refl ι):=by
 have he:T.image (AddEquiv.refl ι)=T:=image_id
 unfold Mixed
 rw [he]
 exact c.diff.trans (kb
  (le_self_pow₀ (by linarith [c.large]) (by decide)) (ke _))
lemma block.subset (h:T.Nonempty) (φ:ι ≃+ ι) :
  block T⊆spanTwo T φ:=by
 obtain ⟨x,hx⟩:=h
 have he:(0:ι)∈block T:=mem_sub.mpr
  ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
 intro y hy
 exact mem_add.mpr ⟨y,hy,φ 0,kf _ he,by rw [map_zero,add_zero]⟩
lemma spanTwo.subset (T:Finset ι) (φ:ι ≃+ ι) :
  let W:=T ∪ T.image φ
  T+spanTwo T φ - T⊆5 • W - 5 • W:=by
 intro W z hz
 obtain ⟨w,hw,b,hb,rfl⟩:=mem_sub.mp hz
 obtain ⟨a,ha,v,hv,rfl⟩:=mem_add.mp hw
 obtain ⟨u,hu,s,hs,rfl⟩:=mem_add.mp hv
 obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hu
 obtain ⟨t,ht,rfl⟩:=kg.mp hs
 obtain ⟨i,hi,j,hj,rfl⟩:=mem_sub.mp ht
 have h₀ : ∀ d∈T, ∀ e∈T+T, ∀ f∈T+T,d+(e+φ f)∈5 • W:=by
  intro d hd e he f hf
  have he':e∈W+W:=add_subset_add subset_union_left subset_union_left he
  have hf':φ f∈W+W:=by
   have hh:=kf φ hf
   rw [Finset.image_add] at hh
   exact add_subset_add subset_union_right subset_union_right hh
  rw [show (5:ℕ)=1+(2+2) by rfl,add_smul,add_smul,one_smul,two_nsmul]
  exact add_mem_add (mem_union_left _ hd) (add_mem_add he' hf')
 exact mem_sub.mpr ⟨_,h₀ a ha x hx i hi,_,h₀ b hb y hy j hj,by rw [map_sub]; abel⟩
lemma Cloud.growth (c:Cloud P U X T K M) (h:Mixed T M φ) :
  ((T+spanTwo T φ - T).card:ℝ)≤ M^40*T.card:=by
 have hp:=kw (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
 have hm:1≤ M:=by linarith [c.large]
 let W:=T ∪ T.image φ
 have hb:((T-W).card:ℝ)≤ M^4*T.card:=by
  unfold W
  rw [sub_union]
  apply (ki.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  have h₀:=kb (le_self_pow₀ hm (show (3:ℕ)≠0 by decide)) hp.le
  unfold Mixed at h
  linarith only [h₀,h,c.diff,kb c.large
   (kC (kI (zero_le_one.trans hm) 3) hp.le)]
 have hh:=(NNRat.cast_le (K:=ℝ)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub c.nonempty W 5 5)
 push_cast at hh
 apply (ki.mpr (kk (spanTwo.subset T φ))).trans
 apply hh.trans
 rw [show M^40=(M^4)^(5+5) by ring]
 exact kb (kr (by positivity)
  ((kL hp).mpr hb) _) hp.le
end qa.Local
namespace qa.Local
open qb
variable {P U:Finset ℂ} {H T s:ℝ} {z:qd} {D E:Finset qc} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {K:ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X:ℂ→ι} {T J:Finset ι} {M N:ℝ} {pr q:ι →+ κ}
def refines (q pr:ι →+ κ):=∀ x y,q x=q y→ pr x=pr y
structure Burst (T:Finset ι) (M:ℝ) (pr q:ι →+ κ) (N:ℝ):Prop where
 ref:refines q pr
 dirs : ∃ φ:ι ≃+ ι,Mixed T M φ ∧ ∃ D⊆spanTwo T φ,N≤ D.card ∧
  (∀ x∈D,pr x=0)∧Set.InjOn q (D:Set ι)
lemma qeL (h:refines q pr) {D E:Finset ι}
  (hd : ∀ x∈D,pr x=0) (hi:Set.InjOn q (D:Set ι))
  (he:Set.InjOn pr (E:Set ι)) (hj : ∀ x∈J, ∀ y∈J,q x=q y) :
  Set.InjOn (fun z=>z.1+z.2.1-z.2.2)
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
  (hJ:J⊆T) (hj : ∀ x∈J, ∀ y∈J,q x=q y) :
  ((T.image pr).card:ℝ)*N*J.card≤ M^40*T.card:=by
 obtain ⟨φ,hφ,D,hd,hN,hx,hi⟩:=b.dirs
 obtain ⟨E,he,hh,hr⟩:=qn.reps T pr
 have h₀:(E ×ˢ D ×ˢ J).card≤(T+spanTwo T φ - T).card:=by
  apply card_le_card_of_injOn (fun z=>z.1+z.2.1-z.2.2)
  ·intro z hz
   obtain ⟨u,s⟩:=kn.mp hz
   obtain ⟨v,w⟩:=kn.mp s
   exact sub_mem_sub (add_mem_add (he u) (hd v)) (hJ w)
  ·simpa only [coe_product] using qeL b.ref hx hi hr hj
 rw [card_product,card_product,hh,←kp] at h₀
 apply kj _ (c.growth hφ)
 refine (kb (ka hN
  (ke _)) (ke _)).trans ?_
 exact_mod_cast h₀
lemma Burst.points (c:Cloud P U X T K M) (b:Burst T M pr q N)
  (hN:0≤ N) (x:ℂ) :
  ((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x))*N≤ M^41*P.card:=by
 let J:=T.filter fun z=>q z=q (X x)
 have hh:=b.fiber c (show J⊆T from kh ..)
  fun _ hx _ hy=>(kc.mp hx).2.trans (kc.mp hy).2.symm
 let D:=U.filter fun y=>(q ∘ X) y=q (X x)
 have hs:D.image X⊆J:=by
  apply image_subset_iff.mpr
  intro y hy
  exact kc.mpr ⟨c.cover (kf _ (kc.mp hy).1),(kc.mp hy).2⟩
 have h₁:=c.condense (show D⊆U from kh ..) hs
 have ht:(0:ℝ) < T.card:=kw.mpr (card_pos.mpr c.nonempty)
 have hm:0 < M:=by linarith [c.large]
 have h₂:U.image (pr ∘ X)⊆T.image pr:=by rw [←image_image]; exact image_mono _ c.cover
 change _*(D.card:ℝ)*N≤_
 apply kj (kb (kb
  (ki.mpr (kk h₂)) (ke _)) hN)
 apply ky _ ht
 linarith only [kb hh (by positivity:0≤ M*P.card),
  ka h₁ (by positivity:0≤(T.image pr).card*N)]
lemma Burst.window (c:Cloud P U X T K M) (b:Burst T M pr q (N^2))
  (hN:0 < N) (hH:2*K*N≤ H) :
  qW P U H (M^21/N) X pr q:=by
 have hm:1≤ M:=by linarith [c.large]
 have hk:0≤ K:=(ke _).trans c.size
 have hp:0≤ H:=(by positivity:0≤2*K*N).trans hH
 constructor
 ·have h₁:((U.image (pr ∘ X)).card:ℝ)≤ K:=by
   rw [←image_image]
   exact (ki.mpr (card_image_le.trans (kk c.cover))).trans c.size
  rw [div_mul_eq_mul_div,kM hN]
  exact kj (by gcongr:_≤2*K*N) (hH.trans (le_mul_of_one_le_left hp (kF hm)))
 ·intro x hx
  rw [div_pow,div_mul_eq_mul_div,kM (by positivity),←pow_mul]
  apply (b.points c (sq_nonneg _) x).trans
  exact kb (pow_le_pow_right₀ hm (by decide)) (ke _)
end qa.Local
namespace qa.Local
open qb
variable {P U:Finset ℂ} {C H T δ:ℝ} {z:qd} {A:Finset qd} {G:Finset qb} {g:qb} {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
variable {K:ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y:ℂ→ι} {T:Finset ι} {M N:ℝ} {pr q:ι →+ κ} {φ:qb→ι ≃+ ι}
lemma Good.trivial (r:qi P C H) (a:Good P H A) :
  (A.card:ℝ)≤128*scale P C:=by
 simpa using qcM r a (δ:=1) (by
  rw [one_pow]
  exact a.qcV r a.sides.jk) zero_le_one
structure qbh (G:Finset qb) (φ:qb→ι ≃+ ι)
  (pr q:ι →+ κ):Prop where
 parent : ∀ g∈G,keeps (φ g) pr
 child : ∀ g∈G,keeps (φ g) q
def qcn (A:Finset qd) (φ:qb→ι ≃+ ι) (pr q:ι →+ κ):=
 ∀ z∈A, ∀ w∈A,agrees pr q (φ (ofPair z)) (φ (ofPair w))
lemma qW.both (r:qi P C H) (a:Good P H A)
  (w:qW P U H δ X pr q)
  (hu:U⊆P) (hf : ∀ z∈A,z.1∈U ×ˢ U)
  (h:qA (A.image ofPair) U P X Y φ)
  (hk:qbh (A.image ofPair) φ pr q)
  (ha:qcn A φ pr q) (hd:0≤δ) (hd':2*δ≤1) :
  (A.card:ℝ)≤128*δ*scale P C:=by
 rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
 ·have:=qw P r.pos
  simp only [card_empty,Nat.cast_zero]; positivity
 have he : ∀ g∈A.image ofPair,agrees pr q (φ g) (φ (ofPair y)):=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=kg.mp hg
  exact ha _ hz _ hy
 have hs:=hk.child _ (kf ofPair hy)
 apply qfl r a _ _ hd
 ·exact w.cost (f:=left) r a hu Subset.rfl (fun _ hz=>kn.mpr
   ⟨(kn.mp (hf _ hz)).1,(a.sides.inside _ hz).2⟩) h hs hk.parent he hd hd'
 ·exact w.cost (f:=right) r a hu Subset.rfl (fun _ hz=>kn.mpr
   ⟨(kn.mp (hf _ hz)).2,(ku.mp (qm.mp (a.all hz)).2.1).2.1⟩)
   h hs hk.parent he hd hd'
lemma Burst.cost (r:qi P C H) (a:Good P H A)
  (c:Cloud P U X T K M) (hf : ∀ z∈A,z.1∈U ×ˢ U)
  (h:qA (A.image ofPair) U P X Y φ)
  (hk:qbh (A.image ofPair) φ pr q)
  (b:Burst T M pr q (N^2)) (hN:0 < N) (hH:2*K*N≤ H)
  (ha:qcn A φ pr q) :
  (A.card:ℝ)*N≤256*M^21*scale P C:=by
 have hs:=qw P r.pos
 have hm:0 < M:=by linarith [c.large]
 by_cases hd:2*(M^21/N)≤1
 ·have he:=(b.window c hN hH).both r a c.sub hf h hk ha (by positivity) hd
  rw [←mul_div_assoc,div_mul_eq_mul_div,kM hN] at he
  linarith only [he,show 0≤ M^21*scale P C by positivity]
 ·rw [←mul_div_assoc,kL hN,one_mul] at hd
  exact (kJ (a.trivial r) (le_of_not_ge hd) hN.le (by positivity)).trans_eq (by ring)
lemma Burst.fraction (r:qi P C H) (a:Good P H A)
  (c:Cloud P U X T K M) (hf : ∀ z∈A,z.1∈U ×ˢ U)
  (h:qA (A.image ofPair) U P X Y φ)
  (hk:qbh (A.image ofPair) φ pr q)
  (b:Burst T M pr q (N^2)) (hN:0 < N) (hH:2*K*N≤ H)
  (ha:qcn A φ pr q) :
  (A.card:ℝ)≤256*M^21*scale P C/N:=
 (kM hN).mpr (b.cost r a c hf h hk hN hH ha)
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T B R:ℝ} {p:qc} {D E:Finset qc} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
open qn
structure qo (K Z B M:ℝ) (k m:ℕ):Prop extends Room K Z B where
 extra:Z^5000≤ M
 head:M≤ exp k
 start:0 < k
 span:3*k≤ m
 spanLarge:M^50≤(2:ℝ)^m
 spanSmall:(2:ℝ)^m≤ B
 slack:exp (ji m+k)≤ B
variable {k m:ℕ} {M N:ℝ} {X:ℂ→ι} [AddCommGroup ι] {T E:Finset ι} {U' V':Finset ℂ}
lemma qo.zle (h:qo K Z B M k m) {i:ℕ} (hi:i≤5000):Z^i≤ M:=
 (pow_le_pow_right₀ (by linarith [h.base]:1≤ Z) hi).trans h.extra
lemma qo.medium (h:qo K Z B M k m):Z≤ M:=by
 simpa using h.zle (i:=1) (by decide)
lemma qo.huge (h:qo K Z B M k m):1024≤ M:=h.base.trans h.medium
lemma qo.mpos (h:qo K Z B M k m):0 < M:=h.zpos.trans_le h.medium
lemma qo.admits (h:qo K Z B M k m) {i:ℕ} (hi:i≤50):M^i≤ B:=
 (pow_le_pow_right₀ (by linarith [h.huge]:1≤ M) hi).trans (h.spanLarge.trans h.spanSmall)
lemma qo.cutoff (a:Bed P U V I F C H K Q Z)
  (h:qo K Z B M k m) (hn:N≤ B):2*K*N≤ H:=by
 have ht:=h.kpos
 have hp:=h.bpos
 have hh:2*B≤ K:=by
  apply kj _ (h.out (show 2≤512 by decide))
  nlinarith [h.ble]
 linarith only [a.room,kb hn ht.le,ka hh ht.le]
lemma qo.pos (h:qo K Z B M k m):1≤ m:=by
 have:=h.span
 have:=h.start
 omega
structure jm (P U V U' V':Finset ℂ) (K Z M B H:ℝ) (k m:ℕ)
  (X:ℂ→ι) (T E:Finset ι) (R:ℝ):Prop where
 sub₁:U'⊆U
 sub₂:V'⊆V
 large₁:U.card≤4*U'.card
 large₂:V.card≤4*V'.card
 whole:T=(U' ∪ V').image X
 bound:Range P H R (Z^16)
 patch:Patch P U' V' R (Z^16) X T
 scale:qo K Z B M k m
 cloud:Cloud P (U' ∪ V') X T K M
 small:Small T k
 subset:E⊆T
 loss:(T.card:ℝ)≤ exp (ji m)*E.card
 long:steps T (halo T) E (qB m) m
lemma Bed.qfc (a:Bed P U V I F C H K Q Z)
  (h:qo K Z B M k m)
  (hb:qx P H (U ×ˢ V) X I F)
  (h₀ : ∃ D⊆U,4*(U \ D).card≤ U.card∧((D.image X).card:ℝ)≤ N)
  (hn:0≤ N) (hs:B*N≤ K) :
  ∃ U' V' T E R,jm P U V U' V' K Z M B H k m X T E R:=by
 obtain ⟨U',hu,V',hv,R,hl,hr,he,hR,hP⟩:=a.patch h.toRoom hb h₀ hn hs
 let T:=(U' ∪ V').image X
 have c:=hP.cloud h.toRoom hR hn hs he
 have hd:Cloud P (U' ∪ V') X T K M:=⟨c.large.trans h.extra,c.nonempty,c.size,c.sub,c.cover,
  c.diff.trans (kb h.extra (ke _)),
  fun _ hi=>(c.cap _ hi).trans (kb h.extra (ke _))⟩
 have hh:=hd.small h.start h.head
 obtain ⟨E,hE,hc,hs'⟩:=hh.qgb h.span
 exact ⟨U',V',T,E,R,hu,hv,hl,hr,rfl,hR,hP,h,hd,hh,hE,hc,hs'⟩
lemma jm.visible (c:jm P U V U' V' K Z M B H k m X T E R)
  (a:Bed P U V I F C H K Q Z) [AddCommGroup κ] (p:ι →+ κ)
  (hp:Most U Q 2 (jY P B (p ∘ X))) :
  ∃ d∈E-E,p d≠0:=by
 have h:=c.scale
 have hw:=qfW a h.toRoom hp c.sub₁ c.large₁
 rw [←image_image] at hw
 have ht:U'.image X⊆T:=by rw [c.whole]; exact image_mono X subset_union_left
 apply c.small.visible p c.subset c.loss
 exact (h.slack.trans_lt (lt_self_pow₀ (by linarith [h.ble]:1 < B)
  (show 1 < (125:ℕ) by decide))).trans_le
   (hw.trans (ki.mpr (kk (image_mono _ ht))))
end qa.Local
namespace qa.Local
open qb
variable {n:ℕ} {p:qc} {E:Finset qc} {A:Finset qd} {ι:Type*} [DecidableEq ι]
variable {Q:ℝ}
variable [AddCommGroup ι] {p:ι →+ ι} {φ:ι ≃+ ι} {d:ι} {E:Finset ι}
def drop (p:ι →+ ι):ℕ→(ι →+ ι)
 | 0=>AddMonoidHom.id _
 | n+1=>p.comp (drop p n)
lemma vj (p:ι →+ ι) (n:ℕ) (x:ι) :
  drop p (n+1) x=p (drop p n x):=rfl
lemma qcf (p:ι →+ ι) (m n:ℕ) (x:ι) :
  drop p (m+n) x=drop p m (drop p n x):=by
 induction m with
 | zero=>rw [zero_add]; rfl
 | succ m ih=>rw [Nat.succ_add,vj,ih,vj]
lemma qfB (h:drop p n d=0) {m:ℕ} (hm:n≤ m) :
  drop p m d=0:=by
 rw [←Nat.sub_add_cancel hm,qcf,h,map_zero]
def commutes (p:ι →+ ι) (φ:ι ≃+ ι):=∀ x,p (φ x)=φ (p x)
lemma commutes.iter (h:commutes p φ) (j:ℕ):commutes (drop p j) φ:=by
 intro x
 induction j with
 | zero=>rfl
 | succ j ih=>rw [vj,vj,ih,h]
lemma commutes.keeps (h:commutes p φ):keeps φ p:=by
 intro x
 rw [h,map_eq_zero_iff φ φ.injective]
lemma commutes.digit (h:commutes p φ) {ψ:ι ≃+ ι} (h':commutes p ψ)
  (ha:agrees p (AddMonoidHom.id _) φ ψ) (j:ℕ) :
  agrees (drop p (j+1)) (drop p j) φ ψ:=by
 intro x hx
 rw [h.iter,h'.iter]
 exact ha _ hx
lemma qft {X:ℕ→ℂ→ι} (step : ∀ i,p ∘ X (i+1)=X i)
  (x:ℂ) (h:X 0 x=0) (j:ℕ) :
  drop p j (X j x)=0:=by
 induction j with
 | zero=>exact h
 | succ j ih =>
  have hh:p (X (j+1) x)=X j x:=congrFun (step j) x
  rw [qcf,show drop p 1 (X (j+1) x)=X j x from hh,ih]
lemma qjp (p:ι →+ ι)
  (ht : ∀ x∈E,drop p n x=0) (hv : ∃ d∈E-E,d≠0) :
  ∃ j:ℕ,(∀ x∈E-E,drop p (j+1) x=0) ∧ ∃ d∈E-E,drop p j d≠0:=by
 let Q:=fun j => ∃ d∈E-E,drop p j d≠0
 have hh:Q 0:=hv
 let j:=Nat.findGreatest Q n
 have hj:Q j:=Nat.findGreatest_spec (Nat.zero_le _) hh
 refine ⟨j,?_,hj⟩
 intro x hx
 by_cases h:j+1≤ n
 ·exact of_not_not fun h' =>
   Nat.findGreatest_is_greatest (Nat.lt_succ_self j) h ⟨x,hx,h'⟩
 ·obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hx
  exact qfB (n:=n) (by rw [map_sub,ht a ha,ht b hb,sub_self]) (by omega)
def qdo (p:ι →+ ι) (l:ℕ):=
 ∀ d,p d=0→ d≠0 → ∀ a b:ℕ,a < l→ b < l→ a • d=b • d→ a=b
lemma qkD {m l j:ℕ} (hp:qdo p l)
  (ht:drop p (j+1) d=0) (hn:drop p j d≠0) :
  let A:=(range (min l (2^m))).image (fun i=>i • d)
  A.card=min l (2^m)∧(∀ x∈A,drop p (j+1) x=0)∧Set.InjOn (drop p j) (A:Set ι):=by
 have h₀ : ∀ a∈range (min l (2^m)), ∀ b∈range (min l (2^m)),
   drop p j (a • d)=drop p j (b • d)→ a=b:=by
  intro a ha b hb h
  rw [map_nsmul,map_nsmul] at h
  exact hp _ ht hn _ _ (lt_of_lt_of_le (mem_range.mp ha) (min_le_left _ _))
   (lt_of_lt_of_le (mem_range.mp hb) (min_le_left _ _)) h
 dsimp only
 refine ⟨?_,?_,?_⟩
 ·exact (card_image_iff.mpr (fun _ ha _ hb e=>h₀ _ ha _ hb (congrArg _ e))).trans (card_range _)
 ·intro x hx
  obtain ⟨i,hi,rfl⟩:=kg.mp hx
  rw [map_nsmul,ht,smul_zero]
 ·intro x hx y hy he
  obtain ⟨a,ha,rfl⟩:=kg.mp hx
  obtain ⟨b,hb,rfl⟩:=kg.mp hy
  rw [h₀ a ha b hb he]
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T B R s:ℝ} {n:ℕ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {g:qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable [AddCommGroup ι] {p:ι →+ ι} {X:ℕ→ℂ→ι} {m l k:ℕ} {T E:Finset ι} {U' V':Finset ℂ} {M:ℝ}
structure jL (P U V:Finset ℂ) (I:Finset α) (F:α→ Finset qc)
  (H B:ℝ) (X:ℕ→ℂ→ι) (p:ι →+ ι):Prop where
 step : ∀ j,p ∘ X (j+1)=X j
 deep : ∀ᶠ j:ℕ in Filter.atTop,Set.InjOn (X j) (P:Set ℂ)
 base : ∀ x∈U ∪ V,X 0 x=0
 first:((U.image (X 1)).card:ℝ)≤ B
 affine : ∀ j,qx P H (U ×ˢ V) (X j) I F
 action : ∀ i∈I, ∀ A:Finset qd,Both P H A→(∀ z∈A,z.1∈U ×ˢ V) →
  (∀ z∈A,z.2∈F i) → ∃ (Y:ℕ→ℂ→ι) (φ:qb→ι ≃+ ι) (tag:qb→ι→ι),
   Link A (X 1) (Y 1)∧qQ A (X 1) (Y 1) tag ∧
   (∀ j,qA (A.image ofPair) (U ∪ V) P (X j) (Y j) φ) ∧
   (∀ g∈A.image ofPair,commutes p (φ g)) ∧
   ∀ z∈A, ∀ w∈A,tag (ofPair z)=tag (ofPair w) →
     agrees p (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair w))
lemma jL.ladder (s:jL P U V I F H B X p) :
  qH P U V I F H B X p:=by
 refine ⟨s.step,s.first,s.deep,fun j=>(s.affine j).aligned,?_⟩
 intro i hi A a hs ht m
 obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩:=s.action _ hi _ a hs ht
 exact ⟨Y 1,Y (m+1),φ,t,h₁,h₂,(h₃ _).mono Subset.rfl subset_union_left Subset.rfl,
  fun _ hg=>(h₄ _ hg).keeps,h₅⟩
lemma jL.extract (a:Bed P U V I F C H K Q Z) (h:qo K Z B M k m)
  (s:jL P U V I F H B X p) :
  ∃ j:ℕ,1≤ j ∧ ∃ U' V' T E R,
   jm P U V U' V' K Z M B H k m (X j) T E R ∧ ∃ d∈E-E,d≠0:=by
 obtain ⟨j,hj,he⟩:=s.ladder.depth a h.toRoom
 let D:=U.filter (jY P B (X j))
 have h₀:4*(U \ D).card≤ U.card:=by
  have hh:=he (U \ D) sdiff_subset fun _ hx hp =>
   (mem_sdiff.mp hx).2 (kc.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
  suffices (4:ℝ)*(U \ D).card≤ U.card by exact_mod_cast this
  linarith only [hh,kb a.broad (ke (α:=ℝ) (U \ D).card),
   ke (α:=ℝ) (U \ D).card]
 have hp:=h.bpos
 have hh:((D.image (X j)).card:ℝ)≤ B^257:=by
  apply ve (f:=X j) a.npos le_rfl (by positivity)
  intro t ht
  obtain ⟨x,hx,rfl⟩:=kg.mp ht
  exact (kc.mp hx).2.1
 have hs:B*B^257≤ K:=by rw [←pow_succ']; exact h.out (by decide)
 obtain ⟨U',V',T,E,R,c⟩:=a.qfc h (s.affine j) ⟨D,kh ..,h₀,hh⟩
  (by positivity) hs
 exact ⟨_,hj,U',V',T,E,R,c,c.visible a (AddMonoidHom.id ι) he⟩
lemma jL.burst (h:qo K Z B M k m)
  (s:jL P U V I F H B X p)
  (c:jm P U V U' V' K Z M B H k m (X n) T E R) (hv : ∃ d∈E-E,d≠0)
  (hp:qdo p l) (hl:M^50≤ l) :
  ∃ j,Burst T M (drop p (j+1)) (drop p j) ((M^25)^2):=by
 have ht : ∀ x∈E,drop p n x=0:=by
  intro x hx
  have hh:=c.subset hx
  rw [c.whole] at hh
  obtain ⟨u,hu,rfl⟩:=kg.mp hh
  exact qft s.step u (s.base _ (union_subset_union c.sub₁ c.sub₂ hu)) n
 obtain ⟨j,hj,d,hd,he⟩:=qjp p ht hv
 obtain ⟨h₁,h₂,h₃⟩:=qkD (m:=m) hp (hj d hd) he
 refine ⟨j,⟨?_,AddEquiv.refl ι,c.cloud.qgj,_,?_,?_,h₂,h₃⟩⟩
 ·intro x y h
  rw [vj,vj,h]
 ·intro x hx
  obtain ⟨i,hi,rfl⟩:=kg.mp hx
  exact block.subset c.small.nonempty _ (c.long.single c.small.nonempty h.pos hd i
   (lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)))
 ·rw [h₁,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
  exact le_min hl h.spanLarge
end qa.Local
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H T B R s:ℝ} {n:ℕ} {p:qc} {z:qd} {D E:Finset qc} {A:Finset qd} {g:qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α} {F:α→ Finset qc} {K Q:ℝ}
variable [AddCommGroup ι] {p:ι →+ ι} {X:ℕ→ℂ→ι} {m l k:ℕ} {T E:Finset ι} {U' V':Finset ℂ} {M N:ℝ}
lemma qo.qpf (a:Bed P U V I F C H K Q Z)
  (h:qo K Z B M k m) (hn:N≤ K) :
  2*N*Z^6≤ H:=by
 have ht:=h.bpos
 have hm:0 < K:=h.kpos
 have he:2*Z^6≤ K:=by
  apply kj _ h.top
  apply kj _ (h.pow (show (7:ℕ)≤1000 by decide))
  rw [pow_succ' Z 6]
  exact kb (by linarith [h.base]) (kI h.zpos.le _)
 linarith only [a.room,ka he hm.le,kb hn
  (kI h.zpos.le 6)]
lemma qo.qoo (h:qo K Z B M k m) (hs:0≤ s) :
  (Z*Z^8)^4*(256*M^21*s/M^25)+192*Z⁻¹*s≤1024*Z⁻¹*s:=by
 have hp:=h.mpos
 have hz:=h.zpos
 have hm:1≤ M:=by linarith [h.huge]
 have ht:(Z*Z^8)^4*M^21*Z≤ M^25:=by
  rw [←pow_succ',←pow_mul]
  exact (kJ (kb (h.zle (by decide)) (by positivity))
   h.medium hz.le (by positivity)).trans ((by ring:M*M^21*M=M^23).le.trans
     (pow_le_pow_right₀ hm (by decide)))
 have he:(Z*Z^8)^4*(256*M^21*s/M^25)≤256*Z⁻¹*s:=by
  rw [←mul_div_assoc,←div_eq_mul_inv,div_mul_eq_mul_div,
   div_le_div_iff₀ (by positivity) hz]
  linarith only [kb ht hs]
 linarith only [he,kC (inv_nonneg.mpr hz.le) hs]
set_option maxHeartbeats 1800000 in
lemma jL.qeY (a:Bed P U V I F C H K Q Z) (h:qo K Z B M k m)
  (s:jL P U V I F H B X p) (hp:qdo p l)
  (hx : ∀ x∈U, ∀ y∈U,X 1 x=X 1 y) :
  (l:ℝ) < M^50:=by
 by_contra! hl
 obtain ⟨n,hn,U',V',T,E,R,c,hv⟩:=s.extract a h
 obtain ⟨j,b⟩:=s.burst h c hv hp hl
 have hm:=h.mpos
 have hz:=h.zpos
 have he:=qw P a.pos
 obtain ⟨i,hi,A,ha,hs,ht,hA⟩:=a.fire h.toRoom c.sub₁ c.sub₂
  (by have:=c.large₁; omega) (by have:=c.large₂; omega)
 obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩:=s.action _ hi _ ha
  (fun _ hx=>product_subset_product c.sub₁ c.sub₂ (hs _ hx)) ht
 have hh : ∀ z∈A,weighty P (X 1) Z z.1.1:=by
  intro z hz'
  have hu:=c.sub₁ (kn.mp (hs _ hz')).1
  have hl:U⊆P.filter fun x=>X 1 x=X 1 z.1.1:=fun x hx' =>
   kc.mpr ⟨a.side₁ hx',hx x hx' _ hu⟩
  unfold weighty loads freq
  rw [kK]
  exact kj (by linarith [a.big₁,a.npos]:(P.card:ℝ)≤ Z*U.card)
   (ka (ki.mpr (kk hl)) hz.le)
 apply hA.not_ge
 apply kj _ (h.qoo he)
 apply qdC a.toqi ha h₁ h₂ (by linarith [a.base]) hz.le
  (h.qpf a (h.ge.trans h.top)) hh (by positivity)
 intro D hd he'
 have hg:=image_mono ofPair hd
 have hk (g) (h':g∈D.image ofPair):=h₄ g (hg h')
 have ht':qbh (D.image ofPair) φ (drop p (j+1)) (drop p j):=
  ⟨fun _ hx=>((hk _ hx).iter _).keeps,fun _ hx=>((hk _ hx).iter _).keeps⟩
 have hs' : ∀ z∈D,z.1∈(U' ∪ V') ×ˢ (U' ∪ V'):=
  fun _ hx=>product_subset_product subset_union_left subset_union_right (hs _ (hd hx))
 exact b.fraction a.toqi (ha.direct.mono hd) c.cloud hs'
  ((h₃ n).mono hg (union_subset_union c.sub₁ c.sub₂) Subset.rfl) ht'
  (by positivity) (h.cutoff a (h.admits (by decide)))
  (fun z hz w hw=>(hk _ (kf _ hz)).digit (hk _ (kf _ hw))
   (h₅ _ (hd hz) _ (hd hw) (he' _ hz _ hw)) _)
end qa.Local
end
section
open Finset Real
open scoped Pointwise
namespace qa.Local
open qb
variable {β:Type} [DecidableEq β] [Fintype β]
structure qj (β:Type) where
 G:β→ Type
 R:β→ Type
 [group : ∀ i,AddCommGroup (G i)]
 [field : ∀ i,Field (R i)]
 p:β→ℕ
 prime : ∀ i,(p i).Prime
 inj:Function.Injective p
 [char : ∀ i,CharP (R i) (p i)]
 step : ∀ i,G i →+ G i
 digit : ∀ i,G i→ R i
 zero : ∀ i,digit i 0=0
 add : ∀ i x y,step i x=0→ step i y=0→ digit i (x+y)=digit i x+digit i y
 faithful : ∀ i x,step i x=0→ digit i x=0→ x=0
instance (d:qj β) (i:β) : AddCommGroup (d.G i) := d.group i
instance (d:qj β) (i:β) : Field (d.R i) := d.field i
instance (d:qj β) (i:β) : CharP (d.R i) (d.p i) := d.char i
namespace qj
variable (d:qj β)
lemma qdp (i:β) {x:d.G i} (hx:d.step i x=0) (n:ℕ) :
  d.digit i (n • x)=n*d.digit i x:=by
 induction n with
 | zero=>rw [zero_smul,d.zero,Nat.cast_zero,zero_mul]
 | succ n ih =>
  rw [succ_nsmul,d.add _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx,ih,Nat.cast_succ,add_mul,one_mul]
lemma order (i:β):qdo (d.step i) (d.p i):=by
 intro x hx hn a b ha hb he
 have e:=congrArg (d.digit i) he
 rw [d.qdp _ hx,d.qdp _ hx] at e
 exact CharP.natCast_injOn_Iio (d.R i) (d.p i) (show a < d.p i from ha)
  (show b < d.p i from hb) (mul_right_cancel₀ (fun h=>hn (d.faithful _ _ hx h)) e)
end qj
end qa.Local
end
section
open Finset NumberField IsDedekindDomain
namespace qa.qk
variable {K:Type} [Field K] [NumberField K]
abbrev Place (K:Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)
end qa.qk
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u w:𝕜} {i:ℕ}
abbrev val (v:Place 𝕜):=v.valuation 𝕜
abbrev O (v:Place 𝕜):=(val v).valuationSubring
abbrev Res (v:Place 𝕜):=IsLocalRing.ResidueField (O v)
lemma integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x)≤1:=
 (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜 →+* O v:=
 (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x=>integer v x)
lemma qdt {a b:O v} :
  IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1:=by
 rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,
  Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
 rfl
def reduce (v:Place 𝕜):(𝓞 𝕜 ⧸ v.asIdeal) →+* Res v:=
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
 refine ⟨Ideal.Quotient.mk _ x, ?_⟩
 change IsLocalRing.residue _ (inc v x)=IsLocalRing.residue _ a
 rw [qdt]
 exact hx
lemma qce (v:Place 𝕜):Nat.card (Res v)=Ideal.absNorm v.asIdeal:=by
 let _:v.asIdeal.IsMaximal:=v.isMaximal
 let _:=Ideal.Quotient.field v.asIdeal
 exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective,onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v):=
 Nat.finite_of_card_ne_zero (by rw [qce]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):=ringChar (Res v)
lemma natPrime (v:Place 𝕜):Nat.Prime (prime v):=
 CharP.char_is_prime (Res v) _
def red (v:Place 𝕜) (x:𝕜):Res v:=
 if h:val v x≤1 then IsLocalRing.residue _ (⟨x,h⟩:O v) else 0
lemma qZ (hx:val v x≤1) :
  red v x=IsLocalRing.residue _ (⟨x,hx⟩:O v):=dif_pos hx
lemma qav (hx:val v x≤1):red v x=0 ↔ val v x < 1:=by
 rw [qZ hx,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
lemma qds (hx:val v x=1):red v x≠0:=
 mt (qav hx.le).mp hx.not_lt
lemma jq (hx:val v x≤1) (hy:val v y≤1) :
  red v x=red v y ↔ val v (x-y) < 1:=by
 rw [qZ hx,qZ hy,qdt]
lemma qdq (hx:val v x≤1) (hy:val v y≤1) :
  red v (x+y)=red v x+red v y:=by
 rw [qZ ((Valuation.map_add _ _ _).trans (max_le hx hy)),qZ hx,qZ hy,←map_add]
 rfl
lemma qac (hx:val v x≤1) (hy:val v y≤1) :
  red v (x*y)=red v x*red v y:=by
 rw [qZ (show val v (x*y)≤1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
   qZ hx,qZ hy]
 exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩:O v) (⟨y,hy⟩:O v)
@[simp] theorem qpX (v:Place 𝕜):red v 0=0:=by
 rw [qZ (show val v 0≤1 by simp)]
 exact map_zero (IsLocalRing.residue (O v))
@[simp] theorem qoa (v:Place 𝕜):red v 1=1:=by
 rw [qZ (map_one (val v)).le]
 exact map_one (IsLocalRing.residue (O v))
def uniform (v:Place 𝕜):𝕜:=algebraMap _ 𝕜 v.intValuation_exists_uniformizer.choose
lemma qbM (v:Place 𝕜):val v (uniform v)=WithZero.exp (-1:ℤ):=
 (v.valuation_of_algebraMap _).trans v.intValuation_exists_uniformizer.choose_spec
lemma upos (v:Place 𝕜):0 < val v (uniform v):=
 (qbM v).symm ▸ WithZero.exp_pos
lemma une (v:Place 𝕜):uniform v≠0:=(val v).ne_zero_iff.mp (upos v).ne'
theorem ult (v : Place 𝕜) : val v (uniform v) < 1 := by
  rw [qbM,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide


lemma qdG:val v x < 1 ↔ val v x≤ val v (uniform v):=by
 by_cases h:val v x=0
 · rw [h]; exact iff_of_true zero_lt_one (upos v).le
 rw [qbM,←WithZero.exp_log h,←WithZero.exp_zero (M:=ℤ),
  WithZero.exp_lt_exp,WithZero.exp_le_exp]
 omega
lemma qdI:val v (uniform v*x) < 1 ↔ val v x≤1:=by
 rw [qdG,map_mul,mul_le_iff_le_one_right (upos v)]
abbrev lattice (v:Place 𝕜):=(O v).toSubring.toAddSubgroup
abbrev Coset (v:Place 𝕜):=𝕜 ⧸ lattice v
def cls (v:Place 𝕜):𝕜 →+ Coset v:=QuotientAddGroup.mk' _
lemma reps (v:Place 𝕜):Function.Surjective (cls v):=
 QuotientAddGroup.mk'_surjective _
@[simp] theorem qO:cls v x=0 ↔ val v x≤1:=
 QuotientAddGroup.eq_zero_iff _
lemma qbp:cls v x=cls v y ↔ val v (x-y)≤1:=by
 rw [←sub_eq_zero,←map_sub,qO]
def times (h:val v u≤1):Coset v →+ Coset v:=
 QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft u) (by
  intro x hx
  change val v (u*x)≤1
  rw [map_mul]
  exact mul_le_one₀ h zero_le hx)
@[simp] theorem qay (h:val v u≤1) (x:𝕜) :
  times h (cls v x)=cls v (u*x):=rfl
def step (v:Place 𝕜):=times (ult v).le
@[simp] theorem jJ (v:Place 𝕜) (x:𝕜) :
  step v (cls v x)=cls v (uniform v*x):=rfl
lemma qhh (h:val v u≤1) (x:Coset v) :
  step v (times h x)=times h (step v x):=by
 obtain ⟨x,rfl⟩:=reps v x
 simp only [jJ,qay,mul_left_comm (uniform v) u]
def repr (v:Place 𝕜) (x:Coset v):𝕜:=(reps v x).choose
@[simp] theorem qcL (v:Place 𝕜) (x:Coset v):cls v (repr v x)=x:=
 (reps v x).choose_spec
def digit (v:Place 𝕜) (x:Coset v):Res v:=red v (uniform v*repr v x)
lemma jB (hx:val v (uniform v*x)≤1) :
  digit v (cls v x)=red v (uniform v*x):=by
 have hr:val v (uniform v*repr v (cls v x))≤1:=by
  rw [←qO,←jJ,qcL,jJ,qO]
  exact hx
 apply (jq hr hx).mpr
 rw [←mul_sub,qdI,←qbp,qcL]
@[simp] theorem qhR (v:Place 𝕜):digit v 0=0:=by
 simpa using jB (v:=v) (x:=0) (by simp)
lemma qcP (v:Place 𝕜) (a b:Coset v) (ha:step v a=0) (hb:step v b=0) :
  digit v (a+b)=digit v a+digit v b:=by
 obtain ⟨x,rfl⟩:=reps v a
 obtain ⟨y,rfl⟩:=reps v b
 rw [jJ,qO] at ha hb
 rw [←map_add,jB (by rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)),jB ha,jB hb,mul_add,qdq ha hb]
lemma faithful (v:Place 𝕜) (a:Coset v) (ha:step v a=0) (h:digit v a=0) :
  a=0:=by
 obtain ⟨x,rfl⟩:=reps v a
 rw [jJ,qO] at ha
 rwa [jB ha,qav ha,qdI,←qO] at h
lemma qhm (h:val v u=1):u≠0:=
 (val v).ne_zero_iff.mp (h.trans_ne one_ne_zero)
lemma qhg (h:val v u=1):Function.Bijective (times h.le):=by
 constructor
 ·apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,rfl⟩:=reps v a
  rwa [qay,qO,map_mul,h,one_mul,←qO] at ha
 ·intro a
  obtain ⟨x,rfl⟩:=reps v a
  exact ⟨cls v (x/u),by rw [qay,mul_div_cancel₀ _ (qhm h)]⟩
def action (v:Place 𝕜) (u:𝕜):Coset v ≃+ Coset v:=
 if hu:val v u=1 then AddEquiv.ofBijective _ (qhg hu) else AddEquiv.refl _
lemma qbm (hu:val v u=1) (a:Coset v) :
  action v u a=times hu.le a:=by rw [action,dif_pos hu]; rfl
lemma qcD (hu:val v u=1) (x:𝕜) :
  action v u (cls v x)=cls v (u*x):=by rw [qbm hu,qay]
lemma qbn (hu:val v u=1):commutes (step v) (action v u):=by
 intro a
 rw [qbm hu,qbm hu,qhh]
lemma qcE (hu:val v u=1) {a:Coset v} (ha:step v a=0) :
  digit v (action v u a)=red v u*digit v a:=by
 obtain ⟨x,rfl⟩:=reps v a
 rw [jJ,qO] at ha
 have h:val v (uniform v*(u*x))≤1:=by
  rw [mul_left_comm,map_mul,hu,one_mul]
  exact ha
 rw [qcD hu,jB h,jB ha,mul_left_comm,qac hu.le ha]
lemma qfx {a b:Coset v} (ha:step v a=0) (hb:step v b=0)
  (he:digit v a=digit v b):a=b:=by
 apply sub_eq_zero.mp
 apply faithful v _ (by rw [map_sub,ha,hb,sub_self])
 have ht:=qcP v (a-b) b (by rw [map_sub,ha,hb,sub_self]) hb
 rw [sub_add_cancel,he] at ht
 exact (add_right_cancel (ht.symm.trans (zero_add _).symm))
lemma qeK (hu:val v u=1) (hw:val v w=1) (he:red v u=red v w) :
  agrees (step v) (AddMonoidHom.id _) (action v u) (action v w):=by
 intro a ha
 change action v u a=action v w a
 apply qfx
 · rw [qbn hu _,ha,map_zero]
 · rw [qbn hw _,ha,map_zero]
 · rw [qcE hu ha,qcE hw ha,he]
def code (v:Place 𝕜) (i:ℕ):𝕜 →+ Coset v:=
 (cls v).comp (AddMonoidHom.mulRight (uniform v^i)⁻¹)
lemma jw (v:Place 𝕜) (i:ℕ) (x:𝕜) :
  code v i x=cls v (x/uniform v^i):=by rw [div_eq_mul_inv]; rfl
lemma qfe (v:Place 𝕜) (i:ℕ) (x:𝕜) :
  step v (code v (i+1) x)=code v i x:=by
 rw [jw,jw,jJ,pow_succ']
 congr 1
 have h:=une v
 field_simp
lemma vD (hu:val v u=1) (i:ℕ) (x:𝕜) :
  code v i (u*x)=action v u (code v i x):=by
 rw [jw,jw,qcD hu,mul_div_assoc]
@[simp] theorem qfd (v:Place 𝕜) (x:𝕜):code v 0 x=cls v x:=by simp [jw]
lemma qbq (hx:val v x≤1):digit v (code v 1 x)=red v x:=by
 rw [jw,pow_one,jB (by rw [mul_div_cancel₀ _ (une v)];exact hx),
  mul_div_cancel₀ _ (une v)]
lemma qgp:code v 1 x=code v 1 y ↔ val v (x-y) < 1:=by
 rw [←sub_eq_zero,←map_sub,jw,pow_one,qO,Valuation.map_div,
  div_le_one₀ (upos _),qdG]
lemma qbD (hx:val v x≤1) (hy:val v y≤1) :
  code v 1 x=code v 1 y ↔ red v x=red v y:=qgp.trans (jq hx hy).symm
end qa.qh
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y:𝕜} {i:ℕ}
open Filter
lemma qfq (v:Place 𝕜) (hx:x≠0) : ∀ᶠ i in atTop,code v i x≠0:=by
 have h:=(val v).ne_zero_iff.mpr hx
 filter_upwards [eventually_ge_atTop ((val v x).log.natAbs+1)] with i hi
 rw [jw,Ne,qO,Valuation.map_div,map_pow,
  div_le_one₀ (pow_pos (upos _) _),qbM,←WithZero.exp_nsmul,←WithZero.exp_log h,
  WithZero.exp_le_exp,kv]
 omega
lemma separate {α:Type*} {P:Finset α} {X:α→𝕜} (v:Place 𝕜)
  (hx:Set.InjOn X P) :
  ∀ᶠ i:ℕ in atTop,Set.InjOn (code v i ∘ X) P:=by
 suffices h : ∀ᶠ i:ℕ in atTop, ∀ x∈P, ∀ y∈P,code v i (X x)=code v i (X y)→ x=y
  from h.mono fun _ hi _ ha _ hb=>hi _ ha _ hb
 apply (eventually_all_finset P).mpr
 intro x ha
 apply (eventually_all_finset P).mpr
 intro y hb
 by_cases h:x=y
 ·exact Eventually.of_forall fun _ _=>h
 filter_upwards [qfq v (sub_ne_zero.mpr (mt (hx ha hb) h))] with i hi
 rw [map_sub,Ne,sub_eq_zero] at hi
 exact fun e=>(hi e).elim
lemma qkC (v:Place 𝕜):qdo (step v) (prime v):=by
 let d:qj Unit:=
  {G:=fun _=>Coset v
   R:=fun _=>Res v
   p:=fun _=>prime v
   prime:=fun _=>natPrime v
   inj:=fun _ _ _=>Subsingleton.elim _ _
   step:=fun _=>step v
   digit:=fun _=>digit v
   zero:=fun _=>qhR v
   add:=fun _=>qcP v
   faithful:=fun _=>faithful v }
 exact d.order ()
end qa.qh
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u w:𝕜}
open Spin
variable {P:Finset ℂ} {F:ql} {b o:Bool} {x y:ℂ} {z w:qd} {g:qb} {p:Place F.K}
structure Axis (P:Finset ℂ) (F:ql) (b:Bool) where
 atPt:ℂ→ F.K
 ratio:ℂ
 nz:ratio≠0
 sub : ∀ x∈P, ∀ y∈P,((atPt x - atPt y:F.K):ℂ)=ratio*twist b (x-y)
def asField (F:ql) (z:ℂ):F.K:=if h:z∈F.K then ⟨z,h⟩ else 0
lemma qbo (h:x∈F.K):((asField F x:F.K):ℂ)=x:=by
 rw [asField,dif_pos h]
lemma qdD (b:Bool) (x y:ℂ):twist b (x*y)=twist b x*twist b y:=by
 cases b <;> simp [twist]
def side (o b:Bool):=if o then !b else b
lemma qhk (b o:Bool) (x:ℂ):twist (side o b) (twist o x)=twist b x:=by
 cases b <;> cases o <;> simp [twist,side]
namespace Axis
variable (X:Axis P F b) (Y:Axis P F (side o b))
def original (a:jD P F) (b:Bool):Axis P F b where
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
  rw [qbo (hh _ hx),qbo (hh _ hy),←qbK,
   add_sub_add_right_eq_sub,←mul_sub,qdD]
def adjust (u w:F.K) (hu:u≠0):Axis P F b where
 atPt x:=u*X.atPt x+w
 ratio:=u*X.ratio
 nz:=mul_ne_zero (by exact_mod_cast hu) X.nz
 sub:=by
  intro x hx y hy
  rw [add_sub_add_right_eq_sub,←mul_sub]
  change (u:ℂ)*((X.atPt x - X.atPt y:F.K):ℂ)=_
  rw [X.sub _ hx _ hy,kp]
lemma inj:Set.InjOn X.atPt P:=by
 intro x hx y hy he
 have h:=X.sub x hx y hy
 rw [he,sub_self] at h
 have hh:twist b (x-y)=0:=(mul_eq_zero.mp h.symm).resolve_left X.nz
 exact sub_eq_zero.mp ((jK b).injective (hh.trans (by cases b <;> simp [twist])))
def delta (s:qc):=X.atPt s.2 - X.atPt s.1
lemma qbt {s:qc} (hs:s∈P.offDiag):X.delta s≠0:=
 sub_ne_zero.mpr (X.inj.ne (ku.mp hs).2.1 (ku.mp hs).1
  (ku.mp hs).2.2.symm)
def factor (g:qb):ℂ:=Y.ratio/X.ratio*twist (side o b) g.u
lemma qdu (hx:x∈dom o P g) (hy:y∈dom o P g) :
  ((Y.atPt (send o g x) - Y.atPt (send o g y):F.K):ℂ) =
  X.factor Y g*((X.atPt x - X.atPt y:F.K):ℂ):=by
 rw [Y.sub _ (kc.mp hx).2 _ (kc.mp hy).2,
  X.sub _ (kc.mp hx).1 _ (kc.mp hy).1]
 unfold send qb.act factor
 rw [add_sub_add_right_eq_sub,←mul_sub,←qbK,qdD,qhk]
 field_simp [X.nz]
lemma valid (hg:2≤ Spin.freq o P g):X.factor Y g∈F.K:=by
 obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp hg
 have h:=X.qdu Y hx hy
 have hx':=(kc.mp hx).1
 have hy':=(kc.mp hy).1
 have hn:((X.atPt x - X.atPt y:F.K):ℂ)≠0:=by
  exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
 rw [←(div_eq_iff hn).mpr h]
 exact F.K.div_mem (Subtype.property _) (Subtype.property _)
def slope (g:qb):F.K:=asField F (X.factor Y g)
lemma qbJ (hg:2≤ Spin.freq o P g):(X.slope Y g:ℂ)=X.factor Y g:=
 qbo (X.valid Y hg)
lemma scale (hg:2≤ Spin.freq o P g) (hx:x∈dom o P g) (hy:y∈dom o P g) :
  Y.atPt (send o g x) - Y.atPt (send o g y)=X.slope Y g*(X.atPt x - X.atPt y):=by
 apply Subtype.ext
 change ((Y.atPt _ - Y.atPt _:F.K):ℂ)=(X.slope Y g:ℂ)*((X.atPt x - X.atPt y:F.K):ℂ)
 rw [X.qbJ Y hg,X.qdu Y hx hy]
lemma moved (hz:z∈all P) :
  Y.delta z.2=X.slope Y (move o z)*X.delta z.1:=by
 have h:=X.scale Y (vl o hz) (qcr o hz) (qci o hz)
 rw [qcp o hz,qco] at h
 exact h
lemma qax (hz:z∈all P):X.slope Y (move o z)≠0:=by
 intro he
 have h:=X.moved Y hz
 rw [he,zero_mul] at h
 exact Y.qbt (qm.mp hz).2.1 h
lemma qgD (X':Axis P F (!b)) (Y':Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
  X.factor Y g*X'.factor Y' g=Y.ratio/X.ratio*(Y'.ratio/X'.ratio):=by
 have he:side o (!b) = !(side o b):=by cases b <;> cases o <;> rfl
 have hh:twist (side o b) g.u*twist (side o (!b)) g.u=1:=by
  rw [he,qhj,Complex.mul_conj,Complex.normSq_eq_norm_sq,qdE,hg]
  norm_num
 unfold factor
 rw [mul_mul_mul_comm,hh,mul_one]
lemma qbG (X':Axis P F (!b)) (Y':Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
  (hg':2≤ Spin.freq o P g) :
  ((X.slope Y g*X'.slope Y' g:F.K):ℂ)=Y.ratio/X.ratio*(Y'.ratio/X'.ratio):=by
 change (X.slope Y g:ℂ)*(X'.slope Y' g:ℂ)=_
 rw [X.qbJ Y hg',X'.qbJ Y' hg',X.qgD Y X' Y' hg]
def anchor (P:Finset ℂ) (o:Bool) (g:qb):=
 if h:(dom o P g).Nonempty then h.choose else 0
def trans (g:qb):=
 Y.atPt (send o g (anchor P o g)) - X.slope Y g*X.atPt (anchor P o g)
theorem formula (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) :
    Y.atPt (send o g x) = X.slope Y g * X.atPt x + X.trans Y g := by
  have ha : anchor P o g ∈ dom o P g := by
    have hh : (dom o P g).Nonempty := ⟨x,hx⟩
    rw [anchor,dif_pos hh]
    exact hh.choose_spec
  have he := X.scale Y hg hx ha
  unfold trans
  linear_combination he


variable (Y:Axis P F b)
abbrev coeff:=X.slope (o:=false) Y
abbrev shift:=X.trans (o:=false) Y
theorem vZ (hz : z ∈ all P) :
    X.coeff Y (ofPair (opposite z)) = - X.coeff Y (ofPair z) := by
  have h₁ := X.moved (o := false) Y hz |>.symm
  have h₂ := X.moved (o := false) Y (qY hz) |>.symm
  apply mul_right_cancel₀ (X.qbt (qm.mp hz).1)
  rw [neg_mul]
  change X.coeff Y (ofPair (opposite z)) * X.delta z.1 = Y.delta (opposite z).2 at h₂
  change X.coeff Y (ofPair z) * X.delta z.1 = Y.delta z.2 at h₁
  rw [h₂,h₁]
  exact (neg_sub _ _).symm


lemma qdZ (hz:z∈all P) (hs:val p (X.delta z.1)=1)
  (ht:val p (Y.delta z.2)=1):val p (X.coeff Y (ofPair z))=1:=by
 have h:Y.delta z.2=X.coeff Y (ofPair z)*X.delta z.1:=X.moved (o:=false) Y hz
 rw [h,map_mul,hs,mul_one] at ht
 exact ht
end Axis
end qa.qh
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y w:𝕜} {n:ℕ}
open Spin
variable {P U:Finset ℂ} {F:ql} {b o:Bool} {x y:ℂ} {A:Finset qd} {z w:qd} {g:qb} {p:Place F.K}
namespace Axis
variable (X Y:Axis P F b)
theorem first (hz : z ∈ all P) :
    Y.atPt z.2.1 = X.coeff Y (ofPair z) * X.atPt z.1.1 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (vl _ hz) (qci _ hz)
  rw [qco] at h
  exact h

theorem last (hz : z ∈ all P) :
    Y.atPt z.2.2 = X.coeff Y (ofPair z) * X.atPt z.1.2 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (vl _ hz) (qcr _ hz)
  rw [qcp _ hz] at h
  exact h


def labels (p:Place F.K) (n:ℕ):=code p n ∘ X.atPt
def linear (p:Place F.K) (g:qb):=action p (X.coeff Y g)
def tag (p:Place F.K) (g:qb):=red p (X.coeff Y g)
structure jv (p:Place F.K) (A:Finset qd):Prop where
 sub:A⊆all P
 src : ∀ z∈A,val p (X.delta z.1)=1
 tgt : ∀ z∈A,val p (Y.delta z.2)=1
namespace jv
variable {X Y:Axis P F b} (h:X.jv Y p A)
include h in
lemma unit (hz:z∈A):val p (X.coeff Y (ofPair z))=1:=
 X.qdZ Y (h.sub hz) (h.src z hz) (h.tgt z hz)
include h in
lemma unit' (hg:g∈A.image ofPair):val p (X.coeff Y g)=1:=by
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact h.unit hz
def affine (h:X.jv Y p A) (n:ℕ) :
  ja A (X.labels p n) (Y.labels p n) where
 linear:=X.linear Y p
 shift:=code p n ∘ X.shift Y
 first:=by
  intro z hz
  simp only [linear,labels,Function.comp_apply,X.first Y (h.sub hz),
   map_add,vD (h.unit hz)]
 last:=by
  intro z hz
  simp only [linear,labels,Function.comp_apply,X.last Y (h.sub hz),
   map_add,vD (h.unit hz)]
 across:=by
  intro z hz
  have he:=X.first Y (qY (h.sub hz))
  rw [X.vZ Y (h.sub hz),neg_mul] at he
  change code p n (Y.atPt (opposite z).2.1)=_
  rw [he,map_add,map_neg,vD (h.unit hz)]
  rfl
 cross:=by
  intro z hz
  have he:=X.last Y (qY (h.sub hz))
  rw [X.vZ Y (h.sub hz),neg_mul] at he
  change code p n (Y.atPt (opposite z).2.2)=_
  rw [he,map_add,map_neg,vD (h.unit hz)]
  rfl
 same:=by
  intro z hz w hw he
  have hh:=congrArg (X.coeff Y) he
  rw [X.vZ Y (h.sub hz),X.vZ Y (h.sub hw),neg_inj] at hh
  rw [linear,linear,hh]
include h
lemma travel (hu:U⊆P) (n:ℕ) :
  qA (A.image ofPair) U P (X.labels p n) (Y.labels p n) (X.linear Y p):=by
 intro g hg x hx hx' y hy hy'
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 have he:Y.atPt ((ofPair z).act x) - Y.atPt ((ofPair z).act y) =
   X.coeff Y (ofPair z)*(X.atPt x - X.atPt y):=
  X.scale (o:=false) Y (vl false (h.sub hz))
   (kc.mpr ⟨hu hx,hx'⟩) (kc.mpr ⟨hu hy,hy'⟩)
 simp only [linear,labels,Function.comp_apply,←map_sub,he,vD (h.unit hz)]
lemma qQ :
  Local.qQ A (X.labels p 1) (Y.labels p 1) (X.tag Y p):=by
 intro z hz w hw h₁ h₂ h₃ h₄
 have hs:red p (X.delta z.1)=red p (X.delta w.1):=by
  apply (qbD (h.src _ hz).le (h.src _ hw).le).mp
  unfold labels at h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [delta,delta,map_sub,map_sub,h₁,h₂]
 have ht:red p (Y.delta z.2)=red p (Y.delta w.2):=by
  apply (qbD (h.tgt _ hz).le (h.tgt _ hw).le).mp
  unfold labels at h₃ h₄
  simp only [Function.comp_apply] at h₃ h₄
  rw [delta,delta,map_sub,map_sub,h₃,h₄]
 have hh (z) (hz:z∈A) :
   red p (Y.delta z.2)=X.tag Y p (ofPair z)*red p (X.delta z.1):=by
  rw [show Y.delta z.2=X.coeff Y (ofPair z)*X.delta z.1 from
   X.moved (o:=false) Y (h.sub hz)]
  exact qac (h.unit hz).le (h.src _ hz).le
 rw [hh _ hz,hh _ hw,hs] at ht
 exact mul_right_cancel₀ (qds (h.src _ hw)) ht
end jv
end Axis
end qa.qh
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x y u w:𝕜} {i k n:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:ql} {b:Bool} {x y:ℂ} {A:Finset qd} {z w:qd} {g:qb} {D:Finset qc} {p:Place F.K}
variable {α:Type*} [DecidableEq α] {I:Finset α} {G:α→ Finset qc} {C H K Q Z B M:ℝ} {m:ℕ}
namespace Axis
variable (X:Axis P F b)
def residue (p:Place F.K) (x:ℂ):=red p (X.atPt x)
def inside (p:Place F.K) (U:Finset ℂ):=∀ x∈U,val p (X.atPt x)≤1
def units (p:Place F.K) (D:Finset qc):=∀ s∈D,val p (X.delta s)=1
structure qD (p:Place F.K) (U V:Finset ℂ):Prop where
 bounded:X.inside p (U ∪ V)
 cut:X.units p (U ×ˢ V)
variable {X} {Y:Axis P F b}
lemma inside.qda (h:X.inside p U) (hx:x∈U) (hy:y∈U) :
  X.labels p 1 x=X.labels p 1 y ↔ X.residue p x=X.residue p y:=
 qbD (h _ hx) (h _ hy)
lemma inside.count (h:X.inside p U) :
  (U.image (X.labels p 1)).card=(U.image (X.residue p)).card:=by
 have hi:Set.InjOn (digit p) (U.image (X.labels p 1)):=by
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩:=kg.mp hx
  obtain ⟨b,hb,rfl⟩:=kg.mp hy
  apply (h.qda ha hb).mpr
  exact (qbq (h a ha)).symm.trans (he.trans (qbq (h b hb)))
 rw [←card_image_of_injOn hi,image_image]
 exact congrArg card (image_congr (fun x hx=>qbq (h _ hx)))
set_option maxHeartbeats 1800000 in
lemma qD.scalar (h:X.qD p U V) (hu:U⊆P) (hv:V⊆P)
  (he:((U.image (X.residue p)).card:ℝ)≤ B)
  (ht : ∀ i∈I, ∃ Y:Axis P F b,Y.units p (G i)) :
  jL P U V I G H B (X.labels p) (step p):=by
 refine ⟨fun i=>funext (fun x=>qfe p i (X.atPt x)),separate p X.inj, ?_, ?_, ?_, ?_⟩
 ·intro x hx
  rw [labels,Function.comp_apply,qfd,qO]
  exact h.bounded x hx
 ·rw [inside.count (X:=X) (p:=p) (U:=U)
     (fun _ hx=>h.bounded _ (mem_union_left _ hx))]
  exact he
 ·intro n i hi A ha hs hg
  obtain ⟨Y,hh⟩:=ht _ hi
  have a:X.jv Y p A:=
   ⟨ha.direct.all,fun _ hx=>h.cut _ (hs _ hx),fun _ hx=>hh _ (hg _ hx)⟩
  exact ⟨_,⟨a.affine n⟩⟩
 ·intro i hi A ha hs hg
  obtain ⟨Y,hh⟩:=ht _ hi
  have a:X.jv Y p A:=
   ⟨ha.direct.all,fun _ hx=>h.cut _ (hs _ hx),fun _ hx=>hh _ (hg _ hx)⟩
  refine ⟨Y.labels p,X.linear Y p,(fun g x=>if step p x=0 then X.linear Y p g x else 0),
   (a.affine 1).link ha.direct.all,?_,a.travel (union_subset hu hv),fun _ hg=>qbn (a.unit' hg),?_⟩
  ·intro z hz w hw h₁ h₂ h₃ h₄
   have hh:=qeK (a.unit hz) (a.unit hw) (a.qQ _ hz _ hw h₁ h₂ h₃ h₄)
   funext x
   dsimp only
   split
   ·exact hh x (by assumption)
   · rfl
  ·intro z hz w hw he x hx
   simpa only [hx,if_true,AddMonoidHom.id_apply] using congrFun he x
lemma qD.qeY (a:Bed P U V I G C H K Q Z) (r:qo K Z B M k m)
  (h:X.qD p U V)
  (hc : ∀ x∈U, ∀ y∈U,X.residue p x=X.residue p y)
  (ht : ∀ i∈I, ∃ Y:Axis P F b,Y.units p (G i)) :
  (prime p:ℝ) < M^50:=by
 have hh:X.inside p U:=fun _ hx=>h.bounded _ (mem_union_left _ hx)
 have he:((U.image (X.residue p)).card:ℝ)≤ B:=by
  have h₁:(U.image (X.residue p)).card≤1:=by
   apply card_le_one.mpr
   intro x hx y hy
   obtain ⟨u,hu,rfl⟩:=kg.mp hx
   obtain ⟨v,hv,rfl⟩:=kg.mp hy
   exact hc _ hu _ hv
  exact kj (by exact_mod_cast h₁:((U.image (X.residue p)).card:ℝ)≤1)
   (by linarith [r.base,r.ge])
 exact (h.scalar (H:=H) a.side₁ a.side₂ he ht).qeY a r
  (qkC p) (fun _ hx _ hy=>(hh.qda hx hy).mpr (hc _ hx _ hy))
end Axis
end qa.qh
end
end
section
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {P:Finset ℂ} {Z C H B R:ℝ} {n:ℕ} {D:Finset qc} {α:Type*} [DecidableEq α]
variable {R Y J N K Q:ℝ} {I:Finset α} {F:α→ Finset qc} {X X':α→ Finset ℂ}
structure Stage (P:Finset ℂ) (C H R Y J N K Q Z:ℝ):Prop extends qi P C H where
 base:1024≤ Y
 broad:256≤ Q
 small:1≤ R
 density:R≤ Y
 rows:Y^110≤ J
 tests:J*K≤ N
 units:J^2*1024*Y≤ Z
 sides:4*R*J≤ Z
 room:K^2≤ H
 cap:K≤ P.card
 cut:Y^100≤ H
 law:vg P H N (2*R*Q^2) (scale P C/Y)
namespace Stage
variable (a:Stage P C H R Y J N K Q Z)
include a
lemma yp:0 < Y:=by linarith [a.base]
lemma rp:0 < R:=by linarith [a.small]
lemma qp:0 < Q:=by linarith [a.broad]
lemma nn:0≤ scale P C:=qw P a.pos
lemma np:0 < (P.card:ℝ):=kw.mpr a.nonempty
lemma yp₁:1≤ Y:=by linarith [a.base]
lemma toJ {n:ℕ} (hn:n≤110):Y^n≤ J:=
 (pow_le_pow_right₀ a.yp₁ hn).trans a.rows
lemma large:1≤ J:=by simpa using a.toJ (n:=0) (by decide)
lemma jp:0 < J:=one_pos.trans_le a.large
lemma zp:0 < Z:=by have:=a.yp; have:=a.jp; exact lt_of_lt_of_le (by positivity) a.units
lemma spend (hi:(I.card:ℝ)≤ J) :
  (I.card:ℝ)^2*jd P C Z≤ scale P C/Y:=by
 have hz:=a.zp
 have hp:=a.yp
 have h:(I.card:ℝ)^2*1024*Y≤ Z:=by apply kj _ a.units; gcongr
 rw [jd,←div_eq_mul_inv,div_mul_eq_mul_div,←mul_div_assoc,
  div_le_div_iff₀ hz hp]
 linarith only [kb h a.nn]
lemma qgZ (hi:(I.card:ℝ)≤ J)
  (hs:(P.card:ℝ)^2≤ R * ∑ i∈I,((F i).card:ℝ)) :
  (P.card:ℝ)^2*Q^2≤2*R*Q^2*(∑ i∈I,((F i).card:ℝ)) -
   (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2/Z):=by
 have hr:=a.rp
 have hi':4*R*I.card≤ Z:=(ka hi (by positivity)).trans a.sides
 have hq:=a.qp
 have hz:=a.zp
 have hl:(2*R*Q^2)*I.card*(2*(P.card:ℝ)^2/Z)≤(P.card:ℝ)^2*Q^2:=by
  rw [←mul_div_assoc,kL hz]
  linarith only [kb hi' (show 0≤(P.card:ℝ)^2*Q^2 by positivity)]
 linarith only [hl,kb hs (sq_nonneg Q)]
set_option maxHeartbeats 1800000 in
lemma select (h:Room K Z B) (hi:(I.card:ℝ)≤ J)
  (ho:(I:Set α).PairwiseDisjoint fun i=>X i ×ˢ X' i)
  (hu : ∀ i∈I,X i⊆P) (hv : ∀ i∈I,X' i⊆P)
  (hs:(P.card:ℝ)^2≤ R * ∑ i∈I,(((X i).card:ℝ)*(X' i).card)) :
  ∃ i∈I,Bed P (X i) (X' i) I (fun i=>X i ×ˢ X' i) C H K Q Z:=by
 have hr:=a.rp
 have hq:=a.qp
 have hn:=a.nn
 have hz:=a.zp
 have hk:=h.kpos
 have hp:=a.np
 obtain ⟨i,hi,hb,he⟩:=a.law.select ho (fun _ hx=>product_subset_product (hu _ hx) (hv _ hx))
  (by unfold jd; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
  ((kb hi hk.le).trans a.tests)
  (by positivity) (a.qgZ hi (by simpa only [card_product,Nat.cast_mul] using hs))
 rw [card_product,Nat.cast_mul,kL hz] at hb
 refine ⟨i,hi,a.toqi,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
 ·apply kt _ hp
  linarith only [hb,kb
   (ki.mpr (kk (hv i hi))) (show 0≤ Z*(X i).card by positivity)]
 ·apply kt _ hp
  linarith only [hb,kb
   (ki.mpr (kk (hu i hi))) (show 0≤ Z*(X' i).card by positivity)]
lemma compare (ht:Tiled D N) (hd:D⊆P ×ˢ P) (hs:(P.card:ℝ)^2≤ R*D.card) :
  Many P H (scale P C/Y) D D:=by
 apply a.law D hd ht
 apply hs.trans
 have hr:=a.rp
 have hq:1≤ Q^2:=kF (by linarith [a.broad])
 exact kb
  (by linarith only [hr,ka hq hr.le]) (ke _)
end Stage
end qa.Local
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y:𝕜} {i j k:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:ql} {b:Bool} {x y:ℂ} {A:Finset qd} {z:qd} {D:Finset qc} {p:Place F.K}
variable {α:Type*} [DecidableEq α] {I:Finset α} {G:α→ Finset qc} {C H K Q Z B M:ℝ} {m:ℕ}
lemma qof (a:Bed P U V I G C H K Q Z) {G':α→ Finset qc}
  (h : ∀ i∈I, ∀ z∈all P,z.1∈U ×ˢ V→ z.2∈G i→ z.2∈G' i) :
  Bed P U V I G' C H K Q Z:=by
 refine {a with tests:=?_}
 intro D hd ht hs
 obtain ⟨i,hi,A,ha,h₁,h₂,he⟩:=a.tests D hd ht hs
 exact ⟨i,hi,A,ha,h₁,fun _ hz=>h i hi _ (ha.direct.all hz) (hd (h₁ _ hz)) (h₂ _ hz),he⟩
def qeF (P U V:Finset ℂ) (F:ql) (I:Finset α)
  (G:α→ Finset qc) (M:ℝ):Prop:=
 ∃ (p:Place F.K) (b:Bool) (X:Axis P F b),
  M^50≤(prime p:ℝ)∧X.qD p U V ∧
  (∀ x∈U, ∀ y∈U,X.residue p x=X.residue p y) ∧
  ∀ i∈I, ∃ Y:Axis P F b, ∀ z∈all P,z.1∈U ×ˢ V→ z.2∈G i →
   val p (Y.delta z.2)=1
lemma qeF.qlp (a:Bed P U V I G C H K Q Z) (r:qo K Z B M k m)
  (f:qeF P U V F I G M):False:=by
 obtain ⟨p,b,X,hp,hx,hc,ht⟩:=f
 let Y (i:α):Axis P F b:=if hi:i∈I then (ht i hi).choose else X
 have hy (i:α) (hi:i∈I) :
   ∀ z∈all P,z.1∈U ×ˢ V→ z.2∈G i→ val p ((Y i).delta z.2)=1:=by
  simp only [Y,dif_pos hi]
  exact (ht i hi).choose_spec
 let G':=fun i=>(G i).filter fun s=>val p ((Y i).delta s)=1
 have a':Bed P U V I G' C H K Q Z:=qof a
  (fun i hi z hz hu hv=>kc.mpr ⟨hv,hy i hi z hz hu hv⟩)
 exact hp.not_gt (hx.qeY a' r hc
  (fun i _=>⟨Y i,fun _ hs=>(kc.mp hs).2⟩))
lemma qiP {R Y J N:ℝ} {L T:α→ Finset ℂ}
  (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hi:(I.card:ℝ)≤ J)
  (ho:(I:Set α).PairwiseDisjoint fun i=>L i ×ˢ T i)
  (hu : ∀ i∈I,L i⊆P) (hv : ∀ i∈I,T i⊆P)
  (hf : ∀ i∈I,qeF P (L i) (T i) F I (fun j=>L j ×ˢ T j) M) :
  R * ∑ i∈I,(((L i).card:ℝ)*(T i).card) < (P.card:ℝ)^2:=by
 by_contra! h
 obtain ⟨i,hi,b⟩:=a.select r.toRoom hi ho hu hv h
 exact (hf _ hi).qlp b r
end qa.qh
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {P U:Finset ℂ} {Z C H B:ℝ} {p:qc} {z:qd} {D:Finset qc} {A:Finset qd} {g:qb} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {I:Finset α}
set_option maxHeartbeats 1800000 in
lemma qbC (r:qi P C H) (a:Good P H A) (he:D⊆P ×ˢ P)
  (hl : ∀ z∈A,left z∈D) (f:qc→ι)
  (hf : ∀ z∈A, ∀ w∈A,ofPair z=ofPair w→ f (left z)=f (left w))
  (hz:1024≤ Z) (hh:Z^4≤ H)
  (hc : ∀ i,((bin D f i).card:ℝ)*Z^8≤(P.card:ℝ)^2) :
  (A.card:ℝ)≤ scale P C/Z:=by
 have hp:0 < Z:=by linarith
 have hr:1≤ Z:=by linarith
 have hn:=qw P r.pos
 have hs:2/Z^2≤1:=(div_le_one (by positivity)).mpr
  ((by linarith:2≤ Z).trans (le_self_pow₀ hr (by decide)))
 refine (qby r.sparse r.pos r.nonempty r.size a.all a.mid he hl f ?_
  (by positivity) hs).trans ?_
 ·intro g hg
  have hcnt:(marked A f g).card≤1:=by
   apply card_le_one.mpr
   intro i hi j hj
   obtain ⟨z,hz,ez,rfl⟩:=qX.mp hi
   obtain ⟨w,hw,ew,rfl⟩:=qX.mp hj
   exact hf _ hz _ hw (ez.trans ew.symm)
  refine (sum_le_card_nsmul _ _ (((2:ℝ)/Z^2)^2*P.card) ?_).trans ?_
  ·intro i _
   have h₁ : √((bin D f i).card:ℝ)≤ P.card/Z^4:=by
     refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
     rw [div_pow,←pow_mul,kM (by positivity)]
     exact hc i
   have h₂:(P.card:ℝ)/H≤ P.card/Z^4:=
     div_le_div_of_nonneg_left (ke _) (by positivity) hh
   rw [weight,div_pow,←pow_mul,div_mul_eq_mul_div,mul_div_assoc,show 2*2=(4:ℕ) by rfl]
   linarith only [h₁,h₂,show 0≤(P.card:ℝ)/Z^4 by positivity]
  ·rw [kv]
   exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcnt)
 ·rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
  have he':64*Z≤ Z^2:=by nlinarith
  linarith only [kb he' hn]
lemma qev (r:qi P C H) (a:Good P H A) (he:D⊆P ×ˢ P)
  (hl : ∀ z∈A,left z∈D)
  (hz:1024≤ Z) (hh:Z^4≤ H)
  (hc:(D.card:ℝ)*Z^8≤(P.card:ℝ)^2) :
  (A.card:ℝ)≤ scale P C/Z:=by
 apply qbC r a he hl (fun _=>()) (by intros; rfl) hz hh
 intro i
 exact (kb (ki.mpr (kk (kh _ D)))
  (by positivity)).trans hc
set_option maxHeartbeats 1800000 in
lemma qaV [AddCommGroup ι] (r:qi P C H) (a:Good P H A)
  (hz:1024≤ Z) (hh:Z^4≤ H)
  (f:ℂ→ι) (hl : ∀ z∈A, ¬weighty P f (Z^8) z.1.1)
  (hf : ∀ z∈A, ∀ w∈A,ofPair z=ofPair w →
   f z.2.1 - f z.1.1=f w.2.1 - f w.1.1) :
  (A.card:ℝ)≤ scale P C/Z:=by
 let U:=P.filter fun x => ¬weighty P f (Z^8) x
 have hs : ∀ z∈A,left z∈U ×ˢ P:=by
  intro z h
  obtain ⟨h₁,h₂,_⟩:=qm.mp (a.all h)
  exact kn.mpr ⟨kc.mpr ⟨(ku.mp h₁).1,hl _ h⟩,
   (ku.mp h₂).1⟩
 have hp:0 < Z:=by linarith
 apply qbC r a (product_subset_product (kh _ _) Subset.rfl) hs
  (fun p=>f p.2 - f p.1) hf hz hh
 intro i
 rw [←kM (by positivity:0 < Z^8)]
 rw [sq,mul_div_assoc]
 apply qg.jO (I:=P) (f:=Prod.snd) _ le_rfl (by positivity)
 ·intro B hb he
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  have h₁ : ¬weighty P f (Z^8) x.1:=
   (kc.mp (kn.mp (kc.mp (hb hx)).1).1).2
  unfold weighty loads at h₁
  apply kj _ ((kM (by positivity)).mpr (le_of_not_ge h₁))
  apply ki.mpr
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  ·intro y hy
   obtain ⟨h',hf'⟩:=kc.mp (hb hy)
   refine kc.mpr ⟨(kc.mp (kn.mp h').1).1,?_⟩
   have hh:f y.2 - f y.1=f x.2 - f x.1:=
     hf'.trans (kc.mp (hb hx)).2.symm
   rw [show y.2=x.2 from he _ hy _ hx] at hh
   exact sub_right_inj.mp hh
  ·exact fun _ ha _ hb h=>Prod.ext h (he _ ha _ hb)
 ·exact fun _ hx=>(kn.mp (kc.mp hx).1).2
end qa.Local
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {P U V:Finset ℂ} {Z C H R:ℝ} {z:qd} {D:Finset qc} {A:Finset qd} {α:Type*} [DecidableEq α]
variable {R Y J N K Q:ℝ} {I:Finset α} {F:α→ Finset qc} {X X':α→ Finset ℂ}
structure vz (P:Finset ℂ) (I:Finset α) (U V:α→ Finset ℂ):Prop where
 sub : ∀ i∈I,U i⊆P
 sub' : ∀ i∈I,V i⊆P
 disj:(I:Set α).PairwiseDisjoint U
 key : ∀ i∈I, ∀ j∈I, ∀ z∈all P,z.1∈U i ×ˢ V i→ z.2∈U j ×ˢ V j→ i=j
namespace vz
variable (a:Stage P C H R Y J N K Q Z) (h:vz P I X X')
include h
lemma sum : ∑ i∈I,((X i).card:ℝ)≤ P.card:=by
 rw [←Nat.cast_sum,←card_biUnion h.disj]
 exact ki.mpr (kk (biUnion_subset.mpr h.sub))
lemma trim {I':Finset α} (hi:I'⊆I) {W:α→ Finset ℂ} (hw : ∀ i∈I',W i⊆X i) :
  vz P I' W X' where
 sub i h:=(hw i h).trans (vz.sub (by assumption) i (hi h))
 sub' i ht:=h.sub' i (hi ht)
 disj:=fun _ ha _ hb he=>(h.disj (hi ha) (hi hb) he).mono (hw _ ha) (hw _ hb)
 key i ha j hb z hz hs ht:=h.key _ (hi ha) _ (hi hb) z hz
  (product_subset_product (hw i ha) Subset.rfl hs)
  (product_subset_product (hw j hb) Subset.rfl ht)
include a
lemma collect (hi:(I.card:ℝ)≤ N)
  (hs:(P.card:ℝ)^2≤ R * ∑ i∈I,(((X i).card:ℝ)*(X' i).card)) :
  ∃ A:Finset qd,Both P H A ∧
  (∀ z∈A, ∃ i∈I,z.1∈X i ×ˢ X' i∧z.2∈X i ×ˢ X' i) ∧
  scale P C/Y < A.card:=by
 let F:=fun i=>X i ×ˢ X' i
 have ho:(I:Set α).PairwiseDisjoint F:=fun _ hx _ hy he =>
  disjoint_product.mpr (Or.inl (h.disj hx hy he))
 have ht:Tiled (I.biUnion F) N:=
  (Tiled.biUnion ho (fun _ _=>Tiled.rect _ _)).mono (by simpa using hi)
 obtain ⟨A,ha,h₁,h₂,he⟩:=a.compare ht (biUnion_subset.mpr
  (fun _ hx=>product_subset_product (h.sub _ hx) (h.sub' _ hx)))
  (by rw [card_biUnion ho,Nat.cast_sum];simpa only [F,card_product,Nat.cast_mul] using hs)
 refine ⟨A,ha,?_,he⟩
 intro z hz
 obtain ⟨i,hi,hx⟩:=mem_biUnion.mp (h₁ _ hz)
 obtain ⟨j,hj,hy⟩:=mem_biUnion.mp (h₂ _ hz)
 have he:=h.key _ hi _ hj _ (ha.direct.all hz) hx hy
 subst j
 exact ⟨i,hi,hx,hy⟩
lemma light (hi:(I.card:ℝ)≤ N)
  (hl : ∀ i∈I,((X i).card:ℝ)*Y^8≤ P.card) :
  R * ∑ i∈I,(((X i).card:ℝ)*(X' i).card) < (P.card:ℝ)^2:=by
 by_contra! hs
 obtain ⟨A,ha,hb,he⟩:=h.collect a hi hs
 let D:=I.biUnion fun i=>X i ×ˢ X i
 apply he.not_ge
 have hy:=a.yp
 refine qev a.toqi ha.direct (D:=D) (biUnion_subset.mpr
  fun _ hx=>product_subset_product (h.sub _ hx) (h.sub _ hx)) ?_ a.base
  ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) ?_
 ·intro z hz
  obtain ⟨i,hi,h₁,h₂⟩:=hb _ hz
  exact mem_biUnion.mpr ⟨i,hi,kn.mpr ⟨(kn.mp h₁).1,(kn.mp h₂).1⟩⟩
 ·apply kj (kb (ki.mpr card_biUnion_le) (by positivity))
  rw [Nat.cast_sum,sum_mul,sq]
  apply kj _ (kb h.sum (ke P.card))
  rw [sum_mul]
  apply kq
  intro i h'
  rw [card_product,Nat.cast_mul,kp]
  exact ka (hl _ h') (ke _)
end vz
end qa.Local
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {P:Finset ℂ} {Z C H B R:ℝ} {z:qd} {D:Finset qc} {A:Finset qd} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {R Y J N K Q:ℝ} {I:Finset α} {X X':α→ Finset ℂ} {m:ℕ}
lemma Stage.budget (a:Stage P C H R Y J N K Q Z) (h:Room K Z B):J≤ N:=by
 have hk:1≤ K:=by linarith [h.ble,h.top]
 exact (le_mul_of_one_le_right a.jp.le hk).trans a.tests
set_option maxHeartbeats 1800000 in
lemma qnO [AddCommGroup ι] (a:Stage P C H R Y J N K Q Z)
  (h:vz P I X X') (hi:(I.card:ℝ)≤ N) (hi':(I.card:ℝ)≤ Y^8)
  (f:α→ℂ→ι)
  (hl : ∀ i∈I, ∀ x∈X i, ¬weighty P (f i) (Y^80) x)
  (hf : ∀ i∈I, ∃ m:qb→ι, ∀ z∈all P,z.1∈X i ×ˢ X' i →
   z.2∈X i ×ˢ X' i→ f i z.2.1 - f i z.1.1=m (ofPair z)) :
  R * ∑ i∈I,(((X i).card:ℝ)*(X' i).card) < (P.card:ℝ)^2:=by
 by_contra! hs
 obtain ⟨A,ha,hb,he⟩:=h.collect a hi hs
 have hp:=a.yp
 have hn:=a.nn
 have hz:1024≤ Y^10:=a.base.trans (le_self_pow₀ a.yp₁ (by decide))
 apply he.not_ge
 have hh:(I.card:ℝ)*(scale P C/Y^10)≤ scale P C/Y:=by
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
  have:(I.card:ℝ)*Y≤ Y^10:=
   (kb hi' hp.le).trans
     (by rw [←pow_succ]; exact pow_le_pow_right₀ a.yp₁ (by decide))
  linarith only [kb this hn]
 apply kj _ hh
 apply qbs (fun i z=>z.1∈X i ×ˢ X' i∧z.2∈X i ×ˢ X' i) hb
 intro i hm D hd hc
 obtain ⟨u,hu⟩:=hf _ hm
 apply qaV a.toqi (ha.direct.mono hd) hz
  (by rw [←pow_mul]; exact (pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) (f i)
 ·rw [←pow_mul]
  exact fun _ hx=>hl _ hm _ (kn.mp (hc _ hx).1).1
 ·intro z hz w hw hh'
  rw [hu _ (ha.direct.all (hd hz)) (hc _ hz).1 (hc _ hz).2,
   hu _ (ha.direct.all (hd hw)) (hc _ hw).1 (hc _ hw).2,hh']
set_option maxHeartbeats 1800000 in
lemma vz.reduce [AddCommGroup ι] (a:Stage P C H R Y J N K Q Z)
  (h:vz P I X X') (hi:(I.card:ℝ)≤ N) (f:α→ℂ→ι)
  (hf : ∀ i∈I, ∃ m:qb→ι, ∀ z∈all P,z.1∈X i ×ˢ X' i →
   z.2∈X i ×ˢ X' i→ f i z.2.1 - f i z.1.1=m (ofPair z)) :
  ∃ I'⊆I,(I'.card:ℝ)≤ Y^8 ∧
   R * ∑ i∈I,(((X i).card:ℝ)*(X' i).card) ≤
   R*(∑ i∈I',(((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card)
     + 2*(P.card:ℝ)^2:=by
 let I':=I.filter fun i=>(P.card:ℝ)≤(X i).card*Y^8
 have hs:I'⊆I:=kh _ _
 have hp:=a.yp
 have hn:=a.np
 have h':vz P I' X X':=h.trim hs (fun _ _=>Subset.rfl)
 have hc:(I'.card:ℝ)≤ Y^8:=by
  apply ky _ hn
  rw [←kv,←sum_const]
  apply kj (kq (fun i (hi:i∈I')=>(kc.mp hi).2))
  rw [←sum_mul,kK (Y^8)]
  exact kb h'.sum (by positivity)
 have h₁:=(h.trim (show I \ I'⊆I from sdiff_subset) (fun _ _=>Subset.rfl)).light a
  ((ki.mpr (kk sdiff_subset)).trans hi) (by
   intro i hx
   obtain ⟨hu,hv⟩:=mem_sdiff.mp hx
   exact le_of_not_ge (fun hc=>hv (kc.mpr ⟨hu,hc⟩)))
 let D:=fun i=>(X i).filter fun x => ¬ weighty P (f i) (Y^80) x
 have hd : ∀ i,D i⊆X i:=fun _=>kh _ _
 have h₂:=qnO a (h.trim hs (fun _ _=>hd _))
  ((ki.mpr (kk hs)).trans hi) hc f (fun _ _ _ hx=>(kc.mp hx).2)
  (fun i hi=>by
   obtain ⟨u,hu⟩:=hf _ (hs hi)
   exact ⟨u,fun z hz hu' hv'=>hu _ hz (product_subset_product (hd _) Subset.rfl hu')
     (product_subset_product (hd _) Subset.rfl hv')⟩)
 refine ⟨I',hs,hc,?_⟩
 have he:(∑ i∈I',(((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card) +
   (∑ i∈I',((D i).card:ℝ)*(X' i).card) =
   ∑ i∈I',((X i).card:ℝ)*(X' i).card:=by
  rw [←sum_add_distrib]
  refine kB rfl fun _ _ => ?_
  rw [←add_mul,←Nat.cast_add,card_filter_add_card_filter_not]
 have ht:=sum_sdiff (f:=fun i=>((X i).card:ℝ)*(X' i).card) hs
 linarith only [h₁,h₂,congrArg (R * ·) ht,congrArg (R * ·) he]
end qa.Local
end
end
section
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y u:𝕜} {i j k:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:ql} {b o:Bool} {x y:ℂ} {A:Finset qd} {z:qd} {g:qb} {D:Finset qc} {p:Place F.K}
variable {α:Type*} [DecidableEq α] {I:Finset α} {C H K Q Z B M:ℝ} {m:ℕ}
variable {Y R J N:ℝ} {U' V':α→ Finset ℂ} {q:ℤ}
namespace Axis
variable (X:Axis P F b)
def shell (p:Place F.K) (x:ℂ):=(val p (X.atPt x)).log
lemma qdy (hx:1 < val p (X.atPt x)) :
  val p (X.atPt x)=WithZero.exp (X.shell p x):=
 (WithZero.exp_log (zero_lt_one.trans hx).ne').symm
lemma outer {s:qc} (h₁:1 < val p (X.atPt s.1)) (h₂:val p (X.atPt s.2)≤1) :
  val p (X.delta s)=val p (X.atPt s.1):=
 (val p).map_sub_eq_of_lt_right (h₂.trans_lt h₁)
lemma qgq (hz:z∈all P) (h₁:1 < val p (X.atPt z.1.1))
  (h₂:val p (X.atPt z.1.2)≤1) (h₃:1 < val p (X.atPt z.2.1))
  (h₄:val p (X.atPt z.2.2)≤1) :
  X.shell p z.2.1 - X.shell p z.1.1=(val p (X.coeff X (ofPair z))).log:=by
 have he:X.delta z.2=X.coeff X (ofPair z)*X.delta z.1:=
  X.moved (o:=false) X hz
 have hh:=congrArg (val p) he
 rw [map_mul,X.outer h₁ h₂,X.outer h₃ h₄] at hh
 have hn:val p (X.coeff X (ofPair z))≠0:=
  (val p).ne_zero_iff.mpr (X.qax (o:=false) X hz)
 rw [shell,shell,hh,WithZero.log_mul hn (zero_lt_one.trans h₁).ne',add_sub_cancel_right]
set_option maxHeartbeats 1800000 in
lemma qfj (hu:U.Nonempty) (hu' : ∀ x∈U,1 < val p (X.atPt x))
  (hv:X.inside p V) (hc : ∀ x∈U,X.shell p x=q) :
  ∃ W:Axis P F b,W.qD p V U ∧ ∀ x∈V, ∀ y∈V,W.residue p x=W.residue p y:=by
 obtain ⟨x,hx⟩:=hu
 have hp:=hu' x hx
 have hp':=zero_lt_one.trans hp
 have hn:X.atPt x≠0:=(val p).ne_zero_iff.mp hp'.ne'
 let W:=X.adjust (X.atPt x)⁻¹ 0 (inv_ne_zero hn)
 have hc' (y) (hy:y∈U):val p (X.atPt y)=val p (X.atPt x):=by
  rw [X.qdy (hu' _ hy),X.qdy hp,hc _ hx,hc _ hy]
 have h₁ (y) (hy:y∈V):val p (W.atPt y) < 1:=by
  change val p ((X.atPt x)⁻¹*X.atPt y+0) < 1
  rw [add_zero,map_mul,map_inv₀,inv_mul_lt_iff₀ hp',mul_one]
  exact (hv y hy).trans_lt hp
 have h₂ (y) (hy:y∈U):val p (W.atPt y)=1:=by
  change val p ((X.atPt x)⁻¹*X.atPt y+0)=1
  rw [add_zero,map_mul,map_inv₀,hc' _ hy,inv_mul_cancel₀ hp'.ne']
 refine ⟨W,⟨?_,?_⟩,?_⟩
 ·intro y hy
  exact (mem_union.mp hy).elim (fun h=>(h₁ y h).le) (fun h=>(h₂ y h).le)
 ·intro s hs
  obtain ⟨ha,hb⟩:=kn.mp hs
  exact ((val p).map_sub_eq_of_lt_left ((h₁ _ ha).trans_eq (h₂ _ hb).symm)).trans (h₂ _ hb)
 ·intro y hy z hz
  exact ((qav (h₁ _ hy).le).mpr (h₁ _ hy)).trans
   ((qav (h₁ _ hz).le).mpr (h₁ _ hz)).symm
end Axis
structure qdN (P:Finset ℂ) (F:ql) (I:Finset α)
  (U V:α→ Finset ℂ) (M:ℝ):Prop where
 sep:vz P I U V
 out : ∀ i∈I, ∃ (p:Place F.K) (b:Bool) (X:Axis P F b),
  M^50≤(prime p:ℝ)∧(∀ x∈U i,1 < val p (X.atPt x))∧X.inside p (V i)
variable {ι:Type*} [DecidableEq ι] {f:α→ℂ→ι}
set_option maxHeartbeats 1800000 in
lemma qoB (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (s:vz P I U' V') (hi:(I.card:ℝ)≤ Y^8)
  (hb : ∀ i∈I,(((U' i).image (f i)).card:ℝ)≤ Y^80)
  (hf : ∀ i∈I, ∃ (p:Place F.K) (b:Bool),M^50≤(prime p:ℝ) ∧
   ∀ j∈(U' i).image (f i), ∃ X:Axis P F b,
   X.qD p (V' i) ((U' i).filter (fun x=>f i x=j)) ∧
   ∀ x∈V' i, ∀ y∈V' i,X.residue p x=X.residue p y) :
  R * ∑ i∈I,(((U' i).card:ℝ)*(V' i).card) < (P.card:ℝ)^2:=by
 let T:=fun i=>(U' i).image (f i)
 let L:=I.sigma (α:=fun _=>ι) T
 let W:=fun j:(Σ _:α,ι)=>(U' j.1).filter (fun x=>f j.1 x=j.2)
 let D:=fun j:(Σ _:α,ι)=>V' j.1
 have hc:(L.card:ℝ)≤ J:=by
  rw [show L.card = ∑ i∈I,(T i).card from card_sigma _ _,Nat.cast_sum]
  apply kj (sum_le_card_nsmul _ _ _ hb)
  rw [kv]
  exact (kb hi (by positivity:0≤ Y^80)).trans
   (by rw [←pow_add]; exact a.toJ (by decide))
 have hw : ∀ j,W j⊆U' j.1:=fun _=>kh _ _
 have ho:(L:Set (Σ _:α,ι)).PairwiseDisjoint W:=by
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
  by_cases h:i=j
  ·subst j
   apply disjoint_left.mpr
   intro u hx hy
   have hxy:x=y:=(kc.mp hx).2.symm.trans (kc.mp hy).2
   exact hne (by rw [hxy])
  ·exact (s.disj (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 h).mono (hw _) (hw _)
 have h₁ : ∀ j∈L,W j⊆P:=
  fun j hj=>(hw j).trans (s.sub _ (mem_sigma.mp hj).1)
 have h₂ : ∀ j∈L,D j⊆P:=fun j hj=>s.sub' _ (mem_sigma.mp hj).1
 have he:(∑ j∈L,((D j).card:ℝ)*(W j).card) =
   ∑ i∈I,((U' i).card:ℝ)*(V' i).card:=by
  rw [sum_sigma]
  apply kB rfl
  intro i _
  dsimp only [D,W,T]
  rw [←mul_sum,←Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
   filter_true_of_mem (fun _ hx=>kf _ hx),kK]
 rw [←he]
 apply qiP (F:=F) a r hc (fun _ hx _ hy he =>
  disjoint_product.mpr (Or.inr (ho hx hy he))) h₂ h₁
 intro i hi
 obtain ⟨p,b,hp,hh⟩:=hf _ (mem_sigma.mp hi).1
 obtain ⟨X,hx,hc⟩:=hh _ (mem_sigma.mp hi).2
 refine ⟨p,b,X,hp,hx,hc,?_⟩
 intro j hj
 by_cases he:i.1=j.1
 ·obtain ⟨A,ha,_⟩:=hh _ (he.symm ▸ (mem_sigma.mp hj).2 :
   j.2∈(U' i.1).image (f i.1))
  refine ⟨A,fun _ _ _ ht=>ha.cut _ ?_⟩
  change _∈(V' j.1) ×ˢ (U' j.1).filter (fun x=>f j.1 x=j.2) at ht
  rw [←he] at ht
  exact ht
 ·refine ⟨X,fun z hz hu hv=>(he ?_).elim⟩
  apply s.key _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hj).1 _ (qca hz)
  ·exact kn.mpr ⟨hw _ (kn.mp hu).2,(kn.mp hu).1⟩
  ·exact kn.mpr ⟨hw _ (kn.mp hv).2,(kn.mp hv).1⟩
set_option maxHeartbeats 1800000 in
lemma qdN.area (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (h:qdN P F I U' V' M) (hi:(I.card:ℝ)≤ N) :
  R * ∑ i∈I,(((U' i).card:ℝ)*(V' i).card) < 3*(P.card:ℝ)^2:=by
 have hr : ∀ i∈I, ∃ f:ℂ→ℤ,
   (∃ m:qb→ℤ, ∀ z∈all P,z.1∈U' i ×ˢ V' i→ z.2∈U' i ×ˢ V' i →
     f z.2.1 - f z.1.1=m (ofPair z)) ∧
   ∃ (p:Place F.K) (b:Bool),M^50≤(prime p:ℝ) ∧
     ∀ W⊆U' i,W.Nonempty→(∀ x∈W, ∀ y∈W,f x=f y) →
     ∃ X:Axis P F b,X.qD p (V' i) W ∧
       ∀ x∈V' i, ∀ y∈V' i,X.residue p x=X.residue p y:=by
  intro i hi
  obtain ⟨p,b,X,hp,hu,hv⟩:=h.out i hi
  refine ⟨X.shell p,⟨fun g=>(val p (X.coeff X g)).log,?_⟩,p,b,hp,?_⟩
  ·intro z hz h₁ h₂
   exact X.qgq hz (hu _ (kn.mp h₁).1) (hv _ (kn.mp h₁).2)
     (hu _ (kn.mp h₂).1) (hv _ (kn.mp h₂).2)
  ·intro W hw hn he
   obtain ⟨x,hx⟩:=hn
   exact X.qfj ⟨x,hx⟩ (fun _ hy=>hu _ (hw hy)) hv (fun y hy=>he y hy x hx)
 choose! f hf hs using hr
 obtain ⟨L,hl,hc,he⟩:=h.sep.reduce a hi f hf
 let D:=fun i=>(U' i).filter (weighty P (f i) (Y^80))
 have hd (i):D i⊆U' i:=kh _ _
 have H₁:=h.sep.trim hl (fun i _=>hd i)
 have h₂ : ∀ i∈L,(((D i).image (f i)).card:ℝ)≤ Y^80:=by
  intro i hx
  apply kj _ (jl a.nonempty (f i) (kI a.yp.le 80))
  apply ki.mpr
  refine kk (image_subset_iff.mpr (fun x hx' => ?_))
  exact (kc.mp hx').2.mem (h.sep.sub i (hl hx) (hd _ hx'))
 have hh:R * ∑ i∈L,((D i).card:ℝ)*(V' i).card < (P.card:ℝ)^2:=by
  apply qoB a r H₁ hc h₂
  intro i hi
  obtain ⟨p,b,hp,hx⟩:=hs _ (hl hi)
  refine ⟨p,b,hp,?_⟩
  intro j hj
  obtain ⟨x,hx',rfl⟩:=kg.mp hj
  exact hx _ ((kh _ _).trans (hd _)) ⟨x,kc.mpr ⟨hx',rfl⟩⟩
   (fun _ hy _ hz=>(kc.mp hy).2.trans (kc.mp hz).2.symm)
 apply he.trans_lt
 change R * ∑ i∈L,((D i).card:ℝ)*(V' i).card+2*(P.card:ℝ)^2 < _
 linarith only [hh]
lemma qlx (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (X:Axis P F b) (hp:M^50≤(prime p:ℝ)) (hu:U⊆P) (hv:V⊆P)
  (hu' : ∀ x∈U,1 < val p (X.atPt x)) (hv':X.inside p V) :
  R*(U.card:ℝ)*V.card < 3*(P.card:ℝ)^2:=by
 have h:qdN P F {()} (fun _=>U) (fun _=>V) M:=
  ⟨⟨fun _ _=>hu,fun _ _=>hv,
   fun _ _ _ _ h=>(h (Subsingleton.elim _ _)).elim,fun _ _ _ _ _ _ _ _ =>
     Subsingleton.elim _ _⟩,
   fun _ _=>⟨p,b,X,hp,hu',hv'⟩⟩
 have hh:=h.area a r (by simpa using a.large.trans (a.budget r.toRoom))
 simpa [kp] using hh
namespace Axis
def interior (X:Axis P F b) (p:Place F.K) (U:Finset ℂ):=
 U.filter fun x=>val p (X.atPt x)≤1
lemma qar (X:Axis P F b) (p:Place F.K) (U:Finset ℂ) :
  X.inside p (X.interior p U):=fun _ hx=>(kc.mp hx).2
lemma outside {X:Axis P F b} (hx:x∈U \ X.interior p U):1 < val p (X.atPt x):=
 lt_of_not_ge fun h=>(mem_sdiff.mp hx).2 (kc.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
lemma inside.unit {X:Axis P F b} (h:X.inside p U) {s:qc}
  (ha:s.1∈U) (hb:s.2∈U) (he:X.residue p s.1≠X.residue p s.2) :
  val p (X.delta s)=1:=by
 apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
 exact le_of_not_gt fun hc=>he (((jq (h _ hb) (h _ ha)).mpr hc).symm)
def radius (X:Axis P F b) (p:Place F.K) (s:qc):=val p (X.delta s)
lemma qgK (X:Axis P F b) (p:Place F.K) {s:qc}
  (hs:0 < X.radius p s) :
  ∃ Z:Axis P F b,
   (∀ x,val p (Z.atPt x)≤1 ↔ X.radius p (s.1,x)≤ X.radius p s) ∧
   ∀ t,val p (Z.delta t) < 1 ↔ X.radius p t < X.radius p s:=by
 have hn:=(val p).ne_zero_iff.mp (show val p (X.delta s)≠0 from hs.ne')
 let u:=(X.delta s)⁻¹
 let Z:=X.adjust u (-(u*X.atPt s.1)) (inv_ne_zero hn)
 refine ⟨Z,?_,?_⟩
 ·intro x
  change val p (u*_ + - _)≤1 ↔ _
  rw [←sub_eq_add_neg,←mul_sub,map_mul]
  change (val p (X.delta s)⁻¹*X.radius p (s.1,x)≤1) ↔ _
  rw [map_inv₀,inv_mul_le_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
  rfl
 ·intro t
  change val p ((u*_+_) - (u*_+_)) < 1 ↔ _
  rw [add_sub_add_right_eq_sub,←mul_sub,map_mul]
  change (val p (X.delta s)⁻¹*X.radius p t < 1) ↔ _
  rw [map_inv₀,inv_mul_lt_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
  rfl
lemma qdb {r:ℝ} (X:Axis P F b) (p:Place F.K)
  (hu:U⊆P) (hr:1 < r) (hc:r≤ U.card) :
  ∃ s∈U ×ˢ U,0 < X.radius p s ∧ ∀ t∈U ×ˢ U,X.radius p t≤ X.radius p s:=by
 have hh:1 < U.card:=by exact_mod_cast (hr.trans_le hc)
 obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp hh
 have ht:(x,y)∈U ×ˢ U:=kn.mpr ⟨hx,hy⟩
 obtain ⟨s,hs,hmax⟩:=exists_max_image _ (X.radius p) ⟨_,ht⟩
 refine ⟨s,hs,lt_of_lt_of_le ?_ (hmax _ ht),hmax⟩
 exact lt_of_le_of_ne zero_le ((val p).ne_zero_iff.mpr (X.qbt
  (ku.mpr ⟨hu hx,hu hy,hne⟩:(x,y)∈P.offDiag))).symm
set_option maxHeartbeats 1800000 in
lemma ball {r:ℝ} (X:Axis P F b) (p:Place F.K)
  (hu:U⊆P) (hr:1 < r) (hc:r≤ U.card) :
  ∃ Z:Axis P F b,r≤(Z.interior p U).card ∧
   ∀ i,qa.freq (Z.interior p U) (Z.residue p) i < r:=by
 let good:=fun s=>0 < X.radius p s ∧
  r≤((U.filter fun x=>X.radius p (s.1,x)≤ X.radius p s).card:ℝ)
 have hn:((U ×ˢ U).filter good).Nonempty:=by
  obtain ⟨s,hs,hp,hmax⟩:=X.qdb p hu hr hc
  refine ⟨s,kc.mpr ⟨hs,hp,?_⟩⟩
  rw [filter_true_of_mem (fun x hx=>hmax (s.1,x) (kn.mpr ⟨(kn.mp hs).1,hx⟩))]
  exact hc
 obtain ⟨s,hs,hmin⟩:=exists_min_image _ (X.radius p) hn
 obtain ⟨Z,hz,hz'⟩:=X.qgK p (kc.mp hs).2.1
 refine ⟨Z,?_,?_⟩
 ·simpa only [interior,hz] using (kc.mp hs).2.2
 intro i
 by_contra! hh
 let D:=(Z.interior p U).filter fun x=>Z.residue p x=i
 have hd:D⊆Z.interior p U:=kh _ _
 have hd':D⊆U:=hd.trans (kh _ _)
 obtain ⟨t,ht,hp,hmax⟩:=X.qdb p (hd'.trans hu) hr hh
 obtain ⟨h₁,h₂⟩:=kn.mp ht
 have he:good t:=
  ⟨hp,kj hh (ki.mpr (kk (show D⊆_ from
   fun x hx=>kc.mpr ⟨hd' hx,hmax _ (kn.mpr ⟨h₁,hx⟩)⟩)))⟩
 apply (hmin t (kc.mpr ⟨product_subset_product hd' hd' ht,he⟩)).not_gt
 apply (hz' t).mp
 exact (jq (kc.mp (hd h₂)).2 (kc.mp (hd h₁)).2).mp
  ((kc.mp h₂).2.trans (kc.mp h₁).2.symm)
end Axis
abbrev Pair (P:Finset ℂ) (F:ql):=(b:Bool)→ Axis P F b
namespace Pair
variable (X:Pair P F)
def product (p:Place F.K) (s:qc):=
 val p ((X false).delta s)*val p ((X true).delta s)
lemma both (p:Place F.K) (b:Bool) (s:qc) :
  product X p s=val p ((X b).delta s)*val p ((X (!b)).delta s):=by
 cases b
 · rfl
 ·exact kK _ _
lemma qcm (p:Place F.K) (hz:z∈all P) :
  product X p z.1=product X p z.2:=by
 have hp:(X false).coeff (X false) (ofPair z)*(X true).coeff (X true) (ofPair z)=1:=by
  apply Subtype.ext
  have hh:=(X false).qbG (o:=false) (X false) (X true) (X true)
   (qdF _ hz) (vl _ hz)
  have hr (b):=div_self (X b).nz
  exact hh.trans (by rw [hr,hr,one_mul];rfl)
 have hs (b):(X b).delta z.2=(X b).coeff (X b) (ofPair z)*(X b).delta z.1:=
  (X b).moved (o:=false) (X b) hz
 unfold product
 rw [←map_mul,←map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]
def common (p:Place F.K) (S:Finset ℂ):=
 S.filter fun x => ∀ b,val p ((X b).atPt x)≤1
def bad (p:Place F.K) (S:Finset ℂ):=S \ common X p S
variable {X}
lemma qaL:x∈common X p U ↔ x∈U ∧ ∀ b,val p ((X b).atPt x)≤1:=
 kc
lemma qcG:x∈bad X p U ↔ x∈U ∧ ∃ b,1 < val p ((X b).atPt x):=by
 simp only [bad,mem_sdiff,qaL,not_and,not_forall,not_le]
 exact ⟨fun h=>⟨h.1,h.2 h.1⟩,fun h=>⟨h.1,fun _=>h.2⟩⟩
lemma within (h:U⊆common X p P) (b:Bool):(X b).inside p U:=
 fun _ hx=>(qaL.mp (h hx)).2 b
lemma bound (h:U⊆common X p P) (b:Bool) {s:qc}
  (hs:s∈U ×ˢ U):val p ((X b).delta s)≤1:=
 (Valuation.map_sub _ _ _).trans (max_le
  (within h b _ (kn.mp hs).2) (within h b _ (kn.mp hs).1))
lemma qgE {s:qc} (hs:s∈common X p P ×ˢ common X p P) :
  product X p s≤1:=
 mul_le_one₀ (bound Subset.rfl _ hs) zero_le (bound Subset.rfl _ hs)
lemma qfT (b:Bool) (hz:z∈all P) (hu:z.2∈common X p P ×ˢ common X p P)
  (hs:product X p z.1=1):val p ((X b).delta z.2)=1:=by
 have h:=bound Subset.rfl b hu
 have ht:=bound Subset.rfl (!b) hu
 rw [qcm X p hz,both X p b] at hs
 exact le_antisymm h (hs.ge.trans (mul_le_of_le_one_right zero_le ht))
structure jR (X:Pair P F) (p:Place F.K):Prop where
 near:16*(bad X p P).card≤ P.card
 small : ∀ b i,16*(((X b).interior p P).filter (fun x=>(X b).residue p x=i)).card≤ P.card
lemma jR.shrink (h:jR X p) (hu:U⊆common X p P) (b:Bool) (i) :
  16*(U.filter (fun x=>(X b).residue p x=i)).card≤ P.card:=by
 apply kj _ (h.small b i)
 gcongr
 exact fun _ hx=>kc.mpr ⟨(qaL.mp (hu hx)).1,within hu b _ hx⟩
end Pair
namespace Pair
set_option maxHeartbeats 1800000 in
lemma balance (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hR:4096≤ R) (hn:16 < (P.card:ℝ))
  (h:jD P F) (hp:M^50≤(prime p:ℝ)) :
  ∃ X:Pair P F,jR X p:=by
 have hr:1 < (P.card:ℝ)/16:=by linarith
 have hc:(P.card:ℝ)/16≤ P.card:=by linarith
 choose X hm hs using fun b =>
  (Axis.original h b).ball p (Subset.refl P) hr hc
 refine ⟨X,?_,?_⟩
 ·let D:=fun b=>P \ (X b).interior p P
  have ht (b:Bool):32*(D b).card≤ P.card:=by
   have hy:=qlx (V:=(X b).interior p P) a r (X b) hp sdiff_subset (kh _ P)
     (U:=D b) (fun _ hx=>Axis.outside hx) ((X b).qar p P)
   have hv:(32:ℝ)*(D b).card≤ P.card:=by
     have hu:=a.rp
     apply ky _ a.np
     have h':=ka (hm b)
       (show 0≤ R*(D b).card by positivity)
     have h'':=kb hR
       (show 0≤(D b).card*(P.card:ℝ) by positivity)
     linarith only [hy,h',h'',sq_nonneg (P.card:ℝ)]
   exact_mod_cast hv
  have he:bad X p P⊆D false ∪ D true:=by
   intro x hx
   obtain ⟨h₁,b,h₂⟩:=qcG.mp hx
   have h₃:x∈D b:=mem_sdiff.mpr ⟨h₁,fun h=>h₂.not_ge (kc.mp h).2⟩
   cases b
   ·exact mem_union_left _ h₃
   ·exact mem_union_right _ h₃
  have:=(kk he).trans (card_union_le ..)
  have:=ht true
  have:=ht false
  omega
 ·intro b i
  have hh:=hs b i
  unfold qa.freq at hh
  have:(16:ℝ)*(((X b).interior p P).filter (fun x=>(X b).residue p x=i)).card ≤
     P.card:=by linarith only [hh]
  exact_mod_cast this
variable {X:Pair P F}
lemma jR.partner (h:jR X p) (hv:V⊆common X p P)
  (hl:P.card≤4*V.card) (b:Bool) (U:Finset ℂ) :
  ∃ S⊆U, ∃ T⊆V,U.card≤2*S.card∧V.card≤4*T.card ∧
   ∀ x∈S, ∀ y∈T,1≤ val p ((X b).atPt y - (X b).atPt x):=by
 have ht (i):4*(V.filter fun x=>(X b).residue p x=i).card≤ V.card:=by
  have:=h.shrink hv b i
  omega
 obtain ⟨S,hs,T,ht,ha,hc,he⟩:=qfy (D:=U) _ ht
 refine ⟨S,hs,T,ht,ha,hc,?_⟩
 intro x hx y hy
 have hh:=within hv b y (ht hy)
 rcases le_or_gt (val p ((X b).atPt x)) 1 with hi|hi
 ·exact le_of_not_gt fun h=>he _ hx _ hy (((jq hh hi).mpr h).symm)
 ·rw [(val p).map_sub_eq_of_lt_right (hh.trans_lt hi)]
  exact hi.le
lemma jR.qmJ (h:jR X p) (hu:U⊆bad X p P)
  (hv:V⊆common X p P) (hl:P.card≤2*V.card) :
  ∃ S⊆U, ∃ T⊆V,U.card≤4*S.card∧P.card≤8*T.card ∧
   (∀ s∈S ×ˢ T,1 < product X p s) ∧
   ∃ b,(∀ x∈S,1 < val p ((X b).atPt x))∧(X b).inside p T:=by
 have hh : ∃ b, ∃ D⊆U,U.card≤2*D.card ∧ ∀ x∈D,1 < val p ((X b).atPt x):=by
  obtain ⟨D,hd,hl,hf⟩:=qlG (D:=U) fun x=>1 < val p ((X false).atPt x)
  rcases hf with hf|hf
  ·exact ⟨false,D,hd,hl,hf⟩
  refine ⟨true,D,hd,hl,?_⟩
  intro x hx
  obtain ⟨b,hb⟩:=(qcG.mp (hu (hd hx))).2
  cases b
  ·exact (hf x hx hb).elim
  ·exact hb
 obtain ⟨b,D,hd,hd',hd''⟩:=hh
 obtain ⟨S,hs,T,ht,ha,hc,he⟩:=h.partner hv (by omega) (!b) D
 refine ⟨S,hs.trans hd,T,ht,by omega,by omega,?_,b,fun _ hx=>hd'' _ (hs hx),
  within (ht.trans hv) b⟩
 intro s hst
 obtain ⟨hx,hy⟩:=kn.mp hst
 rw [both X p b,(X b).outer (hd'' _ (hs hx)) (within hv b _ (ht hy))]
 exact one_lt_mul_of_lt_of_le (hd'' _ (hs hx)) (he _ hx _ hy)
end Pair
end qa.qh
namespace qa.qh
open qa.qk qb Local
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {x y:𝕜} {i j k:ℕ}
open Spin
variable {P U V:Finset ℂ} {F:ql} {b:Bool} {x y:ℂ} {A:Finset qd} {z:qd} {D:Finset qc} {p:Place F.K}
variable {α:Type*} [DecidableEq α] {I:Finset α} {G:α→ Finset qc} {C H K Q Z B M:ℝ} {m:ℕ}
variable {Y R J N:ℝ} {q:ℤ}
variable {ps:α→ Place F.K} {axes:α→ Pair P F}
lemma qhB (a:Stage P C H R Y J N K Q Z)
  {D U V:α→ Finset ℂ} (hc : ∀ i∈I,(D i).card≤4*(U i).card)
  (hd : ∀ i∈I,P.card≤8*(V i).card)
  (he:R * ∑ i∈I,(((U i).card:ℝ)*(V i).card) < 3*(P.card:ℝ)^2) :
  R*((I.biUnion D).card:ℝ) < 96*P.card:=by
 have hr:=a.rp
 have hn:=a.np
 apply lt_of_mul_lt_mul_right _ hn.le
 rw [kp]
 apply lt_of_le_of_lt (ka (kb
  (ki.mpr card_biUnion_le) hn.le) hr.le)
 rw [Nat.cast_sum,sum_mul]
 have hh : ∑ i∈I,((D i).card:ℝ)*P.card ≤
   32 * ∑ i∈I,(((U i).card:ℝ)*(V i).card):=by
  rw [mul_sum]
  apply kq
  intro i hi
  have h₁:((D i).card:ℝ)≤4*(U i).card:=by exact_mod_cast hc _ hi
  have h₂:(P.card:ℝ)≤8*(V i).card:=by exact_mod_cast hd _ hi
  exact (kJ h₁ h₂ hn.le (by positivity)).trans_eq (by ring)
 linarith only [ka hh hr.le,he]
namespace Pair
lemma qfS {S:Finset ℂ} {X:Pair P F} (hs:S⊆P)
  (h:Disjoint S (bad X p P)):S⊆common X p P:=by
 intro x hx
 exact of_not_not fun he=>disjoint_left.mp h hx (mem_sdiff.mpr ⟨hs hx,he⟩)
def removed (P:Finset ℂ) (I:Finset α) (ps:α→ Place F.K) (axes:α→ Pair P F):=
 I.biUnion fun i=>bad (axes i) (ps i) P
set_option maxHeartbeats 1800000 in
lemma qlv (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hi:(I.card:ℝ)≤ N) (hp : ∀ i∈I,M^50≤(prime (ps i):ℝ))
  (hh : ∀ i∈I,jR (axes i) (ps i))
  (hc:P.card≤2*(P \ removed P I ps axes).card) :
  R*((removed P I ps axes).card:ℝ) < 96*P.card:=by
 let G:=fun i=>bad (axes i) (ps i) P
 let V:=P \ removed P I ps axes
 have ht (i) (hi:i∈I):V⊆common (axes i) (ps i) P:=
  qfS sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
   (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hy⟩)))
 obtain ⟨D,ho,hs,he,hd⟩:=qkE I G
 choose! U h₁ T h₂ h₃ h₄ ha hb using fun i hi =>
  (hh i hi).qmJ (hs i hi) (ht i hi) hc
 have hu (i) (hi:i∈I):U i⊆P:=((h₁ i hi).trans (hs i hi)).trans sdiff_subset
 have hv (i) (hi:i∈I):T i⊆P:=(h₂ i hi).trans sdiff_subset
 have hl (i) (hi:i∈I) (j) (hj:j∈I) (hx:Disjoint (D j) (G i))
   {s:qc} (hs:s∈U j ×ˢ T j):product (axes i) (ps i) s≤1:=
  qgE (product_subset_product
   (qfS (hu j hj) (hx.mono_left (h₁ j hj))) ((h₂ j hj).trans (ht i hi)) hs)
 have hf:qdN P F I U T M:=by
  refine ⟨⟨hu,hv,ho.mono_on (fun i hi=>h₁ i hi),?_⟩,?_⟩
  ·intro i hi j hj z hz hx hy
   by_contra hne
   rcases hd i hi j hj hne with ht|ht
   · have he':=hl j hj i hi ht hx
     rw [qcm _ _ hz] at he'
     exact (ha _ hj _ hy).not_ge he'
   · have he':=hl i hi j hj ht hy
     rw [←qcm _ _ hz] at he'
     exact (ha _ hi _ hx).not_ge he'
  ·intro i hi
   obtain ⟨b,hb⟩:=hb _ hi
   exact ⟨ps i,b,axes i b,hp i hi,hb⟩
 have hy:=qhB a h₃ h₄ (hf.area a r hi)
 rw [he] at hy
 exact hy
set_option maxHeartbeats 1800000 in
lemma qlu (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hR:4096≤ R) (hi:(I.card:ℝ)≤ N) (hp : ∀ i∈I,M^50≤(prime (ps i):ℝ))
  (hh : ∀ i∈I,jR (axes i) (ps i)) :
  R*((removed P I ps axes).card:ℝ) < 96*P.card:=by
 induction I using Finset.induction_on with
 | empty=>simpa [removed] using a.np
 | @insert i I h ih =>
  have hc:=ih ((ki.mpr (kk (subset_insert i I))).trans hi)
   (fun _ hj=>hp _ (mem_insert_of_mem hj)) (fun _ hj=>hh _ (mem_insert_of_mem hj))
  have hl:16*(removed P I ps axes).card≤ P.card:=by
   have:(16:ℝ)*(removed P I ps axes).card≤ P.card:=by
     linarith only [hc,a.np,kb hR (ke
       (removed P I ps axes).card)]
   exact_mod_cast this
  apply qlv a r hi hp hh
  have ht:=(hh i (mem_insert_self ..)).near
  have he:(removed P (insert i I) ps axes).card ≤
     (bad (axes i) (ps i) P).card+(removed P I ps axes).card:=by
   unfold removed;rw [biUnion_insert];exact card_union_le ..
  have:=card_le_card_sdiff_add_card (s:=P) (t:=removed P (insert i I) ps axes)
  omega
set_option maxHeartbeats 1800000 in
lemma integral (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hR:4096≤ R) (hi:(I.card:ℝ)≤ N) (hp : ∀ i∈I,M^50≤(prime (ps i):ℝ))
  (hh : ∀ i∈I,jR (axes i) (ps i)) :
  ∃ S⊆P,R*((P \ S).card:ℝ) < 96*P.card∧P.card≤2*S.card ∧
   ∀ i∈I,S⊆common (axes i) (ps i) P:=by
 have hc:=qlu a r hR hi hp hh
 refine ⟨P \ removed P I ps axes,sdiff_subset,?_,?_,?_⟩
 ·refine lt_of_le_of_lt (ka (ki.mpr
   (kk (show P \ (P \ removed P I ps axes)⊆removed P I ps axes by
     intro x hx
     exact of_not_not (fun h=>(mem_sdiff.mp hx).2
       (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))))) a.rp.le) hc
 ·have hn:2*(removed P I ps axes).card≤ P.card:=by
   have:(2:ℝ)*(removed P I ps axes).card≤ P.card:=by
     linarith only [hc,a.np,kb hR (ke
       (removed P I ps axes).card)]
   exact_mod_cast this
  have:=card_le_card_sdiff_add_card (s:=P) (t:=removed P I ps axes)
  omega
 ·intro i hm
  exact qfS sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
   (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hm,hy⟩)))
end Pair
namespace Pair
variable {X:Pair P F}
set_option maxHeartbeats 1800000 in
lemma jR.qle (h:jR X p) (hu:U⊆common X p P)
  (hl:3*P.card≤4*U.card) (hv:V⊆U) (b:Bool) (i:Res p)
  (hc : ∀ x∈V,(X b).residue p x=i) :
  ∃ S⊆V, ∃ T⊆U,V.card≤2*S.card∧P.card≤8*T.card ∧
   (X b).qD p S T ∧ ∀ s∈S ×ˢ T,product X p s=1:=by
 let D:=U.filter fun y => ¬ (X b).residue p y=i
 have hd:D⊆U:=kh _ _
 have hh:P.card≤2*D.card:=by
  have:=h.shrink hu b i
  have:=card_filter_add_card_filter_not (s:=U) (fun x=>(X b).residue p x=i)
  unfold D
  omega
 obtain ⟨S,hs,T,ht,he,hm,hn⟩:=h.partner (hd.trans hu) (by omega) (!b) V
 have hl':=union_subset (hs.trans hv) (ht.trans hd)
 have hs':S ×ˢ T⊆U ×ˢ U:=product_subset_product (hs.trans hv) (ht.trans hd)
 have hu':=within hu b
 have ha:(X b).units p (S ×ˢ T):=by
  intro s hst
  obtain ⟨hx,hy⟩:=kn.mp hst
  exact hu'.unit (hv (hs hx)) (hd (ht hy)) (fun h =>
   (kc.mp (ht hy)).2 (h.symm.trans (hc _ (hs hx))))
 refine ⟨S,hs,T,ht.trans hd,he,by omega,⟨within (hl'.trans hu) b,ha⟩,?_⟩
 intro s hst
 rw [both X p b,ha s hst,one_mul]
 exact le_antisymm (bound hu _ (hs' hst))
  (hn _ (kn.mp hst).1 _ (kn.mp hst).2)
set_option maxHeartbeats 1800000 in
lemma clean (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hp : ∀ i∈I,M^50≤(prime (ps i):ℝ))
  (hh : ∀ i∈I,jR (axes i) (ps i))
  (hu:U⊆P) (hl:3*P.card≤4*U.card)
  (hs : ∀ i∈I,U⊆common (axes i) (ps i) P) :
  ∃ S⊆U,R*((U \ S).card:ℝ) < 96*P.card ∧
   ∀ i∈I, ∀ b t,qa.freq S ((axes i b).residue (ps i)) t*J < P.card:=by
 let q:=fun D:Finset ℂ=>(P.card:ℝ)≤ J*D.card ∧
  ∃ i∈I, ∃ b t, ∀ x∈D,(axes i b).residue (ps i) x=t
 obtain ⟨L,hL,ho,hd,he⟩:=qmO a.nonempty hu a.jp.le q (fun _ _ h=>h.1)
 have hc : ∀ D∈L, ∃ S⊆D, ∃ T⊆U,D.card≤2*S.card∧P.card≤8*T.card ∧
   ∃ (p:Place F.K) (b:Bool) (A:Axis P F b),M^50≤(prime p:ℝ)∧A.qD p S T ∧
   (∀ x∈S, ∀ y∈S,A.residue p x=A.residue p y) ∧
   ∀ z∈all P,z.1∈S ×ˢ T→ z.2∈U ×ˢ U→ val p (A.delta z.2)=1:=by
  intro D h
  obtain ⟨hD,_,i,hi,b,t,ht⟩:=hd D h
  obtain ⟨S,hs',T,ht',hx,hy,hn,hp'⟩:=
   (hh i hi).qle (hs i hi) hl hD b t ht
  refine ⟨S,hs',T,ht',hx,hy,ps i,b,axes i b,hp i hi,hn,
   fun _ hu _ hv=>(ht _ (hs' hu)).trans (ht _ (hs' hv)).symm,?_⟩
  exact fun _ hz h₁ h₂=>qfT b hz (product_subset_product (hs i hi) (hs i hi) h₂)
   (hp' _ h₁)
 choose! S h₁ T h₂ h₃ h₄ h₅ using hc
 have hu' : ∀ i∈L,S i⊆U:=fun i hi=>(h₁ i hi).trans (hd _ hi).1
 have hb:R * ∑ i∈L,(((S i).card:ℝ)*(T i).card) < (P.card:ℝ)^2:=by
  apply qiP (F:=F) a r hL
  ·intro i hi j hj hne
   exact disjoint_product.mpr (Or.inl ((ho hi hj hne).mono (h₁ i hi) (h₁ j hj)))
  ·exact fun i hi=>(hu' i hi).trans hu
  ·exact fun i hi=>(h₂ i hi).trans hu
  ·intro i hi
   obtain ⟨p,b,A,hp,hn,ht,hg⟩:=h₅ i hi
   exact ⟨p,b,A,hp,hn,ht,fun j hj=>⟨A,fun z hz hsrc htgt =>
     hg z hz hsrc (product_subset_product (hu' j hj) (h₂ j hj) htgt)⟩⟩
 have hc':=qhB (D:=id) (U:=S) a
  (fun D h=>(h₃ D h).trans (Nat.mul_le_mul_right _ (by decide))) h₄
  (hb.trans_le (by nlinarith [sq_nonneg (P.card:ℝ)]))
 refine ⟨U \ L.biUnion id,sdiff_subset,?_,?_⟩
 ·apply lt_of_le_of_lt _ hc'
  apply ka _ a.rp.le
  apply ki.mpr
  exact kk (fun _ hx=>of_not_not fun h=>(mem_sdiff.mp hx).2
   (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
 ·intro i hi b t
  by_contra! h
  rw [kK] at h
  exact he _ (kh ..) ⟨h,i,hi,b,t,fun _ hx=>(kc.mp hx).2⟩
end Pair
structure qcB (P S:Finset ℂ) (I:Finset α) (ps:α→ Place F.K)
  (axes:α→ Pair P F) (J:ℝ):Prop where
 sub:S⊆P
 bounded : ∀ i∈I,S⊆Pair.common (axes i) (ps i) P
 diffuse : ∀ i∈I, ∀ b t,qa.freq S ((axes i b).residue (ps i)) t*J < P.card
set_option maxHeartbeats 1800000 in
lemma qmv (a:Stage P C H R Y J N K Q Z) (r:qo K Z B M k m)
  (hR:4096≤ R) (h:jD P F) (hi:(I.card:ℝ)≤ N)
  (hp : ∀ i∈I,M^50≤(prime (ps i):ℝ)) :
  ∃ (S:Finset ℂ) (axes:α→ Pair P F),
   R*((P \ S).card:ℝ) < 192*P.card∧qcB P S I ps axes J:=by
 have hn:16 < (P.card:ℝ):=by linarith [r.ble,r.top,a.cap]
 let _:Nonempty (Pair P F):=⟨Axis.original h⟩
 choose! X hx using fun i hi=>Pair.balance a r hR hn h (hp i hi)
 obtain ⟨U,hu,h₁,_,h₂⟩:=Pair.integral a r hR hi hp hx
 have hl:3*P.card≤4*U.card:=by
  have ht:4*(P \ U).card≤ P.card:=by
   have:(4:ℝ)*(P \ U).card≤ P.card:=by
     linarith only [h₁,a.np,kb hR (ke (P \ U).card)]
   exact_mod_cast this
  have:=card_sdiff_add_card_eq_card hu
  omega
 obtain ⟨S,hs,h₃,h₄⟩:=Pair.clean a r hp hx hu hl h₂
 refine ⟨S,X,?_,hs.trans hu,fun _ hm=>hs.trans (h₂ _ hm),h₄⟩
 have he:(P \ S).card=(P \ U).card+(U \ S).card:=by
  have:=card_sdiff_add_card_eq_card hu
  have:=card_sdiff_add_card_eq_card hs
  have:=card_sdiff_add_card_eq_card (hs.trans hu)
  omega
 rw [he,Nat.cast_add,mul_add]
 linarith only [h₁,h₃]
end qa.qh
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
open qg.BSG
variable {G:Type*} [Group G] [DecidableEq G] {A B D H S:Finset G} {x y z:G} {n:ℕ} {K M t:ℝ} {R:Finset (G × G)}
def quotKey (p:G × G):=p.1/p.2
def report (x y:G) (p:(_:G) × G × G):(G × G) × G × G:=
 ((x/p.2.1,p.1/p.2.1),(p.1/p.2.2,y/p.2.2))
def balance (p:(G × G) × G × G):G:=p.1.1/p.1.2*(p.2.1/p.2.2)
def four (D:Finset G):=(D ×ˢ D) ×ˢ D ×ˢ D
omit [DecidableEq G] in
lemma qod (x y:G):Function.Injective (report x y):=by
 rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
 obtain ⟨e,f⟩:=Prod.mk.inj h
 obtain ⟨ha,hz⟩:=Prod.mk.inj e
 obtain ⟨_,hb⟩:=Prod.mk.inj f
 have ea:a=c:=div_right_inj.mp ha
 have eb:b=d:=div_right_inj.mp hb
 subst c d
 have ew:z=w:=div_left_inj.mp hz
 subst w; rfl
lemma qpM {R:Finset (G × G)} {x y:G} {t:ℝ} (ht:0≤ t)
  (hd:R.image quotKey⊆D)
  (hc : ∀ z∈A,t≤((common R B (x,z)).card:ℝ)∧t≤((common R B (y,z)).card:ℝ)) :
  A.card*t^2≤((atKey (four D) balance (x/y)).card:ℝ):=by
 let S:=A.sigma fun z=>common R B (x,z) ×ˢ common R B (y,z)
 have hs:A.card*t^2≤(S.card:ℝ):=by
  rw [←kv,←sum_const,show S=_ from rfl,card_sigma,Nat.cast_sum]
  refine kq fun z hz => ?_
  rw [card_product,Nat.cast_mul,sq]
  exact kJ (hc z hz).1 (hc z hz).2 ht (ke _)
 apply hs.trans
 apply ki.mpr
 apply card_le_card_of_injOn (report x y) _ (qod x y).injOn
 rintro ⟨z,a,b⟩ hp
 have hh:=kn.mp (mem_sigma.mp hp).2
 obtain ⟨h₁,h₂⟩:=(kc.mp hh.1).2
 obtain ⟨h₃,h₄⟩:=(kc.mp hh.2).2
 refine kc.mpr ⟨kn.mpr ⟨kn.mpr
  ⟨hd (kf quotKey h₁),hd (kf quotKey h₂)⟩,kn.mpr
  ⟨hd (kf quotKey h₄),hd (kf quotKey h₃)⟩⟩,?_⟩
 simp only [balance,report]
 simp [div_eq_mul_inv,kp]
set_option maxHeartbeats 1800000 in
lemma extract {R:Finset (G × G)} (hm:0 < M) (hk:10≤ K)
  (ha:(A.card:ℝ)≤ M*K) (hb:(B.card:ℝ)≤ M*K) (hr:R⊆A ×ˢ B)
  (he:M^2/K≤ R.card) (hd:((R.image quotKey).card:ℝ)≤ M*K) :
  ∃ S⊆A,M/K^4≤ S.card∧((S/S).card:ℝ)≤ M*K^28:=by
 have hk':0 < K:=by linarith
 obtain ⟨U,hu,hu',hc⟩:=qmn hm hk ha hb hr he
 obtain ⟨S,hs,h₁,h₂⟩:=core hc (lt_of_lt_of_le (by positivity) hu')
 have hh:M/K^4≤(U.card:ℝ)/2:=by
  apply kj _ (div_le_div_of_nonneg_right hu' (by norm_num:(0:ℝ)≤2))
  field_simp; linarith
 refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
 let D:=R.image quotKey
 have ht:(S/S).card*(M/K^4*(M/K^10)^2)≤((four D).card:ℝ):=by
  apply qhO (f:=balance)
  intro d h
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_div.mp h
  obtain ⟨Z,_,hz,hz'⟩:=h₂ x hx y hy
  exact (kb (hh.trans hz) (sq_nonneg _)).trans
   (qpM (by positivity) Subset.rfl hz')
 apply ky _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
 apply ht.trans
 simp only [four,card_product,Nat.cast_mul]
 calc
  _≤ M*K*(M*K)*(M*K*(M*K)):=by unfold D; gcongr
  _=_:=by field_simp
def starters (A:Finset G) (x:G):=A.filter fun z=>z*x∈A
def overlap (A:Finset G) (x:G):=((starters A x).card:ℝ)
lemma qmN (A:Finset G) (x:G):overlap A x≤ A.card:=
 ki.mpr (card_filter_le ..)
lemma qmM (A:Finset G) (x:G):overlap A x≤ overlap A x⁻¹:=by
 apply ki.mpr
 apply card_le_card_of_injOn (· * x) _ (mul_left_injective _).injOn
 intro y hy
 exact kc.mpr ⟨(kc.mp hy).2,by simpa using (kc.mp hy).1⟩
set_option maxHeartbeats 1800000 in
lemma qmL (A:Finset G) :
  (A.card:ℝ)^4≤(A/A).card * ∑ x∈A, ∑ y∈A,overlap A (x⁻¹*y):=by
 have h:=qfh (S:=A ×ˢ A) (f:=quotKey) (B:=A/A) fun p hp =>
  mem_div.mpr ⟨_,(kn.mp hp).1,_,(kn.mp hp).2,rfl⟩
 let T:=A.sigma fun x=>A.sigma fun y=>starters A (x⁻¹*y)
 have he:(qF (A ×ˢ A) quotKey).card≤ T.card:=by
  let f:=fun p:(G × G) × G × G =>
   (⟨p.1.1,⟨p.2.1,p.1.2⟩⟩:(_:G) × (_:G) × G)
  have h₁ : ∀ p∈qF (A ×ˢ A) quotKey,
     p.1.2*(p.1.1⁻¹*p.2.1)=p.2.2:=by
   rintro ⟨⟨a,b⟩,c,d⟩ hp
   have h₂:a/b=c/d:=(qm.mp hp).2.2
   have h₃:c=(a/b)*d:=by rw [h₂]; simp
   change b*(a⁻¹*c)=d
   rw [h₃]
   simp [div_eq_mul_inv,←kp]
  apply card_le_card_of_injOn f
  ·intro p hp
   obtain ⟨ha,hb,_⟩:=qm.mp hp
   exact mem_sigma.mpr ⟨(kn.mp ha).1,mem_sigma.mpr ⟨(kn.mp hb).1,
     kc.mpr ⟨(kn.mp ha).2,(h₁ p hp).symm ▸ (kn.mp hb).2⟩⟩⟩
  ·rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨x,y⟩,u,v⟩ hq he
   simp [f] at he
   obtain ⟨rfl,rfl,rfl⟩:=he
   exact Prod.ext rfl (Prod.ext rfl ((h₁ _ hp).symm.trans (h₁ _ hq)))
 have hc:=ki (α:=ℝ) |>.mpr (h.trans (Nat.mul_le_mul_left _ he))
 simp only [T,card_sigma,card_product,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at hc
 rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq (A.card:ℝ)]
 exact hc
set_option maxHeartbeats 1800000 in
lemma qma (hp:0 < (A.card:ℝ)) (hk:2≤ K)
  (hd:((A/A).card:ℝ)≤ A.card*K) :
  ∃ x∈A,(A.card:ℝ)/K^2 ≤
   ((A.filter fun y=>(A.card:ℝ)/K^2≤ overlap A (x⁻¹*y)).card:ℝ):=by
 let t:=(A.card:ℝ)/K^2
 have ht:0 < t:=by unfold t; positivity
 have hn (x:G):0 ≤ ∑ y∈A,overlap A (x⁻¹*y):=
  kE fun _ _=>ke _
 have hr : ∃ x∈A,2*A.card*t ≤ ∑ y∈A,overlap A (x⁻¹*y):=by
  by_contra! h
  have hs:=sum_lt_sum_of_nonempty (card_pos.mp (kw.mp hp)) h
  rw [sum_const,kv] at hs
  have h₁:=(qmL A).trans (kb hd
   (kE fun x _=>hn x))
  have hk':0 < K:=by linarith
  apply (h₁.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))).not_ge
  unfold t
  field_simp
  linarith
 obtain ⟨x,hx,he⟩:=hr
 refine ⟨x,hx,?_⟩
 let p:=fun y=>t≤ overlap A (x⁻¹*y)
 rw [←sum_filter_add_sum_filter_not A p] at he
 have h₁:=sum_le_card_nsmul (A.filter p) (fun y=>overlap A (x⁻¹*y)) A.card
  (fun y _=>qmN _ _)
 have h₂:=sum_le_card_nsmul (A.filter (fun y => ¬p y)) (fun y=>overlap A (x⁻¹*y)) t
  (fun _ hy=>le_of_not_ge (kc.mp hy).2)
 rw [kv] at h₁ h₂
 change t≤((A.filter p).card:ℝ)
 apply ky _ hp
 linarith only [he,h₁,h₂,kb
  (ki.mpr (card_filter_le A (fun y => ¬p y))) ht.le]
def popular (A:Finset G) (t:ℝ):=(A⁻¹*A).filter fun g=>t≤ overlap A g
lemma qnr (hx:x∈popular A t):x⁻¹∈popular A t:=by
 obtain ⟨hx,he⟩:=kc.mp hx
 refine kc.mpr ⟨?_,he.trans (qmM _ _)⟩
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_mul.mp hx
 obtain ⟨a,ha',rfl⟩:=mem_inv.mp ha
 rw [mul_inv_rev,inv_inv]
 exact mul_mem_mul (inv_mem_inv hb) ha'
lemma qnp (hp:A.Nonempty) (ht:t≤ A.card):1∈popular A t:=by
 obtain ⟨a,ha⟩:=hp
 exact kc.mpr ⟨mem_mul.mpr ⟨_,inv_mem_inv ha,_,ha,inv_mul_cancel _⟩,
  by simpa [overlap,starters] using ht⟩
lemma qno (A B:Finset G) (t:ℝ) :
  ((B*popular A t*A⁻¹).card:ℝ)*t≤(B*A⁻¹).card*(A/A).card:=by
 rw [←Nat.cast_mul,←card_product]
 apply qhO (f:=fun p=>p.1*p.2)
 intro g hg
 obtain ⟨b,hb,y,hy,rfl⟩:=mem_mul.mp hg
 obtain ⟨c,hc,x,hx,rfl⟩:=mem_mul.mp hb
 obtain ⟨d,hd,rfl⟩:=mem_inv.mp hy
 apply (kc.mp hx).2.trans
 apply ki.mpr
 refine card_le_card_of_injOn (fun a=>(c*a⁻¹,a*x/d)) ?_ ?_
 ·intro a ha
  obtain ⟨ha,hax⟩:=kc.mp ha
  exact kc.mpr ⟨kn.mpr ⟨mul_mem_mul hc (inv_mem_inv ha),
   mem_div.mpr ⟨_,hax,_,hd,rfl⟩⟩,by simp [div_eq_mul_inv,kp]⟩
 ·intro a _ b _ h
  exact inv_injective (mul_left_cancel (congrArg Prod.fst h:c*a⁻¹=c*b⁻¹))
lemma qnq (hp:0 < (A.card:ℝ)) (hk:2≤ K)
  (hd:((A/A).card:ℝ)≤ A.card*K) (n:ℕ) :
  (((popular A (A.card/K^2))^n).card:ℝ)≤ A.card*(K^3)^n:=by
 have hk':0 < K:=by linarith
 let t:=A.card/K^2
 let H:=popular A t
 have h (n:ℕ):((H^n*A⁻¹).card:ℝ)≤ A.card*(K^3)^n:=by
  induction n with
  | zero=>simp
  | succ n ih =>
   apply ky _ (show 0 < t by unfold t; positivity)
   rw [pow_succ H]
   apply (qno A (H^n) t).trans
   apply kj (kJ ih hd (ke _) (by positivity))
   unfold t
   rw [pow_succ' (K^3)]
   apply le_of_eq
   field_simp
 exact (ki.mpr (card_le_card_mul_right
  (show (A⁻¹).Nonempty from card_pos.mp (by rw [card_inv]; exact kw.mp hp)))).trans
   (h n)
structure jT (H B:Finset G) (x:G) (K:ℝ):Prop where
 unit:1∈H
 symm : ∀ g∈H,g⁻¹∈H
 sub : ∀ g∈B,x⁻¹*g∈H
 size : ∀ n:ℕ,((H^n).card:ℝ)≤ B.card*K^(n+1)
lemma qnn (hp:0 < (A.card:ℝ)) (hk:2≤ K)
  (hd:((A/A).card:ℝ)≤ A.card*K) :
  ∃ B⊆A,(A.card:ℝ)/K^2≤ B.card ∧ ∃ H x,jT H B x (K^3):=by
 obtain ⟨x,hx,he⟩:=qma hp hk hd
 have hk':0 < K:=by linarith
 let t:=(A.card:ℝ)/K^2
 let B:=A.filter fun y=>t≤ overlap A (x⁻¹*y)
 have ht:t≤ A.card:=div_le_self hp.le (kF (by linarith))
 refine ⟨B,kh _ _,he,popular A t,x,qnp ⟨_,hx⟩ ht,
  fun _=>qnr,?_,?_⟩
 ·intro y hy
  exact kc.mpr ⟨mul_mem_mul (inv_mem_inv hx) (kc.mp hy).1,(kc.mp hy).2⟩
 ·intro n
  have hh:(A.card:ℝ)≤ B.card*K^2:=(kL (by positivity)).mp he
  refine (qnq hp hk hd n).trans ?_
  rw [pow_succ' (K^3),←kp]
  exact kb (hh.trans (ka
   (pow_le_pow_right₀ (by linarith) (by decide)) (ke _))) (by positivity)
lemma qjP (hp:0 < (S.card:ℝ)) (hk:10≤ K)
  (hr:R⊆S ×ˢ S) (he:(S.card:ℝ)^2/K≤ R.card)
  (hd:((R.image quotKey).card:ℝ)≤ S.card*K) :
  ∃ B⊆S,(S.card:ℝ)/K^68≤ B.card ∧ ∃ H x,jT H B x (K^96):=by
 have hk':1≤ K:=by linarith
 have hk'':0 < K:=by linarith
 have hs:=le_mul_of_one_le_right hp.le hk'
 obtain ⟨A,ha,ha',hd'⟩:=extract hp hk hs hs hr he hd
 have hk32:2≤ K^32:=(show 2≤ K by linarith).trans (le_self_pow₀ hk' (by decide))
 have hd32:((A/A).card:ℝ)≤ A.card*K^32:=by
  refine hd'.trans (kj ?_ (kb ha' (by positivity)))
  apply le_of_eq
  field_simp
 obtain ⟨B,hb,hb',H,x,hh⟩:=qnn (lt_of_lt_of_le (by positivity) ha') hk32 hd32
 refine ⟨B,hb.trans ha,?_,H,x,by rw [←pow_mul] at hh; exact hh⟩
 refine kj ?_ ((div_le_div_of_nonneg_right ha' (sq_nonneg _)).trans hb')
 apply le_of_eq; field_simp
end qa.qf
namespace qa.qf
open qg
variable {G X:Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {S:Finset G} {g h:G} {f b:X→ℝ} {r K:ℝ}
def sqMass (f:X→ℝ):=∑ x,f x^2
def mass (f:X→ℝ):=∑ x, |f x|
def corr (f b:X→ℝ) (g:G):=∑ x,f (g • x)*b x
lemma qcs (f:X→ℝ):0≤ sqMass f:=kE fun _ _=>sq_nonneg _
lemma qea (f b:X→ℝ) (g:G):corr f b g⁻¹=corr b f g:=by
 unfold corr
 rw [←qem g (fun x=>f (g⁻¹ • x)*b x)]
 simp only [inv_smul_smul,kK]
lemma qhN (f b:X→ℝ) (g h:G) :
  corr f b (g/h) = ∑ x,f (g • x)*b (h • x):=by
 unfold corr
 rw [←qem h (fun x=>f ((g/h) • x)*b x)]
 simp [div_eq_mul_inv,mul_smul]
lemma qhM (f b:X→ℝ) (g:G):corr f b g^2≤ sqMass f*sqMass b:=by
 refine (sum_mul_sq_le_sq_mul_sq univ (fun x=>f (g • x)) b).trans ?_
 rw [qem g (fun x=>f x^2)]
 exact le_rfl
lemma qov (f:X→ℝ) (g:G):corr f f g≤ sqMass f:=by
 nlinarith [qhM f f g,qcs f]
lemma qmP (S:Finset G) (f b:X→ℝ) :
  (∑ g∈S,corr f b g)^2≤(∑ p∈S ×ˢ S,corr f f (quotKey p))*sqMass b:=by
 let w:=fun x => ∑ g∈S,f (g • x)
 have hc:(∑ g∈S,corr f b g) = ∑ x,w x*b x:=by
  simp only [corr,w,sum_mul]
  rw [sum_comm]
 have hd:(∑ p∈S ×ˢ S,corr f f (quotKey p)) = ∑ x,w x^2:=by
  simp only [sum_product,quotKey,qhN,w,sq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=S) (t:=(univ:Finset X))]
  apply kB rfl
  intro x _
  rw [sum_comm]
 rw [hc,hd]
 exact sum_mul_sq_le_sq_mul_sq univ w b
lemma qmR (hr:0 < r) (hk:0 < K) (hb:sqMass b≤ r*K)
  (hs : ∀ g∈S,r/K≤ corr f b g) :
  S.card^2*(r/K^3) ≤ ∑ p∈S ×ˢ S,corr f f (quotKey p):=by
 have h:(S.card:ℝ)*(r/K) ≤ ∑ g∈S,corr f b g:=by
  rw [←kv,←sum_const]
  exact kq hs
 have hh:=qmP S f b
 have hh':0 ≤ ∑ p∈S ×ˢ S,corr f f (quotKey p):=by
  rw [sum_product]
  simp only [quotKey,qhN]
  simp_rw [sum_comm (s:=S) (t:=(univ:Finset X))]
  refine kE fun x _ => ?_
  simp_rw [←mul_sum,←sum_mul]
  exact mul_self_nonneg _
 apply ky _ (show 0 < r*K by positivity)
 calc
  _=((S.card:ℝ)*(r/K))^2:=by field_simp
  _≤(∑ g∈S,corr f b g)^2:=by gcongr
  _≤_:=hh.trans (ka hb hh')
variable [Fintype G]
def rich (G:Type*) [Group G] [Fintype G] [MulAction G X] (f:X→ℝ) (r K:ℝ):=
 (univ:Finset G).filter (fun g=>r/K≤ corr f f g)
lemma jI:g∈rich G f r K ↔ r/K≤ corr f f g:=by simp [rich]
set_option maxHeartbeats 1800000 in
lemma qiL (hr:0 < r) (hk:10≤ K) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hs : ∀ g∈S,r/K≤ corr f b g) :
  ∃ R⊆S ×ˢ S,(S.card:ℝ)^2/K^6≤ R.card∧R.image quotKey⊆rich G f r (K^6):=by
 have hk':0 < K:=by linarith
 let T:=S ×ˢ S
 let good:=fun p:G × G=>r/K^6≤ corr f f (quotKey p)
 let R:=T.filter good
 refine ⟨R,kh _ _,?_,?_⟩
 ·have hc : ∑ p∈T,corr f f (quotKey p)≤ T.card*(r/K^6)+R.card*(r*K):=by
   rw [←kv,←kv,←sum_const,←sum_const]
   unfold R
   rw [sum_filter,←sum_add_distrib]
   refine kq fun p _ => ?_
   by_cases hp:good p
   · rw [if_pos hp]
     exact ((qov f _).trans hf).trans (le_add_of_nonneg_left (by positivity))
   · rw [if_neg hp,add_zero]
     exact le_of_not_ge hp
  rw [show T=S ×ˢ S from rfl,card_product,Nat.cast_mul,←sq] at hc
  have h:=(qmR hr hk' hb hs).trans hc
  have hh:(r/K^6)+(1/K^6)*(r*K)≤ r/K^3:=by
   field_simp
   nlinarith [show K^2≤ K^3 from pow_le_pow_right₀ (by linarith) (by decide)]
  apply ky _ (show 0 < r*K by positivity)
  have hh':=(ka hh (sq_nonneg (S.card:ℝ))).trans h
  rw [mul_add,←kp,←div_eq_mul_one_div] at hh'
  exact (le_of_add_le_add_left hh')
 ·intro g hg
  obtain ⟨p,hp,rfl⟩:=kg.mp hg
  exact jI.mpr (kc.mp hp).2
lemma qlb (hr:0 < r) (hk:10≤ K) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hs : ∀ g∈S,r/K≤ corr f b g) (hp:0 < (S.card:ℝ)) :
  (S.card:ℝ)/K^6≤(rich G f r (K^6)).card:=by
 obtain ⟨R,hR,he,hd⟩:=qiL hr hk hf hb hs
 apply ky _ hp
 rw [div_mul_eq_mul_div,←sq]
 apply he.trans
 rw [←Nat.cast_mul,←card_product]
 apply ki.mpr
 refine card_le_card_of_injOn (fun p=>(quotKey p,p.2)) (fun p h=>kn.mpr
  ⟨hd (kf quotKey h),(kn.mp (hR h)).2⟩) ?_
 rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
 obtain ⟨hx,rfl⟩:=Prod.mk.inj h
 exact Prod.ext (div_left_inj.mp hx) rfl
end qa.qf
namespace qa.qf
open qg
variable {G X:Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {B S H:Finset G} {g h:G} {f b:X→ℝ} {r K L M Z:ℝ} {n:ℕ}
variable [Fintype G]
set_option maxHeartbeats 1800000 in
lemma qll (hr:0 < r) (hk:10≤ K) (hf:sqMass f≤ r*K)
  (hz:Z≤ L) (hu:((rich G f r Z).card:ℝ)≤ M) (n:ℕ)
  (hK:K^(6^n)≤ Z)
  (hp:0 < ((rich G f r K).card:ℝ))
  (hm:M < ((rich G f r K).card:ℝ)*L^n) :
  ∃ B⊆rich G f r Z,((rich G f r K).card:ℝ)/L^68≤ B.card ∧
   ∃ H x,jT H B x (L^96):=by
 induction n generalizing K with
 | zero =>
  simp only [pow_zero,pow_one,mul_one] at hK hm
  refine False.elim (not_le.mpr hm (kj (ki.mpr (kk ?_)) hu))
  exact fun g h=>jI.mpr ((div_le_div_of_nonneg_left hr.le (by linarith) hK).trans
   (jI.mp h))
 | succ n ih =>
  rw [pow_succ',pow_mul] at hK
  have hk6:=qey hk (by decide:(6:ℕ)≠0)
  have hk6':K^6≤ Z:=(le_self_pow₀ (by linarith) (by positivity:(6:ℕ)^n≠0)).trans hK
  have hk':K≤ K^6:=le_self_pow₀ (by linarith) (by decide)
  have hl:10≤ L:=hk6.trans (hk6'.trans hz)
  have hl':0 < L:=by linarith
  by_cases hh:((rich G f r (K^6)).card:ℝ)≤(rich G f r K).card*L
  ·obtain ⟨R,hR,he,hd⟩:=qiL hr hk hf hf
     (S:=rich G f r K) (fun g hg=>jI.mp hg)
   obtain ⟨B,hb,ht⟩:=qjP hp hl hR
     ((div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (hk6'.trans hz)).trans he)
     ((ki.mpr (kk hd)).trans hh)
   refine ⟨B,fun g h=>jI.mpr ((div_le_div_of_nonneg_left hr.le (by linarith)
     (hk'.trans hk6')).trans (jI.mp (hb h))),ht⟩
  ·have hh':((rich G f r K).card:ℝ)*L < (rich G f r (K^6)).card:=lt_of_not_ge hh
   rw [pow_succ' L,←kp] at hm
   obtain ⟨B,hb,he,hd⟩:=ih hk6 (hf.trans (ka hk' hr.le)) hK
     (lt_trans (by positivity) hh')
     (hm.trans_le (kb hh'.le (by positivity)))
   exact ⟨B,hb,(div_le_div_of_nonneg_right
     ((le_mul_of_one_le_right hp.le (by linarith)).trans hh'.le) (by positivity)).trans he,hd⟩
set_option maxHeartbeats 1800000 in
lemma qkp (hr:0 < r) (hk:10≤ K) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hs : ∀ g∈S,r/K≤ corr b f g) (hs':r≤(S.card:ℝ)) (hz:Z≤ L)
  (hu:((rich G f r Z).card:ℝ)≤ r^2*L^10) (n:ℕ)
  (hK:K^(6^(n+1))≤ Z) (hm:r*L^11 < L^n) :
  ∃ B⊆rich G f r Z,(S.card:ℝ)/L^69≤ B.card ∧ ∃ H x,jT H B x (L^96):=by
 have h₁:0 < (S⁻¹.card:ℝ):=by rw [card_inv]; exact hr.trans_le hs'
 have hh:=qlb hr hk hf hb (S:=S⁻¹) (by
  intro g hg
  obtain ⟨x,hx,rfl⟩:=mem_inv.mp hg
  rw [qea]
  exact hs x hx) h₁
 rw [card_inv] at hh
 rw [pow_succ',pow_mul] at hK
 have hk6:=qey hk (by decide:(6:ℕ)≠0)
 have hl:K^6≤ L:=((le_self_pow₀ (by linarith)
  (by positivity:(6:ℕ)^n≠0)).trans hK).trans hz
 have hl':0 < L:=by linarith
 have hs'':=(div_le_div_of_nonneg_left (ke _) (by linarith) hl).trans hh
 have ht:=(div_le_div_of_nonneg_right hs' hl'.le).trans hs''
 have ht':r^2*L^10 < ((rich G f r (K^6)).card:ℝ)*L^n:=by
  calc
   _=r/L*(r*L^11):=by field_simp
   _ < r/L*L^n:=by gcongr
   _≤_:=by gcongr
 obtain ⟨B,hB,hB',hH⟩:=qll hr hk6 (hf.trans (ka
  (le_self_pow₀ (by linarith) (by decide)) hr.le)) hz hu n hK
  (lt_of_lt_of_le (by positivity) ht) ht'
 refine ⟨B,hB,?_,hH⟩
 rw [show (S.card:ℝ)/L^69=S.card/L/L^68 by field_simp]
 exact (div_le_div_of_nonneg_right hs'' (by positivity)).trans hB'
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [DecidableEq F] {A D:Finset F} {x y s:F}
def mix (s:F) (p:F × F):=p.1+s*p.2
lemma qmg {x y:F × F} {s t:F} (hxy:x≠y)
  (hs:mix s x=mix s y) (ht:mix t x=mix t y):s=t:=by
 unfold mix at *
 have ha:x.2≠y.2:=fun e=>hxy (Prod.ext (by rw [e] at hs; exact add_right_cancel hs) e)
 exact mul_right_cancel₀ (sub_ne_zero.mpr ha) (by linear_combination hs - ht)
set_option maxHeartbeats 1800000 in
lemma qmf {N:ℝ} (hu:0 < (A.card:ℝ))
  (hn:N*2 < (A.card:ℝ)^2) (hn':0≤ N)
  (h : ∀ s∈D,(((A ×ˢ A).image (mix s)).card:ℝ)≤ N) :
  (D.card:ℝ) < N*2 ∨ D = ∅:=by
 by_cases hd:D = ∅
 ·exact Or.inr hd
 left
 have hd':0 < (D.card:ℝ):=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
 let U:=A ×ˢ A
 let bad:=fun s (p:(F × F) × F × F)=>p.1≠p.2∧mix s p.1=mix s p.2
 have hh : ∑ s∈D,(((U ×ˢ U).filter (bad s)).card:ℝ)≤(U.card:ℝ)^2:=by
  simp_rw [←sum_boole]
  rw [sum_comm]
  rw [sq,←Nat.cast_mul,←card_product,←mul_one (((U ×ˢ U).card):ℝ),←kv,←sum_const]
  refine kq fun p _ => ?_
  rw [sum_boole,Nat.cast_le_one,card_le_one]
  intro s hs t ht
  exact qmg (kc.mp hs).2.1 (kc.mp hs).2.2 (kc.mp ht).2.2
 have he:D.card*(U.card:ℝ)^2≤ N*(D.card*(U.card:ℝ)+(U.card:ℝ)^2):=by
  refine kj ?_ (ka (ko le_rfl hh) hn')
  rw [←kv,←kv,←sum_const,←sum_const,←sum_add_distrib,mul_sum]
  exact kq (fun s hs=>qki U (mix s) N (h s hs))
 have hm:(U.card:ℝ)=(A.card:ℝ)^2:=by simp [U,sq]
 rw [←hm] at hn
 have hv:0 < (U.card:ℝ):=hm.symm ▸ by positivity
 apply lt_of_mul_lt_mul_right _ (sq_nonneg (U.card:ℝ))
 linarith only [he,mul_lt_mul_of_pos_left hn (kD hd' hv)]
end qa.qf
namespace qa.qf
open qg
variable {R S:Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S] {A:Finset R} {x y:R} {m n:ℕ}
def pool (A:Finset R):ℕ→ Finset R
 | 0=>A
 | n+1 =>
  let B:=pool A n
  B ∪ (-B ∪ ((B+B) ∪ (B*B)))
lemma qcl (A:Finset R) (n:ℕ):pool A n⊆pool A (n+1):=by
 rw [pool]
 exact subset_union_left
lemma qaU (h:m≤ n):pool A m⊆pool A n:=
 by
  induction h with
  | refl=>exact Subset.rfl
  | step _ ih=>exact ih.trans (qcl _ _)
lemma jc (hx:x∈A) (n:ℕ):x∈pool A n:=
 qaU (Nat.zero_le n) (show x∈pool A 0 from hx)
lemma qnk (hx:x∈pool A n) : -x∈pool A (n+1):=
 mem_union_right _ (mem_union_left _ (neg_mem_neg hx))
lemma qen (hx:x∈pool A n) (hy:y∈pool A n):x+y∈pool A (n+1):=
 mem_union_right _ (mem_union_right _ (mem_union_left _ (add_mem_add hx hy)))
lemma qau (hx:x∈pool A n) (hy:y∈pool A n):x*y∈pool A (n+1):=
 mem_union_right _ (mem_union_right _ (mem_union_right _ (mul_mem_mul hx hy)))
lemma vn (hx:x∈pool A n) (hy:y∈pool A n):x-y∈pool A (n+2):=by
 rw [sub_eq_add_neg]
 exact qen (qcl A n hx) (qnk hy)
lemma qiz (A:Finset R) (m n:ℕ):pool (pool A m) n=pool A (m+n):=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [Nat.add_succ,pool.eq_2,ih]
lemma qiy (A:Finset R) (f:R →+* S) (n:ℕ) :
  (pool A n).image f=pool (A.image f) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [pool.eq_2,image_union,image_neg,image_add,image_mul,ih]
lemma qnl (D:Set R) (h : ∀ a∈A,a∈D)
  (ha : ∀ x∈D, ∀ y∈D,x+y∈D) (hm : ∀ x∈D, ∀ y∈D,x*y∈D)
  (hn : ∀ x∈D, -x∈D) (n:ℕ) : ∀ x∈pool A n,x∈D:=by
 induction n with
 | zero=>exact h
 | succ n ih =>
  intro x hx
  simp only [pool.eq_2,mem_union] at hx
  rcases hx with h | h | h | h
  ·exact ih _ h
  ·obtain ⟨y,hy,rfl⟩:=mem_neg.mp h
   exact hn _ (ih _ hy)
  ·obtain ⟨x,hx,y,hy,rfl⟩:=mem_add.mp h
   exact ha _ (ih _ hx) _ (ih _ hy)
  ·obtain ⟨x,hx,y,hy,rfl⟩:=mem_mul.mp h
   exact hm _ (ih _ hx) _ (ih _ hy)
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [DecidableEq F] {A:Finset F} {x y s:F} {m n:ℕ}
def vx (A:Finset F) (s:F):Prop:=
 ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A,c≠d∧s=(a-b)/(c-d)
def rep (A:Finset F) (n:ℕ) (s:F):Prop:=
 ∃ u∈pool A n, ∃ v∈pool A n,v≠0∧s=u/v
lemma vx.rep2 (h:vx A s):rep A 2 s:=by
 obtain ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩:=h
 exact ⟨_,vn (jc ha 0) (jc hb 0),_,
  vn (jc hc 0) (jc hd 0),sub_ne_zero.mpr he,rfl⟩
lemma rep.up (h:rep A m s) (h':m≤ n):rep A n s:=by
 obtain ⟨u,hu,v,hv,he,rfl⟩:=h
 exact ⟨_,qaU h' hu,_,qaU h' hv,he,rfl⟩
lemma rep.add (hx:rep A n x) (hy:rep A n y):rep A (n+2) (x+y):=by
 obtain ⟨u,hu,v,hv,he,rfl⟩:=hx
 obtain ⟨a,ha,b,hb,hb',rfl⟩:=hy
 exact ⟨_,qen (qau hu hb) (qau ha hv),_,qcl _ _ (qau hv hb),
  mul_ne_zero he hb',by field_simp⟩
lemma rep.mul (hx:rep A n x) (hy:rep A n y):rep A (n+1) (x*y):=by
 obtain ⟨u,hu,v,hv,he,rfl⟩:=hx
 obtain ⟨a,ha,b,hb,hb',rfl⟩:=hy
 exact ⟨_,qau hu ha,_,qau hv hb,mul_ne_zero he hb',div_mul_div_comm _ _ _ _⟩
lemma rep.qir (h:rep A n s) :
  ((A ×ˢ A).image (mix s)).card≤(pool A (n+2)).card:=by
 obtain ⟨u,hu,v,hv,he,rfl⟩:=h
 refine card_le_card_of_injOn (fun x=>v*x) ?_ (mul_right_injective₀ he).injOn
 intro x hx
 obtain ⟨⟨a,b⟩,h,rfl⟩:=kg.mp hx
 obtain ⟨ha,hb⟩:=kn.mp h
 change v*(a+u/v*b)∈_
 rw [mul_add,←kp,mul_div_cancel₀ _ he]
 exact qen (qau hv (jc ha n)) (qau hu (jc hb n))
lemma qnJ (h:((A ×ˢ A).image (mix s)).card < A.card^2):vx A s:=by
 by_contra hn
 have hi:Set.InjOn (mix s) ↑(A ×ˢ A):=by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
  obtain ⟨ha,hb⟩:=kn.mp hp
  obtain ⟨hc,hd⟩:=kn.mp hq
  change a+s*b=c+s*d at h
  by_cases he:b=d
  ·rw [he] at h
   exact Prod.ext (add_right_cancel h) he
  ·exact False.elim (hn ⟨c,hc,a,ha,b,hb,d,hd,he,
     (eq_div_iff (sub_ne_zero.mpr he)).mpr (by linear_combination h)⟩)
 rw [card_image_of_injOn hi,card_product,sq] at h
 exact lt_irrefl _ h
lemma qnI (h₀:0∈A) (h₁:1∈A)
  (h:(pool A 6).card < A.card^2) :
  ∃ E:Subfield F, ∀ x,x∈E ↔ vx A x:=by
 have grow : ∀ x,rep A 4 x→ vx A x:=fun _ hx =>
  qnJ (lt_of_le_of_lt hx.qir h)
 have ha : ∀ x∈A,vx A x:=fun x hx =>
  ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
 refine ⟨{
        carrier:={x | vx A x}
        zero_mem':=ha _ h₀
        one_mem':=ha _ h₁
        add_mem':=fun hx hy=>grow _ ((vx.rep2 hx).add (vx.rep2 hy))
        mul_mem':=fun hx hy=>grow _ (((vx.rep2 hx).mul (vx.rep2 hy)).up
         (by decide))
        neg_mem':=?_
        inv_mem':=?_ },fun _=>Iff.rfl⟩
 ·rintro _ ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩
  exact ⟨b,hb,a,ha,c,hc,d,hd,he,by rw [←neg_div,neg_sub]⟩
 ·rintro _ ⟨a,hax,b,hb,c,hc,d,hd,he,rfl⟩
  by_cases h':a=b
  ·simpa only [Set.mem_ofPred_eq,h',sub_self,zero_div,inv_zero] using ha 0 h₀
  ·exact ⟨c,hc,d,hd,a,hax,b,hb,h',inv_div _ _⟩
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [DecidableEq F] {A D:Finset F} {x y s:F} {n:ℕ}
variable [Fintype F]
lemma qgx (E:Subfield F) (h : ∀ x∈A,x∈E) (n:ℕ) : ∀ x∈pool A n,x∈E:=
 qnl (E:Set F) h (fun _ hx _ hy=>E.add_mem hx hy)
  (fun _ hx _ hy=>E.mul_mem hx hy) (fun _ hx=>E.neg_mem hx) n
set_option maxHeartbeats 1800000 in
lemma qnj (h₀:0∈A) (h₁:1∈A) (h:(pool A 6).card*2 < A.card^2) :
  ∃ E:Subfield F, ∀ x,x∈E ↔ x∈pool A 8:=by
 obtain ⟨E,he⟩:=qnI h₀ h₁ (by omega)
 have ha : ∀ x∈A,x∈E:=fun x hx=>(he x).mpr
  ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
 let D:=univ.filter (fun x=>x∈E)
 have hd (x:F):x∈D ↔ x∈E:=by simp [D]
 have hh:(D.card:ℝ) < (pool A 6).card*2:=by
  have hv:0 < (A.card:ℝ):=kw.mpr (card_pos.mpr ⟨_,h₀⟩)
  refine (qmf hv (by exact_mod_cast h) (ke (pool A 6).card)
   (D:=D) ?_).resolve_right (nonempty_iff_ne_empty.mp ⟨0,(hd _).mpr (E.zero_mem)⟩)
  intro s hs
  exact ki.mpr ((((he s).mp ((hd _).mp hs)).rep2.up
   (by decide:2≤4)).qir)
 have ht:D.card < (pool A 6).card*2:=by exact_mod_cast hh
 refine ⟨E,fun x=>⟨fun hx => ?_,fun h'=>qgx E ha _ _ h'⟩⟩
 let B:=pool A 6
 let U:=B.image (fun y=>x+y)
 have hb : ∀ y∈B,y∈E:=qgx E ha 6
 have hm:B ∪ U⊆D:=by
  intro y hy
  apply (hd y).mpr
  rcases mem_union.mp hy with hy | hy
  ·exact hb _ hy
  ·obtain ⟨z,hz,rfl⟩:=kg.mp hy
   exact E.add_mem hx (hb _ hz)
 have hd' : ¬Disjoint B U:=by
  intro h'
  have h'₁:=kk hm
  rw [card_union_of_disjoint h',show U.card=B.card from
   card_image_of_injOn (add_right_injective x).injOn] at h'₁
  rw [mul_two] at ht
  exact (not_le.mpr ht) h'₁
 obtain ⟨y,hy,hy'⟩:=not_disjoint_iff.mp hd'
 obtain ⟨z,hz,rfl⟩:=kg.mp hy'
 simpa using vn (show x+z∈pool A 6 from hy) (show z∈pool A 6 from hz)
set_option maxHeartbeats 1800000 in
lemma qkU {T:ℝ} (ht:10≤ T) (h₀:0∈A) (h₁:1∈A)
  (ha:T^2 < (A.card:ℝ)) (n:ℕ) (hu:((pool A (8*n)).card:ℝ)≤ T^(n+1)) :
  ∃ E:Subfield F, ∀ x,x∈E ↔ x∈pool A (8*n):=by
 by_contra hn
 have ht':0 < T:=by linarith
 have h (k:ℕ) (hk:k≤ n):T^(k+1) < ((pool A (8*k)).card:ℝ):=by
  induction k with
  | zero=>simpa [pool] using (show T < (A.card:ℝ) by nlinarith)
  | succ k ih =>
   let B:=pool A (8*k)
   have hsize:T^2 < (B.card:ℝ):=ha.trans_le
     (ki.mpr (kk fun x hx=>jc hx _))
   have hg:B.card^2≤(pool B 6).card*2:=by
     by_contra! he
     obtain ⟨E,he'⟩:=qnj (jc h₀ (8*k)) (jc h₁ (8*k)) he
     apply hn
     refine ⟨E,fun x=>⟨fun hx => ?_,fun hx => ?_⟩⟩
     · have hx':=(he' x).mp hx
       rw [qiz] at hx'
       exact qaU (by omega:8*k+8≤8*n) hx'
     ·exact qgx E (fun y hy=>(he' y).mpr (jc
        (jc hy (8*k)) 8)) _ _ hx
   have hg':(B.card:ℝ)^2≤(pool B 6).card*2:=by exact_mod_cast hg
   rw [pow_succ T (k+1)]
   calc
     _ < (B.card:ℝ)*T:=mul_lt_mul_of_pos_right (ih (by omega)) ht'
     _≤(B.card:ℝ)^2/2:=by
       have:2*T≤(B.card:ℝ):=by nlinarith
       nlinarith
     _≤((pool B 6).card:ℝ):=by linarith
     _≤_:=by
       unfold B
       rw [qiz]
       exact ki.mpr (kk (qaU (by omega)))
 exact (not_lt.mpr hu) (h n le_rfl)
end qa.qf
namespace qa.qf
open qg
structure Aff1 (F:Type*) [Field F] where
 u:Fˣ
 v:F
deriving DecidableEq
namespace Aff1
variable {F:Type*} [Field F] {g h:Aff1 F} {x y:F}
lemma ext {a b:Aff1 F} (hu:a.u=b.u) (hv:a.v=b.v):a=b:=by cases a;cases b;congr
instance [Fintype F] : Fintype (Aff1 F) :=
  Fintype.ofInjective (fun g => (g.u,g.v)) fun _ _ h =>
    Aff1.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2


def slope (g:Aff1 F):=(g.u:F)
def tr (x:F):Aff1 F:=⟨1,x⟩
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


@[simp] lemma slope_one : (1 : Aff1 F).slope = 1 := rfl
@[simp] lemma slope_mul (g h : Aff1 F) : (g*h).slope = g.slope*h.slope := rfl
@[simp] lemma tr_slope (x : F) : (tr x).slope = 1 := rfl

lemma qax (g:Aff1 F):g.slope≠0:=g.u.ne_zero
@[simp] lemma qiO (g:Aff1 F):(g⁻¹).slope=g.slope⁻¹:=by simp [slope]
lemma vO (g:Aff1 F) (x:F):g • x=g.slope*x+g.v:=rfl
@[simp] lemma qpm (x y:F):tr x • y=y+x:=by simp [vO,tr,slope]
@[simp] lemma qiY:tr (0:F)=1:=rfl
lemma qiX (x y:F):tr (x+y)=tr x*tr y:=by
 change tr (x+y)=⟨1*1,(1:F)*y+x⟩
 simp [tr,add_comm]
lemma qpl (x:F):tr (-x)=(tr x)⁻¹:=by
 rw [eq_inv_iff_mul_eq_one,←qiX,neg_add_cancel,qiY]
lemma qpk (g:Aff1 F):tr g.v=g ↔ g.slope=1:=by
 refine ⟨fun h=>h ▸ ?_,fun h=>Aff1.ext (Units.ext h.symm) rfl⟩
 rfl
lemma qec (hs:g.slope=h.slope) (hx:g • x=h • x):g=h:=by
 rw [vO,vO,hs] at hx
 exact Aff1.ext (Units.ext hs) (add_left_cancel hx)
lemma qfG (he:x≠y) (hx:g • x=h • x) (hy:g • y=h • y):g=h:=by
 refine qec ?_ hx
 simp only [vO] at hx hy
 apply mul_right_cancel₀ (sub_ne_zero.mpr he)
 linear_combination hx - hy
lemma qkm (g:Aff1 F) (x:F):tr (g.slope*x)=g*tr x*g⁻¹:=by
 rw [eq_mul_inv_iff_mul_eq]
 apply qec (x:=0)
 · simp
 · simp [mul_smul,vO,slope,tr]; ring
lemma qkl (hk:g.slope≠1) (hx:x ≠ -g.v/(g.slope-1))
  {a b:Aff1 F} (ha:g*a=a*g) (hb:g*b=b*g) (he:a • x=b • x) :
  a=b:=by
 have hf:g • x≠x:=fun h=>hx ((eq_div_iff (sub_ne_zero.mpr hk)).mpr (by
  rw [vO] at h
  linear_combination h))
 apply qfG hf _ he
 rw [←mul_smul,←mul_smul,←ha,←hb,mul_smul,mul_smul,he]
end Aff1
lemma jT.reverse {G:Type*} [Group G] [DecidableEq G] {H B:Finset G}
  {x y:G} {K:ℝ} {n:ℕ} (c:jT H B x K) (h:y∈H^n):y⁻¹∈H^n:=by
 induction n generalizing y with
 | zero=>simpa using h
 | succ n ih =>
  rw [pow_succ] at h
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_mul.mp h
  rw [pow_succ',mul_inv_rev]
  exact mul_mem_mul (c.symm _ hb) (ih ha)
def weight:ℕ→ℕ
 | 0=>4
 | n+1=>weight n*weight n
lemma qji (n:ℕ):4≤ weight n:=by
 induction n with
 | zero=>exact le_rfl
 | succ n ih=>rw [weight]; nlinarith
abbrev Space {ι:Type*} (F:ι→ Type*):=∀ i,F i
abbrev Moves {ι:Type*} (F:ι→ Type*) [∀ i,Field (F i)]:=∀ i,Aff1 (F i)
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g h z:Moves F} {s t x y:Space F} {i:ι} {K:ℝ} {m n:ℕ}
def slopes (g:Moves F):Space F:=fun i=>(g i).slope
def trans (x:Space F):Moves F:=fun i=>Aff1.tr (x i)
def seeds (H:Finset (Moves F)):=insert 0 (insert 1 (H.image slopes))
lemma jF (g:Moves F) (x:Space F) (i:ι):(g • x) i=(g i) • (x i):=rfl
lemma qja (x y:Space F):trans x • y=y+x:=by
 ext i
 exact Aff1.qpm _ _
@[simp] lemma qjc:trans (0:Space F)=1:=rfl
lemma qpq (x:Space F):trans (-x)=(trans x)⁻¹:=funext fun _=>Aff1.qpl _
lemma qjb (x y:Space F):trans (x+y)=trans x*trans y:=funext fun _=>Aff1.qiX _ _
lemma qpp (g:Moves F) (x:Space F):trans (slopes g*x)=g*trans x*g⁻¹:=
 funext fun _=>Aff1.qkm _ _
set_option maxHeartbeats 1800000 in
lemma jT.qpr (c:jT H B z K) (hs:s∈pool (seeds H) n)
  (ht:trans t∈H^m) (hm:1≤ m):trans (s*t)∈H^(weight n*m):=by
 induction n generalizing s t m with
 | zero =>
  change s∈insert _ (insert _ _) at hs
  rcases mem_insert.mp hs with rfl | h
  ·rw [zero_mul,qjc]
   exact one_mem_pow c.unit
  rcases mem_insert.mp h with rfl | h
  ·rw [one_mul]
   exact pow_subset_pow_right c.unit (by simp [weight]; omega:m≤ weight 0*m) ht
  obtain ⟨g,hg,rfl⟩:=kg.mp h
  rw [qpp]
  apply pow_subset_pow_right c.unit (by simp [weight]; omega:1+m+1≤ weight 0*m)
  rw [pow_add,pow_add,pow_one]
  exact mul_mem_mul (mul_mem_mul hg ht) (c.symm _ hg)
 | succ n ih =>
  have hw:2*(weight n*m)≤ weight (n+1)*m:=by
   rw [weight,←kp]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have:=qji n; omega))
  have hw':weight n*m≤ weight (n+1)*m:=by omega
  simp only [pool.eq_2,mem_union] at hs
  rcases hs with h | h | h | h
  ·exact pow_subset_pow_right c.unit hw' (ih h ht hm)
  ·obtain ⟨s,hs,rfl⟩:=mem_neg.mp h
   rw [neg_mul,qpq]
   exact pow_subset_pow_right c.unit hw' (c.reverse (ih hs ht hm))
  ·obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp h
   rw [add_mul,qjb]
   rw [two_mul] at hw
   apply pow_subset_pow_right c.unit hw
   rw [pow_add]
   exact mul_mem_mul (ih ha ht hm) (ih hb ht hm)
  ·obtain ⟨a,ha,b,hb,rfl⟩:=mem_mul.mp h
   rw [kp,weight,kp]
   exact ih ha (ih hb ht hm) (Nat.mul_pos (by have:=qji n; omega) hm)
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g h z:Moves F} {s t x:Space F} {i j:ι} {T K:ℝ} {m n k:ℕ}
def pot (H:Finset (Moves F)) (i:ι):=H.image fun g=>(g i).slope
def qbT (H:Finset (Moves F)) (i:ι):=
 ∃ g∈H, ∃ h∈H,g i*h i≠h i*g i
def jy (H:Finset (Moves F)) (T:ℝ) (i:ι):Prop:=
 T^2 < ((pot H i).card:ℝ)∧qbT H i
def extent (n m:ℕ):=weight (8*n+3+m+1)*4
def total (n m:ℕ):=1+extent n m*(m+1)
structure qR (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ):Prop where
 c:jT H B z K
 scale:10≤ T
 limit:(B.card:ℝ)≤ T^n
 size : ∀ k≤ total n (kd ι),((H^k).card:ℝ)≤ B.card*T
lemma qR.qkk (w:qR H B z K T n) (hg:g∈H) (hh:h∈H) :
  ∃ t:Space F,trans t∈H^4 ∧ ∀ i,t i=0 ↔ g i*h i=h i*g i:=by
 let u:=(g*h)*(h*g)⁻¹
 let t:Space F:=fun i=>(u i).v
 have ht:trans t=u:=by
  ext i:1
  apply ((u i).qpk).mpr
  simp only [u,Pi.mul_apply,Pi.inv_apply,Aff1.slope_mul,Aff1.qiO]
  rw [kK (h i).slope,mul_inv_cancel₀
   (mul_ne_zero (g i).qax (h i).qax)]
 refine ⟨t,?_,fun i => ?_⟩
 ·rw [ht,show 4=2+2 from rfl,pow_add,sq]
  exact mul_mem_mul (mul_mem_mul hg hh) (by
   rw [←sq]; exact w.c.reverse (by rw [sq]; exact mul_mem_mul hh hg))
 ·have hi:Aff1.tr (t i)=(g i*h i)*(h i*g i)⁻¹:=congrFun ht i
  rw [←mul_inv_eq_one (a:=g i*h i),←hi]
  exact ⟨fun he=>by rw [he,Aff1.qiY],fun he=>congrArg Aff1.v he⟩
lemma qR.visible (w:qR H B z K T n) (h:qbT H i) :
  ∃ t:Space F,trans t∈H^4∧t i≠0 ∧ ∀ j, ¬qbT H j→ t j=0:=by
 obtain ⟨g,hg,k,hk,he⟩:=h
 obtain ⟨t,ht,hc⟩:=w.qkk hg hk
 exact ⟨t,ht,fun hz=>he ((hc i).mp hz),fun j hj=>(hc j).mpr
  (by_contra fun h=>hj ⟨g,hg,k,hk,h⟩)⟩
lemma qR.power (w:qR H B z K T n) (hs:s∈pool (seeds H) m)
  (hm:m≤8*n+3+kd ι+1) (ht:trans t∈H^4) :
  trans (s*t)∈H^(extent n (kd ι)):=
 w.c.qpr (qaU hm hs) ht (by decide)
set_option maxHeartbeats 1800000 in
lemma qR.field (w:qR H B z K T n) (hi:jy H T i) :
  ∃ E:Subfield (F i), ∀ a,a∈E ↔ ∃ s∈pool (seeds H) (8*n),s i=a:=by
 let A:=(seeds H).image (Pi.evalRingHom F i)
 have h₀:0∈A:=kg.mpr ⟨0,mem_insert_self _ _,rfl⟩
 have h₁:1∈A:=kg.mpr ⟨1,mem_insert_of_mem (mem_insert_self _ _),rfl⟩
 have ha:T^2 < (A.card:ℝ):=by
  refine hi.1.trans_le (ki.mpr (kk ?_))
  intro a h
  obtain ⟨g,hg,rfl⟩:=kg.mp h
  exact kg.mpr ⟨slopes g,mem_insert_of_mem (mem_insert_of_mem
   (kf slopes hg)),rfl⟩
 let d:=extent n (kd ι)
 have hd:d≤ total n (kd ι):=by
  unfold total; rw [mul_add,mul_one]; unfold d; omega
 have hu:((pool A (8*n)).card:ℝ)≤ T^(n+1):=by
  obtain ⟨t,ht,ht',_⟩:=w.visible hi.2
  rw [pow_succ]
  have ht'':0≤ T:=by linarith [w.scale]
  refine kj ?_ ((w.size d hd).trans (kb w.limit ht''))
  apply ki.mpr
  unfold A
  rw [←qiy]
  refine card_le_card_of_surjOn (fun g:Moves F=>(g i).v/t i) ?_
  intro a h
  obtain ⟨s,hs,rfl⟩:=kg.mp h
  exact ⟨trans (s*t),w.power hs (by omega) ht,mul_div_cancel_right₀ _ ht'⟩
 obtain ⟨E,hE⟩:=qkU w.scale h₀ h₁ ha n hu
 refine ⟨E,fun a => ?_⟩
 unfold A at hE
 rw [hE,←qiy]
 exact kg
def qbk (H:Finset (Moves F)) (n:ℕ) (i j:ι):Prop:=
 ∃ s∈pool (seeds H) (8*n+3),s i≠0∧s j=0
lemma qR.qhG (w:qR H B z K T n) (hj:jy H T j)
  (h : ¬qbk H n i j) (k:ℕ) :
  ∀ s∈pool (seeds H) (8*n),s j=k→ s i=k:=by
 obtain ⟨E,hE⟩:=w.field hj
 have he : ∀ a∈pool (seeds H) (8*n+1), ∀ b∈pool (seeds H) (8*n+1),
   a j=b j→ a i=b i:=by
  intro a ha b hb hab
  by_contra hn
  exact h ⟨a-b,vn ha hb,sub_ne_zero.mpr hn,sub_eq_zero.mpr hab⟩
 have h₁:(1:Space F)∈pool (seeds H) (8*n):=
  jc (mem_insert_of_mem (mem_insert_self _ _)) _
 induction k with
 | zero =>
  intro s hs hs'
  simp only [Nat.cast_zero] at *
  exact he _ (qcl _ _ hs) 0 (jc (mem_insert_self _ _) _) hs'
 | succ k ih =>
  intro s hs hs'
  obtain ⟨t,ht,ht'⟩:=(hE k).mp (natCast_mem E _)
  have hh:=he s (qcl _ _ hs) _ (qen ht h₁) (by
   rw [hs',Nat.cast_succ,Pi.add_apply,Pi.one_apply,ht'])
  rw [hh,Pi.add_apply,Pi.one_apply,ih t ht ht',Nat.cast_succ]
lemma qR.qoP (w:qR H B z K T n) (hj:jy H T j)
  (hp:ringChar (F i)≠ringChar (F j)):qbk H n i j:=by
 by_contra hn
 have hc:=w.qhG hj hn (ringChar (F j)) 0 (jc (mem_insert_self _ _) _)
  ((ringChar.spec _ _).mpr dvd_rfl).symm
 exact hp ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar _) (CharP.prime_ringChar _)).mp
  (ringChar.dvd hc.symm))
lemma qoS (hi:jy H T i) (hj:((pot H j).card:ℝ)≤ T^2) (n:ℕ) :
  qbk H n i j:=by
 by_contra hn
 have hh : ∀ g∈H, ∀ h∈H,(g j).slope=(h j).slope→(g i).slope=(h i).slope:=by
  intro g hg h hh he
  by_contra hc
  exact hn ⟨slopes g - slopes h,vn
   (jc (mem_insert_of_mem (mem_insert_of_mem (kf slopes hg))) (8*n+1))
   (jc (mem_insert_of_mem (mem_insert_of_mem (kf slopes hh))) (8*n+1)),
   sub_ne_zero.mpr hc,sub_eq_zero.mpr he⟩
 have he : ∀ a∈pot H j, ∃ g∈H,(g j).slope=a:=fun _ h=>kg.mp h
 choose! g hg h' using he
 refine (not_le.mpr hi.1) (kj (ki.mpr
  (card_le_card_of_surjOn (fun a=>(g a i).slope) ?_)) hj)
 intro x hx
 obtain ⟨u,hu,rfl⟩:=kg.mp hx
 have ha:(u j).slope∈pot H j:=kf (fun g=>(g j).slope) hu
 exact ⟨_,ha,hh _ (hg _ ha) _ hu (h' _ ha)⟩
def qbW (H:Finset (Moves F)) (T:ℝ) (n:ℕ):=
 ∀ i,jy H T i → ∀ j,jy H T j→ i≠j→ qbk H n i j
lemma qR.distinct (w:qR H B z K T n)
  (hp:Function.Injective (fun i=>ringChar (F i))):qbW H T n:=
 fun _ _ _ hj he=>w.qoP hj (hp.ne he)
set_option maxHeartbeats 1800000 in
lemma qlw (e:qbW H T n) (hi:jy H T i) (I:Finset ι) :
  ∃ s∈pool (seeds H) (8*n+3+I.card),s i≠0 ∧
   ∀ j∈I,i≠j→ qbT H j→ s j=0:=by
 induction I using Finset.induction_on with
 | empty =>
  exact ⟨1,jc (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
   fun j hj=>False.elim (notMem_empty _ hj)⟩
 | @insert j I hj ih =>
  obtain ⟨s,hs,hs',he⟩:=ih
  rw [card_insert_of_notMem hj,←add_assoc]
  by_cases h:i≠j∧qbT H j
  ·have ht:qbk H n i j:=by
     rcases lt_or_ge (T^2) ((pot H j).card:ℝ) with ht | ht
     ·exact e _ hi _ ⟨ht,h.2⟩ h.1
     ·exact qoS hi ht _
   obtain ⟨t,ht,ht₁,ht₂⟩:=ht
   refine ⟨s*t,qau hs (qaU (by omega) ht),mul_ne_zero hs' ht₁,?_⟩
   intro k hk hk' hc
   rw [Pi.mul_apply]
   rcases mem_insert.mp hk with rfl | hk
   · rw [ht₂,mul_zero]
   · rw [he _ hk hk' hc,zero_mul]
  ·refine ⟨s,qcl _ _ hs,hs',?_⟩
   intro k hk hk' hc
   rcases mem_insert.mp hk with rfl | hk
   ·exact False.elim (h ⟨hk',hc⟩)
   ·exact he _ hk hk' hc
def Solo (i:ι) (t:Space F):=∀ j,i≠j→ t j=0
def shifts (H:Finset (Moves F)) (k:ℕ):Finset (Space F):=
 univ.filter fun t=>trans t∈H^k
lemma qeg:t∈shifts H k ↔ trans t∈H^k:=by simp [shifts]
def qdv (H:Finset (Moves F)) (k:ℕ) (i:ι) (b:Bool):=
 (shifts H k).filter (fun t=>b=true→ Solo i t)
set_option maxHeartbeats 1800000 in
lemma qR.access (w:qR H B z K T n) (hi:jy H T i)
  (b:Bool) (e:b=true→ qbW H T n) :
  ∃ (E:Subfield (F i)) (u:F i),u≠0 ∧
   (∀ g∈H,(g i).slope∈E)∧(∀ a∈E, ∃ s∈pool (seeds H) (8*n),s i=a) ∧
   (∀ a∈E, ∃ t∈qdv H (extent n (kd ι)) i b,t i=a*u):=by
 obtain ⟨t,ht,ht',ht''⟩:=w.visible hi.2
 obtain ⟨E,hE⟩:=w.field hi
 obtain ⟨v,hv,hv',hv''⟩ : ∃ v∈pool (seeds H) (8*n+3+kd ι),
   v i≠0∧(b=true→ Solo i (v*t)):=by
  by_cases hb:b=true
  ·obtain ⟨v,hv,hv',hv''⟩:=qlw (e hb) hi univ
   rw [card_univ] at hv
   refine ⟨v,hv,hv',fun _ j hj => ?_⟩
   rw [Pi.mul_apply]
   by_cases hc:qbT H j
   · rw [hv'' _ (mem_univ _) hj hc,zero_mul]
   · rw [ht'' _ hc,mul_zero]
  ·exact ⟨1,jc (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
     fun h=>(hb h).elim⟩
 refine ⟨E,(v*t) i,mul_ne_zero hv' ht',?_,fun a=>(hE a).mp,?_⟩
 ·intro g hg
  exact (hE _).mpr ⟨slopes g,jc
   (mem_insert_of_mem (mem_insert_of_mem (kf slopes hg))) _,rfl⟩
 ·intro a ha
  obtain ⟨s,hs,rfl⟩:=(hE a).mp ha
  refine ⟨s*(v*t),kc.mpr ⟨qeg.mpr ?_,?_⟩,rfl⟩
  ·rw [←kp]
   exact w.power (qau (qaU (by omega) hs) hv) le_rfl ht
  ·intro hb j hj
   rw [Pi.mul_apply,hv'' hb j hj,mul_zero]
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g h z:Moves F} {t x:Space F} {r T K M:ℝ} {n k:ℕ}
variable {D:Finset (Space F)} {a b f:Space F→ℝ}
lemma qR.average (w:qR H B z K T n)
  (hk:1+k≤ total n (kd ι)) (hD : ∀ t∈D,trans t∈H^k)
  (p:Moves F→ℝ) (hp : ∀ g,0≤ p g) (hm:0≤ M)
  (hs : ∀ g, ∑ t∈D,p (g*(trans t)⁻¹)≤ M) :
  D.card*(∑ g∈B,p g)≤ B.card*T*M:=by
 have hh (t) (ht:t∈D):(∑ g∈B,p g) ≤ ∑ u∈H^(1+k),p (z*u*(trans t)⁻¹):=by
  have he:Set.MapsTo (fun g=>z⁻¹*g*trans t) ↑B ↑(H^(1+k)):=by
   intro g hg
   rw [pow_add,pow_one]
   exact mul_mem_mul (w.c.sub g hg) (hD t ht)
  have hi:Function.Injective (fun g=>z⁻¹*g*trans t):=
   fun _ _ h=>mul_left_cancel (mul_right_cancel h)
  have h:=qbu _ he hi.injOn (fun u=>p (z*u*(trans t)⁻¹)) (fun _=>hp _)
  simp only [←kp,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h
  exact h
 rw [←kv,←sum_const]
 refine (kq hh).trans ?_
 rw [sum_comm]
 have hc:=sum_le_card_nsmul (H^(1+k))
  (fun g => ∑ t∈D,p (z*g*(trans t)⁻¹)) M (fun _ _=>hs _)
 rw [kv] at hc
 exact hc.trans (kb (w.size _ hk) hm)
def absCorr (b a:Space F→ℝ) (g:Moves F):=corr (fun x => |b x|) (fun x => |a x|) g
lemma qhy (b a:Space F→ℝ) (g:Moves F):0≤ absCorr b a g:=
 kE fun _ _=>kC (kH _) (kH _)
lemma qfZ (b a:Space F→ℝ) (g:Moves F) : |corr b a g| ≤ absCorr b a g:=by
 unfold corr
 exact (abs_sum_le_sum_abs _ _).trans (kq fun _ _=>(abs_mul _ _).le)
lemma qiU (b a:Space F→ℝ) (g:Moves F)
  (hs : ∀ x, ∑ t∈D, |a (x+t)| ≤ M) :
  ∑ t∈D,absCorr b a (g*(trans t)⁻¹)≤ M*mass b:=by
 have he (t:Space F):absCorr b a (g*(trans t)⁻¹) =
   ∑ x, |a (g⁻¹ • x+t)| * |b x|:=by
  unfold absCorr
  rw [←qea]
  simp only [mul_inv_rev,inv_inv,corr,mul_smul,qja]
 simp_rw [he]
 rw [sum_comm]
 unfold mass
 rw [mul_sum]
 refine kq fun x _ => ?_
 rw [←sum_mul]
 exact kb (hs _) (kH _)
lemma qR.qoC (w:qR H B z K T n)
  (hk:1+k≤ total n (kd ι)) (hD : ∀ t∈D,trans t∈H^k)
  (hs : ∀ x, ∑ t∈D, |f (x+t)| ≤ M) (hm:0≤ M)
  (hf:mass f≤ r*T) (hr:0 < r) (hb:B⊆rich (Moves F) f r T)
  (hp:0 < (B.card:ℝ)) :
  (D.card:ℝ)≤ T^3*M:=by
 have ht:0 < T:=by linarith [w.scale]
 have h:=w.average hk hD (absCorr f f) (qhy _ _) (M:=M*(r*T))
  (by positivity) (fun g=>(qiU f f g hs).trans
   (ka hf hm))
 have h':B.card*(r/T) ≤ ∑ g∈B,absCorr f f g:=by
  rw [←kv,←sum_const]
  exact kq fun g hg=>(jI.mp (hb hg)).trans
   ((le_abs_self _).trans (qfZ _ _ _))
 apply ky _ (show 0 < (B.card:ℝ)*(r/T) by positivity)
 refine (ka h' (ke _)).trans (h.trans ?_)
 apply le_of_eq
 field_simp
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] {U V:Finset F} {x y a b:F}
def base (F:Type*) [Field F] [Fintype F]:=univ.filter (fun x:F=>x∈(⊥ : Subfield F))
lemma vV:x∈base F ↔ x∈(⊥ : Subfield F):=by simp [base]
lemma qeQ (F:Type*) [Field F] [Fintype F]:(base F).card=ringChar F:=by
 let:Fact (Nat.Prime (ringChar F)):=⟨CharP.prime_ringChar _⟩
 have he:(↥(base F)) ≃ (⊥ : Subfield F):=
  Equiv.subtypeEquiv (Equiv.refl F) (fun _=>vV)
 rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,Nat.card_congr he]
 exact Subfield.card_bot F _
lemma qoZ {E:Subfield F} (hx:x∈E) (hne:x ∉ (⊥ : Subfield F))
  (h : ∀ y∈E,y∈V):(ringChar F)^2≤ V.card:=by
 rw [←qeQ,sq,←card_product]
 let P:=(⊥ : Subfield F)
 have he : ∀ a∈base F,a∈E:=fun _ ha=>(show P≤ E from bot_le) (vV.mp ha)
 refine card_le_card_of_injOn (mix x) ?_ ?_
 ·intro p hp
  obtain ⟨ha,hb⟩:=kn.mp hp
  exact h _ (E.add_mem (he _ ha) (E.mul_mem hx (he _ hb)))
 ·rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hm
  obtain ⟨ha,hb⟩:=kn.mp hp
  obtain ⟨hc,hd⟩:=kn.mp hq
  change a+x*b=c+x*d at hm
  by_cases he':b=d
  ·rw [he'] at hm
   exact Prod.ext (add_right_cancel hm) he'
  ·have hh:x=(c-a)/(b-d):=(eq_div_iff (sub_ne_zero.mpr he')).mpr
     (by linear_combination hm)
   apply False.elim
   apply hne
   rw [hh]
   exact P.div_mem (P.sub_mem (vV.mp hc) (vV.mp ha))
     (P.sub_mem (vV.mp hb) (vV.mp hd))
def line (x:F):=(base F).image fun a=>a*x
def Ray (U:Finset F):=∃ x:F,x≠0∧U=line x
lemma qat:a∈line x ↔ ∃ c∈(⊥ : Subfield F),c*x=a:=by
 simp only [line,kg,vV]
lemma Ray.card (h:Ray U):U.card=ringChar F:=by
 obtain ⟨x,hx,rfl⟩:=h
 exact (card_image_of_injOn (mul_left_injective₀ hx).injOn).trans (qeQ _)
lemma Ray.zero (h:Ray U):0∈U:=by
 obtain ⟨x,_,rfl⟩:=h
 exact qat.mpr ⟨0,zero_mem _,zero_mul _⟩
lemma Ray.sub (h:Ray U) (hx:x∈U) (hy:y∈U):x-y∈U:=by
 obtain ⟨t,_,rfl⟩:=h
 obtain ⟨a,ha,rfl⟩:=qat.mp hx
 obtain ⟨b,hb,rfl⟩:=qat.mp hy
 exact qat.mpr ⟨a-b,sub_mem ha hb,sub_mul _ _ _⟩
lemma Ray.mul (h:Ray U) (ha:a∈(⊥ : Subfield F)) (hx:x∈U):a*x∈U:=by
 obtain ⟨t,_,rfl⟩:=h
 obtain ⟨b,hb,rfl⟩:=qat.mp hx
 exact qat.mpr ⟨_,mul_mem ha hb,kp _ _ _⟩
lemma Ray.det (h:Ray U) (hx:x∈U) (hx':x≠0)
  (hy:y∈U):y/x∈(⊥ : Subfield F):=by
 obtain ⟨t,ht,rfl⟩:=h
 obtain ⟨a,ha,rfl⟩:=qat.mp hx
 obtain ⟨b,hb,rfl⟩:=qat.mp hy
 rw [mul_div_mul_right _ _ ht]
 exact Subfield.div_mem _ hb ha
lemma Ray.unique (hu:Ray U) (hv:Ray V) (hx:x∈U) (hy:x∈V) (hn:x≠0):U=V:=by
 refine eq_of_subset_of_card_le ?_ (by rw [hu.card,hv.card])
 intro y h
 simpa only [div_mul_cancel₀ _ hn] using hv.mul (hu.det hx hn h) hy
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g h z:Moves F} {t x y:Space F} {i j:ι} {r T K M:ℝ} {m n:ℕ}
variable {D:Finset (Space F)} {a b f:Space F→ℝ}
def qak (f:Space F→ℝ) (i:ι) (M:ℝ):=
 ∀ x, ∑ y:F i, |f (x+Pi.single i y)| ≤ M
lemma Solo.single (h:Solo i t):Pi.single i (t i)=t:=by
 ext j
 by_cases hj:j=i
 · subst j; rw [Pi.single_eq_same]
 · rw [Pi.single_eq_of_ne hj,h _ (Ne.symm hj)]
lemma qak.sum (h:qak f i M)
  (hD : ∀ t∈D,Solo i t) (x:Space F) : ∑ t∈D, |f (x+t)| ≤ M:=by
 refine kj ?_ (h x)
 have hi:Set.InjOn (fun t:Space F=>t i) ↑D:=by
  intro u hu v hv he
  exact (hD u hu).single.symm.trans ((congrArg (Pi.single i) he).trans (hD v hv).single)
 have hh:=qbu _ (fun _ _=>mem_univ _) hi
  (fun y => |f (x+Pi.single i y)|) (fun _=>kH _)
 refine kj (le_of_eq ?_) hh
 exact kB rfl fun t ht=>by rw [(hD t ht).single]
lemma qpj (n m:ℕ):1+extent n m≤ total n m:=by
 unfold total
 rw [mul_add,mul_one]; omega
structure jM (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ)
  (f:Space F→ℝ) (r:ℝ):Prop extends qR H B z K T n where
 richB:B⊆rich (Moves F) f r T
 pos:0 < r
 many:0 < (B.card:ℝ)
 weightBound:mass f≤ r*T
lemma jM.qdw (w:jM H B z K T n f r) (i:ι) (b:Bool)
  (hm:0≤ M) (hs:b=true→ qak f i M) (ha:b=false→ mass f≤ M) :
  ((qdv H (extent n (kd ι)) i b).card:ℝ)≤ T^3*M:=by
 refine w.toqR.qoC (qpj _ _) (fun t ht =>
  qeg.mp (kc.mp ht).1) ?_ hm w.weightBound w.pos w.richB w.many
 intro x
 by_cases h:b=false
 ·refine kj ?_ (ha h)
  exact qbu (fun t=>x+t) (fun _ _=>mem_univ _)
   (add_right_injective x).injOn (fun u => |f u|) (fun _=>kH _)
 ·have h':b=true:=by simp_all only [Bool.not_eq_false]
  exact (hs h').sum (D:=qdv H (extent n (kd ι)) i b) (fun t ht=>(kc.mp ht).2 h') x
lemma jM.qiC (w:jM H B z K T n f r) (hi:jy H T i)
  (b:Bool) (e:b=true→ qbW H T n)
  (hu:((qdv H (extent n (kd ι)) i b).card:ℝ) < (ringChar (F i):ℝ)^2)
  (hg:g∈H):(g i).slope∈(⊥ : Subfield (F i)):=by
 obtain ⟨E,v,hv,hh,_,ha⟩:=w.toqR.access hi b e
 by_contra hn
 let D:=qdv H (extent n (kd ι)) i b
 have hs : ∀ a∈E,a∈D.image (fun t=>t i/v):=by
  intro a h
  obtain ⟨t,ht,ht'⟩:=ha a h
  exact kg.mpr ⟨t,ht,by rw [ht',mul_div_cancel_right₀ _ hv]⟩
 have h:=(qoZ (hh _ hg) hn hs).trans card_image_le
 exact (not_le.mpr hu) (by exact_mod_cast h)
structure qcx (H:Finset (Moves F)) (n:ℕ) (i:ι) (V:Finset (F i)):Prop where
 line:Ray V
 move : ∀ y∈V,trans (Pi.single i y:Space F)∈H^(extent n (kd ι))
 prime : ∀ g∈H,(g i).slope∈(⊥ : Subfield (F i))
lemma jM.qhS (w:jM H B z K T n f r) (hi:jy H T i)
  (e:qbW H T n) (hm:0≤ M) (hs:qak f i M)
  (hp:T^3*M < (ringChar (F i):ℝ)^2) :
  ∃ V,qcx H n i V:=by
 obtain ⟨E,v,hv,_,_,ha⟩:=w.toqR.access hi true (fun _=>e)
 have hu:=(w.qdw i true hm (fun _=>hs) (by simp)).trans_lt hp
 refine ⟨line v,⟨v,hv,rfl⟩,?_,fun _=>w.qiC hi true (fun _=>e) hu⟩
 intro y hy
 obtain ⟨c,hc,rfl⟩:=qat.mp hy
 obtain ⟨t,ht,ht'⟩:=ha c ((show (⊥ : Subfield (F i))≤ E from bot_le) hc)
 obtain ⟨ht,he⟩:=kc.mp ht
 rw [←ht',(he rfl).single]
 exact qeg.mp ht
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
abbrev Twin (F:Type*):=fun _:Bool=>F
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] {B H:Finset (Moves (Twin F))} {g h z:Moves (Twin F)} {f:Space (Twin F)→ℝ} {r T K:ℝ} {n:ℕ} {i j:Bool}
def jb (g:Moves (Twin F)):=(g false).slope*(g true).slope=1
def vN (F:Type*) [Field F]:Subgroup (Moves (Twin F)) where
 carrier:={g | jb g}
 mul_mem':=by
  intro x y hx hy
  change jb x at hx
  change jb y at hy
  change jb (x*y)
  simp only [jb,Pi.mul_apply,Aff1.slope_mul]
  rw [mul_mul_mul_comm,hx,hy,mul_one]
 one_mem':=by change jb 1; simp [jb]
 inv_mem':=by
  intro x hx
  change jb x at hx
  change jb x⁻¹
  simp only [jb,Pi.inv_apply,Aff1.qiO]
  rw [←mul_inv,hx,inv_one]
lemma jb.pair (hg:jb g) (he:i≠j) :
  (g i).slope*(g j).slope=1:=by
 cases i <;> cases j <;> first | contradiction | exact hg | exact (kK _ _).trans hg
lemma jM.qnX (w:jM H B z K T n f r)
  (h : ∀ g∈H,jb g) (hr:T^3*(r*T) < (ringChar F:ℝ)^2) :
  qbW H T n:=by
 intro i hi j hj he
 by_contra hn
 have ht:10≤ T:=w.scale
 have h₁:0≤ T:=by linarith
 have hu:=(w.qdw j false (kC w.pos.le h₁) (by simp)
  (fun _=>w.weightBound)).trans_lt hr
 have hp:pot H i ⊆ {1,-1}:=by
  intro x hx
  obtain ⟨g,hg,rfl⟩:=kg.mp hx
  have e:=w.qiC hj false (by simp) hu hg
  obtain ⟨k,hk⟩:=qjI e
  have ha:=w.toqR.qhG hj hn k (slopes g)
   (jc (mem_insert_of_mem (mem_insert_of_mem (kf slopes hg))) _) hk.symm
  have hh:(g i).slope=(g j).slope:=ha.trans hk
  simp only [mem_insert,mem_singleton,←mul_self_eq_one_iff]
  exact (congrArg (fun x=>(g i).slope*x) hh).trans ((h g hg).pair he)
 have hh:((pot H i).card:ℝ)≤2:=by
  have he':=(kk hp).trans (card_insert_le _ _)
  rw [card_singleton] at he'
  exact_mod_cast he'
 nlinarith [hi.1]
lemma jM.qnV (w:jM H B z K T n f r)
  (h : ∀ g∈H,jb g) (hr:T^3*(r*T) < (ringChar F:ℝ)^2)
  (hp:T^4 < (ringChar F:ℝ)) (hs : ∀ i,qak f i T) (i:Bool) :
  ¬jy H T i:=by
 intro hi
 have ht:=w.scale
 have h₁:0≤ T:=by linarith
 have he:=w.qnX h hr
 have hm:T^3*T < (ringChar F:ℝ)^2:=by
  rw [←pow_succ]
  exact hp.trans_le (le_self_pow₀ (by nlinarith [qey ht (by decide:4≠0)]) (by decide))
 obtain ⟨V,hv⟩:=w.qhS hi he h₁ (hs i) hm
 have hu:=w.qdw i true h₁ (fun _=>hs i) (by simp)
 rw [←pow_succ] at hu
 refine (not_le.mpr hp) (kj ?_ hu)
 rw [←hv.line.card]
 apply ki.mpr
 refine card_le_card_of_injOn (Pi.single i) ?_ (Pi.single_injective i).injOn
 intro y hy
 exact kc.mpr ⟨qeg.mpr (hv.move _ hy),fun _ _ hj=>Pi.single_eq_of_ne hj.symm _⟩
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H S:Finset (Moves F)} {g h z:Moves F} {x y:Space F} {i:ι} {r T L K:ℝ} {n k:ℕ}
variable {a b f:Space F→ℝ} {Z:ℝ}
def vr (x y:Space F):=∀ i,x i≠y i
structure Thin (f:Space F→ℝ) (r L:ℝ):Prop where
 large:10≤ L
 dim:(kd ι:ℝ)≤ L
 pos:0 < r
 total:mass f≤ r*L
 bound : ∀ x, |f x| ≤ L
 marginal : ∀ i c, ∑ x with x i=c, |f x| ≤ r/L^8
lemma Thin.positive (h:Thin f r L):0 < L:=by linarith [h.large]
set_option maxHeartbeats 1800000 in
lemma Thin.omit (h:Thin f r L) (g:Moves F) (a:Space F→ℝ)
  (ha : ∀ x, |a x| ≤ L) (x:Space F) :
  ∑ y with ¬vr y x, |a (g • y)| * |f y| ≤ r/L^6:=by
 have hr:=h.pos
 have hl:=h.positive
 let p:=fun i (y:Space F)=>y i=x i
 let w:=fun y => |a (g • y)| * |f y|
 have hh : ∑ y with ¬vr y x,w y ≤ ∑ i, ∑ y with p i y,w y:=by
  simp only [sum_filter]
  rw [sum_comm]
  refine kq fun y _ => ?_
  have hn (i):0≤ if p i y then w y else 0:=by unfold w; split <;> positivity
  by_cases he : ¬vr y x
  ·rw [if_pos he]
   simp only [vr,not_forall,ne_eq,not_not] at he
   obtain ⟨i,hi⟩:=he
   exact kj (le_of_eq (if_pos (show p i y from hi)).symm)
     (single_le_sum (fun i _=>hn i) (mem_univ i))
  ·rw [if_neg he]
   exact kE (fun i _=>hn i)
 apply hh.trans
 have hp (i) : ∑ y with p i y,w y≤ L*(r/L^8):=by
  refine kj ?_ (ka (h.marginal i (x i)) hl.le)
  rw [mul_sum]
  exact kq fun y _=>kb (ha _) (kH _)
 refine (kq (fun i _=>hp i)).trans ?_
 rw [sum_const,kv,card_univ]
 refine kj (kb h.dim (by positivity)) ?_
 apply le_of_eq; field_simp
def wt (f:Space F→ℝ) (g:Moves F) (x:Space F):=|f (g • x)| * |f x|
lemma wt_nn (f:Space F→ℝ) (g:Moves F) (x:Space F):0≤ wt f g x:=
 kC (kH _) (kH _)
lemma Thin.matches (h:Thin f r L) (hg:r/L≤ corr f f g) (x:Space F) :
  r/L^2 ≤ ∑ y with vr y x,wt f g y:=by
 have hr:=h.pos
 have hl:=h.positive
 have hw:r/L ≤ ∑ y,wt f g y:=hg.trans ((le_abs_self _).trans (qfZ _ _ _))
 rw [←sum_filter_add_sum_filter_not _ (fun y=>vr y x)] at hw
 have h' : ∑ y with ¬vr y x,wt f g y≤ r/L^6:=h.omit _ f h.bound x
 have he:r/L^2+r/L^6≤ r/L:=by
  field_simp
  have hp:L^4≤ L^5:=pow_le_pow_right₀ (by linarith [h.large]) (by decide)
  have hq:1≤ L^4:=kF (by linarith [h.large])
  nlinarith [kb h.large (show 0≤ L^4 by positivity)]
 linarith
lemma Thin.twins (h:Thin f r L) (hg:r/L≤ corr f f g) :
  (r/L^2)^2 ≤ ∑ x, ∑ y with vr y x,wt f g x*wt f g y:=by
 have hr:=h.pos
 have hl:=h.positive
 have hw:r/L^2 ≤ ∑ y,wt f g y:=(div_le_div_of_nonneg_left hr.le hl
  (le_self_pow₀ (by linarith [h.large]) (by decide))).trans (hg.trans
  ((le_abs_self _).trans (qfZ _ _ _)))
 rw [sq]
 refine kj (kb hw (by positivity)) ?_
 rw [sum_mul]
 exact kq fun x _=>by
  rw [←mul_sum]
  exact ka (h.matches hg _) (wt_nn _ _ _)
lemma qmQ (f:Space F→ℝ) (S:Finset (Moves F)) (he:vr y x) :
  ∑ g∈S,wt f g x*wt f g y ≤ |f x| * |f y| * mass f^2:=by
 let w:=fun p:Space F × Space F => |f p.1| * |f p.2|
 have hi:Function.Injective (fun g:Moves F=>(g • x,g • y)):=by
  intro g h he'
  obtain ⟨ha,hb⟩:=Prod.mk.inj he'
  exact funext fun i=>Aff1.qfG (he i) (congrFun hb i) (congrFun ha i)
 have hm:mass f^2 = ∑ p∈(univ:Finset (Space F)) ×ˢ univ,w p:=by
  rw [sum_product,sq]
  simp only [mass,w,sum_mul,mul_sum]
  rw [sum_comm]
 rw [hm]
 refine kj ?_ (ka
  (qbu (A:=S) (B:=univ ×ˢ univ) _ (fun _ _=>kn.mpr ⟨mem_univ _,mem_univ _⟩) hi.injOn w
   (fun _=>kC (kH _) (kH _))) (by positivity))
 rw [mul_sum]
 apply le_of_eq
 exact kB rfl fun g _=>by simp only [wt,w]; ring
lemma qpz (f:Space F→ℝ) (S:Finset (Moves F)) :
  ∑ g∈S, ∑ x, ∑ y with vr y x,wt f g x*wt f g y≤ mass f^4:=by
 rw [sum_comm]
 have hm:mass f^4 = ∑ x, ∑ y, |f x| * |f y| * mass f^2:=by
  simp_rw [←sum_mul,←mul_sum,←sum_mul]
  unfold mass
  ring
 rw [hm]
 refine kq fun x _ => ?_
 rw [sum_comm]
 exact (kq (fun y h=>qmQ f S (x:=x) (y:=y) (kc.mp h).2)).trans
  (sum_le_univ_sum_of_nonneg fun y=>by positivity)
lemma Thin.qoh (h:Thin f r L) (hz:Z≤ L) (hz':0 < Z) :
  ((rich (Moves F) f r Z).card:ℝ)≤ r^2*L^10:=by
 have hr:=h.pos
 have hl:=h.positive
 let S:=rich (Moves F) f r Z
 have he:S.card*(r/L^2)^2≤ mass f^4:=by
  rw [←kv,←sum_const]
  exact kj (kq fun g hg=>h.twins (g:=g) ((div_le_div_of_nonneg_left hr.le
   hz' hz).trans (jI.mp hg))) (qpz _ _)
 apply ky _ (show 0 < (r/L^2)^2 by positivity)
 refine he.trans ?_
 calc
  _≤(r*L)^4:=by
   have h₀:0≤ mass f:=kE fun _ _=>kH _
   gcongr
   exact h.total
  _=r^2*L^8*(r/L^2)^2:=by field_simp
  _≤_:=by gcongr <;> linarith [h.large]
def qbH (H:Finset (Moves F)) (i:ι):=H.image fun g=>g i
def Few (H:Finset (Moves F)) (i:ι) (T:ℝ) (c:F i):=
 ∀ a,a≠c → ∀ b,(((qbH H i).filter (fun g=>g • a=b)).card:ℝ)≤ T^2
set_option maxHeartbeats 1800000 in
lemma qid (hi : ¬jy H T i) (ht:10≤ T) :
  ∃ c,Few H i T c:=by
 by_cases hp:((pot H i).card:ℝ)≤ T^2
 ·refine ⟨0,fun a _ b=>kj (ki.mpr
   (card_le_card_of_injOn Aff1.slope ?_ ?_)) hp⟩
  ·intro g hg
   obtain ⟨k,hk,rfl⟩:=kg.mp (kc.mp hg).1
   exact kf (fun k=>(k i).slope) hk
  ·intro g hg h hh he
   exact Aff1.qec he ((kc.mp hg).2.trans (kc.mp hh).2.symm)
 have hc : ∀ g∈qbH H i, ∀ h∈qbH H i,g*h=h*g:=by
  intro g hg h hh
  obtain ⟨l,hl,rfl⟩:=kg.mp hg
  obtain ⟨k,hk,rfl⟩:=kg.mp hh
  exact by_contra fun h=>hi ⟨lt_of_not_ge hp,l,hl,k,hk,h⟩
 obtain ⟨g,hg,he⟩ : ∃ g∈qbH H i,g.slope≠1:=by
  by_contra! h
  have ha:pot H i ⊆ {1}:=by
   intro a ha
   obtain ⟨g,hg,rfl⟩:=kg.mp ha
   exact mem_singleton.mpr (h _ (kf (fun g=>g i) hg))
  have h₁:=kk ha
  rw [card_singleton] at h₁
  exact hp (kj (Nat.cast_le_one.mpr h₁) (by nlinarith))
 refine ⟨-g.v/(g.slope-1),fun a ha b=>kj (Nat.cast_le_one.mpr
  (card_le_one.mpr ?_)) (by nlinarith)⟩
 intro x hx y hy
 exact Aff1.qkl he ha (hc _ hg _ (kc.mp hx).1)
  (hc _ hg _ (kc.mp hy).1) ((kc.mp hx).2.trans (kc.mp hy).2.symm)
structure Bands (H:Finset (Moves F)) (I:Finset ι) (V : ∀ i,Finset (F i))
  (c:Space F) (T:ℝ) (n:ℕ):Prop where
 large:10≤ T
 unit:1∈H
 on : ∀ i∈I,qcx H n i (V i)
 off : ∀ i ∉ I,V i = {0} ∧ Few H i T (c i)
def qjl (H:Finset (Moves F)) (T:ℝ) (n:ℕ):=
 ∃ I V c,Bands H I V c T n
lemma jM.frame (w:jM H B z K T n f r)
  (hd : ∀ i,jy H T i → ∃ V,qcx H n i V):qjl H T n:=by
 let I:=univ.filter (jy H T)
 have he (i) : ∃ (V:Finset (F i)) (c:F i),(i∈I→ qcx H n i V) ∧
   (i ∉ I→ V = {0} ∧ Few H i T c):=by
  by_cases hi:jy H T i
  ·obtain ⟨V,hV⟩:=hd i hi
   exact ⟨V,0,fun _=>hV,fun h=>(h (kc.mpr ⟨mem_univ _,hi⟩)).elim⟩
  ·obtain ⟨c,hc⟩:=qid hi w.scale
   exact ⟨{0},c,fun h=>(hi (kc.mp h).2).elim,fun _=>⟨rfl,hc⟩⟩
 choose V c hV hc using he
 exact ⟨I,V,c,w.scale,w.c.unit,hV,hc⟩
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {H:Finset (Moves F)} {g h z:Moves F} {s t x y:Space F} {i j:ι} {T:ℝ} {n:ℕ}
variable {a f:Space F→ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X:Finset (Space F)}
def blockSet (V : ∀ i,Finset (F i)):=Fintype.piFinset V
def cell (V : ∀ i,Finset (F i)) (x:Space F):=(blockSet V).image fun t=>x+t
def cells (V : ∀ i,Finset (F i)):=univ.image (cell V)
def vol (V : ∀ i,Finset (F i)):ℝ:=(blockSet V).card
def qbS (c:Space F) (I:Finset ι) (x:Space F):=∀ i ∉ I,x i≠c i
lemma vJ:t∈blockSet V ↔ ∀ i,t i∈V i:=Fintype.mem_piFinset
lemma qaR:y∈cell V x ↔ y-x∈blockSet V:=by
 constructor
 ·intro h
  obtain ⟨t,ht,rfl⟩:=kg.mp h
  rwa [add_sub_cancel_left]
 ·intro h
  exact kg.mpr ⟨_,h,by abel⟩
namespace Bands
variable (d:Bands H I V c T n)
include d
lemma zero (i):0∈V i:=by
 by_cases hi:i∈I
 ·exact (d.on _ hi).line.zero
 · rw [(d.off _ hi).1]; exact mem_singleton_self _
lemma sub (i) {x y:F i} (hx:x∈V i) (hy:y∈V i):x-y∈V i:=by
 by_cases hi:i∈I
 ·exact (d.on _ hi).line.sub hx hy
 ·simp [(d.off _ hi).1] at hx hy ⊢
  rw [hx,hy,sub_zero]
lemma qeV:(0:Space F)∈blockSet V:=vJ.mpr d.zero
lemma qeB:0 < vol V:=kw.mpr (card_pos.mpr ⟨_,d.qeV⟩)
lemma qct (hx:x∈blockSet V) (hy:y∈blockSet V):x-y∈blockSet V:=
 vJ.mpr fun i=>d.sub i (vJ.mp hx _) (vJ.mp hy _)
lemma qdS (hx:x∈blockSet V) (hy:y∈blockSet V):x+y∈blockSet V:=by
 simpa using d.qct hx (d.qct d.qeV hy)
lemma own (x:Space F):x∈cell V x:=qaR.mpr (by rw [sub_self]; exact d.qeV)
lemma qcI (h:y∈cell V x):cell V y=cell V x:=by
 ext z
 rw [qaR,qaR]
 exact ⟨fun h'=>by simpa using d.qdS h' (qaR.mp h),fun h'=>by
  have ht:=d.qct h' (qaR.mp h)
  rwa [show z-x-(y-x)=z-y by abel] at ht⟩
lemma within (hX:X∈cells V):x∈X ↔ cell V x=X:=by
 obtain ⟨y,_,rfl⟩:=kg.mp hX
 exact ⟨d.qcI,fun h=>h ▸ d.own x⟩
lemma parallel (hX:X∈cells V) (hx:x∈X) (hy:y∈X):x-y∈blockSet V:=
 qaR.mp (by rw [(d.within hX).mp hy]; exact hx)
lemma qgJ (hX:X∈cells V) (hx:x∈X) (hy:y∈X) (hi:i ∉ I):x i=y i:=by
 have he:=vJ.mp (d.parallel hX hx hy) i
 rwa [(d.off _ hi).1,mem_singleton,Pi.sub_apply,sub_eq_zero] at he
lemma qgQ (f:Space F→ℝ):(∑ X∈cells V, ∑ x∈X,f x) = ∑ x,f x:=by
 refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=univ) (t:=cells V) (g:=cell V)
  (fun x hx=>kf _ hx) f)
 refine kB rfl fun X hX => ?_
 nth_rw 1 [show X=univ.filter (fun x=>cell V x=X) from Finset.ext fun x=>by
  simp only [kc,mem_univ,true_and,d.within hX]]
lemma qjL {a:F i} (hv:a∈V i):(Pi.single i a:Space F)∈blockSet V:=by
 apply vJ.mpr
 intro j
 by_cases h:j=i
 · subst j; rwa [Pi.single_eq_same]
 · rw [Pi.single_eq_of_ne h]; exact d.zero _
lemma qmm {a:F i} (hv:a∈V i) :
  trans (Pi.single i a:Space F)∈H^(extent n (kd ι)):=by
 by_cases hi:i∈I
 ·exact (d.on _ hi).move _ hv
 ·rw [(d.off i hi).1,mem_singleton] at hv
  rw [hv,Pi.single_zero,qjc]
  exact one_mem_pow d.unit
end Bands
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {H:Finset (Moves F)} {g h:Moves F} {t x y:Space F} {i:ι} {T:ℝ} {n:ℕ}
variable {a:Space F→ℝ}
variable {I J:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X:Finset (Space F)}
namespace Bands
variable (d:Bands H I V c T n)
include d
lemma qjM (ht:t∈blockSet V) :
  trans t∈H^(extent n (kd ι)*kd ι):=by
 let a:=extent n (kd ι)
 have h (J:Finset ι) :
   trans (∑ i∈J,Pi.single i (t i))∈H^(a*J.card):=by
  induction J using Finset.induction_on with
  | empty=>simp
  | @insert i J hi ih =>
   rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (a*J.card) a,
     pow_add,qjb]
   exact mul_mem_mul (d.qmm (vJ.mp ht i)) ih
 simpa [a,univ_sum_single] using h univ
omit d in
lemma qnC (n:ℕ) (ι:Type*) [Fintype ι] :
  1+extent n (kd ι)*kd ι≤ total n (kd ι):=by
 unfold total
 rw [mul_add]; omega
lemma qhz (hg:g∈H) (hX:X∈cells V) (hx:x∈X) (hy:y∈X) :
  g • x - g • y∈blockSet V:=by
 refine vJ.mpr fun i => ?_
 have he:=vJ.mp (d.parallel hX hx hy) i
 rw [Pi.sub_apply] at he
 rw [Pi.sub_apply,jF,jF,Aff1.vO,Aff1.vO,
  add_sub_add_right_eq_sub,←mul_sub]
 by_cases hi:i∈I
 ·exact (d.on _ hi).line.mul ((d.on _ hi).prime _ hg) he
 ·simp only [(d.off _ hi).1,mem_singleton] at he ⊢
  rw [he,mul_zero]
lemma qpt (hg:g∈H) (hX:X∈cells V) (hx:x∈X) (hy:y∈X) :
  cell V (g • x)=cell V (g • y):=
 d.qcI (qaR.mpr (d.qhz hg hX hx hy))
lemma qjU {a:F i} (ha:a∈V i) (x:Space F) :
  cell V (x+Pi.single i a)=cell V x:=
 d.qcI (kg.mpr ⟨_,d.qjL ha,rfl⟩)
lemma qjF {a:F i} (ha:a∈V i) (x:Space F) (hX:X∈cells V) :
  x+Pi.single i a∈X ↔ x∈X:=by
 rw [d.within hX,d.within hX,d.qjU ha]
lemma good (hX:X∈cells V) (hx:x∈X) (hy:y∈X)
  (h:qbS c I x):qbS c I y:=by
 intro i hi
 rw [d.qgJ hX hy hx hi]
 exact h i hi
omit d in
lemma qoD (V : ∀ i,Finset (F i)) (a:Space F→ℝ) (x:Space F) :
  (∑ t∈blockSet V,a (x+t)) = ∑ y∈cell V x,a y:=
 (sum_image (add_right_injective x).injOn).symm
end Bands
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] {V:Finset F} {x y a b:F}
def ways (D:Finset (Aff1 F)) (a b x y:F):ℝ:=
 (D.filter (fun g=>g • a=b∧g • x=y)).card
def qam (F:Type*) [Field F] [Fintype F]:Finset (Aff1 F):=
 univ.filter fun g=>g.slope∈(⊥ : Subfield F)
lemma qhC {s:F} (hs:s∈(⊥ : Subfield F)) (hs':s≠0) (a b:F) :
  ∃ g∈qam F,g.slope=s∧g • a=b:=by
 let g:Aff1 F:=⟨Units.mk0 _ hs',b-s*a⟩
 exact ⟨g,kc.mpr ⟨mem_univ _,hs⟩,rfl,by change s*a+(b-s*a)=b; ring⟩
lemma qpP (a b:F):ways (qam F) a b a b=(ringChar F:ℝ)-1:=by
 let D:=(qam F).filter fun g=>g • a=b∧g • a=b
 have hd:D.card=((base F).erase 0).card:=by
  refine card_bij (fun g _=>g.slope) ?_ ?_ ?_
  ·intro g hg
   exact mem_erase.mpr ⟨g.qax,vV.mpr (kc.mp (kc.mp hg).1).2⟩
  ·intro g hg h hh he
   exact Aff1.qec he ((kc.mp hg).2.1.trans (kc.mp hh).2.1.symm)
  ·intro s hs
   obtain ⟨hs,hb⟩:=mem_erase.mp hs
   obtain ⟨g,hg,he,h⟩:=qhC (vV.mp hb) hs a b
   exact ⟨g,kc.mpr ⟨hg,h,h⟩,he⟩
 change (D.card:ℝ)=_
 have hh:=card_erase_add_one (show (0:F)∈base F from vV.mpr (zero_mem _))
 rw [←hd,qeQ] at hh
 rw [←hh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
lemma qpO (h:Ray V) (ha:x-a∈V) (hb:y-b∈V)
  (hx:a≠x) (hy:b≠y):ways (qam F) a b x y=1:=by
 let s:=(y-b)/(x-a)
 have hn:s≠0:=div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
 obtain ⟨g,hg,he,he'⟩:=qhC (h.det ha (sub_ne_zero.mpr hx.symm) hb) hn a b
 have he'':g • x=y:=by
  rw [Aff1.vO] at he' ⊢
  have he₂:g.slope*(x-a)=y-b:=by rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)]
  linear_combination he'+he₂
 unfold ways
 rw [Nat.cast_eq_one]
 refine card_eq_one.mpr ⟨g,?_⟩
 ext k
 rw [mem_singleton]
 refine ⟨fun hk => ?_,by rintro rfl; exact kc.mpr ⟨hg,he',he''⟩⟩
 obtain ⟨_,hk₁,hk₂⟩:=kc.mp hk
 exact Aff1.qfG hx (hk₁.trans he'.symm) (hk₂.trans he''.symm)
def delta {α:Type*} [DecidableEq α] (x y:α):ℝ:=if x=y then 1 else 0
lemma qpN (h:Ray V) (ha:x-a∈V) (hb:y-b∈V) :
  ways (qam F) a b x y =
   (ringChar F:ℝ)*delta a x*delta b y - delta a x - delta b y+1:=by
 by_cases hx:a=x
 ·subst x
  by_cases hy:b=y
  ·subst y
   rw [qpP]
   simp [delta]
  ·have he:((qam F).filter fun g=>g • a=b∧g • a=y) = ∅:=by
     exact eq_empty_iff_forall_notMem.mpr fun _ hg =>
       hy ((kc.mp hg).2.1.symm.trans (kc.mp hg).2.2)
   simp [ways,delta,he,hy]
 ·by_cases hy:b=y
  ·subst y
   have he:((qam F).filter fun g=>g • a=b∧g • x=b) = ∅:=by
     exact eq_empty_iff_forall_notMem.mpr fun g hg=>hx ((MulAction.toPerm g).injective
       ((kc.mp hg).2.1.trans (kc.mp hg).2.2.symm))
   simp [ways,delta,he,hx]
  · simp [qpO h ha hb hx hy,delta,hx,hy]
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {H:Finset (Moves F)} {g h:Moves F} {t x y:Space F} {i j:ι} {T:ℝ} {n k:ℕ}
variable {D:Finset (Space F)} {a b f:Space F→ℝ} {W Z:ℝ}
variable {I J:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X Y:Finset (Space F)}
variable {U: ∀ i,Finset (Aff1 (F i))} {p q:Space F × Space F}
def countAt (U : ∀ i,Finset (Aff1 (F i))) (p q:Space F × Space F) (i:ι):=
 ways (U i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)
def joint (a b:Space F→ℝ) (p:Space F × Space F):=a p.1*b p.2
def earned (a b:Space F→ℝ) (p:Space F × Space F) (g:Moves F):=
 if g • p.1=p.2 then joint a b p else 0
lemma qpb (a b:Space F→ℝ) (g:Moves F) :
  ∑ p,earned a b p g=corr b a g:=by
 rw [Fintype.sum_prod_type]
 simp [earned,joint,corr,kK]
lemma qmX (U : ∀ i,Finset (Aff1 (F i))) (p q:Space F × Space F) :
  (((Fintype.piFinset U).filter fun g=>g • p.1=p.2∧g • q.1=q.2).card:ℝ)
   = ∏ i,countAt U p q i:=by
 let D:=fun i=>(U i).filter (fun g=>g • p.1 i=p.2 i∧g • q.1 i=q.2 i)
 have he:((Fintype.piFinset U).filter fun g=>g • p.1=p.2∧g • q.1=q.2) =
   Fintype.piFinset D:=by
  ext g
  simp only [D,kc,Fintype.mem_piFinset,funext_iff,jF]
  exact ⟨fun h i=>⟨h.1 i,h.2.1 i,h.2.2 i⟩,fun h =>
   ⟨fun i=>(h i).1,fun i=>(h i).2.1,fun i=>(h i).2.2⟩⟩
 rw [he,Fintype.card_piFinset,Nat.cast_prod]
 rfl
lemma qpc (a b:Space F→ℝ) (U : ∀ i,Finset (Aff1 (F i)))
  (p q:Space F × Space F) :
  ∑ g∈Fintype.piFinset U,earned a b p g*earned a b q g =
   joint a b p*(joint a b q * ∏ i,countAt U p q i):=by
 rw [←qmX,←sum_boole,mul_sum,mul_sum]
 refine kB rfl fun g _ => ?_
 by_cases hp:g • p.1=p.2 <;> by_cases hq:g • q.1=q.2 <;> simp [earned,hp,hq]
lemma qnD (a b:Space F→ℝ) (U : ∀ i,Finset (Aff1 (F i))) :
  ∑ g∈Fintype.piFinset U,corr b a g^2 =
   ∑ p,joint a b p * ∑ q,joint a b q * ∏ i,countAt U p q i:=by
 calc
  _ = ∑ g∈Fintype.piFinset U, ∑ p, ∑ q,earned a b p g*earned a b q g:=by
   refine kB rfl fun g _ => ?_
   simp_rw [←mul_sum,←sum_mul,qpb,sq]
  _=_:=by
   rw [sum_comm]
   refine kB rfl fun p _ => ?_
   rw [sum_comm,mul_sum]
   exact kB rfl fun q _=>qpc _ _ _ _ _
def qK (f:Space F→ℝ) (i:ι) (U:Finset (F i)):=
 ∀ x,(∑ t∈U,f (x+Pi.single i t))=0
def qaF (f:Space F→ℝ) (X:Finset (Space F)):=
 ∀ x,f x≠0→ x∈X
def qU (X:Finset (Space F)) (f:Space F→ℝ) (x:Space F):=
 if x∈X then f x else 0
lemma qgo (X:Finset (Space F)) (f:Space F→ℝ):qaF (qU X f) X:=by
 intro x hx
 by_contra h
 exact hx (if_neg h)
lemma Bands.qiJ (d:Bands H I V c T n) (hX:X∈cells V)
  (ha:qK a i (V i)):qK (qU X a) i (V i):=by
 intro x
 have he:(∑ t∈V i,qU X a (x+Pi.single i t)) =
   ∑ t∈V i,if x∈X then a (x+Pi.single i t) else 0:=by
  refine kB rfl fun t ht => ?_
  simp only [qU,d.qjF ht x hX]
 rw [he,sum_ite_irrel,ha,sum_const_zero,ite_self]
lemma qK.cancel {W:Finset (F i)} (h:qK f i W) (hw:W.Nonempty)
  (k:Space F→ℝ) (hk : ∀ x, ∀ t∈W,k (x+Pi.single i t)=k x) :
  (∑ x,f x*k x)=0:=by
 have hm:(W.card:ℝ)≠0:=Nat.cast_ne_zero.mpr (card_pos.mpr hw).ne'
 apply mul_left_cancel₀ hm
 rw [←kv,←sum_const,mul_zero]
 have he (t) (ht:t∈W) :
   (∑ x,f x*k x) = ∑ x,f (x+Pi.single i t)*k x:=by
  rw [←Equiv.sum_comp (Equiv.addRight (Pi.single i t)) (fun x=>f x*k x)]
  exact kB rfl fun x _=>congrArg _ (hk _ _ ht)
 rw [kB rfl he,sum_comm]
 exact sum_eq_zero fun x _=>by rw [←sum_mul,h x,zero_mul]
lemma qK.first {W:Finset (F i)} (h:qK a i W) (hw:W.Nonempty)
  (k:Space F × Space F→ℝ)
  (hk : ∀ x y, ∀ t∈W,k (x+Pi.single i t,y)=k (x,y)) :
  (∑ q,joint a b q*k q)=0:=by
 rw [Fintype.sum_prod_type,sum_comm]
 exact sum_eq_zero fun y _=>by
  simp only [joint,kp]
  exact h.cancel hw (fun x=>b y*k (x,y)) (fun _ _ ht=>by rw [hk _ _ _ ht])
lemma qK.second {W:Finset (F i)} (h:qK b i W) (hw:W.Nonempty)
  (k:Space F × Space F→ℝ)
  (hk : ∀ x y, ∀ t∈W,k (x,y+Pi.single i t)=k (x,y)) :
  (∑ q,joint a b q*k q)=0:=by
 rw [Fintype.sum_prod_type]
 exact sum_eq_zero fun x _=>by
  simp only [joint,kK (a x),kp]
  exact h.cancel hw (fun y=>k (x,y)*a x) (fun _ _ ht=>by rw [hk _ _ _ ht])
def diagAt (p q:Space F × Space F) (i:ι):=
 (ringChar (F i):ℝ)*delta (p.1 i) (q.1 i)*delta (p.2 i) (q.2 i)
def ker (U : ∀ i,Finset (Aff1 (F i))) (J:Finset ι) (p q:Space F × Space F) (i:ι):=
 if i∈J then diagAt p q i else countAt U p q i
def rest (U : ∀ i,Finset (Aff1 (F i))) (J:Finset ι) (p:Space F × Space F)
  (i:ι) (q:Space F × Space F):=∏ j∈univ.erase i,ker U J p q j
lemma qiH {q':Space F × Space F}
  (h : ∀ j,j≠i→ q.1 j=q'.1 j∧q.2 j=q'.2 j) :
  rest U J p i q=rest U J p i q':=by
 refine prod_congr rfl fun j hj => ?_
 obtain ⟨h₁,h₂⟩:=h j (mem_erase.mp hj).1
 rw [ker,ker,diagAt,diagAt,countAt,countAt,h₁,h₂]
lemma qiI (U : ∀ i,Finset (Aff1 (F i))) (J:Finset ι)
  (p:Space F × Space F) (x y:Space F) (v:F i) :
  rest U J p i (x+Pi.single i v,y)=rest U J p i (x,y):=by
 refine qiH (fun j hj => ?_)
 exact ⟨by simp [Pi.single_eq_of_ne hj],rfl⟩
lemma qoe (U : ∀ i,Finset (Aff1 (F i))) (J:Finset ι)
  (p:Space F × Space F) (x y:Space F) (v:F i) :
  rest U J p i (x,y+Pi.single i v)=rest U J p i (x,y):=by
 refine qiH (fun j hj => ?_)
 exact ⟨rfl,by simp [Pi.single_eq_of_ne hj]⟩
lemma qlD (U : ∀ i,Finset (Aff1 (F i))) (J:Finset ι)
  (p q:Space F × Space F) (i:ι) :
  (∏ j,ker U (insert i J) p q j)=diagAt p q i*rest U J p i q:=by
 rw [←mul_prod_erase _ _ (mem_univ i),show ker U (insert i J) p q i=diagAt p q i by
  simp [ker]]
 exact congrArg _ (prod_congr rfl fun j hj=>by
  simp only [ker,mem_insert,(mem_erase.mp hj).1,false_or])
set_option maxHeartbeats 1800000 in
lemma qjR (p:Space F × Space F) (J:Finset ι) (hi:i ∉ J)
  (U : ∀ i,Finset (Aff1 (F i))) (ha:qK a i (V i)) (hb:qK b i (V i))
  (hv:Ray (V i)) (hu:U i=qam (F i))
  (h : ∀ q,joint a b q≠0→ q.1 i - p.1 i∈V i∧q.2 i - p.2 i∈V i) :
  (∑ q,joint a b q * ∏ j,ker U J p q j) =
   ∑ q,joint a b q * ∏ j,ker U (insert i J) p q j:=by
 let w:=rest U J p i
 have hw:(V i).Nonempty:=⟨0,hv.zero⟩
 have hc:=ha.first (b:=b) hw w (fun _ _ _ _=>qiI _ _ _ _ _ _)
 have hd:=ha.first (b:=b) hw (fun q=>delta (p.2 i) (q.2 i)*w q)
  (fun x y v _=>by unfold w; rw [qiI])
 have he:=hb.second (a:=a) hw (fun q=>delta (p.1 i) (q.1 i)*w q)
  (fun x y v _=>by unfold w; rw [qoe])
 nth_rw 1 [←sub_zero (∑ q,joint a b q * ∏ j,ker U (insert i J) p q j)]
 rw [←he]
 conv_rhs=>rw [←sub_zero (_ - _), ←hd, ←add_zero (_ - _), ←hc]
 rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
 refine kB rfl fun q _ => ?_
 by_cases hq:joint a b q=0
 · simp [hq]
 rw [qlD,←mul_prod_erase _ _ (mem_univ i),ker,if_neg hi,countAt,hu,
  qpN hv (h q hq).1 (h q hq).2]
 unfold w rest diagAt
 ring
def jG (H:Finset (Moves F)) (I:Finset ι) (i:ι):=
 if i∈I then qam (F i) else qbH H i
lemma Bands.qlq (d:Bands H I V c T n) :
  H⊆Fintype.piFinset (jG H I):=by
 intro g hg
 refine Fintype.mem_piFinset.mpr fun i => ?_
 by_cases hi:i∈I
 ·rw [jG,if_pos hi]
  exact kc.mpr ⟨mem_univ _,(d.on _ hi).prime _ hg⟩
 ·rw [jG,if_neg hi]
  exact kf (fun g=>g i) hg
lemma Bands.qlM (d:Bands H I V c T n) (p:Space F × Space F)
  (h:qbS c I p.1) :
  ∏ i,ker (jG H I) I p p i≤ vol V*(T^2)^kd ι:=by
 have he:vol V*(T^2)^kd ι = ∏ i,(V i).card*T^2:=by
  rw [prod_mul_distrib,prod_const,card_univ,vol,blockSet,Fintype.card_piFinset,Nat.cast_prod]
 rw [he]
 have hi (i):0≤ ker (jG H I) I p p i:=by
  by_cases h:i∈I
  · simp [ker,h,diagAt,delta]
  ·rw [ker,if_neg h,countAt,ways]
   exact ke _
 refine prod_le_prod (fun i _=>hi i) fun i _ => ?_
 by_cases h':i∈I
 ·rw [ker,if_pos h',diagAt,(d.on _ h').line.card]
  simp only [delta,if_true,mul_one]
  exact le_mul_of_one_le_right (ke _) (by nlinarith [d.large])
 ·rw [ker,if_neg h',countAt,jG,if_neg h',ways,(d.off _ h').1]
  simpa using (d.off _ h').2 _ (h i h') (p.2 i)
lemma Bands.qlO (d:Bands H I V c T n) (hX:X∈cells V) (hY:Y∈cells V)
  (hp:p.1∈X∧p.2∈Y) (hq:q.1∈X∧q.2∈Y) (he:q≠p) :
  ∏ i,ker U I p q i=0:=by
 by_contra hn
 apply he
 have hv (i):q.1 i=p.1 i∧q.2 i=p.2 i:=by
  by_cases hi:i∈I
  ·by_contra hu
   apply hn
   refine prod_eq_zero (mem_univ i) ?_
   rw [ker,if_pos hi,diagAt]
   rcases not_and_or.mp hu with hh | hh <;> simp [delta,Ne.symm hh]
  ·exact ⟨d.qgJ hX hq.1 hp.1 hi,d.qgJ hY hq.2 hp.2 hi⟩
 exact Prod.ext (funext fun i=>(hv i).1) (funext fun i=>(hv i).2)
lemma qfU (ha:qaF a X) (hb:qaF b Y) (hp:joint a b p≠0) :
  p.1∈X∧p.2∈Y:=by
 rw [joint,mul_ne_zero_iff] at hp
 exact ⟨ha _ hp.1,hb _ hp.2⟩
set_option maxHeartbeats 1800000 in
lemma Bands.qkB (d:Bands H I V c T n) (hX:X∈cells V) (hY:Y∈cells V)
  (ha:qaF a X) (hb:qaF b Y) (ca : ∀ i∈I,qK a i (V i))
  (cb : ∀ i∈I,qK b i (V i)) (hp:p.1∈X∧p.2∈Y) :
  (∑ q,joint a b q * ∏ i,countAt (jG H I) p q i) =
   joint a b p * ∏ i,ker (jG H I) I p p i:=by
 let D:=jG H I
 have h (J:Finset ι) (hj:J⊆I) :
   (∑ q,joint a b q * ∏ i,countAt D p q i) =
   ∑ q,joint a b q * ∏ i,ker D J p q i:=by
  induction J using Finset.induction_on with
  | empty=>simp only [ker,notMem_empty,if_false]
  | @insert i J hi ih =>
   obtain ⟨hi',hj⟩:=insert_subset_iff.mp hj
   refine (ih hj).trans (qjR p J hi D (ca _ hi') (cb _ hi')
     (d.on _ hi').line (if_pos hi') ?_)
   intro q hq
   obtain ⟨hx,hy⟩:=qfU ha hb hq
   exact ⟨vJ.mp (d.parallel hX hx hp.1) _,vJ.mp (d.parallel hY hy hp.2) _⟩
 rw [h I Subset.rfl]
 refine sum_eq_single_of_mem p (mem_univ _) fun q _ he => ?_
 by_cases hq:joint a b q=0
 ·exact mul_eq_zero_of_left hq _
 ·exact mul_eq_zero_of_right _ (d.qlO hX hY hp (qfU ha hb hq) he)
lemma qlA (a b:Space F→ℝ) :
  (∑ p,joint a b p^2)=sqMass a*sqMass b:=by
 rw [Fintype.sum_prod_type]
 simp_rw [joint,mul_pow,←mul_sum,←sum_mul]
 rfl
lemma Bands.qmS (d:Bands H I V c T n) (hX:X∈cells V) (hY:Y∈cells V)
  (ha:qaF a X) (hb:qaF b Y) (ca : ∀ i∈I,qK a i (V i))
  (cb : ∀ i∈I,qK b i (V i)) (hx : ∀ x∈X,qbS c I x) :
  ∑ g∈H,corr b a g^2≤ sqMass a*sqMass b*(vol V*(T^2)^kd ι):=by
 apply kj (ks d.qlq (fun _ _ _=>sq_nonneg _))
 rw [qnD,←qlA,sum_mul]
 refine kq fun p _ => ?_
 by_cases he:joint a b p=0
 · simp [he]
 obtain hp:=qfU ha hb he
 rw [d.qkB hX hY ha hb ca cb hp,←kp,←sq]
 exact ka (d.qlM p (hx _ hp.1)) (sq_nonneg _)
lemma qoU (f:Space F→ℝ) (X:Finset (Space F)) :
  sqMass (qU X f) = ∑ x∈X,f x^2:=by
 simp [sqMass,qU,ite_pow]
lemma Bands.qiT (d:Bands H I V c T n) (f:Space F→ℝ) :
  (∑ X∈cells V,sqMass (qU X f))=sqMass f:=by
 simp_rw [qoU]
 exact d.qgQ _
lemma Bands.qog (d:Bands H I V c T n) (hX:X∈cells V) (ha:qaF a X)
  (b:Space F→ℝ) (hg:g∈H) :
  corr b a g^2 = ∑ Y∈cells V,corr (qU Y b) a g^2:=by
 obtain ⟨x,hx⟩:X.Nonempty:=by
  obtain ⟨x,_,rfl⟩:=kg.mp hX
  exact ⟨x,d.own _⟩
 let Y:=cell V (g • x)
 rw [sum_eq_single_of_mem Y (kf _ (mem_univ _))]
 ·congr 1
  refine kB rfl fun u _ => ?_
  by_cases hu:a u=0
  · simp [hu]
  ·have h:g • u∈Y:=qaR.mpr (d.qhz hg hX (ha _ hu) hx)
   rw [qU,if_pos h]
 ·intro Z hZ he
  suffices hh:corr (qU Z b) a g=0 by rw [hh,zero_pow (by decide)]
  refine sum_eq_zero fun u _ => ?_
  by_cases hu:a u=0
  · simp [hu]
  ·have h:g • u ∉ Z:=fun h=>he (((d.within hZ).mp h).symm.trans
     (d.qpt hg hX (ha _ hu) hx))
   rw [qU,if_neg h,zero_mul]
lemma Bands.variance (d:Bands H I V c T n) (hX:X∈cells V)
  (ca : ∀ i∈I,qK a i (V i)) (cb : ∀ i∈I,qK b i (V i))
  (hx : ∀ x∈X,qbS c I x) :
  ∑ g∈H,corr b (qU X a) g^2 ≤
   sqMass (qU X a)*sqMass b*(vol V*(T^2)^kd ι):=by
 rw [kB rfl (fun g hg=>d.qog hX (qgo X a) b hg),sum_comm,
  ←d.qiT b,mul_sum,sum_mul]
 exact kq fun Y hY=>d.qmS hX hY (qgo _ _) (qgo _ _)
  (fun _ hi=>d.qiJ hX (ca _ hi))
  (fun _ hi=>d.qiJ hY (cb _ hi)) hx
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {H:Finset (Moves F)} {g h:Moves F} {t x y:Space F} {i:ι} {r T:ℝ} {n:ℕ}
variable {a b f:Space F→ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X:Finset (Space F)}
def jN (f:Space F→ℝ) (X:Finset (Space F)):=∑ x∈X, |f x|
def dense (a:Space F→ℝ) (V : ∀ i,Finset (F i)) (T:ℝ) (c:Space F)
  (I:Finset ι):=(cells V).filter fun X =>
 vol V/T^6≤ jN a X ∧ ∀ x∈X,qbS c I x
def sparse (a:Space F→ℝ) (V : ∀ i,Finset (F i)) (T:ℝ) (x:Space F):=
 if jN a (cell V x) < vol V/T^6 then a x else 0
def mainPay (a b:Space F→ℝ) (V : ∀ i,Finset (F i)) (T:ℝ) (c:Space F)
  (I:Finset ι) (g:Moves F):=
 ∑ X∈dense a V T c I,corr b (qU X a) g
namespace Bands
variable (d:Bands H I V c T n)
include d
lemma qky (a:Space F→ℝ) :
  (dense a V T c I).card*(vol V/T^6)≤ mass a:=by
 rw [←kv,←sum_const]
 refine kj (kq (g:=jN a) (fun _ h=>(kc.mp h).2.1)) ?_
 apply kj (ks (kh _ _) (fun _ _ _ =>
  kE fun _ _=>kH _))
 exact (d.qgQ fun x => |a x|).le
lemma qoL (a:Space F→ℝ) (x:Space F) :
  ∑ t∈blockSet V, |sparse a V T (x+t)| ≤ vol V/T^6:=by
 rw [qoD V (fun x => |sparse a V T x|)]
 by_cases h:jN a (cell V x) < vol V/T^6
 ·refine kj (kq (g:=fun y => |a y|) ?_) h.le
  exact fun y hy=>by rw [sparse,d.qcI hy,if_pos h]
 ·have hh:(∑ y∈cell V x, |sparse a V T y|)=0:=
   sum_eq_zero fun y hy=>by rw [sparse,d.qcI hy,if_neg h,abs_zero]
  rw [hh]
  exact kN d.qeB.le (by positivity)
lemma qnb (a b:Space F→ℝ) (g:Moves F) :
  mainPay a b V T c I g =
   ∑ x,if cell V x∈dense a V T c I then b (g • x)*a x else 0:=by
 rw [←d.qgQ (fun x=>if cell V x∈dense a V T c I then b (g • x)*a x else 0)]
 unfold mainPay
 have he (X) (hX:X∈cells V) :
   (∑ x∈X,if cell V x∈dense a V T c I then b (g • x)*a x else 0) =
   if X∈dense a V T c I then corr b (qU X a) g else 0:=by
  rw [show corr b (qU X a) g = ∑ x∈X,b (g • x)*a x by
   simp [corr,qU,mul_ite]]
  calc
   _ = ∑ x∈X,if X∈dense a V T c I then b (g • x)*a x else 0:=
     kB rfl fun x hx=>by rw [(d.within hX).mp hx]
   _=_:=by rw [sum_ite_irrel,sum_const_zero]
 rw [kB rfl he,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show dense a V T c I⊆cells V from kh _ _)]
lemma qnc (ha:Thin a r T) (hb:Thin b r T) (g:Moves F) :
  corr b a g≤ mainPay a b V T c I g+absCorr b (sparse a V T) g+r/T^6:=by
 refine kj ?_ (ko le_rfl (ha.omit g b hb.bound c))
 rw [d.qnb,corr,absCorr,corr,sum_filter,←sum_add_distrib,←sum_add_distrib]
 refine kq fun x _ => ?_
 by_cases hx:cell V x∈dense a V T c I
 ·rw [if_pos hx]
  apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
  split <;> positivity
 rw [if_neg hx,zero_add]
 have he:b (g • x)*a x ≤ |b (g • x)| * |a x|:=(le_abs_self _).trans (abs_mul _ _).le
 by_cases h:vr x c
 ·have h':jN a (cell V x) < vol V/T^6:=by
   by_contra! h'
   have hm:cell V x∈cells V:=kf _ (mem_univ _)
   exact hx (kc.mpr ⟨hm,h',fun y hy=>d.good hm (d.own x) hy (fun i _=>h i)⟩)
  rw [sparse,if_pos h',if_neg (not_not.mpr h),add_zero]
  exact he
 ·rw [if_pos h]
  exact he.trans (le_add_of_nonneg_left (by positivity))
end Bands
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g z:Moves F} {t:Space F} {i:ι} {r T K:ℝ} {n:ℕ}
variable {a b:Space F→ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X:Finset (Space F)}
structure Guard (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ)
  (I:Finset ι) (V : ∀ i,Finset (F i)) (c:Space F) (a b:Space F→ℝ) (r:ℝ)
  : Prop where
 w:qR H B z K T n
 d:Bands H I V c T n
 ha:Thin a r T
 hb:Thin b r T
 ca : ∀ i∈I,qK a i (V i)
 cb : ∀ i∈I,qK b i (V i)
 sa:sqMass a≤ r*T
 sb:sqMass b≤ r*T
 work : ∀ g∈B,r/T≤ corr b a (z⁻¹*g)
namespace Guard
variable (u:Guard H B z K T n I V c a b r)
include u
lemma qoM :
  ∑ g∈B,absCorr b (sparse a V T) (z⁻¹*g)≤ B.card*(r/T^4):=by
 have hv:=u.d.qeB
 have hr:=u.ha.pos
 have ht:=u.ha.positive
 let p:=fun g=>absCorr b (sparse a V T) (z⁻¹*g)
 have hh (g) :
   ∑ t∈blockSet V,p (g*(trans t)⁻¹)≤ vol V/T^6*(r*T):=by
  unfold p
  simp_rw [←kp z⁻¹ g]
  exact (qiU b _ _ (u.d.qoL a)).trans
   (ka u.hb.total (by positivity))
 have hm:=u.w.average (Bands.qnC _ ι) (fun _=>u.d.qjM)
  p (fun _=>qhy _ _ _) (by positivity) hh
 apply kt _ hv
 refine hm.trans (le_of_eq ?_)
 field_simp
lemma qlW :
  B.card*(r/T^2) ≤ ∑ g∈B,mainPay a b V T c I (z⁻¹*g):=by
 have hh : ∀ g∈B,r/T≤ mainPay a b V T c I (z⁻¹*g) +
   absCorr b (sparse a V T) (z⁻¹*g)+r/T^6:=fun g hg =>
  (u.work g hg).trans (u.d.qnc u.ha u.hb _)
 have hc:=kq hh
 rw [sum_add_distrib,sum_add_distrib,sum_const,kv,sum_const,kv] at hc
 have ht:=u.ha.positive
 have hr:=u.ha.pos
 have hl:=u.ha.large
 have h':r/T^2+r/T^4+r/T^6≤ r/T:=by
  field_simp
  have hp:1≤ T^4:=kF (by linarith)
  have hq:T^2≤ T^4:=pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [kb hl (show 0≤ T^4 by positivity)]
 linarith only [hc,u.qoM,ka h' (ke B.card)]
lemma second :
  (∑ g∈B, ∑ X∈dense a V T c I,corr b (qU X a) (z⁻¹*g)^2) ≤
   (r*T)*(r*T)*(vol V*(T^2)^kd ι):=by
 have hv:=u.d.qeB
 have ht:=u.ha.positive
 have hr:=u.ha.pos
 have he (X) (hX:X∈dense a V T c I) :
   ∑ g∈B,corr b (qU X a) (z⁻¹*g)^2 ≤
   sqMass (qU X a)*sqMass b*(vol V*(T^2)^kd ι):=by
  obtain ⟨hX,_,hx⟩:=kc.mp hX
  refine kj ?_ (u.d.variance hX u.ca u.cb hx)
  exact qbu _ (fun g hg=>u.w.c.sub _ hg) (mul_right_injective z⁻¹).injOn
   (fun g=>corr b (qU X a) g^2) (fun _=>sq_nonneg _)
 rw [sum_comm]
 refine (kq he).trans ?_
 rw [←sum_mul,←sum_mul]
 apply kb _ (by positivity)
 refine kJ ?_ u.sb (qcs b) (by positivity)
 exact (ks (show dense a V T c I⊆cells V from kh _ _)
  (fun _ _ _=>qcs _)).trans ((u.d.qiT _).le.trans u.sa)
end Guard
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {h z:Moves F} {i:ι} {r T K:ℝ} {n:ℕ}
variable {D:Finset (Space F)} {a b:Space F→ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F}
namespace Guard
variable (u:Guard H B z K T n I V c a b r)
include u
set_option maxHeartbeats 1800000 in
lemma bound (hp:0 < (B.card:ℝ)):(B.card:ℝ)≤ r*T^(13+2*kd ι):=by
 have hv:=u.d.qeB
 have ht:=u.ha.positive
 have hr:=u.ha.pos
 let D:=dense a V T c I
 let p:=fun v:Moves F × Finset (Space F)=>corr b (qU v.2 a) (z⁻¹*v.1)
 let Q:=(r*T)*(r*T)*(vol V*(T^2)^kd ι)
 have hd:(D.card:ℝ)≤ r*T^7/vol V:=by
  rw [kM hv]
  have h:=(u.d.qky a).trans u.ha.total
  rw [←mul_div_assoc,kL (by positivity)] at h
  exact h.trans (by rw [pow_succ' T 6,kp])
 have hc:=sum_mul_sq_le_sq_mul_sq (B ×ˢ D) (fun _=>(1:ℝ)) p
 simp only [one_mul,one_pow,sum_const,kv,mul_one,card_product,Nat.cast_mul,
  sum_product] at hc
 have hu:(B.card*(r/T^2))^2≤ B.card*(r*T^7/vol V)*Q:=by
  refine kj (kr (by positivity) u.qlW 2) ?_
  refine hc.trans ?_
  exact kJ (ka hd hp.le) u.second
   (kE fun _ _=>kE fun _ _=>sq_nonneg _) (by positivity)
 apply kt _ (show 0 < (B.card:ℝ)*(r/T^2)^2 by positivity)
 rw [show (B.card:ℝ)*(r/T^2)^2*B.card=(B.card*(r/T^2))^2 by ring]
 refine hu.trans (le_of_eq ?_)
 unfold Q
 rw [pow_add,pow_mul]
 field_simp
end Guard
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H:Finset (Moves F)} {g h z:Moves F} {s t x y:Space F} {i j:ι} {r T K M:ℝ} {n:ℕ}
variable {a b f:Space F→ℝ} {W Z:ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F} {X:Finset (Space F)}
variable {P A C:ℝ} {D₀:Finset (F i)} {R:Finset (Finset (F i))}
inductive Test (r P:ℝ) (X:Finset (Space F)):ℝ→ Prop
 | any:Test r P X r
 | one (h : ∀ x∈X, ∀ y∈X,x=y):Test r P X 1
 | fix (i:ι) (h : ∀ x∈X, ∀ y∈X,x i=y i):Test r P X (r/P)
 | rest (i:ι) (h : ∀ x∈X, ∀ y∈X, ∀ j,i≠j→ x j=y j) :
   Test r P X (ringChar (F i))
def Caps (a:Space F→ℝ) (r P A:ℝ):=
 ∀ X M,Test r P X M→ jN a X≤ M*A
def pull (g:Moves F) (a:Space F→ℝ) (x:Space F):=a (g • x)
lemma Test.move (h:Test r P X M) (g:Moves F):Test r P (X.image (g • ·)) M:=by
 cases h with
 | any=>exact .any
 | one h =>
  apply Test.one
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩:=kg.mp hx
  obtain ⟨b,hb,rfl⟩:=kg.mp hy
  rw [h _ ha _ hb]
 | fix i h =>
  apply Test.fix
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩:=kg.mp hx
  obtain ⟨b,hb,rfl⟩:=kg.mp hy
  rw [jF,jF,h _ ha _ hb]
 | rest i h =>
  apply Test.rest
  intro x hx y hy j hj
  obtain ⟨a,ha,rfl⟩:=kg.mp hx
  obtain ⟨b,hb,rfl⟩:=kg.mp hy
  rw [jF,jF,h _ ha _ hb j hj]
lemma Test.nn (h:Test r P X M) (hr:0 < r) (hp:0 < P):0≤ M:=by
 cases h <;> positivity
lemma Caps.up (h:Caps a r P A) (hr:0 < r) (hp:0 < P) (ha:A≤ C):Caps a r P C:=
 fun _ _ ht=>(h _ _ ht).trans (ka ha (ht.nn hr hp))
lemma Caps.move (h:Caps a r P A) (g:Moves F):Caps (pull g a) r P A:=by
 intro X M ht
 have he:=h _ _ (ht.move g)
 unfold jN at he
 rw [sum_image (show Function.Injective (fun x:Space F=>g • x) from (MulAction.toPerm g).injective).injOn] at he
 exact he
lemma Caps.total (h:Caps a r P A):mass a≤ r*A:=h univ r .any
lemma Caps.bound (h:Caps a r P A) (x:Space F) : |a x| ≤ A:=by
 simpa [jN] using h {x} 1 (.one (by simp))
lemma Caps.slice (h:Caps a r P A) (i:ι):qak a i (ringChar (F i)*A):=by
 intro x
 let e:=fun y:F i=>x+Pi.single i y
 have hi:Function.Injective e:=(add_right_injective x).comp (Pi.single_injective i)
 have he:=h (univ.image e) _ (.rest i (by
  intro a ha b hb j hj
  obtain ⟨u,_,rfl⟩:=kg.mp ha
  obtain ⟨v,_,rfl⟩:=kg.mp hb
  simp [e,Pi.single_eq_of_ne hj.symm]))
 unfold jN at he
 rw [sum_image hi.injOn] at he
 exact he
lemma qik (a:Space F→ℝ) (h : ∀ x, |a x| ≤ M):sqMass a≤ mass a*M:=by
 unfold mass
 rw [sum_mul]
 refine kq fun x _ => ?_
 rw [←sq_abs,sq]
 exact ka (h _) (kH _)
lemma Caps.energy (h:Caps a r P A) (ha:0≤ A):sqMass a≤ r*A^2:=by
 rw [sq,←kp]
 exact (qik _ h.bound).trans (kb h.total ha)
lemma Caps.thin (h:Caps a r P A) (hr:0 < r) (ht:10≤ T)
  (hd:(kd ι:ℝ)≤ T) (hp:T^9≤ P) (ha:A≤ T) :
  Thin a r T:=by
 have ht':0 < T:=by linarith
 have hh:=h.up hr (lt_of_lt_of_le (by positivity) hp) ha
 refine ⟨ht,hd,hr,hh.total,hh.bound,fun i c => ?_⟩
 refine kj (hh _ _ (.fix i (fun _ hx _ hy =>
  (kc.mp hx).2.trans (kc.mp hy).2.symm))) ?_
 calc
  _≤ r/T^9*T:=kb (div_le_div_of_nonneg_left hr.le
   (by positivity) hp) ht'.le
  _=_:=by field_simp
def mean (i:ι) (V:Finset (F i)) (f:Space F→ℝ) (x:Space F):=
 (∑ t∈V,f (x+Pi.single i t))/V.card
def cut (i:ι) (R:Finset (Finset (F i))) (a:Space F→ℝ) (x:Space F):=
 a x - ∑ U∈R,mean i U a x
lemma Ray.pos (h:Ray D₀):0 < (D₀.card:ℝ):=
 kw.mpr (card_pos.mpr ⟨0,h.zero⟩)
lemma qim (i:ι) (D₀:Finset (F i)) (f:Space F→ℝ) (x:Space F) :
  |mean i D₀ f x| ≤ mean i D₀ (fun x => |f x|) x:=by
 simp only [mean,abs_div,Nat.abs_cast]
 exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (ke _)
lemma Caps.average (h:Caps a r P A) (h₀:Ray D₀):Caps (mean i D₀ a) r P A:=by
 intro X M ht
 unfold jN
 refine (kq (fun x _=>qim _ _ _ x)).trans ?_
 unfold qf.mean
 rw [←sum_div,sum_comm,kL h₀.pos,kK (M*A),←kv,←sum_const]
 refine kq fun t _ => ?_
 have hh:=(h.move (trans (Pi.single i t))) _ _ ht
 simpa only [jN,pull,qja] using hh
lemma Caps.cut (h:Caps a r P A) (hR : ∀ U∈R,Ray U) :
  Caps (cut i R a) r P (A*(1+R.card)):=by
 intro X M ht
 have h₁ (x:Space F) :
   |qf.cut i R a x| ≤ |a x| + ∑ U∈R, |mean i U a x|:=
  (abs_sub _ _).trans (ko le_rfl (abs_sum_le_sum_abs _ _))
 unfold jN
 refine (kq fun x _=>h₁ x).trans ?_
 rw [sum_add_distrib,sum_comm (s:=X) (t:=R)]
 have he:(∑ U∈R, ∑ x∈X, |mean i U a x|)≤ R.card*(M*A):=by
  rw [←kv,←sum_const]
  exact kq fun U hU=>h.average (hR _ hU) _ _ ht
 exact (ko (h _ _ ht) he).trans (by apply le_of_eq; ring)
lemma qio (U:Finset (F i)) (W:Finset (F j)) (a:Space F→ℝ) :
  mean i U (mean j W a)=mean j W (mean i U a):=by
 ext x
 simp only [mean,←sum_div]
 rw [div_right_comm,sum_comm]
 simp only [add_right_comm]
lemma qde (U:Finset (F i)) (Q:Finset (Finset (F j))) (a:Space F→ℝ) :
  mean i U (cut j Q a)=cut j Q (mean i U a):=by
 ext x
 unfold cut
 simp_rw [←qio U]
 simp only [mean,sum_sub_distrib,sub_div]
 rw [sum_comm (s:=U) (t:=Q),sum_div Q]
lemma qmc (hv:Ray D₀) {v:F i} (h:v∈D₀) (a:Space F→ℝ) (x:Space F) :
  mean i D₀ a (x+Pi.single i v)=mean i D₀ a x:=by
 have hh:D₀.image (fun z=>v+z)=D₀:=by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
   (by rw [card_image_of_injOn (add_right_injective _).injOn])
  intro z hz
  simpa using hv.sub h (hv.sub hv.zero hz)
 unfold mean
 congr 1
 conv_rhs=>rw [←hh,sum_image (add_right_injective v).injOn]
 simp only [Pi.single_add,add_assoc]
lemma qgf (hv:Ray D₀) (a:Space F→ℝ) :
  mean i D₀ (mean i D₀ a)=mean i D₀ a:=by
 ext x
 rw [mean,kB rfl (fun _ h=>qmc hv h a x),sum_const,kv,
  mul_div_cancel_left₀ _ hv.pos.ne']
lemma qeW (hv:Ray D₀):qK a i D₀ ↔ mean i D₀ a=0:=by
 simp only [qK,funext_iff,mean,Pi.zero_apply,div_eq_zero_iff,hv.pos.ne',or_false]
def dot (a b:Space F→ℝ):=∑ x,a x*b x
lemma qhU (a:Space F→ℝ):dot a a=sqMass a:=by simp [dot,sqMass,sq]
lemma qkG (a b:Space F→ℝ):dot a b=dot b a:=
 kB rfl fun _ _=>kK _ _
lemma qin (hv:Ray D₀) (a b:Space F→ℝ) :
  dot (mean i D₀ a) b=dot a (mean i D₀ b):=by
 have hn:D₀.image Neg.neg=D₀:=by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
   (by rw [card_image_of_injOn neg_injective.injOn])
  exact fun x hx=>by simpa using hv.sub hv.zero hx
 unfold dot mean
 simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,←sum_div]
 rw [sum_comm,sum_comm (s:=(univ:Finset (Space F))) (t:=D₀)]
 congr 1
 conv_rhs=>rw [←hn,sum_image neg_injective.injOn]
 refine kB rfl fun t _ => ?_
 apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
 intro x
 simp [Pi.single_neg]
lemma qip (hv:Ray D₀) (a:Space F→ℝ) :
  dot a (mean i D₀ a)=sqMass (mean i D₀ a):=by
 rw [←qhU,qin hv,qgf hv]
lemma qiF (a b:Space F→ℝ) :
  sqMass (fun x=>a x-b x)=sqMass a - 2*dot a b+sqMass b:=by
 unfold sqMass dot
 rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
 exact kB rfl fun _ _=>by ring
lemma qkL (hv:Ray D₀) (a:Space F→ℝ) :
  sqMass (cut i {D₀} a)=sqMass a - sqMass (mean i D₀ a):=by
 have he:cut i {D₀} a=fun x=>a x - mean i D₀ a x:=by ext; simp [cut]
 rw [he,qiF,qip hv]
 ring
lemma qhW (hv:Ray D₀) (a:Space F→ℝ):sqMass (cut i {D₀} a)≤ sqMass a:=by
 rw [qkL hv]
 exact sub_le_self _ (qcs _)
lemma qkH (hv:Ray D₀) (a:Space F→ℝ):qK (cut i {D₀} a) i D₀:=by
 rw [qeW hv,qde]
 ext x
 simp [cut,qgf hv]
lemma qK.qku {Q:Finset (Finset (F j))} (hv:Ray D₀)
  (h:qK a i D₀):qK (cut j Q a) i D₀:=by
 rw [qeW hv,qde,(qeW hv).mp h]
 ext
 simp [cut,mean]
lemma qiS (g:Moves F) (f:Space F→ℝ):sqMass (pull g f)=sqMass f:=
 qem g (fun x=>f x^2)
lemma qkF (a b:Space F→ℝ) (h : ∀ x, |b x| ≤ M):dot a b≤ mass a*M:=by
 unfold mass
 rw [sum_mul]
 refine kq fun x _=>(le_abs_self _).trans ?_
 rw [abs_mul]
 exact ka (h _) (kH _)
lemma qpi (g:Moves F) (x:Space F) (i:ι) (t:F i) :
  g • (x+Pi.single i t)=g • x+Pi.single i ((g i).slope*t):=by
 ext j
 by_cases hj:j=i
 ·subst j
  rw [jF,Pi.add_apply,Pi.single_eq_same,Pi.add_apply,jF,Pi.single_eq_same,
   Aff1.vO,Aff1.vO]
  ring
 · rw [jF,Pi.add_apply,Pi.single_eq_of_ne hj,Pi.add_apply,Pi.single_eq_of_ne hj,
   jF,add_zero,add_zero]
lemma Ray.tilt (hv:Ray D₀) (g:Moves F) :
  Ray (D₀.image fun t=>(g i).slope*t):=by
 obtain ⟨v,hv,rfl⟩:=hv
 refine ⟨_,mul_ne_zero (g i).qax hv,?_⟩
 unfold line
 rw [image_image]
 exact image_congr (fun _ _=>by simp [mul_left_comm])
lemma qmd (D₀:Finset (F i)) (g:Moves F) (a:Space F→ℝ) :
  mean i D₀ (pull g a) =
   pull g (mean i (D₀.image fun t=>(g i).slope*t) a):=by
 have hh:=(mul_right_injective₀ (g i).qax).injOn (s:=↑D₀)
 ext x
 simp only [pull,mean,card_image_of_injOn hh,sum_image hh,qpi]
def qal (f:Space F→ℝ) (i:ι) (D₀:Finset (F i)) (r Z:ℝ):Prop:=
 sqMass (mean i D₀ f)≤ r/Z^8
def Quiet (f:Space F→ℝ) (r Z:ℝ):Prop:=
 ∀ i U,Ray U→ qal f i U r Z
lemma Quiet.pullback (h:Quiet a r Z) (g:Moves F):Quiet (pull g a) r Z:=by
 intro i U hU
 unfold qal
 rw [qmd,qiS]
 exact h _ _ (hU.tilt g)
lemma qal.further {U:Finset (F j)} (h:qal a i D₀ r Z) (hu:Ray U) :
  qal (cut j {U} a) i D₀ r Z:=by
 unfold qal
 rw [qde]
 exact (qhW hu _).trans h
lemma qlS (ha:sqMass a≤ r*Z) (hb:sqMass b≤ r/Z^8)
  (hr:0 < r) (hz:10≤ Z) (g:Moves F):corr b a g≤ r/Z^3:=by
 have hz':0 < Z:=by linarith
 have hh:corr b a g^2≤(r/Z^3)^2:=by
  refine (qhM _ _ _).trans ((kJ hb ha (qcs _) (by positivity)).trans ?_)
  calc
   _≤ r/Z^8*(r*Z^2):=by gcongr; nlinarith
   _=_:=by field_simp
 nlinarith [show 0 < r/Z^3 by positivity]
set_option maxHeartbeats 1800000 in
lemma qhH (I:Finset ι) (hv : ∀ i∈I,Ray (V i))
  (hc:Caps f r P A) (hr:0 < r) (hz:10≤ Z)
  (he:sqMass f≤ r*Z) (hq : ∀ i∈I,qal f i (V i) r Z) :
  ∃ a:Space F→ℝ,Caps a r P (A*2^I.card)∧sqMass a≤ r*Z ∧
   (∀ i∈I,qK a i (V i)) ∧
   (∀ b:Space F→ℝ,sqMass b≤ r*Z → ∀ g:Moves F,
     corr f b g≤ corr a b g+I.card*(r/Z^3)) ∧
   (∀ j U,Ray U→ qal f j U r Z→ qal a j U r Z):=by
 induction I using Finset.induction_on with
 | empty =>
  exact ⟨f,by simpa using hc,he,by simp,by simp,fun _ _ _=>id⟩
 | @insert i I hi ih =>
  obtain ⟨hv',hv⟩:=(forall_mem_insert _ _ _).mp hv
  obtain ⟨hq',hq⟩:=(forall_mem_insert _ _ _).mp hq
  obtain ⟨a,ha,he',h₁,h₂,h₃⟩:=ih hv hq
  let d:=cut i {V i} a
  refine ⟨d,?_,(qhW hv' _).trans he',?_,?_,
   fun j U hu h=>(h₃ j U hu h).further hv'⟩
  ·have hh:=ha.cut (R:={V i}) (by simpa using hv')
   rw [card_insert_of_notMem hi,pow_succ,←kp]
   simpa only [card_singleton,Nat.cast_one,one_add_one_eq_two] using hh
  ·exact (forall_mem_insert _ _ _).mpr ⟨qkH hv' _,fun j hj =>
     qK.qku (hv _ hj) (h₁ _ hj)⟩
  ·intro b hb g
   have hh:=qlS hb (h₃ i (V i) hv' hq') hr hz g
   have hd:corr d b g=corr a b g - corr (mean i (V i) a) b g:=by
     simp only [d,corr,cut,sum_singleton,sub_mul,sum_sub_distrib]
   rw [hd,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
   linarith [h₂ b hb g]
lemma qkq (f:Space F→ℝ) (z g:Moves F) :
  corr (pull z f) f (z⁻¹*g)=corr f f g:=by
 simp only [corr,pull,←mul_smul,mul_inv_cancel_left]
structure qeH (f:Space F→ℝ) (r P A Z:ℝ):Prop where
 pos:0 < r
 floor:10≤ Z
 dim:(kd ι:ℝ)≤ Z
 cap:Caps f r P A
 energy:sqMass f≤ r*Z
set_option maxHeartbeats 1800000 in
lemma qeH.guard (u:qeH f r P A Z)
  (w:qR H B z K T n) (d:Bands H I V c T n) (hb:B⊆rich (Moves F) f r Z)
  (hq:I.Nonempty→ Quiet f r Z)
  (ha:0≤ A) (hA:A*2^kd ι≤ T) (ht:Z^2≤ T) (hp:T^9≤ P) :
  ∃ a b,Guard H B z K T n I V c a b r:=by
 have hv (i) (hi:i∈I):=(d.on i hi).line
 obtain ⟨a,ca,ea,ha',ma,_⟩:=qhH I hv u.cap u.pos u.floor u.energy
  (fun i hi=>hq ⟨i,hi⟩ _ _ (hv _ hi))
 have he:sqMass (pull z f)≤ r*Z:=by rw [qiS]; exact u.energy
 obtain ⟨b,cb,eb,hb',mb,_⟩:=qhH I hv (u.cap.move z) u.pos u.floor he
  (fun i hi=>(hq ⟨i,hi⟩).pullback z _ _ (hv _ hi))
 have ht':Z≤ T:=by nlinarith [u.floor]
 have hd:=u.dim.trans ht'
 have h₁:A*2^I.card≤ T:=kj (ka (pow_le_pow_right₀ (by norm_num) (card_le_univ I)) ha) hA
 have hr:=u.pos
 have h₂:=ka ht' hr.le
 refine ⟨a,b,w,d,ca.thin hr w.scale hd hp h₁,cb.thin hr w.scale hd hp h₁,
  ha',hb',ea.trans h₂,eb.trans h₂,?_⟩
 intro g hg
 have h₃:=mb f u.energy (z⁻¹*g)
 rw [qkq] at h₃
 have h₄:=ma b eb (z⁻¹*g)⁻¹
 rw [qea,qea] at h₄
 have h₅:=jI.mp (hb hg)
 have hz:=u.floor
 have hz':0 < Z:=by linarith
 have hi:(I.card:ℝ)≤ Z:=(ki.mpr (card_le_univ _)).trans u.dim
 have h₆:r/T+2*(I.card*(r/Z^3))≤ r/Z:=by
  calc
   _≤ r/Z^2+2*(Z*(r/Z^3)):=by gcongr
   _≤_:=by field_simp; linarith
 linarith only [h₃,h₄,h₅,h₆]
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {G X:Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {B S H:Finset G} {g h:G} {f b:X→ℝ} {r K L Z:ℝ} {n:ℕ}
variable [Fintype G]
lemma jT.qlr (U:Subgroup G) {H B:Finset U} {x:U}
  (c:jT H B x K) :
  jT (H.image U.subtype) (B.image U.subtype) x.val K:=by
 refine ⟨kg.mpr ⟨_,c.unit,rfl⟩,?_,?_,?_⟩
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=kg.mp hg
  exact kg.mpr ⟨_,c.symm _ hu,rfl⟩
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=kg.mp hg
  exact kg.mpr ⟨_,c.sub _ hu,rfl⟩
 ·intro n
  rw [←image_pow,card_image_of_injOn U.subtype_injective.injOn,
   card_image_of_injOn U.subtype_injective.injOn]
  exact c.size n
set_option maxHeartbeats 1800000 in
lemma qoY (U:Subgroup G) (hU : ∀ g∈S,g∈U)
  (hr:0 < r) (hk:10≤ K) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hs : ∀ g∈S,r/K≤ corr b f g) (hs':r≤(S.card:ℝ)) (hz:Z≤ L)
  (hu:((rich G f r Z).card:ℝ)≤ r^2*L^10) (n:ℕ)
  (hK:K^(6^(n+1))≤ Z) (hm:r*L^11 < L^n) :
  ∃ B⊆rich G f r Z,(S.card:ℝ)/L^69≤ B.card ∧
   ∃ H x,jT H B x (L^96) ∧ ∀ g∈H,g∈U:=by
 let D:=(univ:Finset U).filter (fun u=>u.val∈S)
 have hd:D.card=S.card:=by
  refine card_bij (fun u _=>u.val) (fun _ h=>(kc.mp h).2)
   (fun _ _ _ _ h=>Subtype.ext h) ?_
  intro g hg
  exact ⟨⟨g,hU _ hg⟩,kc.mpr ⟨mem_univ _,hg⟩,rfl⟩
 have he : ∀ g∈D,r/K≤ corr b f g:=fun _ h=>hs _ (kc.mp h).2
 have hu':((rich U f r Z).card:ℝ)≤ r^2*L^10:=by
  refine kj (ki.mpr (card_le_card_of_injOn U.subtype ?_
   U.subtype_injective.injOn)) hu
  exact fun _ h=>jI.mpr ((jI (G:=U)).mp h)
 obtain ⟨B,hB,hb,H,x,c⟩:=qkp hr hk hf hb he (by rwa [hd]) hz hu' n hK hm
 refine ⟨B.image U.subtype,?_,?_,H.image U.subtype,x.val,c.qlr U,?_⟩
 ·intro g hg
  obtain ⟨u,hh,rfl⟩:=kg.mp hg
  exact jI.mpr ((jI (G:=U)).mp (hB hh))
 · rwa [card_image_of_injOn U.subtype_injective.injOn,←hd]
 ·intro g hg
  obtain ⟨u,_,rfl⟩:=kg.mp hg
  exact u.property
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H S:Finset (Moves F)} {g h z:Moves F} {i:ι} {r T L K:ℝ} {m n k:ℕ}
variable {a b f:Space F→ℝ} {Z:ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F}
variable {P A:ℝ}
variable {l:ℕ}
structure Costs (m n l:ℕ) (P T L Z K A r:ℝ):Prop where
 base:10≤ K
 dim:(m:ℝ)≤ Z
 pos:0 < r
 nonneg:0≤ A
 iter:K^(6^(l+1))≤ Z
 small:Z≤ L
 middle:A≤ L
 main:L^2≤ T
 lift:A*2^m≤ T
 thin:T^9≤ P
 step:r*L^11 < L^l
 budget:(L^96)^(total n m+1)≤ T
 limit:r^2*L^10≤ T^n
variable (u:Costs (kd ι) n l P T L Z K A r)
lemma Costs.kz (u:Costs m n l P T L Z K A r):K≤ Z:=
 kj (le_self_pow₀ (by linarith [u.base]) (by positivity)) u.iter
lemma Costs.qdK (u:Costs m n l P T L Z K A r):10≤ Z:=u.base.trans u.kz
lemma Costs.big (u:Costs m n l P T L Z K A r):10≤ L:=u.qdK.trans u.small
lemma Costs.lt (u:Costs m n l P T L Z K A r):L≤ T:=
 kj (le_self_pow₀ (by linarith [u.big]) (by decide)) u.main
lemma Costs.zt (u:Costs m n l P T L Z K A r):Z^2≤ T:=
 (kr (by linarith [u.qdK]) u.small _).trans u.main
lemma Costs.top (u:Costs m n l P T L Z K A r):10≤ T:=u.big.trans u.lt
include u
set_option maxHeartbeats 1800000 in
lemma Costs.extract (U:Subgroup (Moves F)) (hU : ∀ g∈S,g∈U)
  (hc:Caps f r P A) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hS : ∀ g∈S,r/K≤ corr b f g) (hS':r≤(S.card:ℝ)) :
  ∃ B H z,(S.card:ℝ)/L^69≤ B.card∧B⊆rich (Moves F) f r Z ∧
   jM H B z (L^96) T n f r ∧ ∀ g∈H,g∈U:=by
 have hl:1≤ L:=by linarith [u.big]
 have hl':0 < L:=by linarith
 have hr:=u.pos
 have ht:L^9≤ P:=(kr hl'.le u.lt _).trans u.thin
 have hh:=hc.thin hr u.big (u.dim.trans u.small) ht u.middle
 have hz:0 < Z:=by linarith [u.qdK]
 have hu:=hh.qoh u.small hz
 obtain ⟨B,hB,hs,H,z,c,hH⟩:=qoY U hU hr u.base hf hb hS hS'
  u.small hu l u.iter u.step
 have he:(B.card:ℝ)≤ T^n:=(ki.mpr (kk hB)).trans (hu.trans u.limit)
 have hp:0 < (B.card:ℝ):=lt_of_lt_of_le (div_pos (hr.trans_le hS') (by positivity)) hs
 refine ⟨B,H,z,hs,hB,⟨⟨c,u.top,he,?_⟩,?_,hr,hp,?_⟩,hH⟩
 ·intro k hk
  exact (c.size k).trans (ka
   ((pow_le_pow_right₀ (kF hl) (Nat.add_le_add_right hk _)).trans u.budget) hp.le)
 ·exact fun _ hg=>jI.mpr ((div_le_div_of_nonneg_left hr.le hz
   (u.small.trans u.lt)).trans (jI.mp (hB hg)))
 ·exact hh.total.trans (ka u.lt hr.le)
lemma Costs.count (U:Subgroup (Moves F)) (hU : ∀ g∈S,g∈U)
  (hc:Caps f r P A) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hS : ∀ g∈S,r/K≤ corr b f g)
  (hd : ∀ H B z,jM H B z (L^96) T n f r→(∀ g∈H,g∈U) →
   ∃ I V c,Bands H I V c T n∧(I.Nonempty→ Quiet f r Z)) :
  (S.card:ℝ)≤ r*T^(82+2*kd ι):=by
 have hl:0 < L:=by linarith [u.big]
 have ht:1≤ T:=by linarith [u.top]
 have hr:=u.pos
 by_cases hS':r≤(S.card:ℝ)
 ·obtain ⟨B,H,z,hs,hB,w,hH⟩:=u.extract U hU hc hf hb hS hS'
  obtain ⟨I,V,c,d,hq⟩:=hd H B z w hH
  have h:qeH f r P A Z:=
   ⟨hr,u.qdK,u.dim,hc,hf.trans (ka u.kz hr.le)⟩
  obtain ⟨a,b,v⟩:=h.guard w.toqR d hB hq u.nonneg u.lift u.zt u.thin
  have hh:=(kL (by positivity)).mp (hs.trans (v.bound w.many))
  apply hh.trans
  calc
   _≤ r*T^(13+2*kd ι)*T^69:=by gcongr; exact u.lt
   _=_:=by rw [kp,←pow_add,show 13+2*kd ι+69 =
       82+2*kd ι by omega]
 ·exact (le_of_not_ge hS').trans (le_mul_of_one_le_right hr.le (kF ht))
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {B H S:Finset (Moves F)} {g h z:Moves F} {i:ι} {r T L K:ℝ} {n:ℕ}
variable {b f:Space F→ℝ} {Z:ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F}
variable {P A:ℝ}
variable {l:ℕ}
lemma Costs.qnH (u:Costs (kd ι) n l P T L Z K A r)
  (hc:Caps f r P A) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hS : ∀ g∈S,r/K≤ corr b f g)
  (hp : ∀ i,T^4 < (ringChar (F i):ℝ))
  (hd:Function.Injective (fun i=>ringChar (F i)))
  (hq:Quiet f r Z):(S.card:ℝ)≤ r*T^(82+2*kd ι):=by
 refine u.count ⊤ (fun _ _=>Subgroup.mem_top _) hc hf hb hS ?_
 intro H B z w _
 have ht:0 < T:=by linarith [u.top]
 have ha:=u.middle.trans u.lt
 have h':=hc.up u.pos (lt_of_lt_of_le (by positivity) u.thin) ha
 have h (i) (hi:jy H T i) : ∃ V,qcx H n i V:=by
  refine w.qhS hi (w.toqR.distinct hd) (by positivity) (h'.slice i) ?_
  have hv:=(hp i)
  have hv':0 < (ringChar (F i):ℝ):=lt_trans (by positivity) hv
  linarith only [mul_lt_mul_of_pos_right hv hv']
 obtain ⟨I,V,c,d⟩:=w.frame h
 exact ⟨I,V,c,d,fun _=>hq⟩
lemma Costs.qpx {E:Type*} [Field E] [Fintype E] [DecidableEq E]
  {f b:Space (Twin E)→ℝ} {S:Finset (Moves (Twin E))}
  (u:Costs 2 n l P T L Z K A r)
  (hc:Caps f r P A) (hf:sqMass f≤ r*K) (hb:sqMass b≤ r*K)
  (hS : ∀ g∈S,r/K≤ corr b f g) (hU : ∀ g∈S,jb g)
  (hp:T^4 < (ringChar E:ℝ)) (hr:T^3*(r*T) < (ringChar E:ℝ)^2)
  (hs : ∀ i,qak f i T):(S.card:ℝ)≤ r*T^86:=by
 have u':Costs (kd Bool) n l P T L Z K A r:=by simpa
 change (S.card:ℝ)≤ r*T^(82+2*kd Bool)
 refine u'.count (vN E) hU hc hf hb hS ?_
 intro H B z w h
 have he:=w.qnV h hr hp hs
 choose c hc using fun i=>qid (he i) w.scale
 exact ⟨∅,fun _ => {0},c,⟨w.scale,w.c.unit,by simp,fun i _=>⟨rfl,hc i⟩⟩,by simp⟩
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {h:Moves F} {s t x y:Space F} {i:ι} {r M:ℝ}
variable {D:Finset (Space F)} {a b f:Space F→ℝ} {W Z:ℝ}
variable {V: ∀ i,Finset (F i)}
variable {P A:ℝ} {D₀:Finset (F i)} {R:Finset (Finset (F i))}
lemma Ray.qjq {U W:Finset (F i)} (hu:Ray U) (hw:Ray W) (he:U≠W) :
  Set.InjOn (fun p:F i × F i=>p.1+p.2) ↑(U ×ˢ W):=by
 rintro ⟨a,b⟩ hp ⟨x,y⟩ hq hh
 change a+b=x+y at hh
 obtain ⟨ha,hb⟩:=kn.mp hp
 obtain ⟨hx,hy⟩:=kn.mp hq
 have hd:a-x=y-b:=by linear_combination hh
 have h:a-x=0:=by
  by_contra h
  exact he (hu.unique hw (hu.sub ha hx) (hd.symm ▸ hw.sub hy hb) h)
 exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp (hd.symm.trans h)).symm
lemma Caps.cross {U W:Finset (F i)} (h:Caps a r P A) (hu:Ray U) (hw:Ray W)
  (he:U≠W) (x:Space F) :
  |mean i U (mean i W a) x| ≤ A/(ringChar (F i):ℝ):=by
 have hp:=qaa (F i)
 have hh:(∑ u∈U, ∑ w∈W, |a (x+Pi.single i u+Pi.single i w)|) ≤
   ringChar (F i)*A:=by
  refine kj ?_ (h.slice i x)
  have hh:=qbu _ (fun _ _=>mem_univ _) (hu.qjq hw he)
   (fun t => |a (x+Pi.single i t)|) (fun _=>kH _)
  simpa only [sum_product,Pi.single_add,add_assoc] using hh
 simp only [mean,←sum_div,hu.card,hw.card,abs_div,Nat.abs_cast]
 apply div_le_div_of_nonneg_right _ hp.le
 rw [kL hp,kK A]
 refine (abs_sum_le_sum_abs _ _).trans ((kq ?_).trans hh)
 exact fun _ _=>abs_sum_le_sum_abs _ _
lemma Caps.qks {U W:Finset (F i)} (h:Caps a r P A) (hu:Ray U) (hw:Ray W)
  (he:U≠W) (ha:0≤ A) :
  dot (mean i U a) (mean i W a)≤ r*A^2/(ringChar (F i):ℝ):=by
 rw [qin hu]
 refine (qkF _ _ (h.cross hu hw he)).trans ?_
 refine (kb h.total (kN ha (ke _))).trans ?_
 exact le_of_eq (by ring)
lemma Caps.qkt {U:Finset (F i)} (h:Caps a r P A)
  (hR : ∀ W∈R,Ray W) (hu:U∈R) (ha:0≤ A) (hr:0 < r) :
  ∑ W∈R,dot (mean i U a) (mean i W a)≤ sqMass (mean i U a) +
   R.card*(r*A^2/(ringChar (F i):ℝ)):=by
 have hh:(∑ W∈R,if U=W then sqMass (mean i U a) else 0) =
   sqMass (mean i U a):=by rw [sum_ite_eq,if_pos hu]
 rw [←hh,←kv,←sum_const,←sum_add_distrib]
 refine kq fun W hw => ?_
 by_cases he:U=W
 ·subst W
  rw [if_pos rfl,qhU]
  exact le_add_of_nonneg_right (by positivity)
 ·rw [if_neg he,zero_add]
  exact h.qks (hR _ hu) (hR _ hw) he ha
lemma qhT (a:Space F→ℝ) (R:Finset (Finset (F i))) (hR : ∀ U∈R,Ray U) :
  dot a (fun x => ∑ U∈R,mean i U a x) = ∑ U∈R,sqMass (mean i U a):=by
 simp only [dot,mul_sum]
 rw [sum_comm]
 exact kB rfl fun _ h=>qip (hR _ h) a
lemma qkM (f:Finset (F i)→ Space F→ℝ) (R:Finset (Finset (F i))) :
  sqMass (fun x => ∑ U∈R,f U x) = ∑ U∈R, ∑ W∈R,dot (f U) (f W):=by
 simp only [sqMass,dot,sq,sum_mul,mul_sum]
 simp_rw [sum_comm (s:=R) (t:=(univ:Finset (Space F)))]
 exact kB rfl fun _ _=>sum_comm
lemma Caps.qkv (h:Caps a r P A) (hR : ∀ U∈R,Ray U)
  (ha:0≤ A) (hr:0 < r) :
  sqMass (qf.cut i R a)+(∑ U∈R,sqMass (mean i U a)) ≤
   sqMass a+R.card^2*(r*A^2/(ringChar (F i):ℝ)):=by
 have hh:=kq fun U hu=>h.qkt hR hu ha hr
 rw [sum_add_distrib,sum_const,kv,←kp,←sq] at hh
 unfold qf.cut
 rw [qiF,qhT a R hR,qkM]
 linarith only [hh]
lemma qos {U:Finset (F i)} (hR : ∀ U∈R,Ray U)
  (hu:U∈R) (a:Space F→ℝ) (x:Space F) :
  mean i U (qf.cut i R a) x = -∑ W∈R.erase U,mean i U (mean i W a) x:=by
 rw [qde,cut,←add_sum_erase _ _ hu,qgf (hR _ hu),sub_add_cancel_left]
 exact congrArg Neg.neg (kB rfl fun _ _=>congrFun (qio _ _ _) _)
lemma Caps.selected (h:Caps a r P A) (hR : ∀ U∈R,Ray U)
  (hu:D₀∈R) (ha:0≤ A) (x:Space F) :
  |mean i D₀ (qf.cut i R a) x| ≤ R.card*(A/(ringChar (F i):ℝ)):=by
 rw [qos hR hu,abs_neg]
 refine (abs_sum_le_sum_abs _ _).trans ?_
 have he (U) (hU:U∈R.erase D₀):=
  h.cross (hR _ hu) (hR _ (mem_erase.mp hU).2) (mem_erase.mp hU).1.symm x
 refine (sum_le_card_nsmul _ _ _ he).trans ?_
 rw [kv]
 exact kb (ki.mpr (kk (erase_subset _ _)))
  (by positivity)
lemma Caps.qor (h:Caps a r P A) (hR : ∀ U∈R,Ray U)
  (hu:D₀∈R) (ha:0≤ A) :
  sqMass (mean i D₀ (qf.cut i R a)) ≤
   r*(A*(1+R.card))*(R.card*(A/(ringChar (F i):ℝ))):=
 (qik _ (h.selected hR hu ha)).trans (kb
  (((h.cut hR).average (hR _ hu)).total) (by positivity))
def wide (i:ι) (a:Space F→ℝ) (x:Space F):=
 (∑ t:F i,a (x+Pi.single i t))/(ringChar (F i):ℝ)
lemma qkP {U:Type*} [Field U] [Fintype U] [DecidableEq U]
  {R:Finset (Finset U)} (hR : ∀ V∈R,Ray V) (w:U→ℝ) (hw : ∀ x,0≤ w x) :
  ∑ V∈R, ∑ t∈V,w t≤ R.card*w 0 + ∑ t,w t:=by
 have hh:(∑ V∈R, ∑ t∈V,w t) =
   ∑ V∈R,(w 0 + ∑ t∈V.erase 0,w t):=
  kB rfl fun _ h=>(add_sum_erase _ _ (hR _ h).zero).symm
 rw [hh,sum_add_distrib,sum_const,kv]
 apply ko le_rfl
 let D:=R.sigma fun V=>V.erase 0
 rw [sum_sigma' R (fun V=>V.erase 0) (fun _ t=>w t)]
 apply qbu (A:=D) Sigma.snd (fun _ _=>mem_univ _) _ w hw
 rintro ⟨V,x⟩ hx ⟨W,y⟩ hy h
 change x=y at h
 subst y
 obtain ⟨hv,hx⟩:=mem_sigma.mp hx
 obtain ⟨hw,hy⟩:=mem_sigma.mp hy
 obtain ⟨hx₀,hx⟩:=mem_erase.mp hx
 obtain ⟨_,hy⟩:=mem_erase.mp hy
 have he:=(hR _ hv).unique (hR _ hw) hx hy hx₀
 change V=W at he
 subst W; rfl
lemma qhZ (hR : ∀ V∈R,Ray V) (ha : ∀ x,0≤ a x) (x:Space F) :
  ∑ U∈R,mean i U a x≤(R.card/(ringChar (F i):ℝ))*a x+wide i a x:=by
 simp only [mean,wide]
 rw [kB rfl (fun U h=>by rw [(hR U h).card]),←sum_div,
  div_mul_eq_mul_div,←add_div]
 refine div_le_div_of_nonneg_right ?_ (ke _)
 simpa only [Pi.single_zero,add_zero] using qkP hR (fun t=>a (x+Pi.single i t))
  (fun _=>ha _)
lemma qpR (h:Caps a r P A) (i:ι) (x:Space F):wide i a x≤ A:=by
 unfold wide
 rw [kL (qaa _),kK]
 exact (kq fun y _=>le_abs_self _).trans (h.slice i x)
def selected (a:Space F→ℝ) (r Z:ℝ) (i:ι):=
 (univ:Finset (Finset (F i))).filter fun U=>Ray U∧r/Z^9≤ sqMass (mean i U a)
lemma qdx (h:D₀∈selected a r Z i):Ray D₀:=(kc.mp h).2.1
lemma qou (h:Caps a r P A) (ha : ∀ x,0≤ a x)
  (hA:0≤ A) (Z:ℝ) (i:ι) :
  (selected a r Z i).card*(r/Z^9) ≤
   r*A*(((selected a r Z i).card/(ringChar (F i):ℝ))*A+A):=by
 let R:=selected a r Z i
 let q:=fun x => ∑ U∈R,mean i U a x
 let M:=(R.card/(ringChar (F i):ℝ))*A+A
 have hm:0≤ M:=by unfold M; positivity
 have hh (x):q x≤ M:=by
  refine (qhZ (R:=R) (fun _=>qdx) ha x).trans (ko ?_
   (qpR h _ _))
  exact ka ((le_abs_self _).trans (h.bound _)) (by positivity)
 have hb:dot a q≤ r*A*M:=by
  refine kj ?_ (kb h.total hm)
  unfold mass
  rw [sum_mul]
  exact kq fun x _=>(ka (hh _) (ha x)).trans
   (kb (le_abs_self _) hm)
 unfold q at hb
 rw [qhT a R (fun _=>qdx)] at hb
 rw [←kv,←sum_const]
 exact kj (kq fun _ h=>(kc.mp h).2.2) hb
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {h:Moves F} {x:Space F} {i:ι} {r L:ℝ} {m n:ℕ}
variable {a b:Space F→ℝ} {Z:ℝ}
variable {P A:ℝ} {D₀:Finset (F i)} {R:Finset (Finset (F i))}
lemma qot (h:Caps a r P Z) (ha : ∀ x,0≤ a x)
  (hr:0 < r) (hz:10≤ Z) (hp:Z^12≤(ringChar (F i):ℝ)) :
  ((selected a r Z i).card:ℝ)≤ Z^12:=by
 have hz':0 < Z:=by linarith
 let N:=((selected a r Z i).card:ℝ)
 have h₁:0≤ N:=ke _
 have h₂:N*(r/Z^9)≤ r*Z*(N/Z^12*Z+Z):=by
  refine (qou h ha hz'.le Z i).trans ?_
  dsimp [N]; gcongr
 have he:N*Z≤ N+Z^12:=by
  field_simp at h₂
  linarith only [h₂]
 change N≤_
 nlinarith
def amp (Z:ℝ) (m:ℕ):=Z*(Z^13)^m
structure vt (a:Space F→ℝ) (r P A Z L:ℝ):Prop where
 pos:0 < r
 height:0 < P
 scale:10≤ Z
 input:Caps a r P A
 nonneg : ∀ x,0≤ a x
 prior:0≤ A
 cheap:A≤ Z
 dim:(kd ι:ℝ)≤ Z
 large:Z^13≤ L
 enough:amp Z (kd ι)≤ L
 many:(10:ℝ)^(2*kd ι)≤ L
 prime : ∀ i,L^18≤(ringChar (F i):ℝ)
namespace vt
variable (u:vt a r P A Z L)
include u
lemma zpos:0 < Z:=by linarith [u.scale]
lemma zl:Z≤ L:=kj (le_self_pow₀ (by linarith [u.scale]) (by decide)) u.large
lemma lpos:0 < L:=u.zpos.trans_le u.zl
lemma count (i:ι):((selected a r Z i).card:ℝ)≤ Z^12:=by
 refine qot (u.input.up u.pos u.height u.cheap) u.nonneg u.pos u.scale
  (kj ?_ (u.prime i))
 exact (pow_le_pow_right₀ (by linarith [u.scale]) (by decide:12≤18)).trans
  (kr u.zpos.le u.zl _)
lemma growth (i:ι):1+((selected a r Z i).card:ℝ)≤ Z^13:=by
 rw [pow_succ]
 nlinarith [u.count i,u.scale,kF (by linarith [u.scale]:(1:ℝ)≤ Z) (n:=12)]
lemma degree (i:ι):1+((selected a r Z i).card:ℝ)≤ L:=(u.growth i).trans u.large
lemma rank (i:ι):((selected a r Z i).card:ℝ)≤ L:=by linarith [u.degree i]
lemma error (i:ι):r*L^4/(ringChar (F i):ℝ)≤ r/Z^10:=by
 have hr:=u.pos
 have hl:=u.lpos
 have hz:=u.zpos
 calc
  _≤ r*L^4/L^18:=div_le_div_of_nonneg_left (by positivity) (by positivity) (u.prime i)
  _=r/L^14:=by field_simp
  _≤_:=div_le_div_of_nonneg_left hr.le (by positivity)
   ((pow_le_pow_right₀ (by linarith [u.scale]) (by decide:10≤14)).trans
     (kr hz.le u.zl _))
lemma increase (h:Caps b r P L) (i:ι) :
  sqMass (cut i (selected a r Z i) b)≤ sqMass b+r/Z^10:=by
 have hr:=u.pos
 have hl:=u.lpos
 have hh:=h.qkv (R:=selected a r Z i) (fun _=>qdx) hl.le hr
 refine kj (le_add_of_nonneg_right (kE (fun _ _=>qcs _))) (hh.trans ?_)
 apply ko le_rfl
 refine kj (kb (kr (ke _)
  (u.rank i) 2) (by positivity)) ?_
 exact kj (le_of_eq (by ring)) (u.error i)
lemma hits (h:Caps b r P L) (hu:D₀∈selected a r Z i) :
  sqMass (mean i D₀ (cut i (selected a r Z i) b))≤ r/Z^10:=by
 have hr:=u.pos
 have hl:=u.lpos
 refine (h.qor (fun _=>qdx) hu hl.le).trans ?_
 calc
  _≤ r*(L*L)*(L*(L/(ringChar (F i):ℝ))):=by
   gcongr
   ·exact u.degree i
   ·exact u.rank i
  _=r*L^4/(ringChar (F i):ℝ):=by ring
  _≤_:=u.error i
end vt
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {g h:Moves F} {s t x y:Space F} {i j:ι}
variable {a b f:Space F→ℝ}
variable {I:Finset ι} {V: ∀ i,Finset (F i)} {c:Space F}
variable {R:Finset (Finset (F i))}
def vo (I:Finset ι) (x y:Space F):=∀ i ∉ I,x i=y i
def look (I:Finset ι) (b:Space F→ℝ) (x:Space F):=
 ∑ y with vo I x y,b y
def probed (I:Finset ι) (a b:Space F→ℝ) (g:Moves F):=
 dot a (look I (pull g b))
def moduli (F:ι→ Type*) [∀ i,Field (F i)] (I:Finset ι):ℝ:=
 ∏ i∈I,(ringChar (F i):ℝ)
lemma vb (F:ι→ Type*) [∀ i,Field (F i)] [∀ i,Fintype (F i)] (I:Finset ι) :
  0 < moduli F I:=prod_pos (fun i _=>qaa (F i))
lemma qhA:vo ∅ x y ↔ x=y:=by simp [vo,funext_iff]
lemma qlQ (a:Space F→ℝ):look ∅ a=a:=by
 ext x
 simp [look,sum_filter,qhA]
lemma qgB (a b:Space F→ℝ) (g:Moves F) :
  probed ∅ a b g=corr b a g:=by
 rw [probed,qlQ,qkG]
 rfl
lemma qih (hb : ∀ y,0≤ b y) (I:Finset ι) (x:Space F):0≤ look I b x:=
 kE fun _ _=>hb _
lemma qnz (ha : ∀ x,0≤ a x) (hb : ∀ y,0≤ b y)
  (I:Finset ι) (g:Moves F):0≤ probed I a b g:=
 kE fun _ _=>kC (ha _) (qih (fun y=>hb (g • y)) _ _)
lemma qjw (hi:i ∉ I) (t:F i) :
  vo I (x+Pi.single i t) y ↔ vo (insert i I) x y∧t=y i-x i:=by
 constructor
 ·intro h
  refine ⟨fun j hj => ?_,?_⟩
  ·simp only [mem_insert,not_or] at hj
   simpa [Pi.single_eq_of_ne hj.1] using h j hj.2
  ·have he:=h i hi
   rw [Pi.add_apply,Pi.single_eq_same] at he
   exact eq_sub_of_add_eq' he
 ·rintro ⟨h,rfl⟩ j hj
  by_cases he:j=i
  · subst j; simp
  ·rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero]
   exact h j (by simp [he,hj])
lemma qlR (hi:i ∉ I) (b:Space F→ℝ) (x:Space F) :
  wide i (look I b) x=look (insert i I) b x/(ringChar (F i):ℝ):=by
 simp only [wide,look,sum_filter,qjw hi]
 rw [sum_comm]
 congr 1
 refine kB rfl fun y _ => ?_
 by_cases h:vo (insert i I) x y <;> simp [h]
lemma qpQ (i:ι) (a b:Space F→ℝ) :
  dot (wide i a) b=dot a (wide i b):=by
 unfold dot wide
 simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,←sum_div]
 rw [sum_comm,sum_comm (s:=(univ:Finset (Space F))) (t:=(univ:Finset (F i)))]
 congr 1
 apply Fintype.sum_equiv (Equiv.neg (F i))
 intro t
 apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
 intro x
 simp [Pi.single_neg]
lemma qnA (hi:i ∉ I) (a b:Space F→ℝ) (g:Moves F) :
  probed I (wide i a) b g=probed (insert i I) a b g/(ringChar (F i):ℝ):=by
 rw [probed,qpQ,probed]
 simp only [dot,qlR hi,mul_div_assoc',sum_div]
def err (a f:Space F→ℝ) (x:Space F):=|f x-a x|
lemma qjo (a f:Space F→ℝ) (ha : ∀ x,0≤ a x) (x:Space F) : |f x| ≤ err a f x+a x:=by
 rw [err]
 have h:=abs_sub_abs_le_abs_sub (f x) (a x)
 rw [abs_of_nonneg (ha x)] at h
 linarith
lemma qni (hR : ∀ V∈R,Ray V) (ha : ∀ x,0≤ a x)
  (f:Space F→ℝ) (x:Space F) :
  err a (cut i R f) x≤ err a f x+((R.card/(ringChar (F i):ℝ))*
   (err a f x+a x)+wide i (err a f+a) x):=by
 let v:=err a f+a
 have hv (y) : |f y| ≤ v y:=qjo a f ha y
 have hm (U:Finset (F i)) : |mean i U f x| ≤ mean i U v x:=by
  apply (qim _ _ _ _).trans
  exact div_le_div_of_nonneg_right (kq fun _ _=>hv _) (ke _)
 change |f x - (∑ U∈R,mean i U f x) - a x| ≤ _
 rw [sub_right_comm]
 apply (abs_sub _ _).trans
 exact ko le_rfl ((abs_sum_le_sum_abs _ _).trans ((kq fun _ _=>hm _).trans
  (qhZ hR (fun y=>(kH _).trans (hv y)) _)))
lemma qeo (I:Finset ι) (a f b:Space F→ℝ) (g:Moves F) :
  probed I (a+f) b g=probed I a b g+probed I f b g:=by
 simp only [probed,dot,Pi.add_apply,add_mul,sum_add_distrib]
lemma qny (h : ∀ x,a x≤ f x) (hb : ∀ x,0≤ b x) (I:Finset ι) (g:Moves F) :
  probed I a b g≤ probed I f b g:=by
 refine kq fun x _=>kb (h x) ?_
 exact qih (fun y=>hb (g • y)) _ _
lemma qnw (hR : ∀ V∈R,Ray V) (ha : ∀ x,0≤ a x) (hb : ∀ x,0≤ b x)
  (hi:i ∉ I) (f:Space F→ℝ) (g:Moves F) :
  probed I (err a (cut i R f)) b g ≤
   probed I (err a f) b g +
   (R.card/(ringChar (F i):ℝ)*(probed I (err a f) b g+probed I a b g) +
     (probed (insert i I) (err a f) b g+probed (insert i I) a b g) /
       (ringChar (F i):ℝ)):=by
 let c:=(R.card:ℝ)/(ringChar (F i):ℝ)
 refine kj (qny (f:=err a f+((fun x=>c*((err a f+a) x)) +
  wide i (err a f+a))) (qni hR ha f) hb I g) ?_
 rw [qeo,qeo I _ (wide _ _),qnA hi,qeo (insert i I),
  ←qeo I]
 exact le_of_eq (by simp only [probed,dot,c,mul_sum,kp])
lemma qnx (ha : ∀ x,0≤ b x) (a f:Space F→ℝ) (g:Moves F) :
  corr b a g≤ corr b f g+probed ∅ (err a f) b g:=by
 rw [qgB,corr,corr,corr,←sum_add_distrib]
 refine kq fun x _ => ?_
 rw [←mul_add]
 exact ka (by unfold err; linarith [neg_le_abs (f x-a x)]) (ha _)
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {g h:Moves F} {x:Space F} {i:ι}
variable {a b f:Space F→ℝ} {W:ℝ}
variable {I J:Finset ι} {V: ∀ i,Finset (F i)}
variable {R:Finset (Finset (F i))}
variable {d:ℝ}
def qbO (d:ℝ) (a b:Space F→ℝ) (g:Moves F):=
 ∀ I:Finset ι,I.Nonempty→ probed I a b g≤ moduli F I*(corr b a g/d)
def Close (J:Finset ι) (a f:Space F→ℝ) (d:ℝ):=
 ∀ b:Space F→ℝ,(∀ x,0≤ b x) → ∀ g:Moves F,qbO d a b g →
 ∀ I:Finset ι,Disjoint I J→ probed I (err a f) b g ≤
  moduli F I*(5^J.card*(corr b a g/d))
lemma qeb (ha : ∀ x,0≤ a x) (hb : ∀ x,0≤ b x) (g:Moves F) :
  0≤ corr b a g:=kE fun _ _=>kC (hb _) (ha _)
lemma qkc (ha : ∀ x,0≤ a x) (hd:1≤ d):Close ∅ a a d:=by
 intro b hb g _ I _
 have hh:=qeb ha hb g
 have hh':=vb F I
 have hp:0 < d:=by linarith
 simp only [probed,dot,err,sub_self,abs_zero,zero_mul,sum_const_zero]
 positivity
lemma qbO.normal (hg:qbO d a b g)
  (hd:1≤ d) (ha : ∀ x,0≤ a x) (hb : ∀ x,0≤ b x) (I:Finset ι) :
  probed I a b g≤ moduli F I*corr b a g:=by
 rcases I.eq_empty_or_nonempty with h | h
 ·subst I
  simp [qgB,moduli]
 ·exact (hg I h).trans (ka
   (div_le_self (qeb ha hb _) hd) (vb F _).le)
set_option maxHeartbeats 1800000 in
lemma Close.next (h:Close J a f d) (ha : ∀ x,0≤ a x) (hd:1≤ d)
  (hR : ∀ V∈R,Ray V) (hr:R.card/(ringChar (F i):ℝ)≤1/d) (hi:i ∉ J) :
  Close (insert i J) a (cut i R f) d:=by
 intro b hb g hg I hI
 rw [disjoint_insert_right] at hI
 obtain ⟨hi',hI⟩:=hI
 have h':=h b hb g hg
 let W:=5^J.card*(corr b a g/d)
 let q:=moduli F I
 have hq:=vb F I
 have hv:=qeb ha hb g
 have hd':0 < d:=by linarith
 have hw:corr b a g/d≤ W:=le_mul_of_one_le_left (by positivity) (kF (by norm_num))
 have hw':0≤ W:=kj (by positivity) hw
 have he:q*(corr b a g/d)≤ q*W:=ka hw hq.le
 have ht:moduli F (insert i I)=(ringChar (F i):ℝ)*q:=prod_insert hi'
 have hh:(probed (insert i I) (err a f) b g+probed (insert i I) a b g) /
   (ringChar (F i):ℝ)≤ q*W+q*W:=by
  rw [kL (qaa _)]
  refine kj (ko (h' _ (disjoint_insert_left.mpr ⟨hi,hI⟩))
   (hg _ (insert_nonempty _ _))) ?_
  rw [ht]
  change _*q*W+_≤_
  nlinarith only [ka he (qaa (F i)).le]
 have hs:R.card/(ringChar (F i):ℝ)*(probed I (err a f) b g+probed I a b g) ≤
   q*W+q*W:=by
  rw [mul_add]
  refine ko ?_ ?_
  ·exact (ka (h' _ hI) (by positivity)).trans
     (mul_le_of_le_one_left (kC hq.le hw') (hr.trans (one_div_le_one_div_of_le
       (by norm_num) hd |>.trans (by norm_num))))
  ·refine (kJ hr (hg.normal hd ha hb I) (qnz ha hb _ _)
     (by positivity)).trans (kj (le_of_eq ?_) he)
   unfold q
   ring
 refine (qnw hR ha hb hi' f g).trans ?_
 rw [card_insert_of_notMem hi,pow_succ']
 apply kj (ko (h' _ hI) (ko hs hh))
 unfold q W
 exact le_of_eq (by ring)
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {h:Moves F} {i j:ι} {r L:ℝ}
variable {a f:Space F→ℝ} {Z:ℝ}
variable {I:Finset ι}
variable {P A:ℝ} {R:Finset (Finset (F i))}
variable {d:ℝ}
namespace vt
variable (u:vt a r P A Z L)
include u
lemma qix (I:Finset ι):amp Z I.card≤ L:=by
 have hz:=u.zpos
 refine kj ?_ u.enough
 exact ka (pow_le_pow_right₀ (kF
  (by linarith [u.scale])) (card_le_univ _)) hz.le
lemma overhead (hd:1≤ d) (hL:d≤ L) (i:ι) :
  (selected a r Z i).card/(ringChar (F i):ℝ)≤1/d:=by
 rw [div_le_div_iff₀ (qaa _) (by linarith),one_mul]
 have h:1≤ L:=by linarith
 exact (kJ (u.rank i) hL (by linarith) (by linarith)).trans
  (by rw [←sq]; exact (pow_le_pow_right₀ h (by decide:2≤18)).trans (u.prime i))
set_option maxHeartbeats 1800000 in
lemma qkn (hd:1≤ d) (hL:d≤ L) (I:Finset ι) :
  ∃ f:Space F→ℝ,Close I a f d∧Caps f r P (amp Z I.card) ∧
   sqMass f≤ r*A^2+I.card*(r/Z^10) ∧
   ∀ j U,Ray U→(j∈I ∨ U ∉ selected a r Z j) →
    sqMass (mean j U f)≤ r/Z^9+I.card*(r/Z^10):=by
 have hr:=u.pos
 have hz:=u.zpos
 induction I using Finset.induction_on with
 | empty =>
  refine ⟨a,qkc u.nonneg hd,?_,?_,?_⟩
  ·simpa [amp] using u.input.up u.pos u.height u.cheap
  ·simpa using u.input.energy u.prior
  ·intro j U hu h
   have h':U ∉ selected a r Z j:=h.resolve_left (notMem_empty _)
   simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
   exact le_of_not_ge fun h=>h' (kc.mpr ⟨mem_univ _,hu,h⟩)
 | @insert i I hi ih =>
  obtain ⟨f,hc,hf,he,hq⟩:=ih
  let R:=selected a r Z i
  have hR : ∀ U∈R,Ray U:=fun _=>qdx
  have hf':=hf.up u.pos u.height (u.qix I)
  refine ⟨cut i R f,hc.next u.nonneg hd hR (u.overhead hd hL _) hi,?_,?_,?_⟩
  ·refine (hf.cut hR).up u.pos u.height ?_
   unfold amp
   rw [card_insert_of_notMem hi,pow_succ (Z^13),←kp]
   exact ka (u.growth i) (by positivity)
  ·rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
   exact (u.increase hf' _).trans (by linarith only [he])
  ·intro j U hU hh
   rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
   by_cases hv:j∈I ∨ U ∉ selected a r Z j
   · rw [qde]
     exact (u.increase (hf'.average hU) _).trans (by linarith only [hq j U hU hv])
   push Not at hv
   have e:j=i:=(mem_insert.mp (hh.resolve_right (not_not.mpr hv.2))).resolve_right hv.1
   subst j
   exact (u.hits hf' hv.2).trans (by
     rw [add_mul,one_mul,←add_assoc]
     exact le_add_of_nonneg_left (by positivity))
end vt
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {g:Moves F} {x:Space F} {i:ι} {r L:ℝ}
variable {a b f:Space F→ℝ} {Z:ℝ}
variable {P A:ℝ}
variable {d:ℝ}
namespace vt
variable (u:vt a r P A Z L)
include u
set_option maxHeartbeats 1800000 in
lemma finish (hd:2*(5:ℝ)^kd ι≤ d) (hL:d≤ L) :
  ∃ f:Space F→ℝ,Caps f r P L∧sqMass f≤ r*(A^2+1)∧Quiet f r Z ∧
   ∀ b:Space F→ℝ,(∀ x,0≤ b x) → ∀ g:Moves F,qbO d a b g →
     corr b a g/2≤ corr b f g:=by
 have hd':1≤ d:=by
  have:1≤(5:ℝ)^kd ι:=kF (by norm_num)
  linarith
 obtain ⟨f,hc,hf,he,hq⟩:=u.qkn hd' hL univ
 have hz:=u.zpos
 have hz':=u.scale
 have hr:=u.pos
 have hh:(univ:Finset ι).card*(r/Z^10)≤ r/Z^9:=by
  rw [card_univ]
  refine (kb u.dim (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
 refine ⟨f,hf.up hr u.height (u.qix _),?_,?_,?_⟩
 ·have hh':=hh.trans (div_le_self hr.le (kF (by linarith)))
  linarith
 ·intro i U hu
  apply (hq i U hu (Or.inl (mem_univ _))).trans
  refine (ko le_rfl hh).trans ?_
  field_simp
  linarith
 ·intro b hb g hg
  have hh':=hc b hb g hg ∅ (by simp)
  simp only [moduli,prod_empty,one_mul,card_univ] at hh'
  have hh₁:=qeb u.nonneg hb g
  have hh₂:5^kd ι*(corr b a g/d)≤ corr b a g/2:=by
   rw [←mul_div_assoc]
   apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
   linarith only [kb hd hh₁]
  linarith only [hh',hh₂,qnx hb a f g]
end vt
end qa.qf
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {S:Finset (Moves F)} {g:Moves F} {x:Space F} {i:ι} {r T L K:ℝ} {n:ℕ}
variable {a b f:Space F→ℝ} {Z:ℝ}
variable {P A:ℝ}
variable {d:ℝ}
variable {l:ℕ}
lemma Costs.qko (u:Costs (kd ι) n l P T L Z K L r)
  (v:vt a r P A Z L) (hb : ∀ x,0≤ b x)
  (hb':sqMass b≤ r*K) (hA:A^2+1≤ K)
  (hd:2*(5:ℝ)^kd ι≤ d) (hd':d≤ L)
  (hS : ∀ g∈S,2*(r/K)≤ corr b a g∧qbO d a b g)
  (hp : ∀ i,T^4 < (ringChar (F i):ℝ))
  (hchar:Function.Injective (fun i=>ringChar (F i))) :
  (S.card:ℝ)≤ r*T^(82+2*kd ι):=by
 obtain ⟨f,hf,he,hq,hh⟩:=v.finish hd hd'
 refine u.qnH hf (he.trans (ka hA v.pos.le)) hb' ?_ hp hchar hq
 intro g hg
 obtain ⟨h₁,h₂⟩:=hS _ hg
 exact (show r/K≤ corr b a g/2 by linarith).trans (hh _ hb _ h₂)
end qa.qf
end
end
section
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {m n l b e d:ℕ} {A P r T L Z:ℝ}
def Ready (m:ℕ) (A P r:ℝ):=
 ∃ n l T L Z,Costs m n l P T L Z (A^4) L r∧A≤ Z ∧
  Z^13≤ L∧amp Z m≤ L∧(10:ℝ)^(2*m)≤ L∧L^18≤ P ∧
  T^5 < P∧T^(82+2*m)≤ P^((1:ℝ)/100)
set_option maxHeartbeats 1800000 in
lemma qlX
  (ha:10≤ A) (hm:(m:ℝ)≤ A) (hd:(10:ℝ)^(2*m)≤ A) (hr:0 < r)
  (hT:T^d=P) (hL:L^e=T) (hZ:Z=(A^4)^(6^(l+1))) (hl₁:0 < L)
  (h₁:Z^(14*(m+1))≤ L) (h₂:96*(total n m+1)≤ e)
  (h₃:r*L^11 < L^l) (h₄:r^2*L^10≤ T^n)
  (h₅:100*(82+2*m)≤ d):Ready m A P r:=by
 have ha':1≤ A:=by linarith
 have hk:10≤ A^4:=qey ha (by decide)
 have hz:A≤ Z:=by
  rw [hZ]
  exact (le_self_pow₀ ha' (by decide:4≠0)).trans
   (le_self_pow₀ (by linarith) (by positivity))
 have hz':1≤ Z:=ha'.trans hz
 have h₁':Z^13≤ L:=
  (pow_le_pow_right₀ hz' (by omega:13≤14*(m+1))).trans h₁
 have hzl:Z≤ L:=(le_self_pow₀ hz' (by decide)).trans h₁'
 have hal:=hz.trans hzl
 have hl:1≤ L:=ha'.trans hal
 have ht:L^2≤ T:=by rw [←hL]; exact pow_le_pow_right₀ hl (by omega)
 have hlt:L≤ T:=(le_self_pow₀ hl (by decide)).trans ht
 have ht':=hl.trans hlt
 have ht'':1 < T:=by linarith
 have h₆:T^9≤ P:=by rw [←hT]; exact pow_le_pow_right₀ ht' (by omega)
 refine ⟨n,l,T,L,Z,⟨hk,hm.trans hz,hr,hl₁.le,hZ.symm.le,hzl,le_rfl,ht,?_,h₆,h₃,?_,h₄⟩,
  hz,h₁',?_,hd.trans hal,?_,?_,?_⟩
 ·have hh:(2:ℝ)^m≤ L:=by
   refine kj ?_ (hd.trans hal)
   exact (kr (by norm_num) (by norm_num:(2:ℝ)≤10) m).trans
     (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (ka hh hl₁.le).trans (by rwa [←sq])
 ·rw [←pow_mul,←hL]
  exact pow_le_pow_right₀ hl h₂
 ·unfold amp
  rw [←pow_mul,←pow_succ']
  exact (pow_le_pow_right₀ hz' (by omega)).trans h₁
 ·rw [←hT,←hL,←pow_mul]
  exact pow_le_pow_right₀ hl (by nlinarith)
 ·rw [←hT]
  exact pow_lt_pow_right₀ ht'' (by omega)
 ·rw [←hT,←rpow_natCast,←rpow_natCast,←rpow_mul (by linarith:0≤ T)]
  apply rpow_le_rpow_of_exponent_le ht'
  norm_num
  have hh:100*(82+2*(m:ℝ))≤ d:=by exact_mod_cast h₅
  linarith
set_option maxHeartbeats 1800000 in
lemma qnT (m b:ℕ) :
  ∃ N:ℕ, ∀ A P r:ℝ,10≤ A→(m:ℝ)≤ A→(10:ℝ)^(2*m)≤ A →
   0 < P→ A^N≤ P→0 < r→ r≤ P^b→ Ready m A P r:=by
 let d:=100*(82+2*m)
 let n:=d*(b*2)+10
 let e:=96*(total n m+1)
 let l:=e*(d*b)+12
 let j:=6^(l+1)
 let N:=4*j*(14*(m+1))*e*d
 refine ⟨N,fun A P r ha hm hd hp hN hr hr' => ?_⟩
 have hd':d≠0:=by unfold d; omega
 have he':e≠0:=by unfold e; omega
 let T:=P^((d:ℝ)⁻¹)
 let L:=T^((e:ℝ)⁻¹)
 let Z:=(A^4)^j
 have ht:0 < T:=rpow_pos_of_pos hp _
 have hl:0 < L:=rpow_pos_of_pos ht _
 have hT:T^d=P:=rpow_inv_natCast_pow hp.le hd'
 have hL:L^e=T:=rpow_inv_natCast_pow ht.le he'
 have ha':1 < A:=by linarith
 have hz:Z^(14*(m+1))≤ L:=by
  apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) hl.le he').mp
  apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) (by positivity) hd').mp
  rw [hL,hT]
  unfold Z
  simp only [←pow_mul]
  exact hN
 have hz':1 < L:=lt_of_lt_of_le
  (one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ ha' (by decide:4≠0))
   (by unfold j; positivity)) (by positivity)) hz
 have hlt:L≤ T:=(le_self_pow₀ hz'.le he').trans hL.le
 have h₂:r≤ T^(d*b):=hr'.trans (by rw [←hT,pow_mul T d b])
 refine qlX (n:=n) (l:=l) ha hm hd hr hT hL rfl hl hz le_rfl ?_ ?_ le_rfl
 ·have h₃:r≤ L^(e*(d*b)):=h₂.trans (by rw [pow_mul L e (d*b),hL])
  refine (kb h₃ (by positivity:0≤ L^11)).trans_lt ?_
  rw [←pow_add]
  exact pow_lt_pow_right₀ hz' (by unfold l; omega)
 ·unfold n
  rw [pow_add,←kp d b 2,pow_mul T (d*b)]
  exact kJ (kr hr.le h₂ _) (kr hl.le hlt _)
   (by positivity) (by positivity)
def qeD (b:ℕ) (A P:ℝ):=
 ∀ m≤ b, ∀ r,0 < r→ r≤ P^b→ Ready m A P r
lemma qjr (b:ℕ) :
  ∃ N:ℕ, ∀ A P:ℝ,10≤ A→(b:ℝ)≤ A→(10:ℝ)^(2*b)≤ A →
   0 < P→ A^N≤ P→ qeD b A P:=by
 choose k hk using fun m=>qnT m b
 refine ⟨(range (b+1)).sup k,fun A P ha hb hd hp he m hm r hr hr' =>
  hk m A P r ha ((ki.mpr hm).trans hb)
   ((pow_le_pow_right₀ (by norm_num) (by omega)).trans hd) hp ?_ hr hr'⟩
 exact (pow_le_pow_right₀ (by linarith) (le_sup (f:=k) (mem_range.mpr (by omega)))).trans he
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {S:Finset (Moves F)} {g:Moves F} {x:Space F} {i:ι} {r T L:ℝ} {n:ℕ}
variable {a b f:Space F→ℝ} {Z:ℝ}
variable {P A:ℝ}
variable {d:ℝ}
lemma qjt (u:Ready (kd ι) A P r) (ha:10≤ A)
  (hp : ∀ i,P≤(ringChar (F i):ℝ)) (hchar:Function.Injective (fun i=>ringChar (F i)))
  (hx:Caps a r P A) (hx' : ∀ x,0≤ a x) (hy:Caps b r P A) (hy' : ∀ x,0≤ b x)
  (hd:2*(5:ℝ)^kd ι≤ d) (hd':d≤ A)
  (hS : ∀ g∈S,r/A≤ corr b a g∧qbO d a b g) :
  (S.card:ℝ)≤ r*P^((1:ℝ)/100):=by
 obtain ⟨n,l,T,L,Z,w,hZ,hL,hA,hm,hP,hT,he⟩:=u
 have ht:0 < T:=by linarith [w.top]
 have hv:0 < P:=lt_trans (by positivity) hT
 have h₀:0≤ A:=by linarith
 have v:vt a r P A Z L:=⟨w.pos,hv,w.qdK,hx,hx',h₀,hZ,w.dim,hL,hA,hm,
  fun i=>hP.trans (hp _)⟩
 refine kj ?_ (ka he w.pos.le)
 refine w.qko v hy' ((hy.energy h₀).trans (ka
  ((le_add_of_nonneg_right zero_le_one).trans (qfR ha)) w.pos.le))
  (qfR ha) hd (hd'.trans (hZ.trans w.small)) ?_ ?_ hchar
 ·intro g hg
  exact ⟨(qkW ha w.pos).trans (hS _ hg).1,(hS _ hg).2⟩
 ·intro i
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide:4≤5))
   (hT.trans_le (hp _))
set_option maxHeartbeats 1800000 in
lemma qnU {E:Type*} [Field E] [Fintype E] [DecidableEq E]
  {f b:Space (Twin E)→ℝ} {S:Finset (Moves (Twin E))}
  (u:Ready 2 A P r) (ha:10≤ A) (hp:P≤(ringChar E:ℝ)) (hr:r≤ ringChar E*A)
  (hx:Caps f r P A) (hy:Caps b r P A) (hs : ∀ i,qak f i A)
  (hS : ∀ g∈S,r/A≤ corr b f g∧jb g) :
  (S.card:ℝ)≤ r*P^((1:ℝ)/100):=by
 obtain ⟨n,l,T,L,Z,w,hZ,_,_,_,_,hT,he⟩:=u
 have ht:0 < T:=by linarith [w.top]
 have hv:=qaa E
 have h₀:0≤ A:=by linarith
 have ha':=hZ.trans (w.small.trans w.lt)
 have h₁:A^2≤ A^4:=(le_add_of_nonneg_right zero_le_one).trans (qfR ha)
 have h₂:T^4 < (ringChar E:ℝ):=
  lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide:4≤5)) (hT.trans_le hp)
 have h₃:T^3*(r*T) < (ringChar E:ℝ)^2:=by
  calc
   _≤ T^3*(ringChar E*T*T):=by gcongr; exact hr.trans (ka ha' hv.le)
   _=T^5*(ringChar E:ℝ):=by ring
   _ < _:=by rw [sq]; exact mul_lt_mul_of_pos_right (hT.trans_le hp) hv
 refine kj ?_ (ka he w.pos.le)
 have he':=ka h₁ w.pos.le
 exact w.qpx (hx.up w.pos (lt_trans (by positivity) hT) (hZ.trans w.small)) ((hx.energy h₀).trans he') ((hy.energy h₀).trans he')
  (fun g hg=>(div_le_div_of_nonneg_left w.pos.le (by linarith:0 < A)
   (le_self_pow₀ (by linarith) (by decide))).trans (hS _ hg).1)
  (fun _ hg=>(hS _ hg).2) h₂ h₃ (fun i x=>(hs i x).trans ha')
end qa.qf
end
section
open Finset Real
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E D:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {J I:Finset ι} {i:ι} {N r A d Z W:ℝ} {b:ℕ}
def density (E:Finset α) (X:α→ Space F) (N r:ℝ) (u:Space F):=
 (r/N)*freq E X u
def qx (E:Finset α) (X Y:α→ Space F) (g:Moves F) (I:Finset ι):=
 (E ×ˢ E).filter (fun p=>vo I (g • (X p.1)) (Y p.2))
lemma qfr (E:Finset α) (X:α→ Space F) (hn:0 < N) (hr:0 < r) (x) :
  0≤ density E X N r x:=kC (by positivity) (qs _ _ _)
lemma qfs (E:Finset α) (X:α→ Space F) (N r:ℝ) (f:Space F→ℝ) :
  ∑ u,density E X N r u*f u=r/N * ∑ x∈E,f (X x):=by
 simp only [density,kp,←mul_sum]
 congr 1
 rw [←sum_fiberwise E X]
 refine kB rfl fun u _ => ?_
 unfold freq
 rw [←kv,←sum_const]
 exact kB rfl fun x hx=>by rw [(kc.mp hx).2]
lemma qjv (g:Moves F) (I:Finset ι) (x y:Space F) :
  vo I x y ↔ vo I (g • x) (g • y):=by
 constructor
 ·intro h i hi
  rw [jF,jF,h i hi]
 ·intro h i hi
  exact (MulAction.toPerm (g i)).injective (h i hi)
lemma qlP (E:Finset α) (Y:α→ Space F) (N r:ℝ)
  (g:Moves F) (I:Finset ι) (x:Space F) :
  look I (pull g (density E Y N r)) x =
   r/N * ∑ y∈E,if vo I (g • x) (Y y) then (1:ℝ) else 0:=by
 let p:=fun u=>if vo I (g • x) u then (1:ℝ) else 0
 apply Eq.trans _ (qfs E Y N r p)
 simp only [look,pull,sum_filter]
 apply Fintype.sum_equiv (MulAction.toPerm g)
 intro y
 change _=density E Y N r (g • y)*p (g • y)
 simp only [p,←qjv,mul_ite,mul_zero,mul_one]
lemma qiD (E:Finset α) (X Y:α→ Space F) (N r:ℝ)
  (g:Moves F) (I:Finset ι) :
  probed I (density E X N r) (density E Y N r) g =
   (r/N)^2*(qx E X Y g I).card:=by
 rw [probed,dot,qfs,sq,kp]
 simp_rw [qlP,←mul_sum]
 unfold qx
 rw [←sum_boole,sum_product]
lemma qfk (E:Finset α) (X Y:α→ Space F) (N r:ℝ) (g:Moves F) :
  corr (density E Y N r) (density E X N r) g =
   (r/N)^2*(qx E X Y g ∅).card:=by
 rw [←qgB,qiD]
lemma qaM {p:α × α} :
  p∈qx E X Y g ∅ ↔ p∈E ×ˢ E∧g • X p.1=Y p.2:=by
 simp only [qx,kc,qhA]
def qbc (X:α→ Space F) (D:Finset α) (J:Finset ι):=
 ∀ x∈D, ∀ y∈D, ∀ i∈J,X x i=X y i
def qI (E:Finset α) (X:α→ Space F) (J:Finset ι) (k B:ℝ):=
 ∀ D⊆E,qbc X D J→ D.card*k≤ B
lemma qI.weaken {k k' B B':ℝ} (h:qI E X I k B)
  (h₁:I⊆J) (h₂:k'≤ k) (h₃:B≤ B'):qI E X J k' B':=by
 intro D hD hX
 exact (ka h₂ (ke _)).trans ((h D hD
  (fun _ hx _ hy _ hi=>hX _ hx _ hy _ (h₁ hi))).trans h₃)
lemma qI.sub {k B:ℝ} (h:qI E X I k B) (hD:D⊆E) :
  qI D X I k B:=fun _ hd=>h _ (hd.trans hD)
lemma qhL (hE:(E.card:ℝ)≤ N) (hn:0 < N) (hr:0 < r)
  (h:qI E Y univ r N) (X:α→ Space F) (g:Moves F) :
  ((qx E X Y g ∅).card:ℝ)≤ N^2/r:=by
 have he : ∀ x∈qx E X Y g ∅, Prod.fst x∈E:=
  fun p hp=>(kn.mp (qaM.mp hp).1).1
 rw [sq,mul_div_assoc]
 refine qg.jO he hE (kN hn.le hr.le) ?_
 intro B hB hx
 rw [kM hr]
 have hi:Set.InjOn Prod.snd ↑B:=fun p hp q hq h=>Prod.ext (hx _ hp _ hq) h
 rw [←card_image_of_injOn hi]
 apply h
 ·intro x hx
  obtain ⟨p,hp,rfl⟩:=kg.mp hx
  exact (kn.mp (qaM.mp (hB hp)).1).2
 ·intro x hu y hv i _
  obtain ⟨p,hp,rfl⟩:=kg.mp hu
  obtain ⟨q,hq,rfl⟩:=kg.mp hv
  apply congrFun
  rw [←(qaM.mp (hB hp)).2,←(qaM.mp (hB hq)).2,hx p hp q hq]
lemma qhQ (hn:0 < N) (hr:0 < r) (E:Finset α) (X:α→ Space F)
  (B:Finset (Space F)) :
  jN (density E X N r) B=r/N*(E.filter fun x=>X x∈B).card:=by
 have he:=qfs E X N r (fun u=>if u∈B then (1:ℝ) else 0)
 simp only [mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,
  univ_inter,sum_const,kv] at he
 unfold jN
 simpa only [abs_of_nonneg (qfr E X hn hr _),mul_one] using he
lemma qkz (hn:0 < N) (hr:0 < r)
  (h:qI E X (univ.erase i) r (N*A)) :
  qak (density E X N r) i A:=by
 intro x
 let e:=fun y:F i=>x+Pi.single i y
 have hi:Function.Injective e:=(add_right_injective x).comp (Pi.single_injective i)
 change ∑ y, |density E X N r (e y)| ≤ A
 rw [←sum_image (f:=fun y => |density E X N r y|) hi.injOn]
 rw [show (∑ y∈univ.image e, |density E X N r y|)=_ from qhQ hn hr E X _,
  div_mul_eq_mul_div,kL hn,kK r,kK A]
 refine h _ (kh _ _) ?_
 intro a ha b hb j hj
 obtain ⟨u,_,hu⟩:=kg.mp (kc.mp ha).2
 obtain ⟨v,_,hv⟩:=kg.mp (kc.mp hb).2
 rw [←hu,←hv]
 simp [e,Pi.single_eq_of_ne (mem_erase.mp hj).1]
structure qaA (E:Finset α) (X:α→ Space F) (N r W A:ℝ):Prop where
 card:(E.card:ℝ)≤ N
 full:qI E X univ r N
 fix : ∀ i,qI E X {i} W (N*A)
 erase : ∀ i,qI E X (univ.erase i) r (N*((ringChar (F i):ℝ)*A))
lemma qaA.caps (h:qaA E X N r W A)
  (hn:0 < N) (hr:0 < r) (hw:0 < W) (ha:1≤ A) :
  Caps (density E X N r) r W A:=by
 intro B M ht
 let D:=E.filter fun x=>X x∈B
 have hs:D⊆E:=kh _ _
 have hb : ∀ x∈D,X x∈B:=fun _ h=>(kc.mp h).2
 rw [qhQ hn hr,div_mul_eq_mul_div,kL hn,kK r,kK _ N]
 cases ht with
 | any =>
  have hc:(D.card:ℝ)≤ N:=(ki.mpr (kk hs)).trans h.card
  exact (kb hc hr.le).trans
   (ka (le_mul_of_one_le_right hr.le ha) hn.le)
 | one he =>
  have hh:=h.full D hs (fun x hx y hy i _=>congrFun (he _ (hb x hx) _ (hb y hy)) i)
  rw [one_mul]
  exact hh.trans (le_mul_of_one_le_right hn.le ha)
 | fix i he =>
  have hh:=h.fix i D hs (by
   intro x hx y hy j hj
   obtain rfl:=mem_singleton.mp hj
   exact he _ (hb _ hx) _ (hb _ hy))
  rw [show N*(r/W*A)=(N*A)*r/W by ring,kM hw,mul_right_comm]
  exact kb hh hr.le
 | rest i he =>
  exact h.erase i D hs (fun _ hx _ hy j hj =>
   he _ (hb _ hx) _ (hb _ hy) j (mem_erase.mp hj).1.symm)
def redSlice (E:Finset α) (X Y:α→ Space F) (N r H d:ℝ):=
 (univ:Finset (Moves F)).filter (fun g =>
  N^2/(r*H)≤((qx E X Y g ∅).card:ℝ) ∧
   ∀ I:Finset ι,I.Nonempty →
     ((qx E X Y g I).card:ℝ) ≤
       moduli F I*(((qx E X Y g ∅).card:ℝ)/d))
lemma qnZ (hn:0 < N) (hr:0 < r) (hw:0 < W)
  (ha:10≤ A) (hh:0 < Z) (hh':Z≤ A) (hu:Ready (kd ι) A W r)
  (hp : ∀ i,W≤(ringChar (F i):ℝ)) (hchar:Function.Injective (fun i=>ringChar (F i)))
  (hd:2*(5:ℝ)^kd ι≤ d) (hd':d≤ A)
  (hx:qaA E X N r W A) (hy:qaA E Y N r W A) :
  ((redSlice E X Y N r Z d).card:ℝ)≤ r*W^((1:ℝ)/100):=by
 refine qjt hu ha hp hchar (hx.caps hn hr hw (by linarith))
  (qfr _ _ hn hr) (hy.caps hn hr hw (by linarith)) (qfr _ _ hn hr) hd hd' ?_
 intro g hg
 obtain ⟨h₁,h₂⟩:=(kc.mp hg).2
 constructor
 ·rw [qfk]
  calc
   _≤ r/Z:=div_le_div_of_nonneg_left hr.le hh hh'
   _=(r/N)^2*(N^2/(r*Z)):=by field_simp
   _≤_:=by gcongr
 ·intro I hi
  rw [qiD,qfk]
  refine (ka (h₂ I hi) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)
abbrev partF (F:ι→ Type*) (J:Finset ι):=fun i:J=>F i
abbrev down (X:α→ Space F) (J:Finset ι):α→ Space (partF F J):=fun x i=>X x i
abbrev pick (g:Moves F) (J:Finset ι):Moves (partF F J):=fun i=>g i
def fit (E:Finset α) (X Y:α→ Space F) (g:Moves F) (J:Finset ι):=
 (E ×ˢ E).filter fun p => ∀ i∈J,g i • X p.1 i=Y p.2 i
lemma qfJ (E:Finset α) (X Y:α→ Space F) (g:Moves F) (J:Finset ι) :
  qx E (down X J) (down Y J) (pick g J) ∅ = fit E X Y g J:=by
 ext p
 rw [qaM,fit,kc]
 simp only [funext_iff,jF,down,pick,Subtype.forall]
lemma qlc (E:Finset α) (X Y:α→ Space F) (g:Moves F)
  (J:Finset ι) (I:Finset J) :
  qx E (down X J) (down Y J) (pick g J) I =
   fit E X Y g (J \ I.image Subtype.val):=by
 ext p
 rw [qx,fit,kc,kc]
 apply and_congr_right
 intro _
 constructor
 ·intro h i hi
  obtain ⟨hi,hi'⟩:=mem_sdiff.mp hi
  exact h ⟨i,hi⟩ (fun he=>hi' (kf Subtype.val he))
 ·intro h i hi
  exact h _ (mem_sdiff.mpr ⟨i.2,by
   intro he
   obtain ⟨j,hj,he⟩:=kg.mp he
   exact hi (Subtype.ext he ▸ hj)⟩)
lemma qfA {k B:ℝ} {D:Finset J} (h:qI E X (D.image Subtype.val) k B) :
  qI E (down X J) D k B:=by
 intro U hu hc
 apply h _ hu
 intro x hx y hy i hi
 obtain ⟨j,hj,rfl⟩:=kg.mp hi
 exact hc _ hx _ hy j hj
lemma qmi (F:ι→ Type*) [∀ i,Field (F i)] (J:Finset ι) (D:Finset J) :
  moduli (partF F J) D=moduli F (D.image Subtype.val):=by
 unfold moduli
 rw [prod_image Subtype.val_injective.injOn]
lemma qmk (F:ι→ Type*) [∀ i,Field (F i)] (J:Finset ι) (D:Finset J) :
  moduli (partF F J) D*moduli F (J \ D.image Subtype.val)=moduli F J:=by
 rw [qmi,kK]
 refine prod_sdiff ?_
 intro i hi
 obtain ⟨j,_,rfl⟩:=kg.mp hi
 exact j.2
lemma qis (F:ι→ Type*) [∀ i,Field (F i)] (hj:i∈J) :
  (ringChar (F i):ℝ)*moduli F (J.erase i)=moduli F J:=mul_prod_erase J (fun i=>(ringChar (F i):ℝ)) hj
structure qcA (E:Finset α) (X:α→ Space F) (N r W B:ℝ):Prop where
 card:(E.card:ℝ)≤ N
 full:qI E X univ r N
 fix : ∀ i,qI E X {i} W (N*B)
 proper : ∀ J:Finset ι,J≠univ→ qI E X J (moduli F J) (N*B)
def width (F:ι→ Type*) [∀ i,Field (F i)] (r B:ℝ) (J:Finset ι):=
 if J=univ then r else moduli F J/B
variable {B:ℝ}
lemma qdJ (F:ι→ Type*) [∀ i,Field (F i)] [∀ i,Fintype (F i)]
  (hr:0 < r) (hB:0 < B) (J:Finset ι):0 < width F r B J:=by
 unfold width; split
 ·exact hr
 ·exact div_pos (vb F _) hB
lemma qpT (hr:r*B≤ moduli F univ) (hB:0 < B) (J:Finset ι) :
  width F r B J*B≤ moduli F J:=by
 by_cases he:J=univ
 · subst J; simpa [width] using hr
 · simp only [width,if_neg he,div_mul_cancel₀ _ hB.ne',le_rfl]
set_option maxHeartbeats 1800000 in
lemma qcA.down (v:qcA E X N r W B) (hN:0 < N)
  (hr:r*B≤ moduli F univ) (hB:0 < B) (h₁:1≤ A) (ha:B≤ A) (J:Finset ι) :
  qaA E (qe.down X J) N (width F r B J) W A:=by
 refine ⟨v.card,qfA ?_,?_,?_⟩
 ·rw [qpF]
  by_cases he:J=univ
  · subst J; simpa [width] using v.full
  rw [width,if_neg he]
  intro D hD hd
  rw [←mul_div_assoc,kL hB]
  exact v.proper J he _ hD hd
 ·intro i
  apply qfA
  rw [image_singleton]
  exact (v.fix _).weaken Subset.rfl le_rfl (ka ha hN.le)
 ·intro i
  apply qfA
  rw [qkN]
  intro D hD hx
  have he:J.erase i.val≠univ:=fun he=>notMem_erase i.val J (he.symm ▸ mem_univ _)
  have hh:=v.proper _ he D hD hx
  have hp:=qaa (F i)
  have ht:=qpT hr hB J
  rw [←qis F i.2] at ht
  have hd:D.card*width F r B J≤ N*(ringChar (F i):ℝ):=by
   apply ky _ hB
   calc
     _=(D.card:ℝ)*(width F r B J*B):=kp _ _ _
     _≤ D.card*((ringChar (F i):ℝ)*moduli F (J.erase i.val)):=
       ka ht (ke _)
     _=D.card*moduli F (J.erase i.val)*(ringChar (F i):ℝ):=by ring
     _≤ N*B*(ringChar (F i):ℝ):=kb hh hp.le
     _=_:=by ring
  exact hd.trans (ka (le_mul_of_one_le_right hp.le h₁) hN.le)
lemma qmj {U:ℝ} (h:1≤ U) (hp : ∀ i,U≤(ringChar (F i):ℝ))
  (hJ:J.Nonempty):U≤ moduli F J:=by
 obtain ⟨i,hi⟩:=hJ
 rw [←qis F hi]
 exact (hp i).trans (le_mul_of_one_le_right (ke _)
  (one_le_prod (fun j _=>h.trans (hp j))))
lemma qdf {U:ℝ} (h:1≤ U) (hp : ∀ i,(ringChar (F i):ℝ)≤ U^2)
  (hJ:2*J.card≤ b):moduli F J≤ U^b:=by
 calc
  _ ≤ ∏ _i∈J,U^2:=prod_le_prod (fun _ _=>ke _) (fun i _=>hp i)
  _=U^(2*J.card):=by rw [prod_const,pow_mul]
  _≤_:=pow_le_pow_right₀ h hJ
end qa.qe
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {J I:Finset ι} {i:ι} {N r d Z:ℝ}
variable {B Q:ℝ}
def rank (E:Finset α) (X Y:α→ Space F) (g:Moves F) (d:ℝ) (J:Finset ι):=
 (fit E X Y g J).card*moduli F J/d^J.card
lemma qnM (hd:1≤ d) (h : ∀ I,rank E X Y g d I≤ rank E X Y g d J)
  (I:Finset J) (hi:I.Nonempty) :
  (qx E (down X J) (down Y J) (pick g J) I).card ≤
   moduli (partF F J) I*(((qx E (down X J) (down Y J) (pick g J) ∅).card:ℝ)/d):=by
 rw [qlc,qfJ]
 let K:=J \ I.image Subtype.val
 have he:K.card+I.card=J.card:=by
  have ht:I.image Subtype.val⊆J:=by
   intro i hi
   obtain ⟨i,_,rfl⟩:=kg.mp hi
   exact i.2
  simpa [kA _ Subtype.val_injective] using card_sdiff_add_card_eq_card ht
 have hd':0 < d:=by linarith
 have hh:=h K
 rw [rank,rank,←qmk F J I,←he,pow_add,
  div_le_div_iff₀ (by positivity) (by positivity)] at hh
 have hp:=vb F K
 have ht:0 < moduli F K*d^K.card:=by positivity
 rw [←mul_div_assoc,kM hd']
 refine kj (ka
  (le_self_pow₀ hd (card_pos.mpr hi).ne') (ke _)) ?_
 apply ky _ ht
 unfold K at *
 linarith only [hh]
lemma qnL (_hn:0 < N) (hr:0 < r) (hz:0 < Z) (hd:1≤ d)
  (h : ∀ I,rank E X Y g d I≤ rank E X Y g d J)
  (hh:N^2/(r*Z)≤(fit E X Y g univ).card) :
  N^2*moduli F univ ≤
   (fit E X Y g J).card*moduli F J*r*(Z*d^kd ι):=by
 have hd':0 < d:=by linarith
 have he:=h univ
 rw [rank,rank,card_univ] at he
 have hp:=vb F J
 have ha:=div_le_self (by positivity:0≤(fit E X Y g J).card*moduli F J)
  (kF hd (n:=J.card))
 have hb:=(kL (by positivity)).mp (he.trans ha)
 have hc:=(kL (by positivity)).mp hh
 linarith only [kb hc (vb F univ).le,
  kb hb (by positivity:0≤ r*Z)]
set_option maxHeartbeats 1800000 in
lemma qka (hE:(E.card:ℝ)≤ N)
  (hn:0 < N) (hr:0 < r) (hz:0 < Z) (hd:1≤ d)
  (hb:Z*d^kd ι < B) (hb':Z*d^kd ι≤ Q)
  (hm:r*B≤ moduli F univ) (hh:N^2/(r*Z)≤(fit E X Y g univ).card) :
  ∃ J:Finset ι,J.Nonempty∧pick g J ∈
   redSlice E (down X J) (down Y J) N (width F r B J) Q d:=by
 obtain ⟨J,_,he⟩:=exists_max_image univ (rank E X Y g d) (univ_nonempty)
 have h:=fun I=>he I (mem_univ _)
 have hl:=qnL hn hr hz hd h hh
 have hd':0 < d:=by linarith
 have h₀:0 < Z*d^kd ι:=by positivity
 have hB:=h₀.trans hb
 have hQ:=h₀.trans_le hb'
 let f:=((fit E X Y g J).card:ℝ)
 have hq:=vb F J
 have ha:N^2*B≤ f*moduli F J*(Z*d^kd ι):=by
  apply ky _ hr
  unfold f
  linarith only [hl,ka hm (sq_nonneg N)]
 refine ⟨J,?_,kc.mpr ⟨mem_univ _,?_,qnM hd h⟩⟩
 ·by_contra! hn'
  subst J
  simp [f,fit,moduli] at ha
  have hh':=kb (kr (ke _) hE 2) h₀.le
  nlinarith only [ha,hh',mul_lt_mul_of_pos_left hb (sq_pos_of_pos hn)]
 ·rw [qfJ,kL (kD (qdJ F hr hB J) hQ)]
  have hf:0≤ f:=ke _
  refine kj ?_ (ka
   (ka hb' (qdJ F hr hB J).le) hf)
  unfold width
  by_cases hJ:J=univ
  ·rw [if_pos hJ]
   apply ky _ hq
   rw [←hJ] at hl
   linarith only [hl]
  ·rw [if_neg hJ]
   unfold f at *
   field_simp
   linarith only [ha]
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E D:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {i:ι} {N r w A d Z:ℝ} {b:ℕ}
variable {B Q:ℝ}
structure Lists (E:Finset α) (N w:ℝ) (L:Finset (Finset (α × α))):Prop where
 sub : ∀ D∈L,D⊆E ×ˢ E
 small : ∀ D∈L,(D.card:ℝ)≤ N^2/w^80
 total : ∑ D∈L,(D.card:ℝ)≤ N^2*w^2
def qdM (E:Finset α) (X Y:α→ Space F) (N r Z w:ℝ):=
 ∃ L,Lists E N w L ∧ ∀ g:Moves F,N^2/(r*Z)≤(fit E X Y g univ).card →
  ∃ D∈L,fit E X Y g univ⊆D
lemma Lists.indexed {β:Type*} [DecidableEq β] (U:Finset β)
  (idx:β→ Finset (α × α))
  (hs : ∀ u∈U,idx u⊆E ×ˢ E) (hb : ∀ u∈U,((idx u).card:ℝ)≤ N^2/w^80)
  (ht : ∑ u∈U,((idx u).card:ℝ)≤ N^2*w^2):Lists E N w (U.image idx):=by
 constructor
 ·intro D hD
  obtain ⟨u,hu,rfl⟩:=kg.mp hD
  exact hs u hu
 ·intro D hD
  obtain ⟨u,hu,rfl⟩:=kg.mp hD
  exact hb u hu
 ·exact (sum_image_le_of_nonneg (fun _ _=>ke _)).trans ht
lemma qed (E:Finset α) (X Y:α→ Space F) (g:Moves F) :
  fit E X Y g univ=qx E X Y g ∅:=by
 ext p
 simp only [fit,kc,qaM,funext_iff,jF,mem_univ,forall_true_left]
structure qbd (E:Finset α) (X Y:α→ Space F)
  (N r Z B Q d w A:ℝ) (b:ℕ):Prop where
 n:0 < N
 pos:0 < r
 test:0 < Z
 high:1≤ B
 price:10≤ A
 large:B≤ A
 wpos:1≤ w
 dim:2*kd ι≤ b
 cheap:B≤ w
 list:(2:ℝ)^kd ι≤ w
 loss:Z*d^kd ι < B
 jd:Z*d^kd ι≤ Q
 fee:Q≤ A
 start:2*(5:ℝ)^kd ι≤ d
 slack:d≤ A
 small:w^100≤ r*B
 big:r*B≤ moduli F univ
 primes : ∀ i,w^100≤(ringChar (F i):ℝ)
 distinct:Function.Injective fun i=>ringChar (F i)
 top:r≤(w^100)^b
 interval:kd ι≥2 → ∀ i,(ringChar (F i):ℝ)≤(w^100)^2
 ready:qeD b A (w^100)
 src:qcA E X N r (w^100) B
 tgt:qcA E Y N r (w^100) B
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {J:Finset ι} {i:ι} {N r w A d Z:ℝ} {b:ℕ}
variable {B Q:ℝ}
namespace qbd
variable (h:qbd E X Y N r Z B Q d w A b)
include h
lemma Bpos:0 < B:=zero_lt_one.trans_le h.high
lemma qeC:0 < w:=zero_lt_one.trans_le h.wpos
lemma base:1≤ w^100:=kF h.wpos
lemma dpos:1≤ d:=by
 linarith [h.start,kF (by norm_num:(1:ℝ)≤5) (n:=kd ι)]
lemma qpU (hJ:J.Nonempty):width F r B J≤(w^100)^b:=by
 by_cases he:J=univ
 · subst J; simpa [width] using h.top
 rw [width,if_neg he]
 have hi:J ⊂ univ:=ssubset_univ_iff.mpr he
 have hj:=card_lt_card hi
 rw [card_univ] at hj
 exact (div_le_self (vb F _).le h.high).trans (qdf h.base
  (h.interval (by have:=card_pos.mpr hJ; omega)) (by have:=h.dim; omega))
lemma qpS (hJ:J.Nonempty):w^80≤ width F r B J:=by
 have he:w^100≤ width F r B J*B:=by
  unfold width
  split
  ·exact h.small
  ·rw [div_mul_cancel₀ _ h.Bpos.ne']
   exact qmj h.base h.primes hJ
 apply ky _ h.Bpos
 refine kj ?_ he
 exact (ka h.cheap (by have:=h.qeC; positivity)).trans
  (by rw [←pow_succ]; exact pow_le_pow_right₀ h.wpos (by decide))
lemma qdw (hJ:J.Nonempty) :
  ((redSlice E (down X J) (down Y J) N (width F r B J) Q d).card:ℝ) ≤
   width F r B J*w:=by
 have hm:kd J≤ kd ι:=by rw [Fintype.card_coe]; exact card_le_univ _
 have hr:=qdJ F h.pos h.Bpos J
 have hu:=h.ready (kd J) (by have:=h.dim; omega) _ hr (h.qpU hJ)
 have hd:2*(5:ℝ)^kd J≤ d:=kj
  (ka (pow_le_pow_right₀ (by norm_num) hm) (by norm_num)) h.start
 have he:Function.Injective (fun i=>ringChar (partF F J i)):=
  fun _ _ hv=>Subtype.ext (h.distinct hv)
 have hg:=qnZ (F:=partF F J) h.n hr (zero_lt_one.trans_le h.base) h.price
  (lt_of_lt_of_le (by have:=h.test; have:=h.dpos; positivity) h.jd)
  h.fee hu (fun i=>h.primes i) he hd h.slack
  (h.src.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
  (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
 rwa [root100 h.qeC] at hg
lemma qhK (J:Finset ι) (g:Moves (partF F J)) :
  ((qx E (down X J) (down Y J) g ∅).card:ℝ)≤ N^2/width F r B J:=
 qhL h.src.card h.n (qdJ F h.pos h.Bpos J)
  (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J).full _ _
lemma qoq (hJ:J.Nonempty) :
  ∑ g∈redSlice E (down X J) (down Y J) N (width F r B J) Q d,
   ((qx E (down X J) (down Y J) g ∅).card:ℝ)≤ N^2*w:=by
 have hr:=qdJ F h.pos h.Bpos J
 refine (sum_le_card_nsmul _ _ _ (fun g _=>h.qhK J g)).trans ?_
 rw [kv]
 refine (kb (h.qdw hJ) (by positivity)).trans ?_
 exact le_of_eq (by field_simp)
end qbd
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E D:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {J I:Finset ι} {i:ι} {N r w A d Z:ℝ} {b:ℕ}
variable {B Q:ℝ}
namespace qbd
variable (h:qbd E X Y N r Z B Q d w A b)
include h
set_option maxHeartbeats 1800000 in
lemma cover:qdM E X Y N r Z w:=by
 let I:=(univ:Finset (Finset ι)).filter Finset.Nonempty
 let R:=fun J=>redSlice E (down X J) (down Y J) N (width F r B J) Q d
 let D:=I.sigma R
 let idx:=fun p:(J:Finset ι) × Moves (partF F J) =>
  qx E (down X p.1) (down Y p.1) p.2 ∅
 refine ⟨D.image idx,Lists.indexed _ _ (fun _ _=>kh _ _) ?_ ?_,?_⟩
 ·rintro ⟨J,g⟩ hg
  have hJ:J.Nonempty:=(kc.mp (mem_sigma.mp hg).1).2
  exact (h.qhK J g).trans (div_le_div_of_nonneg_left
   (sq_nonneg _) (by have:=h.qeC; positivity) (h.qpS hJ))
 ·have hi:(I.card:ℝ)≤ w:=by
   refine kj (ki.mpr (card_le_univ _)) ?_
   simpa only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] using h.list
  unfold D
  rw [sum_sigma]
  have hh (J) (hJ:J∈I):=h.qoq (J:=J) (kc.mp hJ).2
  refine (sum_le_card_nsmul _ _ _ hh).trans ?_
  rw [kv]
  exact (kb hi (by have:=h.qeC; positivity)).trans
   (by apply le_of_eq; ring)
 ·intro g hg
  obtain ⟨J,hJ,hg'⟩:=qka h.src.card h.n h.pos h.test
   h.dpos h.loss h.jd h.big hg
  refine ⟨_,kg.mpr ⟨⟨J,pick g J⟩,mem_sigma.mpr
   ⟨kc.mpr ⟨mem_univ _,hJ⟩,hg'⟩,rfl⟩,?_⟩
  change fit _ _ _ _ _⊆qx _ _ _ _ _
  rw [qfJ]
  exact fun p hp=>kc.mpr ⟨(kc.mp hp).1,fun i _ =>
   (kc.mp hp).2 _ (mem_univ i)⟩
end qbd
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
variable {α:Type*} [DecidableEq α] {E D:Finset α} {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:α→ Space F} {g:Moves F} {i:ι} {N r w A Z:ℝ}
def qbU (E:Finset α) (X Y:α→ Space F) (N r Z w:ℝ)
  (Good:Moves F→ Prop):=
 ∃ L,Lists E N w L ∧ ∀ g:Moves F,Good g →
  N^2/(r*Z)≤(fit E X Y g univ).card → ∃ D∈L,fit E X Y g univ⊆D
lemma qdM.restrict (h:qdM E X Y N r Z w) (Good:Moves F→ Prop) :
  qbU E X Y N r Z w Good:=by
 obtain ⟨D,hD,he⟩:=h
 exact ⟨D,hD,fun _ _=>he _⟩
set_option maxHeartbeats 1800000 in
lemma qpy {K:Type*} [Field K] [Fintype K] [DecidableEq K]
  {X Y:α→ Space (Twin K)} (hn:0 < N) (hr:0 < r) (hw:1≤ w)
  (ha:10≤ A) (hz:0 < Z) (hz':Z≤ A) (hu:Ready 2 A (w^100) r)
  (hp:w^100≤(ringChar K:ℝ)) (hm:w^80≤ r) (ht:r≤ ringChar K*A)
  (hx:qaA E X N r (w^100) A) (hy:qaA E Y N r (w^100) A)
  (hf : ∀ i:Bool,qI E X (univ.erase i) r (N*A)) :
  qbU E X Y N r Z w jb:=by
 let R:=(univ:Finset (Moves (Twin K))).filter fun g =>
  N^2/(r*Z)≤(fit E X Y g univ).card∧jb g
 let idx:=fun g=>qx E X Y g ∅
 have hw':0 < w:=by linarith
 have hR:(R.card:ℝ)≤ r*w:=by
  rw [←root100 hw']
  refine qnU hu ha hp ht (hx.caps hn hr (by positivity) (by linarith))
   (hy.caps hn hr (by positivity) (by linarith)) (fun i=>qkz hn hr (hf i)) ?_
  intro g hg
  obtain ⟨h₁,h₂⟩:=(kc.mp hg).2
  rw [qed] at h₁
  refine ⟨?_,h₂⟩
  rw [qfk]
  calc
   _≤ r/Z:=div_le_div_of_nonneg_left hr.le hz hz'
   _=(r/N)^2*(N^2/(r*Z)):=by field_simp
   _≤_:=by gcongr
 have hh (g):((idx g).card:ℝ)≤ N^2/r:=qhL hx.card hn hr hy.full _ _
 refine ⟨R.image idx,Lists.indexed _ _ (fun _ _=>kh _ _)
  (fun g _=>(hh g).trans (div_le_div_of_nonneg_left
   (sq_nonneg _) (by positivity) hm)) ?_,?_⟩
 ·refine (sum_le_card_nsmul R _ _ (fun g _=>hh g)).trans ?_
  rw [kv]
  calc
   _≤(r*w)*(N^2/r):=by gcongr
   _=N^2*w:=by field_simp
   _≤ N^2*w^2:=by gcongr; nlinarith
 ·intro g he hg
  exact ⟨idx g,kf _ (kc.mpr ⟨mem_univ _,hg,he⟩),
   le_of_eq (qed _ _ _ _)⟩
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {E D A B:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool}
def hit (o:Bool) (A B:Finset ℂ) (g:qb):=
 A.filter fun x=>send o g x∈B
def num (o:Bool) (A B:Finset ℂ) (g:qb):ℝ:=(hit o A B g).card
lemma qej (o:Bool) (A:Finset ℂ) (g:qb) :
  num o A A g=qg.mass o A g:=rfl
lemma jo (o:Bool) (A B:Finset ℂ) (g:qb):0≤ num o A B g:=ke _
lemma jx (ha:A⊆D) (hb:B⊆E) (o:Bool) (g:qb) :
  num o A B g≤ num o D E g:=
 ki.mpr (kk fun _ h=>kc.mpr
  ⟨ha (kc.mp h).1,hb (kc.mp h).2⟩)
lemma qaT (o:Bool) (A B:Finset ℂ) (g:qb) :
  num o A B g=pop (A.image (twist o) ×ˢ B) g:=by
 apply congrArg Nat.cast
 refine card_bij (fun x _=>(twist o x,send o g x)) ?_ ?_ ?_
 ·intro x hx
  exact qr.mpr ⟨kn.mpr
   ⟨kf _ (kc.mp hx).1,(kc.mp hx).2⟩,rfl⟩
 ·exact fun _ _ _ _ he=>(jK o).injective (Prod.mk.inj he).1
 ·rintro ⟨a,b⟩ hab
  obtain ⟨h,h'⟩:=qr.mp hab
  obtain ⟨ha,hb⟩:=kn.mp h
  obtain ⟨x,hx,ha⟩:=kg.mp ha
  change twist o x=a at ha
  change g.act a=b at h'
  subst a b
  exact ⟨x,kc.mpr ⟨hx,hb⟩,rfl⟩
def back (o:Bool) (g:qb):qb:=
 ⟨twist o g.u⁻¹,twist o (-g.u⁻¹*g.v)⟩
lemma qdT (o:Bool) (hg : ‖g.u‖ = 1) : ‖(back o g).u‖ = 1:=by
 simp [back,hg]
lemma qcF (o:Bool) (g:qb) (x:ℂ) :
  send o (back o g) x=qg.inverse o g x:=by
 cases o <;> simp [back,qg.inverse,send,twist,act] <;> ring
lemma qan (o:Bool) (hg : ‖g.u‖ = 1) (x:ℂ):send o (back o g) (send o g x)=x:=by
 rw [qcF,qg.undo o hg]
lemma vU (o:Bool) (hg : ‖g.u‖ = 1) (x:ℂ):send o g (send o (back o g) x)=x:=by
 have he:g.u≠0:=norm_ne_zero_iff.mp (by rw [hg]; norm_num)
 rw [qcF]
 simp [qg.inverse,send,act,he]
lemma qeN (o:Bool) (hu : ∀ g∈G, ‖g.u‖ = 1):Set.InjOn (back o) ↑G:=by
 intro g hg h hh he
 have he' (x):send o h x=send o g x:=by
  have h₁:=qan o (hu g hg) x
  rw [he] at h₁
  exact (congrArg (send o h) h₁.symm).trans (vU _ (hu h hh) _)
 have hv:=he' 0
 have hw:=he' 1
 have hs:twist o 0=0∧twist o 1=1:=by cases o <;> simp [twist]
 simp [send,act,hs] at hv hw
 have he₁:g.u=h.u:=by linear_combination hv - hw
 cases g; cases h; congr; exact hv.symm
lemma qao (o:Bool) (A B:Finset ℂ) (hg : ‖g.u‖ = 1) :
  num o A B (back o g)=num o B A g:=by
 apply congrArg Nat.cast
 apply card_bij' (fun x _=>send o (back o g) x) (fun x _=>send o g x)
 ·intro x hx
  exact kc.mpr ⟨(kc.mp hx).2,by rw [vU _ hg]; exact (kc.mp hx).1⟩
 ·intro x hx
  exact kc.mpr ⟨(kc.mp hx).2,by rw [qan _ hg]; exact (kc.mp hx).1⟩
 ·exact fun _ _=>vU _ hg _
 ·exact fun _ _=>qan _ hg _
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ}
structure Board (P U:Finset ℂ) (C Z w H:ℝ) (o:Bool) (G:Finset qb):Prop where
 sparse:qq C
 one:1≤ C
 base:1024≤ Z
 far:Z^1024≤ w
 room:w^80≤(P.card:ℝ)
 start:w^40≤ H
 sub:U⊆P
 unit : ∀ g∈G, ‖g.u‖ = 1
 lo : ∀ g∈G,H≤ num o U U g
 hi : ∀ g∈G,num o U U g≤ P.card/w^40
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma cp:0 < C:=zero_lt_one.trans_le v.one
lemma zp:0 < Z:=by linarith [v.base]
lemma z1:1≤ Z:=by linarith [v.base]
lemma zw:Z≤ w:=(le_self_pow₀ v.z1 (by decide)).trans v.far
lemma wp:0 < w:=v.zp.trans_le v.zw
lemma w1:1≤ w:=v.z1.trans v.zw
lemma n1:1≤(P.card:ℝ):=(kF v.w1).trans v.room
lemma np:0 < (P.card:ℝ):=zero_lt_one.trans_le v.n1
lemma lpos:0 < L P.card:=lt_of_lt_of_le (by norm_num) (vH v.n1)
lemma hp:0 < H:=(pow_pos v.wp _).trans_le v.start
lemma qae:0 < Local.scale P C:=by
 have:=v.cp; have:=v.lpos; have:=v.np
 unfold Local.scale; positivity
lemma zpow {k:ℕ} (h:k≤1024):Z^k≤ w:=(pow_le_pow_right₀ v.z1 h).trans v.far
lemma reverse:Board P U C Z w H o (G.image (back o)):=by
 refine ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,?_,?_,?_⟩
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=kg.mp hg
  exact qdT _ (v.unit _ hu)
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=kg.mp hg
  rw [qao _ _ _ (v.unit _ hu)]
  exact v.lo _ hu
 ·intro g hg
  obtain ⟨u,hu,rfl⟩:=kg.mp hg
  rw [qao _ _ _ (v.unit _ hu)]
  exact v.hi _ hu
lemma subset {F:Finset qb} (h:F⊆G):Board P U C Z w H o F:=
 ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,fun _ hg=>v.unit _ (h hg),
  fun _ hg=>v.lo _ (h hg),fun _ hg=>v.hi _ (h hg)⟩
lemma qgy:L (pool o P).card≤2*L P.card:=by
 have hh:(P.card:ℝ)≤(pool o P).card:=ki.mpr (kk subset_union_left)
 have hl:=v.n1
 have he:((pool o P).card:ℝ)≤2*P.card:=by exact_mod_cast qdm o P
 unfold L
 rw [two_mul (log _),←log_mul (by positivity) (by positivity)]
 exact log_le_log (by linarith) (by nlinarith)
lemma qeP:1+log (P.card/w^40) - log (w^40)≤4*L P.card:=by
 have hn:=v.np
 have hw:=v.wp
 have hw':=kF v.w1 (n:=40)
 have hh:P.card/w^40≤2*(P.card:ℝ):=
  (div_le_self hn.le hw').trans (by linarith)
 have ht:=log_le_log (by positivity) hh
 change log _≤ L P.card at ht
 linarith [log_nonneg hw',vH v.n1]
lemma qdU:2≤ w^40∧w^40≤ P.card/w^40:=by
 have hw:=v.wp
 exact ⟨(show 2≤ w by linarith [v.base,v.zw]).trans (le_self_pow₀ v.w1 (by decide)),
  (kM (by positivity)).mpr (by rw [←pow_add]; exact v.room)⟩
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E:Finset ℂ} {g:qb} {G:Finset qb} {o:Bool} {C Z w H M:ℝ}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma qef {J:Finset qc} (hJ:J⊆pool o P ×ˢ pool o P)
  (hm:0 < M) (hm':M≤ w^40) (hj:(J.card:ℝ)≤(P.card/M)^2)
  (hg : ∀ g∈G,w^40≤ pop J g∧pop J g≤ P.card/w^40) :
  ∑ g∈G,pop J g^2≤(128*C*L P.card*(P.card/M))*J.card:=by
 obtain ⟨hw,hk⟩:=v.qdU
 have hb:=(v.sparse.band v.cp.le hJ v.unit hw hk hg).1
 have hc:=v.cp
 have hn:=v.np
 have hp:=v.wp
 have hl:=v.lpos
 have h₁:P.card/w^40≤ P.card/M:=div_le_div_of_nonneg_left hn.le hm hm'
 have h₂:(pool o P).card/w^40≤2*(P.card/M):=by
  rw [←mul_div_assoc]
  exact div_le_div₀ (by positivity) (by exact_mod_cast qdm o P) hm hm'
 have h₃ : √(J.card:ℝ)≤ P.card/M:=sqrt_le_iff.mpr ⟨by positivity,hj⟩
 have h₄:P.card/w^40+(pool o P).card/w^40 + √(J.card:ℝ)≤4*(P.card/M):=by
  linarith
 apply hb.trans
 calc
  _≤8*(C*(P.card/w^40+(pool o P).card/w^40 + √(J.card:ℝ))*J.card) *
     (4*L P.card):=ka v.qeP (by positivity)
  _≤8*(C*(4*(P.card/M))*J.card)*(4*L P.card):=by gcongr
  _=_:=by ring
lemma energy : ∑ g∈G,num o U U g^2≤128*Local.scale P C:=by
 let J:=U.image (twist o) ×ˢ U
 have hJ:J⊆pool o P ×ˢ pool o P:=
  product_subset_product (qg.vn _ v.sub) (v.sub.trans subset_union_left)
 have hh:(J.card:ℝ)≤(P.card:ℝ)^2:=by
  unfold J
  rw [card_product,kA _ (jK o).injective,Nat.cast_mul,sq]
  have he:(U.card:ℝ)≤ P.card:=ki.mpr (kk v.sub)
  gcongr
 have hb:=v.qef hJ (by norm_num:(0:ℝ) < 1) (kF v.w1)
  (by rwa [div_one]) (fun g hg=>by
   unfold J
   rw [←qaT]
   exact ⟨v.start.trans (v.lo _ hg),v.hi _ hg⟩)
 simp_rw [qaT]
 apply hb.trans
 have hc:=v.cp; have hl:=v.lpos
 rw [div_one]
 exact kj (ka hh (by positivity))
  (le_of_eq (by unfold Local.scale; ring))
lemma qlN (hE:E⊆U) :
  ∑ g∈G,num o E E g^2≤128*Local.scale P C:=
 kj (kq (fun g _=>kr (jo ..) (jx hE hE o g) _)) v.energy
lemma qcq:(∑ g∈G,num o U U g)*H≤128*Local.scale P C:=by
 rw [sum_mul]
 refine kj (kq ?_) v.energy
 exact fun g hg=>by rw [sq]; exact ka (v.lo g hg) (jo ..)
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ} {L₀:Finset (Finset qc)}
def qaB (o:Bool) (E:Finset ℂ) (J:Finset qc) (g:qb):=
 ∀ x∈hit o E E g,(x,send o g x)∈J
lemma qmy {J:Finset qc} (hJ:J⊆E ×ˢ E)
  (hg:qaB o E J g) :
  pop (J.image (qg.flipX o)) g=num o E E g:=
 qg.qkd hJ hg
lemma Board.qmF (v:Board P U C Z w H o G) (he:E⊆U)
  {J:Finset qc} (hJ:J⊆E ×ˢ E) (hj:(J.card:ℝ)≤(P.card:ℝ)^2/w^80)
  (hg : ∀ g∈G,qaB o E J g∧w^40≤ num o E E g) :
  ∑ g∈G,num o E E g^2≤(128*C*L P.card*(P.card/w^40))*J.card:=by
 let D:=J.image (qg.flipX o)
 have hd:D⊆pool o P ×ˢ pool o P:=qg.qke o
  (hJ.trans (product_subset_product (he.trans v.sub) (he.trans v.sub)))
 have hc:D.card=J.card:=kA _ (qg.qaO _)
 have hh (g) (h:g∈G):pop D g=num o E E g:=qmy hJ (hg g h).1
 rw [←hc,←kB rfl (f:=fun g=>pop D g^2) (fun g h=>congrArg (· ^ 2) (hh g h))]
 refine v.qef hd (pow_pos v.wp _) le_rfl ?_ ?_
 ·rw [hc,div_pow,←pow_mul]
  exact hj
 ·intro g h
  rw [hh _ h]
  exact ⟨(hg _ h).2,(jx he he _ _).trans (v.hi _ h)⟩
lemma Board.lists (v:Board P U C Z w H o G) (he:E⊆U)
  (hL:Lists E P.card w L₀) (hg : ∀ g∈G, ∃ J∈L₀,qaB o E J g)
  (hm : ∀ g∈G,w^40≤ num o E E g) :
  ∑ g∈G,num o E E g^2≤128*Local.scale P C/w^38:=by
 refine kj (qgX (fun g J=>qaB o E J g) (fun _=>sq_nonneg _) hg) ?_
 have hh (J) (hj:J∈L₀):=(v.subset (kh (qaB o E J) _)).qmF he
  (hL.sub _ hj) (hL.small _ hj) (fun g h=>⟨(kc.mp h).2,hm _ (kc.mp h).1⟩)
 refine (kq hh).trans ?_
 rw [←mul_sum]
 have hl:=v.lpos; have hc:=v.cp; have hw:=v.wp
 refine (ka hL.total (by positivity)).trans ?_
 unfold Local.scale
 exact le_of_eq (by field_simp)
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ} {L₀:Finset (Finset qc)}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma light {p:qb→ℝ} {b:ℝ} (hb:0≤ b)
  (hp : ∀ g∈G,p g≤ b*num o U U g) :
  ∑ g∈G,p g≤ b*(128*Local.scale P C/H):=by
 refine (kq hp).trans ?_
 rw [←mul_sum]
 exact ka ((kM v.hp).mpr v.qcq) hb
lemma qjz (he:E⊆U) (hH:w^50≤ H)
  (hL:Lists E P.card w L₀) (hg : ∀ g∈G, ∃ J∈L₀,qaB o E J g) :
  ∑ g∈G,num o E E g^2≤256*Local.scale P C/w^10:=by
 let q:=fun g=>w^40≤ num o E E g
 have hh:=(v.subset (kh q G)).lists he hL
  (fun _ h=>hg _ (kc.mp h).1) (fun _ h=>(kc.mp h).2)
 have hw:=v.wp
 have hb : ∑ g∈G.filter (fun g => ¬q g),num o E E g^2 ≤
   w^40*(128*Local.scale P C/H):=by
  apply (v.subset (kh _ _)).light (by positivity)
  intro g h
  rw [sq]
  exact kJ (le_of_not_ge (kc.mp h).2) (jx he he o g)
   (jo ..) (by positivity)
 rw [←sum_filter_add_sum_filter_not G q]
 refine (ko hh hb).trans ?_
 have hs:=v.qae
 calc
  _≤128*Local.scale P C/w^10+w^40*(128*Local.scale P C/w^50):=by
   gcongr
   ·exact v.w1
   · decide
  _=_:=by field_simp; ring
omit v in
lemma qhp {a b:qb→ℝ} {u t:ℝ} (ha : ∑ g∈G,a g^2≤ u)
  (hb : ∑ g∈G,b g^2≤ t)  :
  (∑ g∈G,a g*b g)^2≤ u*t:=
 (sum_mul_sq_le_sq_mul_sq G a b).trans (kJ ha hb (kE fun _ _=>sq_nonneg _)
  ((kE fun _ _=>sq_nonneg _).trans ha))
end Board
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A B:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ}
def rep (o:Bool) (A B:Finset ℂ) (g:qb):ℝ:=
 if 2≤ num o A B g then num o A B g else 0
lemma qad (o:Bool) (A B:Finset ℂ) (g:qb):0≤ rep o A B g:=by
 unfold rep; split
 ·exact jo ..
 ·exact le_rfl
lemma qgH (o:Bool) (A B:Finset ℂ) (g:qb):rep o A B g≤ num o A B g:=by
 unfold rep; split
 ·exact le_rfl
 ·exact jo ..
lemma qdg (o:Bool) (A B:Finset ℂ) (g:qb) :
  num o A B g≤ rep o A B g+2:=by
 unfold rep; split <;> linarith
def due (o:Bool) (A B:Finset ℂ) (g:qb):=
 charge (A.image (twist o)) B g
lemma qap (o:Bool) (A B:Finset ℂ) (g:qb):0≤ due o A B g:=qfa ..
lemma qcQ (o:Bool) (A B:Finset ℂ) (g:qb) :
  rep o A B g^2=due o A B g * √((A.card:ℝ)*B.card):=by
 rw [due,charge,←qaT,kA _ (jK _).injective,rep]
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
 · simp
lemma Board.qcR (v:Board P U C Z w H o G) (ha:A⊆U) (hb:B⊆U) :
  ∑ g∈G,due o A B g≤64*C*L P.card*(A.card*B.card):=by
 have hh:=v.sparse.qeZ v.cp.le (qg.vn o (ha.trans v.sub))
  ((hb.trans v.sub).trans subset_union_left) v.unit
 rw [kA _ (jK o).injective] at hh
 have hc:=v.cp
 refine hh.trans ?_
 calc
  _≤32*C*(2*L P.card)*((A.card:ℝ)*B.card):=by gcongr; exact v.qgy
  _=_:=by ring
lemma Board.qet (v:Board P U C Z w H o G) (ha:A⊆U) (hb:B⊆U) :
  ∑ g∈G,rep o A B g^2 ≤
   64*C*L P.card*(A.card*B.card)*√((A.card:ℝ)*B.card):=by
 simp_rw [qcQ,←sum_mul]
 exact kb (v.qcR ha hb) (sqrt_nonneg _)
lemma Board.qiG (v:Board P U C Z w H o G) (he:E⊆U) :
  ∑ g∈G,rep o E E g^2≤128*Local.scale P C:=
 (kq fun _ _=>kr (qad ..) (qgH ..) _).trans (v.qlN he)
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {E D A B:Finset ℂ} {g h:qb} {o:Bool}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {x y:ℂ} {a:α} {b:β}
def bin (A:Finset ℂ) (X:ℂ→α) (a:α):=A.filter fun x=>X x=a
def qE (o:Bool) (A B:Finset ℂ) (g:qb) (Y:ℂ→β):=
 ∃ b, ∀ x∈hit o A B g,Y (send o g x)=b
def qbe (o:Bool) (E:Finset ℂ) (g:qb) (X:ℂ→α):=
 ∃ a, ∀ x∈hit o E E g,X x=a
lemma qM (A:Finset ℂ) (X:ℂ→α) (a:α):bin A X a⊆A:=kh _ _
lemma qC:x∈bin A X a ↔ x∈A∧X x=a:=kc
lemma jH (A:Finset ℂ) (X:ℂ→α) :
  ∑ a∈A.image X,((bin A X a).card:ℝ)=A.card:=by
 exact vk (fun x h=>kf X h)
lemma qer (hA:D⊆A) (hB:E⊆B)
  (hh : ∀ x∈hit o A B g,x∈D∧send o g x∈E) :
  rep o A B g=rep o D E g:=by
 have he:hit o A B g=hit o D E g:=by
  apply Subset.antisymm
  ·exact fun _ h=>kc.mpr (hh _ h)
  ·exact fun _ h=>kc.mpr ⟨hA (kc.mp h).1,hB (kc.mp h).2⟩
 simp only [rep,num,he]
 rfl
lemma qE.qes (h:qE o A B g Y) :
  rep o A B g^2 ≤ ∑ b∈B.image Y,rep o A (bin B Y b) g^2:=by
 by_cases he:(hit o A B g).Nonempty
 ·obtain ⟨b,hb⟩:=h
  obtain ⟨x,hx⟩:=he
  have hm:b∈B.image Y:=kg.mpr ⟨_,(kc.mp hx).2,hb _ hx⟩
  rw [qer (D:=A) Subset.rfl (qM B Y b) (fun y hy =>
   ⟨(kc.mp hy).1,qC.mpr ⟨(kc.mp hy).2,hb y hy⟩⟩)]
  exact single_le_sum (f:=fun b=>rep o A (bin B Y b) g^2) (fun _ _=>sq_nonneg _) hm
 ·have hn:rep o A B g=0:=by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
  rw [hn,zero_pow (by decide)]
  exact kE fun _ _=>sq_nonneg _
lemma qlg (hx:qbe o E g X) (hy:qE o E E g Y) :
  rep o E E g^2 ≤
   ∑ a∈E.image X, ∑ b∈E.image Y,rep o (bin E X a) (bin E Y b) g^2:=by
 by_cases he:(hit o E E g).Nonempty
 ·obtain ⟨a,ha⟩:=hx
  obtain ⟨x,hx⟩:=he
  have hm:a∈E.image X:=kg.mpr ⟨_,(kc.mp hx).1,ha _ hx⟩
  rw [qer (qM E X a) (E:=E) Subset.rfl (fun y h =>
   ⟨qC.mpr ⟨(kc.mp h).1,ha y h⟩,(kc.mp h).2⟩)]
  have hf:qE o (bin E X a) E g Y:=by
   obtain ⟨b,hb⟩:=hy
   exact ⟨b,fun _ h=>hb _ (kc.mpr ⟨(qC.mp (kc.mp h).1).1,
     (kc.mp h).2⟩)⟩
  refine kj hf.qes (single_le_sum (f:=fun a => ∑ b∈E.image Y,rep o (bin E X a) (bin E Y b) g^2) (fun _ _=>kE
   (fun _ _=>sq_nonneg _)) hm)
 ·have hn:rep o E E g=0:=by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
  rw [hn,zero_pow (by decide)]
  exact kE fun _ _=>kE fun _ _=>sq_nonneg _
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H M:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {a:α} {b:β}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma size (h:E⊆U):(E.card:ℝ)≤ P.card:=
 ki.mpr (kk (h.trans v.sub))
lemma qek (ha:A⊆U) (he:E⊆U) (hg : ∀ g∈G,qE o A E g Y)
  (_hm:0≤ M)
  (hs : ∑ b∈E.image Y,(bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card)≤ P.card*M) :
  ∑ g∈G,rep o A E g^2≤64*C*L P.card*A.card*P.card*M:=by
 have hc:=v.cp; have hl:=v.lpos
 refine kj (kq (fun g h=>(hg _ h).qes)) ?_
 rw [sum_comm]
 refine (kq (fun b _=>v.qet ha ((qM E Y b).trans he))).trans ?_
 have hh:=ka hs
  (by positivity:0≤64*C*L P.card*(A.card:ℝ))
 rw [mul_sum] at hh
 rw [kp _ (P.card:ℝ) M]
 refine kj ?_ hh
 exact kq fun _ _=>le_of_eq (by ring)
lemma qfK (ha:A⊆U) (he:E⊆U) (hg : ∀ g∈G,qE o A E g Y)
  (_hm:0≤ M) (hs : ∀ b,((bin E Y b).card:ℝ)≤ M) :
  ∑ g∈G,rep o A E g^2≤64*C*L P.card*A.card*P.card*√(A.card*M):=by
 refine v.qek ha he hg (sqrt_nonneg _) ?_
 refine kj ?_ (kb (v.size he) (sqrt_nonneg _))
 rw [←jH E Y,sum_mul]
 exact kq fun b _=>ka
  (sqrt_le_sqrt (ka (hs _) (ke _))) (ke _)
lemma qpB (he:E⊆U) (hg : ∀ g∈G,qbe o E g X∧qE o E E g Y)
  (hm:0≤ M)
  (hx : ∀ a,((bin E X a).card:ℝ)≤ M) (hy : ∀ b,((bin E Y b).card:ℝ)≤ M) :
  ∑ g∈G,rep o E E g^2≤64*C*L P.card*(P.card:ℝ)^2*M:=by
 have hc:=v.cp; have hl:=v.lpos
 refine kj (kq (fun g h=>qlg (hg _ h).1 (hg _ h).2)) ?_
 rw [sum_comm]
 calc
  _ ≤ ∑ a∈E.image X, ∑ b∈E.image Y,
     64*C*L P.card*((bin E X a).card*(bin E Y b).card)*M:=by
   refine kq fun a _ => ?_
   rw [sum_comm]
   refine kq fun b _ => ?_
   refine (v.qet ((qM _ _ _).trans he) ((qM _ _ _).trans he)).trans
     (ka (sqrt_le_iff.mpr ⟨hm,?_⟩) (by positivity))
   rw [sq]
   exact kJ (hx _) (hy _) (ke _) hm
  _=64*C*L P.card*(E.card:ℝ)^2*M:=by
   simp_rw [←sum_mul,←mul_sum,jH]
   rw [←sum_mul,jH]; ring
  _≤_:=by gcongr; exact he.trans v.sub
end Board
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H M:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {Y:ℂ→β} {x:ℂ} {a:α} {b:β}
def pay (P:Finset ℂ) (C:ℝ) (m:ℝ):=C*L P.card*(P.card:ℝ)^2*m
def work (o:Bool) (G:Finset qb) (A E:Finset ℂ):=
 ∑ g∈G,rep o A E g*rep o E E g
def pile (E:Finset ℂ) (Y:ℂ→β) (m Z:ℝ):=
 E.filter fun x=>m/Z^10≤(bin E Y (Y x)).card
lemma qdk (P:Finset ℂ) (C:ℝ):pay P C P.card=Local.scale P C:=by
 unfold pay Local.scale; ring
lemma qnh (E:Finset ℂ) (Y:ℂ→β) (m Z:ℝ) :
  ∑ b∈(E.image Y).filter (fun b=>m/Z^10≤(bin E Y b).card),
   ((bin E Y b).card:ℝ)=(pile E Y m Z).card:=by
 unfold bin pile
 rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
 congr 2
 exact filter_congr fun x hx=>by simp [bin,kf Y hx]
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma qbE (h:0≤ M):0≤ pay P C M:=by
 have:=v.cp; have:=v.lpos
 unfold pay; positivity
lemma qnd {m:ℝ} (h:M≤ m):pay P C M≤ pay P C m:=by
 have:=v.cp; have:=v.lpos
 unfold pay; gcongr
lemma qhs {a b:ℝ}
  (ha : ∑ g∈G,rep o A E g^2≤ a) (hb : ∑ g∈G,rep o E E g^2≤ b)
  (hm:a*b≤(256*pay P C A.card/Z^2)^2) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have:=v.qbE (ke A.card)
 exact le_of_sq_le_sq ((qhp ha hb).trans hm) (by positivity)
set_option maxHeartbeats 1800000 in
lemma qne (he:E⊆U)
  (hb : ∀ b,((bin E Y b).card:ℝ)≤ A.card)
  (hp:((pile E Y A.card Z).card:ℝ)≤ P.card/Z^4) :
  ∑ b∈E.image Y,(bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤
   P.card*(2*(A.card:ℝ)/Z^4):=by
 have hz:=v.zp
 let p:=fun b=>(A.card:ℝ)/Z^10≤(bin E Y b).card
 let u:=fun b=>((bin E Y b).card:ℝ)
 have hh : ∑ b∈(E.image Y).filter p,u b≤ P.card/Z^4:=(qnh ..).le.trans hp
 have hl : ∑ b∈(E.image Y).filter (fun b => ¬p b),u b≤ P.card:=
  (ks (kh _ _) (fun _ _ _=>ke _)).trans
   ((jH ..).le.trans (v.size he))
 rw [←sum_filter_add_sum_filter_not (E.image Y) p]
 calc
  _≤(∑ b∈(E.image Y).filter p,u b)*(A.card:ℝ) +
     (∑ b∈(E.image Y).filter (fun b => ¬p b),u b)*(A.card/Z^5):=by
   rw [sum_mul,sum_mul]
   refine ko (kq fun b _ => ?_) (kq fun b h => ?_)
   · apply ka _ (ke _)
     rw [sqrt_le_iff,sq]
     exact ⟨ke _,ka (hb _) (ke _)⟩
   · apply ka _ (ke _)
     refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
     refine (ka (le_of_not_ge (kc.mp h).2)
       (ke A.card (α:=ℝ))).trans ?_
     exact le_of_eq (by field_simp)
  _≤ P.card/Z^4*A.card+P.card*(A.card/Z^4):=by
   refine ko (kb hh (ke _))
     (kJ hl (div_le_div_of_nonneg_left (ke _) (by positivity)
       (pow_le_pow_right₀ v.z1 (by decide))) (by positivity) (ke _))
  _=_:=by ring
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {a:α} {b:β}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma qoI (ha:A⊆E) (he:E⊆U)
  (hb : ∀ b,((bin E Y b).card:ℝ)≤ A.card)
  (hp:((pile E Y A.card Z).card:ℝ)≤ P.card/Z^4)
  (hg : ∀ g∈G,qE o A E g Y) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have hz:=v.zp; have hc:=v.cp; have hl:=v.lpos; have hn:=v.np
 have hh:=v.qne he hb hp
 refine v.qhs (v.qek (ha.trans he) he hg (by positivity) hh) (v.qiG he) ?_
 unfold Local.scale pay
 calc
  _=(128*(C*L P.card*(P.card:ℝ)^2*A.card)/Z^2)^2:=by field_simp; ring
  _≤_:=by gcongr; norm_num
lemma qmq (he:E⊆U)
  (hx : ∀ a,((bin E X a).card:ℝ)≤ P.card/w^80)
  (hy : ∀ b,((bin E Y b).card:ℝ)≤ P.card/w^80)
  (hg : ∀ g∈G,qbe o E g X∧qE o E E g Y) :
  ∑ g∈G,rep o E E g^2≤64*Local.scale P C/w^80:=by
 have hw:=v.wp
 exact (v.qpB he hg (by positivity) hx hy).trans (le_of_eq (by unfold Local.scale; ring))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma qmr (ha:A⊆E) (he:E⊆U) (hs:(P.card:ℝ)≤ A.card*w^210)
  (hx : ∀ a,((bin E X a).card:ℝ)≤ P.card/w^80)
  (hy : ∀ b,((bin E Y b).card:ℝ)≤ P.card/w^80)
  (hg : ∀ g∈G,qbe o E g X∧qE o E E g Y) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have hz:=v.zp; have hc:=v.cp; have hl:=v.lpos; have hn:=v.np; have hw:=v.wp
 have hh : ∀ g∈G,qE o A E g Y:=by
  intro g h
  obtain ⟨b,hb⟩:=(hg g h).2
  exact ⟨b,fun _ hx=>hb _ (kc.mpr ⟨ha (kc.mp hx).1,(kc.mp hx).2⟩)⟩
 have hq : √(A.card*((P.card:ℝ)/w^80))≤ A.card*w^65:=by
  refine sqrt_le_iff.mpr ⟨kC (ke _) (kI hw.le _),?_⟩
  refine kj (ka (div_le_div_of_nonneg_right hs
   (by positivity:0≤ w^80)) (ke _)) ?_
  exact le_of_eq (by field_simp)
 refine v.qhs (v.qfK (ha.trans he) he hh (by positivity) hy)
  (v.qmq he hx hy hg) ?_
 calc
  _≤(64*C*L P.card*A.card*P.card*(A.card*w^65)) *
     (64*Local.scale P C/w^80):=by have:=v.qae; gcongr
  _=(64*pay P C A.card)^2/w^15:=by unfold Local.scale pay; field_simp
  _≤(256*pay P C A.card)^2/(Z^2)^2:=by
   have:=v.qbE (ke A.card)
   have hf:(Z^2)^2≤ w^15:=by
     rw [←pow_mul]; exact (v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide))
   exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity) hf
  _=_:=(div_pow _ _ _).symm
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {x:ℂ} {a:α} {b:β}
def tax (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:qb):=
 ∑ a∈A.image X, ∑ b∈E.image Y,due o (bin A X a) (bin E Y b) g
lemma qhc (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:qb) :
  0≤ tax o A E X Y g:=
 kE fun _ _=>kE fun _ _=>qap ..
lemma qfC (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (g:qb)
  (σ:α→β) :
  ∑ a∈A.image X,due o (bin A X a) (bin E Y (σ a)) g≤ tax o A E X Y g:=by
 refine kq fun a _ => ?_
 by_cases h:σ a∈E.image Y
 ·exact single_le_sum (f:=fun b=>due o (bin A X a) (bin E Y b) g)
   (fun _ _=>qap ..) h
 ·have hh:bin E Y (σ a) = ∅:=by
   refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
   exact h (kg.mpr ⟨x,(qC.mp hx).1,(qC.mp hx).2⟩)
  have he (D:Finset ℂ):due o D ∅ g=0:=by simp [due,charge]
  rw [hh,he]
  exact kE fun _ _=>qap ..
lemma Board.qhb (v:Board P U C Z w H o G) (ha:A⊆U) (he:E⊆U)
  (X:ℂ→α) (Y:ℂ→β) :
  (∑ g∈G,tax o A E X Y g)≤64*C*L P.card*(P.card:ℝ)^2:=by
 unfold tax
 rw [sum_comm]
 have hc:=v.cp; have hl:=v.lpos
 calc
  _ ≤ ∑ a∈A.image X, ∑ b∈E.image Y,
     64*C*L P.card*((bin A X a).card*(bin E Y b).card):=by
   refine kq fun a _ => ?_
   rw [sum_comm]
   exact kq fun b _=>v.qcR ((qM _ _ _).trans ha) ((qM _ _ _).trans he)
  _=64*C*L P.card*((A.card:ℝ)*E.card):=by
   simp_rw [←mul_sum,jH]
   rw [←sum_mul,jH]
  _≤_:=by
   rw [sq]
   exact ka (kJ (v.size ha) (v.size he)
     (ke _) (ke _)) (by positivity)
def qJ (o:Bool) (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β)
  (g:qb) (σ:α→β):=
 ∀ x∈hit o A E g,Y (send o g x)=σ (X x)
variable {σ:α→β}
lemma qJ.sum (h:qJ o A E X Y g σ) :
  (∑ a∈A.image X,num o (bin A X a) (bin E Y (σ a)) g)=num o A E g:=by
 have hh:(hit o A E g).image X⊆A.image X:=image_mono _ (kh _ _)
 have he (a):hit o (bin A X a) (bin E Y (σ a)) g =
   (hit o A E g).filter fun x=>X x=a:=by
  ext x
  simp only [hit,kc,qC]
  exact ⟨fun h=>⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
   fun ⟨he,hx⟩=>⟨⟨he.1,hx⟩,he.2,(h _ (kc.mpr he)).trans (congrArg _ hx)⟩⟩
 simp only [num,he]
 exact vk (fun _ h=>hh (kf _ h))
def area (A E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (σ:α→β):=
 ∑ a∈A.image X, √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
lemma qJ.sqrt (h:qJ o A E X Y g σ) :
  num o A E g≤2*(A.image X).card + √(tax o A E X Y g*area A E X Y σ):=by
 let p:=fun a=>due o (bin A X a) (bin E Y (σ a)) g
 let q:=fun a => √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
 have hp (a):0≤ p a:=qap ..
 have hq (a):0≤ q a:=sqrt_nonneg _
 have hb (a):num o (bin A X a) (bin E Y (σ a)) g≤2 + √(p a)*√(q a):=by
  rw [←Real.sqrt_mul (hp a)]
  rw [show p a*q a=_ from (qcQ _ _ _ _).symm,sqrt_sq (qad ..),add_comm]
  exact qdg ..
 rw [←h.sum]
 refine (kq (fun a _=>hb a)).trans ?_
 rw [sum_add_distrib,sum_const,kv,kK _ (2:ℝ)]
 apply ko le_rfl
 apply Real.le_sqrt_of_sq_le
 have hh:=sum_mul_sq_le_sq_mul_sq (A.image X) (fun a => √(p a)) (fun a => √(q a))
 simp only [sq_sqrt (hp _),sq_sqrt (hq _)] at hh
 exact hh.trans (kb (qfC o A E X Y g σ) (kE fun _ _=>hq _))
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {E A B:Finset ℂ} {g h:qb} {o:Bool} {Z N r:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β} {x:ℂ} {a:α}
variable {σ:α→β}
def relation (E:Finset ℂ) (X:ℂ→α) (Y:ℂ→β) (σ:α→β):=
 (E ×ˢ E).filter fun p=>σ (X p.1)=Y p.2
lemma qjC (ha:A⊆E) (X:ℂ→α) (Y:ℂ→β) (σ:α→β) :
  area A E X Y σ^2≤(A.image X).card*((relation E X Y σ).card:ℝ):=by
 apply kj sq_sum_le_card_mul_sum_sq
 apply ka _ (ke _)
 have he (a:α) :
   bin A X a ×ˢ bin E Y (σ a)⊆(relation E X Y σ).filter (fun p=>X p.1=a):=by
  intro p hp
  obtain ⟨hx,hy⟩:=kn.mp hp
  obtain ⟨hx,hx'⟩:=qC.mp hx
  obtain ⟨hy,hy'⟩:=qC.mp hy
  exact kc.mpr ⟨kc.mpr ⟨kn.mpr ⟨ha hx,hy⟩,by rw [hx',hy']⟩,hx'⟩
 have hh:=kq (s:=A.image X) (fun a _=>kk (he a))
 rw [sum_card_fiberwise_eq_card_filter] at hh
 have ht:=hh.trans (card_filter_le _ _)
 simp_rw [sq_sqrt (by positivity:0≤((bin A X _).card:ℝ)*(bin E Y _).card)]
 simpa only [card_product,Nat.cast_sum,Nat.cast_mul] using (ki (α:=ℝ)).mpr ht
lemma qJ.cost (h:qJ o A E X Y g σ) (ha:A⊆E)
  (hn:0 < N) (hz:0 < Z) (hr:0 < r)
  (hs:((A.image X).card:ℝ)≤ r*Z^10)
  (ht:((relation E X Y σ).card:ℝ)≤ N^2/(r*Z^200)) :
  num o A E g^2≤4*(r*Z^10)*num o E E g+tax o A E X Y g*(N/Z^95):=by
 have hw:area A E X Y σ≤ N/Z^95:=by
  apply le_of_sq_le_sq _ (by positivity)
  refine (qjC ha X Y σ).trans ((kJ hs ht
   (ke _) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)
 have hn':=jo o A E g
 have hn'':=jx (B:=E) ha Subset.rfl o g
 have hp:=qhc o A E X Y g
 have hq:0≤ area A E X Y σ:=kE fun _ _=>sqrt_nonneg _
 let x:=tax o A E X Y g*area A E X Y σ
 have hh:2*num o A E g * √x≤ num o A E g^2+x:=by
  have he:0≤ x:=kC hp hq
  nlinarith [sq_sqrt he,sq_nonneg (num o A E g-√x)]
 unfold x at hh
 linarith only [ka h.sqrt hn',hh,ka hw hp,
  kJ hs hn'' hn' (by positivity)]
lemma qnf (hr:0 < r) (hz:0 < Z) (hn:0 < N)
  (hm:(E.card:ℝ)≤ N) (X:ℂ→α) :
  (((pile E X (N/r) Z).image X).card:ℝ)≤ r*Z^10:=by
 have he:((pile E X (N/r) Z).image X).card*(N/r/Z^10)≤(E.card:ℝ):=by
  rw [←kv,←sum_const]
  refine kj ?_ (jH E X).le
  refine kj ?_ (ks (image_mono X
   (kh (fun x=>N/r/Z^10≤(bin E X (X x)).card) E))
   (fun _ _ _=>ke _))
  refine kq fun a ha => ?_
  obtain ⟨x,hx,rfl⟩:=kg.mp ha
  exact (kc.mp hx).2
 apply ky _ (show 0 < N/r/Z^10 by positivity)
 exact (he.trans hm).trans (le_of_eq (by field_simp))
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H r:ℝ}
variable {α β:Type*} [DecidableEq α] [DecidableEq β] {X:ℂ→α} {Y:ℂ→β}
namespace Board
variable (v:Board P U C Z w H o G)
include v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma qlT (ha:A⊆E) (he:E⊆U)
  (hr:0 < r) (hH:r*Z^200≤ H)
  (hs:((A.image X).card:ℝ)≤ r*Z^10)
  (h : ∀ g∈G, ∃ σ,qJ o A E X Y g σ ∧
   ((relation E X Y σ).card:ℝ)≤(P.card:ℝ)^2/(r*Z^200)) :
  ∑ g∈G,num o A E g^2≤576*Local.scale P C/Z^95:=by
 have hz:=v.zp; have hc:=v.cp; have hl:=v.lpos; have hn:=v.np
 have hh (g) (hg:g∈G) :
   num o A E g^2≤4*(r*Z^10)*num o U U g+tax o A E X Y g*(P.card/Z^95):=by
  obtain ⟨σ,hg₁,hg₂⟩:=h _ hg
  exact (hg₁.cost ha hn hz hr hs hg₂).trans (ko
   (ka (jx he he _ _) (by positivity)) le_rfl)
 refine (kq hh).trans ?_
 rw [sum_add_distrib,←mul_sum,←sum_mul]
 have ht:=v.qhb (ha.trans he) he X Y
 have hs:=v.qae
 have hm:=((kM v.hp).mpr v.qcq).trans
  (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)
 calc
  _≤4*(r*Z^10)*(128*Local.scale P C/(r*Z^200)) +
     64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^95):=
   ko (ka hm (by positivity))
     (kb ht (by positivity))
  _=512*Local.scale P C/Z^190+64*Local.scale P C/Z^95:=by
   unfold Local.scale; field_simp; ring
  _≤512*Local.scale P C/Z^95+64*Local.scale P C/Z^95:=by
   exact ko (div_le_div_of_nonneg_left (by positivity) (by positivity)
     (pow_le_pow_right₀ v.z1 (by decide))) le_rfl
  _=_:=by ring
lemma qic (ha:A⊆E) (he:E⊆U) (hp:(P.card:ℝ)/Z^4≤ A.card)
  (h : ∑ g∈G,rep o A E g^2≤512*Local.scale P C/Z^12) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have hs:=v.qae; have hz:=v.zp
 have hl:=v.lpos; have hc:=v.cp
 have hh:pay P C P.card/Z^4≤ pay P C A.card:=by
  unfold pay; rw [mul_div_assoc]; gcongr
 rw [qdk] at hh
 refine v.qhs h (v.qiG he) ?_
 calc
  _≤(256*(Local.scale P C/Z^4)/Z^2)^2:=by
   field_simp <;> norm_num
  _≤_:=by gcongr
lemma qlU (ha:A⊆E) (he:E⊆U)
  (hr:0 < r) (hH:r*Z^200≤ H)
  (hp:(P.card:ℝ)/Z^4≤ A.card)
  (hs:((A.image X).card:ℝ)≤ r*Z^10)
  (h : ∀ g∈G, ∃ σ,qJ o A E X Y g σ ∧
   ((relation E X Y σ).card:ℝ)≤(P.card:ℝ)^2/(r*Z^200)) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have hz:=v.zp; have hs':=v.qae
 refine v.qic ha he hp ((kq (fun _ _=>kr
  (qad ..) (qgH ..) 2)).trans ((v.qlT ha he hr hH hs h).trans ?_))
 rw [div_le_div_iff₀ (by positivity:0 < Z^95) (by positivity:0 < Z^12)]
 have hq:576*Z^12≤512*Z^95:=by
  calc
   _≤512*Z*Z^12:=by gcongr; linarith [v.base]
   _=512*Z^13:=by ring
   _≤_:=by gcongr; exact v.z1; norm_num
 linarith [kb hq hs'.le]
end Board
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ} {L₀:Finset (Finset qc)}
def Light (P U E A:Finset ℂ) (Z w H:ℝ):=
 ∀ {C o G}, Board P U C Z w H o G →
  ∑ g∈G,num o A E g*num o E E g≤ pay P C A.card/Z
def qL (o:Bool) (U:Finset ℂ) (g:qb):=
 ‖g.u‖ = 1∧2≤ num o U U g
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma movable (hg:g∈G):qL o U g:=
 ⟨v.unit _ hg,v.qdU.1.trans (v.start.trans (v.lo _ hg))⟩
lemma qln (ha:A⊆E) (he:E⊆U) (hp:(P.card:ℝ)/Z^4≤ A.card)
  (hH:w^50≤ H) (hL:Lists E P.card w L₀)
  (hg : ∀ g∈G, ∃ J∈L₀,qaB o E J g) :
  work o G A E≤256*pay P C A.card/Z^2:=by
 have hs:=v.qae; have hz:=v.zp
 refine v.qic ha he hp ((kq (fun g _=>kr
  (qad ..) ((qgH ..).trans (jx ha (Subset.refl E) o g)) 2)).trans
  ((v.qjz he hH hL hg).trans ?_))
 exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
  ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))
lemma qoc (ha:A⊆E) (he:E⊆U) :
  ∑ g∈G,num o A E g*num o E E g≤ work o G A E+2 * ∑ g∈G,num o U U g:=by
 unfold work
 rw [mul_sum,←sum_add_distrib]
 refine kq fun g _ => ?_
 have h:=jx he he o g
 by_cases hm:2≤ num o E E g
 · calc
   _≤(rep o A E g+2)*num o E E g:=
     kb (qdg ..) (jo ..)
   _≤_:=by rw [add_mul,show rep o E E g=num o E E g by simp [rep,hm]]; gcongr
 ·have hh:=(jx ha (Subset.refl E) o g).trans (le_of_not_ge hm)
  exact (kJ hh h (jo ..) (by norm_num)).trans
   (le_add_of_nonneg_left (kC (qad ..) (qad ..)))
lemma qjT {δ:Type*} {I:Finset δ} (q:qb→δ→ Prop)
  (h : ∀ g∈G, ∃ i∈I,q g i)
  (h' : ∀ i∈I, ∀ {G':Finset qb}, Board P U C Z w H o G' →
   (∀ g∈G',q g i)→ work o G' A E≤256*pay P C A.card/Z^2) :
  work o G A E≤ I.card*(256*pay P C A.card/Z^2):=by
 rw [←kv,←sum_const]
 refine (qgX q (fun _=>kC (qad ..) (qad ..)) h).trans
  (kq fun i hi => ?_)
 exact h' i hi (v.subset (kh _ _)) fun g hg=>(kc.mp hg).2
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H:ℝ}
namespace Board
variable (v:Board P U C Z w H o G)
include v
lemma qgR (q q':qb→ Prop) (h : ∀ g∈G,q g ∨ q' g) {u t:ℝ}
  (hq : ∀ {D}, Board P U C Z w H o D→(∀ g∈D,q g)→ work o D A E≤ u)
  (hq' : ∀ {D}, Board P U C Z w H o D→(∀ g∈D,q' g)→ work o D A E≤ t) :
  work o G A E≤ u+t:=by
 unfold work
 rw [←sum_filter_add_sum_filter_not G q]
 exact ko (hq (v.subset (kh _ _)) fun _ hg=>(kc.mp hg).2)
  (hq' (v.subset (kh _ _)) fun g hg =>
   (h g (kc.mp hg).1).resolve_left (kc.mp hg).2)
lemma cheap (ha:A⊆E) (he:E⊆U) (hH:P.card*Z^2≤ A.card*H)
  (h:work o G A E≤(Z/512)*(256*pay P C A.card/Z^2)) :
  ∑ g∈G,num o A E g*num o E E g≤ pay P C A.card/Z:=by
 have hz:=v.zp; have hh:=v.hp; have hs:=v.qae
 have hC:=v.cp; have hl:=v.lpos
 have hq:Local.scale P C*Z^2≤ pay P C A.card*H:=by
  rw [←qdk]
  unfold pay
  rw [kp,kp (C*L P.card*(P.card:ℝ)^2)]
  exact ka hH (by positivity)
 have hu:=(kM hh).mpr v.qcq
 refine (v.qoc ha he).trans ((ko h
  (ka hu (by norm_num:(0:ℝ)≤2))).trans ?_)
 have he':2*(128*Local.scale P C/H)≤ pay P C A.card/(2*Z):=by
  field_simp
  have he:=ka (show 512*Z≤ Z^2 by nlinarith [v.base]) hs.le
  linarith
 refine (ko le_rfl he').trans ?_
 exact le_of_eq (by field_simp; ring)
lemma qiQ {δ:Type*} {I:Finset δ} (q:qb→δ→ Prop)
  (h : ∀ g∈G, ∃ i∈I,q g i) (hi:(I.card:ℝ)≤ Z/1024)
  (h' : ∀ i∈I, ∀ {G':Finset qb}, Board P U C Z w H o G' →
   (∀ g∈G',q g i)→ work o G' A E≤256*pay P C A.card/Z^2) :
  work o G A E≤(Z/1024)*(256*pay P C A.card/Z^2):=by
 have:=v.qbE (ke A.card)
 exact (v.qjT q h h').trans (kb hi (by positivity))
end Board
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H N r:ℝ} {L₀:Finset (Finset qc)}
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {X Y:ℂ→ Space F} {Good:Moves F→ Prop} {q:qb→ Prop}
def qbR (o:Bool) (E:Finset ℂ) (N Z w:ℝ) (q:qb→ Prop):Prop:=
 ∃ (δ:Type) (_:Fintype δ) (V:δ→ Type) (S T : ∀ i,ℂ→ V i),
  (kd δ:ℝ)≤ Z/1024 ∧
  (∀ i a,((bin E (S i) a).card:ℝ)≤ N/w^80) ∧
  (∀ i a,((bin E (T i) a).card:ℝ)≤ N/w^80) ∧
  ∀ g,q g → ∃ i,qbe o E g (S i)∧qE o E E g (T i)
lemma qbR.bound (hq:qbR o E P.card Z w q)
  (v:Board P U C Z w H o G) (ha:A⊆E) (he:E⊆U)
  (hp:(P.card:ℝ)≤ A.card*w^210)
  (hg : ∀ g∈G,q g) :
  work o G A E≤ Z/1024*(256*pay P C A.card/Z^2):=by
 obtain ⟨δ,inst,V,S,T,hi,hS,hT,h⟩:=hq
 refine v.qiQ (I:=univ)
  (fun g i=>qbe o E g (S i)∧qE o E E g (T i)) ?_
  (by simpa using hi) ?_
 ·simpa only [mem_univ,true_and] using fun g h'=>h g (hg g h')
 ·intro i _ G' v' h'
  exact v'.qmr ha he hp (hS i) (hT i) h'
set_option maxHeartbeats 1800000 in
lemma qbU.estimate (h:qbU E X Y P.card r (Z^200) w Good)
  (v:Board P U C Z w H o G) (ha:A⊆E) (he:E⊆U)
  (hZ:2048≤ Z) (hr:0 < r) (hH:r*Z^200≤ H) (hw:w^50≤ H)
  (hp:(P.card:ℝ)/Z^4≤ A.card)
  (hs:((A.image X).card:ℝ)≤ r*Z^10)
  (hg : ∀ g∈G, ∃ ρ:Moves F,Good ρ∧qJ o E E X Y g (ρ • ·)) :
  work o G A E≤ Z/1024*(256*pay P C A.card/Z^2):=by
 obtain ⟨L₀,hL,hh⟩:=h
 let u:=fun g => ∃ J∈L₀,qaB o E J g
 let t:=fun g => ∃ σ,qJ o A E X Y g σ ∧
  ((relation E X Y σ).card:ℝ)≤(P.card:ℝ)^2/(r*Z^200)
 have hov (g) (h':g∈G):u g ∨ t g:=by
  obtain ⟨ρ,hρ,heq⟩:=hg g h'
  rcases le_total ((P.card:ℝ)^2/(r*Z^200)) ((fit E X Y ρ univ).card:ℝ) with hm|hm
  ·obtain ⟨J,hJ,hsub⟩:=hh ρ hρ hm
   left; refine ⟨J,hJ,fun x hx=>hsub ?_⟩
   rw [qed,qaM]
   exact ⟨kn.mpr (kc.mp hx),(heq x hx).symm⟩
  right; refine ⟨(ρ • ·),fun x hx=>heq x (kc.mpr
   ⟨ha (kc.mp hx).1,(kc.mp hx).2⟩),?_⟩
  rw [qed] at hm
  refine kj (ki.mpr (kk ?_)) hm
  exact fun _ h'=>qaM.mpr (kc.mp h')
 have h1:2≤ Z/1024:=by linarith [hZ]
 have:=v.qbE (ke A.card)
 refine (v.qgR u t hov (fun v' h'=>v'.qln ha he hp hw hL h')
  fun v' h'=>v'.qlU ha he hr hH hp hs h').trans ?_
 rw [←two_mul]
 exact kb h1 (by positivity)
def qht (o:Bool) (U E:Finset ℂ) (X:ℂ→ Space F) (N r Z w:ℝ):Prop:=
 ∃ (Y:ℂ→ Space F) (Good:Moves F→ Prop) (q:qb→ Prop),
  qbU E X Y N r (Z^200) w Good∧qbR o E N Z w q ∧
  ∀ g,qL o U g→ q g ∨ ∃ ρ:Moves F,Good ρ∧qJ o E E X Y g (ρ • ·)
lemma qng (he:E⊆U) (hZ:2048≤ Z) (hr:0 < r)
  (hH:r*Z^200≤ H) (hw:w^50≤ H)
  (hp:(P.card:ℝ)/Z^4≤(pile E X (P.card/r) Z).card)
  (h : ∀ o,qht o U E X P.card r Z w) :
  Light P U E (pile E X (P.card/r) Z) Z w H:=by
 intro C o G v
 let A:=pile E X (P.card/r) Z
 have ha:A⊆E:=kh ..
 have hz:=v.zp
 have hv:P.card*Z^2≤ A.card*H:=by
  calc
   _=((P.card:ℝ)/Z^4)*Z^6:=by field_simp
   _≤(A.card:ℝ)*H:=kJ hp ((v.zpow (by decide)).trans
     ((le_self_pow₀ v.w1 (by decide)).trans hw)) (by positivity) (ke _)
 have hp':(P.card:ℝ)≤ A.card*w^210:=
  ((kL (by positivity:0 < Z^4)).mp hp).trans
   (ka ((v.zpow (by decide)).trans
     (le_self_pow₀ v.w1 (by decide))) (ke _))
 have hs:=qnf hr hz v.np (v.size he) X
 obtain ⟨Y,Good,q,hcov,hex,hg⟩:=h o
 apply v.cheap ha he hv
 rw [←qiR]
 exact v.qgR q _ (fun g hg'=>hg g (v.movable hg'))
  (fun v' hq=>hex.bound v' ha he hp' hq)
  (fun v' hq=>hcov.estimate v' ha he hZ hr hH hw hp hs hq)
variable {τ:Type*} [Fintype τ] {S:τ→ℂ→ Space F}
def qhu (o:Bool) (U E A:Finset ℂ) (S:τ→ℂ→ Space F) (N Z w:ℝ):Prop:=
 ∃ q,qbR o E N Z w q ∧
  ∀ g,qL o U g →
   (q g∧N≤ A.card*w^210) ∨ ∃ i,qE o A E g (S i)
lemma qjK (he:E⊆U) (ha:A⊆E)
  (hH:P.card*Z^2≤ A.card*H) (hi:(kd τ:ℝ)≤ Z/1024)
  (hb : ∀ i a,((bin E (S i) a).card:ℝ)≤ A.card)
  (hp : ∀ i,((pile E (S i) A.card Z).card:ℝ)≤ P.card/Z^4)
  (h : ∀ o,qhu o U E A S P.card Z w) :
  Light P U E A Z w H:=by
 intro C o G v
 obtain ⟨q,hex,hg⟩:=h o
 apply v.cheap ha he hH
 rw [←qiR]
 apply v.qgR (fun g=>q g∧(P.card:ℝ)≤ A.card*w^210)
  (fun g => ∃ i,qE o A E g (S i)) (fun g hg'=>hg g (v.movable hg'))
 ·intro D v' hq
  rcases D.eq_empty_or_nonempty with h0|⟨g,hg⟩
  ·have:=v.qbE (ke A.card); have:=v.zp
   simp only [work,h0,sum_empty]; positivity
  exact hex.bound v' ha he (hq _ hg).2 (fun g h'=>(hq g h').1)
 ·intro D v' hq
  apply v'.qiQ (I:=univ) (fun g i=>qE o A E g (S i))
  ·simpa only [mem_univ,true_and] using hq
  ·simpa using hi
  ·exact fun i _ {_} v'' hh=>v''.qoI ha he (hb i) (hp i) hh
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A B:Finset ℂ} {h:qb} {o:Bool} {Z w H N r:ℝ}
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)]
variable {τ:Type*} [Fintype τ] {S:τ→ℂ→ Space F} {k c:ℝ}
structure Top (E:Finset ℂ) (S:τ→ℂ→ Space F) (N r:ℝ):Prop where
 pos:0 < r
 full : ∀ i,qI E (S i) univ r N
 major : ∃ i A,A⊆E∧qbc (S i) A univ∧(A.card:ℝ)=N/r
lemma qiV (hn:0 < N) (hc:0 < c) (hk:0≤ k)
  (h : ¬ ∀ i,qI E (S i) univ k (N*c)) :
  ∃ r,Top E S N r∧r*c < k:=by
 unfold qI at h
 push Not at h
 obtain ⟨j,D,hD,hj,hbad⟩:=h
 let L:=E.powerset.filter fun A => ∃ i,qbc (S i) A univ
 have hd:D∈L:=kc.mpr ⟨mem_powerset.mpr hD,j,hj⟩
 obtain ⟨A,ha,hmax⟩:=exists_max_image L card ⟨D,hd⟩
 obtain ⟨ha',i,hi⟩:=kc.mp ha
 have hh:N*c < (A.card:ℝ)*k:=
  hbad.trans_le (kb (ki.mpr (hmax D hd)) hk)
 have hp:0 < (A.card:ℝ):=by
  by_contra! h0; exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h0 hk).trans
   (kD hn hc).le)) hh
 refine ⟨N/A.card,⟨by positivity,?_,i,A,mem_powerset.mp ha',hi,by field_simp⟩,?_⟩
 ·intro j B hb heq
  have h1:(B.card:ℝ)≤ A.card:=ki.mpr
   (hmax B (kc.mpr ⟨mem_powerset.mpr hb,j,heq⟩))
  exact (kb h1 (by positivity:0≤ N/A.card)).trans
   (by field_simp; exact le_rfl)
 · rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; rwa [kK k]
def Step (P U E:Finset ℂ) (Z w H:ℝ):=
 ∃ A,A⊆E∧A.Nonempty∧Light P U E A Z w H
lemma Top.card (h:Top E S N r) (i) (a) :
  ((bin E (S i) a).card:ℝ)≤ N/r:=by
 apply (kM h.pos).mpr
 refine h.full i _ (qM ..) ?_
 exact fun _ hx _ hy j _=>congrFun ((qC.mp hx).2.trans (qC.mp hy).2.symm) j
set_option maxHeartbeats 1800000 in
lemma Top.step (h:Top E S P.card r) (hn:0 < (P.card:ℝ))
  (he:E⊆U) (hZ:2048≤ Z) (hw:w^50≤ H)
  (hH:r*Z^200≤ H) (hi:(kd τ:ℝ)≤ Z/1024)
  (hl : ∀ i o,qht o U E (S i) P.card r Z w)
  (hf : ∀ i A,A⊆E→ qbc (S i) A univ→(A.card:ℝ)=P.card/r →
   ∀ o,qhu o U E A S P.card Z w) :
  Step P U E Z w H:=by
 have hz:1≤ Z:=by linarith
 have hr:=h.pos
 by_cases hp : ∃ i,(P.card:ℝ)/Z^4≤(pile E (S i) (P.card/r) Z).card
 ·obtain ⟨i,hp⟩:=hp
  refine ⟨_,kh ..,?_,qng he hZ h.pos hH hw hp (hl i)⟩
  exact card_pos.mp (kw.mp ((by positivity:0 < (P.card:ℝ)/Z^4).trans_le hp))
 push Not at hp
 obtain ⟨i,A,ha,hf',heq⟩:=h.major
 have h₀:0 < (A.card:ℝ):=heq.symm ▸ div_pos hn hr
 refine ⟨A,ha,card_pos.mp (kw.mp h₀),qjK he ha ?_ hi ?_ ?_ (hf i A ha hf' heq)⟩
 ·rw [heq]
  calc
   _≤((P.card:ℝ)/r)*(r*Z^200):=by
     rw [←kp,div_mul_cancel₀ _ hr.ne']
     exact ka (pow_le_pow_right₀ hz (by decide)) hn.le
   _≤_:=ka hH (div_pos hn hr).le
 · rw [heq]; exact h.card
 · rw [heq]; exact fun j=>(hp j).le
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A B:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H R:ℝ}
lemma qmw (hd:D⊆E) (A:Finset ℂ) (o:Bool) (g:qb) :
  num o D D g≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g+num o A E g+num o E A g:=by
 have hh:hit o D D g⊆(hit o (D ∩ (E \ A)) (D ∩ (E \ A)) g ∪ hit o A E g) ∪ hit o E A g:=by
  intro x hx
  obtain ⟨hx,hy⟩:=kc.mp hx
  by_cases h:send o g x∈A
  ·exact mem_union_right _ (kc.mpr ⟨hd hx,h⟩)
  refine mem_union_left _ ?_
  by_cases h':x∈A
  ·exact mem_union_right _ (kc.mpr ⟨h',hd hy⟩)
  exact mem_union_left _ (kc.mpr ⟨mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hd hx,h'⟩⟩,
   mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hd hy,h⟩⟩⟩)
 unfold num
 exact_mod_cast (kk hh).trans ((card_union_le _ _).trans
  (Nat.add_le_add_right (card_union_le _ _) _))
lemma qmx (hd:D⊆E) (A:Finset ℂ) (o:Bool) (g:qb) :
  num o D D g^2≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g^2 +
   2*(num o A E g*num o E E g+num o E A g*num o E E g):=by
 have hh:=qmw hd A o g
 have hk:=jx hd hd o g
 have hl:=jx (inter_subset_left (s₁:=D) (s₂:=E \ A)) (inter_subset_left (s₁:=D) (s₂:=E \ A)) o g
 have hn:=jo o D D g
 have hm:=jo o (D ∩ (E \ A)) (D ∩ (E \ A)) g
 nlinarith [kb hh (add_nonneg hn hm),
  ka (ko hk (hl.trans hk))
   (add_nonneg (jo o A E g) (jo o E A g))]
def qV (P U E B:Finset ℂ) (Z w H:ℝ):=
 B⊆E ∧ ∀ {C o G}, Board P U C Z w H o G → ∀ D⊆E,
  ∑ g∈G,num o D D g^2 ≤ ∑ g∈G,num o (D ∩ B) (D ∩ B) g^2 +
   4*pay P C (E.card - (B.card:ℝ))/Z
lemma Light.reduce (h:Light P U E A Z w H) (ha:A⊆E) :
  qV P U E (E \ A) Z w H:=by
 refine ⟨sdiff_subset,?_⟩
 intro C o G v D hd
 have h1:=h v
 have h2:=h v.reverse
 rw [sum_image (qeN _ v.unit)] at h2
 have h3 : ∑ g∈G,num o E A g*num o E E g≤ pay P C A.card/Z:=by
  refine kj (kq fun g hg => ?_) h2
  rw [qao _ _ _ (v.unit _ hg),qao _ _ _ (v.unit _ hg)]
 refine (kq (fun g (_:g∈G)=>qmx hd A o g)).trans ?_
 rw [sum_add_distrib,←mul_sum,sum_add_distrib]
 have he:(E.card:ℝ) - (E \ A).card=A.card:=by
  rw [sub_eq_iff_eq_add',←Nat.cast_add,card_sdiff_add_card_eq_card ha]
 rw [he,mul_div_assoc]
 linarith
lemma qV.refl:qV P U E E Z w H:=by
 refine ⟨Subset.refl _,?_⟩
 intro C o G v D hd
 simp [inter_eq_left.mpr hd,pay]
lemma qV.trans (h:qV P U E A Z w H) (h':qV P U A B Z w H) :
  qV P U E B Z w H:=by
 refine ⟨h'.1.trans h.1,?_⟩
 intro C o G v D hd
 refine (h.2 v D hd).trans ?_
 have hh:=h'.2 v (D ∩ A) inter_subset_right
 rw [inter_assoc,inter_eq_right.mpr h'.1] at hh
 exact (add_le_add_left hh _).trans_eq (by unfold pay; ring)
lemma qV.raise (h:qV P U E A Z w H) (hw:Z^1024≤ w) (hR:w≤ R) :
  qV P U E A Z R H:=by
 refine ⟨h.1,?_⟩
 intro C o G v D hd
 have hz:=v.zp
 have hp:0 < w:=(pow_pos hz _).trans_le hw
 refine h.2 ⟨v.sparse,v.one,v.base,hw,?_,?_,v.sub,v.unit,v.lo,?_⟩ _ hd
 ·exact (kr hp.le hR _).trans v.room
 ·exact (kr hp.le hR _).trans v.start
 ·exact fun g hg=>(v.hi g hg).trans (div_le_div_of_nonneg_left (ke _)
   (by positivity) (kr hp.le hR _))
lemma qV.saving (h:qV P U E A Z w H) (he:E⊆U) (v:Board P U C Z w H o G) :
  ∑ g∈G,num o (E \ A) (E \ A) g^2≤4*Local.scale P C/Z:=by
 have hh:=h.2 v (E \ A) sdiff_subset
 rw [sdiff_inter_self] at hh
 have h0 (g:qb):num o ∅ ∅ g=0:=by simp [num,hit]
 simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add] at hh
 have hz:=v.zp
 refine hh.trans ?_
 rw [←qdk]
 exact div_le_div_of_nonneg_right (ka (v.qnd
  ((sub_le_self _ (ke _)).trans (v.size he))) (by norm_num)) hz.le
lemma qkV (Q:Finset ℂ→ Prop)
  (h : ∀ D⊆E, ¬ Q D→ Step P U D Z w H) :
  ∃ B,qV P U E B Z w H∧Q B:=by
 induction E using Finset.strongInductionOn with
 | _ E ih =>
  by_cases he:Q E
  ·exact ⟨E,.refl,he⟩
  obtain ⟨A,ha,hne,hl⟩:=h E (Subset.refl _) he
  obtain ⟨B,hb,hQ⟩:=ih (E \ A) (sdiff_ssubset ha hne) fun D hd=>h D (hd.trans sdiff_subset)
  exact ⟨B,(hl.reduce ha).trans hb,hQ⟩
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E:Finset ℂ} {g h:qb} {o:Bool}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {b:Bool} {x y:ℂ}
lemma va (he:E⊆U) (hx:x∈hit o E E g):x∈hit o U U g:=
 kc.mpr ⟨he (kc.mp hx).1,he (kc.mp hx).2⟩
lemma qL.freq (h:qL o U g) (hu:U⊆P):2≤ Spin.freq o P g:=by
 have hh:=h.2.trans (jx hu hu o g)
 rw [qej,qg.mass] at hh
 exact_mod_cast hh
def mult (T:Pair P F) (o:Bool) (g:qb) (b:Bool):F.K:=
 (T b).slope (T (side o b)) g
def tilt (T:Pair P F) (p:Place F.K) (o:Bool) (g:qb) (b:Bool):=
 val p (mult T o g b)
def jg (T:Pair P F) (p:Place F.K) (o:Bool) (g:qb):=
 ∀ b,tilt T p o g b=1
lemma qeh (T:Pair P F) (h:qL o U g) (hu:U⊆P) (b:Bool) :
  mult T o g b*mult T o g (!b)=1:=by
 apply Subtype.ext
 rw [show (↑(1:F.K):ℂ)=1 from rfl]
 unfold mult
 rw [Axis.qbG _ _ _ _ h.1 (h.freq hu)]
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
lemma qhf (T:Pair P F) (p:Place F.K) (h:qL o U g) (hu:U⊆P) (b:Bool) :
  tilt T p o g b*tilt T p o g (!b)=1:=by
 unfold tilt
 rw [←map_mul,qeh T h hu,map_one]
lemma qez (T:Pair P F) (p:Place F.K) (h:qL o U g) (hu:U⊆P) (b:Bool)
  (hx:x∈hit o U U g) (hy:y∈hit o U U g) :
  val p ((T (side o b)).atPt (send o g x) - (T (side o b)).atPt (send o g y)) =
   tilt T p o g b*val p ((T b).atPt x - (T b).atPt y):=by
 rw [Axis.scale _ _ (h.freq hu) (va hu hx) (va hu hy),map_mul]
 rfl
lemma qhd (h:qL o U g) (hu:U⊆P) (ht : ¬ jg T p o g) :
  ∃ b,1 < tilt T p o g b∧tilt T p o g (!b) < 1:=by
 unfold jg at ht
 push Not at ht
 obtain ⟨b,hb⟩:=ht
 have he:=qhf T p h hu b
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
lemma qdr {a c:F.K} (ha:val p a≤1) (hc:val p c≤1) :
  red p (a-c)=red p a - red p c:=by
 rw [eq_sub_iff_add_eq,←qdq ((val p).map_sub_le ha hc) hc,sub_add_cancel]
lemma qL.point (h:qL o U g):(hit o U U g).Nonempty:=
 card_pos.mp (kw.mp (lt_of_lt_of_le (by norm_num) h.2))
set_option maxHeartbeats 1800000 in
lemma qhe (h:qL o U g) (hu:U⊆P) (he:E⊆U)
  (hi:U⊆T.common p P) (ht : ¬ jg T p o g) :
  ∃ b,qbe o E g ((T b).residue p)∧qE o E E g ((T (side o (!b))).residue p):=by
 obtain ⟨b,hb,hb'⟩:=qhd h hu ht
 obtain ⟨y,hy⟩:=h.point
 have hv:=Pair.within hi
 refine ⟨b,⟨(T b).residue p y,?_⟩,(T (side o (!b))).residue p (send o g y),?_⟩
 ·intro x hx
  have hx':=va he hx
  refine (jq (hv b _ (kc.mp hx').1) (hv b _ (kc.mp hy).1)).mpr ?_
  have hq:=(val p).map_sub_le (hv (side o b) _ (kc.mp hx').2)
   (hv (side o b) _ (kc.mp hy).2)
  rw [qez T p h hu b hx' hy] at hq
  by_contra! h0
  have:=mul_le_mul_right h0 (tilt T p o g b)
  rw [mul_one] at this
  exact hb.not_ge (this.trans hq)
 ·intro x hx
  have hx':=va he hx
  refine (jq (hv _ _ (kc.mp hx').2) (hv _ _ (kc.mp hy).2)).mpr ?_
  rw [qez T p h hu (!b) hx' hy]
  have hq:=(val p).map_sub_le (hv (!b) _ (kc.mp hx').1)
   (hv (!b) _ (kc.mp hy).1)
  exact (mul_le_mul_right hq (tilt T p o g (!b))).trans_lt (by rw [mul_one]; exact hb')
lemma jg.affine (ht:jg T p o g) (h:qL o U g) (hu:U⊆P)
  (hi:U⊆T.common p P) (b:Bool) :
  ∃ ρ:Aff1 (Res p),ρ.slope=red p (mult T o g b) ∧
   qJ o U U ((T b).residue p) ((T (side o b)).residue p) g (ρ • ·):=by
 obtain ⟨y,hy⟩:=h.point
 let X:=T b
 let Y:=T (side o b)
 let m:=mult T o g b
 have hm:val p m=1:=ht b
 refine ⟨⟨Units.mk0 _ (qds hm),Y.residue p (send o g y) - red p m*X.residue p y⟩,rfl,?_⟩
 intro x hx
 have hX:=Pair.within hi b
 have hY:=Pair.within hi (side o b)
 have hh:Y.atPt (send o g x) - Y.atPt (send o g y)=m*(X.atPt x - X.atPt y):=
  Axis.scale _ _ (h.freq hu) (va hu hx) (va hu hy)
 have hx':=hX _ (kc.mp hx).1; have hy':=hX _ (kc.mp hy).1
 have hr:=congrArg (red p) hh
 rw [qdr (hY _ (kc.mp hx).2) (hY _ (kc.mp hy).2),
  qac hm.le ((val p).map_sub_le hx' hy'),qdr hx' hy'] at hr
 change red p (Y.atPt (send o g x))=red p m*red p (X.atPt x) +
  (red p (Y.atPt (send o g y)) - red p m*red p (X.atPt y))
 linear_combination hr
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A B:Finset ℂ} {g h:qb} {o:Bool} {Z w R N r M:ℝ}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {b:Bool} {x y:ℂ}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {c:ι→ Bool}
def jf (E:Finset ℂ) (T:Pair P F) (p:Place F.K) (k B:ℝ):=
 ∀ b D,D⊆E→(∀ x∈D, ∀ y∈D,(T b).residue p x=(T b).residue p y) →
  (D.card:ℝ)*k≤ B
lemma jf.sub (h:jf E T p R M) (ha:A⊆E):jf A T p R M:=
 fun b D hd=>h b _ (hd.trans ha)
lemma jf.weaken (h:jf E T p R M) (hr:r≤ R) (hm:M≤ N) :
  jf E T p r N:=
 fun b D hd hx=>(ka hr (ke _)).trans ((h b D hd hx).trans hm)
lemma jf.qeS (h:jf E T p (w^100) (N*Z^500)) (hz:1≤ Z)
  (hw:Z^1024≤ w) (hn:0≤ N) (b:Bool) (a:Res p) :
  ((bin E ((T b).residue p) a).card:ℝ)≤ N/w^80:=by
 have hw':=(kF hz).trans hw
 have hh:=h b _ (qM E ((T b).residue p) a) (fun _ hx _ hy =>
  (qC.mp hx).2.trans (qC.mp hy).2.symm)
 have hs:Z^500≤ w^20:=(pow_le_pow_right₀ hz (by decide)).trans
  (hw.trans (le_self_pow₀ hw' (by decide)))
 apply (kM (by positivity:0 < w^80)).mpr
 apply ky _ (by positivity:0 < w^20)
 rw [kp,←pow_add]
 exact hh.trans (ka hs hn)
abbrev jt (ps:ι→ Place F.K):=fun i=>Res (ps i)
def vec (axes:ι→ Pair P F) (ps:ι→ Place F.K) (c:ι→ Bool) (x:ℂ) :
  Space (jt ps):=fun i=>(axes i (c i)).residue (ps i) x
def turn (o:Bool) (c:ι→ Bool):ι→ Bool:=fun i=>side o (c i)
def qbk (U:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K) (o:Bool)
  (g:qb):=qL o U g ∧ ¬ ∀ i,jg (axes i) (ps i) o g
lemma qoQ (hu:U⊆P) (he:E⊆U) (hz:1≤ Z)
  (hw:Z^1024≤ w) (hn:0≤ N)
  (hc:(kd ι:ℝ)*2≤ Z/1024)
  (hi : ∀ i,U⊆(axes i).common (ps i) P)
  (hs : ∀ i,jf E (axes i) (ps i) (w^100) (N*Z^500)) (o:Bool) :
  qbR o E N Z w (qbk U axes ps o):=by
 refine ⟨ι × Bool,inferInstance,(fun j=>Res (ps j.1)),
  (fun j=>(axes j.1 j.2).residue (ps j.1)),
  (fun j=>(axes j.1 (side o (!j.2))).residue (ps j.1)),?_,
  (fun j=>(hs j.1).qeS hz hw hn j.2),
  (fun j=>(hs j.1).qeS hz hw hn _),?_⟩
 ·simpa using hc
 ·rintro g ⟨hg,hh⟩
  obtain ⟨i,ht⟩:=not_forall.mp hh
  obtain ⟨b,hb⟩:=qhe hg hu he (hi i) ht
  exact ⟨(i,b),hb⟩
lemma qpJ (h:qL o U g) (hu:U⊆P) (he:E⊆U)
  (hi : ∀ i,U⊆(axes i).common (ps i) P)
  (ht : ∀ i,jg (axes i) (ps i) o g) (c:ι→ Bool) :
  ∃ ρ:Moves (jt ps),qJ o E E (vec axes ps c) (vec axes ps (turn o c)) g (ρ • ·):=by
 choose ρ _ hρ using fun i=>(ht i).affine h hu (hi i) (c i)
 exact ⟨ρ,fun x hx=>funext fun i=>hρ i _ (va he hx)⟩
lemma qpK (h:qL o U g) (hu:U⊆P) (he:E⊆U)
  (hi : ∀ i,U⊆(axes i).common (ps i) P) (ha:A⊆E)
  (hc:qbc (vec axes ps c) A univ) :
  ∃ c',qE o A E g (vec axes ps c'):=by
 have hh (i) : ∃ b,qE o A E g ((axes i b).residue (ps i)):=by
  by_cases ht:jg (axes i) (ps i) o g
  ·obtain ⟨ρ,_,hρ⟩:=ht.affine h hu (hi i) (c i)
   refine ⟨side o (c i),?_⟩
   rcases A.eq_empty_or_nonempty with h₀|⟨y,hy⟩
   ·exact ⟨0,by simp [hit,h₀]⟩
   refine ⟨ρ • (vec axes ps c y i),fun x hx => ?_⟩
   have ht':=hρ x (kc.mpr ⟨he (ha (kc.mp hx).1),he (kc.mp hx).2⟩)
   exact ht'.trans (congrArg (ρ • ·) (hc x (kc.mp hx).1 y hy i (mem_univ i)))
  ·obtain ⟨b,_,a,hb⟩:=qhe h hu he (hi i) ht
   exact ⟨_,a,fun x hx=>hb _ (kc.mpr ⟨ha (kc.mp hx).1,(kc.mp hx).2⟩)⟩
 unfold qE at hh
 choose c' a ha' using hh
 exact ⟨c',a,fun _ hx=>funext fun i=>ha' i _ hx⟩
def duplex (T:Pair P F) (p:Place F.K) (c:Bool) (x:ℂ):Space (Twin (Res p)):=
 fun b=>(T (side c b)).residue p x
lemma qoE (o c b:Bool):side o (side c b)=side (side o c) b:=by
 cases o <;> cases c <;> cases b <;> rfl
lemma opposite (c b:Bool):side c (!b) = !(side c b):=by
 cases c <;> cases b <;> rfl
lemma jg.dual (ht:jg T p o g) (h:qL o U g) (hu:U⊆P)
  (he:E⊆U) (hi:U⊆T.common p P) (c:Bool) :
  ∃ ρ:Moves (Twin (Res p)),jb ρ ∧
   qJ o E E (duplex T p c) (duplex T p (side o c)) g (ρ • ·):=by
 choose ρ hs hρ using fun b=>ht.affine h hu hi (side c b)
 refine ⟨ρ,?_,?_⟩
 ·change (ρ false).slope*(ρ true).slope=1
  rw [hs,hs,←qac (ht _).le (ht _).le,
   show side c true = !(side c false) from opposite c false,qeh T h hu,qoa]
 ·intro x hx
  apply funext
  intro b
  have hy:=hρ b _ (va he hx)
  rw [qoE] at hy
  exact hy
lemma qJ.forces {ι:Type} [Fintype ι] {V:ι→ Type}
  {X Y:ℂ→ Space V} {σ:Space V→ Space V} (h:qJ o E E X Y g σ)
  (ha:A⊆E) (hne:A.Nonempty) (hc:qbc X A univ) :
  qE o A E g Y:=by
 obtain ⟨y,hy⟩:=hne
 refine ⟨σ (X y),fun x hx => ?_⟩
 exact (h _ (kc.mpr ⟨ha (kc.mp hx).1,(kc.mp hx).2⟩)).trans
  (congrArg σ (funext fun i=>hc x (kc.mp hx).1 y hy i (mem_univ _)))
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {h:qb} {Z w H N r M:ℝ}
variable {m:ℕ}
structure jn (m:ℕ) (N Z w H M:ℝ):Prop where
 dim:2≤ m
 base:2048≤ Z
 far:Z^1024≤ w
 large:w^100≤ M
 size:M≤ N
 reserve:M*Z^202≤ H
 dims:(m:ℝ)*2≤ Z/1024
 parts:(2:ℝ)^m≤ Z/1024
 weight:(2:ℝ)*5^m≤ Z
 powers:((2:ℝ)*5^m)^m≤ Z
 ready:qeD (2*m) (Z^1024) (w^100)
namespace jn
variable (a:jn m N Z w H M)
include a
lemma z1:1≤ Z:=by linarith [a.base]
lemma zp:0 < Z:=zero_lt_one.trans_le a.z1
lemma zpow {n:ℕ} (h:n≤1024):Z^n≤ w:=
 (pow_le_pow_right₀ a.z1 h).trans a.far
lemma zw:Z≤ w:=(le_self_pow₀ a.z1 (by decide)).trans a.far
lemma w1:1≤ w:=a.z1.trans a.zw
lemma wp:0 < w:=zero_lt_one.trans_le a.w1
lemma mp:0 < M:=(pow_pos a.wp _).trans_le a.large
lemma np:0 < N:=a.mp.trans_le a.size
lemma fee:10≤ Z^1024:=
 kj (by linarith [a.base]:10≤ Z) (le_self_pow₀ a.z1 (by decide))
lemma room:w^80≤ N:=
 (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans a.size)
lemma start:w^50≤ H:=
 (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans
  ((le_mul_of_one_le_right a.mp.le (kF a.z1)).trans a.reserve))
lemma budget (h:r≤ M*Z^2):r*Z^200≤ H:=by
 apply kj (kb h (kI a.zp.le _))
 rw [kp,←pow_add]
 exact a.reserve
lemma qpa (h:r≤ M):r*Z^200≤ H:=
 a.budget (h.trans (le_mul_of_one_le_right a.mp.le (kF a.z1)))
lemma high (h:r≤ w^210):r≤(w^100)^(2*m):=by
 rw [←pow_mul]
 exact h.trans (pow_le_pow_right₀ a.w1 (by have:=a.dim; omega))
lemma defects {ι:Type} [Fintype ι] (h:kd ι≤ m) :
  (kd ι:ℝ)*2≤ Z/1024:=
 (kb (ki.mpr h) (by norm_num:(0:ℝ)≤2)).trans a.dims
lemma qij (hr:0 < r) (h:N/r*w^100≤ N*Z^500):w^100≤ r*Z^500:=by
 have hn:=a.np
 rw [div_mul_eq_mul_div,kL hr,kp] at h
 rw [kK r]
 exact kt h hn
lemma thin (hr:0 < r) (h:w^100≤ r*Z^500):w^80≤ r:=by
 have hw:=a.wp
 apply ky _ (pow_pos hw 20)
 rw [←pow_add]
 exact h.trans (ka ((a.zpow (by decide)).trans
  (le_self_pow₀ a.w1 (by decide))) hr.le)
end jn
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A B:Finset ℂ} {h:qb} {Z w H r M:ℝ}
open qh qa.qk
variable {F:ql} {b:Bool} {x y:ℂ}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {c:ι→ Bool} {m:ℕ}
structure Joint (U E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (m:ℕ) (Z w H M:ℝ):Prop where
 window:jn m P.card Z w H M
 hu:U⊆P
 he:E⊆U
 nonempty:Nonempty ι
 dim:kd ι≤ m
 floor : ∀ i,w^100≤(prime (ps i):ℝ)
 diff:Function.Injective (fun i=>prime (ps i))
 top:2≤ kd ι → ∀ i,(prime (ps i):ℝ)≤ w^200
 integ : ∀ i,U⊆(axes i).common (ps i) P
 single : ∀ i,jf E (axes i) (ps i) (w^100) (P.card*Z^500)
 proper : ∀ c J,J≠univ→ qI E (vec axes ps c) J (moduli (jt ps) J) (P.card*Z^500)
namespace Joint
variable (a:Joint U E axes ps m Z w H M)
include a
lemma qlf (h:Top E (vec axes ps) P.card r):w^100≤ r*Z^500:=by
 obtain ⟨c,A,_,hc,heq⟩:=h.major
 obtain ⟨i⟩:=a.nonempty
 apply a.window.qij h.pos
 rw [←heq]
 exact a.single i (c i) _ ‹A⊆E› (fun x hx y hy=>hc x hx y hy i (mem_univ _))
lemma measures (h:Top E (vec axes ps) P.card r) (c:ι→ Bool) :
  qcA E (vec axes ps c) P.card r (w^100) (Z^500):=by
 refine ⟨ki.mpr (kk (a.he.trans a.hu)),h.full c,?_,a.proper c⟩
 intro i A ha hc
 exact a.single i (c i) _ ha (fun x hx y hy=>hc x hx y hy i (mem_singleton_self _))
set_option maxHeartbeats 1800000 in
lemma cover (h:Top E (vec axes ps) P.card r)
  (hb:r*Z^500≤ moduli (jt ps) univ) (ht:r≤(w^100)^(2*m))
  (c d:ι→ Bool) :
  qdM E (vec axes ps c) (vec axes ps d) P.card r (Z^200) w:=by
 have W:=a.window
 have hz:=W.zp
 have hs:Z^200*((2:ℝ)*5^m)^kd ι≤ Z^300:=by
  calc
   _≤ Z^200*Z:=by
     refine ka ((pow_le_pow_right₀ ?_ a.dim).trans W.powers) (by positivity)
     exact one_le_mul_of_one_le_of_one_le (by norm_num) (kF (by norm_num))
   _=Z^201:=by ring
   _≤_:=pow_le_pow_right₀ W.z1 (by decide)
 letI : ∀ i,Fintype (jt ps i):=fun i=>Fintype.ofFinite _
 apply qbd.cover (A:=Z^1024) (B:=Z^500) (Q:=Z^300) (d:=2*5^m) (b:=2*m)
 refine ⟨W.np,h.pos,by positivity,kF W.z1,W.fee,pow_le_pow_right₀ W.z1 (by decide),
  W.w1,Nat.mul_le_mul_left 2 a.dim,W.zpow (by decide),?_,?_,hs,pow_le_pow_right₀ W.z1 (by decide),
  ?_,W.weight.trans (le_self_pow₀ W.z1 (by decide)),a.qlf h,hb,a.floor,a.diff,ht,?_,
  W.ready,a.measures h c,a.measures h d⟩
 ·exact (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) a.dim).trans
   (W.parts.trans ((by linarith:Z/1024≤ Z).trans W.zw))
 ·exact hs.trans_lt (pow_lt_pow_right₀ (by linarith [W.base]) (by decide))
 ·exact ka (pow_le_pow_right₀ (by norm_num) a.dim) (by norm_num)
 ·intro hh i
  rw [←pow_mul]
  exact a.top hh i
end Joint
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {g h:qb} {o:Bool} {Z w H R N r M:ℝ}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {b:Bool} {x y:ℂ}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {c:ι→ Bool} {m:ℕ}
lemma jn.qkr (a:jn m N Z w H M) (h:kd ι≤ m) :
  (kd (ι→ Bool):ℝ)≤ Z/1024:=by
 rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
 exact (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) h).trans a.parts
set_option maxHeartbeats 1800000 in
lemma Joint.step (a:Joint U E axes ps m Z w H M)
  (hR:0≤ R) (hm:R≤ M) (hq:R≤ moduli (jt ps) univ)
  (ht:R≤(w^100)^(2*m))
  (h : ¬ ∀ c,qI E (vec axes ps c) univ R (P.card*Z^500)) :
  Step P U E Z w H:=by
 let _ : ∀ i,Fintype (jt ps i):=fun i=>Fintype.ofFinite _
 have W:=a.window
 have hz:=W.zp
 obtain ⟨r,hmax,hr⟩:=qiV W.np (by positivity:0 < Z^500) hR h
 have hr':=(le_mul_of_one_le_right hmax.pos.le (kF (n:=500) W.z1)).trans hr.le
 have ex:=qoQ a.hu a.he W.z1 W.far W.np.le (W.defects a.dim) a.integ a.single
 refine Top.step (F:=jt ps) (τ:=ι→ Bool) (S:=vec axes ps) (H:=H) (w:=w) hmax W.np a.he W.base W.start (W.qpa (hr'.trans hm))
  (W.qkr (ι:=ι) a.dim) ?_ ?_
 ·intro i o
  have cov:=a.cover hmax (hr.le.trans hq) (hr'.trans ht) i (turn o i)
  refine ⟨_,(fun _=>True),_,cov.restrict _,ex o,fun g hg => ?_⟩
  by_cases hs : ∀ j,jg (axes j) (ps j) o g
  ·obtain ⟨ρ,hρ⟩:=qpJ hg a.hu a.he a.integ hs i
   exact .inr ⟨ρ,trivial,hρ⟩
  ·exact .inl ⟨hg,hs⟩
 ·exact fun i A ha hi _ o=>⟨_,ex o,fun _ hg => .inr (qpK hg a.hu a.he a.integ ha hi)⟩
lemma jf.qpL (h : ∀ c,qI E
  (vec (fun _:Unit=>T) (fun _=>p) c) univ R N):jf E T p R N:=by
 intro b A ha hh
 exact h (fun _=>b) A ha (fun x hx y hy _ _=>hh _ hx _ hy)
set_option maxHeartbeats 1800000 in
lemma qoH (a:jn m P.card Z w H M)
  (hu:U⊆P) (he:E⊆U) (hi:U⊆T.common p P)
  (hp:w^100≤(prime p:ℝ)) (hs:jf E T p (w^100) (P.card*Z^500))
  (h : ¬ jf E T p (min (prime p:ℝ) (min (w^200) M)) (P.card*Z^500)) :
  Step P U E Z w H:=by
 have h':Joint U E (fun _:Unit=>T) (fun _=>p) m Z w H M:=by
  refine ⟨a,hu,he,inferInstance,by simpa using (show 1≤ m by have:=a.dim; omega),
   fun _=>hp,fun _ _ _=>Subsingleton.elim ..,by simp,fun _=>hi,fun _=>hs,?_⟩
  intro c J hj D hd _
  have h0:J = ∅:=by
   by_contra h'
   obtain ⟨i,hi'⟩:=nonempty_iff_ne_empty.mpr h'
   exact hj (eq_univ_of_forall fun j=>Subsingleton.elim i j ▸ hi')
  rw [h0,moduli,prod_empty,mul_one]
  exact (ki.mpr (kk (hd.trans (he.trans hu)))).trans
   (le_mul_of_one_le_right (ke _) (kF a.z1))
 have hw:=a.wp
 have:=a.mp
 refine h'.step (R:=min (prime p:ℝ) (min (w^200) M)) (by positivity) ((min_le_right _ _).trans (min_le_right ..))
  ?_ ?_ (fun hv=>h (jf.qpL hv))
 ·simpa [moduli,jt,prime] using
   (min_le_left (prime p:ℝ) (min (w^200) M))
 ·exact a.high ((min_le_right _ _).trans ((min_le_left _ _).trans
   (pow_le_pow_right₀ a.w1 (by decide))))
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {h:qb} {Z w H r M:ℝ}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {x y:ℂ}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {c:ι→ Bool} {m:ℕ}
structure qbQ (U E:Finset ℂ) (T:Pair P F) (p:Place F.K)
  (m:ℕ) (Z w H M:ℝ):Prop where
 window:jn m P.card Z w H M
 hu:U⊆P
 he:E⊆U
 floor:w^100≤(prime p:ℝ)
 top:(prime p:ℝ)≤ w^200
 ceiling:(prime p:ℝ)≤ M
 integ:U⊆T.common p P
 single:jf E T p (prime p) (P.card*Z^500)
namespace qbQ
variable (a:qbQ U E T p m Z w H M)
include a
lemma mass (h:Top E (duplex T p) P.card r):w^80≤ r:=by
 obtain ⟨c,A,ha,hc,heq⟩:=h.major
 apply a.window.thin h.pos
 apply a.window.qij h.pos
 rw [←heq]
 exact a.single.weaken a.floor le_rfl (side c false) A ha
  (fun x hx y hy=>hc x hx y hy false (mem_univ _))
lemma short (hr:r≤ prime p*Z^2):r≤ w^210:=by
 refine hr.trans ((kJ a.top (a.window.zpow (by decide)) (sq_nonneg Z)
  (kI a.window.wp.le _)).trans ?_)
 rw [←pow_succ]
 exact pow_le_pow_right₀ a.window.w1 (by decide)
lemma sliced (hr:r≤ prime p*Z^2) (c i:Bool) :
  qI E (duplex T p c) (univ.erase i) r (P.card*Z^1024):=by
 intro D hd heq
 have h:=a.single (side c (!i)) D hd (fun x hx y hy=>heq x hx y hy (!i) (by cases i <;> simp))
 calc
  _≤ D.card*((prime p:ℝ)*Z^2):=ka hr (ke _)
  _≤(P.card*Z^500)*Z^2:=by rw [←kp]; gcongr
  _≤_:=by
   rw [kp,←pow_add]
   exact ka (pow_le_pow_right₀ a.window.z1 (by decide))
     (ke _)
lemma bounds (h:Top E (duplex T p) P.card r) (hr:r≤ prime p*Z^2) (c:Bool) :
  qaA E (duplex T p c) P.card r (w^100) (Z^1024):=by
 refine ⟨ki.mpr (kk (a.he.trans a.hu)),h.full c,?_,?_⟩
 ·intro i D hd hd'
  exact a.single.weaken a.floor (ka
   (pow_le_pow_right₀ a.window.z1 (by decide:500≤1024)) (ke _))
   (side c i) D hd (fun x hx y hy=>hd' x hx y hy i (mem_singleton_self _))
 ·intro i
  let _:=Fintype.ofFinite (Res p)
  apply (a.sliced hr c i).weaken (Subset.refl _) le_rfl
  have hz:=a.window.zp
  exact ka (le_mul_of_one_le_left (by positivity)
   ((kF a.window.w1).trans a.floor)) (ke _)
lemma cover (h:Top E (duplex T p) P.card r) (hr:r≤ prime p*Z^2) (c d:Bool) :
  qbU E (duplex T p c) (duplex T p d) P.card r (Z^200) w jb:=by
 have W:=a.window; have hz:=W.zp
 let _:=Fintype.ofFinite (Res p)
 exact qpy W.np h.pos W.w1 W.fee (by positivity) (pow_le_pow_right₀ W.z1 (by decide))
  (W.ready 2 (by have:=W.dim; omega) _ h.pos (W.high (a.short hr)))
  a.floor (a.mass h) (hr.trans (ka
   (pow_le_pow_right₀ W.z1 (by decide)) (ke _)))
  (a.bounds h hr c) (a.bounds h hr d) (a.sliced hr c)
end qbQ
end qa.qe
end
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A:Finset ℂ} {g h:qb} {o:Bool} {Z w H r M:ℝ}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {b:Bool}
variable {ι:Type} [Fintype ι] [DecidableEq ι] {c:ι→ Bool} {m:ℕ}
def Both (E:Finset ℂ) (T:Pair P F) (p:Place F.K) (Z:ℝ):=
 ∀ c,qI E (duplex T p c) univ (prime p*Z^2) P.card
lemma Both.sub (h:Both E T p Z) (ha:A⊆E):Both A T p Z:=by
 let _:=Fintype.ofFinite (Res p)
 exact fun c=>(h c).sub ha
set_option maxHeartbeats 1800000 in
lemma qbQ.step (a:qbQ U E T p m Z w H M) (h : ¬ Both E T p Z) :
  Step P U E Z w H:=by
 have W:=a.window
 have hz:=W.zp
 let _:=Fintype.ofFinite (Res p)
 have hbad : ¬ ∀ c,qI E (duplex T p c) univ (prime p*Z^2) (P.card*(1:ℝ)):=by
  rw [mul_one]; exact h
 obtain ⟨r,hmax,hr⟩:=qiV W.np zero_lt_one (by positivity) hbad
 rw [mul_one] at hr
 have hH:=W.budget (hr.le.trans (kb a.ceiling (sq_nonneg _)))
 have hi:(kd Bool:ℝ)≤ Z/1024:=by
  rw [Fintype.card_bool,Nat.cast_ofNat]; linarith [W.base]
 let q:=fun o g=>qL o U g ∧ ¬ jg T p o g
 have hex (o):qbR o E P.card Z w (q o):=by
  have hs:=(a.single.weaken a.floor le_rfl).qeS W.z1 W.far W.np.le
  exact ⟨Bool,inferInstance,(fun _=>Res p),(fun b=>(T b).residue p),
   (fun b=>(T (side o (!b))).residue p),hi,hs,(fun _=>hs _),
   fun _ hg=>qhe hg.1 a.hu a.he a.integ hg.2⟩
 refine hmax.step W.np a.he W.base W.start hH hi ?_ ?_
 ·intro i o
  refine ⟨_,_,_,a.cover hmax hr.le i (side o i),hex o,fun g hg => ?_⟩
  by_cases ht:jg T p o g
  ·exact .inr (ht.dual hg a.hu a.he a.integ i)
  ·exact .inl ⟨hg,ht⟩
 ·intro i A ha hc heq o
  refine ⟨_,hex o,fun g hg => ?_⟩
  have hr':=hmax.pos
  by_cases ht:jg T p o g
  ·obtain ⟨ρ,_,hh⟩:=ht.dual hg a.hu a.he a.integ i
   exact .inr ⟨_,hh.forces ha (card_pos.mp (kw.mp
     (heq.symm ▸ div_pos W.np hr'))) hc⟩
  ·refine .inl ⟨⟨hg,ht⟩,?_⟩
   rw [heq]
   exact kj (div_mul_cancel₀ (P.card:ℝ) hr'.ne').symm.le
     (ka (a.short hr.le) (div_pos W.np hr').le)
end qa.qe
end
end
section
section
open Finset Real
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E D A:Finset ℂ} {h:qb} {Z w H R M:ℝ}
open qh qa.qk
variable {F:ql} {p:Place F.K} {T:Pair P F} {b:Bool} {x y:ℂ}
variable {ι:Type} [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {I J K:Finset ι} {m:ℕ} {i:ι} {t:ℝ}
def block (I:Finset ι) (ps:ι→ Place F.K) (w M:ℝ):Finset ι:=
 I.filter fun i=>w^100≤(prime (ps i):ℝ)∧(prime (ps i):ℝ)≤ w^200 ∧
  (prime (ps i):ℝ)≤ M
def prodP (ps:ι→ Place F.K) (J:Finset ι):ℝ:=∏ j∈J,(prime (ps j):ℝ)
def share (T:Pair P F) (p:Place F.K) (D:Finset ℂ):=
 ∃ b, ∀ x∈D, ∀ y∈D,(T b).residue p x=(T b).residue p y
def vv (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (J:Finset ι) (M Z:ℝ):=
 ∀ D⊆E,(∀ i∈J,share (axes i) (ps i) D) →
  (D.card:ℝ)*min (prodP ps J) M≤ P.card*Z^500
def Many (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (I:Finset ι) (m:ℕ) (M Z:ℝ):=
 ∀ J⊆I,J.card≤ m→ Set.InjOn (fun i=>prime (ps i)) ↑J→ vv E axes ps J M Z
lemma vv.sub (h:vv E axes ps J M Z) (ha:A⊆E) :
  vv A axes ps J M Z:=
 fun D hd=>h D (hd.trans ha)
lemma Many.sub (h:Many E axes ps I m M Z) (ha:A⊆E) :
  Many A axes ps I m M Z:=
 fun J hj hc hi=>(h J hj hc hi).sub ha
lemma qep (K:Finset J) :
  prodP ps (K.image Subtype.val)=moduli (jt (fun i:J=>ps i)) K:=by
 unfold prodP
 rw [prod_image Subtype.val_injective.injOn]
 rfl
lemma qgC (ps:ι→ Place F.K) (J:Finset ι) :
  prodP ps J=moduli (jt (fun i:J=>ps i)) univ:=by
 have:=qep (ps:=ps) (univ:Finset J)
 rw [←attach_eq_univ,attach_image_val] at this
 exact this
lemma qlB (h : ∀ c,qI E
  (vec (fun i:J=>axes i) (fun i:J=>ps i) c) univ (min (prodP ps J) M)
   (P.card*Z^500)):vv E axes ps J M Z:=by
 intro D hd hs
 choose c hc using fun i:J=>hs i i.property
 exact h c D hd (fun x hx y hy i _=>hc i x hx y hy)
lemma qoz {K:Finset J} {c:J→ Bool}
  (h:qbc (vec (fun i:J=>axes i) (fun i:J=>ps i) c) D K) :
  ∀ i∈K.image Subtype.val,share (axes i) (ps i) D:=by
 intro i hi
 obtain ⟨j,hj,rfl⟩:=kg.mp hi
 exact ⟨c j,fun x hx y hy=>h x hx y hy j hj⟩
lemma qly (ha:E⊆P) (hz:1≤ Z) :
  vv E axes ps ∅ M Z:=by
 intro D hd _
 have hq:min (prodP ps ∅) M≤1:=by simp [prodP]
 exact (mul_le_of_le_one_right (ke _) hq).trans
  ((ki.mpr (kk (hd.trans ha))).trans
   (le_mul_of_one_le_right (ke _) (kF hz)))
lemma qab (ps:ι→ Place F.K) (J:Finset ι) :
  0 < prodP ps J:=by
 unfold prodP
 apply prod_pos
 intro j _
 let _:=Fintype.ofFinite (Res (ps j))
 exact qf.qaa _
lemma qnF (hf : ¬ vv E axes ps J M Z)
  (h : ∀ K,K ⊂ J→ vv E axes ps K M Z)
  (c:J→ Bool) (D:Finset J) (hd:D≠univ) :
  qI E (vec (fun i:J=>axes i) (fun i:J=>ps i) c) D
   (moduli (jt (fun i:J=>ps i)) D) (P.card*Z^500):=by
 have hs:D.image Subtype.val ⊂ J:=by
  refine ssubset_iff_of_subset ?_ |>.mpr ?_
  ·intro x hx
   obtain ⟨i,_,rfl⟩:=kg.mp hx
   exact i.property
  ·obtain ⟨i,hi⟩:=not_forall.mp (fun hh=>hd (eq_univ_of_forall hh))
   refine ⟨i,i.property,?_⟩
   intro hx
   obtain ⟨j,hj,he⟩:=kg.mp hx
   exact hi ((Subtype.ext he:j=i) ▸ hj)
 have hh:=h _ hs
 rw [←qep]
 have hp:prodP ps (D.image Subtype.val)≤ M:=by
  by_contra! hb
  apply hf
  intro A ha hm
  have hq:=hh A ha (fun i hi=>hm i (hs.1 hi))
  rw [min_eq_right hb.le] at hq
  exact (ka (min_le_right _ M) (ke _)).trans hq
 intro A ha hc
 simpa only [min_eq_left hp] using hh A ha (qoz hc)
lemma qlY (h : ¬ Many E axes ps I m M Z) :
  ∃ J⊆I,J.card≤ m∧Set.InjOn (fun i=>prime (ps i)) ↑J ∧
   (¬ vv E axes ps J M Z) ∧ ∀ K,K ⊂ J→ vv E axes ps K M Z:=by
 unfold Many at h
 push Not at h
 obtain ⟨J,hj,hc,hi,hf⟩:=h
 induction J using Finset.strongInductionOn with
 | _ J ih =>
  by_cases h : ∀ K,K ⊂ J→ vv E axes ps K M Z
  ·exact ⟨J,hj,hc,hi,hf,h⟩
  push Not at h
  obtain ⟨K,hk,hh⟩:=h
  exact ih K hk (hk.1.trans hj) ((kk hk.1).trans hc) (hi.mono hk.1) hh
def qcz (U:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K) (I:Finset ι):=
 ∀ i∈I,U⊆(axes i).common (ps i) P
def qT (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K) (I:Finset ι)
  (R Z:ℝ):=∀ i∈I,jf E (axes i) (ps i) (min (prime (ps i):ℝ) R) (P.card*Z^500)
structure qaG (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K) (I:Finset ι)
  (m:ℕ) (M Z:ℝ):Prop where
 many:Many E axes ps I m M Z
 both : ∀ i∈I,Both E (axes i) (ps i) Z
lemma qaG.sub (h:qaG E axes ps I m M Z) (ha:A⊆E) :
  qaG A axes ps I m M Z:=
 ⟨h.many.sub ha,fun _ hi=>(h.both _ hi).sub ha⟩
lemma qT.sub (h:qT E axes ps I R Z) (ha:A⊆E) :
  qT A axes ps I R Z:=fun _ hi=>(h _ hi).sub ha
lemma qT.here (h:qT E axes ps I (w^100) Z) (hi:i∈block I ps w M) :
  jf E (axes i) (ps i) (w^100) (P.card*Z^500):=by
 obtain ⟨hi,hp,_⟩:=kc.mp hi
 simpa only [min_eq_right hp] using h i hi
lemma qT.next (h:qT E axes ps I (min (w^200) M) Z) (hi:i∈block I ps w M) :
  jf E (axes i) (ps i) (prime (ps i)) (P.card*Z^500):=by
 obtain ⟨hi,_,hp,hm⟩:=kc.mp hi
 simpa only [min_eq_left (le_min hp hm)] using h i hi
lemma qT.mono (h:qT E axes ps I R Z) (ht:t≤ R) :
  qT E axes ps I t Z:=
 fun i hi=>(h i hi).weaken (min_le_min le_rfl ht) le_rfl
set_option maxHeartbeats 1800000 in
lemma qmb (a:jn m P.card Z w H M)
  (hu:U⊆P) (he:E⊆U) (hi:qcz U axes ps I)
  (hs:qT E axes ps I (w^100) Z)
  (h : ¬ Many E axes ps (block I ps w M) m M Z):Step P U E Z w H:=by
 obtain ⟨J,hj,hc,hd,hf,hp⟩:=qlY h
 have hj' (i:J):=kc.mp (hj i.property)
 have hn:J.Nonempty:=nonempty_iff_ne_empty.mpr (fun h0 =>
  hf (h0.symm ▸ qly (he.trans hu) a.z1))
 have hJ:Joint U E (fun i:J=>axes i) (fun i:J=>ps i) m Z w H M:=
  ⟨a,hu,he,hn.to_subtype,by simpa using hc,fun i=>(hj' i).2.1,
   fun i j heq=>Subtype.ext (hd i.property j.property heq),
   fun _ i=>(hj' i).2.2.1,fun i=>hi i (hj' i).1,fun i=>hs.here (hj i.property),
   qnF hf hp⟩
 have hq:min (prodP ps J) M≤ moduli (jt (fun i:J=>ps i)) univ:=
  (min_le_left _ _).trans_eq (qgC ps J)
 have hm:=a.mp; have hq':=qab ps J
 refine hJ.step (by positivity) (min_le_right ..) hq ?_ (fun h=>hf (qlB h))
 let _ : ∀ i:J,Fintype (Res (ps i)):=fun i=>Fintype.ofFinite _
 apply hq.trans
 apply qdf (kF a.w1)
 ·intro i
  rw [←pow_mul]
  exact (hj' i).2.2.1
 ·simpa using hc
lemma qjs (a:jn m P.card Z w H M)
  (hu:U⊆P) (he:E⊆U) (hi:qcz U axes ps I)
  (hs:qT E axes ps I (w^100) Z)
  (h : ¬ qT E axes ps I (min (w^200) M) Z):Step P U E Z w H:=by
 unfold qT at h
 push Not at h
 obtain ⟨i,hi',hf⟩:=h
 have hb:=hs i hi'
 by_cases hp:w^100≤(prime (ps i):ℝ)
 ·rw [min_eq_right hp] at hb
  exact qoH a hu he (hi i hi') hp hb hf
 ·rw [min_eq_left (le_of_not_ge hp)] at hb
  exact (hf (hb.weaken (min_le_left ..) le_rfl)).elim
lemma qmW (a:jn m P.card Z w H M)
  (hu:U⊆P) (he:E⊆U) (hi:qcz U axes ps I)
  (hs:qT E axes ps I (min (w^200) M) Z)
  (h : ¬ qaG E axes ps (block I ps w M) m M Z):Step P U E Z w H:=by
 by_cases hh:Many E axes ps (block I ps w M) m M Z
 ·have h' : ¬ ∀ i∈block I ps w M,Both E (axes i) (ps i) Z:=fun hb=>h ⟨hh,hb⟩
  push Not at h'
  obtain ⟨i,hj,hf⟩:=h'
  obtain ⟨hi',hp,ht,hm⟩:=kc.mp hj
  exact qbQ.step ⟨a,hu,he,hp,ht,hm,hi i hi',hs.next hj⟩ hf
 ·exact qmb a hu he hi (hs.mono (le_min
   (pow_le_pow_right₀ a.w1 (by decide)) a.large)) hh
lemma advance (a:jn m P.card Z w H M)
  (hu:U⊆P) (he:E⊆U) (hi:qcz U axes ps I)
  (hs:qT E axes ps I (w^100) Z) :
  ∃ A,qV P U E A Z w H∧qT A axes ps I (min (w^200) M) Z ∧
   qaG A axes ps (block I ps w M) m M Z:=by
 apply qkV
 intro D hd hf
 by_cases hh:qT D axes ps I (min (w^200) M) Z
 ·exact qmW a hu (hd.trans he) hi hh (fun hh'=>hf ⟨hh,hh'⟩)
 exact qjs a hu (hd.trans he) hi (hs.sub hd) hh
lemma qoW {J₀:ℝ} (h:qcB P U I ps axes J₀) (he:E⊆U)
  (hz:1≤ Z) (hr:0≤ R) (hh:R≤ J₀) :
  qT E axes ps I R Z:=by
 intro i hi b A ha hx
 rcases A.eq_empty_or_nonempty with h0|⟨x,hx'⟩
 · simp only [h0,card_empty,Nat.cast_zero,zero_mul]; positivity
 have h':=h.diffuse i hi b ((axes i b).residue (ps i) x)
 have hsub:A⊆U.filter (fun y=>(axes i b).residue (ps i) y =
   (axes i b).residue (ps i) x):=
  fun y hy=>kc.mpr ⟨he (ha hy),hx _ hy _ hx'⟩
 exact (kJ (ki.mpr (kk hsub)) ((min_le_right ..).trans hh)
  (le_min (ke _) hr) (ke _)).trans
   (h'.le.trans (le_mul_of_one_le_right (ke _) (kF hz)))
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U E A B:Finset ℂ} {g h:qb} {G:Finset qb} {o:Bool} {C Z w H N M:ℝ}
open qh qa.qk
variable {F:ql} {x y:ℂ}
variable {ι:Type} [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {I K:Finset ι} {m:ℕ} {i:ι}
variable {u v:ℝ} {k l:ℕ} {live:Finset ℝ}
def qcC (m:ℕ) (N Z u H M:ℝ):=
 jn m N Z u H M ∧ ∀ w,u≤ w→ w^100≤ M→ jn m N Z w H M
lemma qpV (m:ℕ) (hm:2≤ m) :
  ∃ a:ℕ,1024≤ a ∧ ∀ Z N H M:ℝ,
   2048≤ Z→(m:ℝ)*2≤ Z/1024→(2:ℝ)^m≤ Z/1024 →
   (2:ℝ)*5^m≤ Z→((2:ℝ)*5^m)^m≤ Z→(10:ℝ)^(2*(2*m))≤ Z →
   (Z^a)^100≤ M→ M≤ N→ M*Z^202≤ H→ qcC m N Z (Z^a) H M:=by
 obtain ⟨e,he⟩:=qjr (2*m)
 let a:=1024*(e+1)
 have ha:1024≤ a:=by unfold a; omega
 refine ⟨a,ha,?_⟩
 intro Z N H M hz hd hparts hr hpow hf hl hs hH
 have hz':1≤ Z:=by linarith
 have hv:=le_self_pow₀ hz' (by decide:(1024:ℕ)≠0)
 have hw (w:ℝ) (hw:Z^a≤ w) (hb:w^100≤ M):jn m N Z w H M:=by
  have h1:=(kF hz').trans hw
  refine ⟨hm,hz,(pow_le_pow_right₀ hz' ha).trans hw,hb,hs,hH,hd,hparts,hr,hpow,
   he _ _ (by linarith) ?_ (hf.trans hv) (by positivity) ?_⟩
  · push_cast; linarith
  ·rw [←pow_mul]
   exact (pow_le_pow_right₀ hz' (by unfold a; omega)).trans
     (hw.trans (le_self_pow₀ h1 (by decide)))
 exact ⟨hw _ le_rfl hl,hw⟩
structure vQ (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (I:Finset ι) (m:ℕ) (M Z w:ℝ) (live:Finset ℝ):Prop where
 prefix_cap:qT E axes ps I (min (w^100) M) Z
 active : ∀ v∈live,1≤ v∧qaG E axes ps (block I ps v M) m M Z
 pending : ∀ i∈I,(∀ v∈live,i ∉ block I ps v M)→ min (w^100) M≤(prime (ps i):ℝ)
lemma vQ.next (h:vQ E axes ps I m M Z w live) (a:jn m P.card Z w H M)
  (ha:A⊆E) (hp:qT A axes ps I (min (w^200) M) Z)
  (hb:qaG A axes ps (block I ps w M) m M Z) :
  vQ A axes ps I m M Z (w^2) (insert w live):=by
 have he:(w^2)^100=w^200:=by rw [←pow_mul]
 refine ⟨by rwa [he],?_,?_⟩
 ·intro v hv
  rcases mem_insert.mp hv with rfl|hv
  ·exact ⟨a.w1,hb⟩
  ·exact ⟨(h.active v hv).1,(h.active v hv).2.sub ha⟩
 ·intro i hi hh
  have hl:=h.pending i hi (fun v hv=>hh _ (mem_insert_of_mem hv))
  rw [min_eq_left a.large] at hl
  rw [he]
  by_contra! ht
  exact hh _ (mem_insert_self _ _) (kc.mpr ⟨hi,hl,
   (lt_min_iff.mp ht).1.le,(lt_min_iff.mp ht).2.le⟩)
structure Piece where
 sideA:Finset ℂ
 rest:Finset ℂ
 mark:ℝ
 used:Finset ℝ
def Piece.meets (j:Piece) (x y:ℂ):=x∈j.sideA∧y∈j.rest
structure qjn (U:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (I:Finset ι) (m k:ℕ) (M Z H:ℝ) (j:Piece):Prop where
 sub:j.rest⊆U
 side:j.sideA⊆j.rest
 count:j.used.card≤ k
 done:vQ j.rest axes ps I m M Z j.mark j.used
 loss:j.mark^100 < M→ jn m P.card Z j.mark H M ∧
  ∀ {C o G}, Board P U C Z j.mark H o G →
   ∑ g∈G,num o j.sideA j.sideA g^2≤4*Local.scale P C/Z
structure qaj (U E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (I:Finset ι) (m k:ℕ) (M Z H:ℝ) (S:Finset Piece):Prop where
 valid : ∀ j∈S,qjn U axes ps I m k M Z H j
 cover : ∀ x∈E, ∀ y∈E, ∃ j∈S,j.meets x y ∨ j.meets y x
lemma qaj.cons {S:Finset Piece} (h:qaj U A axes ps I m k M Z H S)
  (he:E⊆U) (hr:qV P U E A Z w H) (a:jn m P.card Z w H M)
  (hk:live.card≤ k) (hd:vQ E axes ps I m M Z w live) :
  qaj U E axes ps I m k M Z H (insert ⟨E \ A,E,w,live⟩ S):=by
 constructor
 ·intro j hj
  rcases mem_insert.mp hj with rfl|hj
  ·exact ⟨he,sdiff_subset,hk,hd,fun _=>⟨a,fun v=>hr.saving he v⟩⟩
  exact h.valid _ hj
 ·intro x hx y hy
  by_cases h₁:x∈A
  ·by_cases h₂:y∈A
   · obtain ⟨j,hj,hh⟩:=h.cover x h₁ y h₂
     exact ⟨j,mem_insert_of_mem hj,hh⟩
   exact ⟨_,mem_insert_self _ _,.inr ⟨mem_sdiff.mpr ⟨hy,h₂⟩,hx⟩⟩
  exact ⟨_,mem_insert_self _ _,.inl ⟨mem_sdiff.mpr ⟨hx,h₁⟩,hy⟩⟩
lemma qaj.finish (he:E⊆U) (hw:M≤ w^100)
  (hk:live.card≤ k) (hd:vQ E axes ps I m M Z w live) :
  qaj U E axes ps I m k M Z H {⟨E,E,w,live⟩}:=by
 constructor
 ·intro j hj
  obtain rfl:=mem_singleton.mp hj
  exact ⟨he,Subset.refl _,hk,hd,fun h=>(hw.not_gt h).elim⟩
 ·exact fun _ hx _ hy=>⟨_,mem_singleton_self _,.inl ⟨hx,hy⟩⟩
def qdL (E:Finset ℂ) (axes:ι→ Pair P F) (ps:ι→ Place F.K)
  (I:Finset ι) (m k:ℕ) (M Z:ℝ):=
 qT E axes ps I M Z ∧ ∃ live:Finset ℝ,live.card≤ k ∧
  (∀ v∈live,1≤ v∧qaG E axes ps (block I ps v M) m M Z) ∧
  ∀ i∈I,(prime (ps i):ℝ) < M → ∃ v∈live,i∈block I ps v M
lemma vQ.finish (h:vQ E axes ps I m M Z w live)
  (hw:M≤ w^100) (hk:live.card≤ k):qdL E axes ps I m k M Z:=by
 refine ⟨by simpa only [min_eq_right hw] using h.prefix_cap,live,hk,h.active,?_⟩
 intro i hi hp
 by_contra! h'
 have hl:=h.pending _ hi h'
 rw [min_eq_right hw] at hl
 exact hp.not_ge hl
set_option maxHeartbeats 1800000 in
lemma qoj (a:qcC m P.card Z u H M) (hu:U⊆P)
  (hi:qcz U axes ps I) (he:E⊆U) (hd:vQ E axes ps I m M Z w live)
  (hw:u≤ w) (hk:live.card+l≤ k) (hl:M≤(w^100)^(2^l)) :
  ∃ S B,S.card≤ l+1∧qaj U E axes ps I m k M Z H S ∧
   B⊆E∧qdL B axes ps I m k M Z ∧
   ∀ v:ℝ,0≤ v→ M≤ v^100→ qV P U E B Z v H:=by
 induction l generalizing E live w with
 | zero =>
  simp only [pow_zero,pow_one] at hl
  rw [Nat.add_zero] at hk
  exact ⟨_,E,by simp,qaj.finish he hl hk hd,Subset.refl _,
   hd.finish hl hk,fun _ _ _ => .refl⟩
 | succ l ih =>
  have hk':live.card≤ k:=by omega
  by_cases hf:M≤ w^100
  ·exact ⟨_,E,by simp,qaj.finish he hf hk' hd,Subset.refl _,
     hd.finish hf hk',fun _ _ _ => .refl⟩
  have W:=a.2 w hw (le_of_not_ge hf)
  have hp:=hd.prefix_cap
  rw [min_eq_left W.large] at hp
  obtain ⟨A,hr,hp',hpass⟩:=advance W hu he hi hp
  have hl':M≤((w^2)^100)^(2^l):=by
   rw [←pow_mul,←pow_mul]
   rw [←pow_mul,pow_succ] at hl
   convert hl using 2
   ring
  have hi':(insert w live).card+l≤ k:=by
   have:=card_insert_le w live; omega
  obtain ⟨S,B,hS,hsec,hbe,hfin,hred⟩:=ih (hr.1.trans he)
   (hd.next W hr.1 hp' hpass) (hw.trans (le_self_pow₀ W.w1 (by decide))) hi' hl'
  refine ⟨_,B,(card_insert_le _ S).trans (Nat.add_le_add_right hS 1),
   hsec.cons he hr W hk' hd,hbe.trans hr.1,hfin,?_⟩
  intro v hv hc
  have hv':w≤ v:=(pow_le_pow_iff_left₀ W.wp.le hv (by decide:100≠0)).mp
   (W.large.trans hc)
  exact (hr.raise W.far hv').trans (hred v hv hc)
lemma qlF {J₀:ℝ} (a:qcC m P.card Z u H M)
  (h:qcB P U I ps axes J₀) (hs:u^100≤ J₀)
  (hp : ∀ i∈I,u^100≤(prime (ps i):ℝ)) (hk:M≤(u^100)^(2^k)) :
  ∃ S B,S.card≤ k+1∧qaj U U axes ps I m k M Z H S ∧
   B⊆U∧qdL B axes ps I m k M Z ∧
   ∀ v:ℝ,0≤ v→ M≤ v^100→ qV P U U B Z v H:=by
 have hh:vQ U axes ps I m M Z u ∅:=by
  refine ⟨?_,by simp,fun i hi _=>(min_le_left ..).trans (hp i hi)⟩
  rw [min_eq_left a.1.large]
  exact qoW h (Subset.refl _) a.1.z1 (kI a.1.wp.le _) hs
 exact qoj a h.sub h.bounded (Subset.refl _) hh le_rfl (by simp) hk
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U A:Finset ℂ} {g h:qb} {G:Finset qb} {C Z w H:ℝ}
lemma qnm (P:Finset ℂ) (g:qb):pop (P ×ˢ P) g=num false P P g:=by
 rw [qaT]
 have ht:twist false=id:=rfl
 rw [ht,image_id]
lemma qoV {T:Finset qd} (h:Local.Good P H T)
  (hs : ∀ z∈T,z.1∈A ×ˢ A) (ht : ∀ z∈T,z.2∈A ×ˢ A) :
  (T.card:ℝ) ≤ ∑ g∈T.image ofPair,num false A A g^2:=by
 have h' (z) (hz:z∈T):=kn.mp (hs z hz)
 have h'' (z) (hz:z∈T):=kn.mp (ht z hz)
 simpa only [qnm,sq] using qaS h.all (fun z hz=>kf ofPair hz)
  (fun _=>A ×ˢ A) (fun _=>A ×ˢ A)
  (fun z hz=>kn.mpr ⟨(h' z hz).1,(h'' z hz).1⟩)
  (fun z hz=>kn.mpr ⟨(h' z hz).2,(h'' z hz).2⟩)
lemma qkJ (a:Local.qi P C H) (hz:0 < Z) (hH:Z≤ H)
  (hg : ∀ g∈G,qz P H g) :
  H * ∑ g∈G,qb.mass P g≤8*Local.scale P C/Z:=by
 have hh:=hz.trans_le hH
 have hc:=a.pos
 have hl:=vH (n:=P.card) (by exact_mod_cast a.nonempty)
 have hp:=a.sparse.qme hc a.size hg
 rw [kM hz]
 calc
  _≤(∑ g∈G,qb.mass P g)*H^2:=by
   rw [kK H,kp,sq]
   exact ka (ka hH hh.le)
     (kE fun _ _=>ke _)
  _≤_:=hp.trans (by
   unfold Local.scale
   nlinarith [kb hl
     (show 0≤ C*(P.card:ℝ)^3 by positivity)])
set_option maxHeartbeats 1800000 in
lemma qV.cost (h:qV P U U A Z w H) (a:Local.qi P C H)
  (hc:1≤ C) (hu:U⊆P)
  (hz:1024≤ Z) (hw:Z^1024≤ w) (hn:w^80≤ P.card)
  (hs:w^40≤ H) (hg : ∀ g∈G,qz P H g) :
  ∑ g∈G,num false (U \ A) (U \ A) g^2≤12*Local.scale P C/Z:=by
 have hz':1≤ Z:=by linarith
 have hw':=(kF hz').trans hw
 have hh:=(le_self_pow₀ hz' (by decide:1024≠0)).trans
  (hw.trans ((le_self_pow₀ hw' (by decide)).trans hs))
 let q:=fun g=>H≤ num false U U g
 have hpc (g):num false U U g≤ qb.mass P g:=jx hu hu _ _
 have hmid:Board P U C Z w H false (G.filter q):=by
  refine ⟨a.sparse,hc,hz,hw,hn,hs,hu,fun g h=>(hg _ (kc.mp h).1).1,
   fun _ h=>(kc.mp h).2,?_⟩
  exact fun g h=>(hpc g).trans ((hg _ (kc.mp h).1).2.2.trans
   (div_le_div_of_nonneg_left (ke _) (by positivity)
     (hs.trans (le_self_pow₀ (hz'.trans hh) (by decide)))))
 have hs':=h.saving (Subset.refl _) hmid
 have h₀:0 < Z:=by linarith
 have he:=qkJ a h₀ hh hg
 rw [sum_filter] at hs'
 rw [mul_sum] at he
 refine kj ?_ ((ko hs' he).trans_eq (by ring))
 rw [←sum_add_distrib]
 refine kq fun g _ => ?_
 split
 ·exact le_add_of_nonneg_right (kC (h₀.trans_le hh).le (ke _))
 ·rename_i h'
  have hle:=jx (sdiff_subset (t:=A) (s:=U)) (sdiff_subset (t:=A) (s:=U)) false g
  rw [zero_add,sq]
  exact kJ (hle.trans (le_of_not_ge h')) (hle.trans (hpc g))
   (jo ..) (h₀.trans_le hh).le
end qa.qe
namespace qa.qe
open qf
open Spin qb
open scoped ComplexConjugate
variable {P U A B:Finset ℂ} {h:qb} {C Z w H R M:ℝ}
open qh qa.qk
variable {F:ql} {T:Pair P F}
variable {ι:Type} [DecidableEq ι] {ps:ι→ Place F.K} {axes:ι→ Pair P F} {I K:Finset ι} {m:ℕ} {i:ι} {t:ℝ}
lemma qV.few (h:qV P U U A Z w H) (a:Local.qi P C H)
  (hc:1≤ C) (hu:U⊆P)
  (hz:1024≤ Z) (hw:Z^1024≤ w) (hn:w^80≤ P.card)
  (hs:w^40≤ H) (hR:0≤ R)
  (hl:Local.vg P H 1 (R^2) (12*Local.scale P C/Z)) :
  ((U \ A).card:ℝ)*R < P.card:=by
 by_contra! hh
 have hb:=(sdiff_subset (s:=U) (t:=A)).trans hu
 have ha:(P.card:ℝ)^2≤ R^2*((#((U \ A) ×ˢ (U \ A))):ℝ):=by
  rw [card_product,Nat.cast_mul,←sq,←mul_pow,kK R]
  exact kr (ke _) hh _
 obtain ⟨T,ht,h1,h2,ht'⟩:=hl _ (product_subset_product hb hb) (Local.Tiled.rect _ _) ha
 exact ht'.not_ge ((qoV ht.direct h1 h2).trans
  (h.cost a hc hu hz hw hn hs ht.direct.jP))
lemma qjO {J₀:ℝ} {k:ℕ} (a:qcC m P.card Z t H M)
  (h:qcB P U I ps axes J₀) (hs:t^100≤ J₀)
  (hp : ∀ i∈I,t^100≤(prime (ps i):ℝ)) (hk:M≤(t^100)^(2^k))
  (hc:1≤ C) (hR:0≤ R) (reg:Local.qi P C H)
  (hl:Local.vg P H 1 (R^2) (12*Local.scale P C/Z)) :
  ∃ B⊆U,((U \ B).card:ℝ)*R < P.card∧qdL B axes ps I m k M Z:=by
 obtain ⟨_,B,_,_,hb,hcomp,hred⟩:=qlF a h hs hp hk
 let v:=M^((1:ℝ)/100)
 have hm:=a.1.mp
 have he:v^100=M:=by
  unfold v
  rw [←rpow_mul_natCast hm.le]
  norm_num
 have hv:0 < v:=by unfold v; positivity
 have ht:t≤ v:=(pow_le_pow_iff_left₀ a.1.wp.le hv.le (by decide:100≠0)).mp
  (a.1.large.trans_eq he.symm)
 have hv':=a.2 v ht he.le
 exact ⟨B,hb,(hred v hv.le he.ge).few reg hc h.sub (by linarith [hv'.base])
  hv'.far hv'.room ((pow_le_pow_right₀ hv'.w1 (by decide)).trans hv'.start) hR hl,hcomp⟩
end qa.qe
end
section
open Finset Real Filter
namespace qa.qu
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
lemma Rate.lt (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x < exp (b*x):=by
 obtain ⟨c,ha,hc⟩:=exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:=@qa.qu.Rate.lt
lemma Rate.le (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x≤ exp (b*x):=(h.lt hb).mono fun _ h=>h.le
abbrev _root_.pRa:=@qa.qu.Rate.le
lemma Rate.const (t:ℝ):Rate (fun _=>t) 0:=fun _ h=>grows h |t|
abbrev _root_.pRc:=@qa.qu.Rate.const
lemma Rate.self:Rate (fun x=>x) 0:=by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [abs_of_nonneg hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤ exp (b/2*x):=by linarith [add_one_le_exp (b/2*x)]
 exact kj (le_of_eq (show x=2/b*(b/2*x) by field_simp))
  (kJ hx ht (by positivity) (kl _).le)
abbrev _root_.pRd:=@qa.qu.Rate.self
lemma Rate.power (a:ℝ):Rate (fun x=>exp (a*x)) a:=by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (kl _)]
 exact kG.mpr (kb hb.le hx)
abbrev _root_.pRe:=@qa.qu.Rate.power
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=>f x*g x) (a+b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact kJ hx hy (kH _) (kl _).le
abbrev _root_.pRh:=@qa.qu.Rate.mul
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=>f x/exp (b*x)) (a-b):=by
 simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg:=@qa.qu.Rate.div
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=>f x^n) (n*a):=by
 induction n with
 | zero=>simpa using Rate.const 1
 | succ n ih =>
  simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:=@qa.qu.Rate.pow
lemma Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x=>f x+g x) (max a b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between hc
 filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
  grows (sub_pos.mpr hv) 2] with x hx hy hz
 calc
  _ ≤ |f x| + |g x|:=abs_add_le _ _
  _≤ exp (u*x)+exp (u*x):=ko hx hy
  _≤ exp (c*x):=by
   rw [←two_mul,show c*x=(c-u)*x+u*x by ring,exp_add]
   exact kb hz (kl _).le
abbrev _root_.pRi:=@qa.qu.Rate.add
lemma Rate.mono (h:Rate f a) (hb:a≤ b):Rate f b:=
 fun c hc=>h c (hb.trans_lt hc)
lemma Rate.ceil (h:Rate f 0):Rate (fun x=>(⌈f x⌉₊ : ℝ)) 0:=by
 intro c hc
 filter_upwards [h c hc,(Rate.const 2 |>.mul h).le (b:=c) (by simpa),
  grows hc 2] with x hx hy hz
 rw [abs_of_nonneg (by positivity)]
 by_cases hf:f x≤0
 · simp [Nat.ceil_eq_zero.mpr hf,(kl _).le]
 · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
lemma Rate.subpower (h:Rate f a) (hb:0 < b) :
  ∀ᶠ x in atTop,f x≤ exp (exp (b*x)):=by
 filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b:=b) (by simpa)]
  with x hx hy
 exact hx.trans (kG.mpr hy)
lemma double (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,exp (exp (a*x))^n≤ exp (exp (b*x)):=by
 simp_rw [qiA]
 exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end qa.qu
namespace qa.qu
variable {a b c:ℝ}
open Local qa.qk qh qb NumberField
variable {P U:Finset ℂ} {F:ql} {x C H N K Q Z R M B A j δ r:ℝ} {n k m:ℕ} {ι:Type} [DecidableEq ι] {ps:ι→ Place F.K} {I:Finset ι}
def big (δ x:ℝ):=exp (exp (δ*x))
lemma qdV (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
lemma qcb (ha:0 < δ) (b:ℝ) :
  ∀ᶠ x in atTop,exp (b*x)≤ big δ x:=(Rate.power b).subpower ha
lemma jX (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,big a x^n≤ big b x:=double ha n
lemma qdW (hx:0≤ x) (ha:a≤ b):big a x≤ big b x:=
 kG.mpr (kG.mpr (kb ha hx))
lemma qdX (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (kl _).le
def bins (c x:ℝ):=⌈c*x⌉₊
lemma qcc (c:ℝ):Rate (fun x=>(bins c x:ℝ)) 0:=
 Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))
lemma qgL (c:ℝ):Rate (fun x =>
  qn.ji (200*bins c x)+bins c x) 0:=by
 unfold qn.ji qn.samples
 push_cast
 apply Rate.mono
 repeat' first | exact qcc c | apply Rate.const | apply Rate.mul | apply Rate.add | apply Rate.pow
 norm_num
set_option maxHeartbeats 1800000 in
lemma qeR (hc:0 < c) (hd:0 < δ) (n:ℕ) :
  ∀ᶠ x in atTop,0 < bins c x∧2*n≤200*bins c x ∧
   exp (c*x)≤ exp (bins c x)∧exp (c*x)^50≤2^(200*bins c x) ∧
   (2:ℝ)^(200*bins c x)≤ big δ x ∧
   exp (qn.ji (200*bins c x)+bins c x)≤ big δ x:=by
 have hm : ∀ᶠ x in atTop,((200:ℝ)*bins c x)*log 2≤ exp (δ*x):=by
  apply Rate.le
  ·exact ((Rate.const 200 |>.mul (qcc c)).mul (Rate.const _))
  ·simpa
 filter_upwards [hm,(qgL c).le hd,
  (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (2*(n:ℝ))),
  eventually_gt_atTop (0:ℝ)] with x h₁ h₂ h₃ hx
 have hk:c*x≤ bins c x:=Nat.le_ceil _
 have h₄:2*(n:ℝ)≤ bins c x:=kj h₃ hk
 have h₅:2*n≤ bins c x:=by exact_mod_cast h₄
 have h₆:0 < c*x:=kD hc hx
 have he:(2:ℝ)^(200*bins c x)=exp ((200*bins c x)*log 2):=by
  rw [←Nat.cast_ofNat (n:=200) (R:=ℝ), ←Nat.cast_mul,kx,exp_log (by norm_num)]
 refine ⟨Nat.ceil_pos.mpr h₆,by omega,kG.mpr hk,?_,?_,kG.mpr h₂⟩
 ·rw [he,←kx,kG]
  norm_num
  nlinarith [ka log_two_gt_d9.le (ke (bins c x):(0:ℝ)≤_)]
 ·rw [he]
  exact kG.mpr h₁
structure Space (K Q Z B M t:ℝ) (n:ℕ) (k m:ℕ) extends qo K Z B M k m where
 size:2*n≤ m
 signs:(4:ℝ)^n≤ M
 primes:t^n≤2^m
 sample:8*((n:ℝ)*2)≤ Q
 pack:B*(B^257)^(n*2)≤ K
set_option maxHeartbeats 1800000 in
lemma qgP (hd:0 < δ) (hz:0 < a) (hb:5000*a≤ b) (A:ℝ) (n:ℕ) :
  ∀ᶠ x in atTop, ∃ k m,Space (big (δ/2) x) (exp (0.001*x)) (exp (a*x))
   (big (δ/4) x) (exp (b*x)) (exp (A*x)) n k m:=by
 let c:=max b (n*A)
 have hc:b≤ c:=le_max_left _ _
 have hc':n*A≤ c:=le_max_right _ _
 have hb':0 < b:=by linarith
 have hd':0 < δ/4:=by positivity
 have hd'':δ/4 < δ/2:=by linarith
 filter_upwards [qeR (hb'.trans_le hc) hd' n,
  grows hz 1024,grows hb' (4^n),grows (show (0:ℝ) < 0.001 by norm_num) (8*(n*2)),
  (Rate.pow (Rate.power a) 1000).subpower hd',
  jX hd'' 512,jX hd'' (1+257*(n*2)),eventually_ge_atTop 0]
  with x h h₁ h₂ h₃ h₄ h₅ h₆ hx
 obtain ⟨hk,hl,he,hs,hu,hd⟩:=h
 have hm:exp (b*x)≤ exp (c*x):=kG.mpr (kb hc hx)
 refine ⟨bins c x,200*bins c x,
  ⟨⟨⟨h₁,h₄,h₅⟩,?_,hm.trans he,hk,by omega,(kr (kl _).le hm _).trans hs,
   hu,hd⟩,hl,h₂,?_,h₃,?_⟩⟩
 ·rw [jQ,kG]
  exact kb (by norm_num; exact hb) hx
 ·apply kj _ hs
  rw [jQ,jQ,kG]
  apply kb _ hx
  push_cast
  linarith
 · rwa [pow_add,pow_one,pow_mul] at h₆
structure qai (P:Finset ℂ) (C H N δ x:ℝ) extends qi P C H where
 one:1≤ C
 cap:H≤ P.card
 space:big δ x≤ H
 many:big δ x≤ N
 law:vg P H N (2*exp (0.001*x)*exp (0.001*x)^2)
  (Local.scale P C/exp (0.7*x))
set_option maxHeartbeats 1800000 in
lemma qgU (hd:0 < δ) (hj:100≤ j) :
  ∀ᶠ x in atTop, ∀ {P C H N}, qai P C H N δ x →
   Stage P C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
     (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)):=by
 have hs : ∀ᶠ x in atTop,exp (j*x)^2*1024*exp (0.7*x)≤ exp ((2*j+10)*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have ht : ∀ᶠ x in atTop,4*exp (0.001*x)*exp (j*x)≤ exp ((2*j+10)*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hr : ∀ᶠ x in atTop,exp (0.7*x)^110≤ exp (j*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hl : ∀ᶠ x in atTop,exp (0.001*x)≤ exp (0.7*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hs,ht,hr,hl,
  grows (show (0:ℝ) < 0.7 by norm_num) 1024,grows (show (0:ℝ) < 0.001 by norm_num) 4096,
  jX (show δ/2 < δ by linarith) 2,qcb (half_pos hd) j,
  (Rate.pow (Rate.power 0.7) 100).subpower hd]
  with x hs ht hr hl hy hq hk hj' hu P C H N h
 have h₁:=qdX (δ/2) x
 have h₂:=(le_self_pow₀ h₁ (by decide:2≠0)).trans hk
 refine ⟨h.toqi,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
  (h₂.trans h.space).trans h.cap,hu.trans h.space,h.law⟩
 apply kj _ (hk.trans h.many)
 rw [sq]
 exact kb hj' (by linarith)
lemma qjA (hd:0 < δ) (hj:100≤ j) :
  ∃ A:ℝ,1≤ A ∧ ∀ᶠ x in atTop, ∀ {P C H N}, qai P C H N δ x →
   ∀ {F}, jD P F → ∀ (I:Finset (Place F.K)),(I.card:ℝ)≤ N →
   (∀ i∈I,exp (A*x)≤(prime i:ℝ)) →
   ∃ U axes,((P \ U).card:ℝ)≤192*P.card/exp (0.001*x) ∧
     qcB P U I id axes (exp (j*x)):=by
 let z:=2*j+10
 let b:=5000*z
 have hz:0 < z:=by unfold z; linarith
 refine ⟨50*b,by unfold b z; linarith, ?_⟩
 filter_upwards [qgU hd hj,qgP hd hz (le_refl b) 1 1,
  grows (show (0:ℝ) < 0.001 by norm_num) 4096] with x hs hr hR P C H N h F r I hi hp
 obtain ⟨k,m,hr⟩:=hr
 obtain ⟨U,axes,hl,hu⟩:=qmv (ps:=id) (hs h) hr.toqo hR r hi
  (fun i hi=>by rw [jQ]; norm_num; exact hp i hi)
 exact ⟨U,axes,(kM (kl _)).mpr (by rw [kK]; exact hl.le),hu⟩
end qa.qu
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qt
open qb qa.qn
variable {x:ℂ} {c:qd} {n:ℕ}
variable {a b d e h:ℝ}
open qu
variable {f g₀:ℝ→ℝ}
def High (f:ℝ→ℝ) (a:ℝ):=0≤ a ∧ ∀ b,a < b → ∀ᶠ x in atTop, |f x| ≤ big b x
def dust (a x:ℝ):=exp (-exp (a*x))
lemma qfD (a x:ℝ):0 < dust a x:=kl _
lemma qcS (a x:ℝ):dust a x=(big a x)⁻¹:=exp_neg _
lemma jW (a x:ℝ):0 < big a x:=kl _
namespace High
lemma simple (hf:Rate f a):High f 0:=by
 refine ⟨le_rfl,fun b hb => ?_⟩
 filter_upwards [hf (a+1) (by linarith),qcb hb (a+1)] with x hx he using hx.trans he
lemma grow (a:ℝ):High (big a) (max 0 a):=by
 refine ⟨le_max_left ..,fun b hb => ?_⟩
 filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
 rw [abs_of_pos (jW ..)]
 exact qdW hx ((le_max_right ..).trans hb.le)
lemma le (hf:High f a) (hab:a < b) : ∀ᶠ x in atTop,f x≤ big b x:=
 (hf.2 _ hab).mono fun _ h=>(le_abs_self _).trans h
lemma exp' (hf:Rate f a):High (fun x=>exp (f x)) (max 0 a):=by
 refine ⟨le_max_left ..,fun b hb => ?_⟩
 filter_upwards [hf.le ((le_max_right ..).trans_lt hb)] with x hx
 rw [abs_of_pos (kl _)]
 exact kG.mpr hx
lemma add (hf:High f a) (hg:High g₀ b):High (fun x=>f x+g₀ x) (max a b):=by
 refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁),hg.2 d ((le_max_right ..).trans_lt h₁),
  jX h₂ 2,qdV (hf.1.trans_lt ((le_max_left ..).trans_lt h₁)) 2] with x hx hy hp hd
 exact (abs_add_le ..).trans ((ko hx hy).trans ((by nlinarith:big d x+big d x ≤
  big d x^2).trans hp))
lemma mul (hf:High f a) (hg:High g₀ b):High (fun x=>f x*g₀ x) (max a b):=by
 refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁),hg.2 d ((le_max_right ..).trans_lt h₁),
  jX h₂ 2] with x hx hy hp
 rw [abs_mul]
 rw [sq] at hp
 exact (kJ hx hy (kH _) (jW ..).le).trans hp
lemma pow (hf:High f a) (n:ℕ):High (fun x=>f x^n) a:=by
 refine ⟨hf.1,fun c hc => ?_⟩
 obtain ⟨b,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 b h₁,jX h₂ n] with x hx hp
 rw [abs_pow]
 exact (kr (kH _) hx _).trans hp
lemma ceil (hf:High f a):High (fun x=>(⌈f x⌉₊:ℝ)) a:=by
 refine ⟨hf.1,fun b hb => ?_⟩
 have hs:=hf.add (simple (Rate.const 1))
 filter_upwards [hs.le (show max a 0 < b by rw [max_eq_left hf.1]; exact hb)] with x hx
 rw [abs_of_nonneg (ke _)]
 by_cases hn:0≤ f x
 ·exact (Nat.ceil_lt_add_one hn).le.trans hx
 rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hn),Nat.cast_zero]
 exact (jW ..).le
end High
lemma High.division (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/big b x≤ dust e x:=by
 have ht:=(hf.mul (High.grow e)).le (b:=b) (by
  exact max_lt hba (max_lt (hf.1.trans_lt hba) hbc))
 filter_upwards [ht] with x hx
 rw [qcS,kL (jW ..),le_inv_mul_iff₀ (jW ..),kK]
 exact hx
lemma High.times (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x*dust b x≤ dust e x:=by
 simpa only [qcS,←div_eq_mul_inv] using hf.division hba hbc
lemma High.qfz (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/(⌈big b x⌉₊:ℝ)≤ dust e x:=by
 filter_upwards [hf.division hba hbc] with x hx
 have hp:=jW b x
 have hc:=Nat.le_ceil (big b x)
 rw [kL (hp.trans_le hc)]
 exact ((kL hp).mp hx).trans (ka hc (qfD ..).le)
lemma qfP (hf:High f a):High f a:=hf
lemma qaW (hf:Rate f a):Rate f a:=hf
end qa.qt
namespace qa.qt
open qb qa.qn
variable {P A:Finset ℂ} {D:Finset qc} {x t:ℂ} {C:ℝ} {m n:ℕ}
variable {a b h:ℝ} {l:ℕ}
open NumberField qa.qk
open scoped nonZeroDivisors
namespace qbj
open qa.qg
open qa.qh
namespace Wide
open qu
namespace qbl
variable {θ ξ:ℝ}
namespace qbf
open qa.qe
abbrev widthZ (t:ℝ):=exp (400000000*t)
abbrev highCost (t:ℝ):=big 110 t
set_option maxHeartbeats 1800000 in
lemma qkb (m:ℕ) (hm:2≤ m) :
  ∃ b:ℝ,1≤ b ∧ ∀ᶠ t:ℝ in atTop, ∀ n:ℕ,big 150 t≤ n →
   qcC m n (widthZ t) (exp (b*t)) (big 150 t) (highCost t):=by
 obtain ⟨a,ha,h⟩:=qpV m hm
 have ha':(1024:ℝ)≤ a:=by exact_mod_cast ha
 have hw:=fun x=>qu.grows (by norm_num:(0:ℝ)<400000000) x
 have hl : ∀ᶠ t:ℝ in atTop,big 110 t*exp (400000000*t)^202≤ big 150 t:=by
  ((first | apply qa.qt.High.le | apply qa.qt.High.qfz | apply qa.qt.High.division | apply qa.qt.High.times); with_reducible ((repeat' first | (apply qa.qt.qfP; assumption) | apply qa.qt.High.grow | apply qa.qt.High.pow | apply qa.qt.High.mul | apply qa.qt.High.add | apply qa.qt.High.ceil | apply qa.qt.High.npow | apply qa.qt.High.exp' | apply qa.qt.High.simple); all_goals (try push_cast); all_goals (repeat' first | (apply qa.qt.qaW; assumption) | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
 refine ⟨↑a*400000000,by linarith,?_⟩
 filter_upwards [hw 2048,hw ((m:ℝ)*2*1024),hw (2^m*1024),
  hw (2*5^m),hw ((2*5^m)^m),hw (10^(2*(2*m))),
  qcb (by norm_num:(0:ℝ)<110) ((100:ℝ)*(a*400000000)),hl,
  eventually_ge_atTop (0:ℝ)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ ht ht' n hn
 rw [←jQ]
 refine h _ _ _ _ h₁ ((kM (by norm_num)).mpr h₂)
  ((kM (by norm_num)).mpr h₃) h₄ h₅ h₆ ?_
  ((qdW ht' (by norm_num:(110:ℝ)≤150)).trans hn) ht
 rw [widthZ,jQ,jQ]
 push_cast
 exact h₇
lemma qjX (hg:0 < ξ) (hb:1≤ b) :
  ∀ᶠ t:ℝ in atTop, ∃ l:ℕ,(l:ℝ)≤ exp (ξ*t) ∧
   highCost t≤(exp (b*t)^100)^(2^l:ℕ):=by
 filter_upwards [(qcc 220).le hg,eventually_ge_atTop 1] with t hl ht
 let l:=bins 220 t
 have h₁:220*t≤ l:=Nat.le_ceil _
 have h₂:exp (110*t)≤(2:ℝ)^l:=by
  have he:(2:ℝ)^l=exp ((l:ℝ)*log 2):=by rw [kx,exp_log (by norm_num)]
  rw [he,kG]
  linarith [ka log_two_gt_d9.le (ke l:(0:ℝ)≤ l)]
 have h₃:1≤((100:ℕ):ℝ)*(b*t):=by
  push_cast
  linarith [one_le_mul_of_one_le_of_one_le hb ht]
 refine ⟨l,hl,?_⟩
 rw [highCost,big,←kx,←kx,kG]
 apply h₂.trans
 rw [Nat.cast_pow,Nat.cast_ofNat]
 exact le_mul_of_one_le_right (by positivity) h₃
abbrev qjm (P:Finset ℂ) (C t:ℝ):=
 qai P C (big 150 t) (big 200 t) 0.000001 (100000000*t)
lemma qlV (h:qjm P C θ)
  (ht:0≤θ) (he:12*exp (70000000*θ)≤ widthZ θ) :
  Local.vg P (big 150 θ) 1 (exp (100000*θ)^2)
   (12*Local.scale P C/widthZ θ):=by
 intro D hd hD hn
 have h':=h.law D hd (hD.mono (qdX _ _))
 rw [show 0.001*(100000000*θ)=100000*θ by ring,
  show 0.7*(100000000*θ)=70000000*θ by ring] at h'
 have hh:1≤ exp (100000*θ):=one_le_exp_iff.mpr (by positivity)
 obtain ⟨A,hA,h₁,h₂,h₃⟩:=h' (hn.trans
  (kb (le_mul_of_one_le_left (by positivity)
   (by linarith:1≤2*exp (100000*θ))) (by positivity)))
 refine ⟨A,hA,h₁,h₂,lt_of_le_of_lt ?_ h₃⟩
 have hp:0≤ Local.scale P C:=by
  have:=h.pos
  have:=L_pos h.nonempty
  unfold Local.scale
  positivity
 apply (div_le_div_iff₀ (show 0 < widthZ θ from kl _) (kl _)).mpr
 linarith [ka he hp]
end qbf
end qbl
end Wide
end qbj
end qa.qt
end
end
open qa qa.Local qa.qh qa.qu
open qa.qb qa.qk
open scoped ComplexConjugate Classical Pointwise
open Filter Real Finset
open qa.qe qa.qt.qbj.Wide.qbl.qbf
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2:=by
 unfold OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
 intro ξ hg m hm
 obtain ⟨b,hb,hw⟩:=qkb m hm
 obtain ⟨a,ha,hn⟩:=qjA (by norm_num:(0:ℝ)<0.000001)
  (show 100≤100*b by linarith)
 have he : ∀ᶠ t:ℝ in atTop,12*exp (70000000*t)≤ widthZ t:=by
  unfold widthZ
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 refine ⟨max a (100*b),ha.trans (le_max_left _ _),?_⟩
 filter_upwards [hw,stretch.eventually hn,he,qjX hg hb,eventually_ge_atTop (0:ℝ)]
  with t hw hnorm he hl ht
 dsimp only
 intro P C hc hcap sparse law K nf hst hmem I hI hi
 let x:ℝ:=100000000*t
 let H:=big 150 t
 let N:=big 200 t
 have hn:0 < (P.card:ℝ):=(kl _).trans_le hcap
 have hH:2≤ H:=by
  have hy:1≤ exp (150*t):=one_le_exp_iff.mpr (by positivity)
  exact kj (by linarith:(2:ℝ)≤ exp (150*t)+1) (add_one_le_exp _)
 have hspace:big 0.000001 x≤ H:=by
  unfold H big x
  exact kG.mpr (kG.mpr (by linarith))
 have hmany:big 0.000001 x≤ N:=by
  unfold N big x
  exact kG.mpr (kG.mpr (by linarith))
 have sp:qq C:=by
  intro Q E h G t m ht hm hq he hu hg
  let f:qb→ℂ × ℂ:=fun g=>(g.u,g.v)
  have hi:Function.Injective f:=by
   rintro ⟨x,y⟩ ⟨v,w⟩ h
   exact congrArg₂ qb.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hh:=sparse Q E h (G.image f) t m ht hm hq he
   (by rintro p h₀; obtain ⟨g,hg₀,rfl⟩:=kg.mp h₀; exact hu g hg₀)
   (by rintro p h₀; obtain ⟨g,hg₀,rfl⟩:=kg.mp h₀; exact hg g hg₀)
  rwa [kA _ hi] at hh
 let F:ql:={K:=K,nf:=nf,stable:=hst}
 let rep:jD P F:=⟨1,0,one_ne_zero,fun z hz=>by simpa using hmem z hz⟩
 have reg:qai P C H N 0.000001 x:=by
  refine ⟨⟨sp,by linarith,by exact_mod_cast hn,hH⟩,hc,hcap,hspace,hmany,?_⟩
  intro E hE hT hsize
  obtain ⟨A,hA,hd⟩:=law E hE hsize (by
   intro B hr he hj hm
   clear hE hsize
   suffices hh : ∀ (Q:Finset qc) (r:ℝ),Tiled Q r → B Q r from hh _ _ hT
   intro Q r htiled
   induction htiled with
   | rect U V=>exact hr U V
   | empty=>exact he
   | join _ _ dis ih ik=>exact hj _ _ _ _ ih ik dis
   | mono _ le ih=>exact hm _ _ _ ih le)
  have hall:A⊆qb.all P:=fun z hz=>qm.mpr
   ⟨(hA z hz).2.2.1,(hA z hz).2.2.2.1,(hA z hz).2.2.2.2.1⟩
  refine ⟨A,⟨⟨hall,fun z hz=>(hA z hz).2.2.2.2.2.1⟩,⟨?_,?_⟩⟩,
   fun z hz=>(hA z hz).1,fun z hz=>(hA z hz).2.1,hd⟩
  ·intro z h
   obtain ⟨z,hz,rfl⟩:=kg.mp h
   exact qY (hall hz)
  ·intro z h
   obtain ⟨z,hz,rfl⟩:=kg.mp h
   exact (hA z hz).2.2.2.2.2.2
 obtain ⟨U,axes,h₁,hU⟩:=hnorm reg rep I hI
  (fun i h=>(kG.mpr
   (kb (le_max_left _ _) (by positivity))).trans (hi i h))
 obtain ⟨l,hlt,hl⟩:=hl
 have h₂:exp (b*t)^100≤ exp ((100*b)*(100000000*t)):=by
  rw [jQ,kG]
  push_cast
  linarith [show 0≤ b*t from kC (by linarith) ht]
 obtain ⟨B,hB,h₃,hpre,J,hJ,hpass,hcov⟩:=qjO (hw P.card reg.cap) hU h₂
  (fun i hi'=>h₂.trans ((kG.mpr
   (kb (le_max_right _ _) (by positivity))).trans (hi i hi')))
  hl hc (kl _).le reg.toqi (qlV reg ht he)
 refine ⟨B,hB.trans hU.sub,?_,fun i b=>(axes i b).atPt,fun i b=>(axes i b).ratio,
  fun i b=>⟨(axes i b).nz,(axes i b).sub⟩,?_,hpre,J,?_,?_,hcov⟩
 ·have hs:P \ B⊆(P \ U) ∪ (U \ B):=by grind
  rw [show 0.001*(100000000*t)=100000*t by ring] at h₁
  apply (ki.mpr ((kk hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply (ko h₁ ((lt_div_iff₀ (kl _)).mpr h₃).le).trans
  exact le_of_eq (by ring)
 ·exact fun i h c hc=>(kc.mp (hU.bounded i h (hB hc))).2
 ·exact (ki.mpr hJ).trans hlt
 ·intro v hv
  obtain ⟨hv,hpass⟩:=hpass v hv
  refine ⟨hv,?_,?_⟩
  ·intro U hu hu' hinj
   exact hpass.many U hu hu' (fun i hi j hj eq=>hinj hi hj (congrArg Nat.cast eq))
  ·intro i h D hD heq
   exact hpass.both i h false D hD (fun _ hx _ hy b _=>heq _ _ hx _ hy)
end
