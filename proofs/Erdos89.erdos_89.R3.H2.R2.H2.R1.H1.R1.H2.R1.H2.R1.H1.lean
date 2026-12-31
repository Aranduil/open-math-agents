import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Build89
noncomputable section
open scoped Classical
section
open Finset Real Filter MeasureTheory
alias ua := filter_subset_filter
alias ub := mem_union_left
alias uc := card_filter_add_card_filter_not
alias ud := card_product
alias ue := mem_union_right
alias uf := Real.exp_nat_mul
alias ug := le_mul_of_one_le_left
alias uh := offDiag_mono
alias ui := Real.exp_add
alias uj := card_union_le
alias uk := dist_eq_norm
alias ul := Nat.cast_mul
alias um := Nat.cast_add
alias un := Pi.smul_apply
alias uo := product_subset_product
alias up := norm_le_pi_norm
alias uq := Nat.cast_sum
alias ur := sum_const
alias us := norm_mul
alias ut := norm_sub_le_of_le
alias uu := Int.floor_le
alias uv := card_le_card_of_injOn
alias uw := smul_eq_mul
alias ux := sum_add_distrib
alias uy := sub_sub_sub_cancel_right
alias uz := mul_sum
alias uA := Pi.sub_apply
alias uB := Pi.add_apply
alias uC := le_rfl
alias uD := Complex.abs_re_le_norm
alias uE := mem_singleton
alias uF := card_insert_of_notMem
alias uG := one_mul
alias uH := div_mul_cancel₀
alias uI := le_add_of_nonneg_right
alias uJ := abs_of_pos
alias uK := map_sub
alias uL := Real.add_one_le_exp
alias uM := zero_mul
alias uN := add_mul
alias uO := eq_empty_or_nonempty
alias uP := mul_div_assoc
alias uQ := mem_insert_self
alias uR := sdiff_subset
alias uS := Fintype.card_coe
alias uT := pow_le_pow_right₀
alias uU := norm_add_le
alias uV := sq_nonneg
alias uW := card_sdiff_of_subset
alias uX := card_sdiff_add_card_eq_card
alias uY := le_mul_of_one_le_right
alias uZ := Complex.norm_conj
alias wa := Real.norm_of_nonneg
alias wb := mul_sub
alias wc := norm_div
alias wd := mul_le_of_le_one_left
alias we := natCast_zsmul
alias wf := Nat.le_ceil
alias wg := Nat.cast_ofNat
alias wh := subset_union_left
alias wi := mul_lt_mul_of_pos_right
alias wj := mul_right_cancel₀
alias wk := Finset.induction_on
alias wl := mul_one
alias wm := subset_insert
alias wn := card_univ
alias wo := sub_add_cancel
alias wp := lt_of_lt_of_le
alias wq := lt_of_le_of_lt
alias wr := sum_mul
alias ws := norm_le_norm_add_norm_sub
alias wt := mem_univ
alias wu := Int.cast_sub
alias wv := Fintype.sum_sum_type
alias ww := mem_insert
alias wx := image_mono
alias wy := Nat.cast_zero
alias wz := one_le_mul_of_one_le_of_one_le
alias wA := mul_zero
alias wB := mem_singleton_self
alias wC := map_add
alias wD := lt_of_not_ge
alias wE := le_refl
alias wF := le_of_not_ge
alias wG := le_add_of_le_of_nonneg
alias wH := div_mul_eq_mul_div
alias wI := Real.log_exp
alias wJ := Nat.cast_sub
alias wK := AddMonoidHom.neg_apply
alias wL := smul_sub
alias wM := add_le_add_left
alias wN := pow_succ'
alias wO := norm_smul
alias wP := mul_left_comm
alias wQ := inv_mul_cancel₀
alias wR := succ_nsmul
alias wS := Finset.sub_mem_sub
alias wT := lt_of_le_of_ne
alias wU := dotProduct_sub
alias wV := add_zero
alias wW := add_comm
alias wX := sub_sub_sub_comm
alias wY := le_of_not_gt
alias wZ := card_le_univ
alias za := Nat.ceil_lt_add_one
alias zb := norm_inv
alias zc := exp_zero
alias zd := card_biUnion_le
alias ze := Real.log_nonneg
alias zf := card_empty
alias zg := Subfield.subset_closure
alias zh := le_add_of_nonneg_of_le
alias zi := Nat.le_mul_of_pos_left
alias zj := Nat.cast_one
alias zk := Complex.norm_I
alias zl := Complex.conj_conj
alias zm := Complex.abs_im_le_norm
alias zn := Real.le_sqrt_of_sq_le
alias zo := dist_comm
alias zp := Real.sqrt_nonneg
alias zq := zero_le_one
alias zr := pow_succ
alias zs := abs_norm_sub_norm_le
alias zt := Nat.mul_le_mul_right
alias zu := Nat.add_le_add_right
alias zv := Real.log_le_log
alias zw := pos_of_mul_pos_left
alias zx := Nat.add_le_add_left
alias zy := Complex.conj_ofReal
alias zz := norm_sub_rev
alias zA := empty_subset
alias zB := sub_eq_add_neg
alias zC := sdiff_subset_sdiff
alias zD := map_smul
alias zE := div_le_div_of_nonneg_right
alias zF := card_insert_le
alias zG := Real.log_two_gt_d9
alias zH := Pi.single_eq_of_ne
alias zI := Complex.norm_ofNat
alias zJ := eq_empty_of_forall_notMem
alias zK := div_le_div_of_nonneg_left
alias zL := Complex.normSq_eq_norm_sq
alias zM := two_mul
alias zN := sum_le_card_nsmul
alias zO := subset_univ
alias zP := norm_sub_le
alias zQ := le_antisymm
alias zR := Fintype.card_prod
alias zS := Fintype.card_bool
alias zT := Complex.real_smul
alias zU := Complex.re_add_im
alias zV := add_sub_add_right_eq_sub
alias zW := sub_sub_sub_cancel_left
alias zX := nsmul_subset_nsmul_left
alias zY := norm_zero
alias zZ := le_of_eq
alias jl := add_sub_add_left_eq_sub
end
open Finset
abbrev RR:=ℝ
abbrev CC:=ℂ
abbrev FF:=Finset
alias ka:=mul_le_mul_of_nonneg_left
alias kb:=mul_le_mul_of_nonneg_right
open Finset renaming mem_filter → kc
open Fintype renaming card → kd
open _root_.Nat renaming cast_nonneg → ke
open Finset renaming mem_image_of_mem → kf
open Finset renaming mem_image → kg
alias kh:=norm_nonneg
open Finset renaming filter_subset → ki
open Complex renaming norm_real → kj
open _root_.Nat renaming cast_le → kk
alias kl:=le_trans
open Finset renaming card_le_card → km
open Real renaming exp_pos → kn
alias ko:=pi_norm_le_iff_of_nonneg
open Finset renaming card_eq_sum_card_fiberwise → kp
open Finset renaming mem_product → kq
alias kr:=add_le_add
alias ks:=mul_assoc
open Finset renaming sum_le_sum → kt
alias ku:=pow_le_pow_left₀
open Finset renaming sum_le_sum_of_subset_of_nonneg → kv
alias kw:=le_of_mul_le_mul_left
open Finset renaming mem_offDiag → kx
alias ky:=nsmul_eq_mul
open Real renaming norm_eq_abs → kz
open _root_.Int renaming lt_floor_add_one → kA
open _root_.Nat renaming cast_pos → kB
alias kC:=le_of_mul_le_mul_right
open Finset renaming card_image_le → kD
open Finset renaming card_image_of_injective → kE
open Finset renaming sum_congr → kF
alias kG:=mul_nonneg
alias kH:=mul_pos
open Finset renaming sum_nonneg → kI
alias kJ:=one_le_pow₀
open Real renaming exp_le_exp → kK
open Real renaming exp_add → kL
alias kM:=abs_nonneg
alias kN:=pow_nonneg
alias kO:=abs_le
alias kP:=mul_le_mul
alias kQ:=mul_comm
alias kR:=div_le_iff₀
alias kS:=le_div_iff₀
alias kT:=div_nonneg
open Submodule renaming mem_span_singleton → kU
section
namespace OMA
open Finset MvPolynomial
private def partitionDegree:ℕ->ℕ
 | 0=>0
 | j+1=>partitionDegree j+3*2^(j/3+1)
end OMA
section
open Finset
namespace qa
variable {α β:Type*} [DecidableEq β]
def qt (S:FF α) (f:α->β):FF (α×α):=
 (S×ˢ S).filter fun z=>f z.1=f z.2
lemma qn {S:FF α} {f:α->β} {z:α×α}:
  z∈qt S f<->z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [qt,kc,kq,and_assoc]
lemma qo {S T:FF α} (h:S⊆T) (f:α->β):
  qt S f⊆qt T f:=by
 intro z hz
 obtain ⟨hx,hy,e⟩:=qn.mp hz
 exact qn.mpr ⟨h hx,h hy,e⟩
lemma qgg (S:FF α) (f:α->β) (b:β):
  ((qt S f).filter fun z=>f z.1=b)=
    (S.filter (fun x=>f x=b))×ˢ (S.filter (fun x=>f x=b)):=by
 ext z
 simp only [kc,qn,kq]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=>⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩=>⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma qbB {S:FF α} {f:α->β} {B:FF β}
  (h:∀ x∈S,f x∈B):
  (qt S f).card=∑ b∈B,(S.filter fun x=>f x=b).card^2:=by
 rw [kp (f:=fun z=>f z.1) (t:=B)
  (s:=qt S f) (fun z hz=>h z.1 (qn.mp hz).1)]
 exact kF rfl fun b _=>by rw [qgg,ud,sq]
lemma qcZ {S:FF α} {f:α->β} {B:FF β}
  (h:∀ x∈S,f x∈B):
  #S^2<=#B*(qt S f).card:=by
 rw [qbB h,kp (f:=f) (s:=S) (t:=B) h]
 exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X×X):RR:=dist p.1 p.2
def energy (P:FF X):ℕ:=(qt P.offDiag lengthOf).card
end Distances
end qa
end
section
open Finset
open scoped ComplexConjugate
namespace qa
abbrev qe:=CC ×CC
abbrev qf:=qe×qe
def vec (p:qe):CC:=p.2-p.1
@[simp] theorem qca (p:qe):‖vec p‖=lengthOf p:=
 (uk p.2 p.1).symm.trans (zo _ _)
lemma vj {P:FF CC} {p:qe} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (kx.mp hp).2.2.symm
structure qb where
 u:CC
 v:CC
 deriving DecidableEq
namespace qb
def act (g:qb) (z:CC):CC:=g.u*z+g.v
def domain (P:FF CC) (g:qb):FF CC:=
 P.filter fun z=>g.act z∈P
def k (P:FF CC) (g:qb):ℕ:=(domain P g).card
lemma jn {P:FF CC} {g:qb} {z:CC}:
  z∈domain P g<->z∈P∧g.act z∈P:=kc
lemma k_le (P:FF CC) (g:qb):k P g<=#P:=
 km (ki ..)
lemma isometry {g:qb} (hu:‖g.u‖=1):Isometry g.act:=by
 apply Isometry.of_dist_eq
 intro x y
 change dist (g.u*x+g.v) (g.u*y+g.v)=dist x y
 rw [uk,zV,<-wb,us,hu,uG,uk]
lemma qdl {g h:qb} {x y:CC} (hxy:x≠y)
  (hx:g.act x=h.act x) (hy:g.act y=h.act y):g=h:=by
 have du:g.u=h.u:=by
  apply wj (sub_ne_zero.mpr hxy)
  rw [wb,wb]
  unfold act at hx hy
  linear_combination hx-hy
 have dv:g.v=h.v:=by
  unfold act at hx
  rw [du] at hx
  exact add_left_cancel hx
 cases g
 cases h
 exact qb.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def qma (z:qf):qb:=
 ⟨vec z.2/vec z.1,z.2.1-(vec z.2/vec z.1)*z.1.1⟩
lemma first (z:qf):(qma z).act z.1.1=z.2.1:=by
 unfold act qma
 simp
lemma second {z:qf} (h:vec z.1≠0):(qma z).act z.1.2=z.2.2:=by
 have he:=uH (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1-vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:FF CC} {z:qf} (h:z∈qt P.offDiag lengthOf):
  ‖(qma z).u‖=1:=by
 obtain ⟨h₁,h₂,e⟩:=qn.mp h
 have hp:lengthOf z.1≠0:=by rw [<-qca];exact norm_ne_zero_iff.mpr (vj h₁)
 change ‖vec z.2/vec z.1‖=1
 rw [wc,qca,qca,<-e,div_self hp]
lemma qkp {P:FF CC} {z:qf}
  (h:z∈qt P.offDiag lengthOf):
  z.1∈(domain P (qma z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=qn.mp h
 obtain ⟨hx,hy,hne⟩:=kx.mp h₁
 obtain ⟨hx',hy',_⟩:=kx.mp h₂
 rw [kx,jn,jn,first,second (vj h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma qaT {P:FF CC} {z:qf} (h:z∈qt P.offDiag lengthOf):
  2<=k P (qma z):=by
 obtain ⟨hx,hy,hne⟩:=kx.mp (qkp h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
end qb
end qa
end
section
open Finset
namespace qa.qb
def qi (E:FF qe) (g:qb):=E.filter fun a=>g.act a.1=a.2
def pop (E:FF qe) (g:qb):RR:=(qi E g).card
def mass (P:FF CC) (g:qb):RR:=k P g
@[simp] theorem qu {E:FF qe} {g:qb} {a:qe}:
  a∈qi E g<->a∈E∧g.act a.1=a.2:=kc
lemma qci (E:FF qe) (g:qb):0<=pop E g:=ke _
lemma qdP (P:FF CC) (g:qb):0<=mass P g:=ke _
lemma vD (P:FF CC) (g:qb):mass P g<=(#P:RR):=kk.mpr (k_le ..)
lemma qch {E F:FF qe} (h:E⊆F) (g:qb):
  pop E g<=pop F g:=kk.mpr (km (ua _ h))
lemma jo (P:FF CC) (g:qb):pop (P×ˢ P) g=mass P g:=by
 have he:qi (P×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [qu,kq,kg,jn]
  constructor
  · rintro ⟨⟨hx,hy⟩,ha⟩
    exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,kE _ (fun x y h=>congrArg Prod.fst h)]
 rfl
lemma qek {P:FF CC} {E:FF qe} (h:E⊆P×ˢ P) (g:qb):
  pop E g<=mass P g:=(qch h g).trans_eq (jo P g)
def qg (C:RR):Prop:=
 ∀ P:FF CC,∀ E⊆P×ˢ P,∀ (G:FF qb) (t N:RR),
  2<=t->t<=N->#P<=N*t->#E<=N^2->
  (∀ g∈G,‖g.u‖=1)->(∀ g∈G,t<=pop E g)->
  (#G:RR)*t^2<=C*N*#E
lemma qlT (h:
  ∃ C:RR,1<=C∧∀ P:FF CC,∀ E⊆P×ˢ P,
  ∀ (G:FF (CC ×CC)) (t N:RR),2<=t->t<=N->#P<=N*t->#E<=N^2->
  (∀ g∈G,‖g.1‖=1)->
  (∀ g∈G,t<=((E.filter fun p=>g.1*p.1+g.2=p.2).card:RR))->
  (#G:RR)*t^2<=C*N*#E):∃ C:RR,1<=C∧qg C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:qb):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [<-kE G inj]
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
def L (n:ℕ):RR:=Real.log (2*(n:RR))
def W (n:ℕ):RR:=Real.log (L n)
def ratio (P:FF CC):RR:=
 (distinctDistances P:RR)*Real.sqrt (L #P)/#P
structure qaf where
 K:Subfield CC
 [nf:NumberField K]
 stable:∀ z∈K,conj z∈K
instance (F:qaf):NumberField F.K:=F.nf
def qaf.degree (F:qaf):ℕ:=Module.finrank ℚ F.K
structure qfr (P:FF CC) (F:qaf) where
 u:CC
 v:CC
 hu:u≠0
 image:∀ z∈P,u*z+v∈F.K
def qaD (P:FF CC) (d:RR):Prop:=
 ∃ F:qaf,(F.degree:RR)<=d∧Nonempty (qfr P F)
end qa
end
section
open Finset
namespace qa.qb
variable {C:RR} {G:FF qb} {P:FF CC} {E:FF qe} {l u:RR}
lemma qg.qfE (hC:qg C) (hE:E⊆P×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) {t N:RR} (ht:2<=t) (htn:t<=N)
  (hn:(#P:RR)<=N*t) (hg:∀ g∈G,t<=pop E g):
  (#G:RR)*t^2<=C*(N+Real.sqrt #E)*#E:=by
 have ht':0<=t:=by linarith
 have hn':=ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (uI (zp _))) _ _ hu hg
 ·exact hn.trans (kb (uI (zp _)) ht')
 ·exact (Real.sq_sqrt (ke #E)).symm.le.trans
    (ku (zp _) (le_add_of_nonneg_left hn') 2)
lemma qg.band (hC:qg C) (hc:0<=C) (hE:E⊆P×ˢ P)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2<=l) (hlu:l<=u)
  (hg:∀ g∈G,l<=pop E g∧pop E g<=u):
  let D:=C*(u+#P/l+Real.sqrt #E)*#E
  (∑ g∈G,pop E g^2)<=8*D*(1+Real.log u-Real.log l)∧
    (∑ g∈G,pop E g)*l<=4*D:=by
 have hl':0<l:=by linarith
 have hu':=hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.qfE hE (fun _ h=>hu _ (hH h)) (hl.trans ht)
  (ht'.trans (uI (by positivity))) _ hG
 exact (kR (hl'.trans_le ht)).mp
  ((zK (ke _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
lemma qg.qbO (hC:qg C) (hc:0<=C)
  (hu:∀ g∈G,‖g.u‖=1) (hl:2<=l) (hlu:l<=u)
  (hg:∀ g∈G,l<=mass P g∧mass P g<=u):
  (∑ g∈G,mass P g^2)<=8*(C*#P^3)*(1+Real.log u-Real.log l)∧
    (∑ g∈G,mass P g)*l<=4*(C*#P^3):=by
 apply dyadic (by positivity) (by linarith:0<l) hlu _ hg
 intro H hH t ht _ hG
 obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
 ·simp only [he,zf,wy,uM]
  positivity
 have ht':1<=t:=by linarith
 have hh:=hC P (P×ˢ P) (Subset.refl _) H t #P (hl.trans ht)
  ((hG g hg').trans (vD ..)) (uY (ke _) ht')
  (by rw [ud,ul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (jo P g).symm)
 rw [ud,ul] at hh
 exact hh.trans_eq (by ring)
lemma qg.second (hC:qg C) (hc:0<=C)
  (hu:∀ g∈G,‖g.u‖=1) (hg:∀ g∈G,2<=mass P g):
  (∑ g∈G,mass P g^2)<=16*C*#P^3*L #P:=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty]
  by_cases h:#P=0
  ·simp [h]
  have hl:0<=L #P:=ze (by
    have:(1:RR)<=#P:=by exact_mod_cast Nat.pos_of_ne_zero h
    linarith)
  positivity
 have hn:=(hg g hg').trans (vD ..)
 have hn':0<(#P:RR):=by linarith
 have h:=(hC.qbO hc hu uC hn (fun g h=>⟨hg g h,vD ..⟩)).1
 apply h.trans
 have hh:1+Real.log #P-Real.log 2<=2*L #P:=by
  rw [L,Real.log_mul (by norm_num) hn'.ne']
  linarith [zG,ze (show (1:RR)<=#P by linarith)]
 exact (ka hh (by positivity:0<=8*(C*(#P:RR)^3))).trans_eq (by ring)
end qa.qb
namespace qa.qb
variable {C H:RR} {P:FF CC} {G:FF qb}
def qs (P:FF CC) (H:RR) (g:qb):Prop:=
 ‖g.u‖=1∧H^2<=mass P g∧mass P g<=#P/H^2
lemma qs.unit {g:qb} (h:qs P H g):‖g.u‖=1:=h.1
lemma qba {g:qb} (hH:2<=H) (h:qs P H g):
  H<=H^2∧H^2<=(#P:RR)∧(#P:RR)/H^2<=#P/H∧
  (#P:RR)/H<=#P:=by
 have hh:H<=H^2:=by nlinarith
 exact ⟨hh,h.2.1.trans (vD ..),
  zK (ke _) (by linarith) hh,
  div_le_self (ke _) (by linarith)⟩
lemma qg.qik (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hg:∀ g∈G,qs P H g):
  (∑ g∈G,mass P g)*H^2<=4*(C*#P^3):=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty,uM]
  positivity
 obtain ⟨hh,hn,-⟩:=qba hH (hg _ hg')
 exact (hC.qbO hc (fun g h=>(hg g h).unit) (hH.trans hh) hn
  (fun g h=>⟨(hg g h).2.1,vD ..⟩)).2
lemma qdO {n:ℕ} (hn:(1:RR)<=n):1/2<=L n:=by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:RR)≠0)]
 linarith [ze hn,zG]
lemma jm (n:ℕ):0<=L n:=by
 by_cases hn:n=0
 ·simp [L,hn]
 exact kl (by norm_num) (qdO (by exact_mod_cast Nat.pos_of_ne_zero hn))
lemma qg.qdU (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hg:∀ g∈G,qs P H g)
  {E:FF qe} (hE:E⊆P×ˢ P) (he:∀ g∈G,H<=pop E g):
  (∑ g∈G,pop E g^2)<=
    16*C*L #P*(Real.sqrt #E+2*(#P/H))*#E:=by
 have hl:=jm #P
 have hh:0<H:=by linarith
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 obtain ⟨h₁,h₂,h₃,h₄⟩:=qba hH (hg _ hg')
 have hup (g) (h:g∈G):=(qek hE g).trans ((hg _ h).2.2.trans h₃)
 have hn:=(he g hg').trans (hup g hg')
 have hu:=hh.trans_le hn
 have h:=(hC.band hc hE (fun g h=>(hg g h).unit) hH hn
  (fun g h=>⟨he g h,hup g h⟩)).1
 have hlog:1+Real.log (#P/H)-Real.log H<=2*L #P:=by
  rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
  linarith [zG,zv hu h₄,ze (show 1<=H by linarith),
    ze (show (1:RR)<=#P by linarith)]
 apply h.trans
 apply (ka hlog (by positivity)).trans_eq
 ring
set_option maxHeartbeats 1800000 in
lemma qg.selected (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hg:∀ g∈G,qs P H g)
  {ι:Type*} [DecidableEq ι] {I:FF ι} (E:ι->FF qe)
  (hE:∀ i∈I,E i⊆P×ˢ P) (mark:qb->ι) (hm:∀ g∈G,mark g∈I):
  (∑ g∈G,pop (E (mark g)) g^2)<=
    4*(C*#P^3)/H+16*C*L #P*
      ∑ i∈I,(Real.sqrt (E i).card+2*(#P/H))*(E i).card:=by
 have hh:0<H:=by linarith
 let Y:=G.filter fun g=>H<=pop (E (mark g)) g
 let Z:=G.filter fun g=>¬H<=pop (E (mark g)) g
 have hlo:∑ g∈Z,pop (E (mark g)) g^2<=4*(C*#P^3)/H:=by
  have h₁:=hC.qik hc hH (fun g h=>hg g ((ki _ _:Z⊆G) h))
  calc
    _<=∑ g∈Z,mass P g*H:=by
      apply kt
      intro g h
      obtain ⟨ha,hb⟩:=kc.mp h
      rw [sq]
      exact kP (qek (hE _ (hm g ha)) g) (wF hb)
        (qci ..) (qdP ..)
    _<=_:=by rw [<-wr,kS hh,ks,<-sq];exact h₁
 have hhi:∑ g∈Y,pop (E (mark g)) g^2<=
    16*C*L #P*∑ i∈I,(Real.sqrt (E i).card+2*(#P/H))*(E i).card:=by
  rw [<-sum_fiberwise_of_maps_to (g:=mark) (t:=I)
    (fun g h=>hm g (kc.mp h).1),uz]
  apply kt
  intro i hi
  let U:=Y.filter fun g=>mark g=i
  have hU (g) (h:g∈U):g∈Y∧mark g=i:=kc.mp h
  calc
    _=∑ g∈U,pop (E i) g^2:=
      kF rfl fun g h=>by rw [(hU g h).2]
    _<=_:=by
      rw [<-ks]
      apply hC.qdU hc hH (fun g h=>hg g (kc.mp (hU g h).1).1) (hE i hi)
      intro g h
      rw [<-(hU g h).2]
      exact (kc.mp (hU g h).1).2
 rw [<-sum_filter_add_sum_filter_not G (fun g=>H<=pop (E (mark g)) g),wW]
 exact kr hlo hhi
set_option maxHeartbeats 1800000 in
lemma qg.qkm (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hg:∀ g∈G,qs P H g)
  {ι:Type*} [DecidableEq ι] {I:FF ι} (E:ι->FF qe)
  (hE:∀ i∈I,E i⊆P×ˢ P) (mark:qb->ι) (hm:∀ g∈G,mark g∈I)
  (hsize:∑ i∈I,(E i).card<=#P^2)
  {δ:RR} (hd:1/H<=δ) (he:∀ i∈I,((E i).card:RR)<=(δ*#P)^2):
  (∑ g∈G,pop (E (mark g)) g^2)<=64*δ*C*#P^3*L #P:=by
 have hh:0<H:=by linarith
 have hδ:0<=δ:=kl (by positivity) hd
 have hl:=jm #P
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 have hn:1/2<=L #P:=qdO (by linarith [(qba hH (hg _ hg')).2.1,
  (qba hH (hg _ hg')).1])
 have ht:(#P:RR)/H<=δ*#P:=by
  simpa [div_eq_mul_inv,kQ] using kb hd
    (ke (α:=RR) #P)
 have hm':(∑ i∈I,(Real.sqrt (E i).card+2*(#P/H))*(E i).card)<=
    (3*(δ*#P))*#P^2:=by
  have hct:∑ i∈I,((E i).card:RR)<=(#P:RR)^2:=by exact_mod_cast hsize
  apply kl _ (ka hct (by positivity:0<=3*(δ*#P)))
  rw [uz]
  apply kt
  intro i hi
  have he':=Real.sqrt_le_sqrt (he _ hi)
  rw [Real.sqrt_sq (by positivity)] at he'
  exact kb (by linarith) (ke _)
 have hh':4*(C*#P^3)/H<=16*δ*C*#P^3*L #P:=by
  have hδ':1/H<=4*δ*L #P:=by nlinarith
  rw [one_div] at hδ'
  rw [div_eq_mul_inv]
  linarith only [kb hδ' (by positivity:0<=4*(C*#P^3))]
 apply (hC.selected hc hH hg E hE mark hm).trans
 linarith only [hh',ka hm' (by positivity:0<=16*C*L #P)]
end qa.qb
namespace qa.qb
abbrev all (P:FF CC):=qt P.offDiag lengthOf
def left (z:qf):=(z.1.1,z.2.1)
def right (z:qf):=(z.1.2,z.2.2)
variable {P:FF CC} {S:FF qf} {G:FF qb} {C H:RR}
lemma qS {z:qf} (h:z∈all P):
  left z∈qi (P×ˢ P) (qma z):=by
 obtain ⟨h₁,h₂,-⟩:=qn.mp h
 exact qu.mpr ⟨kq.mpr ⟨(kx.mp h₁).1,(kx.mp h₂).1⟩,first z⟩
lemma jp {z:qf} (h:z∈all P):
  right z∈qi (P×ˢ P) (qma z):=by
 obtain ⟨h₁,h₂,-⟩:=qn.mp h
 exact qu.mpr ⟨kq.mpr ⟨(kx.mp h₁).2.1,(kx.mp h₂).2.1⟩,
  second (vj h₁)⟩
lemma vW (hs:S⊆all P) (hg:∀ z∈S,qma z∈G)
  (E F:qb->FF qe) (he:∀ z∈S,left z∈E (qma z))
  (hf:∀ z∈S,right z∈F (qma z)):
  (#S:RR)<=∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [kp (s:=S) (t:=G) (f:=qma) hg,uq]
 apply kt
 intro g _
 unfold pop
 rw [<-ul,<-ud]
 apply kk.mpr
 apply uv (fun z=>(left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=kc.mp hz
  have hz:z∈S:=hz'
  exact kq.mpr ⟨qu.mpr ⟨he z hz,(qu.mp (qS (hs hz))).2⟩,
    qu.mpr ⟨hf z hz,(qu.mp (jp (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma vQ (hs:S⊆all P):
  (#S:RR)<=∑ g∈S.image qma,mass P g^2:=by
 have h:=vW hs (G:=S.image qma) (fun _ hz=>kf _ hz)
  (fun _=>P×ˢ P) (fun _=>P×ˢ P)
  (fun _ hz=>(qu.mp (qS (hs hz))).1)
  (fun _ hz=>(qu.mp (jp (hs hz))).1)
 simpa only [jo,sq] using h
set_option maxHeartbeats 1800000 in
lemma qg.marked (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hs:S⊆all P) (hg:∀ z∈S,qs P H (qma z))
  {ι:Type*} [DecidableEq ι] {I:FF ι} (E:ι->FF qe)
  (hE:∀ i∈I,E i⊆P×ˢ P) (mark:qb->ι)
  (hm:∀ z∈S,mark (qma z)∈I∧left z∈E (mark (qma z)))
  (hsize:∑ i∈I,(E i).card<=#P^2)
  {δ:RR} (hd:1/H<=δ^2) (hd':0<=δ) (he:∀ i∈I,((E i).card:RR)<=(δ^2*#P)^2):
  (#S:RR)<=32*δ*C*#P^3*L #P:=by
 let G:=S.image qma
 have hG (g) (h:g∈G):qs P H g∧mark g∈I:=by
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  exact ⟨hg z hz,(hm z hz).1⟩
 have h:=vW hs (G:=G) (fun _ hz=>kf _ hz)
  (fun g=>E (mark g)) (fun _=>P×ˢ P) (fun z hz=>(hm z hz).2)
  (fun _ hz=>(qu.mp (jp (hs hz))).1)
 simp_rw [jo] at h
 have h₁:=hC.qkm hc hH (fun g hg=>(hG g hg).1) E hE mark
  (fun g hg=>(hG g hg).2) hsize hd he
 have h₂:=hC.second hc (G:=G) (P:=P) (fun g hg=>(hG g hg).1.unit)
  (fun g hg=>(show 2<=H^2 by nlinarith).trans (hG g hg).1.2.1)
 have hl:=jm #P
 apply (pow_le_pow_iff_left₀ (ke _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (ku (ke _) h 2).trans
 apply (sum_mul_sq_le_sq_mul_sq G (fun g=>pop (E (mark g)) g) (mass P)).trans
 exact (kP h₁ h₂ (kI (fun _ _=>uV _)) (by positivity)).trans_eq (by ring)
lemma vA (hs:S⊆all P) (g) (hg:g∈S.image qma):
  ‖g.u‖=1∧2<=mass P g:=by
 obtain ⟨z,hz,rfl⟩:=kg.mp hg
 exact ⟨unit (hs hz),by unfold mass;exact_mod_cast qaT (hs hz)⟩
lemma qg.qgF (hC:qg C) (hc:0<=C) (P:FF CC):
  (energy P:RR)<=16*C*#P^3*L #P:=by
 have ht:=vA (Subset.refl (all P))
 exact (vQ (Subset.refl (all P))).trans
  (hC.second hc (fun _ h=>(ht _ h).1) (fun _ h=>(ht _ h).2))
lemma qg.qda (hC:qg C) (hc:0<=C)
  (hs:S⊆all P) {l u:RR} (hl:2<=l) (hu:l<=u)
  (hg:∀ z∈S,l<=mass P (qma z)∧mass P (qma z)<=u):
  (#S:RR)<=8*(C*#P^3)*(1+Real.log u-Real.log l):=by
 apply (vQ hs).trans
 apply (hC.qbO hc (fun g h=>(vA hs g h).1) hl hu _).1
 intro g h
 obtain ⟨z,hz,rfl⟩:=kg.mp h
 exact hg z hz
set_option maxHeartbeats 1800000 in
lemma qg.outside (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hs:S⊆all P) (hg:∀ z∈S,¬qs P H (qma z)):
  (#S:RR)<=64*C*#P^3*Real.log H:=by
 have hh:0<H:=by linarith
 have hl:=(Real.log_two_gt_d9.trans_le (zv (by norm_num) hH))
 obtain he|⟨z,hz⟩:=S.eq_empty_or_nonempty
 ·have:0<=Real.log H:=by linarith
  rw [he,zf,wy]
  positivity
 have hk (w) (hw:w∈S):2<=mass P (qma w):=by
  unfold mass
  exact_mod_cast qaT (hs hw)
 have hn:=(hk z hz).trans (vD ..)
 have hn':0<(#P:RR):=by linarith
 let B (w:qf):=mass P (qma w) < H^2
 let l:=max 2 ((#P:RR)/H^2)
 have hl':2<=l:=le_max_left ..
 have hln:l<=#P:=max_le hn (div_le_self hn'.le (by nlinarith))
 have h1:=hC.qda hc ((ki B S).trans hs) uC
  (show 2<=H^2 by nlinarith) (fun w h=>⟨hk w (kc.mp h).1,(kc.mp h).2.le⟩)
 have h2:=hC.qda hc ((ki (fun w=>¬B w) S).trans hs) hl' hln (by
  intro w hw
  obtain ⟨hw',hb⟩:=kc.mp hw
  refine ⟨max_le (hk _ hw') (wF fun he=> ?_),vD ..⟩
  exact hg w hw' ⟨unit (hs hw'),wY hb,he⟩)
 have h3:=zv (show 0<(#P:RR)/H^2 by positivity)
  (show (#P:RR)/H^2<=l from le_max_right ..)
 rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
 rw [Real.log_pow] at h1
 push_cast at h1 h3
 rw [<-uc (s:=S) B,um]
 apply (kr h1 h2).trans
 have h4:(1+2*Real.log H-Real.log 2)+(1+Real.log #P-Real.log l)<=8*Real.log H:=
  by linarith [zG]
 linarith only [ka h4 (by positivity:0<=8*(C*#P^3))]
end qa.qb
end
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace qa
lemma L_pos {n:ℕ} (hn:1<=n):0<L n:=by
 apply Real.log_pos
 have:1<=(n:RR):=by exact_mod_cast hn
 linarith
lemma qfp {n m:ℕ} (hn:1<=n) (h:n<=m):L n<=L m:=by
 unfold L
 apply zv (by positivity)
 gcongr
lemma qfo {n:ℕ} (hn:2<=n):L n<=2*Real.log (n:RR):=by
 have h:(2:RR)<=n:=by exact_mod_cast hn
 unfold L
 rw [Real.log_mul (by norm_num) (by positivity),zM]
 exact wM (zv (by norm_num) h) _
lemma qkE:Tendsto L atTop atTop:=
 Real.tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:RR) < 2 by norm_num))
lemma qkF:Tendsto W atTop atTop:=
 Real.tendsto_log_atTop.comp qkE
lemma qep {P:FF CC} (hp:1<=#P) (b:RR):
  ratio P<=b<->(distinctDistances P:RR)<=b*#P/Real.sqrt (L #P):=by
 unfold ratio
 rw [kR (by positivity),kS (Real.sqrt_pos.2 (L_pos hp))]
end qa
end
section
open Finset
namespace qa.qb
variable {A B P:FF CC} {G:FF qb} {C:RR}
def cross (A B:FF CC):FF qf:=
 (A.offDiag×ˢ B.offDiag).filter fun z=>lengthOf z.1=lengthOf z.2
lemma qbZ {z:qf}:
  z∈cross A B<->z.1∈A.offDiag∧z.2∈B.offDiag∧lengthOf z.1=lengthOf z.2:=by
 simp [cross,and_assoc]
lemma qgm (A B:FF CC):
  (cross A B).card^2<=energy A*energy B:=by
 let S:=distanceSet A∪distanceSet B
 have ha:∀ p∈A.offDiag,lengthOf p∈S:=
  fun _ h=>ub _ (kf _ h)
 have hb:∀ p∈B.offDiag,lengthOf p∈S:=
  fun _ h=>ue _ (kf _ h)
 let f:=fun z:qf=>lengthOf z.1
 have hf:Set.MapsTo f ↑(cross A B) (↑S:Set RR):=fun _ h=>ha _ (qbZ.mp h).1
 have he (d:RR):((cross A B).filter (fun z=>f z=d))=
    (A.offDiag.filter (fun p=>lengthOf p=d))×ˢ
      B.offDiag.filter (fun p=>lengthOf p=d):=by
  ext z
  simp only [kc,qbZ,kq,f]
  grind
 unfold energy
 rw [qbB ha,qbB hb,kp hf]
 simp_rw [he,ud]
 exact sum_mul_sq_le_sq_mul_sq S _ _
lemma qig (A B:FF CC) (g:qb) (hg:‖g.u‖=1):
  (qi (A×ˢ B) g).offDiag.card<=
    ((cross A B).filter fun z=>qma z=g).card:=by
 apply uv (fun z=>(left z,right z))
 ·rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
  obtain ⟨h₁,h₂,hne⟩:=kx.mp hz
  obtain ⟨h₁,e₁⟩:=qu.mp h₁
  obtain ⟨h₂,e₂⟩:=qu.mp h₂
  change g.act x=u at e₁
  change g.act y=v at e₂
  subst u v
  have hx:x≠y:=fun h=>hne (by simp [h])
  have hxy:(x,y)∈A.offDiag:=
    kx.mpr ⟨(kq.mp h₁).1,(kq.mp h₂).1,hx⟩
  apply kc.mpr
  refine ⟨qbZ.mpr ⟨hxy,kx.mpr ⟨(kq.mp h₁).2,
    (kq.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
  apply qdl hx
  ·exact first ((x,y),(g.act x,g.act y))
  ·exact second (z:=((x,y),(g.act x,g.act y))) (vj hxy)
 ·intro z _ w _ h
  exact congrArg (fun z=>(left z,right z)) h
lemma qgn (A B:FF CC) (hu:∀ g∈G,‖g.u‖=1):
  (∑ g∈G,if 2<=pop (A×ˢ B) g then pop (A×ˢ B) g^2 else 0)<=
    2*((cross A B).card:RR):=by
 have ht:=kp (s:=cross A B) (f:=qma)
  (t:=G∪(cross A B).image qma) (fun z h=>ue _ (kf _ h))
 rw [ht,uq,uz]
 apply kl _ (kv (wh (s₂:=(cross A B).image qma))
  (fun _ _ _=>by positivity))
 apply kt
 intro g h
 have h':=qig A B g (hu g h)
 rw [offDiag_card] at h'
 unfold pop
 split
 ·rename_i hj
  have hj':2<=(qi (A×ˢ B) g).card:=by exact_mod_cast hj
  exact_mod_cast (show (qi (A×ˢ B) g).card^2<=
    2*((cross A B).filter fun z=>qma z=g).card by
      rw [sq]
      have hm:=Nat.mul_le_mul_left (qi (A×ˢ B) g).card hj'
      omega)
 positivity
lemma qg.qdk (hC:qg C) (hc:0<=C) (ha:A⊆P):
  (energy A:RR)<=16*C*#A^3*L #P:=by
 apply (hC.qgF hc A).trans
 by_cases h:1<=#A
 ·exact ka (qfp h (km ha)) (by positivity)
 have h':#A=0:=by omega
 simp [h']
lemma qg.qgl (hC:qg C) (hc:0<=C)
  (ha:A⊆P) (hb:B⊆P):
  ((cross A B).card:RR)<=
    16*C*L #P*((#A:RR)*#B)*Real.sqrt ((#A:RR)*#B):=by
 have hl:=jm #P
 apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply kl (b:=(energy A:RR)*energy B)
 ·exact_mod_cast qgm A B
 apply (kP (hC.qdk hc ha) (hC.qdk hc hb) (by positivity) (by positivity)).trans_eq
 rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
 ring
def charge (A B:FF CC) (g:qb):RR:=
 (if 2<=pop (A×ˢ B) g then pop (A×ˢ B) g^2 else 0)/
  Real.sqrt ((#A:RR)*#B)
lemma vP (A B:FF CC) (g:qb):0<=charge A B g:=by
 unfold charge
 split <;> positivity
lemma qg.qfV (hC:qg C) (hc:0<=C)
  (ha:A⊆P) (hb:B⊆P) (hu:∀ g∈G,‖g.u‖=1):
  (∑ g∈G,charge A B g)<=32*C*L #P*((#A:RR)*#B):=by
 unfold charge
 rw [<-sum_div]
 have hl:=jm #P
 by_cases h:(#A:RR)*#B=0
 ·simp [h]
 rw [kR (Real.sqrt_pos.mpr (wT (by positivity) (Ne.symm h)))]
 linarith [qgn A B hu,hC.qgl hc ha hb]
end qa.qb
namespace qa
open qb
structure qmg (ι κ:Type*) where
 U:FF CC
 X:CC->ι
 Y:CC->κ
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b:RR} {G:FF qb} {g:qb} {c:ι×κ}
def src (i:ι):=d.U.filter fun x=>d.X x=i
def tgt (j:κ):=d.U.filter fun x=>d.Y x=j
def rows:=d.U.image d.X
def cols:=d.U.image d.Y
def labels (a:qe):=(d.X a.1,d.Y a.2)
def rect (c:ι×κ):=d.src c.1×ˢ d.tgt c.2
def sizeX (i:ι):=((d.src i).card:RR)
def sizeY (j:κ):=((d.tgt j).card:RR)
def area (c:ι×κ):=d.sizeX c.1*d.sizeY c.2
def hits (g:qb):=qi (d.U×ˢ d.U) g
def edges (g:qb):=(d.hits g).image d.labels
def count (g:qb) (c:ι×κ):=pop (d.rect c) g
def volume (g:qb):=∑ c∈d.edges g,d.area c
def cost (g:qb):=∑ c∈d.edges g,charge (d.src c.1) (d.tgt c.2) g
omit [DecidableEq κ] in
lemma qeU:∑ i∈d.rows,d.sizeX i=(d.U.card:RR):=by
 unfold sizeX src rows
 rw [<-uq,<-kp (fun _ hx=>kf _ hx)]
omit [DecidableEq ι] in
lemma qeV:∑ j∈d.cols,d.sizeY j=(d.U.card:RR):=by
 unfold sizeY tgt cols
 rw [<-uq,<-kp (fun _ hx=>kf _ hx)]
lemma qeT:∑ c∈d.rows×ˢ d.cols,d.area c=(d.U.card:RR)^2:=by
 rw [sum_product]
 simp only [area,<-uz,d.qeV,<-wr,d.qeU,sq]
omit [DecidableEq κ] in
lemma qbh {i:ι} (hi:i∈d.rows):0<d.sizeX i:=by
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 exact kB.mpr (card_pos.mpr ⟨x,kc.mpr ⟨hx,rfl⟩⟩)
omit [DecidableEq ι] in
lemma qeK {j:κ} (hj:j∈d.cols):0<d.sizeY j:=by
 obtain ⟨x,hx,rfl⟩:=kg.mp hj
 exact kB.mpr (card_pos.mpr ⟨x,kc.mpr ⟨hx,rfl⟩⟩)
lemma qai (c):0<=d.area c:=by unfold area sizeX sizeY;positivity
lemma qfg (g):0<=d.volume g:=kI (fun c _=>d.qai c)
lemma qbF (g c):0<=d.count g c:=by unfold count pop;positivity
lemma vS (g:qb):d.edges g⊆d.rows×ˢ d.cols:=by
 intro c h
 obtain ⟨a,ha,rfl⟩:=kg.mp h
 obtain ⟨hx,hy⟩:=kq.mp (qu.mp ha).1
 exact kq.mpr ⟨kf _ hx,kf _ hy⟩
lemma vf (hc:c∈d.edges g):0<d.sizeX c.1∧0<d.sizeY c.2:=by
 obtain ⟨hx,hy⟩:=kq.mp (d.vS g hc)
 exact ⟨d.qbh hx,d.qeK hy⟩
lemma qij {a:qe}:a∈d.rect c<->a∈d.U×ˢ d.U∧d.labels a=c:=by
 simp [rect,src,tgt,labels,Prod.ext_iff,and_assoc,and_left_comm]
lemma qaS (g c):
  (d.hits g).filter (fun a=>d.labels a=c)=qi (d.rect c) g:=by
 ext a
 simp only [hits,kc,qu,qij]
 tauto
lemma qbE (hC:qg C) (hc:0<=C)
  (hd:d.U⊆P) (hu:∀ g∈G,‖g.u‖=1):
  (∑ g∈G,d.cost g)<=32*C*L #P*(#P:RR)^2:=by
 apply kl (b:=∑ g∈G,∑ c∈d.rows×ˢ d.cols,charge (d.src c.1) (d.tgt c.2) g)
 ·exact kt fun g _=>kv
    (d.vS g) (fun _ _ _=>vP ..)
 rw [sum_comm]
 have hl:=jm #P
 apply kl (b:=32*C*L #P*(d.U.card:RR)^2)
 ·rw [<-qeT,uz]
  exact kt fun c _=>hC.qfV hc
    ((ki _ _).trans hd) ((ki _ _).trans hd) hu
 gcongr
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {b T:RR} {g:qb} {c:ι×κ}
structure qM (b:RR) (g:qb):Prop where
 row:∀ i∈d.rows,(((d.edges g).filter fun c=>c.1=i).card:RR)<=b
 col:∀ j∈d.cols,(((d.edges g).filter fun c=>c.2=j).card:RR)<=b
variable {d}
lemma qM.sizeX (h:d.qM b g):
  ∑ c∈d.edges g,d.sizeX c.1<=b*d.U.card:=by
 have t:=qaA (f:=Prod.fst)
  (fun c hc=>(kq.mp (d.vS g hc)).1) h.row d.sizeX
  (fun _ hi=>(d.qbh hi).le)
 rwa [qeU] at t
lemma qM.sizeY (h:d.qM b g):
  ∑ c∈d.edges g,d.sizeY c.2<=b*d.U.card:=by
 have t:=qaA (f:=Prod.snd)
  (fun c hc=>(kq.mp (d.vS g hc)).2) h.col d.sizeY
  (fun _ hi=>(d.qeK hi).le)
 rwa [qeV] at t
lemma qM.card (h:d.qM b g):((d.edges g).card:RR)<=b*d.rows.card:=by
 simpa using qaA (f:=Prod.fst)
  (fun c hc=>(kq.mp (d.vS g hc)).1) h.row
  (fun _=>1) (fun _ _=>zq)
variable (d)
structure je (P:FF CC) (T:RR) (g:qb) (c:ι×κ):Prop where
 loX:mass P g*d.sizeX c.1<=d.count g c*#P*T
 loY:mass P g*d.sizeY c.2<=d.count g c*#P*T
 hi:d.count g c*#P<=mass P g*T*Real.sqrt (d.area c)
 coverage:(#P:RR)*d.sizeX c.1<=T^4*d.volume g
variable {d}
lemma je.compare (hr:d.je P T g c) (hk:0< mass P g) (ht:1<=T)
  (he:c∈d.edges g):
  d.sizeX c.1<=T^4*d.sizeY c.2∧d.sizeY c.2<=T^4*d.sizeX c.1∧
  d.count g c*#P<=mass P g*T^3*d.sizeX c.1∧
  d.count g c*#P<=mass P g*T^3*d.sizeY c.2:=
 je.qbA hk (d.vf he).1 (d.vf he).2 ht hr.loX hr.loY hr.hi
end qmg
end qa
namespace qa
open qb
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ]
def freq (A:FF α) (f:α->β) (y:β):RR:=(A.filter fun x=>f x=y).card
lemma jh {A:FF α} {B:FF β} {f:α->β}
  (h:∀ x∈A,f x∈B):∑ y∈B,freq A f y=(#A:RR):=by
 unfold freq
 rw [<-uq,<-kp h]
lemma va (A:FF α) (f:α->β) (y:β):0<=freq A f y:=
 ke _
lemma qdt {A:FF α} {B:FF β} {f:α->β}
  (h:∀ x∈A,f x∈B) (g:β->γ) (z:γ):
  freq A (g ∘ f) z=∑ y∈B with g y=z,freq A f y:=by
 let S:=A.filter fun x=>g (f x)=z
 have hh:∀ x∈S,f x∈B.filter fun y=>g y=z:=by
  intro x hx
  obtain ⟨ha,hb⟩:=kc.mp hx
  exact kc.mpr ⟨h _ ha,hb⟩
 change (#S:RR)=_
 rw [<-jh hh]
 apply kF rfl
 intro y hy
 have h':=(kc.mp hy).2
 have he:(S.filter fun x=>f x=y)=(A.filter fun x=>f x=y):=by
  ext x
  simp only [S,kc]
  grind
 simp only [freq,he]
lemma qdu {δ:Type*} (A:FF α) (D:FF δ) (f:α->β)
  (g:δ->γ) (z:β×γ):
  freq (A×ˢ D) (Prod.map f g) z=freq A f z.1*freq D g z.2:=by
 have h:((A×ˢ D).filter fun x=>Prod.map f g x=z)=
    (A.filter fun x=>f x=z.1)×ˢ (D.filter fun x=>g x=z.2):=by
  ext x
  simp [Prod.ext_iff,and_assoc,and_left_comm]
 rw [freq,h,ud,ul]
 rfl
lemma qha {δ:Type*} {A:FF α} {D:FF δ} {B:FF β}
  {f:α->β} {g:δ->β} (hf:∀ a∈A,f a∈B) (hg:∀ a∈D,g a∈B)
  {n k:RR} (hn:0<=n) (hk:0<=k)
  (he:∀ y∈B,freq A f y*n<=k*freq D g y) (l:β×β->γ) (z:γ):
  freq (A×ˢ A) (l ∘ Prod.map f f) z*n^2<=
    k^2*freq (D×ˢ D) (l ∘ Prod.map g g) z:=by
 have h₁:∀ p∈A×ˢ A,Prod.map f f p∈B×ˢ B:=by
  intro p h
  exact kq.mpr ⟨hf _ (kq.mp h).1,hf _ (kq.mp h).2⟩
 have h₂:∀ p∈D×ˢ D,Prod.map g g p∈B×ˢ B:=by
  intro p h
  exact kq.mpr ⟨hg _ (kq.mp h).1,hg _ (kq.mp h).2⟩
 rw [qdt h₁,qdt h₂,wr,uz]
 apply kt
 intro p h
 rw [qdu,qdu]
 obtain ⟨ha,hb⟩:=kq.mp (kc.mp h).1
 have hx:=kP (he _ ha) (he _ hb)
  (kG (va ..) hn) (kG hk (va ..))
 linarith
end qa
namespace qa
open qb
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {T:RR} {g:qb} {c:ι×κ}
variable {d}
lemma qhk (ht:1<=T)
  (hi:mass P g*T*Real.sqrt (d.area c) < d.count g c*#P)
  (he:0<d.area c):
  d.count g c*mass P g*T<=
    mass P g*T+#P*charge (d.src c.1) (d.tgt c.2) g:=by
 have h₀:=d.qbF g c
 have hk:0<=mass P g:=by unfold mass;positivity
 have hp:0<T:=by linarith
 by_cases hj:2<=d.count g c
 ·apply zh (by positivity)
  change _<=(#P:RR)*((if 2<=d.count g c then d.count g c^2 else 0)/Real.sqrt (d.area c))
  rw [if_pos hj,<-uP,kS (Real.sqrt_pos.mpr he)]
  linarith [ka hi.le h₀]
 ·have hj':d.count g c<=1:=by
    unfold count pop at hj ⊢
    push Not at hj
    have h:(qi (d.rect c) g).card<2:=by exact_mod_cast hj
    exact_mod_cast (show (qi (d.rect c) g).card<=1 by omega)
  have hch:=vP (d.src c.1) (d.tgt c.2) g
  have hx:=kb (kb hj' hk) hp.le
  rw [uG] at hx
  exact wG hx (by positivity)
lemma qfH (ht:1<=T) (he:c∈d.edges g)
  (hv:T^4*d.volume g<#P*d.sizeX c.1)
  (hi:d.count g c*#P<=mass P g*T^3*d.sizeY c.2):
  d.count g c*mass P g*T<=(mass P g)^2*(d.area c/d.volume g):=by
 have ha:0<d.area c:=kH (d.vf he).1 (d.vf he).2
 have hv':0<d.volume g:=
  ha.trans_le (single_le_sum (fun z _=>d.qai z) he)
 have hp:0<T:=by linarith
 have hk:0<=mass P g:=by unfold mass;positivity
 have hl:=d.qbF g c
 have hx:=(d.vf he).1
 rw [<-uP,kS hv']
 apply kw _ (show 0<T^3 by positivity)
 unfold area
 calc
  _=d.count g c*mass P g*(T^4*d.volume g):=by ring
  _<=d.count g c*mass P g*(#P*d.sizeX c.1):=
      ka hv.le (by positivity)
  _=(d.count g c*#P)*(mass P g*d.sizeX c.1):=by ring
  _<=_:=(kb hi (by positivity:0<=mass P g*d.sizeX c.1)).trans_eq
    (by ring)
set_option maxHeartbeats 1800000 in
lemma qhs (ht:1<=T) (hn:0<#P) (hk:0< mass P g)
  (he:c∈d.edges g) (h:¬d.je P T g c):
  d.count g c*mass P g*T<=
    (mass P g)^2/#P*(d.sizeX c.1+d.sizeY c.2)+
      (mass P g*T+#P*charge (d.src c.1) (d.tgt c.2) g)+
      (mass P g)^2*(d.area c/d.volume g):=by
 have hn':(0:RR) < #P:=by exact_mod_cast hn
 have hp:0<T:=by linarith
 obtain ⟨hx,hy⟩:=d.vf he
 have ha:0<d.area c:=kH hx hy
 have hv:=d.qfg g
 have hch:=vP (d.src c.1) (d.tgt c.2) g
 by_cases hi:d.count g c*#P<=mass P g*T*Real.sqrt (d.area c)
 ·by_cases hxy:mass P g*d.sizeX c.1<=d.count g c*#P*T∧
      mass P g*d.sizeY c.2<=d.count g c*#P*T
  · have hs:=je.qbA hk hx hy ht hxy.1 hxy.2 hi
    exact zh (by positivity)
      (qfH ht he (wD fun hv=>h ⟨hxy.1,hxy.2,hi,hv⟩) hs.2.2.2)
  · apply wG _ (by positivity)
    apply wG _ (by positivity)
    have hw:d.count g c*#P*T<=mass P g*(d.sizeX c.1+d.sizeY c.2):=by
      by_contra! hgt
      exact hxy ⟨by nlinarith,by nlinarith⟩
    rw [wH,kS hn']
    linarith [ka hw hk.le]
 ·exact wG
    (zh (by positivity) (qhk ht (wD hi) ha)) (by positivity)
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {b T:RR} {g:qb} {c:ι×κ}
def rejects (P:FF CC) (T:RR) (g:qb):=
 (d.hits g).filter fun a=>¬d.je P T g (d.labels a)
lemma qjz (P:FF CC) (T:RR) (g:qb):
  ((d.rejects P T g).card:RR)=
    ∑ c∈d.edges g with¬d.je P T g c,d.count g c:=by
 let S:=(d.edges g).filter fun c=>¬d.je P T g c
 have h:Set.MapsTo d.labels ↑(d.rejects P T g) (↑S:Set (ι×κ)):=by
  intro a ha
  obtain ⟨hx,hy⟩:=kc.mp ha
  exact kc.mpr ⟨kf _ hx,hy⟩
 rw [kp h,uq]
 apply kF rfl
 intro c hc
 unfold count pop
 rw [<-qaS]
 have hn:=(kc.mp hc).2
 congr 2
 ext z
 simp only [rejects,kc]
 grind
variable {d}
lemma qkA (ht:1<=T) (hn:0<#P) (hk:0< mass P g):
  ((d.rejects P T g).card:RR)*mass P g*T<=
    (mass P g)^2/#P*((∑ c∈d.edges g,d.sizeX c.1)+∑ c∈d.edges g,d.sizeY c.2)+
      (((d.edges g).card:RR)*(mass P g*T)+#P*d.cost g)+
      (mass P g)^2*(d.volume g/d.volume g):=by
 rw [qjz,<-ux,uz,cost,uz]
 conv_rhs=>
  arg 1
  arg 2
  arg 1
  rw [<-ky,<-ur]
 conv_rhs=>
  arg 2
  arg 2
  arg 1
  unfold volume
 rw [sum_div,uz,<-ux,<-ux,<-ux,
  wr,wr]
 apply kl _ (kv (ki (fun c=>¬d.je P T g c) _) ?_)
 ·apply kt
  intro c h
  obtain ⟨hc,hb⟩:=kc.mp h
  exact qhs ht hn hk hc hb
 ·intro c h _
  have ht':0<T:=by linarith
  have hv:=d.qfg g
  have ha:=d.qai c
  have hch:=vP (d.src c.1) (d.tgt c.2) g
  obtain ⟨hx,hy⟩:=d.vf h
  positivity
lemma qew (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P)
  (hk:0< mass P g) (h:d.qM b g) (hr:b*d.rows.card*T<=mass P g):
  ((d.rejects P T g).card:RR)*mass P g*T<=
    4*b*(mass P g)^2+#P*d.cost g:=by
 have h₀:0<T:=by linarith
 have h₁:0<b:=by linarith
 have hn':(0:RR) < #P:=by exact_mod_cast hn
 have hs:b*d.U.card<=b*#P:=
  ka (kk.mpr (km hd)) h₁.le
 have hx:=h.sizeX.trans hs
 have hy:=h.sizeY.trans hs
 have hi:(mass P g)^2/#P*((∑ c∈d.edges g,d.sizeX c.1)+
    ∑ c∈d.edges g,d.sizeY c.2)<=2*b*(mass P g)^2:=by
  apply (ka (kr hx hy) (by positivity:0<=mass P g^2/#P)).trans_eq
  field_simp
  ring
 have hj:((d.edges g).card:RR)*(mass P g*T)<=(mass P g)^2:=by
  have h':=(kb h.card h₀.le).trans hr
  linarith [ka h' hk.le]
 have hq:d.volume g/d.volume g<=1:=div_self_le_one _
 apply (qkA ht hn hk).trans
 linarith [ka hq (uV (mass P g)),
  kb hb (uV (mass P g))]
end qmg
namespace qb
def opposite (z:qf):qf:=(z.1,z.2.swap)
def jw (z:qf):qf:=(z.1.swap,z.2.swap)
lemma jA {P:FF CC} {z:qf} (h:z∈all P):
  opposite z∈all P:=by
 obtain ⟨ha,hb,he⟩:=qn.mp h
 obtain ⟨hx,hy,hn⟩:=kx.mp hb
 exact qn.mpr ⟨ha,kx.mpr ⟨hy,hx,hn.symm⟩,he.trans (zo _ _)⟩
lemma qaN {P:FF CC} {z:qf} (h:z∈all P):
  jw z∈all P:=by
 obtain ⟨ha,hb,he⟩:=qn.mp (jA h)
 obtain ⟨hx,hy,hn⟩:=kx.mp ha
 exact qn.mpr ⟨kx.mpr ⟨hy,hx,hn.symm⟩,hb,(zo _ _).trans he⟩
lemma qaO {P:FF CC} {z:qf} (h:z∈all P):
  qma (jw z)=qma z:=by
 apply qdl (kx.mp (qn.mp h).1).2.2
 ·exact (second (vj (qn.mp (qaN h)).1)).trans (first z).symm
 ·exact (first (jw z)).trans (second (vj (qn.mp h).1)).symm
lemma qea:Function.Injective opposite:=
 Function.LeftInverse.injective (f:=opposite) (g:=opposite) (fun _=>rfl)
lemma qcJ:Function.Injective jw:=
 Function.LeftInverse.injective (f:=jw) (g:=jw) (fun _=>rfl)
end qb
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR} {G:FF qb} {g:qb}
def Ready (P:FF CC) (b T:RR) (g:qb):Prop:=
 d.qM b g∧b*d.rows.card*T<=mass P g
def Good (P:FF CC) (T:RR) (z:qf):=
 d.je P T (qma z) (d.labels (left z))
variable {d} {S:FF qf}
set_option maxHeartbeats 1800000 in
lemma rejected (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hs:S⊆all d.U) (he:∀ z∈S,d.Ready P b T (qma z))
  (hr:∀ z∈S,¬d.Good P T z):
  (#S:RR)*T<=96*b*C*L #P*#P^3:=by
 let G:=S.image qma
 have hs':S⊆all P:=hs.trans (qo (uh hd) _)
 have hg:=vA hs'
 have hu:∀ g∈G,‖g.u‖=1:=fun g h=>(hg g h).1
 have ht':0<T:=by linarith
 have hb':0<b:=by linarith
 have h:=vW hs' (G:=G) (fun _ h=>kf _ h)
  (d.rejects P T) (fun _=>P×ˢ P)
  (fun _ h=>kc.mpr ⟨qS (hs h),hr _ h⟩)
  (fun _ h=>(qu.mp (jp (hs' h))).1)
 simp_rw [jo] at h
 apply (kb h ht'.le).trans
 rw [wr]
 apply kl (b:=∑ g∈G,(4*b*(mass P g)^2+#P*d.cost g))
 ·apply kt
  intro g h
  have hk:0< mass P g:=wp (by norm_num) (hg g h).2
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  obtain ⟨hv,hh⟩:=he z hz
  apply kl _ (qew ht hb hn hd hk hv hh)
  exact kb (kb
    (kk.mpr (card_filter_le _ _)) hk.le) ht'.le
 rw [ux,<-uz,<-uz]
 have hl:=jm #P
 have ht₁:=hC.second hc hu (fun g h=>(hg g h).2)
 have ht₂:=d.qbE hC hc hd hu
 have hx:=ka ht₁ (show 0<=4*b by positivity)
 have hy:=ka ht₂ (ke #P)
 have hz:=kb hb (show 0<=C*L #P*#P^3 by positivity)
 linarith
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {b T:RR} {g:qb} {c:ι×κ}
def total [Add ι] (p:qe):ι:=d.X p.1+d.X p.2
def conv [Add ι] (s:ι):=freq (d.U×ˢ d.U) d.total s
def qaH (L:ι×κ->FF ι) (s:ι):RR:=
 ∑ c∈d.rows×ˢ d.cols,if s∈L c then d.area c else 0
lemma qfz {L:ι×κ->FF ι} (hl:∀ c∈d.rows×ˢ d.cols,((L c).card:RR)<=b)
  (Z:FF ι):
  (∑ s∈Z,d.qaH L s)<=b*(d.U.card:RR)^2:=by
 unfold qaH
 rw [sum_comm,<-qeT,uz]
 apply kt
 intro c h
 rw [<-sum_filter,ur,ky]
 have hc:(Z.filter fun s=>s∈L c)⊆L c:=fun _ h=>(kc.mp h).2
 exact kb ((kk.mpr (km hc)).trans (hl c h))
  (d.qai c)
lemma qli {L:ι×κ->FF ι} {s:ι}
  (h:∀ c∈d.edges g,s∈L c):d.volume g<=d.qaH L s:=by
 unfold qaH
 rw [<-sum_filter]
 apply kv _ (fun c _ _=>d.qai c)
 exact fun c hc=>kc.mpr ⟨d.vS g hc,h c hc⟩
def kept (P:FF CC) (T:RR) (g:qb):=
 (d.hits g).filter fun a=>d.je P T g (d.labels a)
def rowLabel (a:qe):=d.X a.1
variable {d}
lemma qjK {a:qe} (ha:a∈d.kept P T g):d.rowLabel a∈d.rows:=
 kf _ (kq.mp (qu.mp (kc.mp ha).1).1).1
set_option maxHeartbeats 1800000 in
lemma qhv (ht:1<=T) (hk:0< mass P g) (h:d.qM b g)
  (i:ι) (hi:i∈d.rows):
  freq (d.kept P T g) d.rowLabel i*#P<=b*mass P g*T^3*d.sizeX i:=by
 let A:=(d.kept P T g).filter fun a=>d.rowLabel a=i
 let B:=(d.edges g).filter fun c=>c.1=i
 have hp:=d.qbh hi
 have hh:∀ x∈A,d.labels x∈B:=by
  intro x hx
  obtain ⟨h₁,h₂⟩:=kc.mp hx
  exact kc.mpr ⟨kf _ (kc.mp h₁).1,h₂⟩
 have ht':0<T:=by linarith
 change (#A:RR)*_<=_
 rw [<-jh hh,wr]
 apply kl (b:=∑ _∈B,mass P g*T^3*d.sizeX i)
 ·apply kt
  intro c hc
  obtain ⟨he,hi⟩:=kc.mp hc
  by_cases hr:d.je P T g c
  · apply kl _ (hi ▸ (hr.compare hk ht he).2.2.1:
      d.count g c*#P<=mass P g*T^3*d.sizeX i)
    apply kb _ (ke _)
    unfold count pop
    rw [<-qaS]
    apply kk.mpr
    apply km
    intro a ha
    obtain ⟨h₁,h₂⟩:=kc.mp ha
    exact kc.mpr ⟨(kc.mp (kc.mp h₁).1).1,h₂⟩
  · have he':A.filter (fun a=>d.labels a=c)=∅:=by
      apply zJ
      intro a ha
      have hai:a∈A:=(kc.mp ha).1
      have hkept:a∈d.kept P T g:=(kc.mp hai).1
      exact hr ((kc.mp ha).2 ▸ (kc.mp hkept).2)
    rw [freq,he',zf,wy,uM]
    positivity
 rw [ur,ky]
 exact (kb (h.row _ hi) (by positivity:
  0<=mass P g*T^3*d.sizeX i)).trans_eq (by ring)
lemma qhw [Add ι] (ht:1<=T) (hb:1<=b) (hk:0< mass P g) (h:d.qM b g)
  (s:ι):
  freq (d.kept P T g×ˢ d.kept P T g)
    (fun p=>d.rowLabel p.1+d.rowLabel p.2) s*(#P:RR)^2<=
    (b*mass P g*T^3)^2*d.conv s:=by
 have hp:0<T:=by linarith
 have hb':0<b:=by linarith
 exact qha (fun _=>qjK) (fun _ hx=>kf d.X hx)
  (ke _) (by positivity) (qhv ht hk h) (fun p=>p.1+p.2) s
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {b T:RR} {g:qb} {c:ι×κ}
variable [Add ι]
def qad (P:FF CC) (T:RR) (p:qe):Prop:=
 #P*d.sizeX (d.X p.1)<=T^12*d.conv (d.total p)
def Lists (b:RR) (S:FF qf):Prop:=
 ∃ L:ι×κ->FF ι,(∀ c∈d.rows×ˢ d.cols,((L c).card:RR)<=b)∧
  ∀ z∈S,∀ c∈d.edges (qma (opposite z)),d.total z.1∈L c
variable {d} {S:FF qf}
lemma Lists.mono {U:FF qf} (h:d.Lists b S) (hu:U⊆S):d.Lists b U:=by
 obtain ⟨L,hL,he⟩:=h
 exact ⟨L,hL,fun _ hz=>he _ (hu hz)⟩
lemma qfy (ht:1<=T) (hL:d.Lists b S)
  (hopp:∀ z∈S,d.Good P T (opposite z))
  (hbad:∀ z∈S,¬d.qad P T z.1):
  T^8*(∑ s∈S.image (fun z=>d.total z.1),d.conv s)<=b*(d.U.card:RR)^2:=by
 obtain ⟨L,hl,he⟩:=hL
 rw [uz]
 apply kl _ (d.qfz hl (S.image (fun z=>d.total z.1)))
 apply kt
 intro s hs
 obtain ⟨z,hz,rfl⟩:=kg.mp hs
 have h₁:#P*d.sizeX (d.X z.1.1)<=T^4*d.volume (qma (opposite z)):=
  (hopp z hz).coverage
 have h₂:=d.qli (he _ hz)
 have h₃:=wD (hbad z hz)
 have ht':0<T:=by linarith
 apply kw _ (show 0<T^4 by positivity)
 exact kl (by linarith) (ka h₂ (by positivity:0<=T^4))
set_option maxHeartbeats 1800000 in
lemma qkY (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P)
  (hs:S⊆all d.U) (hk:0< mass P g) (hv:d.qM b g)
  (hg:∀ z∈S,qma z=g)
  (hL:d.Lists b S) (hx:∀ z∈S,d.Good P T z)
  (hy:∀ z∈S,d.Good P T (jw z))
  (hopp:∀ z∈S,d.Good P T (opposite z))
  (hbad:∀ z∈S,¬d.qad P T z.1):
  (#S:RR)*T^2<=b^3*(mass P g)^2:=by
 let f:=fun z:qf=>d.total z.1
 let A:=d.kept P T g
 let B:=S.image f
 have hf:∀ z∈S,f z∈B:=fun _ h=>kf _ h
 have h₁ (s:ι):freq S f s*(#P:RR)^2<=(b*mass P g*T^3)^2*d.conv s:=by
  apply kl _ (qhw ht hb hk hv s)
  apply kb _ (uV _)
  apply kk.mpr
  apply uv (fun z=>(left z,right z))
  · intro z hz
    obtain ⟨hz',he⟩:=kc.mp hz
    have hz:z∈S:=hz'
    have hm:=hg z hz
    subst g
    have h':=hy z hz
    unfold Good at h'
    rw [qaO (hs hz)] at h'
    exact kc.mpr ⟨kq.mpr ⟨kc.mpr ⟨qS (hs hz),hx z hz⟩,
      kc.mpr ⟨jp (hs hz),h'⟩⟩,he⟩
  ·exact fun _ _ _ _ h=>congrArg (fun z=>(left z,right z)) h
 have h₂:=kt (s:=B) (fun s _=>h₁ s)
 rw [<-wr,<-uz,jh hf] at h₂
 have h₃:T^8*(∑ s∈B,d.conv s)<=b*(#P:RR)^2:=by
  apply (qfy ht hL hopp hbad).trans
  have hb':0<b:=by linarith
  gcongr
 have hn':(0:RR) < #P:=by exact_mod_cast hn
 have hT:0<T:=by linarith
 apply kw _ (show 0<(#P:RR)^2 by positivity)
 linarith [ka h₂ (uV T),
  ka h₃ (uV (b*mass P g))]
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR} {G:FF qb} {g:qb}
variable [Add ι]
structure qY (P:FF CC) (b T:RR) (S:FF qf):Prop where
 subset:S⊆all d.U
 ready:∀ z∈S,d.Ready P b T (qma z)
 rev:∀ z∈S,d.Ready P b T (qma (opposite z))
 lists:∀ g,d.Lists b (S.filter fun z=>qma z=g)
def jU (P:FF CC) (T:RR) (p:qe):Prop:=
 d.sizeX (d.X p.1)<=T^8*d.sizeX (d.X p.2)∧
 d.sizeX (d.X p.2)<=T^8*d.sizeX (d.X p.1)∧d.qad P T p
variable {d} {S:FF qf}
lemma qY.mono {A:FF qf} (h:d.qY P b T S)
  (ha:A⊆S):d.qY P b T A:=
 ⟨ha.trans h.subset,fun _ hz=>h.ready _ (ha hz),fun _ hz=>h.rev _ (ha hz),
  fun g=>(h.lists g).mono (ua _ ha)⟩
omit [Add ι] in
lemma Good.qav (ht:1<=T) (hd:d.U⊆P)
  {z:qf} (hz:z∈all d.U) (h:d.Good P T z):
  d.sizeX (d.X z.1.1)<=T^4*d.sizeY (d.Y z.2.1)∧
  d.sizeY (d.Y z.2.1)<=T^4*d.sizeX (d.X z.1.1):=by
 have hk:=qaT (qo (uh hd) _ hz)
 have hg:0< mass P (qma z):=kB.mpr (by omega)
 have he:=h.compare hg ht (kf _ (qS hz))
 exact ⟨he.1,he.2.1⟩
lemma qhb (ht:1<=T) (hd:d.U⊆P)
  {z:qf} (hz:z∈all d.U)
  (hy:d.Good P T (jw z)) (ho:d.Good P T (opposite z))
  (hp:d.qad P T z.1):d.jU P T z.1:=by
 have h₁:=hy.qav ht hd (qaN hz)
 have h₂:=ho.qav ht hd (jA hz)
 simp only [jw,opposite,Prod.fst_swap] at h₁ h₂
 have ht':0<T:=by linarith
 refine ⟨?_,?_,hp⟩
 ·exact h₂.1.trans ((ka h₁.2 (by positivity:0<=T^4)).trans_eq (by ring))
 exact h₁.1.trans ((ka h₂.2 (by positivity:0<=T^4)).trans_eq (by ring))
set_option maxHeartbeats 1800000 in
lemma qkX (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hs:d.qY P b T S) (hx:∀ z∈S,d.Good P T z)
  (hy:∀ z∈S,d.Good P T (jw z))
  (hopp:∀ z∈S,d.Good P T (opposite z))
  (hbad:∀ z∈S,¬d.jU P T z.1):
  (#S:RR)*T<=16*b^3*C*L #P*#P^3:=by
 let G:=S.image qma
 have h:=vA (hs.subset.trans (qo (uh hd) _))
 have hb':0<b:=by linarith
 have hu:∀ g∈G,‖g.u‖=1:=fun g hg=>(h g hg).1
 apply kl (b:=(#S:RR)*T^2)
 ·exact ka (by nlinarith) (ke _)
 apply kl (b:=b^3*(∑ g∈G,mass P g^2))
 ·have hG:Set.MapsTo qma (↑S:Set qf) (↑G:Set qb):=
    fun _ hz=>kf _ hz
  rw [kp hG,uq,wr,uz]
  apply kt
  intro g hg
  have hk:0< mass P g:=wp (by norm_num) (h g hg).2
  have hv:d.qM b g:=by
    obtain ⟨z,hz,rfl⟩:=kg.mp hg
    exact (hs.ready z hz).1
  refine qkY ht hb hn hd ((ki _ _).trans hs.subset) hk hv
    (fun _ hz=>(kc.mp hz).2) (hs.lists g)
    (fun _ hz=>hx _ (kc.mp hz).1) (fun _ hz=>hy _ (kc.mp hz).1)
    (fun _ hz=>hopp _ (kc.mp hz).1) ?_
  intro z hz hp
  have hz':=(kc.mp hz).1
  exact hbad _ hz' (qhb ht hd (hs.subset hz') (hy _ hz') (hopp _ hz') hp)
 exact (ka (hC.second hc hu (fun _ hg=>(h _ hg).2))
  (by positivity:0<=b^3)).trans_eq (by ring)
set_option maxHeartbeats 1800000 in
lemma qge (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hs:d.qY P b T S) (hbad:∀ z∈S,¬d.jU P T z.1):
  (#S:RR)*T<=304*b^3*C*L #P*#P^3:=by
 let A:=S.filter fun z=>¬d.Good P T z
 let B:=S.filter fun z=>¬d.Good P T (jw z)
 let D:=S.filter fun z=>¬d.Good P T (opposite z)
 let E:=S.filter fun z=>d.Good P T z∧d.Good P T (jw z)∧d.Good P T (opposite z)
 have hE:=qkX hC hc ht hb hn hd (hs.mono (show E⊆S from ki _ _))
  (fun _ hz=>(kc.mp hz).2.1) (fun _ hz=>(kc.mp hz).2.2.1)
  (fun _ hz=>(kc.mp hz).2.2.2) (fun _ hz=>hbad _ (kc.mp hz).1)
 let R:=96*b*C*L #P*#P^3
 have hA:(#A:RR)*T<=R:=
  rejected hC hc ht hb hn hd ((ki _ _).trans hs.subset)
    (fun _ hz=>hs.ready _ (kc.mp hz).1) (fun _ hz=>(kc.mp hz).2)
 have hB:(#B:RR)*T<=R:=by
  rw [<-kE B qcJ]
  apply rejected hC hc ht hb hn hd
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    exact qaN (hs.subset (kc.mp hw).1)
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    have h:=(kc.mp hw).1
    rw [qaO (hs.subset h)]
    exact hs.ready _ h
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    exact (kc.mp hw).2
 have hD:(#D:RR)*T<=R:=by
  rw [<-kE D qea]
  apply rejected hC hc ht hb hn hd
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    exact jA (hs.subset (kc.mp hw).1)
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    exact hs.rev _ (kc.mp hw).1
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=kg.mp hz
    exact (kc.mp hw).2
 have hcov:S⊆(A∪B)∪(D∪E):=by
  intro z hz
  simp only [A,B,D,E,mem_union,kc,hz,true_and]
  tauto
 have hc':=((km hcov).trans (uj _ _)).trans
  (Nat.add_le_add (uj A B) (uj D E))
 have ht':0<T:=by linarith
 have hl:=jm #P
 have hh:=kb (kk (α:=RR) |>.mpr hc') ht'.le
 push_cast at hh
 have hq:b<=b^3:=by nlinarith [ka (kJ hb (n:=2)) (by linarith:0<=b)]
 unfold R at hA hB hD
 linarith [kb hq (show 0<=C*L #P*#P^3 by positivity)]
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] (d:qmg ι κ)
variable {P:FF CC} {T:RR}
variable [Add ι]
def poor (P:FF CC) (T:RR):=
 (d.U×ˢ d.U).filter fun p=>¬d.jU P T p
def qL (P:FF CC) (T:RR) (x:CC):=
 d.U.filter fun y=>d.jU P T (x,y)
def retain (P:FF CC) (T:RR):=
 d.U.filter fun x=>3*d.U.card<=4*(d.qL P T x).card
lemma jJ (P:FF CC) (T:RR):d.retain P T⊆d.U:=ki _ _
lemma qiQ (P:FF CC) (T:RR):
  (d.poor P T).card=∑ x∈d.U,(d.U.card-(d.qL P T x).card):=by
 have hf:Set.MapsTo (@Prod.fst CC CC) (↑(d.poor P T):Set qe) (↑d.U:Set CC):=by
  intro p hp
  have hp':p∈d.poor P T:=hp
  exact (kq.mp (kc.mp hp').1).1
 rw [kp hf]
 apply kF rfl
 intro x hx
 have he:(d.poor P T).filter (fun a=>a.1=x)=
    ({x}:FF CC)×ˢ d.U.filter (fun y=>¬d.jU P T (x,y)):=by
  ext ⟨u,v⟩
  simp only [kc,poor,kq,uE]
  grind
 rw [he,ud,card_singleton,uG]
 unfold qL
 have h:=uc (s:=d.U) (fun y=>d.jU P T (x,y))
 omega
lemma qeA (P:FF CC) (T:RR):
  (d.U\d.retain P T).card*d.U.card<=4*(d.poor P T).card:=by
 rw [qiQ,uz,<-uw,<-ur]
 apply kl _ (kv (show d.U\d.retain P T⊆d.U from uR) (fun _ _ _=>Nat.zero_le _))
 apply kt
 intro x hx
 obtain ⟨hu,hh⟩:=mem_sdiff.mp hx
 have hn:¬3*d.U.card<=4*(d.qL P T x).card:=
  fun h=>hh (kc.mpr ⟨hu,h⟩)
 omega
lemma qco (P:FF CC) (T:RR) (i:ι)
  (hi:i∈(d.retain P T).image d.X):
  (d.retain P T).filter (fun x=>d.X x=i)=d.src i:=by
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 ext y
 constructor
 ·intro h
  exact kc.mpr ⟨d.jJ P T (kc.mp h).1,(kc.mp h).2⟩
 intro h
 obtain ⟨hy,hxy⟩:=kc.mp h
 have he:d.qL P T y=d.qL P T x:=by
  ext z
  rw [qL,qL,kc,kc]
  simp only [jU,qad,total,hxy]
 exact kc.mpr ⟨kc.mpr ⟨hy,he.symm ▸ (kc.mp hx).2⟩,hxy⟩
lemma qey (P:FF CC) (T:RR):
  ∑ i∈(d.retain P T).image d.X,d.sizeX i=((d.retain P T).card:RR):=by
 apply Eq.trans _ (jh (f:=d.X) (fun _ h=>kf _ h))
 apply kF rfl
 intro i hi
 rw [freq,qco _ _ _ _ hi]
 rfl
variable {d}
lemma qcX {x y:CC} (hx:x∈d.retain P T) (hy:y∈d.retain P T):
  d.U.card<=2*(d.qL P T x∩d.qL P T y).card:=by
 have hx':=(kc.mp hx).2
 have hy':=(kc.mp hy).2
 have h:=card_inter_add_card_union (d.qL P T x) (d.qL P T y)
 have he:d.qL P T x∪d.qL P T y⊆d.U:=
  union_subset (ki _ _) (ki _ _)
 have hu:=km he
 omega
lemma qez {x y:CC} (hx:x∈d.retain P T) (hy:y∈d.retain P T):
  d.sizeX (d.X x)<=T^16*d.sizeX (d.X y):=by
 have hn:=card_pos.mpr (show d.U.Nonempty from ⟨x,d.jJ _ _ hx⟩)
 have hc:=qcX hx hy
 obtain ⟨w,hw⟩:=card_pos.mp (show 0<(d.qL P T x∩d.qL P T y).card by omega)
 obtain ⟨hxw,hyw⟩:=mem_inter.mp hw
 have h₁:=(kc.mp hxw).2.1
 have h₂:=(kc.mp hyw).2.2.1
 exact h₁.trans ((ka h₂ (by positivity:0<=T^8)).trans_eq (by ring))
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] (d:qmg ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P:FF CC} {b T:RR}
def broad (P:FF CC) (T:RR):=(d.retain P T).image d.X
def width (P:FF CC) (T:RR):=((d.broad P T).card:RR)
def vT (P:FF CC) (T:RR):=
 ((d.U×ˢ d.U).image d.total).filter
  fun s=>(#P:RR)^2<=4*T^28*d.width P T*d.conv s
lemma qaB (P:FF CC) (T:RR):0<=d.width P T:=ke _
variable {d}
lemma qbg (hd:d.U⊆P) {x:CC} (hx:x∈d.retain P T):
  d.width P T*d.sizeX (d.X x)<=T^16*#P:=by
 rw [width,<-ky,<-ur]
 apply kl (b:=T^16*((d.retain P T).card:RR))
 ·rw [<-qey,uz]
  apply kt
  intro i hi
  obtain ⟨y,hy,rfl⟩:=kg.mp hi
  exact qez hx hy
 exact ka
  (kk.mpr (km ((d.jJ _ _).trans hd))) (by positivity)
lemma qjE (hn:#P<=4*(d.retain P T).card)
  {x:CC} (hx:x∈d.retain P T):
  (#P:RR)<=4*T^16*d.width P T*d.sizeX (d.X x):=by
 have he:((d.retain P T).card:RR)<=d.width P T*(T^16*d.sizeX (d.X x)):=by
  rw [width,<-ky,<-ur,<-qey]
  apply kt
  intro i hi
  obtain ⟨y,hy,rfl⟩:=kg.mp hi
  exact qez hy hx
 have h':(#P:RR)<=4*((d.retain P T).card:RR):=by exact_mod_cast hn
 linarith
lemma qhB (hd:d.U⊆P) (hn:0<#P):
  ((d.vT P T).card:RR)<=4*T^28*d.width P T:=by
 have hw:=d.qaB P T
 have h₁:(∑ s∈d.vT P T,d.conv s)<=(#P:RR)^2:=by
  have hh:(∑ s∈(d.U×ˢ d.U).image d.total,d.conv s)=(d.U.card:RR)^2:=by
    unfold conv
    rw [jh (fun _ h=>kf _ h),ud,ul,sq]
  apply kl (b:=(d.U.card:RR)^2)
  · rw [<-hh]
    exact kv (ki _ _) (fun _ _ _=>va ..)
  gcongr
 apply kC _ (show 0<(#P:RR)^2 by positivity)
 rw [<-ky,<-ur]
 apply kl _ (ka h₁ (by positivity:0<=4*T^28*d.width P T))
 rw [uz]
 exact kt fun _ h=>(kc.mp h).2
lemma qdI (hn:#P<=4*(d.retain P T).card)
  {x y:CC} (hx:x∈d.retain P T) (hy:y∈d.qL P T x):
  d.X x+d.X y∈d.vT P T:=by
 have hp:(#P:RR)*d.sizeX (d.X x)<=T^12*d.conv (d.X x+d.X y):=
  (kc.mp hy).2.2.2
 have hw:=d.qaB P T
 refine kc.mpr ⟨kg.mpr ⟨(x,y),kq.mpr
  ⟨d.jJ _ _ hx,(kc.mp hy).1⟩,rfl⟩,?_⟩
 have h₁:=ka (qjE hn hx) (ke #P)
 have h₂:=ka hp (show 0<=4*T^16*d.width P T by positivity)
 linarith
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] (d:qmg ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P:FF CC} {b T:RR}
variable {d}
set_option maxHeartbeats 1800000 in
lemma qgb (hd:d.U⊆P) (hu:#P<=2*d.U.card) (hp:0<#P)
  {x y:CC} (hx:x∈d.retain P T) (hy:y∈d.retain P T):
  d.width P T<=4*T^24*(((d.qL P T x∩d.qL P T y).image d.X).card:RR):=by
 let V:=d.qL P T x∩d.qL P T y
 have hv:(#P:RR)<=4*#V:=by
  have hc:=qcX hx hy
  exact_mod_cast (show #P<=4*#V by unfold V;omega)
 have h₁:(#V:RR)*d.width P T<=((V.image d.X).card:RR)*(T^24*#P):=by
  rw [<-jh (show ∀ z∈V,d.X z∈V.image d.X from fun _ hz=>kf _ hz),
    wr,<-ky,<-ur]
  apply kt
  intro i hi
  obtain ⟨z,hz,rfl⟩:=kg.mp hi
  have hh:=(kc.mp (mem_inter.mp hz).1).2.2.1
  have hs:freq V d.X (d.X z)<=d.sizeX (d.X z):=by
    apply kk.mpr
    exact km (ua _ (inter_subset_left.trans (ki _ _)))
  calc
    _<=T^8*d.sizeX (d.X x)*d.width P T:=
      kb (hs.trans hh) (d.qaB _ _)
    _=T^8*(d.width P T*d.sizeX (d.X x)):=by ring
    _<=T^8*(T^16*#P):=ka (qbg hd hx) (by positivity)
    _=_:=by ring
 apply kw _ (show (0:RR) < #P by positivity)
 change _<=_*(_*((V.image d.X).card:RR))
 linarith [kb hv (d.qaB P T)]
lemma qgw (hd:d.U⊆P) (hu:#P<=2*d.U.card) (hp:0<#P)
  (hn:#P<=4*(d.retain P T).card)
  {a:ι} (ha:a∈d.broad P T-d.broad P T):
  d.width P T<=4*T^24*
    freq (d.vT P T×ˢ d.vT P T) (fun z=>z.1-z.2) a:=by
 obtain ⟨i,hi,j,hj,rfl⟩:=mem_sub.mp ha
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 obtain ⟨y,hy,rfl⟩:=kg.mp hj
 apply (qgb hd hu hp hx hy).trans
 apply ka _ (by positivity)
 apply kk.mpr
 apply uv (fun k=>(d.X x+k,d.X y+k))
 ·intro k hk
  obtain ⟨z,hz,rfl⟩:=kg.mp hk
  obtain ⟨h₁,h₂⟩:=mem_inter.mp hz
  exact kc.mpr ⟨kq.mpr ⟨qdI hn hx h₁,qdI hn hy h₂⟩,
    zV _ _ _⟩
 intro a _ b _ e
 exact add_left_cancel (congrArg Prod.fst e)
lemma qeO (hd:d.U⊆P) (hu:#P<=2*d.U.card) (hp:0<#P)
  (hn:#P<=4*(d.retain P T).card):
  ((d.broad P T-d.broad P T).card:RR)<=64*T^80*d.width P T:=by
 let S:=d.vT P T
 let X:=d.broad P T
 let f:=fun z:ι×ι=>z.1-z.2
 have hs:(∑ a∈X-X,freq (S×ˢ S) f a)<=(#S:RR)^2:=by
  have hf:∀ x∈S×ˢ S,f x∈(X-X)∪(S×ˢ S).image f:=
    fun _ hx=>ue _ (kf _ hx)
  apply (kv wh (fun _ _ _=>va ..)).trans
  rw [jh hf,ud,ul,sq]
 have hw:0<d.width P T:=by
  have hc:=card_pos.mp (show 0<(d.retain P T).card by omega)
  exact kB.mpr (card_pos.mpr (hc.image _))
 apply kC _ hw
 rw [<-ky,<-ur]
 apply (kt fun a ha=>qgw hd hu hp hn ha).trans
 rw [<-uz]
 apply (ka (hs.trans (ku (by positivity)
  (qhB hd hp) 2)) (by positivity:0<=4*T^24)).trans_eq
 ring
end qmg
lemma vX {P:FF CC} {R:FF qe}
  (h:R⊆P.offDiag):
  (#R:RR)^2<=(distinctDistances P:RR)*(qt R lengthOf).card:=by
 have hc:=qcZ (S:=R) (f:=lengthOf) (B:=distanceSet P)
  (fun _ hx=>kf (fun p=>dist p.1 p.2) (h hx))
 exact_mod_cast hc
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR}
variable [Add ι]
def qax (P:FF CC) (T:RR) (E:FF qe):=
 (d.U.offDiag\E).filter fun p=>¬d.jU P T p
omit [DecidableEq κ] in
lemma qiP (P:FF CC) (T:RR) (E:FF qe):
  (d.poor P T).card<=d.U.card+#E+(d.qax P T E).card:=by
 apply kl (b:=((d.U.diag∪E)∪d.qax P T E).card)
 ·apply km
  intro p hp
  obtain ⟨h,hh⟩:=kc.mp hp
  rw [<-diag_union_offDiag] at h
  by_cases h':p∈E
  ·exact ub _ (ue _ h')
  rcases mem_union.mp h with he|he
  ·exact ub _ (ub _ he)
  exact ue _ (kc.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
 apply (uj _ _).trans
 have he:=uj d.U.diag E
 rw [diag_card] at he
 exact zu he _
structure Cover (P:FF CC) (b T:RR) (E:FF qe) (B N:RR):Prop where
 witness:∃ (J:FF (CC->κ)) (A:(CC->κ)->FF qf)
    (F:FF qf),(#J:RR)<=B∧(#F:RR)<=N∧
    (∀ y∈J,(qmg.mk d.U d.X y).qY P b T (A y))∧
    qt (d.U.offDiag\E) lengthOf⊆F∪J.biUnion A
variable {d} {E:FF qe} {B N:RR}
set_option maxHeartbeats 1800000 in
lemma Cover.estimate (h:d.Cover P b T E B N) (hC:qg C)
  (hc:0<=C) (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P):
  ((qt (d.qax P T E) lengthOf).card:RR)*T<=
    N*T+B*(304*b^3*C*L #P*#P^3):=by
 obtain ⟨J,A,F,hJ,hF,hA,hcov⟩:=h.witness
 let S:=qt (d.qax P T E) lengthOf
 let R:=fun y=>A y∩S
 have hsub:S⊆F∪J.biUnion R:=by
  intro z hz
  have h':=hcov (qo (ki _ _) _ hz)
  rcases mem_union.mp h' with h|h
  ·exact ub _ h
  obtain ⟨y,hy,hz'⟩:=mem_biUnion.mp h
  exact ue _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',hz⟩⟩)
 have he:=((km hsub).trans (uj _ _)).trans
  (zx zd _)
 have ht':0<T:=by linarith
 have he':=kb (kk (α:=RR) |>.mpr he) ht'.le
 push_cast at he'
 apply he'.trans
 rw [uN,wr]
 apply kr (kb hF ht'.le)
 have hl:=jm #P
 have hb':0<b:=by linarith
 apply kl _ (kb hJ (by positivity))
 rw [<-ky,<-ur]
 apply kt
 intro y hy
 apply qge (d:=qmg.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd
  ((hA y hy).mono inter_subset_left)
 intro z hz
 have hmem:z∈S:=(mem_inter.mp hz).2
 exact (kc.mp (qn.mp hmem).1).2
lemma Cover.qej (h:d.Cover P b T E B N) (hC:qg C)
  (hc:0<=C) (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P):
  ((d.poor P T).card:RR)<=#P+(#E:RR)+
    Real.sqrt ((distinctDistances P:RR)*(N+B*(304*b^3*C*L #P*#P^3)/T)):=by
 have he:=h.estimate hC hc ht hb hn hd
 have ht':0<T:=by linarith
 have hsub:d.qax P T E⊆P.offDiag:=
  (ki _ _).trans (sdiff_subset.trans (uh hd))
 have hp:=kk (α:=RR) |>.mpr (d.qiP P T E)
 push_cast at hp
 apply hp.trans
 apply kr (wM (kk.mpr (km hd)) _)
 apply zn
 apply (vX hsub).trans
 apply ka _ (ke _)
 rw [<-sub_le_iff_le_add',kS ht']
 linarith
end qmg
end qa
namespace qa
open qb
variable {V ι:Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
structure Axes (V ι:Type*) [NormedAddCommGroup V] where
 coord:ι->(V→+RR)
 proj:∀ i x,|coord i x|<=‖x‖
 norm:∀ x r,0<=r->(∀ i,|coord i x|<=r)->‖x‖<=2*r
namespace Axes
variable (e:Axes V ι)
def plane:Axes CC Bool where
 coord i:=if i then Complex.reCLM.toLinearMap.toAddMonoidHom
          else Complex.imCLM.toLinearMap.toAddMonoidHom
 proj i x:=by cases i <;> first | exact zm x | exact uD x
 norm x r _ h:=by
  have hr:|x.re|<=r:=h true
  have hi:|x.im|<=r:=h false
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
def realAxes (ι:Type*) [Fintype ι]:Axes (ι->RR) ι where
 coord i:=AddMonoidHom.mk' (fun x=>x i) (fun _ _=>rfl)
 proj i x:=by simpa using up x i
 norm x r hr h:=(ko (by linarith:0<=2*r)).mpr
  fun i=>by have ht:|x i|<=r:=h i;rw [kz];linarith
def cell (x:V):ι->ℤ:=fun i=> ⌊e.coord i x⌋
omit [DecidableEq ι] [Fintype ι] in
lemma near {x y:V} (h:e.cell x=e.cell y):‖x-y‖<=2:=by
 apply (e.norm _ 1 zq ?_).trans_eq (wl _)
 intro i
 rw [uK,kO]
 have he:⌊e.coord i x⌋=⌊e.coord i y⌋:=congrFun h i
 have h₁:=kA (e.coord i x)
 have h₂:=uu (e.coord i x)
 rw [he] at h₁ h₂
 constructor <;> linarith [kA (e.coord i y),uu (e.coord i y)]
omit [DecidableEq ι] [Fintype ι] in
lemma gap (x y:V) (i:ι):|((e.cell x i-e.cell y i:ℤ):RR)|<=‖x-y‖+1:=by
 have ht:=e.proj i (x-y)
 rw [uK,kO] at ht
 rw [wu,kO]
 unfold cell
 constructor <;> linarith [kA (e.coord i y),uu (e.coord i y),
  kA (e.coord i x),uu (e.coord i x)]
omit [DecidableEq ι] [Fintype ι] in
lemma qkz (x y z t:V) (i:ι):
  |(((e.cell x+e.cell y) i-(e.cell z+e.cell t) i:ℤ):RR)|<=‖x+y-(z+t)‖+2:=by
 have ht:=e.proj i (x+y-(z+t))
 rw [uK,wC,wC,kO] at ht
 simp only [wu,uB,Int.cast_add,kO,cell]
 constructor <;> linarith [kA (e.coord i y),uu (e.coord i y),
  kA (e.coord i x),uu (e.coord i x),
  kA (e.coord i z),uu (e.coord i z),
  kA (e.coord i t),uu (e.coord i t)]
end Axes
def qB (ι:Type*) [Fintype ι] (m:ℕ):RR:=(2*(m:RR)+1)^(kd ι)
lemma qaq (ι:Type*) [Fintype ι] (m:ℕ):1<=qB ι m:=
 kJ (by linarith [ke (α:=RR) m])
lemma jz {A:FF (ι->ℤ)} {m:ℕ}
  (h:∀ x∈A,∀ y∈A,∀ i,|((x i-y i:ℤ):RR)|<=m):
  (#A:RR)<=qB ι m:=by
 rcases uO A with he | ⟨y,hy⟩
 ·rw [he,zf,wy]
  exact zero_le_one.trans (qaq _ _)
 let I:=fun i=>Icc (y i-(m:ℤ)) (y i+m)
 have hs:A⊆Fintype.piFinset I:=by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have he:|x i-y i|<=(m:ℤ):=by exact_mod_cast h x hx y hy i
  have:=kO.mp he
  apply mem_Icc.mpr
  omega
 have hc (i):(I i).card=2*m+1:=by
  unfold I
  rw [Int.card_Icc]
  omega
 apply (kk.mpr (km hs)).trans_eq
 rw [Fintype.card_piFinset]
 simp only [hc,prod_const,wn,Nat.cast_pow,um,ul,wg,zj]
 rfl
end qa
end
section
open Finset Polynomial
namespace qa.Beck
def qR (P:FF CC) (f:CC->CC) (g:qb):=
 P.filter fun x=>g.act x=f x
variable {P:FF CC} {f:CC->CC} {g:qb} {x:CC} {t m:ℕ}
@[simp] theorem vd {x}:x∈qR P f g<->x∈P∧g.act x=f x:=kc
lemma qjF (hp:P.Nonempty) (ht:0<t) (U:FF qb)
  (hu:∀ g∈U,8*t<=(qR P f g).card)
  (hm:∀ g∈U,(qR P f g).card<=m):
  (∑ g∈U,((qR P f g).card:RR)^2)<=
    192*#P^2/t+m*((#P:RR)*t):=by
 let f' (g:qb):=(g.u,g.v)
 have hi:Function.Injective f':=by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  exact congrArg₂ qb.mk (congrArg Prod.fst e) (congrArg Prod.snd e)
 have hh:=Erdos89.BeckPure.rich_lines (f:=f) hp ht (U.image f') (m:=m)
  (by rintro p h;obtain ⟨g,hg,rfl⟩:=kg.mp h;exact hu g hg)
  (by rintro p h;obtain ⟨g,hg,rfl⟩:=kg.mp h;exact hm g hg)
 rw [sum_image hi.injOn] at hh
 exact hh
def join (f:CC->CC) (p:qe):=qb.qma (p,(f p.1,f p.2))
lemma qdE {p:qe} (h:p∈P.offDiag) (f:CC->CC):
  p∈(qR P f (join f p)).offDiag:=by
 obtain ⟨hx,hy,hxy⟩:=kx.mp h
 exact kx.mpr ⟨vd.mpr ⟨hx,qb.first (p,(f p.1,f p.2))⟩,
  vd.mpr ⟨hy,qb.second (z:=(p,(f p.1,f p.2))) (vj h)⟩,hxy⟩
lemma qjG (hp:P.Nonempty) (ht:0<t)
  (hm:∀ g,(qR P f g).card<=m):
  (((P.offDiag.filter fun p=>8*t<=(qR P f (join f p)).card).card):RR)<=
    192*#P^2/t+m*((#P:RR)*t):=by
 let S:=P.offDiag.filter fun p=>8*t<=(qR P f (join f p)).card
 let U:=S.image (join f)
 have hu (g) (hg:g∈U):8*t<=(qR P f g).card:=by
  obtain ⟨p,hp,rfl⟩:=kg.mp hg
  exact (kc.mp hp).2
 apply kl _ (qjF hp ht U hu (fun g _=>hm g))
 rw [kp (s:=S) (t:=U) (f:=join f)
  (fun _ h=>kf _ h),uq]
 apply kt
 intro g _
 have he:S.filter (fun p=>join f p=g)⊆(qR P f g).offDiag:=by
  intro p h
  obtain ⟨hp,rfl⟩:=kc.mp h
  exact qdE (kc.mp hp).1 f
 have hc:=km he
 rw [offDiag_card] at hc
 exact_mod_cast hc.trans (show _<=(qR P f g).card^2 by rw [sq];omega)
end qa.Beck
end
section
open Real
namespace qa
structure Cap (x a:RR):Prop where
 nonneg:0<=x
 le:x<=exp a
namespace Cap
variable {x y a b:RR}
lemma mono (h:Cap x a) (ha:a<=b):Cap x b:=⟨h.nonneg,h.le.trans (kK.mpr ha)⟩
abbrev _root_.pCa:=@qa.Cap.mono
lemma lt (h:Cap x a) (ha:a<b):x<exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:=@qa.Cap.lt
lemma out (h:Cap x a) (ha:a<=b):x<=exp b:=(h.mono ha).le
abbrev _root_.pCb:=@qa.Cap.out
lemma unit (x:RR):Cap (exp x) x:=⟨(kn x).le,uC⟩
abbrev _root_.pCe:=@qa.Cap.unit
lemma one:Cap 1 0:=⟨zq,by simp⟩
abbrev _root_.pCd:=@qa.Cap.one
lemma small (hx:0<=x) (hx':x<=10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:RR)^24<=2^100:=by norm_num
  _<=exp 1^100:=ku (by norm_num)
    (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [<-uf];norm_num
abbrev _root_.pCm:=@qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨kG hx.nonneg hy.nonneg,(kP hx.le hy.le hy.nonneg (kn _).le).trans_eq
  (kL _ _).symm⟩
abbrev _root_.pCj:=@qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨kN hx.nonneg _,(ku hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:=@qa.Cap.pow
lemma neg (a:RR):Cap (exp a)⁻¹ (-a):=by rw [<-exp_neg];exact unit _
abbrev _root_.pCf:=@qa.Cap.neg
lemma div (hx:Cap x a) (b:RR):Cap (x/exp b) (a-b):=by
 rw [div_eq_mul_inv,zB]
 exact hx.mul (neg b)
abbrev _root_.pCg:=@qa.Cap.div
lemma qan (hx:Cap x a) (b:RR) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [<-uf]
 exact hx.div _
abbrev _root_.pCh:=@qa.Cap.qan
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨zp _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:=@qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (kr (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [<-mul_two,ui]
 exact ka (by linarith [Real.exp_one_gt_d9]) (kn _).le
abbrev _root_.pCl:=@qa.Cap.add
lemma ceil (hx:Cap x a) (ha:0<=a):Cap (⌈x⌉₊:RR) (a+1):=by
 have h:=hx.add one
 rw [max_eq_left ha] at h
 exact ⟨ke _,(za hx.nonneg).le.trans h.le⟩
end Cap
end qa
end
section
open Finset
namespace qa.qb
variable {ι:Type*} [DecidableEq ι] {C H D:RR} {P:FF CC} {G:FF qb} {E:FF qe} {g:qb}
def loadPart (P:FF CC) (H:RR) (E:FF qe):=
 Real.sqrt #E+2*(#P/H)
def vc (P:FF CC) (H:RR) (E:FF qe) (g:qb):=
 if H<=pop E g then pop E g^2/loadPart P H E else 0
lemma vC (hp:0<#P) (hH:2<=H) (E:FF qe):
  0<loadPart P H E:=by
 have h:0<H:=by linarith
 unfold loadPart
 positivity
lemma qg.qhC (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hp:0<#P)
  (hg:∀ g∈G,qs P H g) (he:E⊆P×ˢ P):
  ∑ g∈G,vc P H E g<=16*C*L #P*#E:=by
 unfold vc
 rw [<-sum_filter,<-sum_div,kR (vC hp hH E)]
 exact (hC.qdU hc hH (fun _ hx=>hg _ (kc.mp hx).1) he
  (fun _ hx=>(kc.mp hx).2)).trans_eq (by unfold loadPart;ring)
lemma qhY (hH:2<=H) (hp:0<#P) (hg:qs P H g) (h:pop E g<H):
  pop E g*#P<=loadPart P H E*mass P g:=by
 have h₁:0<H:=by linarith
 calc
  _<=H*#P:=kb h.le (ke _)
  _=(#P/H)*H^2:=by field_simp
  _<=_:=kP (by unfold loadPart;linarith [zp (#E:RR),
    show 0<=(#P:RR)/H by positivity]) hg.2.1 (uV _) (vC hp hH _).le
set_option maxHeartbeats 1800000 in
lemma qiF {I J:FF ι} (A:ι->FF qe)
  (hH:2<=H) (hp:0<#P) (hg:qs P H g)
  (hs:I⊆J)
  (hb:∑ i∈I,loadPart P H (A i)<=D*#P) (hd:0<=D):
  (∑ i∈I,pop (A i) g)^2<=
    2*(D*mass P g)^2+2*(D*#P)*∑ i∈J,vc P H (A i) g:=by
 let R:=I.filter fun i=>H<=pop (A i) g
 let S:=I.filter fun i=>¬H<=pop (A i) g
 have hw:∀ B⊆I,∑ i∈B,loadPart P H (A i)<=D*#P:=by
  intro B h
  exact (kv h (fun _ _ _=>(vC hp hH _).le)).trans hb
 have hl:∑ i∈S,pop (A i) g<=D*mass P g:=by
  apply kC _ (show (0:RR) < #P by positivity)
  rw [wr]
  apply (kt fun _ hi=>qhY hH hp hg (wD (kc.mp hi).2)).trans
  rw [<-wr,mul_right_comm D]
  exact kb (hw S (ki _ _)) (qdP ..)
 have hn (i):0<=vc P H (A i) g:=by
  unfold vc
  split
  ·exact kT (uV _) (vC hp hH _).le
  exact uC
 have hu:(∑ i∈R,pop (A i) g)^2<=(D*#P)*∑ i∈J,vc P H (A i) g:=by
  rcases uO R with he|he
  · rw [he,sum_empty,zero_pow (by decide)]
    exact kG (by positivity) (kI fun i _=>hn i)
  have h₁:=sq_sum_div_le_sum_sq_div R (fun i=>pop (A i) g)
    (g:=fun i=>loadPart P H (A i)) (fun _ _=>vC hp hH _)
  have h₂:0 < ∑ i∈R,loadPart P H (A i):=
    sum_pos (fun _ _=>vC hp hH _) he
  apply ((kR h₂).mp h₁).trans
  rw [kQ]
  apply kP (hw R (ki _ _)) _ _
    (kG hd (ke _))
  · apply kl _ (kv ((show R⊆I from ki _ _).trans hs)
      (fun i _ _=>hn i))
    exact kt fun i hi=>by rw [vc,if_pos (kc.mp hi).2]
  exact kI fun _ _=>kT (uV _) (vC hp hH _).le
 rw [<-sum_filter_add_sum_filter_not I (fun i=>H<=pop (A i) g)]
 change ((∑ i∈R,pop (A i) g)+∑ i∈S,pop (A i) g)^2<=_
 have hl':=ku (kI (s:=S) (fun i _=>qci (A i) g)) hl 2
 linarith [uV ((∑ i∈R,pop (A i) g) - ∑ i∈S,pop (A i) g)]
def part (E:FF qe) (f:qe->ι) (i:ι):=E.filter fun x=>f x=i
lemma qiR (E:FF qe) (f:qe->ι) (g:qb):
  pop E g=∑ i∈(qi E g).image f,pop (part E f i) g:=by
 have hh (i):qi (part E f i) g=(qi E g).filter fun x=>f x=i:=by
  ext x
  simp [part,qu,and_assoc,and_left_comm,and_comm]
 simp_rw [pop,hh]
 rw [<-uq,<-kp (fun _ hx=>kf _ hx)]
set_option maxHeartbeats 1800000 in
lemma qg.qiG (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hp:0<#P)
  (hg:∀ g∈G,qs P H g) (he:E⊆P×ˢ P)
  (f:qe->ι) (hd:0<=D) (hd':D<=1)
  (hb:∀ g∈G,∑ i∈(qi E g).image f,loadPart P H (part E f i)<=D*#P):
  ∑ g∈G,pop E g^2<=64*D*C*L #P*#P^3:=by
 let J:=E.image f
 have hh (g) (h:g∈G):pop E g^2<=2*(D*mass P g)^2+
    2*(D*#P)*∑ i∈J,vc P H (part E f i) g:=by
  rw [qiR E f]
  exact qiF _ hH hp (hg _ h) (wx f (ki _ _)) (hb _ h) hd
 apply (kt hh).trans
 rw [ux,<-uz,<-uz,sum_comm (s:=G) (t:=J)]
 have hq:=hC.second hc (fun g h=>(hg g h).unit)
  (fun g h=>(show 2<=H^2 by nlinarith).trans (hg g h).2.1)
 have hl:=jm #P
 have hs:(∑ i∈J,∑ g∈G,vc P H (part E f i) g)<=
    16*C*L #P*(#P:RR)^2:=by
  apply (kt fun i _=>hC.qhC hc hH hp hg
    (show part E f i⊆P×ˢ P from (ki _ _).trans he)).trans
  rw [<-uz,<-uq]
  unfold part
  rw [<-kp (show ∀ a∈E,f a∈J from fun _ hx=>kf _ hx)]
  apply ka _ (by positivity)
  exact_mod_cast (km he).trans_eq (by rw [ud,sq])
 simp_rw [mul_pow D,<-uz]
 have hu:=ka hs (show 0<=2*(D*#P) by positivity)
 have hv:=kP (show D^2<=D by nlinarith) hq
  (kI (fun _ _=>uV _)) hd
 linarith
end qa.qb
namespace qa.qb
variable {ι:Type*} [DecidableEq ι] {C H δ:RR} {P:FF CC} {E:FF qe} {g:qb}
variable {S:FF qf}
def seen (S:FF qf) (f:qe->ι) (g:qb):=
 (S.filter fun x=>qma x=g).image (f ∘ left)
set_option maxHeartbeats 1800000 in
lemma qg.qie [Nonempty ι] (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hs:S⊆all P) (hg:∀ z∈S,qs P H (qma z))
  (f:qe->ι) {m:ℕ} (hm:∀ g,(seen S f g).card<=m)
  (hd:1/H<=δ^2) (hd':0<=δ)
  (he:∀ x∈S,((part (P×ˢ P) f (f (left x))).card:RR)<=(δ^2*#P)^2):
  (#S:RR)<=m*(32*δ*C*#P^3*L #P):=by
 choose F hF using fun g=>qgG (seen S f g) (hm g)
 let R:=fun j=>S.filter fun x=>F (qma x) j=f (left x)
 let E:=part (P×ˢ P) f
 let I:=S.image (f ∘ left)
 have hi:∑ i∈I,(E i).card<=#P^2:=by
  have hh:I⊆(P×ˢ P).image f:=by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=kg.mp hi
    exact kf f (qu.mp (qS (hs hx))).1
  apply (kv hh (fun _ _ _=>Nat.zero_le _)).trans
  unfold E part
  rw [<-kp (fun _ hx=>kf _ hx),ud,sq]
 have hr (j:Fin m):((R j).card:RR)<=32*δ*C*#P^3*L #P:=by
  refine hC.marked hc hH ((ki _ _).trans hs) (fun _ hx=>hg _ (kc.mp hx).1)
    E (fun _ _=>ki _ _) (fun g=>F g j) ?_ hi hd hd' ?_
  · intro x hx
    obtain ⟨hx',h⟩:=kc.mp hx
    rw [h]
    exact ⟨kf (f ∘ left) hx',kc.mpr
      ⟨(qu.mp (qS (hs hx'))).1,rfl⟩⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  exact he _ hx
 have ht:S⊆univ.biUnion R:=by
  intro x hx
  have hi:f (left x)∈seen S f (qma x):=
    kf (f ∘ left) (kc.mpr ⟨hx,rfl⟩)
  obtain ⟨j,hj⟩:=hF _ _ hi
  exact mem_biUnion.mpr ⟨j,wt _,kc.mpr ⟨hx,hj⟩⟩
 apply (kk.mpr ((km ht).trans zd)).trans
 rw [uq]
 apply (kt fun j _=>hr j).trans_eq
 rw [ur,ky,wn,Fintype.card_fin]
end qa.qb
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
def ball (P:FF CC) (z:CC->CC) (x:CC) (r:RR):=
 P.filter fun y=>dist (z x) (z y)<=r
structure Radii (P:FF CC) (z:CC->CC) (ρ:RR) (r:CC->RR):Prop where
 pos:∀ x∈P,0<=r x
 large:∀ x∈P,ρ*#P<=((ball P z x (r x)).card:RR)
 small:∀ x∈P,((P.filter fun y=>dist (z x) (z y) < r x).card:RR)<=ρ*#P
lemma qbP (z:CC->CC) (hp:0<#P) (hr:0<ρ) (hr':ρ<=1):
  ∃ r,Radii P z ρ r:=by
 have h (x):=quantile P (fun y=>dist (z x) (z y)) (show 0<ρ*#P by positivity)
  (wd (ke _) hr')
 choose f hf using h
 exact ⟨fun x=>dist (z x) (z (f x)),fun _ _=>dist_nonneg,
  fun x _=>(hf x).2.1,fun x _=>(hf x).2.2.le⟩
variable {r:CC->RR}
set_option maxHeartbeats 1800000 in
lemma Radii.pack (h:Radii P z ρ r) (S:FF CC) (hs:S⊆P)
  (R:FF CC) (hb:∀ x∈S,ball P z x (r x)⊆R):
  ∃ A⊆S,(#A:RR)*(ρ*#P)<=#R∧
    ∀ y∈S,∃ x∈A,dist (z x) (z y)<=2*r y:=by
 induction S using Finset.strongInductionOn generalizing R with
 | _ S ih=>
  rcases uO S with h₀|hn
  ·exact ⟨∅,zA _,by simp,by simp [h₀]⟩
  obtain ⟨x,hx,hm⟩:=exists_min_image S r hn
  let D:=ball P z x (r x)
  let T:=S.filter fun y=>2*r y<dist (z x) (z y)
  have ht:T⊆S:=ki _ _
  have hx':x ∉ T:=by
    intro he
    have hh:=(kc.mp he).2
    rw [dist_self] at hh
    linarith [h.pos x (hs hx)]
  have ht':T ⊂ S:=⟨ht,fun he=>hx' (he hx)⟩
  have hs':∀ y∈T,ball P z y (r y)⊆R\D:=by
    intro y hy t ht'
    refine mem_sdiff.mpr ⟨hb y (ht hy) ht',?_⟩
    intro he
    have hh:=(kc.mp hy).2
    linarith [dist_triangle_right (z x) (z y) (z t),(kc.mp he).2,
      (kc.mp ht').2,hm y (ht hy)]
  obtain ⟨A,ha,hc,hh⟩:=ih T ht' (ht.trans hs) _ hs'
  refine ⟨insert x A,insert_subset hx (ha.trans ht),?_,?_⟩
  · rw [uF (fun hx=>hx' (ha hx)),um,zj,uN,uG]
    apply (kr hc (h.large _ (hs hx))).trans_eq
    rw [<-um,uX (hb x hx)]
  intro y hy
  by_cases he:y∈T
  · obtain ⟨a,ha,hb⟩:=hh y he
    exact ⟨a,mem_insert_of_mem ha,hb⟩
  exact ⟨x,uQ _ _,wY (fun hu=>he (kc.mpr ⟨hy,hu⟩))⟩
lemma Radii.net (h:Radii P z ρ r) (hp:0<#P):
  ∃ A⊆P,(#A:RR)*ρ<=1∧∀ y∈P,∃ x∈A,dist (z x) (z y)<=2*r y:=by
 obtain ⟨A,ha,hc,hh⟩:=h.pack P Subset.rfl P (fun x _=>ki _ _)
 refine ⟨A,ha,?_,hh⟩
 apply kC _ (show (0:RR) < #P by positivity)
 rw [ks,uG]
 exact hc
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {δ:RR}
def length (z:CC->CC) (p:qe):=dist (z p.1) (z p.2)
def bin (x:RR):ℤ:=⌊log x⌋
lemma qbw {x y:RR} (hx:0<x) (hy:0<y)
  (h₁:x<=8*y) (h₂:y<=8*x):|bin x-bin y|<=9:=by
 have hh:log 8<=8:=log_le_self (by norm_num)
 have h₃:=log_le_log hx h₁
 have h₄:=log_le_log hy h₂
 rw [log_mul (by norm_num) hy.ne'] at h₃
 rw [log_mul (by norm_num) hx.ne'] at h₄
 suffices |((⌊log x⌋ - ⌊log y⌋:ℤ):RR)|<=9 by exact_mod_cast this
 rw [wu,kO]
 constructor <;> linarith [uu (log x),kA (log x),
  uu (log y),kA (log y)]
lemma qcK {x y:RR} (hx:0<x) (hy:0<y):
  |bin (x*y)-bin x-bin y|<=2:=by
 suffices |((⌊log (x*y)⌋ - ⌊log x⌋ - ⌊log y⌋:ℤ):RR)|<=2 by exact_mod_cast this
 rw [log_mul hx.ne' hy.ne',wu,wu,kO]
 constructor <;> linarith [uu (log x),kA (log x),
  uu (log y),kA (log y),
  uu (log x+log y),kA (log x+log y)]
def Light (P:FF CC) (f:CC->ℤ) (δ:RR) (x:CC):=
 freq P f (f x)<=δ^4*#P
def heavy (P:FF CC) (f:CC->ℤ) (δ:RR):=
 (P.image f).filter fun i=>δ^4*#P<freq P f i
lemma qhi (hp:0<#P) (f:CC->ℤ) (δ:RR):
  ((heavy P f δ).card:RR)*δ^4<=1:=by
 apply kC _ (show (0:RR) < #P by positivity)
 rw [ks,uG,<-ky,<-ur]
 apply (kt fun i hi=>(kc.mp hi).2.le).trans
 exact (kv (ki _ _) (fun _ _ _=>va ..)).trans_eq
  (jh (fun _ h=>kf _ h))
def qaV (P:FF CC) (f:CC->ℤ) (δ:RR):=
 (P×ˢ P).filter fun p=>Light P f δ p.1
def mark (f:CC->ℤ) (p:qe):ℤ:=f p.2-f p.1
def slice (P:FF CC) (f:CC->ℤ) (δ:RR) (i:ℤ):=
 (qaV P f δ).filter fun p=>mark f p=i
lemma qkk (P:FF CC) (f:CC->ℤ) (δ:RR) (i:ℤ):
  ((slice P f δ i).card:RR)<=(δ^2*#P)^2:=by
 let E:=slice P f δ i
 have hs (x) (hx:x∈E):=kq.mp (kc.mp (kc.mp hx).1).1
 have hh (y):(((E.filter fun p=>p.2=y).card):RR)<=δ^4*#P:=by
  rcases uO (E.filter fun p=>p.2=y) with he|⟨p,hp⟩
  · rw [he,zf,wy]
    positivity
  obtain ⟨hp',hpy⟩:=kc.mp hp
  have hl:Light P f δ p.1:=(kc.mp (kc.mp hp').1).2
  apply kl _ hl
  apply kk.mpr
  apply uv Prod.fst
  · intro a ha
    obtain ⟨ha',hay⟩:=kc.mp ha
    refine kc.mpr ⟨(hs _ ha').1,?_⟩
    have he:=(kc.mp ha').2.trans (kc.mp hp').2.symm
    unfold mark at he
    rw [hay,hpy] at he
    exact sub_right_injective he
  intro a ha b hb hab
  exact Prod.ext hab ((kc.mp ha).2.trans (kc.mp hb).2.symm)
 rw [kp (s:=E) (t:=P) (f:=Prod.snd) (fun x hx=>(hs x hx).2),uq]
 apply (kt (fun y _=>hh y)).trans_eq
 rw [ur,ky]
 ring
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C H δ:RR}
structure qc (P:FF CC) where
 val:CC->CC
 inj:Set.InjOn val (P:Set CC)
 slope:qb->CC
 rel:∀ g,∀ x∈qi (P×ˢ P) g,∀ y∈qi (P×ˢ P) g,
  val x.2-val y.2=slope g*(val x.1-val y.1)
variable {a:qc P} {x:qf} {S:FF qf} {f:CC->ℤ}
lemma qc.positive (a:qc P) {p:qe} (hp:p∈P.offDiag):
  0<length a.val p:=by
 obtain ⟨hx,hy,he⟩:=kx.mp hp
 exact dist_pos.mpr (fun eq=>he (a.inj hx hy eq))
lemma qc.eq (a:qc P) (hx:x∈all P):
  a.val x.2.1-a.val x.2.2=a.slope (qma x)*(a.val x.1.1-a.val x.1.2):=
 a.rel _ _ (qS hx) _ (jp hx)
lemma qc.dist (a:qc P) (hx:x∈all P):
  length a.val x.2=‖a.slope (qma x)‖*length a.val x.1:=by
 rw [length,length,uk,uk,a.eq hx,us]
lemma qc.nonzero (a:qc P) (hx:x∈all P):
  0 < ‖a.slope (qma x)‖:=by
 have hi:=a.positive (qn.mp hx).2.1
 rw [a.dist hx] at hi
 exact zw hi (dist_nonneg)
lemma qc.neg (a:qc P) (hx:x∈all P):
  a.slope (qma (opposite x))=-a.slope (qma x):=by
 have h':=a.positive (qn.mp hx).1
 unfold length at h'
 apply wj (sub_ne_zero.mpr (dist_pos.mp h'))
 rw [neg_mul,<-a.eq hx,neg_sub]
 exact (a.eq (jA hx)).symm
lemma qhI (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hd:1/H<=δ^2) (hd':0<=δ) (hs:S⊆all P)
  (hh:∀ x∈S,qs P H (qma x))
  (hl:∀ x∈S,Light P f δ x.1.1)
  (j:qb->ℤ) (hj:∀ x∈S,mark f (left x)=j (qma x)):
  (#S:RR)<=32*δ*C*#P^3*L #P:=by
 let I:=(qaV P f δ).image (mark f)
 have h (x) (hx:x∈S):left x∈qaV P f δ:=
  kc.mpr ⟨(qu.mp (qS (hs hx))).1,hl x hx⟩
 apply hC.marked hc hH hs hh (I:=I) (slice P f δ)
  (fun _ _=>(ki _ _).trans (ki _ _)) j ?_ ?_ hd hd'
  (fun _ _=>qkk ..)
 ·intro x hx
  exact ⟨(hj _ hx) ▸ kf _ (h _ hx),kc.mpr ⟨h _ hx,hj _ hx⟩⟩
 unfold slice
 have he:∀ x∈qaV P f δ,mark f x∈I:=fun _ hx=>kf _ hx
 rw [<-kp he]
 exact (km (ki _ _)).trans_eq (by rw [ud,sq])
set_option maxHeartbeats 1800000 in
lemma qif (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hd:1/H<=δ^2) (hd':0<=δ) (hs:S⊆all P)
  (hl:∀ x∈S,Light P f δ x.1.1)
  (j:qb->ℤ) (hj:∀ x∈S,|mark f (left x)-j (qma x)|<=20):
  (#S:RR)<=64*C*#P^3*Real.log H+41*(32*δ*C*#P^3*L #P):=by
 let R:=S.filter fun x=>qs P H (qma x)
 let F:=S.filter fun x=>¬qs P H (qma x)
 have he:#R+#F=#S:=uc _
 rw [<-he,wW,um]
 refine kr (hC.outside hc hH ((ki _ _).trans hs)
    (fun _ hx=>(kc.mp hx).2)) ?_
 let I:=Icc (-20:ℤ) 20
 let t:=fun x=>mark f (left x)-j (qma x)
 have ht:∀ x∈R,t x∈I:=
  fun _ hx=>mem_Icc.mpr (kO.mp (hj _ (kc.mp hx).1))
 rw [kp ht,uq]
 have hh (i:ℤ):((R.filter fun x=>t x=i).card:RR)<=32*δ*C*#P^3*L #P:=by
  refine qhI hC hc hH hd hd'
    ((ki _ _).trans ((ki _ _).trans hs))
    (fun x hx=>(kc.mp (kc.mp hx).1).2)
    (fun x hx=>hl _ (kc.mp (kc.mp hx).1).1)
    (fun g=>i+j g) ?_
  exact fun _ hx=>sub_eq_iff_eq_add.mp (kc.mp hx).2
 apply (kt fun i _=>hh i).trans_eq
 rw [ur,ky,show #I=41 by decide]
 norm_num
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ C H δ:RR}
open scoped Pointwise
def thin (P:FF CC) (z:CC->CC) (f:CC->ℤ) (δ:RR):=
 P.offDiag.filter fun p=>Light P f δ p.1∧|bin (length z p)-f p.1|<=9
def short (P:FF CC) (z:CC->CC) (r:CC->RR):=
 P.offDiag.filter fun p=>length z p<r p.1
def vV (n:ℕ) (C H δ:RR):=
 64*C*n^3*Real.log H+41*(32*δ*C*n^3*L n)
lemma qc.qfb (a:qc P) (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hd:1/H<=δ^2) (hd':0<=δ) (f:CC->ℤ):
  ((thin P a.val f δ).card:RR)<=
    √((distinctDistances P:RR)*vV #P C H δ):=by
 let A:=thin P a.val f δ
 have ha:A⊆P.offDiag:=ki _ _
 apply zn
 apply (vX ha).trans
 apply ka _ (ke _)
 have hs:=qo ha lengthOf
 apply qif hC hc hH hd hd' hs
  (fun x hx=>(kc.mp (qn.mp hx).1).2.1) (fun g=>bin ‖a.slope g‖)
 intro x hx
 obtain ⟨hx',hy,_⟩:=qn.mp hx
 have h₁:=kO.mp (kc.mp hx').2.2
 have h₂:=kO.mp (kc.mp hy).2.2
 have h₃:=qcK (a.nonzero (hs hx)) (a.positive (ha hx'))
 rw [<-a.dist (hs hx),kO] at h₃
 change |f x.2.1-f x.1.1-bin ‖a.slope (qma x)‖|<=20
 rw [kO]
 omega
variable {r:CC->RR}
lemma Radii.qeI (h:Radii P z ρ r):
  ((short P z r).card:RR)<=ρ*#P^2:=by
 have hh:∀ x∈short P z r,x.1∈P:=
  fun _ hx=>(kx.mp (kc.mp hx).1).1
 rw [kp hh,uq]
 have hb (x) (hx:x∈P):
    (((short P z r).filter fun p=>p.1=x).card:RR)<=ρ*#P:=by
  apply kl _ (h.small x hx)
  apply kk.mpr
  apply uv Prod.snd
  · intro a ha
    obtain ⟨ha',rfl⟩:=kc.mp ha
    exact kc.mpr ⟨(kx.mp (kc.mp ha').1).2.1,(kc.mp ha').2⟩
  intro a ha b hb e
  exact Prod.ext ((kc.mp ha).2.trans (kc.mp hb).2.symm) e
 apply (kt hb).trans_eq
 rw [ur,ky]
 ring
def qdn (P:FF CC) (z:CC->CC) (r:CC->RR) (δ:RR):=
 let D:=short P z r∪thin P z (bin ∘ r) δ
 D∪D.image Prod.swap
lemma qc.qgJ (a:qc P) (hC:qg C) (hc:0<=C)
  (hH:2<=H) (hd:1/H<=δ^2) (hd':0<=δ) (h:Radii P a.val ρ r):
  ((qdn P a.val r δ).card:RR)<=
    2*(ρ*#P^2+√((distinctDistances P:RR)*vV #P C H δ)):=by
 let D:=short P a.val r∪thin P a.val (bin ∘ r) δ
 have hh:=(uj D (D.image Prod.swap)).trans
  (Nat.add_le_add (uj _ _) (kD.trans (uj _ _)))
 have ht:=kk (α:=RR) |>.mpr hh
 push_cast at ht
 apply ht.trans
 rw [zM]
 exact kr (kr h.qeI (a.qfb hC hc hH hd hd' _))
  (kr h.qeI (a.qfb hC hc hH hd hd' _))
lemma qcR {a:qc P} {p:qe}
  (h:p∈P.offDiag) (hs:p ∉ short P a.val r∪thin P a.val (bin ∘ r) δ)
  (hb:length a.val p<=8*r p.1):
  ∃ i∈heavy P (bin ∘ r) δ,|bin (length a.val p)-i|<=9:=by
 have he:0<length a.val p:=a.positive h
 have hl:r p.1<=length a.val p:=
  wY (fun ht=>hs (ub _ (kc.mpr ⟨h,ht⟩)))
 have hh:=qbw he (by linarith:0<r p.1) hb (by linarith)
 refine ⟨_,kc.mpr ⟨kf _ (kx.mp h).1,?_⟩,hh⟩
 exact wD fun hv=>hs (ue _ (kc.mpr ⟨h,hv,hh⟩))
def qeF (A:FF CC) (P:FF CC) (z:CC->CC) (r:CC->RR) (δ:RR):=
 (heavy P (bin ∘ r) δ∪(A×ˢ A).image (bin ∘ length z))+Icc (-9) 9
set_option maxHeartbeats 1800000 in
lemma qhm {a:qc P} {A:FF CC}
  (hA:∀ y∈P,∃ x∈A,dist (a.val x) (a.val y)<=2*r y)
  {p:qe} (hp:p∈P.offDiag\qdn P a.val r δ):
  bin (length a.val p)∈qeF A P a.val r δ:=by
 obtain ⟨hp,hu⟩:=mem_sdiff.mp hp
 have hi:∃ i∈heavy P (bin ∘ r) δ∪(A×ˢ A).image (bin ∘ length a.val),
    |bin (length a.val p)-i|<=9:=by
  by_cases h:length a.val p<=8*r p.1
  · obtain ⟨i,hi,he⟩:=qcR hp (fun hh=>hu (ub _ hh)) h
    exact ⟨i,ub _ hi,he⟩
  by_cases h':length a.val p<=8*r p.2
  · have hm:p.swap∈P.offDiag:=by
      obtain ⟨hx,hy,he⟩:=kx.mp hp
      exact kx.mpr ⟨hy,hx,he.symm⟩
    have hs:length a.val p.swap=length a.val p:=zo _ _
    obtain ⟨i,hi,he⟩:=qcR (a:=a) hm
      (fun hh=>hu (ue _ (kg.mpr ⟨p.swap,hh,Prod.swap_swap p⟩)))
      (hs.symm ▸ h':length a.val p.swap<=8*r p.swap.1)
    exact ⟨i,ub _ hi,hs ▸ he⟩
  obtain ⟨x,hx,hx'⟩:=hA p.1 (kx.mp hp).1
  obtain ⟨y,hy,hy'⟩:=hA p.2 (kx.mp hp).2.1
  refine ⟨_,ue _ (kf _ (kq.mpr ⟨hx,hy⟩:(x,y)∈A×ˢ A)),?_⟩
  have h₁:=dist_triangle4_right (a.val p.1) (a.val p.2) (a.val x) (a.val y)
  have h₂:=dist_triangle4_right (a.val x) (a.val y) (a.val p.1) (a.val p.2)
  rw [zo (a.val p.1) (a.val x),zo (a.val p.2) (a.val y)] at h₁
  have he:=a.positive hp
  unfold length at h h' he
  apply qbw he (y:=dist (a.val x) (a.val y)) <;> linarith
 obtain ⟨i,hi,he⟩:=hi
 exact mem_add.mpr ⟨i,hi,_,mem_Icc.mpr (kO.mp he),add_sub_cancel ..⟩
structure qbr (P:FF CC) (z:CC->CC) (B N:RR):Prop where
 witness:∃ (E:FF qe) (J:FF ℤ),(#E:RR)<=N∧
  (#J:RR)<=B∧∀ p∈P.offDiag\E,bin (length z p)∈J
lemma qc.listed (a:qc P) (hC:qg C) (hc:0<=C)
  (hp:0<#P) (hH:2<=H) (hd:1/H<=δ^2) (hd':0<δ)
  (hr:0<ρ) (hr':ρ<=1):
  qbr P a.val ((1/δ^4+(1/ρ)^2)*19)
    (2*(ρ*#P^2+√((distinctDistances P:RR)*vV #P C H δ))):=by
 obtain ⟨r,h⟩:=qbP a.val hp hr hr'
 obtain ⟨A,_,ha,hA⟩:=h.net hp
 refine ⟨_,_,a.qgJ hC hc hH hd hd'.le h,?_,fun _=>qhm (a:=a) hA⟩
 unfold qeF
 apply (kk.mpr card_add_le).trans
 rw [show (Icc (-9:ℤ) 9).card=19 by decide,ul,wg]
 apply kb _ (by norm_num)
 apply (kk.mpr ((uj _ _).trans (zx kD _))).trans
 rw [ud,um,ul,<-sq]
 exact kr ((kS (by positivity)).mpr (qhi hp _ _))
  (ku (ke _) ((kS hr).mpr ha) _)
end qa.Scale
namespace qa
open qb
variable {V ι:Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
namespace Axes
variable {e:Axes V ι} {z w:CC->V} {U:FF CC} {g:qb} {M:V→+V} {K:RR} {m:ℕ}
def data (e:Axes V ι) (U:FF CC) (z w:CC->V):=
 qmg.mk U (e.cell ∘ z) (e.cell ∘ w)
structure Acts (U:FF CC) (z w:CC->V) (g:qb) (M:V→+V) (K:RR):Prop where
 pos:0<=K
 qmk:∀ x,‖M x‖<=K*‖x‖
 qml:∀ x,‖x‖<=K*‖M x‖
 diff:∀ a∈qi (U×ˢ U) g,∀ b∈qi (U×ˢ U) g,
  w a.2-w b.2=M (z a.1-z b.1)
omit [DecidableEq ι] [Fintype ι] in
lemma Acts.close (h:Acts U z w g M K) {a b:qe}
  (ha:a∈qi (U×ˢ U) g) (hb:b∈qi (U×ˢ U) g):
  (e.cell (z a.1)=e.cell (z b.1)->‖w a.2-w b.2‖<=K*2)∧
  (e.cell (w a.2)=e.cell (w b.2)->‖z a.1-z b.1‖<=K*2):=by
 constructor
 ·intro he
  rw [h.diff a ha b hb]
  exact (h.qmk _).trans (ka (e.near he) h.pos)
 intro he
 apply (h.qml _).trans
 rw [<-h.diff a ha b hb]
 exact ka (e.near he) h.pos
set_option maxHeartbeats 1800000 in
lemma Acts.valence (h:Acts U z w g M K) (e:Axes V ι) (hm:K*2+1<=m):
  (e.data U z w).qM (qB ι m) g:=by
 let d:=e.data U z w
 constructor
 ·intro i _
  let A:=(d.edges g).filter fun c=>c.1=i
  have hi:Set.InjOn Prod.snd (A:Set ((ι->ℤ)×(ι->ℤ))):=by
    intro x hx y hy he
    exact Prod.ext ((kc.mp hx).2.trans (kc.mp hy).2.symm) he
  rw [<-card_image_iff.mpr hi]
  apply jz
  intro x hx y hy j
  obtain ⟨p,hp,rfl⟩:=kg.mp hx
  obtain ⟨q,hq,rfl⟩:=kg.mp hy
  obtain ⟨hp',he⟩:=kc.mp hp
  obtain ⟨hq',hf⟩:=kc.mp hq
  obtain ⟨a,ha,rfl⟩:=kg.mp hp'
  obtain ⟨b,hb,rfl⟩:=kg.mp hq'
  have hc:=(h.close (e:=e) ha hb).1 (he.trans hf.symm)
  exact (e.gap _ _ j).trans ((wM hc 1).trans hm)
 intro i _
 let A:=(d.edges g).filter fun c=>c.2=i
 have hi:Set.InjOn Prod.fst (A:Set ((ι->ℤ)×(ι->ℤ))):=by
  intro x hx y hy he
  exact Prod.ext he ((kc.mp hx).2.trans (kc.mp hy).2.symm)
 rw [<-card_image_iff.mpr hi]
 apply jz
 intro x hx y hy j
 obtain ⟨p,hp,rfl⟩:=kg.mp hx
 obtain ⟨q,hq,rfl⟩:=kg.mp hy
 obtain ⟨hp',he⟩:=kc.mp hp
 obtain ⟨hq',hf⟩:=kc.mp hq
 obtain ⟨a,ha,rfl⟩:=kg.mp hp'
 obtain ⟨b,hb,rfl⟩:=kg.mp hq'
 have hc:=(h.close (e:=e) ha hb).2 (he.trans hf.symm)
 exact (e.gap _ _ j).trans ((wM hc 1).trans hm)
end Axes
namespace Axes
variable {e:Axes V ι} {z w:CC->V} {U P:FF CC} {g:qb} {M:V→+V} {K T:RR} {m:ℕ}
def source (z:CC->V) (x:qf) (a:qe):=z x.1.1+z x.1.2-z a.1
lemma qeP {x:qf} {a:qe}
  (hx:x∈all U) (h:Acts U z w (qma (opposite x)) (-M) K)
  (ha:a∈qi (U×ˢ U) (qma (opposite x))):
  w a.2-w x.2.1=M (source z x a-z x.1.1):=by
 have hh:=h.diff _ ha _ (jp (jA hx))
 change w a.2-w x.2.1=- M (z a.1-z x.1.2) at hh
 rw [hh,<-map_neg]
 congr 1
 unfold source
 abel
lemma qko {x y:qf} {a b:qe}
  (hx:x∈all U) (hy:y∈all U)
  (h:Acts U z w (qma x) M K) (he:qma y=qma x)
  (h₁:Acts U z w (qma (opposite x)) (-M) K)
  (h₂:Acts U z w (qma (opposite y)) (-M) K)
  (ha:a∈qi (U×ˢ U) (qma (opposite x)))
  (hb:b∈qi (U×ˢ U) (qma (opposite y))):
  w a.2-w b.2=M (source z x a-source z y b):=by
 have h₃:=h.diff _ (qS hx) _ (he ▸ qS hy:left y∈qi (U×ˢ U) (qma x))
 change w x.2.1-w y.2.1=M (z x.1.1-z y.1.1) at h₃
 have h₄:=qeP hx h₁ ha
 have h₅:=qeP hy h₂ hb
 rw [uK] at h₃ h₄ h₅ ⊢
 rw [sub_eq_iff_eq_add.mp h₄,sub_eq_iff_eq_add.mp h₅,sub_eq_iff_eq_add.mp h₃]
 abel
set_option maxHeartbeats 1800000 in
lemma qhf {S:FF qf} (hs:S⊆all U)
  (h:Acts U z w g M K)
  (he:∀ x∈S,qma x=g)
  (h':∀ x∈S,Acts U z w (qma (opposite x)) (-M) K)
  (e:Axes V ι) (hm:2*K+4<=m):
  (e.data U z w).Lists (qB ι m) S:=by
 let d:=e.data U z w
 let R:=fun c=>S.filter fun x=>c∈d.edges (qma (opposite x))
 let L:=fun c=>(R c).image fun x=>d.total x.1
 refine ⟨L,?_,fun x hx c hc=>kf _ (kc.mpr ⟨hx,hc⟩)⟩
 intro c _
 apply jz
 intro i hi j hj t
 obtain ⟨x,hx',rfl⟩:=kg.mp hi
 obtain ⟨y,hy',rfl⟩:=kg.mp hj
 obtain ⟨hx,hcx⟩:=kc.mp hx'
 obtain ⟨hy,hcy⟩:=kc.mp hy'
 obtain ⟨a,ha,hac⟩:=kg.mp hcx
 obtain ⟨b,hb,hbc⟩:=kg.mp hcy
 have hl:=hac.trans hbc.symm
 have h₁:‖z a.1-z b.1‖<=2:=e.near (congrArg Prod.fst hl)
 have h₂:‖w a.2-w b.2‖<=2:=e.near (congrArg Prod.snd hl)
 have h₃:=qko (hs hx) (hs hy) ((he _ hx).symm ▸ h:Acts U z w (qma x) M K)
  ((he y hy).trans (he x hx).symm) (h' _ hx) (h' _ hy) ha hb
 have h₄:‖source z x a-source z y b‖<=K*2:=
  (h.qml _).trans (ka (h₃ ▸ h₂) h.pos)
 have heq:z x.1.1+z x.1.2-(z y.1.1+z y.1.2)=
    (source z x a-source z y b)+(z a.1-z b.1):=by unfold source;abel
 apply (e.qkz (z x.1.1) (z x.1.2) (z y.1.1) (z y.1.2) t).trans
 rw [heq]
 linarith [uU (source z x a-source z y b) (z a.1-z b.1)]
lemma qbR {S:FF qf} (hs:S⊆all U)
  (F:qb->(V→+V))
  (h:∀ x∈S,Acts U z w (qma x) (F (qma x)) K∧
    Acts U z w (qma (opposite x)) (-(F (qma x))) K)
  (e:Axes V ι) (hm:2*K+4<=m)
  (hk:∀ x∈S,∀ g∈({qma x,qma (opposite x)}:FF qb),
    qB ι m*(e.data U z w).rows.card*T<=mass P g):
  (e.data U z w).qY P (qB ι m) T S:=by
 have hm':K*2+1<=m:=by linarith
 refine ⟨hs,fun x hx=>⟨(h x hx).1.valence e hm',hk _ hx _ (by simp)⟩,
  fun x hx=>⟨(h x hx).2.valence e hm',hk _ hx _ (by simp)⟩,?_⟩
 intro g
 rcases uO (S.filter fun x=>qma x=g) with he|⟨x,hx⟩
 ·rw [he]
  exact ⟨fun _=> ∅,fun c _=>by simpa using zero_le_one.trans (qaq ι m),by simp⟩
 obtain ⟨hx',rfl⟩:=kc.mp hx
 refine qhf ((ki _ _).trans hs) (h x hx').1
  (fun _ hy=>(kc.mp hy).2) ?_ _ hm
 intro y hy
 rw [<-(kc.mp hy).2]
 exact (h y (kc.mp hy).1).2
end Axes
end qa
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open scoped Pointwise
variable {a:qc P} {U:FF CC} {s:RR} {g:qb} {i:ℤ}
def scaleBy (s:RR) (z:CC->CC):=fun x=>(s:CC)*z x
def grid (z:CC->CC):CC->Bool->ℤ:=Axes.plane.cell ∘ z
def target (z:CC->CC) (s:RR) (i:ℤ):=scaleBy (s/exp i) z
def jq (u:CC) (i:ℤ):=u/(exp (i:RR):CC)
def times (u:CC):CC→+CC:=AddMonoidHom.mk' (u*·) (mul_add u)
lemma qeG {u:CC} (hu:0 < ‖u‖) (hi:bin ‖u‖=i):
  1<=‖jq u i‖∧‖jq u i‖<=3:=by
 rw [jq,wc,kj,kz,uJ (kn _)]
 subst i
 have he:Real.exp 1<=3:=kl Real.exp_one_lt_d9.le (by norm_num)
 constructor
 ·rw [kS (by positivity),uG]
  exact (kK.mpr (uu (log ‖u‖))).trans_eq (exp_log hu)
 rw [kR (by positivity),kQ]
 apply kl _ (ka he (kn _).le)
 rw [<-ui]
 exact (exp_log hu).symm.le.trans (kK.mpr (kA _).le)
lemma qc.acts (a:qc P) (hu:U⊆P) (s:RR)
  (hp:0 < ‖a.slope g‖) (hi:bin ‖a.slope g‖=i):
  Axes.Acts U (scaleBy s a.val) (target a.val s i) g (times (jq (a.slope g) i)) 4:=by
 obtain ⟨h₁,h₂⟩:=qeG hp hi
 refine ⟨by norm_num,?_,?_,?_⟩
 ·intro x
  change ‖jq (a.slope g) i*x‖<=_
  rw [us]
  exact kb (by linarith) (kh _)
 ·intro x
  change _<=4*‖jq (a.slope g) i*x‖
  rw [us]
  nlinarith [kh x]
 have hm:qi (U×ˢ U) g⊆qi (P×ˢ P) g:=
  ua _ (uo hu hu)
 intro x hx y hy
 change ((s/exp (i:RR):RR):CC)*a.val x.2-((s/exp (i:RR):RR):CC)*a.val y.2=
  (a.slope g/(exp (i:RR):CC))*((s:CC)*a.val x.1-s*a.val y.1)
 rw [Complex.ofReal_div,<-wb,a.rel _ _ (hm hx) _ (hm hy)]
 ring
lemma qc.qiz (a:qc P) (hu:U⊆P) (s:RR)
  {x:qf} (hx:x∈all P) (hi:bin ‖a.slope (qma x)‖=i):
  Axes.Acts U (scaleBy s a.val) (target a.val s i) (qma (opposite x))
    (-(times (jq (a.slope (qma x)) i))) 4:=by
 have he:times (jq (a.slope (qma (opposite x))) i)=
    -times (jq (a.slope (qma x)) i):=by
  rw [a.neg hx]
  ext w
  change (-a.slope (qma x)/(exp (i:RR):CC))*w=
    -(a.slope (qma x)/(exp (i:RR):CC)*w)
  rw [neg_div,neg_mul]
 rw [<-he]
 exact a.acts hu s (a.nonzero (jA hx)) (by rw [a.neg hx,norm_neg,hi])
def indices (J:FF ℤ):=J-J+Icc (-2) 2
lemma qc.qhn {J:FF ℤ} {x:qf} (hx:x∈all P)
  (h₁:bin (length a.val x.1)∈J) (h₂:bin (length a.val x.2)∈J):
  bin ‖a.slope (qma x)‖∈indices J:=by
 have ht:=qcK (a.nonzero hx) (a.positive (qn.mp hx).1)
 rw [<-a.dist hx,kO] at ht
 refine mem_add.mpr ⟨_,wS h₂ h₁,bin ‖a.slope (qma x)‖ -
  (bin (length a.val x.2)-bin (length a.val x.1)),mem_Icc.mpr ?_,add_sub_cancel ..⟩
 omega
end qa.Scale
namespace qa
open qb
lemma qdj {C H:RR} {P:FF CC} (hC:qg C)
  (hc:0<=C) (hH:2<=H):
  ∃ F:FF qf,(#F:RR)<=128*C*#P^3*Real.log H∧
    ∀ x∈all P,x ∉ F->qs P H (qma x)∧qs P H (qma (opposite x)):=by
 let E:=(all P).filter fun x=>¬qs P H (qma x)
 have he:(#E:RR)<=64*C*#P^3*Real.log H:=
  hC.outside hc hH (ki _ _) (fun x hx=>(kc.mp hx).2)
 refine ⟨E∪E.image opposite,?_,?_⟩
 ·have ht:=kk (α:=RR) |>.mpr
    ((uj E (E.image opposite)).trans (zx kD _))
  rw [um] at ht
  linarith
 intro x hx hn
 constructor
 ·by_contra hm
  exact hn (ub _ (kc.mpr ⟨hx,hm⟩))
 by_contra hm
 exact hn (ue _ (kg.mpr
  ⟨opposite x,kc.mpr ⟨jA hx,hm⟩,rfl⟩))
namespace qmg
set_option maxHeartbeats 1800000 in
lemma Cover.qfR {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Add ι]
  {d:qmg ι κ} {E:FF qe} {P:FF CC} {b T B N:RR}
  {F:FF qf} (hF:(#F:RR)<=N)
  {J:FF α} (hJ:(#J:RR)<=B) (Y:α->CC->κ) (j:qb->α)
  (hj:∀ x∈qt (d.U.offDiag\E) lengthOf\F,j (qma x)∈J)
  (hq:∀ i∈J,(qmg.mk d.U d.X (Y i)).qY P b T
    ((qt (d.U.offDiag\E) lengthOf\F).filter fun x=>j (qma x)=i)):
  d.Cover P b T E B N:=by
 classical
 let S:=qt (d.U.offDiag\E) lengthOf\F
 let A:=fun y=>S.filter fun x=>Y (j (qma x))=y
 have hh (y) (x) (hx:x∈A y):
    (qmg.mk d.U d.X y).qY P b T (S.filter fun w=>j (qma w)=j (qma x)):=by
  obtain ⟨hx',rfl⟩:=kc.mp hx
  exact hq _ (hj _ hx')
 refine ⟨⟨J.image Y,A,F,(kk.mpr kD).trans hJ,hF,?_,?_⟩⟩
 ·intro y hy
  have hm (x) (hx:x∈A y):x∈S.filter fun w=>j (qma w)=j (qma x):=
    kc.mpr ⟨(kc.mp hx).1,rfl⟩
  refine ⟨fun x hx=>(hh _ _ hx).subset (hm _ hx),
    fun x hx=>(hh _ _ hx).ready _ (hm _ hx),
    fun x hx=>(hh _ _ hx).rev _ (hm _ hx),?_⟩
  intro g
  rcases uO ((A y).filter fun x=>qma x=g) with he|⟨x,hx⟩
  · rw [he]
    obtain ⟨i,hi,rfl⟩:=kg.mp (show y∈J.image Y by assumption)
    exact ((hq _ hi).lists g).mono (zA _)
  obtain ⟨hxa,rfl⟩:=kc.mp hx
  apply ((hh _ _ hxa).lists _).mono
  intro w hw
  obtain ⟨hwa,he⟩:=kc.mp hw
  exact kc.mpr ⟨kc.mpr ⟨(kc.mp hwa).1,congrArg j he⟩,he⟩
 intro x hx
 by_cases he:x∈F
 ·exact ub _ he
 have hs:=mem_sdiff.mpr ⟨hx,he⟩
 exact ue _ (mem_biUnion.mpr
  ⟨_,kf Y (hj x hs),kc.mpr ⟨hs,rfl⟩⟩)
end qmg
end qa
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C H:RR}
open scoped Pointwise
def vE (U:FF CC) (z:CC->CC) (s:RR):=
 Axes.plane.data U (scaleBy s z) (scaleBy s z)
lemma qeh:qB Bool 12=625:=by norm_num [qB]
lemma qho {J:FF ℤ} {B:RR} (hj:(#J:RR)<=B):
  ((indices J).card:RR)<=B^2*5:=by
 have hh:=kk (α:=RR) |>.mpr
    ((card_add_le (s:=J-J) (t:=Icc (-2:ℤ) 2)).trans
      (zt _ card_sub_le))
 rw [show (Icc (-2:ℤ) 2).card=5 by decide] at hh
 push_cast at hh
 rw [<-sq] at hh
 exact hh.trans (kb (ku (by positivity) hj 2) (by norm_num))
set_option maxHeartbeats 1800000 in
lemma qc.cover {a:qc P} {B N T:RR} {U:FF CC} (s:RR)
  (hl:qbr P a.val B N)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (hu:U⊆P)
  (hr:625*((vE U a.val s).rows.card:RR)*T<=H^2):
  ∃ E:FF qe,(#E:RR)<=N∧
    (vE U a.val s).Cover P 625 T E (B^2*5) (128*C*#P^3*Real.log H):=by
 obtain ⟨E,J,he,hj,h⟩:=hl.witness
 obtain ⟨F,hF,hf⟩:=qdj (P:=P) hC hc hH
 let S:=qt (U.offDiag\E) lengthOf\F
 have hs:S⊆all P:=sdiff_subset.trans
  (qo (sdiff_subset.trans (uh hu)) _)
 have hd:∀ p∈U.offDiag\E,bin (length a.val p)∈J:=by
  intro p hp
  exact h p (mem_sdiff.mpr ⟨uh hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
 refine ⟨E,he,qmg.Cover.qfR hF (qho hj)
  (fun i=>grid (target a.val s i)) (fun g=>bin ‖a.slope g‖) ?_ ?_⟩
 ·intro x hx
  obtain ⟨hx₁,hx₂,_⟩:=qn.mp (mem_sdiff.mp hx).1
  exact qc.qhn (a:=a) (hs hx) (hd _ hx₁) (hd _ hx₂)
 intro i _
 let A:=S.filter fun x=>bin ‖a.slope (qma x)‖=i
 have ha:A⊆all U:=(ki _ _).trans (sdiff_subset.trans
  (qo uR _))
 rw [<-qeh]
 change (Axes.plane.data U (scaleBy s a.val) (target a.val s i)).qY P (qB Bool 12) T A
 apply Axes.qbR (m:=12) (K:=4) (P:=P) (T:=T) (z:=scaleBy s a.val) (w:=target a.val s i) ha
  (fun g=>times (jq (a.slope g) i)) _ Axes.plane (by norm_num)
 ·intro x hx g hg
  rw [qeh]
  have hm:=hf _ (hs (kc.mp hx).1) (mem_sdiff.mp (kc.mp hx).1).2
  rcases mem_insert.mp hg with rfl|hg
  ·exact hr.trans hm.1.2.1
  rw [uE] at hg
  exact hg.symm ▸ hr.trans hm.2.2.1
 intro x hx
 obtain ⟨hx',hi⟩:=kc.mp hx
 exact ⟨a.acts hu _ (a.nonzero (hs hx')) hi,a.qiz hu _ (hs hx') hi⟩
end qa.Scale
namespace qa
open qb
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR} {G:FF qb} {g:qb} {c:ι×κ}
def Skew (P:FF CC) (T:RR) (g:qb) (c:ι×κ):=
 #P*T<=mass P g*(d.sizeX c.1+d.sizeY c.2)∧
¬(d.sizeX c.1<=T^4*d.sizeY c.2∧d.sizeY c.2<=T^4*d.sizeX c.1)
def skewed (P:FF CC) (T:RR) (g:qb):=
 (d.hits g).filter fun a=>d.Skew P T g (d.labels a)
variable {d}
set_option maxHeartbeats 1800000 in
lemma qki (ht:1<=T) (hn:0<#P) (hk:0< mass P g)
  (he:c∈d.edges g) (h:d.Skew P T g c):
  d.count g c*mass P g*T<=
    (mass P g)^2/#P*(d.sizeX c.1+d.sizeY c.2)+
      #P*charge (d.src c.1) (d.tgt c.2) g:=by
 have hp:(0:RR) < #P:=by exact_mod_cast hn
 have ht':0<T:=by linarith
 have hc:=vP (d.src c.1) (d.tgt c.2) g
 obtain ⟨hx,hy⟩:=d.vf he
 by_cases ha:d.count g c*#P*T<=mass P g*(d.sizeX c.1+d.sizeY c.2)
 ·apply wG _ (by positivity)
  rw [wH,kS hp]
  linarith [ka ha hk.le]
 have hm:1<d.count g c:=by
  by_contra! hl
  exact ha ((kb (kb hl hp.le) ht'.le).trans
    (by rw [uG];exact h.1))
 have hm':2<=d.count g c:=by
  unfold count pop at hm ⊢
  have hh:1<(qi (d.rect c) g).card:=by exact_mod_cast hm
  exact_mod_cast hh
 have hi:mass P g*T*Real.sqrt (d.area c) < d.count g c*#P:=by
  by_contra! hh
  have hu:=je.qbA hk hx hy ht (n:=(#P:RR)) (l:=d.count g c)
    (by nlinarith) (by nlinarith) hh
  exact h.2 ⟨hu.1,hu.2.1⟩
 apply zh (by positivity)
 change _<=(#P:RR)*((if 2<=d.count g c then d.count g c^2 else 0)/Real.sqrt (d.area c))
 rw [if_pos hm',<-uP,kS (Real.sqrt_pos.mpr (show 0<d.area c from kH hx hy))]
 linarith [ka hi.le (d.qbF g c)]
set_option maxHeartbeats 1800000 in
lemma qkj (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P)
  (hk:0< mass P g) (h:d.qM b g):
  ((d.skewed P T g).card:RR)*mass P g*T<=
    4*b*(mass P g)^2+#P*d.cost g:=by
 have ht':0<T:=by linarith
 have hb':0<b:=by linarith
 have hp:(0:RR) < #P:=by exact_mod_cast hn
 let E:=d.skewed P T g
 have he:∀ a∈E,d.labels a∈d.edges g:=
  fun _ ha=>kf _ (kc.mp ha).1
 let v:=fun c:ι×κ=>(mass P g)^2/#P*(d.sizeX c.1+d.sizeY c.2)+
      #P*charge (d.src c.1) (d.tgt c.2) g
 have hh:∀ c∈d.edges g,∑ _a∈E with d.labels _a=c,mass P g*T<=v c:=by
  intro c hc
  obtain ⟨hx,hy⟩:=d.vf hc
  have hch:=vP (d.src c.1) (d.tgt c.2) g
  rcases uO (E.filter fun a=>d.labels a=c) with hf | ⟨a,ha⟩
  · rw [hf,sum_empty]
    unfold v
    positivity
  obtain ⟨ha',rfl⟩:=kc.mp ha
  rw [ur,ky,<-ks]
  have hu:E.filter (fun x=>d.labels x=d.labels a)⊆qi (d.rect (d.labels a)) g:=by
    rw [<-qaS]
    exact ua _ (ki _ _)
  apply kl _ (qki ht hn hk hc (kc.mp ha').2)
  exact kb
    (kb (kk.mpr (km hu)) hk.le) ht'.le
 have hs:=qky he hh
 rw [ur,ky,<-ks] at hs
 apply hs.trans
 unfold v
 rw [ux,<-uz,<-uz,ux]
 apply wM
 have h':=ka (kk (α:=RR) |>.mpr (km hd)) hb'.le
 apply (ka
  (kr (h.sizeX.trans h') (h.sizeY.trans h')) (by positivity:0<=mass P g^2/#P)).trans
 field_simp
 nlinarith
set_option maxHeartbeats 1800000 in
lemma qeN {S:FF qf} (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hs:S⊆all d.U) (he:∀ z∈S,d.qM b (qma z))
  (hr:∀ z∈S,d.Skew P T (qma z) (d.labels (left z))):
  (#S:RR)*T<=96*b*C*L #P*#P^3:=by
 let G:=S.image qma
 have hs':S⊆all P:=hs.trans (qo (uh hd) _)
 have hg:=vA hs'
 have hu:∀ g∈G,‖g.u‖=1:=fun g h=>(hg g h).1
 have ht':0<T:=by linarith
 have hb':0<b:=by linarith
 have h:=vW hs' (G:=G) (fun _ h=>kf _ h)
  (d.skewed P T) (fun _=>P×ˢ P)
  (fun _ h=>kc.mpr ⟨qS (hs h),hr _ h⟩)
  (fun _ h=>(qu.mp (jp (hs' h))).1)
 simp_rw [jo] at h
 apply (kb h ht'.le).trans
 rw [wr]
 apply kl (b:=∑ g∈G,(4*b*(mass P g)^2+#P*d.cost g))
 ·apply kt
  intro g h
  have hk:0< mass P g:=wp (by norm_num) (hg g h).2
  obtain ⟨z,hz,rfl⟩:=kg.mp h
  have hv:=he z hz
  apply kl _ (qkj ht hb hn hd hk hv)
  exact kb (kb
    (kk.mpr (card_filter_le _ _)) hk.le) ht'.le
 rw [ux,<-uz,<-uz]
 have hl:=jm #P
 have ht₁:=hC.second hc hu (fun g h=>(hg g h).2)
 have ht₂:=d.qbE hC hc hd hu
 have hx:=ka ht₁ (show 0<=4*b by positivity)
 have hy:=ka ht₂ (ke #P)
 have hz:=kb hb (show 0<=C*L #P*#P^3 by positivity)
 linarith
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR}
variable {H:RR}
def qaG (P:FF CC) (H T:RR) (p:qe):=
 #P*T^5<=H^2*d.sizeX (d.X p.1)∧
  T^8*d.sizeX (d.X p.2) < d.sizeX (d.X p.1)
def qac (P:FF CC) (T:RR) (z:qf):=
 d.Skew P T (qma z) (d.labels (left z))
def flip (x:qf):=jw (opposite x)
lemma qgW:Function.Injective flip:=qcJ.comp qea
variable {d} {S:FF qf}
lemma qlb {x:qf} (ht:1<=T) (hx:d.qaG P H T x.1)
  (hg:qs P H (qma x)) (hr:qs P H (qma (opposite x)))
  (he:x∈all P):d.qac P T x∨d.qac P T (flip x):=by
 have hh:=qkg (u:=d.sizeY (d.Y x.2.1)) ht (ke _) (ke _)
  (ke _) (ke _) hg.2.1 hr.2.1 hx.1 hx.2
 unfold qac flip
 rw [qaO (jA he)]
 exact hh
set_option maxHeartbeats 1800000 in
lemma qkZ (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hs:S⊆all d.U)
  (h₁:∀ x∈S,d.qM b (qma x)∧qs P H (qma x))
  (h₂:∀ x∈S,d.qM b (qma (opposite x))∧qs P H (qma (opposite x)))
  (hu:∀ x∈S,d.qaG P H T x.1):
  (#S:RR)*T<=192*b*C*L #P*#P^3:=by
 let A:=S.filter fun x=>d.qac P T x
 let B:=S.filter fun x=>d.qac P T (flip x)
 have ha:(#A:RR)*T<=96*b*C*L #P*#P^3:=
  qeN hC hc ht hb hn hd ((ki _ _).trans hs)
    (fun x hx=>(h₁ x (kc.mp hx).1).1) (fun _ hx=>(kc.mp hx).2)
 have hh:(#B:RR)*T<=96*b*C*L #P*#P^3:=by
  rw [<-kE B qgW]
  apply qeN (d:=d) hC hc ht hb hn hd
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=kg.mp hx
    exact qaN (jA (hs (kc.mp hy).1))
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=kg.mp hx
    have he:=(kc.mp hy).1
    rw [flip,qaO (jA (hs he))]
    exact (h₂ _ he).1
  intro x hx
  obtain ⟨y,hy,rfl⟩:=kg.mp hx
  exact (kc.mp hy).2
 have he:S⊆A∪B:=by
  intro x hx
  have h:=qlb ht (hu x hx) (h₁ x hx).2 (h₂ x hx).2
    (qo (uh hd) _ (hs hx))
  exact mem_union.mpr (h.imp (fun h=>kc.mpr ⟨hx,h⟩) (fun h=>kc.mpr ⟨hx,h⟩))
 have hu':=kk (α:=RR) |>.mpr ((km he).trans (uj _ _))
 rw [um] at hu'
 linarith [kb hu' (show 0<=T by linarith)]
end qmg
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR}
variable {H B N:RR} {E:FF qe}
variable [Add ι]
def test (P:FF CC) (H T:RR) (E:FF qe):=
 (d.U.offDiag\E).filter fun p=>d.qaG P H T p
def qbl (P:FF CC) (H T:RR):=
 (d.U×ˢ d.U).filter fun p=>d.qaG P H T p
variable {d}
set_option maxHeartbeats 1800000 in
lemma Cover.qla (h:d.Cover P b 0 E B N) (hC:qg C)
  (hc:0<=C) (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P) (hH:2<=H):
  ((qt (d.test P H T E) lengthOf).card:RR)*T<=
    (N+128*C*#P^3*Real.log H)*T+B*(192*b*C*L #P*#P^3):=by
 obtain ⟨J,A,F,hJ,hF,hA,hcov⟩:=h.witness
 let S:=qt (d.test P H T E) lengthOf
 obtain ⟨F₀,hF₀,hh⟩:=qdj (P:=P) hC hc hH
 let R:=fun y=>A y∩(S\F₀)
 have hsub:S⊆(F∪F₀)∪J.biUnion R:=by
  intro z hz
  by_cases he:z∈F₀
  ·exact ub _ (ue _ he)
  have h':=hcov (qo (ki _ _) _ hz)
  rcases mem_union.mp h' with h|h
  ·exact ub _ (ub _ h)
  obtain ⟨y,hy,hz'⟩:=mem_biUnion.mp h
  exact ue _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',mem_sdiff.mpr ⟨hz,he⟩⟩⟩)
 have he:=((km hsub).trans (uj _ _)).trans
  (zx zd _)
 have ht':0<T:=by linarith
 have he':=kb (kk (α:=RR) |>.mpr he) ht'.le
 push_cast at he'
 apply he'.trans
 rw [uN,wr]
 have hv:=kk (α:=RR) |>.mpr (uj F F₀)
 rw [um] at hv
 apply kr (kb (hv.trans (kr hF hF₀)) ht'.le)
 have hl:=jm #P
 have hb':0<b:=by linarith
 apply kl _ (kb hJ (by positivity))
 rw [<-ky,<-ur]
 apply kt
 intro y hy
 have hs:R y⊆all d.U:=inter_subset_left.trans (hA y hy).subset
 have hm (x) (hx:x∈R y):=hh x (qo (uh hd) _ (hs hx))
  (mem_sdiff.mp (mem_inter.mp hx).2).2
 apply qkZ (H:=H) (d:=qmg.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd hs
  (fun x hx=>⟨((hA y hy).ready x (mem_inter.mp hx).1).1,(hm x hx).1⟩)
  (fun x hx=>⟨((hA y hy).rev x (mem_inter.mp hx).1).1,(hm x hx).2⟩)
 intro z hz
 have hmem:z∈S:=(mem_sdiff.mp (mem_inter.mp hz).2).1
 exact (kc.mp (qn.mp hmem).1).2
lemma Cover.unequal (h:d.Cover P b 0 E B N) (hC:qg C)
  (hc:0<=C) (ht:1<=T) (hb:1<=b) (hn:0<#P) (hd:d.U⊆P) (hH:2<=H):
  ((d.qbl P H T).card:RR)<=#P+(#E:RR)+
    Real.sqrt ((distinctDistances P:RR)*(N+128*C*#P^3*Real.log H+
      B*(192*b*C*L #P*#P^3)/T)):=by
 have hu:d.qbl P H T⊆(d.U.diag∪E)∪d.test P H T E:=by
  intro p hp
  obtain ⟨h,hh⟩:=kc.mp hp
  rw [<-diag_union_offDiag] at h
  by_cases h':p∈E
  ·exact ub _ (ue _ h')
  rcases mem_union.mp h with he|he
  ·exact ub _ (ub _ he)
  exact ue _ (kc.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
 have he:=h.qla hC hc ht hb hn hd hH
 have ht':0<T:=by linarith
 have hsub:d.test P H T E⊆P.offDiag:=
  (ki _ _).trans (sdiff_subset.trans (uh hd))
 have hp:=kk (α:=RR) |>.mpr (((km hu).trans (uj _ _)).trans
  (zu (uj _ _) _))
 rw [diag_card] at hp
 push_cast at hp
 apply hp.trans
 apply kr (wM (kk.mpr (km hd)) _)
 apply zn
 apply (vX hsub).trans
 apply ka _ (ke _)
 rw [<-sub_le_iff_le_add',kS ht']
 linarith
end qmg
end qa
namespace qa.Scale
open qb Real
variable {P:FF CC} {C H T B N:RR}
def budget (n D:ℕ) (C H T B N:RR):=
 n+N+sqrt (D*(256*C*n^3*Real.log H+B^2*5*(304*625^3*C*L n*n^3)/T))
structure vk (P:FF CC) (z:CC->CC) (H T R:RR):Prop where
 unequal:∀ s:RR,(((vE P z s).qbl P H T).card:RR)<=R
 poor:∀ (s:RR),∀ U⊆P,625*((vE U z s).rows.card:RR)*T<=H^2->
  (((vE U z s).poor P T).card:RR)<=R
lemma qc.qkQ {a:qc P} (hl:qbr P a.val B N)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (ht:1<=T) (hn:0<#P):
  vk P a.val H T (budget #P (distinctDistances P) C H T B N):=by
 have hv:=ze (show 1<=H by linarith)
 have hh:=jm #P
 constructor
 ·intro s
  obtain ⟨E,he,h⟩:=qc.cover (a:=a) (T:=0) s hl hC hc hH
    (Subset.rfl:P⊆P) (by rw [wA];exact uV _)
  apply (h.unequal hC hc ht (by norm_num) hn Subset.rfl hH).trans
  unfold budget
  apply kr (kr uC he)
  apply Real.sqrt_monotone
  apply ka _ (ke _)
  apply kr
  ·exact zZ (by ring)
  gcongr <;> norm_num
 intro s U hu hr
 obtain ⟨E,he,h⟩:=qc.cover (a:=a) s hl hC hc hH hu hr
 apply (h.qej hC hc ht (by norm_num) hn hu).trans
 unfold budget
 apply kr (kr uC he)
 apply Real.sqrt_monotone
 apply ka _ (ke _)
 gcongr
 norm_num
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
def qme (z:CC->CC) (s:RR):=grid (scaleBy s z)
lemma vH {s:RR} (hs:0<=s) (z:CC->CC) (x y:CC):
  ‖scaleBy s z x-scaleBy s z y‖=s*dist (z x) (z y):=by
 rw [scaleBy,scaleBy,<-wb,us,kj,kz,
  abs_of_nonneg hs,uk]
lemma qhO {s R:RR} {m:ℕ} (hs:0<=s) (hm:2*s*R+1<=m)
  (x:CC):
  (((ball P z x R).image (qme z s)).card:RR)<=qB Bool m:=by
 apply jz
 intro i hi j hj t
 obtain ⟨a,ha,rfl⟩:=kg.mp hi
 obtain ⟨b,hb,rfl⟩:=kg.mp hj
 apply (Axes.plane.gap (scaleBy s z a) (scaleBy s z b) t).trans
 rw [vH hs]
 have h₁:dist (z a) (z b)<=2*R:=by
  linarith [dist_triangle_left (z a) (z b) (z x),(kc.mp ha).2,(kc.mp hb).2]
 linarith [ka h₁ hs]
def low (P:FF CC) (z:CC->CC) (s v:RR):=
 P.filter fun x=>freq P (qme z s) (qme z s x) < v
def high (P:FF CC) (z:CC->CC) (s v:RR):=
 P.filter fun x=>v<=freq P (qme z s) (qme z s x)
variable {r:CC->RR} {R s v:RR}
lemma Radii.positive (h:Radii P z ρ r) (hi:Set.InjOn z (P:Set CC))
  (hv:1<ρ*#P) {x} (hx:x∈P):0<r x:=by
 by_contra! hh
 have hs:ball P z x (r x)⊆{x}:=by
  intro y hy
  obtain ⟨hy',he⟩:=kc.mp hy
  have he':z x=z y:=dist_le_zero.mp (he.trans hh)
  exact mem_singleton.mpr (hi hx hy' he').symm
 have hl:=(h.large x hx).trans (kk.mpr (km hs))
 simpa using hv.trans_le hl
lemma Radii.low (h:Radii P z ρ r) (hr:0<R) (hs:s*R=4)
  {x} (hx:x∈P) (hh:R<=r x):
  x∈low P z s (2*ρ*#P):=by
 have hp:0<s:=zw (by linarith:0<s*R) hr.le
 have hu:P.filter (fun y=>qme z s y=qme z s x)⊆
    P.filter (fun y=>dist (z x) (z y) < r x):=by
  intro y hy
  obtain ⟨hy',he⟩:=kc.mp hy
  have h₁:=Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) he.symm
  rw [vH hp.le] at h₁
  refine kc.mpr ⟨hy',wp (lt_of_mul_lt_mul_left ?_ hp.le) hh⟩
  linarith
 have hv:0<ρ*#P:=by
  have hu':x∈P.filter (fun y=>dist (z x) (z y) < r x):=
    kc.mpr ⟨hx,by rw [dist_self];exact hr.trans_le hh⟩
  exact (kB.mpr (card_pos.mpr ⟨_,hu'⟩)).trans_le (h.small _ hx)
 exact kc.mpr ⟨hx,((kk.mpr (km hu)).trans
  (h.small x hx)).trans_lt (by linarith)⟩
lemma qhP (hv:0<=v) (hs:0<=s) (he:s*R=4) (x:CC):
  (((ball (low P z s v) z x R).card):RR)<=361*v:=by
 let A:=ball (low P z s v) z x R
 let f:=qme z s
 have h₁:(A.image f).card<=(361:RR):=by
  have h₀:=qhO (P:=low P z s v) (z:=z) (m:=9) hs (by push_cast;linarith) x
  norm_num [qB] at h₀
  exact_mod_cast h₀
 change (#A:RR)<=_
 rw [<-jh (show ∀ y∈A,f y∈A.image f from fun _ hy=>kf _ hy)]
 apply kl _ (kb h₁ hv)
 rw [<-ky,<-ur]
 apply kt
 intro i hi
 obtain ⟨y,hy,rfl⟩:=kg.mp hi
 have h₂:=(kc.mp (kc.mp hy).1).2
 exact kl (kk.mpr (km (ua _
  (show A⊆P from (ki _ _).trans (ki _ _))))) h₂.le
set_option maxHeartbeats 1800000 in
lemma Radii.qgR (h:Radii P z ρ r) (hr:0<R) (he:s*R=4)
  (hp:0<ρ*#P):
  (((P.filter fun x=>r x<=R) \ high P z s (ρ*#P/2048)).card:RR)<=#P/4:=by
 let v:=ρ*#P/2048
 let X:=(P.filter fun x=>r x<=R) \ high P z s v
 let A:=(X×ˢ P).filter fun p=>dist (z p.1) (z p.2)<=R
 have hs:0<s:=zw (by linarith:0<s*R) hr.le
 have hl:(#X:RR)*(ρ*#P)<=#A:=by
  have ha:∀ p∈A,p.1∈X:=fun _ ha=>(kq.mp (kc.mp ha).1).1
  rw [kp ha,uq,<-ky,<-ur]
  apply kt
  intro x hx
  obtain ⟨hx',hr'⟩:=kc.mp (mem_sdiff.mp hx).1
  apply (h.large _ hx').trans
  apply kk.mpr
  apply uv (fun y=>(x,y))
  · intro y hy
    obtain ⟨hy',hh⟩:=kc.mp hy
    exact kc.mpr ⟨kc.mpr ⟨kq.mpr ⟨hx,hy'⟩,hh.trans hr'⟩,rfl⟩
  exact fun u _ w _ eq=>congrArg Prod.snd eq
 have hu:(#A:RR)<=#P*(361*v):=by
  have ha:∀ p∈A,p.2∈P:=fun _ ha=>(kq.mp (kc.mp ha).1).2
  rw [kp ha,uq,<-ky,<-ur]
  apply kt
  intro y _
  apply kl _ (qhP (P:=P) (z:=z) (v:=v) (by unfold v;positivity) hs.le he y)
  apply kk.mpr
  apply uv Prod.fst
  · intro p hp'
    obtain ⟨h₁,rfl⟩:=kc.mp hp'
    obtain ⟨h₂,h₃⟩:=kc.mp h₁
    obtain ⟨hx,hx'⟩:=mem_sdiff.mp (kq.mp h₂).1
    have hx'':=(kc.mp hx).1
    exact kc.mpr ⟨kc.mpr ⟨hx'',wD
      (fun e=>hx' (kc.mpr ⟨hx'',e⟩))⟩,(zo ..).le.trans h₃⟩
  exact fun a ha b hb eq=>Prod.ext eq ((kc.mp ha).2.trans (kc.mp hb).2.symm)
 apply kC _ hp
 apply (hl.trans hu).trans
 unfold v
 linarith [kG (ke (α:=RR) #P) hp.le]
set_option maxHeartbeats 1800000 in
lemma median (hi:Set.InjOn z (P:Set CC)) (hn:0<#P)
  (hρ:0<ρ) (hρ':ρ<=1) (hv:1<ρ*#P):
  ∃ s:RR,0<s∧
    (#P:RR)/4<=(high P z s (ρ*#P/2048)).card∧
    (#P:RR)/2<=(low P z s (2*ρ*#P)).card:=by
 obtain ⟨r,h⟩:=qbP z hn hρ hρ'
 have hp:(0:RR) < #P:=by exact_mod_cast hn
 obtain ⟨x,hx,ha,hb⟩:=quantile P r (show 0<(#P:RR)/2 by positivity) (by linarith)
 let s:=4/r x
 have hr:=h.positive hi hv hx
 have he:s*r x=4:=uH _ hr.ne'
 refine ⟨s,by unfold s;positivity,?_,?_⟩
 ·let A:=P.filter fun y=>r y<=r x
  let B:=high P z s (ρ*#P/2048)
  have hl:(#A:RR)<=((A\B).card:RR)+#B:=by
    have hu:A⊆(A\B)∪B:=by grind
    exact_mod_cast (km hu).trans (uj _ _)
  have hu:((A\B).card:RR)<=#P/4:=h.qgR hr he (by linarith)
  change _<=(#B:RR)
  change _<=(#A:RR) at ha
  linarith
 have hh:P⊆(P.filter fun y=>r y<r x)∪low P z s (2*ρ*#P):=by
  intro y hy
  rcases lt_or_ge (r y) (r x) with ht|ht
  ·exact ub _ (kc.mpr ⟨hy,ht⟩)
  exact ue _ (h.low hr he hy ht)
 have hl:=kk (α:=RR) |>.mpr ((km hh).trans (uj _ _))
 rw [um] at hl
 linarith
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {H:RR}
variable {R T s v:RR}
lemma qdw:high P z s v⊆P:=ki _ _
lemma qhZ:low P z s v⊆P:=ki _ _
lemma qhl:(((high P z s v).image (qme z s)).card:RR)*v<=#P:=by
 let A:=high P z s v
 let f:=qme z s
 rw [<-ky,<-ur]
 apply kl (b:=∑ i∈A.image f,freq P f i)
 ·apply kt
  intro i hi
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  exact (kc.mp hx).2
 apply (kv (wx f qdw) (fun _ _ _=>va ..)).trans_eq
 exact jh fun _ h=>kf _ h
lemma qhX (hv:0<=v) {U:FF CC} (hu:U⊆P):
  ((low P z s v∩U).card:RR)<=((U.image (qme z s)).card:RR)*v:=by
 let A:=low P z s v∩U
 let f:=qme z s
 have hi:∀ x∈A,f x∈U.image f:=fun _ hx=>kf _ (mem_inter.mp hx).2
 have hp:A⊆P:=inter_subset_right.trans hu
 rw [<-jh hi,<-ky,<-ur]
 apply kt
 intro i _
 by_cases he:i∈A.image f
 ·obtain ⟨x,hx,rfl⟩:=kg.mp he
  exact (kk.mpr (km (ua _ hp))).trans
    (kc.mp (mem_inter.mp hx).1).2.le
 have he':A.filter (fun x=>f x=i)=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact he (kg.mpr ⟨x,(kc.mp hx).1,(kc.mp hx).2⟩)
 change ((A.filter _).card:RR)<=_
 rw [he',zf,wy]
 exact hv
lemma vk.cut (h:vk P z H T R) (ht:1<=T)
  (hv:#P*T^5<=H^2*v)
  (hc:(#P:RR)/4<=(high P z s v).card):
  ((P\high P z s (v/T^8)).card:RR)*#P<=4*R:=by
 let A:=high P z s v
 let B:=P\high P z s (v/T^8)
 have hs:A×ˢ B⊆(vE P z s).qbl P H T:=by
  intro p hp
  obtain ⟨hx,hy⟩:=kq.mp hp
  obtain ⟨hx',hh⟩:=kc.mp hx
  obtain ⟨hy',he⟩:=mem_sdiff.mp hy
  refine kc.mpr ⟨kq.mpr ⟨hx',hy'⟩,hv.trans
    (ka hh (uV _)),?_⟩
  have hl:freq P (qme z s) (qme z s p.2) < v/T^8:=
    wD fun e=>he (kc.mpr ⟨hy',e⟩)
  have ht':0<T:=by linarith
  rw [lt_div_iff₀ (by positivity),kQ] at hl
  exact hl.trans_le hh
 have he:=(kk.mpr (km hs)).trans (h.unequal s)
 rw [ud,ul] at he
 change _<=(#A:RR) at hc
 change (#B:RR)*#P<=_
 linarith [kb hc (ke #B)]
end qa.Scale
end
section
open Finset
open scoped Pointwise
namespace qa.qd
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [FiniteDimensional RR V] {A:FF G} {f:G->V}
def space (f:G->V) (A:FF G):=
 Submodule.span RR (f '' (↑A:Set G))
omit [FiniteDimensional RR V] in
lemma qau (f:G->V) {a:G} (ha:a∈A):f a∈space f A:=
 Submodule.subset_span ⟨a,ha,rfl⟩
omit [FiniteDimensional RR V] in
lemma qcu (f:G->V) {B:FF G} (h:A⊆B):
  space f A<=space f B:=
 Submodule.span_mono (Set.image_mono h)
omit [FiniteDimensional RR V] in
lemma qkq {W:Submodule RR V} (h:∀ a∈A,f a∈W):space f A<=W:=
 Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩;exact h _ ha)
variable [DecidableEq G]
omit [FiniteDimensional RR V] in
lemma qeQ (f:G->V) (A:FF G) (a:G):
  space f (insert a A)=space f A ⊔ RR ∙f a:=by
 unfold space
 rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
set_option maxHeartbeats 1800000 in
lemma qkt (h:0<finrank RR (space f A)):
  ∃ v∈A,∃ B⊆A,f v ∉ space f B∧
    finrank RR (space f B)+1=finrank RR (space f A)∧
    (∀ a∈B,‖f a‖<=‖f v‖)∧
    ∀ x∈A,‖f x‖ < ‖f v‖->f x∈space f B:=by
 let E:=A.powerset.filter fun B=>space f B=space f A
 let g:=fun x=>1+‖f x‖
 obtain ⟨S,hS,hmin⟩:=exists_min_image E (fun B=> ∑ a∈B,g a)
  (show E.Nonempty from ⟨A,kc.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
 obtain ⟨hs,he⟩:=kc.mp hS
 have hs':=mem_powerset.mp hs
 have hn:S.Nonempty:=by
  by_contra! h'
  rw [<-he,h'] at h
  rw [space,Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
  omega
 obtain ⟨v,hv,hmax⟩:=exists_max_image S (fun a=> ‖f a‖) hn
 let B:=S.erase v
 have hb:B⊆A:=(erase_subset _ _).trans hs'
 have hS:space f B ⊔ RR ∙f v=space f A:=by
  rw [<-qeQ,show insert v B=S from insert_erase hv,he]
 have hsum:∑ i∈S,g i=g v+∑ i∈B,g i:=(add_sum_erase _ _ hv).symm
 have hv':f v ∉ space f B:=by
  intro ht
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
  have e:=hmin B (kc.mpr ⟨mem_powerset.mpr hb,hS⟩)
  rw [hsum] at e
  have hg:0<g v:=by unfold g;positivity
  linarith
 have hr:finrank RR (space f B)+1=finrank RR (space f A):=by
  rw [<-hS,Submodule.finrank_sup_span_singleton hv']
 refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha=>hmax _ (mem_erase.mp ha).2,?_⟩
 intro x hx hlt
 by_contra ht
 have hxb:x ∉ B:=fun hx=>ht (qau f hx)
 have hx':insert x B⊆A:=insert_subset hx hb
 have he':space f (insert x B)=space f A:=by
  apply Submodule.eq_of_le_of_finrank_le (qcu f hx')
  rw [qeQ,Submodule.finrank_sup_span_singleton ht,hr]
 have hcmp:=hmin (insert x B) (kc.mpr ⟨mem_powerset.mpr hx',he'⟩)
 rw [hsum,sum_insert hxb] at hcmp
 unfold g at hcmp
 linarith
end qa.qd
namespace qa.qd
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [FiniteDimensional RR V] {A:FF G} {f:G->V}
variable [AddCommGroup G] [DecidableEq G] {R r:RR}
structure Phase (f:G->V):Prop where
 zero:f 0=0
 norm:∀ x,‖f x‖<=4
 add:∀ a b,‖f a+f b‖<=1->f (a+b)=f a+f b
 sub:∀ a b,‖f a-f b‖<=1->f (a-b)=f a-f b
lemma cluster (hr:0<r) (hrR:r<=R)
  (hA:∀ i∈A,‖f i‖<=R) {B:FF G}
  (hB:∀ a b,a∈A->b∈A->‖f a-f b‖ < r->a-b∈B):
  (#A:RR)<=(6*R/r)^finrank RR (space f A)*#B:=by
 let F:G->space f A:=fun a=>if h:a∈A then ⟨f a,qau f h⟩ else 0
 have he (a) (h:a∈A):(F a:V)=f a:=by simp [F,h]
 apply qbo A F hr hrR
 ·intro a ha
  change ‖(F a:V)‖<=R
  rw [he a ha]
  exact hA a ha
 intro b hb
 apply uv (fun a=>a-b)
 ·intro a ha
  obtain ⟨ha',hd⟩:=kc.mp ha
  have heq:‖f a-f b‖ < r:=by
    rw [<-he a ha',<-he b hb,<-uk]
    exact hd
  exact hB a b ha' hb heq
 exact fun _ _ _ _ e=>sub_left_inj.mp e
variable [Fintype G]
def qcs (f:G->V) (r:RR):FF G:=univ.filter fun x=> ‖f x‖<=r
lemma Phase.first (hf:Phase f):
  (kd G:RR)<=24^finrank RR V*(qcs f 1).card:=by
 have h:(kd G:RR)<=(6*4/1:RR)^finrank RR V*(qcs f 1).card:=by
  rw [<-wn]
  apply qbo univ f (by norm_num) (by norm_num) (fun a _=>hf.norm a)
  intro b _
  apply uv (fun a=>a-b)
  · intro a ha
    have he:=(kc.mp ha).2
    rw [uk] at he
    exact kc.mpr ⟨wt _,by rw [hf.sub a b he.le];exact he.le⟩
  exact fun _ _ _ _ e=>sub_left_inj.mp e
 norm_num at h
 exact h
omit [Fintype G] in
set_option maxHeartbeats 1800000 in
lemma Phase.step (hf:Phase f) (h:0<finrank RR (space f A)) (hR:R<=1)
  (hA:∀ i∈A,‖f i‖<=R)
  (hc:∀ a b,a∈A->b∈A->‖f a-f b‖ < R->a-b∈A):
  ∃ v∈A,∃ B⊆A,0 < ‖f v‖∧f v ∉ space f B∧
    finrank RR (space f B)+1=finrank RR (space f A)∧
    (∀ a∈B,‖f a‖<=‖f v‖)∧
    (∀ a b,a∈B->b∈B->‖f a-f b‖ < ‖f v‖->a-b∈B)∧
    (#A:RR)<=(6*R/‖f v‖)^finrank RR (space f A)*#B:=by
 obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩:=qkt h
 have hp:=norm_pos_iff.mpr (show f v≠0 from fun h=>hn (h.symm ▸ (space f S).zero_mem))
 have hr:=hA v hv
 let B:=A.filter fun i=> ‖f i‖<=‖f v‖∧f i∈space f S
 have hb:B⊆A:=ki _ _
 have hsp:space f B=space f S:=by
  apply zQ
  ·exact qkq (fun a ha=>(kc.mp ha).2.2)
  apply qcu
  exact fun i hi=>kc.mpr ⟨hs hi,hm _ hi,qau f hi⟩
 have hmem (a b) (ha:a∈A) (hd:b∈A) (hab:‖f a-f b‖ < ‖f v‖):
    a-b∈B:=by
  have hx:=hc a b ha hd (hab.trans_le hr)
  have hy:‖f (a-b)‖ < ‖f v‖:=by
    rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
    exact hab
  exact kc.mpr ⟨hx,hy.le,hh _ hx hy⟩
 refine ⟨v,hv,B,hb,hp,by rw [hsp];exact hn,by rw [hsp];exact he,
  fun _ ha=>(kc.mp ha).2.1,fun a b ha hb'=>hmem a b (hb ha) (hb hb'),?_⟩
 exact cluster hp hr hA hmem
end qa.qd
namespace qa.qd
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [FiniteDimensional RR V] {f:G->V}
variable [AddCommGroup G] [DecidableEq G]
def interval (m:ℕ):=Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem qdB (m:ℕ):(interval m).card=2*m+1:=by
 rw [interval,Int.card_Icc]
 omega
lemma qdA {m:ℕ} {i:ℤ} (hi:i∈interval m):|(i:RR)|<=m:=by
 have h:=mem_Icc.mp hi
 exact_mod_cast (kO.mpr h:|i|<=(m:ℤ))
def extend (B:FF G) (v:G) (m:ℕ):=
 (interval m×ˢ B).image fun p=>p.1 • v+p.2
lemma ja {B:FF G} {v x:G} {m:ℕ}:
  x∈extend B v m<->∃ i∈interval m,∃ b∈B,i • v+b=x:=by
 simp only [extend,kg,Prod.exists,kq]
 grind
inductive Boxed:ℕ->FF G->Prop where
 | base {B:FF G} (h₀:0∈B) (hB:∀ a∈B,∀ b∈B,a-b∈B):Boxed 0 B
 | step {k:ℕ} {B:FF G} (v:G) (m:ℕ) (h:Boxed k B)
    (he:(extend B v m).card=(2*m+1)*#B):Boxed (k+1) (extend B v m)
lemma Boxed.jy {B:FF G} {k:ℕ} (h:Boxed k B):0∈B:=by
 induction h with
 | base h _=>exact h
 | step v m _ _ ih=>exact ja.mpr ⟨0,by simp [interval],0,ih,by simp⟩
omit [NormedSpace RR V] [FiniteDimensional RR V] [DecidableEq G] in
lemma Phase.nat (hf:Phase f) (v:G) (n:ℕ) (h:(n:RR)*‖f v‖<=1):
  f (n • v)=n • f v:=by
 induction n with
 | zero=>simp [hf.zero]
 | succ n ih=>
  have h':(n:RR)*‖f v‖<=1:=
    (kb (kk.mpr (Nat.le_succ n)) (kh _)).trans h
  rw [wR,hf.add,ih h',wR]
  rw [ih h',<-wR]
  exact norm_nsmul_le.trans h
omit [FiniteDimensional RR V] [DecidableEq G] in
lemma Phase.int (hf:Phase f) (v:G) (n:ℤ) (h:|(n:RR)| *‖f v‖<=1):
  f (n • v)=(n:RR) • f v:=by
 rw [Int.cast_smul_eq_zsmul]
 obtain ⟨k,rfl|rfl⟩:=Int.eq_nat_or_neg n
 ·rw [we,we]
  exact hf.nat v _ (by simpa using h)
 have h':(k:RR)*‖f v‖<=1:=by simpa using h
 rw [neg_smul,we,neg_smul,we,<-zero_sub,hf.sub]
 ·rw [hf.zero,hf.nat v _ h',zero_sub]
 rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
 exact norm_nsmul_le.trans h'
omit [FiniteDimensional RR V] in
set_option maxHeartbeats 1800000 in
lemma Phase.qgL (hf:Phase f) {B:FF G} {W:Submodule RR V}
  {v:G} {δ:RR} {m k:ℕ} (hn:f v ∉ W)
  (hp:(k+1:RR)*δ<=1) (hδ:0<=δ) (hm:m*‖f v‖<=δ)
  (hb:∀ b∈B,f b∈W∧‖f b‖<=k*δ):
  (extend B v m).card=(2*m+1)*#B∧
    ∀ z∈extend B v m,‖f z‖<=(k+1:RR)*δ∧f z∈W ⊔ RR ∙f v:=by
 have he {i:ℤ} {b:G} (hi:i∈interval m) (hx:b∈B):
    f (i • v+b)=(i:RR) • f v+f b∧‖(i:RR) • f v+f b‖<=(k+1:RR)*δ:=by
  have h₁:=(kb (qdA hi) (kh _)).trans hm
  have h₂:‖(i:RR) • f v+f b‖<=(k+1:RR)*δ:=by
    apply (uU _ _).trans
    rw [wO,kz]
    linarith [(hb b hx).2]
  have h₃:=hf.int v i (h₁.trans (by nlinarith [ke (α:=RR) k]))
  exact ⟨(hf.add _ _ (by rw [h₃];exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
 constructor
 ·unfold extend
  rw [<-qdB,<-ud,card_image_iff]
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
  obtain ⟨hi,hx⟩:=kq.mp ha
  obtain ⟨hj,hy⟩:=kq.mp hb'
  exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
    ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
 intro z hz
 obtain ⟨i,hi,b,hx,rfl⟩:=ja.mp hz
 rw [(he hi hx).1]
 refine ⟨(he hi hx).2,Submodule.mem_sup.mpr ⟨f b,(hb b hx).1,_,?_,wW _ _⟩⟩
 exact Submodule.smul_mem _ (i:RR) (Submodule.mem_span_singleton_self (f v))
end qa.qd
namespace qa.qd
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [FiniteDimensional RR V] {A:FF G} {f:G->V}
variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R:RR}
set_option maxHeartbeats 1800000 in
lemma Phase.qfO (hf:Phase f) (hd:0<δ)
  (hR:0<R) (hu:R<=1)
  (hA:∀ i∈A,‖f i‖<=R)
  (hc:∀ a b,a∈A->b∈A->‖f a-f b‖ < R->a-b∈A)
  (k:ℕ) (hr:finrank RR (space f A)=k) (hk:(k:RR)*δ<=1):
  ∃ B:FF G,Boxed k B∧
    (∀ b∈B,f b∈space f A∧‖f b‖<=(k:RR)*δ)∧
    (#A:RR)<=6^(k^2)*(R/δ)^k*#B:=by
 induction k generalizing A R with
 | zero=>
  let B:=univ.filter fun x=>f x=0
  have hb:Boxed 0 B:=by
    refine .base (kc.mpr ⟨wt _,hf.zero⟩) ?_
    intro x hx y hy
    have h₀:=(kc.mp hx).2
    have h₁:=(kc.mp hy).2
    apply kc.mpr
    exact ⟨wt _,by rw [hf.sub,h₀,h₁,sub_zero];simp [h₀,h₁]⟩
  have hs:A⊆B:=by
    intro a ha
    have h:=qau f ha
    rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
    exact kc.mpr ⟨wt _,h⟩
  refine ⟨B,hb,?_,?_⟩
  · intro b hb
    simp [(kc.mp hb).2]
  simpa using (kk (α:=RR) |>.mpr (km hs))
 | succ k ih=>
  obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩:=
    hf.step (by rw [hr];omega) hu hA hc
  have hs'':finrank RR (space f S)=k:=by omega
  rw [Nat.cast_succ] at hk
  obtain ⟨B,hB,hb,hl⟩:=ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
  let m:=⌊δ/‖f v‖⌋₊
  have hm':(m:RR)*‖f v‖<=δ:=(kS hp).mp (Nat.floor_le (by positivity))
  obtain ⟨he',hx⟩:=hf.qgL hn hk hd.le hm' hb
  refine ⟨extend B v m,.step v m hB he',?_,?_⟩
  · intro z hz
    rw [Nat.cast_succ]
    refine ⟨?_,(hx _ hz).1⟩
    have hh:space f S ⊔ RR ∙f v<=space f A:=
      sup_le (qcu f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (qau f hv))
    exact hh (hx z hz).2
  rw [hr] at hm
  apply hm.trans
  rw [he',ul,um,ul,zj,wg]
  apply (ka hl (by positivity:0<=(6*R/‖f v‖)^(k+1))).trans
  have hh:δ/‖f v‖<=2*(m:RR)+1:=by
    have hi:δ/‖f v‖ < m+1:=Nat.lt_floor_add_one _
    linarith [ke (α:=RR) m]
  linarith [kb (qjh hp hR hd hh k) (ke #B)]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:FF G} {l:ℕ}
def qmm (A:FF G) (l:ℕ):Prop:=
 (kd G:RR)<=Real.exp ((l:RR)/8)*#A
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:FF G} {l:ℕ}
open scoped ComplexConjugate
lemma qmm.bohr (h:qmm A l) (hl:64<=l):
  ∃ S:FF (AddChar G CC),#S<=262144*l^4∧
    ∀ x,(∑ χ∈S,‖χ x-1‖)<=Real.exp (-(l:RR)/4)->x∈4 • A - 4 • A:=Erdos89.Additive.Dense.bohr h hl
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
open Module
def args (S:FF (AddChar G CC)) (x:G):S->RR:=
 fun χ=>Complex.arg (χ.val x)
omit [DecidableEq G] in
lemma qfC (S:FF (AddChar G CC)):Phase (args S):=by
 constructor
 ·funext χ
  simp [args]
 ·intro x
  apply (ko (by norm_num)).mpr
  exact fun χ=>(Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
 ·intro a b h
  funext χ
  have h':=qcH ((up _ χ).trans h)
  simp only [uB,args,Complex.ofReal_add,uN,Complex.exp_add,qbM] at h'
  simp only [uB,args,AddChar.map_add_eq_mul]
  exact h'
 ·intro a b h
  funext χ
  have h':=qcH ((up _ χ).trans h)
  simp only [uA,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,qbM] at h'
  simp only [uA,args,AddChar.map_sub_eq_div]
  exact h'
omit [DecidableEq G] in
lemma qfB (S:FF (AddChar G CC)) (x:G):
  (∑ χ∈S,‖χ x-1‖)<=#S*‖args S x‖:=by
 rw [<-ky,<-ur]
 apply kt
 intro χ hχ
 apply kl _ (up (args S x) (⟨χ,hχ⟩:S))
 have he:=Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
 rw [kQ Complex.I,qbM] at he
 rw [he,kz,abs_mul,uJ (by norm_num:(0:RR) < 2)]
 change _<=|Complex.arg (χ x)|
 exact (ka Real.abs_sin_le_abs (by norm_num:(0:RR)<=2)).trans_eq
  (by rw [abs_div,uJ (by norm_num:(0:RR) < 2)];ring)
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:FF G} {l:ℕ}
open scoped ComplexConjugate
open Module
set_option maxHeartbeats 1800000 in
lemma qfP {d:ℕ} (hd:1<=d) (hl:l<=d) {S:FF (AddChar G CC)}
  (hs:#S<=d) (h:∀ x,(∑ χ∈S,‖χ x-1‖)<=Real.exp (-(l:RR)/4)->x∈A):
  ∃ r ≤ d,∃ B⊆A,Boxed r B∧
    (kd G:RR)<=Real.exp (32*(d:RR)^2)*#B:=by
 let f:=args S
 let δ:=Real.exp (-(3*(d:RR)))
 let X:=qcs f 1
 let r:=finrank RR (space f X)
 have hf:Phase f:=qfC S
 have hfr:finrank RR (S->RR)=#S:=by rw [finrank_pi,uS]
 have hr:r<=#S:=(Submodule.finrank_le (space f X)).trans_eq hfr
 have hc:=costs (by exact_mod_cast hd:(1:RR)<=d) (by exact_mod_cast hl:(l:RR)<=d)
 have hp:0<δ:=Real.exp_pos _
 have hδ:(r:RR)*δ<=1:=(kb
  (kk.mpr (hr.trans hs)) hp.le).trans hc.2
 have hX:∀ a b,a∈X->b∈X->‖f a-f b‖ < 1->a-b∈X:=by
  intro a b _ _ hab
  exact kc.mpr ⟨wt _,(hf.sub _ _ hab.le).symm ▸ hab.le⟩
 obtain ⟨B,hb,hB,he⟩:=hf.qfO hp zero_lt_one uC
  (fun _ hx=>(kc.mp hx).2) hX r rfl hδ
 refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
 ·intro b hbb
  apply h
  apply (qfB S b).trans
  apply kl _ hc.1
  rw [sq,ks]
  exact kP (kk.mpr hs) ((hB b hbb).2.trans
    (kb (kk.mpr (hr.trans hs)) hp.le))
    (kh _) (ke _)
 have h₀:=hf.first
 rw [hfr] at h₀
 apply h₀.trans
 apply (ka he (by positivity:0<=(24:RR)^#S)).trans
 rw [<-ks]
 exact kb (volume_cost hd hr hs) (ke _)
lemma qmm.qbe (h:qmm A l) (hl:64<=l):
  ∃ r ≤ 262144*l^4,∃ B⊆4 • A - 4 • A,Boxed r B∧
    (kd G:RR)<=Real.exp (32*(262144*(l:RR)^4)^2)*#B:=by
 obtain ⟨S,hs,he⟩:=h.bohr hl
 have hd:l<=262144*l^4:=
  (Nat.le_self_pow (by decide:(4:ℕ)≠0) l).trans (zi _ (by decide))
 have hp:1<=262144*l^4:=by omega
 simpa only [ul,wg,Nat.cast_pow] using qfP hp hd hs he
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {M:ℕ}
def qI (G:Type*) [AddCommGroup G]:Prop:=
 ∀ x:G,x≠0->∃ f:G→+RR,f x=3
omit [DecidableEq G] in
lemma qI.avoid (hg:qI G) (D:FF G)
  (hm:3*(#D+1)<=M):
  ∃ u:G→+RR,∀ x∈D,x≠0->∀ a:ℤ,1 < |u x-M*(a:RR)|:=by
 choose! F hF using hg
 let U:=fun w:D->Fin (#D+1)=>fun x=> ∑ i:D,((w i).val:RR)*F i x
 let P:=fun i:D=>fun w=>(i:G)≠0∧∃ a:ℤ,|U w i-M*(a:RR)|<=1
 have h:∀ i v w,P i v->P i w->(∀ j,j≠i->v j=w j)->v i=w i:=by
  intro i v w hv hw he
  obtain ⟨hn,a,ha⟩:=hv
  obtain ⟨_,b,hb⟩:=hw
  unfold U at ha hb
  rw [<-sum_erase_add _ _ (wt i),hF _ hn] at ha hb
  have hs:(∑ j∈univ.erase i,((v j).val:RR)*F j i)=
      ∑ j∈univ.erase i,((w j).val:RR)*F j i:=
    kF rfl fun j hj=>by rw [he j (mem_erase.mp hj).1]
  rw [hs] at ha
  exact qfG hm ha hb
 obtain ⟨w,hw⟩:=qfF (by simp:kd D<#D+1) P h
 have hadd:∀ a b,U w (a+b)=U w a+U w b:=by
  intro a b
  simp only [U,wC,mul_add,ux]
 refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
 intro x hx hn a
 exact wD fun h=>hw ⟨x,hx⟩ ⟨hn,a,h⟩
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A:FF G} {M:ℕ}
def bucket (x:RR):Fin 64:=
 ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
  (by have:=Int.fract_lt_one x;push_cast;linarith)⟩
lemma qfQ {x:RR} {i:Fin 64} (hi:bucket x=i):
  |64*(x-⌊x⌋)-i.val|<=1:=by
 subst i
 change |64*Int.fract x-(⌊64*Int.fract x⌋₊:RR)|<=1
 have ht:0<=64*Int.fract x:=by positivity
 rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
 linarith [Nat.lt_floor_add_one (64*Int.fract x)]
lemma qjH (A:FF G) (u:G→+RR) (M:ℕ):
  ∃ C:FF (G×ZMod M),C.image Prod.fst⊆A∧
    #A<=(C.image Prod.fst).card*64∧
    ∃ y:RR,∀ z∈C,∃ k:ℤ,(k:ZMod M)=z.2∧
      |64*(u z.1-k)-y|<=1:=by
 classical
 obtain ⟨i,hi⟩:=qdJ A (fun x=>bucket (u x))
 let B:=A.filter (fun x=>bucket (u x)=i)
 let C:=B.image (fun x=>(x,(⌊u x⌋:ZMod M)))
 have he:C.image Prod.fst=B:=by simp [C,image_image,Function.comp_def]
 refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
 ·exact ki _ _
 ·rw [he]
  simpa [B] using hi
 intro z hz
 obtain ⟨x,hx,rfl⟩:=kg.mp hz
 exact ⟨⌊u x⌋,rfl,qfQ (kc.mp hx).2⟩
lemma qI.qjI (hg:qI G) (A:FF G)
  (hm:3*((12 • (A-A)).card+1)<=M):
  ∃ C:FF (G×ZMod M),C.image Prod.fst⊆A∧
    #A<=(C.image Prod.fst).card*64∧
    ∀ z∈12 • (C-C),z.1=0<->z.2=0:=by
 obtain ⟨u,hu⟩:=hg.avoid _ hm
 obtain ⟨C,hc,hs,y,hy⟩:=qjH A u M
 refine ⟨C,hc,hs,?_⟩
 intro z hz
 have hz₁:z.1∈12 • (A-A):=by
  have h₁:=kf (AddMonoidHom.fst G (ZMod M)) hz
  rw [image_nsmul,qbT] at h₁
  exact zX (sub_subset_sub hc hc) h₁
 rw [qak] at hz
 obtain ⟨k,hk,he⟩:=qjJ hy z hz
 constructor
 ·intro e
  rw [e,map_zero,zero_sub,abs_neg] at he
  have hh:|k| < (1:ℤ):=by exact_mod_cast he
  have hk':k=0:=by have:=abs_lt.mp hh;omega
  rw [<-hk,hk',Int.cast_zero]
 intro e
 rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
 obtain ⟨a,rfl⟩:=hk
 push_cast at he
 by_contra hn
 exact he.asymm (hu _ hz₁ hn a)
end qa.qd
namespace qa.qd
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H] {A:FF G} {M n:ℕ}
structure ju (f:G->H) (A:FF G):Prop where
 zero:f 0=0
 inj:Set.InjOn f A
 add:∀ a∈A,∀ b∈A,a+b∈A->f (a+b)=f a+f b
lemma ju.mono {f:G->H} {B:FF G} (h:ju f A)
  (hb:B⊆A):ju f B:=
 ⟨h.zero,h.inj.mono (show (B:Set G)⊆A from hb),
  fun a ha b hb' hab=>h.add a (hb ha) b (hb hb') (hb hab)⟩
lemma qhe {R:FF (G×H)} (h₀:0∈R)
  (h:∀ a∈R,∀ b∈R,∀ c∈R,a.1+b.1=c.1<->a.2+b.2=c.2):
  ∃ f:H->G,ju f (R.image Prod.snd)∧(R.image Prod.snd).image f⊆R.image Prod.fst:=by
 have hs:∀ y∈R.image Prod.snd,∃ x,(x,y)∈R:=by
  intro y hy
  obtain ⟨⟨x,z⟩,hx,rfl⟩:=kg.mp hy
  exact ⟨x,hx⟩
 choose! f hf using hs
 have hz:(0:H)∈R.image Prod.snd:=kf _ h₀
 refine ⟨f,⟨?_,?_,?_⟩,?_⟩
 ·have he:f 0+0=0:=(h _ (hf _ hz) _ h₀ _ h₀).mpr (wV _)
  simpa using he
 ·intro x hx y hy e
  have he:x+0=y:=(h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((wV _).trans e)
  simpa using he
 ·intro a ha b hb hab
  exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
 intro z hz
 obtain ⟨x,hx,rfl⟩:=kg.mp hz
 exact kf _ (hf _ hx)
set_option maxHeartbeats 1800000 in
lemma qI.model (hg:qI G) (ha:A.Nonempty)
  (hm:3*((12 • (A-A)).card+1)<=M):
  ∃ B:FF (ZMod M),#A<=#B*64∧
    ∃ f:ZMod M->G,ju f (4 • B - 4 • B)∧
      (4 • B - 4 • B).image f⊆4 • A - 4 • A:=by
 obtain ⟨C,hc,hs,hk⟩:=hg.qjI A hm
 have hn:C.Nonempty:=by
  apply nonempty_iff_ne_empty.mpr
  intro e
  rw [e] at hs
  simp at hs
  exact ha.ne_empty hs
 let R:=4 • (C-C)
 have hz:(0:G×ZMod M)∈R:=by simpa [R] using nsmul_mem_nsmul (n:=4) (qfl hn)
 have hr:∀ a∈R,∀ b∈R,∀ c∈R,a.1+b.1=c.1<->a.2+b.2=c.2:=by
  intro a ha b hb c hc
  simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
    hk _ (qgv ha hb hc)
 obtain ⟨f,hf,he⟩:=qhe hz hr
 let B:=C.image Prod.snd
 have hb:R.image Prod.snd=4 • B - 4 • B:=by
  change R.image (AddMonoidHom.snd G (ZMod M))=_
  unfold R
  rw [image_nsmul,qbT,qak]
  rfl
 have ha':R.image Prod.fst⊆4 • A - 4 • A:=by
  change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M))⊆_
  rw [image_nsmul,qbT,qak]
  exact sub_subset_sub (zX hc) (zX hc)
 rw [hb] at hf he
 refine ⟨B,?_,f,hf,he.trans ha'⟩
 have hinj:Set.InjOn Prod.snd (C:Set (G×ZMod M)):=by
  intro x hx y hy e
  have hv:x-y∈12 • (C-C):=by
    apply nsmul_subset_nsmul_right (qfl hn) (show 1<=12 by decide)
    rw [one_smul]
    exact wS hx hy
  have hv':=(hk _ hv).mpr (sub_eq_zero.mpr e)
  exact Prod.ext (sub_eq_zero.mp hv') e
 exact hs.trans (zt _ (kD.trans_eq (card_image_iff.mpr hinj).symm))
end qa.qd
namespace qa.qd
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H] {A:FF G} {m n:ℕ}
variable {f:G->H} {v:G}
lemma qaz (A:FF G) (v:G) (m:ℕ):A⊆extend A v m:=
 fun b hb=>ja.mpr ⟨0,by simp [interval],b,hb,by simp⟩
lemma ju.nat (h:ju f A) (hn:∀ i:ℕ,i<=n->i • v∈A):
  f (n • v)=n • f v:=by
 induction n with
 | zero=>simp [h.zero]
 | succ n ih=>
  have hv:v∈A:=by simpa using hn 1 (by omega)
  rw [wR,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi=>hn _ (by omega)),wR]
  simpa [<-wR] using hn (n+1) uC
lemma ju.int (h:ju f A) {i:ℤ} (hi:i∈interval m)
  (hv:∀ j∈interval m,j • v∈A):f (i • v)=i • f v:=by
 obtain ⟨n,rfl|rfl⟩:=Int.eq_nat_or_neg i
 ·rw [we,we]
  apply h.nat
  intro j hj
  rw [<-we]
  apply hv
  simp only [interval,mem_Icc] at hi ⊢
  omega
 have hz:(0:G)∈A:=by simpa using hv 0 (by simp [interval])
 have hi':∀ j:ℕ,j<=n->j • v∈A:=by
  intro j hj
  rw [<-we]
  apply hv
  simp only [interval,mem_Icc] at hi ⊢
  omega
 have hm:=hv _ hi
 rw [neg_smul,we] at hm
 rw [neg_smul,neg_smul,we,we,<-h.nat hi']
 apply eq_neg_of_add_eq_zero_left
 rw [<-h.add _ hm _ (hi' _ uC) (by simpa),neg_add_cancel,h.zero]
lemma ju.qdp (h:ju f (extend A v m)) (ha:0∈A):
  (extend A v m).image f=extend (A.image f) (f v) m:=by
 have hv:∀ j∈interval m,j • v∈extend A v m:=
  fun j hj=>ja.mpr ⟨j,hj,0,ha,wV _⟩
 have he (i) (hi:i∈interval m) (a) (hx:a∈A):
    f (i • v+a)=i • f v+f a:=by
  rw [h.add _ (hv _ hi) _ (qaz _ _ _ hx)
    (ja.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
 ext x
 constructor
 ·intro hx
  obtain ⟨z,hz,rfl⟩:=kg.mp hx
  obtain ⟨i,hi,a,ha,rfl⟩:=ja.mp hz
  exact ja.mpr ⟨i,hi,f a,kf _ ha,(he i hi a ha).symm⟩
 intro hx
 obtain ⟨i,hi,b,hb,rfl⟩:=ja.mp hx
 obtain ⟨a,ha,rfl⟩:=kg.mp hb
 exact kg.mpr ⟨_,ja.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩
lemma Boxed.qkW (hb:Boxed n A) (hf:ju f A):
  Boxed n (A.image f):=by
 induction hb with
 | @base B hz h=>
  refine .base (by simpa [hf.zero] using kf f hz) ?_
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩:=kg.mp ha
  obtain ⟨y,hy,rfl⟩:=kg.mp hb
  refine kg.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
  rw [<-hf.add _ (h x hx y hy) _ hy (by simpa),wo]
 | @step k B v m h he ih=>
  have hm:=hf.mono (qaz _ _ _)
  rw [hf.qdp h.jy]
  refine .step _ _ (ih hm) ?_
  rw [<-hf.qdp h.jy,card_image_iff.mpr hf.inj,card_image_iff.mpr hm.inj,he]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A:FF G} {M m n:ℕ}
open Real
structure Small (A:FF G) (k:ℕ):Prop where
 pos:0<k
 nonempty:A.Nonempty
 diff:((A-A).card:RR)<=exp k*#A
variable {k:ℕ}
lemma Small.qmf (h:Small A k) (m n:ℕ):
  ((m • A-n • A).card:RR)<=exp (((m:RR)+n)*k)*#A:=by
 have ha:(0:RR) < #A:=by exact_mod_cast card_pos.mpr h.nonempty
 have hh:=(NNRat.cast_le (K:=RR)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
 push_cast at hh
 apply hh.trans
 rw [<-um,uf]
 exact kb (ku (by positivity)
  ((kR ha).mpr h.diff) _) ha.le
set_option maxHeartbeats 1800000 in
lemma Small.model (h:Small A k) (hg:qI G):
  ∃ M:ℕ,∃ _:NeZero M,∃ B:FF (ZMod M),qmm B (512*k)∧
    #A<=#B*64∧∃ f:ZMod M->G,ju f (4 • B - 4 • B)∧
      (4 • B - 4 • B).image f⊆4 • A - 4 • A:=by
 let D:=12 • (A-A)
 let M:=3*(#D+1)
 have hM:NeZero M:=⟨by unfold M;omega⟩
 obtain ⟨B,hb,hf⟩:=hg.model h.nonempty (wE M)
 refine ⟨M,hM,B,?_,hb,hf⟩
 have hd:(#D:RR)<=exp (24*k)*#A:=by
  simpa only [D,qak,wg,show (12:RR)+12=24 by norm_num]
    using h.qmf 12 12
 have hh:(1:RR)<=#D:=by
  exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
 have hk:(1:RR)<=k:=by exact_mod_cast h.pos
 have hc:(384:RR)<=exp (40*k):=by
  have he:(41:RR)<=exp (20*k)*2:=by linarith [add_one_le_exp (20*k)]
  rw [show 40*(k:RR)=20*k+20*k by ring,ui]
  nlinarith
 unfold qmm
 rw [ZMod.card]
 calc
  (M:RR)<=6*#D:=by unfold M;push_cast;linarith
  _<=6*(exp (24*k)*(#B*64)):=by
    gcongr
    exact hd.trans (ka (by exact_mod_cast hb) (kn _).le)
  _=384*exp (24*k)*#B:=by ring
  _<=exp (40*k)*exp (24*k)*#B:=by gcongr
  _=exp (((512*k:ℕ):RR)/8)*#B:=by
    rw [<-ui]
    push_cast
    ring_nf
def qz (k:ℕ):ℕ:=262144*(512*k)^4
def loss (k:ℕ):RR:=64*(qz k:RR)^2
lemma qji (k:ℕ):k<=qz k:=by
 unfold qz
 exact (zi _ (by decide:0<512)).trans
  ((Nat.le_self_pow (by decide:(4:ℕ)≠0) _).trans (zi _ (by decide)))
lemma Small.qbe (h:Small A k) (hg:qI G):
  ∃ r ≤ qz k,∃ U⊆4 • A - 4 • A,Boxed r U∧
    (#A:RR)<=exp (loss k)*#U:=by
 obtain ⟨M,i,B,hd,hb,f,hf,he⟩:=h.model hg
 have hp:=h.pos
 obtain ⟨r,hr,T,ht,hT,hc⟩:=hd.qbe (by omega)
 have h₁:=hf.mono ht
 refine ⟨r,hr,T.image f,(wx f ht).trans he,hT.qkW h₁,?_⟩
 rw [card_image_iff.mpr h₁.inj]
 have h₂:(#A:RR)<=(kd (ZMod M):RR)*64:=by
  exact_mod_cast hb.trans (zt _ (wZ B))
 have h₃:(64:RR)<=exp (32*(qz k:RR)^2):=by
  have ht:(1:RR)<=qz k:=by exact_mod_cast hp.trans_le (qji k)
  rw [show 32*(qz k:RR)^2=16*(qz k:RR)^2+16*(qz k:RR)^2 by ring,
    ui]
  have hu:=add_one_le_exp (16*(qz k:RR)^2)
  have:8<=exp (16*(qz k:RR)^2):=by nlinarith
  nlinarith
 apply h₂.trans
 apply (kP hc h₃ (by norm_num) (by positivity)).trans
 rw [mul_right_comm,<-ui]
 unfold loss qz
 push_cast
 ring_nf
 exact uC
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A:FF G} {m:ℕ}
open Real
variable {k:ℕ}
omit [DecidableEq G] in
lemma qI.qix (h:∀ x:G,x≠0->∃ f:G→+RR,f x≠0):
  qI G:=by
 intro x hx
 obtain ⟨f,hf⟩:=h x hx
 refine ⟨(3/f x) • f,?_⟩
 rw [AddMonoidHom.smul_apply,uw,uH _ hf]
lemma qdf (ι:Type*):qI (ι->ℤ):=by
 apply qI.qix
 intro x hx
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hx
 refine ⟨AddMonoidHom.mk' (fun a=>(a i:RR)) (by simp),?_⟩
 simpa using hi
lemma qI.singleton (hg:qI G) (hz:0∈A)
  (hs:∀ a∈A,∀ b∈A,a-b∈A):A={0}:=by
 apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
 intro x hx
 apply mem_singleton.mpr
 by_contra he
 obtain ⟨f,hf⟩:=hg _ he
 obtain ⟨y,hy,hm⟩:=exists_max_image A f ⟨0,hz⟩
 have hl:=hm _ (hs _ hy _ (hs _ hz _ hx))
 rw [uK,uK,map_zero,hf] at hl
 linarith
lemma Boxed.long (hg:qI G) (hb:Boxed k A)
  (h:(2*m+1)^k<#A):
  ∃ v:G,v≠0∧∀ i:ℕ,i<=m->i • v∈A:=by
 induction hb with
 | base hz hs=>simp [hg.singleton hz hs] at h
 | @step r B v j hB he ih=>
  rw [zr,he,kQ (2*j+1)] at h
  by_cases ht:(2*m+1)^r<#B
  · obtain ⟨w,hw,hh⟩:=ih ht
    exact ⟨w,hw,fun i hi=>qaz _ _ _ (hh i hi)⟩
  have hj:m<j:=by
    by_contra! hh
    exact h.not_ge (Nat.mul_le_mul (wY ht) (by omega))
  have hv:v≠0:=by
    rintro rfl
    have ht':extend B 0 j⊆B:=by
      intro x hx
      obtain ⟨i,hi,b,hb,rfl⟩:=ja.mp hx
      simpa
    have hh:=km ht'
    rw [he] at hh
    have h₁:1<2*j+1:=by omega
    have h₂:=Nat.mul_lt_mul_of_pos_right h₁ (card_pos.mpr ⟨0,hB.jy⟩)
    omega
  refine ⟨v,hv,fun i hi=>ja.mpr ⟨i,?_,0,hB.jy,by simp⟩⟩
  simp only [interval,mem_Icc]
  omega
lemma Small.long (hg:qI G) (h:Small A k)
  (hm:exp (loss k)*(2*(m:RR)+1)^(qz k) < #A):
  ∃ v:G,v≠0∧∀ i:ℕ,i<=m->i • v∈4 • A - 4 • A:=by
 obtain ⟨r,hr,U,hu,hU,hc⟩:=h.qbe hg
 have ht:=wp hm hc
 have ht':(2*m+1)^r<#U:=by
  refine wq (Nat.pow_le_pow_right (by omega:0<2*m+1) hr) ?_
  exact_mod_cast lt_of_mul_lt_mul_left ht (kn _).le
 obtain ⟨v,hv,hi⟩:=hU.long hg ht'
 exact ⟨v,hv,fun i hi'=>hu (hi i hi')⟩
lemma Small.cover (hg:qI G) (h:Small A k):
  ∃ r ≤ qz k,∃ U⊆4 • A - 4 • A,Boxed r U∧
    (#A:RR)<=exp (loss k)*#U∧
    ∃ F⊆A,(#F:RR)<=exp (9*k+loss k)∧A⊆F+(U-U):=by
 obtain ⟨r,hr,U,hu,hU,hc⟩:=h.qbe hg
 refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.jy⟩ ?_⟩
 have hs:A+U⊆5 • A - 4 • A:=by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
  obtain ⟨c,hc',d,hd,rfl⟩:=mem_sub.mp (hu hb)
  rw [<-add_sub_assoc]
  apply wS _ hd
  rw [show 5=4+1 by decide,wR,wW]
  exact add_mem_add ha hc'
 have hv:((5 • A - 4 • A).card:RR)<=exp (9*k)*#A:=by
  simpa only [wg,show (5:RR)+4=9 by norm_num] using h.qmf 5 4
 rw [ui,ks]
 exact ((kk.mpr (km hs)).trans hv).trans (ka hc (kn _).le)
end qa.qd
end
section
open Finset
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ H:RR}
open scoped Pointwise
variable {R T s v:RR}
structure qW (P:FF CC) (z:CC->CC) (ρ R T s:RR) (E:FF CC):Prop where
 pos:0<s
 sub:E⊆P
 loss:((P\E).card:RR)*#P<=12*R
 qmk:((E.image (qme z s)).card:RR)*ρ<=2048*T^8
 qml:1<=8*((E.image (qme z s)).card:RR)*ρ
 diff:let X:=E.image (qme z s);
       ((X-X).card:RR)<=64*T^80*#X
 size:∀ x∈E,((E.image (qme z s)).card:RR)*freq E (qme z s) (qme z s x)<=
  T^16*#P
set_option maxHeartbeats 1800000 in
lemma vk.extract (h:vk P z H T R) (hi:Set.InjOn z (P:Set CC))
  (hn:0<#P) (hr:0<ρ) (hr':ρ<=1) (hv:1<ρ*#P)
  (ht:1<=T) (hd:2048000*T^9<=H^2*ρ) (he:100*R<=(#P:RR)^2):
  ∃ s E,qW P z ρ R T s E:=by
 obtain ⟨s,hs,ha,hb⟩:=median hi hn hr hr' hv
 let v:=ρ*#P/2048
 let U:=high P z s (v/T^8)
 let d:=vE U z s
 let E:=d.retain P T
 have hp:(0:RR) < #P:=by exact_mod_cast hn
 have ht':0<T:=by linarith
 have hu:U⊆P:=qdw
 have hcut:((P\U).card:RR)*#P<=4*R:=by
  apply h.cut ht _ ha
  have h₁:T^5<=T^9:=uT ht (by decide)
  linarith [kb hd hp.le,ka h₁ hp.le,
    kG hp.le (kN ht'.le 9)]
 have hr₀:0<=R:=(ke _).trans (h.unequal s)
 have hul:=qct hu hp hcut (by linarith)
 have h₁:#P<=2*#U:=by omega
 have h₂:(d.rows.card:RR)*ρ<=2048*T^8:=by
  have hc:(d.rows.card:RR)*(ρ*#P/2048/T^8)<=#P:=qhl
  rw [<-uP,kR (by positivity)] at hc
  apply kC _ hp
  linarith
 have h₃:625*(d.rows.card:RR)*T<=H^2:=by
  apply kC _ hr
  linarith [kb h₂ ht'.le,kN ht'.le 9]
 have h₄:=h.poor s _ hu h₃
 have h₅:((U\E).card:RR)*#U<=4*R:=by
  apply kl _ (ka h₄ (by norm_num:(0:RR)<=4))
  exact_mod_cast d.qeA P T
 have h₆:E⊆U:=d.jJ P T
 have h₇:E⊆P:=h₆.trans hu
 have h₈:((P\E).card:RR)*#P<=12*R:=by
  have h₉:((P\E).card:RR)=((P\U).card:RR)+(U\E).card:=by
    linarith [qas hu,qas h₆,qas h₇]
  rw [h₉,uN]
  have h₁':(#P:RR)<=2*#U:=by exact_mod_cast h₁
  linarith [ka h₁' (ke (U\E).card)]
 have h₉:=qct h₇ hp h₈ (by linarith)
 refine ⟨s,E,hs,h₇,h₈,?_,?_,qmg.qeO (d:=d) hu h₁ hn (show #P<=4*#E by omega),?_⟩
 ·exact kl (kb (kk.mpr
    (km (wx (qme z s) h₆))) hr.le) h₂
 ·let D:=low P z s (2*ρ*#P)
  have hc:(#P:RR)<=4*(D∩E).card:=by
    have hu':D∪E⊆P:=union_subset qhZ h₇
    have ht₁:=card_inter_add_card_union D E
    have ht₂:=km hu'
    have ht₃:#P<=2*#D:=by
      have ht₄:(#P:RR)<=2*#D:=by unfold D;linarith
      exact_mod_cast ht₄
    exact_mod_cast (show #P<=4*(D∩E).card by omega)
  apply kC _ hp
  linarith [qhX (z:=z) (s:=s) (v:=2*ρ*#P) (by positivity) h₇]
 intro x hx
 have hh:=qmg.qbg (d:=d) hu hx
 have hh':=d.qco P T _ (kf d.X hx)
 change d.width P T*((E.filter fun y=>d.X y=d.X x).card:RR)<=_
 unfold E
 rw [hh']
 exact hh
end qa.Scale
namespace qa.Scale
open qb Real
variable {z:CC->CC}
abbrev Label:=Bool->ℤ
lemma qbV {s:RR} (hs:0<=s) (z:CC->CC) (x y:CC) (i:Bool):
  |((qme z s x i-qme z s y i:ℤ):RR)|<=s*dist (z x) (z y)+1:=by
 rw [<-vH hs]
 exact Axes.plane.gap _ _ i
lemma qhA {s:RR} (hs:0<=s) (z:CC->CC) (x y:CC)
  {D:RR} (hd:0<=D)
  (h:∀ i,|((qme z s x i-qme z s y i:ℤ):RR)|<=D):
  s*dist (z x) (z y)<=2*(D+1):=by
 rw [<-vH hs]
 apply Axes.plane.norm _ _ (by linarith)
 intro i
 rw [uK]
 let a:=Axes.plane.coord i (scaleBy s z x)
 let b:=Axes.plane.coord i (scaleBy s z y)
 have h':|((⌊a⌋-⌊b⌋:ℤ):RR)|<=D:=h i
 rw [wu,kO] at h'
 change |a-b|<=_
 rw [kO]
 constructor <;> linarith [uu a,kA a,
  uu b,kA b]
lemma qds {s:RR} {m:ℕ} {U:FF CC} (hs:0<=s)
  (h:∀ x∈U,∀ y∈U,s*dist (z x) (z y)+1<=m):
  ((U.image (qme z s)).card:RR)<=qB Bool m:=by
 apply jz
 intro a ha b hb i
 obtain ⟨x,hx,rfl⟩:=kg.mp ha
 obtain ⟨y,hy,rfl⟩:=kg.mp hb
 exact (qbV hs _ _ _ _).trans (h x hx y hy)
lemma fewer {s t:RR} {U:FF CC} (z:CC->CC) (ht:0<=t) (ht':t<=s):
  ((U.image (qme z t)).card:RR)<=(U.image (qme z s)).card*(49:RR):=by
 obtain ⟨A,ha,hc,hi⟩:=vq U (qme z t)
 rw [<-hc]
 apply fibers (f:=qme z s) (fun x hx=>kf _ (ha hx))
 intro i _
 let R:=A.filter fun x=>qme z s x=i
 have he:=card_image_iff.mpr (hi.mono (show (R:Set CC)⊆A from ki _ _))
 rw [<-he]
 apply kl _ (show qB Bool 3<=49 by norm_num [qB])
 apply qds ht
 intro x hx y hy
 have h₁:=(kc.mp hx).2.trans (kc.mp hy).2.symm
 have h₂:=Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) h₁
 rw [vH (ht.trans ht')] at h₂
 push_cast
 linarith [kb ht' (dist_nonneg (x:=z x) (y:=z y))]
end qa.Scale
namespace qa.Scale
open qb Real
open scoped Pointwise
def widthAt (v:Label) (j:Bool):RR:=|(v j:RR)|
def maxWidth (v:Label):RR:=max (widthAt v false) (widthAt v true)
lemma qfi (v:Label) (i:Bool):widthAt v i<=maxWidth v:=by
 cases i
 ·exact le_max_left _ _
 exact le_max_right _ _
lemma qlk (v:Label):∃ i,widthAt v i=maxWidth v:=by
 rcases le_total (widthAt v false) (widthAt v true) with h|h
 ·exact ⟨true,(max_eq_right h).symm⟩
 exact ⟨false,(max_eq_left h).symm⟩
lemma qdR {v:Label} (hv:v≠0):1<=maxWidth v:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hv
 apply kl _ (qfi v i)
 change v i≠0 at hi
 unfold widthAt
 exact_mod_cast (show (1:ℤ)<=|v i| from Int.one_le_abs hi)
variable {M n:ℕ} {v:Label}
def stride (M n:ℕ):=⌈(M:RR)/n⌉₊
def step (M n:ℕ) (v:Label) (i:ℕ):=(i*stride M n) • v
lemma qcv (hn:1<=n) (hm:n<=M):
  (M:RR)<=n*(stride M n:RR)∧n*(stride M n:RR)<=2*M:=by
 have hp:(0:RR) < n:=by exact_mod_cast hn
 have ht:(n:RR)<=M:=by exact_mod_cast hm
 refine ⟨(div_le_iff₀' hp).mp (wf _),?_⟩
 have hs:(stride M n:RR) < (M:RR)/n+1:=za (by positivity)
 have he:=(lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add.mpr hs):
  (stride M n:RR)-1<(M:RR)/n)
 linarith
lemma qkw (hn:1<=n) (hm:n<=M) {i:ℕ} (hi:i∈range n):
  i*stride M n<=2*M:=by
 have h:=(qcv hn hm).2
 exact (zt _ (mem_range.mp hi).le).trans (by exact_mod_cast h)
lemma qeS (v:Label) (i j:ℕ) (t:Bool):
  |(((step M n v i) t-(step M n v j) t:ℤ):RR)|=
    |((i:RR)-j)| *(stride M n:RR)*widthAt v t:=by
 simp only [step,un,ky,wu,Int.cast_mul,Int.cast_natCast,
  ul,widthAt]
 rw [<-sub_mul,<-sub_mul,abs_mul,abs_mul,abs_of_nonneg (ke (α:=RR) (stride M n))]
lemma qku (hn:1<=n) (hm:n<=M) {i j:ℕ}
  (hi:i∈range n) (hj:j∈range n) (t:Bool):
  |(((step M n v i) t-(step M n v j) t:ℤ):RR)|<=2*M*maxWidth v:=by
 rw [qeS]
 have he:|(i:RR)-j|<=n:=by
  rw [kO]
  constructor <;> linarith [ke (α:=RR) i,ke (α:=RR) j,
    kk (α:=RR) |>.mpr (mem_range.mp hi).le,kk (α:=RR) |>.mpr (mem_range.mp hj).le]
 apply kP _ (qfi _ _) (kM _) (by positivity)
 exact (kb he (ke _)).trans (qcv hn hm).2
lemma qkv (hn:1<=n) (hm:n<=M) (hv:v≠0) {i j:ℕ} (he:i≠j):
  ∃ t,(M:RR)*maxWidth v<=n*|(((step M n v i) t-(step M n v j) t:ℤ):RR)|:=by
 obtain ⟨t,ht⟩:=qlk v
 have hp:1<=|(i:RR)-j|:=by
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (i:ℤ)≠j by exact_mod_cast he))
 have h₁:=qdR hv
 refine ⟨t,?_⟩
 rw [qeS,ht,<-ks,<-ks]
 apply kb _ (by linarith)
 exact (qcv hn hm).1.trans
  (kb (uY (by positivity) hp) (by positivity))
end qa.Scale
namespace qa.Scale
open qb Real
variable {z:CC->CC}
open scoped Pointwise
variable {M n:ℕ} {v:Label} {s:RR} {A Y:FF CC} {B:FF Label}
def spanLen (M:ℕ) (v:Label):RR:=M*maxWidth v
def parent (z:CC->CC) (s:RR) (M:ℕ) (v:Label):=
 qme z (s/spanLen M v)
def qaE (B:FF Label) (D:RR) (n:ℕ):=
 ∀ b∈B,∀ c∈B,∀ t,(n:RR)*|((b t-c t:ℤ):RR)|<=D/2
lemma qbi (hv:v≠0) (M:ℕ):(M:RR)<=spanLen M v:=
 uY (ke _) (qdR hv)
lemma narrow (hs:0<s) (hv:v≠0) (hm:4*n<=M)
  (h:∀ x∈Y,∀ y∈Y,(n:RR)*s*dist (z x) (z y)<=spanLen M v/4):
  qaE (Y.image (qme z s)) (spanLen M v) n:=by
 intro a ha b hb t
 obtain ⟨x,hx,rfl⟩:=kg.mp ha
 obtain ⟨y,hy,rfl⟩:=kg.mp hb
 apply (ka (qbV hs.le z x y t) (ke n)).trans
 have h₁:4*(n:RR)<=M:=by exact_mod_cast hm
 linarith [qbi hv M,h x hx y hy]
abbrev qag:=CC ×ℕ×Label
def place (z:CC->CC) (s:RR) (M n:ℕ) (v:Label) (p:qag):Label:=
 qme z s p.1+step M n v p.2.1+p.2.2
set_option maxHeartbeats 1800000 in
lemma qiM {p q:qag} (hn:1<=n) (hm:n<=M)
  (hv:v≠0) (hs:0<s)
  (hb:qaE B (spanLen M v) n)
  (hp:p∈A×ˢ range n×ˢ B) (hq:q∈A×ˢ range n×ˢ B)
  (he:place z s M n v p=place z s M n v q) (t:Bool):
  |(((parent z s M v p.1 t-parent z s M v q.1 t):ℤ):RR)|<=9:=by
 have h₀:=qbi hv M
 have h₁:1<=spanLen M v:=(show 1<=(M:RR) by exact_mod_cast hn.trans hm).trans h₀
 have hd:0<spanLen M v:=by linarith
 have hh (i):|((qme z s p.1 i-qme z s q.1 i:ℤ):RR)|<=3*spanLen M v:=by
  obtain ⟨hi,ha⟩:=kq.mp (kq.mp hp).2
  obtain ⟨hj,hc⟩:=kq.mp (kq.mp hq).2
  have hl:=qku (v:=v) hn hm hi hj i
  rw [ks] at hl
  have hl':|(((step M n v p.2.1) i-(step M n v q.2.1) i:ℤ):RR)|<=2*spanLen M v:=hl
  have hr:=hb _ ha _ hc i
  have hr':|((p.2.2 i-q.2.2 i:ℤ):RR)|<=spanLen M v/2:=
    (ug (kM _) (show 1<=(n:RR) by exact_mod_cast hn)).trans hr
  have ht:=congrArg (fun l:Label=>(l i:RR)) he
  simp only [place,uB,Int.cast_add] at ht
  rw [wu,kO] at hl' hr' ⊢
  constructor <;> linarith
 have h₂:=qhA hs.le z _ _ (by positivity) hh
 apply (qbV (div_pos hs hd).le z p.1 q.1 t).trans
 rw [wH]
 have h₃:=(kR hd).mpr
  (show s*dist (z p.1) (z q.1)<=8*spanLen M v by linarith)
 linarith
lemma qiL (hn:1<=n) (hm:n<=M) (hv:v≠0)
  (hb:qaE B (spanLen M v) n) (ha:Set.InjOn (parent z s M v) (A:Set CC))
  (l:Label):
  Set.InjOn (fun p:qag=>parent z s M v p.1)
    (↑((A×ˢ range n×ˢ B).filter fun p=>place z s M n v p=l):Set qag):=by
 rintro ⟨x,i,a⟩ hp ⟨y,j,b⟩ hq he
 obtain ⟨hp',hp''⟩:=kc.mp hp
 obtain ⟨hq',hq''⟩:=kc.mp hq
 have hxy:x=y:=ha (kq.mp hp').1 (kq.mp hq').1 he
 subst y
 have hh:=hp''.trans hq''.symm
 simp only [place,add_assoc,add_right_inj] at hh
 have hij:i=j:=by
  by_contra hne
  obtain ⟨t,ht⟩:=qkv hn hm hv hne
  have h₁:=hb _ (kq.mp (kq.mp hp').2).2
    _ (kq.mp (kq.mp hq').2).2 t
  have h₂:step M n v i t-step M n v j t=b t-a t:=by
    have h₃:=congrFun hh t
    simp only [uB] at h₃
    omega
  rw [h₂,wu,abs_sub_comm,<-wu] at ht
  have h₄:1<=(M:RR):=by exact_mod_cast hn.trans hm
  change (n:RR)*|((a t-b t:ℤ):RR)|<=spanLen M v/2 at h₁
  change spanLen M v<=_ at ht
  linarith [qbi hv M]
 subst j
 rw [add_left_cancel hh]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
open scoped Pointwise
variable {M n:ℕ} {v:Label} {s:RR} {A Y:FF CC} {B:FF Label}
open qa.qd
lemma qiJ (hn:1<=n) (hm:n<=M) (hv:v≠0) (hs:0<s)
  (hb:qaE B (spanLen M v) n) (ha:Set.InjOn (parent z s M v) (A:Set CC))
  (l:Label):
  (((A×ˢ range n×ˢ B).filter fun p=>place z s M n v p=l).card:RR)<=361:=by
 rw [<-card_image_iff.mpr (qiL hn hm hv hb ha l)]
 apply kl _ (show qB Bool 9<=361 by norm_num [qB])
 apply jz
 intro a hx b hy i
 obtain ⟨p,hp,rfl⟩:=kg.mp hx
 obtain ⟨q,hq,rfl⟩:=kg.mp hy
 rw [wg]
 exact qiM hn hm hv hs hb (kc.mp hp).1 (kc.mp hq).1
  ((kc.mp hp).2.trans (kc.mp hq).2.symm) i
lemma qiK {X:FF Label} {p:qag}
  (hn:1<=n) (hm:n<=M) (ha:A.image (qme z s)⊆X) (hb:B⊆X)
  (h:∀ i:ℕ,i<=2*M->i • v∈4 • X - 4 • X)
  (hp:p∈A×ˢ range n×ˢ B):place z s M n v p∈6 • X - 4 • X:=by
 obtain ⟨hx,hi,hb'⟩:=by simpa only [kq] using hp
 obtain ⟨a,h₁,b,h₂,he⟩:=mem_sub.mp (h _ (qkw hn hm hi))
 have h₃:=ha (kf _ hx)
 unfold place step
 rw [<-he]
 refine mem_sub.mpr ⟨a+qme z s p.1+p.2.2,?_,b,h₂,by abel⟩
 rw [show (6:ℕ)=(4+1)+1 by decide,wR,wR]
 exact add_mem_add (add_mem_add h₁ h₃) (hb hb')
variable {E:FF CC} {k:ℕ} {R T:RR}
def parents (E:FF CC) (z:CC->CC) (s:RR) (M:ℕ) (v:Label):=
 ((E.image (parent z s M v)).card:RR)
lemma qhz (hn:1<=n) (hm:4*n<=M) (hv:v≠0) (hs:0<s)
  (hk:Small (E.image (qme z s)) k)
  (h:∀ i:ℕ,i<=2*M->i • v∈4 • E.image (qme z s) - 4 • E.image (qme z s))
  (hy:Y⊆E) (hl:∀ x∈Y,∀ y∈Y,(n:RR)*s*dist (z x) (z y)<=spanLen M v/4):
  parents E z s M v*(n:RR)*(Y.image (qme z s)).card<=
    361*exp (10*k)*(E.image (qme z s)).card:=by
 obtain ⟨A,ha,hA,hi⟩:=vq E (parent z s M v)
 let X:=E.image (qme z s)
 let D:=6 • X - 4 • X
 let B:=Y.image (qme z s)
 have hm':n<=M:=by omega
 have h₁:∀ p∈A×ˢ range n×ˢ B,place z s M n v p∈D:=fun _ hp=>
  qiK hn hm' (wx _ ha) (wx _ hy) h hp
 have h₂:=fibers h₁ (fun l _=>qiJ hn hm' hv hs (narrow hs hv hm hl) hi l)
 have h₃:(#D:RR)<=exp (10*k)*#X:=by
  simpa only [wg,show (6:RR)+4=10 by norm_num] using hk.qmf 6 4
 rw [ud,ud,card_range,hA] at h₂
 push_cast at h₂
 unfold parents
 change _*_*(#B:RR)<=_*(#X:RR)
 linarith
lemma qW.qgA (he:qW P z ρ R T s E)
  (hn:1<=n) (hm:4*n<=M) (hv:v≠0) (hk:Small (E.image (qme z s)) k)
  (h:∀ i:ℕ,i<=2*M->i • v∈4 • E.image (qme z s) - 4 • E.image (qme z s))
  (hy:Y⊆E) (hl:∀ x∈Y,∀ y∈Y,(n:RR)*s*dist (z x) (z y)<=spanLen M v/4):
  parents E z s M v*(n:RR)*#Y<=361*exp (10*k)*T^16*#P:=by
 let X:=E.image (qme z s)
 let B:=Y.image (qme z s)
 have ht:(#X:RR)*#Y<=#B*(T^16*#P):=by
  have hi:∀ x∈Y,qme z s x∈B:=fun _ hx=>kf _ hx
  rw [<-jh hi,uz,<-ky,<-ur]
  apply kt
  intro b hb
  obtain ⟨x,hx,rfl⟩:=kg.mp hb
  exact kl (ka (kk.mpr
    (km (ua _ hy))) (ke _)) (he.size x (hy hx))
 have h₁:=qhz hn hm hv he.pos hk h hy hl
 have hp:0<=parents E z s M v:=ke _
 have h₂:=ka ht (show 0<=parents E z s M v*n by positivity)
 have h₃:=kb h₁ (show 0<=T^16*#P by positivity)
 apply kC _ (show (0:RR)<#X from kB.mpr (card_pos.mpr hk.nonempty))
 unfold X B at*
 linarith
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
open scoped Pointwise
variable {M n:ℕ} {v:Label} {s:RR} {Y:FF CC}
open qa.qd
variable {E:FF CC} {k:ℕ} {R T D:RR}
def rowCount (E:FF CC) (z:CC->CC):RR:=(E.image (grid z)).card
structure jI (E:FF CC) (z:CC->CC) (M:ℕ) (D:RR) (N:ℕ):Prop where
 nonempty:E.Nonempty
 bound:∀ n:ℕ,1<=n->4*n<=M->∀ Y⊆E,
  (∀ x∈Y,∀ y∈Y,(n:RR)*dist (z x) (z y)<=1/4)->
  rowCount E z*n*#Y<=D*N
set_option maxHeartbeats 1800000 in
lemma qW.spread (he:qW P z ρ R T s E)
  (hr:0<ρ) (hk:64*T^80<=exp k) (hk':0<k) (hm:1<=M)
  (h:8*ρ*exp (qd.loss k)*(4*(M:RR)+1)^(qz k) < 1):
  ∃ t:RR,0<t∧rowCount E (scaleBy t z)*ρ<=100352*T^8∧
    jI E (scaleBy t z) M (361*exp (10*k)*T^16) #P:=by
 let X:=E.image (qme z s)
 have hp:(0:RR) < #X:=by
  by_contra! hu
  have h₁:1<=8*(#X:RR)*ρ:=he.qml
  linarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le]
 have h₁:Small X k:=⟨hk',card_pos.mp (kB.mp hp),
  he.diff.trans (kb hk (ke _))⟩
 have h₂:exp (qd.loss k)*(2*((2*M:ℕ):RR)+1)^qz k<#X:=by
  apply lt_of_mul_lt_mul_left _ (show 0<=8*ρ by positivity)
  have hh:1<=8*(#X:RR)*ρ:=he.qml
  push_cast
  rw [show (2:RR)*(2*M)=4*M by ring]
  linarith
 obtain ⟨v,hv,h₃⟩:=h₁.long (qdf _) h₂
 have hs:=he.pos
 have h₄:1<=spanLen M v:=(show (1:RR)<=M by exact_mod_cast hm).trans (qbi hv M)
 have h₅:0<spanLen M v:=by linarith
 let t:=s/spanLen M v
 have ht:0<t:=by unfold t;positivity
 refine ⟨t,ht,?_,image_nonempty.mp h₁.nonempty,?_⟩
 ·have hf:=fewer (U:=E) z ht.le (div_le_self hs.le h₄)
  have h₆:=kb hf hr.le
  have h₇:=he.qmk
  change ((E.image (qme z (s/spanLen M v))).card:RR)*ρ<=_
  linarith
 intro n hn hn' Y hy hl
 apply he.qgA hn hn' hv h₁ h₃ hy
 intro x hx y hy'
 have h₆:=hl _ hx _ hy'
 rw [uk,vH ht.le] at h₆
 unfold t at h₆
 linarith [kb (show (n:RR)*s*dist (z x) (z y)/spanLen M v<=1/4 by
   convert h₆ using 1;ring) h₅.le,
  uH ((n:RR)*s*dist (z x) (z y)) h₅.ne']
lemma qc.scale (a:qc P) (hs:0<s):
  ∃ b:qc P,b.val=scaleBy s a.val∧b.slope=a.slope:=by
 have hs':(s:CC)≠0:=by exact_mod_cast hs.ne'
 refine ⟨⟨scaleBy s a.val,?_,a.slope,?_⟩,rfl,rfl⟩
 ·exact fun x hx y hy e=>a.inj hx hy (mul_left_cancel₀ hs' e)
 intro g x hx y hy
 simp only [scaleBy,<-wb,a.rel g x hx y hy]
 ring
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
variable {E:FF CC} {a:qc P} {u:CC} {n:ℕ} {g:qb} {p q:qe}
abbrev Tag:=Label×Label
def output (z:CC->CC) (u:CC) (y:CC):=z y/u
def res (z:CC->CC) (u:CC) (p:qe):=output z u p.2-z p.1
def tag (z:CC->CC) (u:CC) (n:ℕ) (p:qe):Tag:=
 (grid (output z u) p.2,Axes.plane.cell ((8*(n:CC))*res z u p))
def Close (a:qc P) (u:CC) (n:ℕ) (g:qb):Prop:=
 32*(n:RR)*‖a.slope g/u - 1‖<=1
lemma qkC (h:tag z u n p=tag z u n q) (he:p.2=q.2):
  (n:RR)*dist (z p.1) (z q.1)<=1/4:=by
 have hi:Axes.plane.cell ((8*(n:CC))*res z u p)=
    Axes.plane.cell ((8*(n:CC))*res z u q):=congrArg Prod.snd h
 have hh:=Axes.plane.near hi
 rw [<-wb,res,res,he,zW,us,us,Complex.norm_natCast,
  zI,<-uk,zo] at hh
 linarith
lemma qcd (he:E⊆P)
  (hp:p∈qi (E×ˢ E) g) (hq:q∈qi (E×ˢ E) g) (a:qc P) (u:CC):
  output a.val u p.2-output a.val u q.2=(a.slope g/u)*(a.val p.1-a.val q.1):=by
 have hs:qi (E×ˢ E) g⊆qi (P×ˢ P) g:=
  ua _ (uo he he)
 rw [output,output,<-sub_div,a.rel _ _ (hs hp) _ (hs hq),wH]
lemma Close.norms (h:Close a u n g) (hn:1<=n):
  1/2<=‖a.slope g/u‖∧‖a.slope g/u‖<=2:=by
 have hp:1<=(n:RR):=by exact_mod_cast hn
 unfold Close at h
 have hs:‖a.slope g/u-1‖<=1/2:=by nlinarith [kh (a.slope g/u-1)]
 have h₁:=kO.mp ((zs (a.slope g/u) 1).trans hs)
 rw [norm_one] at h₁
 constructor <;> linarith
lemma Close.targets (h:Close a u n g) (hn:1<=n) (he:E⊆P)
  (hp:p∈qi (E×ˢ E) g) (hq:q∈qi (E×ˢ E) g)
  (hs:grid a.val p.1=grid a.val q.1):
  ‖output a.val u p.2-output a.val u q.2‖<=4:=by
 have ht:=Axes.plane.near (x:=a.val p.1) (y:=a.val q.1) hs
 rw [qcd he hp hq,us]
 exact (kP (h.norms hn).2 ht (kh _) (by norm_num)).trans (by norm_num)
lemma Close.residual (h:Close a u n g) (hn:1<=n) (he:E⊆P)
  (hp:p∈qi (E×ˢ E) g) (hq:q∈qi (E×ˢ E) g)
  (ht:grid (output a.val u) p.2=grid (output a.val u) q.2):
  ‖(8*(n:CC))*res a.val u p-(8*(n:CC))*res a.val u q‖<=1:=by
 have hs:=Axes.plane.near (x:=output a.val u p.2) (y:=output a.val u q.2) ht
 rw [qcd he hp hq,us] at hs
 have h₁:‖a.val p.1-a.val q.1‖<=4:=by
  nlinarith [(h.norms hn).1,kh (a.val p.1-a.val q.1)]
 have h₂:res a.val u p-res a.val u q=
    (a.slope g/u - 1)*(a.val p.1-a.val q.1):=by
  rw [res,res,wX,qcd he hp hq,sub_mul,uG]
 rw [<-wb,h₂,us,us,us,Complex.norm_natCast,zI]
 unfold Close at h
 linarith [ka h₁
  (show 0<=(n:RR)*‖a.slope g/u - 1‖ by positivity)]
lemma qbc {α:Type*} {A:FF α} {f:α->CC}
  (h:∀ p∈A,∀ q∈A,‖f p-f q‖<=4):
  ((A.image (Axes.plane.cell ∘ f)).card:RR)<=121:=by
 apply kl _ (show qB Bool 5<=121 by norm_num [qB])
 apply jz
 intro x hx y hy i
 obtain ⟨p,hp,rfl⟩:=kg.mp hx
 obtain ⟨q,hq,rfl⟩:=kg.mp hy
 apply (Axes.plane.gap (f p) (f q) i).trans
 push_cast
 linarith [h p hp q hq]
def visible (E:FF CC) (g:qb) (z:CC->CC) (u:CC) (n:ℕ):=
 (qi (E×ˢ E) g).image (tag z u n)
lemma Close.qlh (h:Close a u n g) (hn:1<=n) (he:E⊆P):
  (((visible E g a.val u n).image Prod.fst).card:RR)<=rowCount E a.val*121:=by
 let A:=qi (E×ˢ E) g
 let f:=fun p:qe=>grid a.val p.1
 let b:=fun p:qe=>output a.val u p.2
 let F:=Axes.plane.cell ∘ b
 let R:=E.image (grid a.val)
 have hs:(visible E g a.val u n).image Prod.fst⊆
    R.biUnion (fun i=>(A.filter (fun p=>f p=i)).image F):=by
  intro i hi
  obtain ⟨c,hc,rfl⟩:=kg.mp hi
  obtain ⟨p,hp,rfl⟩:=kg.mp hc
  have hm:f p∈R:=kf _ (kq.mp (qu.mp hp).1).1
  exact mem_biUnion.mpr ⟨_,hm,kf _ (kc.mpr ⟨hp,rfl⟩)⟩
 apply (kk.mpr ((km hs).trans zd)).trans
 unfold rowCount
 rw [uq,<-ky,<-ur]
 apply kt
 intro i _
 apply qbc (f:=b)
 intro p hp q hq
 exact h.targets hn he (kc.mp hp).1 (kc.mp hq).1
  ((kc.mp hp).2.trans (kc.mp hq).2.symm)
lemma Close.qff (h:Close a u n g) (hn:1<=n) (he:E⊆P) (i:Label):
  (((visible E g a.val u n).filter fun t=>t.1=i).card:RR)<=121:=by
 let S:=(visible E g a.val u n).filter fun t=>t.1=i
 let A:=(qi (E×ˢ E) g).filter fun p=>grid (output a.val u) p.2=i
 let f:=fun p=>(8*(n:CC))*res a.val u p
 have hi:Set.InjOn Prod.snd (S:Set Tag):=
  fun _ hp _ hq eq=>Prod.ext ((kc.mp hp).2.trans (kc.mp hq).2.symm) eq
 have hs:S.image Prod.snd⊆A.image (Axes.plane.cell ∘ f):=by
  intro b hb
  obtain ⟨c,hc,rfl⟩:=kg.mp hb
  obtain ⟨hc',heq⟩:=kc.mp hc
  obtain ⟨p,hp,rfl⟩:=kg.mp hc'
  exact kf _ (kc.mpr ⟨hp,heq⟩)
 rw [<-card_image_iff.mpr hi]
 apply (kk.mpr (km hs)).trans
 apply qbc
 intro p hp q hq
 exact (h.residual hn he (kc.mp hp).1 (kc.mp hq).1
  ((kc.mp hp).2.trans (kc.mp hq).2.symm)).trans (by norm_num)
lemma Close.qlf (h:Close a u n g) (hn:1<=n) (he:E⊆P):
  ((visible E g a.val u n).card:RR)<=rowCount E a.val*14641:=by
 apply kl (b:=(((visible E g a.val u n).image Prod.fst).card:RR)*121)
 ·exact fibers (fun _ hp=>kf _ hp) (fun i _=>h.qff hn he i)
 linarith [h.qlh hn he]
lemma Close.qlg (h:Close a u n g) (hn:1<=n) (he:E⊆P):
  ∑ c∈visible E g a.val u n,freq E (grid (output a.val u)) c.1<=
  121*#P:=by
 let F:=grid (output a.val u)
 let B:=E.image F
 have hs:∀ c∈visible E g a.val u n,c.1∈B:=by
  intro c hc
  obtain ⟨p,hp,rfl⟩:=kg.mp hc
  exact kf F (kq.mp (qu.mp hp).1).2
 apply (qaA hs (fun i _=>h.qff hn he i) (freq E F)
  (fun _ _=>va ..)).trans
 rw [jh (show ∀ x∈E,F x∈B from fun _ hx=>kf _ hx)]
 gcongr
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {H δ:RR}
variable {E:FF CC} {a:qc P} {u:CC} {n M:ℕ} {g:qb} {D:RR} {p q:qe}
lemma jI.qeD {N:ℕ} (h:jI E z M D N):0<rowCount E z:=
 kB.mpr (card_pos.mpr (h.nonempty.image _))
lemma jI.qkD {N:ℕ} (h:jI E z M D N) (hn:1<=n) (hm:4*n<=M)
  (u:CC) (c:Tag):
  rowCount E z*n*(part (E×ˢ E) (tag z u n) c).card<=
    D*N*freq E (grid (output z u)) c.1:=by
 let S:=part (E×ˢ E) (tag z u n) c
 let A:=E.filter fun y=>grid (output z u) y=c.1
 have hs:∀ p∈S,p.2∈A:=by
  intro p hp
  obtain ⟨hx,he⟩:=kc.mp hp
  exact kc.mpr ⟨(kq.mp hx).2,congrArg Prod.fst he⟩
 change _*_*(#S:RR)<=D*N*(#A:RR)
 rw [kp hs,uq,uz,kQ (D*N),<-ky,<-ur]
 apply kt
 intro y _
 let B:=S.filter fun p=>p.2=y
 have hi:Set.InjOn Prod.fst (B:Set qe):=
  fun _ hp _ hq eq=>Prod.ext eq ((kc.mp hp).2.trans (kc.mp hq).2.symm)
 rw [<-card_image_iff.mpr hi]
 apply h.bound n hn hm
 ·intro x hx
  obtain ⟨p,hp,rfl⟩:=kg.mp hx
  exact (kq.mp (kc.mp (kc.mp hp).1).1).1
 intro x hx x' hx'
 obtain ⟨p,hp,rfl⟩:=kg.mp hx
 obtain ⟨q,hq,rfl⟩:=kg.mp hx'
 obtain ⟨hp',ep⟩:=kc.mp hp
 obtain ⟨hq',eq⟩:=kc.mp hq
 exact qkC ((kc.mp hp').2.trans (kc.mp hq').2.symm) (ep.trans eq.symm)
set_option maxHeartbeats 1800000 in
lemma jI.qkB (h:jI E z M D #P) (hn:1<=n) (hm:4*n<=M)
  (hd:0<δ) (hδ:D<=δ^2*n) (hH:2<=H) (hr:rowCount E z<=δ*H)
  (u:CC) (c:Tag):
  loadPart P H (part (E×ˢ E) (tag z u n) c)<=
    3*δ*((#P:RR)/rowCount E z+freq E (grid (output z u)) c.1):=by
 let W:=freq E (grid (output z u)) c.1
 let V:=(#P:RR)/rowCount E z
 let A:=part (E×ˢ E) (tag z u n) c
 have hp:=h.qeD
 have hv:0<=V:=by unfold V;positivity
 have hw:0<=W:=va ..
 have hn':(0:RR) < n:=by exact_mod_cast hn
 have ha:(#A:RR)<=δ^2*(V*W):=by
  have h₁:rowCount E z*n*#A<=D*#P*W:=h.qkD hn hm u c
  have h₂:=h₁.trans (kb
    (kb hδ (ke _)) hw)
  apply kw _ (show 0<rowCount E z*n by positivity)
  apply h₂.trans_eq
  unfold V
  field_simp
 have hb:√(#A:RR)<=δ*(V+W):=by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,ha.trans ?_⟩
  rw [mul_pow]
  exact ka (by nlinarith) (uV _)
 have hh:(#P:RR)/H<=δ*V:=by
  have hh':0<H:=by linarith
  unfold V
  rw [<-uP,div_le_div_iff₀ hh' hp]
  linarith [ka hr (ke (α:=RR) #P)]
 change √(#A:RR)+2*(#P/H)<=3*δ*(V+W)
 linarith [kG hd.le hw]
lemma jI.qkR (h:jI E a.val M D #P) (he:E⊆P)
  (hn:1<=n) (hm:4*n<=M) (hd:0<δ) (hδ:D<=δ^2*n)
  (hH:2<=H) (hr:rowCount E a.val<=δ*H) (hg:Close a u n g):
  ∑ c∈visible E g a.val u n,loadPart P H (part (E×ˢ E) (tag a.val u n) c)<=
    (50000*δ)*#P:=by
 apply (kt fun c _=>h.qkB hn hm hd hδ hH hr u c).trans
 rw [<-uz,ux,ur,ky]
 have hc:=hg.qlf hn he
 have hs:=hg.qlg hn he
 have hp:=h.qeD
 have he':=kb hc (show 0<=(#P:RR)/rowCount E a.val by positivity)
 rw [show rowCount E a.val*14641*((#P:RR)/rowCount E a.val)=14641*#P by field_simp] at he'
 apply (ka (kr he' hs) (by positivity:0<=3*δ)).trans
 linarith [kG hd.le (ke (α:=RR) #P)]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {ρ C H δ:RR}
variable {E:FF CC} {a:qc P} {u:CC} {n M:ℕ} {g:qb} {D:RR}
def qD (a:qc P) (E:FF CC) (H:RR) (n:ℕ) (η:RR):=
 ∀ u:CC,u≠0->∀ G:FF qb,
  (∀ g∈G,qs P H g∧Close a u n g)->
    ∑ g∈G,mass E g^2<=η*#P^3
lemma qD.mono {η η':RR} {U:FF CC} (h:qD a E H n η)
  (hu:U⊆E) (he:η<=η'):qD a U H n η':=by
 intro u h₀ G hg
 apply kl _ ((h u h₀ G hg).trans (kb he (by positivity)))
 apply kt
 intro g _
 rw [<-jo,<-jo]
 exact ku (qci ..) (qch (uo hu hu) _) _
lemma jI.slope (h:jI E a.val M D #P) (he:E⊆P)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hn:1<=n) (hm:4*n<=M) (hd:0<δ) (hd':50000*δ<=1)
  (hδ:D<=δ^2*n) (hr:rowCount E a.val<=δ*H):
  qD a E H n (3200000*δ*C*L #P):=by
 intro u _ G hg
 simp_rw [<-jo]
 have hp:=card_pos.mpr (h.nonempty.mono he)
 apply (hC.qiG hc hH hp (fun g h=>(hg g h).1) (uo he he)
  (tag a.val u n) (by positivity:0<=50000*δ) hd'
  (fun g h'=>h.qkR he hn hm hd hδ hH hr (hg g h').2)).trans_eq
 ring
open qa.qd
variable {T R:RR} {k:ℕ}
lemma vk.slopes (h:vk P a.val H T R)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hp:0<#P) (hr:0<ρ) (hr':ρ<=1) (hv:1<ρ*#P)
  (ht:1<=T) (hd:2048000*T^9<=H^2*ρ) (he:100*R<=(#P:RR)^2)
  (hk:64*T^80<=exp k) (hk':0<k) (hm:1<=M)
  (hM:8*ρ*exp (qd.loss k)*(4*(M:RR)+1)^(qz k) < 1):
  ∃ s E,qW P a.val ρ R T s E∧
    ∀ n:ℕ,1<=n->4*n<=M->
    ∀ δ:RR,0<δ->50000*δ<=1->361*exp (10*k)*T^16<=δ^2*n->
    100352*T^8<=δ*H*ρ->qD a E H n (3200000*δ*C*L #P):=by
 obtain ⟨s,E,hE⟩:=h.extract a.inj hp hr hr' hv ht hd he
 obtain ⟨t,ht',hr₁,hs⟩:=hE.spread hr hk hk' hm hM
 obtain ⟨b,hb,hb'⟩:=a.scale ht'
 rw [<-hb] at hs hr₁
 refine ⟨s,E,hE,?_⟩
 intro n hn hn' δ hδ hδ' hh hR
 have hu:=hs.slope hE.sub hC hc hH hn hn' hδ hδ' hh
  (kC (hr₁.trans hR) hr)
 simpa only [qD,Close,hb'] using hu
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C H δ:RR}
variable {E:FF CC} {a:qc P} {u:CC} {n:ℕ} {g:qb}
variable {ι:Type*} [DecidableEq ι] {η:RR} {S:FF qf}
lemma qD.qt (h:qD a E H n η)
  (hs:S⊆all E) (hu:u≠0)
  (hg:∀ x∈S,qs P H (qma x)∧Close a u n (qma x)):
  (#S:RR)<=η*#P^3:=by
 apply (vQ hs).trans
 apply h _ hu
 intro g hm
 obtain ⟨x,hx,rfl⟩:=kg.mp hm
 exact hg x hx
lemma qD.classes (h:qD a E H n η)
  (hs:S⊆all E) (hg:∀ x∈S,qs P H (qma x))
  (f:qf->ι)
  (hf:∀ x∈S,∃ u:CC,u≠0∧∀ y∈S,f y=f x->Close a u n (qma y)):
  (#S:RR)<=(S.image f).card*(η*#P^3):=by
 rw [kp (f:=f) (t:=S.image f)
  (fun _ hx=>kf _ hx),uq,<-ky,<-ur]
 apply kt
 intro i hi
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 obtain ⟨u,hu,hh⟩:=hf x hx
 exact h.qt ((ki _ _).trans hs) hu (fun _ hy=>
  ⟨hg _ (kc.mp hy).1,hh _ (kc.mp hy).1 (kc.mp hy).2⟩)
set_option maxHeartbeats 1800000 in
lemma qD.first [Nonempty ι] (h:qD a E H n η)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (hn:0<#P)
  (he:E⊆P) (hs:S⊆all E) (hg:∀ x∈S,qs P H (qma x))
  (f:qe->ι) {m:ℕ} (hm:∀ g,(seen S f g).card<=m)
  (hf:∀ x∈S,∃ u:CC,u≠0∧∀ y∈S,f (left y)=f (left x)->Close a u n (qma y))
  (hd:1/H<=δ^2) (hd':0<δ) (hη:0<=η):
  (#S:RR)<=m*(32*δ*C*#P^3*L #P)+1/δ^4*(η*#P^3):=by
 let T:=fun x=>((part (P×ˢ P) f (f (left x))).card:RR)<=(δ^2*#P)^2
 let A:=S.filter T
 let B:=S.filter fun x=>¬T x
 have h₀:#A+#B=#S:=uc _
 have hs':S⊆all P:=hs.trans (qo (uh he) _)
 rw [<-h₀,um]
 apply kr
 ·apply hC.qie hc hH ((ki _ _).trans hs') (fun x hx=>hg _ (kc.mp hx).1)
    f _ hd hd'.le (fun _ hx=>(kc.mp hx).2)
  exact fun g=>(km (wx _ (ua _ (ki _ _)))).trans (hm g)
 let I:=B.image (f ∘ left)
 have hb:B⊆S:=ki _ _
 have hs₁:=h.classes (hb.trans hs) (fun x hx=>hg _ (hb hx)) (f ∘ left)
  (fun x hx=>by
    obtain ⟨u,hu,hh⟩:=hf x (hb hx)
    exact ⟨u,hu,fun y hy=>hh y (hb hy)⟩)
 apply hs₁.trans
 apply kb _ (by positivity)
 have hi:I⊆(P×ˢ P).image f:=by
  intro i hi
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  exact kf _ (qu.mp (qS (hs' (hb hx)))).1
 have hv:(#I:RR)*(δ^2*#P)^2<=(#P:RR)^2:=by
  rw [<-ky,<-ur]
  apply kl (b:=∑ i∈I,freq (P×ˢ P) f i)
  · apply kt
    intro i hi
    obtain ⟨x,hx,rfl⟩:=kg.mp hi
    exact wF (kc.mp hx).2
  apply (kv hi (fun _ _ _=>va ..)).trans_eq
  rw [jh (fun _ hx=>kf _ hx),ud,ul,sq]
 rw [kS (by positivity)]
 apply kC _ (show 0<(#P:RR)^2 by positivity)
 change (#I:RR)*δ^4*_<=_
 linarith
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
variable {a:qc P} {u:CC} {n:ℕ} {g:qb}
variable {v t:CC}
def jD (n:ℕ) (u t:CC):=u≠0∧1024*(n:RR)*‖t-u‖<=‖u‖
def stretch (n:ℕ) (i:ℤ) (u:CC):=(256*(n:CC))*jq u i
def qmd (n:ℕ) (u:CC):ℤ×Label:=
 (bin ‖u‖,Axes.plane.cell (stretch n (bin ‖u‖) u))
lemma qcQ (n:ℕ) (i:ℤ) (u v:CC):
  ‖stretch n i v-stretch n i u‖=256*(n:RR)*‖v-u‖/exp i:=by
 rw [stretch,stretch,<-wb,jq,jq,<-sub_div,us,us,
  Complex.norm_natCast,zI,wc,kj,kz,
  uJ (kn _),uP]
lemma jD.qlZ (h:jD n u t) (hn:1<=n):
  |bin ‖u‖ - bin ‖t‖|<=9:=by
 have hn':1<=(n:RR):=by exact_mod_cast hn
 have hu:0 < ‖u‖:=norm_pos_iff.mpr h.1
 have hb:2*‖t-u‖<=‖u‖:=by nlinarith [h.2,kh (t-u)]
 have he:=kO.mp (zs t u)
 exact qbw hu (by linarith) (by linarith) (by linarith)
lemma qdM (hu:u≠0):
  exp (bin ‖u‖)<=‖u‖∧‖u‖<=3*exp (bin ‖u‖):=by
 have h:=qeG (norm_pos_iff.mpr hu) rfl
 rw [jq,wc,kj,kz,uJ (kn _),
  kS (by positivity),uG,kR (by positivity)] at h
 exact h
lemma jD.unit (h:jD n u t):
  ‖stretch n (bin ‖u‖) t-stretch n (bin ‖u‖) u‖<=1:=by
 rw [qcQ,kR (by positivity)]
 linarith [h.2,(qdM h.1).2,kn (bin ‖u‖:RR)]
lemma jD.close (h:jD n u (a.slope g)) (hv:v≠0)
  (he:qmd n u=qmd n v):Close a v n g:=by
 have hi:bin ‖u‖=bin ‖v‖:=congrArg Prod.fst he
 have hx:=Axes.plane.near (x:=stretch n (bin ‖u‖) u) (y:=stretch n (bin ‖v‖) v)
  (congrArg Prod.snd he)
 have hy:=h.unit
 rw [hi] at hx hy
 have hh:=(norm_sub_le_norm_sub_add_norm_sub (stretch n (bin ‖v‖) (a.slope g))
  (stretch n (bin ‖v‖) u) (stretch n (bin ‖v‖) v)).trans (kr hy hx)
 rw [qcQ,kR (by positivity)] at hh
 unfold Close
 rw [div_sub_one hv,wc,<-uP,kR (norm_pos_iff.mpr hv)]
 linarith [(qdM hv).1,kh v]
set_option maxHeartbeats 1800000 in
lemma qfW {I:FF (ℤ×Label)} (hn:1<=n)
  (h:∀ c∈I,∃ u,jD n u t∧qmd n u=c):
  #I<=2299:=by
 let J:=Icc (bin ‖t‖-9) (bin ‖t‖+9)
 have hj:∀ c∈I,c.1∈J:=by
  intro c hc
  obtain ⟨u,hu,rfl⟩:=h c hc
  have hh:=kO.mp (hu.qlZ hn)
  change bin ‖u‖∈Icc _ _
  exact mem_Icc.mpr (by omega)
 have he (i):(((I.filter fun c=>c.1=i).card):RR)<=121:=by
  let S:=I.filter fun c=>c.1=i
  have hs:Set.InjOn Prod.snd (S:Set (ℤ×Label)):=
    fun _ hx _ hy eq=>Prod.ext ((kc.mp hx).2.trans (kc.mp hy).2.symm) eq
  rw [<-card_image_iff.mpr hs]
  apply kl _ (show qB Bool 5<=121 by norm_num [qB])
  apply jz
  intro a ha b hb j
  obtain ⟨x,hx,rfl⟩:=kg.mp ha
  obtain ⟨y,hy,rfl⟩:=kg.mp hb
  obtain ⟨u,hu,rfl⟩:=h x (kc.mp hx).1
  obtain ⟨v,hv,rfl⟩:=h y (kc.mp hy).1
  have h₁:bin ‖u‖=i:=(kc.mp hx).2
  have h₂:bin ‖v‖=i:=(kc.mp hy).2
  have hu':=hu.unit
  have hv':=hv.unit
  rw [h₁,zz] at hu'
  rw [h₂] at hv'
  have hh:=(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (kr hu' hv')
  simp only [qmd,h₁,h₂]
  apply (Axes.plane.gap _ _ j).trans
  push_cast
  linarith
 have hc:=fibers hj (fun i _=>he i)
 rw [show #J=19 by unfold J;rw [Int.card_Icc];omega] at hc
 norm_num at hc
 exact_mod_cast hc
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C H δ:RR}
variable {E:FF CC} {a:qc P} {n:ℕ} {g:qb} {p:qe}
lemma qfA {z w x y t:CC} {r:RR} (hr:0<r) (hn:1<=n)
  (hz:4096*n*r<=‖z‖) (hw:4096*n*r<=‖w‖) (hx:‖x‖<=r) (hy:‖y‖<=r)
  (he:w-y=t*(z-x)):jD n (w/z) t:=by
 have hn':(1:RR)<=n:=by exact_mod_cast hn
 have hn₀:(0:RR) < n:=by linarith
 have hz':=norm_pos_iff.mp ((show 0<4096*(n:RR)*r by positivity).trans_le hz)
 have hw':=norm_pos_iff.mp ((show 0<4096*(n:RR)*r by positivity).trans_le hw)
 refine ⟨div_ne_zero hw' hz',?_⟩
 have h₁:t-w/z=(t*x-y)/z:=by
  apply (eq_div_iff hz').mpr
  rw [sub_mul,uH _ hz']
  linear_combination -he
 have h₂:‖t*x-y‖<=‖t‖*r+r:=by
  apply (zP ..).trans
  rw [us]
  exact kr (ka hx (kh _)) hy
 have h₃:4095*n*r<=‖z-x‖:=by
  linarith [(kO.mp (zs z x)).2,ug hr.le hn']
 have h₄:=zP w y
 rw [he,us] at h₄
 rw [h₁,wc,wc,<-uP]
 apply zE _ (kh _)
 apply (ka h₂ (by positivity:0<=1024*(n:RR))).trans
 linarith [ka h₃ (kh t),ug hr.le hn']
def gapCost (N:ℕ) (C H δ η:RR):=
 64*C*Real.log H+2299*(32*δ*C*L N)+1/δ^4*η
set_option maxHeartbeats 1800000 in
lemma qD.qcG {η:RR} {S:FF qf}
  (h:qD a E H n η) (hn:1<=n)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (hp:0<#P)
  (he:E⊆P) (hs:S⊆all E) (w:qe->CC)
  (hw:∀ x∈S,jD n (w (left x)) (a.slope (qma x)))
  (hd:1/H<=δ^2) (hd':0<δ) (hη:0<=η):
  (#S:RR)<=gapCost #P C H δ η*#P^3:=by
 let F:=fun x=>qs P H (qma x)
 let A:=S.filter F
 let B:=S.filter fun x=>¬F x
 have ha:A⊆S:=ki _ _
 have hh:#A+#B=#S:=uc _
 have hb:B⊆all P:=(show B⊆S from ki _ _).trans
  (hs.trans (qo (uh he) _))
 have h₁:=hC.outside hc hH hb (fun _ hx=>(kc.mp hx).2)
 have h₂:(#A:RR)<=2299*(32*δ*C*#P^3*L #P)+1/δ^4*(η*#P^3):=by
  apply h.first (m:=2299) hC hc hH hp he (ha.trans hs) (fun _ hx=>(kc.mp hx).2)
    (qmd n ∘ w) _ _ hd hd' hη
  · intro g
    apply qfW (t:=a.slope g) hn
    intro c h'
    obtain ⟨x,hx,rfl⟩:=kg.mp h'
    obtain ⟨hx',rfl⟩:=kc.mp hx
    exact ⟨_,hw _ (ha hx'),rfl⟩
  intro x hx
  exact ⟨_,(hw x (ha hx)).1,fun y hy heq=>
    (hw y (ha hy)).close (hw x (ha hx)).1 heq⟩
 rw [<-hh,um]
 unfold gapCost
 linarith
set_option maxHeartbeats 1800000 in
lemma qD.gap {η r w:RR} {c:CC} (h:qD a E H n η) (hn:1<=n)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (hp:0<#P)
  (he:E⊆P) (hr:0<r) (hw:0<w)
  (hd:1/H<=δ^2) (hd':0<δ) (hη:0<=η)
  (hcost:(distinctDistances P:RR)*gapCost #P C H δ η<w^4*#P)
  (hin:w*#P<=((E.filter fun x=> ‖a.val x-c‖<=r).card:RR)):
  ((E.filter fun x=>4096*n*r<=‖a.val x-c‖).card:RR) < w*#P:=by
 let A:=E.filter fun x=>4096*n*r<=‖a.val x-c‖
 let B:=E.filter fun x=> ‖a.val x-c‖<=r
 let T:=A×ˢ B
 by_contra! hout
 have h₁:T⊆E.offDiag:=by
  intro p ht
  obtain ⟨hx,hy⟩:=kq.mp ht
  obtain ⟨hx',hx''⟩:=kc.mp hx
  obtain ⟨hy',hy''⟩:=kc.mp hy
  refine kx.mpr ⟨hx',hy',?_⟩
  intro eq
  rw [eq] at hx''
  linarith [ug hr.le (show 1<=(n:RR) by exact_mod_cast hn)]
 have h₂:((qa.qt T lengthOf).card:RR)<=gapCost #P C H δ η*#P^3:=by
  apply h.qcG hn hC hc hH hp he (qo h₁ _)
    (fun p=>(a.val p.2-c)/(a.val p.1-c)) _ hd hd' hη
  intro x hx
  obtain ⟨hx₁,hx₂,_⟩:=qn.mp hx
  obtain ⟨hx',hy'⟩:=kq.mp hx₁
  obtain ⟨hx'',hy''⟩:=kq.mp hx₂
  apply qfA hr hn (kc.mp hx').2 (kc.mp hx'').2
    (kc.mp hy').2 (kc.mp hy'').2
  rw [uy,uy]
  exact a.eq (qo (uh he) _ (qo h₁ _ hx))
 have h₃:=(vX (h₁.trans (uh he))).trans
  (ka h₂ (ke _))
 have h₄:(w*#P)*(w*#P)<=(#T:RR):=by
  unfold T
  rw [ud,ul]
  exact kP hout hin (by positivity) (by positivity)
 linarith [ku (by positivity) h₄ 2,
  wi hcost (by positivity:0<(#P:RR)^3)]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ C H δ:RR}
variable {E:FF CC} {a:qc P} {u:CC} {n:ℕ} {g:qb}
def vM (P E:FF CC) (z:CC->CC) (w:RR):=
 ∀ x∈E,((E.filter fun y=>Dist.dist (z x) (z y) < 1).card:RR)<=w*#P
lemma qc.center (a:qc P) (c:CC) {r:RR} (hr:0<r):
  ∃ b:qc P,b.slope=a.slope∧
    (∀ x,‖b.val x‖=‖a.val x-c‖/r)∧
    (∀ x y,Dist.dist (b.val x) (b.val y)=Dist.dist (a.val x) (a.val y)/r)∧
    ∀ x,b.val x=(a.val x-c)/(r:CC):=by
 let f:=fun x=>(a.val x-c)/(r:CC)
 have hr':(r:CC)≠0:=by exact_mod_cast hr.ne'
 have hd (x y):Dist.dist (f x) (f y)=Dist.dist (a.val x) (a.val y)/r:=by
  rw [uk,uk]
  unfold f
  rw [<-sub_div,uy,wc,kj,kz,
    uJ hr]
 have hi:Set.InjOn f (P:Set CC):=by
  intro x hx y hy h
  apply a.inj hx hy
  apply sub_left_injective (b:=c)
  exact (div_left_inj' hr').mp h
 have he:∀ g,∀ x∈qi (P×ˢ P) g,∀ y∈qi (P×ˢ P) g,
    f x.2-f y.2=a.slope g*(f x.1-f y.1):=by
  intro g x hx y hy
  unfold f
  rw [<-sub_div,<-sub_div,uy,uy,
    a.rel g x hx y hy,uP]
 refine ⟨⟨f,hi,a.slope,he⟩,rfl,?_,hd,fun _=>rfl⟩
 intro x
 change ‖f x‖=_
 unfold f
 rw [wc,
  kj,kz,uJ hr]
set_option maxHeartbeats 1800000 in
lemma qD.anchor {η w:RR} (h:qD a E H n η) (hn:1<=n)
  (hC:qg C) (hc:0<=C) (hH:2<=H) (hp:0<#P)
  (he:E⊆P) (hw:1<w*#P) (hw':w*#P<=#E)
  (hd:1/H<=δ^2) (hd':0<δ) (hη:0<=η)
  (hcost:(distinctDistances P:RR)*gapCost #P C H δ η<w^4*#P):
  ∃ b:qc P,b.slope=a.slope∧vM P E b.val w∧
    (((E.filter fun y=>4096*n<=‖b.val y‖).card):RR) < w*#P∧
    ∃ r:RR,0<r∧∃ c:CC,∀ x,b.val x=(a.val x-c)/(r:CC):=by
 have hv:=zero_lt_one.trans hw
 have hu:=hv.trans_le hw'
 have hen:=kB.mp hu
 have hw₀:0<w:=zw hv (ke _)
 let ρ:=w*#P/#E
 have hρ:=div_pos hv hu
 obtain ⟨r,hr⟩:=qbP a.val hen hρ ((div_le_one hu).mpr hw')
 have hrho:ρ*#E=w*#P:=uH _ hu.ne'
 obtain ⟨x,hx,hm⟩:=exists_min_image E r (card_pos.mp hen)
 have hr':=hr.positive (a.inj.mono (show (E:Set CC)⊆P from he)) (hrho.symm ▸ hw) hx
 obtain ⟨b,hb,hb',hh,hq⟩:=a.center (a.val x) hr'
 refine ⟨b,hb,?_,?_,r x,hr',_,hq⟩
 ·intro y hy
  rw [<-hrho]
  apply kl _ (hr.small y hy)
  apply kk.mpr
  apply km
  intro u hu
  obtain ⟨hu',hd⟩:=kc.mp hu
  rw [hh,div_lt_iff₀ hr',uG] at hd
  exact kc.mpr ⟨hu',hd.trans_le (hm _ hy)⟩
 have hin:w*#P<=((E.filter fun y=> ‖a.val y-a.val x‖<=r x).card:RR):=by
  simp_rw [<-uk,zo _ (a.val x)]
  rw [<-hrho]
  exact hr.large _ hx
 have hout:=h.gap hn hC hc hH hp he hr' hw₀ hd hd' hη hcost hin
 simpa only [hb',kS hr'] using hout
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
open scoped Pointwise
variable {Γ:Type*} [AddCommGroup Γ] [DecidableEq Γ] {E Y:FF CC} {f:CC->Γ} {T R s:RR}
def qaC (E:FF CC) (f:CC->Γ) (z:CC->CC):=
 ∀ x∈E,∀ y∈E,∀ u∈E,∀ v∈E,
  f x-f y=f u-f v->‖z x-z y-(z u-z v)‖<=2
set_option maxHeartbeats 1800000 in
lemma qaC.count (h:qaC E f z) (hy:Y⊆E)
  (hd:∀ x∈Y,∀ y∈Y,‖z x-z y‖<=2):
  ((E.image (grid z)).card:RR)*(Y.image f).card<=
    ((E.image f-E.image f).card:RR)*121:=by
 obtain ⟨A,ha,ha',hi⟩:=vq E (grid z)
 obtain ⟨B,hb,hb',hj⟩:=vq Y f
 let F:=fun p:qe=>f p.1-f p.2
 have hs:∀ p∈A×ˢ B,F p∈E.image f-E.image f:=by
  intro p hp
  obtain ⟨hx,hy'⟩:=kq.mp hp
  exact wS (kf _ (ha hx)) (kf _ (hy (hb hy')))
 rw [<-ha',<-hb',<-ul,<-ud]
 apply fibers hs
 intro i _
 let S:=(A×ˢ B).filter fun p=>F p=i
 have hp (p) (hh:p∈S):=kq.mp (kc.mp hh).1
 have hi':Set.InjOn (fun p=>grid z p.1) (S:Set qe):=by
  intro p hp' q hq' e
  obtain ⟨ha₁,hb₁⟩:=hp p hp'
  obtain ⟨ha₂,hb₂⟩:=hp q hq'
  have h₁:=hi ha₁ ha₂ e
  have h₂:=(kc.mp hp').2.trans (kc.mp hq').2.symm
  unfold F at h₂
  rw [h₁] at h₂
  exact Prod.ext h₁ (hj hb₁ hb₂ (sub_right_injective h₂))
 rw [<-card_image_iff.mpr hi']
 apply kl _ (show qB Bool 5<=121 by norm_num [qB])
 apply jz
 intro a ha' b hb' j
 obtain ⟨p,hp',rfl⟩:=kg.mp ha'
 obtain ⟨q,hq',rfl⟩:=kg.mp hb'
 obtain ⟨ha₁,hb₁⟩:=hp p hp'
 obtain ⟨ha₂,hb₂⟩:=hp q hq'
 have h₁:=h _ (ha ha₁) _ (hy (hb hb₁)) _ (ha ha₂) _ (hy (hb hb₂))
  ((kc.mp hp').2.trans (kc.mp hq').2.symm)
 rw [wX] at h₁
 have h₂:=hd _ (hb hb₁) _ (hb hb₂)
 apply (Axes.plane.gap (z p.1) (z q.1) j).trans
 push_cast
 linarith [norm_le_norm_sub_add (z p.1-z q.1) (z p.2-z q.2)]
lemma qW.count (he:qW P z ρ R T s E) (hy:Y⊆E):
  ((E.image (qme z s)).card:RR)*#Y<=(Y.image (qme z s)).card*(T^16*#P):=by
 let B:=Y.image (qme z s)
 have hi:∀ x∈Y,qme z s x∈B:=fun _ hx=>kf _ hx
 rw [<-jh hi,uz,<-ky,<-ur]
 apply kt
 intro b hb
 obtain ⟨x,hx,rfl⟩:=kg.mp hb
 exact kl (ka (kk.mpr
  (km (ua _ hy))) (ke _)) (he.size x (hy hx))
lemma qW.project {w:CC->CC} (he:qW P z ρ R T s E) (hy:Y⊆E)
  (h:qaC E (qme z s) w) (hd:∀ x∈Y,∀ y∈Y,‖w x-w y‖<=2):
  ((E.image (grid w)).card:RR)*#Y<=7744*T^96*#P:=by
 let X:=E.image (qme z s)
 have hp:(0:RR) < #X:=by
  by_contra! hn
  have he':(#X:RR)=0:=zQ hn (ke _)
  have h':1<=8*(#X:RR)*ρ:=he.qml
  rw [he',wA,uM] at h'
  norm_num at h'
 have ht:=h.count hy hd
 have hh:=ka (he.count hy) (ke (α:=RR) (E.image (grid w)).card)
 have hu:=ht.trans (kb he.diff (by norm_num:(0:RR)<=121))
 apply kC _ hp
 unfold X
 linarith [kb hu (by positivity:0<=T^16*#P)]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ:RR}
variable {E Y:FF CC} {w:CC->CC} {T R s t r ε:RR} {c:CC}
lemma qdh (z:CC->CC) {s:RR} (hs:0<s) {x y u v:CC}
  (h:qme z s x-qme z s y=qme z s u-qme z s v):
  s*‖z x-z y-(z u-z v)‖<=4:=by
 have hh:scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v)=
    (s:CC)*(z x-z y-(z u-z v)):=by simp only [scaleBy,wb]
 have hm:‖scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v)‖<=2*2:=by
  apply Axes.plane.norm _ _ (by norm_num)
  intro i
  let F:=fun a=>Axes.plane.coord i (scaleBy s z a)
  have he:⌊F x⌋-⌊F y⌋=⌊F u⌋-⌊F v⌋:=congrFun h i
  have he':(⌊F x⌋:RR)-⌊F y⌋=(⌊F u⌋:RR)-⌊F v⌋:=by exact_mod_cast he
  simp only [uK]
  change |F x-F y-(F u-F v)|<=2
  rw [kO]
  constructor <;> linarith [uu (F x),kA (F x),
    uu (F y),kA (F y),uu (F u),
    kA (F u),uu (F v),kA (F v)]
 rw [hh,us,kj,kz,uJ hs] at hm
 linarith
lemma regrid (hw:∀ x,w x=(z x-c)/(r:CC)) (hr:0<r) (ht:0<t)
  (hs:0<s) (hh:2*t<=s*r):
  qaC E (qme z s) (scaleBy t w):=by
 intro x _ y _ u _ v _ he
 have h:=qdh z hs he
 simp only [scaleBy,hw,<-wb,<-sub_div,uy,us,wc,
  kj,kz,uJ hr,uJ ht]
 rw [<-uP,kR hr]
 linarith [kb hh (kh (z x-z y-(z u-z v))),
  kb h hr.le]
set_option maxHeartbeats 1800000 in
lemma qW.cluster (he:qW P z ρ R T s E) (hy:Y⊆E)
  (hw:∀ x,w x=(z x-c)/(r:CC)) (hr:0<r) (ht:0<t)
  (hd:∀ x∈Y,∀ y∈Y,t*dist (w x) (w y)<=2)
  (hp:0<#P) (hm:ε*#P<=#Y)
  (h₁:1000*ρ*T^16<ε) (hρ:0<ρ):
  ((E.image (qme w t)).card:RR)*ε<=7744*T^96:=by
 have hs:2*t<=s*r:=by
  by_contra! h
  have h₂:((Y.image (qme z s)).card:RR)<=121:=by
    apply kl _ (show qB Bool 5<=121 by norm_num [qB])
    apply qds he.pos.le
    intro x hx y hy'
    have h₃:=hd x hx y hy'
    rw [hw,hw,uk,<-sub_div,uy,wc,kj,
      kz,uJ hr,<-uk,<-uP,kR hr] at h₃
    have h₄:s*dist (z x) (z y)<=4:=by
      apply kC _ hr
      linarith [kb h.le (dist_nonneg (x:=z x) (y:=z y))]
    push_cast
    linarith
  have h₃:=(he.count hy).trans
    (kb h₂ (by positivity:0<=T^16*#P))
  have h₄:=kb he.qml (ke #Y)
  have h₅:=ka h₃ hρ.le
  linarith [wi h₁ (show (0:RR) < #P by positivity),
    kG (kG hρ.le (kN (uV T) 8)) (ke (α:=RR) #P)]
 have h₂:=he.project (w:=scaleBy t w) hy (regrid hw hr ht he.pos hs)
  (fun x hx y hy=>by rw [vH ht.le];exact hd x hx y hy)
 apply kC _ (show 0<(#P:RR) by positivity)
 rw [ks]
 exact kl (ka hm (ke _)) h₂
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
variable {E:FF CC} {a:qc P} {n:ℕ} {p q:qe}
variable {t w:RR}
def far (E:FF CC) (z:CC->CC):=
 E.offDiag.filter fun p=>1<=length z p
lemma vM.qgQ (h:vM P E z w)
  (he:3*#P<=4*#E) (hw:w<=1/4):
  (#P:RR)^2/4<=(far E z).card:=by
 have hp:(3:RR)*#P<=4*#E:=by exact_mod_cast he
 have hs:∀ p∈far E z,p.1∈E:=fun _ hx=>(kx.mp (kc.mp hx).1).1
 have h₁:(#E:RR)*(#P/2)<=(far E z).card:=by
  rw [kp hs,uq,<-ky,<-ur]
  apply kt
  intro x hx
  let U:=E.filter fun y=>¬dist (z x) (z y) < 1
  have hu:=uc (s:=E) (fun y=>dist (z x) (z y) < 1)
  have hu':((E.filter fun y=>dist (z x) (z y) < 1).card:RR)+#U=#E:=
    by exact_mod_cast hu
  apply kl (b:=(#U:RR))
  ·linarith [h x hx,kb hw (ke (α:=RR) #P)]
  apply kk.mpr
  apply uv (fun y=>(x,y))
  · intro y hy
    obtain ⟨hy',hl⟩:=kc.mp hy
    refine kc.mpr ⟨kc.mpr ⟨kx.mpr ⟨hx,hy',?_⟩,wY hl⟩,rfl⟩
    intro he
    change x=y at he
    exact hl (by rw [he,dist_self];norm_num)
  exact fun _ _ _ _ e=>congrArg Prod.snd e
 nlinarith [ke (α:=RR) #P]
lemma rounding {p q:qe} (ht:0<t)
  (h₁:qme z t p.1=qme z t q.1)
  (h₂:qme z t p.2=qme z t q.2):
  t*‖z p.1-z p.2-(z q.1-z q.2)‖<=4:=
 qdh z ht (by rw [h₁,h₂])
def four (z:CC->CC) (t:RR) (x:qf):=
 ((qme z t x.1.1,qme z t x.1.2),(qme z t x.2.1,qme z t x.2.2))
lemma qc.qjM {x y:qf} (a:qc P)
  (he:E⊆P) (hn:1<=n) (ht:512*n<=t)
  (hx:x∈qt (far E a.val) lengthOf)
  (hy:y∈qt (far E a.val) lengthOf)
  (hf:four a.val t y=four a.val t x):
  Close a (a.slope (qma x)) n (qma y):=by
 have h₁:=qo (show far E a.val⊆P.offDiag from (ki _ _).trans (uh he)) lengthOf
 have ht':0<t:=by linarith [show (1:RR)<=n by exact_mod_cast hn]
 obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩:=(Prod.mk.inj hf.symm).imp Prod.mk.inj Prod.mk.inj
 obtain ⟨hx₁,hx₂,_⟩:=qn.mp hx
 obtain ⟨hy₁,_,_⟩:=qn.mp hy
 have hl {p} (hp:p∈far E a.val):1<=‖a.val p.1-a.val p.2‖:=by
  rw [<-uk]
  exact (kc.mp hp).2
 exact qjA hn ht (hl hx₁) (hl hx₂) (hl hy₁)
  (rounding (p:=x.1) (q:=y.1) ht' ha hb) (rounding (p:=x.2) (q:=y.2) ht' hc hd)
  (a.eq (h₁ hx)) (a.eq (h₁ hy))
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {ρ C H:RR}
variable {E:FF CC} {a:qc P} {u:CC} {n:ℕ} {p:qe}
variable {w η t K ε r T R s:RR} {c:CC}
lemma qfS {S:FF qf} (hs:S⊆all E)
  (hk:((E.image (qme z t)).card:RR)<=K):
  ((S.image (four z t)).card:RR)<=K^4:=by
 let X:=E.image (qme z t)
 have h₁ {p:qe} (hp:p∈E.offDiag):
    (qme z t p.1,qme z t p.2)∈X×ˢ X:=kq.mpr
  ⟨kf _ (kx.mp hp).1,kf _ (kx.mp hp).2.1⟩
 have h₂:S.image (four z t)⊆(X×ˢ X)×ˢ (X×ˢ X):=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=kg.mp hy
  obtain ⟨hx₁,hx₂,_⟩:=qn.mp (hs hx)
  exact kq.mpr ⟨h₁ hx₁,h₁ hx₂⟩
 apply (kk.mpr (km h₂)).trans
 rw [ud,ud,ul,ul]
 apply kl _ (ku (by positivity) hk 4)
 unfold X
 exact zZ (by ring)
set_option maxHeartbeats 1800000 in
lemma vM.qic (h:vM P E a.val w) (hw:w<=1/4)
  (hp:0<#P) (he:E⊆P) (hl:3*#P<=4*#E)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hb:qD a E H n η) (hn:1<=n) (ht:512*n<=t) (hη:0<=η)
  (hd:(distinctDistances P:RR)*(64*C*Real.log H+K^4*η) < #P/16):
  K<((E.image (qme a.val t)).card:RR):=by
 by_contra! hk
 let S:=qt (far E a.val) lengthOf
 let A:=S.filter fun x=>qs P H (qma x)
 let B:=S.filter fun x=>¬qs P H (qma x)
 have hf:far E a.val⊆E.offDiag:=ki _ _
 have hs:S⊆all E:=qo hf _
 have hs':S⊆all P:=hs.trans (qo (uh he) _)
 have ha:A⊆S:=ki _ _
 have hA:(#A:RR)<=K^4*(η*#P^3):=by
  apply kl _ (kb (qfS (ha.trans hs) hk) (by positivity))
  apply hb.classes (ha.trans hs) (fun _ hx=>(kc.mp hx).2)
  intro x hx
  exact ⟨_,norm_pos_iff.mp (a.nonzero (hs' (ha hx))),
    fun _ hy hxy=>a.qjM he hn ht (ha hx) (ha hy) hxy⟩
 have hB:=hC.outside hc hH ((show B⊆S from ki _ _).trans hs')
  (fun _ hx=>(kc.mp hx).2)
 have hS:(#S:RR)<=(64*C*Real.log H+K^4*η)*#P^3:=by
  rw [<-(show #A+#B=#S from uc _),um]
  linarith
 have h₁:=(vX (hf.trans (uh he))).trans
  (ka hS (ke _))
 have h₂:=ku (by positivity) (h.qgQ hl hw) 2
 linarith [wi hd (by positivity:0<(#P:RR)^3)]
lemma qW.disk (h:qW P z ρ R T s E)
  (hw:∀ x,a.val x=(z x-c)/(r:CC)) (hr:0<r)
  (ha:vM P E a.val w) (hw':w<=1/4)
  (hp:0<#P) (hl:3*#P<=4*#E)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hb:qD a E H n η) (hn:1<=n) (ht:512*n<=t) (hη:0<=η)
  (hd:(distinctDistances P:RR)*(64*C*Real.log H+(7744*T^96/ε)^4*η) < #P/16)
  (h₁:1000*ρ*T^16<ε) (hρ:0<ρ) (x:CC):
  ((E.filter fun y=>t*‖a.val y-x‖<=1).card:RR) < ε*#P:=by
 by_contra! hm
 have ht':0<t:=by linarith [show 1<=(n:RR) by exact_mod_cast hn]
 have he:=ha.qic hw' hp h.sub hl hC hc hH hb hn ht hη hd
 have hε:0<ε:=wq (by positivity) h₁
 apply he.not_ge
 rw [kS hε]
 apply h.cluster (ki _ _) hw hr ht' _ hp hm h₁ hρ
 intro u hu v hv
 have hh:=dist_triangle_right (a.val u) (a.val v) x
 rw [uk (a.val u) x,uk (a.val v) x] at hh
 linarith [ka hh ht'.le,(kc.mp hu).2,(kc.mp hv).2]
end qa.Scale
end
section
open Finset
open scoped ComplexConjugate
namespace qa
def qU (E:Subfield CC):Prop:=∀ z∈E,conj z∈E
def Over (P:FF CC) (E:Subfield CC):Prop:=
 ∃ u v:CC,u≠0∧∀ x∈P,u*x+v∈E
namespace Beck
variable {E:Subfield CC} {P:FF CC} {x y:CC}
def parallel (E:Subfield CC) (x y:CC):Submodule E (CC→ₗ[E] CC) where
 carrier:={f | f x*y=f y*x}
 add_mem':=by
  intro f g hf hg
  change f x*y=f y*x at hf
  change g x*y=g y*x at hg
  simp only [Set.mem_ofPred_eq,LinearMap.add_apply,uN,hf,hg]
 zero_mem':=by simp
 smul_mem':=by
  intro c f hf
  change f x*y=f y*x at hf
  change (c • f x)*y=(c • f y)*x
  rw [smul_mul_assoc,smul_mul_assoc,hf]
lemma qiD (h:x/y ∉ E):parallel E x y≠⊤:=by
 have hy:y≠0:=fun he=>h (by rw [he,div_zero];exact E.zero_mem)
 have hx:x ∉ Submodule.span E ({y}:Set CC):=by
  intro hm
  obtain ⟨c,hc⟩:=kU.mp hm
  apply h
  rw [<-hc,Subfield.smul_def,uw,mul_div_cancel_right₀ _ hy]
  exact c.property
 obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hx
 have hfy:f y=0:=hker (Submodule.subset_span (Set.mem_singleton _))
 let g:=(Algebra.linearMap E CC).comp f
 intro he
 have hh:g∈parallel E x y:=by rw [he];exact Submodule.mem_top
 change (f x:CC)*y=(f y:CC)*x at hh
 rw [hfy,Subfield.coe_zero,uM] at hh
 exact hf (Subtype.ext ((mul_eq_zero.mp hh).resolve_right hy))
lemma project (E:Subfield CC) (S:FF CC):
  ∃ f:CC→ₗ[E] CC,∀ x∈S,∀ y∈S,f x*y=f y*x->x/y∈E:=by
 let T:=(S×ˢ S).filter (fun p=>p.1/p.2 ∉ E)
 let W (p:T):=parallel E p.val.1 p.val.2
 obtain ⟨f,hf⟩:=Submodule.exists_forall_notMem_of_forall_ne_top W
  (fun p=>qiD (kc.mp p.property).2)
 refine ⟨f,?_⟩
 intro x hx y hy he
 by_contra h
 exact hf ⟨(x,y),kc.mpr ⟨kq.mpr ⟨hx,hy⟩,h⟩⟩ he
def qC (P:FF CC) (f:CC→ₗ[E] CC):Prop:=
 ∀ a∈P,∀ b∈P,∀ c∈P,∀ d∈P,
  f (a-b)*(c-d)=f (c-d)*(a-b)->(a-b)/(c-d)∈E
lemma qje (P:FF CC) (E:Subfield CC):∃ f:CC→ₗ[E] CC,qC P f:=by
 obtain ⟨f,hf⟩:=project E ((P×ˢ P).image fun a=>a.1-a.2)
 exact ⟨f,fun a ha b hb c hc d hd=>hf _ (kg.mpr ⟨(a,b),kq.mpr ⟨ha,hb⟩,rfl⟩)
  _ (kg.mpr ⟨(c,d),kq.mpr ⟨hc,hd⟩,rfl⟩)⟩
lemma qC.line {f:CC→ₗ[E] CC} (hf:qC P f) {g:qb} {z:CC}
  (hx:x∈qR P f g) (hy:y∈qR P f g) (hz:z∈qR P f g):
  (z-x)/(y-x)∈E:=by
 obtain ⟨hx,hx'⟩:=vd.mp hx
 obtain ⟨hy,hy'⟩:=vd.mp hy
 obtain ⟨hz,hz'⟩:=vd.mp hz
 apply hf z hz x hx y hy x hx
 rw [uK,uK,<-hz',<-hx',<-hy']
 unfold qb.act
 ring
end Beck
end qa
namespace qa.Beck
variable {P:FF CC} {E:Subfield CC} {f:CC→ₗ[E] CC} {g:qb}
lemma qfT (he:qU E) {z w:CC} (hw:w∈E) (hw':w≠0) (hw'':w≠1)
  (h₁:‖z‖=‖z-1‖) (h₂:‖z‖=‖z-w‖):z∈E:=by
 have h:=qdZ h₁
 rw [map_one,wl,wl,wl] at h
 have h':=qdZ h₂
 have hmul:z*(conj w-w)=w*(conj w-1):=by
  linear_combination h' - w*h
 have hn:conj w-w≠0:=by
  intro he
  rw [he,wA] at hmul
  have h1:=sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hw')
  exact hw'' ((sub_eq_zero.mp he).symm.trans h1)
 have hcw:=he w hw
 rw [<-(div_eq_iff hn).mpr hmul.symm]
 exact E.div_mem (E.mul_mem hw (E.sub_mem hcw E.one_mem)) (E.sub_mem hcw hw)
lemma qfU (he:qU E) {a b c z:CC} (hab:a≠b)
  (hac:a≠c) (hbc:b≠c) (hw:(c-a)/(b-a)∈E)
  (h₁:dist z a=dist z b) (h₂:dist z a=dist z c):(z-a)/(b-a)∈E:=by
 have hn:=sub_ne_zero.mpr hab.symm
 apply qfT he hw (div_ne_zero (sub_ne_zero.mpr hac.symm) hn)
 ·intro h
  exact hbc (sub_left_injective ((div_eq_one_iff_eq hn).mp h).symm)
 ·rw [div_sub_one hn,uy,wc,wc,<-uk,
    <-uk,h₁,uk z b]
 ·rw [<-sub_div,uy,wc,wc,<-uk,
    <-uk,h₂,uk z c]
lemma qiy {a b c:CC} (ha:g.act a=f a) (hb:g.act b=f b)
  (hab:a≠b) (hc:(c-a)/(b-a)∈E):g.act c=f c:=by
 have hh:=qee (f:=f) (sub_ne_zero.mpr hab.symm) hc
 rw [uK,uK,<-ha,<-hb] at hh
 apply wj (sub_ne_zero.mpr hab.symm)
 unfold qb.act at hh ⊢
 linear_combination -hh
set_option maxHeartbeats 1800000 in
lemma qjN (hP:2<=#P) (hf:qC P f) (he:qU E) (hp:¬Over P E) (g:qb):
  (qR P f g).card<=2*distinctDistances P:=by
 by_contra! hh
 have hlarge:1<(qR P f g).card:=by
  have hD:=qgB hP
  omega
 obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp hlarge
 have hba:=sub_ne_zero.mpr hab.symm
 apply hp
 refine ⟨(b-a)⁻¹,-((b-a)⁻¹*a),inv_ne_zero hba,?_⟩
 intro z hz
 rw [<-zB,<-wb,inv_mul_eq_div]
 apply hf.line ha hb
 by_contra h
 have hd:∀ x∈qR P f g,dist z x∈distanceSet P:=by
  intro x hx
  exact qdT.mpr ⟨z,hz,x,(vd.mp hx).1,fun heq=>h (heq.symm ▸ hx),rfl⟩
 have hct:(qR P f g).card<=2*(distanceSet P).card:=by
  apply card_le_mul_card_image_of_maps_to hd
  intro d _
  by_contra! hm
  obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩:=two_lt_card.mp hm
  obtain ⟨hx,hx'⟩:=kc.mp hx
  obtain ⟨hy,hy'⟩:=kc.mp hy
  obtain ⟨hw,hw'⟩:=kc.mp hw
  have hz':=qfU he hxy hxw hyw (hf.line hx hy hw)
    (hx'.trans hy'.symm) (hx'.trans hw'.symm)
  exact h (vd.mpr ⟨hz,qiy (vd.mp hx).2 (vd.mp hy).2 hxy hz'⟩)
 exact hh.not_ge hct
lemma qhu {p q:qe} (hp:vec p≠0) (hq:vec q≠0)
  (h:vec q/vec p∈E):
  (join f q).u=f (vec p)/vec p:=by
 change (f q.2-f q.1)/vec q=_
 rw [<-uK,div_eq_div_iff hq hp]
 exact qee hp h
def thin (P:FF CC) (f:CC->CC) (t:ℕ):=
 P.offDiag.filter fun p=>(qR P f (join f p)).card<8*t
set_option maxHeartbeats 1800000 in
lemma qkO {t:ℕ} {S:FF qf} (hs:S⊆qb.all P)
  (hf:∀ z∈S,z.2∈thin P f t) (he:∀ z∈S,(qb.qma z).u∈E):
  #S<=8*t*#P^3:=by
 have hh (z:qf) (hz:z∈S):
    (z.1,z.2.1)∈(P×ˢ P)×ˢ P:=by
  obtain ⟨hx,hy,-⟩:=qn.mp (hs hz)
  exact kq.mpr ⟨kq.mpr ⟨(kx.mp hx).1,(kx.mp hx).2.1⟩,
    (kx.mp hy).1⟩
 have hu (z:qf) (hz:z∈S):
    (join f z.2).u=f (vec z.1)/vec z.1:=
  qhu (vj (qn.mp (hs hz)).1)
    (vj (qn.mp (hs hz)).2.1) (he z hz)
 rw [show #P^3=((P×ˢ P)×ˢ P).card by rw [ud,ud];ring]
 apply card_le_mul_card_image_of_maps_to (f:=fun z:qf=>(z.1,z.2.1)) hh
 intro p _
 let U:=S.filter fun z=>(z.1,z.2.1)=p
 obtain h|⟨a,ha⟩:=U.eq_empty_or_nonempty
 ·change #U<=_
  simp [h]
 obtain ⟨ha',hp⟩:=kc.mp ha
 apply kl _ (kc.mp (hf a ha')).2.le
 apply uv (fun z:qf=>z.2.2)
 ·intro z hz
  obtain ⟨hz',he'⟩:=kc.mp hz
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj (he'.trans hp.symm)
  have hj:join f z.2=join f a.2:=by
    have heq:(join f z.2).u=(join f a.2).u:=by rw [hu _ hz',hu _ ha',h₁]
    have hval (w:qe):(join f w).v=f w.1-(join f w).u*w.1:=rfl
    have hv:(join f z.2).v=(join f a.2).v:=by rw [hval,hval,heq,h₂]
    exact (show ∀ b c:qb,b.u=c.u->b.v=c.v->b=c from
      by rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂;exact (qb.mk.injEq _ _ _ _).mpr ⟨h₁,h₂⟩) _ _ heq hv
  rw [<-hj]
  exact (kx.mp (qdE (qn.mp (hs hz')).2.1 f)).2.1
 ·intro z hz w hw hzw
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj ((kc.mp hz).2.trans (kc.mp hw).2.symm)
  exact Prod.ext h₁ (Prod.ext h₂ hzw)
lemma qgS (hP:2<=#P) (he:qU E) (hp:¬Over P E)
  {t:ℕ} (ht:0<t):
  ∃ T⊆P.offDiag,
    (P.offDiag.card:RR)<=#T+(192*#P^2/t+
      2*(distinctDistances P:RR)*(#P*t))∧
    ∀ S⊆qb.all P,(∀ z∈S,z.2∈T)->(∀ z∈S,(qb.qma z).u∈E)->
      #S<=8*t*#P^3:=by
 obtain ⟨f,hf⟩:=qje P E
 refine ⟨thin P f t,ki ..,?_,fun _ hs hh he=>qkO hs hh he⟩
 have h:=qjG (P:=P) (card_pos.mp (by omega)) ht (qjN hP hf he hp)
 push_cast at h
 apply kl _ (kr uC h)
 unfold thin
 exact_mod_cast (show P.offDiag.card<=_ from
  (by simpa only [not_lt] using
    (uc (s:=P.offDiag) (fun p=>
      (qR P f (join f p)).card<8*t)).symm.le))
end qa.Beck
end
section
open Finset
namespace qa.qb
open Filter
variable {P:FF CC} {C H:RR}
set_option maxHeartbeats 1800000 in
lemma qeJ (hP:2<=#P)
  (S:FF (Subfield CC)) (he:∀ E∈S,qU E∧¬Over P E)
  {t:ℕ} (ht:0<t):
  ∃ T⊆P.offDiag,
    (P.offDiag.card:RR)<=#T+#S*
      (192*(#P:RR)^2/t+2*(distinctDistances P:RR)*(#P*(t:RR)))∧
    ∀ R⊆all P,(∀ z∈R,z.2∈T)->
      (∀ z∈R,∃ E∈S,(qma z).u∈E)->
      #R<=#S*(8*t*#P^3):=by
 choose! A hA hB hR using fun E h=>
  Beck.qgS hP (he E h).1 (he E h).2 ht
 let B:=fun E=>P.offDiag\A E
 refine ⟨P.offDiag\S.biUnion B,uR,?_,?_⟩
 ·apply kl (b:=((P.offDiag\S.biUnion B).card:RR)+(S.biUnion B).card)
  ·exact_mod_cast card_le_card_sdiff_add_card
  apply add_le_add_right
  apply kl (kk.mpr zd)
  rw [uq,<-ky,<-ur]
  apply kt
  intro E h
  dsimp [B]
  rw [uW (hA E h),wJ (km (hA E h))]
  linarith [hB E h]
 ·intro R hr ht' er
  let F:=fun E:Subfield CC=>R.filter fun z=>(qma z).u∈E
  apply kl (b:=(S.biUnion F).card)
  · apply km
    intro z hz
    obtain ⟨E,h,hz'⟩:=er z hz
    exact mem_biUnion.mpr ⟨E,h,kc.mpr ⟨hz,hz'⟩⟩
  apply card_biUnion_le_card_mul
  intro E h
  refine hR E h _ ((ki _ _).trans hr) ?_ (fun _ hz=>(kc.mp hz).2)
  intro z hz
  obtain ⟨hz',hne⟩:=mem_sdiff.mp (ht' z (kc.mp hz).1)
  by_contra hy
  exact hne (mem_biUnion.mpr ⟨E,h,mem_sdiff.mpr ⟨hz',hy⟩⟩)
lemma qgf (hn:4<=#P) (hp:ratio P<=1)
  {T:FF qe} (ht:T⊆P.offDiag) (hc:(#P:RR)^2/2<=#T):
  (#P:RR)^3*Real.sqrt (L #P)/4<=(qt T lengthOf).card:=by
 have hn':(0:RR) < #P:=by exact_mod_cast (by omega:0<#P)
 have h:=qcZ (S:=T) (f:=lengthOf) (B:=distanceSet P)
  fun p h=>kf (fun p=>dist p.1 p.2) (ht h)
 have hd:=(qep (by omega:1<=#P) 1).mp hp
 have hf:=Real.sqrt_pos.2 (L_pos (by omega:1<=#P))
 have hb:(#P:RR)^4/4<=(#P:RR)/Real.sqrt (L #P)*(qt T lengthOf).card:=by
  apply kl (b:=(#T:RR)^2)
  ·nlinarith [ku (by positivity) hc 2]
  apply kl (b:=(distinctDistances P:RR)*(qt T lengthOf).card)
  · unfold distinctDistances
    exact_mod_cast h
  apply kb _ (ke _)
  simpa using hd
 rw [wH,kS hf] at hb
 apply kw _ hn'
 linarith
def avoiding (P:FF CC) (H:RR) (S:FF (Subfield CC)):FF qf:=
 (all P).filter fun z=>qs P H (qma z)∧∀ E∈S,(qma z).u ∉ E
set_option maxHeartbeats 1800000 in
lemma qib (hn:4<=#P) (hp:ratio P<=1)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hh:1024*C*Real.log H<=Real.sqrt (L #P))
  (S:FF (Subfield CC)) (he:∀ E∈S,qU E∧¬Over P E)
  (hf:1048576*((#S:RR)+1)^2<=Real.sqrt (L #P)):
  (#P:RR)^3*Real.sqrt (L #P)/8<=(avoiding P H S).card:=by
 let t:=2048*(#S+1)
 obtain ⟨T,ht,hb,hr⟩:=qeJ (by omega:2<=#P) S he
  (show 0<t by unfold t;omega)
 have hn':(0:RR) < #P:=by exact_mod_cast (by omega:0<#P)
 have hp':=(kR hn').mp hp
 rw [uG] at hp'
 have ht':(#P:RR)^2/2<=#T:=by
  rw [offDiag_card,wJ (zi _ (by omega))] at hb
  unfold t at hb
  push_cast at hb
  exact retained (ke _) (by exact_mod_cast hn) hf hp' hb
 let A:=qt T lengthOf
 let B:=A.filter fun z=>¬qs P H (qma z)
 let D:=A.filter fun z=> ∃ E∈S,(qma z).u∈E
 have hs:A⊆all P:=qo ht _
 have hcov:#A<=(avoiding P H S).card+#B+#D:=by
  apply kl (b:=((avoiding P H S∪B)∪D).card)
  · apply km
    intro z hz
    by_cases h:qs P H (qma z)
    · by_cases h':∃ E∈S,(qma z).u∈E
      ·exact ue _ (kc.mpr ⟨hz,h'⟩)
      push Not at h'
      exact ub _ (ub _ (kc.mpr ⟨hs hz,h,h'⟩))
    exact ub _ (ue _ (kc.mpr ⟨hz,h⟩))
  exact (uj _ _).trans (zu (uj _ _) _)
 have hB:(#B:RR)<=64*C*(#P:RR)^3*Real.log H:=
  hC.outside hc hH ((ki _ _).trans hs) (fun _ hz=>(kc.mp hz).2)
 have hD:#D<=#S*(8*t*#P^3):=
  hr D ((ki _ _).trans hs)
    (fun _ hz=>(qn.mp (kc.mp hz).1).2.1)
    (fun _ hz=>(kc.mp hz).2)
 have hD':(#D:RR)<=#S*(8*(2048*((#S:RR)+1))*(#P:RR)^3):=by
  unfold t at hD
  exact_mod_cast hD
 have hS:(#S:RR)*(8*(2048*((#S:RR)+1)))*16<=Real.sqrt (L #P):=by
  nlinarith [(ke #S:(0:RR)<=#S)]
 have hl:=(qgf hn hp ht ht').trans (kk.mpr hcov)
 push_cast at hl
 have h0:0<=(#P:RR)^3:=by positivity
 linarith [ka hS h0,ka hh h0]
end qa.qb
namespace qa.qb
open scoped ComplexConjugate
variable {P:FF CC} {C H:RR} {E K:Subfield CC}
lemma qeR {S:Set CC} (hs:∀ u∈S,‖u‖=1):
  qU (Subfield.closure S):=by
 have h:Subfield.closure S<=(Subfield.closure S).comap (starRingEnd CC):=by
  apply Subfield.closure_le.mpr
  intro z hz
  rw [SetLike.mem_coe,Subfield.mem_comap,<-Complex.inv_eq_conj (hs z hz)]
  exact (Subfield.closure S).inv_mem (zg hz)
 exact fun _ hz=>h hz
lemma qdX (h:Over P E) {z:qf} (hz:z∈all P):
  (qma z).u∈E:=by
 obtain ⟨u,v,hu,he⟩:=h
 have hv:∀ p∈P.offDiag,u*vec p∈E:=by
  intro p hp
  obtain ⟨hx,hy,_⟩:=kx.mp hp
  simpa only [zV,vec,wb] using E.sub_mem (he _ hy) (he _ hx)
 obtain ⟨hx,hy,_⟩:=qn.mp hz
 change vec _/vec _∈E
 rw [<-mul_div_mul_left _ _ hu]
 exact E.div_mem (hv _ hy) (hv _ hx)
def coord (P:FF CC) (H:RR):=
 Subfield.closure {u | ∃ z∈all P,qs P H (qma z)∧(qma z).u=u}
lemma vs:qU (coord P H):=by
 apply qeR
 rintro u ⟨z,_,hz,rfl⟩
 exact hz.1
lemma qgi (h:Over P E):coord P H<=E:=by
 apply Subfield.closure_le.mpr
 rintro u ⟨z,hz,_,rfl⟩
 exact qdX h hz
lemma qiC (hn:4<=#P) (hp:ratio P<=1)
  (hC:qg C) (hc:0<=C) (hH:2<=H)
  (hh:1024*C*Real.log H<=Real.sqrt (L #P))
  (hf:4194304<=Real.sqrt (L #P)):Over P (coord P H):=by
 by_contra he
 have h:=qib hn hp hC hc hH hh {coord P H}
  (by simpa using And.intro vs he) (by norm_num;exact hf)
 have ha:0<(avoiding P H {coord P H}).card:=by
  have hn':(0:RR) < #P:=by exact_mod_cast (by omega:0<#P)
  have hf':0<Real.sqrt (L #P):=by linarith
  exact kB.mp (wp (by positivity) h)
 obtain ⟨z,hz⟩:=card_pos.mp ha
 obtain ⟨hz,hg,hf⟩:=kc.mp hz
 exact hf _ (wB _) (zg ⟨z,hz,hg,rfl⟩)
def qao (σ τ:K→+*CC):=
 Subfield.closure {u:CC | ‖u‖=1∧u∈(σ.eqLocusField τ).map K.subtype}
lemma qks (σ τ:K→+*CC):qU (qao σ τ):=
 qeR (fun _ h=>h.1)
lemma qit (σ τ:coord P H→+*CC) (h:σ≠τ):
¬Over P (qao σ τ):=by
 intro he
 have hle:coord P H<=(σ.eqLocusField τ).map (coord P H).subtype:=
  (qgi he).trans (Subfield.closure_le.mpr fun _ h=>h.2)
 apply h
 ext x
 obtain ⟨y,hy,hyx⟩:=Subfield.mem_map.mp (hle x.property)
 have hxy:y=x:=Subtype.ext hyx
 subst y
 exact hy
end qa.qb
namespace qa.qb
variable {P:FF CC} {K:Subfield CC}
lemma qid (hs:qU K) (he:Over P K) {d:RR}
  (h:¬qaD P d):
  ∃ S:FF (K→+*CC),#S=⌊d⌋₊+1:=by
 cases finite_or_infinite (K→+*CC) with
 | inr _=>exact Infinite.exists_subset_card_eq _ _
 | inl hfin=>
  have hN:=qiu K
  have hd:d<Module.finrank ℚ K:=by
    by_contra! h'
    obtain ⟨u,v,hu,he⟩:=he
    exact h ⟨⟨K,hs⟩,h',⟨⟨u,v,hu,he⟩⟩⟩
  have hh:⌊d⌋₊+1<=(univ:FF (K→+*CC)).card:=by
    rw [wn,NumberField.Embeddings.card]
    by_cases h₀:0<=d
    ·exact (Nat.floor_lt h₀).mpr hd
    rw [Nat.floor_of_nonpos (wF h₀)]
    exact Module.finrank_pos
  obtain ⟨s,_,e⟩:=exists_subset_card_eq hh
  exact ⟨s,e⟩
def jY (S:FF (K→+*CC)):FF (Subfield CC):=
 S.offDiag.image (fun p=>qao p.1 p.2)
lemma qgh (S:FF (K→+*CC)):(jY S).card<=#S^2:=
 kD.trans (by rw [offDiag_card,sq];omega)
def vI (S:FF (K→+*CC)) (u:CC):Prop:=
 ∃ h:u∈K,Set.InjOn (fun σ:K→+*CC=>σ ⟨u,h⟩) (S:Set (K→+*CC))
lemma qjW (S:FF (K→+*CC)) {u:CC} (hu:u∈K)
  (hn:‖u‖=1) (ha:∀ E∈jY S,u ∉ E):vI S u:=by
 refine ⟨hu,?_⟩
 intro σ hσ τ hτ he
 by_contra h
 have h':qao σ τ∈jY S:=
  kg.mpr ⟨(σ,τ),kx.mpr ⟨hσ,hτ,h⟩,rfl⟩
 apply ha (qao σ τ) h'
 apply zg
 refine ⟨hn,Subfield.mem_map.mpr ⟨⟨u,hu⟩,?_,rfl⟩⟩
 exact he
end qa.qb
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
def qmh (q:RR):=exp (exp (8*q))
def density (q:RR):=exp (-exp (5*q))
def side (q:RR):=⌈exp (exp (3*q))⌉₊
def doubling (q:RR):=⌈300000*q⌉₊
def qF (y:RR):=⌈exp (300*y)⌉₊
def qx (q:RR):=(100*q)^3
structure qmb (N:ℕ) (q:RR) (C:RR):Prop where
 pos:0<N
 size:10^15<=q
 log:L N=exp (100*q)
 scale:exp (8*q) < Real.log N
 const:Cap C q
open Filter
lemma qgI (C:RR) (hc:0<=C):
  ∀ᶠ N:ℕ in atTop,qmb N (W N/100) C:=by
 have ht:=qkF.atTop_div_const (by norm_num:(0:RR) < 100)
 filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
  (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
 let q:=W N/100
 have he:L N=exp (100*q):=by
  rw [show 100*q=W N by unfold q;ring,W,exp_log (L_pos (by omega))]
 refine ⟨by omega,hq,he,?_,hc,hc'⟩
 have h₁:=qfo hn
 rw [he] at h₁
 have h₂:2*exp (8*q) < exp (100*q):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  change 10^15<=q at hq
  linarith
 change exp (8*q) < _
 linarith
lemma qmb.ge (h:qmb N q C):1<=q:=by linarith [h.size]
lemma qmb.posq (h:qmb N q C):0<q:=by linarith [h.ge]
lemma qmb.num (h:qmb N q C):Cap N (Real.log N):=
 ⟨ke _,(exp_log (kB.mpr h.pos)).symm.le⟩
lemma qmb.card (h:qmb N q C):(N:RR)=exp (Real.log N):=h.num.le.antisymm
  (exp_log (kB.mpr h.pos)).le
lemma qmb.vR (h:qmb #P q C) (hp:ratio P<=1):
  Cap (distinctDistances P) (Real.log #P - 50*q):=by
 refine ⟨ke _,?_⟩
 rw [exp_sub,<-h.card]
 have ht:=(qep h.pos 1).mp hp
 rw [uG,h.log,<-Real.exp_half,show 100*q/2=50*q by ring] at ht
 exact ht
lemma qmb.vm (h:qmb N q C):2<=qmh q:=by
 unfold qmh
 linarith [uL (8*q),uL (exp (8*q)),h.ge]
lemma qmb.Hδ (h:qmb N q C):1/qmh q<=exp (-200*q)^2:=by
 unfold qmh
 rw [<-uf]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 have ht:=uL (4*q)
 have he:exp (8*q)=exp (4*q)*exp (4*q):=by rw [<-ui];ring_nf
 nlinarith [h.size]
lemma qmb.q_cap (h:qmb N q C):Cap q (q/128):=by
 refine ⟨h.posq.le,?_⟩
 rw [show q/128=q/256+q/256 by ring,ui]
 have ht:=uL (q/256)
 nlinarith [h.size]
lemma qmb.first (h:qmb N q C):qx q<=exp q:=by
 have:=h.q_cap
 unfold qx
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma ji (hq:10^15<=q) (hy:qx q<=y):
  10^12*q<=y:=by
 unfold qx at hy
 have h₁:(10:RR)^15<=q^2:=by nlinarith
 have h₂:0<=q:=by linarith
 linarith [kb h₁ h₂]
lemma qaR (hq:10^15<=q) (x:RR):
  10000*exp (x*q) < exp ((x+1)*q):=by
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q:RR} {N d:ℕ}
def qbX (q:RR):=(1/exp (-200*q)^4+(1/exp (-100*q))^2)*19
def listLoss (N d:ℕ) (C q:RR):=
 2*(exp (-100*q)*N^2+√((d:RR)*vV N C (qmh q) (exp (-200*q))))
def qal (N d:ℕ) (C q:RR):=
 budget N d C (qmh q) (exp (3000*q)) (qbX q) (listLoss N d C q)
lemma qmb.qhM (h:qmb N q C):Cap (qbX q) (900*q):=by
 unfold qbX
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size]
lemma qmb.light (h:qmb N q C):
  Cap (vV N C (qmh q) (exp (-200*q))) (3*Real.log N+10*q):=by
 have h₁:=h.num
 have h₂:=h.const
 rw [vV,qmh,wI,h.log]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size]
lemma qmb.qhN (h:qmb N q C) (hd:Cap d (Real.log N - 50*q)):
  Cap (listLoss N d C q) (2*Real.log N - 18*q):=by
 have h₁:=h.num
 have h₂:=h.light
 unfold listLoss
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size]
lemma qmb.poly (h:qmb N q C):10^7*q<=exp q:=by
 have:=h.q_cap
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.big (h:qmb N q C):10^7*q<Real.log N:=
 h.poly.trans_lt ((kK.mpr (by linarith [h.ge]:q<=8*q)).trans_lt h.scale)
lemma qmb.discard (h:qmb N q C) (hd:Cap d (Real.log N - 50*q)):
  Cap (qal N d C q) (2*Real.log N - 16*q):=by
 have h₁:=h.num
 have h₂:=h.const
 have h₃:=h.qhM
 have h₄:=h.qhN hd
 unfold qal budget
 rw [qmh,wI,h.log]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 simp only [max_def]
 split_ifs <;> linarith [h.size,h.big]
lemma qmb.qgy (h:qmb N q C) (hd:Cap d (Real.log N - 50*q)):
  100*qal N d C q<=(N:RR)^2:=by
 have hh:=h.discard hd
 rw [h.card,<-uf]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.start (h:qmb #P q C) (hC:qg C)
  (a:qc P):
  vk P a.val (qmh q) (exp (3000*q)) (qal #P (distinctDistances P) C q):=by
 have hc:=h.const.nonneg
 have ht:1<=exp (3000*q):=Real.one_le_exp_iff.mpr (by linarith [h.ge])
 have hh:exp (-100*q)<=1:=Real.exp_le_one_iff.mpr (by linarith [h.ge])
 exact qc.qkQ (a.listed hC hc h.pos h.vm h.Hδ (kn _)
  (kn _) hh) hC hc h.vm ht h.pos
end qa.Scale
namespace qa.Scale
open qb Real
variable {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
lemma qmb.qgr (h:qmb N q C):1<density q*N:=by
 rw [density,h.card,<-ui,Real.one_lt_exp_iff]
 linarith [h.scale,kK.mpr (show 5*q<=8*q by linarith [h.ge])]
lemma qmb.qhg (h:qmb N q C):
  2048000*exp (3000*q)^9<=qmh q^2*density q:=by
 unfold qmh density
 rw [<-uf (exp (8*q)) 2,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [kK.mpr (show 5*q<=8*q by linarith [h.ge]),
  kK.mpr (show q<=8*q by linarith [h.ge]),h.poly,h.size]
lemma qmb.k_pos (h:qmb N q C):0<doubling q:=
 Nat.ceil_pos.mpr (by linarith [h.ge])
lemma qmb.k_big (h:qmb N q C):
  64*exp (3000*q)^80<=exp (doubling q):=by
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 unfold doubling
 linarith [wf (300000*q),h.size]
lemma qmb.qdF (h:qmb N q C):(doubling q:RR)<=300001*q:=by
 unfold doubling
 linarith [za (by linarith [h.ge]:0<=300000*q),h.ge]
lemma qmb.rank (h:qmb N q C):
  Cap (qz (doubling q)) (q/8):=by
 have hk:Cap (doubling q) (q/64):=by
  refine ⟨ke _,h.qdF.trans ?_⟩
  have:=h.q_cap
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 unfold qz
 push_cast
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.qhV (h:qmb N q C):
  qd.loss (doubling q)<=exp q:=by
 have:=h.rank
 unfold qd.loss
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.qjZ (_h:qmb N q C):
  Cap (side q) (exp (3*q)+1):=
 (Cap.unit _).ceil (kn _).le
lemma qmb.qkb (h:qmb N q C):
  (4*(side q:RR)+1)^qz (doubling q)<=exp (exp (4*q)):=by
 have h₁:4*(side q:RR)+1<=exp (exp (7*q/2)):=by
  have hs:=h.qjZ
  have hv:1000*exp (3*q)<=exp (7*q/2):=by
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    linarith [h.size]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [uL (3*q),h.ge]
 apply (ku (by positivity) h₁ _).trans
 rw [<-uf,Real.exp_le_exp]
 have hh:=h.rank
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge]
lemma qmb.long (h:qmb N q C):
  8*density q*exp (qd.loss (doubling q))*
    (4*(side q:RR)+1)^qz (doubling q) < 1:=by
 have hb:0<=8*density q*exp (qd.loss (doubling q)):=by unfold density;positivity
 apply wq (ka h.qkb hb)
 unfold density
 rw [<-Real.exp_zero]
 have ht:10000*exp (4*q) < exp (5*q):=by
  convert qaR h.size 4 using 1
  norm_num
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qhV,kK.mpr (show q<=4*q by linarith [h.ge]),
  uL q,h.ge]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
def Range (q y:RR):=qx q<=y∧y<=exp q
lemma qbd (y:RR):1<=qF y:=
 Nat.ceil_pos.mpr (kn _)
lemma qiY (y:RR):exp (300*y)<=qF y:=wf _
lemma qck (hy:1<=y):Cap (qF y) (301*y):=
 ((Cap.unit _).ceil (show 0<=300*y by linarith)).mono (by linarith)
lemma qmb.qja (h:qmb N q C) (hy:Range q y):
  4*qF y<=side q:=by
 have hv:=ji h.size hy.1
 have hs:=qck (show 1<=y by linarith [h.ge])
 have h₁:4*(qF y:RR)<=exp (exp (3*q)):=by
  have h₂:=qaR h.size 1
  have ht:=kK.mpr (show (1+1)*q<=3*q by linarith [h.ge])
  rw [uG] at h₂
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hy.2,uL q,h.ge]
 exact_mod_cast (h₁.trans (wf _))
lemma qmb.qiW (h:qmb N q C) (hy:Range q y):
  361*exp (10*doubling q)*exp (3000*q)^16<=exp (-120*y)^2*qF y:=by
 apply kl _ (ka (qiY y)
  (show 0<=exp (-120*y)^2 by positivity))
 rw [<-uf (-120*y),<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [ji h.size hy.1,h.qdF,h.ge]
lemma qmb.qiZ (h:qmb N q C) (hy:Range q y):
  100352*exp (3000*q)^8<=exp (-120*y)*qmh q*density q:=by
 have hh:10000*exp (5*q) < exp (6*q):=by
  convert qaR h.size 5 using 1
  norm_num
 have h₁:=kK.mpr (show 6*q<=8*q by linarith [h.ge])
 have h₂:=kK.mpr (show q<=5*q by linarith [h.ge])
 unfold qmh density
 rw [<-ui,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.poly,h.ge,hy.2]
lemma qmb.qiX (h:qmb N q C) (hy:Range q y):
  50000*exp (-120*y)<=1∧3200000*exp (-120*y)*C*L N<=exp (-100*y):=by
 have hc:=h.const
 have hv:=ji h.size hy.1
 constructor
 ·rw [<-Real.exp_zero]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.ge]
 rw [h.log]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge]
def qbv (P:FF CC) (q C:RR):=
 qal #P (distinctDistances P) C q
lemma qmb.slopes (h:qmb #P q C) (hp:ratio P<=1)
  (hC:qg C) (a:qc P):
  ∃ s E,qW P a.val (density q) (qbv P q C) (exp (3000*q)) s E∧
    ∀ y,Range q y->qD a E (qmh q) (qF y) (exp (-100*y)):=by
 have h₁:0<density q:=kn _
 have h₂:density q<=1:=Real.exp_le_one_iff.mpr (by linarith [kn (5*q)])
 have ht:1<=exp (3000*q):=Real.one_le_exp_iff.mpr (by linarith [h.ge])
 have hs:1<=side q:=Nat.ceil_pos.mpr (kn _)
 obtain ⟨s,E,he,hh⟩:=(h.start hC a).slopes (M:=side q) hC h.const.nonneg h.vm
  h.pos h₁ h₂ h.qgr ht h.qhg (h.qgy (h.vR hp))
  h.k_big h.k_pos hs h.long
 refine ⟨s,E,he,?_⟩
 intro y hy
 have hv:=h.qiX hy
 exact (hh _ (qbd y) (h.qja hy) _ (kn _) hv.1
  (h.qiW hy) (h.qiZ hy)).mono Subset.rfl hv.2
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
lemma qmb.qlj (h:qmb N q C):1<exp (-7*q)*N:=by
 rw [h.card,<-ui,Real.one_lt_exp_iff]
 linarith [h.big,h.ge]
lemma qmb.qfh (h:qmb N q C):exp (-7*q)<=1/4:=by
 rw [kS (by norm_num:(0:RR)<4),<-zc]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.gap (h:qmb #P q C) (hp:ratio P<=1):
  (distinctDistances P:RR)*gapCost #P C (qmh q) (exp (-200*q))
    (exp (-100*qx q)) < exp (-7*q)^4*#P:=by
 have hc:=h.const
 have hd:=h.vR hp
 have ht:=ji h.size (wE (qx q))
 have hg:Cap (gapCost #P C (qmh q) (exp (-200*q))
    (exp (-100*qx q))) (12*q):=by
  rw [gapCost,qmh,wI,h.log]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size]
 conv_rhs=>rw [h.card,<-uf,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge]
lemma qmb.round (h:qmb N q C) (hy:Range q y):
  4096*(qF y:RR)<=exp (400*y):=by
 have hv:=ji h.size hy.1
 have:=qck (by linarith [h.ge]:1<=y)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge]
lemma qmb.rad (h:qmb N q C) (hy:Range q y):
  1000*density q*exp (3000*q)^16<exp (-y):=by
 unfold density
 have he:10000*exp q<exp (2*q):=by
  convert qaR h.size 1 using 1
  all_goals norm_num
 have hh:=kK.mpr (show 2*q<=5*q by linarith [h.ge])
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge,h.poly,hy.2]
lemma qmb.qgz (h:qmb #P q C) (hp:ratio P<=1) (hy:Range q y):
  (distinctDistances P:RR)*(64*C*Real.log (qmh q)+
    (7744*exp (3000*q)^96/exp (-y))^4*exp (-100*y)) < #P/16:=by
 have hc:=h.const
 have hd:=h.vR hp
 rw [qmh,wI,lt_div_iff₀ (by norm_num:(0:RR)<16)]
 conv_rhs=>rw [h.card]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size,ji h.size hy.1]
lemma qmb.qhU {s:RR} {E:FF CC}
  (h:qmb #P q C) (hp:ratio P<=1)
  (he:qW P z (density q) (qbv P q C) (exp (3000*q)) s E):
  ((P\E).card:RR)<=exp (-10*q)*#P∧3*#P<=4*#E:=by
 have hv:=h.discard (h.vR hp)
 have hn:(0:RR) < #P:=kB.mpr h.pos
 have hh:=he.loss
 unfold qbv at hh
 constructor
 ·apply kC _ hn
  apply hh.trans
  conv_rhs=>rw [h.card,<-ui,<-ui]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 apply qct he.sub hn hh
 rw [kS (by norm_num:(0:RR)<4)]
 conv_rhs=>rw [h.card,<-uf]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR}
structure vO (a:qc P) (q:RR) (S:FF CC):Prop where
 sub:S⊆P
 loss:((P\S).card:RR)<=exp (-6*q)*#P
 bounded:∀ x∈S,‖a.val x‖<=exp (400*qx q)
 disk:∀ y,Range q y->∀ c:CC,
  ((S.filter fun x=>exp (400*y)*‖a.val x-c‖<=1).card:RR) < exp (-y)*#P
 slopes:∀ y,Range q y->qD a S (qmh q) (qF y) (exp (-100*y))
set_option maxHeartbeats 1800000 in
lemma qmb.qis (h:qmb #P q C) (hp:ratio P<=1)
  (hC:qg C) (a:qc P):
  ∃ b:qc P,∃ S,vO b q S∧b.slope=a.slope∧
    ∃ r:RR,0<r∧∃ c:CC,∀ x,b.val x=(a.val x-c)/r:=by
 obtain ⟨s,E,he,hs⟩:=h.slopes hp hC a
 obtain ⟨hl,hl'⟩:=h.qhU hp he
 have hw:exp (-7*q)*#P<=#E:=by
  have h₁:3*(#P:RR)<=4*#E:=by exact_mod_cast hl'
  nlinarith [h.qfh]
 have hr:Range q (qx q):=⟨uC,h.first⟩
 obtain ⟨b,hb,hc,ht,r,hr',c,hb'⟩:=(hs _ hr).anchor (qbd _)
  hC h.const.nonneg h.vm h.pos he.sub h.qlj hw h.Hδ (kn _)
  (kn _).le (h.gap hp)
 let F:=fun x=>4096*(qF (qx q):RR)<=‖b.val x‖
 let S:=E.filter fun x=>¬F x
 have hu:S⊆E:=ki _ _
 have hu':=hu.trans he.sub
 have hs':∀ y,Range q y->qD b E (qmh q) (qF y) (exp (-100*y)):=by
  simpa only [qD,Close,hb] using hs
 refine ⟨b,S,⟨hu',?_,?_,?_,fun y hy=>(hs' y hy).mono hu uC⟩,hb,r,hr',c,hb'⟩
 ·have heq:(P\S).card=(P\E).card+(E.filter F).card:=by
    have h₁:=uX he.sub
    have h₂:=uX hu'
    have h₃:(E.filter F).card+#S=#E:=uc _
    omega
  rw [heq,um]
  apply (kr hl ht.le).trans
  rw [<-uN]
  apply kb _ (ke _)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
 ·intro x hx
  exact (wF (kc.mp hx).2).trans (h.round hr)
 intro y hy x
 have ht':512*(qF y:RR)<=exp (400*y):=by linarith [h.round hy]
 exact wq (kk.mpr (km (ua _ hu)))
  (he.disk hb' hr' hc h.qfh h.pos hl' hC h.const.nonneg h.vm (hs' y hy)
    (qbd _) ht' (kn _).le (h.qgz hp hy) (h.rad hy) (kn _) x)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open qa.qd
variable {y:RR}
variable {S U:FF CC} {G G':qb->Prop} {u v u' v':RR}
def qk (S:FF CC) (G:qb->Prop) (u v:RR):Prop:=
 ∃ E:FF qe,(#E:RR)<=u∧
  ∀ R⊆qt (S.offDiag\E) lengthOf,
    (∀ z∈R,¬G (qma z))->(#R:RR)<=v
lemma qk.mono (h:qk S G u v) (hs:U⊆S)
  (hg:∀ g,G g->G' g) (hu:u<=u') (hv:v<=v'):
  qk U G' u' v':=by
 obtain ⟨E,he,hr⟩:=h
 refine ⟨E,he.trans hu,?_⟩
 intro R hR hbad
 exact (hr R (hR.trans (qo (zC (uh hs)
  Subset.rfl) _)) (fun z hz t=>hbad z hz (hg _ t))).trans hv
lemma qk.prune (h:qk S G u v)
  (ha:∀ R⊆all S,(∀ z∈R,G (qma z)∧¬G' (qma z))->(#R:RR)<=v'):
  qk S G' u (v+v'):=by
 obtain ⟨E,he,hr⟩:=h
 refine ⟨E,he,?_⟩
 intro R hR hbad
 rw [<-uc (s:=R) (fun z=>G (qma z)),um,wW]
 exact kr (hr _ ((ki _ _).trans hR) (fun _ hz=>(kc.mp hz).2))
  (ha _ ((ki _ _).trans (hR.trans (qo uR _)))
    fun z hz=>⟨(kc.mp hz).2,hbad z (kc.mp hz).1⟩)
lemma qk.inter (h:qk S G u v) (h':qk S G' u' v'):
  qk S (fun g=>G g∧G' g) (u+u') (v+v'):=by
 obtain ⟨E,he,hr⟩:=h
 obtain ⟨F,hf,ht⟩:=h'
 refine ⟨E∪F,?_,?_⟩
 ·exact (kk.mpr (uj E F)).trans (by rw [um];exact kr he hf)
 intro R hR hbad
 rw [<-uc (s:=R) (fun z=>G (qma z)),um,wW]
 apply kr
 ·exact hr _ ((ki _ _).trans (hR.trans (qo
    (zC Subset.rfl wh) _))) (fun _ hz=>(kc.mp hz).2)
 exact ht _ ((ki _ _).trans (hR.trans (qo
  (zC Subset.rfl subset_union_right) _))) fun z hz t=>
    hbad z (kc.mp hz).1 ⟨(kc.mp hz).2,t⟩
set_option maxHeartbeats 1800000 in
lemma qk.both (h:qk S G u v):
  ∃ (E:FF qe) (F:FF qf),(#E:RR)<=2*u∧(#F:RR)<=2*v∧
    ∀ z∈qt (S.offDiag\E) lengthOf,z ∉ F->
      G (qma z)∧G (qma (opposite z)):=by
 obtain ⟨E,he,hr⟩:=h
 let F:=(qt (S.offDiag\E) lengthOf).filter fun z=>¬G (qma z)
 have hf:(#F:RR)<=v:=hr _ (ki _ _) fun _ hz=>(kc.mp hz).2
 refine ⟨E∪E.image Prod.swap,F∪F.image opposite,?_,?_,?_⟩
 ·apply (kk.mpr (uj _ _)).trans
  rw [um,zM]
  exact kr he ((kk.mpr kD).trans he)
 ·apply (kk.mpr (uj _ _)).trans
  rw [um,zM]
  exact kr hf ((kk.mpr kD).trans hf)
 intro z hz hn
 have hz':=qo (zC Subset.rfl wh) lengthOf hz
 have ho:opposite z∈qt (S.offDiag\E) lengthOf:=by
  have hs:=jA (qo uR _ hz')
  obtain ⟨_,h₂,he⟩:=qn.mp hs
  refine qn.mpr ⟨(qn.mp hz').1,mem_sdiff.mpr ⟨h₂,?_⟩,he⟩
  intro h
  exact (mem_sdiff.mp (qn.mp hz).2.1).2 (ue _
    (kg.mpr ⟨_,h,rfl⟩))
 constructor
 ·by_contra ha
  exact hn (ub _ (kc.mpr ⟨hz',ha⟩))
 by_contra ha
 exact hn (ue _ (kg.mpr ⟨opposite z,kc.mpr ⟨ho,ha⟩,rfl⟩))
set_option maxHeartbeats 1800000 in
lemma qk.test (h:qk S G u v) (hs:S⊆P) {T:FF qe}
  (ht:T⊆S×ˢ S)
  (ha:∀ R⊆all S,(∀ z∈R,z.1∈T∧z.2∈T∧G (qma z))->(#R:RR)<=v'):
  (#T:RR)<=#P+u+Real.sqrt ((distinctDistances P:RR)*(v+v')):=by
 obtain ⟨E,he,hr⟩:=h
 let A:=T∩(S.offDiag\E)
 have hu:T⊆S.diag∪E∪A:=by
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩:=kq.mp (ht hxy)
  by_cases hh:x=y
  ·subst y;exact ub _ (ub _ (mem_diag.mpr ⟨hx,rfl⟩))
  by_cases hb:(x,y)∈E
  ·exact ub _ (ue _ hb)
  exact ue _ (mem_inter.mpr ⟨hxy,mem_sdiff.mpr ⟨kx.mpr ⟨hx,hy,hh⟩,hb⟩⟩)
 have hb:=((km hu).trans (uj _ _)).trans (zu
  (uj _ _) _)
 rw [diag_card] at hb
 have hh:=kk (α:=RR) |>.mpr hb
 push_cast at hh
 apply hh.trans
 apply kr (kr (kk.mpr (km hs)) he)
 apply zn
 have ht':A⊆S.offDiag:=inter_subset_right.trans uR
 apply (vX (ht'.trans (uh hs))).trans
 apply ka _ (ke _)
 rw [<-uc (s:=qt A lengthOf)
  (fun z=>G (qma z)),um,wW]
 apply kr
 ·exact hr _ ((ki _ _).trans (qo inter_subset_right _))
    fun _ hz=>(kc.mp hz).2
 apply ha _ ((ki _ _).trans (qo ht' _))
 intro z hz
 obtain ⟨hz',hg⟩:=kc.mp hz
 obtain ⟨h₁,h₂,_⟩:=qn.mp hz'
 exact ⟨(mem_inter.mp h₁).1,(mem_inter.mp h₂).1,hg⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {u:RR}
lemma qmb.four (h:qmb N q C):4<=N:=by
 have h₁:(4:RR)<=N:=by
  rw [h.card];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.ge,h.big]
 exact_mod_cast h₁
lemma qmb.outside (h:qmb #P q C) (hC:qg C):
  qk P (qs P (qmh q)) 0 (exp (10*q)*#P^3):=by
 refine ⟨∅,by simp,?_⟩
 intro R hr hbad
 rw [sdiff_empty] at hr
 apply (hC.outside h.const.nonneg h.vm hr hbad).trans
 rw [qmh,wI]
 conv_rhs=>rw [h.card,<-uf,<-ui]
 have:=h.num
 have:=h.const
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
set_option maxHeartbeats 1800000 in
lemma qmb.qgT (h:qmb #P q C) (hp:ratio P<=1)
  (F:FF (Subfield CC)) (hf:∀ E∈F,qU E∧¬Over P E)
  (hs:Cap #F (2*q)):qk P (fun g=> ∀ E∈F,g.u ∉ E)
    (exp (-17*q)*#P^2) (exp (23*q)*#P^3):=by
 let t:=⌈exp (20*q)⌉₊
 have ht:0<t:=Nat.ceil_pos.mpr (kn _)
 have ht':Cap (t:RR) (20*q+1):=(Cap.unit _).ceil (by linarith [h.ge])
 have hn:Cap (#P:RR) (Real.log #P):=h.num
 obtain ⟨T,hT,h₁,h₂⟩:=qeJ (by linarith [h.four]:2<=#P) F hf ht
 refine ⟨P.offDiag\T,?_,?_⟩
 ·rw [uW hT,wJ (km hT)]
  apply (sub_le_iff_le_add'.mpr h₁).trans
  have hd:=h.vR hp
  have hh:Cap (192*(#P:RR)^2/t) (100+2*Real.log #P-20*q):=by
    refine ⟨by positivity,(zK (by positivity)
      (kn (20*q)) (wf _)).trans ?_⟩
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    linarith
  conv_rhs=>rw [h.card,<-uf,<-ui]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
 intro R hr hbad
 rw [Finset.sdiff_sdiff_eq_self hT] at hr
 have ha:=h₂ R (hr.trans (qo hT _))
  (fun _ hz=>(qn.mp (hr hz)).2.1) (fun z hz=>by
    have hb:=hbad z hz
    push Not at hb
    exact hb)
 have hh:=kk (α:=RR) |>.mpr ha
 push_cast at hh
 apply hh.trans
 conv_rhs=>rw [h.card,<-uf,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
set_option maxHeartbeats 1800000 in
lemma qmb.qjX (h:qmb #P q C) (hp:ratio P<=1) (hC:qg C)
  {K:Subfield CC} (ho:Over P K)
  (A:FF (K→+*CC)) (ha:Cap #A q)
  (he:∀ E∈jY A,¬Over P E):
  qk P (fun g=>qs P (qmh q) g∧vI A g.u)
    (exp (-17*q)*#P^2) (exp (24*q)*#P^3):=by
 have hc:Cap (jY A).card (2*q):=by
  refine ⟨by positivity,(kk.mpr (qgh A)).trans ?_⟩
  rw [Nat.cast_pow];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);exact uC
 have hf:∀ E∈jY A,qU E∧¬Over P E:=by
  intro E hE
  refine ⟨?_,he E hE⟩
  obtain ⟨x,_,rfl⟩:=kg.mp hE
  exact qks _ _
 have ht:=(h.outside hC).inter (h.qgT hp (jY A) hf hc)
 rw [zero_add] at ht
 obtain ⟨E,hE,hR⟩:=ht
 refine ⟨E,hE,?_⟩
 intro R hr hb
 have hu:R⊆all P:=hr.trans (qo uR _)
 apply (hR R hr ?_).trans
 ·rw [<-uN]
  apply kb _ (by positivity)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def];split <;> linarith [h.size]
 intro z hz hh
 exact hb z hz ⟨hh.1,qjW _ (qdX ho (hu hz)) (unit (hu hz)) hh.2⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
open qa.qd
variable {y:RR}
variable {u v:RR}
variable {K:Subfield CC}
def into (K:Subfield CC) (x:CC):K:=
 if h:x∈K then ⟨x,h⟩ else 0
lemma qhr {x:CC} (h:x∈K):(into K x:CC)=x:=by
 simp [into,h]
def qK (σ:K→+*CC) (g:qb):=σ (into K g.u)
lemma qim {A:FF (K→+*CC)} {g:qb}
  (h:vI A g.u):Set.InjOn (fun σ:K→+*CC=>qK σ g) ↑A:=by
 obtain ⟨hg,hi⟩:=h
 simpa only [qK,into,dif_pos hg] using hi
structure Lift (P:FF CC) (K:Subfield CC) where
 u:CC
 v:CC
 ne:u≠0
 mem:∀ x∈P,u*x+v∈K
lemma qhH (h:Over P K):Nonempty (Lift P K):=by
 obtain ⟨u,v,hu,h⟩:=h
 exact ⟨u,v,hu,h⟩
namespace Lift
variable (f:Lift P K)
def val (x:CC):=into K (f.u*x+f.v)
lemma value {x:CC} (hx:x∈P):(f.val x:CC)=f.u*x+f.v:=qhr (f.mem x hx)
lemma inj:Set.InjOn f.val ↑P:=by
 intro x hx y hy he
 have hh:=congrArg (fun t:K=>(t:CC)) he
 rw [f.value hx,f.value hy] at hh
 exact mul_left_cancel₀ f.ne (add_right_cancel hh)
lemma relation {g:qb} {x y:qe} (hx:x∈qi (P×ˢ P) g) (hy:y∈qi (P×ˢ P) g):
  f.val x.2-f.val y.2=into K g.u*(f.val x.1-f.val y.1):=by
 obtain ⟨hx,eh⟩:=kc.mp hx
 obtain ⟨hy,eh'⟩:=kc.mp hy
 obtain ⟨hx,hx'⟩:=kq.mp hx
 obtain ⟨hy,hy'⟩:=kq.mp hy
 have ht:(f.val x.2:CC)-f.val y.2=g.u*((f.val x.1:CC)-f.val y.1):=by
  rw [f.value hx',f.value hy',f.value hx,f.value hy,<-eh,<-eh',qb.act,qb.act];ring
 by_cases he:x.1=y.1
 · rw [he] at ht ⊢;rw [sub_self,mul_zero] at ht ⊢
   exact Subtype.ext (sub_eq_zero.mp ht)|>sub_eq_zero.mpr
 have hd:(f.val x.1:CC)-f.val y.1≠0:=sub_ne_zero.mpr fun h=>he (f.inj hx hy (Subtype.ext h))
 have hg:g.u∈K:=by
  rw [<-(div_eq_iff hd).mpr ht]
  exact K.div_mem (K.sub_mem (f.val _).property (f.val _).property) (K.sub_mem (f.val _).property (f.val _).property)
 apply Subtype.ext
 change (f.val x.2:CC)-f.val y.2=(into K g.u:CC)*((f.val x.1:CC)-f.val y.1)
 rw [qhr hg,ht]
def qgj (σ:K→+*CC):qc P where
 val:=fun x=>σ (f.val x)
 inj:=fun _ hx _ hy he=>f.inj hx hy (σ.injective he)
 slope:=qK σ
 rel:=by
  intro g x hx y hy
  simpa only [uK,map_mul,qK] using congrArg σ (f.relation hx hy)
end Lift
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q p:RR}
variable {S:FF CC} {v:RR}
def Band (q:RR) (c:CC):Prop:=
 ‖c‖<=exp (1000*qx q)∧1<=‖c‖*exp (1000*qx q)
lemma Band.ne {c:CC} (h:Band q c):c≠0:=by
 intro he
 have hh:=h.2
 norm_num [he] at hh
variable {a:qc P}
def vJ (a:qc P) (q:RR) (S:FF CC):=
 (S×ˢ S).filter fun t=>exp (400*qx q)*‖a.val t.2-a.val t.1‖<=1
lemma vO.qkP (ha:vO a q S) (h:qmb #P q C):
  ((Scale.vJ a q S).card:RR)<=exp (-qx q)*#P^2:=by
 have hm:∀ t∈Scale.vJ a q S,t.1∈P:=by
  intro t ht
  exact ha.sub (kq.mp (kc.mp ht).1).1
 rw [kp (f:=Prod.fst) (s:=Scale.vJ a q S) (t:=P) hm,
  uq,sq,<-ks,kQ _ (#P:RR),<-ky,<-ur]
 apply kt
 intro x _
 apply kl _ (ha.disk _ ⟨uC,h.first⟩ (a.val x)).le
 apply kk.mpr
 apply uv Prod.snd
 ·intro p hp
  obtain ⟨hm,he⟩:=kc.mp hp
  obtain ⟨hm,hp'⟩:=kc.mp hm
  rw [<-he]
  exact kc.mpr ⟨(kq.mp hm).2,hp'⟩
 intro p hp t ht he
 exact Prod.ext ((kc.mp hp).2.trans (kc.mp ht).2.symm) he
set_option maxHeartbeats 1800000 in
lemma vO.band (ha:vO a q S) (h:qmb #P q C)
  {z:qf} (hz:z∈all S)
  (hl:z.1 ∉ vJ a q S) (hr:z.2 ∉ vJ a q S):
  Band q (a.slope (qma z)):=by
 have hh:=qo (uh ha.sub) lengthOf hz
 let v:=fun t:qe=> ‖a.val t.2-a.val t.1‖
 let B:=exp (400*qx q)
 have hp (t) (ht:t∈S.offDiag) (hn:t ∉ vJ a q S):
    1<=B*v t∧v t<=B+B:=by
  obtain ⟨hx,hy,_⟩:=kx.mp ht
  refine ⟨wY fun hb=>hn (kc.mpr ⟨kq.mpr ⟨hx,hy⟩,hb.le⟩),
    ut (ha.bounded _ hy) (ha.bounded _ hx)⟩
 have ht:B*(B+B)<=exp (1000*qx q):=by
  unfold B
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_self]
  linarith [h.ge,ji h.size (wE (qx q))]
 obtain ⟨h₁,h₂,_⟩:=qn.mp hz
 obtain ⟨h₃,h₄⟩:=hp _ h₁ hl
 obtain ⟨h₅,h₆⟩:=hp _ h₂ hr
 have he:v z.2=‖a.slope (qma z)‖*v z.1:=by
  simpa only [v,left,right,us] using congrArg norm
    (a.rel _ _ (jp hh) _ (qS hh))
 have hb:0<=B:=(kn _).le
 constructor
 ·apply kl _ ht
  calc
    _<=‖a.slope (qma z)‖*(B*v z.1):=uY (by positivity) h₃
    _=B*v z.2:=by rw [he];ring
    _<=_:=ka h₆ hb
 apply h₅.trans
 rw [he,wP]
 exact ka ((ka h₄ hb).trans ht)
  (kh _)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR}
variable {S:FF CC} {G:qb->Prop}
variable {ι:Type*} [Fintype ι]
structure qp (P:FF CC) (q:RR) (a:ι->qc P)
  (S:FF CC) (G:qb->Prop):Prop where
 sub:S⊆P
 bounded:∀ i,∀ x∈S,‖(a i).val x‖<=exp (400*qx q)
 disk:∀ i,∀ y,Range q y->∀ c:CC,
  ((S.filter fun x=>exp (400*y)*‖(a i).val x-c‖<=1).card:RR) < exp (-y)*#P
 slopes:∀ i,∀ y,Range q y->qD (a i) S (qmh q) (qF y) (exp (-100*y))
 mid:∀ g,G g->qs P (qmh q) g
 sep:∀ g,G g->Function.Injective (fun i=>(a i).slope g)
 band:∀ g,G g->∀ i,Band q ((a i).slope g)
set_option maxHeartbeats 1800000 in
lemma qmb.common (h:qmb #P q C) {a:ι->qc P}
  (hc:Cap (kd ι) q) {T:ι->FF CC} (ha:∀ i,vO (a i) q (T i)):
  ∃ S⊆P,(∀ i,S⊆T i)∧((P\S).card:RR)<=exp (-5*q)*#P∧
    qk S (fun g=> ∀ i,Band q ((a i).slope g)) (exp (-17*q)*#P^2) 0:=by
 let B:=univ.biUnion (fun i=>P\T i)
 let S:=P\B
 let E:=univ.biUnion fun i=>vJ (a i) q (T i)
 have ht (i):S⊆T i:=by
  intro x hx
  by_contra hh
  obtain ⟨hp,hb⟩:=mem_sdiff.mp hx
  exact hb (mem_biUnion.mpr ⟨i,wt _,mem_sdiff.mpr ⟨hp,hh⟩⟩)
 refine ⟨S,uR,ht,?_,E,?_,?_⟩
 ·have hb:P\S⊆B:=by
    intro x hx
    obtain ⟨hp,hn⟩:=mem_sdiff.mp hx
    exact by_contra fun he=>hn (mem_sdiff.mpr ⟨hp,he⟩)
  apply (kk.mpr (km hb)).trans
  apply (qbm _ (fun i=>(ha i).loss)).trans
  rw [<-ks]
  apply kb _ (by positivity)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith
 ·apply (qbm _ (fun i=>(ha i).qkP h)).trans
  rw [<-ks]
  apply kb _ (by positivity)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.ge,ji h.size (wE (qx q))]
 intro R hr hh
 suffices R=∅ by simp [this]
 apply zJ
 intro z hz
 apply hh z hz
 intro i
 have hu:=qo (sdiff_subset.trans (uh (ht i))) lengthOf (hr hz)
 obtain ⟨h₁,h₂,_⟩:=qn.mp (hr hz)
 exact (ha i).band h hu (fun he=>(mem_sdiff.mp h₁).2
  (mem_biUnion.mpr ⟨i,wt _,he⟩)) (fun he=>(mem_sdiff.mp h₂).2
  (mem_biUnion.mpr ⟨i,wt _,he⟩))
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
open qa.qd
variable {y:RR}
variable {S U:FF CC} {u:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x y':CC}
def rows (I:FF ι):Submodule CC (ι->CC) where
 carrier:={ f | ∀ i ∉ I,f i=0 }
 zero_mem':=fun _ _=>rfl
 add_mem':=fun hx hy i hi=>by simp [hx i hi,hy i hi]
 smul_mem':=fun c _ hx i hi=>by simp [hx i hi]
omit [Fintype ι] in
lemma vY:f∈rows I<->∀ i ∉ I,f i=0:=Iff.rfl
omit [Fintype ι] in
lemma qQ {J:FF ι} (h:I⊆J):rows I<=rows J:=
 fun _ hf i hi=>hf i (mt (@h i) hi)
omit [Fintype ι] in
lemma vF (hf:f∈rows ∅):f=0:=
 funext fun i=>hf i (notMem_empty _)
omit [Fintype ι] in
lemma vr (hf:f∈rows (insert i I)) (hi:f i=0):f∈rows I:=by
 intro j hj
 by_cases h:j=i
 ·exact h.symm ▸ hi
 exact hf j (by simp [h,hj])
def moved (a:ι->qc P) (g:qb) (f:ι->CC):ι->CC:=
 fun i=>f i*(a i).slope g
omit [Fintype ι] in
lemma qcq (hf:f∈rows I):moved a g f∈rows I:=
 fun i hi=>by simp [moved,hf i hi]
def residual (a:ι->qc P) (g:qb) (i:ι) (f:ι->CC):=
 moved a g f-(a i).slope g • f
omit [Fintype ι] in
lemma vG (hf:f∈rows (insert i I)):residual a g i f∈rows I:=by
 apply vr ((rows _).sub_mem (qcq hf) ((rows _).smul_mem _ hf))
 simp [moved,kQ]
def qmc (a:ι->qc P) (f:ι->CC) (x:CC):CC:=
 f ⬝ᵥ (fun i=>(a i).val x)
lemma qcE (x:CC):qmc a (f+b) x=qmc a f x+qmc a b x:=add_dotProduct ..
lemma vl (x:CC):qmc a (f-b) x=qmc a f x-qmc a b x:=sub_dotProduct ..
lemma jg (c x:CC):qmc a (c • f) x=c*qmc a f x:=smul_dotProduct ..
lemma qaI {t s:qe} (ht:t∈qi (P×ˢ P) g)
  (hs:s∈qi (P×ˢ P) g):
  qmc a f t.2-qmc a f s.2=qmc a (moved a g f) t.1-qmc a (moved a g f) s.1:=by
 simp only [qmc,<-wU]
 simp only [dotProduct,uA,moved]
 exact kF rfl fun i _=>by rw [(a i).rel _ _ ht _ hs,ks]
lemma qah {t s:qe} (ht:t∈qi (P×ˢ P) g)
  (hs:s∈qi (P×ˢ P) g):
  qmc a (residual a g i f) t.1-qmc a (residual a g i f) s.1=
  (qmc a f t.2-qmc a f s.2)-(a i).slope g*(qmc a f t.1-qmc a f s.1):=by
 rw [qaI ht hs,residual,vl,vl,jg,jg]
 ring
def onPairs (a:ι->qc P) (S:FF CC):(ι->CC)→ₗ[CC] (S×S->CC) where
 toFun f:=fun t=>qmc a f t.1-qmc a f t.2
 map_add':=by
  intro f b
  ext1 t
  simp only [qcE,uB]
  abel
 map_smul':=by
  intro c f
  ext1 t
  simp only [jg,un,RingHom.id_apply,uw,wb]
def osc (a:ι->qc P) (S:FF CC) (f:ι->CC):=‖onPairs a S f‖
lemma qv (a:ι->qc P) (S:FF CC) (f:ι->CC):
  0<=osc a S f:=kh _
lemma jR (hu:0<=u) (h:∀ x∈S,∀ y∈S,‖qmc a f x-qmc a f y‖<=u):
  osc a S f<=u:=
 (ko hu).mpr (fun t=>h _ t.1.property _ t.2.property)
lemma jj (a:ι->qc P) (f:ι->CC) (hx:x∈S) (hy:y'∈S):
  ‖qmc a f x-qmc a f y'‖<=osc a S f:=
 up (onPairs a S f) (⟨x,hx⟩,⟨y',hy⟩)
lemma qcc (h:U⊆S):osc a U f<=osc a S f:=
 jR (qv ..) (fun _ hx _ hy=>jj a f (h hx) (h hy))
lemma qP (a:ι->qc P) (S:FF CC) (c:CC) (f:ι->CC):
  osc a S (c • f)=‖c‖*osc a S f:=by rw [osc,osc,zD,wO]
lemma vo (a:ι->qc P) (S:FF CC) (f b:ι->CC):
  osc a S (f-b)<=osc a S f+osc a S b:=by simp only [osc,uK];exact zP ..
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
open qa.qd
variable {S:FF CC}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {x:CC}
def qcC (I:FF ι) (i:ι) (f:ι->CC):Prop:=
 f∈rows (insert i I)∧f i=1
set_option maxHeartbeats 1800000 in
lemma qin (a:ι->qc P) (S:FF CC) (hi:i ∉ I):
  ∃ f,qcC I i f∧∀ b∈rows (insert i I),‖b i‖*osc a S f<=osc a S b:=by
 let t:ι->CC:=Pi.single i (1:CC)
 have ht:qcC I i t:=by
  refine ⟨fun j hj=> ?_,Pi.single_eq_same ..⟩
  exact zH (show j≠i by intro h;rw [h] at hj;exact hj (uQ ..)) _
 let R:=(rows I).map (onPairs a S)
 obtain ⟨x,hx,he⟩:=R.closed_of_finiteDimensional.exists_infDist_eq_dist
  ⟨0,R.zero_mem⟩ (onPairs a S t)
 obtain ⟨r,hr,rfl⟩:=Submodule.mem_map.mp hx
 have hu:rows I<=rows (insert i I):=qQ (wm ..)
 refine ⟨t-r,⟨(rows _).sub_mem ht.1 (hu hr),by rw [uA,ht.2,hr i hi,sub_zero]⟩,?_⟩
 intro b hb
 by_cases h:b i=0
 ·simpa only [h,zY,uM] using qv a S b
 let c:=(b i)⁻¹
 have hh:t-c • b∈rows I:=by
  apply vr ((rows _).sub_mem ht.1 ((rows _).smul_mem _ hb))
  simp [ht.2,c,h]
 have hh':onPairs a S (t-c • b)∈R:=Submodule.mem_map.mpr ⟨_,hh,rfl⟩
 have hs:=(zZ he.symm).trans (Metric.infDist_le_dist_of_mem hh')
 rw [uk,uk,<-uK,<-uK,sub_sub_cancel] at hs
 change osc a S (t-r)<=osc a S (c • b) at hs
 rw [qP,show c=(b i)⁻¹ by rfl,zb] at hs
 exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
open qa.qd
variable {d:ℕ}
variable {S:FF CC} {G:qb->Prop}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {w:ι->ι->CC} {D B:RR}
def samples (a:ι->qc P) (w:ι->ι->CC) (x:CC):=fun j=>qmc a (w j) x
def vN (a:ι->qc P) (w:ι->ι->CC) (f c:ι->CC):Prop:=
 ∀ x,qmc a f x=c ⬝ᵥ samples a w x
def qC (a:ι->qc P) (S:FF CC) (I:FF ι):=
 ∀ f∈rows I,osc a S f=0->f=0
lemma qC.mono (h:qC a S I) {J:FF ι} (hj:J⊆I):
  qC a S J:=fun f hf=>h f (qQ hj hf)
def jS (a:ι->qc P) (S:FF CC) (I:FF ι)
  (G:qb->Prop) (B:RR):=
 ∀ g,G g->∀ f∈rows I,∀ i,osc a S (residual a g i f)<=B*osc a S f
structure Frame (a:ι->qc P) (S:FF CC) (I:FF ι)
  (G:qb->Prop) (B D:RR) (w:ι->ι->CC):Prop where
 mem:∀ j,w j∈rows I
 off:∀ j ∉ I,w j=0
 size:∀ j,osc a S (w j)<=D^#I
 expand:∀ b∈rows I,∃ c∈rows I,vN a w b c∧
  D*‖c‖<=3^#I*osc a S b
 near:∀ g,G g->∀ i,∃ c∈rows I,vN a w (residual a g i (w i)) c∧
  D*‖c‖<=3^#I*B
lemma qC.pivot (h:qC a S (insert i I)) (hi:i ∉ I):
  ∃ f∈rows (insert i I),osc a S f=1∧
    ∀ b∈rows (insert i I),∃ c:CC,b-c • f∈rows I∧‖c‖<=osc a S b:=by
 obtain ⟨t,ht,hm⟩:=qin a S hi
 have hp:0<osc a S t:=by
  apply wT (qv ..)
  intro he
  have hh:=ht.2
  simp [h t ht.1 he.symm] at hh
 let d:=(osc a S t:CC)
 have hd:d≠0:=by unfold d;exact_mod_cast hp.ne'
 have hd':‖d‖=osc a S t:=by simp [d,uJ hp]
 refine ⟨d⁻¹ • t,(rows _).smul_mem _ ht.1,?_,?_⟩
 ·rw [qP,zb,hd',wQ hp.ne']
 intro b hb
 refine ⟨b i*d,vr ((rows _).sub_mem hb
  ((rows _).smul_mem _ ((rows _).smul_mem _ ht.1))) ?_,?_⟩
 ·simp [smul_smul,ht.2,hd]
 rw [us,hd']
 exact hm b hb
def jO (w:ι->ι->CC) (f:ι->CC) (i:ι) (D:RR) (j:ι):ι->CC:=
 (D:CC) • (if j=i then f else w j)
lemma qgH (h:w i=0) (x:CC):
  samples a (jO w f i D) x=(D:CC) •
    (samples a w x+(Pi.single i (qmc a f x):ι->CC)):=by
 ext1 j
 by_cases he:j=i
 ·subst j
  simp [-Complex.coe_smul,samples,jO,jg,h,show qmc a 0 x=0 from zero_dotProduct _]
 simp [-Complex.coe_smul,samples,jO,he,jg]
lemma qde {c:ι->CC} (h:vN a w b c)
  (hw:w i=0) (hc:c i=0) (x:CC):
  c ⬝ᵥ samples a (jO w f i D) x=D*qmc a b x:=by
 rw [qgH hw,dotProduct_smul,dotProduct_add,dotProduct_single,hc,h]
 simp
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC}
open qa.qd
variable {S:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {w:ι->ι->CC} {D B:RR}
omit [Fintype ι] in
lemma qjD (a:ι->qc P) (g:qb) (i:ι)
  (c:CC) (f:ι->CC):
  residual a g i (c • f)=c • residual a g i f:=by
 ext1 j
 simp only [residual,moved,uA,un,uw]
 ring
set_option maxHeartbeats 1800000 in
lemma Frame.extend (h:Frame a S I G B D w) (hi:i ∉ I) (hd:1<=D)
  (hb:0<=B) (ha:jS a S (insert i I) G B)
  (hf:f∈rows (insert i I)) (hs:osc a S f=1)
  (ht:∀ b∈rows (insert i I),∃ c:CC,b-c • f∈rows I∧‖c‖<=osc a S b):
  Frame a S (insert i I) G B D (jO w f i D):=by
 have hu:rows I<=rows (insert i I):=qQ (wm ..)
 have hw:=h.off i hi
 have hd':0<D:=by linarith
 have hD:‖(D:CC)‖=D:=by simp [uJ hd']
 have h₀:(D:CC)≠0:=by exact_mod_cast hd'.ne'
 constructor
 ·intro j
  apply (rows _).smul_mem
  split
  ·exact hf
  exact hu (h.mem _)
 ·intro j hj
  obtain ⟨hj,hh⟩:=not_or.mp (mt mem_insert.mpr hj)
  simp [jO,hj,h.off _ hh]
 ·intro j
  rw [jO,qP,hD,uF hi,wN,mul_le_mul_iff_right₀ hd']
  split
  ·exact hs.le.trans (kJ hd)
  exact h.size _
 ·intro b hbb
  obtain ⟨c,hc,hc'⟩:=ht b hbb
  obtain ⟨l,hl,he,hl'⟩:=h.expand _ hc
  let v:ι->CC:=Pi.single i c
  have hv:v∈rows (insert i I):=fun j hj=>
    zH (show j≠i by intro e;rw [e] at hj;exact hj (uQ ..)) _
  refine ⟨(D:CC)⁻¹ • (l+v),(rows _).smul_mem _ ((rows _).add_mem (hu hl) hv),?_,?_⟩
  · intro x
    rw [smul_dotProduct,add_dotProduct,qde he hw (hl i hi),vl,jg,
      uw]
    have hx:v ⬝ᵥ samples a (jO w f i D) x=c*(D*qmc a f x):=by
      rw [show v=Pi.single i c by rfl,single_dotProduct]
      simp [-Complex.coe_smul,samples,jO,jg]
    rw [hx]
    field_simp
    ring
  rw [wO,zb,hD,<-ks,mul_inv_cancel₀ hd'.ne',uG,
    uF hi,zr]
  have hv':‖v‖=‖c‖:=Pi.norm_single _
  have h₁:=(vo a S b (c • f))
  rw [qP,hs,wl] at h₁
  have h₂:=ug (kh l) hd
  have h₃:=ka
    (h₁.trans (kr uC hc')) (by positivity:0<=(3:RR)^#I)
  have h₄:=ug (qv a S b)
    (kJ (by norm_num:(1:RR)<=3) (n:=#I))
  linarith only [uU l v,hv',h₂,h₃,h₄,hl',hc']
 intro g hg j
 have hh:∃ c∈rows I,
    vN a w (residual a g j (if j=i then f else w j)) c∧
    D*‖c‖<=3^#I*B:=by
  split
  next e=>
    subst j
    obtain ⟨c,hc,he,ht⟩:=h.expand _ (vG (a:=a) (g:=g) hf)
    have h₁:=ha g hg f hf i
    rw [hs,wl] at h₁
    exact ⟨c,hc,he,ht.trans (ka h₁ (by positivity))⟩
  exact h.near g hg j
 obtain ⟨c,hc,he,hc'⟩:=hh
 refine ⟨c,hu hc,?_,hc'.trans (kb
  (uT (by norm_num) (km (wm i I))) hb)⟩
 intro x
 rw [qde he hw (hc i hi),jO,qjD,jg]
lemma qhh (h:qC a S I) (hd:1<=D) (hb:0<=B)
  (ha:jS a S I G B):∃ w,Frame a S I G B D w:=by
 induction I using wk with
 | empty=>
  refine ⟨0,fun _=>(rows _).zero_mem,fun _ _=>rfl,?_,?_,?_⟩
  ·simp [osc]
  · intro b hh
    obtain rfl:=vF hh
    refine ⟨0,(rows _).zero_mem,?_,?_⟩
    ·intro x;simp [qmc]
    simp [osc]
  intro g _ i
  refine ⟨0,(rows _).zero_mem,?_,?_⟩
  · intro x
    have hh:moved a g 0=0:=by ext;simp [moved]
    simp [residual,hh,qmc]
  simp [hb]
 | @insert i I hi ih=>
  obtain ⟨w,hw⟩:=ih (h.mono (wm ..))
    (fun g hg _ h'=>ha g hg _ (qQ (wm ..) h'))
  obtain ⟨f,hf,hs,ht⟩:=h.pivot hi
  exact ⟨_,hw.extend hi hd hb ha hf hs ht⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open qa.qd
variable {y:RR}
variable {S:FF CC} {G:qb->Prop}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {w:ι->ι->CC} {D B:RR}
def vy (ι:Type*) [Fintype ι]:Axes (ι->CC) (ι×Bool) where
 coord i:=AddMonoidHom.mk' (fun z=>Axes.plane.coord i.2 (z i.1))
  (fun _ _=>wC _ _ _)
 proj i z:=(Axes.plane.proj i.2 (z i.1)).trans (up z _)
 norm z r hr h:=(ko (by positivity:0<=2*r)).mpr
  fun i=>Axes.plane.norm _ _ hr (fun j=>h (i,j))
lemma qc.opp (a:qc P) {t:qf} (ht:t∈all P):
  a.slope (qma (opposite t))=- a.slope (qma t):=by
 obtain ⟨h₁,h₂,hn⟩:=kx.mp (qn.mp ht).1
 have hne:a.val t.1.1-a.val t.1.2≠0:=
  sub_ne_zero.mpr (fun e=>hn (a.inj h₁ h₂ e))
 apply wj hne
 rw [neg_mul,<-a.eq ht,neg_sub]
 exact (a.eq (jA ht)).symm
def vK (a:ι->qc P) (g:qb) (c:ι->ι->CC):
  (ι->CC)→+(ι->CC):=
 AddMonoidHom.mk' (fun t j=>(a j).slope g*t j+c j ⬝ᵥ t) (by
  intro x y
  ext1 j
  simp only [uB,dotProduct_add,mul_add]
  abel)
variable {R:RR} {c:ι->ι->CC}
lemma qkT (hr:1<=R)
  (hh:∀ i,‖(a i).slope g‖<=R∧1<=‖(a i).slope g‖*R)
  (hc:∀ i,kd ι*‖c i‖*(2*R)<=1) (t:ι->CC):
  ‖vK a g c t‖<=2*R*‖t‖∧‖t‖<=2*R*‖vK a g c t‖:=by
 have hr':0<R:=by linarith
 have he (i):2*R*‖c i ⬝ᵥ t‖<=‖t‖:=by
  linarith only [ka (qdi (c i) t) (show 0<=2*R by positivity),
    kb (hc i) (kh t)]
 constructor
 ·apply (ko (by positivity)).mpr
  intro i
  apply (uU _ _).trans
  rw [us]
  have h₁:=kP (hh i).1 (up t i) (kh _) hr'.le
  have h₂:=ug (kh (c i ⬝ᵥ t)) (show 1<=2*R by linarith)
  linarith only [h₁,h₂,he i,ug (kh t) hr]
 have h₁:‖t‖<=R*‖vK a g c t‖+‖t‖/2:=by
  apply (ko (by positivity)).mpr
  intro i
  have h₂:=ug (kh (t i)) (hh i).2
  have h₃:‖(a i).slope g*t i‖<=‖vK a g c t‖+‖c i ⬝ᵥ t‖:=by
    apply kl _ (kr (up (vK a g c t) i) uC)
    change _<=‖(a i).slope g*t i+c i ⬝ᵥ t‖+_
    simpa using zP ((a i).slope g*t i+c i ⬝ᵥ t) (c i ⬝ᵥ t)
  rw [us] at h₃
  linarith only [h₂,he i,ka h₃ hr'.le]
 linarith
lemma qkU (he:∀ i,vN a w (residual a g i (w i)) (c i))
  {s t:qe} (ht:t∈qi (P×ˢ P) g)
  (hs:s∈qi (P×ˢ P) g):
  samples a w t.2-samples a w s.2=
    vK a g c (samples a w t.1-samples a w s.1):=by
 ext1 i
 change qmc a (w i) t.2-qmc a (w i) s.2=
  (a i).slope g*(qmc a (w i) t.1-qmc a (w i) s.1)
+c i ⬝ᵥ (samples a w t.1-samples a w s.1)
 rw [wU,<-he i,<-he i (s.1),qah ht hs]
 ring
set_option maxHeartbeats 1800000 in
lemma Frame.actions (h:Frame a S I G B D w) (hs:S⊆P)
  (hd:0<D) (hr:1<=R)
  (hh:∀ g,G g->∀ i,‖(a i).slope g‖<=R∧1<=‖(a i).slope g‖*R)
  (hk:kd ι*(3^#I*B)*(2*R)<=D):
  ∃ F:qb->((ι->CC)→+(ι->CC)),
  ∀ t∈all S,G (qma t)->
    Axes.Acts S (samples a w) (samples a w) (qma t) (F (qma t)) (2*R)∧
    Axes.Acts S (samples a w) (samples a w) (qma (opposite t)) (-(F (qma t))) (2*R):=by
 choose! m hm he hm' using h.near
 refine ⟨fun g=>vK a g (m g),?_⟩
 intro t ht hg
 let g:=qma t
 have hl (j):kd ι*‖m g j‖*(2*R)<=1:=by
  apply kw _ hd
  have h₁:=kb
    (ka (hm' g hg j) (ke (kd ι):(0:RR)<=_))
    (show 0<=2*R by linarith)
  linarith only [h₁,hk]
 have hb:=qkT hr (hh _ hg) hl
 have hu {x:qe} {g:qb} (hx:x∈qi (S×ˢ S) g):
    x∈qi (P×ˢ P) g:=
  ua _ (uo hs hs) hx
 refine ⟨⟨by linarith,fun x=>(hb x).1,fun x=>(hb x).2,
  fun _ hx _ hy=>qkU (he _ hg) (hu hx) (hu hy)⟩,by linarith,
  fun x=>by rw [wK,norm_neg];exact (hb x).1,
  fun x=>by rw [wK,norm_neg];exact (hb x).2,?_⟩
 intro x hx y hy
 have ht':=qo (uh hs) _ ht
 ext1 i
 rw [wK,Pi.neg_apply]
 change qmc a (w i) x.2-qmc a (w i) y.2=
  -((a i).slope g*(qmc a (w i) x.1-qmc a (w i) y.1)
+m g i ⬝ᵥ (samples a w x.1-samples a w y.1))
 have hneg:moved a (qma (opposite t)) (w i)=-moved a g (w i):=by
  ext1 j
  simp [moved,(a j).opp ht',g]
 rw [qaI (hu hx) (hu hy),hneg,wU,<-he _ hg i,<-he _ hg i y.1,
  residual,vl,vl,jg,jg]
 simp only [qmc,neg_dotProduct]
 ring
end qa.Scale
namespace qa
open qb
namespace qmg
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (d:qmg ι κ)
variable {P:FF CC} {C b T:RR} {G:FF qb} {g:qb} {c:ι×κ}
def ve (Y:FF CC):=d.U.filter fun x=>d.X x∈Y.image d.X
omit [DecidableEq κ] in
lemma qdY (Y:FF CC):
  ((d.ve Y).card:RR)=∑ i∈Y.image d.X,d.sizeX i:=by
 have hm:Set.MapsTo d.X ↑(d.ve Y) ↑(Y.image d.X):=
  fun _ hx=>(kc.mp hx).2
 rw [kp hm,uq]
 refine kF rfl fun i hi=> ?_
 have he:(d.ve Y).filter (fun x=>d.X x=i)=d.src i:=by
  ext x
  simp only [src,ve,kc]
  exact ⟨fun ⟨h,h'⟩=>⟨h.1,h'⟩,fun ⟨h,e⟩=>⟨⟨h,e.symm ▸ hi⟩,e⟩⟩
 rw [he];rfl
variable {d} {Y:FF CC}
set_option maxHeartbeats 1800000 in
lemma qjx (ht:1<=T) (hk:0< mass P g)
  (hv:d.qM b g) (hy:Y⊆d.U) {R:FF qe} (hr:R⊆d.hits g)
  (hg:∀ r∈R,r.1∈Y∧d.je P T g (d.labels r)):
  (#R:RR)*#P<=mass P g*T^3*(b*(d.ve Y).card):=by
 let A:=R.image d.labels
 have ha:A⊆d.edges g:=wx _ hr
 have hs:Y.image d.X⊆d.rows:=wx _ hy
 have hm:∀ c∈A,c.1∈Y.image d.X:=by
  intro c hc
  obtain ⟨r,hr,rfl⟩:=kg.mp hc
  exact kf _ (hg _ hr).1
 have hl:∑ c∈A,d.sizeX c.1<=b*(d.ve Y).card:=by
  rw [qdY]
  apply qaA (f:=Prod.fst) hm _ _ (fun i hi=>(d.qbh (hs hi)).le)
  exact fun i hi=>(kk.mpr
    (km (ua _ ha))).trans (hv.row i (hs hi))
 have h₀:0<=T:=by linarith
 apply kl _ (ka hl (by positivity))
 rw [kp (s:=R) (t:=A) (f:=d.labels) (fun _ h=>kf _ h),
  uq,wr,uz]
 apply kt
 intro c hc
 have hh:((R.filter fun r=>d.labels r=c).card:RR)<=d.count g c:=by
  unfold count pop
  rw [<-qaS]
  exact kk.mpr (km (ua _ hr))
 apply (kb hh (ke _)).trans
 have he:=ha hc
 obtain ⟨r,hr,rfl⟩:=kg.mp hc
 exact ((hg _ hr).2.compare hk ht he).2.2.1
lemma seen (ht:1<=T) (hk:0< mass P g) (hv:d.qM b g)
  (hy:Y⊆d.U) {M:RR} (hm:0<M)
  (he:2*M*(d.rejects P T g).card<=mass P g)
  {R:FF qe} (hr:R⊆d.hits g) (hr':mass P g<=M*#R)
  (hh:∀ r∈R,r.1∈Y):
  (#P:RR)<=2*M*T^3*b*(d.ve Y).card:=by
 let A:=R\d.rejects P T g
 have h₁:mass P g<=2*M*#A:=by
  have h₂:(#R:RR)<=#A+((d.rejects P T g).card:RR):=by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=R) (t:=d.rejects P T g))
  linarith [ka h₂ hm.le]
 have hu:A⊆R:=uR
 have h₃:=qjx ht hk hv hy (hu.trans hr) (fun r h=>
  ⟨hh _ (hu h),by
    by_contra hn
    exact (mem_sdiff.mp h).2 (kc.mpr ⟨hr (hu h),hn⟩)⟩)
 apply kw _ hk
 linarith only [kb h₁ (ke #P:(0:RR)<=_),
  ka h₃ hm.le]
lemma qjy (hC:qg C) (hc:0<=C) (ht:1<=T) (hb:1<=b)
  (hn:0<#P) (hd:d.U⊆P)
  (hg:∀ g∈G,‖g.u‖=1∧2<=mass P g∧d.Ready P b T g):
  ∑ g∈G,((d.rejects P T g).card:RR)*mass P g*T<=
    96*b*C*L #P*#P^3:=by
 apply kl (b:=∑ g∈G,(4*b*(mass P g)^2+#P*d.cost g))
 ·apply kt
  intro g h
  have hk:0< mass P g:=wp (by norm_num) (hg g h).2.1
  exact qew ht hb hn hd hk (hg g h).2.2.1 (hg g h).2.2.2
 rw [ux,<-uz,<-uz]
 have hl:=jm #P
 have hb':0<=b:=by linarith
 have hu:=fun g hg'=>(hg g hg').1
 have ht₁:=hC.second hc hu (fun g h=>(hg g h).2.1)
 have ht₂:=d.qbE hC hc hd hu
 have hx:=ka ht₁ (show 0<=4*b by positivity)
 have hy:=ka ht₂ (ke #P)
 have hz:=kb hb (show 0<=C*L #P*#P^3 by positivity)
 linarith
end qmg
end qa
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q:RR} {d:ℕ}
variable {S U:FF CC} {G:qb->Prop} {u v:RR}
variable {R:FF qf} {g:qb} {T M b:RR}
structure qr (P:FF CC) (q C:RR):Prop extends qmb #P q C where
 ratio_le:ratio P<=1
 incidences:qg C
lemma qr.toLarge (h:qr P q C):qmb #P q C:=h.1
def factor (q:RR):=exp (300*q)
def qH (P S:FF CC) (q:RR) (g:qb):=
 mass P g<=factor q*mass S g
lemma qr.rare (h:qr P q C) (hr:R⊆all P)
  (hh:∀ z∈R,right z∈S×ˢ S∧¬qH P S q (qma z)):
  (#R:RR)<=(#P:RR)^3:=by
 have hx:=vA hr
 have hb:=h.incidences.second h.const.nonneg (fun g hg=>(hx g hg).1)
  (fun g hg=>(hx g hg).2)
 have hf:0<factor q:=kn _
 have he:=vW hr (G:=R.image qma) (fun _ hz=>kf _ hz)
  (fun _=>P×ˢ P) (fun _=>S×ˢ S)
  (fun _ hz=>(qu.mp (qS (hr hz))).1) (fun _ hz=>(hh _ hz).1)
 simp_rw [jo] at he
 apply kw _ hf
 apply (ka he hf.le).trans
 rw [uz]
 apply kl _ (hb.trans ?_)
 ·apply kt
  intro g hg
  obtain ⟨z,hz,rfl⟩:=kg.mp hg
  rw [sq,wP]
  have hj:factor q*mass S (qma z)<=mass P (qma z):=
    wF (hh _ hz).2
  exact ka hj (by unfold mass;positivity)
 rw [mul_right_comm,h.log]
 apply kb _ (by positivity)
 unfold factor
 have hc:=h.const
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
lemma qk.visible (h:qk S G u v) (hr:qr P q C) (hs:S⊆P):
  qk S (fun g=>G g∧qH P S q g) u (v+#P^3):=by
 apply h.prune
 intro R hR hh
 apply hr.rare (hR.trans (qo (uh hs) _))
 exact fun z hz=>⟨(qu.mp (jp (hR hz))).1,
  fun t=>(hh z hz).2 ⟨(hh z hz).1,t⟩⟩
set_option maxHeartbeats 1800000 in
lemma qk.screen {α β:Type*} [DecidableEq α] [DecidableEq β]
  {d:qmg α β} (h:qk S G u v) (hr:qr P q C)
  (hs:S⊆d.U) (hd:d.U⊆P) (ht:1<=T) (hb:1<=b)
  (hm:0<M) (he:2*M*(96*b*C*L #P)<=T)
  (hrd:∀ z∈all S,G (qma z)->d.Ready P b T (qma z)):
  qk S (fun g=>G g∧2*M*(d.rejects P T g).card<=mass P g)
     u (v+#P^3):=by
 apply h.prune
 intro R hR hh
 have hR':=hR.trans (qo (uh (hs.trans hd)) _)
 have hg (g) (hg:g∈R.image qma):‖g.u‖=1∧2<=mass P g∧d.Ready P b T g:=by
  have he:=vA hR' g hg
  obtain ⟨z,hz,rfl⟩:=kg.mp hg
  exact ⟨he.1,he.2,hrd _ (hR hz) (hh z hz).1⟩
 have h₁:=qmg.qjy hr.incidences hr.const.nonneg ht hb hr.pos hd hg
 have ht':0<T:=by linarith
 apply (vQ hR').trans
 apply kC _ ht'
 rw [wr]
 apply kl (b:=2*M*(∑ g∈R.image qma,
  ((d.rejects P T g).card:RR)*mass P g*T))
 ·rw [uz]
  apply kt
  intro g hg'
  obtain ⟨z,hz,rfl⟩:=kg.mp hg'
  have hh':mass P (qma z)<=2*M*(d.rejects P T (qma z)).card:=
    wF (fun h=>(hh z hz).2 ⟨(hh z hz).1,h⟩)
  rw [sq,<-ks,<-ks]
  gcongr
  ·unfold mass;positivity
 linarith only [ka h₁ hm.le,
  ka he (show (0:RR)<=(#P:RR)^3 by positivity)]
def qaF (S:FF CC) (g:qb):=∃ z∈all S,qma z=g
lemma qk.occurs (h:qk S G u v):
  qk S (fun g=>G g∧qaF S g) u v:=by
 obtain ⟨E,he,hr⟩:=h
 refine ⟨E,he,?_⟩
 intro R hR hb
 exact hr R hR fun z hz hg=>hb z hz
  ⟨hg,z,qo uR _ (hR hz),rfl⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open qa.qd
variable {q y:RR} {d:ℕ}
variable {S U:FF CC} {G:qb->Prop} {u v:RR}
variable {g:qb} {T b:RR}
open scoped Pointwise
variable {α β:Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β] {d:qmg α β} {X:CC->α}
def vg (S:FF CC) (G:qb->Prop):=
 (all S).filter fun z=>G (qma z)∧G (qma (opposite z))
lemma qk.cover (h:qk d.U G u v)
  (he:d.qY P b T (vg d.U G)):
  ∃ A:FF qe,(#A:RR)<=2*u∧d.Cover P b T A 1 (2*v):=by
 obtain ⟨A,F,ha,hf,hr⟩:=h.both
 refine ⟨A,ha,⟨{d.Y},fun _=>vg d.U G,F,by simp,hf,?_,?_⟩⟩
 ·intro y hy
  obtain rfl:=mem_singleton.mp hy
  exact he
 intro z hz
 by_cases ht:z∈F
 ·exact ub _ ht
 exact ue _ (mem_biUnion.mpr
  ⟨d.Y,wB _,kc.mpr ⟨qo uR _ hz,hr z hz ht⟩⟩)
structure jv (P S:FF CC) (X:CC->α) (T:RR):Prop where
 flat:∀ i∈S.image X,((S.image X).card:RR)*(S.filter fun x=>X x=i).card
<=T^16*#P
 qmf:(((S.image X)-(S.image X)).card:RR)<=64*T^80*(S.image X).card
omit [DecidableEq β] in
lemma qld (hd:d.U⊆P) (hu:#P<=2*d.U.card)
  (hp:0<#P) (hn:#P<=4*(d.retain P T).card):
  jv P (d.retain P T) d.X T:=by
 refine ⟨?_,qmg.qeO hd hu hp hn⟩
 intro i hi
 rw [d.qco _ _ _ hi]
 obtain ⟨x,hx,rfl⟩:=kg.mp hi
 exact qmg.qbg hd hx
def js (P S:FF CC) (X:CC->α) (q T:RR) (g:qb):=
 ∀ Y⊆S,mass P g<=factor q*pop (Y×ˢ S) g->
  ((S.image X).card:RR)<=T^22*(Y.image X).card
lemma qgk (ht:2<=T) (hb:b<=T) (hm:factor q<=T)
  (hd:d.U⊆P) (hn:0<#P)
  (hg:0< mass P g) (hv:d.qM b g)
  (he:2*factor q*(d.rejects P T g).card<=mass P g):
  js P (d.retain P T) d.X q T g:=by
 intro Y hy hmass
 have ht':0<T:=by linarith
 have hl:=d.jJ P T
 have hs:=qmg.seen (by linarith:1<=T) hg hv (hy.trans hl)
  (show 0<factor q from kn _) he
  (ua _ (uo (hy.trans hl) hl)) hmass
  (fun _ hr=>(kq.mp (qu.mp hr).1).1)
 have hu:d.width P T*(d.ve Y).card<=(Y.image d.X).card*(T^16*#P):=by
  rw [qmg.qdY,uz,<-ky,<-ur]
  apply kt
  intro i hi
  obtain ⟨x,hx,rfl⟩:=kg.mp hi
  exact qmg.qbg hd (hy hx)
 have ha:(#P:RR)<=T^6*(d.ve Y).card:=by
  apply hs.trans
  apply kb _ (by positivity)
  calc
    _<=2*factor q*T^3*T:=ka hb (by unfold factor;positivity)
    _<=T*T*T^3*T:=by gcongr;unfold factor;positivity
    _=_:=by ring
 apply kC _ (kB.mpr hn:(0:RR) < #P)
 change d.width P T*_<=_
 linarith only [ka ha (d.qaB P T),
  ka hu (show 0<=T^6 by positivity)]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S:FF CC} {G:qb->Prop} {v v':RR}
variable {R:FF qf}
def qlZ (q j:RR):=exp (j*q/10000)
def mesh (q:RR):=exp (qlZ q 22)
def qmf (q:RR):=exp (qlZ q 5)
def qN (q:RR):=exp (qlZ q 16)
def jx (q:RR):=exp (qlZ q 14)
def expense (q:RR) (P:FF CC):=exp (-16*q)*#P^2
def toll (P:FF CC):=(#P:RR)^3
def Limit (P:FF CC) (q v:RR):=v<=exp (26*q)*toll P
lemma qh (q j:RR):0<qlZ q j:=kn _
lemma qaU (q i j:RR):qlZ q (i+j)=qlZ q i*qlZ q j:=by
 unfold qlZ;rw [<-kL];ring_nf
variable {j k:RR}
lemma qmb.qbn (h:qmb N q C):Cap q (q/1000000):=by
 refine ⟨h.posq.le,?_⟩
 rw [show q/1000000=q/2000000+q/2000000 by ring,ui]
 have ht:=uL (q/2000000)
 nlinarith [h.size]
lemma qmb.next (h:qmb N q C) (j:RR):
  10^12*qlZ q j<=qlZ q (j+1):=by
 unfold qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.qj (h:qmb N q C) (hj:j<=k):qlZ q j<=qlZ q k:=
 Real.exp_le_exp.mpr (by gcongr;exact h.posq.le)
lemma qmb.qy (h:qmb N q C) (hj:1<=j):10^12*q<=qlZ q j:=by
 apply kl _ (h.qj hj)
 have:=h.qbn
 unfold qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
lemma qmb.step (h:qmb N q C) (hj:j+1<=k):
  10^12*qlZ q j<=qlZ q k:=(h.next j).trans (h.qj hj)
lemma qmb.vU (h:qmb N q C) (hj:1<=j) (hk:j<=10000):
  Range q (qlZ q j):=by
 have hq:=h.qbn
 constructor
 ·unfold qx qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.ge,h.size,kb hj h.posq.le]
 unfold qlZ
 rw [kK];linarith [kb hk h.posq.le]
lemma qmb.qbN (h:qmb N q C):10000*qx q<=qlZ q 1:=by
 have hq:=h.qbn
 unfold qx qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
lemma qmb.qar (h:qmb N q C):factor q<=qmf q:=by
 unfold qmf factor
 rw [kK]
 linarith [h.ge,h.qy (show (1:RR)<=5 by norm_num)]
lemma qmb.qbk (h:qmb N q C):2<=factor q:=by
 unfold factor
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
lemma qmb.qeW (h:qmb #P q C) (hp:ratio P<=1)
  (hv:Limit P q v) (hv':Limit P q v'):
  (#P:RR)+2*expense q P+Real.sqrt ((distinctDistances P:RR)*(2*v+v'))<=
    exp (-11*q)*#P^2:=by
 have hd:=h.vR hp
 have hn:=h.num
 have hh:2*v+v'<=2*(exp (26*q)*toll P)+exp (26*q)*toll P:=
  kr (ka hv (by norm_num)) hv'
 apply kl (kr uC (Real.sqrt_le_sqrt
  (ka hh (ke _))))
 unfold expense toll
 conv_rhs=>rw [h.card,<-uf,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 simp only [max_def]
 split_ifs <;> linarith [h.size,h.big]
lemma qk.small (h:qk S G (expense q P) v) (hr:qr P q C)
  (hs:S⊆P) (hv:Limit P q v) (hv':Limit P q v')
  {A:FF qe} (ha:A⊆S×ˢ S)
  (hh:∀ R⊆all S,(∀ z∈R,z.1∈A∧z.2∈A∧G (qma z))->(#R:RR)<=v'):
  (#A:RR)<=exp (-11*q)*#P^2:=by
 have hn:0<=v:=by
  obtain ⟨E,_,ht⟩:=h
  simpa using ht ∅ (zA _) (by simp)
 apply (h.test hs ha hh).trans
 apply kl _ (hr.qeW hr.ratio_le hv hv')
 have:0<=expense q P:=by unfold expense;positivity
 gcongr <;> linarith
lemma qmb.qaW (h:qmb #P q C):Limit P q (toll P):=by
 apply ug (by unfold toll;positivity)
 apply Real.one_le_exp_iff.mpr
 linarith [h.ge]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q:RR} {N d:ℕ}
variable {U:FF CC} {G G':qb->Prop} {v:RR}
variable {g:qb} {b:RR}
open scoped Pointwise
variable {α β:Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β] {d:qmg α β} {E:FF CC} {X:CC->α}
lemma qmb.qjg (h:qmb N q C) (hb:Cap b (qlZ q 3)):
  2*factor q*(96*b*C*L N)<=qmf q:=by
 have hc:=h.const
 rw [h.log,qmf,factor]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge,h.size,h.qy (show (1:RR)<=3 by norm_num),
  h.step (show (3:RR)+1<=5 by norm_num)]
lemma qmb.qlc (h:qmb #P q C) (hb:Cap b (qlZ q 3)):
  Limit P q (1*(304*b^3*C*L #P*#P^3)/qmf q):=by
 have hn:=h.num
 have hc:=h.const
 rw [h.log,Limit,toll,qmf]
 conv_rhs=>rw [h.card,<-uf,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge,h.size,h.qy (show (1:RR)<=3 by norm_num),
  h.step (show (3:RR)+1<=5 by norm_num)]
lemma qk.poor (h:qk d.U G (expense q P) v) (hr:qr P q C)
  (hd:d.U⊆P) (hv:Limit P q v) (hb:Cap b (qlZ q 3)) (hb':1<=b)
  (he:d.qY P b (qmf q) (vg d.U G)):
  ((d.poor P (qmf q)).card:RR)<=exp (-11*q)*#P^2:=by
 obtain ⟨A,ha,hcov⟩:=h.cover he
 apply (hcov.qej hr.incidences hr.const.nonneg
  (by linarith [hr.qbk,hr.qar]) hb' hr.pos hd).trans
 exact (kr (kr uC ha) uC).trans
  (hr.qeW hr.ratio_le hv (hr.qlc hb))
set_option maxHeartbeats 1800000 in
lemma qk.retain (h:qk d.U G (expense q P) v) (hr:qr P q C)
  (hd:d.U⊆P) (hv:Limit P q v) (hb:Cap b (qlZ q 3)) (hb':1<=b)
  (he:d.qY P b (qmf q) (vg d.U G))
  (hu:#P<=2*d.U.card):
  ((d.U\d.retain P (qmf q)).card:RR)<=exp (-10*q)*#P∧
  jv P (d.retain P (qmf q)) d.X (qmf q):=by
 have hp:=h.poor hr hd hv hb hb' he
 have hl:=kk (α:=RR) |>.mpr (d.qeA P (qmf q))
 push_cast at hl
 have hn:=kB (α:=RR) |>.mpr hr.pos
 have hu':(#P:RR)<=2*d.U.card:=by exact_mod_cast hu
 have ht:((d.U\d.retain P (qmf q)).card:RR)<=exp (-10*q)*#P:=by
  have hh:8*exp (-11*q)<=exp (-10*q):=by ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [hr.size]
  apply kC _ hn
  linarith only [ka hu'
    (ke (d.U\d.retain P (qmf q)).card:(0:RR)<=_),
    hl,hp,kb hh (uV (#P:RR))]
 refine ⟨ht,qld hd hu hr.pos ?_⟩
 have hh:4*exp (-10*q)<=1:=by
  rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [hr.size]
 rw [uW (d.jJ _ _),
  wJ (km (d.jJ _ _))] at ht
 have ht':(#P:RR)<=4*(d.retain P (qmf q)).card:=by
  linarith [kb hh hn.le]
 exact_mod_cast ht'
set_option maxHeartbeats 1800000 in
lemma qk.uniform (h:qk d.U G (expense q P) v) (hr:qr P q C)
  (hd:d.U⊆P) (hv:Limit P q v) (hb:Cap b (qlZ q 3)) (hb':1<=b)
  (he:d.qY P b (qmf q) (vg d.U G))
  (hu:#P<=2*d.U.card)
  (hready:∀ z∈all d.U,G (qma z)->d.Ready P b (qmf q) (qma z)):
  ∃ E⊆d.U,((d.U\E).card:RR)<=exp (-10*q)*#P∧jv P E d.X (qmf q)∧
    ∃ G':qb->Prop,(∀ g,G' g->G g∧js P E d.X q (qmf q) g∧
      qH P E q g)∧qk E G' (expense q P) (v+2*toll P):=by
 obtain ⟨hl,hm⟩:=h.retain hr hd hv hb hb' he hu
 have ht:2<=qmf q:=hr.qbk.trans hr.qar
 have hm':b<=qmf q:=hb.out (hr.qj (by norm_num))
 have hx:=((h.screen hr Subset.rfl hd (by linarith) hb' (kn _)
  (hr.qjg hb) hready).occurs.mono (d.jJ P (qmf q)) (fun _ hg=>hg)
    uC uC).visible hr ((d.jJ _ _).trans hd)
 rw [show v+#P^3+#P^3=v+2*toll P by unfold toll;ring] at hx
 refine ⟨_,d.jJ P (qmf q),hl,hm,_,?_,hx⟩
 rintro g ⟨⟨⟨hg,he⟩,z,hz,rfl⟩,hh⟩
 have hk:=qaT (qo (uh hd) _ hz)
 exact ⟨hg,qgk ht hm' hr.qar hd hr.pos (kB.mpr (by omega))
  (hready z hz hg).1 he,hh⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {S:FF CC} {G:qb->Prop}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {I:FF ι} {x:CC}
variable {w:ι->ι->CC} {B:RR}
def Size (q:RR) (ι:Type*) [Fintype ι]:=Cap (kd ι) (q/10000)
lemma Size.sub (h:Size q ι) (I:FF ι):Cap #I (q/10000):=
 ⟨ke _,(kk.mpr (wZ I)).trans (Cap.le h)⟩
lemma Size.pow (h:Size q ι) (hl:qmb N q C) (I:FF ι)
  {x:RR} (hx:0<=x) (hx':x<=10^24):Cap (x^#I) (qlZ q 2):=by
 have hn:=h.sub I
 apply ((Cap.small hx hx').pow #I).mono
 unfold qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hl.size]
lemma Size.power (h:Size q ι) (_hl:qmb N q C) (I:FF ι) (j:RR):
  Cap (exp (qlZ q j)^#I) (qlZ q (j+1)):=by
 have hn:=h.sub I
 apply ((Cap.unit _).pow #I).mono
 unfold qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith
lemma qmb.qgY (h:qmb N q C) (hs:Size q ι) (I:FF ι):
  kd ι*(3^#I*qN q)*(2*exp (qlZ q 1))<=mesh q:=by
 have hm:=hs.pow h I (by norm_num:(0:RR)<=3) (by norm_num)
 unfold Size at hs
 unfold qN mesh
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size,h.qy (show (1:RR)<=1 by norm_num),
  h.qj (show (1:RR)<=2 by norm_num),h.qj (show (2:RR)<=16 by norm_num),
  h.step (show (16:RR)+1<=22 by norm_num)]
lemma qmb.qgZ (h:qmb N q C):
  2*(2*exp (qlZ q 1))+4<=exp (qlZ q (3/2)):=by
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);rw [max_def]
 have ht:1000*qlZ q 1<=qlZ q (3/2):=by
  unfold qlZ;((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 split <;> linarith [h.size,h.qy (show (1:RR)<=1 by norm_num)]
lemma Size.qbQ (h:Size q ι) (hl:qmb N q C) {j:RR} (hj:1<=j):
  Cap (qB (ι×Bool) ⌈exp (qlZ q j)⌉₊) (qlZ q (j+3/2)):=by
 have ha:=(Cap.unit (qlZ q j)).ceil (qh _ _).le
 have hb:Cap (2*(⌈exp (qlZ q j)⌉₊:RR)+1) (2*qlZ q j):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [hl.size,hl.qy hj]
 rw [qB,zR,zS]
 apply (hb.pow _).mono
 push_cast
 unfold qlZ Size at*
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hl.size]
lemma Frame.count (hf:Frame a S I G B (mesh q) w)
  (h:qmb N q C) (hs:Size q ι):
  Cap ((vy ι).data S (samples a w) (samples a w)).rows.card (qlZ q (24+3/2)):=by
 have hh:=hs.qbQ h (show (1:RR)<=24 by norm_num)
 refine ⟨ke _,kl (jz ?_) hh.le⟩
 intro t ht s hs' j
 obtain ⟨x,hx,rfl⟩:=kg.mp ht
 obtain ⟨y,hy,rfl⟩:=kg.mp hs'
 apply kl ((vy ι).gap _ _ j)
 apply kl _ (wf _)
 have hu:‖samples a w x-samples a w y‖<=(mesh q)^#I:=
  (ko (by unfold mesh;positivity)).mpr
    fun k=>(jj a (w k) hx hy).trans (hf.size k)
 apply (kr hu uC).trans
 have he:Cap ((mesh q)^#I) (qlZ q 23):=by
  convert hs.power h I 22 using 1
  all_goals norm_num [mesh]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_left (qh _ _).le]
 linarith [h.qy (show (1:RR)<=23 by norm_num),h.step (show (23:RR)+1<=24 by norm_num),h.size]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q:RR} {d:ℕ}
variable {S:FF CC} {G G':qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {b:ι->CC} {I:FF ι} {i:ι} {g:qb}
variable {w:ι->ι->CC}
variable {m:ℕ}
def labelsOf (a:ι->qc P) (w:ι->ι->CC):=
 (vy ι).cell ∘ samples a w
set_option maxHeartbeats 1800000 in
lemma Frame.uniform (hf:Frame a S I G (qN q) (mesh q) w)
  (h:qr P q C) (hs:Size q ι) (ha:qp P q a S G)
  (hu:#P<=2*#S) (hv:Limit P q v) (hg:qk S G (expense q P) v):
  ∃ E⊆S,((S\E).card:RR)<=exp (-10*q)*#P∧jv P E (labelsOf a w) (qmf q)∧
    ∃ G':qb->Prop,(∀ g,G' g->G g∧js P E (labelsOf a w) q (qmf q) g∧
      qH P E q g)∧qk E G' (expense q P) (v+2*toll P):=by
 let d:=(vy ι).data S (samples a w) (samples a w)
 let m:=⌈exp (qlZ q (3/2))⌉₊
 let b:=qB (ι×Bool) m
 let J:=exp (qlZ q 1)
 have hb:Cap b (qlZ q 3):=
  (hs.qbQ h.toLarge (show (1:RR)<=3/2 by norm_num)).mono
    (h.qj (by norm_num))
 have he:=hf.count h.toLarge hs
 have hk:b*d.rows.card*qmf q<=qmh q^2:=by
  unfold qmh qmf
  rw [<-uf]
  change Cap (d.rows.card:RR) (qlZ q (24+3/2)) at he
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  have h₁:qlZ q (24+3/2)*100<=exp (8*q):=by
    unfold qlZ
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
  linarith [h.qj (show (3:RR)<=24+3/2 by norm_num),
    h.qj (show (5:RR)<=24+3/2 by norm_num),qh q 3]
 have hh (g) (hg:G g) (i):‖(a i).slope g‖<=J∧1<=‖(a i).slope g‖*J:=by
  have hj:exp (1000*qx q)<=J:=by
    apply kK.mpr
    linarith [h.qbN,ji h.size (wE (qx q)),h.ge]
  exact ⟨(ha.band _ hg i).1.trans hj,(ha.band _ hg i).2.trans
    (ka hj (kh _))⟩
 have hj:1<=J:=one_le_exp_iff.mpr (qh ..).le
 obtain ⟨F,hF⟩:=hf.actions ha.sub (kn _) hj hh (h.qgY hs _)
 have hm:2*(2*J)+4<=m:=h.qgZ.trans (wf _)
 have h₀ (g) (hg:G g):=hk.trans (ha.mid g hg).2.1
 have hr (z) (hz:z∈all S) (hgz:G (qma z)):
    d.Ready P b (qmf q) (qma z):=
  ⟨(hF z hz hgz).1.valence (m:=m) (vy ι) (by linarith only [hm]),h₀ _ hgz⟩
 have hq:d.qY P b (qmf q) (vg S G):=by
  refine Axes.qbR (S:=vg S G) (z:=samples a w) (w:=samples a w)
    (ki _ _) F
    (fun z hz=>hF z (kc.mp hz).1 (kc.mp hz).2.1) (vy ι) hm ?_
  intro z hz g hg
  obtain ⟨_,h₁,h₂⟩:=kc.mp hz
  rcases mem_insert.mp hg with rfl|ht
  ·exact h₀ _ h₁
  rw [mem_singleton.mp ht]
  exact h₀ _ h₂
 exact hg.uniform (d:=d) h ha.sub hv hb (qaq _ _) hq hu hr
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {S:FF CC} {G:qb->Prop}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {b:ι->CC} {I:FF ι} {x:CC}
variable {w:ι->ι->CC} {B:RR}
variable {m:ℕ}
def jK {α:Type*} [Sub α] (X:CC->α) (z:CC->CC):=
 ∀ x y s t:CC,X x-X y=X s-X t->‖(z x-z y)-(z s-z t)‖<=1
lemma qcO {V κ:Type*} [NormedAddCommGroup V] (e:Axes V κ)
  {x y s t:V} (h:e.cell x-e.cell y=e.cell s-e.cell t):
  ‖(x-y)-(s-t)‖<=4:=by
 apply kl (e.norm _ 2 (by norm_num) ?_) (by norm_num)
 intro j
 have hj:=congrFun h j
 simp only [uA,Axes.cell] at hj
 have ht:=congrArg (fun m:ℤ=>(m:RR)) hj
 push_cast at ht
 simp only [uK,kO]
 constructor <;> linarith [kA (e.coord j y),uu (e.coord j y),
  kA (e.coord j x),uu (e.coord j x),
  kA (e.coord j s),uu (e.coord j s),
  kA (e.coord j t),uu (e.coord j t)]
set_option maxHeartbeats 1800000 in
lemma Frame.accurate (hf:Frame a S I G B (mesh q) w) (h:qmb N q C)
  (hs:Size q ι) (hb:b∈rows I) (hu:osc a S b<=exp (qlZ q 20)):
  jK (labelsOf a w) (qmc a b):=by
 obtain ⟨c,_,hc,he⟩:=hf.expand _ hb
 have ht:kd ι*‖c‖*4<=1:=by
  have ht:kd ι*(3^#I*osc a S b)*4<=mesh q:=by
    have h₁:=hs.pow h I (by norm_num:(0:RR)<=3) (by norm_num)
    have h₂:Cap (osc a S b) (qlZ q 20):=⟨qv ..,hu⟩
    unfold Size at hs
    unfold mesh
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    linarith [h.size,h.qy (show (1:RR)<=2 by norm_num),
      h.qj (show (2:RR)<=20 by norm_num),h.step (show (20:RR)+1<=22 by norm_num)]
  apply kw _ (show 0< mesh q from kn _)
  linarith only [ka he (ke (kd ι):(0:RR)<=_),ht]
 intro x y s t hx
 have hm:‖(samples a w x-samples a w y)-(samples a w s-samples a w t)‖<=4:=
  qcO (vy ι) hx
 unfold vN at hc
 simp only [hc,<-wU]
 exact (qdi ..).trans ((ka hm (by positivity)).trans ht)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open qa.qd
variable {q p y:RR} {d:ℕ}
variable {S:FF CC}
variable {g:qb} {T b:RR}
open scoped Pointwise
variable {α β:Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β] {d:qmg α β} {E:FF CC} {X:CC->α}
def squares (z:CC->CC):=Axes.plane.cell ∘ z
def occupied (S:FF CC) (z:CC->CC):=((S.image (squares z)).card:RR)
set_option maxHeartbeats 1800000 in
lemma jv.project (hh:jv P E X T) (h:jK X z)
  (hy:S⊆E) (F:CC->β) (hf:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=2):
  occupied E z*(S.image X).card<=
    64*T^80*(E.image X).card*((S.image F).card:RR)*121:=by
 obtain ⟨A,ha,h₁,hi⟩:=vq E (squares z)
 obtain ⟨B,hb,h₂,hj⟩:=vq S X
 let p:qe->α×β:=fun r=>(X r.1-X r.2,F r.2)
 let D:=(E.image X-E.image X)×ˢ (S.image F)
 have hu (r) (hr:r∈A×ˢ B):p r∈D:=by
  obtain ⟨hx,hy'⟩:=kq.mp hr
  exact kq.mpr ⟨wS (kf X (ha hx))
    (kf X (hy (hb hy'))),kf F (hb hy')⟩
 unfold occupied
 rw [<-h₁,<-h₂,<-ul,<-ud]
 apply kl (b:=(#D:RR)*121)
 ·apply fibers hu
  intro d _
  let Z:=(A×ˢ B).filter fun r=>p r=d
  have hf' (r) (hr:r∈Z) (s) (hs:s∈Z):
      X r.1-X r.2=X s.1-X s.2∧F r.2=F s.2:=
    Prod.mk.inj ((kc.mp hr).2.trans (kc.mp hs).2.symm:p r=p s)
  have he:Set.InjOn (Axes.plane.cell ∘ (fun r:qe=>z r.1)) ↑Z:=by
    intro r hr s hs he
    obtain ⟨hx,hy'⟩:=kq.mp (kc.mp hr).1
    obtain ⟨hx',hy''⟩:=kq.mp (kc.mp hs).1
    have e:=hi hx hx' he
    have hh:=(hf' _ hr _ hs).1
    rw [e] at hh
    exact Prod.ext e (hj hy' hy'' (sub_right_injective hh))
  rw [<-card_image_iff.mpr he]
  apply qbc
  intro r hr s hs
  obtain ⟨h₁,h₂⟩:=hf' _ hr _ hs
  have h₃:=hf _ (hb (kq.mp (kc.mp hr).1).2)
    _ (hb (kq.mp (kc.mp hs).1).2) h₂
  have h₄:=h _ _ _ _ h₁
  have ht:z r.1-z s.1=(z r.1-z r.2-(z s.1-z s.2))+(z r.2-z s.2):=by abel
  rw [ht]
  exact (uU ..).trans (by linarith)
 unfold D
 rw [ud,ul]
 gcongr
 exact hh.qmf
lemma js.count (hh:jv P E X T) (he:E.Nonempty)
  (ht:1<=T) (h:jK X z) (hg:js P E X q T g)
  (hy:S⊆E) (hm:mass P g<=factor q*pop (S×ˢ E) g)
  (F:CC->β) (hf:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=2):
  occupied E z<=7744*T^102*(S.image F).card:=by
 have hx:(0:RR) < (E.image X).card:=kB.mpr (card_pos.mpr (he.image _))
 have h₁:=hg S hy hm
 have h₂:=hh.project h hy F hf
 have h₃:0<=occupied E z:=ke _
 apply kC _ hx
 linarith only [ka h₁ h₃,
  ka h₂ (show 0<=T^22 by positivity)]
lemma js.initial (hh:jv P E X T) (he:E.Nonempty)
  (ht:1<=T) (h:jK X z) (hg:js P E X q T g)
  (hy:S⊆E) (hm:mass P g<=factor q*pop (S×ˢ E) g)
  (hf:∀ x∈S,∀ y∈S,‖z x-z y‖<=2):
  occupied E z<=7744*T^102:=by
 apply (hg.count hh he ht h hy hm (fun _=>()) (fun _ hx _ hy _=>hf _ hx _ hy)).trans
 apply mul_le_of_le_one_right (by positivity)
 exact_mod_cast (wZ (S.image fun _=>()))
lemma js.step {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC}
  (hh:jv P E X T) (he:E.Nonempty) (hp:E⊆P)
  (ht:1<=T) (h:jK X (qmc a (moved a g f))) (hg:js P E X q T g)
  (hv:qH P E q g):
  occupied E (qmc a (moved a g f))<=7744*T^102*occupied E (qmc a f):=by
 let S:=domain E g
 have hs:S⊆E:=ki _ _
 have hx (x) (hx:x∈S):g.act x∈E:=(kc.mp hx).2
 have hj (x) (hx':x∈S):(x,g.act x)∈qi (P×ˢ P) g:=
  qu.mpr ⟨kq.mpr ⟨hp (hs hx'),hp (hx _ hx')⟩,rfl⟩
 have heq:qi (S×ˢ E) g=qi (E×ˢ E) g:=by
  ext t
  simp only [qu,kq,S,domain,kc]
  grind
 have hm:mass P g<=factor q*pop (S×ˢ E) g:=by
  rw [qH,<-jo E] at hv
  unfold pop;rw [heq];exact hv
 apply (hg.count hh he ht h hs hm (squares (qmc a f) ∘ g.act) ?_).trans
 ·apply ka _ (by positivity)
  apply kk.mpr
  rw [<-image_image]
  exact km (wx _ (image_subset_iff.mpr hx))
 intro x hx' y hy' hxy
 have hu:=qaI (a:=a) (f:=f) (hj x hx') (hj y hy')
 exact hu ▸ Axes.plane.near hxy
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {δ:RR}
open qa.qd
variable {p y:RR}
variable {S U:FF CC} {u:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {α:Type*}
set_option maxHeartbeats 1800000 in
lemma qjT (A:FF α) (f:α->ι->CC) (I:FF ι)
  (hf:∀ x∈A,f x∈rows I):
  ∃ B⊆A,#B<=#I∧
    ∀ (t:ι->CC) (r:RR),0<=r->(∀ x∈B,‖f x ⬝ᵥ t‖<=r)->
      ∀ x∈A,‖f x ⬝ᵥ t‖<=3^#I*r:=by
 induction I using wk generalizing f with
 | empty=>
  refine ⟨∅,zA _,uC,?_⟩
  intro t r hr _ x hx
  simp [vF (hf x hx),hr]
 | @insert i I hi ih=>
  rw [uF hi]
  rcases uO A with he|hn
  ·subst A;exact ⟨∅,Subset.rfl,by simp,by simp⟩
  obtain ⟨p,hp,hm⟩:=A.exists_max_image (fun x=> ‖f x i‖) hn
  let c:=fun x=>f x i/f p i
  have hb (x) (hx:x∈A):‖c x‖<=1:=by
    unfold c;rw [wc]
    exact div_le_one_of_le₀ (hm x hx) (kh _)
  let g:=fun x=>f x-c x • f p
  have hg (x) (hx:x∈A):g x∈rows I:=by
    apply vr ((rows _).sub_mem (hf _ hx) ((rows _).smul_mem _ (hf _ hp)))
    by_cases he:f p i=0
    · have h₀:f x i=0:=norm_le_zero_iff.mp (by simpa [he] using hm x hx)
      simp [he,h₀]
    simp [c,uH _ he]
  obtain ⟨B,hB,hk,ht⟩:=ih g hg
  refine ⟨insert p B,insert_subset hp hB,(zF _ _).trans (by omega),?_⟩
  intro t r hr hs x hx
  have h₁:‖f p ⬝ᵥ t‖<=r:=hs p (uQ ..)
  have h₂ (y) (hy:y∈A):‖(c y • f p) ⬝ᵥ t‖<=r:=by
    rw [smul_dotProduct,wO]
    exact (wd (kh _) (hb y hy)).trans h₁
  have h₃:∀ y∈B,‖g y ⬝ᵥ t‖<=r+r:=by
    intro y hy
    unfold g;rw [sub_dotProduct]
    exact ut (hs y (mem_insert_of_mem hy)) (h₂ y (hB hy))
  have hu:=ht t (r+r) (by positivity) h₃ x hx
  have he:f x ⬝ᵥ t=g x ⬝ᵥ t+(c x • f p) ⬝ᵥ t:=by
    unfold g;rw [sub_dotProduct,wo]
  rw [he,zr]
  exact (uU ..).trans (by
    linarith only [hu,h₂ _ hx,ug hr
      (kJ (by norm_num:(1:RR)<=3) (n:=#I))])
lemma qcr (a:ι->qc P) (A:FF (ι->CC)) (I:FF ι)
  (hf:∀ x∈A,x∈rows I):
  ∃ B⊆A,#B<=#I∧
    ∀ (x y:CC) (r:RR),0<=r->(∀ f∈B,‖qmc a f x-qmc a f y‖<=r)->
      ∀ f∈A,‖qmc a f x-qmc a f y‖<=3^#I*r:=by
 obtain ⟨B,hb,hc,ht⟩:=qjT A id I hf
 refine ⟨B,hb,hc,?_⟩
 intro x y
 simp only [qmc,<-wU]
 exact ht _
def jM (a:ι->qc P) (S:FF CC) (δ u:RR) (f:ι->CC):=
 ∃ U⊆S,((S\U).card:RR)<=δ∧osc a U f<=u
lemma qfZ (A:FF (ι->CC)) (hd:0<=δ) (hu:0<=u)
  (hA:∀ f∈A,f∈rows I∧jM a S δ u f):
  ∃ U⊆S,((S\U).card:RR)<=#I*δ∧∀ f∈A,osc a U f<=3^#I*u:=by
 obtain ⟨B,hb,hk,ht⟩:=qcr a A I (fun _ hf=>(hA _ hf).1)
 choose! V hv hd' hu' using fun f hf=>(show jM a S δ u f from (hA f (hb hf)).2)
 let U:=S\B.biUnion fun f=>S\V f
 have hs:U⊆S:=uR
 have hp (f) (hf:f∈B):U⊆V f:=by
  intro x hx
  obtain ⟨hx,he⟩:=mem_sdiff.mp hx
  exact by_contra fun he'=>he (mem_biUnion.mpr ⟨f,hf,mem_sdiff.mpr ⟨hx,he'⟩⟩)
 refine ⟨U,hs,?_,?_⟩
 ·have hh:S\U⊆B.biUnion (fun f=>S\V f):=by
    intro x hx
    obtain ⟨hx,he⟩:=mem_sdiff.mp hx
    exact by_contra fun he'=>he (mem_sdiff.mpr ⟨hx,he'⟩)
  exact (kk.mpr (km hh)).trans ((qcA _ _ hd').trans
    (kb (kk.mpr hk) hd))
 intro f hf
 apply jR (by positivity)
 intro x hx y hy
 exact ht x y u hu (fun b h=>(jj _ _ (hp b h hx) (hp b h hy)).trans (hu' b h)) _ hf
lemma combine (A:(ι->CC)->Prop) (hd:0<=δ) (hu:0<=u)
  (hA:∀ f,A f->f∈rows I∧jM a S δ u f):
  ∃ U⊆S,((S\U).card:RR)<=#I*δ∧∀ f,A f->osc a U f<=3^#I*u:=by
 let D:=S.powerset.filter fun U=>((S\U).card:RR)<=#I*δ
 by_contra! h
 have he (U) (hU:U∈D):∃ f,A f∧3^#I*u<osc a U f:=by
  obtain ⟨hs,hk⟩:=kc.mp hU
  exact h U (mem_powerset.mp hs) hk
 choose! f hf hh using he
 have hb (b) (hb:b∈D.image f):A b:=by
  obtain ⟨U,hU,rfl⟩:=kg.mp hb
  exact hf U hU
 obtain ⟨U,hU,h₁,h₂⟩:=qfZ _ hd hu (fun b h=>hA _ (hb b h))
 have ht:U∈D:=kc.mpr ⟨mem_powerset.mpr hU,h₁⟩
 exact (hh U ht).not_ge (h₂ _ (kf f ht))
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {u:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {D B:RR}
variable {E:FF CC} {A:FF qb} {j:ℕ}
def words (a:ι->qc P) (A:FF qb) (f:ι->CC):
  ℕ->FF (ι->CC)
 | 0=> {f}
 | j+1=>words a A f j∪A.biUnion fun g=>(words a A f j).image (moved a g)
lemma qfk (a:ι->qc P) (A:FF qb) (f:ι->CC) (j:ℕ):
  f∈words a A f j:=by
 induction j with
 | zero=>simp [words]
 | succ j ih=>rw [words];exact ub _ ih
lemma jC:b∈words a A f (j+1)<->
  b∈words a A f j∨∃ g∈A,∃ u∈words a A f j,moved a g u=b:=by
 simp only [words,mem_union,mem_biUnion,kg]
lemma vL (hf:f∈rows I) (hb:b∈words a A f j):b∈rows I:=by
 induction j generalizing b with
 | zero=>simp [words] at hb;exact hb.symm ▸ hf
 | succ j ih=>
  rcases jC.mp hb with h|⟨g,_,t,ht,rfl⟩
  ·exact ih h
  exact qcq (ih ht)
omit [Fintype ι] in
lemma qil (a:ι->qc P) (g k:qb) (i:ι) (f:ι->CC):
  moved a k (residual a g i f)=residual a g i (moved a k f):=by
 ext1 j
 simp only [moved,residual,uA,un,uw]
 ring
lemma qll (hb:b∈words a A (residual a g i f) j):
  ∃ u∈words a A f j,residual a g i u=b:=by
 induction j generalizing b with
 | zero=>
  simp only [words,uE] at hb ⊢
  exact ⟨f,rfl,hb.symm⟩
 | succ j ih=>
  rcases jC.mp hb with h|⟨k,hk,t,ht,rfl⟩
  · obtain ⟨u,hu,rfl⟩:=ih h
    exact ⟨u,jC.mpr (.inl hu),rfl⟩
  obtain ⟨u,hu,rfl⟩:=ih ht
  exact ⟨moved a k u,jC.mpr (.inr ⟨k,hk,u,hu,rfl⟩),(qil ..).symm⟩
variable {α:Type*} {F:CC->α}
def jN (a:ι->qc P) (E:FF CC) (A:FF qb) (F:CC->α)
  (f:ι->CC) (j:ℕ) (D:RR):=
 ∀ b∈words a A f j,∀ x∈E,∀ y∈E,F x=F y->‖qmc a b x-qmc a b y‖<=D
lemma jN.residual (h:jN a E A F f (j+1) D) (hg:g∈A)
  (hi:‖(a i).slope g‖<=B):
  jN a E A F (Scale.residual a g i f) j ((1+B)*D):=by
 intro b hb x hx y hy he
 obtain ⟨u,hu,rfl⟩:=qll hb
 have h₁:=h _ (jC.mpr (.inl hu)) _ hx _ hy he
 have h₂:=h _ (jC.mpr (.inr ⟨g,hg,u,hu,rfl⟩)) _ hx _ hy he
 rw [Scale.residual,vl,vl,jg,jg,wX,<-wb,
  uN,uG]
 exact ut h₂ ((us ..).le.trans (kP hi h₁ (kh _)
  ((kh _).trans hi)))
set_option maxHeartbeats 1800000 in
lemma qkS (h:qmb N q C) (hs:Size q ι) (hf:f∈rows I)
  (hh:∀ b∈words a A f #I,Cap (occupied E (qmc a b)) (qlZ q 8)):
  ∃ (B:FF (ι->CC)) (F:CC->B-> Label),Cap (E.image F).card (qlZ q 9)∧
    jN a E A F f #I (3^#I*2):=by
 obtain ⟨B,hB,hk,ht⟩:=qcr a _ I (fun b hb=>vL hf
  (show b∈words a A f #I from hb))
 let X:=fun b:B=>squares (qmc a b.val)
 let F:=fun x b=>X b x
 refine ⟨B,F,?_,?_⟩
 ·have hu:E.image F⊆Fintype.piFinset (fun b:B=>E.image (X b)):=by
    intro t ht
    obtain ⟨x,hx,rfl⟩:=kg.mp ht
    exact Fintype.mem_piFinset.mpr fun i=>kf _ hx
  refine ⟨ke _,(kk.mpr (km hu)).trans ?_⟩
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply kl (b:=∏ _b:B,exp (qlZ q 8))
  ·exact prod_le_prod (fun _ _=>ke _)
      (fun b _=>(hh _ (hB b.property)).le)
  rw [prod_const,wn,uS]
  apply (uT (one_le_exp_iff.mpr (qh _ _).le) hk).trans
  exact (hs.power h I 8).out (h.qj (by norm_num))
 intro b hb x _ y _ he
 exact ht _ _ 2 (by norm_num) (fun u hu=>Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S:FF CC} {G:qb->Prop} {u:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb}
variable {w:ι->ι->CC} {B:RR}
variable {E:FF CC} {A:FF qb} {j:ℕ}
lemma Band.relax {c:CC} (hb:Band q c) (h:qmb N q C):
  ‖c‖<=exp (qlZ q 1)∧1<=‖c‖*exp (qlZ q 1):=by
 have hu:exp (1000*qx q)<=exp (qlZ q 1):=by
  apply kK.mpr
  linarith [h.qbN,qh q 1]
 exact ⟨hb.1.trans hu,hb.2.trans (ka hu (kh _))⟩
set_option maxHeartbeats 1800000 in
lemma jS.bound (hb:jS a S I G (qN q)) (h:qmb N q C)
  (hh:∀ i,Band q ((a i).slope g)) (hg:G g) (hf:f∈rows I):
  osc a S (moved a g f)<=exp (qlZ q 17)*osc a S f:=by
 rcases uO I with he|⟨i,_⟩
 ·subst I
  obtain rfl:=vF hf
  have h₀:moved a g 0=0:=by ext1;simp [moved]
  simp [h₀,osc]
 have hr:=hb _ hg _ hf i
 have hl:=qv a S f
 have he:osc a S (moved a g f)<=osc a S (residual a g i f)+
    ‖(a i).slope g‖*osc a S f:=by
  rw [<-qP]
  unfold osc residual
  rw [uK]
  exact kl (by rw [wo]) (uU
    (onPairs a S (moved a g f)-onPairs a S ((a i).slope g • f)) (onPairs a S ((a i).slope g • f)))
 apply (he.trans (kr hr
  (kb ((hh i).relax h).1 hl))).trans
 rw [<-uN]
 apply kb _ hl
 unfold qN
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_left (h.qj (by norm_num))]
 linarith [h.step (show (16:RR)+1<=17 by norm_num),h.qy (show (1:RR)<=16 by norm_num),
  h.size]
lemma qfj {F:(ι->CC)->RR} {j:ℕ} (hk:1<=B)
  (hb:b∈words a A f j) (hn:∀ c,0<=F c)
  (he:∀ g∈A,∀ c∈words a A f j,F (moved a g c)<=B*F c):
  F b<=B^j*F f:=by
 induction j generalizing b with
 | zero=>simp [words] at hb;simp [hb]
 | succ j ih=>
  rw [wN,ks]
  have ht (u) (hu:u∈words a A f j):=
    ih hu fun g hg c hc=>he g hg c (jC.mpr (Or.inl hc))
  rcases jC.mp hb with h|⟨g,hg,c,hc,rfl⟩
  ·exact (ug (hn b) hk).trans
      (ka (ht b h) (by linarith))
  exact (he _ hg _ (jC.mpr (Or.inl hc))).trans
    (ka (ht _ hc) (by linarith))
lemma qmb.qbS (h:qmb N q C):
  7744*qmf q^102<=exp (qlZ q 6):=by
 unfold qmf
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size,h.qy (show (1:RR)<=5 by norm_num),
  h.step (show (5:RR)+1<=6 by norm_num)]
set_option maxHeartbeats 1800000 in
lemma Frame.tracked (hw:Frame a S I G (qN q) (mesh q) w)
  (hb:jS a S I G (qN q)) (h:qmb N q C) (hs:Size q ι)
  (ha:qp P q a S G)
  (he:E.Nonempty) (hu:E⊆S) (hd:jv P E (labelsOf a w) (qmf q))
  (hg:∀ g∈A,G g∧js P E (labelsOf a w) q (qmf q) g∧qH P E q g)
  (hf:f∈rows I) (h₁:osc a S f<=exp (qlZ q 19))
  (h₂:occupied E (qmc a f)<=exp (qlZ q 6)):
  ∃ (B:FF (ι->CC)) (F:CC->B-> Label),Cap (E.image F).card (qlZ q 9)∧
    jN a E A F f #I (3^#I*2):=by
 have hc:1<=qmf q:=one_le_exp_iff.mpr (qh ..).le
 have hz:1<=exp (qlZ q 6):=one_le_exp_iff.mpr (qh ..).le
 have hn (b):0<=occupied E (qmc a b):=ke _
 apply qkS h hs hf
 intro b ht
 refine ⟨hn _,?_⟩
 apply (qfj (F:=fun b=>occupied E (qmc a b)) hz ht hn ?_).trans
 ·have hp:=hs.power h I 6
  have hh:Cap (occupied E (qmc a f)) (qlZ q 6):=⟨hn _,h₂⟩
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qj (show (6:RR)<=6+1 by norm_num),
    h.step (show (6:RR)+1+1<=8 by norm_num),qh q 6]
 intro g hg' c hx
 have hy:=(hb.bound h (ha.band _ (hg _ hg').1) (hg _ hg').1 (vL hf hx))
 have hj:osc a S (moved a g c)<=exp (qlZ q 20):=by
  apply hy.trans
  have hk:1<=exp (qlZ q 17):=one_le_exp_iff.mpr (qh ..).le
  have hv:=qfj hk hx (qv a S) (fun k ht _ hm=>
    hb.bound h (ha.band _ (hg _ ht).1) (hg _ ht).1 (vL hf hm))
  apply (ka hv (kn _).le).trans
  have hp:=hs.power h I 17
  have hu':Cap (osc a S f) (qlZ q 19):=⟨qv ..,h₁⟩
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qj (show (17:RR)<=17+1 by norm_num),
    h.qj (show (17:RR)+1<=19 by norm_num),
    h.step (show (19:RR)+1<=20 by norm_num),qh q 19]
 have hh:=hw.accurate h hs (qcq (vL hf hx)) hj
 exact ((hg _ hg').2.1.step hd he (hu.trans ha.sub) hc hh (hg _ hg').2.2).trans
  (kb h.qbS (hn _))
end qa.Scale
namespace qa.Scale
open qb Real
variable {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {x y':CC}
variable {D:RR}
lemma qmb.qcY (h:qmb N q C) (hy:Range q y) (ht:qlZ q 1<=y) (hd:1<=D):
  32*(qF y:RR)*exp (qlZ q 1)*
    (D+2*exp y+D+exp (qlZ q 1)*(2*exp y))<=exp (1000*y)*D:=by
 ·have hu:1<=y:=by linarith [h.size,ji h.size hy.1]
  have he:=qck hu
  let R:=exp (qlZ q 1)
  have h₀:32*(qF y:RR)*R*(1+2*exp y+1+R*(2*exp y))<=exp (1000*y):=by
    unfold R
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    simp only [max_def]
    split_ifs <;> linarith [h.size,ji h.size hy.1]
  apply kl _ (kb h₀ (by linarith))
  rw [ks (32*_*R),uN,uN,uN,uG]
  apply ka _ (by positivity)
  exact kr (kr (kr uC
    (uY (by positivity) hd)) uC)
    (uY (by positivity) hd)
def vb (q:RR):=exp (1000*qlZ q 10)
lemma qhR (h:qmb N q C) {x x' y y' z₁ z₂:CC}
  (hd:1<=D) (hl:vb q*D<=‖x‖)
  (h₁:‖y-z₁*x‖<=D) (h₂:‖y'-z₂*x'‖<=D)
  (hx:‖x-x'‖<=2*exp (qlZ q 10)) (hy:‖y-y'‖<=2*exp (qlZ q 10))
  (h₃:Band q z₂):
  32*(qF (qlZ q 10):RR)*‖z₁/z₂ - 1‖<=1:=
 qcS (kH (kn _) (by linarith)) hl (by positivity)
  h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
  (h.qcY (h.vU (by norm_num) (by norm_num)) (h.qj (by norm_num)) hd)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q p y:RR}
variable {S U:FF CC} {G G':qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {i:ι} {g:qb} {x:CC}
variable {D B:RR}
variable {α:Type*} [DecidableEq α] {F:CC->α} {R:FF qf}
def code (F:CC->α) (z:qf):=
 ((F z.1.1,F z.1.2),(F z.2.1,F z.2.2))
lemma qcT (hr:R⊆all S) (F:CC->α):
  (R.image (code F)).card<=(S.image F).card^4:=by
 let T:=S.image F×ˢ S.image F
 have hm (p) (hp:p∈S.offDiag):(F p.1,F p.2)∈T:=
  kq.mpr ⟨kf _ (kx.mp hp).1,
    kf _ (kx.mp hp).2.1⟩
 have hh:R.image (code F)⊆T×ˢ T:=by
  intro t ht
  obtain ⟨z,hz,rfl⟩:=kg.mp ht
  obtain ⟨h₁,h₂,_⟩:=qn.mp (hr hz)
  exact kq.mpr ⟨hm _ h₁,hm _ h₂⟩
 apply (km hh).trans
 unfold T;rw [ud,ud];exact zZ (by ring)
def qmi (z:CC->CC) (p:qe):=z p.1-z p.2
omit [DecidableEq α] in
lemma qdd {r s:qe}
  (h:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=exp (qlZ q 10))
  (hr:r∈S.offDiag) (hs:s∈S.offDiag)
  (he:(F r.1,F r.2)=(F s.1,F s.2)):
  ‖qmi z r-qmi z s‖<=2*exp (qlZ q 10):=by
 obtain ⟨hx,hy,_⟩:=kx.mp hr
 obtain ⟨hu,hv,_⟩:=kx.mp hs
 rw [qmi,qmi,wX,zM]
 exact ut (h _ hx _ hu (Prod.mk.inj he).1)
  (h _ hy _ hv (Prod.mk.inj he).2)
omit [Fintype ι] in
set_option maxHeartbeats 1800000 in
lemma qp.qhS (ha:qp P q a S G) (h:qmb #P q C)
  (hc:Cap (S.image F).card (qlZ q 9))
  (ht:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=exp (qlZ q 10))
  (hd:1<=D) (hr:R⊆all S) (hg:∀ t∈R,G (qma t))
  (hl:∀ t∈R,vb q*D<=‖qmi z t.1‖)
  (hm:∀ t∈R,‖qmi z t.2-(a i).slope (qma t)*qmi z t.1‖<=D):
  (#R:RR)<=toll P:=by
 let y:=qlZ q 10
 let B:=R.image (code F)
 have hb:(#B:RR)<=exp (4*y):=by
  apply (kk.mpr (qcT hr F)).trans
  rw [Nat.cast_pow]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  unfold y;linarith [h.qj (show (9:RR)<=10 by norm_num)]
 have hx (p) (hp:p∈B):
    ((R.filter fun t=>code F t=p).card:RR)<=exp (-100*y)*#P^3:=by
  obtain ⟨r,hr',rfl⟩:=kg.mp hp
  let c:=(a i).slope (qma r)
  have he:=ha.band _ (hg _ hr') i
  have hs:=ha.slopes i y (h.vU (by norm_num) (by norm_num)) c he.ne
  apply (vQ ((ki _ _).trans hr)).trans
  apply hs
  intro g hg'
  obtain ⟨t,ht',rfl⟩:=kg.mp hg'
  obtain ⟨ht',h₁⟩:=kc.mp ht'
  have hx:=qn.mp (hr ht')
  have hy:=qn.mp (hr hr')
  refine ⟨ha.mid _ (hg _ ht'),qhR h hd (hl _ ht') (hm _ ht') (hm _ hr')
    (qdd ht hx.1 hy.1 (Prod.mk.inj h₁).1)
    (qdd ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
 apply (fibers (f:=code F) (fun _ hz=>kf _ hz) hx).trans
 rw [<-ks]
 apply wd (by positivity)
 apply (kb hb (kn _).le).trans
 rw [<-kL,exp_le_one_iff]
 linarith [show 0<y from qh ..]
omit [Fintype ι] in
lemma qp.mono (ha:qp P q a S G) (hs:U⊆S) (hg:∀ g,G' g->G g):
  qp P q a U G' where
 sub:=hs.trans ha.sub
 bounded:=fun i _ hx=>ha.bounded i _ (hs hx)
 disk:=fun i y hy c=>wq (kk.mpr
  (km (ua _ hs))) (ha.disk i y hy c)
 slopes:=fun i y hy=>(ha.slopes i y hy).mono hs uC
 mid:=fun g h=>ha.mid g (hg g h)
 sep:=fun g h=>ha.sep g (hg g h)
 band:=fun g h=>ha.band g (hg g h)
def qaX (S:FF CC) (z:CC->CC) (r:RR):=
 (S×ˢ S).filter fun p=>r<=‖qmi z p‖
lemma qp.qhT (ha:qp P q a S G) (h:qr P q C)
  (hs:qk S G (expense q P) v) (hv:Limit P q v)
  (hc:Cap (S.image F).card (qlZ q 9))
  (ht:∀ x∈S,∀ y∈S,F x=F y->‖qmc a f x-qmc a f y‖<=exp (qlZ q 10))
  (hu:U⊆S) (hd:1<=D) (hm:∀ g,G g->osc a U (residual a g i f)<=D):
  ((qaX U (qmc a f) (vb q*D)).card:RR)<=exp (-11*q)*#P^2:=by
 apply hs.small h ha.sub hv h.qaW ((ki _ _).trans
  (uo hu hu))
 intro R hr hh
 apply ha.qhS h.toLarge hc ht hd hr (fun _ hz=>(hh _ hz).2.2)
  (fun _ hz=>(kc.mp (hh _ hz).1).2) (i:=i)
 intro t ht
 have hz:=qo (uh ha.sub) _ (hr ht)
 have h₁:=kq.mp (kc.mp (hh _ ht).1).1
 change ‖(qmc a f (left t).2-qmc a f (right t).2) -
  (a i).slope (qma t)*(qmc a f (left t).1-qmc a f (right t).1)‖<=_
 rw [<-qah (qS hz) (jp hz)]
 exact (jj _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC}
open qa.qd
variable {y:RR}
variable {S U:FF CC} {u:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {x:CC}
variable {D:RR}
variable {E:FF CC}
set_option maxHeartbeats 1800000 in
lemma crop (hd:0<=D) (hu:0<=u)
  (he:((qaX S (qmc a f) D).card:RR)<=u^2):
  jM a S u (2*D) f:=by
 by_cases hh:(#S:RR)<=u
 ·exact ⟨∅,zA _,by simpa using hh,jR (by positivity) (by simp)⟩
 let E:=qaX S (qmc a f) D
 have hn:S.Nonempty:=card_pos.mp (kB.mp (hu.trans_lt (wD hh)))
 have hm:∀ t∈E,t.1∈S:=
  fun _ h=>(kq.mp (kc.mp h).1).1
 have hs:(#E:RR)<=#S*u:=
  he.trans (by rw [sq];exact kb (wF hh) hu)
 rw [kp (f:=Prod.fst) (s:=E) (t:=S) hm,uq,<-ky,<-ur] at hs
 obtain ⟨x,hx,ht⟩:=exists_le_of_sum_le hn hs
 let U:=S.filter fun y=> ‖qmc a f x-qmc a f y‖ < D
 refine ⟨U,ki _ _,?_,jR (by positivity) ?_⟩
 ·apply kl _ ht
  apply kk.mpr
  apply uv (fun y=>(x,y))
  · intro y hy
    obtain ⟨hy,he⟩:=mem_sdiff.mp hy
    exact kc.mpr ⟨kc.mpr ⟨kq.mpr ⟨hx,hy⟩,wY
      (fun h=>he (kc.mpr ⟨hy,h⟩))⟩,rfl⟩
  exact fun _ _ _ _ h=>(Prod.mk.inj h).2
 intro y hy z hz
 have hy':=(kc.mp hy).2.le
 have hz':=(kc.mp hz).2.le
 rw [zM,show qmc a f y-qmc a f z=
  (qmc a f x-qmc a f z)-(qmc a f x-qmc a f y) by abel]
 exact ut hz' hy'
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q y:RR} {N d:ℕ}
variable {U:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {D:RR}
variable {E:FF CC} {A:FF qb}
variable {α:Type*} [DecidableEq α] {F:CC->α}
def vn (q:RR):=1+exp (qlZ q 1)
def jZ (q:RR) (ι:Type*) [Fintype ι]:=
 (3:RR)^(kd ι)*2*vb q
lemma qdg (q:RR) (ι:Type*) [Fintype ι]:1<=jZ q ι:=
 wz (wz
  (kJ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
  (kG (by norm_num) (qh ..).le))
set_option maxHeartbeats 1800000 in
lemma qp.qjf (ha:qp P q a E G) (h:qr P q C)
  (hs:qk E G (expense q P) v) (hv:Limit P q v)
  (hc:Cap (E.image F).card (qlZ q 9))
  (hh:∀ g,G g->g∈A)
  (hd:0<=D) (hm:vn q^#I*D<=exp (qlZ q 10)):
  ∃ U⊆E,((E\U).card:RR)<=#I*(kd ι*(exp (-5*q)*#P))∧
    ∀ f∈rows I,jN a E A F f #I D->osc a U f<=jZ q ι^#I:=by
 induction I using wk generalizing D with
 | empty=>
  refine ⟨E,Subset.rfl,by simp,?_⟩
  intro f hf _
  rw [vF hf];simp [osc]
 | @insert i I hi ih=>
  rw [uF hi] at hm ⊢
  rw [zr,ks] at hm
  have hb:1<=vn q:=uI (kn _).le
  obtain ⟨U,hu,hU,hu'⟩:=ih (kG (by linarith) hd) hm
  let Good:=fun f=>f∈rows (insert i I)∧jN a E A F f (#I+1) D
  let d:=jZ q ι^#I
  have hd':1<=d:=kJ (qdg ..)
  have hm':D<=exp (qlZ q 10):=by
    apply kl _ hm
    rw [<-ks,<-zr]
    exact ug hd (kJ hb)
  have hrow (f) (hf:Good f):
      f∈rows (insert i I)∧jM a U (exp (-5*q)*#P) (2*(vb q*d)) f:=by
    have hp:0<vb q:=kn _
    have hdp:0<d:=by linarith
    refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
    apply kl _ (cropCost q P h.posq.le)
    apply ha.qhT h hs hv hc _ hu hd' (i:=i)
    · intro g hg
      exact hu' _ (vG hf.1)
        (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
    intro x hx y hy he
    exact (hf.2 _ (qfk ..) x hx y hy he).trans hm'
  have hgp:0<vb q:=kn _
  have hd'':0<d:=by linarith
  obtain ⟨V,hv,hV,ht⟩:=combine Good (by positivity) (by positivity) hrow
  refine ⟨V,hv.trans hu,?_,?_⟩
  · apply (qat hu hv hU hV).trans
    rw [um,zj,uN,uG]
    exact kr uC (kb (kk.mpr
      (wZ _)) (by positivity))
  intro f hf hf'
  apply (ht _ ⟨hf,hf'⟩).trans
  rw [wN]
  apply kl _ (zZ (show (3:RR)^(kd ι)*(2*(vb q*d))=
    jZ q ι*jZ q ι^#I by unfold d jZ;ring))
  exact kb (uT (by norm_num) (wZ _))
    (by positivity)
lemma Size.qfc (hs:Size q ι) (h:qmb N q C) (I:FF ι):
  vn q^#I*(3^#I*2)<=exp (qlZ q 10):=by
 have h₁:vn q<=exp (qlZ q 3):=by
  unfold vn
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_eq_right (qh ..).le]
  linarith [h.step (show (1:RR)+1<=3 by norm_num),h.size,
    h.qy (show (1:RR)<=1 by norm_num)]
 have h₂:=hs.pow h I (by norm_num:(0:RR)<=3) (by norm_num)
 have h₃:=hs.power h I 3
 apply kl (kb
  (ku (by unfold vn;positivity) h₁ #I) (by positivity))
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size,h.qy (show (1:RR)<=2 by norm_num),
  h.qj (show (2:RR)<=3+1 by norm_num),
  h.step (show (3:RR)+1+1<=10 by norm_num)]
lemma Size.qgt (hs:Size q ι) (h:qmb N q C) (I:FF ι):
  jZ q ι^#I<=exp (qlZ q 12):=by
 have h₁:jZ q ι<=exp (qlZ q 11):=by
  have h₂:=hs.pow h univ (by norm_num:(0:RR)<=3) (by norm_num)
  rw [wn] at h₂
  unfold jZ vb
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size,h.qy (show (1:RR)<=2 by norm_num),
    h.qj (show (2:RR)<=10 by norm_num),
    h.step (show (10:RR)+1<=11 by norm_num)]
 exact (ku (zero_le_one.trans (qdg ..)) h₁ #I).trans
  ((hs.power h I 11).out (h.qj (by norm_num)))
lemma Size.qdc (hs:Size q ι) (h:qmb N q C) (I:FF ι):
  (#I:RR)*(kd ι*(exp (-5*q)*#P))<=exp (-4*q)*#P:=by
 rw [<-ks (kd ι:RR),<-ks]
 apply kb _ (by positivity)
 have ht:=hs.sub I
 unfold Size at hs
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.ge]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR}
variable {S U:FF CC} {G G':qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {w:ι->ι->CC} {B:RR}
variable {E:FF CC} {A:FF qb}
def Probe (P E:FF CC) (G:qb->Prop) (q:RR) (Y:FF CC):=
 (#P:RR)<=qmf q^6*#Y∨
  ∃ g,G g∧mass P g<=factor q*pop (Y×ˢ E) g
open scoped Pointwise
set_option maxHeartbeats 1800000 in
lemma Probe.initial {α:Type*} [AddCommGroup α] [DecidableEq α] {X:CC->α}
  (hp:Probe P E G q U) (hh:jv P E X (qmf q)) (he:E.Nonempty)
  (ht:1<=qmf q) (hn:0<#P) (h:jK X z)
  (hg:∀ g,G g->js P E X q (qmf q) g) (hy:U⊆E)
  (hf:∀ x∈U,∀ y∈U,‖z x-z y‖<=2):
  occupied E z<=7744*qmf q^102:=by
 rcases hp with hm|⟨g,hg',hm⟩
 ·have hx:(0:RR) < (E.image X).card:=kB.mpr (card_pos.mpr (he.image _))
  have h₁:((E.image X).card:RR)*#U<=
      (U.image X).card*(qmf q^16*#P):=by
    rw [kp (s:=U) (t:=U.image X) (f:=X) (fun _ h=>kf _ h),
      uq,uz,<-ky,<-ur]
    apply kt
    intro i hi
    apply kl _ (hh.flat i (wx _ hy hi))
    exact ka
      (kk.mpr (km (ua _ hy))) (ke _)
  have h₂:((E.image X).card:RR)<=qmf q^22*(U.image X).card:=by
    apply kC _ (kB.mpr hn:(0:RR) < #P)
    linarith only [ka hm hx.le,
      ka h₁ (show 0<=qmf q^6 by positivity)]
  have h₃:=hh.project h hy (fun _=>()) (fun _ hx _ hy _=>hf _ hx _ hy)
  have h₄:((U.image fun _=>()).card:RR)<=1:=by
    exact_mod_cast (wZ (U.image fun _=>()))
  have h₅:0<=occupied E z:=ke _
  apply kC _ hx
  have hg:0<qmf q:=kn _
  linarith only [ka h₂ h₅,
    ka h₃ (show 0<=qmf q^22 by positivity),
    ka h₄ (show 0<=qmf q^102*(E.image X).card by positivity)]
 exact (hg _ hg').initial hh he ht h hy hm hf
structure qab (a:ι->qc P) (I:FF ι) (q C:RR)
  (S E:FF CC) (G G':qb->Prop) (v:RR) (w:ι->ι->CC):Prop where
 reg:qr P q C
 dim:Size q ι
 fam:qp P q a S G
 frame:Frame a S I G (qN q) (mesh q) w
 act:jS a S I G (qN q)
 sub:E⊆S
 ne:E.Nonempty
 uniform:jv P E (labelsOf a w) (qmf q)
 nice:∀ g,G' g->G g∧js P E (labelsOf a w) q (qmf q) g∧qH P E q g
 occurs:∀ g,G' g->qaF E g
 supply:qk E G' (expense q P) v
 lim:Limit P q v
set_option maxHeartbeats 1800000 in
lemma qab.nearly (h:qab a I q C S E G G' v w) (hf:f∈rows I)
  (h₁:osc a S f<=exp (qlZ q 19))
  (ht:U⊆E) (hu:Probe P E G' q U) (h₂:osc a U f<=1):
  jM a E (exp (-4*q)*#P) (exp (qlZ q 12)) f:=by
 have hr:=h.reg.toLarge
 have he:=h.frame.accurate hr h.dim hf
  (h₁.trans (kK.mpr (hr.qj (by norm_num))))
 have hh:=hu.initial h.uniform h.ne (by linarith [hr.qbk,hr.qar])
  hr.pos he (fun _ hg=>(h.nice _ hg).2.1) ht
  (fun _ hx _ hy=>(jj a f hx hy).trans (h₂.trans (by norm_num)))
 let A:=((all E).image qma).filter G'
 have ha:∀ g,G' g->g∈A:=by
  intro g hg
  obtain ⟨z,hz,he⟩:=h.occurs _ hg
  exact kc.mpr ⟨kg.mpr ⟨z,hz,he⟩,hg⟩
 obtain ⟨B,F,hF,hb⟩:=h.frame.tracked h.act hr h.dim h.fam h.ne h.sub h.uniform
  (A:=A) (fun _ hg=>h.nice _ (kc.mp hg).2) hf h₁ (hh.trans hr.qbS)
 have hfam:=h.fam.mono h.sub (fun g hg=>(h.nice g hg).1)
 obtain ⟨V,hv,hl,hh⟩:=hfam.qjf h.reg h.supply h.lim hF ha (by positivity)
  (h.dim.qfc hr I)
 exact ⟨V,hv,hl.trans (h.dim.qdc hr I),(hh f hf hb).trans (h.dim.qgt hr I)⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S U:FF CC} {G G':qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {g:qb}
variable {w:ι->ι->CC}
variable {E:FF CC} {A:FF qb}
def Broad (a:ι->qc P) (I:FF ι) (q:RR) (S:FF CC):=
 ∀ U⊆S,#P<=2*#U->∀ f∈rows I,osc a S f<=qN q*osc a U f
def jT (a:ι->qc P) (I:FF ι) (q:RR) (S:FF CC)
  (G:qb->Prop):=
 ∀ Y⊆S,Probe P S G q Y->∀ f∈rows I,osc a S f<=jx q*osc a Y f
lemma Probe.mono (h:Probe P U G' q E) (hs:U⊆S) (hg:∀ g,G' g->G g):
  Probe P S G q E:=by
 rcases h with h|⟨g,hh,he⟩
 ·exact Or.inl h
 exact Or.inr ⟨g,hg _ hh,he.trans (ka
  (qch (uo Subset.rfl hs) _) (kn _).le)⟩
lemma jT.mono (h:jT a I q S G) (hs:U⊆S) (hg:∀ g,G' g->G g):
  jT a I q U G':=by
 intro Y hy hp f hf
 exact (qcc hs).trans (h Y (hy.trans hs) (hp.mono hs hg) f hf)
lemma qmb.buffer (h:qmb N q C):qN q*jx q<exp (qlZ q 19):=by
 unfold qN jx
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qj (show (14:RR)<=16 by norm_num),
  h.step (show (16:RR)+1<=19 by norm_num),qh q 16]
lemma qmb.save (h:qmb N q C) (hs:Size q ι) (I:FF ι):
  3^#I*exp (qlZ q 12)<=jx q:=by
 unfold jx
 have ht:=hs.pow h I (by norm_num:(0:RR)<=3) (by norm_num)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qj (show (2:RR)<=12 by norm_num),
  h.step (show (12:RR)+1<=14 by norm_num),qh q 12]
set_option maxHeartbeats 1800000 in
lemma unscale (h:qmb N q C) (hb:Broad a I q S)
  (hu:U⊆S) (hv:#P<=2*#U) (hf:f∈rows I)
  (hh:∀ c:CC,osc a S (c • f)<=exp (qlZ q 19)->osc a E (c • f)<=1->
     osc a U (c • f)<=jx q):osc a U f<=jx q*osc a E f:=by
 have hn:=qv a S f
 by_cases hh':osc a S f=0
 ·exact (qcc hu).trans (hh'.le.trans (kG (kn _).le (qv ..)))
 let L:=exp (qlZ q 19)
 have hl:0<L:=kn _
 have hp:0<osc a S f:=wT hn (Ne.symm hh')
 let t:=max (osc a E f) (osc a S f/L)
 have ht:0<t:=wp (div_pos hp hl) (le_max_right ..)
 have h₁:osc a S f<=t*L:=(kR hl).mp (le_max_right ..)
 have h₂:osc a E f<=t:=le_max_left ..
 have he:‖(t:CC)⁻¹‖=t⁻¹:=by rw [zb,kj,kz,uJ ht]
 have h₃:osc a U f<=t*jx q:=by
  specialize hh (t:CC)⁻¹
  simp only [qP,he,inv_mul_le_iff₀ ht,wl] at hh
  exact hh h₁ h₂
 rw [kQ]
 unfold t at h₃
 rw [max_def] at h₃
 split at h₃
 next=>
  exfalso
  have h₄:=(hb U hu hv f hf).trans (ka h₃ (kn _).le)
  rw [wH,<-uP,kS hl] at h₄
  have he:qN q*jx q<L:=h.buffer
  linarith only [h₄,mul_lt_mul_of_pos_left he hp]
 exact h₃
set_option maxHeartbeats 1800000 in
lemma qab.common (h:qab a I q C S E G G' v w) (hb:Broad a I q S)
  (he:3*#P<=4*#E):
  ∃ U⊆E,((E\U).card:RR)<=exp (-3*q)*#P∧jT a I q U G':=by
 let A:=fun f=>f∈rows I∧osc a S f<=exp (qlZ q 19)∧
  ∃ Y⊆E,Probe P E G' q Y∧osc a Y f<=1
 have hh:∀ f,A f->f∈rows I∧jM a E (exp (-4*q)*#P)
    (exp (qlZ q 12)) f:=by
  rintro f ⟨hf,hs,Y,hy,hp,hu⟩
  exact ⟨hf,h.nearly hf hs hy hp hu⟩
 obtain ⟨U,hu,hl,hU⟩:=combine A (by positivity) (kn _).le hh
 have h₁:((E\U).card:RR)<=exp (-3*q)*#P:=by
  apply hl.trans
  rw [<-ks]
  apply kb _ (by positivity)
  have ht:=h.dim.sub I
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.reg.ge]
 have h₂:#P<=2*#U:=by
  have he':3*(#P:RR)<=4*#E:=by exact_mod_cast he
  have hk:4*exp (-3*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.reg.size]
  have hh':(#P:RR)<=2*#U:=by
    rw [uW hu,wJ (km hu)] at h₁
    linarith only [h₁,he',kb hk (ke #P:(0:RR)<=_)]
  exact_mod_cast hh'
 refine ⟨U,hu,h₁,?_⟩
 intro Y hy hp f hf
 apply unscale h.reg.toLarge hb (hu.trans h.sub) h₂ hf
 intro c hc hc'
 exact (hU (c • f) ⟨(rows _).smul_mem c hf,hc,Y,hy.trans hu,hp.mono hu (fun _ h=>h),
  hc'⟩).trans (h.reg.save h.dim I)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C H:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S U:FF CC} {G G':qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {g:qb}
variable {w:ι->ι->CC}
variable {E:FF CC}
structure State (a:ι->qc P) (I:FF ι) (q:RR)
  (S:FF CC) (G:qb->Prop) (v:RR):Prop where
 family:qp P q a S G
 supply:qk S G (expense q P) v
 faithful:qC a S I
 detect:jT a I q S G
 visible:∀ g,G g->qH P S q g
lemma qmb.shrink (h:qmb N q C) {U:FF CC} (hu:U⊆S)
  (hs:7*N<=8*#S) (hl:((S\U).card:RR)<=exp (-10*q)*N):
  3*N<=4*#U:=by
 have hs':7*(N:RR)<=8*#S:=by exact_mod_cast hs
 have hk:8*exp (-10*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 rw [uW hu,wJ (km hu)] at hl
 have hu':3*(N:RR)<=4*#U:=by
  linarith only [hl,hs',kb hk (ke N:(0:RR)<=_)]
 exact_mod_cast hu'
lemma qmb.qjb (h:qmb #P q C) (hU:#P<=2*#U):
  Probe P S G q U:=by
 left
 apply kl (show (#P:RR)<=2*#U by exact_mod_cast hU)
 have h₂:=h.qbk.trans h.qar
 exact kb (h₂.trans (le_self_pow₀ (by linarith)
  (by norm_num:(6:ℕ)≠0))) (ke _)
lemma qC.shrink (hf:qC a S I) (hb:Broad a I q S)
  (hu:U⊆S) (hh:#P<=2*#U):qC a U I:=by
 intro f h hl
 have he:=hb U hu hh f h
 rw [hl,wA] at he
 exact hf f h (he.antisymm (qv ..))
set_option maxHeartbeats 1800000 in
lemma qjv (h:qr P q C) (hs:Size q ι)
  (ha:qp P q a S G) (hg:qk S G (expense q P) v)
  (hf:qC a S I) (hb:Broad a I q S) (hc:jS a S I G (qN q))
  (hu:7*#P<=8*#S) (hv:Limit P q (v+2*toll P)):
  ∃ U⊆S,((S\U).card:RR)<=exp (-2*q)*#P∧
    ∃ G':qb->Prop,(∀ g,G' g->G g)∧State a I q U G' (v+3*toll P):=by
 have hl:0<=toll P:=by unfold toll;positivity
 have hv':Limit P q v:=kl (by linarith:v<=v+2*toll P) hv
 obtain ⟨w,hw⟩:=qhh hf (one_le_exp_iff.mpr (qh ..).le)
  (kn _).le hc
 obtain ⟨E,he,hE,hd,H,hh,ht⟩:=hw.uniform h hs ha (by omega) hv' hg
 have h₁:=h.shrink he hu hE
 have hn:=h.pos
 have hcal:qab a I q C S E G (fun g=>H g∧qaF E g)
    (v+2*toll P) w:=
  ⟨h,hs,ha,hw,hc,he,card_pos.mp (by omega),hd,fun g h=>hh g h.1,
    fun _ h=>h.2,ht.occurs,hv⟩
 obtain ⟨U,hU,h₂,h₃⟩:=hcal.common hb h₁
 have h₄:((S\U).card:RR)<=exp (-2*q)*#P:=by
  apply (qat he hU hE h₂).trans
  rw [<-uN]
  apply kb _ (by positivity)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);rw [max_def];split <;> linarith [h.size]
 have h₅:#P<=2*#U:=by
  have hs':7*(#P:RR)<=8*#S:=by exact_mod_cast hu
  have hk:8*exp (-2*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
  rw [uW (hU.trans he),wJ (km (hU.trans he))] at h₄
  have hu':(#P:RR)<=2*#U:=by
    linarith [kb hk (ke #P:(0:RR)<=_)]
  exact_mod_cast hu'
 have hsub:=hU.trans he
 let K:=fun g=>(H g∧qaF E g)∧qH P U q g
 have hk:∀ g,K g->G g:=fun g h=>(hh g h.1.1).1
 refine ⟨U,hsub,h₄,K,hk,ha.mono hsub hk,?_,hf.shrink hb hsub h₅,
  h₃.mono Subset.rfl (fun _ h=>h.1),fun _ h=>h.2⟩
 rw [show v+3*toll P=v+2*toll P+#P^3 by unfold toll;ring]
 exact (hcal.supply.mono hU (fun _ hg=>hg) uC uC).visible h (hsub.trans ha.sub)
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {S U:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {j:ℕ}
def cutoff (q:RR) (N:ℕ):=exp (-4*q)*N
lemma qmb.qaj (h:qmb N q C):1<cutoff q N:=by
 rw [cutoff,h.card,<-kL,one_lt_exp_iff]
 linarith [h.ge,h.big]
lemma qmb.qaQ (h:qmb N q C) (hs:N<=2*#S):
  cutoff q N<=#S:=by
 have hs':(N:RR)<=2*#S:=by exact_mod_cast hs
 have ht:2*exp (-4*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 unfold cutoff
 linarith [kb ht (ke N:(0:RR)<=_)]
lemma qmb.product (h:qmb N q C) (hs:cutoff q N<=#S)
  (hu:cutoff q N<=#U):
  exp (-11*q)*N^2<((S×ˢ U).card:RR):=by
 rw [ud,ul]
 apply wp _ (kP hs hu (zero_le_one.trans h.qaj.le)
  (ke _))
 rw [<-sq,cutoff,mul_pow,<-uf]
 apply wi _ (by exact pow_pos (kB.mpr h.pos) _)
 rw [exp_lt_exp];push_cast;linarith [h.size]
lemma qk.observer (hs:qk S G (expense q P) v) (h:qr P q C)
  (hv:Limit P q v) (hp:S⊆P) (hu:U⊆S) (hh:cutoff q #P<=#U):
  ∃ g,G g∧qH P U q g:=by
 by_contra! hn
 apply (h.product hh hh).not_ge
 apply hs.small h hp hv h.qaW (uo hu hu)
 intro R hr ht
 apply h.rare (hr.trans (qo (uh hp) _))
 intro z hz
 obtain ⟨h₁,h₂,hg⟩:=ht z hz
 exact ⟨kq.mpr ⟨(kq.mp h₁).2,(kq.mp h₂).2⟩,hn _ hg⟩
lemma qH.qbL (h:qH P U q g) (hg:G g) (hu:U⊆S):
  Probe P S G q (domain U g):=by
 have hl:qi (U×ˢ U) g⊆qi (domain U g×ˢ S) g:=by
  intro t ht
  obtain ⟨ht,he⟩:=qu.mp ht
  obtain ⟨hx,hy⟩:=kq.mp ht
  exact qu.mpr ⟨kq.mpr ⟨jn.mpr ⟨hx,he.symm ▸ hy⟩,hu hy⟩,he⟩
 rw [qH,<-jo U] at h
 exact Or.inr ⟨g,hg,h.trans (ka
  (kk.mpr (km hl)) (kn _).le)⟩
lemma qed (hp:U⊆P) (f:ι->CC) (g:qb) (i:ι):
  osc a (domain U g) (residual a g i f)<=(1+‖(a i).slope g‖)*osc a U f:=by
 have hn:=qv a U f
 have hm (x) (hx:x∈domain U g):(x,g.act x)∈qi (P×ˢ P) g:=by
  obtain ⟨hx,hy⟩:=jn.mp hx
  exact qu.mpr ⟨kq.mpr ⟨hp hx,hp hy⟩,rfl⟩
 apply jR (by positivity)
 intro x hx y hy
 have he:=qah (f:=f) (a:=a) (i:=i) (hm _ hx) (hm _ hy)
 obtain ⟨hx,hx'⟩:=jn.mp hx
 obtain ⟨hy,hy'⟩:=jn.mp hy
 rw [he,uN,uG]
 exact ut (jj _ _ hx' hy') ((us _ _).le.trans
  (ka (jj _ _ hx hy) (kh _)))
lemma State.observe (hs:State a I q S G v) (h:qmb N q C)
  (hg:G g) (hu:U⊆S) (hv:qH P U q g)
  (hf:f∈rows (insert i I)):
  osc a S (residual a g i f)<=exp (2*qlZ q 14)*osc a U f:=by
 have hh:=hs.detect _ ((ki _ _).trans hu)
  (hv.qbL hg hu) _ (vG (g:=g) (a:=a) hf)
 apply (hh.trans (ka
  (qed (hu.trans hs.family.sub) _ _ _) (kn _).le)).trans
 rw [<-ks]
 apply kb _ (qv ..)
 have ht:Cap ‖(a i).slope g‖ (qlZ q 1):=
  ⟨kh _,((hs.family.band _ hg i).relax h).1⟩
 unfold jx
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_right (qh ..).le]
 linarith [h.size,h.qy (show (1:RR)<=1 by norm_num),
  h.step (show (1:RR)+1<=14 by norm_num)]
set_option maxHeartbeats 1800000 in
lemma State.qbU (hs:State a I q S G v) (h:qr P q C)
  (hv:Limit P q v) (hu:U⊆S) (hh:cutoff q #P<=#U) (i:ι):
  qC a U (insert i I):=by
 obtain ⟨g,hg,hg'⟩:=hs.supply.observer h hv hs.family.sub hu hh
 have hp:1<#U:=by exact_mod_cast (h.qaj.trans_le hh)
 obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp hp
 intro b hb he
 have ht:=hs.observe h.toLarge hg hu hg' hb
 rw [he,wA] at ht
 have hr:=hs.faithful _ (vG (a:=a) (g:=g) hb)
  (ht.antisymm (qv ..))
 have hu' (j) (hj:j≠i):b j=0:=by
  have hn:(a j).slope g≠(a i).slope g:=fun e=>hj (hs.family.sep _ hg e)
  have hj':=congrFun hr j
  simp only [residual,moved,uA,un,uw,Pi.zero_apply] at hj'
  rw [kQ _ (b j),<-wb] at hj'
  exact (mul_eq_zero.mp hj').resolve_right (sub_ne_zero.mpr hn)
 have hv':b=Pi.single i (b i):=by
  ext1 j
  by_cases hj:j=i
  ·subst j;simp
  rw [hu' _ hj,zH hj]
 have hz:=(jj a b hx hy).trans he.le
 have h₀:=norm_le_zero_iff.mp hz
 conv_lhs at h₀=>rw [hv']
 simp only [qmc,single_dotProduct,<-wb] at h₀
 have hi:=(mul_eq_zero.mp h₀).resolve_right
  (sub_ne_zero.mpr fun h'=>hxy ((a i).inj (hs.family.sub (hu hx)) (hs.family.sub (hu hy)) h'))
 exact funext fun j=>by by_cases hj:j=i;exact hj.symm ▸ hi;exact hu' j hj
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {S U:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {x:CC}
variable {E:FF CC}
lemma qjk {x y t:CC} (hx:x≠0) (hy:y≠0) {n:ℕ}
  (h:1024*(n:RR)*‖y-t*x‖<=‖y‖):jD n (y/x) t:=by
 refine ⟨div_ne_zero hy hx,?_⟩
 rw [zz,div_sub' hx,kQ x t,wc,wc,<-uP]
 exact zE h (kh _)
lemma qmb.qiB (h:qmb N q C):
  1024*(qF (qx q):RR)*
    (1+exp (qlZ q 1)+exp (2*qlZ q 14))<=exp (4*qlZ q 14):=by
 have hr:Range q (qx q):=⟨uC,h.first⟩
 have ht:Cap (qF (qx q)) (400*qx q):=by
  refine ⟨ke _,?_⟩
  linarith [h.round hr,kn (400*qx q)]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 simp only [max_def]
 split_ifs <;> linarith [h.qbN,h.size,h.qy (show (1:RR)<=1 by norm_num),
  h.step (show (1:RR)+1<=14 by norm_num)]
def exterior (a:ι->qc P) (f:ι->CC) (S:FF CC) (q:RR) (x:CC) (s:RR):=
 S.filter fun y=>exp (4*qlZ q 14)*s<=‖qmc a f y-qmc a f x‖
set_option maxHeartbeats 1800000 in
lemma State.outer (hs:State a I q S G v) (h:qmb N q C)
  (hf:f∈rows (insert i I)) (hu:U⊆S) (hx:x∈U)
  (hp:0<osc a U f) {z:qf} (hz:z∈all S)
  (hg:G (qma z)) (hv:qH P U q (qma z))
  (h₁:z.1∈exterior a f S q x (osc a U f)×ˢ U)
  (h₂:z.2∈exterior a f S q x (osc a U f)×ˢ U):
  jD (qF (qx q))
    ((qmc a f z.2.1-qmc a f x)/(qmc a f z.1.1-qmc a f x)) ((a i).slope (qma z)):=by
 obtain ⟨h₁',h₁⟩:=kq.mp h₁
 obtain ⟨h₂',h₂⟩:=kq.mp h₂
 obtain ⟨h₁',hl⟩:=kc.mp h₁'
 obtain ⟨_,hr⟩:=kc.mp h₂'
 have hn:=kH (kn (4*qlZ q 14)) hp
 apply qjk (norm_pos_iff.mp (hn.trans_le hl)) (norm_pos_iff.mp (hn.trans_le hr))
 let b:=(a i).slope (qma z)
 let s:=osc a U f
 have hm:=qo (uh hs.family.sub) lengthOf hz
 have he:=(jj a _ h₁' (hu h₁)).trans (hs.observe h hg hu hv hf)
 have he':=qah (a:=a) (i:=i) (f:=f) (qS hm) (jp hm)
 change ‖qmc a _ (left z).1-qmc a _ (right z).1‖<=_ at he
 rw [he'] at he
 have hbp:‖b‖<=exp (qlZ q 1):=((hs.family.band _ hg i).relax h).1
 have h₃:‖(qmc a f z.2.2-qmc a f x)-b*(qmc a f z.1.2-qmc a f x)‖<=
    (1+exp (qlZ q 1))*s:=by
  rw [uN,uG]
  exact ut (jj a f h₂ hx) ((us _ _).le.trans
    (kP hbp (jj _ _ h₁ hx) (kh _) (kn _).le))
 apply kl _ hr
 apply kl _ (kb h.qiB hp.le)
 conv_rhs=>rw [ks,uN]
 apply ka _ (by positivity)
 apply kl _ ((uU ..).trans (kr h₃ he))
 simp only [b,left,right]
 exact zZ (congrArg norm (by ring))
set_option maxHeartbeats 1800000 in
lemma State.qgM (hs:State a I q S G v) (h:qr P q C)
  (hv:Limit P q v) (hf:f∈rows (insert i I)) (hu:U⊆S)
  (hU:cutoff q #P<=#U) (hx:x∈U) (hp:0<osc a U f):
  ((exterior a f S q x (osc a U f)).card:RR) < cutoff q #P:=by
 have hl:=h.toLarge
 let E:=exterior a f S q x (osc a U f)
 let η:=exp (-100*qx q)
 let J:=gapCost #P C (qmh q) (exp (-200*q)) η
 have ht:Limit P q (J*#P^3+toll P):=by
  have hj:Cap J (12*q):=by
    have hc:=h.const
    unfold J η
    rw [gapCost,qmh,wI,h.log]
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    simp only [max_def]
    split_ifs <;> linarith [h.size,h.ge,ji h.size (wE (qx q))]
  rw [Limit,toll,<-add_one_mul]
  apply kb _ (by positivity)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def];split <;> linarith [h.size]
 by_contra! hh
 apply (hl.product hh hU).not_ge
 apply hs.supply.small h hs.family.sub hv ht (uo (ki _ _) hu)
 intro R hr he
 rw [<-uc (s:=R) (fun t=>qH P U q (qma t)),
  um]
 apply kr
 ·apply (hs.family.slopes i _ ⟨uC,h.first⟩).qcG
    (qbd _) h.incidences h.const.nonneg h.vm h.pos hs.family.sub
    ((ki _ _).trans hr)
    (fun t=>(qmc a f t.2-qmc a f x)/(qmc a f t.1-qmc a f x))
    _ h.Hδ (kn _) (kn _).le
  intro t ht
  obtain ⟨ht,hh⟩:=kc.mp ht
  obtain ⟨h₁,h₂,hg⟩:=he t ht
  exact hs.outer hl hf hu hx hp (hr ht) hg hh h₁ h₂
 apply h.rare ((ki _ _).trans
  (hr.trans (qo (uh hs.family.sub) _)))
 intro t ht
 obtain ⟨ht,hb⟩:=kc.mp ht
 obtain ⟨h₁,h₂,_⟩:=he t ht
 exact ⟨kq.mpr ⟨(kq.mp h₁).2,(kq.mp h₂).2⟩,hb⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q y:RR} {N:ℕ}
variable {S U:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {i:ι} {g:qb} {x:CC}
variable {E:FF CC} {A:FF qb} {j:ℕ}
set_option maxHeartbeats 1800000 in
lemma State.qfw (hs:State a I q S G v) (h:qr P q C) (hv:Limit P q v)
  (hf:f∈rows (insert i I)) (hu:U⊆S) (hh:#P<=2*#U)
  (he:osc a U f<=1):jM a S (cutoff q #P) (2*exp (4*qlZ q 14)) f:=by
 have hU:=h.qaQ hh
 have ht:1<#U:=by exact_mod_cast (h.qaj.trans_le hU)
 by_cases hz:osc a U f=0
 ·have hf':=hs.qbU h hv hu hU i f hf hz
  exact ⟨S,Subset.rfl,by simp [show 0<=cutoff q #P from zero_le_one.trans h.qaj.le],
    by simp [hf',osc];positivity⟩
 obtain ⟨x,hx⟩:=card_pos.mp (show 0<#U by omega)
 have hp:0<osc a U f:=wT (qv ..) (Ne.symm hz)
 let E:=exterior a f S q x (osc a U f)
 refine ⟨S\E,uR,?_,jR (by positivity) ?_⟩
 ·rw [Finset.sdiff_sdiff_eq_self (show E⊆S from ki _ _)]
  exact (hs.qgM h hv hf hu hU hx hp).le
 have hr (y) (hy:y∈S\E):‖qmc a f y-qmc a f x‖<=exp (4*qlZ q 14):=by
  obtain ⟨hy,hn⟩:=mem_sdiff.mp hy
  exact (wF (fun he=>hn (kc.mpr ⟨hy,he⟩))).trans
    (mul_le_of_le_one_right (kn _).le he)
 intro y hy z hz
 rw [zM,<-uy (qmc a f y) (qmc a f z) (qmc a f x)]
 exact ut (hr y hy) (hr z hz)
set_option maxHeartbeats 1800000 in
lemma State.qfv (hs:State a I q S G v) (h:qr P q C)
  (hd:Size q ι) (hv:Limit P q v) (i:ι):
  ∃ E⊆S,((S\E).card:RR)<=exp (-3*q)*#P∧Broad a (insert i I) q E:=by
 let J:=insert i I
 let A:=fun f=>f∈rows J∧∃ U⊆S,#P<=2*#U∧osc a U f<=1
 have hA:∀ f,A f->f∈rows J∧jM a S (cutoff q #P)
    (2*exp (4*qlZ q 14)) f:=by
  rintro f ⟨hf,U,hU,hh,hu⟩
  exact ⟨hf,hs.qfw h hv hf hU hh hu⟩
 obtain ⟨E,he,hl,hm⟩:=combine A (zero_le_one.trans h.qaj.le) (by positivity) hA
 refine ⟨E,he,?_,?_⟩
 ·apply hl.trans
  rw [cutoff,<-ks]
  apply kb _ (by positivity)
  have:=hd.sub J
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.ge]
 intro U hu hh f hf
 by_cases hz:osc a U f=0
 ·have ht:=hs.qbU h hv (hu.trans he) (h.qaQ hh) i f hf hz
  simp [ht,osc]
 have hp:=wT (qv a U f) (Ne.symm hz)
 let c:=(osc a U f:CC)⁻¹
 have hc (V:FF CC):osc a V (c • f)=(osc a U f)⁻¹*osc a V f:=by
  rw [qP];simp [c,uJ hp]
 have h₁:=hm (c • f) ⟨(rows _).smul_mem _ hf,U,hu.trans he,hh,
  by rw [hc,wQ hp.ne']⟩
 rw [hc,inv_mul_le_iff₀ hp,kQ] at h₁
 apply h₁.trans
 apply kb _ hp.le
 have ht:=hd.pow h.toLarge J (by norm_num:(0:RR)<=3) (by norm_num)
 unfold qN
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qj (show (2:RR)<=14 by norm_num),
  h.qy (show (1:RR)<=2 by norm_num),h.size,
  h.step (show (14:RR)+1<=16 by norm_num)]
set_option maxHeartbeats 1800000 in
lemma State.qfu (hs:State a I q S G v) (h:qmb N q C)
  (he:E⊆S) (i:ι):
  jS a E (insert i I) (fun g=>G g∧qH P E q g) (qN q):=by
 rintro g ⟨hg,hv⟩ f hf j
 have hu:=(qcc he).trans (hs.observe h hg he hv hf)
 have ht (k):=((hs.family.band _ hg k).relax h).1
 have hm:osc a E (residual a g j f)<=osc a E (residual a g i f)+
    ‖(a j).slope g-(a i).slope g‖*osc a E f:=by
  rw [<-qP]
  have heq:residual a g j f=
      residual a g i f-((a j).slope g-(a i).slope g) • f:=by
    rw [residual,residual,sub_smul];abel
  rw [heq]
  exact vo ..
 apply (hm.trans (kr hu (kb
  (ut (ht j) (ht i)) (qv ..)))).trans
 rw [<-uN]
 apply kb _ (qv ..)
 unfold qN
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_self,max_def]
 split <;> linarith [h.step (show (14:RR)+1<=16 by norm_num),h.size,
  h.qy (show (1:RR)<=1 by norm_num),h.qj (show (1:RR)<=14 by norm_num)]
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C H:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S U:FF CC} {G G':qb->Prop}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {i:ι} {g:qb}
variable {m:ℕ}
variable {E:FF CC}
def vp (q:RR) (m:ℕ):=exp (-5*q)+2*m*exp (-2*q)
def jc (P:FF CC) (q:RR) (m:ℕ):=
 exp (24*q)*toll P+toll P+4*m*toll P
lemma qmb.qei (h:qmb N q C) (hd:Size q ι) (I:FF ι):
  vp q #I<=exp (-q):=by
 have ht:=hd.sub I
 unfold vp
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size]
lemma qmb.qcy (h:qmb #P q C) (hd:Size q ι) (I:FF ι):
  Limit P q (jc P q #I+3*toll P):=by
 have ht:=hd.sub I
 have hn:=h.num
 unfold Limit jc toll
 conv_rhs=>rw [h.card,<-uf,<-ui]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 simp only [max_def]
 split_ifs <;> linarith [h.size]
lemma qmb.retained (h:qmb #P q C) (hu:S⊆P)
  (he:((P\S).card:RR)<=exp (-q)*#P):15*#P<=16*#S:=by
 have ht:16*exp (-q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 rw [uW hu,wJ (km hu)] at he
 have hh:15*(#P:RR)<=16*#S:=by
  linarith [kb ht (ke #P:(0:RR)<=_)]
 exact_mod_cast hh
lemma qmb.qjB (h:qmb #P q C) (hu:U⊆S)
  (he:((S\U).card:RR)<=exp (-3*q)*#P) (hs:15*#P<=16*#S):
  7*#P<=8*#U:=by
 have ht:16*exp (-3*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 rw [uW hu,wJ (km hu)] at he
 have hh:7*(#P:RR)<=8*#U:=by
  have hs':15*(#P:RR)<=16*#S:=by exact_mod_cast hs
  linarith [kb ht (ke #P:(0:RR)<=_)]
 exact_mod_cast hh
set_option maxHeartbeats 1800000 in
lemma State.extend (h:qr P q C) (hd:Size q ι)
  (hs:State a I q S G (jc P q #I))
  (hl:((P\S).card:RR)<=vp q #I*#P) (hi:i ∉ I):
  ∃ U⊆S,((P\U).card:RR)<=vp q (insert i I).card*#P∧
    ∃ G':qb->Prop,(∀ g,G' g->G g)∧
      State a (insert i I) q U G' (jc P q (insert i I).card):=by
 have hn:=h.retained hs.family.sub (hl.trans
  (kb (h.qei hd _) (ke _)))
 have hp:=h.qcy hd I
 have ht:0<=toll P:=by unfold toll;positivity
 have hv:Limit P q (jc P q #I):=kl (uI
  (show 0<=3*toll P by positivity)) hp
 obtain ⟨E,he,hE,hb⟩:=hs.qfv h hd hv i
 have he':=h.qjB he hE hn
 have hf:=hs.qbU h hv he (h.qaQ (by omega)) i
 let H:=fun g=>G g∧qH P E q g
 have hx:qp P q a E H:=hs.family.mono he (fun _ h=>h.1)
 have hh:qk E H (expense q P) (jc P q #I+toll P):=
  (hs.supply.mono he (fun _ hh=>hh) uC uC).visible h hx.sub
 have hu:Limit P q ((jc P q #I+toll P)+2*toll P):=by
  rw [add_assoc,show toll P+2*toll P=3*toll P by ring]
  exact hp
 obtain ⟨U,hU,hl',G',hg,hr⟩:=qjv h hd hx hh hf hb
  (hs.qfu h.toLarge he i) he' hu
 refine ⟨U,hU.trans he,?_,G',fun _ h'=>(hg _ h').1,?_⟩
 ·apply (qat hs.family.sub (hU.trans he) hl (qat he hU hE hl')).trans
  rw [uF hi,vp,vp,um,zj]
  have hm:=kK.mpr (show -3*q<=-2*q by linarith [h.ge])
  linarith only [kb hm (ke #P:(0:RR)<=_)]
 rw [uF hi,show jc P q (#I+1)=
    jc P q #I+toll P+3*toll P by unfold jc;push_cast;ring]
 exact hr
lemma qr.flag (h:qr P q C) (hd:Size q ι)
  (ha:qp P q a S G)
  (hl:((P\S).card:RR)<=exp (-5*q)*#P)
  (hh:qk S G (expense q P) (exp (24*q)*toll P)) (I:FF ι):
  ∃ U⊆S,((P\U).card:RR)<=vp q #I*#P∧
    ∃ G':qb->Prop,(∀ g,G' g->G g)∧
      State a I q U G' (jc P q #I):=by
 induction I using wk with
 | empty=>
  let H:=fun g=>G g∧qH P S q g
  have he:∀ g,H g->G g:=fun _ h=>h.1
  refine ⟨S,Subset.rfl,by simpa [vp] using hl,H,he,ha.mono Subset.rfl he,
    ?_,fun _ hf _=>vF hf,?_,fun _ h=>h.2⟩
  · simp only [jc,zf,wy,wA,uM,wV]
    exact hh.visible h ha.sub
  intro Y _ _ f hf
  simp [vF hf,osc]
 | @insert i I hi ih=>
  obtain ⟨V,hv,hV,H,hh,ht⟩:=ih
  obtain ⟨U,hu,hU,H',h',ht'⟩:=ht.extend h hd hV hi
  exact ⟨U,hu.trans hv,hU,H',fun _ hh'=>hh _ (h' _ hh'),ht'⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:FF CC} {C:RR}
open qa.qd
variable {q:RR} {N:ℕ}
variable {S:FF CC} {G:qb->Prop} {v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f:ι->CC} {I:FF ι} {i:ι} {g:qb}
variable {A:FF qb}
lemma State.action (hs:State a I q S G v) (h:qmb N q C):
  jS a S I G (qN q):=by
 intro g hg f hf i
 have hu:=hs.detect _ (ki _ _)
  ((hs.visible g hg).qbL hg Subset.rfl) _ (vG (a:=a) (g:=g)
    (qQ (wm i I) hf))
 apply (hu.trans (ka
  (qed hs.family.sub _ _ _) (kn _).le)).trans
 rw [<-ks]
 apply kb _ (qv ..)
 have ht:Cap ‖(a i).slope g‖ (qlZ q 1):=
  ⟨kh _,((hs.family.band _ hg i).relax h).1⟩
 unfold qN jx
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_right (qh ..).le]
 linarith [h.size,h.qy (show (1:RR)<=1 by norm_num),
  h.qj (show (1:RR)<=14 by norm_num),h.step (show (14:RR)+1<=16 by norm_num)]
lemma qr.over (h:qr P q C):Over P (coord P (qmh q)):=by
 have he:√(L #P)=exp (50*q):=by
  rw [h.log,<-Real.exp_half,show 100*q/2=50*q by ring]
 apply qiC h.four h.ratio_le h.incidences h.const.nonneg h.vm
 ·have:=h.const
  rw [he,qmh,wI];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 rw [he];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
structure jX (P:FF CC) (q:RR) {K:Subfield CC}
  (A:FF (K→+*CC)) (a:A->qc P) (S:FF CC) (G:qb->Prop):Prop where
 mul:∀ i:A,(a i).slope=qK i.val
 size:Size q A
 loss:((P\S).card:RR)<=exp (-q)*#P
 state:State a univ q S G (jc P q #A)
lemma qmb.dim (h:qmb N q C) {β:Type*} [Fintype β]
  (he:(kd β:RR)<=W N^10):Size q β:=by
 have h₁:W N=100*q:=by rw [W,h.log,wI]
 refine ⟨ke _,he.trans ?_⟩
 have:=h.qbn
 rw [h₁];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
end qa.Scale
end
section
open Finset
open scoped ComplexConjugate
namespace qa.Scale
open qb Real
namespace qX
variable {K:Subfield CC} (hK:qU K)
def invol:K→+*K:=
 ((starRingEnd CC).comp K.subtype).codRestrict K (fun z=>hK _ z.property)
lemma twice:Function.Involutive (invol hK):=
 fun z=>Subtype.ext (zl (z:CC))
def pre (σ:K→+*CC):=σ.comp (invol hK)
def post (σ:K→+*CC):=(starRingEnd CC).comp σ
@[simp] theorem qen (σ:K→+*CC):pre hK (pre hK σ)=σ:=
 RingHom.ext fun z=>congrArg σ (twice hK z)
@[simp] theorem qiT (σ:K→+*CC):post (post σ)=σ:=
 RingHom.ext fun z=>zl (σ z)
lemma qcj (σ:K→+*CC):pre hK (post σ)=post (pre hK σ):=rfl
lemma qiV (σ:K→+*CC) {g:qb} (hu:‖g.u‖=1):
  qK (pre hK σ) g=(qK σ g)⁻¹:=by
 have he:invol hK (into K g.u)=(into K g.u)⁻¹:=by
  by_cases hm:g.u∈K
  · apply Subtype.ext
    change conj (into K g.u:CC)=(into K g.u:CC)⁻¹
    rw [qhr hm,Complex.inv_eq_conj hu]
  simp [into,hm]
 change σ (invol hK (into K g.u))=_
 rw [he,map_inv₀]
 rfl
lemma qiS (σ:K→+*CC) (g:qb):
  qK (post σ) g=conj (qK σ g):=rfl
lemma qjr {σ:K→+*CC} (h:post σ=σ) (g:qb):
  (qK σ g).im=0:=
 Complex.conj_eq_iff_im.mp (congrArg (fun τ=>qK τ g) h)
lemma qle {P:FF CC} {H:RR}
  {σ:coord P H→+*CC} (hσ:pre vs σ=σ)
  (σ₁ σ₂:coord P H→+*CC):σ₁=σ₂:=by
 have ht:coord P H<=(σ₁.eqLocusField σ₂).map (coord P H).subtype:=by
  apply Subfield.closure_le.mpr
  rintro u ⟨z,hz,hg,rfl⟩
  let v:coord P H:=⟨(qma z).u,zg ⟨z,hz,hg,rfl⟩⟩
  have hv:invol vs v=v:=σ.injective (DFunLike.congr_fun hσ v)
  have he:conj (v:CC)=(v:CC):=congrArg Subtype.val hv
  have hu:‖(v:CC)‖=1:=hg.1
  have he':v*v=1:=by
    apply Subtype.ext
    change (v:CC)*(v:CC)=1
    simpa only [he,zL,hu,one_pow,Complex.ofReal_one]
      using Complex.mul_conj (v:CC)
  refine Subfield.mem_map.mpr ⟨v,?_,rfl⟩
  change σ₁ v=σ₂ v
  rcases mul_self_eq_one_iff.mp he' with hv | hv <;> simp [hv]
 apply RingHom.ext
 intro v
 obtain ⟨w,hw,he⟩:=Subfield.mem_map.mp (ht v.property)
 exact (show w=v from Subtype.ext he) ▸ (show σ₁ w=σ₂ w from hw)
def orbit (σ:K→+*CC):FF (K→+*CC):=
 {σ,post σ,pre hK σ,post (pre hK σ)}
lemma self (σ:K→+*CC):σ∈orbit hK σ:=by simp [orbit]
lemma qcN (σ:K→+*CC):(orbit hK σ).card<=4:=by
 unfold orbit
 apply (zF ..).trans
 apply Nat.succ_le_succ
 apply (zF ..).trans
 apply Nat.succ_le_succ
 exact (zF ..).trans (by simp)
lemma qel (σ:K→+*CC):orbit hK (post σ)=orbit hK σ:=by
 ext z
 simp only [orbit,ww,uE,qcj,qiT]
 tauto
lemma qem (σ:K→+*CC):orbit hK (pre hK σ)=orbit hK σ:=by
 ext z
 simp only [orbit,ww,uE,qen]
 tauto
lemma qeb {σ τ:K→+*CC} (h:τ∈orbit hK σ):
  orbit hK τ=orbit hK σ:=by
 simp only [orbit,ww,uE] at h
 rcases h with rfl|rfl|rfl|rfl
 ·rfl
 ·apply qel
 ·apply qem
 ·rw [qel,qem]
lemma disjoint {σ τ:K→+*CC} (h:τ ∉ orbit hK σ):
  Disjoint (orbit hK σ) (orbit hK τ):=by
 refine disjoint_left.mpr fun x hx hy=>h ?_
 rw [<-qeb hK hx,qeb hK hy]
 exact self hK τ
lemma vq {m:ℕ} (S:FF (K→+*CC)) (hs:4*m<=#S):
  ∃ U⊆S,#U=m∧(U:Set _).PairwiseDisjoint (orbit hK):=by
 induction m generalizing S with
 | zero=>exact ⟨∅,zA _,rfl,by simp⟩
 | succ m ih=>
  obtain ⟨σ,hσ⟩:=card_pos.mp (show 0<#S by omega)
  have hc:4*m<=(S\orbit hK σ).card:=by
    have:=card_sdiff_add_card S (orbit hK σ)
    have:=km (wh (s₁:=S) (s₂:=orbit hK σ))
    have:=qcN hK σ
    omega
  obtain ⟨U,hu,hc,hd⟩:=ih _ hc
  refine ⟨insert σ U,insert_subset hσ (hu.trans uR),?_,?_⟩
  ·rw [uF (fun h=>(mem_sdiff.mp (hu h)).2 (self hK σ)),hc]
  rw [coe_insert]
  exact hd.insert fun τ ht _=>disjoint hK (mem_sdiff.mp (hu ht)).2
end qX
end qa.Scale
namespace qa.Scale
open qb Real
variable {P S:FF CC} {K:Subfield CC} {q C:RR}
set_option maxHeartbeats 1800000 in
lemma qmb.qgP (h:qmb #P q C) (hp:ratio P<=1) (hC:qg C)
  (f:Lift P K) (ho:Over P K) (A:FF (K→+*CC)) (ha:Cap #A q)
  (he:∀ E∈jY A,¬Over P E):
  ∃ (a:A->qc P) (S:FF CC) (G:qb->Prop),
    (∀ i:A,(a i).slope=qK i.val)∧
    (∀ i:A,∃ r:RR,0<r∧∃ c:CC,∀ x,(a i).val x=(i.val (f.val x)-c)/r)∧
    qp P q a S G∧
    ((P\S).card:RR)<=exp (-5*q)*#P∧
    qk S G (exp (-16*q)*#P^2) (exp (24*q)*#P^3):=by
 choose a T hb using fun i:A=>h.qis hp hC (f.qgj i.val)
 have hs (i:A):(a i).slope=qK i.val:=(hb i).2.1
 have hw:Cap (kd A) q:=by simpa using ha
 obtain ⟨S,hS,ht,hl,hb'⟩:=h.common hw (fun i=>(hb i).1)
 let G₀:=fun g=>qs P (qmh q) g∧vI A g.u
 have hg:qk S G₀ _ _:=(h.qjX hp hC ho A ha he).mono hS (fun _ hg=>hg)
  uC uC
 let G:=fun g=>G₀ g∧∀ i,Band q ((a i).slope g)
 refine ⟨a,S,G,hs,fun i=>(hb i).2.2,⟨hS,fun i _ hx=>(hb i).1.bounded _ (ht i hx),?_,?_,
  fun _ hh=>hh.1.1,?_,fun _ hh=>hh.2⟩,hl,?_⟩
 ·intro i y hy c
  exact wq (kk.mpr (km (ua _ (ht i))))
    ((hb i).1.disk y hy c)
 ·exact fun i y hy=>((hb i).1.slopes y hy).mono (ht i) uC
 ·intro g hh i j hij
  simp only [hs] at hij
  exact Subtype.ext (qim hh.1.2 i.property j.property hij)
 apply (hg.inter hb').mono Subset.rfl (fun _ hh=>hh) _ (by simp)
 rw [<-uN]
 apply kb _ (by positivity)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_self];linarith [h.size]
lemma qr.qkd (h:qr P q C)
  (A:FF (coord P (qmh q)→+*CC)) (hd:Size q A):
  ∃ (f:Lift P (coord P (qmh q))) (a:A->qc P) (S:FF CC) (G:qb->Prop),
    jX P q A a S G∧
    (∀ i:A,∃ r:RR,0<r∧∃ c:CC,∀ x,(a i).val x=(i.val (f.val x)-c)/r):=by
 have hh:Cap #A q:=by
  unfold Size at hd
  rw [uS] at hd
  exact hd.mono (by linarith [h.ge])
 have he (E) (hE:E∈jY A):¬Over P E:=by
  obtain ⟨⟨σ,τ⟩,hm,rfl⟩:=kg.mp hE
  exact qit σ τ (kx.mp hm).2.2
 obtain ⟨f⟩:=qhH h.over
 obtain ⟨a,S,G,hm,hv,hf,hl,hs⟩:=h.qgP h.ratio_le h.incidences f h.over A hh he
 obtain ⟨U,_,hu,H,_,ht⟩:=h.flag hd hf hl hs univ
 rw [wn,uS] at ht
 exact ⟨f,a,U,H,⟨hm,hd,hu.trans (kb
  (h.qei hd univ) (ke _)),ht⟩,hv⟩
namespace qX
def Kind (G:qb->Prop) (δ:RR) (σ:K→+*CC) (j:Fin 4):Prop:=
 (j=0∧post σ=σ)∨
 (j=1∧post σ≠σ∧∀ g,G g->|‖qK σ g‖ - 1|<=δ)∨
 (j=2∧post σ≠σ∧(∃ g,G g∧δ < |‖qK σ g‖ - 1|)∧
  ∀ g,G g->|(qK σ g).im|<=δ)∨
 (j=3∧post σ≠σ∧(∃ g,G g∧δ < |‖qK σ g‖ - 1|)∧
  ∃ g,G g∧δ < |(qK σ g).im|)
lemma qhy (G:qb->Prop) (δ:RR) (σ:K→+*CC):
  ∃ j,Kind G δ σ j:=by
 by_cases he:post σ=σ
 ·exact ⟨0,Or.inl ⟨rfl,he⟩⟩
 by_cases hc:∀ g,G g->|‖qK σ g‖ - 1|<=δ
 ·exact ⟨1,Or.inr (Or.inl ⟨rfl,he,hc⟩)⟩
 push Not at hc
 by_cases hr:∀ g,G g->|(qK σ g).im|<=δ
 ·exact ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,he,hc,hr⟩))⟩
 push Not at hr
 exact ⟨3,Or.inr (Or.inr (Or.inr ⟨rfl,he,hc,hr⟩))⟩
def count (n:ℕ):=⌈W n^2⌉₊
lemma qdb {n:ℕ} (h:qmb n q C):
  1<=count n∧(count n:RR)<=2*W n^2∧32*W n^2<=W n^10:=by
 have hw:100<=W n:=by rw [W,h.log,wI];linarith [h.size]
 have h₂:1<=W n^2:=kJ (by linarith)
 refine ⟨Nat.ceil_pos.mpr (by linarith),?_,?_⟩
 ·unfold count
  linarith [za (uV (W n))]
 rw [show (10:ℕ)=8+2 by rfl,pow_add]
 exact kb ((show (32:RR)<=100^8 by norm_num).trans
  (ku (by norm_num) hw _)) (uV _)
lemma qcA (hK:qU K) (V:FF (K→+*CC)):
  (V.biUnion (orbit hK)).card<=4*#V:=by
 apply card_biUnion_le.trans
 simpa [kQ] using kt (s:=V) (fun σ _=>qcN hK σ)
structure jE (P:FF CC) (q δ:RR) (hK:qU K)
  (U A:FF (K→+*CC)) (j:Fin 4) (f:Lift P K) (a:A->qc P)
  (S:FF CC) (G:qb->Prop):Prop where
 number:#U=count #P
 separate:(U:Set _).PairwiseDisjoint (orbit hK)
 included:∀ σ∈U,orbit hK σ⊆A
 free:∀ σ:K→+*CC,pre hK σ≠σ
 same:∀ σ∈U,Kind G δ σ j
 sim:jX P q A a S G
 affine:∀ i:A,∃ r:RR,0<r∧∃ c:CC,∀ x,(a i).val x=(i.val (f.val x)-c)/r
set_option maxHeartbeats 1800000 in
lemma choose (h:qr P q C) (hd:¬qaD P (100*W #P^2))
  (δ:RR):
  ∃ (U A:FF (coord P (qmh q)→+*CC)) (j:Fin 4)
    (f:Lift P (coord P (qmh q))) (a:A->qc P)
    (S:FF CC) (G:qb->Prop),
    jE P q δ vs U A j f a S G:=by
 obtain ⟨S,hs⟩:=qid vs h.over hd
 obtain ⟨h₁,h₂,h₃⟩:=qdb h.toLarge
 have hs':4*(4*count #P)<=#S:=by
  have hr:(4:RR)*(4*count #P)<=#S:=by
    rw [hs];push_cast
    linarith [Nat.lt_floor_add_one (100*W #P^2)]
  exact_mod_cast hr
 obtain ⟨V,_,hv,hv'⟩:=vq vs S hs'
 let A:=V.biUnion (orbit vs)
 have ha:Size q A:=by
  apply h.dim
  rw [uS]
  have ht:#A<=4*(4*count #P):=hv ▸ qcA vs V
  have ht':(#A:RR)<=4*(4*count #P):=by exact_mod_cast ht
  linarith
 obtain ⟨f,a,T,G,sim,ha'⟩:=h.qkd A ha
 choose color hc using qhy (K:=coord P (qmh q)) G δ
 obtain ⟨j,_,hj⟩:=exists_le_card_fiber_of_mul_le_card_of_maps_to
  (s:=V) (f:=color) (fun _ _=>wt _) univ_nonempty
  (n:=count #P) (by simpa using hv.ge)
 obtain ⟨U,hU,he⟩:=exists_subset_card_eq hj
 have hu:=hU.trans (ki _ _)
 refine ⟨U,A,j,f,a,T,G,he,hv'.subset hu,?_,?_,?_,sim,ha'⟩
 ·intro σ hσ τ hτ
  exact mem_biUnion.mpr ⟨σ,hu hσ,hτ⟩
 ·intro σ he
  obtain ⟨x,_,y,_,hx⟩:=one_lt_card.mp (show 1<#S by omega)
  exact hx (qle he x y)
 ·intro σ hσ
  rw [<-(kc.mp (hU hσ)).2]
  exact hc σ
end qX
end qa.Scale
end
section
open Finset
namespace qa.Scale
open qb Real
variable {P S:FF CC} {R:FF qf} {q C v y:RR} {G:qb->Prop} {ι:Type*} [Fintype ι] {a:ι->qc P}
lemma qk.rich (hs:qk S G (expense q P) v) (h:qr P q C)
  (hv:Limit P q v) (hp:S⊆P) (hh:#P<=2*#S):
  ∃ R⊆all S,(∀ z∈R,G (qma z))∧toll P<(#R:RR):=by
 by_contra! hn
 have hd:=h.qaQ hh
 apply (h.product hd hd).not_ge
 apply hs.small h hp hv h.qaW Subset.rfl
 intro R hr ht
 exact hn _ hr (fun z hz=>(ht z hz).2.2)
lemma jX.limit {K:Subfield CC} {A:FF (K→+*CC)} {a:A->qc P}
  (ha:jX P q A a S G) (h:qmb #P q C):
  Limit P q (jc P q #A):=by
 have ht:=h.qcy ha.size univ
 rw [wn,uS] at ht
 exact kl (uI (show 0<=3*toll P by unfold toll;positivity)) ht
lemma jX.rich {K:Subfield CC} {A:FF (K→+*CC)} {a:A->qc P}
  (ha:jX P q A a S G) (h:qr P q C):
  ∃ R⊆all S,(∀ z∈R,G (qma z))∧toll P<(#R:RR):=by
 have hp:=ha.state.family.sub
 have:=h.retained hp ha.loss
 exact ha.state.supply.rich h (ha.limit h.toLarge) hp (by omega)
lemma qmb.qfX {u:CC} {g:qb} {b:qc P}
  (h:qmb #P q C) (hy:Range q y) (hu:exp (-y)<=‖u‖)
  (he:‖b.slope g-u‖<=exp (-402*y)):Close b u (qF y) g:=by
 have hp:=(kn _).trans_le hu
 have hn:=norm_pos_iff.mp hp
 have hr:32*(qF y:RR)<=exp (400*y):=by
  linarith [h.round hy,ke (α:=RR) (qF y)]
 unfold Close
 rw [div_sub_one hn,wc,<-uP,kR hp,uG]
 apply (kP hr he (kh _) (kn _).le).trans
 rw [<-ui]
 apply kl _ hu
 rw [kK]
 linarith [ji h.size hy.1,h.size]
omit [Fintype ι] in
lemma qp.few (hf:qp P q a S G) (h:qmb #P q C) (hy:Range q y)
  (hr:R⊆all S) (hg:∀ z∈R,G (qma z))
  (i:ι) (u:CC) (hu:exp (-y)<=‖u‖)
  (he:∀ z∈R,‖(a i).slope (qma z)-u‖<=exp (-402*y)):
  (#R:RR)<=exp (-100*y)*toll P:=by
 have hw:=vW hr (G:=R.image qma) (fun _ hz=>kf _ hz)
  (fun _=>S×ˢ S) (fun _=>S×ˢ S)
  (fun _ hz=>(qu.mp (qS (hr hz))).1)
  (fun _ hz=>(qu.mp (jp (hr hz))).1)
 simp_rw [jo,<-sq] at hw
 apply hw.trans
 apply hf.slopes i y hy u (norm_pos_iff.mp ((kn _).trans_le hu))
 rintro _ hx
 obtain ⟨z,hz,rfl⟩:=kg.mp hx
 exact ⟨hf.mid _ (hg _ hz),h.qfX hy hu (he _ hz)⟩
set_option maxHeartbeats 1800000 in
lemma qp.avoid (hf:qp P q a S G) (h:qmb #P q C)
  (hd:Size q ι) (hy:Range q y)
  (hr:R⊆all S) (hg:∀ z∈R,G (qma z))
  (hb:exp (-10*y)*toll P<(#R:RR))
  (U:ι->FF CC) (hu:∀ i,((U i).card:RR)<=exp y)
  (hn:∀ i,∀ u∈U i,exp (-y)<=‖u‖):
  ∃ z∈R,∀ i,∀ u∈U i,exp (-402*y) < ‖(a i).slope (qma z)-u‖:=by
 let B (i:ι) (u:CC):=
  R.filter fun z=> ‖(a i).slope (qma z)-u‖<=exp (-402*y)
 have hc (i):(((U i).biUnion (B i)).card:RR)<=exp y*(exp (-100*y)*toll P):=by
  apply (kk.mpr zd).trans
  rw [uq]
  apply kl _ (kb (hu i) (by unfold toll;positivity))
  rw [<-ky]
  apply zN
  intro u huu
  exact hf.few h hy ((ki _ _).trans hr) (fun _ hz=>hg _ (kc.mp hz).1)
    i u (hn _ _ huu) (fun _ hz=>(kc.mp hz).2)
 by_contra! hh
 have hs:R⊆univ.biUnion (fun i=>(U i).biUnion (B i)):=by
  intro z hz
  obtain ⟨i,u,hu,he⟩:=hh _ hz
  exact mem_biUnion.mpr ⟨i,wt _,mem_biUnion.mpr ⟨u,hu,kc.mpr ⟨hz,he⟩⟩⟩
 apply hb.not_ge
 apply (kk.mpr (km hs)).trans
 apply (qbm _ hc).trans
 rw [<-ks,<-ks]
 apply kb _ (by unfold toll;positivity)
 unfold Size at hd
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [ji h.size hy.1,h.size]
set_option maxHeartbeats 1800000 in
lemma qp.gaps (hf:qp P q a S G) (h:qmb #P q C)
  (hd:Size q ι) (hy:Range q y)
  (hr:R⊆all S) (hg:∀ z∈R,G (qma z)) (hb:toll P<(#R:RR)):
  ∃ g,G g∧∀ i,exp (-804*y) < ‖(a i).slope g^2 - 1‖:=by
 have hy':=ji h.size hy.1
 have ht:exp (-10*y)*toll P<(#R:RR):=
  wq (wd (by unfold toll;positivity)
    (exp_le_one_iff.mpr (by linarith [h.size]))) hb
 let U:=({1,-1}:FF CC)
 have hu:(#U:RR)<=exp y:=by
  have:#U<=2:=(zF ..).trans (by simp)
  apply (kk.mpr this).trans
  push_cast
  linarith [h.size,uL y]
 have hn:∀ u∈U,exp (-y)<=‖u‖:=by
  have hw:exp (-y)<=1:=exp_le_one_iff.mpr (by linarith [h.size])
  intro u hm
  simp only [U,ww,uE] at hm
  rcases hm with rfl|rfl <;> simpa using hw
 obtain ⟨z,hz,he⟩:=hf.avoid h hd hy hr hg ht (fun _=>U) (fun _=>hu) (fun _=>hn)
 refine ⟨qma z,hg _ hz,fun i=> ?_⟩
 have h₁:=he i 1 (by simp [U])
 have h₂:=he i (-1) (by simp [U])
 rw [sub_neg_eq_add] at h₂
 rw [show -804*y=-402*y+-402*y by ring,ui,
  show (a i).slope (qma z)^2-1=
    ((a i).slope (qma z)-1)*((a i).slope (qma z)+1) by ring,us]
 exact (wi h₁ (kn _)).trans
  (mul_lt_mul_of_pos_left h₂ ((kn _).trans h₁))
end qa.Scale
namespace qa.Scale
open qb Real
variable {P S:FF CC} {R:FF qf} {q C y t:RR} {G:qb->Prop} {ι:Type*} [Fintype ι] {a:ι->qc P}
def bins (a:ι->qc P) (t:RR) (z:qf) (i:ι×Bool):=
 Axes.plane.cell ((exp (2*t):CC)*(a i.1).slope (qma z)) i.2
omit [Fintype ι] in
lemma qfK {z z':qf} (ht:1<=t) (hb:bins a t z=bins a t z') (i:ι):
  ‖(a i).slope (qma z)-(a i).slope (qma z')‖<=exp (-t):=by
 have he:=Axes.plane.near (x:=(exp (2*t):CC)*(a i).slope (qma z))
  (y:=(exp (2*t):CC)*(a i).slope (qma z')) (funext fun b=>congrFun hb (i,b))
 rw [<-wb,us,kj,norm_of_nonneg (kn _).le] at he
 apply kw _ (kn (2*t))
 rw [<-ui,show 2*t+-t=t by ring]
 exact he.trans (by linarith [uL t])
omit [Fintype ι] in
lemma qp.qcL (hf:qp P q a S G) (h:qmb #P q C)
  (ht:qlZ q 1<=t) {z:qf} (hg:G (qma z)) (i:ι):
  ‖(exp (2*t):CC)*(a i).slope (qma z)‖<=exp (3*t):=by
 rw [us,kj,norm_of_nonneg (kn _).le]
 have hm:Cap ‖(a i).slope (qma z)‖ (qlZ q 1):=
  ⟨kh _,((hf.band _ hg i).relax h).1⟩
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith
set_option maxHeartbeats 1800000 in
lemma qp.qfJ (hf:qp P q a S G) (h:qmb #P q C)
  (hd:Size q ι) (ht:qlZ q 1<=t) (hy:10*qlZ q 1*t<=y)
  (hg:∀ z∈R,G (qma z)):((R.image (bins a t)).card:RR)<=exp y:=by
 let m:=⌈exp (4*t)⌉₊
 have ht':1000<=t:=by
  linarith [h.size,h.qy (wE (1:RR))]
 have hb:exp (3*t)+exp (3*t)+1<=m:=by
  apply kl _ (wf _)
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_self,max_eq_left (by linarith:0<=3*t+1)]
  linarith
 apply (jz (m:=m) ?_).trans
 ·have hc:Cap (m:RR) (4*t+1):=(Cap.unit _).ceil (by linarith)
  have he:2*(m:RR)+1<=exp (5*t):=by
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    rw [max_eq_left (by linarith:0<=100+(4*t+1))]
    linarith
  unfold qB
  apply (ku (by positivity) he _).trans
  rw [<-uf,kK,zR,zS,ul,
    wg]
  have hd':(kd ι:RR)<=qlZ q 1:=by simpa [qlZ] using hd.le
  apply kl _ hy
  nlinarith [kb hd' (show 0<=t by linarith)]
 intro x hx x' hx' i
 obtain ⟨z,hz,rfl⟩:=kg.mp hx
 obtain ⟨z',hz',rfl⟩:=kg.mp hx'
 exact (Axes.plane.gap _ _ i.2).trans
  ((wM (ut (hf.qcL h ht (hg _ hz) i.1)
    (hf.qcL h ht (hg _ hz') i.1)) 1).trans hb)
set_option maxHeartbeats 1800000 in
lemma qp.qbK (hf:qp P q a S G) (h:qmb #P q C)
  (hd:Size q ι) (ht:qlZ q 1<=t) (hy:10*qlZ q 1*t<=y) (hy':Range q y)
  (hr:R⊆all S) (hg:∀ z∈R,G (qma z)) (hb:toll P<(#R:RR)):
  ∃ z∈R,∃ z'∈R,∀ i,exp (-402*y) < ‖(a i).slope (qma z')-(a i).slope (qma z)‖∧
    ‖(a i).slope (qma z')-(a i).slope (qma z)‖<=exp (-t):=by
 have ht':1<=t:=by linarith [h.qy (wE (1:RR)),h.size]
 have hy₁:qlZ q 1<=y:=by nlinarith only [hy,ht',qh q 1]
 have hy₂:0<y:=(qh _ _).trans_le hy₁
 have he:exp y*(exp (-10*y)*toll P) < (#R:RR):=by
  rw [<-ks,<-ui]
  exact wq (wd (by unfold toll;positivity)
    (exp_le_one_iff.mpr (by linarith))) hb
 obtain ⟨u,hu⟩:=qhj (X:=R) (b:=exp (-10*y)*toll P) (bins a t) (by unfold toll;positivity)
  (hf.qfJ h hd ht hy hg) he
 obtain ⟨z,hz⟩:=card_pos.mp (kB.mp (lt_trans
  (show (0:RR) < exp (-10*y)*toll P by have:=h.pos;unfold toll;positivity) hu))
 obtain ⟨hz,hz'⟩:=kc.mp hz
 let U (i:ι):=({(a i).slope (qma z)}:FF CC)
 have hs (i):((U i).card:RR)<=exp y:=by simpa [U] using Real.one_le_exp hy₂.le
 have hn (i):∀ w∈U i,exp (-y)<=‖w‖:=by
  intro w hw
  obtain rfl:=mem_singleton.mp hw
  apply kC _ (kn (qlZ q 1))
  rw [<-ui]
  exact (exp_le_one_iff.mpr (by linarith)).trans ((hf.band _ (hg z hz) i).relax h).2
 obtain ⟨z',hz₁,hw⟩:=hf.avoid h hd hy' ((ki (fun z=>bins a t z=u) R).trans hr)
  (fun _ hz=>hg _ (kc.mp hz).1) hu U hs hn
 obtain ⟨hz₁,hz₂⟩:=kc.mp hz₁
 exact ⟨z,hz,z',hz₁,fun i=>
  ⟨hw i _ (wB _),qfK (a:=a) (z:=z') (z':=z) ht' (hz₂.trans hz'.symm) i⟩⟩
end qa.Scale
namespace qa.qE
open qa.qd
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] {D:Module.End RR V} {m N:ℕ} {A B:RR} {w s:ℕ->RR} {u:V}
structure jf (D:Module.End RR V) (m:ℕ) (w:ℕ->RR) (A:RR):Prop where
 pos:0< m
 nonneg:0<=A
 coeff:∀ j < m,|w j|<=A
 identity:∀ x,x=∑ j∈range m,w j • ((D^(j+1)) x)
def qV (m N:ℕ) (A:RR) (s:ℕ->RR):=
 |s 0|<=N∧∀ j:ℕ,0<j->|s j|<=((m-j:ℕ):RR)*A
def next (w s:ℕ->RR) (m j:ℕ):=
 if j< m then s (j+1)+(s 0-(⌊s 0⌋:RR))*w j else 0
lemma qgX {t:RR} (ht:|t|<=N):⌊t⌋∈interval N:=by
 rw [interval,mem_Icc]
 obtain ⟨h₁,h₂⟩:=kO.mp ht
 constructor
 ·exact Int.le_floor.mpr (by push_cast;exact h₁)
 have hh:=Int.floor_le_floor h₂
 simpa using hh
lemma qV.bound (hs:qV m N A s) (hA:0<=A) (hN:(m:RR)*A<=N) (j:ℕ):
  |s j|<=N:=by
 by_cases hj:j=0
 ·exact hj.symm ▸ hs.1
 exact (hs.2 j (by omega)).trans
  ((kb (by exact_mod_cast Nat.sub_le m j) hA).trans hN)
lemma qV.carry (hs:qV m N A s) (h:jf D m w A) (j:ℕ):
  |next w s m j|<=((m-j:ℕ):RR)*A:=by
 unfold next
 split_ifs with hj
 ·apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hr:|s 0-(⌊s 0⌋:RR)|<=1:=by
    rw [kO];constructor <;> linarith [uu (s 0),kA (s 0)]
  have he:m-j=m-(j+1)+1:=by omega
  rw [he,um,zj,uN]
  exact kr (hs.2 _ (by omega))
    (kP hr (h.coeff _ hj) (kM _) zq)
 rw [abs_zero]
 exact kG (ke _) h.nonneg
lemma qV.step (hs:qV m N A s) (h:jf D m w A) (hN:(m:RR)*A<=N):
  qV m N A (next w s m):=
 ⟨(hs.carry h 0).trans (by simpa using hN),fun j _=>hs.carry h j⟩
def value (D:Module.End RR V) (u:V) (m:ℕ) (s:ℕ->RR):=
 ∑ j∈range m,s j • ((D^j) u)
lemma qV.qlm (hs:qV m N A s) (hm:0< m):s m=0:=by
 have he:=hs.2 m hm
 simpa using he
lemma qV.shift (hs:qV m N A s) (hm:0< m) (D:Module.End RR V) (u:V):
  (∑ j∈range m,s (j+1) • ((D^(j+1)) u))+s 0 • u=value D u m s:=by
 have he:=sum_range_succ' (fun j=>s j • ((D^j) u)) m
 rw [sum_range_succ] at he
 simpa only [value,hs.qlm hm,zero_smul,wV,pow_zero,Module.End.one_apply]
  using he.symm
lemma qV.qgo (hs:qV m N A s) (h:jf D m w A) (u:V):
  value D u m s=⌊s 0⌋ • u+D (value D u m (next w s m)):=by
 have hh:
    D (value D u m (next w s m))=
      (∑ j∈range m,s (j+1) • ((D^(j+1)) u))+(s 0-(⌊s 0⌋:RR)) • u:=by
  unfold value
  rw [map_sum]
  conv_rhs=>
    rhs
    rw [h.identity u,smul_sum]
  rw [<-ux]
  apply kF rfl
  intro j hj
  rw [zD,next,if_pos (mem_range.mp hj),add_smul,mul_smul,
    wN,Module.End.mul_apply]
 rw [hh,<-hs.shift h.pos D u,sub_smul,Int.cast_smul_eq_zsmul]
 abel
lemma qV.size (hs:qV m N A s) (hA:0<=A) (hN:(m:RR)*A<=N)
  (hd:∀ x,‖D x‖<=‖x‖) (hu:(N:RR)*‖u‖<=B):
  ‖value D u m s‖<=m*B:=by
 unfold value
 apply (norm_sum_le _ _).trans
 rw [<-ky]
 have he (j:ℕ):‖(D^j) u‖<=‖u‖:=by
  simpa using qiU (D:=D) (r:=1) (by simpa) zq j u
 apply kl (zN _ _ B ?_)
 ·rw [card_range]
 intro j _
 rw [wO,kz]
 exact (kP (hs.bound hA hN j) (he j) (kh _) (ke _)).trans hu
def segment (u:V) (N:ℕ):Set V:={x | ∃ t:RR,|t|<=N∧t • u=x}
def lineBody (D:Module.End RR V) (u:V) (m N:ℕ) (A:RR):Set V:=
 {x | ∃ s:ℕ->RR,qV m N A s∧value D u m s=x}
lemma jf.qjR (h:jf D m w A):
  segment u N⊆lineBody D u m N A:=by
 rintro _ ⟨t,ht,rfl⟩
 let s:ℕ->RR:=fun j=>if j=0 then t else 0
 have hs:qV m N A s:=by
  refine ⟨by simpa [s] using ht,fun j hj=> ?_⟩
  simp only [s,if_neg (ne_of_gt hj),abs_zero]
  exact kG (ke _) h.nonneg
 refine ⟨s,hs,?_⟩
 unfold value
 rw [sum_eq_single_of_mem 0 (mem_range.mpr h.pos)]
 ·simp [s]
 intro j _ hj
 simp [s,hj]
lemma jf.qhK (h:jf D m w A) (hN:(m:RR)*A<=N)
  {x:V} (hx:x∈lineBody D u m N A):
  ∃ i∈interval N,∃ y∈lineBody D u m N A,x=i • u+D y:=by
 obtain ⟨s,hs,rfl⟩:=hx
 exact ⟨_,qgX hs.1,_,⟨_,hs.step h hN,rfl⟩,hs.qgo h u⟩
end qa.qE
end
section
open Finset qa.qd
open scoped Pointwise
namespace qa.qE
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [AddCommGroup G] [DecidableEq G] {D:Module.End RR V} {m N k:ℕ} {A B:RR} {w:ℕ->RR} {u:V} {U F:FF G} {K T:Set V} {φ:G→+V}
lemma qeH (u:V) (N:ℕ):
  segment u N=(LinearMap.toSpanSingleton RR V u) '' Set.Icc (-(N:RR)) N:=by
 ext x
 simp [segment,Set.mem_image,kO]
lemma qjP:Convex RR (segment u N):=by
 rw [qeH]
 exact (convex_Icc _ _).linear_image _
lemma qjO:IsCompact (segment u N):=by
 rw [qeH]
 exact isCompact_Icc.image (show Continuous (fun t:RR=>t • u) by fun_prop)
lemma qjQ {x:V} (hx:x∈segment u N): -x∈segment u N:=by
 obtain ⟨t,ht,rfl⟩:=hx
 exact ⟨-t,by simpa using ht,neg_smul _ _⟩
lemma qjS:(0:V)∈segment u N:=⟨0,by simp,zero_smul ..⟩
structure Body (D:Module.End RR V) (φ:G→+V) (U F:FF G)
  (K T:Set V) (b:RR):Prop where
 compact:IsCompact K
 convex:Convex RR K
 zero:0∈K
 neg:∀ x∈K,-x∈K
 sub:K⊆T
 bounded:∀ x∈T,‖x‖<=b
 cover:∀ z∈U,∃ f∈F,φ z - φ f∈K
 step:∀ x∈T,∃ z∈U,∃ y∈T,x=φ z+D y
omit [DecidableEq G] in
lemma base (D:Module.End RR V) (φ:G→+V):
  Body D φ {0} {0} {0} {0} 0:=by
 exact ⟨isCompact_singleton,convex_singleton _,rfl,by simp,Set.Subset.rfl,by simp,by simp,by simp⟩
lemma Body.short (h:Body D φ U F K T B) (v:G) (n:ℕ):
  Body D φ (extend U v n) (extend F v n) K T B:=by
 refine ⟨h.compact,h.convex,h.zero,h.neg,h.sub,h.bounded,?_,?_⟩
 ·intro z hz
  obtain ⟨i,hi,t,ht,rfl⟩:=ja.mp hz
  obtain ⟨f,hf,he⟩:=h.cover _ ht
  exact ⟨_,ja.mpr ⟨i,hi,f,hf,rfl⟩,by simpa only [wC,jl] using he⟩
 intro x hx
 obtain ⟨z,hz,y,hy,he⟩:=h.step _ hx
 exact ⟨z,qaz _ _ _ hz,y,hy,he⟩
set_option maxHeartbeats 1800000 in
lemma Body.long (h:Body D φ U F K T B) (v:G) (n:ℕ) (hw:jf D m w A)
  (hn:(m:RR)*A<=n) (hd:∀ x,‖D x‖<=‖x‖) {b:RR} (hb:(n:RR)*‖φ v‖<=b):
  Body D φ (extend U v n) F (segment (φ v) n+K) (lineBody D (φ v) m n A+T)
    (m*b+B):=by
 refine ⟨qjO.add h.compact,qjP.add h.convex,
  by simpa using Set.add_mem_add (qjS (u:=φ v) (N:=n)) h.zero,?_,
  Set.add_subset_add hw.qjR h.sub,?_,?_,?_⟩
 ·intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩:=Set.mem_add.mp hx
  simpa only [neg_add] using Set.add_mem_add (qjQ ha) (h.neg _ hc)
 ·intro x hx
  obtain ⟨a,⟨s,hs,rfl⟩,c,hc,rfl⟩:=Set.mem_add.mp hx
  exact norm_add_le_of_le (hs.size hw.nonneg hn hd hb) (h.bounded _ hc)
 ·intro z hz
  obtain ⟨i,hi,t,ht,rfl⟩:=ja.mp hz
  obtain ⟨f,hf,he⟩:=h.cover _ ht
  refine ⟨f,hf,?_⟩
  rw [wC,map_zsmul,add_sub_assoc]
  exact Set.add_mem_add ⟨(i:RR),qdA hi,Int.cast_smul_eq_zsmul ..⟩ he
 intro x hx
 obtain ⟨a,ha,c,hc,rfl⟩:=Set.mem_add.mp hx
 obtain ⟨i,hi,l,hl,h₁⟩:=hw.qhK hn ha
 obtain ⟨z,hz,y,hy,h₂⟩:=h.step c hc
 refine ⟨_,ja.mpr ⟨i,hi,z,hz,rfl⟩,_,Set.add_mem_add hl hy,?_⟩
 rw [h₁,h₂,wC,wC,map_zsmul]
 abel
omit [DecidableEq G] in
lemma Body.mono (h:Body D φ U F K T B) {b:RR} (hb:B<=b):
  Body D φ U F K T b:=
 {h with bounded:=fun _ hx=>(h.bounded _ hx).trans hb}
set_option maxHeartbeats 1800000 in
lemma jf.body (h:jf D m w A) (hd:∀ x,‖D x‖<=‖x‖)
  (hN:(m:RR)*A<=N) (hg:qI G) (hu:Boxed k U) (φ:G→+V)
  (hb:∀ z∈U,‖φ z‖<=B):
  ∃ F K T,#F<=(2*N+1)^k∧Body D φ U F K T (k*(m:RR)*B):=by
 induction hu with
 | base hz hs=>
  rw [hg.singleton hz hs]
  exact ⟨{0},{0},{0},by simp,by simpa using base D φ⟩
 | @step k U v n hu _ ih=>
  obtain ⟨F,K,T,hf,ht⟩:=ih (fun z hz=>hb z (qaz _ _ _ hz))
  have h₁:(n:RR)*‖φ v‖<=B:=by
    have hn:(n:ℤ)∈interval n:=by simp [interval]
    have hv:=hb _ (ja.mpr ⟨n,hn,0,hu.jy,rfl⟩)
    simpa only [wV,map_zsmul,norm_zsmul RR,Int.cast_natCast,Real.norm_natCast] using hv
  have h₂:0<=B:=(kG (ke _) (kh _)).trans h₁
  by_cases hn:N<=n
  · refine ⟨F,segment (φ v) n+K,lineBody D (φ v) m n A+T,hf.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),?_⟩
    have ht':=ht.long v n h (hN.trans (kk.mpr hn)) hd h₁
    convert ht' using 1
    push_cast
    ring
  refine ⟨extend F v n,K,T,?_,(ht.short v n).mono ?_⟩
  · have he:(extend F v n).card<=(2*n+1)*#F:=
      kD.trans_eq (by rw [ud,qdB])
    rw [wN]
    exact he.trans (Nat.mul_le_mul (by omega) hf)
  push_cast
  gcongr
  linarith
end qa.qE
end
section
open Finset
open scoped ComplexConjugate
namespace qa.qE
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace RR V] {ι:Type*} {D:Module.End RR V} {A B:RR} {m:ℕ}
def factor (m:ℕ) (w:ℕ->CC) (a:CC) (j:ℕ):=
 (if j<=m then w j else 0)-(if j=0 then 0 else w (j-1)*a)
lemma qgN {w:ℕ->CC} {a:CC} (hw:∀ j,‖w j‖<=B) (ha:‖a‖<=A)
  (j:ℕ):‖factor m w a j‖<=B*(1+A):=by
 have h₁:0<=B:=(kh _).trans (hw j)
 have h₂:0<=A:=(kh _).trans ha
 rw [mul_add,wl]
 apply ut
 ·split_ifs
  ·exact hw _
  simpa using h₁
 split_ifs
 ·simpa using kG h₁ h₂
 rw [us]
 exact kP (hw _) ha (kh _) h₁
lemma qgO (m:ℕ) (w:ℕ->CC) (a z:CC):
  ∑ j∈range (m+1+1),factor m w a j*z^j=
    (∑ j∈range (m+1),w j*z^j)*(1-a*z):=by
 simp only [factor,sub_mul,sum_sub_distrib,wb,wl]
 congr 1
 ·rw [sum_range_succ,if_neg (by omega:¬m+1<=m),uM,wV]
  refine kF rfl fun j hj=> ?_
  rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
 rw [sum_range_succ',if_pos rfl,uM,wV,wr]
 refine kF rfl fun j _=> ?_
 rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,zr]
 ring
lemma jB (F:FF CC)
  (hf:∀ z∈F,z≠0∧‖z⁻¹‖<=A):
  ∃ w:ℕ->CC,w 0=1∧(∀ j,‖w j‖<=(1+A)^#F)∧
    ∀ z∈F,(∑ j∈range (#F+1),w j*z^j)=0:=by
 induction F using wk with
 | empty=>exact ⟨fun _=>1,rfl,by simp,by simp⟩
 | @insert z F hz ih=>
  obtain ⟨w,h₀,hw,he⟩:=ih fun z hz=>hf z (mem_insert_of_mem hz)
  obtain ⟨hne,hz'⟩:=hf _ (uQ _ _)
  rw [uF hz]
  refine ⟨factor #F w z⁻¹,by simp [factor,h₀],?_,?_⟩
  · intro j
    rw [zr]
    exact qgN hw hz' _
  intro u hu
  rw [qgO]
  rcases mem_insert.mp hu with rfl | hu
  ·rw [wQ hne,sub_self,wA]
  rw [he u hu,uM]
lemma weights (F:FF CC)
  (hf:∀ z∈F,z≠0∧‖z⁻¹‖<=A)
  (hc:∀ z∈F,conj z∈F):
  ∃ w:ℕ->RR,(∀ j,|w j|<=(1+A)^#F)∧
    ∀ z∈F,(∑ j∈range #F,(w j:CC)*z^(j+1))=1:=by
 obtain ⟨v,hv,hb,he⟩:=jB F hf
 refine ⟨fun j=> -(v (j+1)).re,fun j=> ?_,fun z hz=> ?_⟩
 ·rw [abs_neg]
  exact (uD _).trans (hb _)
 have hr:=qju (he z hz) (he _ (hc z hz))
 rw [sum_range_succ',hv] at hr
 simp only [Complex.one_re,Complex.ofReal_one,pow_zero,wl] at hr
 simp only [Complex.ofReal_neg,neg_mul,sum_neg_distrib]
 exact (neg_eq_iff_add_eq_zero.mpr hr)
structure vw (D:Module.End RR V) (f:ι->V→ₗ[RR] CC) (e:ι->CC):Prop where
 vI:∀ x y,(∀ i,f i x=f i y)->x=y
 intertwine:∀ i x,f i (D x)=e i*f i x
variable {f:ι->V→ₗ[RR] CC} {e:ι->CC}
lemma vw.power (h:vw D f e) (i:ι) (j:ℕ) (x:V):
  f i ((D^j) x)=e i^j*f i x:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw [wN,Module.End.mul_apply,h.intertwine,ih,wN,ks]
set_option maxHeartbeats 1800000 in
lemma vw.relation (h:vw D f e) [Fintype ι] [Nonempty ι]
  (ha:0<=A) (he:∀ i,(e i)≠0∧‖(e i)⁻¹‖<=A):
  ∃ m ≤ 2*kd ι,∃ w,jf D m w ((1+A)^m):=by
 let S:=univ.image e
 let F:=S∪S.image (starRingEnd CC)
 have hn:S.Nonempty:=univ_nonempty.image e
 have hm:#F<=2*kd ι:=by
  have h₁:#S<=kd ι:=kD.trans_eq wn
  have h₂:(S.image (starRingEnd CC)).card<=#S:=kD
  exact (uj _ _).trans (by omega)
 have hs:∀ z∈S,z≠0∧‖z⁻¹‖<=A:=by
  intro z hz
  obtain ⟨i,_,rfl⟩:=kg.mp hz
  exact he i
 have ht:∀ z∈F,z≠0∧‖z⁻¹‖<=A:=by
  intro z hz
  rcases mem_union.mp hz with hz|hz
  ·exact hs z hz
  obtain ⟨v,hv,rfl⟩:=kg.mp hz
  simpa [zb] using hs v hv
 have hc:∀ z∈F,conj z∈F:=by
  intro z hz
  rcases mem_union.mp hz with hz|hz
  ·exact ue _ (kf _ hz)
  obtain ⟨v,hv,rfl⟩:=kg.mp hz
  rw [zl]
  exact ub _ hv
 obtain ⟨w,hw,hr⟩:=weights F ht hc
 refine ⟨#F,hm,w,card_pos.mpr (hn.mono wh),by positivity,
  fun j _=>hw j,fun x=> ?_⟩
 apply h.vI
 intro i
 have hi:=hr (e i) (ub _ (kf _ (wt i)))
 rw [map_sum]
 simp only [zD,zT,h.power,<-ks,<-wr,hi,uG]
end qa.qE
end
section
open Finset qa.qd
open scoped Pointwise
namespace qa.qE
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [AddCommGroup G] {D:Module.End RR V} {m N k:ℕ} {A B r L:RR} {w:ℕ->RR} {X U F H:FF G} {K T:Set V} {φ:G→+V}
def Wide (X:FF G) (φ:G→+V) (L r:RR):=
 ∀ f:V→L[RR] RR,‖f‖=1->∀ C:FF RR,(C.card:RR)<=L->
  ∃ x∈X,∀ c∈C,r < |f (φ x)-c|
variable [DecidableEq G]
set_option maxHeartbeats 1800000 in
lemma Body.ball (h:Body D φ U F K T B) (hw:Wide X φ L (2*r))
  (hx:X⊆H+(U-U)) (hc:(#H:RR)*#F^2<=L):
  Metric.closedBall 0 r⊆T:=by
 intro x hxr
 have hx':‖x‖<=r:=by simpa using hxr
 apply h.sub
 by_contra he
 obtain ⟨f,hf,hk⟩:=separate h.compact h.convex h.zero h.neg he
 let C:=(H+(F-F)).image (fun b=>f (φ b))
 have hC:(C.card:RR)<=L:=by
  have ht:C.card<=#H*(#F*#F):=kD.trans
    (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))
  exact (kk.mpr ht).trans (by push_cast;simpa only [sq] using hc)
 obtain ⟨z,hz,hh⟩:=hw f hf C hC
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp (hx hz)
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hb
 obtain ⟨i,hi,he₁⟩:=h.cover u hu
 obtain ⟨j,hj,he₂⟩:=h.cover v hv
 have ht:=hh _ (kf (fun b=>f (φ b)) (add_mem_add ha (wS hi hj)))
 have h₁:=(hk _ he₁).trans hx'
 have h₂:=(hk _ he₂).trans hx'
 simp only [wC,uK,jl] at ht h₁ h₂
 rw [show f (φ u)-f (φ v)-(f (φ i)-f (φ j))=
  (f (φ u)-f (φ i))-(f (φ v)-f (φ j)) by ring] at ht
 exact ht.not_ge ((abs_sub _ _).trans (by linarith))
lemma jf.qhc (h:jf D m w A) (hd:∀ x,‖D x‖<=‖x‖)
  (hN:(m:RR)*A<=N) (hg:qI G)
  (hs:Small X k) (hw:Wide X φ L (2*r))
  (hc:Real.exp (9*k+loss k)*((2*(N:RR)+1)^(qz k))^2<=L)
  (hb:∀ z∈4 • X - 4 • X,‖φ z‖<=B) (hB:0<=B):
  ∃ T:Set V,Metric.closedBall 0 r⊆T∧
    (∀ x∈T,‖x‖<=(qz k:RR)*m*B)∧
    ∀ x∈T,∃ z∈4 • X - 4 • X,∃ y∈T,x=φ z+D y:=by
 obtain ⟨j,hj,U,hu,hU,_,H,_,hh,hx⟩:=hs.cover hg
 obtain ⟨F,K,T,hf,ht⟩:=h.body hd hN hg hU φ (fun z hz=>hb z (hu hz))
 have hf':(#F:RR)<=(2*(N:RR)+1)^(qz k):=by
  exact_mod_cast hf.trans (Nat.pow_le_pow_right (by omega) hj)
 refine ⟨T,ht.ball hw hx (kl ?_ hc),fun x hxt=>(ht.bounded _ hxt).trans ?_,?_⟩
 ·gcongr
 ·gcongr
 intro x hxt
 obtain ⟨z,hz,y,hy,he⟩:=ht.step _ hxt
 exact ⟨z,hu hz,y,hy,he⟩
end qa.qE
end
section
open Finset qa.qd Real
open scoped Pointwise
namespace qa.qE
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace RR V] [AddCommGroup G] [DecidableEq G] {D M M':Module.End RR V} {k:ℕ} {r a b B δ:RR} {X Y:FF G} {T:Set V} {φ:G→+V}
def jV (X:FF G) (φ:G→+V) (M:Module.End RR V) (a δ:RR):=
 ∃ Y⊆X,(#X:RR)<=exp a*#Y∧
  ∀ u∈Y,∀ v∈Y,∃ d∈X-X,‖M (φ (u-v)) - φ d‖<=δ
set_option maxHeartbeats 1800000 in
lemma jV.cover (h:jV X φ M a δ) (hs:Small X k):
  ∃ F:FF G,(#F:RR)<=exp (3*k+a)∧
    ∀ x∈X-X,∃ f∈F,∃ d∈X-X,‖M (φ x)-(M (φ f)+φ d)‖<=δ:=by
 obtain ⟨Y,hy,hc,ht⟩:=h
 have hn:Y.Nonempty:=by
  have h₀:0<(#X:RR):=kB.mpr (card_pos.mpr hs.nonempty)
  by_contra hh
  rw [not_nonempty_iff_eq_empty.mp hh,zf,wy,wA] at hc
  exact h₀.not_ge hc
 have he:((X-X+Y).card:RR)<=exp (3*k+a)*#Y:=by
  have hi:X-X+Y⊆2 • X - 1 • X:=by
    intro x hx
    obtain ⟨y,hy',z,hz,rfl⟩:=mem_add.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hy'
    rw [sub_add_eq_add_sub,two_nsmul,one_nsmul]
    exact wS (add_mem_add hu (hy hz)) hv
  apply (kk.mpr (km hi)).trans
  apply (hs.qmf 2 1).trans
  rw [kL,ks]
  have hh:(↑(2:ℕ)+↑(1:ℕ):RR)=3:=by norm_num
  rw [hh]
  exact ka hc (kn _).le
 obtain ⟨F,_,hf,hu⟩:=ruzsa_covering_add hn he
 refine ⟨F,hf,fun x hx=> ?_⟩
 obtain ⟨f,hf',y,hy',rfl⟩:=mem_add.mp (hu hx)
 obtain ⟨u,h₁,v,h₂,rfl⟩:=mem_sub.mp hy'
 obtain ⟨d,hd,hh⟩:=ht u h₁ v h₂
 exact ⟨f,hf',d,hd,by rw [wC,wC,jl];exact hh⟩
lemma qkx (hs:Small X k):
  ∃ F:FF G,(#F:RR)<=exp (13*k)∧6 • X - 6 • X⊆F+(X-X):=by
 have he:((6 • X - 6 • X+X).card:RR)<=exp (13*k)*#X:=by
  have hh:6 • X - 6 • X+X=7 • X - 6 • X:=by
    rw [sub_add_eq_add_sub,show (7:ℕ)=6+1 by rfl,wR X 6]
  rw [hh]
  convert hs.qmf 7 6 using 2
  norm_num
 obtain ⟨F,_,hf,hc⟩:=ruzsa_covering_add hs.nonempty he
 exact ⟨F,hf,hc⟩
def qbt (X:FF G) (φ:G→+V) (D:Module.End RR V) (b δ:RR):=
 ∃ F:FF V,(#F:RR)<=exp b∧
  ∀ z∈4 • X - 4 • X,∀ x∈X-X,∃ f∈F,∃ y∈X-X,
    ‖φ z+D (φ x)-(f+φ y)‖<=δ
set_option maxHeartbeats 1800000 in
lemma qkV (hs:Small X k) (h₁:jV X φ M a δ) (h₂:jV X φ M' a δ):
  qbt X φ (M-M') (19*k+2*a) (2*δ):=by
 obtain ⟨F,hf,hu⟩:=h₁.cover hs
 obtain ⟨H,hh,hv⟩:=h₂.cover hs
 obtain ⟨I,hi,hw⟩:=qkx hs
 let p:=fun s:(G×G)×G=>M (φ s.1.1)-M' (φ s.1.2)+φ s.2
 refine ⟨((F×ˢ H)×ˢ I).image p,?_,?_⟩
 ·apply (kk.mpr kD).trans
  rw [ud,ud,ul,ul]
  have h:=kP (kP hf hh (ke _) (kn _).le)
    hi (ke _) (by positivity)
  rw [<-kL,<-kL] at h
  exact h.trans_eq (congrArg exp (by ring))
 intro z hz x hx
 obtain ⟨f,hf',d,hd,h₁'⟩:=hu _ hx
 obtain ⟨g,hg',e,he,h₂'⟩:=hv _ hx
 obtain ⟨i,hi',y,hy,hj⟩:=mem_add.mp (hw (qcw hz hd he))
 refine ⟨_,kf p (a:=((f,g),i)) (kq.mpr ⟨kq.mpr ⟨hf',hg'⟩,hi'⟩),y,hy,?_⟩
 have hj':=congrArg φ hj
 simp only [wC,uK] at hj'
 change ‖φ z+(M (φ x)-M' (φ x)) -
  (M (φ f)-M' (φ g)+φ i+φ y)‖<=_
 rw [show φ z+(M (φ x)-M' (φ x))-(M (φ f)-M' (φ g)+φ i+φ y)=
    (M (φ x)-(M (φ f)+φ d))-(M' (φ x)-(M' (φ g)+φ e)) by
  rw [add_assoc (M (φ f)-M' (φ g)),hj']
  abel,zM]
 exact ut h₁' h₂'
set_option maxHeartbeats 1800000 in
lemma qbt.iterate (h:qbt X φ D b δ)
  (hn:X.Nonempty) (hd:∀ x,‖D x‖<=r*‖x‖) (hr:0<=r) (hr':r<=1/2)
  (hδ:0<=δ) (hb:∀ x∈T,‖x‖<=B)
  (ht:∀ x∈T,∃ z∈4 • X - 4 • X,∃ y∈T,x=φ z+D y) (n:ℕ):
  ∃ E:FF V,(#E:RR)<=exp (n*b)∧
    ∀ x∈T,∃ f∈E,∃ u∈X-X,‖x-(f+φ u)‖<=2*δ+r^n*B:=by
 obtain ⟨F,hf,hu⟩:=h
 induction n with
 | zero=>
  obtain ⟨z,hz⟩:=hn
  refine ⟨{0},by simp,fun x hx=>⟨0,wB _,_,wS hz hz,?_⟩⟩
  simp only [sub_self,map_zero,wV,sub_zero,pow_zero,uG]
  linarith [hb x hx]
 | succ n ih=>
  obtain ⟨E,he,hh⟩:=ih
  let p:=fun s:V×V=>s.1+D s.2
  refine ⟨(F×ˢ E).image p,?_,?_⟩
  · apply (kk.mpr kD).trans
    rw [ud,ul]
    apply (kP hf he (ke _) (kn _).le).trans_eq
    rw [<-kL,Nat.cast_succ]
    congr 1
    ring
  intro x hx
  obtain ⟨z,hz,y,hy,rfl⟩:=ht _ hx
  obtain ⟨e,he',u,h₁,h₂⟩:=hh _ hy
  obtain ⟨f,hf',v,h₃,h₄⟩:=hu _ hz _ h₁
  refine ⟨_,kf p (a:=(f,e)) (kq.mpr ⟨hf',he'⟩),v,h₃,?_⟩
  change ‖φ z+D y-(f+D e+φ v)‖<=_
  rw [show φ z+D y-(f+D e+φ v)=
    φ z+D (φ u)-(f+φ v)+D (y-(e+φ u)) by rw [uK,wC];abel]
  apply (norm_add_le_of_le h₄ ((hd _).trans (ka h₂ hr))).trans
  rw [wN]
  nlinarith only [kb hr' hδ]
end qa.qE
end
section
open Finset qa.qd Real MeasureTheory Metric
open scoped Pointwise
namespace qa.qE
variable {G ι κ:Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι] {X:FF G} {φ:G→+(ι->RR)} {M M':Module.End RR (ι->RR)} {k n m N:ℕ} {w:ℕ->RR} {r a t B A R L δ:RR}
set_option maxHeartbeats 1800000 in
lemma jf.volume (h:jf (M-M') m w A)
  (hd:∀ x,‖(M-M') x‖<=r*‖x‖) (hr:0<=r) (hr':r<=1/2)
  (hN:(m:RR)*A<=N) (hg:qI G) (hs:Small X k)
  (h₁:jV X φ M a δ) (h₂:jV X φ M' a δ)
  (hw:Wide X φ L (2*R)) (hR:0<=R)
  (hc:exp (9*k+loss k)*((2*(N:RR)+1)^(qz k))^2<=L)
  (hb:∀ z∈4 • X - 4 • X,‖φ z‖<=B) (hB:0<=B)
  (hδ:0<=δ) (hn:r^n*((qz k:RR)*m*B)<=δ):
  R^(kd ι)<=exp (n*(19*k+2*a)+k)*#X*(5*δ)^(kd ι):=by
 obtain ⟨T,ht,hb',he⟩:=h.qhc (fun x=>
  (hd x).trans (wd (kh _) (by linarith))) hN hg hs hw hc hb hB
 obtain ⟨E,hE,hh⟩:=(qkV hs h₁ h₂).iterate hs.nonempty hd hr hr'
  (by positivity) hb' he n
 let p:=fun u:(ι->RR)×G=>u.1+φ u.2
 let C:=(E×ˢ (X-X)).image p
 have hc':(C.card:RR)<=exp (n*(19*k+2*a)+k)*#X:=by
  apply (kk.mpr kD).trans
  rw [ud,ul,kL,ks]
  exact kP hE hs.diff (ke _) (kn _).le
 apply kl _ (kb hc' (by positivity))
 apply qbo C hR (by positivity)
 intro x hx
 obtain ⟨f,hf,u,hu,hx'⟩:=hh _ (ht hx)
 exact ⟨_,kf p (a:=(f,u)) (kq.mpr ⟨hf,hu⟩),hx'.trans (by linarith)⟩
set_option maxHeartbeats 1800000 in
lemma vw.density [Fintype κ] [Nonempty κ] {f:κ->(ι->RR)→ₗ[RR] CC}
  {e:κ->CC} (h:vw (M-M') f e) (ha:0<=A)
  (he:∀ i,e i≠0∧‖(e i)⁻¹‖<=A)
  (hd:∀ x,‖(M-M') x‖<=r*‖x‖) (hr:0<=r) (hr':r<=1/2)
  (hN:(2*(kd κ:RR))*(1+A)^(2*kd κ)<=N)
  (hg:qI G) (hs:Small X k)
  (h₁:jV X φ M a δ) (h₂:jV X φ M' a δ)
  (hw:Wide X φ L (2*R)) (hR:0<=R)
  (hc:exp (9*k+loss k)*((2*(N:RR)+1)^(qz k))^2<=L)
  (hb:∀ z∈4 • X - 4 • X,‖φ z‖<=B) (hB:0<=B)
  (hδ:0<=δ) (hn:r^n*((qz k:RR)*(2*kd κ)*B)<=δ)
  (ht:exp t*(5*δ)<=R) (hpos:0<δ):
  kd ι*t<=log #X+(n*(19*k+2*a)+k):=by
 obtain ⟨m,hm,w,hw'⟩:=h.relation ha he
 have hm':(m:RR)<=2*kd κ:=by exact_mod_cast hm
 have h₃:(m:RR)*(1+A)^m<=N:=by
  apply kl _ hN
  exact kP hm' (uT (by linarith:1<=1+A) hm)
    (by positivity) (by positivity)
 have h₄:r^n*((qz k:RR)*m*B)<=δ:=by
  apply kl _ hn
  gcongr
 have hh:=hw'.volume hd hr hr' h₃ hg hs h₁ h₂ hw hR hc hb hB hδ h₄
 have hl:=(ku (by positivity) ht (kd ι)).trans hh
 rw [mul_pow] at hl
 have hx:0<(#X:RR):=kB.mpr (card_pos.mpr hs.nonempty)
 rw [wW,<-kK,kL,exp_nat_mul,exp_log hx]
 exact kC hl (by positivity)
end qa.qE
end
section
open Finset
namespace qa.Scale
open qb Real
variable {P:FF CC} {z:CC->CC} {C:RR}
open qa.qd
variable {q p y:RR} {N d:ℕ}
variable {S U:FF CC} {G:qb->Prop} {u v:RR}
variable {ι:Type*} [Fintype ι] {a:ι->qc P} {f b:ι->CC} {I:FF ι} {i:ι} {g:qb} {x y':CC}
variable {D B:RR}
variable {E:FF CC} {A:FF qb}
variable {α:Type*} [DecidableEq α] {F:CC->α} {R:FF qf}
def vi (q:RR):=exp (1000*qlZ q 160)
lemma qkG (h:qmb N q C) {x x' y y' z₁ z₂:CC}
  (hd:1<=D) (hl:vi q*D<=‖x‖)
  (h₁:‖y-z₁*x‖<=D) (h₂:‖y'-z₂*x'‖<=D)
  (hx:‖x-x'‖<=2*exp (qlZ q 160)) (hy:‖y-y'‖<=2*exp (qlZ q 160))
  (h₃:Band q z₂):
  32*(qF (qlZ q 160):RR)*‖z₁/z₂ - 1‖<=1:=
 qcS (kH (kn _) (by linarith)) hl (by positivity)
  h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
  (h.qcY (h.vU (by norm_num) (by norm_num)) (h.qj (by norm_num)) hd)
omit [DecidableEq α] in
lemma qeY {r s:qe}
  (h:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=exp (qlZ q 160))
  (hr:r∈S.offDiag) (hs:s∈S.offDiag)
  (he:(F r.1,F r.2)=(F s.1,F s.2)):
  ‖qmi z r-qmi z s‖<=2*exp (qlZ q 160):=by
 obtain ⟨hx,hy,_⟩:=kx.mp hr
 obtain ⟨hu,hv,_⟩:=kx.mp hs
 rw [qmi,qmi,wX,zM]
 exact ut (h _ hx _ hu (Prod.mk.inj he).1)
  (h _ hy _ hv (Prod.mk.inj he).2)
omit [Fintype ι] in
set_option maxHeartbeats 1800000 in
lemma qp.qkI (ha:qp P q a S G) (h:qmb #P q C)
  (hc:Cap (S.image F).card (qlZ q 159))
  (ht:∀ x∈S,∀ y∈S,F x=F y->‖z x-z y‖<=exp (qlZ q 160))
  (hd:1<=D) (hr:R⊆all S) (hg:∀ t∈R,G (qma t))
  (hl:∀ t∈R,vi q*D<=‖qmi z t.1‖)
  (hm:∀ t∈R,‖qmi z t.2-(a i).slope (qma t)*qmi z t.1‖<=D):
  (#R:RR)<=toll P:=by
 let y:=qlZ q 160
 let B:=R.image (code F)
 have hb:(#B:RR)<=exp (4*y):=by
  apply (kk.mpr (qcT hr F)).trans
  rw [Nat.cast_pow]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  unfold y;linarith [h.qj (show (159:RR)<=160 by norm_num)]
 have hx (p) (hp:p∈B):
    ((R.filter fun t=>code F t=p).card:RR)<=exp (-100*y)*#P^3:=by
  obtain ⟨r,hr',rfl⟩:=kg.mp hp
  let c:=(a i).slope (qma r)
  have he:=ha.band _ (hg _ hr') i
  have hs:=ha.slopes i y (h.vU (by norm_num) (by norm_num)) c he.ne
  apply (vQ ((ki _ _).trans hr)).trans
  apply hs
  intro g hg'
  obtain ⟨t,ht',rfl⟩:=kg.mp hg'
  obtain ⟨ht',h₁⟩:=kc.mp ht'
  have hx:=qn.mp (hr ht')
  have hy:=qn.mp (hr hr')
  refine ⟨ha.mid _ (hg _ ht'),qkG h hd (hl _ ht') (hm _ ht') (hm _ hr')
    (qeY ht hx.1 hy.1 (Prod.mk.inj h₁).1)
    (qeY ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
 apply (fibers (f:=code F) (fun _ hz=>kf _ hz) hx).trans
 rw [<-ks]
 apply wd (by positivity)
 apply (kb hb (kn _).le).trans
 rw [<-kL,exp_le_one_iff]
 linarith [show 0<y from qh ..]
lemma qp.qkJ (ha:qp P q a S G) (h:qr P q C)
  (hs:qk S G (expense q P) v) (hv:Limit P q v)
  (hc:Cap (S.image F).card (qlZ q 159))
  (ht:∀ x∈S,∀ y∈S,F x=F y->‖qmc a f x-qmc a f y‖<=exp (qlZ q 160))
  (hu:U⊆S) (hd:1<=D) (hm:∀ g,G g->osc a U (residual a g i f)<=D):
  ((qaX U (qmc a f) (vi q*D)).card:RR)<=exp (-11*q)*#P^2:=by
 apply hs.small h ha.sub hv h.qaW ((ki _ _).trans
  (uo hu hu))
 intro R hr hh
 apply ha.qkI h.toLarge hc ht hd hr (fun _ hz=>(hh _ hz).2.2)
  (fun _ hz=>(kc.mp (hh _ hz).1).2) (i:=i)
 intro t ht
 have hz:=qo (uh ha.sub) _ (hr ht)
 have h₁:=kq.mp (kc.mp (hh _ ht).1).1
 change ‖(qmc a f (left t).2-qmc a f (right t).2) -
  (a i).slope (qma t)*(qmc a f (left t).1-qmc a f (right t).1)‖<=_
 rw [<-qah (qS hz) (jp hz)]
 exact (jj _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)
def vh (q:RR) (ι:Type*) [Fintype ι]:=
 (3:RR)^(kd ι)*2*vi q
lemma qeZ (q:RR) (ι:Type*) [Fintype ι]:1<=vh q ι:=
 wz (wz
  (kJ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
  (kG (by norm_num) (qh ..).le))
set_option maxHeartbeats 1800000 in
lemma qp.qkL (ha:qp P q a E G) (h:qr P q C)
  (hs:qk E G (expense q P) v) (hv:Limit P q v)
  (hc:Cap (E.image F).card (qlZ q 159))
  (hh:∀ g,G g->g∈A)
  (hd:0<=D) (hm:vn q^#I*D<=exp (qlZ q 160)):
  ∃ U⊆E,((E\U).card:RR)<=#I*(kd ι*(exp (-5*q)*#P))∧
    ∀ f∈rows I,jN a E A F f #I D->osc a U f<=vh q ι^#I:=by
 induction I using wk generalizing D with
 | empty=>
  refine ⟨E,Subset.rfl,by simp,?_⟩
  intro f hf _
  rw [vF hf];simp [osc]
 | @insert i I hi ih=>
  rw [uF hi] at hm ⊢
  rw [zr,ks] at hm
  have hb:1<=vn q:=uI (kn _).le
  obtain ⟨U,hu,hU,hu'⟩:=ih (kG (by linarith) hd) hm
  let Good:=fun f=>f∈rows (insert i I)∧jN a E A F f (#I+1) D
  let d:=vh q ι^#I
  have hd':1<=d:=kJ (qeZ ..)
  have hm':D<=exp (qlZ q 160):=by
    apply kl _ hm
    rw [<-ks,<-zr]
    exact ug hd (kJ hb)
  have hrow (f) (hf:Good f):
      f∈rows (insert i I)∧jM a U (exp (-5*q)*#P) (2*(vi q*d)) f:=by
    have hp:0<vi q:=kn _
    have hdp:0<d:=by linarith
    refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
    apply kl _ (cropCost q P h.posq.le)
    apply ha.qkJ h hs hv hc _ hu hd' (i:=i)
    · intro g hg
      exact hu' _ (vG hf.1)
        (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
    intro x hx y hy he
    exact (hf.2 _ (qfk ..) x hx y hy he).trans hm'
  have hgp:0<vi q:=kn _
  have hd'':0<d:=by linarith
  obtain ⟨V,hv,hV,ht⟩:=combine Good (by positivity) (by positivity) hrow
  refine ⟨V,hv.trans hu,?_,?_⟩
  · apply (qat hu hv hU hV).trans
    rw [um,zj,uN,uG]
    exact kr uC (kb (kk.mpr
      (wZ _)) (by positivity))
  intro f hf hf'
  apply (ht _ ⟨hf,hf'⟩).trans
  rw [wN]
  apply kl _ (zZ (show (3:RR)^(kd ι)*(2*(vi q*d))=
    vh q ι*vh q ι^#I by unfold d vh;ring))
  exact kb (uT (by norm_num) (wZ _))
    (by positivity)
lemma Size.qkH (hs:Size q ι) (h:qmb N q C) (I:FF ι):
  vh q ι^#I<=exp (qlZ q 162):=by
 have h₁:vh q ι<=exp (qlZ q 161):=by
  have h₂:=hs.pow h univ (by norm_num:(0:RR)<=3) (by norm_num)
  rw [wn] at h₂
  unfold vh vi
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size,h.qy (show (1:RR)<=2 by norm_num),
    h.qj (show (2:RR)<=160 by norm_num),
    h.step (show (160:RR)+1<=161 by norm_num)]
 exact (ku (zero_le_one.trans (qeZ ..)) h₁ #I).trans
  ((hs.power h I 161).out (h.qj (by norm_num)))
set_option maxHeartbeats 1800000 in
lemma qkM (h:qmb N q C) (hs:Size q ι) (hf:f∈rows I)
  (hh:∀ b∈words a A f #I,Cap (occupied E (qmc a b)) (qlZ q 158)):
  ∃ (B:FF (ι->CC)) (F:CC->B-> Label),Cap (E.image F).card (qlZ q 159)∧
    jN a E A F f #I (3^#I*2):=by
 obtain ⟨B,hB,hk,ht⟩:=qcr a _ I (fun b hb=>vL hf
  (show b∈words a A f #I from hb))
 let X:=fun b:B=>squares (qmc a b.val)
 let F:=fun x b=>X b x
 refine ⟨B,F,?_,?_⟩
 ·have hu:E.image F⊆Fintype.piFinset (fun b:B=>E.image (X b)):=by
    intro t ht
    obtain ⟨x,hx,rfl⟩:=kg.mp ht
    exact Fintype.mem_piFinset.mpr fun i=>kf _ hx
  refine ⟨ke _,(kk.mpr (km hu)).trans ?_⟩
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply kl (b:=∏ _b:B,exp (qlZ q 158))
  ·exact prod_le_prod (fun _ _=>ke _)
      (fun b _=>(hh _ (hB b.property)).le)
  rw [prod_const,wn,uS]
  apply (uT (one_le_exp_iff.mpr (qh _ _).le) hk).trans
  exact (hs.power h I 158).out (h.qj (by norm_num))
 intro b hb x _ y _ he
 exact ht _ _ 2 (by norm_num) (fun u hu=>Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb
end qa.Scale
end
section
open Finset qa.qd Real
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q T:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {b:ι->CC} {g:qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
def readRow (e:ι->(κ->RR)→ₗ[RR] CC) (b:ι->CC) (x:κ->RR):=
 b ⬝ᵥ fun i=>e i x
structure jL (a:ι->qc P) (I:FF ι)
  (z:CC->κ->RR) (M:qb->Module.End RR (κ->RR))
  (e:ι->(κ->RR)→ₗ[RR] CC) (G:qb->Prop):Prop where
 complete:∀ l:(κ->RR)→ₗ[RR] RR,∃ b∈rows I,∀ x,readRow e b x=(l x:CC)
 lifts:∀ i∈I,∀ x y,e i (z x-z y)=(a i).val x-(a i).val y
 linear:∀ g,G g->∀ i∈I,∀ x,e i (M g x)=(a i).slope g*e i x
omit [Fintype κ] in
lemma qjn (e:ι->(κ->RR)→ₗ[RR] CC) (b:ι->CC) (x y:κ->RR):
  readRow e b (x-y)=readRow e b x-readRow e b y:=by
 simp only [readRow,dotProduct,uK,wb,sum_sub_distrib]
omit [Fintype κ] in
lemma jL.injective (h:jL a I z M e G) {x y:κ->RR}
  (he:∀ i∈I,e i x=e i y):x=y:=by
 ext j
 obtain ⟨b,hb,ht⟩:=h.complete (LinearMap.proj j)
 apply Complex.ofReal_injective
 change ((LinearMap.proj (φ:=fun _:κ=>RR) (R:=RR) j x:RR):CC)=_
 have hv:readRow e b x=readRow e b y:=by
  apply kF rfl
  intro i _
  dsimp only
  by_cases hi:i∈I
  ·rw [he i hi]
  rw [hb i hi,uM,uM]
 exact (ht x).symm.trans (hv.trans (ht y))
omit [Fintype κ] in
lemma jL.qmc (h:jL a I z M e G) (hb:b∈rows I) (x y:CC):
  readRow e b (z x-z y)=Scale.qmc a b x-Scale.qmc a b y:=by
 rw [Scale.qmc,Scale.qmc,<-wU]
 apply kF rfl
 intro i _
 dsimp only
 by_cases hi:i∈I
 ·rw [h.lifts _ hi];rfl
 rw [hb i hi,uM,uM]
omit [Fintype κ] in
lemma jL.move (h:jL a I z M e G) (hb:b∈rows I) (hg:G g)
  (x:κ->RR):readRow e (moved a g b) x=readRow e b (M g x):=by
 apply kF rfl
 intro i _
 dsimp only
 by_cases hi:i∈I
 ·rw [h.linear _ hg _ hi]
  exact ks ..
 simp only [moved,hb i hi,uM]
lemma jL.spectrum (h:jL a I z M e G) {g':qb} (hg:G g) (hg':G g'):
  qE.vw (M g-M g') (fun i:I=>e i.val)
    (fun i:I=>(a i.val).slope g-(a i.val).slope g') where
 vI _ _ he:=h.injective fun i hi=>he ⟨i,hi⟩
 intertwine i x:=by
  rw [LinearMap.sub_apply,uK,h.linear g hg _ i.property,
    h.linear g' hg' _ i.property,sub_mul]
def dilate (z:CC->κ->RR) (T:RR) (x:CC):=exp T • z x
def stamps (z:CC->κ->RR) (T:RR):=(Axes.realAxes κ).cell ∘ dilate z T
def qO (q:RR):=4*exp (qlZ q 1)
lemma qam (q:RR):0<qO q:=by unfold qO;positivity
structure Chart (a:ι->qc P) (I:FF ι)
  (z:CC->κ->RR) (M:qb->Module.End RR (κ->RR))
  (e:ι->(κ->RR)→ₗ[RR] CC) (G:qb->Prop)
  (q T:RR) (S:FF CC):Prop extends jL a I z M e G where
 size:Size q κ
 index:I.Nonempty
 low:qlZ q 400<=T
 high:T<=qlZ q 9000
 bound:∀ x∈S,∀ y∈S,‖z x-z y‖<=exp (T/qlZ q 100)
 thick:∀ l:(κ->RR)→L[RR] RR,‖l‖=1->
  ∃ x∈S,∃ y∈S,exp (-qlZ q 170)<=|l (z x-z y)|
 qmk:∀ g,G g->∀ x,‖M g x‖<=qO q*‖x‖
 qml:∀ g,G g->∀ x,‖x‖<=qO q*‖M g x‖
 close:∀ g,G g->∀ h,G h->
  (∀ i∈I,‖(a i).slope g-(a i).slope h‖<=exp (-qlZ q 90))->
  ∀ x,‖(M g-M h) x‖<=exp (-qlZ q 89)*‖x‖
lemma Chart.acts (h:Chart a I z M e G q T S) (hs:S⊆P) (hg:G g):
  Axes.Acts S (dilate z T) (dilate z T) g (M g).toAddMonoidHom (qO q):=by
 refine ⟨(qam _).le,h.qmk _ hg,h.qml _ hg,?_⟩
 intro x hx y hy
 change exp T • z x.2-exp T • z y.2=M g (exp T • z x.1-exp T • z y.1)
 rw [<-wL,<-wL,zD]
 congr 1
 apply h.injective
 intro i hi
 have hu:qi (S×ˢ S) g⊆qi (P×ˢ P) g:=
  ua _ (uo hs hs)
 rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]
lemma Chart.opposite (h:Chart a I z M e G q T S) (hs:S⊆P)
  {p:qf} (hp:p∈all S) (hg:G (qma p)):
  Axes.Acts S (dilate z T) (dilate z T) (qma (qa.qb.opposite p))
    (-(M (qma p)).toAddMonoidHom) (qO q):=by
 refine ⟨(qam _).le,fun x=>by
    rw [wK,norm_neg];exact h.qmk _ hg _,
  fun x=>by rw [wK,norm_neg];exact h.qml _ hg _,?_⟩
 intro x hx y hy
 change exp T • z x.2-exp T • z y.2=
  -(M (qma p) (exp T • z x.1-exp T • z y.1))
 rw [<-wL,<-wL,zD,<-smul_neg]
 congr 1
 apply h.injective
 intro i hi
 have hu:qi (S×ˢ S) (qma (qa.qb.opposite p))⊆
    qi (P×ˢ P) (qma (qa.qb.opposite p)):=
  ua _ (uo hs hs)
 rw [h.lifts _ hi,map_neg,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel _ _ (hu hx) _ (hu hy),
  (a i).opp (qo (uh hs) _ hp),neg_mul]
end qa.Scale
namespace qa.Scale
open qb
variable {P S E:FF CC} {G H:qb->Prop} {q C T v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {b:ι->CC} {A:FF qb} {g:qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
lemma Size.qes {N:ℕ} (hs:Size q κ) (h:qmb N q C) {j:RR} (hj:1<=j):
  Cap (qB κ ⌈exp (qlZ q j)⌉₊) (qlZ q (j+3/2)):=by
 refine ⟨zero_le_one.trans (qaq _ _),
  kl ?_ (hs.qbQ h hj).le⟩
 unfold qB
 rw [zR,zS]
 exact uT (by simp) (by omega)
lemma qmb.qO {N:ℕ} (h:qmb N q C):
  2*Scale.qO q+4<=exp (qlZ q (3/2)):=by
 have ht:1000*qlZ q 1<=qlZ q (3/2):=by
  unfold qlZ;((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
 unfold Scale.qO
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size,h.qy (show (1:RR)<=1 by norm_num)]
lemma Chart.pos (c:Chart a I z M e G q T S):0<T:=(qh ..).trans_le c.low
lemma Chart.diam (c:Chart a I z M e G q T S) (h:qmb #P q C)
  {x y:CC} (hx:x∈S) (hy:y∈S):
  ‖dilate z T x-dilate z T y‖<=exp (2*T):=by
 unfold dilate
 rw [<-wL,wO,wa (kn _).le]
 apply (ka (c.bound _ hx _ hy) (kn _).le).trans
 rw [<-kL,kK,zM]
 exact kr uC (div_le_self c.pos.le
  (by linarith [h.qy (show (1:RR)<=100 by norm_num),h.size]))
lemma Chart.count (c:Chart a I z M e G q T S) (h:qmb #P q C):
  Cap (S.image (stamps z T)).card (qlZ q 9004):=by
 refine ⟨ke _,kl (jz ?_)
  ((c.size.qes h (show (1:RR)<=9002 by norm_num)).out (h.qj (by norm_num)))⟩
 intro t ht u hu i
 obtain ⟨x,hx,rfl⟩:=kg.mp ht
 obtain ⟨y,hy,rfl⟩:=kg.mp hu
 apply ((Axes.realAxes κ).gap _ _ i).trans
 apply kl _ (wf _)
 apply (kr (c.diam h hx hy) uC).trans
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_left (by linarith [c.pos]:0<=2*T)]
 linarith [h.step (show (9000:RR)+1<=9002 by norm_num),
  h.qy (show (1:RR)<=9000 by norm_num),h.size,c.high]
structure qZ (P S E:FF CC) (G:qb->Prop)
  (A:FF qb) (z:CC->κ->RR) (q T v:RR):Prop where
 sub:E⊆S
 loss:((S\E).card:RR)<=exp (-10*q)*#P
 many:3*#P<=4*#E
 uniform:jv P E (stamps z T) (qmf q)
 good:∀ g∈A,G g
 covers:∀ g∈A,js P E (stamps z T) q (qmf q) g
 visible:∀ g∈A,qH P E q g
 supply:qk E (·∈A) (expense q P) v
 limit:Limit P q v
set_option maxHeartbeats 1800000 in
lemma Chart.grid (c:Chart a I z M e G q T S) (h:qr P q C)
  (ha:qp P q a S G) (hn:7*#P<=8*#S)
  (hs:qk S G (expense q P) v) (hv:Limit P q (v+2*toll P)):
  ∃ E A,qZ P S E G A z q T (v+2*toll P):=by
 let d:=(Axes.realAxes κ).data S (dilate z T) (dilate z T)
 let m:=⌈exp (qlZ q (3/2))⌉₊
 let b:=qB κ m
 have hb:Cap b (qlZ q 3):=(c.size.qes h.toLarge
  (show (1:RR)<=3/2 by norm_num)).mono (h.qj (by norm_num))
 have he:Cap (d.rows.card:RR) (qlZ q 9004):=c.count h.toLarge
 have hk:b*d.rows.card*qmf q<=qmh q^2:=by
  unfold qmh qmf
  rw [<-uf]
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  have h₁:qlZ q 9004*100<=exp (8*q):=by
    unfold qlZ;((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
  linarith [h.qj (show (3:RR)<=9004 by norm_num),
    h.qj (show (5:RR)<=9004 by norm_num),qh q 3]
 have hm:2*qO q+4<=m:=h.qO.trans (wf _)
 have h₀ (g) (hg:G g):=hk.trans (ha.mid g hg).2.1
 have hr (p) (_hp:p∈all S) (hg:G (qma p)):
    d.Ready P b (qmf q) (qma p):=
  ⟨(c.acts ha.sub hg).valence (m:=m) (Axes.realAxes κ) (by linarith only [hm]),h₀ _ hg⟩
 have hq:d.qY P b (qmf q) (vg S G):=by
  refine Axes.qbR (S:=vg S G) (z:=dilate z T) (w:=dilate z T)
    (ki _ _) (fun g=>(M g).toAddMonoidHom)
    (fun p hp=>⟨c.acts ha.sub (kc.mp hp).2.1,
      c.opposite ha.sub (kc.mp hp).1 (kc.mp hp).2.1⟩)
    (Axes.realAxes κ) hm ?_
  intro p hp g hg
  obtain ⟨_,h₁,h₂⟩:=kc.mp hp
  rcases mem_insert.mp hg with rfl|ht
  ·exact h₀ _ h₁
  rw [mem_singleton.mp ht]
  exact h₀ _ h₂
 have hv':Limit P q v:=
  kl (uI (show 0<=2*toll P by unfold toll;positivity)) hv
 obtain ⟨E,he',hl,hu,H,hh,hf⟩:=hs.uniform (d:=d) h ha.sub hv' hb (qaq _ _) hq
  (by change #P<=2*#S;omega) hr
 let A:=((all E).image qma).filter H
 have hg (g) (hg:g∈A):=hh _ (kc.mp hg).2
 refine ⟨E,A,he',hl,h.shrink he' hn hl,hu,fun g t=>(hg _ t).1,
  fun g t=>(hg _ t).2.1,fun g t=>(hg _ t).2.2,?_,hv⟩
 obtain ⟨F,hF,hR⟩:=hf
 refine ⟨F,hF,fun R hR' hh'=>hR _ hR' (fun p hp h₁=>hh' p hp ?_)⟩
 exact kc.mpr ⟨kf _ (qo uR _ (hR' hp)),h₁⟩
lemma qZ.nonempty (d:qZ P S E G A z q T v) (h:qmb #P q C):
  E.Nonempty:=card_pos.mp (by have:=d.many;have:=h.pos;omega)
end qa.Scale
namespace qa.Scale
open qb
variable {P S E U:FF CC} {G:qb->Prop} {q C T v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {f b:ι->CC} {A:FF qb} {g:qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
lemma qmb.qgC {N:ℕ} (h:qmb N q C):
  Scale.qO q<=exp (qlZ q 2):=by
 unfold Scale.qO
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.step (show (1:RR)+1<=2 by norm_num),h.size,h.qy (wE (1:RR))]
lemma Chart.word (c:Chart a I z M e G q T S) (h:qmb #P q C)
  (hg:∀ g∈A,G g) (hf:f∈rows I)
  (hl:∀ x,‖readRow e f x‖<=exp (qlZ q 190)*‖x‖)
  {j:ℕ} (hb:b∈words a A f j) (x:κ->RR):
  ‖readRow e b x‖<=exp (qlZ q 2)^j*exp (qlZ q 190)*‖x‖:=by
 induction j generalizing b x with
 | zero=>
  simp only [words,uE] at hb
  rw [hb,pow_zero,uG]
  exact hl x
 | succ j ih=>
  rcases jC.mp hb with hb|⟨g,hg',t,ht,rfl⟩
  · apply (ih hb x).trans
    gcongr
    ·exact one_le_exp_iff.mpr (qh ..).le
    ·omega
  rw [c.move (vL hf ht) (hg _ hg')]
  apply (ih ht (M g x)).trans
  have hm:=(c.qmk _ (hg _ hg') x).trans
    (kb h.qgC (kh x))
  rw [zr]
  apply (ka hm (by positivity)).trans_eq
  ring
set_option maxHeartbeats 1800000 in
lemma Chart.accurate (c:Chart a I z M e G q T S) (h:qmb #P q C)
  (hd:Size q ι) (hg:∀ g∈A,G g) (hf:f∈rows I)
  (hl:∀ x,‖readRow e f x‖<=exp (qlZ q 190)*‖x‖)
  (hb:b∈words a A f #I):
  jK (stamps z T) (qmc a b):=by
 intro x y u t he
 have hh:=qcO (Axes.realAxes κ)
  (x:=dilate z T x) (y:=dilate z T y) (s:=dilate z T u) (t:=dilate z T t) he
 unfold dilate at hh
 rw [<-wL,<-wL,<-wL,wO,wa (kn _).le] at hh
 have hv:=vL hf hb
 rw [<-c.qmc hv,<-c.qmc hv,<-qjn]
 have hj:exp (qlZ q 2)^#I*exp (qlZ q 190)*4<=exp T:=by
  have hp:=hd.power h I 2
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qj (show (2:RR)+1<=190 by norm_num),h.size,
    h.qy (show (1:RR)<=190 by norm_num),
    h.step (show (190:RR)+1<=400 by norm_num),c.low]
 apply (c.word h hg hf hl hb _).trans
 apply kw _ (kn T)
 rw [wl,wP]
 exact (ka hh (by positivity)).trans hj
lemma qZ.qiw (d:qZ P S E G A z q T v)
  (h:qmb #P q C) (hs:S⊆P)
  (hw:∀ b∈words a A f #I,jK (stamps z T) (qmc a b))
  {j:ℕ} (hj:j<=#I) (hb:b∈words a A f j):
  occupied E (qmc a b)<=exp (qlZ q 6)^j*occupied E (qmc a f):=by
 have hx (j k:ℕ) (hk:j<=k):words a A f j⊆words a A f k:=by
  induction k,hk using Nat.le_induction with
  | base=>exact Subset.rfl
  | succ _ _ ih=>exact fun _ hu=>jC.mpr (Or.inl (ih hu))
 induction j generalizing b with
 | zero=>
  simp only [words,uE] at hb
  rw [hb,pow_zero,uG]
 | succ j ih=>
  have he:=hw b (hx _ _ hj hb)
  have hj':=Nat.le_of_succ_le hj
  rw [wN,ks]
  rcases jC.mp hb with hb|⟨g,hg,u,hu,rfl⟩
  · apply (ih hj' hb).trans
    exact ug (by unfold occupied;positivity)
      (one_le_exp_iff.mpr (qh ..).le)
  have ht:1<=qmf q:=one_le_exp_iff.mpr (qh ..).le
  apply ((d.covers _ hg).step d.uniform (d.nonempty h) (d.sub.trans hs)
    ht he (d.visible _ hg)).trans
  exact kP h.qbS (ih hj' hu) (ke _) (kn _).le
set_option maxHeartbeats 1800000 in
lemma qZ.qjd (d:qZ P S E G A z q T v)
  (h:qr P q C) (ha:qp P q a S G)
  (hd:Size q ι) (he:jT a univ q S G)
  (hf:f∈rows I) (hw:∀ b∈words a A f #I,jK (stamps z T) (qmc a b))
  (ho:occupied E (qmc a f)<=exp (qlZ q 156)):
  osc a S f<=exp (qlZ q 163):=by
 have hx (b) (hb:b∈words a A f #I):
    Cap (occupied E (qmc a b)) (qlZ q 158):=by
  refine ⟨ke _,(d.qiw h.toLarge ha.sub hw uC hb).trans ?_⟩
  have ht:Cap (occupied E (qmc a f)) (qlZ q 156):=⟨ke _,ho⟩
  have hp:=hd.power h.toLarge I 6
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qj (show (6:RR)+1<=156 by norm_num),
    h.step (show (156:RR)+1<=158 by norm_num),qh q 156]
 obtain ⟨B,F,hc,ht⟩:=qkM h.toLarge hd hf hx
 have ha':=ha.mono d.sub d.good
 have hm:=(hd.qfc h.toLarge I).trans (kK.mpr
  (h.qj (show (10:RR)<=160 by norm_num)))
 obtain ⟨U,hu,hU,hf'⟩:=ha'.qkL h d.supply d.limit hc
  (fun _ hg=>hg) (by positivity) hm
 have hb:=hU.trans (hd.qdc h.toLarge I)
 have hp:#P<=2*#U:=by
  have ht:4*exp (-4*q)<=1:=by rw [<-zc];((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast);linarith [h.size]
  have hh:3*(#P:RR)<=4*#E:=by exact_mod_cast d.many
  have hu':(#P:RR)<=2*#U:=by
    linarith [qas hu,kb ht (ke #P:(0:RR)<=_)]
  exact_mod_cast hu'
 have hv:=he _ (hu.trans d.sub) (h.qjb hp) _ (qQ (zO _) hf)
 apply hv.trans
 apply (ka ((hf' f hf ht).trans (hd.qkH h.toLarge I))
  (show 0<=jx q from (kn _).le)).trans
 unfold jx
 rw [<-kL,kK]
 linarith [h.qj (show (14:RR)<=162 by norm_num),
  h.step (show (162:RR)+1<=163 by norm_num),qh q 162]
end qa.Scale
namespace qa.Scale
open qb
variable {P S E:FF CC} {G:qb->Prop} {q C T v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {f b:ι->CC} {A:FF qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
def corner (κ:Type*):(κ->ℤ)→+(κ->RR):=
 AddMonoidHom.mk' (fun x i=>(x i:RR)) (by simp [funext_iff])
lemma qbC (z:CC->κ->RR) (T:RR) (x:CC):
  ‖dilate z T x-corner κ (stamps z T x)‖<=1:=by
 apply (ko zq).mpr
 intro i
 change ‖dilate z T x i-(⌊dilate z T x i⌋:RR)‖<=1
 rw [kz,kO]
 constructor <;> linarith [uu (dilate z T x i),kA (dilate z T x i)]
lemma qbD (z:CC->κ->RR) (T:RR) (x y:CC):
  ‖dilate z T x-dilate z T y-corner κ (stamps z T x-stamps z T y)‖<=2:=by
 rw [uK,wX]
 exact (ut (qbC z T x) (qbC z T y)).trans (by norm_num)
lemma qiv {α:Type*} {F:FF α} {p:CC->α->Prop}
  (Z:CC->CC) (hc:∀ x∈E,∃ i∈F,p x i)
  (hp:∀ i∈F,∀ x∈E,p x i->∀ y∈E,p y i->‖Z x-Z y‖<=4):
  occupied E Z<=#F*(121:RR):=by
 let X (i:F):=(E.filter fun x=>p x i.val).image (squares Z)
 have hs:E.image (squares Z)⊆univ.biUnion X:=by
  intro t ht
  obtain ⟨x,hx,rfl⟩:=kg.mp ht
  obtain ⟨i,hi,he⟩:=hc x hx
  exact mem_biUnion.mpr ⟨⟨i,hi⟩,wt _,kf _ (kc.mpr ⟨hx,he⟩)⟩
 apply (kk.mpr (km hs)).trans
 rw [<-uS F]
 apply qbm X
 intro i
 apply qbc
 intro x hx y hy
 exact hp i i.property x (kc.mp hx).1 (kc.mp hx).2 y (kc.mp hy).1
  (kc.mp hy).2
set_option maxHeartbeats 1800000 in
lemma Chart.qip (c:Chart a I z M e G q T S) (h:qmb #P q C)
  (l:(κ->RR)→L[RR] RR) (hl:‖l‖=1) (x y:CC) (w:RR)
  (hx:|l (corner κ (stamps z T x))-w|<=2*exp (T-qlZ q 200))
  (hy:|l (corner κ (stamps z T y))-w|<=2*exp (T-qlZ q 200)):
  exp (qlZ q 190)*|l (z x-z y)|<=4:=by
 have he (x):|l (dilate z T x)-l (corner κ (stamps z T x))|<=1:=by
  rw [<-uK,<-kz]
  apply (l.le_opNorm _).trans
  rw [hl,uG]
  exact qbC ..
 have hp:1<=exp (T-qlZ q 200):=one_le_exp_iff.mpr
  (sub_nonneg.mpr ((h.qj (by norm_num)).trans c.low))
 have ht:|l (dilate z T x)-l (dilate z T y)|<=6*exp (T-qlZ q 200):=by
  have h₁:=he x
  have h₂:=he y
  rw [kO] at hx hy h₁ h₂ ⊢
  constructor <;> linarith
 unfold dilate at ht
 rw [<-uK,<-wL,zD,uw,abs_mul,uJ (kn _)] at ht
 apply kw _ (kn T)
 rw [wP]
 apply (ka ht (kn _).le).trans
 have hh:exp (qlZ q 190)*(6*exp (T-qlZ q 200))<=exp T:=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qy (show (1:RR)<=190 by norm_num),h.size,
    h.step (show (190:RR)+1<=200 by norm_num)]
 exact hh.trans (uY (kn _).le (by norm_num))
set_option maxHeartbeats 1800000 in
lemma Chart.wide (c:Chart a I z M e G q T S)
  (d:qZ P S E G A z q T v) (h:qr P q C)
  (ha:qp P q a S G) (hd:Size q ι) (he:jT a univ q S G):
  qE.Wide (E.image (stamps z T)) (corner κ) (exp (qlZ q 155))
    (2*exp (T-qlZ q 200)):=by
 intro l hl F hF
 by_contra! hn
 let p:=fun x w=> |l (corner κ (stamps z T x))-w|<=2*exp (T-qlZ q 200)
 have hp (x) (hx:x∈E):∃ i∈F,p x i:=hn _ (kf _ hx)
 obtain ⟨f,hf,ht⟩:=c.complete (exp (qlZ q 190) • l.toLinearMap)
 have hu (x):‖readRow e f x‖=exp (qlZ q 190)*|l x|:=by
  rw [ht,kj,LinearMap.smul_apply,wO,wa (kn _).le]
  rfl
 have hw:∀ b∈words a A f #I,jK (stamps z T) (qmc a b):=by
  intro b hb
  apply c.accurate h.toLarge hd d.good hf _ hb
  intro x
  rw [hu,<-kz]
  exact ka ((l.le_opNorm _).trans_eq (by rw [hl,uG])) (kn _).le
 have ho:occupied E (qmc a f)<=exp (qlZ q 156):=by
  apply (qiv (qmc a f) hp ?_).trans
  · apply (kb hF (by norm_num:(0:RR)<=121)).trans
    ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
    linarith [h.qy (show (1:RR)<=155 by norm_num),h.size,
      h.step (show (155:RR)+1<=156 by norm_num)]
  intro i _ x _ hx y _ hy
  rw [<-c.qmc hf,hu]
  exact c.qip h.toLarge l hl x y i hx hy
 obtain ⟨x,hx,y,hy,hh⟩:=c.thick l hl
 have hl':=(jj a f hx hy).trans (d.qjd h ha hd he hf hw ho)
 rw [<-c.qmc hf,hu] at hl'
 have h₁:=(ka hh (kn _).le).trans hl'
 rw [<-kL,kK] at h₁
 linarith [h.qj (show (163:RR)<=170 by norm_num),
  h.step (show (170:RR)+1<=190 by norm_num),qh q 170]
end qa.Scale
namespace qa.Scale
open qb
variable {P S E:FF CC} {G:qb->Prop} {q C T v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {A:FF qb} {g:qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
open scoped Pointwise
def jr (q:RR):=⌈qlZ q 6⌉₊
lemma qZ.small (d:qZ P S E G A z q T v)
  (h:qmb #P q C):Small (E.image (stamps z T)) (jr q):=by
 refine ⟨Nat.ceil_pos.mpr (qh ..),(d.nonempty h).image _,?_⟩
 apply d.uniform.qmf.trans
 apply kb _ (ke _)
 apply kl _ (kK.mpr (wf (qlZ q 6)))
 unfold qmf
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size,h.qy (show (1:RR)<=5 by norm_num),
  h.step (show (5:RR)+1<=6 by norm_num)]
lemma Chart.qgx (c:Chart a I z M e G q T S) (h:qmb #P q C)
  (hs:E⊆S):
  let X:=E.image (stamps z T)
  ∀ u∈4 • X - 4 • X,‖corner κ u‖<=exp (3*T):=by
 intro X u hu
 have hb (x) (hx:x∈X) (y) (hy:y∈X):
    ‖corner κ (x-y)‖<=exp (2*T)+2:=by
  obtain ⟨p,hp,rfl⟩:=kg.mp hx
  obtain ⟨s,ht,rfl⟩:=kg.mp hy
  have hh:=ut (c.diam h (hs hp) (hs ht)) (qbD z T p s)
  simpa using hh
 apply (qgu (corner κ) hb 4 _ hu).trans
 push_cast
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [c.low,h.qy (show (1:RR)<=400 by norm_num),h.size]
set_option maxHeartbeats 1800000 in
lemma Chart.matched (c:Chart a I z M e G q T S) (d:qZ P S E G A z q T v)
  (h:qmb #P q C) (hs:S⊆P) (hg:g∈A):
  qE.jV (E.image (stamps z T)) (corner κ) (M g) (qlZ q 6) (exp (qlZ q 2)):=by
 have hx:=d.good g hg
 have hd:=d.visible _ hg
 rw [qH,<-jo E] at hd
 have he:qi (domain E g×ˢ E) g=qi (E×ˢ E) g:=by
  ext t
  simp only [qu,kq,domain,kc]
  grind
 have hh:mass P g<=factor q*pop (domain E g×ˢ E) g:=by
  unfold pop;rw [he];exact hd
 have hu:domain E g⊆E:=ki _ _
 refine ⟨(domain E g).image (stamps z T),wx _ hu,?_,?_⟩
 ·apply (d.covers _ hg _ hu hh).trans
  apply kb _ (ke _)
  unfold qmf
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.step (show (5:RR)+1<=6 by norm_num),qh q 5]
 intro u hu' t ht'
 obtain ⟨x,hx',rfl⟩:=kg.mp hu'
 obtain ⟨y,hy',rfl⟩:=kg.mp ht'
 have ht (x) (h:x∈domain E g):(x,g.act x)∈qi (S×ˢ S) g:=
  qu.mpr ⟨kq.mpr ⟨d.sub (hu h),d.sub (jn.mp h).2⟩,rfl⟩
 refine ⟨_,wS (kf _ (jn.mp hx').2)
  (kf _ (jn.mp hy').2),?_⟩
 have h₁:=(c.qmk _ hx _).trans (ka (qbD z T x y)
  (qam q).le)
 have h₂:=qbD z T (g.act x) (g.act y)
 have heq:dilate z T (g.act x)-dilate z T (g.act y)=
    M g (dilate z T x-dilate z T y):=(c.acts hs hx).diff _ (ht _ hx') _ (ht _ hy')
 rw [uK] at h₁
 rw [heq] at h₂
 have hw:=ut h₂ h₁
 rw [zW] at hw
 have hm:=kK.mpr (h.qj (show (3:RR)/2<=2 by norm_num))
 exact hw.trans (by linarith [h.qO])
lemma qZ.qbK (d:qZ P S E G A z q T v) (h:qr P q C)
  (ha:qp P q a S G) (hd:Size q ι):
  ∃ g∈A,∃ g'∈A,∀ i,
    exp (-qlZ q 94) < ‖(a i).slope g-(a i).slope g'‖∧
    ‖(a i).slope g-(a i).slope g'‖<=exp (-qlZ q 90):=by
 have he:10*qlZ q 1*qlZ q 90<=qlZ q 93:=by
  rw [ks,<-qaU]
  linarith [h.step (show (1:RR)+90+1<=93 by norm_num),qh q (1+90)]
 obtain ⟨R,hr,hg,hb⟩:=d.supply.rich h d.limit (d.sub.trans ha.sub) (by have:=d.many;omega)
 obtain ⟨x,hx,y,hy,hu⟩:=(ha.mono d.sub d.good).qbK h.toLarge hd
  (h.qj (by norm_num)) he (h.vU (by norm_num) (by norm_num)) hr hg hb
 refine ⟨_,hg _ hy,_,hg _ hx,fun i=> ?_⟩
 exact ⟨wq (kK.mpr (by
  linarith [h.step (show (93:RR)+1<=94 by norm_num),qh q 93])) (hu i).1,(hu i).2⟩
end qa.Scale
namespace qa.Scale
open qb
variable {q C T:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {I:FF ι}
variable {N:ℕ}
def sideCut (q:RR):=⌈exp (qlZ q 100)⌉₊
def repeats (q T:RR):=⌈4*T/qlZ q 89⌉₊
lemma qmb.tall (h:qmb N q C) {j:RR} (hj:1<=j):10^20<=qlZ q j:=by
 linarith [h.qy hj,h.size]
lemma qmb.qbj (h:qmb N q C):Cap (jr q) (7*q/10000):=by
 exact ((Cap.unit _).ceil (show 0<=6*q/10000 by linarith [h.size])).mono
  (by linarith [h.size])
lemma qmb.qcx (h:qmb N q C):
  Cap (qz (jr q)) (30*q/10000):=by
 have:=h.qbj
 unfold qz
 push_cast
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.size]
lemma qmb.qkK (h:qmb N q C):
  9*(jr q:RR)+loss (jr q)<=qlZ q 62:=by
 have:=h.qbj
 have:=h.qcx
 unfold loss qlZ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [h.size]
set_option maxHeartbeats 1800000 in
lemma qmb.qka (h:qmb N q C):
  exp (9*(jr q:RR)+loss (jr q))*
  ((2*(sideCut q:RR)+1)^qz (jr q))^2<=exp (qlZ q 155):=by
 have he:2*(sideCut q:RR)+1<=exp (qlZ q 101):=by
  have hh:Cap (sideCut q:RR) (qlZ q 100+1):=(Cap.unit _).ceil (qh ..).le
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [h.tall (show (1:RR)<=100 by norm_num),h.step (show (100:RR)+1<=101 by norm_num)]
 have hr:Cap ((2*(sideCut q:RR)+1)^qz (jr q)) (qlZ q 132):=by
  refine ⟨by positivity,(ku (by positivity) he _).trans ?_⟩
  rw [<-uf,kK]
  have:=h.qcx
  unfold qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qkK,h.qj (show (62:RR)<=132 by norm_num),
  h.step (show (132:RR)+1<=155 by norm_num),qh q 132]
set_option maxHeartbeats 1800000 in
lemma Size.qkc (hs:Size q ι) (h:qmb N q C) (I:FF ι):
  2*(#I:RR)*(1+exp (qlZ q 94))^(2*#I)<=sideCut q:=by
 have he:1+exp (qlZ q 94)<=exp (qlZ q 95):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_eq_right (qh ..).le]
  linarith [h.tall (show (1:RR)<=94 by norm_num),h.step (show (94:RR)+1<=95 by norm_num)]
 have hi:=hs.sub I
 have hr:Cap ((1+exp (qlZ q 94))^(2*#I)) (qlZ q 97):=by
  refine ⟨by positivity,(ku (by positivity) he _).trans ?_⟩
  rw [<-uf,kK,ul,wg]
  unfold qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 apply kl _ (wf _)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qy (show (1:RR)<=97 by norm_num),h.size,
  h.step (show (97:RR)+1<=100 by norm_num)]
lemma qmb.qjj (h:qmb N q C):exp (-qlZ q 89)<=1/2:=by
 rw [kS (by norm_num:(0:RR) < 2),<-zc]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.tall (show (1:RR)<=89 by norm_num)]
lemma Size.qgU (hs:Size q ι) (h:qmb N q C) (I:FF ι)
  (ht:qlZ q 400<=T):
  exp (-qlZ q 89)^repeats q T*
    ((qz (jr q):RR)*(2*#I)*exp (3*T))<=exp (qlZ q 2):=by
 have he:4*T<=(repeats q T:RR)*qlZ q 89:=
  (kR (qh _ _)).mp (wf _)
 have:=h.qcx
 have:=hs.sub I
 rw [<-uf]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.qy (show (1:RR)<=400 by norm_num),h.size,qh q 2]
lemma qmb.qex (h:qmb N q C) (T:RR):
  exp (T-qlZ q 201)*(5*exp (qlZ q 2))<=exp (T-qlZ q 200):=by
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [h.tall (show (1:RR)<=200 by norm_num),
  h.qj (show (2:RR)<=200 by norm_num),h.step (show (200:RR)+1<=201 by norm_num)]
lemma qmb.qjC (h:qmb N q C) (ht:qlZ q 400<=T):
  (repeats q T:RR)*qlZ q 89<=5*T:=by
 have hp:=(qh q 400).trans_le ht
 have hh:=za (show 0<=4*T/qlZ q 89 from
  kT (by positivity) (qh ..).le)
 have he:=wi hh (qh q 89)
 rw [uN,uH _ (qh q 89).ne'] at he
 unfold repeats
 linarith [h.qj (show (89:RR)<=400 by norm_num)]
set_option maxHeartbeats 1800000 in
lemma Size.deficit (hs:Size q κ) (h:qmb N q C) (ht:qlZ q 400<=T):
  kd κ*qlZ q 201+((repeats q T:RR)*
    (19*jr q+2*qlZ q 6)+jr q)<=T/qlZ q 60:=by
 have hc:kd κ*qlZ q 201*qlZ q 60<=qlZ q 262:=by
  unfold Size at hs
  unfold qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 have hu:(19*(jr q:RR)+2*qlZ q 6)*qlZ q 60<=qlZ q 68:=by
  have:=h.qbj
  unfold qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
 have hb:(jr q:RR)*qlZ q 60<=qlZ q 68:=by
  have:=h.qbj
  unfold qlZ
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.size]
 have hd:100*qlZ q 68<=qlZ q 89:=by
  linarith [h.step (show (68:RR)+1<=89 by norm_num),qh q 68]
 rw [kS (qh _ _),uN,uN,ks (repeats q T:RR)]
 apply kl (kr hc (kr
  (ka hu (ke _)) hb))
 have hh:=ka hd (ke (repeats q T):(0:RR)<=_)
 linarith [h.qjC ht,h.step (show (262:RR)+1<=400 by norm_num),
  h.qj (show (68:RR)<=262 by norm_num),qh q 262]
end qa.Scale
namespace qa.Scale
open qb
variable {P S E:FF CC} {G:qb->Prop} {q C T v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {A:FF qb} {g:qb} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)} {e:ι->(κ->RR)→ₗ[RR] CC}
set_option maxHeartbeats 1800000 in
lemma Chart.density (c:Chart a I z M e G q T S) (d:qZ P S E G A z q T v)
  (h:qr P q C) (ha:qp P q a S G) (hd:Size q ι)
  (he:jT a univ q S G):
  kd κ*T-T/qlZ q 60<=log (E.image (stamps z T)).card:=by
 have:Nonempty I:=c.index.to_subtype
 obtain ⟨g,hg,g',hg',hu⟩:=d.qbK h ha hd
 have hm:=c.spectrum (d.good g hg) (d.good g' hg')
 have hf (i:I):(a i.val).slope g-(a i.val).slope g'≠0∧
    ‖((a i.val).slope g-(a i.val).slope g')⁻¹‖<=exp (qlZ q 94):=by
  have hp:=(kn _).trans (hu i).1
  refine ⟨norm_pos_iff.mp hp,?_⟩
  rw [zb,inv_le_iff_one_le_mul₀ hp]
  apply kl _ (ka (hu i).1.le (kn _).le)
  rw [<-ui,add_neg_cancel,zc]
 have hx:=c.close g (d.good _ hg) g' (d.good _ hg') (fun i _=>(hu i).2)
 have hc:=hd.qkc h.toLarge I
 have hn:=hd.qgU h.toLarge I c.low
 rw [<-uS I] at hc hn
 have h₁:=c.matched d h.toLarge ha.sub hg
 have h₂:=c.matched d h.toLarge ha.sub hg'
 have hl:=hm.density (kn _).le hf hx (kn _).le h.qjj hc
  (qdf _) (d.small h.toLarge) h₁ h₂ (c.wide d h ha hd he)
  (kn _).le h.qka (c.qgx h.toLarge d.sub)
  (kn _).le (kn _).le hn (h.qex T) (kn _)
 linarith only [hl,c.size.deficit h.toLarge c.low]
lemma Chart.qav (c:Chart a I z M e G q T S) (d:qZ P S E G A z q T v)
  (h:qr P q C) (ha:qp P q a S G) (hd:Size q ι)
  (he:jT a univ q S G) (t:κ->ℤ):
  ((E.filter fun x=>stamps z T x=t).card:RR)<=
    exp (2*(T/qlZ q 60)-kd κ*T)*#P:=by
 by_cases ht:t∈E.image (stamps z T)
 ·have h₁:=c.density d h ha hd he
  have h₂:0<((E.image (stamps z T)).card:RR):=kB.mpr (card_pos.mpr ⟨t,ht⟩)
  have h₃:16*qlZ q 5<=T/qlZ q 60:=by
    rw [kS (qh ..),ks,<-qaU]
    linarith [h.step (show (5:RR)+60+1<=400 by norm_num),qh q (5+60),c.low]
  apply kw _ h₂
  apply (d.uniform.flat _ ht).trans
  rw [<-ks]
  apply kb _ (ke _)
  unfold qmf
  rw [<-exp_nat_mul,<-exp_log h₂,<-kL,kK]
  push_cast
  linarith
 have hz:E.filter (fun x=>stamps z T x=t)=∅:=by
  apply zJ
  exact fun x hx=>ht (kg.mpr ⟨x,(kc.mp hx).1,(kc.mp hx).2⟩)
 rw [hz,zf,wy]
 positivity
variable {K:Subfield CC} {B:FF (K→+*CC)} {a':B->qc P} {J:FF B} {e':B->(κ->RR)→ₗ[RR] CC}
lemma jX.terminal (s:jX P q B a' S G) (h:qr P q C)
  (c:Chart a' J z M e' G q T S):
  ∃ E A,qZ P S E G A z q T (jc P q #B+2*toll P)∧
    kd κ*T-T/qlZ q 60<=log (E.image (stamps z T)).card∧
    ∀ t:κ->ℤ,((E.filter fun x=>stamps z T x=t).card:RR)<=
      exp (2*(T/qlZ q 60)-kd κ*T)*#P:=by
 have hv:=h.qcy s.size univ
 rw [wn,uS] at hv
 have hv':Limit P q (jc P q #B+2*toll P):=by
  apply kl _ hv
  gcongr
  ·unfold toll;positivity
  ·norm_num
 have ha:=s.state.family
 have hn:=h.retained ha.sub s.loss
 obtain ⟨E,A,d⟩:=c.grid h ha (by omega) s.state.supply hv'
 exact ⟨E,A,d,c.density d h ha s.size s.state.detect,
  c.qav d h ha s.size s.state.detect⟩
end qa.Scale
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.Scale
open qb
variable {P S:FF CC} {v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {b:ι->CC} {w:κ->ι->CC} {u c:κ->CC}
def ql (w:κ->ι->CC) (c:κ->CC):=∑ j,c j • w j
omit [Fintype ι] in
lemma qaP (w:κ->ι->CC) (c:κ->CC) (i:ι):
  ql w c i=∑ j,c j*w j i:=by simp [ql,Finset.sum_apply]
omit [Fintype ι] in
lemma qby (hw:∀ j,w j∈rows I) (c:κ->CC):ql w c∈rows I:=
 (rows _).sum_mem fun j _=>(rows _).smul_mem _ (hw j)
lemma qfY (a:ι->qc P) (w:κ->ι->CC) (c:κ->CC) (x:CC):
  qmc a (ql w c) x=∑ j,c j*qmc a (w j) x:=by
 simp only [qmc,dotProduct,qaP,wr,uz,ks]
 rw [sum_comm]
omit [Fintype ι] in
lemma qcV (hcard:kd κ=#I)
  (he:∀ b∈rows I,∃ c,ql w c=b):
  Function.Injective (ql w):=by
 let F:(κ->CC)→ₗ[CC] (I->CC):=
  { toFun:=fun c i=>ql w c i.val
    map_add':=by intros;ext1;simp [qaP,uN,ux]
    map_smul':=by intros;ext1;simp [qaP,ks,uz] }
 have hf:Function.Surjective F:=by
  intro b
  let t (i:ι):=if hi:i∈I then b ⟨i,hi⟩ else 0
  have ht:t∈rows I:=fun _ hi=>dif_neg hi
  obtain ⟨c,hc⟩:=he _ ht
  refine ⟨c,funext fun i=> ?_⟩
  change ql w c i.val=b i
  rw [hc]
  simp [t]
 have hd:Module.finrank CC (κ->CC)=Module.finrank CC (I->CC):=by
  simp [hcard]
 intro u v huv
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hf
  (show F u=F v from funext fun i=>congrFun huv i.val)
def qA (a:ι->qc P) (b:ι->CC):=
 ∀ x y,conj (qmc a b x-qmc a b y)=qmc a b x-qmc a b y
def realMap (a:ι->qc P) (w:κ->ι->CC) (x:CC) (j:κ):=
 (qmc a (w j) x).re
omit [Fintype κ] in
lemma qer (hw:∀ j,qA a (w j)) (x y:CC) (j:κ):
  ((realMap a w x-realMap a w y) j:CC)=qmc a (w j) x-qmc a (w j) y:=by
 rw [<-Complex.conj_eq_iff_re.mp (hw j x y)]
 rfl
def readings (c:κ->CC):(κ->RR)→ₗ[RR] CC where
 toFun x:=∑ j,c j*(x j:CC)
 map_add':=by intros;simp [mul_add,ux]
 map_smul':=by
  intro r x
  simp only [un,uw,Complex.ofReal_mul,RingHom.id_apply,
    zT,uz]
  exact kF rfl fun _ _=>wP ..
lemma jb (c:κ->CC) (x:κ->RR):
  readings c x=∑ j,c j*(x j:CC):=rfl
lemma qaw (hw:∀ j,qA a (w j)) (c:κ->CC) (x y:CC):
  readings c (realMap a w x-realMap a w y)=
  qmc a (ql w c) x-qmc a (ql w c) y:=by
 simp only [jb,qer hw,wb,sum_sub_distrib,qfY]
lemma qcl (l:(κ->RR)→ₗ[RR] CC):
  ∃ c,∀ x,l x=readings c x:=by
 let B:=Pi.basisFun RR κ
 refine ⟨fun j=>l (B j),fun x=> ?_⟩
 conv_lhs=>rw [<-B.sum_repr x,map_sum]
 rw [jb]
 exact kF rfl fun i _=>by
  rw [zD,zT,kQ]
  rfl
structure jH (a:ι->qc P) (I:FF ι)
  (w:κ->ι->CC):Prop where
 card:kd κ=#I
 sub:∀ j,w j∈rows I
 real:∀ j,qA a (w j)
 expand:∀ b∈rows I,∃ c,ql w c=b
lemma jH.ext (h:jH a I w) (hs:qC a S I)
  (l l':(κ->RR)→ₗ[RR] CC)
  (he:∀ x∈S,∀ y∈S,l (realMap a w x-realMap a w y)=
    l' (realMap a w x-realMap a w y)):l=l':=by
 obtain ⟨c,hc⟩:=qcl (l-l')
 have hb:osc a S (ql w c)=0:=by
  apply zQ _ (qv ..)
  apply jR uC
  intro x hx y hy
  rw [<-qaw h.real,<-hc,LinearMap.sub_apply,he _ hx _ hy,sub_self,zY]
 have hz:c=0:=by
  apply qcV h.card h.expand
  rw [hs _ (qby h.sub _) hb]
  simp [ql]
 apply sub_eq_zero.mp
 apply LinearMap.ext
 intro x
 rw [hc,hz]
 simp [jb]
lemma jH.lift (h:jH a I w):
  ∃ e:ι->(κ->RR)→ₗ[RR] CC,∀ i∈I,∀ x y,
    e i (realMap a w x-realMap a w y)=(a i).val x-(a i).val y:=by
 have hs (i) (hi:i∈I):Pi.single i (1:CC)∈rows I:=by
  intro j hj
  simp [show j≠i by rintro rfl;contradiction]
 choose! t ht using fun i hi=>h.expand _ (hs i hi)
 refine ⟨fun i=>readings (t i),fun i hi x y=> ?_⟩
 rw [qaw h.real,ht _ hi]
 simp [qmc]
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {b:ι->CC} {g:qb} {w:κ->ι->CC} {c:κ->CC} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)}
def readMap (e:ι->(κ->RR)→ₗ[RR] CC) (b:ι->CC):(κ->RR)→ₗ[RR] CC where
 toFun:=readRow e b
 map_add':=by intros;simp [readRow,dotProduct,mul_add,ux]
 map_smul':=by
  intro r x
  simp only [readRow,dotProduct,zD,zT,RingHom.id_apply,uz]
  exact kF rfl fun _ _=>wP ..
lemma State.qgD (hs:State a univ q S G v) (hg:G g) (I:FF ι):
  qC a (domain S g) I:=by
 apply qC.mono _ (zO I)
 intro b hb he
 apply hs.faithful _ hb
 have ht:=hs.detect (domain S g) (ki _ _) ((hs.visible _ hg).qbL hg Subset.rfl) b hb
 rw [he,wA] at ht
 exact zQ ht (qv ..)
def qbs (S:FF CC) (G:qb->Prop) (z:CC->κ->RR)
  (M:qb->Module.End RR (κ->RR)):=
 ∀ g,G g->∀ x∈domain S g,∀ y∈domain S g,z (g.act x)-z (g.act y)=M g (z x-z y)
set_option maxHeartbeats 1800000 in
lemma jH.encoding (hw:jH a I w) (hs:State a univ q S G v)
  (hm:qbs S G (realMap a w) M):
  ∃ e,jL a I (realMap a w) M e G:=by
 obtain ⟨e,he⟩:=hw.lift
 refine ⟨e,?_,he,?_⟩
 ·intro l
  let L:=Complex.ofRealCLM.toLinearMap.comp l
  obtain ⟨c,hc⟩:=qcl L
  have hb:=qby hw.sub c
  refine ⟨_,hb,?_⟩
  have hh:readMap e (ql w c)=L:=by
    apply hw.ext (hs.faithful.mono (zO I))
    intro x _ y _
    rw [hc,qaw hw.real,qmc,qmc,<-wU]
    apply kF rfl
    intro i _
    dsimp only [uA]
    by_cases hi:i∈I
    ·rw [he _ hi];rfl
    rw [hb i hi,uM,uM]
  exact fun x=>DFunLike.congr_fun hh x
 intro g hg i hi
 have hh:(e i).comp (M g)=(a i).slope g • e i:=by
  apply hw.ext (hs.qgD hg I)
  intro x hx y hy
  have ht (x) (hx:x∈domain S g):(x,g.act x)∈qi (P×ˢ P) g:=
    qu.mpr ⟨kq.mpr
      ⟨hs.family.sub (jn.mp hx).1,hs.family.sub (jn.mp hx).2⟩,rfl⟩
  rw [LinearMap.comp_apply,<-hm _ hg _ hx _ hy,he _ hi,LinearMap.smul_apply,he _ hi]
  exact (a i).rel _ _ (ht _ hx) _ (ht _ hy)
 exact fun x=>DFunLike.congr_fun hh x
lemma qeq (c:κ->CC) (x:κ->RR):
  ‖readings c x‖<=kd κ*‖c‖*‖x‖:=by
 rw [jb,ks]
 apply (norm_sum_le _ _).trans
 apply (zN _ _ (‖c‖*‖x‖) ?_).trans_eq
 ·rw [wn,ky]
 intro j _
 rw [us,kj]
 exact kP (up c j) (up x j) (kh _) (kh _)
lemma jH.diameter (hw:jH a I w) {B:RR} (hB:0<=B)
  (hb:∀ j,osc a S (w j)<=B)
  (x:CC) (hx:x∈S) (y:CC) (hy:y∈S):
  ‖realMap a w x-realMap a w y‖<=B:=by
 apply (ko hB).mpr
 intro j
 rw [<-kj,qer hw.real]
 exact (jj _ _ hx hy).trans (hb _)
set_option maxHeartbeats 1800000 in
lemma jH.thick (hw:jH a I w)
  (hc:∀ b∈rows I,∃ c,ql w c=b∧‖c‖<=osc a S b)
  (hd:Size q κ) (h:qmb #P q C)
  (l:(κ->RR)→L[RR] RR) (hl:‖l‖=1):
  ∃ x∈S,∃ y∈S,exp (-qlZ q 170)<=|l (realMap a w x-realMap a w y)|:=by
 obtain ⟨c,hc'⟩:=qcl (Complex.ofRealCLM.toLinearMap.comp l.toLinearMap)
 have ht (x):|l x|=‖readings c x‖:=by
  rw [<-hc']
  exact (kj _).symm
 have h₁:1<=kd κ*‖c‖:=by
  rw [<-hl]
  apply l.opNorm_le_bound (by positivity)
  intro x
  rw [kz,ht]
  exact qeq _ _
 have h₂:‖c‖<=osc a S (ql w c):=by
  obtain ⟨b,hb,hb'⟩:=hc _ (qby hw.sub c)
  rw [qcV hw.card hw.expand hb] at hb'
  exact hb'
 by_contra! hn
 have h₃:osc a S (ql w c)<=exp (-qlZ q 170):=by
  apply jR (kn _).le
  intro x hx y hy
  rw [<-qaw hw.real,<-ht]
  exact (hn x hx y hy).le
 have h₄:kd κ*exp (-qlZ q 170) < 1:=by
  rw [<-zc]
  unfold Size at hd
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [h.qy (show (1:RR)<=170 by norm_num),h.size]
 exact h₄.not_ge (h₁.trans (ka (h₂.trans h₃) (ke _)))
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {u c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ->ℕ} {R:γ->FF ι} {i:γ} {j:β} {m:ℕ} {W:γ->β->ι->CC} {B:γ->qb->β->β->CC} {D L:RR}
structure Layer (a:ι->qc P) (S:FF CC) (G:qb->Prop)
  (J I:FF ι) (L:RR) (u:β->ι->CC) (b:qb->β->β->CC):Prop where
 card:kd β=#I
 sub:∀ j,u j∈rows (J∪I)
 real:∀ j,qA a (u j)
 size:∀ j,osc a S (u j)<=L
 expand:∀ f∈rows (J∪I),∃ c,f-ql u c∈rows J∧‖c‖<=osc a S f
 action:∀ g,G g->∀ j,moved a g (u j)-ql u (b g j)∈rows J
 coeff:∀ g,G g->∀ j,‖b g j‖<=L
def past (t:γ->ℕ) (R:γ->FF ι) (m:ℕ):=(univ.filter fun i=>t i< m).biUnion R
omit [Fintype ι] in
lemma jP {j:ι}:j∈past t R m<->∃ i,t i< m∧j∈R i:=by
 simp [past]
omit [Fintype ι] in
lemma qiH {n:ℕ} (h:m<=n):past t R m⊆past t R n:=by
 intro j hj
 obtain ⟨i,hi,hj⟩:=jP.mp hj
 exact jP.mpr ⟨i,hi.trans_le h,hj⟩
omit [Fintype ι] in
lemma qef (ht:Function.Injective t) (R:γ->FF ι) (i:γ):
  past t R (t i+1)=past t R (t i)∪R i:=by
 ext j
 rw [mem_union,jP,jP]
 constructor
 ·rintro ⟨b,hb,hj⟩
  rcases (Nat.lt_succ_iff.mp hb).eq_or_lt with h|h
  ·exact Or.inr (ht h ▸ hj)
  exact Or.inl ⟨b,h,hj⟩
 rintro (⟨b,hb,hj⟩|hj)
 ·exact ⟨b,by omega,hj⟩
 exact ⟨i,by omega,hj⟩
def stretch (W:γ->β->ι->CC) (t:γ->ℕ) (D:RR) (i:γ×β):=
 ((D^(kd γ-t i.1):RR):CC) • W i.1 i.2
def qbq (t:γ->ℕ) (m:ℕ) (c:γ×β->CC):=
 ∀ i,m<=t i.1->c i=0
def place (i:γ) (u:β->CC) (b:γ×β):CC:=if b.1=i then u b.2 else 0
omit [Fintype ι] in
lemma qeg (u:β->CC) (i:γ):
  ql (stretch W t D) (place i u)=
    ((D^(kd γ-t i):RR):CC) • ql (W i) u:=by
 ext1 x
 simp only [qaP,Fintype.sum_prod_type,place,stretch,un,uw]
 rw [sum_eq_single_of_mem i (wt _)]
 ·simp only [if_true,uz]
  exact kF rfl fun j _=>wP ..
 intro j _ hj
 simp [hj]
lemma qcW (w:β->ι->CC) {c:β->CC} (h:∀ i,osc a S (w i)<=L):
  osc a S (ql w c)<=kd β*‖c‖*L:=by
 rw [ks,<-wn,<-ky]
 unfold osc ql
 rw [map_sum]
 apply (norm_sum_le _ _).trans
 apply zN
 intro i _
 rw [zD,wO]
 exact kP (up c i) (h _) (kh _) (kh _)
omit [Fintype ι] in
lemma qcU (w:κ->ι->CC) (u c:κ->CC):
  ql w (u+c)=ql w u+ql w c:=by
 simp only [ql,uB,add_smul,ux]
omit [Fintype ι] in
lemma qbz (w:κ->ι->CC) (u:κ->CC) (r:CC):
  ql w (r • u)=r • ql w u:=by
 simp only [ql,un,uw,smul_smul,smul_sum]
lemma qA.scale {r:RR} (h:qA a b):qA a ((r:CC) • b):=by
 intro x y
 rw [jg,jg,<-wb,map_mul,zy,h]
structure qJ (a:ι->qc P) (S:FF CC) (G:qb->Prop)
  (t:γ->ℕ) (R:γ->FF ι) (W:γ->β->ι->CC)
  (B:γ->qb->β->β->CC) (L D:RR):Prop where
 inj:Function.Injective t
 lt:∀ i,t i<kd γ
 disjoint:∀ i j,i≠j->Disjoint (R i) (R j)
 layers:∀ i,Layer a S G (past t R (t i)) (R i) L (W i) (B i)
 large:1<=L
 room:1+kd β*L<=D
lemma qJ.card (h:qJ a S G t R W B L D):
  kd (γ×β)=(past t R (kd γ)).card:=by
 have he:univ.filter (fun i=>t i<kd γ)=univ:=
  filter_true_of_mem fun i _=>h.lt i
 rw [past,he,card_biUnion (fun i _ j _ hij=>h.disjoint i j hij)]
 simp only [<-fun i=>(h.layers i).card,zR,ur,wn,uw]
lemma qJ.sub (h:qJ a S G t R W B L D) (j:γ×β):
  stretch W t D j∈rows (past t R (kd γ)):=by
 have hs:=(h.layers j.1).sub j.2
 rw [<-qef h.inj] at hs
 exact (rows _).smul_mem _ (qQ (qiH (h.lt j.1)) hs)
lemma qJ.one (h:qJ a S G t R W B L D):1<=D:=by
 exact kl (uI
  (kG (ke _) (zero_le_one.trans h.large))) h.room
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {f b:ι->CC} {u c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ->ℕ} {R:γ->FF ι} {i:γ} {j:β} {m:ℕ} {W:γ->β->ι->CC} {B:γ->qb->β->β->CC} {D L:RR}
lemma qJ.index (h:qJ a S G t R W B L D)
  (hm:m<kd γ):∃ i,t i=m:=by
 let u:γ->Fin (kd γ):=fun i=>⟨t i,h.lt i⟩
 have hu:Function.Bijective u:=(Fintype.bijective_iff_injective_and_card _).mpr
  ⟨fun _ _ he=>h.inj (congrArg Fin.val he),by simp⟩
 obtain ⟨i,hi⟩:=hu.surjective ⟨m,hm⟩
 exact ⟨i,congrArg Fin.val hi⟩
set_option maxHeartbeats 1800000 in
lemma qJ.qdo (h:qJ a S G t R W B L D)
  (hm:m<=kd γ) (hf:f∈rows (past t R m)):
  ∃ c,ql (stretch W t D) c=f∧qbq t m c∧
    D^(kd γ+1-m)*‖c‖<=osc a S f:=by
 induction m generalizing f with
 | zero=>
  have he:f=0:=by
    ext1 i
    exact hf i (by simp [jP])
  subst f
  exact ⟨0,by simp [ql],fun _ _=>rfl,by simp [osc]⟩
 | succ m ih=>
  obtain ⟨i,rfl⟩:=h.index hm
  rw [qef h.inj] at hf
  obtain ⟨u,hu,hb⟩:=(h.layers i).expand f hf
  obtain ⟨c,hc,hc',hcost⟩:=ih (Nat.le_of_succ_le hm) hu
  let r:=D^(kd γ-t i)
  have hp:0<D:=zero_lt_one.trans_le h.one
  have hr:0<r:=by unfold r;positivity
  have hr':(r:CC)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  let e:=(r:CC)⁻¹ • place i u
  have he:ql (stretch W t D) e=ql (W i) u:=by
    rw [show e=(r:CC)⁻¹ • place i u from rfl,qbz,qeg]
    exact inv_smul_smul₀ hr' _
  have hw:r*‖c‖<=osc a S f:=by
    have hc₁:osc a S (f-ql (W i) u)<=D*osc a S f:=by
      apply (vo ..).trans
      apply (kr uC (qcW _ (h.layers i).size)).trans
      apply kl _ (kb h.room (qv ..))
      rw [uN,uG]
      have hh:=ka hb
        (show (0:RR)<=kd β*L from
         kG (ke _) (zero_le_one.trans h.large))
      linarith only [hh]
    rw [show kd γ+1-t i=kd γ-t i+1 by omega,
      wN,ks] at hcost
    exact kw (hcost.trans hc₁) hp
  refine ⟨c+e,by rw [qcU,hc,he,wo],?_,?_⟩
  · intro j hj
    have hne:j.1≠i:=fun eq=>by rw [eq] at hj;omega
    simp [uB,hc' j (by omega),e,place,hne]
  rw [Nat.add_sub_add_right]
  apply (le_div_iff₀' hr).mp
  apply (ko (kT (qv ..) hr.le)).mpr
  intro j
  rw [uB]
  by_cases hj:j.1=i
  · rw [hc' j (by rw [hj]),zero_add]
    simp only [e,place,un,if_pos hj,wO,zb,kj,
      wa hr.le,div_eq_inv_mul]
    exact ka ((up _ _).trans hb) (by positivity)
  simp only [e,place,un,if_neg hj,smul_zero,wV]
  exact (up c j).trans ((le_div_iff₀' hr).mpr hw)
lemma qJ.bounded (h:qJ a S G t R W B L D)
  (hf:f∈rows (past t R (kd γ))):
  ∃ c,ql (stretch W t D) c=f∧‖c‖<=osc a S f:=by
 obtain ⟨c,hc,_,hb⟩:=h.qdo uC hf
 exact ⟨c,hc,(ug (kh _) (kJ h.one)).trans hb⟩
lemma qJ.basis (h:qJ a S G t R W B L D):
  jH a (past t R (kd γ)) (stretch W t D):=by
 refine ⟨h.card,h.sub,fun j=>qA.scale ((h.layers j.1).real j.2),fun b hb=> ?_⟩
 obtain ⟨c,hc,_⟩:=h.bounded hb
 exact ⟨c,hc⟩
lemma qJ.size (h:qJ a S G t R W B L D) (j:γ×β):
  osc a S (stretch W t D j)<=D^(kd γ)*L:=by
 have hn:0<=D:=zero_le_one.trans h.one
 rw [stretch,qP,kj,wa (by positivity)]
 exact kP (uT h.one (Nat.sub_le ..)) ((h.layers j.1).size _)
  (qv ..) (by positivity)
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {u c:κ->CC} {M:qb->Module.End RR (κ->RR)}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ->ℕ} {R:γ->FF ι} {i:γ} {j:β} {W:γ->β->ι->CC} {B:γ->qb->β->β->CC} {D L:RR}
def matrix (b:κ->κ->CC):Module.End RR (κ->RR):=
 LinearMap.pi (fun i=>Complex.reLm.comp (readings (b i)))
lemma jQ (b:κ->κ->CC) (x:κ->RR) (i:κ):
  matrix b x i=(readings (b i) x).re:=rfl
def part (x:γ×β->RR) (i:γ) (j:β):=x (i,j)
omit [Fintype γ] [Fintype β] in
lemma qiE (x:γ×β->RR) (i:γ) (j:β):part x i j=x (i,j):=rfl
lemma qcf (x:γ×β->RR) (i:γ):‖part x i‖<=‖x‖:=
 (ko (kh x)).mpr fun j=>up x (i,j)
lemma qjm (i:γ) (u:β->CC) (x:γ×β->RR):
  readings (place i u) x=readings u (part x i):=by
 rw [jb,jb,Fintype.sum_prod_type]
 rw [sum_eq_single_of_mem i (wt _)]
 ·simp [place,part]
 intro j _ hj
 simp [place,hj]
lemma qjl (u v:κ->CC) (x:κ->RR):
  readings (u+v) x=readings u x+readings v x:=by
 simp only [jb,uB,uN,ux]
structure Stair (t:γ->ℕ) (G:qb->Prop)
  (B:γ->qb->β->β->CC) (M:qb->Module.End RR (γ×β->RR)) (ε:RR):Prop where
 close:∀ g,G g->∀ i x,‖part (M g x) i-matrix (B i g) (part x i)‖<=ε*‖x‖
 qml:∀ g,G g->∀ i x,(∀ j,t j<t i->part x j=0)->
  part (M g x) i=matrix (B i g) (part x i)
def qaJ (B:γ->qb->β->β->CC) (Q:qb->γ×β->γ×β->CC)
  (g:qb):Module.End RR (γ×β->RR):=
 matrix (fun r=>place r.1 (B r.1 g r.2)+Q g r)
lemma qfD {Q:qb->γ×β->γ×β->CC} {ε:RR}
  (hε:0<=ε)
  (hq:∀ g,G g->∀ r,qbq t (t r.1) (Q g r)∧
    kd (γ×β)*‖Q g r‖<=ε) (B:γ->qb->β->β->CC):
  Stair t G B (qaJ B Q) ε:=by
 have he (g:qb) (i) (x) (j):
    part (qaJ B Q g x) i j=matrix (B i g) (part x i) j+(readings (Q g (i,j)) x).re:=by
  rw [qiE,qaJ,jQ,qjl,qjm,Complex.add_re]
  rfl
 constructor
 ·intro g hg i x
  apply (ko (kG hε (kh _))).mpr
  intro j
  rw [uA,he,add_sub_cancel_left,kz]
  exact (uD _).trans ((qeq _ _).trans
    (kb (hq g hg (i,j)).2 (kh _)))
 intro g hg i x hx
 ext1 j
 have hz:readings (Q g (i,j)) x=0:=by
  rw [jb]
  apply sum_eq_zero
  rintro ⟨k,l⟩ _
  by_cases hh:t k<t i
  · have h₁:x (k,l)=0:=congrFun (hx k hh) l
    rw [h₁,Complex.ofReal_zero,wA]
  rw [(hq g hg (i,j)).1 (k,l) (wY hh),uM]
 rw [he,hz,Complex.zero_re,wV]
lemma qih {u:qb->κ->κ->CC} (hw:∀ j,qA a (w j))
  (hp:S⊆P) (hu:∀ g,G g->∀ j,ql w (u g j)=moved a g (w j)):
  qbs S G (realMap a w) (fun g=>matrix (u g)):=by
 intro g hg x hx y hy
 have ht (x) (hx:x∈domain S g):(x,g.act x)∈qi (P×ˢ P) g:=
  qu.mpr ⟨kq.mpr
    ⟨hp (jn.mp hx).1,hp (jn.mp hx).2⟩,rfl⟩
 ext1 i
 rw [jQ,qaw hw,hu _ hg,<-qaI (ht _ hx) (ht _ hy)]
 rfl
omit [Fintype ι] in
lemma qdW (a:ι->qc P) (g:qb) (r:CC) (f:ι->CC):
  moved a g (r • f)=r • moved a g f:=by
 ext1 i
 simp only [moved,un,uw,ks]
set_option maxHeartbeats 1800000 in
lemma qJ.row (h:qJ a S G t R W B L D) (hs:State a univ q S G v)
  (hN:qmb #P q C) (hg:G g) (r:γ×β):
  ∃ c:γ×β->CC,qbq t (t r.1) c∧
    D*‖c‖<=exp (qlZ q 17)*L+kd β*L*L∧
    ql (stretch W t D) (place r.1 (B r.1 g r.2)+c)=
      moved a g (stretch W t D r):=by
 let i:=r.1
 let j:=r.2
 have hl:=h.layers i
 let y:=moved a g (W i j)-ql (W i) (B i g j)
 have hy:y∈rows (past t R (t i)):=hl.action g hg j
 obtain ⟨c,hc,hc',he⟩:=h.qdo (h.lt i).le hy
 let l:=D^(kd γ-t i)
 have hp:0<=l:=kN (zero_le_one.trans h.one) _
 refine ⟨(l:CC) • c,fun b hb=>by rw [un,hc' b hb,smul_zero],?_,?_⟩
 ·rw [wO,kj,wa hp,<-ks]
  have hh:=h.lt i
  rw [show kd γ+1-t i=kd γ-t i+1 by omega,wN] at he
  apply he.trans
  apply (vo ..).trans
  have hb:=(hs.action hN).bound hN (hs.family.band _ hg) hg
    (qQ (zO _) (hl.sub j))
  apply kr (hb.trans (ka (hl.size _) (kn _).le))
  apply (qcW _ hl.size).trans
  exact kb
    (ka (hl.coeff _ hg _) (ke _))
    (zero_le_one.trans h.large)
 rw [qcU,qeg,qbz,hc,stretch,qdW]
 change (l:CC) • ql (W i) (B i g j)+(l:CC) • y=(l:CC) • moved a g (W i j)
 rw [<-smul_add]
 unfold y
 rw [add_sub_cancel]
lemma qJ.action (h:qJ a S G t R W B L D) (hs:State a univ q S G v)
  (hN:qmb #P q C) {ε:RR} (hε:0<=ε)
  (hk:kd (γ×β)*(exp (qlZ q 17)*L+kd β*L*L)<=D*ε):
  ∃ M,qbs S G (realMap a (stretch W t D)) M∧Stair t G B M ε:=by
 choose! Q hQ hb hu using fun g hg=>h.row hs hN (g:=g) hg
 refine ⟨qaJ B Q,qih h.basis.real hs.family.sub hu,
  qfD hε (fun g hg r=>⟨hQ g hg r,?_⟩) _⟩
 apply kw _ (zero_lt_one.trans_le h.one)
 rw [wP]
 exact (ka (hb g hg r) (ke _)).trans hk
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P:FF CC} {G:qb->Prop} {q C:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {g:qb} {z:CC->κ->RR}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ->ℕ} {R:γ->FF ι} {i:γ} {j:β} {B:γ->qb->β->β->CC}
structure jk (a:ι->qc P) (G:qb->Prop)
  (q:RR) (I:FF ι) (H:qb->β->β->CC):Prop where
 qmk:∀ g,G g->∀ x,‖matrix (H g) x‖<=3*exp (qlZ q 1)*‖x‖
 qml:∀ g,G g->∀ x,‖x‖<=3*exp (qlZ q 1)*‖matrix (H g) x‖
 close:∀ g,G g->∀ h,G h->
  (∀ i∈I,‖(a i).slope g-(a i).slope h‖<=exp (-qlZ q 90))->
  ∀ x,‖matrix (H g) x-matrix (H h) x‖<=exp (-qlZ q 89)/2*‖x‖
lemma qbu {x:γ×β->RR} {r:RR} (hr:0<=r)
  (hp:∀ i,‖part x i‖<=r):‖x‖<=r:=by
 apply (ko hr).mpr
 rintro ⟨i,j⟩
 exact (up (part x i) j).trans (hp i)
variable {A:qb->Module.End RR (γ×β->RR)}
omit [Fintype ι] in
lemma Stair.qmk (h:Stair t G B A (exp (-qlZ q 140)))
  (hl:∀ i,jk a G q (R i) (B i)) (hg:G g) (x:γ×β->RR):
  ‖A g x‖<=qO q*‖x‖:=by
 apply qbu (kG (qam _).le (kh _))
 intro i
 have he:=ws (matrix (B i g) (part x i)) (part (A g x) i)
 rw [zz] at he
 apply he.trans
 apply (kr (((hl i).qmk _ hg _).trans
  (ka (qcf x i) (by positivity))) (h.close _ hg i x)).trans
 rw [<-uN]
 apply kb _ (kh _)
 unfold qO
 linarith [kK.mpr (show -qlZ q 140<=qlZ q 1 from
  (neg_nonpos.mpr (qh ..).le).trans (qh ..).le)]
lemma absorb {N:ℕ} (hN:qmb N q C):
  3*exp (qlZ q 1)*exp (-qlZ q 140)<=1/4:=by
 rw [kS (by norm_num:(0:RR) < 4)]
 apply kl _ exp_zero.le
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hN.step (show (1:RR)+1<=140 by norm_num),hN.tall (wE 1)]
omit [Fintype ι] in
lemma Stair.qfL (h:Stair t G B A (exp (-qlZ q 140)))
  (hl:∀ i,jk a G q (R i) (B i)) (hN:qmb #P q C)
  (hg:G g) (x:γ×β->RR):
  ‖x‖<=qO q*‖A g x‖:=by
 have hv:‖x‖<=3*exp (qlZ q 1)*(‖A g x‖+exp (-qlZ q 140)*‖x‖):=by
  apply qbu (by positivity)
  intro i
  apply ((hl i).qml _ hg _).trans
  apply ka _ (by positivity)
  exact (ws _ _).trans
    (kr (qcf _ _) (h.close g hg i x))
 unfold qO
 rw [mul_add,<-ks] at hv
 linarith [kb (absorb hN) (kh x)]
lemma qgq {N:ℕ} (hN:qmb N q C) {r:RR} (hr:90<=r):
  4*exp (-qlZ q r)<=exp (-qlZ q 89):=by
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hN.step (show (89:RR)+1<=r by linarith),hN.tall (show (1:RR)<=89 by norm_num)]
omit [Fintype ι] in
lemma Stair.qfM (h:Stair t G B A (exp (-qlZ q 140)))
  (hl:∀ i,jk a G q (R i) (B i)) (hN:qmb #P q C)
  (ht:∀ i,t i<kd γ)
  {g':qb} (hg:G g) (hg':G g')
  (hd:∀ i∈past t R (kd γ),
    ‖(a i).slope g-(a i).slope g'‖<=exp (-qlZ q 90)) (x:γ×β->RR):
  ‖(A g-A g') x‖<=exp (-qlZ q 89)*‖x‖:=by
 apply qbu (by positivity)
 intro i
 have hm:=(hl i).close _ hg _ hg' (fun j hj=>hd j (jP.mpr ⟨i,ht i,hj⟩)) (part x i)
 have hb:=hm.trans (ka (qcf _ _) (by positivity))
 let y:=matrix (B i g) (part x i)
 let z:=matrix (B i g') (part x i)
 have he:part ((A g-A g') x) i=
    (part (A g x) i-y)-(part (A g' x) i-z)+(y-z):=by
  change part (A g x) i-part (A g' x) i=_
  abel
 rw [he]
 apply (uU _ _).trans
 apply (kr (ut (h.close _ hg _ x) (h.close _ hg' _ x)) hb).trans
 linarith [kb (qgq hN (show (90:RR)<=140 by norm_num))
  (kh x)]
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {f b:ι->CC} {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {t:γ->ℕ} {R:γ->FF ι} {i:γ} {j:β} {W:γ->β->ι->CC} {B:γ->qb->β->β->CC} {p:RR}
lemma qke (hd:Size q ι) (f:κ->ι) (hf:Function.Injective f):Size q κ:=
 ⟨ke _,(kk.mpr (Fintype.card_le_of_injective f hf)).trans hd.le⟩
lemma qfs (hd:Size q ι):(kd ι:RR)<=qlZ q 1:=by
 rw [qlZ,uG]
 exact hd.le
lemma qeo (q:RR):q/10000<=qlZ q 1:=by
 rw [qlZ,uG]
 linarith [add_one_le_exp (q/10000)]
variable {N:ℕ}
lemma qhD (hN:qmb N q C) (hp:250<=p) (hβ:Size q β):
  1+kd β*exp (qlZ q (p-10))<=exp (qlZ q p):=by
 unfold Size at hβ
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [hN.step (show p-10+1<=p by linarith),qeo q,
  hN.qj (show 1<=p-10 by linarith),hN.tall (wE 1)]
lemma qhE (hN:qmb N q C) (hp:250<=p) (hβ:Size q β)
  (hk:Size q (γ×β)):
  kd (γ×β)*
    (exp (qlZ q 17)*exp (qlZ q (p-10))+
      kd β*exp (qlZ q (p-10))*exp (qlZ q (p-10)))<=
    exp (qlZ q p)*exp (-qlZ q 140):=by
 unfold Size at hβ hk
 rw [<-kL (qlZ q p)]
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 have hup {k:RR} (hk:k<=140):=hN.qj (show k<=p-10 by linarith)
 split <;> linarith [hN.step (show p-10+1<=p by linarith),qeo q,hup (wE 140),
  hup (show (1:RR)<=140 by norm_num),hup (show (17:RR)<=140 by norm_num),
  hN.tall (wE 1)]
lemma qhF (hN:qmb N q C) (hd:Size q γ) (p:RR):
  exp (qlZ q p)^kd γ*exp (qlZ q (p-10))<=
    exp (qlZ q (p+200)/qlZ q 100):=by
 rw [<-exp_nat_mul,<-kL,kK,show p+200=p+100+100 by ring,
  qaU q (p+100),mul_div_cancel_right₀ _ (qh ..).ne']
 have hm:=kb (qfs hd) (qh q p).le
 rw [kQ (qlZ q 1),<-qaU] at hm
 linarith [hN.step (show p+1+1<=p+100 by linarith),
  hN.qj (show p-10<=p+1 by linarith),qh q (p+1)]
set_option maxHeartbeats 1800000 in
lemma qia [Nonempty γ] [Nonempty β] (hN:qmb #P q C)
  (hd:Size q ι) (hs:State a univ q S G v) (hp:250<=p) (hp':p<=2100)
  (ht:Function.Injective t) (ht':∀ i,t i<kd γ)
  (hr:∀ i j,i≠j->Disjoint (R i) (R j))
  (hw:∀ i,Layer a S G (past t R (t i)) (R i) (exp (qlZ q (p-10))) (W i) (B i))
  (hl:∀ i,jk a G q (R i) (B i)):
  ∃ z M e,Chart (κ:=γ×β) a (past t R (kd γ)) z M e G q (qlZ q (p+200)) S∧
    Stair t G B M (exp (-qlZ q 140)):=by
 obtain ⟨i⟩:=‹Nonempty γ›
 obtain ⟨j⟩:=‹Nonempty β›
 have hb:Size q β:=by
  unfold Size
  rw [(hw i).card]
  exact hd.sub _
 have h:qJ a S G t R W B (exp (qlZ q (p-10))) (exp (qlZ q p)):=
  ⟨ht,ht',hr,hw,one_le_exp (qh ..).le,qhD hN hp hb⟩
 have hk:Size q (γ×β):=by
  unfold Size
  rw [h.card]
  exact hd.sub _
 have hγ:=qke hk (fun b:γ=>(b,j)) (fun _ _ h=>(Prod.mk.inj h).1)
 obtain ⟨A,ha,hst⟩:=h.action hs hN (kn _).le (qhE hN hp hb hk)
 obtain ⟨e,he⟩:=h.basis.encoding hs ha
 refine ⟨_,A,e,⟨he,hk,?_,hN.qj (by linarith),hN.qj (by linarith),
  h.basis.diameter (kn _).le (fun k=>(h.size k).trans (qhF hN hγ _)),
  h.basis.thick (fun _ hf=>h.bounded hf) hk hN,
  fun _ hg=>hst.qmk hl hg,fun _ hg=>hst.qfL hl hN hg,
  fun _ hg _ hg' hh=>hst.qfM hl hN ht' hg hg' hh⟩,hst⟩
 rw [<-card_pos,<-h.card]
 exact Fintype.card_pos
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {u c:κ->CC}
namespace qm
variable {γ:Type*} [Fintype γ] {i:γ}
variable {r s:ι->CC} {l k:ι} {α:CC}
def diff (a:ι->qc P) (f:ι->CC) (x y:CC):=qmc a f x-qmc a f y
lemma qbG (x y:CC):diff a (f+b) x y=diff a f x y+diff a b x y:=by
 simp only [diff,qcE]
 abel
lemma qbJ (x y:CC):diff a (f-b) x y=diff a f x y-diff a b x y:=by
 simp only [diff,vl]
 abel
lemma qbI (x y:CC):diff a (α • f) x y=α*diff a f x y:=by
 simp only [diff,jg,wb]
lemma qbH (l:ι) (x y:CC):
  diff a (Pi.single l α) x y=α*((a l).val x-(a l).val y):=by
 simp only [diff,qmc,single_dotProduct,wb]
def qw (a:ι->qc P) (f b:ι->CC):Prop:=
 ∀ x y,conj (diff a f x y)=diff a b x y
def qT (a:ι->qc P) (J:FF ι):Prop:=
 ∀ f∈rows J,∃ b∈rows J,qw a f b
def Pair (a:ι->qc P) (l k:ι):Prop:=
 ∃ e:CC,e≠0∧∀ x y,
  conj ((a l).val x-(a l).val y)=e*((a k).val x-(a k).val y)
omit [Fintype ι] in
lemma Pair.symm (hp:Pair a l k):Pair a k l:=by
 obtain ⟨e,he,hd⟩:=hp
 have ne:=(map_ne_zero (starRingEnd CC)).mpr he
 refine ⟨(conj e)⁻¹,inv_ne_zero ne,fun x y=> ?_⟩
 apply mul_left_cancel₀ ne
 rw [mul_inv_cancel_left₀ ne,<-map_mul,<-hd,zl]
lemma qw.flip (h:qw a f b):qw a b f:=fun x y=>by
 rw [<-h,zl]
lemma qw.add (h:qw a f b) (h':qw a r s):
  qw a (f+r) (b+s):=fun x y=>by
 rw [qbG,qbG,wC,h,h']
lemma qw.sub (h:qw a f b) (h':qw a r s):
  qw a (f-r) (b-s):=fun x y=>by
 rw [qbJ,qbJ,uK,h,h']
lemma qw.scale (h:qw a f b) (c:CC):
  qw a (c • f) (conj c • b):=fun x y=>by
 rw [qbI,qbI,map_mul,h]
lemma qw.width (h:qw a f b) (S:FF CC):osc a S b=osc a S f:=by
 have hv {u v} (ht:qw a u v):osc a S v<=osc a S u:=by
  apply jR (qv ..)
  intro x hx y hy
  change ‖diff a v x y‖<=_
  rw [<-ht,uZ]
  exact jj a u hx hy
 exact zQ (hv h) (hv h.flip)
def avg (f b:ι->CC):=(2:CC)⁻¹ • (f+b)
lemma qw.real (h:qw a f b):qA a (avg f b):=by
 intro x y
 change conj (diff a (avg f b) x y)=diff a (avg f b) x y
 unfold avg
 rw [qbI,qbG,map_mul,wC,h,h.flip,map_inv₀,map_ofNat,wW]
lemma qec (a:ι->qc P) (S:FF CC) (f b:ι->CC):
  osc a S (f+b)<=osc a S f+osc a S b:=by
 simp only [osc,wC]
 exact uU ..
lemma qw.qcI (h:qw a f b) (S:FF CC):
  osc a S (avg f b)<=osc a S f:=by
 rw [avg,qP,zb,zI]
 have hh:=qec a S f b
 rw [h.width S] at hh
 linarith
omit [Fintype ι] in
lemma qay {l:ι} (h:l∈J) (α:CC):Pi.single l α∈rows J:=by
 intro i hi
 exact zH (show i≠l from fun e=>hi (e.symm ▸ h)) _
lemma Pair.single (hp:Pair a l k) (c:CC):∃ e,qw a (Pi.single l c) (Pi.single k e):=by
 obtain ⟨e,_,hd⟩:=hp
 refine ⟨conj c*e,fun x y=> ?_⟩
 rw [qbH,qbH,map_mul,hd,ks]
lemma qjw (hp:∀ l∈J,∃ k∈J,Pair a l k):qT a J:=by
 intro f hf
 have hv:∀ l∈J,∃ s∈rows J,qw a (Pi.single l (f l)) s:=by
  intro l hl
  obtain ⟨k,hk,hp⟩:=hp l hl
  obtain ⟨c,hc⟩:=hp.single (f l)
  exact ⟨_,qay hk c,hc⟩
 choose! s hs hc using hv
 have he:f=∑ l∈J,Pi.single l (f l):=by
  ext1 k
  simp [Finset.sum_apply,Pi.single_apply]
  exact hf _
 refine ⟨∑ l∈J,s l,(rows _).sum_mem hs,?_⟩
 conv=>lhs;rw [he]
 suffices ∀ I⊆J,qw a (∑ l∈I,Pi.single l (f l)) (∑ l∈I,s l) from
  this _ Subset.rfl
 intro I hi
 induction I using wk with
 | empty=>intro x y;simp [diff,qmc]
 | @insert l I hl ih=>
  rw [sum_insert hl,sum_insert hl]
  exact (hc l (hi (uQ ..))).add (ih ((wm ..).trans hi))
lemma qT.extend (h:qT a J) (hp:Pair a l k) (hf:f∈rows (insert l J)):
  ∃ b∈rows (insert k J),qw a f b:=by
 have hr:f-Pi.single l (f l)∈rows J:=
  vr ((rows _).sub_mem hf (qay (uQ ..) _)) (by simp)
 obtain ⟨s,hs,hs'⟩:=h _ hr
 obtain ⟨c,hc⟩:=hp.single (f l)
 exact ⟨_,(rows _).add_mem (qQ (wm ..) hs)
  (qay (uQ ..) c),by simpa only [wo] using hs'.add hc⟩
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {J:FF ι} {f b:ι->CC} {c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {R:γ->FF ι} {j:β}
variable {r s d:ι->CC}
open scoped Pointwise
variable {V:Submodule CC (ι->CC)}
def jt (a:ι->qc P) (S:FF CC) (V:Submodule CC (ι->CC))
  (f:ι->CC):Prop:=
 ∀ (c:CC) (b:ι->CC),b-c • f∈V->‖c‖*osc a S f<=osc a S b
lemma minimize (a:ι->qc P) (S:FF CC) (V:Submodule CC (ι->CC))
  (f:ι->CC):∃ r∈V,jt a S V (f-r):=by
 let R:=V.map (onPairs a S)
 obtain ⟨x,hx,he⟩:=R.closed_of_finiteDimensional.exists_infDist_eq_dist
  ⟨0,R.zero_mem⟩ (onPairs a S f)
 obtain ⟨r,hr,rfl⟩:=Submodule.mem_map.mp hx
 refine ⟨r,hr,?_⟩
 intro c b hb
 by_cases h:c=0
 ·simpa only [h,zY,uM] using qv a S b
 have hm:f-c⁻¹ • b∈V:=by
  have hh:=V.sub_mem hr (V.smul_mem c⁻¹ hb)
  rw [wL,inv_smul_smul₀ h] at hh
  convert hh using 1
  abel
 have hh:onPairs a S (f-c⁻¹ • b)∈R:=Submodule.mem_map.mpr ⟨_,hm,rfl⟩
 have hs:=(zZ he.symm).trans (Metric.infDist_le_dist_of_mem hh)
 rw [uk,uk,<-uK,<-uK,sub_sub_cancel] at hs
 change osc a S (f-r)<=osc a S (c⁻¹ • b) at hs
 rw [qP,zb] at hs
 exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs
lemma jt.replace (h:jt a S V f) (hb:b-f∈V) (hw:osc a S b<=osc a S f):
  jt a S V b:=by
 intro c d hd
 apply (ka hw (kh c)).trans
 apply h
 simpa only [wL,sub_add_sub_cancel] using V.add_mem hd (V.smul_mem c hb)
lemma jt.scale (h:jt a S V f) (c:CC):jt a S V (c • f):=by
 intro d b hb
 rw [smul_smul] at hb
 rw [qP,<-ks,<-us]
 exact h _ _ hb
lemma jt.le (h:jt a S V f) (hb:b-f∈V):osc a S f<=osc a S b:=by
 simpa using h 1 b (by simpa using hb)
def qcB (a:ι->qc P) (V:Submodule CC (ι->CC)):Prop:=
 ∀ f∈V,∃ b∈V,qw a f b
lemma qdV (S:FF CC) (hv:qcB a V) (hf:qA a f):
  ∃ r∈V,qA a r∧qA a (f-r)∧jt a S V (f-r):=by
 obtain ⟨r,hr,hop⟩:=minimize a S V f
 obtain ⟨s,hs,hc⟩:=hv _ hr
 have he:f-avg r s=avg (f-r) (f-s):=by
  unfold avg
  ext1 j
  simp only [uA,un,uB,uw]
  ring
 have hm:=V.smul_mem ((2:CC)⁻¹) (V.add_mem hr hs)
 have hc':=qw.sub (show qw a f f from hf) hc
 refine ⟨avg r s,hm,hc.real,by rw [he];exact hc'.real,hop.replace ?_ ?_⟩
 ·rw [zW]
  exact V.sub_mem hr hm
 rw [he]
 exact hc'.qcI S
def vz (J:FF ι) (f:ι->CC):=rows J ⊔ Submodule.span CC {f}
omit [Fintype ι] in
lemma qap:b∈vz J f<->∃ c:CC,b-c • f∈rows J:=by
 rw [vz,Submodule.mem_sup]
 constructor
 ·rintro ⟨x,hx,y,hy,rfl⟩
  obtain ⟨c,rfl⟩:=kU.mp hy
  exact ⟨c,by simpa⟩
 rintro ⟨c,hc⟩
 exact ⟨_,hc,_,kU.mpr ⟨c,rfl⟩,wo ..⟩
lemma qT.stable (h:qT a J) (hf:qA a f):
  qcB a (vz J f):=by
 intro b hb
 obtain ⟨c,hc⟩:=qap.mp hb
 obtain ⟨d,hd,he⟩:=h _ hc
 refine ⟨d+conj c • f,qap.mpr ⟨conj c,by simpa⟩,?_⟩
 simpa only [wo] using he.add ((show qw a f f from hf).scale c)
lemma qT.qjo (h:qT a J) (hfid:qC a S univ)
  (hf:qA a f) (hb:qA a b) (he:b∈vz J f):
  ∃ c:RR,b-(c:CC) • f∈rows J:=by
 obtain ⟨c,hc⟩:=qap.mp he
 obtain ⟨s,hs,ht⟩:=h _ hc
 have hu:=(show qw a b b from hb).sub ((show qw a f f from hf).scale c)
 have hv:s-(b-conj c • f)=0:=by
  apply hfid _ (vY.mpr (by simp))
  apply zQ _ (qv ..)
  apply jR uC
  intro x _ y _
  change ‖diff _ _ _ _‖<=_
  rw [qbJ,<-ht,<-hu,sub_self,zY]
 rw [sub_eq_zero.mp hv] at hs
 refine ⟨c.re,?_⟩
 have hh:b-(c.re:CC) • f=avg (b-c • f) (b-conj c • f):=by
  unfold avg
  rw [sub_add_sub_comm,<-add_smul,Complex.add_conj]
  ext1 j
  simp only [uA,un,uB,uw]
  push_cast
  ring
 rw [hh]
 exact (rows _).smul_mem _ ((rows _).add_mem hc hs)
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {J:FF ι} {f b:ι->CC} {u c:κ->CC}
namespace qm
variable {r s d:ι->CC} {l k:ι} {α:CC}
structure qG (a:ι->qc P) (S:FF CC) (J:FF ι)
  (l:ι) (f:ι->CC):Prop where
 off:l ∉ J
 mem:f∈rows (insert l J)
 width:osc a S f=1
 opt:jt a S (rows J) f
lemma qG.ne (h:qG a S J l f):f l≠0:=by
 intro hz
 have hb:=h.opt.le (b:=0) (by rw [zero_sub];exact (rows _).neg_mem (vr h.mem hz))
 rw [h.width,osc,map_zero,zY] at hb
 exact zero_lt_one.not_ge hb
lemma qG.bound (h:qG a S J l f) (hb:b - α • f∈rows J):
  ‖α‖<=osc a S b:=by simpa only [h.width,wl] using h.opt α b hb
lemma qG.qet (hfid:qC a S univ) (h:qT a J) (hl:l ∉ J)
  (hr:∀ x y,conj ((a l).val x-(a l).val y)=(a l).val x-(a l).val y):
  ∃ f,qG a S J l f∧qA a f:=by
 let u:ι->CC:=Pi.single l (1:CC)
 have hu:qA a u:=by
  change qw a u u
  intro x y
  unfold u
  rw [qbH,uG,hr]
 obtain ⟨r,hm,_,he,hop⟩:=qdV (V:=rows J) S h hu
 have ht:u-r∈rows (insert l J):=(rows _).sub_mem
  (qay (uQ ..) _) (qQ (wm ..) hm)
 have hn:0<osc a S (u-r):=by
  apply wT (qv ..)
  intro hh
  have hb:=congrFun (hfid _ (qQ (zO _) ht) hh.symm) l
  simp [u,hm l hl] at hb
 let c:=(osc a S (u-r))⁻¹
 refine ⟨(c:CC) • (u-r),⟨hl,(rows _).smul_mem _ ht,?_,hop.scale _⟩,qA.scale he⟩
 rw [qP,kj,wa (inv_nonneg.mpr hn.le)]
 exact wQ hn.ne'
lemma qG.exists' (hfid:qC a S univ) (hl:l ∉ J):
  ∃ f,qG a S J l f:=by
 obtain ⟨f,hf,hw,hc⟩:=(hfid.mono (zO _)).pivot hl
 refine ⟨f,hl,hf,hw,?_⟩
 intro c b hb
 have hn:f l≠0:=by
  intro e
  obtain ⟨d,hd,he⟩:=hc (Pi.single l 1) (qay (uQ ..) _)
  have hv:=hd l hl
  simp [e] at hv
 have hmem:b∈rows (insert l J):=by
  simpa using (rows _).add_mem (qQ (wm ..) hb)
    ((rows (insert l J)).smul_mem c hf)
 obtain ⟨d,hd,he⟩:=hc _ hmem
 have h₁:=hb l hl
 have h₂:=hd l hl
 simp only [uA,un,uw,sub_eq_zero] at h₁ h₂
 rw [hw,wl,wj hn (h₁.symm.trans h₂)]
 exact he
lemma qG.reflect (h:qG a S J l f) (hj:qT a J)
  (hk:k ∉ J) (hp:Pair a l k):
  ∃ b,qG a S J k b∧qw a f b:=by
 obtain ⟨b,hb,he⟩:=hj.extend hp h.mem
 refine ⟨b,⟨hk,hb,(he.width S).trans h.width,?_⟩,he⟩
 intro c r hr
 obtain ⟨s,hs,hs'⟩:=hj _ hr
 have hc:=(hs'.add (he.flip.scale c))
 rw [wo] at hc
 have hh:=h.opt (conj c) (s+conj c • f) (by simpa)
 rw [uZ,hc.width S,<-he.width S] at hh
 exact hh
lemma qG.phase (h:qG a S J l f) (hc:‖α‖=1):
  qG a S J l (α • f):=
 ⟨h.off,(rows _).smul_mem _ h.mem,by rw [qP,hc,uG,h.width],h.opt.scale _⟩
lemma qG.expand (h:qG a S J l f) (hb:b∈rows (insert l J)):
  ∃ c:CC,b-c • f∈rows J∧‖c‖<=osc a S b:=by
 have he:b-(b l/f l) • f∈rows J:=by
  apply vr ((rows _).sub_mem hb ((rows _).smul_mem _ h.mem))
  rw [uA,un,uw,uH _ h.ne,sub_self]
 exact ⟨_,he,h.bound he⟩
structure Twins (a:ι->qc P) (S:FF CC) (J:FF ι)
  (l k:ι) (f b:ι->CC):Prop where
 left:qG a S J l f
 right:qG a S J k b
 refl:qw a f b
 ne:l≠k
lemma twins (hfid:qC a S univ) (hj:qT a J) (hl:l ∉ J)
  (hk:k ∉ J) (hne:l≠k) (hp:Pair a l k):∃ f b,Twins a S J l k f b:=by
 obtain ⟨f,hf⟩:=qG.exists' hfid hl
 obtain ⟨b,hb,hc⟩:=hf.reflect hj hk hp
 exact ⟨f,b,hf,hb,hc,hne⟩
lemma Twins.qhG (h:Twins a S J l k f b):f k=0:=
 h.left.mem _ (by simp [h.ne.symm,h.right.off])
lemma Twins.qeB (h:Twins a S J l k f b):b l=0:=
 h.right.mem _ (by simp [h.ne,h.left.off])
lemma Twins.phase (h:Twins a S J l k f b) (hc:‖α‖=1):
  Twins a S J l k (α • f) (conj α • b):=
 ⟨h.left.phase hc,h.right.phase (by rw [uZ,hc]),h.refl.scale _,h.ne⟩
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {c:κ->CC}
namespace qm
variable {β:Type*} [Fintype β] {j:β}
variable {r d:ι->CC} {l k:ι} {α:CC}
def imag (f b:ι->CC):=avg ((-Complex.I) • f) (Complex.I • b)
omit [Fintype ι] in
lemma qcn (f b:ι->CC):
  avg f b+Complex.I • imag f b=f:=by
 ext1 j
 simp only [imag,avg,uB,un,uw]
 linear_combination (b j-f j)/2*Complex.I_mul_I
omit [Fintype ι] in
lemma qev (f b:ι->CC):
  avg f b-Complex.I • imag f b=b:=by
 ext1 j
 simp only [imag,avg,uB,uA,un,uw]
 linear_combination (f j-b j)/2*Complex.I_mul_I
lemma Twins.rotate (h:Twins a S J l k f b):
  Twins a S J l k ((-Complex.I) • f) (Complex.I • b):=by
 simpa using h.phase (α:= -Complex.I) (by simp)
lemma Twins.qaM (h:Twins a S J l k f b):osc a S (avg f b)<=1:=
 (h.refl.qcI S).trans_eq h.left.width
lemma Twins.qdz (h:Twins a S J l k f b):osc a S (imag f b)<=1:=
 h.rotate.qaM
lemma Twins.qaL (h:Twins a S J l k f b):qA a (avg f b):=h.refl.real
lemma Twins.qdy (h:Twins a S J l k f b):qA a (imag f b):=h.rotate.qaL
lemma Twins.qaK (h:Twins a S J l k f b):avg f b∈rows (J∪{l,k}):=by
 apply (rows _).smul_mem
 exact (rows _).add_mem (qQ (by grind) h.left.mem) (qQ (by grind) h.right.mem)
lemma Twins.qdx (h:Twins a S J l k f b):imag f b∈rows (J∪{l,k}):=
 h.rotate.qaK
lemma Twins.expand (h:Twins a S J l k f b) (hr:r∈rows (J∪{l,k})):
  ∃ c d:CC,r-(c • f+d • b)∈rows J:=by
 have hj:r∈rows (insert l (insert k J)):=qQ (by grind) hr
 let c:=r l/f l
 have he:r-c • f∈rows (insert k J):=by
  apply vr ((rows _).sub_mem hj ((rows _).smul_mem _ (qQ (by grind) h.left.mem)))
  rw [uA,un,uw,uH _ h.left.ne,sub_self]
 obtain ⟨d,hd,_⟩:=h.right.expand he
 exact ⟨c,d,by rw [<-sub_sub];exact hd⟩
omit [Fintype ι] in
lemma qcP (f b:ι->CC) (c d:CC):
  c • f+d • b=(c+d) • avg f b+((c-d)*Complex.I) • imag f b:=by
 conv=>lhs;lhs;arg 2;rw [<-qcn f b]
 conv=>lhs;rhs;arg 2;rw [<-qev f b]
 module
lemma Twins.span (h:Twins a S J l k f b) (hr:r∈rows (J∪{l,k})):
  ∃ c d:CC,r-(c • avg f b+d • imag f b)∈rows J:=by
 obtain ⟨c,d,he⟩:=h.expand hr
 rw [qcP] at he
 exact ⟨_,_,he⟩
lemma Twins.indep (h:Twins a S J l k f b):imag f b ∉ vz J (avg f b):=by
 intro hm
 obtain ⟨c,hc⟩:=qap.mp hm
 have h₁:=hc l h.left.off
 have h₂:=hc k h.right.off
 simp only [imag,avg,uB,uA,un,uw,
  h.qhG,h.qeB,wA,wV,zero_add] at h₁ h₂
 have e₁: -Complex.I=c:=by
  apply wj h.left.ne
  linear_combination 2*h₁
 have e₂:Complex.I=c:=by
  apply wj h.right.ne
  linear_combination 2*h₂
 have hv:=congrArg Complex.im (e₁.trans e₂.symm)
 norm_num at hv
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {u c:κ->CC}
namespace qm
variable {γ:Type*} [Fintype γ] {t:γ->ℕ}
variable {r s d:ι->CC} {l k:ι}
def Broad (a:ι->qc P) (S:FF CC) (J:FF ι) (f:ι->CC):Prop:=
 ∀ (c:CC) (b:ι->CC),b-c • f∈rows J->‖c‖<=2*osc a S b
lemma qcM (h:jt a S (rows J) (f-r)) (hr:r∈rows J)
  (hw:1/2<=osc a S (f-r)):Broad a S J f:=by
 intro c b hb
 have hm:b-c • (f-r)∈rows J:=by
  rw [wL,<-sub_add]
  exact (rows _).add_mem hb ((rows _).smul_mem _ hr)
 linarith [h c b hm,ka hw (kh c)]
lemma Twins.either (h:Twins a S J l k f b):
  Broad a S J (avg f b)∨Broad a S J (imag f b):=by
 obtain ⟨r,hr,hr'⟩:=minimize a S (rows J) (avg f b)
 obtain ⟨s,hs,hs'⟩:=minimize a S (rows J) (imag f b)
 rcases le_or_gt (1/2) (osc a S (avg f b-r)) with he|he
 ·exact Or.inl (qcM hr' hr he)
 refine Or.inr (qcM hs' hs ?_)
 have ht:avg f b-r+Complex.I • (imag f b-s)-f∈rows J:=by
  have hh:avg f b-r+Complex.I • (imag f b-s)-f=-(r+Complex.I • s):=by
    rw [wL,sub_add_sub_comm,qcn]
    abel
  rw [hh]
  exact (rows _).neg_mem ((rows _).add_mem hr ((rows _).smul_mem _ hs))
 have hh:=(h.left.opt.le ht).trans (qec ..)
 rw [qP,zk,uG,h.left.width] at hh
 linarith
lemma Twins.broad (h:Twins a S J l k f b):
  ∃ u v,Twins a S J l k u v∧Broad a S J (avg u v):=by
 rcases h.either with hu|hv
 ·exact ⟨f,b,h,hu⟩
 exact ⟨_,_,h.rotate,hv⟩
structure jd (a:ι->qc P) (S:FF CC) (J:FF ι)
  (x y u:ι->CC) (t d:RR):Prop where
 broad:Broad a S J x
 size:osc a S x<=1
 shear:|t|<=4
 pos:0<d
 le:d<=1
 width:osc a S u=1
 real:qA a u
 vert:jt a S (vz J x) u
 rel:y-((t:CC) • x+(d:CC) • u)∈rows J
lemma adapt (hfid:qC a S univ) (hj:qT a J)
  (hx:qA a f) (hy:qA a b)
  (h₁:osc a S f<=1) (h₂:osc a S b<=1)
  (hw:Broad a S J f) (hne:b ∉ vz J f):
  ∃ u t d,jd a S J f b u t d:=by
 obtain ⟨r,hr,hr',hb,ho⟩:=qdV S (hj.stable hx) hy
 obtain ⟨t,ht⟩:=hj.qjo hfid hx hr' hr
 let d:=osc a S (b-r)
 have hp:0<d:=by
  apply wT (qv ..)
  intro he
  have hh:=hfid _ (vY.mpr (by simp)) he.symm
  exact hne ((sub_eq_zero.mp hh).symm ▸ hr)
 have hd:d<=1:=(ho.le (b:=b) (by simpa)).trans h₂
 have ht':=hw _ _ ht
 rw [kj,kz] at ht'
 have hrb:=vo a S b (b-r)
 rw [sub_sub_cancel] at hrb
 let u:=((d⁻¹:RR):CC) • (b-r)
 refine ⟨u,t,d,hw,h₁,by unfold d at hd;linarith,hp,hd,?_,
  qA.scale hb,ho.scale _,?_⟩
 ·unfold u
  rw [qP,kj,wa (inv_nonneg.mpr hp.le)]
  exact wQ hp.ne'
 unfold u
 rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'),
  wW,<-sub_sub,sub_sub_cancel]
 exact ht
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {g:qb} {u c:κ->CC}
namespace qm
variable {β:Type*} [Fintype β] {j:β}
variable {d:ι->CC} {l k:ι} {α μ:CC}
variable {x y z':ι->CC} {τ δ:RR}
lemma jd.point (h:jd a S J x y z' τ δ) {j:ι} (hj:j ∉ J):
  y j=τ*x j+δ*z' j:=sub_eq_zero.mp (h.rel j hj)
lemma jd.mem (h:jd a S J x y z' τ δ) (hj:J⊆I)
  (hx:x∈rows I) (hy:y∈rows I):z'∈rows I:=by
 intro j he
 have hh:=h.point (fun hh=>he (hj hh))
 rw [hy _ he,hx _ he,wA,zero_add] at hh
 exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne')
lemma jd.coeff (h:jd a S J x y z' τ δ)
  (hb:b-(α • x+μ • z')∈rows J):
  ‖α‖<=4*osc a S b∧‖μ‖<=osc a S b:=by
 have he:b - μ • z' - α • x∈rows J:=by rw [sub_sub,wW];exact hb
 have hm:=h.vert μ b (qap.mpr ⟨α,he⟩)
 rw [h.width,wl] at hm
 refine ⟨(h.broad _ _ he).trans ?_,hm⟩
 have hh:=vo a S b (μ • z')
 rw [qP,h.width,wl] at hh
 linarith
lemma jd.expand (h:jd a S J x y z' τ δ)
  (hb:b-(α • x+μ • y)∈rows J):
  ∃ c d:CC,b-(c • x+d • z')∈rows J∧
    ‖c‖<=4*osc a S b∧‖d‖<=osc a S b:=by
 have he:b-((α+μ*τ) • x+(μ*δ) • z')∈rows J:=by
  intro j hj
  have ht:=sub_eq_zero.mp (hb j hj)
  simp only [uA,uB,un,uw,ht,h.point hj]
  ring
 exact ⟨_,_,he,h.coeff he⟩
def jF (a:ι->qc P) (G:qb->Prop) (l k:ι):Prop:=
 ∀ g,G g->(a k).slope g=conj ((a l).slope g)
def vu (a:ι->qc P) (J:FF ι) (g:qb)
  (x y:ι->CC) (c:CC):Prop:=
 ∀ j ∉ J,x j*(a j).slope g=c.re*x j-c.im*y j∧
  y j*(a j).slope g=c.im*x j+c.re*y j
set_option maxHeartbeats 1800000 in
lemma Twins.act (h:Twins a S J l k f b) (hp:jF a G l k) (hg:G g):
  vu a J g (avg f b) (imag f b) ((a l).slope g):=by
 intro j hj
 let c:=(a l).slope g
 let u:=(a j).slope g
 let x:=avg f b j
 let y:=imag f b j
 have hf:(x+Complex.I*y)*u=(c.re+c.im*Complex.I)*(x+Complex.I*y):=by
  have he:x+Complex.I*y=f j:=congrFun (qcn f b) j
  rw [he,zU]
  by_cases e:j=l
  ·subst j;exact kQ ..
  rw [h.left.mem _ (by simp [hj,e]),uM,wA]
 have hb:(x-Complex.I*y)*u=(c.re-c.im*Complex.I)*(x-Complex.I*y):=by
  have he:x-Complex.I*y=b j:=congrFun (qev f b) j
  have hc:(c.re:CC)-c.im*Complex.I=conj c:=by
    simpa only [wC,map_mul,zy,Complex.conj_I,mul_neg,zB] using congrArg (starRingEnd CC) (zU c)
  rw [he,hc,<-hp g hg]
  by_cases e:j=k
  ·subst j;exact kQ ..
  rw [h.right.mem _ (by simp [hj,e]),uM,wA]
 change x*u=c.re*x-c.im*y∧y*u=c.im*x+c.re*y
 constructor
 ·linear_combination hf/2+hb/2+c.im*y*Complex.I_mul_I
 apply mul_left_cancel₀ Complex.I_ne_zero
 linear_combination hf/2-hb/2
def low (c:CC) (τ δ:RR):=(1+τ^2)*c.im/δ
omit [Fintype ι] in
lemma vu.adapt (h:vu a J g x y α)
  (he:∀ j ∉ J,y j=τ*x j+δ*z' j) (hp:0<δ):
  ∀ j ∉ J,
    x j*(a j).slope g=
      ((α.re-τ*α.im:RR):CC)*x j+((-δ*α.im:RR):CC)*z' j∧
    z' j*(a j).slope g=
      (low α τ δ:CC)*x j+((α.re+τ*α.im:RR):CC)*z' j:=by
 intro j hj
 obtain ⟨h₁,h₂⟩:=h j hj
 rw [he j hj] at h₁ h₂
 unfold low
 push_cast
 constructor
 ·linear_combination h₁
 have hd:(δ:CC)≠0:=Complex.ofReal_ne_zero.mpr hp.ne'
 field_simp
 linear_combination h₂-(τ:CC)*h₁
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {D L:RR}
variable {d:ι->CC} {l k:ι}
variable {x y:ι->CC} {H:RR}
omit [Fintype ι] in
lemma qeE (w:κ->ι->CC) (c:κ->CC) (d:CC):
  ql (fun j=>d • w j) c=d • ql w c:=by
 simp only [ql,smul_sum]
 exact kF rfl fun _ _=>smul_comm ..
lemma qdK {D H:RR} {b:qb->κ->κ->CC}
  (hs:kd κ=#I)
  (hw:∀ j,w j∈rows (J∪I))
  (hr:∀ j,qA a (w j))
  (hh:∀ j,osc a S (w j)<=D) (hp:0<H) (hd:H*D<=L)
  (he:∀ f∈rows (J∪I),∃ c,f-ql w c∈rows J∧‖c‖<=H*osc a S f)
  (ha:∀ g,G g->∀ j,moved a g (w j)-ql w (b g j)∈rows J)
  (hb:∀ g,G g->∀ j,‖b g j‖<=L):
  ∃ w',Layer a S G J I L w' b:=by
 refine ⟨fun j=>(H:CC) • w j,hs,fun j=>(rows _).smul_mem _ (hw j),
  fun j=>qA.scale (hr j),?_,?_,?_,hb⟩
 ·intro j
  rw [qP,kj,norm_of_nonneg hp.le]
  exact (ka (hh j) hp.le).trans hd
 ·intro f hf
  obtain ⟨c,hc,hc'⟩:=he _ hf
  refine ⟨(H:CC)⁻¹ • c,?_,?_⟩
  · rw [qeE,qbz,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
    exact hc
  rw [wO,zb,kj,norm_of_nonneg hp.le]
  exact (inv_mul_le_iff₀ hp).mpr hc'
 intro g hg j
 rw [qdW,qeE,<-wL]
 exact (rows _).smul_mem _ (ha _ hg j)
def two {X:Type*} (x y:X) (i:Bool):=if i then x else y
@[simp] theorem vZ {X:Type*} (x y:X):two x y true=x:=rfl
@[simp] theorem qaa {X:Type*} (x y:X):two x y false=y:=rfl
lemma qcz {X:Type*} [NormedAddCommGroup X] {x y:X}
  (hx:‖x‖<=H) (hy:‖y‖<=H):‖two x y‖<=H:=by
 apply (ko ((kh _).trans hx)).mpr
 rintro (_|_)
 ·exact hy
 exact hx
omit [Fintype ι] in
lemma qga (x y:ι->CC) (c d:CC):
  ql (two x y) (two c d)=c • x+d • y:=by
 rw [ql,Fintype.sum_bool]
 rfl
lemma qdQ (b:Bool->Bool->CC) (x:Bool->RR) (j:Bool):
  matrix b x j=(b j true).re*x true+(b j false).re*x false:=by
 simp [jQ,jb]
lemma qfd {b:qb->Bool->Bool->CC} (hne:l≠k)
  (hx:x∈rows (J∪{l,k})) (hy:y∈rows (J∪{l,k}))
  (hx':qA a x) (hy':qA a y)
  (h₁:osc a S x<=D) (h₂:osc a S y<=D)
  (hp:0<H) (hd:H*D<=L)
  (he:∀ f∈rows (J∪{l,k}),∃ c d:CC,
    f-(c • x+d • y)∈rows J∧‖c‖<=H*osc a S f∧‖d‖<=H*osc a S f)
  (ha:∀ g,G g->∀ j,moved a g (two x y j) -
    (b g j true • x+b g j false • y)∈rows J)
  (hb:∀ g,G g->∀ j,‖b g j‖<=L):
  ∃ w',Layer a S G J {l,k} L w' b:=by
 apply qdK (w:=two x y) (by rw [card_pair hne,zS])
  (fun j=>by cases j;exact hy;exact hx)
  (fun j=>by cases j;exact hy';exact hx')
  (fun j=>by cases j;exact h₂;exact h₁) hp hd _ _ hb
 ·intro f hf
  obtain ⟨c,d,hh,hc,hd⟩:=he _ hf
  exact ⟨_,by rw [qga];exact hh,qcz hc hd⟩
 intro g hg j
 rw [ql,Fintype.sum_bool]
 exact ha g hg j
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I:FF ι} {g:qb} {c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {D:RR}
variable {r:ι->CC} {l:ι} {α μ:CC} {N:ℕ}
variable {x y:ι->CC}
structure Tests (e:β->(β->RR)->CC):Prop where
 sub:∀ j x y,e j (x-y)=e j x-e j y
 qmk:∀ j x,‖e j x‖<=2*‖x‖
 qml:∀ x r,0<=r->(∀ j,‖e j x‖<=r)->‖x‖<=r
def testReal (i:β) (x:β->RR):CC:=x i
lemma qfa:Tests (testReal (β:=β)) where
 sub _ _ _:=by simp [testReal]
 qmk j x:=by
  rw [testReal,kj];linarith [up x j,kh x]
 qml x r hr he:=by
  apply (ko hr).mpr
  intro j
  simpa only [testReal,kj] using he j
def vt (_:Bool) (x:Bool->RR):CC:=x true+x false*Complex.I
lemma qkN:Tests vt where
 sub _ _ _:=by simp [vt];ring
 qmk _ x:=by
  apply (uU _ _).trans
  rw [us,zk,wl,kj,kj]
  linarith [up x true,up x false]
 qml x r hr he:=by
  apply (ko hr).mpr
  rintro (_|_)
  ·simpa [vt] using (zm _).trans (he true)
  simpa [vt] using (uD _).trans (he true)
def jG (e:β->(β->RR)->CC) (q:RR) (c:CC) (A:β->β->CC):Prop:=
 ∀ j x,‖e j (matrix A x)-c*e j x‖<=exp (-qlZ q 110)*‖x‖
variable {e:β->(β->RR)->CC} {A A':β->β->CC}
lemma jG.qmk (h:jG e q α A) (ht:Tests e)
  (hN:qmb N q C) (hc:Band q α) (x:β->RR):
  ‖matrix A x‖<=3*exp (qlZ q 1)*‖x‖:=by
 apply ht.qml _ _ (by positivity)
 intro j
 have hv:=ws (α*e j x) (e j (matrix A x))
 rw [zz,us] at hv
 have hu:=kP (hc.relax hN).1 (ht.qmk j x) (kh _) (kn _).le
 have he:exp (-qlZ q 110)<=exp (qlZ q 1):=
  kK.mpr ((neg_nonpos.mpr (qh ..).le).trans (qh ..).le)
 linarith [h j x,kb he (kh x)]
lemma jG.qml (h:jG e q α A) (ht:Tests e)
  (hN:qmb N q C) (hc:Band q α) (x:β->RR):
  ‖x‖<=3*exp (qlZ q 1)*‖matrix A x‖:=by
 have hv:‖x‖<=exp (qlZ q 1)*(2*‖matrix A x‖+exp (-qlZ q 110)*‖x‖):=by
  apply ht.qml _ _ (by positivity)
  intro j
  have hm:=ug (kh (e j x)) (hc.relax hN).2
  rw [kQ ‖α‖,ks,<-us] at hm
  apply hm.trans
  apply ka _ (kn _).le
  exact (ws _ _).trans (kr (ht.qmk _ _) (h _ _))
 have he:3*exp (qlZ q 1)*exp (-qlZ q 110)<=1:=by
  apply kl _ exp_zero.le
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step (show (1:RR)+1<=110 by norm_num),hN.tall (wE 1)]
 linarith [kb he (kh x)]
lemma jG.close (h:jG e q α A) (h':jG e q μ A') (ht:Tests e)
  (hN:qmb N q C) (hc:‖α-μ‖<=exp (-qlZ q 90)) (x:β->RR):
  ‖matrix A x-matrix A' x‖<=exp (-qlZ q 89)/2*‖x‖:=by
 apply ht.qml _ _ (by positivity)
 intro j
 have he:e j (matrix A x-matrix A' x)=
    (e j (matrix A x) - α*e j x)-(e j (matrix A' x) - μ*e j x)+
    (α-μ)*e j x:=by rw [ht.sub];ring
 rw [he]
 apply (uU ..).trans
 rw [us]
 apply (kr (ut (h _ _) (h' _ _))
  (kP hc (ht.qmk _ _) (kh _) (kn _).le)).trans
 have hh:8*exp (-qlZ q 90)<=exp (-qlZ q 89):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step (show (89:RR)+1<=90 by norm_num),hN.tall (show (1:RR)<=89 by norm_num)]
 have ho:=kK.mpr (neg_le_neg (hN.qj (show (90:RR)<=110 by norm_num)))
 linarith [kb hh (kh x),
  kb ho (kh x)]
omit [Fintype ι] in
lemma qbY {D:qb->β->β->CC} (ht:Tests e)
  (hN:qmb #P q C) (hf:qp P q a S G) (hl:l∈I)
  (hh:∀ g,G g->jG e q ((a l).slope g) (D g)):
  jk a G q I D where
 qmk g hg:=(hh g hg).qmk ht hN (hf.band _ hg _)
 qml g hg:=(hh g hg).qml ht hN (hf.band _ hg _)
 close g hg g' hg' hc:=(hh g hg).close (hh g' hg') ht hN (hc _ hl)
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {p:RR}
variable {r d:ι->CC} {l k:ι} {α:CC}
variable {x y:ι->CC}
def line (c:CC) (_ _:Unit):=c
def plane (c:CC):Bool->Bool->CC:=
 two (two c.re (-c.im:CC)) (two c.im c.re)
lemma qhJ (q:RR) (hc:α.im=0):jG testReal q α (line α):=by
 intro j x
 have he:=Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hc)
 simp [testReal,jQ,line,jb,he,show j=default from Subsingleton.elim ..]
 positivity
lemma qiO (q:RR) (c:CC):jG vt q c (plane c):=by
 intro j x
 have he:vt j (matrix (plane c) x)=c*vt j x:=by
  simp only [vt,qdQ,plane,vZ,qaa,Complex.neg_re,Complex.ofReal_re]
  push_cast
  conv=>rhs;lhs;rw [<-zU c]
  linear_combination -c.im*x false*Complex.I_mul_I
 rw [he,sub_self,zY]
 positivity
lemma qiN (c:CC) (j:Bool):‖plane c j‖<=‖c‖:=by
 cases j
 ·apply qcz <;> simp [uD,zm]
 apply qcz <;> simp [uD,zm]
omit [Fintype ι] in
lemma vu.rows (h:vu a J g x y α) (i:Bool):
  moved a g (two x y i)-(plane α i true • x+plane α i false • y)∈rows J:=by
 intro j hj
 obtain ⟨hu,hv⟩:=h j hj
 cases i <;> simp [moved,plane,hu,hv,zB]
lemma qdN (hN:qmb #P q C) (hs:State a univ q S G v)
  (h:qG a S J l f) (hf:qA a f)
  (hr:∀ g,G g->((a l).slope g).im=0) (hp:1<=p):
  (∃ w,Layer a S G J {l} (exp (qlZ q p)) w (fun g=>line ((a l).slope g)))∧
  jk a G q {l} (fun g=>line ((a l).slope g)):=by
 refine ⟨⟨fun _=>f,by simp,fun _=>qQ (by grind) h.mem,fun _=>hf,
  fun _=>h.width.trans_le (one_le_exp (qh ..).le),?_,?_,?_⟩,
  qbY qfa hN hs.family (wB l)
  (fun g hg=>qhJ q (hr _ hg))⟩
 ·intro b hb
  obtain ⟨c,hc,hw⟩:=h.expand (qQ (by grind) hb)
  refine ⟨fun _=>c,?_,?_⟩
  ·simpa [ql]
  apply (ko (qv ..)).mpr
  exact fun _=>hw
 ·intro g _ j
  simpa [ql,line,residual] using (vG (a:=a) (g:=g) h.mem)
 intro g hg j
 apply (ko (kn _).le).mpr
 exact fun _=>((hs.family.band _ hg l).relax hN).1.trans
  (kK.mpr (hN.qj hp))
lemma qgK (hN:qmb #P q C) (hs:State a univ q S G v)
  (h:Twins a S J l k f b) (hp:jF a G l k)
  (ht:1<=p)
  (he:∀ r∈rows (J∪{l,k}),∃ c d:CC,
    r-(c • avg f b+d • imag f b)∈rows J∧
    ‖c‖<=exp (qlZ q p)*osc a S r∧‖d‖<=exp (qlZ q p)*osc a S r):
  (∃ w,Layer a S G J {l,k} (exp (qlZ q p)) w (fun g=>plane ((a l).slope g)))∧
  jk a G q {l,k} (fun g=>plane ((a l).slope g)):=by
 refine ⟨qfd h.ne h.qaK h.qdx h.qaL h.qdy h.qaM
  h.qdz (kn _) (wl _).le he (fun _ hg=>(h.act hp hg).rows) ?_,
  qbY qkN hN hs.family (uQ l {k})
    (fun _ _=>qiO q _)⟩
 intro g hg j
 apply (qiN ..).trans
 exact ((hs.family.band _ hg l).relax hN).1.trans (kK.mpr (hN.qj ht))
end qm
namespace qm
variable {β:Type*} [Fintype β] {j:β} {p L:RR}
variable {r d:ι->CC} {l k:ι} {α μ:CC}
lemma Twins.flip (h:Twins a S J l k f b):Twins a S J k l b f:=
 ⟨h.right,h.left,h.refl.flip,h.ne.symm⟩
lemma Twins.extract (h:Twins a S J l k f b) (hr:r-(α • f+μ • b)∈rows J)
  (g:qb):‖α‖*‖(a l).slope g-(a k).slope g‖<=osc a S (residual a g k r):=by
 rw [<-us]
 apply h.left.bound
 intro j hj
 have hr':=sub_eq_zero.mp (hr j hj)
 simp only [residual,moved,uA,un,uB,uw,hr']
 by_cases h₁:j=l
 ·subst j;rw [h.qeB];ring
 rw [h.left.mem _ (by simp [hj,h₁])]
 by_cases h₂:j=k
 ·subst j;ring
 rw [h.right.mem _ (by simp [hj,h₂])]
 ring
lemma Twins.weight (h:Twins a S J l k f b) (hr:r-(α • f+μ • b)∈rows J)
  (hs:State a univ q S G v) (hN:qmb #P q C)
  (hg:G g) (he:exp (-qlZ q p)<=‖(a l).slope g-(a k).slope g‖):
  ‖α‖<=exp (qlZ q p+qlZ q 16)*osc a S r:=by
 rw [kL,ks,show exp (qlZ q p)=(exp (-qlZ q p))⁻¹ by rw [exp_neg,inv_inv],
  le_inv_mul_iff₀ (kn _)]
 rw [kQ]
 apply (ka he (kh _)).trans
 exact (h.extract hr g).trans (hs.action hN _ hg _ (vY.mpr (by simp)) k)
set_option maxHeartbeats 1800000 in
lemma qcg (hN:qmb #P q C) (hs:State a univ q S G v)
  (h:Twins a S J l k f b) (hp:jF a G l k) (hg:G g)
  (hgap:exp (-qlZ q p)<=|((a l).slope g).im|) (ht:16<=p) (hp':p+1<=L):
  (∃ w,Layer a S G J {l,k} (exp (qlZ q L)) w (fun g=>plane ((a l).slope g)))∧
  jk a G q {l,k} (fun g=>plane ((a l).slope g)):=by
 apply qgK hN hs h hp (by linarith)
 intro r hr
 obtain ⟨c,d,he⟩:=h.expand hr
 have hgap':exp (-qlZ q p)<=‖(a l).slope g-(a k).slope g‖:=by
  rw [hp g hg,Complex.sub_conj,us,zk,wl,kj,
    kz,abs_mul,uJ (by norm_num:(0:RR) < 2)]
  linarith [kn (-qlZ q p)]
 have hc:=h.weight he hs hN hg hgap'
 rw [wW (c • f)] at he
 rw [zz] at hgap'
 have hd:=h.flip.weight he hs hN hg hgap'
 have hu:2*exp (qlZ q p+qlZ q 16)<=exp (qlZ q L):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step hp',hN.tall (show 1<=p by linarith),hN.qj ht]
 have hb:=kb hu (qv a S r)
 rw [wW (d • b),qcP] at he
 refine ⟨_,_,he,?_,?_⟩
 ·linarith [uU c d]
 rw [us,zk,wl]
 linarith [zP c d]
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {q C:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {I:FF ι} {c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {p:RR}
variable {α:CC} {N:ℕ}
variable {x:ι->CC} {τ δ:RR}
structure Near (q:RR) (c:CC) (A:Bool->Bool->CC):Prop where
 real:∀ i j,(A i j).im=0
 diag:∀ i,‖A i i-c‖<=exp (-qlZ q 800)
 top:‖A true false‖<=exp (-qlZ q 800)
 bot:‖A false true‖<=exp (-qlZ q 115)
variable {A:Bool->Bool->CC}
lemma Near.est (h:Near q α A) (hN:qmb N q C) (i j:Bool):
  ‖A i j-(if j=i then α else 0)‖<=exp (-qlZ q 115):=by
 have he:=kK.mpr (neg_le_neg (hN.qj (show (115:RR)<=800 by norm_num)))
 cases i <;> cases j <;> simp only [if_true,Bool.false_eq_true,Bool.true_eq_false,
  if_false,sub_zero]
 ·exact (h.diag _).trans he
 ·exact h.bot
 ·exact h.top.trans he
 exact (h.diag _).trans he
lemma Near.models (h:Near q α A) (hN:qmb N q C):jG testReal q α A:=by
 intro i x
 have hr (j):=Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h.real i j))
 have he:testReal i (matrix A x) - α*testReal i x=
    (A i true-(if true=i then α else 0))*x true+
    (A i false-(if false=i then α else 0))*x false:=by
  rw [testReal,qdQ,testReal]
  push_cast
  rw [hr,hr]
  cases i <;> simp <;> ring
 have hu (j):‖(A i j-(if j=i then α else 0))*(x j:CC)‖<=
    exp (-qlZ q 115)*‖x‖:=by
  rw [us,kj]
  exact kP (h.est hN _ _) (up _ _) (kh _) (kn _).le
 rw [he]
 apply (uU ..).trans
 apply (kr (hu true) (hu false)).trans
 rw [<-uN]
 apply kb _ (kh _)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_self]
 linarith [hN.step (show (110:RR)+1<=115 by norm_num),hN.tall (show (1:RR)<=110 by norm_num)]
lemma Near.coeff (h:Near q α A) (hc:Band q α) (hN:qmb N q C)
  (hp:2<=p) (i:Bool):‖A i‖<=exp (qlZ q p):=by
 apply (ko (kn _).le).mpr
 intro j
 let c:=if j=i then α else 0
 have he:=ws c (A i j)
 rw [zz] at he
 have hh:‖c‖<=exp (qlZ q 1):=by
  unfold c
  split
  ·exact (hc.relax hN).1
  rw [zY];positivity
 apply he.trans
 apply (kr hh (h.est hN i j)).trans
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_left (by linarith [qh q 1,qh q 115])]
 linarith [hN.step (show 1+1<=p by linarith),hN.tall (wE 1)]
def skew (q τ δ:RR) (c:CC):Bool->Bool->CC:=
 two (two ((c.re-τ*c.im:RR):CC) ((exp (qlZ q 120)*(-δ*c.im):RR):CC))
    (two ((low c τ δ/exp (qlZ q 120):RR):CC) ((c.re+τ*c.im:RR):CC))
lemma qeL (hN:qmb N q C) (ht:|τ|<=4) (hc:|α.im|<=exp (-qlZ q 900)):
  ‖((α.re+τ*α.im:RR):CC) - α‖<=exp (-qlZ q 800):=by
 have he:((α.re+τ*α.im:RR):CC) - α=((τ:CC)-Complex.I)*α.im:=by
  push_cast
  linear_combination zU α
 rw [he,us,kj,kz]
 have hs:‖(τ:CC)-Complex.I‖<=5:=by
  apply (zP ..).trans
  rw [kj,kz,zk];linarith
 apply (kP hs hc (kM _) (by norm_num)).trans
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hN.step (show (800:RR)+1<=900 by norm_num),hN.tall (show (1:RR)<=800 by norm_num)]
set_option maxHeartbeats 1800000 in
lemma qir (hN:qmb N q C) (ht:|τ|<=4) (hd:|δ|<=1)
  (hc:|α.im|<=exp (-qlZ q 900)) (hb:|low α τ δ|<=4*exp (qlZ q 17)):
  Near q α (skew q τ δ α) where
 real i j:=by cases i <;> cases j <;> simp only [skew,vZ,qaa,Complex.ofReal_im]
 diag i:=by
  cases i
  ·exact qeL hN ht hc
  simpa [skew,zB] using
    qeL hN (show |-τ|<=4 by rwa [abs_neg]) hc
 top:=by
  rw [skew,vZ,qaa,kj,kz,abs_mul,
    abs_mul,abs_neg,uJ (kn _)]
  apply (ka (kP hd hc (kM _) zq)
    (kn _).le).trans
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step (show (800:RR)+1<=900 by norm_num),
    hN.qj (show (120:RR)<=800 by norm_num),qh q 800]
 bot:=by
  rw [skew,qaa,vZ,kj,kz,abs_div,uJ (kn _)]
  apply (zE hb (kn _).le).trans
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step (show (115:RR)+1<=120 by norm_num),
    hN.qj (show (17:RR)<=115 by norm_num),hN.tall (show (1:RR)<=115 by norm_num)]
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {u c:κ->CC} {z:CC->κ->RR}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {B:γ->qb->β->β->CC} {p F:RR}
variable {r d:ι->CC} {l k:ι} {α μ:CC}
variable {x y z':ι->CC} {τ δ:RR}
lemma jd.qhW (h:jd a S J x y z' τ δ)
  (hs:State a univ q S G v) (hN:qmb #P q C)
  (ha:vu a J g x y α) (hg:G g):
  |low α τ δ|<=4*exp (qlZ q 17):=by
 have hm:moved a g z' - ((low α τ δ:CC) • x+
    ((α.re+τ*α.im:RR):CC) • z')∈rows J:=by
  intro j hj
  exact sub_eq_zero.mpr ((ha.adapt (fun _=>h.point) h.pos _ hj).2)
 have ht:=(h.coeff hm).1
 rw [kj,kz] at ht
 apply ht.trans
 apply ka _ (by norm_num)
 have hh:=(hs.action hN).bound hN (hs.family.band g hg) hg
  (f:=z') (vY.mpr (by simp))
 rwa [h.width,wl] at hh
lemma jd.qkf (h:jd a S J x y z' τ δ)
  (ha:vu a J g x y α) (q:RR) (i:Bool):
  moved a g (two ((exp (qlZ q 120):CC) • x) z' i) -
    (skew q τ δ α i true • (exp (qlZ q 120):CC) • x+
     skew q τ δ α i false • z')∈rows J:=by
 intro j hj
 obtain ⟨h₁,h₂⟩:=ha.adapt (fun _=>h.point) h.pos j hj
 rw [uA,sub_eq_zero]
 have hp:=Complex.ofReal_ne_zero.mpr (kn (qlZ q 120)).ne'
 cases i
 ·simp only [moved,qaa,skew,vZ,uB,un,uw,h₂]
  rw [Complex.ofReal_div,<-ks,uH _ hp]
 simp only [moved,qaa,skew,vZ,uB,un,uw]
 rw [ks,h₁,Complex.ofReal_mul (exp _)]
 ring
lemma jd.qkh (h:jd a S J x y z' τ δ)
  (hb:b-(α • x+μ • y)∈rows J) (q:RR):
  ∃ c d:CC,b-(c • (exp (qlZ q 120):CC) • x+d • z')∈rows J∧
    ‖c‖<=4*osc a S b∧‖d‖<=4*osc a S b:=by
 obtain ⟨c,d,he,hc,hd⟩:=h.expand hb
 let F:=exp (qlZ q 120)
 refine ⟨c/F,d,?_,?_,by linarith [qv a S b]⟩
 ·rwa [smul_smul,uH _ (Complex.ofReal_ne_zero.mpr (kn _).ne')]
 rw [wc,kj,norm_of_nonneg (kn _).le]
 exact (div_le_self (kh _) (one_le_exp (qh ..).le)).trans hc
set_option maxHeartbeats 1800000 in
lemma qeM (hN:qmb #P q C) (hs:State a univ q S G v)
  (h:Twins a S J l k f b) (hp:jF a G l k) (hj:qT a J)
  (hc:∀ g,G g->|((a l).slope g).im|<=exp (-qlZ q 900)) (ht:121<=p):
  ∃ w B,Layer a S G J {l,k} (exp (qlZ q p)) w B∧jk a G q {l,k} B∧
    ∀ g,G g->Near q ((a l).slope g) (B g):=by
 obtain ⟨u,v,hu,hw⟩:=h.broad
 obtain ⟨z,τ,δ,ha⟩:=adapt hs.faithful hj hu.qaL hu.qdy
  hu.qaM hu.qdz hw hu.indep
 let B:=fun g=>skew q τ δ ((a l).slope g)
 have he (g) (hg:G g):Near q ((a l).slope g) (B g):=
  qir hN ha.shear (by rw [uJ ha.pos];exact ha.le) (hc _ hg)
    (ha.qhW hs hN (hu.act hp hg) hg)
 have h₁:osc a S ((exp (qlZ q 120):CC) • avg u v)<=exp (qlZ q 120):=by
  rw [qP,kj,norm_of_nonneg (kn _).le]
  exact mul_le_of_le_one_right (kn _).le hu.qaM
 have h₂:osc a S z<=exp (qlZ q 120):=
  ha.width.trans_le (one_le_exp (qh ..).le)
 have hd:4*exp (qlZ q 120)<=exp (qlZ q p):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  linarith [hN.step (show 120+1<=p by linarith),hN.tall (show (1:RR)<=120 by norm_num)]
 have hm:∃ w,Layer a S G J {l,k} (exp (qlZ q p)) w B:=by
  apply qfd hu.ne ((rows _).smul_mem _ hu.qaK)
    (ha.mem wh hu.qaK hu.qdx)
    (qA.scale hu.qaL) ha.real h₁ h₂ (by norm_num) hd _
    (fun g hg=>ha.qkf (hu.act hp hg) q)
    (fun g hg=>(he _ hg).coeff (hs.family.band _ hg l) hN (by linarith))
  intro r hr
  obtain ⟨c,d,ht⟩:=hu.span hr
  exact ha.qkh ht q
 obtain ⟨w,hwm⟩:=hm
 exact ⟨w,B,hwm,qbY qfa hN hs.family (uQ l {k})
  (fun g hg=>(he _ hg).models hN),he⟩
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι:Type*} [Fintype ι] {a:ι->qc P} {I J:FF ι} {f:ι->CC} {g:qb}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {p:RR}
variable {r s:ι->CC} {l k:ι}
variable {H:RR}
variable {l' k':ι} {K:FF ι}
def jB (a:ι->qc P) (g:qb) (k k' j:ι):=
 ((a j).slope g-(a k).slope g)*((a j).slope g-(a k').slope g)
def kill (a:ι->qc P) (g:qb) (k k' l:ι) (f:ι->CC):=
 f-(jB a g k k' l)⁻¹ • residual a g k' (residual a g k f)
omit [Fintype ι] in
lemma vB (a:ι->qc P) (g:qb) (k k' l j:ι) (f:ι->CC):
  kill a g k k' l f j=f j*(1-(jB a g k k' l)⁻¹*jB a g k k' j):=by
 simp only [kill,residual,moved,jB,uA,un,uw]
 ring
omit [Fintype ι] in
lemma qdG (f:ι->CC) (h:jB a g k k' l≠0):
  kill a g k k' l f l=0:=by rw [vB,wQ h,sub_self,wA]
omit [Fintype ι] in
lemma qdH (a:ι->qc P) (g:qb) (l:ι) (f:ι->CC)
  {j:ι} (hj:j∈({k,k'}:FF ι)):
  kill a g k k' l f j=f j:=by
 rw [vB]
 simp only [ww,uE] at hj
 rcases hj with rfl|rfl <;> simp [jB]
set_option maxHeartbeats 1800000 in
lemma qhx (hs:State a univ q S G v) (hN:qmb #P q C)
  (hg:G g) (hp:16<=p)
  (hu:exp (-qlZ q p)<=‖(a l).slope g-(a k).slope g‖)
  (hv:exp (-qlZ q p)<=‖(a l).slope g-(a k').slope g‖):
  jB a g k k' l≠0∧∀ f,
  osc a S (kill a g k k' l f)<=exp (qlZ q (p+1))*osc a S f:=by
 have ht:exp (-qlZ q p)*exp (-qlZ q p)<=‖jB a g k k' l‖:=by
  rw [jB,us]
  exact kP hu hv (kn _).le (kh _)
 have hn:=(kH (kn _) (kn _)).trans_le ht
 refine ⟨norm_pos_iff.mp hn,fun f=> ?_⟩
 have he:‖(jB a g k k' l)⁻¹‖<=exp (qlZ q p)*exp (qlZ q p):=by
  rw [zb]
  rw [exp_neg] at ht
  simpa using (inv_le_inv₀ hn (by positivity)).mpr ht
 have ha:=hs.action hN
 have hb:=ha g hg f (vY.mpr (by simp)) k
 have hc:=ha g hg (residual a g k f) (vY.mpr (by simp)) k'
 apply (vo ..).trans
 rw [qP]
 apply (kr uC (kP he (hc.trans
  (ka hb (kn _).le)) (qv ..) (by positivity))).trans
 unfold qN
 rw [<-ks,<-ks,<-one_add_mul]
 apply kb _ (qv ..)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_def]
 split <;> linarith [hN.step (wE (p+1)),hN.tall (show 1<=p by linarith),
  hN.qj hp]
def Split (a:ι->qc P) (S:FF CC) (J I K:FF ι) (H:RR):Prop:=
 ∀ f∈rows (J∪(I∪K)),∃ r∈rows (J∪I),∃ s∈rows (J∪K),
  f=r+s∧osc a S r<=H*osc a S f∧osc a S s<=H*osc a S f
set_option maxHeartbeats 1800000 in
lemma qkr (hs:State a univ q S G v) (hN:qmb #P q C)
  (hg:G g) (hp:16<=p) (hp':p+2<=H)
  (hi:I={l,l'}) (hk:K={k,k'})
  (hd:∀ i∈I,∀ j∈K,exp (-qlZ q p)<=‖(a i).slope g-(a j).slope g‖):
  Split a S J I K (exp (qlZ q H)):=by
 subst I K
 have ht (i) (hi:i∈({l,l'}:FF ι)):=qhx hs hN hg hp
  (hd _ hi k (by simp)) (hd _ hi k' (by simp))
 obtain ⟨hn,hb⟩:=ht l (by simp)
 obtain ⟨hn',hb'⟩:=ht l' (by simp)
 intro f hf
 let s:=kill a g k k' l' (kill a g k k' l f)
 have hs':osc a S s<=exp (qlZ q (p+1))*exp (qlZ q (p+1))*osc a S f:=
  (hb' _).trans (by rw [ks];exact ka (hb f) (kn _).le)
 have hu:1+exp (qlZ q (p+1))*exp (qlZ q (p+1))<=exp (qlZ q H):=by
  ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
  rw [max_def]
  split <;> linarith [hN.step (show p+1+1<=H by linarith),
    hN.tall (show 1<=p+1 by linarith)]
 have hs'':osc a S f+osc a S s<=exp (qlZ q H)*osc a S f:=
  (kr uC hs').trans (by rw [<-one_add_mul];exact kb hu (qv ..))
 refine ⟨f-s,?_,s,?_,(wo ..).symm,(vo ..).trans hs'',
  (le_add_of_nonneg_left (qv ..)).trans hs''⟩
 ·intro j hj
  rw [uA,sub_eq_zero]
  unfold s
  by_cases h:j∈({k,k'}:FF ι)
  ·rw [qdH _ _ _ _ h,qdH _ _ _ _ h]
  rw [vB,vB,hf j (by grind),uM,uM]
 intro j hj
 unfold s
 by_cases h:j∈({l,l'}:FF ι)
 ·simp only [ww,uE] at h
  rcases h with rfl|rfl
  ·rw [vB,qdG _ hn,uM]
  exact qdG _ hn'
 rw [vB,vB,hf j (by grind),uM,uM]
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {u c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {D L:RR}
variable {r s d:ι->CC}
variable {x y:ι->CC} {H:RR}
variable {K:FF ι} {u₁ u₂:β->ι->CC} {b₁ b₂:qb->β->β->CC}
def blocks (b c:β->β->CC):β ⊕ β->β ⊕ β->CC:=
 Sum.elim (fun j=>Sum.elim (b j) 0) (fun j=>Sum.elim 0 (c j))
omit [Fintype ι] in
lemma qbx (u v:β->ι->CC) (x y:β->CC):
  ql (Sum.elim u v) (Sum.elim x y)=ql u x+ql v y:=by
 rw [ql,wv]
 rfl
set_option maxHeartbeats 1800000 in
lemma qht (h₁:Layer a S G J I L u₁ b₁) (h₂:Layer a S G J K L u₂ b₂)
  (hd:Disjoint I K) (he:Split a S J I K H)
  (hp:0<H) (hD:H*L<=D) (hl:L<=D):
  ∃ w,Layer a S G J (I∪K) D w (fun g=>blocks (b₁ g) (b₂ g)):=by
 refine qdK (w:=Sum.elim u₁ u₂)
  (by rw [Fintype.card_sum,card_union_of_disjoint hd,<-h₁.card,<-h₂.card])
  ?_ ?_ ?_ hp hD ?_ ?_ ?_
 ·rintro (i|i)
  ·exact qQ (by grind) (h₁.sub i)
  exact qQ (by grind) (h₂.sub i)
 ·rintro (i|i)
  ·exact h₁.real i
  exact h₂.real i
 ·rintro (i|i)
  ·exact h₁.size i
  exact h₂.size i
 ·intro f hf
  obtain ⟨r,hr,s,hs,he',hr',hs'⟩:=he _ hf
  obtain ⟨c,hc,hc'⟩:=h₁.expand r hr
  obtain ⟨d,hd,hd'⟩:=h₂.expand s hs
  refine ⟨_,?_,qbb (hc'.trans hr') (hd'.trans hs')⟩
  rw [qbx,he',<-sub_add_sub_comm]
  exact (rows _).add_mem hc hd
 ·intro g hg j
  cases j with
  | inl j=>
    simp only [blocks,Sum.elim_inl,qbx]
    have hz:ql u₂ 0=0:=by simp [ql]
    rw [hz,wV]
    exact h₁.action g hg j
  | inr j=>
    simp only [blocks,Sum.elim_inr,qbx]
    have hz:ql u₁ 0=0:=by simp [ql]
    rw [hz,zero_add]
    exact h₂.action g hg j
 intro g hg j
 cases j with
 | inl j=>
  have ht:=(h₁.coeff _ hg j).trans hl
  exact qbb ht (norm_zero.trans_le ((kh _).trans ht))
 | inr j=>
  have ht:=(h₂.coeff _ hg j).trans hl
  exact qbb (norm_zero.trans_le ((kh _).trans ht)) ht
def lhsPart (x:β ⊕ β->RR) (j:β):=x (.inl j)
def rhsPart (x:β ⊕ β->RR) (j:β):=x (.inr j)
lemma both {x:β ⊕ β->RR} (h₁:‖lhsPart x‖<=H) (h₂:‖rhsPart x‖<=H):‖x‖<=H:=by
 have he:x=Sum.elim (lhsPart x) (rhsPart x):=by ext1 j;cases j <;> rfl
 rw [he]
 exact qbb h₁ h₂
lemma qbW (x:β ⊕ β->RR):‖lhsPart x‖<=‖x‖:=
 (ko (kh x)).mpr fun j=>up x (.inl j)
lemma qcp (x:β ⊕ β->RR):‖rhsPart x‖<=‖x‖:=
 (ko (kh x)).mpr fun j=>up x (.inr j)
lemma qaY (b c:β->β->CC) (x:β ⊕ β->RR):
  lhsPart (matrix (blocks b c) x)=matrix b (lhsPart x):=by
 ext1 j
 simp [lhsPart,jQ,jb,wv,blocks]
lemma qaZ (b c:β->β->CC) (x:β ⊕ β->RR):
  rhsPart (matrix (blocks b c) x)=matrix c (rhsPart x):=by
 ext1 j
 simp [rhsPart,jQ,jb,wv,blocks]
omit [Fintype ι] in
lemma jk.join (h₁:jk a G q I b₁) (h₂:jk a G q K b₂):
  jk a G q (I∪K) (fun g=>blocks (b₁ g) (b₂ g)) where
 qmk g hg x:=by
  apply both
  · rw [qaY]
    exact (h₁.qmk _ hg _).trans (ka (qbW _) (by positivity))
  rw [qaZ]
  exact (h₂.qmk _ hg _).trans (ka (qcp _) (by positivity))
 qml g hg x:=by
  apply both
  · apply (h₁.qml _ hg _).trans
    apply ka _ (by positivity)
    rw [<-qaY _ (b₂ g)]
    exact qbW _
  apply (h₂.qml _ hg _).trans
  apply ka _ (by positivity)
  rw [<-qaZ (b₁ g)]
  exact qcp _
 close g hg g' hg' he x:=by
  apply both
  · change ‖lhsPart _-lhsPart _‖<=_
    rw [qaY,qaY]
    exact (h₁.close _ hg _ hg' (fun _ hi=>he _ (ub _ hi)) _).trans
      (ka (qbW _) (by positivity))
  change ‖rhsPart _-rhsPart _‖<=_
  rw [qaZ,qaZ]
  exact (h₂.close _ hg _ hg' (fun _ hi=>he _ (ue _ hi)) _).trans
    (ka (qcp _) (by positivity))
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {q C:RR} {ι:Type*} [Fintype ι]
namespace qm
variable {p:RR}
variable {r:ι->CC} {α:CC} {N:ℕ}
set_option maxHeartbeats 1800000 in
lemma qcF (hN:qmb N q C) (hc:Band q α)
  (hw:exp (-804*qlZ q 25) < ‖α^2 - 1‖):
  exp (-qlZ q 30)<=|‖α‖-1|∨exp (-qlZ q 30)<=|α.im|:=by
 by_contra! hn
 have he:α^2-1=α*(α-conj α)+((‖α‖:CC)-1)*((‖α‖:CC)+1):=by
  have ht:=Complex.mul_conj α
  rw [zL,Complex.ofReal_pow] at ht
  linear_combination ht
 have hm:‖α-conj α‖<=2*exp (-qlZ q 30):=by
  rw [Complex.sub_conj,us,zk,wl,kj,kz,
    abs_mul,uJ (by norm_num:(0:RR) < 2)]
  linarith [hn.2]
 have h₁:‖(‖α‖:CC)-1‖<=exp (-qlZ q 30):=by
  rw [<-Complex.ofReal_one,<-Complex.ofReal_sub,kj,kz]
  exact hn.1.le
 have h₂:‖(‖α‖:CC)+1‖<=exp (qlZ q 1)+1:=by
  apply (uU ..).trans
  rw [kj,norm_norm,norm_one]
  exact kr (hc.relax hN).1 uC
 apply hw.not_ge
 rw [he]
 apply (uU ..).trans
 rw [us,us]
 apply (kr (kP (hc.relax hN).1 hm (kh _) (by positivity))
  (kP h₁ h₂ (kh _) (by positivity))).trans
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 rw [max_eq_left (qh q 1).le,max_def]
 split <;> linarith [hN.step (show (25:RR)+1<=30 by norm_num),
  hN.qj (show (1:RR)<=25 by norm_num),hN.tall (wE 1)]
lemma qdD (hN:qmb N q C) (hc:Band q α⁻¹):
  |(α⁻¹).im|<=|α.im| *exp (qlZ q 1)^2:=by
 rw [Complex.inv_im,zL,abs_div,abs_neg,
  abs_of_nonneg (uV ‖α‖),div_eq_mul_inv,<-inv_pow,<-zb]
 exact ka (ku (kh _) (hc.relax hN).1 _)
  (kM _)
lemma qkl (hN:qmb N q C) (hc:Band q α⁻¹) (hh:|α.im|<=exp (-qlZ q 1000)):
  |(α⁻¹).im|<=exp (-qlZ q 900):=by
 apply (qdD hN hc).trans
 apply (kb hh (uV _)).trans
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hN.step (show (900:RR)+1<=1000 by norm_num),
  hN.qj (show (1:RR)<=900 by norm_num),qh q 900]
lemma qfI (hN:qmb N q C) (hc:Band q α) (hh:exp (-qlZ q 1000)<=|α.im|):
  exp (-qlZ q 1010)<=|(α⁻¹).im|:=by
 have hv:=qdD (α:=α⁻¹) hN (by rwa [inv_inv])
 rw [inv_inv] at hv
 apply kC _ (by positivity:0<exp (qlZ q 1)^2)
 apply kl _ (hh.trans hv)
 ((first|apply pCa|apply pCb|apply pCc);(focus (apply_rules (maxDepth:=60) only [*,pCd,pCe,pCf,pCg,pCh,pCi,pCj,pCk,pCl,pCm];all_goals norm_num));try push_cast)
 linarith [hN.step (show (1000:RR)+1<=1010 by norm_num),
  hN.qj (show (1:RR)<=1000 by norm_num),qh q 1000]
lemma qkn (hN:qmb N q C) {p r:RR} (hp:p<=r):
  exp (-qlZ q r)<=exp (-qlZ q p):=kK.mpr (neg_le_neg (hN.qj hp))
lemma qdv (hN:qmb N q C) (hc:Band q α)
  (hw:exp (-804*qlZ q 25) < ‖α^2 - 1‖)
  (he:|α.im|<=exp (-qlZ q 1000)):exp (-qlZ q 30)<=|‖α‖-1|:=by
 apply (qcF hN hc hw).resolve_right
 exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
  linarith [hN.step (show (30:RR)+1<=1000 by norm_num),qh q 30])))
lemma qhd (hN:qmb N q C) (hc:Band q α)
  (hw:exp (-804*qlZ q 25) < ‖α^2 - 1‖)
  (he:|‖α‖-1|<=exp (-qlZ q 1000)):exp (-qlZ q 30)<=|α.im|:=by
 apply (qcF hN hc hw).resolve_left
 exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
  linarith [hN.step (show (30:RR)+1<=1000 by norm_num),qh q 30])))
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {I J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {j:β} {B:γ->qb->β->β->CC} {p L:RR}
variable {l k:ι}
variable {x y:ι->CC} {H:RR}
variable {l' k':ι} {K:FF ι} {b₁ b₂:qb->β->β->CC}
def Ready (a:ι->qc P) (S:FF CC) (G:qb->Prop)
  (q p:RR) (J I:FF ι) (B:qb->β->β->CC):Prop:=
 (∃ w,Layer a S G J I (exp (qlZ q p)) w B)∧jk a G q I B
lemma qcm (hN:qmb #P q C) (hs:State a univ q S G v)
  (hl:jF a G l l') (hk:jF a G k k') (hg:G g)
  (hinv:(a k).slope g=((a l).slope g)⁻¹)
  (hp:16<=p) (hp':p+2<=H)
  (hd:exp (-qlZ q p)<=|‖(a l).slope g‖-1|):
  Split a S J {l,l'} {k,k'} (exp (qlZ q H)):=by
 apply qkr hs hN hg hp hp' (l:=l) (l':=l') (k:=k) (k':=k') rfl rfl
 intro i hi j hj
 apply kl _ (zs ..)
 have he:=hd.trans (qdC (hs.family.band _ hg l).ne)
 simp only [ww,uE] at hi hj
 rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
 ·rwa [hinv]
 ·rwa [hk _ hg,uZ,hinv]
 ·rwa [hl _ hg,uZ,hinv]
 rwa [hl _ hg,hk _ hg,uZ,uZ,hinv]
lemma Ready.join (h₁:Ready a S G q L J I b₁) (h₂:Ready a S G q L J K b₂)
  (hN:qmb #P q C) (hd:Disjoint I K)
  (he:Split a S J I K (exp (qlZ q L))) (hp:L+1<=p):
  Ready a S G q p J (I∪K) (fun g=>blocks (b₁ g) (b₂ g)):=by
 obtain ⟨⟨_,hw⟩,hb⟩:=h₁
 obtain ⟨⟨_,hw'⟩,hb'⟩:=h₂
 refine ⟨qht hw hw' hd he (kn _) ?_ ?_,hb.join hb'⟩
 ·rw [<-kL,kK]
  linarith [hN.step hp,qh q L]
 exact kK.mpr (hN.qj (by linarith))
def qae (a:ι->qc P) (G:qb->Prop) (l k:ι):=
 ∀ g,G g->(a k).slope g=((a l).slope g)⁻¹
def vx (a:ι->qc P) (q:RR) (g:qb):=
 ∀ l,exp (-804*qlZ q 25) < ‖(a l).slope g^2 - 1‖
def vv (a:ι->qc P) (l:ι):=
 (∀ x y,conj ((a l).val x-(a l).val y)=(a l).val x-(a l).val y)∧
 ∀ g,((a l).slope g).im=0
omit [Fintype ι] in
lemma vv.pair (h:vv a l):jF a G l l:=
 fun g _=>(Complex.conj_eq_iff_im.mpr (h.2 g)).symm
lemma qjs (hN:qmb #P q C) (hs:State a univ q S G v)
  (hj:qT a J) (hl:l ∉ J) (hk:k ∉ J)
  (hr:vv a l) (hr':vv a k)
  (hinv:qae a G l k) (hne:l≠k)
  (hg:G g) (hw:vx a q g):
  Ready a S G q 240 J {l,k} (fun g=>
    blocks (line ((a l).slope g)) (line ((a k).slope g))):=by
 obtain ⟨f,hf,hf'⟩:=qG.qet hs.faithful hj hl hr.1
 obtain ⟨b,hb,hb'⟩:=qG.qet hs.faithful hj hk hr'.1
 have h₁:=qdN (p:=170) hN hs hf hf' (fun g _=>hr.2 g) (by norm_num)
 have h₂:=qdN (p:=170) hN hs hb hb' (fun g _=>hr'.2 g) (by norm_num)
 have hd:=qdv hN (hs.family.band _ hg l) (hw l) (by rw [hr.2,abs_zero];positivity)
 have he:=qcm (J:=J) (H:=170) hN hs hr.pair hr'.pair hg (hinv g hg)
  (by norm_num) (by norm_num) hd
 simp only [insert_eq_of_mem (wB _)] at he
 rw [show ({l,k}:FF ι)={l}∪{k} by simp]
 exact Ready.join h₁ h₂ hN (by simp [hne]) he (by norm_num)
structure jW (a:ι->qc P) (G:qb->Prop) (J:FF ι)
  (l k:ι):Prop where
 left:l ∉ J
 right:k ∉ J
 ne:l≠k
 pair:Pair a l k
 eigen:jF a G l k
lemma jW.twins (h:jW a G J l k)
  (hs:State a univ q S G v) (hj:qT a J):
  ∃ f b,Twins a S J l k f b:=qm.twins hs.faithful hj h.left h.right h.ne h.pair
lemma qgc (hN:qmb #P q C) (hs:State a univ q S G v)
  (hj:qT a J) (hl:jW a G J l l') (hg:G g) (hw:vx a q g)
  (hc:∀ g,G g->|‖(a l).slope g‖-1|<=exp (-qlZ q 1000)):
  Ready a S G q 240 J {l,l'} (fun g=>plane ((a l).slope g)):=by
 obtain ⟨f,b,hf⟩:=hl.twins hs hj
 have hd:=qhd hN (hs.family.band _ hg l) (hw l) (hc g hg)
 exact qcg hN hs hf hl.eigen hg hd (by norm_num) (by norm_num)
end qm
end qa.Scale
namespace qa.Scale
open qb
variable {P S:FF CC} {G:qb->Prop} {q C v:RR} {ι κ:Type*} [Fintype ι] [Fintype κ] {a:ι->qc P} {J:FF ι} {f b:ι->CC} {g:qb} {w:κ->ι->CC} {u c:κ->CC}
namespace qm
variable {γ β:Type*} [Fintype γ] [Fintype β] {i:γ} {B:γ->qb->β->β->CC} {p D L:RR}
variable {d:ι->CC} {l k:ι}
variable {x y:ι->CC} {H:RR}
variable {l' k':ι} {g₁:qb}
def qbp (q:RR) (c d:CC) (B:Bool ⊕ Bool->Bool ⊕ Bool->CC):=
 ∃ b b',Near q c b∧Near q d b'∧B=blocks b b'
omit [Fintype ι] in
lemma qdr (hs:qp P q a S G)
  (hl:jF a G l l') (hk:jF a G k k')
  (hi:qae a G l k) (hg:G g)
  (ht:0 < |‖(a l).slope g‖-1|):Disjoint ({l,l'}:FF ι) {k,k'}:=by
 have hne:‖(a l).slope g‖≠‖(a k).slope g‖:=by
  rw [hi g hg]
  exact sub_ne_zero.mp (abs_pos.mp (ht.trans_le (qdC (hs.band _ hg _).ne)))
 apply disjoint_left.mpr
 intro i hi hj
 apply hne
 apply Eq.trans (b:=‖(a i).slope g‖)
 ·simp only [ww,uE] at hi
  rcases hi with rfl|rfl
  ·rfl
  rw [hl g hg,uZ]
 simp only [ww,uE] at hj
 rcases hj with rfl|rfl
 ·rfl
 rw [hk g hg,uZ]
set_option maxHeartbeats 1800000 in
lemma qio (hN:qmb #P q C) (hs:State a univ q S G v)
  (hj:qT a J) (hl:jW a G J l l') (hk:jW a G J k k')
  (hi:qae a G l k) (hg:G g) (hw:vx a q g)
  (hc:∀ g,G g->|((a l).slope g).im|<=exp (-qlZ q 1000)):
  ∃ B,Ready a S G q 240 J ({l,l'}∪{k,k'}) B∧
    ∀ g,G g->qbp q ((a l).slope g) ((a k).slope g) (B g):=by
 obtain ⟨f,b,hf⟩:=hl.twins hs hj
 obtain ⟨x,y,hx⟩:=hk.twins hs hj
 have hd:=qdv hN (hs.family.band _ hg l) (hw l) (hc g hg)
 have he:=qcm (J:=J) (H:=170) hN hs hl.eigen hk.eigen hg (hi g hg)
  (by norm_num) (by norm_num) hd
 have hh:=qdr hs.family hl.eigen hk.eigen hi hg ((kn _).trans_le hd)
 obtain ⟨w,B,hb,hb',h₁⟩:=qeM (p:=170) hN hs hf hl.eigen hj
  (fun g hg=>(hc g hg).trans (qkn hN (by norm_num))) (by norm_num)
 have ht (g) (hg:G g):|((a k).slope g).im|<=exp (-qlZ q 900):=by
  rw [hi g hg]
  exact qkl hN (by rw [<-hi g hg];exact hs.family.band _ hg _) (hc g hg)
 obtain ⟨u,D,hD,hD',h₂⟩:=qeM (p:=170) hN hs hx hk.eigen hj ht (by norm_num)
 exact ⟨_,Ready.join ⟨⟨w,hb⟩,hb'⟩ ⟨⟨u,hD⟩,hD'⟩ hN hh he (by norm_num),
  fun g hg=>⟨_,_,h₁ g hg,h₂ g hg,rfl⟩⟩
lemma qjU (hN:qmb #P q C) (hs:State a univ q S G v)
  (hj:qT a J) (hl:jW a G J l l') (hk:jW a G J k k')
  (hi:qae a G l k) (hg:G g) (hg':G g₁)
  (hc:exp (-qlZ q 1000)<=|‖(a l).slope g‖ - 1|)
  (hc':exp (-qlZ q 1000)<=|((a l).slope g₁).im|):
  Ready a S G q 2090 J ({l,l'}∪{k,k'})
    (fun g=>blocks (plane ((a l).slope g)) (plane ((a k).slope g))):=by
 obtain ⟨f,b,hf⟩:=hl.twins hs hj
 obtain ⟨x,y,hx⟩:=hk.twins hs hj
 have hb:=qfI hN (hs.family.band _ hg' l) hc'
 rw [<-hi g₁ hg'] at hb
 have he:=qcm (J:=J) (H:=2000) hN hs hl.eigen hk.eigen hg (hi g hg)
  (by norm_num) (by norm_num) hc
 have hh:=qdr hs.family hl.eigen hk.eigen hi hg ((kn _).trans_le hc)
 have h₁:=qcg (L:=2000) hN hs hf hl.eigen hg' hc' (by norm_num) (by norm_num)
 have h₂:=qcg (L:=2000) hN hs hx hk.eigen hg' hb (by norm_num) (by norm_num)
 exact Ready.join h₁ h₂ hN hh he (by norm_num)
end qm
end qa.Scale
namespace qa.Scale
open qb qm
namespace qX
variable {P S:FF CC} {K:Subfield CC} {q δ:RR} {hK:qU K} {U A:FF (K→+*CC)} {j:Fin 4} {f:Lift P K} {a:A->qc P} {G:qb->Prop} {g:qb}
variable (h:jE P q δ hK U A j f a S G)
namespace jE
def one (i:U):A:=⟨i,h.included _ i.property (self hK i.val)⟩
def two (i:U):A:=⟨post i.val,h.included _ i.property (by simp [orbit])⟩
def three (i:U):A:=⟨pre hK i.val,h.included _ i.property (by simp [orbit])⟩
def four (i:U):A:=⟨post (pre hK i.val),h.included _ i.property (by simp [orbit])⟩
def first (i:U):FF A:={h.one i,h.two i}
def second (i:U):FF A:={h.three i,h.four i}
def indices (i:U):FF A:=
 if j=1 then h.first i else h.first i∪h.second i
lemma qeX (i:U) (l:A) (hl:l∈h.first i∪h.second i):
  l.val∈orbit hK i.val:=by
 simp only [first,second,mem_union,ww,uE] at hl
 rcases hl with (rfl|rfl)|rfl|rfl <;> simp [one,two,three,four,orbit]
lemma within (i:U):h.indices i⊆h.first i∪h.second i:=by
 unfold indices
 split
 ·exact wh
 exact Subset.rfl
lemma apart (i i':U) (hn:i≠i'):
  Disjoint (h.first i∪h.second i) (h.first i'∪h.second i'):=
 disjoint_left.mpr fun _ hl hl'=>
  disjoint_left.mp (h.separate i.property i'.property (fun e=>hn (Subtype.ext e)))
    (h.qeX i _ hl) (h.qeX i' _ hl')
lemma disjoint (i i':U) (hn:i≠i'):
  Disjoint (h.indices i) (h.indices i'):=(h.apart i i' hn).mono (h.within i) (h.within i')
lemma outside (t:U->ℕ) (i:U) {l:A} (hl:l∈h.first i∪h.second i):
  l ∉ past t h.indices (t i):=by
 intro e
 obtain ⟨i',hi',hh⟩:=jP.mp e
 exact disjoint_left.mp (h.apart i i' (by rintro rfl;exact lt_irrefl _ hi')) hl (h.within _ hh)
include h in
lemma formula (i:A):∃ r:RR,0<r∧∀ x y,
  (a i).val x-(a i).val y=i.val (f.val x-f.val y)/r:=by
 obtain ⟨r,hr,c,hc⟩:=h.affine i
 refine ⟨r,hr,fun x y=> ?_⟩
 rw [hc,hc,<-sub_div,uy,uK]
include h in
lemma pairing {l k:A} (he:k.val=post l.val):Pair a l k:=by
 obtain ⟨r,hr,hr'⟩:=h.formula l
 obtain ⟨s,hs,hs'⟩:=h.formula k
 have hr0:=Complex.ofReal_ne_zero.mpr hr.ne'
 have hs0:=Complex.ofReal_ne_zero.mpr hs.ne'
 refine ⟨s/r,div_ne_zero hs0 hr0,?_⟩
 intro x y
 rw [hr',hs',he,map_div₀,zy]
 change conj (l.val _)/(r:CC)=(s:CC)/r*(conj (l.val _)/s)
 field_simp
include h in
lemma qeu {l:A} (he:post l.val=l.val):vv a l:=by
 obtain ⟨r,hr,hr'⟩:=h.formula l
 refine ⟨fun x y=> ?_,fun g=>by rw [h.sim.mul];exact qjr he _⟩
 rw [hr',map_div₀,zy]
 change post l.val _/_=_
 rw [he]
include h in
lemma eigen {l k:A} (he:k.val=post l.val):jF a G l k:=by
 intro g _
 rw [h.sim.mul,h.sim.mul,he,qiS]
lemma qbf (i:U):qae a G (h.one i) (h.three i):=by
 intro g hg
 rw [h.sim.mul,h.sim.mul]
 exact qiV hK i.val (h.sim.state.family.mid g hg).1
lemma reflects (t:U->ℕ) (m:ℕ):qT a (past t h.indices m):=by
 apply qjw
 intro l hl
 obtain ⟨i,hi,hl⟩:=jP.mp hl
 have h₁ (l) (hm:l∈h.first i):l∈past t h.indices m:=by
  apply jP.mpr
  refine ⟨i,hi,?_⟩
  unfold indices;split
  ·exact hm
  exact ub _ hm
 have hm:l∈h.first i∨(l∈h.second i∧j≠1):=by
  unfold indices at hl
  split at hl <;> grind
 rcases hm with hl|⟨hl,hj⟩
 ·simp only [first,ww,uE] at hl
  rcases hl with rfl|rfl
  ·exact ⟨h.two i,h₁ _ (by simp [first]),h.pairing rfl⟩
  exact ⟨h.one i,h₁ _ (by simp [first]),(h.pairing rfl).symm⟩
 have h₂ (l) (hm:l∈h.second i):l∈past t h.indices m:=
  jP.mpr ⟨i,hi,by rw [indices,if_neg hj];exact ue _ hm⟩
 simp only [second,ww,uE] at hl
 rcases hl with rfl|rfl
 ·exact ⟨h.four i,h₂ _ (by simp [second]),h.pairing rfl⟩
 exact ⟨h.three i,h₂ _ (by simp [second]),(h.pairing rfl).symm⟩
end jE
end qX
namespace qX
variable {P S:FF CC} {K:Subfield CC} {q C δ:RR} {hK:qU K} {U A:FF (K→+*CC)} {j:Fin 4} {f:Lift P K} {a:A->qc P} {G:qb->Prop} {g:qb}
variable (h:jE P q δ hK U A j f a S G)
namespace jE
lemma qce (t:U->ℕ) (i:U) (hn:post i.val≠i.val):
  jW a G (past t h.indices (t i)) (h.one i) (h.two i)∧
  jW a G (past t h.indices (t i)) (h.three i) (h.four i):=by
 have hn':post (pre hK i.val)≠pre hK i.val:=by
  intro e
  apply hn
  simpa only [qcj,qen] using congrArg (pre hK) e
 exact ⟨⟨h.outside t i (by simp [first]),h.outside t i (by simp [first]),
    fun e=>hn (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩,
  ⟨h.outside t i (by simp [second]),h.outside t i (by simp [second]),
    fun e=>hn' (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩⟩
lemma qcb (i:U):(a (h.one i)).slope=qK i.val:=h.sim.mul _
lemma qjt (hN:qmb #P q C) (t:U->ℕ) (i:U) (hg:G g)
  (hw:vx a q g) (hj:j=0):
  ((∀ g,((a (h.one i)).slope g).im=0)∧
  Ready a S G q 240 (past t h.indices (t i)) (h.indices i)
    (fun g=>blocks (line ((a (h.one i)).slope g)) (line ((a (h.three i)).slope g)))):=by
 have he:=h.same _ i.property
 simp [Kind,hj] at he
 have hr:vv a (h.one i):=h.qeu he
 have hr':vv a (h.three i):=
  h.qeu (show post (pre hK i.val)=pre hK i.val by rw [<-qcj,he])
 have he₁:h.two i=h.one i:=Subtype.ext he
 have he₂:h.four i=h.three i:=Subtype.ext (congrArg (pre hK) he)
 have hi:h.indices i={h.one i,h.three i}:=by
  rw [indices,if_neg (by simp [hj]),first,second,he₁,he₂]
  simp
 rw [hi]
 refine ⟨hr.2,?_⟩
 convert qjs hN h.sim.state (h.reflects t (t i))
  (h.outside t i (by simp [first])) (h.outside t i (by simp [second]))
  hr hr' (h.qbf i) (fun e=>h.free _ (congrArg Subtype.val e.symm)) hg hw using 1
 ext;simp
variable (s:jE P q (exp (-qlZ q 1000)) hK U A j f a S G)
lemma qgd (hN:qmb #P q C) (t:U->ℕ) (i:U) (hg:G g)
  (hw:vx a q g) (hj:j=1):
  (∀ g,G g->|‖(a (s.one i)).slope g‖-1|<=exp (-qlZ q 1000))∧
  Ready a S G q 240 (past t s.indices (t i)) (s.indices i)
    (fun g=>plane ((a (s.one i)).slope g)):=by
 have he:=s.same _ i.property
 simp [Kind,hj] at he
 rw [<-s.qcb] at he
 rw [show s.indices i=s.first i by rw [indices,if_pos hj]]
 refine ⟨he.2,?_⟩
 convert qgc hN s.sim.state (s.reflects t (t i)) (s.qce t i he.1).1 hg hw he.2 using 1
 ext;simp [first]
lemma qiq (hN:qmb #P q C) (t:U->ℕ) (i:U) (hg:G g)
  (hw:vx a q g) (hj:j=2):
  ∃ B,Ready a S G q 240 (past t s.indices (t i)) (s.indices i) B∧
    ∀ g,G g->|((a (s.one i)).slope g).im|<=exp (-qlZ q 1000)∧
      qbp q ((a (s.one i)).slope g) ((a (s.three i)).slope g) (B g):=by
 have he:=s.same _ i.property
 simp [Kind,hj] at he
 rw [<-s.qcb] at he
 obtain ⟨hl,hk⟩:=s.qce t i he.1
 obtain ⟨B,hb,hb'⟩:=qio hN s.sim.state (s.reflects t (t i)) hl hk
  (s.qbf i) hg hw he.2.2
 have hi:s.indices i=s.first i∪s.second i:=by rw [indices,if_neg (by simp [hj])]
 rw [hi,first,second]
 refine ⟨B,?_,fun g hg=>⟨he.2.2 _ hg,hb' _ hg⟩⟩
 convert hb using 1
 ext;simp
lemma qjV (hN:qmb #P q C) (t:U->ℕ) (i:U)
  (hj:j=3):
  Ready a S G q 2090 (past t s.indices (t i)) (s.indices i)
    (fun g=>blocks (plane ((a (s.one i)).slope g)) (plane ((a (s.three i)).slope g))):=by
 have he:=s.same _ i.property
 simp [Kind,hj] at he
 rw [<-s.qcb] at he
 obtain ⟨hl,hk⟩:=s.qce t i he.1
 obtain ⟨g,hg,hg'⟩:=he.2.1
 obtain ⟨w,hw,hw'⟩:=he.2.2
 have hi:s.indices i=s.first i∪s.second i:=by rw [indices,if_neg (by simp [hj])]
 rw [hi]
 convert qjU hN s.sim.state (s.reflects t (t i)) hl hk (s.qbf i)
  hg hw hg'.le hw'.le using 1
 ext;simp [first,second]
end jE
end qX
namespace qX
variable {P S:FF CC} {K:Subfield CC} {q C:RR} {hK:qU K} {U A:FF (K→+*CC)} {j:Fin 4} {f:Lift P K} {a:A->qc P} {G:qb->Prop} {g:qb}
variable {γ β:Type} {t:γ->ℕ} {p:RR} {c d:γ->qb->CC} {B:γ->qb->β->β->CC}
inductive Shape (q:RR) (G:qb->Prop) (c d:γ->qb->CC):
  {β:Type}->RR->(γ->qb->β->β->CC)->Prop where
 | real (hr:∀ i g,(c i g).im=0):
    Shape q G c d 250 (fun i g=>blocks (line (c i g)) (line (d i g)))
 | compact (hc:∀ i g,G g->|‖c i g‖-1|<=exp (-qlZ q 1000)):
    Shape q G c d 250 (fun i g=>plane (c i g))
 | near {B:γ->qb->Bool ⊕ Bool->Bool ⊕ Bool->CC}
    (hn:∀ i g,G g->|(c i g).im|<=exp (-qlZ q 1000)∧
      qbp q (c i g) (d i g) (B i g)):
    Shape q G c d 250 B
 | separated:Shape q G c d 2100 (fun i g=>blocks (plane (c i g)) (plane (d i g)))
lemma Shape.bounds (h:Shape q G c d p B):250<=p∧p<=2100:=by
 cases h <;> norm_num
lemma Shape.axes (h:Shape q G c d p B):Nonempty β:=by
 cases h <;> infer_instance
namespace jE
variable (h:jE P q (exp (-qlZ q 1000)) hK U A j f a S G)
def slope (i:U):=(a (h.one i)).slope
def other (i:U):=(a (h.three i)).slope
lemma witness (hr:qr P q C) (hs:jX P q A a S G):
  ∃ g,G g∧vx a q g:=by
 obtain ⟨R,hR,hg,hb⟩:=hs.rich hr
 exact hs.state.family.gaps hr.toLarge hs.size
  (hr.vU (by norm_num) (by norm_num)) hR hg hb
set_option maxHeartbeats 1800000 in
lemma ready (hr:qr P q C) (t:U->ℕ):
  ∃ (β:Type) (_:Fintype β) (p:RR) (B:U->qb->β->β->CC),
    Shape q G h.slope h.other p B∧
    ∀ i,Ready a S G q (p-10) (past t h.indices (t i)) (h.indices i) (B i):=by
 obtain ⟨g,hg,hw⟩:=witness hr h.sim
 rcases show j=0∨j=1∨j=2∨j=3 by omega with hj|hj|hj|hj
 ·have hv (i):=h.qjt hr.toLarge t i hg hw hj
  refine ⟨Unit ⊕ Unit,inferInstance,250,_,Shape.real (fun i=>(hv i).1),?_⟩
  rw [show (250:RR)-10=240 by norm_num]
  exact fun i=>(hv i).2
 ·have hv (i):=h.qgd hr.toLarge t i hg hw hj
  refine ⟨Bool,inferInstance,250,_,Shape.compact (fun i=>(hv i).1),?_⟩
  rw [show (250:RR)-10=240 by norm_num]
  exact fun i=>(hv i).2
 ·choose B hm hd using fun i=>h.qiq hr.toLarge t i hg hw hj
  refine ⟨Bool ⊕ Bool,inferInstance,250,B,Shape.near hd,?_⟩
  rw [show (250:RR)-10=240 by norm_num]
  exact hm
 refine ⟨Bool ⊕ Bool,inferInstance,2100,_,Shape.separated,?_⟩
 rw [show (2100:RR)-10=2090 by norm_num]
 exact fun i=>h.qjV hr.toLarge t i hj
end jE
end qX
namespace qX
variable {q:RR} {G:qb->Prop} {g:qb}
variable {γ β:Type} {p:RR} {c d:γ->qb->CC} {B:γ->qb->β->β->CC}
lemma Shape.mono (h:Shape q G c d p B) {H:qb->Prop}
  (hs:∀ g,H g->G g):Shape q H c d p B:=by
 cases h with
 | real hr=>exact .real hr
 | compact hc=>exact .compact fun i g hg=>hc i g (hs _ hg)
 | near hn=>exact .near fun i g hg=>hn i g (hs _ hg)
 | separated=>exact .separated
end qX
open qX
structure qfq (P:FF CC) (q:RR) where
 γ:Type
 β:Type
 [finγ:Fintype γ]
 [finβ:Fintype β]
 number:kd γ=qX.count #P
 size:Size q (γ×β)
 order:γ->ℕ
 inj:Function.Injective order
 lt:∀ i,order i<kd γ
 p:RR
 T:RR
 qex:T=qlZ q (p+200)
 E:FF CC
 sub:E⊆P
 many:3*#P<=4*#E
 loss:((P\E).card:RR)<=2*exp (-q)*#P
 A:FF qb
 mid:∀ g∈A,qs P (qmh q) g
 supply:∃ v,qk E (fun g=>g∈A) (expense q P) v∧Limit P q v
 z:CC->γ×β->RR
 M:qb->Module.End RR (γ×β->RR)
 acts:∀ g∈A,Axes.Acts E z z g (M g).toAddMonoidHom (qO q)
 diameter:∀ x∈E,∀ y∈E,‖z x-z y‖<=exp (T/qlZ q 100)
 qav:∀ t:γ×β->ℤ,((E.filter fun x=>stamps z T x=t).card:RR)<=
  exp (2*(T/qlZ q 60)-kd (γ×β)*T)*#P
 c:γ->qb->CC
 d:γ->qb->CC
 B:γ->qb->β->β->CC
 band:∀ i g,g∈A->Band q (c i g)∧Band q (d i g)
 inv:∀ i g,g∈A->d i g=(c i g)⁻¹
 shape:Shape q (fun g=>g∈A) c d p B
 stair:Stair order (fun g=>g∈A) B M (exp (-qlZ q 140))
lemma Chart.qft {ι κ:Type*} [Fintype ι] [Fintype κ]
  {a:ι->qc P} {I:FF ι} {T:RR} {E:FF CC}
  {z:CC->κ->RR} {M:qb->Module.End RR (κ->RR)}
  {e:ι->(κ->RR)→ₗ[RR] CC} (h:Chart a I z M e G q T S)
  (hs:E⊆P) (hg:G g):
  Axes.Acts E z z g (M g).toAddMonoidHom (qO q):=by
 refine ⟨(qam _).le,h.qmk _ hg,h.qml _ hg,?_⟩
 intro x hx y hy
 change z x.2-z y.2=M g (z x.1-z y.1)
 apply h.injective
 intro i hi
 have hu:qi (E×ˢ E) g⊆qi (P×ˢ P) g:=
  ua _ (uo hs hs)
 rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]
lemma qjq {E:FF CC} (h:qmb #P q C) (he:E⊆S) (hs:S⊆P)
  (h₁:((P\S).card:RR)<=exp (-q)*#P)
  (h₂:((S\E).card:RR)<=exp (-10*q)*#P):
  ((P\E).card:RR)<=2*exp (-q)*#P:=by
 have hn:(P\E).card=(P\S).card+(S\E).card:=by
  have:=uX he
  have:=uX hs
  have:=uX (he.trans hs)
  omega
 rw [hn,um]
 linarith [kb (kK.mpr (show -10*q<=-q by linarith [h.size]))
  (ke (α:=RR) #P)]
set_option maxHeartbeats 1800000 in
lemma qr.qjp (hr:qr P q C) (hd:¬qaD P (100*W #P^2)):
  Nonempty (qfq P q):=by
 obtain ⟨U,A,j,f,a,S,G,h⟩:=qX.choose hr hd (exp (-qlZ q 1000))
 let t (i:U):=(Fintype.equivFin U i).val
 have ht:Function.Injective t:=Fin.val_injective.comp (Fintype.equivFin U).injective
 have ht' (i):t i<kd U:=(Fintype.equivFin U i).isLt
 have hc:kd U=qX.count #P:=(uS U).trans h.number
 have:Nonempty U:=Fintype.card_pos_iff.mp (by rw [hc];exact (qdb hr.toLarge).1)
 obtain ⟨β,ft,p,B,hb,hw⟩:=h.ready hr t
 have:Nonempty β:=hb.axes
 choose w hw' using fun i=>(hw i).1
 obtain ⟨z,M,e,hc',hm⟩:=qia hr.toLarge h.sim.size h.sim.state
  hb.bounds.1 hb.bounds.2 ht ht' h.disjoint hw' (fun i=>(hw i).2)
 obtain ⟨E,F,hh,_,he⟩:=h.sim.terminal hr hc'
 have hs:=h.sim.state.family.sub
 have hp:=hh.sub.trans hs
 exact ⟨⟨U,β,hc,hc'.size,t,ht,ht',p,_,rfl,E,hp,hh.many,
  qjq hr.toLarge hh.sub hs h.sim.loss hh.loss,F,
  fun g hg=>h.sim.state.family.mid _ (hh.good _ hg),⟨_,hh.supply,hh.limit⟩,
  z,M,fun g hg=>hc'.qft hp (hh.good _ hg),
  fun x hx y hy=>hc'.bound x (hh.sub hx) y (hh.sub hy),he,
  h.slope,h.other,B,fun i g hg=>⟨h.sim.state.family.band _ (hh.good _ hg) _,
    h.sim.state.family.band _ (hh.good _ hg) _⟩,fun i g hg=>h.qbf i g (hh.good _ hg),
  hb.mono hh.good,⟨fun g hg=>hm.close _ (hh.good _ hg),
    fun g hg=>hm.qml _ (hh.good _ hg)⟩⟩⟩
end qa.Scale
end
end
end
end Build89
open Build89
open Filter Finset Real Build89.qa Build89.qa.Scale Build89.qa.Scale.qm
open Build89.qa.Scale.qX Build89.qa.qb
open scoped Classical ComplexConjugate
section
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
 intro C hC hs
 have hS:qg C:=by
  intro P E hE G t N ht hn hp he hu hg
  let f (g:qb):=(g.u,g.v)
  have inj:Function.Injective f:=by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    exact congrArg₂ qb.mk (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [<-Finset.card_image_of_injective G inj]
  apply hs P E hE _ t N ht hn hp he
  · intro g hg'
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hg'
    exact hu a ha
  · intro g hg'
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hg'
    exact hg a ha
 filter_upwards [Scale.qgI C (by linarith)] with n hn
 dsimp only
 rintro P rfl hp
 let q:=W #P/100
 have H:qr P q C:=⟨hn,hp,hS⟩
 by_cases hf:qaD P (100*W #P^2)
 ·left
  obtain ⟨F,hh,⟨a⟩⟩:=hf
  exact ⟨F.K,F.nf,F.stable,hh,a.u,a.v,a.hu,a.image⟩
 right
 obtain ⟨D⟩:=H.qjp hf
 obtain ⟨v,hsupply,hv⟩:=D.supply
 obtain ⟨R,hR,hA,hbig⟩:=hsupply.rich H hv D.sub (by have:=D.many;omega)
 cases D with | @mk γ β fg ft hn hz o ho hlt p T hT E he hmany hloss A hm hsupply z M ha hd hpop c d B hc hi shape st =>
 subst T
 letI:Fintype γ:=fg
 letI:Fintype β:=ft
 let pack (g:qb):CC ×CC:=(g.u,g.v)
 let unpack (g:CC ×CC):qb:=⟨g.1,g.2⟩
 have mem (g) (hg:g∈A.image pack):unpack g∈A:=by
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hg
  exact ha
 refine ⟨E,he,A.image pack,?_,?_,γ,fg,o,(fun i g=>c i (unpack g)),ho,hn,?_,?_⟩
 ·exact fun g hg=>hm _ (mem g hg)
 ·refine ⟨R,?_,hbig,?_⟩
  · intro a ha
    obtain ⟨h₁,h₂,h₃⟩:=qn.mp (hR ha)
    exact mem_product.mpr ⟨h₁,h₂⟩
  · intro a ha
    exact mem_image_of_mem pack (hA a ha)
 ·exact fun i g hg=>(hc i (unpack g) (mem g hg)).1
 have grid (Q:γ->(CC ×CC)->(β->RR)->β->RR)
    (eqQ:∀ i g,g∈A.image pack->∀ x,
      matrix (B i (unpack g)) x=Q i g x):
    (Fintype.card (γ×β):RR)<=qlZ q 1∧
    ∃ (z':CC->γ×β->RR) (M':(CC ×CC)->Module.End RR (γ×β->RR)),
    (∀ x∈E,∀ y∈E,‖z' x-z' y‖<=exp (qlZ q (p+200)/qlZ q 100))∧
    (∀ t:γ×β->ℤ,
      ((E.filter fun x=>(fun i=> ⌊exp (qlZ q (p+200))*z' x i⌋)=t).card:RR)<=
        exp (2*(qlZ q (p+200)/qlZ q 60)-Fintype.card (γ×β)*qlZ q (p+200))*#P)∧
    ∀ g∈A.image pack,
    (∀ x∈E,∀ y∈E,g.1*x+g.2∈E->g.1*y+g.2∈E->
      z' (g.1*x+g.2)-z' (g.1*y+g.2)=M' g (z' x-z' y))∧
    ∀ i x,‖part (M' g x) i-Q i g (part x i)‖<=exp (-qlZ q 140)*‖x‖∧
      ((∀ j,o j<o i->part x j=0)->part (M' g x) i-Q i g (part x i)=0):=by
  refine ⟨by simpa only [qlZ,uG] using hz.le,z,(fun g=>M (unpack g)),hd,hpop,?_⟩
  intro g hg
  refine ⟨?_,?_⟩
  · intro x hx y hy hx' hy'
    exact (ha _ (mem g hg)).diff (x,g.1*x+g.2)
      (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx'⟩,rfl⟩)
      (y,g.1*y+g.2) (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hy'⟩,rfl⟩)
  · intro i x
    rw [<-eqQ i g hg (part x i)]
    exact ⟨st.close _ (mem g hg) i x,fun hx=>sub_eq_zero.mpr (st.qml _ (mem g hg) i x hx)⟩
 cases shape with
 | real hr=>
  cases Subsingleton.elim ft (instFintypeSum Unit Unit)
  let Q (i:γ) (g:CC ×CC) (x:Unit ⊕ Unit->RR):Unit ⊕ Unit->RR:=
    Sum.elim (fun _=>(c i (unpack g)).re*x (.inl ()))
      (fun _=>((c i (unpack g))⁻¹).re*x (.inr ()))
  have eqQ (i) (g) (hg:g∈A.image pack) (x:Unit ⊕ Unit->RR):
      matrix (blocks (line (c i (unpack g))) (line (d i (unpack g)))) x=Q i g x:=by
    rw [hi i (unpack g) (mem g hg)]
    ext j
    rcases j with ⟨⟩ | ⟨⟩ <;>
      simp [Q,jQ,jb,blocks,line,wv,Complex.mul_re]
  refine Or.inl ⟨fun i g=>hr i (unpack g),?_⟩
  have hg:=grid Q eqQ
  rw [show (250:RR)+200=450 by norm_num] at hg
  rcases hg with ⟨h0,z',M',h1,h2,h3⟩
  exact ⟨by convert h0 <;> rfl,z',M',fun x hx y hy=>by convert h1 x hx y hy <;> rfl,fun t=>by convert h2 t <;> rfl,fun g hg=>⟨(h3 g hg).1,fun i x=>by convert (h3 g hg).2 i x <;> rfl⟩⟩
 | compact hh=>
  cases Subsingleton.elim ft Bool.fintype
  let Q (i:γ) (g:CC ×CC) (x:Bool->RR) (j:Bool):=
    if j then (c i (unpack g)).re*x true-(c i (unpack g)).im*x false
    else (c i (unpack g)).im*x true+(c i (unpack g)).re*x false
  have eqQ (i) (g) (hg:g∈A.image pack) (x:Bool->RR):
      matrix (plane (c i (unpack g))) x=Q i g x:=by
    ext j
    cases j <;> simp [Q,jQ,jb,plane,two,Complex.mul_re] <;> ring
  refine Or.inr (Or.inl ⟨fun i g hg=>hh i (unpack g) (mem g hg),?_⟩)
  have hg:=grid Q eqQ
  rw [show (250:RR)+200=450 by norm_num] at hg
  rcases hg with ⟨h0,z',M',h1,h2,h3⟩
  exact ⟨by convert h0 <;> rfl,z',M',fun x hx y hy=>by convert h1 x hx y hy <;> rfl,fun t=>by convert h2 t <;> rfl,fun g hg=>⟨(h3 g hg).1,fun i x=>by convert (h3 g hg).2 i x <;> rfl⟩⟩
 | separated=>
  cases Subsingleton.elim ft (instFintypeSum Bool Bool)
  let f (a:CC) (x:Bool->RR) (j:Bool):=
    if j then a.re*x true-a.im*x false else a.im*x true+a.re*x false
  let Q (i:γ) (g:CC ×CC) (x:Bool ⊕ Bool->RR):Bool ⊕ Bool->RR:=
    Sum.elim (f (c i (unpack g)) (x ∘ Sum.inl))
      (f ((c i (unpack g))⁻¹) (x ∘ Sum.inr))
  have eqQ (i) (g) (hg:g∈A.image pack) (x:Bool ⊕ Bool->RR):
      matrix (blocks (plane (c i (unpack g))) (plane (d i (unpack g)))) x=Q i g x:=by
    rw [hi i (unpack g) (mem g hg)]
    ext j
    rcases j with j | j <;> cases j <;>
      simp [Q,f,jQ,jb,blocks,plane,two,wv,Complex.mul_re] <;> ring
  refine Or.inr (Or.inr (Or.inl ?_))
  have hg:=grid Q eqQ
  rw [show (2100:RR)+200=2300 by norm_num] at hg
  rcases hg with ⟨h0,z',M',h1,h2,h3⟩
  exact ⟨by convert h0 <;> rfl,z',M',fun x hx y hy=>by convert h1 x hx y hy <;> rfl,fun t=>by convert h2 t <;> rfl,fun g hg=>⟨(h3 g hg).1,fun i x=>by convert (h3 g hg).2 i x <;> rfl⟩⟩
 | @near B hn=>
  cases Subsingleton.elim ft (instFintypeSum Bool Bool)
  have hex (i:γ) (g:qb):∃ b e:Bool->Bool->CC,
      g∈A->Near q (c i g) b∧Near q (d i g) e∧B i g=blocks b e:=by
    by_cases hg:g∈A
    · obtain ⟨b,e,hb,he,heq⟩:=(hn i g hg).2
      exact ⟨b,e,fun _=>⟨hb,he,heq⟩⟩
    ·exact ⟨0,0,fun h=>False.elim (hg h)⟩
  choose b e hh using hex
  let bs (s:Bool) (i:γ) (g:CC ×CC) (a j:Bool):RR:=
    (if s then b i (unpack g) a j else e i (unpack g) a j).re
  have real_eq {a:CC} (h:a.im=0):(a.re:CC)=a:=by
    apply Complex.ext <;> simp [h]
  have hnnear (i) (g) (hg:g∈A.image pack):
      |(c i (unpack g)).im|<=exp (-qlZ q 1000)∧∀ s:Bool,
      (∀ a,‖(bs s i g a a:CC)-(if s then c i (unpack g) else (c i (unpack g))⁻¹)‖<=exp (-qlZ q 800))∧
      |bs s i g true false|<=exp (-qlZ q 800)∧
      |bs s i g false true|<=exp (-qlZ q 115):=by
    refine ⟨(hn i (unpack g) (mem g hg)).1,?_⟩
    intro s
    cases s with
    | true=>
      have hb:=(hh i (unpack g) (mem g hg)).1
      refine ⟨?_,?_,?_⟩
      · intro a
        simpa only [bs,if_true,real_eq (hb.real a a)] using hb.diag a
      ·exact (uD _).trans hb.top
      ·exact (uD _).trans hb.bot
    | false=>
      have he:=(hh i (unpack g) (mem g hg)).2.1
      refine ⟨?_,?_,?_⟩
      · intro a
        simpa only [bs,Bool.false_eq_true,if_false,real_eq (he.real a a),hi i (unpack g) (mem g hg)] using he.diag a
      ·exact (uD _).trans he.top
      ·exact (uD _).trans he.bot
  let Q (i:γ) (g:CC ×CC) (x:Bool ⊕ Bool->RR):Bool ⊕ Bool->RR:=
    Sum.elim (fun j=> ∑ k,bs true i g j k*x (.inl k))
      (fun j=> ∑ k,bs false i g j k*x (.inr k))
  have eqQ (i) (g) (hg:g∈A.image pack) (x:Bool ⊕ Bool->RR):
      matrix (B i (unpack g)) x=Q i g x:=by
    rw [(hh i (unpack g) (mem g hg)).2.2]
    ext j
    cases j <;> simp [Q,bs,jQ,jb,blocks,wv,Complex.mul_re]
  refine Or.inr (Or.inr (Or.inr ⟨bs,hnnear,?_⟩))
  have hg:=grid Q eqQ
  rw [show (250:RR)+200=450 by norm_num] at hg
  rcases hg with ⟨h0,z',M',h1,h2,h3⟩
  exact ⟨by convert h0 <;> rfl,z',M',fun x hx y hy=>by convert h1 x hx y hy <;> rfl,fun t=>by convert h2 t <;> rfl,fun g hg=>⟨(h3 g hg).1,fun i x=>by convert (h3 g hg).2 i x <;> rfl⟩⟩
end
