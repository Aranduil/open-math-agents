import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
多尺度坐标和极限测度独立性障碍推出数域次数界。
Liam Price,Apache-2.0
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
noncomputable section
open scoped Classical
section
open Finset Real Filter
open scoped Pointwise
abbrev k0:=@add_comm
abbrev k1:=@add_le_add
abbrev k2:=@add_le_add_left
abbrev k3:=@add_le_add_right
abbrev k4:=@add_left_cancel
abbrev k5:=@add_nonneg
abbrev k6:=@add_one_le_exp
abbrev k7:=@add_pos_of_pos_of_nonneg
abbrev k8:=@add_sub_cancel_right
abbrev k9:=@add_zero
abbrev k10:=@card_filter_add_card_filter_not
abbrev k11:=@card_le_card
abbrev k12:=@card_pos
abbrev k13:=@card_product
abbrev k14:=@card_range
abbrev k15:=@card_univ
abbrev k16:=@div_eq_mul_inv
abbrev k17:=@div_le_div_of_nonneg_left
abbrev k18:=@div_le_div_of_nonneg_right
abbrev k19:=@div_le_iff₀
abbrev k20:=@div_le_one
abbrev k21:=@div_mul_cancel₀
abbrev k22:=@div_nonneg
abbrev k23:=@div_pos
abbrev k24:=@div_self
abbrev k25:=@isOpen_ne_fun
abbrev k26:=@le_abs_self
abbrev k27:=@le_add_of_nonneg_left
abbrev k28:=@le_add_of_nonneg_right
abbrev k29:=@le_antisymm
abbrev k30:=@le_div_iff₀
abbrev k31:=@le_max_left
abbrev k32:=@le_max_right
abbrev k33:=@le_mul_of_one_le_left
abbrev k34:=@le_of_eq
abbrev k35:=@le_of_mul_le_mul_right
abbrev k36:=@le_of_not_ge
abbrev k37:=@le_of_not_gt
abbrev k38:=@le_rfl
abbrev k39:=@le_total
abbrev k40:=@le_trans
abbrev k41:=@lt_of_le_of_lt
abbrev k42:=@mem_biUnion
abbrev k44:=@mem_filter
abbrev k45:=@mem_image
abbrev k46:=@mem_image_of_mem
abbrev k48:=@mem_offDiag
abbrev k50:=@mem_product
abbrev k51:=@mem_range
abbrev k52:=@mem_singleton
abbrev k54:=@mul_add
abbrev k55:=@mul_assoc
abbrev k56:=@mul_comm
abbrev k57:=@mul_div_assoc
abbrev k58:=@mul_div_cancel₀
abbrev k59:=@mul_inv_cancel₀
abbrev k60:=@mul_le_mul
abbrev k61:=@mul_le_mul_of_nonneg_left
abbrev k62:=@mul_le_mul_of_nonneg_right
abbrev k63:=@mul_le_mul_right
abbrev k64:=@mul_le_of_le_one_left
abbrev k65:=@mul_le_of_le_one_right
abbrev k66:=@mul_left_cancel₀
abbrev k67:=@mul_nonneg
abbrev k68:=@mul_one
abbrev k69:=@mul_pos
abbrev k70:=@mul_pow
abbrev k71:=@mul_sub
abbrev k72:=@mul_sum
abbrev k73:=@mul_zero
abbrev k74:=@one_div
abbrev k75:=@one_le_pow₀
abbrev k76:=@one_mul
abbrev k77:=@one_smul
abbrev k78:=@pow_le_pow_left₀
abbrev k79:=@pow_le_pow_right₀
abbrev k80:=@pow_mul
abbrev k81:=@pow_ne_zero
abbrev k82:=@pow_nonneg
abbrev k83:=@pow_pos
abbrev k84:=@smul_add
abbrev k85:=@smul_comm
abbrev k86:=@smul_eq_mul
abbrev k87:=@smul_inv_smul₀
abbrev k88:=@smul_smul
abbrev k89:=@smul_sub
abbrev k90:=@sq_nonneg
abbrev k91:=@sq_pos_of_pos
abbrev k92:=@sq_sqrt
abbrev k93:=@sub_add_cancel
abbrev k94:=@sub_eq_add_neg
abbrev k95:=@sub_eq_zero
abbrev k96:=@sub_left_inj
abbrev k97:=@sub_nonneg
abbrev k98:=@sub_self
abbrev k99:=@sub_zero
abbrev k100:=@sum_congr
abbrev k101:=@sum_const
abbrev k102:=@sum_fiberwise_of_maps_to
abbrev k103:=@sum_filter_add_sum_filter_not
abbrev k104:=@sum_le_sum
abbrev k105:=@sum_le_sum_of_subset_of_nonneg
end
section
open MeasureTheory
open scoped ENNReal
def qa.jL:Prop:=
 ∀ (K:Type) [RCLike K] (c:ℝ≥0∞),0 < c→ c < ∞ →
  let R:=K × K
  let L:=K × R
  let d:=2*Module.finrank ℝ K
  let w (s:K):=ENNReal.ofReal (((1+‖s‖^2)^d)⁻¹)
  let ν:Measure R:=volume.withDensity fun z=>ENNReal.ofReal (‖z.1-z.2‖^d)*(c*(w z.1*w z.2))
  let f (a:L × L) (t:K):=a.1+t • a.2
  ∀ (m:Measure (L × L)) (p:Measure L),IsProbabilityMeasure m→ IsProbabilityMeasure p →
   IsProbabilityMeasure ν→ν.AbsolutelyContinuous volume →
   (m.prod ν).map (fun z=>(f z.1 z.2.1,f z.1 z.2.2))=p.prod p →
   (∀ g:L→ₗ[K] K,g≠0 → ∀ b, ¬∀ᵐ z ∂p,g z=b) →
   let μ:=m.map fun a=>let x:= -a.2.1⁻¹ • a.2.2; (x,a.1.2+a.1.1 • x)
   ∀ A B:R × R→ₗ[ℝ] R,Function.Surjective A→ Function.Surjective B →
     μ.map (A.prod B)≠(μ.map A).prod (μ.map B)
end
section
section
open Finset
namespace qa
variable {α β:Type*} [DecidableEq β]
def vi (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=>f z.1=f z.2
lemma jZ {S:Finset α} {f:α→β} {z:α × α} :
  z∈vi S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [vi,k44,k50,and_assoc]
section Distances
variable {X:Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
def energy (P:Finset X):ℕ:=(vi P.offDiag lengthOf).card
end Distances
end qa
end
end
section
section
open Finset
open scoped ComplexConjugate
namespace qa
abbrev qr:=ℂ × ℂ
abbrev qe:=qr × qr
def vec (p:qr):ℂ:=p.2 - p.1
@[simp] theorem qcK (p:qr) : ‖vec p‖ = lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma qah {P:Finset ℂ} {p:qr} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (k48.mp hp).2.2.symm
structure qc where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace qc
def act (g:qc) (z:ℂ):ℂ:=g.u*z+g.v
def domain (P:Finset ℂ) (g:qc):Finset ℂ:=
 P.filter fun z=>g.act z∈P
def k (P:Finset ℂ) (g:qc):ℕ:=(domain P g).card
lemma qcC {P:Finset ℂ} {g:qc} {z:ℂ} :
  z∈domain P g ↔ z∈P∧g.act z∈P:=k44
lemma k_le (P:Finset ℂ) (g:qc):k P g≤ P.card:=
 k11 (filter_subset ..)
def ofPair (z:qe):qc:=
 ⟨vec z.2/vec z.1,z.2.1 - (vec z.2/vec z.1)*z.1.1⟩
lemma first (z:qe):(ofPair z).act z.1.1=z.2.1:=by
 unfold act ofPair
 simp
lemma second {z:qe} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:=by
 have he:=k21 (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1 - vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:qe} (h:z∈vi P.offDiag lengthOf) :
  ‖(ofPair z).u‖ = 1:=by
 obtain ⟨h₁,h₂,e⟩:=jZ.mp h
 have hp:lengthOf z.1≠0:=by rw [←qcK]; exact norm_ne_zero_iff.mpr (qah h₁)
 change ‖vec z.2/vec z.1‖ = 1
 rw [norm_div,qcK,qcK, ←e,k24 hp]
lemma qnI {P:Finset ℂ} {z:qe}
  (h:z∈vi P.offDiag lengthOf) :
  z.1∈(domain P (ofPair z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=jZ.mp h
 obtain ⟨hx,hy,hne⟩:=k48.mp h₁
 obtain ⟨hx',hy',_⟩:=k48.mp h₂
 rw [k48,qcC,qcC,first,second (qah h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma qkr {P:Finset ℂ} {z:qe} (h:z∈vi P.offDiag lengthOf) :
  2≤ k P (ofPair z):=by
 obtain ⟨hx,hy,hne⟩:=k48.mp (qnI h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
end qc
end qa
end
end
section
section
open Finset
namespace qa.qc
def jx (E:Finset qr) (g:qc):=E.filter fun a=>g.act a.1=a.2
def pop (E:Finset qr) (g:qc):ℝ:=(jx E g).card
def mass (P:Finset ℂ) (g:qc):ℝ:=k P g
@[simp] theorem qM {E:Finset qr} {g:qc} {a:qr} :
  a∈jx E g ↔ a∈E∧g.act a.1=a.2:=k44
lemma qlR (E:Finset qr) (g:qc):0≤ pop E g:=Nat.cast_nonneg _
lemma qS (P:Finset ℂ) (g:qc):0≤ mass P g:=Nat.cast_nonneg _
lemma qaE (P:Finset ℂ) (g:qc):mass P g≤(P.card:ℝ):=Nat.cast_le.mpr (k_le ..)
lemma qlQ {E F:Finset qr} (h:E⊆F) (g:qc) :
  pop E g≤ pop F g:=Nat.cast_le.mpr (k11 (filter_subset_filter _ h))
lemma qaM (P:Finset ℂ) (g:qc):pop (P ×ˢ P) g=mass P g:=by
 have he:jx (P ×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [qM,k50,k45,qcC]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,card_image_of_injective _ (fun x y h=>congrArg Prod.fst h)]
 rfl
lemma qfI {P:Finset ℂ} {E:Finset qr} (h:E⊆P ×ˢ P) (g:qc) :
  pop E g≤ mass P g:=(qlQ h g).trans_eq (qaM P g)
def qn (C:ℝ):Prop:=
 ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset qc) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.u‖ = 1)→(∀ g∈G,t≤ pop E g) →
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma qnJ (h :
  ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card) : ∃ C:ℝ,1≤ C∧qn C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:qc):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [←card_image_of_injective G inj]
 apply h P E hE _ t N ht hn hp he
 ·intro g hmem
  obtain ⟨a,ha,rfl⟩:=k45.mp hmem
  exact hu a ha
 intro g hmem
 obtain ⟨a,ha,rfl⟩:=k45.mp hmem
 exact hg a ha
end qa.qc
end
end
section
section
open Filter Finset Real NumberField
open scoped ComplexConjugate nonZeroDivisors
namespace qa
def L (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def W (n:ℕ):ℝ:=Real.log (L n)
def ratio (P:Finset ℂ):ℝ:=
 (distinctDistances P:ℝ)*Real.sqrt (L P.card)/P.card
structure qf where
 K:Subfield ℂ
 [nf:NumberField K]
 stable : ∀ z∈K,conj z∈K
instance (F:qf):NumberField F.K:=F.nf
def qf.degree (F:qf):ℕ:=Module.finrank ℚ F.K
end qa
end
end
section
section
open Finset
namespace qa.qc
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1600000 in
lemma qiP (ha:0≤ A) (hl:0 < l)
  (h : ∀ H⊆G, ∀ t,l≤ t→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (m:ℕ) (hg : ∀ g∈G,l≤ f g∧f g < l*2^m) :
  (∑ g∈G,f g^2)≤4*A*m∧(∑ g∈G,f g)*l≤4*A:=by
 induction m generalizing G l with
 | zero =>
  have:G = ∅:=eq_empty_iff_forall_notMem.mpr fun g h=>by
   have he:=hg g h
   simp only [pow_zero,k68] at he
   exact he.2.not_ge he.1
  simp [this,ha]
 | succ m ih =>
  let H:=G.filter fun g=>f g < l*2
  let J:=G.filter fun g=> ¬f g < l*2
  have hl':l≤ l*2:=by linarith
  have hn:=h H (filter_subset _ _) l k38 (fun g h=>(hg g (k44.mp h).1).1)
  have hm (g) (hh:g∈H):=(k44.mp hh).2.le
  have hp:=sum_le_card_nsmul H (fun g=>f g^2) ((l*2)^2)
   (fun g hh=>k78 (hl.le.trans (hg g (k44.mp hh).1).1) (hm g hh) 2)
  have hq:=sum_le_card_nsmul H f (l*2) hm
  rw [nsmul_eq_mul] at hp hq
  have hsub:J⊆G:=filter_subset ..
  obtain ⟨h₁,h₂⟩:=ih (G:=J) (l:=l*2) (hl.trans_le hl')
   (fun K hK t ht=>h _ (hK.trans hsub) t (hl'.trans ht)) (by
     intro g hj
     refine ⟨k37 (k44.mp hj).2,?_⟩
     apply (hg g (hsub hj)).2.trans_eq
     rw [pow_succ]
     ring)
  have he (v:α→ℝ) : ∑ g∈G,v g = ∑ g∈H,v g + ∑ g∈J,v g:=
   (k103 ..).symm
  constructor
  ·rw [he,Nat.cast_succ]
   linarith only [hp,h₁,hn]
  ·rw [he]
   linarith only [k62 hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
lemma dyadic (ha:0≤ A) (hl:0 < l) (hu:l≤ u)
  (h : ∀ H⊆G, ∀ t,l≤ t→ t≤ u→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (hg : ∀ g∈G,l≤ f g∧f g≤ u) :
  (∑ g∈G,f g^2)≤8*A*(1+Real.log u - Real.log l) ∧
  (∑ g∈G,f g)*l≤4*A:=by
 have h₂:=Real.log_two_gt_d9
 have hu':=hl.trans_le hu
 let m:= ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
 have hlog:=Real.log_le_log hl hu
 have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):=by
  have hfloor:=Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
   k22 (k97.mpr hlog) (by linarith))
  have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):=by
   rw [k19 (by linarith:0 < Real.log 2)]
   nlinarith
  unfold m
  push_cast
  linarith
 have hmu:u < l*2^m:=by
  rw [←Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
   Real.log_pow]
  have he:(Real.log u-Real.log l)/Real.log 2 < (m:ℝ):=by
   unfold m
   push_cast
   exact Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by linarith:0 < Real.log 2)).mp he]
 have h' (H) (hh:H⊆G) (t) (ht:l≤ t) (ht' : ∀ g∈H,t≤ f g) :
   (H.card:ℝ)*t^2≤ A:=by
  obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=qiP ha hl h' m
  (fun g hh=>⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((k61 hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
variable {C:ℝ} {G:Finset qc} {P:Finset ℂ} {E:Finset qr} {l u:ℝ}
lemma qn.qhj (hC:qn C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) {t N:ℝ} (ht:2≤ t) (htn:t≤ N)
  (hn:(P.card:ℝ)≤ N*t) (hg : ∀ g∈G,t≤ pop E g) :
  (G.card:ℝ)*t^2≤ C*(N+Real.sqrt E.card)*E.card:=by
 have ht':0≤ t:=by linarith
 have hn':=ht'.trans htn
 apply hC _ _ hE _ _ _ ht (htn.trans (k28 (Real.sqrt_nonneg _))) _ _ hu hg
 ·exact hn.trans (k62 (k28 (Real.sqrt_nonneg _)) ht')
 ·exact (Real.sq_sqrt (Nat.cast_nonneg E.card)).symm.le.trans
   (k78 (Real.sqrt_nonneg _) (k27 hn') 2)
lemma qn.band (hC:qn C) (hc:0≤ C) (hE:E⊆P ×ˢ P)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hl:2≤ l) (hlu:l≤ u)
  (hg : ∀ g∈G,l≤ pop E g∧pop E g≤ u) :
  let D:=C*(u+P.card/l+Real.sqrt E.card)*E.card
  (∑ g∈G,pop E g^2)≤8*D*(1+Real.log u-Real.log l) ∧
   (∑ g∈G,pop E g)*l≤4*D:=by
 have hl':0 < l:=by linarith
 have hu':=hl'.trans_le hlu
 apply dyadic (by positivity) hl' hlu _ hg
 intro H hH t ht ht' hG
 apply hC.qhj hE (fun _ h=>hu _ (hH h)) (hl.trans ht)
  (ht'.trans (k28 (by positivity))) _ hG
 exact (k19 (hl'.trans_le ht)).mp
  ((k17 (Nat.cast_nonneg _) hl' ht).trans (k27 hu'.le))
lemma qn.qeG (hC:qn C) (hc:0≤ C)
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
  ((hG g hg').trans (qaE ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
  (by rw [k13,Nat.cast_mul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (qaM P g).symm)
 rw [k13,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
set_option maxHeartbeats 1600000 in
lemma qn.second (hC:qn C) (hc:0≤ C)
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
 have hn:=(hg g hg').trans (qaE ..)
 have hn':0 < (P.card:ℝ):=by linarith
 have h:=(hC.qeG hc hu k38 hn (fun g h=>⟨hg g h,qaE ..⟩)).1
 apply h.trans
 have hh:1+Real.log P.card-Real.log 2≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ)≤ P.card by linarith)]
 exact (k61 hh (by positivity:0≤8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end qa.qc
end
end
section
section
open Finset
open scoped ComplexConjugate
namespace qa.Spin
open qc
variable {i:Bool} {P:Finset ℂ} {g:qc} {x y u:ℂ} {r:qe}
def twist (i:Bool) (x:ℂ):=if i then conj x else x
@[simp] theorem qom (i:Bool) (x:ℂ) : ‖twist i x‖ = ‖x‖:=by
 cases i <;> simp [twist]
lemma qgG (i:Bool) (x y:ℂ):twist i (x-y)=twist i x - twist i y:=by
 cases i <;> simp [twist]
lemma qgF (i:Bool):Isometry (twist i):=by
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,←qgG,qom,dist_eq_norm]
def reflect (i:Bool) (v:qr):qr:=(twist i v.1,twist i v.2)
def orient (i:Bool) (r:qe):qe:=(reflect i r.1,r.2)
def move (i:Bool) (r:qe):qc:=ofPair (orient i r)
def send (i:Bool) (g:qc) (x:ℂ):=g.act (twist i x)
def pool (i:Bool) (P:Finset ℂ):=P ∪ P.image (twist i)
abbrev All (P:Finset ℂ):=vi P.offDiag lengthOf
lemma qfv (i:Bool) (hr:r∈All P):orient i r∈All (pool i P):=by
 obtain ⟨hs,ht,he⟩:=jZ.mp hr
 obtain ⟨hx,hy,hne⟩:=k48.mp hs
 refine jZ.mpr ⟨k48.mpr ⟨mem_union_right _ (k46 _ hx),
  mem_union_right _ (k46 _ hy),(qgF i).injective.ne hne⟩,
  offDiag_mono (subset_union_left) ht,((qgF i).dist_eq ..).trans he⟩
lemma qoo (i:Bool) (hr:r∈All P) : ‖(move i r).u‖ = 1:=
 qc.unit (qfv i hr)
lemma qnk (i:Bool) (r:qe):send i (move i r) r.1.1=r.2.1:=
 qc.first (orient i r)
lemma qnl (i:Bool) (hr:r∈All P):send i (move i r) r.1.2=r.2.2:=
 qc.second (qah (jZ.mp (qfv i hr)).1)
end qa.Spin
end
section
open Finset
open scoped ComplexConjugate
namespace qa.Spin
open qc
variable {i:Bool} {P:Finset ℂ} {h:qc} {u:ℂ} {r:qe}
lemma qnm (i:Bool) (hr:r∈All P) :
  vec r.2=(move i r).u*twist i (vec r.1):=by
 simp only [vec,qgG,k71]
 have h:=qnl i hr
 have h':=qnk i r
 unfold send qc.act at h h'
 linear_combination h' - h
end qa.Spin
end
end
section
section
open Finset
namespace qa.qc
variable {C H:ℝ} {P:Finset ℂ} {G:Finset qc}
def qD (P:Finset ℂ) (H:ℝ) (g:qc):Prop:=
 ‖g.u‖ = 1∧H^2≤ mass P g∧mass P g≤ P.card/H^2
lemma qD.unit {g:qc} (h:qD P H g) : ‖g.u‖ = 1:=h.1
lemma qaI {g:qc} (hH:2≤ H) (h:qD P H g) :
  H≤ H^2∧H^2≤(P.card:ℝ)∧(P.card:ℝ)/H^2≤ P.card/H ∧
  (P.card:ℝ)/H≤ P.card:=by
 have hh:H≤ H^2:=by nlinarith
 exact ⟨hh,h.2.1.trans (qaE ..),
  k17 (Nat.cast_nonneg _) (by linarith) hh,
  div_le_self (Nat.cast_nonneg _) (by linarith)⟩
lemma qn.qkV (hC:qn C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qD P H g) :
  (∑ g∈G,mass P g)*H^2≤4*(C*P.card^3):=by
 obtain he|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he,sum_empty,zero_mul]
  positivity
 obtain ⟨hh,hn,-⟩:=qaI hH (hg _ hg')
 exact (hC.qeG hc (fun g h=>(hg g h).unit) (hH.trans hh) hn
  (fun g h=>⟨(hg g h).2.1,qaE ..⟩)).2
lemma qaD {n:ℕ} (hn:(1:ℝ)≤ n):1/2≤ L n:=by
 rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
 linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
lemma qbs (n:ℕ):0≤ L n:=by
 by_cases hn:n=0
 ·simp [L,hn]
 exact k40 (by norm_num) (qaD (by exact_mod_cast Nat.pos_of_ne_zero hn))
set_option maxHeartbeats 1600000 in
lemma qn.qkW (hC:qn C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qD P H g)
  {E:Finset qr} (hE:E⊆P ×ˢ P) (he : ∀ g∈G,H≤ pop E g) :
  (∑ g∈G,pop E g^2) ≤
   16*C*L P.card*(Real.sqrt E.card+2*(P.card/H))*E.card:=by
 have hl:=qbs P.card
 have hh:0 < H:=by linarith
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 obtain ⟨h₁,h₂,h₃,h₄⟩:=qaI hH (hg _ hg')
 have hup (g) (h:g∈G):=(qfI hE g).trans ((hg _ h).2.2.trans h₃)
 have hn:=(he g hg').trans (hup g hg')
 have hu:=hh.trans_le hn
 have h:=(hC.band hc hE (fun g h=>(hg g h).unit) hH hn
  (fun g h=>⟨he g h,hup g h⟩)).1
 have hlog:1+Real.log (P.card/H)-Real.log H≤2*L P.card:=by
  rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
  linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1≤ H by linarith),
   Real.log_nonneg (show (1:ℝ)≤ P.card by linarith)]
 apply h.trans
 apply (k61 hlog (by positivity)).trans_eq
 ring
set_option maxHeartbeats 1600000 in
lemma qn.selected (hC:qn C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qD P H g)
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qr)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qc→ι) (hm : ∀ g∈G,mark g∈I) :
  (∑ g∈G,pop (E (mark g)) g^2) ≤
   4*(C*P.card^3)/H+16*C*L P.card *
     ∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card:=by
 have hh:0 < H:=by linarith
 let Y:=G.filter fun g=>H≤ pop (E (mark g)) g
 let Z:=G.filter fun g=> ¬H≤ pop (E (mark g)) g
 have hlo : ∑ g∈Z,pop (E (mark g)) g^2≤4*(C*P.card^3)/H:=by
  have h₁:=hC.qkV hc hH (fun g h=>hg g ((filter_subset _ _:Z⊆G) h))
  calc
   _ ≤ ∑ g∈Z,mass P g*H:=by
     apply k104
     intro g h
     obtain ⟨ha,hb⟩:=k44.mp h
     rw [sq]
     exact k60 (qfI (hE _ (hm g ha)) g) (k36 hb)
      (qlR ..) (qS ..)
   _≤_:=by rw [←sum_mul,k30 hh,k55,←sq]; exact h₁
 have hhi : ∑ g∈Y,pop (E (mark g)) g^2 ≤
   16*C*L P.card * ∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card:=by
  rw [←k102 (g:=mark) (t:=I)
   (fun g h=>hm g (k44.mp h).1),k72]
  apply k104
  intro i hi
  let U:=Y.filter fun g=>mark g=i
  have hU (g) (h:g∈U):g∈Y∧mark g=i:=k44.mp h
  calc
   _ = ∑ g∈U,pop (E i) g^2:=
     k100 rfl fun g h=>by rw [(hU g h).2]
   _≤_:=by
     rw [←k55]
     apply hC.qkW hc hH (fun g h=>hg g (k44.mp (hU g h).1).1) (hE i hi)
     intro g h
     rw [←(hU g h).2]
     exact (k44.mp (hU g h).1).2
 rw [←k103 G (fun g=>H≤ pop (E (mark g)) g),k0]
 exact k1 hlo hhi
set_option maxHeartbeats 1600000 in
lemma qn.qnG (hC:qn C) (hc:0≤ C)
  (hH:2≤ H) (hg : ∀ g∈G,qD P H g)
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qr)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qc→ι) (hm : ∀ g∈G,mark g∈I)
  (hsize : ∑ i∈I,(E i).card≤ P.card^2)
  {δ:ℝ} (hd:1/H≤δ) (he : ∀ i∈I,((E i).card:ℝ)≤(δ*P.card)^2) :
  (∑ g∈G,pop (E (mark g)) g^2)≤64*δ*C*P.card^3*L P.card:=by
 have hh:0 < H:=by linarith
 have hδ:0≤δ:=k40 (by positivity) hd
 have hl:=qbs P.card
 obtain he'|⟨g,hg'⟩:=G.eq_empty_or_nonempty
 ·rw [he',sum_empty]
  positivity
 have hn:1/2≤ L P.card:=qaD (by linarith [(qaI hH (hg _ hg')).2.1,
  (qaI hH (hg _ hg')).1])
 have ht:(P.card:ℝ)/H≤δ*P.card:=by
  simpa [k16,k56] using k62 hd
   (Nat.cast_nonneg (α:=ℝ) P.card)
 have hm':(∑ i∈I,(Real.sqrt (E i).card+2*(P.card/H))*(E i).card) ≤
   (3*(δ*P.card))*P.card^2:=by
  have hct : ∑ i∈I,((E i).card:ℝ)≤(P.card:ℝ)^2:=by exact_mod_cast hsize
  apply k40 _ (k61 hct (by positivity:0≤3*(δ*P.card)))
  rw [k72]
  apply k104
  intro i hi
  have he':=Real.sqrt_le_sqrt (he _ hi)
  rw [Real.sqrt_sq (by positivity)] at he'
  exact k62 (by linarith) (Nat.cast_nonneg _)
 have hh':4*(C*P.card^3)/H≤16*δ*C*P.card^3*L P.card:=by
  have hδ':1/H≤4*δ*L P.card:=by nlinarith
  rw [k74] at hδ'
  rw [k16]
  linarith only [k62 hδ' (by positivity:0≤4*(C*P.card^3))]
 apply (hC.selected hc hH hg E hE mark hm).trans
 linarith only [hh',k61 hm' (by positivity:0≤16*C*L P.card)]
end qa.qc
end
end
section
section
open Finset
namespace qa.qc
abbrev all (P:Finset ℂ):=vi P.offDiag lengthOf
def left (z:qe):=(z.1.1,z.2.1)
def right (z:qe):=(z.1.2,z.2.2)
variable {P:Finset ℂ} {S:Finset qe} {G:Finset qc} {C H:ℝ}
lemma jj {z:qe} (h:z∈all P) :
  left z∈jx (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=jZ.mp h
 exact qM.mpr ⟨k50.mpr ⟨(k48.mp h₁).1,(k48.mp h₂).1⟩,first z⟩
lemma qbE {z:qe} (h:z∈all P) :
  right z∈jx (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=jZ.mp h
 exact qM.mpr ⟨k50.mpr ⟨(k48.mp h₁).2.1,(k48.mp h₂).2.1⟩,
  second (qah h₁)⟩
set_option maxHeartbeats 1600000 in
lemma qfj (hs:S⊆all P) (hg : ∀ z∈S,ofPair z∈G)
  (E F:qc→ Finset qr) (he : ∀ z∈S,left z∈E (ofPair z))
  (hf : ∀ z∈S,right z∈F (ofPair z)) :
  (S.card:ℝ) ≤ ∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
 apply k104
 intro g _
 unfold pop
 rw [←Nat.cast_mul,←k13]
 apply Nat.cast_le.mpr
 apply card_le_card_of_injOn (fun z=>(left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=k44.mp hz
  have hz:z∈S:=hz'
  exact k50.mpr ⟨qM.mpr ⟨he z hz,(qM.mp (jj (hs hz))).2⟩,
   qM.mpr ⟨hf z hz,(qM.mp (qbE (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma qir (hs:S⊆all P) :
  (S.card:ℝ) ≤ ∑ g∈S.image ofPair,mass P g^2:=by
 have h:=qfj hs (G:=S.image ofPair) (fun _ hz=>k46 _ hz)
  (fun _=>P ×ˢ P) (fun _=>P ×ˢ P)
  (fun _ hz=>(qM.mp (jj (hs hz))).1)
  (fun _ hz=>(qM.mp (qbE (hs hz))).1)
 simpa only [qaM,sq] using h
set_option maxHeartbeats 1600000 in
lemma qn.marked (hC:qn C) (hc:0≤ C)
  (hH:2≤ H) (hs:S⊆all P) (hg : ∀ z∈S,qD P H (ofPair z))
  {ι:Type*} [DecidableEq ι] {I:Finset ι} (E:ι→ Finset qr)
  (hE : ∀ i∈I,E i⊆P ×ˢ P) (mark:qc→ι)
  (hm : ∀ z∈S,mark (ofPair z)∈I∧left z∈E (mark (ofPair z)))
  (hsize : ∑ i∈I,(E i).card≤ P.card^2)
  {δ:ℝ} (hd:1/H≤δ^2) (hd':0≤δ) (he : ∀ i∈I,((E i).card:ℝ)≤(δ^2*P.card)^2) :
  (S.card:ℝ)≤32*δ*C*P.card^3*L P.card:=by
 let G:=S.image ofPair
 have hG (g) (h:g∈G):qD P H g∧mark g∈I:=by
  obtain ⟨z,hz,rfl⟩:=k45.mp h
  exact ⟨hg z hz,(hm z hz).1⟩
 have h:=qfj hs (G:=G) (fun _ hz=>k46 _ hz)
  (fun g=>E (mark g)) (fun _=>P ×ˢ P) (fun z hz=>(hm z hz).2)
  (fun _ hz=>(qM.mp (qbE (hs hz))).1)
 simp_rw [qaM] at h
 have h₁:=hC.qnG hc hH (fun g hg=>(hG g hg).1) E hE mark
  (fun g hg=>(hG g hg).2) hsize hd he
 have h₂:=hC.second hc (G:=G) (P:=P) (fun g hg=>(hG g hg).1.unit)
  (fun g hg=>(show 2≤ H^2 by nlinarith).trans (hG g hg).1.2.1)
 have hl:=qbs P.card
 apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide:(2:ℕ)≠0)).mp
 apply (k78 (Nat.cast_nonneg _) h 2).trans
 apply (sum_mul_sq_le_sq_mul_sq G (fun g=>pop (E (mark g)) g) (mass P)).trans
 exact (k60 h₁ h₂ (sum_nonneg (fun _ _=>k90 _)) (by positivity)).trans_eq (by ring)
lemma qjW (hs:S⊆all P) (g) (hg:g∈S.image ofPair) :
  ‖g.u‖ = 1∧2≤ mass P g:=by
 obtain ⟨z,hz,rfl⟩:=k45.mp hg
 exact ⟨unit (hs hz),by unfold mass; exact_mod_cast qkr (hs hz)⟩
lemma qn.qiY (hC:qn C) (hc:0≤ C) (P:Finset ℂ) :
  (energy P:ℝ)≤16*C*P.card^3*L P.card:=by
 have ht:=qjW (Subset.refl (all P))
 exact (qir (Subset.refl (all P))).trans
  (hC.second hc (fun _ h=>(ht _ h).1) (fun _ h=>(ht _ h).2))
end qa.qc
end
end
section
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace qa
lemma L_pos {n:ℕ} (hn:1≤ n):0 < L n:=by
 apply Real.log_pos
 have:1≤(n:ℝ):=by exact_mod_cast hn
 linarith
lemma qgU {n:ℕ} (hn:2≤ n):L n≤2*Real.log (n:ℝ):=by
 have h:(2:ℝ)≤ n:=by exact_mod_cast hn
 unfold L
 rw [Real.log_mul (by norm_num) (by positivity),two_mul]
 exact k2 (Real.log_le_log (by norm_num) h) _
lemma qnS:Tendsto L atTop atTop:=
 Real.tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
lemma qnT:Tendsto W atTop atTop:=
 Real.tendsto_log_atTop.comp qnS
end qa
end
end
section
section
open Finset
namespace qa
open qc
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def qeM (ι:Type*) [Fintype ι] (m:ℕ):ℝ:=(2*(m:ℝ)+1)^(Fintype.card ι)
lemma qjR (ι:Type*) [Fintype ι] (m:ℕ):1≤ qeM ι m:=
 k75 (by linarith [Nat.cast_nonneg (α:=ℝ) m])
lemma qjS {A:Finset (ι→ℤ)} {m:ℕ}
  (h : ∀ x∈A, ∀ y∈A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
  (A.card:ℝ)≤ qeM ι m:=by
 rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
 ·rw [he,card_empty,Nat.cast_zero]
  exact zero_le_one.trans (qjR _ _)
 let I:=fun i=>Icc (y i - (m:ℤ)) (y i+m)
 have hs:A⊆Fintype.piFinset I:=by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have he : |x i-y i| ≤ (m:ℤ):=by exact_mod_cast h x hx y hy i
  have:=abs_le.mp he
  apply mem_Icc.mpr
  omega
 have hc (i):(I i).card=2*m+1:=by
  unfold I
  rw [Int.card_Icc]
  omega
 apply (Nat.cast_le.mpr (k11 hs)).trans_eq
 rw [Fintype.card_piFinset]
 simp only [hc,prod_const,k15,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 rfl
end qa
end
end
section
section
open Real
namespace qa
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa:= @qa.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:= @qa.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:=(h.mono ha).le
abbrev _root_.pCb:= @qa.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(exp_pos x).le,k38⟩
abbrev _root_.pCe:= @qa.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:= @qa.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤ exp 1^100:=k78 (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [←Real.exp_nat_mul];norm_num
abbrev _root_.pCm:= @qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨k67 hx.nonneg hy.nonneg,(k60 hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:= @qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨k82 hx.nonneg _,(k78 hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:= @qa.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [←exp_neg];exact unit _
abbrev _root_.pCf:= @qa.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [k16,k94]
 exact hx.mul (neg b)
abbrev _root_.pCg:= @qa.Cap.div
lemma vB (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:= @qa.Cap.vB
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:= @qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨k5 hx.nonneg hy.nonneg,?_⟩
 apply (k1 (hx.mono (k31 a b)).le (hy.mono (k32 a b)).le).trans
 rw [←mul_two,Real.exp_add]
 exact k61 (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:= @qa.Cap.add
lemma ceil (hx:Cap x a) (ha:0≤ a):Cap (⌈x⌉₊:ℝ) (a+1):=by
 have h:=hx.add one
 rw [max_eq_left ha] at h
 exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end qa
end
end
section
section
open Finset
open scoped ComplexConjugate
namespace qa
def qgV (E:Subfield ℂ):Prop:= ∀ z∈E,conj z∈E
end qa
end
end
section
section
open Finset
namespace qa.Scale
open qc Real
variable {C:ℝ}
variable {q:ℝ} {N:ℕ}
def middle (q:ℝ):=exp (exp (8*q))
structure Large (N:ℕ) (q:ℝ) (C:ℝ):Prop where
 pos:0 < N
 size:10^15≤ q
 log:L N=exp (100*q)
 scale:exp (8*q) < Real.log N
 const:Cap C q
open Filter
set_option maxHeartbeats 1600000 in
lemma qew (C:ℝ) (hc:0≤ C) :
  ∀ᶠ N:ℕ in atTop,Large N (W N/100) C:=by
 have ht:=qnT.atTop_div_const (by norm_num:(0:ℝ) < 100)
 filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
  (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
 let q:=W N/100
 have he:L N=exp (100*q):=by
  rw [show 100*q=W N by unfold q;ring,W,exp_log (L_pos (by omega))]
 refine ⟨by omega,hq,he,?_,hc,hc'⟩
 have h₁:=qgU hn
 rw [he] at h₁
 have h₂:2*exp (8*q) < exp (100*q):=by
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  change 10^15≤ q at hq
  linarith
 change exp (8*q) < _
 linarith
lemma Large.ge (h:Large N q C):1≤ q:=by linarith [h.size]
lemma Large.posq (h:Large N q C):0 < q:=by linarith [h.ge]
lemma Large.qfd (h:Large N q C):2≤ middle q:=by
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
end
end
section
section
open Finset
namespace qa.Scale
open qc Real
variable {u:ℝ}
variable {K:Subfield ℂ}
def into (K:Subfield ℂ) (x:ℂ):K:=
 if h:x∈K then ⟨x,h⟩ else 0
lemma qcy {x:ℂ} (h:x∈K):(into K x:ℂ)=x:=by
 simp [into,h]
def qG (σ:K →+* ℂ) (g:qc):=σ (into K g.u)
end qa.Scale
end
end
section
section
open Finset
namespace qa.Scale
open qc Real
variable {C:ℝ}
variable {q:ℝ} {N:ℕ}
def level (q j:ℝ):=exp (j*q/10000)
lemma qz (q j:ℝ):0 < level q j:=exp_pos _
lemma qcB (q i j:ℝ):level q (i+j)=level q i*level q j:=by
 unfold level;rw [←exp_add];ring_nf
variable {j k:ℝ}
lemma Large.qou (h:Large N q C):Cap q (q/1000000):=by
 refine ⟨h.posq.le,?_⟩
 rw [show q/1000000=q/2000000+q/2000000 by ring,Real.exp_add]
 have ht:=Real.add_one_le_exp (q/2000000)
 nlinarith [h.size]
lemma Large.next (h:Large N q C) (j:ℝ) :
  10^12*level q j≤ level q (j+1):=by
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.size]
lemma Large.jH (h:Large N q C) (hj:j≤ k):level q j≤ level q k:=
 Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)
lemma Large.qbr (h:Large N q C) (hj:1≤ j):10^12*q≤ level q j:=by
 apply k40 _ (h.jH hj)
 have:=h.qou
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
lemma Large.step (h:Large N q C) (hj:j+1≤ k) :
  10^12*level q j≤ level q k:=(h.next j).trans (h.jH hj)
end qa.Scale
end
end
section
section
open Finset
open scoped ComplexConjugate
namespace qa.Scale
open qc Real
namespace qL
variable {K:Subfield ℂ} (hK:qgV K)
def invol:K →+* K:=
 ((starRingEnd ℂ).comp K.subtype).codRestrict K (fun z=>hK _ z.property)
lemma twice:Function.Involutive (invol hK):=
 fun z=>Subtype.ext (Complex.conj_conj (z:ℂ))
def pre (σ:K →+* ℂ):=σ.comp (invol hK)
def post (σ:K →+* ℂ):=(starRingEnd ℂ).comp σ
@[simp] theorem qfL (σ:K →+* ℂ):pre hK (pre hK σ)=σ:=
 RingHom.ext fun z=>congrArg σ (twice hK z)
@[simp] theorem qcR (σ:K →+* ℂ):post (post σ)=σ:=
 RingHom.ext fun z=>Complex.conj_conj (σ z)
lemma qcT (σ:K →+* ℂ):pre hK (post σ)=post (pre hK σ):=rfl
lemma qcS (σ:K →+* ℂ) {g:qc} (hu : ‖g.u‖ = 1) :
  qG (pre hK σ) g=(qG σ g)⁻¹:=by
 have he:invol hK (into K g.u)=(into K g.u)⁻¹:=by
  by_cases hm:g.u∈K
  ·apply Subtype.ext
   change conj (into K g.u:ℂ)=(into K g.u:ℂ)⁻¹
   rw [qcy hm,Complex.inv_eq_conj hu]
  simp [into,hm]
 change σ (invol hK (into K g.u))=_
 rw [he,map_inv₀]
 rfl
lemma qlS (σ:K →+* ℂ) (g:qc) :
  qG (post σ) g=conj (qG σ g):=rfl
lemma qmC {σ:K →+* ℂ} (h:post σ=σ) (g:qc) :
  (qG σ g).im=0:=
 Complex.conj_eq_iff_im.mp (congrArg (fun τ=>qG τ g) h)
lemma qic {σ:K →+* ℂ} (h:pre hK σ=post σ) {g:qc}
  (hu : ‖g.u‖ = 1) (hg:g.u∈K) : ‖qG σ g‖ = 1:=by
 have hn:into K g.u≠0:=by
  intro e
  have hr:=qcy hg
  rw [e] at hr
  simp [←hr] at hu
 have he:=qcS hK σ hu
 rw [h,qlS] at he
 have ht:=Complex.mul_conj (qG σ g)
 rw [he,k59 (show qG σ g≠0 from fun e=>hn (σ.injective (e.trans (map_zero σ).symm))),Complex.normSq_eq_norm_sq] at ht
 have hr:(1:ℝ) = ‖qG σ g‖^2:=by exact_mod_cast ht
 nlinarith [norm_nonneg (qG σ g)]
def orbit (σ:K →+* ℂ):Finset (K →+* ℂ):=
 {σ,post σ,pre hK σ,post (pre hK σ)}
lemma self (σ:K →+* ℂ):σ∈orbit hK σ:=by simp [orbit]
lemma qhD (σ:K →+* ℂ):(orbit hK σ).card≤4:=by
 unfold orbit
 apply (card_insert_le ..).trans
 apply Nat.succ_le_succ
 apply (card_insert_le ..).trans
 apply Nat.succ_le_succ
 exact (card_insert_le ..).trans (by simp)
lemma qfJ (σ:K →+* ℂ):orbit hK (post σ)=orbit hK σ:=by
 ext z
 simp only [orbit,mem_insert,k52,qcT,qcR]
 tauto
lemma qfK (σ:K →+* ℂ):orbit hK (pre hK σ)=orbit hK σ:=by
 ext z
 simp only [orbit,mem_insert,k52,qfL]
 tauto
lemma qfr {σ τ:K →+* ℂ} (h:τ∈orbit hK σ) :
  orbit hK τ=orbit hK σ:=by
 simp only [orbit,mem_insert,k52] at h
 rcases h with rfl|rfl|rfl|rfl
 ·rfl
 ·apply qfJ
 ·apply qfK
 ·rw [qfJ,qfK]
lemma disjoint {σ τ:K →+* ℂ} (h:τ ∉ orbit hK σ) :
  Disjoint (orbit hK σ) (orbit hK τ):=by
 refine disjoint_left.mpr fun x hx hy=>h ?_
 rw [←qfr hK hx,qfr hK hy]
 exact self hK τ
lemma qda {m:ℕ} (S:Finset (K →+* ℂ)) (hs:4*m≤ S.card) :
  ∃ U⊆S,U.card=m∧(U:Set _).PairwiseDisjoint (orbit hK):=by
 induction m generalizing S with
 | zero=>exact ⟨∅,empty_subset _,rfl,by simp⟩
 | succ m ih =>
  obtain ⟨σ,hσ⟩:=k12.mp (show 0 < S.card by omega)
  have hc:4*m≤(S \ orbit hK σ).card:=by
   have:=card_sdiff_add_card S (orbit hK σ)
   have:=k11 (subset_union_left (s₁:=S) (s₂:=orbit hK σ))
   have:=qhD hK σ
   omega
  obtain ⟨U,hu,hc,hd⟩:=ih _ hc
  refine ⟨insert σ U,insert_subset hσ (hu.trans sdiff_subset),?_,?_⟩
  ·rw [card_insert_of_notMem (fun h=>(mem_sdiff.mp (hu h)).2 (self hK σ)),hc]
  rw [coe_insert]
  exact hd.insert fun τ ht _=>disjoint hK (mem_sdiff.mp (hu ht)).2
lemma select {m:ℕ} (S:Finset (K →+* ℂ)) (hs:16*m≤ S.card)
  (color:(K →+* ℂ)→ Fin 4) :
  ∃ (U:Finset (K →+* ℂ)) (j:Fin 4),U⊆S∧U.card=m ∧
   (U:Set _).PairwiseDisjoint (orbit hK) ∧ ∀ σ∈U,color σ=j:=by
 obtain ⟨V,hv,hc,hd⟩:=qda hK (m:=4*m) S (by omega)
 obtain ⟨j,_,hj⟩:=exists_le_card_fiber_of_mul_le_card_of_maps_to
  (s:=V) (f:=color) (fun _ _=>mem_univ _) univ_nonempty
  (n:=m) (by simpa using hc.ge)
 obtain ⟨U,hu,he⟩:=exists_subset_card_eq hj
 have hu':=hu.trans (filter_subset _ _)
 exact ⟨U,j,hu'.trans hv,he,hd.subset hu',fun _ h=>(k44.mp (hu h)).2⟩
end qL
end qa.Scale
end
section
open Finset
open scoped ComplexConjugate
namespace qa.Scale
open qc Real
variable {q C:ℝ}
namespace qL
def count (n:ℕ):=⌈W n^2⌉₊
lemma qiq {n:ℕ} (h:Large n q C) :
  1≤ count n∧(count n:ℝ)≤2*W n^2∧32*W n^2≤ W n^10:=by
 have hw:100≤ W n:=by rw [W,h.log,Real.log_exp];linarith [h.size]
 have h₂:1≤ W n^2:=k75 (by linarith)
 refine ⟨Nat.ceil_pos.mpr (by linarith),?_,?_⟩
 ·unfold count
  linarith [Nat.ceil_lt_add_one (k90 (W n))]
 rw [show (10:ℕ)=8+2 by rfl,pow_add]
 exact k62 ((show (32:ℝ)≤100^8 by norm_num).trans
  (k78 (by norm_num) hw _)) (k90 _)
end qL
end qa.Scale
end
end
section
section
open Finset Real
namespace qa.Scale
open qc
variable {q C:ℝ}
variable {N:ℕ}
lemma Large.tall (h:Large N q C) {j:ℝ} (hj:1≤ j):10^20≤ level q j:=by
 linarith [h.qbr hj,h.size]
end qa.Scale
end
end
section
section
open Finset NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace qa
lemma qf.qef (F:qf):0 < F.degree:=Module.finrank_pos
section
variable {K:Type} [Field K] [NumberField K]
lemma qmn (R:(K →+* ℂ)→ℝ)
  (paired : ∀ σ τ,(∀ z,τ z=conj (σ z))→ R σ=R τ) :
  ∏ w:InfinitePlace K,R w.embedding^w.mult = ∏ σ,R σ:=by
 have he (σ:K →+* ℂ):R (InfinitePlace.mk σ).embedding=R σ:=by
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
     with h|h
  ·rw [h]
  ·exact paired _ _ fun z=>congrArg (fun f=>f z) h.symm
 have hm : ∀ σ∈(univ:Finset (K →+* ℂ)),InfinitePlace.mk σ∈univ:=
  fun _ _=>mem_univ _
 simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
  prod_fiberwise_of_maps_to' hm (fun w=>R w.embedding)
end
end qa
end
end
section
section
open Finset Filter NumberField
open scoped nonZeroDivisors
namespace qa
def qf.evalC (F:qf):𝓞 F.K →+* ℂ:=
 F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qf.qjj (F:qf):Function.Injective F.evalC:=
 F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
end qa
end
end
section
section
open Finset NumberField
namespace qa.qp
variable {K:Type} [Field K] [NumberField K]
def emb (σ:K →+* ℂ):𝓞 K →+* ℂ:=σ.comp (algebraMap (𝓞 K) K)
lemma qjy (K:Type) [Field K] [NumberField K] (R:ℝ) :
  {x:𝓞 K | ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite:=by
 refine Set.Finite.of_injOn (f:=algebraMap (𝓞 K) K) ?_
  RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
 exact fun x hx=>⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K:Type) [Field K] [NumberField K] (R:ℝ):Finset (𝓞 K):=
 (qjy K R).toFinset
@[simp] theorem qfb {R:ℝ} {x:𝓞 K} :
  x∈box K R ↔ ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R:=
 Set.Finite.mem_toFinset _
end qa.qp
end
end
section
section
open Finset NumberField
namespace qa.qp
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
def qbB (v:𝓞 K):Ideal (𝓞 K):=Ideal.span {v}
omit [NumberField K] in
@[simp] theorem qlT {v:𝓞 K} : qbB v≠0 ↔ v≠0:=
 not_congr Ideal.span_singleton_eq_bot
lemma qki (v:𝓞 K) :
  (Ideal.absNorm (qbB v):ℝ) = ∏ σ:K →+* ℂ, ‖emb σ v‖:=by
 have he:(Algebra.norm ℚ) (v:K)=algebraMap ℤ ℚ ((Algebra.norm ℤ) v):=
  Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ v
 rw [qbB,Ideal.absNorm_span_singleton,←qmn]
 ·have h : ∀ w:InfinitePlace K, ‖emb w.embedding v‖ = w v:=
   fun w=>InfinitePlace.norm_embedding_eq w _
  simp_rw [h]
  rw [InfinitePlace.prod_eq_abs_norm,he]
  simp
 ·intro σ τ h
  change ‖σ v‖ = ‖τ v‖
  rw [h]
  simp
end qa.qp
end
end
section
section
open Finset NumberField
open qa.qp
namespace qa.qf
variable (F:qf)
def conjHom:F.K →+* F.K:=(starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
 (fun z=>F.stable z z.property)
end qa.qf
end
end
section
section
open Finset Real Filter
namespace qa.qx
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
lemma grows (ha:0 < a) (t:ℝ) :
  ∀ᶠ x in atTop,t≤ exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
lemma Rate.lt (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x < exp (b*x):=by
 obtain ⟨c,ha,hc⟩:=exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((k26 _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:= @qa.qx.Rate.lt
set_option maxHeartbeats 1600000 in
lemma Rate.le (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x≤ exp (b*x):=(h.lt hb).mono fun _ h=>h.le
abbrev _root_.pRa:= @qa.qx.Rate.le
set_option maxHeartbeats 1600000 in
lemma Rate.const (t:ℝ):Rate (fun _=>t) 0:=fun _ h=>grows h |t|
abbrev _root_.pRc:= @qa.qx.Rate.const
set_option maxHeartbeats 1600000 in
lemma Rate.self:Rate (fun x=>x) 0:=by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [abs_of_nonneg hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤ exp (b/2*x):=by linarith [k6 (b/2*x)]
 exact k40 (k34 (show x=2/b*(b/2*x) by field_simp))
  (k60 hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:= @qa.qx.Rate.self
set_option maxHeartbeats 1600000 in
lemma Rate.power (a:ℝ):Rate (fun x=>exp (a*x)) a:=by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact exp_le_exp.mpr (k62 hb.le hx)
abbrev _root_.pRe:= @qa.qx.Rate.power
set_option maxHeartbeats 1600000 in
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=>f x*g x) (a+b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact k60 hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:= @qa.qx.Rate.mul
set_option maxHeartbeats 1600000 in
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=>f x/exp (b*x)) (a-b):=by
 simpa only [neg_mul,exp_neg,k94,k16] using h.mul (Rate.power (-b))
abbrev _root_.pRg:= @qa.qx.Rate.div
set_option maxHeartbeats 1600000 in
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=>f x^n) (n*a):=by
 induction n with
 | zero=>simpa using Rate.const 1
 | succ n ih =>
  simpa only [pow_succ,Nat.cast_succ,add_mul,k76] using ih.mul h
abbrev _root_.pRf:= @qa.qx.Rate.pow
set_option maxHeartbeats 1600000 in
lemma Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x=>f x+g x) (max a b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between hc
 filter_upwards [h u ((k31 _ _).trans_lt hu),k u ((k32 _ _).trans_lt hu),
  grows (sub_pos.mpr hv) 2] with x hx hy hz
 calc
  _ ≤ |f x| + |g x|:=abs_add_le _ _
  _≤ exp (u*x)+exp (u*x):=k1 hx hy
  _≤ exp (c*x):=by
   rw [←two_mul,show c*x=(c-u)*x+u*x by ring,exp_add]
   exact k62 hz (exp_pos _).le
abbrev _root_.pRi:= @qa.qx.Rate.add
end qa.qx
end
section
open Finset Real Filter
namespace qa.qx
variable {f:ℝ→ℝ} {a b:ℝ}
set_option maxHeartbeats 1600000 in
lemma Rate.subpower (h:Rate f a) (hb:0 < b) :
  ∀ᶠ x in atTop,f x≤ exp (exp (b*x)):=by
 filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b:=b) (by simpa)]
  with x hx hy
 exact hx.trans (exp_le_exp.mpr hy)
end qa.qx
end
section
open Finset Real Filter
namespace qa.qx
open qa.qp qc NumberField
variable {x C δ:ℝ}
def big (δ x:ℝ):=exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
lemma qdK (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
end qa.qx
end
end
section
section
open Finset Real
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
 pos _ _:=inv_pos.mpr (Nat.cast_pos.mpr (k12.mpr h))
 total:=by rw [k101,nsmul_eq_mul,k59 (Nat.cast_ne_zero.mpr (k12.mpr h).ne')]
variable (p:Law Ω) {f g:Ω→ℝ} {X:Ω→α} {x:Ω}
def avg (f:Ω→ℝ):=∑ x∈p.space,p.wt x*f x
def values (X:Ω→α):=p.space.image X
def fiber (X:Ω→α) (i:α):=p.space.filter (fun x=>X x=i)
def mass (X:Ω→α) (i:α):=∑ x∈p.fiber X i,p.wt x
lemma nonempty:p.space.Nonempty:=by
 by_contra! he
 have hh:=p.total
 simp [he] at hh
lemma jD (h : ∀ x∈p.space,f x≤ g x):p.avg f≤ p.avg g:=
 k104 fun x hx=>k61 (h _ hx) (p.pos x hx).le
lemma ji (h : ∀ x∈p.space,f x=g x):p.avg f=p.avg g:=
 k100 rfl fun x hx=>by rw [h _ hx]
lemma qA (r:ℝ):p.avg (fun _=>r)=r:=by rw [avg,←sum_mul,p.total,k76]
lemma qdD {r:ℝ} (h : ∀ x∈p.space,f x≤ r):p.avg f≤ r:=
 (p.jD h).trans_eq (p.qA _)
lemma qbq {r:ℝ} (h : ∀ x∈p.space,r≤ f x):r≤ p.avg f:=
 (p.qA _).symm.trans_le (p.jD h)
lemma qau (h : ∀ x∈p.space,0≤ f x):0≤ p.avg f:=p.qbq h
lemma qP (f g:Ω→ℝ) :
  p.avg (fun x=>f x+g x)=p.avg f+p.avg g:=by simp only [avg,k54,sum_add_distrib]
lemma qat (f:Ω→ℝ) :
  p.avg (fun x=> -f x) = -p.avg f:=by simp only [avg,mul_neg,sum_neg_distrib]
lemma qQ (f g:Ω→ℝ) :
  p.avg (fun x=>f x - g x)=p.avg f - p.avg g:=by simp only [avg,k71,sum_sub_distrib]
lemma jW (r:ℝ) (f:Ω→ℝ) :
  p.avg (fun x=>r*f x)=r*p.avg f:=by
 rw [avg,avg,k72]
 exact k100 rfl fun _ _=>mul_left_comm ..
lemma vz (r:ℝ) (f:Ω→ℝ) :
  p.avg (fun x=>f x/r)=p.avg f/r:=by simp only [avg,←k57,sum_div]
lemma qdF (s:Finset α) (f:Ω→α→ℝ) :
  p.avg (fun x=> ∑ i∈s,f x i) = ∑ i∈s,p.avg (fun x=>f x i):=by
 simp only [avg,k72]
 rw [sum_comm]
lemma qC {i:α} : i∈p.values X ↔ ∃ x∈p.space,X x=i:=k45
lemma jl {i:α} : x∈p.fiber X i ↔ x∈p.space∧X x=i:=k44
lemma qF (X:Ω→α) (hx:x∈p.space):X x∈p.values X:=
 k46 _ hx
lemma qeB (X:Ω→α) (hx:x∈p.space):x∈p.fiber X (X x):=
 k44.mpr ⟨hx,rfl⟩
lemma qS (X:Ω→α) (i:α):0≤ p.mass X i:=
 sum_nonneg fun _ h=>(p.pos _ (p.jl.mp h).1).le
lemma qI {i:α} (hi:i∈p.values X):0 < p.mass X i:=by
 obtain ⟨x,hx,rfl⟩:=p.qC.mp hi
 exact sum_pos (fun _ h=>p.pos _ (p.jl.mp h).1) ⟨x,p.qeB X hx⟩
lemma observed (X:Ω→α) (hx:x∈p.space):0 < p.mass X (X x):=
 p.qI (p.qF X hx)
lemma qdk (X:Ω→α) (f:Ω→ℝ) :
  ∑ i∈p.values X, ∑ x∈p.fiber X i,f x = ∑ x∈p.space,f x:=
 k102 (fun _ hx=>p.qF X hx) f
lemma vK (X:Ω→α) : ∑ i∈p.values X,p.mass X i=1:=
 (p.qdk X p.wt).trans p.total
lemma qaX (X:Ω→α) (f:α→ℝ) :
  p.avg (fun x=>f (X x)) = ∑ i∈p.values X,p.mass X i*f i:=by
 rw [avg,←p.qdk X]
 apply k100 rfl
 intro i _
 rw [mass,sum_mul]
 exact k100 rfl fun x hx=>by rw [(p.jl.mp hx).2]
lemma qgH {s:Finset Ω} (h:s.Nonempty) (X:Ω→α) (i:α) :
  (uniform s h).mass X i=((s.filter fun x=>X x=i).card:ℝ)/s.card:=by
 simp only [mass,fiber,uniform,k101,nsmul_eq_mul,k16]
lemma qfa {B:ℝ} (hB:0 < B) (hf : ∀ x∈p.space,0 < f x)
  (hb:p.avg f≤ B):p.avg (fun x=>log (f x))≤ log B:=by
 have hh:p.avg (fun x=>log (f x)-log B)≤ p.avg (fun x=>f x/B - 1):=by
  apply p.jD
  intro x hx
  rw [←log_div (hf _ hx).ne' hB.ne']
  exact log_le_sub_one_of_pos (k23 (hf _ hx) hB)
 rw [qQ,qA,qQ,qA,vz] at hh
 linarith [(k20 hB).mpr hb]
end Law
end qa
end
section
open Finset Real
namespace qa
variable {Ω α β:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {x:Ω} {i:α} {r:ℝ}
def joint (X:Ω→α) (Y:Ω→β):=fun x=>(X x,Y x)
def ent (X:Ω→α):ℝ:=p.avg (fun x=> -log (p.mass X (X x)))
def cond (X:Ω→α) (Y:Ω→β):ℝ:=p.ent (joint X Y) - p.ent Y
def info (X:Ω→α) (Y:Ω→β):ℝ:=p.ent X+p.ent Y - p.ent (joint X Y)
def jK (X:Ω→α) (Y:Ω→β):=
 ∀ x∈p.space, ∀ y∈p.space,X x=X y→ Y x=Y y
lemma qkP {j:β} (hs:p.fiber X i⊆p.fiber Y j):p.mass X i≤ p.mass Y j:=
 k105 hs (fun _ h _=>(p.pos _ (p.jl.mp h).1).le)
lemma vl (h:p.jK X Y):p.ent Y≤ p.ent X:=by
 apply p.jD
 intro x hx
 apply neg_le_neg
 apply log_le_log (p.observed X hx)
 apply p.qkP
 intro y hy
 obtain ⟨hy,he⟩:=p.jl.mp hy
 exact p.jl.mpr ⟨hy,h y hy x hx he⟩
lemma vk (h : ∀ x∈p.space, ∀ y∈p.space,X x=X y ↔ Y x=Y y) :
  p.ent X=p.ent Y:=
 k29 (p.vl (fun _ ha _ hb=>(h _ ha _ hb).mpr))
  (p.vl (fun _ ha _ hb=>(h _ ha _ hb).mp))
lemma qjb (X:Ω→α) (g:α→β):p.ent (fun x=>g (X x))≤ p.ent X:=
 p.vl fun _ _ _ _ h=>congrArg g h
lemma qes (i:α):p.ent (fun _=>i)=0:=by
 have he:p.mass (fun _=>i) i=1:=by simp [mass,fiber,p.total]
 simp only [ent,he,log_one,neg_zero,qA]
lemma qjc (X:Ω→α):0≤ p.ent X:=
 (p.qes ()).symm.trans_le (p.qjb X fun _=>())
lemma qax (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)=p.ent (joint Y X):=
 p.vk (by simp [joint,and_comm])
lemma chain (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)=p.ent Y+p.cond X Y:=
 by rw [cond,add_sub_cancel]
lemma qig (X:Ω→α) (Y:Ω→β) :
  p.cond X Y=p.avg (fun x=>log (p.mass Y (Y x)) - log (p.mass (joint X Y) (X x,Y x))):=by
 rw [cond,qQ,ent,ent,qat,qat]
 unfold joint
 abel
lemma coding {B:ℝ} {F:α→ℝ} (hB:0 < B)
  (hf : ∀ i∈p.values X,0 < F i) (hb : ∑ i∈p.values X,F i≤ B) :
  p.ent X≤ log B+p.avg (fun x=> -log (F (X x))):=by
 let u (i:α):=F i/p.mass X i
 have hu (i) (hi:i∈p.values X):0 < u i:=k23 (hf _ hi) (p.qI hi)
 have ht:p.avg (fun x=>u (X x))≤ B:=by
  rw [qaX]
  apply k40 _ hb
  exact k104 fun i hi=>k34 (k58 _ (p.qI hi).ne')
 have hv:=p.qfa hB (fun x hx=>hu _ (p.qF _ hx)) ht
 have he:p.avg (fun x=>log (u (X x)))=p.avg (fun x=>log (F (X x)))+p.ent X:=by
  rw [ent,←qP]
  apply p.ji
  intro x hx
  exact log_div (hf _ (p.qF X hx)).ne' (p.observed X hx).ne'
 rw [he] at hv
 rw [qat]
 linarith
lemma qer (X:Ω→α):p.ent X≤ log (p.values X).card:=by
 obtain ⟨x,hx⟩:=p.nonempty
 have hn:0 < ((p.values X).card:ℝ):=Nat.cast_pos.mpr (k12.mpr ⟨_,p.qF _ hx⟩)
 simpa [qA] using p.coding (X:=X) (F:=fun _=>1) hn (by simp) (by simp)
lemma qco (h : ∀ x∈p.space,p.mass X (X x)≤ exp (-r)):r≤ p.ent X:=by
 apply p.qbq
 intro x hx
 exact le_neg.mpr ((log_le_iff_le_exp (p.observed _ hx)).mpr (h _ hx))
end Law
end qa
end
section
open Finset Real
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {i:α}
def after (X:Ω→α) (Y:Ω→β) (j:β):=(p.fiber Y j).image X
lemma qV {j:β} :
  i∈p.after X Y j ↔ ∃ x∈p.space,Y x=j∧X x=i:=by
 simp only [after,k45,jl,and_assoc]
lemma qhc (X:Ω→α) (Y:Ω→β) (j):p.after X Y j⊆p.values X:=
 image_subset_image (filter_subset ..)
lemma qnO {j:β} {k:γ} (h:p.fiber Y j⊆p.fiber Z k) (X:Ω→α) :
  p.after X Y j⊆p.after X Z k:=image_subset_image h
lemma qhb (X:Ω→α) (Y:Ω→β) (j:β) :
  (p.values (joint X Y)).filter (fun a=>a.2=j) =
   (p.after X Y j).image (fun i=>(i,j)):=by
 ext ⟨i,l⟩
 simp only [k44,qC,joint,Prod.mk.injEq,k45,qV]
 aesop
lemma qdo (X:Ω→α) (Y:Ω→β) (j:β) :
  ∑ i∈p.after X Y j,p.mass (joint X Y) (i,j)=p.mass Y j:=by
 simp only [mass]
 have he (i):p.fiber (joint X Y) (i,j)=(p.fiber Y j).filter fun x=>X x=i:=by
  ext x
  simp [joint,fiber,and_comm,and_assoc]
 simp_rw [he]
 exact k102 (fun _ hx=>k46 _ hx) _
lemma qhy (X:Ω→α) (Y:Ω→β) (F:α→β→ℝ) :
  ∑ a∈p.values (joint X Y),F a.1 a.2 =
   ∑ j∈p.values Y, ∑ i∈p.after X Y j,F i j:=by
 have hm : ∀ a∈p.values (joint X Y),Prod.snd a∈p.values Y:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=p.qC.mp ha
  exact p.qF _ hx
 rw [←k102 hm]
 apply k100 rfl
 intro j _
 rw [p.qhb,sum_image (fun i _ l _ h=>(Prod.mk.inj h).1)]
set_option maxHeartbeats 1600000 in
lemma vZ {F:α→β→ℝ} {B:ℝ} (hB:0 < B)
  (hf : ∀ x∈p.space,0 < F (X x) (Y x))
  (hb : ∀ j∈p.values Y, ∑ i∈p.after X Y j,F i j≤ B) :
  p.cond X Y≤ log B+p.avg (fun x=> -log (F (X x) (Y x))):=by
 let G (a:α × β):=F a.1 a.2*p.mass Y a.2
 have hg : ∑ a∈p.values (joint X Y),G a≤ B:=by
  unfold G
  rw [p.qhy X Y (fun i j=>F i j*p.mass Y j)]
  apply k40 _ (show ∑ j∈p.values Y,B*p.mass Y j=B by
   rw [←k72,p.vK,k68]).le
  apply k104
  intro j hj
  rw [←sum_mul]
  exact k62 (hb j hj) (p.qS _ _)
 have ht (a) (ha:a∈p.values (joint X Y)):0 < G a:=by
  obtain ⟨x,hx,rfl⟩:=p.qC.mp ha
  exact k69 (hf x hx) (p.observed _ hx)
 have he:p.avg (fun x=> -log (G (joint X Y x))) =
   p.avg (fun x=> -log (F (X x) (Y x)))+p.ent Y:=by
  rw [ent,←qP]
  apply p.ji
  intro x hx
  simp only [G,joint,log_mul (hf _ hx).ne' (p.observed Y hx).ne',neg_add]
 have hu:=p.coding hB ht hg
 rw [he] at hu
 unfold cond
 linarith
lemma qdY {B:ℝ} (hB:0 < B)
  (hb : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ B) :
  p.cond X Y≤ log B:=by
 simpa [qA] using p.vZ (X:=X) (Y:=Y) (F:=fun _ _=>1)
  hB (by simp) (fun j hj=>by simpa using hb j hj)
lemma qij (X:Ω→α) (Y:Ω→β):p.cond X Y≤ p.ent X:=by
 have ht (j) (_:j∈p.values Y) : ∑ i∈p.after X Y j,p.mass X i≤1:=
  (k105 (p.qhc _ _ _) (fun _ _ _=>p.qS _ _)).trans_eq
   (p.vK X)
 simpa [ent] using p.vZ (X:=X) (Y:=Y) (F:=fun i _=>p.mass X i)
  zero_lt_one (fun _ hx=>p.observed _ hx) ht
lemma subadd (X:Ω→α) (Y:Ω→β):p.ent (joint X Y)≤ p.ent X+p.ent Y:=
 sub_le_iff_le_add.mp (p.qij _ _)
lemma qkc (X:Ω→α) (Y:Ω→β):0≤ p.info X Y:=
 k97.mpr (p.subadd ..)
lemma qeQ (X:Ω→α) (Y:Ω→β):p.info X Y=p.info Y X:=by
 rw [info,info,p.qax,k0]
set_option maxHeartbeats 1600000 in
lemma jE (X:Ω→α) (h:p.jK Y Z):p.cond X Y≤ p.cond X Z:=by
 obtain ⟨g,hg⟩ : ∃ g:β→γ, ∀ x∈p.space,Z x=g (Y x):=by
  obtain ⟨x,hx⟩:=p.nonempty
  have:Nonempty Ω:=⟨x⟩
  choose! f hf he using fun i hi=>(p.qC (X:=Y) (i:=i)).mp hi
  exact ⟨fun i=>Z (f i),fun y hy =>
   h y hy _ (hf _ (p.qF Y hy)) (he _ (p.qF Y hy)).symm⟩
 let F (i:α) (j:β):=p.mass (joint X Z) (i,g j)/p.mass Z (g j)
 have hf (x) (hx:x∈p.space):0 < F (X x) (Y x):=by
  unfold F
  rw [←hg _ hx]
  exact k23 (p.observed (joint X Z) hx) (p.observed Z hx)
 have ht (j) (hj:j∈p.values Y) : ∑ i∈p.after X Y j,F i j≤1:=by
  obtain ⟨x,hx,rfl⟩:=p.qC.mp hj
  unfold F
  rw [←sum_div,←hg _ hx,k20 (p.observed Z hx),←p.qdo X Z (Z x)]
  have hs:p.fiber Y (Y x)⊆p.fiber Z (Z x):=by
   intro y hy
   obtain ⟨hy,he⟩:=p.jl.mp hy
   exact p.jl.mpr ⟨hy,h _ hy _ hx he⟩
  exact k105 (p.qnO hs X) (fun _ _ _=>p.qS _ _)
 apply (p.vZ zero_lt_one hf ht).trans_eq
 rw [log_one,zero_add,p.qig]
 apply p.ji
 intro x hx
 unfold F
 rw [←hg _ hx,log_div (show p.mass (joint X Z) (X x,Z x)≠0 from (p.observed (joint X Z) hx).ne') (p.observed Z hx).ne',neg_sub]
end Law
end qa
end
section
open Finset Real
namespace qa
variable {Ω α β γ δ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {W:Ω→δ} {x:Ω} {i:α} {r:ℝ}
lemma qbn (X:Ω→α) (Y:Ω→β):p.info X Y=p.ent X - p.cond X Y:=by
 unfold info cond
 abel
lemma qka (h:p.jK X Z) (h':p.jK Y W) :
  p.info Z W≤ p.info X Y:=by
 calc
  _≤ p.info Z Y:=by
   rw [p.qbn,p.qbn]
   exact sub_le_sub_left (p.jE _ h') _
  _≤_:=by
   rw [p.qeQ,p.qeQ X,p.qbn,p.qbn]
   exact sub_le_sub_left (p.jE _ h) _
lemma qih (X:Ω→α) (h:p.jK Y Z) (h':p.jK Z Y) :
  p.cond X Y=p.cond X Z:=k29 (p.jE X h) (p.jE X h')
lemma qbj {s:Finset α} (h : ∀ x∈p.space,X x∈s):p.ent X≤ log s.card:=by
 obtain ⟨x,hx⟩:=p.nonempty
 apply (p.qer _).trans
 apply log_le_log (Nat.cast_pos.mpr (k12.mpr ⟨_,p.qF X hx⟩))
 apply Nat.cast_le.mpr (k11 _)
 intro i hi
 obtain ⟨x,hx,rfl⟩:=p.qC.mp hi
 exact h _ hx
lemma qet (h : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ exp r) :
  p.ent X≤ p.ent Y+r:=by
 have hu:=p.vl (Y:=X) (X:=joint X Y) fun _ _ _ _ e=>congrArg Prod.fst e
 rw [p.chain] at hu
 exact hu.trans (k1 k38 ((p.qdY (exp_pos _) h).trans_eq (log_exp _)))
lemma qcq {s:Finset Ω} (hs:s.Nonempty) :
  (uniform s hs).ent id=log s.card:=by
 have hh : ∀ x∈(uniform s hs).space, -log ((uniform s hs).mass id (id x))=log s.card:=by
  intro x hx
  have he:s.filter (fun y=>id y=id x) = {x}:=by
   exact filter_eq' _ _ |>.trans (if_pos (show x∈s from hx))
  rw [qgH,he,card_singleton,Nat.cast_one,k74,log_inv,neg_neg]
 exact ((uniform s hs).ji hh).trans ((uniform s hs).qA _)
lemma qjK {s:Finset Ω} (hs:s.Nonempty) (X:Ω→α)
  (h : ∀ i,((s.filter fun x=>X x=i).card:ℝ)≤ exp r) :
  log s.card - r≤(uniform s hs).ent X:=by
 apply (uniform s hs).qco
 intro x hx
 rw [qgH,neg_sub,exp_sub,exp_log (Nat.cast_pos.mpr (k12.mpr hs))]
 exact k18 (h _) (Nat.cast_nonneg _)
end Law
end qa
end
section
open Finset Real
namespace qa.Scale
open qc
variable {z:qe}
open Law
lemma qdz {α:Type*} {t:Finset α} {p:α→ Prop}
  {d₁ d₂:DecidablePred p} {b:ℝ} (h:((@Finset.filter _ p d₁ t).card:ℝ)≤ b) :
  ((@Finset.filter _ p d₂ t).card:ℝ)≤ b:=by
 rw [Subsingleton.elim d₂ d₁]
 exact h
namespace qv
def source (z:qe):=z.1.1
def target (z:qe):=z.2.1
end qv
open qv
end qa.Scale
end
end
section
section
open Finset Real
namespace qa.Scale
open Law qc
namespace Mesh
variable {Ω α β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {u v:ι→ℝ} {t s b r a:ℝ} {m:ℕ}
def bin (t a:ℝ) (x:ι→ℝ) (i:ι):=⌊exp t*x i+a⌋
omit [Fintype ι] in
lemma gap (u v:ι→ℝ) (i:ι) (t a:ℝ) :
  |((bin t a u i - bin t a v i:ℤ):ℝ)| ≤ exp t * |u i - v i| + 1:=by
 simp only [bin,Int.cast_sub]
 have hh : |exp t*u i - exp t*v i| = exp t * |u i - v i|:=by
  rw [←k71,abs_mul,abs_of_pos (exp_pos _)]
 rw [←hh,abs_le]
 constructor <;> linarith [Int.floor_le (exp t*u i+a),Int.lt_floor_add_one (exp t*u i+a),
  Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a),
  k26 (exp t*u i-exp t*v i),neg_le_abs (exp t*u i-exp t*v i)]
omit [Fintype ι] in
lemma vN (h:bin t a u=bin t a v) (i:ι) :
  exp t * |u i - v i| ≤ 1:=by
 have he : ⌊exp t*u i+a⌋ = ⌊exp t*v i+a⌋:=congrFun h i
 have h₁:=Int.floor_le (exp t*u i+a)
 have h₂:=Int.lt_floor_add_one (exp t*u i+a)
 rw [he] at h₁ h₂
 rw [←abs_of_pos (exp_pos t),←abs_mul,abs_le]
 constructor <;> linarith [Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a)]
lemma cardinal {A:Finset (ι→ℤ)} (hr:0≤ r)
  (h : ∀ x∈A, ∀ y∈A, ∀ i, |((x i-y i:ℤ):ℝ)| ≤ exp r+1) :
  (A.card:ℝ)≤ exp (Fintype.card ι*(r+10)):=by
 let m:= ⌈exp r+1⌉₊
 have hm:2*(m:ℝ)+1≤ exp (r+10):=by
  rw [exp_add]
  have he:7≤ exp 10:=by linarith [k6 10]
  unfold m
  linarith [Nat.ceil_lt_add_one (by positivity:0≤ exp r+1),
   one_le_exp hr,k61 he (exp_pos r).le]
 rw [exp_nat_mul]
 apply k40 _ (k78 (by positivity) hm (Fintype.card ι))
 exact qjS (fun x hx y hy i=>(h x hx y hy i).trans (Nat.le_ceil _))
lemma bound (hr:0≤ r)
  (hx : ∀ x∈p.space, ∀ y∈p.space, ∀ i,exp t * |X x i-X y i| ≤ exp r) (a:ℝ) :
  p.ent (bin t a ∘ X)≤ Fintype.card ι*(r+10):=by
 have hh:((p.values (bin t a ∘ X)).card:ℝ)≤ exp (Fintype.card ι*(r+10)):=by
  apply cardinal hr
  intro i hi j hj k
  obtain ⟨x,hx',rfl⟩:=p.qC.mp hi
  obtain ⟨y,hy',rfl⟩:=p.qC.mp hj
  exact (gap ..).trans (k1 (hx x hx' y hy' k) k38)
 obtain ⟨x,hx⟩:=p.nonempty
 exact (p.qer _).trans ((log_le_iff_le_exp
  (Nat.cast_pos.mpr (k12.mpr ⟨_,p.qF _ hx⟩))).mpr hh)
lemma change (p:Law Ω) (X:Ω→ι→ℝ) (ht:t≤ s) (a b:ℝ) :
  p.ent (bin t a ∘ X)≤ p.ent (bin s b ∘ X)+Fintype.card ι*(0+10:ℝ):=by
 apply p.qet
 intro j _
 apply cardinal k38
 intro i hi l hl k
 obtain ⟨x,_,hx,rfl⟩:=p.qV.mp hi
 obtain ⟨y,_,hy,rfl⟩:=p.qV.mp hl
 have he:bin s b (X x)=bin s b (X y):=hx.trans hy.symm
 rw [exp_zero]
 exact (gap ..).trans (k1 ((k62
  (exp_le_exp.mpr ht) (abs_nonneg _)).trans (vN he k)) k38)
set_option maxHeartbeats 1600000 in
lemma qiR (p:Law Ω) (V:Ω→β) (D:ℕ→Ω→α)
  (hm:0 < m)
  (hh:m*r≤ p.ent (D m) - p.ent (D 0) - p.ent V) :
  ∃ i < m,r≤ p.cond (D (i+1)) (joint (D i) V):=by
 have ht : ∑ _i∈range m,r ≤ ∑ i∈range m,p.cond (D (i+1)) (joint (D i) V):=by
  rw [k101,k14,nsmul_eq_mul]
  apply hh.trans
  have he:p.ent (D m)≤ p.ent (joint (D m) V):=
   p.vl fun _ _ _ _ h=>congrArg Prod.fst h
  apply k40 _ (show ∑ i∈range m,(p.ent (joint (D (i+1)) V) -
     p.ent (joint (D i) V))≤_ from ?_)
  ·rw [sum_range_sub (fun i=>p.ent (joint (D i) V))]
   linarith [p.subadd (D 0) V]
  apply k104
  intro i _
  rw [Law.cond]
  apply sub_le_sub_right
  apply p.vl
  exact fun _ _ _ _ e=>Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
 obtain ⟨i,hi,hv⟩:=exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') ht
 exact ⟨i,k51.mp hi,hv⟩
end Mesh
end qa.Scale
end
section
open Finset Real
namespace qa.Scale
open Law qc
namespace Mesh
variable {Ω α ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {u:ι→ℝ} {t s b ρ w a:ℝ} {N:ℕ}
def edge (ρ x:ℝ):Prop:= ∃ z:ℤ, |x-z| < ρ
def nearEdge (ρ t a:ℝ) (u:ι→ℝ):Prop:= ∃ i,edge ρ (exp t*u i+a)
set_option maxHeartbeats 1600000 in
lemma qiQ (hρ:0≤ρ) (hN:2*ρ*N≤1) (x:ℝ) :
  ((range N).filter fun i:ℕ=>edge ρ (x+2*ρ*i)).card≤1:=by
 have hn {i j:ℕ} (hi:i < j) (hj:j < N) :
   2*ρ≤2*ρ*j - 2*ρ*i∧2*ρ*j - 2*ρ*i≤1 - 2*ρ:=by
  have h₁:(i:ℝ)+1≤ j:=by exact_mod_cast hi
  have h₂:(j:ℝ)+1≤ N:=by exact_mod_cast hj
  constructor <;> nlinarith [k67 hρ (Nat.cast_nonneg (α:=ℝ) i)]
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
 obtain ⟨hi,he₁⟩:=k44.mp hi
 obtain ⟨hj,he₂⟩:=k44.mp hj
 exact k29 (k37 fun h=>he h (k51.mp hi) he₂ he₁)
  (k37 fun h=>he h (k51.mp hj) he₁ he₂)
lemma qho (hρ:0≤ρ) (hN:2*ρ*N≤1) (t:ℝ) (u:ι→ℝ) :
  ∑ j∈range N,(if nearEdge ρ t (2*ρ*j) u then (1:ℝ) else 0)≤ Fintype.card ι:=by
 rw [sum_boole]
 apply Nat.cast_le.mpr
 let B:=fun i=>(range N).filter fun j:ℕ=>edge ρ (exp t*u i+2*ρ*j)
 apply k40 (b:=(univ.biUnion B).card)
 ·apply k11
  intro j hj
  obtain ⟨hj,i,he⟩:=k44.mp hj
  exact k42.mpr ⟨i,mem_univ _,k44.mpr ⟨hj,he⟩⟩
 apply card_biUnion_le.trans
 simpa [B] using (k104 (s:=univ) (fun i _=>qiQ hρ hN (exp t*u i)))
lemma shift (p:Law Ω) (X:Ω→ι→ℝ) (hρ:0≤ρ)
  (hn:0 < N) (hN:2*ρ*N≤1) (t:ℝ) :
  ∃ a:ℝ,0≤ a∧a≤1 ∧
  p.avg (fun x=>if nearEdge ρ t a (X x) then 1 else 0)≤ Fintype.card ι/(N:ℝ):=by
 have hh:=p.qdD (f:=fun x=> ∑ j∈range N,
  (if nearEdge ρ t (2*ρ*j) (X x) then (1:ℝ) else 0)) (fun x _=>qho hρ hN t (X x))
 rw [p.qdF] at hh
 have he:(Fintype.card ι:ℝ) = ∑ _j∈range N,(Fintype.card ι:ℝ)/(N:ℝ):=by
  rw [k101,nsmul_eq_mul,k14,k58 _ (Nat.cast_ne_zero.mpr hn.ne')]
 obtain ⟨j,hj,hj'⟩:=exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') (hh.trans_eq he)
 exact ⟨_,by positivity,(k61 (Nat.cast_le.mpr (k51.mp hj).le)
  (by positivity:0≤2*ρ)).trans hN,hj'⟩
end Mesh
end qa.Scale
end
section
open Finset Real
namespace qa.Scale
open Law qc
namespace Mesh
variable {Ω β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {t b r w T a q C:ℝ} {m N:ℕ}
set_option maxHeartbeats 1600000 in
lemma spare (h:Large N q C) (ht:level q 400≤ T)
  (hd:r≤ level q 2) :
  r*(level q 30+20+T/level q 100)+4*(T/level q 60)+1001*q +
   level q 40≤ T/level q 30:=by
 have hp:=(qz ..).trans_le ht
 have h₁:level q 40≤ T/level q 60:=by
  rw [k30 (qz ..),←qcB]
  exact (h.jH (by norm_num)).trans ht
 have h₂:r*(level q 30+20)≤ T/level q 60:=by
  apply k40 _ h₁
  apply (k60 hd (show level q 30+20≤ level q 31 by
   linarith [h.step (show (30:ℝ)+1≤31 by norm_num),h.tall (show (1:ℝ)≤30 by norm_num)])
   (by linarith [qz q 30]) (qz ..).le).trans
  rw [←qcB]
  exact h.jH (by norm_num)
 have h₃:r*(T/level q 100)≤ T/level q 60:=by
  rw [←k57,div_le_div_iff₀ (qz ..) (qz ..)]
  rw [k56 r,k55]
  apply k61 _ hp.le
  apply (k62 hd (qz ..).le).trans
  rw [←qcB]
  exact h.jH (by norm_num)
 have h₄:1001*q≤ level q 40:=by
  linarith [h.qbr (show (1:ℝ)≤40 by norm_num),h.ge]
 have h₅:8*(T/level q 60)≤ T/level q 30:=by
  rw [←k57,div_le_div_iff₀ (qz ..) (qz ..),k56 8,k55]
  apply k61 _ hp.le
  linarith [h.step (show (30:ℝ)+1≤60 by norm_num),qz q 30]
 linarith
lemma steps (h:Large N q C) (ht:level q 400≤ T)
  (hd:r≤ level q 2) (hr:0≤ r) :
  (⌈T/level q 30⌉₊:ℝ)*(r*level q 30-1) ≤
   (r*T - 4*(T/level q 60) - 1001*q - r*10) -
     r*(T/level q 100+10) - level q 40:=by
 have hp:=(qz ..).trans_le ht
 have hh:=Nat.ceil_lt_add_one (k22 hp.le (qz q 30).le)
 have hv:=k62 hh.le (qz q 30).le
 rw [add_mul,k21 _ (qz ..).ne',k76] at hv
 linarith [spare h ht hd,k61 hv hr,Nat.le_ceil (T/level q 30)]
set_option maxHeartbeats 1600000 in
lemma shifts (p:Law Ω) (X:Ω→ι→ℝ) (h:Large N q C)
  (hd:(Fintype.card ι:ℝ)≤ level q 2) (t:ℝ) :
  ∃ a:ℝ,0≤ a∧a≤1 ∧
   p.avg (fun x=>if nearEdge (exp (-level q 30/4)) t a (X x) then 1 else 0)
     ≤ exp (-level q 30/8):=by
 let m:= ⌈exp (level q 30/6)⌉₊
 have hm:0 < m:=Nat.ceil_pos.mpr (exp_pos _)
 have hv:=h.tall (show (1:ℝ)≤30 by norm_num)
 have hu:2*exp (-level q 30/4)*m≤1:=by
  apply k40 _ exp_zero.le
  have he:Cap (m:ℝ) (level q 30/6+1):=
   (Cap.unit _).ceil (by linarith)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith
 obtain ⟨a,ha,ha',ht⟩:=shift p X (exp_pos _).le hm hu t
 refine ⟨a,ha,ha',ht.trans ?_⟩
 rw [k19 (Nat.cast_pos.mpr hm)]
 apply hd.trans
 apply k40 _ (k61 (Nat.le_ceil (exp (level q 30/6))) (exp_pos _).le)
 rw [←exp_add,show level q 2=exp (2*q/10000) from rfl,exp_le_exp]
 linarith [h.qbr (show (1:ℝ)≤30 by norm_num),h.ge]
def qgT (p:Law Ω) (X:Ω→ι→ℝ) (V:Ω→β)
  (T w t a b:ℝ):Prop:=
 0≤ t∧t < T∧0≤ a∧a≤1∧0≤ b∧b≤1 ∧
 p.avg (fun x=>if nearEdge (exp (-w/4)) t a (X x) then 1 else 0)≤ exp (-w/8) ∧
 Fintype.card ι*w - 1≤ p.cond (bin (t+w) b ∘ X) (joint (bin t a ∘ X) V)
end Mesh
end qa.Scale
end
section
open Finset Real
namespace qa.Scale
open Law qc
namespace Mesh
variable {Ω β ι:Type*} [Fintype ι] {p:Law Ω} {X:Ω→ι→ℝ} {V:Ω→β} {t s b w T a q C:ℝ} {m N:ℕ}
set_option maxHeartbeats 1600000 in
lemma qhO (h:Large N q C) (hT:level q 400≤ T)
  (hd:(Fintype.card ι:ℝ)≤ level q 2)
  (hx : ∀ x∈p.space, ∀ y∈p.space, ∀ i, |X x i-X y i| ≤ exp (T/level q 100))
  (hv:p.ent V≤ level q 40)
  (hl:Fintype.card ι*T - 4*(T/level q 60) - 1001*q≤ p.ent (bin T 0 ∘ X)) :
  ∃ t a b,qgT p X V T (level q 30) t a b:=by
 let w:=level q 30
 have hw:0 < w:=qz ..
 have ht:=(qz ..).trans_le hT
 let m:= ⌈T/w⌉₊
 have hm:0 < m:=Nat.ceil_pos.mpr (k23 ht hw)
 choose a h₁ h₂ he using fun j:ℕ=>shifts p X h hd (j*w)
 let D:=fun j:ℕ=>bin (j*w) (a j) ∘ X
 have hb:p.ent (D 0)≤ Fintype.card ι*(T/level q 100+10):=by
  apply bound (k22 ht.le (qz ..).le)
  intro x hx' y hy' i
  rw [Nat.cast_zero,zero_mul,exp_zero,k76]
  exact hx _ hx' _ hy' _
 have hh:=change p X (t:=T) (s:=m*w)
  ((k19 hw).mp (Nat.le_ceil _)) 0 (a m)
 have he':Fintype.card ι*T - 4*(T/level q 60) - 1001*q -
   Fintype.card ι*10≤ p.ent (D m):=by
  rw [zero_add] at hh
  exact sub_le_iff_le_add.mpr (hl.trans hh)
 have hk:(m:ℝ)*(Fintype.card ι*w - 1)≤ p.ent (D m) - p.ent (D 0) - p.ent V:=
  (steps h hT hd (Nat.cast_nonneg _)).trans (sub_le_sub (sub_le_sub he' hb) hv)
 obtain ⟨i,hi,hi'⟩:=qiR p V D hm hk
 refine ⟨i*w,a i,a (i+1),k67 (Nat.cast_nonneg _) hw.le,
  (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hi),h₁ _,h₂ _,h₁ _,h₂ _,he i,?_⟩
 unfold D at hi'
 rw [Nat.cast_add,Nat.cast_one,add_mul,k76] at hi'
 exact hi'
end Mesh
open Mesh
end qa.Scale
end
end
section
section
open Finset Real
namespace qa.qc
variable {P:Finset ℂ} {A:Finset qc} {F:Finset qr} {H C b v:ℝ} {N:ℕ} {g:qc} {u:qr→ℝ}
set_option maxHeartbeats 1600000 in
lemma qn.indicator (h:qn C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qD P H g)
  (hf:F⊆P ×ˢ P) :
  (∑ g∈A,pop F g^2)≤64*C*L P.card*((√F.card)^3+P.card^3/H):=by
 have hs:=h.selected hc hh ha (I:={()}) (fun _=>F)
  (fun _ _=>hf) (fun _=>()) (by simp)
 rw [sum_singleton] at hs
 apply hs.trans
 have hH:0 < H:=by linarith
 have hL:=qaD (show (1:ℝ)≤ P.card by exact_mod_cast hn)
 have hL':0≤ L P.card:=by linarith
 have hp:=Nat.cast_le (α:=ℝ) |>.mpr (k11 hf)
 rw [k13,Nat.cast_mul] at hp
 have hu:=k61 hp
  (by positivity:0≤32*C*L P.card*(P.card/H))
 have hv:=k62 hL (by positivity:0≤8*C*P.card^3/H)
 rw [pow_succ (√(F.card:ℝ)) 2,Real.sq_sqrt (by positivity)]
 simp only [k16] at hu hv ⊢
 linarith only [hu,hv,show 0≤ C*L P.card*P.card^3*H⁻¹ by positivity,
  show 0≤ C*L P.card*F.card*√F.card by positivity]
def fourth (P:Finset ℂ) (u:qr→ℝ):=∑ a∈P ×ˢ P,(u a)^4
def above (P:Finset ℂ) (u:qr→ℝ) (v:ℝ):=
 (P ×ˢ P).filter fun a=>v≤ u a
lemma qfD (hf:F⊆P ×ˢ P) (hv:0≤ v) (hu : ∀ a∈F,v≤ u a) :
  v^6*(√F.card)^3≤(√(fourth P u))^3:=by
 have hl:v^2*√F.card ≤ √(fourth P u):=by
  apply le_sqrt_of_sq_le
  rw [k70,k92 (by positivity),k56,←nsmul_eq_mul,←k101]
  apply k40 _ (k105 (f:=fun a=>(u a)^4) hf
   (fun _ _ _=>by positivity))
  apply k104
  intro a ha
  rw [←k80]
  exact k78 hv (hu a ha) 4
 simpa only [k70,←k80] using k78 (by positivity) hl 3
lemma qjE (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a)
  (hh:exp (6*(N:ℝ))≤ H) (hv:v≤ b*exp N) (hp:0≤ v) :
  v^6*(P.card^3/H)≤(√(fourth P u))^3:=by
 have hH:=(exp_pos ..).trans_le hh
 apply k40 _ (qfD Subset.rfl hb.le hu)
 rw [k13,Nat.cast_mul,←sq,sqrt_sq (by positivity)]
 calc
  _≤(b*exp N)^6*(P.card^3/H):=by gcongr
  _=b^6*P.card^3*(exp (6*(N:ℝ))/H):=by
   rw [k70,←exp_nat_mul]; push_cast; ring
  _≤ b^6*(P.card:ℝ)^3*1:=by
   exact k61 (div_le_one_of_le₀ hh hH.le) (by positivity)
  _=_:=k68 _
lemma qn.layer (h:qn C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qD P H g)
  (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a)
  (he:exp (6*(N:ℝ))≤ H) (hv:v≤ b*exp N) (hp:0≤ v) :
  (∑ g∈A,((3*v)^3*pop (above P u v) g)^2) ≤
   10^5*C*L P.card*(√(fourth P u))^3:=by
 have hs:above P u v⊆P ×ˢ P:=filter_subset ..
 have hl:=qbs P.card
 have hu':=qfD hs hp (u:=u) (fun _ ha=>(k44.mp ha).2)
 have hv':=qjE hb hu he hv hp
 simp_rw [k70 ((3*v)^3)]
 rw [←k72]
 apply (k61 (h.indicator hc hh hn ha hs) (k90 _)).trans
 linarith only [k61 hu' (show 0≤ C*L P.card by positivity),
  k61 hv' (show 0≤ C*L P.card by positivity),
  show 0≤ C*L P.card*(√(fourth P u))^3 by positivity]
end qa.qc
end
section
open Finset Real
namespace qa.qc
variable {P:Finset ℂ} {A:Finset qc} {F:Finset qr} {H C b v:ℝ} {N:ℕ} {g:qc} {u:qr→ℝ}
lemma qjp (hb:0 < b) (hl:b≤ v) (hu:v≤ b*exp N) :
  ∃ i∈range (N+1),b*exp (i:ℝ)≤ v∧v≤3*(b*exp (i:ℝ)):=by
 induction N with
 | zero =>
  simp only [Nat.cast_zero,exp_zero,k68] at hu
  exact ⟨0,by simp,by simpa,by simp; linarith⟩
 | succ N ih =>
  by_cases he:v≤ b*exp N
  ·obtain ⟨i,hi,h⟩:=ih he
   exact ⟨i,range_mono (by omega:N+1≤ N+1+1) hi,h⟩
  refine ⟨N,k51.mpr (by omega),k36 he,hu.trans ?_⟩
  rw [Nat.cast_succ,exp_add,←k55,k56 (3:ℝ)]
  gcongr
  linarith [Real.exp_one_lt_d9]
def cubic (P:Finset ℂ) (u:qr→ℝ) (g:qc):=
 ∑ a∈jx (P ×ˢ P) g,(u a)^3
set_option maxHeartbeats 1600000 in
lemma qiy (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a∧u a≤ b*exp N)
  (g:qc) :
  cubic P u g ≤ ∑ i∈range (N+1),
   (3*(b*exp (i:ℝ)))^3*pop (above P u (b*exp i)) g:=by
 let F:=jx (P ×ˢ P) g
 let V:=fun i:ℕ=>b*exp (i:ℝ)
 let d:=fun (i:ℕ) (a:qr)=>if V i≤ u a then (3*V i)^3 else 0
 calc
  cubic P u g ≤ ∑ a∈F, ∑ i∈range (N+1),d i a:=by
   apply k104
   intro a ha
   obtain ⟨hl,hr⟩:=hu a (qM.mp ha).1
   obtain ⟨i,hi,hv,hv'⟩:=qjp hb hl hr
   apply k40 _ (single_le_sum (f:=fun j=>d j a) ?_ hi)
   ·rw [show d i a=(3*V i)^3 from if_pos hv]
    exact k78 (hb.le.trans hl) hv' 3
   intro j _
   unfold d V
   split <;> positivity
  _=_:=by
   rw [sum_comm]
   apply k100 rfl
   intro i _
   unfold d
   rw [←sum_filter,k101,nsmul_eq_mul,k56]
   have he:F.filter (fun a=>V i≤ u a)=jx (above P u (V i)) g:=by
     ext a
     simp only [F,above,jx,k44]
     tauto
   rw [he]
   rfl
def fee (n N:ℕ) (C:ℝ):=((N:ℝ)+1)^2*10^5*C*L n
set_option maxHeartbeats 1600000 in
lemma qn.weighted (h:qn C) (hc:0≤ C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ g∈A,qD P H g)
  (hb:0 < b) (hu : ∀ a∈P ×ˢ P,b≤ u a∧u a≤ b*exp N)
  (he:exp (6*(N:ℝ))≤ H) :
  (∑ g∈A,cubic P u g^2)≤ fee P.card N C*(√(fourth P u))^3:=by
 let d:=fun (g:qc) (i:ℕ) =>
  (3*(b*exp (i:ℝ)))^3*pop (above P u (b*exp i)) g
 have ht (g:qc):0≤ cubic P u g:=by
  apply sum_nonneg
  exact fun a ha=>k82 (hb.le.trans (hu a (qM.mp ha).1).1) _
 calc
  _ ≤ ∑ g∈A,(((range (N+1)).card:ℝ) * ∑ i∈range (N+1),d g i^2):=
   k104 fun g _ =>
     (k78 (ht g) (qiy hb hu g) 2).trans sq_sum_le_card_mul_sum_sq
  _=((N:ℝ)+1) * ∑ i∈range (N+1), ∑ g∈A,d g i^2:=by
   rw [←k72,k14,Nat.cast_add,Nat.cast_one,sum_comm]
  _≤((N:ℝ)+1) * ∑ _i∈range (N+1),
     10^5*C*L P.card*(√(fourth P u))^3:=by
   apply k61 _ (by positivity)
   apply k104
   intro i hi
   exact h.layer hc hh hn ha hb (fun _ ha=>(hu _ ha).1) he
     (k61 (exp_monotone
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (k51.mp hi)))) hb.le) (by positivity)
  _=_:=by
   rw [k101,nsmul_eq_mul,k14,Nat.cast_add,Nat.cast_one,fee]
   ring
end qa.qc
end
section
open Finset Real
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {i:α}
lemma code {B:ℝ} {F:α→ℝ} (hB:0 < B)
  (hf : ∀ i∈p.values X,0 < F i) (hb : ∑ i∈p.values X,F i≤ B) :
  p.ent X+p.avg (fun x=>log (F (X x)))≤ log B:=by
 have h:=p.coding hB hf hb
 rw [qat] at h
 linarith
set_option maxHeartbeats 1600000 in
lemma subcode {F:α→β→ℝ} {K:β→ℝ}
  (hf : ∀ x∈p.space,0 < F (X x) (Y x))
  (hb : ∀ j∈p.values Y, ∑ i∈p.after X Y j,F i j≤ K j) :
  p.cond X Y+p.avg (fun x=>log (F (X x) (Y x))) ≤
   p.avg (fun x=>log (K (Y x))):=by
 have hk (j) (hj:j∈p.values Y):0 < K j:=by
  obtain ⟨x,hx,rfl⟩:=p.qC.mp hj
  have hv (i) (hi:i∈p.after X Y (Y x)):0 < F i (Y x):=by
   obtain ⟨y,hy,he,rfl⟩:=p.qV.mp hi
   rw [←he]
   exact hf y hy
  exact (sum_pos hv ⟨X x,p.qV.mpr ⟨_,hx,rfl,rfl⟩⟩).trans_le (hb _ hj)
 have h:=p.vZ (X:=X) (Y:=Y) (F:=fun i j=>F i j/K j) zero_lt_one
  (fun x hx=>k23 (hf _ hx) (hk _ (p.qF _ hx)))
  (fun j hj=>by rw [←sum_div]; exact (k20 (hk _ hj)).mpr (hb _ hj))
 have he:p.avg (fun x=> -log (F (X x) (Y x)/K (Y x))) =
   p.avg (fun x=>log (K (Y x))) - p.avg (fun x=>log (F (X x) (Y x))):=by
  rw [←qQ]
  apply p.ji
  intro x hx
  rw [log_div (hf _ hx).ne' (hk _ (p.qF _ hx)).ne']
  abel
 rw [log_one,zero_add,he] at h
 linarith
lemma qik {F:β→ℝ}
  (hf : ∀ j∈p.values Y,((p.after X Y j).card:ℝ)≤ F j) :
  p.cond X Y≤ p.avg (fun x=>log (F (Y x))):=by
 simpa only [log_one,qA,k9] using
  p.subcode (X:=X) (Y:=Y) (F:=fun _ _=>1) (K:=F) (by simp)
   (by intro j hj; simpa using hf _ hj)
lemma qea (X:Ω→α) (Y:Ω→β) (Z:Ω→γ) :
  p.cond X (joint Y Z)+p.cond Z Y=p.cond X Y+p.cond Z (joint X Y):=by
 have h:=p.vk (X:=joint X (joint Y Z)) (Y:=joint Z (joint X Y))
  (by simp only [joint,Prod.mk.injEq]; tauto)
 unfold cond
 rw [p.qax Y Z] at *
 linarith
lemma qle {F:α→β→γ→ℝ} {M:β→γ→ℝ}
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
  (fun x hx=>k83 (hm _ hx) _) hs
 simp only [log_pow,Nat.cast_ofNat,jW] at h₂
 simp only [joint] at h₁ ⊢
 linarith
end Law
end qa
end
section
open Finset Real
namespace qa.qc
open Law
variable {Ω ι:Type*} {P:Finset ℂ} {H C b B:ℝ} {N:ℕ} {p:Law Ω} {G:Ω→ qc} {X:Ω→ qr} {I:Ω→ι} {u:ι→ qr→ℝ}
lemma qgv (hn:0 < P.card) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (i) (hi:i∈p.values I):0 < fourth P (u i):=by
 have h:=k12.mp hn
 exact sum_pos (fun _ ha=>k83 (hb.trans_le (hu i hi _ ha).1) _)
  (h.product h)
lemma qnP (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈jx (P ×ˢ P) (G x))
  (j) (hj:j∈p.values (joint G I)) :
  ∑ a∈p.after X (joint G I) j,(u j.2 a)^3≤ cubic P (u j.2) j.1:=by
 have hi:j.2∈p.values I:=by
  obtain ⟨x,hx,rfl⟩:=p.qC.mp hj
  exact p.qF _ hx
 apply k105 _ (fun a ha _ =>
  k82 (hb.le.trans (hu _ hi _ (qM.mp ha).1).1) _)
 intro a ha
 obtain ⟨x,hx',rfl,rfl⟩:=p.qV.mp ha
 exact hx x hx'
set_option maxHeartbeats 1600000 in
lemma qn.qnV (h:qn C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ x∈p.space,qD P H (G x))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈jx (P ×ˢ P) (G x)) :
  2*p.cond X (joint G I)+p.cond G I +
   2*p.avg (fun x=>log ((u (I x) (X x))^3)) ≤
   log (fee P.card N C)+(3/2)*p.avg (fun x=>log (fourth P (u (I x)))):=by
 let K:=fun i=>fee P.card N C*(√(fourth P (u i)))^3
 have hl:0 < L P.card:=by
  linarith [qaD (show (1:ℝ)≤ P.card by exact_mod_cast hn)]
 have hv:0 < fee P.card N C:=by unfold fee; positivity
 have hp (x) (hx':x∈p.space):0 < u (I x) (X x):=
  hb.trans_le (hu _ (p.qF _ hx') _ (qM.mp (hx _ hx')).1).1
 have hm (x) (hx':x∈p.space):0 < cubic P (u (I x)) (G x):=
  sum_pos (fun _ h=>k83
   (hb.trans_le (hu _ (p.qF _ hx') _ (qM.mp h).1).1) _) ⟨_,hx _ hx'⟩
 have hf (i) (hi:i∈p.values I) :
   ∑ g∈p.after G I i,(cubic P (u i) g)^2≤ K i:=by
  apply h.weighted hc.le hh hn _ hb (hu i hi) he
  intro g hg
  obtain ⟨x,hx',-,rfl⟩:=p.qV.mp hg
  exact ha x hx'
 apply k40 (p.qle (X:=X) (Y:=G) (Z:=I) (F:=fun a _ i=>(u i a)^3)
  (M:=fun g i=>cubic P (u i) g) (K:=K) (fun x hx'=>k83 (hp _ hx') _)
   (qnP hb hu hx) hm hf)
 rw [←p.jW,←p.qA (log (fee P.card N C)),←p.qP]
 apply p.jD
 intro x hx'
 have hw:=qgv hn hb hu _ (p.qF _ hx')
 unfold K
 rw [log_mul hv.ne' (by positivity),log_pow,log_sqrt hw.le]
 push_cast
 linarith
lemma qn.test (h:qn C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (ha : ∀ x∈p.space,qD P H (G x))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hx : ∀ x∈p.space,X x∈jx (P ×ˢ P) (G x))
  (hB:0 < B) (hs : ∑ i∈p.values I,fourth P (u i)≤ B) :
  p.ent G+2*p.cond X G+p.ent I/2 +
   2*(p.cond I (joint X G)+p.avg (fun x=>log ((u (I x) (X x))^3))) ≤
     p.cond I G+log (fee P.card N C)+(3/2)*log B:=by
 have h₁:=h.qnV hc hh hn ha he hb hu hx
 have h₂:=p.code hB (qgv hn hb hu) hs
 have h₃:=p.qea X G I
 linarith only [h₁,h₂,h₃,p.chain G I,p.chain I G,p.qax G I]
end qa.qc
end
section
open Finset Real
namespace qa.qc
open Law
variable {Ω ι:Type*} {P:Finset ℂ} {H C b B:ℝ} {N:ℕ} {p:Law Ω} {G:Ω→ qc} {X:Ω→ qr} {I:Ω→ι} {u:ι→ qr→ℝ}
variable {Z:Ω→ qe}
lemma qkR (hz : ∀ x∈p.space,Z x∈all P) :
  p.ent Z≤ p.ent (ofPair ∘ Z)+p.cond (left ∘ Z) (ofPair ∘ Z) +
   p.avg (fun x=>log (qc.mass P (ofPair (Z x)))):=by
 let F:=joint (left ∘ Z) (ofPair ∘ Z)
 have he:p.ent Z≤ p.ent (joint (right ∘ Z) F):=by
  apply p.vl
  intro x _ y _ h
  simp only [F,joint,Function.comp_apply,Prod.mk.injEq,left,right] at h
  exact Prod.ext (Prod.ext h.2.1.1 h.1.1) (Prod.ext h.2.1.2 h.1.2)
 have hk:=p.qik (X:=right ∘ Z) (Y:=F) (F:=fun j=>qc.mass P j.2)
 apply he.trans
 rw [p.chain,show p.ent F=_ from p.chain (left ∘ Z) (ofPair ∘ Z)]
 apply k1 k38
 apply hk
 intro j _
 rw [←qaM]
 apply Nat.cast_le.mpr
 apply k11
 intro a ha
 obtain ⟨x,hx,rfl,rfl⟩:=p.qV.mp ha
 exact qbE (hz x hx)
set_option maxHeartbeats 1600000 in
lemma qn.qkS (h:qn C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz : ∀ x∈p.space,Z x∈all P)
  (ha : ∀ x∈p.space,qD P H (ofPair (Z x))) :
  2*p.ent Z - log (16*C*P.card^3*L P.card) ≤
   p.ent (ofPair ∘ Z)+2*p.cond (left ∘ Z) (ofPair ∘ Z):=by
 let G:=ofPair ∘ Z
 have hm (g) (hg:g∈p.values G):qD P H g:=by
  obtain ⟨x,hx,rfl⟩:=p.qC.mp hg
  exact ha x hx
 have hv (g) (hg:g∈p.values G):2≤ qc.mass P g:=
  hh.trans (((qaI hh (hm g hg)).1).trans (hm g hg).2.1)
 have hl:0 < L P.card:=by
  linarith [qaD (show (1:ℝ)≤ P.card by exact_mod_cast hn)]
 have he:=h.second hc.le (fun _ hg=>(hm _ hg).unit) hv
 have hd:=p.code (X:=G) (F:=fun g=>qc.mass P g^2) (by positivity)
  (fun g hg=>k83 (by linarith [hv _ hg]) _) he
 simp only [log_pow,Nat.cast_ofNat,jW,G,Function.comp_apply] at hd
 linarith only [hd,qkR hz]
set_option maxHeartbeats 1600000 in
lemma qn.channel (h:qn C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz : ∀ x∈p.space,Z x∈all P)
  (ha : ∀ x∈p.space,qD P H (ofPair (Z x)))
  (he:exp (6*(N:ℝ))≤ H) (hb:0 < b)
  (hu : ∀ i∈p.values I, ∀ a∈P ×ˢ P,b≤ u i a∧u i a≤ b*exp N)
  (hB:0 < B) (hs : ∑ i∈p.values I,fourth P (u i)≤ B) :
  2*p.ent Z+p.ent I/2 +
   2*(p.cond I Z+p.avg (fun x=>log ((u (I x) (left (Z x)))^3))) ≤
     p.cond I (ofPair ∘ Z)+log (fee P.card N C) +
      log (16*C*P.card^3*L P.card)+(3/2)*log B:=by
 have ht:=h.test (G:=ofPair ∘ Z) (X:=left ∘ Z) hc hh hn ha he hb hu
  (fun x hx=>jj (hz x hx)) hB hs
 have hd:=p.jE (Y:=Z) (Z:=joint (left ∘ Z) (ofPair ∘ Z)) I
  (fun _ _ _ _ e=>by simp only [joint,Function.comp_apply,e])
 simp only [Function.comp_apply] at ht
 linarith only [ht,hd,h.qkS hc hh hn hz ha]
end qa.qc
end
end
section
section
open Finset Real
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {x:Ω} {i:α} {r:ℝ}
def branches (r:Ω→ Law α) (x:Ω):=(r x).space.image (Prod.mk x)
@[simp] theorem qbu {r:Ω→ Law α} {z:Ω × α} :
  z∈branches r x ↔ z.1=x∧z.2∈(r x).space:=by
 obtain ⟨y,a⟩:=z
 simp [branches,eq_comm,and_comm]
lemma qdQ (r:Ω→ Law α) (f:Ω × α→ℝ) :
  ∑ z∈p.space.biUnion (branches r),f z =
   ∑ x∈p.space, ∑ a∈(r x).space,f (x,a):=by
 have hd:(p.space:Set Ω).PairwiseDisjoint (branches r):=by
  intro x _ y _ h
  apply disjoint_left.mpr
  exact fun z hx hy=>h ((qbu.mp hx).1.symm.trans (qbu.mp hy).1)
 rw [sum_biUnion hd]
 apply k100 rfl
 intro x _
 exact sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).2)
def extend (r:Ω→ Law α):Law (Ω × α) where
 space:=p.space.biUnion (branches r)
 wt z:=p.wt z.1*(r z.1).wt z.2
 pos z h:=by
  obtain ⟨x,hx,hz⟩:=k42.mp h
  obtain ⟨rfl,h⟩:=qbu.mp hz
  exact k69 (p.pos _ hx) ((r _).pos _ h)
 total:=by
  rw [qdQ]
  simp only [←k72,total,k68]
variable {r₀:Ω→ Law α} {z:Ω × α}
@[simp] theorem qaG:z∈(p.extend r₀).space ↔
  z.1∈p.space∧z.2∈(r₀ z.1).space:=by
 simp only [extend,k42,qbu]
 aesop
lemma qas (r:Ω→ Law α) (f:Ω × α→ℝ) :
  (p.extend r).avg f=p.avg (fun x=>(r x).avg (fun y=>f (x,y))):=by
 simp only [avg,extend,qdQ,k72,k55]
lemma qbZ (r:Ω→ Law α) (f:Ω→ℝ) :
  (p.extend r).avg (fun z=>f z.1)=p.avg f:=by
 simp only [qas,qA]
lemma qbt (X:Ω→α) (i:α) :
  p.mass X i=p.avg (fun x=>if X x=i then 1 else 0):=by
 simp only [mass,fiber,sum_filter,avg,mul_ite,k68,k73]
@[simp] theorem qkN (r:Ω→ Law β) (X:Ω→α) (i:α) :
  (p.extend r).mass (fun z=>X z.1) i=p.mass X i:=by
 rw [qbt,qbt]
 exact p.qbZ r (fun x=>if X x=i then 1 else 0)
@[simp] theorem vC (r:Ω→ Law β) (X:Ω→α) :
  (p.extend r).ent (fun z=>X z.1)=p.ent X:=by
 simp only [ent,p.qkN,p.qas,qA]
@[simp] theorem qii (r:Ω→ Law γ) (X:Ω→α) (Y:Ω→β) :
  (p.extend r).cond (fun z=>X z.1) (fun z=>Y z.1)=p.cond X Y:=by
 exact congrArg₂ (·- ·) (p.vC r (joint X Y)) (p.vC r Y)
lemma qcn:p.ent id=p.avg (fun x=> -log (p.wt x)):=by
 apply p.ji
 intro x hx
 have he:p.fiber id x = {x}:=by
  ext a
  simp only [jl,id_eq,k52]
  exact and_iff_right_of_imp (by rintro rfl; exact hx)
 simp only [mass,id_eq,he,sum_singleton]
lemma qcm (r:Ω→ Law α) :
  (p.extend r).ent id=p.ent id+p.avg (fun x=>(r x).ent id):=by
 simp only [qcn]
 rw [←p.qbZ r (fun x=> -log (p.wt x)),←p.qas r (fun z=> -log ((r z.1).wt z.2)),
  ←qP]
 apply ji
 intro z hz
 obtain ⟨hx,ha⟩:=p.qaG.mp hz
 change -log (p.wt z.1*(r z.1).wt z.2)=_
 rw [log_mul (p.pos _ hx).ne' ((r z.1).pos _ ha).ne']
 abel
lemma qeV (r:Ω→ Law α) :
  (p.extend r).cond Prod.snd Prod.fst=p.avg (fun x=>(r x).ent id):=by
 have he:(p.extend r).ent Prod.fst=p.ent id:=p.vC r id
 rw [cond,qax,he]
 change (p.extend r).ent id - _=_
 rw [qcm,add_sub_cancel_left]
end Law
end qa
end
section
open Finset Real
namespace qa
variable {Ω α β γ:Type*}
namespace Law
variable (p:Law Ω) {X:Ω→α} {Y:Ω→β} {Z:Ω→γ} {x:Ω} {r:ℝ}
lemma qjg {X:Ω→α} (h:Function.Injective X) :
  p.ent X=p.ent id:=p.vk (by simp [h.eq_iff])
lemma qdZ {X':Ω→γ}
  (h : ∀ x∈p.space, ∀ y∈p.space,Y x=Y y→(X x=X y ↔ X' x=X' y)) :
  p.cond X Y=p.cond X' Y:=by
 apply congrArg (·- p.ent Y)
 apply p.vk
 intro x hx y hy
 simp only [joint,Prod.mk.injEq]
 exact ⟨fun ⟨hx',he⟩=>⟨(h _ hx _ hy he).mp hx',he⟩,
  fun ⟨hx',he⟩=>⟨(h _ hx _ hy he).mpr hx',he⟩⟩
set_option maxHeartbeats 1600000 in
lemma qeb {r:Ω→ Law α} (F:β→ Law α) (Y:Ω→β)
  (hr : ∀ x∈p.space,r x=F (Y x)) :
  (p.extend r).cond Prod.snd (fun z=>Y z.1)=p.avg (fun x=>(r x).ent id):=by
 have hb:=(p.extend r).jE (Y:=Prod.fst) (Z:=fun z=>Y z.1) Prod.snd
  (fun _ _ _ _ e=>congrArg Y e)
 rw [p.qeV] at hb
 refine k29 ?_ hb
 have hh:=(p.extend r).vZ (X:=Prod.snd) (Y:=fun z=>Y z.1)
  (F:=fun a j=>(F j).wt a) zero_lt_one
 rw [log_one] at hh
 refine (hh ?_ ?_).trans ?_
 ·intro z hz
  obtain ⟨hx,ha⟩:=p.qaG.mp hz
  rw [←hr _ hx]
  exact (r z.1).pos _ ha
 ·intro j _
  rw [←(F j).total]
  apply k105 _ (fun a ha _=>((F j).pos _ ha).le)
  intro a ha
  obtain ⟨z,hz,rfl,rfl⟩:=(p.extend r).qV.mp ha
  obtain ⟨hx,ha⟩:=p.qaG.mp hz
  rw [←hr _ hx]
  exact ha
 rw [zero_add,qas]
 apply k34
 apply p.ji
 intro x hx
 dsimp only
 rw [←hr _ hx,qcn]
lemma qev {r:Ω→ Law α} (F:β→ Law α) (Y:Ω→β)
  (hr : ∀ x∈p.space,r x=F (Y x)) :
  (p.extend r).ent (fun z=>(z.2,Y z.1)) =
   p.ent Y+p.avg (fun x=>(r x).ent id):=by
 exact (chain _ Prod.snd (fun z=>Y z.1)).trans
  (congrArg₂ (·+ ·) (p.vC r _) (p.qeb F Y hr))
lemma qnr [AddCommGroup α] (r:Ω→ Law α) (X:Ω→α) (Y:Ω→β)
  (F:β→ Law α) (hr : ∀ x∈p.space,r x=F (Y x)) :
  p.cond X Y≤(p.extend r).cond (fun z=>X z.1+z.2) (fun z=>Y z.1):=by
 let q:=p.extend r
 let U:=fun z:Ω × α=>X z.1+z.2
 let V:=fun z:Ω × α=>Y z.1
 have ha:q.ent (joint Prod.snd (joint U V)) =
   q.ent (fun z=>(z.2,joint X Y z.1)):=by
  apply q.vk
  intro x _ y _
  simp only [joint,U,V,Prod.mk.injEq]
  by_cases h:x.2=y.2 <;> simp [h]
 have he:=p.qev (r:=r) (fun j:α × β=>F j.2) (joint X Y) hr
 have hk:=p.qeb F Y hr
 have hu:=q.jE Prod.snd (Y:=joint U V) (Z:=V)
  (fun _ _ _ _ e=>congrArg Prod.snd e)
 rw [cond,ha,he,hk] at hu
 change _≤ q.ent (joint U V) - q.ent V
 rw [show q.ent V=p.ent Y from p.vC _ _,cond]
 linarith
end Law
end qa
end
section
open Finset Real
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
@[simp] theorem jm {z:Ω × α} :
  z∈(first p v).space ↔ z.1∈p.space∧z.2∈v.space:=p.qaG
@[simp] theorem qaH {z:(Ω × α) × α} :
  z∈(second p F v Q V).space ↔ z.1∈(first p v).space∧z.2∈(kernel F Q V z.1).space:=
 (first p v).qaG
omit [AddCommGroup α] in
lemma qbi (X:Ω→β):(first p v).ent (fun z=>X z.1)=p.ent X:=
 p.vC _ _
lemma qcp (X:Ω × α→β) :
  (second p F v Q V).ent (fun z=>X z.1)=(first p v).ent X:=
 (first p v).vC _ _
lemma qjA :
  (first p v).cond (y F) Prod.fst=v.ent id:=by
 have h:=p.qeV (fun _=>v)
 rw [qA] at h
 apply Eq.trans _ h
 apply qdZ
 intro a _ b _ e
 simp [y,e]
lemma qja :
  (second p F v Q V).cond (out F) (fun z=>z.1.1) =
   v.ent id+(first p v).avg (fun z=>(kernel F Q V z).ent id):=by
 let r:=second p F v Q V
 have h₁:r.ent (joint (out F) (fun z=>z.1.1))=r.ent id:=by
  apply r.qjg
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y'⟩,d⟩ h
  simp only [joint,out,y,k,Prod.mk.injEq] at h
  rcases h with ⟨⟨h₁,h₂⟩,rfl⟩
  rw [k4 h₁,k4 h₂]
 have h₂:r.ent (fun z=>z.1.1)=p.ent id:=
  (qcp p F v Q V Prod.fst).trans (qbi p v id)
 rw [cond,h₁,h₂,show r.ent id=_ from (first p v).qcm (kernel F Q V),
  show (first p v).ent id=_ from p.qcm (fun _=>v),p.qA]
 abel
lemma qnd :
  (first p v).cond (fun z=>F z.1) (joint (y F) (fun z=>(C z.1,V z.1))) ≤
   (second p F v Q V).cond (k F) (fun z=>y F z.1):=by
 let D:=joint (y F) (fun z=>(C z.1,V z.1))
 apply k40 ((first p v).qnr (kernel F Q V) (fun z=>F z.1) D
  (fun j=>Q j.2.2 j.1) (by intros; rfl))
 exact jE _ _ (fun _ _ _ _ e=>(Prod.mk.inj e).1)
set_option maxHeartbeats 1600000 in
lemma qjB :
  p.cond F (joint C V)+v.ent id ≤
   (first p v).cond (y F) (fun z=>C z.1) +
   (first p v).cond (fun z=>F z.1) (joint (y F) (fun z=>(C z.1,V z.1))):=by
 let r:=first p v
 let X:=fun z:Ω × α=>F z.1
 let D:=fun z:Ω × α=>(C z.1,V z.1)
 have h₁:=r.qea X D (y F)
 have he:r.cond X (joint D (y F))=r.cond X (joint (y F) D):=by
  apply r.qih <;> intro a _ b _ e <;> exact Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
 rw [he] at h₁
 have h₂:=r.jE (y F) (Y:=D) (Z:=fun z=>C z.1)
  (fun _ _ _ _ e=>(Prod.mk.inj e).1)
 have h₃:v.ent id≤ r.cond (y F) (joint X D):=
  (qjA p F v).symm.trans_le (r.jE (y F) (Y:=Prod.fst) (Z:=joint X D)
   (fun _ _ _ _ e=>congrArg (joint F (joint C V)) e))
 rw [show r.cond X D=p.cond F (joint C V) from p.qii (fun _=>v) F (joint C V)] at h₁
 exact (k1 k38 h₃).trans (by rw [←h₁,k0]; exact k1 h₂ k38)
lemma qco {d:ℝ}
  (hd:(first p v).cond (y F) (fun z=>C z.1)≤ p.cond F (joint C V)+d) :
  (first p v).ent (y F)+v.ent id - d≤(second p F v Q V).ent (out F):=by
 let r:=second p F v Q V
 let Y:=fun z:(Ω × α) × α=>y F z.1
 have he:r.ent (out F)=(first p v).ent (y F)+r.cond (k F) Y:=by
  change r.ent (joint Y (k F))=_
  rw [r.qax,r.chain,show r.ent Y=_ from qcp p F v Q V (y F)]
 rw [he]
 linarith only [hd,qjB p F v V C,qnd p F v Q V C]
end Noise
end qa.Law
end
section
open Finset Real
namespace qa.Law
namespace Noise
variable {Ω α γ δ:Type*} [AddCommGroup α] (p:Law Ω) (F:Ω→α) (v:Law α) (Q:γ→α→ Law α) (V:Ω→γ)
def cost (F:Ω→α) (Q:γ→α→ Law α) (V:Ω→γ) (z:(Ω × α) × α):=
 -log ((kernel F Q V z.1).wt z.2)
lemma qhN :
  (second p F v Q V).cond (out F) (fun z=>z.1.1) =
   v.ent id+(second p F v Q V).avg (cost F Q V):=by
 rw [qja,second,qas]
 simp only [cost,qcn]
set_option maxHeartbeats 1600000 in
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
  (kernel F Q V z.1).pos _ ((qaH p F v Q V).mp hz).2
 have ht (z) (hz:z∈r.space):0 < R (out F z) (J z):=
  pos_of_mul_pos_left ((k69 (exp_pos _) (k83 (hq _ hz) _)).trans_le (hp _ hz))
   (k90 _)
 have hc:r.cond (out F) J≤ log B+r.avg L:=by
  apply r.vZ (F:=R) hB ht
  intro g hg
  apply hR
  obtain ⟨z,hz,rfl⟩:=r.qC.mp hg
  exact p.qF G ((jm p v).mp ((qaH p F v Q V).mp hz).1).1
 have he:r.avg L+(first p v).avg gain ≤
   2*(r.avg (cost F Q V)+r.avg (fun z=>log (W z))):=by
  rw [←(first p v).qbZ (kernel F Q V) gain]
  change r.avg L+r.avg (fun z=>gain z.1)≤_
  rw [←r.qP,←r.qP,←r.jW]
  apply r.jD
  intro z hz
  have hl:=log_le_log (k69 (exp_pos _) (k83 (hq _ hz) _)) (hp _ hz)
  change _≤ log (R (out F z) (J z)*W z^2) at hl
  rw [log_mul (exp_pos _).ne' (k83 (hq _ hz) _).ne',log_exp,
   log_mul (ht _ hz).ne' (k83 (hw _ hz) _).ne',log_pow,log_pow] at hl
  push_cast at hl
  change -log (R (out F z) (J z))+_≤2*(-log ((kernel F Q V z.1).wt z.2)+_)
  linarith only [hl]
 rw [qhN]
 linarith only [hc,he]
end Noise
end qa.Law
end
section
open Finset Real
namespace qa.qc
open Law Law.Noise
variable {α β γ:Type*} [AddCommGroup α] {P:Finset ℂ} {H C b h d e:ℝ} {N:ℕ} {p:Law qe} {F:qe→α} {v:Law α} {Q:γ→α→ Law α} {V:qe→γ} {J:qe→β} {u:α × α→ qr→ℝ} {R:α × α→ qc→ℝ} {s:qe × α→ℝ}
def loss (n N:ℕ) (C t:ℝ):=
 log (fee n N C)+log (16*C*n^3*L n)+3*log n - 2*t
set_option maxHeartbeats 1600000 in
lemma qn.qkk (hC:qn C) (hc:0 < C)
  (hh:2≤ H) (hn:0 < P.card) (hz:p.space⊆all P)
  (ha : ∀ x∈p.space,qD P H (ofPair x))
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
 let Z:=fun z:(qe × α) × α=>z.1.1
 have hz' (z) (hz:z∈r.space):Z z∈p.space:=
  ((jm p v).mp ((qaH p F v Q V).mp hz).1).1
 have hx (z) (h:z∈r.space):Z z∈all P:=hz (hz' z h)
 have h₁:=hC.channel (Z:=Z) hc hh hn hx (fun z h=>ha _ (hz' z h))
  hn' hb hu (by positivity) hs
 have hw (z) (h:z∈r.space):0 < (u (out F z) (left z.1.1))^3:=
  k83 (hb.trans_le (hu _ (r.qF _ h) _
   (qM.mp (jj (hx z h))).1).1) _
 have h₂:=Noise.dual p F v Q V ofPair (fun z=>(u (out F z) (left z.1.1))^3)
  (fun z=>s z - v.ent id) R (exp_pos e) hR hw hp
 have h₃:=Noise.qco p F v Q V J hd
 have he:r.ent Z=p.ent id:=
  (qcp p F v Q V Prod.fst).trans (qbi p v id)
 rw [he,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at h₁
 rw [log_exp,qQ,qA] at h₂
 push_cast at h₁
 unfold loss
 simp only [Z,Function.comp_def] at h₁
 linarith only [h₁,h₂,h₃]
end qa.qc
end
end
section
section
open Finset Real MeasureTheory Filter Polynomial
open scoped Topology
namespace qa.qb
variable {K:Type} [RCLike K]
abbrev Row (K:Type):=K × K
abbrev Mat (K:Type):=Row K × Row K
def normal (t:K):Mat K →+ Row K where
 toFun z:=z.2 - t • z.1
 map_zero':=by simp
 map_add' _ _:=by simp [k84]; abel
@[simp] theorem qW (t:K) (z:Mat K):normal t z=z.2 - t • z.1:=rfl
end qa.qb
end
section
open Finset Real MeasureTheory Filter Polynomial
open scoped Topology
namespace qa.qb
variable {K:Type} [RCLike K]
scoped instance rowHaar:(volume:Measure (Row K)).IsAddHaarMeasure:=
 Measure.prod.instIsAddHaarMeasure (volume:Measure K) (volume:Measure K)
scoped instance matHaar:(volume:Measure (Mat K)).IsAddHaarMeasure:=
 Measure.prod.instIsAddHaarMeasure (volume:Measure (Row K)) (volume:Measure (Row K))
end qa.qb
end
section
open Finset Real MeasureTheory Filter Polynomial
open scoped Topology
namespace qa.qb
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
def window (x:E):=(1+‖x‖)⁻¹
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma qbQ (x:E):0 < window x:=by unfold window; positivity
end qa.qb
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
def area (x:Row K):Row K→ₗ[K] K where
 toFun y:=x.1*y.2 - x.2*y.1
 map_add':=by intros; simp; ring
 map_smul':=by intros; simp; ring
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K] {u v:K}
def offsets (u v:K) (z:Mat K):=(normal u z,normal v z)
lemma qfm (u:K):Continuous (normal u):=
 show Continuous (fun z:Mat K=>z.2-u • z.1) by fun_prop
lemma qfp (u v:K):Continuous (offsets u v):=
 (qfm u).prodMk (qfm v)
lemma qdr (u:K) : ∀ᵐ v ∂volume,v≠u:=by simp [ae_iff]
end qa.qb
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K] {u v:K}
abbrev dim (K:Type) [RCLike K]:=Module.finrank ℝ K
def jac (u v:K):=ENNReal.ofReal (‖u-v‖^(2*dim K))
lemma qop (c:K) (hc : ‖c‖ = 1) :
  MeasurePreserving (fun x:K=>c*x) volume volume:=by
 let e:K ≃ₗᵢ[ℝ] K:=
  { (LinearEquiv.smulOfNeZero K K c (by intro h; simp [h] at hc)).restrictScalars ℝ with
   norm_map':=by
     intro x
     change ‖c*x‖ = _
     rw [norm_mul,hc,k76] }
 exact e.measurePreserving
set_option maxHeartbeats 1600000 in
lemma qaK (c:K) (hc:c≠0) :
  MeasurePreserving (fun x:K=>c*x)
   (ENNReal.ofReal (‖c‖^dim K) • volume) volume:=by
 have hn:0 < ‖c‖:=norm_pos_iff.mpr hc
 let d:= ‖c‖⁻¹ • c
 have hd : ‖d‖ = 1:=by
  rw [show d=_ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
   inv_mul_cancel₀ hn.ne']
 have hs:MeasurePreserving (fun x:K=> ‖c‖ • x)
   (ENNReal.ofReal (‖c‖^dim K) • volume) volume:=by
  refine ⟨by fun_prop,?_⟩
  rw [Measure.map_smul,Measure.map_addHaar_smul _ hn.ne',abs_of_pos (by positivity),
   k88,←ENNReal.ofReal_mul (by positivity),k59 (by positivity),
   ENNReal.ofReal_one,k77]
 have he:(fun x:K=>c*x)=(fun x:K=> ‖c‖ • x) ∘ (fun x=>d*x):=by
  ext1 x
  simp only [Function.comp_apply,d,smul_mul_assoc,k87 hn.ne']
 rw [he]
 exact hs.comp ((qop d hd).smul_measure _)
lemma qdf (c:K) (hc:c≠0) :
  MeasurePreserving (fun x:Row K=>c • x)
   (ENNReal.ofReal (‖c‖^(2*dim K)) • volume) volume:=by
 have h:=(qaK c hc).prod (qaK c hc)
 rw [Measure.prod_smul_right,Measure.prod_smul_left,k88,←ENNReal.ofReal_mul
  (by positivity),←pow_add,←two_mul] at h
 exact h
lemma qgi (u:K) :
  MeasurePreserving (fun z:Mat K=>(normal u z,z.1)) volume volume:=by
 have h:MeasurePreserving (fun z:Mat K=>(z.1,normal u z)) volume volume:=by
  apply (MeasurePreserving.id (volume:Measure (Row K))).skew_product
   (μc:=volume) (g:=fun x y=>y-u • x)
  ·unfold Function.uncurry
   fun_prop
  filter_upwards with a
  simp only [k94]
  exact (measurePreserving_add_right _ _).map_eq
 exact Measure.measurePreserving_swap.comp h
lemma qls (h:u≠v) :
  MeasurePreserving (offsets u v) (jac u v • volume) volume:=by
 have hs:=(MeasurePreserving.id (volume:Measure (Row K))).prod
  (qdf (u-v) (sub_ne_zero.mpr h))
 rw [Measure.prod_smul_right] at hs
 have he:offsets u v=(fun z:Mat K=>(z.1,z.1+z.2)) ∘
   Prod.map id (fun x:Row K=>(u-v) • x) ∘ (fun z=>(normal u z,z.1)):=by
  ext1 z
  refine Prod.ext rfl ?_
  change normal v z=normal u z+(u-v) • z.1
  rw [qW,qW,sub_smul]
  abel
 rw [he]
 exact (measurePreserving_prod_add volume volume).comp
  (hs.comp ((qgi u).smul_measure (jac u v)))
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
lemma qme {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} {g:X→ Y} (hg:MeasurePreserving g μ ν)
  {f:Y→ℝ≥0∞} (hf:Measurable f) :
  (μ.withDensity (f ∘ g)).map g=ν.withDensity f:=by
 ext s hs
 rw [Measure.map_apply hg.measurable hs,withDensity_apply _ (hg.measurable hs),
  withDensity_apply _ hs,←hg.map_eq,setLIntegral_map hs hf hg.measurable]
 rfl
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
open ProbabilityTheory
def qu (x:ℝ≥0∞):=0 < x∧x < ∞
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
lemma qu.inv {a:ℝ≥0∞} (h:qu a):qu a⁻¹:=
 ⟨ENNReal.inv_pos.mpr h.2.ne,ENNReal.inv_lt_top.mpr h.1⟩
lemma qu.mul {a b:ℝ≥0∞} (h:qu a) (h':qu b):qu (a*b):=
 ⟨ENNReal.mul_pos h.1.ne' h'.1.ne',ENNReal.mul_lt_top h.2 h'.2⟩
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
lemma qu.real {a:ℝ≥0∞} (h:qu a):0 < a.toReal:=
 ENNReal.toReal_pos h.1.ne' h.2.ne
end qa.qb
end
end
section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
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
lemma jk (h:IsProbabilityMeasure μ) {f:X→ Y} (hf:Measurable f) :
  IsProbabilityMeasure (μ.map f):=
 (ProbabilityMeasure.map (⟨μ,h⟩:ProbabilityMeasure X) hf.aemeasurable).2
variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [OpensMeasurableSpace Y]
def asProb (μ:Measure X) (hp:IsProbabilityMeasure μ):ProbabilityMeasure X:=⟨μ,hp⟩
structure Weak (l:Filter ι) (m:ι→ Measure X) (μ:Measure X):Prop where
 prob : ∀ i,IsProbabilityMeasure (m i)
 limit:IsProbabilityMeasure μ
 tendsto:Tendsto (fun i=>asProb (m i) (prob i))
  l (𝓝 (asProb μ limit))
lemma Weak.comp (h:Weak l m μ) {φ:κ→ι} (hφ:Tendsto φ k l) :
  Weak k (m ∘ φ) μ:=⟨fun i=>h.prob (φ i),h.limit,h.tendsto.comp hφ⟩
lemma Weak.same (h:Weak l m μ) (he:m=ᶠ[l] n) (hp : ∀ i,IsProbabilityMeasure (n i)) :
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
lemma Weak.qcO (h:Weak l m μ) {s:Set X} (hs:IsOpen s) :
  μ s≤ liminf (fun i=>m i s) l:=
 ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs
lemma Weak.qhV (h:Weak l m μ) {s:Set X} (hs:IsClosed s) :
  limsup (fun i=>m i s) l≤μ s:=
 ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs
variable [l.IsCountablyGenerated]
lemma Weak.qby (h:Weak l m μ) (hb:Below l m n)
  (hp : ∀ i,IsProbabilityMeasure (n i)):Weak l n μ:=by
 obtain ⟨e,he,hh⟩:=hb
 refine ⟨hp,h.limit,tendsto_of_forall_isOpen_le_liminf' ?_⟩
 intro s hs
 change μ s≤ liminf (fun i=>n i s) l
 rw [←ENNReal.liminf_add_of_right_tendsto_zero he]
 exact (h.qcO hs).trans (liminf_le_liminf (hh.mono fun i hi=>hi s hs.measurableSet))
lemma Weak.map (h:Weak l m μ) {f:X→ Y} (hf:Measurable f)
  (hc : ∀ᵐ x ∂μ,ContinuousAt f x) :
  Weak l (fun i=>(m i).map f) (μ.map f):=by
 refine ⟨fun i=>jk (h.prob i) hf,jk h.limit hf,
  tendsto_of_forall_isOpen_le_liminf' ?_⟩
 intro s hs
 change μ.map f s≤ liminf (fun i=>(m i).map f s) l
 simp only [Measure.map_apply hf hs.measurableSet]
 refine k40 ?_ ((h.qcO (isOpen_interior (s:=f ⁻¹' s))).trans
  (liminf_le_liminf (Eventually.of_forall fun i=>measure_mono interior_subset)))
 apply measure_mono_ae
 filter_upwards [hc] with x hx hxs
 exact mem_interior_iff_mem_nhds.mpr (hx (hs.mem_nhds hxs))
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
variable {X Y Z ι:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {l:Filter ι} {m:ι→ Measure X} {μ:Measure X}
variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
lemma Weak.prod {p:ι→ Measure Y} {ν:Measure Y} (h:Weak l m μ) (h':Weak l p ν) :
  Weak l (fun i=>(m i).prod (p i)) (μ.prod ν):=by
 exact ⟨fun i=>(ProbabilityMeasure.prod (asProb _ (h.prob i))
  (asProb _ (h'.prob i))).2,(ProbabilityMeasure.prod (asProb _ h.limit)
   (asProb _ h'.limit)).2,(ProbabilityMeasure.continuous_prod.tendsto _).comp
     (h.tendsto.prodMk_nhds h'.tendsto)⟩
omit [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] in
lemma qoz {u:ι→ X} {a:X} (h:Tendsto u l (𝓝 a)) :
  Weak l (fun i=>Measure.dirac (u i)) (Measure.dirac a):=
 ⟨fun _=>inferInstance,inferInstance,(continuous_diracProba.tendsto _).comp h⟩
lemma Weak.constant (h:Weak l m μ) {u:ι→ Y} {a:Y} (hu:Tendsto u l (𝓝 a)) :
  Weak l (fun i=>(m i).map (fun x=>(x,u i))) (μ.map (fun x=>(x,a))):=by
 have:=h.limit
 have : ∀ i,IsProbabilityMeasure (m i):=h.prob
 simpa only [Measure.prod_dirac] using h.prod (qoz hu)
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
set_option maxHeartbeats 1600000 in
lemma Weak.vI [l.NeBot] (h:Weak l M P) (hm : ∀ i,IsProbabilityMeasure (m i))
  (hv : ∀ i,IsProbabilityMeasure (v i))
  (hb:Below l M (fun i=>(m i).prod (v i))) :
  Weak l m P.fst∧Weak l v P.snd∧P=P.fst.prod P.snd:=by
 have : ∀ i,IsProbabilityMeasure (m i):=hm
 have : ∀ i,IsProbabilityMeasure (v i):=hv
 have h₁:Weak l m P.fst:=by
  apply (h.map measurable_fst (Eventually.of_forall (fun _=>continuous_fst.continuousAt))).qby _ hm
  have hb':=hb.map (f:=fun _=>Prod.fst) (fun _=>measurable_fst)
  simpa only [Measure.map_fst_prod,measure_univ,k77] using hb'
 have h₂:Weak l v P.snd:=by
  apply (h.map measurable_snd (Eventually.of_forall (fun _=>continuous_snd.continuousAt))).qby _ hv
  have hb':=hb.map (f:=fun _=>Prod.snd) (fun _=>measurable_snd)
  simpa only [Measure.map_snd_prod,measure_univ,k77] using hb'
 exact ⟨h₁,h₂,(h.qby hb (fun i=>by infer_instance)).unique (h₁.prod h₂)⟩
lemma Weak.iid [l.NeBot] {M:ι→ Measure (X × X)} {P:Measure (X × X)}
  (h:Weak l M P) (hm : ∀ i,IsProbabilityMeasure (m i))
  (hb:Below l M (fun i=>(m i).prod (m i))) :
  Weak l m P.fst∧P=P.fst.prod P.fst:=by
 obtain ⟨h₁,h₂,he⟩:=h.vI hm hm hb
 rw [←h₁.unique h₂] at he
 exact ⟨h₁,he⟩
end qa.qb
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qb
variable {X Y ι:Type*} [MeasurableSpace X] [MeasurableSpace Y] {l:Filter ι} {m:ι→ Measure X} {μ:Measure X}
variable [TopologicalSpace X] [BorelSpace X]
lemma qdv [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] {m:ℕ→ Measure X}
  (hm : ∀ i,IsProbabilityMeasure (m i)) {s:Set X} (hs:IsCompact s)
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
lemma Weak.qfq (h:Weak l m μ) {s:Set X} (hs:IsOpen s)
  {a:ℝ≥0∞} (ha : ∀ᶠ i in l,m i s≤ a):μ s≤ a:=
 (h.qcO hs).trans (liminf_le_of_frequently_le ha.frequently)
lemma Weak.qdV (h:Weak l m μ) {s:Set X} (hs:IsClosed s)
  {a:ℝ≥0∞} (ha : ∀ᶠ i in l,a≤ m i s):a≤μ s:=
 (le_limsup_of_frequently_le ha.frequently).trans (h.qhV hs)
lemma Weak.support (h:Weak l m μ) {s:Set X} (hs:IsClosed s)
  (ha : ∀ᶠ i in l, ∀ᵐ x ∂m i,x∈s) : ∀ᵐ x ∂μ,x∈s:=by
 apply le_bot_iff.mp
 exact h.qfq hs.isOpen_compl (ha.mono fun i hi=>(show m i sᶜ=0 from hi).le)
omit [l.NeBot] in
lemma Weak.qkK [l.IsCountablyGenerated]
  [TopologicalSpace Y] [BorelSpace Y]
  (h:Weak l m μ) {f:X→ Y} (hf:Continuous f) :
  Weak l (fun i=>(m i).map f) (μ.map f):=
 h.map hf.measurable (Eventually.of_forall fun _=>hf.continuousAt)
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Pack (E:Type*):=ℝ × E
def pack (x:E):Pack E:=(window x,window x • x)
def unpack (p:Pack E):E:=p.1⁻¹ • p.2
def shell (E:Type*) [NormedAddCommGroup E]:=
 {p:Pack E | 0≤ p.1∧p.1 + ‖p.2‖ = 1}
omit [NormedSpace ℝ E] in
lemma jS:Continuous (window (E:=E)):=
 (continuous_const.add continuous_norm).inv₀ (fun x=>by change (1:ℝ)+‖x‖ ≠ 0; positivity)
lemma qbA:Continuous (pack (E:=E)):=
 jS.prodMk (jS.smul continuous_id)
@[simp] theorem qor (x:E):unpack (pack x)=x:=
 inv_smul_smul₀ (qbQ x).ne' _
lemma qfy (x:E):pack x∈shell E:=by
 refine ⟨(qbQ x).le,?_⟩
 simp only [pack,norm_smul,Real.norm_of_nonneg (qbQ x).le]
 conv_lhs=>lhs; rw [←k68 (window x)]
 rw [←k54]
 exact inv_mul_cancel₀ (by positivity:(1:ℝ)+‖x‖ ≠ 0)
omit [NormedSpace ℝ E] in
lemma qbG:IsClosed (shell E):=
 (isClosed_le continuous_const continuous_fst).inter
  (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)
omit [NormedSpace ℝ E] in
lemma qgh [ProperSpace E]:IsCompact (shell E):=by
 apply (isCompact_closedBall (0:Pack E) 1).of_isClosed_subset qbG
 rintro ⟨a,x⟩ ⟨ha,he⟩
 simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
  abs_of_nonneg ha,max_le_iff]
 constructor <;> linarith [norm_nonneg x]
lemma qgJ {p:Pack E} (h:p.1≠0):ContinuousAt unpack p:=
 (continuous_fst.continuousAt.inv₀ h).smul continuous_snd.continuousAt
lemma qbP [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]:Measurable (unpack (E:=E)):=
 measurable_fst.inv.smul measurable_snd
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
lemma qlA [ProperSpace E] (m:ℕ→ Measure E) [∀ i,IsProbabilityMeasure (m i)] :
  ∃ (μ:Measure (Pack E)) (φ:ℕ→ℕ),StrictMono φ ∧
   Weak atTop (fun i=>(m (φ i)).map pack) μ ∧ ∀ᵐ p ∂μ,p∈shell E:=by
 have ha (i:ℕ) : ∀ᵐ p ∂(m i).map pack,p∈shell E:=
  (ae_map_iff qbA.measurable.aemeasurable qbG.measurableSet).mpr
   (Eventually.of_forall qfy)
 obtain ⟨μ,φ,hφ,h⟩:=qdv (m:=fun i=>(m i).map pack)
  (fun i=>jk (by infer_instance) qbA.measurable) qgh ha
 exact ⟨μ,φ,hφ,h,h.support qbG (Eventually.of_forall fun i=>ha _)⟩
lemma Weak.expand {m:ℕ→ Measure E} {μ:Measure (Pack E)}
  (h:Weak atTop (fun i=>(m i).map pack) μ) (ha : ∀ᵐ p ∂μ,p.1≠0) :
  Weak atTop m (μ.map unpack):=by
 have he:unpack (E:=E) ∘ pack=id:=funext qor
 simpa only [Measure.map_map qbP qbA.measurable,he,Measure.map_id] using
  h.map qbP (ha.mono fun _ hp=>qgJ hp)
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
abbrev Label (K:Type):=K × Row K
abbrev Line (K:Type):=Label K × Label K
abbrev jf (K:Type):=Pack (Line K)
def onLine (a:Line K) (t:K):=a.1+t • a.2
def evaluate (z:Line K × Row K):Label K × Label K:=
 (onLine z.1 z.2.1,onLine z.1 z.2.2)
def jR (a:jf K) (t:K):=a.1/(a.1 + ‖onLine a.2 t‖)
def jG (z:jf K × Row K):ℝ × ℝ:=
 (jR z.1 z.2.1,jR z.1 z.2.2)
def record (z:Line K × Row K):jf K × Row K:=(pack z.1,z.2)
lemma vD:Continuous (evaluate (K:=K)):=by
 unfold evaluate onLine
 fun_prop
lemma qcZ:Continuous (record (K:=K)):=by
 unfold record
 have := qbA (E:=Line K)
 fun_prop
lemma qbo:Measurable (jG (K:=K)):=by
 unfold jG jR onLine
 fun_prop
lemma qlt (a:Line K) (r:ℝ) (t:K) :
  onLine (r • a) t=r • onLine a t:=by
 simp only [onLine,Prod.smul_fst,Prod.smul_snd,k84,k85 t r]
lemma qlW (a:Line K) (t:K):jR (pack a) t=window (onLine a t):=by
 have hp:=qbQ a
 simp only [jR,pack,qlt,norm_smul,Real.norm_of_nonneg hp.le]
 rw [show window a+window a * ‖onLine a t‖ = window a*(1+‖onLine a t‖) by ring,
  k56 (window a),div_mul_eq_div_div_swap,k24 hp.ne',k74]
 rfl
lemma qkg (z:Line K × Row K) :
  jG (record z)=Prod.map window window (evaluate z):=by
 simp [jG,record,evaluate,qlW]
lemma qlu {a:Line K} (ha:a≠0) :
  ∀ᵐ t ∂volume,onLine a t≠0:=by
 by_cases h : ∃ t,onLine a t=0
 ·obtain ⟨s,hs⟩:=h
  filter_upwards [qdr s] with t ht he
  have hv:(t-s) • a.2=0:=by
   rw [sub_smul]
   unfold onLine at hs he
   exact k95.mpr (k4 (he.trans hs.symm))
  have hv':=(smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ht)
  rw [onLine,hv',smul_zero,k9] at hs
  exact ha (Prod.ext hs hv')
 exact Eventually.of_forall fun t ht=>h ⟨t,ht⟩
def validAt (a:jf K) (t:K):Prop:=a.1 + ‖onLine a.2 t‖ ≠ 0
lemma qos {a:jf K} (ha:a∈shell (Line K)) :
  ∀ᵐ t ∂volume,validAt a t:=by
 by_cases h:a.1=0
 ·have h₂:a.2≠0:=by
   intro he
   have:=ha.2
   simp [h,he] at this
  filter_upwards [qlu h₂] with t ht
  simpa [validAt,h] using ht
 exact Eventually.of_forall fun t =>
  ne_of_gt (k7 (lt_of_le_of_ne ha.1 (Ne.symm h)) (norm_nonneg _))
lemma qke {z:jf K × Row K}
  (h:validAt z.1 z.2.1∧validAt z.1 z.2.2):ContinuousAt jG z:=by
 unfold jG jR onLine
 apply ContinuousAt.prodMk
 ·exact continuous_fst.fst.continuousAt.div (by fun_prop) h.1
 exact continuous_fst.fst.continuousAt.div (by fun_prop) h.2
lemma qeR {μ:Measure (jf K)} {ν:Measure (Row K)}
  [IsProbabilityMeasure ν] (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume) :
  ∀ᵐ z ∂μ.prod ν,validAt z.1 z.2.1∧validAt z.1 z.2.2:=by
 apply (Measure.ae_prod_iff_ae_ae ?_).mpr
 ·filter_upwards [hμ] with a ha
  have h:=qos ha
  exact hν.ae_le (Eventually.and (Measure.quasiMeasurePreserving_fst.ae h)
   (Measure.quasiMeasurePreserving_snd.ae h))
 unfold validAt onLine
 apply MeasurableSet.inter <;> exact (k25 (by fun_prop) continuous_const).measurableSet
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
lemma qeO {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  {s:Set X}
  (h : ∀ᵐ a ∂μ.prod μ,a.1∈s→ a.2∈s)
  (hs:0 < μ s) : ∀ᵐ x ∂μ,x∈s:=by
 by_contra h'
 have hm : ∀ᵐ x ∂μ,x ∉ s:=by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx hxs
  exact h' (hx.mono fun y hy=>hy hxs)
 apply hs.ne'
 simpa [ae_iff] using hm
set_option maxHeartbeats 1600000 in
lemma qkf {μ:Measure (jf K)} {ν:Measure (Row K)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ:Measure ℝ} [IsProbabilityMeasure ρ]
  (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume)
  (h:(μ.prod ν).map jG=ρ.prod ρ)
  (hp:0 < ρ (Ici (1/2))) :
  ∀ᵐ a ∂μ,a.1≠0:=by
 have ha:=qeR hμ hν
 have he : ∀ᵐ z ∂ρ.prod ρ,z.1≠0→ z.2≠0:=by
  rw [←h]
  apply (ae_map_iff qbo.aemeasurable ?_).mpr
  ·filter_upwards [ha] with z hz
   change jR z.1 z.2.1≠0→ jR z.1 z.2.2≠0
   simp only [jR,ne_eq,div_eq_zero_iff,validAt] at *
   tauto
  simp only [imp_iff_not_or,not_not]
  exact (measurableSet_eq_fun measurable_fst measurable_const).union
   (measurableSet_eq_fun measurable_snd measurable_const).compl
 have hb : ∀ᵐ r ∂ρ,r≠0:=
  qeO (s:={r | r≠0}) he (hp.trans_le (measure_mono (fun x hx=>by
   change 1/2≤ x at hx
   exact ne_of_gt (by linarith))))
 have he' : ∀ᵐ z ∂μ.prod ν,(jG z).1≠0:=by
  apply ae_of_ae_map qbo.aemeasurable (p:=fun z=>z.1≠0)
  rw [h]
  exact Measure.quasiMeasurePreserving_fst.ae hb
 filter_upwards [Measure.ae_ae_of_ae_prod he'] with a haa
 obtain ⟨z,hz⟩:=haa.exists
 intro e
 simp [jG,jR,e] at hz
def vT (m:Measure (Label K)):=
 (1:ℝ≥0∞)/4≤ m (closedBall 0 1)
lemma vT.qoG {m:Measure (Label K)} (h:vT m) :
  (1:ℝ≥0∞)/4≤ m.map window (Ici (1/2)):=by
 rw [Measure.map_apply jS.measurable measurableSet_Ici]
 apply h.trans (measure_mono _)
 intro x hx
 simp only [Metric.mem_closedBall,dist_zero_right] at hx
 change 1/2≤(1+‖x‖)⁻¹
 rw [←k74]
 exact one_div_le_one_div_of_le (by positivity) (by linarith)
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {μ:Measure (jf K)} {ν:Measure (Row K)}
lemma Below.qmg (h:Below atTop (fun i=>(M i).map evaluate)
  (fun i=>(m i).prod (m i))) [∀ i,IsProbabilityMeasure (m i)] :
  Below atTop (fun i=>((M i).map record).map jG)
   (fun i=>((m i).map window).prod ((m i).map window)):=by
 have he:=h.map (f:=fun _=>Prod.map window window) (fun _ =>
  jS.measurable.prodMap jS.measurable)
 have hh:jG ∘ (record (K:=K))=(Prod.map window window) ∘ evaluate:=
  funext qkg
 simpa only [Measure.map_map qbo qcZ.measurable,hh,
  Measure.map_map (jS.measurable.prodMap jS.measurable)
   vD.measurable,Measure.map_prod_map _ _ jS.measurable
   jS.measurable] using he
lemma qlk [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [∀ i,IsProbabilityMeasure (m i)]
  (hμ : ∀ᵐ a ∂μ,a∈shell (Line K)) (hν:ν ≪ volume)
  (h:Weak atTop (fun i=>(M i).map record) (μ.prod ν))
  (hm : ∀ᶠ i in atTop,vT (m i))
  (hb:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))) :
  ∀ᵐ a ∂μ,a.1≠0:=by
 have hw:=h.map qbo ((qeR hμ hν).mono fun z hz=>qke hz)
 obtain ⟨hv,he⟩:=hw.iid (fun i=>jk (μ:=m i) (by infer_instance)
  jS.measurable) hb.qmg
 have:=hv.limit
 exact qkf hμ hν he ((by norm_num:(0:ℝ≥0∞)<1/4).trans_le
  (hv.qdV isClosed_Ici (hm.mono fun _ hi=>hi.qoG)))
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {μ:Measure (jf K)} {ν:Measure (Row K)}
def restore (z:jf K × Row K):Line K × Row K:=(unpack z.1,z.2)
set_option maxHeartbeats 1600000 in
lemma Weak.qmN [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (h:Weak atTop (fun i=>(M i).map record) (μ.prod ν)) (hp : ∀ᵐ p ∂μ,p.1≠0) :
  Weak atTop M ((μ.map unpack).prod ν):=by
 have hm:Measurable (restore (K:=K)):=(qbP.comp measurable_fst).prodMk measurable_snd
 have hc : ∀ᵐ x ∂μ.prod ν,ContinuousAt restore x:=by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with x hx
  exact ((qgJ hx).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
 have he:restore ∘ record (K:=K)=id:=by
  ext1 z
  simp [Function.comp,restore,record]
 have he':(μ.prod ν).map restore=(μ.map unpack).prod ν:=by
  change (μ.prod ν).map (Prod.map unpack id)=_
  simpa only [Measure.map_id] using
   (Measure.map_prod_map μ ν qbP measurable_id).symm
 simpa only [Measure.map_map hm qcZ.measurable,he,Measure.map_id,he'] using h.map hm hc
def qbU (M:ℕ→ Measure (Line K × Row K)) (ν:Measure (Row K)):=
 ∀ (φ:ℕ→ℕ),StrictMono φ → ∀ μ:Measure (jf K),
  Weak atTop (fun i=>(M (φ i)).fst.map pack) μ →
  Weak atTop (fun i=>(M (φ i)).map record) (μ.prod ν)
structure vw (M:ℕ→ Measure (Line K × Row K)) (m:ℕ→ Measure (Label K))
  (ν:Measure (Row K)):Prop where
 prob : ∀ i,IsProbabilityMeasure (M i)
 label : ∀ i,IsProbabilityMeasure (m i)
 slope:IsProbabilityMeasure ν
 ac:ν ≪ volume
 limit:qbU M ν
 bound : ∀ᶠ i in atTop,vT (m i)
 joint:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 1600000 in
lemma vw.converge (h:vw M m ν) :
  ∃ (φ:ℕ→ℕ) (ρ:Measure (Line K)) (P:Measure (Label K)),
   StrictMono φ∧IsProbabilityMeasure ρ ∧
   Weak atTop (fun i=>(M (φ i)).fst) ρ∧Weak atTop (m ∘ φ) P ∧
   (ρ.prod ν).map evaluate=P.prod P:=by
 have:=h.prob
 have:=h.slope
 obtain ⟨μ,φ,hφ,hw,hs⟩:=qlA (fun i=>(M i).fst)
 change Weak atTop (fun i=>(M (φ i)).fst.map pack) μ at hw
 have hh:IsProbabilityMeasure μ:=hw.limit
 have hl:=h.limit φ hφ μ hw
 have hm : ∀ i,IsProbabilityMeasure ((m ∘ φ) i):=fun i=>h.label (φ i)
 have hb:Below atTop (fun i=>(M (φ i)).map evaluate)
   (fun i=>((m ∘ φ) i).prod ((m ∘ φ) i)):=h.joint.comp hφ.tendsto_atTop
 have hp:=qlk (m:=m ∘ φ) hs h.ac hl (hφ.tendsto_atTop.eventually h.bound) hb
 have ha:=hw.expand hp
 have hf:=(hl.qmN hp).qkK vD
 obtain ⟨hP,he⟩:=hf.iid hm hb
 exact ⟨φ,_,_,hφ,ha.limit,ha,hP,he⟩
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)} {ν:Measure (Row K)}
def Wide (m:Measure (Label K)):=
 ∀ f:Label K→ₗ[K] K,f≠0 → ∀ c, ¬∀ᵐ z ∂m,f z=c
def qal (m:ℕ→ Measure (Label K)):=
 ∀ f:Label K→ₗ[K] K,f≠0 → ∀ c, ∃ r:ℝ,0 < r ∧
  ∃ b:ℝ≥0∞, b < 1 ∧ ∀ᶠ i in atTop,m i {z | ‖f z - c‖ < r} ≤ b
lemma qal.wide {m:ℕ→ Measure (Label K)}
  (h:qal m) {φ:ℕ→ℕ} (hφ:StrictMono φ)
  (hw:Weak atTop (m ∘ φ) P):Wide P:=by
 have:=hw.limit
 intro f hf c he
 obtain ⟨r,hr,b,hb,hs⟩:=h f hf c
 have hl:=hw.qfq (isOpen_lt (f.continuous_of_finiteDimensional.sub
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
lemma qiA {a:Line K} (ha:goodLine a):ContinuousAt decode a:=by
 unfold decode
 have hh:ContinuousAt (fun a:Line K=>a.2.1⁻¹) a:=
  continuous_snd.fst.continuousAt.inv₀ ha
 exact (hh.neg.smul continuous_snd.snd.continuousAt).prodMk
  (continuous_fst.snd.continuousAt.add
   (continuous_fst.fst.continuousAt.smul (hh.neg.smul continuous_snd.snd.continuousAt)))
lemma qbc:Measurable (decode (K:=K)):=by
 unfold decode
 fun_prop
structure qan (ρ:Measure (Line K)) (P:Measure (Label K)) (ν:Measure (Row K)) :
  Prop where
 source:IsProbabilityMeasure ρ
 label:IsProbabilityMeasure P
 slope:IsProbabilityMeasure ν
 diffuse:ν ≪ volume
 law:(ρ.prod ν).map evaluate=P.prod P
 wide:Wide P
namespace qan
variable (h:qan ρ P ν)
include h
set_option maxHeartbeats 1600000 in
lemma avoid (c:K) : ∀ᵐ z ∂P, z.1 ≠ c:= by
  have:= h.label
  have:= h.slope
  have hp : ∀ᵐ z ∂P.prod P, z.1.1 = c → z.2.1 = c:= by
    rw [← h.law]
    apply (ae_map_iff vD.measurable.aemeasurable ?_).mpr
    · apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards with a
        by_cases ha:a.2.1=0
        · filter_upwards with x
          simp [evaluate,onLine,ha]
        have hu:= qdr ((c-a.1.1)/a.2.1)
        filter_upwards [h.diffuse.ae_le (Measure.quasiMeasurePreserving_fst.ae hu)] with z hz he
        exact False.elim (hz ((eq_div_iff ha).mpr (by
          change a.1.1 + z.1*a.2.1 = c at he
          linear_combination he)))
      simp only [imp_iff_not_or]
      apply MeasurableSet.union
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      exact measurableSet_eq_fun (by fun_prop) measurable_const
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  by_contra ha
  have h₀:0 < P {z | z.1 = c}:= by simpa [ae_iff,pos_iff_ne_zero] using ha
  exact h.wide (LinearMap.fst K K _) (by
    intro he
    have hh:= LinearMap.congr_fun he ((1,0):Label K)
    exact one_ne_zero hh) c (qeO (s:={z:Label K | z.1 = c}) hp h₀)
lemma regular : ∀ᵐ a ∂ρ,goodLine a:=by
 have:=h.label
 have:=h.slope
 have he : ∀ᵐ z ∂P.prod P,z.2.1≠z.1.1:=by
  apply (Measure.ae_prod_iff_ae_ae
   (k25 continuous_snd.fst continuous_fst.fst).measurableSet).mpr
  exact Eventually.of_forall fun x=>h.avoid x.1
 rw [←h.law] at he
 have hp:=ae_of_ae_map vD.measurable.aemeasurable he
 filter_upwards [Measure.ae_ae_of_ae_prod hp] with a ha
 obtain ⟨z,hz⟩:=ha.exists
 intro e
 simp [evaluate,onLine,e] at hz
end qan
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {ρ:Measure (Line K)} {P:Measure (Label K)} {ν:Measure (Row K)}
lemma vw.qky
  {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)}
  (h:vw M m ν) (hd:qal m) :
  ∃ (φ:ℕ→ℕ) (ρ:Measure (Line K)) (P:Measure (Label K)),
   StrictMono φ∧qan ρ P ν ∧
   Weak atTop (fun i=>(M (φ i)).fst.map decode) (ρ.map decode):=by
 obtain ⟨φ,ρ,P,hφ,hρ,hw,hP,he⟩:=h.converge
 have hl:qan ρ P ν:=
  ⟨hρ,hP.limit,h.slope,h.ac,he,hd.wide hφ hP⟩
 exact ⟨φ,ρ,P,hφ,hl,hw.map qbc (hl.regular.mono fun z hz=>qiA hz)⟩
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
def radial (n:ℕ) (s:K):=ENNReal.ofReal (((1+‖s‖^2)^n)⁻¹)
def qgo (c:ℝ≥0∞) (z:Row K):=
 jac z.1 z.2*(c*(radial (2*dim K) z.1*radial (2*dim K) z.2))
def jy (K:Type) [RCLike K] (c:ℝ≥0∞):Measure (Row K):=
 volume.withDensity (qgo c)
end qa.qb
end
section
open MeasureTheory Filter Set Metric Module
open scoped ENNReal Topology InnerProductSpace
namespace qa.qb
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
set_option maxHeartbeats 1600000 in
lemma qlx [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (A:E→ₗ[ℝ] F) (ha:Function.Surjective A) :
  ∃ (B:E→L[ℝ] F) (C:F→L[ℝ] E) (D:F→ₗ[ℝ] F),
   (∀ x,B x=D (A x))∧(∀ y,B (C y)=y) ∧ ‖B‖ ≤ 1 ∧ ‖C‖ ≤ 1:=by
 have hr:=A.finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr ha,finrank_top] at hr
 have hd:finrank ℝ A.kerᗮ=finrank ℝ F:=by
  have:=A.ker.finrank_add_finrank_orthogonal
  omega
 let f:=((stdOrthonormalBasis ℝ A.kerᗮ).reindex (finCongr hd)).repr.trans
  (stdOrthonormalBasis ℝ F).repr.symm
 let b:=f.toContinuousLinearEquiv.toContinuousLinearMap.comp A.kerᗮ.orthogonalProjectionOnto
 let c:=A.kerᗮ.subtypeL.comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap
 obtain ⟨g,hg⟩:=A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
 refine ⟨b,c,b.toLinearMap.comp g,?_,?_,?_,?_⟩
 ·intro x
  have hm:x - g (A x)∈A.ker:=by
   rw [LinearMap.mem_ker,map_sub,←LinearMap.comp_apply,hg,LinearMap.id_apply,k98]
  have hh:=Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm
  rw [map_sub,k95] at hh
  exact congrArg f hh
 ·intro y
  change f (A.kerᗮ.orthogonalProjectionOnto ↑(f.symm y))=_
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,f.apply_symm_apply]
 ·refine b.opNorm_le_bound zero_le_one fun x=> ?_
  change ‖f _‖ ≤ _
  rw [f.norm_map,k76]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _
 ·refine c.opNorm_le_bound zero_le_one fun y=> ?_
  change ‖f.symm y‖ ≤ _
  rw [f.symm.norm_map,k76]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
set_option maxHeartbeats 1600000 in
lemma qmT (E F:Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
  ∃ R:ℝ, ∀ A:E→ₗ[ℝ] F,Function.Surjective A →
   ∃ (B:E→L[ℝ] F) (C:F→L[ℝ] E) (D:F→ₗ[ℝ] F),
     (∀ x,B x=D (A x))∧(∀ y,B (C y)=y) ∧ ‖B‖ ≤ R ∧ ‖C‖ ≤ R:=by
 let u:E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)):=
  ContinuousLinearEquiv.ofFinrankEq (by simp)
 let v:F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)):=
  ContinuousLinearEquiv.ofFinrankEq (by simp)
 let U:=u.toContinuousLinearMap
 let V:=v.toContinuousLinearMap
 let X:=u.symm.toContinuousLinearMap
 let Y:=v.symm.toContinuousLinearMap
 refine ⟨max (‖Y‖ * ‖U‖) (‖X‖ * ‖V‖),fun A ha=> ?_⟩
 obtain ⟨b,c,d,hb,hc,h₁,h₂⟩:=qlx
  (v.toLinearEquiv.toLinearMap.comp (A.comp u.symm.toLinearEquiv.toLinearMap))
  (v.surjective.comp (ha.comp u.symm.surjective))
 refine ⟨Y.comp (b.comp U),X.comp (c.comp V),
  v.symm.toLinearEquiv.toLinearMap.comp (d.comp v.toLinearEquiv.toLinearMap),?_,?_,?_,?_⟩
 ·intro x
  change v.symm (b (u x))=v.symm (d (v (A x)))
  rw [hb]
  simp
 ·intro y
  change v.symm (b (u (u.symm (c (v y)))))=y
  rw [u.apply_symm_apply,hc,v.symm_apply_apply]
 ·exact (Y.opNorm_comp_le _).trans (le_max_of_le_left (k61
   ((b.opNorm_comp_le _).trans (k64 (norm_nonneg _) h₁)) (norm_nonneg _)))
 exact (X.opNorm_comp_le _).trans (le_max_of_le_right (k61
  ((c.opNorm_comp_le _).trans (k64 (norm_nonneg _) h₂)) (norm_nonneg _)))
end qa.qb
end
section
open MeasureTheory Filter Set Metric Module
open scoped ENNReal Topology InnerProductSpace
namespace qa.qb
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
set_option maxHeartbeats 1600000 in
lemma qge (A:ℕ→ E→ₗ[ℝ] F) (ha : ∀ i,Function.Surjective (A i)) :
  ∃ (φ:ℕ→ℕ) (T:E→L[ℝ] F) (B:ℕ→ E→L[ℝ] F) (D:ℕ→ F→ₗ[ℝ] F),
   StrictMono φ∧Function.Surjective T∧Tendsto B atTop (𝓝 T) ∧
   ∀ i x,B i x=D i (A (φ i) x):=by
 obtain ⟨R,hR⟩:=qmT E F
 choose B C D hB hC h₁ h₂ using fun i=>hR (A i) (ha i)
 let g:=fun i=>(B i,C i)
 have hb (i):g i∈closedBall 0 R:=by
  simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,g] using
   And.intro (h₁ i) (h₂ i)
 obtain ⟨⟨T,S⟩,_,φ,hφ,ht⟩:=(isCompact_closedBall _ _).tendsto_subseq hb
 have hT:Tendsto (B ∘ φ) atTop (𝓝 T):=ht.fst_nhds
 have hc (y:F):Continuous (fun z:(E→L[ℝ] F) × (F→L[ℝ] E)=>z.1 (z.2 y)):=
  continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)
 refine ⟨φ,T,B ∘ φ,D ∘ φ,hφ,?_,hT,fun i=>hB _⟩
 exact fun y=>⟨S y,tendsto_nhds_unique (((hc y).tendsto _).comp ht)
  (tendsto_const_nhds.congr fun i=>(hC (φ i) y).symm)⟩
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {A B:ℕ→ E→ₗ[ℝ] F} {m:ℕ→ Measure E}
def qX (m:ℕ→ Measure E) (A B:ℕ→ E→ₗ[ℝ] F):=
 Below atTop (fun i=>(m i).map ((A i).prod (B i)))
  (fun i=>((m i).map (A i)).prod ((m i).map (B i)))
set_option maxHeartbeats 1600000 in
lemma qX.qN (h:qX m A B)
  [∀ i,IsProbabilityMeasure (m i)]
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
end qa.qb
end
section
open MeasureTheory Filter Set Metric Module
open scoped ENNReal Topology InnerProductSpace
namespace qa.qb
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {A B:ℕ→ E→ₗ[ℝ] F} {m:ℕ→ Measure E} {μ:Measure E}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F] in
lemma qX.comp (h:qX m A B) {φ:ℕ→ℕ} (hφ:StrictMono φ) :
  qX (m ∘ φ) (A ∘ φ) (B ∘ φ):=Below.comp h hφ.tendsto_atTop
set_option maxHeartbeats 1600000 in
lemma qX.limit (h:qX m A B) (hw:Weak atTop m μ)
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i)) :
  ∃ U V:E→ₗ[ℝ] F,Function.Surjective U∧Function.Surjective V ∧
   μ.map (U.prod V)=(μ.map U).prod (μ.map V):=by
 have hprob:=hw.prob
 obtain ⟨φ,U,u,d,hφ,hu,hu',hu''⟩:=qge A ha
 obtain ⟨ψ,V,v,e,hψ,hv,hv',hv''⟩:=qge (B ∘ φ) (fun i=>hb _)
 have ht:=h.qN (hφ.comp hψ) (U:=u ∘ ψ) (d:=d ∘ ψ) (fun i=>hu'' _)
  (V:=v) (e:=e) hv''
 let f:=fun z:E × (E→L[ℝ] F) × (E→L[ℝ] F)=>(z.2.1 z.1,z.2.2 z.1)
 have hf:Continuous f:=
  (continuous_snd.fst.clm_apply continuous_fst).prodMk
   (continuous_snd.snd.clm_apply continuous_fst)
 have hl:=(hw.comp (hφ.comp hψ).tendsto_atTop).vary
  ((hu'.comp hψ.tendsto_atTop).prodMk_nhds hv') hf.measurable
  (Eventually.of_forall fun _=>hf.continuousAt)
 obtain ⟨_,_,he⟩:=hl.vI
  (fun i=>jk (hprob _) (u _).measurable)
  (fun i=>jk (hprob _) (v _).measurable) ht
 have he':μ.map (fun x=>(U x,V x))=(μ.map (fun x=>(U x,V x))).fst.prod
   (μ.map (fun x=>(U x,V x))).snd:=he
 unfold Measure.fst Measure.snd at he'
 rw [Measure.map_map measurable_fst (U.measurable.prodMk V.measurable),
  Measure.map_map measurable_snd (U.measurable.prodMk V.measurable)] at he'
 exact ⟨U.toLinearMap,V.toLinearMap,hu,hv,he'⟩
lemma vw.vH [Fact qa.jL] {K:Type} [RCLike K] {c:ℝ≥0∞} (hc:qu c)
  {M:ℕ→ Measure (Line K × Row K)} {p:ℕ→ Measure (Label K)}
  (h:vw M p (jy K c)) (hd:qal p)
  {U V:ℕ→ Mat K→ₗ[ℝ] Row K}
  (ha : ∀ i,Function.Surjective (U i)) (hb : ∀ i,Function.Surjective (V i))
  (hs:qX (fun i=>(M i).fst.map decode) U V):False:=by
 obtain ⟨φ,ρ,P,hφ,hl,hw⟩:=h.qky hd
 obtain ⟨A,B,hA,hB,hi⟩:=(hs.comp hφ).limit hw (fun _=>ha _) (fun _=>hb _)
 exact (Fact.out:qa.jL) K c hc.1 hc.2 ρ P hl.source hl.label
  hl.slope hl.diffuse hl.law hl.wide A B hA hB hi
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
abbrev Coeff (K:Type):=K × Label K
def qo (p:Coeff K) (z:Label K):=
 p.1+p.2.1*z.1+p.2.2.1*z.2.1+p.2.2.2*z.2.2
def Thin (P:Measure (Label K)):Prop:=
 ∀ p:Coeff K,p≠0→ P {z | qo p z=0} < (7:ℝ≥0∞)/8
def jT (P:Measure (Label K)) (p:Coeff K):=
 (7:ℝ≥0∞)/8≤ P {z | ‖qo p z‖ ≤ 1}
lemma qdC (c:ℝ) (p:Coeff K) (z:Label K) :
  qo (c • p) z=c • qo p z:=by
 simp only [qo,Prod.smul_fst,Prod.smul_snd,k84,smul_mul_assoc]
set_option maxHeartbeats 1600000 in
lemma Thin.bounded [IsProbabilityMeasure P] (h:Thin P) :
  ∃ C:ℝ, ∀ p,jT P p → ‖p‖ ≤ C:=by
 by_contra! he
 choose p hp hg using fun i:ℕ=>he i
 let r:=fun i=> ‖p i‖⁻¹
 let d:=fun i=>r i • p i
 have hn (i):0 < ‖p i‖:=k41 (Nat.cast_nonneg i) (hg i)
 have hr (i):0 < r i:=inv_pos.mpr (hn i)
 have hd (i):d i∈sphere 0 1:=by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (hr i).le]
  exact inv_mul_cancel₀ (hn i).ne'
 obtain ⟨a,ha,φ,hφ,ht⟩:=(isCompact_sphere _ _).tendsto_subseq hd
 have hx:Tendsto r atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
  (tendsto_atTop_mono (fun i=>(hg i).le) tendsto_natCast_atTop_atTop)
 have hh:=ht.prodMk_nhds (hx.comp hφ.tendsto_atTop)
 let f:=fun z:Label K × Coeff K × ℝ=> ‖qo z.2.1 z.1‖ - z.2.2
 have hf:Continuous f:=by unfold f qo; fun_prop
 have hw:Weak (atTop:Filter ℕ) (fun _=>P) P:=by
  exact ⟨fun _=>inferInstance,inferInstance,tendsto_const_nhds⟩
 have hw':=hw.vary hh hf.measurable (Eventually.of_forall fun _=>hf.continuousAt)
 have hb:(7:ℝ≥0∞)/8≤ P {z | qo a z=0}:=by
  have hle:=hw'.qdV (a:=(7:ℝ≥0∞)/8) (s:=Iic 0) isClosed_Iic
  have hm (t:Coeff K × ℝ):Measurable (fun z=>f (z,t)):=
   hf.measurable.comp measurable_prodMk_right
  simp only [Measure.map_apply (hm _) measurableSet_Iic] at hle
  convert hle _ using 2
  ·ext z; simp [f]
  filter_upwards with i
  apply (hp (φ i)).trans
  apply measure_mono
  intro z hz
  change ‖qo (p (φ i)) z‖ ≤ 1 at hz
  change ‖qo (r (φ i) • p (φ i)) z‖ - r (φ i)≤0
  rw [qdC,norm_smul,Real.norm_of_nonneg (hr _).le,sub_nonpos]
  exact k65 (hr _).le hz
 exact (h a (by intro h'; simp [h'] at ha)).not_ge hb
lemma qku {X:Type*} [MeasurableSpace X] (μ:Measure X)
  [IsProbabilityMeasure μ] (f:X→ K) :
  ∃ r:ℝ,0 < r∧(7:ℝ≥0∞)/8≤μ {x | ‖f x‖ ≤ r}:=by
 let s:=fun n:ℕ=> {x | ‖f x‖ ≤ (n:ℝ)+1}
 have hm:Monotone s:=fun i j hij x hx =>
  (show ‖f x‖ ≤ (i:ℝ)+1 from hx).trans (k2 (Nat.cast_le.mpr hij) _)
 have he : ⋃ n,s n=univ:=by
  ext x
  simp only [s,mem_iUnion,Set.mem_ofPred_eq,mem_univ,iff_true]
  obtain ⟨n,hn⟩:=exists_nat_gt ‖f x‖
  exact ⟨n,by linarith⟩
 have ha:(7:ℝ≥0∞)/8 < μ (⋃ n,s n):=by
  rw [he,measure_univ,ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num
 rw [hm.measure_iUnion,lt_iSup_iff] at ha
 obtain ⟨n,hn⟩:=ha
 exact ⟨n+1,by positivity,hn.le⟩
def vU (P:Measure (Label K)) (A:Coeff K→ Prop) (g:Coeff K→ K) (p:Coeff K):=
 A p∧jT P p∧g p≠0 ∧
  ∀ b,A b→ jT P b → ‖g b‖ ≤ 2 * ‖g p‖
set_option maxHeartbeats 1600000 in
lemma Thin.maximal [IsProbabilityMeasure P] (h:Thin P)
  (A:Coeff K→ Prop) (g:Coeff K→ K) (hg : ∀ b, ‖g b‖ ≤ ‖b‖)
  (u:K→ Coeff K) (f:Label K→ K)
  (hu : ∀ r,A (u r)) (he : ∀ r,g (u r)=r)
  (hf : ∀ r z,qo (u r) z=r*f z) :
  ∃ p,vU P A g p:=by
 let s:= {x | ∃ p,A p∧jT P p ∧ ‖g p‖ = x}
 obtain ⟨C,hC⟩:=h.bounded
 have hb:BddAbove s:=⟨C,by
  rintro _ ⟨p,_,hp,rfl⟩
  exact (hg p).trans (hC p hp)⟩
 obtain ⟨r,hr,hm⟩:=qku P f
 let a:=(r:K)⁻¹
 have ha : ‖a‖ = r⁻¹:=by simp [a,abs_of_pos hr]
 have hs : ‖a‖ ∈ s:=by
  refine ⟨u a,hu _,hm.trans (measure_mono ?_),by rw [he]⟩
  intro z hz
  change ‖qo (u a) z‖ ≤ 1
  rw [hf,norm_mul,ha]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using (show ‖f z‖ ≤ r from hz))
 have hx:0 < sSup s:=lt_of_lt_of_le (by rw [ha];positivity) (le_csSup hb hs)
 obtain ⟨_,⟨p,hp,hp',rfl⟩,ht⟩:=exists_lt_of_lt_csSup ⟨_,hs⟩ (half_lt_self hx)
 refine ⟨p,hp,hp',norm_pos_iff.mp (by linarith),?_⟩
 intro b h₁ h₂
 have hh : ‖g b‖ ≤ sSup s:=le_csSup hb ⟨b,h₁,h₂,rfl⟩
 linarith
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
structure Gauge (P:Measure (Label K)) where
 u:Coeff K
 v:Coeff K
 w:Coeff K
 first:vU P (fun b=>b.2.2=0) (fun b=>b.2.1) u
 second:vU P (fun b=>b.2.2.2=0) (fun b=>b.2.2.1) v
 last:vU P (fun _=>True) (fun b=>b.2.2.2) w
lemma Thin.gauge [IsProbabilityMeasure P] (h:Thin P):Nonempty (Gauge P):=by
 obtain ⟨u,hu⟩:=h.maximal (fun b=>b.2.2=0) (fun b=>b.2.1)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,t,0,0)) Prod.fst
  (fun _=>rfl) (fun _=>rfl) (by simp [qo])
 obtain ⟨v,hv⟩:=h.maximal (fun b=>b.2.2.2=0) (fun b=>b.2.2.1)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,0,t,0)) (fun z=>z.2.1)
  (fun _=>rfl) (fun _=>rfl) (by simp [qo])
 obtain ⟨w,hw⟩:=h.maximal (fun _=>True) (fun b=>b.2.2.2)
  (fun b=>by simp [Prod.norm_def]) (fun t=>(0,0,0,t)) (fun z=>z.2.2)
  (fun _=>trivial) (fun _=>rfl) (by simp [qo])
 exact ⟨u,v,w,hu,hv,hw⟩
lemma jT.tail [IsProbabilityMeasure P] {p:Coeff K} (h:jT P p) :
  P.real {z | ‖qo p z‖ ≤ 1}ᶜ≤1/8:=by
 have hm:MeasurableSet {z | ‖qo p z‖ ≤ 1}:=
  (isClosed_le (by unfold qo;fun_prop) continuous_const).measurableSet
 rw [probReal_compl_eq_one_sub hm]
 have ht:=ENNReal.toReal_mono (measure_ne_top _ _) h
 norm_num [ENNReal.toReal_div] at ht
 unfold Measure.real
 linarith
namespace Gauge
variable (G:Gauge P)
def apply (z:Label K):=(qo G.u z,qo G.v z,qo G.w z)
lemma cont:Continuous G.apply:=by unfold apply qo; fun_prop
lemma u0:G.u.2.2=0:=G.first.1
lemma v0:G.v.2.2.2=0:=G.second.1
lemma u_ne:G.u.2.1≠0:=G.first.2.2.1
set_option maxHeartbeats 1600000 in
lemma anchored [IsProbabilityMeasure P]:vT (P.map G.apply):=by
 let s:=G.apply ⁻¹' closedBall 0 1
 let B:=fun p:Coeff K=> {z | ‖qo p z‖ ≤ 1}ᶜ
 have hs:sᶜ⊆B G.u ∪ B G.v ∪ B G.w:=by
  intro z
  simp only [s,mem_compl_iff,mem_preimage,Metric.mem_closedBall,dist_zero_right,apply,Prod.norm_def,
   max_le_iff,mem_union,B,Set.mem_ofPred_eq]
  tauto
 have hh:=(measureReal_mono (μ:=P) hs).trans
  ((measureReal_union_le _ _).trans (k2 (measureReal_union_le _ _) _))
 have hm:MeasurableSet s:=G.cont.measurable measurableSet_closedBall
 rw [probReal_compl_eq_one_sub hm] at hh
 unfold vT
 rw [Measure.map_apply G.cont.measurable measurableSet_closedBall,
  ←ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)]
 norm_num [ENNReal.toReal_div]
 change _≤ P.real s
 have h₁:P.real (B G.u)≤1/8:=G.first.2.1.tail
 have h₂:P.real (B G.v)≤1/8:=G.second.2.1.tail
 have h₃:P.real (B G.w)≤1/8:=G.last.2.1.tail
 linarith
end Gauge
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
lemma qgZ (a b:Coeff K) (z:Label K) :
  qo (a+b) z=qo a z+qo b z:=by
 simp only [qo,Prod.fst_add,Prod.snd_add]
 ring
lemma qha (c:K) (a:Coeff K) (z:Label K) :
  qo (c • a) z=c*qo a z:=by
 simp only [qo,Prod.smul_fst,Prod.smul_snd,k86]
 ring
lemma jT.qhz {r:ℝ} (hr:0 < r) {p:Coeff K}
  (h:(7:ℝ≥0∞)/8≤ P {z | ‖qo p z‖ < r}) :
  jT P (r⁻¹ • p):=by
 apply h.trans
 apply measure_mono
 intro z hz
 change ‖qo (r⁻¹ • p) z‖ ≤ 1
 rw [qdC,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,k68]
 exact le_of_lt hz
lemma vU.blocks {A:Coeff K→ Prop} {g:Coeff K→ K} {p b:Coeff K}
  (h:vU P A g p) {a:K} (ha:a≠0)
  (hb:A ((‖a‖/4)⁻¹ • b))
  (he:g ((‖a‖/4)⁻¹ • b)=(‖a‖/4)⁻¹ • (a*g p)) :
  P {z | ‖qo b z‖ < ‖a‖/4} ≤ (7:ℝ≥0∞)/8:=by
 have hr:=norm_pos_iff.mpr ha
 have hs:0 < ‖a‖/4:=by positivity
 by_contra! hi
 have hh:=h.2.2.2 _ hb (jT.qhz hs hi.le)
 rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,norm_mul,inv_mul_le_iff₀ hs] at hh
 nlinarith [k69 hr (norm_pos_iff.mpr h.2.2.1)]
lemma qeZ (f:Label K→ₗ[K] K) (z:Label K) :
  f z=f (1,0,0)*z.1+f (0,1,0)*z.2.1+f (0,0,1)*z.2.2:=by
 have he:z.1 • ((1,0,0):Label K)+z.2.1 • ((0,1,0):Label K) +
   z.2.2 • ((0,0,1):Label K)=z:=by simp
 simpa only [map_add,map_smul,k86,k56] using congrArg f he.symm
namespace Gauge
variable (G:Gauge P)
def mix (a b d c:K):Coeff K:=a • G.u+b • G.v+d • G.w+(-c,0,0,0)
lemma qkX (f:Label K→ₗ[K] K) (c:K) (z:Label K) :
  qo (G.mix (f (1,0,0)) (f (0,1,0)) (f (0,0,1)) c) z=f (G.apply z)-c:=by
 rw [qeZ f (G.apply z)]
 simp only [mix,qgZ,qha,apply]
 simp [qo,k94]
def radius (a b d:K):=if d≠0 then ‖d‖/4 else if b≠0 then ‖b‖/4 else ‖a‖/4
lemma spread (a b d c:K) (h:a≠0 ∨ b≠0 ∨ d≠0) :
  P {z | ‖qo (G.mix a b d c) z‖ < radius a b d} ≤ (7:ℝ≥0∞)/8:=by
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
set_option maxHeartbeats 1600000 in
lemma qiJ {m:ℕ→ Measure (Label K)} (G : ∀ i,Gauge (m i)) :
  qal (fun i=>(m i).map (G i).apply):=by
 intro f hf c
 let a:=f (1,0,0)
 let b:=f (0,1,0)
 let d:=f (0,0,1)
 have hn:a≠0 ∨ b≠0 ∨ d≠0:=by
  by_contra! he
  apply hf
  apply LinearMap.ext
  intro z
  rw [qeZ f z]
  unfold a b d at he
  simp [he.1,he.2.1,he.2.2]
 refine ⟨radius a b d,?_,(7:ℝ≥0∞)/8,?_,?_⟩
 ·unfold radius
  split_ifs with hd hb
  ·positivity
  ·positivity
  exact k23 (norm_pos_iff.mpr (hn.resolve_right (not_or.mpr ⟨hb,hd⟩))) (by norm_num)
 ·rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
 filter_upwards with i
 have hm:MeasurableSet {z | ‖f z - c‖ < radius a b d}:=
  (isOpen_lt (f.continuous_of_finiteDimensional.sub continuous_const).norm
   continuous_const).measurableSet
 rw [Measure.map_apply (G i).cont.measurable hm]
 simpa only [a,b,d,qkX,preimage_ofPred_eq] using (G i).spread a b d c hn
end Gauge
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
namespace Gauge
variable (G:Gauge P)
def lower:Row K→ₗ[K] Row K where
 toFun r:=(G.v.2.2.1*r.1,G.w.2.2.1*r.1+G.w.2.2.2*r.2)
 map_add' _ _:=by ext1 <;> simp <;> ring
 map_smul' _ _:=by ext1 <;> simp <;> ring
lemma v_ne : G.v.2.2.1 ≠ 0 := G.second.2.2.1
lemma w_ne : G.w.2.2.2 ≠ 0 := G.last.2.2.1
lemma lower_injective : Function.Injective G.lower := by
  intro x y h
  have h₁ := mul_left_cancel₀ G.v_ne (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  change G.w.2.2.1 * x.1 + G.w.2.2.2 * x.2 = G.w.2.2.1 * y.1 + G.w.2.2.2 * y.2 at h₂
  change x.1 = y.1 at h₁
  rw [h₁] at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ G.w_ne (add_left_cancel h₂))
def shear:Row K:=(G.v.2.1,G.w.2.1)
def shift:Row K:=(G.v.1,G.w.1)
lemma qbX (z:Label K):(G.apply z).1=G.u.1+G.u.2.1*z.1:=by
 simp [apply,qo,G.u0]
lemma qbY (z:Label K):(G.apply z).2 =
  G.shift+z.1 • G.shear+G.lower z.2:=by
 ext1 <;> simp [apply,qo,lower,shear,shift,G.v0] <;> ring
def lift (a:Line K):Line K:=
 (G.apply a.1,(G.u.2.1*a.2.1,a.2.1 • G.shear+G.lower a.2.2))
lemma jY:Continuous G.lift:=by
 have:=G.lower.continuous_of_finiteDimensional
 unfold lift apply qo
 fun_prop
lemma qeY (a:Line K) (t:K) :
  onLine (G.lift a) t=G.apply (onLine a t):=by
 apply Prod.ext
 ·rw [qbX]
  simp only [onLine,lift,Prod.fst_add,Prod.smul_fst,k86,qbX]
  ring
 rw [qbY]
 simp only [onLine,lift,Prod.snd_add,Prod.smul_snd,qbY,k84,map_add,map_smul,
  Prod.fst_add,Prod.smul_fst,add_smul,smul_assoc]
 abel
def act:Mat K→ₗ[K] Mat K where
 toFun z:=
  let u:=G.u.2.1⁻¹ • G.lower z.1
  (u,G.lower z.2+G.u.1 • u)
 map_add' x y:=by ext1 <;> simp [k84]; abel
 map_smul' t x:=by
  ext1 <;> simp [k84,k85 G.u.2.1⁻¹ t,k85 G.u.1 t]
lemma act_injective : Function.Injective G.act := by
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
lemma qee {a:Line K} (ha:goodLine a):(decode (G.lift a)).1 =
  G.u.2.1⁻¹ • G.lower (decode a).1 - G.u.2.1⁻¹ • G.shear:=by
 simp only [decode,lift,neg_smul,k84,map_neg,map_smul,mul_inv,mul_smul,
  inv_smul_smul₀ (show a.2.1≠0 from ha),smul_neg]
 abel
lemma qkw {a:Line K} (ha:goodLine a) :
  decode (G.lift a)=G.equiv (decode a)+G.delta:=by
 refine Prod.ext ?_ ?_
 ·rw [G.qee ha,k94]
  rfl
 change (G.apply a.1).2+(G.apply a.1).1 • (decode (G.lift a)).1 =
  G.lower (a.1.2+a.1.1 • (decode a).1) +
   G.u.1 • (G.u.2.1⁻¹ • G.lower (decode a).1)+(G.shift+G.u.1 • -(G.u.2.1⁻¹ • G.shear))
 rw [G.qee ha,G.qbY,G.qbX,add_smul,
  k56 G.u.2.1,mul_smul,k89,k89,k87 G.u_ne,
  k87 G.u_ne,map_add,map_smul,smul_neg,k89]
 abel
end Gauge
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {P:Measure (Label K)}
set_option maxHeartbeats 1600000 in
lemma qX.affine {m n:ℕ→ Measure (Mat K)}
  [∀ i,IsProbabilityMeasure (m i)] {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
  (hs:qX m A B) (T:ℕ→ Mat K ≃ₗ[ℝ] Mat K) (d:ℕ→ Mat K)
  (he : ∀ i,n i=(m i).map (fun z=>T i z+d i)) :
  qX n (fun i=>(A i).comp (T i).symm.toLinearMap)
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
 change qX n U V
 unfold qX
 simp only [h₁,h₂]
 exact Below.map hs (f:=fun i=>Prod.map (shift A i) (shift B i))
  (fun i=>(ha A i).prodMap (ha B i))
namespace Gauge
variable (G:Gauge P) (M:Measure (Line K × Row K))
def redraw:=M.map (Prod.map G.lift id)
lemma qfY:(G.redraw M).fst=M.fst.map G.lift:=by
 rw [redraw,Measure.fst,Measure.fst,Measure.map_map measurable_fst
  (G.jY.measurable.prodMap measurable_id),Measure.map_map G.jY.measurable
  measurable_fst]
 rfl
lemma qmG:(G.redraw M).map evaluate =
  (M.map evaluate).map (Prod.map G.apply G.apply):=by
 rw [redraw,Measure.map_map vD.measurable
  (G.jY.measurable.prodMap measurable_id),
  Measure.map_map (G.cont.measurable.prodMap G.cont.measurable) vD.measurable]
 congr 1
 ext1 z
 exact Prod.ext (G.qeY _ _) (G.qeY _ _)
lemma qmF (h : ∀ᵐ a ∂M.fst,goodLine a) :
  (G.redraw M).fst.map decode =
   (M.fst.map decode).map (fun z=>G.equiv z+G.delta):=by
 rw [G.qfY,Measure.map_map qbc G.jY.measurable,
  Measure.map_map (show Measurable (fun z=>G.equiv z+G.delta) from
   (G.equiv.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable)
   qbc]
 exact Measure.map_congr (h.mono fun _ ha=>G.qkw ha)
end Gauge
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {M:ℕ→ Measure (Line K × Row K)} {m:ℕ→ Measure (Label K)} {ν:Measure (Row K)} {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
structure qap (M:ℕ→ Measure (Line K × Row K)) (m:ℕ→ Measure (Label K))
  (ν:Measure (Row K)):Prop where
 prob : ∀ i,IsProbabilityMeasure (M i)
 label : ∀ i,IsProbabilityMeasure (m i)
 slope:IsProbabilityMeasure ν
 ac:ν ≪ volume
 valid : ∀ i, ∀ᵐ a ∂(M i).fst,goodLine a
 thin : ∀ i,Thin (m i)
 limit : ∀ G : ∀ i,Gauge (m i),qbU (fun i=>(G i).redraw (M i)) ν
 joint:Below atTop (fun i=>(M i).map evaluate) (fun i=>(m i).prod (m i))
lemma qap.coupled (h:qap M m ν) (G : ∀ i,Gauge (m i)) :
  vw (fun i=>(G i).redraw (M i)) (fun i=>(m i).map (G i).apply) ν:=by
 have:=h.label
 refine ⟨fun i=>jk (h.prob i) ((G i).jY.measurable.prodMap measurable_id),
  fun i=>jk (h.label i) (G i).cont.measurable,h.slope,h.ac,h.limit G,
  Eventually.of_forall fun i=>(G i).anchored,?_⟩
 simp only [Gauge.qmG,Measure.map_prod_map _ _ (G _).cont.measurable
  (G _).cont.measurable]
 exact h.joint.map (fun i=>(G i).cont.measurable.prodMap (G i).cont.measurable)
set_option maxHeartbeats 1600000 in
lemma qap.vH [Fact qa.jL] {c:ℝ≥0∞} (hc:qu c)
  (h:qap M m (jy K c))
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i))
  (hs:qX (fun i=>(M i).fst.map decode) A B):False:=by
 have:=h.label
 have:=h.prob
 let G:=fun i=>(h.thin i).gauge.some
 let T:=fun i=>(G i).equiv.restrictScalars ℝ
 have hp : ∀ i,IsProbabilityMeasure ((M i).fst.map decode):=
  fun i=>jk (by infer_instance) qbc
 have ht:=hs.affine (n:=fun i=>((G i).redraw (M i)).fst.map decode)
  T (fun i=>(G i).delta) (fun i=>(G i).qmF _ (h.valid i))
 exact (h.coupled G).vH hc (Gauge.qiJ G)
  (U:=fun i=>(A i).comp (T i).symm.toLinearMap)
  (V:=fun i=>(B i).comp (T i).symm.toLinearMap)
  (fun i=>(ha i).comp (T i).symm.surjective)
  (fun i=>(hb i).comp (T i).symm.surjective) ht
end qa.qb
end
end
section
section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] (p:Law Ω) {m:Ω→ Measure X} {ν:Measure Y}
def mix (p:Law Ω) (m:Ω→ Measure X):Measure X:=
 ∑ x∈p.space,ENNReal.ofReal (p.wt x) • m x
lemma jI (m:Ω→ Measure X) (s:Set X) :
  p.mix m s = ∑ x∈p.space,ENNReal.ofReal (p.wt x)*m x s:=by
 simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,k86]
lemma qaJ (h : ∀ x∈p.space,IsProbabilityMeasure (m x)) :
  IsProbabilityMeasure (p.mix m):=by
 constructor
 rw [jI]
 have he : ∀ x∈p.space,ENNReal.ofReal (p.wt x)*m x Set.univ =
   ENNReal.ofReal (p.wt x):=by
  intro x hx
  have:=h x hx
  rw [measure_univ,k68]
 rw [Finset.sum_congr rfl he,←ENNReal.ofReal_sum_of_nonneg (fun x hx=>(p.pos x hx).le),
  p.total,ENNReal.ofReal_one]
lemma vo (m:Ω→ Measure X) {f:X→ Y} (hf:Measurable f) :
  (p.mix m).map f=p.mix (fun x=>(m x).map f):=by
 ext s hs
 simp only [Measure.map_apply hf hs,jI]
lemma qcF (m:Ω→ Measure X) (f:X→ℝ≥0∞) :
  ∫⁻ a,f a ∂p.mix m = ∑ x∈p.space,
   ENNReal.ofReal (p.wt x) * ∫⁻ a,f a ∂m x:=by
 simp only [mix,lintegral_finsetSum_measure,lintegral_smul_measure,k86]
lemma qcE (m:Ω→ Measure X) (f:X→ℝ)
  (hf : ∀ x∈p.space,Integrable f (m x)) :
  ∫ a,f a ∂p.mix m=p.avg (fun x=> ∫ a,f a ∂m x):=by
 rw [mix,integral_finsetSum_measure,avg]
 ·apply Finset.sum_congr rfl
  intro x hx
  rw [integral_smul_measure,ENNReal.toReal_ofReal (p.pos x hx).le,k86]
 exact fun x hx=>(hf x hx).smul_measure ENNReal.ofReal_ne_top
lemma qfh (m:Ω→ Measure X) (ν:Measure Y) [SFinite ν] :
  (p.mix m).prod ν=p.mix (fun x=>(m x).prod ν):=by
 ext s hs
 rw [Measure.prod_apply hs,qcF,jI]
 exact Finset.sum_congr rfl fun _ _=>by rw [Measure.prod_apply hs]
lemma qlX (m:Ω→ Measure X) (ν:Measure Y) [SFinite ν] [∀ x,IsProbabilityMeasure (m x)] :
  ν.prod (p.mix m)=p.mix (fun x=>ν.prod (m x)):=by
 have:=p.qaJ (m:=m) (fun _ _=>inferInstance)
 ext s hs
 rw [Measure.prod_apply_symm hs,qcF,jI]
 exact Finset.sum_congr rfl fun _ _=>by rw [Measure.prod_apply_symm hs]
lemma qbw {m n:Ω→ Measure X} (he : ∀ x∈p.space,m x=n x) :
  p.mix m=p.mix n:=
 Finset.sum_congr rfl fun x hx=>by rw [he _ hx]
lemma qdB {s:X→ Prop} (h : ∀ x∈p.space, ∀ᵐ a ∂m x,s a) :
  ∀ᵐ a ∂p.mix m,s a:=by
 rw [ae_iff,jI]
 exact Finset.sum_eq_zero fun x hx=>by rw [ae_iff.mp (h x hx),k73]
lemma qfg (m:Ω→ Measure X) (n:Ω→ Measure Y)
  (h : ∀ x∈p.space,IsProbabilityMeasure (n x)) :
  (p.mix fun x=>(m x).prod (n x)).fst=p.mix m:=by
 rw [Measure.fst,vo _ _ measurable_fst]
 apply qbw
 intro x hx
 have:=h x hx
 exact Measure.fst_prod
lemma qkZ (m:Ω→ Measure X) (n:Ω→ Measure Y)
  (hm : ∀ x∈p.space,IsProbabilityMeasure (m x))
  (h : ∀ x∈p.space,IsProbabilityMeasure (n x)) {Z:Type*} [MeasurableSpace Z]
  {f:X→ Z} (hf:Measurable f) :
  (p.mix fun x=>(m x).prod (n x)).map (Prod.map f id) =
   p.mix (fun x=>((m x).map f).prod (n x)):=by
 rw [vo _ _ (hf.prodMap measurable_id)]
 apply qbw
 intro x hx
 have:=h x hx
 have:=hm x hx
 rw [←Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
end qa.Law
end
section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace qa.Law
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e f: ∀ i,Ω i→ℝ}
lemma qgW {X:Type*} (p:Law X) (f:X→ℝ) :
  |p.avg f| ≤ p.avg (fun x=> |f x|):=by
 refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
 exact fun x hx=>by rw [abs_mul,abs_of_pos (p.pos x hx)]
structure jC (p : ∀ i,Law (Ω i)) (e : ∀ i,Ω i→ℝ):Prop where
 nonneg : ∀ i, ∀ x∈(p i).space,0≤ e i x
 small:Tendsto (fun i=>(p i).avg (e i)) atTop (𝓝 0)
lemma jC.comp (h:jC p e) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop) :
  jC (fun i=>p (φ i)) (fun i=>e (φ i)):=
 ⟨fun i=>h.nonneg (φ i),h.small.comp hφ⟩
lemma jC.uniform (h:jC p e)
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
 simp only [Real.dist_eq,k99] at hi
 exact (hh i).not_gt hi
set_option maxHeartbeats 1600000 in
lemma jC.test (h:jC p e) {B:ℝ} (hb:0≤ B)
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
 rw [Real.dist_eq,k99]
 apply k41 (qgW _ _)
 have ha:(p i).avg (fun x=> |f i x|) ≤
   (p i).avg (fun x=>ε/2+B/δ*e i x):=by
  apply jD
  intro x hx
  by_cases he:e i x < δ
  ·exact (hi x hx he).le.trans (k28
     (k67 (k22 hb hδ.le) (h.nonneg i x hx)))
  apply (hB i x hx).trans (le_add_of_nonneg_of_le (half_pos hε).le _)
  exact (k21 B hδ.ne').symm.le.trans
   (k61 (k37 he) (k22 hb hδ.le))
 rw [qP,qA,jW] at ha
 exact ha.trans_lt (by linarith)
end qa.Law
end
section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace qa.Law
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e f: ∀ i,Ω i→ℝ}
open qa.qb
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] {m: ∀ i,Ω i→ Measure X} {g: ∀ i,Ω i→ Measure Y} {μ:Measure X} {ν:Measure Y}
def vb (p : ∀ i,Law (Ω i)) (e : ∀ i,Ω i→ℝ)
  (g : ∀ i,Ω i→ Measure Y) (ν:Measure Y):Prop:=
 ∀ (φ:ℕ→ℕ),Tendsto φ atTop atTop →
  ∀ x : ∀ i,Ω (φ i),(∀ i,x i∈(p (φ i)).space) →
  Tendsto (fun i=>e (φ i) (x i)) atTop (𝓝 0) →
  Weak atTop (fun i=>g (φ i) (x i)) ν
omit [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] in
lemma vb.comp (h:vb p e g ν) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop) :
  vb (fun i=>p (φ i)) (fun i=>e (φ i)) (fun i=>g (φ i)) ν:=
 fun ψ hψ x hx he=>h (φ ∘ ψ) (hφ.comp hψ) x hx he
set_option maxHeartbeats 1600000 in
lemma vb.joint [IsProbabilityMeasure ν] (h:vb p e g ν) (he:jC p e)
  (hg : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (g i x))
  (hm : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (m i x))
  {s:Set X} (hs:IsCompact s) (hx : ∀ i, ∀ x∈(p i).space, ∀ᵐ z ∂m i x,z∈s)
  (hw:Weak atTop (fun i=>(p i).mix (m i)) μ) :
  Weak atTop (fun i=>(p i).mix (fun x=>(m i x).prod (g i x))) (μ.prod ν):=by
 have:=hw.limit
 refine ⟨fun i=>(p i).qaJ ?_,inferInstance,?_⟩
 ·intro x h'
  have:=hg i x h'
  have:=hm i x h'
  exact inferInstanceAs (IsProbabilityMeasure ((m i x).prod (g i x)))
 apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
 intro f
 let D:=fun i x =>
  (∫ z,f z ∂(m i x).prod (g i x)) - ∫ z,f z ∂(m i x).prod ν
 have hu : ∀ i, ∀ x∈(p i).space, |D i x| ≤ ‖f‖+‖f‖:=by
  intro i x h'
  have:=hg i x h'
  have:=hm i x h'
  rw [←Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (k1 (f.norm_integral_le_norm _)
   (f.norm_integral_le_norm _))
 have hν:Weak (atTop:Filter ℕ) (fun _=>ν) ν:=
  ⟨fun _=>inferInstance,inferInstance,tendsto_const_nhds⟩
 have hD:Tendsto (fun i=>(p i).avg (D i)) atTop (𝓝 0):=by
  refine he.test (by positivity) hu ?_
  intro φ hφ x hh he'
  have h':=h φ hφ x hh he'
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨ξ,θ,hθ,hξ⟩:=qdv
   (m:=fun i=>m (φ (ψ i)) (x (ψ i))) (fun i=>hm _ _ (hh _)) hs
   (fun i=>hx _ _ (hh _))
  refine ⟨θ,?_⟩
  have ht:=(hξ.prod (h'.comp (hψ.comp hθ.tendsto_atTop))).test f
  have ht':=(hξ.prod hν).test f
  rw [←k98 (∫ z,f z ∂ξ.prod ν)]
  exact ht.sub ht'
 have ht:=hD.add ((hw.prod hν).test f)
 rw [zero_add] at ht
 refine ht.congr (fun i=> ?_)
 change (p i).avg (D i)+(∫ z,f z ∂((p i).mix (m i)).prod ν) =
  ∫ z,f z ∂(p i).mix (fun x=>(m i x).prod (g i x))
 rw [qfh,qcE,qcE]
 ·unfold D
  rw [qQ,k93]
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
namespace qa.qb
variable {K:Type} [RCLike K]
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e: ∀ i,Ω i→ℝ} {m: ∀ i,Ω i→ Measure (Line K)} {g: ∀ i,Ω i→ Measure (Row K)} {ν:Measure (Row K)} {P:ℕ→ Measure (Label K)}
def jw {X:Type*} (p:Law X) (m:X→ Measure (Line K)) (g:X→ Measure (Row K)):=
 p.mix (fun x=>(m x).prod (g x))
lemma qcP:Measurable (pack:Line K→ jf K):=
 (show Continuous (pack:Line K→ jf K) from qbA).measurable
lemma qmE {X:Type*} (q:Law X) (M:X→ Measure (Line K)) (G:X→ Measure (Row K))
  (hm : ∀ x∈q.space,IsProbabilityMeasure (M x))
  (hg : ∀ x∈q.space,IsProbabilityMeasure (G x))
  {r:Measure (Label K)} (T:Gauge r) :
  (T.redraw (jw q M G)).map record =
   q.mix (fun x=>((M x).map (pack ∘ T.lift)).prod (G x)):=by
 unfold Gauge.redraw jw
 rw [Measure.map_map qcZ.measurable (T.jY.measurable.prodMap measurable_id)]
 exact q.qkZ M G hm hg (qcP.comp T.jY.measurable)
set_option maxHeartbeats 1600000 in
lemma qnL [IsProbabilityMeasure ν] (h:Law.vb p e g ν)
  (he:Law.jC p e)
  (hm : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (m i x))
  (hg : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (g i x))
  (G : ∀ i,Gauge (P i)) :
  qbU (fun i=>(G i).redraw (jw (p i) (m i) (g i))) ν:=by
 intro φ hφ μ hw
 have hf (i):Measurable (pack ∘ (G i).lift):=
  qcP.comp (G i).jY.measurable
 let u : ∀ i,Ω i→ Measure (jf K):=fun i x=>(m i x).map (pack ∘ (G i).lift)
 have hq (i):((G i).redraw (jw (p i) (m i) (g i))).fst.map pack =
   (p i).mix (u i):=by
  rw [Gauge.qfY,jw,Law.qfg _ _ _ (hg i),
   Measure.map_map qcP (G i).jY.measurable]
  exact (p i).vo _ (hf i)
 simp only [hq] at hw
 simp only [qmE _ _ _ (hm _) (hg _)]
 have hp : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (u i x):=
  fun i x hx=>jk (hm i x hx) (hf i)
 have hs (i) (x) : ∀ᵐ z ∂u i x,z∈shell (Line K):=
  (ae_map_iff (hf i).aemeasurable (show IsClosed (shell (Line K)) from qbG).measurableSet).mpr
   (Eventually.of_forall fun _=>qfy _)
 exact (h.comp hφ.tendsto_atTop).joint (he.comp hφ.tendsto_atTop)
  (fun i=>hg (φ i)) (fun i=>hp (φ i)) qgh (fun i x _=>hs (φ i) x) hw
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
def vd (m:Measure (Label K)):=
 ∀ s:Set (Label K),MeasurableSet s →
  (∀ t:K, ∀ᵐ b ∂volume,(t,b) ∉ s)→ m s=0
def vj (K:Type):={z:Label K × Label K | z.1.1≠z.2.1}
lemma qeh:MeasurableSet (vj K):=
 (k25 continuous_fst.fst continuous_snd.fst).measurableSet
lemma qdA (p:K→ K) (hp:Function.Injective p) :
  ∀ᵐ x ∂volume,p x≠0:=by
 by_cases he : ∃ c,p c=0
 ·obtain ⟨c,hc⟩:=he
  exact (qdr c).mono (fun x hx h=>hx (hp (h.trans hc.symm)))
 exact Eventually.of_forall fun x hx=>he ⟨x,hx⟩
lemma qnA {a:Coeff K} (ha:a.2.2≠0) (t:K) :
  ∀ᵐ b ∂volume,qo a (t,b)≠0:=by
 by_cases h:a.2.2.2=0
 ·have hn:a.2.2.1≠0:=fun e=>ha (Prod.ext e h)
  have hs:=qdA (fun x=>a.1+a.2.1*t+a.2.2.1*x)
   (fun _ _ he=>k66 hn (k4 he))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with x hx
  simpa [qo,h] using hx
 apply (Measure.ae_prod_iff_ae_ae ?_).mpr
 ·filter_upwards with x
  exact qdA (fun y=>qo a (t,(x,y)))
   (fun _ _ he=>k66 h (k4 he))
 exact (k25 (by unfold qo; fun_prop) continuous_const).measurableSet
variable {m:Measure (Label K)} [IsProbabilityMeasure m]
set_option maxHeartbeats 1600000 in
lemma qnZ (hd:(1:ℝ≥0∞)/2≤ m.prod m (vj K)) (c:K) :
  m {z | z.1=c} < (7:ℝ≥0∞)/8:=by
 let s:= {z:Label K | z.1=c}
 have hm:MeasurableSet s:=measurableSet_eq_fun measurable_fst measurable_const
 have h:vj K⊆sᶜ ×ˢ univ ∪ univ ×ˢ sᶜ:=by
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
 change 1/2≤(m.prod m).real (vj K) at hl
 change m.real s < 7/8
 linarith
lemma vd.thin (h:vd m) (hd:(1:ℝ≥0∞)/2≤ m.prod m (vj K)) :
  Thin m:=by
 intro a ha
 by_cases he:a.2.2=0
 ·by_cases hf:a.2.1=0
  ·have hn:a.1≠0:=fun e=>ha (Prod.ext e (Prod.ext hf he))
   simp [qo,he,hf,hn]
  apply k41 _ (qnZ hd (-a.1/a.2.1))
  apply measure_mono
  intro z hz
  simp only [Set.mem_ofPred_eq,qo,he,Prod.fst_zero,Prod.snd_zero,zero_mul,k9] at hz
  exact (eq_div_iff hf).mpr (by linear_combination hz)
 rw [h _ (measurableSet_eq_fun (by unfold qo;fun_prop) measurable_const)
  (fun t=>qnA he t)]
 norm_num
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
variable {Ω:ℕ→ Type*} {p: ∀ i,Law (Ω i)} {e: ∀ i,Ω i→ℝ} {m: ∀ i,Ω i→ Measure (Line K)} {g: ∀ i,Ω i→ Measure (Row K)} {P:ℕ→ Measure (Label K)}
lemma qey {X:Type*} {q:Law X} {M:X→ Measure (Line K)}
  {G:X→ Measure (Row K)}
  (hm : ∀ x∈q.space,IsProbabilityMeasure (M x))
  (hg : ∀ x∈q.space,IsProbabilityMeasure (G x)) :
  IsProbabilityMeasure (jw q M G):=by
 apply Law.qaJ
 intro x hx
 have:=hm x hx
 have:=hg x hx
 infer_instance
set_option maxHeartbeats 1600000 in
lemma qju {X:Type*} {q:Law X} {M:X→ Measure (Line K)}
  {G:X→ Measure (Row K)}
  (hm : ∀ x∈q.space,IsProbabilityMeasure (M x))
  (hg : ∀ x∈q.space,IsProbabilityMeasure (G x))
  (hv : ∀ x∈q.space, ∀ᵐ a ∂M x,goodLine a)
  (hd : ∀ x∈q.space, ∀ᵐ z ∂G x,z.1≠z.2) :
  (jw q M G).map evaluate (vj K)=1:=by
 have:=qey hm hg
 rw [Measure.map_apply vD.measurable qeh,
  ←measure_univ (μ:=jw q M G)]
 apply measure_congr
 apply q.qdB
 intro x hx
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hv x hx),
  Measure.quasiMeasurePreserving_snd.ae (hd x hx)] with z ha ht
 have hne:z∈evaluate ⁻¹' vj K:=by
  intro e
  change z.1.1.1+z.2.1*z.1.2.1=z.1.1.1+z.2.2*z.1.2.1 at e
  exact ht (mul_right_cancel₀ ha (k4 e))
 exact propext (iff_of_true hne (mem_univ z))
lemma Below.qhi {M:ℕ→ Measure (Label K × Label K)}
  (h:Below atTop M (fun i=>(P i).prod (P i)))
  (hp : ∀ i,IsProbabilityMeasure (P i)) (hd : ∀ i,vd (P i))
  (hm : ∀ i,M i (vj K)=1) : ∀ᶠ i in atTop,Thin (P i):=by
 obtain ⟨e,he,hh⟩:=h
 have ht:Tendsto (fun i=>(1:ℝ≥0∞)/2+e i) atTop (𝓝 ((1:ℝ≥0∞)/2)):=by
  simpa using he.const_add ((1:ℝ≥0∞)/2)
 have hs:(1:ℝ≥0∞)/2 < 1:=by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num
 filter_upwards [hh,ht.eventually_lt_const hs] with i hi hi'
 apply (hd i).thin
 have hle:=hi _ qeh
 rw [hm i] at hle
 by_contra! hf
 exact hi'.not_ge (hle.trans (k2 hf.le _))
set_option maxHeartbeats 1600000 in
lemma qjz [Fact qa.jL] {c:ℝ≥0∞} (hc:qu c) [IsProbabilityMeasure (jy K c)]
  (h:Law.vb p e g (jy K c)) (he:Law.jC p e)
  (hm : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (m i x))
  (hg : ∀ i, ∀ x∈(p i).space,IsProbabilityMeasure (g i x))
  (hv : ∀ i, ∀ x∈(p i).space, ∀ᵐ a ∂m i x,goodLine a)
  (hd : ∀ i, ∀ x∈(p i).space, ∀ᵐ z ∂g i x,z.1≠z.2)
  (hp : ∀ i,IsProbabilityMeasure (P i)) (hf : ∀ i,vd (P i))
  (hj:Below atTop (fun i=>(jw (p i) (m i) (g i)).map evaluate)
   (fun i=>(P i).prod (P i)))
  {A B:ℕ→ Mat K→ₗ[ℝ] Row K}
  (ha : ∀ i,Function.Surjective (A i)) (hb : ∀ i,Function.Surjective (B i))
  (hs:qX (fun i=>((p i).mix (m i)).map decode) A B):False:=by
 obtain ⟨N,hN⟩:=eventually_atTop.mp (hj.qhi hp hf
  (fun i=>qju (hm i) (hg i) (hv i) (hd i)))
 let φ:=fun i:ℕ=>i+N
 have hφ:StrictMono φ:=fun i j hij=>Nat.add_lt_add_right hij N
 have ht:=hφ.tendsto_atTop
 let M:=fun i=>jw (p i) (m i) (g i)
 have hM (i):(M i).fst=(p i).mix (m i):=
  (p i).qfg _ _ (hg i)
 have hx:qap (M ∘ φ) (P ∘ φ) (jy K c):=by
  refine ⟨fun i=>qey (hm _) (hg _),fun _=>hp _,inferInstance,
   withDensity_absolutelyContinuous _ _,?_,fun i=>hN _ (Nat.le_add_left _ _),
   qnL (h.comp ht) (he.comp ht) (fun i=>hm (φ i)) (fun i=>hg (φ i)),
   hj.comp ht⟩
  intro i
  rw [Function.comp_apply,hM]
  exact (p _).qdB (hv _)
 have hs':qX (fun i=>((M ∘ φ) i).fst.map decode) (A ∘ φ) (B ∘ φ):=by
  simp only [Function.comp_apply,hM]
  exact hs.comp hφ
 exact hx.vH hc (fun i=>ha (φ i)) (fun i=>hb (φ i)) hs'
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
def zA (x:Row K):=‖x.1‖^2 + ‖x.2‖^2
theorem rowSq_nn (x:Row K):0≤ zA x:=by unfold zA; positivity
lemma qaO:Continuous (zA (K:=K)):=by unfold zA; fun_prop
lemma jr (K:Type) [RCLike K]:dim K=1 ∨ dim K=2:=by
 have hp:0 < dim K:=Module.finrank_pos
 have hb:dim K≤2:=RCLike.finrank_le_two _
 omega
lemma qaP (x:Row K) (r:ℝ):zA (r • x)=r^2*zA x:=by
 simp only [zA,Prod.smul_fst,Prod.smul_snd,norm_smul,k70,Real.norm_eq_abs,sq_abs,k54]
def rowUnit (K:Type) [RCLike K]:=
 volume {x:Row K | zA x < 1}
lemma qmS (K:Type) [RCLike K]:qu (rowUnit K):=by
 constructor
 ·exact (isOpen_lt qaO continuous_const).measure_pos _ ⟨0,by simp [zA]⟩
 refine k41 (measure_mono ?_) (show volume (closedBall (0:Row K) 1) < ∞ from
  measure_closedBall_lt_top)
 intro x hx
 simp only [zA,Set.mem_ofPred_eq] at hx
 simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
 constructor <;> nlinarith [k90 ‖x.1‖,k90 ‖x.2‖]
lemma qmQ {a:ℝ} (ha:0 < a) :
  volume {x:Row K | zA x < a} =
   ENNReal.ofReal (a^dim K)*rowUnit K:=by
 let r:=Real.sqrt a
 have hr:0 < r:=Real.sqrt_pos.mpr ha
 have e:r^2=a:=Real.sq_sqrt ha.le
 have he : {x:Row K | zA x < a} =
   (fun x=>r⁻¹ • x) ⁻¹' {x:Row K | zA x < 1}:=by
  ext x
  simp only [Set.mem_ofPred_eq,mem_preimage,qaP,inv_pow,e,inv_mul_lt_iff₀ ha,k68]
 rw [he,Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'),inv_pow,inv_inv,
  abs_of_pos (k83 hr _),Module.finrank_prod,←two_mul,k80,e]
 rfl
lemma qnR {s a:ℝ} (hs:0 < s) (ha:0 < a) :
  ∫⁻ t:ℝ in Ioi a,ENNReal.ofReal (s*t^(-s-1))=ENNReal.ofReal (a^(-s)):=by
 have hi:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) ha
 rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul s) ?_,
  integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) ha,k93]
 ·congr 1
  field_simp
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':=ha.trans ht
 change 0≤ s*t^(-s-1)
 positivity
def qT (K:Type) [RCLike K] (s:ℝ):=
 ∫⁻ x:Row K,ENNReal.ofReal ((1+zA x)^(-s))
set_option maxHeartbeats 1600000 in
lemma qmk (K:Type) [RCLike K] {s:ℝ} (hs:0 < s) :
  qT K s=(∫⁻ t:ℝ in Ioi 1,ENNReal.ofReal ((s*t^(-s-1)) *
   (t-1)^(dim K)))*rowUnit K:=by
 let f:=fun (x:Row K) (t:ℝ)=>if 1+zA x < t then
  ENNReal.ofReal (s*t^(-s-1)) else 0
 have hm:Measurable (Function.uncurry f):=by
  apply Measurable.ite (measurableSet_lt
   (measurable_const.add (qaO.measurable.comp measurable_fst)) measurable_snd)
   _ measurable_const
  fun_prop
 have he (x:Row K):ENNReal.ofReal ((1+zA x)^(-s)) = ∫⁻ t:ℝ in Ioi 1,f x t:=by
  have hq:=rowSq_nn x
  have hh:Ioi (1+zA x)⊆Ioi 1:=Ioi_subset_Ioi (by linarith)
  rw [←qnR hs (by linarith:0 < 1+zA x)]
  change _ = ∫⁻ t in Ioi 1,(Ioi (1+zA x)).indicator
   (fun t=>ENNReal.ofReal (s*t^(-s-1))) t
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
   inter_eq_left.mpr hh]
 unfold qT
 simp only [he]
 rw [lintegral_lintegral_swap hm.aemeasurable,←lintegral_mul_const _
  (show Measurable (fun t:ℝ=>ENNReal.ofReal (s*t^(-s-1)*(t-1)^dim K)) by fun_prop)]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':1 < t:=ht
 have h0:0 < t:=by linarith
 let U:= {x:Row K | zA x < t-1}
 have hU:MeasurableSet U:=(isOpen_lt qaO continuous_const).measurableSet
 have hf (x:Row K):f x t=U.indicator (fun _=>ENNReal.ofReal (s*t^(-s-1))) x:=by
  simp only [f,U,indicator,Set.mem_ofPred_eq,lt_sub_iff_add_lt,k0 (zA x)]
 simp only [hf,lintegral_indicator_const hU]
 unfold U
 rw [qmQ (by linarith:0 < t-1),←k55,←ENNReal.ofReal_mul (by positivity)]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
set_option maxHeartbeats 1600000 in
lemma oneLayer {s:ℝ} (h:1 < s) :
  ∫⁻ t:ℝ in Ioi 1,ENNReal.ofReal (s*t^(-s-1)*(t-1)^1) =
   ENNReal.ofReal (1/(s-1)):=by
 let f:=fun t:ℝ=>s*(t^(-s) - t^(-s-1))
 have he : ∀ᵐ t:ℝ ∂volume.restrict (Ioi 1),s*t^(-s-1)*(t-1)^1=f t:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0 < t:=lt_trans zero_lt_one ht
  have he:=Real.rpow_add_one hp.ne' (-s-1)
  rw [k93] at he
  unfold f
  rw [he]
  ring
 have h₁:=integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
 have h₂:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
 have hi:IntegrableOn f (Ioi 1):=(h₁.sub h₂).const_mul s
 refine (lintegral_congr_ae (he.mono fun t ht=>congrArg ENNReal.ofReal ht)).trans ?_
 rw [←ofReal_integral_eq_lintegral_ofReal hi ?_]
 ·unfold f
  rw [integral_const_mul,integral_sub h₁ h₂,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow,Real.one_rpow,k93]
  congr 1
  rw [show -s+1 = -(s-1) by ring]
  have hs:0 < s:=by linarith
  have hp:0 < s - 1:=by linarith
  field_simp
  ring
 filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
 have hp:0 < t:=lt_trans zero_lt_one h'
 have hm:0 < t-1:=sub_pos.mpr h'
 have hs:0 < s:=by linarith
 change 0≤ f t
 rw [←ht]
 positivity
set_option maxHeartbeats 1600000 in
lemma twoLayer {s:ℝ} (h:2 < s) :
  ∫⁻ t:ℝ in Ioi 1,ENNReal.ofReal (s*t^(-s-1)*(t-1)^2) =
   ENNReal.ofReal (2/((s-1)*(s-2))):=by
 let f:=fun t:ℝ=>s*(t^(-s+1) - 2*t^(-s)+t^(-s-1))
 have he : ∀ᵐ t:ℝ ∂volume.restrict (Ioi 1),s*t^(-s-1)*(t-1)^2=f t:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0 < t:=lt_trans zero_lt_one ht
  have he:=Real.rpow_add_one hp.ne' (-s-1)
  rw [k93] at he
  unfold f
  rw [Real.rpow_add_one hp.ne',he]
  ring
 have h₁:=integrableOn_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one
 have h₂:=integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
 have h₃:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
 have hi:IntegrableOn f (Ioi 1):=((h₁.sub (h₂.const_mul 2)).add h₃).const_mul s
 refine (lintegral_congr_ae (he.mono fun t ht=>congrArg ENNReal.ofReal ht)).trans ?_
 rw [←ofReal_integral_eq_lintegral_ofReal hi ?_]
 ·unfold f
  rw [integral_const_mul,integral_add (show IntegrableOn (fun t:ℝ=>t^(-s+1)-2*t^(-s)) (Ioi 1) volume from
   h₁.sub (h₂.const_mul 2)) h₃,
   integral_sub h₁ (h₂.const_mul 2),integral_const_mul]
  simp only [integral_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one,
   Real.one_rpow,k93]
  congr 1
  rw [show -s+1+1 = -(s-2) by ring,show -s+1 = -(s-1) by ring]
  have hs:0 < s:=by linarith
  have hp:0 < s - 1:=by linarith
  have hq:0 < s - 2:=by linarith
  field_simp
  ring
 filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
 have hp:0 < t:=lt_trans zero_lt_one h'
 have hs:0 < s:=by linarith
 change 0≤ f t
 rw [←ht]
 positivity
abbrev beta (K:Type) [RCLike K]:ℝ:=dim K
lemma qdJ (K:Type) [RCLike K]:beta K=1 ∨ beta K=2:=by
 rcases jr K with h | h <;> simp [beta,h]
lemma qZ (K:Type) [RCLike K]:0 < beta K:=by
 rcases qdJ K with h | h <;> rw [h] <;> norm_num
lemma qcU (K:Type) [RCLike K] {s:ℝ} (hs:beta K < s) :
  qT K s =
   ENNReal.ofReal (if dim K=1 then 1/(s-1) else 2/((s-1)*(s-2)))*rowUnit K:=by
 rw [qmk K ((qZ K).trans hs)]
 unfold beta at hs
 rcases jr K with h | h
 ·rw [h,Nat.cast_one] at hs
  rw [h,oneLayer hs,if_pos rfl]
 rw [h,Nat.cast_ofNat] at hs
 rw [h,twoLayer hs,if_neg (by decide)]
lemma qfR (K:Type) [RCLike K] {s:ℝ} (hs:beta K < s) :
  qu (qT K s):=by
 rw [qcU K hs]
 refine qu.mul ⟨ENNReal.ofReal_pos.mpr ?_,ENNReal.ofReal_lt_top⟩ (qmS K)
 unfold beta at hs
 rcases jr K with h | h
 ·rw [h,Nat.cast_one] at hs
  rw [if_pos h]
  exact k23 zero_lt_one (sub_pos.mpr hs)
 rw [h,Nat.cast_ofNat] at hs
 rw [if_neg (by omega)]
 exact k23 (by norm_num) (k69 (by linarith) (sub_pos.mpr hs))
lemma qmm (K:Type) [RCLike K] :
  qT K (3*beta K/2) =
  ENNReal.ofReal (beta K+1)*qT K (2*beta K):=by
 have hp:=qZ K
 rw [qcU K (by linarith),qcU K (by linarith:beta K < 2*beta K),
  ←k55,←ENNReal.ofReal_mul (by positivity:0≤ beta K+1)]
 unfold beta
 rcases jr K with h | h <;> norm_num [h]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
section Pair
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace K E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [SFinite (volume:Measure E)] [(volume:Measure E).IsAddLeftInvariant]
def block (a b c d:K) (z:E × E):=(a • z.1+b • z.2,c • z.1+d • z.2)
lemma qgg (a:K) :
  MeasurePreserving (fun z:E × E=>(z.1,a • z.1+z.2)) volume volume:=by
 apply (MeasurePreserving.id (volume:Measure E)).skew_product
  (μc:=volume) (g:=fun x y=>a • x+y)
 ·unfold Function.uncurry
  fun_prop
 exact Eventually.of_forall fun x=>(measurePreserving_add_left _ _).map_eq
lemma shearTop (a:K) :
  MeasurePreserving (fun z:E × E=>(z.1+a • z.2,z.2)) volume volume:=by
 have hh:=Measure.measurePreserving_swap.comp
  ((qgg (E:=E) a).comp Measure.measurePreserving_swap)
 simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,k0] at hh
 exact hh
variable {n:ℕ} (hscale: ∀ r:K,r≠0→ MeasurePreserving (fun x:E=>r • x) (ENNReal.ofReal (‖r‖^n) • volume) volume)
include hscale
omit [SecondCountableTopology E] [BorelSpace E] [(volume:Measure E).IsAddLeftInvariant] in
lemma qiF {a b:K} (ha:a≠0) (hb:b≠0) :
  MeasurePreserving (fun z:E × E=>(a • z.1,b • z.2))
   (ENNReal.ofReal (‖a*b‖^n) • volume) volume:=by
 have h:=(hscale a ha).prod (hscale b hb)
 rw [Measure.prod_smul_left,Measure.prod_smul_right,k88,←ENNReal.ofReal_mul
  (by positivity),←k70,←norm_mul] at h
 exact h
lemma qdO {a b c d:K} (ha:a≠0) (hd : ‖a*d-b*c‖ = 1) :
  MeasurePreserving (block (E:=E) a b c d) volume volume:=by
 let r:=(a*d-b*c)/a
 have he:a*r=a*d-b*c:=k58 _ ha
 have hr:r≠0:=by
  intro h
  rw [←he,h,k73,norm_zero] at hd
  exact zero_ne_one hd
 have h:=qiF hscale ha hr
 rw [he,hd,one_pow,ENNReal.ofReal_one,k77] at h
 have heq:block (E:=E) a b c d=(fun z=>(z.1,(c/a) • z.1+z.2)) ∘
   (fun z=>(a • z.1,r • z.2)) ∘ (fun z:E × E=>(z.1+(b/a) • z.2,z.2)):=by
  ext1 z
  simp only [Function.comp_apply,block,k84,k88,k58 _ ha,
   k21 _ ha]
  refine Prod.ext rfl ?_
  rw [add_assoc,←add_smul,show c/a*b+r=d by unfold r; field_simp;ring]
 rw [heq]
 exact (qgg _).comp (h.comp (shearTop _))
lemma qcc {a b c d:K} (hd : ‖a*d-b*c‖ = 1) :
  MeasurePreserving (block (E:=E) a b c d) volume volume:=by
 by_cases ha:a=0
 ·have hb:b≠0:=by intro h; simp [ha,h] at hd
  have he : ‖b*c-a*d‖ = 1:=by rw [norm_sub_rev,hd]
  have hh:=(qdO hscale hb he).comp Measure.measurePreserving_swap
  simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,block,k0] at hh
  exact hh
 exact qdO hscale ha hd
end Pair
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma area_apply (x y : Row K) : area x y = x.1 * y.2 - x.2 * y.1 := rfl
def gram (z:Mat K):=1+zA z.1+zA z.2 + ‖area z.1 z.2‖^2
lemma qeJ:Continuous (gram (K:=K)):=by
 unfold gram zA
 simp only [area_apply]
 fun_prop
lemma vF (z:Mat K):0 < gram z:=
 k7 (k7 (k7 zero_lt_one
  (rowSq_nn _)) (rowSq_nn _)) (k90 _)
def js (u:Row K) (z:Mat K):=u.1 • z.2 - u.2 • z.1
def turn (u:Row K):=block (E:=K) (conj u.1) (conj u.2) (-u.2) u.1
def turnMat (u:Row K):=block (E:=Row K) (conj u.1) (conj u.2) (-u.2) u.1
lemma qgE (u x:Row K):(turn u x).2=area u x:=by
 simp [turn,block,area,sub_eq_neg_add]
lemma qgC (u:Row K) (z:Mat K):(turnMat u z).2=js u z:=by
 simp [turnMat,block,js,sub_eq_neg_add]
lemma qdq (u:Row K) :
  conj u.1*u.1 - conj u.2*(-u.2)=(zA u:K):=by
 simp [zA,RCLike.conj_mul]
lemma qoj {u:Row K} (hu:zA u=1) :
  MeasurePreserving (turn u) volume volume:=by
 apply qcc (n:=dim K) (fun r hr=>qaK r hr)
 rw [qdq,hu,RCLike.ofReal_one,norm_one]
lemma qdp {u:Row K} (hu:zA u=1) :
  MeasurePreserving (turnMat u) volume volume:=by
 apply qcc (n:=2*dim K) qdf
 rw [qdq,hu,RCLike.ofReal_one,norm_one]
lemma qbN (u x:Row K):zA (turn u x)=zA u*zA x:=by
 apply RCLike.ofReal_injective (K:=K)
 simp only [zA,turn,block,k86,
  RCLike.ofReal_pow,←RCLike.mul_conj,map_add,map_mul,map_neg,starRingEnd_self_apply]
 ring
lemma qoi (u:Row K) (z:Mat K) :
  area (turnMat u z).1 (turnMat u z).2=(zA u:K)*area z.1 z.2:=by
 rw [←qdq]
 simp only [turnMat,block,area_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
  k86]
 ring
lemma qgD {u:Row K} (hu:zA u=1) (z:Mat K) :
  gram (turnMat u z)=gram z:=by
 have h₁:=qbN u (z.1.1,z.2.1)
 have h₂:=qbN u (z.1.2,z.2.2)
 rw [hu,k76] at h₁ h₂
 unfold gram
 rw [qoi,hu,RCLike.ofReal_one,k76]
 simp only [zA,turnMat,turn,block,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
  k86] at h₁ h₂ ⊢
 linarith only [h₁,h₂]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qmR {y:Row K} (h:zA y=0):y=0:=by
 unfold zA at h
 apply Prod.ext <;> apply norm_eq_zero.mp <;> nlinarith [k90 ‖y.1‖,k90 ‖y.2‖]
lemma qoq (y:Row K) :
  ∃ (u:Row K) (a:ℝ),zA u=1∧y=a • u:=by
 by_cases h:zA y=0
 ·exact ⟨(1,0),0,by simp [zA],by rw [qmR h,zero_smul]⟩
 have hp:=lt_of_le_of_ne (rowSq_nn y) (Ne.symm h)
 have hs:=Real.sqrt_pos.mpr hp
 exact ⟨(Real.sqrt (zA y))⁻¹ • y,Real.sqrt (zA y),by
  rw [qaP,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ h],
  (k87 hs.ne' y).symm⟩
lemma qhh (x u:Row K) (a:ℝ) :
  ‖area x (a • u)‖^2=a^2 * ‖area u x‖^2:=by
 have he:area x (a • u)=a • -(area u x):=by
  simp only [area_apply,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul]
  ring
 rw [he,norm_smul,norm_neg,k70,Real.norm_eq_abs,sq_abs]
def damp (a:ℝ) (x:Row K):=((Real.sqrt a)⁻¹ • x.1,x.2)
lemma qiz {a:ℝ} (ha:0 < a) :
  MeasurePreserving (damp (K:=K) a)
   (ENNReal.ofReal (a^(-(beta K/2))) • volume) volume:=by
 have hp:=(Real.sqrt_pos.mpr ha)
 have hm:=(qaK (K:=K) ((↑(Real.sqrt a))⁻¹)
  (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hp.ne'))).prod
  (MeasurePreserving.id (volume:Measure K))
 rw [Measure.prod_smul_left,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_pow] at hm
 rw [Real.rpow_neg ha.le,Real.rpow_div_two_eq_sqrt _ ha.le,beta,Real.rpow_natCast]
 have hd:damp (K:=K) a=Prod.map (fun x:K=>(↑(Real.sqrt a))⁻¹*x) id:=by
  ext1 x
  simp [damp,Prod.map,RCLike.real_smul_eq_coe_mul]
 rw [hd]
 exact hm
set_option maxHeartbeats 1600000 in
lemma qjP (y:Row K) :
  ∃ D:Row K→ Row K,
   MeasurePreserving D
     (ENNReal.ofReal ((1+zA y)^(-(beta K/2))) • volume) volume ∧
   ∀ x,gram (x,y)=(1+zA y)*(1+zA (D x)):=by
 obtain ⟨u,a,hu,hy⟩:=qoq y
 have hp:0 < 1+zA y:=k7 zero_lt_one (rowSq_nn y)
 refine ⟨damp (1+zA y) ∘ turn u,(qiz hp).comp
  ((qoj hu).smul_measure _),?_⟩
 intro x
 have hq:zA (turn u x)=zA x:=by rw [qbN,hu,k76]
 have hr:zA y=a^2:=by rw [hy,qaP,hu,k68]
 have he : ‖area x y‖^2=zA y * ‖(turn u x).2‖^2:=by
  rw [hr,hy,qgE,qhh]
 change 1+zA x+zA y + ‖area x y‖^2=_
 rw [he,←hq]
 have hD (z:Row K):zA (damp (1+zA y) z) =
   (1+zA y)⁻¹ * ‖z.1‖^2 + ‖z.2‖^2:=by
  rw [zA]
  simp only [damp,norm_smul,k70,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le]
 rw [Function.comp_apply,hD]
 change 1+(‖(turn u x).1‖^2 + ‖(turn u x).2‖^2)+_+_=_
 field_simp
 ring
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qeK (y:Row K) (s:ℝ) :
  ∫⁻ x:Row K,ENNReal.ofReal ((gram (x,y))^(-s)) =
   ENNReal.ofReal ((1+zA y)^(beta K/2 - s))*qT K s:=by
 obtain ⟨D,hD,he⟩:=qjP y
 have hm:Measurable (fun x:Row K=>ENNReal.ofReal ((1+zA x)^(-s))):=by unfold zA; fun_prop
 have hh:=hD.lintegral_comp hm
 rw [lintegral_smul_measure,k86] at hh
 have hp:0 < 1+zA y:=k7 zero_lt_one (rowSq_nn y)
 unfold qT
 rw [←hh,←k55,←ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
  ←Real.rpow_add hp,show beta K/2-s+-(beta K/2) = -s by ring,
  ←lintegral_const_mul _ (show Measurable
   (fun x=>ENNReal.ofReal ((1+zA (D x))^(-s))) from hm.comp hD.measurable)]
 apply lintegral_congr
 intro x
 rw [he,Real.mul_rpow hp.le (k5 zero_le_one (rowSq_nn _)),
  ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]
def base (z:Mat K):=gram z^(-(beta K/2))
def qJ (x:Row K):=(1+zA x)^(-(beta K))
def zB (u:Row K) (z:Mat K):=qJ (js u z)
lemma jq (z:Mat K):0 < base z:=Real.rpow_pos_of_pos (vF z) _
lemma jJ (x:Row K):0 < qJ x:=
 Real.rpow_pos_of_pos (k7 zero_lt_one (rowSq_nn _)) _
lemma qmP (x:Row K):qJ x≤1:=
 Real.rpow_le_one_of_one_le_of_nonpos (k28 (rowSq_nn x))
  (neg_nonpos.mpr (qZ K).le)
lemma qaZ:Continuous (base (K:=K)):=
 qeJ.rpow_const (fun z=>Or.inl (vF z).ne')
lemma qoN:Continuous (qJ (K:=K)):=
 (continuous_const.add qaO).rpow_const (fun x =>
  Or.inl (k7 zero_lt_one (rowSq_nn x)).ne')
lemma qks:Continuous (Function.uncurry (zB (K:=K))):=by
 unfold Function.uncurry zB js
 have := qoN (K:=K)
 fun_prop
lemma qgd (K:Type) [RCLike K] :
  ∫⁻ x:Row K,ENNReal.ofReal ((qJ x)^2)=qT K (2*beta K):=by
 unfold qT qJ
 apply lintegral_congr
 intro x
 rw [←Real.rpow_mul_natCast (k5 zero_le_one (rowSq_nn _))]
 norm_num
 ring_nf
lemma qhq (K:Type) [RCLike K] :
  ∫⁻ z:Mat K,ENNReal.ofReal ((base z)^4) =
   qT K (2*beta K)*qT K (3*beta K/2):=by
 have he (z:Mat K):(base z)^4=gram z^(-(2*beta K)):=by
  rw [base,←Real.rpow_mul_natCast (vF _).le]
  norm_num
  ring_nf
 simp only [he]
 have hm:Measurable (fun z:Mat K=>ENNReal.ofReal (gram z^(-(2*beta K)))):=by have := (qeJ (K:=K)).measurable; fun_prop
 rw [show (volume:Measure (Mat K))=volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
 simp only [qeK,show beta K/2-2*beta K=-(3*beta K/2) by ring]
 rw [lintegral_mul_const _ (show Measurable
  (fun y:Row K=>ENNReal.ofReal ((1+zA y)^(-(3*beta K/2)))) by unfold zA; fun_prop),k56]
 rfl
lemma qhs (y:Row K) :
  ∫⁻ x:Row K,ENNReal.ofReal ((base (x,y))^3) =
   ENNReal.ofReal (qJ y)*qT K (3*beta K/2):=by
 have he (z:Mat K):(base z)^3=gram z^(-(3*beta K/2)):=by
  rw [base,←Real.rpow_mul_natCast (vF _).le]
  norm_num
  ring_nf
 simp only [he,qeK,show beta K/2-3*beta K/2= -beta K by ring]
 rfl
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def normMass (K:Type) [RCLike K]:=
 qT K (2*beta K)*qT K (3*beta K/2)
def ja (K:Type) [RCLike K]:=(normMass K).toReal
def vL (K:Type) [RCLike K]:=(qT K (2*beta K)).toReal
lemma qcN (K:Type) [RCLike K]:qu (qT K (2*beta K)):=
 qfR K (by linarith [qZ K])
lemma qcJ (K:Type) [RCLike K]:qu (normMass K):=
 (qcN K).mul (qfR K (by linarith [qZ K]))
lemma qcA (K:Type) [RCLike K]:0 < ja K:=(qcJ K).real
lemma qbz (K:Type) [RCLike K]:0 < vL K:=(qcN K).real
lemma qkp (K:Type) [RCLike K] :
  ja K=(beta K+1)*(vL K)^2:=by
 unfold ja normMass vL
 rw [qmm,ENNReal.toReal_mul,ENNReal.toReal_mul,
  ENNReal.toReal_ofReal (by linarith [qZ K])]
 ring
lemma qmV (K:Type) [RCLike K] :
  ∫⁻ z:Mat K,ENNReal.ofReal (base z^3*qJ z.2)=normMass K:=by
 have hm:Measurable (fun z:Mat K=>ENNReal.ofReal (base z^3*qJ z.2)):=by
  have := (qaZ (K:=K)).measurable
  have := (qoN (K:=K)).measurable
  fun_prop
 rw [show (volume:Measure (Mat K))=volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
 have hi (y:Row K) : ∫⁻ x:Row K,ENNReal.ofReal (base (x,y)^3*qJ y) =
   ENNReal.ofReal (qJ y^2)*qT K (3*beta K/2):=by
  simp only [ENNReal.ofReal_mul (k82 (jq _).le 3)]
  rw [lintegral_mul_const _ (show Measurable
   (fun x:Row K=>ENNReal.ofReal (base (x,y)^3)) by have := (qaZ (K:=K)).measurable; fun_prop),
   qhs,sq,ENNReal.ofReal_mul (jJ _).le]
  ring
 simp only [hi]
 rw [lintegral_mul_const _ (show Measurable
  (fun y:Row K=>ENNReal.ofReal (qJ y^2)) by have := (qoN (K:=K)).measurable; fun_prop),qgd]
 rfl
lemma qbp (u:Row K):Continuous (zB u):=
 by unfold zB js; have := qoN (K:=K); fun_prop
lemma qaB (z:Mat K):Continuous (fun u=>zB u z):=
 by unfold zB js; have := qoN (K:=K); fun_prop
lemma qkq {u:Row K} (hu:zA u=1) :
  ∫⁻ z:Mat K,ENNReal.ofReal (base z^3*zB u z)=normMass K:=by
 rw [←qmV,←(qdp hu).lintegral_comp
  (show Measurable (fun z=>ENNReal.ofReal (base z^3*qJ z.2)) by have := (qaZ (K:=K)).measurable; have := (qoN (K:=K)).measurable; fun_prop)]
 simp only [qgC,base,qgD hu,zB]
lemma qcY {X:Type} [MeasurableSpace X] {μ:Measure X} {f:X→ℝ}
  {a:ℝ≥0∞} (ha:qu a) (hm:Measurable f) (hp : ∀ x,0≤ f x)
  (he : ∫⁻ x,ENNReal.ofReal (f x) ∂μ=a) :
  Integrable f μ ∧ ∫ x,f x ∂μ=a.toReal:=by
 have h:0≤ᵐ[μ] f:=Eventually.of_forall hp
 exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr (he ▸ ha.2)⟩,
  by rw [integral_eq_lintegral_of_nonneg_ae h hm.aestronglyMeasurable,he]⟩
lemma qeW (K:Type) [RCLike K] :
  Integrable (fun y:Row K=>qJ y^2) volume ∧
  ∫ y:Row K,qJ y^2=vL K:=
 qcY (qcN K) (by have := (qoN (K:=K)).measurable; fun_prop) (fun _=>k90 _) (qgd K)
lemma qcb (K:Type) [RCLike K] :
  Integrable (fun z:Mat K=>base z^4) volume ∧
  ∫ z:Mat K,base z^4=ja K:=
 qcY (qcJ K) (by have := (qaZ (K:=K)).measurable; fun_prop) (fun _=>k82 (jq _).le _)
  (qhq K)
lemma qbO {u:Row K} (hu:zA u=1) :
  Integrable (fun z=>base z^3*zB u z) volume ∧
  ∫ z,base z^3*zB u z=ja K:=
 qcY (qcJ K) (by have := (qaZ (K:=K)).measurable; have := (qbp u).measurable; fun_prop)
  (fun _=>k67 (k82 (jq _).le _) (jJ _).le) (qkq hu)
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qdd (x:Row K) : ‖x‖^2≤ zA x:=by
 rw [Prod.norm_def,zA]
 rcases k39 ‖x.1‖ ‖x.2‖ with h|h
 ·rw [max_eq_right h]; exact k27 (k90 _)
 rw [max_eq_left h]; exact k28 (k90 _)
lemma qjQ (z:Mat K) : ‖z‖^2≤ gram z:=by
 rw [Prod.norm_def,gram]
 rcases k39 ‖z.1‖ ‖z.2‖ with h|h
 ·rw [max_eq_right h]
  linarith [qdd z.2,rowSq_nn z.1,k90 ‖area z.1 z.2‖]
 rw [max_eq_left h]
 linarith [qdd z.1,rowSq_nn z.2,k90 ‖area z.1 z.2‖]
lemma vR (K:Type) [RCLike K]:IsCompact {u:Row K | zA u=1}:=by
 refine (isCompact_closedBall (0:Row K) 1).of_isClosed_subset
  (isClosed_eq qaO continuous_const) ?_
 intro x hx
 rw [Metric.mem_closedBall,dist_zero_right]
 change zA x=1 at hx
 nlinarith [qdd x]
lemma qaC (u:Row K) (z:Mat K) : ‖zB u z‖ ≤ 1:=by
 rw [zB,Real.norm_eq_abs,abs_of_pos (jJ _)]
 exact qmP _
def capture (f:Mat K→ℝ) (u:Row K):=∫ z,f z*zB u z
lemma vg {f:Mat K→ℝ} (hi:Integrable f volume) (u:Row K) :
  Integrable (fun z=>f z*zB u z) volume:=by
 simpa only [k56] using hi.bdd_mul (qbp u).aestronglyMeasurable
  (Eventually.of_forall (qaC u))
lemma qdR {f:Mat K→ℝ} (hi:Integrable f volume) :
  Continuous (capture f):=by
 rw [continuous_iff_seqContinuous]
 intro s a ha
 apply tendsto_integral_of_dominated_convergence (fun z=> ‖f z‖)
  (fun n=>(vg hi (s n)).aestronglyMeasurable) hi.norm
 ·intro n
  filter_upwards with z
  rw [norm_mul]
  exact k65 (norm_nonneg _) (qaC _ _)
 filter_upwards with z
 exact tendsto_const_nhds.mul (((qaB z).tendsto _).comp ha)
structure qw (K:Type) [RCLike K] where
 v:Mat K→ℝ
 cont:Continuous v
 supp:HasCompactSupport v
 nn : ∀ z,0≤ v z
 pos:0 < v 0
namespace qw
variable (T:qw K)
def mass:= ∫ z,T.v z^4
def signal:=capture (fun z=>T.v z^3)
lemma vJ {n:ℕ} (hn:n≠0) :
  Integrable (fun z=>T.v z^n) volume:=
 (T.cont.pow n).integrable_of_hasCompactSupport
  (T.supp.comp_left (g:=fun x=>x^n) (zero_pow hn))
lemma qI:0 < T.mass:=
 integral_pos_of_integrable_nonneg_nonzero (T.cont.pow 4) (T.vJ (by decide))
  (fun _=>k82 (T.nn _) _) (k81 _ T.pos.ne')
lemma qbH (u:Row K):0 < T.signal u:=
 integral_pos_of_integrable_nonneg_nonzero ((T.cont.pow 3).mul (qbp u))
  (vg (T.vJ (by decide)) u)
  (fun _=>k67 (k82 (T.nn _) _) (jJ _).le)
  (mul_ne_zero (k81 _ T.pos.ne') (jJ _).ne')
lemma qnx:Continuous T.signal:=
 qdR (T.vJ (by decide))
def gain (u:Row K):=Real.log (T.signal u) -
 3/4*Real.log T.mass - 1/4*Real.log (ja K)
lemma qcs:Continuous T.gain:=
 ((T.qnx.log (fun u=>(T.qbH u).ne')).sub continuous_const).sub continuous_const
end qw
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def crop (N:ℕ) (z:Mat K):=min 1 (max 0 ((N:ℝ)+1-gram z))
lemma qed (N:ℕ):Continuous (crop (K:=K) N):=by
 unfold crop
 have := qeJ (K:=K)
 fun_prop
lemma qcg (N:ℕ):HasCompactSupport (crop (K:=K) N):=by
 apply HasCompactSupport.intro (isCompact_closedBall 0 (N+2:ℝ))
 intro z hz
 rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
 have h:N+1-gram z≤0:=by nlinarith [qjQ z,Nat.cast_nonneg (α:=ℝ) N]
 simp [crop,max_eq_left h]
lemma qaa (N:ℕ) (z:Mat K):crop N z∈Icc (0:ℝ) 1:=
 ⟨le_min zero_le_one (k31 _ _),min_le_left _ _⟩
lemma qbb {N:ℕ} {z:Mat K} (h:gram z≤ N):crop N z=1:=
 min_eq_left (le_max_of_le_right (by linarith))
lemma qiu {φ:Mat K→ℝ} (hφ:HasCompactSupport φ) :
  ∀ᶠ N:ℕ in atTop, ∀ z,φ z≠0→ crop N z=1:=by
 obtain ⟨C,hC⟩:=hφ.isCompact.exists_bound_of_continuousOn qeJ.continuousOn
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN z hz
 exact qbb ((k40 (k26 _) (hC z (subset_tsupport _ hz))).trans hN)
lemma qiv (N:ℕ) {u:Row K} (hu:zA u=1) :
  capture (fun z=>(base z*crop N z)^3) u =
  capture (fun z=>(base z*crop N z)^3) ((1,0):Row K):=by
 let f:=fun z:Mat K=>(base z*crop N z)^3*qJ z.2
 have hf:Continuous f:=by unfold f; have := qaZ (K:=K); have := qed (K:=K) N; have := qoN (K:=K); fun_prop
 have he : ∫ z,f (turnMat u z) = ∫ z,f z:=by
  rw [←integral_map (qdp hu).measurable.aemeasurable hf.aestronglyMeasurable,
   (qdp hu).map_eq]
 simpa only [capture,f,base,crop,qgD hu,qgC,zB,js,
  k77,zero_smul,k99] using he
set_option maxHeartbeats 1600000 in
lemma qhC (K:Type) [RCLike K] :
  Tendsto (fun N=>capture (fun z:Mat K=>(base z*crop N z)^3) (1,0))
   atTop (𝓝 (ja K)):=by
 let u:Row K:=(1,0)
 have hu:zA u=1:=by simp [zA,u]
 rw [←(qbO hu).2]
 apply tendsto_integral_of_dominated_convergence _ _ (qbO hu).1
 ·intro N
  filter_upwards with z
  have hb:=jq z
  have hc:=qaa N z
  have hk:0 < zB u z:=jJ _
  rw [Real.norm_eq_abs,abs_of_nonneg (k67
   (k82 (k67 hb.le hc.1) _) hk.le)]
  exact k62 (k78 (k67 hb.le hc.1)
   (k65 hb.le hc.2) _) hk.le
 ·filter_upwards with z
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (gram z))]
   with N hN
  simp only [qbb (N:=N) (z:=z) hN,k68,u]
 intro N
 exact (show Continuous
  (fun z=>(base z*crop N z)^3*zB u z) by have := qaZ (K:=K); have := qed (K:=K) N; have := qbp u; fun_prop).aestronglyMeasurable
lemma qhB {φ:Mat K→ℝ} (hφ:HasCompactSupport φ) {ε:ℝ} (hε:0 < ε) :
  ∃ N:ℕ,crop N (0:Mat K)=1∧(∀ z,φ z≠0→ crop N z=1) ∧
   ∀ u:Row K,zA u=1 →
   ja K - ε≤ capture (fun z=>(base z*crop N z)^3) u:=by
 obtain ⟨N,h₀,h₁,h₂⟩:=((tendsto_natCast_atTop_atTop.eventually
  (eventually_ge_atTop (gram (0:Mat K)))).and ((qiu hφ).and
   ((qhC K).eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
 exact ⟨N,qbb h₀,h₁,fun u hu=>(qiv N hu).symm ▸ le_of_lt h₂⟩
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
structure jh (K:Type) [RCLike K] where
 φ:Mat K→ℝ
 cont:Continuous φ
 supp:HasCompactSupport φ
 bounds : ∀ z,φ z∈Icc (0:ℝ) 1
namespace jh
variable (B:jh K)
def tilt (t:ℝ) (ht:0 < t) (N:ℕ) (hN:crop N (0:Mat K)=1) :
  qw K where
 v z:=base z*(crop N z+t*B.φ z)
 cont:=qaZ.mul ((qed N).add (continuous_const.mul B.cont))
 supp:=by
  have hs:HasCompactSupport (fun z=>t*B.φ z):=
   B.supp.comp_left (g:=fun x=>t*x) (k73 t)
  exact HasCompactSupport.mul_left ((qcg N).add hs)
 nn z:=k67 (jq _).le
  (k5 (qaa N _).1 (k67 ht.le (B.bounds z).1))
 pos:=k69 (jq _) (k7 (by rw [hN]; norm_num)
  (k67 ht.le (B.bounds _).1))
def testFn (z:Mat K):=base z^3*B.φ z
def moment:= ∫ z,B.testFn z*base z
def response:=capture B.testFn
lemma qav:Continuous B.testFn:=(qaZ.pow _).mul B.cont
lemma qbK:HasCompactSupport B.testFn:=HasCompactSupport.mul_left B.supp
lemma qbL:Integrable B.testFn volume:=
 B.qav.integrable_of_hasCompactSupport B.qbK
lemma qgu (z:Mat K):0≤ B.testFn z:=
 k67 (k82 (jq _).le _) (B.bounds _).1
lemma qcG:Integrable (fun z=>B.testFn z*base z) volume:=
 (B.qav.mul qaZ).integrable_of_hasCompactSupport B.qbK.mul_right
lemma qga {u:Row K} (hu:zA u=1) :
  B.response u∈Icc (0:ℝ) (ja K):=by
 refine ⟨integral_nonneg (fun z=>k67 (B.qgu _) (jJ _).le),?_⟩
 rw [←(qbO hu).2]
 exact integral_mono (vg B.qbL u) (qbO hu).1 (fun z =>
  k62
   (k65 (k82 (jq _).le _) (B.bounds _).2)
   (jJ _).le)
private theorem fourth_bound {a b t:ℝ} (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1)
  (ht:0 < t) (hle:t≤1) :
  (a+t*b)^4≤(1+11*t^2)+4*t*b:=by
 have hp:=k67 ht.le hb.1
 have hs:t*b≤ t:=k65 ht.le hb.2
 have h₁:(t*b)^2≤ t^2:=k78 hp hs _
 have h₂:(t*b)^3≤ t^2:=by
  rw [pow_succ]; exact (k65 (k90 _) (hs.trans hle)).trans h₁
 have h₃:(t*b)^4≤ t^2:=by
  rw [pow_succ]; exact (k65 (k82 hp _) (hs.trans hle)).trans h₂
 have h:=k78 (k5 ha.1 hp) (k2 ha.2 (t*b)) 4
 linarith only [h,h₁,h₂,h₃]
lemma qoa {t:ℝ} (ht:0 < t) (hle:t≤1) {N:ℕ}
  (hN:crop N (0:Mat K)=1) :
  (B.tilt t ht N hN).mass≤(1+11*t^2)*ja K+4*t*B.moment:=by
 rw [←(qcb K).2,moment,←integral_const_mul,←integral_const_mul,
  ←integral_add ((qcb K).1.const_mul _) (B.qcG.const_mul _)]
 refine integral_mono ((B.tilt t ht N hN).vJ (by decide))
  (((qcb K).1.const_mul _).add (B.qcG.const_mul _)) ?_
 intro z
 simp only [tilt,testFn,k70]
 linarith only [k61
  (fourth_bound (qaa N z) (B.bounds z) ht hle) (k82 (jq z).le 4)]
set_option maxHeartbeats 1600000 in
lemma qob {t:ℝ} (ht:0 < t) {N:ℕ} (hN:crop N (0:Mat K)=1)
  (hc : ∀ z,B.φ z≠0→ crop N z=1) (u:Row K) :
  capture (fun z=>(base z*crop N z)^3) u+3*t*B.response u ≤
   (B.tilt t ht N hN).signal u:=by
 have hi:Integrable (fun z:Mat K=>(base z*crop N z)^3) volume:=
  by
   apply Continuous.integrable_of_hasCompactSupport (by have := qaZ (K:=K); have := qed (K:=K) N; fun_prop)
   refine HasCompactSupport.intro (qcg (K:=K) N).isCompact ?_
   intro z hz
   have h0:crop N z=0:=by
     by_contra h
     exact hz (subset_tsupport _ h)
   simp [h0]
 have hj:=(vg B.qbL u).const_mul (3*t)
 rw [response,capture,capture,←integral_const_mul,←integral_add (vg hi u) hj]
 refine integral_mono ((vg hi u).add hj)
  (vg ((B.tilt t ht N hN).vJ (by decide)) u) ?_
 intro z
 simp only [tilt,testFn]
 by_cases hz:B.φ z=0
 ·simp [hz]
 rw [hc _ hz]
 have hp:=k67 ht.le (B.bounds z).1
 have h:1+3*t*B.φ z≤(1+t*B.φ z)^3:=by
  linarith only [k90 (t*B.φ z),k82 hp 3]
 linarith only [k62 (k61 h
  (k82 (jq z).le 3)) (show 0≤ zB u z from (jJ _).le)]
end jh
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qkE {x s:ℝ} (hs : -(1:ℝ)/2≤ s) (hx:1+s≤ x) :
  s - 2*s^2≤ Real.log x:=by
 have hp:0 < 1+s:=by linarith only [hs]
 refine k40 ?_ ((Real.one_sub_inv_le_log_of_pos hp).trans (Real.log_le_log hp hx))
 apply (mul_le_mul_iff_left₀ hp).mp
 rw [sub_mul,sub_mul,inv_mul_cancel₀ hp.ne']
 linarith only [k67 (k90 s) (show 0≤2*s+1 by linarith only [hs])]
lemma qny {x m J t:ℝ} (hJ:0 < J) (hx:0 < x)
  (hm:m∈Icc (0:ℝ) J) (ht:0 < t) (hle:t≤1/4)
  (h:J-t^2*J+3*t*m≤ x) :
  3*t*(m/J) - 19*t^2≤ Real.log x - Real.log J:=by
 have hp:0≤ m/J:=k22 hm.1 hJ.le
 have hq:m/J≤1:=(k20 hJ).mpr hm.2
 let s:=3*t*(m/J)-t^2
 have h₁ : -3*t≤ s:=by
  unfold s
  nlinarith [k67 ht.le hp]
 have h₂:s≤3*t:=by
  unfold s
  nlinarith [k67 ht.le (k97.mpr hq)]
 have h₃ : -(1:ℝ)/2≤ s:=by
  unfold s
  nlinarith [k67 ht.le hp]
 have h₄:1+s≤ x/J:=by
  rw [k30 hJ]
  unfold s
  field_simp
  linarith only [h]
 rw [←Real.log_div hx.ne' hJ.ne']
 refine k40 ?_ (qkE h₃ h₄)
 have ht₂:s^2≤9*t^2:=by
  nlinarith [k67 (k97.mpr h₁) (k97.mpr h₂)]
 unfold s at *
 linarith only [ht₂]
lemma qkO {x n J t:ℝ} (hJ:0 < J) (hx:0 < x)
  (h:x≤(1+11*t^2)*J+4*t*n) :
  Real.log x - Real.log J≤11*t^2+4*t*(n/J):=by
 rw [←Real.log_div hx.ne' hJ.ne']
 refine (Real.log_le_sub_one_of_pos (k23 hx hJ)).trans ?_
 field_simp
 linarith only [h]
lemma jh.qgL (B:jh K) {t:ℝ} (ht:0 < t) (hle:t≤1/4) :
  ∃ T:qw K, ∀ u:Row K,zA u=1 →
   3*t*((B.response u-B.moment)/ja K) - 28*t^2≤ T.gain u:=by
 have hJ:=qcA K
 obtain ⟨N,hN,hc,hb⟩:=qhB B.supp (k69 (k91 ht) hJ)
 let T:=B.tilt t ht N hN
 refine ⟨T,fun u hu=> ?_⟩
 have h₁:=qny hJ (T.qbH u) (B.qga hu) ht hle
  ((k2 (hb _ hu) _).trans (B.qob ht hN hc u))
 have h₂:=qkO hJ T.qI (B.qoa ht (by linarith) hN)
 rw [qw.gain,sub_div]
 linarith only [h₁,h₂,k90 t]
lemma qon (K:Type) [RCLike K] {ε:ℝ} (hε:0 < ε) :
  ∃ T:qw K, ∀ u,zA u=1 → -ε≤ T.gain u:=by
 let B:jh K:=⟨fun _=>0,continuous_const,HasCompactSupport.zero,
  fun _=>⟨k38,zero_le_one⟩⟩
 let t:=min (1/4:ℝ) (ε/28)
 have ht:0 < t:=by unfold t; positivity
 obtain ⟨T,hT⟩:=B.qgL ht (min_le_left _ _)
 have h:28*t^2≤ε:=by
  nlinarith [show t≤1/4 from min_le_left _ _,show t≤ε/28 from min_le_right _ _]
 refine ⟨T,fun u hu=>k40 ?_ (hT u hu)⟩
 have hm:B.moment=0:=by simp [B,jh.moment,jh.testFn]
 have hr:=k22 (B.qga hu).1 (qcA K).le
 rw [hm,k99]
 linarith only [h,k67 ht.le hr]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
structure qO (ν:Measure (Row K)):Prop where
 prob:IsProbabilityMeasure ν
 unit : ∀ᵐ u ∂ν,zA u=1
 tests : ∀ T:qw K, ∫ u,T.gain u ∂ν≤0
def kbar (ν:Measure (Row K)) (z:Mat K):=∫ u,zB u z ∂ν
lemma qeU (ν:Measure (Row K)) [IsFiniteMeasure ν] :
  Continuous (kbar ν):=by
 rw [continuous_iff_seqContinuous]
 intro s a ha
 apply tendsto_integral_of_dominated_convergence (fun _=>1)
  (fun n=>(qaB (s n)).aestronglyMeasurable) (integrable_const _)
  (fun _=>Eventually.of_forall fun _=>qaC _ _)
 filter_upwards with u
 exact ((qbp u).tendsto _).comp ha
lemma qgI {ν:Measure (Row K)} [IsFiniteMeasure ν]
  (hu : ∀ᵐ u ∂ν,zA u=1) {f:Row K→ℝ} (hf:Continuous f) :
  Integrable f ν:=by
 obtain ⟨C,hC⟩:=(vR K).exists_bound_of_continuousOn hf.continuousOn
 exact (integrable_const C).mono' hf.aestronglyMeasurable (hu.mono fun u h=>hC _ h)
set_option maxHeartbeats 1600000 in
lemma qO.qld {ν:Measure (Row K)} (h:qO ν) (B:jh K) :
  ∫ u,B.response u ∂ν≤ B.moment:=by
 have:=h.prob
 have hi:Integrable B.response ν:=qgI h.unit (qdR B.qbL)
 by_contra! hlt
 let a:=((∫ u,B.response u ∂ν)-B.moment)/ja K
 have ha:0 < a:=k23 (sub_pos.mpr hlt) (qcA K)
 let t:=min (1/4:ℝ) (a/28)
 have ht:0 < t:=by unfold t; positivity
 obtain ⟨T,hT⟩:=B.qgL ht (min_le_left _ _)
 have h₁:=(integral_mono_ae
  ((((hi.sub (integrable_const B.moment)).div_const (ja K)).const_mul (3*t)).sub
   (integrable_const (28*t^2)))
  (qgI h.unit T.qcs) (h.unit.mono hT)).trans (h.tests T)
 simp only [Pi.sub_apply] at h₁
 have hj:Integrable (fun x=>3*t*((B.response x-B.moment)/ja K)) ν:=
  ((hi.sub (integrable_const B.moment)).div_const (ja K)).const_mul _
 rw [integral_sub hj
  (integrable_const _),integral_const_mul,integral_div,integral_sub hi (integrable_const _),
  integral_const,integral_const,probReal_univ,k77,k77] at h₁
 change 3*t*a - 28*t^2≤0 at h₁
 nlinarith [show t≤ a/28 from min_le_right _ _]
lemma jh.qkj (B:jh K) (ν:Measure (Row K))
  [IsFiniteMeasure ν] :
  ∫ u,B.response u ∂ν = ∫ z,B.testFn z*kbar ν z:=by
 let f (u:Row K) (z:Mat K):=B.testFn z*zB u z
 have hm:Continuous (Function.uncurry f):=
  (B.qav.comp continuous_snd).mul qks
 have hi:Integrable (Function.uncurry f) (ν.prod volume):=by
  refine (B.qbL.norm.comp_snd ν).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖B.testFn x.2*zB x.1 x.2‖ ≤ _
  rw [norm_mul]
  exact k65 (norm_nonneg _) (qaC _ _)
 change (∫ u, ∫ z,f u z ∂volume ∂ν)=_
 rw [integral_integral_swap hi]
 simp only [f,integral_const_mul,kbar]
lemma qO.weighted {ν:Measure (Row K)} (h:qO ν) (B:jh K) :
  ∫ z,B.testFn z*(kbar ν z - base z)≤0:=by
 have:=h.prob
 have hi:Integrable (fun z=>B.testFn z*kbar ν z) volume:=
  (B.qav.mul (qeU ν)).integrable_of_hasCompactSupport B.qbK.mul_right
 simp only [k71,integral_sub hi B.qcG,←B.qkj]
 exact sub_nonpos.mpr (h.qld B)
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
set_option maxHeartbeats 1600000 in
lemma qO.bound {ν:Measure (Row K)} (h:qO ν) (z:Mat K) :
  kbar ν z≤ base z:=by
 have:=h.prob
 by_contra! hl
 obtain ⟨N,hN⟩:=exists_nat_ge (gram z)
 let F:=fun x=>kbar ν x - base x
 have hc:Continuous F:=(qeU ν).sub qaZ
 let g:=fun x=>min 1 (max 0 (F x))
 let B:jh K:=
  {φ:=fun x=>crop N x*g x
   cont:=(qed N).mul (continuous_const.min (continuous_const.max hc))
   supp:=HasCompactSupport.mul_right (qcg N)
   bounds:=fun x=>⟨k67 (qaa N _).1
     (le_min zero_le_one (k31 _ _)),(k65 (qaa N x).1
      (min_le_left _ _)).trans (qaa N _).2⟩ }
 have hnn:0≤(fun x=>B.testFn x*F x):=by
  intro x
  rcases k39 0 (F x) with hp|hp
  ·exact k67 (B.qgu _) hp
  change 0≤ B.testFn x*F x
  simp [jh.testFn,B,g,max_eq_left hp]
 have hp:0 < F z:=sub_pos.mpr hl
 have hz:B.testFn z*F z≠0:=by
  have hg:0 < g z:=lt_min one_pos (lt_max_of_lt_right hp)
  exact (k69 (k69 (k83 (jq _) _)
   (k69 (show 0 < crop N z by rw [qbb hN]; exact one_pos) hg)) hp).ne'
 have ht:=B.qav.mul hc
 exact (h.weighted B).not_gt (integral_pos_of_integrable_nonneg_nonzero ht
  (ht.integrable_of_hasCompactSupport B.qbK.mul_right) hnn hz)
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def zF (u:Row K):K:=u.2/u.1
def rootRad (v:K):=(Real.sqrt (1+‖v‖^2)^dim K)⁻¹
lemma qaN:Measurable (zF (K:=K)):=by unfold zF; fun_prop
lemma qmo {u:Row K} (h:u.1≠0) :
  ContinuousAt zF u:=continuous_snd.continuousAt.div continuous_fst.continuousAt h
lemma qgb:Continuous (rootRad (K:=K)):=by
 unfold rootRad
 exact Continuous.inv₀ (by fun_prop) (fun _=>by positivity)
lemma qdc (v:K):0 < rootRad v:=by unfold rootRad; positivity
lemma qbF (v:K):rootRad v^2=((1+‖v‖^2)^dim K)⁻¹:=by
 unfold rootRad
 rw [inv_pow,←k80,k56 (dim K),k80,Real.sq_sqrt (by positivity)]
lemma qmO {u:Row K} (hu:zA u=1) (h:u.1≠0) :
  rootRad (zF u) = ‖u.1‖ ^ dim K:=by
 have hp:=norm_pos_iff.mpr h
 have he:1+‖zF u‖^2=(‖u.1‖^2)⁻¹:=by
  rw [zF,norm_div,div_pow]
  field_simp
  exact hu
 rw [rootRad,he,Real.sqrt_inv,Real.sqrt_sq hp.le,inv_pow,inv_inv]
lemma qgc (K:Type) [RCLike K] :
  Integrable (fun v:K=>rootRad v^2) volume:=by
 simp only [qbF]
 have hi:=integrable_rpow_neg_one_add_norm_sq (E:=K) (μ:=volume) (r:=2*beta K)
  (show beta K < 2*beta K by linarith [qZ K])
 have he (v:K):(1+‖v‖^2)^(-(2*beta K)/2)=((1+‖v‖^2)^dim K)⁻¹:=by
  rw [show -(2*beta K)/2 = -beta K by ring,Real.rpow_neg (by positivity),beta,Real.rpow_natCast]
 simpa only [he] using hi
def jV (K:Type) [RCLike K]:=∫⁻ v:K,radial (dim K) v
lemma qbD (v:K):radial (dim K) v=ENNReal.ofReal (rootRad v^2):=by
 rw [qbF,radial]
lemma vf (K:Type) [RCLike K]:qu (jV K):=by
 have hp:=integral_pos_of_integrable_nonneg_nonzero (qgb.pow 2) (qgc K)
  (fun _=>k90 _) (x:=0) (k81 _ (qdc 0).ne')
 unfold jV
 simp only [qbD]
 rw [←ofReal_integral_eq_lintegral_ofReal (qgc K) (Eventually.of_forall fun x =>
  k90 _)]
 exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩
lemma qhr (z:Mat K):base z=(Real.sqrt (gram z)^dim K)⁻¹:=by
 rw [base,Real.rpow_neg (vF z).le,show beta K/2=1/2*beta K by ring,
  Real.rpow_mul_natCast (vF z).le,Real.sqrt_eq_rpow]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qO.lbound {ν:Measure (Row K)} (h:qO ν) (z:Mat K) :
  ∫⁻ u,ENNReal.ofReal (zB u z) ∂ν≤ ENNReal.ofReal (base z):=by
 have:=h.prob
 have hi:=(integrable_const (μ:=ν) (1:ℝ)).mono' (qaB z).aestronglyMeasurable
  (Eventually.of_forall fun u=>qaC u z)
 rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u=>(jJ _).le)]
 exact ENNReal.ofReal_le_ofReal (h.bound z)
lemma qdH (z:Mat K) {r a:ℝ} (hr:0 < r) (ha:0 < a)
  (hz:r^2*a≤ gram z):r^dim K*base z≤(Real.sqrt a^dim K)⁻¹:=by
 have hs:=Real.sqrt_le_sqrt hz
 rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le] at hs
 have h:=k78 (k67 hr.le (Real.sqrt_nonneg _)) hs (dim K)
 rw [k70] at h
 rw [qhr]
 have hp:=vF z
 field_simp
 exact h
set_option maxHeartbeats 1600000 in
lemma qO.qfl {ν:Measure (Row K)} (h:qO ν) :
  ∀ᵐ u ∂ν,u.1≠0:=by
 have hn:dim K≠0:=by rcases jr K with h | h <;> omega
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
  simp only [z,gram,zA,Prod.fst_zero,Prod.snd_zero,norm_zero,RCLike.norm_ofReal,sq_abs]
  linarith [k90 ‖area (0:Row K) ((↑r:K),0)‖]
 have hh:=qdH z hr zero_lt_one hb
 simp only [Real.sqrt_one,one_pow,inv_one] at hh
 have hu:base z≤(r^dim K)⁻¹:=by
  rw [←k74,k30 (by positivity),k56]; exact hh
 refine k40 ?_ ((h.lbound z).trans (ENNReal.ofReal_le_ofReal hu))
 rw [←setLIntegral_one]
 apply k40 _ (setLIntegral_le_lintegral (s:={u:Row K | u.1=0}) _)
 apply setLIntegral_mono (qaB z).measurable.ennreal_ofReal
 intro u hu
 change u.1=0 at hu
 simp [zB,js,hu,z,qJ,zA]
def column (r:ℝ) (v:K):Mat K:=((↑r,0),(↑r*v,0))
lemma qhp {r:ℝ} (hr:0 < r) (v:K) :
  r^dim K*base (column r v)≤ rootRad v:=by
 apply qdH _ hr (by positivity)
 simp only [gram,zA,column,area_apply,zero_mul,k73,k99,norm_zero,norm_mul,
  RCLike.norm_ofReal,k70,sq_abs]
 linarith
lemma qkt (r:ℝ) (v:K) (u:Row K) :
  ENNReal.ofReal (zB u (column r v)) =
   radial (dim K) ((↑r:K)*(u.1*v-u.2)):=by
 have he:js u (column r v)=((↑r:K)*(u.1*v-u.2),0):=by
  ext1 <;> simp [js,column]
  ring
 rw [zB,he,qJ,Real.rpow_neg (k5 zero_le_one (rowSq_nn _)),beta,Real.rpow_natCast,radial]
 simp [zA]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def ray (r:ℝ) (u:Row K) (v:K):=
 ENNReal.ofReal (r^dim K*rootRad v)*radial (dim K) ((↑r:K)*(u.1*v-u.2))
lemma qcV (r:ℝ):Measurable (Function.uncurry (ray (K:=K) r)):=by
 unfold Function.uncurry ray radial
 have := (qgb (K:=K)).measurable
 fun_prop
lemma qO.qmw {ν:Measure (Row K)} (h:qO ν)
  {r:ℝ} (hr:0 < r) (v:K) :
  ∫⁻ u,ray r u v ∂ν≤ radial (dim K) v:=by
 simp only [ray,←qkt]
 rw [lintegral_const_mul _ (qaB _).measurable.ennreal_ofReal,qbD]
 refine k40 (k63 (h.lbound _) _) ?_
 rw [←ENNReal.ofReal_mul (k67 (k82 hr.le _) (qdc v).le),sq,
  mul_right_comm]
 exact ENNReal.ofReal_le_ofReal
  (k62 (qhp hr v) (qdc _).le)
lemma qO.lray {ν:Measure (Row K)} (h:qO ν)
  {r:ℝ} (hr:0 < r) (s:Set K) :
  ∫⁻ u, ∫⁻ v in s,ray r u v ∂volume ∂ν ≤ ∫⁻ v in s,radial (dim K) v:=by
 have:=h.prob
 rw [lintegral_lintegral_swap (qcV r).aemeasurable]
 exact lintegral_mono (h.qmw hr)
def zoom (r:ℝ) (u:Row K) (x:K):=
 zF u+((↑r:K)*u.1)⁻¹*x
lemma qgS (u:Row K) (x:K) :
  Tendsto (fun r=>zoom r u x) atTop (𝓝 (zF u)):=by
 have ht:Tendsto (fun r:ℝ=>(↑r:K)⁻¹) atTop (𝓝 0):=by
  simpa only [Function.comp_def,RCLike.ofReal_inv,RCLike.ofReal_zero] using
   (RCLike.continuous_ofReal (K:=K)).continuousAt.tendsto.comp
     (tendsto_inv_atTop_zero (𝕜:=ℝ))
 simpa only [zoom,mul_inv,zero_mul,k9] using
  (tendsto_const_nhds (x:=zF u)).add ((ht.mul (tendsto_const_nhds
   (x:=u.1⁻¹))).mul (tendsto_const_nhds (x:=x)))
lemma qoJ {r:ℝ} (hr:0 < r) {u:Row K} (hu:u.1≠0) :
  MeasurePreserving (zoom r u)
   (ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) • volume) volume:=by
 have h:=(measurePreserving_add_left (volume:Measure K) (zF u)).comp
  (qaK ((↑r:K)*u.1)⁻¹ (inv_ne_zero (mul_ne_zero
   (RCLike.ofReal_ne_zero.mpr hr.ne') hu)))
 rwa [norm_inv,norm_mul,RCLike.norm_ofReal,abs_of_pos hr] at h
lemma qoH {r:ℝ} (hr:0 < r) {u:Row K} (hu:u.1≠0) (x:K) :
  ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K)*ray r u (zoom r u x) =
   ENNReal.ofReal (((‖u.1‖^dim K)⁻¹)*rootRad (zoom r u x))*radial (dim K) x:=by
 have hn:(↑r:K)≠0:=RCLike.ofReal_ne_zero.mpr hr.ne'
 have he:(↑r:K)*(u.1*zoom r u x-u.2)=x:=by
  unfold zoom zF
  field_simp
  ring
 rw [ray,he,←k55,←ENNReal.ofReal_mul (by positivity)]
 congr 2
 rw [inv_pow,k70]
 field_simp
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qoI {u:Row K} (hu:zA u=1) (hn:u.1≠0)
  {s:Set K} (hs:IsOpen s) (hm:zF u∈s) (x:K) :
  Tendsto (fun r:ℝ=>ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
   s.indicator (ray r u) (zoom r u x)) atTop (𝓝 (radial (dim K) x)):=by
 have hh:=(tendsto_const_nhds (x:=(‖u.1‖^dim K)⁻¹)).mul
  ((qgb.tendsto _).comp (qgS u x))
 rw [qmO hu hn,inv_mul_cancel₀ (k81 _ (norm_ne_zero_iff.mpr hn))] at hh
 have ht:=ENNReal.Tendsto.mul_const (b:=radial (dim K) x) (ENNReal.tendsto_ofReal hh)
  (Or.inl (by simp))
 rw [ENNReal.ofReal_one,k76] at ht
 apply ht.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ),(qgS u x).eventually (hs.mem_nhds hm)]
  with r hr hr'
 rw [indicator_of_mem hr',qoH hr hn]
 rfl
set_option maxHeartbeats 1600000 in
lemma qmx {u:Row K} (hu:zA u=1) (hn:u.1≠0)
  {s:Set K} (hs:IsOpen s) (hm:zF u∈s) :
  jV K≤ liminf (fun r=> ∫⁻ v in s,ray r u v) atTop:=by
 let f:=fun (r:ℝ) (x:K)=>ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
   s.indicator (ray r u) (zoom r u x)
 have hf (r:ℝ):Measurable (s.indicator (ray r u)):=
  ((qcV r).comp (measurable_const.prodMk measurable_id)).indicator hs.measurableSet
 have hz (r:ℝ):Measurable (zoom r u):=by unfold zoom; fun_prop
 have he : ∀ᶠ r in atTop,(∫⁻ x,f r x) = ∫⁻ v in s,ray r u v:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [←lintegral_indicator hs.measurableSet,←(qoJ hr hn).lintegral_comp (hf r),
   lintegral_smul_measure,k86,←lintegral_const_mul _ (show Measurable (fun x=>s.indicator (ray r u) (zoom r u x)) from (hf r).comp (hz r))]
 rw [←liminf_congr he]
 refine k40 ?_ (lintegral_liminf_le (f:=f)
  (fun r=>measurable_const.mul ((hf r).comp (hz r))))
 exact lintegral_mono (fun x=>(qoI hu hn hs hm x).liminf_eq.ge)
set_option maxHeartbeats 1600000 in
lemma qO.qmr {ν:Measure (Row K)} (h:qO ν)
  {s:Set K} (hs:IsOpen s) :
  jV K*ν.map zF s ≤ ∫⁻ v in s,radial (dim K) v:=by
 have:=h.prob
 rw [Measure.map_apply qaN hs.measurableSet,←setLIntegral_const,
  ←lintegral_indicator (qaN hs.measurableSet)]
 have hm (r:ℝ):Measurable (fun u:Row K=> ∫⁻ v in s,ray r u v):=
  (qcV r).lintegral_prod_right
 refine k40 ?_ ((lintegral_liminf_le (μ:=ν) (u:=atTop) hm).trans
  (k40 (liminf_le_limsup (f:=atTop)) (limsup_le_of_le (h:=?_))))
 ·refine lintegral_mono_ae ?_
  filter_upwards [h.unit,h.qfl] with u hu hn
  by_cases hx:zF u∈s
  ·rw [indicator_of_mem (mem_preimage.mpr hx)]
   exact qmx hu hn hs hx
  rw [indicator_of_notMem (show u ∉ zF ⁻¹' s from hx)]
  exact bot_le
 filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
 exact h.lray hr s
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def dirMass (K:Type) [RCLike K]:Measure K:=
 volume.withDensity (radial (dim K))
def vv (K:Type) [RCLike K]:Measure K:=
 (jV K)⁻¹ • dirMass K
lemma qej (K:Type) [RCLike K]:dirMass K univ=jV K:=by
 rw [dirMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
 rfl
instance dirMass_fin (K:Type) [RCLike K]:IsFiniteMeasure (dirMass K):=
 ⟨by rw [qej]; exact (vf K).2⟩
instance standardDir_prob (K:Type) [RCLike K]:IsProbabilityMeasure (vv K):=
 ⟨by rw [vv,Measure.smul_apply,k86,qej,
  ENNReal.inv_mul_cancel (vf K).1.ne' (vf K).2.ne]⟩
lemma qO.standard {ν:Measure (Row K)} (h:qO ν) :
  ν.map zF=vv K:=by
 have:=h.prob
 have:=jk h.prob qaN
 apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
 refine Measure.le_iff.mpr (fun s _=> ?_)
 rw [s.measure_eq_iInf_isOpen (vv K)]
 refine le_iInf fun U=>le_iInf fun hs=>le_iInf fun hU =>
  (measure_mono hs).trans ?_
 rw [vv,Measure.smul_apply,k86,dirMass,withDensity_apply _ hU.measurableSet]
 have hh:=k63 (h.qmr hU) (jV K)⁻¹
 rwa [ENNReal.inv_mul_cancel_left (vf K).1.ne' (vf K).2.ne] at hh
def joinWt (u v:Row K):ℝ:= ‖area u v‖^(2*dim K)
def unitDir (s:K):Row K:=(Real.sqrt (1+‖s‖^2))⁻¹ • ((1,s):Row K)
def slopeWt (z:Row K):=joinWt (unitDir z.1) (unitDir z.2)
lemma qaR (s:K):zA (unitDir s)=1:=by
 rw [unitDir,qaP,inv_pow,Real.sq_sqrt (by positivity)]
 simp only [zA,norm_one,one_pow]
 exact inv_mul_cancel₀ (by positivity)
lemma qmt (s:K):zF (unitDir s)=s:=by
 have hp:0 < Real.sqrt (1+‖s‖^2):=by positivity
 simp only [zF,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,
  k68,RCLike.ofReal_inv]
 have hn:=RCLike.ofReal_ne_zero (K:=K) |>.mpr hp.ne'
 field_simp
lemma vP:Continuous (unitDir (K:=K)):=by
 have hh:Continuous (fun s:K=>(Real.sqrt (1+‖s‖^2))⁻¹):=
  Continuous.inv₀ (by fun_prop) (fun _=>by positivity)
 exact hh.smul (continuous_const.prodMk continuous_id)
lemma qbJ:Continuous (slopeWt (K:=K)):=by
 unfold slopeWt joinWt
 simp only [area_apply]
 have hs:Continuous (fun z:Row K=>unitDir z.1):=vP.comp continuous_fst
 have ht:Continuous (fun z:Row K=>unitDir z.2):=vP.comp continuous_snd
 exact ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)).norm.pow _
lemma qeT (u v:Row K):0≤ joinWt u v:=k82 (norm_nonneg _) _
lemma qko {u v:Row K} (hu:zA u=1) (hv:zA v=1) :
  joinWt u v≤1:=by
 have h:=qbN u v
 rw [hu,hv,k76,zA,qgE] at h
 have hh : ‖area u v‖ ≤ 1:=by nlinarith [k90 ‖(turn u v).1‖]
 exact pow_le_one₀ (norm_nonneg _) hh
lemma qnE (z:Row K):slopeWt z≤1:=
 qko (qaR _) (qaR _)
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qgp (z:Row K) :
  slopeWt z = ‖z.1-z.2‖^(2*dim K)*(rootRad z.1^2*rootRad z.2^2):=by
 let a:=(Real.sqrt (1+‖z.1‖^2))⁻¹
 let b:=(Real.sqrt (1+‖z.2‖^2))⁻¹
 have ha:0 < a:=by unfold a; positivity
 have hb:0 < b:=by unfold b; positivity
 have he:area (unitDir z.1) (unitDir z.2)=(a:K)*(b:K)*(z.2-z.1):=by
  simp only [area_apply,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,a,b]
  ring
 rw [slopeWt,joinWt,he,norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,
  abs_of_pos ha,abs_of_pos hb,norm_sub_rev,k70,k70]
 rw [k56 2 (dim K),k80 a,k80 b]
 simp only [a,b,inv_pow,rootRad]
 ring
lemma qnD (z:Row K) :
  ENNReal.ofReal (slopeWt z)=jac z.1 z.2 *
   (radial (dim K) z.1*radial (dim K) z.2):=by
 rw [qgp,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (k90 _),
  jac,qbD,qbD]
lemma qml (s:K) :
  radial (2*dim K) s=radial (dim K) s^2:=by
 rw [radial,radial,k56 2,k80,←inv_pow,ENNReal.ofReal_pow (by positivity)]
def pairLaw (μ:Measure K) (a:ℝ):=
 (μ.prod μ).withDensity (fun z=>ENNReal.ofReal (a*slopeWt z))
def vq (K:Type) [RCLike K]:=
 ENNReal.ofReal (beta K+1)*((jV K)⁻¹*(jV K)⁻¹)
lemma qlE (K:Type) [RCLike K]:qu (vq K):=by
 have hr:=(vf K).inv
 exact qu.mul ⟨ENNReal.ofReal_pos.mpr (by linarith [qZ K]),ENNReal.ofReal_lt_top⟩
  (hr.mul hr)
set_option maxHeartbeats 1600000 in
lemma qlK (K:Type) [RCLike K] :
  pairLaw (vv K) (beta K+1)=jy K (vq K):=by
 have hr:Measurable (radial (K:=K) (dim K)):=by unfold radial; fun_prop
 have hm:Measurable (fun z:Row K=>ENNReal.ofReal ((beta K+1)*slopeWt z)):=
  (measurable_const.mul qbJ.measurable).ennreal_ofReal
 unfold pairLaw vv
 rw [Measure.prod_smul_left,Measure.prod_smul_right,dirMass,prod_withDensity hr hr,
  withDensity_smul_measure,withDensity_smul_measure,
  ←withDensity_mul _ (show Measurable (fun z:Row K=>radial (dim K) z.1*radial (dim K) z.2) from (hr.comp measurable_fst).mul (hr.comp measurable_snd)) hm,
  ←withDensity_smul' _ _ (vf K).inv.2.ne,
  ←withDensity_smul' _ _ (vf K).inv.2.ne]
 unfold jy
 apply withDensity_congr_ae
 filter_upwards with z
 simp only [Pi.smul_apply,k86,Pi.mul_apply,qgo,vq,
  ENNReal.ofReal_mul (show 0≤ beta K+1 by linarith [qZ K]),qnD,qml]
 ring
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
lemma qoA {X:Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] {m:ℕ→ Measure X} {μ:Measure X}
  (hm : ∀ i,IsProbabilityMeasure (m i))
  (h : ∀ f:BoundedContinuousFunction X ℝ,
   Tendsto (fun i=> ∫ x,f x ∂m i) atTop (𝓝 (∫ x,f x ∂μ))) :
  Weak atTop m μ:=by
 have hp:IsProbabilityMeasure μ:=by
  have ht:=h 1
  have : ∀ i,IsProbabilityMeasure (m i):=hm
  change Tendsto (fun i=> ∫ _:X,(1:ℝ) ∂m i) atTop (𝓝 (∫ _:X,(1:ℝ) ∂μ)) at ht
  simp only [integral_const,k86,k68,
   probReal_univ] at ht
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp (tendsto_nhds_unique ht tendsto_const_nhds)⟩
 exact ⟨hm,hp,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h⟩
lemma qfz (μ:Measure K) {a:ℝ} (ha:0≤ a) (f:Row K→ℝ) :
  ∫ z,f z ∂pairLaw μ a=a * ∫ z,slopeWt z*f z ∂μ.prod μ:=by
 have hm:Measurable (fun z:Row K=>ENNReal.ofReal (a*slopeWt z)):=
  (measurable_const.mul qbJ.measurable).ennreal_ofReal
 rw [pairLaw,integral_withDensity_eq_integral_toReal_smul hm
  (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top),←integral_const_mul]
 apply integral_congr_ae
 filter_upwards with z
 rw [ENNReal.toReal_ofReal (k67 ha (show 0≤ slopeWt z from qeT _ _)),k86,k55]
lemma Weak.pair {μ:ℕ→ Measure K} {P:Measure K} (h:Weak atTop μ P)
  {a:ℕ→ℝ} {b:ℝ} (ha : ∀ i,0≤ a i) (ht:Tendsto a atTop (𝓝 b))
  (hp : ∀ i,IsProbabilityMeasure (pairLaw (μ i) (a i))) :
  Weak atTop (fun i=>pairLaw (μ i) (a i)) (pairLaw P b):=by
 apply qoA hp
 intro f
 have hb:=ge_of_tendsto ht (Eventually.of_forall ha)
 have hf (z:Row K) : ‖slopeWt z*f z‖ ≤ ‖f‖:=by
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤ slopeWt z from qeT _ _)]
  exact (k64 (norm_nonneg _) (qnE _)).trans (f.norm_coe_le_norm _)
 let F:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>slopeWt z*f z)
  (qbJ.mul f.continuous) ‖f‖ hf
 simp only [qfz _ (ha _),qfz _ hb]
 exact ht.mul ((h.prod h).test F)
set_option maxHeartbeats 1600000 in
lemma Weak.qnW {μ:ℕ→ Measure (Row K)} {P:Measure (Row K)}
  (h:Weak atTop μ P) (hu : ∀ i, ∀ᵐ z ∂μ i,zA z=1)
  {f:Row K→ℝ} (hf:Continuous f) :
  Tendsto (fun i=> ∫ z,f z ∂μ i) atTop (𝓝 (∫ z,f z ∂P)):=by
 obtain ⟨C,hC⟩:=(vR K).exists_bound_of_continuousOn hf.continuousOn
 have hp:0≤ C:=(norm_nonneg _).trans (hC (1,0) (by simp [zA]))
 let g:=fun z=>max (-C) (min C (f z))
 have hg:Continuous g:=continuous_const.max (continuous_const.min hf)
 have hb (z:Row K) : ‖g z‖ ≤ C:=by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨k31 _ _,max_le (by linarith) (min_le_left _ _)⟩
 have he (q:Measure (Row K)) (hu' : ∀ᵐ z ∂q,zA z=1) :
   (∫ z,g z ∂q) = ∫ z,f z ∂q:=by
  apply integral_congr_ae
  filter_upwards [hu'] with z hz
  have hh:=abs_le.mp (hC z hz)
  exact (congrArg (max (-C)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
 have ht:Tendsto (fun i=> ∫ z,g z ∂μ i) atTop (𝓝 (∫ z,g z ∂P)):=
  h.test (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb)
 have hP : ∀ᵐ z ∂P,zA z=1:=h.support (vR K).isClosed (Eventually.of_forall hu)
 simpa only [he _ hP,he _ (hu _)] using ht
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def qw.value (T:qw K) (s:K):=T.gain (unitDir s)
def ve (m:ℕ→ Measure K):=
 ∀ T:qw K, ∀ ε:ℝ,0 < ε → ∀ᶠ i in atTop, ∫ s,T.value s ∂m i≤ε
lemma ve.angular {m:ℕ→ Measure K}
  (h:ve m) {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop)
  {P:Measure (Row K)} (hw:Weak atTop (fun i=>(m (φ i)).map unitDir) P) :
  qO P:=by
 have hu (i:ℕ) : ∀ᵐ z ∂(m (φ i)).map unitDir,zA z=1:=by
  rw [ae_map_iff vP.measurable.aemeasurable (vR K).measurableSet]
  exact Eventually.of_forall qaR
 refine ⟨hw.limit,hw.support (vR K).isClosed (Eventually.of_forall hu),?_⟩
 intro T
 by_contra! hpos
 have hl:=hw.qnW hu T.qcs
 have hn:=hφ.eventually (h T _ (half_pos hpos))
 obtain ⟨i,hi,hi'⟩:=(hn.and (hl.eventually_const_lt (half_lt_self hpos))).exists
 rw [integral_map vP.measurable.aemeasurable T.qcs.aestronglyMeasurable] at hi'
 exact hi'.not_ge hi
lemma ve.converge {m:ℕ→ Measure K} (h:ve m)
  (hp : ∀ i,IsProbabilityMeasure (m i)) :
  Weak atTop m (vv K):=by
 refine ⟨hp,inferInstance,tendsto_of_subseq_tendsto ?_⟩
 intro ns hns
 obtain ⟨P,ms,hms,hw⟩:=qdv
  (fun i=>jk (hp (ns i)) vP.measurable) (vR K) (by
   intro i
   simp only [Set.mem_ofPred_eq]
   rw [ae_map_iff vP.measurable.aemeasurable (vR K).measurableSet]
   exact Eventually.of_forall qaR)
 have ha:=h.angular (hns.comp hms.tendsto_atTop) hw
 have hl:=hw.map qaN (ha.qfl.mono fun _ hx=>qmo hx)
 have he:zF ∘ unitDir (K:=K)=id:=funext qmt
 simp only [Function.comp_apply,Measure.map_map qaN vP.measurable,he,
  Measure.map_id,ha.standard] at hl
 exact ⟨ms,hl.tendsto⟩
lemma ve.qlI {m μ:ℕ→ Measure K} (h:ve m)
  (hp : ∀ i,IsProbabilityMeasure (m i)) (hp' : ∀ i,IsProbabilityMeasure (μ i))
  (hb:Below atTop m μ) {a:ℕ→ℝ} (ha : ∀ i,0≤ a i)
  (ht:Tendsto a atTop (𝓝 (beta K+1)))
  (hm : ∀ i,IsProbabilityMeasure (pairLaw (μ i) (a i))) :
  Weak atTop (fun i=>pairLaw (μ i) (a i)) (jy K (vq K)):=by
 rw [←qlK]
 exact ((h.converge hp).qby hb hp').pair ha ht hm
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
def zD (b:K) (r:ℝ) (t:K):=r+r⁻¹ * ‖t-b‖^2
def gaugeZ (b:K) (r:ℝ) (t:K):=r - r⁻¹ * ‖t-b‖^2
def gaugeX (b t:K):=2*RCLike.re (t-b)
def gaugeY (b t:K):=2*RCLike.im (t-b)
lemma qct (b:K) {r:ℝ} (hr:0 < r) (t:K):r≤ zD b r t:=
 k28 (k67 (inv_pos.mpr hr).le (k90 _))
lemma vE (b:K) {r:ℝ} (hr:0 < r) (t:K):0 < zD b r t:=
 hr.trans_le (qct _ hr _)
lemma qcu (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  zD b r t=r*(1+‖r⁻¹ • (t-b)‖^2):=by
 rw [zD,norm_smul,Real.norm_eq_abs,k70,sq_abs]
 field_simp
lemma qcv (b:K) {r:ℝ} (hr:0 < r) (t u:K) :
  2*‖t-u‖^2=zD b r t*zD b r u - gaugeX b t*gaugeX b u -
   gaugeY b t*gaugeY b u - gaugeZ b r t*gaugeZ b r u:=by
 simp only [zD,gaugeX,gaugeY,gaugeZ,RCLike.norm_sq_eq_def,map_sub]
 field_simp
 ring
lemma qjM (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  zD b r t^2=gaugeX b t^2+gaugeY b t^2+gaugeZ b r t^2:=by
 have h:=qcv b hr t t
 rw [k98,norm_zero] at h
 linarith only [h]
lemma qnt (b v t:K) (r x:ℝ) :
  zD (b+x•v) r t =
   zD b r t+r⁻¹*(-2*RCLike.re (conj v*(t-b))*x + ‖v‖^2*x^2):=by
 simp only [zD,RCLike.norm_sq_eq_def,map_sub,map_add,RCLike.smul_re,RCLike.smul_im,
  RCLike.mul_re,RCLike.conj_re,RCLike.conj_im]
 ring
lemma qjL (b v t:K) (r:ℝ) :
  HasDerivAt (fun x:ℝ=>zD (b+x•v) r t)
   (-r⁻¹*(2*RCLike.re (conj v*(t-b)))) 0:=by
 simp only [qnt]
 convert! (hasDerivAt_const (0:ℝ) (zD b r t)).add
  ((((hasDerivAt_id' (0:ℝ)).const_mul (-2*RCLike.re (conj v*(t-b)))).add
   (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul (‖v‖^2))).const_mul r⁻¹) using 1
 norm_num
lemma qmX (b t:K) {r:ℝ} (hr:0 < r) :
  HasDerivAt (fun x:ℝ=>zD b x t) (r⁻¹*gaugeZ b r t) r:=by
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
def cost (b:K) (r:ℝ):=C.total (fun t=>zD b r t^dim K)
def pairCost:=C.total (fun t=>C.total (fun u=> ‖t-u‖^(2*dim K)))
def qaq (b:K) (r:ℝ):=
 ∀ b':K, ∀ r':ℝ,0 < r'→ C.cost b r≤ C.cost b' r'
def qaj (b:K) (r:ℝ):=
 C.total (fun t=>zD b r t^(dim K-1)*gaugeX b t)=0 ∧
 C.total (fun t=>zD b r t^(dim K-1)*gaugeY b t)=0 ∧
 C.total (fun t=>zD b r t^(dim K-1)*gaugeZ b r t)=0
end Cloud
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
namespace Cloud
variable {C:Cloud Ω K} {b:K} {r:ℝ}
lemma qgw {f:K→ℝ→ℝ} {g:K→ℝ} {a d:ℝ}
  (hd:d≠0) (h:IsLocalMin (fun x=>C.total (fun t=>f t x^dim K)) a)
  (hf : ∀ t,HasDerivAt (f t) (d*g t) a) :
  C.total (fun t=>f t a^(dim K-1)*g t)=0:=by
 have ht:=h.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=C.s)
  (fun i _=>((hf (C.t i)).fun_pow (dim K)).const_mul (C.w i)))
 apply (mul_eq_zero.mp (show beta K*d*C.total
  (fun t=>f t a^(dim K-1)*g t)=0 from ?_)).resolve_left
  (mul_ne_zero (qZ K).ne' hd)
 rw [←ht,total,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 unfold beta
 ring
set_option maxHeartbeats 1600000 in
lemma qaq.balanced (h:C.qaq b r) (hr:0 < r):C.qaj b r:=by
 have hs (v:K) :
   C.total (fun t=>zD b r t^(dim K-1)*(2*RCLike.re (conj v*(t-b))))=0:=by
  have hm:IsLocalMin (fun x:ℝ=>C.cost (b+x•v) r) 0:=by
   filter_upwards with x
   simp only [zero_smul,k9]
   exact h _ _ hr
  simpa only [zero_smul,k9] using
   (qgw (C:=C) (f:=fun t x=>zD (b+x•v) r t)
     (g:=fun t=>2*RCLike.re (conj v*(t-b)))
     (neg_ne_zero.mpr (inv_ne_zero hr.ne')) hm (fun t=>qjL b v t r))
 refine ⟨?_,?_,?_⟩
 ·simpa only [gaugeX,map_one,k76] using hs 1
 ·simpa only [gaugeY,RCLike.conj_I,neg_mul,map_neg,RCLike.I_mul_re,neg_neg]
   using hs RCLike.I
 have hm:IsLocalMin (fun x:ℝ=>C.cost b x) r:=by
  filter_upwards [lt_mem_nhds hr] with x hx
  exact h _ _ hx
 exact qgw (C:=C) (f:=fun t x=>zD b x t) (g:=gaugeZ b r)
  (inv_ne_zero hr.ne') hm (fun t=>qmX b t hr)
variable (C)
def duo (f:K→ K→ℝ):=C.total (fun t=>C.total (f t))
omit [RCLike K] in
lemma qen (f g:K→ K→ℝ) :
  C.duo (fun t u=>f t u - g t u)=C.duo f - C.duo g:=by
 simp only [duo,total,k71,Finset.sum_sub_distrib]
omit [RCLike K] in
lemma qem (f g:K→ K→ℝ) :
  C.duo (fun t u=>f t u+g t u)=C.duo f+C.duo g:=by
 simp only [duo,total,k54,Finset.sum_add_distrib]
omit [RCLike K] in
lemma qbf (a:ℝ) (f:K→ K→ℝ) :
  C.duo (fun t u=>a*f t u)=a*C.duo f:=by
 simp only [duo,total,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
omit [RCLike K] in
lemma jF (f:K→ℝ) :
  C.duo (fun t u=>f t*f u)=C.total f^2:=by
 simp only [duo,total,sq,Finset.sum_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
end Cloud
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
namespace Cloud
variable {C:Cloud Ω K} {b:K} {r:ℝ}
omit [RCLike K] in
set_option maxHeartbeats 1600000 in
lemma qkd (X Y Z:K→ℝ) (C:Cloud Ω K) :
  C.total (fun t=>X t^2+Y t^2+Z t^2)^2 ≤
   3*C.duo (fun t u=>(X t*X u+Y t*Y u+Z t*Z u)^2):=by
 have he (t u:K):(X t*X u+Y t*Y u+Z t*Z u)^2 =
   X t^2*X u^2+Y t^2*Y u^2+Z t^2*Z u^2 +
   2*((X t*Y t)*(X u*Y u)+(Y t*Z t)*(Y u*Z u)+(X t*Z t)*(X u*Z u)):=by ring
 have ha:C.total (fun t=>X t^2+Y t^2+Z t^2) =
   C.total (fun t=>X t^2)+C.total (fun t=>Y t^2)+C.total (fun t=>Z t^2):=by
  simp only [total,k54,Finset.sum_add_distrib]
 simp only [he,ha,qem,qbf]
 rw [jF C (fun t=>X t^2),jF C (fun t=>Y t^2),jF C (fun t=>Z t^2),
  jF C (fun t=>X t*Y t),jF C (fun t=>Y t*Z t),jF C (fun t=>X t*Z t)]
 nlinarith only [k90 (C.total (fun t=>X t^2) - C.total (fun t=>Y t^2)),
  k90 (C.total (fun t=>Y t^2) - C.total (fun t=>Z t^2)),
  k90 (C.total (fun t=>X t^2) - C.total (fun t=>Z t^2)),
  k90 (C.total (fun t=>X t*Y t)),k90 (C.total (fun t=>Y t*Z t)),
  k90 (C.total (fun t=>X t*Z t))]
lemma qaj.one (h:C.qaj b r) (hr:0 < r) (hd:dim K=1) :
  C.cost b r^2=2*C.pairCost:=by
 obtain ⟨hx,hy,hz⟩:=h
 simp only [hd,Nat.sub_self,pow_zero,k76] at hx hy hz
 unfold cost pairCost
 rw [hd,k68]
 change _=2*C.duo (fun t u=> ‖t-u‖^2)
 rw [←qbf]
 simp only [qcv b hr,pow_one,qen,jF,hx,hy,hz,ne_eq,OfNat.ofNat_ne_zero,
  not_false_eq_true,zero_pow,k99]
set_option maxHeartbeats 1600000 in
lemma qaj.two (h:C.qaj b r) (hr:0 < r) (hd:dim K=2) :
  C.cost b r^2≤3*C.pairCost:=by
 obtain ⟨hx,hy,hz⟩:=h
 simp only [hd,show (2:ℕ)-1=1 from rfl,pow_one] at hx hy hz
 let Q:=zD b r
 let X:=gaugeX b
 let Y:=gaugeY b
 let Z:=gaugeZ b r
 have hh (t u:K):4*‖t-u‖^4 =
   Q t^2*Q u^2+(X t*X u+Y t*Y u+Z t*Z u)^2 -
   2*((Q t*X t)*(Q u*X u)+(Q t*Y t)*(Q u*Y u)+(Q t*Z t)*(Q u*Z u)):=by
  have he:2*‖t-u‖^2=Q t*Q u-X t*X u-Y t*Y u-Z t*Z u:=qcv b hr _ _
  linarith only [congrArg (fun x:ℝ=>x^2) he]
 have he:4*C.pairCost =
   C.total (fun t=>Q t^2)^2 +
     C.duo (fun t u=>(X t*X u+Y t*Y u+Z t*Z u)^2):=by
  rw [pairCost,hd,show (2:ℕ)*2=4 from rfl]
  change 4*C.duo (fun t u=> ‖t-u‖^4)=_
  rw [←qbf]
  simp only [hh,qen,qem,qbf]
  rw [jF C (fun t=>Q t^2),jF C (fun t=>Q t*X t),jF C (fun t=>Q t*Y t),
   jF C (fun t=>Q t*Z t)]
  simp [Q,X,Y,Z,hx,hy,hz]
 have hi:=qkd X Y Z C
 have hQ (t):X t^2+Y t^2+Z t^2=Q t^2:=(qjM b hr t).symm
 simp only [hQ] at hi
 rw [cost,hd]
 change C.total (fun t=>Q t^2)^2≤_
 linarith only [hi,he]
lemma qaq.bound (h:C.qaq b r) (hr:0 < r) :
  C.cost b r^2≤(beta K+1)*C.pairCost:=by
 have hh:=h.balanced hr
 unfold beta
 rcases jr K with hd | hd
 ·rw [hh.one hr hd,hd]; norm_num
 rw [hd,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]
 exact hh.two hr hd
end Cloud
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
namespace Cloud
variable (C:Cloud Ω K)
def extra (ε:ℝ) (x:K):Cloud (Option Ω) K where
 s:=insert none (C.s.image some)
 w:=fun a=>Option.elim a ε C.w
 t:=fun a=>Option.elim a x C.t
def padded (ε:ℝ):=(C.extra ε 0).extra ε 1
omit [RCLike K] in
lemma qbk (ε:ℝ) (x:K) (f:K→ℝ) :
  (C.extra ε x).total f=ε*f x+C.total f:=by
 unfold total
 simp only [extra,Finset.sum_insert (show none ∉ C.s.image some by simp),
  Finset.sum_image (show InjOn (@some Ω) ↑C.s from fun _ _ _ _=>Option.some.inj)]
 rfl
lemma qlD (ε:ℝ) (f:K→ℝ) :
  (C.padded ε).total f=C.total f+ε*f 0+ε*f 1:=by
 rw [padded,qbk,qbk]
 ring
omit [RCLike K] in
lemma qoc (f g:K→ℝ) :
  C.total (fun t=>f t+g t)=C.total f+C.total g:=by
 simp only [total,k54,Finset.sum_add_distrib]
omit [RCLike K] in
lemma qod (a:ℝ) (f:K→ℝ) :
  C.total (fun t=>a*f t)=a*C.total f:=by
 simp only [total,Finset.mul_sum]
 exact Finset.sum_congr rfl fun i _=>mul_left_comm ..
lemma qez (ε:ℝ) (x:K) :
  (C.extra ε x).pairCost=C.pairCost +
   2*ε*C.total (fun t=> ‖t-x‖^(2*dim K)):=by
 have hn:2*dim K≠0:=by rcases jr K with h|h <;> omega
 unfold pairCost
 simp only [qbk,k98,norm_zero,zero_pow hn,k73,zero_add,qoc,qod]
 have he:(fun u=> ‖x-u‖^(2*dim K))=fun u=> ‖u-x‖^(2*dim K):=
  funext fun u=>congrArg (fun v=>v^(2*dim K)) (norm_sub_rev x u)
 rw [he]
 ring
lemma qlC (ε:ℝ) :
  (C.padded ε).pairCost=C.pairCost +
   2*ε*(C.total (fun t=> ‖t-0‖^(2*dim K)) +
     C.total (fun t=> ‖t-1‖^(2*dim K))+ε):=by
 rw [padded,qez,qez,qbk,zero_sub,norm_neg,norm_one,one_pow]
 ring
def vV:= ∀ i∈C.s,0≤ C.w i
omit [RCLike K] in
lemma qoe (hn:C.vV) {f:K→ℝ} (hf : ∀ t,0≤ f t):0≤ C.total f:=
 Finset.sum_nonneg fun i hi=>k67 (hn i hi) (hf _)
omit [RCLike K] in
lemma qgx (hn:C.vV) {f:K→ℝ} {a:ℝ}
  (hf : ∀ i∈C.s,f (C.t i)≤ a) :
  C.total f≤ a*C.total (fun _=>1):=by
 simp only [total,k68,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i hi
 rw [k56 a]
 exact k61 (hf i hi) (hn _ hi)
lemma qba (hn:C.vV) (b:K) {r:ℝ} (hr:0 < r):0≤ C.cost b r:=
 C.qoe hn (fun _=>k82 (vE _ hr _).le _)
lemma qcf (ε:ℝ) (b:K) (r:ℝ) :
  (C.padded ε).cost b r =
   C.cost b r+ε*zD b r 0^dim K+ε*zD b r 1^dim K:=
 C.qlD _ _
end Cloud
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
namespace Cloud
variable {C:Cloud Ω K} {ε H:ℝ}
lemma qnz {x:ℝ} (hH:1≤ H) (hx:x^dim K≤ H):x≤ H:=by
 by_cases h:1≤ x
 ·exact (le_self_pow₀ h (by rcases jr K with h|h <;> omega)).trans hx
 exact (k36 h).trans hH
private theorem bounds_at {b:K} {r:ℝ} (hH:1≤ H) (hr:0 < r)
  (hz:zD b r 0≤ H) (ho:zD b r 1≤ H) :
  ‖b‖ ≤ H∧(4*H)⁻¹≤ r∧r≤ H:=by
 have hr':=(qct _ hr _).trans hz
 have hs (t:K) (ht:zD b r t≤ H) : ‖t-b‖^2≤ H*r:=by
  have hh:=(k27 hr.le).trans ht
  rw [inv_mul_le_iff₀ hr,k56] at hh
  exact hh
 have h₀:=hs 0 hz
 rw [zero_sub,norm_neg] at h₀
 have h₁:=hs 1 ho
 have hn:=norm_le_insert b (1:K)
 rw [norm_one,norm_sub_rev] at hn
 refine ⟨by nlinarith,?_,hr'⟩
 rw [inv_le_iff_one_le_mul₀ (by linarith:0 < 4*H)]
 nlinarith [k90 (‖b‖-‖1-b‖)]
lemma coercive (hn:C.vV) (he:0 < ε) (hH:1≤ H)
  {b:K} {r:ℝ} (hr:0 < r) (hc:(C.padded ε).cost b r≤ε*H) :
  ‖b‖ ≤ H∧(4*H)⁻¹≤ r∧r≤ H:=by
 rw [qcf] at hc
 have h₀:=k67 he.le (k82 (vE b hr (0:K)).le (dim K))
 have h₁:=k67 he.le (k82 (vE b hr (1:K)).le (dim K))
 apply bounds_at hH hr <;> apply qnz (K:=K) hH <;>
  apply (mul_le_mul_iff_right₀ he).mp <;> linarith only [hc,h₀,h₁,C.qba hn b hr]
lemma qil (C:Cloud Ω K) {s:Set (K × ℝ)} (h : ∀ x∈s,0 < x.2) :
  ContinuousOn (fun x=>C.cost x.1 x.2) s:=by
 unfold cost total
 apply continuousOn_finsetSum
 intro i _
 have hi:ContinuousOn (fun x:K × ℝ=>x.2⁻¹) s:=
  continuous_snd.continuousOn.inv₀ (fun x hx=>(h x hx).ne')
 unfold zD
 exact continuousOn_const.mul
  ((continuous_snd.continuousOn.add (hi.mul
   ((continuousOn_const.sub continuous_fst.continuousOn).norm.pow _))).pow _)
set_option maxHeartbeats 1600000 in
lemma minimize (hn:C.vV) (he:0 < ε) (hH:1≤ H)
  (hc:(C.padded ε).cost 0 1≤ε*H) :
  ∃ (b:K) (r:ℝ),0 < r ∧ ‖b‖ ≤ H∧r≤ H∧r⁻¹≤4*H ∧
   (C.padded ε).qaq b r:=by
 let s:=closedBall (0:K) H ×ˢ Icc ((4*H)⁻¹) H
 have hp:0 < (4*H)⁻¹:=inv_pos.mpr (by linarith)
 have hs:IsCompact s:=(isCompact_closedBall _ _).prod isCompact_Icc
 have hm {b:K} {r:ℝ} (hr:0 < r) (hc':(C.padded ε).cost b r≤ε*H) :
   (b,r)∈s:=by
  obtain ⟨hb,hr₁,hr₂⟩:=coercive hn he hH hr hc'
  exact ⟨Metric.mem_closedBall.mpr (by simpa using hb),hr₁,hr₂⟩
 obtain ⟨⟨b,r⟩,hx,hmin⟩:=hs.exists_isMinOn ⟨_,hm zero_lt_one hc⟩
  ((C.padded ε).qil (fun x hx=>hp.trans_le hx.2.1))
 have hr:0 < r:=hp.trans_le hx.2.1
 refine ⟨b,r,hr,by simpa using Metric.mem_closedBall.mp hx.1,hx.2.2,?_,?_⟩
 ·simpa only [k74,inv_inv] using one_div_le_one_div_of_le hp hx.2.1 |>.trans_eq
   (show 1/(4*H)⁻¹=4*H by simp)
 intro a t ht
 rcases k39 ((C.padded ε).cost a t) (ε*H) with hk|hk
 ·exact hmin (hm ht hk)
 exact (hmin (hm zero_lt_one hc)).trans (hc.trans hk)
end Cloud
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
variable {Ω:Type*}
namespace Cloud
variable {C:Cloud Ω K} {L:ℝ}
structure jv (C:Cloud Ω K) (L:ℝ):Prop where
 large:100≤ L
 nn:C.vV
 sum:C.total (fun _=>1)≤ L
 range : ∀ i∈C.s, ‖C.t i‖ ≤ L
lemma jv.start (h:C.jv L):C.cost 0 1≤4*L^5:=by
 have hp:1≤ L:=by linarith [h.large]
 have hs:1≤ L^2:=k75 hp
 calc
  _≤(2*L^2)^2*C.total (fun _=>1):=by
   apply C.qgx h.nn
   intro i hi
   have hu:=k78 (norm_nonneg _) (h.range i hi) 2
   simp only [zD,inv_one,k99,k76]
   apply (k78 (by positivity:0≤1 + ‖C.t i‖^2)
     (show 1 + ‖C.t i‖^2≤2*L^2 by linarith) _).trans
   exact k79 (by linarith) (by rcases jr K with h|h <;> omega)
  _≤(2*L^2)^2*L:=k61 h.sum (k90 _)
  _=_:=by ring
lemma jv.moment (h:C.jv L) (v:K) (hv : ‖v‖ ≤ 1) :
  C.total (fun t=> ‖t-v‖^(2*dim K))≤16*L^5:=by
 have hp:1≤ L:=by linarith [h.large]
 calc
  _≤(2*L)^4*C.total (fun _=>1):=by
   apply C.qgx h.nn
   intro i hi
   have hx : ‖C.t i-v‖ ≤ 2*L:=(norm_sub_le _ _).trans (by linarith [h.range i hi])
   exact (k78 (norm_nonneg _) hx _).trans
     (k79 (by linarith) (by rcases jr K with h|h <;> omega))
  _≤(2*L)^4*L:=k61 h.sum (by positivity)
  _=_:=by ring
set_option maxHeartbeats 1600000 in
lemma jv.qfF (h:C.jv L) :
  (C.padded ((L^8)⁻¹)).cost 0 1≤(L^8)⁻¹*L^14 ∧
  (C.padded ((L^8)⁻¹)).pairCost≤ C.pairCost+L⁻¹:=by
 have hn:=h.large
 have hp:1≤ L:=by linarith
 have ht:0 < L:=by linarith
 have hε:(L^8)⁻¹≤1:=inv_le_one_of_one_le₀ (k75 hp)
 have hs:1≤ L^5:=k75 hp
 constructor
 ·rw [qcf,show (L^8)⁻¹*L^14=L^6 by field_simp]
  simp only [zD,inv_one,k76,k99,norm_zero,norm_one,one_pow,
   show (0:ℝ)^2=0 by norm_num,k9,k68]
  have h₂:((1:ℝ)+1)^dim K≤4:=by rcases jr K with hd|hd <;> norm_num [hd]
  linarith only [h.start,hε,hs,k61 h₂
   (show 0≤(L^8)⁻¹ by positivity),
   k62 hn (show 0≤ L^5 by positivity)]
 rw [qlC]
 apply k3
 have he:2*(C.total (fun t=> ‖t-0‖^(2*dim K)) +
   C.total (fun t=> ‖t-1‖^(2*dim K))+(L^8)⁻¹)≤ L^7:=by
  have hq:66≤ L^2:=by nlinarith
  linarith only [h.moment 0 (by simp),h.moment 1 (by simp),hε,hs,
   k62 hq (show 0≤ L^5 by positivity)]
 rw [k56 2,k55,inv_mul_le_iff₀ (by positivity)]
 convert! he using 1
 field_simp
set_option maxHeartbeats 1600000 in
lemma jv.center (h:C.jv L) :
  ∃ (b:K) (r:ℝ),0 < r ∧ ‖b‖ ≤ L^15∧r≤ L^15∧r⁻¹≤ L^15 ∧
   C.cost b r^2≤(beta K+1)*(C.pairCost+L⁻¹):=by
 have hn:=h.large
 have hp:1≤ L:=by linarith
 have ht:0 < L:=by linarith
 have he:0 < (L^8)⁻¹:=by positivity
 obtain ⟨b,r,hr,hb,hr₁,hr₂,ho⟩:=minimize h.nn he (k75 hp) h.qfF.1
 have hs:L^14≤ L^15:=k79 hp (by decide)
 refine ⟨b,r,hr,hb.trans hs,hr₁.trans hs,hr₂.trans ?_,?_⟩
 ·rw [pow_succ L 14,k56 (L^14) L]
  exact k62 (by linarith) (by positivity)
 have hc:C.cost b r≤(C.padded ((L^8)⁻¹)).cost b r:=by
  rw [qcf]
  exact (k28 (k67 he.le
   (k82 (vE _ hr _).le _))).trans (k28
   (k67 he.le (k82 (vE _ hr _).le _)))
 exact (k78 (C.qba h.nn b hr) hc _).trans
  ((ho.bound hr).trans (k61 h.qfF.2
   (by linarith [qZ K])))
end Cloud
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X:Type*} [MeasurableSpace X]
def slack (x:ℝ):=x - 1 - log x
def shortage (x:ℝ):=max (1-x) 0
lemma qaQ {x:ℝ} (hx:0 < x):0≤ slack x:=
 k97.mpr (log_le_sub_one_of_pos hx)
lemma qgn {x:ℝ} (hx:0 < x):(√x-1)^2≤ slack x:=by
 have h:=log_le_sub_one_of_pos (sqrt_pos.mpr hx)
 rw [log_sqrt hx.le] at h
 unfold slack
 linarith only [h,k92 hx.le]
lemma qnv {x:ℝ} (hx:0 < x):shortage x^2≤4*slack x:=by
 have h:=qgn hx
 unfold shortage
 rcases k39 1 x with hl|hl
 ·rw [max_eq_right (by linarith)]
  linarith [qaQ hx]
 rw [max_eq_left (by linarith)]
 have hh:1 - x≤2*(1 - √x):=by
  linarith only [k92 hx.le,k90 (√x-1)]
 linarith only [k78 (k97.mpr hl) hh 2,h]
lemma qdh (x:ℝ):0≤ shortage x:=k32 _ _
lemma qgX (x:ℝ):1≤ x+shortage x:=by
 linarith [show 1-x≤ shortage x from k31 _ _]
lemma qnB {x:ℕ→ℝ} (hx : ∀ i,0 < x i)
  (h:Tendsto (fun i=>slack (x i)) atTop (𝓝 0)) :
  Tendsto x atTop (𝓝 1):=by
 have hs:Tendsto (fun i=> √(x i)) atTop (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_lt_const (k91 hε)] with i hi
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact (qgn (hx i)).trans_lt hi)
 simpa only [k92 (hx _).le,one_pow] using hs.pow 2
variable (p:Law Ω)
def draw (f:Ω→ X):Measure X:=p.mix (fun x=>Measure.dirac (f x))
instance draw_prob (f:Ω→ X):IsProbabilityMeasure (p.draw f):=
 p.qaJ (fun _ _=>inferInstance)
lemma qiM (f:Ω→ X) [MeasurableSingletonClass X] (g:X→ℝ) :
  ∫ x,g x ∂p.draw f=p.avg (fun x=>g (f x)):=by
 rw [draw,qcE _ (fun x=>Measure.dirac (f x)) g (fun _ _=>integrable_dirac (by simp))]
 simp only [integral_dirac]
lemma qel (f:Ω→ X) [MeasurableSingletonClass X] (g:X→ℝ≥0∞) :
  ∫⁻ x,g x ∂p.draw f = ∑ x∈p.space,ENNReal.ofReal (p.wt x)*g (f x):=by
 rw [draw,qcF]
 simp only [lintegral_dirac]
lemma qhn (f:Ω→ℝ):p.avg f^2≤ p.avg (fun x=>f x^2):=by
 have hh:=p.qau (f:=fun x=>f x^2 - (2*p.avg f)*f x+p.avg f^2)
  (fun x _=>by linarith [k90 (f x - p.avg f)])
 rw [qP,qQ,jW,qA] at hh
 linarith
lemma qhl {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) :
  p.avg (fun x=>shortage (w x))≤2 * √(p.avg (fun x=>slack (w x))):=by
 have he:=p.jD (f:=fun x=>shortage (w x)^2) (g:=fun x=>4*slack (w x))
  (fun x hx=>qnv (hw x hx))
 rw [p.jW] at he
 have hn:=p.qau (f:=fun x=>slack (w x)) (fun x hx=>qaQ (hw x hx))
 apply le_of_sq_le_sq _ (by positivity)
 rw [k70,Real.sq_sqrt hn]
 linarith [p.qhn (fun x=>shortage (w x))]
end qa.Law
end
section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X:Type*} [MeasurableSpace X]
variable (p:Law Ω)
lemma qfe {m:Ω→ Measure X}
  (hm : ∀ x∈p.space,IsProbabilityMeasure (m x)) {w:Ω→ℝ}
  (hw : ∀ x∈p.space,0≤ w x) (s:Set X) :
  p.mix m s≤(∑ x∈p.space,ENNReal.ofReal (p.wt x*w x)*m x s) +
   ENNReal.ofReal (p.avg (fun x=>shortage (w x))):=by
 rw [jI,avg,ENNReal.ofReal_sum_of_nonneg (fun x hx =>
  k67 (p.pos _ hx).le (qdh _)),←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro x hx
 have:=hm x hx
 have hp:=(p.pos x hx).le
 have hh:=ENNReal.ofReal_le_ofReal (k61 (qgX (w x)) hp)
 rw [k68,k54,ENNReal.ofReal_add (k67 hp (hw x hx))
  (k67 hp (qdh _))] at hh
 refine (mul_le_mul_left hh (m x s)).trans ?_
 rw [add_mul]
 exact k3 (k65 bot_le (prob_le_one)) _
lemma qfi {m:Ω→ Measure X}
  (hm : ∀ x∈p.space,IsProbabilityMeasure (m x)) {w:Ω→ℝ}
  (hw : ∀ x∈p.space,0 < w x) (s:Set X) :
  p.mix m s≤(∑ x∈p.space,ENNReal.ofReal (p.wt x*w x)*m x s) +
   ENNReal.ofReal (2 * √(p.avg (fun x=>slack (w x)))):=
 (p.qfe hm (fun _ hx=>(hw _ hx).le) s).trans
  (k3 (ENNReal.ofReal_le_ofReal (p.qhl hw)) _)
lemma vX {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x):0 < p.avg w:=
 Finset.sum_pos (fun x hx=>k69 (p.pos x hx) (hw x hx)) p.nonempty
lemma qhm {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) :
  p.avg (fun x=>slack (w x/p.avg w)) =
   log (p.avg w) - p.avg (fun x=>log (w x)):=by
 have hp:=p.vX hw
 have he:p.avg (fun x=>log (w x/p.avg w))=p.avg (fun x=>log (w x)-log (p.avg w)):=
  p.ji fun x hx=>log_div (hw x hx).ne' hp.ne'
 unfold slack
 rw [qQ,he,qQ,qQ,vz,qA,qA,k24 hp.ne']
 ring
def tilt (w:Ω→ℝ) (hw : ∀ x∈p.space,0 < w x):Law Ω where
 space:=p.space
 wt x:=p.wt x*(w x/p.avg w)
 pos x hx:=k69 (p.pos x hx) (k23 (hw _ hx) (p.vX hw))
 total:=by
  change p.avg (fun x=>w x/p.avg w)=1
  rw [vz,k24 (p.vX hw).ne']
lemma qiO (f:Ω→ X) {w:Ω→ℝ} (hw : ∀ x∈p.space,0 < w x) (s:Set X) :
  p.draw f s≤(p.tilt w hw).draw f s +
   ENNReal.ofReal (2 * √(log (p.avg w) - p.avg (fun x=>log (w x)))):=by
 rw [←qhm _ hw,draw,draw,jI (p.tilt w hw)]
 exact p.qfi (fun x _=>inferInstance)
  (fun x hx=>k23 (hw x hx) (p.vX hw)) s
lemma qdI {m n:ℕ→ Measure X} {e:ℕ→ℝ} (he:Tendsto e atTop (𝓝 0))
  (h : ∀ i, ∀ s:Set X,MeasurableSet s →
   m i s≤ n i s+ENNReal.ofReal (2 * √(e i))) :
  qa.qb.Below atTop m n:=by
 refine ⟨_,?_,Eventually.of_forall h⟩
 simpa only [Real.sqrt_zero,k73,ENNReal.ofReal_zero] using
  ENNReal.tendsto_ofReal (he.sqrt.const_mul 2)
end qa.Law
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
structure qk (K:Type) [RCLike K] where
 p:Law K
 a:K→ℝ
 pos : ∀ t∈p.space,0 < a t
 b:K
 r:ℝ
 scale:0 < r
def angle (b:K) (r:ℝ) (t:K):=r⁻¹ • (t-b)
lemma qbW (b:K) {r:ℝ} (hr:0 < r) (t:K) :
  b+(↑r:K)*angle b r t=t:=by
 rw [angle,←RCLike.real_smul_eq_coe_mul,k87 hr.ne',add_sub_cancel]
lemma qhg (b:K) {r:ℝ} (hr:0 < r) (t u:K) :
  zD b r t^dim K*zD b r u^dim K *
   slopeWt (angle b r t,angle b r u) = ‖t-u‖^(2*dim K):=by
 have hs : ‖angle b r t - angle b r u‖ = r⁻¹ * ‖t-u‖:=by
  rw [angle,angle,←k89,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
   abs_of_pos (inv_pos.mpr hr)]
 rw [qgp,hs,qbF,qbF,qcu _ hr,qcu _ hr]
 simp only [angle,k70,inv_pow,k80]
 have ht:0 < 1 + ‖r⁻¹ • (t-b)‖^2:=by positivity
 have hu:0 < 1 + ‖r⁻¹ • (u-b)‖^2:=by positivity
 field_simp
 ring
namespace qk
variable (D:qk K)
def s:=angle D.b D.r
def q:=zD D.b D.r
def weight (t:K):=D.a t*D.q t^dim K
def B:=D.p.avg D.weight
def coef (t:K):=D.p.wt t*D.a t
def cross (t u:K):=D.coef t*D.coef u * ‖t-u‖^(2*dim K)
def mass:= ∑ t∈D.p.space, ∑ u∈D.p.space,D.cross t u
lemma q_pos (t:K):0 < D.q t:=vE _ D.scale _
lemma ju (t:K) (ht:t∈D.p.space):0 < D.weight t:=
 k69 (D.pos t ht) (k83 (D.q_pos _) _)
lemma B_pos:0 < D.B:=D.p.vX D.ju
lemma qce (t:K) (ht:t∈D.p.space):0 < D.coef t:=
 k69 (D.p.pos _ ht) (D.pos _ ht)
lemma qaw {t u:K} (ht:t∈D.p.space) (hu:u∈D.p.space) :
  0≤ D.cross t u:=
 k67 (k67 (D.qce _ ht).le (D.qce _ hu).le)
  (k82 (norm_nonneg _) _)
lemma qaF:0≤ D.mass:=
 Finset.sum_nonneg (fun _ ht=>Finset.sum_nonneg (fun _ hu=>D.qaw ht hu))
def original:=D.p.draw D.s
def changed:=(D.p.tilt D.weight D.ju).draw D.s
instance original_prob:IsProbabilityMeasure D.original:=Law.draw_prob _ _
instance changed_prob:IsProbabilityMeasure D.changed:=Law.draw_prob _ _
def factor:=D.B^2/D.mass
def pairs:=if 0 < D.mass then pairLaw D.changed D.factor
 else Measure.dirac ((0,1):Row K)
lemma qjw:0≤ D.factor:=k22 (k90 _) D.qaF
lemma qjm {t u:K} (hm:0 < D.mass) :
  D.mass*((D.p.tilt D.weight D.ju).wt t *
   ((D.p.tilt D.weight D.ju).wt u*(D.factor*slopeWt (D.s t,D.s u)))) =
  D.cross t u:=by
 have hb:=D.B_pos
 have he:D.q t^dim K*D.q u^dim K*slopeWt (D.s t,D.s u) = ‖t-u‖^(2*dim K):=
  qhg D.b D.scale _ _
 change D.mass*(D.p.wt t*(D.weight t/D.B) *
  (D.p.wt u*(D.weight u/D.B)*(D.factor*_)))=_
 rw [factor,cross,←he,coef,coef,weight,weight]
 field_simp
end qk
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
lemma qlG (p:Law K) (s:K→ K) (a:ℝ) {f:Row K→ℝ≥0∞} (hf:Measurable f) :
  ∫⁻ z,f z ∂pairLaw (p.draw s) a =
   ∑ t∈p.space,ENNReal.ofReal (p.wt t) * ∑ u∈p.space,ENNReal.ofReal (p.wt u) *
     (ENNReal.ofReal (a*slopeWt (s t,s u))*f (s t,s u)):=by
 have hm:Measurable (fun z:Row K=>ENNReal.ofReal (a*slopeWt z)):=
  (measurable_const.mul qbJ.measurable).ennreal_ofReal
 rw [pairLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,
  lintegral_prod _ (hm.mul hf).aemeasurable,Law.qel]
 simp only [Law.qel,Pi.mul_apply]
namespace qk
variable (D:qk K)
lemma qiw (hm:D.mass=0) (t:K) (ht:t∈D.p.space)
  (u:K) (hu:u∈D.p.space):D.cross t u=0:=by
 have hh:=(Finset.sum_eq_zero_iff_of_nonneg
  (fun _ ht=>Finset.sum_nonneg fun _ hu=>D.qaw ht hu)).mp hm t ht
 exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ hu=>D.qaw ht hu)).mp hh u hu
set_option maxHeartbeats 1600000 in
lemma qcQ {f:Row K→ℝ≥0∞} (hf:Measurable f) :
  ENNReal.ofReal D.mass*(∫⁻ z,f z ∂D.pairs) =
  ∑ t∈D.p.space, ∑ u∈D.p.space,ENNReal.ofReal (D.cross t u)*f (D.s t,D.s u):=by
 by_cases hm:0 < D.mass
 ·let p:=D.p.tilt D.weight D.ju
  rw [pairs,if_pos hm,changed,qlG _ _ _ hf,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht=> ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu=> ?_
  rw [←k55,←k55,←k55,
   ←ENNReal.ofReal_mul hm.le,←ENNReal.ofReal_mul (k67 hm.le (p.pos t ht).le),
   ←ENNReal.ofReal_mul (k67 (k67 hm.le (p.pos t ht).le) (p.pos u hu).le)]
  rw [←D.qjm hm]
  simp only [p,k55]
 have he:=k29 (k37 hm) D.qaF
 rw [he,ENNReal.ofReal_zero,zero_mul]
 symm
 exact Finset.sum_eq_zero fun t ht=>Finset.sum_eq_zero fun u hu=>by
  rw [D.qiw he t ht u hu,ENNReal.ofReal_zero,zero_mul]
lemma qlL {s:Set (Row K)} (hs:MeasurableSet s) :
  ENNReal.ofReal D.mass*D.pairs s =
  ∑ t∈D.p.space, ∑ u∈D.p.space,ENNReal.ofReal (D.cross t u) *
   s.indicator 1 (D.s t,D.s u):=by
 simpa only [lintegral_indicator hs,Pi.one_apply,setLIntegral_one] using
  D.qcQ (measurable_one.indicator hs)
instance pairs_prob:IsProbabilityMeasure D.pairs:=by
 by_cases hm:0 < D.mass
 ·constructor
  have hh:=D.qcQ (f:=(1:Row K→ℝ≥0∞)) measurable_one
  simp only [Pi.one_apply,lintegral_one,k68] at hh
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  rw [hh,k68]
  unfold mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ ht =>
   Finset.sum_nonneg fun _ hu=>D.qaw ht hu)]
  exact Finset.sum_congr rfl fun _ ht =>
   (ENNReal.ofReal_sum_of_nonneg (fun _ hu=>D.qaw ht hu)).symm
 rw [pairs,if_neg hm]
 infer_instance
lemma qlM : ∀ᵐ z ∂D.pairs,z.1≠z.2:=by
 by_cases hm:0 < D.mass
 ·rw [ae_iff]
  simp only [ne_eq,not_not]
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  rw [qlL _ (measurableSet_eq_fun measurable_fst measurable_snd),k73]
  refine Finset.sum_eq_zero fun t _=>Finset.sum_eq_zero fun u _=> ?_
  by_cases hs:D.s t=D.s u
  ·have he:t=u:=by
     rw [←qbW D.b D.scale t,←qbW D.b D.scale u]
     exact congrArg (fun x=>D.b+(↑D.r:K)*x) hs
   have hn:2*dim K≠0:=by rcases jr K with h|h <;> omega
   rw [cross,he,k98,norm_zero,zero_pow hn,k73,ENNReal.ofReal_zero,zero_mul]
  rw [indicator_of_notMem (show (D.s t,D.s u) ∉ {z:Row K | z.1=z.2} from hs),k73]
 rw [pairs,if_neg hm]
 simp
end qk
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
structure Menu (K:Type) [RCLike K] where
 allows:qw K→ Prop
 err:ℝ
 pos:0 < err
 base : ∃ T,allows T ∧ ∀ u:Row K,zA u=1 → -err≤ T.gain u
def jB (A:ℕ→ Menu K):=
 Tendsto (fun i=>(A i).err) atTop (𝓝 0) ∧ ∀ T, ∀ᶠ i in atTop,(A i).allows T
lemma jB.comp {A:ℕ→ Menu K} (h:jB A)
  {φ:ℕ→ℕ} (hφ:Tendsto φ atTop atTop):jB (A ∘ φ):=
 ⟨h.1.comp hφ,fun T=>hφ.eventually (h.2 T)⟩
structure ql (K:Type) [RCLike K] where
 b:K
 r:ℝ
 scale:0 < r
 T:qw K
def ql.score (U:ql K) (t:K):=
 2*U.T.value (angle U.b U.r t)+log (beta K+1)/2 - log (zD U.b U.r t^dim K)
def ql.Valid (U:ql K) (A:Menu K) (L:ℝ):=
 ‖U.b‖ ≤ L^15∧U.r≤ L^15∧U.r⁻¹≤ L^15∧A.allows U.T
namespace qk
variable (D:qk K)
def award (T:qw K):=D.p.avg (fun t=>T.value (D.s t))
def test (T:qw K):ql K:=⟨D.b,D.r,D.scale,T⟩
structure qdx (A:Menu K) (T:qw K):Prop where
 ok:A.allows T
 floor : -A.err≤ D.award T
 good : ∀ U,A.allows U→ min 1 (D.award U)≤ D.award T+A.err
lemma choose (A:Menu K) : ∃ T,D.qdx A T:=by
 obtain ⟨B,hB,hb⟩:=A.base
 have hh : -A.err≤ D.award B:=D.p.qbq fun _ _=>hb _ (qaR _)
 let s:=(fun T=>min 1 (D.award T)) '' {T | A.allows T}
 have hs:s.Nonempty:=⟨_,B,hB,rfl⟩
 have hb':BddAbove s:=by
  refine ⟨1,?_⟩
  rintro _ ⟨T,_,rfl⟩
  exact min_le_left _ _
 obtain ⟨_,⟨T,hT,rfl⟩,ht⟩:=exists_lt_of_lt_csSup hs (sub_lt_self _ A.pos)
 have hu (U) (hU:A.allows U):min 1 (D.award U)≤ D.award T+A.err:=by
  have he:min 1 (D.award U)≤ sSup s:=le_csSup hb' ⟨U,hU,rfl⟩
  linarith only [he,ht,min_le_right (1:ℝ) (D.award T)]
 rcases k39 (D.award B) (D.award T) with hk|hk
 ·exact ⟨T,hT,hh.trans hk,hu⟩
 exact ⟨B,hB,hh,fun U hU=>(hu U hU).trans (k2 hk _)⟩
def jensen:=log D.B - D.p.avg (fun t=>log (D.weight t))
def target:=D.B^2/(beta K+1)
def defect (A:Menu K) (L:ℝ) (T:qw K):=D.mass+L⁻¹ - 1 +
 2*D.p.avg (fun t=>(D.test T).score t - log (D.a t))+4*A.err
lemma qcz:0≤ D.jensen:=k97.mpr
 (D.p.qfa D.B_pos D.ju k38)
lemma qdl:0 < D.target:=
 k23 (k91 D.B_pos) (by linarith [qZ K])
lemma qna (T:qw K) :
  D.p.avg (fun t=>(D.test T).score t - log (D.a t)) =
   2*D.award T+log (beta K+1)/2 - D.p.avg (fun t=>log (D.weight t)):=by
 rw [award,←D.p.jW,←D.p.qA (log (beta K+1)/2),
  ←D.p.qP,←D.p.qQ]
 apply D.p.ji
 intro t ht
 rw [weight,log_mul (D.pos t ht).ne' (k83 (D.q_pos _) _).ne']
 unfold test ql.score s q
 ring
lemma qnK (A:Menu K) (L:ℝ) (T:qw K) :
  D.defect A L T=(D.mass+L⁻¹ - D.target)+Law.slack D.target +
   2*D.jensen+4*(D.award T+A.err):=by
 have hp:0 < beta K+1:=by linarith [qZ K]
 rw [defect,qna,jensen,Law.slack,target,
  log_div (k91 D.B_pos).ne' hp.ne',log_pow]
 push_cast
 ring
end qk
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace qk
variable {D:qk K} {A:Menu K} {L:ℝ} {T:qw K}
structure Fit (D:qk K) (A:Menu K) (L:ℝ) (T:qw K):Prop where
 valid:(D.test T).Valid A L
 chosen:D.qdx A T
 balanced:D.target≤ D.mass+L⁻¹
lemma Fit.parts (h:D.Fit A L T) :
  D.mass+L⁻¹ - D.target≤ D.defect A L T∧Law.slack D.target≤ D.defect A L T ∧
  D.jensen≤ D.defect A L T∧D.award T+A.err≤ D.defect A L T:=by
 rw [qnK]
 have h₁:=h.balanced
 have h₂:=Law.qaQ D.qdl
 have h₃:=D.qcz
 have h₄:=h.chosen.floor
 refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
lemma Fit.nn (h:D.Fit A L T):0≤ D.defect A L T:=D.qcz.trans h.parts.2.2.1
lemma Fit.compete (h:D.Fit A L T) (U:qw K) (hU:A.allows U) :
  min 1 (D.award U)≤ D.defect A L T:=
 (h.chosen.good _ hU).trans h.parts.2.2.2
set_option maxHeartbeats 1600000 in
lemma qjC (A:Menu K) (p:Law K) (a:K→ℝ) (hL:100≤ L)
  (hp : ∀ t∈p.space,0 < a t) (ha : ∀ t∈p.space,a t≤ L)
  (hr : ∀ t∈p.space, ‖t‖ ≤ L) :
  ∃ (D:qk K) (T:qw K),D.p=p∧D.a=a∧D.Fit A L T:=by
 let C:Cloud K K:=⟨p.space,fun t=>p.wt t*a t,id⟩
 have hc:C.jv L:=by
  refine ⟨hL,fun t ht=>k67 (p.pos t ht).le (hp t ht).le,?_,hr⟩
  simpa only [Cloud.total,C,k68,Law.avg] using p.qdD ha
 obtain ⟨b,r,hr,hb,hr₁,hr₂,hc'⟩:=hc.center
 let D:qk K:=⟨p,a,hp,b,r,hr⟩
 obtain ⟨T,hT⟩:=D.choose A
 refine ⟨D,T,rfl,rfl,⟨hb,hr₁,hr₂,hT.ok⟩,hT,?_⟩
 have hs:C.cost b r=D.B:=by
  simp only [Cloud.cost,Cloud.total,C,id,qk.B,Law.avg,D,weight,q,k55]
 have hm:C.pairCost=D.mass:=by
  simp only [Cloud.pairCost,Cloud.total,C,id,qk.mass,D,cross,coef,
   Finset.mul_sum,k55]
 rw [hs,hm,k56 (beta K+1)] at hc'
 exact (k19 (by linarith [qZ K]:0 < beta K+1)).mpr hc'
end qk
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace qk
variable {D:ℕ→ qk K} {A:ℕ→ Menu K} {L:ℕ→ℝ} {T:ℕ→ qw K}
structure Tight (D:ℕ→ qk K) (A:ℕ→ Menu K)
  (L:ℕ→ℝ) (T:ℕ→ qw K):Prop where
 fit : ∀ i,(D i).Fit (A i) (L i) (T i)
 cap:Tendsto L atTop atTop
 tests:jB A
 loss:Tendsto (fun i=>(D i).defect (A i) (L i) (T i)) atTop (𝓝 0)
lemma Tight.sharp (h:Tight D A L T):ve (fun i=>(D i).original):=by
 intro U ε hε
 filter_upwards [h.tests.2 U,h.loss.eventually_lt_const (lt_min one_pos hε)] with i hi hl
 rw [original,Law.qiM]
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
   (fun i=>(D i).qcz) (fun i=>(h.fit i).parts.2.2.1)
 exact Law.qdI hj fun i s _=>(D i).p.qiO _ (D i).ju s
lemma Tight.target (h:Tight D A L T) :
  Tendsto (fun i=>(D i).target) atTop (𝓝 1):=
 Law.qnB (fun i=>(D i).qdl)
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
   (fun i=>Law.qaQ (D i).qdl) (fun i=>(h.fit i).parts.2.1))
lemma Tight.mass (h:Tight D A L T):Tendsto (fun i=>(D i).mass) atTop (𝓝 1):=by
 have he:Tendsto (fun i=>(D i).mass+(L i)⁻¹ - (D i).target) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
   (fun i=>k97.mpr (h.fit i).balanced) (fun i=>(h.fit i).parts.1)
 simpa only [k93,k8,zero_add,k99,Function.comp_apply] using
  (he.add h.target).sub (tendsto_inv_atTop_zero.comp h.cap)
lemma Tight.factors (h:Tight D A L T) :
  Tendsto (fun i=>(D i).factor) atTop (𝓝 (beta K+1)):=by
 have hp:beta K+1≠0:=by linarith [qZ K]
 have ht:=(h.target.mul_const (beta K+1)).div h.mass one_ne_zero
 rw [k76,div_one] at ht
 apply ht.congr'
 filter_upwards with i
 simp only [Pi.div_apply,qk.target,k21 _ hp,factor]
set_option maxHeartbeats 1600000 in
lemma Tight.converge (h:Tight D A L T) :
  Weak atTop (fun i=>(D i).pairs) (jy K (vq K)):=by
 obtain ⟨N,hN⟩:=eventually_atTop.mp (h.mass.eventually_const_lt zero_lt_one)
 have he (i:ℕ):(D (i+N)).pairs=pairLaw (D (i+N)).changed (D (i+N)).factor:=
  if_pos (hN _ (Nat.le_add_left _ _))
 have ht:=tendsto_add_atTop_nat N
 have hs:ve (fun i=>(D (i+N)).original):=
  fun U ε hε=>ht.eventually (h.sharp U ε hε)
 have hw:=hs.qlI (μ:=fun i=>(D (i+N)).changed) (a:=fun i=>(D (i+N)).factor)
  (fun i=>inferInstance) (fun i=>inferInstance) (h.below.comp ht)
  (fun i=>(D (i+N)).qjw) (h.factors.comp ht) (fun i=>he i ▸ (D (i+N)).pairs_prob)
 have hw':Weak atTop (fun i=>(D (i+N)).pairs) (jy K (vq K)):=
  hw.same (Eventually.of_forall fun i=>(he i).symm) (fun i=>inferInstance)
 exact ⟨fun _=>inferInstance,hw'.limit,(tendsto_add_atTop_iff_nat N).mp hw'.tendsto⟩
end qk
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {Ω:Type}
def qag (m:Measure (Line K)) (D:qk K):=
 (m.prod D.pairs).map evaluate
lemma qab:Measurable (evaluate (K:=K)):=by
 unfold evaluate onLine
 fun_prop
def qdy (p:Law Ω) (m:Ω→ Measure (Line K)) (D:Ω→ qk K)
  (P:Measure (Label K)) (δ:ℝ):=
 ∀ s,MeasurableSet s →
  (∑ x∈p.space,ENNReal.ofReal (p.wt x*(D x).mass)*qag (m x) (D x) s) ≤
   P.prod P s+ENNReal.ofReal δ
def qbR (μ:Measure (Mat K)) (U V:Mat K→ₗ[ℝ] Row K) (I:ℝ):=
 ∀ s,MeasurableSet s→μ.map (U.prod V) s≤(μ.map U).prod (μ.map V) s +
  ENNReal.ofReal (2*√I)
structure Batch (A:Menu K) (L δ:ℝ) where
 X:Type
 p:Law X
 D:X→ qk K
 T:X→ qw K
 m:X→ Measure (Line K)
 P:Measure (Label K)
 U:Mat K→ₗ[ℝ] Row K
 V:Mat K→ₗ[ℝ] Row K
 I:ℝ
 pos:0≤ I
 fit : ∀ x∈p.space,(D x).Fit A L (T x)
 sample : ∀ x∈p.space,IsProbabilityMeasure (m x)
 line : ∀ x∈p.space, ∀ᵐ a ∂m x,goodLine a
 prob:IsProbabilityMeasure P
 diffuse:vd P
 raw:qdy p m D P δ
 left:Function.Surjective U
 right:Function.Surjective V
 vI:qbR ((p.mix m).map decode) U V I
namespace Batch
variable {A:Menu K} {L δ:ℝ} (B:Batch A L δ)
def err (x:B.X):=(B.D x).defect A L (B.T x)
def loss:=B.p.avg B.err+B.I
def income:=B.p.avg (fun x=>(B.D x).p.avg (fun t =>
 ((B.D x).test (B.T x)).score t - log ((B.D x).a t)))
lemma qay (x:B.X) (hx:x∈B.p.space):0≤ B.err x:=
 (B.fit _ hx).nn
lemma qkG:0≤ B.loss:=k5 (B.p.qau B.qay) B.pos
lemma qfw (x:B.X) (hx:x∈B.p.space) :
  IsProbabilityMeasure (qag (B.m x) (B.D x)):=by
 have:=B.sample _ hx
 exact jk (by infer_instance) qab
lemma qhk (hδ:0≤δ) :
  B.p.avg (fun x=>(B.D x).mass)≤1+δ:=by
 have:=B.prob
 apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
 rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,Law.avg,
  ENNReal.ofReal_sum_of_nonneg (fun x hx=>k67 (B.p.pos _ hx).le (B.D x).qaF)]
 have hr:=B.raw _ MeasurableSet.univ
 rw [measure_univ] at hr
 refine k40 ?_ hr
 refine Finset.sum_le_sum fun x hx=> ?_
 have:=B.qfw x hx
 rw [measure_univ,k68]
lemma qkF (hδ:0≤δ) :
  B.loss≤2*B.income+B.I+δ+L⁻¹+4*A.err:=by
 unfold loss err qk.defect income
 rw [Law.qP,Law.qP,Law.qQ,Law.qP,Law.qA,Law.qA,Law.jW,
  Law.qA]
 linarith only [B.qhk hδ]
lemma compare (s:Set (Label K × Label K)) (hs:MeasurableSet s) :
  (jw B.p B.m (fun x=>(B.D x).pairs)).map evaluate s ≤
   B.P.prod B.P s+(ENNReal.ofReal δ +
     ENNReal.ofReal (B.p.avg (fun x=>Law.shortage (B.D x).mass))):=by
 rw [jw,Law.vo _ _ qab,←add_assoc]
 exact (B.p.qfe B.qfw (fun x _=>(B.D x).qaF) s).trans
  (k2 (B.raw s hs) _)
end Batch
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace Batch
variable {A:ℕ→ Menu K} {L δ:ℕ→ℝ} {B: ∀ i,Batch (A i) (L i) (δ i)}
lemma small (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0)) :
  Law.jC (fun i=>(B i).p) (fun i=>(B i).err):=
 ⟨fun i=>(B i).qay,
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun i=>(B i).p.qau (B i).qay)
   (fun i=>k28 (B i).pos)⟩
lemma qnu (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jB A) :
  Tendsto (fun i=>(B i).p.avg (fun x=>Law.shortage ((B i).D x).mass)) atTop (𝓝 0):=by
 apply (small h).test (f:=fun i x=>Law.shortage ((B i).D x).mass) zero_le_one
 ·intro i x _
  rw [abs_of_nonneg (Law.qdh _)]
  exact max_le (sub_le_self _ ((B i).D x).qaF) zero_le_one
 intro φ hφ x hx he
 have ht:qk.Tight (fun i=>(B (φ i)).D (x i)) (A ∘ φ) (L ∘ φ)
   (fun i=>(B (φ i)).T (x i)):=
  ⟨fun i=>(B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
 simpa only [Law.shortage,k98,max_self] using
  ((tendsto_const_nhds (x:=(1:ℝ))).sub ht.mass).max (tendsto_const_nhds (x:=(0:ℝ)))
lemma atSmall (hL:Tendsto L atTop atTop) (hA:jB A) :
  Law.vb (fun i=>(B i).p) (fun i=>(B i).err)
   (fun i x=>((B i).D x).pairs) (jy K (vq K)):=by
 intro φ hφ x hx he
 exact qk.Tight.converge (A:=A ∘ φ) (L:=L ∘ φ) (D:=fun i=>(B (φ i)).D (x i))
  (T:=fun i=>(B (φ i)).T (x i))
  ⟨fun i=>(B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
lemma qkz (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jB A) :
  IsProbabilityMeasure (jy K (vq K)):=by
 have hx (i) : ∃ x∈(B i).p.space,(B i).err x≤(B i).p.avg (B i).err:=by
  by_contra! hc
  have hh:=(B i).p.vX (w:=fun x=>(B i).err x - (B i).p.avg (B i).err)
   (fun _ hx=>sub_pos.mpr (hc _ hx))
  rw [Law.qQ,Law.qA,k98] at hh
  exact lt_irrefl _ hh
 choose x hx he using hx
 have ht:=tendsto_of_tendsto_of_tendsto_of_le_of_le
  tendsto_const_nhds (small h).small (fun i=>(B i).qay _ (hx i)) he
 exact (atSmall (B:=B) hL hA id tendsto_id x hx ht).limit
set_option maxHeartbeats 1600000 in
lemma vH [Fact qa.jL] (h:Tendsto (fun i=>(B i).loss) atTop (𝓝 0))
  (hL:Tendsto L atTop atTop) (hA:jB A) (hδ:Tendsto δ atTop (𝓝 0)):False:=by
 have:=qkz h hL hA
 refine qjz (qlE K) (atSmall (B:=B) hL hA) (small h)
  (fun i=>(B i).sample) (fun _ _ _=>inferInstance) (fun i=>(B i).line)
  (fun _ _ _=>qk.qlM _) (fun i=>(B i).prob)
  (fun i=>(B i).diffuse) ?_ (fun i=>(B i).left) (fun i=>(B i).right) ?_
 ·refine ⟨_,?_,Eventually.of_forall fun i=>(B i).compare⟩
  simpa only [ENNReal.ofReal_zero,k9] using (ENNReal.tendsto_ofReal hδ).add
   (ENNReal.tendsto_ofReal (qnu h hL hA))
 have hi:Tendsto (fun i=>(B i).I) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun i=>(B i).pos) (fun i=>k27 ((B i).p.qau (B i).qay))
 exact Law.qdI hi (fun i=>(B i).vI)
end Batch
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
lemma qht [Fact qa.jL] {A:ℕ→ Menu K} {L δ:ℕ→ℝ}
  (hL:Tendsto L atTop atTop) (hA:jB A) (hδ:Tendsto δ atTop (𝓝 0)) :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ i in atTop,
   ∀ B:Batch (A i) (L i) (δ i),c≤ B.loss:=by
 simp only [eventually_atTop]
 by_contra! hc
 choose φ hφ B hB using fun j:ℕ=>hc (1/((j:ℝ)+1)) (by positivity) j
 have ht:=tendsto_atTop_mono hφ tendsto_id
 have he:=tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (fun i=>(B i).qkG)
  (fun i=>(hB i).le)
 exact Batch.vH (A:=A ∘ φ) (L:=L ∘ φ) (δ:=δ ∘ φ) (B:=B)
  he (hL.comp ht) (hA.comp ht) (hδ.comp ht)
lemma qjX [Fact qa.jL] {A:ℕ→ Menu K} {L δ:ℕ→ℝ}
  (hL:Tendsto L atTop atTop) (hA:jB A) (hδ:Tendsto δ atTop (𝓝 0)) :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ i in atTop,0≤δ i →
   ∀ B:Batch (A i) (L i) (δ i),c≤ B.income+B.I/2:=by
 obtain ⟨c,hc,h⟩:=qht hL hA hδ
 have he:Tendsto (fun i=>δ i+(L i)⁻¹+4*(A i).err) atTop (𝓝 0):=by
  simpa only [Function.comp_apply,k73,k9] using
   (hδ.add (tendsto_inv_atTop_zero.comp hL)).add (hA.1.const_mul 4)
 refine ⟨c/4,by positivity,?_⟩
 filter_upwards [h,he.eventually_lt_const (half_pos hc)] with i hi he' hd B
 linarith only [hi B,B.qkF hd,he']
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
def vG (t u:K) (z:Mat K):Label K × Label K:=
 ((t,normal t z),(u,normal u z))
lemma qeL (t u:K):Measurable (vG t u):=by
 unfold vG
 simp only [qW]
 fun_prop
def qk.frame (D:qk K) (z:Mat K):Line K:=
 ((D.b,normal D.b z),(↑D.r,-((↑D.r:K) • z.1)))
lemma qk.qbl (D:qk K):Measurable D.frame:=by
 unfold frame
 simp only [qW]
 fun_prop
lemma qk.qjI (D:qk K) (z:Mat K):goodLine (D.frame z):=
 RCLike.ofReal_ne_zero.mpr D.scale.ne'
lemma qk.qjH (D:qk K) (z:Mat K):decode (D.frame z)=z:=by
 have hn:=RCLike.ofReal_ne_zero (K:=K) |>.mpr D.scale.ne'
 simp only [decode,frame,qW,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hn,k93]
lemma qk.qeE (D:qk K) (z:Mat K) (t:K) :
  onLine (D.frame z) (D.s t)=(t,normal t z):=by
 have ht:D.b+D.s t*(↑D.r:K)=t:=by
  rw [k56]; exact qbW _ D.scale _
 simp only [onLine,frame,Prod.mk_add_mk,Prod.smul_mk,k86,ht,
  smul_neg,k88,qW]
 conv_rhs=>rhs; rw [←ht,add_smul]
 congr 1
 abel
def cellLine (D:qk K) (E:Set (Mat K)):Measure (Line K):=
 (volume.restrict E).map D.frame
lemma qhF (D:qk K) {E:Set (Mat K)} (h:volume E=1) :
  IsProbabilityMeasure (cellLine D E):=
 jk ⟨by rwa [Measure.restrict_apply_univ]⟩ D.qbl
lemma qhG (D:qk K) (E:Set (Mat K)) :
  ∀ᵐ a ∂cellLine D E,goodLine a:=by
 simp only [goodLine]
 rw [cellLine,ae_map_iff D.qbl.aemeasurable
  (k25 continuous_snd.fst continuous_const).measurableSet]
 exact Eventually.of_forall D.qjI
lemma qhE (D:qk K) (E:Set (Mat K)) :
  (cellLine D E).map decode=volume.restrict E:=by
 have hm:Measurable (decode (K:=K)):=by unfold decode; fun_prop
 have he:decode ∘ D.frame=id:=funext D.qjH
 rw [cellLine,Measure.map_map hm D.qbl,he,Measure.map_id]
set_option maxHeartbeats 1600000 in
lemma qhI (D:qk K) (E:Set (Mat K))
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  ENNReal.ofReal D.mass*qag (cellLine D E) D s =
   ∑ t∈D.p.space, ∑ u∈D.p.space,ENNReal.ofReal (D.cross t u) *
     volume.restrict E (vG t u ⁻¹' s):=by
 have:SFinite (cellLine D E):=by unfold cellLine; infer_instance
 rw [qag,Measure.map_apply qab hs,Measure.prod_apply_symm (qab hs),
  D.qcQ (measurable_measure_prodMk_right (qab hs))]
 refine Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun u _=> ?_
 rw [cellLine,Measure.map_apply D.qbl
  (measurable_prodMk_right (qab hs))]
 have he:(fun z=>evaluate (D.frame z,D.s t,D.s u))=vG t u:=by
  ext1 z
  rw [evaluate,D.qeE,D.qeE,vG]
 rw [←preimage_comp,←preimage_comp]
 exact congrArg (fun f=>ENNReal.ofReal (D.cross t u)*volume.restrict E (f ⁻¹' s)) he
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
structure jo (K:Type) [RCLike K] where
 slopes:Finset K
 f:K→ Row K→ℝ≥0∞
 meas : ∀ t,Measurable (f t)
 finite : ∀ t,(∫⁻ x,f t x) < ∞
namespace jo
variable (R:jo K)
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
lemma diffuse:vd R.labelLaw:=by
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
lemma qlF {t u:K} (h:t≠u) :
  (R.pairMap t u).map (offsets t u) =
   (volume.withDensity (R.f t)).prod (volume.withDensity (R.f u)):=by
 rw [prod_withDensity (R.meas t) (R.meas u)]
 have hw:Measurable (fun x:Mat K=>R.f t x.1*R.f u x.2):=
  ((R.meas t).comp measurable_fst).mul ((R.meas u).comp measurable_snd)
 have he:=qme (qls h) hw
 rw [withDensity_smul_measure,←withDensity_smul _
  (hw.comp (qfp _ _).measurable)] at he
 exact he
lemma qlH (t u:K) {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  R.pairMap t u (vG t u ⁻¹' s)≤(R.sliceLaw t).prod (R.sliceLaw u) s:=by
 by_cases h:t=u
 ·have hn:2*dim K≠0:=by rcases jr K with h|h <;> omega
  simp [pairMap,h,jac,hn]
 have:=isFiniteMeasure_withDensity (R.finite t).ne
 have:=isFiniteMeasure_withDensity (R.finite u).ne
 have hm:Measurable (Prod.map (Prod.mk t) (Prod.mk u):Mat K→ Label K × Label K):=
  measurable_prodMk_left.prodMap measurable_prodMk_left
 rw [sliceLaw,sliceLaw,Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
  ←R.qlF h,Measure.map_apply hm hs,
  Measure.map_apply (qfp _ _).measurable (hm hs)]
 exact k38
end jo
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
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
def lines (D:Ω→ qk K) (y:Ω):=cellLine (D y) (C.box y)
lemma qkB (D:Ω→ qk K) (y:Ω):IsProbabilityMeasure (C.lines D y):=
 qhF _ (C.unit y)
def cloud (p:Law Ω):=p.mix (fun y=>volume.restrict (C.box y))
lemma qhW (p:Law Ω) (D:Ω→ qk K) :
  (p.mix (C.lines D)).map decode=C.cloud p:=by
 have hm:Measurable (decode (K:=K)):=by unfold decode; fun_prop
 rw [Law.vo _ _ hm]
 exact p.qbw fun x _=>qhE _ _
lemma qhK (S:Finset Ω) (μ:Measure (Mat K)) {s:Set (Mat K)} (hs:MeasurableSet s) :
  ∑ y∈S,μ (s ∩ C.box y)≤μ s:=by
 have hd:(S:Set Ω).PairwiseDisjoint (fun y=>s ∩ C.box y):=
  fun _ _ _ _ hn=>(C.disjoint hn).mono inter_subset_right inter_subset_right
 rw [←measure_biUnion_finset hd (fun y _=>hs.inter (C.meas y))]
 exact measure_mono (iUnion₂_subset fun _ _=>inter_subset_left)
end Cells
namespace jo
variable (R:jo K)
def vx (D:qk K) (E:Set (Mat K)) (w:ℝ):=
 D.p.space⊆R.slopes ∧ ∀ t∈D.p.space, ∀ z∈E,
  ENNReal.ofReal (Real.sqrt w*D.coef t)≤ R.f t (normal t z)
lemma qjv {D:qk K} {E:Set (Mat K)} {w:ℝ}
  (h:R.vx D E w) (hw:0 < w) {t u:K} (ht:t∈D.p.space) (hu:u∈D.p.space)
  {z:Mat K} (hz:z∈E) :
  ENNReal.ofReal w*ENNReal.ofReal (D.cross t u) ≤
   jac t u*(R.f t (normal t z)*R.f u (normal u z)):=by
 refine k40 ?_ (k63 (mul_le_mul' (h.2 t ht _ hz) (h.2 u hu _ hz)) _)
 rw [jac,←ENNReal.ofReal_mul hw.le,
  ←ENNReal.ofReal_mul (k67 (Real.sqrt_nonneg _) (D.qce _ ht).le),
  ←ENNReal.ofReal_mul (k82 (norm_nonneg _) _)]
 apply k34
 congr 1
 unfold qk.cross
 linear_combination -D.coef t*D.coef u * ‖t-u‖^(2*dim K)*(Real.sq_sqrt hw.le)
lemma qhJ {D:qk K} {E:Set (Mat K)} {w:ℝ}
  (h:R.vx D E w) (hE:MeasurableSet E) (hw:0 < w)
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  ENNReal.ofReal (w*D.mass)*qag (cellLine D E) D s ≤
   ∑ t∈R.slopes, ∑ u∈R.slopes,R.pairMap t u (vG t u ⁻¹' s ∩ E):=by
 rw [ENNReal.ofReal_mul hw.le,k55,qhI D E hs,Finset.mul_sum]
 refine k40 ?_ (Finset.sum_le_sum_of_subset h.1)
 refine Finset.sum_le_sum fun t ht=> ?_
 rw [Finset.mul_sum]
 refine k40 ?_ (Finset.sum_le_sum_of_subset h.1)
 refine Finset.sum_le_sum fun u hu=> ?_
 have hm:=qeL t u hs
 rw [Measure.restrict_apply hm,←k55,pairMap,withDensity_apply _ (hm.inter hE),
  ←setLIntegral_const]
 apply setLIntegral_mono' (hm.inter hE)
 exact fun z hz=>R.qjv h hw ht hu hz.2
lemma qhL {D:Ω→ qk K} {C:Cells Ω K} {p:Law Ω}
  (h : ∀ y∈p.space,R.vx (D y) (C.box y) (p.wt y))
  {s:Set (Label K × Label K)} (hs:MeasurableSet s) :
  (∑ y∈p.space,ENNReal.ofReal (p.wt y*(D y).mass) *
   qag (C.lines D y) (D y) s)≤ R.labelLaw.prod R.labelLaw s:=by
 refine (Finset.sum_le_sum fun y hy =>
  R.qhJ (h y hy) (C.meas y) (p.pos y hy) hs).trans ?_
 rw [R.iid hs,Finset.sum_comm]
 refine Finset.sum_le_sum fun t _=> ?_
 rw [Finset.sum_comm]
 exact Finset.sum_le_sum fun u _=>(C.qhK _ _ (qeL _ _ hs)).trans
  (R.qlH t u hs)
end jo
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
namespace jo
variable {Ω:Type} {R:jo K} {H δ:ℝ}
lemma qlp (hc:R.labelLaw univ=ENNReal.ofReal H) (hp:0 < H) :
  ∃ P:Measure (Label K),IsProbabilityMeasure P∧vd P ∧
   R.labelLaw=ENNReal.ofReal H • P:=by
 have hn:=(ENNReal.ofReal_pos.mpr hp).ne'
 refine ⟨(ENNReal.ofReal H)⁻¹ • R.labelLaw,⟨?_⟩,?_,?_⟩
 ·rw [Measure.smul_apply,k86,hc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]
 ·intro s hs hh
  rw [Measure.smul_apply,R.diffuse s hs hh,smul_zero]
 rw [k88,ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top,k77]
set_option maxHeartbeats 1600000 in
lemma qmu {D:Ω→ qk K} {C:Cells Ω K} {p:Law Ω}
  (h : ∀ y∈p.space,R.vx (D y) (C.box y) (p.wt y))
  (hc:R.labelLaw univ=ENNReal.ofReal H) (hp:0 < H)
  (hd:H^2≤1+δ) (hδ:0≤δ) :
  ∃ P:Measure (Label K),IsProbabilityMeasure P∧vd P ∧
   qdy p (C.lines D) D P δ:=by
 obtain ⟨P,hP,hf,he⟩:=qlp hc hp
 refine ⟨P,hP,hf,?_⟩
 intro s hs
 refine (R.qhL h hs).trans ?_
 have:IsFiniteMeasure (ENNReal.ofReal H • P):=Measure.smul_finite _ ENNReal.ofReal_ne_top
 rw [he,Measure.prod_smul_left,Measure.prod_smul_right,
  Measure.smul_apply,Measure.smul_apply,k86,k86,←k55,
  ←ENNReal.ofReal_mul hp.le,←sq]
 refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans ?_
 rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,add_mul,k76]
 exact k3 (k65 bot_le prob_le_one) _
end jo
variable {Ω:Type} {A:Menu K} {L δ:ℝ}
def jn (A:Menu K) (L δ c:ℝ):=
 ∀ B:Batch A L δ,c≤ B.income+B.I/2
lemma jn.cells {c:ℝ} (h:jn A L δ c)
  {p:Law Ω} {C:Cells Ω K} {R:jo K}
  {D:Ω→ qk K} {T:Ω→ qw K}
  (ht : ∀ y∈p.space,(D y).Fit A L (T y))
  (hm : ∀ y∈p.space,R.vx (D y) (C.box y) (p.wt y))
  {H:ℝ} (hc:R.labelLaw univ=ENNReal.ofReal H) (hp:0 < H)
  (hd:H^2≤1+δ) (hδ:0≤δ)
  {U V:Mat K→ₗ[ℝ] Row K} (hu:Function.Surjective U) (hv:Function.Surjective V)
  {I:ℝ} (hi:0≤ I) (he:qbR (C.cloud p) U V I) :
  c≤ p.avg (fun y=>(D y).p.avg (fun t =>
   ((D y).test (T y)).score t - Real.log ((D y).a t)))+I/2:=by
 obtain ⟨P,hP,hf,hr⟩:=jo.qmu hm hc hp hd hδ
 rw [←C.qhW p D] at he
 exact h ⟨Ω,p,D,T,C.lines D,P,U,V,I,hi,ht,fun y _=>C.qkB D y,
  fun _ _=>qhG _ _,hP,hf,hr,hu,hv,he⟩
end qa.qb
end
end
section
section
open Finset Real
namespace qa.Law
variable {Ω α β:Type*} (p:Law Ω)
def marginal (X:Ω→α):Law α:=
 ⟨p.values X,p.mass X,fun _ h=>p.qI h,p.vK X⟩
lemma qaY (X:Ω→α) (f:α→ℝ) :
  (p.marginal X).avg f=p.avg (fun z=>f (X z)):=
 (p.qaX X f).symm
lemma qkL (X:Ω→α) (Y:α→β) (j:β) :
  (p.marginal X).mass Y j=p.mass (fun z=>Y (X z)) j:=by
 rw [qbt,qaY,←qbt]
def given (Y:Ω→β) (j:β):Law Ω:=
 if h:j∈p.values Y then
  {space:=p.fiber Y j
   wt:=fun z=>p.wt z/p.mass Y j
   pos:=fun _ hz=>k23 (p.pos _ (p.jl.mp hz).1) (p.qI h)
   total:=by
     rw [←Finset.sum_div]
     exact k24 (p.qI h).ne' }
 else p
lemma qaz {Y:Ω→β} {j:β} (h:j∈p.values Y) :
  (p.given Y j).space=p.fiber Y j:=by simp [given,h]
lemma qeI {Y:Ω→β} {j:β} (h:j∈p.values Y) (z:Ω) :
  (p.given Y j).wt z=p.wt z/p.mass Y j:=by simp [given,h]
lemma qeH {Y:Ω→β} {j:β} (h:j∈p.values Y) (X:Ω→α) (i:α) :
  (p.given Y j).mass X i=p.mass (joint X Y) (i,j)/p.mass Y j:=by
 simp only [mass,fiber,qaz _ h,qeI _ h,←sum_div,filter_filter,joint,
  Prod.mk.injEq,and_comm]
lemma qjO {Y:Ω→β} {j:β} (h:j∈p.values Y) (X:Ω→α) :
  (p.given Y j).values X=p.after X Y j:=by rw [values,qaz _ h]; rfl
lemma qca (Y:Ω→β) (f:β→Ω→ℝ) :
  (p.marginal Y).avg (fun j=>(p.given Y j).avg (f j))=p.avg (fun z=>f (Y z) z):=by
 unfold avg marginal
 dsimp only
 rw [←p.qdk Y (fun z=>p.wt z*f (Y z) z)]
 apply k100 rfl
 intro j hj
 rw [qaz _ hj,k72]
 refine k100 rfl fun z hz=> ?_
 rw [qeI _ hj,(p.jl.mp hz).2,←k55,k58 _ (p.qI hj).ne']
lemma qdE (X:Ω→α) (Y:Ω→β) (g:β→α→ℝ) :
  (p.marginal Y).avg (fun j=>((p.given Y j).marginal X).avg (g j)) =
   p.avg (fun z=>g (Y z) (X z)):=by
 simp only [qaY (p.given _ _)]
 exact p.qca Y (fun j z=>g j (X z))
lemma qje (X:Ω→α) (Y:Ω→β) :
  (p.marginal Y).avg (fun j=>(p.given Y j).ent X)=p.cond X Y:=by
 unfold cond ent
 rw [p.qca,←p.qQ]
 apply p.ji
 intro z hz
 rw [p.qeH (p.qF Y hz),log_div (show p.mass (joint X Y) (X z,Y z)≠0 from (p.observed (joint X Y) hz).ne') (p.observed Y hz).ne']
 unfold joint
 ring
end qa.Law
end
section
open Finset Real
namespace qa.Law
variable {Ω α β:Type*} (p:Law Ω)
variable (X:Ω→α) (Y:Ω→β)
def jt (z:α × β):=p.mass X z.1*p.mass Y z.2
def vm (z:α × β):=p.jt X Y z/p.mass (joint X Y) z
lemma vn :
  p.values (joint X Y)⊆p.values X ×ˢ p.values Y:=by
 intro z hz
 obtain ⟨x,hx,rfl⟩:=p.qC.mp hz
 exact k50.mpr ⟨p.qF X hx,p.qF Y hx⟩
lemma qlY (z:α × β):0≤ p.jt X Y z:=
 k67 (p.qS _ _) (p.qS _ _)
lemma qfO {z:α × β} (hz:z∈p.values (joint X Y)) :
  0 < p.jt X Y z:=by
 obtain ⟨h₁,h₂⟩:=k50.mp (p.vn X Y hz)
 exact k69 (p.qI h₁) (p.qI h₂)
lemma qfU {z:α × β} (hz:z∈p.values (joint X Y)) :
  0 < p.vm X Y z:=k23 (p.qfO X Y hz) (p.qI hz)
lemma qcd {z:α × β} (hz:z∈p.values (joint X Y)) :
  p.mass (joint X Y) z*p.vm X Y z=p.jt X Y z:=
 k58 _ (p.qI hz).ne'
lemma qmq :
  (p.marginal (joint X Y)).avg (p.vm X Y)≤1:=by
 unfold avg marginal
 dsimp only
 rw [k100 rfl (fun _ hz=>p.qcd X Y hz)]
 have hs:=k105 (f:=p.jt X Y)
  (p.vn X Y) (fun i _ _=>p.qlY X Y i)
 simp only [sum_product,jt,←k72,p.vK,k68] at hs
 exact hs
lemma qmp :
  (p.marginal (joint X Y)).avg (fun z=>log (p.vm X Y z)) = -p.info X Y:=by
 rw [qaY,info,ent,ent,ent,←qP,←qQ,←qat]
 apply p.ji
 intro z hz
 rw [vm,log_div (p.qfO X Y (p.qF (joint X Y) hz)).ne'
  (p.observed (joint X Y) hz).ne',jt]
 simp only [joint,log_mul (p.observed X hz).ne' (p.observed Y hz).ne']
 ring
lemma qfV :
  (p.marginal (joint X Y)).avg (fun z=>slack (p.vm X Y z))≤ p.info X Y:=by
 unfold slack
 rw [qQ,p.qmp,qQ,qA]
 linarith only [p.qmq X Y]
end qa.Law
end
section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace qa.Law
variable {Ω X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {α β:Type*} (p:Law Ω) (A:Ω→α) (B:Ω→β) (M:α→ Measure X) (N:β→ Measure Y) [∀ i,IsProbabilityMeasure (M i)] [∀ j,IsProbabilityMeasure (N j)]
lemma qla (s:Set (X × Y)) :
  ((p.marginal A).mix M).prod ((p.marginal B).mix N) s =
   ∑ z∈p.values A ×ˢ p.values B,
     ENNReal.ofReal (p.jt A B z)*(M z.1).prod (N z.2) s:=by
 have:=(p.marginal B).qaJ (m:=N) (fun _ _=>inferInstance)
 rw [qfh,jI,Finset.sum_product]
 apply Finset.sum_congr rfl
 intro i hi
 rw [qlX,jI,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [jt,ENNReal.ofReal_mul (p.qS _ _),k55]
 rfl
lemma qkY (s:Set (X × Y)) :
  ((p.marginal (joint A B)).mix (fun z=>(M z.1).prod (N z.2))) s ≤
   ((p.marginal A).mix M).prod ((p.marginal B).mix N) s +
     ENNReal.ofReal (2 * √(p.info A B)):=by
 have h:=(p.marginal (joint A B)).qfi
  (m:=fun z=>(M z.1).prod (N z.2)) (fun _ _=>inferInstance)
  (w:=p.vm A B) (fun _ hz=>p.qfU _ _ hz) s
 rw [qla]
 refine h.trans (k1 ?_ (ENNReal.ofReal_le_ofReal
  (k61 (sqrt_le_sqrt (p.qfV A B)) (by norm_num))))
 refine k40 ?_ (Finset.sum_le_sum_of_subset (p.vn A B))
 exact k34 (Finset.sum_congr rfl fun z hz=>by
  dsimp only [marginal]
  rw [p.qcd _ _ hz])
omit [∀ j,IsProbabilityMeasure (N j)] in
lemma qff {γ:Type*} (Z:Ω→γ) (f:γ→α) :
  (p.marginal Z).mix (fun z=>M (f z))=(p.marginal (fun z=>f (Z z))).mix M:=by
 ext s _
 rw [jI,jI]
 have he:=(p.marginal Z).qaX f (fun i=>(M i).real s)
 have hs:(p.marginal Z).values f=p.values (fun z=>f (Z z)):=by
  simp only [marginal,values,Finset.image_image,Function.comp_def]
 rw [hs] at he
 simp only [qkL] at he
 have hh:=congrArg ENNReal.ofReal he
 rw [avg,ENNReal.ofReal_sum_of_nonneg (fun _ hz =>
  k67 ((p.marginal Z).pos _ hz).le measureReal_nonneg),
  ENNReal.ofReal_sum_of_nonneg (fun _ _=>k67 (p.qS _ _) measureReal_nonneg)] at hh
 simpa only [marginal,ENNReal.ofReal_mul (p.qS _ _),
  Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
end qa.Law
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
namespace Cells
variable {α β Ω:Type} {C:Cells (α × β) K} {U V:Mat K→ₗ[ℝ] Row K}
structure qaU (C:Cells (α × β) K) (U V:Mat K→ₗ[ℝ] Row K):Prop where
 left:Function.Surjective U
 right:Function.Surjective V
 split : ∃ (M:α→ Measure (Row K)) (N:β→ Measure (Row K)),
  (∀ i,IsProbabilityMeasure (M i))∧(∀ j,IsProbabilityMeasure (N j)) ∧
  ∀ z,(volume.restrict (C.box z)).map (U.prod V)=(M z.1).prod (N z.2)
set_option maxHeartbeats 1600000 in
lemma qaU.control (h:C.qaU U V) (p:Law Ω) (X:Ω→α) (Y:Ω→β) :
  qbR (C.cloud (p.marginal (Law.joint X Y))) U V (p.info X Y):=by
 obtain ⟨M,N,hM,hN,he⟩:=h.split
 let μ:=C.cloud (p.marginal (Law.joint X Y))
 have hm:=(U.prod V).continuous_of_finiteDimensional.measurable
 have hj:μ.map (U.prod V) =
   (p.marginal (Law.joint X Y)).mix (fun z=>(M z.1).prod (N z.2)):=by
  unfold μ cloud
  rw [Law.vo _ _ hm]
  exact Law.qbw _ fun z _=>he z
 have hl:μ.map U=(p.marginal X).mix M:=by
  change μ.map (Prod.fst ∘ (U.prod V))=_
  rw [←Measure.map_map measurable_fst hm,hj,Law.vo _ _ measurable_fst]
  simp only [Measure.map_fst_prod,measure_univ,k77]
  exact p.qff M (Law.joint X Y) Prod.fst
 have hr:μ.map V=(p.marginal Y).mix N:=by
  change μ.map (Prod.snd ∘ (U.prod V))=_
  rw [←Measure.map_map measurable_snd hm,hj,Law.vo _ _ measurable_snd]
  simp only [Measure.map_snd_prod,measure_univ,k77]
  exact p.qff N (Law.joint X Y) Prod.snd
 intro s _
 change μ.map (U.prod V) s≤(μ.map U).prod (μ.map V) s+_
 rw [hj,hl,hr]
 exact p.qkY X Y M N s
end Cells
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J:Type}
structure qK (Ω X K J:Type) where
 p:Law Ω
 y:Ω→ X
 t:Ω→ K
 key:X→ K→ J
 N:ℝ
 pos:0 < N
namespace qK
variable (B:qK Ω X K J)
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
lemma vA (k:J) (t:K):0≤ B.density k t:=
 k22 (B.p.qS _ _) B.pos.le
lemma vS (y:X) (t:K):0≤ B.weight y t:=B.p.qS _ _
lemma qba (y:X) (t:K):0≤ B.cost y t:=
 k22 (B.vS _ _) (B.vA _ _)
lemma qar {y:X} (hy:y∈B.prior.space) {t:K} :
  t∈(B.post y).space ↔ B.seen y t:=by
 change t∈(B.p.given B.y y).values B.t ↔ _
 rw [B.p.qjO hy,B.p.qV,seen,B.p.qC]
 simp only [joint,Prod.mk.injEq,and_comm]
lemma vO {y:X} {t:K} (h:B.seen y t):y∈B.prior.space:=
 (Finset.mem_product.mp (B.p.vn _ _ h)).2
lemma qdg {y:X} {t:K} (h:B.seen y t):t∈B.p.values B.t:=
 (Finset.mem_product.mp (B.p.vn _ _ h)).1
lemma obs (x:Ω) (hx:x∈B.p.space):B.seen (B.y x) (B.t x):=
 B.p.qF (joint B.t B.y) hx
lemma qnh {y:X} {t:K} (h:B.seen y t) :
  B.key y t∈B.p.after B.bin B.t t:=by
 obtain ⟨x,hx,he⟩:=B.p.qC.mp h
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.t x,B.y x)=(t,y) from he)
 exact B.p.qV.mpr ⟨x,hx,rfl,rfl⟩
lemma ju {y:X} {t:K} (h:B.seen y t):0 < B.weight y t:=
 B.p.qI h
lemma qci {y:X} {t:K} (h:B.seen y t) :
  0 < B.density (B.key y t) t:=by
 obtain ⟨x,hx,he⟩:=B.p.qC.mp h
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.t x,B.y x)=(t,y) from he)
 exact k23 (B.p.observed B.label hx) B.pos
lemma qfW {y:X} {t:K} (h:B.seen y t):0 < B.raw y t:=
 k23 (k69 (B.qci h) (sqrt_pos.mpr (B.prior.pos _ (B.vO h))))
  (B.ju h)
lemma qin {y:X} {t:K} (h:B.seen y t):0 < B.cost y t:=
 k23 (B.ju h) (B.qci h)
lemma qmv {y:X} {t:K} (h:B.seen y t) :
  √(B.prior.wt y)*((B.post y).wt t*B.raw y t)=B.density (B.key y t) t:=by
 have hp:=B.prior.pos _ (B.vO h)
 have hw:=B.ju h
 have he:(B.post y).wt t=B.weight y t/B.prior.wt y:=B.p.qeH (B.vO h) B.t t
 rw [he,raw]
 field_simp
 rw [Real.sq_sqrt hp.le]
lemma qkD {y:X} {t:K} (h:B.seen y t) :
  log (B.cost y t) - log (B.prior.wt y)/2 = -log (B.raw y t):=by
 have hp:=B.prior.pos _ (B.vO h)
 have hw:=B.ju h
 have hd:=B.qci h
 rw [cost,raw,log_div hw.ne' hd.ne',
  log_div (k69 hd (sqrt_pos.mpr hp)).ne' hw.ne',
  log_mul hd.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le]
 ring
end qK
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J:Type}
namespace qK
variable (B:qK Ω X K J)
lemma qkM (k:J) (t:K) :
  ∑ y∈B.p.after B.y B.label (k,t),B.weight y t=B.p.mass B.label (k,t):=by
 rw [←B.p.qdo B.y B.label (k,t)]
 refine Finset.sum_congr rfl fun y hy=> ?_
 obtain ⟨a,ha,he,rfl⟩:=B.p.qV.mp hy
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (B.bin a,B.t a)=(k,t) from he)
 unfold weight mass
 congr 1
 ext z
 simp only [jl,joint,label,Prod.mk.injEq,bin]
 constructor
 ·rintro ⟨hz,ht,hy⟩
  exact ⟨hz,hy,by rw [hy,ht],ht⟩
 exact fun ⟨hz,hy,_,ht⟩=>⟨hz,ht,hy⟩
set_option maxHeartbeats 1600000 in
lemma qim (t:K) (k:J) (E:Finset X)
  (hk : ∀ y∈E,B.key y t=k) :
  ∑ y∈E,B.cost y t≤ B.N:=by
 have hs : ∑ y∈E,B.weight y t≤ B.p.mass B.label (k,t):=by
  rw [←B.qkM]
  rw [←Finset.sum_filter_ne_zero E]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  ·intro y hym
   obtain ⟨hy,hn⟩:=Finset.mem_filter.mp hym
   have hne:(B.p.fiber (joint B.t B.y) (t,y)).Nonempty:=by
     by_contra! hempty
     exact hn (by simp [weight,mass,hempty])
   obtain ⟨z,hz⟩:=hne
   obtain ⟨hz,he⟩:=B.p.jl.mp hz
   obtain ⟨ht,hy'⟩:=Prod.mk.inj (show (B.t z,B.y z)=(t,y) from he)
   exact B.p.qV.mpr ⟨z,hz,Prod.ext (by
     change B.key (B.y z) (B.t z)=k
     rw [ht,hy',hk _ hy]) ht,hy'⟩
  exact fun _ _ _=>B.vS _ _
 have he (y) (hy:y∈E):B.cost y t=B.weight y t/B.density k t:=by
  rw [cost,hk _ hy]
 rw [Finset.sum_congr rfl he,←Finset.sum_div]
 rcases (B.vA k t).eq_or_lt with h|h
 ·rw [←h,div_zero]; exact B.pos.le
 rw [k19 h,density,k58 _ B.pos.ne']
 exact hs
lemma qnb (W:X→ K→ℝ) :
  B.p.ent B.y/2 +
   B.p.avg (fun z=>W (B.y z) (B.t z)+log (B.cost (B.y z) (B.t z))) =
   B.prior.avg (fun y=>(B.post y).avg (fun t=>W y t - log (B.raw y t))):=by
 unfold prior post
 rw [B.p.qdE B.t B.y (fun y t=>W y t - log (B.raw y t)),ent,←vz,←qP]
 apply B.p.ji
 intro z hz
 have he:=B.qkD (B.obs z hz)
 change _ - log (B.p.mass B.y (B.y z))/2=_ at he
 linarith only [he]
end qK
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J:Type}
namespace qK
variable (B:qK Ω X K J) (E:J→ Set (Row K))
def overlay (t:K) (x:Row K):=
 ∑ k∈B.p.after B.bin B.t t,(E k).indicator
  (fun _=>ENNReal.ofReal (B.density k t)) x
lemma qly (hm : ∀ j,MeasurableSet (E j)) (t:K) :
  Measurable (B.overlay E t):=
 Finset.measurable_sum _ fun j _=>measurable_const.indicator (hm j)
lemma qfx {H:ℝ} (hp:0 < H)
  (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=ENNReal.ofReal (B.N*H)) (t:K) :
  ∫⁻ x,B.overlay E t x=ENNReal.ofReal (B.p.mass B.t t*H):=by
 rw [←B.p.qdo B.bin B.t t,Finset.sum_mul,
  ENNReal.ofReal_sum_of_nonneg (fun _ _=>k67 (B.p.qS _ _) hp.le)]
 unfold overlay
 rw [lintegral_finsetSum _ (fun j _=>measurable_const.indicator (hm j))]
 apply Finset.sum_congr rfl
 intro k _
 rw [lintegral_indicator (hm k),setLIntegral_const,hv,
  ←ENNReal.ofReal_mul (B.vA _ _),density,←k55,
  k21 _ B.pos.ne']
 rfl
def envelope {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=ENNReal.ofReal (B.N*H)):jo K where
 slopes:=B.p.values B.t
 f:=B.overlay E
 meas:=B.qly E hm
 finite t:=by rw [B.qfx E hp hm hv]; exact ENNReal.ofReal_lt_top
lemma qji {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=ENNReal.ofReal (B.N*H)) :
  (B.envelope E hp hm hv).labelLaw univ=ENNReal.ofReal H:=by
 rw [jo.total]
 simp only [envelope,B.qfx E hp hm hv]
 rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>k67 (B.p.qS _ _) hp.le),
  ←Finset.sum_mul,B.p.vK,k76]
set_option maxHeartbeats 1600000 in
lemma qjh {H:ℝ} (hp:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=ENNReal.ofReal (B.N*H)) {C:Cells X K}
  (he : ∀ y t,B.seen y t → ∀ z∈C.box y,normal t z∈E (B.key y t))
  {y:X} (hy:y∈B.prior.space) {D:qk K}
  (hd:D.p=B.post y) (ha : ∀ t,D.a t≤ B.raw y t) :
  (B.envelope E hp hm hv).vx D (C.box y) (B.prior.wt y):=by
 constructor
 ·rw [hd]
  exact fun t ht=>B.qdg ((B.qar hy).mp ht)
 intro t ht z hz
 have h:=(B.qar hy).mp (hd ▸ ht)
 have hh:D.coef t≤(B.post y).wt t*B.raw y t:=by
  unfold qk.coef
  rw [hd]
  exact k61 (ha t) ((B.post y).pos t ((B.qar hy).mpr h)).le
 refine k40 (ENNReal.ofReal_le_ofReal (k61 hh
  (sqrt_nonneg _))) ?_
 rw [B.qmv h]
 have hf:=Finset.single_le_sum (f:=fun k=>(E k).indicator
  (fun _=>ENNReal.ofReal (B.density k t)) (normal t z))
  (fun _ _=>bot_le) (B.qnh h)
 rw [indicator_of_mem (he _ _ h z hz)] at hf
 exact hf
end qK
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J α γ:Type}
namespace qK
variable (B:qK Ω (α × γ) K J)
def left (x:Ω):=(B.y x).1
def right (x:Ω):=(B.y x).2
def vy (W:ℝ):=
 ∀ t∈B.p.values B.t, ∀ k:J, ∀ F:Finset (α × γ),
  (∀ y∈F,B.key y t=k) →
  (∀ a:α,((F.filter (fun y=>y.1=a)).card:ℝ)≤ W*B.N) ∧
  (∀ b:γ,((F.filter (fun y=>y.2=b)).card:ℝ)≤ W*B.N)
lemma qec {ι ρ:Type} (p:Law Ω) (X:Ω→ι) (F:Finset ρ) (v:ρ→ι)
  (h : ∀ y∈F,v y∈p.values X) {M:ℝ}
  (hc : ∀ i,((F.filter (fun y=>v y=i)).card:ℝ)≤ M) :
  ∑ y∈F,p.mass X (v y)≤ M:=by
 rw [←Finset.sum_fiberwise_of_maps_to h,←k68 M,←p.vK X,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i _
 have he : ∑ y∈F.filter (fun y=>v y=i),p.mass X (v y) =
   ∑ _y∈F.filter (fun y=>v y=i),p.mass X i:=by
  exact Finset.sum_congr rfl fun y hy=>by rw [(Finset.mem_filter.mp hy).2]
 rw [he,Finset.sum_const,nsmul_eq_mul]
 exact k62 (hc i) (p.qS _ _)
set_option maxHeartbeats 1600000 in
lemma qis {F:Finset (α × γ)} {k:J} {t:K} {W:ℝ}
  (hc:B.vy W) (ht:t∈B.p.values B.t)
  (hf : ∀ y∈F,B.seen y t∧B.key y t=k) :
  ∑ y∈F, √(B.p.jt B.left B.right y)≤ W*B.N:=by
 obtain ⟨ha,hb⟩:=hc t ht k F fun y hy=>(hf y hy).2
 have hm (y) (hy:y∈F):y∈B.p.values (joint B.left B.right):=B.vO (hf y hy).1
 have h₁:=qec B.p B.left F Prod.fst (fun y hy =>
  (Finset.mem_product.mp (B.p.vn _ _ (hm y hy))).1) ha
 have h₂:=qec B.p B.right F Prod.snd (fun y hy =>
  (Finset.mem_product.mp (B.p.vn _ _ (hm y hy))).2) hb
 calc
  _ ≤ ∑ y∈F,(B.p.mass B.left y.1+B.p.mass B.right y.2)/2:=by
   apply Finset.sum_le_sum
   intro y _
   rw [jt,Real.sqrt_mul (B.p.qS _ _)]
   linarith only [k90 (√(B.p.mass B.left y.1) - √(B.p.mass B.right y.2)),
     Real.sq_sqrt (B.p.qS B.left y.1),Real.sq_sqrt (B.p.qS B.right y.2)]
  _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib]; linarith
set_option maxHeartbeats 1600000 in
lemma qip {W:ℝ} (hc:B.vy W) :
  ∑ z∈B.p.values (joint B.t B.y),B.density (B.key z.2 z.1) z.1 *
   √(B.p.jt B.left B.right z.2)≤ W:=by
 let f:=fun z:K × (α × γ)=>(B.key z.2 z.1,z.1)
 let S:=B.p.values (joint B.t B.y)
 have hf : ∀ z∈S,f z∈B.p.values B.label:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=B.p.qC.mp hz
  exact B.p.qF B.label hx
 rw [←Finset.sum_fiberwise_of_maps_to hf,←k76 W,←B.p.vK B.label,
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
 have ht:=(Finset.mem_product.mp (B.p.vn _ _ hk)).2
 have ha:=B.qis hc ht hm
 unfold F at ha
 rw [Finset.sum_image hi] at ha
 have hb:=k61 ha (B.vA k t)
 rw [Finset.mul_sum,k56 W,←k55,density,k21 _ B.pos.ne'] at hb
 refine k40 ?_ hb
 exact k34 (Finset.sum_congr rfl fun z hz=>by
  rw [(he _ hz).2,(he _ hz).1,density])
end qK
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type}
open scoped ComplexConjugate
open Real
open Law
variable {Ω J α γ:Type}
lemma qhT {a L r:ℝ} (ha:0 < a) (hL:0 < L) (hr:0 < r) :
  log a - log (min L a)≤ a*√r/L+Law.slack r/2:=by
 rcases k39 a L with h|h
 ·rw [min_eq_right h,k98]
  have:=Law.qaQ hr
  positivity
 rw [min_eq_left h]
 have hs:=sqrt_pos.mpr hr
 have he:=log_le_sub_one_of_pos (k23 (k69 ha hs) hL)
 rw [log_div (k69 ha hs).ne' hL.ne',log_mul ha.ne' hs.ne',log_sqrt hr.le] at he
 unfold Law.slack
 linarith
namespace qK
variable (B:qK Ω (α × γ) K J)
def ratio (y:α × γ):=B.p.vm B.left B.right y
def info:=B.p.info B.left B.right
lemma qkb:0≤ B.info:=B.p.qkc _ _
lemma qms {y:α × γ} (hy:y∈B.prior.space):0 < B.ratio y:=
 B.p.qfU _ _ hy
lemma qjZ :
  B.p.avg (fun x=>Law.slack (B.ratio (B.y x)))≤ B.info:=by
 rw [←qaY B.p B.y (fun y=>Law.slack (B.ratio y))]
 exact B.p.qfV B.left B.right
lemma qgY {y:α × γ} (hy:y∈B.prior.space) :
  √(B.prior.wt y)*√(B.ratio y) = √(B.p.jt B.left B.right y):=by
 rw [←sqrt_mul (B.prior.pos _ hy).le]
 exact congrArg Real.sqrt (B.p.qcd B.left B.right hy)
lemma qio {W:ℝ} (hc:B.vy W) :
  B.p.avg (fun x=>B.raw (B.y x) (B.t x) * √(B.ratio (B.y x)))≤ W:=by
 refine k40 (B.p.qaX (joint B.t B.y)
  (fun z=>B.raw z.2 z.1 * √(B.ratio z.2))).le ?_
 apply k40 _ (B.qip hc)
 apply k34
 apply Finset.sum_congr rfl
 rintro ⟨t,y⟩ h
 change B.weight y t*(B.raw y t * √(B.ratio y))=_
 rw [raw,←k55,k58 _ (B.ju h).ne',k55,B.qgY (B.vO h)]
lemma qhR {W L:ℝ} (hc:B.vy W) (hL:0 < L) :
  B.prior.avg (fun y=>(B.post y).avg (fun t=>log (B.raw y t) - log (min L (B.raw y t))))
   ≤ W/L+B.info/2:=by
 unfold prior post
 rw [B.p.qdE B.t B.y (fun y t=>log (B.raw y t) - log (min L (B.raw y t)))]
 refine k40 (B.p.jD fun x hx=>qhT (B.qfW (B.obs x hx)) hL
  (B.qms (B.vO (B.obs x hx)))) ?_
 rw [qP,vz,vz]
 exact k1 (k18 (B.qio hc) hL.le)
  (k18 B.qjZ (by norm_num))
lemma qmZ {W L:ℝ} (hc:B.vy W) (hL:0 < L) (F:α × γ→ K→ℝ) :
  B.prior.avg (fun y=>(B.post y).avg (fun t=>F y t - log (min L (B.raw y t)))) ≤
   B.p.ent B.y/2+B.p.avg (fun x=>F (B.y x) (B.t x)+log (B.cost (B.y x) (B.t x))) +
   (W/L+B.info/2):=by
 rw [B.qnb]
 refine k40 ?_ (k3 (B.qhR hc hL) _)
 rw [←qP]
 apply B.prior.jD
 intro y _
 rw [←qP]
 exact (B.post y).jD fun t _=>by linarith
end qK
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
open Law
variable {Ω X J α γ:Type}
namespace qK
variable (B:qK Ω X K J) {c L W H δ:ℝ} {A:Menu K}
def jv (L:ℝ):=∀ x∈B.p.space, ‖B.t x‖ ≤ L
set_option maxHeartbeats 1600000 in
lemma prepare (hA:Menu K) (hL:100≤ L) (hB:B.jv L) :
  ∃ (D:X→ qk K) (T:X→ qw K),
   (∀ y,((D y).test (T y)).Valid hA L) ∧
   ∀ y∈B.prior.space,(D y).p=B.post y ∧
     (D y).a=(fun t=>min L (B.raw y t))∧(D y).Fit hA L (T y):=by
 have hx (y) (hy:y∈B.prior.space):=
  qk.qjC hA (B.post y) (fun t=>min L (B.raw y t)) hL
   (fun _ ht=>lt_min (by linarith) (B.qfW ((B.qar hy).mp ht)))
   (fun _ _=>min_le_left _ _) (fun t ht=>by
     obtain ⟨x,hx,rfl⟩:=B.p.qC.mp (B.qdg ((B.qar hy).mp ht))
     exact hB x hx)
 obtain ⟨z,hz⟩:=B.prior.nonempty
 let v:X→ X:=fun y=>if y∈B.prior.space then y else z
 have hv (y):v y∈B.prior.space:=by unfold v; split <;> assumption
 choose D T h using fun y=>hx (v y) (hv y)
 refine ⟨D,T,fun y=>(h y).2.2.valid,?_⟩
 intro y hy
 simpa only [v,if_pos hy] using h y
variable (F:qK Ω (α × γ) K J)
set_option maxHeartbeats 1600000 in
lemma qiI (h:jn A L δ c) (hL:100≤ L) (hB:F.jv L)
  (hn:F.vy W) {C:Cells (α × γ) K} {U V:Mat K→ₗ[ℝ] Row K}
  (he:C.qaU U V)
  {E:J→ Set (Row K)} (hH:0 < H) (hm : ∀ j,MeasurableSet (E j))
  (hv : ∀ j,volume (E j)=ENNReal.ofReal (F.N*H))
  (hf : ∀ y t,F.seen y t → ∀ z∈C.box y,normal t z∈E (F.key y t))
  (hd:H^2≤1+δ) (hδ:0≤δ) :
  ∃ G:α × γ→ ql K,(∀ y,(G y).Valid A L) ∧
   c≤ F.p.ent F.y/2 +
     F.p.avg (fun x=>(G (F.y x)).score (F.t x)+log (F.cost (F.y x) (F.t x))) +
     W/L+F.info:=by
 obtain ⟨D,T,hg,hf'⟩:=F.prepare A hL hB
 let G:=fun y=>(D y).test (T y)
 refine ⟨G,hg,?_⟩
 have hr (y) (hy:y∈F.prior.space) :
   (F.envelope E hH hm hv).vx (D y) (C.box y) (F.prior.wt y):=by
  obtain ⟨ha,hb,_⟩:=hf' y hy
  exact F.qjh E hH hm hv hf hy ha (fun t=>by rw [hb]; exact min_le_right _ _)
 have hs:=h.cells (T:=T) (fun y hy=>(hf' y hy).2.2) hr
  (F.qji E hH hm hv) hH hd hδ he.left he.right F.qkb
  (he.control F.p F.left F.right)
 have hh:=F.qmZ hn (by linarith:0 < L) (fun y=>(G y).score)
 have hx:F.prior.avg (fun y=>(D y).p.avg (fun t =>
   ((D y).test (T y)).score t - log ((D y).a t))) =
   F.prior.avg (fun y=>(F.post y).avg (fun t =>
     (G y).score t - log (min L (F.raw y t)))):=by
  apply F.prior.ji
  intro y hy
  rw [(hf' y hy).1,(hf' y hy).2.1]
 rw [hx] at hs
 linarith only [hs,hh]
end qK
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace ql
variable (A:ql K)
def q (t:K):=zD A.b A.r t
def dir (t:K):=unitDir (angle A.b A.r t)
lemma q_pos (t:K):0 < A.q t:=vE _ A.scale _
def qN (z:Mat K):Mat K:=
 (√A.r • z.1,(√A.r)⁻¹ • normal A.b z)
lemma qbM:MeasurePreserving A.qN volume volume:=by
 let a:=(↑(√A.r):K)
 have hn:a≠0:=RCLike.ofReal_ne_zero.mpr (sqrt_pos.mpr A.scale).ne'
 have he:A.qN=block (E:=Row K) a 0 (-(a⁻¹*A.b)) a⁻¹:=by
  ext1 z
  simp only [qN,qW,block,a,zero_smul,zero_add,neg_smul,
   ←RCLike.ofReal_inv,mul_smul,←RCLike.algebraMap_eq_ofReal,algebraMap_smul,
   k84,k94,smul_neg,k0]
 rw [he]
 apply qcc (n:=2*dim K) qdf
 rw [zero_mul,k99,k59 hn,norm_one]
lemma qoh (t:K) (z:Mat K) :
  js (A.dir t) (A.qN z)=(√(A.q t))⁻¹ • normal t z:=by
 let s:=angle A.b A.r t
 have hr:=A.scale
 have hp:=sqrt_pos.mpr hr
 have he:normal s (A.qN z)=(√A.r)⁻¹ • normal t z:=by
  have hx:A.r • s=t - A.b:=k87 hr.ne' _
  simp only [qW,qN]
  rw [←smul_right_inj (show √A.r≠0 from hp.ne'),k87 hp.ne',
   k89,k87 hp.ne',k85 s,k88,
   ←sq,k92 hr.le,←smul_assoc,hx,sub_smul]
  abel
 have hz:A.q t=A.r*(1+‖s‖^2):=qcu A.b hr t
 have hn:js (unitDir s) (A.qN z) =
   (√(1+‖s‖^2))⁻¹ • normal s (A.qN z):=by
  simp only [js,unitDir,Prod.smul_fst,Prod.smul_snd,smul_assoc,k77,
   qW,k89]
 rw [dir,hn,he,hz,sqrt_mul hr.le,mul_inv,k88,k56]
def profile (t:K) (x:Row K):=qJ ((√(A.q t))⁻¹ • x)
lemma qfP (t:K) (x:Row K):0 < A.profile t x:=jJ _
lemma qoM (t:K):Continuous (A.profile t):=
 by unfold profile; have := qoN (K:=K); fun_prop
lemma qma (t:K) (x:Row K) :
  A.profile t x=(A.q t/(A.q t+zA x))^dim K:=by
 have hp:=A.q_pos t
 have hs:=rowSq_nn x
 rw [profile,qJ,Real.rpow_neg (k5 zero_le_one (rowSq_nn _)),beta,
  Real.rpow_natCast,qaP,inv_pow,Real.sq_sqrt hp.le,←inv_pow]
 congr 1
 field_simp
lemma qmc (t:K) (z:Mat K) (S:ℝ) :
  A.profile t (S⁻¹ • normal t z) =
   zB (A.dir t) (A.qN (S⁻¹ • z)):=by
 rw [zB,qoh,profile]
 congr 2
 simp only [qW,Prod.smul_snd,Prod.smul_fst,k89,k85 t S⁻¹]
end ql
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
lemma qde (K:Type) [RCLike K] :
  Module.finrank ℝ (Row K)=2*dim K:=by
 rw [Module.finrank_prod,two_mul]
lemma qkQ (K:Type) [RCLike K] :
  Module.finrank ℝ (Mat K)=4*dim K:=by
 rw [Module.finrank_prod,qde]
 omega
namespace ql
variable (A:ql K) {S:ℝ}
def vp (t:K):=√(A.q t^dim K*vL K)
lemma qaf (t:K):0 < A.vp t:=
 sqrt_pos.mpr (k69 (k83 (A.q_pos _) _) (qbz _))
def wave (S:ℝ) (t:K) (x:Row K):=
 A.profile t (S⁻¹ • x)/(S^dim K*A.vp t)
lemma qoO (S:ℝ) (t:K):Continuous (A.wave S t):=by
 unfold wave
 have := A.qoM t
 fun_prop
lemma qaS (hs:0 < S) (t:K) (x:Row K):0 < A.wave S t x:=
 k23 (A.qfP _ _) (k69 (k83 hs _) (A.qaf _))
lemma qmb (t:K) :
  Integrable (fun x=>A.profile t x^2) volume:=
 (qeW K).1.comp_smul (inv_ne_zero (sqrt_pos.mpr (A.q_pos t)).ne')
lemma qmd (t:K) : ∫ x,A.profile t x^2=A.vp t^2:=by
 have hp:=A.q_pos t
 unfold profile vp
 rw [Measure.integral_comp_smul_of_nonneg volume (fun x:Row K=>qJ x^2) _
  (hR:=(inv_pos.mpr (sqrt_pos.mpr hp)).le),qde,k86,inv_pow,inv_inv,k80,
  k92 hp.le,(qeW K).2,k92 (k67 (k82 hp.le _) (qbz _).le)]
lemma qov (hs:0 < S) (t:K) :
  Integrable (fun x=>A.wave S t x^2) volume:=by
 simp only [wave,div_pow]
 exact ((A.qmb t).comp_smul (inv_ne_zero hs.ne')).div_const _
lemma qoy (hs:0 < S) (t:K) : ∫ x,A.wave S t x^2=1:=by
 have hp:=A.qaf t
 simp only [wave,div_pow]
 rw [integral_div,Measure.integral_comp_smul_of_nonneg volume (fun x=>A.profile t x^2)
  S⁻¹ (hR:=(inv_pos.mpr hs).le),qde,k86,inv_pow,inv_inv,
  A.qmd,k56 2 (dim K),k80,k70,k24 (by positivity)]
lemma qox (hs:0 < S) (t:K) :
  ∫⁻ x,ENNReal.ofReal (A.wave S t x^2)=1:=by
 rw [←ofReal_integral_eq_lintegral_ofReal (A.qov hs t)
  (Eventually.of_forall fun _=>k90 _),A.qoy hs,ENNReal.ofReal_one]
def qB (S:ℝ) (z:Mat K):=
 A.T.v (A.qN (S⁻¹ • z))/(S^dim K * √(√A.T.mass))
lemma qaW (hs:0 < S) (z:Mat K):0≤ A.qB S z:=
 k22 (A.T.nn _) (by positivity)
lemma qgz {f:Mat K→ℝ} (hf:Continuous f) (hs:0 < S) :
  ∫ z:Mat K,f (A.qN (S⁻¹ • z))=(S^dim K)^4 * ∫ z,f z:=by
 rw [Measure.integral_comp_smul_of_nonneg volume (fun z=>f (A.qN z)) _
  (hR:=(inv_pos.mpr hs).le),qkQ,inv_pow,inv_inv,k56 4,k80,k86,
  ←integral_map A.qbM.measurable.aemeasurable hf.aestronglyMeasurable,
  A.qbM.map_eq]
lemma qhe (hs:0 < S) : ∫ z,A.qB S z^4=1:=by
 have hm:=A.T.qI
 simp only [qB,div_pow]
 rw [integral_div,A.qgz (f:=fun x=>A.T.v x^4) (A.T.cont.pow 4) hs,k70]
 change ((S^dim K)^4*A.T.mass)/_=_
 rw [show (√(√A.T.mass))^4=A.T.mass by
  rw [show (4:ℕ)=2*2 by decide,k80,k92 (sqrt_nonneg _),k92 hm.le]]
 exact k24 (by positivity)
end ql
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace ql
variable (A:ql K) {S:ℝ}
def strength (t:K):=A.T.signal (A.dir t) /
 ((√(√A.T.mass))^3*A.vp t)
def weighted (S:ℝ) (t:K) (z:Mat K):=
 A.qB S z^3*A.wave S t (normal t z)
lemma qdj (t:K):0 < A.strength t:=
 k23 (A.T.qbH _) (k69
  (k83 (sqrt_pos.mpr (sqrt_pos.mpr A.T.qI)) _) (A.qaf _))
lemma qaV (hs:0 < S) {n:ℕ} (hn:n≠0) :
  Integrable (fun z=>A.qB S z^n) volume:=by
 simp only [qB,div_pow]
 exact ((A.qbM.integrable_comp_of_integrable
  (A.T.vJ hn)).comp_smul (inv_ne_zero hs.ne')).div_const _
lemma qgP (S:ℝ) (t:K) (z:Mat K) :
  A.weighted S t z =
   (A.T.v (A.qN (S⁻¹ • z))^3 *
     zB (A.dir t) (A.qN (S⁻¹ • z))) /
     ((S^dim K)^4*((√(√A.T.mass))^3*A.vp t)):=by
 rw [weighted,qB,wave,qmc,div_pow,div_mul_div_comm,k70]
 congr 1
 ring
lemma qgQ (hs:0 < S) (t:K) :
  Integrable (A.weighted S t) volume:=by
 simp only [funext (A.qgP S t)]
 exact ((A.qbM.integrable_comp_of_integrable
  (vg (A.T.vJ (n:=3) (by decide)) (A.dir t))).comp_smul
   (inv_ne_zero hs.ne')).div_const _
lemma qoC (hs:0 < S) (t:K) :
  ∫ z,A.weighted S t z=A.strength t:=by
 have hc:Continuous (fun z=>A.T.v z^3*zB (A.dir t) z):=
  (A.T.cont.pow 3).mul (qbp _)
 simp only [A.qgP]
 rw [integral_div,A.qgz hc hs,mul_div_mul_left _ _ (by positivity)]
 rfl
lemma qnc (t:K):A.score t=2*log (A.strength t):=by
 have hp:=A.T.qI
 have hq:=k83 (A.q_pos t) (dim K)
 have ho:=qbz K
 have hb:0 < beta K+1:=by linarith [qZ K]
 have he:log (ja K)=log (beta K+1)+2*log (vL K):=by
  rw [qkp,log_mul hb.ne' (k91 ho).ne',log_pow]
  norm_num
 rw [score,strength,log_div (A.T.qbH _).ne'
  (k69 (by positivity) (A.qaf t)).ne',
  log_mul (by positivity) (A.qaf t).ne',log_pow _ 3,log_sqrt (sqrt_nonneg _),
  log_sqrt hp.le,vp,log_sqrt (k69 hq ho).le,log_mul hq.ne' ho.ne']
 unfold qw.value qw.gain dir q
 rw [he]
 push_cast
 ring
lemma qjs (t:K):exp (A.score t)=A.strength t^2:=by
 rw [qnc,←show ((2:ℕ):ℝ)=2 by norm_num,exp_nat_mul,exp_log (A.qdj _)]
end ql
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
private theorem norm_shift {U:Type} [NormedAddCommGroup U] {a b:U}
  {η d:ℝ} (hη:0 < η) (hd : ‖a-b‖ ≤ d) :
  ‖a‖^2≤(1+η)*‖b‖^2+(1+η⁻¹)*d^2:=by
 have hp:=(norm_nonneg _).trans hd
 have hm:2*‖b‖*d≤η*‖b‖^2+η⁻¹*d^2:=by
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [k54,←k55 η η⁻¹,k59 hη.ne']
  linarith only [k90 (η*‖b‖-d)]
 have hb:=(norm_le_insert b a).trans (k3
  ((norm_sub_rev b a).le.trans hd) ‖b‖)
 linarith only [k78 (norm_nonneg _) hb 2,hm]
lemma qmW {x y:Row K} {η d:ℝ} (hη:0 < η) (hd : ‖x-y‖ ≤ d) :
  zA x≤(1+η)*zA y+2*(1+η⁻¹)*d^2:=by
 rw [Prod.norm_def] at hd
 unfold zA
 linarith only [norm_shift (a:=x.1) (b:=y.1) hη (le_of_max_le_left hd),
  norm_shift (a:=x.2) (b:=y.2) hη (le_of_max_le_right hd)]
namespace ql
variable {A:ql K} {B:Menu K} {k:ℝ}
lemma Valid.qdG (h:A.Valid B (exp k)) : ‖A.b‖ ≤ exp (15*k):=by
 simpa only [←exp_nat_mul,Nat.cast_ofNat] using h.1
lemma Valid.qmj (h:A.Valid B (exp k)):A.r≤ exp (15*k):=by
 simpa only [←exp_nat_mul,Nat.cast_ofNat] using h.2.1
lemma Valid.qdb (h:A.Valid B (exp k)):A.r⁻¹≤ exp (15*k):=by
 simpa only [←exp_nat_mul,Nat.cast_ofNat] using h.2.2.1
lemma Valid.qmi (h:A.Valid B (exp k)) (t:K) :
  exp (-(15*k))≤ A.q t:=by
 rw [exp_neg]
 exact (inv_le_of_inv_le₀ A.scale h.qdb).trans (qct _ A.scale _)
set_option maxHeartbeats 1600000 in
lemma Valid.qmh (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
  A.q t≤ A.q u+exp (-50*k):=by
 have hb:=h.qdG
 have hr:=h.qdb
 have h₁:=(norm_sub_le t A.b).trans (k1 ht hb)
 have h₂:=(norm_sub_le u A.b).trans (k1 hu hb)
 have hd : ‖t-A.b‖ - ‖u-A.b‖ ≤ exp (-100*k):=by
  refine (norm_sub_norm_le _ _).trans ?_
  rwa [sub_sub_sub_cancel_right]
 apply sub_le_iff_le_add'.mp
 rw [q,q,zD,zD,add_sub_add_left_eq_sub,←k71,sq_sub_sq]
 apply k40 (k61
  (k61 hd (k5 (norm_nonneg _) (norm_nonneg _)))
  (inv_pos.mpr A.scale).le)
 refine (k60 hr (k62 (k1 h₁ h₂)
  (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right (show k≤15*k by linarith),max_self]
 linarith
end ql
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
namespace ql
variable {A:ql K} {B:Menu K} {k S:ℝ}
set_option maxHeartbeats 1600000 in
lemma Valid.qgy (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
  {x y:Row K} (hd : ‖x-y‖ ≤ exp (-100*k)) :
  A.q t+zA x≤ exp (exp (-k))*(A.q u+zA y):=by
 have hh:exp (-50*k)+2*(1+(exp (-k))⁻¹)*exp (-100*k)^2 ≤
   exp (-k)*A.q u:=by
  refine k40 ?_ (k61 (h.qmi _) (exp_pos _).le)
  rw [←exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [neg_neg,max_eq_right (show 0≤ k by linarith)]
  rw [max_eq_left (by linarith)]
  linarith
 have hy:=k62 (k6 (exp (-k)))
  (k5 (A.q_pos u).le (rowSq_nn y))
 linarith only [hh,hy,h.qmh hk ht hu he,qmW (exp_pos (-k)) hd]
lemma Valid.q_log (h:A.Valid B (exp k)) (hk:1000≤ k)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
  log (A.q t)≤ exp (-k)+log (A.q u):=by
 have hh:=h.qgy hk ht hu he (x:=0) (y:=0) (by simpa using (exp_pos (-100*k)).le)
 have hz:zA (0:Row K)=0:=by simp [zA]
 rw [hz,k9,k9] at hh
 have hl:=log_le_log (A.q_pos _) hh
 rwa [log_mul (exp_pos _).ne' (A.q_pos _).ne',log_exp] at hl
lemma qgN (A:ql K) (hS:0 < S) (t:K) (x:Row K) :
  log (A.wave S t x)=beta K/2*log (A.q t) -
   beta K*log (A.q t+zA (S⁻¹ • x)) - beta K*log S - log (vL K)/2:=by
 have hp:=A.q_pos t
 have hn:=A.qaf t
 have hr:=rowSq_nn (S⁻¹ • x)
 have ho:=qbz K
 rw [wave,log_div (A.qfP _ _).ne' (k69 (k83 hS _) hn).ne',
  qma,log_pow,log_div hp.ne' (by positivity),
  log_mul (k83 hS _).ne' hn.ne',log_pow,vp,log_sqrt (by positivity),
  log_mul (k83 hp _).ne' ho.ne',log_pow,beta]
 ring
set_option maxHeartbeats 1600000 in
lemma Valid.qow (h:A.Valid B (exp k)) (hk:1000≤ k) (hS:0 < S)
  {t u:K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
  {x y:Row K} (hd : ‖x-y‖ ≤ S*exp (-100*k)) :
  A.wave S t x≤ exp (3*exp (-k))*A.wave S u y:=by
 have hh : ‖S⁻¹ • y - S⁻¹ • x‖ ≤ exp (-100*k):=by
  rw [←k89,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS),norm_sub_rev,
   inv_mul_le_iff₀ hS]
  exact hd
 have ha:=h.qgy hk hu ht (by rwa [norm_sub_rev]) hh
 have hb:=h.q_log hk ht hu he
 have hl:=log_le_log (k7 (A.q_pos _) (rowSq_nn _)) ha
 rw [log_mul (exp_pos _).ne' (k7 (A.q_pos _) (rowSq_nn _)).ne',
  log_exp] at hl
 rw [←log_le_log_iff (A.qaS hS t x) (k69 (exp_pos _) (A.qaS hS u y)),
  log_mul (exp_pos _).ne' (A.qaS hS _ _).ne',log_exp,
  A.qgN hS,A.qgN hS]
 rcases qdJ K with he'|he' <;> rw [he'] <;> linarith only [hb,hl,exp_pos (-k)]
end ql
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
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
@[simp] theorem qgK (a b:Index ι):value (a-b)=value a - value b:=by
 ext i; simp [value]
omit [Fintype ι] in
@[simp] theorem qot (a b:Index ι):value (a+b)=value a+value b:=by
 ext i; simp [value]
@[simp] theorem qaL (a b:Tile ι):point (a-b)=point a - point b:=by
 simp only [point,Prod.fst_sub,Prod.snd_sub,qgK,Prod.mk_sub_mk]
@[simp] theorem qfH (a b:Tile ι):point (a+b)=point a+point b:=by
 simp only [point,Prod.fst_add,Prod.snd_add,qot,Prod.mk_add_mk]
def voxel (a:Index ι):Set (Coord ι):=
 Set.univ.pi (fun i=>Set.Ico (value a i) (value a i+1))
lemma qai (a:Index ι):MeasurableSet (voxel a):=
 MeasurableSet.univ_pi (fun _=>measurableSet_Ico)
lemma qdu (a:Index ι):volume (voxel a)=1:=by
 simp [voxel,Real.volume_pi_Ico]
lemma qgM {x:Coord ι} {a:Index ι} (h:x∈voxel a) :
  ‖x-value a‖ ≤ 1:=by
 apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
 intro i
 have hi:=Set.mem_univ_pi.mp h i
 rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
 exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
def cellId (x:Coord ι):Index ι:=fun i=> ⌊x i⌋
omit [Fintype ι] in
lemma qdt (x:Coord ι):x∈voxel (cellId x):=
 Set.mem_univ_pi.mpr fun _=>⟨Int.floor_le _,Int.lt_floor_add_one _⟩
omit [Fintype ι] in
lemma qaA {x:Coord ι} {a:Index ι} (h:x∈voxel a) :
  cellId x=a:=
 funext fun i=>Int.floor_eq_iff.mpr (Set.mem_univ_pi.mp h i)
def vu (ι:Type) [Fintype ι] (m:ℕ):Finset (Index ι):=
 Finset.Icc (fun _=> -(m:ℤ)) (fun _=>(m:ℤ))
def zE (ι:Type) [Fintype ι] (m:ℕ):Finset (Tile ι):=
 vu ι m ×ˢ vu ι m
lemma qcD {a:Index ι} {m:ℕ} :
  a∈vu ι m ↔ ‖value a‖ ≤ m:=by
 rw [vu,Finset.mem_Icc,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
 simp only [Pi.le_def,Real.norm_eq_abs,abs_le,value,forall_and]
 norm_cast
lemma va {x:Tile ι} {m:ℕ} :
  x∈zE ι m ↔ ‖point x‖ ≤ m:=by
 rw [zE,Finset.mem_product,qcD,qcD,point,Prod.norm_def,max_le_iff]
lemma qgm (ι:Type) [Fintype ι] (m:ℕ) :
  ((vu ι m).card:ℝ)=(2*(m:ℝ)+1)^Fintype.card ι:=by
 have he:((m:ℤ)+1+(m:ℤ)).toNat=2*m+1:=by omega
 simp [vu,Pi.card_Icc,Int.card_Icc,he]
lemma qdm (ι:Type) [Fintype ι] (m:ℕ) :
  ((zE ι m).card:ℝ)=((2*(m:ℝ)+1)^Fintype.card ι)^2:=by
 rw [zE,Finset.card_product,Nat.cast_mul,qgm,sq]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
structure qi (K ι:Type) [RCLike K] [Fintype ι] where
 axes:Coord ι ≃ₗ[ℝ] Row K
 frame:Block ι ≃ₗ[ℝ] Mat K
 avol:MeasurePreserving axes
 fvol:MeasurePreserving frame
 aup : ∀ x, ‖axes x‖ ≤ 100*‖x‖
 alo : ∀ x, ‖axes.symm x‖ ≤ 100*‖x‖
 fup : ∀ x, ‖frame x‖ ≤ 100*‖x‖
 flo : ∀ x, ‖frame.symm x‖ ≤ 100*‖x‖
 size:Fintype.card ι≤4
namespace qi
variable (L:qi K ι)
lemma avol':MeasurePreserving L.axes.symm:=
 MeasurePreserving.symm L.axes.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.avol
lemma fvol':MeasurePreserving L.frame.symm:=
 MeasurePreserving.symm L.frame.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.fvol
def cells:Cells (Tile ι) K where
 box y:=L.frame.symm ⁻¹' (voxel y.1 ×ˢ voxel y.2)
 meas y:=((qai _).prod (qai _)).preimage L.fvol'.measurable
 unit y:=by
  rw [L.fvol'.measure_preimage ((qai _).prod (qai _)).nullMeasurableSet,
   Measure.volume_eq_prod,Measure.prod_prod,qdu,qdu,k76]
 disjoint:=by
  intro y z hyz
  apply Set.disjoint_left.mpr
  intro p hp hp'
  exact hyz (Prod.ext ((qaA hp.1).symm.trans (qaA hp'.1))
   ((qaA hp.2).symm.trans (qaA hp'.2)))
def atPoint (z:Mat K):Tile ι:=(cellId (L.frame.symm z).1,cellId (L.frame.symm z).2)
lemma covers (z:Mat K):z∈L.cells.box (L.atPoint z):=
 ⟨qdt _,qdt _⟩
def center (y:Tile ι):Mat K:=L.frame (point y)
@[simp] theorem qhM (x y:Tile ι):L.center (x+y)=L.center x+L.center y:=by
 rw [center,qfH,map_add]; rfl
@[simp] theorem qdU (x y:Tile ι):L.center (x-y)=L.center x - L.center y:=by
 rw [center,qaL,map_sub]; rfl
@[simp] theorem qjJ (y:Tile ι):L.frame.symm (L.center y)=point y:=
 L.frame.symm_apply_apply _
lemma qdP {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y) :
  ‖L.frame.symm z - point y‖ ≤ 1:=by
 rw [Prod.norm_def,max_le_iff]
 exact ⟨qgM hz.1,qgM hz.2⟩
lemma qcI {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y) :
  ‖z - L.center y‖ ≤ 100:=by
 have h:=(L.fup _).trans (k61 (L.qdP hz) (by norm_num))
 rwa [map_sub,L.frame.apply_symm_apply,k68] at h
def left:Mat K→ₗ[ℝ] Row K:=
 L.axes.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp L.frame.symm.toLinearMap)
def right:Mat K→ₗ[ℝ] Row K:=
 L.axes.toLinearMap.comp ((LinearMap.snd ℝ _ _).comp L.frame.symm.toLinearMap)
set_option maxHeartbeats 1600000 in
lemma qiV:L.cells.qaU L.left L.right:=by
 let M:Index ι→ Measure (Row K):=fun i=>(volume.restrict (voxel i)).map L.axes
 have hm (i:Index ι):IsProbabilityMeasure (M i):=by
  constructor
  rw [show M i=_ from rfl,Measure.map_apply L.avol.measurable MeasurableSet.univ,
   preimage_univ,Measure.restrict_apply_univ,qdu]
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
  (L.fvol'.restrict_preimage ((qai _).prod (qai _))).map_eq
 change _=((volume.restrict _).map L.axes).prod ((volume.restrict _).map L.axes)
 rw [Measure.map_prod_map _ _ L.avol.measurable L.avol.measurable,
  Measure.prod_restrict,←Measure.volume_eq_prod,←h,
  Measure.map_map (L.avol.measurable.prodMap L.avol.measurable) L.fvol'.measurable]
 rfl
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
lemma qbx (t:K) (z:Mat K) : ‖normal t z‖ ≤ (1+‖t‖)*‖z‖:=by
 change ‖z.2 - t • z.1‖ ≤ _
 rw [add_mul,k76]
 exact (norm_sub_le _ _).trans <| k1 (norm_snd_le _)
  ((norm_smul_le _ _).trans (k61 (norm_fst_le _) (norm_nonneg _)))
namespace qi
variable (L:qi K ι)
def cube (r:ℝ):=L.frame.symm ⁻¹' Metric.closedBall 0 r
lemma qkU {z:Mat K} {r:ℝ} : z∈L.cube r ↔ ‖L.frame.symm z‖ ≤ r:=by
 rw [cube,mem_preimage,Metric.mem_closedBall,dist_zero_right]
lemma qix {r:ℝ} (hr:0≤ r) :
  volume (L.cube r)=ENNReal.ofReal (((2*r)^Fintype.card ι)^2):=by
 rw [cube,L.fvol'.measure_preimage measurableSet_closedBall.nullMeasurableSet,
  show (0:Block ι)=(0,0) from rfl,←closedBall_prod_same,Measure.volume_eq_prod,
  Measure.prod_prod,Real.volume_pi_closedBall _ hr,
  ENNReal.ofReal_pow (by positivity:0≤(2*r)^Fintype.card ι),sq]
def bin (T d:ℝ) (j:Index ι):Set (Row K):=
 L.axes.symm ⁻¹' univ.pi (fun i=>Ico (T*value j i - d) (T*(value j i+1)+d))
lemma qdM (T d:ℝ) (j:Index ι):MeasurableSet (L.bin T d j):=
 (MeasurableSet.univ_pi fun _=>measurableSet_Ico).preimage L.avol'.measurable
lemma qdN {T d:ℝ} (hT:0 < T) (hd:0≤ d) (j:Index ι) :
  volume (L.bin T d j)=ENNReal.ofReal ((T+2*d)^Fintype.card ι):=by
 rw [bin,L.avol'.measure_preimage
  (MeasurableSet.univ_pi fun _=>measurableSet_Ico).nullMeasurableSet,
  Real.volume_pi_Ico,ENNReal.ofReal_pow (by positivity:0≤ T+2*d)]
 simp_rw [show ∀ x:ℝ,T*(x+1)+d-(T*x-d)=T+2*d by intro x; ring]
 simp
def number (T:ℝ) (x:Row K):Index ι:=cellId (T⁻¹ • L.axes.symm x)
lemma qae {x:Row K} {T:ℝ} {j:Index ι} (hT:0 < T) :
  x∈L.bin T 0 j ↔ L.number T x=j:=by
 have he:x∈L.bin T 0 j ↔ T⁻¹ • L.axes.symm x∈voxel j:=by
  rw [bin,mem_preimage,voxel,Set.mem_univ_pi,Set.mem_univ_pi]
  simp only [mem_Ico,k99,k9,Pi.smul_apply,k86,le_inv_mul_iff₀ hT,
   inv_mul_lt_iff₀ hT]
 rw [he]
 exact ⟨qaA,fun h=>h ▸ qdt _⟩
lemma vN {x y:Row K} {T:ℝ} (hT:0 < T)
  (h:L.number T x=L.number T y) : ‖x-y‖ ≤ 100*T:=by
 have hx:=(L.qae hT).mpr h
 have hy:=(L.qae hT (x:=y)).mpr rfl
 have hb : ‖L.axes.symm (x-y)‖ ≤ T:=by
  rw [map_sub]
  apply (pi_norm_le_iff_of_nonneg hT.le).mpr
  intro i
  have hi:=Set.mem_univ_pi.mp hx i
  have hj:=Set.mem_univ_pi.mp hy i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
 exact (L.axes.apply_symm_apply (x-y)) ▸
  ((L.aup _).trans (k61 hb (by norm_num)))
lemma qkv {x y:Row K} {T d:ℝ} (hT:0 < T)
  (h:100*‖x-y‖ ≤ d):x∈L.bin T d (L.number T y):=by
 have hy:=(L.qae hT (x:=y)).mpr rfl
 have ha:=(L.alo _).trans h
 rw [map_sub] at ha
 apply Set.mem_univ_pi.mpr
 intro i
 have hj:=Set.mem_univ_pi.mp hy i
 have hi:=(norm_le_pi_norm _ i).trans ha
 rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
 constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
def key (T:ℝ) (y:Tile ι) (t:K):=L.number T (normal t (L.center y))
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
structure qg where
 k:ℝ
 w:ℝ
 high:100000≤ k
 wide:10^8*k≤ w
namespace qg
variable (D:qg)
def δ:=exp (-D.k)
def L:=exp D.k
def W:=exp (D.k/2)
def T:=exp (D.w/16)
def S:=exp (D.w/4)
def R:= ⌈exp (D.w/2)⌉₊
def U:= ⌈exp (D.w/3)⌉₊
def E:=exp (2*D.w/5)
def d:=exp (3*D.k)
def H (ι:Type) [Fintype ι]:=(1+2*D.d/D.T)^Fintype.card ι
def V (ι:Type) [Fintype ι]:=((zE ι D.R).card:ℝ)
lemma big:1000≤ D.k:=by linarith [D.high]
lemma kp:0 < D.k:=by linarith [D.high]
lemma wp:0 < D.w:=by linarith [D.high,D.wide]
lemma dp:0 < D.δ:=exp_pos _
lemma dle:D.δ≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr D.kp.le)
lemma Lb:100≤ D.L:=by
 unfold L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high]
lemma Wp:0 < D.W:=exp_pos _
lemma Tp:0 < D.T:=exp_pos _
lemma Sp:0 < D.S:=exp_pos _
lemma Hp (ι:Type) [Fintype ι]:0 < D.H ι:=by unfold H d T; positivity
lemma Vp (ι:Type) [Fintype ι]:0 < D.V ι:=by rw [V,qdm]; positivity
lemma Rlo:exp (D.w/2)≤ D.R:=Nat.le_ceil _
lemma Ulo:exp (D.w/3)≤ D.U:=Nat.le_ceil _
set_option maxHeartbeats 1600000 in
lemma Rhi:Cap D.R (D.w/2+1):=(Cap.unit _).ceil (by linarith [D.wp])
set_option maxHeartbeats 1600000 in
lemma Uhi:Cap D.U (D.w/3+1):=(Cap.unit _).ceil (by linarith [D.wp])
lemma Rp:0 < (D.R:ℝ):=(exp_pos _).trans_le D.Rlo
lemma qfT {a:ℝ} (ha:0≤ a) (ha':16*a≤ D.δ)
  (hi:Fintype.card ι≤4) :
  ((1+a)^Fintype.card ι)^2≤ exp (D.δ/2):=by
 have hb:(Fintype.card ι:ℝ)≤4:=by exact_mod_cast hi
 rw [←k80]
 apply k40 (k78 (by positivity) ((k0 (1:ℝ) a).le.trans (k6 a)) _)
 rw [←exp_nat_mul,exp_le_exp]
 push_cast
 nlinarith
lemma Hle (hi:Fintype.card ι≤4):(D.H ι)^2≤1+D.δ:=by
 have hb:16*(2*D.d/D.T)≤ D.δ:=by
  unfold d T δ
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.wide,D.high]
 apply k40 (D.qfT (by unfold d T; positivity) hb hi)
 apply k40 (exp_bound_div_one_sub_of_interval
  (by linarith [D.dp]) (by linarith [D.dle]))
 rw [k19 (by linarith [D.dle])]
 nlinarith [D.dle,D.dp]
set_option maxHeartbeats 1600000 in
lemma expand (hi:Fintype.card ι≤4) :
  ((2*(D.R+D.E))^Fintype.card ι)^2≤ exp D.δ*D.V ι:=by
 have hp:=D.Rp
 have he:16*(D.E/D.R)≤ D.δ:=by
  apply k40 (k61
   (k17 (exp_pos _).le (exp_pos _) D.Rlo) (by norm_num))
  unfold δ
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.wide,D.high]
 have h:=D.qfT (by unfold E; positivity) he hi
 rw [V,qdm,show 2*((D.R:ℝ)+D.E)=(1+D.E/D.R)*(2*D.R) by field_simp,
  k70,k70]
 exact k60 (h.trans (exp_le_exp.mpr (by linarith [D.dp])))
  (k78 (by positivity) (k78 (by positivity) (by linarith) _) _)
  (by positivity) (exp_pos _).le
end qg
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω:Type}
namespace qi
variable (L:qi K ι) (D:qg)
structure qu (t:K):Prop where
 norm : ‖t‖ ≤ D.L
 lower : ∀ v:Block ι,v.1=0 ∨ v.2=0 →
  ‖v‖ ≤ exp (D.k/100)*‖normal t (L.frame v)‖
def data (p:Law Ω) (y:Ω→ Tile ι) (t:Ω→ K) :
  qK Ω (Tile ι) K (Index ι) where
 p:=p
 y:=y
 t:=t
 key:=L.key D.T
 N:=D.T^Fintype.card ι
 pos:=k83 D.Tp _
variable {L D}
lemma qu.diam {t:K} (h:L.qu D t) {x y:Tile ι}
  (he:L.key D.T x t=L.key D.T y t) (hf:x.1=y.1 ∨ x.2=y.2) :
  ‖point x - point y‖ ≤ exp (D.k/100)*(100*D.T):=by
 refine (h.lower _ ?_).trans ?_
 ·rcases hf with hf|hf
  ·left; simp [point,hf]
  ·right; simp [point,hf]
 rw [map_sub,map_sub]
 exact k61 (L.vN D.Tp he) (exp_pos _).le
variable (L D)
include L in
set_option maxHeartbeats 1600000 in
lemma qeA {α:Type} (F:Finset α) (f:α→ Index ι)
  (hi:Set.InjOn f (F:Set α))
  (hd : ∀ x∈F, ∀ y∈F, ‖value (f x) - value (f y)‖ ≤ exp (D.k/100)*(100*D.T)) :
  (F.card:ℝ)≤ D.W*D.T^Fintype.card ι:=by
 have ht:=D.Tp
 have hw:=D.Wp
 obtain h0|⟨y,hy⟩:=F.eq_empty_or_nonempty
 ·simp only [h0,Finset.card_empty,Nat.cast_zero]; positivity
 let r:=exp (D.k/100)*(100*D.T)
 have hr:0≤ r:=by unfold r; positivity
 have hc:F.card≤(vu ι ⌈r⌉₊).card:=by
  apply Finset.card_le_card_of_injOn (fun x=>f x-f y)
  ·intro x hx
   apply qcD.mpr
   rw [qgK]
   exact (hd x hx y hy).trans (Nat.le_ceil r)
  intro a ha b hb h
  exact hi ha hb (k96.mp h)
 have h₁:2*(⌈r⌉₊:ℝ)+1≤ exp (D.k/10)*D.T:=by
  apply k40 (k2 (k61
   (Nat.ceil_lt_add_one hr).le (by norm_num:(0:ℝ)≤2)) 1)
  unfold r qg.T
  rw [←exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [max_eq_left (show 0≤ D.k/100+(100+D.w/16) by linarith [D.kp,D.wp])]
  rw [max_eq_left (by linarith [D.kp,D.wp])]
  linarith [D.high]
 apply k40 (Nat.cast_le.mpr hc)
 rw [qgm]
 apply k40 (k78 (by positivity) h₁ _)
 rw [k70,←exp_nat_mul]
 refine k62 (exp_le_exp.mpr ?_) (by positivity)
 have hs:(Fintype.card ι:ℝ)≤4:=by exact_mod_cast L.size
 nlinarith [D.kp]
set_option maxHeartbeats 1600000 in
lemma pickFilter {α:Type} {s:Finset α} {p:α→Prop} {d:DecidablePred p} {x:α}
    (h:x∈@Finset.filter α p d s) : x∈s ∧ p x := by
 letI : DecidablePred p := d
 exact Finset.mem_filter.mp h
lemma narrow {p:Law Ω} {X:Ω→ Tile ι} {t:Ω→ K}
  (h : ∀ x∈p.space,L.qu D (t x)) :
  (L.data D p X t).vy D.W:=by
 intro u hu j F hF
 obtain ⟨z,hz,rfl⟩:=p.qC.mp hu
 constructor
 ·intro a
  apply L.qeA D _ Prod.snd
  ·intro x hx y hy hxy
   exact Prod.ext ((pickFilter hx).2.trans (pickFilter hy).2.symm) hxy
  intro x hx y hy
  obtain ⟨hx,ex⟩:=pickFilter hx
  obtain ⟨hy,ey⟩:=pickFilter hy
  exact (norm_snd_le (point x - point y)).trans
   ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inl (ex.trans ey.symm)))
 ·intro b
  apply L.qeA D _ Prod.fst
  ·intro x hx y hy hxy
   exact Prod.ext hxy ((pickFilter hx).2.trans (pickFilter hy).2.symm)
  intro x hx y hy
  obtain ⟨hx,ex⟩:=pickFilter hx
  obtain ⟨hy,ey⟩:=pickFilter hy
  exact (norm_fst_le (point x - point y)).trans
   ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inr (ex.trans ey.symm)))
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω:Type}
namespace qi
variable (L:qi K ι) (D:qg)
lemma qiZ (j:Index ι) :
  volume (L.bin D.T D.d j)=ENNReal.ofReal (D.T^Fintype.card ι*D.H ι):=by
 have ht:=D.Tp
 rw [L.qdN ht (show 0≤ D.d from (exp_pos _).le),qg.H,←k70,
  show D.T*(1+2*D.d/D.T)=D.T+2*D.d by field_simp]
lemma qhv {t:K} (ht : ‖t‖ ≤ D.L) {y:Tile ι} {z:Mat K}
  (hz:z∈L.cells.box y):normal t z∈L.bin D.T D.d (L.key D.T y t):=by
 apply L.qkv D.Tp
 rw [←map_sub]
 apply k40 (k61 ((qbx _ _).trans
  (k60 (k3 ht _) (L.qcI hz) (norm_nonneg _)
   (by unfold qg.L; positivity))) (by norm_num))
 unfold qg.d qg.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right D.kp.le]
 linarith [D.high]
lemma gain {p:Law Ω} {y:Ω→ Tile ι} {t:Ω→ K}
  (h : ∀ x∈p.space,L.qu D (t x)) {A:Menu K} {c:ℝ}
  (hg:jn A D.L D.δ c) :
  ∃ G:Tile ι→ ql K,(∀ z,(G z).Valid A D.L) ∧
   c≤ p.ent y/2+p.avg (fun x=>(G (y x)).score (t x) +
     log ((L.data D p y t).cost (y x) (t x))) +
     D.W/D.L+p.info (fun x=>(y x).1) (fun x=>(y x).2):=by
 apply (L.data D p y t).qiI hg D.Lb (fun x hx=>(h x hx).norm)
  (L.narrow D h) L.qiV (D.Hp ι) (L.qdM _ _) (L.qiZ D)
  _ (D.Hle L.size) D.dp.le
 intro a u hu z hz
 obtain ⟨x,hx,rfl⟩:=p.qC.mp ((L.data D p y t).qdg hu)
 exact L.qhv D (h x hx).norm hz
end qi
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
def qw.Fits (T:qw K) (R:ℝ):=
 ∀ z,T.v z≠0 → ‖z‖ ≤ R
lemma qw.qeC (T:qw K) : ∀ᶠ R in atTop,T.Fits R:=by
 obtain ⟨C,hC⟩:=T.supp.isCompact.isBounded.exists_norm_le
 exact (eventually_ge_atTop C).mono fun R hR z hz =>
  (hC z (subset_tsupport _ hz)).trans hR
def Menu.Fits (A:Menu K) (R:ℝ):=∀ T,A.allows T→ T.Fits R
set_option maxHeartbeats 1600000 in
lemma qkC [Fact qa.jL] (K:Type) [RCLike K] :
  ∃ c:ℝ,0 < c ∧ ∀ᶠ k:ℝ in atTop,
   ∃ A:Menu K,A.Fits (exp k)∧jn A (exp k) (exp (-k)) c:=by
 let ε:ℕ→ℝ:=fun i=>1/(i+1:ℝ)
 have hp (i):0 < ε i:=by unfold ε; positivity
 have he:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 choose T hT using fun i=>qon K (hp i)
 by_contra hn
 have hc (i:ℕ) : ∃ k:ℝ,i≤ k∧(T i).Fits (exp k) ∧
   ¬ ∃ A:Menu K,A.Fits (exp k)∧jn A (exp k) (exp (-k)) (ε i):=by
  have hf:=not_eventually.mp (fun h=>hn ⟨ε i,hp i,h⟩)
  exact ((((hf.and_eventually (tendsto_exp_atTop.eventually (T i).qeC))).and_eventually
   (eventually_ge_atTop (i:ℝ))).exists.imp (fun k ⟨⟨a,b⟩,c⟩=>⟨c,b,a⟩))
 choose k h₁ h₂ h₃ using hc
 let A:ℕ→ Menu K:=fun i =>
  ⟨fun V=>V.Fits (exp (k i)),ε i,hp i,T i,h₂ i,hT i⟩
 have hk:Tendsto k atTop atTop:=tendsto_atTop_mono h₁ tendsto_natCast_atTop_atTop
 have hL:=tendsto_exp_atTop.comp hk
 have hA:jB A:=⟨he,fun V=>hL.eventually V.qeC⟩
 obtain ⟨c,hc',hg⟩:=qjX hL hA (tendsto_exp_neg_atTop_nhds_zero.comp hk)
 obtain ⟨i,hi,hi'⟩:=(hg.and (he.eventually (gt_mem_nhds hc'))).exists
 exact h₃ i ⟨A i,fun _ h=>h,fun B=>hi'.le.trans (hi (exp_pos _).le B)⟩
def ql.Ready (A:ql K) (D:qg):=
 ∃ B:Menu K,A.Valid B D.L∧B.Fits D.L
lemma ql.Ready.supp {A:ql K} {D:qg} (h:A.Ready D) :
  A.T.Fits D.L:=by
 obtain ⟨B,hB,hf⟩:=h
 exact hf _ hB.2.2.2
lemma ql.Ready.compare {A:ql K} {D:qg} (h:A.Ready D)
  {t u:K} (ht : ‖t‖ ≤ D.L) (hu : ‖u‖ ≤ D.L) (he : ‖t-u‖ ≤ exp (-100*D.k))
  {x y:Row K} (hd : ‖x-y‖ ≤ D.S*exp (-100*D.k)) :
  A.wave D.S t x≤ exp (3*D.δ)*A.wave D.S u y:=by
 obtain ⟨B,hB,_⟩:=h
 exact ql.Valid.qow (k:=D.k) hB D.big D.Sp ht hu he hd
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qg} {A:ql K}
set_option maxHeartbeats 1600000 in
lemma ql.Ready.pullback (h:A.Ready D) {z:Mat K} (hz : ‖A.qN z‖ ≤ D.L) :
  ‖z‖ ≤ exp (30*D.k):=by
 obtain ⟨B,hB,_⟩:=h
 have hs:=sqrt_pos.mpr A.scale
 have hu:Cap (√A.r) (15*D.k/2):=
  (show Cap A.r (15*D.k) from ⟨A.scale.le,ql.Valid.qmj (k:=D.k) hB⟩).sqrt
 have hv:Cap (√A.r)⁻¹ (15*D.k/2):=by
  rw [←sqrt_inv]
  exact (show Cap A.r⁻¹ (15*D.k) from
   ⟨(inv_pos.mpr A.scale).le,ql.Valid.qdb (k:=D.k) hB⟩).sqrt
 have h₁ : ‖z.1‖ ≤ exp (10*D.k):=by
  have he:z.1=(√A.r)⁻¹ • (A.qN z).1:=(inv_smul_smul₀ hs.ne' _).symm
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  apply k40 (k61 ((norm_fst_le _).trans hz) (inv_pos.mpr hs).le)
  unfold qg.L
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.kp]
 have h₂ : ‖normal A.b z‖ ≤ exp (10*D.k):=by
  have he:normal A.b z = √A.r • (A.qN z).2:=(k87 hs.ne' _).symm
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply k40 (k61 ((norm_snd_le _).trans hz) hs.le)
  unfold qg.L
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [D.kp]
 rw [Prod.norm_def]
 apply max_le (h₁.trans (exp_le_exp.mpr (by linarith [D.kp])))
 rw [show z.2=normal A.b z+A.b • z.1 by rw [qW,k93]]
 refine (norm_add_le _ _).trans ((k1 h₂ ((norm_smul_le _ _).trans
  (k60 (ql.Valid.qdG (k:=D.k) hB) h₁ (norm_nonneg _) (exp_pos _).le))).trans ?_)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right (by linarith [D.kp])]
 linarith [D.high]
lemma ql.Ready.radius (h:A.Ready D) {z:Mat K}
  (hz:A.qB D.S z≠0) : ‖z‖ ≤ D.S*exp (30*D.k):=by
 have hp:A.T.v (A.qN (D.S⁻¹ • z))≠0:=by
  intro he
  exact hz (by rw [qB,he,zero_div])
 have hu:=h.pullback (h.supp _ hp)
 rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr D.Sp),inv_mul_le_iff₀ D.Sp] at hu
namespace qi
variable {L:qi K ι} {a:Tile ι} {z:Mat K}
lemma qcw (h:A.Ready D) (hz:z∈L.cells.box a) (ha:A.qB D.S z≠0) :
  ‖L.center a‖ ≤ D.S*exp (40*D.k):=by
 refine (norm_le_insert z _).trans ((k1 (h.radius ha) (L.qcI hz)).trans ?_)
 unfold qg.S
 rw [←exp_add (D.w/4) (40*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [D.high,D.wp])]
 linarith [D.high]
lemma qeP (h:A.Ready D) (hz:z∈L.cells.box a) (ha:A.qB D.S z≠0) :
  a∈zE ι D.U:=by
 rw [va,←L.qjJ]
 refine (L.flo _).trans ((k61 (qcw h hz ha)
  (by norm_num:(0:ℝ)≤100)).trans (k40 ?_ D.Ulo))
 unfold qg.S
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high,D.wide]
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qg} {A:ql K}
structure Coded (D:qg) (t u:K):Prop where
 bound : ‖t‖ ≤ D.L
 rep : ‖u‖ ≤ D.L
 close : ‖t-u‖ ≤ exp (-2000*D.k)
namespace Coded
variable {t u:K}
lemma self (ht : ‖t‖ ≤ D.L):Coded D t t:=
 ⟨ht,ht,by rw [k98,norm_zero]; exact (exp_pos _).le⟩
lemma fine (h:Coded D t u) : ‖t-u‖ ≤ exp (-100*D.k):=
 h.close.trans (exp_le_exp.mpr (by linarith [D.kp]))
lemma change (h:Coded D t u) {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) :
  ‖normal t z - normal u z‖ ≤ D.S*exp (-500*D.k):=by
 rw [qW,qW,sub_sub_sub_cancel_left,←sub_smul]
 refine (norm_smul_le _ _).trans ((k60 (by rw [norm_sub_rev]; exact h.close : ‖u-t‖ ≤ exp (-2000*D.k))
  ((norm_fst_le _).trans hz) (norm_nonneg _) (exp_pos _).le).trans ?_)
 unfold qg.S
 rw [←exp_add (D.w/4) (-500*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.kp]
lemma combined {V:Type} [NormedAddCommGroup V] {x y z:V}
  (hx : ‖x-y‖ ≤ D.S*exp (-500*D.k)) (hz : ‖y-z‖ ≤ D.S*exp (-500*D.k)) :
  ‖x-z‖ ≤ D.S*exp (-100*D.k):=by
 refine (norm_sub_le_norm_sub_add_norm_sub x y z).trans ((k1 hx hz).trans ?_)
 unfold qg.S
 rw [←exp_add (D.w/4) (-100*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_self]
 linarith [D.big]
lemma small:exp (5*D.k)≤ D.S*exp (-500*D.k):=by
 rw [qg.S,←exp_add,exp_le_exp]
 linarith [D.wide,D.kp]
lemma qdT {L:qi K ι} {z:Mat K} {y:Tile ι}
  (ht : ‖t‖ ≤ D.L) (hz:z∈L.cells.box y) :
  ‖normal t z - normal t (L.center y)‖ ≤ D.S*exp (-500*D.k):=by
 rw [←map_sub]
 refine (qbx _ _).trans ((k60 (k3 ht _)
  (L.qcI hz) (norm_nonneg _) (by unfold qg.L; positivity)).trans (k40 ?_ small))
 unfold qg.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_right D.kp.le]
 linarith [D.big]
lemma qid (h:Coded D t u) (ha:A.Ready D)
  {L:qi K ι} {z:Mat K} {y:Tile ι} (hz:z∈L.cells.box y)
  (hp:A.qB D.S z≠0) :
  A.wave D.S t (normal t z)≤ exp (3*D.δ)*A.wave D.S u (normal u (L.center y)):=
 ha.compare h.bound h.rep h.fine
  (combined (qdT h.bound hz) (h.change (qi.qcw ha hz hp)))
lemma qie (h:Coded D t u) (ha:A.Ready D)
  {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) {x:Row K}
  (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
  A.wave D.S u (normal u z)≤ exp (3*D.δ)*A.wave D.S t x:=
 ha.compare h.rep h.bound (by rw [norm_sub_rev]; exact h.fine)
  (combined (by rw [norm_sub_rev]; exact h.change hz) hx)
lemma qli (ht : ‖t‖ ≤ D.L) {z:Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k))
  {x:Row K} (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
  ‖x‖ ≤ D.S*exp (80*D.k):=by
 apply (norm_le_insert (normal t z) x).trans
 apply k40 (k1 ((qbx _ _).trans (k60 (k3 ht _) hz
  (norm_nonneg _) (by unfold qg.L; positivity))) hx)
 unfold qg.S qg.L
 rw [←exp_add (D.w/4) (80*D.k)]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right D.kp.le]
 rw [max_eq_left (by linarith [D.big])]
 linarith [D.big]
end Coded
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qg} {A:ql K}
namespace qi
variable (L:qi K ι) (D:qg) (A:ql K)
def energy (a:Tile ι):=√(√(∫ z in L.cells.box a,A.qB D.S z^4))
lemma qbh (a:Tile ι):0≤ L.energy D A a:=sqrt_nonneg _
lemma qcl (a:Tile ι) :
  L.energy D A a^4 = ∫ z in L.cells.box a,A.qB D.S z^4:=by
 rw [energy,show (4:ℕ)=2*2 by decide,k80,k92 (sqrt_nonneg _),
  k92 (integral_nonneg (fun _=>by exact k82 (A.qaW D.Sp _) _))]
lemma qeq {a:Tile ι} (hh:0 < L.energy D A a) :
  ∃ z∈L.cells.box a,A.qB D.S z≠0:=by
 by_contra! hn
 have hx:(∫ z in L.cells.box a,A.qB D.S z^4) =
   ∫ _z in L.cells.box a,(0:ℝ):=
  setIntegral_congr_fun (L.cells.meas _) (fun z hz=>by simp [hn z hz])
 rw [←L.qcl,integral_zero] at hx
 exact (k83 hh 4).ne' hx
lemma qgr {f:Mat K→ℝ} (hf:Integrable f volume) (F:Finset (Tile ι)) :
  ∑ a∈F, ∫ z in L.cells.box a,f z = ∫ z in ⋃ a∈F,L.cells.box a,f z:=
 (integral_biUnion_finset F (fun _ _=>L.cells.meas _)
  (fun _ _ _ _ he=>L.cells.disjoint he) (fun _ _=>hf.integrableOn)).symm
lemma qiW (F:Finset (Tile ι)) : ∑ a∈F,L.energy D A a^4≤1:=by
 simp_rw [L.qcl]
 have hi:=A.qaV D.Sp (n:=4) (by decide)
 rw [L.qgr hi F,←A.qhe D.Sp]
 exact setIntegral_le_integral hi (Eventually.of_forall fun _=>k82 (A.qaW D.Sp _) _)
set_option maxHeartbeats 1600000 in
lemma qiX (a:Tile ι) :
  (∫ z in L.cells.box a,A.qB D.S z^3)≤ L.energy D A a^3:=by
 let v:=L.energy D A a
 have hv:0≤ v:=L.qbh D A a
 have h₃:=(A.qaV D.Sp (n:=3) (by decide)).integrableOn (s:=L.cells.box a)
 have h₄:=(A.qaV D.Sp (n:=4) (by decide)).integrableOn (s:=L.cells.box a)
 have he:v^4 = ∫ z in L.cells.box a,A.qB D.S z^4:=L.qcl D A a
 rcases hv.eq_or_lt with h|h
 ·have hf:=(integral_eq_zero_iff_of_nonneg
   (fun z=>k82 (A.qaW D.Sp z) 4) h₄).mp
   (he.symm.trans (by rw [←h]; norm_num))
  have hg:(fun z=>A.qB D.S z^3)=ᵐ[volume.restrict (L.cells.box a)] 0:=by
   filter_upwards [hf] with z hz
   have hh:A.qB D.S z^4=0:=hz
   simp [eq_zero_of_pow_eq_zero hh]
  simp only [integral_congr_ae hg,Pi.zero_apply,integral_zero]
  exact k82 hv _
 have hc:IntegrableOn (fun _z=>v^4) (L.cells.box a) volume:=
  integrableOn_const (by rw [L.cells.unit]; simp)
 have hu : ∀ z,A.qB D.S z^3*(4*v)≤3*A.qB D.S z^4+v^4:=by
  intro z
  generalize A.qB D.S z=x
  linarith only [k67 (k90 (x-v))
   (show 0≤3*x^2+2*x*v+v^2 by nlinarith [k90 (x+v),k90 x])]
 have hh:=integral_mono (h₃.integrable.mul_const (4*v))
  ((h₄.integrable.const_mul 3).add hc) hu
 simp only [Pi.add_apply,integral_mul_const,integral_add (h₄.integrable.const_mul _) hc,integral_const_mul,
  setIntegral_const,Measure.real_def,L.cells.unit,ENNReal.toReal_one,k77,←he] at hh
 apply (mul_le_mul_iff_left₀ (show 0 < 4*v by positivity)).mp
 change _≤ v^3*(4*v)
 linarith only [hh]
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qg} {A:ql K}
namespace qi
variable (L:qi K ι) (D:qg) (A:ql K)
def active:=(zE ι D.U).filter fun a=>0 < L.energy D A a
def pulse (u:K) (a:Tile ι):=
 L.energy D A a^3*A.wave D.S u (normal u (L.center a))
def qbC (u:K):=∑ a∈L.active D A,L.pulse D A u a
lemma pulse_pos (u:K) {a:Tile ι} (ha:a∈L.active D A) : 0 < L.pulse D A u a :=
 mul_pos (pow_pos (Finset.mem_filter.mp ha).2 _) (A.qaS D.Sp _ _)
variable {D A}
lemma qhH (ha:A.Ready D) {t u:K} (h:Coded D t u) (a:Tile ι) :
  (∫ z in L.cells.box a,A.weighted D.S t z)≤ exp (3*D.δ)*L.pulse D A u a:=by
 let B:=exp (3*D.δ)*A.wave D.S u (normal u (L.center a))
 have hb:0 < B:=k69 (exp_pos _) (A.qaS D.Sp _ _)
 have he : ∀ z∈L.cells.box a,A.weighted D.S t z≤ A.qB D.S z^3*B:=by
  intro z hz
  unfold ql.weighted
  by_cases hp:A.qB D.S z=0
  ·simp [hp]
  exact k61 (h.qid ha hz hp)
   (k82 (A.qaW D.Sp _) _)
 apply k40 (setIntegral_mono_on (A.qgQ D.Sp t).integrableOn
  ((A.qaV D.Sp (n:=3) (by decide)).mul_const B).integrableOn
  (L.cells.meas _) he)
 rw [integral_mul_const]
 apply k40 (k62 (L.qiX D A a) hb.le)
 unfold pulse B
 exact (mul_left_comm _ _ _).le
set_option maxHeartbeats 1600000 in
lemma qfQ (ha:A.Ready D) {t u:K} (h:Coded D t u) :
  A.strength t≤ exp (3*D.δ)*L.qbC D A u:=by
 let C:=zE ι D.U
 have he : ∀ z ∉ ⋃ a∈C,L.cells.box a,A.weighted D.S t z=0:=by
  intro z hz
  have hp:A.qB D.S z=0:=by
   by_contra hp
   exact hz (mem_iUnion.mpr ⟨L.atPoint z,mem_iUnion.mpr
     ⟨qeP ha (L.covers z) hp,L.covers z⟩⟩)
  simp [ql.weighted,hp]
 have hsum:L.qbC D A u = ∑ a∈C,L.pulse D A u a:=by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a hx hn
  have hz:L.energy D A a=0:=k29 (k37
   (fun h'=>hn (Finset.mem_filter.mpr ⟨hx,h'⟩))) (L.qbh _ _ _)
  simp [pulse,hz]
 rw [←A.qoC D.Sp,←setIntegral_eq_integral_of_forall_compl_eq_zero he,
  ←L.qgr (A.qgQ D.Sp t),hsum,Finset.mul_sum]
 exact Finset.sum_le_sum (fun _ _=>L.qhH ha h _)
lemma qI (ha:A.Ready D) {u:K} (hu : ‖u‖ ≤ D.L):0 < L.qbC D A u:=
 pos_of_mul_pos_right ((A.qdj u).trans_le (L.qfQ ha (.self hu))) (exp_pos _).le
def second (ha:A.Ready D) {u:K} (hu : ‖u‖ ≤ D.L):Law (Tile ι) where
 space:=L.active D A
 wt a:=L.pulse D A u a/L.qbC D A u
 pos _ h:=k23 (L.pulse_pos D A u h) (L.qI ha hu)
 total:=by rw [←Finset.sum_div]; exact k24 (L.qI ha hu).ne'
lemma qne (ha:A.Ready D) {t u:K} (h:Coded D t u) {a:Tile ι}
  (hx:a∈(L.second ha h.rep).space) :
  A.strength t*(L.second ha h.rep).wt a≤ exp (3*D.δ)*L.pulse D A u a:=by
 apply k40 (k62 (L.qfQ ha h)
  ((L.second ha h.rep).pos _ hx).le)
 rw [k55]
 apply k34
 exact congrArg _ (k58 _ (L.qI ha h.rep).ne')
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {D:qg} {A:ql K}
namespace qi
variable (L:qi K ι) (D:qg) (A:ql K)
def off (t:K) (b:Row K) (x:Tile ι):=normal t (L.center x) - b
def density (t:K) (b:Row K) (x:Tile ι):=A.wave D.S t (L.off t b x)^2
def vs (t:K) (b:Row K) (y x:Tile ι):=
 ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U ∧ ‖L.off t b x‖ ≤ D.S*exp (80*D.k)
lemma vA (t:K) (b:Row K) (x:Tile ι):0≤ L.density D A t b x:=
 k90 _
variable {D A L} {u t:K} {a b':Tile ι} {b:Row K}
lemma qfn (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
  ‖L.center a‖ ≤ D.S*exp (40*D.k) ∧
  ‖normal t (L.center a) - L.off t b (b'+a)‖ ≤ D.S*exp (-500*D.k):=by
 obtain ⟨z,hz,hp⟩:=L.qeq D A (Finset.mem_filter.mp hx).2
 refine ⟨qcw ha hz hp,?_⟩
 rw [off,L.qhM,map_add,k0,add_sub_assoc,sub_add_cancel_left,norm_neg]
 exact hb
lemma qlP (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) {v:Tile ι} (hv:v∈zE ι D.R) :
  L.vs D t b (b'+v) (b'+a):=by
 obtain ⟨hz,hd⟩:=qfn ha h hx hb
 refine ⟨?_,Coded.qli h.bound hz hd⟩
 rw [add_sub_add_left_eq_sub,qaL,norm_sub_rev]
 exact norm_sub_le_of_le (va.mp hv) (va.mp (Finset.mem_filter.mp hx).1)
lemma qmf (ha:A.Ready D) (h:Coded D t u)
  (hx:a∈(L.second ha h.rep).space)
  (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
  exp (A.score t)*(L.second ha h.rep).wt a^2 ≤
   exp (12*D.δ)*L.density D A t b (b'+a)*(L.energy D A a^3)^2:=by
 obtain ⟨hz,hd⟩:=qfn ha h hx hb
 have hl:=L.qne ha h hx
 have hu:=h.qie ha hz hd
 have he:=L.qbh D A a
 rw [A.qjs,←k70]
 apply k40 (k78
  (k69 (A.qdj t) ((L.second ha h.rep).pos _ hx)).le
  (hl.trans (k61
   (k61 hu (k82 he 3)) (exp_pos _).le)) 2)
 unfold density
 rw [show 12*D.δ=4*(3*D.δ) by ring,
  show exp (4*(3*D.δ))=exp (3*D.δ)^4 by
   rw [←exp_nat_mul]; norm_num]
 exact k34 (by ring)
end qi
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
namespace qi
variable (L:qi K ι) (D:qg) (t:K) (b:Row K)
def vt (j:Index ι):Set (Row K):=
 ⋂ v∈L.bin D.T 0 j, {x | ‖L.frame.symm (x,t • x+(b-v))‖ ≤ (D.R:ℝ)+D.E}
lemma qnf (j:Index ι):MeasurableSet (L.vt D t b j):=by
 have h:=L.frame.symm.continuous_of_finiteDimensional
 apply IsClosed.measurableSet
 apply isClosed_biInter
 intro v _
 apply isClosed_le _ continuous_const
 exact (h.comp (show Continuous (fun x:Row K=>(x,t • x+(b-v))) by fun_prop)).norm
def prism (j:Index ι):=L.bin D.T 0 j ×ˢ L.vt D t b j
lemma qfM (j:Index ι):MeasurableSet (L.prism D t b j):=
 (L.qdM _ _ _).prod (L.qnf _ _ _ _)
lemma qlU {i j:Index ι} (hne:i≠j) :
  Disjoint (L.prism D t b i) (L.prism D t b j):=by
 refine Set.disjoint_left.mpr fun z hz hz'=>hne ?_
 exact ((L.qae D.Tp).mp hz.1).symm.trans ((L.qae D.Tp).mp hz'.1)
lemma qmI:MeasurePreserving (fun z:Mat K=>(b-normal t z,z.1)):=by
 have hn:MeasurePreserving (fun x:Row K=> -x) volume volume:=
  ⟨measurable_neg,Measure.map_neg_eq_self _⟩
 have hu:=((measurePreserving_add_left volume b).comp hn).prod
  (MeasurePreserving.id (volume:Measure (Row K)))
 rw [←Measure.volume_eq_prod] at hu
 simp only [k94]
 exact hu.comp (qgi t)
lemma qlV (j:Index ι) :
  (fun z:Mat K=>(b-normal t z,z.1)) ⁻¹' L.prism D t b j⊆L.cube (D.R+D.E):=by
 intro z hz
 have he:=mem_iInter₂.mp hz.2 _ hz.1
 rw [L.qkU]
 change ‖L.frame.symm (z.1,t • z.1+(b-(b-normal t z)))‖ ≤ _ at he
 rwa [sub_sub_cancel,qW,add_sub_cancel] at he
lemma qfN (J:Finset (Index ι)) :
  ∑ j∈J,volume (L.prism D t b j)≤ ENNReal.ofReal (exp D.δ*D.V ι):=by
 have hd:(J:Set (Index ι)).PairwiseDisjoint (L.prism D t b):=
  fun _ _ _ _ h=>L.qlU D t b h
 have hm:MeasurableSet (⋃ j∈J,L.prism D t b j):=MeasurableSet.biUnion J.countable_toSet
  (fun j _=>L.qfM D t b j)
 have hr:0≤(D.R:ℝ)+D.E:=by unfold qg.E; positivity
 rw [←measure_biUnion_finset hd (fun _ _=>L.qfM D t b _),
  ←(qmI t b).measure_preimage hm.nullMeasurableSet]
 apply k40 _ ((L.qix hr).le.trans (ENNReal.ofReal_le_ofReal (D.expand L.size)))
 apply measure_mono
 rw [Set.preimage_iUnion₂]
 exact iUnion₂_subset (fun j _=>L.qlV D t b j)
lemma qdw (j:Index ι) :
  volume (L.bin D.T 0 j)=ENNReal.ofReal (D.T^Fintype.card ι):=by
 rw [L.qdN D.Tp k38,k73,k9]
lemma qgf (j:Index ι):volume (L.vt D t b j) ≠ ∞:=by
 have he:=L.qfN D t b {j}
 rw [Finset.sum_singleton,prism,Measure.volume_eq_prod,Measure.prod_prod,L.qdw] at he
 intro h
 exact (he.trans_lt ENNReal.ofReal_lt_top).ne
  (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr (k83 D.Tp _)).ne',h⟩))
lemma qng (J:Finset (Index ι)) :
  ∑ j∈J,D.T^Fintype.card ι*volume.real (L.vt D t b j) ≤
   exp D.δ*D.V ι:=by
 have hu:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (L.qfN D t b J)
 have hp:=D.Tp
 have hv:=D.Vp ι
 have hf (j) (_:j∈J):volume (L.prism D t b j) ≠ ∞:=by
  rw [prism,Measure.volume_eq_prod,Measure.prod_prod,L.qdw]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L.qgf D t b j)
 rw [ENNReal.toReal_sum hf,ENNReal.toReal_ofReal (by positivity)] at hu
 apply k40 _ hu
 apply Finset.sum_le_sum
 intro j _
 rw [prism,Measure.volume_eq_prod (Row K) (Row K),Measure.prod_prod,L.qdw,ENNReal.toReal_mul,
  ENNReal.toReal_ofReal (by positivity),Measure.real_def]
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
namespace qi
variable (L:qi K ι) (D:qg) (t:K) (b:Row K)
def fog (A:ql K) (y:Tile ι) (z:Mat K):=
 ENNReal.ofReal (A.wave D.S t (normal t z+L.off t b y)^2)
lemma qjG (A:ql K) (y:Tile ι) (X:Set (Row K)) :
  ∫⁻ z in X ×ˢ (univ:Set (Row K)),L.fog D t b A y z=volume X:=by
 have hm:Measurable (L.fog D t b A y):=by
  unfold fog
  simp only [qW]
  have := (A.qoO D.S t).measurable
  fun_prop
 rw [Measure.volume_eq_prod (Row K) (Row K),←Measure.prod_restrict,
  Measure.restrict_univ,lintegral_prod _ hm.aemeasurable]
 have he (x:Row K) : ∫⁻ l,L.fog D t b A y (x,l)=1:=by
  simp only [fog,qW]
  rw [lintegral_sub_right_eq_self
   (fun l=>ENNReal.ofReal (A.wave D.S t (l+L.off t b y)^2)) (t • x),
   lintegral_add_right_eq_self (fun l=>ENNReal.ofReal (A.wave D.S t l^2)),A.qox D.Sp]
 simp only [he,lintegral_const,Measure.restrict_apply_univ,k76]
lemma qjF (A:ql K) (y:Tile ι) (F:Finset (Tile ι))
  (X:Set (Row K)) (h : ∀ x∈F, ∀ z∈L.cells.box (x-y),z.1∈X) :
  ∑ x∈F, ∫⁻ z in L.cells.box (x-y),L.fog D t b A y z≤ volume X:=by
 have hd:(F:Set (Tile ι)).PairwiseDisjoint (fun x=>L.cells.box (x-y)):=
  fun _ _ _ _ hn=>L.cells.disjoint (fun h'=>hn (k96.mp h'))
 rw [←lintegral_biUnion_finset hd (fun _ _=>L.cells.meas _),
  ←L.qjG D t b A y X]
 apply lintegral_mono_set
 exact iUnion₂_subset fun x hx _ hz=>⟨h x hx _ hz,mem_univ _⟩
variable {L D t b}
lemma qns :
  (D.U:ℝ)+(1+100*(D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T))≤ D.E:=by
 have hu:=D.Uhi
 unfold qg.S qg.T qg.E
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right (show D.w/4+-500*D.k≤ D.w/4+80*D.k by linarith [D.kp])]
 simp only [max_eq_left (show 100+D.w/16≤ D.w/4+80*D.k+1 by linarith [D.wp,D.high])]
 simp only [max_eq_right (show 0≤100+(D.w/4+80*D.k+1+1) by linarith [D.wp,D.high])]
 rw [max_eq_left (by linarith [D.wide,D.high])]
 linarith [D.wide,D.high]
lemma qeD (ht : ‖t‖ ≤ D.L) {y x:Tile ι} {z:Mat K}
  (hz:z∈L.cells.box (x-y)) :
  ‖normal t z+L.off t b y - L.off t b x‖ ≤ D.S*exp (-500*D.k):=by
 rw [show normal t z+L.off t b y - L.off t b x =
  normal t z - normal t (L.center (x-y)) by simp only [off,qdU,map_sub]; abel]
 exact Coded.qdT ht hz
set_option maxHeartbeats 1600000 in
lemma qnq (ht : ‖t‖ ≤ D.L) {y x:Tile ι}
  (hx:L.vs D t b y x) {z:Mat K} (hz:z∈L.cells.box (x-y)) :
  z.1∈L.vt D t b (L.key D.T y t):=by
 apply mem_iInter₂.mpr
 intro v hv
 have h₁:=L.vN D.Tp ((L.qae D.Tp).mp hv)
 have h₂:=(norm_le_insert (L.off t b x) (normal t z+L.off t b y)).trans
  (k1 hx.2 ((norm_sub_rev _ _).le.trans (qeD ht hz)))
 have h₃ : ‖normal t z - (b-v)‖ ≤
   D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T:=by
  rw [show normal t z - (b-v) =
   (normal t z+L.off t b y)+(v-normal t (L.center y)) by unfold off; abel]
  exact (norm_add_le _ _).trans (k1 (h₂.trans_eq (k0 _ _)) h₁)
 let z':Mat K:=(z.1,t • z.1+(b-v))
 have h₄ : ‖z-z'‖ = ‖normal t z - (b-v)‖:=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,k98,norm_zero,
   max_eq_right (norm_nonneg _),qW,sub_sub]
 have h₅:=(norm_le_insert (point (x-y)) (L.frame.symm z)).trans
  (k1 hx.1 ((norm_sub_rev _ _).le.trans (L.qdP hz)))
 change ‖L.frame.symm z'‖ ≤ _
 apply (norm_le_insert (L.frame.symm z) _).trans
 rw [←map_sub]
 have h₆:=(L.flo (z-z')).trans (k61 (h₄.le.trans h₃) (by norm_num))
 linarith only [h₅,h₆,qns (D:=D)]
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
namespace qi
variable (L:qi K ι) (D:qg) (t:K) (b:Row K)
variable {L D t b} {A:ql K}
set_option maxHeartbeats 1600000 in
lemma qiB (ha:A.Ready D) (ht : ‖t‖ ≤ D.L) (b:Row K)
  (y x:Tile ι) :
  ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤
   ∫⁻ z in L.cells.box (x-y),L.fog D t b A y z:=by
 have hh : ∀ z∈L.cells.box (x-y),
   ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x)≤ L.fog D t b A y z:=by
  intro z hz
  have hd:=qeD (b:=b) ht hz
  have hh:=ha.compare ht ht (Coded.self ht).fine
   (combined' hd)
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (exp_pos _),density,
   show 6*D.δ=3*D.δ+3*D.δ by ring,exp_add,←sq,←k70]
  exact k78 (A.qaS D.Sp _ _).le hh _
 have he:=setLIntegral_mono' (μ:=volume) (L.cells.meas _) hh
 rwa [lintegral_const,Measure.restrict_apply_univ,L.cells.unit,k68] at he
where
 combined' {v w:Row K} (hv : ‖v-w‖ ≤ D.S*exp (-500*D.k)) :
   ‖w-v‖ ≤ D.S*exp (-100*D.k):=by
  rw [norm_sub_rev]
  exact hv.trans (k61
   (exp_le_exp.mpr (by linarith [D.kp])) D.Sp.le)
lemma qnC (ha:A.Ready D) (ht : ‖t‖ ≤ D.L)
  {y:Tile ι} (F:Finset (Tile ι)) (h : ∀ x∈F,L.vs D t b y x) :
  ∑ x∈F,L.density D A t b x ≤
   exp (6*D.δ)*volume.real (L.vt D t b (L.key D.T y t)):=by
 rw [←inv_mul_le_iff₀ (exp_pos _),Measure.real_def,
  ←ENNReal.ofReal_le_iff_le_toReal (L.qgf _ _ _ _),Finset.mul_sum,
  ENNReal.ofReal_sum_of_nonneg (fun x _ =>
   k67 (inv_pos.mpr (exp_pos _)).le (L.vA _ _ _ _ _))]
 exact (Finset.sum_le_sum fun _ _=>qiB ha ht b y _).trans
  (L.qjF D t b A y F _ (fun x hx _ hz=>qnq ht (h x hx) hz))
end qi
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω:Type} {L:qi K ι} {D:qg}
structure jp (L:qi K ι) (D:qg) where
 test:Tile ι→ ql K
 ready : ∀ y,(test y).Ready D
 cost:Tile ι→ K→ℝ
 nn : ∀ y t,0≤ cost y t
 budget : ∀ (t:K) j (F:Finset (Tile ι)),
  (∀ y∈F,L.key D.T y t=j) → ∑ y∈F,cost y t≤ D.T^Fintype.card ι
namespace jp
variable (B:jp L D)
def earn (y:Tile ι) (t:K):=(B.test y).score t+log (B.cost y t)
def weight (y a:Tile ι):=L.energy D (B.test y) a
def refWt (t:K) (b:Row K) (y x:Tile ι):=
 exp (12*D.δ)*(B.cost y t*L.density D (B.test y) t b x)/D.V ι
def draw (y:Tile ι) {u:K} (hu : ‖u‖ ≤ D.L):=L.second (B.ready y) hu
lemma vS (y a:Tile ι):0≤ B.weight y a:=L.qbh _ _ _
lemma qgO (y:Tile ι) (F:Finset (Tile ι)) : ∑ a∈F,B.weight y a^4≤1:=
 L.qiW _ _ _
lemma qoB (y a:Tile ι):B.weight y a≤1:=by
 have he:=B.qgO y {a}
 rw [Finset.sum_singleton] at he
 exact k37 fun hh=>he.not_gt (one_lt_pow₀ hh (by decide))
lemma qfZ (t:K) (b:Row K) (y x:Tile ι):0≤ B.refWt t b y x:=
 k22 (k67 (exp_pos _).le (k67 (B.nn y t) (L.vA _ _ _ _ _)))
  (D.Vp ι).le
lemma qiN {y a:Tile ι} {u:K} {hu : ‖u‖ ≤ D.L}
  (ha:a∈(B.draw y hu).space):a∈zE ι D.U:=
 (Finset.mem_filter.mp ha).1
lemma step {v a f:Tile ι} {t u:K} (ht:Coded D t u)
  (hv:v∈zE ι D.R) (ha:a∈(B.draw (f+v) ht.rep).space)
  (hp:0 < B.cost (f+v) t)
  {b:Row K} (hb : ‖L.off t b f‖ ≤ D.S*exp (-500*D.k)) :
  L.vs D t b (f+v) (f+a) ∧
   exp (B.earn (f+v) t)/D.V ι*(B.draw (f+v) ht.rep).wt a^2 ≤
     B.refWt t b (f+v) (f+a)*(B.weight (f+v) a^3)^2:=by
 refine ⟨qi.qlP (B.ready _) ht ha hb hv,?_⟩
 have he:=k61 (qi.qmf (B.ready _) ht ha hb)
  (k23 hp (D.Vp ι)).le
 rw [earn,exp_add,exp_log hp,refWt,weight,draw]
 exact k40 (k34 (by ring:_=_/_*(_*_))) (he.trans_eq (by ring))
lemma qjo {A:Menu K} {c:ℝ} (hg:jn A D.L D.δ c)
  (hA:A.Fits D.L) {p:Law Ω} {X:Ω→ Tile ι} {s:Ω→ K}
  (h : ∀ x∈p.space,L.qu D (s x)) :
  ∃ B:jp L D,(∀ x∈p.space,0 < B.cost (X x) (s x)) ∧
   c≤ p.ent X/2+p.avg (fun x=>B.earn (X x) (s x))+D.W/D.L +
     p.info (fun x=>(X x).1) (fun x=>(X x).2):=by
 let F:=L.data D p X s
 obtain ⟨G,hG,hi⟩:=L.gain D (y:=X) h hg
 exact ⟨⟨G,fun y=>⟨A,hG y,hA⟩,F.cost,F.qba,F.qim⟩,
  fun x hx=>F.qin (F.obs x hx),hi⟩
end jp
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {L:qi K ι} {D:qg}
namespace jp
variable (B:jp L D)
lemma grouped (t:K) (b:Row K) (F:Finset (Tile ι)) :
  ∑ y∈F,B.cost y t*volume.real (L.vt D t b (L.key D.T y t)) ≤
   exp D.δ*D.V ι:=by
 let k:=fun y=>L.key D.T y t
 let J:=F.image k
 have hm : ∀ y∈F,k y∈J:=fun y hy=>Finset.mem_image_of_mem k hy
 rw [←Finset.sum_fiberwise_of_maps_to hm]
 apply k40 _ (L.qng D t b J)
 apply Finset.sum_le_sum
 intro j _
 have hh (y) (hy:y∈F.filter (fun y=>k y=j)):L.key D.T y t=j:=
  (Finset.mem_filter.mp hy).2
 apply k40 _ (k62 (B.budget t j _ hh) measureReal_nonneg)
 rw [Finset.sum_mul]
 exact Finset.sum_le_sum fun y hy=>by rw [hh _ hy]
set_option maxHeartbeats 1600000 in
lemma coverage {t:K} (ht : ‖t‖ ≤ D.L) (b:Row K)
  (Y:Finset (Tile ι)) (X:Tile ι→ Finset (Tile ι))
  (hp : ∀ y∈Y, ∀ x∈X y,L.vs D t b y x) :
  ∑ y∈Y, ∑ x∈X y,B.refWt t b y x≤ exp (19*D.δ):=by
 have hs (y) (hy:y∈Y) :
   ∑ x∈X y,B.refWt t b y x ≤
     (exp (18*D.δ)/D.V ι)*(B.cost y t*volume.real (L.vt D t b (L.key D.T y t))):=by
  simp only [refWt,←Finset.sum_div,←Finset.mul_sum]
  apply k40 (k18 (k61
   (k61 (qi.qnC (B.ready _) ht (X y) (hp y hy))
     (B.nn y t)) (exp_pos _).le) (D.Vp ι).le)
  rw [show 18*D.δ=12*D.δ+6*D.δ by ring,exp_add]
  exact k34 (by ring)
 refine (Finset.sum_le_sum hs).trans ?_
 rw [←Finset.mul_sum]
 apply k40 (k61 (B.grouped t b Y)
  (k23 (exp_pos _) (D.Vp ι)).le)
 have hv:=D.Vp ι
 rw [show 19*D.δ=18*D.δ+D.δ by ring,exp_add]
 exact k34 (by field_simp)
set_option maxHeartbeats 1600000 in
lemma qmH {t:K} (ht : ‖t‖ ≤ D.L) (b:Row K)
  (F:Finset (Tile ι × Tile ι)) (hp : ∀ z∈F,L.vs D t b z.1 z.2) :
  ∑ z∈F,B.refWt t b z.1 z.2≤ exp (19*D.δ):=by
 let Y:=F.image Prod.fst
 let Z:=fun y=>F.filter (fun z=>z.1=y)
 let X:=fun y=>(Z y).image Prod.snd
 have hh (y) (_:y∈Y) (x) (hx:x∈X y):L.vs D t b y x:=by
  obtain ⟨⟨y',x'⟩,hz,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hz',he⟩:=Finset.mem_filter.mp hz
  rw [←he]
  exact hp _ hz'
 rw [←Finset.sum_fiberwise_of_maps_to (fun z hz=>Finset.mem_image_of_mem Prod.fst hz)]
 apply k40 _ (B.coverage ht b Y X hh)
 apply Finset.sum_le_sum
 intro y _
 have hi:InjOn Prod.snd (Z y:Set (Tile ι × Tile ι)):=by
  intro x hx z hz he
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
 rw [show X y=_ from rfl,Finset.sum_image hi]
 exact Finset.sum_le_sum fun z hz=>by rw [(Finset.mem_filter.mp hz).2]
end jp
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
open Law
variable {Ω γ α:Type}
set_option maxHeartbeats 1600000 in
lemma qfE [Fintype γ] [DecidableEq α] (F:Finset Ω) (o:γ→ℕ)
  (c:γ→Ω→α) (g:Ω→γ→ℝ) {B:ℝ} (hB:0≤ B)
  (hi : ∀ z∈F, ∀ w∈F,(∀ i,c i z=c i w)→ z=w)
  (hs : ∀ (i:γ) (z:Ω),z∈F → ∀ E:Finset Ω,E⊆F →
   (∀ w∈E, ∀ j,o j < o i→ c j w=c j z) →
   ∃ f:α→ℝ,(∀ w∈E,g w i=f (c i w)) ∧
     (∀ x∈E.image (c i),0≤ f x) ∧ ∑ x∈E.image (c i),f x≤ B) :
  ∑ z∈F, ∏ i,g z i≤ B^Fintype.card γ:=by
 suffices h : ∀ (s:Finset γ) (E:Finset Ω),E⊆F →
   (∀ z∈E, ∀ w∈E, ∀ j ∉ s,c j z=c j w) →
   ∑ z∈E, ∏ i∈s,g z i≤ B^s.card by
  exact h Finset.univ F (Finset.Subset.refl _)
   (fun _ _ _ _ _ h=>False.elim (h (Finset.mem_univ _)))
 intro s
 induction s using Finset.strongInductionOn with
 | _ s ih =>
  intro E hE h
  rcases s.eq_empty_or_nonempty with rfl|hne
  ·have hc:E.card≤1:=Finset.card_le_one.mpr (fun z hz w hw =>
     hi _ (hE hz) _ (hE hw) (fun j=>h z hz w hw j (Finset.notMem_empty _)))
   simpa using (show (E.card:ℝ)≤1 by exact_mod_cast hc)
  rcases E.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  ·rw [Finset.sum_empty]; exact k82 hB _
  obtain ⟨i,his,ho⟩:=Finset.exists_min_image s o hne
  obtain ⟨f,hf,hf₀,hf₁⟩:=hs i z (hE hz) E hE (fun w hw j hj =>
   h w hw z hz j (fun hm=>(ho j hm).not_gt hj))
  have hm (w) (hw:w∈E):=Finset.mem_image_of_mem (c i) hw
  rw [←Finset.sum_fiberwise_of_maps_to hm,←Finset.card_erase_add_one his,pow_succ']
  apply k40 _ (k62 hf₁ (k82 hB _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  let X:=E.filter (fun w=>c i w=x)
  have hw:X⊆E:=Finset.filter_subset _ _
  have h':=ih _ (Finset.erase_ssubset his) X (hw.trans hE) (by
   intro u hu v hv j hj
   by_cases he:j=i
   ·subst j; exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
   exact h _ (hw hu) _ (hw hv) j (fun hj'=>hj (Finset.mem_erase.mpr ⟨he,hj'⟩)))
  apply k40 _ (k61 h' (hf₀ _ hx))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw'
  rw [←Finset.mul_prod_erase _ _ his,hf w (hw hw'),(Finset.mem_filter.mp hw').2]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
abbrev Panel (γ ι:Type):=γ→ Tile ι
abbrev qY (γ ι:Type):=γ→ Index ι
abbrev qU (γ ι:Type):=Panel γ ι × Panel γ ι
def sideA (x:Panel γ ι):qY γ ι:=fun i=>(x i).1
def sideB (x:Panel γ ι):qY γ ι:=fun i=>(x i).2
def pick (i:γ) (z:qU γ ι):Tile ι × Tile ι:=(z.1 i,z.2 i)
omit [Fintype γ] [Fintype ι] in
lemma qfG {z w:qU γ ι} (h : ∀ i,pick i z=pick i w):z=w:=
 Prod.ext (funext fun i=>congrArg Prod.fst (h i)) (funext fun i=>congrArg Prod.snd (h i))
omit [Fintype γ] [Fintype ι] in
lemma qgl {x y:Panel γ ι} (h₁:sideA x=sideA y) (h₂:sideB x=sideB y) :
  x=y:=funext (fun i=>Prod.ext (congrFun h₁ i) (congrFun h₂ i))
def lawPi (p:γ→ Law α):Law (γ→α) where
 space:=Fintype.piFinset fun i=>(p i).space
 wt z:= ∏ i,(p i).wt (z i)
 pos _ hz:=Finset.prod_pos fun i _=>(p i).pos _ (Fintype.mem_piFinset.mp hz i)
 total:=by
  rw [←Finset.prod_univ_sum (fun i=>(p i).space) (fun i=>(p i).wt)]
  simp [Law.total]
lemma qeX {p:γ→ Law α} {z:γ→α} :
  z∈(lawPi p).space ↔ ∀ i,z i∈(p i).space:=
 Fintype.mem_piFinset
def panels (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ):Finset (Panel γ ι):=
 Fintype.piFinset fun _=>zE ι m
def streams (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ):Finset (qY γ ι):=
 Fintype.piFinset fun _=>vu ι m
lemma qfC (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ) :
  (panels γ ι m).card=(zE ι m).card^Fintype.card γ:=by
 simp [panels,Fintype.card_piFinset]
lemma qnM (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ) :
  (panels γ ι m).card=(streams γ ι m).card^2:=by
 simp [qfC,streams,zE,Fintype.card_piFinset,k70,sq]
lemma qbv {y:Panel γ ι} {m:ℕ} :
  y∈panels γ ι m ↔ ∀ i,y i∈zE ι m:=Fintype.mem_piFinset
lemma panels_ne (γ ι:Type) [Fintype γ] [Fintype ι] (m:ℕ) :
  (panels γ ι m).Nonempty:=by
 refine ⟨fun _=>(0,0),qbv.mpr ?_⟩
 intro i
 simp [zE,vu,Finset.mem_Icc,Pi.le_def]
namespace qg
variable (D:qg)
def zC (γ ι:Type) [Fintype γ] [Fintype ι]:Law (Panel γ ι):=
 Law.uniform _ (panels_ne γ ι D.R)
lemma qac {v:Panel γ ι} : v∈(D.zC γ ι).space ↔
  ∀ i,v i∈zE ι D.R:=qbv
lemma entropy (γ ι:Type) [Fintype γ] [Fintype ι] :
  (D.zC γ ι).ent id=Fintype.card γ*log (D.V ι):=by
 rw [zC,Law.qcq,qfC,Nat.cast_pow,log_pow,V]
lemma qjd (γ ι:Type) [Fintype γ] [Fintype ι] :
  (D.zC γ ι).ent id=2*log (streams γ ι D.R).card:=by
 rw [zC,Law.qcq,qnM,Nat.cast_pow,log_pow,Nat.cast_ofNat]
end qg
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {β:Type}
set_option maxHeartbeats 1600000 in
lemma qll (D:qg) (p:Law Ω)
  (F:Ω→ Panel γ ι) (X:Ω→α) (Y:Ω→β)
  (hl:p.jK X (sideA ∘ F)) (hr:p.jK Y (sideB ∘ F)) :
  (first p (D.zC γ ι)).info (sideA ∘ y F) (sideB ∘ y F)≤ p.info X Y:=by
 let v:=D.zC γ ι
 let q:=first p v
 let a:Ω × Panel γ ι→ qY γ ι:=fun z=>sideA z.2
 let b:Ω × Panel γ ι→ qY γ ι:=fun z=>sideB z.2
 let l:=joint a (fun z=>X z.1)
 let r:=joint b (fun z=>Y z.1)
 have h₁:q.jK l (sideA ∘ y F):=by
  intro z hz w hw he
  obtain ⟨ha,he'⟩:=Prod.mk.inj he
  have hx:=hl z.1 ((jm p v).mp hz).1 w.1 ((jm p v).mp hw).1 he'
  change sideA (F z.1)+a z=sideA (F w.1)+a w
  exact congrArg₂ (·+ ·) hx ha
 have h₂:q.jK r (sideB ∘ y F):=by
  intro z hz w hw he
  obtain ⟨hb,he'⟩:=Prod.mk.inj he
  have hx:=hr z.1 ((jm p v).mp hz).1 w.1 ((jm p v).mp hw).1 he'
  change sideB (F z.1)+b z=sideB (F w.1)+b w
  exact congrArg₂ (·+ ·) hx hb
 apply k40 (q.qka h₁ h₂)
 have hs (z) (hz:z∈q.space) (i:γ):=
  Finset.mem_product.mp ((D.qac.mp ((jm p v).mp hz).2) i)
 have ha:q.ent a≤ log (streams γ ι D.R).card:=
  q.qbj (fun z hz=>Fintype.mem_piFinset.mpr fun i=>(hs z hz i).1)
 have hb:q.ent b≤ log (streams γ ι D.R).card:=
  q.qbj (fun z hz=>Fintype.mem_piFinset.mpr fun i=>(hs z hz i).2)
 have hl':q.ent l≤ q.ent a+p.ent X:=
  (q.subadd _ _).trans_eq (congrArg _ (qbi p v X))
 have hr':q.ent r≤ q.ent b+p.ent Y:=
  (q.subadd _ _).trans_eq (congrArg _ (qbi p v Y))
 have he:q.ent (joint l r)=p.ent (joint X Y)+v.ent id:=by
  have h:=p.qev (r:=fun _=>v) (fun _=>v) (joint X Y) (fun _ _=>rfl)
  rw [p.qA] at h
  apply Eq.trans _ h
  apply q.vk
  intro z _ w _
  simp only [joint,l,r,a,b,Prod.mk.injEq]
  exact ⟨fun ⟨⟨ha,hx⟩,hb,hy⟩=>⟨qgl ha hb,hx,hy⟩,
   fun ⟨hv,hx,hy⟩=>⟨⟨congrArg _ hv,hx⟩,congrArg _ hv,hy⟩⟩
 rw [info,info,he,show v.ent id=_ from D.qjd γ ι]
 linarith only [hl',hr',ha,hb]
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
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
lemma vY [Zero α] {z w:γ→α} {i:γ} :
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
set_option maxHeartbeats 1600000 in
lemma qeu [Zero α] (ho:Function.Injective o) (Z:Ω→γ→α) :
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
  ·simp only [Finset.sum_empty,showAt,Finset.notMem_empty,if_false,p.qes]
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
  apply p.vk
  intro z _ w _
  simp only [joint,Prod.mk.injEq,Function.comp_apply,vY]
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
lemma qgk [Zero α] [Zero β] (ho:Function.Injective o) (Z:Ω→γ→α)
  (a:α→β) :
  ∑ i,p.cond (fun z=>a (Z z i)) (before o i ∘ Z)≤ p.ent (fun z i=>a (Z z i)):=by
 rw [←qeu p o ho (fun z i=>a (Z z i))]
 apply Finset.sum_le_sum
 intro i _
 apply p.jE
 intro z _ w _ h
 exact (vY o).mpr fun j hj=>congrArg a ((vY o).mp h j hj)
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
structure je (L:qi K ι) (D:qg) (o:γ→ℕ) where
 table:γ→ Panel γ ι→ jp L D
namespace je
variable (B:je L D o)
def get (i:γ) (z:Panel γ ι):=B.table i (before o i z)
def total (z:Panel γ ι) (t:γ→ K):=∑ i,(B.get i z).earn (z i) (t i)
omit [Fintype γ] in
lemma qjN {z w:Panel γ ι} {i:γ} (h : ∀ j,o j < o i→ z j=w j) :
  B.get i z=B.get i w:=by rw [get,get,(vY o).mpr h]
set_option maxHeartbeats 1600000 in
lemma qlv {A:Menu K} {c:ℝ} (hg:jn A D.L D.δ c) (hA:A.Fits D.L)
  {p:Law Ω} {s:Ω→ K} (hr : ∀ x∈p.space,L.qu D (s x))
  (X:Ω→ Tile ι) (Y:Ω→α) :
  ∃ T:α→ jp L D,
   (∀ x∈p.space,0 < (T (Y x)).cost (X x) (s x)) ∧
   c≤ p.cond X Y/2+p.avg (fun x=>(T (Y x)).earn (X x) (s x))+D.W/D.L +
     (p.cond (fun x=>(X x).1) Y+p.cond (fun x=>(X x).2) Y - p.cond X Y):=by
 have hsub (j:α):(p.given Y j).space⊆p.space:=by
  by_cases hj:j∈p.values Y
  ·rw [p.qaz hj]
   exact Finset.filter_subset _ _
  simp [Law.given,hj]
 choose T ht h using fun j=>jp.qjo hg hA (p:=p.given Y j) (X:=X)
  (fun x hx=>hr x (hsub j hx))
 refine ⟨T,fun x hx=>ht _ x ?_,?_⟩
 ·rw [p.qaz (p.qF Y hx)]
  exact p.qeB _ hx
 have hu:=(p.marginal Y).qbq (fun j _=>h j)
 simp only [info,Law.qP,Law.qQ,Law.vz,Law.qA,p.qje] at hu
 exact k40 hu (by
  rw [p.qca]
  exact k38)
set_option maxHeartbeats 1600000 in
lemma choose {A:Menu K} {c:ℝ} (hg:jn A D.L D.δ c) (hA:A.Fits D.L)
  {p:Law Ω} {s:Ω→γ→ K} (hr : ∀ x∈p.space, ∀ i,L.qu D (s x i))
  (ho:Function.Injective o) (X:Ω→ Panel γ ι) :
  ∃ B:je L D o,
   (∀ x∈p.space, ∀ i,0 < (B.get i (X x)).cost (X x i) (s x i)) ∧
   Fintype.card γ*c≤ p.ent X/2+p.avg (fun x=>B.total (X x) (s x)) +
     Fintype.card γ*(D.W/D.L)+p.info (sideA ∘ X) (sideB ∘ X):=by
 choose T ht h using fun i=>qlv hg hA (p:=p) (fun x hx=>hr x hx i)
  (fun x=>X x i) (before o i ∘ X)
 refine ⟨⟨T⟩,fun x hx i=>ht i x hx,?_⟩
 have hu:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
  Finset.sum_sub_distrib,←Finset.sum_div,qeu p o ho X] at hu
 have h₁:=qgk p o ho X Prod.fst
 have h₂:=qgk p o ho X Prod.snd
 apply hu.trans
 rw [info]
 have hm:joint (sideA ∘ X) (sideB ∘ X)=fun z=>(sideA (X z),sideB (X z)):=rfl
 have he:p.ent (joint (sideA ∘ X) (sideB ∘ X))=p.ent X:=by
  apply p.vk
  intro x _ y _
  rw [hm,Prod.mk.injEq]
  exact ⟨fun ⟨a,b⟩=>qgl a b,fun h'=>by rw [h']; simp⟩
 simp only [total,Law.qdF,get,Function.comp_apply,he]
 exact k1 k38 (sub_le_sub (k1 h₁ h₂) k38)
end je
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
namespace je
variable (B:je L D o)
def law {u:γ→ K} (hu : ∀ i, ‖u i‖ ≤ D.L) (z:Panel γ ι):Law (Panel γ ι):=
 lawPi fun i=>(B.get i z).draw (z i) (hu i)
def jQ (z:qU γ ι) (f:Panel γ ι):=
 ∏ i,(B.get i z.1).weight (z.1 i) (z.2 i - f i)
def response (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι):=
 ∏ i,(B.get i z.1).refWt (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)
def qbS (L:qi K ι) (D:qg) (o:γ→ℕ)
  (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι):=
 ∀ i,L.vs D (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)
lemma qcx (z:qU γ ι) (f:Panel γ ι):0≤ B.jQ z f:=
 Finset.prod_nonneg fun i _=>(B.get i _).vS _ _
lemma qkm (z:qU γ ι) (f:Panel γ ι):B.jQ z f≤1:=
 Finset.prod_le_one (fun i _=>(B.get i _).vS _ _)
  (fun i _=>(B.get i _).qoB _ _)
lemma qmM (t:γ→ K) (b:γ→ Panel γ ι→ Row K) (z:qU γ ι) :
  0≤ B.response t b z:=Finset.prod_nonneg fun i _=>(B.get i _).qfZ _ _ _ _
lemma qmL {t:γ→ K} (ht : ∀ i, ‖t i‖ ≤ D.L) (b:γ→ Panel γ ι→ Row K)
  (F:Finset (qU γ ι)) (h : ∀ z∈F,qbS L D o t b z) :
  ∑ z∈F,B.response t b z≤ exp (Fintype.card γ*(19*D.δ)):=by
 rw [exp_nat_mul]
 unfold response
 apply qfE F o pick _ (exp_pos _).le (fun _ _ _ _ he=>qfG he)
 intro i z _ E hE hp
 let f:=fun w:Tile ι × Tile ι =>
  (B.get i z.1).refWt (t i) (b i (before o i z.1)) w.1 w.2
 have he (w) (hw:w∈E):before o i w.1=before o i z.1:=
  (vY o).mpr (fun j hj=>congrArg Prod.fst (hp w hw j hj))
 refine ⟨f,?_,fun _ _=>(B.get i z.1).qfZ _ _ _ _,?_⟩
 ·intro w hw
  simp only [f,pick,get,he w hw]
 apply (B.get i z.1).qmH (ht i) _
 intro x hx
 obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
 rw [←he w hw]
 exact h w (hE hw) i
lemma qiL {u:γ→ K} {hu : ∀ i, ‖u i‖ ≤ D.L} {z a:Panel γ ι}
  (h:a∈(B.law hu z).space):a∈panels γ ι D.U:=
 qbv.mpr fun i=>(B.get i z).qiN (qeX.mp h i)
set_option maxHeartbeats 1600000 in
lemma qlZ {v a f:Panel γ ι} {t u:γ→ K} (h : ∀ i,Coded D (t i) (u i))
  (hv:v∈(D.zC γ ι).space)
  (ha:a∈(B.law (fun i=>(h i).rep) (f+v)).space)
  (hp : ∀ i,0 < (B.get i (f+v)).cost ((f+v) i) (t i))
  (b:γ→ Panel γ ι→ Row K)
  (hb : ∀ i, ‖L.off (t i) (b i (before o i (f+v))) (f i)‖ ≤ D.S*exp (-500*D.k)) :
  qbS L D o t b (f+v,f+a) ∧
   exp (B.total (f+v) t - (D.zC γ ι).ent id) *
     (B.law (fun i=>(h i).rep) (f+v)).wt a^2 ≤
     B.response t b (f+v,f+a)*(B.jQ (f+v,f+a) f^3)^2:=by
 have hs (i):=(B.get i (f+v)).step (h i) (D.qac.mp hv i)
  (qeX.mp ha i) (hp i) (hb i)
 refine ⟨fun i=>(hs i).1,?_⟩
 have hh:=Finset.prod_le_prod (s:=Finset.univ)
  (fun i _=>k67 (k23 (exp_pos _) (D.Vp ι)).le (k90 _))
  (fun i _=>(hs i).2)
 simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
  Finset.card_univ,Finset.prod_pow] at hh
 simp only [qg.entropy,exp_sub,exp_nat_mul,exp_log (D.Vp ι),total,exp_sum,
  law,lawPi,response,jQ,Pi.add_apply,add_sub_cancel_left]
 exact hh
end je
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
open Law.Noise
variable {L:qi K ι} {D:qg}
namespace qg
lemma qjt (D:qg) (hi:Fintype.card ι≤4) :
  ((zE ι (D.R+2*D.U)).card:ℝ)≤ exp D.δ*D.V ι:=by
 have he:4*(D.U:ℝ)+1≤ D.E:=by
  have h:=D.Uhi
  unfold E
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.wide,D.high]
 have hp:0 < D.E:=exp_pos _
 apply k40 _ (D.expand hi)
 rw [qdm]
 push_cast
 exact k78 (by positivity) (k78 (by positivity) (by linarith) _) _
end qg
namespace jp
variable (B:jp L D)
lemma qlh {y x f:Tile ι} (he : ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U)
  (hp:B.weight y (x-f)^4≠0) :
  y-f∈zE ι (D.R+2*D.U):=by
 have hh:=(B.vS y (x-f)).lt_of_ne fun hz=>hp (by rw [←hz]; norm_num)
 obtain ⟨z,hz,h₀⟩:=L.qeq D (B.test y) hh
 have hu:=va.mp (qi.qeP (B.ready y) hz h₀)
 rw [va,show y-f=(x-f)-(x-y) by abel,qaL]
 push_cast
 exact (norm_sub_le_of_le hu he).trans (by linarith)
set_option maxHeartbeats 1600000 in
lemma fourth (f:Tile ι) (F:Finset (Tile ι × Tile ι))
  (hf : ∀ z∈F, ‖point (z.2-z.1)‖ ≤ (D.R:ℝ)+D.U) :
  ∑ z∈F,B.weight z.1 (z.2-f)^4≤ exp D.δ*D.V ι:=by
 let E:=F.filter fun z=>z.1-f∈zE ι (D.R+2*D.U)
 have he : ∑ z∈E,B.weight z.1 (z.2-f)^4 = ∑ z∈F,B.weight z.1 (z.2-f)^4:=
  Finset.sum_filter_of_ne (fun z hz h=>B.qlh (hf z hz) h)
 let Y:=E.image Prod.fst
 have hc:Y.card≤(zE ι (D.R+2*D.U)).card:=by
  apply Finset.card_le_card_of_injOn (fun y=>y-f)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (Finset.mem_filter.mp hz).2
  exact fun _ _ _ _ h=>k96.mp h
 rw [←he,←Finset.sum_fiberwise_of_maps_to
  (show ∀ z∈E,z.1∈Y from fun z hz=>Finset.mem_image_of_mem Prod.fst hz)]
 apply k40 _ ((Nat.cast_le.mpr hc).trans (D.qjt L.size))
 conv_rhs=>rw [←k68 (Y.card:ℝ),←nsmul_eq_mul,←Finset.sum_const]
 apply Finset.sum_le_sum
 intro y _
 let Z:=E.filter fun z=>z.1=y
 let g:=fun z:Tile ι × Tile ι=>z.2-f
 have hi:InjOn g (Z:Set (Tile ι × Tile ι)):=by
  intro z hz w hw h
  exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
   (k96.mp h)
 apply k40 _ (B.qgO y (Z.image g))
 rw [Finset.sum_image hi]
 exact Finset.sum_le_sum fun z hz=>by rw [(Finset.mem_filter.mp hz).2]
end jp
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
namespace je
variable (B:je L D o)
set_option maxHeartbeats 1600000 in
lemma qkl (f:Panel γ ι) (F:Finset (qU γ ι))
  (h : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U) :
  ∑ z∈F,B.jQ z f^4≤ exp ((D.zC γ ι).ent id+Fintype.card γ*D.δ):=by
 have hp:=D.Vp ι
 have he:exp ((D.zC γ ι).ent id+Fintype.card γ*D.δ) =
   (exp D.δ*D.V ι)^Fintype.card γ:=by
  rw [D.entropy,k0,exp_add,exp_nat_mul,exp_nat_mul,exp_log hp,k70]
 rw [he]
 simp only [jQ,←Finset.prod_pow]
 apply qfE F o pick _ (by positivity) (fun _ _ _ _ he'=>qfG he')
 intro i z _ E hE hx
 let g:=fun w:Tile ι × Tile ι=>(B.get i z.1).weight w.1 (w.2-f i)^4
 refine ⟨g,?_,fun _ _=>k82 ((B.get i z.1).vS _ _) _,?_⟩
 ·intro w hw
  rw [B.qjN (z:=w.1) (w:=z.1) (fun j hj=>congrArg Prod.fst (hx w hw j hj))]
  rfl
 apply (B.get i z.1).fourth (f i)
 intro v hv
 obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
 exact h w (hE hw) i
def clipped (N:ℕ) (z:qU γ ι) (f:Panel γ ι):=
 max (exp (-(N:ℝ))) (B.jQ z f)
lemma qhU (N:ℕ) (z:qU γ ι) (f:Panel γ ι) :
  exp (-(N:ℝ))≤ B.clipped N z f∧B.clipped N z f≤ exp (-(N:ℝ))*exp N:=by
 rw [←exp_add,neg_add_cancel,exp_zero]
 exact ⟨k31 _ _,max_le (exp_le_one_iff.mpr (by simp)) (B.qkm _ _)⟩
set_option maxHeartbeats 1600000 in
lemma qhS (f:Panel γ ι) (F:Finset (qU γ ι))
  (h : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
  {N:ℕ} (hN:(F.card:ℝ)≤ exp N) :
  ∑ z∈F,B.clipped N z f^4 ≤
   exp ((D.zC γ ι).ent id+(1+Fintype.card γ*D.δ)):=by
 have hs (z:qU γ ι):B.clipped N z f^4 ≤
   exp (-(N:ℝ))^4+B.jQ z f^4:=by
  unfold clipped
  rcases max_choice (exp (-(N:ℝ))) (B.jQ z f) with he|he <;> rw [he] <;>
   linarith only [k82 (B.qcx z f) 4,k82 (exp_pos (-(N:ℝ))).le 4]
 have hc:(F.card:ℝ)*exp (-(N:ℝ))^4≤1:=by
  apply k40 (k62 hN (by positivity))
  rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) N]
 apply k40 (Finset.sum_le_sum fun z _=>hs z)
 rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
 apply k40 (k1 hc (B.qkl f F h))
 rw [show ∀ x y:ℝ,x+(1+y)=1+(x+y) by intros; ring,exp_add 1]
 have hu:=one_le_exp_iff.mpr (k5 ((D.zC γ ι).qjc id)
  (k67 (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le))
 nlinarith only [hu,Real.exp_one_gt_d9]
end je
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
open qc
variable {β:Type} {p:Law qe} {f:ℂ→ qY γ ι} {t:qc→γ→ K} {V:qe→β}
def paired (f:ℂ→ qY γ ι) (a:qr):Panel γ ι:=
 fun i=>(f a.1 i,f a.2 i)
def fine (f:ℂ→ qY γ ι) (x:qe):=paired f (left x)
structure Trial (L:qi K ι) (D:qg) (o:γ→ℕ) (p:Law qe)
  (f:ℂ→ qY γ ι) (t:qc→γ→ K) (V:qe→β):Prop where
 ordered:Function.Injective o
 regular : ∀ x∈p.space, ∀ i,L.qu D (t (ofPair x) i)
 code : ∀ x∈p.space, ∀ z∈p.space,V x=V z →
  ∀ i, ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*D.k)
 motion : ∀ x∈p.space, ∀ z∈p.space,ofPair x=ofPair z →
  ∀ i,(∀ j,o j < o i → ‖point (fine f x j - fine f z j)‖ ≤ 2*D.R) →
   ‖normal (t (ofPair x) i) (L.center (fine f x i - fine f z i))‖ ≤ exp (5*D.k)
namespace Trial
variable (h:Trial L D o p f t V)
include h
lemma qda :
  ∃ u:β→γ→ K,(∀ j i, ‖u j i‖ ≤ D.L) ∧
   ∀ z∈p.space, ∀ i,Coded D (t (ofPair z) i) (u (V z) i):=by
 have he (j:β) : ∃ u:γ→ K,(∀ i, ‖u i‖ ≤ D.L) ∧
   ∀ z∈p.space,V z=j → ∀ i,Coded D (t (ofPair z) i) (u i):=by
  by_cases hj:j∈p.values V
  ·obtain ⟨x,hx,rfl⟩:=p.qC.mp hj
   exact ⟨t (ofPair x),fun i=>(h.regular x hx i).norm,fun z hz he i =>
     ⟨(h.regular _ hz i).norm,(h.regular _ hx i).norm,h.code _ hz _ hx he i⟩⟩
  exact ⟨0,fun i=>by rw [Pi.zero_apply,norm_zero]; exact (exp_pos _).le,
   fun z hz he=>False.elim (hj (p.qC.mpr ⟨z,hz,he⟩))⟩
 choose u hu he' using he
 exact ⟨u,hu,fun z hz=>he' _ z hz rfl⟩
set_option maxHeartbeats 1600000 in
lemma predict :
  ∃ b:qc→γ→ Panel γ ι→ Row K,
   ∀ z∈(first p (D.zC γ ι)).space, ∀ i,
   ‖L.off (t (ofPair z.1) i) (b (ofPair z.1) i (before o i (y (fine f) z)))
     (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k):=by
 let q:=first p (D.zC γ ι)
 let obs:=fun (i:γ) (z:qe × Panel γ ι)=>before o i (y (fine f) z)
 have aux (g:qc) (i:γ) (a:Panel γ ι) : ∃ b:Row K,
   ∀ z∈q.space,ofPair z.1=g→ obs i z=a →
   ‖L.off (t (ofPair z.1) i) b (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k):=by
  let P:=fun z:qe × Panel γ ι =>
   z∈q.space∧ofPair z.1=g∧obs i z=a
  by_cases hv : ∃ w,P w
  ·obtain ⟨w,hw,rfl,rfl⟩:=hv
   obtain ⟨hw,hv⟩:=(jm p (D.zC γ ι)).mp hw
   refine ⟨normal (t (ofPair w.1) i) (L.center (fine f w.1 i)),?_⟩
   intro z hz he hu
   obtain ⟨hz,hv'⟩:=(jm p (D.zC γ ι)).mp hz
   rw [qi.off,←he,←map_sub,←L.qdU]
   apply k40 (h.motion _ hz _ hw he i _) Coded.small
   intro j hj
   have hh:fine f z.1 j+z.2 j=fine f w.1 j+w.2 j:=
     (vY o).mp hu j hj
   rw [show fine f z.1 j - fine f w.1 j=w.2 j - z.2 j by
     apply sub_eq_sub_iff_add_eq_add.mpr; rw [hh,k0],qaL,two_mul]
   exact norm_sub_le_of_le (va.mp (D.qac.mp hv j))
     (va.mp (D.qac.mp hv' j))
  exact ⟨0,fun z hz hg ha=>False.elim (hv ⟨z,hz,hg,ha⟩)⟩
 choose b hb using aux
 exact ⟨b,fun z hz i=>hb _ _ _ z hz rfl rfl⟩
end Trial
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
open qc
variable {β:Type} {p:Law qe} {f:ℂ→ qY γ ι} {t:qc→γ→ K} {V:qe→β}
namespace Trial
variable (h:Trial L D o p f t V)
def qak (D:qg) (p:Law qe) (f:ℂ→ qY γ ι) (N:ℕ):=
 ∀ F:Finset (qU γ ι),
  (∀ z∈F, ∃ x∈p.space, ∃ v∈panels γ ι D.R, ∃ a∈panels γ ι D.U,
   z=(fine f x+v,fine f x+a))→(F.card:ℝ)≤ exp N
lemma qhd (B:je L D o) (P:Finset ℂ) (F:Finset (qU γ ι))
  {N:ℕ} (hN:(F.card:ℝ)≤ exp N)
  (hh : ∀ z∈F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
  (f:ℂ→ qY γ ι) :
  ∑ z∈F,fourth P (fun a=>B.clipped N z (paired f a)) ≤
   P.card^2*exp ((D.zC γ ι).ent id+(1+Fintype.card γ*D.δ)):=by
 simp only [fourth]
 rw [Finset.sum_comm]
 have hh':=Finset.sum_le_card_nsmul (P ×ˢ P) _ _
  (fun a _=>B.qhS (paired f a) F hh hN)
 rwa [Finset.card_product,nsmul_eq_mul,Nat.cast_mul,←sq] at hh'
include h
lemma lower {A:Menu K} {c:ℝ} (hg:jn A D.L D.δ c) (hA:A.Fits D.L) :
  ∃ B:je L D o,
   (∀ z∈(first p (D.zC γ ι)).space, ∀ i,
     0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) ∧
   Fintype.card γ*c ≤
     (first p (D.zC γ ι)).ent (y (fine f))/2 +
     (first p (D.zC γ ι)).avg (fun z=>B.total (y (fine f) z) (t (ofPair z.1))) +
     Fintype.card γ*(D.W/D.L)+p.info Scale.qv.source Scale.qv.target:=by
 obtain ⟨B,h₁,h₂⟩:=je.choose hg hA (p:=first p (D.zC γ ι))
  (s:=fun z=>t (ofPair z.1))
  (fun z hz=>h.regular _ ((jm _ _).mp hz).1) h.ordered (y (fine f))
 refine ⟨B,h₁,h₂.trans (k1 k38 ?_)⟩
 exact qll D p (fine f) _ _ (fun _ _ _ _ he=>congrArg f he)
  (fun _ _ _ _ he=>congrArg f he)
set_option maxHeartbeats 1600000 in
lemma upper {P:Finset ℂ} {H C d:ℝ} {N:ℕ}
  (hC:qn C) (hc:0 < C) (hh:2≤ H) (hn:0 < P.card)
  (hz:p.space⊆qc.all P) (ha : ∀ x∈p.space,qD P H (ofPair x))
  (hn':exp (6*(N:ℝ))≤ H) (hN:qak D p f N)
  {α:Type} (J:qe→α)
  (hd:(first p (D.zC γ ι)).cond (y (fine f)) (fun z=>J z.1) ≤
   p.cond (fine f) (joint J V)+d)
  (B:je L D o) (hB : ∀ z∈(first p (D.zC γ ι)).space, ∀ i,
     0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) :
  (first p (D.zC γ ι)).ent (y (fine f))/2 +
     (first p (D.zC γ ι)).avg (fun z=>B.total (y (fine f) z) (t (ofPair z.1))) ≤
   loss P.card N C (p.ent id)+Fintype.card γ*(19*D.δ)+d/2 +
     3*(1+Fintype.card γ*D.δ)/2:=by
 obtain ⟨u,hu,hc'⟩:=h.qda
 obtain ⟨b,hb⟩:=h.predict
 let Q:=fun j=>B.law (hu j)
 let v:=D.zC γ ι
 let F:=fine f
 let r:=second p F v Q V
 let s:=fun z=>B.total (y F z) (t (ofPair z.1))
 let R:=fun z g=>B.response (t g) (b g) z
 have step (z) (h':z∈r.space) :
   je.qbS L D o (t (ofPair z.1.1)) (b (ofPair z.1.1)) (out F z) ∧
   exp (s z.1 - v.ent id)*(kernel F Q V z.1).wt z.2^2 ≤
     R (out F z) (ofPair z.1.1)*(B.jQ (out F z) (F z.1.1)^3)^2:=by
  obtain ⟨hy,hk⟩:=(qaH p F v Q V).mp h'
  obtain ⟨hx,hv⟩:=(jm p v).mp hy
  exact B.qlZ (hc' _ hx) hv hk (hB _ hy) _ (hb _ hy)
 apply hC.qkk (N:=N) (V:=V) (J:=J) (s:=s) (Q:=Q) (R:=R)
  (u:=fun z a=>B.clipped N z (paired f a)) hc hh hn hz ha hn' (exp_pos (-(N:ℝ))) hd
 ·exact fun _ _ _ _=>B.qhU _ _ _
 ·apply qhd B P _ (hN _ ?_) _ f
  ·intro z hz'
   obtain ⟨w,hw,rfl⟩:=r.qC.mp hz'
   obtain ⟨hy,hk⟩:=(qaH p F v Q V).mp hw
   obtain ⟨hx,hv⟩:=(jm p v).mp hy
   exact ⟨_,hx,_,hv,_,B.qiL (hu:=hu (V w.1.1)) (z:=y F w.1) hk,rfl⟩
  intro z hz' i
  obtain ⟨w,hw,rfl⟩:=r.qC.mp hz'
  exact ((step w hw).1 i).1
 ·intro g hg
  obtain ⟨x,hx,rfl⟩:=p.qC.mp hg
  apply B.qmL (fun i=>(h.regular x hx i).norm)
  intro z hz'
  obtain ⟨w,hw,he,rfl⟩:=r.qV.mp hz'
  rw [←he]
  exact (step w hw).1
 ·intro z hz'
  apply (step z hz').2.trans
  exact k61
   (k78 (k82 (B.qcx _ _) _)
     (k78 (B.qcx _ _) (k32 _ _) _) _)
   (B.qmM _ _ _)
end Trial
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
lemma qkh (F:Finset ℤ) {r:ℝ} (hr:0≤ r)
  (h : ∀ a∈F, ∀ b∈F,(a:ℝ)-b≤ r):(F.card:ℝ)≤ r+1:=by
 rcases F.eq_empty_or_nonempty with rfl|hn
 ·rw [Finset.card_empty,Nat.cast_zero]; linarith
 obtain ⟨a,ha,h₁⟩:=F.exists_min_image id hn
 obtain ⟨b,hb,h₂⟩:=F.exists_max_image id hn
 have hs:F⊆Finset.Icc a b:=fun x hx=>Finset.mem_Icc.mpr ⟨h₁ x hx,h₂ x hx⟩
 apply k40 (Nat.cast_le.mpr (Finset.card_le_card hs))
 have he:(((Finset.Icc a b).card:ℤ):ℝ)=((b+1-a:ℤ):ℝ):=
  congrArg (Int.cast:ℤ→ℝ) (Int.card_Icc_of_le a b ((h₁ _ hb).trans (by simp)))
 push_cast at he
 linarith only [he,h b hb a ha]
lemma qkJ (F:Finset α) (p:α→ι→ℤ) (hi:Function.Injective p)
  {r:ℝ} (hr:0≤ r)
  (h : ∀ x∈F, ∀ y∈F, ∀ i,(p x i:ℝ)-p y i≤ r) :
  (F.card:ℝ)≤(r+1)^Fintype.card ι:=by
 let S:=fun i=>F.image fun z=>p z i
 have hc:F.card≤(Fintype.piFinset S).card:=
  Finset.card_le_card_of_injOn p
   (fun _ hz=>Fintype.mem_piFinset.mpr fun _=>Finset.mem_image_of_mem _ hz) hi.injOn
 apply k40 (Nat.cast_le.mpr hc)
 rw [Fintype.card_piFinset,Nat.cast_prod,←Finset.card_univ,←Finset.prod_const]
 apply Finset.prod_le_prod (fun _ _=>Nat.cast_nonneg _)
 intro i _
 apply qkh _ hr
 intro a ha b hb
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
 obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
 exact h _ hx _ hy i
def qR (γ ι:Type) [Fintype γ] [Fintype ι]:=Fintype.card γ*(2*Fintype.card ι)
def flatten (z:Panel γ ι) (i:γ × (ι ⊕ ι)):ℤ:=
 Sum.elim (z i.1).1 (z i.1).2 i.2
omit [Fintype γ] [Fintype ι] in
lemma qjD:Function.Injective (flatten (γ:=γ) (ι:=ι)):=by
 intro z w h
 exact funext fun i=>Prod.ext (funext fun j=>congrFun h (i,.inl j))
  (funext fun j=>congrFun h (i,.inr j))
lemma qfB {F:Finset (Panel γ ι)} {r:ℝ} (hr:0≤ r)
  (h : ∀ x∈F, ∀ y∈F, ∀ i, ‖point (x i - y i)‖ ≤ r) :
  (F.card:ℝ)≤(r+1)^qR γ ι:=by
 rw [show qR γ ι=Fintype.card (γ × (ι ⊕ ι)) by
  rw [qR,Fintype.card_prod,Fintype.card_sum,two_mul]]
 apply qkJ F _ qjD hr
 rintro x hx y hy ⟨i,j|j⟩
 ·have hu:=(norm_le_pi_norm (value (x i - y i).1) j).trans
   ((norm_fst_le (point (x i - y i))).trans (h x hx y hy i))
  simp only [Real.norm_eq_abs,value,Prod.fst_sub,Pi.sub_apply,Int.cast_sub] at hu
  exact (k26 _).trans hu
 have hu:=(norm_le_pi_norm (value (x i - y i).2) j).trans
  ((norm_snd_le (point (x i - y i))).trans (h x hx y hy i))
 simp only [Real.norm_eq_abs,value,Prod.snd_sub,Pi.sub_apply,Int.cast_sub] at hu
 exact (k26 _).trans hu
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {Ω γ α:Type}
open Law.Noise
variable [Fintype γ]
lemma qeS {v w f g:Tile ι} {m:ℕ}
  (hv:v∈zE ι m) (hw:w∈zE ι m)
  {r:ℝ} (h : ‖point (f-g)‖ ≤ r) :
  ‖point ((f+v)-(g+w))‖ ≤ r+2*m:=by
 rw [add_sub_add_comm,qfH,qaL v w,two_mul]
 exact (norm_add_le _ _).trans (k1 h
  (norm_sub_le_of_le (va.mp hv) (va.mp hw)))
namespace qg
variable (D:qg)
lemma budget :
  exp D.w+1+2*(D.R:ℝ)+1≤ exp (D.w+D.δ):=by
 have hr:=D.Rhi
 have h:2*(D.R:ℝ)+2≤ exp D.w*D.δ:=by
  rw [δ,←exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.wide,D.high]
 rw [exp_add]
 linarith only [h,k61 (k6 D.δ) (exp_pos D.w).le]
lemma qkn {p:Law Ω} {X:Ω→ Panel γ ι} {J:Ω→α}
  (h : ∀ x∈p.space, ∀ z∈p.space,J x=J z →
   ∀ i, ‖point (X x i - X z i)‖ ≤ exp D.w+1) :
  (first p (D.zC γ ι)).cond (y X) (fun z=>J z.1) ≤
   qR γ ι*(D.w+D.δ):=by
 let q:=first p (D.zC γ ι)
 apply k40 (q.qdY (exp_pos (qR γ ι*(D.w+D.δ))) _) (log_exp _).le
 intro j _
 rw [exp_nat_mul]
 apply k40 _ (k78 (by positivity) D.budget _)
 apply qfB (by positivity)
 intro a ha b hb i
 obtain ⟨x,hx,ex,rfl⟩:=q.qV.mp ha
 obtain ⟨z,hz,ez,rfl⟩:=q.qV.mp hb
 obtain ⟨hx,hv⟩:=(jm p (D.zC γ ι)).mp hx
 obtain ⟨hz,hw⟩:=(jm p (D.zC γ ι)).mp hz
 exact qeS (D.qac.mp hv i) (D.qac.mp hw i)
  (h _ hx _ hz (ex.trans ez.symm) i)
lemma U_le:D.U≤ D.R:=
 Nat.ceil_mono (exp_le_exp.mpr (by linarith [D.wp]))
lemma qhu {M:ℝ} (hm:D.w≤ M) :
  exp M+1+2*(D.R:ℝ)+1≤ exp (M+200):=by
 have hr:=D.Rhi
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_left (show 0≤ M by linarith [D.wp])]
 simp only [max_eq_left (show 100+(D.w/2+1)≤ M+1 by linarith [D.high,D.wide])]
 rw [max_eq_left (by linarith [D.wp])]
 linarith
end qg
set_option maxHeartbeats 1600000 in
lemma qhA {D:qg} {p:Law qe}
  {f:ℂ→ qY γ ι} {M:ℝ} {N:ℕ} (hm:D.w≤ M)
  (hh : ∀ x∈p.space, ∀ z∈p.space, ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp M+1)
  (hN:2*qR γ ι*(M+200)≤(N:ℝ)):Trial.qak D p f N:=by
 intro F hF
 have count (g:qU γ ι→ Panel γ ι) (m:ℕ) (h:m≤ D.R)
   (hg : ∀ z∈F, ∃ x∈p.space, ∃ v∈panels γ ι m,g z=fine f x+v) :
   ((F.image g).card:ℝ)≤ exp (qR γ ι*(M+200)):=by
  rw [exp_nat_mul]
  apply k40 _ (k78 (by positivity) (D.qhu hm) _)
  apply qfB (by positivity)
  intro u hu v hv i
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨a,ha,u,hu,eu⟩:=hg _ hz
  obtain ⟨b,hb,v,hv,ev⟩:=hg _ hw
  rw [eu,ev]
  apply k40 (qeS (qbv.mp hu i) (qbv.mp hv i) (hh a ha b hb i))
  gcongr
 have h₁:=count Prod.fst D.R k38 (by
  intro z hz
  obtain ⟨x,hx,v,hv,a,_,rfl⟩:=hF _ hz
  exact ⟨_,hx,_,hv,rfl⟩)
 have h₂:=count Prod.snd D.U D.U_le (by
  intro z hz
  obtain ⟨x,hx,v,_,a,ha,rfl⟩:=hF _ hz
  exact ⟨_,hx,_,ha,rfl⟩)
 have hs:F⊆F.image Prod.fst ×ˢ F.image Prod.snd:=fun z hz =>
  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
 apply k40 (Nat.cast_le.mpr (Finset.card_le_card hs))
 rw [Finset.card_product,Nat.cast_mul]
 apply k40 (k60 h₁ h₂ (by positivity) (by positivity))
 rw [←exp_add,exp_le_exp]
 linarith
end qa.qb
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qb
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
open Law
variable {γ α:Type}
open Law.Noise
variable [Fintype γ]
variable {L:qi K ι} {D:qg} {o:γ→ℕ}
open qc
variable {β:Type} {p:Law qe} {f:ℂ→ qY γ ι} {t:qc→γ→ K} {V:qe→β}
namespace Trial
variable (h:Trial L D o p f t V)
include h in
set_option maxHeartbeats 1600000 in
lemma bound {A:Menu K} {c:ℝ} (hg:jn A D.L D.δ c) (hA:A.Fits D.L)
  {P:Finset ℂ} {H C:ℝ} {N:ℕ}
  (hC:qn C) (hc:0 < C) (hh:2≤ H) (hn:0 < P.card)
  (hz:p.space⊆qc.all P) (ha : ∀ x∈p.space,qD P H (ofPair x))
  (hn':exp (6*(N:ℝ))≤ H) (hN:qak D p f N)
  {α:Type} (J:qe→α)
  (hJ : ∀ x∈p.space, ∀ z∈p.space,J x=J z →
   ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp D.w+1)
  (hd:qR γ ι*D.w - 1≤ p.cond (fine f) (joint J V)) :
  Fintype.card γ*(c - (30*D.δ+D.W/D.L)) ≤
   loss P.card N C (p.ent id)+p.info Scale.qv.source Scale.qv.target+2:=by
 obtain ⟨B,hB,hl⟩:=h.lower hg hA
 have hu:=h.upper hC hc hh hn hz ha hn' hN J (d:=1+qR γ ι*D.δ)
  ((D.qkn hJ).trans (by linarith only [hd])) B hB
 have hn'':(qR γ ι:ℝ)≤ Fintype.card γ*8:=by
  rw [qR,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  gcongr
  exact_mod_cast (show 2*Fintype.card ι≤8 by have:=L.size; omega)
 linarith only [hl,hu,k62 hn'' D.dp.le,
  k67 (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le]
end Trial
end qa.qb
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {A:Finset qc}
def Large.widths (h:Large n q C):qg where
 k:=level q 10
 w:=level q 30
 high:=by linarith [h.tall (show (1:ℝ)≤10 by norm_num)]
 wide:=by linarith [h.step (show (10:ℝ)+1≤30 by norm_num),qz q 10]
def GapAt (K:Type) [RCLike K] (q:ℝ):=
 ∃ A:Menu K,A.Fits (exp (level q 10)) ∧
  jn A (exp (level q 10)) (exp (-level q 10))
   (1/q+(30*exp (-level q 10)+exp (-(level q 10/2))))
lemma qbm [Fact qa.jL] (K:Type) [RCLike K] : ∀ᶠ q in atTop,GapAt K q:=by
 obtain ⟨c,hc,h⟩:=qkC K
 have hk:Tendsto (fun q=>level q 10) atTop atTop:=
  tendsto_exp_atTop.comp (((tendsto_id:Tendsto (id:ℝ→ℝ) atTop atTop).const_mul_atTop
   (show (0:ℝ) < 10 by norm_num)).atTop_div_const (by norm_num:(0:ℝ)<10000))
 have he:Tendsto (fun q=>1/q+(30*exp (-level q 10)+exp (-(level q 10/2))))
   atTop (𝓝 0):=by
  simpa only [Function.comp_apply,k74,k73,k9] using
   (tendsto_inv_atTop_zero (𝕜:=ℝ)).add
     (((tendsto_exp_neg_atTop_nhds_zero.comp hk).const_mul 30).add
      (tendsto_exp_neg_atTop_nhds_zero.comp (hk.atTop_div_const (by norm_num:(0:ℝ)<2))))
 filter_upwards [hk.eventually h,he.eventually (gt_mem_nhds hc)] with q hq hq'
 obtain ⟨A,hA,hA'⟩:=hq
 exact ⟨A,hA,fun B=>hq'.le.trans (hA' B)⟩
lemma GapAt.get (g:GapAt K q) (h:Large n q C) :
  ∃ A:Menu K,A.Fits h.widths.L ∧
   jn A h.widths.L h.widths.δ (1/q+(30*h.widths.δ+h.widths.W/h.widths.L)):=by
 have he:h.widths.W/h.widths.L=exp (-(level q 10/2)):=by
  rw [qg.W,qg.L,←exp_sub]
  change exp (level q 10/2-level q 10)=_
  congr 1; ring
 rw [he]
 exact g
def binLimit (q:ℝ):=⌈exp (2*q)⌉₊
set_option maxHeartbeats 1600000 in
lemma Large.qdL (h:Large n q C):Cap (binLimit q) (2*q+1):=
 (Cap.unit _).ceil (by linarith [h.ge])
lemma Large.qkx (h:Large n q C):exp (6*(binLimit q:ℝ))≤ middle q:=by
 have:=h.qdL
 rw [middle,exp_le_exp]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.size]
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ} {γ ι:Type} [Fintype γ] [Fintype ι]
lemma Large.qkA (h:Large n q C) {r:ℝ} (hr:r≤ level q 2300)
  (hd:(qR γ ι:ℝ)≤ level q 2) :
  2*qR γ ι*(3*r+200)≤(binLimit q:ℝ):=by
 apply k40 _ (Nat.le_ceil _)
 apply k40 (k61 (k2
  (k61 hr (by norm_num:(0:ℝ)≤3)) 200) (by positivity))
 have hc:Cap (qR γ ι) (2*q/10000):=⟨Nat.cast_nonneg _,hd⟩
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [h.ge])]
 linarith [h.size]
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ:Type} [Fintype γ]
def jX (t:qc→γ→ K) (x:qe) (i:γ × Bool):=
 if i.2 then RCLike.re (t (ofPair x) i.1) else RCLike.im (t (ofPair x) i.1)
def qbI (q:ℝ) (t:qc→γ→ K):=
 Mesh.bin (level q 20) 0 ∘ jX t
omit [Fintype γ] in
lemma qdX (t:qc→γ→ K) (x:qe) (i:γ × Bool) :
  |jX t x i| ≤ ‖t (ofPair x) i.1‖:=by
 unfold jX
 split
 ·exact RCLike.abs_re_le_norm _
 exact RCLike.abs_im_le_norm _
omit [Fintype γ] in
set_option maxHeartbeats 1600000 in
lemma qhX (h:Large n q C) {t:qc→γ→ K} {x z:qe}
  (he:qbI q t x=qbI q t z) (i:γ) :
  ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*level q 10):=by
 have hb (j:Bool):=Mesh.vN (u:=jX t x) (v:=jX t z)
  (t:=level q 20) (a:=0) he (i,j)
 let w:=t (ofPair x) i - t (ofPair z) i
 have hr : |RCLike.re w| ≤ exp (-level q 20):=by
  rw [exp_neg,←k74,k30 (exp_pos _),k56]
  simpa [w,jX,map_sub] using hb true
 have hi : |RCLike.im w| ≤ exp (-level q 20):=by
  rw [exp_neg,←k74,k30 (exp_pos _),k56]
  simpa [w,jX,map_sub] using hb false
 have hu : ‖w‖ ≤ 2*exp (-level q 20):=by
  have h₁:=k78 (abs_nonneg _) hr 2
  have h₂:=k78 (abs_nonneg _) hi 2
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁,h₂,RCLike.norm_sq_eq_def (z:=w),k90 (exp (-level q 20)),
   norm_nonneg w,exp_pos (-level q 20)]
 apply hu.trans
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [h.step (show (10:ℝ)+1≤20 by norm_num),h.tall (show (1:ℝ)≤10 by norm_num)]
set_option maxHeartbeats 1600000 in
lemma qhY (h:Large n q C) (hd:(Fintype.card γ:ℝ)≤ level q 2)
  {p:Law qe} {t:qc→γ→ K}
  (ht : ∀ x∈p.space, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
  p.ent (qbI q t)≤ level q 40:=by
 have hb (x) (hx:x∈p.space) (z) (hz:z∈p.space) (i:γ × Bool) :
   exp (level q 20) * |jX t x i - jX t z i| ≤ exp (level q 21):=by
  refine (k61 ((abs_sub _ _).trans
   (k1 ((qdX t x i).trans (ht _ hx _))
     ((qdX t z i).trans (ht _ hz _)))) (exp_pos _).le).trans ?_
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_self]
  linarith [h.jH (show (10:ℝ)≤20 by norm_num),
   h.step (show (20:ℝ)+1≤21 by norm_num),h.tall (show (1:ℝ)≤20 by norm_num)]
 apply k40 (Mesh.bound (qz q 21).le hb 0)
 rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
 have hc:Cap (Fintype.card γ) (2*q/10000):=⟨Nat.cast_nonneg _,hd⟩
 unfold level
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith [h.size])]
 linarith [h.size]
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {γ ι:Type} [Fintype γ] [Fintype ι]
variable {X:Type} (e:γ × ι ≃ X)
def rowAt (x:X→ℝ) (i:γ):Coord ι:=fun j=>x (e (i,j))
def tags (z:ℂ→ X→ℝ) (s b:ℝ) (a:ℂ):qb.qY γ ι:=
 fun i j=>Mesh.bin s b (z a) (e (i,j))
def joined (z:ℂ→ X→ℝ) (x:qe):=
 Sum.elim (z (qv.source x)) (z (qv.target x))
omit [Fintype γ] [Fintype ι] in
lemma qnQ {z:ℂ→ X→ℝ} {s b:ℝ} {x y:qe} :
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
lemma qgt (z:ℂ→ X→ℝ) (s b:ℝ) (x y:ℂ) (i:γ) :
  ‖value (tags e z s b x i - tags e z s b y i) -
   rowAt e (exp s • (z x - z y)) i‖ ≤ 1:=by
 apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
 intro j
 let k:=e (i,j)
 simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le,value,Int.cast_sub,tags,rowAt,
  Mesh.bin,Pi.smul_apply,k86]
 constructor <;> linarith only [Int.floor_le (exp s*z x k+b),Int.floor_le (exp s*z y k+b),
  Int.lt_floor_add_one (exp s*z x k+b),Int.lt_floor_add_one (exp s*z y k+b)]
omit [Fintype γ] in
lemma qlJ (z:ℂ→ X→ℝ) (s b:ℝ) (x y:qe) (i:γ) :
  ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i) -
   (rowAt e (exp s • (z (qv.source x) - z (qv.source y))) i,
    rowAt e (exp s • (z (qv.target x) - z (qv.target y))) i)‖ ≤ 1:=by
 rw [Prod.norm_def,max_le_iff]
 exact ⟨qgt e z s b _ _ _,qgt e z s b _ _ _⟩
omit [Fintype γ] in
lemma qgs {z:ℂ→ X→ℝ} {s b r:ℝ} {x y:qe}
  (hr:0≤ r) (hh : ∀ k,exp s * |joined z x k - joined z y k| ≤ r) (i:γ) :
  ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i)‖ ≤ r+1:=by
 rw [Prod.norm_def,max_le_iff]
 constructor <;> apply (pi_norm_le_iff_of_nonneg (by linarith:0≤ r+1)).mpr
 ·intro j
  rw [Real.norm_eq_abs]
  exact (Mesh.gap (joined z x) (joined z y) (.inl (e (i,j))) s b).trans
   (k2 (hh _) 1)
 intro j
 rw [Real.norm_eq_abs]
 exact (Mesh.gap (joined z x) (joined z y) (.inr (e (i,j))) s b).trans
  (k2 (hh _) 1)
end qa.Scale
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {K:Type} [RCLike K] {β:Type} [Fintype β]
namespace qy
structure jc (K β:Type) [RCLike K] [Fintype β] where
 map:Coord β ≃ₗ[ℝ] K
 vol:MeasurePreserving map
 up : ∀ x, ‖map x‖ ≤ 2*‖x‖
 lo : ∀ x, ‖x‖ ≤ ‖map x‖
 size:Fintype.card β≤2
namespace jc
variable (a:jc K β)
def double:Coord (β ⊕ β) ≃ₗ[ℝ] Row K:=
 (LinearEquiv.sumPiEquivProdPi ℝ β β (fun _=>ℝ)).trans (a.map.prodCongr a.map)
lemma qiK (x:Coord (β ⊕ β)) :
  a.double x=(a.map (x ∘ Sum.inl),a.map (x ∘ Sum.inr)):=rfl
lemma qbe:MeasurePreserving a.double:=
 (a.vol.prod a.vol).comp (volume_measurePreserving_sumPiEquivProdPi (fun _:β ⊕ β=>ℝ))
lemma qcj (x:Coord (β ⊕ β)) : ‖a.double x‖ ≤ 2*‖x‖:=by
 have hh (e:β→β ⊕ β) : ‖x ∘ e‖ ≤ ‖x‖:=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i=>norm_le_pi_norm x (e i)
 rw [qiK,Prod.norm_def]
 exact max_le ((a.up _).trans (k61 (hh _) (by norm_num)))
  ((a.up _).trans (k61 (hh _) (by norm_num)))
lemma qbd (x:Coord (β ⊕ β)) : ‖x‖ ≤ ‖a.double x‖:=by
 apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
 rintro (j|j)
 ·exact (norm_le_pi_norm (x ∘ Sum.inl) j).trans ((a.lo _).trans (norm_fst_le (a.double x)))
 exact (norm_le_pi_norm (x ∘ Sum.inr) j).trans ((a.lo _).trans (norm_snd_le (a.double x)))
end jc
def axisR:jc ℝ Unit where
 map:=LinearEquiv.piUnique ℝ (fun _=>ℝ)
 vol:=volume_preserving_piUnique (fun _:Unit=>ℝ)
 up x:=(norm_le_pi_norm x default).trans (by linarith [norm_nonneg x])
 lo x:=(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _=>k38
 size:=by simp
def qgq:Bool ≃ Unit ⊕ Unit where
 toFun b:=if b then Sum.inl () else Sum.inr ()
 invFun:=Sum.elim (fun _=>true) (fun _=>false)
 left_inv b:=by cases b <;> rfl
 right_inv s:=by cases s <;> rfl
def zG0:Coord Bool ≃ₗ[ℝ] Row ℝ:=
 (LinearEquiv.piCongrLeft ℝ (fun _=>ℝ) qgq).trans axisR.double
lemma qfA:MeasurePreserving zG0:=
 axisR.qbe.comp (volume_measurePreserving_piCongrLeft (fun _=>ℝ) qgq)
lemma zG1 (x:Coord Bool):zG0 x=(x true,x false):=rfl
lemma zG4 (x:Coord Bool) : ‖zG0 x‖ = ‖x‖:=by
 rw [zG1,Prod.norm_def]
 apply k29 (max_le (norm_le_pi_norm x true) (norm_le_pi_norm x false))
 apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
 intro i
 cases i
 ·exact k32 _ _
 exact k31 _ _
set_option maxHeartbeats 1600000 in
def axisC:jc ℂ Bool where
 map:=zG0.trans Complex.equivRealProdCLM.symm.toLinearEquiv
 vol:=(MeasurePreserving.symm Complex.measurableEquivRealProd
  Complex.volume_preserving_equiv_real_prod).comp qfA
 up x:=by
  let y:=Complex.equivRealProdCLM.symm (zG0 x)
  change ‖y‖ ≤ _
  refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
  have he:(y.re,y.im)=zG0 x:=Complex.equivRealProdCLM.apply_symm_apply _
  rw [←zG4,←he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact k1 (k31 _ _) (k32 _ _)
 lo x:=by
  let y:=Complex.equivRealProdCLM.symm (zG0 x)
  change ‖x‖ ≤ ‖y‖
  have he:(y.re,y.im)=zG0 x:=Complex.equivRealProdCLM.apply_symm_apply _
  rw [←zG4,←he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)
 size:=by simp
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {K:Type} [RCLike K] {β:Type} [Fintype β]
namespace qy
def zG13:Mat K→ₗ[ℝ] Mat K where
 toFun z:=((z.1.1,z.2.2),(z.2.1,z.1.2))
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma qog (z:Mat K):zG13 (zG13 z)=z:=rfl
lemma zG15:MeasurePreserving (zG13 (K:=K)):=by
 let T:=zG13 (K:=K)
 have he:T ∘ₗ T=LinearMap.id:=LinearMap.ext qog
 have hd:=congrArg LinearMap.det he
 rw [LinearMap.det_comp,LinearMap.det_id] at hd
 have hu : |T.det| = 1:=by
   rcases mul_self_eq_one_iff.mp hd with h|h <;> rw [h] <;> simp
 have hn:T.det≠0:=fun h=>by simp [h] at hu
 refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
 change volume.map T=volume
 rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hu]
 simp
lemma zG14 (z:Mat K) : ‖zG13 z‖ = ‖z‖:=by
 change ‖((z.1.1,z.2.2),(z.2.1,z.1.2))‖ = ‖z‖
 simp only [Prod.norm_def]
 exact k29 (max_le (max_le (le_max_of_le_left (k31 _ _))
   (le_max_of_le_right (k32 _ _))) (max_le
     (le_max_of_le_right (k31 _ _)) (le_max_of_le_left (k32 _ _))))
   (max_le (max_le (le_max_of_le_left (k31 _ _))
   (le_max_of_le_right (k32 _ _))) (max_le
     (le_max_of_le_right (k31 _ _)) (le_max_of_le_left (k32 _ _))))
namespace jc
variable (a:jc K β)
def zG10:Block (β ⊕ β) ≃ₗ[ℝ] Mat K:=
 (a.double.prodCongr a.double).trans (LinearEquiv.ofInvolutive zG13 qog)
lemma zG11 (z:Block (β ⊕ β)) :
   ‖z‖ ≤ ‖a.zG10 z‖ ∧ ‖a.zG10 z‖ ≤ 2*‖z‖:=by
 change ‖z‖ ≤ ‖zG13 (a.double z.1,a.double z.2)‖ ∧
   ‖zG13 (a.double z.1,a.double z.2)‖ ≤ _
 rw [zG14,Prod.norm_def,Prod.norm_def]
 exact ⟨max_le_max (a.qbd _) (a.qbd _),
   max_le ((a.qcj _).trans (k61 (k31 _ _) (by norm_num)))
     ((a.qcj _).trans (k61 (k32 _ _) (by norm_num)))⟩
def grid:qi K (β ⊕ β) where
 axes:=a.double
 frame:=a.zG10
 avol:=a.qbe
 fvol:=zG15.comp (a.qbe.prod a.qbe)
 aup x:=(a.qcj x).trans (by linarith [norm_nonneg x])
 alo x:=by
  have h:=a.qbd (a.double.symm x)
  rw [a.double.apply_symm_apply] at h
  linarith [norm_nonneg x]
 fup x:=(a.zG11 x).2.trans (by linarith [norm_nonneg x])
 flo x:=by
  have h:=(a.zG11 (a.zG10.symm x)).1
  rw [a.zG10.apply_symm_apply] at h
  linarith [norm_nonneg x]
 size:=by rw [Fintype.card_sum]; have:=a.size; omega
lemma qcL (u:K) (z:Block (β ⊕ β)) :
  normal u (a.grid.frame z) =
   ((a.double z.2).1-u*(a.double z.1).1,(a.double z.1).2-u*(a.double z.2).2):=rfl
end jc
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {K:Type} [RCLike K] {β:Type} [Fintype β]
namespace qy
namespace jc
variable (a:jc K β) {D:qg} {u:K}
set_option maxHeartbeats 1600000 in
lemma qjV (hu : ‖u‖ ≤ D.L) (hl:1≤ exp (D.k/100)*‖u‖) :
  a.grid.qu D u:=by
 have hp:1≤ exp (D.k/100):=one_le_exp_iff.mpr (by linarith [D.kp])
 have h₁ (x:K) : ‖x‖ ≤ exp (D.k/100) * ‖x‖:=
  k33 (norm_nonneg _) hp
 have h₂ (x:K) : ‖x‖ ≤ exp (D.k/100)*(‖u‖ * ‖x‖):=by
  rw [←k55]
  exact k33 (norm_nonneg _) hl
 refine ⟨hu,?_⟩
 rintro ⟨x,y⟩ (he|he)
 ·change x=0 at he
  subst x
  rw [a.qcL]
  simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,k73,
   k99,zero_sub,norm_neg,norm_mul,max_eq_right (norm_nonneg _)]
  apply (a.qbd y).trans
  rw [Prod.norm_def]
  exact max_le ((h₁ _).trans (k61 (k31 _ _) (exp_pos _).le))
   ((h₂ _).trans (k61 (k32 _ _) (exp_pos _).le))
 change y=0 at he
 subst y
 rw [a.qcL]
 simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,k73,
  k99,zero_sub,norm_neg,norm_mul,max_eq_left (norm_nonneg _)]
 apply (a.qbd x).trans
 rw [Prod.norm_def]
 exact max_le ((h₂ _).trans (k61 (k31 _ _) (exp_pos _).le))
  ((h₁ _).trans (k61 (k32 _ _) (exp_pos _).le))
lemma qjU {x y:Coord (β ⊕ β)} (hu:u≠0)
  (h:a.double y=(u*(a.double x).1,u⁻¹*(a.double x).2)) :
  normal u (a.grid.frame (x,y))=0:=by
 rw [a.qcL]
 simp only [h,k98,mul_inv_cancel_left₀ hu,Prod.mk_zero_zero]
end jc
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {β:Type} [Fintype β]
namespace qy
def qao (q:ℝ) (u:K):=
 ‖u‖ ≤ exp (level q 10)∧1≤ exp (level q 10/100)*‖u‖
lemma qlc {u:K} (h:qao q u):u≠0:=by
 rintro rfl
 have:=h.2
 simp at this
 norm_num at this
lemma qlb (a:jc K β) (h:Large n q C)
  {u:K} (hu:qao q u):a.grid.qu h.widths u:=
 a.qjV hu.1 hu.2
end qy
end qa.Scale
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
namespace qy
lemma qmA {c:ℂ} :
  ‖c - (c.re:ℂ)‖ = |c.im|:=by
 rw [show c - (c.re:ℂ)=c.im*Complex.I by
  exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im c).symm,
  norm_mul,Complex.norm_real,Complex.norm_I,k68,Real.norm_eq_abs]
end qy
end qa.Scale
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
def low (a x:ℂ):=I/2*(a-x)
def high (h:ℝ) (a x:ℂ):=a+x+h*low a x
def pair (h:ℝ):Row ℂ→ₗ[ℝ] Row ℂ where
 toFun z:=(high h z.1 z.2,low z.1 z.2)
 map_add' z w:=by ext1 <;> simp [high,low] <;> ring
 map_smul' r z:=by ext1 <;> simp [high,low,Complex.real_smul] <;> ring
lemma zG5 (h:ℝ):MeasurePreserving (pair h):=by
 let u:ℂ:=I/2
 have he : ⇑(pair h)=block (E:=ℂ) (1+h*u) (1-h*u) u (-u):=by
   funext z
   change (high h z.1 z.2,low z.1 z.2)=_
   ext1 <;> simp only [block,k86,high,low,u] <;> ring
 rw [he]
 apply qcc (n:=dim ℂ) (fun x hx=>qaK x hx)
 rw [show (1+h*u)*(-u) - (1-h*u)*u = -I by unfold u; ring,norm_neg,Complex.norm_I]
lemma zG9 (h:ℝ) (a x:ℂ) :
   x=(high h a x - h*low a x)/2+I*low a x:=by
 rw [high,k8,low,←k55 I,show I*(I/2) = -1/2 by
   rw [←k57,Complex.I_mul_I]]
 ring
lemma qdi (h:ℝ) (a x:ℂ) :
  a=(high h a x - h*low a x)/2 - I*low a x:=by
 rw [high,k8,low,←k55 I,show I*(I/2) = -1/2 by
  rw [←k57,Complex.I_mul_I]]
 ring
def turn (h:ℝ):Row ℂ ≃ₗ[ℝ] Row ℂ:=
 LinearEquiv.ofInjectiveEndo (pair h) (by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  change (high h a x,low a x)=(high h b y,low b y) at he
  obtain ⟨hu,hv⟩:=Prod.mk.inj he
  exact Prod.ext ((qdi h a x).trans (by rw [hu,hv,←qdi]))
   ((zG9 h a x).trans (by rw [hu,hv,←zG9])))
lemma qkH (a x:ℂ) : ‖low a x‖ = 1/2*‖a-x‖:=by
 rw [low,norm_mul,norm_div,Complex.norm_I]
 norm_num
lemma zG17 (hh : |h| ≤ 1) (z:Row ℂ) : ‖turn h z‖ ≤ 3*‖z‖:=by
 have h₁ : ‖low z.1 z.2‖ ≤ ‖z‖:=by
   rw [qkH]
   linarith [norm_sub_le_of_le (norm_fst_le z) (norm_snd_le z)]
 have h₂ : ‖(h:ℂ)*low z.1 z.2‖ ≤ ‖z‖:=by
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact (k60 hh h₁ (norm_nonneg _) zero_le_one).trans_eq (k76 _)
 change ‖(high h z.1 z.2,low z.1 z.2)‖ ≤ _
 rw [Prod.norm_def,high]
 refine max_le ((norm_add_le _ _).trans ?_) (by linarith [norm_nonneg z])
 linarith [norm_add_le z.1 z.2,norm_fst_le z,norm_snd_le z]
lemma zG16 (hh : |h| ≤ 1) (z:Row ℂ) : ‖z‖ ≤ 2*‖turn h z‖:=by
 let r:=‖turn h z‖
 have h₁ : ‖low z.1 z.2‖ ≤ r:=norm_snd_le (turn h z)
 have h₂ : ‖high h z.1 z.2‖ ≤ r:=norm_fst_le (turn h z)
 have h₃ : ‖(h:ℂ)*low z.1 z.2‖ ≤ r:=by
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact (k60 hh h₁ (norm_nonneg _) zero_le_one).trans_eq (k76 _)
 have h₄ : ‖(high h z.1 z.2 - h*low z.1 z.2)/2‖ ≤ r:=by
   rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
   linarith only [norm_sub_le_of_le h₂ h₃]
 have h₅ : ‖I*low z.1 z.2‖ ≤ r:=by rw [norm_mul,Complex.norm_I,k76]; exact h₁
 rw [Prod.norm_def,two_mul]
 apply max_le
 ·exact (congrArg norm (qdi h z.1 z.2)).le.trans (norm_sub_le_of_le h₄ h₅)
 exact (congrArg norm (zG9 h z.1 z.2)).le.trans
   ((norm_add_le _ _).trans (k1 h₄ h₅))
end qH
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
def zG12:ℂ ≃ₗ[ℝ] Row ℝ:=Complex.equivRealProdCLM.toLinearEquiv
def zG6:Block Bool ≃ₗ[ℝ] Row ℂ:=axisC.map.prodCongr axisC.map
def qgR:Row ℂ ≃ₗ[ℝ] Mat ℝ:=zG12.prodCongr zG12
def frame (h:ℝ):Block Bool ≃ₗ[ℝ] Mat ℝ:=(zG6.trans (turn h)).trans qgR
lemma qmU (x:ℂ) : ‖x‖ ≤ 2*‖zG12 x‖:=by
 change _≤2*‖(x.re,x.im)‖
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
 exact (Complex.norm_le_abs_re_add_abs_im _).trans
  (k1 (k31 _ _) (k32 _ _))
lemma qmy (z:Block Bool) : ‖z‖ ≤ ‖zG6 z‖:=by
 rw [Prod.norm_def,Prod.norm_def]
 exact max_le_max (axisC.lo _) (axisC.lo _)
lemma zG8 (x:ℂ) : ‖zG12 x‖ ≤ ‖x‖:=by
 change ‖(x.re,x.im)‖ ≤ _
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
 exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
lemma zG7 (z:Block Bool) : ‖zG6 z‖ ≤ 2*‖z‖:=by
 rw [Prod.norm_def]
 exact max_le ((axisC.up z.1).trans (k61 (norm_fst_le _) (by norm_num)))
   ((axisC.up z.2).trans (k61 (norm_snd_le _) (by norm_num)))
lemma zG19 (z:Row ℂ) : ‖qgR z‖ ≤ ‖z‖:=by
 rw [Prod.norm_def,Prod.norm_def]
 exact max_le_max (zG8 _) (zG8 _)
lemma zG18 (z:Row ℂ) : ‖z‖ ≤ 2*‖qgR z‖:=by
 rw [Prod.norm_def]
 exact max_le ((qmU z.1).trans (k61
   (norm_fst_le (qgR z)) (by norm_num)))
   ((qmU z.2).trans (k61 (norm_snd_le (qgR z)) (by norm_num)))
lemma zG3 (hh : |h| ≤ 1) (z:Block Bool) : ‖z‖ ≤ 4*‖frame h z‖:=by
 change _≤4*‖qgR (turn h (zG6 z))‖
 linarith only [qmy z,zG16 hh (zG6 z),zG18 (turn h (zG6 z))]
def grid (hh : |h| ≤ 1):qi ℝ Bool where
 axes:=zG0
 frame:=frame h
 avol:=qfA
 fvol:=(Complex.volume_preserving_equiv_real_prod.prod
  Complex.volume_preserving_equiv_real_prod).comp
  ((zG5 h).comp (axisC.vol.prod axisC.vol))
 aup x:=by rw [zG4]; linarith [norm_nonneg x]
 alo x:=by
  have he:=zG4 (zG0.symm x)
  rw [zG0.apply_symm_apply] at he
  linarith [norm_nonneg x]
 fup x:=by
  change ‖qgR (turn h (zG6 x))‖ ≤ _
  linarith only [zG19 (turn h (zG6 x)),zG17 hh (zG6 x),
   zG7 x,norm_nonneg x]
 flo x:=by
  have hu:=zG3 hh ((frame h).symm x)
  rw [LinearEquiv.apply_symm_apply] at hu
  linarith [norm_nonneg x]
 size:=by simp
lemma qfo (hh : |h| ≤ 1) (t:ℝ) (x y:Coord Bool) :
  normal t ((grid hh).frame (x,y)) =
   zG12 (low (axisC.map x) (axisC.map y) -
     t*high h (axisC.map x) (axisC.map y)):=by
 rw [←Complex.real_smul,map_sub,map_smul]
 rfl
end qH
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
def zG2 (h t:ℝ):ℂ:=I/2 - t*(1+h*(I/2))
lemma qdW (hh : |h| ≤ 1) (t:ℝ):1≤3*‖zG2 h t‖:=by
 have hr:=Complex.abs_re_le_norm (zG2 h t)
 have hi:=Complex.abs_im_le_norm (zG2 h t)
 simp [zG2] at hr hi
 unfold zG2
 have hx:=(abs_mul t h).le.trans (k61 hh (abs_nonneg _))
 have hb:=(k26 _).trans hi
 linarith [k26 (t*h)]
lemma qhZ (h t:ℝ) (a:ℂ) :
  low a 0 - t*high h a 0=zG2 h t*a:=by unfold zG2 high low; ring
lemma qia (h t:ℝ) (x:ℂ) :
  low 0 x - t*high h 0 x=conj (zG2 h t)*x:=by
 simp [zG2,high,low,map_ofNat]
 ring
lemma qlr (hh : |h| ≤ 1) (t:ℝ) (z:Block Bool) (hz:z.1=0 ∨ z.2=0) :
  ‖z‖ ≤ 6*‖normal t ((grid hh).frame z)‖:=by
 obtain ⟨x,y⟩:=z
 rw [qfo]
 apply (qmy _).trans
 rw [show (6:ℝ)=3*2 by norm_num,k55]
 apply k40 _ (k61 (qmU _) (by norm_num:(0:ℝ)≤3))
 change ‖(axisC.map x,axisC.map y)‖ ≤ _
 rcases hz with hz|hz
 ·change x=0 at hz
  subst x
  rw [map_zero,qia,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
   norm_mul,RCLike.norm_conj,←k55]
  exact k33 (norm_nonneg _) (qdW hh t)
 change y=0 at hz
 subst y
 rw [map_zero,qhZ,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
  norm_mul,←k55]
 exact k33 (norm_nonneg _) (qdW hh t)
lemma regular (hh : |h| ≤ 1) {D:qg} {t:ℝ} (ht : ‖t‖ ≤ D.L) :
  (grid hh).qu D t:=by
 refine ⟨ht,fun z hz=>(qlr hh t z hz).trans
  (k62 ?_ (norm_nonneg _))⟩
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [D.high]
end qH
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ}
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
def safe (q h:ℝ) (c:ℂ):=exp (-level q 5) ≤ ‖high h 1 c‖
def slope (h:ℝ) (c:ℂ):=(low 1 c/high h 1 c).re
variable {c:ℂ}
lemma safe.nz (hs:safe q h c):high h 1 c≠0:=
 norm_pos_iff.mp ((exp_pos _).trans_le hs)
lemma qnH (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖c‖ ≤ 2:=by
 have h₁:=exp_le_one_iff.mpr (neg_nonpos.mpr (qz q 1000).le)
 linarith [(abs_le.mp hc).2]
lemma safe.qnF (hs:safe q h c) (hn:Large n q C)
  (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖slope h c‖ ≤ hn.widths.L:=by
 rw [slope,Real.norm_eq_abs]
 apply (Complex.abs_re_le_norm _).trans
 rw [norm_div]
 have h₁ : ‖low 1 c‖ ≤ 2:=by
  rw [qkH]
  linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ),qnH hc]
 apply k40 (div_le_div₀ (by norm_num) h₁ (exp_pos _) hs)
 change _≤ exp (level q 10)
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 linarith [hn.step (show (5:ℝ)+1≤10 by norm_num),hn.tall (show (1:ℝ)≤5 by norm_num)]
lemma area (h:ℝ) (c:ℂ) :
  (low 1 c).im*(high h 1 c).re - (low 1 c).re*(high h 1 c).im =
   (1-‖c‖^2)/2:=by
 rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
 simp [low,high]
 ring
lemma safe.qmK (hs:safe q h c) :
  ‖low 1 c - slope h c*high h 1 c‖ = |1-‖c‖^2|/2/‖high h 1 c‖:=by
 have hp:=norm_pos_iff.mpr hs.nz
 rw [show low 1 c - slope h c*high h 1 c =
   (low 1 c/high h 1 c - ↑(slope h c))*high h 1 c by
     rw [sub_mul,k21 _ hs.nz],
  norm_mul,slope,qmA,Complex.div_im,←sub_div,area,Complex.normSq_eq_norm_sq,
  abs_div,abs_div,abs_of_nonneg (k90 ‖high h 1 c‖),abs_of_pos (by norm_num:(0:ℝ)<2)]
 field_simp
end qH
end qy
end qa.Scale
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ}
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
set_option maxHeartbeats 1600000 in
lemma qkI (hn:Large n q C) {c:ℂ} (hh : |h| ≤ 1) (hu : ¬safe q h c) :
  1/2 ≤ ‖low 1 c‖:=by
 have h₁ : ‖high h 1 c‖ ≤ 1/4:=by
  apply (lt_of_not_ge hu).le.trans
  rw [k30 (by norm_num)]
  apply k40 _ exp_zero.le
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hn.tall (show (1:ℝ)≤5 by norm_num)]
 have h₂ : ‖(h:ℂ)*low 1 c‖ ≤ ‖low 1 c‖:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact k64 (norm_nonneg _) hh
 have h₃:=(congrArg norm (qdi h 1 c)).le.trans (norm_sub_le _ _)
 rw [norm_one,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,norm_mul,Complex.norm_I,k76] at h₃
 linarith only [h₃,norm_sub_le_of_le h₁ h₂]
def jb (N j:ℕ):=(j:ℝ)/N
lemma qfc {N j:ℕ} (hj:j < N) : |jb N j| ≤ 1:=by
 have hp:0 < N:=by omega
 rw [jb,abs_of_nonneg (by positivity),k19 (by positivity),k76]
 exact_mod_cast hj.le
lemma qlj {N j k:ℕ} (hn:0 < N) (h:j < k) :
  1/(N:ℝ) ≤ |jb N k - jb N j|:=by
 apply k40 _ (k26 _)
 rw [jb,jb,←sub_div]
 apply k18 _ (by positivity)
 rw [le_sub_iff_add_le,k0]
 exact_mod_cast h
set_option maxHeartbeats 1600000 in
lemma qfk (hn:Large n q C) {N:ℕ} (hN:(N:ℝ)≤ level q 2)
  {j k:ℕ} (hj:j < N) (h:j < k)
  (c:ℂ) (hu : ¬safe q (jb N j) c) (hv : ¬safe q (jb N k) c) :
  False:=by
 have hp:0 < N:=by omega
 have hlo:=qkI hn (qfc hj) hu
 have hs:=k60 (qlj hp h) hlo (by norm_num) (abs_nonneg _)
 rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,←norm_mul,
  show ((jb N k:ℂ) - (jb N j:ℂ))*low 1 c =
   high (jb N k) 1 c - high (jb N j) 1 c by unfold high; ring] at hs
 have hb:=hs.trans (norm_sub_le_of_le (lt_of_not_ge hv).le (lt_of_not_ge hu).le)
 have he:(exp (-level q 5)+exp (-level q 5))*level q 2*2 < 1:=by
  apply lt_of_lt_of_le _ exp_zero.le
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_self]
  have ht:=hn.qbr (show (1:ℝ)≤5 by norm_num)
  unfold level at ht
  linarith [hn.size]
 have hb':=k60 hb hN (by positivity) (by positivity)
 have hz:1/(N:ℝ)*(1/2)*(N:ℝ)=1/2:=by field_simp
 linarith only [he,hb',hz]
end qH
end qy
end qa.Scale
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qb Law qc
variable {q C:ℝ} {n:ℕ} {γ:Type} [Fintype γ] {R:Finset qe}
namespace qy
namespace qH
open Complex (I)
variable {h:ℝ}
open Finset
set_option maxHeartbeats 1600000 in
lemma qjx (hn:Large n q C) {N:ℕ} (hN:(N:ℝ)≤ level q 2) (c:γ→ℂ) :
  ((Finset.range N).filter (fun j=> ¬ ∀ i,safe q (jb N j) (c i))).card ≤
  Fintype.card γ:=by
 let bad:=fun i=>(Finset.range N).filter fun j=> ¬ safe q (jb N j) (c i)
 have hc (i):(bad i).card≤1:=by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj,hj'⟩:=k44.mp hj
  obtain ⟨hk,hk'⟩:=k44.mp hk
  rcases lt_trichotomy j k with h|h|h
  ·exact False.elim (qfk hn hN (k51.mp hj) h _ hj' hk')
  ·exact h
  exact False.elim (qfk hn hN (k51.mp hk) h _ hk' hj')
 apply k40 _ ((card_biUnion_le (s:=Finset.univ) (t:=bad)).trans
  (by simpa using (k104 (s:=Finset.univ) (fun i _=>hc i))))
 apply Finset.card_le_card
 intro j hj
 obtain ⟨hj,hj'⟩:=k44.mp hj
 obtain ⟨i,hi⟩:=not_forall.mp hj'
 exact k42.mpr ⟨i,Finset.mem_univ _,k44.mpr ⟨hj,hi⟩⟩
set_option maxHeartbeats 1600000 in
lemma qnj (hn:Large n q C) (hd:(Fintype.card γ:ℝ)≤ level q 1)
  (c:γ→ qc→ℂ) (R:Finset qe) :
  ∃ h:ℝ, |h| ≤ 1 ∧ ∃ U⊆R,3*R.card≤4*U.card ∧
   ∀ z∈U, ∀ i,safe q h (c i (ofPair z)):=by
 let N:=4*Fintype.card γ+1
 have hN:(N:ℝ)≤ level q 2:=by
  unfold N
  push_cast
  linarith [hn.step (show (1:ℝ)+1≤2 by norm_num),hn.tall (le_refl 1)]
 let good:=fun j z=> ∀ i,safe q (jb N j) (c i (ofPair z))
 let F:=Finset.range N
 have hc (z):(F.filter fun j=> ¬good j z).card≤ Fintype.card γ:=
  qjx hn hN (fun i=>c i (ofPair z))
 have hu : ∑ j∈F,4*(R.filter fun z=> ¬good j z).card ≤ ∑ _j∈F,R.card:=by
  rw [←Finset.mul_sum]
  have he : ∑ j∈F,(R.filter fun z=> ¬good j z).card =
     ∑ z∈R,(F.filter fun j=> ¬good j z).card:=by
   simp only [card_filter]
   rw [Finset.sum_comm]
  rw [he]
  apply k40 (Nat.mul_le_mul_left 4 (k104 (s:=R) fun z _=>hc z))
  simp only [k101,k86,F,k14,N]
  nlinarith
 obtain ⟨j,hj,h⟩:=exists_le_of_sum_le (show F.Nonempty from ⟨0,k51.mpr (by unfold N; omega)⟩) hu
 refine ⟨jb N j,qfc (k51.mp hj),R.filter (good j),filter_subset ..,?_,
  fun _ hz=>(k44.mp hz).2⟩
 have he:=k10 (s:=R) (good j)
 omega
end qH
end qy
end qa.Scale
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qs
open qc
variable {x z:ℂ} {H K:ℝ} {F:qf}
open Polynomial
def jA (F:qf) (x:ℂ) (H:ℝ):=
 ∃ z:F.K,(z:ℂ)=x ∧ ∀ σ:F.K →+* ℂ, ‖σ z‖ ≤ H
lemma jA.mem (h:jA F x H):x∈F.K:=by
 obtain ⟨z,rfl,_⟩:=h
 exact z.property
end qa.qs
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qs
open qc
variable {x z:ℂ} {H J K:ℝ} {n:ℕ} {F:qf}
open Polynomial
lemma jA.scale (h:jA F x H) (n:ℕ) :
  jA F ((n:ℂ)*x) (n*H):=by
 obtain ⟨z,rfl,hz⟩:=h
 refine ⟨(n:F.K)*z,by simp,fun σ=> ?_⟩
 rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
 exact k61 (hz σ) (by positivity)
lemma jA.mono (h:jA F x H) (he:H≤ J):jA F x J:=by
 obtain ⟨z,rfl,hz⟩:=h
 exact ⟨_,rfl,fun σ=>(hz σ).trans he⟩
end qa.qs
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qs
open qc
variable {x:ℂ} {H:ℝ} {F:qf}
def Whole (F:qf) (x:ℂ) (H:ℝ):Prop:=
 IsIntegral ℤ x∧jA F x H
end qa.qs
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x y z:ℂ} {H K:ℝ} {F:qf}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
def inc (F:qf):𝓞 F.K →+* ℂ:=F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qoD (F:qf) (u:ℂ) (H:ℝ) :
  Whole F u H ↔ ∃ v∈qp.box F.K H,inc F v=u:=by
 have he (x:F.K):IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x:=
  isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
 constructor
 ·rintro ⟨hi,x,rfl,hx⟩
  exact ⟨⟨x,(he x).mp hi⟩,qp.qfb.mpr hx,rfl⟩
 ·rintro ⟨v,hv,rfl⟩
  exact ⟨(he _).mpr v.property,v,rfl,qp.qfb.mp hv⟩
def pick (F:qf) (x:ℂ):F.K:=if hx:x∈F.K then ⟨x,hx⟩ else 0
lemma vr (hx:x∈F.K):(pick F x:ℂ)=x:=by simp [pick,hx]
@[simp] theorem qoL (x:F.K):pick F (x:ℂ)=x:=by simp [pick,x.property]
lemma qlO (hx:x∈F.K) (hy:y∈F.K):pick F (x-y)=pick F x - pick F y:=by
 apply Subtype.ext
 rw [vr (F.K.sub_mem hx hy),Subfield.coe_sub,vr hx,vr hy]
lemma qlN (hx:x∈F.K) (hy:y∈F.K):pick F (x*y)=pick F x*pick F y:=by
 apply Subtype.ext
 rw [vr (F.K.mul_mem hx hy),Subfield.coe_mul,vr hx,vr hy]
lemma picked (h:jA F x H) (σ:F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H:=by
 obtain ⟨z,rfl,hz⟩:=h
 simpa using hz σ
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x:ℂ}
variable {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma qlo {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (qbB x):=
 Nat.pos_of_ne_zero fun h=>(qlT.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x:ℂ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma qof (x:𝓞 L₀):(Algebra.trace ℤ (𝓞 L₀) x:ℚ)=Algebra.trace ℚ L₀ (x:L₀):=
 (Algebra.trace_localization (Rₘ:=ℚ) (Sₘ:=L₀) ℤ ℤ⁰ x).symm
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {K:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qbT
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
lemma qek (K:Type) [Field K] [NumberField K] :
  0≤ log |(NumberField.discr K:ℝ)|:=by
 apply log_nonneg
 exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
end qbT
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {K:ℝ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qm
open scoped IntermediateField
variable (F)
lemma _root_.qa.qf.conjHom_inv (F:qa.qf):Function.Involutive F.conjHom:=by
 intro z
 exact Subtype.ext (Complex.conj_conj (z:ℂ))
def bar:F.K ≃ₐ[ℚ] F.K:=
 (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv
def jU:=bar F≠1
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qm
open scoped IntermediateField
lemma qln {I:Ideal (𝓞 L₀)} (h:I≠0):Ideal.absNorm I≠0:=
 mt Ideal.absNorm_eq_zero_iff.mp h
end qm
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {R K:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qm
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I:Ideal (𝓞 L₀)}
def logN (I:Ideal (𝓞 L₀)):=log (Ideal.absNorm I)
def delta (K:Type) [Field K] [NumberField K]:=log |(NumberField.discr K:ℝ)|
def deg (K:Type) [Field K] [NumberField K]:ℝ:=Module.finrank ℚ K
lemma qex (hi:I≠0):exp (logN I)=Ideal.absNorm I:=
 exp_log (by exact_mod_cast Nat.pos_of_ne_zero (qln hi))
lemma qjr (K:Type) [Field K] [NumberField K]:exp (delta K) = |(NumberField.discr K:ℝ)|:=
 exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
lemma qch (K:Type) [Field K] [NumberField K]:0 < deg K:=by
 unfold deg
 exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {K:ℝ} {F:qf}
variable {e:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qm
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {v₁:𝓞 L₀}
lemma qiS (σ:L₀ →+* ℂ) (hv:v₁≠0):0 < ‖emb σ v₁‖:=
 norm_pos_iff.mpr (fun e=>hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
  (e.trans (map_zero (emb σ)).symm)))
end qm
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {g:qc} {x:ℂ} {c:qe} {N:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v w γ:ℂ} {h:ℝ} {i j:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qm
open scoped IntermediateField
namespace jd
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {b₀:Module.Basis ι ℤ M₀}
def jP (S₀:Finset M₀):=Submodule.span ℤ (S₀:Set M₀)
def qdn (S₀:Finset M₀) (x:S₀):jP S₀:=
 ⟨x.val,Submodule.subset_span x.property⟩
lemma spans (S₀:Finset M₀) :
  Submodule.span ℤ (Set.range (qdn S₀)) = ⊤:=by
 apply Submodule.map_injective_of_injective (jP S₀).subtype_injective
 rw [Submodule.map_subtype_top,Submodule.map_span,←Set.range_comp]
 change Submodule.span ℤ (Set.range (Subtype.val:S₀→ M₀))=_
 rw [Subtype.range_val]
 rfl
set_option maxHeartbeats 1600000 in
lemma qjq (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jP S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ S₀,b₀.det (fun i=>(v i).val)≠0:=by
 by_contra! h
 let N:=jP S₀
 have he:Module.finrank ℤ N=Fintype.card ι:=hg.trans (Module.finrank_eq_card_basis b₀)
 let bN:=(Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
 let c:=b₀.det.toMultilinearMap.compLinearMap (M₁:=fun _=>N) (fun _=>N.subtype)
 have hz:c=0:=MultilinearMap.ext_of_span_eq_top
  (γ:=fun _:ι=>S₀) (g:=fun {_}=> qdn S₀) (fun _=>spans S₀) h
 have hf:=congrArg (fun f:MultilinearMap ℤ (fun _:ι=>N) ℤ=>f bN) hz
 change b₀.det (Subtype.val ∘ bN)=0 at hf
 let:=N.finiteQuotientOfFreeOfRankEq hg
 have hn:0 < Nat.card (M₀ ⧸ N):=Nat.card_pos
 rw [←Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
 exact (lt_irrefl _ hn)
lemma qkT (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jP S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀)∧b₀.det v≠0 ∧
   ∀ i, ∀ x∈S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v|:=by
 obtain ⟨v,hv⟩:=qjq b₀ hg
 obtain ⟨w,_,hw⟩:=exists_max_image (univ:Finset (ι→ S₀))
  (fun v=> |b₀.det (fun i=>(v i).val)|) ⟨v,mem_univ _⟩
 refine ⟨fun i=>(w i).val,fun i=>(w i).property,abs_pos.mp ?_,fun i x hx=> ?_⟩
 ·exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
 have he:Function.update (fun i=>(w i).val) i x =
   fun j=>(Function.update w i ⟨x,hx⟩ j).val:=by
  ext j
  by_cases h:j=i <;> simp [h]
 rw [he]
 exact hw _ (mem_univ _)
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x:ℂ} {c:qe} {K:ℝ} {F:qf} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {a h:ℝ} {i j:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qm
open scoped IntermediateField
variable {v₀:𝓞 F.K}
namespace jd
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {b₀:Module.Basis ι ℤ M₀} {x₀ y₀:M₀} {v₀:ι→ M₀}
lemma coord (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) (a:ι→ℤ) (i:ι) :
  b₀.det (Function.update v i (∑ j,a j • v j))=a i*b₀.det v:=by
 rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
  AlternatingMap.map_update_smul,Function.update_eq_self,k86]
 intro j _ h
 rw [AlternatingMap.map_update_smul,
  b₀.det.map_eq_zero_of_eq _ (i:=j) (j:=i) (by simp [h]) h,smul_zero]
lemma vI (hb:b₀.det v₀≠0):LinearIndependent ℤ v₀:=by
 refine Fintype.linearIndependent_iff.mpr ?_
 intro a ha i
 have he:=coord b₀ v₀ a i
 rw [ha,AlternatingMap.map_update_zero] at he
 exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v:ι→ M₀) (i:ι):=(3:ℤ) • v i
lemma qgB (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) :
  b₀.det (triple v)=3^Fintype.card ι*b₀.det v:=by
 unfold triple
 rw [AlternatingMap.map_smul_univ _ (fun _=>(3:ℤ)),
  prod_const,k15,k86]
lemma qnn (hb:b₀.det v₀≠0)
  (h : ∀ i, ∀ x∈S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
  (hx:x₀∈S₀) (hy:y₀∈S₀)
  (hd:x₀-y₀∈Submodule.span ℤ (Set.range (triple v₀))) :
  x₀=y₀:=by
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
 simp only [triple,k88] at hc
 have hz (i:ι):c i=0:=by
  have he:=coord b₀ v₀ (fun j=>c j*3) i
  rw [hc,AlternatingMap.map_update_sub] at he
  have hu:=(abs_sub _ _).trans (k1 (h i x₀ hx) (h i y₀ hy))
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℤ)≤3)] at hu
  by_contra hn
  nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
 apply k95.mp
 simpa [hz] using hc.symm
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x y:ℂ} {H N K:ℝ} {F:qf} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {h:ℝ} {i:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qm
open scoped IntermediateField
variable {v₀:𝓞 F.K}
namespace jd
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀} {b₀:Module.Basis ι ℤ M₀} {v₀:ι→ M₀}
set_option maxHeartbeats 1600000 in
lemma qit {N:Submodule ℤ M₀} (hl:N≤ A₀) (hn:N.toAddSubgroup.index≠0)
  (ha : ∀ x∈S₀,x∈A₀) (he : ∀ x∈S₀, ∀ y∈S₀,x-y∈N→ x=y) :
  S₀.card*A₀.toAddSubgroup.index≤ N.toAddSubgroup.index:=by
 let K:=A₀.toAddSubgroup
 let H:=N.toAddSubgroup
 have eq:=AddSubgroup.relIndex_mul_index (show H≤ K from hl)
 have ht:H.relIndex K≠0:=left_ne_zero_of_mul (eq.symm ▸ hn:H.relIndex K*K.index≠0)
 let:=Nat.finite_of_card_ne_zero (α:=K ⧸ H.addSubgroupOf K) ht
 let f (x:S₀):K:=⟨x.val,ha _ x.property⟩
 have hi:Function.Injective (fun x:S₀=>(↑(f x):K ⧸ H.addSubgroupOf K)):=by
  intro x y hh
  exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
 have hu:S₀.card≤ H.relIndex K:=by
  have H₁:=Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at H₁
  exact H₁
 exact (Nat.mul_le_mul_right _ hu).trans_eq eq
lemma qjY (h:b₀.det v₀≠0) :
  (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index=(b₀.det v₀).natAbs:=by
 have he:=Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (vI h))
 have hh:Subtype.val ∘ (Module.Basis.span (vI h))=v₀:=by
  funext i
  rw [Function.comp_apply,Module.Basis.span_apply]
 rw [hh] at he
 exact he.symm
lemma qlz (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jP S₀)=Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀) ∧
   S₀.card*A₀.toAddSubgroup.index≤3^Fintype.card ι*(b₀.det v).natAbs:=by
 obtain ⟨v,hv,hb,h⟩:=qkT b₀ hg
 have:b₀.det (triple v)≠0:=by rw [qgB]; exact mul_ne_zero (by positivity) hb
 have hn:Submodule.span ℤ (Set.range (triple v))≤ A₀:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact A₀.smul_mem _ (ha _ (hv i))
 have hi:=qjY this
 have he:=qit hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
  (fun _ hx _ hy=>qnn hb h hx hy)
 rw [hi,qgB,Int.natAbs_mul,Int.natAbs_pow] at he
 exact ⟨v,hv,he⟩
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x y z:ℂ} {H K:ℝ} {m:ℕ}
variable {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qm
open scoped IntermediateField
namespace jd
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀}
set_option maxHeartbeats 1600000 in
lemma qlB (hm:1≤ m) (hg:Module.finrank ℤ (jP S₀) < Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀)
  (he : ∀ x∈S₀, ∀ y∈S₀, ∀ z∈A₀,x-y=m • z→ x=y) :
  S₀.card≤ m^(Module.finrank ℤ M₀-1):=by
 let H:=jP S₀
 have hl:H≤ A₀:=Submodule.span_le.mpr (fun x hx=>ha _ hx)
 let K:AddSubgroup H:=(nsmulAddMonoidHom m).range
 have hk:K.index=m^Module.finrank ℤ H:=AddSubgroup.index_range_nsmul _ _
 have hn:K.index≠0:=hk.symm ▸ k81 _ (Nat.ne_of_gt hm)
 let:=Nat.finite_of_card_ne_zero (α:=H ⧸ K) hn
 have hi:Function.Injective (fun x:S₀=>(↑(qdn S₀ x):H ⧸ K)):=by
  intro x y h
  obtain ⟨z,hz⟩:=QuotientAddGroup.eq_iff_sub_mem.mp h
  apply Subtype.ext
  apply he _ x.property _ y.property z.val (hl z.property)
  exact congrArg Subtype.val hz.symm
 have he':=Nat.card_le_card_of_injective _ hi
 rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at he'
 exact (show S₀.card≤ K.index from he').trans (hk.le.trans
  (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {K:ℝ} {F:qf} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {i j:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qm
open scoped IntermediateField
namespace jd
abbrev Id (K:Type) [Field K]:=K →+* ℂ
def qad (K:Type) [Field K] [NumberField K] :
  Module.Basis (Id K) ℤ (𝓞 K):=
 (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
  rw [←Module.finrank_eq_card_basis (RingOfIntegers.basis K),
   RingOfIntegers.rank,Embeddings.card]))
def cols (v:Id L₀→𝓞 L₀):Matrix (Id L₀) (Id L₀) ℂ:=
 Matrix.of fun i σ=>emb σ (v i)
lemma qiH (v:ι→𝓞 L₀) :
  (Algebra.discr ℤ v:ℚ)=Algebra.discr ℚ (fun i=>(v i:L₀)):=by
 have he:(Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
   Algebra.traceMatrix ℚ (fun i=>(v i:L₀)):=by
  ext i j
  change (Algebra.trace ℤ (𝓞 L₀) (v i*v j):ℚ)=_
  rw [qof,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  rfl
 rw [Algebra.discr,Algebra.discr,←he,←RingHom.map_det]
 rfl
lemma qiE (v:Id L₀→𝓞 L₀) :
  ‖(cols v).det‖ = ((qad L₀).det v).natAbs*exp (delta L₀/2):=by
 have ht:=Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
  (fun i=>(v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
 have hc:=Algebra.discr_of_matrix_vecMul (qad L₀) ((qad L₀).toMatrix v)
 rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,←Module.Basis.det_apply] at hc
 rw [←qiH,hc] at ht
 have hh:(cols v).det^2=(((qad L₀).det v:ℂ)^2*(NumberField.discr L₀:ℂ)):=by
  simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
  exact ht.symm
 rw [←sq_eq_sq₀ (by positivity) (by positivity), ←norm_pow,hh,
  norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
  k70,exp_half,Real.sq_sqrt (exp_pos _).le,qjr]
 simp
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x:ℂ} {X K:ℝ} {F:qf}
variable {v:ℂ} {h:ℝ} {i:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qm
open scoped IntermediateField
namespace jd
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
set_option maxHeartbeats 1600000 in
lemma qiD {v:Id L₀→𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
  ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ,f σ):=by
 rw [Matrix.det_apply',exp_add,exp_sum]
 refine (norm_sum_le _ _).trans ?_
 calc
  _ ≤ ∑ _:Equiv.Perm (Id L₀), ∏ σ,exp (f σ):=by
   refine k104 fun σ _=> ?_
   have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1:=by
     rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
   rw [norm_mul,hs,k76,norm_prod]
   exact prod_le_prod (fun _ _=>norm_nonneg _) fun i _=>h _ _
  _≤_:=by
   rw [k101,nsmul_eq_mul,k15,Fintype.card_perm,Embeddings.card]
   gcongr
   refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
   rw [Nat.cast_pow]
   have hp:deg L₀≤ exp (deg L₀):=by linarith [k6 (deg L₀)]
   exact (k78 (qch L₀).le hp _).trans_eq (by rw [←exp_nat_mul,sq]; rfl)
def qaT (I:Ideal (𝓞 L₀)) (S₀:Finset (𝓞 L₀)) (f:Id L₀→ℝ):=
 ∀ x∈S₀,x∈I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma qhx (hi:I≠0) (hs:qaT I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (h:Module.finrank ℤ (jP S₀)=Module.finrank ℤ (𝓞 L₀)) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 obtain ⟨v,hv,hc⟩:=qlz (qad L₀) h (A₀:=I.restrictScalars ℤ)
  (fun x hx=>(hs _ hx).1)
 rw [Embeddings.card] at hc
 have hp:(S₀.card:ℝ)*Ideal.absNorm I ≤
   3^Module.finrank ℚ L₀*((qad L₀).det v).natAbs:=by
  rw [Ideal.absNorm_apply]
  exact_mod_cast hc
 have hb:=qiD (v:=v) (fun i σ=>(hs _ (hv i)).2 σ)
 have h3:(3:ℝ)^Module.finrank ℚ L₀≤ exp (2*deg L₀):=by
  refine (k78 (by norm_num) (show (3:ℝ)≤ exp 2 by
   linarith [k6 2]) _).trans_eq ?_
  rw [←exp_nat_mul,k56]; rfl
 apply k35 _ (exp_pos (logN I))
 apply k35 _ (exp_pos (delta L₀/2))
 calc
  _≤3^Module.finrank ℚ L₀ * ‖(cols v).det‖:=by
   rw [qiE,←k55,qex hi]
   exact k62 hp (exp_pos _).le
  _≤ exp (2*deg L₀)*exp (deg L₀^2 + ∑ σ,f σ):=
   k60 h3 hb (norm_nonneg _) (exp_pos _).le
  _≤_:=by simp only [←exp_add,exp_le_exp]; linarith
end jd
end qm
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x y z:ℂ} {s:qr} {X K:ℝ} {m:ℕ} {F:qf}
variable {v:ℂ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qm
open scoped IntermediateField
namespace jd
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
lemma qlm {v:𝓞 L₀} (hv:v≠0) (hi:v∈I) :
  (Ideal.absNorm I:ℝ) ≤ ∏ σ:Id L₀, ‖emb σ v‖:=by
 rw [←qki]
 apply Nat.cast_le.mpr
 exact Nat.le_of_dvd (qd.qlo hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1600000 in
lemma qmY (hi:I≠0) (hs:qaT I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hm:3*exp (X/deg L₀)≤ m) (x:𝓞 L₀) (h₁:x∈S₀) (y:𝓞 L₀) (h₂:y∈S₀)
  (z:𝓞 L₀) (hz:z∈I) (he:x-y=m • z):x=y:=by
 by_contra hne
 have hz':z≠0:=by rintro rfl; exact hne (k95.mp (by simpa using he))
 have hu (σ:Id L₀):exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ):=by
  have ht:=(norm_sub_le (emb σ x) (emb σ y)).trans
   (k1 ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
  rw [←map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  linarith only [ht,k62 hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
 have ht:=prod_lt_prod_of_nonempty (s:=univ)
  (fun σ _=>k69 (exp_pos (X/deg L₀)) (qiS σ hz')) (fun σ _=>hu σ) univ_nonempty
 rw [prod_mul_distrib,prod_const,k15,Embeddings.card,←exp_nat_mul,←exp_sum,
  show (Module.finrank ℚ L₀:ℝ)=deg L₀ from rfl,k58 _ (qch L₀).ne'] at ht
 have hh:=ht.trans_le (exp_le_exp.mpr hx)
 rw [exp_add,qex hi,k56 _ (exp X)] at hh
 exact hh.not_ge (k61 (qlm hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
lemma qhw (hi:I≠0) (hs:qaT I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hl:deg L₀*delta L₀/2≤ X) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 rcases (jP S₀).finrank_le.eq_or_lt with hh|hh
 ·exact qhx hi hs hx hh
 have hd:=qch L₀
 have hd':1≤ Module.finrank ℚ L₀:=Module.finrank_pos
 have hx':delta L₀/2≤ X/deg L₀:=(k30 hd).mpr (by linarith)
 have he:=one_le_exp (k40 (k22 (qbT.qek L₀) (by norm_num)) hx')
 let m:= ⌈3*exp (X/deg L₀)⌉₊
 have hm:3*exp (X/deg L₀)≤ m:=Nat.le_ceil _
 have hm':1≤ m:=by exact_mod_cast (show (1:ℝ)≤ m by linarith)
 have hk:(m:ℝ)≤ exp (2+X/deg L₀):=by
  have hu:(4:ℝ)≤ exp 2:=by
   rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [k6 1]
  rw [exp_add]
  exact (Nat.ceil_lt_add_one (by positivity:0≤3*exp (X/deg L₀))).le.trans
   (by linarith only [he,k62 hu (exp_pos (X/deg L₀)).le])
 have hb:=qlB hm' hh (A₀:=I.restrictScalars ℤ) (fun x hx=>(hs _ hx).1)
  (qmY hi hs hx hm)
 rw [RingOfIntegers.rank] at hb
 refine (Nat.cast_le.mpr hb).trans ?_
 rw [Nat.cast_pow]
 refine (k78 (Nat.cast_nonneg _) hk _).trans ?_
 rw [←exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
 change (deg L₀-1)*(2+X/deg L₀)≤_
 linarith only [k58 X hd.ne',hx',k90 (deg L₀)]
end jd
end qm
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x z:ℂ} {H K:ℝ} {F:qf}
variable {v:ℂ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
abbrev integral (F:qf):AddSubgroup ℂ:=F.evalC.range.toAddSubgroup
lemma qoE (hx:Whole F x H):x∈integral F:=by
 obtain ⟨v,_,he⟩:=(qoD ..).mp hx
 exact ⟨v,he⟩
def reprZ (F:qf):=Function.invFun F.evalC
lemma qmJ (F:qf) (z:𝓞 F.K):reprZ F (F.evalC z)=z:=
 Function.leftInverse_invFun F.qjj _
lemma qjl (hx:x∈integral F):F.evalC (reprZ F x)=x:=by
 obtain ⟨z,rfl⟩:=hx
 rw [qmJ]
lemma in_K (hx:x∈integral F):x∈F.K:=by
 obtain ⟨z,rfl⟩:=hx
 exact (algebraMap (𝓞 F.K) F.K z).property
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
variable {M₀ Λ:ℝ}
def stretch (F:qf) (Λ:ℝ):=Λ/F.degree
def radius (F:qf) (M₀ Λ:ℝ):=exp (M₀+stretch F Λ)
lemma qei (F:qf):1≤(F.degree:ℝ):=by
 exact_mod_cast (show 1≤ F.degree from F.qef)
lemma qnN (F:qf) (Λ:ℝ):stretch F Λ*F.degree=Λ:=
 k21 Λ (Nat.cast_ne_zero.mpr F.qef.ne')
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {x:ℂ} {K:ℝ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
lemma qjk (F:qf) (x:𝓞 F.K):F.evalC x∈integral F:=⟨x,rfl⟩
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {x:ℂ} {H K:ℝ} {k n:ℕ} {F:qf}
variable {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
structure Room (P:Finset ℂ) (F:qf) (H:ℝ) where
 min:100≤ H
 dim:(F.degree:ℝ)≤ H
 disc:delta F.K≤ H
 den:ℂ→ℕ
 pos : ∀ x∈P,0 < den x
 den_le : ∀ x∈P,(den x:ℝ)≤ exp H
 ok : ∀ x∈P,IsIntegral ℤ ((den x:ℂ)*x)
 cap : ∀ x∈P,jA F x (radius F H (L P.card))
lemma qcr (hn:0 < n):exp (L n)=2*n:=
 exp_log (by positivity)
namespace Room
variable (rm:Room P F H)
include rm
lemma field (hx:x∈P):x∈F.K:=(rm.cap x hx).mem
end Room
def dil (n:ℕ) (x:ℂ):=(n:ℂ)*x
lemma qiG (hn:0 < n):Function.Injective (dil n):=
 fun _ _ h=>k66 (Nat.cast_ne_zero.mpr hn.ne') h
lemma Room.cleared (rm:Room P F H) (hx:x∈P) (hd:rm.den x ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)):Whole F (dil n x) (radius F (4*H) (L P.card)):=by
 refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
 ·obtain ⟨k,rfl⟩:=hd
  rw [dil,Nat.cast_mul,k56 (rm.den x:ℂ),k55]
  exact (isIntegral_natCast k).mul (rm.ok _ hx)
 ·apply (k62 hn (exp_pos _).le).trans
  simp only [radius]
  rw [←exp_add,exp_le_exp]; linarith
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P U:Finset ℂ} {x:ℂ} {H:ℝ} {m n:ℕ} {F:qf}
variable {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
def names (H:ℝ):=Icc 1 ⌊exp H⌋₊
lemma qlg (H:ℝ):((names H).card:ℝ)≤ exp H:=by
 simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
 exact Nat.floor_le (exp_pos _).le
lemma qcH (h:m∈names H):0 < m∧(m:ℝ)≤ exp H:=
 ⟨(mem_Icc.mp h).1,(Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
variable (rm:Room P F H)
def sheet (U:Finset ℂ) (m:ℕ):=U.filter (rm.den ·= m)
lemma name (hx:x∈P):rm.den x∈names H:=
 mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩
lemma qnp (hu:U⊆P) (hx:x∈rm.sheet U m) (hd:m ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)) :
  Whole F (dil n x) (radius F (4*H) (L P.card)):=
 rm.cleared (hu (k44.mp hx).1) (by rwa [(k44.mp hx).2]) hn
end Room
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P U:Finset ℂ} {x y t z:ℂ} {s:qr} {H X K:ℝ} {m n r:ℕ} {F:qf}
variable {b e h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
namespace qj
def embAt (σ:F.K →+* ℂ) (z:ℂ):=σ (pick F z)
lemma qbg (σ:F.K →+* ℂ) (hx:x∈F.K) (hy:y∈F.K) :
  embAt σ (x-y)=embAt σ x - embAt σ y:=by
 rw [embAt,qlO hx hy,map_sub]; rfl
lemma qck (σ:F.K →+* ℂ) (hx:x∈F.K) (hy:y∈F.K) :
  embAt σ (x*y)=embAt σ x*embAt σ y:=by
 rw [embAt,qlN hx hy,map_mul]; rfl
lemma qiT (σ:F.K →+* ℂ) (n:ℕ):embAt σ n=n:=by
 have h:pick F (n:ℂ)=n:=F.K.subtype.injective
  ((vr (by simp)).trans (map_natCast F.K.subtype n).symm)
 rw [embAt,h,map_natCast]
lemma qiU (σ:F.K →+* ℂ) (z:𝓞 F.K):embAt σ (F.evalC z)=emb σ z:=by
 have h:pick F (F.evalC z)=(z:F.K):=
  F.K.subtype.injective (vr (qjk F z |> in_K))
 rw [embAt,h]; rfl
lemma qeo (σ:F.K →+* ℂ) (hx:x∈F.K) (n:ℕ) :
  embAt σ (dil n x)=n*embAt σ x:=by
 rw [dil,qck _ (by simp) hx,qiT]
def Fits (F:qf) (f:(F.K →+* ℂ)→ℝ) (U:Finset ℂ):=
 ∀ x∈U, ∀ y∈U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma qno (rm:Room P F H) {f:(F.K →+* ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hm:m∈names H) (hs : ∑ σ,f σ≤ X) (hx:0≤ X) :
  ((rm.sheet U m).card:ℝ)≤ exp (X+4*H^2):=by
 by_cases hn:(rm.sheet U m).Nonempty
 swap
 ·rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact (exp_pos _).le
 obtain ⟨y,hy⟩:=hn
 let r:=fun x=>reprZ F (dil m x - dil m y)
 have hh (x) (h:x∈rm.sheet U m):dil m x∈integral F:=
  qoE (rm.qnp hu h dvd_rfl
   ((qcH hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
 have he (x) (h:x∈rm.sheet U m):F.evalC (r x)=dil m x - dil m y:=
  qjl ((integral F).sub_mem (hh x h) (hh y hy))
 have hi:Set.InjOn r ↑(rm.sheet U m):=by
  intro x hx z hz e
  have e':=congrArg F.evalC e
  rw [he x hx,he z hz] at e'
  exact qiG (qcH hm).1 (k96.mp e')
 have hb:jd.qaT 1 ((rm.sheet U m).image r) (fun σ=>H+f σ):=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=k45.mp hz
  refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ=> ?_⟩
  rw [←qiU,he x hx,qbg _ (in_K (hh x hx)) (in_K (hh y hy)),
   qeo _ (rm.field (hu (k44.mp hx).1)),
   qeo _ (rm.field (hu (k44.mp hy).1)),←k71,norm_mul,Complex.norm_natCast,exp_add]
  exact k60 (qcH hm).2
   (h x (k44.mp hx).1 y (k44.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
 have hf : ∑ σ:F.K →+* ℂ,(H+f σ)≤ logN (1:Ideal (𝓞 F.K))+(X+2*H^2):=by
  rw [sum_add_distrib,k101,k15,Embeddings.card,nsmul_eq_mul,logN,map_one,
   Nat.cast_one,log_one]
  change (F.degree:ℝ)*H+_≤_
  nlinarith [rm.dim,rm.min]
 have heq:deg F.K=(F.degree:ℝ):=rfl
 have hv:deg F.K*delta F.K/2≤ X+2*H^2:=by
  rw [heq]
  nlinarith [rm.dim,rm.disc,rm.min,qei F]
 have hbound:=jd.qhw one_ne_zero hb hf hv
 rw [card_image_of_injOn hi,heq] at hbound
 apply hbound.trans
 apply exp_le_exp.mpr
 have hp:0≤ delta F.K:=qbT.qek _
 nlinarith [rm.min,rm.dim,qei F]
lemma qlq (rm:Room P F H) {f:(F.K →+* ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hs : ∑ σ,f σ≤ X) (hx:0≤ X) :
  (U.card:ℝ)≤ exp (X+5*H^2):=by
 apply k40 (b:=((names H).card:ℝ)*exp (X+4*H^2))
 ·rw [←nsmul_eq_mul,←k101,card_eq_sum_card_fiberwise
   (f:=rm.den) (t:=names H) (s:=U) (fun _ hx=>rm.name (hu hx)),Nat.cast_sum]
  exact k104 (fun _ hm=>qno rm h hu hm hs hx)
 apply (k62 (qlg _) (exp_pos _).le).trans
 rw [←exp_add,exp_le_exp]
 nlinarith [rm.min]
end qj
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {x y:ℂ} {s:qr} {H X K:ℝ} {F:qf}
variable {a:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
namespace qj
def width (P:Finset ℂ) (F:qf) (H X:ℝ):=
 radius F H (L P.card)*exp (-X)
def Close (F:qf) (H X:ℝ) (P:Finset ℂ) (s:qr):=
 ∃ σ:F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X
lemma qoF (P:Finset ℂ) (F:qf) (H X:ℝ):0 < width P F H X:=
 k69 (exp_pos _) (exp_pos _)
lemma qeg (rm:Room P F H) (hx:x∈P) (hy:y∈P)
  (σ:F.K →+* ℂ) :
  ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card):=by
 apply (norm_sub_le _ _).trans
 rw [two_mul]
 exact k1 (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
lemma qfS (P:Finset ℂ) (F:qf) (H:ℝ) (a:ℝ) :
  a*radius F H (L P.card)≤ exp (H+stretch F (L P.card)+a):=by
 rw [radius,exp_add (H+stretch F _),k56 a]
 exact k61 (by linarith [k6 a]) (exp_pos _).le
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {s:qr} {H K:ℝ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
namespace qj
lemma qds (rm:Room P F H) (hs:s∈P ×ˢ P):vec s∈F.K:=
 F.K.sub_mem (rm.field (k50.mp hs).2) (rm.field (k50.mp hs).1)
lemma qcM (P:Finset ℂ):P.offDiag⊆P ×ˢ P:=fun _ hs =>
 k50.mpr ⟨(k48.mp hs).1,(k48.mp hs).2.1⟩
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
structure qt (P:Finset ℂ) (F:qf) (θ:ℝ) where
 room:Room P F (exp (3*θ))
 many:2≤ P.card
 space:exp (1000000000000*θ)≤ L P.card
 few:ratio P≤1
 deg:(F.degree:ℝ)≤θ^3
 nonreal:jU F
end qj
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
lemma qt.Lpos (ctx:qt P F θ):0 < L P.card:=
 (exp_pos _).trans_le ctx.space
lemma qt.npos (ctx:qt P F θ):0 < (P.card:ℝ):=
 by exact_mod_cast lt_of_lt_of_le (by decide:0 < 2) ctx.many
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {n:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
namespace qE
open Spin
lemma exp_W (hl:0 < L n):exp (W n)=L n:=exp_log hl
end qE
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {x:ℂ} {c:qe} {H K:ℝ} {F:qf}
variable {u:ℂ} {h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
namespace qj
namespace qE
open Spin
variable {o:Bool}
lemma qok (hx:x∈F.K) (o:Bool):twist o x∈F.K:=by
 cases o
 ·exact hx
 exact F.stable _ hx
lemma qol (hx:x≠0) (o:Bool):twist o x≠0:=by
 cases o
 ·exact hx
 exact (map_ne_zero (starRingEnd ℂ)).mpr hx
lemma qlf (rm:Room P F H) (hc:c∈All P) (o:Bool):(move o c).u∈F.K:=by
 obtain ⟨h,h',_⟩:=jZ.mp hc
 have he:(move o c).u=vec c.2/twist o (vec c.1):=
  (eq_div_iff (qol (qah h) o)).mpr (qnm o hc).symm
 rw [he]
 exact F.K.div_mem (qds rm (qcM _ h')) (qok (qds rm (qcM _ h)) _)
end qE
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {c:qe} {H K:ℝ} {F:qf}
variable {u:ℂ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
variable {rm:Room P F H}
namespace qj
namespace qE
open Spin
variable {o:Bool}
structure Angle (F:qf) (u:ℂ):Prop where
 field:u∈F.K
 unit : ‖u‖ = 1
 nonreal:jU F
lemma qhf (rm:Room P F H) (hf:jU F) (hc:c∈All P) (o:Bool) :
  Angle F (move o c).u:=⟨qlf rm hc o,qoo o hc,hf⟩
end qE
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
namespace qE
open Spin
namespace vW
def base (P:Finset ℂ):=L P.card*P.card^3
lemma jq (ctx:qt P F θ):0 < base P:=
 k69 ctx.Lpos (k83 ctx.npos _)
end vW
end qE
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {t:ℂ} {C K:ℝ} {m n:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
variable {α:Type}
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
namespace qq
open qa.Scale qE
variable {q:ℝ}
structure jz (n:ℕ) (θ q C:ℝ):Prop extends Large n q C where
 lower:1000000*θ≤ q
 upper:q≤2000000*θ
set_option maxHeartbeats 1600000 in
lemma qdS (ht:1≤θ) (hn:n = ⌈big 100000000 θ⌉₊) :
  1000000*θ≤ W n/100∧W n/100≤2000000*θ:=by
 have h₁:big 100000000 θ≤ n:=hn.symm ▸ (Nat.le_ceil _)
 have h₂:(n:ℝ)≤ big 100000000 θ+1:=by rw [hn]; exact (Nat.ceil_lt_add_one (exp_pos _).le).le
 have h₃:1≤ big 100000000 θ:=one_le_exp_iff.mpr (exp_pos _).le
 have hp:0 < n:=Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
 have hl:0 < L n:=Real.log_pos (by linarith)
 have he:big 100000000 θ≤ exp (exp (W n)):=by
  rw [exp_W hl,qcr hp]
  linarith
 have he':exp (exp (W n))≤ big 200000000 θ:=by
  rw [exp_W hl,qcr hp]
  have ha:(2:ℝ)≤ exp (100000000*θ):=by linarith [k6 (100000000*θ)]
  have hb:4≤ big 100000000 θ:=by
   unfold big
   linarith [k6 (exp (100000000*θ)),k6 (100000000*θ)]
  have hh:big 100000000 θ*big 100000000 θ≤ big 200000000 θ:=by
   rw [big,big,←exp_add,exp_le_exp,show 200000000*θ=100000000*θ+100000000*θ by ring,exp_add]
   nlinarith
  nlinarith
 unfold big at he he'
 simp only [exp_le_exp] at he he'
 constructor <;> linarith
end qq
end qj
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {F:qf}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
namespace qq
open qa.Scale qE
variable {q:ℝ}
def jO (P:Finset ℂ) (q:ℝ):=vW.base P*exp (-(100*q))
lemma qbV (ctx:qt P F θ) (q:ℝ):0 < jO P q:=
 k69 (vW.jq ctx) (exp_pos _)
end qq
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P U:Finset ℂ} {z:ℂ} {C R K:ℝ} {n:ℕ} {F:qf}
variable {a T:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
variable {α:Type}
open qm
namespace Wide
open qx
variable {I:Ideal (𝓞 F.K)}
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
namespace qq
open qa.Scale qE
variable {q:ℝ}
variable {R:Finset qe}
def thick (P:Finset ℂ) (q:ℝ) (R:Finset qe):=
 (P ×ˢ P).filter fun a=>exp (850*q)*P.card*L P.card < ((R.filter (fun z=>left z=a)).card:ℝ)
set_option maxHeartbeats 1600000 in
lemma qnY (hr:Large n q C) (hC:qn C) (ctx:qt P F θ) (hR:R⊆all P) :
  ((thick P q R).card:ℝ)≤(exp (-200*q)^2*P.card)^2:=by
 let T:=thick P q R
 have hb:T.card*(exp (850*q)*P.card*L P.card)≤(R.card:ℝ):=by
  rw [←nsmul_eq_mul,←k101]
  apply k40 (k104 fun a ha=>(k44.mp (show a∈thick P q R from ha)).2.le)
  rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (k11 (filter_subset ..))
 have hn:0 < (P.card:ℝ):=ctx.npos
 have hL:=ctx.Lpos
 have hu:=Nat.cast_le (α:=ℝ) |>.mpr (k11 hR)
 apply k35 _ (by positivity:0 < exp (850*q)*P.card*L P.card)
 apply hb.trans
 apply (hu.trans (hC.qiY hr.const.nonneg _)).trans
 have he:16*C≤ exp (-200*q)^4*exp (850*q):=by
  rw [←exp_nat_mul,←exp_add]
  have hc:=hr.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hr.size]
 convert k62 he (k67 (k82 hn.le 3) hL.le) using 1 <;> ring
set_option maxHeartbeats 1600000 in
lemma qnX (hr:Large n q C) (hC:qn C) (ctx:qt P F θ) (hR:R⊆all P)
  (hG : ∀ z∈R,qD P (middle q) (ofPair z)) :
  ((R.filter (fun z=>left z∈thick P q R)).card:ℝ)≤ jO P q:=by
 let T:=thick P q R
 have ht:T⊆P ×ˢ P:=filter_subset ..
 have hc:T.card≤ P.card^2:=by simpa [sq] using k11 ht
 let U:=R.filter fun z=>left z∈T
 have hu:U⊆R:=filter_subset ..
 have hb:=hC.marked hr.const.nonneg hr.qfd (hu.trans hR)
  (fun _ hz=>hG _ (hu hz)) (I:={Unit.unit}) (fun _=>T)
  (fun _ _=>ht) (fun _=>()) (fun _ hz=>⟨by simp,(k44.mp hz).2⟩)
  (by simpa) hr.Hδ (exp_pos _).le (fun _ _=>qnY hr hC ctx hR)
 apply hb.trans
 rw [jO,vW.base]
 have he:32*exp (-200*q)*C≤ exp (-(100*q)):=by
  have hc':=hr.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hr.size]
 convert k62 he (k67 ctx.Lpos.le (k82 ctx.npos.le 3)) using 1 <;> ring
end qq
end qj
end Wide
end qh
end qa.qd
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P U:Finset ℂ} {z:ℂ} {s:qr} {C R:ℝ} {n:ℕ} {F:qf}
variable {a h:ℝ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
namespace qq
open qa.Scale qE
variable {q:ℝ}
variable {R:Finset qe}
structure Batch (P:Finset ℂ) (q:ℝ) (R:Finset qe):Prop where
 all_mem:R⊆all P
 mid : ∀ z∈R,qD P (middle q) (ofPair z)
 large:jO P q < R.card
 light : ∀ a,((R.filter (fun z=>left z=a)).card:ℝ)≤ exp (850*q)*P.card*L P.card
set_option maxHeartbeats 1600000 in
lemma qgA (hr:Large n q C) (hC:qn C) (ctx:qt P F θ)
  (hR:R⊆all P) (hm : ∀ z∈R,qD P (middle q) (ofPair z))
  (hb:2*jO P q < R.card) : ∃ U⊆R,Batch P q U:=by
 let U:=R.filter (fun z=>left z ∉ thick P q R)
 have hu:U⊆R:=filter_subset ..
 refine ⟨U,hu,hu.trans hR,fun _ hz=>hm _ (hu hz),?_,?_⟩
 ·have hh:=qnX hr hC ctx hR hm
  have ht:=congrArg (Nat.cast (R:=ℝ))
   (k10 (s:=R) (fun z=>left z∈thick P q R))
  rw [Nat.cast_add] at ht
  unfold U
  linarith
 intro a
 by_cases h : ∃ z∈U,left z=a
 ·obtain ⟨z,hz,rfl⟩:=h
  have hl:=(qM.mp (jj (hR (hu hz)))).1
  refine (Nat.cast_le.mpr (k11 (filter_subset_filter _ hu))).trans (k37 ?_)
  exact fun he=>(k44.mp hz).2 (k44.mpr ⟨hl,he⟩)
 push Not at h
 rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
 have:=ctx.Lpos
 positivity
end qq
end qj
end Wide
end qh
end qa.qd
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qs
variable {P:Finset ℂ} {x z:ℂ} {c:qe} {C R X Y:ℝ} {m n r:ℕ} {F:qf}
variable {a b d h:ℝ} {j:ℕ}
open NumberField qa.qp
open scoped nonZeroDivisors
namespace qh
variable {α:Type}
open qm
namespace Wide
open qx
namespace qj
variable {θ:ℝ}
variable {ctx:qt P F θ}
namespace qq
open qa.Scale qE
variable {q:ℝ}
variable {R:Finset qe}
open Law
namespace Batch
open qa.Scale.qv
variable (st:Batch P q R)
include st in
lemma nonempty:R.Nonempty:=by
 have hl:0≤ L P.card:=by
  by_cases h:P.card=0
  ·simp [L,h]
  exact (L_pos (by omega:1≤ P.card)).le
 have hh:0≤ jO P q:=by unfold jO vW.base; positivity
 exact k12.mp (Nat.cast_pos (α:=ℝ) |>.mp (hh.trans_lt st.large))
def law:=Law.uniform R st.nonempty
include st in
lemma jj (hz:c∈R):left c∈P ×ˢ P:=
 (qM.mp (qc.jj (st.all_mem hz))).1
include st in
lemma full (ctx:qt P F θ) :
  3*log P.card+W P.card - 100*q≤ log R.card:=by
 apply k40 _ (Real.log_le_log (qbV ctx q) st.large.le)
 have hp:=ctx.npos
 have hl:=ctx.Lpos
 rw [jO,vW.base,Real.log_mul (by positivity) (exp_pos _).ne',
  Real.log_mul hl.ne' (by positivity),log_exp,Real.log_pow,W]
 push_cast; linarith
lemma pair (ctx:qt P F θ) (hr:Large n q C) :
  2*log P.card - 1001*q≤ st.law.ent left:=by
 apply k40 _ (qjK (r:=850*q+log P.card+W P.card) st.nonempty left ?_)
 ·linarith [st.full ctx,hr.ge]
 intro a
 rw [exp_add,exp_add,exp_log ctx.npos,exp_W ctx.Lpos]
 exact qdz (st.light a)
lemma qiC (ctx:qt P F θ) (hr:Large n q C) :
  st.law.info source target≤1001*q:=by
 have h₁:st.law.ent source≤ log P.card:=
  st.law.qbj fun _ hz=>(k50.mp (st.jj hz)).1
 have h₂:st.law.ent target≤ log P.card:=
  st.law.qbj fun _ hz=>(k50.mp (st.jj hz)).2
 have h₃:2*log P.card - 1001*q≤ st.law.ent (joint source target):=st.pair ctx hr
 unfold Law.info
 linarith
variable {α:Type*}
set_option maxHeartbeats 1600000 in
lemma qjf (ctx:qt P F θ) (hr:Large n q C) (X:ℂ→α) {d:ℝ}
  (hb : ∀ a,((P.filter fun x=>X x=a).card:ℝ)≤ exp (-d)*P.card) :
  2*d - 1001*q≤ st.law.ent (joint (X ∘ source) (X ∘ target)):=by
 let Y:=joint (X ∘ source) (X ∘ target)
 have hn:0 < (P.card:ℝ):=ctx.npos
 have he : ∀ j∈st.law.values Y,
   ((st.law.after left Y j).card:ℝ)≤ exp (2*(-d+log P.card)):=by
  rintro ⟨a,b⟩ _
  have hs:st.law.after left Y (a,b) ⊆
     (P.filter fun x=>X x=a) ×ˢ (P.filter fun x=>X x=b):=by
   intro m hm
   obtain ⟨z,hz,hy,rfl⟩:=st.law.qV.mp hm
   have hh:=k50.mp (st.jj hz)
   exact k50.mpr ⟨k44.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
     k44.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
  apply (Nat.cast_le.mpr (k11 hs)).trans
  rw [k13,Nat.cast_mul,two_mul,exp_add,exp_add,exp_log hn]
  exact k60 (hb _) (hb _) (Nat.cast_nonneg _) (by positivity)
 have hh:=(st.pair ctx hr).trans (st.law.qet he)
 change _≤ st.law.ent Y
 linarith
end Batch
end qq
end qj
end Wide
end qh
end qa.qd
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf}
set_option maxHeartbeats 1600000 in
lemma charge (h:Large n q C) (ctx:qt P F θ) {a:ℝ} (hc:0 < C)
  (ha:3*Real.log P.card+W P.card-100*q≤ a) :
  loss P.card (binLimit q) C a≤302*q:=by
 have hn:=ctx.npos
 have hl:=ctx.Lpos
 have hb:=h.qdL
 have he:=h.const
 have hf:qc.fee P.card (binLimit q) C≤ exp (50*q+W P.card):=by
  rw [qc.fee,exp_add,qE.exp_W hl]
  refine k62 ?_ hl.le
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [h.ge])]
  linarith [h.size]
 have hf':0 < qc.fee P.card (binLimit q) C:=by rw [qc.fee]; positivity
 have hg:16*C*P.card^3*L P.card≤ exp (50*q+3*Real.log P.card+W P.card):=by
  rw [exp_add,qE.exp_W hl]
  refine k62 ?_ hl.le
  have hb':Cap P.card (Real.log P.card):=⟨hn.le,(exp_log hn).symm.le⟩
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
 have hg':0 < 16*C*P.card^3*L P.card:=by positivity
 unfold loss
 linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (50*q+W P.card),
  log_exp (50*q+3*Real.log P.card+W P.card),h.ge]
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {γ ι β:Type} [Fintype γ] [Fintype ι] [Fintype β] {R:Finset qe}
omit [Fintype β] in
set_option maxHeartbeats 1600000 in
lemma Batch.vH {L:qi K ι} {o:γ→ℕ}
  {f:ℂ→ qb.qY γ ι} {t:qc→γ→ K} {V:qe→β}
  (s:Batch P q R) (h:Large n q C) (hc:0 < C)
  (ctx:qt P F θ) (hC:qn C)
  (hg:GapAt K q) (hb:(100*q)^2≤(Fintype.card γ:ℝ))
  (hp:Trial L h.widths o s.law f t V)
  (hN:Trial.qak h.widths s.law f (binLimit q))
  {α:Type} (J:qe→α)
  (hJ : ∀ x∈s.law.space, ∀ z∈s.law.space,J x=J z →
   ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
  (hd:qR γ ι*level q 30 - 1≤ s.law.cond (fine f) (joint J V)) :
  False:=by
 obtain ⟨B,hB,hg'⟩:=hg.get h
 have ht:=hp.bound hg' hB hC hc h.qfd (k40 (by decide:1≤2) ctx.many)
  s.all_mem s.mid h.qkx hN J hJ hd
 rw [k8] at ht
 have hu:=charge h ctx hc (a:=s.law.ent id)
  (by rw [Batch.law,Law.qcq]; exact s.full ctx)
 have h₁:10000*q≤ Fintype.card γ*(1/q):=by
  rw [←k57,k30 h.posq]
  linarith only [hb]
 linarith only [ht,hu,h₁,s.qiC ctx h,h.ge]
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qe}
def flat (z:ℂ→γ→ Coord ι) (x:ℂ):γ × ι→ℝ:=fun i=>z x i.1 i.2
structure vc (P:Finset ℂ) (q T:ℝ) (z:ℂ→γ→ Coord ι):Prop where
 many:(100*q)^2≤(Fintype.card γ:ℝ)
 size:(Fintype.card ((γ × ι) ⊕ (γ × ι)):ℝ)≤ level q 2
 lo:level q 400≤ T
 hi:T≤ level q 2300
 diameter : ∀ x∈P, ∀ y∈P, ∀ i, |flat z x i - flat z y i| ≤ exp (T/level q 100)
 population : ∀ a,((P.filter (fun x=>Mesh.bin T 0 (flat z x)=a)).card:ℝ) ≤
  exp (2*(T/level q 60) - Fintype.card (γ × ι)*T)*P.card
namespace vc
variable {T:ℝ} {z:ℂ→γ→ Coord ι} (D:vc P q T z)
include D in
lemma qnU (h:Large n q C) (ctx:qt P F θ) (s:Batch P q R) :
  Fintype.card ((γ × ι) ⊕ (γ × ι))*T - 4*(T/level q 60) - 1001*q ≤
   s.law.ent (Mesh.bin T 0 ∘ joined (flat z)):=by
 let X:=Mesh.bin T 0 ∘ flat z
 have hv:=s.qjf ctx h X
  (d:=Fintype.card (γ × ι)*T - 2*(T/level q 60))
  (fun a=>by
   rw [neg_sub]
   exact qdz (D.population a))
 refine k40 ?_ (hv.trans (s.law.vl ?_))
 ·rw [Fintype.card_sum,Nat.cast_add]; linarith only
 intro x hx y hy he
 apply Prod.ext
 ·ext1 i
  exact congrFun he (Sum.inl i)
 ext1 i
 exact congrFun he (Sum.inr i)
include D in
lemma qep (s:Batch P q R)
  (x) (hx:x∈s.law.space) (y) (hy:y∈s.law.space) (i) :
  |joined (flat z) x i - joined (flat z) y i| ≤ exp (T/level q 100):=by
 have hx':=Finset.mem_product.mp (s.jj hx)
 have hy':=Finset.mem_product.mp (s.jj hy)
 cases i with
 | inl j=>exact D.diameter _ hx'.1 _ hy'.1 j
 | inr j=>exact D.diameter _ hx'.2 _ hy'.2 j
include D in
lemma room (h:Large n q C) {d:ℝ} (hd:d < T) :
  exp (d+level q 30)*exp (T/level q 100)≤ exp (3*T):=by
 have ht:=(qz ..).trans_le D.lo
 have h₁:=h.jH (show (30:ℝ)≤400 by norm_num)
 have h₂:T/level q 100≤ T:=div_le_self ht.le
  (by linarith [h.tall (show (1:ℝ)≤100 by norm_num)])
 rw [←exp_add,exp_le_exp]
 linarith [D.lo]
end vc
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C:ℝ} {n:ℕ} {K:Type} [RCLike K] {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qe}
def endsAt (z:ℂ→γ→ Coord ι) (x y:qe) (i:γ):qb.Block ι:=
 (z (qv.source x) i - z (qv.source y) i,z (qv.target x) i - z (qv.target y) i)
structure qam (R:Finset qe) (L:qi K ι) (D:qg)
  (z:ℂ→γ→ Coord ι) (t:qc→γ→ K):Prop where
 regular : ∀ x∈R, ∀ i,L.qu D (t (ofPair x) i)
 graph : ∀ x∈R, ∀ y∈R,ofPair x=ofPair y → ∀ i,
  normal (t (ofPair x) i) (L.frame (endsAt z x y i))=0
set_option maxHeartbeats 1600000 in
lemma qjn {L:qi K ι} {D:qg} {u:K}
  (hr:L.qu D u) {Z:qb.Block ι} (he:normal u (L.frame Z)=0)
  {r:ℝ} {v:Tile ι} (hv : ‖point v - r • Z‖ ≤ 1) :
  ‖normal u (L.center v)‖ ≤ exp (5*D.k):=by
 have hh : ‖normal u (L.frame (r • Z))‖ ≤ 1:=by
  have hx:(L.frame Z).2=u • (L.frame Z).1:=k95.mp he
  rw [map_smul]
  change ‖r • (L.frame Z).2 - u • (r • (L.frame Z).1)‖ ≤ 1
  rw [hx,k85 r u,k98,norm_zero]
  norm_num
 have hg : ‖L.frame (r • Z) - L.center v‖ ≤ 100:=by
  rw [qi.center,norm_sub_rev,←map_sub]
  exact (L.fup _).trans (by linarith)
 apply (norm_le_insert (normal u (L.frame (r • Z))) _).trans
 rw [←map_sub]
 apply k40 (k1 hh ((qbx _ _).trans
  (k60 (k3 hr.norm _) hg (norm_nonneg _)
   (by unfold qg.L; positivity))))
 unfold qg.L
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 simp only [max_eq_right D.kp.le]
 rw [max_eq_right (by linarith [D.kp])]
 linarith [D.big]
lemma qam.trial {z:ℂ→γ→ Coord ι} {t:qc→γ→ K}
  {L:qi K ι} {o:γ→ℕ}
  (h:Large n q C) (s:Batch P q R) (ho:Function.Injective o)
  (hg:qam R L h.widths z t) (d b:ℝ) :
  Trial L h.widths o s.law (tags (Equiv.refl _) (flat z) d b) t (qbI q t):=by
 refine ⟨ho,hg.regular,fun _ _ _ _ hc=>qhX h hc,?_⟩
 intro x hx y hy he i _
 exact qjn (r:=exp d) (hg.regular x hx i) (hg.graph x hx y hy he i)
  (qlJ (Equiv.refl _) (flat z) d b x y i)
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {γ ι:Type} [Fintype γ] [Fintype ι] {R:Finset qe}
set_option maxHeartbeats 1600000 in
lemma vc.exclude [Nonempty ι] {T:ℝ} {z:ℂ→γ→ Coord ι}
  (D:vc P q T z) (h:Large n q C) (ctx:qt P F θ)
  (hC:qn C) (hc:0 < C) (g:GapAt K q)
  (s:Batch P q R) {t:qc→γ→ K} {L:qi K ι}
  (hg:qam R L h.widths z t):False:=by
 let e:=Equiv.refl (γ × ι)
 have he:qR γ ι=Fintype.card ((γ × ι) ⊕ (γ × ι)):=by
  rw [qR,Fintype.card_sum,Fintype.card_prod]; ring
 have hn:(Fintype.card γ:ℝ)≤ level q 2:=by
  apply k40 _ D.size
  rw [←he,qR]
  exact_mod_cast Nat.le_mul_of_pos_right _ (by have:=Fintype.card_pos (α:=ι); omega)
 have hv:=qhY h hn (p:=s.law) (t:=t) (fun x hx i=>(hg.regular x hx i).norm)
 obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩:=
  Mesh.qhO h D.lo D.size (D.qep s) hv (D.qnU h ctx s)
 let w:=level q 30
 let f:=tags e (flat z) (d+w) b
 let J:=Mesh.bin d a ∘ joined (flat z)
 let o (i:γ):=((Fintype.equivFin γ) i).val
 have ho:Function.Injective o:=fun _ _ he=>(Fintype.equivFin γ).injective (Fin.ext he)
 have hs:=hg.trial h s ho (d+w) b
 have h₁:Trial.qak h.widths s.law f (binLimit q):=by
  apply qhA (M:=3*T)
  ·change level q 30≤3*T
   linarith [D.lo,h.jH (show (30:ℝ)≤400 by norm_num),qz q 30]
  ·intro x hx y hy i
   exact qgs e (exp_pos _).le (fun k =>
     (k61 (D.qep s x hx y hy k) (exp_pos _).le).trans
      (D.room h hd)) _
  apply h.qkA D.hi
  rw [he]; exact D.size
 refine s.vH h hc ctx hC g D.many hs h₁ J ?_ ?_
 ·intro x _ y _ hxy i
  apply qgs e (exp_pos _).le _ i
  intro j
  rw [exp_add,k56 (exp d),k55]
  exact k65 (exp_pos _).le
   (Mesh.vN (t:=d) (a:=a) (u:=joined (flat z) x) (v:=joined (flat z) y) hxy j)
 rw [he]
 apply hk.trans_eq
 exact s.law.qdZ (fun _ _ _ _ _=>(qnQ e).symm)
end qa.qd.qh.Wide.qj.qq
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {θ:ℝ} {F:qf} {K:Type} [RCLike K]
open Finset NumberField qa.qp qm qL qy qE
variable {σ:F.K →+* ℂ} {c c':qe} {x y:ℂ} {H r:ℝ}
def readout (r:ℝ) (σ:F.K →+* ℂ) (x:ℂ):=embAt σ x/(r:ℂ)
lemma qmz (hr:0 < r) (σ:F.K →+* ℂ) (x y:ℂ) :
  ‖embAt σ x - embAt σ y‖ = r * ‖readout r σ x - readout r σ y‖:=by
 rw [readout,readout,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
 field_simp
lemma qcW (rm:Room P F H) (hx:x∈P) (σ:F.K →+* ℂ) :
  ‖readout (radius F H (L P.card)) σ x‖ ≤ 1:=by
 have hr:0 < radius F H (L P.card):=exp_pos _
 rw [readout,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,k20 hr]
 exact picked (rm.cap _ hx) _
lemma vM (σ:F.K →+* ℂ) (r:ℝ) (x:ℂ) :
  readout r (post σ) x=conj (readout r σ x):=by
 rw [readout,readout,map_div₀,Complex.conj_ofReal]
 rfl
lemma qfX (h:post σ=σ) (r:ℝ) (x:ℂ) :
  ((readout r σ x).re:ℂ)=readout r σ x:=by
 have hm:=vM σ r x
 rw [h] at hm
 exact Complex.conj_eq_iff_re.mp hm.symm
lemma angle (ctx:qt P F θ) (hc:c∈all P) :
  qE.Angle F (ofPair c).u:=qhf ctx.room ctx.nonreal hc false
set_option maxHeartbeats 1600000 in
lemma qcX (ctx:qt P F θ) (hc:c∈all P) (hc':c'∈all P)
  (he:ofPair c=ofPair c') (r:ℝ) (σ:F.K →+* ℂ) :
  readout r σ (qv.target c) - readout r σ (qv.target c') =
   qG σ (ofPair c)*(readout r σ (qv.source c) - readout r σ (qv.source c')):=by
 obtain ⟨hx,hg⟩:=qM.mp (qc.jj hc)
 obtain ⟨hx',hg'⟩:=qM.mp (qc.jj hc')
 rw [←he] at hg'
 have hi:qv.target c - qv.target c' =
   (ofPair c).u*(qv.source c - qv.source c'):=by
  change (left c).2 - (left c').2=(ofPair c).u*((left c).1 - (left c').1)
  rw [←hg,←hg',qc.act,qc.act,add_sub_add_right_eq_sub,k71]
 have h₁:qv.source c∈F.K:=ctx.room.field (k50.mp hx).1
 have h₂:qv.target c∈F.K:=ctx.room.field (k50.mp hx).2
 have h₁':qv.source c'∈F.K:=ctx.room.field (k50.mp hx').1
 have h₂':qv.target c'∈F.K:=ctx.room.field (k50.mp hx').2
 unfold readout
 rw [←sub_div,←sub_div,←qbg σ h₂ h₂',←qbg σ h₁ h₁',hi,
  qck σ (angle ctx hc).field (F.K.sub_mem h₁ h₁'),k57]
 rfl
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K]
open Finset NumberField qa.qp qm qL qy qE
variable {σ:F.K →+* ℂ} {c:qe} {H r:ℝ}
set_option maxHeartbeats 1600000 in
lemma qgj (ctx:qt P F θ) (hc:c∈all P)
  (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ:F.K →+* ℂ) :
  ‖qG σ (ofPair c)‖ ≤ 2*exp (exp (10*θ)):=by
 let r:=radius F (exp (3*θ)) (L P.card)
 obtain ⟨hc₁,hc₂,_⟩:=jZ.mp hc
 have h₁:vec c.2=(ofPair c).u*vec c.1:=
  (k21 _ (qah hc₁)).symm
 have hx:embAt σ (vec c.2)=qG σ (ofPair c)*embAt σ (vec c.1):=by
  rw [h₁,qck σ (angle ctx hc).field (qds ctx.room (qcM _ hc₁))]
  rfl
 have hu : ‖embAt σ (vec c.2)‖ ≤ 2*r:=by
  obtain ⟨ha,hb,_⟩:=k48.mp hc₂
  rw [vec,qbg _ (ctx.room.field hb) (ctx.room.field ha)]
  exact qeg ctx.room hb ha _
 rw [hx,norm_mul] at hu
 have hh:r*exp (-exp (10*θ)) ≤ ‖embAt σ (vec c.1)‖:=
  k36 fun h=>hn ⟨σ,h⟩
 apply k35 _ (qoF P F (exp (3*θ)) (exp (10*θ)))
 refine ((k61 hh (norm_nonneg _)).trans hu).trans_eq ?_
 unfold qj.width r
 rw [exp_neg]
 field_simp
set_option maxHeartbeats 1600000 in
lemma moderate (ctx:qt P F θ) (H:jz n θ q C)
  (hc:c∈all P) (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ:F.K →+* ℂ) :
  qao q (qG σ (ofPair c)):=by
 have hh:2*exp (exp (10*θ))≤ exp (level q 10/100):=by
  have hw:exp (10*θ)≤ level q 1:=exp_le_exp.mpr (by linarith [H.lower,H.size])
  refine (k62 (by linarith [k6 1]:2≤ exp 1)
   (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith [H.step (show (1:ℝ)+1≤10 by norm_num),H.tall (show (1:ℝ)≤1 from k38)]
 refine ⟨((qgj ctx hc hn σ).trans hh).trans (exp_le_exp.mpr
  (by linarith [qz q 10])),?_⟩
 have ha:=angle ctx hc
 have hu:=(qgj ctx hc hn (pre F.stable σ)).trans hh
 rw [qcS F.stable σ ha.unit,norm_inv] at hu
 have hne:qG σ (ofPair c)≠0:=by
  intro he
  have he':=qcy ha.field
  rw [show into F.K (ofPair c).u=0 from σ.injective (he.trans (map_zero σ).symm)] at he'
  have ht:=ha.unit
  simp [←he'] at ht
 exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)).mp hu
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K]
open Finset NumberField qm qL qy qE
variable {σ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {x y:ℂ} {H T:ℝ}
set_option maxHeartbeats 1600000 in
lemma qnw (rm:Room P F H) (hp:1≤ P.card)
  (ht:0≤ T) (ht':F.degree*T≤ L P.card)
  {V:Finset ℂ} (hv:V⊆P)
  (hu : ∀ x∈V, ∀ y∈V, ∀ σ∈U,
   ‖readout (radius F H (L P.card)) σ x - readout (radius F H (L P.card)) σ y‖ ≤
     2*exp (-T)) :
  (V.card:ℝ)≤ exp (10*H^2-U.card*T)*P.card:=by
 let f:=fun σ:F.K →+* ℂ=>H+stretch F (L P.card)+2 - (if σ∈U then T else 0)
 have hh:Fits F f V:=by
  intro x hx y hy σ
  unfold f
  split
  ·rename_i hσ
   have hr:0 < radius F H (L P.card):=exp_pos _
   rw [qmz hr,k94 _ T,exp_add _ (-T)]
   refine (k61 (hu x hx y hy σ hσ) hr.le).trans ?_
   rw [←k55,k56 _ 2]
   exact k62 (qfS P F H 2) (exp_pos _).le
  rw [k99]
  exact (qeg rm (hv hx) (hv hy) σ).trans (qfS P F H 2)
 have hsum : ∑ σ,f σ≤ L P.card+3*H^2-U.card*T:=by
  unfold f
  rw [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,Finset.univ_inter,
   k101,k15,Embeddings.card,nsmul_eq_mul,k101,nsmul_eq_mul]
  change (F.degree:ℝ)*_ - _≤_
  nlinarith [rm.dim,rm.min,qnN F (L P.card)]
 have hn:U.card≤ F.degree:=by
  have h:=card_le_univ U
  rw [Embeddings.card] at h; exact h
 have hX:0≤ L P.card+3*H^2-U.card*T:=by
  nlinarith [k62 (Nat.cast_le.mpr hn) ht]
 refine (qlq rm hh hv hsum hX).trans ?_
 calc
  _≤ exp (10*H^2-U.card*T-1)*exp (L P.card):=by
   rw [←exp_add,exp_le_exp]; nlinarith [rm.min]
  _≤_:=by
   rw [qcr hp,exp_sub]
   field_simp
   linarith [k6 1]
set_option maxHeartbeats 1600000 in
lemma qeN (ctx:qt P F θ) (h:jz n θ q C) :
  (F.degree:ℝ)≤ level q 1 ∧
  F.degree*level q 450≤ L P.card ∧
  10*exp (3*θ)^2≤2*(level q 450/level q 60):=by
 have h₀:(F.degree:ℝ)≤ level q 1:=ctx.room.dim.trans
  (exp_le_exp.mpr (by linarith [h.lower,h.size]))
 refine ⟨h₀,?_,?_⟩
 ·refine (k62 h₀ (qz _ _).le).trans ?_
  refine k40 ?_ ctx.space
  rw [level,level,←exp_add,exp_le_exp]
  linarith [h.upper,h.size]
 have he:10*exp (3*θ)^2≤ level q 1:=by
  refine (k62
   (by linarith [k6 10]:10≤ exp 10) (k90 _)).trans ?_
  rw [sq,←exp_add,←exp_add,level,exp_le_exp]
  linarith [h.lower,h.size]
 refine he.trans ?_
 rw [level,level,level,←exp_sub]
 exact k40 (exp_le_exp.mpr (by linarith [h.ge])) (k33
  (exp_pos _).le (by norm_num))
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {ι:Type} [Fintype ι]
open Finset NumberField qm qL qy qE
variable {σ τ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {x y:ℂ}
structure jN (F:qf) (n:ℕ) (U:Finset (F.K →+* ℂ)):Prop where
 number:U.card=qL.count n
 separate:(U:Set _).PairwiseDisjoint (orbit F.stable)
lemma jN.small (_s:jN F n U):U.card≤ F.degree:=by
 have hh:=card_le_univ U
 rw [Embeddings.card] at hh
 exact hh
lemma jN.large (s:jN F n U) (h:Large n q C) :
  (100*q)^2≤(Fintype.card U:ℝ):=by
 have hw:W n=100*q:=by rw [W,h.log,log_exp]
 rw [Fintype.card_coe,s.number,←hw]
 exact Nat.le_ceil _
set_option maxHeartbeats 1600000 in
lemma qfs (ctx:qt P F θ) (h:jz n θ q C)
  (s:jN F n U) (z:ℂ→ U→ Coord ι)
  (hd : ∀ i:U,Fintype.card ι≤(orbit F.stable i.val).card)
  (hb : ∀ x∈P, ∀ i:U, ‖z x i‖ ≤ 1)
  (hh : ∀ x y:ℂ, ∀ i:U, ∀ σ∈orbit F.stable i.val,
   ‖readout (radius F (exp (3*θ)) (L P.card)) σ x -
     readout (radius F (exp (3*θ)) (L P.card)) σ y‖ ≤ 2*‖z x i - z y i‖) :
  vc P q (level q 450) z:=by
 let V:=U.biUnion (orbit F.stable)
 have hv:Fintype.card (U × ι)≤ V.card:=by
  rw [Fintype.card_prod,Fintype.card_coe,show V=_ from rfl,
   card_biUnion s.separate,←k86,←k101]
  exact k104 fun σ hσ=>hd ⟨σ,hσ⟩
 have hv':V.card≤ F.degree:=by
  have hh:=card_le_univ V
  rw [Embeddings.card] at hh
  exact hh
 obtain ⟨h₁,h₂,h₃⟩:=qeN ctx h
 refine ⟨s.large h.toLarge,?_,h.jH (by norm_num),h.jH (by norm_num),?_,?_⟩
 ·rw [Fintype.card_sum,Nat.cast_add]
  have hf:(Fintype.card (U × ι):ℝ)≤ F.degree:=Nat.cast_le.mpr (hv.trans hv')
  linarith [h.step (show (1:ℝ)+1≤2 by norm_num),qz q 1]
 ·rintro x hx y hy ⟨i,j⟩
  have h₄:1≤ level q 450/level q 100:=
   (one_le_div (qz ..)).mpr (h.jH (by norm_num))
  rw [←Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  linarith only [show ‖flat z x (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hx i),
   show ‖flat z y (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hy i),
   k6 (level q 450/level q 100),h₄]
 intro a
 refine k40 ?_ (k62 (exp_le_exp.mpr
  (sub_le_sub h₃ (k62 (Nat.cast_le.mpr hv)
   (qz q 450).le))) (Nat.cast_nonneg _))
 apply qnw ctx.room (k40 (by decide:1≤2) ctx.many)
  (qz _ _).le h₂ (filter_subset _ _)
 intro x hx y hy σ hσ
 obtain ⟨τ,hτ,hσ⟩:=k42.mp hσ
 let i:U:=⟨τ,hτ⟩
 refine (hh _ _ i _ hσ).trans (k61 ?_ (by norm_num))
 apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
 intro j
 rw [Pi.sub_apply,Real.norm_eq_abs,exp_neg,←k74,k30 (exp_pos _),k56]
 exact Mesh.vN ((k44.mp hx).2.trans (k44.mp hy).2.symm) (i,j)
end qa.qd.qh.Wide.qj.qq
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {β:Type} [Fintype β] {A:Finset qc}
open Finset NumberField qm qL qy qE
variable {σ τ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {x y:ℂ} {g:qc} {r:ℝ}
lemma qft {A:ℝ} (hr : ‖readout r σ x - readout r σ y‖ ≤ A)
  (hi : ‖readout r (pre F.stable σ) x - readout r (pre F.stable σ) y‖ ≤ A)
  (ht:τ∈orbit F.stable σ) : ‖readout r τ x - readout r τ y‖ ≤ A:=by
 simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ht
 rcases ht with rfl|rfl|rfl|rfl
 ·exact hr
 ·rw [vM,vM,←map_sub,Complex.norm_conj]
  exact hr
 ·exact hi
 rw [vM,vM,←map_sub,Complex.norm_conj]
 exact hi
def vQ (P:Finset ℂ) (F:qf) (θ:ℝ):=
 radius F (exp (3*θ)) (L P.card)
structure jM (F:qf) (U:Finset (F.K →+* ℂ))
  (a:jc K β) (φ:K →+* ℂ) (r:ℝ)
  (z:ℂ→ U→ Coord (β ⊕ β)) (t:qc→ U→ K):Prop where
 norm : ∀ w:K, ‖φ w‖ = ‖w‖
 number : ∀ i:U,Fintype.card (β ⊕ β)≤(orbit F.stable i.val).card
 fst : ∀ (x) (i:U),φ (a.double (z x i)).1=readout r i.val x
 snd : ∀ (x) (i:U),φ (a.double (z x i)).2=readout r (pre F.stable i.val) x
 slope : ∀ (g) (i:U),φ (t g i)=qG i.val g
namespace jM
variable {a:jc K β} {φ:K →+* ℂ} {t:qc→ U→ K} {z:ℂ→ U→ Coord (β ⊕ β)}
lemma grid (m:jM F U a φ (vQ P F θ) z t)
  (ctx:qt P F θ) (h:jz n θ q C) (s:jN F n U) :
  vc P q (level q 450) z:=by
 unfold vQ at m
 apply qfs ctx h s z m.number
 ·intro x hx i
  apply (a.qbd _).trans
  rw [Prod.norm_def,max_le_iff]
  constructor
  ·rw [←m.norm,m.fst]
   exact qcW ctx.room hx _
  rw [←m.norm,m.snd]
  exact qcW ctx.room hx _
 intro x y i σ hσ
 refine qft (σ:=i.val) ?_ ?_ hσ
 ·rw [←show φ (a.double (z x i)).1=_ from m.fst x i,
   ←m.fst y i,←map_sub,m.norm]
  have he:=(norm_fst_le _).trans (a.qcj (z x i - z y i))
  rw [map_sub] at he
  exact he
 rw [←show φ (a.double (z x i)).2=_ from m.snd x i,←m.snd y i,←map_sub,m.norm]
 have he:=(norm_snd_le _).trans (a.qcj (z x i - z y i))
 rw [map_sub] at he
 exact he
end jM
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {β:Type} [Fintype β] {R:Finset qe}
open Finset NumberField qm qL qy qE
variable {U:Finset (F.K →+* ℂ)} {c c':qe} {x y:ℂ} {r:ℝ}
namespace jM
variable {a:jc K β} {φ:K →+* ℂ} {t:qc→ U→ K} {z:ℂ→ U→ Coord (β ⊕ β)}
lemma applies (m:jM F U a φ r z t) (ctx:qt P F θ)
  (hc:c∈all P) (hc':c'∈all P) (he:ofPair c=ofPair c') (i:U) :
  a.double (z (qv.target c) i - z (qv.target c') i) =
   (t (ofPair c) i*(a.double (z (qv.source c) i - z (qv.source c') i)).1,
   (t (ofPair c) i)⁻¹*(a.double (z (qv.source c) i - z (qv.source c') i)).2):=by
 rw [map_sub,map_sub]
 apply Prod.ext
 ·apply φ.injective
  simp only [Prod.fst_sub,map_sub,map_mul,m.slope,m.fst]
  exact qcX ctx hc hc' he r _
 apply φ.injective
 simp only [Prod.snd_sub,map_sub,map_mul,map_inv₀,m.slope,m.snd]
 have hh:=qcX ctx hc hc' he r (pre F.stable i.val)
 rw [qcS F.stable i.val (angle ctx hc).unit] at hh
 exact hh
lemma chart (m:jM F U a φ r z t) (ctx:qt P F θ)
  (h:jz n θ q C) (hs:R⊆all P)
  (hn : ∀ c∈R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
  qam R a.grid h.widths z t:=by
 have hh (c) (hc:c∈R) (i:U):qao q (t (ofPair c) i):=by
  have hm:=moderate ctx h (hs hc) (hn _ hc) i.val
  rw [←m.slope] at hm
  simpa only [qao,m.norm] using hm
 refine ⟨fun x hx i=>qlb a h.toLarge (hh x hx i),?_⟩
 intro x hx y hy he i
 exact a.qjU (qlc (hh x hx i)) (m.applies ctx (hs hx) (hs hy) he i)
lemma exclude [Nonempty β] (m:jM F U a φ (vQ P F θ) z t)
  (ctx:qt P F θ) (h:jz n θ q C) (hs:qn C)
  (hc:0 < C) (hg:GapAt K q) (s:jN F n U)
  (hR:Batch P q R) (hn : ∀ c∈R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
  False:=
 (m.grid ctx h s).exclude h.toLarge ctx hs hc hg hR (m.chart ctx h hR.all_mem hn)
end jM
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {F:qf} {K:Type} [RCLike K]
open Finset NumberField qm qL qy qE
variable {σ τ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {x:ℂ} {g:qc} {r:ℝ}
lemma qeF (h:jU F) (σ:F.K →+* ℂ):pre F.stable σ≠σ:=by
 intro he
 apply h
 apply AlgEquiv.ext
 intro x
 exact σ.injective (DFunLike.congr_fun he x)
lemma qfu (h:jU F) (σ:F.K →+* ℂ):2≤(orbit F.stable σ).card:=by
 have hs:({pre F.stable σ,σ} : Finset (F.K →+* ℂ))⊆orbit F.stable σ:=by
  intro τ hτ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hτ
  rcases hτ with rfl|rfl <;> simp [orbit]
 have hh:=Finset.card_le_card hs
 simpa [qeF h σ] using hh
lemma qlw (h:jU F) (hr:post σ≠σ) (hc:pre F.stable σ≠post σ) :
  4≤(orbit F.stable σ).card:=by
 have h₁:=qeF h σ
 have h₂:post (pre F.stable σ)≠pre F.stable σ:=by
  intro he
  apply hr
  rw [←qcT F.stable σ] at he
  simpa only [qfL F.stable] using congrArg (pre F.stable) he
 have h₃:post (pre F.stable σ)≠σ:=by
  intro he
  exact hc (by simpa only [qcR] using congrArg post he)
 have h₄:post (pre F.stable σ)≠post σ:=by
  intro he
  apply h₁
  simpa only [qcR] using congrArg post he
 simp [orbit,Ne.symm hr,Ne.symm h₁,Ne.symm h₂,Ne.symm hc,Ne.symm h₃,Ne.symm h₄]
lemma qmB (h:jU F) (hr : ∀ σ∈U,post σ=σ) (r:ℝ) :
  ∃ z t,jM F U axisR Complex.ofRealHom r z t:=by
 let z (x:ℂ) (i:U):=axisR.double.symm
  ((readout r i.val x).re,(readout r (pre F.stable i.val) x).re)
 refine ⟨z,fun g i=>(qG i.val g).re,fun w=>Complex.norm_real w,?_,?_,?_,?_⟩
 ·intro i
  simpa only [Fintype.card_sum,Fintype.card_unit] using qfu h i.val
 ·intro x i
  rw [show z x i=_ from rfl,LinearEquiv.apply_symm_apply]
  exact qfX (hr _ i.property) _ _
 ·intro x i
  rw [show z x i=_ from rfl,LinearEquiv.apply_symm_apply]
  exact qfX (by rw [←qcT F.stable i.val,hr _ i.property]) _ _
 intro g i
 exact Complex.conj_eq_iff_re.mp
  (Complex.conj_eq_iff_im.mpr (qmC (hr _ i.property) g))
lemma qif (h:jU F)
  (hr : ∀ σ∈U,post σ≠σ∧pre F.stable σ≠post σ) (r:ℝ) :
  ∃ z t,jM F U axisC (RingHom.id ℂ) r z t:=by
 refine ⟨fun x i=>axisC.double.symm
  (readout r i.val x,readout r (pre F.stable i.val) x),
  fun g i=>qG i.val g,fun _=>rfl,?_,?_,?_,fun _ _=>rfl⟩
 ·intro i
  simpa only [Fintype.card_sum,Fintype.card_bool] using
   qlw h (hr _ i.property).1 (hr _ i.property).2
 ·intro x i; rw [LinearEquiv.apply_symm_apply]; rfl
 intro x i; rw [LinearEquiv.apply_symm_apply]; rfl
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {R:Finset qe}
open Finset NumberField qm qL qy qE
variable {σ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {c c':qe} {x y:ℂ} {g:qc} {r:ℝ}
def vh (U:Finset (F.K →+* ℂ)) (r:ℝ) (x:ℂ) (i:U):=
 axisC.map.symm (readout r i.val x)
lemma qib (ctx:qt P F θ) (h:jz n θ q C)
  (s:jN F n U) (hu : ∀ σ∈U,pre F.stable σ=post σ) :
  vc P q (level q 450) (vh U (vQ P F θ)):=by
 let r:=vQ P F θ
 apply qfs ctx h s
 ·intro i
  rw [Fintype.card_bool]; exact qfu ctx.nonreal _
 ·intro x hx i
  apply (axisC.lo _).trans
  rw [vh,LinearEquiv.apply_symm_apply]
  exact qcW ctx.room hx _
 intro x y i σ hσ
 have hh:=axisC.up (vh U r x i - vh U r y i)
 rw [map_sub,vh,vh,LinearEquiv.apply_symm_apply,
  LinearEquiv.apply_symm_apply] at hh
 refine qft (σ:=i.val) hh ?_ hσ
 rw [hu _ i.property,vM,vM,←map_sub,Complex.norm_conj]
 exact hh
open qy.qH
lemma qmD {w:ℂ} {b:ℝ} (hh : |b| ≤ 1) (hs:safe q b w)
  (hw : ‖w‖ = 1) (x y:Coord Bool) (he:axisC.map y=w*axisC.map x) :
  normal (slope b w) ((qH.grid hh).frame (x,y))=0:=by
 have he':=hs.qmK
 rw [hw,one_pow,k98,abs_zero,zero_div,zero_div,norm_eq_zero] at he'
 rw [qfo,he]
 have heq:qH.low (axisC.map x) (w*axisC.map x) -
   (slope b w:ℂ)*qH.high b (axisC.map x) (w*axisC.map x) =
   (qH.low 1 w - (slope b w:ℂ)*qH.high b 1 w)*axisC.map x:=by
  unfold qH.high qH.low; ring
 rw [heq,he',zero_mul,map_zero]
lemma qhP (ctx:qt P F θ) (h:Large n q C)
  (hu : ∀ σ∈U,pre F.stable σ=post σ) (hr:R⊆all P)
  {b:ℝ} (hh : |b| ≤ 1)
  (hs : ∀ c∈R, ∀ i:U,safe q b (qG i.val (ofPair c))) (r:ℝ) :
  qam R (qH.grid hh) h.widths (vh U r)
   (fun g i=>slope b (qG i.val g)):=by
 have hnorm (c) (hc:c∈R) (i:U) : ‖qG i.val (ofPair c)‖ = 1:=
  qic F.stable (hu _ i.property)
   (angle ctx (hr hc)).unit (angle ctx (hr hc)).field
 constructor
 ·intro x hx i
  apply qH.regular hh
  apply (hs x hx i).qnF h
  rw [hnorm x hx i,k98,abs_zero]; exact (exp_pos _).le
 intro c hc c' hc' he i
 apply qmD hh (hs _ hc i) (hnorm _ hc i)
 simp only [map_sub,vh,LinearEquiv.apply_symm_apply]
 exact qcX ctx (hr hc) (hr hc') he r i.val
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {R:Finset qe}
open Finset NumberField qm qL qy qE
variable {σ:F.K →+* ℂ} {U:Finset (F.K →+* ℂ)} {c:qe}
lemma qhQ (ctx:qt P F θ) (h:jz n θ q C)
  (hC:qn C) (hc:0 < C) (hg:GapAt ℝ q)
  (s:jN F n U) (hu : ∀ σ∈U,pre F.stable σ=post σ)
  (hR:R⊆all P) (hm : ∀ z∈R,qD P (middle q) (ofPair z))
  (hl:6*jO P q < R.card):False:=by
 have hd:(Fintype.card U:ℝ)≤ level q 1:=by
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr s.small).trans (qeN ctx h).1
 obtain ⟨b,hb,Y,hy,hy',hs⟩:=qH.qnj h.toLarge hd
  (fun i:U=>qG i.val) R
 have h₁:3*(R.card:ℝ)≤4*Y.card:=by exact_mod_cast hy'
 obtain ⟨W,hw,hS⟩:=qgA h.toLarge hC ctx (hy.trans hR)
  (fun c hc=>hm c (hy hc)) (by linarith [qbV ctx q])
 apply (qib ctx h s hu).exclude h.toLarge ctx hC hc hg hS
 exact qhP ctx h.toLarge hu hS.all_mem hb (fun c h=>hs c (hw h)) _
set_option maxHeartbeats 1600000 in
lemma qni (hd:16*qL.count n≤ F.degree) :
  ∃ U,jN F n U ∧
   ((∀ σ∈U,post σ=σ) ∨ (∀ σ∈U,pre F.stable σ=post σ) ∨
     (∀ σ∈U,post σ≠σ∧pre F.stable σ≠post σ)):=by
 let color:(F.K →+* ℂ)→ Fin 4:=fun σ =>
  if post σ=σ then 0 else if pre F.stable σ=post σ then 1 else 2
 have hn:16*qL.count n≤(Finset.univ:Finset (F.K →+* ℂ)).card:=by
  rw [Finset.card_univ,Embeddings.card]; exact hd
 obtain ⟨U,j,_,hU,h',hh⟩:=qL.select F.stable Finset.univ hn color
 refine ⟨U,⟨hU,h'⟩,?_⟩
 by_cases h₁:j=0
 ·left
  intro σ hσ
  have he:=(hh _ hσ).trans h₁
  unfold color at he
  split_ifs at he <;> first | assumption | contradiction
 right
 by_cases h₂:j=1
 ·left
  intro σ hσ
  have he:=(hh _ hσ).trans h₂
  unfold color at he
  split_ifs at he <;> first | assumption | contradiction
 right
 intro σ hσ
 have he:=hh _ hσ
 unfold color at he
 split_ifs at he <;> first | exact False.elim (h₁ he.symm) | exact False.elim (h₂ he.symm) |
  exact ⟨by assumption,by assumption⟩
end qa.qd.qh.Wide.qj.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.qd.qh.Wide.qj.qq
open Real qb Law qc qa.Scale
variable {P:Finset ℂ} {q C θ:ℝ} {n:ℕ} {F:qf} {K:Type} [RCLike K] {R:Finset qe}
open Finset NumberField qm qL qy qE
variable {U:Finset (F.K →+* ℂ)} {c:qe}
lemma qjT (ctx:qt P F θ) (h:jz n θ q C)
  (hC:qn C) (hc:0 < C) (hg:GapAt ℝ q) (hg':GapAt ℂ q)
  (hR:R⊆all P) (hm : ∀ z∈R,qD P (middle q) (ofPair z))
  (hn : ∀ c∈R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1)
  (hl:6*jO P q < R.card) :
  F.degree < 16*qL.count n:=by
 by_contra! hd
 obtain ⟨U,s,hs⟩:=qni hd
 obtain ⟨Y,hy,hy'⟩:=qgA h.toLarge hC ctx hR hm (by linarith [qbV ctx q])
 rcases hs with ha|hb|ha
 ·obtain ⟨_,_,m⟩:=qmB ctx.nonreal ha (vQ P F θ)
  exact m.exclude ctx h hC hc hg s hy' (fun _ hx=>hn _ (hy hx))
 ·exact qhQ ctx h hC hc hg s hb hR hm hl
 obtain ⟨_,_,m⟩:=qif ctx.nonreal ha (vQ P F θ)
 exact m.exclude ctx h hC hc hg' s hy' (fun _ hx=>hn _ (hy hx))
end qa.qd.qh.Wide.qj.qq
end
end
open Filter Finset Real qa qa.qc qa.Scale qa.qx
open qa.qd qa.qd.qh qa.qd.qh.Wide
open qa.qd.qh.Wide.qj qa.qd.qh.Wide.qj.qq
open scoped ComplexConjugate
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1.H2:=by
 intro hns hs
 letI:Fact qa.jL:=⟨hns⟩
 obtain ⟨C,hc,hC⟩:=qc.qnJ hs
 obtain ⟨m,hm⟩:=eventually_atTop.1 (Scale.qew C (by linarith))
 obtain ⟨r,hr⟩:=eventually_atTop.1 ((qbm ℝ).and (qbm ℂ))
 filter_upwards [eventually_ge_atTop (100:ℝ),eventually_ge_atTop r,
  qdK (by norm_num:(0:ℝ) < 100000000) (m:ℝ)] with t ht ht' hm'
 intro P K nf hready
 dsimp only
 rintro ⟨R,hR,hM,hn,hw⟩
 obtain ⟨hK,⟨z,hz,hzr⟩,hdeg,hmany,hspace,hfew,hdisc,hden,hcap⟩:=hready
 let F:qf:=⟨K,hK⟩
 have ctx:qt P F t:=by
  have hn:qm.jU F:=by
   intro h
   apply hzr
   exact congrArg (fun f:F.K ≃ₐ[ℚ] F.K=>(f (⟨z,hz⟩:F.K):ℂ)) h
  have hd:t^3≤ exp (3*t):=by
   have h:=k78 (show 0≤ t by linarith) (show t≤ exp t by linarith [k6 t]) 3
   rw [←exp_nat_mul] at h
   norm_num at h
   exact h
  have hmin:100≤ exp (3*t):=by linarith [k6 (3*t)]
  choose! den h using hden
  exact ⟨⟨hmin,hdeg.trans hd,hdisc,den,fun x hx=>(h x hx).1,
   fun x hx=>(h x hx).2.1,fun x hx=>(h x hx).2.2,hcap⟩,hmany,hspace,hfew,hdeg,hn⟩
 let n:= ⌈big 100000000 t⌉₊
 let q:=W n/100
 obtain ⟨hl,hu⟩:=qdS (by linarith:1≤ t) (show n=_ from rfl)
 have H:jz n t q C:=⟨hm n (Nat.cast_le (α:=ℝ) |>.mp (hm'.trans (Nat.le_ceil _))),hl,hu⟩
 obtain ⟨h₁,h₂⟩:=hr q (by linarith [H.lower])
 have hd:=qjT ctx H hC (by linarith) h₁ h₂ hR hM hn hw
 refine ⟨q,qL.count n,by linarith [H.lower],H.upper,?_,?_⟩
 ·have he:=(qL.qiq H.toLarge).2.1
  rw [W,H.log,log_exp] at he
  exact he
 exact_mod_cast hd.le
end
