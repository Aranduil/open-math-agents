import OMAReductions.R_Erdos272_erdos_272_variants_szabo_R1
import Mathlib.NumberTheory.Bertrand
-- Shorter version of the merged proof: only declarations that nothing references were removed; the rest is unchanged.

-- Derived from the merged proof of Erdos272.erdos_272.variants.szabo.
-- Its final theorem is renamed `ancestor_main`; the step is derived from it at the end.

/-! Credit: the first solver (the owner of the agent is credited as the solver). -/
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
private abbrev Zt:=Erdos272.IsArithInterSet
private abbrev Zf:=Finset
private theorem Za {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
private theorem Zb {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b↔a≤ x/\x≤ b:=Finset.mem_Icc
private theorem Zc {α:Type*} {a:α} {s:Finset α}:a∈(s:Set α)↔a∈s:=Finset.mem_coe
private theorem Zd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
private theorem Zh {α β:Type*} {s:Finset α} {t:Finset β} {p:α × β}:p∈s ×ˢ t↔p.1∈s/\p.2∈t:=Finset.mem_product
private theorem Zi {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
private theorem Zj {α:Type*} {a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
private theorem Zk {α:Type*} {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
private theorem Zl {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
private theorem Zm {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
private theorem Zq {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
private theorem Zw {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
private theorem Zx {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
private theorem Zy {α:Type*} {s t:Finset α}:s∈t.powerset↔s⊆t:=Finset.mem_powerset
private theorem Zz {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t/\s.card=n:=Finset.mem_powersetCard
private theorem Yb {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
private theorem Yc {a b:ℕ} (k:ℕ) (h:a≤ b):a*k≤ b*k:=Nat.mul_le_mul_right k h
private theorem Yd (k:ℕ) {a b:ℕ} (h:a≤ b):k*a≤ k*b:=Nat.mul_le_mul_left k h
private theorem Ye {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s/\a∉t:=Finset.mem_sdiff
private theorem Yf {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₁:=Finset.inter_subset_left
private theorem Yg {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₂:=Finset.inter_subset_right
private theorem Yi {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):max a b=b:=max_eq_right h
private theorem Yj {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):min a b=b:=min_eq_right h
private theorem Yk {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):max a b=a:=max_eq_left h
private theorem Yl {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):min a b=a:=min_eq_left h
def IsAP (X:Zf ℕ):Prop :=∃ a d k:ℕ,0< k/\(1< k->0< d)/\∀ x,x∈X↔∃ i< k,x=a+i*d
lemma Qn (X:Zf ℕ) (l:ℕ∞) (hl:0< l)
  (h:(SetLike.coe X).IsAPOfLength l):IsAP X:=by
 obtain⟨a,d,-,hX⟩:=h
 rcases Nat.eq_zero_or_pos d with rfl|hd
 ·refine⟨a,0,1,by omega,by omega,fun x=>?_⟩
  have hx:x∈X↔x∈(SetLike.coe X:Set ℕ):=Iff.rfl;rw[hx,hX]
  constructor
  ·rintro⟨n,-,rfl⟩
   exact⟨0,by omega,by simp⟩
  ·rintro⟨i,hi,rfl⟩
   have h0:((0:ℕ):ℕ∞)< l:=by exact_mod_cast hl
   exact⟨0,h0,by simp⟩
 ·have hfin:l≠⊤:=by
   intro htop;subst htop
   have hinj:Function.Injective (fun n:ℕ=>a+n*d):=fun m n hmn =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hmn)
   have hsub:Set.range (fun n:ℕ=>a+n*d)⊆(X:Set ℕ):=by
    rintro _ ⟨n,rfl⟩
    rw[hX]
    exact⟨n,WithTop.coe_lt_top n,by simp[smul_eq_mul]⟩
   exact Set.infinite_range_of_injective hinj (X.finite_toSet.subset hsub)
  obtain⟨k,rfl⟩:∃ k:ℕ,l=(k:ℕ∞):=⟨l.toNat,(ENat.natCast_toNat hfin).symm⟩
  have hk:0< k:=by exact_mod_cast hl
  refine⟨a,d,k,hk,fun _=>hd,fun x=>?_⟩
  have hx:x∈X↔x∈(SetLike.coe X:Set ℕ):=Iff.rfl;rw[hx,hX]
  constructor
  ·rintro⟨n,hn,rfl⟩
   exact⟨n,by exact_mod_cast hn,by simp[smul_eq_mul]⟩
  ·rintro⟨i,hi,rfl⟩
   exact⟨i,by exact_mod_cast hi,by simp[smul_eq_mul]⟩
lemma Qo {X:Zf ℕ} {a d k:ℕ} (hk:0< k) (hd:1< k->0< d)
  (hX:∀ x,x∈X↔∃ i< k,x=a+i*d):X.card=k:=by
 have heq:X=(range k).image (fun i=>a+i*d):=by
  ext x;simp only[Zi,mem_range,hX]
  exact⟨fun ⟨i,hi,hx⟩=>⟨i,hi,hx.symm⟩,fun ⟨i,hi,hx⟩=>⟨i,hi,hx.symm⟩⟩
 rw[heq]
 rcases Nat.eq_or_lt_of_le hk with rfl|hk1
 ·simp
 ·have hd':0< d:=hd hk1
  rw[card_image_of_injective _ (fun i j hij =>
   Nat.eq_of_mul_eq_mul_right hd' (by omega)),card_range]
lemma W4 {X:Zf ℕ} (hne:X.Nonempty) (h2:X.card≤2):IsAP X:=by
 have h1:1≤ X.card:=card_pos.mpr hne
 rcases Nat.eq_or_lt_of_le h1 with hcard1|hcard2
 ·obtain⟨a,rfl⟩:=card_eq_one.mp hcard1.symm
  refine⟨a,0,1,by omega,by omega,fun x=>?_⟩
  simp
 ·have hc2:X.card=2:=by omega
  obtain⟨a,b,hab,rfl⟩:=card_eq_two.mp hc2
  rcases lt_or_gt_of_ne hab with hlt|hgt
  ·refine⟨a,b-a,2,by omega,fun _=>by omega,fun x=>?_⟩
   simp only[Zx,Zj]
   constructor
   ·rintro (rfl|rfl)
    ·exact⟨0,by omega,by simp⟩
    ·exact⟨1,by omega,by omega⟩
   ·rintro⟨i,hi,rfl⟩
    interval_cases i
    ·simp
    ·simp;omega
  ·refine⟨b,a-b,2,by omega,fun _=>by omega,fun x=>?_⟩
   simp only[Zx,Zj]
   constructor
   ·rintro (rfl|rfl)
    ·exact⟨1,by omega,by omega⟩
    ·exact⟨0,by omega,by simp⟩
   ·rintro⟨i,hi,rfl⟩
    interval_cases i
    ·simp
    ·simp;omega
def Qf (S:Zf ℕ) (z d:ℕ):Zf ℕ :=S.filter (fun x=>x % d=z % d ∧
  ∀ y∈Icc (min z x) (max z x),y % d=z % d->y∈S)
lemma Qu (S:Zf ℕ) (z d x:ℕ) :x∈Qf S z d↔x∈S/\x % d=z % d ∧
   ∀ y,min z x≤ y->y≤ max z x->y % d=z % d->y∈S:=by
 unfold Qf;rw[Za]
 constructor
 ·rintro⟨h1,h2,h3⟩
  exact⟨h1,h2,fun y hy1 hy2 hy3=>h3 y (Zb.mpr ⟨hy1,hy2⟩) hy3⟩
 ·rintro⟨h1,h2,h3⟩
  exact⟨h1,h2,fun y hy hy3=>h3 y (Zb.mp hy).1 (Zb.mp hy).2 hy3⟩
lemma Qz (S:Zf ℕ) (z d:ℕ):Qf S z d⊆S :=Zl _ _
lemma Q4 {S:Zf ℕ} {z:ℕ} (hz:z∈S) (d:ℕ):z∈Qf S z d:=by
 rw[Qu]
 refine⟨hz,rfl,fun y hy1 hy2 _=>?_⟩
 have hyz:y=z:=by omega
 rwa[hyz]
lemma Wh {S:Zf ℕ} {z d:ℕ} (hd:0< d) (hz:z∈S) :IsAP (Qf S z d):=by
 have hne:(Qf S z d).Nonempty:=⟨z,Q4 hz d⟩;set a:=(Qf S z d).min' hne;set b:=(Qf S z d).max' hne;have ha:a∈Qf S z d:=min'_mem _ hne;have hb:b∈Qf S z d:=max'_mem _ hne;have hab:a≤ b:=min'_le _ b hb;have hamod:a % d=z % d:=((Qu S z d a).mp ha).2.1;have hbmod:b % d=z % d:=((Qu S z d b).mp hb).2.1;have hdvd:d ∣ b-a:=(Nat.modEq_iff_dvd' hab).mp (hamod.trans hbmod.symm);obtain⟨m,hm⟩:=hdvd
 have hba:b=a+m*d:=by rw[Nat.mul_comm];omega
 refine⟨a,d,m+1,by omega,fun _=>hd,fun x=>?_⟩
 constructor
 ·intro hx
  have hx1:a≤ x:=min'_le _ x hx;have hx2:x≤ b:=le_max' _ x hx;have hxmod:x % d=a % d:=(((Qu S z d x).mp hx).2.1).trans hamod.symm;obtain⟨i,hi⟩:=(Nat.modEq_iff_dvd' hx1).mp hxmod.symm
  have hxi:x=a+i*d:=by rw[Nat.mul_comm];omega
  have hi_le:i≤ m:=Nat.le_of_mul_le_mul_right (by omega:i*d≤ m*d) hd
  exact⟨i,by omega,hxi⟩
 ·rintro⟨i,hi,rfl⟩
  have hle:a+i*d≤ b:=by rw[hba];exact Nat.add_le_add_left (Yc d (by omega)) a
  have hmod:(a+i*d) % d=z % d:=by rw[Nat.add_mul_mod_self_right,hamod]
  have haS:=(Qu S z d a).mp ha;have hbS:=(Qu S z d b).mp hb;have hza:a≤ z:=min'_le _ z (Q4 hz d);have hzb:z≤ b:=le_max' _ z (Q4 hz d)
  have hmemS:∀ y,a≤ y->y≤ b->y % d=z % d->y∈S:=by
   intro y hy1 hy2 hym
   rcases le_total y z with hyz|hzy
   ·exact haS.2.2 y (by omega) (by omega) hym
   ·exact hbS.2.2 y (by omega) (by omega) hym
  rw[Qu]
  refine⟨hmemS (a+i*d) (Nat.le_add_right _ _) hle hmod,hmod,fun y hy1 hy2 hym=>?_⟩
  exact hmemS y (by omega) (by omega) hym
lemma Qv {S A:Zf ℕ} {a d k z:ℕ} (hAS:A⊆S) (hd:0< d)
  (hA:∀ x,x∈A↔∃ i< k,x=a+i*d) (hz:z∈A):A⊆Qf S z d:=by
 intro x hx;obtain⟨iz,hiz,hzeq⟩:=(hA z).mp hz;obtain⟨ix,hix,hxeq⟩:=(hA x).mp hx;rw[Qu]
 refine⟨hAS hx,?_,?_⟩
 ·rw[hxeq,hzeq,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
 ·intro y hy1 hy2 hymod
  have hay:a≤ y:=by omega
  have hmoda:a % d=y % d:=by rw[hymod,hzeq,Nat.add_mul_mod_self_right]
  obtain⟨iy,hiy⟩:=(Nat.modEq_iff_dvd' hay).mp hmoda
  have hyeq:y=a+iy*d:=by rw[Nat.mul_comm];omega
  have hiy_lt:iy< k:=by
   have hmax:iy*d≤ max iz ix*d:=by
    rcases le_total iz ix with hle|hle
    ·have:z≤ x:=by rw[hzeq,hxeq];exact Nat.add_le_add_left (Yc d hle) a
     have:max iz ix=ix:=Yi hle
     rw[this];omega
    ·have:x≤ z:=by rw[hzeq,hxeq];exact Nat.add_le_add_left (Yc d hle) a
     have:max iz ix=iz:=Yk hle
     rw[this];omega
   have hle':iy≤ max iz ix:=Nat.le_of_mul_le_mul_right hmax hd;exact lt_of_le_of_lt hle' (max_lt hiz hix)
  exact hAS ((hA y).mpr ⟨iy,hiy_lt,hyeq⟩)
lemma Kp {S A:Zf ℕ} {a d k z u:ℕ} (hAS:A⊆S)
  (hA:∀ x,x∈A↔∃ i< k,x=a+i*d) (hz:z∈A) (hu:u∈A) (hzu:z≠u)
  (hadj:∀ w∈S,¬ (min z u< w/\w< max z u)) :
  0< d/\max z u-min z u=d:=by
 obtain⟨iz,hiz,hzeq⟩:=(hA z).mp hz;obtain⟨iu,hiu,hueq⟩:=(hA u).mp hu
 have hd:0< d:=by
  rcases Nat.eq_zero_or_pos d with rfl|hpos
  ·exfalso;apply hzu;simp[hzeq,hueq]
  ·exact hpos
 refine⟨hd,?_⟩
 rcases lt_trichotomy iz iu with hlt|heq|hgt
 ·obtain⟨t,ht⟩:=Nat.exists_eq_add_of_lt hlt
  have hu':u=z+t*d+d:=by rw[hzeq,hueq,ht];ring
  rcases Nat.eq_zero_or_pos t with rfl|htpos
  ·omega
  ·exfalso
   have hw:a+(iz+1)*d∈A:=(hA _).mpr ⟨iz+1,by omega,rfl⟩
   have htd:d≤ t*d:=Nat.le_mul_of_pos_left d htpos
   have hweq:a+(iz+1)*d=z+d:=by rw[hzeq];ring
   exact hadj (a+(iz+1)*d) (hAS hw) ⟨by omega,by omega⟩
 ·exfalso;exact hzu (by rw[hzeq,hueq,heq])
 ·obtain⟨t,ht⟩:=Nat.exists_eq_add_of_lt hgt
  have hz':z=u+t*d+d:=by rw[hzeq,hueq,ht];ring
  rcases Nat.eq_zero_or_pos t with rfl|htpos
  ·omega
  ·exfalso
   have hw:a+(iu+1)*d∈A:=(hA _).mpr ⟨iu+1,by omega,rfl⟩
   have htd:d≤ t*d:=Nat.le_mul_of_pos_left d htpos
   have hweq:a+(iu+1)*d=u+d:=by rw[hueq];ring
   exact hadj (a+(iu+1)*d) (hAS hw) ⟨by omega,by omega⟩
def Qk (S:Zf ℕ) (t:Zf ℕ):Prop :=t.card=3/\t⊆S/\∀ A:Zf ℕ,IsAP A->A⊆S->¬ (t⊆A)
lemma Wp {S:Zf ℕ} {z u v:ℕ} (hz:z∈S) (hu:u∈S) (hv:v∈S)
  (hzu:z≠u) (hadj:∀ w∈S,¬ (min z u< w/\w< max z u))
  (hvR:v∉Qf S z (max z u-min z u)) :
  Qk S {z,u,v}:=by
 have hzv:z≠v:=by intro h;subst h;exact hvR (Q4 hz _)
 have huv:u≠v:=by
  intro h;subst h
  set g:=max z u-min z u with hg_def
  have hgpos:0< g:=by omega
  have hmod_mm:min z u % g=max z u % g:=by have h1:g ∣ max z u-min z u:=dvd_refl g;exact (Nat.modEq_iff_dvd' (min_le_max:min z u≤ max z u)).mpr h1
  have humod:u % g=z % g:=by
   rcases le_total z u with hle|hge
   ·rw[Yl hle,Yi hle] at hmod_mm;exact hmod_mm.symm
   ·rw[Yj hge,Yk hge] at hmod_mm;exact hmod_mm
  apply hvR;rw[Qu]
  refine⟨hu,humod,fun y hy1 hy2 hym=>?_⟩
  rcases eq_or_lt_of_le hy1 with rfl|hlt1
  ·rcases le_total z u with hle|hge
   ·rw[Yl hle];exact hz
   ·rw[Yj hge];exact hu
  ·rcases eq_or_lt_of_le hy2 with rfl|hlt2
   ·rcases le_total z u with hle|hge
    ·rw[Yi hle];exact hu
    ·rw[Yk hge];exact hz
   ·exfalso
    have hmy:min z u % g=y % g:=by
     rcases le_total z u with hle|hge
     ·rw[Yl hle,hym]
     ·rw[Yj hge,humod,hym]
    have hdvd:g ∣ y-min z u:=(Nat.modEq_iff_dvd' (le_of_lt hlt1)).mp hmy
    have hle':=Nat.le_of_dvd (by omega:0< y-min z u) hdvd
    omega
 have hcard:({z,u,v}:Zf ℕ).card=3:=by
  rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  ·simp[huv]
  ·simp[hzu,hzv]
 refine⟨hcard,?_,?_⟩
 ·intro x hx
  simp only[Zx,Zj] at hx
  rcases hx with rfl|rfl|rfl <;> assumption
 ·intro A ⟨a,d,k,hk,hdk,hA⟩ hAS hsub
  have hzA:z∈A:=hsub (by simp)
  have huA:u∈A:=hsub (by simp)
  have hvA:v∈A:=hsub (by simp)
  obtain⟨hd,hgap⟩:=Kp hAS hA hzA huA hzu hadj;rw[hgap] at hvR;exact hvR (Qv hAS hd hA hzA hvA)
lemma We {N:ℕ} {F:Zf (Zf ℕ)} (hF:Zt N F)
  {S T t:Zf ℕ} (hS:S∈F) (hT:T∈F) (hST:S≠T) (hbad:Qk S t) :
  ¬ (t⊆T):=by
 intro htT;obtain⟨l,hl,hl'⟩:=hF.2 (Zc.mpr hS) (Zc.mpr hT) hST;have hAP:=Qn (S∩T) l hl hl';exact hbad.2.2 (S∩T) hAP Yf (Finset.subset_inter hbad.2.1 htT)
lemma Q0 (N:ℕ) (hN:1≤ N) :∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ)≤ log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ k hk ih =>
  rw[sum_Icc_succ_top (by omega)]
  have hkpos:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
  have hstep:(1:ℝ)/((k+1:ℕ):ℝ)≤ log ((k+1:ℕ):ℝ)-log (k:ℝ):=by
   have h1:1-(k:ℝ)/((k+1:ℕ):ℝ)=(1:ℝ)/((k+1:ℕ):ℝ):=by push_cast;field_simp;ring
   have h2:=Real.one_sub_inv_le_log_of_pos (div_pos (by positivity:(0:ℝ)<((k+1:ℕ):ℝ)) hkpos)
   rw[inv_div,h1,Real.log_div (by positivity) hkpos.ne'] at h2
   exact h2
  linarith
lemma Vc (a b:ℕ) (ha:1≤ a) :∑ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/(a:ℝ):=by
 rcases lt_or_ge b (a+1) with hlt|hge
 ·rw[Icc_eq_empty (by omega),Finset.sum_empty]
  positivity
 ·have hstep:∀ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2≤1/((d-1:ℕ):ℝ)-1/(d:ℝ):=by
   intro d hd;have hd1:=(Zb.mp hd).1
   have hdm:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw[Nat.cast_sub (by omega)];simp
   rw[hdm]
   have hdpos:(0:ℝ)<(d:ℝ):=by exact_mod_cast (by omega:0< d)
   have hdmpos:(0:ℝ)<(d:ℝ)-1:=by
    have:(2:ℝ)≤(d:ℝ):=by exact_mod_cast (by omega:2≤ d)
    linarith
   rw[div_sub_div _ _ hdmpos.ne' hdpos.ne',one_mul,mul_one,sub_sub_cancel]
   exact div_le_div_of_nonneg_left zero_le_one (mul_pos hdmpos hdpos) (by nlinarith)
  calc ∑ d∈Icc (a+1) b,(1:ℝ)/(d:ℝ)^2
      ≤ ∑ d∈Icc (a+1) b,(1/((d-1:ℕ):ℝ)-1/(d:ℝ)) :=Finset.sum_le_sum hstep
    _=1/(a:ℝ)-1/(b:ℝ):=by
        clear hstep
        induction b,hge using Nat.le_induction with
        | base=>simp
        | succ k hk ih =>
          rw[sum_Icc_succ_top (by omega),ih]
          simp only[Nat.add_sub_cancel];ring
    _≤1/(a:ℝ):=sub_le_self _ (by positivity)
noncomputable def Qb (S:Zf ℕ):Zf (Zf ℕ) :=letI:=Classical.propDecidable
 (S.powersetCard 3).filter (fun t=>∀ A∈S.powerset,IsAP A->¬ (t⊆A))
lemma Qh (S t:Zf ℕ):t∈Qb S↔Qk S t:=by
 classical
 unfold Qb Qk;simp only[Za,Zz,Zy]
 constructor
 ·rintro⟨⟨hsub,hcard⟩,hno⟩
  exact⟨hcard,hsub,fun A hAP hAS=>hno A hAS hAP⟩
 ·rintro⟨hcard,hsub,hno⟩
  exact⟨⟨hsub,hcard⟩,fun A hAS hAP=>hno A hAP hAS⟩
noncomputable def Qc (S:Zf ℕ):ℕ :=letI:=Classical.propDecidable
 ((S.powerset.filter IsAP).image card).max.unbotD 0
lemma Wo (S:Zf ℕ) (hne:S.Nonempty) :∃ P⊆S,IsAP P/\P.card=Qc S/\∀ A⊆S,IsAP A->A.card≤ Qc S:=by
 classical
 let APs:=S.powerset.filter IsAP
 have hAPne:APs.Nonempty:=by
  obtain⟨x,hx⟩:=hne
  exact⟨{x},Za.mpr ⟨Zy.mpr (singleton_subset_iff.mpr hx),W4 ⟨x,mem_singleton_self x⟩ (by simp)⟩⟩
 obtain⟨P,hP,hPmax⟩:=exists_max_image APs card hAPne
 have hmax_eq:(APs.image card).max=(P.card:WithBot ℕ):=by
  refine le_antisymm ?_ ?_
  ·rw[Finset.max_le_iff]
   intro c hc;obtain⟨A,hA,rfl⟩:=Zi.mp hc;exact WithBot.coe_le_coe.mpr (hPmax A hA)
  ·exact Finset.le_max (mem_image_of_mem card hP)
 have hdef:Qc S=P.card:=by
  have h1:WithBot.unbotD 0 (APs.image card).max=P.card:=by rw[hmax_eq];rfl
  rw[←h1];unfold Qc;congr 2;ext x;simp[APs]
 obtain⟨hPsub,hPAP⟩:=Za.mp hP
 refine⟨P,Zy.mp hPsub,hPAP,hdef.symm,fun A hAS hAAP=>?_⟩
 rw[hdef];exact hPmax A (Za.mpr ⟨Zy.mpr hAS,hAAP⟩)
lemma Vu (S:Zf ℕ) (h2:2≤ S.card) :(S.card-1)*(S.card-Qc S)≤2*(Qb S).card:=by
 set m:=S.card;set p:=Qc S
 let e:Fin m ↪o ℕ:=S.orderEmbOfFin rfl
 have he_mem:∀ i:Fin m,e i∈S:=fun i=>orderEmbOfFin_mem S rfl i
 have he_adj:∀ i:Fin (m-1),∀ w∈S,¬ (min (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩)< w ∧
    w< max (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩)):=by
  intro i w hw hbtw
  have hlt:e ⟨i.1,by omega⟩< e ⟨i.1+1,by omega⟩:=e.strictMono (by simp[Fin.lt_def])
  rw[Yl hlt.le,Yi hlt.le] at hbtw
  obtain⟨j,hj⟩:∃ j:Fin m,e j=w:=by
   have:w∈Set.range e:=by rw[range_orderEmbOfFin];exact hw
   exact this
  rw[←hj] at hbtw
  have h1:(⟨i.1,by omega⟩:Fin m)< j:=e.lt_iff_lt.mp hbtw.1
  have h2':j<(⟨i.1+1,by omega⟩:Fin m):=e.lt_iff_lt.mp hbtw.2
  simp only[Fin.lt_def] at h1 h2';omega
 let Pairs:=(univ:Zf (Fin (m-1))).biUnion (fun i =>
  let z:=e ⟨i.1,by omega⟩
  let u:=e ⟨i.1+1,by omega⟩
  (S \ Qf S z (u-z)).image (fun v=>(i,({z,u,v}:Zf ℕ))))
 have hPairs_ge:(m-1)*(m-p)≤ Pairs.card:=by
  rw[card_biUnion]
  ·calc (m-1)*(m-p)=∑ _i:Fin (m-1),(m-p):=by
          rw[Finset.sum_const,card_fin,smul_eq_mul]
      _≤∑ i:Fin (m-1),
            ((S \ Qf S (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩-e ⟨i.1,by omega⟩)).image
              (fun v=>(i,({e ⟨i.1,by omega⟩,e ⟨i.1+1,by omega⟩,v}:Zf ℕ)))).card:=by
          refine Finset.sum_le_sum fun i _=>?_
          set z:=e ⟨i.1,by omega⟩
          set u:=e ⟨i.1+1,by omega⟩
          have hzS:z∈S:=he_mem ⟨i.1,by omega⟩
          have huS:u∈S:=he_mem ⟨i.1+1,by omega⟩
          have hlt:z< u:=e.strictMono (by simp[Fin.lt_def])
          have hR_ap:IsAP (Qf S z (u-z)):=Wh (by omega) hzS
          have hR_le:(Qf S z (u-z)).card≤ p:=by obtain⟨-,-,-,-,hmax⟩:=Wo S ⟨z,hzS⟩;exact hmax _ (Qz S z (u-z)) hR_ap
          have hsdiff:(S \ Qf S z (u-z)).card≥m-p:=by have h1:=Yb (Qz S z (u-z));omega
          rw[card_image_of_injOn]
          · exact hsdiff
          · intro v₁ hv₁ v₂ hv₂ hpair
            have heqt:({z,u,v₁}:Zf ℕ)={z,u,v₂}:=congrArg Prod.snd hpair;have hv₁_not:v₁∉Qf S z (u-z):=(Ye.mp (Zc.mp hv₁)).2;have hv₂_not:v₂∉Qf S z (u-z):=(Ye.mp (Zc.mp hv₂)).2
            have hne_z1:v₁≠z:=fun h=>hv₁_not (h ▸ Q4 hzS _)
            have hne_u1:v₁≠u:=by
              intro h;subst h;have hbad:=Wp hzS huS huS (ne_of_lt hlt) (he_adj i);rw[Yl hlt.le,Yi hlt.le] at hbad;have hc:=(hbad hv₁_not).1
              have:({z,u,u}:Zf ℕ)={z,u}:=by ext x;simp
              rw[this] at hc
              have:({z,u}:Zf ℕ).card≤2:=(card_insert_le _ _).trans (by simp)
              omega
            have hv1_in:v₁∈({z,u,v₂}:Zf ℕ):=by rw[←heqt];simp
            simp only[Zx,Zj] at hv1_in
            rcases hv1_in with rfl|rfl|rfl
            · exact absurd rfl hne_z1
            · exact absurd rfl hne_u1
            · rfl
  ·intro i₁ _ i₂ _ hne
   simp only[Function.onFun];rw[Zk];intro p hp1 hp2;obtain⟨_,_,rfl⟩:=Zi.mp hp1;obtain⟨_,_,hpair⟩:=Zi.mp hp2;exact hne (congrArg Prod.fst hpair).symm
 have hPairs_le:Pairs.card≤2*(Qb S).card:=by
  have hsubP:Pairs⊆(Qb S).biUnion (fun t =>
    ((univ:Zf (Fin (m-1))).filter
     (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t))):=by
   intro ⟨i,t⟩ hit;obtain⟨j,-,ht⟩:=mem_biUnion.mp hit;obtain⟨v,hv,hpair⟩:=Zi.mp ht
   rcases Prod.mk.inj hpair with ⟨rfl,rfl⟩
   set z:=e ⟨j.1,by omega⟩
   set u:=e ⟨j.1+1,by omega⟩
   have hlt:z< u:=e.strictMono (by simp[Fin.lt_def])
   obtain⟨hvS,hvR⟩:=Ye.mp hv
   have hbad:Qk S {z,u,v}:=by
    have h:=Wp (he_mem ⟨j.1,by omega⟩) (he_mem ⟨j.1+1,by omega⟩)
     hvS (ne_of_lt hlt) (he_adj j)
    rw[Yl hlt.le,Yi hlt.le] at h;exact h hvR
   refine mem_biUnion.mpr ⟨{z,u,v},(Qh S _).mpr hbad,Zi.mpr ⟨j,Za.mpr ⟨mem_univ _,by simp[z],by simp[u]⟩,rfl⟩⟩
  calc Pairs.card≤((Qb S).biUnion (fun t =>
          ((univ:Zf (Fin (m-1))).filter
            (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t)))).card :=
        Zm hsubP
    _≤∑ t∈Qb S,(((univ:Zf (Fin (m-1))).filter
          (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t))).card :=
        card_biUnion_le
    _≤∑ t∈Qb S,2:=by
        refine Finset.sum_le_sum fun t ht=>?_
        refine card_image_le.trans ?_
        have ht3:t.card=3:=((Qh S t).mp ht).1
        let I:=(univ:Zf (Fin (m-1))).filter
          (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)
        have hne_t:t.Nonempty:=card_pos.mp (by omega)
        have hmaps:Set.MapsTo (fun i:Fin (m-1)=>e ⟨i.1,by omega⟩)
            (I:Set (Fin (m-1))) ((t.erase (t.max' hne_t)):Set ℕ):=by
          intro i hi;obtain⟨-,h1,h2⟩:=Za.mp (Zc.mp hi)
          have hlt:e ⟨i.1,by omega⟩< e ⟨i.1+1,by omega⟩:=e.strictMono (by simp[Fin.lt_def])
          have hle:e ⟨i.1+1,by omega⟩≤ t.max' hne_t:=le_max' t _ h2
          dsimp only
          exact Zc.mpr (Zw.mpr ⟨by omega,h1⟩)
        have hinj:Set.InjOn (fun i:Fin (m-1)=>e ⟨i.1,by omega⟩) (I:Set (Fin (m-1))):=by
          intro i _ j _ heq;have hfin:=e.injective heq;exact Fin.ext (congrArg (Fin.val:Fin m->ℕ) hfin)
        calc I.card≤(t.erase (t.max' hne_t)).card:=card_le_card_of_injOn _ hmaps hinj
          _=2:=by rw[card_erase_of_mem (max'_mem t hne_t),ht3]
    _=2*(Qb S).card:=by rw[Finset.sum_const,smul_eq_mul,mul_comm]
 omega
lemma Xf (A:Zf ℕ) :2*((A ×ˢ A).filter (fun z=>z.1< z.2)).card=A.card*(A.card-1):=by
 set S1:=(A ×ˢ A).filter (fun z=>z.1< z.2)
 set S2:=(A ×ˢ A).filter (fun z=>z.2< z.1)
 have heq':S2.card=S1.card:=by
  refine card_bij (fun z _=>(z.2,z.1)) ?_ ?_ ?_
  ·intro z hz;obtain⟨hP',hlt⟩:=Za.mp hz
   obtain⟨hx,hy⟩:=Zh.mp hP';exact Za.mpr ⟨Zh.mpr ⟨hy,hx⟩,hlt⟩
  ·intro z _ w _ h;ext <;> [exact congrArg Prod.snd h;exact congrArg Prod.fst h]
  ·intro z hz;obtain⟨hP',hlt⟩:=Za.mp hz
   obtain⟨hx,hy⟩:=Zh.mp hP';exact⟨(z.2,z.1),Za.mpr ⟨Zh.mpr ⟨hy,hx⟩,hlt⟩,rfl⟩
 have hdisj:Disjoint S1 S2:=by
  rw[Zk];intro z h1 h2
  have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
 have hunion:S1∪S2=(A ×ˢ A).filter (fun z=>¬ (z.1=z.2)):=by
  ext z;simp only[S1,S2,Zd,Za];constructor
  ·rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exact⟨h1,by omega⟩
  ·rintro⟨h1,h2⟩;rcases lt_or_gt_of_ne h2 with h|h
   ·exact Or.inl ⟨h1,h⟩
   ·exact Or.inr ⟨h1,h⟩
 have hdiag:((A ×ˢ A).filter (fun z=>z.1=z.2)).card=A.card:=by
  refine card_bij (fun z _=>z.1) ?_ ?_ ?_
  ·intro z hz;exact (Zh.mp (Za.mp hz).1).1
  ·intro z hz w hw hzw
   have e1:=(Za.mp hz).2;have e2:=(Za.mp hw).2
   ext <;> omega
  ·intro x hx;exact⟨(x,x),Za.mpr ⟨Zh.mpr ⟨hx,hx⟩,rfl⟩,rfl⟩
 have hpart:=card_filter_add_card_filter_not (s:=A ×ˢ A) (p:=fun z=>z.1=z.2)
 rw[hdiag,card_product,←hunion,Zq hdisj,heq'] at hpart
 have hmul:A.card*(A.card-1)+A.card=A.card*A.card:=by
  rcases Nat.eq_zero_or_pos A.card with h0|hpos
  ·simp[h0]
  ·obtain⟨t,ht⟩:∃ t,A.card=t+1:=⟨A.card-1,by omega⟩
   rw[ht];simp only[Nat.add_sub_cancel];ring
 omega
lemma Wy (r:ℕ) (hr:10≤ r)
  (P:Zf ℕ) (hP:P⊆Icc 2 (r-1))
  (res:ℕ->ℕ) :
  (((range r ×ˢ range r).filter (fun z =>
   z.1< z.2/\∃ p∈P,z.1 % p=res p/\z.2 % p=res p)).card:ℝ) ≤
   (3/8:ℝ)*(r:ℝ)^2+(r:ℝ)*(log (r:ℝ)+2):=by
 set Bad:=(range r ×ˢ range r).filter (fun z =>
  z.1< z.2/\∃ p∈P,z.1 % p=res p/\z.2 % p=res p)
 have hsub:Bad⊆P.biUnion (fun p =>
   (range r ×ˢ range r).filter (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)):=by
  intro z hz;obtain⟨hzR,hlt,p,hp,h1,h2⟩:=Za.mp hz;exact mem_biUnion.mpr ⟨p,hp,Za.mpr ⟨hzR,hlt,h1,h2⟩⟩
 have hper_p:∀ p∈P,((((range r ×ˢ range r).filter
    (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)).card:ℝ)) ≤
    (r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ)):=by
  intro p hp;have hp2:2≤ p:=(Zb.mp (hP hp)).1
  set C:=(range r).filter (fun x=>x % p=res p)
  have hC_card:C.card≤ r/p+1:=by
   have hinj:Set.InjOn (fun x=>x/p) (C:Set ℕ):=by intro x hx y hy hxy;dsimp only at hxy;have hm1:=(Za.mp (Zc.mp hx)).2;have hm2:=(Za.mp (Zc.mp hy)).2;have e1:=Nat.div_add_mod x p;have e2:=Nat.div_add_mod y p;rw[hxy,hm1,←hm2] at e1;omega
   have hmaps:Set.MapsTo (fun x=>x/p) (C:Set ℕ) ((range (r/p+1):Zf ℕ):Set ℕ):=by
    intro x hx;have hxr:=mem_range.mp (Za.mp (Zc.mp hx)).1
    exact Zc.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega:x≤ r))))
   exact (card_le_card_of_injOn _ hmaps hinj).trans (by rw[card_range])
  set Tri:=(range r ×ˢ range r).filter (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)
  have hsubC:Tri⊆(C ×ˢ C).filter (fun z=>z.1< z.2):=by
   intro z hz;obtain⟨hP',hlt,m1,m2⟩:=Za.mp hz;obtain⟨hx,hy⟩:=Zh.mp hP'
   exact Za.mpr ⟨Zh.mpr
    ⟨Za.mpr ⟨hx,m1⟩,Za.mpr ⟨hy,m2⟩⟩,hlt⟩
  have h2Tri:2*Tri.card≤ C.card*(C.card-1):=by
   calc 2*Tri.card≤2*((C ×ˢ C).filter (fun z=>z.1< z.2)).card :=
         Yd 2 (Zm hsubC)
     _=C.card*(C.card-1):=Xf C
  have h2Tri':2*Tri.card≤(r/p+1)*(r/p) :=h2Tri.trans (Nat.mul_le_mul hC_card (Nat.sub_le_of_le_add hC_card))
  have hR:2*(Tri.card:ℝ)≤((r:ℝ)/(p:ℝ)+1)*((r:ℝ)/(p:ℝ)):=by
   have hcast:2*(Tri.card:ℝ)≤(((r/p:ℕ):ℝ)+1)*((r/p:ℕ):ℝ):=by exact_mod_cast h2Tri'
   have hdiv:((r/p:ℕ):ℝ)≤(r:ℝ)/(p:ℝ):=Nat.cast_div_le;nlinarith[Nat.cast_nonneg (α:=ℝ) (r/p)]
  have halg:((r:ℝ)/(p:ℝ)+1)*((r:ℝ)/(p:ℝ)) =2*((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))):=by ring
  linarith
 have hBad_sum:(Bad.card:ℝ)≤∑ p∈Icc 2 (r-1),((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))):=by
  calc (Bad.card:ℝ)
      ≤ ∑ p∈P,((((range r ×ˢ range r).filter
          (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)).card:ℝ)):=by
        exact_mod_cast (Zm hsub).trans card_biUnion_le
    _≤∑ p∈P,((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))) :=
        Finset.sum_le_sum hper_p
    _≤∑ p∈Icc 2 (r-1),((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hP (fun _ _ _=>by positivity)
 have hsq_sum:∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2≤3/4:=by
  have hdisj:Disjoint ({2}:Zf ℕ) (Icc 3 (r-1)):=by rw[Zk];intro p h1 h2;simp only[Zj] at h1;have:=(Zb.mp h2).1;omega
  have hsub2:Icc 2 (r-1)⊆({2}:Zf ℕ)∪Icc 3 (r-1):=by intro p hp;simp only[Zb,Zd,Zj] at hp ⊢;omega
  have htail:=Vc 2 (r-1) (by omega)
  calc ∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2
      ≤ ∑ p∈({2}:Zf ℕ)∪Icc 3 (r-1),(1:ℝ)/(p:ℝ)^2 :=sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _=>by positivity)
    _=(1:ℝ)/(2:ℝ)^2+∑ p∈Icc 3 (r-1),(1:ℝ)/(p:ℝ)^2:=by
        rw[Finset.sum_union hdisj,Finset.sum_singleton];push_cast;rfl
    _≤3/4:=by norm_num at htail ⊢;linarith
 have hharm:∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)≤ log (r:ℝ)+1:=by
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)).trans
   (Q0 r (by omega))
  intro p hp;simp only[Zb] at hp ⊢;omega
 rw[Finset.sum_add_distrib] at hBad_sum
 have hf1:∑ p∈Icc 2 (r-1),(r:ℝ)^2/(2*(p:ℝ)^2) =((r:ℝ)^2/2)*∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2:=by
  rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=>?_;ring
 have hf2:∑ p∈Icc 2 (r-1),(r:ℝ)/(2*(p:ℝ)) =((r:ℝ)/2)*∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ):=by
  rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=>?_;ring
 rw[hf1,hf2] at hBad_sum;have hr_nn:(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
 have hlog_nn:0≤ log (r:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ r))
 nlinarith
private lemma Vv {p₀ K i:ℕ} (hp₀:0< p₀) (hdvd:p₀ ∣ K+i) :i % p₀=(p₀-K % p₀) % p₀:=by
 have hsum0:(K+i) % p₀=0:=Nat.mod_eq_zero_of_dvd hdvd
 have h1:(K % p₀+i % p₀) % p₀=0:=by rwa[Nat.add_mod] at hsum0
 have h2:=Nat.mod_lt K hp₀;have h3:=Nat.mod_lt i hp₀
 rcases Nat.eq_zero_or_pos (K % p₀) with hK0|hKpos
 ·rw[hK0] at h1 ⊢
  simp only[Nat.sub_zero,Nat.mod_self,zero_add] at h1 ⊢;rw[Nat.mod_eq_of_lt h3] at h1;exact h1
 ·have hsum_eq:K % p₀+i % p₀=p₀:=by
   have hlt2:K % p₀+i % p₀<2*p₀:=by omega
   have hdiv:=Nat.div_add_mod (K % p₀+i % p₀) p₀;rw[h1,add_zero] at hdiv
   have hq1:(K % p₀+i % p₀)/p₀=1:=by
    rcases lt_trichotomy ((K % p₀+i % p₀)/p₀) 1 with hlt|heq|hgt
    ·rw[Nat.lt_one_iff.mp hlt,mul_zero] at hdiv;omega
    ·exact heq
    ·have:2*p₀≤ p₀*((K % p₀+i % p₀)/p₀):=by nlinarith
     omega
   rw[hq1,mul_one] at hdiv;exact hdiv.symm
  have hsub_lt:p₀-K % p₀< p₀:=Nat.sub_lt hp₀ hKpos;rw[Nat.mod_eq_of_lt hsub_lt];exact Nat.eq_sub_of_add_eq' hsum_eq
private lemma X7 {S P:Zf ℕ} {a d p q w:ℕ}
  (hPS:P⊆S) (hPcard:P.card=p) (hPmax:∀ A⊆S,IsAP A->A.card≤ p)
  (hPeq:∀ x,x∈P↔∃ i< p,x=a+i*d)
  (hm:5100≤ S.card) (hq_def:q=S.card-p) (hq2:100*q< S.card)
  (hd_pos:0< d) (hwS:w∈S) (hwP:w∉P) (hmod:w % d=a % d) :
  S.card^2≤100*((Qb S).filter (fun t=>w∈t/\(t.erase w)⊆P)).card:=by
 set m:=S.card
 have hp_big:5049≤ p:=by omega
 set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 have hw_not_in_range:w< a\/a+p*d< w:=by
  by_contra h
  push Not at h
  have hdvd:d ∣ w-a:=(Nat.modEq_iff_dvd' h.1).mp hmod.symm;obtain⟨i,hi⟩:=hdvd
  have hwi:w=a+i*d:=by rw[Nat.mul_comm];omega
  rcases lt_or_ge i p with hilt|hige
  ·exact hwP ((hPeq w).mpr ⟨i,hilt,hwi⟩)
  ·have hip:i=p:=by
    have:i*d≤ p*d:=by omega
    have:=Nat.le_of_mul_le_mul_right this hd_pos
    omega
   have hP1:IsAP (insert w P):=by
    refine⟨a,d,p+1,by omega,fun _=>hd_pos,fun x=>?_⟩
    rw[Zx,hPeq]
    constructor
    ·rintro (rfl|⟨j,hj,rfl⟩)
     ·exact⟨p,by omega,by rw[hwi,hip]⟩
     ·exact⟨j,by omega,rfl⟩
    ·rintro⟨j,hj,rfl⟩
     rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt|rfl
     ·exact Or.inr ⟨j,hjlt,rfl⟩
     ·exact Or.inl (by rw[hwi,hip])
   have hcard1:(insert w P).card=p+1:=by rw[card_insert_of_notMem hwP,hPcard]
   have hle:=hPmax (insert w P) (insert_subset_iff.mpr ⟨hwS,hPS⟩) hP1;omega
 set Clean:=(range p).filter (fun i =>
  ∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))
 have hClean_card:p-q≤ Clean.card:=by
  set Dirty:=(range p).filter (fun i =>
   ∃ u∈Q,a+i*d< u/\u< a+(i+1)*d)
  have hDirty_le:Dirty.card≤ Q.card:=by
   have hch:∀ i∈Dirty,∃ u∈Q,a+i*d< u/\u< a+(i+1)*d:=by intro i hi;exact (Za.mp hi).2
   let fu:ℕ->ℕ:=fun i=>if hi:i∈Dirty then (hch i hi).choose else 0
   have hfu:∀ i∈Dirty,fu i∈Q/\a+i*d< fu i/\fu i< a+(i+1)*d:=by intro i hi;simpa [fu,dif_pos hi] using (hch i hi).choose_spec
   refine card_le_card_of_injOn fu (fun i hi=>Zc.mpr (hfu i (Zc.mp hi)).1) ?_
   intro i₁ hi₁ i₂ hi₂ heq;have h1:=hfu i₁ (Zc.mp hi₁);have h2:=hfu i₂ (Zc.mp hi₂);rw[heq] at h1
   have hlt1:i₁*d<(i₂+1)*d:=by omega
   have hlt2:i₂*d<(i₁+1)*d:=by omega
   have hle1:i₁< i₂+1:=Nat.lt_of_mul_lt_mul_right hlt1;have hle2:i₂< i₁+1:=Nat.lt_of_mul_lt_mul_right hlt2;omega
  have heqD:(range p).filter (fun i=>¬ ∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))=Dirty:=by ext i;simp[Dirty]
  have hpart:Clean.card+Dirty.card=p:=by
   have h0:=card_filter_add_card_filter_not (s:=range p)
    (p:=fun i=>∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))
   rw[heqD,card_range] at h0;exact h0
  omega
 let K:ℕ:=if a+p*d< w then (w-a)/d else (a-w)/d
 let res:ℕ->ℕ:=fun p₀=>if a+p*d< w then K % p₀ else (p₀-K % p₀) % p₀
 have hK_eq:(a+p*d< w->w=a+K*d/\p< K) ∧
        (w< a->a=w+K*d/\2≤ K):=by
  constructor
  ·intro hgt
   have hKdef:K=(w-a)/d:=if_pos hgt
   obtain⟨t,ht⟩:=(Nat.modEq_iff_dvd' (by omega:a≤ w)).mp hmod.symm
   have ht_eq:K=t:=by rw[hKdef,ht,Nat.mul_div_cancel_left _ hd_pos]
   have ht_gt:p< t:=by
    have:p*d< t*d:=by rw[Nat.mul_comm t d];omega
    exact Nat.lt_of_mul_lt_mul_right this
   exact⟨by rw[ht_eq,Nat.mul_comm];omega,by omega⟩
  ·intro hlt
   have hKdef:K=(a-w)/d:=if_neg (by omega)
   obtain⟨t,ht⟩:=(Nat.modEq_iff_dvd' (by omega:w≤ a)).mp hmod
   have ht_eq:K=t:=by rw[hKdef,ht,Nat.mul_div_cancel_left _ hd_pos]
   have ht2:2≤ t:=by
    by_contra hlt2
    have ht01:t=0\/t=1:=by omega
    rcases ht01 with rfl|rfl
    ·omega
    ·have haw:a=w+d:=by simp only[mul_one] at ht;omega
     have hP1:IsAP (insert w P):=by
      refine⟨w,d,p+1,by omega,fun _=>hd_pos,fun x=>?_⟩
      rw[Zx,hPeq]
      constructor
      ·rintro (rfl|⟨j,hj,rfl⟩)
       ·exact⟨0,by omega,by simp⟩
       ·refine⟨j+1,by omega,?_⟩
        rw[haw];ring
      ·rintro⟨j,hj,rfl⟩
       rcases j with _|j
       ·exact Or.inl (by simp)
       ·refine Or.inr ⟨j,by omega,?_⟩
        rw[haw];ring
     have hcard1:(insert w P).card=p+1:=by rw[card_insert_of_notMem hwP,hPcard]
     have hle:=hPmax (insert w P) (insert_subset_iff.mpr ⟨hwS,hPS⟩) hP1;omega
   exact⟨by rw[ht_eq,Nat.mul_comm];omega,by omega⟩
 have hgood_aligned:∀ i∈Clean,∀ j∈Clean,i< j →
   ¬ Qk S {w,a+i*d,a+j*d} →
   ∃ p₀∈(Icc 2 (p-1)).filter Nat.Prime,i % p₀=res p₀/\j % p₀=res p₀:=by
  intro i hi j hj hij hnotbad;have hiP:i< p:=mem_range.mp (Za.mp hi).1;have hjP:j< p:=mem_range.mp (Za.mp hj).1;have hxi:a+i*d∈S:=hPS ((hPeq _).mpr ⟨i,hiP,rfl⟩);have hxj:a+j*d∈S:=hPS ((hPeq _).mpr ⟨j,hjP,rfl⟩)
  have hne_wi:w≠a+i*d:=fun h=>hwP (h ▸ (hPeq _).mpr ⟨i,hiP,rfl⟩)
  have hne_wj:w≠a+j*d:=fun h=>hwP (h ▸ (hPeq _).mpr ⟨j,hjP,rfl⟩)
  have hne_ij:a+i*d≠a+j*d:=by
   have:i*d< j*d:=Nat.mul_lt_mul_of_pos_right hij hd_pos;omega
  have hcard3:({w,a+i*d,a+j*d}:Zf ℕ).card=3:=by
   rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   ·exact Finset.notMem_singleton.mpr hne_ij
   ·simp[hne_wi,hne_wj]
  have hsub3:({w,a+i*d,a+j*d}:Zf ℕ)⊆S:=by
   intro x hx;simp only[Zx,Zj] at hx
   rcases hx with rfl|rfl|rfl <;> assumption
  unfold Qk at hnotbad
  push Not at hnotbad
  obtain⟨A,⟨aA,δ,kA,hkA,hdA,hAeq⟩,hAS,htA⟩:=hnotbad hcard3 hsub3
  have hwA:w∈A:=htA (by simp)
  have hiA:a+i*d∈A:=htA (by simp)
  have hjA:a+j*d∈A:=htA (by simp)
  have hkA2:2≤ kA:=by
   have:3≤ A.card:=by rw[←hcard3];exact Zm htA
   rw[Qo hkA hdA hAeq] at this;omega
  have hδ_pos:0<δ:=hdA (by omega)
  obtain⟨iw,hiw,hweqA⟩:=(hAeq w).mp hwA;obtain⟨ii,hii,hieqA⟩:=(hAeq (a+i*d)).mp hiA;obtain⟨ij,hijA,hjeqA⟩:=(hAeq (a+j*d)).mp hjA
  have hii_lt_ij:ii< ij:=by
   have:a+i*d< a+j*d:=by
    have:=Nat.mul_lt_mul_of_pos_right hij hd_pos;omega
   have:ii*δ< ij*δ:=by omega
   exact Nat.lt_of_mul_lt_mul_right this
  have hdvd_ij:δ ∣ (j-i)*d:=by
   refine⟨ij-ii,?_⟩
   have:(j-i)*d=(a+j*d)-(a+i*d):=by rw[Nat.sub_mul];omega
   rw[this,hieqA,hjeqA]
   have:(aA+ij*δ)-(aA+ii*δ)=(ij-ii)*δ:=by rw[Nat.sub_mul];omega
   rw[this,mul_comm]
  have hδ'_ex:∃ δ':ℕ,2≤δ'/\δ' ∣ (j-i) ∧
    (a+p*d< w->δ' ∣ K-i)/\(w< a->δ' ∣ K+i):=by
   by_cases hdvd_d:d ∣ δ
   ·obtain⟨c,hc⟩:=hdvd_d
    have hc2:2≤ c:=by
     by_contra hlt2
     have hc1:c=1:=by
      rcases Nat.eq_zero_or_pos c with rfl|hcpos
      ·simp at hc;omega
      ·omega
     rw[hc1,mul_one] at hc
     have hAsubR:A⊆Qf S (a+i*d) d :=Qv hAS hd_pos (by rw[←hc];exact hAeq) hiA
     have hwR:w∈Qf S (a+i*d) d:=hAsubR hwA;have hPsubR:P⊆Qf S (a+i*d) d :=Qv hPS hd_pos hPeq ((hPeq _).mpr ⟨i,hiP,rfl⟩)
     have hcard_gt:p+1≤(Qf S (a+i*d) d).card:=by have h1:insert w P⊆Qf S (a+i*d) d:=insert_subset_iff.mpr ⟨hwR,hPsubR⟩;have h2:=Zm h1;rw[card_insert_of_notMem hwP,hPcard] at h2;exact h2
     have hle:=hPmax (Qf S (a+i*d) d) (Qz _ _ _) (Wh hd_pos hxi);omega
    refine⟨c,hc2,?_,?_,?_⟩
    ·rw[hc] at hdvd_ij
     obtain⟨t,ht⟩:=hdvd_ij
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
    ·intro hgt
     obtain⟨hwK,hKp⟩:=hK_eq.1 hgt
     have hδw:δ ∣ w-(a+i*d):=by
      have hltw:a+i*d< w:=by
       have:i*d< p*d:=Nat.mul_lt_mul_of_pos_right hiP hd_pos;omega
      have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
      refine⟨iw-ii,?_⟩
      rw[hweqA,hieqA];have:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
      rw[this,mul_comm]
     rw[hc,hwK] at hδw;obtain⟨t,ht⟩:=hδw
     have hsubK:a+K*d-(a+i*d)=(K-i)*d:=by rw[Nat.sub_mul];omega
     rw[hsubK] at ht
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
    ·intro hlt
     obtain⟨haK,-⟩:=hK_eq.2 hlt
     have hδw:δ ∣ (a+i*d)-w:=by
      have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
      refine⟨ii-iw,?_⟩
      rw[hweqA,hieqA];have:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
      rw[this,mul_comm]
     rw[hc,haK] at hδw;obtain⟨t,ht⟩:=hδw
     have haddK:w+K*d+i*d-w=(K+i)*d:=by rw[Nat.add_mul];omega
     rw[haddK] at ht
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
   ·have hstep_in:a+i*d+δ∈S:=by
     have hmemA:aA+(ii+1)*δ∈A:=(hAeq _).mpr ⟨ii+1,by omega,rfl⟩
     have heq_step:aA+(ii+1)*δ=a+i*d+δ:=by rw[hieqA];ring
     rw[←heq_step];exact hAS hmemA
    have hstep_notP:a+i*d+δ∉P:=by
     intro hmemP;obtain⟨i',-,hi'⟩:=(hPeq _).mp hmemP
     have hge:i≤ i':=Nat.le_of_mul_le_mul_right (by omega:i*d≤ i'*d) hd_pos
     have:δ=(i'-i)*d:=by rw[Nat.sub_mul];omega
     exact hdvd_d ⟨i'-i,by linarith⟩
    have hstep_inQ:a+i*d+δ∈Q:=Ye.mpr ⟨hstep_in,hstep_notP⟩
    have hδ_gt_d:d<δ:=by
     have hclean:=(Za.mp hi).2 (a+i*d+δ) hstep_inQ
     have hne_d:δ≠d:=fun h=>hdvd_d ⟨1,by omega⟩
     have hmul:a+(i+1)*d=a+i*d+d:=by ring
     rw[hmul] at hclean;omega
    set h:=Nat.gcd d δ;have hh_pos:0< h:=Nat.gcd_pos_of_pos_left δ hd_pos;have hh_le_d:h≤ d:=Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d δ);set δ':=δ/h;have hδ'h:δ'*h=δ:=Nat.div_mul_cancel (Nat.gcd_dvd_right d δ);have hdh:(d/h)*h=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d δ)
    have hδ'2:2≤δ':=by
     by_contra hlt2;have hlt2':δ'<2:=Nat.lt_of_not_ge hlt2
     rcases Nat.eq_zero_or_pos δ' with h0|hpos
     ·rw[h0] at hδ'h;omega
     ·have h1:δ'=1:=le_antisymm (Nat.lt_succ_iff.mp hlt2') hpos
      rw[h1,one_mul] at hδ'h;omega
    have hcop:Nat.Coprime δ' (d/h):=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hh_pos
    refine⟨δ',hδ'2,?_,?_,?_⟩
    ·obtain⟨t,ht⟩:=hdvd_ij
     have hdvd1:δ' ∣ (j-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((j-i)*(d/h))*h=(j-i)*((d/h)*h):=by ring
        _=(j-i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
    ·intro hgt
     obtain⟨hwK,hKp⟩:=hK_eq.1 hgt
     have hδw:δ ∣ (K-i)*d:=by
      have hltw:a+i*d< w:=by
       have:i*d< p*d:=Nat.mul_lt_mul_of_pos_right hiP hd_pos;omega
      have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
      refine⟨iw-ii,?_⟩
      have h1:(K-i)*d=w-(a+i*d):=by rw[hwK,Nat.sub_mul];omega
      rw[h1,hweqA,hieqA]
      have h2:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
      rw[h2,mul_comm]
     obtain⟨t,ht⟩:=hδw
     have hdvd1:δ' ∣ (K-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((K-i)*(d/h))*h=(K-i)*((d/h)*h):=by ring
        _=(K-i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
    ·intro hlt
     obtain⟨haK,-⟩:=hK_eq.2 hlt
     have hδw:δ ∣ (K+i)*d:=by
      have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
      refine⟨ii-iw,?_⟩
      have h1:(K+i)*d=(a+i*d)-w:=by rw[haK,Nat.add_mul];omega
      rw[h1,hweqA,hieqA]
      have h2:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
      rw[h2,mul_comm]
     obtain⟨t,ht⟩:=hδw
     have hdvd1:δ' ∣ (K+i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((K+i)*(d/h))*h=(K+i)*((d/h)*h):=by ring
        _=(K+i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
  obtain⟨δ',hδ'2,hδ'ij,hδ'gt,hδ'lt⟩:=hδ'_ex;set p₀:=δ'.minFac
  have hp₀_pr:p₀.Prime:=Nat.minFac_prime (by omega)
  have hp₀_dvd:p₀ ∣ δ':=Nat.minFac_dvd δ';have hp₀_ij:p₀ ∣ j-i:=hp₀_dvd.trans hδ'ij
  have hp₀_le:p₀≤ p-1:=(Nat.le_of_dvd (by omega:0< j-i) hp₀_ij).trans (by omega)
  have hmod_ij:i % p₀=j % p₀:=(Nat.modEq_iff_dvd' (le_of_lt hij)).mpr hp₀_ij
  have hi_res:i % p₀=res p₀:=by
   rcases hw_not_in_range with hlt|hgt
   ·rw[show res p₀=(p₀-K % p₀) % p₀ from if_neg (by omega)]
    exact Vv hp₀_pr.pos (hp₀_dvd.trans (hδ'lt hlt))
   ·rw[show res p₀=K % p₀ from if_pos hgt]
    obtain⟨-,hKp⟩:=hK_eq.1 hgt
    exact (Nat.modEq_iff_dvd' (by omega:i≤ K)).mpr (hp₀_dvd.trans (hδ'gt hgt))
  exact⟨p₀,Za.mpr ⟨Zb.mpr ⟨hp₀_pr.two_le,hp₀_le⟩,hp₀_pr⟩,hi_res,by rw[←hmod_ij];exact hi_res⟩
 set GoodPairs:=(range p ×ˢ range p).filter (fun z =>
  z.1< z.2/\∃ p₀∈(Icc 2 (p-1)).filter Nat.Prime,z.1 % p₀=res p₀/\z.2 % p₀=res p₀)
 set AllClean:=(Clean ×ˢ Clean).filter (fun z=>z.1< z.2)
 set BadPairs:=AllClean \ GoodPairs;have hAllClean:2*AllClean.card=Clean.card*(Clean.card-1):=Xf Clean
 have hinj_bp:Set.InjOn (fun z:ℕ × ℕ=>({w,a+z.1*d,a+z.2*d}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)):=by
  intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;have h1':=Za.mp (Ye.mp (Zc.mp h1)).1;have h2':=Za.mp (Ye.mp (Zc.mp h2)).1;dsimp only at h1' h2';have hi1:i₁< p:=mem_range.mp (Za.mp (Zh.mp h1'.1).1).1;have hj1:j₁< p:=mem_range.mp (Za.mp (Zh.mp h1'.1).2).1;have hi2:i₂< p:=mem_range.mp (Za.mp (Zh.mp h2'.1).1).1;have hj2:j₂< p:=mem_range.mp (Za.mp (Zh.mp h2'.1).2).1
  have hlt1:a+i₁*d< a+j₁*d:=by
   have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
  have hlt2:a+i₂*d< a+j₂*d:=by
   have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
  have herase:({a+i₁*d,a+j₁*d}:Zf ℕ)={a+i₂*d,a+j₂*d}:=by
   have hnw1:w∉({a+i₁*d,a+j₁*d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₁,hi1,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨j₁,hj1,rfl⟩)⟩
   have hnw2:w∉({a+i₂*d,a+j₂*d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₂,hi2,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨j₂,hj2,rfl⟩)⟩
   have:=congrArg (fun s=>erase s w) heq
   simpa [erase_insert hnw1,erase_insert hnw2] using this
  have hmin:a+i₁*d=a+i₂*d:=by
   have h1m:a+i₁*d∈({a+i₂*d,a+j₂*d}:Zf ℕ):=by rw[←herase];simp
   have h2m:a+i₂*d∈({a+i₁*d,a+j₁*d}:Zf ℕ):=by rw[herase];simp
   simp only[Zx,Zj] at h1m h2m;omega
  have hmax:a+j₁*d=a+j₂*d:=by
   have h1m:a+j₁*d∈({a+i₂*d,a+j₂*d}:Zf ℕ):=by rw[←herase];simp
   have h2m:a+j₂*d∈({a+i₁*d,a+j₁*d}:Zf ℕ):=by rw[herase];simp
   simp only[Zx,Zj] at h1m h2m;omega
  ext <;> dsimp
  ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
  ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
 have hmaps_bp:Set.MapsTo (fun z:ℕ × ℕ=>({w,a+z.1*d,a+z.2*d}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)) (((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):Set (Zf ℕ)):=by
  intro ⟨i,j⟩ hij;obtain⟨hAC,hnotG⟩:=Ye.mp (Zc.mp hij);obtain⟨hCC,hlt⟩:=Za.mp hAC;obtain⟨hiC,hjC⟩:=Zh.mp hCC;have hiP:=mem_range.mp (Za.mp hiC).1;have hjP:=mem_range.mp (Za.mp hjC).1
  have hbad:Qk S {w,a+i*d,a+j*d}:=by
   by_contra hnb;obtain⟨p₀,hp₀,m1,m2⟩:=hgood_aligned i hiC j hjC hlt hnb
   exact hnotG (Za.mpr ⟨Zh.mpr
    ⟨mem_range.mpr hiP,mem_range.mpr hjP⟩,hlt,p₀,hp₀,m1,m2⟩)
  refine Zc.mpr (Za.mpr ⟨(Qh S _).mpr hbad,by simp,?_⟩)
  intro x hx;obtain⟨hxw,hxin⟩:=Zw.mp hx;simp only[Zx,Zj] at hxin
  rcases hxin with rfl|rfl|rfl
  ·exact absurd rfl hxw
  ·exact (hPeq _).mpr ⟨i,hiP,rfl⟩
  ·exact (hPeq _).mpr ⟨j,hjP,rfl⟩
 have hbp_le:BadPairs.card≤((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=card_le_card_of_injOn _ hmaps_bp hinj_bp
 have hGood_le:(GoodPairs.card:ℝ)≤(3/8:ℝ)*(p:ℝ)^2+(p:ℝ)*(log (p:ℝ)+2) :=Wy p (by omega) ((Icc 2 (p-1)).filter Nat.Prime) (Zl _ _) res
 have hlog_le:log (p:ℝ)≤(p:ℝ)/25-2:=by
  have hpR:(5049:ℝ)≤(p:ℝ):=by exact_mod_cast hp_big
  have hsq_pos:0< Real.sqrt (p:ℝ):=Real.sqrt_pos.mpr (by linarith)
  have hlog_sq:log (p:ℝ)=2*log (Real.sqrt (p:ℝ)):=by
   rw[Real.log_sqrt (by linarith)];ring
  have hle1:log (Real.sqrt (p:ℝ))≤ Real.sqrt (p:ℝ)-1 :=Real.log_le_sub_one_of_pos hsq_pos
  have hsq_le:Real.sqrt (p:ℝ)≤(p:ℝ)/50:=by
   rw[Real.sqrt_le_left (by linarith)];nlinarith
  linarith
 have hBad_ge:(AllClean.card:ℝ)-(GoodPairs.card:ℝ)≤(BadPairs.card:ℝ):=by
  have h1:AllClean.card≤ BadPairs.card+GoodPairs.card:=by have hs:BadPairs.card+(AllClean∩GoodPairs).card=AllClean.card :=card_sdiff_add_card_inter AllClean GoodPairs;have hi:(AllClean∩GoodPairs).card≤ GoodPairs.card :=Zm Yg;omega
  have h1R:(AllClean.card:ℝ)≤(BadPairs.card:ℝ)+(GoodPairs.card:ℝ):=by exact_mod_cast h1
  linarith
 have hAC_ge:((p-q:ℕ):ℝ)*(((p-q:ℕ):ℝ)-1)/2≤(AllClean.card:ℝ):=by
  have h1:(p-q)*(p-q-1)≤2*AllClean.card:=by rw[hAllClean];exact Nat.mul_le_mul hClean_card (Nat.sub_le_sub_right hClean_card 1)
  have h1R:((p-q:ℕ):ℝ)*((p-q-1:ℕ):ℝ)≤2*(AllClean.card:ℝ):=by exact_mod_cast h1
  have hsub1:((p-q-1:ℕ):ℝ)=((p-q:ℕ):ℝ)-1:=by
   rw[Nat.cast_sub (by omega)];simp
  rw[hsub1] at h1R;linarith
 have hp_le_m:p≤ m:=hPcard ▸ Zm hPS
 have hpq_R:((p-q:ℕ):ℝ)=(p:ℝ)-(q:ℝ):=Nat.cast_sub (by omega)
 have hm_eq:(m:ℝ)=(p:ℝ)+(q:ℝ):=by exact_mod_cast (by omega:m=p+q)
 have hq_lt:100*(q:ℝ)<(m:ℝ):=by exact_mod_cast hq2
 have hp_R:(5049:ℝ)≤(p:ℝ):=by exact_mod_cast hp_big
 have hbp_R:(BadPairs.card:ℝ)≤(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by exact_mod_cast hbp_le
 have hfinalR:(m:ℝ)^2≤100*(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by nlinarith only[hGood_le,hlog_le,hBad_ge,hAC_ge,hpq_R,hm_eq,hq_lt,hp_R,hbp_R,Nat.cast_nonneg (α:=ℝ) q]
 exact_mod_cast hfinalR
private lemma W7 {S P:Zf ℕ} {a d p q w b r:ℕ} {dir:Bool}
  (hPS:P⊆S) (hPcard:P.card=p)
  (hPeq:∀ x,x∈P↔∃ i< p,x=a+i*d)
  (hm:5100≤ S.card) (hq_def:q=S.card-p) (hq2:100*q< S.card)
  (hd_pos:0< d) (hwS:w∈S) (hmod:w % d≠a % d)
  (hr_big:2500≤ r) (_hrp:r≤ p) (hp_le_2r:p≤2*r+1)
  (hmemP:∀ i< r,(if dir then b+i*d else b-i*d)∈P)
  (hwb:if dir then w< b else b< w/\(r-1)*d≤ b)
  (hmodP:∀ i< r,(if dir then b+i*d else b-i*d) % d=a % d) :
  S.card^2≤100*((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:=by
 set m:=S.card;set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 let pt:ℕ->ℕ:=fun i=>if dir then b+i*d else b-i*d
 have hdist:∀ i< r,(if dir then pt i-w else w-pt i) =(if dir then b-w else w-b)+i*d:=by
  intro i hi
  cases dir
  ·simp only[pt,Bool.false_eq_true,↓reduceIte] at hwb ⊢
   have:i*d≤ b:=(Yc d (by omega:i≤ r-1)).trans hwb.2
   omega
  ·simp only[pt,↓reduceIte] at hwb ⊢;omega
 set gap0:=if dir then b-w else w-b
 have hgap0_pos:0< gap0:=by cases dir <;> simp[gap0] at hwb ⊢ <;> omega
 have hd_not_dvd:¬ (d ∣ gap0):=by
  intro ⟨t,ht⟩
  have hb0:b % d=a % d:=by simpa [pt] using hmodP 0 (by omega)
  apply hmod;rw[←hb0]
  cases dir
  ·simp only[gap0,Bool.false_eq_true,↓reduceIte] at ht hwb
   exact ((Nat.modEq_iff_dvd' hwb.1.le).mpr ⟨t,ht⟩).symm
  ·simp only[gap0,↓reduceIte] at ht hwb
   exact (Nat.modEq_iff_dvd' hwb.le).mpr ⟨t,ht⟩
 set g:=Nat.gcd d gap0;have hg_pos:0< g:=Nat.gcd_pos_of_pos_left gap0 hd_pos;set d':=d/g;set c₀:=gap0/g;have hd'g:d'*g=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d gap0);have hc₀g:c₀*g=gap0:=Nat.div_mul_cancel (Nat.gcd_dvd_right d gap0)
 have hcop_cd:Nat.Coprime c₀ d':=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hg_pos
 set Clean:=(range r).filter (fun i =>
  ∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))
 have hClean_card:r-q≤ Clean.card:=by
  set Dirty:=(range r).filter (fun i =>
   ∃ u∈Q,min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1)))
  have hDirty_le:Dirty.card≤ Q.card:=by
   have hch:∀ i∈Dirty,∃ u∈Q,min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1)):=by intro i hi;exact (Za.mp hi).2
   let fu:ℕ->ℕ:=fun i=>if hi:i∈Dirty then (hch i hi).choose else 0
   have hfu:∀ i∈Dirty,fu i∈Q/\min (pt i) (pt (i+1))< fu i/\fu i< max (pt i) (pt (i+1)):=by intro i hi;simpa [fu,dif_pos hi] using (hch i hi).choose_spec
   refine card_le_card_of_injOn fu
    (fun i hi=>Zc.mpr (hfu i (Zc.mp hi)).1) ?_
   intro i₁ hi₁ i₂ hi₂ heq;have h1:=hfu i₁ (Zc.mp hi₁);have h2:=hfu i₂ (Zc.mp hi₂);rw[heq] at h1
   cases dir
   ·simp only[pt,Bool.false_eq_true,↓reduceIte] at h1 h2 hwb
    rcases lt_trichotomy i₁ i₂ with hlt|heqi|hgt
    ·exfalso
     have hle1:b-i₂*d≤ b-(i₁+1)*d :=Nat.sub_le_sub_left (Yc d (by omega)) b
     have hmin1:min (b-i₁*d) (b-(i₁+1)*d)=b-(i₁+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
     have hmax2:max (b-i₂*d) (b-(i₂+1)*d)=b-i₂*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
     rw[hmin1] at h1;rw[hmax2] at h2;omega
    ·exact heqi
    ·exfalso
     have hle1:b-i₁*d≤ b-(i₂+1)*d :=Nat.sub_le_sub_left (Yc d (by omega)) b
     have hmin2:min (b-i₂*d) (b-(i₂+1)*d)=b-(i₂+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
     have hmax1:max (b-i₁*d) (b-(i₁+1)*d)=b-i₁*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
     rw[hmax1] at h1;rw[hmin2] at h2;omega
   ·simp only[pt,↓reduceIte] at h1 h2
    have hm1:min (b+i₁*d) (b+(i₁+1)*d)=b+i₁*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hM1:max (b+i₁*d) (b+(i₁+1)*d)=b+(i₁+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    have hm2:min (b+i₂*d) (b+(i₂+1)*d)=b+i₂*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hM2:max (b+i₂*d) (b+(i₂+1)*d)=b+(i₂+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    rw[hm1,hM1] at h1;rw[hm2,hM2] at h2
    have hlt1:i₁*d<(i₂+1)*d:=by omega
    have hlt2:i₂*d<(i₁+1)*d:=by omega
    have:=Nat.lt_of_mul_lt_mul_right hlt1
    have:=Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have heqD:(range r).filter
    (fun i=>¬ ∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))=Dirty:=by
   ext i;simp only[Dirty,Za,not_forall,not_not,exists_prop]
  have hpart:Clean.card+Dirty.card=r:=by
   have h0:=card_filter_add_card_filter_not (s:=range r)
    (p:=fun i=>∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))
   rw[heqD,card_range] at h0;exact h0
  omega
 set Pset:=(Icc 2 (r-1)).filter (fun p₀=>p₀.Prime/\¬ (p₀ ∣ d'))
 have hres_ex:∀ p₀:ℕ,∃ r₀:ℕ,∀ i:ℕ,p₀∈Pset->p₀ ∣ c₀+i*d'->i % p₀=r₀:=by
  intro p₀
  by_cases hex:∃ i,p₀∈Pset/\p₀ ∣ c₀+i*d'
  ·obtain⟨i₀,hp₀,hdvd₀⟩:=hex
   refine⟨i₀ % p₀,fun i hp₀' hdvd=>?_⟩
   have hp₀_pr:p₀.Prime:=(Za.mp hp₀).2.1;have hndvd:¬ (p₀ ∣ d'):=(Za.mp hp₀).2.2
   rcases le_total i i₀ with hle|hge
   ·have hdiff:p₀ ∣ (i₀-i)*d':=by
     have:(c₀+i₀*d')-(c₀+i*d')=(i₀-i)*d':=by rw[Nat.sub_mul];omega
     rw[←this];exact Nat.dvd_sub hdvd₀ hdvd
    have hdi:p₀ ∣ i₀-i:=(hp₀_pr.dvd_mul.mp hdiff).resolve_right hndvd;exact (Nat.modEq_iff_dvd' hle).mpr hdi
   ·have hdiff:p₀ ∣ (i-i₀)*d':=by
     have:(c₀+i*d')-(c₀+i₀*d')=(i-i₀)*d':=by rw[Nat.sub_mul];omega
     rw[←this];exact Nat.dvd_sub hdvd hdvd₀
    have hdi:p₀ ∣ i-i₀:=(hp₀_pr.dvd_mul.mp hdiff).resolve_right hndvd;exact ((Nat.modEq_iff_dvd' hge).mpr hdi).symm
  ·exact⟨0,fun i hp₀ hdvd=>absurd ⟨i,hp₀,hdvd⟩ hex⟩
 choose res hres using hres_ex
 have hgood_aligned:∀ i∈Clean,∀ j∈Clean,i< j →
   ¬ Qk S {w,pt i,pt j} →
   ∃ p₀∈Pset,i % p₀=res p₀/\j % p₀=res p₀:=by
  intro i hi j hj hij hnotbad;have hiR:=mem_range.mp (Za.mp hi).1;have hjR:=mem_range.mp (Za.mp hj).1;have hxiS:pt i∈S:=hPS (hmemP i hiR);have hxjS:pt j∈S:=hPS (hmemP j hjR)
  have hne_wi:w≠pt i:=fun h=>hmod (by rw[h];exact hmodP i hiR)
  have hne_wj:w≠pt j:=fun h=>hmod (by rw[h];exact hmodP j hjR)
  have hgap_pt:(if dir then pt j-pt i else pt i-pt j)=(j-i)*d:=by
   cases dir
   ·simp only[pt,Bool.false_eq_true,↓reduceIte] at hwb ⊢
    have:j*d≤ b:=(Yc d (by omega:j≤ r-1)).trans hwb.2
    have:i*d≤ j*d:=Yc d (le_of_lt hij)
    rw[Nat.sub_mul];omega
   ·simp only[pt,↓reduceIte];rw[Nat.sub_mul];omega
  have hne_ij:pt i≠pt j:=by
   have hpos:0<(j-i)*d:=Nat.mul_pos (by omega) hd_pos
   cases dir <;> simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt <;> omega
  have hcard3:({w,pt i,pt j}:Zf ℕ).card=3:=by
   rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   ·exact Finset.notMem_singleton.mpr hne_ij
   ·simp[hne_wi,hne_wj]
  have hsub3:({w,pt i,pt j}:Zf ℕ)⊆S:=by
   intro x hx;simp only[Zx,Zj] at hx
   rcases hx with rfl|rfl|rfl <;> assumption
  unfold Qk at hnotbad
  push Not at hnotbad
  obtain⟨A,⟨aA,δ,kA,hkA,hdA,hAeq⟩,hAS,htA⟩:=hnotbad hcard3 hsub3
  have hwA:w∈A:=htA (by simp)
  have hiA:pt i∈A:=htA (by simp)
  have hjA:pt j∈A:=htA (by simp)
  have hkA2:2≤ kA:=by
   have:3≤ A.card:=by rw[←hcard3];exact Zm htA
   rw[Qo hkA hdA hAeq] at this;omega
  have hδ_pos:0<δ:=hdA (by omega)
  obtain⟨iw,hiw,hweqA⟩:=(hAeq w).mp hwA;obtain⟨ii,hii,hieqA⟩:=(hAeq (pt i)).mp hiA;obtain⟨ij,hijA,hjeqA⟩:=(hAeq (pt j)).mp hjA
  have hdvd_ij:δ ∣ (j-i)*d:=by
   cases dir
   ·simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt
    have hlt_pt:pt j< pt i:=by
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ij< ii:=Nat.lt_of_mul_lt_mul_right (by omega:ij*δ< ii*δ)
    refine⟨ii-ij,?_⟩
    rw[←hgap_pt,hieqA,hjeqA]
    have:aA+ii*δ-(aA+ij*δ)=(ii-ij)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
   ·simp only[↓reduceIte] at hgap_pt
    have hlt_pt:pt i< pt j:=by
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ii< ij:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< ij*δ)
    refine⟨ij-ii,?_⟩
    rw[←hgap_pt,hieqA,hjeqA]
    have:aA+ij*δ-(aA+ii*δ)=(ij-ii)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
  have hdvd_wi:δ ∣ gap0+i*d:=by
   have hdi:=hdist i hiR
   cases dir
   ·simp only[Bool.false_eq_true,↓reduceIte] at hdi
    have hlt_pt:pt i< w:=by omega
    have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
    refine⟨iw-ii,?_⟩
    rw[←hdi,hweqA,hieqA]
    have:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
   ·simp only[↓reduceIte] at hdi
    have hlt_pt:w< pt i:=by omega
    have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
    refine⟨ii-iw,?_⟩
    rw[←hdi,hweqA,hieqA]
    have:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
  have hndvd_d:¬ (d ∣ δ):=fun hdvd =>
   hd_not_dvd ((Nat.dvd_add_left (dvd_mul_left d i)).mp (hdvd.trans hdvd_wi))
  have hδ_gt_d:d<δ:=by
   have hclean:=(Za.mp hi).2
   have hne_d:δ≠d:=fun h=>hndvd_d ⟨1,by omega⟩
   cases dir
   ·have hlt_pt:pt j< pt i:=by
     simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ij< ii:=Nat.lt_of_mul_lt_mul_right (by omega:ij*δ< ii*δ)
    have hmemA:aA+(ii-1)*δ∈A:=(hAeq _).mpr ⟨ii-1,by omega,rfl⟩
    have huS:aA+(ii-1)*δ∈S:=hAS hmemA
    have hu_eq:aA+(ii-1)*δ+δ=pt i:=by
     rw[hieqA];have:(ii-1)*δ+δ=ii*δ:=by
      obtain⟨t,ht⟩:∃ t,ii=t+1:=⟨ii-1,by omega⟩
      rw[ht];simp;ring
     omega
    have hu_notP:aA+(ii-1)*δ∉P:=by
     intro hP'
     have hmodu:(aA+(ii-1)*δ) % d=a % d:=by obtain⟨s,-,hs⟩:=(hPeq _).mp hP';rw[hs,Nat.add_mul_mod_self_right]
     have hmodi:pt i % d=a % d:=hmodP i hiR
     have hdvd:d ∣ δ:=by
      have hd1:=(Nat.modEq_iff_dvd' (by omega:aA+(ii-1)*δ≤ pt i)).mp (hmodu.trans hmodi.symm)
      have hsub:pt i-(aA+(ii-1)*δ)=δ:=by omega
      rwa[hsub] at hd1
     exact hndvd_d hdvd
    have huQ:aA+(ii-1)*δ∈Q:=Ye.mpr ⟨huS,hu_notP⟩;have hc:=hclean (aA+(ii-1)*δ) huQ;simp only[pt,Bool.false_eq_true,↓reduceIte] at hc hu_eq hwb
    have hle_b:(i+1)*d≤ b:=by
     have:i+1≤ r-1:=by omega
     exact (Yc d this).trans hwb.2
    have hmin:min (b-i*d) (b-(i+1)*d)=b-(i+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
    have hmax:max (b-i*d) (b-(i+1)*d)=b-i*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
    rw[hmin,hmax] at hc
    have hstep_sub:b-i*d-(b-(i+1)*d)=d:=by
     have:(i+1)*d=i*d+d:=by ring
     omega
    omega
   ·have hlt_pt:pt i< pt j:=by
     simp only[↓reduceIte] at hgap_pt
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ii< ij:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< ij*δ)
    have hmemA:aA+(ii+1)*δ∈A:=(hAeq _).mpr ⟨ii+1,by omega,rfl⟩
    have huS:aA+(ii+1)*δ∈S:=hAS hmemA
    have hu_eq:aA+(ii+1)*δ=pt i+δ:=by rw[hieqA];ring
    have hu_notP:pt i+δ∉P:=by
     intro hP'
     have hmodu:(pt i+δ) % d=a % d:=by obtain⟨s,-,hs⟩:=(hPeq _).mp hP';rw[hs,Nat.add_mul_mod_self_right]
     have hmodi:pt i % d=a % d:=hmodP i hiR
     have hdvd:d ∣ δ:=by
      have:=(Nat.modEq_iff_dvd' (Nat.le_add_right (pt i) δ)).mp (hmodi.trans hmodu.symm)
      simpa using this
     exact hndvd_d hdvd
    have huQ:pt i+δ∈Q:=Ye.mpr ⟨hu_eq ▸ huS,hu_notP⟩;have hc:=hclean (pt i+δ) huQ;simp only[pt,↓reduceIte] at hc
    have hmin:min (b+i*d) (b+(i+1)*d)=b+i*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hmax:max (b+i*d) (b+(i+1)*d)=b+(i+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    rw[hmin,hmax] at hc
    have hmul:b+(i+1)*d=b+i*d+d:=by ring
    rw[hmul] at hc;omega
  set h:=Nat.gcd d δ;have hh_pos:0< h:=Nat.gcd_pos_of_pos_left δ hd_pos;have hh_le_d:h≤ d:=Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d δ);set δ':=δ/h;have hδ'h:δ'*h=δ:=Nat.div_mul_cancel (Nat.gcd_dvd_right d δ);have hdh:(d/h)*h=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d δ)
  have hδ'2:2≤δ':=by
   by_contra hlt2;have hlt2':δ'<2:=Nat.lt_of_not_ge hlt2
   rcases Nat.eq_zero_or_pos δ' with h0|hpos
   ·rw[h0] at hδ'h;omega
   ·have h1:δ'=1:=le_antisymm (Nat.lt_succ_iff.mp hlt2') hpos
    rw[h1,one_mul] at hδ'h;omega
  have hcop_h:Nat.Coprime δ' (d/h):=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hh_pos
  have hδ'ij:δ' ∣ j-i:=by
   obtain⟨t,ht⟩:=hdvd_ij
   have hdvd1:δ' ∣ (j-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
    calc ((j-i)*(d/h))*h=(j-i)*((d/h)*h):=by ring
      _=(j-i)*d:=by rw[hdh]
      _=δ*t:=ht
      _=(δ'*h)*t:=by rw[←hδ'h]
      _=(δ'*t)*h:=by ring)⟩
   exact hcop_h.dvd_of_dvd_mul_right hdvd1
  have hh_dvd_g:h ∣ g:=by
   refine Nat.dvd_gcd (Nat.gcd_dvd_left d δ) ?_
   have h1:h ∣ gap0+i*d:=(Nat.gcd_dvd_right d δ).trans hdvd_wi;have h2:h ∣ i*d:=dvd_mul_of_dvd_right (Nat.gcd_dvd_left d δ) i;exact (Nat.dvd_add_left h2).mp h1
  have hgh:(g/h)*h=g:=Nat.div_mul_cancel hh_dvd_g
  have hcop_gh:Nat.Coprime δ' (g/h):=by
   have hgh_dvd:g/h ∣ d/h:=by
    obtain⟨t,ht⟩:=Nat.gcd_dvd_left d gap0
    refine⟨t,Nat.eq_of_mul_eq_mul_right hh_pos ?_⟩
    have hstep1:g*t=((g/h)*h)*t:=congrArg (·*t) hgh.symm
    calc (d/h)*h=d:=hdh
      _=g*t:=ht
      _=((g/h)*h)*t:=hstep1
      _=((g/h)*t)*h:=by ring
   exact hcop_h.coprime_dvd_right hgh_dvd
  have hδ'ci:δ' ∣ c₀+i*d':=by
   obtain⟨t,ht⟩:=hdvd_wi
   have hdvd1:δ' ∣ (c₀+i*d')*(g/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
    calc ((c₀+i*d')*(g/h))*h=(c₀+i*d')*((g/h)*h):=by ring
      _=(c₀+i*d')*g:=by rw[hgh]
      _=c₀*g+i*(d'*g):=by ring
      _=gap0+i*d:=by rw[hc₀g,hd'g]
      _=δ*t:=ht
      _=(δ'*h)*t:=by rw[←hδ'h]
      _=(δ'*t)*h:=by ring)⟩
   exact hcop_gh.dvd_of_dvd_mul_right hdvd1
  set p₀:=δ'.minFac
  have hp₀_pr:p₀.Prime:=Nat.minFac_prime (by omega)
  have hp₀_dvd:p₀ ∣ δ':=Nat.minFac_dvd δ';have hp₀_ij:p₀ ∣ j-i:=hp₀_dvd.trans hδ'ij;have hp₀_ci:p₀ ∣ c₀+i*d':=hp₀_dvd.trans hδ'ci
  have hp₀_ndvd:¬ (p₀ ∣ d'):=by intro hdvd_d';have hc₀_dvd:p₀ ∣ c₀:=(Nat.dvd_add_left (dvd_mul_of_dvd_right hdvd_d' i)).mp hp₀_ci;have h1:p₀ ∣ Nat.gcd c₀ d':=Nat.dvd_gcd hc₀_dvd hdvd_d';rw[hcop_cd.gcd_eq_one] at h1;exact hp₀_pr.not_dvd_one h1
  have hp₀_le:p₀≤ r-1:=(Nat.le_of_dvd (by omega:0< j-i) hp₀_ij).trans (by omega)
  have hp₀_in:p₀∈Pset:=Za.mpr
   ⟨Zb.mpr ⟨hp₀_pr.two_le,hp₀_le⟩,hp₀_pr,hp₀_ndvd⟩
  have hi_mod:i % p₀=res p₀:=hres p₀ i hp₀_in hp₀_ci
  have hj_mod:j % p₀=res p₀:=by rw[←hi_mod];exact ((Nat.modEq_iff_dvd' (le_of_lt hij)).mpr hp₀_ij).symm
  exact⟨p₀,hp₀_in,hi_mod,hj_mod⟩
 set GoodPairs:=(range r ×ˢ range r).filter (fun z =>
  z.1< z.2/\∃ p₀∈Pset,z.1 % p₀=res p₀/\z.2 % p₀=res p₀)
 set AllClean:=(Clean ×ˢ Clean).filter (fun z=>z.1< z.2)
 set BadPairs:=AllClean \ GoodPairs;have hAllClean:2*AllClean.card=Clean.card*(Clean.card-1):=Xf Clean
 have hinj_bp:Set.InjOn (fun z:ℕ × ℕ=>({w,pt z.1,pt z.2}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)):=by
  intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;have h1':=Za.mp (Ye.mp (Zc.mp h1)).1;have h2':=Za.mp (Ye.mp (Zc.mp h2)).1;dsimp only at h1' h2';have hi1:i₁< r:=mem_range.mp (Za.mp (Zh.mp h1'.1).1).1;have hj1:j₁< r:=mem_range.mp (Za.mp (Zh.mp h1'.1).2).1;have hi2:i₂< r:=mem_range.mp (Za.mp (Zh.mp h2'.1).1).1;have hj2:j₂< r:=mem_range.mp (Za.mp (Zh.mp h2'.1).2).1
  have hnw1:w∉({pt i₁,pt j₁}:Zf ℕ):=by
   simp only[Zx,Zj,not_or]
   exact⟨fun h=>hmod (by rw[h];exact hmodP i₁ hi1),fun h=>hmod (by rw[h];exact hmodP j₁ hj1)⟩
  have hnw2:w∉({pt i₂,pt j₂}:Zf ℕ):=by
   simp only[Zx,Zj,not_or]
   exact⟨fun h=>hmod (by rw[h];exact hmodP i₂ hi2),fun h=>hmod (by rw[h];exact hmodP j₂ hj2)⟩
  have herase:({pt i₁,pt j₁}:Zf ℕ)={pt i₂,pt j₂}:=by
   have:=congrArg (fun s=>erase s w) heq
   simpa [erase_insert hnw1,erase_insert hnw2] using this
  have h1m:pt i₁∈({pt i₂,pt j₂}:Zf ℕ):=by rw[←herase];simp
  have h2m:pt i₂∈({pt i₁,pt j₁}:Zf ℕ):=by rw[herase];simp
  have h3m:pt j₁∈({pt i₂,pt j₂}:Zf ℕ):=by rw[←herase];simp
  have h4m:pt j₂∈({pt i₁,pt j₁}:Zf ℕ):=by rw[herase];simp
  simp only[Zx,Zj] at h1m h2m h3m h4m
  cases dir
  ·simp only[pt,Bool.false_eq_true,↓reduceIte] at h1m h2m h3m h4m hwb
   have hle1:j₁*d≤ b:=(Yc d (by omega:j₁≤ r-1)).trans hwb.2
   have hle2:j₂*d≤ b:=(Yc d (by omega:j₂≤ r-1)).trans hwb.2
   have hlt1:b-j₁*d< b-i₁*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
   have hlt2:b-j₂*d< b-i₂*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
   have ei:b-i₁*d=b-i₂*d:=by omega
   have ej:b-j₁*d=b-j₂*d:=by omega
   have hi1b:i₁*d≤ b:=(Yc d (by omega:i₁≤ r-1)).trans hwb.2
   have hi2b:i₂*d≤ b:=(Yc d (by omega:i₂≤ r-1)).trans hwb.2
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
  ·simp only[pt,↓reduceIte] at h1m h2m h3m h4m
   have hlt1:b+i₁*d< b+j₁*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
   have hlt2:b+i₂*d< b+j₂*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
   have ei:b+i₁*d=b+i₂*d:=by omega
   have ej:b+j₁*d=b+j₂*d:=by omega
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
 have hmaps_bp:Set.MapsTo (fun z:ℕ × ℕ=>({w,pt z.1,pt z.2}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)) (((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):Set (Zf ℕ)):=by
  intro ⟨i,j⟩ hij;obtain⟨hAC,hnotG⟩:=Ye.mp (Zc.mp hij);obtain⟨hCC,hlt⟩:=Za.mp hAC;obtain⟨hiC,hjC⟩:=Zh.mp hCC;have hiR:=mem_range.mp (Za.mp hiC).1;have hjR:=mem_range.mp (Za.mp hjC).1
  have hbad:Qk S {w,pt i,pt j}:=by
   by_contra hnb;obtain⟨p₀,hp₀,m1,m2⟩:=hgood_aligned i hiC j hjC hlt hnb
   exact hnotG (Za.mpr ⟨Zh.mpr
    ⟨mem_range.mpr hiR,mem_range.mpr hjR⟩,hlt,p₀,hp₀,m1,m2⟩)
  refine Zc.mpr (Za.mpr ⟨(Qh S _).mpr hbad,by simp,?_⟩)
  intro x hx;obtain⟨hxw,hxin⟩:=Zw.mp hx;simp only[Zx,Zj] at hxin
  rcases hxin with rfl|rfl|rfl
  ·exact absurd rfl hxw
  ·exact hmemP i hiR
  ·exact hmemP j hjR
 have hbp_le:BadPairs.card≤((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=card_le_card_of_injOn _ hmaps_bp hinj_bp
 have hGood_le:(GoodPairs.card:ℝ)≤(3/8:ℝ)*(r:ℝ)^2+(r:ℝ)*(log (r:ℝ)+2) :=Wy r (by omega) Pset (Zl _ _) res
 have hlog_le:log (r:ℝ)≤(r:ℝ)/25-2:=by
  have hrR:(2500:ℝ)≤(r:ℝ):=by exact_mod_cast hr_big
  have hsq_pos:0< Real.sqrt (r:ℝ):=Real.sqrt_pos.mpr (by linarith)
  have hlog_sq:log (r:ℝ)=2*log (Real.sqrt (r:ℝ)):=by
   rw[Real.log_sqrt (by linarith)];ring
  have hle1:log (Real.sqrt (r:ℝ))≤ Real.sqrt (r:ℝ)-1 :=Real.log_le_sub_one_of_pos hsq_pos
  have hsq_le:Real.sqrt (r:ℝ)≤(r:ℝ)/50:=by
   rw[Real.sqrt_le_left (by linarith)];nlinarith
  linarith
 have hBad_ge:(AllClean.card:ℝ)-(GoodPairs.card:ℝ)≤(BadPairs.card:ℝ):=by
  have h1:AllClean.card≤ BadPairs.card+GoodPairs.card:=by have hs:BadPairs.card+(AllClean∩GoodPairs).card=AllClean.card :=card_sdiff_add_card_inter AllClean GoodPairs;have hi:(AllClean∩GoodPairs).card≤ GoodPairs.card :=Zm Yg;omega
  have h1R:(AllClean.card:ℝ)≤(BadPairs.card:ℝ)+(GoodPairs.card:ℝ):=by exact_mod_cast h1
  linarith
 have hAC_ge:((r-q:ℕ):ℝ)*(((r-q:ℕ):ℝ)-1)/2≤(AllClean.card:ℝ):=by
  have h1:(r-q)*(r-q-1)≤2*AllClean.card:=by rw[hAllClean];exact Nat.mul_le_mul hClean_card (Nat.sub_le_sub_right hClean_card 1)
  have h1R:((r-q:ℕ):ℝ)*((r-q-1:ℕ):ℝ)≤2*(AllClean.card:ℝ):=by exact_mod_cast h1
  have hsub1:((r-q-1:ℕ):ℝ)=((r-q:ℕ):ℝ)-1:=by
   rw[Nat.cast_sub (by omega)];simp
  rw[hsub1] at h1R;linarith
 have hp_le_m:p≤ m:=hPcard ▸ Zm hPS
 have hrq_R:((r-q:ℕ):ℝ)=(r:ℝ)-(q:ℝ):=Nat.cast_sub (by omega)
 have hm_eq:(m:ℝ)=(p:ℝ)+(q:ℝ):=by exact_mod_cast (by omega:m=p+q)
 have hq_lt:100*(q:ℝ)<(m:ℝ):=by exact_mod_cast hq2
 have hr_R:(2500:ℝ)≤(r:ℝ):=by exact_mod_cast hr_big
 have h2r:(p:ℝ)≤2*(r:ℝ)+1:=by exact_mod_cast hp_le_2r
 have hbp_R:(BadPairs.card:ℝ)≤(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by exact_mod_cast hbp_le
 have hfinalR:(m:ℝ)^2≤100*(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by nlinarith only[hGood_le,hlog_le,hBad_ge,hAC_ge,hrq_R,hm_eq,hq_lt,hr_R,h2r,hbp_R,Nat.cast_nonneg (α:=ℝ) q]
 exact_mod_cast hfinalR
lemma Xu (S:Zf ℕ) (hm:5100≤ S.card)
  (hq1:1≤ S.card-Qc S) (hq2:100*(S.card-Qc S)< S.card) :
  (S.card-Qc S)*S.card^2≤100*(Qb S).card:=by
 set m:=S.card;set p:=Qc S;set q:=m-p
 obtain⟨P,hPS,⟨a,d,k,hk,hdk,hPeq⟩,hPcard,hPmax⟩:=Wo S (card_pos.mp (by omega))
 have hk_eq:k=p:=by rw[←Qo hk hdk hPeq,hPcard]
 subst hk_eq
 have hp_big:5049≤ p:=by omega
 have hd_pos:0< d:=hdk (by omega)
 set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 have hper_w:∀ w∈Q,m^2≤100*((Qb S).filter (fun t=>w∈t/\(t.erase w)⊆P)).card:=by
  intro w hwQ;obtain⟨hwS,hwP⟩:=Ye.mp hwQ
  by_cases hmod:w % d=a % d
  ·exact X7 hPS hPcard hPmax hPeq hm rfl hq2 hd_pos hwS hwP hmod
  ·set Lset:=(range p).filter (fun i=>a+i*d< w)
   set k0:=Lset.card
   have hk0_le:k0≤ p:=(card_filter_le _ _).trans (by rw[card_range])
   have hsplit_idx:(∀ i< k0,a+i*d< w)/\(∀ i,k0≤ i->i< p->w< a+i*d):=by
    have hdown:∀ i j,j∈Lset->i≤ j->i∈Lset:=by
     intro i j hj hij;obtain⟨hjR,hjwt⟩:=Za.mp hj;rw[mem_range] at hjR
     exact Za.mpr ⟨mem_range.mpr (by omega),lt_of_le_of_lt (Nat.add_le_add_left (Yc d hij) a) hjwt⟩
    have hLeq:Lset=range k0:=by
     ext i
     constructor
     ·intro hi
      rw[mem_range]
      have hsub:range (i+1)⊆Lset:=fun j hj =>
       hdown j i hi (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have hle:i+1≤ k0:=by simpa only [card_range] using Zm hsub
      omega
     ·intro hi
      rw[mem_range] at hi;by_contra hnot
      have hsub:Lset⊆range i:=by
       intro j hj;rw[mem_range]
       by_contra hge;exact hnot (hdown i j hj (by omega))
      have hle:k0≤ i:=by simpa only [card_range] using Zm hsub
      omega
    constructor
    ·intro i hi
     have:i∈Lset:=by rw[hLeq];exact mem_range.mpr hi
     exact (Za.mp this).2
    ·intro i hi1 hi2
     have hnot:i∉Lset:=by rw[hLeq,mem_range];omega
     have hge:w≤ a+i*d:=by
      by_contra hlt;exact hnot (Za.mpr ⟨mem_range.mpr hi2,by omega⟩)
     have hne:w≠a+i*d:=fun h=>hmod (by rw[h,Nat.add_mul_mod_self_right])
     omega
   rcases le_or_gt k0 (p-k0) with hRbig|hLbig
   ·refine W7 (b:=a+k0*d) (r:=p-k0) (dir:=true)
     hPS hPcard hPeq hm rfl hq2 hd_pos hwS hmod (by omega) (by omega) (by omega) ?_ ?_ ?_
    ·intro i hi
     simp only[↓reduceIte]
     refine (hPeq _).mpr ⟨k0+i,by omega,by ring⟩
    ·simp only[↓reduceIte]
     exact hsplit_idx.2 k0 le_rfl (by omega)
    ·intro i _
     simp only[↓reduceIte]
     have:a+k0*d+i*d=a+(k0+i)*d:=by ring
     rw[this,Nat.add_mul_mod_self_right]
   ·refine W7 (b:=a+(k0-1)*d) (r:=k0) (dir:=false)
     hPS hPcard hPeq hm rfl hq2 hd_pos hwS hmod (by omega) (by omega) (by omega) ?_ ?_ ?_
    ·intro i hi
     simp only[Bool.false_eq_true,↓reduceIte]
     refine (hPeq _).mpr ⟨k0-1-i,by omega,?_⟩
     have:(k0-1-i)*d+i*d=(k0-1)*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
    ·simp only[Bool.false_eq_true,↓reduceIte]
     exact⟨hsplit_idx.1 (k0-1) (by omega),by omega⟩
    ·intro i hi
     simp only[Bool.false_eq_true,↓reduceIte]
     have heq:a+(k0-1)*d-i*d=a+(k0-1-i)*d:=by
      have:(k0-1-i)*d+i*d=(k0-1)*d:=by rw[←Nat.add_mul];congr 1;omega
      omega
     rw[heq,Nat.add_mul_mod_self_right]
 have hdisj:Set.PairwiseDisjoint (Q:Set ℕ)
   (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):=by
  intro w₁ hw₁ w₂ hw₂ hne;simp only[Function.onFun];rw[Zk];intro t ht1 ht2;have h1:=(Za.mp ht1).2;have h2:=(Za.mp ht2).2;have hw2P:w₂∉P:=(Ye.mp (Zc.mp hw₂)).2;have hw2_er:w₂∈t.erase w₁:=Zw.mpr ⟨hne.symm,h2.1⟩;exact hw2P (h1.2 hw2_er)
 have hsub_bt:Q.biUnion (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P))⊆Qb S:=by intro t ht;obtain⟨w,-,htw⟩:=mem_biUnion.mp ht;exact (Za.mp htw).1
 calc q*m^2=∑ _w∈Q,m^2:=by rw[Finset.sum_const,hQcard,smul_eq_mul]
   _≤∑ w∈Q,100*((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=
       Finset.sum_le_sum hper_w
   _=100*∑ w∈Q,((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:=by
       rw[Finset.mul_sum]
   _=100*(Q.biUnion (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P))).card:=by
       rw[card_biUnion hdisj]
   _≤100*(Qb S).card:=Yd 100 (Zm hsub_bt)
lemma Qr (N A C:ℕ) (F:Zf (Zf ℕ))
  (hF:Zt N F)
  (hbad:∀ S∈F,A≤ C*(Qb S).card) :
  F.card*A≤ C*N.choose 3:=by
 have hdisj:Set.PairwiseDisjoint (F:Set (Zf ℕ)) Qb:=by
  intro S hS T hT hST;simp only[Function.onFun];rw[Zk];intro t htS htT
  exact We hF (Zc.mp hS) (Zc.mp hT) hST
   ((Qh S t).mp htS) ((Qh T t).mp htT).2.1
 have hsub:F.biUnion Qb⊆(Icc 1 N).powersetCard 3:=by intro t ht;obtain⟨S,hS,htS⟩:=mem_biUnion.mp ht;have hb:=(Qh S t).mp htS;exact Zz.mpr ⟨hb.2.1.trans (Zy.mp (hF.1 hS)),hb.1⟩
 calc F.card*A=∑ _S∈F,A:=by rw[Finset.sum_const,smul_eq_mul]
   _≤∑ S∈F,C*(Qb S).card:=Finset.sum_le_sum hbad
   _=C*∑ S∈F,(Qb S).card:=by rw[Finset.mul_sum]
   _=C*(F.biUnion Qb).card:=by rw[card_biUnion hdisj]
   _≤ C*((Icc 1 N).powersetCard 3).card:=Yd C (Zm hsub)
   _=C*N.choose 3:=by rw[card_powersetCard,Nat.card_Icc];simp
lemma Wq (N:ℕ):6*N.choose 3≤ N^3:=by
 have h:=Nat.descFactorial_eq_factorial_mul_choose N 3
 have hfac:Nat.factorial 3=6:=by decide
 rw[hfac] at h;rw[←h];simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero];have h1:N-1≤ N:=Nat.sub_le N 1;have h2:N-2≤ N:=Nat.sub_le N 2
 calc (N-2)*((N-1)*N)≤ N*(N*N):=Nat.mul_le_mul h2 (Yc N h1)
   _=N^3:=by ring
lemma W8 {S:Zf ℕ} (hne:S.Nonempty) (hnot:¬ IsAP S) :Qc S< S.card:=by
 obtain⟨P,hPS,hPAP,hPcard,-⟩:=Wo S hne;have hle:P.card≤ S.card:=Zm hPS
 rcases lt_or_eq_of_le hle with hlt|heq
 ·omega
 ·exfalso
  have hPe:P=S:=eq_of_subset_of_card_le hPS (le_of_eq heq.symm);exact hnot (hPe ▸ hPAP)
lemma Xs (N s:ℕ) (hs:5100≤ s) (Q:Zf (Zf ℕ))
  (hQ:Zt N Q)
  (hnonAP:∀ S∈Q,¬ IsAP S)
  (hsize:∀ S∈Q,s≤ S.card) :
  (Q.card:ℝ)≤70*(N:ℝ)^3/(s:ℝ)^2:=by
 set Q1:=Q.filter (fun S=>S.card≤100*(S.card-Qc S))
 set Q2:=Q.filter (fun S=>¬ (S.card≤100*(S.card-Qc S)))
 have hQpart:Q.card=Q1.card+Q2.card :=(card_filter_add_card_filter_not (s:=Q)
   (p:=fun S=>S.card≤100*(S.card-Qc S))).symm
 have hQ1_sub:Zt N Q1:=by
  refine⟨(Zl _ _).trans hQ.1,?_⟩
  intro S hS T hT hST
  exact hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
   (Zc.mpr (Zl _ _ (Zc.mp hT))) hST
 have hQ2_sub:Zt N Q2:=by
  refine⟨(Zl _ _).trans hQ.1,?_⟩
  intro S hS T hT hST
  exact hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
   (Zc.mpr (Zl _ _ (Zc.mp hT))) hST
 have hQ1_bd:Q1.card*(s*(s-1))≤200*N.choose 3:=by
  refine Qr N (s*(s-1)) 200 Q1 hQ1_sub fun S hS=>?_
  obtain⟨hSQ,hcond⟩:=Za.mp hS;have hm:s≤ S.card:=hsize S hSQ
  have hc1:=Vu S (by omega)
  calc s*(s-1)≤ S.card*(S.card-1):=Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)
    _≤(100*(S.card-Qc S))*(S.card-1):=Yc _ hcond
    _=100*((S.card-1)*(S.card-Qc S)):=by ring
    _≤100*(2*(Qb S).card):=Yd 100 hc1
    _=200*(Qb S).card:=by ring
 have hQ2_bd:Q2.card*s^2≤100*N.choose 3:=by
  refine Qr N (s^2) 100 Q2 hQ2_sub fun S hS=>?_
  obtain⟨hSQ,hcond⟩:=Za.mp hS;have hm:s≤ S.card:=hsize S hSQ
  have hlt:=W8 (card_pos.mp (by omega)) (hnonAP S hSQ)
  have hc2:=Xu S (by omega) (by omega) (by omega)
  calc s^2≤ S.card^2:=Nat.pow_le_pow_left hm 2
    _=1*S.card^2:=by ring
    _≤(S.card-Qc S)*S.card^2:=Yc _ (by omega)
    _≤100*(Qb S).card:=hc2
 have hch:=Wq N
 have hQ1N:6*(Q1.card*(s*(s-1)))≤200*N^3:=by
  calc 6*(Q1.card*(s*(s-1)))≤6*(200*N.choose 3):=Yd 6 hQ1_bd
    _=200*(6*N.choose 3):=by ring
    _≤200*N^3:=Yd 200 hch
 have hQ2N:6*(Q2.card*s^2)≤100*N^3:=by
  calc 6*(Q2.card*s^2)≤6*(100*N.choose 3):=Yd 6 hQ2_bd
    _=100*(6*N.choose 3):=by ring
    _≤100*N^3:=Yd 100 hch
 have hQ1R:6*(Q1.card:ℝ)*((s:ℝ)*((s:ℝ)-1))≤200*(N:ℝ)^3:=by
  have hcast:((6*(Q1.card*(s*(s-1))):ℕ):ℝ)≤((200*N^3:ℕ):ℝ):=by exact_mod_cast hQ1N
  push_cast [Nat.cast_sub (by omega:1≤ s)] at hcast
  linarith
 have hQ2R:6*((Q2.card:ℝ)*(s:ℝ)^2)≤100*(N:ℝ)^3:=by exact_mod_cast hQ2N
 have hsR:(5100:ℝ)≤(s:ℝ):=by exact_mod_cast hs
 have hQpartR:(Q.card:ℝ)=(Q1.card:ℝ)+(Q2.card:ℝ):=by exact_mod_cast hQpart
 have hQ1_sq:5*((Q1.card:ℝ)*(s:ℝ)^2)≤200*(N:ℝ)^3:=by
  have hs56:5*(s:ℝ)^2≤6*((s:ℝ)*((s:ℝ)-1)):=by nlinarith
  have hmul:5*((Q1.card:ℝ)*(s:ℝ)^2)≤6*(Q1.card:ℝ)*((s:ℝ)*((s:ℝ)-1)):=by nlinarith[Nat.cast_nonneg (α:=ℝ) Q1.card]
  linarith
 rw[le_div_iff₀ (by positivity:(0:ℝ)<(s:ℝ)^2)]
 nlinarith[Nat.cast_nonneg (α:=ℝ) N]
private lemma Vn {X:Zf ℕ} (hAP:IsAP X) :∃ l:ℕ∞,0< l/\(SetLike.coe X).IsAPOfLength l:=by
 obtain⟨a,d,k,hk,hdk,hX⟩:=hAP
 refine⟨(k:ℕ∞),by exact_mod_cast hk,a,d,?_,?_⟩
 ·rw[ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,Qo hk hdk hX]
 ·ext x
  simp only[Zc,Set.mem_ofPred_eq,smul_eq_mul];rw[hX x]
  constructor
  ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
  ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
end Szabo272

theorem OMA.solution : OMA.R_Erdos272_erdos_272_variants_szabo_R1.H1 := by
 refine ⟨70, by norm_num, 5100^3, fun N hN F hF hS => ?_⟩
 have hN1 : 1 ≤ N := le_trans (by norm_num) hN
 have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
 set s := Nat.ceil ((N:ℝ)^((2:ℝ)/3))
 have hs : 5100 ≤ s := by
  refine Nat.le_ceil _ |> le_trans ?_ |> Nat.cast_le.mp
  have h1 : ((5100:ℝ)^(3:ℕ)) ≤ (N:ℝ) := by exact_mod_cast hN
  have h2 : (5100:ℝ) = ((5100:ℝ)^(3:ℕ))^((1:ℝ)/3) := by
   rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (5100:ℝ) ≤ (N:ℝ)^((1:ℝ)/3) := by
   rw [h2]; exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h4 : (N:ℝ)^((1:ℝ)/3) ≤ (N:ℝ)^((2:ℝ)/3) :=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  linarith
 have hraw := Szabo272.Xs N s hs F hF
  (fun S hS' hap => (hS S hS').1 (by obtain ⟨l, hl, h⟩ := Szabo272.Vn hap; exact ⟨l, hl, h⟩))
  (fun S hS' => Nat.ceil_le.mpr (le_of_lt (hS S hS').2))
 have hs_lb : (N:ℝ)^((2:ℝ)/3) ≤ (s:ℝ) := Nat.le_ceil _
 have hs_sq : (N:ℝ)^((4:ℝ)/3) ≤ (s:ℝ)^2 := by
  have h1 := pow_le_pow_left₀ (by positivity) hs_lb 2
  have h2 : ((N:ℝ)^((2:ℝ)/3))^2 = (N:ℝ)^((4:ℝ)/3) := by
   rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  linarith
 have hdiv : 70*(N:ℝ)^3/(s:ℝ)^2 ≤ 70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3) :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq
 have hrpow : 70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3) = 70*(N:ℝ)^((5:ℝ)/3) := by
  have h3 : (N:ℝ)^(3:ℕ) = (N:ℝ)^(3:ℝ) := (Real.rpow_natCast _ _).symm
  rw [h3, mul_div_assoc, ← Real.rpow_sub hNpos]; norm_num
 have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
  have he3 : Real.exp 1 ≤ (N:ℝ) := by
   have := Real.exp_one_lt_d9
   have h3R : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (le_trans (by norm_num) hN : 3 ≤ N)
   linarith
  have := Real.log_le_log (Real.exp_pos 1) he3
  rwa [Real.log_exp] at this
 have hnn : (0:ℝ) ≤ (N:ℝ)^((5:ℝ)/3) := by positivity
 have hmul := le_mul_of_one_le_right hnn (one_le_pow₀ hlog1 : (1:ℝ) ≤ (Real.log (N:ℝ))^3)
 linarith
