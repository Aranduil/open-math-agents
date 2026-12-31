import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H1_R1
import Mathlib
/- 分配算法与证书改编自 Huang–Zhou 的 EconCSLib-7-9MMS，Apache-2.0。
   我们把水位的下界改成严格正数，并调整初始配对的损失证明。
   为满足单文件限制，内部引理和部分记号使用了缩写。 -/
open OMA.R_g_mms_universal_constant_R2_H2_R1

namespace MM
class z1154 where
 eps:ℝ
 pos:0 < eps
 small:eps < 1/27
abbrev z13 (N G:Type*):=N→ Finset G
structure IsAllocation {N G:Type*} [Fintype N] [DecidableEq G]
  (allGoods:Finset G) (A:z13 N G):Prop where
 disjoint:∀ i j:N,i≠j→ Disjoint (A i) (A j)
 complete:allGoods= Finset.univ.biUnion A
namespace IsAllocation
variable {N G:Type*} [Fintype N] [DecidableEq G]
variable {allGoods:Finset G} {A:z13 N G}
lemma mem_biUnion (h:IsAllocation allGoods A) (g:G) (hg:g∈allGoods) :
  ∃ i:N,g∈A i:=by
 rw [h.complete] at hg
 simp [Finset.mem_biUnion] at hg
 exact hg
end IsAllocation
structure z1157 (N G:Type*) where
 val:N→ Finset G→ ℝ
structure z9 (N G:Type*) where
 weight:N→ G→ ℝ
namespace z9
variable {N G:Type*}
noncomputable def toValuation (w:z9 N G):z1157 N G:=
 ⟨fun i S => ∑ g∈S,w.weight i g⟩
@[simp] lemma toValuation_empty (w:z9 N G) (i:N) :
  w.toValuation.val i ∅=0:=by
 simp [toValuation]
end z9
end MM
namespace MM
variable {ι:Type*} {m:ℕ}
def z14 (w:z9 ι (Fin m)):Prop:=
 ∀ (i:ι) (j k:Fin m),j≤ k→ w.weight i k≤ w.weight i j
noncomputable def z17 (U:Finset (Fin m)):List (Fin m):=
 U.sort (·≤·)
noncomputable def nthItem (U:Finset (Fin m)) (r:ℕ):Option (Fin m):=
 (z17 U)[r]?
@[simp] lemma z463 (U:Finset (Fin m)) :
  (z17 U).length= U.card:=
 Finset.length_sort _
lemma z1023 {U:Finset (Fin m)} {r:ℕ} {g:Fin m}
  (h:nthItem U r= some g):g∈U:=by
 have hg:g∈z17 U:=List.mem_iff_getElem?.mpr ⟨r,h⟩
 rwa [z17,Finset.mem_sort] at hg
lemma z145 (U:Finset (Fin m)):(z17 U).Nodup:=
 Finset.sort_nodup _ _
lemma z1492 {U:Finset (Fin m)} {r:ℕ} {g:Fin m} :
  nthItem U r= some g↔ ∃ h:r < U.card,
   (z17 U)[r]'(z463 U ▸ h)= g:=by
 simp [nthItem,List.getElem?_eq_some_iff,z463]
namespace z613
lemma z1493 {U:Finset (Fin m)} {r:ℕ} (hr:r < U.card) :
  ∃ g:Fin m,nthItem U r= some g:=by
 let g:Fin m:=(z17 U)[r]'(by
  simpa [z463] using hr)
 exact ⟨g,by simp [nthItem,g]⟩
lemma z1024
  {w:z9 ι (Fin m)} (hw_ord:z14 w)
  {U:Finset (Fin m)} {r s:ℕ} {g h:Fin m} (i:ι)
  (hrs:r≤ s)
  (hg:nthItem U r= some g) (hh:nthItem U s= some h) :
  w.weight i h≤ w.weight i g:=by
 simp only [nthItem,List.getElem?_eq_some_iff] at hg hh
 obtain ⟨hr_lt,hg_eq⟩:=hg
 obtain ⟨hs_lt,hh_eq⟩:=hh
 have hsorted:(z17 U).SortedLE:=by
  simpa [z17] using (Finset.sortedLT_sort U).sortedLE
 have hgh:g≤ h:=by
  have hget:=hsorted.getElem_le_getElem_of_le
   (i:=r) (j:=s) (hi:=hr_lt) (hj:=hs_lt) hrs
  simpa [hg_eq,hh_eq] using hget
 exact hw_ord i g h hgh
lemma z1089 (U T:Finset (Fin m)) :
  z17 (U \ T)=(z17 U).filter (fun g => decide (g∉T)):=by
 apply List.Subset.antisymm_of_sortedLT
 ·intro g hg
  rw [List.mem_filter]
  constructor
  ·have hgUT:g∈U \ T:=by
    simpa [z17,Finset.mem_sort] using hg
   have hU:g∈U:=(Finset.mem_sdiff.mp hgUT).1
   simpa [z17,Finset.mem_sort] using hU
  ·have hgUT:g∈U \ T:=by
    simpa [z17,Finset.mem_sort] using hg
   have hnot:g∉T:=(Finset.mem_sdiff.mp hgUT).2
   simp [hnot]
 ·intro g hg
  rw [List.mem_filter] at hg
  rcases hg with ⟨hgUList,hgnotBool⟩
  have hU:g∈U:=by
   simpa [z17,Finset.mem_sort] using hgUList
  have hnot:g∉T:=by
   by_contra hT
   simp [hT] at hgnotBool
  have hgUT:g∈U \ T:=Finset.mem_sdiff.mpr ⟨hU,hnot⟩
  simpa [z17,Finset.mem_sort] using hgUT
 ·exact Finset.sortedLT_sort (U \ T)
 ·have hsub :
    List.Sublist ((z17 U).filter (fun g => decide (g∉T))) (z17 U):=
   List.filter_sublist
  exact (List.Pairwise.sublist hsub (Finset.sortedLT_sort U).pairwise).sortedLT
end z613
end MM
section
universe u v
namespace MM
inductive z31 where
 | r0 | r1 | r2 | r3
 deriving DecidableEq
def z12 (k:Nat):z31→ List Nat
 | .r0 => [0]
 | .r1 => [k - 1,k]
 | .r2 => [2*k - 2,2*k - 1,2*k]
 | .r3 => [3*k - 3,3*k - 2,3*k - 1,3*k]
def z23 (h:Nat):List Nat:=[0,h]
def z99 (k h:Nat):List Nat:=[0,h,max (h+1) (2*k)]
def z109 (k:Nat):List Nat:=[0,k,2*k]
def bagRanks (k t:Nat):List Nat:=
 z109 k++(List.range t).map (fun s => 3*k+s)
theorem z347 {k:Nat} (hk:0 < k) (rule:z31) :
  (z12 k rule).Nodup:=by
 cases rule <;> simp [z12,List.nodup_cons]
 all_goals omega
def z22 {G:Type u} (U:List G) (ranks:List Nat):List G:=
 ranks.filterMap (fun r => U[r]?)
theorem z249 {G:Type u} (U:List G) (ranks:List Nat) (g:G) :
  g∈z22 U ranks↔ ∃ r∈ranks,U[r]?= some g:=by
 simp [z22,List.mem_filterMap]
theorem z373 {G:Type u} (U:List G) (ranks:List Nat)
  {g:G} (hg:g∈z22 U ranks):g∈U:=by
 obtain ⟨r,_,hr⟩:=(z249 U ranks g).mp hg
 exact List.mem_iff_getElem?.mpr ⟨r,hr⟩
theorem z520 {G:Type u} {U:List G} {ranks:List Nat}
  (hU:U.Nodup) (hranks:ranks.Nodup):(z22 U ranks).Nodup:=by
 apply List.Pairwise.filterMap (fun r => U[r]?) _ hranks
 intro r s hrs a ha b hb hab
 subst b
 have hrlt:r < U.length:=(List.getElem?_eq_some_iff.mp ha).1
 exact hrs ((List.getElem?_inj hrlt hU).mp (ha.trans hb.symm))
def z261 (Ulength k:Nat):Nat:=Ulength - 3*k
section
variable {Agent:Type u} {G:Type v}
def z41 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (ranks:List Nat):Prop:=
 ∃ a∈active,eligible a (z22 U ranks)
def z608 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (h:Nat):Prop:=
 active.length≤ h∧z41 active U eligible (z23 h)∧
  ∀ j,h < j→ ¬ z41 active U eligible (z23 j)
def z288 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (h:Nat):Prop:=
 active.length≤ h∧z41 active U eligible (z99 active.length h)∧
  ∀ j,h < j→ ¬ z41 active U eligible (z99 active.length j)
def z535 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (t:Nat):Prop:=
 t≤ z261 U.length active.length∧
  z41 active U eligible (bagRanks active.length t)∧
  ∀ s,s < t→ ¬ z41 active U eligible (bagRanks active.length s)
inductive z479 (Agent:Type u) where
 | allocate (recipient:Agent) (ranks:List Nat)
 | failure
inductive z168 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop):z479 Agent→ Prop where
 | pairReduction (rule:z31) (a:Agent)
   (pair:z41 active U eligible (z23 active.length))
   (allowed:rule=.r0∨rule=.r1∨rule=.r2)
   (noEarlier0:rule≠.r0→
    ¬ z41 active U eligible (z12 active.length .r0))
   (noEarlier1:rule=.r2→
    ¬ z41 active U eligible (z12 active.length .r1))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length rule))) :
   z168 active U eligible (.allocate a (z12 active.length rule))
 | pairOrdinary (h:Nat) (a:Agent)
   (pair:z41 active U eligible (z23 active.length))
   (noReduction:∀ rule,rule=.r0∨rule=.r1∨rule=.r2→
    ¬ z41 active U eligible (z12 active.length rule))
   (largest:z608 active U eligible h)
   (mem:a∈active) (accepts:eligible a (z22 U (z23 h))) :
   z168 active U eligible (.allocate a (z23 h))
 | tripleReduction (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (triple:z41 active U eligible (z109 active.length))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length .r2))) :
   z168 active U eligible (.allocate a (z12 active.length .r2))
 | tripleOrdinary (h:Nat) (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (triple:z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r2))
   (largest:z288 active U eligible h)
   (mem:a∈active)
   (accepts:eligible a (z22 U (z99 active.length h))) :
   z168 active U eligible (.allocate a (z99 active.length h))
 | bagReduction (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length .r3))) :
   z168 active U eligible (.allocate a (z12 active.length .r3))
 | bagOrdinary (t:Nat) (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r3))
   (first:z535 active U eligible t)
   (mem:a∈active)
   (accepts:eligible a (z22 U (bagRanks active.length t))) :
   z168 active U eligible (.allocate a (bagRanks active.length t))
 | bagFailure
   (nonempty:active≠[])
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r3))
   (none:∀ t,t≤ z261 U.length active.length→
    ¬ z41 active U eligible (bagRanks active.length t)) :
   z168 active U eligible .failure
def z612 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (outcome:z479 Agent):Prop:=
 active.Nodup∧U.Nodup∧z168 active U eligible outcome
theorem z168.z867
  {active:List Agent} {U:List G} {eligible:Agent→ List G→ Prop}
  {a:Agent} {ranks:List Nat}
  (h:z168 active U eligible (.allocate a ranks)) :
  a∈active∧eligible a (z22 U ranks):=by
 cases h <;> exact ⟨‹a∈active›,‹eligible a (z22 U _)›⟩
end
end MM
end
section
namespace MM
variable {ι:Type*} {m:ℕ}
noncomputable def z27 (U:Finset (Fin m)) (ranks:List ℕ) :
  Finset (Fin m):=
 (z22 (z17 U) ranks).toFinset
theorem z411 (U:Finset (Fin m)) (ranks:List ℕ) (g:Fin m) :
  g∈z27 U ranks↔ ∃ r∈ranks,nthItem U r= some g:=by
 simp [z27,z249,nthItem]
theorem z459 (U:Finset (Fin m)) (ranks:List ℕ) :
  z27 U ranks⊆U:=by
 intro g hg
 obtain ⟨r,_,hr⟩:=(z411 U ranks g).mp hg
 exact z1023 hr
noncomputable def z36 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (a:ι) (goods:List (Fin m)):Prop:=
 (7 / 9:ℝ)*α a≤ w.toValuation.val a goods.toFinset
noncomputable def z93 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (outcome:z479 ι):Prop:=
 z612 A.toList (z17 U) (z36 w α) outcome
theorem z174 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (outcome:z479 ι) :
  z93 w α A U outcome↔
   z168 A.toList (z17 U) (z36 w α) outcome:=by
 simp [z93,z612,A.nodup_toList,z145]
theorem z93.z232 [DecidableEq ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ}
  (h:z93 w α A U (.allocate a ranks)) :
  a∈A∧z27 U ranks⊆U∧
   (7 / 9:ℝ)*α a≤ w.toValuation.val a (z27 U ranks):=by
 have hp:=((z174 w α A U _).mp h).z867
 exact ⟨by simpa using! hp.1,z459 U ranks,hp.2⟩
structure z19 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (bundles:z13 ι (Fin m))
  (nextA:Finset ι) (nextU:Finset (Fin m)) (nextBundles:z13 ι (Fin m)) where
 chosen:ι
 ranks:List ℕ
 selection:z93 w α A U (.allocate chosen ranks)
 next_active:nextA= A.erase chosen
 next_goods:nextU= U \ z27 U ranks
 next_bundles:nextBundles= Function.update bundles chosen (z27 U ranks)
noncomputable def z1565 [DecidableEq ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (bundles:z13 ι (Fin m))
  {a:ι} {ranks:List ℕ} (h:z93 w α A U (.allocate a ranks)) :
  z19 w α A U bundles (A.erase a) (U \ z27 U ranks)
   (Function.update bundles a (z27 U ranks)) where
 chosen:=a
 ranks:=ranks
 selection:=h
 next_active:=rfl
 next_goods:=rfl
 next_bundles:=rfl
namespace z19
variable [DecidableEq ι] {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A nextA:Finset ι} {U nextU:Finset (Fin m)}
 {bundles nextBundles:z13 ι (Fin m)}
theorem z46
  (step:z19 w α A U bundles nextA nextU nextBundles) :
  nextA.card+1= A.card:=by
 rw [step.next_active]
 exact Finset.card_erase_add_one step.selection.z232.1
end z19
end MM
namespace MM
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z19.z67
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  {i:ι} (hi:i∈A) (hne:step.chosen≠i):2≤ A.card:=by
 have hs:({step.chosen,i}:Finset ι)⊆A:=by
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  ·exact step.selection.z232.1
  ·exact hi
 have hc:=Finset.card_le_card hs
 simpa [hne] using! hc
end MM
namespace MM
noncomputable def z29 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (rank:ℕ):ℝ:=((ids[rank]?).map value).getD 0
theorem z501 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (rank:ℕ):z29 ids value rank=((ids.map value)[rank]?).getD 0:=by
 simp [z29,List.getElem?_map]
theorem identityValueAt_of_getElem?_eq_some {Id:Type*} {ids:List Id}
  {value:Id→ ℝ} {rank:ℕ} {id:Id} (h:ids[rank]?= some id) :
  z29 ids value rank= value id:=by
 simp [z29,h]
theorem z502 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  {rank:ℕ} (h:ids.length≤ rank):z29 ids value rank=0:=by
 simp [z29,List.getElem?_eq_none h]
theorem z563 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (h:∀ id∈ids,0≤ value id) (rank:ℕ):0≤ z29 ids value rank:=by
 cases he:ids[rank]? with
 | none => simp [z29,he]
 | some id =>
  rw [identityValueAt_of_getElem?_eq_some he]
  exact h id (List.mem_iff_getElem?.mpr ⟨rank,he⟩)
end MM
end
section
universe u
namespace MM
private theorem z1438 {xs ys:List Nat}
  (hx:xs.Nodup) (hy:ys.Nodup) (f:Nat→ Nat)
  (hmap:∀ a∈xs,f a∈ys)
  (hinj:∀ a∈xs,∀ b∈xs,f a= f b→ a= b) :
  xs.length≤ ys.length:=by
 induction xs generalizing ys with
 | nil => simp
 | cons a xs ih =>
  obtain ⟨ha,hxs⟩:=List.nodup_cons.mp hx
  have hfa:f a∈ys:=hmap a (by simp)
  have htail:xs.length≤(ys.erase (f a)).length:=by
   apply ih hxs (hy.erase (f a))
   ·intro b hb
    apply hy.mem_erase_iff.mpr
    constructor
    ·intro heq
     have hba:=hinj b (by simp [hb]) a (by simp) heq
     exact ha (hba ▸ hb)
    ·exact hmap b (by simp [hb])
   ·intro b hb c hc heq
    exact hinj b (by simp [hb]) c (by simp [hc]) heq
  have hlen:=List.length_erase (a:=f a) (l:=ys)
  rw [if_pos hfa] at hlen
  have hpos:0 < ys.length:=List.length_pos_of_mem hfa
  simp only [List.length_cons]
  omega
def z133 (deleted:Nat→ Bool) (n:Nat):Nat:=
 (List.range n).countP (fun r => ¬deleted r)
theorem z1283 (realDel witnessDel:Nat→ Bool)
  (f:Nat→ Nat)
  (hmap:∀ r,realDel r= true→ witnessDel (f r)= true)
  (hinj:∀ r,realDel r= true→ ∀ s,realDel s= true→ f r= f s→ r= s)
  (hrank:∀ r,realDel r= true→ f r≤ r) (n:Nat) :
  (List.range n).countP realDel≤(List.range n).countP witnessDel:=by
 rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
 apply z1438 ((List.nodup_range (n:=n)).filter realDel)
  ((List.nodup_range (n:=n)).filter witnessDel) f
 ·intro r hr
  obtain ⟨hrn,hdel⟩:=List.mem_filter.mp hr
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_of_le_of_lt (hrank r hdel)
   (List.mem_range.mp hrn)),hmap r hdel⟩
 ·intro r hr s hs heq
  exact hinj r (List.mem_filter.mp hr).2 s (List.mem_filter.mp hs).2 heq
theorem z992 (realDel witnessDel:Nat→ Bool)
  (f:Nat→ Nat)
  (hmap:∀ r,realDel r= true→ witnessDel (f r)= true)
  (hinj:∀ r,realDel r= true→ ∀ s,realDel s= true→ f r= f s→ r= s)
  (hrank:∀ r,realDel r= true→ f r≤ r) (n:Nat) :
  z133 witnessDel n≤ z133 realDel n:=by
 have hp:=z1283 realDel witnessDel f hmap hinj hrank n
 have hreal:=List.length_eq_countP_add_countP realDel (l:=List.range n)
 have hwit:=List.length_eq_countP_add_countP witnessDel (l:=List.range n)
 simp only [List.length_range] at hreal hwit
 unfold z133
 omega
theorem z993 (deleted:Nat→ Bool) {a b:Nat} (h:a≤ b) :
  z133 deleted a≤ z133 deleted b:=by
 have hb:b= a+(b - a):=(Nat.add_sub_of_le h).symm
 unfold z133
 rw [hb,List.range_add,List.countP_append]
 omega
theorem z994 (deleted:Nat→ Bool) {s:Nat} (hs:deleted s= false) :
  z133 deleted (s+1)= z133 deleted s+1:=by
 simp [z133,List.range_succ,hs]
theorem z1124 (realDel witnessDel:Nat→ Bool)
  (hprefix:∀ n,z133 witnessDel n≤ z133 realDel n)
  {a b:Nat} (hb:witnessDel b= false)
  (hsame:z133 realDel a= z133 witnessDel b):a≤ b:=by
 apply Nat.le_of_not_lt
 intro h
 have hba:b+1≤ a:=by omega
 have hm:=z993 realDel hba
 have hs:=z994 witnessDel hb
 have hp:=hprefix (b+1)
 omega
end MM
end
section
namespace MM
variable {G H:Type*}
def z198 (xs:List G) (deleted:G→ Bool) (r:ℕ):Bool:=
 (xs[r]?).any deleted
def z77 (xs:List G) (deleted:G→ Bool):List G:=
 xs.filter (fun x => !deleted x)
theorem z1318 (xs:List G) (deleted:G→ Bool)
  (h:xs.Nodup):(z77 xs deleted).Nodup:=h.filter _
theorem z787 (xs:List G) (deleted:G→ Bool) (x:G) :
  x∈z77 xs deleted↔ x∈xs∧deleted x= false:=by
 simp [z77]
theorem z1435 (deleted:ℕ→ Bool) (n:ℕ) :
  z133 deleted (n+1)=
   z133 (fun r => deleted (r+1)) n+(if deleted 0 then 0 else 1):=by
 cases h:deleted 0 <;>
  simp [z133,List.range_succ_eq_map,List.countP_map,
   Function.comp_def,h]
theorem z991 (x:G) (xs:List G) (deleted:G→ Bool) (n:ℕ) :
  z133 (z198 (x ::xs) deleted) (n+1)=
   z133 (z198 xs deleted) n+(if deleted x then 0 else 1):=by
 rw [z1435]
 simp [z198]
 rfl
theorem z1434 (xs:List G) (deleted:G→ Bool) :
  z133 (z198 xs deleted) xs.length=
   (z77 xs deleted).length:=by
 induction xs with
 | nil => simp [z133,z77]
 | cons x xs ih =>
  rw [List.length_cons,z991,ih]
  cases h:deleted x <;> simp [z77,h]
theorem z743 [DecidableEq G]
  (xs:List G) (deleted:G→ Bool) (x:G) (hx:x∈xs)
  (hkeep:deleted x= false) :
  (z77 xs deleted).idxOf x=
   z133 (z198 xs deleted) (xs.idxOf x):=by
 induction xs with
 | nil => simp at hx
 | cons a xs ih =>
  by_cases hax:x= a
  ·subst x
   simp [z77,hkeep,z133]
  ·have hx':x∈xs:=by simpa [hax] using! hx
   have hi:=ih hx'
   rw [List.idxOf_cons_ne _ (Ne.symm hax),z991]
   cases h:deleted a <;>
    simp [z77,h,List.idxOf_cons_ne _ (Ne.symm hax),Nat.add_comm] <;>
    first | exact hi | exact (Nat.add_comm _ _).trans (congrArg (·+1) hi)
theorem idxOf_eq_of_getElem? [BEq G] [LawfulBEq G] {xs:List G} (hx:xs.Nodup)
  {r:ℕ} {x:G} (h:xs[r]?= some x):xs.idxOf x= r:=by
 obtain ⟨hr,he⟩:=List.getElem?_eq_some_iff.mp h
 subst x
 exact hx.idxOf_getElem r hr
theorem z551 [DecidableEq G]
  {xs:List G} (hxs:xs.Nodup) (deleted:G→ Bool)
  {j:ℕ} {x:G} (hlookup:(z77 xs deleted)[j]?= some x) :
  xs[xs.idxOf x]?= some x∧
   z198 xs deleted (xs.idxOf x)= false∧
   z133 (z198 xs deleted) (xs.idxOf x)= j:=by
 have hx:=(z787 xs deleted x).mp (List.mem_of_getElem? hlookup)
 have hold:=List.getElem?_idxOf hx.1
 refine ⟨hold,by simp [z198,hold,hx.2],?_⟩
 rw [← z743 xs deleted x hx.1 hx.2]
 exact idxOf_eq_of_getElem? (hxs.filter _) hlookup
structure z83 [DecidableEq G] [DecidableEq H]
  (real:List G) (witness:List H) (realDeleted:G→ Bool)
  (witnessDeleted:H→ Bool) where
 matchIdentity:G→ H
 maps:∀ g∈real,realDeleted g= true→
  matchIdentity g∈witness∧witnessDeleted (matchIdentity g)= true
 injective:∀ g∈real,realDeleted g= true→
  ∀ h∈real,realDeleted h= true→ matchIdentity g= matchIdentity h→ g= h
 rank_le:∀ g∈real,realDeleted g= true→
  witness.idxOf (matchIdentity g)≤ real.idxOf g
theorem z965 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted) (n:ℕ) :
  z133 (z198 witness witnessDeleted) n≤
   z133 (z198 real realDeleted) n:=by
 let f:ℕ→ ℕ:=fun r => ((real[r]?).map (fun g => witness.idxOf (cert.matchIdentity g))).getD 0
 apply z992 _ _ f
 ·intro r hr
  cases he:real[r]? with
  | none => simp [z198,he] at hr
  | some g =>
   have hg:g∈real:=List.mem_of_getElem? he
   have hd:realDeleted g= true:=by simpa [z198,he] using! hr
   have hm:=cert.maps g hg hd
   simp [f,he,z198,List.getElem?_idxOf hm.1,hm.2]
 ·intro r hr s hs heq
  cases er:real[r]? with
  | none => simp [z198,er] at hr
  | some g =>
   cases es:real[s]? with
   | none => simp [z198,es] at hs
   | some h =>
    have hg:g∈real:=List.mem_of_getElem? er
    have hh:h∈real:=List.mem_of_getElem? es
    have hdg:realDeleted g= true:=by simpa [z198,er] using! hr
    have hdh:realDeleted h= true:=by simpa [z198,es] using! hs
    have hidx:witness.idxOf (cert.matchIdentity g)= witness.idxOf (cert.matchIdentity h):=
     by simpa [f,er,es] using! heq
    have hfg:=List.getElem?_idxOf (cert.maps g hg hdg).1
    have hfh:=List.getElem?_idxOf (cert.maps h hh hdh).1
    rw [hidx,hfh] at hfg
    have hgh:=cert.injective g hg hdg h hh hdh (Option.some.inj hfg.symm)
    have hir:=idxOf_eq_of_getElem? hreal er
    have his:=idxOf_eq_of_getElem? hreal es
    subst h
    exact hir.symm.trans his
 ·intro r hr
  cases he:real[r]? with
  | none => simp [z198,he] at hr
  | some g =>
   have hg:g∈real:=List.mem_of_getElem? he
   have hd:realDeleted g= true:=by simpa [z198,he] using! hr
   have hi:=cert.rank_le g hg hd
   simpa [f,he,idxOf_eq_of_getElem? hreal he] using! hi
theorem z1320 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted)
  {j:ℕ} {g:G} {w:H}
  (hg:(z77 real realDeleted)[j]?= some g)
  (hw:(z77 witness witnessDeleted)[j]?= some w) :
  real.idxOf g≤ witness.idxOf w:=by
 have hr:=z551 hreal realDeleted hg
 have hs:=z551 hwit witnessDeleted hw
 exact z1124 _ _ (z965 hreal cert)
  hs.2.1 (hr.2.2.trans hs.2.2.symm)
theorem z1319 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted)
  {j:ℕ} {w:H} (hg:(z77 real realDeleted)[j]?= none)
  (hw:(z77 witness witnessDeleted)[j]?= some w) :
  real.length≤ witness.idxOf w:=by
 have hs:=z551 hwit witnessDeleted hw
 have hj:=List.getElem?_eq_none_iff.mp hg
 by_contra h
 have hlt:witness.idxOf w+1≤ real.length:=by omega
 have hp:=z965 hreal cert (witness.idxOf w+1)
 have hm:=z993 (z198 real realDeleted) hlt
 rw [z994 _ hs.2.1,hs.2.2] at hp
 rw [z1434] at hm
 omega
theorem z972 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  (realValue:G→ ℝ) (witnessValue:H→ ℝ)
  (hnonneg:∀ g∈real,0≤ realValue g)
  (horder:Antitone (z29 real realValue))
  (hvalid:∀ n,z29 witness witnessValue n≤ z29 real realValue n)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted) (n:ℕ) :
  z29 (z77 witness witnessDeleted) witnessValue n≤
   z29 (z77 real realDeleted) realValue n:=by
 cases hw:(z77 witness witnessDeleted)[n]? with
 | none =>
  simp only [z29,hw,Option.map_none,Option.getD_none]
  exact z563 _ realValue
   (fun g hg => hnonneg g ((z787 real realDeleted g).mp hg).1) n
 | some w =>
  have hs:=z551 hwit witnessDeleted hw
  have hv:=hvalid (witness.idxOf w)
  rw [identityValueAt_of_getElem?_eq_some hs.1] at hv
  rw [identityValueAt_of_getElem?_eq_some hw]
  cases hg:(z77 real realDeleted)[n]? with
  | none =>
   have hl:=z1319 hreal hwit cert hg hw
   rw [z502 real realValue hl] at hv
   simpa [z29,hg] using! hv
  | some g =>
   have hr:=z551 hreal realDeleted hg
   have hle:=z1320 hreal hwit cert hg hw
   have hm:=horder hle
   rw [identityValueAt_of_getElem?_eq_some hr.1] at hm
   rw [identityValueAt_of_getElem?_eq_some hg]
   exact hv.trans hm
def z144 (xs:List G) (count:ℕ):List (G ⊕ ℕ):=
 xs.map Sum.inl++(List.range count).map Sum.inr
noncomputable def z166 (value:G→ ℝ):G ⊕ ℕ→ ℝ:=
 Sum.elim value (fun _ => 0)
theorem z796 (xs:List G) (count:ℕ) (hxs:xs.Nodup) :
  (z144 xs count).Nodup:=by
 apply List.nodup_append.mpr
 refine ⟨hxs.map Sum.inl_injective,(List.nodup_range).map Sum.inr_injective,?_⟩
 intro a ha b hb
 obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
 obtain ⟨q,_,rfl⟩:=List.mem_map.mp hb
 simp
theorem z969 (xs zs:List G) (value:G→ ℝ)
  (hz:∀ z∈zs,value z=0) (n:ℕ) :
  z29 (xs++zs) value n= z29 xs value n:=by
 by_cases hn:n < xs.length
 ·simp [z29,List.getElem?_append_left hn]
 ·have hle:xs.length≤ n:=by omega
  rw [z502 xs value hle]
  unfold z29
  rw [List.getElem?_append_right hle]
  cases he:zs[n - xs.length]? with
  | none => simp
  | some z => simp [hz z (List.mem_of_getElem? he)]
theorem z970 (xs:List G) (value:G→ ℝ) (n:ℕ) :
  z29 (xs.map Sum.inl) (z166 value) n=
   z29 xs value n:=by
 simp [z29,z166,List.getElem?_map,Option.map_map,
  Function.comp_def]
theorem z1028 (xs:List G) (value:G→ ℝ) (count n:ℕ) :
  z29 (z144 xs count) (z166 value) n=
   z29 xs value n:=by
 rw [z144,z969]
 ·exact z970 xs value n
 ·intro z hz
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hz
  rfl
end MM
namespace MM
theorem z1350 (xs:List ℝ)
  (hxs:∀ x∈xs,0≤ x) (r:ℕ) :
  0≤(xs[r]?).getD 0:=by
 cases hget:xs[r]? with
 | none => simp
 | some x => simpa [hget] using! hxs x (List.mem_of_getElem? hget)
theorem z1006 (xs:List ℝ)
  (hxs:xs.Pairwise (·≥·)) {c:ℝ} (hc:0≤ c) (r:ℕ) :
  r < xs.countP (fun x => decide (c < x))↔ c < (xs[r]?).getD 0:=by
 induction xs generalizing r with
 | nil => simp [not_lt.mpr hc]
 | cons x xs ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hxs
  by_cases hx:c < x
  ·cases r with
   | zero => simp [hx]
   | succ r => simpa [List.countP_cons,hx] using! ih htail r
  ·have hzero:xs.countP (fun y => decide (c < y))=0:=by
    apply List.countP_eq_zero.mpr
    intro y hy
    have hyc:y≤ c:=(hhead y hy).trans (le_of_not_gt hx)
    simpa using! not_lt.mpr hyc
   cases r with
   | zero => simp [hx,hzero]
   | succ r => simpa [List.countP_cons,hx,hzero] using! ih htail r
theorem z946 {xs ys:List ℝ}
  (hxs:xs.Pairwise (·≥·)) (hys:ys.Pairwise (·≥·))
  (hxs_nonneg:∀ x∈xs,0≤ x)
  (hcount:∀ c:ℝ,0≤ c→
   ys.countP (fun y => decide (c < y))≤
    xs.countP (fun x => decide (c < x)))
  (r:ℕ):(ys[r]?).getD 0≤(xs[r]?).getD 0:=by
 by_contra h
 have hlt:(xs[r]?).getD 0 < (ys[r]?).getD 0:=lt_of_not_ge h
 have hc:0≤(xs[r]?).getD 0:=z1350 xs hxs_nonneg r
 have hy:=(z1006 ys hys hc r).mpr hlt
 have hx:=lt_of_lt_of_le hy (hcount _ hc)
 exact (lt_irrefl _) ((z1006 xs hxs hc r).mp hx)
end MM
namespace MM
variable {Id:Type*} [LinearOrder Id]
def z86 (value:Id→ ℝ) (a b:Id):Prop:=
 value b < value a∨(value a= value b∧a≤ b)
private noncomputable instance z1816 (value:Id→ ℝ) :
  DecidableRel (z86 value):=fun _ _ => by
 unfold z86
 infer_instance
theorem z244 {value:Id→ ℝ} {a b:Id}
  (h:z86 value a b):value b≤ value a:=by
 rcases h with h | ⟨h,_⟩
 ·exact h.le
 ·exact h.symm.le
theorem z447 (value:Id→ ℝ) (a b:Id)
  (h:value a= value b):z86 value a b↔ a≤ b:=by
 simp [z86,h]
private instance z1817 (value:Id→ ℝ) :
  Std.Total (z86 value) where
 total a b:=by
  rcases lt_trichotomy (value a) (value b) with h | h | h
  ·exact Or.inr (Or.inl h)
  ·rcases le_total a b with hab | hba
   ·exact Or.inl (Or.inr ⟨h,hab⟩)
   ·exact Or.inr (Or.inr ⟨h.symm,hba⟩)
  ·exact Or.inl (Or.inl h)
private instance z1818 (value:Id→ ℝ) :
  IsTrans Id (z86 value) where
 trans a b c hab hbc:=by
  rcases hab with hab | ⟨hab,hkey⟩
  ·exact Or.inl (lt_of_le_of_lt (z244 hbc) hab)
  ·rcases hbc with hbc | ⟨hbc,hkey'⟩
   ·exact Or.inl (by simpa only [hab] using! hbc)
   ·exact Or.inr ⟨hab.trans hbc,le_trans hkey hkey'⟩
private instance z1815 (value:Id→ ℝ) :
  Std.Antisymm (z86 value) where
 antisymm a b hab hba:=by
  have hv:value a= value b:=
   le_antisymm (z244 hba) (z244 hab)
  exact le_antisymm ((z447 value a b hv).mp hab)
   ((z447 value b a hv.symm).mp hba)
noncomputable def z4 (value:Id→ ℝ) (ids:List Id):List Id:=
 ids.insertionSort (z86 value)
noncomputable def z10 (ids:List Id) (value:Id→ ℝ) (rank:ℕ):ℝ:=
 z29 (z4 value ids) value rank
theorem z213 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).Perm ids:=List.perm_insertionSort _ _
theorem z155 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).Pairwise (z86 value):=
 List.pairwise_insertionSort _ _
theorem z38 (value:Id→ ℝ) {ids:List Id} (h:ids.Nodup) :
  (z4 value ids).Nodup:=(z213 value ids).nodup_iff.mpr h
@[simp] theorem z85 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).length= ids.length:=(z213 value ids).length_eq
@[simp] theorem z47 (value:Id→ ℝ) (ids:List Id) (id:Id) :
  id∈z4 value ids↔ id∈ids:=(z213 value ids).mem_iff
theorem z337 (value:Id→ ℝ) (ids:List Id) :
  ((z4 value ids).map value).Pairwise (·≥·):=by
 exact (z155 value ids).map value
  (fun _ _ h => z244 h)
theorem z562 (value:Id→ ℝ) {ids other:List Id}
  (hp:ids.Perm other):z4 value ids= z4 value other:=by
 apply List.Perm.eq_of_pairwise' (z155 value ids)
  (z155 value other)
 exact (z213 value ids).trans (hp.trans (z213 value other).symm)
theorem z967 (value:Id→ ℝ) {ids:List Id}
  (h:ids.Pairwise (z86 value)):z4 value ids= ids:=
 h.insertionSort_eq
theorem z760 (value:Id→ ℝ) (ids:List Id) (keep:Id→ Bool) :
  z4 value (ids.filter keep)=(z4 value ids).filter keep:=by
 apply List.Perm.eq_of_pairwise' (z155 value _)
  ((z155 value ids).filter keep)
 exact (z213 value _).trans ((z213 value ids).filter keep).symm
@[simp] theorem z1635 (ids:List Id) (value:Id→ ℝ)
  {rank:ℕ} (h:ids.length≤ rank):z10 ids value rank=0:=by
 apply z502
 simpa only [z85] using! h
theorem z270 (ids:List Id) (oldValue newValue:Id→ ℝ)
  (hold:∀ id∈ids,0≤ oldValue id)
  (hdecrease:∀ id∈ids,newValue id≤ oldValue id) (rank:ℕ) :
  z10 ids newValue rank≤ z10 ids oldValue rank:=by
 simp only [z10,z501]
 apply z946 (z337 oldValue ids)
  (z337 newValue ids)
 ·intro x hx
  obtain ⟨id,hid,rfl⟩:=List.mem_map.mp hx
  exact hold id ((z47 oldValue ids id).mp hid)
 ·intro cutoff hcutoff
  rw [List.Perm.countP_eq _ ((z213 newValue ids).map newValue),
   List.Perm.countP_eq _ ((z213 oldValue ids).map oldValue)]
  simp only [List.countP_map]
  apply List.countP_mono_left
  intro id hid hnew
  have hlt:cutoff < newValue id:=by simpa using! hnew
  simpa using! lt_of_lt_of_le hlt (hdecrease id hid)
theorem z1634 {ids kept:List Id} (value:Id→ ℝ)
  (hkeep:kept.Sublist ids) (hold:∀ id∈ids,0≤ value id) (rank:ℕ) :
  z10 kept value rank≤ z10 ids value rank:=by
 simp only [z10,z501]
 apply z946 (z337 value ids)
  (z337 value kept)
 ·intro x hx
  obtain ⟨id,hid,rfl⟩:=List.mem_map.mp hx
  exact hold id ((z47 value ids id).mp hid)
 ·intro cutoff hcutoff
  rw [List.Perm.countP_eq _ ((z213 value kept).map value),
   List.Perm.countP_eq _ ((z213 value ids).map value)]
  exact (hkeep.map value).countP_le
theorem z91 (ids:List Id) (value:Id→ ℝ)
  (keep:Id→ Bool) (hold:∀ id∈ids,0≤ value id) (rank:ℕ) :
  z10 (ids.filter keep) value rank≤ z10 ids value rank:=
 z1634 value List.filter_sublist hold rank
end MM
namespace MM
variable {ι:Type*} {m:ℕ}
theorem z971 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (r:ℕ) :
  z29 (z17 U) (w.weight i) r=
   ((nthItem U r).map (w.weight i)).getD 0:=rfl
theorem z1573 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m))
  (hn:∀ g∈U,0≤ w.weight i g) (r:ℕ) :
  0≤ z29 (z17 U) (w.weight i) r:=by
 apply z563
 intro g hg
 exact hn g (by simpa [z17] using! hg)
theorem z300 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) :
  Antitone (z29 (z17 U) (w.weight i)):=by
 intro r s hrs
 cases hs:nthItem U s with
 | none =>
  simpa only [z971,hs,Option.map_none,Option.getD_none]
   using! z1573 w i U hn r
 | some h =>
  have hslt:s < U.card:=(z1492.mp hs).choose
  obtain ⟨g,hg⟩:=z613.z1493 (lt_of_le_of_lt hrs hslt)
  simpa only [z971,hs,hg,Option.map_some,Option.getD_some]
   using! z613.z1024 ho i hrs hg hs
theorem z933 (U T:Finset (Fin m)) :
  z77 (z17 U) (fun g => decide (g∈T))=
   z17 (U \ T):=by
 simp [z77,z613.z1089]
theorem z1045 {Id:Type*} [DecidableEq Id]
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (ids:List Id) (value:Id→ ℝ) (deleted:Id→ Bool)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hids:ids.Nodup)
  (hvalid:∀ r,z29 ids value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) ids
   (fun g => decide (g∈T)) deleted) (r:ℕ) :
  z29 (z77 ids deleted) value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 have h:=z972 (z145 U) hids
  (w.weight i) value (fun g hg => hn g (by simpa [z17] using! hg))
  (z300 w i U ho hn) hvalid cert r
 simpa only [z933] using! h
theorem z1047 {Id:Type*} [LinearOrder Id]
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (ids:List Id) (value:Id→ ℝ) (deleted:Id→ Bool)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hids:ids.Nodup)
  (hvalid:∀ r,z10 ids value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value ids)
   (fun g => decide (g∈T)) deleted) (r:ℕ) :
  z10 (z77 ids deleted) value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 have h:=z1045 w i U T
  (z4 value ids) value deleted ho hn (z38 value hids)
  hvalid cert r
 simpa only [z10,z77,z760] using! h
end MM
namespace MM
noncomputable def z26 (value:ℝ):ℝ:=max 0 (1 - value)
@[simp] theorem z480 (value:ℝ):0≤ z26 value:=
 le_max_left _ _
@[simp] theorem z71 (value:ℝ) :
  z26 value=0↔ 1≤ value:=by
 simp only [z26,max_def]
 split_ifs <;> constructor <;> intro h <;> linarith
theorem z865 (value gain:ℝ) (hg:0≤ gain) :
  z26 (value+gain)≤ z26 value:=by
 exact max_le_max le_rfl (by linarith)
def z182 (entries:List ℝ):Prop:=
 ∀ entry∈entries,0 < entry
def z141 (entries:List ℝ) (value:ℝ):Prop:=
 z182 entries∧entries.sum= z26 value
theorem z574 {entry:ℝ} {entries:List ℝ}
  (hp:z182 (entry ::entries)):z182 entries:=
 fun x hx => hp x (List.mem_cons_of_mem _ hx)
theorem z1038 {entries:List ℝ}
  (hp:z182 entries):0≤ entries.sum:=by
 exact List.sum_nonneg (fun x hx => (hp x hx).le)
theorem z180 {entries:List ℝ}
  (hp:z182 entries):entries.sum=0↔ entries=[]:=by
 cases entries with
 | nil => simp
 | cons entry entries =>
  have he:=hp entry (by simp)
  have ht:=z1038 (z574 hp)
  simp only [List.sum_cons,List.cons_ne_nil,iff_false]
  linarith
noncomputable def z158 (amount:ℝ):List ℝ→ List ℝ
 | [] => []
 | entry ::entries =>
  if amount < entry then (entry - amount) ::entries
  else z158 (amount - entry) entries
theorem z1528 (entries:List ℝ) (hp:z182 entries) :
  z158 0 entries= entries:=by
 cases entries with
 | nil => rfl
 | cons entry entries =>
  have he:=hp entry (by simp)
  simp only [z158,if_pos he,sub_zero]
theorem z1526 (entries:List ℝ) :
  ∀ amount,z182 entries→ 0≤ amount→
   z182 (z158 amount entries):=by
 induction entries with
 | nil => simp [z158,z182]
 | cons entry entries ih =>
  intro amount hp ha
  have ht:=z574 hp
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   intro x hx
   rcases List.mem_cons.mp hx with rfl | hx
   ·exact sub_pos.mpr he
   ·exact ht x hx
  ·rw [z158,if_neg he]
   exact ih (amount - entry) ht (by linarith)
theorem z1527 (entries:List ℝ) :
  ∀ amount,z182 entries→ 0≤ amount→ amount≤ entries.sum→
   (z158 amount entries).sum= entries.sum - amount:=by
 induction entries with
 | nil =>
  intro amount hp ha hle
  simp only [List.sum_nil] at hle
  simp only [z158,List.sum_nil]
  linarith
 | cons entry entries ih =>
  intro amount hp ha hle
  have ht:=z574 hp
  simp only [List.sum_cons] at hle
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   simp only [List.sum_cons]
   linarith
  ·rw [z158,if_neg he,
    ih (amount - entry) ht (by linarith) (by linarith)]
   simp only [List.sum_cons]
   linarith
theorem z1032 (entries:List ℝ) :
  ∀ amount,(z158 amount entries).length≤ entries.length:=by
 induction entries with
 | nil => simp [z158]
 | cons entry entries ih =>
  intro amount
  by_cases he:amount < entry
  ·simp only [z158,if_pos he,List.length_cons,le_refl]
  ·rw [z158,if_neg he]
   exact (ih (amount - entry)).trans (Nat.le_succ _)
def z606 (newEntries oldEntries:List ℝ):Prop:=
 ∃ kept:List ℝ,kept.Sublist oldEntries∧
  List.Forall₂ (fun new old:ℝ => new≤ old) newEntries kept
theorem z1523 (entries:List ℝ) :
  ∀ amount,0≤ amount→ z606 (z158 amount entries) entries:=by
 induction entries with
 | nil =>
  intro amount ha
  exact ⟨[],List.Sublist.refl _,List.Forall₂.nil⟩
 | cons entry entries ih =>
  intro amount ha
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   exact ⟨entry ::entries,List.Sublist.refl _,
    List.Forall₂.cons (by linarith) (List.forall₂_refl entries)⟩
  ·rw [z158,if_neg he]
   obtain ⟨kept,hk,hr⟩:=ih (amount - entry) (by linarith)
   exact ⟨kept,hk.trans (List.sublist_cons_self _ _),hr⟩
inductive z293:ℝ→ List ℝ→ List ℝ→ Prop
 | zero (entries:List ℝ):z293 0 entries entries
 | partialPayment {amount entry:ℝ} {entries:List ℝ}
   (ha:0 < amount) (he:amount < entry)
   (hmin:∀ x∈entries,entry≤ x) :
   z293 amount (entry ::entries) ((entry - amount) ::entries)
 | exhaust {amount entry:ℝ} {entries result:List ℝ}
   (he:0 < entry) (ha:entry≤ amount)
   (hmin:∀ x∈entries,entry≤ x)
   (rest:z293 (amount - entry) entries result) :
   z293 amount (entry ::entries) result
theorem z1525 (entries:List ℝ) :
  ∀ amount,z182 entries→ entries.Pairwise (·≤·)→
   0≤ amount→ amount≤ entries.sum→
   z293 amount entries (z158 amount entries):=by
 induction entries with
 | nil =>
  intro amount hp hs ha hle
  have hz:amount=0:=by simpa using! le_antisymm hle ha
  subst amount
  exact z293.zero []
 | cons entry entries ih =>
  intro amount hp hs ha hle
  by_cases hz:amount=0
  ·subst amount
   rw [z1528 _ hp]
   exact z293.zero _
  have hpos:0 < amount:=lt_of_le_of_ne ha (Ne.symm hz)
  obtain ⟨hmin,hsort⟩:=List.pairwise_cons.mp hs
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   exact z293.partialPayment hpos he hmin
  ·rw [z158,if_neg he]
   apply z293.exhaust (hp entry (by simp)) (le_of_not_gt he) hmin
   apply ih (amount - entry) (z574 hp) hsort (by linarith)
   simp only [List.sum_cons] at hle
   linarith
noncomputable def z34 (entries:List ℝ) (newValue:ℝ):List ℝ:=
 if entries.sum < z26 newValue then
  entries++[z26 newValue - entries.sum]
 else if z26 newValue < entries.sum then
  z158 (entries.sum - z26 newValue) (entries.insertionSort (·≤·))
 else entries
private theorem z803 {entries:List ℝ} (hp:z182 entries) :
  z182 (entries.insertionSort (·≤·)):=by
 intro x hx
 exact hp x ((List.mem_insertionSort _).mp hx)
theorem z428 (entries:List ℝ) (newValue:ℝ)
  (hp:z182 entries) :
  z141 (z34 entries newValue) newValue:=by
 unfold z34
 split_ifs with hincrease hdecrease
 ·constructor
  ·intro x hx
   rcases List.mem_append.mp hx with hx | hx
   ·exact hp x hx
   ·have hx':x= z26 newValue - entries.sum:=by simpa using! hx
    subst x
    linarith
  ·simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
   linarith
 ·have hsort:=z803 hp
  have hsum:=(List.perm_insertionSort (·≤·) entries).sum_eq
  have ha:0≤ entries.sum - z26 newValue:=by linarith
  have hle:entries.sum - z26 newValue≤
    (entries.insertionSort (·≤·)).sum:=by
   rw [hsum]
   exact sub_le_self _ (z480 _)
  constructor
  ·exact z1526 _ _ hsort ha
  ·rw [z1527 _ _ hsort ha hle,hsum]
   linarith
 ·exact ⟨hp,le_antisymm (le_of_not_gt hdecrease) (le_of_not_gt hincrease)⟩
theorem z1730 (entries:List ℝ) (newValue:ℝ)
  (hp:z182 entries) (hd:z26 newValue < entries.sum) :
  ∃ ordered:List ℝ,ordered.Perm entries∧
   z293 (entries.sum - z26 newValue) ordered
    (z34 entries newValue):=by
 refine ⟨entries.insertionSort (·≤·),List.perm_insertionSort _ _,?_⟩
 rw [z34,if_neg (not_lt.mpr hd.le),if_pos hd]
 apply z1525 _ _ (z803 hp)
  (List.pairwise_insertionSort _ _) (by linarith)
 rw [(List.perm_insertionSort (·≤·) entries).sum_eq]
 exact sub_le_self _ (z480 _)
theorem z319 (entries:List ℝ) (oldValue newValue:ℝ)
  (hr:z141 entries oldValue) :
  z141 (z34 entries newValue) newValue∧
   (z26 oldValue < z26 newValue→
    z34 entries newValue=
     entries++[z26 newValue - z26 oldValue])∧
   (z26 newValue < z26 oldValue→
    ∃ ordered:List ℝ,ordered.Perm entries∧
     z293 (z26 oldValue - z26 newValue) ordered
      (z34 entries newValue))∧
   (z26 newValue= z26 oldValue→
    z34 entries newValue= entries):=by
 refine ⟨z428 entries newValue hr.1,?_,?_,?_⟩
 ·intro hincrease
  have hsum:entries.sum < z26 newValue:=by
   simpa only [hr.2] using! hincrease
  rw [z34,if_pos hsum,hr.2]
 ·intro hdecrease
  have hsum:z26 newValue < entries.sum:=by
   simpa only [hr.2] using! hdecrease
  obtain ⟨ordered,hperm,hpay⟩:=
   z1730 entries newValue hr.1 hsum
  exact ⟨ordered,hperm,by simpa only [hr.2] using! hpay⟩
 ·intro hequal
  simp only [z34,hr.2,hequal,lt_self_iff_false,if_false]
theorem z227 (entries:List ℝ) (oldValue gain:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain) :
  (z34 entries (oldValue+gain)).length≤ entries.length:=by
 have hd:z26 (oldValue+gain)≤ entries.sum:=by
  rw [hr.2]
  exact z865 _ _ hg
 rw [z34,if_neg (not_lt.mpr hd)]
 split_ifs with hstrict
 ·simpa only [List.length_insertionSort] using!
   z1032 (entries.insertionSort (·≤·))
    (entries.sum - z26 (oldValue+gain))
 ·exact le_rfl
theorem z852 (entries:List ℝ) (oldValue gain:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain) :
  ∃ ordered:List ℝ,ordered.Perm entries∧
   z606 (z34 entries (oldValue+gain)) ordered:=by
 have hd:z26 (oldValue+gain)≤ entries.sum:=by
  rw [hr.2]
  exact z865 _ _ hg
 rw [z34,if_neg (not_lt.mpr hd)]
 split_ifs with hstrict
 ·exact ⟨entries.insertionSort (·≤·),List.perm_insertionSort _ _,
   z1523 _ _ (sub_nonneg.mpr hd)⟩
 ·exact ⟨entries,List.Perm.refl _,entries,List.Sublist.refl _,List.forall₂_refl _⟩
structure z1 (Id C:Type*) where
 z0:Finset C
 live:Finset Id
 location:Id→ Option C
 fluid:C→ ℝ
 deficits:C→ List ℝ
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def registry (W:z1 Id C):Finset Id:=
 W.live.filter (fun e => W.location e= none)
def solids (W:z1 Id C) (c:C):Finset Id:=
 W.live.filter (fun e => W.location e= some c)
noncomputable def z3 (W:z1 Id C) (v:Id→ ℝ) (c:C):ℝ:=
 W.fluid c+∑ e∈W.solids c,v e
def z49 (W:z1 Id C) (S:Finset Id):Prop:=
 ∀ e∈S,e∈W.live∧∃ c,W.location e= some c
structure z28 (W:z1 Id C) (v:Id→ ℝ):Prop where
 value_nonneg:∀ e∈W.live,0≤ v e
 location_mem:∀ e∈W.live,∀ c,W.location e= some c→ c∈W.z0
 z43:∀ c∈W.z0,0≤ W.fluid c
 fluid_sum_eq:(∑ c∈W.z0,W.fluid c)=∑ e∈W.registry,v e
def z171 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,z141 (W.deficits c) (W.z3 v c)
def z6 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 W.z28 v∧W.z171 v
noncomputable def z115 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ):z1 Id C where
 z0:=W.z0.erase X
 live:=W.live \ S
 location e:=if W.location e= some X then some (route e) else W.location e
 fluid c:=W.fluid c+γ c
 deficits:=W.deficits
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z54 (W:z1 Id C) (e:Id) :
  e∈W.registry↔ e∈W.live∧W.location e= none:=by
 simp [registry]
omit [DecidableEq Id] in
@[simp] theorem z8 (W:z1 Id C) (c:C) (e:Id) :
  e∈W.solids c↔ e∈W.live∧W.location e= some c:=by
 simp [solids]
@[simp] theorem z900 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).z0= W.z0.erase X:=rfl
@[simp] theorem z1838 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).live= W.live \ S:=rfl
@[simp] theorem z552 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z115 X S route γ).fluid c= W.fluid c+γ c:=rfl
@[simp] theorem z1786 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).deficits= W.deficits:=rfl
omit [DecidableEq Id] in
theorem z35 (W:z1 Id C) {X Y:C} (hXY:X≠Y) :
  Disjoint (W.solids X) (W.solids Y):=by
 apply Finset.disjoint_left.mpr
 intro e heX heY
 exact hXY (Option.some.inj (((z8 W X e).mp heX).2.symm.trans
  ((z8 W Y e).mp heY).2))
theorem z186 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {c:C}
  (hc:c∈W.z0.erase X) :
  (W.z115 X S route γ).solids c=
   (W.solids c \ S) ∪ ((W.solids X \ S).filter (fun e => route e= c)):=by
 have hcX:c≠X:=(Finset.mem_erase.mp hc).1
 ext e
 by_cases he:W.location e= some X
 ·simp [z8,z115,he,hcX.symm,and_comm]
 ·simp [z8,z115,he,and_assoc,and_comm]
theorem z925 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) {c:C}
  (hc:c∈W.z0.erase X) :
  Disjoint (W.solids c \ S) ((W.solids X \ S).filter (fun e => route e= c)):=by
 apply (W.z35 (Finset.mem_erase.mp hc).1).mono
 ·exact Finset.sdiff_subset
 ·exact Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
@[simp] theorem z809 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hS:W.z49 S) :
  (W.z115 X S route γ).registry= W.registry:=by
 ext e
 by_cases heS:e∈S
 ·obtain ⟨he,c,hc⟩:=hS e heS
  simp [z54,z115,heS,hc]
 ·by_cases heX:W.location e= some X
  ·simp [z54,z115,heS,heX]
  ·simp [z54,z115,heS,heX]
@[simp] theorem z1011 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (e:Id) :
  e∈(W.z115 X S route γ).live↔ e∈W.live∧e∉S:=by
 simp [z115]
theorem z999 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {e:Id}
  (he:W.location e= some X) :
  (W.z115 X S route γ).location e= some (route e):=by
 simp [z115,he]
theorem z1448 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {e:Id}
  (he:W.location e≠some X) :
  (W.z115 X S route γ).location e= W.location e:=by
 simp [z115,he]
theorem z1190 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0) :
  (W.z115 X S route γ).z0.card+1= W.z0.card:=by
 exact Finset.card_erase_add_one hX
theorem z1335 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (∑ c∈(W.z115 X S route γ).z0,
   (W.z115 X S route γ).fluid c)=
    ∑ c∈W.z0,W.fluid c:=by
 simp only [z900,z552,Finset.sum_add_distrib,hsum]
 exact Finset.sum_erase_add _ _ hX
theorem z1008 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z28 v) (hX:X∈W.z0)
  (hS:W.z49 S)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z115 X S route γ).z28 v:=by
 refine ⟨?_,?_,?_,?_⟩
 ·intro e he
  exact hW.value_nonneg e ((z1011 W X S route γ e).mp he).1
 ·intro e he c hloc
  obtain ⟨heLive,heS⟩:=(z1011 W X S route γ e).mp he
  by_cases heX:W.location e= some X
  ·have hroute_mem:route e∈W.z0.erase X:=
    hroute e (Finset.mem_sdiff.mpr ⟨(z8 W X e).mpr ⟨heLive,heX⟩,heS⟩)
   have hrc:route e= c:=Option.some.inj
    ((z999 W X S route γ heX).symm.trans hloc)
   simpa only [z900,hrc] using! hroute_mem
  ·have hec:W.location e= some c:=
    (z1448 W X S route γ heX).symm.trans hloc
   exact Finset.mem_erase.mpr ⟨fun hcX => heX (hcX ▸ hec),
    hW.location_mem e heLive c hec⟩
 ·intro c hc
  have hc':c∈W.z0.erase X:=hc
  exact add_nonneg (hW.z43 c (Finset.mem_erase.mp hc').2) (hγ c hc')
 ·rw [z1335 W X S route γ hX hsum,
   z809 W X S route γ hS]
  exact hW.fluid_sum_eq
noncomputable def z160 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C):ℝ:=
 γ c+(∑ e∈(W.solids X \ S).filter (fun e => route e= c),value e) -
  ∑ e∈W.solids c ∩ S,value e
theorem z898 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z115 X S route γ).z3 value c=
   W.z3 value c+W.z160 value X S route γ c:=by
 have hsplit:=Finset.sum_sdiff (f:=value)
  (Finset.inter_subset_left:W.solids c ∩ S⊆W.solids c)
 rw [Finset.sdiff_inter_self_left] at hsplit
 rw [z3,W.z186 X S route γ hc,
  Finset.sum_union (W.z925 X S route hc)]
 simp only [z552,z3,z160]
 linarith
noncomputable def z136 (W:z1 Id C) (value:Id→ ℝ) :
  z1 Id C:=
 { W with deficits:=fun c => z34 (W.deficits c) (W.z3 value c) }
omit [DecidableEq Id] in
@[simp] theorem z1766 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).z0= W.z0:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1835 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).live= W.live:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1840 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).location= W.location:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1804 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).fluid= W.fluid:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1893 (W:z1 Id C) (value:Id→ ℝ) (c:C) :
  (W.z136 value).solids c= W.solids c:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1882 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).registry= W.registry:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1758 (W:z1 Id C)
  (value:Id→ ℝ) (c:C) :
  (W.z136 value).z3 value c= W.z3 value c:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1782 (W:z1 Id C)
  (value:Id→ ℝ) (c:C) :
  (W.z136 value).deficits c=
   z34 (W.deficits c) (W.z3 value c):=rfl
omit [DecidableEq Id] in
@[simp] theorem z660 (W:z1 Id C)
  (value:Id→ ℝ) :
  (W.z136 value).z28 value↔ W.z28 value:=by
 constructor <;> intro h
 ·exact ⟨h.value_nonneg,h.location_mem,h.z43,h.fluid_sum_eq⟩
 ·exact ⟨h.value_nonneg,h.location_mem,h.z43,h.fluid_sum_eq⟩
omit [DecidableEq Id] in
theorem z644 (W:z1 Id C) (value:Id→ ℝ)
  (hpositive:∀ c∈W.z0,z182 (W.deficits c)) :
  (W.z136 value).z171 value:=by
 intro c hc
 exact z428 (W.deficits c) (W.z3 value c) (hpositive c hc)
noncomputable def z11 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ):z1 Id C:=
 (W.z115 X S route γ).z136 value
@[simp] theorem z1768 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 value X S route γ).z0= W.z0.erase X:=rfl
@[simp] theorem z1837 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 value X S route γ).live= W.live \ S:=rfl
@[simp] theorem z226 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z11 value X S route γ).solids c=
   (W.z115 X S route γ).solids c:=rfl
@[simp] theorem z444 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z11 value X S route γ).fluid c=
   (W.z115 X S route γ).fluid c:=rfl
theorem z307 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z11 value X S route γ).z3 value c=
   W.z3 value c+W.z160 value X S route γ c:=
 W.z898 value X S route γ c hc
theorem z195 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z11 value X S route γ).deficits c=
   z34 (W.deficits c)
    (W.z3 value c+W.z160 value X S route γ c):=by
 change z34 (W.deficits c)
  ((W.z115 X S route γ).z3 value c)=_
 rw [W.z898 value X S route γ c hc]
theorem z1352 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z171 value) :
  (W.z11 value X S route γ).z171 value:=by
 apply z644
 intro c hc
 exact (hW c (Finset.mem_of_mem_erase hc)).1
theorem z1277 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) (hW:W.z171 value)
  (hzero:W.z160 value X S route γ c=0) :
  (W.z11 value X S route γ).deficits c= W.deficits c:=by
 rw [W.z195 value X S route γ c hc,hzero,add_zero]
 exact (z319 (W.deficits c) (W.z3 value c)
  (W.z3 value c) (hW c (Finset.mem_of_mem_erase hc))).2.2.2 rfl
theorem z119 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hS:W.z49 S) :
  (W.z11 value X S route γ).registry= W.registry:=
 W.z809 X S route γ hS
theorem z273 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0) :
  (W.z11 value X S route γ).z0.card+1= W.z0.card:=
 W.z1190 X S route γ hX
theorem z703 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z6 value) (hX:X∈W.z0) (hS:W.z49 S)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z11 value X S route γ).z6 value:=by
 constructor
 ·apply (z660 _ _).mpr
  exact W.z1008 value X S route γ hW.1 hX hS hroute hγ hsum
 ·exact W.z1352 value X S route γ hW.2
end z1
end MM
namespace MM
variable {C Id:Type*}
theorem z697 [DecidableEq C] (z0:Finset C)
  (X:C) (hk:2≤ z0.card):(z0.erase X).Nonempty:=by
 obtain ⟨Y,hY,hne⟩:=Finset.exists_mem_ne (by omega:1 < z0.card) X
 exact ⟨Y,Finset.mem_erase.mpr ⟨hne,hY⟩⟩
noncomputable def z21 [DecidableEq C] (amount:ℝ) (Y c:C):ℝ:=
 if c= Y then amount else 0
theorem z202 [DecidableEq C] (amount:ℝ) (Y c:C)
  (h:0≤ amount):0≤ z21 amount Y c:=by
 unfold z21
 split <;> simp_all
theorem z524 [DecidableEq C] (z0:Finset C)
  (amount:ℝ) (Y:C) (hY:Y∈z0) :
  ∑ c∈z0,z21 amount Y c= amount:=by
 classical
 simp [z21,hY]
theorem z1576 [DecidableEq C] (z0:Finset C) (X:C)
  (hk:2≤ z0.card) (amount:ℝ) (h:0≤ amount) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈z0.erase X)∧
   (∀ c,0≤γ c)∧
   (∑ c∈z0.erase X,γ c)= amount:=by
 obtain ⟨Y,hY⟩:=z697 z0 X hk
 refine ⟨fun _ => Y,z21 amount Y,fun _ => hY,?_,?_⟩
 ·exact fun c => z202 amount Y c h
 ·exact z524 _ amount Y hY
namespace z1
variable [DecidableEq Id] [DecidableEq C]
omit [DecidableEq Id] in
theorem z190 (W:z1 Id C) (S:Finset Id) (X:C)
  (hS:S⊆W.solids X):W.z49 S:=by
 intro e he
 have hs:=Finset.mem_filter.mp (hS he)
 exact ⟨hs.1,X,hs.2⟩
theorem z236 (W:z1 Id C) (S:Finset Id)
  (X Y:C) (hS:S⊆W.solids X ∪ W.solids Y):W.z49 S:=by
 intro e he
 cases Finset.mem_union.mp (hS he) with
 | inl hX =>
  have hs:=Finset.mem_filter.mp hX
  exact ⟨hs.1,X,hs.2⟩
 | inr hY =>
  have hs:=Finset.mem_filter.mp hY
  exact ⟨hs.1,Y,hs.2⟩
theorem z1084 (W:z1 Id C)
  (S:Finset Id) (X c:C) (hS:S⊆W.solids X) (hc:c≠X) :
  W.solids c ∩ S=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hm:=Finset.mem_inter.mp he
 have hcl:=(Finset.mem_filter.mp hm.1).2
 have hxl:=(Finset.mem_filter.mp (hS hm.2)).2
 exact hc (Option.some.inj (hcl.symm.trans hxl))
theorem z1085 (W:z1 Id C)
  (S:Finset Id) (X Y c:C) (hS:S⊆W.solids X ∪ W.solids Y)
  (hcX:c≠X) (hcY:c≠Y):W.solids c ∩ S=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hm:=Finset.mem_inter.mp he
 have hcl:=(Finset.mem_filter.mp hm.1).2
 cases Finset.mem_union.mp (hS hm.2) with
 | inl hx => exact hcX (Option.some.inj (hcl.symm.trans (Finset.mem_filter.mp hx).2))
 | inr hy => exact hcY (Option.some.inj (hcl.symm.trans (Finset.mem_filter.mp hy).2))
theorem z849 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hS:S⊆W.solids X) (hc:c≠X) :
  W.z160 v X S route γ c=
   γ c+∑ e∈(W.solids X \ S).filter (fun e => route e= c),v e:=by
 simp [z160,W.z1084 S X c hS hc]
theorem z380 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z28 v) (hS:S⊆W.solids X) (hc:c≠X)
  (hγ:0≤γ c):0≤ W.z160 v X S route γ c:=by
 rw [W.z849 v X S route γ c hS hc]
 apply add_nonneg hγ
 apply Finset.sum_nonneg
 intro e he
 have hx:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
 exact hW.value_nonneg e (Finset.mem_filter.mp hx).1
theorem z1137 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) :
  W.z160 v X S (fun _ => Y) (z21 (W.fluid X) Y) Y=
   W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e:=by
 simp [z160,z21]
theorem z1716 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hcX:c≠X) (hcY:c≠Y) :
  W.z160 v X S (fun _ => Y) (z21 (W.fluid X) Y) c=0:=by
 simp [z160,z21,hcY,Ne.symm hcY,
  W.z1085 S X Y c hS hcX hcY]
omit [DecidableEq Id] in
theorem z234 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (hW:W.z28 v) (hX:X∈W.z0)
  (hk:2≤ W.z0.card) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈W.z0.erase X)∧
   (∀ c,0≤γ c)∧(∑ c∈W.z0.erase X,γ c)= W.fluid X:=
 z1576 W.z0 X hk (W.fluid X) (hW.z43 X hX)
omit [DecidableEq Id] in
theorem z741 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (hW:W.z28 v) (hX:X∈W.z0)
  (hY:Y∈W.z0) (hXY:X≠Y) :
  (∀ e:Id,(fun _ => Y) e∈W.z0.erase X)∧
  (∀ c,0≤ z21 (W.fluid X) Y c)∧
  (∑ c∈W.z0.erase X,z21 (W.fluid X) Y c)= W.fluid X:=by
 have hYs:Y∈W.z0.erase X:=Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩
 exact ⟨fun _ => hYs,fun c => z202 _ Y c (hW.z43 X hX),
  z524 _ _ Y hYs⟩
theorem z450 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hS:S⊆W.solids X) (hc:c∈W.z0.erase X) :
  (W.z11 v X S route γ).z3 v c=
   W.z3 v c+
    (γ c+∑ e∈(W.solids X \ S).filter (fun e => route e= c),v e):=by
 rw [W.z307 v X S route γ c hc,
  W.z849 v X S route γ c hS (Finset.mem_erase.mp hc).1]
theorem z280 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z28 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  W.z3 v c≤(W.z11 v X S route γ).z3 v c:=by
 rw [W.z307 v X S route γ c hc]
 exact le_add_of_nonneg_right
  (W.z380 v X S route γ c hW hS (Finset.mem_erase.mp hc).1 hγ)
theorem z405 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z6 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  ((W.z11 v X S route γ).deficits c).length≤(W.deficits c).length:=by
 rw [W.z195 v X S route γ c hc]
 exact z227 _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc))
  (W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 hγ)
theorem z331 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v Y=
   W.z3 v Y+
    (W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e):=by
 rw [W.z307 v X S _ _ Y
  (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩),W.z1137 v X Y S]
theorem z223 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hc:c∈W.z0.erase X) (hcY:c≠Y) (hW:W.z171 v) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v c=
    W.z3 v c∧
   (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).deficits c=
    W.deficits c:=by
 have hzero:=W.z1716 v X Y c S hS (Finset.mem_erase.mp hc).1 hcY
 constructor
 ·rw [W.z307 v X S _ _ c hc,hzero,add_zero]
 ·exact W.z1277 v X S _ _ c hc hW hzero
theorem z550 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).deficits Y=
   z34 (W.deficits Y)
    (W.z3 v Y+
     (W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e)):=by
 rw [W.z195 v X S _ _ Y (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩),
  W.z1137 v X Y S]
theorem z277 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).solids Y=
   (W.solids Y \ S) ∪ (W.solids X \ S):=by
 rw [W.z226,W.z186 X S _ _
  (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩)]
 simp
theorem z243 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hc:c∈W.z0.erase X) (hcY:c≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).solids c=
   W.solids c:=by
 rw [W.z226,W.z186 X S _ _ hc]
 simp only [Ne.symm hcY,Finset.filter_false,Finset.union_empty]
 apply Finset.sdiff_eq_self_of_disjoint
 exact Finset.disjoint_iff_inter_eq_empty.mpr
  (W.z1085 S X Y c hS (Finset.mem_erase.mp hc).1 hcY)
theorem z441 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hcY:c≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).fluid c=
   W.fluid c:=by
 simp [z444,z21,hcY]
theorem z214 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hS:S⊆W.solids X)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z11 v X S route γ).z6 v:=
 W.z703 v X S route γ hW hX
  (W.z190 S X hS) hroute hγ hsum
theorem z189 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hS:S⊆W.solids X ∪ W.solids Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z6 v:=by
 have hdata:=W.z741 v X Y hW.1 hX hY hXY
 exact W.z703 v X S _ _ hW hX
  (W.z236 S X Y hS)
  (fun e _ => hdata.1 e) (fun c _ => hdata.2.1 c) hdata.2.2
end z1
end MM
namespace MM
theorem z1135 {Id:Type*} [DecidableEq Id]
  (live removed:Finset Id) :
  (live \ removed).toList.Perm
   (z77 live.toList (fun e => decide (e∈removed))):=by
 apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
  (z1318 _ _ (Finset.nodup_toList _))).mpr
 intro e
 simp [z77,Finset.mem_sdiff]
theorem z89 {Id:Type*} [LinearOrder Id]
  (live removed:Finset Id) (value:Id→ ℝ) (r:ℕ) :
  z10 (live \ removed).toList value r=
   z10 (z77 live.toList (fun e => decide (e∈removed)))
    value r:=by
 unfold z10
 rw [z562 value (z1135 live removed)]
theorem z1046
  {Id ι:Type*} [LinearOrder Id] {m:ℕ}
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (live removed:Finset Id) (value:Id→ ℝ)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:∀ r,z10 live.toList value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value live.toList)
   (fun g => decide (g∈T)) (fun e => decide (e∈removed))) (r:ℕ) :
  z10 (live \ removed).toList value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 rw [z89]
 exact z1047 w i U T live.toList value
  (fun e => decide (e∈removed)) ho hn live.nodup_toList hvalid cert r
theorem z19.z997
  {Id ι:Type*} [LinearOrder Id] [DecidableEq ι] {m:ℕ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (live removed:Finset Id) (value:Id→ ℝ)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:∀ r,z10 live.toList value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈removed))) (r:ℕ) :
  z10 (live \ removed).toList value r≤
   z29 (z17 nextU) (w.weight i) r:=by
 rw [step.next_goods]
 exact z1046 w i U (z27 U step.ranks)
  live removed value ho hn hvalid cert r
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z7 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)):Prop:=
 ∀ r,z10 W.live.toList value r≤
  z29 (z17 U) (w.weight i) r
theorem z1717 [DecidableEq ι]
  (W:z1 Id C) (value:Id→ ℝ) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:W.z7 value w i U)
  (cert:z83 (z17 U) (z4 value W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈S))) :
  (W.z115 X S route γ).z7 value w i nextU:=by
 intro r
 exact step.z997 i W.live S value ho hn hvalid cert r
theorem z117 [DecidableEq ι]
  (W:z1 Id C) (value:Id→ ℝ) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:W.z7 value w i U)
  (cert:z83 (z17 U) (z4 value W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈S))) :
  (W.z11 value X S route γ).z7 value w i nextU:=by
 exact W.z1717 value X S route γ step i ho hn hvalid cert
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def IsPebble (v:Id→ ℝ) (e:Id):Prop:=(2 / 9:ℝ)≤ v e
noncomputable def z5 (W:z1 Id C) (v:Id→ ℝ):Finset Id:=by
 classical
 exact W.live.filter (IsPebble v)
noncomputable def pebbles (W:z1 Id C) (v:Id→ ℝ) (c:C):Finset Id:=by
 classical
 exact (W.solids c).filter (IsPebble v)
noncomputable def z2 (W:z1 Id C) (v:Id→ ℝ) (c:C):ℕ:=
 (W.pebbles v c).card
def z25 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,(∃ c,W.location e= some c)↔ IsPebble v e
def Clean (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,1≤ W.z3 v c
noncomputable def shortage (W:z1 Id C) (v:Id→ ℝ):ℕ:=
 ∑ c∈W.z0,(2 - W.z2 v c)
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z105 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  e∈W.z5 v↔ e∈W.live∧IsPebble v e:=by
 classical
 simp [z5]
omit [DecidableEq Id] in
@[simp] theorem z16 (W:z1 Id C) (v:Id→ ℝ) (c:C) (e:Id) :
  e∈W.pebbles v c↔ e∈W.solids c∧IsPebble v e:=by
 classical
 simp [pebbles]
omit [DecidableEq Id] in
theorem z65 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (c:C):W.pebbles v c= W.solids c:=by
 classical
 apply Finset.filter_eq_self.mpr
 intro e he
 obtain ⟨hl,ho⟩:=(z8 W c e).mp he
 exact (hrep e hl).mp ⟨c,ho⟩
theorem z654 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v) :
  W.z5 v= W.z0.biUnion (W.pebbles v):=by
 classical
 ext e
 simp only [z105,Finset.mem_biUnion,z16,z8]
 constructor
 ·rintro ⟨hl,hp⟩
  obtain ⟨c,hc⟩:=(hrep e hl).mpr hp
  exact ⟨c,hW.location_mem e hl c hc,⟨hl,hc⟩,hp⟩
 ·rintro ⟨c,_,⟨hl,_⟩,hp⟩
  exact ⟨hl,hp⟩
theorem z353 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v) :
  (∑ c∈W.z0,W.z2 v c)=(W.z5 v).card:=by
 classical
 rw [W.z654 v hW hrep,Finset.card_biUnion]
 ·rfl
 ·intro X _ Y _ hXY
  exact (W.z35 hXY).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
noncomputable def z106 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):z1 Id C:=
 { W with 
      live:=W.live ∪ Z
      location:=fun e => if e∈Z then some (route e) else W.location e }
omit [DecidableEq C] in
@[simp] theorem z1834 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).live= W.live ∪ Z:=rfl
omit [DecidableEq C] in
@[simp] theorem z625 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).z0= W.z0:=rfl
omit [DecidableEq C] in
@[simp] theorem z748 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).fluid= W.fluid:=rfl
omit [DecidableEq C] in
@[simp] theorem z491 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).deficits= W.deficits:=rfl
omit [DecidableEq C] in
theorem z678 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).registry= W.registry \ Z:=by
 ext e
 by_cases he:e∈Z <;> simp [z54,z106,he]
private theorem z1116 (S T:Finset Id) (v:Id→ ℝ)
  (h:∀ e,v e≠0→ (e∈S↔ e∈T)) :
  (∑ e∈S,v e)=∑ e∈T,v e:=by
 have hS:(∑ e∈S,v e)=∑ e∈S ∪ T,v e:=by
  apply Finset.sum_subset Finset.subset_union_left
  intro e he hnot
  by_contra hv
  exact hnot ((h e hv).mpr ((Finset.mem_union.mp he).resolve_left hnot))
 have hT:(∑ e∈T,v e)=∑ e∈S ∪ T,v e:=by
  apply Finset.sum_subset Finset.subset_union_right
  intro e he hnot
  by_contra hv
  exact hnot ((h e hv).mp ((Finset.mem_union.mp he).resolve_right hnot))
 exact hS.trans hT.symm
theorem z1122 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) (c:C) :
  (∑ e∈(W.z106 Z route).solids c,v e)=∑ e∈W.solids c,v e:=by
 apply z1116
 intro e hv
 have he:e∉Z:=fun h => hv (hZ e h)
 simp [z8,z106,he]
@[simp] theorem z622 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) (c:C) :
  (W.z106 Z route).z3 v c= W.z3 v c:=by
 unfold z3
 rw [z748,W.z1122 v Z route hZ]
omit [DecidableEq C] in
theorem z565 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C) (hZ:Z⊆W.live):(W.z106 Z route).live= W.live:=by
 exact Finset.union_eq_left.mpr hZ
noncomputable def z30 (v:Id→ ℝ) (e:Id ⊕ₗ ℕ):ℝ:=
 z166 v (ofLex e)
noncomputable def z69 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  z1 (Id ⊕ₗ ℕ) C where
 z0:=W.z0
 live:=(W.live.disjSum (Finset.range count)).map toLex.toEmbedding
 location:=fun e => Sum.elim W.location (fun n => some (route n)) (ofLex e)
 fluid:=W.fluid
 deficits:=W.deficits
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z899 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).z0= W.z0:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z937 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).fluid= W.fluid:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z490 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).deficits= W.deficits:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z1498 (W:z1 Id C) (count:ℕ)
  (route:ℕ→ C) (e:Id) :
  (toLex (Sum.inl e)∈(W.z69 count route).live↔ e∈W.live)∧
  (W.z69 count route).location (toLex (Sum.inl e))= W.location e:=by
 simp [z69]
omit [DecidableEq C] in
theorem z1446 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).live.toList.Perm ((z144 W.live.toList count).map toLex):=by
 classical
 apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
  ((z796 _ _ (Finset.nodup_toList _)).map toLex.injective)
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z69,z144]
  | inr n => simp [z69,z144]
section
variable [LinearOrder Id]
omit [DecidableEq Id] [DecidableEq C] in
theorem z1514 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hn:∀ e∈W.live,0≤ v e) :
  ((z144 (z4 v W.live.toList) count).map toLex).Pairwise
   (z86 (z30 v)):=by
 classical
 apply List.pairwise_map.mpr
 apply List.pairwise_append.mpr
 refine ⟨?_,?_,?_⟩
 ·apply List.pairwise_map.mpr
  simpa [z86,z30,z166] using!
   z155 v W.live.toList
 ·apply List.pairwise_map.mpr
  simpa [z86,z30,z166] using!
   (List.pairwise_le_range (n:=count))
 ·intro a ha b hb
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha
  obtain ⟨b,_,rfl⟩:=List.mem_map.mp hb
  have haW:a∈W.live:=by simpa using! ha
  have hav:=hn a haW
  rcases hav.eq_or_lt with hv | hv
  ·exact Or.inr ⟨hv.symm,Sum.Lex.inl_le_inr _ _⟩
  ·exact Or.inl hv
omit [DecidableEq C] in
theorem z649 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hn:∀ e∈W.live,0≤ v e) :
  z4 (z30 v) (W.z69 count route).live.toList=
   (z144 (z4 v W.live.toList) count).map toLex:=by
 have hp:(W.z69 count route).live.toList.Perm
   ((z144 (z4 v W.live.toList) count).map toLex):=
  (W.z1446 count route).trans
   ((((z213 v W.live.toList).symm.map Sum.inl).append_right _).map toLex)
 rw [z562 _ hp,z967 _ (W.z1514 v count hn)]
omit [DecidableEq C] in
theorem z686 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hn:∀ e∈W.live,0≤ v e) (rank:ℕ) :
  z10 (W.z69 count route).live.toList (z30 v) rank=
   z10 W.live.toList v rank:=by
 unfold z10
 rw [W.z649 v count route hn]
 simpa only [z501,List.map_map,Function.comp_def,
  z30,ofLex_toLex] using!
   (z1028 (z4 v W.live.toList) v count rank)
noncomputable def z250 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ):Finset Id:=
 ((z4 v W.live.toList).take n).toFinset
omit [DecidableEq C] in
theorem z671 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) :
  W.z250 v n⊆W.live:=by
 intro e he
 have hmem:=List.mem_of_mem_take (List.mem_toFinset.mp he)
 simpa using! hmem
end
end z1
theorem z1115 {n:ℕ} (q:Fin (n+1)→ ℕ) (hq:StrictMono q)
  (s:Fin (n+1)):q s+(n - s.val)≤ q (Fin.last n):=by
 have aux:∀ d a (had:a+d < n+1),
   q ⟨a,by omega⟩+d≤ q ⟨a+d,had⟩:=by
  intro d
  induction d with
  | zero => intro a ha; simp
  | succ d ih =>
   intro a ha
   have hi:=ih a (by omega)
   have hs:=hq (show (⟨a+d,by omega⟩:Fin (n+1)) <
     ⟨a+(d+1),ha⟩ from by simp)
   omega
 have he:s.val+(n - s.val)= n:=by omega
 simpa only [he,Fin.last] using! aux (n - s.val) s.val (by omega)
theorem z1582 {C:Type*} [DecidableEq C]
  (z0:Finset C) (r k:ℕ) (hk:0 < k) (hcard:z0.card= k)
  (owner:Fin (r*k+1)→ C) (howner:∀ j,owner j∈z0) :
  ∃ c∈z0,∃ q:Fin (r+1)→ Fin (r*k+1),
   StrictMono q∧(∀ s,owner (q s)= c)∧
   (∀ s,(q s).val≤ r*(k - 1)+s.val)∧
   (∀ s,((Finset.univ.filter (fun j => owner j= c)).sort)[s.val]?=
    some (q s)):=by
 classical
 obtain ⟨c,hc,hcount⟩:=Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (s:=Finset.univ) (t:=z0) (f:=owner)
  (fun j _ => howner j) (n:=r) (by simp [hcard,Nat.mul_comm])
 let fiber:=Finset.univ.filter (fun j => owner j= c)
 have hsize:r+1≤ fiber.card:=by exact hcount
 let q:Fin (r+1)→ Fin (r*k+1):=
  fun s => fiber.orderEmbOfFin rfl (Fin.castLE hsize s)
 have hmono:StrictMono q:=(fiber.orderEmbOfFin rfl).strictMono.comp
  (Fin.strictMono_castLE hsize)
 refine ⟨c,hc,q,hmono,?_,?_,?_⟩
 ·intro s
  exact (Finset.mem_filter.mp (fiber.orderEmbOfFin_mem rfl (Fin.castLE hsize s))).2
 ·intro s
  have hgap:=z1115 (fun j => (q j).val) (Fin.val_strictMono.comp hmono) s
  have hlast:=(q (Fin.last r)).isLt
  have hmul:r*(k - 1)+r= r*k:=by
   have he:k - 1+1= k:=by omega
   simpa only [Nat.mul_add,Nat.mul_one] using! congrArg (fun n => r*n) he
  omega
 ·intro s
  simp [q,Finset.orderEmbOfFin_apply,fiber,
   show s.val < fiber.card from (Fin.castLE hsize s).isLt]
def z31.level:z31→ ℕ
 | .r0 => 0
 | .r1 => 1
 | .r2 => 2
 | .r3 => 3
theorem z346 {k:ℕ} (hk:0 < k) (rule:z31) :
  z12 k rule=(List.range (rule.level+1)).map
   (fun s => rule.level*(k - 1)+s):=by
 cases rule <;>
  simp [z12,z31.level,List.range_succ,Nat.mul_sub_left_distrib]
 all_goals omega
theorem z238 {k:ℕ} (hk:0 < k) (r:ℕ)
  (s:Fin (r+1)):r*(k - 1)+s.val < r*k+1:=by
 have he:k - 1+1= k:=by omega
 have hm:r*(k - 1)+r= r*k:=by
  simpa only [Nat.mul_add,Nat.mul_one] using! congrArg (fun n => r*n) he
 omega
theorem z342 {G:Type*} [DecidableEq G]
  (ids:List G) (ranks:List ℕ) (hids:ids.Nodup) (g:G) :
  g∈z22 ids ranks↔ g∈ids∧ids.idxOf g∈ranks:=by
 constructor
 ·intro hg
  obtain ⟨r,hr,hlookup⟩:=(z249 ids ranks g).mp hg
  obtain ⟨hlt,heq⟩:=List.getElem?_eq_some_iff.mp hlookup
  have hindex:ids.idxOf g= r:=by
   rw [← heq,hids.idxOf_getElem]
  exact ⟨z373 ids ranks hg,hindex ▸ hr⟩
 ·rintro ⟨hg,hr⟩
  exact (z249 ids ranks g).mpr ⟨ids.idxOf g,hr,List.getElem?_idxOf hg⟩
noncomputable def z1307 {G H:Type*}
  [DecidableEq G] [DecidableEq H] (real:List G) (witness:List H)
  (ranks:List ℕ) (hreal:real.Nodup) (hwitness:witness.Nodup)
  (hpos:0 < witness.length) (hfull:∀ r∈ranks,r < witness.length) :
  z83 real witness
   (fun g => decide (g∈z22 real ranks))
   (fun e => decide (e∈z22 witness ranks)):=by
 let matchId:G→ H:=fun g =>
  if h:real.idxOf g < witness.length then witness[real.idxOf g] else witness[0]
 have hbound:∀ g,g∈z22 real ranks→ real.idxOf g < witness.length:=by
  intro g hg
  exact hfull _ ((z342 real ranks hreal g).mp hg).2
 refine { matchIdentity:=matchId,maps:=?_,injective:=?_,rank_le:=?_ }
 ·intro g _ hg
  have hmem:g∈z22 real ranks:=by simpa using! hg
  have hr:=hbound g hmem
  have hm:matchId g= witness[real.idxOf g]:=by simp [matchId,hr]
  rw [hm]
  refine ⟨List.getElem_mem hr,?_⟩
  simp only [decide_eq_true_eq]
  apply (z249 witness ranks _).mpr
  exact ⟨real.idxOf g,((z342 real ranks hreal g).mp hmem).2,
   List.getElem?_eq_getElem hr⟩
 ·intro g₁ hg₁ hd₁ g₂ hg₂ hd₂ heq
  have hd₁:g₁∈z22 real ranks:=by simpa using! hd₁
  have hd₂:g₂∈z22 real ranks:=by simpa using! hd₂
  have hr₁:=hbound g₁ hd₁
  have hr₂:=hbound g₂ hd₂
  simp only [matchId,dif_pos hr₁,dif_pos hr₂] at heq
  have hi:=hwitness.getElem_inj_iff.mp heq
  have hi₁:=List.getElem?_idxOf hg₁
  have hi₂:=List.getElem?_idxOf hg₂
  rw [hi] at hi₁
  exact Option.some.inj (hi₁.symm.trans hi₂)
 ·intro g _ hd
  have hd:g∈z22 real ranks:=by simpa using! hd
  have hr:=hbound g hd
  simp only [matchId,dif_pos hr,hwitness.idxOf_getElem]
  exact le_rfl
noncomputable def z418 {Id:Type*} [DecidableEq Id]
  {m:ℕ} (U:Finset (Fin m)) (ids:List Id) (k:ℕ)
  (hk:0 < k) (rule:z31) (hids:ids.Nodup)
  (hlen:rule.level*k+1≤ ids.length) :
  z83 (z17 U) ids
   (fun g => decide (g∈z27 U (z12 k rule)))
   (fun e => decide (e∈(z22 ids (z12 k rule)).toFinset)):=by
 have hfull:∀ r∈z12 k rule,r < ids.length:=by
  intro r hr
  rw [z346 hk rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  exact lt_of_lt_of_le (z238 hk rule.level
   ⟨s,List.mem_range.mp hs⟩) hlen
 simpa only [z27,List.mem_toFinset] using!
  z1307 (z17 U) ids (z12 k rule)
   (z145 U) hids (by omega) hfull
theorem z1191 {Id:Type*} [DecidableEq Id]
  (ids:List Id) (ranks:List ℕ) (pebble:Id→ Prop) [DecidablePred pebble]
  (P:ℕ) (hids:ids.Nodup) (hfull:∀ r∈ranks,r < ids.length)
  (hclass:∀ e∈ids,pebble e↔ ids.idxOf e < P) :
  ((z22 ids ranks).toFinset.filter pebble).card=
   (ranks.toFinset.filter (fun r => r < P)).card:=by
 apply Finset.card_bij (fun e _ => ids.idxOf e)
 ·intro e he
  obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
  have he:=(z342 ids ranks hids e).mp
   (List.mem_toFinset.mp he)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he.2,(hclass e he.1).mp hp⟩
 ·intro e he f hf hef
  have he:=z373 ids ranks (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
  have hf:=z373 ids ranks (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  have heq:=List.getElem?_idxOf he
  rw [hef] at heq
  exact Option.some.inj (heq.symm.trans (List.getElem?_idxOf hf))
 ·intro r hr
  obtain ⟨hr,hp⟩:=Finset.mem_filter.mp hr
  have hr:=List.mem_toFinset.mp hr
  have hlt:=hfull r hr
  refine ⟨ids[r],?_,hids.idxOf_getElem r hlt⟩
  apply Finset.mem_filter.mpr
  constructor
  ·apply List.mem_toFinset.mpr
   exact (z249 ids ranks _).mpr ⟨r,hr,List.getElem?_eq_getElem hlt⟩
  ·exact (hclass _ (List.getElem_mem hlt)).mpr (by simpa only [hids.idxOf_getElem] using! hp)
theorem z1193 (r k P:ℕ) :
  (((List.range (r+1)).map (fun s => r*(k - 1)+s)).toFinset.filter
   (fun t => t < P)).card= min (r+1) (P - r*(k - 1)):=by
 have hf:(Finset.range (r+1)).filter (fun s => r*(k - 1)+s < P)=
   Finset.range (min (r+1) (P - r*(k - 1))):=by
  ext s
  simp only [Finset.mem_filter,Finset.mem_range]
  omega
 have hmap:((List.range (r+1)).map (fun s => r*(k - 1)+s)).toFinset=
   (Finset.range (r+1)).image (fun s => r*(k - 1)+s):=by
  ext s
  simp
 rw [hmap,Finset.filter_image]
 rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),hf,
  Finset.card_range]
theorem z1703 (r k P:ℕ) (hP:k≤ P) :
  k - 1≤ P - min (r+1) (P - r*(k - 1)):=by
 by_cases hr:r=0
 ·subst r
  simp only [zero_add,zero_mul,Nat.sub_zero]
  omega
 ·have hr:1≤ r:=by omega
  have hm:k - 1≤ r*(k - 1):=by
   simpa only [one_mul] using! Nat.mul_le_mul_right (k - 1) hr
  omega
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
theorem z815 (W:z1 Id C) (ids:List Id)
  (r k:ℕ) (hk:0 < k) (hcard:W.z0.card= k)
  (hlen:r*k+1≤ ids.length) (hids:ids.Nodup)
  (hsolid:∀ j:Fin (r*k+1),∃ c∈W.z0,
   ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c) :
  ∃ c∈W.z0,∃ q:Fin (r+1)→ Fin (r*k+1),
   StrictMono q∧
   (∀ s,ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids c)∧
   (∀ s,(q s).val≤ r*(k - 1)+s.val)∧
   Function.Injective (fun s => ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen))∧
   (∀ s,((Finset.univ.filter (fun j:Fin (r*k+1) =>
    ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c)).sort)[s.val]?=
    some (q s)):=by
 classical
 let owner:Fin (r*k+1)→ C:=fun j => (hsolid j).choose
 have howner:∀ j,owner j∈W.z0:=fun j => (hsolid j).choose_spec.1
 have howned:∀ j,ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids (owner j):=
  fun j => (hsolid j).choose_spec.2
 obtain ⟨c,hc,q,hmono,hq,hbound,hfirst⟩:=
  z1582 W.z0 r k hk hcard owner howner
 refine ⟨c,hc,q,hmono,?_,hbound,?_,?_⟩
 ·intro s
  simpa only [hq s] using! howned (q s)
 ·intro s t hst
  exact hmono.injective (Fin.ext (hids.getElem_inj_iff.mp hst))
 ·have hfiber:Finset.univ.filter (fun j:Fin (r*k+1) =>
    ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c)=
    Finset.univ.filter (fun j => owner j= c):=by
   ext j
   simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   ·intro hj
    exact Option.some.inj (((W.z8 _ _).mp (howned j)).2.symm.trans
     ((W.z8 _ _).mp hj).2)
   ·intro hj
    simpa only [hj] using! howned j
  simpa only [hfiber] using! hfirst
end z1
theorem z1005 (xs:List ℝ) (hxs:xs.Pairwise (·≥·))
  {c:ℝ} (hc:0 < c) (r:ℕ) :
  r < xs.countP (fun x => decide (c≤ x))↔ c≤(xs[r]?).getD 0:=by
 induction xs generalizing r with
 | nil => simp [not_le.mpr hc]
 | cons x xs ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hxs
  by_cases hx:c≤ x
  ·cases r with
   | zero => simp [hx]
   | succ r => simpa [List.countP_cons,hx] using! ih htail r
  ·have hzero:xs.countP (fun y => decide (c≤ y))=0:=by
    apply List.countP_eq_zero.mpr
    intro y hy
    have hyc:y < c:=lt_of_le_of_lt (hhead y hy) (lt_of_not_ge hx)
    simpa using! not_le.mpr hyc
   cases r with
   | zero => simp [hx,hzero]
   | succ r => simpa [List.countP_cons,hx,hzero] using! ih htail r
namespace z1
variable {Id C:Type*} [LinearOrder Id]
private noncomputable instance z1858 (v:Id→ ℝ):DecidablePred (IsPebble v):=
 fun _ => Classical.propDecidable _
theorem z995 (W:z1 Id C) (v:Id→ ℝ) :
  (W.z5 v).card=
   ((z4 v W.live.toList).map v).countP (fun x => decide ((2 / 9:ℝ)≤ x)):=by
 classical
 have hs:((z4 v W.live.toList).filter (fun e => decide (IsPebble v e))).toFinset=
   W.z5 v:=by
  ext e
  simp [z5]
 rw [← hs,List.toFinset_card_of_nodup ((z38 v W.live.nodup_toList).filter _),
  List.countP_map,List.countP_eq_length_filter]
 rfl
theorem z64 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  IsPebble v e↔ (z4 v W.live.toList).idxOf e < (W.z5 v).card:=by
 classical
 have hm:e∈z4 v W.live.toList:=by simp [he]
 have hl:=List.getElem?_idxOf hm
 have hv:=z1005 ((z4 v W.live.toList).map v)
  (z337 v W.live.toList) (show (0:ℝ) < 2 / 9 by norm_num)
  ((z4 v W.live.toList).idxOf e)
 rw [← W.z995 v] at hv
 simpa [IsPebble,List.getElem?_map,hl] using! hv.symm
theorem z419 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ W.live.card) :
  (((z22 (z4 v W.live.toList) (z12 k rule)).toFinset).filter
   (IsPebble v)).card=
   min (rule.level+1) ((W.z5 v).card - rule.level*(k - 1)):=by
 classical
 have hfull:∀ r∈z12 k rule,r < (z4 v W.live.toList).length:=by
  intro r hr
  rw [z346 hk rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  have ht:=z238 hk rule.level ⟨s,List.mem_range.mp hs⟩
  simpa using! lt_of_lt_of_le ht hlen
 rw [z1191 _ _ _ _ (z38 v W.live.nodup_toList)
  hfull (fun e he => W.z64 v e (by simpa using! he)),
  z346 hk rule,z1193]
theorem z246 (W V:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hV:V.live= W.live \ S) :
  V.z5 v= W.z5 v \ S:=by
 classical
 ext e
 simp [z5,hV,and_assoc,and_comm]
theorem z506 (W V:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hS:S⊆W.live) (hV:V.live= W.live \ S) :
  (V.z5 v).card=(W.z5 v).card - (S.filter (IsPebble v)).card:=by
 classical
 have he:W.z5 v ∩ S= S.filter (IsPebble v):=by
  ext e
  simp only [Finset.mem_inter,z105,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
 rw [W.z246 V v S hV,Finset.card_sdiff,Finset.inter_comm S,he]
theorem z1579 (W V:z1 Id C)
  (v:Id→ ℝ) {k:ℕ} (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ W.live.card) (hP:k≤(W.z5 v).card)
  (hV:V.live= W.live \
   (z22 (z4 v W.live.toList) (z12 k rule)).toFinset) :
  k - 1≤(V.z5 v).card:=by
 classical
 have hs:(z22 (z4 v W.live.toList) (z12 k rule)).toFinset⊆
   W.live:=by
  intro e he
  have hm:=z373 _ _ (List.mem_toFinset.mp he)
  simpa using! hm
 rw [W.z506 V v _ hs hV,W.z419 v hk rule hlen]
 exact z1703 rule.level k (W.z5 v).card hP
theorem z406 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (X:C) (S:Finset Id)
  (route:Id→ C) (γ:C→ ℝ) (hS:S⊆W.live) :
  ((W.z11 v X S route γ).z5 v).card=
   (W.z5 v).card - (S.filter (IsPebble v)).card:=by
 exact W.z506 _ v S hS rfl
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z18 (W:z1 Id C) (v:Id→ ℝ):ℝ:=by
 classical
 exact (insert G₀.eps ((W.live.filter (fun e => ¬ IsPebble v e)).image v)).max'
  (Finset.insert_nonempty _ _)
omit [DecidableEq Id] [DecidableEq C] in
theorem z530 (W:z1 Id C) (v:Id→ ℝ) :
  G₀.eps≤ W.z18 v:=by
 classical
 exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
omit [DecidableEq Id] [DecidableEq C] in
theorem z175 (W:z1 Id C) (v:Id→ ℝ) :
  0≤ W.z18 v:=G₀.pos.le.trans (W.z530 v)
omit [DecidableEq Id] [DecidableEq C] in
theorem z264 (W:z1 Id C) (v:Id→ ℝ) {e:Id}
  (he:e∈W.live) (hp:¬ IsPebble v e):v e≤ W.z18 v:=by
 classical
 exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨e,Finset.mem_filter.mpr ⟨he,hp⟩,rfl⟩))
omit [DecidableEq Id] [DecidableEq C] in
theorem z321 (W:z1 Id C) (v:Id→ ℝ) :
  W.z18 v < 2 / 9:=by
 classical
 unfold z18
 rw [Finset.max'_lt_iff]
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·linarith [G₀.small]
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact lt_of_not_ge (Finset.mem_filter.mp he).2
omit [DecidableEq Id] [DecidableEq C] in
theorem z700 (W:z1 Id C) (v:Id→ ℝ) (a:ℝ) :
  W.z18 v≤ a↔ G₀.eps≤ a∧∀ e∈W.live,¬ IsPebble v e→ v e≤ a:=by
 classical
 simp [z18,Finset.max'_le_iff]
 aesop
omit [DecidableEq Id] [DecidableEq C] in
theorem z854 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) :
  (W.z69 n route).z18 (z30 v)= W.z18 v:=by
 classical
 apply le_antisymm
 ·rw [z700]
  refine ⟨W.z530 v,?_⟩
  intro e he hp
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e =>
    have hl:e∈W.live:=by simpa [z69] using! he
    exact W.z264 v hl hp
   | inr j => exact W.z175 v
 ·rw [z700]
  refine ⟨z530 _ _,?_⟩
  intro e he hp
  exact z264 (W.z69 n route) (z30 v) (e:=toLex (Sum.inl e))
   (by simpa [z69] using! he) hp
omit [DecidableEq Id] [DecidableEq C] in
theorem z877 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) :
  ((W.z69 n route).z5 (z30 v)).card=
   (W.z5 v).card:=by
 classical
 have hset:(W.z69 n route).z5 (z30 v)=
   ((W.z5 v).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
  unfold z5
  ext e
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => simp [z69,IsPebble,z30,z166]
   | inr j =>
    norm_num [z69,IsPebble,z30,z166]
    intro a _ _ h
    cases h
 rw [hset]
 simp
omit [DecidableEq Id] [DecidableEq C] in
theorem z320 {D:Type*} [DecidableEq D]
  (W:z1 Id C) (Q:z1 Id D) (v:Id→ ℝ)
  (h:W.live= Q.live):W.z18 v= Q.z18 v:=by
 classical
 simp only [z18,h]
omit [DecidableEq Id] [DecidableEq C] in
theorem z146 {D:Type*}
  (W:z1 Id C) (Q:z1 Id D) (v v':Id→ ℝ)
  (hlive:Q.live⊆W.live)
  (hdec:∀ e∈Q.live,v' e≤ v e)
  (hpebble:∀ e∈Q.live,IsPebble v e→ v' e= v e) :
  Q.z18 v'≤ W.z18 v:=by
 classical
 unfold z18
 apply Finset.max'_le
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·exact W.z530 v
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
  have hpold:¬ IsPebble v e:=by
   intro hold
   apply hp
   unfold IsPebble at*
   rwa [hpebble e he hold]
  exact (hdec e he).trans (W.z264 v (hlive he) hpold)
def WLC (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,7 / 9+W.z18 v < W.z3 v c
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
variable [LinearOrder Id]
omit [DecidableEq Id] [DecidableEq C] in
theorem z685 (W:z1 Id C) (v:Id→ ℝ)
  (hn:∀ e∈W.live,0≤ v e) (r:ℕ) :
  0≤ z10 W.live.toList v r:=by
 unfold z10 z29
 cases he:(z4 v W.live.toList)[r]? with
 | none => simp
 | some e =>
  have hem:e∈W.live:=by simpa using! List.mem_of_getElem? he
  simpa using! hn e hem
omit [DecidableEq Id] [DecidableEq C] in
theorem z205 (W:z1 Id C) (v:Id→ ℝ)
  (hn:∀ e∈W.live,0≤ v e) :
  Antitone (z10 W.live.toList v):=by
 intro r s hrs
 by_cases heq:r= s
 ·subst s
  exact le_rfl
 by_cases hs:s < (z4 v W.live.toList).length
 ·have hr:r < (z4 v W.live.toList).length:=lt_of_le_of_lt hrs hs
  have hv:=z244 ((List.pairwise_iff_getElem.mp
   (z155 v W.live.toList)) r s hr hs (lt_of_le_of_ne hrs heq))
  simpa [z10,z29,List.getElem?_eq_getElem hr,
   List.getElem?_eq_getElem hs] using! hv
 ·have hv:z10 W.live.toList v s=0:=
   z502 _ _ (Nat.le_of_not_gt hs)
  rw [hv]
  exact W.z685 v hn r
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z53 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):z1 Id C:=
 { W with
  location:=fun e => if e∈SX then some Y else if e∈SY then some X else W.location e
  fluid:=fun c => W.fluid c - (if c= X then δ else 0)+(if c= Y then δ else 0) }
@[simp] theorem z1762 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).z0= W.z0:=rfl
@[simp] theorem z1831 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).live= W.live:=rfl
@[simp] theorem z1777 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).deficits= W.deficits:=rfl
theorem z776 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (he:e∈SX) :
  (W.z53 X Y SX SY δ).location e= some Y:=by
 simp [z53,he]
theorem z656 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (heX:e∉SX) (heY:e∈SY) :
  (W.z53 X Y SX SY δ).location e= some X:=by
 simp [z53,heX,heY]
theorem z235 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (heX:e∉SX) (heY:e∉SY) :
  (W.z53 X Y SX SY δ).location e= W.location e:=by
 simp [z53,heX,heY]
theorem z203 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids X=(W.solids X \ SX) ∪ SY:=by
 have hd:Disjoint SX SY:=(W.z35 hXY).mono hSX hSY
 ext e
 by_cases heX:e∈SX
 ·have heY:e∉SY:=fun h => Finset.disjoint_left.mp hd heX h
  simp [z8,z53,heX,heY,hXY.symm]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z8,z53,heX,heY,he.1]
  ·simp [z8,z53,heX,heY]
theorem z204 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (_hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids Y=(W.solids Y \ SY) ∪ SX:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z8,z53,heX,he.1]
 ·by_cases heY:e∈SY
  ·simp [z8,z53,heX,heY,hXY]
  ·simp [z8,z53,heX,heY]
theorem z153 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids c= W.solids c:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z8,z53,heX,he.2,hcX.symm,hcY.symm]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z8,z53,heX,heY,he.2,hcX.symm,hcY.symm]
  ·simp [z8,z53,heX,heY]
theorem z677 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).registry= W.registry:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z54,z53,heX,he.2]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z54,z53,heX,heY,he.2]
  ·simp [z54,z53,heX,heY]
theorem z184 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y) :
  (W.z53 X Y SX SY δ).fluid X= W.fluid X - δ:=by
 simp [z53,hXY]
theorem z164 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y) :
  (W.z53 X Y SX SY δ).fluid Y= W.fluid Y+δ:=by
 simp [z53,hXY.symm]
theorem z196 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y) :
  (W.z53 X Y SX SY δ).fluid c= W.fluid c:=by
 simp [z53,hcX,hcY]
theorem z1334 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hX:X∈W.z0) (hY:Y∈W.z0) :
  (∑ c∈(W.z53 X Y SX SY δ).z0,
   (W.z53 X Y SX SY δ).fluid c)=∑ c∈W.z0,W.fluid c:=by
 simp [z53,Finset.sum_add_distrib,Finset.sum_sub_distrib,hX,hY]
theorem z327 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v X=
   W.z3 v X - (∑ e∈SX,v e)+(∑ e∈SY,v e) - δ:=by
 have hd:Disjoint (W.solids X \ SX) SY:=
  (W.z35 hXY).mono Finset.sdiff_subset hSY
 have hs:=Finset.sum_sdiff (f:=v) hSX
 rw [z3,W.z203 X Y SX SY δ hXY hSX hSY,
  Finset.sum_union hd,W.z184 X Y SX SY δ hXY]
 unfold z3
 linarith
theorem z262 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v Y=
   W.z3 v Y - (∑ e∈SY,v e)+(∑ e∈SX,v e)+δ:=by
 have hd:Disjoint (W.solids Y \ SY) SX:=
  (W.z35 hXY.symm).mono Finset.sdiff_subset hSX
 have hs:=Finset.sum_sdiff (f:=v) hSY
 rw [z3,W.z204 X Y SX SY δ hXY hSX hSY,
  Finset.sum_union hd,W.z164 X Y SX SY δ hXY]
 unfold z3
 linarith
theorem z255 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v c= W.z3 v c:=by
 rw [z3,W.z153 X Y SX SY δ c hcX hcY hSX hSY,
  W.z196 X Y SX SY δ c hcX hcY,z3]
theorem z1478 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hW:W.z28 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y)
  (hfundX:δ≤ W.fluid X) (hfundY:-δ≤ W.fluid Y) :
  (W.z53 X Y SX SY δ).z28 v:=by
 refine ⟨hW.value_nonneg,?_,?_,?_⟩
 ·intro e he c hc
  by_cases heX:e∈SX
  ·have heq:=(W.z776 X Y SX SY δ heX).symm.trans hc
   exact (Option.some.inj heq) ▸ hY
  ·by_cases heY:e∈SY
   ·have heq:=(W.z656 X Y SX SY δ heX heY).symm.trans hc
    exact (Option.some.inj heq) ▸ hX
   ·apply hW.location_mem e he c
    exact (W.z235 X Y SX SY δ heX heY).symm.trans hc
 ·intro c hc
  by_cases hcX:c= X
  ·subst c
   rw [W.z184 X Y SX SY δ hXY]
   linarith
  ·by_cases hcY:c= Y
   ·subst c
    rw [W.z164 X Y SX SY δ hXY]
    linarith
   ·rw [W.z196 X Y SX SY δ c hcX hcY]
    exact hW.z43 c hc
 ·rw [W.z1334 X Y SX SY δ hX hY,
   W.z677 X Y SX SY δ hSX hSY]
  exact hW.fluid_sum_eq
noncomputable def exchange (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):z1 Id C:=
 (W.z53 X Y SX SY δ).z136 v
@[simp] theorem z1761 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):(W.exchange v X Y SX SY δ).z0= W.z0:=rfl
@[simp] theorem z1830 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):(W.exchange v X Y SX SY δ).live= W.live:=rfl
@[simp] theorem z655 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.exchange v X Y SX SY δ).location=(W.z53 X Y SX SY δ).location:=rfl
@[simp] theorem z111 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).solids c=(W.z53 X Y SX SY δ).solids c:=rfl
@[simp] theorem z163 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).fluid c=(W.z53 X Y SX SY δ).fluid c:=rfl
@[simp] theorem z254 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).z3 v c=
   (W.z53 X Y SX SY δ).z3 v c:=rfl
theorem z239 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y)
  (hfundX:δ≤ W.fluid X) (hfundY:-δ≤ W.fluid Y) :
  (W.exchange v X Y SX SY δ).z6 v:=by
 constructor
 ·exact (z660 _ _).mpr
   (W.z1478 v X Y SX SY δ hW.1 hX hY hXY hSX hSY hfundX hfundY)
 ·apply z644
  intro c hc
  exact (hW.2 c hc).1
theorem z215 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.exchange v X Y SX SY δ).registry= W.registry:=
 W.z677 X Y SX SY δ hSX hSY
theorem z567 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (S:Finset Id)
  (hS:W.z49 S):(W.exchange v X Y SX SY δ).z49 S:=by
 intro e he
 obtain ⟨hlive,c,hc⟩:=hS e he
 refine ⟨hlive,?_⟩
 by_cases heX:e∈SX
 ·exact ⟨Y,W.z776 X Y SX SY δ heX⟩
 ·by_cases heY:e∈SY
  ·exact ⟨X,W.z656 X Y SX SY δ heX heY⟩
  ·exact ⟨c,(W.z235 X Y SX SY δ heX heY).trans hc⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
def z44 (S:Finset Id) (v:Id→ ℝ) (first:Id):Prop:=
 first∈S∧IsPebble v first∧
  ∀ e∈S,IsPebble v e→ z86 v first e
theorem z126 (S:Finset Id) (v:Id→ ℝ) {a:Id}
  (ha:a∈S) (hpa:IsPebble v a):∃ first,z44 S v first:=by
 classical
 have haL:a∈z4 v (S.filter (IsPebble v)).toList:=by simp [ha,hpa]
 obtain ⟨first,tail,hL⟩:=List.exists_cons_of_ne_nil (List.ne_nil_of_mem haL)
 have hfL:first∈z4 v (S.filter (IsPebble v)).toList:=by
  rw [hL]
  exact List.mem_cons_self
 have hf:first∈S∧IsPebble v first:=by simpa using! hfL
 refine ⟨first,hf.1,hf.2,?_⟩
 intro e he hp
 have heL:e∈z4 v (S.filter (IsPebble v)).toList:=by simp [he,hp]
 have hs:=z155 v (S.filter (IsPebble v)).toList
 rw [hL] at hs heL
 rcases List.mem_cons.mp heL with rfl | heT
 ·exact Or.inr ⟨rfl,le_rfl⟩
 ·exact (List.pairwise_cons.mp hs).1 e heT
theorem z44.value_le {S:Finset Id} {v:Id→ ℝ} {first e:Id}
  (hf:z44 S v first) (he:e∈S) (hp:IsPebble v e) :
  v e≤ v first:=z244 (hf.2.2 e he hp)
theorem z44.unique {S:Finset Id} {v:Id→ ℝ} {a b:Id}
  (ha:z44 S v a) (hb:z44 S v b):a= b:=by
 have hab:=ha.2.2 b hb.1 hb.2.1
 have hba:=hb.2.2 a ha.1 ha.2.1
 have hv:=le_antisymm (z244 hba) (z244 hab)
 exact le_antisymm ((z447 v a b hv).mp hab)
  ((z447 v b a hv.symm).mp hba)
structure z98 (S:Finset Id) (fluid:ℝ) (v:Id→ ℝ) (τ:ℝ) where
 isolated:Finset Id
 z179:isolated⊆S
 isolatedFluid:ℝ
 otherFluid:ℝ
 isolatedFluid_nonneg:0≤ isolatedFluid
 otherFluid_nonneg:0≤ otherFluid
 fluid_eq:isolatedFluid+otherFluid= fluid
 isolatedValue:τ≤ isolatedFluid+∑ e∈isolated,v e
 otherValue:τ≤ otherFluid+∑ e∈S \ isolated,v e
 pebble_separation:∀ first,z44 S v first→ first∈isolated∧
  ∀ e∈S,IsPebble v e→ e≠first→ e∉isolated
structure z148 (S:Finset Id) (fluid:ℝ) (v:Id→ ℝ) (τ:ℝ) where
 first:Id
 first_rank:z44 S v first
 nonpebbles:Finset Id
 nonpebbles_subset:nonpebbles⊆S
 nonpebbles_not_pebble:∀ e∈nonpebbles,¬ IsPebble v e
 isolatedFluid:ℝ
 otherFluid:ℝ
 isolatedFluid_nonneg:0≤ isolatedFluid
 otherFluid_nonneg:0≤ otherFluid
 fluid_eq:isolatedFluid+otherFluid= fluid
 isolatedValue:τ≤ isolatedFluid+(∑ e∈nonpebbles,v e)+v first
 otherValue:τ≤ otherFluid+((∑ e∈S,v e) - (∑ e∈nonpebbles,v e) - v first)
namespace z148
variable {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
def isolated (p:z148 S fluid v τ):Finset Id:=insert p.first p.nonpebbles
def other (p:z148 S fluid v τ):Finset Id:=S \ p.isolated
theorem z1332 (p:z148 S fluid v τ) :
  p.first∉p.nonpebbles:=fun h => p.nonpebbles_not_pebble _ h p.first_rank.2.1
theorem z179 (p:z148 S fluid v τ):p.isolated⊆S:=by
 exact Finset.insert_subset p.first_rank.1 p.nonpebbles_subset
theorem z1331 (p:z148 S fluid v τ):p.first∈p.isolated:=by
 simp [isolated]
theorem z1530 (p:z148 S fluid v τ) {e:Id}
  (hp:IsPebble v e):e∈p.isolated↔ e= p.first:=by
 simp only [isolated,Finset.mem_insert]
 exact or_iff_left (fun h => p.nonpebbles_not_pebble _ h hp)
theorem z1117 (p:z148 S fluid v τ) :
  (∑ e∈p.isolated,v e)=(∑ e∈p.nonpebbles,v e)+v p.first:=by
 rw [isolated,Finset.sum_insert p.z1332,add_comm]
theorem z1696 (p:z148 S fluid v τ) :
  (∑ e∈p.other,v e)=(∑ e∈S,v e) - (∑ e∈p.nonpebbles,v e) - v p.first:=by
 have h:=Finset.sum_sdiff p.z179 (f:=v)
 rw [p.z1117] at h
 change (∑ e∈S \ p.isolated,v e)=_
 linarith
theorem z1037 (p:z148 S fluid v τ) :
  τ≤ p.isolatedFluid+(∑ e∈p.isolated,v e)∧
  τ≤ p.otherFluid+(∑ e∈p.other,v e):=by
 rw [p.z1117,p.z1696]
 exact ⟨by simpa only [add_assoc] using! p.isolatedValue,p.otherValue⟩
def toWhole (p:z148 S fluid v τ):z98 S fluid v τ where
 isolated:=p.isolated
 z179:=p.z179
 isolatedFluid:=p.isolatedFluid
 otherFluid:=p.otherFluid
 isolatedFluid_nonneg:=p.isolatedFluid_nonneg
 otherFluid_nonneg:=p.otherFluid_nonneg
 fluid_eq:=p.fluid_eq
 isolatedValue:=p.z1037.1
 otherValue:=p.z1037.2
 pebble_separation:=by
  intro first hf
  have heq:=hf.unique p.first_rank
  subst first
  refine ⟨p.z1331,?_⟩
  intro e _ hp hne he
  exact hne ((p.z1530 hp).mp he)
end z148
def z20 [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (τ:ℝ):Prop:=Nonempty (z98 (W.solids c) (W.fluid c) v τ)
theorem z98.canonical {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
  (p:z98 S fluid v τ) {a:Id} (ha:a∈S) (hpa:IsPebble v a) :
  ∃ q:z148 S fluid v τ,q.isolated= p.isolated:=by
 obtain ⟨first,hf⟩:=z126 S v ha hpa
 obtain ⟨hfi,hother⟩:=p.pebble_separation first hf
 have hsum:=Finset.sum_erase_add p.isolated v hfi
 have htotal:=Finset.sum_sdiff p.z179 (f:=v)
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.isolated.erase first
      nonpebbles_subset:=fun _ h => p.z179 (Finset.mem_of_mem_erase h)
      nonpebbles_not_pebble:=?_
      isolatedFluid:=p.isolatedFluid
      otherFluid:=p.otherFluid
      isolatedFluid_nonneg:=p.isolatedFluid_nonneg
      otherFluid_nonneg:=p.otherFluid_nonneg
      fluid_eq:=p.fluid_eq
      isolatedValue:=by linarith [p.isolatedValue]
      otherValue:=by linarith [p.otherValue] },?_⟩
 ·intro e he hp
  obtain ⟨hne,heI⟩:=Finset.mem_erase.mp he
  exact hother e (p.z179 heI) hp hne heI
 ·exact Finset.insert_erase hfi
def z251 (S:Finset Id) (a b:Id):Finset Id:=insert b (S.erase a)
theorem z1120 (S:Finset Id) (v:Id→ ℝ) {a b:Id}
  (ha:a∈S) (hb:b∉S) :
  (∑ e∈z251 S a b,v e)=(∑ e∈S,v e) - v a+v b:=by
 have hbe:b∉S.erase a:=fun h => hb (Finset.mem_of_mem_erase h)
 rw [z251,Finset.sum_insert hbe]
 have h:=Finset.sum_erase_add S v ha
 linarith
theorem z1328 {S:Finset Id} {v:Id→ ℝ} {a b first next:Id}
  (hf:z44 S v first) (hn:z44 (z251 S a b) v next)
  (ha:a∈S) (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b) :
  0≤ v next - v first∧v next - v first≤ v b - v a:=by
 have ha_le:=hf.value_le ha hpa
 have hb_le:=hn.value_le (Finset.mem_insert_self _ _) hpb
 have hf_le:v first≤ v next:=by
  by_cases hfa:first= a
  ·simpa only [hfa] using! le_trans hab hb_le
  ·exact hn.value_le (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfa,hf.1⟩)) hf.2.1
 refine ⟨sub_nonneg.mpr hf_le,?_⟩
 rcases Finset.mem_insert.mp hn.1 with hnb | hnS
 ·rw [hnb]
  linarith
 ·have hn_le:=hf.value_le (Finset.mem_of_mem_erase hnS) hn.2.1
  linarith
namespace z148
variable {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
private theorem z1016 (p:z148 S fluid v τ)
  {a b:Id} (hpa:IsPebble v a):p.nonpebbles⊆z251 S a b:=by
 intro e he
 apply Finset.mem_insert_of_mem
 refine Finset.mem_erase.mpr ⟨?_,p.nonpebbles_subset he⟩
 rintro rfl
 exact p.nonpebbles_not_pebble _ he hpa
theorem z1617 (p:z148 S fluid v τ) {a b:Id}
  (ha:a∈S) (hb:b∉S) (hpa:IsPebble v a) (hpb:IsPebble v b)
  (hab:v a≤ v b) (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 (z251 S a b) (fluid+extra0+extra1) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 obtain ⟨first,hf⟩:=z126 (z251 S a b) v
  (Finset.mem_insert_self _ _) hpb
 obtain ⟨hd0,hd1⟩:=z1328 p.first_rank hf ha hpa hpb hab
 have hsum:=z1120 S v ha hb
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.nonpebbles
      nonpebbles_subset:=p.z1016 hpa
      nonpebbles_not_pebble:=p.nonpebbles_not_pebble
      isolatedFluid:=p.isolatedFluid+extra0
      otherFluid:=p.otherFluid+extra1
      isolatedFluid_nonneg:=add_nonneg p.isolatedFluid_nonneg he0
      otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg he1
      fluid_eq:=by linarith [p.fluid_eq]
      isolatedValue:=by linarith [p.isolatedValue]
      otherValue:=by linarith [p.otherValue] },rfl⟩
end z148
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
variable [DecidableEq C]
theorem z584 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} (δ:ℝ) (hXY:X≠Y)
  (ha:a∈W.solids Y) (hb:b∈W.solids X) :
  (W.exchange v X Y {b} {a} δ).solids Y= z251 (W.solids Y) a b:=by
 rw [z111,W.z204 X Y {b} {a} δ hXY
  (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_subset_iff.mpr ha)]
 simp [z251,Finset.sdiff_singleton_eq_erase]
theorem z998 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) {a b e:Id} (δ:ℝ) (ha:IsPebble v a) (hb:IsPebble v b)
  (he:¬ IsPebble v e) :
  (W.exchange v X Y {b} {a} δ).location e= W.location e:=by
 have hneA:e≠a:=fun h => he (h ▸ ha)
 have hneB:e≠b:=fun h => he (h ▸ hb)
 rw [z655]
 exact W.z235 X Y {b} {a} δ
  (by simpa using! hneB) (by simpa using! hneA)
theorem z148.z738 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (p:z148 (W.solids Y) (W.fluid Y) v τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b)
  (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 ((W.exchange v X Y {b} {a} (extra0+extra1)).solids Y)
    ((W.exchange v X Y {b} {a} (extra0+extra1)).fluid Y) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 have hbY:b∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hb h
 have hsol:=W.z584 v (extra0+extra1) hXY ha hb
 have hfluid:(W.exchange v X Y {b} {a} (extra0+extra1)).fluid Y=
   W.fluid Y+extra0+extra1:=by
  rw [z163,z164 _ _ _ _ _ _ hXY]
  ring
 rw [hsol,hfluid]
 exact p.z1617 ha hbY hpa hpb hab extra0 extra1 he0 he1
theorem z1354 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (hp:W.z20 v Y τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b) :
  (W.exchange v X Y {b} {a} 0).z20 v Y τ:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.canonical ha hpa
 obtain ⟨q',_⟩:=q.z738 W v hXY ha hb hpa hpb hab 0 0 le_rfl le_rfl
 exact ⟨by simpa using! q'.toWhole⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
def IsIce (v:Id→ ℝ) (e:Id):Prop:=(4/27:ℝ)≤ v e∧v e < 2/9
noncomputable def liveIce (W:z1 Id C) (v:Id→ ℝ):Finset Id:=by
 classical
 exact W.live.filter (IsIce v)
noncomputable def ice (W:z1 Id C) (v:Id→ ℝ) (c:C):Finset Id:=by
 classical
 exact (W.solids c).filter (IsIce v)
def z56 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c
def IceSolid (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,IsIce v e→ ∃ c,W.location e= some c
def z48 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,v e < (4/27:ℝ)→ W.location e= none
structure RegularCore (W:z1 Id C) (v:Id→ ℝ):Prop where
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 representation:W.z25 v
structure z433 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 water_lt:W.z18 v < 1/9
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 count:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 entry_lt:∀ c∈W.z0,∀ a∈W.deficits c,a < (2/27:ℝ)
structure z260 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 water_lt:W.z18 v < 4/27
 z242:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c=2∨W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
structure z598 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 clean:W.Clean v
 water_lt:W.z18 v < 2/9
inductive z125 where
 | z87
 | z82
 | z59
def z58 (W:z1 Id C) (v:Id→ ℝ):z125→ Prop
 | .z87 => W.z433 v
 | .z82 => W.z260 v
 | .z59 => W.z598 v
structure PreCritical (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 ice_nonempty:(W.liveIce v).Nonempty
 z33:W.z56 v
 ice_solid:W.IceSolid v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
structure Critical (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  : Prop extends W.PreCritical v k where
 largest_lt:z10 W.live.toList v 0 < (1/3:ℝ)
 ice_three:∀ c∈W.z0,(W.ice v c).Nonempty→ W.z2 v c=3
theorem z345 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (τ:ℝ) (hp:W.z20 v c τ):2*τ≤ W.z3 v c:=by
 obtain ⟨p⟩:=hp
 have hs:=Finset.sum_sdiff (f:=v) p.z179
 have h0:=p.isolatedValue
 have h1:=p.otherValue
 have hf:=p.fluid_eq
 unfold z3
 linarith
omit [LinearOrder Id] in
theorem z296 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):(W.deficits c)≠[]:=by
 intro he
 have hs:=(hW.2 c hc).2
 rw [he,List.sum_nil] at hs
 have hh:=(z71 _).mp hs.symm
 linarith
theorem z58.wlc (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (h:W.z58 v kind):W.WLC v:=by
 intro c hc
 cases kind with
 | z87 =>
  have hwater:=h.water_lt
  by_cases hd:W.z3 v c < 1
  ·have hp:=W.z345 v c (4/9) (h.protection c hc hd)
   linarith
  ·have hv:=le_of_not_gt hd
   linarith
 | z82 =>
  have hwater:=h.water_lt
  by_cases hd:W.z3 v c < 1
  ·have hp:=h.value_gt c hc hd
   linarith
  ·have hv:=le_of_not_gt hd
   linarith
 | z59 =>
  have hwater:=h.water_lt
  have hv:=h.clean c hc
  linarith
theorem z58.z193 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (h:W.z58 v kind) (c:C) (hc:c∈W.z0) :
  (8/9:ℝ)≤ W.z3 v c:=by
 by_cases hd:W.z3 v c < 1
 ·cases kind with
  | z87 =>
   have hh:=W.z345 v c (4/9) (h.protection c hc hd)
   linarith
  | z82 => have hh:=h.value_gt c hc hd; linarith
  | z59 => have hh:=h.clean c hc; linarith
 ·linarith
def z98.addFluid {S:Finset Id} {f τ:ℝ} {v:Id→ ℝ}
  (p:z98 S f v τ) (d:ℝ) (hd:0≤ d) :
  z98 S (f+d) v τ:=
 { p with
  otherFluid:=p.otherFluid+d
  otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg hd
  fluid_eq:=by linarith [p.fluid_eq]
  otherValue:=by linarith [p.otherValue] }
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z72 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (q t:Id):z1 Id C:=
 match W.location t with
 | none => W
 | some Y => if Y= C₀ then W else W.exchange v C₀ Y {q} {t} 0
noncomputable def gather (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ z1 Id C
 | [] => W
 | p ::ps => (W.gather v C₀ ps).z72 v C₀ p.1 p.2
@[simp] theorem z773 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (q t:Id) :
  (W.z72 v C₀ q t).live= W.live:=by
 unfold z72
 split
 ·rfl
 ·split <;> rfl
@[simp] theorem z719 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id):(W.z72 v C₀ q t).z0= W.z0:=by
 unfold z72
 split
 ·rfl
 ·split <;> rfl
theorem z1010 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (S:Finset Id) (hS:W.z49 S) :
  (W.z72 v C₀ q t).z49 S:=by
 unfold z72
 split
 ·exact hS
 ·split
  ·exact hS
  ·exact W.z567 v _ _ _ _ _ S hS
theorem z942 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t e:Id) (he:e∈W.solids C₀) (hne:e≠q) :
  e∈(W.z72 v C₀ q t).solids C₀:=by
 obtain ⟨hlive,hloc⟩:=(z8 W C₀ e).mp he
 unfold z72
 split
 ·exact (z8 _ _ _).mpr ⟨hlive,hloc⟩
 ·split
  ·exact (z8 _ _ _).mpr ⟨hlive,hloc⟩
  ·apply (z8 _ _ _).mpr
   refine ⟨hlive,?_⟩
   by_cases het:e= t
   ·subst e
    exact W.z656 _ _ _ _ 0
     (by simpa using! hne) (by simp)
   ·exact (W.z235 _ _ _ _ 0
     (by simpa using! hne) (by simpa using! het)).trans hloc
theorem z1345 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  t∈(W.z72 v C₀ q t).solids C₀:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·subst Y
  simpa [z72,hloc] using! (z8 W C₀ t).mpr ⟨hlive,hloc⟩
 ·have htq:t≠q:=by
   intro heq
   have hq':=(z8 W C₀ q).mp hq
   subst t
   exact hYC (Option.some.inj (hloc.symm.trans hq'.2))
  simp only [z72,hloc,if_neg hYC]
  apply (z8 _ _ _).mpr
  exact ⟨hlive,W.z656 _ _ _ _ 0
   (by simpa using! htq) (by simp)⟩
theorem z1733 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hW:W.z6 v) (hC:C₀∈W.z0)
  (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  (W.z72 v C₀ q t).z6 v:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 have hY:=hW.1.location_mem t hlive Y hloc
 by_cases hYC:Y= C₀
 ·simpa [z72,hloc,hYC] using! hW
 ·simp only [z72,hloc,if_neg hYC]
  exact W.z239 v C₀ Y {q} {t} 0 hW hC hY (Ne.symm hYC)
   (Finset.singleton_subset_iff.mpr hq)
   (Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩))
   (hW.1.z43 C₀ hC) (by simpa using! hW.1.z43 Y hY)
theorem z1054 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  (W.z72 v C₀ q t).registry= W.registry:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simp [z72,hloc,hYC]
 ·simp only [z72,hloc,if_neg hYC]
  exact W.z215 v C₀ Y {q} {t} 0
   (Finset.singleton_subset_iff.mpr hq)
   (Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩))
theorem z751 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t})
  (hgain:v t≤ v q) (c:C) (hc:c≠C₀) :
  W.z3 v c≤(W.z72 v C₀ q t).z3 v c:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simp [z72,hloc,hYC]
 ·simp only [z72,hloc,if_neg hYC,z254]
  have hSX:=Finset.singleton_subset_iff.mpr hq
  have hSY:=Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩)
  by_cases hcY:c= Y
  ·subst c
   rw [W.z262 v C₀ Y {q} {t} 0 (Ne.symm hYC) hSX hSY]
   simp only [Finset.sum_singleton]
   linarith
  ·rw [W.z255 v C₀ Y {q} {t} 0 c hc hcY hSX hSY]
@[simp] theorem z338 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):(W.gather v C₀ ps).live= W.live:=by
 induction ps with
 | nil => rfl
 | cons p ps ih => simpa only [gather,z773] using! ih
@[simp] theorem z718 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):(W.gather v C₀ ps).z0= W.z0:=by
 induction ps with
 | nil => rfl
 | cons p ps ih => simpa only [gather,z719] using! ih
theorem z509 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)) (S:Finset Id) (hS:W.z49 S) :
  (W.gather v C₀ ps).z49 S:=by
 induction ps with
 | nil => exact hS
 | cons p ps ih => exact z1010 _ _ _ _ _ _ ih
theorem z496 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)) (e:Id) (he:e∈W.solids C₀)
  (hne:∀ p∈ps,e≠p.1):e∈(W.gather v C₀ ps).solids C₀:=by
 induction ps with
 | nil => exact he
 | cons p ps ih =>
  exact z942 _ _ _ _ _ _
   (ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)))
   (hne p (List.mem_cons_self))
theorem z643 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (ps:List (Id × Id)) (hW:W.z6 v) (hC:C₀∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids C₀)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hgain:∀ p∈ps,v p.2≤ v p.1)
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2)) :
  (W.gather v C₀ ps).z6 v∧
   (W.gather v C₀ ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v C₀ ps).solids C₀)∧
   ∀ c,c≠C₀→ W.z3 v c≤(W.gather v C₀ ps).z3 v c:=by
 induction ps with
 | nil => exact ⟨hW,rfl,by simp,fun _ _ => le_rfl⟩
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  have hcarTail:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htargetTail:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hgainTail:=fun q hq => hgain q (List.mem_cons_of_mem _ hq)
  obtain ⟨hwf,hreg,hdone,hout⟩:=ih hcarTail htargetTail hgainTail htail
  have hc':C₀∈(W.gather v C₀ ps).z0:=by simpa using! hC
  have hpq:=W.z496 v C₀ ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have hpt:=W.z509 v C₀ ps {p.2} (htarget p List.mem_cons_self)
  refine ⟨z1733 _ _ _ _ _ hwf hc' hpq hpt,
   (z1054 _ _ _ _ _ hpq hpt).trans hreg,?_,?_⟩
  ·intro q hq
   rcases List.mem_cons.mp hq with rfl | hq
   ·exact z1345 _ _ _ _ _ hpq hpt
   ·exact z942 _ _ _ _ _ _ (hdone q hq) (hhead q hq).2.symm
  ·intro c hc
   exact (hout c hc).trans (z751 _ _ _ _ _ hpq hpt
    (hgain p List.mem_cons_self) c hc)
noncomputable def z750 (W:z1 Id C) (C₀:C) (t:Id):ℕ:=
 match W.location t with
 | none => 0
 | some Y => if Y= C₀ then 0 else 1
noncomputable def z362 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ ℕ
 | [] => 0
 | p ::ps => W.z362 v C₀ ps+(W.gather v C₀ ps).z750 C₀ p.2
omit [DecidableEq Id] in
theorem z1340 (W:z1 Id C) (C₀:C) (t:Id) :
  W.z750 C₀ t≤1:=by
 unfold z750
 split
 ·omega
 ·split <;> omega
theorem z1339 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):W.z362 v C₀ ps≤ ps.length:=by
 induction ps with
 | nil => simp [z362]
 | cons p ps ih =>
  have hcost:=(W.gather v C₀ ps).z1340 C₀ p.2
  simp only [z362,List.length_cons]
  omega
omit [DecidableEq C] in
theorem z140 [LinearOrder Id]
  (W:z1 Id C) (v:Id→ ℝ) (q t:Id)
  (hq:q∈W.live) (ht:t∈W.live)
  (hqt:(z4 v W.live.toList).idxOf q≤
   (z4 v W.live.toList).idxOf t):v t≤ v q:=by
 let ids:=z4 v W.live.toList
 have hqmem:q∈ids:=(z47 v _ q).mpr (Finset.mem_toList.mpr hq)
 have htmem:t∈ids:=(z47 v _ t).mpr (Finset.mem_toList.mpr ht)
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hrel:=(z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf q,List.idxOf_lt_length_of_mem hqmem⟩)
  (b:=⟨ids.idxOf t,List.idxOf_lt_length_of_mem htmem⟩) hqt
 simpa only [ids,List.idxOf_get] using! z244 hrel
theorem z752 [LinearOrder Id]
  (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (ps:List (Id × Id))
  (hW:W.z6 v) (hC:C₀∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids C₀)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hdom:∀ p∈ps,(z4 v W.live.toList).idxOf p.1≤
   (z4 v W.live.toList).idxOf p.2)
  (hmono:ps.Pairwise (fun p q =>
   (z4 v W.live.toList).idxOf p.1 < (z4 v W.live.toList).idxOf q.1∧
   (z4 v W.live.toList).idxOf p.2 < (z4 v W.live.toList).idxOf q.2)) :
  (W.gather v C₀ ps).z6 v∧
   (W.gather v C₀ ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v C₀ ps).solids C₀)∧
   (∀ c,c≠C₀→ W.z3 v c≤(W.gather v C₀ ps).z3 v c)∧
   W.z362 v C₀ ps≤ ps.length∧
   z4 v (W.gather v C₀ ps).live.toList= z4 v W.live.toList:=by
 have hgain:∀ p∈ps,v p.2≤ v p.1:=by
  intro p hp
  exact W.z140 v p.1 p.2 ((z8 _ _ _).mp (hcar p hp)).1
   (htarget p hp p.2 (by simp)).1 (hdom p hp)
 have hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2):=by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hm:=List.pairwise_iff_getElem.mp hmono i j hi hj hij
  have hd:=hdom ps[i] (List.getElem_mem hi)
  constructor
  ·intro heq
   rw [heq] at hm
   exact (lt_irrefl _ hm.1)
  ·intro heq
   rw [heq] at hd
   omega
 obtain ⟨hwf,hreg,hdone,hout⟩:=W.z643 v C₀ ps hW hC hcar htarget hgain hpairs
 exact ⟨hwf,hreg,hdone,hout,W.z1339 v C₀ ps,by rw [z338]⟩
theorem z495 {ι:Type*} [LinearOrder Id] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (ps:List (Id × Id))
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z7 v w i U):(W.gather v C₀ ps).z7 v w i U:=by
 simpa only [z7,z338] using! hW
end z1
def z75 {Id:Type*} (ids:List Id) (r k:ℕ) (hk:0 < k)
  (hlen:r*k+1≤ ids.length) (q:Fin (r+1)→ Fin (r*k+1)) :
  List (Id × Id):=
 List.ofFn (fun s =>
  (ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen),
   ids[r*(k - 1)+s.val]'(lt_of_lt_of_le (z238 hk r s) hlen)))
@[simp] theorem z1439 {Id:Type*} (ids:List Id) (r k:ℕ)
  (hk:0 < k) (hlen:r*k+1≤ ids.length) (q:Fin (r+1)→ Fin (r*k+1)) :
  (z75 ids r k hk hlen q).length= r+1:=by
 simp [z75]
theorem z375 {Id:Type*} [DecidableEq Id]
  (ids:List Id) (k:ℕ) (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ ids.length)
  (q:Fin (rule.level+1)→ Fin (rule.level*k+1)) :
  ((z75 ids rule.level k hk hlen q).map Prod.snd).toFinset=
   (z22 ids (z12 k rule)).toFinset:=by
 ext e
 simp only [List.mem_toFinset,z75,List.map_ofFn,List.mem_ofFn,
  Function.comp_apply,z249,z346 hk rule,
  List.mem_map,List.mem_range]
 constructor
 ·rintro ⟨s,hs⟩
  refine ⟨rule.level*(k - 1)+s.val,⟨s.val,s.isLt,rfl⟩,?_⟩
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le (z238 hk rule.level s) hlen),hs]
 ·rintro ⟨j,⟨s,hs,rfl⟩,hlookup⟩
  refine ⟨⟨s,hs⟩,?_⟩
  exact Option.some.inj ((List.getElem?_eq_getElem
   (lt_of_lt_of_le (z238 hk rule.level ⟨s,hs⟩) hlen)).symm.trans hlookup)
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z374 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k) (hW:W.z6 v) (hX:X∈W.z0)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)
   ∈ W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k - 1)+s.val)
  (hsolid:∀ j:Fin (r*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}) :
  let ps:=z75 (z4 v W.live.toList) r k hk hlen q
  (W.gather v X ps).z6 v∧(W.gather v X ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v X ps).solids X)∧
   (∀ c,c≠X→ W.z3 v c≤(W.gather v X ps).z3 v c)∧
   W.z362 v X ps≤ r+1∧
   z4 v (W.gather v X ps).live.toList= z4 v W.live.toList:=by
 have hn:=z38 v W.live.nodup_toList
 have hres:=W.z752 v X
  (z75 (z4 v W.live.toList) r k hk hlen q) hW hX
 simp only [z1439] at hres
 apply hres
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hcar s
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hsolid ⟨r*(k - 1)+s.val,z238 hk r s⟩
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  simpa only [hn.idxOf_getElem] using! hbound s
 ·apply List.pairwise_ofFn.mpr
  intro s t hst
  simp only [hn.idxOf_getElem]
  exact ⟨hmono hst,Nat.add_lt_add_left hst _⟩
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def z129 (W V:z1 Id C) (X:C):Prop:=
 W.z0= V.z0∧W.live= V.live∧W.location= V.location∧
  W.fluid= V.fluid∧∀ c,c≠X→ W.deficits c= V.deficits c
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.refl (W:z1 Id C) (X:C) :
  W.z129 W X:=⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.trans {W U V:z1 Id C} {X:C}
  (hWU:W.z129 U X) (hUV:U.z129 V X) :
  W.z129 V X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=hWU
 obtain ⟨hc',hl',ho',hf',hd'⟩:=hUV
 exact ⟨hc.trans hc',hl.trans hl',ho.trans ho',hf.trans hf',
  fun c hc => (hd c hc).trans (hd' c hc)⟩
omit [DecidableEq Id] in
theorem z129.solids {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (c:C):W.solids c= V.solids c:=by
 simp only [z1.solids,h.2.1,h.2.2.1]
omit [DecidableEq Id] in
theorem z129.z3 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (c:C) :
  W.z3 v c= V.z3 v c:=by
 rw [z1.z3,z1.z3,h.solids c,h.2.2.2.1]
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.z784 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) :
  W.z28 v↔ V.z28 v:=by
 obtain ⟨hc,hl,ho,hf,_⟩:=h
 constructor <;> intro hw
 ·exact ⟨by simpa only [hl] using! hw.value_nonneg,
   by simpa only [hc,hl,ho] using! hw.location_mem,
   by simpa only [hc,hf] using! hw.z43,
   by simpa only [registry,hc,hl,ho,hf] using! hw.fluid_sum_eq⟩
 ·exact ⟨by simpa only [hl] using! hw.value_nonneg,
   by simpa only [hc,hl,ho] using! hw.location_mem,
   by simpa only [hc,hf] using! hw.z43,
   by simpa only [registry,hc,hl,ho,hf] using! hw.fluid_sum_eq⟩
theorem z129.exchange {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.exchange v X Y SX SY δ).z129 (V.exchange v X Y SX SY δ) X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=h
 refine ⟨hc,hl,?_,?_,?_⟩
 ·simp only [z1.exchange,z136,z53,ho]
 ·simp only [z1.exchange,z136,z53,hf]
 ·intro c hcX
  simp only [z1.exchange,z136,z53,
   hd c hcX,z1.z3,z1.solids,hl,ho,hf] <;> rfl
theorem z129.z72 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (q t:Id) :
  (W.z72 v X q t).z129 (V.z72 v X q t) X:=by
 unfold z1.z72
 rw [← h.2.2.1]
 split
 ·exact h
 ·split
  ·exact h
  ·exact h.exchange v _ _ _ _
noncomputable def z363 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id):z1 Id C:=
 { W.z72 v X q t with
  deficits:=Function.update (W.z72 v X q t).deficits X (W.deficits X) }
theorem z1341 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) :
  (W.z72 v X q t).z129 (W.z363 v X q t) X:=by
 refine ⟨rfl,rfl,rfl,rfl,?_⟩
 intro c hc
 simp [z363,Function.update_of_ne hc] <;> rfl
noncomputable def z81 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  List (Id × Id)→ z1 Id C
 | [] => W
 | p ::ps => (W.z81 v X ps).z363 v X p.1 p.2
theorem z312 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)):(W.gather v X ps).z129 (W.z81 v X ps) X:=by
 induction ps with
 | nil => exact z129.refl W X
 | cons p ps ih =>
  exact (ih.z72 v p.1 p.2).trans (z1341 _ _ _ _ _)
theorem z129.z11 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 v X S route γ).z129
   (V.z11 v X S route γ) X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=h
 refine ⟨by simp [hc],
  by simp [hl],?_,?_,?_⟩
 ·simp only [z1.z11,z136,z115,ho]
 ·simp only [z1.z11,z136,z115,hf]
 ·intro c hcX
  simp only [z1.z11,z136,z115,
   hd c hcX,z1.z3,z1.solids,hl,ho,hf] <;> rfl
theorem z553 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  let checked:=(W.gather v X ps).z11 v X S route γ
  let source:=(W.z81 v X ps).z11 v X S route γ
  checked.z0= source.z0∧checked.live= source.live∧
   checked.location= source.location∧checked.fluid= source.fluid∧
   ∀ c∈checked.z0,checked.deficits c= source.deficits c:=by
 have h:=(W.z312 v X ps).z11 v S route γ
 exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
  fun c hc => h.2.2.2.2 c (Finset.mem_erase.mp hc).1⟩
theorem z554
  (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  ((W.gather v X ps).z11 v X S route γ).z6 v↔
   ((W.z81 v X ps).z11 v X S route γ).z6 v:=by
 have h:=(W.z312 v X ps).z11 v S route γ
 constructor
 ·intro hw
  refine ⟨(h.z784 v).mp hw.1,?_⟩
  intro c hc
  have hc':c∈((W.gather v X ps).z11 v X S route γ).z0:=by
   rw [h.1]; exact hc
  have hcX:c≠X:=(Finset.mem_erase.mp hc').1
  rw [← h.2.2.2.2 c hcX,← h.z3 v c]
  exact hw.2 c hc'
 ·intro hw
  refine ⟨(h.z784 v).mpr hw.1,?_⟩
  intro c hc
  have hc':c∈((W.z81 v X ps).z11 v X S route γ).z0:=by
   rw [← h.1]; exact hc
  have hcX:c≠X:=(Finset.mem_erase.mp hc).1
  rw [h.2.2.2.2 c hcX,h.z3 v c]
  exact hw.2 c hc'
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z843
  (W:z1 Id C) (v:Id→ ℝ) (X:C) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hvalid:W.z7 v w i U) (hX:X∈W.z0)
  (hlen:rule.level*k+1≤(z4 v W.live.toList).length)
  (q:Fin (rule.level+1)→ Fin (rule.level*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)
   ∈ W.solids X)
  (hbound:∀ s,(q s).val≤ rule.level*(k - 1)+s.val)
  (hsolid:∀ j:Fin (rule.level*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}) :
  let ps:=z75 (z4 v W.live.toList) rule.level k
   (by omega) hlen q
  let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
  let gathered:=W.z81 v X ps
  ∃ (route:Id→ C) (γ:C→ ℝ),
   let next:=gathered.z11 v X S route γ
   (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= gathered.fluid X∧
   next.z6 v∧next.z7 v w i nextU∧
   next.live= W.live \ S∧next.z0= W.z0.erase X∧
   next.z0.card+1= k∧next.registry= W.registry∧
   (∑ c∈next.z0,next.fluid c)=∑ c∈W.z0,W.fluid c∧
   (∀ c∈next.z0,W.z3 v c≤ next.z3 v c∧
    z141 (next.deficits c) (next.z3 v c))∧
   (∀ e∈gathered.solids X \ S,next.location e= some (route e))∧
   (∀ c∈next.z0,
    next.solids c=(gathered.solids c \ S) ∪
     ((gathered.solids X \ S).filter (fun e => route e= c))∧
    Disjoint (gathered.solids c \ S)
     ((gathered.solids X \ S).filter (fun e => route e= c)))∧
   (next.z5 v).card=(W.z5 v).card - (S.filter (IsPebble v)).card∧
   (k≤(W.z5 v).card→ k - 1≤(next.z5 v).card):=by
 classical
 let ps:=z75 (z4 v W.live.toList) rule.level k
  (by omega) hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let checkedGather:=W.gather v X ps
 let sourceGather:=W.z81 v X ps
 change ∃ (route:Id→ C) (γ:C→ ℝ),_
 obtain ⟨hGW,hGR,htargets,hgain,_,_⟩:=
  W.z374 v X rule.level k (by omega) hW hX hlen q hmono hcar hbound hsolid
 change checkedGather.z6 v at hGW
 change checkedGather.registry= W.registry at hGR
 have hGX:X∈checkedGather.z0:=by simpa [checkedGather] using! hX
 have hGcard:2≤ checkedGather.z0.card:=by simpa [checkedGather,hcard] using! hk
 have hGS:S⊆checkedGather.solids X:=by
  intro e he
  have ht:e∈(ps.map Prod.snd).toFinset:=by
   simpa only [ps,z375] using! he
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hSlive:S⊆W.live:=by
  intro e he
  simpa using! z373 _ _ (List.mem_toFinset.mp he)
 have hGvalid:checkedGather.z7 v w i U:=W.z495 v X ps w i U hvalid
 have cert:z83 (z17 U)
   (z4 v checkedGather.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [checkedGather,z338,hranks,S] using!
   z418 U (z4 v W.live.toList) k (by omega) rule
    (z38 v W.live.nodup_toList) hlen
 obtain ⟨route,γ,hroute,hγ,hsum⟩:=
  checkedGather.z234 v X hGW.1 hGX hGcard
 let checked:=checkedGather.z11 v X S route γ
 let source:=sourceGather.z11 v X S route γ
 have hCW:checked.z6 v:=
  checkedGather.z214 v X S route γ hGW hGX hGS
   (fun e _ => hroute e) (fun c _ => hγ c) hsum
 have hCV:checked.z7 v w i nextU:=
  checkedGather.z117 v X S route γ step i ho hn hGvalid cert
 have hag:=(W.z312 v X ps).z11 v S route γ
 change checked.z129 source X at hag
 have hSG:=W.z312 v X ps
 change checkedGather.z129 sourceGather X at hSG
 have hSW:source.z6 v:=
  (W.z554 v X ps S route γ).mp hCW
 have hSV:source.z7 v w i nextU:=by
  simpa only [z7,hag.2.1] using! hCV
 have hLive:source.live= W.live \ S:=by
  rw [← hag.2.1]
  simp [checked,checkedGather]
 have hContainers:source.z0= W.z0.erase X:=by
  rw [← hag.1]
  simp [checked,checkedGather]
 have hRegistry:source.registry= W.registry:=by
  rw [registry,← hag.2.1,← hag.2.2.1]
  exact (checkedGather.z119 v X S route γ
   (checkedGather.z190 S X hGS)).trans hGR
 refine ⟨route,γ,?_,hγ,?_,hSW,hSV,hLive,hContainers,?_,hRegistry,?_,?_,?_,?_,?_,?_⟩
 ·simpa [checkedGather] using! hroute
 ·simpa only [checkedGather,z718,hSG.2.2.2.1] using! hsum
 ·rw [hContainers,Finset.card_erase_add_one hX,hcard]
 ·rw [hSW.1.fluid_sum_eq,hRegistry,← hW.1.fluid_sum_eq]
 ·intro c hc
  have hc':c∈checkedGather.z0.erase X:=by
   have hcW:c∈W.z0.erase X:=by rwa [hContainers] at hc
   simpa [checkedGather] using! hcW
  refine ⟨?_,hSW.2 c hc⟩
  rw [← hag.z3 v c]
  exact (hgain c (Finset.mem_erase.mp hc').1).trans
   (checkedGather.z280 v X S route γ c hGW.1 hGS hc' (hγ c))
 ·intro e he
  exact sourceGather.z999 X S route γ
   ((sourceGather.z8 X e).mp (Finset.mem_sdiff.mp he).1).2
 ·intro c hc
  exact ⟨sourceGather.z186 X S route γ hc,
   sourceGather.z925 X S route hc⟩
 ·exact W.z506 source v S hSlive hLive
 ·intro hP
  exact W.z1579 source v (by omega) rule
   (by simpa using! hlen) hP hLive
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def water (W:z1 Id C) (v:Id→ ℝ) (c:C):ℝ:=by
 classical
 exact W.fluid c+∑ e∈(W.solids c).filter (fun e => ¬ IsPebble v e),v e
def z176 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∃ c∈W.z0,W.z3 v c < 1
def z355 (W:z1 Id C) (v:Id→ ℝ) (q:Id):Prop:=
 q∈W.z5 v∧∀ e∈W.z5 v,v q≤ v e
structure z57 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 all_solid:W.z49 W.live
 actual:W.z171 v
 reservoir:∀ c∈W.z0,W.z3 v c < 1→
  ((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c
 capacity:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 pebbles_ge:W.z176 v→ k≤(W.z5 v).card
 minimum:W.z176 v→ ∃ q,W.z355 v q∧
  ∀ c∈W.z0,∀ δ∈W.deficits c,δ < v q - (2/9+W.z18 v)
 entry_absolute:∀ c∈W.z0,∀ δ∈W.deficits c,δ < 1/6 - W.z18 v
end z1
namespace z1
variable {ι:Type*} {m:ℕ} [Fintype ι] [DecidableEq ι]
noncomputable def z665 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m):ι:=
 Classical.choose (hP.mem_biUnion g (Finset.mem_univ g))
noncomputable def z266 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P):z1 (Fin m) ι where
 z0:=Finset.univ
 live:=Finset.univ
 location g:=some (z665 P hP g)
 fluid _:=0
 deficits _:=[]
omit [DecidableEq ι] in
theorem z1026 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m):g∈P (z665 P hP g):=
 Classical.choose_spec (hP.mem_biUnion g (Finset.mem_univ g))
theorem z1504 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m) (c:ι) :
  z665 P hP g= c↔ g∈P c:=by
 constructor
 ·intro h
  simpa [h] using! z1026 P hP g
 ·intro hg
  by_contra hne
  exact Finset.disjoint_left.mp (hP.disjoint _ _ hne) (z1026 P hP g) hg
@[simp] theorem z1628 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (c:ι) :
  (z266 P hP).solids c= P c:=by
 ext g
 simp [z8,z266,z1504]
omit [DecidableEq ι] in
@[simp] theorem z1880 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) :
  (z266 P hP).registry=∅:=by
 simp [registry,z266]
@[simp] theorem z1218 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (v:Fin m→ ℝ) (c:ι) :
  (z266 P hP).z3 v c=∑ g∈P c,v g:=by
 rw [z3,z1628]
 exact zero_add _
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z95 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):z1 Id C:=
 { W.z106 S (fun _ => X) with
  fluid:=fun c => W.fluid c - if c= X then ∑ e∈S,v e else 0 }
@[simp] theorem z1764 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):(W.z95 v X S).z0= W.z0:=rfl
@[simp] theorem z1780 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):(W.z95 v X S).deficits= W.deficits:=rfl
theorem z339 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) :
  (W.z95 v X S).live= W.live:=by
 exact W.z565 S (fun _ => X)
  (fun e he => ((W.z54 e).mp (hS he)).1)
@[simp] theorem z521 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) :
  (W.z95 v X S).registry= W.registry \ S:=
 W.z678 S (fun _ => X)
omit [DecidableEq Id] in
theorem z397 (W:z1 Id C) (c:C) :
  Disjoint (W.solids c) W.registry:=by
 apply Finset.disjoint_left.mpr
 intro e he hs
 have h1:=((W.z8 c e).mp he).2
 have h2:=((W.z54 e).mp hs).2
 rw [h2] at h1
 contradiction
theorem z422 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) (c:C) :
  (W.z95 v X S).solids c= W.solids c ∪ if c= X then S else ∅:=by
 ext e
 by_cases he:e∈S
 ·have hl:=((W.z54 e).mp (hS he)).1
  have hn:=((W.z54 e).mp (hS he)).2
  by_cases hc:c= X <;> simp [z95,z106,z8,he,hl,hn,hc]
  exact Ne.symm hc
 ·by_cases hc:c= X <;> simp [z95,z106,z8,he,hc]
theorem z717 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) (c:C) :
  (W.z95 v X S).z3 v c= W.z3 v c:=by
 unfold z3
 rw [W.z422 v X S hS c]
 have hd:Disjoint (W.solids c) S:=(W.z397 c).mono_right hS
 by_cases hc:c= X
 ·subst c
  simp only [ite_true,Finset.sum_union hd]
  simp only [z95,ite_true]
  ring
 ·simp [hc,z95]
theorem z532 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hW:W.z6 v) (hX:X∈W.z0)
  (hS:S⊆W.registry) (hfund:(∑ e∈S,v e)≤ W.fluid X) :
  (W.z95 v X S).z6 v:=by
 have hlive:=W.z339 v X S hS
 refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
 ·simpa only [hlive] using! hW.1.value_nonneg
 ·intro e he c hc
  rw [hlive] at he
  by_cases hs:e∈S
  ·have heq:c= X:=by
    simpa [z95,z106,hs] using! hc.symm
   simpa [heq] using! hX
  ·exact hW.1.location_mem e he c (by simpa [z95,z106,hs] using! hc)
 ·intro c hc
  change 0≤ W.fluid c - if c= X then ∑ e∈S,v e else 0
  by_cases he:c= X
  ·subst c; simpa using! sub_nonneg.mpr hfund
  ·simpa [he] using! hW.1.z43 c hc
 ·rw [W.z521 v X S]
  change (∑ c∈W.z0,(W.fluid c - if c= X then ∑ e∈S,v e else 0))=_
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq' W.z0 X,if_pos hX,
   hW.1.fluid_sum_eq]
  have hs:=Finset.sum_sdiff (f:=v) hS
  linarith
 ·intro c hc
  rw [W.z717 v X S hS c]
  exact hW.2 c hc
noncomputable def z92 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id):z1 Id C:=
 { W with
  location:=fun e => if e∈S then none else W.location e
  fluid:=fun c => W.fluid c+∑ e∈S ∩ W.solids c,v e }
@[simp] theorem z1763 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).z0= W.z0:=rfl
@[simp] theorem z1832 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).live= W.live:=rfl
@[simp] theorem z1778 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).deficits= W.deficits:=rfl
theorem z525 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) (c:C) :
  (W.z92 v S).solids c= W.solids c \ S:=by
 ext e
 by_cases he:e∈S <;> simp [z8,z92,he]
theorem z348 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id)
  (hS:S⊆W.live):(W.z92 v S).registry= W.registry ∪ S:=by
 ext e
 by_cases he:e∈S
 ·simp [z54,z92,he,hS he]
 ·simp [z54,z92,he]
theorem z241 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (c:C):(W.z92 v S).z3 v c= W.z3 v c:=by
 rw [z3,z525]
 change (W.fluid c+∑ e∈S ∩ W.solids c,v e)+∑ e∈W.solids c \ S,v e=_
 have hh:=Finset.sum_sdiff (f:=v) (show S ∩ W.solids c⊆W.solids c from Finset.inter_subset_right)
 have he:W.solids c \ (S ∩ W.solids c)= W.solids c \ S:=by ext e; simp
 rw [he] at hh
 unfold z3
 linarith
private theorem z1336 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (S:Finset Id) (hS:S⊆W.live) :
  W.z0.biUnion (fun c => S ∩ W.solids c)= S \ W.registry:=by
 ext e
 simp only [Finset.mem_biUnion,Finset.mem_inter,Finset.mem_sdiff]
 constructor
 ·rintro ⟨c,_,he,hc⟩
  exact ⟨he,fun hr => Finset.disjoint_left.mp (W.z397 c) hc hr⟩
 ·rintro ⟨he,hreg⟩
  cases hloc:W.location e with
  | none => exact False.elim (hreg ((W.z54 e).mpr ⟨hS he,hloc⟩))
  | some c => exact ⟨c,hW.location_mem e (hS he) c hloc,he,
    (W.z8 c e).mpr ⟨hS he,hloc⟩⟩
theorem z1479 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hW:W.z28 v) (hS:S⊆W.live) :
  (W.z92 v S).z28 v:=by
 refine ⟨hW.value_nonneg,?_,?_,?_⟩
 ·intro e he c hc
  have hn:e∉S:=by intro hs; simp [z92,hs] at hc
  exact hW.location_mem e he c (by simpa [z92,hn] using! hc)
 ·intro c hc
  exact add_nonneg (hW.z43 c hc) (Finset.sum_nonneg fun e he =>
   hW.value_nonneg e ((W.z8 c e).mp (Finset.mem_inter.mp he).2).1)
 ·rw [z348 W v S hS]
  change (∑ c∈W.z0,(W.fluid c+∑ e∈S ∩ W.solids c,v e))=_
  rw [Finset.sum_add_distrib,hW.fluid_sum_eq]
  have hsum:(∑ c∈W.z0,∑ e∈S ∩ W.solids c,v e)=∑ e∈S \ W.registry,v e:=by
   rw [← z1336 W v hW S hS,Finset.sum_biUnion]
   intro c _ d _ hcd
   exact (W.z35 hcd).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd:Disjoint W.registry (S \ W.registry):=Finset.disjoint_left.mpr
   (fun e he hf => (Finset.mem_sdiff.mp hf).2 he)
  rw [hsum,← Finset.sum_union hd]
  congr 1
  ext e
  simp
theorem z304 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hW:W.z6 v) (hS:S⊆W.live) :
  (W.z92 v S).z6 v:=by
 refine ⟨W.z1479 v S hW.1 hS,?_⟩
 intro c hc
 rw [z241]
 exact hW.2 c hc
theorem z669 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hS:∀ e∈S,¬ IsPebble v e) (c:C) :
  (W.z92 v S).pebbles v c= W.pebbles v c:=by
 ext e
 simp only [z16,z525,Finset.mem_sdiff]
 constructor
 ·exact fun h => ⟨h.1.1,h.2⟩
 ·exact fun h => ⟨⟨h.1,fun hs => hS e hs h.2⟩,h.2⟩
theorem z516 (W:z1 Id C) (v:Id→ ℝ)
  (hsolid:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c) :
  (W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))).z25 v:=by
 classical
 intro e he
 change e∈W.live at he
 by_cases hp:IsPebble v e
 ·simpa [z92,hp] using! hsolid e he hp
 ·simp [z92,he,hp]
theorem z884 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card≤(W.z5 v).card)
  {Z:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2) :
  ∃ Y∈W.z0,Y≠Z∧3≤ W.z2 v Y:=by
 classical
 by_contra h
 have hle:∀ Y∈W.z0,W.z2 v Y≤2:=by
  intro Y hY
  by_cases hYZ:Y= Z
  ·subst Y; omega
  ·by_contra hn
   exact h ⟨Y,hY,hYZ,by omega⟩
 have hsum:(∑ Y∈W.z0,W.z2 v Y) <
   ∑ _Y∈W.z0,2:=
  Finset.sum_lt_sum hle ⟨Z,hZ,hshort⟩
 rw [W.z353 v hW hrep] at hsum
 have hlt:(W.z5 v).card < 2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hsum
 exact not_lt_of_ge hP hlt
omit [DecidableEq Id] in
theorem z543 (W:z1 Id C) (v:Id→ ℝ)
  {Y:C} (hY:3≤ W.z2 v Y) :
  ∃ q∈W.pebbles v Y,∀ e∈W.pebbles v Y,v q≤ v e:=by
 classical
 apply Finset.exists_min_image
 exact Finset.card_pos.mp (by change 0 < W.z2 v Y; omega)
omit [DecidableEq Id] in
theorem z1197 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  {Z:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2) :
  (1 / 3:ℝ) < W.fluid Z:=by
 classical
 have hcard:(W.solids Z).card < 2:=by
  simpa only [z2,W.z65 v hrep] using! hshort
 have hc:=hclean Z hZ
 rcases Nat.eq_zero_or_pos (W.solids Z).card with hempty | hpos
 ·have he:W.solids Z=∅:=Finset.card_eq_zero.mp hempty
  simp only [z3,he,Finset.sum_empty,add_zero] at hc
  linarith
 ·obtain ⟨e,he⟩:=Finset.card_eq_one.mp (show (W.solids Z).card=1 by omega)
  have hl:e∈W.live:=((z8 W Z e).mp (by simp [he])).1
  have hv:=hmax e hl
  simp only [z3,he,Finset.sum_singleton] at hc
  linarith
omit [DecidableEq Id] in
theorem z885 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  {Z Y:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2)
  {q:Id} (hq:q∈W.pebbles v Y) :
  0≤ min (v q) (1 / 3:ℝ)∧min (v q) (1 / 3:ℝ)≤ W.fluid Z:=by
 have hqv:(2 / 9:ℝ)≤ v q:=(z16 W v Y q).mp hq |>.2
 have hf:=W.z1197 v hrep hclean hmax hZ hshort
 constructor
 ·exact le_min (by linarith) (by norm_num)
 ·exact (min_le_right _ _).trans hf.le
noncomputable def z152 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):z1 Id C:=
 W.exchange v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
@[simp] theorem z1829 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):(W.z152 v Z Y q).live= W.live:=rfl
@[simp] theorem z1760 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):(W.z152 v Z Y q).z0= W.z0:=rfl
theorem z668 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hrep:W.z25 v)
  (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z25 v:=by
 intro e he
 by_cases heq:e= q
 ·subst e
  have hp:=(z16 W v Y q).mp hq |>.2
  simp [z152,exchange,z53,hp]
 ·simpa [z152,exchange,z53,heq] using! hrep e he
theorem z1082 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).solids Z= insert q (W.solids Z):=by
 rw [z152,z111,
  W.z203 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp
theorem z817 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).solids Y=(W.solids Y).erase q:=by
 rw [z152,z111,
  W.z204 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp [Finset.sdiff_singleton_eq_erase]
theorem z1033 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z2 v Z= W.z2 v Z+1∧
   (W.z152 v Z Y q).z2 v Y+1= W.z2 v Y∧
   (∀ c,c≠Z→ c≠Y→
    (W.z152 v Z Y q).z2 v c= W.z2 v c):=by
 classical
 obtain ⟨hqs,hqp⟩:=(z16 W v Y q).mp hq
 have hqZ:q∉W.solids Z:=fun h => Finset.disjoint_left.mp (W.z35 hZY) h hqs
 refine ⟨?_,?_,?_⟩
 ·simp [z2,pebbles,W.z1082 v Z Y q hZY hqs,
   Finset.filter_insert,hqp,hqZ]
 ·simpa [z2,pebbles,W.z817 v Z Y q hZY hqs,
   Finset.filter_erase] using! Finset.card_erase_add_one hq
 ·intro c hcZ hcY
  unfold z2 pebbles z152
  rw [z111,W.z153 Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hqs)]
theorem z894 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).z3 v Z=
    W.z3 v Z+v q - min (v q) (1 / 3:ℝ)∧
   (W.z152 v Z Y q).z3 v Y=
    W.z3 v Y - v q+min (v q) (1 / 3:ℝ)∧
   (∀ c,c≠Z→ c≠Y→
    (W.z152 v Z Y q).z3 v c= W.z3 v c):=by
 have hs:=Finset.singleton_subset_iff.mpr hq
 refine ⟨?_,?_,?_⟩
 ·simpa [z152] using!
   W.z327 v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
    hZY (Finset.empty_subset _) hs
 ·simpa [z152] using!
   W.z262 v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
    hZY (Finset.empty_subset _) hs
 ·intro c hcZ hcY
  exact W.z255 v Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) hs
theorem z714 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hclean:W.Clean v)
  (Z Y:C) (q:Id) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hthree:3≤ W.z2 v Y) (hq:q∈W.pebbles v Y)
  (hleast:∀ e∈W.pebbles v Y,v q≤ v e) :
  (W.z152 v Z Y q).Clean v:=by
 classical
 obtain ⟨hqs,_hqp⟩:=(z16 W v Y q).mp hq
 obtain ⟨hvalZ,hvalY,hvalO⟩:=W.z894 v Z Y q hZY hqs
 intro c hc
 by_cases hcZ:c= Z
 ·subst c
  rw [hvalZ]
  have h:=hclean Z hc
  have hm:=min_le_left (v q) (1 / 3:ℝ)
  linarith
 ·by_cases hcY:c= Y
  ·subst c
   by_cases hsmall:v q≤(1 / 3:ℝ)
   ·rw [hvalY,min_eq_left hsmall]
    simpa using! hclean Y hY
   ·have hqbig:(1 / 3:ℝ) < v q:=lt_of_not_ge hsmall
    have hcard:2≤((W.pebbles v Y).erase q).card:=by
     have hh:=Finset.card_erase_add_one hq
     unfold z2 at hthree
     omega
    have hsum:2*v q≤∑ e∈(W.pebbles v Y).erase q,v e:=by
     have hle:(∑ _e∈(W.pebbles v Y).erase q,v q)≤
       ∑ e∈(W.pebbles v Y).erase q,v e:=
      Finset.sum_le_sum (fun e he => hleast e (Finset.mem_of_mem_erase he))
     have hcR:(2:ℝ)≤((W.pebbles v Y).erase q).card:=by exact_mod_cast hcard
     simp only [Finset.sum_const,nsmul_eq_mul] at hle
     nlinarith
    have hsub:(W.pebbles v Y).erase q⊆(W.solids Y).erase q:=
     Finset.erase_subset_erase _ (Finset.filter_subset _ _)
    have hsumall:(∑ e∈(W.pebbles v Y).erase q,v e)≤
      ∑ e∈(W.solids Y).erase q,v e:=by
     apply Finset.sum_le_sum_of_subset_of_nonneg hsub
     intro e he _
     exact hW.value_nonneg e ((z8 W Y e).mp (Finset.mem_of_mem_erase he)).1
    have hf:=hW.z43 Y hY
    change 1≤(W.z152 v Z Y q).fluid Y+
     ∑ e∈(W.z152 v Z Y q).solids Y,v e
    rw [W.z817 v Z Y q hZY hqs]
    change 1≤(W.z53 Z Y ∅ {q} (min (v q) (1 / 3:ℝ))).fluid Y+_
    rw [W.z164 Z Y ∅ {q} _ hZY,min_eq_right hqbig.le]
    linarith
  ·rw [hvalO c hcZ hcY]
   exact hclean c hc
theorem z855 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hZY:Z≠Y) (hshort:W.z2 v Z < 2) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z6 v:=by
 have hpay:=W.z885 v hrep hclean hmax hZ hshort hq
 apply W.z239 v Z Y ∅ {q} _ hW hZ hY hZY
  (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr ((z16 W v Y q).mp hq).1)
  hpay.2
 have hf:=hW.1.z43 Y hY
 linarith [hpay.1]
theorem z1053 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).registry= W.registry:=by
 exact W.z677 Z Y ∅ {q} (min (v q) (1 / 3:ℝ)) (Finset.empty_subset _)
  (Finset.singleton_subset_iff.mpr ((z16 W v Y q).mp hq).1)
omit [DecidableEq Id] in
theorem z233 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z171 v) (hclean:W.Clean v) {c:C} (hc:c∈W.z0) :
  W.deficits c=[]:=by
 have hr:=hW c hc
 apply (z180 hr.1).mp
 rw [hr.2,z71]
 exact hclean c hc
theorem z1077 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hZY:Z≠Y)
  (hshort:W.z2 v Z < 2) (hthree:3≤ W.z2 v Y)
  (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).shortage v+1= W.shortage v:=by
 classical
 obtain ⟨hcZ,hcY,hcO⟩:=W.z1033 v Z Y q hZY hq
 have heq:∀ c∈W.z0,
   (2 - (W.z152 v Z Y q).z2 v c)+
    (if c= Z then 1 else 0)=2 - W.z2 v c:=by
  intro c _
  by_cases hc:c= Z
  ·rw [hc]
   simp only [ite_true,hcZ]
   omega
  ·simp only [if_neg hc,add_zero]
   by_cases hc':c= Y
   ·subst c; omega
   ·rw [hcO c hc hc']
 have hs:=Finset.sum_congr rfl heq
 simpa [shortage,Finset.sum_add_distrib,hZ] using! hs
omit [DecidableEq Id] in
theorem z684 (W:z1 Id C) (v:Id→ ℝ) :
  W.shortage v=0↔ ∀ c∈W.z0,2≤ W.z2 v c:=by
 simp [shortage,Finset.sum_eq_zero_iff,Nat.sub_eq_zero_iff_le]
theorem z172 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:(W.z5 v).card=2*W.z0.card)
  (hbalanced:∀ c∈W.z0,2≤ W.z2 v c) :
  ∀ c∈W.z0,W.z2 v c=2:=by
 intro c hc
 by_contra hn
 have hh:2 < W.z2 v c:=by have:=hbalanced c hc; omega
 have hsum:=Finset.sum_lt_sum hbalanced ⟨c,hc,hh⟩
 rw [W.z353 v hW hrep,hP] at hsum
 have heq:(∑ _c∈W.z0,2)=2*W.z0.card:=by simp [mul_comm]
 omega
theorem z1195 (W:z1 Id C) (v:Id→ ℝ)
  (hmax:∀ e∈W.live,v e < (1 / 3:ℝ))
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  ∀ c,(W.z152 v Z Y q).z3 v c= W.z3 v c:=by
 have hqs:=(z16 W v Y q).mp hq |>.1
 have hqv:=hmax q ((z8 W Y q).mp hqs).1
 obtain ⟨hZ,hY,hO⟩:=W.z894 v Z Y q hZY hqs
 intro c
 by_cases hcZ:c= Z
 ·subst c; rw [hZ,min_eq_left hqv.le]; ring
 ·by_cases hcY:c= Y
  ·subst c; rw [hY,min_eq_left hqv.le]; ring
  ·exact hO c hcZ hcY
inductive z170 (v:Id→ ℝ) :
  z1 Id C→ z1 Id C→ ℕ→ Prop where
 | nil (W):z170 v W W 0
 | cons (W V:z1 Id C) (n:ℕ) (Z Y:C) (q:Id)
   (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
   (hshort:W.z2 v Z < 2) (hthree:3≤ W.z2 v Y)
   (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
   (tail:z170 v (W.z152 v Z Y q) V n) :
   z170 v W V (n+1)
theorem z1198 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (hP:2*W.z0.card≤(W.z5 v).card) :
  ∃ V:z1 Id C,
   z170 v W V (W.shortage v)∧V.z6 v∧
   V.z25 v∧V.Clean v∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry∧
   (∀ c∈V.z0,2≤ V.z2 v c):=by
 classical
 generalize hn:W.shortage v= n
 induction n using Nat.strong_induction_on generalizing W with
 | h n ih =>
  by_cases hzero:n=0
  ·have hp0:W.shortage v=0:=hn.trans hzero
   subst n
   exact ⟨W,hp0.symm ▸ z170.nil W,hW,hrep,hclean,rfl,rfl,rfl,
    (W.z684 v).mp hp0⟩
  ·have hnot:¬ ∀ c∈W.z0,2≤ W.z2 v c:=by
    intro hh
    exact hzero (hn.symm.trans ((W.z684 v).mpr hh))
   push_neg at hnot
   obtain ⟨Z,hZ,hshort⟩:=hnot
   obtain ⟨Y,hY,hYZ,hthree⟩:=W.z884 v hW.1 hrep hP hZ hshort
   obtain ⟨q,hq,hleast⟩:=W.z543 v hthree
   let U:=W.z152 v Z Y q
   have hUw:U.z6 v:=W.z855 v hW hrep hclean hmax
    Z Y q hZ hY hYZ.symm hshort hq
   have hUr:U.z25 v:=W.z668 v Z Y q hrep hq
   have hUc:U.Clean v:=W.z714 v hW.1 hclean Z Y q hY hYZ.symm hthree hq hleast
   have hUm:∀ e∈U.live,v e < (2 / 3:ℝ):=hmax
   have hUp:2*U.z0.card≤(U.z5 v).card:=hP
   have hpot:U.shortage v+1= W.shortage v:=
    W.z1077 v Z Y q hZ hYZ.symm hshort hthree hq
   obtain ⟨V,htrace,hVw,hVr,hVc,hVl,hVn,hVreg,hVbal⟩:=
    ih (U.shortage v) (by omega) U hUw hUr hUc hUm hUp rfl
   refine ⟨V,?_,hVw,hVr,hVc,hVl,hVn,?_,hVbal⟩
   ·have ht:=z170.cons W V (U.shortage v) Z Y q hZ hY hYZ.symm
     hshort hthree hq hleast htrace
    simpa only [hpot,hn] using! ht
   ·exact hVreg.trans (W.z1053 v Z Y q hq)
theorem z170.exact {v:Id→ ℝ} {W V:z1 Id C} {n:ℕ}
  (trace:z170 v W V n)
  (hmax:∀ e∈W.live,v e < (1 / 3:ℝ)) :
  ∀ c,V.z3 v c= W.z3 v c:=by
 induction trace with
 | nil W => exact fun _ => rfl
 | cons W V n Z Y q _ _ hZY _ _ hq _ _ ih =>
  intro c
  exact (ih hmax c).trans (W.z1195 v hmax Z Y q hZY hq c)
theorem z542 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (hP:2*W.z0.card≤(W.z5 v).card) :
  ∃ V:z1 Id C,
   z170 v W V (W.shortage v)∧V.z6 v∧
   V.z25 v∧V.Clean v∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry∧
   (W.z5 v).card=(V.z5 v).card∧
   (∀ c∈V.z0,2≤ V.z2 v c∧V.deficits c=[])∧
   ((W.z5 v).card=2*W.z0.card→
    ∀ c∈V.z0,V.z2 v c=2)∧
   ((∀ e∈W.live,v e < (1 / 3:ℝ))→
    ∀ c,V.z3 v c= W.z3 v c):=by
 obtain ⟨V,ht,hw,hr,hc,hl,hn,hreg,hbal⟩:=
  W.z1198 v hW hrep hclean hmax hP
 have hpeq:V.z5 v= W.z5 v:=by unfold z5; rw [hl]
 refine ⟨V,ht,hw,hr,hc,hl,hn,hreg,by rw [hpeq],?_,?_,?_⟩
 ·intro c hmem
  exact ⟨hbal c hmem,V.z233 v hw.2 hc hmem⟩
 ·intro heq
  apply V.z172 v hw.1 hr _ hbal
  simpa only [hpeq,hn] using! heq
 ·exact ht.exact
omit [DecidableEq Id] [DecidableEq C] in
theorem z110 [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ)
  {e:Id} (he:e∈W.live):v e≤ z10 W.live.toList v 0:=by
 have hem:e∈z4 v W.live.toList:=by simpa using! he
 have hp:=z155 v W.live.toList
 cases hsort:z4 v W.live.toList with
 | nil => simp [hsort] at hem
 | cons a rest =>
  rw [hsort] at hem hp
  have hle:v e≤ v a:=by
   rcases List.mem_cons.mp hem with rfl | her
   ·exact le_rfl
   ·exact z244 ((List.pairwise_cons.mp hp).1 e her)
  simpa [z10,hsort,z29] using! hle
end z1
namespace z1
variable {Id:Type*} {k:ℕ}
def z461 (o:Option (Fin (k+1))):Option (Fin k):=
 o.bind fun c => if h:c=0 then none else some (c.pred h)
theorem z1070 (o:Option (Fin (k+1))) (c:Fin k) :
  z461 o= some c↔ o= some c.succ:=by
 cases o with
 | none => simp [z461]
 | some d =>
  by_cases hd:d=0
  ·subst d
   simp [z461,Ne.symm (Fin.succ_ne_zero c)]
  ·simp only [z461,Option.bind_some,dif_neg hd,Option.some.injEq]
   constructor
   ·intro he
    simpa using! congrArg Fin.succ he
   ·intro he
    subst d
    exact Fin.pred_succ c
def z301 (W:z1 Id (Fin (k+1))):z1 Id (Fin k):=
 { 
  z0:=Finset.univ
  live:=W.live
  location:=fun e => z461 (W.location e)
  fluid:=fun c => W.fluid c.succ
  deficits:=fun c => W.deficits c.succ }
@[simp] theorem z1630 (W:z1 Id (Fin (k+1))) (c:Fin k) :
  W.z301.solids c= W.solids c.succ:=by
 ext e
 simp only [z8,z301,z1070]
@[simp] theorem z897 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (c:Fin k) :
  W.z301.z3 v c= W.z3 v c.succ:=by
 simp [z3,z301,solids,z1070]
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ}
theorem z316 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (ranks:List ℕ) (hn:ranks.Nodup) :
  w.toValuation.val i (z27 U ranks)=
   (ranks.map (z29 (z17 U) (w.weight i))).sum:=by
 change (∑ g∈(z22 (z17 U) ranks).toFinset,w.weight i g)=_
 rw [List.sum_toFinset _ (z520 (z145 U) hn)]
 induction ranks with
 | nil => simp [z22]
 | cons r ranks ih =>
  have hi:=ih (List.nodup_cons.mp hn).2
  cases hr:(z17 U)[r]? <;>
   simp [z22,z29,hr] at hi ⊢ <;>
   exact hi
theorem z420 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (i:ι) (U:Finset (Fin m)) {k:ℕ} (hk:0 < k)
  (rule:z31) (hα:α i=1)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k rule))) :
  ((z12 k rule).map
   (z29 (z17 U) (w.weight i))).sum < (7 / 9:ℝ):=by
 have hlt:w.toValuation.val i (z27 U (z12 k rule)) <
   (7 / 9:ℝ):=by
  simpa [z36,z27,hα] using! lt_of_not_ge hf
 rwa [z316 w i U _ (z347 hk rule)] at hlt
theorem z137 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (ranks:List ℕ) (hi:i∈A)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) ranks) :
  ¬ z36 w α i (z22 (z17 U) ranks):=by
 intro he
 exact hf ⟨i,by simpa using! hi,he⟩
namespace z1
variable {Id C:Type*} [LinearOrder Id]
theorem z442 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 value w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r1)))
  {j:ℕ} (hj:k≤ j):z10 W.live.toList value j < (7 / 18:ℝ):=by
 have hf:=z420 w α i U hk .r1 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,add_zero] at hf
 have hmono:=z300 w i U ho hn
 have h₁:=hmono (show k - 1≤ k by omega)
 have h₂:=hmono hj
 have h₃:=hv j
 linarith
end z1
end MM
namespace MM
variable [G₀:z1154]
noncomputable def z416 {G H:Type*}
  [DecidableEq G] [DecidableEq H] (real:List G) (witness:List H)
  (realRanks witnessRanks:List ℕ) (mapRank:ℕ→ ℕ)
  (hreal:real.Nodup) (hwitness:witness.Nodup) (hpos:0 < witness.length)
  (hmap:∀ r∈realRanks,mapRank r∈witnessRanks)
  (hinj:∀ r∈realRanks,∀ s∈realRanks,mapRank r= mapRank s→ r= s)
  (hle:∀ r∈realRanks,mapRank r≤ r)
  (hfull:∀ r∈witnessRanks,r < witness.length) :
  z83 real witness
   (fun g => decide (g∈z22 real realRanks))
   (fun e => decide (e∈z22 witness witnessRanks)):=by
 let matchId:G→ H:=fun g =>
  if h:mapRank (real.idxOf g) < witness.length then witness[mapRank (real.idxOf g)]
  else witness[0]
 have hrank:∀ g,g∈z22 real realRanks→ real.idxOf g∈realRanks:=by
  intro g hg
  exact ((z342 real realRanks hreal g).mp hg).2
 have hbound:∀ g,g∈z22 real realRanks→ mapRank (real.idxOf g) < witness.length:=
  fun g hg => hfull _ (hmap _ (hrank g hg))
 refine { matchIdentity:=matchId,maps:=?_,injective:=?_,rank_le:=?_ }
 ·intro g _ hd
  have hd:g∈z22 real realRanks:=by simpa using! hd
  have hb:=hbound g hd
  simp only [matchId,dif_pos hb]
  refine ⟨List.getElem_mem hb,?_⟩
  simp only [decide_eq_true_eq]
  apply (z249 witness witnessRanks _).mpr
  exact ⟨_,hmap _ (hrank g hd),List.getElem?_eq_getElem hb⟩
 ·intro g₁ hg₁ hd₁ g₂ hg₂ hd₂ heq
  have hd₁:g₁∈z22 real realRanks:=by simpa using! hd₁
  have hd₂:g₂∈z22 real realRanks:=by simpa using! hd₂
  simp only [matchId,dif_pos (hbound g₁ hd₁),dif_pos (hbound g₂ hd₂)] at heq
  have hi:=hinj _ (hrank g₁ hd₁) _ (hrank g₂ hd₂) (hwitness.getElem_inj_iff.mp heq)
  have h₁:=List.getElem?_idxOf hg₁
  have h₂:=List.getElem?_idxOf hg₂
  rw [hi] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)
 ·intro g _ hd
  have hd:g∈z22 real realRanks:=by simpa using! hd
  simp only [matchId,dif_pos (hbound g hd),hwitness.idxOf_getElem]
  exact hle _ (hrank g hd)
namespace z1
variable {Id C:Type*}
def z52 (W:z1 Id C) (count:ℕ):z1 (Id ⊕ₗ ℕ) C where
 z0:=W.z0
 live:=(W.live.disjSum (Finset.range count)).map toLex.toEmbedding
 location e:=Sum.elim W.location (fun _ => none) (ofLex e)
 fluid:=W.fluid
 deficits:=W.deficits
@[simp] theorem z720 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).z0= W.z0:=rfl
@[simp] theorem z1802 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).fluid= W.fluid:=rfl
@[simp] theorem z921 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).deficits= W.deficits:=rfl
@[simp] theorem z541 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).live.card= W.live.card+count:=by simp [z52]
theorem z1497 (W:z1 Id C) (count:ℕ) (e:Id) :
  (toLex (Sum.inl e)∈(W.z52 count).live↔ e∈W.live)∧
   (W.z52 count).location (toLex (Sum.inl e))= W.location e:=by
 simp [z52]
theorem z1086 [DecidableEq C] (W:z1 Id C) (count:ℕ) (c:C) :
  (W.z52 count).solids c=
   ((W.solids c).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z8,z52]
  | inr j => simp [z8,z52]
theorem z1588 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).registry=
   (W.registry.disjSum (Finset.range count)).map toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z54,z52]
  | inr j => simp [z54,z52]
theorem z276 [DecidableEq C] (W:z1 Id C)
  (v:Id→ ℝ) (count:ℕ) (c:C) :
  (W.z52 count).z3 (z30 v) c= W.z3 v c:=by
 rw [z3,z1086,Finset.sum_map,Finset.sum_disjSum]
 simp [z30,z166,z3]
theorem z785 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hW:W.z28 v) :
  (W.z52 count).z28 (z30 v):=by
 refine ⟨?_,?_,hW.z43,?_⟩
 ·intro e he
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.value_nonneg e (by simpa [z52] using! he)
   | inr j => exact le_rfl
 ·intro e he c hc
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.location_mem e (by simpa [z52] using! he) c hc
   | inr j => cases hc
 ·rw [z1588,Finset.sum_map,Finset.sum_disjSum]
  simpa [z30,z166,z52] using! hW.fluid_sum_eq
theorem z701 [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hW:W.z6 v) :
  (W.z52 count).z6 (z30 v):=by
 refine ⟨W.z785 v count hW.1,?_⟩
 intro c hc
 rw [z921,z276]
 exact hW.2 c hc
theorem z531 (W:z1 Id C) (v:Id→ ℝ) (count:ℕ) :
  (W.z52 count).z18 (z30 v)= W.z18 v:=by
 classical
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact ((W.z52 count).z320 (U.z69 count (fun _ => ()))
  (z30 v) rfl).trans ((U.z854 v count _).trans
   (U.z320 W v rfl))
theorem z386 (W:z1 Id C) (v:Id→ ℝ) (count:ℕ) :
  ((W.z52 count).z5 (z30 v)).card=(W.z5 v).card:=by
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact U.z877 v count (fun _ => ())
end z1
namespace z1
variable {Id C:Type*}
variable [LinearOrder Id]
theorem z585 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hn:∀ e∈W.live,0≤ v e) (rank:ℕ) :
  z10 (W.z52 count).live.toList (z30 v) rank=
   z10 W.live.toList v rank:=by
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact U.z686 v count (fun _ => ()) hn rank
theorem z572 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (count:ℕ)
  {w:z9 ι (Fin m)} {i:ι} {U:Finset (Fin m)}
  (hn:∀ e∈W.live,0≤ v e) (hv:W.z7 v w i U) :
  (W.z52 count).z7 (z30 v) w i U:=by
 intro rank
 rw [z585 W v count hn]
 exact hv rank
end z1
structure z37 (Id:Type*) where
 live:Finset Id
 solids:Finset Id
 fluid:ℝ
namespace z37
variable {Id C ι:Type*} [DecidableEq Id]
def registry (D:z37 Id):Finset Id:=D.live \ D.solids
noncomputable def pebbles (D:z37 Id) (v:Id→ ℝ):Finset Id:=by
 classical
 exact D.live.filter (z1.IsPebble v)
noncomputable def z173 (D:z37 Id) (v:Id→ ℝ):Finset Id:=by
 classical
 exact D.solids.filter (fun e => 0 < v e)
structure z6 (D:z37 Id) (v:Id→ ℝ):Prop where
 solid_live:D.solids⊆D.live
 value_nonneg:∀ e∈D.live,0≤ v e
 fluid_eq:D.fluid=∑ e∈D.registry,v e
def z323 (D:z37 Id) (v:Id→ ℝ):Prop:=
 (∀ e∈D.live,z1.IsPebble v e→ e∈D.solids)∧
  (∀ e∈D.live,v e < (4 / 27:ℝ)→ e∉D.solids)
noncomputable def z66 (W:z1 Id C):z37 Id where
 live:=W.live
 solids:=W.live.filter (fun e => (W.location e).isSome)
 fluid:=∑ c∈W.z0,W.fluid c
@[simp] theorem z1587 (W:z1 Id C) :
  (z66 W).registry= W.registry:=by
 ext e
 cases h:W.location e <;> simp [registry,z66,z1.registry,h]
theorem z43 (D:z37 Id) (v:Id→ ℝ) (hD:D.z6 v):0≤ D.fluid:=by
 rw [hD.fluid_eq]
 exact Finset.sum_nonneg (fun e he => hD.value_nonneg e (Finset.mem_sdiff.mp he).1)
noncomputable def delete (D:z37 Id) (v:Id→ ℝ) (T:Finset Id):z37 Id where
 live:=D.live \ T
 solids:=D.solids \ T
 fluid:=D.fluid - ∑ e∈D.registry ∩ T,v e
@[simp] theorem z1586 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).registry= D.registry \ T:=by
 ext e
 by_cases he:e∈T <;> simp [registry,delete,he]
@[simp] theorem z1532 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).pebbles v= D.pebbles v \ T:=by
 classical
 ext e
 simp [pebbles,delete,and_assoc,and_comm]
@[simp] theorem z1539 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).z173 v= D.z173 v \ T:=by
 classical
 ext e
 simp [z173,delete,and_assoc,and_comm]
end z37
namespace z37
variable {Id C ι:Type*} [LinearOrder Id] {m:ℕ}
def z7 (D:z37 Id) (v:Id→ ℝ) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)):Prop:=
 ∀ r,z10 D.live.toList v r≤ z29 (z17 U) (w.weight i) r
def z102 (D:z37 Id) (v:Id→ ℝ) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (k:ℕ):Prop:=
 D.z6 v∧D.z323 v∧D.z7 v w i U∧
  3*k≤(D.pebbles v).card∧4*k≤(D.z173 v).card
end z37
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z124 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 (¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))∧
 (¬ z41 A.toList (z17 U) (z36 w α) (z109 A.card))
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z60 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  z10 W.live.toList v ((z4 v W.live.toList).idxOf e)= v e:=by
 have hm:e∈z4 v W.live.toList:=(z47 v _ e).mpr (Finset.mem_toList.mpr he)
 simp [z10,z29,List.getElem?_idxOf hm]
end z1
theorem z192 (entries:List ℝ) (oldValue gain cap:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain)
  (hcap:∀ e∈entries,e < cap) :
  ∀ e∈z34 entries (oldValue+gain),e < cap:=by
 obtain ⟨ordered,hp,kept,hk,hrel⟩:=z852 entries oldValue gain hr hg
 have hb:∀ e∈kept,e < cap:=fun e he => hcap e (hp.mem_iff.mp (hk.subset he))
 have bound {xs ys:List ℝ} (h:List.Forall₂ (fun a b:ℝ => a≤ b) xs ys) :
   (∀ e∈ys,e < cap)→ ∀ e∈xs,e < cap:=by
  induction h with
  | nil => simp
  | @cons a b as bs hab hrel ih =>
   intro hb e he
   rcases List.mem_cons.mp he with rfl | he
   ·exact hab.trans_lt (hb b (by simp))
   ·exact ih (fun e he => hb e (List.mem_cons_of_mem _ he)) e he
 exact bound hrel hb
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z400 (W:z1 Id C) {X Y:C} {a b:Id}
  (hXY:X≠Y) (ha:a∈W.solids X) (hb:b∈W.solids Y) :
  a≠b∧W.solids X ∩ {a,b}={a}∧W.solids Y ∩ {a,b}={b}∧
   W.solids X \ {a,b}=(W.solids X).erase a∧
   W.solids Y \ {a,b}=(W.solids Y).erase b:=by
 have hab:a≠b:=by intro he; subst b; exact Finset.disjoint_left.mp (W.z35 hXY) ha hb
 have haY:a∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) ha h
 have hbX:b∉W.solids X:=fun h => Finset.disjoint_left.mp (W.z35 hXY) h hb
 refine ⟨hab,?_,?_,?_,?_⟩ <;> ext e <;> simp only [Finset.mem_inter,Finset.mem_insert,
  Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_erase] <;> aesop
theorem z310 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b:Id)
  (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z3 v Y= W.z3 v X+W.z3 v Y - v a - v b∧
   V.z2 v Y+2= W.z2 v X+W.z2 v Y:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hbs:=(Finset.mem_filter.mp hb).1
 obtain ⟨_,_,hiy,hdx,hdy⟩:=W.z400 hXY has hbs
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 constructor
 ·rw [W.z331 v X Y {a,b} hY hXY,hiy,hdx,Finset.sum_singleton]
  have hs:=Finset.sum_erase_add (s:=W.solids X) v has
  unfold z3
  linarith
 ·have hs:=W.z277 v X Y {a,b} hY hXY
  rw [hdx,hdy] at hs
  have hp:V.pebbles v Y=(W.pebbles v Y).erase b ∪ (W.pebbles v X).erase a:=by
   unfold pebbles
   rw [hs,Finset.filter_union,Finset.filter_erase,Finset.filter_erase]
  have hd:Disjoint ((W.pebbles v Y).erase b) ((W.pebbles v X).erase a):=
   (W.z35 hXY.symm).mono
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  have hcard:=congrArg Finset.card hp
  rw [Finset.card_union_of_disjoint hd] at hcard
  have hca:=Finset.card_erase_add_one ha
  have hcb:=Finset.card_erase_add_one hb
  change (V.pebbles v Y).card+2=(W.pebbles v X).card+(W.pebbles v Y).card
  omega
private theorem z880 (S:Finset Id) (v:Id→ ℝ) {q t:Id}
  (hq:q∈S) (ht:t∉S) (hpq:IsPebble v q) (hpt:IsPebble v t) :
  ((insert t (S.erase q)).filter (IsPebble v)).card=(S.filter (IsPebble v)).card:=by
 classical
 rw [Finset.filter_insert,if_pos hpt,Finset.filter_erase]
 rw [Finset.card_insert_of_notMem (by simp [ht]),Finset.card_erase_of_mem (by simp [hq,hpq])]
 have hp:0 < (S.filter (IsPebble v)).card:=Finset.card_pos.mpr ⟨q,by simp [hq,hpq]⟩
 omega
theorem z515 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hXY:X≠Y) (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (hpq:IsPebble v q) (hpt:IsPebble v t) (c:C) :
  (W.exchange v X Y {q} {t} (v t - v q)).z2 v c= W.z2 v c:=by
 classical
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 have htX:t∉W.solids X:=fun h => Finset.disjoint_left.mp (W.z35 hXY) h ht
 have hqY:q∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hq h
 unfold z2 pebbles
 rw [z111]
 by_cases hcX:c= X
 ·subst c
  rw [W.z203 X Y {q} {t} _ hXY hq' ht']
  simpa [Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   z880 (W.solids X) v hq htX hpq hpt
 ·by_cases hcY:c= Y
  ·subst c
   rw [W.z204 X Y {q} {t} _ hXY hq' ht']
   simpa [Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
    z880 (W.solids Y) v ht hqY hpt hpq
  ·rw [W.z153 X Y {q} {t} _ c hcX hcY hq' ht']
def z429 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ Prop
 | [] => True
 | p ::ps => W.z429 v C₀ ps∧
   ∀ Y,(W.gather v C₀ ps).location p.2= some Y→ Y≠C₀→
    IsPebble v p.1∧IsPebble v p.2
theorem z944 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (ps:List (Id × Id)) (hp:∀ p∈ps,IsPebble v p.1∧IsPebble v p.2) :
  W.z429 v C₀ ps:=by
 induction ps with
 | nil => trivial
 | cons p ps ih =>
  exact ⟨ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)),
   fun _ _ _ => hp p List.mem_cons_self⟩
theorem z948 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t})
  (hgain:v t≤ v q)
  (hpebble:∀ Y,W.location t= some Y→ Y≠C₀→ IsPebble v q∧IsPebble v t)
  {c:C} (hc:c≠C₀) {τ:ℝ} (hp:W.z20 v c τ) :
  (W.z72 v C₀ q t).z20 v c τ:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simpa [z72,hloc,hYC] using! hp
 ·simp only [z72,hloc,if_neg hYC]
  have hts:t∈W.solids Y:=(z8 W Y t).mpr ⟨hlive,hloc⟩
  by_cases hcY:c= Y
  ·subst c
   obtain ⟨hpq,hpt⟩:=hpebble Y hloc hYC
   exact W.z1354 v hp (Ne.symm hYC) hts hq hpt hpq hgain
  ·unfold z20 at hp ⊢
   rw [z111,z163,
    W.z153 C₀ Y {q} {t} 0 c hc hcY
     (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr hts),
    W.z196 C₀ Y {q} {t} 0 c hc hcY]
   exact hp
structure z113 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 z0:Q.z0= W.z0
 live:Q.live= W.live
 registry:Q.registry= W.registry
 fluid:Q.fluid= W.fluid
 gain:∀ c,c≠X→ W.z3 v c≤ Q.z3 v c
 z245:∀ c∈W.z0,c≠X→ (Q.deficits c).length≤(W.deficits c).length
 entries_lt:∀ c∈W.z0,c≠X→ ∀ bound,
  (∀ d∈W.deficits c,d < bound)→ ∀ d∈Q.deficits c,d < bound
 pebbleCounts:∀ c,Q.z2 v c= W.z2 v c
 nonpebbleLocations:∀ e,¬ IsPebble v e→ Q.location e= W.location e
 materialized:∀ S,W.z49 S→ Q.z49 S
 protection:∀ c,c≠X→ ∀ τ,W.z20 v c τ→ Q.z20 v c τ
theorem z113.refl (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  W.z113 W v X:=
 ⟨rfl,rfl,rfl,rfl,fun _ _ => le_rfl,fun _ _ _ => le_rfl,
  fun _ _ _ _ h => h,fun _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ _ _ h => h⟩
theorem z113.trans {W Q R:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z113 Q v X) (h':Q.z113 R v X) :
  W.z113 R v X where
 z0:=h'.z0.trans h.z0
 live:=h'.live.trans h.live
 registry:=h'.registry.trans h.registry
 fluid:=h'.fluid.trans h.fluid
 gain c hc:=(h.gain c hc).trans (h'.gain c hc)
 z245 c hc hn:=(h'.z245 c (h.z0 ▸ hc) hn).trans (h.z245 c hc hn)
 entries_lt c hc hn bound hb:=h'.entries_lt c (h.z0 ▸ hc) hn bound (h.entries_lt c hc hn bound hb)
 pebbleCounts c:=(h'.pebbleCounts c).trans (h.pebbleCounts c)
 nonpebbleLocations e he:=(h'.nonpebbleLocations e he).trans (h.nonpebbleLocations e he)
 materialized S hs:=h'.materialized S (h.materialized S hs)
 protection c hc τ hp:=h'.protection c hc τ (h.protection c hc τ hp)
theorem z727 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (hW:W.z6 v) (c:C) (hc:c∈W.z0) :
  (W.z72 v X q t).deficits c=
   z34 (W.deficits c) ((W.z72 v X q t).z3 v c):=by
 have hsame:=(z319 (W.deficits c) (W.z3 v c)
  (W.z3 v c) (hW.2 c hc)).2.2.2 rfl
 unfold z72
 split
 ·exact hsame.symm
 ·split
  ·exact hsame.symm
  ·rfl
theorem z1343 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (hW:W.z6 v)
  (hq:q∈W.solids X) (ht:W.z49 {t}) (hgain:v t≤ v q)
  (hp:∀ Y,W.location t= some Y→ Y≠X→ IsPebble v q∧IsPebble v t) :
  W.z113 (W.z72 v X q t) v X:=by
 classical
 obtain ⟨htL,Y,hY⟩:=ht t (by simp)
 by_cases hYX:Y= X
 ·simp only [z72,hY,if_pos hYX]
  exact z113.refl W v X
 ·have hXY:=Ne.symm hYX
  have htY:t∈W.solids Y:=(z8 W Y t).mpr ⟨htL,hY⟩
  have hqs:({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
  have hts:({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr htY
  obtain ⟨hpq,hpt⟩:=hp Y hY hYX
  have hge:=W.z751 v X q t hq ht hgain
  refine ⟨W.z719 v X q t,W.z773 v X q t,W.z1054 v X q t hq ht,?_,hge,?_,?_,?_,?_,?_,?_⟩
  ·funext c
   simp only [z72,hY,if_neg hYX,z163]
   by_cases hcX:c= X
   ·subst c; rw [W.z184 X Y {q} {t} 0 hXY]; simp
   ·by_cases hcY:c= Y
    ·subst c; rw [W.z164 X Y {q} {t} 0 hXY]; simp
    ·exact W.z196 X Y {q} {t} 0 c hcX hcY
  ·intro c hc hn
   rw [W.z727 v X q t hW c hc]
   have he:(W.z72 v X q t).z3 v c= W.z3 v c+
     ((W.z72 v X q t).z3 v c-W.z3 v c):=by ring
   rw [he]
   exact z227 _ _ _ (hW.2 c hc) (sub_nonneg.mpr (hge c hn))
  ·intro c hc hn bound hb
   rw [W.z727 v X q t hW c hc]
   have he:(W.z72 v X q t).z3 v c= W.z3 v c+
     ((W.z72 v X q t).z3 v c-W.z3 v c):=by ring
   rw [he]
   exact z192 _ _ _ bound (hW.2 c hc) (sub_nonneg.mpr (hge c hn)) hb
  ·intro c
   simp only [z72,hY,if_neg hYX]
   change (W.exchange v X Y {q} {t} (v t-v q)).z2 v c=_
   exact W.z515 v hXY hq htY hpq hpt c
  ·intro e he
   simp only [z72,hY,if_neg hYX]
   exact W.z998 v X Y 0 hpt hpq he
  ·intro S hs
   exact W.z1010 v X q t S hs
  ·intro c hc τ hh
   exact W.z948 v X q t hq ht hgain hp hc hh
theorem z945 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (hW:W.z6 v) (hX:X∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids X)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hgain:∀ p∈ps,v p.2≤ v p.1)
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2))
  (hpebbles:W.z429 v X ps) :
  W.z113 (W.gather v X ps) v X:=by
 induction ps with
 | nil => exact z113.refl W v X
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  obtain ⟨hptail,hphead⟩:=hpebbles
  have hct:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htt:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hgt:=fun q hq => hgain q (List.mem_cons_of_mem _ hq)
  have he:=ih hct htt hgt htail hptail
  have hGW:=(W.z643 v X ps hW hX hct htt hgt htail).1
  have hpq:=W.z496 v X ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have hpt:=W.z509 v X ps {p.2} (htarget p List.mem_cons_self)
  exact he.trans (z1343 _ v X p.1 p.2 hGW hpq hpt
   (hgain p List.mem_cons_self) hphead)
noncomputable def z354 (v:Id→ ℝ) (ps:List (Id × Id)):Finset Id:=by
 classical
 exact (ps.map Prod.snd).toFinset.filter (fun e => v e=0)
@[simp] theorem z511 (v:Id→ ℝ) (ps:List (Id × Id)) (e:Id) :
  e∈z354 v ps↔ (∃ p∈ps,p.2= e)∧v e=0:=by
 classical
 simp [z354]
noncomputable def z135 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)):z1 Id C:=
 W.z106 (z354 v ps) (fun _ => X)
omit [DecidableEq C] in
theorem z1127 (W:z1 Id C) (v:Id→ ℝ)
  (ps:List (Id × Id)) (hlive:∀ p∈ps,p.2∈W.live) :
  z354 v ps⊆W.live:=by
 intro e he
 obtain ⟨⟨p,hp,rfl⟩,_⟩:=(z511 v ps e).mp he
 exact hlive p hp
omit [DecidableEq C] in
@[simp] theorem z775 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (hlive:∀ p∈ps,p.2∈W.live) :
  (W.z135 v X ps).live= W.live:=
 W.z565 _ _ (W.z1127 v ps hlive)
@[simp] theorem z895 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (c:C) :
  (W.z135 v X ps).z3 v c= W.z3 v c:=by
 exact W.z622 v _ _ (fun e he => (z511 v ps e).mp he |>.2) c
noncomputable def z42 (γ:ℝ):ℝ:=min (13/27) (γ+2/9)
noncomputable def z187 (γ:ℝ):ℝ:=1/2-z42 γ
noncomputable def z350 (γ:ℝ):ℝ:=min (γ-2/9) (1/27)
structure z78 (W:z1 Id C) (v:Id→ ℝ):Prop where
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 capacity:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 entry_lt:∀ c∈W.z0,∀ e∈W.deficits c,e < (2/27:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤(1/18:ℝ)
def z151 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop:=
 ∀ r,k≤ r→ γ < z10 W.live.toList v r→
  (5/18:ℝ) < z10 W.live.toList v r
structure z45 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 pebbles_gt:2*k < (W.z5 v).card
 numerical:W.z78 v
 water_lt:W.z18 v < (1/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
structure z32 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 representation:W.z25 v
 pebbles_gt:2*k < (W.z5 v).card
 numerical:W.z78 v
 water_lt:W.z18 v < (4/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 two_deficit:∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ
 frontier:W.z151 v k γ
structure z108 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 z33:W.z56 v
 ice_solid:W.IceSolid v
 true_water:W.z48 v
 clean:∀ c∈W.z0,1≤ W.z3 v c
 pebbles_gt:2*k < (W.z5 v).card
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 ice_nonempty:(W.liveIce v).Nonempty
structure z62 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 clean:∀ c∈W.z0,1≤ W.z3 v c
 pebbles_gt:2*k < (W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 largest_lt:z10 W.live.toList v 0 < (13/27:ℝ)
 water_lt:W.z18 v < (2/9:ℝ)
theorem z107 (γ:ℝ) (hγ:(2/9:ℝ)≤γ) :
  (4/9:ℝ)≤ z42 γ∧z42 γ≤(13/27:ℝ)∧
  (1/54:ℝ)≤ z187 γ∧z187 γ≤(1/18:ℝ)∧
  z187 γ+z350 γ=(1/18:ℝ):=by
 unfold z187 z350 z42
 by_cases h:γ+2/9≤(13/27:ℝ)
 ·rw [min_eq_right h,min_eq_left (by linarith:γ-2/9≤(1/27:ℝ))]
  constructor
  ·linarith
  ·constructor
   ·exact h
   ·constructor
    ·linarith
    ·constructor <;> linarith
 ·rw [min_eq_left (le_of_not_ge h),min_eq_right (by linarith:(1/27:ℝ)≤γ-2/9)]
  norm_num
theorem z45.z87 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z45 v k):W.z433 v:=by
 exact ⟨⟨h.numerical.min_two,h.representation⟩,by linarith [h.water_lt],
  h.protection,h.numerical.capacity,h.numerical.entry_lt⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z650 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (A:Finset ι) (U:Finset (Fin m)) (a:ι) (ha:a∈A)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z29 (z17 U) (w.weight a) 0+
   z29 (z17 U) (w.weight a) A.card < (7/9:ℝ)*α a:=by
 have he:=z137 w α a A U _ ha hf
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨a,ha⟩
 have hh:w.toValuation.val a (z27 U (z23 A.card)) < (7/9:ℝ)*α a:=
  lt_of_not_ge he
 rw [z316 w a U _ (by simp [z23]; omega)] at hh
 simpa only [z23,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using! hh
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id]
noncomputable def z372 (S:Finset Id) (fluid:ℝ)
  (v:Id→ ℝ) (τ:ℝ) (first:Id) (hf:z44 S v first)
  (hfirst:v first≤τ) (hfund:τ-v first≤ fluid)
  (htotal:2*τ≤ fluid+∑ e∈S,v e):z148 S fluid v τ where
 first:=first
 first_rank:=hf
 nonpebbles:=∅
 nonpebbles_subset:=Finset.empty_subset _
 nonpebbles_not_pebble:=by simp
 isolatedFluid:=τ-v first
 otherFluid:=fluid-(τ-v first)
 isolatedFluid_nonneg:=sub_nonneg.mpr hfirst
 otherFluid_nonneg:=sub_nonneg.mpr hfund
 fluid_eq:=by ring
 isolatedValue:=by simp
 otherValue:=by simp only [Finset.sum_empty,sub_zero]; linarith
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z200 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hrep:W.z25 v) :
  (W.z11 v X S route γ).z25 v:=by
 intro e he
 have heold:e∈W.live:=(Finset.mem_sdiff.mp he).1
 change (∃ c,(if W.location e= some X then some (route e) else W.location e)= some c)↔ _
 by_cases hx:W.location e= some X
 ·simp only [if_pos hx]
  exact iff_of_true ⟨_,rfl⟩ ((hrep e heold).mp ⟨X,hx⟩)
 ·simpa only [if_neg hx] using! hrep e heold
theorem z504 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hS:S⊆W.solids X) {c:C} (hc:c∈W.z0.erase X) :
  W.solids c⊆(W.z11 v X S route γ).solids c:=by
 rw [z226,z186 W X S route γ hc]
 intro e he
 apply Finset.mem_union_left
 refine Finset.mem_sdiff.mpr ⟨he,?_⟩
 intro hs
 exact Finset.disjoint_left.mp (W.z35 (Finset.mem_erase.mp hc).1) he (hS hs)
omit [DecidableEq C] in
theorem z311 (W:z1 Id C) (v:Id→ ℝ)
  (a:Id) (ha:a∈W.live) (hpa:IsPebble v a)
  (hr:(z4 v W.live.toList).idxOf a=0):z44 W.live v a:=by
 refine ⟨ha,hpa,?_⟩
 intro e he _
 let ids:=z4 v W.live.toList
 have ham:a∈ids:=by simp [ids,ha]
 have hem:e∈ids:=by simp [ids,he]
 have hla:=List.idxOf_lt_length_of_mem ham
 have hle:=List.idxOf_lt_length_of_mem hem
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hh:=(z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf a,hla⟩) (b:=⟨ids.idxOf e,hle⟩) (by change ids.idxOf a≤_; rw [hr]; omega)
 have hh':z86 v ids[ids.idxOf a] ids[ids.idxOf e]:=hh
 simpa only [List.getElem_idxOf hla,List.getElem_idxOf hle] using! hh'
theorem z113.z315 {W G:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z113 G v X)
  (hrep:W.z25 v):G.z25 v:=by
 intro e he
 have hel:e∈W.live:=h.live ▸ he
 constructor
 ·rintro ⟨c,hc⟩
  by_contra hn
  have heq:=h.nonpebbleLocations e hn
  exact hn ((hrep e hel).mp ⟨c,heq ▸ hc⟩)
 ·intro hp
  obtain ⟨c,hc⟩:=(hrep e hel).mpr hp
  have hm:W.z49 {e}:=by
   intro q hq
   have heq:q= e:=Finset.mem_singleton.mp hq
   subst q
   exact ⟨hel,c,hc⟩
  exact (h.materialized {e} hm e (by simp)).2
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z460 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k) (hW:W.z6 v) (hX:X∈W.z0)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hm:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k-1)+s.val)
  (hfull:∀ j:Fin (r*k+1),
   let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
   IsPebble v e∧W.z49 {e}) :
  W.z113
   (W.gather v X (z75 (z4 v W.live.toList) r k hk hlen q)) v X:=by
 let ps:=z75 (z4 v W.live.toList) r k hk hlen q
 have hnd:=z38 v W.live.nodup_toList
 have hcar':∀ p∈ps,p.1∈W.solids X:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp; exact hcar s
 have ht:∀ p∈ps,W.z49 {p.2}:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact (hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).2
 have hg:∀ p∈ps,v p.2≤ v p.1:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  apply W.z140 v _ _
  ·exact (z8 W X _).mp (hcar s) |>.1
  ·exact ((hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).2 _ (by simp)).1
  ·simpa only [hnd.idxOf_getElem] using! hbound s
 have hp:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2):=by
  apply List.pairwise_ofFn.mpr
  intro s t hst
  constructor
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hst':=hm hst
   have hh':(q s).val=(q t).val:=hh
   exact (ne_of_lt hst') (Fin.ext hh')
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hb:=hbound s
   have hh':(q s).val= r*(k-1)+t.val:=hh
   have hst':s.val < t.val:=hst
   omega
 have hpe:W.z429 v X ps:=W.z944 v X ps (by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact ⟨(hfull (q s)).1,(hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).1⟩)
 exact W.z945 v X ps hW hX hcar' ht hg hp hpe
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z623 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∉W.solids c) :
  W.z3 (Function.update v e a) c= W.z3 v c:=by
 unfold z3
 congr 1
 apply Finset.sum_congr rfl
 intro f hf
 have hfe:f≠e:=by intro h; subst f; exact he hf
 exact Function.update_of_ne hfe a v
theorem z624 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∈W.solids c) :
  W.z3 (Function.update v e a) c= W.z3 v c - v e+a:=by
 have hsum:=Finset.sum_erase_add (W.solids c) v he
 have hsum':=Finset.sum_erase_add (W.solids c) (Function.update v e a) he
 have heq:(∑ f∈(W.solids c).erase e,Function.update v e a f)=
   ∑ f∈(W.solids c).erase e,v f:=by
  apply Finset.sum_congr rfl
  intro f hf
  exact Function.update_of_ne (Finset.mem_erase.mp hf).1 a v
 rw [heq] at hsum'
 simp only [Function.update_self] at hsum'
 unfold z3
 linarith
noncomputable def z100 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ):z1 Id C:=
 W.z136 (Function.update v e a)
theorem z856 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∈W.solids c)
  (ha:0≤ a) (hW:W.z6 v) :
  (W.z100 v e a).z6 (Function.update v e a):=by
 refine ⟨(W.z660 _).mpr ?_,
  W.z644 _ (fun d hd => (hW.2 d hd).1)⟩
 refine ⟨?_,hW.1.location_mem,hW.1.z43,?_⟩
 ·intro f hf
  by_cases hfe:f= e
  ·subst f; simpa using! ha
  ·simpa [Function.update_of_ne hfe] using! hW.1.value_nonneg f hf
 ·rw [hW.1.fluid_sum_eq]
  apply Finset.sum_congr rfl
  intro f hf
  have hfe:f≠e:=by
   intro h; subst f
   exact Finset.disjoint_left.mp (W.z397 c) he hf
  simp [Function.update_of_ne hfe]
theorem z508 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c d:C) (he:e∈W.solids c) (hdc:d≠c)
  (hd:d∈W.z0) (hW:W.z171 v) :
  (W.z100 v e a).deficits d= W.deficits d:=by
 change z34 _ _=_
 rw [W.z623 v e a d
  (fun h => Finset.disjoint_left.mp (W.z35 hdc) h he)]
 exact (z319 _ _ _ (hW d hd)).2.2.2 rfl
theorem z1475 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (e:Id) (a:ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z28 v) (ha:a≤ v e) (hv:W.z7 v w i U) :
  (W.z100 v e a).z7 (Function.update v e a) w i U:=by
 intro r
 apply le_trans (z270 W.live.toList v _
  (fun f hf => hW.value_nonneg f (Finset.mem_toList.mp hf)) ?_ r) (hv r)
 intro f _
 by_cases hfe:f= e
 ·subst f; simpa using! ha
 ·simp [Function.update_of_ne hfe]
theorem z1477 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (he:¬ IsPebble v e) (ha:a < 2/9) (c:C) :
  (W.z100 v e a).pebbles (Function.update v e a) c= W.pebbles v c:=by
 change ¬ (2/9:ℝ)≤ v e at he
 ext f
 by_cases hfe:f= e
 ·subst f; simp [z16,z100,IsPebble,not_le.mpr ha,he]
 ·simp [z16,z100,IsPebble,Function.update_of_ne hfe]
theorem z1476 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (he:¬ IsPebble v e) (ha:a < 2/9) :
  (W.z100 v e a).z5 (Function.update v e a)= W.z5 v:=by
 change ¬ (2/9:ℝ)≤ v e at he
 ext f
 by_cases hfe:f= e
 ·subst f; simp [z105,z100,IsPebble,not_le.mpr ha,he]
 ·simp [z105,z100,IsPebble,Function.update_of_ne hfe]
theorem z1217 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (c:C) (hc:c∈W.z0)
  (e:Id) (he:e∈W.solids c) (hne:¬ IsPebble v e) :
  (W.z2 v c:ℝ)*(2/9)+v e≤ W.z3 v c:=by
 have hsum:(W.z2 v c:ℝ)*(2/9)≤∑ f∈W.pebbles v c,v f:=by
  have hh:=Finset.sum_le_sum (s:=W.pebbles v c)
   (f:=fun _ => (2/9:ℝ)) (g:=v) (fun f hf => (W.z16 v c f).mp hf |>.2)
  simpa [z2] using! hh
 have hsub:W.pebbles v c⊆(W.solids c).erase e:=by
  intro f hf
  have h:=(W.z16 v c f).mp hf
  exact Finset.mem_erase.mpr ⟨fun hfe => hne (hfe ▸ h.2),h.1⟩
 have hsum2:(∑ f∈W.pebbles v c,v f)≤∑ f∈(W.solids c).erase e,v f:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro f hf _
  exact hW.value_nonneg f ((W.z8 c f).mp (Finset.mem_of_mem_erase hf)).1
 have heq:=Finset.sum_erase_add (W.solids c) v he
 have hfluid:=hW.z43 c hc
 unfold z3
 linarith
noncomputable def z68 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id):z1 Id C:=
 (W.z100 v e (1/9)).z92 (Function.update v e (1/9)) {e}
theorem z568 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (c:C) (hc:c∈W.z0)
  (e:Id) (he:e∈W.solids c) (hice:IsIce v e)
  (hp:4≤ W.z2 v c) :
  1≤(W.z68 v e).z3 (Function.update v e (1/9)) c:=by
 rw [z68,z241]
 change 1≤ W.z3 (Function.update v e (1/9)) c
 rw [W.z624 v e (1/9) c he]
 have hn:¬ IsPebble v e:=not_le.mpr hice.2
 have hval:=W.z1217 v hW.1 c hc e he hn
 have hp':(4:ℝ)≤ W.z2 v c:=by exact_mod_cast hp
 linarith
theorem z470 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) (he:e∈W.solids c) (hW:W.z6 v) :
  (W.z68 v e).z6 (Function.update v e (1/9)):=by
 apply z304
 ·exact W.z856 v e (1/9) c he (by norm_num) hW
 ·exact Finset.singleton_subset_iff.mpr ((W.z8 c e).mp he).1
@[simp] theorem z1833 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).live= W.live:=rfl
@[simp] theorem z1220 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).z0= W.z0:=rfl
theorem z367 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:IsIce v e) (c:C) :
  (W.z68 v e).pebbles (Function.update v e (1/9)) c= W.pebbles v c:=by
 rw [z68,z669]
 ·exact W.z1477 v e (1/9) (not_le.mpr he.2) (by norm_num) c
 ·intro f hf
  have hf':f= e:=Finset.mem_singleton.mp hf
  subst f
  norm_num [IsPebble]
theorem z455 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:IsIce v e) :
  (W.z68 v e).z5 (Function.update v e (1/9))= W.z5 v:=
 W.z1476 v e (1/9) (not_le.mpr he.2) (by norm_num)
theorem z454 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) :
  (W.z68 v e).ice (Function.update v e (1/9)) c=(W.ice v c).erase e:=by
 classical
 ext f
 by_cases hfe:f= e
 ·subst f; norm_num [ice,IsIce]
 ·simp [ice,IsIce,z68,z525,z100,hfe]
theorem z792 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  (W.z68 v e).registry= insert e W.registry:=by
 rw [z68,z348]
 ·simp [z100]
 ·exact Finset.singleton_subset_iff.mpr he
theorem z662 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) :
  (W.z68 v e).solids c=(W.solids c).erase e:=by
 rw [z68,z525]
 ext f
 simp [z100,and_comm]
theorem z664 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c d:C) (he:e∈W.solids c) (hdc:d≠c) :
  (W.z68 v e).z3 (Function.update v e (1/9)) d=
   W.z3 v d:=by
 rw [z68,z241]
 exact W.z623 v e (1/9) d
  (fun h => Finset.disjoint_left.mp (W.z35 hdc) h he)
theorem z791 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (e:Id) (he:IsIce v e)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z28 v) (hv:W.z7 v w i U) :
  (W.z68 v e).z7 (Function.update v e (1/9)) w i U:=
 W.z1475 v e (1/9) w i U hW (by linarith [he.1]) hv
def z98.z486 {S:Finset Id} {fluid τ:ℝ}
  {v v':Id→ ℝ} (p:z98 S fluid v τ)
  (h:∀ e∈S,v' e= v e):z98 S fluid v' τ where
 isolated:=p.isolated
 z179:=p.z179
 isolatedFluid:=p.isolatedFluid
 otherFluid:=p.otherFluid
 isolatedFluid_nonneg:=p.isolatedFluid_nonneg
 otherFluid_nonneg:=p.otherFluid_nonneg
 fluid_eq:=p.fluid_eq
 isolatedValue:=by
  have he:(∑ e∈p.isolated,v' e)=∑ e∈p.isolated,v e:=
   Finset.sum_congr rfl fun e he => h e (p.z179 he)
  rw [he]
  exact p.isolatedValue
 otherValue:=by
  have he:(∑ e∈S \ p.isolated,v' e)=∑ e∈S \ p.isolated,v e:=
   Finset.sum_congr rfl fun e he => h e (Finset.mem_sdiff.mp he).1
  rw [he]
  exact p.otherValue
 pebble_separation:=by
  intro first hf
  have hp:z44 S v first:=by
   refine ⟨hf.1,by simpa only [IsPebble,← h first hf.1] using! hf.2.1,?_⟩
   intro e he hpe
   have hpe':IsPebble v' e:=by simpa only [IsPebble,h e he] using! hpe
   have hh:=hf.2.2 e he hpe'
   simpa only [z86,h first hf.1,h e he] using! hh
  obtain ⟨hi,ho⟩:=p.pebble_separation first hp
  refine ⟨hi,?_⟩
  intro e he hpe hne
  apply ho e he _ hne
  simpa only [IsPebble,h e he] using! hpe
structure z123 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 z33:W.z56 v
 ice_solid:W.IceSolid v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
theorem z123.z68 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k)
  (c:C) (hc:c∈W.z0) (e:Id) (he:e∈W.solids c)
  (hice:IsIce v e) (hp:4≤ W.z2 v c) :
  (W.z68 v e).z123 (Function.update v e (1/9)) k:=by
 classical
 let Q:=W.z68 v e
 let v':=Function.update v e (1/9:ℝ)
 have hpeb:=W.z367 v e hice
 have hval:=W.z664 v e c
 have hclean:=W.z568 v hW c hc e he hice hp
 have hdiff:∀ d,Q.z3 v' d < 1→ d≠c:=by
  intro d hd hdc
  subst d
  exact not_lt_of_ge hclean hd
 have hidx:∀ d,d≠c→ e∉W.solids d:=
  fun d hdc hes => Finset.disjoint_left.mp (W.z35 hdc) hes he
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [W.z455 v e hice]
  exact h.pebbles_ge
 ·intro d hd
  change 2≤((W.z68 v e).pebbles v' d).card
  rw [hpeb]
  exact h.min_two d hd
 ·intro f hf hpf
  have hfe:f≠e:=by intro hh; subst f; norm_num [IsPebble] at hpf
  have hpf':IsPebble v f:=by simpa [Function.update_of_ne hfe,IsPebble] using! hpf
  obtain ⟨d,hd⟩:=h.z33 f hf hpf'
  exact ⟨d,by simpa [z1.z68,z100,z92,hfe] using! hd⟩
 ·intro f hf hif
  have hfe:f≠e:=by intro hh; subst f; norm_num [IsIce] at hif
  have hif':IsIce v f:=by simpa [Function.update_of_ne hfe,IsIce] using! hif
  obtain ⟨d,hd⟩:=h.ice_solid f hf hif'
  exact ⟨d,by simpa [z1.z68,z100,z92,hfe] using! hd⟩
 ·intro d hd
  rw [W.z454]
  exact (Finset.card_erase_le).trans (h.ice_unique d hd)
 ·intro d hd hh
  have hdc:=hdiff d hh
  change ((W.z68 v e).pebbles v' d).card=3
  rw [hpeb]
  exact h.deficient_three d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  obtain ⟨p⟩:=h.protection d hd (by rwa [hval d he hdc] at hh)
  have hn:=hidx d hdc
  have hs:(W.z68 v e).solids d= W.solids d:=by
   rw [W.z662,Finset.erase_eq_of_notMem hn]
  have hf:(W.z68 v e).fluid d= W.fluid d:=by
   simp [z1.z68,z100,z92,hn]
  unfold z20
  rw [hs,hf]
  exact ⟨p.z486 (fun f hfs => Function.update_of_ne (by intro hfe; subst f; exact hn hfs) _ _)⟩
 ·intro d hd hh
  have hdc:=hdiff d hh
  change ((W.z100 v e (1/9)).deficits d).length≤2
  rw [W.z508 v e (1/9) c d he hdc hd hW.2]
  exact h.entries_le d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  rw [hval d he hdc]
  exact h.value_gt d hd (by rwa [hval d he hdc] at hh)
theorem z663 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (h:W.z48 v) :
  (W.z68 v e).z48 (Function.update v e (1/9)):=by
 intro f hf hh
 by_cases hfe:f= e
 ·subst f
  simp [z68,z92]
 ·have hv:v f < (4/27:ℝ):=by simpa [Function.update_of_ne hfe] using! hh
  have ho:=h f hf hv
  simpa [z68,z100,z92,hfe] using! ho
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z147 (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (D:z37 Id) (value:Id→ ℝ),D.z102 value w i U A.card
omit [DecidableEq ι] in
theorem z147.of_view {Id:Type u} [LinearOrder Id]
  (D:z37 Id) (value:Id→ ℝ) (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hc:D.z102 value w i U A.card) :
  z147.{u} w i A U:=⟨Id,inferInstance,D,value,hc⟩
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] [DecidableEq C] in
theorem z88 (W Q:z1 Id C) (P:Id→ Prop)
  (hl:Q.live⊆W.live) (hr:Q.registry= W.registry)
  (hp:∀ e∈W.live,P e→ ∃ c,W.location e= some c) :
  ∀ e∈Q.live,P e→ ∃ c,Q.location e= some c:=by
 intro e he hpe
 obtain ⟨c,hc⟩:=hp e (hl he) hpe
 cases hq:Q.location e with
 | none =>
  have hQr:e∈Q.registry:=(Q.z54 e).mpr ⟨he,hq⟩
  rw [hr] at hQr
  have hWr:=((W.z54 e).mp hQr).2
  rw [hc] at hWr
  contradiction
 | some d => exact ⟨d,rfl⟩
theorem z938 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hS:S⊆W.registry):W.z92 v S= W:=by
 classical
 have hl:(fun e => if e∈S then none else W.location e)= W.location:=by
  funext e
  by_cases he:e∈S
  ·simp only [if_pos he]
   exact ((W.z54 e).mp (hS he)).2.symm
  ·exact if_neg he
 have hf:(fun c => W.fluid c+∑ e∈S ∩ W.solids c,v e)= W.fluid:=by
  funext c
  have hz:S ∩ W.solids c=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro e he
   obtain ⟨heS,hec⟩:=Finset.mem_inter.mp he
   have hr:=((W.z54 e).mp (hS heS)).2
   have hs:=((W.z8 c e).mp hec).2
   rw [hr] at hs
   cases hs
  simp only [hz,Finset.sum_empty,add_zero]
 unfold z92
 rw [hl,hf]
structure StageTwoCriticalCore (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 z33:W.z56 v
 ice_solid:W.IceSolid v
 true_water:W.z48 v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 two_early:∀ c∈W.z0,W.z2 v c=2→
  ∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k
 three_early:∀ c∈W.z0,W.z2 v c=3→
  ∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k
 two_clean:∀ c∈W.z0,W.z2 v c=2→ 1≤ W.z3 v c
 z104:∀ c∈W.z0,4≤ W.z2 v c→ 1≤ W.z3 v c
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 deficient_entry:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length=1
 deficit_le:∀ c∈W.z0,W.z3 v c < 1→
  z26 (W.z3 v c)≤ min (z187 γ) (1/27)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 frontier:W.z151 v k γ
structure z39 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ)
  : Prop extends W.StageTwoCriticalCore v k γ where
 ice_nonempty:(W.liveIce v).Nonempty
structure z132 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 clean:W.Clean v
 pebbles_gt:2*k < (W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 water_lt:W.z18 v < (4/27:ℝ)
structure z177 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 numerical:W.z78 v
 water_lt:W.z18 v < (1/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
structure z178 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 numerical:W.z78 v
 water_lt:W.z18 v < (4/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 two_deficit:∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ
structure z142 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 clean:W.Clean v
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 water_lt:W.z18 v < (2/9:ℝ)
def z149 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop:=
 W.z45 v k∨W.z177 v k
def z150 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop:=
 W.z32 v k γ∨W.z178 v k γ
inductive z40 where
 | deficitOrigin
 | cleanOrigin (gamma:ℝ)
 | critical (gamma:ℝ)
 | cleanIce
 | z59
 | pending
 | equalityDeficit
 | equalityCleanOrigin (gamma:ℝ)
 | equalityClean
def z15 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):z40→ Prop
 | .deficitOrigin => W.z45 v k
 | .cleanOrigin γ => W.z32 v k γ
 | .critical γ => W.z39 v k γ
 | .cleanIce => W.z108 v k
 | .z59 => W.z62 v k
 | .pending => W.z132 v k
 | .equalityDeficit => W.z177 v k
 | .equalityCleanOrigin γ => W.z178 v k γ
 | .equalityClean => W.z142 v k
def z98.weaken {S:Finset Id} {f τ τ':ℝ} {v:Id→ ℝ}
  (p:z98 S f v τ) (h:τ'≤τ):z98 S f v τ':=
 { p with isolatedValue:=h.trans p.isolatedValue,otherValue:=h.trans p.otherValue }
theorem z20.weaken (W:z1 Id C) (v:Id→ ℝ)
  {c:C} {τ τ':ℝ} (h:W.z20 v c τ) (hle:τ'≤τ) :
  W.z20 v c τ':=by
 obtain ⟨p⟩:=h
 exact ⟨p.weaken hle⟩
omit [LinearOrder Id] in
theorem z78.z242 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z78 v) (hW:W.z6 v) {c:C}
  (hc:c∈W.z0) (hd:W.z3 v c < 1) :
  (W.z2 v c=2∨W.z2 v c=3)∧(W.deficits c).length≤2:=by
 have hm:=h.min_two c hc
 have hp:=List.length_pos_iff.mpr (W.z296 v hW hc hd)
 have hcap:=h.capacity c hc hd
 omega
theorem z32.z630 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v)
  {c:C} (hc:c∈W.z0):z26 (W.z3 v c)≤(1/18:ℝ):=by
 by_cases hd:W.z3 v c < 1
 ·rcases (h.numerical.z242 W v hW hc hd).1 with hp | hp
  ·exact h.two_deficit c hc hp
  ·exact (h.three_deficit c hc hp).trans (z107 γ h.gamma_ge).2.2.2.1
 ·rw [(z71 _).mpr (le_of_not_gt hd)]
  norm_num
theorem z32.z82 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v):W.z260 v:=by
 refine ⟨⟨h.numerical.min_two,h.representation⟩,h.water_lt,
  fun c hc hd => (h.numerical.z242 W v hW hc hd).1,
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,
  fun c hc hd => (h.numerical.z242 W v hW hc hd).2,?_⟩
 intro c hc hd
 have hh:=h.z630 W v hW hc
 have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
 linarith
theorem z177.z87 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z177 v k):W.z433 v:=
 ⟨⟨h.numerical.min_two,h.representation⟩,by linarith [h.water_lt],
  h.protection,h.numerical.capacity,h.numerical.entry_lt⟩
theorem z178.z82 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z178 v k γ):W.z260 v:=by
 refine ⟨⟨h.numerical.min_two,h.representation⟩,h.water_lt,
  fun c hc _ => Or.inl (h.two_count c hc),
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,?_,?_⟩
 ·intro c hc hd
  have hh:=h.numerical.capacity c hc hd
  rw [h.two_count c hc] at hh
  omega
 ·intro c hc hd
  have hh:=h.two_deficit c hc (h.two_count c hc)
  have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
  linarith
theorem z142.z59 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z142 v k):W.z598 v:=
 ⟨⟨fun c hc => by rw [h.two_count c hc],h.representation⟩,h.clean,h.water_lt⟩
theorem z32.wlc (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v):W.WLC v:=
 z58.wlc W v (kind:=.z82) (h.z82 W v hW)
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [LinearOrder Id]
theorem z1393 {v:Id→ ℝ} {a b:Id}
  (hab:z86 v a b) (hba:z86 v b a):a= b:=by
 have hv:v a= v b:=le_antisymm (z244 hba) (z244 hab)
 exact le_antisymm ((z447 v a b hv).mp hab)
  ((z447 v b a hv.symm).mp hba)
theorem z335 (ids:List Id) (v:Id→ ℝ)
  (hs:ids.Pairwise (z86 v)) {a b:Id}
  (ha:a∈ids) (hb:b∈ids) (hne:a≠b) :
  z86 v a b↔ ids.idxOf a < ids.idxOf b:=by
 have hA:=List.idxOf_lt_length_of_mem ha
 have hB:=List.idxOf_lt_length_of_mem hb
 have hgetA:ids[ids.idxOf a]= a:=List.getElem_idxOf hA
 have hgetB:ids[ids.idxOf b]= b:=List.getElem_idxOf hB
 constructor
 ·intro hab
  by_contra hh
  have hneidx:ids.idxOf a≠ids.idxOf b:=fun he => hne ((List.idxOf_inj ha).mp he)
  have hlt:ids.idxOf b < ids.idxOf a:=by omega
  have hba:=(List.pairwise_iff_getElem.mp hs) _ _ hB hA hlt
  rw [hgetA,hgetB] at hba
  exact hne (z1393 hab hba)
 ·intro hlt
  have hh:=(List.pairwise_iff_getElem.mp hs) _ _ hA hB hlt
  simpa only [hgetA,hgetB] using! hh
theorem z500 (S:Finset Id) (v:Id→ ℝ)
  (e:Id) (he:e∈S) :
  (z4 v S.toList).idxOf e=
   (S.filter (fun a => a≠e∧z86 v a e)).card:=by
 classical
 let ids:=z4 v S.toList
 have hn:ids.Nodup:=z38 v S.nodup_toList
 have hm:e∈ids:=by simp [ids,he]
 have hs:(ids.take (ids.idxOf e)).toFinset= S.filter (fun a => a≠e∧z86 v a e):=by
  ext a
  simp only [List.mem_toFinset,Finset.mem_filter]
  constructor
  ·intro ha
   have haL:a∈ids:=List.mem_of_mem_take ha
   have hlt:=(List.mem_take_iff_idxOf_lt haL).mp ha
   have hne:a≠e:=by intro hh; subst a; omega
   exact ⟨by simpa [ids] using! haL,hne,
    (z335 ids v (z155 v S.toList) haL hm hne).mpr hlt⟩
  ·rintro ⟨ha,hne,hab⟩
   have haL:a∈ids:=by simp [ids,ha]
   exact (List.mem_take_iff_idxOf_lt haL).mpr
    ((z335 ids v (z155 v S.toList) haL hm hne).mp hab)
 rw [← hs,List.toFinset_card_of_nodup hn.take,List.length_take,
  Nat.min_eq_left (List.idxOf_lt_length_of_mem hm).le]
theorem z1394 (oldValue newValue:Id→ ℝ)
  {a b:Id} (hab:z86 newValue a b)
  (ha:newValue a≤ oldValue a) (hb:newValue b= oldValue b) :
  z86 oldValue a b:=by
 rcases hab with hh | ⟨hv,hkey⟩
 ·exact Or.inl (by linarith)
 ·rcases lt_or_eq_of_le ha with hlt | he
  ·exact Or.inl (by linarith)
  ·exact Or.inr ⟨by linarith,hkey⟩
theorem z401 (S T:Finset Id)
  (v v':Id→ ℝ) (hTS:T⊆S) (hv:∀ a∈T,v' a≤ v a)
  (e:Id) (he:e∈T) (hfixed:v' e= v e) :
  (z4 v' T.toList).idxOf e+
   ((S \ T).filter (fun a => (z4 v S.toList).idxOf a <
    (z4 v S.toList).idxOf e)).card≤
   (z4 v S.toList).idxOf e:=by
 classical
 let P:=S.filter (fun a => a≠e∧z86 v a e)
 let Q:=T.filter (fun a => a≠e∧z86 v' a e)
 have hsub:Q⊆P ∩ T:=by
  intro a ha
  obtain ⟨ha,hn,hab⟩:=Finset.mem_filter.mp ha
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
   ⟨hTS ha,hn,z1394 v v' hab (hv a ha) hfixed⟩,ha⟩
 have hdel:(S \ T).filter (fun a => (z4 v S.toList).idxOf a <
   (z4 v S.toList).idxOf e)= P \ T:=by
  ext a
  simp only [Finset.mem_filter,Finset.mem_sdiff,P]
  constructor
  ·rintro ⟨⟨ha,han⟩,hlt⟩
   have hne:a≠e:=fun hh => han (hh ▸ he)
   exact ⟨⟨ha,hne,(z335 _ v (z155 v S.toList)
    (by simp [ha]) (by simp [hTS he]) hne).mpr hlt⟩,han⟩
  ·rintro ⟨⟨ha,hne,hab⟩,han⟩
   exact ⟨⟨ha,han⟩,(z335 _ v (z155 v S.toList)
    (by simp [ha]) (by simp [hTS he]) hne).mp hab⟩
 rw [hdel,z500 T v' e he,
  z500 S v e (hTS he)]
 change Q.card+(P \ T).card≤ P.card
 have hh:=Finset.card_le_card hsub
 have hc:=Finset.card_sdiff_add_card_inter P T
 omega
theorem z336 (S T:Finset Id) (v v':Id→ ℝ)
  (hTS:T⊆S) (hv:∀ a∈T,v' a≤ v a) (e z:Id) (he:e∈T)
  (hfixed:v' e= v e) (hz:z∈S) (hzn:z∉T) {k:ℕ}
  (her:(z4 v S.toList).idxOf e < k)
  (hzr:(z4 v S.toList).idxOf z < k) :
  (z4 v' T.toList).idxOf e < k-1:=by
 classical
 have hh:=z401 S T v v' hTS hv e he hfixed
 by_cases hsmall:(z4 v S.toList).idxOf e < k-1
 ·omega
 ·have hne:z≠e:=fun heq => hzn (heq ▸ he)
  have hneidx:(z4 v S.toList).idxOf z≠(z4 v S.toList).idxOf e:=
   fun heq => hne ((List.idxOf_inj (by simp [hz])).mp heq)
  have hlt:(z4 v S.toList).idxOf z < (z4 v S.toList).idxOf e:=by omega
  have hp:0 < ((S \ T).filter (fun a => (z4 v S.toList).idxOf a <
    (z4 v S.toList).idxOf e)).card:=
   Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,hzn⟩,hlt⟩⟩
  omega
def z240 (S:Finset Id) (v v':Id→ ℝ) (γ:ℝ):Prop:=
 ∀ e∈S,v' e= v e∨v' e≤γ∨(5/18:ℝ) < v' e
omit [LinearOrder Id] in
theorem z240.fixed {S:Finset Id} {v v':Id→ ℝ} {γ:ℝ}
  (h:z240 S v v' γ) {e:Id} (he:e∈S)
  (hγ:γ < v' e) (hb:v' e≤(5/18:ℝ)):v' e= v e:=by
 rcases h e he with hh | hh | hh
 ·exact hh
 ·exact False.elim (not_lt_of_ge hh hγ)
 ·exact False.elim (not_lt_of_ge hb hh)
omit [LinearOrder Id] in
theorem z197 (S:Finset Id) (v:Id→ ℝ) (γ:ℝ) :
  z240 S v v γ:=fun _ _ => Or.inl rfl
theorem z940 (S:Finset Id) (v:Id→ ℝ) (γ a:ℝ)
  (q:Id) (ha:a≤γ):z240 S v (Function.update v q a) γ:=by
 classical
 intro e _
 by_cases he:e=q
 ·subst e; exact Or.inr (Or.inl (by simpa using! ha))
 ·exact Or.inl (Function.update_of_ne he _ _)
namespace z1
variable {C D:Type*}
theorem z526 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ)
  (hγ:0≤γ):W.z151 v k γ↔
   ∀ e∈W.live,γ < v e→ v e≤(5/18:ℝ)→
    (z4 v W.live.toList).idxOf e < k:=by
 constructor
 ·intro h e he hv hb
  have hg:=List.getElem?_idxOf (show e∈z4 v W.live.toList by simp [he])
  by_contra hr
  have hh:=h _ (Nat.le_of_not_gt hr)
  simp only [z10,z29,hg,Option.map_some,Option.getD_some] at hh
  exact not_lt_of_ge hb (hh hv)
 ·intro h r hr hv
  by_contra hb
  cases hg:(z4 v W.live.toList)[r]? with
  | none =>
   simp only [z10,z29,hg,Option.map_none,Option.getD_none] at hv
   linarith
  | some e =>
   have he:e∈W.live:=by simpa using! List.mem_of_getElem? hg
   have hi:=idxOf_eq_of_getElem? (z38 v W.live.nodup_toList) hg
   have hve:γ < v e:=by simpa only [z10,z29,hg,Option.map_some,Option.getD_some] using! hv
   have hbe:v e≤(5/18:ℝ):=by
    simpa only [z10,z29,hg,Option.map_some,Option.getD_some] using! le_of_not_gt hb
   have hh:=h e he hve hbe
   omega
theorem z151.z210 (W:z1 Id C) (Q:z1 Id D)
  (v v':Id→ ℝ) {k:ℕ} {γ:ℝ} (h:W.z151 v k γ) (hγ:0≤γ)
  (hl:Q.live⊆W.live) (hv:∀ e∈Q.live,v' e≤ v e)
  (hsafe:z240 Q.live v v' γ)
  (hdel:∃ z∈W.live,z∉Q.live∧(z4 v W.live.toList).idxOf z < k) :
  Q.z151 v' (k-1) γ:=by
 apply (Q.z526 v' (k-1) γ hγ).mpr
 intro e he hev heb
 have hf:=hsafe.fixed he hev heb
 have her:=(W.z526 v k γ hγ).mp h e (hl he) (hf ▸ hev) (hf ▸ heb)
 obtain ⟨z,hz,hzn,hzr⟩:=hdel
 exact z336 W.live Q.live v v' hl hv e z he hf hz hzn her hzr
theorem z151.z1035 (W:z1 Id C) (Q:z1 Id D)
  (v v':Id→ ℝ) {k:ℕ} {γ:ℝ} (h:W.z151 v k γ) (hγ:0≤γ)
  (hl:Q.live⊆W.live) (hv:∀ e∈Q.live,v' e≤ v e)
  (hsafe:z240 Q.live v v' γ)
  (hexpose:(5/18:ℝ) < z10 W.live.toList v (k-1)) :
  Q.z151 v' (k-1) γ:=by
 apply (Q.z526 v' (k-1) γ hγ).mpr
 intro e he hev heb
 have hf:=hsafe.fixed he hev heb
 have her:=(W.z526 v k γ hγ).mp h e (hl he) (hf ▸ hev) (hf ▸ heb)
 have hrne:(z4 v W.live.toList).idxOf e≠k-1:=by
  intro hh
  have hg:=List.getElem?_idxOf (show e∈z4 v W.live.toList by simp [hl he])
  rw [hh] at hg
  have heq:z10 W.live.toList v (k-1)= v e:=by simp [z10,z29,hg]
  rw [heq,← hf] at hexpose
  exact not_lt_of_ge heb hexpose
 have hh:=z401 W.live Q.live v v' hl hv e he hf
 omega
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z424 (W G:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hnum:W.z78 v) (hrepW:W.z25 v)
  (hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hS:S⊆G.solids X) (hγ:∀ c∈G.z0.erase X,0≤γ c) :
  let V:=G.z11 v X S route γ
  V.z78 v∧V.z25 v∧
  V.z18 v≤ W.z18 v∧
  (∀ c∈V.z0,W.z3 v c≤ V.z3 v c)∧
  (∀ c∈V.z0,(V.deficits c).length≤(W.deficits c).length)∧
  (∀ c∈V.z0,V.z3 v c < 1→
   V.solids c= G.solids c∧V.z2 v c= W.z2 v c)∧
  (∀ c∈V.z0,V.z3 v c < 1→
   ∀ τ,W.z20 v c τ→ V.z20 v c τ)∧
  (∀ c∈V.z0,z26 (V.z3 v c)≤
   z26 (W.z3 v c)):=by
 let V:=G.z11 v X S route γ
 have hGrep:G.z25 v:=he.z315 hrepW
 have hrep:V.z25 v:=G.z200 v X S route γ hGrep
 have hold:∀ c∈V.z0,c∈W.z0:=by
  intro c hc
  exact he.z0 ▸ Finset.mem_of_mem_erase hc
 have hne:∀ c∈V.z0,c≠X:=fun _ hc => (Finset.mem_erase.mp hc).1
 have hGG:∀ c∈V.z0,W.z3 v c≤ G.z3 v c:=
  fun c hc => he.gain c (hne c hc)
 have hVG:∀ c∈V.z0,G.z3 v c≤ V.z3 v c:=
  fun c hc => G.z280 v X S route γ c hG.1 hS hc (hγ c hc)
 have hgain:∀ c∈V.z0,W.z3 v c≤ V.z3 v c:=
  fun c hc => (hGG c hc).trans (hVG c hc)
 have hmin:∀ c∈V.z0,2≤ V.z2 v c:=by
  intro c hc
  have hs:=G.z504 v X S route γ hS hc
  rw [(G.z65 v hGrep c).symm,(V.z65 v hrep c).symm] at hs
  have hcG:2≤ G.z2 v c:=by rw [he.pebbleCounts c]; exact hnum.min_two c (hold c hc)
  exact hcG.trans (Finset.card_le_card hs)
 have hwater:V.z18 v≤ W.z18 v:=by
  have hh:=G.z146 V v v (Finset.sdiff_subset)
   (fun _ _ => le_rfl) (fun _ _ _ => rfl)
  have hw:G.z18 v= W.z18 v:=by simp only [z18,he.live]
  exact hh.trans_eq hw
 have hlen:∀ c∈V.z0,(V.deficits c).length≤(W.deficits c).length:=
  fun c hc => (G.z405 v X S route γ c hG hS hc (hγ c hc)).trans
   (he.z245 c (hold c hc) (hne c hc))
 have hsameSolids:∀ c∈V.z0,V.z3 v c < 1→ V.solids c= G.solids c:=by
  intro c hc hd
  have hz:((G.solids X \ S).filter (fun e => route e= c))=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro e hee
   have hex:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hee).1).1
   have hp:IsPebble v e:=(hGrep e ((z8 G X e).mp hex).1).mp
    ⟨X,((z8 G X e).mp hex).2⟩
   have hsum:v e≤∑ j∈(G.solids X \ S).filter (fun e => route e= c),v j:=
    Finset.single_le_sum (fun j hj => hG.1.value_nonneg j ((z8 G X j).mp
     (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1).1) hee
   have hbase:=hbase c (hold c hc)
   have hgg:=hGG c hc
   have hgam:=hγ c hc
   rw [G.z450 v X S route γ c hS hc] at hd
   change (2/9:ℝ)≤ v e at hp
   linarith
  change (G.z11 v X S route γ).solids c=_
  rw [z226,z186 G X S route γ hc,hz,Finset.union_empty]
  exact Finset.sdiff_eq_self_of_disjoint ((G.z35 (hne c hc)).mono_right hS)
 have hsame:∀ c∈V.z0,V.z3 v c < 1→ V.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [hsameSolids c hc hd]
  exact he.pebbleCounts c
 have hprotect:∀ c∈V.z0,V.z3 v c < 1→
   ∀ τ,W.z20 v c τ→ V.z20 v c τ:=by
  intro c hc hd τ hp
  obtain ⟨p⟩:=he.protection c (hne c hc) τ hp
  unfold z20
  rw [hsameSolids c hc hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 have hdef:∀ c∈V.z0,z26 (V.z3 v c)≤
   z26 (W.z3 v c):=by
  intro c hc
  unfold z26
  exact max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)
 have hN:V.z78 v:=by
  refine ⟨hmin,?_,?_,?_⟩
  ·intro c hc hd
   have hh:=hnum.capacity c (hold c hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   rw [hsame c hc hd]
   omega
  ·intro c hc d hd
   have hb:=he.entries_lt c (hold c hc) (hne c hc) (2/27) (hnum.entry_lt c (hold c hc))
   have hh:=z192 (G.deficits c) (G.z3 v c)
    (G.z160 v X S route γ c) (2/27) (hG.2 c (Finset.mem_of_mem_erase hc))
    (G.z380 v X S route γ c hG.1 hS (hne c hc) (hγ c hc)) hb
   change d∈(G.z11 v X S route γ).deficits c at hd
   rw [G.z195 v X S route γ c hc] at hd
   exact hh d hd
  ·intro c hc hp
   by_cases hd:V.z3 v c < 1
   ·have hpW:W.z2 v c=3:=(hsame c hc hd).symm.trans hp
    exact (hdef c hc).trans (hnum.three_deficit c (hold c hc) hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    norm_num
 exact ⟨hN,hrep,hwater,hgain,hlen,
  fun c hc hd => ⟨hsameSolids c hc hd,hsame c hc hd⟩,hprotect,hdef⟩
theorem z596 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a b c:Id) (route:Id→ C) (f:C→ ℝ)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
  ((W.z11 v X {a,b,c} route f).z5 v).card+3=(W.z5 v).card:=by
 classical
 have hp:∀e∈({a,b,c}:Finset Id),e∈W.z5 v:=by
  intro e he
  have heP:e∈W.pebbles v X:=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl | rfl <;> assumption
  obtain ⟨hs,hp⟩:=(W.z16 v X e).mp heP
  exact (W.z105 v e).mpr ⟨((W.z8 X e).mp hs).1,hp⟩
 have hcard:({a,b,c}:Finset Id).card=3:=by simp [hab,hac,hbc]
 have hle:=Finset.card_le_card hp
 rw [hcard] at hle
 rw [W.z246 _ v {a,b,c} rfl,Finset.card_sdiff_of_subset hp,hcard]
 omega
theorem z45.z824 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (hk:0<k) (hcard:W.z0.card=k) (X:C) (a b c:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (route:Id→ C) (f:C→ ℝ)
  (hr:∀e∈W.solids X\{a,b,c},route e∈W.z0.erase X)
  (hf:∀c∈W.z0.erase X,0≤f c)
  (hsum:(∑c∈W.z0.erase X,f c)=W.fluid X) :
  let V:=W.z11 v X {a,b,c} route f
  V.z6 v∧V.z149 v (k-1)∧
   V.live=W.live\{a,b,c}∧V.registry=W.registry∧V.z0=W.z0.erase X∧
   V.z0.card=k-1∧(V.z5 v).card+3=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b,c} route f
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have hcs:=(W.z16 v X c).mp hc
 have hS:({a,b,c}:Finset Id)⊆W.solids X:=
  Finset.insert_subset has.1 (Finset.insert_subset hbs.1 (Finset.singleton_subset_iff.mpr hcs.1))
 have hVW:V.z6 v:=W.z214 v X {a,b,c} route f hW hX hS hr hf hsum
 have hbase:∀c∈W.z0,(8/9:ℝ)≤W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 obtain ⟨hN,hrep,hWater,hGain,_,hSame,hProt,hDef⟩:=
  W.z424 W v X {a,b,c} route f h.numerical h.representation hbase
   (z113.refl W v X) hW hS hf
 have hP:(V.z5 v).card+3=(W.z5 v).card:=
  W.z596 v X a b c route f ha hb hc hab hac hbc
 have hPge:2*(k-1)≤(V.z5 v).card:=by have:=h.pebbles_gt; omega
 have hVcard:V.z0.card=k-1:=by
  change (W.z0.erase X).card=k-1
  rw [Finset.card_erase_of_mem hX,hcard]
 have hProt':∀c∈V.z0,V.z3 v c<1→ V.z20 v c (4/9):=by
  intro c hc hd
  exact hProt c hc hd (4/9) (h.protection c (Finset.mem_of_mem_erase hc) ((hGain c hc).trans_lt hd))
 have hmax:z10 V.live.toList v 0 < (5/9:ℝ):=by
  change z10 (W.live\{a,b,c}).toList v 0 < _
  rw [z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈({a,b,c}:Finset Id)))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have htype:V.z149 v (k-1):=by
  by_cases hgt:2*(k-1)<(V.z5 v).card
  ·exact Or.inl ⟨hrep,hgt,hN,hWater.trans_lt h.water_lt,hProt',hmax⟩
  ·have heq:(V.z5 v).card=2*(k-1):=by omega
   have htwo:=V.z172 v hVW.1 hrep (by rw [hVcard]; exact heq) hN.min_two
   exact Or.inr ⟨heq,htwo,hrep,hN,hWater.trans_lt h.water_lt,hProt',hmax⟩
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b,c} route f
  (W.z190 {a,b,c} X hS),rfl,hVcard,hP⟩
theorem z32.z824 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.z32 v k frozen) (hW:W.z6 v)
  (hk:0<k) (hcard:W.z0.card=k) (X:C) (a b c:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (haEarly:(z4 v W.live.toList).idxOf a < k)
  (route:Id→ C) (f:C→ ℝ)
  (hr:∀e∈W.solids X\{a,b,c},route e∈W.z0.erase X)
  (hf:∀c∈W.z0.erase X,0≤f c)
  (hsum:(∑c∈W.z0.erase X,f c)=W.fluid X) :
  let V:=W.z11 v X {a,b,c} route f
  V.z6 v∧V.z150 v (k-1) frozen∧
   V.live=W.live\{a,b,c}∧V.registry=W.registry∧V.z0=W.z0.erase X∧
   V.z0.card=k-1∧(V.z5 v).card+3=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b,c} route f
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have hcs:=(W.z16 v X c).mp hc
 have hS:({a,b,c}:Finset Id)⊆W.solids X:=
  Finset.insert_subset has.1 (Finset.insert_subset hbs.1 (Finset.singleton_subset_iff.mpr hcs.1))
 have hVW:V.z6 v:=W.z214 v X {a,b,c} route f hW hX hS hr hf hsum
 have hbase:∀c∈W.z0,(8/9:ℝ)≤W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v hW) c hc
 obtain ⟨hN,hrep,hWater,hGain,_,hSame,hProt,hDef⟩:=
  W.z424 W v X {a,b,c} route f h.numerical h.representation hbase
   (z113.refl W v X) hW hS hf
 have hP:(V.z5 v).card+3=(W.z5 v).card:=
  W.z596 v X a b c route f ha hb hc hab hac hbc
 have hPge:2*(k-1)≤(V.z5 v).card:=by have:=h.pebbles_gt; omega
 have hVcard:V.z0.card=k-1:=by
  change (W.z0.erase X).card=k-1
  rw [Finset.card_erase_of_mem hX,hcard]
 have hProt':∀c∈V.z0,V.z3 v c<1→ V.z20 v c (z42 frozen):=by
  intro c hc hd
  exact hProt c hc hd (z42 frozen) (h.protection c (Finset.mem_of_mem_erase hc) ((hGain c hc).trans_lt hd))
 have hmax:z10 V.live.toList v 0 < 1-z42 frozen:=by
  change z10 (W.live\{a,b,c}).toList v 0 < _
  rw [z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈({a,b,c}:Finset Id)))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have ht:∀c∈V.z0,V.z2 v c=2→ z26 (V.z3 v c)≤(1/18:ℝ):=by
  intro c hc hp
  by_cases hd:V.z3 v c<1
  ·exact (hDef c hc).trans (h.two_deficit c (Finset.mem_of_mem_erase hc) ((hSame c hc hd).2.symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 have hth:∀c∈V.z0,V.z2 v c=3→ z26 (V.z3 v c)≤ z187 frozen:=by
  intro c hc hp
  by_cases hd:V.z3 v c<1
  ·exact (hDef c hc).trans (h.three_deficit c (Finset.mem_of_mem_erase hc) ((hSame c hc hd).2.symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]
   have hh:=(z107 frozen h.gamma_ge).2.2.1; linarith
 have htype:V.z150 v (k-1) frozen:=by
  by_cases hgt:2*(k-1)<(V.z5 v).card
  ·have hFront:=h.frontier.z210 W V v v (by linarith [h.gamma_ge]) Finset.sdiff_subset
    (fun _ _ => le_rfl) (z197 _ _ _)
    ⟨a,((W.z8 X a).mp has.1).1,by simp [V],haEarly⟩
   exact Or.inl ⟨h.gamma_ge,hrep,hgt,hN,hWater.trans_lt h.water_lt,hProt',hmax,ht,hth,hFront⟩
  ·have heq:(V.z5 v).card=2*(k-1):=by omega
   have htwo:=V.z172 v hVW.1 hrep (by rw [hVcard]; exact heq) hN.min_two
   exact Or.inr ⟨h.gamma_ge,heq,htwo,hrep,hN,hWater.trans_lt h.water_lt,hProt',hmax,ht,hth⟩
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b,c} route f
  (W.z190 {a,b,c} X hS),rfl,hVcard,hP⟩
omit [LinearOrder Id] [DecidableEq C] in
theorem z426 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hp:2*k < (W.z5 v).card) (rule:z31)
  (hr:rule≠.r3):rule.level*k+1≤(W.z5 v).card:=by
 cases rule with
 | r0 => simp only [z31.level]; omega
 | r1 => simp only [z31.level]; omega
 | r2 => simp only [z31.level]; omega
 | r3 => exact (hr rfl).elim
omit [LinearOrder Id] [DecidableEq C] in
theorem z836 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k) (hp:2*k≤(W.z5 v).card) :
  z31.r1.level*k+1≤(W.z5 v).card:=by
 simp only [z31.level]
 omega
omit [DecidableEq C] in
theorem z840 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (rule:z31) (hpebbles:rule.level*k+1≤(W.z5 v).card)
  (hsolid:W.z56 v) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∀ j:Fin (rule.level*k+1),
    let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
    IsPebble v e∧W.z49 {e}:=by
 classical
 have hp:=hpebbles
 have hcard:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:rule.level*k+1≤(z4 v W.live.toList).length:=by
  simpa only [z85,Finset.length_toList] using! hp.trans hcard
 refine ⟨hlen,?_⟩
 intro j
 let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
 have hel:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp
  (List.getElem_mem (lt_of_lt_of_le j.isLt hlen)))
 have hpe:IsPebble v e:=(W.z64 v e hel).mpr (by
  rw [(z38 v W.live.nodup_toList).idxOf_getElem]
  exact j.isLt.trans_le hp)
 obtain ⟨c,hc⟩:=hsolid e hel hpe
 refine ⟨hpe,?_⟩
 intro q hq
 have heq:q= e:=Finset.mem_singleton.mp hq
 subst q
 exact ⟨hel,c,hc⟩
theorem z695 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (rule:z31) (hpebbles:rule.level*k+1≤(W.z5 v).card)
  (hsolid:W.z56 v) (hk:0 < k)
  (hcard:W.z0.card= k) (hW:W.z28 v) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   (∀ j:Fin (rule.level*k+1),
    let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
    IsPebble v e∧W.z49 {e})∧
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)∧
    (∀ s,(q s).val≤ rule.level*(k-1)+s.val)∧
    (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
     (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s)):=by
 classical
 obtain ⟨hlen,hp⟩:=W.z840 v rule hpebbles hsolid
 have ho:∀ j:Fin (rule.level*k+1),∃ c∈W.z0,
   (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c:=by
  intro j
  let e:=(z4 v W.live.toList)[j.val]' (lt_of_lt_of_le j.isLt hlen)
  obtain ⟨hel,c,hc⟩:=(hp j).2 e (Finset.mem_singleton_self e)
  exact ⟨c,hW.location_mem _ hel c hc,(z8 W c _).mpr ⟨hel,hc⟩⟩
 obtain ⟨X,hX,q,hm,hcar,hbound,_,hfirst⟩:=W.z815
  (z4 v W.live.toList) rule.level k hk hcard hlen
  (z38 v W.live.nodup_toList) ho
 exact ⟨hlen,hp,X,hX,q,hm,hcar,hbound,hfirst⟩
structure z131 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) where
 carrier:C
 mem:carrier∈W.z0
 hlen:2*k+1≤(z4 v W.live.toList).length
 q:Fin 3→ Fin (2*k+1)
 mono:StrictMono q
 own:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.pebbles v carrier
 bound:∀ s,(q s).val≤2*(k-1)+s.val
 first:∀ s,((Finset.univ.filter (fun j:Fin (2*k+1) =>
  (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids carrier)).sort)[s.val]?= some (q s)
theorem z822 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0 < k) (hcard:W.z0.card= k) (hW:W.z28 v)
  (hsolid:W.z56 v) (hp:2*k < (W.z5 v).card) :
  Nonempty (W.z131 v k):=by
 classical
 obtain ⟨hlen,hfull,X,hX,q,hm,hown,hbound,hfirst⟩:=
  W.z695 v .r2 (by simpa only [z31.level] using! hp) hsolid hk hcard hW
 refine ⟨⟨X,hX,hlen,q,hm,?_,hbound,hfirst⟩⟩
 intro s
 exact (W.z16 v X _).mpr ⟨hown s,(hfull (q s)).1⟩
namespace z131
variable {W:z1 Id C} {v:Id→ ℝ} {k:ℕ}
noncomputable def item (h:W.z131 v k) (s:Fin 3):Id:=
 (z4 v W.live.toList)[(h.q s).val]'(lt_of_lt_of_le (h.q s).isLt h.hlen)
theorem item_mem (h:W.z131 v k) (s:Fin 3) :
  h.item s∈W.pebbles v h.carrier:=h.own s
theorem z282 (h:W.z131 v k) (s:Fin 3):h.item s∈W.live:=
 ((W.z8 h.carrier _).mp ((W.z16 v h.carrier _).mp (h.item_mem s)).1).1
theorem z201 (h:W.z131 v k) (s:Fin 3) :
  (z4 v W.live.toList).idxOf (h.item s)=(h.q s).val:=
 (z38 v W.live.nodup_toList).idxOf_getElem _ _
theorem z281 (h:W.z131 v k):Function.Injective h.item:=by
 intro s t he
 have hr:=congrArg (z4 v W.live.toList).idxOf he
 rw [h.z201,h.z201] at hr
 exact h.mono.injective (Fin.ext hr)
theorem z747 (h:W.z131 v k) (e:Id) (he:e∈W.solids h.carrier) :
  (h.q 0).val≤(z4 v W.live.toList).idxOf e:=by
 classical
 let ids:=z4 v W.live.toList
 by_cases hr:ids.idxOf e < 2*k+1
 ·let j:Fin (2*k+1):=⟨ids.idxOf e,hr⟩
  let F:=Finset.univ.filter (fun t:Fin (2*k+1) =>
   ids[t.val]'(lt_of_lt_of_le t.isLt h.hlen)∈W.solids h.carrier)
  have heids:e∈ids:=by
   exact (z47 v _ e).mpr (Finset.mem_toList.mpr ((W.z8 h.carrier e).mp he).1)
  have hj:j∈F:=by
   simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
   simpa only [j,List.getElem_idxOf (List.idxOf_lt_length_of_mem heids)] using! he
  have hfirst:(F.sort)[0]?= some (h.q 0):=h.first 0
  have hpos:0 < (F.sort).length:=List.length_pos_of_mem (List.mem_of_getElem? hfirst)
  have heq:(F.sort)[0]'hpos= h.q 0:=by
   exact Option.some.inj ((List.getElem?_eq_getElem hpos).symm.trans hfirst)
  have hmin:h.q 0≤ j:=by
   rw [← heq,Finset.sorted_zero_eq_min']
   exact Finset.min'_le _ _ hj
  exact hmin
 ·have hh:=(h.q 0).isLt
  change (h.q 0).val≤ ids.idxOf e
  omega
theorem z723 (h:W.z131 v k) {γ:ℝ}
  (hI:W.StageTwoCriticalCore v k γ) (hlate:k≤(h.q 0).val) :
  4≤ W.z2 v h.carrier:=by
 have hm:=hI.min_two h.carrier h.mem
 by_contra hh
 have hs (e:Id) (he:e∈W.pebbles v h.carrier) :
   k≤(z4 v W.live.toList).idxOf e:=
  hlate.trans (h.z747 e ((W.z16 v h.carrier e).mp he).1)
 by_cases hp:W.z2 v h.carrier=2
 ·exact (not_lt_of_ge (hs _ (h.item_mem 0))) (hI.two_early h.carrier h.mem hp _ (h.item_mem 0))
 ·have hp3:W.z2 v h.carrier=3:=by omega
  obtain ⟨e,he,hr⟩:=hI.three_early h.carrier h.mem hp3
  exact not_lt_of_ge (hs e he) hr
end z131
end z1
noncomputable def z821 {G Id:Type*} [DecidableEq G] [DecidableEq Id]
  (real:List G) (ids:List Id) (a b c:Id) (k:ℕ)
  (hk:0 < k) (hreal:real.Nodup) (hids:ids.Nodup)
  (ha:a∈ids) (hb:b∈ids) (hc:c∈ids)
  (hab:ids.idxOf a < ids.idxOf b) (hbc:ids.idxOf b < ids.idxOf c)
  (hba:ids.idxOf a≤2*k-2) (hbb:ids.idxOf b≤2*k-1)
  (hcb:ids.idxOf c≤2*k) :
  z83 real ids
   (fun g => decide (g∈z22 real (z12 k .r2)))
   (fun e => decide (e∈({a,b,c}:Finset Id))):=by
 let f:ℕ→ ℕ:=fun r => if r=2*k-2 then ids.idxOf a else if r=2*k-1 then ids.idxOf b else ids.idxOf c
 have h01:2*k-2≠2*k-1:=by omega
 have h02:2*k-2≠2*k:=by omega
 have h12:2*k-1≠2*k:=by omega
 have f0:f (2*k-2)= ids.idxOf a:=by simp [f]
 have f1:f (2*k-1)= ids.idxOf b:=by simp [f,Ne.symm h01]
 have f2:f (2*k)= ids.idxOf c:=by simp [f,Ne.symm h02,Ne.symm h12]
 have hmap:∀ r∈z12 k .r2,f r∈[ids.idxOf a,ids.idxOf b,ids.idxOf c]:=by
  intro r hr
  simp only [z12,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [f0,f1,f2]
 have hinj:∀ r∈z12 k .r2,∀ s∈z12 k .r2,f r=f s→ r=s:=by
  intro r hr s hs he
  simp only [z12,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
   simp only [f0,f1,f2] at he ⊢ <;> omega
 have hle:∀ r∈z12 k .r2,f r≤ r:=by
  intro r hr
  simp only [z12,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  ·exact f0 ▸ hba
  ·exact f1 ▸ hbb
  ·exact f2 ▸ hcb
 have hfull:∀ r∈[ids.idxOf a,ids.idxOf b,ids.idxOf c],r < ids.length:=by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  ·exact List.idxOf_lt_length_of_mem ha
  ·exact List.idxOf_lt_length_of_mem hb
  ·exact List.idxOf_lt_length_of_mem hc
 have hp:z22 ids [ids.idxOf a,ids.idxOf b,ids.idxOf c]=[a,b,c]:=by
  simp [z22,List.getElem?_idxOf ha,List.getElem?_idxOf hb,List.getElem?_idxOf hc]
 have cert:=z416 real ids (z12 k .r2)
  [ids.idxOf a,ids.idxOf b,ids.idxOf c] f hreal hids (List.length_pos_of_mem ha) hmap hinj hle hfull
 simpa only [hp,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using! cert
namespace z1
namespace z131
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {W:z1 Id C} {v:Id→ ℝ} {k:ℕ}
noncomputable def z795 (h:W.z131 v k) {m:ℕ}
  (U:Finset (Fin m)) (hk:0 < k) :
  z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z22 (z17 U) (z12 k .r2)))
   (fun e => decide (e∈({h.item 0,h.item 1,h.item 2}:Finset Id))):=by
 apply z821 _ _ _ _ _ _ hk (z145 U)
  (z38 v W.live.nodup_toList)
  (by simp [h.z282 0]) (by simp [h.z282 1]) (by simp [h.z282 2])
 ·rw [h.z201,h.z201]; exact h.mono (by decide)
 ·rw [h.z201,h.z201]; exact h.mono (by decide)
 ·rw [h.z201]; have hh:=h.bound 0; simp only [Fin.val_zero] at hh; omega
 ·rw [h.z201]; have hh:=h.bound 1; norm_num at hh; omega
 ·rw [h.z201]; have hh:=h.bound 2; norm_num at hh; omega
noncomputable def boundary (h:W.z131 v k) (hk:0 < k):Id:=
 (z4 v W.live.toList)[k-1]'(by have hh:=h.hlen; omega)
theorem z356 (h:W.z131 v k) (hk:0 < k):h.boundary hk∈W.live:=by
 unfold boundary
 exact Finset.mem_toList.mp ((z47 v _ _).mp (List.getElem_mem _))
theorem z417 (h:W.z131 v k) (hk:0 < k) :
  (z4 v W.live.toList).idxOf (h.boundary hk)= k-1:=
 (z38 v W.live.nodup_toList).idxOf_getElem _ _
noncomputable def z1489 (h:W.z131 v k) {m:ℕ}
  (U:Finset (Fin m)) (hk:0 < k) (hlate:k≤(h.q 0).val) :
  z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z22 (z17 U) (z12 k .r2)))
   (fun e => decide (e∈({h.boundary hk,h.item 1,h.item 2}:Finset Id))):=by
 apply z821 _ _ _ _ _ _ hk (z145 U)
  (z38 v W.live.nodup_toList)
  (by simp [h.z356 hk]) (by simp [h.z282 1]) (by simp [h.z282 2])
 ·rw [h.z417,h.z201]
  have hh:(h.q 0).val < (h.q 1).val:=h.mono (by decide)
  omega
 ·rw [h.z201,h.z201]; exact h.mono (by decide)
 ·rw [h.z417]; omega
 ·rw [h.z201]; have hh:=h.bound 1; norm_num at hh; omega
 ·rw [h.z201]; have hh:=h.bound 2; norm_num at hh; omega
theorem z614 (h:W.z131 v k) (hk:0 < k)
  (hW:W.z28 v) (hsolid:W.z56 v)
  (hlate:k≤(h.q 0).val) :
  ∃ Z∈W.z0,h.boundary hk∈W.pebbles v Z∧h.carrier≠Z:=by
 have hp0:=(W.z16 v h.carrier _).mp (h.item_mem 0) |>.2
 have hp0r:=(W.z64 v _ (h.z282 0)).mp hp0
 rw [h.z201] at hp0r
 have hpb:IsPebble v (h.boundary hk):=
  (W.z64 v _ (h.z356 hk)).mpr (by rw [h.z417]; omega)
 obtain ⟨Z,hZ⟩:=hsolid _ (h.z356 hk) hpb
 have hZm:=hW.location_mem _ (h.z356 hk) Z hZ
 have hmem:=(W.z16 v Z _).mpr ⟨(W.z8 Z _).mpr ⟨h.z356 hk,hZ⟩,hpb⟩
 refine ⟨Z,hZm,hmem,?_⟩
 intro he
 have hr:=h.z747 (h.boundary hk) (he ▸ ((W.z16 v Z _).mp hmem).1)
 rw [h.z417] at hr
 omega
theorem z615 (h:W.z131 v k) (hk:0 < k) :
  v (h.boundary hk)= z10 W.live.toList v (k-1):=by
 have hm:h.boundary hk∈z4 v W.live.toList:=by simp [h.z356 hk]
 have hg:=List.getElem?_idxOf hm
 rw [h.z417] at hg
 simp only [z10,z29,hg,Option.map_some,Option.getD_some]
end z131
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z45.z823
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z45 v k)
  (carrier:W.z131 v k) (_hearly:(carrier.q 0).val < k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v (k-1)∧
   Q.z0.card= k-1∧Q.registry= W.registry∧
   Q.live= W.live \ {carrier.item 0,carrier.item 1,carrier.item 2}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ (route:Id→ C) (f:C→ ℝ),
    (∀ e,route e∈W.z0.erase carrier.carrier)∧(∀ c,0≤ f c)∧
    (∑ c∈W.z0.erase carrier.carrier,f c)= W.fluid carrier.carrier∧
    Q= W.z11 v carrier.carrier {carrier.item 0,carrier.item 1,carrier.item 2} route f:=by
 classical
 have hne01:carrier.item 0≠carrier.item 1:=fun he => (by decide:(0:Fin 3)≠1) (carrier.z281 he)
 have hne02:carrier.item 0≠carrier.item 2:=fun he => (by decide:(0:Fin 3)≠2) (carrier.z281 he)
 have hne12:carrier.item 1≠carrier.item 2:=fun he => (by decide:(1:Fin 3)≠2) (carrier.z281 he)
 obtain ⟨route,f,hr,hf,hsum⟩:=W.z234 v carrier.carrier hW.1 carrier.mem (by omega)
 obtain ⟨hQ,hMode,hLive,hReg,hC,hCount,hP⟩:=
  h.z824 W v hW (by omega) hcard carrier.carrier
   (carrier.item 0) (carrier.item 1) (carrier.item 2) carrier.mem
   (carrier.item_mem 0) (carrier.item_mem 1) (carrier.item_mem 2) hne01 hne02 hne12
   route f (fun e _ => hr e) (fun c _ => hf c) hsum
 have cert:=carrier.z795 U (by omega)
 have hQv:=W.z117 v carrier.carrier
  {carrier.item 0,carrier.item 1,carrier.item 2} route f step i ho hn hvalid (by
   simpa only [hranks,z27,List.mem_toFinset] using! cert)
 exact ⟨_,hQ,hQv,hMode,hCount,hReg,hLive,hP,route,f,hr,hf,hsum,rfl⟩
theorem z32.z823
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {frozen:ℝ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z32 v k frozen)
  (carrier:W.z131 v k) (hearly:(carrier.q 0).val < k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v (k-1) frozen∧
   Q.z0.card= k-1∧Q.registry= W.registry∧
   Q.live= W.live \ {carrier.item 0,carrier.item 1,carrier.item 2}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ (route:Id→ C) (f:C→ ℝ),
    (∀ e,route e∈W.z0.erase carrier.carrier)∧(∀ c,0≤ f c)∧
    (∑ c∈W.z0.erase carrier.carrier,f c)= W.fluid carrier.carrier∧
    Q= W.z11 v carrier.carrier {carrier.item 0,carrier.item 1,carrier.item 2} route f:=by
 classical
 have hne01:carrier.item 0≠carrier.item 1:=fun he => (by decide:(0:Fin 3)≠1) (carrier.z281 he)
 have hne02:carrier.item 0≠carrier.item 2:=fun he => (by decide:(0:Fin 3)≠2) (carrier.z281 he)
 have hne12:carrier.item 1≠carrier.item 2:=fun he => (by decide:(1:Fin 3)≠2) (carrier.z281 he)
 obtain ⟨route,f,hr,hf,hsum⟩:=W.z234 v carrier.carrier hW.1 carrier.mem (by omega)
 obtain ⟨hQ,hMode,hLive,hReg,hC,hCount,hP⟩:=
  h.z824 W v hW (by omega) hcard carrier.carrier
   (carrier.item 0) (carrier.item 1) (carrier.item 2) carrier.mem
   (carrier.item_mem 0) (carrier.item_mem 1) (carrier.item_mem 2) hne01 hne02 hne12
   (by rw [carrier.z201]; exact hearly)
   route f (fun e _ => hr e) (fun c _ => hf c) hsum
 have cert:=carrier.z795 U (by omega)
 have hQv:=W.z117 v carrier.carrier
  {carrier.item 0,carrier.item 1,carrier.item 2} route f step i ho hn hvalid (by
   simpa only [hranks,z27,List.mem_toFinset] using! cert)
 exact ⟨_,hQ,hQv,hMode,hCount,hReg,hLive,hP,route,f,hr,hf,hsum,rfl⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z379 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (hnum:W.z78 v)
  (hrep:W.z25 v)
  (hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c)
  (hpfx:rule.level*k+1≤(W.z5 v).card) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
     (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s))∧
    let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
    let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
    let G:=W.z81 v X ps
    ∃ (route:Id→ C) (γ:C→ ℝ),
     let Q:=G.z11 v X S route γ
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
     Q.z6 v∧Q.z7 v w i nextU∧Q.z78 v∧
     Q.z25 v∧Q.z18 v≤ W.z18 v∧
     Q.live= W.live \ S∧Q.z0= W.z0.erase X∧
     Q.z0.card+1= k∧Q.registry= W.registry∧
     (Q.z5 v).card=(W.z5 v).card-rule.level-1∧
     (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c)∧
     (∀ c∈Q.z0,Q.z3 v c < 1→
      Q.z2 v c= W.z2 v c)∧
     (∀ c∈Q.z0,Q.z3 v c < 1→
      ∀ τ,W.z20 v c τ→ Q.z20 v c τ)∧
     (∀ c∈Q.z0,z26 (Q.z3 v c)≤
      z26 (W.z3 v c)):=by
 classical
 have hsolid:W.z56 v:=fun e he hp => (hrep e he).mpr hp
 obtain ⟨hlen,hfull,X,hX,q,hm,hcar,hbound,hfirst⟩:=
  W.z695 v rule hpfx hsolid (by omega) hcard hW.1
 let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let G:=W.gather v X ps
 let source:=W.z81 v X ps
 obtain ⟨route,γ,hroute,hγ,hsum,hQ,hQV,hL,hC,hcardQ,hregistry,_,_,_,_,hP,_⟩:=
  W.z843 v X hk hcard rule step hranks i ho hn hW hvalid hX
   hlen q hm hcar hbound (fun j => (hfull j).2)
 have he:=W.z460 v X rule.level k (by omega) hW hX
  hlen q hm hcar hbound hfull
 obtain ⟨hG,_,htargets,_,_,_⟩:=W.z374 v X rule.level k (by omega)
  hW hX hlen q hm hcar hbound (fun j => (hfull j).2)
 have hS:S⊆G.solids X:=by
  intro e hee
  have ht:e∈(ps.map Prod.snd).toFinset:=by simpa only [ps,z375] using! hee
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 obtain ⟨hN,hRep,hWater,hGain,_,hSame,hProtect,hDef⟩:=
  z424 W G v X S route γ hnum hrep hbase he hG hS (fun c _ => hγ c)
 let checked:=G.z11 v X S route γ
 let Q:=source.z11 v X S route γ
 obtain ⟨hcc,hcl,hco,hcf,hcd⟩:=W.z553 v X ps S route γ
 change checked.z0= Q.z0 at hcc
 change checked.live= Q.live at hcl
 change checked.location= Q.location at hco
 change checked.fluid= Q.fluid at hcf
 change ∀ c∈checked.z0,checked.deficits c= Q.deficits c at hcd
 change checked.z25 v at hRep
 change checked.z18 v≤ W.z18 v at hWater
 have hs:∀ c,checked.solids c= Q.solids c:=by intro c; simp only [solids,hcl,hco]
 have hv:∀ c,checked.z3 v c= Q.z3 v c:=by
  intro c; simp only [z3,hs,hcf]
 have hp:∀ c,checked.z2 v c= Q.z2 v c:=by
  intro c; simp only [z2,pebbles,hs]
 have hcq:∀ c∈Q.z0,c∈checked.z0:=fun c hc => hcc ▸ hc
 have hNum:Q.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc; rw [← hp]; exact hN.min_two c (hcq c hc)
  ·intro c hc hd
   rw [← hp,← hcd c (hcq c hc)]
   exact hN.capacity c (hcq c hc) ((hv c).symm ▸ hd)
  ·intro c hc d hd
   rw [← hcd c (hcq c hc)] at hd
   exact hN.entry_lt c (hcq c hc) d hd
  ·intro c hc hpc
   rw [← hv]
   exact hN.three_deficit c (hcq c hc) ((hp c).symm ▸ hpc)
 have hRepr:Q.z25 v:=by
  simpa only [z25,hcl,hco] using! hRep
 have hWa:Q.z18 v≤ W.z18 v:=by
  simpa only [z18,hcl] using! hWater
 have hdel:(S.filter (IsPebble v)).card= rule.level+1:=by
  change (((z22 (z4 v W.live.toList) (z12 k rule)).toFinset).filter (IsPebble v)).card=_
  rw [W.z419 v (by omega) rule (by simpa using! hlen)]
  apply min_eq_left
  have ht:rule.level*(k-1)+rule.level= rule.level*k:=by
   calc
    rule.level*(k-1)+rule.level= rule.level*((k-1)+1):=by ring
    _= rule.level*k:=by congr 1; omega
  omega
 have hPexact:(Q.z5 v).card=(W.z5 v).card-rule.level-1:=by
  rw [hP,hdel]; omega
 refine ⟨hlen,X,hX,q,hm,hfirst,route,γ,hroute,hγ,hsum,hQ,hQV,hNum,hRepr,hWa,
  hL,hC,hcardQ,hregistry,hPexact,?_,?_,?_,?_⟩
 ·intro c hc; rw [← hv]; exact hGain c (hcq c hc)
 ·intro c hc hd; rw [← hp]; exact (hSame c (hcq c hc) ((hv c).symm ▸ hd)).2
 ·intro c hc hd τ hprot
  have hh:=hProtect c (hcq c hc) ((hv c).symm ▸ hd) τ hprot
  change checked.z20 v c τ at hh
  change Q.z20 v c τ
  simpa only [z20,hs,hcf] using! hh
 ·intro c hc; rw [← hv]; exact hDef c (hcq c hc)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z45.z586
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z45 v k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v (k-1)∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ hlen:z31.r2.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r2.level+1)→ Fin (z31.r2.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r2.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r2.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 have hpfx:=W.z426 v h.pebbles_gt .r2 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,hProt,_⟩:=
  W.z379 v hk hcard .r2 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r2.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ
 have hPexact:(Q.z5 v).card+3=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r2.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have hcardQexact:Q.z0.card+1= k:=hcardQ
 have hmax:=(show z10 Q.live.toList v 0≤ z10 W.live.toList v 0 by
  rw [hL,z89]
  exact z91 W.live.toList v (fun e => !decide
   (e∈(z22 (z4 v W.live.toList) (z12 k .r2)).toFinset))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hprot:∀ c∈Q.z0,Q.z3 v c < 1→ Q.z20 v c (4/9):=by
  intro c hc hd
  have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
  exact hProt c hc hd _ (h.protection c hcW ((hGain c hc).trans_lt hd))
 have hPge:2*(k-1)≤(Q.z5 v).card:=by have hh:=h.pebbles_gt; omega
 have htype:Q.z149 v (k-1):=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hgt,hN,hWater.trans_lt h.water_lt,hprot,hmax⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwo:=Q.z172 v hQ.1 hRep
    (by omega) hN.min_two
   exact Or.inr ⟨heq,htwo,hRep,hN,hWater.trans_lt h.water_lt,hprot,hmax⟩
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z32.z586
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {frozen:ℝ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hhigh:(5/18:ℝ) < z10 W.live.toList v (k-1))
  (hvalid:W.z7 v w i U) (h:W.z32 v k frozen) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v (k-1) frozen∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ hlen:z31.r2.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r2.level+1)→ Fin (z31.r2.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r2.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r2.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v hW) c hc
 have hpfx:=W.z426 v h.pebbles_gt .r2 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,hSame,hProt,hDef⟩:=
  W.z379 v hk hcard .r2 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r2.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ
 have hPexact:(Q.z5 v).card+3=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r2.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have hcardQexact:Q.z0.card+1= k:=hcardQ
 have hmax:=(show z10 Q.live.toList v 0≤ z10 W.live.toList v 0 by
  rw [hL,z89]
  exact z91 W.live.toList v (fun e => !decide
   (e∈(z22 (z4 v W.live.toList) (z12 k .r2)).toFinset))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hprot:∀ c∈Q.z0,Q.z3 v c < 1→ Q.z20 v c (z42 frozen):=by
  intro c hc hd
  have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
  exact hProt c hc hd _ (h.protection c hcW ((hGain c hc).trans_lt hd))
 have hPge:2*(k-1)≤(Q.z5 v).card:=by have hh:=h.pebbles_gt; omega
 have htwo:∀ c∈Q.z0,Q.z2 v c=2→
   z26 (Q.z3 v c)≤(1/18:ℝ):=by
  intro c hc hpc
  by_cases hd:Q.z3 v c < 1
  ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   have hpW:W.z2 v c=2:=(hSame c hc hd).symm.trans hpc
   exact (hDef c hc).trans (h.two_deficit c hcW hpW)
  ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 have hthree:∀ c∈Q.z0,Q.z2 v c=3→
   z26 (Q.z3 v c)≤ z187 frozen:=by
  intro c hc hpc
  by_cases hd:Q.z3 v c < 1
  ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   have hpW:W.z2 v c=3:=(hSame c hc hd).symm.trans hpc
   exact (hDef c hc).trans (h.three_deficit c hcW hpW)
  ·rw [(z71 _).mpr (le_of_not_gt hd)]
   have hh:=(z107 frozen h.gamma_ge).2.2.1
   linarith
 have htype:Q.z150 v (k-1) frozen:=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·have hfront:=h.frontier.z1035 W Q v v (by linarith [h.gamma_ge])
    (by rw [hL]; exact Finset.sdiff_subset) (fun _ _ => le_rfl)
    (z197 _ _ _) hhigh
   exact Or.inl ⟨h.gamma_ge,hRep,hgt,hN,hWater.trans_lt h.water_lt,hprot,hmax,htwo,hthree,hfront⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwoCount:=Q.z172 v hQ.1 hRep
    (by omega) hN.min_two
   exact Or.inr ⟨h.gamma_ge,heq,htwoCount,hRep,hN,hWater.trans_lt h.water_lt,hprot,hmax,htwo,hthree⟩
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z425 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hW:W.z28 v) (hp:W.z56 v)
  (hk:0 < A.card) (hP:A.card < (W.z5 v).card)
  {h:ℕ} (hh:A.card≤ h) (hranks:step.ranks= z23 h) :
  ∃ (a b:Id) (X Y:C),a≠b∧a∈W.pebbles v X∧b∈W.pebbles v Y∧
   X∈W.z0∧Y∈W.z0∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf b= A.card∧
   (z22 (z4 v W.live.toList) (z23 A.card)).toFinset={a,b}∧
   Nonempty (z83 (z17 U) (z4 v W.live.toList)
    (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈({a,b}:Finset Id)))):=by
 classical
 let ids:=z4 v W.live.toList
 have hlen:A.card < ids.length:=by
  have hc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
  simp only [ids,z85,Finset.length_toList]
  omega
 have hzero:0 < ids.length:=hk.trans hlen
 let a:=ids[0]'hzero
 let b:=ids[A.card]'hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hzero))
 have hbL:b∈W.live:=Finset.mem_toList.mp ((z47 v _ b).mp (List.getElem_mem hlen))
 have hid:ids.Nodup:=z38 v W.live.nodup_toList
 have hab:a≠b:=by intro he; have hr:=hid.getElem_inj_iff.mp he; omega
 have hpa:IsPebble v a:=(W.z64 v a haL).mpr (by
  have h0:ids.idxOf a=0:=hid.idxOf_getElem 0 hzero
  change ids.idxOf a < (W.z5 v).card
  rw [h0]; omega)
 have hpb:IsPebble v b:=(W.z64 v b hbL).mpr (by
  have hb:ids.idxOf b= A.card:=hid.idxOf_getElem A.card hlen
  change ids.idxOf b < (W.z5 v).card
  rw [hb]; omega)
 obtain ⟨X,hX⟩:=hp a haL hpa
 obtain ⟨Y,hY⟩:=hp b hbL hpb
 have hS:(z22 ids (z23 A.card)).toFinset={a,b}:=by
  simp [z23,z22,List.getElem?_eq_getElem hzero,List.getElem?_eq_getElem hlen,a,b]
 have hmap:∀ r∈z23 h,(if r=0 then 0 else A.card)∈z23 A.card:=by
  intro r hr; split_ifs <;> simp [z23]
 have hinj:∀ r∈z23 h,∀ s∈z23 h,
   (if r=0 then 0 else A.card)=(if s=0 then 0 else A.card)→ r= s:=by
  intro r hr s hs he
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  split_ifs at he <;> omega
 have hle:∀ r∈z23 h,(if r=0 then 0 else A.card)≤ r:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  split_ifs <;> omega
 have hfull:∀ r∈z23 A.card,r < ids.length:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega
 have cert:=z416 (z17 U) ids (z23 h) (z23 A.card)
  (fun r => if r=0 then 0 else A.card) (z145 U) hid hzero hmap hinj hle hfull
 refine ⟨a,b,X,Y,hab,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  (W.z16 v Y b).mpr ⟨(W.z8 Y b).mpr ⟨hbL,hY⟩,hpb⟩,
  hW.location_mem a haL X hX,hW.location_mem b hbL Y hY,
  hid.idxOf_getElem 0 hzero,hid.idxOf_getElem A.card hlen,hS,?_⟩
 refine ⟨?_⟩
 rw [← hS]
 simpa only [hranks,z27,List.mem_toFinset] using! cert
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1680 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (τ:ℝ) (hW:W.z28 v)
  (ha:z44 (W.solids X) v a) (hp:W.z20 v X τ) :
  τ≤ W.z3 v X-v a:=by
 obtain ⟨p⟩:=hp
 obtain ⟨p,_⟩:=p.canonical ha.1 ha.2.1
 have hf:p.first= a:=p.first_rank.unique ha
 have hn:0≤∑ e∈p.nonpebbles,v e:=
  Finset.sum_nonneg (fun e he => hW.value_nonneg e ((W.z8 X e).mp (p.nonpebbles_subset he)).1)
 have hh:=p.otherValue
 rw [hf] at hh
 unfold z3
 linarith [p.fluid_eq,p.isolatedFluid_nonneg]
theorem z465 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (τ:ℝ) (hW:W.z28 v)
  (ha:a∈W.pebbles v X)
  (hr:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0 < 1-τ)
  (hX:1≤ W.z3 v X∨W.z20 v X τ) :
  τ≤ W.z3 v X-v a:=by
 have has:=(W.z16 v X a).mp ha
 have hal:=(W.z8 X a).mp has.1
 rcases hX with hc | hp
 ·have heq:=W.z60 v a hal.1
  rw [hr] at heq
  rw [heq] at hmax
  linarith
 ·have hfirst:=W.z311 v a hal.1 has.2 hr
  exact W.z1680 v X a τ hW
   ⟨has.1,has.2,fun e he hp => hfirst.2.2 e ((W.z8 X e).mp he).1 hp⟩ hp
theorem z131.z1326 {W:z1 Id C} {v:Id→ ℝ} {k:ℕ}
  (h:W.z131 v k):z44 (W.solids h.carrier) v (h.item 0):=by
 have hs:=(W.z16 v _ _).mp (h.item_mem 0)
 refine ⟨hs.1,hs.2,?_⟩
 intro e he _
 let ids:=z4 v W.live.toList
 have ham:h.item 0∈ids:=by simp [ids,h.z282]
 have hem:e∈ids:=by simp [ids,((W.z8 h.carrier e).mp he).1]
 have ha:=List.idxOf_lt_length_of_mem ham
 have hb:=List.idxOf_lt_length_of_mem hem
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hh:=(z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf (h.item 0),ha⟩) (b:=⟨ids.idxOf e,hb⟩) (by
   change (z4 v W.live.toList).idxOf (h.item 0)≤_
   rw [h.z201]
   exact h.z747 e he)
 have hh':z86 v ids[ids.idxOf (h.item 0)] ids[ids.idxOf e]:=hh
 simpa only [List.getElem_idxOf ha,List.getElem_idxOf hb] using! hh'
theorem z1638 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (X:C) (a b first:Id)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hab:a≠b)
  (hf:z44 (W.solids X) v first) (hfa:first≠a) (hfb:first≠b)
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hp:W.z3 v X < 1→ W.z20 v X τ)
  (hva:v a≤(5/18:ℝ)) (hvb:v b≤(5/18:ℝ)) :
  (4/9:ℝ)≤ W.fluid X+∑ e∈W.solids X \ {a,b},v e:=by
 classical
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have hsub:({a,b}:Finset Id)⊆W.solids X:=
  Finset.insert_subset has.1 (Finset.singleton_subset_iff.mpr hbs.1)
 by_cases hd:W.z3 v X < 1
 ·obtain ⟨p⟩:=hp hd
  have hsep:=p.pebble_separation first hf
  have hI:p.isolated⊆W.solids X \ {a,b}:=by
   intro e he
   refine Finset.mem_sdiff.mpr ⟨p.z179 he,?_⟩
   simp only [Finset.mem_insert,Finset.mem_singleton]
   rintro (rfl | rfl)
   ·exact hsep.2 _ has.1 has.2 hfa.symm he
   ·exact hsep.2 _ hbs.1 hbs.2 hfb.symm he
  have hs:(∑ e∈p.isolated,v e)≤∑ e∈W.solids X \ {a,b},v e:=
   Finset.sum_le_sum_of_subset_of_nonneg hI (fun e he _ =>
    hW.value_nonneg e ((W.z8 X e).mp (Finset.mem_sdiff.mp he).1).1)
  have hfluid:p.isolatedFluid≤ W.fluid X:=by linarith [p.fluid_eq,p.otherFluid_nonneg]
  exact hτ.trans (p.isolatedValue.trans (add_le_add hfluid hs))
 ·have hs:=Finset.sum_sdiff hsub (f:=v)
  rw [Finset.sum_pair hab] at hs
  have hclean:=le_of_not_gt hd
  unfold z3 at hclean
  linarith
theorem z826 (W:z1 Id C) (v:Id→ ℝ)
  (X Z:C) (a b d:Id) (hZ:Z∈W.z0) (hXZ:X≠Z)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X)
  (hd:d∈W.pebbles v Z) (hab:a≠b) :
  let S:=({d,a,b}:Finset Id)
  let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
  S⊆W.solids X ∪ W.solids Z∧S.card=3∧
  S⊆W.z5 v∧
  W.solids X \ S= W.solids X \ {a,b}∧W.solids Z ∩ S={d}∧
  Q.z3 v Z= W.z3 v Z+
   (W.fluid X+(∑ e∈W.solids X \ {a,b},v e) - v d)∧
  Q.deficits Z= z34 (W.deficits Z) (Q.z3 v Z)∧
  Q.z2 v Z+3= W.z2 v X+W.z2 v Z∧
  (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 let S:=({d,a,b}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have hds:=(W.z16 v Z d).mp hd
 have haZ:a∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hXZ) has.1 he
 have hbZ:b∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hXZ) hbs.1 he
 have hdX:d∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXZ) he hds.1
 have hda:d≠a:=by rintro rfl; exact hdX has.1
 have hdb:d≠b:=by rintro rfl; exact hdX hbs.1
 have hS:S⊆W.solids X ∪ W.solids Z:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact Finset.mem_union_right _ hds.1
  ·exact Finset.mem_union_left _ has.1
  ·exact Finset.mem_union_left _ hbs.1
 have hSp:S⊆W.z5 v:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact (W.z105 v _).mpr ⟨((W.z8 Z _).mp hds.1).1,hds.2⟩
  ·exact (W.z105 v _).mpr ⟨((W.z8 X _).mp has.1).1,has.2⟩
  ·exact (W.z105 v _).mpr ⟨((W.z8 X _).mp hbs.1).1,hbs.2⟩
 have hSc:S.card=3:=by simp [S,hda,hdb,hab]
 have hXpart:W.solids X \ S= W.solids X \ {a,b}:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hZpart:W.solids Z ∩ S={d}:=by
  ext e; simp only [S,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hZrest:W.solids Z \ S=(W.solids Z).erase d:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hValue:Q.z3 v Z= W.z3 v Z+
   (W.fluid X+(∑ e∈W.solids X \ {a,b},v e) - v d):=by
  rw [W.z331 v X Z S hZ hXZ,hXpart,hZpart,Finset.sum_singleton]
 have hLists:Q.deficits Z= z34 (W.deficits Z) (Q.z3 v Z):=by
  rw [W.z550 v X Z S hZ hXZ,
   W.z331 v X Z S hZ hXZ]
 have hSol:Q.solids Z=(W.solids Z).erase d ∪ (W.solids X \ {a,b}):=by
  rw [W.z277 v X Z S hZ hXZ,hZrest,hXpart]
 have hPeb:Q.pebbles v Z=(W.pebbles v Z).erase d ∪ (W.pebbles v X \ {a,b}):=by
  ext e
  simp only [pebbles,hSol,Finset.mem_filter,Finset.mem_union,Finset.mem_erase,
   Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  aesop
 have hDis:Disjoint ((W.pebbles v Z).erase d) (W.pebbles v X \ {a,b}):=
  (W.z35 hXZ.symm).mono
   ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
   (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
 have hCount:Q.z2 v Z+3= W.z2 v X+W.z2 v Z:=by
  have hp:=congrArg Finset.card hPeb
  rw [Finset.card_union_of_disjoint hDis,Finset.card_sdiff_of_subset
   (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)),Finset.card_pair hab] at hp
  have hz:=Finset.card_erase_add_one hd
  have hx:=Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
  rw [Finset.card_pair hab] at hx
  unfold z2
  omega
 have hP:(Q.z5 v).card+3=(W.z5 v).card:=by
  rw [W.z246 Q v S rfl,Finset.card_sdiff_of_subset hSp,hSc]
  have hp:=Finset.card_le_card hSp
  rw [hSc] at hp
  omega
 exact ⟨hS,hSc,hSp,hXpart,hZpart,hValue,hLists,hCount,hP⟩
theorem z1637 (W:z1 Id C) (v:Id→ ℝ)
  (X Z:C) (S:Finset Id) (hW:W.z6 v)
  (hN:W.z78 v) (hRep:W.z25 v)
  (hX:X∈W.z0) (hZ:Z∈W.z0) (hXZ:X≠Z)
  (hS:S⊆W.solids X ∪ W.solids Z)
  (hclean:1≤(W.z11 v X S (fun _ => Z)
   (z21 (W.fluid X) Z)).z3 v Z)
  (hmin:2≤(W.z11 v X S (fun _ => Z)
   (z21 (W.fluid X) Z)).z2 v Z) :
  let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
  Q.z6 v∧Q.z78 v∧Q.z25 v∧
  Q.registry= W.registry∧
  (∀ c∈Q.z0,z26 (Q.z3 v c)≤ z26 (W.z3 v c))∧
  (∀ c∈Q.z0,Q.z3 v c < 1→ Q.z2 v c= W.z2 v c)∧
  (∀ τ,(∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c τ)→
   ∀ c∈Q.z0,Q.z3 v c < 1→ Q.z20 v c τ):=by
 classical
 let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
 have hQ:Q.z6 v:=W.z189 v X Z S hW hX hZ hXZ hS
 have hother:∀ c∈Q.z0,c≠Z→
   Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c:=
  fun c hc hne => W.z223 v X Z c S hS hc hne hW.2
 have hsol:∀ c∈Q.z0,c≠Z→ Q.solids c= W.solids c:=
  fun c hc hne => W.z243 v X Z c S hS hc hne
 have hpc:∀ c∈Q.z0,c≠Z→ Q.z2 v c= W.z2 v c:=by
  intro c hc hne
  simp only [z2,pebbles,hsol c hc hne]
 have hdne:∀ c∈Q.z0,Q.z3 v c < 1→ c≠Z:=by
  intro c hc hd he; subst c; exact not_lt_of_ge hclean hd
 have hNum:Q.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc
   by_cases he:c= Z
   ·subst c; exact hmin
   ·rw [hpc c hc he]; exact hN.min_two c (Finset.mem_of_mem_erase hc)
  ·intro c hc hd
   have he:=hdne c hc hd
   rw [hpc c hc he,(hother c hc he).2]
   exact hN.capacity c (Finset.mem_of_mem_erase hc) ((hother c hc he).1 ▸ hd)
  ·intro c hc e he
   by_cases hcz:c= Z
   ·subst c
    have hz:Q.deficits Z=[]:=by
     apply (z180 (hQ.2 Z hc).1).mp
     rw [(hQ.2 Z hc).2]
     exact (z71 _).mpr hclean
    rw [hz] at he
    exact (List.not_mem_nil he).elim
   ·rw [(hother c hc hcz).2] at he
    exact hN.entry_lt c (Finset.mem_of_mem_erase hc) e he
  ·intro c hc hp
   by_cases he:c= Z
   ·subst c; rw [(z71 _).mpr hclean]; norm_num
   ·rw [(hother c hc he).1]
    exact hN.three_deficit c (Finset.mem_of_mem_erase hc) ((hpc c hc he).symm ▸ hp)
 refine ⟨hQ,hNum,W.z200 v X S _ _ hRep,
  W.z119 v X S _ _ (W.z236 S X Z hS),?_,?_,?_⟩
 ·intro c hc
  by_cases he:c= Z
  ·subst c; rw [(z71 _).mpr hclean]; exact le_max_left _ _
  ·rw [(hother c hc he).1]
 ·intro c hc hd; exact hpc c hc (hdne c hc hd)
 ·intro τ hp c hc hd
  have he:=hdne c hc hd
  have h:=hp c (Finset.mem_of_mem_erase hc) ((hother c hc he).1 ▸ hd)
  have hf:Q.fluid c= W.fluid c:=W.z441 v X Z c S he
  change Q.z20 v c τ
  unfold z20
  rw [hsol c hc he,hf]
  exact h
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z1090 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0 < k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hv:W.z7 v w i U)
  (hN:W.z78 v) (hRep:W.z25 v)
  (hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c)
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hProt:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c τ)
  (carrier:W.z131 v k) (hlate:k≤(carrier.q 0).val)
  (hlow:z10 W.live.toList v (k-1)≤(5/18:ℝ)) :
  ∃ Z∈W.z0,carrier.carrier≠Z∧
   let S:=({carrier.boundary hk,carrier.item 1,carrier.item 2}:Finset Id)
   let Q:=W.z11 v carrier.carrier S (fun _ => Z)
    (z21 (W.fluid carrier.carrier) Z)
   Q.z6 v∧Q.z7 v w i nextU∧Q.z78 v∧Q.z25 v∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ S∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   (1/6:ℝ)≤ Q.z3 v Z-W.z3 v Z∧1≤ Q.z3 v Z∧
   (∀ c∈Q.z0,z26 (Q.z3 v c)≤ z26 (W.z3 v c))∧
   (∀ c∈Q.z0,Q.z3 v c < 1→ Q.z2 v c= W.z2 v c)∧
   (∀ c∈Q.z0,Q.z3 v c < 1→ Q.z20 v c τ):=by
 classical
 obtain ⟨Z,hZ,hd,hXZ⟩:=carrier.z614 hk hW.1 (fun e he hp => (hRep e he).mpr hp) hlate
 let X:=carrier.carrier
 let a:=carrier.item 1
 let b:=carrier.item 2
 let d:=carrier.boundary hk
 let S:=({d,a,b}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
 have hab:a≠b:=carrier.z281.ne (by decide)
 have h0a:carrier.item 0≠a:=carrier.z281.ne (by decide)
 have h0b:carrier.item 0≠b:=carrier.z281.ne (by decide)
 have hval (s:Fin 3):v (carrier.item s)≤(5/18:ℝ):=by
  have hq:k-1≤(carrier.q s).val:=by
   have hh:(carrier.q 0).val≤(carrier.q s).val:=carrier.mono.monotone (Fin.zero_le s)
   omega
  have hh:=W.z205 v hW.1.value_nonneg hq
  have he:=W.z60 v (carrier.item s) (carrier.z282 s)
  rw [carrier.z201] at he
  rw [he] at hh
  exact hh.trans hlow
 have hret:=W.z1638 v hW.1 X a b (carrier.item 0)
  (carrier.item_mem 1) (carrier.item_mem 2) hab carrier.z1326 h0a h0b τ hτ
  (hProt X carrier.mem) (hval 1) (hval 2)
 obtain ⟨hS,hSc,hSp,hXp,hZp,hValue,hLists,hCount,hP⟩:=W.z826 v X Z a b d
  hZ hXZ (carrier.item_mem 1) (carrier.item_mem 2) hd hab
 change Q.z3 v Z=_ at hValue
 have hdval:v d≤(5/18:ℝ):=by rw [carrier.z615]; exact hlow
 have hGain:(1/6:ℝ)≤ Q.z3 v Z-W.z3 v Z:=by rw [hValue]; linarith
 have hClean:1≤ Q.z3 v Z:=by linarith [hbase Z hZ]
 have hXcount:3≤ W.z2 v X:=by
  have hs:({carrier.item 0,a,b}:Finset Id)⊆W.pebbles v X:=
   Finset.insert_subset (carrier.item_mem 0) (Finset.insert_subset (carrier.item_mem 1)
    (Finset.singleton_subset_iff.mpr (carrier.item_mem 2)))
  have hh:=Finset.card_le_card hs
  have hc:({carrier.item 0,a,b}:Finset Id).card=3:=by simp [h0a,h0b,hab]
  rw [hc] at hh
  exact hh
 have hMin:2≤ Q.z2 v Z:=by
  have hz:=hN.min_two Z hZ
  change Q.z2 v Z+3=_ at hCount
  omega
 obtain ⟨hQ,hNum,hRepQ,hReg,hDef,hSame,hProtected⟩:=
  W.z1637 v X Z S hW hN hRep carrier.mem hZ hXZ hS hClean hMin
 have hValid:Q.z7 v w i nextU:=by
  apply W.z117 v X S _ _ step i ho hn hv
  simpa only [hranks,z27,List.mem_toFinset] using! carrier.z1489 U hk hlate
 have hCard:Q.z0.card= k-1:=by
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem carrier.mem,hcard]
 exact ⟨Z,hZ,hXZ,hQ,hValid,hNum,hRepQ,hCard,hReg,rfl,hP,hGain,hClean,hDef,hSame,hProtected τ hProt⟩
theorem z45.z825 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hv:W.z7 v w i U) (h:W.z45 v k)
  (carrier:W.z131 v k) (hlate:k≤(carrier.q 0).val)
  (hlow:z10 W.live.toList v (k-1)≤(5/18:ℝ)) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v (k-1)∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hk0:0 < k:=by omega
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 obtain ⟨Z,hZ,hXZ,hQ,hQV,hNum,hRep,hCard,hReg,hLive,hP,hGain,hClean,hDef,hSame,hProt⟩:=
  W.z1090 v hk0 hcard step hranks i ho hn hW hv h.numerical h.representation
   hbase (4/9) le_rfl h.protection carrier hlate hlow
 let S:=({carrier.boundary hk0,carrier.item 1,carrier.item 2}:Finset Id)
 let Q:=W.z11 v carrier.carrier S (fun _ => Z)
  (z21 (W.fluid carrier.carrier) Z)
 have hCQ:Q.z0.card= k-1:=hCard
 have hsub:Q.live⊆W.live:=Finset.sdiff_subset
 have hwater:Q.z18 v < (1/27:ℝ):=
  (W.z146 Q v v hsub (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt h.water_lt
 have hmax:z10 Q.live.toList v 0 < (5/9:ℝ):=by
  rw [hLive,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈S))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hPge:2*(k-1)≤(Q.z5 v).card:=by
  have hp:=h.pebbles_gt
  change (Q.z5 v).card+3=_ at hP
  omega
 have hType:Q.z149 v (k-1):=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hgt,hNum,hwater,hProt,hmax⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwo:=Q.z172 v hQ.1 hRep (by rw [hCQ]; exact heq) hNum.min_two
   exact Or.inr ⟨heq,htwo,hRep,hNum,hwater,hProt,hmax⟩
 exact ⟨Q,hQ,hQV,hType,hCard,hReg,hsub,hP⟩
theorem z32.z825 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hv:W.z7 v w i U) (h:W.z32 v k frozen)
  (carrier:W.z131 v k) (hlate:k≤(carrier.q 0).val)
  (hlow:z10 W.live.toList v (k-1)≤(5/18:ℝ)) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v (k-1) frozen∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hk0:0 < k:=by omega
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v hW) c hc
 obtain ⟨Z,hZ,hXZ,hQ,hQV,hNum,hRep,hCard,hReg,hLive,hP,hGain,hClean,hDef,hSame,hProt⟩:=
  W.z1090 v hk0 hcard step hranks i ho hn hW hv h.numerical h.representation
   hbase (z42 frozen) (z107 frozen h.gamma_ge).1 h.protection carrier hlate hlow
 let S:=({carrier.boundary hk0,carrier.item 1,carrier.item 2}:Finset Id)
 let Q:=W.z11 v carrier.carrier S (fun _ => Z)
  (z21 (W.fluid carrier.carrier) Z)
 have hCQ:Q.z0.card= k-1:=hCard
 have hsub:Q.live⊆W.live:=Finset.sdiff_subset
 have hwater:Q.z18 v < (4/27:ℝ):=
  (W.z146 Q v v hsub (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt h.water_lt
 have hmax:z10 Q.live.toList v 0 < 1-z42 frozen:=by
  rw [hLive,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈S))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have htwo:∀ c∈Q.z0,Q.z2 v c=2→
   z26 (Q.z3 v c)≤(1/18:ℝ):=by
  intro c hc hp
  by_cases hd:Q.z3 v c < 1
  ·exact (hDef c hc).trans (h.two_deficit c (Finset.mem_of_mem_erase hc)
    ((hSame c hc hd).symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 have hthree:∀ c∈Q.z0,Q.z2 v c=3→
   z26 (Q.z3 v c)≤ z187 frozen:=by
  intro c hc hp
  by_cases hd:Q.z3 v c < 1
  ·exact (hDef c hc).trans (h.three_deficit c (Finset.mem_of_mem_erase hc)
    ((hSame c hc hd).symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]
   have hh:=(z107 frozen h.gamma_ge).2.2.1; linarith
 have hPge:2*(k-1)≤(Q.z5 v).card:=by
  have hp:=h.pebbles_gt
  change (Q.z5 v).card+3=_ at hP
  omega
 have hType:Q.z150 v (k-1) frozen:=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·have hFront:Q.z151 v (k-1) frozen:=by
    apply h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hsub
     (fun _ _ => le_rfl) (z197 _ _ _)
    refine ⟨carrier.boundary hk0,carrier.z356 hk0,?_,?_⟩
    ·simp [Q,S]
    ·rw [carrier.z417]; omega
   exact Or.inl ⟨h.gamma_ge,hRep,hgt,hNum,hwater,hProt,hmax,htwo,hthree,hFront⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwoCount:=Q.z172 v hQ.1 hRep (by rw [hCQ]; exact heq) hNum.min_two
   exact Or.inr ⟨h.gamma_ge,heq,htwoCount,hRep,hNum,hwater,hProt,hmax,htwo,hthree⟩
 exact ⟨Q,hQ,hQV,hType,hCard,hReg,hsub,hP⟩
theorem z45.z827
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2) (i:ι) (hi:i∈A)
  (hne:step.chosen≠i) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z45 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v nextA.card∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hk:=step.z67 hi hne
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 obtain ⟨carrier⟩:=W.z822 v (by omega) hc hW.1
  (fun e he hp => (h.representation e he).mpr hp) h.pebbles_gt
 by_cases hearly:(carrier.q 0).val < A.card
 ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP,_⟩:=
   h.z823 W v hk hc step hranks i ho hn hW hv carrier hearly
  refine ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,?_,hP⟩
  rw [hLive]; exact Finset.sdiff_subset
 ·have hlate:A.card≤(carrier.q 0).val:=by omega
  by_cases hlow:z10 W.live.toList v (A.card-1)≤(5/18:ℝ)
  ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
    h.z825 W v hk hc step hranks i ho hn hW hv carrier hlate hlow
   exact ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,hLive,hP⟩
  ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP,_⟩:=
    h.z586 W v hk hc step hranks i ho hn hW hv
   refine ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,?_,hP⟩
   rw [hLive]; exact Finset.sdiff_subset
theorem z32.z827
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2) (i:ι) (hi:i∈A)
  (hne:step.chosen≠i) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
   {frozen:ℝ}(hW:W.z6 v) (h:W.z32 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v nextA.card frozen∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hk:=step.z67 hi hne
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 obtain ⟨carrier⟩:=W.z822 v (by omega) hc hW.1
  (fun e he hp => (h.representation e he).mpr hp) h.pebbles_gt
 by_cases hearly:(carrier.q 0).val < A.card
 ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP,_⟩:=
   h.z823 W v hk hc step hranks i ho hn hW hv carrier hearly
  refine ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,?_,hP⟩
  rw [hLive]; exact Finset.sdiff_subset
 ·have hlate:A.card≤(carrier.q 0).val:=by omega
  by_cases hlow:z10 W.live.toList v (A.card-1)≤(5/18:ℝ)
  ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
    h.z825 W v hk hc step hranks i ho hn hW hv carrier hlate hlow
   exact ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,hLive,hP⟩
  ·obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP,_⟩:=
    h.z586 W v hk hc step hranks i ho hn hW (lt_of_not_ge hlow) hv
   refine ⟨Q,hQ,hQv,hnext ▸ hMode,by omega,hReg,?_,hP⟩
   rw [hLive]; exact Finset.sdiff_subset
theorem z15.z920
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.deficitOrigin))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=(.deficitOrigin)∨mode=(.equalityDeficit))∧Q.z6 v∧Q.z7 v w i nextU∧
   Q.z15 v nextA.card mode∧Q.z0.card= nextA.card∧
   Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
  h.z827 W v step hranks i hi he ho hn hW hc hv
 rcases hMode with hMode | hMode
 ·exact Or.inr ⟨Q,.deficitOrigin,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
 ·exact Or.inr ⟨Q,.equalityDeficit,Or.inr rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
theorem z15.z888
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
   {frozen:ℝ}(hW:W.z6 v) (h:W.z15 v A.card (.cleanOrigin frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=(.cleanOrigin frozen)∨mode=(.equalityCleanOrigin frozen))∧Q.z6 v∧Q.z7 v w i nextU∧
   Q.z15 v nextA.card mode∧Q.z0.card= nextA.card∧
   Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
  h.z827 W v step hranks i hi he ho hn hW hc hv
 rcases hMode with hMode | hMode
 ·exact Or.inr ⟨Q,.cleanOrigin frozen,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
 ·exact Or.inr ⟨Q,.equalityCleanOrigin frozen,Or.inr rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
theorem z45.z458
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r1) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z45 v k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z45 v (k-1)∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   ∃ hlen:z31.r1.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r1.level+1)→ Fin (z31.r1.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r1.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r1.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 have hpfx:=W.z426 v h.pebbles_gt .r1 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,hProt,_⟩:=
  W.z379 v hk hcard .r1 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r1.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r1.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have htype:Q.z45 v (k-1):=by
  refine ⟨hRep,?_,hN,hWater.trans_lt h.water_lt,?_,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·intro c hc hd
   have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   exact hProt c hc hd (4/9) (h.protection c hcW ((hGain c hc).trans_lt hd))
  ·rw [hL,z89]
   exact (z91 W.live.toList v (fun e => !decide
    (e∈(z22 (z4 v W.live.toList) (z12 k .r1)).toFinset))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
end z1
namespace z1
variable {Id C D:Type*} [LinearOrder Id]
theorem z151.z1557 (W:z1 Id C) (Q:z1 Id D)
  (v:Id→ ℝ) {k:ℕ} {γ:ℝ} (hk:0 < k)
  (h:W.z151 v k γ) (hγ:0≤γ)
  (hlen:k+1≤(z4 v W.live.toList).length)
  (hL:Q.live= W.live \
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset) :
  Q.z151 v (k-1) γ:=by
 classical
 let ids:=z4 v W.live.toList
 have hzlen:k-1 < ids.length:=by change k+1≤ ids.length at hlen; omega
 let z:=ids[k-1]'hzlen
 have hz:z∈W.live:=by
  exact Finset.mem_toList.mp ((z47 v _ z).mp (List.getElem_mem hzlen))
 have hzS:z∈(z22 ids (z12 k .r1)).toFinset:=by
  simp only [z12,z22,List.filterMap_cons,List.filterMap_nil]
  rw [List.getElem?_eq_getElem hzlen]
  simp only [List.mem_toFinset,List.mem_cons,true_or,z]
 have hzn:z∉Q.live:=by
  rw [hL]
  exact fun he => (Finset.mem_sdiff.mp he).2 hzS
 apply h.z210 W Q v v hγ
  (by rw [hL]; exact Finset.sdiff_subset) (fun _ _ => le_rfl)
  (z197 _ _ _)
 refine ⟨z,hz,hzn,?_⟩
 rw [(z38 v W.live.nodup_toList).idxOf_getElem]
 omega
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z32.z458
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {frozen:ℝ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r1) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z32 v k frozen) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z32 v (k-1) frozen∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   ∃ hlen:z31.r1.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r1.level+1)→ Fin (z31.r1.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r1.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r1.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v hW) c hc
 have hpfx:=W.z426 v h.pebbles_gt .r1 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,hSame,hProt,hDef⟩:=
  W.z379 v hk hcard .r1 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r1.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r1.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have htype:Q.z32 v (k-1) frozen:=by
  refine ⟨h.gamma_ge,hRep,?_,hN,hWater.trans_lt h.water_lt,?_,?_,?_,?_,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·intro c hc hd
   have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   exact hProt c hc hd (z42 frozen) (h.protection c hcW ((hGain c hc).trans_lt hd))
  ·rw [hL,z89]
   exact (z91 W.live.toList v (fun e => !decide
    (e∈(z22 (z4 v W.live.toList) (z12 k .r1)).toFinset))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·intro c hc hpc
   by_cases hd:Q.z3 v c < 1
   ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
    have hpW:W.z2 v c=2:=(hSame c hc hd).symm.trans hpc
    exact (hDef c hc).trans (h.two_deficit c hcW hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
  ·intro c hc hpc
   by_cases hd:Q.z3 v c < 1
   ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
    have hpW:W.z2 v c=3:=(hSame c hc hd).symm.trans hpc
    exact (hDef c hc).trans (h.three_deficit c hcW hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    have hh:=(z107 frozen h.gamma_ge).2.2.1
    linarith
  ·exact h.frontier.z1557 W Q v (by omega) (by linarith [h.gamma_ge]) (by simpa only [z31.level,one_mul] using! hlen) hL
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z15.z919
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v)
  (h:W.z15 v A.card (.deficitOrigin))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hranks:step.ranks= z12 A.card .r1) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card (.deficitOrigin)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk:=step.z67 hi he
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP,_⟩:=
  h.z458 W v hk hc step hranks i ho hn hW hv
 refine Or.inr ⟨Q,hQ,hQv,hnext ▸ ht,by omega,hReg,?_,hP⟩
 rw [hL]; exact Finset.sdiff_subset
theorem z15.z887
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v)
  (h:W.z15 v A.card (.cleanOrigin frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hranks:step.ranks= z12 A.card .r1) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card (.cleanOrigin frozen)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk:=step.z67 hi he
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP,_⟩:=
  h.z458 W v hk hc step hranks i ho hn hW hv
 refine Or.inr ⟨Q,hQ,hQv,hnext ▸ ht,by omega,hReg,?_,hP⟩
 rw [hL]; exact Finset.sdiff_subset
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z116 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∀ a∈A,z29 (z17 U) (w.weight a) 0 < (7/9:ℝ)*α a
omit [DecidableEq ι] in
theorem z116.no_r0 {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (h:z116 w α A U) (k:ℕ) :
  ¬ z41 A.toList (z17 U) (z36 w α) (z12 k .r0):=by
 rintro ⟨a,ha,he⟩
 have hh:=h a (by simpa using! ha)
 have hv:w.toValuation.val a (z27 U (z12 k .r0))=
   z29 (z17 U) (w.weight a) 0:=by
  rw [z316 w a U _ (by simp [z12])]
  simp [z12]
 change (7/9:ℝ)*α a≤ w.toValuation.val a (z27 U (z12 k .r0)) at he
 rw [hv] at he
 exact not_lt_of_ge he hh
theorem z19.z464
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (history:z116 w α A U) (k:ℕ) :
  step.ranks≠z12 k .r0:=by
 intro hr
 have hs:=step.selection.z232
 apply history.no_r0 k
 refine ⟨step.chosen,by simpa using! hs.1,?_⟩
 change (7/9:ℝ)*α step.chosen≤ w.toValuation.val step.chosen
  (z27 U (z12 k .r0))
 simpa only [hr] using! hs.2.2
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z517 (S:Finset Id) (fluid:ℝ)
  (v:Id→ ℝ) (τ:ℝ) (first:Id) (hf:z44 S v first)
  (hfluid:0≤ fluid) (hisolated:τ≤ v first+fluid)
  (hother:τ≤(∑ e∈S,v e)-v first+fluid)
  (htotal:2*τ≤ fluid+∑ e∈S,v e):z148 S fluid v τ:=by
 classical
 by_cases hv:v first≤τ
 ·exact z372 S fluid v τ first hf hv (by linarith) htotal
 ·exact {
   first:=first
   first_rank:=hf
   nonpebbles:=∅
   nonpebbles_subset:=Finset.empty_subset _
   nonpebbles_not_pebble:=by simp
   isolatedFluid:=0
   otherFluid:=fluid
   isolatedFluid_nonneg:=le_rfl
   otherFluid_nonneg:=hfluid
   fluid_eq:=zero_add _
   isolatedValue:=by simp only [Finset.sum_empty,zero_add]; exact le_of_not_ge hv
   otherValue:=by simp only [Finset.sum_empty,sub_zero]; linarith }
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z93.z369
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {j:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks= z23 j) (hk:1 < A.card) :
  A.card≤ j∧∀ rule,rule=.r0∨rule=.r1∨rule=.r2→
   ¬ z41 A.toList (z17 U) (z36 w α)
    (z12 A.card rule):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12,z23] at hr
  omega
 | pairOrdinary p _ _ hfail hl _ _ =>
  simp only [z23,List.cons.injEq,true_and,and_true] at hr
  subst p
  exact ⟨by simpa only [Finset.length_toList] using! hl.1,
   by simpa only [Finset.length_toList] using! hfail⟩
 | tripleReduction _ _ _ _ _ => simp [z12,z23] at hr
 | tripleOrdinary _ _ _ _ _ _ _ _ => simp [z99,z23] at hr
 | bagReduction _ _ _ _ _ => simp [z12,z23] at hr
 | bagOrdinary n _ _ _ _ _ _ _ =>
  have hh:=congrArg List.length hr
  simp only [bagRanks,z109,z23,List.length_append,List.length_map,List.length_range,
   List.length_cons,List.length_nil] at hh
  omega
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z132.z577
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z132 v k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧(Q.z132 v (k-1)∨Q.z142 v (k-1))∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ hlen:z31.r2.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r2.level+1)→ Fin (z31.r2.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r2.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r2.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ:=by
 classical
 have hnum:W.z78 v:=by
  refine ⟨h.min_two,?_,?_,?_⟩
  ·intro c hc hd; exact (not_lt_of_ge (h.clean c hc) hd).elim
  ·intro c hc d hd
   have hz:=W.z233 v hW.2 h.clean hc
   rw [hz] at hd
   exact (List.not_mem_nil hd).elim
  ·intro c hc _
   rw [(z71 _).mpr (h.clean c hc)]
   norm_num
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=by
  intro c hc; linarith [h.clean c hc]
 have hpfx:=W.z426 v h.pebbles_gt .r2 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,_,_⟩:=
  W.z379 v hk hcard .r2 step hranks i ho hn hW hvalid
   hnum h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r2.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ
 have hPexact:(Q.z5 v).card+3=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r2.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have hclean:Q.Clean v:=by
  intro c hc
  exact (h.clean c (Finset.mem_of_mem_erase (hC ▸ hc))).trans (hGain c hc)
 have hmax:z10 Q.live.toList v 0 < (5/9:ℝ):=by
  rw [hL,z89]
  exact (z91 W.live.toList v (fun e => !decide
   (e∈(z22 (z4 v W.live.toList) (z12 k .r2)).toFinset))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have htype:Q.z132 v (k-1)∨Q.z142 v (k-1):=by
  by_cases hhigh:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hclean,hhigh,hN.min_two,hmax,hWater.trans_lt h.water_lt⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by have hh:=h.pebbles_gt; omega
   have hcard':Q.z0.card= k-1:=by
    have hh:Q.z0.card+1= k:=hcardQ
    omega
   have htwo:=Q.z172 v hQ.1 hRep (by rw [hcard']; exact heq) hN.min_two
   exact Or.inr ⟨heq,htwo,hRep,hclean,hmax,by linarith [hWater.trans_lt h.water_lt]⟩
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z62.z577
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r2) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z62 v k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧(Q.z62 v (k-1)∨Q.z142 v (k-1))∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   ∃ hlen:z31.r2.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r2.level+1)→ Fin (z31.r2.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r2.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r2.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ:=by
 classical
 have hnum:W.z78 v:=by
  refine ⟨h.min_two,?_,?_,?_⟩
  ·intro c hc hd; exact (not_lt_of_ge (h.clean c hc) hd).elim
  ·intro c hc d hd
   have hz:=W.z233 v hW.2 h.clean hc
   rw [hz] at hd
   exact (List.not_mem_nil hd).elim
  ·intro c hc _
   rw [(z71 _).mpr (h.clean c hc)]
   norm_num
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=by
  intro c hc; linarith [h.clean c hc]
 have hpfx:=W.z426 v h.pebbles_gt .r2 (by decide)
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,_,_⟩:=
  W.z379 v hk hcard .r2 step hranks i ho hn hW hvalid
   hnum h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r2.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r2)).toFinset route γ
 have hPexact:(Q.z5 v).card+3=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r2.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_gt
  omega
 have hclean:Q.Clean v:=by
  intro c hc
  exact (h.clean c (Finset.mem_of_mem_erase (hC ▸ hc))).trans (hGain c hc)
 have hmax:z10 Q.live.toList v 0 < (13/27:ℝ):=by
  rw [hL,z89]
  exact (z91 W.live.toList v (fun e => !decide
   (e∈(z22 (z4 v W.live.toList) (z12 k .r2)).toFinset))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have htype:Q.z62 v (k-1)∨Q.z142 v (k-1):=by
  by_cases hhigh:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hclean,hhigh,hN.min_two,hmax,hWater.trans_lt h.water_lt⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by have hh:=h.pebbles_gt; omega
   have hcard':Q.z0.card= k-1:=by
    have hh:Q.z0.card+1= k:=hcardQ
    omega
   have htwo:=Q.z172 v hQ.1 hRep (by rw [hcard']; exact heq) hN.min_two
   exact Or.inr ⟨heq,htwo,hRep,hclean,by linarith [hmax],hWater.trans_lt h.water_lt⟩
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z834 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (hhigh:2*A.card≤(W.z5 v).card)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.z7 v w i nextU∧Q.z25 v∧Q.Clean v∧
   (∀ c∈Q.z0,2≤ Q.z2 v c)∧
   Q.live= W.live \ S∧Q.registry= W.registry∧Q.z0= W.z0.erase X∧
   Q.z0.card= nextA.card∧(Q.z5 v).card+2=(W.z5 v).card∧
   Q.z18 v≤ W.z18 v∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r)∧
   (∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨hj,hfail⟩:=step.selection.z369 hranks (by omega)
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfail .r1 (Or.inr (Or.inl rfl)))
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,_,hbk,hS,⟨cert⟩⟩:=
  W.z425 v step hW.1 (fun e he hp => (hrep e he).mpr hp)
   hk (by omega) hj hranks
 dsimp only
 rw [hS]
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Y b).mp hbs.1
 have hSp:({a,b}:Finset Id)⊆W.z5 v:=
  Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
   (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
 have hSxy:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=
  Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hex:∃ route γ,
   (∀ e∈W.solids X \ {a,b},route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   let Q:=W.z11 v X {a,b} route γ
   Q.z6 v∧Q.Clean v∧(∀ c∈Q.z0,2≤ Q.z2 v c):=by
  by_cases hXY:X= Y
  ·subst Y
   have hs:({a,b}:Finset Id)⊆W.solids X:=by simpa using! hSxy
   obtain ⟨route,γ,hr,hg,hsum⟩:=W.z234 v X hW.1 hX (by omega)
   refine ⟨route,γ,fun e _ => hr e,fun c _ => hg c,hsum,
    W.z214 v X {a,b} route γ hW hX hs (fun e _ => hr e) (fun c _ => hg c) hsum,?_,?_⟩
   ·intro c hcc
    exact (hclean c (Finset.mem_of_mem_erase hcc)).trans
     (W.z280 v X {a,b} route γ c hW.1 hs hcc (hg c))
   ·intro c hcc
    apply (hmin c (Finset.mem_of_mem_erase hcc)).trans
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨W.z504 v X {a,b} route γ hs hcc
     (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
  ·obtain ⟨hr,hg,hsum⟩:=W.z741 v X Y hW.1 hX hY hXY
   let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
   obtain ⟨hvalue,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
   have hva:=(W.z110 v haL.1).trans_lt hmax
   have hvb:=W.z442 v w α i U hk hα ho hn hv hf (le_refl A.card)
   have heq:=W.z60 v b hbL.1
   rw [hbk] at heq
   rw [heq] at hvb
   have hQc:Q.Clean v:=by
    intro c hcc
    by_cases hcY:c= Y
    ·subst c
     change Q.z3 v Y=_ at hvalue
     linarith [hclean X hX,hclean Y hY]
    ·rw [(W.z223 v X Y c {a,b} hSxy hcc hcY hW.2).1]
     exact hclean c (Finset.mem_of_mem_erase hcc)
   refine ⟨fun _ => Y,z21 (W.fluid X) Y,fun e _ => hr e,
    fun c _ => hg c,hsum,W.z189 v X Y {a,b} hW hX hY hXY hSxy,hQc,?_⟩
   intro c hcc
   by_cases hcY:c= Y
   ·subst c
    have hx:=hmin X hX
    have hy:=hmin Y hY
    change Q.z2 v Y+2=_ at hcount
    change 2≤ Q.z2 v Y
    omega
   ·unfold z2 pebbles
    rw [W.z243 v X Y c {a,b} hSxy hcc hcY]
    exact hmin c (Finset.mem_of_mem_erase hcc)
 obtain ⟨route,γ,hr,hg,hsum,hQ,hQc,hQmin⟩:=hex
 let Q:=W.z11 v X {a,b} route γ
 refine ⟨X,hX,route,γ,hr,hg,hsum,hQ,
  W.z117 v X {a,b} route γ step i ho hn hv cert,
  W.z200 v X {a,b} route γ hrep,hQc,hQmin,rfl,
  W.z119 v X {a,b} route γ (W.z236 {a,b} X Y hSxy),rfl,?_,?_,
  W.z146 Q v v Finset.sdiff_subset (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_,
  fun c hcc => Q.z233 v hQ.2 hQc hcc⟩
 ·have hcard:=W.z273 v X {a,b} route γ hX
  have hnext:=step.z46
  omega
 ·rw [W.z246 Q v {a,b} rfl,Finset.card_sdiff_of_subset hSp,Finset.card_pair hab]
  have hh:=Finset.card_le_card hSp
  rw [Finset.card_pair hab] at hh
  omega
 ·intro r
  change z10 (W.live \ {a,b}).toList v r≤_
  rw [z89]
  exact z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) r
theorem z591
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r1) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (hrep:W.z25 v)
  (hclean:W.Clean v) (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (hhigh:2*k≤(W.z5 v).card) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z25 v∧Q.Clean v∧
   (∀ c∈Q.z0,2≤ Q.z2 v c)∧
   Q.z18 v≤ W.z18 v∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r)∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   ∃ hlen:z31.r1.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r1.level+1)→ Fin (z31.r1.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r1.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r1.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ:=by
 classical
 have hnum:W.z78 v:=by
  refine ⟨hmin,?_,?_,?_⟩
  ·intro c hc hd; exact (not_lt_of_ge (hclean c hc) hd).elim
  ·intro c hc d hd
   have hz:=W.z233 v hW.2 hclean hc
   rw [hz] at hd
   exact (List.not_mem_nil hd).elim
  ·intro c hc _
   rw [(z71 _).mpr (hclean c hc)]
   norm_num
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=by
  intro c hc; linarith [hclean c hc]
 have hpfx:=W.z836 v (by omega) hhigh
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,_,_⟩:=
  W.z379 v hk hcard .r1 step hranks i ho hn hW hvalid
   hnum hrep hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r1.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r1.level-1 at hP
  simp only [z31.level] at hP
  have hh:=hhigh
  omega
 have hQc:Q.Clean v:=by
  intro c hc
  exact (hclean c (Finset.mem_of_mem_erase (hC ▸ hc))).trans (hGain c hc)
 have hmax:∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r:=by
  intro r
  rw [hL,z89]
  exact z91 W.live.toList v (fun e => !decide
   (e∈(z22 (z4 v W.live.toList) (z12 k .r1)).toFinset))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) r
 exact ⟨Q,hQ,hQV,hRep,hQc,hN.min_two,hWater,hmax,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z15.z1276
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hRule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (hW:W.z6 v) (h:W.z15 v A.card (.deficitOrigin))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=(.deficitOrigin)∨mode=(.equalityDeficit))∧Q.z6 v∧Q.z7 v w i nextU∧
   Q.z15 v nextA.card mode∧Q.z0.card= nextA.card∧
   Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+(rule.level+1)=(W.z5 v).card:=by
 classical
 cases rule with
 | r0 => exact ((step.z464 history A.card) hranks).elim
 | r1 =>
  rcases h.z919 W v step i hi ho hn hW hc hv hranks with he | ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
  ·exact Or.inl he
  ·exact Or.inr ⟨Q,.deficitOrigin,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
 | r2 => exact h.z920 W v step hranks i hi ho hn hW hc hv
 | r3 => exact (hRule rfl).elim
theorem z15.z1201
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hRule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.cleanOrigin frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=(.cleanOrigin frozen)∨mode=(.equalityCleanOrigin frozen))∧Q.z6 v∧Q.z7 v w i nextU∧
   Q.z15 v nextA.card mode∧Q.z0.card= nextA.card∧
   Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+(rule.level+1)=(W.z5 v).card:=by
 classical
 cases rule with
 | r0 => exact ((step.z464 history A.card) hranks).elim
 | r1 =>
  rcases h.z887 W v step i hi ho hn hW hc hv hranks with he | ⟨Q,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
  ·exact Or.inl he
  ·exact Or.inr ⟨Q,.cleanOrigin frozen,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩
 | r2 => exact h.z888 W v step hranks i hi ho hn hW hc hv
 | r3 => exact (hRule rfl).elim
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1344 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (P:Id→ Prop)
  (hq:q∈W.solids X) (ht:W.z49 {t})
  (hqp:IsPebble v q) (htp:IsPebble v t) (hP:P t→ P q)
  (c:C) (hc:c≠X) :
  ((∀ e∈W.pebbles v c,P e)→ ∀ e∈(W.z72 v X q t).pebbles v c,P e)∧
  ((∃ e∈W.pebbles v c,P e)→ ∃ e∈(W.z72 v X q t).pebbles v c,P e):=by
 classical
 obtain ⟨htL,Y,hY⟩:=ht t (by simp)
 by_cases hYX:Y= X
 ·simp only [z72,hY,if_pos hYX]; exact ⟨id,id⟩
 have hXY:X≠Y:=Ne.symm hYX
 have htY:t∈W.solids Y:=(W.z8 Y t).mpr ⟨htL,hY⟩
 have hqs:=Finset.singleton_subset_iff.mpr hq
 have hts:=Finset.singleton_subset_iff.mpr htY
 by_cases hcY:c= Y
 ·subst c
  have hs:(W.z72 v X q t).solids Y=(W.solids Y \ {t}) ∪ {q}:=by
   simp only [z72,hY,if_neg hYX,z111]
   exact W.z204 X Y {q} {t} 0 hXY hqs hts
  have hmem:∀ e,e∈(W.z72 v X q t).pebbles v Y↔
    (e∈W.pebbles v Y∧e≠t)∨e= q:=by
   intro e
   simp only [pebbles,hs,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,
    Finset.mem_singleton]
   constructor
   ·rintro ⟨h | rfl,hp⟩
    ·exact Or.inl ⟨⟨h.1,hp⟩,h.2⟩
    ·exact Or.inr rfl
   ·rintro (⟨⟨he,hp⟩,hne⟩ | rfl)
    ·exact ⟨Or.inl ⟨he,hne⟩,hp⟩
    ·exact ⟨Or.inr rfl,hqp⟩
  constructor
  ·intro hall e he
   rcases (hmem e).mp he with ⟨he,_⟩ | rfl
   ·exact hall e he
   ·exact hP (hall t ((W.z16 v Y t).mpr ⟨htY,htp⟩))
  ·rintro ⟨e,he,hpe⟩
   by_cases het:e= t
   ·subst e; exact ⟨q,(hmem q).mpr (Or.inr rfl),hP hpe⟩
   ·exact ⟨e,(hmem e).mpr (Or.inl ⟨he,het⟩),hpe⟩
 ·have hs:(W.z72 v X q t).pebbles v c= W.pebbles v c:=by
   unfold pebbles
   simp only [z72,hY,if_neg hYX,z111]
   rw [W.z153 X Y {q} {t} 0 c hc hcY hqs hts]
  rw [hs]; exact ⟨id,id⟩
theorem z1348 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (P:Id→ Prop)
  (hcar:∀ p∈ps,p.1∈W.solids X)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2))
  (hp:∀ p∈ps,IsPebble v p.1∧IsPebble v p.2)
  (hP:∀ p∈ps,P p.2→ P p.1) (c:C) (hc:c≠X) :
  ((∀ e∈W.pebbles v c,P e)→ ∀ e∈(W.gather v X ps).pebbles v c,P e)∧
  ((∃ e∈W.pebbles v c,P e)→ ∃ e∈(W.gather v X ps).pebbles v c,P e):=by
 induction ps with
 | nil => exact ⟨id,id⟩
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  have hct:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htt:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hpt:=fun q hq => hp q (List.mem_cons_of_mem _ hq)
  have hPt:=fun q hq => hP q (List.mem_cons_of_mem _ hq)
  have htailE:=ih hct htt htail hpt hPt
  have hq:=W.z496 v X ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have ht:=W.z509 v X ps {p.2} (htarget p List.mem_cons_self)
  have hh:=z1344 (W.gather v X ps) v X p.1 p.2 P hq ht
   (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2 (hP p List.mem_cons_self) c hc
  exact ⟨fun h => hh.1 (htailE.1 h),fun h => hh.2 (htailE.2 h)⟩
theorem z1578 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hm:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k-1)+s.val)
  (hfull:∀ j:Fin (r*k+1),
   let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
   IsPebble v e∧W.z49 {e}) (c:C) (hc:c≠X) :
  let G:=W.gather v X (z75 (z4 v W.live.toList) r k hk hlen q)
  ((∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)→
   ∀ e∈G.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
  ((∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)→
   ∃ e∈G.pebbles v c,(z4 v W.live.toList).idxOf e < k):=by
 let ps:=z75 (z4 v W.live.toList) r k hk hlen q
 have hnd:=z38 v W.live.nodup_toList
 apply W.z1348 v X ps (fun e => (z4 v W.live.toList).idxOf e < k)
 ·intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp; exact hcar s
 ·intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact (hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).2
 ·apply List.pairwise_ofFn.mpr
  intro s t hst
  constructor
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hst':=hm hst
   have hh':(q s).val=(q t).val:=hh
   exact (ne_of_lt hst') (Fin.ext hh')
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hb:=hbound s
   have hh':(q s).val= r*(k-1)+t.val:=hh
   have hst':s.val < t.val:=hst
   omega
 ·intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact ⟨(hfull (q s)).1,(hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).1⟩
 ·intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  simp only [hnd.idxOf_getElem]
  have hb:=hbound s
  omega
 ·exact hc
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z103 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):z1 Id C:=
 W.exchange v Z Y ∅ {q} (min (v q) cap - δ)
@[simp] theorem z1836 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):(W.z103 v Z Y q cap δ).live= W.live:=rfl
@[simp] theorem z1767 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):(W.z103 v Z Y q cap δ).z0= W.z0:=rfl
@[simp] theorem z1609 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):W.z103 v Z Y q (1/3) 0= W.z152 v Z Y q:=by
 simp only [z103,sub_zero,z152]
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z76 (W:z1 Id C) (v:Id→ ℝ):z1 Id C:=
 W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))
@[simp] theorem z813 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  (W.z76 v).fluid c= W.water v c:=by
 classical
 unfold z76 z92 water
 dsimp only
 congr 1
 apply Finset.sum_congr
 ·ext e
  simp only [Finset.mem_inter,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨((W.z8 c e).mp h.1).1,h.2⟩,h.1⟩⟩
 ·intro e he; rfl
theorem z522 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hsolid:W.z56 v) :
  (W.z76 v).z6 v∧(W.z76 v).z25 v∧
  (∀ c,(W.z76 v).z3 v c= W.z3 v c)∧
  (∀ c,(W.z76 v).deficits c= W.deficits c)∧
  (∀ c,(W.z76 v).pebbles v c= W.pebbles v c)∧
  (W.z76 v).live= W.live∧(W.z76 v).z0= W.z0:=by
 exact ⟨W.z304 v _ hW (Finset.filter_subset _ _),
  W.z516 v hsolid,
  fun c => W.z241 v _ c,fun _ => rfl,
  fun c => W.z669 v _ (fun _ he => (Finset.mem_filter.mp he).2) c,rfl,rfl⟩
omit [LinearOrder Id] [DecidableEq C] in
theorem z766 (W:z1 Id C) (v:Id→ ℝ)
  (h:¬ (W.liveIce v).Nonempty):W.z18 v < (4/27:ℝ):=by
 classical
 unfold z18
 rw [Finset.max'_lt_iff]
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·linarith [G₀.small]
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hel,hp⟩:=Finset.mem_filter.mp he
  by_contra hh
  apply h
  refine ⟨e,Finset.mem_filter.mpr ⟨hel,?_,?_⟩⟩
  ·exact le_of_not_gt hh
  ·exact lt_of_not_ge hp
theorem z1612 (W:z1 Id C) (v:Id→ ℝ)
  (hw:W.z48 v) (hi:¬ (W.liveIce v).Nonempty):W.z76 v= W:=by
 classical
 apply W.z938 v
 intro e he
 obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
 have hlow:v e < (4/27:ℝ):=by
  by_contra hh
  exact hi ⟨e,Finset.mem_filter.mpr ⟨he,le_of_not_gt hh,lt_of_not_ge hp⟩⟩
 exact (W.z54 e).mpr ⟨he,hw e he hlow⟩
theorem StageTwoCriticalCore.lastIce (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (hW:W.z6 v) (hk:0 < k) (hi:¬ (W.liveIce v).Nonempty) :
  let Q:=W.z76 v
  Q= W∧Q.z6 v∧Q.z32 v k γ∧Q.WLC v:=by
 classical
 have heq:=W.z1612 v h.true_water hi
 have hr:W.z25 v:=by
  rw [← heq]
  exact W.z516 v h.z33
 have hwater:=W.z766 v hi
 have hnum:W.z78 v:=by
  refine ⟨h.min_two,?_,?_,?_⟩
  ·intro c hc hd
   rw [h.deficient_three c hc hd,h.deficient_entry c hc hd]
  ·intro c hc e he
   by_cases hd:W.z3 v c < 1
   ·obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp (h.deficient_entry c hc hd)
    have heq:e= a:=by simpa [ha] using! he
    have hs:=(hW.2 c hc).2
    rw [ha,List.sum_singleton] at hs
    have hb:=(h.deficit_le c hc hd).trans (min_le_right _ _)
    rw [heq,hs]
    linarith
   ·have hn:W.deficits c=[]:=(z180 (hW.2 c hc).1).mp (by
     rw [(hW.2 c hc).2,(z71 _).mpr (le_of_not_gt hd)])
    simp [hn] at he
  ·intro c hc _
   by_cases hd:W.z3 v c < 1
   ·have hh:=(h.deficit_le c hc hd).trans (min_le_right _ _); linarith
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 have hD:W.z32 v k γ:=by
  refine ⟨h.gamma_ge,hr,by have hp:=h.pebbles_ge; omega,hnum,hwater,h.protection,
   h.largest_lt,?_,?_,h.frontier⟩
  ·intro c hc hp
   rw [(z71 _).mpr (h.two_clean c hc hp)]
   norm_num
  ·intro c hc _
   by_cases hd:W.z3 v c < 1
   ·exact (h.deficit_le c hc hd).trans (min_le_left _ _)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    have hh:=(z107 γ h.gamma_ge).2.2.1
    linarith
 rw [heq]
 exact ⟨rfl,hW,hD,hD.wlc W v hW⟩
theorem z1661 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z6 v) (hsolid:W.z56 v) (hclean:W.Clean v)
  (hc:W.z0.card= k) (hP:2*k≤(W.z5 v).card)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hi:¬ (W.liveIce v).Nonempty) :
  ∃ Q:z1 Id C,
   z170 v (W.z76 v) Q ((W.z76 v).shortage v)∧
   Q.z6 v∧Q.Clean v∧Q.WLC v∧Q.live= W.live∧Q.z0= W.z0∧
   Q.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
   (∀ c∈Q.z0,Q.deficits c=[])∧
   (Q.z132 v k∨Q.z142 v k):=by
 classical
 let F:=W.z76 v
 obtain ⟨hF,hr,hvals,_,_,_,_⟩:=W.z522 v hW hsolid
 have hfc:F.Clean v:=by intro c hcc; rw [hvals c]; exact hclean c hcc
 have hm:∀ e∈F.live,v e < (2/3:ℝ):=by
  intro e he
  have hh:=(W.z110 v he).trans_lt hmax
  linarith
 obtain ⟨Q,ht,hQ,hrQ,hQc,hl,hct,hreg,hpebs,hbal,htwo,_⟩:=F.z542 v hF hr hfc hm
  (by change 2*W.z0.card≤_; rwa [hc])
 have hw:Q.z18 v < (4/27:ℝ):=by
  rw [Q.z320 W v hl]
  exact W.z766 v hi
 have hmQ:z10 Q.live.toList v 0 < (5/9:ℝ):=by simpa only [hl] using! hmax
 have hpQ:(Q.z5 v).card=(W.z5 v).card:=hpebs.symm
 have hwlc:Q.WLC v:=by
  intro c hcc
  have hh:=hQc c hcc
  linarith
 refine ⟨Q,ht,hQ,hQc,hwlc,hl,hct,
  hreg.trans (W.z348 v _ (Finset.filter_subset _ _)),
  fun c hcc => (hbal c hcc).2,?_⟩
 by_cases hp:2*k < (W.z5 v).card
 ·exact Or.inl ⟨hrQ,hQc,by rwa [hpQ],fun c hcc => (hbal c hcc).1,hmQ,hw⟩
 ·have he:(W.z5 v).card=2*k:=by omega
  exact Or.inr ⟨hpQ.trans he,htwo (by change (W.z5 v).card=2*W.z0.card; rwa [hc]),
   hrQ,hQc,hmQ,by linarith⟩
theorem z1092 (W G:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.StageTwoCriticalCore v k frozen) (hW:W.z6 v)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hS:S⊆G.solids X)
  (hγ:∀ c∈G.z0.erase X,0≤γ c)
  (hfirst:∀ c,c≠X→
   ((∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)→
    ∀ e∈G.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
   ((∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)→
    ∃ e∈G.pebbles v c,(z4 v W.live.toList).idxOf e < k))
  (hQ:(G.z11 v X (S ∪ G.ice v X) route γ).z6 v)
  (hP:3*(k-1)≤((G.z11 v X (S ∪ G.ice v X) route γ).z5 v).card)
  (hz:∃ z∈W.live,z∈S∧(z4 v W.live.toList).idxOf z < k) :
  (G.z11 v X (S ∪ G.ice v X) route γ).StageTwoCriticalCore v (k-1) frozen:=by
 classical
 let T:=S ∪ G.ice v X
 let Q:=G.z11 v X T route γ
 change Q.StageTwoCriticalCore v (k-1) frozen
 change Q.z6 v at hQ
 have hT:T⊆G.solids X:=Finset.union_subset hS (Finset.filter_subset _ _)
 have hcW:∀ c∈Q.z0,c∈W.z0:=
  fun c hc => he.z0 ▸ Finset.mem_of_mem_erase hc
 have hne:∀ c∈Q.z0,c≠X:=fun c hc => (Finset.mem_erase.mp hc).1
 have hsub:Q.live⊆W.live:=by
  change G.live \ T⊆W.live
  rw [he.live]; exact Finset.sdiff_subset
 have hreg:Q.registry= W.registry:=
  (G.z119 v X T route γ (G.z190 T X hT)).trans he.registry
 have hqp:Q.z56 v:=W.z88 Q (IsPebble v) hsub hreg h.z33
 have hqi:Q.IceSolid v:=W.z88 Q (IsIce v) hsub hreg h.ice_solid
 have hqt:Q.z48 v:=by
  intro e hel hlow
  have her:e∈W.registry:=(W.z54 e).mpr ⟨hsub hel,h.true_water e (hsub hel) hlow⟩
  rw [←hreg] at her
  exact ((Q.z54 e).mp her).2
 have hrem:∀ e∈G.solids X \ T,IsPebble v e:=by
  intro e hem
  obtain ⟨hes,hen⟩:=Finset.mem_sdiff.mp hem
  by_contra hp
  have hei:¬ IsIce v e:=by
   intro hi
   exact hen (Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hes,hi⟩))
  have hlow:v e < (4/27:ℝ):=by
   by_contra hl
   exact hei ⟨le_of_not_gt hl,lt_of_not_ge hp⟩
  have hel:e∈W.live:=he.live ▸ ((G.z8 X e).mp hes).1
  have hloc:=(G.z8 X e).mp hes |>.2
  rw [he.nonpebbleLocations e hp,h.true_water e hel hlow] at hloc
  cases hloc
 have hsol:∀ c∈Q.z0,Q.solids c= G.solids c ∪
   ((G.solids X \ T).filter (fun e => route e= c)):=by
  intro c hc
  rw [G.z226,G.z186 X T route γ hc,
   Finset.sdiff_eq_self_of_disjoint ((G.z35 (hne c hc)).mono_right hT)]
 have hpebSub:∀ c∈Q.z0,G.pebbles v c⊆Q.pebbles v c:=by
  intro c hc e hee
  obtain ⟨hes,hep⟩:=Finset.mem_filter.mp hee
  apply Finset.mem_filter.mpr
  exact ⟨hsol c hc ▸ Finset.mem_union_left _ hes,hep⟩
 have hpLe:∀ c∈Q.z0,W.z2 v c≤ Q.z2 v c:=by
  intro c hc
  rw [←he.pebbleCounts c]
  exact Finset.card_le_card (hpebSub c hc)
 have hgain:∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c:=by
  intro c hc
  exact (he.gain c (hne c hc)).trans
   (G.z280 v X T route γ c hG.1 hT hc (hγ c hc))
 have hbase:∀ c∈W.z0,(26/27:ℝ)≤ W.z3 v c:=by
  intro c hc
  by_cases hd:W.z3 v c < 1
  ·have hb:=(h.deficit_le c hc hd).trans (min_le_right _ _)
   have hh:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
   linarith
  ·linarith [le_of_not_gt hd]
 have hsame:∀ c∈Q.z0,Q.z3 v c < 1→ Q.solids c= G.solids c:=by
  intro c hc hd
  have hrnil:(G.solids X \ T).filter (fun e => route e= c)=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro e hee
   have hmem:=(Finset.mem_filter.mp hee).1
   have hp:=hrem e hmem
   have hv:v e≤∑ e∈(G.solids X \ T).filter (fun e => route e= c),v e:=
    Finset.single_le_sum (fun f hf => hG.1.value_nonneg f
     ((G.z8 X f).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1).1) hee
   have hb:=hbase c (hcW c hc)
   have hg:=he.gain c (hne c hc)
   have hh:=hγ c hc
   change (2/9:ℝ)≤ v e at hp
   rw [G.z450 v X T route γ c hT hc] at hd
   linarith
  rw [hsol c hc,hrnil,Finset.union_empty]
 have hsameP:∀ c∈Q.z0,Q.z3 v c < 1→ Q.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [hsame c hc hd]
  exact he.pebbleCounts c
 have hdef:∀ c∈Q.z0,z26 (Q.z3 v c)≤ z26 (W.z3 v c):=by
  intro c hc
  exact max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)
 have hlen:∀ c∈Q.z0,(Q.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  exact (G.z405 v X T route γ c hG hT hc (hγ c hc)).trans
   (he.z245 c (hcW c hc) (hne c hc))
 have hiceG:∀ c,G.ice v c= W.ice v c:=by
  intro c
  ext e
  simp only [ice,solids,Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)) ▸ hloc⟩,hi⟩
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live.symm ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)).symm ▸ hloc⟩,hi⟩
 have hiceQ:∀ c∈Q.z0,Q.ice v c= W.ice v c:=by
  intro c hc
  rw [←hiceG c]
  ext e
  simp only [ice,Finset.mem_filter,hsol c hc,Finset.mem_union]
  constructor
  ·rintro ⟨hs | hr,hi⟩
   ·exact ⟨hs,hi⟩
   ·exact False.elim (not_lt_of_ge (hrem e hr.1) hi.2)
  ·rintro ⟨hs,hi⟩; exact ⟨Or.inl hs,hi⟩
 obtain ⟨z,hzl,hzS,hzr⟩:=hz
 have hzn:z∉Q.live:=by
  change z∉G.live \ T
  exact fun hz => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hzS)
 have hEarly:∀ c∈Q.z0,∀ e∈Q.pebbles v c,
   (z4 v W.live.toList).idxOf e < k→
   (z4 v Q.live.toList).idxOf e < k-1:=by
  intro c hc e hee hr
  have hel:=(Q.z8 c e).mp (Finset.mem_filter.mp hee).1 |>.1
  exact z336 W.live Q.live v v hsub (fun _ _ => le_rfl)
   e z hel rfl hzl hzn hr hzr
 refine ⟨h.gamma_ge,hP,fun c hc => (h.min_two c (hcW c hc)).trans (hpLe c hc),hqp,hqi,hqt,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc; rw [hiceQ c hc]; exact h.ice_unique c (hcW c hc)
 ·intro c hc hp e hee
  have hpOld:W.z2 v c=2:=by have hh:=h.min_two c (hcW c hc); have hh':=hpLe c hc; omega
  have heq:Q.pebbles v c= G.pebbles v c:=by
   symm
   apply Finset.eq_of_subset_of_card_le (hpebSub c hc)
   change Q.z2 v c≤ G.z2 v c
   rw [he.pebbleCounts c,hpOld,hp]
  apply hEarly c hc e hee
  exact (hfirst c (hne c hc)).1 (h.two_early c (hcW c hc) hpOld) e (heq ▸ hee)
 ·intro c hc hp
  have hpOld:W.z2 v c=2∨W.z2 v c=3:=by
   have hh:=h.min_two c (hcW c hc); have hh':=hpLe c hc; omega
  have hex:∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k:=by
   rcases hpOld with hh | hh
   ·obtain ⟨e,hee⟩:=Finset.card_pos.mp (show 0 < (W.pebbles v c).card by change 0 < W.z2 v c; omega)
    exact ⟨e,hee,h.two_early c (hcW c hc) hh e hee⟩
   ·exact h.three_early c (hcW c hc) hh
  obtain ⟨e,hee,hr⟩:=(hfirst c (hne c hc)).2 hex
  have heQ:=hpebSub c hc hee
  exact ⟨e,heQ,hEarly c hc e heQ hr⟩
 ·intro c hc hp
  apply (h.two_clean c (hcW c hc) _).trans (hgain c hc)
  have hh:=h.min_two c (hcW c hc); have hh':=hpLe c hc; omega
 ·intro c hc hp
  by_contra hd
  have hd':=lt_of_not_ge hd
  have hpc:=hsameP c hc hd'
  have hh:=h.z104 c (hcW c hc) (by omega)
  exact not_lt_of_ge (hh.trans (hgain c hc)) hd'
 ·intro c hc hd
  rw [hsameP c hc hd]
  exact h.deficient_three c (hcW c hc) ((hgain c hc).trans_lt hd)
 ·intro c hc hd
  have hl:=hlen c hc
  rw [h.deficient_entry c (hcW c hc) ((hgain c hc).trans_lt hd)] at hl
  have hn:=List.length_pos_iff.mpr (Q.z296 v hQ hc hd)
  omega
 ·intro c hc hd
  exact (hdef c hc).trans (h.deficit_le c (hcW c hc) ((hgain c hc).trans_lt hd))
 ·intro c hc hd
  obtain ⟨p⟩:=he.protection c (hne c hc) _ (h.protection c (hcW c hc) ((hgain c hc).trans_lt hd))
  unfold z20
  rw [hsame c hc hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 ·change z10 (G.live \ T).toList v 0 < _
  rw [he.live,z89]
  exact (z91 W.live.toList v _
   (fun e hee => hW.1.value_nonneg e (Finset.mem_toList.mp hee)) 0).trans_lt h.largest_lt
 ·exact h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hsub
   (fun _ _ => le_rfl) (z197 Q.live v frozen) ⟨z,hzl,hzn,hzr⟩
theorem StageTwoCriticalCore.z619 {W Q:z1 Id C} {v:Id→ ℝ}
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (hc:Q.z0= W.z0) (hl:Q.live= W.live)
  (ho:Q.location= W.location) (hf:Q.fluid= W.fluid)
  (hd:∀ c∈Q.z0,Q.deficits c= W.deficits c):Q.StageTwoCriticalCore v k γ:=by
 have hs:∀ c,Q.solids c= W.solids c:=by intro c; simp only [solids,hl,ho]
 have hp:∀ c,Q.pebbles v c= W.pebbles v c:=by intro c; simp only [pebbles,hs]
 have hpc:∀ c,Q.z2 v c= W.z2 v c:=by intro c; simp only [z2,hp]
 have hi:∀ c,Q.ice v c= W.ice v c:=by intro c; simp only [ice,hs]
 have hv:∀ c,Q.z3 v c= W.z3 v c:=by intro c; simp only [z3,hs,hf]
 refine ⟨h.gamma_ge,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·simpa only [z5,hl] using! h.pebbles_ge
 ·simpa only [hc,hpc] using! h.min_two
 ·simpa only [z56,hl,ho] using! h.z33
 ·simpa only [IceSolid,hl,ho] using! h.ice_solid
 ·simpa only [z48,hl,ho] using! h.true_water
 ·simpa only [hc,hi] using! h.ice_unique
 ·simpa only [hc,hpc,hp,hl] using! h.two_early
 ·simpa only [hc,hpc,hp,hl] using! h.three_early
 ·simpa only [hc,hpc,hv] using! h.two_clean
 ·simpa only [hc,hpc,hv] using! h.z104
 ·simpa only [hc,hpc,hv] using! h.deficient_three
 ·intro c hcc hvv
  rw [hd c hcc]
  exact h.deficient_entry c (hc ▸ hcc) ((hv c) ▸ hvv)
 ·simpa only [hc,hv] using! h.deficit_le
 ·simpa only [hc,hv,z20,hs,hf] using! h.protection
 ·simpa only [hl] using! h.largest_lt
 ·simpa only [z151,hl] using! h.frontier
theorem z1291 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hw:W.z48 v) :
  ∀ e∈W.solids X \ (S ∪ W.ice v X),IsPebble v e:=by
 classical
 intro e he
 obtain ⟨hes,hen⟩:=Finset.mem_sdiff.mp he
 obtain ⟨hel,heloc⟩:=(W.z8 X e).mp hes
 by_contra hp
 have hv:v e < (2/9:ℝ):=lt_of_not_ge hp
 by_cases hl:v e < (4/27:ℝ)
 ·have hn:=hw e hel hl
  rw [heloc] at hn
  contradiction
 ·exact hen (Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hes,le_of_not_gt hl,hv⟩))
theorem z1290 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hp:∀ e∈S,IsPebble v e) :
  (S ∪ W.ice v X).filter (IsPebble v)= S:=by
 classical
 ext e
 simp only [Finset.mem_filter,Finset.mem_union]
 constructor
 ·rintro ⟨hs | hi,he⟩
  ·exact hs
  ·exact False.elim (not_lt_of_ge he (Finset.mem_filter.mp hi).2.2)
 ·intro he; exact ⟨Or.inl he,hp e he⟩
theorem z1292 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hS:S⊆W.solids X) (c:C) (hc:c∈W.z0.erase X) :
  (W.z11 v X (S ∪ W.ice v X) route γ).solids c=
   W.solids c ∪ ((W.solids X \ (S ∪ W.ice v X)).filter (fun e => route e= c)):=by
 classical
 have hD:S ∪ W.ice v X⊆W.solids X:=Finset.union_subset hS (Finset.filter_subset _ _)
 rw [W.z226,W.z186 X _ route γ hc,
  Finset.sdiff_eq_self_of_disjoint ((W.z35 (Finset.mem_erase.mp hc).1).mono_right hD)]
theorem z632 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hS:S⊆W.solids X)
  (hSp:∀ e∈S,IsPebble v e) (hp:W.z56 v) (hi:W.IceSolid v) (hw:W.z48 v)
  (hr:∀ e∈W.solids X \ (S ∪ W.ice v X),route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  let D:=S ∪ W.ice v X
  let Q:=W.z11 v X D route γ
  Q.z6 v∧Q.live= W.live \ D∧Q.z0= W.z0.erase X∧
  Q.registry= W.registry∧Q.z0.card+1= W.z0.card∧
  (Q.z5 v).card+S.card=(W.z5 v).card∧
  Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
  Q.liveIce v= W.liveIce v \ W.ice v X∧
  (∀ e∈W.ice v X,e∉Q.live)∧
  (∀ c∈Q.z0,
   Q.solids c= W.solids c ∪ ((W.solids X \ D).filter (fun e => route e= c))∧
   W.solids c⊆Q.solids c∧W.z2 v c≤ Q.z2 v c∧
   Q.ice v c= W.ice v c∧Q.fluid c= W.fluid c+γ c∧
   Q.z3 v c= W.z3 v c+(γ c+∑ e∈(W.solids X \ D).filter (fun e => route e= c),v e)∧
   W.z3 v c≤ Q.z3 v c∧
   Q.deficits c= z34 (W.deficits c) (Q.z3 v c)∧
   (Q.deficits c).length≤(W.deficits c).length∧
   (∀ e∈Q.solids c,e∉W.solids c→ IsPebble v e∧(2/9:ℝ)≤ Q.z3 v c-W.z3 v c)∧
   ((7/9:ℝ)≤ W.z3 v c→ Q.z3 v c < 1→ Q.solids c= W.solids c)):=by
 classical
 let D:=S ∪ W.ice v X
 let Q:=W.z11 v X D route γ
 have hD:D⊆W.solids X:=Finset.union_subset hS (Finset.filter_subset _ _)
 have hDl:D⊆W.live:=fun e he => ((W.z8 X e).mp (hD he)).1
 have hQ:Q.z6 v:=W.z214 v X D route γ hW hX hD hr hγ hsum
 have hreg:Q.registry= W.registry:=W.z119 v X D route γ (W.z190 D X hD)
 have hpeb:Q.z56 v:=W.z88 Q (IsPebble v) Finset.sdiff_subset hreg hp
 have hice:Q.IceSolid v:=W.z88 Q (IsIce v) Finset.sdiff_subset hreg hi
 have hwater:Q.z48 v:=by
  intro e he hve
  have her:e∈W.registry:=(W.z54 e).mpr ⟨(Finset.mem_sdiff.mp he).1,hw e (Finset.mem_sdiff.mp he).1 hve⟩
  exact ((Q.z54 e).mp (hreg.symm ▸ her)).2
 have hP:(Q.z5 v).card+S.card=(W.z5 v).card:=by
  have he:=W.z406 v X D route γ hDl
  change (Q.z5 v).card=_ at he
  rw [show D.filter (IsPebble v)= S from W.z1290 v X S hSp] at he
  have hs:S⊆W.z5 v:=fun e he => Finset.mem_filter.mpr ⟨hDl (Finset.mem_union_left _ he),hSp e he⟩
  have hh:=Finset.card_le_card hs
  omega
 have hIceLive:Q.liveIce v= W.liveIce v \ W.ice v X:=by
  ext e
  simp only [liveIce,Finset.mem_filter,Finset.mem_sdiff]
  change (e∈W.live \ (S ∪ W.ice v X)∧IsIce v e)↔ ((e∈W.live∧IsIce v e)∧e∉W.ice v X)
  constructor
  ·rintro ⟨heD,hi⟩
   obtain ⟨he,hn⟩:=Finset.mem_sdiff.mp heD
   exact ⟨⟨he,hi⟩,fun hh => hn (Finset.mem_union_right S hh)⟩
  ·rintro ⟨⟨he,hi⟩,hn⟩
   refine ⟨Finset.mem_sdiff.mpr ⟨he,?_⟩,hi⟩
   intro hh; rcases Finset.mem_union.mp hh with hs | hc
   ·exact not_lt_of_ge (hSp e hs) hi.2
   ·exact hn hc
 refine ⟨hQ,rfl,rfl,hreg,W.z273 v X D route γ hX,hP,hpeb,hice,hwater,hIceLive,?_,?_⟩
 ·intro e he hl
  exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_union_right S he)
 ·intro c hc
  have hsol:=W.z1292 v X S route γ hS c hc
  have hsub:=W.z504 v X D route γ hD hc
  have hpc:W.z2 v c≤ Q.z2 v c:=Finset.card_le_card
   (Finset.filter_subset_filter (IsPebble v) hsub)
  have hcv:=W.z450 v X D route γ c hD hc
  have hgain:=W.z280 v X D route γ c hW.1 hD hc (hγ c hc)
  have hnew:∀ e∈Q.solids c,e∉W.solids c→ IsPebble v e∧(2/9:ℝ)≤ Q.z3 v c-W.z3 v c:=by
   intro e he hn
   rw [hsol] at he
   have heR:e∈(W.solids X \ D).filter (fun e => route e= c):=(Finset.mem_union.mp he).resolve_left hn
   have heP:=W.z1291 v X S hw e (Finset.mem_filter.mp heR).1
   have heSum:=Finset.single_le_sum (fun f hf => hW.1.value_nonneg f
    ((W.z8 X f).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1).1) heR
   refine ⟨heP,?_⟩
   change (2/9:ℝ)≤ v e at heP
   have hgc:=hγ c hc
   change Q.z3 v c=_ at hcv
   linarith
  have hIce:Q.ice v c= W.ice v c:=by
   apply Finset.Subset.antisymm
   ·intro e he
    have hes:=(Finset.mem_filter.mp he).1
    have hei:=(Finset.mem_filter.mp he).2
    apply Finset.mem_filter.mpr
    refine ⟨?_,hei⟩
    by_contra hn
    exact not_lt_of_ge (hnew e hes hn).1 hei.2
   ·exact Finset.filter_subset_filter (IsIce v) hsub
  have hd:Q.deficits c= z34 (W.deficits c) (Q.z3 v c):=by
   rw [W.z195 v X D route γ c hc,W.z307 v X D route γ c hc]
  refine ⟨hsol,hsub,hpc,hIce,rfl,hcv,hgain,hd,W.z405 v X D route γ c hW hD hc (hγ c hc),hnew,?_⟩
  intro hb hd
  apply Finset.Subset.antisymm _ hsub
  intro e he
  by_contra hn
  have hg:=(hnew e he hn).2
  linarith
omit [LinearOrder Id] in
theorem z730 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (hW:W.z28 v) (hX:X∈W.z0) (hk:2≤ W.z0.card) :
  ∃ Y∈W.z0.erase X,
   (∀ e:Id,(fun _ => Y) e∈W.z0.erase X)∧
   (∀ c,0≤ z21 (W.fluid X) Y c)∧
   (∑ c∈W.z0.erase X,z21 (W.fluid X) Y c)= W.fluid X:=by
 obtain ⟨Y,hY⟩:=z697 W.z0 X hk
 exact ⟨Y,hY,fun _ => hY,fun c => z202 _ Y c (hW.z43 X hX),
  z524 _ _ Y hY⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z731 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 v w i U)
  (cert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S))) :
  (W.z11 v X (S ∪ W.ice v X) route γ).z7 v w i nextU:=by
 classical
 apply W.z117 v X (S ∪ W.ice v X) route γ step i ho hn hv
 refine ⟨cert.matchIdentity,?_,cert.injective,cert.rank_le⟩
 intro g hg hd
 obtain ⟨he,hs⟩:=cert.maps g hg hd
 exact ⟨he,by simpa only [decide_eq_true_eq] using! Finset.mem_union_left (W.ice v X) (of_decide_eq_true hs)⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem StageTwoCriticalCore.z1556 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (rule:z31) (hrule:rule=.r0∨rule=.r1)
  (hk:2≤ k) (hc:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hv:W.z7 v w i U) (h:W.StageTwoCriticalCore v k frozen) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
   StrictMono q∧
   (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
    (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s))∧
   ∃ (route:Id→ C) (γ:C→ ℝ),
    let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
    let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
    let G:=W.z81 v X ps
    let Q:=G.z11 v X (S ∪ G.ice v X) route γ
    (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
    (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
    Q.z6 v∧Q.z7 v w i nextU∧Q.StageTwoCriticalCore v (k-1) frozen∧
    Q.z0.card+1= k∧Q.registry= W.registry∧
    Q.live= W.live \ (S ∪ W.ice v X)∧
    (Q.z5 v).card+rule.level+1=(W.z5 v).card∧
    Q.liveIce v= W.liveIce v \ W.ice v X∧
    (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c∧
     Q.deficits c= z34 (G.deficits c) (Q.z3 v c)):=by
 classical
 have hk0:0 < k:=by omega
 have hrlevel:rule.level≤1:=by rcases hrule with rfl | rfl <;> decide
 have hhigh:2*k < (W.z5 v).card:=by have hh:=h.pebbles_ge; omega
 have hpfx:=W.z426 v hhigh rule (by rcases hrule with rfl | rfl <;> decide)
 obtain ⟨hlen,hfull,X,hX,q,hm,hcar,hbound,hfirst⟩:=
  W.z695 v rule hpfx h.z33 hk0 hc hW.1
 let ps:=z75 (z4 v W.live.toList) rule.level k hk0 hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let G:=W.gather v X ps
 let GS:=W.z81 v X ps
 obtain ⟨hG,hGreg,htargets,_,_,_⟩:=W.z374 v X rule.level k hk0 hW hX
  hlen q hm hcar hbound (fun j => (hfull j).2)
 change G.z6 v at hG
 have he:=W.z460 v X rule.level k hk0 hW hX hlen q hm hcar hbound hfull
 change W.z113 G v X at he
 have hS:S⊆G.solids X:=by
  intro e hee
  have ht:e∈(ps.map Prod.snd).toFinset:=by simpa only [ps,z375] using! hee
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hSp:∀ e∈S,IsPebble v e:=by
  intro e hee
  obtain ⟨r,hr,hget⟩:=(z249 _ _ e).mp (List.mem_toFinset.mp hee)
  rw [z346 hk0 rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  have hs':s < rule.level+1:=List.mem_range.mp hs
  have hrlt:=z238 hk0 rule.level ⟨s,hs'⟩
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hrlt hlen)] at hget
  exact (Option.some.inj hget) ▸ (hfull ⟨rule.level*(k-1)+s,hrlt⟩).1
 have hSc:S.card= rule.level+1:=by
  have hf:S.filter (IsPebble v)= S:=Finset.filter_eq_self.mpr hSp
  have hpc:=W.z419 v hk0 rule (by simpa using! hlen)
  change (S.filter (IsPebble v)).card=_ at hpc
  rw [hf] at hpc
  rw [hpc,min_eq_left]
  have ht:rule.level*(k-1)+rule.level= rule.level*k:=by
   calc
    rule.level*(k-1)+rule.level= rule.level*((k-1)+1):=by ring
    _= rule.level*k:=by congr 1; omega
  omega
 have hpG:G.z56 v:=W.z88 G (IsPebble v)
  (by rw [he.live]) he.registry h.z33
 have hiG:G.IceSolid v:=W.z88 G (IsIce v)
  (by rw [he.live]) he.registry h.ice_solid
 have hwG:G.z48 v:=by
  intro e hel hlow
  have hp:¬ IsPebble v e:=by unfold IsPebble; linarith
  rw [he.nonpebbleLocations e hp]
  exact h.true_water e (he.live ▸ hel) hlow
 have hice:∀ c,G.ice v c= W.ice v c:=by
  intro c
  ext e
  simp only [ice,solids,Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)) ▸ hloc⟩,hi⟩
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live.symm ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)).symm ▸ hloc⟩,hi⟩
 have hGliveIce:G.liveIce v= W.liveIce v:=by simp only [liveIce,he.live]
 have hGX:X∈G.z0:=he.z0.symm ▸ hX
 obtain ⟨Y,hY,hr,hγ,hsum⟩:=G.z730 v X hG.1 hGX (by rw [he.z0,hc]; exact hk)
 let route:Id→ C:=fun _ => Y
 let γ:C→ ℝ:=z21 (G.fluid X) Y
 let T:=S ∪ G.ice v X
 let V:=G.z11 v X T route γ
 obtain ⟨hV,hVl,hVc,hVreg,hVcard,hVP,hVp,hVi,hVt,hVIce,hVgone,hVeff⟩:=
  G.z632 v X S route γ hG hGX hS hSp hpG hiG hwG
   (fun e _ => hr e) (fun c _ => hγ c) hsum
 change V.z6 v at hV
 change (V.z5 v).card+S.card=(G.z5 v).card at hVP
 have hPg:(G.z5 v).card=(W.z5 v).card:=by simp only [z5,he.live]
 have hVP':(V.z5 v).card+rule.level+1=(W.z5 v).card:=by rw [hSc,hPg] at hVP; omega
 have hPlow:3*(k-1)≤(V.z5 v).card:=by have hh:=h.pebbles_ge; omega
 have hz:∃ z∈W.live,z∈S∧(z4 v W.live.toList).idxOf z < k:=by
  let s:Fin (rule.level+1):=⟨0,by omega⟩
  have hrl:=z238 hk0 rule.level s
  have hzlen:=lt_of_lt_of_le hrl hlen
  let z:=(z4 v W.live.toList)[rule.level*(k-1)]'(by simpa [s] using! hzlen)
  have hzl:z∈W.live:=by simpa using! (List.getElem_mem (by simpa [s] using! hzlen):z∈z4 v W.live.toList)
  refine ⟨z,hzl,?_,?_⟩
  ·apply List.mem_toFinset.mpr
   apply (z249 _ _ z).mpr
   refine ⟨rule.level*(k-1),?_,?_⟩
   ·rw [z346 hk0 rule]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),by simp⟩
   ·exact List.getElem?_eq_getElem (by simpa [s] using! hzlen)
  ·dsimp only [z]
   rw [(z38 v W.live.nodup_toList).idxOf_getElem]
   rcases hrule with rfl | rfl <;> simp only [z31.level,zero_mul,one_mul] <;> omega
 have hCore:V.StageTwoCriticalCore v (k-1) frozen:=
  W.z1092 G v h hW X S route γ he hG hS
   (fun c _ => hγ c) (fun c hne => W.z1578 v X rule.level k hk0
    hlen q hm hcar hbound hfull c hne) hV hPlow hz
 have hGv:=W.z495 v X ps w i U hv
 have cert:z83 (z17 U) (z4 v G.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [G,z338,hranks,S] using! z418 U
   (z4 v W.live.toList) k hk0 rule (z38 v W.live.nodup_toList) hlen
 have hVv:=G.z731 v X S route γ step i ho hn hGv cert
 have hag:=W.z312 v X ps
 change G.z129 GS X at hag
 have hGSice:GS.ice v X= G.ice v X:=by unfold ice; rw [hag.solids X]
 let Q:=GS.z11 v X T route γ
 obtain ⟨hcc,hcl,hco,hcf,hcd⟩:=W.z553 v X ps T route γ
 change V.z0= Q.z0 at hcc
 change V.live= Q.live at hcl
 change V.location= Q.location at hco
 change V.fluid= Q.fluid at hcf
 change ∀ c∈V.z0,V.deficits c= Q.deficits c at hcd
 have hQ:Q.z6 v:=(W.z554 v X ps T route γ).mp hV
 have hQcore:Q.StageTwoCriticalCore v (k-1) frozen:=hCore.z619
  hcc.symm hcl.symm hco.symm hcf.symm (fun c hc => (hcd c (hcc.symm ▸ hc)).symm)
 have hQv:Q.z7 v w i nextU:=by
  change V.z7 v w i nextU at hVv
  simpa only [z7,hcl] using! hVv
 have hQreg:Q.registry= W.registry:=by
  rw [show Q.registry= V.registry by simp only [registry,←hcl,←hco]]
  exact hVreg.trans he.registry
 have hQice:Q.liveIce v= W.liveIce v \ W.ice v X:=by
  rw [show Q.liveIce v= V.liveIce v by simp only [liveIce,←hcl],hVIce,hGliveIce,hice X]
 have hQg:∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c:=by
  intro c hcQ
  have hcV:=hcc.symm ▸ hcQ
  have hh:=(he.gain c (Finset.mem_erase.mp hcV).1).trans (hVeff c hcV).2.2.2.2.2.2.1
  have hvv:V.z3 v c= Q.z3 v c:=by simp only [z3,solids,hcl,hco,hcf]
  exact hvv ▸ hh
 refine ⟨hlen,X,hX,q,hm,hfirst,route,γ,?_,hγ,?_,?_⟩
 ·intro e; exact he.z0 ▸ hr e
 ·change (∑ c∈W.z0.erase X,γ c)= GS.fluid X
  rw [←he.z0,←hag.2.2.2.1]; exact hsum
 ·change let Q':=GS.z11 v X (S ∪ GS.ice v X) route γ; _
  rw [hGSice]
  refine ⟨hQ,hQv,hQcore,?_,hQreg,?_,?_,hQice,?_⟩
  ·rw [←hcc,hVcard,he.z0,hc]
  ·change GS.live \ T=_
   rw [←hag.2.1,he.live]
   simp only [T,S,hice X]
  ·change (Q.z5 v).card+rule.level+1=_
   simpa only [z5,hcl] using! hVP'
  ·intro c hcQ
   refine ⟨hQg c hcQ,?_⟩
   rw [GS.z195 v X T route γ c hcQ,
    GS.z307 v X T route γ c hcQ]
theorem z15.z917 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hrule:rule=.r0∨rule=.r1)
  (hranks:step.ranks= z12 A.card rule) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+rule.level+1=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hI:W.z39 v A.card frozen:=h
 have hk:=step.z67 hi he
 have hk0:0 < A.card:=by omega
 obtain ⟨hlen,X,hX,q,hm,hfirst,route,γ,hr,hγ,hs,hQ,hQv,hcore,hcard,hreg,hl,hP,hice,heff⟩:=
  hI.toStageTwoCriticalCore.z1556 W v rule hrule hk hc step hranks i ho hn hW hv
 let G:=W.z81 v X (z75 (z4 v W.live.toList)
  rule.level A.card hk0 hlen q)
 let S:=(z22 (z4 v W.live.toList) (z12 A.card rule)).toFinset
 let Q:=G.z11 v X (S ∪ G.ice v X) route γ
 change Q.z6 v at hQ
 change Q.StageTwoCriticalCore v (A.card-1) frozen at hcore
 change Q.z0.card+1= A.card at hcard
 have hnxt:nextA.card= A.card-1:=by have hh:=step.z46; omega
 have hcQ:Q.z0.card= nextA.card:=by have hh:=step.z46; omega
 have hCore:Q.StageTwoCriticalCore v nextA.card frozen:=hnxt.symm ▸ hcore
 by_cases hiQ:(Q.liveIce v).Nonempty
 ·exact Or.inr ⟨_,.critical frozen,Or.inl rfl,hQ,hQv,⟨hCore,hiQ⟩,hcQ,hreg,hl ▸ Finset.sdiff_subset,hP⟩
 ·obtain ⟨heq,_,hD,_⟩:=hCore.lastIce _ v hQ (by omega) hiQ
  rw [heq] at hD
  exact Or.inr ⟨_,.cleanOrigin frozen,Or.inr rfl,hQ,hQv,hD,hcQ,hreg,hl ▸ Finset.sdiff_subset,hP⟩
theorem z15.z1271 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r1) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 simpa only [z31.level,Nat.add_zero,Nat.add_assoc] using!
  h.z917 W v step .r1 (Or.inr rfl) hranks i hi ho hn hW hc hv
theorem z15.z1270 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r0) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+1=(W.z5 v).card:=by
 simpa only [z31.level,Nat.add_zero,Nat.add_assoc] using!
  h.z917 W v step .r0 (Or.inl rfl) hranks i hi ho hn hW hc hv
theorem z131.z1244 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (sel:W.z131 v A.card) (hEarly:(sel.q 0).val < A.card) :
  let S:=({sel.item 0,sel.item 1,sel.item 2}:Finset Id)
  let D:=S ∪ W.ice v sel.carrier
  ∃ Y∈W.z0.erase sel.carrier,
   let Q:=W.z11 v sel.carrier D (fun _ => Y) (z21 (W.fluid sel.carrier) Y)
   Q.z6 v∧Q.z7 v w i nextU∧
   (Q.z39 v nextA.card frozen∨Q.z32 v nextA.card frozen)∧
   Q.live= W.live \ D∧Q.registry= W.registry∧Q.z0= W.z0.erase sel.carrier∧
   Q.z0.card= nextA.card∧(Q.z5 v).card+3=(W.z5 v).card∧
   Q.liveIce v= W.liveIce v \ W.ice v sel.carrier∧
   (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c∧
    Q.deficits c= z34 (W.deficits c) (Q.z3 v c)∧
    (Q.deficits c).length≤(W.deficits c).length∧Q.ice v c= W.ice v c):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 let S:Finset Id:={sel.item 0,sel.item 1,sel.item 2}
 let D:=S ∪ W.ice v sel.carrier
 have hS:S⊆W.solids sel.carrier:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> exact (Finset.mem_filter.mp (sel.item_mem _)).1
 have hSp:∀ e∈S,IsPebble v e:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> exact (Finset.mem_filter.mp (sel.item_mem _)).2
 have hScard:S.card=3:=by
  have h01:sel.item 0≠sel.item 1:=fun hh => (by decide:(0:Fin 3)≠1) (sel.z281 hh)
  have h02:sel.item 0≠sel.item 2:=fun hh => (by decide:(0:Fin 3)≠2) (sel.z281 hh)
  have h12:sel.item 1≠sel.item 2:=fun hh => (by decide:(1:Fin 3)≠2) (sel.z281 hh)
  simp [S,h01,h02,h12]
 obtain ⟨Y,hY,hr,hγ,hsum⟩:=W.z730 v sel.carrier hW.1 sel.mem (by omega)
 obtain ⟨hQ,hL,hC,hReg,hCard,hP,hp,hiQ,hw,hIce,_,hout⟩:=
  W.z632 v sel.carrier S (fun _ => Y) (z21 (W.fluid sel.carrier) Y)
   hW sel.mem hS hSp h.z33 h.ice_solid h.true_water (fun e _ => hr e) (fun c _ => hγ c) hsum
 let Q:=W.z11 v sel.carrier D (fun _ => Y) (z21 (W.fluid sel.carrier) Y)
 have hP3:(Q.z5 v).card+3=(W.z5 v).card:=by simpa only [hScard] using! hP
 have cert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [z27,hranks,List.mem_toFinset] using! sel.z795 U hk
 have hQv:Q.z7 v w i nextU:=W.z731 v sel.carrier S
  (fun _ => Y) (z21 (W.fluid sel.carrier) Y) step i ho hn hv cert
 have hCore:Q.StageTwoCriticalCore v (A.card-1) frozen:=
  z1092 W W v h hW sel.carrier S
   (fun _ => Y) (z21 (W.fluid sel.carrier) Y) (z113.refl W v sel.carrier)
   hW hS (fun c _ => hγ c) (fun _ _ => ⟨fun hh => hh,fun hh => hh⟩) hQ
   (by have hh:=h.pebbles_ge; omega)
   ⟨sel.item 0,sel.z282 0,by simp [S],by rwa [sel.z201]⟩
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hMode:Q.z39 v nextA.card frozen∨Q.z32 v nextA.card frozen:=by
  rw [hnk] at hCore
  by_cases hiQ:(Q.liveIce v).Nonempty
  ·exact Or.inl ⟨hCore,hiQ⟩
  ·obtain ⟨he,_,hD,_⟩:=hCore.lastIce Q v hQ (by omega) hiQ
   exact Or.inr (he ▸ hD)
 have hQcard:Q.z0.card= nextA.card:=by
  change (W.z0.erase sel.carrier).card=_
  rw [Finset.card_erase_of_mem sel.mem,hc,hnk]
 refine ⟨Y,hY,hQ,hQv,hMode,hL,hReg,hC,hQcard,hP3,hIce,?_⟩
 intro c hcc
 obtain ⟨_,_,_,hice,_,_,hg,hd,hlen,_,_⟩:=hout c hcc
 exact ⟨hg,hd,hlen,hice⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem StageTwoCriticalCore.z366 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ):W.z123 v k:=by
 refine ⟨h.pebbles_ge,h.min_two,h.z33,h.ice_solid,h.ice_unique,h.deficient_three,
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,
  fun c hc hd => by rw [h.deficient_entry c hc hd]; omega,?_⟩
 intro c hc hd
 have hh:=(h.deficit_le c hc hd).trans (min_le_right _ _)
 have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
 linarith
omit [DecidableEq C] in
theorem z1108 (W Q:z1 Id C) (v u:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z151 v k γ) (hγ:0≤γ)
  (hl:Q.live⊆W.live) (hdec:∀e∈Q.live,u e≤ v e)
  (hsafe:z240 Q.live v u γ):Q.z151 u k γ:=by
 apply (Q.z526 u k γ hγ).mpr
 intro e he hge hbe
 have hf:=hsafe.fixed he hge hbe
 have hr:=(W.z526 v k γ hγ).mp h e (hl he) (hf ▸ hge) (hf ▸ hbe)
 have hh:=z401 W.live Q.live v u hl hdec e he hf
 omega
theorem StageTwoCriticalCore.z68 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v k γ)
  (c:C) (hc:c∈W.z0) (e:Id) (he:e∈W.solids c)
  (hice:IsIce v e) (hp:4≤ W.z2 v c) :
  (W.z68 v e).StageTwoCriticalCore (Function.update v e (1/9)) k γ:=by
 classical
 let Q:=W.z68 v e
 let u:=Function.update v e (1/9:ℝ)
 have hbase:=(h.z366 W v).z68 W v hW c hc e he hice hp
 have hpeb:=W.z367 v e hice
 have hcount:∀d,Q.z2 u d= W.z2 v d:=fun d => congrArg Finset.card (hpeb d)
 have hval:=W.z664 v e c
 have hclean:=W.z568 v hW c hc e he hice hp
 have hdiff:∀d,Q.z3 u d < 1→ d≠c:=by
  intro d hd hdc
  subst d
  exact not_lt_of_ge hclean hd
 have hnot:∀d,d≠c→ e∉W.solids d:=
  fun d hdc hes => Finset.disjoint_left.mp (W.z35 hdc) hes he
 have hdec:∀f,u f≤ v f:=by
  intro f
  by_cases hfe:f= e
  ·subst f; simp only [u,Function.update_self]; linarith [hice.1]
  ·exact le_of_eq (Function.update_of_ne hfe _ _)
 have hfixed:∀f,IsPebble v f→ u f= v f:=by
  intro f hpf
  apply Function.update_of_ne
  intro hfe; subst f
  exact not_lt_of_ge hpf hice.2
 have hrank:∀f∈W.live,IsPebble v f→
   (z4 u Q.live.toList).idxOf f≤(z4 v W.live.toList).idxOf f:=by
  intro f hf hpf
  have hh:=z401 W.live Q.live v u
   Finset.Subset.rfl (fun f _ => hdec f) f hf (hfixed f hpf)
  omega
 refine ⟨h.gamma_ge,hbase.pebbles_ge,hbase.min_two,hbase.z33,hbase.ice_solid,
  W.z663 v e h.true_water,hbase.ice_unique,?_,?_,?_,?_,
  hbase.deficient_three,?_,?_,?_,?_,?_⟩
 ·intro d hd hp2 f hfp
  have hfold:f∈W.pebbles v d:=by rwa [hpeb] at hfp
  have hf:=(W.z16 v d f).mp hfold
  have hearly:=h.two_early d hd (by rwa [hcount] at hp2) f hfold
  exact (hrank f ((W.z8 d f).mp hf.1).1 hf.2).trans_lt hearly
 ·intro d hd hp3
  obtain ⟨f,hf,hfr⟩:=h.three_early d hd (by rwa [hcount] at hp3)
  have hfp:=(W.z16 v d f).mp hf
  refine ⟨f,?_,(hrank f ((W.z8 d f).mp hfp.1).1 hfp.2).trans_lt hfr⟩
  rwa [hpeb]
 ·intro d hd hp2
  have hp2old:W.z2 v d=2:=by rwa [hcount] at hp2
  have hdc:d≠c:=by intro hh; subst d; omega
  rw [hval d he hdc]
  exact h.two_clean d hd hp2old
 ·intro d hd hp4
  by_cases hdc:d= c
  ·subst d; exact hclean
  ·rw [hval d he hdc]
   exact h.z104 d hd (by rwa [hcount] at hp4)
 ·intro d hd hh
  have hdc:=hdiff d hh
  change ((W.z100 v e (1/9)).deficits d).length=1
  rw [W.z508 v e (1/9) c d he hdc hd hW.2]
  exact h.deficient_entry d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  rw [hval d he hdc]
  exact h.deficit_le d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  obtain ⟨p⟩:=h.protection d hd (by rwa [hval d he hdc] at hh)
  have hn:=hnot d hdc
  have hs:Q.solids d= W.solids d:=by rw [W.z662,Finset.erase_eq_of_notMem hn]
  have hf:Q.fluid d= W.fluid d:=by simp [Q,z1.z68,z100,z92,hn]
  unfold z20
  rw [hs,hf]
  exact ⟨p.z486 (fun f hfs => Function.update_of_ne (by intro hfe; subst f; exact hn hfs) _ _)⟩
 ·exact (z270 W.live.toList v u
   (fun f hf => hW.1.value_nonneg f (Finset.mem_toList.mp hf)) (fun f _ => hdec f) 0).trans_lt h.largest_lt
 ·exact W.z1108 Q v u h.frontier (by linarith [h.gamma_ge])
   Finset.Subset.rfl (fun f _ => hdec f)
   (z940 Q.live v γ (1/9) e (by linarith [h.gamma_ge]))
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z1017 (W:z1 Id C) (v:Id→ ℝ)
  (e f:Id) (hi:IsIce v e) (hf:f∈W.live) (hp:IsPebble v f) :
  (z4 (Function.update v e (1/9)) (W.z68 v e).live.toList).idxOf f=
   (z4 v W.live.toList).idxOf f:=by
 classical
 have hfe:f≠e:=by intro hh; subst f; exact not_lt_of_ge hp hi.2
 let u:=Function.update v e (1/9:ℝ)
 have huf:u f= v f:=Function.update_of_ne hfe _ _
 have hpre:∀ a,z86 u a f↔ z86 v a f:=by
  intro a
  by_cases ha:a= e
  ·subst a
   have hn:¬ z86 u e f:=by
    intro hh
    have hv:=z244 hh
    rw [huf,show u e=(1/9:ℝ) from Function.update_self e _ _] at hv
    change (2/9:ℝ)≤ v f at hp
    linarith
   have ho:¬ z86 v e f:=by
    intro hh
    have hv:=z244 hh
    exact not_lt_of_ge (hp.trans hv) hi.2
   exact iff_of_false hn ho
  ·simp only [z86,u,Function.update_of_ne ha,Function.update_of_ne hfe]
 change (z4 u W.live.toList).idxOf f=_
 rw [z500 W.live u f hf,
  z500 W.live v f hf]
 congr 1
 ext a
 simp only [Finset.mem_filter,hpre]
theorem z1093 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v k frozen)
  (X:C) (hX:X∈W.z0) (hpX:4≤ W.z2 v X)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (hv:W.z7 v w i U) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),
   Q.z6 u∧Q.StageTwoCriticalCore u k frozen∧Q.z7 u w i U∧
   Q.live= W.live∧Q.z0= W.z0∧
   (∀ c,Q.pebbles u c= W.pebbles v c)∧Q.z5 u= W.z5 v∧
   Q.ice u X=∅∧(∀ e,u e≤ v e)∧
   (∀ e,IsPebble v e→ u e= v e)∧
   (∀ e∈W.live,IsPebble v e→ (z4 u Q.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)∧
   ((Q= W∧u= v∧W.ice v X=∅∧Q.registry= W.registry)∨
    ∃ e∈W.ice v X,Q= W.z68 v e∧u= Function.update v e (1/9)∧
     Q.registry= insert e W.registry):=by
 classical
 by_cases he:W.ice v X=∅
 ·exact ⟨W,v,hW,h,hv,rfl,rfl,fun _ => rfl,rfl,he,fun _ => le_rfl,fun _ _ => rfl,
   fun _ _ _ => rfl,Or.inl ⟨rfl,rfl,he,rfl⟩⟩
 ·obtain ⟨e,hei⟩:=Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨hes,hi⟩:=Finset.mem_filter.mp hei
  have hcap:=h.ice_unique X hX
  have hset:W.ice v X={e}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hei,by
   intro a ha
   exact Finset.card_le_one.mp hcap a ha e hei⟩
  have heL:=((W.z8 X e).mp hes).1
  have hdec:∀ f,Function.update v e (1/9:ℝ) f≤ v f:=by
   intro f; by_cases hf:f= e
   ·subst f; simp only [Function.update_self]; linarith [hi.1]
   ·exact (Function.update_of_ne hf _ _).le
  refine ⟨W.z68 v e,Function.update v e (1/9),W.z470 v e X hes hW,
   h.z68 W v hW X hX e hes hi hpX,
   W.z791 v e hi w i U hW.1 hv,rfl,rfl,
   W.z367 v e hi,W.z455 v e hi,?_,hdec,?_,?_,
   Or.inr ⟨e,hei,rfl,rfl,W.z792 v e heL⟩⟩
  ·rw [W.z454,hset,Finset.erase_singleton]
  ·intro f hp
   apply Function.update_of_ne
   intro hh; subst f; exact not_lt_of_ge hp hi.2
  ·intro f hf hp
   exact W.z1017 v e f hi hf hp
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1646 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v k frozen)
  (X Z:C) (a b d:Id) (hk:0 < k) (hX:X∈W.z0) (hZ:Z∈W.z0)
  (hXZ:X≠Z) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X)
  (hd:d∈W.pebbles v Z) (hab:a≠b) (hpX:4≤ W.z2 v X)
  (hiX:W.ice v X=∅) (hdRank:(z4 v W.live.toList).idxOf d= k-1)
  (hclean:1≤(W.z11 v X {d,a,b} (fun _ => Z)
   (z21 (W.fluid X) Z)).z3 v Z) :
  let Q:=W.z11 v X {d,a,b} (fun _ => Z) (z21 (W.fluid X) Z)
  Q.z6 v∧Q.StageTwoCriticalCore v (k-1) frozen∧Q.registry= W.registry∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   (∀ c∈Q.z0,Q.ice v c= W.ice v c):=by
 classical
 let S:Finset Id:={d,a,b}
 let Q:=W.z11 v X S (fun _ => Z) (z21 (W.fluid X) Z)
 obtain ⟨hS,hSc,hSp,hSX,hZS,hCV,hLists,hCount,hP⟩:=W.z826 v X Z a b d hZ hXZ ha hb hd hab
 have hQ:Q.z6 v:=W.z189 v X Z S hW hX hZ hXZ hS
 have hreg:Q.registry= W.registry:=W.z119 v X S _ _ (W.z236 S X Z hS)
 have hpZ:3≤ Q.z2 v Z:=by have hh:=h.min_two Z hZ; change Q.z2 v Z+3=_ at hCount; omega
 have hs:∀ c∈Q.z0,c≠Z→ Q.solids c= W.solids c:=fun c hc hz => W.z243 v X Z c S hS hc hz
 have hf:∀ c,c≠Z→ Q.fluid c= W.fluid c:=fun c hz => W.z441 v X Z c S hz
 have hv:∀ c∈Q.z0,c≠Z→ Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c:=
  fun c hc hz => W.z223 v X Z c S hS hc hz hW.2
 have hp:∀ c∈Q.z0,c≠Z→ Q.z2 v c= W.z2 v c:=by
  intro c hc hz; unfold z2 pebbles; rw [hs c hc hz]
 have hIce:∀ c∈Q.z0,Q.ice v c= W.ice v c:=by
  intro c hc
  by_cases hz:c= Z
  ·subst c
   have hfilter:∀ c,(W.solids c \ S).filter (IsIce v)= W.ice v c:=by
    intro c
    ext e
    simp only [Finset.mem_filter,Finset.mem_sdiff,ice]
    constructor
    ·rintro ⟨⟨he,_⟩,hi⟩; exact ⟨he,hi⟩
    ·rintro ⟨he,hi⟩
     refine ⟨⟨he,?_⟩,hi⟩
     intro hs
     exact not_lt_of_ge (Finset.mem_filter.mp (hSp hs)).2 hi.2
   change (Q.solids Z).filter (IsIce v)=_
   rw [W.z277 v X Z S hZ hXZ,Finset.filter_union,hfilter Z,hfilter X]
   rw [hiX,Finset.union_empty]
  ·unfold ice; rw [hs c hc hz]
 have hqp:Q.z56 v:=W.z88 Q (IsPebble v) Finset.sdiff_subset hreg h.z33
 have hqi:Q.IceSolid v:=W.z88 Q (IsIce v) Finset.sdiff_subset hreg h.ice_solid
 have hqt:Q.z48 v:=by
  intro e he hlow
  have her:=(W.z54 e).mpr ⟨(Finset.mem_sdiff.mp he).1,h.true_water e (Finset.mem_sdiff.mp he).1 hlow⟩
  exact ((Q.z54 e).mp (hreg.symm ▸ her)).2
 have hdL:=((W.z8 Z d).mp (Finset.mem_filter.mp hd).1).1
 have hdN:d∉Q.live:=by change d∉W.live \ {d,a,b}; simp
 have hEarly:∀ e∈Q.live,(z4 v W.live.toList).idxOf e < k→
   (z4 v Q.live.toList).idxOf e < k-1:=by
  intro e he hr
  exact z336 W.live Q.live v v Finset.sdiff_subset (fun _ _ => le_rfl)
   e d he rfl hdL hdN hr (by rw [hdRank]; omega)
 have hZearly:Q.z2 v Z=3→ ∃ e∈Q.pebbles v Z,(z4 v Q.live.toList).idxOf e < k-1:=by
  intro hpQ
  have hpOld:W.z2 v Z=2:=by
   have hh:=h.min_two Z hZ
   change Q.z2 v Z+3=_ at hCount
   omega
  obtain ⟨e,he,hed⟩:=Finset.exists_mem_ne (s:=W.pebbles v Z) (by change 1 < W.z2 v Z; omega) d
  have hes:=(Finset.mem_filter.mp he).1
  have hnX:e∉W.solids X:=fun hx => Finset.disjoint_left.mp (W.z35 hXZ) hx hes
  have heS:e∉S:=by
   intro hh
   simp only [S,Finset.mem_insert,Finset.mem_singleton] at hh
   rcases hh with rfl | rfl | rfl
   ·exact hed rfl
   ·exact hnX (Finset.mem_filter.mp ha).1
   ·exact hnX (Finset.mem_filter.mp hb).1
  have heQ:e∈Q.pebbles v Z:=by
   apply Finset.mem_filter.mpr
   refine ⟨?_,(Finset.mem_filter.mp he).2⟩
   rw [W.z277 v X Z S hZ hXZ]
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hes,heS⟩)
  exact ⟨e,heQ,hEarly e ((Q.z8 Z e).mp (Finset.mem_filter.mp heQ).1).1 (h.two_early Z hZ hpOld e he)⟩
 have hCore:Q.StageTwoCriticalCore v (k-1) frozen:=by
  refine ⟨h.gamma_ge,by have hh:=h.pebbles_ge; change (Q.z5 v).card+3=_ at hP; omega,
   ?_,hqp,hqi,hqt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro c hc; by_cases hz:c= Z
   ·subst c; omega
   ·rw [hp c hc hz]; exact h.min_two c (Finset.mem_of_mem_erase hc)
  ·intro c hc; rw [hIce c hc]; exact h.ice_unique c (Finset.mem_of_mem_erase hc)
  ·intro c hc hpc e he
   have hz:c≠Z:=by intro hh; subst c; omega
   have heOld:e∈W.pebbles v c:=by simpa only [pebbles,hs c hc hz] using! he
   exact hEarly e ((Q.z8 c e).mp (Finset.mem_filter.mp he).1).1
    (h.two_early c (Finset.mem_of_mem_erase hc) (by rwa [hp c hc hz] at hpc) e heOld)
  ·intro c hc hpc
   by_cases hz:c= Z
   ·subst c; exact hZearly hpc
   ·obtain ⟨e,he,hr⟩:=h.three_early c (Finset.mem_of_mem_erase hc) (by rwa [hp c hc hz] at hpc)
    have heQ:e∈Q.pebbles v c:=by simpa only [pebbles,hs c hc hz] using! he
    exact ⟨e,heQ,hEarly e ((Q.z8 c e).mp (Finset.mem_filter.mp heQ).1).1 hr⟩
  ·intro c hc hpc
   have hz:c≠Z:=by intro hh; subst c; omega
   rw [(hv c hc hz).1]
   exact h.two_clean c (Finset.mem_of_mem_erase hc) (by rwa [hp c hc hz] at hpc)
  ·intro c hc hpc
   by_cases hz:c= Z
   ·subst c; exact hclean
   ·rw [(hv c hc hz).1]; exact h.z104 c (Finset.mem_of_mem_erase hc) (by rwa [hp c hc hz] at hpc)
  ·intro c hc hd
   have hz:c≠Z:=by intro hh; subst c; exact not_lt_of_ge hclean hd
   rw [hp c hc hz]; exact h.deficient_three c (Finset.mem_of_mem_erase hc) ((hv c hc hz).1 ▸ hd)
  ·intro c hc hd
   have hz:c≠Z:=by intro hh; subst c; exact not_lt_of_ge hclean hd
   rw [(hv c hc hz).2]; exact h.deficient_entry c (Finset.mem_of_mem_erase hc) ((hv c hc hz).1 ▸ hd)
  ·intro c hc hd
   have hz:c≠Z:=by intro hh; subst c; exact not_lt_of_ge hclean hd
   rw [(hv c hc hz).1]; exact h.deficit_le c (Finset.mem_of_mem_erase hc) ((hv c hc hz).1 ▸ hd)
  ·intro c hc hd
   have hz:c≠Z:=by intro hh; subst c; exact not_lt_of_ge hclean hd
   unfold z20
   rw [hs c hc hz,hf c hz]
   exact h.protection c (Finset.mem_of_mem_erase hc) ((hv c hc hz).1 ▸ hd)
  ·rw [show Q.live= W.live \ S from rfl,z89]
   exact (z91 W.live.toList v _ (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·exact h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) Finset.sdiff_subset (fun _ _ => le_rfl)
    (z197 Q.live v frozen) ⟨d,hdL,hdN,by rw [hdRank]; omega⟩
 exact ⟨hQ,hCore,hreg,hP,hIce⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z131.z1261 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (sel:W.z131 v A.card) (hlate:A.card≤(sel.q 0).val)
  (hlow:z10 W.live.toList v (A.card-1)≤5/18) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card frozen∨Q.z32 u nextA.card frozen)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧(∀ e,u e≤ v e):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨Z,hZ,hd,hXZ⟩:=sel.z614 hk hW.1 h.z33 hlate
 have hpX:=sel.z723 h hlate
 obtain ⟨G,u,hG,hCore,hGv,hLive,hCt,hPeb,hP,hIce,hdec,hfixed,hRank,hTrace⟩:=
  W.z1093 v hW h sel.carrier sel.mem hpX w i U hv
 let a:=sel.item 1
 let b:=sel.item 2
 let d:=sel.boundary hk
 have ha:a∈G.pebbles u sel.carrier:=by rw [hPeb]; exact sel.item_mem 1
 have hb:b∈G.pebbles u sel.carrier:=by rw [hPeb]; exact sel.item_mem 2
 have hdG:d∈G.pebbles u Z:=by rw [hPeb]; exact hd
 have hab:a≠b:=fun hh => (by decide:(1:Fin 3)≠2) (sel.z281 hh)
 have hGX:sel.carrier∈G.z0:=hCt.symm ▸ sel.mem
 have hGZ:Z∈G.z0:=hCt.symm ▸ hZ
 have hGXcount:4≤ G.z2 u sel.carrier:=by simpa only [z2,hPeb] using! hpX
 have hRanks:∀ s,(z4 u G.live.toList).idxOf (sel.item s)=(sel.q s).val:=by
  intro s
  rw [hRank _ (sel.z282 s) (Finset.mem_filter.mp (sel.item_mem s)).2,sel.z201]
 have hdRank:(z4 u G.live.toList).idxOf d= A.card-1:=by
  rw [hRank _ (sel.z356 hk) (Finset.mem_filter.mp hd).2,sel.z417]
 have hitemlow:∀ s,u (sel.item s)≤5/18:=by
  intro s
  rw [hfixed _ (Finset.mem_filter.mp (sel.item_mem s)).2]
  have hr:A.card-1≤(z4 v W.live.toList).idxOf (sel.item s):=by
   rw [sel.z201]
   have hh:=sel.mono.monotone (show (0:Fin 3)≤ s from Fin.zero_le s)
   change (sel.q 0).val≤(sel.q s).val at hh
   omega
  have hvv:=W.z205 v hW.1.value_nonneg hr
  rw [W.z60 v _ (sel.z282 s)] at hvv
  exact hvv.trans hlow
 have hdlow:u d≤5/18:=by
  rw [hfixed _ (Finset.mem_filter.mp hd).2,sel.z615]
  exact hlow
 have hcleanX:=hCore.z104 sel.carrier hGX hGXcount
 have hPair:({a,b}:Finset Id)⊆G.solids sel.carrier:=by
  intro e he; simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact (Finset.mem_filter.mp (by assumption)).1
 have hsum:=Finset.sum_sdiff hPair (f:=u)
 have hpairvalue:∑ e∈({a,b}:Finset Id),u e= u a+u b:=by simp [hab]
 rw [hpairvalue] at hsum
 have hRet:4/9≤ G.fluid sel.carrier+∑ e∈G.solids sel.carrier \ {a,b},u e:=by
  change 1≤ G.fluid sel.carrier+∑ e∈G.solids sel.carrier,u e at hcleanX
  have haL:=hitemlow 1
  have hbL:=hitemlow 2
  dsimp only [a,b] at*
  linarith
 let Q:=G.z11 u sel.carrier {d,a,b} (fun _ => Z) (z21 (G.fluid sel.carrier) Z)
 obtain ⟨_,_,_,_,_,hCV,_,_,_⟩:=G.z826 u sel.carrier Z a b d hGZ hXZ ha hb hdG hab
 have hOldZ:26/27≤ G.z3 u Z:=by
  by_cases hz:G.z3 u Z < 1
  ·have hh:=(hCore.deficit_le Z hGZ hz).trans (min_le_right _ _)
   have hb:1-G.z3 u Z≤ z26 (G.z3 u Z):=le_max_right _ _
   linarith
  ·linarith
 have hClean:1≤ Q.z3 u Z:=by
  change Q.z3 u Z=_ at hCV
  linarith
 obtain ⟨hQ,hQC,hReg,hQP,hIceQ⟩:=z1646 G u hG hCore sel.carrier Z a b d hk
  hGX hGZ hXZ ha hb hdG hab hGXcount hIce hdRank hClean
 have cert:z83 (z17 U) (z4 u G.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈({d,a,b}:Finset Id))):=by
  have hc0:=z821 (z17 U) (z4 u G.live.toList) d a b A.card hk
   (z145 U) (z38 u G.live.nodup_toList)
   (by simp [d,hLive,sel.z356 hk]) (by simp [a,hLive,sel.z282 1]) (by simp [b,hLive,sel.z282 2])
   (by rw [hdRank,hRanks]; have hh:(sel.q 0).val < (sel.q 1).val:=sel.mono (by decide); omega)
   (by rw [hRanks,hRanks]; exact sel.mono (by decide))
   (by rw [hdRank]; omega)
   (by rw [hRanks]; have hh:=sel.bound 1; norm_num at hh; omega)
   (by rw [hRanks]; have hh:=sel.bound 2; norm_num at hh; omega)
  simpa only [z27,hranks,List.mem_toFinset] using! hc0
 have hQv:Q.z7 u w i nextU:=G.z117 u sel.carrier {d,a,b}
  (fun _ => Z) (z21 (G.fluid sel.carrier) Z) step i ho hn hGv cert
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hMode:Q.z39 u nextA.card frozen∨Q.z32 u nextA.card frozen:=by
  rw [hnk] at hQC
  by_cases hh:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hh⟩
  ·obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ (by omega) hh
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,hQ,hQv,hMode,?_,?_,?_,hdec⟩
 ·change (G.z0.erase sel.carrier).card=_
  rw [Finset.card_erase_of_mem hGX,hCt,hc,hnk]
 ·change G.live \ _⊆W.live
  rw [hLive]; exact Finset.sdiff_subset
 ·exact hQP.trans (congrArg Finset.card hP)
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1643 (W G:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.StageTwoCriticalCore v k frozen) (hW:W.z6 v)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hS:S⊆G.solids X)
  (hγ:∀ c∈G.z0.erase X,0≤γ c)
  (hQ:(G.z11 v X S route γ).z6 v)
  (hP:3*(k-1)≤((G.z11 v X S route γ).z5 v).card)
  (hnoIce:G.ice v X=∅)
  (htwoEarly:∀ c∈(G.z11 v X S route γ).z0,
   (G.z11 v X S route γ).z2 v c=2→
   ∀ e∈(G.z11 v X S route γ).pebbles v c,
    (z4 v (G.z11 v X S route γ).live.toList).idxOf e < k-1)
  (hthreeEarly:∀ c∈(G.z11 v X S route γ).z0,
   (G.z11 v X S route γ).z2 v c=3→
   ∃ e∈(G.z11 v X S route γ).pebbles v c,
    (z4 v (G.z11 v X S route γ).live.toList).idxOf e < k-1)
  (hfrontier:(G.z11 v X S route γ).z151 v (k-1) frozen) :
  (G.z11 v X S route γ).StageTwoCriticalCore v (k-1) frozen:=by
 classical
 let T:=S
 let Q:=G.z11 v X T route γ
 change Q.StageTwoCriticalCore v (k-1) frozen
 change Q.z6 v at hQ
 have hT:T⊆G.solids X:=hS
 have hcW:∀ c∈Q.z0,c∈W.z0:=
  fun c hc => he.z0 ▸ Finset.mem_of_mem_erase hc
 have hne:∀ c∈Q.z0,c≠X:=fun c hc => (Finset.mem_erase.mp hc).1
 have hsub:Q.live⊆W.live:=by
  change G.live \ T⊆W.live
  rw [he.live]; exact Finset.sdiff_subset
 have hreg:Q.registry= W.registry:=
  (G.z119 v X T route γ (G.z190 T X hT)).trans he.registry
 have hqp:Q.z56 v:=W.z88 Q (IsPebble v) hsub hreg h.z33
 have hqi:Q.IceSolid v:=W.z88 Q (IsIce v) hsub hreg h.ice_solid
 have hqt:Q.z48 v:=by
  intro e hel hlow
  have her:e∈W.registry:=(W.z54 e).mpr ⟨hsub hel,h.true_water e (hsub hel) hlow⟩
  rw [←hreg] at her
  exact ((Q.z54 e).mp her).2
 have hrem:∀ e∈G.solids X \ T,IsPebble v e:=by
  intro e hem
  obtain ⟨hes,hen⟩:=Finset.mem_sdiff.mp hem
  by_contra hp
  have hei:¬ IsIce v e:=by
   intro hi
   have hem:e∈G.ice v X:=Finset.mem_filter.mpr ⟨hes,hi⟩
   rw [hnoIce] at hem
   exact Finset.notMem_empty e hem
  have hlow:v e < (4/27:ℝ):=by
   by_contra hl
   exact hei ⟨le_of_not_gt hl,lt_of_not_ge hp⟩
  have hel:e∈W.live:=he.live ▸ ((G.z8 X e).mp hes).1
  have hloc:=(G.z8 X e).mp hes |>.2
  rw [he.nonpebbleLocations e hp,h.true_water e hel hlow] at hloc
  cases hloc
 have hsol:∀ c∈Q.z0,Q.solids c= G.solids c ∪
   ((G.solids X \ T).filter (fun e => route e= c)):=by
  intro c hc
  rw [G.z226,G.z186 X T route γ hc,
   Finset.sdiff_eq_self_of_disjoint ((G.z35 (hne c hc)).mono_right hT)]
 have hpebSub:∀ c∈Q.z0,G.pebbles v c⊆Q.pebbles v c:=by
  intro c hc e hee
  obtain ⟨hes,hep⟩:=Finset.mem_filter.mp hee
  apply Finset.mem_filter.mpr
  exact ⟨hsol c hc ▸ Finset.mem_union_left _ hes,hep⟩
 have hpLe:∀ c∈Q.z0,W.z2 v c≤ Q.z2 v c:=by
  intro c hc
  rw [←he.pebbleCounts c]
  exact Finset.card_le_card (hpebSub c hc)
 have hgain:∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c:=by
  intro c hc
  exact (he.gain c (hne c hc)).trans
   (G.z280 v X T route γ c hG.1 hT hc (hγ c hc))
 have hbase:∀ c∈W.z0,(26/27:ℝ)≤ W.z3 v c:=by
  intro c hc
  by_cases hd:W.z3 v c < 1
  ·have hb:=(h.deficit_le c hc hd).trans (min_le_right _ _)
   have hh:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
   linarith
  ·linarith [le_of_not_gt hd]
 have hsame:∀ c∈Q.z0,Q.z3 v c < 1→ Q.solids c= G.solids c:=by
  intro c hc hd
  have hrnil:(G.solids X \ T).filter (fun e => route e= c)=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro e hee
   have hmem:=(Finset.mem_filter.mp hee).1
   have hp:=hrem e hmem
   have hv:v e≤∑ e∈(G.solids X \ T).filter (fun e => route e= c),v e:=
    Finset.single_le_sum (fun f hf => hG.1.value_nonneg f
     ((G.z8 X f).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1).1) hee
   have hb:=hbase c (hcW c hc)
   have hg:=he.gain c (hne c hc)
   have hh:=hγ c hc
   change (2/9:ℝ)≤ v e at hp
   rw [G.z450 v X T route γ c hT hc] at hd
   linarith
  rw [hsol c hc,hrnil,Finset.union_empty]
 have hsameP:∀ c∈Q.z0,Q.z3 v c < 1→ Q.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [hsame c hc hd]
  exact he.pebbleCounts c
 have hdef:∀ c∈Q.z0,z26 (Q.z3 v c)≤ z26 (W.z3 v c):=by
  intro c hc
  exact max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)
 have hlen:∀ c∈Q.z0,(Q.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  exact (G.z405 v X T route γ c hG hT hc (hγ c hc)).trans
   (he.z245 c (hcW c hc) (hne c hc))
 have hiceG:∀ c,G.ice v c= W.ice v c:=by
  intro c
  ext e
  simp only [ice,solids,Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)) ▸ hloc⟩,hi⟩
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live.symm ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)).symm ▸ hloc⟩,hi⟩
 have hiceQ:∀ c∈Q.z0,Q.ice v c= W.ice v c:=by
  intro c hc
  rw [←hiceG c]
  ext e
  simp only [ice,Finset.mem_filter,hsol c hc,Finset.mem_union]
  constructor
  ·rintro ⟨hs | hr,hi⟩
   ·exact ⟨hs,hi⟩
   ·exact False.elim (not_lt_of_ge (hrem e hr.1) hi.2)
  ·rintro ⟨hs,hi⟩; exact ⟨Or.inl hs,hi⟩
 refine ⟨h.gamma_ge,hP,fun c hc => (h.min_two c (hcW c hc)).trans (hpLe c hc),hqp,hqi,hqt,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc; rw [hiceQ c hc]; exact h.ice_unique c (hcW c hc)
 ·exact htwoEarly
 ·exact hthreeEarly
 ·intro c hc hp
  apply (h.two_clean c (hcW c hc) _).trans (hgain c hc)
  have hh:=h.min_two c (hcW c hc); have hh':=hpLe c hc; omega
 ·intro c hc hp
  by_contra hd
  have hd':=lt_of_not_ge hd
  have hpc:=hsameP c hc hd'
  have hh:=h.z104 c (hcW c hc) (by omega)
  exact not_lt_of_ge (hh.trans (hgain c hc)) hd'
 ·intro c hc hd
  rw [hsameP c hc hd]
  exact h.deficient_three c (hcW c hc) ((hgain c hc).trans_lt hd)
 ·intro c hc hd
  have hl:=hlen c hc
  rw [h.deficient_entry c (hcW c hc) ((hgain c hc).trans_lt hd)] at hl
  have hn:=List.length_pos_iff.mpr (Q.z296 v hQ hc hd)
  omega
 ·intro c hc hd
  exact (hdef c hc).trans (h.deficit_le c (hcW c hc) ((hgain c hc).trans_lt hd))
 ·intro c hc hd
  obtain ⟨p⟩:=he.protection c (hne c hc) _ (h.protection c (hcW c hc) ((hgain c hc).trans_lt hd))
  unfold z20
  rw [hsame c hc hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 ·change z10 (G.live \ T).toList v 0 < _
  rw [he.live,z89]
  exact (z91 W.live.toList v _
   (fun e hee => hW.1.value_nonneg e (Finset.mem_toList.mp hee)) 0).trans_lt h.largest_lt
 ·exact hfrontier
theorem z1347 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (e:Id)
  (hab:∀ p∈ps,e≠p.1∧e≠p.2) :
  (W.gather v X ps).location e= W.location e:=by
 induction ps with
 | nil => rfl
 | cons p ps ih =>
  have ht:=ih (fun p hp => hab p (List.mem_cons_of_mem _ hp))
  have hn:=hab p List.mem_cons_self
  change ((W.gather v X ps).z72 v X p.1 p.2).location e=_
  unfold z72
  split
  ·exact ht
  ·split
   ·exact ht
   ·rw [z655,z235 _ _ _ _ _ _
     (by simpa only [Finset.mem_singleton] using! hn.1)
     (by simpa only [Finset.mem_singleton] using! hn.2)]
    exact ht
theorem z1577 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (k:ℕ) (hk:2≤ k)
  (hlen:2*k+1≤(z4 v W.live.toList).length)
  (q:Fin 3→ Fin (2*k+1)) (hm:StrictMono q) (hlate:k≤(q 0).val)
  (e:Id) (hearly:(z4 v W.live.toList).idxOf e < k) :
  (W.gather v X (z75 (z4 v W.live.toList) 2 k (by omega) hlen q)).location e= W.location e:=by
 apply W.z1347
 intro p hp
 obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
 have hfirst:(q 0).val≤(q s).val:=hm.monotone (Fin.zero_le s)
 have hnd:=z38 v W.live.nodup_toList
 constructor
 ·intro heq
  have hr:=congrArg (z4 v W.live.toList).idxOf heq
  simp only [hnd.idxOf_getElem] at hr
  omega
 ·intro heq
  have hr:=congrArg (z4 v W.live.toList).idxOf heq
  simp only [hnd.idxOf_getElem] at hr
  omega
theorem z1645 (W G Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.StageTwoCriticalCore v k frozen)
  (Z:C) (z:Id) (hz:z∈W.pebbles v Z)
  (hzr:(z4 v W.live.toList).idxOf z= k-1)
  (hGl:G.live= W.live)
  (hGp:∀ c,G.z2 v c= W.z2 v c)
  (hfix:∀ e,(z4 v W.live.toList).idxOf e < k→ G.location e= W.location e)
  (hQc:∀ c∈Q.z0,c∈W.z0)
  (hQl:Q.live⊆W.live)
  (hQp:∀ c∈Q.z0,G.pebbles v c⊆Q.pebbles v c)
  (hZp:W.z2 v Z+1≤ Q.z2 v Z) :
  (∀ c∈Q.z0,Q.z2 v c=2→ ∀ e∈Q.pebbles v c,
   (z4 v Q.live.toList).idxOf e < k-1)∧
  (∀ c∈Q.z0,Q.z2 v c=3→ ∃ e∈Q.pebbles v c,
   (z4 v Q.live.toList).idxOf e < k-1):=by
 classical
 have hle:∀ c∈Q.z0,W.z2 v c≤ Q.z2 v c:=by
  intro c hc
  rw [←hGp c]
  exact Finset.card_le_card (hQp c hc)
 have hkeep:∀ c∈Q.z0,∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k→ e∈Q.pebbles v c:=by
  intro c hc e he hr
  apply hQp c hc
  obtain ⟨hes,hep⟩:=Finset.mem_filter.mp he
  obtain ⟨hel,hloc⟩:=(W.z8 c e).mp hes
  exact (G.z16 v c e).mpr ⟨(G.z8 c e).mpr ⟨hGl.symm ▸ hel,(hfix e hr).symm ▸ hloc⟩,hep⟩
 have hneZ:∀ c,c≠Z→ ∀ e∈W.pebbles v c,e≠z:=by
  intro c hc e he hez
  subst e
  exact Finset.disjoint_left.mp (W.z35 hc)
   (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hz).1
 have hnewrank:∀ c∈Q.z0,∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k→ e≠z→
   (z4 v Q.live.toList).idxOf e < k-1:=by
  intro c hc e he hr hnez
  have heQ:=hkeep c hc e he hr
  have heL:=((Q.z8 c e).mp (Finset.mem_filter.mp heQ).1).1
  have heW:=((W.z8 c e).mp (Finset.mem_filter.mp he).1).1
  have hzW:=((W.z8 Z z).mp (Finset.mem_filter.mp hz).1).1
  have hir:(z4 v W.live.toList).idxOf e≠(z4 v W.live.toList).idxOf z:=by
   intro heq
   exact hnez ((List.idxOf_inj (by simp [heW])).mp heq)
  have hmono:=z401 W.live Q.live v v hQl
   (fun _ _ => le_rfl) e heL rfl
  rw [hzr] at hir
  omega
 constructor
 ·intro c hc hp e he
  have hpOld:W.z2 v c=2:=by
   have hh:=h.min_two c (hQc c hc); have hh':=hle c hc; omega
  have hcZ:c≠Z:=by
   intro heq; subst c; omega
  have hsub:W.pebbles v c⊆Q.pebbles v c:=by
   intro e he; exact hkeep c hc e he (h.two_early c (hQc c hc) hpOld e he)
  have heq:W.pebbles v c= Q.pebbles v c:=by
   apply Finset.eq_of_subset_of_card_le hsub
   change Q.z2 v c≤ W.z2 v c
   omega
  have heOld:e∈W.pebbles v c:=heq.symm ▸ he
  exact hnewrank c hc e heOld (h.two_early c (hQc c hc) hpOld e heOld) (hneZ c hcZ e heOld)
 ·intro c hc hp
  by_cases hcZ:c= Z
  ·subst c
   have hpOld:W.z2 v Z=2:=by
    have hh:=h.min_two Z (hQc Z hc); omega
   have hcard:0 < ((W.pebbles v Z).erase z).card:=by
    rw [Finset.card_erase_of_mem hz]
    change 0 < W.z2 v Z-1
    omega
   obtain ⟨e,he⟩:=Finset.card_pos.mp hcard
   obtain ⟨hnez,heOld⟩:=Finset.mem_erase.mp he
   have hr:=h.two_early Z (hQc Z hc) hpOld e heOld
   exact ⟨e,hkeep Z hc e heOld hr,hnewrank Z hc e heOld hr hnez⟩
  ·have hpOld:W.z2 v c=2∨W.z2 v c=3:=by
    have hh:=h.min_two c (hQc c hc); have hh':=hle c hc; omega
   obtain ⟨e,heOld,hr⟩:∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k:=by
    rcases hpOld with hp2 | hp3
    ·obtain ⟨e,heOld⟩:=Finset.card_pos.mp (show 0 < (W.pebbles v c).card by
      change 0 < W.z2 v c; omega)
     exact ⟨e,heOld,h.two_early c (hQc c hc) hp2 e heOld⟩
    ·exact h.three_early c (hQc c hc) hp3
   exact ⟨e,hkeep c hc e heOld hr,hnewrank c hc e heOld hr (hneZ c hcZ e heOld)⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z131.z1248 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (sel:W.z131 v A.card) (hlate:A.card≤(sel.q 0).val)
  (hhigh:5/18 < z10 W.live.toList v (A.card-1))
  (hIce:W.ice v sel.carrier=∅) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧
   (Q.z39 v nextA.card frozen∨Q.z32 v nextA.card frozen)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 have hpfx:z31.r2.level*A.card+1≤(W.z5 v).card:=by
  have hh:=h.pebbles_ge; simp only [z31.level]; omega
 obtain ⟨hlen,hfull⟩:=W.z840 v .r2 hpfx h.z33
 let ps:=z75 (z4 v W.live.toList) 2 A.card hk hlen sel.q
 let S:=(z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset
 let G:=W.gather v sel.carrier ps
 have hcar:∀ s,(z4 v W.live.toList)[(sel.q s).val]'(lt_of_lt_of_le (sel.q s).isLt hlen)∈W.solids sel.carrier:=
  fun s => (Finset.mem_filter.mp (sel.item_mem s)).1
 obtain ⟨hG,_,htargets,_,_,_⟩:=W.z374 v sel.carrier 2 A.card hk hW sel.mem
  hlen sel.q sel.mono hcar sel.bound (fun j => (hfull j).2)
 change G.z6 v at hG
 have he:W.z113 G v sel.carrier:=W.z460 v sel.carrier 2 A.card hk hW sel.mem
  hlen sel.q sel.mono hcar sel.bound hfull
 have hS:S⊆G.solids sel.carrier:=by
  intro e hem
  have ht:e∈(ps.map Prod.snd).toFinset:=by
   change e∈((z75 (z4 v W.live.toList) z31.r2.level A.card hk hlen sel.q).map Prod.snd).toFinset
   exact (show S⊆(ps.map Prod.snd).toFinset from (z375 (z4 v W.live.toList) A.card hk .r2 hlen sel.q).symm.subset) hem
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hSp:∀ e∈S,IsPebble v e:=by
  intro e hee
  obtain ⟨r,hr,hget⟩:=(z249 _ _ e).mp (List.mem_toFinset.mp hee)
  rw [z346 hk .r2] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  have hs':s < z31.r2.level+1:=List.mem_range.mp hs
  have hrlt:=z238 hk z31.r2.level ⟨s,hs'⟩
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hrlt hlen)] at hget
  exact (Option.some.inj hget) ▸ (hfull ⟨z31.r2.level*(A.card-1)+s,hrlt⟩).1
 have hSc:S.card=3:=by
  have hf:S.filter (IsPebble v)= S:=Finset.filter_eq_self.mpr hSp
  have hh:=W.z419 v hk .r2 (by simpa using! hlen)
  change (S.filter (IsPebble v)).card=_ at hh
  rw [hf] at hh
  simp only [z31.level] at hh
  rw [hh,min_eq_left]
  have hpp:=h.pebbles_ge
  omega
 have hpG:G.z56 v:=W.z88 G (IsPebble v) (by rw [he.live]) he.registry h.z33
 have hiG:G.IceSolid v:=W.z88 G (IsIce v) (by rw [he.live]) he.registry h.ice_solid
 have hwG:G.z48 v:=by
  intro e hel hlow
  have hp:¬ IsPebble v e:=by unfold IsPebble; linarith
  rw [he.nonpebbleLocations e hp]
  exact h.true_water e (he.live ▸ hel) hlow
 have hice:∀ c,G.ice v c= W.ice v c:=by
  intro c
  ext e
  simp only [ice,solids,Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)) ▸ hloc⟩,hi⟩
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live.symm ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)).symm ▸ hloc⟩,hi⟩
 have hiX:G.ice v sel.carrier=∅:=(hice sel.carrier).trans hIce
 obtain ⟨Z,hZ,hz,hXZ⟩:=sel.z614 hk hW.1 h.z33 hlate
 have hGX:sel.carrier∈G.z0:=he.z0.symm ▸ sel.mem
 have hGZ:Z∈G.z0.erase sel.carrier:=Finset.mem_erase.mpr ⟨hXZ.symm,he.z0.symm ▸ hZ⟩
 let γ:=z21 (G.fluid sel.carrier) Z
 have hγ:∀ c,0≤γ c:=fun c => z202 _ _ c (hG.1.z43 sel.carrier hGX)
 have hsum:(∑ c∈G.z0.erase sel.carrier,γ c)= G.fluid sel.carrier:=z524 _ _ Z hGZ
 let Q:=G.z11 v sel.carrier S (fun _ => Z) γ
 obtain ⟨hQ,hL,hC,hReg,hCard,hP,_,_,_,_,_,hout⟩:=
  G.z632 v sel.carrier S (fun _ => Z) γ hG hGX hS hSp hpG hiG hwG
   (fun _ _ => hGZ) (fun c _ => hγ c) hsum
 simp only [hiX,Finset.union_empty] at hQ hL hC hReg hCard hP hout
 change Q.z6 v at hQ
 have hQP:(Q.z5 v).card+3=(W.z5 v).card:=by
  rw [hSc] at hP
  exact hP.trans (by simp only [z5,he.live])
 have hPsub:∀ c∈Q.z0,G.pebbles v c⊆Q.pebbles v c:=by
  intro c hcc e hem
  exact Finset.mem_filter.mpr ⟨G.z504 v sel.carrier S (fun _ => Z) γ hS hcc (Finset.mem_filter.mp hem).1,
   (Finset.mem_filter.mp hem).2⟩
 have hpX:4≤ G.z2 v sel.carrier:=by rw [he.pebbleCounts]; exact sel.z723 h hlate
 have hspare:(G.pebbles v sel.carrier \ S).Nonempty:=by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hh
  have hs:=Finset.sdiff_eq_empty_iff_subset.mp hh
  have ht:=Finset.card_le_card hs
  change G.z2 v sel.carrier≤ S.card at ht
  omega
 obtain ⟨qstar,hqstar⟩:=hspare
 have hqQ:qstar∈Q.pebbles v Z:=by
  obtain ⟨hq,hnS⟩:=Finset.mem_sdiff.mp hqstar
  refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp hq).2⟩
  rw [G.z226,G.z186 sel.carrier S (fun _ => Z) γ hGZ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hq).1,hnS⟩,rfl⟩)
 have hqnot:qstar∉G.pebbles v Z:=by
  intro hq
  exact Finset.disjoint_left.mp (G.z35 hXZ)
   (Finset.mem_filter.mp (Finset.mem_sdiff.mp hqstar).1).1 (Finset.mem_filter.mp hq).1
 have hZcount:W.z2 v Z+1≤ Q.z2 v Z:=by
  have hlt:=Finset.card_lt_card (show G.pebbles v Z ⊂ Q.pebbles v Z from
   ⟨hPsub Z hGZ,fun hr => hqnot (hr hqQ)⟩)
  change G.z2 v Z < Q.z2 v Z at hlt
  rw [he.pebbleCounts] at hlt
  omega
 have hsub:Q.live⊆W.live:=by change G.live \ S⊆_; rw [he.live]; exact Finset.sdiff_subset
 obtain ⟨hTwo,hThree⟩:=W.z1645 G Q v h Z (sel.boundary hk) hz (sel.z417 hk)
  he.live he.pebbleCounts (fun e hr => W.z1577 v sel.carrier A.card hk2 hlen sel.q sel.mono hlate e hr)
  (fun c hcc => he.z0 ▸ Finset.mem_of_mem_erase hcc) hsub hPsub hZcount
 have hFront:=h.frontier.z1035 W Q v v (by linarith [h.gamma_ge]) hsub (fun _ _ => le_rfl)
  (z197 _ _ _) hhigh
 have hQC:=W.z1643 G v h hW sel.carrier S (fun _ => Z) γ he hG hS
  (fun c _ => hγ c) hQ (by
   change 3*(A.card-1)≤(Q.z5 v).card
   have hh:=h.pebbles_ge
   omega) hiX hTwo hThree hFront
 have hGV:=W.z495 v sel.carrier ps w i U hv
 have cert:z83 (z17 U) (z4 v G.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [G,z338,hranks,S] using! z418 U (z4 v W.live.toList)
   A.card hk .r2 (z38 v W.live.nodup_toList) hlen
 have hQV:Q.z7 v w i nextU:=G.z117 v sel.carrier S (fun _ => Z) γ step i ho hn hGV cert
 let R:=(W.z81 v sel.carrier ps).z11 v sel.carrier S (fun _ => Z) γ
 obtain ⟨hcc,hcl,hco,hcf,hcd⟩:=W.z553 v sel.carrier ps S (fun _ => Z) γ
 change Q.z0= R.z0 at hcc
 change Q.live= R.live at hcl
 change Q.location= R.location at hco
 change Q.fluid= R.fluid at hcf
 change ∀ c∈Q.z0,Q.deficits c= R.deficits c at hcd
 have hR:R.z6 v:=(W.z554 v sel.carrier ps S (fun _ => Z) γ).mp hQ
 have hRC:R.StageTwoCriticalCore v (A.card-1) frozen:=hQC.z619
  hcc.symm hcl.symm hco.symm hcf.symm (fun c hc => (hcd c (hcc.symm ▸ hc)).symm)
 have hRV:R.z7 v w i nextU:=by simpa only [z7,hcl] using! hQV
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hMode:R.z39 v nextA.card frozen∨R.z32 v nextA.card frozen:=by
  rw [hnk] at hRC
  by_cases hh:(R.liveIce v).Nonempty
  ·exact Or.inl ⟨hRC,hh⟩
  ·obtain ⟨he,_,hD,_⟩:=hRC.lastIce R v hR (by omega) hh
   exact Or.inr (he ▸ hD)
 refine ⟨R,hR,hRV,hMode,?_,hcl ▸ hsub,?_⟩
 ·rw [←hcc]
  change (G.z0.erase sel.carrier).card=_
  rw [Finset.card_erase_of_mem hGX,he.z0,hc,hnk]
 ·simpa only [z5,hcl] using! hQP
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z131.z1718 (W G:z1 Id C) (v u:Id→ ℝ)
  {k:ℕ} (hk:0 < k) (sel:W.z131 v k)
  (hLive:G.live= W.live) (hCt:G.z0= W.z0)
  (hPeb:∀ c,G.pebbles u c= W.pebbles v c)
  (hP:2*k < (W.z5 v).card)
  (hFixed:∀ e,IsPebble v e→ u e= v e)
  (hRank:∀ e∈W.live,IsPebble v e→
   (z4 u G.live.toList).idxOf e=(z4 v W.live.toList).idxOf e) :
  ∃ sel':G.z131 u k,
   sel'.carrier= sel.carrier∧sel'.q= sel.q∧(∀ s,sel'.item s= sel.item s)∧
   sel'.boundary hk= sel.boundary hk:=by
 classical
 have hlen:2*k+1≤(z4 u G.live.toList).length:=by
  simpa only [z85,Finset.length_toList,hLive] using! sel.hlen
 have hlookup:∀ j:Fin (2*k+1),
   (z4 u G.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)=
    (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt sel.hlen):=by
  intro j
  let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt sel.hlen)
  have he:e∈W.live:=by simpa only [z47,Finset.mem_toList] using! List.getElem_mem (lt_of_lt_of_le j.isLt sel.hlen)
  have hr:(z4 v W.live.toList).idxOf e= j.val:=(z38 v W.live.nodup_toList).idxOf_getElem _ _
  have hp:IsPebble v e:=(W.z64 v e he).mpr (by rw [hr]; omega)
  have hr':(z4 u G.live.toList).idxOf e= j.val:=(hRank e he hp).trans hr
  have he':e∈z4 u G.live.toList:=by simp only [z47,Finset.mem_toList,hLive]; exact he
  have hh:=List.getElem?_idxOf he'
  rw [hr',List.getElem?_eq_getElem (lt_of_lt_of_le j.isLt hlen)] at hh
  exact Option.some.inj hh
 have hmem:∀ j:Fin (2*k+1),
   (z4 u G.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈G.solids sel.carrier↔
   (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt sel.hlen)∈W.solids sel.carrier:=by
  intro j
  rw [hlookup j]
  let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt sel.hlen)
  have he:e∈W.live:=by simpa only [z47,Finset.mem_toList] using! List.getElem_mem (lt_of_lt_of_le j.isLt sel.hlen)
  have hr:(z4 v W.live.toList).idxOf e= j.val:=(z38 v W.live.nodup_toList).idxOf_getElem _ _
  have hp:IsPebble v e:=(W.z64 v e he).mpr (by rw [hr]; omega)
  have hu:IsPebble u e:=by change (2/9:ℝ)≤ u e; rw [hFixed e hp]; exact hp
  change (e∈G.solids sel.carrier)↔ (e∈W.solids sel.carrier)
  have hh:=congrArg (fun s => e∈s) (hPeb sel.carrier)
  simpa only [pebbles,Finset.mem_filter,hp,hu,and_true] using! hh.to_iff
 let s:G.z131 u k:=⟨sel.carrier,hCt.symm ▸ sel.mem,hlen,sel.q,sel.mono,
  (by intro j; rw [hlookup,hPeb]; exact sel.own j),sel.bound,by
   intro j
   have hf:(Finset.univ.filter (fun t:Fin (2*k+1) =>
    (z4 u G.live.toList)[t.val]'(lt_of_lt_of_le t.isLt hlen)∈G.solids sel.carrier))=
    Finset.univ.filter (fun t:Fin (2*k+1) =>
    (z4 v W.live.toList)[t.val]'(lt_of_lt_of_le t.isLt sel.hlen)∈W.solids sel.carrier):=by
     ext t; simp only [Finset.mem_filter,Finset.mem_univ,true_and,hmem]
   rw [hf]; exact sel.first j⟩
 refine ⟨s,rfl,rfl,?_,?_⟩
 ·intro j; exact hlookup (sel.q j)
 ·exact hlookup ⟨k-1,by omega⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z131.z1249 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (sel:W.z131 v A.card) (hlate:A.card≤(sel.q 0).val)
  (hhigh:5/18 < z10 W.live.toList v (A.card-1)) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card frozen∨Q.z32 u nextA.card frozen)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧(∀ e,u e≤ v e):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 have hP:2*A.card < (W.z5 v).card:=by have hh:=h.pebbles_ge; omega
 obtain ⟨G,u,hG,hCore,hGv,hLive,hCt,hPeb,hGP,hIce,hdec,hfixed,hRank,_⟩:=
  W.z1093 v hW h sel.carrier sel.mem (sel.z723 h hlate) w i U hv
 obtain ⟨sel',hCarrier,hq,hItem,hBoundary⟩:=sel.z1718 W G v u hk hLive hCt hPeb hP hfixed hRank
 have hlate':A.card≤(sel'.q 0).val:=by rw [hq]; exact hlate
 obtain ⟨Z,_,hd,_⟩:=sel.z614 hk hW.1 h.z33 hlate
 have hh:z10 G.live.toList u (A.card-1)= z10 W.live.toList v (A.card-1):=by
  rw [←sel'.z615 hk,hBoundary,hfixed _ (Finset.mem_filter.mp hd).2,sel.z615]
 have hhigh':5/18 < z10 G.live.toList u (A.card-1):=hh ▸ hhigh
 obtain ⟨Q,hQ,hQV,hMode,hcard,hsub,hQP⟩:=sel'.z1248 G u step hranks i hi hne ho hn hG hCore
  ((congrArg Finset.card hCt).trans hc) hGv hlate' hhigh' (hCarrier ▸ hIce)
 exact ⟨Q,u,hQ,hQV,hMode,hcard,hLive ▸ hsub,hQP.trans (congrArg Finset.card hGP),hdec⟩
theorem z39.z1639 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 A.card .r2)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z39 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧(∀ e,u e≤ v e):=by
 classical
 have hk:=step.z67 hi hne
 have hCore:=h.toStageTwoCriticalCore
 have hp:2*A.card < (W.z5 v).card:=by have hh:=h.pebbles_ge; omega
 obtain ⟨sel⟩:=W.z822 v (by omega) hc hW.1 h.z33 hp
 have hout:∃ (Q:z1 Id C) (u:Id→ ℝ),
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card frozen∨Q.z32 u nextA.card frozen)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧(∀ e,u e≤ v e):=by
  by_cases hearly:(sel.q 0).val < A.card
  ·obtain ⟨Y,hY,hQ,hQv,hMode,hLive,_,_,hCard,hP,_,_⟩:=
    sel.z1244 W v step hranks i hi hne ho hn hW hCore hc hv hearly
   refine ⟨_,v,hQ,hQv,hMode,hCard,?_,hP,fun _ => le_rfl⟩
   rw [hLive]; exact Finset.sdiff_subset
  ·have hlate:A.card≤(sel.q 0).val:=by omega
   by_cases hlow:z10 W.live.toList v (A.card-1)≤(5/18:ℝ)
   ·exact sel.z1261 W v step hranks i hi hne ho hn hW hCore hc hv hlate hlow
   ·exact sel.z1249 W v step hranks i hi hne ho hn hW hCore hc hv hlate (lt_of_not_ge hlow)
 obtain ⟨Q,u,hQ,hQv,hMode,hCard,hLive,hP,hdec⟩:=hout
 rcases hMode with hI | hD
 ·exact ⟨Q,u,.critical frozen,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec⟩
 ·exact ⟨Q,u,.cleanOrigin frozen,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z788 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) {e:Id} (he:e∈W.live) :
  e∈W.z250 v k↔ (z4 v W.live.toList).idxOf e < k:=by
 exact List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (by simpa using! he))
omit [DecidableEq C] in
theorem z1192 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hk:k≤ W.live.card):(W.z250 v k).card= k:=by
 rw [z250,List.toFinset_card_of_nodup
  ((z38 v W.live.nodup_toList).take),List.length_take,
  z85,Finset.length_toList,Nat.min_eq_left hk]
omit [DecidableEq C] in
theorem z1542 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hk:k≤(W.z5 v).card) :
  W.z250 v k⊆W.z5 v:=by
 intro e he
 have hl:=W.z671 v k he
 refine (W.z105 v e).mpr ⟨hl,?_⟩
 exact (W.z64 v e hl).mpr
  (((W.z788 v k hl).mp he).trans_le hk)
noncomputable def z188 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (c:C):Finset Id:=W.pebbles v c ∩ W.z250 v k
theorem z453 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (c:C) (e:Id) :
  e∈W.z188 v k c↔ e∈W.pebbles v c∧
   (z4 v W.live.toList).idxOf e < k:=by
 rw [z188,Finset.mem_inter]
 constructor
 ·rintro ⟨he,hp⟩
  exact ⟨he,(W.z788 v k
   ((W.z8 c e).mp ((W.z16 v c e).mp he).1).1).mp hp⟩
 ·rintro ⟨he,hp⟩
  exact ⟨he,(W.z788 v k
   ((W.z8 c e).mp ((W.z16 v c e).mp he).1).1).mpr hp⟩
theorem z844 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hsolid:W.z56 v)
  (hk:k≤(W.z5 v).card) :
  (∑ c∈W.z0,(W.z188 v k c).card)= k:=by
 classical
 have hset:W.z0.biUnion (W.z188 v k)= W.z250 v k:=by
  ext e
  simp only [Finset.mem_biUnion,z188,Finset.mem_inter]
  constructor
  ·rintro ⟨c,_,_,he⟩; exact he
  ·intro he
   obtain ⟨hl,hp⟩:=(W.z105 v e).mp (W.z1542 v k hk he)
   obtain ⟨c,hc⟩:=hsolid e hl hp
   exact ⟨c,hW.location_mem e hl c hc,(W.z16 v c e).mpr
    ⟨(W.z8 c e).mpr ⟨hl,hc⟩,hp⟩,he⟩
 rw [← Finset.card_biUnion,hset,W.z1192 v k]
 ·exact hk.trans (Finset.card_le_card (Finset.filter_subset _ _))
 ·intro c hc d hd hcd
  exact (W.z35 hcd).mono
   ((Finset.inter_subset_left).trans (Finset.filter_subset _ _))
   ((Finset.inter_subset_left).trans (Finset.filter_subset _ _))
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z15.z725 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+(rule.level+1)=(W.z5 v).card∧(∀ e,u e≤ v e):=by
 classical
 cases rule with
 | r0 =>
  obtain he | ⟨Q,mode,hm,hQ,hQv,hType,hCard,hReg,hLive,hP⟩:=
   h.z1270 W v step hranks i hi ho hn hW hc hv
  ·exact Or.inl he
  ·exact Or.inr ⟨Q,v,mode,hm,hQ,hQv,hType,hCard,hLive,hP,fun _ => le_rfl⟩
 | r1 =>
  obtain he | ⟨Q,mode,hm,hQ,hQv,hType,hCard,hReg,hLive,hP⟩:=
   h.z1271 W v step hranks i hi ho hn hW hc hv
  ·exact Or.inl he
  ·exact Or.inr ⟨Q,v,mode,hm,hQ,hQv,hType,hCard,hLive,hP,fun _ => le_rfl⟩
 | r2 =>
  by_cases he:step.chosen= i
  ·exact Or.inl he
  have hI:W.z39 v A.card frozen:=h
  obtain ⟨Q,u,mode,hm,hQ,hQv,hType,hCard,hLive,hP,hdec⟩:=
   hI.z1639 W v step hranks i hi he ho hn hW hc hv
  exact Or.inr ⟨Q,u,mode,hm,hQ,hQv,hType,hCard,hLive,hP,hdec⟩
 | r3 => exact (hrule rfl).elim
theorem z108.z1636 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (rule:z31) (hrule:rule=.r1∨rule=.r2)
  (hk:2≤ k) (hc:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hv:W.z7 v w i U) (h:W.z108 v k) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
   StrictMono q∧
   (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
    (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s))∧
   ∃ (route:Id→ C) (γ:C→ ℝ),
    let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
    let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
    let G:=W.z81 v X ps
    let Q:=G.z11 v X (S ∪ G.ice v X) route γ
    (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
    (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
    Q.z6 v∧Q.z7 v w i nextU∧Q.Clean v∧
    Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
    Q.z0.card+1= k∧Q.registry= W.registry∧
    Q.live= W.live \ (S ∪ W.ice v X)∧
    (Q.z5 v).card+rule.level+1=(W.z5 v).card∧
    2*(k-1)≤(Q.z5 v).card∧
    z10 Q.live.toList v 0 < (5/9:ℝ)∧
    Q.liveIce v= W.liveIce v \ W.ice v X∧
    (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c∧
     Q.deficits c= z34 (G.deficits c) (Q.z3 v c)∧Q.deficits c=[]):=by
 classical
 have hk0:0 < k:=by omega
 have hhigh:2*k < (W.z5 v).card:=h.pebbles_gt
 have hpfx:=W.z426 v hhigh rule (by rcases hrule with rfl | rfl <;> decide)
 obtain ⟨hlen,hfull,X,hX,q,hm,hcar,hbound,hfirst⟩:=
  W.z695 v rule hpfx h.z33 hk0 hc hW.1
 let ps:=z75 (z4 v W.live.toList) rule.level k hk0 hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let G:=W.gather v X ps
 let GS:=W.z81 v X ps
 obtain ⟨hG,hGreg,htargets,_,_,_⟩:=W.z374 v X rule.level k hk0 hW hX
  hlen q hm hcar hbound (fun j => (hfull j).2)
 change G.z6 v at hG
 have he:=W.z460 v X rule.level k hk0 hW hX hlen q hm hcar hbound hfull
 change W.z113 G v X at he
 have hS:S⊆G.solids X:=by
  intro e hee
  have ht:e∈(ps.map Prod.snd).toFinset:=by simpa only [ps,z375] using! hee
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hSp:∀ e∈S,IsPebble v e:=by
  intro e hee
  obtain ⟨r,hr,hget⟩:=(z249 _ _ e).mp (List.mem_toFinset.mp hee)
  rw [z346 hk0 rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  have hs':s < rule.level+1:=List.mem_range.mp hs
  have hrlt:=z238 hk0 rule.level ⟨s,hs'⟩
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hrlt hlen)] at hget
  exact (Option.some.inj hget) ▸ (hfull ⟨rule.level*(k-1)+s,hrlt⟩).1
 have hSc:S.card= rule.level+1:=by
  have hf:S.filter (IsPebble v)= S:=Finset.filter_eq_self.mpr hSp
  have hpc:=W.z419 v hk0 rule (by simpa using! hlen)
  change (S.filter (IsPebble v)).card=_ at hpc
  rw [hf] at hpc
  rw [hpc,min_eq_left]
  have ht:rule.level*(k-1)+rule.level= rule.level*k:=by
   calc
    rule.level*(k-1)+rule.level= rule.level*((k-1)+1):=by ring
    _= rule.level*k:=by congr 1; omega
  omega
 have hpG:G.z56 v:=W.z88 G (IsPebble v)
  (by rw [he.live]) he.registry h.z33
 have hiG:G.IceSolid v:=W.z88 G (IsIce v)
  (by rw [he.live]) he.registry h.ice_solid
 have hwG:G.z48 v:=by
  intro e hel hlow
  have hp:¬ IsPebble v e:=by unfold IsPebble; linarith
  rw [he.nonpebbleLocations e hp]
  exact h.true_water e (he.live ▸ hel) hlow
 have hice:∀ c,G.ice v c= W.ice v c:=by
  intro c
  ext e
  simp only [ice,solids,Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)) ▸ hloc⟩,hi⟩
  ·rintro ⟨⟨hel,hloc⟩,hi⟩
   exact ⟨⟨he.live.symm ▸ hel,(he.nonpebbleLocations e (not_le.mpr hi.2)).symm ▸ hloc⟩,hi⟩
 have hGliveIce:G.liveIce v= W.liveIce v:=by simp only [liveIce,he.live]
 have hGX:X∈G.z0:=he.z0.symm ▸ hX
 obtain ⟨Y,hY,hr,hγ,hsum⟩:=G.z730 v X hG.1 hGX (by rw [he.z0,hc]; exact hk)
 let route:Id→ C:=fun _ => Y
 let γ:C→ ℝ:=z21 (G.fluid X) Y
 let T:=S ∪ G.ice v X
 let V:=G.z11 v X T route γ
 obtain ⟨hV,hVl,hVc,hVreg,hVcard,hVP,hVp,hVi,hVt,hVIce,hVgone,hVeff⟩:=
  G.z632 v X S route γ hG hGX hS hSp hpG hiG hwG
   (fun e _ => hr e) (fun c _ => hγ c) hsum
 change V.z6 v at hV
 change (V.z5 v).card+S.card=(G.z5 v).card at hVP
 have hPg:(G.z5 v).card=(W.z5 v).card:=by simp only [z5,he.live]
 have hVP':(V.z5 v).card+rule.level+1=(W.z5 v).card:=by rw [hSc,hPg] at hVP; omega
 have hGv:=W.z495 v X ps w i U hv
 have cert:z83 (z17 U) (z4 v G.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [G,z338,hranks,S] using! z418 U
   (z4 v W.live.toList) k hk0 rule (z38 v W.live.nodup_toList) hlen
 have hVv:=G.z731 v X S route γ step i ho hn hGv cert
 have hag:=W.z312 v X ps
 change G.z129 GS X at hag
 have hGSice:GS.ice v X= G.ice v X:=by unfold ice; rw [hag.solids X]
 let Q:=GS.z11 v X T route γ
 obtain ⟨hcc,hcl,hco,hcf,hcd⟩:=W.z553 v X ps T route γ
 change V.z0= Q.z0 at hcc
 change V.live= Q.live at hcl
 change V.location= Q.location at hco
 change V.fluid= Q.fluid at hcf
 change ∀ c∈V.z0,V.deficits c= Q.deficits c at hcd
 have hQ:Q.z6 v:=(W.z554 v X ps T route γ).mp hV
 have hQv:Q.z7 v w i nextU:=by
  change V.z7 v w i nextU at hVv
  simpa only [z7,hcl] using! hVv
 have hQreg:Q.registry= W.registry:=by
  rw [show Q.registry= V.registry by simp only [registry,←hcl,←hco]]
  exact hVreg.trans he.registry
 have hQice:Q.liveIce v= W.liveIce v \ W.ice v X:=by
  rw [show Q.liveIce v= V.liveIce v by simp only [liveIce,←hcl],hVIce,hGliveIce,hice X]
 have hQg:∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c:=by
  intro c hcQ
  have hcV:=hcc.symm ▸ hcQ
  have hh:=(he.gain c (Finset.mem_erase.mp hcV).1).trans (hVeff c hcV).2.2.2.2.2.2.1
  have hvv:V.z3 v c= Q.z3 v c:=by simp only [z3,solids,hcl,hco,hcf]
  exact hvv ▸ hh
 have hQl:Q.live= W.live \ (S ∪ W.ice v X):=by
  change GS.live \ T=_
  rw [←hag.2.1,he.live]
  simp only [T,S,hice X]
 have hQp:Q.z56 v:=W.z88 Q (IsPebble v)
  (by rw [hQl]; exact Finset.sdiff_subset) hQreg h.z33
 have hQi:Q.IceSolid v:=W.z88 Q (IsIce v)
  (by rw [hQl]; exact Finset.sdiff_subset) hQreg h.ice_solid
 have hQt:Q.z48 v:=by
  intro e hel hlow
  have heW:e∈W.live:=(Finset.mem_sdiff.mp (hQl ▸ hel)).1
  have hr:e∈W.registry:=(W.z54 e).mpr ⟨heW,h.true_water e heW hlow⟩
  exact ((Q.z54 e).mp (hQreg.symm ▸ hr)).2
 have hQc:Q.Clean v:=by
  intro c hcQ
  have hcW:c∈W.z0:=by
   have hcV:=hcc.symm ▸ hcQ
   exact he.z0 ▸ Finset.mem_of_mem_erase hcV
  exact (h.clean c hcW).trans (hQg c hcQ)
 have hQP:(Q.z5 v).card+rule.level+1=(W.z5 v).card:=by
  simpa only [z5,hcl] using! hVP'
 have hPlow:2*(k-1)≤(Q.z5 v).card:=by
  have hh:=h.pebbles_gt
  have hr:rule.level≤2:=by rcases hrule with rfl | rfl <;> decide
  omega
 have hQmax:z10 Q.live.toList v 0 < (5/9:ℝ):=by
  rw [hQl,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈S ∪ W.ice v X))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 refine ⟨hlen,X,hX,q,hm,hfirst,route,γ,?_,hγ,?_,?_⟩
 ·intro e; exact he.z0 ▸ hr e
 ·change (∑ c∈W.z0.erase X,γ c)= GS.fluid X
  rw [←he.z0,←hag.2.2.2.1]; exact hsum
 ·change let Q':=GS.z11 v X (S ∪ GS.ice v X) route γ; _
  rw [hGSice]
  refine ⟨hQ,hQv,hQc,hQp,hQi,hQt,?_,hQreg,hQl,hQP,hPlow,hQmax,hQice,?_⟩
  ·rw [←hcc,hVcard,he.z0,hc]
  ·intro c hcQ
   refine ⟨hQg c hcQ,?_,Q.z233 v hQ.2 hQc hcQ⟩
   rw [GS.z195 v X T route γ c hcQ,
    GS.z307 v X T route γ c hcQ]
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z589 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (hp:W.z56 v) (hi:W.IceSolid v)
  (ht:W.z48 v) (hclean:W.Clean v)
  (hc:W.z0.card= k) (hP:2*k < (W.z5 v).card)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hv:W.z7 v w i U) :
  ∃ R:z1 Id C,
   R.z6 v∧R.z7 v w i U∧R.Clean v∧
   R.z0.card= k∧R.live= W.live∧R.z0= W.z0∧
   (∀ c∈R.z0,R.deficits c=[])∧
   ((R= W∧R.z108 v k)∨
    (¬ (W.liveIce v).Nonempty∧
    z170 v (W.z76 v) R ((W.z76 v).shortage v)∧
    R.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v k)):=by
 classical
 by_cases hice:(W.liveIce v).Nonempty
 ·exact ⟨W,hW,hv,hclean,hc,rfl,rfl,
   fun c hcc => W.z233 v hW.2 hclean hcc,
   Or.inl ⟨rfl,⟨hp,hi,ht,hclean,hP,hmax,hice⟩⟩⟩
 ·obtain ⟨R,htrace,hR,hRc,_,hl,hct,hreg,hnil,hmode⟩:=
   W.z1661 v k hW hp hclean hc hP.le hmax hice
  have hvalid:R.z7 v w i U:=by intro r; rw [hl]; exact hv r
  have hpend:R.z132 v k:=by
   rcases hmode with hh | hh
   ·exact hh
   ·have he:(R.z5 v).card=(W.z5 v).card:=by unfold z5; rw [hl]
    have hhP:=hh.pebbles_eq
    omega
  exact ⟨R,hR,hvalid,hRc,hct ▸ hc,hl,hct,hnil,Or.inr ⟨hice,htrace,hreg,hpend⟩⟩
theorem z1660 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (hsolid:W.z56 v) (hclean:W.Clean v)
  (hc:W.z0.card= k) (hP:(W.z5 v).card=2*k)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hv:W.z7 v w i U) :
  ∃ Q:z1 Id C,
   z170 v (W.z76 v) Q ((W.z76 v).shortage v)∧
   Q.z6 v∧Q.z7 v w i U∧Q.Clean v∧Q.WLC v∧
   Q.z142 v k∧Q.live= W.live∧Q.z0= W.z0∧
   Q.z0.card= k∧
   Q.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
   Q.z5 v= W.z5 v∧(∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 let F:=W.z76 v
 obtain ⟨hF,hr,hvals,_,_,_,_⟩:=W.z522 v hW hsolid
 have hfc:F.Clean v:=by
  intro c hcc
  rw [hvals c]
  exact hclean c hcc
 have hm:∀ e∈F.live,v e < (2/3:ℝ):=by
  intro e he
  have hh:=(W.z110 v he).trans_lt hmax
  linarith
 have hPeq:(F.z5 v).card=2*F.z0.card:=by
  change (W.z5 v).card=2*W.z0.card
  rwa [hc]
 obtain ⟨Q,htrace,hQ,hrep,hQc,hl,hct,hreg,hpebs,hbal,htwo,_⟩:=
  F.z542 v hF hr hfc hm hPeq.ge
 have hLive:Q.live= W.live:=hl
 have hCount:Q.z0= W.z0:=hct
 have hPebs:Q.z5 v= W.z5 v:=by unfold z5; rw [hLive]
 have hMax:z10 Q.live.toList v 0 < (5/9:ℝ):=by rw [hLive]; exact hmax
 have hWater:=Q.z321 v
 have hType:Q.z142 v k:=
  ⟨by rw [hPebs]; exact hP,htwo hPeq,hrep,hQc,hMax,hWater⟩
 have hWLC:Q.WLC v:=by
  intro c hcc
  have hh:=hQc c hcc
  linarith
 have hValid:Q.z7 v w i U:=by intro r; rw [hLive]; exact hv r
 exact ⟨Q,htrace,hQ,hValid,hQc,hWLC,hType,hLive,hCount,hCount ▸ hc,
  hreg.trans (W.z348 v _ (Finset.filter_subset _ _)),hPebs,
  fun c hcc => (hbal c hcc).2⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z15.z1199 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hRule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule) (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (hW:W.z6 v) (h:W.z15 v A.card .cleanIce)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending∨mode=.equalityClean)∧
   R.z6 v∧R.z7 v w i nextU∧R.z15 v nextA.card mode∧
   R.z0.card= nextA.card∧
   ((mode=.cleanIce∧R.registry= W.registry)∨
    ((mode=.pending∨mode=.equalityClean)∧
    R.registry= W.registry ∪ R.live.filter (fun e => ¬ IsPebble v e)))∧
   R.live⊆W.live∧(R.z5 v).card+rule.level+1=(W.z5 v).card∧
   (∀ c∈R.z0,R.deficits c=[])∧
   ∃ X∈W.z0,
    R.live= W.live \ ((z22 (z4 v W.live.toList)
     (z12 A.card rule)).toFinset ∪ W.ice v X):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hcases:rule=.r1∨rule=.r2:=by
  cases rule with
  | r0 => exact (step.z464 history A.card hranks).elim
  | r1 => exact Or.inl rfl
  | r2 => exact Or.inr rfl
  | r3 => exact (hRule rfl).elim
 have hk:=step.z67 hi he
 have hk0:0 < A.card:=by omega
 obtain ⟨hlen,X,hX,q,hm,hfirst,route,δ,hr,hδ,hs,hQ,hQv,hQc,hQp,hQi,hQt,hQcard,hQreg,hQl,hQP,hPge,hmax,hIce,hLists⟩:=
  z108.z1636 W v rule hcases hk hc step hranks i ho hn hW hv h
 let ps:=z75 (z4 v W.live.toList) rule.level A.card hk0 hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 A.card rule)).toFinset
 let G:=W.z81 v X ps
 let Q:=G.z11 v X (S ∪ G.ice v X) route δ
 change Q.z6 v at hQ
 change Q.Clean v at hQc
 change Q.z7 v w i nextU at hQv
 change Q.z0.card+1= A.card at hQcard
 change Q.live= W.live \ (S ∪ W.ice v X) at hQl
 change (Q.z5 v).card+rule.level+1=(W.z5 v).card at hQP
 change 2*(A.card-1)≤(Q.z5 v).card at hPge
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have hcard:Q.z0.card= nextA.card:=by omega
 have hsub:Q.live⊆W.live:=by rw [hQl]; exact Finset.sdiff_subset
 by_cases hp:2*nextA.card < (Q.z5 v).card
 ·obtain ⟨R,hR,hRv,hRc,hRcard,hRl,hRct,hNil,hout⟩:=
   Q.z589 v nextA.card w i nextU hQ hQp hQi hQt hQc hcard hp hmax hQv
  have hRP:(R.z5 v).card+rule.level+1=(W.z5 v).card:=by
   simpa only [z5,hRl] using! hQP
  rcases hout with ⟨rfl,hType⟩ | ⟨hGone,hTrace,hReg,hType⟩
  ·exact Or.inr ⟨Q,.cleanIce,Or.inl rfl,hQ,hQv,hType,hcard,Or.inl ⟨rfl,hQreg⟩,
    hsub,hQP,hNil,X,hX,hQl⟩
  ·refine Or.inr ⟨R,.pending,Or.inr (Or.inl rfl),hR,hRv,hType,hRcard,
    Or.inr ⟨Or.inl rfl,?_⟩,hRl ▸ hsub,hRP,hNil,X,hX,hRl.trans hQl⟩
   rw [hReg,hQreg,hRl]
 ·have heq:(Q.z5 v).card=2*nextA.card:=by rw [hnext] at hPge; omega
  obtain ⟨R,hTrace,hR,hRv,hRc,hWLC,hType,hRl,hRct,hRcard,hReg,hRP,hNil⟩:=
   Q.z1660 v nextA.card w i nextU hQ hQp hQc hcard heq hmax hQv
  refine Or.inr ⟨R,.equalityClean,Or.inr (Or.inr rfl),hR,hRv,hType,hRcard,
   Or.inr ⟨Or.inr rfl,?_⟩,hRl ▸ hsub,?_,hNil,X,hX,hRl.trans hQl⟩
  ·rw [hReg,hQreg,hRl]
  ·rw [hRP]; exact hQP
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z62.z807 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule)
  (hW:W.z6 v) (h:W.z62 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧
   (Q.z62 v nextA.card∨Q.z142 v nextA.card)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   ((Q.z5 v).card+2=(W.z5 v).card∨
    (Q.z5 v).card+3=(W.z5 v).card):=by
 classical
 have hk2:=step.z67 hi hne
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have hcase:step.ranks= z12 A.card .r1∨
   step.ranks= z12 A.card .r2:=by
  cases rule with
  | r0 => exact (step.z464 history A.card hranks).elim
  | r1 => exact Or.inl hranks
  | r2 => exact Or.inr hranks
  | r3 => exact (hrule rfl).elim
 rcases hcase with hr | hr
 ·obtain ⟨Q,hQ,hQv,hRep,hClean,hMin,hWater,hMax,hCard,hReg,hL,hP,_⟩:=
   W.z591 v hk2 hc step hr i ho hn hW hv h.representation
    h.clean h.min_two h.pebbles_gt.le
  have ht:Q.z62 v nextA.card:=by
   refine ⟨hRep,hClean,?_,hMin,(hMax 0).trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
   have hh:=h.pebbles_gt
   have hh':=step.z46
   omega
  refine ⟨Q,hQ,hQv,Or.inl ht,by omega,hReg,?_,Or.inl hP⟩
  rw [hL]; exact Finset.sdiff_subset
 ·obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP,_⟩:=h.z577 W v hk2 hc step hr i ho hn hW hv
  refine ⟨Q,hQ,hQv,hnext ▸ ht,by omega,hReg,?_,Or.inr hP⟩
  rw [hL]; exact Finset.sdiff_subset
theorem z132.z807 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule)
  (hW:W.z6 v) (h:W.z132 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧
   (Q.z132 v nextA.card∨Q.z142 v nextA.card)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   ((Q.z5 v).card+2=(W.z5 v).card∨
    (Q.z5 v).card+3=(W.z5 v).card):=by
 classical
 have hk2:=step.z67 hi hne
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have hcase:step.ranks= z12 A.card .r1∨
   step.ranks= z12 A.card .r2:=by
  cases rule with
  | r0 => exact (step.z464 history A.card hranks).elim
  | r1 => exact Or.inl hranks
  | r2 => exact Or.inr hranks
  | r3 => exact (hrule rfl).elim
 rcases hcase with hr | hr
 ·obtain ⟨Q,hQ,hQv,hRep,hClean,hMin,hWater,hMax,hCard,hReg,hL,hP,_⟩:=
   W.z591 v hk2 hc step hr i ho hn hW hv h.representation
    h.clean h.min_two h.pebbles_gt.le
  have ht:Q.z132 v nextA.card:=by
   refine ⟨hRep,hClean,?_,hMin,(hMax 0).trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
   have hh:=h.pebbles_gt
   have hh':=step.z46
   omega
  refine ⟨Q,hQ,hQv,Or.inl ht,by omega,hReg,?_,Or.inl hP⟩
  rw [hL]; exact Finset.sdiff_subset
 ·obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP,_⟩:=h.z577 W v hk2 hc step hr i ho hn hW hv
  refine ⟨Q,hQ,hQv,hnext ▸ ht,by omega,hReg,?_,Or.inr hP⟩
  rw [hL]; exact Finset.sdiff_subset
theorem z15.z889 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule)
  {mode:z40} (hm:mode=.z59∨mode=.pending)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨∃ (Q:z1 Id C) (nextMode:z40),
   (nextMode= mode∨nextMode=.equalityClean)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card nextMode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   ((Q.z5 v).card+2=(W.z5 v).card∨
    (Q.z5 v).card+3=(W.z5 v).card):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 refine Or.inr ?_
 rcases hm with rfl | rfl
 ·obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP⟩:=
   z62.z807 W v step i hi he ho hn history rule hrule hranks hW h hc hv
  rcases ht with ht | ht
  ·exact ⟨Q,.z59,Or.inl rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
  ·exact ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
 ·obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP⟩:=
   z132.z807 W v step i hi he ho hn history rule hrule hranks hW h hc hv
  rcases ht with ht | ht
  ·exact ⟨Q,.pending,Or.inl rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
  ·exact ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1300 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z28 v) (hrep:W.z25 v)
  (hcard:W.z0.card= k) (hp:k≤(W.z5 v).card)
  (hne:∀ c∈W.z0,(W.z188 v k c).Nonempty) :
  ∀ c∈W.z0,(W.z188 v k c).card=1:=by
 classical
 have hs:=W.z844 v k hW (fun e he hv => (hrep e he).mpr hv) hp
 intro c hc
 have hl:(W.z0.erase c).card≤
   ∑ d∈W.z0.erase c,(W.z188 v k d).card:=by
  calc
   _=∑ _d∈W.z0.erase c,1:=by simp
   _≤_:=Finset.sum_le_sum (fun d hd => Finset.card_pos.mpr (hne d (Finset.mem_of_mem_erase hd)))
 have ht:=Finset.sum_erase_add W.z0 (fun d => (W.z188 v k d).card) hc
 rw [hs] at ht
 have he:=Finset.card_erase_of_mem hc
 have hp:=Finset.card_pos.mpr (hne c hc)
 omega
theorem z1298 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0 < k) (hW:W.z28 v) (hrep:W.z25 v)
  (hcard:W.z0.card= k) (hp:(W.z5 v).card=2*k)
  (htwo:∀ c∈W.z0,W.z2 v c=2) :
  ∃ X∈W.z0,∃ a b:Id,
   W.solids X={a,b}∧
   (z4 v W.live.toList).idxOf a < (z4 v W.live.toList).idxOf b∧
   k-1≤(z4 v W.live.toList).idxOf a∧
   k≤(z4 v W.live.toList).idxOf b∧
   (W.z188 v k X=∅∨
    (¬ ∃ Y∈W.z0,W.z188 v k Y=∅)∧
     (z4 v W.live.toList).idxOf a= k-1):=by
 classical
 have hlen:2*k≤(z4 v W.live.toList).length:=by
  have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
  change (W.z5 v).card≤ W.live.card at hh
  simpa only [z85,Finset.length_toList] using! hp ▸ hh
 have split (X:C) (hX:X∈W.z0) :
   ∃ a b:Id,W.solids X={a,b}∧(z4 v W.live.toList).idxOf a < (z4 v W.live.toList).idxOf b:=by
  have hsize:(W.solids X).card=2:=by
   rw [← W.z65 v hrep X]; exact htwo X hX
  obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hsize
  have ha:a∈(z4 v W.live.toList):=by
   have hh:a∈W.solids X:=hs ▸ (Finset.mem_insert_self a {b})
   exact (z47 v _ a).mpr (Finset.mem_toList.mpr ((W.z8 X a).mp hh).1)
  have hb:b∈(z4 v W.live.toList):=by
   have hh:b∈W.solids X:=hs ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
   exact (z47 v _ b).mpr (Finset.mem_toList.mpr ((W.z8 X b).mp hh).1)
  have hn:(z4 v W.live.toList).idxOf a≠(z4 v W.live.toList).idxOf b:=by
   intro he
   have hh:=List.getElem?_idxOf ha
   rw [he,List.getElem?_idxOf hb] at hh
   exact hab (Option.some.inj hh.symm)
  rcases lt_or_gt_of_ne hn with hlt | hlt
  ·exact ⟨a,b,hs,hlt⟩
  ·exact ⟨b,a,by simpa only [Finset.pair_comm] using! hs,hlt⟩
 have hpeb (X:C) (e:Id) (he:e∈W.solids X):e∈W.pebbles v X:=by
  rwa [W.z65 v hrep X]
 by_cases hempty:∃ X∈W.z0,W.z188 v k X=∅
 ·obtain ⟨X,hX,hE⟩:=hempty
  obtain ⟨a,b,hs,hab⟩:=split X hX
  have hr (e:Id) (he:e∈W.solids X):k≤(z4 v W.live.toList).idxOf e:=by
   by_contra hn
   have hm:=(W.z453 v k X e).mpr ⟨hpeb X e he,by omega⟩
   rw [hE] at hm
   exact Finset.notMem_empty e hm
  have ha:=hr a (hs ▸ Finset.mem_insert_self a {b})
  have hb:=hr b (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  exact ⟨X,hX,a,b,hs,hab,by omega,hb,Or.inl hE⟩
 ·have hall:∀ c∈W.z0,(W.z188 v k c).Nonempty:=by
   intro c hc
   exact Finset.nonempty_iff_ne_empty.mpr (fun he => hempty ⟨c,hc,he⟩)
  have hone:=W.z1300 v hW hrep hcard (by omega) hall
  have hzlen:k-1 < (z4 v W.live.toList).length:=by omega
  let z:=(z4 v W.live.toList)[k-1]'hzlen
  have hz:z∈W.live:=Finset.mem_toList.mp ((z47 v _ z).mp (List.getElem_mem hzlen))
  have hzr:(z4 v W.live.toList).idxOf z= k-1:=(z38 v W.live.nodup_toList).idxOf_getElem (k-1) hzlen
  have hzp:IsPebble v z:=(W.z64 v z hz).mpr (by omega)
  obtain ⟨X,hown⟩:=(hrep z hz).mpr hzp
  have hX:=hW.location_mem z hz X hown
  have hzs:z∈W.solids X:=(W.z8 X z).mpr ⟨hz,hown⟩
  have hzE:z∈W.z188 v k X:=
   (W.z453 v k X z).mpr ⟨hpeb X z hzs,by omega⟩
  have hsingle:W.z188 v k X={z}:=
   Finset.eq_singleton_iff_unique_mem.mpr ⟨hzE,fun e he => by
    obtain ⟨u,hu⟩:=Finset.card_eq_one.mp (hone X hX)
    have heq:=Finset.mem_singleton.mp (hu ▸ he)
    have hzq:=Finset.mem_singleton.mp (hu ▸ hzE)
    exact heq.trans hzq.symm⟩
  obtain ⟨a,b,hs,hab⟩:=split X hX
  have hzab:z= a∨z= b:=by simpa only [hs,Finset.mem_insert,Finset.mem_singleton] using! hzs
  have hlarge (e:Id) (he:e∈W.solids X) (hne:e≠z):k≤(z4 v W.live.toList).idxOf e:=by
   by_contra hn
   have hmem:=(W.z453 v k X e).mpr ⟨hpeb X e he,by omega⟩
   exact hne (Finset.mem_singleton.mp (hsingle ▸ hmem))
  have habId:a≠b:=fun hh => by rw [hh] at hab; exact (lt_irrefl _ hab)
  rcases hzab with hza | hzb
  ·subst a
   have hb:=hlarge b (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (Ne.symm habId)
   exact ⟨X,hX,z,b,hs,hab,by omega,hb,Or.inr ⟨hempty,hzr⟩⟩
  ·subst b
   have ha:=hlarge a (hs ▸ Finset.mem_insert_self a {z}) habId
   omega
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z93.z1302
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks= z12 A.card .r2) (hk:1 < A.card) :
  (¬ z41 A.toList (z17 U) (z36 w α)
   (z12 A.card .r1))∨
  (¬ z41 A.toList (z17 U) (z36 w α)
   (z23 A.card)):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ h1 _ _ =>
  rcases allowed with rfl | rfl | rfl
  ·simp [z12] at hr
  ·simp [z12] at hr
  ·exact Or.inl (by simpa only [Finset.length_toList] using! h1 rfl)
 | pairOrdinary p _ _ _ _ _ _ => simp [z12,z23] at hr
 | tripleReduction _ hp _ _ _ => exact Or.inr (by simpa only [Finset.length_toList] using! hp)
 | tripleOrdinary _ _ _ _ _ _ _ _ => simp [z12,z99] at hr; omega
 | bagReduction _ _ _ _ _ => simp [z12] at hr
 | bagOrdinary n _ _ _ _ _ _ _ =>
  have hh:=congrArg (fun l => l.head?) hr
  simp [bagRanks,z109,z12] at hh
  omega
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z1303 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1) (hk:1 < A.card)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:W.z7 v w i U) (hr:step.ranks= z12 A.card .r2) :
  z10 W.live.toList v (A.card-1)+
   z10 W.live.toList v A.card < (7/9:ℝ):=by
 rcases step.selection.z1302 hr hk with hf | hf
 ·have hfi:=z137 w α i A U _ hi hf
  have hs:=z420 w α i U (by omega) .r1 hα hfi
  simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
  linarith [hvalid (A.card-1),hvalid A.card]
 ·have hs:=z650 w α A U i hi hf
  rw [hα,mul_one] at hs
  have hm:=z300 w i U ho hn (show 0≤ A.card-1 from Nat.zero_le _)
  linarith [hvalid (A.card-1),hvalid A.card]
theorem z1299 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z28 v) (hwlc:W.WLC v)
  {X:C} {a b:Id} (hX:X∈W.z0) (hs:W.solids X={a,b})
  (hab:(z4 v W.live.toList).idxOf a < (z4 v W.live.toList).idxOf b)
  (ha:k-1≤(z4 v W.live.toList).idxOf a)
  (hb:k≤(z4 v W.live.toList).idxOf b)
  (hbound:z10 W.live.toList v (k-1)+
   z10 W.live.toList v k < (7/9:ℝ)) :
  v a+v b < (7/9:ℝ)∧W.z18 v < W.fluid X:=by
 classical
 have hab':a≠b:=fun he => by rw [he] at hab; exact lt_irrefl _ hab
 have haL:=((W.z8 X a).mp (hs ▸ Finset.mem_insert_self a {b})).1
 have hbL:=((W.z8 X b).mp (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
 have hma:=W.z205 v hW.value_nonneg ha
 have hmb:=W.z205 v hW.value_nonneg hb
 rw [W.z60 v a haL] at hma
 rw [W.z60 v b hbL] at hmb
 have hsum:v a+v b < (7/9:ℝ):=by linarith
 have hc:=hwlc X hX
 rw [z3,hs,Finset.sum_pair hab'] at hc
 exact ⟨hsum,by linarith⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1301 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0 < k) (hW:W.z6 v) (hrep:W.z25 v)
  (hp:(W.z5 v).card=2*k)
  {X:C} {a b:Id} (hX:X∈W.z0) (hs:W.solids X={a,b})
  (hab:(z4 v W.live.toList).idxOf a < (z4 v W.live.toList).idxOf b) :
  ∃ hlen:1*(2*k-1)+1≤(z4 v W.live.toList).length,
   ∃ q:Fin (1+1)→ Fin (1*(2*k-1)+1),
    StrictMono q∧
    (q 0).val=(z4 v W.live.toList).idxOf a∧
    (q 1).val=(z4 v W.live.toList).idxOf b∧
    let ps:=z75 (z4 v W.live.toList) 1 (2*k-1) (by omega) hlen q
    let G:=W.gather v X ps
    G.z6 v∧W.z113 G v X∧
    G.solids X=(z22 (z4 v W.live.toList) (z12 (2*k-1) .r1)).toFinset:=by
 classical
 have hpa:a∈W.solids X:=hs ▸ Finset.mem_insert_self a {b}
 have hpb:b∈W.solids X:=hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
 have haL:=((W.z8 X a).mp hpa).1
 have hbL:=((W.z8 X b).mp hpb).1
 have har:(z4 v W.live.toList).idxOf a < 2*k:=by
  rw [← hp]
  exact (W.z64 v a haL).mp ((hrep a haL).mp ⟨X,((W.z8 X a).mp hpa).2⟩)
 have hbr:(z4 v W.live.toList).idxOf b < 2*k:=by
  rw [← hp]
  exact (W.z64 v b hbL).mp ((hrep b hbL).mp ⟨X,((W.z8 X b).mp hpb).2⟩)
 obtain ⟨hlen,hfull⟩:=W.z840 v (k:=2*k-1) .r1
  (by simp only [z31.level,one_mul]; omega)
  (fun e he heP => (hrep e he).mpr heP)
 change 1*(2*k-1)+1≤(z4 v W.live.toList).length at hlen
 let q:Fin (1+1)→ Fin (1*(2*k-1)+1):=
  ![⟨(z4 v W.live.toList).idxOf a,by omega⟩,
   ⟨(z4 v W.live.toList).idxOf b,by omega⟩]
 have hm:StrictMono q:=by
  intro s t hst
  have hs:s=0:=Fin.ext (by change s.val=0; omega)
  have ht:t=1:=Fin.ext (by change t.val=1; omega)
  subst s; subst t
  exact hab
 have hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X:=by
  intro s
  fin_cases s
  ·change (z4 v W.live.toList)[(z4 v W.live.toList).idxOf a]∈W.solids X
   rw [List.getElem_idxOf]; exact hpa
  ·change (z4 v W.live.toList)[(z4 v W.live.toList).idxOf b]∈W.solids X
   rw [List.getElem_idxOf]; exact hpb
 have hbnd:∀ s,(q s).val≤1*((2*k-1)-1)+s.val:=by
  intro s
  fin_cases s
  ·change (z4 v W.live.toList).idxOf a≤1*((2*k-1)-1)+0
   omega
  ·change (z4 v W.live.toList).idxOf b≤1*((2*k-1)-1)+1
   omega
 let ps:=z75 (z4 v W.live.toList) 1 (2*k-1) (by omega) hlen q
 let G:=W.gather v X ps
 obtain ⟨hG,_,htarget,_,_,_⟩:=W.z374 v X 1 (2*k-1) (by omega)
  hW hX hlen q hm hcar hbnd (fun j => (hfull j).2)
 have he:=W.z460 v X 1 (2*k-1) (by omega)
  hW hX hlen q hm hcar hbnd hfull
 let T:=(z22 (z4 v W.live.toList) (z12 (2*k-1) .r1)).toFinset
 have hTS:T⊆G.solids X:=by
  intro e heT
  have ht:e∈(ps.map Prod.snd).toFinset:=by
   have hplan:=z375 (z4 v W.live.toList) (2*k-1)
    (by omega) .r1 hlen q
   change (ps.map Prod.snd).toFinset= T at hplan
   rw [hplan]
   exact heT
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htarget p hp
 have hTc:T.card=2:=by
  have ht1:(2*k-1)-1 < (z4 v W.live.toList).length:=by omega
  have ht2:2*k-1 < (z4 v W.live.toList).length:=by omega
  have hne:(z4 v W.live.toList)[(2*k-1)-1]'ht1≠
    (z4 v W.live.toList)[2*k-1]'ht2:=by
   intro heq
   have hi:=(z38 v W.live.nodup_toList).getElem_inj_iff.mp heq
   omega
  simp only [T,z12,z22,List.filterMap_cons,List.filterMap_nil,
   List.getElem?_eq_getElem ht1,List.getElem?_eq_getElem ht2,List.toFinset_cons,List.toFinset_nil]
  simpa only [Finset.insert_empty] using! Finset.card_pair hne
 have hGS:(G.solids X).card=2:=by
  rw [← G.z65 v (he.z315 hrep) X]
  change G.z2 v X=2
  rw [he.pebbleCounts X,z2,W.z65 v hrep X,hs]
  have hne:a≠b:=fun hh => by rw [hh] at hab; exact lt_irrefl _ hab
  exact Finset.card_pair hne
 refine ⟨hlen,q,hm,rfl,rfl,hG,he,?_⟩
 exact (Finset.eq_of_subset_of_card_le hTS (by omega)).symm
theorem z129.z95 {W G:z1 Id C} {X:C}
  (h:W.z129 G X) (v:Id→ ℝ) (S:Finset Id) :
  (W.z95 v X S).z129 (G.z95 v X S) X:=by
 classical
 obtain ⟨hc,hl,ho,hf,hd⟩:=h
 refine ⟨hc,?_,?_,?_,hd⟩
 ·simp only [z1.z95,z106,hl]
 ·simp only [z1.z95,z106,ho]
 ·simp only [z1.z95,hf]
theorem z1349 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (S T:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  let Q:=((W.gather v X ps).z95 v X S).z11 v X T route γ
  let R:=((W.z81 v X ps).z95 v X S).z11 v X T route γ
  Q.z0= R.z0∧Q.live= R.live∧Q.location= R.location∧
  Q.fluid= R.fluid∧(∀ c∈Q.z0,Q.deficits c= R.deficits c):=by
 have h:=((W.z312 v X ps).z95 v S).z11 v T route γ
 exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
  fun c hc => h.2.2.2.2 c (Finset.mem_erase.mp hc).1⟩
theorem z1209 (G:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hG:G.z6 v) (hrep:G.z25 v)
  (hX:X∈G.z0) (hk:2≤ G.z0.card)
  (hS:S⊆G.registry) (hfund:(∑ e∈S,v e)≤ G.fluid X) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈G.z0.erase X)∧(∀ c,0≤γ c)∧
   (∑ c∈G.z0.erase X,γ c)= G.fluid X - ∑ e∈S,v e∧
   let M:=G.z95 v X S
   let Q:=M.z11 v X (G.solids X ∪ S) route γ
   Q.z6 v∧Q.z25 v∧
   Q.live= G.live \ (G.solids X ∪ S)∧Q.registry= G.registry \ S∧
   Q.z0= G.z0.erase X∧Q.z0.card+1= G.z0.card∧
   (∀ c∈Q.z0,Q.solids c= G.solids c)∧
   (∀ c∈Q.z0,Q.fluid c= G.fluid c+γ c)∧
   (∀ c∈Q.z0,Q.z3 v c= G.z3 v c+γ c)∧
   (∀ c∈Q.z0,
    Q.deficits c= z34 (G.deficits c) (G.z3 v c+γ c)):=by
 classical
 let M:=G.z95 v X S
 let T:=G.solids X ∪ S
 have hM:M.z6 v:=G.z532 v X S hG hX hS hfund
 have hMX:X∈M.z0:=hX
 have hMS:M.solids X= T:=by
  simpa only [M,T,ite_true] using! G.z422 v X S hS X
 obtain ⟨route,γ,hr,hg,hsum⟩:=M.z234 v X hM.1 hMX hk
 let Q:=M.z11 v X T route γ
 have hsub:T⊆M.solids X:=hMS.symm ▸ Finset.Subset.refl _
 have hQ:Q.z6 v:=M.z214 v X T route γ hM hMX hsub
  (fun e _ => hr e) (fun c _ => hg c) hsum
 have hL:Q.live= G.live \ T:=by
  change M.live \ T=_
  rw [G.z339 v X S hS]
 have hsol:∀ c∈Q.z0,Q.solids c= G.solids c:=by
  intro c hc
  have hcx:=(Finset.mem_erase.mp hc).1
  have hz:M.solids X \ T=∅:=by rw [hMS,Finset.sdiff_self]
  change (M.z11 v X T route γ).solids c=_
  rw [M.z226,M.z186 X T route γ hc,
   hz,Finset.filter_empty,Finset.union_empty,
   Finset.sdiff_eq_self_of_disjoint ((M.z35 hcx).mono_right hsub)]
  simpa only [M,if_neg hcx,Finset.union_empty] using! G.z422 v X S hS c
 have hfl:∀ c∈Q.z0,Q.fluid c= G.fluid c+γ c:=by
  intro c hc
  change (G.fluid c - if c= X then ∑ e∈S,v e else 0)+γ c=_
  rw [if_neg (Finset.mem_erase.mp hc).1,sub_zero]
 have hval:∀ c∈Q.z0,Q.z3 v c= G.z3 v c+γ c:=by
  intro c hc
  simp only [z3,hsol c hc,hfl c hc]
  ring
 have hqr:Q.z25 v:=by
  intro e he
  have heG:e∈G.live:=(Finset.mem_sdiff.mp (hL ▸ he)).1
  have hnot:e∉T:=(Finset.mem_sdiff.mp (hL ▸ he)).2
  constructor
  ·rintro ⟨c,hc⟩
   have hcQ:c∈Q.z0:=hQ.1.location_mem e he c hc
   have hs:e∈G.solids c:=hsol c hcQ ▸ (Q.z8 c e).mpr ⟨he,hc⟩
   exact (hrep e heG).mp ⟨c,((G.z8 c e).mp hs).2⟩
  ·intro hp
   obtain ⟨c,hc⟩:=(hrep e heG).mpr hp
   have hs:e∈G.solids c:=(G.z8 c e).mpr ⟨heG,hc⟩
   have hcx:c≠X:=by
    intro hh
    subst c
    exact hnot (Finset.mem_union_left _ hs)
   have hcQ:c∈Q.z0:=Finset.mem_erase.mpr
    ⟨hcx,hG.1.location_mem e heG c hc⟩
   exact ⟨c,((Q.z8 c e).mp ((hsol c hcQ).symm ▸ hs)).2⟩
 refine ⟨route,γ,hr,hg,?_,hQ,hqr,hL,?_,rfl,
  M.z273 v X T route γ hMX,hsol,hfl,hval,?_⟩
 ·simpa only [M,z95,ite_true] using! hsum
 ·change (M.z11 v X T route γ).registry=_
  rw [M.z119 v X T route γ (M.z190 T X hsub)]
  exact G.z521 v X S
 ·intro c hc
  change z34 (M.deficits c) (Q.z3 v c)=_
  rw [hval c hc]
  rfl
theorem z1210 (W G:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hnum:W.z78 v)
  (hrep:W.z25 v)
  (htwo:∀ c∈W.z0,W.z2 v c=2)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hX:X∈G.z0) (hk:2≤ G.z0.card)
  (hS:S⊆G.registry) (hfund:(∑ e∈S,v e)≤ G.fluid X) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈G.z0.erase X)∧(∀ c,0≤γ c)∧
   (∑ c∈G.z0.erase X,γ c)= G.fluid X - ∑ e∈S,v e∧
   let Q:=(G.z95 v X S).z11 v X (G.solids X ∪ S) route γ
   Q.z6 v∧Q.z25 v∧Q.z78 v∧
   (∀ c∈Q.z0,Q.z2 v c=2)∧
   (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c)∧
   (∀ c∈Q.z0,∀ τ,
    W.z20 v c τ→ Q.z20 v c τ)∧
   (∀ c∈Q.z0,z26 (Q.z3 v c)≤
    z26 (W.z3 v c))∧
   Q.z18 v≤ W.z18 v∧
   Q.live= W.live \ (G.solids X ∪ S)∧Q.registry= W.registry \ S∧
   Q.z0= W.z0.erase X∧Q.z0.card+1= W.z0.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   (∀ c∈Q.z0,Q.solids c= G.solids c)∧
   (∀ c∈Q.z0,Q.fluid c= G.fluid c+γ c)∧
   (∀ c∈Q.z0,
    Q.deficits c= z34 (G.deficits c) (G.z3 v c+γ c)):=by
 classical
 have hGrep:=he.z315 hrep
 obtain ⟨route,γ,hr,hg,hsum,hQ,hqr,hl,hreg,hcs,hcard,hsol,hfl,hval,hlist⟩:=
  G.z1209 v X S hG hGrep hX hk hS hfund
 let Q:=(G.z95 v X S).z11 v X (G.solids X ∪ S) route γ
 have hold:∀ c∈Q.z0,c∈W.z0:=
  fun c hc => he.z0 ▸ Finset.mem_of_mem_erase (hcs ▸ hc)
 have hne:∀ c∈Q.z0,c≠X:=
  fun c hc => (Finset.mem_erase.mp (hcs ▸ hc)).1
 have htwoG:∀ c∈G.z0,G.z2 v c=2:=by
  intro c hc
  rw [he.pebbleCounts c]
  exact htwo c (he.z0 ▸ hc)
 have htwoQ:∀ c∈Q.z0,Q.z2 v c=2:=by
  intro c hc
  change (Q.pebbles v c).card=_
  unfold pebbles
  rw [hsol c hc]
  exact htwoG c (Finset.mem_of_mem_erase (hcs ▸ hc))
 have hgain:∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c:=by
  intro c hc
  rw [hval c hc]
  exact (he.gain c (hne c hc)).trans (le_add_of_nonneg_right (hg c))
 have hlen:∀ c∈Q.z0,(Q.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  rw [hlist c hc]
  exact (z227 _ _ _
   (hG.2 c (Finset.mem_of_mem_erase (hcs ▸ hc))) (hg c)).trans
   (he.z245 c (hold c hc) (hne c hc))
 have hN:Q.z78 v:=by
  refine ⟨fun c hc => by rw [htwoQ c hc],?_,?_,?_⟩
  ·intro c hc hd
   have hh:=hnum.capacity c (hold c hc) ((hgain c hc).trans_lt hd)
   rw [htwo c (hold c hc)] at hh
   rw [htwoQ c hc]
   have hn:=hlen c hc
   omega
  ·intro c hc d hd
   rw [hlist c hc] at hd
   exact z192 _ _ _ _
    (hG.2 c (Finset.mem_of_mem_erase (hcs ▸ hc))) (hg c)
    (he.entries_lt c (hold c hc) (hne c hc) _ (hnum.entry_lt c (hold c hc))) d hd
  ·intro c hc hp
   rw [htwoQ c hc] at hp
   omega
 have hprot:∀ c∈Q.z0,∀ τ,
   W.z20 v c τ→ Q.z20 v c τ:=by
  intro c hc τ hp
  obtain ⟨p⟩:=he.protection c (hne c hc) τ hp
  unfold z20
  rw [hsol c hc,hfl c hc]
  exact ⟨p.addFluid (γ c) (hg c)⟩
 have hdef:∀ c∈Q.z0,z26 (Q.z3 v c)≤
   z26 (W.z3 v c):=by
  intro c hc
  unfold z26
  exact max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)
 have hwater:Q.z18 v≤ W.z18 v:=by
  apply W.z146 Q v v
  ·rw [hl,he.live]
   exact Finset.sdiff_subset
  ·exact fun _ _ => le_rfl
  ·exact fun _ _ _ => rfl
 have hP:(Q.z5 v).card+2=(W.z5 v).card:=by
  have hcardQ:Q.z0.card+1= G.z0.card:=hcard
  have hGsum:=G.z353 v hG.1 hGrep
  have hQsum:=Q.z353 v hQ.1 hqr
  have hGtwo:(∑ c∈G.z0,G.z2 v c)=2*G.z0.card:=by
   rw [Finset.sum_congr rfl htwoG]
   simp [Nat.mul_comm]
  have hQtwo:(∑ c∈Q.z0,Q.z2 v c)=2*Q.z0.card:=by
   rw [Finset.sum_congr rfl htwoQ]
   simp [Nat.mul_comm]
  have hGW:G.z5 v= W.z5 v:=by unfold z5; rw [he.live]
  rw [hGW] at hGsum
  omega
 refine ⟨route,γ,hr,hg,hsum,hQ,hqr,hN,htwoQ,hgain,hprot,
  hdef,hwater,?_,?_,?_,?_,hP,hsol,hfl,hlist⟩
 ·simpa only [he.live] using! hl
 ·simpa only [he.registry] using! hreg
 ·simpa only [he.z0] using! hcs
 ·simpa only [he.z0] using! hcard
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
def z534 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C):Prop:=
 ∃ X∈W.z0,∃ a b:Id,
  W.solids X={a,b}∧
  (W.z188 v k X=∅∨
   (¬ ∃ Y∈W.z0,W.z188 v k Y=∅)∧
    (z4 v W.live.toList).idxOf a= k-1)∧
  ∃ hk:0 < 2*k-1,
   ∃ hlen:1*(2*k-1)+1≤(z4 v W.live.toList).length,
    ∃ q:Fin (1+1)→ Fin (1*(2*k-1)+1),
     StrictMono q∧(q 0).val=(z4 v W.live.toList).idxOf a∧
     (q 1).val=(z4 v W.live.toList).idxOf b∧
     ∃ e∈W.registry,(z4 v W.live.toList)[2*k]?= some e∧
      ∃ (route:Id→ C) (γ:C→ ℝ),
       let G:=W.gather v X (z75 (z4 v W.live.toList) 1 (2*k-1) hk hlen q)
       Q=(G.z95 v X {e}).z11 v X (G.solids X ∪ {e}) route γ∧
       (∀ f,route f∈W.z0.erase X)∧(∀ c,0≤γ c)∧
       (∑ c∈W.z0.erase X,γ c)= W.fluid X-v e∧
       v e < G.fluid X∧
       let R:=((W.z81 v X (z75 (z4 v W.live.toList)
        1 (2*k-1) hk hlen q)).z95 v X {e}).z11 v X
         (G.solids X ∪ {e}) route γ
       Q.z0= R.z0∧Q.live= R.live∧Q.location= R.location∧
        Q.fluid= R.fluid∧(∀ c∈Q.z0,Q.deficits c= R.deficits c)
theorem z735 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hrep:W.z25 v) (hnum:W.z78 v)
  (htwo:∀ c∈W.z0,W.z2 v c=2)
  (hp:(W.z5 v).card=2*A.card) (hwlc:W.WLC v)
  (hcard:W.z0.card= A.card) (hvalid:W.z7 v w i U)
  (hfull:2*A.card+1≤(z4 v W.live.toList).length)
  (hranks:step.ranks= z12 A.card .r2) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z25 v∧
   Q.z78 v∧(∀ c∈Q.z0,Q.z2 v c=2)∧
   (Q.z5 v).card=2*nextA.card∧Q.z0.card= nextA.card∧
   Q.z18 v≤ W.z18 v∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r)∧
   (∀ c∈Q.z0,c∈W.z0)∧
   (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c)∧
   (∀ c∈Q.z0,∀ τ,W.z20 v c τ→ Q.z20 v c τ)∧
   (∀ c∈Q.z0,z26 (Q.z3 v c)≤ z26 (W.z3 v c))∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset∧
   (∃ e∈W.registry,(z4 v W.live.toList)[2*A.card]?= some e∧Q.registry= W.registry \ {e})∧
   W.z534 v A.card Q:=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨X,hX,a,b,hs,hab,ha,hb,hchoice⟩:=W.z1298 v hk hW.1 hrep hcard hp htwo
 have hsum:=W.z1303 v step i hi hα hk2 ho hn hvalid hranks
 have hfund:=(W.z1299 v hW.1 hwlc hX hs hab ha hb hsum).2
 obtain ⟨hlen,q,hm,hqa,hqb,hG,he,hGS⟩:=W.z1301 v hk hW hrep hp hX hs hab
 let ps:=z75 (z4 v W.live.toList) 1 (2*A.card-1) (by omega) hlen q
 let G:=W.gather v X ps
 have hGC:G.z0= W.z0:=he.z0
 have hGF:G.fluid= W.fluid:=he.fluid
 have heLen:2*A.card < (z4 v W.live.toList).length:=by omega
 let e:=(z4 v W.live.toList)[2*A.card]'heLen
 have heL:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem heLen))
 have her:(z4 v W.live.toList).idxOf e=2*A.card:=
  (z38 v W.live.nodup_toList).idxOf_getElem _ heLen
 have heNP:¬ IsPebble v e:=by
  intro hpe
  have hh:=(W.z64 v e heL).mp hpe
  rw [her,hp] at hh
  omega
 have heReg:e∈W.registry:=by
  apply Finset.mem_filter.mpr
  refine ⟨heL,?_⟩
  cases hh:W.location e with
  | none => rfl
  | some c => exact (heNP ((hrep e heL).mp ⟨c,hh⟩)).elim
 have heG:({e}:Finset Id)⊆G.registry:=by
  rw [he.registry]
  exact Finset.singleton_subset_iff.mpr heReg
 have hfG:v e < G.fluid X:=by
  rw [he.fluid]
  exact (W.z264 v heL heNP).trans_lt hfund
 obtain ⟨route,γ,hr,hγ,hpay,hQ,hRep,hN,hTwo,hGain,hProt,hDef,hWater,hLive,hReg,hCont,hCard,hP,_,_,_⟩:=
  z1210 W G v X {e} hnum hrep htwo he hG
   (he.z0.symm ▸ hX) (by rw [he.z0,hcard]; exact hk2) heG (by simpa using! hfG.le)
 let Q:=(G.z95 v X {e}).z11 v X (G.solids X ∪ {e}) route γ
 have hT:G.solids X ∪ {e}=
   (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset:=by
  rw [hGS]
  have h1:(2*A.card-1)-1=2*A.card-2:=by omega
  have ht1:2*A.card-2 < (z4 v W.live.toList).length:=by omega
  have ht2:2*A.card-1 < (z4 v W.live.toList).length:=by omega
  simp only [z12,h1,z22,List.filterMap_cons,List.filterMap_nil,
   List.getElem?_eq_getElem ht1,List.getElem?_eq_getElem ht2,List.getElem?_eq_getElem heLen,
   List.toFinset_cons,List.toFinset_nil]
  ext f
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false,e]
  tauto
 have hML:(G.z95 v X {e}).live= W.live:=
  (G.z339 v X {e} heG).trans he.live
 have hMV:(G.z95 v X {e}).z7 v w i U:=by
  simpa only [z7,hML] using! hvalid
 have cert:z83 (z17 U)
   (z4 v (G.z95 v X {e}).live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun f => decide (f∈G.solids X ∪ {e})):=by
  rw [hML,hT,hranks]
  exact z418 U (z4 v W.live.toList) A.card hk .r2
   (z38 v W.live.nodup_toList) hfull
 have hQV:=(G.z95 v X {e}).z117 v X
  (G.solids X ∪ {e}) route γ step i ho hn hMV cert
 have hnext:=step.z46
 have hCard':Q.z0.card+1= W.z0.card:=hCard
 have hP':(Q.z5 v).card+2=(W.z5 v).card:=hP
 have hLive':Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset:=by
  rw [← hT]; exact hLive
 refine ⟨Q,hQ,hQV,hRep,hN,hTwo,by omega,by omega,hWater,?_,?_,hGain,hProt,hDef,hLive',
  ⟨e,heReg,List.getElem?_eq_getElem heLen,hReg⟩,?_⟩
 ·intro r
  rw [hLive',z89]
  exact z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) r
 ·intro c hc
  exact Finset.mem_of_mem_erase (hCont ▸ hc)
 ·refine ⟨X,hX,a,b,hs,hchoice,by omega,hlen,q,hm,hqa,hqb,e,heReg,
   List.getElem?_eq_getElem heLen,route,γ,rfl,?_,hγ,?_,hfG,?_⟩
  ·simpa only [hGC] using! hr
  ·simpa only [Finset.sum_singleton,hGC,hGF] using! hpay
  ·exact W.z1349 v X ps {e} (G.solids X ∪ {e}) route γ
theorem z177.z576 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z177 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hfull:2*A.card+1≤(z4 v W.live.toList).length)
  (hranks:step.ranks= z12 A.card .r2) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z177 v nextA.card∧
   Q.z0.card= nextA.card∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset∧
   (∃ e∈W.registry,(z4 v W.live.toList)[2*A.card]?= some e∧Q.registry= W.registry \ {e})∧
   W.z534 v A.card Q:=by
 classical
 have hwlc:=z58.wlc W v (kind:=.z87) (h.z87 W v)
 obtain ⟨Q,hQ,hValid,hRep,hN,hTwo,hP,hCard,hWater,hMax,hSub,hGain,hProt,hDef,hLive,hReg,hTrace⟩:=
  W.z735 v step i hi hne hα ho hn hW h.representation h.numerical h.two_count
   h.pebbles_eq hwlc hc hv hfull hranks
 refine ⟨Q,hQ,hValid,?_,hCard,hLive,hReg,hTrace⟩
 refine ⟨hP,hTwo,hRep,hN,hWater.trans_lt h.water_lt,?_,(hMax 0).trans_lt h.largest_lt⟩
 intro c hc hd
 exact hProt c hc (4/9) (h.protection c (hSub c hc) ((hGain c hc).trans_lt hd))
theorem z178.z576 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z178 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hfull:2*A.card+1≤(z4 v W.live.toList).length)
  (hranks:step.ranks= z12 A.card .r2) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z178 v nextA.card frozen∧
   Q.z0.card= nextA.card∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset∧
   (∃ e∈W.registry,(z4 v W.live.toList)[2*A.card]?= some e∧Q.registry= W.registry \ {e})∧
   W.z534 v A.card Q:=by
 classical
 have hwlc:=z58.wlc W v (kind:=.z82) (h.z82 W v)
 obtain ⟨Q,hQ,hValid,hRep,hN,hTwo,hP,hCard,hWater,hMax,hSub,hGain,hProt,hDef,hLive,hReg,hTrace⟩:=
  W.z735 v step i hi hne hα ho hn hW h.representation h.numerical h.two_count
   h.pebbles_eq hwlc hc hv hfull hranks
 refine ⟨Q,hQ,hValid,?_,hCard,hLive,hReg,hTrace⟩
 refine ⟨h.gamma_ge,hP,hTwo,hRep,hN,hWater.trans_lt h.water_lt,?_,
  (hMax 0).trans_lt h.largest_lt,?_,?_⟩
 ·intro c hc hd
  exact hProt c hc (z42 frozen) (h.protection c (hSub c hc) ((hGain c hc).trans_lt hd))
 ·intro c hc _
  exact (hDef c hc).trans (h.two_deficit c (hSub c hc) (h.two_count c (hSub c hc)))
 ·intro c hc hh
  have ht:=hTwo c hc
  omega
theorem z142.z576 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z142 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hfull:2*A.card+1≤(z4 v W.live.toList).length)
  (hranks:step.ranks= z12 A.card .r2) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z142 v nextA.card∧
   Q.z0.card= nextA.card∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 A.card .r2)).toFinset∧
   (∃ e∈W.registry,(z4 v W.live.toList)[2*A.card]?= some e∧Q.registry= W.registry \ {e})∧
   W.z534 v A.card Q:=by
 classical
 have hnum:W.z78 v:=by
  refine ⟨fun c hc => (h.two_count c hc).ge,?_,?_,?_⟩
  ·intro c hc hd; exact (not_lt_of_ge (h.clean c hc) hd).elim
  ·intro c hc d hd
   rw [W.z233 v hW.2 h.clean hc] at hd
   exact (List.not_mem_nil hd).elim
  ·intro c hc hp
   have hh:=h.two_count c hc
   omega
 have hwlc:=z58.wlc W v (kind:=.z59) (h.z59 W v)
 obtain ⟨Q,hQ,hValid,hRep,hN,hTwo,hP,hCard,hWater,hMax,hSub,hGain,hProt,hDef,hLive,hReg,hTrace⟩:=
  W.z735 v step i hi hne hα ho hn hW h.representation hnum h.two_count
   h.pebbles_eq hwlc hc hv hfull hranks
 refine ⟨Q,hQ,hValid,?_,hCard,hLive,hReg,hTrace⟩
 exact ⟨hP,hTwo,hRep,fun c hc => (h.clean c (hSub c hc)).trans (hGain c hc),
  (hMax 0).trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] in
theorem z413 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (c:C) :
  (W.z52 n).z2 (z30 v) c= W.z2 v c:=by
 classical
 have hs:(W.z52 n).pebbles (z30 v) c=
   ((W.pebbles v c).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
  ext e
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => simp [pebbles,z8,z52,z30,z166,IsPebble]
   | inr e => simp [pebbles,z8,z52,z30,z166,IsPebble]
 simp [z2,hs]
omit [LinearOrder Id] [DecidableEq C] in
theorem z25.z52 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (h:W.z25 v) :
  (W.z52 n).z25 (z30 v):=by
 intro e he
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => exact h e ((W.z1497 n e).1.mp he)
  | inr e =>
   change (∃ c,(none:Option C)= some c)↔ (2/9:ℝ)≤0
   norm_num
   intro c hc
   cases hc
theorem z949 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (c:C) (τ:ℝ) (h:W.z20 v c τ) :
  (W.z52 n).z20 (z30 v) c τ:=by
 classical
 obtain ⟨p⟩:=h
 let f:Id ↪ Id ⊕ₗ ℕ:=⟨fun e => toLex (Sum.inl e),fun _ _ hh => Sum.inl.inj (congrArg ofLex hh)⟩
 have hfap:∀ x,f x= toLex (Sum.inl x:Id ⊕ ℕ):=fun _ => rfl
 have hs:(W.z52 n).solids c=(W.solids c).map f:=by
  ext e
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => simp [hfap,z8,z52]
   | inr e => simp [hfap,z8,z52]
 have hv:∀ e,z30 v (f e)= v e:=fun _ => rfl
 unfold z20
 rw [hs]
 refine ⟨⟨p.isolated.map f,Finset.map_subset_map.mpr p.z179,
  p.isolatedFluid,p.otherFluid,p.isolatedFluid_nonneg,p.otherFluid_nonneg,
  p.fluid_eq,?_,?_,?_⟩⟩
 ·simpa only [Finset.sum_map,hv] using! p.isolatedValue
 ·rw [← Finset.map_sdiff,Finset.sum_map]
  simpa only [hv] using! p.otherValue
 ·intro first hf
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hf.1
  have haF:z44 (W.solids c) v a:=by
   refine ⟨ha,hf.2.1,?_⟩
   intro b hb hp
   have hh:=hf.2.2 (f b) (Finset.mem_map.mpr ⟨b,hb,rfl⟩) hp
   simpa [z86,hfap,z30,z166] using! hh
  obtain ⟨hai,hrest⟩:=p.pebble_separation a haF
  refine ⟨Finset.mem_map.mpr ⟨a,hai,rfl⟩,?_⟩
  intro e he hp hne hei
  obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp he
  have hbne:b≠a:=fun hh => hne (congrArg f hh)
  have hbi:b∈p.isolated:=by simpa using! hei
  exact hrest b hb hp hbne hbi
omit [LinearOrder Id] in
theorem z78.z52 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (h:W.z78 v) :
  (W.z52 n).z78 (z30 v):=by
 refine ⟨?_,?_,h.entry_lt,?_⟩
 ·intro c hc
  simpa only [z413] using! h.min_two c hc
 ·intro c hc hd
  rw [z276] at hd
  simpa only [z413,z921] using! h.capacity c hc hd
 ·intro c hc hp
  rw [z413] at hp
  simpa only [z276] using! h.three_deficit c hc hp
theorem z177.z52 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (n:ℕ) (hn:∀ e∈W.live,0≤ v e) (h:W.z177 v k) :
  (W.z52 n).z177 (z30 v) k:=by
 refine ⟨by simpa only [z386] using! h.pebbles_eq,?_,h.representation.z52 W v n,
  h.numerical.z52 W v n,by simpa only [z531] using! h.water_lt,?_,?_⟩
 ·intro c hc
  simpa only [z413] using! h.two_count c hc
 ·intro c hc hd
  rw [z276] at hd
  exact W.z949 v n c _ (h.protection c hc hd)
 ·simpa only [W.z585 v n hn] using! h.largest_lt
theorem z178.z52 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (n:ℕ) (hn:∀ e∈W.live,0≤ v e) (h:W.z178 v k γ) :
  (W.z52 n).z178 (z30 v) k γ:=by
 refine ⟨h.gamma_ge,by simpa only [z386] using! h.pebbles_eq,?_,h.representation.z52 W v n,
  h.numerical.z52 W v n,by simpa only [z531] using! h.water_lt,?_,?_,?_,?_⟩
 ·intro c hc
  simpa only [z413] using! h.two_count c hc
 ·intro c hc hd
  rw [z276] at hd
  exact W.z949 v n c _ (h.protection c hc hd)
 ·simpa only [W.z585 v n hn] using! h.largest_lt
 ·intro c hc hp
  rw [z413] at hp
  simpa only [z276] using! h.two_deficit c hc hp
 ·intro c hc hp
  rw [z413] at hp
  simpa only [z276] using! h.three_deficit c hc hp
theorem z142.z52 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (n:ℕ) (hn:∀ e∈W.live,0≤ v e) (h:W.z142 v k) :
  (W.z52 n).z142 (z30 v) k:=by
 refine ⟨by simpa only [z386] using! h.pebbles_eq,?_,h.representation.z52 W v n,
  ?_,?_,by simpa only [z531] using! h.water_lt⟩
 ·intro c hc
  simpa only [z413] using! h.two_count c hc
 ·intro c hc
  simpa only [z276] using! h.clean c hc
 ·simpa only [W.z585 v n hn] using! h.largest_lt
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z15.z929 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {mode:z40}
  (hmode:mode=.equalityDeficit∨(∃ frozen,mode=.equalityCleanOrigin frozen)∨mode=.equalityClean)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hranks:step.ranks= z12 A.card .r2) :
  step.chosen= i∨
   let P:=W.z52 (2*A.card+1)
   let u:=z30 v
   ∃ Q:z1 (Id ⊕ₗ ℕ) C,
    Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
    Q.z0.card= nextA.card∧
    Q.live= P.live \ (z22 (z4 u P.live.toList) (z12 A.card .r2)).toFinset∧
    (∃ e∈P.registry,(z4 u P.live.toList)[2*A.card]?= some e∧Q.registry= P.registry \ {e})∧
    P.z534 u A.card Q:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 apply Or.inr
 let P:=W.z52 (2*A.card+1)
 let u:=z30 v
 have hP:P.z6 u:=W.z701 v (2*A.card+1) hW
 have hPV:P.z7 u w i U:=W.z572 v _ hW.1.value_nonneg hv
 have hPC:P.z0.card= A.card:=hc
 have hlen:2*A.card+1≤(z4 u P.live.toList).length:=by
  simp only [P,z85,Finset.length_toList,z541]
  omega
 rcases hmode with rfl | ⟨frozen,rfl⟩ | rfl
 ·have ht:P.z177 u A.card:=h.z52 W v _ hW.1.value_nonneg
  exact ht.z576 P u step i hi he hα ho hn hP hPC hPV hlen hranks
 ·have ht:P.z178 u A.card frozen:=h.z52 W v _ hW.1.value_nonneg
  exact ht.z576 P u step i hi he hα ho hn hP hPC hPV hlen hranks
 ·have ht:P.z142 u A.card:=h.z52 W v _ hW.1.value_nonneg
  exact ht.z576 P u step i hi he hα ho hn hP hPC hPV hlen hranks
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1207 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrepW:W.z25 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=2)
  (τ:ℝ) (hTail:τ≤ W.z3 v X-v a)
  (hYbase:2*τ≤ W.z3 v Y) (hvb:v b < τ) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z20 v Y τ:=by
 classical
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hval,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
 change V.z2 v Y+2=_ at hcount
 change V.z3 v Y=_ at hval
 have hGain:0 < V.z3 v Y-W.z3 v Y:=by linarith
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 obtain ⟨_,_,_,hXerase,hYerase⟩:=W.z400 hXY has.1 hbs.1
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=
  Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hVW:V.z6 v:=W.z189 v X Y {a,b} hW hX hY hXY hS
 have hVY:Y∈V.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have hrep:V.z25 v:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) hrepW
 have hsol:V.solids Y=(W.solids Y).erase b ∪ (W.solids X).erase a:=by
  rw [W.z277 v X Y {a,b} hY hXY,hXerase,hYerase]
 have hfluid:V.fluid Y= W.fluid Y+W.fluid X:=by
  change W.fluid Y+z21 (W.fluid X) Y Y=_
  simp [z21]
 have hcardY:((W.solids Y).erase b).card=1:=by
  rw [Finset.card_erase_of_mem hbs.1,← W.z65 v hrepW]
  change W.z2 v Y-1=1
  omega
 obtain ⟨z,hz⟩:=Finset.card_eq_one.mp hcardY
 have hzY:z∈W.solids Y:=Finset.mem_of_mem_erase (by rw [hz]; simp)
 have hzV:z∈V.solids Y:=by rw [hsol,hz]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
 have hzp:IsPebble v z:=(hrepW z ((W.z8 Y z).mp hzY).1).mp
  ⟨Y,((W.z8 Y z).mp hzY).2⟩
 have hYsum:W.z3 v Y= W.fluid Y+v z+v b:=by
  have hh:=Finset.sum_erase_add (W.solids Y) v hbs.1
  rw [hz,Finset.sum_singleton] at hh
  unfold z3
  linarith
 have htotal:2*τ≤ V.fluid Y+∑ e∈V.solids Y,v e:=by
  change 2*τ≤ V.z3 v Y
  linarith
 obtain ⟨first,hfirst⟩:=z126 (V.solids Y) v hzV hzp
 have hfirstz:v z≤ v first:=hfirst.value_le hzV hzp
 have hisolated:τ≤ v first+V.fluid Y:=by
  rw [hfluid]
  linarith [hW.1.z43 X hX]
 have hother:τ≤(∑ e∈V.solids Y,v e)-v first+V.fluid Y:=by
  have hcardX:((W.solids X).erase a).card=1:=by
   rw [Finset.card_erase_of_mem has.1,← W.z65 v hrepW]
   change W.z2 v X-1=1
   omega
  obtain ⟨t,ht⟩:=Finset.card_eq_one.mp hcardX
  have htX:t∈W.solids X:=Finset.mem_of_mem_erase (by rw [ht]; simp)
  have hzt:z≠t:=by
   intro he
   exact Finset.disjoint_left.mp (W.z35 hXY.symm) hzY (he ▸ htX)
  have hVS:V.solids Y={z,t}:=by rw [hsol,hz,ht]; simp
  have hsum:(∑ e∈V.solids Y,v e)= v z+v t:=by simp [hVS,hzt]
  have hfirstcases:first= z∨first= t:=by simpa [hVS] using! hfirst.1
  have hXsum:W.z3 v X-v a= W.fluid X+v t:=by
   have hh:=Finset.sum_erase_add (W.solids X) v has.1
   rw [ht,Finset.sum_singleton] at hh
   unfold z3
   linarith
  rw [hsum,hfluid]
  rcases hfirstcases with hf | hf
  ·rw [hf]
   linarith [hW.1.z43 Y hY]
  ·rw [hf]
   linarith [hW.1.z43 X hX]
 exact ⟨(z517 (V.solids Y) (V.fluid Y) v τ first
  hfirst (hVW.1.z43 Y hVY) hisolated hother htotal).toWhole⟩
theorem z1208 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hnum:W.z78 v)
  (htwo:∀ c∈W.z0,W.z2 v c=2)
  (hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c)
  (X:C) (a b:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hab:a≠b)
  (route:Id→ C) (γ:C→ ℝ)
  (hr:∀ e∈W.solids X \ {a,b},route e∈W.z0.erase X)
  (hg:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  let V:=W.z11 v X {a,b} route γ
  V.z6 v∧V.z25 v∧V.z78 v∧
  (∀ c∈V.z0,V.z2 v c=2)∧
  (∀ c∈V.z0,W.z3 v c≤ V.z3 v c)∧
  (∀ c∈V.z0,V.z3 v c < 1→
   ∀ τ,W.z20 v c τ→ V.z20 v c τ):=by
 classical
 let V:=W.z11 v X {a,b} route γ
 have hS:({a,b}:Finset Id)⊆W.solids X:=
  Finset.insert_subset ((W.z16 v X a).mp ha).1
   (Finset.singleton_subset_iff.mpr ((W.z16 v X b).mp hb).1)
 have hcard:(W.solids X).card=2:=by rw [← W.z65 v hrep]; exact htwo X hX
 have hSall:W.solids X={a,b}:=(Finset.eq_of_subset_of_card_le hS (by rw [hcard,Finset.card_pair hab])).symm
 have hV:=W.z214 v X {a,b} route γ hW hX hS hr hg hsum
 obtain ⟨hN,hRep,_,hGain,_,_,hProt,_⟩:=W.z424 W v X {a,b}
  route γ hnum hrep hbase (z113.refl W v X) hW hS hg
 have htwoV:∀ c∈V.z0,V.z2 v c=2:=by
  intro c hc
  have hz:W.solids X \ {a,b}=∅:=by rw [hSall,Finset.sdiff_self]
  have hs:V.solids c= W.solids c:=by
   rw [W.z226,W.z186 X {a,b} route γ hc,hz,
    Finset.filter_empty,Finset.union_empty]
   exact Finset.sdiff_eq_self_of_disjoint ((W.z35 (Finset.mem_erase.mp hc).1).mono_right hS)
  unfold z2 pebbles
  rw [hs]
  exact htwo c (Finset.mem_of_mem_erase hc)
 exact ⟨hV,hRep,hN,htwoV,hGain,hProt⟩
theorem z1206 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hnum:W.z78 v)
  (htwo:∀ c∈W.z0,W.z2 v c=2)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (τ:ℝ) (hTail:τ≤ W.z3 v X-v a)
  (hYbase:2*τ≤ W.z3 v Y) (hvb:v b < τ) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z6 v∧V.z25 v∧V.z78 v∧
  (∀ c∈V.z0,V.z2 v c=2)∧
  (∀ c∈V.z0,W.z3 v c≤ V.z3 v c)∧
  (∀ c∈V.z0,V.z3 v c < 1→
   W.z20 v c τ→ V.z20 v c τ):=by
 classical
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=
  Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hV:=W.z189 v X Y {a,b} hW hX hY hXY hS
 have hRep:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) hrep
 have hOther:∀ c∈V.z0,c≠Y→
   V.z3 v c= W.z3 v c∧V.deficits c= W.deficits c:=
  fun c hc hcy => W.z223 v X Y c {a,b} hS hc hcy hW.2
 have hSol:∀ c∈V.z0,c≠Y→ V.solids c= W.solids c:=
  fun c hc hcy => W.z243 v X Y c {a,b} hS hc hcy
 obtain ⟨hVal,hCount⟩:=W.z310 v X Y a b hY hXY ha hb
 change V.z3 v Y=_ at hVal
 change V.z2 v Y+2=_ at hCount
 have hTwo:∀ c∈V.z0,V.z2 v c=2:=by
  intro c hc
  by_cases hcy:c= Y
  ·subst c; rw [htwo X hX,htwo Y hY] at hCount; omega
  ·unfold z2 pebbles
   rw [hSol c hc hcy]
   exact htwo c (Finset.mem_of_mem_erase hc)
 let gain:=W.z3 v X-v a-v b
 have hg:0≤ gain:=by dsimp [gain]; linarith
 have hVal':V.z3 v Y= W.z3 v Y+gain:=by dsimp [gain]; linarith
 have hList:V.deficits Y= z34 (W.deficits Y) (W.z3 v Y+gain):=by
  obtain ⟨_,_,hi,he,_⟩:=W.z400 hXY has.1 hbs.1
  rw [W.z550 v X Y {a,b} hY hXY,hi,he,Finset.sum_singleton]
  have hs:=Finset.sum_erase_add (W.solids X) v has.1
  congr 2
  unfold gain z3
  linarith
 have hGain:∀ c∈V.z0,W.z3 v c≤ V.z3 v c:=by
  intro c hc
  by_cases hcy:c= Y
  ·subst c; linarith
  ·rw [(hOther c hc hcy).1]
 have hN:V.z78 v:=by
  refine ⟨fun c hc => by rw [hTwo c hc],?_,?_,?_⟩
  ·intro c hc hd
   have hdy:W.z3 v c < 1:=(hGain c hc).trans_lt hd
   have hold:=hnum.capacity c (Finset.mem_of_mem_erase hc) hdy
   rw [htwo c (Finset.mem_of_mem_erase hc)] at hold
   rw [hTwo c hc]
   by_cases hcy:c= Y
   ·subst c
    have hl:=z227 (W.deficits Y) (W.z3 v Y) gain (hW.2 Y hY) hg
    rw [hList]
    omega
   ·rw [(hOther c hc hcy).2]; exact hold
  ·intro c hc d hd
   by_cases hcy:c= Y
   ·subst c; rw [hList] at hd
    exact z192 _ _ _ _ (hW.2 Y hY) hg (hnum.entry_lt Y hY) d hd
   ·rw [(hOther c hc hcy).2] at hd
    exact hnum.entry_lt c (Finset.mem_of_mem_erase hc) d hd
  ·intro c hc hp; rw [hTwo c hc] at hp; omega
 have hProt:∀ c∈V.z0,V.z3 v c < 1→
   W.z20 v c τ→ V.z20 v c τ:=by
  intro c hc _ hp
  by_cases hcy:c= Y
  ·subst c
   exact W.z1207 v hW hrep X Y a b hX hY hXY ha hb
    (htwo X hX) (htwo Y hY) τ hTail hYbase hvb
  ·have hfV:V.fluid c= W.fluid c:=by
    change W.fluid c+z21 (W.fluid X) Y c= W.fluid c
    simp [z21,hcy]
   simpa only [z20,hSol c hc hcy,hfV] using! hp
 exact ⟨hV,hRep,hN,hTwo,hGain,hProt⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z890 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hrep:W.z25 v) (hnum:W.z78 v)
  (htwo:∀ c∈W.z0,W.z2 v c=2)
  (hP:(W.z5 v).card=2*A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ) (hτ':τ≤(1/2:ℝ))
  (hprot:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c τ)
  (hmax:z10 W.live.toList v 0 < 1-τ)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z7 v w i nextU∧V.z78 v∧
   V.z25 v∧(∀ c∈V.z0,V.z2 v c=2)∧
   (V.z5 v).card=2*nextA.card∧V.z18 v≤ W.z18 v∧
   z10 V.live.toList v 0≤ z10 W.live.toList v 0∧
   (∀ c∈V.z0,V.z3 v c < 1→ V.z20 v c τ)∧
   (∀ c∈V.z0,z26 (V.z3 v c)≤ z26 (W.z3 v c))∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card:=by
 classical
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have hk2:2≤ A.card:=by
  have hm:=step.selection.z232.1
  have hh:=Finset.card_le_card (show ({step.chosen,i}:Finset ι)⊆A from
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi))
  simpa only [Finset.card_pair hne] using! hh
 obtain ⟨hj,hfailed⟩:=step.selection.z369 hranks (by omega)
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfailed .r1 (Or.inr (Or.inl rfl)))
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,ha0,hbk,hS,⟨cert⟩⟩:=
  W.z425 v step hW.1 (fun e he hp => (hrep e he).mpr hp) hk (by omega) hj hranks
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Y b).mp hbs.1
 have hvb:=W.z442 v w α i U hk hα ho hn hv hf (le_refl A.card)
 have heq:=W.z60 v b hbL.1
 rw [hbk] at heq
 rw [heq] at hvb
 have hTail:=W.z465 v X a τ hW.1 ha ha0 hmax (by
  by_cases hclean:1≤ W.z3 v X
  ·exact Or.inl hclean
  ·exact Or.inr (hprot X hX (lt_of_not_ge hclean)))
 have hbase:∀ c∈W.z0,2*τ≤ W.z3 v c:=by
  intro c hc
  by_cases hclean:1≤ W.z3 v c
  ·linarith
  ·exact W.z345 v c τ (hprot c hc (lt_of_not_ge hclean))
 have hbase':∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=by
  intro c hc; linarith [hbase c hc]
 have hSp:({a,b}:Finset Id)⊆W.z5 v:=
  Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
   (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
 have hmat:W.z49 {a,b}:=W.z236 {a,b} X Y
  (Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1)))
 have finish (route:Id→ C) (γ:C→ ℝ)
   (hV:(W.z11 v X {a,b} route γ).z6 v)
   (hRep:(W.z11 v X {a,b} route γ).z25 v)
   (hN:(W.z11 v X {a,b} route γ).z78 v)
   (hTwo:∀ c∈(W.z11 v X {a,b} route γ).z0,
    (W.z11 v X {a,b} route γ).z2 v c=2)
   (hGain:∀ c∈(W.z11 v X {a,b} route γ).z0,
    W.z3 v c≤(W.z11 v X {a,b} route γ).z3 v c)
   (hProt:∀ c∈(W.z11 v X {a,b} route γ).z0,
    (W.z11 v X {a,b} route γ).z3 v c < 1→
    W.z20 v c τ→ (W.z11 v X {a,b} route γ).z20 v c τ) :
   let V:=W.z11 v X {a,b} route γ
   V.z6 v∧V.z7 v w i nextU∧V.z78 v∧
   V.z25 v∧(∀ c∈V.z0,V.z2 v c=2)∧
   (V.z5 v).card=2*nextA.card∧V.z18 v≤ W.z18 v∧
   z10 V.live.toList v 0≤ z10 W.live.toList v 0∧
   (∀ c∈V.z0,V.z3 v c < 1→ V.z20 v c τ)∧
   (∀ c∈V.z0,z26 (V.z3 v c)≤ z26 (W.z3 v c))∧
   V.live= W.live \ {a,b}∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card:=by
  let V:=W.z11 v X {a,b} route γ
  have hactive:=step.z46
  refine ⟨hV,W.z117 v X {a,b} route γ step i ho hn hv cert,hN,hRep,hTwo,?_,
   W.z146 V v v Finset.sdiff_subset (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_,?_,?_,
   rfl,W.z119 v X {a,b} route γ hmat,rfl,?_⟩
  ·rw [W.z246 V v {a,b} rfl,Finset.card_sdiff_of_subset hSp,Finset.card_pair hab,hP]
   omega
  ·change z10 (W.live \ {a,b}).toList v 0≤_
   rw [z89]
   exact z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0
  ·intro c hc hd
   exact hProt c hc hd (hprot c (Finset.mem_of_mem_erase hc) ((hGain c hc).trans_lt hd))
  ·intro c hc
   unfold z26
   exact max_le_max le_rfl (sub_le_sub_left (hGain c hc) 1)
  ·have hh:=W.z273 v X {a,b} route γ hX
   omega
 dsimp only
 rw [hS]
 refine ⟨X,hX,?_⟩
 by_cases hXY:X= Y
 ·subst Y
  obtain ⟨route,γ,hr,hg,hsum⟩:=W.z234 v X hW.1 hX (by omega)
  obtain ⟨hV,hRep,hN,hTwo,hGain,hProt⟩:=W.z1208 v hW hrep hnum htwo hbase'
   X a b hX ha hb hab route γ (fun e _ => hr e) (fun c _ => hg c) hsum
  exact ⟨route,γ,finish route γ hV hRep hN hTwo hGain (fun c hc hd hp => hProt c hc hd τ hp)⟩
 ·obtain ⟨hV,hRep,hN,hTwo,hGain,hProt⟩:=W.z1206 v hW hrep hnum htwo
   X Y a b hX hY hXY ha hb τ hTail (hbase Y hY) (by linarith)
  exact ⟨fun _ => Y,z21 (W.fluid X) Y,finish _ _ hV hRep hN hTwo hGain hProt⟩
theorem z177.z370 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z177 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z177 v nextA.card∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card:=by
 obtain ⟨X,hX,route,γ,hV,hValid,hN,hRep,hTwo,hP,hWater,hMax,hProt,_,hLive,hReg,hCont,hCard⟩:=
  W.z890 v step i hi hne hα ho hn hW h.representation h.numerical h.two_count
   h.pebbles_eq hc hv (4/9) le_rfl (by norm_num) h.protection
   (by convert h.largest_lt using 1; norm_num) hranks
 exact ⟨X,hX,route,γ,hV,⟨hP,hTwo,hRep,hN,hWater.trans_lt h.water_lt,hProt,hMax.trans_lt h.largest_lt⟩,
  hValid,hLive,hReg,hCont,hCard⟩
theorem z178.z370 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z178 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z178 v nextA.card frozen∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card:=by
 have hτ:=z107 frozen h.gamma_ge
 obtain ⟨X,hX,route,γ,hV,hValid,hN,hRep,hTwo,hP,hWater,hMax,hProt,hDef,hLive,hReg,hCont,hCard⟩:=
  W.z890 v step i hi hne hα ho hn hW h.representation h.numerical h.two_count
   h.pebbles_eq hc hv (z42 frozen) hτ.1 (by linarith [hτ.2.1]) h.protection h.largest_lt hranks
 refine ⟨X,hX,route,γ,hV,?_,hValid,hLive,hReg,hCont,hCard⟩
 refine ⟨h.gamma_ge,hP,hTwo,hRep,hN,hWater.trans_lt h.water_lt,hProt,hMax.trans_lt h.largest_lt,?_,?_⟩
 ·intro c hc _
  have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hCont ▸ hc)
  exact (hDef c hc).trans (h.two_deficit c hcW (h.two_count c hcW))
 ·intro c hc hp
  have hh:=hTwo c hc
  omega
theorem z177.z458
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r1) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z177 v k) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z177 v (k-1)∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   ∃ hlen:z31.r1.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r1.level+1)→ Fin (z31.r1.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r1.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r1.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 have hpfx:=W.z836 v (by omega) h.pebbles_eq.ge
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,_,hProt,_⟩:=
  W.z379 v hk hcard .r1 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r1.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r1.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_eq
  omega
 have hpeq:(Q.z5 v).card=2*(k-1):=by
  have hh:=h.pebbles_eq
  omega
 have hCardExplicit:Q.z0.card+1= k:=hcardQ
 have htwo:∀ c∈Q.z0,Q.z2 v c=2:=
  Q.z172 v hQ.1 hRep (by omega) hN.min_two
 have htype:Q.z177 v (k-1):=by
  refine ⟨hpeq,htwo,hRep,hN,hWater.trans_lt h.water_lt,?_,?_⟩
  ·intro c hc hd
   have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   exact hProt c hc hd (4/9) (h.protection c hcW ((hGain c hc).trans_lt hd))
  ·rw [hL,z89]
   exact (z91 W.live.toList v (fun e => !decide
    (e∈(z22 (z4 v W.live.toList) (z12 k .r1)).toFinset))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z178.z458
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {frozen:ℝ}
  (hk:2≤ k) (hcard:W.z0.card= k)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k .r1) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (h:W.z178 v k frozen) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z178 v (k-1) frozen∧
   Q.z0.card+1= k∧Q.registry= W.registry∧
   Q.live= W.live \ (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   ∃ hlen:z31.r1.level*k+1≤(z4 v W.live.toList).length,
    ∃ X∈W.z0,
    ∃ q:Fin (z31.r1.level+1)→ Fin (z31.r1.level*k+1),
    ∃ route:Id→ C,∃ γ:C→ ℝ,
     StrictMono q∧
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)=
      (W.z81 v X (z75 (z4 v W.live.toList)
       z31.r1.level k (by omega) hlen q)).fluid X∧
     Q=(W.z81 v X (z75 (z4 v W.live.toList)
      z31.r1.level k (by omega) hlen q)).z11 v X
       (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ:=by
 classical
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v) c hc
 have hpfx:=W.z836 v (by omega) h.pebbles_eq.ge
 obtain ⟨hlen,X,hX,q,hm,_,route,γ,hroute,hγ,hsum,hQ,hQV,hN,hRep,hWater,hL,hC,hcardQ,hReg,hP,hGain,hSame,hProt,hDef⟩:=
  W.z379 v hk hcard .r1 step hranks i ho hn hW hvalid
   h.numerical h.representation hbase hpfx
 let Q:=(W.z81 v X (z75 (z4 v W.live.toList)
  z31.r1.level k (by omega) hlen q)).z11 v X
   (z22 (z4 v W.live.toList) (z12 k .r1)).toFinset route γ
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  change (Q.z5 v).card=(W.z5 v).card-z31.r1.level-1 at hP
  simp only [z31.level] at hP
  have hh:=h.pebbles_eq
  omega
 have hpeq:(Q.z5 v).card=2*(k-1):=by
  have hh:=h.pebbles_eq
  omega
 have hCardExplicit:Q.z0.card+1= k:=hcardQ
 have htwo:∀ c∈Q.z0,Q.z2 v c=2:=
  Q.z172 v hQ.1 hRep (by omega) hN.min_two
 have htype:Q.z178 v (k-1) frozen:=by
  refine ⟨h.gamma_ge,hpeq,htwo,hRep,hN,hWater.trans_lt h.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
   exact hProt c hc hd (z42 frozen) (h.protection c hcW ((hGain c hc).trans_lt hd))
  ·rw [hL,z89]
   exact (z91 W.live.toList v (fun e => !decide
    (e∈(z22 (z4 v W.live.toList) (z12 k .r1)).toFinset))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·intro c hc hpc
   by_cases hd:Q.z3 v c < 1
   ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
    have hpW:W.z2 v c=2:=(hSame c hc hd).symm.trans hpc
    exact (hDef c hc).trans (h.two_deficit c hcW hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
  ·intro c hc hpc
   by_cases hd:Q.z3 v c < 1
   ·have hcW:c∈W.z0:=Finset.mem_of_mem_erase (hC ▸ hc)
    have hpW:W.z2 v c=3:=(hSame c hc hd).symm.trans hpc
    exact (hDef c hc).trans (h.three_deficit c hcW hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    have hh:=(z107 frozen h.gamma_ge).2.2.1
    linarith
 exact ⟨Q,hQ,hQV,htype,hcardQ,hReg,hL,hPexact,hlen,X,hX,q,route,γ,hm,hroute,hγ,hsum,rfl⟩
theorem z15.z634 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .equalityDeficit)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hsmall:(∃ j,step.ranks= z23 j)∨step.ranks= z12 A.card .r1) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card .equalityDeficit∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk2:=step.z67 hi he
 have hnext:=step.z46
 change W.z177 v A.card at h
 rcases hsmall with ⟨j,hr⟩ | hr
 ·obtain ⟨X,hX,route,γ,hQ,ht,hValid,hLive,hReg,_,hCard⟩:=
   h.z370 W v step i hi he hα ho hn hW hc hv hr
  refine Or.inr ⟨_,hQ,hValid,ht,hCard,hReg,?_,?_⟩
  ·rw [hLive]; exact Finset.sdiff_subset
  ·have hh:=ht.pebbles_eq
   have hhp:=h.pebbles_eq
   omega
 ·obtain ⟨Q,hQ,hValid,ht,hCard,hReg,hLive,hP,_⟩:=
   h.z458 W v hk2 hc step hr i ho hn hW hv
  have hidx:A.card-1= nextA.card:=by omega
  refine Or.inr ⟨Q,hQ,hValid,hidx ▸ ht,by omega,hReg,?_,hP⟩
  rw [hLive]; exact Finset.sdiff_subset
theorem z15.z635 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.equalityCleanOrigin frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hsmall:(∃ j,step.ranks= z23 j)∨step.ranks= z12 A.card .r1) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card (.equalityCleanOrigin frozen)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk2:=step.z67 hi he
 have hnext:=step.z46
 change W.z178 v A.card frozen at h
 rcases hsmall with ⟨j,hr⟩ | hr
 ·obtain ⟨X,hX,route,γ,hQ,ht,hValid,hLive,hReg,_,hCard⟩:=
   h.z370 W v step i hi he hα ho hn hW hc hv hr
  refine Or.inr ⟨_,hQ,hValid,ht,hCard,hReg,?_,?_⟩
  ·rw [hLive]; exact Finset.sdiff_subset
  ·have hh:=ht.pebbles_eq
   have hhp:=h.pebbles_eq
   omega
 ·obtain ⟨Q,hQ,hValid,ht,hCard,hReg,hLive,hP,_⟩:=
   h.z458 W v hk2 hc step hr i ho hn hW hv
  have hidx:A.card-1= nextA.card:=by omega
  refine Or.inr ⟨Q,hQ,hValid,hidx ▸ ht,by omega,hReg,?_,hP⟩
  rw [hLive]; exact Finset.sdiff_subset
theorem z142.z1626 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z142 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hsmall:(∃ j,step.ranks= z23 j)∨step.ranks= z12 A.card .r1) :
  ∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z142 v nextA.card∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   (∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 have hk2:=step.z67 hi hne
 have hmin:∀ c∈W.z0,2≤ W.z2 v c:=fun c hc => (h.two_count c hc).ge
 have hp:2*A.card≤(W.z5 v).card:=h.pebbles_eq.ge
 have finish (Q:z1 Id C) (hQ:Q.z6 v)
   (hRep:Q.z25 v) (hClean:Q.Clean v)
   (hMin:∀ c∈Q.z0,2≤ Q.z2 v c)
   (hCard:Q.z0.card= nextA.card)
   (hP:(Q.z5 v).card+2=(W.z5 v).card)
   (hWater:Q.z18 v≤ W.z18 v)
   (hMax:z10 Q.live.toList v 0≤ z10 W.live.toList v 0) :
   Q.z142 v nextA.card:=by
  have hnext:=step.z46
  have heq:(Q.z5 v).card=2*nextA.card:=by have hh:=h.pebbles_eq; omega
  exact ⟨heq,Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hMin,
   hRep,hClean,hMax.trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
 rcases hsmall with ⟨j,hr⟩ | hr
 ·obtain ⟨X,hX,route,γ,_,_,_,hQ,hQv,hRep,hClean,hMin,hL,hReg,_,hCard,hP,hWater,hMax,hNil⟩:=
   W.z834 v step i hi hne hα ho hn hW h.representation
    h.clean hmin hp h.largest_lt hc hv hr
  let Q:=W.z11 v X
   (z22 (z4 v W.live.toList) (z23 A.card)).toFinset route γ
  exact ⟨Q,hQ,hQv,finish Q hQ hRep hClean hMin hCard hP hWater (hMax 0),
   hCard,hReg,Finset.sdiff_subset,hP,hNil⟩
 ·obtain ⟨Q,hQ,hQv,hRep,hClean,hMin,hWater,hMax,hCard,hReg,hL,hP,_⟩:=
   W.z591 v hk2 hc step hr i ho hn hW hv h.representation
    h.clean hmin hp
  have hnext:=step.z46
  have hct:Q.z0.card= nextA.card:=by omega
  refine ⟨Q,hQ,hQv,finish Q hQ hRep hClean hMin hct hP hWater (hMax 0),hct,hReg,?_,hP,
   fun c hcc => Q.z233 v hQ.2 hClean hcc⟩
  rw [hL]; exact Finset.sdiff_subset
theorem z15.z633 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .equalityClean)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hsmall:(∃ j,step.ranks= z23 j)∨step.ranks= z12 A.card .r1) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card .equalityClean∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   (∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 ·exact Or.inr (h.z1626 W v step i hi he hα ho hn hW hc hv hsmall)
theorem z15.z736 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks= z12 A.card rule)
  {mode:z40}
  (hm:mode=.equalityDeficit∨(∃ frozen,mode=.equalityCleanOrigin frozen)∨mode=.equalityClean)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨
   let P:=W.z52 (2*A.card+1)
   let u:=z30 v
   ∃ Q:z1 (Id ⊕ₗ ℕ) C,
    Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
    Q.z0.card= nextA.card∧Q.live⊆P.live∧
    (Q.z5 u).card+2=(W.z5 v).card∧
    (Q.registry= P.registry∨∃ e∈P.registry,
     (z4 u P.live.toList)[2*A.card]?= some e∧Q.registry= P.registry \ {e}):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 apply Or.inr
 let P:=W.z52 (2*A.card+1)
 let u:=z30 v
 have hPW:P.z6 u:=W.z701 v _ hW
 have hPV:P.z7 u w i U:=W.z572 v _ hW.1.value_nonneg hv
 have hPC:P.z0.card= A.card:=hc
 have hPP:(P.z5 u).card=(W.z5 v).card:=W.z386 v _
 have hpeq:(W.z5 v).card=2*A.card:=by
  rcases hm with rfl | ⟨frozen,rfl⟩ | rfl <;> exact h.pebbles_eq
 by_cases hR2:step.ranks= z12 A.card .r2
 ·obtain hret:=h.z929 W v step i hi hα ho hn hm hW hc hv hR2
  rcases hret with hret | ⟨Q,hQ,hQV,hType,hCard,hLive,hReg,_⟩
  ·exact (he hret).elim
  refine ⟨Q,hQ,hQV,hType,hCard,?_,?_,Or.inr hReg⟩
  ·rw [hLive]; exact Finset.sdiff_subset
  ·have hnext:=step.z46
   have hqeq:(Q.z5 u).card=2*nextA.card:=by
    rcases hm with rfl | ⟨frozen,rfl⟩ | rfl <;> exact hType.pebbles_eq
   change (Q.z5 u).card+2=(W.z5 v).card
   omega
 ·have hsmall:(∃ j,step.ranks= z23 j)∨step.ranks= z12 A.card .r1:=by
   cases rule with
   | r0 => exact (step.z464 history A.card hranks).elim
   | r1 => exact Or.inr hranks
   | r2 => exact (hR2 hranks).elim
   | r3 => exact (hrule rfl).elim
  rcases hm with rfl | ⟨frozen,rfl⟩ | rfl
  ·have ht:P.z177 u A.card:=h.z52 W v _ hW.1.value_nonneg
   obtain hh:=z15.z634 P u step i hi hα ho hn hPW ht hPC hPV hsmall
   rcases hh with hh | ⟨Q,hQ,hQV,hType,hCard,hReg,hLive,hP⟩
   ·exact (he hh).elim
   exact ⟨Q,hQ,hQV,hType,hCard,hLive,hPP ▸ hP,Or.inl hReg⟩
  ·have ht:P.z178 u A.card frozen:=h.z52 W v _ hW.1.value_nonneg
   obtain hh:=z15.z635 P u step i hi hα ho hn hPW ht hPC hPV hsmall
   rcases hh with hh | ⟨Q,hQ,hQV,hType,hCard,hReg,hLive,hP⟩
   ·exact (he hh).elim
   exact ⟨Q,hQ,hQV,hType,hCard,hLive,hPP ▸ hP,Or.inl hReg⟩
  ·have ht:P.z142 u A.card:=h.z52 W v _ hW.1.value_nonneg
   obtain hh:=z15.z633 P u step i hi hα ho hn hPW ht hPC hPV hsmall
   rcases hh with hh | ⟨Q,hQ,hQV,hType,hCard,hReg,hLive,hP,_⟩
   ·exact (he hh).elim
   exact ⟨Q,hQ,hQV,hType,hCard,hLive,hPP ▸ hP,Or.inl hReg⟩
def z1100 (old next:z40):Prop:=
 match old with
 | .deficitOrigin => next=.deficitOrigin∨next=.equalityDeficit
 | .cleanOrigin γ => next=.cleanOrigin γ∨next=.equalityCleanOrigin γ
 | .critical γ => next=.critical γ∨next=.cleanOrigin γ
 | .cleanIce => next=.cleanIce∨next=.pending∨next=.equalityClean
 | .z59 => next=.z59∨next=.equalityClean
 | .pending => next=.pending∨next=.equalityClean
 | .equalityDeficit => next=.equalityDeficit
 | .equalityCleanOrigin γ => next=.equalityCleanOrigin γ
 | .equalityClean => next=.equalityClean
theorem z15.z1049 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (rule:z31) (hrule:rule≠.r3)
  (hranks:step.ranks=z12 A.card rule)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀g∈U,0≤w.weight i g) (history:z116 w α A U)
  {mode:z40} (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) :
  step.chosen=i∨
   (∃ (Q:z1 Id C) (u:Id→ ℝ) (nextMode:z40),
    z1100 mode nextMode∧
    Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card nextMode∧
    Q.z0.card=nextA.card∧Q.live⊆W.live∧(∀e,u e≤v e)∧
    ((Q.z5 u).card+2=(W.z5 v).card∨
     (Q.z5 u).card+3=(W.z5 v).card))∨
   (let P:=W.z52 (2*A.card+1)
    let u:=z30 v
    ∃ Q:z1 (Id ⊕ₗ ℕ) C,
    z1100 mode mode∧
    Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
    Q.z0.card=nextA.card∧Q.live⊆P.live∧
    (Q.z5 u).card+2=(W.z5 v).card∧
    (Q.registry=P.registry∨∃e∈P.registry,
     (z4 u P.live.toList)[2*A.card]?=some e∧Q.registry=P.registry\{e})):=by
 classical
 have hlevels:rule.level+1=2∨rule.level+1=3:=by
  cases rule with
  | r0 => exact (step.z464 history A.card hranks).elim
  | r1 => exact Or.inl rfl
  | r2 => exact Or.inr rfl
  | r3 => exact (hrule rfl).elim
 have count {n:ℕ} (hh:n+(rule.level+1)=(W.z5 v).card) :
   n+2=(W.z5 v).card∨n+3=(W.z5 v).card:=by
  rcases hlevels with hl | hl
  ·exact Or.inl (hl ▸ hh)
  ·exact Or.inr (hl ▸ hh)
 cases mode with
 | deficitOrigin =>
  obtain he | ⟨Q,nm,hm,hQ,hQV,ht,hcQ,hreg,hl,hP⟩:=
   h.z1276 W v step rule hrule hranks i hi ho hn history hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,v,nm,hm,hQ,hQV,ht,hcQ,hl,fun _ => le_rfl,count hP⟩)
 | cleanOrigin γ =>
  obtain he | ⟨Q,nm,hm,hQ,hQV,ht,hcQ,hreg,hl,hP⟩:=
   h.z1201 W v step rule hrule hranks i hi ho hn history hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,v,nm,hm,hQ,hQV,ht,hcQ,hl,fun _ => le_rfl,count hP⟩)
 | critical γ =>
  obtain he | ⟨Q,u,nm,hm,hQ,hQV,ht,hcQ,hl,hP,hdec⟩:=
   h.z725 W v step rule hrule hranks i hi ho hn hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,u,nm,hm,hQ,hQV,ht,hcQ,hl,hdec,count hP⟩)
 | cleanIce =>
  obtain he | ⟨Q,nm,hm,hQ,hQV,ht,hcQ,hreg,hl,hP,hnil,hdel⟩:=
   h.z1199 W v step rule hrule hranks i hi ho hn history hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,v,nm,hm,hQ,hQV,ht,hcQ,hl,fun _ => le_rfl,count hP⟩)
 | z59 =>
  obtain he | ⟨Q,nm,hm,hQ,hQV,ht,hcQ,hreg,hl,hP⟩:=
   h.z889 W v step i hi ho hn history rule hrule hranks (Or.inl rfl) hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,v,nm,hm,hQ,hQV,ht,hcQ,hl,fun _ => le_rfl,hP⟩)
 | pending =>
  obtain he | ⟨Q,nm,hm,hQ,hQV,ht,hcQ,hreg,hl,hP⟩:=
   h.z889 W v step i hi ho hn history rule hrule hranks (Or.inr rfl) hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inl ⟨Q,v,nm,hm,hQ,hQV,ht,hcQ,hl,fun _ => le_rfl,hP⟩)
 | equalityDeficit =>
  obtain he | ⟨Q,hQ,hQV,ht,hcQ,hl,hP,hreg⟩:=
   h.z736 W v step i hi hα ho hn history rule hrule hranks
    (Or.inl rfl) hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inr ⟨Q,rfl,hQ,hQV,ht,hcQ,hl,hP,hreg⟩)
 | equalityCleanOrigin γ =>
  obtain he | ⟨Q,hQ,hQV,ht,hcQ,hl,hP,hreg⟩:=
   h.z736 W v step i hi hα ho hn history rule hrule hranks
    (Or.inr (Or.inl ⟨γ,rfl⟩)) hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inr ⟨Q,rfl,hQ,hQV,ht,hcQ,hl,hP,hreg⟩)
 | equalityClean =>
  obtain he | ⟨Q,hQ,hQV,ht,hcQ,hl,hP,hreg⟩:=
   h.z736 W v step i hi hα ho hn history rule hrule hranks
    (Or.inr (Or.inr rfl)) hW hc hv
  ·exact Or.inl he
  ·exact Or.inr (Or.inr ⟨Q,rfl,hQ,hQV,ht,hcQ,hl,hP,hreg⟩)
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z286 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (W:z1 Id C) (value:Id→ ℝ) (mode:z1.z40),
   W.z6 value∧W.z7 value w i U∧W.z0.card=A.card∧
   W.z15 value A.card mode
end MM
end
namespace MM
open Finset
variable {n m:ℕ}
lemma choices (w:z9 (Fin n) (Fin m)) (A:Finset (Fin n))
  (U:Finset (Fin m)) (a:Fin n) (r:List ℕ) :
  (rankedMoves n m w.weight A U).choose a r↔
  z93 w (fun _ => 1) A U (.allocate a r):=by
 rw [(rankedMoves n m w.weight A U).choose_spec,z174]
 let O:=fun i p => z36 w (fun _ => 1) i (z22 (z17 U) p)
 let F:=z41 A.toList (z17 U) (z36 w (fun _ => 1))
 let k:=A.toList.length
 let p:=z23 k
 let q:=z109 k
 let b:=bagRanks k
 let t:=z99 k
 let x:=z12 k .r0
 let y:=z12 k .r1
 let z:=z12 k .r2
 let u:=z12 k .r3
 conv_lhs => rw [← mul_one (7/9:ℝ)]
 change (a∈A.toList∧O a r∧
    ((F p∧(r= x∨(¬F x∧r= y)∨(¬F x∧¬F y∧r= z)))∨
    (F p∧¬F x∧¬F y∧¬F z∧∃ h,k≤ h∧r=[0,h]∧∀ j,h < j→ ¬F [0,j])∨
    (¬F p∧F q∧r= z)∨
    (¬F p∧F q∧¬F z∧∃ h,k≤ h∧r= t h∧∀ j,h < j→ ¬F (t j))∨
    (¬F p∧¬F q∧r= u)∨
    (¬F p∧¬F q∧¬F u∧∃ h,h≤(z17 U).length-3*k∧r= b h∧∀ j,j < h→ ¬F (b j))))↔ _
 constructor
 ·rintro ⟨ha,hr,H⟩
  rcases H with ⟨hp,h⟩|⟨hp,hx,hy,hz,j,hj,rfl,hbig⟩|⟨hp,hq,rfl⟩|⟨hp,hq,hz,j,hj,rfl,hbig⟩|⟨hp,hq,rfl⟩|⟨hp,hq,hu,j,hj,rfl,hbig⟩
  ·rcases h with rfl|⟨hx,rfl⟩|⟨hx,hy,rfl⟩
   ·exact .pairReduction .r0 a hp (Or.inl rfl) (by simp) (by simp) ha hr
   ·exact .pairReduction .r1 a hp (Or.inr (Or.inl rfl)) (fun _ => hx) (by simp) ha hr
   ·exact .pairReduction .r2 a hp (Or.inr (Or.inr rfl)) (fun _ => hx) (fun _ => hy) ha hr
  ·refine .pairOrdinary j a hp ?_ ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
   rintro _ (rfl|rfl|rfl)
   ·exact hx
   ·exact hy
   ·exact hz
  ·exact .tripleReduction a hp hq ha hr
  ·exact .tripleOrdinary j a hp hq hz ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
  ·exact .bagReduction a hp hq ha hr
  ·exact .bagOrdinary j a hp hq hu ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
 ·intro h
  cases h with
  | pairReduction rule _ hp allowed hx hy ha hr =>
   refine ⟨ha,hr,Or.inl ⟨hp,?_⟩⟩
   rcases allowed with rfl|rfl|rfl
   ·exact Or.inl rfl
   ·exact Or.inr (Or.inl ⟨hx (by decide),rfl⟩)
   ·exact Or.inr (Or.inr ⟨hx (by decide),hy rfl,rfl⟩)
  | pairOrdinary j _ hp h hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inl ⟨hp,h .r0 (by simp),h .r1 (by simp),h .r2 (by simp),j,hj.1,rfl,hj.2.2⟩)⟩
  | tripleReduction _ hp hq ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inl ⟨hp,hq,rfl⟩))⟩
  | tripleOrdinary j _ hp hq hz hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hq,hz,j,hj.1,rfl,hj.2.2⟩)))⟩
  | bagReduction _ hp hq ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hq,rfl⟩))))⟩
  | bagOrdinary j _ hp hq hu hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp,hq,hu,j,hj.1,rfl,hj.2.2⟩))))⟩
end MM
namespace MM.z1
open Finset
variable [G₀:z1154] {Id C:Type} [LinearOrder Id] [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ)
lemma flatProtection (c:C) (τ:ℝ) :
  W.z20 v c τ↔
  ∃ (s:Finset Id) (x y:ℝ),s⊆W.solids c∧0≤ x∧0≤ y∧x+y= W.fluid c∧
   τ≤ x+∑ e∈s,v e∧τ≤ y+∑ e∈W.solids c \ s,v e∧
   ∀ a,z44 (W.solids c) v a→
    a∈s∧∀ e∈W.solids c,IsPebble v e→ e≠a→ e∉s:=by
 constructor
 ·rintro ⟨⟨s,hs,x,y,hx,hy,hxy,ha,hb,hc⟩⟩
  exact ⟨s,x,y,hs,hx,hy,hxy,ha,hb,hc⟩
 ·rintro ⟨s,x,y,hs,hx,hy,hxy,ha,hb,hc⟩
  exact ⟨⟨s,hs,x,y,hx,hy,hxy,ha,hb,hc⟩⟩
lemma flatMaterialWellFormed:W.z28 v↔
 (∀ e∈W.live,0≤ v e)∧
 (∀ e∈W.live,∀ c,W.location e= some c→ c∈W.z0)∧
 (∀ c∈W.z0,0≤ W.fluid c)∧
 ((∑ c∈W.z0,W.fluid c)=∑ e∈W.registry,v e):=by
 constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,h1,h2,h3⟩
lemma flatRegularCore:W.RegularCore v↔
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (W.z25 v):=by
 constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨h0,h1⟩
lemma flatSmallWater:W.z433 v↔
 (W.RegularCore v)∧
 (W.z18 v < 1/9)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (∀ c∈W.z0,∀ a∈W.deficits c,a < (2/27:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4⟩ <;> exact ⟨h0,h1,h2,h3,h4⟩
lemma flatMediumWater:W.z260 v↔
 (W.RegularCore v)∧
 (W.z18 v < 4/27)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=2∨W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatCleanFluid:W.z598 v↔
 (W.RegularCore v)∧
 (W.Clean v)∧
 (W.z18 v < 2/9):=by
 constructor <;> rintro ⟨h0,h1,h2⟩ <;> exact ⟨h0,h1,h2⟩
lemma flatPreCritical (k:ℕ):W.PreCritical v k↔
 (3*k≤(W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 ((W.liveIce v).Nonempty)∧
 (W.z56 v)∧
 (W.IceSolid v)∧
 (∀ c∈W.z0,(W.ice v c).card≤1)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatCritical (k:ℕ):W.Critical v k↔
 (W.PreCritical v k)∧
 (z10 W.live.toList v 0 < (1/3:ℝ))∧
 (∀ c∈W.z0,(W.ice v c).Nonempty→ W.z2 v c=3):=by
 constructor <;> rintro ⟨h0,h1,h2⟩ <;> exact ⟨h0,h1,h2⟩
lemma flatInitialAccounting (k:ℕ):W.z57 v k↔
 (W.z49 W.live)∧
 (W.z171 v)∧
 (∀ c∈W.z0,W.z3 v c < 1→ ((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (W.z176 v→ k≤(W.z5 v).card)∧
 (W.z176 v→ ∃ q,W.z355 v q∧∀ c∈W.z0,∀ δ∈W.deficits c,δ < v q - (2/9+W.z18 v))∧
 (∀ c∈W.z0,∀ δ∈W.deficits c,δ < 1/6 - W.z18 v):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoNumerical:W.z78 v↔
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (∀ c∈W.z0,∀ e∈W.deficits c,e < (2/27:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤(1/18:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,h1,h2,h3⟩
lemma flatStageTwoCriticalCore (k:ℕ) (γ:ℝ):W.StageTwoCriticalCore v k γ↔
 ((2/9:ℝ)≤γ)∧
 (3*k≤(W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (W.z56 v)∧
 (W.IceSolid v)∧
 (W.z48 v)∧
 (∀ c∈W.z0,(W.ice v c).card≤1)∧
 (∀ c∈W.z0,W.z2 v c=2→ ∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
 (∀ c∈W.z0,W.z2 v c=3→ ∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
 (∀ c∈W.z0,W.z2 v c=2→ 1≤ W.z3 v c)∧
 (∀ c∈W.z0,4≤ W.z2 v c→ 1≤ W.z3 v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length=1)∧
 (∀ c∈W.z0,W.z3 v c < 1→ z26 (W.z3 v c)≤ min (z187 γ) (1/27))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (W.z151 v k γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
lemma flatStageTwoD1 (k:ℕ):W.z45 v k↔
 (W.z25 v)∧
 (2*k < (W.z5 v).card)∧
 (W.z78 v)∧
 (W.z18 v < (1/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (z10 W.live.toList v 0 < (5/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoD2 (k:ℕ) (γ:ℝ):W.z32 v k γ↔
 ((2/9:ℝ)≤γ)∧
 (W.z25 v)∧
 (2*k < (W.z5 v).card)∧
 (W.z78 v)∧
 (W.z18 v < (4/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ)∧
 (W.z151 v k γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatStageTwoI (k:ℕ) (γ:ℝ):W.z39 v k γ↔
 (W.StageTwoCriticalCore v k γ)∧
 ((W.liveIce v).Nonempty):=by
 constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨h0,h1⟩
lemma flatStageTwoC (k:ℕ):W.z108 v k↔
 (W.z56 v)∧
 (W.IceSolid v)∧
 (W.z48 v)∧
 (∀ c∈W.z0,1≤ W.z3 v c)∧
 (2*k < (W.z5 v).card)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 ((W.liveIce v).Nonempty):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoF (k:ℕ):W.z62 v k↔
 (W.z25 v)∧
 (∀ c∈W.z0,1≤ W.z3 v c)∧
 (2*k < (W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (z10 W.live.toList v 0 < (13/27:ℝ))∧
 (W.z18 v < (2/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoPending (k:ℕ):W.z132 v k↔
 (W.z25 v)∧
 (W.Clean v)∧
 (2*k < (W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 (W.z18 v < (4/27:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoEqualityD1 (k:ℕ):W.z177 v k↔
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.z78 v)∧
 (W.z18 v < (1/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (z10 W.live.toList v 0 < (5/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoEqualityD2 (k:ℕ) (γ:ℝ):W.z178 v k γ↔
 ((2/9:ℝ)≤γ)∧
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.z78 v)∧
 (W.z18 v < (4/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatStageTwoEqualityClean (k:ℕ):W.z142 v k↔
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.Clean v)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 (W.z18 v < (2/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
set_option maxHeartbeats 2400000 in
lemma flatAll (j k:ℕ) (γ:ℝ) :
  (physicalClasses G₀.eps v W.z0 W.live W.location W.fluid W.deficits).choose j k γ↔
  ((j=0∧(W.z6 v))∨
   (j=1∧(W.z57 v k))∨
   (j=2∧(W.z45 v k))∨
   (j=3∧(W.z32 v k γ))∨
   (j=4∧(W.z39 v k γ))∨
   (j=5∧(W.z108 v k))∨
   (j=6∧(W.z62 v k))∨
   (j=7∧(W.z132 v k))∨
   (j=8∧(W.z177 v k))∨
   (j=9∧(W.z178 v k γ))∨
   (j=10∧(W.z142 v k))∨
   (j=11∧(W.Critical v k))∨
   (j=12∧(W.z433 v))∨
   (j=13∧(W.z260 v))∨
   (j=14∧(W.z598 v))∨
   (j=15∧(W.PreCritical v k))∨
   (j=16∧(W.Clean v))∨
   (j=17∧(W.z56 v))∨
   (j=18∧(W.WLC v))∨
   (j=19∧(3*k≤(W.z5 v).card))∨
   (j=20∧(z10 W.live.toList v 0 < 1/3))∨
   (j=21∧((W.z5 v).card≤3*k))∨
   (j=22∧(z10 W.live.toList v 0≤1/3))):=by
 rw [(physicalClasses _ _ _ _ _ _ _).choose_spec]
 conv_rhs => simp only [z6,flatProtection,flatMaterialWellFormed,flatRegularCore,flatSmallWater,flatMediumWater,flatCleanFluid,flatPreCritical,flatCritical,flatInitialAccounting,flatStageTwoNumerical,flatStageTwoCriticalCore,flatStageTwoD1,flatStageTwoD2,flatStageTwoI,flatStageTwoC,flatStageTwoF,flatStageTwoPending,flatStageTwoEqualityD1,flatStageTwoEqualityD2,flatStageTwoEqualityClean]
 dsimp only [z26,z42,z187,ice,liveIce,IsIce]
 apply Iff.of_eq
 congr! <;> first | rfl | (ext; simp [solids])
end MM.z1
namespace MM
open z1
variable [G₀:z1154] {n m:ℕ} (C:Type) [DecidableEq C]
  (w:z9 (Fin n) (Fin m)) (i:Fin n)
  (A:Finset (Fin n)) (U:Finset (Fin m))
noncomputable def marks {Id C:Type} [LinearOrder Id] [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ):=
 (physicalClasses G₀.eps v W.z0 W.live W.location W.fluid W.deficits).choose
lemma profileEq (Q:(ℕ→ ℕ→ ℝ→ Prop)→ Prop) :
  (realizable G₀.eps C A.card (w.weight i) U).choose Q↔
  ∃ (Id:Type) (_:LinearOrder Id) (W:z1 Id C) (v:Id→ ℝ),
   W.z6 v∧W.z0.card= A.card∧W.z7 v w i U∧Q (marks W v):=by
 rw [(realizable _ _ _ _ _).choose_spec]
 have he {Id:Type} [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ) :
   marks W v 0 A.card 0↔ W.z6 v:=by
  rw [marks,flatAll]
  simp
 constructor
 ·rintro ⟨Id,o,v,B,L,x,f,d,hw,hc,hv,hq⟩
  let W:z1 Id C:=⟨B,L,x,f,d⟩
  refine ⟨Id,o,W,v,(he W v).mp hw,hc,?_,hq⟩
  exact hv
 ·rintro ⟨Id,o,W,v,hw,hc,hv,hq⟩
  exact ⟨Id,o,v,W.z0,W.live,W.location,W.fluid,W.deficits,(he W v).mpr hw,hc,hv,hq⟩
lemma denseEq :
  (denseProfiles (w.weight i) U).choose A.card↔ z147.{0} w i A U:=by
 rw [(denseProfiles _ _).choose_spec]
 constructor
 ·rintro ⟨Id,o,v,L,S,f,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
  exact ⟨Id,o,⟨L,S,f⟩,v,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
 ·rintro ⟨Id,o,D,v,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
  exact ⟨Id,o,v,D.live,D.solids,D.fluid,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}
lemma mark2 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 2 k γ↔ W.z45 v k:=by
 rw [marks,flatAll]
 simp
lemma mark3 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 3 k γ↔ W.z32 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark4 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 4 k γ↔ W.z39 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark5 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 5 k γ↔ W.z108 v k:=by
 rw [marks,flatAll]
 simp
lemma mark6 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 6 k γ↔ W.z62 v k:=by
 rw [marks,flatAll]
 simp
lemma mark7 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 7 k γ↔ W.z132 v k:=by
 rw [marks,flatAll]
 simp
lemma mark8 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 8 k γ↔ W.z177 v k:=by
 rw [marks,flatAll]
 simp
lemma mark9 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 9 k γ↔ W.z178 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark10 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 10 k γ↔ W.z142 v k:=by
 rw [marks,flatAll]
 simp
lemma mark22 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 22 k γ↔ z10 W.live.toList v 0≤1/3:=by
 rw [marks,flatAll]
 simp
def stageTags (k:ℕ) (p:ℕ→ ℕ→ ℝ→ Prop):Prop:=
  (p 2 k 0∨(∃ γ,p 3 k γ)∨(∃ γ,p 4 k γ)∨p 5 k 0∨p 6 k 0∨
   p 7 k 0∨p 8 k 0∨(∃ γ,p 9 k γ)∨p 10 k 0)
lemma stageEquiv :
  (realizable G₀.eps C A.card (w.weight i) U).choose (stageTags A.card)↔
   z286.{0} C w i A U:=by
 rw [profileEq C w i A U]
 constructor
 ·rintro ⟨Id,o,W,v,hw,hc,hv,hs⟩
  refine ⟨Id,o,W,v,?_⟩
  simp only [stageTags,mark2,mark3,mark4,mark5,mark6,mark7,mark8,mark9,mark10] at hs
  rcases hs with h | ⟨γ,h⟩ | ⟨γ,h⟩ | h | h | h | h | ⟨γ,h⟩ | h
  ·exact ⟨.deficitOrigin,hw,hv,hc,h⟩
  ·exact ⟨.cleanOrigin γ,hw,hv,hc,h⟩
  ·exact ⟨.critical γ,hw,hv,hc,h⟩
  ·exact ⟨.cleanIce,hw,hv,hc,h⟩
  ·exact ⟨.z59,hw,hv,hc,h⟩
  ·exact ⟨.pending,hw,hv,hc,h⟩
  ·exact ⟨.equalityDeficit,hw,hv,hc,h⟩
  ·exact ⟨.equalityCleanOrigin γ,hw,hv,hc,h⟩
  ·exact ⟨.equalityClean,hw,hv,hc,h⟩
 ·rintro ⟨Id,o,W,v,q,hw,hv,hc,hs⟩
  refine ⟨Id,o,W,v,hw,hc,hv,?_⟩
  simp only [stageTags,mark2,mark3,mark4,mark5,mark6,mark7,mark8,mark9,mark10]
  cases q with
  | deficitOrigin => exact (Or.inl hs)
  | cleanOrigin γ => exact (Or.inr (Or.inl ⟨γ,hs⟩))
  | critical γ => exact (Or.inr (Or.inr (Or.inl ⟨γ,hs⟩)))
  | cleanIce => exact (Or.inr (Or.inr (Or.inr (Or.inl hs))))
  | z59 => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
  | pending => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))))
  | equalityDeficit => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))))
  | equalityCleanOrigin γ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ,hs⟩))))))))
  | equalityClean => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))))
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}
def regime (C:Type) [DecidableEq C] (w:z9 (Fin n) (Fin m))
  (i:Fin n) (A:Finset (Fin n)) (U:Finset (Fin m)) (j:ℕ):Prop:=
 (phases G₀.eps C A.card (w.weight i) U).choose j
lemma beforeEq :
  (phaseTests w.weight A U).choose 0↔ ¬z124 w (fun _ => 1) A U:=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z124,z41,z36,z9.toValuation,
  z23,z109,z22,z17]
lemma historyEq :
  (phaseTests w.weight A U).choose 1↔ z116 w (fun _ => 1) A U:=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z116,z29,z17]
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}

lemma phaseZero :
  regime C w i A U 0↔ z286.{0} C w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (0:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (0:ℕ)≠3 by decide,
  show (0:ℕ)≠4 by decide,show (0:ℕ)≠5 by decide,show (0:ℕ)≠6 by decide,
  false_and,true_and,false_or,or_false]
 exact stageEquiv
lemma phaseTwo :
  regime C w i A U 2↔ z147.{0} w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (2:ℕ)≠3 by decide,
  show (2:ℕ)≠4 by decide,show (2:ℕ)≠5 by decide,show (2:ℕ)≠6 by decide,
  false_and,true_and,false_or,or_false]
 exact denseEq w i A U
lemma pairEq :
  (phaseTests w.weight A U).choose 2↔ z41 A.toList (z17 U)
   (z36 w (fun _ => 1)) (z23 A.card):=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z41,z36,z9.toValuation,z23,z22,z17]
end MM
section
universe u v s
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id:Type u} {C:Type v} {ι:Type s}
 [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z15.caseSmall
  (W:z1 Id C) (value:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (he:step.chosen≠i) (hα:α i=1) (ho:z14 w)
  (hn:∀g∈U,0≤w.weight i g) (history:z116 w α A U)
  {mode:z40} (hW:W.z6 value) (h:W.z15 value A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 value w i U)
  (hbranch:(∃ rule:z31,rule≠.r3∧step.ranks=z12 A.card rule)) :
  z286.{u} C w i nextA nextU:=by
 classical
 have pack {J:Type u} [LinearOrder J] (Q:z1 J C) (x:J→ ℝ)
   (nextMode:z40) (hQ:Q.z6 x) (hQV:Q.z7 x w i nextU)
   (hQC:Q.z0.card=nextA.card) (hQT:Q.z15 x nextA.card nextMode) :
   z286.{u} C w i nextA nextU:=⟨J,inferInstance,Q,x,nextMode,hQ,hQV,hQC,hQT⟩
 obtain ⟨rule,hrule,hranks⟩:=hbranch
 ·rcases h.z1049 W value step rule hrule hranks i hi hα ho hn history hW hc hv with hh | hout
  ·exact (he hh).elim
  ·rcases hout with ⟨Q,x,nm,_,hQ,hQV,hQT,hQC,_,_,_⟩ | ⟨Q,_,hQ,hQV,hQT,hQC,_,_,_⟩
   ·exact (pack Q x nm hQ hQV hQC hQT)
   ·exact (pack Q (z30 value) mode hQ hQV hQC hQT)

end z1
end MM
end

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H1_R1.H1 := by
 intro n m eps he hs x ho hn C dc A U i a r hi ha hm k L V l
 letI inst:z1154:=⟨eps,he,hs⟩
 let w:z9 (Fin n) (Fin m):=⟨x⟩
 have ord:z14 w:=fun i _ _ hij => ho i hij
 have move:=(choices w A U a r).mp hm
 let step:=z1565 (fun _ => ∅) move
 intro X Y
 intro hist br st
 change regime C w i A U 0 at st
 obtain ⟨Id,o,W,v,q,hW,hv,hc,h⟩:=phaseZero.mp st
 have hh:z116 w (fun _ => 1) A U:=historyEq.mp hist
 change regime C w i (A.erase a) V 0
 apply phaseZero.mpr
 apply h.caseSmall W v step i hi ha rfl ord (fun g _ => hn i g) hh hW hc hv
 rcases br with b|b|b
 ·exact ⟨.r0,by decide,b⟩
 ·exact ⟨.r1,by decide,b⟩
 ·exact ⟨.r2,by decide,b⟩

