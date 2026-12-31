import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1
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
theorem z850 {k h:Nat} (hh:0 < h):(z99 k h).Nodup:=by
 simp [z99,List.nodup_cons]
 omega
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
section
variable [LinearOrder Id]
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
theorem z246 (W V:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hV:V.live= W.live \ S) :
  V.z5 v= W.z5 v \ S:=by
 classical
 ext e
 simp [z5,hV,and_assoc,and_comm]
theorem z529 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (hW:W.z28 v)
  (hsolid:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c) :
  (∑ c∈W.z0,W.z2 v c)=(W.z5 v).card:=by
 classical
 have hset:W.z5 v= W.z0.biUnion (W.pebbles v):=by
  ext e
  simp only [z105,Finset.mem_biUnion,z16,z8]
  constructor
  ·rintro ⟨hl,hp⟩
   obtain ⟨c,hc⟩:=hsolid e hl hp
   exact ⟨c,hW.location_mem e hl c hc,⟨hl,hc⟩,hp⟩
  ·rintro ⟨c,_,⟨hl,_⟩,hp⟩
   exact ⟨hl,hp⟩
 rw [hset,Finset.card_biUnion]
 ·rfl
 ·intro X _ Y _ hXY
  exact (W.z35 hXY).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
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
theorem z264 (W:z1 Id C) (v:Id→ ℝ) {e:Id}
  (he:e∈W.live) (hp:¬ IsPebble v e):v e≤ W.z18 v:=by
 classical
 exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨e,Finset.mem_filter.mpr ⟨he,hp⟩,rfl⟩))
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
theorem z1148 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v):(z66 W).z6 v:=by
 exact ⟨Finset.filter_subset _ _,hW.value_nonneg,by
  simpa only [z1587] using! hW.fluid_sum_eq⟩
omit [DecidableEq Id] in
theorem z1074 (W:z1 Id C) (v:Id→ ℝ)
  (hpebbles:∀ e∈W.live,z1.IsPebble v e→ ∃ c,W.location e= some c)
  (hwater:∀ e∈W.live,v e < (4 / 27:ℝ)→ W.location e= none) :
  (z66 W).z323 v:=by
 constructor
 ·intro e he hp
  obtain ⟨c,hc⟩:=hpebbles e he hp
  have he':e∈W.live:=he
  simp [z66,he',hc]
 ·intro e he hw
  simp [z66,hwater e he hw]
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
theorem z881 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hW:W.z28 v) (hvalid:W.z7 v w i U)
  (hp:∀ e∈W.live,z1.IsPebble v e→ ∃ c,W.location e= some c)
  (ht:∀ e∈W.live,v e < (4 / 27:ℝ)→ W.location e= none)
  (hP:3*k≤(W.z5 v).card)
  (hS:4*k≤((z66 W).z173 v).card) :
  (z66 W).z102 v w i U k:=
 ⟨z1148 W v hW,z1074 W v hp ht,hvalid,hP,hS⟩
end z37
namespace z37
variable {Id ι:Type*} [LinearOrder Id] {m:ℕ}
private def z1123 (D:z37 Id):z1 Id Unit:=
 ⟨∅,D.live,fun _ => none,fun _ => 0,fun _ => []⟩
theorem z209 (D:z37 Id) (v:Id→ ℝ) (r:ℕ)
  (hr:r < (D.pebbles v).card):(2 / 9:ℝ)≤ z10 D.live.toList v r:=by
 have hc:=(z1123 D).z995 v
 have hh:=(z1005 ((z4 v D.live.toList).map v)
  (z337 v D.live.toList) (by norm_num:(0:ℝ) < 2 / 9) r).mp
 have hc':(D.pebbles v).card=
   ((z4 v D.live.toList).map v).countP (fun x => decide ((2 / 9:ℝ)≤ x)):=hc
 have hh':=hh (by simpa only [← hc'] using! hr)
 simpa only [z10,z501] using! hh'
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
structure z55 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 z0:Q.z0= W.z0
 live:Q.live= W.live
 registry:Q.registry= W.registry
 values:∀ c,Q.z3 v c= W.z3 v c
 lists:∀ c∈W.z0,Q.deficits c= W.deficits c
 outsideFluid:∀ c,c≠X→ W.fluid c≤ Q.fluid c
 pebbleCounts:∀ c,Q.z2 v c= W.z2 v c
 nonpebbleLocations:∀ e,¬ IsPebble v e→ Q.location e= W.location e
 materialized:∀ S,W.z49 S→ Q.z49 S
 protection:∀ c,c≠X→ ∀ τ,W.z20 v c τ→ Q.z20 v c τ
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
noncomputable def z127 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id):z1 Id C:=
 if r < ids.idxOf q then
  match ids[r]? with
  | none => W
  | some t => match W.location t with
   | none => W
   | some Y => W.exchange v X Y {q} {t} (v t-v q)
 else W
noncomputable def z74 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z127 v X ids ell b).z127 v X ids t c
noncomputable def z51 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C):z1 Id C:=
 W.z11 v X (W.solids X) (fun _ => Y) (z21 (W.fluid X) Y)
end z1
def z398 (ell rb rc r:ℕ):ℕ:=
 if r=0 then 0 else if r= ell then rb else rc
private theorem z1721 (ell t rb rc:ℕ)
  (hell:0 < ell) (hellt:ell < t) (hrb:0 < rb) (hrbc:rb < rc)
  (hrbell:rb≤ ell) (hrct:rc≤ t) :
  (∀ r∈[0,ell,t],z398 ell rb rc r∈[0,rb,rc])∧
  (∀ r∈[0,ell,t],∀ s∈[0,ell,t],
   z398 ell rb rc r= z398 ell rb rc s→ r= s)∧
  (∀ r∈[0,ell,t],z398 ell rb rc r≤ r):=by
 have hell0:ell≠0:=by omega
 have ht0:t≠0:=by omega
 have htell:t≠ell:=by omega
 refine ⟨?_,?_,?_⟩
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [z398,hell0,ht0,htell]
 ·intro r hr s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hs
  intro he
  unfold z398 at he
  split_ifs at he <;> omega
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
   simp only [z398,if_true,hell0,ht0,htell,if_false] <;> omega
noncomputable def z309 {G Id:Type*} [DecidableEq G] [DecidableEq Id]
  (real:List G) (ids:List Id) (a b c:Id) (ell t:ℕ)
  (hreal:real.Nodup) (hids:ids.Nodup)
  (ha:a∈ids) (hb:b∈ids) (hc:c∈ids)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b) (hrbc:ids.idxOf b < ids.idxOf c)
  (hell:0 < ell) (hellt:ell < t)
  (hrbell:ids.idxOf b≤ ell) (hrct:ids.idxOf c≤ t) :
  z83 real ids
   (fun g => decide (g∈z22 real [0,ell,t]))
   (fun e => decide (e∈({a,b,c}:Finset Id))):=by
 have hh:=z1721 ell t (ids.idxOf b) (ids.idxOf c)
  hell hellt hrb hrbc hrbell hrct
 have hpos:0 < ids.length:=List.length_pos_of_mem ha
 have hfull:∀ r∈[0,ids.idxOf b,ids.idxOf c],r < ids.length:=by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  ·exact hpos
  ·exact List.idxOf_lt_length_of_mem hb
  ·exact List.idxOf_lt_length_of_mem hc
 have hp:z22 ids [0,ids.idxOf b,ids.idxOf c]=[a,b,c]:=by
  have hag:ids[0]?= some a:=by rw [← hra]; exact List.getElem?_idxOf ha
  simp [z22,hag,List.getElem?_idxOf hb,List.getElem?_idxOf hc]
 have cert:=z416 real ids [0,ell,t] [0,ids.idxOf b,ids.idxOf c]
  (z398 ell (ids.idxOf b) (ids.idxOf c)) hreal hids hpos hh.1 hh.2.1 hh.2.2 hfull
 simpa only [hp,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using! cert
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
noncomputable def z84 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z74 v X ids ell t b c).z51 v X Y
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z139 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a y:Id):ℝ:=
 W.fluid X-max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))
noncomputable def z101 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id):z1 Id C:=
 W.exchange v X Y {a} {y} (W.z139 v X a y)
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z93.z143
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  A.card≤ ell∧t= max (ell+1) (2*A.card)∧
   ¬ z41 A.toList (z17 U) (z36 w α)
    (z12 A.card .r2):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ _ _ _ _ =>
  simp [z12] at hr
  omega
 | tripleOrdinary h _ _ _ hf hl _ _ =>
  simp only [z99,Finset.length_toList,List.cons.injEq,true_and,
   and_true] at hr
  refine ⟨?_,?_,by simpa only [Finset.length_toList] using! hf⟩
  ·have hh:A.card≤ h:=by simpa only [Finset.length_toList] using! hl.1
   omega
  ·omega
 | bagReduction _ _ _ _ _ => simp [z12] at hr
 | bagOrdinary n _ _ hn _ hfirst _ _ =>
  have hh:=congrArg List.length hr
  have hn0:n=0:=by simpa [bagRanks,z109] using! hh
  exact False.elim (hn (by simpa [bagRanks,hn0] using! hfirst.2.1))
end MM
namespace MM
variable [G₀:z1154]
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
theorem z661 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).liveIce (Function.update v e (1/9))=(W.liveIce v).erase e:=by
 classical
 ext f
 by_cases hfe:f= e
 ·subst f; norm_num [liveIce,IsIce]
 ·simp [liveIce,IsIce,hfe]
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
theorem z269 (W:z1 Id C) (v:Id→ ℝ)
  (hwater:W.z48 v) (c:C):W.solids c= W.pebbles v c ∪ W.ice v c:=by
 classical
 ext e
 simp only [Finset.mem_union,z16,ice,Finset.mem_filter]
 constructor
 ·intro he
  by_cases hp:IsPebble v e
  ·exact Or.inl ⟨he,hp⟩
  ·refine Or.inr ⟨he,?_,lt_of_not_ge hp⟩
   by_contra hh
   have hl:=(W.z8 c e).mp he
   have hw:=hwater e hl.1 (lt_of_not_ge hh)
   rw [hw] at hl
   cases hl.2
 ·exact fun h => h.elim And.left And.left
noncomputable def z73 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):z1 Id C:=
 W.exchange v Z Y {a} {q} (v q-v a)
inductive z79:z1 Id C→ (Id→ ℝ)→
  z1 Id C→ (Id→ ℝ)→ ℕ→ Prop where
 | refl (W:z1 Id C) (v:Id→ ℝ):z79 W v W v 0
 | step {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
   (c:C) (e:Id) (hc:c∈W.z0) (he:e∈W.solids c)
   (hi:IsIce v e) (hp:4≤ W.z2 v c)
   (tail:z79 (W.z68 v e) (Function.update v e (1/9)) Q v' n) :
   z79 W v Q v' (n+1)
theorem z79.live {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.live= W.live:=by
 induction h with
 | refl => rfl
 | step _ _ _ _ _ _ _ ih => exact ih
theorem z79.z0 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.z0= W.z0:=by
 induction h with
 | refl => rfl
 | step _ _ _ _ _ _ _ ih => exact ih
theorem z79.pebbles {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n) (c:C):Q.pebbles v' c= W.pebbles v c:=by
 induction h with
 | refl => rfl
 | @step W _ v _ _ _ e _ _ hi _ _ ih => exact ih.trans (W.z367 v e hi c)
theorem z79.z5 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.z5 v'= W.z5 v:=by
 induction h with
 | refl => rfl
 | @step W _ v _ _ _ e _ _ hi _ _ ih =>
  exact ih.trans (W.z455 v e hi)
theorem z79.decrease {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):∀ e,v' e≤ v e:=by
 induction h with
 | refl => exact fun _ => le_rfl
 | @step W Q v v' n c e hc he hi hp tail ih =>
  intro f
  apply (ih f).trans
  by_cases hf:f= e
  ·subst f; simp only [Function.update_self]; linarith [hi.1]
  ·simp [Function.update_of_ne hf]
theorem z79.z402 {ι:Type*} {m:ℕ}
  {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (hW:W.z28 v) (hv:W.z7 v w i U) :
  Q.z7 v' w i U:=by
 intro r
 rw [z7] at hv
 rw [h.live]
 exact (z270 W.live.toList v v'
  (fun e he => hW.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => h.decrease e) r).trans (hv r)
theorem z1021 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z6 v) (h:W.z123 v k) (hw:W.z48 v) :
  ∃ (Q:z1 Id C) (v':Id→ ℝ) (n:ℕ),
   z79 W v Q v' n∧n≤(W.liveIce v).card∧
   Q.z6 v'∧Q.z123 v' k∧Q.z48 v'∧
   ∀ c∈Q.z0,4≤ Q.z2 v' c→ Q.ice v' c=∅:=by
 classical
 generalize hn:(W.liveIce v).card= t
 induction t using Nat.strong_induction_on generalizing W v with
 | h t ih =>
  by_cases hd:∀ c∈W.z0,4≤ W.z2 v c→ W.ice v c=∅
  ·exact ⟨W,v,0,.refl W v,by omega,hW,h,hw,hd⟩
  ·push_neg at hd
   obtain ⟨c,hc,hp,hi⟩:=hd
   obtain ⟨e,he⟩:=hi
   have hes:=(Finset.mem_filter.mp he).1
   have hei:=(Finset.mem_filter.mp he).2
   have hel:e∈W.liveIce v:=Finset.mem_filter.mpr
    ⟨((W.z8 c e).mp hes).1,hei⟩
   let R:=W.z68 v e
   let u:=Function.update v e (1/9:ℝ)
   have hR:=W.z470 v e c hes hW
   have hs:=h.z68 W v hW c hc e hes hei hp
   have ht:=W.z663 v e hw
   have hsize:(R.liveIce u).card < t:=by
    rw [W.z661,Finset.card_erase_of_mem hel]
    have htpos:0 < t:=by rw [← hn]; exact Finset.card_pos.mpr ⟨e,hel⟩
    omega
   obtain ⟨Q,v',n,htr,hnb,hQ,hS,hT,hN⟩:=ih (R.liveIce u).card hsize R u hR hs ht rfl
   refine ⟨Q,v',n+1,.step c e hc hes hei hp htr,?_,hQ,hS,hT,hN⟩
   omega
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
def z218 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,4≤ W.z2 v c∨
  (W.z2 v c=3∧(W.ice v c).Nonempty)
theorem z218.z1538 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z218 v) :
  4*W.z0.card≤((z37.z66 W).z173 v).card:=by
 classical
 let T:C→ Finset Id:=fun c => W.pebbles v c ∪ W.ice v c
 have hT:∀ c,T c⊆W.solids c:=by
  intro c e he
  rcases Finset.mem_union.mp he with hp | hi
  ·exact ((W.z16 v c e).mp hp).1
  ·exact (Finset.mem_filter.mp hi).1
 have hcard:∀ c∈W.z0,4≤(T c).card:=by
  intro c hc
  rcases h c hc with hp | ⟨hp,hi⟩
  ·exact hp.trans (Finset.card_le_card Finset.subset_union_left)
  ·have hd:Disjoint (W.pebbles v c) (W.ice v c):=Finset.disjoint_left.mpr (by
    intro e he hie
    exact not_lt_of_ge ((W.z16 v c e).mp he).2 (Finset.mem_filter.mp hie).2.2)
   change 4≤(W.pebbles v c ∪ W.ice v c).card
   rw [Finset.card_union_of_disjoint hd]
   have hn:0 < (W.ice v c).card:=Finset.card_pos.mpr hi
   change (W.pebbles v c).card=3 at hp
   omega
 have hdis:Set.PairwiseDisjoint (W.z0:Set C) T:=by
  intro c hc d hd hcd
  exact (W.z35 hcd).mono (hT c) (hT d)
 have hsub:W.z0.biUnion T⊆(z37.z66 W).z173 v:=by
  intro e he
  obtain ⟨c,hc,he⟩:=Finset.mem_biUnion.mp he
  have hWS:=(W.z8 c e).mp (hT c he)
  have hv:0 < v e:=by
   rcases Finset.mem_union.mp he with hp | hi
   ·have hh:=((W.z16 v c e).mp hp).2
    unfold IsPebble at hh
    linarith
   ·have hh:=(Finset.mem_filter.mp hi).2.1
    linarith
  simp [z37.z173,z37.z66,hWS.1,hWS.2,hv]
 have hs:=Finset.sum_le_sum hcard
 have hsum:4*W.z0.card≤∑ c∈W.z0,(T c).card:=by
  simpa [mul_comm] using! hs
 exact hsum.trans (by rw [← Finset.card_biUnion hdis]; exact Finset.card_le_card hsub)
theorem z218.z548 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hW:W.z28 v) (hcard:W.z0.card= k)
  (hv:W.z7 v w i U) (hP:3*k≤(W.z5 v).card) (hp:W.z56 v) (hw:W.z48 v)
  (h:W.z218 v):(z37.z66 W).z102 v w i U k:=by
 apply z37.z881 W v w i U k hW hv hp hw hP
 simpa only [← hcard] using! h.z1538 W v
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
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
namespace z1
variable {Id C:Type*} [LinearOrder Id]
variable [DecidableEq C]
omit [DecidableEq C] [DecidableEq ι] in
theorem z351 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) {ell ra rb:ℕ}
  (hl:z288 A.toList (z17 U) (z36 w α) ell)
  (hP:2*A.card < (W.z5 v).card)
  (hh:(1/3:ℝ) < z10 W.live.toList v 0)
  (hab:ra < rb) (hb:rb < (W.z5 v).card) :
  ra≤ ell∧rb≤ max (ell+1) (2*A.card):=by
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have hell:A.card≤ ell:=by simpa only [Finset.length_toList] using! hl.1
 have hbr:rb-1≤ ell:=by
  by_contra hn
  have hlate:ell < rb-1:=lt_of_not_ge hn
  have hp1:(2/9:ℝ)≤ z10 W.live.toList v (rb-1):=
   (z37.z66 W).z209 v (rb-1) (by change rb-1 < (W.z5 v).card; omega)
  have hp2:(2/9:ℝ)≤ z10 W.live.toList v (max ((rb-1)+1) (2*A.card)):=
   (z37.z66 W).z209 v _ (by change max ((rb-1)+1) (2*A.card) < (W.z5 v).card; omega)
  have he:z36 w α i (z22 (z17 U) (z99 A.card (rb-1))):=by
   change (7/9:ℝ)*α i≤ w.toValuation.val i (z27 U (z99 A.card (rb-1)))
   rw [hα,mul_one,z316 w i U _ (z850 (by omega))]
   simp only [z99,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
   linarith [hv 0,hv (rb-1),hv (max ((rb-1)+1) (2*A.card))]
  apply hl.2.2 (rb-1) hlate
  exact ⟨i,by simpa using! hi,by simpa only [Finset.length_toList] using! he⟩
 constructor
 ·omega
 ·exact (show rb≤ ell+1 by omega).trans (le_max_left _ _)
end z1
def z116 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∀ a∈A,z29 (z17 U) (w.weight a) 0 < (7/9:ℝ)*α a
end MM
namespace MM
variable [G₀:z1154]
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
theorem z1018 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (hi:IsIce v e) :
  (W.z68 v e).z18 (Function.update v e (1/9))≤ W.z18 v:=by
 classical
 apply W.z146 _ v _ (Finset.Subset.refl _) ?_ ?_
 ·intro f _
  by_cases hf:f= e
  ·subst f; simp only [Function.update_self]; linarith [hi.1]
  ·simp only [Function.update_of_ne hf,le_refl]
 ·intro f _ hp
  have hf:f≠e:=by intro hh; subst f; exact not_le_of_gt hi.2 hp
  exact Function.update_of_ne hf _ _
theorem z79.z597 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.z18 v'≤ W.z18 v:=by
 induction h with
 | refl => exact le_rfl
 | @step W _ v _ _ _ e _ _ hi _ _ ih =>
  exact ih.trans (W.z1018 v e hi)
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
theorem z79.z1642 {W Q:z1 Id C} {v u:Id→ ℝ} {n k:ℕ} {γ:ℝ}
  (ht:z79 W v Q u n) (hW:W.z6 v) (h:W.StageTwoCriticalCore v k γ) :
  Q.StageTwoCriticalCore u k γ:=by
 induction ht with
 | refl => exact h
 | @step W Q v u n c e hc he hi hp tail ih =>
  exact ih (W.z470 v e c he hW)
   (h.z68 W v hW c hc e he hi hp)
theorem StageTwoCriticalCore.z225 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v k γ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (hv:W.z7 v w i U) :
  ∃ Q u n,z79 W v Q u n∧n≤(W.liveIce v).card∧
   Q.z6 u∧Q.StageTwoCriticalCore u k γ∧Q.z7 u w i U∧
   Q.live= W.live∧Q.z0= W.z0∧
   (∀ c,Q.pebbles u c= W.pebbles v c)∧Q.z5 u= W.z5 v∧
   Q.z18 u≤ W.z18 v∧(∀ e,u e≤ v e)∧
   (∀ c∈Q.z0,4≤ Q.z2 u c→ Q.ice u c=∅):=by
 obtain ⟨Q,u,n,ht,hnb,hQ,_,_,hN⟩:=W.z1021 v hW (h.z366 W v) h.true_water
 exact ⟨Q,u,n,ht,hnb,hQ,ht.z1642 hW h,ht.z402 w i U hW.1 hv,
  ht.live,ht.z0,ht.pebbles,ht.z5,ht.z597,ht.decrease,hN⟩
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
theorem z1109 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) {c:C} (hmin:2≤ W.z2 v c)
  (htwo:W.z2 v c=2→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)
  (hthree:W.z2 v c=3→ ∃ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k) :
  4≤ W.z2 v c+(W.z188 v k c).card:=by
 by_cases hp2:W.z2 v c=2
 ·have heq:W.z188 v k c= W.pebbles v c:=by
   ext e
   rw [z453]
   exact ⟨And.left,fun he => ⟨he,htwo hp2 e he⟩⟩
  change 4≤ W.z2 v c+_
  rw [heq]
  change 4≤ W.z2 v c+W.z2 v c
  omega
 ·by_cases hp3:W.z2 v c=3
  ·obtain ⟨e,he,hr⟩:=hthree hp3
   have hh:=Finset.card_pos.mpr ⟨e,(W.z453 v k c e).mpr ⟨he,hr⟩⟩
   omega
  ·omega
theorem z839 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hsolid:W.z56 v)
  (hcard:W.z0.card= k) (hk:k≤(W.z5 v).card)
  (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (htwo:∀ c∈W.z0,W.z2 v c=2→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)
  (hthree:∀ c∈W.z0,W.z2 v c=3→ ∃ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)
  (X:C) (hX:X∈W.z0) (hpX:W.z2 v X=2) :
  ∃ Y∈W.z0,Y≠X∧4≤ W.z2 v Y∧
   ∀ e∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf e:=by
 classical
 have heX:(W.z188 v k X).card=2:=by
  have hs:W.z188 v k X= W.pebbles v X:=by
   ext e
   rw [z453]
   exact ⟨And.left,fun he => ⟨he,htwo X hX hpX e he⟩⟩
  rw [hs]
  exact hpX
 have hex:∃ Y∈W.z0,(W.z188 v k Y).card=0:=by
  by_contra hh
  push_neg at hh
  have hs:=Finset.sum_le_sum (fun c hc => show 1+(if c=X then 1 else 0)≤
    (W.z188 v k c).card by
   by_cases he:c=X
   ·subst c; simp [heX]
   ·simp only [if_neg he,add_zero]; exact Nat.pos_of_ne_zero (hh c hc))
  rw [Finset.sum_add_distrib,W.z844 v k hW hsolid hk] at hs
  simp only [Finset.sum_const,smul_eq_mul,mul_one,hcard,Finset.sum_ite_eq',hX,if_true] at hs
  omega
 obtain ⟨Y,hY,hy⟩:=hex
 have hbound:=W.z1109 v k (hmin Y hY) (htwo Y hY) (hthree Y hY)
 refine ⟨Y,hY,?_,by omega,?_⟩
 ·intro he; subst Y; omega
 ·intro e he
  by_contra hr
  have hm:=(W.z453 v k Y e).mpr ⟨he,lt_of_not_ge hr⟩
  rw [Finset.card_eq_zero.mp hy] at hm
  contradiction
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z93.z299
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  z288 A.toList (z17 U) (z36 w α) ell:=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ _ _ _ _ => simp [z12] at hr; omega
 | tripleOrdinary h _ _ _ _ hl _ _ =>
  simp only [z99,Finset.length_toList,List.cons.injEq,true_and,
   and_true] at hr
  simpa only [hr.1] using! hl
 | bagReduction _ _ _ _ _ => simp [z12] at hr
 | bagOrdinary n _ _ hn _ hfirst _ _ =>
  have hh:=congrArg List.length hr
  have hn0:n=0:=by simpa [bagRanks,z109] using! hh
  exact False.elim (hn (by simpa [bagRanks,hn0] using! hfirst.2.1))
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
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
omit [DecidableEq ι] in
theorem z1664 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ha:a∈W.pebbles v X) (hp:3≤W.z2 v X)
  (ha0:(z4 v W.live.toList).idxOf a=0) :
  ∃b∈W.pebbles v X,∃c∈W.pebbles v X,
   a≠b∧a≠c∧b≠c∧
   0<(z4 v W.live.toList).idxOf b∧
   (z4 v W.live.toList).idxOf b<(z4 v W.live.toList).idxOf c∧
   (∀e∈W.pebbles v X,e≠a→ (z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀e∈W.pebbles v X,e≠a→ e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e):=by
 classical
 let ids:=z4 v W.live.toList
 let E:=(W.pebbles v X).erase a
 have hE:2≤E.card:=by rw [Finset.card_erase_of_mem ha]; change 2≤W.z2 v X-1; omega
 have hlive:∀e∈W.pebbles v X,e∈ids:=by
  intro e he
  have hs:=(W.z16 v X e).mp he |>.1
  simpa only [ids,z47,Finset.mem_toList] using! ((W.z8 X e).mp hs).1
 obtain ⟨b,hb,hminb⟩:=Finset.exists_min_image E ids.idxOf (Finset.card_pos.mp (by omega))
 have hb':b∈W.pebbles v X:=Finset.mem_of_mem_erase hb
 have hba:b≠a:=(Finset.mem_erase.mp hb).1
 have hEb:0<(E.erase b).card:=by rw [Finset.card_erase_of_mem hb]; omega
 obtain ⟨c,hc,hminc⟩:=Finset.exists_min_image (E.erase b) ids.idxOf (Finset.card_pos.mp hEb)
 have hcE:=Finset.mem_of_mem_erase hc
 have hc':c∈W.pebbles v X:=Finset.mem_of_mem_erase hcE
 have hcb:c≠b:=(Finset.mem_erase.mp hc).1
 have hca:c≠a:=(Finset.mem_erase.mp hcE).1
 have habr:0< ids.idxOf b:=by
  by_contra hn
  have he:ids.idxOf b=ids.idxOf a:=by change ids.idxOf a=0 at ha0; omega
  exact hba ((List.idxOf_inj (hlive b hb')).mp he)
 have hbcr:ids.idxOf b< ids.idxOf c:=by
  have hh:=hminb c hcE
  have hne:ids.idxOf b≠ids.idxOf c:=fun he => hcb (((List.idxOf_inj (hlive b hb')).mp he).symm)
  omega
 exact ⟨b,hb',c,hc',hba.symm,hca.symm,hcb.symm,habr,hbcr,
  fun e he hne => hminb e (Finset.mem_erase.mpr ⟨hne,he⟩),
  fun e he hne hneb => hminc e (Finset.mem_erase.mpr ⟨hneb,Finset.mem_erase.mpr ⟨hne,he⟩⟩)⟩
omit [DecidableEq ι] in
theorem z593 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} (A:Finset ι) (U:Finset (Fin m))
  (X:C) (a:Id) (ell:ℕ) (i:ι) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hP:2*A.card<(W.z5 v).card)
  (ha:a∈W.pebbles v X) (hp:3≤W.z2 v X)
  (ha0:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hmaximal:z288 A.toList (z17 U) (z36 w α) ell) :
  ∃b∈W.pebbles v X,∃c∈W.pebbles v X,
   a≠b∧a≠c∧b≠c∧
   (∀e∈W.pebbles v X,e≠a→ (z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀e∈W.pebbles v X,e≠a→ e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e)∧
   Nonempty (z83 (z17 U) (z4 v W.live.toList)
    (fun g => decide (g∈z22 (z17 U) (z99 A.card ell)))
    (fun e => decide (e∈({a,b,c}:Finset Id)))):=by
 obtain ⟨b,hb,c,hc,hab,hac,hbc,hbr,hbcr,hminb,hminc⟩:=W.z1664 v X a ha hp ha0
 have heL:∀e∈W.pebbles v X,e∈W.live:=fun e he =>
  ((W.z8 X e).mp ((W.z16 v X e).mp he).1).1
 have hpc:=(W.z16 v X c).mp hc |>.2
 have hcr:=(W.z64 v c (heL c hc)).mp hpc
 have hh:(1/3:ℝ)<z10 W.live.toList v 0:=by
  have hg:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [heL a ha])
  rw [ha0] at hg
  simpa only [z10,z29,hg,Option.map_some,Option.getD_some] using! hhigh
 obtain ⟨hbdom,hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal hP hh hbcr hcr
 have hell:0<ell:=by
  have hk:=Finset.card_pos.mpr ⟨i,hi⟩
  have hh:=hmaximal.1
  simp only [Finset.length_toList] at hh
  omega
 refine ⟨b,hb,c,hc,hab,hac,hbc,hminb,hminc,⟨?_⟩⟩
 exact z309 (z17 U) (z4 v W.live.toList) a b c ell (max (ell+1) (2*A.card))
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [heL a ha]) (by simp [heL b hb]) (by simp [heL c hc]) ha0 hbr hbcr hell (by omega) hbdom hcdom
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z80 (W:z1 Id C) (v:Id→ ℝ):Option C:=
 W.z0.toList.find? (fun c => decide (4≤ W.z2 v c))
noncomputable def z313 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide ((1/3:ℝ) < v a∧W.z2 v X=2) &&
    (W.z80 v).isSome
theorem z333 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (hW:W.z28 v) (hp:4≤ W.z2 v Y) :
  ∃ b∈W.pebbles v Y,∃ c∈W.pebbles v Y,
   b≠c∧(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c∧
   (∀ e∈W.pebbles v Y,v c≤ v e)∧
   (∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)∧
   2*(v b+v c)≤∑ e∈W.solids Y,v e:=by
 classical
 let P:=W.pebbles v Y
 let ids:=z4 v W.live.toList
 have hlive:∀ e∈P,e∈W.live:=fun e he => ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1
 obtain ⟨c,hc,hmaxc⟩:=Finset.exists_max_image P ids.idxOf (Finset.card_pos.mp (by change 0 < W.z2 v Y; omega))
 have hE:0 < (P.erase c).card:=by rw [Finset.card_erase_of_mem hc]; change 0 < W.z2 v Y-1; omega
 obtain ⟨b,hb,hmaxb⟩:=Finset.exists_max_image (P.erase c) ids.idxOf (Finset.card_pos.mp hE)
 obtain ⟨hbc,hbP⟩:=Finset.mem_erase.mp hb
 have hbr:ids.idxOf b < ids.idxOf c:=by
  have hle:=hmaxc b hbP
  have hne:ids.idxOf b≠ids.idxOf c:=fun he => hbc ((List.idxOf_inj (by simp [ids,hlive b hbP])).mp he)
  omega
 have hcmin:∀ e∈P,v c≤ v e:=fun e he => W.z140 v e c (hlive e he) (hlive c hc) (hmaxc e he)
 have hbmin:∀ e∈P,e≠c→ v b≤ v e:=fun e he hne =>
  W.z140 v e b (hlive e he) (hlive b hbP) (hmaxb e (Finset.mem_erase.mpr ⟨hne,he⟩))
 have hPair:({b,c}:Finset Id)⊆P:=Finset.insert_subset hbP (Finset.singleton_subset_iff.mpr hc)
 have hRest:2≤(P \ {b,c}).card:=by
  rw [Finset.card_sdiff_of_subset hPair,Finset.card_pair hbc]
  change 2≤ W.z2 v Y-2
  omega
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0 < (P \ {b,c}).card by omega)
 obtain ⟨f,hf,hfe⟩:=Finset.exists_mem_ne (show 1 < (P \ {b,c}).card by omega) e
 have heP:=(Finset.mem_sdiff.mp he).1
 have hfP:=(Finset.mem_sdiff.mp hf).1
 have hen:=(Finset.mem_sdiff.mp he).2
 have hfn:=(Finset.mem_sdiff.mp hf).2
 have heb:e≠b:=by intro hh; exact hen (by simp [hh])
 have hec:e≠c:=by intro hh; exact hen (by simp [hh])
 have hfb:f≠b:=by intro hh; exact hfn (by simp [hh])
 have hfc:f≠c:=by intro hh; exact hfn (by simp [hh])
 have hsub:({b,c,e,f}:Finset Id)⊆W.solids Y:=by
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact (Finset.mem_filter.mp (by assumption)).1
 have hsum:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hW.value_nonneg q ((W.z8 Y q).mp hq).1)
 have hvsum:(∑ q∈({b,c,e,f}:Finset Id),v q)= v b+v c+v e+v f:=by
  simp [hbc,heb.symm,hec.symm,hfb.symm,hfc.symm,hfe.symm,add_assoc]
 rw [hvsum] at hsum
 have hbe:=hbmin e heP hec
 have hcf:=hcmin f hfP
 exact ⟨b,hbP,c,hc,hbc,hbr,hcmin,hbmin,by linarith⟩
theorem z279 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b c:Id) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y)
  (hbc:b≠c) :
  let S:=({a,b,c}:Finset Id)
  let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
  S⊆W.solids X ∪ W.solids Y∧S⊆W.z5 v∧S.card=3∧
   Q.z3 v Y= W.z3 v X+W.z3 v Y - v a - (v b+v c)∧
   Q.z2 v Y+3= W.z2 v X+W.z2 v Y∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have has:=(Finset.mem_filter.mp ha).1
 have hbs:=(Finset.mem_filter.mp hb).1
 have hcs:=(Finset.mem_filter.mp hc).1
 have haY:a∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) has he
 have hbX:b∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hbs
 have hcX:c∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hcs
 have hab:a≠b:=by rintro rfl; exact hbX has
 have hac:a≠c:=by rintro rfl; exact hcX has
 have hS:S⊆W.solids X ∪ W.solids Y:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact Finset.mem_union_left _ has
  ·exact Finset.mem_union_right _ hbs
  ·exact Finset.mem_union_right _ hcs
 have hSp:S⊆W.z5 v:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact (W.z105 v _).mpr ⟨((W.z8 X _).mp has).1,(Finset.mem_filter.mp ha).2⟩
  ·exact (W.z105 v _).mpr ⟨((W.z8 Y _).mp hbs).1,(Finset.mem_filter.mp hb).2⟩
  ·exact (W.z105 v _).mpr ⟨((W.z8 Y _).mp hcs).1,(Finset.mem_filter.mp hc).2⟩
 have hSc:S.card=3:=by simp [S,hab,hac,hbc]
 have hXpart:W.solids X \ S=(W.solids X).erase a:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hYpart:W.solids Y ∩ S={b,c}:=by
  ext e; simp only [S,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hYrest:W.solids Y \ S= W.solids Y \ {b,c}:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hcv:Q.z3 v Y= W.z3 v X+W.z3 v Y-v a-(v b+v c):=by
  rw [W.z331 v X Y S hY hXY,hXpart,hYpart,Finset.sum_pair hbc]
  have hh:=Finset.sum_erase_add (s:=W.solids X) v has
  unfold z3
  linarith
 have hsol:Q.solids Y=(W.solids Y \ {b,c}) ∪ (W.solids X).erase a:=by
  rw [W.z277 v X Y S hY hXY,hXpart,hYrest]
 have hpeb:Q.pebbles v Y=(W.pebbles v Y \ {b,c}) ∪ (W.pebbles v X).erase a:=by
  ext e
  simp only [pebbles,hsol,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase,
   Finset.mem_insert,Finset.mem_singleton]
  aesop
 have hdis:Disjoint (W.pebbles v Y \ {b,c}) ((W.pebbles v X).erase a):=
  (W.z35 hXY.symm).mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
   ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
 have hcount:Q.z2 v Y+3= W.z2 v X+W.z2 v Y:=by
  have hh:=congrArg Finset.card hpeb
  rw [Finset.card_union_of_disjoint hdis,Finset.card_sdiff_of_subset
   (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)),Finset.card_pair hbc] at hh
  have hx:=Finset.card_erase_add_one ha
  have hy:=Finset.card_le_card (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  rw [Finset.card_pair hbc] at hy
  unfold z2
  omega
 have hP:(Q.z5 v).card+3=(W.z5 v).card:=by
  rw [W.z246 Q v S rfl,Finset.card_sdiff_of_subset hSp,hSc]
  have hh:=Finset.card_le_card hSp
  rw [hSc] at hh
  omega
 have hlist:Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y):=by
  rw [W.z550 v X Y S hY hXY,W.z331 v X Y S hY hXY]
 exact ⟨hS,hSp,hSc,hcv,hcount,hP,hlist⟩
noncomputable def z389 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide ((1/3:ℝ) < v a∧W.z2 v X=2)
theorem z1222 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z389 v= true) :
  ∃ a X,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧
   (z4 v W.live.toList).idxOf a=0∧(1/3:ℝ) < v a:=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0 < ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?= some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a < _; rw [har]; omega)
 obtain ⟨X,hX⟩:=h.z33 a haL hpa
 have hg:(1/3:ℝ) < v a∧W.z2 v X=2:=by
  simpa only [z389,show (z4 v W.live.toList)[0]?= some a from ha,hX,decide_eq_true_eq] using! ht
 exact ⟨a,X,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hg.2,har,hg.1⟩
theorem z79.z118 {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n) (f:Id) (hp:IsPebble v f):u f= v f:=by
 induction ht with
 | refl => rfl
 | @step W Q v u n c e hc he hi hcount tail ih =>
  have hfe:f≠e:=by intro hh; subst f; exact not_lt_of_ge hp hi.2
  have hv:Function.update v e (1/9:ℝ) f= v f:=Function.update_of_ne hfe _ _
  exact (ih (by simpa only [IsPebble,hv] using! hp)).trans hv
theorem z79.z169 {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n) (f:Id) (hf:f∈W.live) (hp:IsPebble v f) :
  (z4 u Q.live.toList).idxOf f=(z4 v W.live.toList).idxOf f:=by
 induction ht with
 | refl => rfl
 | @step W Q v u n c e hc he hi hcount tail ih =>
  have hfe:f≠e:=by intro hh; subst f; exact not_lt_of_ge hp hi.2
  have hv:Function.update v e (1/9:ℝ) f= v f:=Function.update_of_ne hfe _ _
  exact (ih hf (by simpa only [IsPebble,hv] using! hp)).trans
   (W.z1017 v e f hi hf hp)
theorem z79.z1441 {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n):Q.liveIce u⊆W.liveIce v:=by
 induction ht with
 | refl => exact Finset.Subset.rfl
 | @step W Q v u n c e hc he hi hp tail ih =>
  rw [W.z661] at ih
  exact ih.trans (Finset.erase_subset _ _)
theorem z79.registry {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n) :
  Q.registry= W.registry ∪ (W.liveIce v \ Q.liveIce u):=by
 classical
 induction ht with
 | refl => simp
 | @step W Q v u n c e hc he hi hp tail ih =>
  have heL:=((W.z8 c e).mp he).1
  have heI:e∈W.liveIce v:=Finset.mem_filter.mpr ⟨heL,hi⟩
  have hsub:=tail.z1441
  rw [W.z661] at hsub
  have hen:e∉Q.liveIce u:=fun hh => (Finset.mem_erase.mp (hsub hh)).1 rfl
  rw [ih,W.z792 v e heL,W.z661]
  ext f
  by_cases hfe:f=e
  ·subst f; simp [heI,hen]
  ·simp [hfe]
noncomputable def z1550 (S N:Finset Id) (fluid:ℝ)
  (v:Id→ ℝ) (τ:ℝ) (first:Id) (hf:z44 S v first)
  (hN:N⊆S) (hnp:∀ e∈N,¬ IsPebble v e)
  (hfluid:0≤ fluid)
  (hisolated:τ≤ v first+(∑ e∈N,v e)+fluid)
  (hother:τ≤(∑ e∈S,v e)-v first-(∑ e∈N,v e)+fluid)
  (htotal:2*τ≤ fluid+∑ e∈S,v e):z148 S fluid v τ:=by
 classical
 by_cases hv:v first+(∑ e∈N,v e)≤τ
 ·exact {
   first:=first
   first_rank:=hf
   nonpebbles:=N
   nonpebbles_subset:=hN
   nonpebbles_not_pebble:=hnp
   isolatedFluid:=τ-v first-(∑ e∈N,v e)
   otherFluid:=fluid-(τ-v first-(∑ e∈N,v e))
   isolatedFluid_nonneg:=by linarith
   otherFluid_nonneg:=by linarith
   fluid_eq:=by ring
   isolatedValue:=by linarith
   otherValue:=by linarith }
 ·exact {
   first:=first
   first_rank:=hf
   nonpebbles:=N
   nonpebbles_subset:=hN
   nonpebbles_not_pebble:=hnp
   isolatedFluid:=0
   otherFluid:=fluid
   isolatedFluid_nonneg:=le_rfl
   otherFluid_nonneg:=hfluid
   fluid_eq:=zero_add _
   isolatedValue:=by linarith
   otherValue:=by linarith }
theorem z1250 (R N:Finset Id) (x:Id) (FC FH τ:ℝ) (v:Id→ ℝ)
  (hR:R.card=2) (hx:x∉R) (hpR:∀ e∈R,IsPebble v e) (hpx:IsPebble v x)
  (hnp:∀ e∈N,¬ IsPebble v e) (hFC:0≤ FC) (hFH:0≤ FH)
  (hIce:(∑ e∈N,v e)≤(2/9:ℝ))
  (hC:τ≤ FC+∑ e∈R,v e) (hH:τ≤ FH+v x+∑ e∈N,v e) :
  Nonempty (z98 (R ∪ insert x N) (FC+FH) v τ):=by
 classical
 let S:=R ∪ insert x N
 have hxN:x∉N:=fun he => hnp x he hpx
 have hRN:Disjoint R N:=Finset.disjoint_left.mpr (fun e he hn => hnp e hn (hpR e he))
 have hdis:Disjoint R (insert x N):=Finset.disjoint_left.mpr (by
  intro e he hn
  rcases Finset.mem_insert.mp hn with rfl | hn
  ·exact hx he
  ·exact Finset.disjoint_left.mp hRN he hn)
 have hsum:(∑ e∈S,v e)=(∑ e∈R,v e)+v x+(∑ e∈N,v e):=by
  rw [Finset.sum_union hdis,Finset.sum_insert hxN]
  ring
 have hxS:x∈S:=Finset.mem_union_right _ (Finset.mem_insert_self _ _)
 obtain ⟨first,hf⟩:=z126 S v hxS hpx
 have hfx:v x≤ v first:=hf.value_le hxS hpx
 have hcases:first∈R∨first= x:=by
  rcases Finset.mem_union.mp hf.1 with hr | hr
  ·exact Or.inl hr
  ·rcases Finset.mem_insert.mp hr with h | h
   ·exact Or.inr h
   ·exact (hnp first h hf.2.1).elim
 have hisolated:τ≤ v first+(∑ e∈N,v e)+(FC+FH):=by linarith
 have hother:τ≤(∑ e∈S,v e)-v first-(∑ e∈N,v e)+(FC+FH):=by
  rw [hsum]
  rcases hcases with hfirst | rfl
  ·obtain ⟨e,he,hne⟩:=Finset.exists_mem_ne (show 1 < R.card by omega) first
   have hrest:(R.erase first).card=1:=by rw [Finset.card_erase_of_mem hfirst,hR]
   have hset:R.erase first={e}:=Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_erase.mpr ⟨hne,he⟩,fun f hf => Finset.card_le_one.mp (by omega) f hf e (Finset.mem_erase.mpr ⟨hne,he⟩)⟩
   have heval:(2/9:ℝ)≤ v e:=hpR e he
   have hh:=Finset.sum_erase_add (s:=R) v hfirst
   rw [hset,Finset.sum_singleton] at hh
   linarith
  ·linarith
 exact ⟨(z1550 S N (FC+FH) v τ first hf
  (fun e he => Finset.mem_union_right _ (Finset.mem_insert_of_mem he)) hnp (by linarith)
  hisolated hother (by rw [hsum]; linarith)).toWhole⟩
theorem z951 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (b c:Id) (hW:W.z28 v) (hY:Y∈W.z0)
  (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y) (hbc:b≠c)
  (hp:5≤ W.z2 v Y)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e) :
  (3/5:ℝ)*W.z3 v Y≤ W.z3 v Y - (v b+v c):=by
 classical
 let P:=W.pebbles v Y
 let R:=P \ {b,c}
 have hpair:({b,c}:Finset Id)⊆P:=Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)
 have hR:3≤ R.card:=by
  rw [Finset.card_sdiff_of_subset hpair,Finset.card_pair hbc]
  change 3≤ W.z2 v Y - 2
  omega
 have hbnon:0≤ v b:=hW.value_nonneg b ((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hsumR:(R.card:ℝ)*v b≤∑ e∈R,v e:=by
  calc
   (R.card:ℝ)*v b=∑ _e∈R,v b:=by simp
   _≤∑ e∈R,v e:=Finset.sum_le_sum (fun e he => hbmin e
    (Finset.mem_sdiff.mp he).1 (by
     intro hec; exact (Finset.mem_sdiff.mp he).2 (by simp [hec])))
 have hthree:(3:ℝ)*v b≤∑ e∈R,v e:=by
  have hcast:(3:ℝ)≤(R.card:ℝ):=by exact_mod_cast hR
  exact (mul_le_mul_of_nonneg_right hcast hbnon).trans hsumR
 have hPsum:(∑ e∈P,v e)=(∑ e∈R,v e)+(v b+v c):=by
  rw [← Finset.sum_sdiff hpair,Finset.sum_pair hbc]
 have hsol:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (IsPebble v) (W.solids Y))
  (fun e he _ => hW.value_nonneg e ((W.z8 Y e).mp he).1)
 change (∑ e∈P,v e)≤∑ e∈W.solids Y,v e at hsol
 have hcb:=hcmin b hb
 have hf:=hW.z43 Y hY
 unfold z3
 linarith
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z1387 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y) (hbc:b≠c)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hlate:∀ e∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf e)
  (hice:W.ice v Y=∅)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  (5≤ W.z2 v Y→ 1≤ Q.z3 v Y)∧
  (Q.z3 v Y < 1→
   W.z2 v Y=4∧
   z26 (Q.z3 v Y) < min (z187 γ) (1/27)∧
   Q.z20 v Y (z42 γ)):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨_,_,_,hCV,_,_,_⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 change Q.z3 v Y=_ at hCV
 have hτ:=z107 γ h.gamma_ge
 have hXa:=W.z60 v a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 rw [har] at hXa
 have hsmall:v a < 1-z42 γ:=hXa ▸ h.largest_lt
 have hcleanX:=h.two_clean X hX hpX
 have hcleanY:=h.z104 Y hY hpY
 have hfX:=hW.1.z43 X hX
 have hfY:=hW.1.z43 Y hY
 have htail:z42 γ < W.z3 v X-v a:=by linarith
 have hrem:(1/2:ℝ)≤ W.z3 v Y-(v b+v c):=by
  unfold z3 at hcleanY ⊢
  linarith
 have hfive:5≤ W.z2 v Y→ 1≤ Q.z3 v Y:=by
  intro hp
  have hh:=W.z951 v Y b c hW.1 hY hb hc hbc hp hcmin hbmin
  linarith [hτ.1]
 refine ⟨hfive,?_⟩
 intro hdef
 change Q.z3 v Y < 1 at hdef
 have hp4:W.z2 v Y=4:=by
  by_contra hh
  exact not_lt_of_ge (hfive (by omega)) hdef
 have hβ:z26 (Q.z3 v Y) < z187 γ:=by
  rw [z26,max_eq_right (by linarith)]
  unfold z187
  linarith
 let R:=W.pebbles v Y \ {b,c}
 have hpair:({b,c}:Finset Id)⊆W.pebbles v Y:=
  Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)
 have hRc:R.card=2:=by
  rw [Finset.card_sdiff_of_subset hpair,Finset.card_pair hbc]
  change W.z2 v Y-2=2
  omega
 have hYs:W.solids Y= W.pebbles v Y:=by
  rw [W.z269 v h.true_water Y,hice,Finset.union_empty]
 have hsumR:(∑ e∈R,v e)=(∑ e∈W.solids Y,v e)-(v b+v c):=by
  have hh:=Finset.sum_sdiff (f:=v) hpair
  rw [Finset.sum_pair hbc] at hh
  rw [hYs]
  linarith
 have hretained:2*v b≤∑ e∈R,v e:=by
  calc
   2*v b=∑ _e∈R,v b:=by simp [hRc]
   _≤∑ e∈R,v e:=Finset.sum_le_sum (fun e he => hbmin e
    (Finset.mem_sdiff.mp he).1 (by
     intro hec; exact (Finset.mem_sdiff.mp he).2 (by simp [hec])))
 have hsmallPair:v b≤γ∧v c≤γ:=by
  have hnb:v b≤γ:=by
   by_contra hbγ
   have hfront:=h.frontier _ (hlate b hb)
   rw [W.z60 v b ((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1] at hfront
   have hlarge:=hfront (lt_of_not_ge hbγ)
   have hCR:2*v b≤ W.z3 v Y-(v b+v c):=by
    unfold z3
    linarith
   linarith [hτ.1]
  exact ⟨hnb,(hcmin b hb).trans hnb⟩
 have hsharp:(26/27:ℝ) < Q.z3 v Y:=by
  by_cases hγ:γ≤(7/27:ℝ)
  ·have htau:z42 γ=γ+2/9:=by unfold z42; rw [min_eq_right (by linarith)]
   rw [htau] at htail
   linarith [hsmallPair.1,hsmallPair.2]
  ·have htau:z42 γ=(13/27:ℝ):=by unfold z42; rw [min_eq_left (by linarith)]
   rw [htau] at htail
   linarith
 have hd27:z26 (Q.z3 v Y) < (1/27:ℝ):=by
  rw [z26,max_eq_right (by linarith)]
  linarith
 refine ⟨hp4,lt_min hβ hd27,?_⟩
 obtain ⟨x,hx,hxa⟩:=Finset.exists_mem_ne (show 1 < (W.pebbles v X).card by change 1 < W.z2 v X; omega) a
 have hXp:W.pebbles v X={a,x}:=by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hx))
  rw [Finset.card_pair hxa.symm]
  exact le_of_eq hpX
 have haN:a∉W.ice v X:=fun he => not_lt_of_ge (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp he).2.2
 have hxN:x∉W.ice v X:=fun he => not_lt_of_ge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp he).2.2
 have hXrest:(W.solids X).erase a= insert x (W.ice v X):=by
  rw [W.z269 v h.true_water X,hXp]
  ext e
  have hn:e∈W.ice v X→ e≠a:=by rintro hh rfl; exact haN hh
  have hn':e= x→ e≠a:=by rintro rfl; exact hxa
  simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto
 have hXtail:W.z3 v X-v a= W.fluid X+v x+∑ e∈W.ice v X,v e:=by
  have hh:=Finset.sum_erase_add (s:=W.solids X) v (Finset.mem_filter.mp ha).1
  rw [hXrest,Finset.sum_insert hxN] at hh
  unfold z3
  linarith
 have haY:a∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 he
 have hbX:b∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he (Finset.mem_filter.mp hb).1
 have hcX:c∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he (Finset.mem_filter.mp hc).1
 have hpartX:W.solids X \ S=(W.solids X).erase a:=by
  ext e
  have hnb:e∈W.solids X→ e≠b:=by rintro hh rfl; exact hbX hh
  have hnc:e∈W.solids X→ e≠c:=by rintro hh rfl; exact hcX hh
  simp only [S,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  tauto
 have hpartY:W.solids Y \ S= R:=by
  change W.solids Y \ {a,b,c}= W.pebbles v Y \ {b,c}
  rw [←hYs]
  ext e
  have hna:e∈W.solids Y→ e≠a:=by rintro hh rfl; exact haY hh
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  tauto
 have hQsol:Q.solids Y= R ∪ insert x (W.ice v X):=by
  rw [W.z277 v X Y S hY hXY,hpartX,hpartY,hXrest]
 have hQfluid:Q.fluid Y= W.fluid Y+W.fluid X:=by
  change W.fluid Y+z21 (W.fluid X) Y Y=_
  simp [z21]
 have hxR:x∉R:=fun he => Finset.disjoint_left.mp (W.z35 hXY)
  (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
 have hIce:(∑ e∈W.ice v X,v e)≤(2/9:ℝ):=by
  have hh:((W.ice v X).card:ℝ)≤1:=by exact_mod_cast h.ice_unique X hX
  calc
   (∑ e∈W.ice v X,v e)≤∑ _e∈W.ice v X,(2/9:ℝ):=
    Finset.sum_le_sum (fun e he => le_of_lt (Finset.mem_filter.mp he).2.2)
   _=((W.ice v X).card:ℝ)*(2/9:ℝ):=by simp
   _≤2/9:=by linarith
 unfold z20
 rw [hQsol,hQfluid]
 exact z1250 R (W.ice v X) x (W.fluid Y) (W.fluid X) (z42 γ) v
  hRc hxR (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
  (Finset.mem_filter.mp hx).2 (fun e he => not_le.mpr (Finset.mem_filter.mp he).2.2)
  hfY hfX hIce (by rw [hsumR]; unfold z3 at hrem; linarith [hτ.2.1])
  (by rw [hXtail] at htail; exact le_of_lt htail)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z1388 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (hk:0 < k) (hcard:W.z0.card= k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y) (hbc:b≠c)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hlate:∀ e∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf e)
  (hice:W.ice v Y=∅)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.StageTwoCriticalCore v (k-1) γ∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ {a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.z2 v Y+1= W.z2 v Y∧
   Q.z3 v Y= W.z3 v X+W.z3 v Y-v a-(v b+v c)∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y)∧
   Q.ice v Y= W.ice v X:=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hS,hSp,hSc,hCV,hcount,hP,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 change Q.z2 v Y+3=_ at hcount
 change (Q.z5 v).card+3=_ at hP
 change Q.z3 v Y=_ at hCV
 change Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y) at hList
 have hfund:=h.z1387 W v hW X Y a b c hX hY hXY ha hb hc hpX hpY hbc har hlate hice hcmin hbmin hhalf
 change (5≤ W.z2 v Y→ 1≤ Q.z3 v Y)∧
  (Q.z3 v Y < 1→ W.z2 v Y=4∧
   z26 (Q.z3 v Y) < min (z187 γ) (1/27)∧Q.z20 v Y (z42 γ)) at hfund
 have hQ:Q.z6 v:=W.z189 v X Y S hW hX hY hXY hS
 have hsub:Q.live⊆W.live:=Finset.sdiff_subset
 have hReg:Q.registry= W.registry:=W.z119 v X S _ _
  (W.z236 S X Y hS)
 have hSolid:Q.z56 v:=W.z88 Q (IsPebble v) hsub hReg h.z33
 have hIceSolid:Q.IceSolid v:=W.z88 Q (IsIce v) hsub hReg h.ice_solid
 have hWater:Q.z48 v:=by
  intro e he hl
  have hr:=(W.z54 e).mpr ⟨hsub he,h.true_water e (hsub he) hl⟩
  rw [←hReg] at hr
  exact ((Q.z54 e).mp hr).2
 have hsol:Q.solids Y=(W.solids Y \ S) ∪ (W.solids X \ S):=
  W.z277 v X Y S hY hXY
 have hnot:∀ e∈S,¬ IsIce v e:=by
  intro e he
  have hh:=(Finset.mem_filter.mp (hSp he)).2
  exact fun hi => not_lt_of_ge hh hi.2
 have hIceY:Q.ice v Y= W.ice v X:=by
  ext e
  simp only [ice,Finset.mem_filter,hsol,Finset.mem_union,Finset.mem_sdiff]
  constructor
  ·rintro ⟨⟨he,_⟩ | ⟨he,_⟩,hi⟩
   ·have hm:e∈W.ice v Y:=Finset.mem_filter.mpr ⟨he,hi⟩
    rw [hice] at hm
    exact (Finset.notMem_empty _ hm).elim
   ·exact ⟨he,hi⟩
  ·rintro ⟨he,hi⟩
   exact ⟨Or.inr ⟨he,fun hh => hnot e hh hi⟩,hi⟩
 have hotherSol:∀ Z∈Q.z0,Z≠Y→ Q.solids Z= W.solids Z:=
  fun Z hZ he => W.z243 v X Y Z S hS hZ he
 have hotherVal:∀ Z∈Q.z0,Z≠Y→ Q.z3 v Z= W.z3 v Z∧Q.deficits Z= W.deficits Z:=
  fun Z hZ he => W.z223 v X Y Z S hS hZ he hW.2
 have hotherP:∀ Z∈Q.z0,Z≠Y→ Q.z2 v Z= W.z2 v Z:=by
  intro Z hZ he
  unfold z2 pebbles
  rw [hotherSol Z hZ he]
 have hotherPebs:∀ Z∈Q.z0,Z≠Y→ Q.pebbles v Z= W.pebbles v Z:=by
  intro Z hZ he
  unfold pebbles
  rw [hotherSol Z hZ he]
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have haGone:a∉Q.live:=by simp [Q,S]
 have hEarly:∀ Z∈Q.z0,∀ e∈Q.pebbles v Z,
   (z4 v W.live.toList).idxOf e < k→
   (z4 v Q.live.toList).idxOf e < k-1:=by
  intro Z hZ e he hr
  exact z336 W.live Q.live v v hsub (fun _ _ => le_rfl)
   e a ((Q.z8 Z e).mp (Finset.mem_filter.mp he).1).1 rfl haL haGone hr (by rw [har]; exact hk)
 obtain ⟨x,hx,hxa⟩:=Finset.exists_mem_ne (show 1 < (W.pebbles v X).card by change 1 < W.z2 v X; omega) a
 have hxY:x∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp hx).1 he
 have hxb:x≠b:=by rintro rfl; exact hxY (Finset.mem_filter.mp hb).1
 have hxc:x≠c:=by rintro rfl; exact hxY (Finset.mem_filter.mp hc).1
 have hxQ:x∈Q.pebbles v Y:=by
  apply Finset.mem_filter.mpr
  refine ⟨hsol ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩),(Finset.mem_filter.mp hx).2⟩
  simp [S,hxa,hxb,hxc]
 have hYQ:Y∈Q.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have hCore:Q.StageTwoCriticalCore v (k-1) γ:=by
  refine ⟨h.gamma_ge,by have hh:=h.pebbles_ge; omega,?_,hSolid,hIceSolid,hWater,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ
   by_cases he:Z=Y
   ·subst Z; omega
   ·rw [hotherP Z hZ he]; exact h.min_two Z (Finset.mem_of_mem_erase hZ)
  ·intro Z hZ
   by_cases he:Z=Y
   ·subst Z; rw [hIceY]; exact h.ice_unique X hX
   ·unfold ice
    rw [hotherSol Z hZ he]
    exact h.ice_unique Z (Finset.mem_of_mem_erase hZ)
  ·intro Z hZ hp e he
   by_cases hZY:Z=Y
   ·subst Z; omega
   ·apply hEarly Z hZ e he
    exact h.two_early Z (Finset.mem_of_mem_erase hZ) ((hotherP Z hZ hZY) ▸ hp) e
     ((hotherPebs Z hZ hZY) ▸ he)
  ·intro Z hZ hp
   by_cases hZY:Z=Y
   ·subst Z
    exact ⟨x,hxQ,hEarly Y hYQ x hxQ (h.two_early X hX hpX x hx)⟩
   ·obtain ⟨e,he,hr⟩:=h.three_early Z (Finset.mem_of_mem_erase hZ) ((hotherP Z hZ hZY) ▸ hp)
    have heQ:e∈Q.pebbles v Z:=(hotherPebs Z hZ hZY).symm ▸ he
    exact ⟨e,heQ,hEarly Z hZ e heQ hr⟩
  ·intro Z hZ hp
   by_cases he:Z=Y
   ·subst Z; omega
   ·rw [(hotherVal Z hZ he).1]
    exact h.two_clean Z (Finset.mem_of_mem_erase hZ) ((hotherP Z hZ he) ▸ hp)
  ·intro Z hZ hp
   by_cases he:Z=Y
   ·subst Z; exact hfund.1 (by omega)
   ·rw [(hotherVal Z hZ he).1]
    exact h.z104 Z (Finset.mem_of_mem_erase hZ) ((hotherP Z hZ he) ▸ hp)
  ·intro Z hZ hd
   by_cases he:Z=Y
   ·subst Z; have hh:=(hfund.2 hd).1; omega
   ·rw [hotherP Z hZ he]
    exact h.deficient_three Z (Finset.mem_of_mem_erase hZ) ((hotherVal Z hZ he).1 ▸ hd)
  ·intro Z hZ hd
   by_cases he:Z=Y
   ·subst Z
    have hnil:W.deficits Y=[]:=
     (z180 (hW.2 Y hY).1).mp (by
      rw [(hW.2 Y hY).2,(z71 _).mpr (h.z104 Y hY hpY)])
    have hpos:0 < z26 (Q.z3 v Y):=by
     rw [z26,max_eq_right (by linarith)]; linarith
    rw [hList,hnil]
    simp [z34,hpos]
   ·rw [(hotherVal Z hZ he).2]
    exact h.deficient_entry Z (Finset.mem_of_mem_erase hZ) ((hotherVal Z hZ he).1 ▸ hd)
  ·intro Z hZ hd
   by_cases he:Z=Y
   ·subst Z; exact le_of_lt (hfund.2 hd).2.1
   ·rw [(hotherVal Z hZ he).1]
    exact h.deficit_le Z (Finset.mem_of_mem_erase hZ) ((hotherVal Z hZ he).1 ▸ hd)
  ·intro Z hZ hd
   by_cases he:Z=Y
   ·subst Z; exact (hfund.2 hd).2.2
   ·have hp:=h.protection Z (Finset.mem_of_mem_erase hZ) ((hotherVal Z hZ he).1 ▸ hd)
    unfold z20 at hp ⊢
    rw [hotherSol Z hZ he,W.z441 v X Y Z S he]
    exact hp
  ·change z10 (W.live \ S).toList v 0 < _
   rw [z89]
   exact (z91 W.live.toList v _
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·exact h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hsub
    (fun _ _ => le_rfl) (z197 Q.live v γ)
    ⟨a,haL,haGone,by rw [har]; exact hk⟩
 refine ⟨hQ,hCore,?_,hReg,rfl,hP,by change Q.z2 v Y+1=_; omega,hCV,hList,hIceY⟩
 change (W.z0.erase X).card=k-1
 rw [Finset.card_erase_of_mem hX,hcard]
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z601 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ):Prop:=
 ∃ G n a X Y b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?= some a∧
  a∈G.pebbles u X∧G.z2 u X=2∧
  Y∈G.z0∧Y≠X∧4≤ G.z2 u Y∧
  (∀ e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e)∧
  G.ice u Y=∅∧b∈G.pebbles u Y∧c∈G.pebbles u Y∧b≠c∧
  (∀ e∈G.pebbles u Y,u c≤ u e)∧
  (∀ e∈G.pebbles u Y,e≠c→ u b≤ u e)∧
  Q= G.z11 u X {a,b,c} (fun _ => Y) (z21 (G.fluid X) Y)∧
  Q.registry= W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  Q.ice u Y= G.ice u X∧
  Q.z2 u Y+1= G.z2 u Y∧
  Q.z3 u Y= G.z3 u X+G.z3 u Y-u a-(u b+u c)∧
  Q.deficits Y= z34 (G.deficits Y) (Q.z3 u Y)
theorem z39.z757 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) (hk:1 < A.card)
  (htest:W.z389 v= true) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z601 v A.card Q u∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e):=by
 classical
 obtain ⟨a,X,hlookup,ha,hX,hpX,har,hhigh⟩:=
  W.z1222 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,hGw,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hpGX:G.z2 u X=2:=(congrArg Finset.card (hGpebs X)).trans hpX
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hcardG:G.z0.card= A.card:=by rw [hGc,hc]
 obtain ⟨Y,hY,hYX,hpY,hlate⟩:=G.z839 u A.card hG.1 hCore.z33
  hcardG (by have hh:=hCore.pebbles_ge; omega) hCore.min_two hCore.two_early hCore.three_early X hGX hpGX
 have hice:=hNorm Y hY hpY
 obtain ⟨b,hb,c,hcc,hbc,hbr,hcmin,hbmin,hhalf⟩:=G.z333 u Y hG.1 hpY
 have haL:=((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1
 have hbL:=((G.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((G.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hbrpos:0 < (z4 u G.live.toList).idxOf b:=by have hh:=hlate b hb; omega
 have hcr:(z4 u G.live.toList).idxOf c < (G.z5 u).card:=
  (G.z64 u c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ) < z10 G.live.toList u 0:=by
  rw [←harG,G.z60 u a haL,htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,hcdom⟩:=G.z351 u w α i A U hi hα hGv hmaximal
  (by have hh:=hCore.pebbles_ge; omega) hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 u G.live.toList) a b c ell t
  (z145 U) (z38 u G.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) harG hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=G.z11 u X {a,b,c} (fun _ => Y) (z21 (G.fluid X) Y)
 obtain ⟨hQ,hQcore,hCard,hReg,hLive,hP,hCount,hVal,hList,hIceY⟩:=
  hCore.z1388 G u hG (by omega) hcardG X Y a b c hGX hY hYX.symm
   hGa hb hcc hpGX hpY hbc harG hlate hice hcmin hbmin hhalf
 have hQv:Q.z7 u w i nextU:=G.z117 u X {a,b,c}
  (fun _ => Y) (z21 (G.fluid X) Y) step i ho hn hGv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hnext ▸ hQcore,hi⟩
  ·obtain ⟨he,_,hD,_⟩:=hQcore.lastIce Q u hQ (by omega) hi
   exact Or.inr (hnext ▸ (he ▸ hD))
 refine ⟨Q,u,⟨G,n,a,X,Y,b,c,htrace,hnb,hlookup,hGa,hpGX,hY,hYX,hpY,hlate,hice,hb,hcc,hbc,
  hcmin,hbmin,rfl,hReg.trans htrace.registry,hIceY,hCount,hVal,hList⟩,hQ,hQv,hMode,
  hnext ▸ hCard,?_,?_,hdec,fun e he => htrace.z118 e he⟩
 ·rw [hLive,hGl]; exact Finset.sdiff_subset
 ·rwa [hGp] at hP
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z120 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id):z1 Id C:=
 if e∈W.solids Z then W else
  W.exchange v Z ((W.location e).getD Z) ∅ {e} (v e)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z474 (W:z1 Id C) (v:Id→ ℝ)
  (M:z1 Id C) (u:Id→ ℝ) (a:Id) (Y:C):Prop:=
 ∃G n X y,z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  (¬∃Z∈W.z0,W.z2 v Z=3∧W.ice v Z=∅)∧
  G.z2 u X=3∧(G.ice u X).Nonempty∧G.z2 u Y=2∧
  z44 (G.solids Y) u y∧
  M=G.exchange u Y X {y} {a} (u a-u y)∧G.z55 M u Y∧
  y∈M.pebbles u X∧(z4 u M.live.toList).idxOf y<W.z0.card∧
  (∀Z,M.ice u Z=G.ice u Z)∧
  M.fluid Y=G.fluid Y-(u a-u y)∧M.fluid X=G.fluid X+(u a-u y)∧0<M.fluid Y∧
  M.registry=W.registry ∪ (W.liveIce v\G.liveIce u)∧
  (∀Z∈M.z0,M.deficits Z=W.deficits Z)
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
@[simp] theorem z774 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id) :
  (W.z127 v X ids r q).live= W.live:=by
 classical
 unfold z127
 split
 ·split
  ·rfl
  ·split <;> rfl
 ·rfl
noncomputable def z423 (W:z1 Id C) (v:Id→ ℝ)
  (Y B:C) (xi largest:Id):z1 Id C:=
 W.exchange v Y B {largest} {xi} (v xi-v largest)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z602 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (X Y:C) (a q iceId:Id) (ell t:ℕ) (T:z1 Id C):Prop:=
 ∃b c,
  let M:=W.z73 v X Y iceId q
  let Q:=M.z84 v X Y (z4 v W.live.toList) ell t b c
  (T=Q∧∃e∈Q.pebbles v Y,(z4 v Q.live.toList).idxOf e<k-1)∨
  (∃xi B largest,(z4 v W.live.toList).idxOf xi=k∧
   xi∈Q.pebbles v B∧(z4 v Q.live.toList).idxOf xi<k-1∧
   a∉Q.live∧b∉Q.live∧Q.z2 v B≠2∧
   (Q.z2 v B=3→ ∃e∈Q.pebbles v B,e≠xi∧(z4 v Q.live.toList).idxOf e<k-1)∧
   z44 (Q.solids Y) v largest∧v xi-v largest<Q.fluid Y∧
   T=Q.z423 v Y B xi largest)
def z605 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G n a X Y q iceId,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  W.z80 v=some Y∧G.z80 u=some Y∧
  G.z2 u X=2∧iceId∈G.ice u X∧G.z2 u Y=4∧G.ice u Y=∅∧
  q∈G.pebbles u Y∧(∀e∈G.pebbles u Y,u q≤u e)∧
  (∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e)∧
  k<(z4 u G.live.toList).idxOf q∧
  G.z602 u k X Y a q iceId ell t Q∧
  Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀Z∈Q.z0,Q.deficits Z=z34 (G.deficits Z) (Q.z3 u Z))
def z604 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G n a X Y e q b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧W.z80 v=some Y∧
  G.z80 u=some Y∧G.z2 u X=2∧e∈G.ice u X∧G.z2 u Y=4∧G.ice u Y=∅∧
  q∈G.pebbles u Y∧(∀f∈G.pebbles u Y,u q≤u f)∧
  let M:=G.z73 u X Y e q
  let ids:=z4 u M.live.toList
  let R:=M.z74 u X ids ell t b c
  M.z2 u Y=3∧M.ice u Y={e}∧
  M.fluid X=G.fluid X-(u q-u e)∧M.fluid Y=G.fluid Y+(u q-u e)∧
  Q=M.z84 u X Y ids ell t b c∧
  Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀Z∈Q.z0,Q.z3 u Z=M.z3 u Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z=z34 (M.deficits Z)
    (M.z3 u Z+z21 (R.fluid X) Y Z))
def z603 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃ G g n a X Y e q N n' b c,
  z79 W v G g n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧W.z80 v=some Y∧
  G.z2 g X=2∧e∈G.ice g X∧5≤G.z2 g Y∧G.ice g Y=∅∧
  q∈G.pebbles g Y∧(∀f∈G.pebbles g Y,g q≤g f)∧
  let M:=G.z73 g X Y e q
  z79 M g N u n'∧n'≤(M.liveIce g).card∧
  M.fluid X=G.fluid X-(g q-g e)∧M.fluid Y=G.fluid Y+(g q-g e)∧
  let ids:=z4 u N.live.toList
  let R:=N.z74 u X ids ell t b c
  Q=N.z84 u X Y ids ell t b c∧
  Q.registry=(W.registry ∪ (W.liveIce v\G.liveIce g)) ∪ (M.liveIce g\N.liveIce u)∧
  (∀Z∈Q.z0,Q.z3 u Z=N.z3 u Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z=z34 (N.deficits Z) (N.z3 u Z+z21 (R.fluid X) Y Z))
def z599 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (X Y:C) (a q:Id) (ell t:ℕ) (T:z1 Id C):Prop:=
 ∃b c,
  let M:=W.z120 v X q
  let Q:=M.z84 v X Y (z4 v W.live.toList) ell t b c
  (T=Q∧∃e∈Q.pebbles v Y,(z4 v Q.live.toList).idxOf e<k-1)∨
  (∃xi B largest,(z4 v W.live.toList).idxOf xi=k∧
   xi∈Q.pebbles v B∧(z4 v Q.live.toList).idxOf xi<k-1∧
   a∉Q.live∧b∉Q.live∧Q.z2 v B≠2∧
   (Q.z2 v B=3→ ∃e∈Q.pebbles v B,e≠xi∧(z4 v Q.live.toList).idxOf e<k-1)∧
   z44 (Q.solids Y) v largest∧v xi-v largest<Q.fluid Y∧
   T=Q.z423 v Y B xi largest)
def z473 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G n a X Y q,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  W.z80 v=some Y∧G.z80 u=some Y∧
  G.z2 u X=2∧G.ice u X=∅∧G.z2 u Y=4∧G.ice u Y=∅∧
  q∈G.pebbles u Y∧(∀e∈G.pebbles u Y,u q≤u e)∧
  (∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e)∧
  k<(z4 u G.live.toList).idxOf q∧
  G.z599 u k X Y a q ell t Q∧
  Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀Z∈Q.z0,Q.deficits Z=z34 (G.deficits Z) (Q.z3 u Z))
def z472 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃ G n a X Y q b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?= some a∧W.z80 v= some Y∧
  G.z2 u X=2∧G.ice u X=∅∧G.z2 u Y=4∧G.ice u Y=∅∧
  q∈G.pebbles u Y∧(∀ e∈G.pebbles u Y,u q≤ u e)∧
  let M:=G.z120 u X q
  let ids:=z4 u M.live.toList
  let R:=M.z74 u X ids ell t b c
  Q= M.z84 u X Y ids ell t b c∧
  M.fluid X= G.fluid X-u q∧M.fluid Y= G.fluid Y+u q∧
  Q.registry= W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀ Z∈Q.z0,
   Q.z3 u Z= M.z3 u Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z= z34 (M.deficits Z)
    (M.z3 u Z+z21 (R.fluid X) Y Z))
def z471 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃ G n a X Y q b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?= some a∧W.z80 v= some Y∧
  G.z2 u X=2∧G.ice u X=∅∧5≤ G.z2 u Y∧G.ice u Y=∅∧
  q∈G.pebbles u Y∧(∀ e∈G.pebbles u Y,u q≤ u e)∧
  let M:=G.z120 u X q
  let ids:=z4 u M.live.toList
  let R:=M.z74 u X ids ell t b c
  Q= M.z84 u X Y ids ell t b c∧
  M.fluid X= G.fluid X-u q∧M.fluid Y= G.fluid Y+u q∧
  Q.registry= W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀ Z∈Q.z0,
   Q.z3 u Z= M.z3 u Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z= z34 (M.deficits Z)
    (M.z3 u Z+z21 (R.fluid X) Y Z))
def z533 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 (W.z471 v Q u ell t∨W.z472 v Q u ell t∨
  W.z473 v k Q u ell t)∨
 (W.z603 v Q u ell t∨W.z604 v Q u ell t∨
  W.z605 v k Q u ell t)
def z860 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃M g a Y,W.z474 v M g a Y∧
  M.z533 g k Q u ell t∧
  (∀e∈W.live,IsPebble v e→
   (z4 g M.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)∧
  (∀ (H:z1 Id C) (r:Id→ ℝ) (n:ℕ),z79 M g H r n→
   ∀e∈W.live,IsPebble v e→
    (z4 r H.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)
def z707 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G n a X Y y Z b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  G.z2 u X=3∧(G.ice u X).Nonempty∧G.z2 u Y=3∧G.ice u Y=∅∧
  z44 (G.solids Y) u y∧
  let M:=G.exchange u Y X {y} {a} (u a-u y)
  let ids:=z4 u M.live.toList
  let R:=M.z74 u Y ids ell t b c
  Q=M.z84 u Y Z ids ell t b c∧
  G.z55 M u Y∧(∀B,M.ice u B=G.ice u B)∧
  M.fluid Y=G.fluid Y-(u a-u y)∧M.fluid X=G.fluid X+(u a-u y)∧
  (z4 u M.live.toList).idxOf y<W.z0.card∧
  Q.registry=W.registry ∪ (W.liveIce v\G.liveIce u)∧
  (∀B∈Q.z0,Q.z2 u B=M.z2 u B∧
   Q.z3 u B=M.z3 u B+z21 (R.fluid Y) Z B∧
   Q.deficits B=z34 (M.deficits B)
    (M.z3 u B+z21 (R.fluid Y) Z B))
def z705 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃ G n a X Y b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  G.z2 u X=3∧G.ice u X=∅∧
  Y∈G.z0∧X≠Y∧
  let ids:=z4 u G.live.toList
  let R:=G.z74 u X ids ell t b c
  Q=G.z84 u X Y ids ell t b c∧
  Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
  (∀Z∈Q.z0,Q.z2 u Z=G.z2 u Z∧
   Q.z3 u Z=G.z3 u Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z=z34 (G.deficits Z)
    (G.z3 u Z+z21 (R.fluid X) Y Z))
def z704 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G n a X Y y Z b c,
  z79 W v G u n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  (¬∃B∈W.z0,W.z2 v B=2)∧
  4≤G.z2 u X∧G.ice u X=∅∧G.z2 u Y=3∧G.ice u Y=∅∧
  z44 (G.solids Y) u y∧
  let M:=G.z101 u X Y a y
  let ids:=z4 u M.live.toList
  let R:=M.z74 u Y ids ell t b c
  Q=M.z84 u Y Z ids ell t b c∧
  (5≤G.z2 u X→ M.fluid X=0)∧
  (∀B,M.ice u B=G.ice u B)∧
  M.fluid X=max 0 (1-((∑e∈G.solids X,u e)-u a+u y))∧
  M.fluid Y=G.fluid Y+G.z139 u X a y∧
  (∀B∈M.z0,M.deficits B=z34 (G.deficits B) (M.z3 u B))∧
  Q.registry=W.registry ∪ (W.liveIce v\G.liveIce u)∧
  (∀B∈Q.z0,Q.z2 u B=M.z2 u B∧
   Q.z3 u B=M.z3 u B+z21 (R.fluid Y) Z B∧
   Q.deficits B=z34 (M.deficits B)
    (M.z3 u B+z21 (R.fluid Y) Z B))
def z858 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃G g n X Y a y,
  z79 W v G g n∧n≤(W.liveIce v).card∧
  (z4 v W.live.toList)[0]?=some a∧
  4≤G.z2 g X∧G.ice g X=∅∧G.z2 g Y=2∧
  z44 (G.solids Y) g y∧
  let M:=G.z101 g X Y a y
  (∀B,M.ice g B=G.ice g B)∧
  M.fluid X=max 0 (1-((∑e∈G.solids X,g e)-g a+g y))∧
  M.fluid Y=G.fluid Y+G.z139 g X a y∧
  (5≤G.z2 g X→ M.fluid X=0)∧
  (∀B∈M.z0,M.deficits B=z34 (G.deficits B) (M.z3 g B))∧
  M.registry=W.registry ∪ (W.liveIce v\G.liveIce g)∧
  (∀e∈W.live,IsPebble v e→
   (z4 g M.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)∧
  (∀ (N:z1 Id C) (r:Id→ ℝ) (j:ℕ),z79 M g N r j→
   ∀e∈W.live,IsPebble v e→
    (z4 r N.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)∧
  M.z533 g k Q u ell t
def z706 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 W.z533 v k Q u ell t∨W.z705 v Q u ell t∨
  W.z707 v Q u ell t∨W.z860 v k Q u ell t∨
  W.z704 v Q u ell t∨W.z858 v k Q u ell t
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1644 (W G:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.StageTwoCriticalCore v k frozen) (hW:W.z6 v)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hS:S⊆G.solids X)
  (hγ:∀ c∈G.z0.erase X,0≤γ c)
  (hQ:(G.z11 v X S route γ).z6 v)
  (hP:3*(k-1)≤((G.z11 v X S route γ).z5 v).card)
  (hiceCap:∀ c∈(G.z11 v X S route γ).z0,
   (((G.z11 v X S route γ).ice v c).card≤1))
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
 have hrem:∀ e∈G.solids X \ T,(4/27:ℝ)≤ v e:=by
  intro e hem
  obtain ⟨hes,_⟩:=Finset.mem_sdiff.mp hem
  by_contra hv
  have hl:v e < (4/27:ℝ):=lt_of_not_ge hv
  have hp:¬IsPebble v e:=by change ¬(2/9:ℝ)≤ v e; linarith
  have hel:e∈W.live:=he.live ▸ ((G.z8 X e).mp hes).1
  have hloc:=(G.z8 X e).mp hes |>.2
  rw [he.nonpebbleLocations e hp,h.true_water e hel hl] at hloc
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
   change (4/27:ℝ)≤ v e at hp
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
 refine ⟨h.gamma_ge,hP,fun c hc => (h.min_two c (hcW c hc)).trans (hpLe c hc),hqp,hqi,hqt,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact hiceCap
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
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z958 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (hk:0 < k) (hcard:W.z0.card=k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hIceSafe:W.ice v X=∅∨W.ice v Y=∅) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.StageTwoCriticalCore v (k-1) γ∧Q.z0.card=k-1∧
   Q.registry=W.registry∧Q.live=W.live\{a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.ice v Y= W.ice v Y ∪ W.ice v X:=by
 classical
 let S:=({a,b,c}:Finset Id)
 let f:=z21 (W.fluid X) Y
 let Q:=W.z11 v X S (fun _ => Y) f
 have hS:S⊆W.solids X:=by
  intro e he
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact (Finset.mem_filter.mp ha).1
  ·exact (Finset.mem_filter.mp hb).1
  ·exact (Finset.mem_filter.mp hc).1
 have hSp:S⊆W.z5 v:=by
  intro e he
  have hel:=((W.z8 X e).mp (hS he)).1
  have hp:IsPebble v e:=by
   simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl | rfl
   ·exact (Finset.mem_filter.mp ha).2
   ·exact (Finset.mem_filter.mp hb).2
   ·exact (Finset.mem_filter.mp hc).2
  exact Finset.mem_filter.mpr ⟨hel,hp⟩
 have hSc:S.card=3:=by simp [S,hab,hac,hbc]
 have hQ:Q.z6 v:=W.z189 v X Y S hW hX hY hXY
  (hS.trans Finset.subset_union_left)
 have hsub:Q.live⊆W.live:=Finset.sdiff_subset
 have hReg:Q.registry=W.registry:=W.z119 v X S _ _
  (W.z190 S X hS)
 have hf:∀ Z∈W.z0.erase X,0≤ f Z:=
  fun Z _ => z202 _ _ _ (hW.1.z43 X hX)
 have hsol:∀ Z∈Q.z0,Q.solids Z= W.solids Z ∪ ((W.solids X\S).filter (fun _ => Y=Z)):=by
  intro Z hZ
  rw [W.z226,W.z186 X S (fun _ => Y) f hZ,
   Finset.sdiff_eq_self_of_disjoint ((W.z35 (Finset.mem_erase.mp hZ).1).mono_right hS)]
 have hpebSub:∀ Z∈Q.z0,W.pebbles v Z⊆Q.pebbles v Z:=by
  intro Z hZ e he
  exact Finset.mem_filter.mpr ⟨hsol Z hZ ▸ Finset.mem_union_left _ (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
 have hpLe:∀ Z∈Q.z0,W.z2 v Z≤ Q.z2 v Z:=
  fun Z hZ => Finset.card_le_card (hpebSub Z hZ)
 have hnotS:∀ e,IsIce v e→ e∉S:=by
  intro e hi hs
  exact not_lt_of_ge (Finset.mem_filter.mp (hSp hs)).2 hi.2
 have hIceQ:∀ Z∈Q.z0,Q.ice v Z= W.ice v Z ∪ (W.ice v X).filter (fun _ => Y=Z):=by
  intro Z hZ
  ext e
  simp only [ice,Finset.mem_filter,hsol Z hZ,Finset.mem_union,Finset.mem_sdiff]
  have hn:=hnotS e
  tauto
 have hIceY:Q.ice v Y=W.ice v Y ∪ W.ice v X:=by
  rw [hIceQ Y (Finset.mem_erase.mpr ⟨hXY.symm,hY⟩)]
  simp
 have hcap:∀ Z∈Q.z0,(Q.ice v Z).card≤1:=by
  intro Z hZ
  by_cases hZY:Z=Y
  ·subst Z
   rw [hIceY]
   rcases hIceSafe with hh | hh
   ·rw [hh,Finset.union_empty]; exact h.ice_unique Y hY
   ·rw [hh,Finset.empty_union]; exact h.ice_unique X hX
  ·rw [hIceQ Z hZ]
   simp only [Ne.symm hZY,Finset.filter_false,Finset.union_empty]
   exact h.ice_unique Z (Finset.mem_of_mem_erase hZ)
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have haGone:a∉Q.live:=by simp [Q,S]
 have hEarly:∀ Z∈Q.z0,∀ e∈Q.pebbles v Z,
   (z4 v W.live.toList).idxOf e<k→ (z4 v Q.live.toList).idxOf e<k-1:=by
  intro Z hZ e he hr
  exact z336 W.live Q.live v v hsub (fun _ _ => le_rfl)
   e a ((Q.z8 Z e).mp (Finset.mem_filter.mp he).1).1 rfl haL haGone hr (by rw [har]; exact hk)
 have hTwo:∀ Z∈Q.z0,Q.z2 v Z=2→ ∀e∈Q.pebbles v Z,(z4 v Q.live.toList).idxOf e<k-1:=by
  intro Z hZ hp e he
  have hpold:W.z2 v Z=2:=by have hh:=h.min_two Z (Finset.mem_of_mem_erase hZ); have hh':=hpLe Z hZ; omega
  have hpeq:W.pebbles v Z=Q.pebbles v Z:=Finset.eq_of_subset_of_card_le (hpebSub Z hZ)
   (by change Q.z2 v Z≤W.z2 v Z; omega)
  exact hEarly Z hZ e he (h.two_early Z (Finset.mem_of_mem_erase hZ) hpold e (hpeq ▸ he))
 have hThree:∀ Z∈Q.z0,Q.z2 v Z=3→ ∃e∈Q.pebbles v Z,(z4 v Q.live.toList).idxOf e<k-1:=by
  intro Z hZ hp
  have hpold:W.z2 v Z=2∨W.z2 v Z=3:=by
   have hh:=h.min_two Z (Finset.mem_of_mem_erase hZ); have hh':=hpLe Z hZ; omega
  have hex:∃e∈W.pebbles v Z,(z4 v W.live.toList).idxOf e<k:=by
   rcases hpold with hh | hh
   ·obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Z).card by change 0<W.z2 v Z; omega)
    exact ⟨e,he,h.two_early Z (Finset.mem_of_mem_erase hZ) hh e he⟩
   ·exact h.three_early Z (Finset.mem_of_mem_erase hZ) hh
  obtain ⟨e,he,hr⟩:=hex
  have heQ:=hpebSub Z hZ he
  exact ⟨e,heQ,hEarly Z hZ e heQ hr⟩
 have hP:(Q.z5 v).card+3=(W.z5 v).card:=by
  rw [W.z246 Q v S rfl,Finset.card_sdiff_of_subset hSp,hSc]
  have hh:=Finset.card_le_card hSp; rw [hSc] at hh; omega
 have hFront:=h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hsub
  (fun _ _ => le_rfl) (z197 Q.live v γ) ⟨a,haL,haGone,by rw [har]; exact hk⟩
 have hCore:Q.StageTwoCriticalCore v (k-1) γ:=W.z1644 W v h hW X S
  (fun _ => Y) f (z113.refl W v X) hW hS hf hQ
  (by change 3*(k-1)≤(Q.z5 v).card; have hh:=h.pebbles_ge; omega) hcap hTwo hThree hFront
 refine ⟨hQ,hCore,?_,hReg,rfl,hP,hIceY⟩
 change (W.z0.erase X).card=k-1
 rw [Finset.card_erase_of_mem hX,hcard]
theorem StageTwoCriticalCore.z1383
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z28 v)
  (hc:W.z0.card=k) (hk:1<k) (X:C) (hX:X∈W.z0)
  (_hpX:3≤W.z2 v X)
  (hNorm:∀Y∈W.z0,4≤W.z2 v Y→ W.ice v Y=∅) :
  (∃Y∈W.z0,Y≠X∧(W.ice v X=∅∨W.ice v Y=∅))∨W.z218 v:=by
 classical
 by_cases he:W.ice v X=∅
 ·have hpos:0<(W.z0.erase X).card:=by rw [Finset.card_erase_of_mem hX,hc]; omega
  obtain ⟨Y,hY⟩:=Finset.card_pos.mp hpos
  exact Or.inl ⟨Y,Finset.mem_of_mem_erase hY,(Finset.mem_erase.mp hY).1,Or.inl he⟩
 by_cases hfound:∃Y∈W.z0,Y≠X∧W.ice v Y=∅
 ·obtain ⟨Y,hY,hne,hIce⟩:=hfound
  exact Or.inl ⟨Y,hY,hne,Or.inr hIce⟩
 have hIce:∀Y∈W.z0,(W.ice v Y).Nonempty:=by
  intro Y hY
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hz
  by_cases hYX:Y=X
  ·subst Y; exact he hz
  ·exact hfound ⟨Y,hY,hYX,hz⟩
 have hUpper:∀Y∈W.z0,W.z2 v Y≤3:=by
  intro Y hY
  by_contra hh
  exact (hIce Y hY).ne_empty (hNorm Y hY (by omega))
 have hThree:∀Y∈W.z0,W.z2 v Y=3:=by
  intro Y hY
  by_contra hh
  have hlt:W.z2 v Y<3:=lt_of_le_of_ne (hUpper Y hY) hh
  have hs:=Finset.sum_lt_sum hUpper ⟨Y,hY,hlt⟩
  rw [W.z529 v hW h.z33] at hs
  simp only [Finset.sum_const,smul_eq_mul,hc] at hs
  have hp:=h.pebbles_ge
  omega
 exact Or.inr (fun Y hY => Or.inr ⟨hThree Y hY,hIce Y hY⟩)
theorem StageTwoCriticalCore.z959 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z28 v)
  (hc:W.z0.card=k) (hk:1<k) (X:C) (hX:X∈W.z0)
  (hpX:3≤W.z2 v X)
  (hNorm:∀Y∈W.z0,4≤W.z2 v Y→ W.ice v Y=∅)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (hv:W.z7 v w i U) :
  (∃Y∈W.z0,Y≠X∧(W.ice v X=∅∨W.ice v Y=∅))∨
   (z37.z66 W).z102 v w i U k:=by
 rcases h.z1383 W v hW hc hk X hX hpX hNorm with hY | hSat
 ·exact Or.inl hY
 ·exact Or.inr (hSat.z548 W v w i U k hW hc hv h.pebbles_ge h.z33 h.true_water)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z600 (W:z1 Id C) (v:Id→ ℝ)
  (Q:z1 Id C) (u:Id→ ℝ):Prop:=
 ∃ G g n X Y a b c P n',
  z79 W v G g n∧n≤(W.liveIce v).card∧
  X∈G.z0∧Y∈G.z0∧X≠Y∧
  a∈G.pebbles g X∧b∈G.pebbles g X∧c∈G.pebbles g X∧
  a≠b∧a≠c∧b≠c∧(z4 g G.live.toList).idxOf a=0∧
  (G.ice g X=∅∨G.ice g Y=∅)∧
  (∀e∈G.pebbles g X,e≠a→ (z4 g G.live.toList).idxOf b≤(z4 g G.live.toList).idxOf e)∧
  (∀e∈G.pebbles g X,e≠a→ e≠b→ (z4 g G.live.toList).idxOf c≤(z4 g G.live.toList).idxOf e)∧
  P= G.z11 g X {a,b,c} (fun _ => Y) (z21 (G.fluid X) Y)∧
  P.ice g Y= G.ice g Y ∪ G.ice g X∧
  z79 P g Q u n'∧n'≤(P.liveIce g).card∧
  Q.registry=(W.registry ∪ (W.liveIce v\G.liveIce g)) ∪ (P.liveIce g\Q.liveIce u)
theorem StageTwoCriticalCore.z954 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z28 v)
  (hk:0<k) (hhigh:(1/3:ℝ)<z10 W.live.toList v 0) :
  ∃ a X,(z4 v W.live.toList)[0]?=some a∧a∈W.pebbles v X∧
   X∈W.z0∧2≤W.z2 v X∧
   (z4 v W.live.toList).idxOf a=0∧(1/3:ℝ)<v a:=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hXloc⟩:=h.z33 a haL hpa
 have hX:=hW.location_mem a haL X hXloc
 have hv:=W.z60 v a haL
 rw [show (z4 v W.live.toList).idxOf a=0 from har] at hv
 exact ⟨a,X,ha,Finset.mem_filter.mpr ⟨(W.z8 X a).mpr ⟨haL,hXloc⟩,hpa⟩,
  hX,h.min_two X hX,har,hv ▸ hhigh⟩
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id:Type u} {C:Type v} {ι:Type s}
 [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z39.z1382 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (X:C) (a:Id) (hX:X∈W.z0) (ha:a∈W.pebbles v X)
  (hpX:3≤W.z2 v X) (har:(z4 v W.live.toList).idxOf a=0)
  (hhigh:(1/3:ℝ)<v a) :
  z147.{u} w i A U∨
   ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z600 v Q u∧
    Q.z6 u∧Q.z7 u w i nextU∧
    (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
    Q.z0.card=nextA.card∧Q.live⊆W.live∧
    (Q.z5 u).card+3=(W.z5 v).card∧
    (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 obtain ⟨G,g,n0,htr,hnb,hG,hCore,hGv,hGl,hGc,hGp,hGP,_,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGa:a∈G.pebbles g X:=(hGp X).symm ▸ ha
 have hpc:3≤G.z2 g X:=by unfold z2; rw [hGp X]; exact hpX
 have harG:(z4 g G.live.toList).idxOf a=0:=
  (htr.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hhighG:(1/3:ℝ)<g a:=by rw [htr.z118 a (Finset.mem_filter.mp ha).2]; exact hhigh
 have hcardG:G.z0.card=A.card:=by rw [hGc,hc]
 by_cases hSat:G.z218 g
 ·have hDense:=hSat.z548 G g w i U A.card hG.1 hcardG hGv
   hCore.pebbles_ge hCore.z33 hCore.true_water
  exact Or.inl (z147.of_view (z37.z66 G) g w i A U hDense)
 rcases hCore.z959 G g hG.1 hcardG hk X hGX hpc hNorm w i U hGv with ⟨Y,hY,hYX,hSafe⟩ | hDense
 swap
 ·exact Or.inl (z147.of_view (z37.z66 G) g w i A U hDense)
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨_,ht,_⟩:=step.selection.z143 hranks hk
 have hranks':step.ranks=z99 A.card ell:=by simpa only [z99,ht] using! hranks
 obtain ⟨b,hb,c,hcc,hab,hac,hbc,hminb,hminc,⟨cert⟩⟩:=G.z593 g A U X a ell i hi hα hGv
  (by have hh:=hCore.pebbles_ge; omega) hGa hpc harG hhighG hmaximal
 let P:=G.z11 g X {a,b,c} (fun _ => Y) (z21 (G.fluid X) Y)
 obtain ⟨hP,hPcore,hCard,hReg,hLive,hCount,hIce⟩:=hCore.z958 G g hG (by omega) hcardG
  X Y a b c hGX hY hYX.symm hGa hb hcc hab hac hbc harG hSafe
 have hPv:P.z7 g w i nextU:=G.z117 g X {a,b,c} (fun _ => Y)
  (z21 (G.fluid X) Y) step i ho hn hGv
  (by simpa only [hranks',z27,List.mem_toFinset] using! cert)
 have hnext:A.card-1=nextA.card:=by have hh:=step.z46; omega
 obtain ⟨Q,u,n1,htr1,hnb1,hQ,hQcore,hQv,hQl,hQc,hQp,hQP,_,hdec1,_⟩:=
  hPcore.z225 P g hP w i nextU hPv
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hiQ:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hnext ▸ hQcore,hiQ⟩
  ·obtain ⟨he,_,hD,_⟩:=hQcore.lastIce Q u hQ (by omega) hiQ
   exact Or.inr (hnext ▸ (he ▸ hD))
 have hreg:Q.registry=(W.registry ∪ (W.liveIce v\G.liveIce g)) ∪ (P.liveIce g\Q.liveIce u):=by
  rw [htr1.registry,hReg,htr.registry]
 refine Or.inr ⟨Q,u,⟨G,g,n0,X,Y,a,b,c,P,n1,htr,hnb,hGX,hY,hYX.symm,hGa,hb,hcc,hab,hac,hbc,harG,
  hSafe,hminb,hminc,rfl,hIce,htr1,hnb1,hreg⟩,hQ,hQv,hMode,?_,?_,?_,fun e => (hdec1 e).trans (hdec e),?_⟩
 ·rw [hQc,hCard,hnext]
 ·rw [hQl,hLive,hGl]; exact Finset.sdiff_subset
 ·rw [hQP]
  rwa [hGP] at hCount
 ·intro e he
  have hg:=htr.z118 e he
  have hp:IsPebble g e:=by simpa only [IsPebble,hg] using! he
  exact (htr1.z118 e hp).trans hg
end z1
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
 [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z15.caseCrit [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (bound:¬ z10 W.live.toList v 0≤1/3) :
  z286.{u} C w i nextA nextU∨z147.{u} w i A U:=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 have hI:W.z39 v A.card γ:=h
 have pack (Q:z1 Id C) (x:Id→ ℝ)
   (hQ:Q.z6 x) (hQV:Q.z7 x w i nextU)
   (hQC:Q.z0.card=nextA.card)
   (hMode:Q.z39 x nextA.card γ∨Q.z32 x nextA.card γ) :
   z286.{u} C w i nextA nextU:=by
  rcases hMode with hMode|hMode
  ·exact ⟨Id,inferInstance,Q,x,.critical γ,hQ,hQV,hQC,hMode⟩
  ·exact ⟨Id,inferInstance,Q,x,.cleanOrigin γ,hQ,hQV,hQC,hMode⟩
 have hhigh:=lt_of_not_ge bound
 ·obtain ⟨a,X,hlookup,ha,hX,hmin,har,hhigha⟩:=
   hI.toStageTwoCriticalCore.z954 W v hW.1 (by omega) hhigh
  by_cases hp:W.z2 v X=2
  ·have hloc:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).2
   have ht:W.z389 v=true:=by
    simp only [z389,hlookup,hloc,decide_eq_true_eq]
    exact ⟨hhigha,hp⟩
   obtain ⟨Q,x,_,hQ,hQV,hMode,hQC,_,_,_,_⟩:=
    z39.z757 W v step ell t hranks i hi hα ho hn hW hI hc hv hk ht
   exact Or.inl (pack Q x hQ hQV hQC hMode)
  ·rcases hI.z1382 W v step ell t hranks i hi hα ho hn hW hc hv hk
    X a hX ha (by omega) har hhigha with hDense | ⟨Q,x,_,hQ,hQV,hMode,hQC,_,_,_,_⟩
   ·exact Or.inr hDense
   ·exact Or.inl (pack Q x hQ hQV hQC hMode)

end z1
end MM
end

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1.H4 := by
 intro n m eps he hs x ho hn C dc A U i a r hi ha hm k L V l
 letI inst:z1154:=⟨eps,he,hs⟩
 let w:z9 (Fin n) (Fin m):=⟨x⟩
 have ord:z14 w:=fun i _ _ hij => ho i hij
 have move:=(choices w A U a r).mp hm
 let step:=z1565 (fun _ => ∅) move
 intro X Y
 rintro ⟨s,t,hr⟩ hw
 change (realizable inst.eps C A.card (w.weight i) U).choose _ at hw
 rw [profileEq C w i A U] at hw
 change regime C w i (A.erase a) V 0∨regime C w i A U 2
 rw [phaseZero,phaseTwo]
 obtain ⟨Id,o,W,v,hW,hc,hv,h⟩:=hw
 simp only [mark4,mark22] at h
 obtain ⟨⟨γ,h⟩,hlow⟩:=h
 have hh:W.z15 v A.card (.critical γ):=h
 exact hh.caseCrit W v step s t hr i hi ha rfl ord (fun g _ => hn i g) hW hc hv hlow

