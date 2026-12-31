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
theorem z347 {k:Nat} (hk:0 < k) (rule:z31) :
  (z12 k rule).Nodup:=by
 cases rule <;> simp [z12,List.nodup_cons]
 all_goals omega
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
theorem z1160 (value loss:ℝ) (hh:0≤ loss) :
  z26 value≤ z26 (value - loss):=by
 exact max_le_max le_rfl (by linarith)
theorem z1161 (value loss:ℝ) (hh:0≤ loss) :
  z26 (value - loss) - z26 value≤ loss:=by
 simp only [z26,max_def]
 split_ifs <;> linarith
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
theorem z468 (entries:List ℝ) (oldValue loss:ℝ)
  (hr:z141 entries oldValue) (hh:0≤ loss) :
  z34 entries (oldValue - loss)= entries∨
   ∃ extra:ℝ,0 < extra∧extra≤ loss∧
    z34 entries (oldValue - loss)= entries++[extra]:=by
 have hd:entries.sum≤ z26 (oldValue - loss):=by
  rw [hr.2]
  exact z1160 _ _ hh
 by_cases hstrict:entries.sum < z26 (oldValue - loss)
 ·right
  refine ⟨z26 (oldValue - loss) - entries.sum,sub_pos.mpr hstrict,?_,?_⟩
  ·rw [hr.2]
   exact z1161 _ _ hh
  ·rw [z34,if_pos hstrict]
 ·left
  rw [z34,if_neg hstrict,if_neg (not_lt.mpr hd)]
theorem z699 (entries:List ℝ) (oldValue loss:ℝ)
  (hr:z141 entries oldValue) (hh:0≤ loss) :
  (z34 entries (oldValue - loss)).length≤ entries.length+1:=by
 rcases z468 entries oldValue loss hr hh with heq | ⟨extra,_,_,heq⟩
 ·rw [heq]
  exact Nat.le_succ _
 ·simp only [heq,List.length_append,List.length_cons,List.length_nil,zero_add,le_refl]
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
theorem z439 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (c:C)
  (hc:c∈W.z0) (hW:W.z171 v)
  (hvalue:(W.z53 X Y SX SY δ).z3 v c= W.z3 v c) :
  (W.exchange v X Y SX SY δ).deficits c= W.deficits c:=by
 change z34 (W.deficits c)
  ((W.z53 X Y SX SY δ).z3 v c)=_
 rw [hvalue]
 exact (z319 _ _ _ (hW c hc)).2.2.2 rfl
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
theorem z1327 {S:Finset Id} {v:Id→ ℝ} {a b first next:Id}
  (hf:z44 S v first) (hn:z44 (z251 S a b) v next)
  (ha:a∈S) (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a) :
  0≤ v first - v next∧v first - v next≤ v a - v b:=by
 have ha_le:=hf.value_le ha hpa
 have hb_le:=hn.value_le (Finset.mem_insert_self _ _) hpb
 have hn_le:v next≤ v first:=by
  rcases Finset.mem_insert.mp hn.1 with hnb | hnS
  ·rw [hnb]
   exact le_trans hba ha_le
  ·exact hf.value_le (Finset.mem_of_mem_erase hnS) hn.2.1
 refine ⟨sub_nonneg.mpr hn_le,?_⟩
 by_cases hfa:first= a
 ·rw [hfa]
  linarith
 ·have hf_le:=hn.value_le
   (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfa,hf.1⟩)) hf.2.1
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
theorem z1614 (p:z148 S fluid v τ) {a b:Id}
  (ha:a∈S) (hb:b∉S) (hpa:IsPebble v a) (hpb:IsPebble v b)
  (hba:v b≤ v a) (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 (z251 S a b)
    (fluid+(v a - v b)+extra0+extra1) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 obtain ⟨first,hf⟩:=z126 (z251 S a b) v
  (Finset.mem_insert_self _ _) hpb
 obtain ⟨hd0,hd1⟩:=z1327 p.first_rank hf ha hpa hpb hba
 have hsum:=z1120 S v ha hb
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.nonpebbles
      nonpebbles_subset:=p.z1016 hpa
      nonpebbles_not_pebble:=p.nonpebbles_not_pebble
      isolatedFluid:=p.isolatedFluid+(v p.first - v first)+extra0
      otherFluid:=p.otherFluid+((v a - v b) - (v p.first - v first))+extra1
      isolatedFluid_nonneg:=by linarith [p.isolatedFluid_nonneg]
      otherFluid_nonneg:=by linarith [p.otherFluid_nonneg]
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
theorem z148.z737 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (p:z148 (W.solids Y) (W.fluid Y) v τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a)
  (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148
    ((W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).solids Y)
    ((W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).fluid Y) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 have hbY:b∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hb h
 have hsol:=W.z584 v (v a - v b+extra0+extra1) hXY ha hb
 have hfluid:(W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).fluid Y=
   W.fluid Y+(v a - v b)+extra0+extra1:=by
  rw [z163,z164 _ _ _ _ _ _ hXY]
  ring
 rw [hsol,hfluid]
 exact p.z1614 ha hbY hpa hpb hba extra0 extra1 he0 he1
theorem z1353 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (hp:W.z20 v Y τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a) :
  (W.exchange v X Y {b} {a} (v a - v b)).z20 v Y τ:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.canonical ha hpa
 obtain ⟨q',_⟩:=q.z737 W v hXY ha hb hpa hpb hba 0 0 le_rfl le_rfl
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
theorem z58.core (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (h:W.z58 v kind):W.RegularCore v:=by
 cases kind <;> exact h.toRegularCore
omit [LinearOrder Id] in
theorem z296 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):(W.deficits c)≠[]:=by
 intro he
 have hs:=(hW.2 c hc).2
 rw [he,List.sum_nil] at hs
 have hh:=(z71 _).mp hs.symm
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
omit [DecidableEq Id] in
theorem z233 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z171 v) (hclean:W.Clean v) {c:C} (hc:c∈W.z0) :
  W.deficits c=[]:=by
 have hr:=hW c hc
 apply (z180 hr.1).mp
 rw [hr.2,z71]
 exact hclean c hc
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
theorem z636 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 value w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2))) :
  z10 W.live.toList value (2*k - 1)+
   z10 W.live.toList value (2*k) < (14 / 27:ℝ):=by
 have hf:=z420 w α i U hk .r2 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,add_zero] at hf
 have hmono:=z300 w i U ho hn
 have h₁:=hmono (show 2*k - 2≤2*k - 1 by omega)
 have h₂:=hmono (show 2*k - 1≤2*k by omega)
 have h₃:=hv (2*k - 1)
 have h₄:=hv (2*k)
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
theorem z716 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hXY:X≠Y) (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (c:C):(W.exchange v X Y {q} {t} (v t - v q)).z3 v c= W.z3 v c:=by
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 rw [z254]
 by_cases hcX:c= X
 ·subst c
  rw [W.z327 v X Y {q} {t} _ hXY hq' ht']
  simp
  ring
 ·by_cases hcY:c= Y
  ·subst c
   rw [W.z262 v X Y {q} {t} _ hXY hq' ht']
   simp
  ·exact W.z255 v X Y {q} {t} _ c hcX hcY hq' ht'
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
theorem z360 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (hpq:IsPebble v q) (hpt:IsPebble v t)
  (hv:v q≤ v t) (hfund:v t - v q≤ W.fluid X) :
  (W.exchange v X Y {q} {t} (v t - v q)).z6 v∧
   W.z55 (W.exchange v X Y {q} {t} (v t - v q)) v X:=by
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 have hzero:0≤ v t - v q:=sub_nonneg.mpr hv
 refine ⟨W.z239 v X Y {q} {t} _ hW hX hY hXY hq' ht' hfund
  (by linarith [hW.1.z43 Y hY]),?_⟩
 refine ⟨rfl,rfl,W.z215 v X Y {q} {t} _ hq' ht',
  W.z716 v hXY hq ht,?_,?_,
  W.z515 v hXY hq ht hpq hpt,?_,?_,?_⟩
 ·intro c hc
  exact W.z439 v X Y {q} {t} _ c hc hW.2
   (W.z716 v hXY hq ht c)
 ·intro c hc
  rw [z163]
  by_cases hcY:c= Y
  ·subst c
   rw [W.z164 X Y {q} {t} _ hXY]
   linarith
  ·rw [W.z196 X Y {q} {t} _ c hc hcY]
 ·intro e he
  exact W.z998 v X Y (v t - v q) hpt hpq he
 ·intro S hs
  exact W.z567 v X Y {q} {t} _ S hs
 ·intro c hc τ hp
  by_cases hcY:c= Y
  ·subst c
   exact W.z1353 v hp hXY ht hq hpt hpq hv
  ·unfold z20 at*
   rw [z111,W.z153 X Y {q} {t} _ c hc hcY hq' ht',
    z163,W.z196 X Y {q} {t} _ c hc hcY]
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
omit [LinearOrder Id] in
theorem z78.z104 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z78 v) (hW:W.z171 v) {c:C}
  (hc:c∈W.z0) (hp:4≤ W.z2 v c):1≤ W.z3 v c:=by
 by_contra hn
 have hd:W.z3 v c < 1:=lt_of_not_ge hn
 have hcap:=h.capacity c hc hd
 have he:W.deficits c≠[]:=by
  intro he
  have hs:=(hW c hc).2
  rw [he,List.sum_nil] at hs
  have hz:z26 (W.z3 v c)=0:=hs.symm
  exact not_le_of_gt hd ((z71 _).mp hz)
 have hnlen:0 < (W.deficits c).length:=List.length_pos_iff.mpr he
 omega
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
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z403 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z10 W.live.toList v 0+z10 W.live.toList v A.card < (7/9:ℝ):=by
 have hh:=z650 w α A U i hi hf
 rw [hα,mul_one] at hh
 linarith [hv 0,hv A.card]
end z1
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
theorem z55.z315 {W Q:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z55 Q v X) (hrep:W.z25 v):Q.z25 v:=by
 intro e he
 have heW:e∈W.live:=h.live ▸ he
 constructor
 ·intro hs
  by_contra hp
  rw [h.nonpebbleLocations e hp] at hs
  exact hp ((hrep e heW).mp hs)
 ·intro hp
  have hm:W.z49 {e}:=by
   intro a ha
   have heq:a= e:=by simpa using! ha
   subst a
   exact ⟨heW,(hrep e heW).mpr hp⟩
  exact (h.materialized {e} hm e (by simp)).2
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
theorem z1432 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind) (hS:S⊆W.solids X)
  {c:C} (hc:c∈W.z0.erase X) (hγ:0≤γ c)
  (hd:(W.z11 v X S route γ).z3 v c < 1) :
  ((W.solids X \ S).filter (fun e => route e= c))=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hex:e∈W.solids X:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
 have hp:IsPebble v e:=((hreg.core W v).representation e ((W.z8 X e).mp hex).1).mp
  ⟨X,((W.z8 X e).mp hex).2⟩
 have hs:v e≤∑ j∈(W.solids X \ S).filter (fun j => route j= c),v j:=
  Finset.single_le_sum (fun j hj => hW.1.value_nonneg j
   ((W.z8 X j).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1).1) he
 have hbase:=hreg.z193 W v c (Finset.mem_of_mem_erase hc)
 rw [W.z450 v X S route γ c hS hc] at hd
 change (2/9:ℝ)≤ v e at hp
 linarith
theorem z990 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind) (hS:S⊆W.solids X)
  {c:C} (hc:c∈W.z0.erase X) (hγ:0≤γ c)
  (hd:(W.z11 v X S route γ).z3 v c < 1) :
  (W.z11 v X S route γ).solids c= W.solids c:=by
 rw [z226,z186 W X S route γ hc,
  W.z1432 v X S route γ hW hreg hS hc hγ hd,
  Finset.union_empty]
 apply Finset.sdiff_eq_self_iff_disjoint.mpr
 exact (W.z35 (Finset.mem_erase.mp hc).1).mono_right hS
theorem z1067 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (hS:S⊆W.solids X) (hγ:∀ c∈W.z0.erase X,0≤γ c) :
  (W.z11 v X S route γ).z58 v kind:=by
 let V:=W.z11 v X S route γ
 have hcore:=hreg.core W v
 have hrep:V.z25 v:=W.z200 v X S route γ hcore.representation
 have hmin:∀ c∈V.z0,2≤ V.z2 v c:=by
  intro c hc
  have hs:=W.z504 v X S route γ hS hc
  rw [(W.z65 v hcore.representation c).symm,
   (V.z65 v hrep c).symm] at hs
  exact (hcore.min_two c (Finset.mem_of_mem_erase hc)).trans (Finset.card_le_card hs)
 have hgain:∀ c∈V.z0,W.z3 v c≤ V.z3 v c:=
  fun c hc => W.z280 v X S route γ c hW.1 hS hc (hγ c hc)
 have hwater:V.z18 v≤ W.z18 v:=
  W.z146 V v v (Finset.sdiff_subset) (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hlen:∀ c∈V.z0,(V.deficits c).length≤(W.deficits c).length:=
  fun c hc => W.z405 v X S route γ c hW hS hc (hγ c hc)
 have hsame:∀ c∈V.z0,V.z3 v c < 1→ V.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [W.z990 v X S route γ hW hreg hS hc (hγ c hc) hd]
 have hprotect:∀ c∈V.z0,V.z3 v c < 1→
   W.z20 v c (4/9)→ V.z20 v c (4/9):=by
  intro c hc hd hp
  obtain ⟨p⟩:=hp
  unfold z20
  rw [W.z990 v X S route γ hW hreg hS hc (hγ c hc) hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   have hh:=hreg.count c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   change V.z2 v c+(V.deficits c).length≤4
   rw [hsame c hc hd]
   omega
  ·intro c hc a ha
   have he:=z192 (W.deficits c) (W.z3 v c)
    (W.z160 v X S route γ c) (2/27) (hW.2 c (Finset.mem_of_mem_erase hc))
    (W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 (hγ c hc))
    (hreg.entry_lt c (Finset.mem_of_mem_erase hc))
   rw [show V.deficits c= z34 (W.deficits c)
    (W.z3 v c+W.z160 v X S route γ c) from
     W.z195 v X S route γ c hc] at ha
   exact he a ha
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hsame c hc hd]
   exact hreg.z242 c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hlen c hc).trans (hreg.entries_le c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hreg.value_gt c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)).trans_le (hgain c hc)
 | z59 =>
  exact ⟨⟨hmin,hrep⟩,fun c hc => (hreg.clean c (Finset.mem_of_mem_erase hc)).trans (hgain c hc),
   hwater.trans_lt hreg.water_lt⟩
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
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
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
def z207 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop:=
 W.z62 v k∨W.z142 v k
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
theorem z62.z59 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z62 v k):W.z598 v:=
 ⟨⟨h.min_two,h.representation⟩,h.clean,h.water_lt⟩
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
theorem z1338 (S:Finset Id) (v:Id→ ℝ) (γ:ℝ) (q:Id) :
  z240 S v (Function.update v q (min (v q) (7/18))) γ:=by
 classical
 intro e _
 by_cases he:e=q
 ·subst e
  simp only [Function.update_self]
  by_cases hq:v q≤(7/18:ℝ)
  ·exact Or.inl (min_eq_left hq)
  ·exact Or.inr (Or.inr (by rw [min_eq_right (le_of_not_ge hq)]; norm_num))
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
omit [DecidableEq ι] in
theorem z1673 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  {k:ℕ} (hk:0 < k) (hα:α i=1) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hv:W.z7 v w i U)
  (hP:2*k < (W.z5 v).card)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2))) :
  z10 W.live.toList v (2*k-1) < (5/18:ℝ):=by
 have hs:=z420 w α i U hk .r2 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
 have hm:=z300 w i U ho hn
 have hprevious:=hm (show 2*k-2≤2*k-1 by omega)
 have hp:(2/9:ℝ)≤ z10 W.live.toList v (2*k):=
  (z37.z66 W).z209 v (2*k) hP
 linarith [hv (2*k-1),hv (2*k)]
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
variable [DecidableEq C]
omit [DecidableEq ι] in
theorem z32.z1501 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z28 v)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  (hk:0 < k) (hα:α i=1) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hv:W.z7 v w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2))) :
  z10 W.live.toList v (2*k-1) < (5/18:ℝ)∧
   ∀ r,2*k-1≤ r→ z10 W.live.toList v r≤γ:=by
 have hb:=W.z1673 v w α i U hk hα ho hn hv h.pebbles_gt hf
 have hγ:z10 W.live.toList v (2*k-1)≤γ:=by
  by_contra hn
  have hh:=h.frontier (2*k-1) (by omega) (lt_of_not_ge hn)
  linarith
 exact ⟨hb,fun r hr => (W.z205 v hW.value_nonneg hr).trans hγ⟩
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
theorem z45.z564 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (hk:0<k) (hcard:W.z0.card=k) (X:C) (a b c:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (_ha0:(z4 v W.live.toList).idxOf a=0)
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
theorem z32.z564 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.z32 v k frozen) (hW:W.z6 v)
  (hk:0<k) (hcard:W.z0.card=k) (X:C) (a b c:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (ha0:(z4 v W.live.toList).idxOf a=0)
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
    ⟨a,((W.z8 X a).mp has.1).1,by simp [V],by rw [ha0]; exact hk⟩
   exact Or.inl ⟨h.gamma_ge,hrep,hgt,hN,hWater.trans_lt h.water_lt,hProt',hmax,ht,hth,hFront⟩
  ·have heq:(V.z5 v).card=2*(k-1):=by omega
   have htwo:=V.z172 v hVW.1 hrep (by rw [hVcard]; exact heq) hN.min_two
   exact Or.inr ⟨h.gamma_ge,heq,htwo,hrep,hN,hWater.trans_lt h.water_lt,hProt',hmax,ht,hth⟩
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b,c} route f
  (W.z190 {a,b,c} X hS),rfl,hVcard,hP⟩
theorem z62.z564 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z62 v k) (hW:W.z6 v)
  (hk:0<k) (hcard:W.z0.card=k) (X:C) (a b c:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hc:c∈W.pebbles v X)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (route:Id→ C) (f:C→ ℝ)
  (hr:∀e∈W.solids X\{a,b,c},route e∈W.z0.erase X)
  (hf:∀c∈W.z0.erase X,0≤f c)
  (hsum:(∑c∈W.z0.erase X,f c)=W.fluid X) :
  let V:=W.z11 v X {a,b,c} route f
  V.z6 v∧V.z207 v (k-1)∧
   V.live=W.live\{a,b,c}∧V.registry=W.registry∧V.z0=W.z0.erase X∧
   V.z0.card=k-1∧(V.z5 v).card+3=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b,c} route f
 have hS:({a,b,c}:Finset Id)⊆W.solids X:=Finset.insert_subset ((W.z16 v X a).mp ha).1
  (Finset.insert_subset ((W.z16 v X b).mp hb).1 (Finset.singleton_subset_iff.mpr ((W.z16 v X c).mp hc).1))
 have hVW:V.z6 v:=W.z214 v X {a,b,c} route f hW hX hS hr hf hsum
 have hreg:=W.z1067 v X {a,b,c} route f hW (kind:=.z59) (h.z59 W v) hS hf
 have hP:(V.z5 v).card+3=(W.z5 v).card:=W.z596 v X a b c route f ha hb hc hab hac hbc
 have hPge:2*(k-1)≤(V.z5 v).card:=by have:=h.pebbles_gt; omega
 have hVcard:V.z0.card=k-1:=by change (W.z0.erase X).card=k-1; rw [Finset.card_erase_of_mem hX,hcard]
 have hmax:z10 V.live.toList v 0<(13/27:ℝ):=by
  change z10 (W.live\{a,b,c}).toList v 0<_
  rw [z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈({a,b,c}:Finset Id)))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have htype:V.z207 v (k-1):=by
  by_cases hgt:2*(k-1)<(V.z5 v).card
  ·exact Or.inl ⟨hreg.toRegularCore.representation,hreg.clean,hgt,hreg.toRegularCore.min_two,hmax,hreg.water_lt⟩
  ·have heq:(V.z5 v).card=2*(k-1):=by omega
   have htwo:=V.z172 v hVW.1 hreg.toRegularCore.representation
    (by rw [hVcard]; exact heq) hreg.toRegularCore.min_two
   exact Or.inr ⟨heq,htwo,hreg.toRegularCore.representation,hreg.clean,by linarith,hreg.water_lt⟩
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b,c} route f
  (W.z190 {a,b,c} X hS),rfl,hVcard,hP⟩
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
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z116 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∀ a∈A,z29 (z17 U) (w.weight a) 0 < (7/9:ℝ)*α a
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
theorem z93.z343
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  ¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ hp _ _ _ => simpa only [Finset.length_toList] using! hp
 | tripleOrdinary h _ hp _ _ _ _ _ => simpa only [Finset.length_toList] using! hp
 | bagReduction _ hp _ _ _ => simpa only [Finset.length_toList] using! hp
 | bagOrdinary n _ hp _ _ _ _ _ => simpa only [Finset.length_toList] using! hp
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z378 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hp:W.z56 v)
  (hP:0 < (W.z5 v).card) :
  ∃ a X,X∈W.z0∧a∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf a=0:=by
 classical
 let ids:=z4 v W.live.toList
 have hlen:0 < ids.length:=by
  have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
  simp only [ids,z85,Finset.length_toList]
  change (W.z5 v).card≤ W.live.card at hh
  omega
 let a:=ids[0]'hlen
 have ha:a∈W.live:=by
  exact Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have hr:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hap:IsPebble v a:=(W.z64 v a ha).mpr (by change ids.idxOf a < _; omega)
 obtain ⟨X,hX⟩:=hp a ha hap
 exact ⟨a,X,hW.location_mem a ha X hX,
  (W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨ha,hX⟩,hap⟩,hr⟩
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
theorem z45.z445 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell:ℕ) (hranks:step.ranks=z99 A.card ell)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.pebbles v X) (hpX:3≤W.z2 v X)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hmaximal:z288 A.toList (z17 U) (z36 w α) ell) :
  ∃b∈W.pebbles v X,∃c∈W.pebbles v X,∃(route:Id→C)(f:C→ℝ),
   let Q:=W.z11 v X {a,b,c} route f
   (∀e∈W.pebbles v X,e≠a→ (z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀e∈W.pebbles v X,e≠a→ e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e)∧
   (∀e,route e∈W.z0.erase X)∧(∀c,0≤f c)∧
   (∑c∈W.z0.erase X,f c)=W.fluid X∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v nextA.card∧
   Q.live=W.live\{a,b,c}∧Q.registry=W.registry∧Q.z0=W.z0.erase X∧
   Q.z0.card=nextA.card∧(Q.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨b,hb,c,hc,hab,hac,hbc,hminb,hminc,⟨cert⟩⟩:=W.z593 v A U X a ell i hi hα hv
  hD.pebbles_gt ha hpX har hhigh hmaximal
 obtain ⟨route,f,hr,hf,hsum⟩:=W.z234 v X hW.1 hX (by omega)
 obtain ⟨hQ,hmode,hQl,hQr,hQc,hQcard,hP⟩:=hD.z564 W v hW (by omega) hcard X a b c hX
  ha hb hc hab hac hbc har route f (fun e _ => hr e) (fun c _ => hf c) hsum
 have hvQ:=W.z117 v X {a,b,c} route f step i ho hn hv
  (by simpa only [hranks,z27,List.mem_toFinset] using! cert)
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨b,hb,c,hc,route,f,hminb,hminc,hr,hf,hsum,hQ,hvQ,?_,hQl,hQr,hQc,?_,hP⟩
 ·simpa only [hnext] using! hmode
 ·simpa only [hnext] using! hQcard
theorem z32.z445 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell:ℕ) (hranks:step.ranks=z99 A.card ell)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.pebbles v X) (hpX:3≤W.z2 v X)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hmaximal:z288 A.toList (z17 U) (z36 w α) ell) :
  ∃b∈W.pebbles v X,∃c∈W.pebbles v X,∃(route:Id→C)(f:C→ℝ),
   let Q:=W.z11 v X {a,b,c} route f
   (∀e∈W.pebbles v X,e≠a→ (z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀e∈W.pebbles v X,e≠a→ e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e)∧
   (∀e,route e∈W.z0.erase X)∧(∀c,0≤f c)∧
   (∑c∈W.z0.erase X,f c)=W.fluid X∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v nextA.card γ∧
   Q.live=W.live\{a,b,c}∧Q.registry=W.registry∧Q.z0=W.z0.erase X∧
   Q.z0.card=nextA.card∧(Q.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨b,hb,c,hc,hab,hac,hbc,hminb,hminc,⟨cert⟩⟩:=W.z593 v A U X a ell i hi hα hv
  hD.pebbles_gt ha hpX har hhigh hmaximal
 obtain ⟨route,f,hr,hf,hsum⟩:=W.z234 v X hW.1 hX (by omega)
 obtain ⟨hQ,hmode,hQl,hQr,hQc,hQcard,hP⟩:=hD.z564 W v hW (by omega) hcard X a b c hX
  ha hb hc hab hac hbc har route f (fun e _ => hr e) (fun c _ => hf c) hsum
 have hvQ:=W.z117 v X {a,b,c} route f step i ho hn hv
  (by simpa only [hranks,z27,List.mem_toFinset] using! cert)
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨b,hb,c,hc,route,f,hminb,hminc,hr,hf,hsum,hQ,hvQ,?_,hQl,hQr,hQc,?_,hP⟩
 ·simpa only [hnext] using! hmode
 ·simpa only [hnext] using! hQcard
theorem z62.z445 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell:ℕ) (hranks:step.ranks=z99 A.card ell)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z62 v A.card)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.pebbles v X) (hpX:3≤W.z2 v X)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hmaximal:z288 A.toList (z17 U) (z36 w α) ell) :
  ∃b∈W.pebbles v X,∃c∈W.pebbles v X,∃(route:Id→C)(f:C→ℝ),
   let Q:=W.z11 v X {a,b,c} route f
   (∀e∈W.pebbles v X,e≠a→ (z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀e∈W.pebbles v X,e≠a→ e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e)∧
   (∀e,route e∈W.z0.erase X)∧(∀c,0≤f c)∧
   (∑c∈W.z0.erase X,f c)=W.fluid X∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z207 v nextA.card∧
   Q.live=W.live\{a,b,c}∧Q.registry=W.registry∧Q.z0=W.z0.erase X∧
   Q.z0.card=nextA.card∧(Q.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨b,hb,c,hc,hab,hac,hbc,hminb,hminc,⟨cert⟩⟩:=W.z593 v A U X a ell i hi hα hv
  hD.pebbles_gt ha hpX har hhigh hmaximal
 obtain ⟨route,f,hr,hf,hsum⟩:=W.z234 v X hW.1 hX (by omega)
 obtain ⟨hQ,hmode,hQl,hQr,hQc,hQcard,hP⟩:=hD.z564 W v hW (by omega) hcard X a b c hX
  ha hb hc hab hac hbc route f (fun e _ => hr e) (fun c _ => hf c) hsum
 have hvQ:=W.z117 v X {a,b,c} route f step i ho hn hv
  (by simpa only [hranks,z27,List.mem_toFinset] using! cert)
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨b,hb,c,hc,route,f,hminb,hminc,hr,hf,hsum,hQ,hvQ,?_,hQl,hQr,hQc,?_,hP⟩
 ·simpa only [hnext] using! hmode
 ·simpa only [hnext] using! hQcard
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
theorem z753 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k < (W.z5 v).card) (htest:W.z313 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧
   a∈W.pebbles v X∧X∈W.z0∧W.z2 v X=2∧
   (z4 v W.live.toList).idxOf a=0∧(1/3:ℝ) < v a∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧
   4≤ W.z2 v Y∧
   ∃ pre post:List C,W.z0.toList= pre++Y ::post∧
    ∀ c∈pre,W.z2 v c≤3:=by
 classical
 let ids:=z4 v W.live.toList
 have hpc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0 < ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?= some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a < _; rw [har]; omega)
 obtain ⟨X,hX⟩:=(hrep a haL).mpr hpa
 have hguard:(decide ((1/3:ℝ) < v a∧W.z2 v X=2) &&
   (W.z80 v).isSome)= true:=by
  simpa only [z313,show (z4 v W.live.toList)[0]?= some a from ha,hX] using! htest
 have hb:=Bool.and_eq_true_iff.mp hguard
 have hx:=of_decide_eq_true hb.1
 cases hd:W.z80 v with
 | none =>
  simp only [hd,Option.isSome_none,Bool.false_eq_true] at hb
  exact hb.2.elim
 | some Y =>
  have hh:=List.find?_eq_some_iff_append.mp hd
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hd)
  have hpY:4≤ W.z2 v Y:=of_decide_eq_true hh.1
  obtain ⟨pre,post,hlist,hpre⟩:=hh.2
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,hx.2,har,hx.1,rfl,hY,?_,hpY,pre,post,hlist,?_⟩
  ·rintro rfl; omega
  ·intro c hc
   have hn:¬ 4≤ W.z2 v c:=by simpa using! hpre c hc
   omega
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
theorem z62.z756 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hF:W.z62 v k) (hW:W.z6 v)
  (hc:W.z0.card= k) (hk:0 < k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hcc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:3≤ W.z2 v Y)
  (hbc:b≠c)
  (hCleanY:1≤(W.z11 v X {a,b,c} (fun _ => Y)
   (z21 (W.fluid X) Y)).z3 v Y) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z207 v (k-1)∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ {a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y)∧
   (∀ Z∈Q.z0,Q.deficits Z=[]):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hS,_,_,hCV,hCount,hP,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hcc hbc
 have hMinY:2≤ Q.z2 v Y:=by change Q.z2 v Y+3=_ at hCount; omega
 have hQ:Q.z6 v:=W.z189 v X Y S hW hX hY hXY hS
 have hRep:Q.z25 v:=W.z200 v X S _ _ hF.representation
 have hClean:Q.Clean v:=by
  intro Z hZ
  by_cases he:Z= Y
  ·subst Z; exact hCleanY
  ·rw [(W.z223 v X Y Z S hS hZ he hW.2).1]
   exact hF.clean Z (Finset.mem_of_mem_erase hZ)
 have hMin:∀ Z∈Q.z0,2≤ Q.z2 v Z:=by
  intro Z hZ
  by_cases he:Z= Y
  ·subst Z; exact hMinY
  ·have hs:=W.z243 v X Y Z S hS hZ he
   change 2≤(Q.solids Z |>.filter (IsPebble v)).card
   rw [hs]
   exact hF.min_two Z (Finset.mem_of_mem_erase hZ)
 have hCard:Q.z0.card= k-1:=by change (W.z0.erase X).card=_; rw [Finset.card_erase_of_mem hX,hc]
 have hSub:Q.live⊆W.live:=Finset.sdiff_subset
 have hMax:z10 Q.live.toList v 0 < (13/27:ℝ):=by
  change z10 (W.live \ S).toList v 0 < _
  rw [z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt hF.largest_lt
 have hWater:Q.z18 v < (2/9:ℝ):=
  (W.z146 Q v v hSub (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt hF.water_lt
 have hType:Q.z207 v (k-1):=by
  have hge:2*(k-1)≤(Q.z5 v).card:=by
   have hh:=hF.pebbles_gt
   change (Q.z5 v).card+3=_ at hP
   omega
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hClean,hgt,hMin,hMax,hWater⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have hTwo:=Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hMin
   exact Or.inr ⟨heq,hTwo,hRep,hClean,by linarith,hWater⟩
 exact ⟨hQ,hType,hCard,W.z119 v X S _ _
  (W.z236 S X Y hS),rfl,hP,hList,
  fun Z hZ => Q.z233 v hQ.2 hClean hZ⟩
theorem z62.z556 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hF:W.z62 v k) (hW:W.z6 v)
  (hc:W.z0.card= k) (hk:0 < k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hcc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y)
  (hbc:b≠c) (har:(z4 v W.live.toList).idxOf a=0)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z207 v (k-1)∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ {a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y)∧
   (∀ Z∈Q.z0,Q.deficits Z=[]):=by
 classical
 obtain ⟨hS,_,_,hCV,_,_,_⟩:=W.z279 v X Y a b c hY hXY ha hb hcc hbc
 have hmaxa:v a < (13/27:ℝ):=by
  have hh:=W.z60 v a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
  rw [har] at hh
  exact hh ▸ hF.largest_lt
 have hCleanY:1≤(W.z11 v X {a,b,c} (fun _ => Y)
   (z21 (W.fluid X) Y)).z3 v Y:=by
  have hx:=hF.clean X hX
  have hy:=hF.clean Y hY
  have hf:=hW.1.z43 Y hY
  unfold z3 at hCV hx hy ⊢
  linarith
 exact hF.z756 W v hW hc hk X Y a b c hX hY hXY ha hb hcc hpX
  (by omega) hbc hCleanY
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
theorem z1386 (S T:Finset Id) (v:Id→ ℝ)
  (x:Id) (F G τ:ℝ) (hS:S= insert x T) (hx:x∉T)
  (hp:∀ e∈S,IsPebble v e) (hn:∀ e∈S,0≤ v e)
  (hF:0≤ F) (hG:0≤ G)
  (hH:τ≤ v x+F) (hC:τ≤(∑ e∈T,v e)+G) :
  Nonempty (z98 S (F+G) v τ):=by
 classical
 have hxS:x∈S:=by simp [hS]
 obtain ⟨a,ha⟩:=z126 S v hxS (hp x hxS)
 have hxa:v x≤ v a:=ha.value_le hxS (hp x hxS)
 have hsum:(∑ e∈S,v e)= v x+∑ e∈T,v e:=by rw [hS,Finset.sum_insert hx]
 have htotal:2*τ≤(F+G)+∑ e∈S,v e:=by rw [hsum]; linarith
 by_cases hav:v a≤τ
 ·exact ⟨(z372 S (F+G) v τ a ha hav
   (by linarith) htotal).toWhole⟩
 ·have hrest:τ≤ F+G+∑ e∈S \ {a},v e:=by
   by_cases hax:a= x
   ·subst a
    have hs:S \ {x}= T:=by ext e; simp [hS]; aesop
    rw [hs]; linarith
   ·have hxR:x∈S \ {a}:=Finset.mem_sdiff.mpr ⟨hxS,by simpa using! Ne.symm hax⟩
    have hle:=Finset.single_le_sum (fun e he => hn e (Finset.mem_sdiff.mp he).1) hxR
    linarith
  refine ⟨{
   isolated:={a}
   z179:=Finset.singleton_subset_iff.mpr ha.1
   isolatedFluid:=0
   otherFluid:=F+G
   isolatedFluid_nonneg:=le_rfl
   otherFluid_nonneg:=add_nonneg hF hG
   fluid_eq:=zero_add _
   isolatedValue:=?_
   otherValue:=hrest
   pebble_separation:=?_ }⟩
  ·simpa using! le_of_lt (lt_of_not_ge hav)
  ·intro first hf
   have he:=hf.unique ha
   subst first
   exact ⟨Finset.mem_singleton_self a,fun e _ _ hne => by simpa using! hne⟩
theorem z646 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b c:Id) (τ:ℝ)
  (hW:W.z6 v) (hN:W.z78 v)
  (hProt:∀ Z∈W.z0,W.z3 v Z < 1→ W.z20 v Z τ)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y) (hbc:b≠c) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  (2≤ Q.z2 v Y∧
   (Q.z3 v Y < 1→ Q.z2 v Y+(Q.deficits Y).length≤4)∧
   (∀ e∈Q.deficits Y,e < (2/27:ℝ))∧
   (Q.z2 v Y=3→ z26 (Q.z3 v Y)≤(1/18:ℝ))∧
   (Q.z3 v Y < 1→ Q.z20 v Y τ))→
  Q.z6 v∧Q.z78 v∧
   (∀ Z∈Q.z0,Q.z3 v Z < 1→ Q.z20 v Z τ):=by
 classical
 dsimp only
 intro hLocal
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 change 2≤ Q.z2 v Y∧_ at hLocal
 obtain ⟨hS,_,_,_,_,_,_⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 have hQ:Q.z6 v:=W.z189 v X Y S hW hX hY hXY hS
 have hother:∀ Z∈Q.z0,Z≠Y→
   Q.z3 v Z= W.z3 v Z∧Q.deficits Z= W.deficits Z:=
  fun Z hZ hne => W.z223 v X Y Z S hS hZ hne hW.2
 have hsol:∀ Z∈Q.z0,Z≠Y→ Q.solids Z= W.solids Z:=
  fun Z hZ hne => W.z243 v X Y Z S hS hZ hne
 have hpc:∀ Z∈Q.z0,Z≠Y→ Q.z2 v Z= W.z2 v Z:=by
  intro Z hZ hne
  simp only [z2,pebbles,hsol Z hZ hne]
 have hNum:Q.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro Z hZ
   by_cases he:Z= Y
   ·subst Z; exact hLocal.1
   ·rw [hpc Z hZ he]; exact hN.min_two Z (Finset.mem_of_mem_erase hZ)
  ·intro Z hZ hd
   by_cases he:Z= Y
   ·subst Z; exact hLocal.2.1 hd
   ·rw [hpc Z hZ he,(hother Z hZ he).2]
    exact hN.capacity Z (Finset.mem_of_mem_erase hZ) ((hother Z hZ he).1 ▸ hd)
  ·intro Z hZ e he
   by_cases hZY:Z= Y
   ·subst Z; exact hLocal.2.2.1 e he
   ·rw [(hother Z hZ hZY).2] at he
    exact hN.entry_lt Z (Finset.mem_of_mem_erase hZ) e he
  ·intro Z hZ hp
   by_cases he:Z= Y
   ·subst Z; exact hLocal.2.2.2.1 hp
   ·rw [(hother Z hZ he).1]
    exact hN.three_deficit Z (Finset.mem_of_mem_erase hZ) ((hpc Z hZ he).symm.trans hp)
 refine ⟨hQ,hNum,?_⟩
 intro Z hZ hd
 by_cases he:Z= Y
 ·subst Z; exact hLocal.2.2.2.2 hd
 ·have hh:=hProt Z (Finset.mem_of_mem_erase hZ) ((hother Z hZ he).1 ▸ hd)
  have hf:Q.fluid Z= W.fluid Z:=W.z441 v X Y Z S he
  unfold z20
  rw [hsol Z hZ he,hf]
  exact hh
theorem z952 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b c:Id) (τ:ℝ)
  (hW:W.z6 v) (hRep:W.z25 v) (hN:W.z78 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y) (hbc:b≠c)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y)
  (hτ:(4/9:ℝ)≤τ) (hτ':τ≤(13/27:ℝ))
  (hTail:τ≤ W.z3 v X-v a)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  3≤ Q.z2 v Y∧
   z26 (Q.z3 v Y)≤1/2-τ∧
   (4≤ Q.z2 v Y→ 1≤ Q.z3 v Y)∧
   (Q.deficits Y).length≤1∧
   (∀ e∈Q.deficits Y,e < (2/27:ℝ))∧
   Q.z20 v Y τ:=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hS,_,_,hCV,hCount,_,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 change Q.z3 v Y=_ at hCV
 change Q.z2 v Y+3=_ at hCount
 change Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y) at hList
 have hQ:Q.z6 v:=W.z189 v X Y S hW hX hY hXY hS
 have hQY:Y∈Q.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have hCleanY:=hN.z104 W v hW.2 hY hpY
 have hRem:(1/2:ℝ)≤ W.z3 v Y-(v b+v c):=by
  have hf:=hW.1.z43 Y hY
  unfold z3 at hCleanY ⊢
  linarith
 have hVal:1/2+τ≤ Q.z3 v Y:=by linarith
 have hDef:z26 (Q.z3 v Y)≤1/2-τ:=by
  apply max_le
  ·linarith
  ·linarith
 have hLarge:4≤ Q.z2 v Y→ 1≤ Q.z3 v Y:=by
  intro hpc
  have hFive:=W.z951 v Y b c hW.1 hY hb hc hbc (by omega) hcmin hbmin
  linarith
 have hEmpty:W.deficits Y=[]:=by
  apply (z180 (hW.2 Y hY).1).mp
  rw [(hW.2 Y hY).2]
  exact (z71 _).mpr hCleanY
 have hNewList:Q.deficits Y= if 0 < z26 (Q.z3 v Y)
   then [z26 (Q.z3 v Y)] else []:=by
  rw [hList,hEmpty]
  simp [z34,not_lt_of_ge (z480 (Q.z3 v Y))]
 have hLength:(Q.deficits Y).length≤1:=by rw [hNewList]; split_ifs <;> simp
 have hEntry:∀ e∈Q.deficits Y,e < (2/27:ℝ):=by
  intro e he
  rw [hNewList] at he
  split_ifs at he
  ·have heq:e= z26 (Q.z3 v Y):=by simpa using! he
   rw [heq]; linarith
  ·exact (List.not_mem_nil he).elim
 have has:=(Finset.mem_filter.mp ha).1
 have hbs:=(Finset.mem_filter.mp hb).1
 have hcs:=(Finset.mem_filter.mp hc).1
 have haY:a∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) has he
 have hbX:b∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hbs
 have hcX:c∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hcs
 have hXpart:W.solids X \ S=(W.solids X).erase a:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hYrest:W.solids Y \ S= W.solids Y \ {b,c}:=by
  ext e; simp only [S,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]; aesop
 have hOne:((W.solids X).erase a).card=1:=by
  rw [Finset.card_erase_of_mem has,←W.z65 v hRep]
  change W.z2 v X-1=1
  omega
 obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hOne
 have hxX:x∈W.solids X:=Finset.mem_of_mem_erase (by rw [hx]; simp)
 have hxT:x∉W.solids Y \ {b,c}:=fun he =>
  Finset.disjoint_left.mp (W.z35 hXY) hxX (Finset.mem_sdiff.mp he).1
 have hsol:Q.solids Y= insert x (W.solids Y \ {b,c}):=by
  rw [W.z277 v X Y S hY hXY,hXpart,hYrest,hx]
  ext e; simp
 have hFluid:Q.fluid Y= W.fluid X+W.fluid Y:=by
  change W.fluid Y+z21 (W.fluid X) Y Y=_
  simp [z21,add_comm]
 have hTailX:τ≤ v x+W.fluid X:=by
  have hh:=Finset.sum_erase_add (W.solids X) v has
  rw [hx,Finset.sum_singleton] at hh
  unfold z3 at hTail
  linarith
 have hTailY:τ≤(∑ e∈W.solids Y \ {b,c},v e)+W.fluid Y:=by
  have hh:=Finset.sum_sdiff (f:=v) (Finset.insert_subset hbs (Finset.singleton_subset_iff.mpr hcs))
  rw [Finset.sum_pair hbc] at hh
  unfold z3 at hRem
  linarith
 have hRepQ:Q.z25 v:=W.z200 v X S _ _ hRep
 have hProtect:Q.z20 v Y τ:=by
  unfold z20
  rw [hFluid]
  exact z1386 (Q.solids Y) (W.solids Y \ {b,c}) v x (W.fluid X) (W.fluid Y) τ
   hsol hxT (fun e he => (Q.z16 v Y e).mp ((Q.z65 v hRepQ Y).symm ▸ he) |>.2)
   (fun e he => hQ.1.value_nonneg e ((Q.z8 Y e).mp he).1)
   (hW.1.z43 X hX) (hW.1.z43 Y hY) hTailX hTailY
 have hMin:3≤ Q.z2 v Y:=by omega
 exact ⟨hMin,hDef,hLarge,hLength,hEntry,hProtect⟩
theorem z45.z556 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (hcard:W.z0.card= k) (hk:0 < k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y) (hbc:b≠c)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z149 v (k-1)∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ {a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have hτ:(4/9:ℝ)≤(4/9:ℝ):=by rfl
 have hτ':(4/9:ℝ)≤(13/27:ℝ):=by norm_num
 have hTail:=W.z465 v X a (4/9:ℝ) hW.1 ha har
  (by convert h.largest_lt using 1; norm_num) (by
   by_cases hh:1≤ W.z3 v X
   ·exact Or.inl hh
   ·exact Or.inr (h.protection X hX (lt_of_not_ge hh)))
 obtain ⟨hMinY,hDefY,hLargeY,hLenY,hEntryY,hProtY⟩:=W.z952 v X Y a b c (4/9:ℝ)
  hW h.representation h.numerical hX hY hXY ha hb hc hbc hpX hpY hτ hτ' hTail hcmin hbmin hhalf
 change 3≤ Q.z2 v Y at hMinY
 change z26 (Q.z3 v Y)≤_ at hDefY
 change 4≤ Q.z2 v Y→ 1≤ Q.z3 v Y at hLargeY
 have hCapY:Q.z3 v Y < 1→ Q.z2 v Y+(Q.deficits Y).length≤4:=by
  intro hd
  have hh:¬ 4≤ Q.z2 v Y:=fun hp => not_lt_of_ge (hLargeY hp) hd
  change (Q.deficits Y).length≤1 at hLenY
  omega
 obtain ⟨hQ,hNum,hProt⟩:=W.z646 v X Y a b c (4/9:ℝ) hW h.numerical
  h.protection hX hY hXY ha hb hc hbc
  ⟨(show 2≤ Q.z2 v Y by omega),hCapY,hEntryY,(by intro _; exact hDefY.trans (by linarith)),fun _ => hProtY⟩
 change Q.z6 v at hQ
 change Q.z78 v at hNum
 have hRep:Q.z25 v:=W.z200 v X S _ _ h.representation
 obtain ⟨hS,_,_,_,_,hP,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 change (Q.z5 v).card+3=_ at hP
 have hCard:Q.z0.card= k-1:=by
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem hX,hcard]
 have hPge:2*(k-1)≤(Q.z5 v).card:=by have hh:=h.pebbles_gt; omega
 have hWater:Q.z18 v≤ W.z18 v:=
  W.z146 Q v v Finset.sdiff_subset (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hMax:z10 Q.live.toList v 0 < (5/9:ℝ):=by
  change z10 (W.live \ S).toList v 0 < _
  rw [z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hMode:Q.z149 v (k-1):=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·exact Or.inl ⟨hRep,hgt,hNum,hWater.trans_lt h.water_lt,hProt,hMax⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwo:=Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hNum.min_two
   exact Or.inr ⟨heq,htwo,hRep,hNum,hWater.trans_lt h.water_lt,hProt,hMax⟩
 exact ⟨hQ,hMode,hCard,W.z119 v X S _ _
  (W.z236 S X Y hS),rfl,hP,hList⟩
theorem z32.z556 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v)
  (hcard:W.z0.card= k) (hk:0 < k)
  (X Y:C) (a b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) (hc:c∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y) (hbc:b≠c)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hcmin:∀ e∈W.pebbles v Y,v c≤ v e)
  (hbmin:∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)
  (hhalf:2*(v b+v c)≤∑ e∈W.solids Y,v e) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z150 v (k-1) γ∧
   Q.z0.card= k-1∧Q.registry= W.registry∧Q.live= W.live \ {a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y= z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have hτ:(4/9:ℝ)≤ z42 γ:=by exact (z107 γ h.gamma_ge).1
 have hτ':z42 γ≤(13/27:ℝ):=by exact (z107 γ h.gamma_ge).2.1
 have hTail:=W.z465 v X a (z42 γ) hW.1 ha har
  (by exact h.largest_lt) (by
   by_cases hh:1≤ W.z3 v X
   ·exact Or.inl hh
   ·exact Or.inr (h.protection X hX (lt_of_not_ge hh)))
 obtain ⟨hMinY,hDefY,hLargeY,hLenY,hEntryY,hProtY⟩:=W.z952 v X Y a b c (z42 γ)
  hW h.representation h.numerical hX hY hXY ha hb hc hbc hpX hpY hτ hτ' hTail hcmin hbmin hhalf
 change 3≤ Q.z2 v Y at hMinY
 change z26 (Q.z3 v Y)≤_ at hDefY
 change 4≤ Q.z2 v Y→ 1≤ Q.z3 v Y at hLargeY
 have hCapY:Q.z3 v Y < 1→ Q.z2 v Y+(Q.deficits Y).length≤4:=by
  intro hd
  have hh:¬ 4≤ Q.z2 v Y:=fun hp => not_lt_of_ge (hLargeY hp) hd
  change (Q.deficits Y).length≤1 at hLenY
  omega
 obtain ⟨hQ,hNum,hProt⟩:=W.z646 v X Y a b c (z42 γ) hW h.numerical
  h.protection hX hY hXY ha hb hc hbc
  ⟨(show 2≤ Q.z2 v Y by omega),hCapY,hEntryY,(by intro _; exact hDefY.trans (by linarith)),fun _ => hProtY⟩
 change Q.z6 v at hQ
 change Q.z78 v at hNum
 have hRep:Q.z25 v:=W.z200 v X S _ _ h.representation
 obtain ⟨hS,_,_,_,_,hP,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 change (Q.z5 v).card+3=_ at hP
 have hCard:Q.z0.card= k-1:=by
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem hX,hcard]
 have hPge:2*(k-1)≤(Q.z5 v).card:=by have hh:=h.pebbles_gt; omega
 have hWater:Q.z18 v≤ W.z18 v:=
  W.z146 Q v v Finset.sdiff_subset (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hMax:z10 Q.live.toList v 0 < 1-z42 γ:=by
  change z10 (W.live \ S).toList v 0 < _
  rw [z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hother:∀ Z∈Q.z0,Z≠Y→
   Q.z3 v Z= W.z3 v Z∧Q.z2 v Z= W.z2 v Z:=by
  intro Z hZ hne
  refine ⟨(W.z223 v X Y Z S hS hZ hne hW.2).1,?_⟩
  have hs:Q.solids Z= W.solids Z:=W.z243 v X Y Z S hS hZ hne
  simp only [z2,pebbles,hs]
 have hTwo:∀ Z∈Q.z0,Q.z2 v Z=2→ z26 (Q.z3 v Z)≤(1/18:ℝ):=by
  intro Z hZ hp
  by_cases he:Z= Y
  ·subst Z; omega
  ·rw [(hother Z hZ he).1]
   exact h.two_deficit Z (Finset.mem_of_mem_erase hZ) ((hother Z hZ he).2.symm.trans hp)
 have hThree:∀ Z∈Q.z0,Q.z2 v Z=3→ z26 (Q.z3 v Z)≤ z187 γ:=by
  intro Z hZ hp
  by_cases he:Z= Y
  ·subst Z; exact hDefY
  ·rw [(hother Z hZ he).1]
   exact h.three_deficit Z (Finset.mem_of_mem_erase hZ) ((hother Z hZ he).2.symm.trans hp)
 have hMode:Q.z150 v (k-1) γ:=by
  by_cases hgt:2*(k-1) < (Q.z5 v).card
  ·have hFront:=h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) Finset.sdiff_subset
    (fun _ _ => le_rfl) (z197 _ _ _)
    ⟨a,((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1,by simp [Q,S],by rw [har]; exact hk⟩
   exact Or.inl ⟨h.gamma_ge,hRep,hgt,hNum,hWater.trans_lt h.water_lt,hProt,hMax,hTwo,hThree,hFront⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have htwo:=Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hNum.min_two
   exact Or.inr ⟨h.gamma_ge,heq,htwo,hRep,hNum,hWater.trans_lt h.water_lt,hProt,hMax,hTwo,hThree⟩
 exact ⟨hQ,hMode,hCard,W.z119 v X S _ _
  (W.z236 S X Y hS),rfl,hP,hList⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z430 (W:z1 Id C) (v:Id→ ℝ) (Q:z1 Id C):Prop:=
 ∃ a X Y b c,(z4 v W.live.toList)[0]?= some a∧
  a∈W.pebbles v X∧W.z2 v X=2∧W.z80 v= some Y∧
  b∈W.pebbles v Y∧c∈W.pebbles v Y∧b≠c∧
  (∀ e∈W.pebbles v Y,v c≤ v e)∧
  (∀ e∈W.pebbles v Y,e≠c→ v b≤ v e)∧
  Q= W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
theorem z62.z557 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hF:W.z62 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) (hk:1 < A.card)
  (htest:W.z313 v= true) :
  ∃ Q:z1 Id C,W.z430 v Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z207 v nextA.card∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   (∀ Z∈Q.z0,Q.deficits Z=[]):=by
 classical
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,har,hhigh,hfirst,hY,hXY,hpY,_⟩:=
  W.z753 v hW.1 hF.representation hF.pebbles_gt htest
 obtain ⟨b,hb,c,hcc,hbc,hbr,hcmin,hbmin,hhalf⟩:=W.z333 v Y hW.1 hpY
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0 < (z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c < (W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ) < z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal hF.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,hList,hLists⟩:=hF.z556 W v hW hc (by omega)
  X Y a b c hX hY hXY ha hb hcc hpX hpY hbc har hhalf
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨a,X,Y,b,c,hlookup,ha,hpX,hfirst,hb,hcc,hbc,hcmin,hbmin,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP,hLists⟩
theorem z15.z1203 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .z59)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z313 v= true) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=.z59∨mode=.equalityClean)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧W.z430 v Q:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk:1 < A.card:=by have hh:=step.z67 hi he; omega
 obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP,_⟩:=
  z62.z557 W v step ell t hranks i hi hα ho hn hW h hc hv hk htest
 rcases hMode with hF | hE
 ·exact Or.inr ⟨Q,.z59,Or.inl rfl,hQ,hQv,hF,hCard,hReg,hLive,hP,hRun⟩
 ·exact Or.inr ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun⟩
theorem z45.z557 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) (hk:1 < A.card)
  (htest:W.z313 v= true) :
  ∃ Q:z1 Id C,W.z430 v Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v nextA.card∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,har,hhigh,hfirst,hY,hXY,hpY,_⟩:=
  W.z753 v hW.1 hD.representation hD.pebbles_gt htest
 obtain ⟨b,hb,c,hcc,hbc,hbr,hcmin,hbmin,hhalf⟩:=W.z333 v Y hW.1 hpY
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0 < (z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c < (W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ) < z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal hD.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,_hList⟩:=hD.z556 W v hW hc (by omega)
  X Y a b c hX hY hXY ha hb hcc hpX hpY hbc har hcmin hbmin hhalf
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨a,X,Y,b,c,hlookup,ha,hpX,hfirst,hb,hcc,hbc,hcmin,hbmin,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
theorem z15.z1275 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .deficitOrigin)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z313 v= true) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=.deficitOrigin∨mode=.equalityDeficit)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧W.z430 v Q:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk:1 < A.card:=by have hh:=step.z67 hi he; omega
 obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
  z45.z557 W v step ell t hranks i hi hα ho hn hW h hc hv hk htest
 rcases hMode with hD | hE
 ·exact Or.inr ⟨Q,.deficitOrigin,Or.inl rfl,hQ,hQv,hD,hCard,hReg,hLive,hP,hRun⟩
 ·exact Or.inr ⟨Q,.equalityDeficit,Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun⟩
theorem z32.z557 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U) (hk:1 < A.card)
  (htest:W.z313 v= true) :
  ∃ Q:z1 Id C,W.z430 v Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v nextA.card γ∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,har,hhigh,hfirst,hY,hXY,hpY,_⟩:=
  W.z753 v hW.1 hD.representation hD.pebbles_gt htest
 obtain ⟨b,hb,c,hcc,hbc,hbr,hcmin,hbmin,hhalf⟩:=W.z333 v Y hW.1 hpY
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0 < (z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c < (W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ) < z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal hD.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,_hList⟩:=hD.z556 W v hW hc (by omega)
  X Y a b c hX hY hXY ha hb hcc hpX hpY hbc har hcmin hbmin hhalf
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨a,X,Y,b,c,hlookup,ha,hpX,hfirst,hb,hcc,hbc,hcmin,hbmin,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
theorem z15.z1200 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (h:W.z15 v A.card (.cleanOrigin γ))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z313 v= true) :
  step.chosen= i∨∃ (Q:z1 Id C) (mode:z40),
   (mode=(.cleanOrigin γ)∨mode=(.equalityCleanOrigin γ))∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card mode∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧W.z430 v Q:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hk:1 < A.card:=by have hh:=step.z67 hi he; omega
 obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP⟩:=
  z32.z557 W v step ell t hranks i hi hα ho hn hW h hc hv hk htest
 rcases hMode with hD | hE
 ·exact Or.inr ⟨Q,(.cleanOrigin γ),Or.inl rfl,hQ,hQv,hD,hCard,hReg,hLive,hP,hRun⟩
 ·exact Or.inr ⟨Q,(.equalityCleanOrigin γ),Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun⟩
noncomputable def z278 (W:z1 Id C) (v:Id→ ℝ):Option C:=
 W.z0.toList.find? (fun c => decide (W.z2 v c≤3))
noncomputable def z777 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧4≤W.z2 v X) &&
    match W.z278 v with
    | none => true
    | some Y => decide (W.z2 v Y=3)
def z326:z40→ z40
 | .deficitOrigin => .equalityDeficit
 | .cleanOrigin γ => .equalityCleanOrigin γ
 | .z59 => .equalityClean
 | mode => mode
theorem z15.z1380 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z313 v=true) :
  step.chosen=i∨∃ (Q:z1 Id C) (nextMode:z40),
   (nextMode=mode∨nextMode=z326 mode)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card nextMode∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧W.z430 v Q:=by
 rcases hm with rfl | ⟨γ,rfl⟩ | rfl
 ·exact h.z1275 W v step ell t hranks i hi hα ho hn hW hc hv htest
 ·exact h.z1200 W v step ell t hranks i hi hα ho hn hW hc hv htest
 ·exact h.z1203 W v step ell t hranks i hi hα ho hn hW hc hv htest
theorem z15.z1381 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hcard:W.z0.card=A.card) (hv:W.z7 v w i U)
  (X:C) (a:Id) (hX:X∈W.z0) (ha:a∈W.pebbles v X)
  (hp:3≤W.z2 v X) (har:(z4 v W.live.toList).idxOf a=0)
  (hhigh:(1/3:ℝ)<v a) :
  step.chosen=i∨∃ (Q:z1 Id C) (nextMode:z40),
   (nextMode=mode∨nextMode=z326 mode)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card nextMode∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨_,ht,_⟩:=step.selection.z143 hranks hk
 have hranks':step.ranks=z99 A.card ell:=by rw [hranks,ht]; rfl
 rcases hm with rfl|⟨γ,rfl⟩|rfl
 ·obtain ⟨b,_,c,_,route,f,_,_,_,_,_,hQ,hQv,hMode,hLive,hReg,_,hCard,hP⟩:=
   z45.z445 W v step X a ell hranks' i hi hα ho hn hW h hv hcard hk
    hX ha hp har hhigh hmaximal
  rcases hMode with hMode|hMode
  ·exact Or.inr ⟨_,.deficitOrigin,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
  ·exact Or.inr ⟨_,.equalityDeficit,Or.inr rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
 ·obtain ⟨b,_,c,_,route,f,_,_,_,_,_,hQ,hQv,hMode,hLive,hReg,_,hCard,hP⟩:=
   z32.z445 W v step X a ell hranks' i hi hα ho hn hW h hv hcard hk
    hX ha hp har hhigh hmaximal
  rcases hMode with hMode|hMode
  ·exact Or.inr ⟨_,(.cleanOrigin γ),Or.inl rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
  ·exact Or.inr ⟨_,(.equalityCleanOrigin γ),Or.inr rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
 ·obtain ⟨b,_,c,_,route,f,_,_,_,_,_,hQ,hQv,hMode,hLive,hReg,_,hCard,hP⟩:=
   z62.z445 W v step X a ell hranks' i hi hα ho hn hW h hv hcard hk
    hX ha hp har hhigh hmaximal
  rcases hMode with hMode|hMode
  ·exact Or.inr ⟨_,.z59,Or.inl rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
  ·exact Or.inr ⟨_,.equalityClean,Or.inr rfl,hQ,hQv,hMode,hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z159 (W:z1 Id C) (v:Id→ ℝ)
  (cut:ℕ) (Y:C):Finset Id:=
 (W.pebbles v Y).filter (fun e => (z4 v W.live.toList).idxOf e < cut)
theorem z527 (v:Id→ ℝ) (q:Id) (hq:IsPebble v q) (e:Id) :
  IsPebble (Function.update v q (min (v q) (7/18))) e↔ IsPebble v e:=by
 by_cases he:e= q
 ·subst e
  simp only [IsPebble,Function.update_self]
  exact iff_of_true (le_min hq (by norm_num)) hq
 ·simp only [IsPebble,Function.update_of_ne he]
theorem z588 (W:z1 Id C) (v:Id→ ℝ) (q:Id)
  (hq:IsPebble v q) (Y:C) :
  (W.z100 v q (min (v q) (7/18))).pebbles
   (Function.update v q (min (v q) (7/18))) Y= W.pebbles v Y:=by
 ext e
 simp only [z16,solids,z100,z136]
 rw [z527 v q hq e]
theorem z1657 (W:z1 Id C) (v:Id→ ℝ) (q:Id)
  (hq:IsPebble v q) :
  (W.z100 v q (min (v q) (7/18))).z5
   (Function.update v q (min (v q) (7/18)))= W.z5 v:=by
 ext e
 simp only [z105,z100,z136]
 rw [z527 v q hq e]
theorem z832 (W:z1 Id C) (v:Id→ ℝ) (q:Id)
  (hq:IsPebble v q) (hr:W.z25 v) :
  (W.z100 v q (min (v q) (7/18))).z25
   (Function.update v q (min (v q) (7/18))):=by
 intro e he
 change (∃ c,W.location e= some c)↔ IsPebble (Function.update v q (min (v q) (7/18))) e
 rw [z527 v q hq e]
 exact hr e he
theorem z833 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (cut:ℕ) (q:Id) (hW:W.z6 v) (hY:Y∈W.z0)
  (hp:W.z2 v Y=3) (hq:q∈W.z159 v cut Y)
  (hearly:2≤(W.z159 v cut Y).card)
  (hleast:∀ e∈W.z159 v cut Y,v q≤ v e)
  (hcap:(7/18:ℝ) < v q) :
  1 < (W.z100 v q (min (v q) (7/18))).z3
   (Function.update v q (min (v q) (7/18))) Y:=by
 classical
 have hqp:=(Finset.mem_filter.mp hq).1
 obtain ⟨z,hze,hzq⟩:=Finset.exists_mem_ne (show 1 < (W.z159 v cut Y).card by omega) q
 have hzp:=(Finset.mem_filter.mp hze).1
 have hzval:=hleast z hze
 have hcard:(((W.pebbles v Y).erase q).erase z).card=1:=by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzq,hzp⟩),Finset.card_erase_of_mem hqp]
  change W.z2 v Y-1-1=1
  omega
 obtain ⟨r,hr⟩:=Finset.card_pos.mp (show 0 < (((W.pebbles v Y).erase q).erase z).card by omega)
 obtain ⟨hrz,hr⟩:=Finset.mem_erase.mp hr
 obtain ⟨hrq,hrp⟩:=Finset.mem_erase.mp hr
 let v':=Function.update v q (min (v q) (7/18))
 have hQ:=W.z856 v q (min (v q) (7/18)) Y
  ((W.z16 v Y q).mp hqp).1 (le_min (by linarith) (by norm_num)) hW
 have hsub:({q,z,r}:Finset Id)⊆W.solids Y:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact (W.z16 v Y _).mp hqp |>.1
  ·exact (W.z16 v Y _).mp hzp |>.1
  ·exact (W.z16 v Y _).mp hrp |>.1
 have hsum:(∑ e∈({q,z,r}:Finset Id),v' e)≤∑ e∈W.solids Y,v' e:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro e he _
  exact hQ.1.value_nonneg e ((W.z8 Y e).mp he).1
 have hrval:(2/9:ℝ)≤ v r:=(W.z16 v Y r).mp hrp |>.2
 have hsum':(∑ e∈({q,z,r}:Finset Id),v' e)=(7/18:ℝ)+v z+v r:=by
  simp [v',hzq.symm,hrq.symm,hrz.symm,hzq,hrq,min_eq_right hcap.le,add_assoc]
 rw [hsum'] at hsum
 have hfluid:=hW.1.z43 Y hY
 change 1 < W.fluid Y+∑ e∈W.solids Y,v' e
 linarith
theorem z1104 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (cut:ℕ) (q:Id) (hW:W.z6 v) (hY:Y∈W.z0)
  (hp:W.z2 v Y=3) (hq:q∈W.z159 v cut Y)
  (hearly:2≤(W.z159 v cut Y).card)
  (hleast:∀ e∈W.z159 v cut Y,v q≤ v e)
  (hd:W.z3 v Y < 1):v q≤(7/18:ℝ):=by
 by_contra hh
 have hc:=W.z833 v Y cut q hW hY hp hq hearly hleast (lt_of_not_ge hh)
 have hs:q∈W.solids Y:=(W.z16 v Y q).mp (Finset.mem_filter.mp hq).1 |>.1
 change 1 < W.z3 (Function.update v q (min (v q) (7/18))) Y at hc
 rw [W.z624 v q _ Y hs] at hc
 have hle:=min_le_left (v q) (7/18:ℝ)
 linarith
theorem z1658 (W:z1 Id C) (v:Id→ ℝ) (q:Id)
  (hq:IsPebble v q) :
  (W.z100 v q (min (v q) (7/18))).z18
   (Function.update v q (min (v q) (7/18)))= W.z18 v:=by
 classical
 have hs:W.live.filter (fun e => ¬ IsPebble (Function.update v q (min (v q) (7/18))) e)=
   W.live.filter (fun e => ¬ IsPebble v e):=by
  ext e
  simp only [Finset.mem_filter,z527 v q hq e]
 have hi:(W.live.filter (fun e => ¬ IsPebble v e)).image
   (Function.update v q (min (v q) (7/18)))=(W.live.filter (fun e => ¬ IsPebble v e)).image v:=by
  apply Finset.image_congr
  intro e he
  have hne:e≠q:=by intro hh; subst e; exact (Finset.mem_filter.mp he).2 hq
  exact Function.update_of_ne hne _ _
 simp only [z18,z100,z136,hs,hi]
theorem z1103 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (cut:ℕ) (q:Id) (hW:W.z6 v) (hY:Y∈W.z0)
  (hp:W.z2 v Y=3) (hq:q∈W.z159 v cut Y)
  (hearly:2≤(W.z159 v cut Y).card)
  (hleast:∀ e∈W.z159 v cut Y,v q≤ v e) :
  let v':=Function.update v q (min (v q) (7/18))
  let Q:=W.z100 v q (min (v q) (7/18))
  Q.z6 v'∧Q.live= W.live∧Q.z0= W.z0∧
   Q.registry= W.registry∧Q.fluid= W.fluid∧
   (∀ c∈W.z0,Q.deficits c= W.deficits c)∧
   (∀ c,Q.pebbles v' c= W.pebbles v c)∧Q.z5 v'= W.z5 v∧
   Q.z18 v'= W.z18 v∧
   (∀ c,c≠Y→ Q.z3 v' c= W.z3 v c)∧
   Q.z3 v' Y= W.z3 v Y-v q+min (v q) (7/18)∧
   (W.z3 v Y < 1→ min (v q) (7/18)= v q):=by
 classical
 have hqp:=(Finset.mem_filter.mp hq).1
 have hqs:=(W.z16 v Y q).mp hqp
 have hn:0≤ min (v q) (7/18:ℝ):=le_min (hW.1.value_nonneg q ((W.z8 Y q).mp hqs.1).1) (by norm_num)
 let v':=Function.update v q (min (v q) (7/18))
 let Q:=W.z100 v q (min (v q) (7/18))
 have hQ:=W.z856 v q _ Y hqs.1 hn hW
 refine ⟨hQ,rfl,rfl,rfl,rfl,?_,W.z588 v q hqs.2,
  W.z1657 v q hqs.2,W.z1658 v q hqs.2,?_,?_,?_⟩
 ·intro c hc
  by_cases hcy:c= Y
  ·subst c
   by_cases hcap:(7/18:ℝ) < v q
   ·have hclean:=W.z833 v Y cut q hW hY hp hq hearly hleast hcap
    have hnot:¬ W.z3 v Y < 1:=by
     intro hd
     have hh:=W.z1104 v Y cut q hW hY hp hq hearly hleast hd
     linarith
    have hnil:W.deficits Y=[]:=(z180 (hW.2 Y hY).1).mp
     ((hW.2 Y hY).2.trans ((z71 _).mpr (le_of_not_gt hnot)))
    have hnil':Q.deficits Y=[]:=(z180 (hQ.2 Y hY).1).mp
     ((hQ.2 Y hY).2.trans ((z71 _).mpr hclean.le))
    exact hnil'.trans hnil.symm
   ·have he:v'= v:=by simp only [v',min_eq_left (le_of_not_gt hcap),Function.update_eq_self]
    change z34 (W.deficits Y) (W.z3 v' Y)=_
    rw [he]
    exact (z319 _ _ _ (hW.2 Y hY)).2.2.2 rfl
  ·exact W.z508 v q _ Y c hqs.1 hcy hc hW.2
 ·intro c hc
  exact W.z623 v q _ c
   (fun he => Finset.disjoint_left.mp (W.z35 hc) he hqs.1)
 ·exact W.z624 v q _ Y hqs.1
 ·intro hd
  exact min_eq_left (W.z1104 v Y cut q hW hY hp hq hearly hleast hd)
noncomputable def z63 (W:z1 Id C) (v:Id→ ℝ)
  (cut:ℕ) (Y:C):Finset Id:=
 (W.pebbles v Y).filter (fun e => cut≤(z4 v W.live.toList).idxOf e)
noncomputable def z830 (W:z1 Id C) (v:Id→ ℝ)
  (cut:ℕ):Finset Id:=
 (W.z5 v).filter (fun e => cut≤(z4 v W.live.toList).idxOf e)
theorem z1665 (W:z1 Id C) (v:Id→ ℝ) (cut:ℕ) (Y:C) :
  (W.z159 v cut Y).card+(W.z63 v cut Y).card= W.z2 v Y:=by
 classical
 simpa only [z159,z63,not_lt,z2] using!
  (W.pebbles v Y).card_filter_add_card_filter_not
   (fun e => (z4 v W.live.toList).idxOf e < cut)
theorem z1689 (W:z1 Id C) (v:Id→ ℝ) (cut:ℕ) (Y:C)
  (hp:W.z2 v Y=3) (hl:(W.z63 v cut Y).card < 2) :
  2≤(W.z159 v cut Y).card:=by
 have hh:=W.z1665 v cut Y
 omega
omit [DecidableEq C] in
theorem z1674 (W:z1 Id C) (v:Id→ ℝ) (cut:ℕ) :
  (W.z830 v cut).card=(W.z5 v).card-cut:=by
 classical
 let ids:=z4 v W.live.toList
 have hn:=z38 v W.live.nodup_toList
 have hc:(W.z5 v).card≤ ids.length:=by
  simpa only [ids,z85,Finset.length_toList] using!
   Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
 calc
  _=(Finset.Ico cut (W.z5 v).card).card:=by
   apply Finset.card_bij (fun e _ => ids.idxOf e)
   ·intro e he
    obtain ⟨hep,her⟩:=Finset.mem_filter.mp he
    obtain ⟨hel,hp⟩:=(W.z105 v e).mp hep
    exact Finset.mem_Ico.mpr ⟨her,(W.z64 v e hel).mp hp⟩
   ·intro e he f hf hef
    have heL:e∈ids:=by
     simp only [ids,z47,Finset.mem_toList]
     exact ((W.z105 v e).mp (Finset.mem_filter.mp he).1).1
    have hfL:f∈ids:=by
     simp only [ids,z47,Finset.mem_toList]
     exact ((W.z105 v f).mp (Finset.mem_filter.mp hf).1).1
    have heq:=List.getElem?_idxOf heL
    rw [hef] at heq
    exact Option.some.inj (heq.symm.trans (List.getElem?_idxOf hfL))
   ·intro r hr
    obtain ⟨hrc,hrp⟩:=Finset.mem_Ico.mp hr
    have hlen:r < ids.length:=hrp.trans_le hc
    let e:=ids[r]
    have he:e∈W.live:=by simpa only [ids,z47,Finset.mem_toList] using! (List.getElem_mem hlen)
    have her:ids.idxOf e= r:=hn.idxOf_getElem r hlen
    refine ⟨e,?_,her⟩
    exact Finset.mem_filter.mpr ⟨(W.z105 v e).mpr
     ⟨he,(W.z64 v e he).mpr (by change ids.idxOf e < _; omega)⟩,
     by change cut≤ ids.idxOf e; omega⟩
  _=_:=Nat.card_Ico cut _
theorem z1684 (W:z1 Id C) (v:Id→ ℝ) (cut:ℕ)
  (hW:W.z28 v) (hrep:W.z25 v) :
  (∑ Y∈W.z0,(W.z63 v cut Y).card)=
   (W.z5 v).card-cut:=by
 classical
 have heq:W.z830 v cut= W.z0.biUnion (W.z63 v cut):=by
  ext e
  simp only [z830,z63,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  ·rintro ⟨hp,hr⟩
   obtain ⟨Y,hY,he⟩:=Finset.mem_biUnion.mp ((W.z654 v hW hrep) ▸ hp)
   exact ⟨Y,hY,he,hr⟩
  ·rintro ⟨Y,hY,he,hr⟩
   rw [W.z654 v hW hrep]
   exact ⟨Finset.mem_biUnion.mpr ⟨Y,hY,he⟩,hr⟩
 rw [← W.z1674 v cut,heq,Finset.card_biUnion]
 intro X _ Y _ hXY
 exact (W.z35 hXY).mono
  ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
theorem z1688 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (hupper:∀ Y∈W.z0,W.z2 v Y≤3) :
  ∃ Y∈W.z0,W.z2 v Y=3:=by
 by_contra hn
 have hle:∀ Y∈W.z0,W.z2 v Y≤2:=by
  intro Y hY
  have hh:=hupper Y hY
  by_contra hnot
  exact hn ⟨Y,hY,by omega⟩
 have hh:=Finset.sum_le_sum hle
 rw [W.z353 v hW hrep] at hh
 simp only [Finset.sum_const,smul_eq_mul] at hh
 omega
theorem z1676 (W:z1 Id C) (v:Id→ ℝ) (cut:ℕ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (hupper:∀ Y∈W.z0,W.z2 v Y≤3) :
  ∃ Y∈W.z0,W.z2 v Y=3∧
   ∀ Z∈W.z0,W.z2 v Z=3→
    (W.z63 v cut Z).card≤(W.z63 v cut Y).card:=by
 classical
 obtain ⟨Y,hY,hp⟩:=W.z1688 v hW hrep hP hupper
 let D:=W.z0.filter (fun c => W.z2 v c=3)
 have hn:D.Nonempty:=⟨Y,Finset.mem_filter.mpr ⟨hY,hp⟩⟩
 obtain ⟨Z,hZ,hmax⟩:=Finset.exists_max_image D (fun c => (W.z63 v cut c).card) hn
 exact ⟨Z,(Finset.mem_filter.mp hZ).1,(Finset.mem_filter.mp hZ).2,
  fun c hc hp => hmax c (Finset.mem_filter.mpr ⟨hc,hp⟩)⟩
theorem z1672 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0 < k) (hcard:W.z0.card= k)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k < (W.z5 v).card)
  (hmin:∀ Z∈W.z0,2≤ W.z2 v Z)
  (hupper:∀ Z∈W.z0,W.z2 v Z≤3)
  (Y:C) (_hY:Y∈W.z0) (hpY:W.z2 v Y=3)
  (hshort:(W.z63 v (2*k-1) Y).card < 2)
  (hmax:∀ Z∈W.z0,W.z2 v Z=3→
   (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card) :
  ∃ Z∈W.z0,Z≠Y∧W.z2 v Z=2∧
   ∃ r∈W.z63 v (2*k-1) Z,True:=by
 classical
 by_contra hn
 have hbound:∀ Z∈W.z0,
   (W.z63 v (2*k-1) Z).card+2≤ W.z2 v Z:=by
  intro Z hZ
  have h2:=hmin Z hZ
  have h3:=hupper Z hZ
  by_cases hp2:W.z2 v Z=2
  ·have hZY:Z≠Y:=by intro he; subst Z; omega
   have hz:(W.z63 v (2*k-1) Z).card=0:=by
    by_contra hh
    obtain ⟨r,hr⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hh)
    exact hn ⟨Z,hZ,hZY,hp2,r,hr,True.intro⟩
   omega
  ·have hp3:W.z2 v Z=3:=by omega
   have hh:=hmax Z hZ hp3
   omega
 have hs:=Finset.sum_le_sum hbound
 rw [Finset.sum_add_distrib,W.z1684 v (2*k-1) hW hrep,W.z353 v hW hrep] at hs
 simp only [Finset.sum_const,smul_eq_mul,hcard] at hs
 omega
noncomputable def z361 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Option C:=
 W.z0.toList.find? (fun Y => decide (3≤W.z2 v Y∧
  2≤(W.z63 v (2*k-1) Y).card))
noncomputable def z334 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide ((1/3:ℝ)<v a∧W.z2 v X=2∧W.z80 v=none) &&
    (W.z361 v k).isSome
theorem z645 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k<(W.z5 v).card) (htest:W.z334 v k=true) :
  ∃a X Y,(z4 v W.live.toList)[0]?=some a∧
   a∈W.pebbles v X∧X∈W.z0∧W.z2 v X=2∧
   (z4 v W.live.toList).idxOf a=0∧(1/3:ℝ)<v a∧
   W.z80 v=none∧W.z361 v k=some Y∧
   Y∈W.z0∧X≠Y∧W.z2 v Y=3∧
   2≤(W.z63 v (2*k-1) Y).card∧
   ∃pre post:List C,W.z0.toList=pre++Y::post∧
    ∀c∈pre,¬(3≤W.z2 v c∧2≤(W.z63 v (2*k-1) c).card):=by
 classical
 let ids:=z4 v W.live.toList
 have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hX⟩:=(hrep a haL).mpr hpa
 have hguard:(decide ((1/3:ℝ)<v a∧W.z2 v X=2∧W.z80 v=none) &&
   (W.z361 v k).isSome)=true:=by
  simpa only [z334,show (z4 v W.live.toList)[0]?=some a from ha,hX] using! htest
 have hh:=Bool.and_eq_true_iff.mp hguard
 have hx:=of_decide_eq_true hh.1
 have hupper:∀c∈W.z0,W.z2 v c≤3:=by
  have hn:∀c∈W.z0,¬4≤W.z2 v c:=by
   simpa only [z80,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq] using! hx.2.2
  intro c hc
  have hc':=hn c hc
  omega
 cases hd:W.z361 v k with
 | none =>
  simp only [hd,Option.isSome_none,Bool.false_eq_true] at hh
  exact hh.2.elim
 | some Y =>
  have hfind:=List.find?_eq_some_iff_append.mp hd
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hd)
  have hpY:=of_decide_eq_true hfind.1
  have h3:W.z2 v Y=3:=by have hle:=hupper Y hY; omega
  obtain ⟨pre,post,hlist,hpre⟩:=hfind.2
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,hx.2.1,har,hx.1,hx.2.2,rfl,hY,?_,h3,hpY.2,pre,post,hlist,?_⟩
  ·rintro rfl; omega
  ·intro c hc
   rintro ⟨h3,h2⟩
   have hh:=hpre c hc
   simp [h3,h2] at hh
theorem z1531 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (q e:Id) (hq:q∈W.pebbles v Y) (he:e∈W.pebbles v Y)
  (hr:(z4 v W.live.toList).idxOf e<(z4 v W.live.toList).idxOf q)
  (τ:ℝ) (p:z98 (W.solids Y) (W.fluid Y) v τ):q∉p.isolated:=by
 have hqs:=(W.z16 v Y q).mp hq
 have hes:=(W.z16 v Y e).mp he
 obtain ⟨f,hf⟩:=z126 (W.solids Y) v hqs.1 hqs.2
 have hqf:q≠f:=by
  intro hEq
  subst f
  have hqe:q≠e:=by intro heq; subst e; omega
  have hqL:q∈z4 v W.live.toList:=by simpa using! ((W.z8 Y q).mp hqs.1).1
  have heL:e∈z4 v W.live.toList:=by simpa using! ((W.z8 Y e).mp hes.1).1
  have hh:=(z335 _ v (z155 v W.live.toList)
   hqL heL hqe).mp (hf.2.2 e hes.1 hes.2)
  omega
 exact (p.pebble_separation f hf).2 q hqs.1 hqs.2 hqf
theorem z754 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (Y:C)
  (hrep:W.z25 v) (hp:W.z2 v Y=3)
  (hlate:2≤(W.z63 v (2*k-1) Y).card) :
  ∃f b c,W.solids Y={f,b,c}∧z44 (W.solids Y) v f∧
   b∈W.z63 v (2*k-1) Y∧c∈W.z63 v (2*k-1) Y∧
   f≠b∧f≠c∧b≠c∧
   (z4 v W.live.toList).idxOf b<(z4 v W.live.toList).idxOf c∧
   (∀e∈W.pebbles v Y,v c≤v e)∧
   (∀e∈W.pebbles v Y,e≠c→ v b≤v e)∧
   (∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),b∉p.isolated∧c∉p.isolated):=by
 classical
 let P:=W.pebbles v Y
 let ids:=z4 v W.live.toList
 have hpP:P.card=3:=hp
 have hlive:∀e∈P,e∈W.live:=fun e he => ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1
 have hmem:∀e∈P,e∈ids:=by intro e he; simpa only [ids,z47,Finset.mem_toList] using! hlive e he
 obtain ⟨c,hc,hmaxc⟩:=Finset.exists_max_image P ids.idxOf (Finset.card_pos.mp (by omega))
 have hE:0<(P.erase c).card:=by rw [Finset.card_erase_of_mem hc,hpP]; omega
 obtain ⟨b,hb,hmaxb⟩:=Finset.exists_max_image (P.erase c) ids.idxOf (Finset.card_pos.mp hE)
 obtain ⟨hbc,hbP⟩:=Finset.mem_erase.mp hb
 have hbcRank:ids.idxOf b< ids.idxOf c:=by
  have hh:=hmaxc b hbP
  have hn:ids.idxOf b≠ids.idxOf c:=fun he => hbc ((List.idxOf_inj (hmem b hbP)).mp he)
  omega
 have hpair:({b,c}:Finset Id)⊆P:=Finset.insert_subset hbP (Finset.singleton_subset_iff.mpr hc)
 have hRest:(P\{b,c}).card=1:=by rw [Finset.card_sdiff_of_subset hpair,Finset.card_pair hbc,hpP]
 obtain ⟨f,hRest⟩:=Finset.card_eq_one.mp hRest
 have hfR:f∈P\{b,c}:=by rw [hRest]; simp
 have hfP:=(Finset.mem_sdiff.mp hfR).1
 have hfb:f≠b:=by intro hh; exact (Finset.mem_sdiff.mp hfR).2 (by simp [hh])
 have hfc:f≠c:=by intro hh; exact (Finset.mem_sdiff.mp hfR).2 (by simp [hh])
 have hPset:P={f,b,c}:=by
  have hu:=Finset.union_sdiff_of_subset hpair
  rw [hRest] at hu
  ext e
  have hh:=congrArg (fun S:Finset Id => e∈S) hu
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hh ⊢
  aesop
 have hfbRank:ids.idxOf f< ids.idxOf b:=by
  have hh:=hmaxb f (Finset.mem_erase.mpr ⟨hfc,hfP⟩)
  have hn:ids.idxOf f≠ids.idxOf b:=fun he => hfb ((List.idxOf_inj (hmem f hfP)).mp he)
  omega
 have hsol:W.solids Y={f,b,c}:=by rw [←W.z65 v hrep]; exact hPset
 have hfirst:z44 (W.solids Y) v f:=by
  refine ⟨(Finset.mem_filter.mp hfP).1,(Finset.mem_filter.mp hfP).2,?_⟩
  intro e he _hpe
  rcases (show e=f∨e=b∨e=c by simpa only [hsol,Finset.mem_insert,Finset.mem_singleton] using! he) with rfl|rfl|rfl
  ·exact Or.inr ⟨rfl,le_rfl⟩
  ·exact (z335 ids v (z155 v W.live.toList)
    (hmem f hfP) (hmem _ hbP) hfb).mpr hfbRank
  ·exact (z335 ids v (z155 v W.live.toList)
    (hmem f hfP) (hmem _ hc) hfc).mpr (by omega)
 have hbLate:2*k-1≤ ids.idxOf b:=by
  by_contra hn
  have hsub:W.z63 v (2*k-1) Y⊆{c}:=by
   intro e he
   obtain ⟨heP,heR⟩:=Finset.mem_filter.mp he
   by_cases hec:e=c
   ·simp [hec]
   ·have hh:=hmaxb e (Finset.mem_erase.mpr ⟨hec,heP⟩)
    change 2*k-1≤ ids.idxOf e at heR
    omega
  have hh:=Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hh
  omega
 refine ⟨f,b,c,hsol,hfirst,Finset.mem_filter.mpr ⟨hbP,hbLate⟩,
  Finset.mem_filter.mpr ⟨hc,by change 2*k-1≤ ids.idxOf c; omega⟩,
  hfb,hfc,hbc,hbcRank,?_,?_,?_⟩
 ·intro e he
  exact W.z140 v e c (hlive e he) (hlive c hc) (hmaxc e he)
 ·intro e he hne
  exact W.z140 v e b (hlive e he) (hlive b hbP) (hmaxb e (Finset.mem_erase.mpr ⟨hne,he⟩))
 ·intro τ p
  exact ⟨(p.pebble_separation f hfirst).2 b (Finset.mem_filter.mp hbP).1 (Finset.mem_filter.mp hbP).2 hfb.symm,
   (p.pebble_separation f hfirst).2 c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2 hfc.symm⟩
theorem z1366 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (f:Id) (τ:ℝ) (hrep:W.z25 v)
  (hf:z44 (W.solids Y) v f) (hp:W.z20 v Y τ) :
  τ≤W.fluid Y+v f:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.canonical hf.1 hf.2.1
 have hqf:q.first=f:=q.first_rank.unique hf
 have hn:q.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hs:=q.nonpebbles_subset he
  have hel:=(W.z8 Y e).mp hs
  exact q.nonpebbles_not_pebble e he ((hrep e hel.1).mp ⟨Y,hel.2⟩)
 have hi:=q.isolatedValue
 simp only [hn,Finset.sum_empty,add_zero,hqf] at hi
 linarith [q.fluid_eq,q.otherFluid_nonneg]
theorem z1367 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a f b c:Id) (τ:ℝ)
  (hW:W.z6 v) (hrep:W.z25 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (hsolY:W.solids Y={f,b,c}) (hf:z44 (W.solids Y) v f)
  (hfb:f≠b) (hfc:f≠c) (_hbc:b≠c)
  (hH:τ≤W.z3 v X-v a) (hC:τ≤W.fluid Y+v f) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z20 v Y τ:=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have haS:=(W.z16 v X a).mp ha |>.1
 have hsX:(W.solids X).card=2:=by rw [←W.z65 v hrep]; exact hpX
 have heX:((W.solids X).erase a).card=1:=by rw [Finset.card_erase_of_mem haS,hsX]
 obtain ⟨x,hx⟩:=Finset.card_eq_one.mp heX
 have hxE:x∈(W.solids X).erase a:=by rw [hx]; simp
 have hxS:=Finset.mem_of_mem_erase hxE
 have hxa:=(Finset.mem_erase.mp hxE).1
 have hsolX:W.solids X={a,x}:=by rw [←Finset.insert_erase haS,hx]
 have hxY:x∉W.solids Y:=fun hh => Finset.disjoint_left.mp (W.z35 hXY) hxS hh
 have haY:a∉W.solids Y:=fun hh => Finset.disjoint_left.mp (W.z35 hXY) haS hh
 have hxf:x≠f:=by intro he; exact hxY (by simp [hsolY,he])
 have hxb:x≠b:=by intro he; exact hxY (by simp [hsolY,he])
 have hxc:x≠c:=by intro he; exact hxY (by simp [hsolY,he])
 have haf:a≠f:=by intro he; exact haY (by simp [hsolY,he])
 have hab:a≠b:=by intro he; exact haY (by simp [hsolY,he])
 have hac:a≠c:=by intro he; exact haY (by simp [hsolY,he])
 have hsol:Q.solids Y={x,f}:=by
  rw [W.z277 v X Y S hY hXY]
  ext e
  simp only [S,hsolX,hsolY,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  aesop
 have hfluid:Q.fluid Y=W.fluid Y+W.fluid X:=by simp [Q,z444,z21]
 have hxP:IsPebble v x:=(hrep x ((W.z8 X x).mp hxS).1).mp ⟨X,((W.z8 X x).mp hxS).2⟩
 have hHx:τ≤W.fluid X+v x:=by
  have hs:W.z3 v X=W.fluid X+v a+v x:=by simp [z3,hsolX,hxa.symm,add_assoc]
  linarith
 have hfluid0:0≤Q.fluid Y:=by rw [hfluid]; exact add_nonneg (hW.1.z43 Y hY) (hW.1.z43 X hX)
 have hsum:(∑e∈Q.solids Y,v e)=v x+v f:=by simp [hsol,hxf]
 have ht:2*τ≤Q.fluid Y+∑e∈Q.solids Y,v e:=by rw [hfluid,hsum]; linarith
 obtain ⟨first,hfirst⟩:=z126 (Q.solids Y) v (by rw [hsol]; exact Finset.mem_insert_self _ _) hxP
 have hm:first=x∨first=f:=by simpa [hsol] using! hfirst.1
 exact ⟨(z517 (Q.solids Y) (Q.fluid Y) v τ first hfirst hfluid0
  (by rw [hfluid]; rcases hm with rfl|rfl <;> linarith [hW.1.z43 X hX,hW.1.z43 Y hY])
  (by rw [hfluid,hsum]; rcases hm with rfl|rfl <;> linarith [hW.1.z43 X hX,hW.1.z43 Y hY]) ht).toWhole⟩
theorem z1362 (entries:List ℝ) (old new:ℝ)
  (hr:z141 entries old) (hlen:entries.length≤1)
  (he:∀e∈entries,e<(2/27:ℝ)) (hchange:old-new<(2/27:ℝ)) :
  (z34 entries new).length≤2∧
   ∀e∈z34 entries new,e<(2/27:ℝ):=by
 by_cases hg:old≤new
 ·have hh:=z227 entries old (new-old) hr (sub_nonneg.mpr hg)
  have hle:=z192 entries old (new-old) (2/27) hr (sub_nonneg.mpr hg) he
  simp only [add_sub_cancel] at hh hle
  exact ⟨by omega,hle⟩
 ·have hl:0≤old-new:=by linarith
  have hh:=z699 entries old (old-new) hr hl
  simp only [sub_sub_cancel] at hh
  refine ⟨by omega,?_⟩
  rcases z468 entries old (old-new) hr hl with hsame | ⟨extra,_hpos,hextra,happ⟩
  ·simp only [sub_sub_cancel] at hsame
   simpa only [hsame] using! he
  ·simp only [sub_sub_cancel] at happ
   rw [happ]
   intro e hmem
   rcases List.mem_append.mp hmem with hmem|hmem
   ·exact he e hmem
   ·have heq:e=extra:=by simpa using! hmem
    exact heq ▸ hextra.trans_lt hchange
theorem z1365 (γ H b c:ℝ) (_hγ:(2/9:ℝ)≤γ)
  (hH:z42 γ≤H) (hb:b≤γ) (hc:c≤γ)
  (hpair:b+c<(14/27:ℝ)):b+c-H≤ z350 γ:=by
 by_cases hg:γ≤(7/27:ℝ)
 ·have ht:z42 γ=γ+2/9:=by unfold z42; rw [min_eq_right (by linarith)]
  have he:z350 γ=γ-2/9:=by unfold z350; rw [min_eq_left (by linarith)]
  rw [ht] at hH
  rw [he]
  linarith
 ·have ht:z42 γ=(13/27:ℝ):=by unfold z42; rw [min_eq_left (by linarith)]
  have he:z350 γ=(1/27:ℝ):=by unfold z350; rw [min_eq_right (by linarith)]
  rw [ht] at hH
  rw [he]
  linarith
theorem z953 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a f b c:Id) (τ:ℝ) (hτ:(4/9:ℝ)≤τ) (hτ':τ≤(13/27:ℝ))
  (hW:W.z6 v) (hrep:W.z25 v) (hN:W.z78 v)
  (hProt:∀Z∈W.z0,W.z3 v Z<1→ W.z20 v Z τ)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0<1-τ)
  (hsolY:W.solids Y={f,b,c}) (hf:z44 (W.solids Y) v f)
  (hfb:f≠b) (hfc:f≠c) (hbc:b≠c) (hpair:v b+v c<(14/27:ℝ)) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z2 v Y=2∧Q.z20 v Y τ∧
   (Q.deficits Y).length≤2∧(∀e∈Q.deficits Y,e<(2/27:ℝ))∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y)∧
   Q.z3 v Y=W.z3 v Y+(W.z3 v X-v a-(v b+v c))∧
   τ≤W.z3 v X-v a∧τ≤W.fluid Y+v f:=by
 classical
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 have htype:1≤W.z3 v X∨W.z20 v X τ:=by
  by_cases hh:1≤W.z3 v X
  ·exact Or.inl hh
  ·exact Or.inr (hProt X hX (lt_of_not_ge hh))
 have hH:=W.z465 v X a τ hW.1 ha har hmax htype
 have hC:τ≤W.fluid Y+v f:=by
  by_cases hh:W.z3 v Y<1
  ·exact W.z1366 v Y f τ hrep hf (hProt Y hY hh)
  ·have hvY:W.z3 v Y=W.fluid Y+v f+v b+v c:=by
    simp [z3,hsolY,hfb,hfc,hbc,add_assoc]
   linarith
 have hbS:b∈W.solids Y:=by simp [hsolY]
 have hcS:c∈W.solids Y:=by simp [hsolY]
 have hb:b∈W.pebbles v Y:=(W.z65 v hrep Y).symm ▸ hbS
 have hc:c∈W.pebbles v Y:=(W.z65 v hrep Y).symm ▸ hcS
 have hpY:W.z2 v Y=3:=by
  rw [z2,W.z65 v hrep Y,hsolY]
  simp [hfb,hfc,hbc]
 obtain ⟨_hS,_hSp,_hSc,hCV,hCount,_hP,hList⟩:=W.z279 v X Y a b c hY hXY ha hb hc hbc
 have hpQ:Q.z2 v Y=2:=by change Q.z2 v Y+3=_ at hCount; omega
 have hvQ:Q.z3 v Y=W.z3 v Y+(W.z3 v X-v a-(v b+v c)):=by
  change Q.z3 v Y=_ at hCV
  linarith
 have hlen:(W.deficits Y).length≤1:=by
  by_cases hd:W.z3 v Y<1
  ·have hh:=hN.capacity Y hY hd; omega
  ·have hz:W.deficits Y=[]:=(z180 (hW.2 Y hY).1).mp
    ((hW.2 Y hY).2.trans ((z71 _).mpr (le_of_not_gt hd)))
   simp [hz]
 have hchange:W.z3 v Y-Q.z3 v Y<(2/27:ℝ):=by rw [hvQ]; linarith
 obtain ⟨hL,hE⟩:=z1362 (W.deficits Y) (W.z3 v Y)
  (Q.z3 v Y) (hW.2 Y hY) hlen (hN.entry_lt Y hY) hchange
 change Q.deficits Y=_ at hList
 refine ⟨hpQ,W.z1367 v X Y a f b c τ hW hrep hX hY hXY ha hpX hsolY hf hfb hfc hbc hH hC,
  ?_,?_,hList,hvQ,hH,hC⟩
 ·rwa [hList]
 ·rwa [hList]
theorem z32.z1363 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (hD:W.z32 v k γ) (X Y:C) (a b c:Id) (hY:Y∈W.z0)
  (hpY:W.z2 v Y=3) (hb:v b≤γ) (hc:v c≤γ)
  (hpair:v b+v c<(14/27:ℝ)) (hH:z42 γ≤W.z3 v X-v a)
  (hval:(W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)).z3 v Y=
   W.z3 v Y+(W.z3 v X-v a-(v b+v c))) :
  z26 ((W.z11 v X {a,b,c} (fun _ => Y)
   (z21 (W.fluid X) Y)).z3 v Y)≤(1/18:ℝ):=by
 have hloss:=z1365 γ (W.z3 v X-v a) (v b) (v c) hD.gamma_ge hH hb hc hpair
 have hβ:=hD.three_deficit Y hY hpY
 have hη:0≤ z350 γ:=by unfold z350; apply le_min <;> linarith [hD.gamma_ge]
 have hparams:=(z107 γ hD.gamma_ge).2.2.2.2
 rw [z26,hval]
 apply max_le
 ·norm_num
 ·have hh:1-W.z3 v Y≤z26 (W.z3 v Y):=le_max_right _ _
  linarith
theorem z45.z755 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ}  (h:W.z45 v k)
  (hW:W.z6 v) (hc:W.z0.card=k) (hk:0<k)
  (X Y:C) (a f b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hsolY:W.solids Y={f,b,c}) (hf:z44 (W.solids Y) v f)
  (hfb:f≠b) (hfc:f≠c) (hbc:b≠c) (hpair:v b+v c<(14/27:ℝ))
   :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z149 v (k-1)∧
   Q.z0.card=k-1∧Q.registry=W.registry∧Q.live=W.live\{a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have hb:b∈W.pebbles v Y:=by rw [W.z65 v h.representation Y,hsolY]; simp
 have hcc:c∈W.pebbles v Y:=by rw [W.z65 v h.representation Y,hsolY]; simp
 have hpY:W.z2 v Y=3:=by
  rw [z2,W.z65 v h.representation Y,hsolY]; simp [hfb,hfc,hbc]
 obtain ⟨hpQ,hProtY,hLen,hEntry,hList,hVal,hH,_⟩:=W.z953 v X Y a f b c (4/9:ℝ)
  le_rfl (by norm_num)
  hW h.representation h.numerical h.protection hX hY hXY ha hpX har
  (by convert h.largest_lt using 1; norm_num) hsolY hf hfb hfc hbc hpair
 change Q.z2 v Y=2 at hpQ
 have hLocal:2≤Q.z2 v Y∧
   (Q.z3 v Y<1→ Q.z2 v Y+(Q.deficits Y).length≤4)∧
   (∀ e∈Q.deficits Y,e<(2/27:ℝ))∧
   (Q.z2 v Y=3→ z26 (Q.z3 v Y)≤(1/18:ℝ))∧
   (Q.z3 v Y<1→ Q.z20 v Y (4/9:ℝ)):=
  ⟨by omega,fun _ => by change (Q.deficits Y).length≤2 at hLen; omega,
   hEntry,fun hh => by omega,fun _ => hProtY⟩
 obtain ⟨hQ,hNum,hProt⟩:=W.z646 v X Y a b c (4/9:ℝ)
  hW h.numerical h.protection hX hY hXY ha hb hcc hbc hLocal
 have hRep:Q.z25 v:=W.z200 v X S _ _ h.representation
 obtain ⟨hS,_,_,_,_,hP,_⟩:=W.z279 v X Y a b c hY hXY ha hb hcc hbc
 have hCard:Q.z0.card=k-1:=by change (W.z0.erase X).card=_; rw [Finset.card_erase_of_mem hX,hc]
 have hSub:Q.live⊆W.live:=Finset.sdiff_subset
 have hWater:Q.z18 v<(1/27:ℝ):=
  (W.z146 Q v v hSub (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt h.water_lt
 have hMax:z10 Q.live.toList v 0<(5/9:ℝ):=by
  change z10 (W.live\S).toList v 0<_
  rw [z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hType:Q.z149 v (k-1):=by
  have hge:2*(k-1)≤(Q.z5 v).card:=by
   have hh:=h.pebbles_gt
   change (Q.z5 v).card+3=_ at hP
   omega
  by_cases hgt:2*(k-1)<(Q.z5 v).card
  ·exact Or.inl ⟨hRep,hgt,hNum,hWater,hProt,hMax⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have hTwoCount:=Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hNum.min_two
   exact Or.inr ⟨heq,hTwoCount,hRep,hNum,hWater,hProt,hMax⟩
 exact ⟨hQ,hType,hCard,W.z119 v X S _ _
  (W.z236 S X Y hS),rfl,hP,hList⟩
theorem z32.z755 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ)
  (hW:W.z6 v) (hc:W.z0.card=k) (hk:0<k)
  (X Y:C) (a f b c:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hsolY:W.solids Y={f,b,c}) (hf:z44 (W.solids Y) v f)
  (hfb:f≠b) (hfc:f≠c) (hbc:b≠c) (hpair:v b+v c<(14/27:ℝ))
  (hbγ:v b≤γ) (hcγ:v c≤γ) :
  let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z150 v (k-1) γ∧
   Q.z0.card=k-1∧Q.registry=W.registry∧Q.live=W.live\{a,b,c}∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 let S:=({a,b,c}:Finset Id)
 let Q:=W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 have hb:b∈W.pebbles v Y:=by rw [W.z65 v h.representation Y,hsolY]; simp
 have hcc:c∈W.pebbles v Y:=by rw [W.z65 v h.representation Y,hsolY]; simp
 have hpY:W.z2 v Y=3:=by
  rw [z2,W.z65 v h.representation Y,hsolY]; simp [hfb,hfc,hbc]
 obtain ⟨hpQ,hProtY,hLen,hEntry,hList,hVal,hH,_⟩:=W.z953 v X Y a f b c (z42 γ)
  (z107 γ h.gamma_ge).1 (z107 γ h.gamma_ge).2.1
  hW h.representation h.numerical h.protection hX hY hXY ha hpX har
  h.largest_lt hsolY hf hfb hfc hbc hpair
 change Q.z2 v Y=2 at hpQ
 have hLocal:2≤Q.z2 v Y∧
   (Q.z3 v Y<1→ Q.z2 v Y+(Q.deficits Y).length≤4)∧
   (∀ e∈Q.deficits Y,e<(2/27:ℝ))∧
   (Q.z2 v Y=3→ z26 (Q.z3 v Y)≤(1/18:ℝ))∧
   (Q.z3 v Y<1→ Q.z20 v Y (z42 γ)):=
  ⟨by omega,fun _ => by change (Q.deficits Y).length≤2 at hLen; omega,
   hEntry,fun hh => by omega,fun _ => hProtY⟩
 obtain ⟨hQ,hNum,hProt⟩:=W.z646 v X Y a b c (z42 γ)
  hW h.numerical h.protection hX hY hXY ha hb hcc hbc hLocal
 have hRep:Q.z25 v:=W.z200 v X S _ _ h.representation
 obtain ⟨hS,_,_,_,_,hP,_⟩:=W.z279 v X Y a b c hY hXY ha hb hcc hbc
 have hCard:Q.z0.card=k-1:=by change (W.z0.erase X).card=_; rw [Finset.card_erase_of_mem hX,hc]
 have hSub:Q.live⊆W.live:=Finset.sdiff_subset
 have hWater:Q.z18 v<(4/27:ℝ):=
  (W.z146 Q v v hSub (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt h.water_lt
 have hMax:z10 Q.live.toList v 0<1-z42 γ:=by
  change z10 (W.live\S).toList v 0<_
  rw [z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hTwoY:=h.z1363 W v X Y a b c hY hpY hbγ hcγ hpair hH hVal
 have hOther:∀ Z∈Q.z0,Z≠Y→ Q.z3 v Z=W.z3 v Z∧Q.z2 v Z=W.z2 v Z:=by
  intro Z hZ hne
  refine ⟨(W.z223 v X Y Z S hS hZ hne hW.2).1,?_⟩
  have hs:Q.solids Z=W.solids Z:=W.z243 v X Y Z S hS hZ hne
  simp only [z2,pebbles,hs]
 have hTwo:∀ Z∈Q.z0,Q.z2 v Z=2→ z26 (Q.z3 v Z)≤(1/18:ℝ):=by
  intro Z hZ hp
  by_cases he:Z=Y
  ·subst Z; exact hTwoY
  ·rw [(hOther Z hZ he).1]; exact h.two_deficit Z (Finset.mem_of_mem_erase hZ) ((hOther Z hZ he).2.symm.trans hp)
 have hThree:∀ Z∈Q.z0,Q.z2 v Z=3→ z26 (Q.z3 v Z)≤ z187 γ:=by
  intro Z hZ hp
  by_cases he:Z=Y
  ·subst Z; omega
  ·rw [(hOther Z hZ he).1]; exact h.three_deficit Z (Finset.mem_of_mem_erase hZ) ((hOther Z hZ he).2.symm.trans hp)
 have hType:Q.z150 v (k-1) γ:=by
  have hge:2*(k-1)≤(Q.z5 v).card:=by
   have hh:=h.pebbles_gt
   change (Q.z5 v).card+3=_ at hP
   omega
  by_cases hgt:2*(k-1)<(Q.z5 v).card
  ·have hFront:Q.z151 v (k-1) γ:=by
    apply h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hSub
     (fun _ _ => le_rfl) (z197 _ _ _)
    refine ⟨a,((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1,?_,?_⟩
    ·simp [Q,S]
    ·rw [har]; omega
   exact Or.inl ⟨h.gamma_ge,hRep,hgt,hNum,hWater,hProt,hMax,hTwo,hThree,hFront⟩
  ·have heq:(Q.z5 v).card=2*(k-1):=by omega
   have hTwoCount:=Q.z172 v hQ.1 hRep (by rw [hCard]; exact heq) hNum.min_two
   exact Or.inr ⟨h.gamma_ge,heq,hTwoCount,hRep,hNum,hWater,hProt,hMax,hTwo,hThree⟩
 exact ⟨hQ,hType,hCard,W.z119 v X S _ _
  (W.z236 S X Y hS),rfl,hP,hList⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z862 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (Q:z1 Id C):Prop:=
 ∃a X Y b c,(z4 v W.live.toList)[0]?=some a∧
  a∈W.pebbles v X∧W.z2 v X=2∧W.z80 v=none∧
  W.z361 v k=some Y∧W.z2 v Y=3∧
  b∈W.z63 v (2*k-1) Y∧c∈W.z63 v (2*k-1) Y∧b≠c∧
  (∀e∈W.z63 v (2*k-1) Y,v c≤v e)∧
  (∀e∈W.z63 v (2*k-1) Y,e≠c→ v b≤v e)∧
  (v b+v c<(14/27:ℝ))∧(14/27:ℝ)<W.z3 v X-v a∧
  Q=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
def z475 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (X Y:C) (a:Id) (Q:z1 Id C):Prop:=
 ∃ f b c,W.solids Y={f,b,c}∧z44 (W.solids Y) v f∧
  b∈W.z63 v (2*k-1) Y∧c∈W.z63 v (2*k-1) Y∧
  f≠b∧f≠c∧b≠c∧
  (z4 v W.live.toList).idxOf b<(z4 v W.live.toList).idxOf c∧
  (∀e∈W.pebbles v Y,v c≤v e)∧
  (∀e∈W.pebbles v Y,e≠c→ v b≤v e)∧
  (∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),b∉p.isolated∧c∉p.isolated)∧
  v b+v c<(14/27:ℝ)∧
  Q=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
theorem z45.z446 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hpY:W.z2 v Y=3) (hLate:2≤(W.z63 v (2*A.card-1) Y).card) :
  ∃Q:z1 Id C,W.z475 v A.card X Y a Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v nextA.card∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 have hXY:X≠Y:=by rintro rfl; omega
 obtain ⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso⟩:=
  W.z754 v A.card Y h.representation hpY hLate
 have hb:b∈W.pebbles v Y:=(Finset.mem_filter.mp hbLate).1
 have hcc:c∈W.pebbles v Y:=(Finset.mem_filter.mp hcLate).1
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0<(z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c<(W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ)<z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,_hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal h.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 have hfaili:=z137 w α i A U _ hi hfail
 have hbound:=W.z636 v w α i U (by omega) hα ho hn hv hfaili
 have hbcut:2*A.card-1≤(z4 v W.live.toList).idxOf b:=(Finset.mem_filter.mp hbLate).2
 have hccut:2*A.card≤(z4 v W.live.toList).idxOf c:=by omega
 have hbval:=W.z205 v hW.1.value_nonneg hbcut
 have hcval:=W.z205 v hW.1.value_nonneg hccut
 rw [W.z60 v b hbL] at hbval
 rw [W.z60 v c hcL] at hcval
 have hpair:v b+v c<(14/27:ℝ):=by linarith
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,hList⟩:=h.z755 W v hW hc (by omega)
  X Y a f b c hX hY hXY ha hpX har hsolY hfirst hfb hfc hbc hpair
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1=nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso,hpair,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP,hList⟩
theorem z32.z446 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hpY:W.z2 v Y=3) (hLate:2≤(W.z63 v (2*A.card-1) Y).card) :
  ∃Q:z1 Id C,W.z475 v A.card X Y a Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v nextA.card γ∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 have hXY:X≠Y:=by rintro rfl; omega
 obtain ⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso⟩:=
  W.z754 v A.card Y h.representation hpY hLate
 have hb:b∈W.pebbles v Y:=(Finset.mem_filter.mp hbLate).1
 have hcc:c∈W.pebbles v Y:=(Finset.mem_filter.mp hcLate).1
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0<(z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c<(W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ)<z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,_hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal h.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 have hfaili:=z137 w α i A U _ hi hfail
 have hbound:=W.z636 v w α i U (by omega) hα ho hn hv hfaili
 have hbcut:2*A.card-1≤(z4 v W.live.toList).idxOf b:=(Finset.mem_filter.mp hbLate).2
 have hccut:2*A.card≤(z4 v W.live.toList).idxOf c:=by omega
 have hbval:=W.z205 v hW.1.value_nonneg hbcut
 have hcval:=W.z205 v hW.1.value_nonneg hccut
 rw [W.z60 v b hbL] at hbval
 rw [W.z60 v c hcL] at hcval
 have hpair:v b+v c<(14/27:ℝ):=by linarith
 have hγ:=h.z1501 W v hW.1 w α i U (by omega) hα ho hn hv hfaili
 have hbγ:v b≤γ:=by
  have hh:=hγ.2 _ hbcut
  rwa [W.z60 v b hbL] at hh
 have hcγ:v c≤γ:=by
  have hh:=hγ.2 ((z4 v W.live.toList).idxOf c) (by omega)
  rwa [W.z60 v c hcL] at hh
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,hList⟩:=h.z755 W v hW hc (by omega)
  X Y a f b c hX hY hXY ha hpX har hsolY hfirst hfb hfc hbc hpair hbγ hcγ
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1=nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso,hpair,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP,hList⟩
theorem z62.z446 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hpY:W.z2 v Y=3) (hLate:2≤(W.z63 v (2*A.card-1) Y).card) :
  ∃Q:z1 Id C,W.z475 v A.card X Y a Q∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z207 v nextA.card∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 have hXY:X≠Y:=by rintro rfl; omega
 obtain ⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso⟩:=
  W.z754 v A.card Y h.representation hpY hLate
 have hb:b∈W.pebbles v Y:=(Finset.mem_filter.mp hbLate).1
 have hcc:c∈W.pebbles v Y:=(Finset.mem_filter.mp hcLate).1
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hbL:=((W.z8 Y b).mp (Finset.mem_filter.mp hb).1).1
 have hcL:=((W.z8 Y c).mp (Finset.mem_filter.mp hcc).1).1
 have hab:a≠b:=by
  rintro rfl
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
 have hbrpos:0<(z4 v W.live.toList).idxOf b:=by
  have hne:(z4 v W.live.toList).idxOf b≠(z4 v W.live.toList).idxOf a:=
   fun hh => hab ((List.idxOf_inj (by simp [hbL])).mp hh).symm
  omega
 have hcr:(z4 v W.live.toList).idxOf c<(W.z5 v).card:=
  (W.z64 v c hcL).mp (Finset.mem_filter.mp hcc).2
 have hhigh0:(1/3:ℝ)<z10 W.live.toList v 0:=by
  rw [←har,W.z60 v a haL]
  exact hhigh
 have hmaximal:=step.selection.z299 hranks hk
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 obtain ⟨hbdom,_hcdom⟩:=W.z351 v w α i A U hi hα hv hmaximal h.pebbles_gt hhigh0 hbr hcr
 have cert:=z309 (z17 U) (z4 v W.live.toList) a b c ell t
  (z145 U) (z38 v W.live.nodup_toList)
  (by simp [haL]) (by simp [hbL]) (by simp [hcL]) har hbrpos hbr (by omega) (by omega) hbdom (by omega)
 let Q:=W.z11 v X {a,b,c} (fun _ => Y) (z21 (W.fluid X) Y)
 have hfaili:=z137 w α i A U _ hi hfail
 have hbound:=W.z636 v w α i U (by omega) hα ho hn hv hfaili
 have hbcut:2*A.card-1≤(z4 v W.live.toList).idxOf b:=(Finset.mem_filter.mp hbLate).2
 have hccut:2*A.card≤(z4 v W.live.toList).idxOf c:=by omega
 have hbval:=W.z205 v hW.1.value_nonneg hbcut
 have hcval:=W.z205 v hW.1.value_nonneg hccut
 rw [W.z60 v b hbL] at hbval
 rw [W.z60 v c hcL] at hcval
 have hpair:v b+v c<(14/27:ℝ):=by linarith
 have hmaxa:v a<(13/27:ℝ):=by
  have hh:=W.z60 v a haL
  rw [har] at hh
  exact hh ▸ h.largest_lt
 have htail:(14/27:ℝ)<W.z3 v X-v a:=by linarith [h.clean X hX]
 obtain ⟨_,_,_,hCV,_,_,_⟩:=W.z279 v X Y a b c hY hXY ha hb hcc hbc
 have hCleanY:1≤Q.z3 v Y:=by
  change Q.z3 v Y=_ at hCV
  linarith [h.clean Y hY]
 obtain ⟨hQ,hMode,hCard,hReg,hLive,hP,hList,_⟩:=h.z756 W v hW hc (by omega)
  X Y a b c hX hY hXY ha hb hcc hpX (by omega) hbc hCleanY
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b,c}
  (fun _ => Y) (z21 (W.fluid X) Y) step i ho hn hv
  (by simpa only [z27,hranks,List.mem_toFinset] using! cert)
 have hnext:A.card-1=nextA.card:=by have hh:=step.z46; omega
 exact ⟨Q,⟨f,b,c,hsolY,hfirst,hbLate,hcLate,hfb,hfc,hbc,hbr,hcmin,hbmin,hiso,hpair,rfl⟩,
  hQ,hQv,hnext ▸ hMode,hnext ▸ hCard,hReg,by rw [hLive]; exact Finset.sdiff_subset,hP,hList⟩
theorem z15.z960 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hpY:W.z2 v Y=3) (hLate:2≤(W.z63 v (2*A.card-1) Y).card) :
  step.chosen=i∨∃(Q:z1 Id C) (nextMode:z40),
   (nextMode=mode∨nextMode=z326 mode)∧
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card nextMode∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   W.z475 v A.card X Y a Q∧
   Q.deficits Y=z34 (W.deficits Y) (Q.z3 v Y):=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 rcases hm with rfl | ⟨γ,rfl⟩ | rfl
 ·obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP,hList⟩:=
   z45.z446 W v step ell t hranks i hi hα ho hn hW h hc hv hk
    X Y a hX hY ha hpX har hhigh hpY hLate
  rcases hMode with hD | hE
  ·exact Or.inr ⟨Q,.deficitOrigin,Or.inl rfl,hQ,hQv,hD,hCard,hReg,hLive,hP,hRun,hList⟩
  ·exact Or.inr ⟨Q,.equalityDeficit,Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun,hList⟩
 ·obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP,hList⟩:=
   z32.z446 W v step ell t hranks i hi hα ho hn hW h hc hv hk
    X Y a hX hY ha hpX har hhigh hpY hLate
  rcases hMode with hD | hE
  ·exact Or.inr ⟨Q,.cleanOrigin γ,Or.inl rfl,hQ,hQv,hD,hCard,hReg,hLive,hP,hRun,hList⟩
  ·exact Or.inr ⟨Q,.equalityCleanOrigin γ,Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun,hList⟩
 ·obtain ⟨Q,hRun,hQ,hQv,hMode,hCard,hReg,hLive,hP,hList⟩:=
   z62.z446 W v step ell t hranks i hi hα ho hn hW h hc hv hk
    X Y a hX hY ha hpX har hhigh hpY hLate
  rcases hMode with hD | hE
  ·exact Or.inr ⟨Q,.z59,Or.inl rfl,hQ,hQv,hD,hCard,hReg,hLive,hP,hRun,hList⟩
  ·exact Or.inr ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,hE,hCard,hReg,hLive,hP,hRun,hList⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
private theorem z851 (W:z1 Id C) (Y:C) (r:Id)
  (hr:r∈W.solids Y) (hcard:(W.solids Y).card=2) :
  ∃ z,r≠z∧W.solids Y={r,z}:=by
 obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hcard
 have hh:r=a∨r=b:=by simpa [hs] using! hr
 rcases hh with rfl | rfl
 ·exact ⟨b,hab,hs⟩
 ·exact ⟨a,hab.symm,by rw [hs,Finset.pair_comm]⟩
theorem z1114 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (r:Id) (τ:ℝ) (hrep:W.z25 v)
  (hp:W.z2 v Y=2) (hr:r∈W.pebbles v Y)
  (hprot:W.z20 v Y τ):τ-v r≤ W.fluid Y:=by
 classical
 have hcard:(W.solids Y).card=2:=by rw [← W.z65 v hrep]; exact hp
 obtain ⟨hrs,hrp⟩:=(W.z16 v Y r).mp hr
 obtain ⟨z,hrz,hs⟩:=z851 W Y r hrs hcard
 obtain ⟨p⟩:=hprot
 obtain ⟨p,_⟩:=p.canonical hrs hrp
 have he:p.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hes:=p.nonpebbles_subset he
  have hel:=(W.z8 Y e).mp hes
  exact p.nonpebbles_not_pebble e he ((hrep e hel.1).mp ⟨Y,hel.2⟩)
 have hf:p.first= r∨p.first= z:=by simpa [hs] using! p.first_rank.1
 have hsum:(∑ e∈W.solids Y,v e)= v r+v z:=by simp [hs,hrz]
 have hi:=p.isolatedValue
 have ho:=p.otherValue
 rw [he,Finset.sum_empty,add_zero] at hi
 rw [he,Finset.sum_empty,sub_zero,hsum] at ho
 rcases hf with hf | hf
 ·rw [hf] at hi
  linarith [p.fluid_eq,p.otherFluid_nonneg]
 ·rw [hf] at ho
  linarith [p.fluid_eq,p.isolatedFluid_nonneg]
theorem z1690 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (r:Id) (τ a:ℝ) (hrep:W.z25 v)
  (hp:W.z2 v Z=2) (hr:r∈W.pebbles v Z)
  (hmax:∀ e∈W.live,v e < 1-τ)
  (hZ:1≤ W.z3 v Z∨W.z20 v Z τ)
  (ha:a≤τ):a-v r≤ W.fluid Z:=by
 rcases hZ with hc | hprot
 ·have hcard:(W.solids Z).card=2:=by rw [← W.z65 v hrep]; exact hp
  obtain ⟨z,hrz,hs⟩:=z851 W Z r ((W.z16 v Z r).mp hr).1 hcard
  have hzL:=(W.z8 Z z).mp (by simp [hs]) |>.1
  have hvz:=hmax z hzL
  have hsum:W.z3 v Z= W.fluid Z+v r+v z:=by simp [z3,hs,hrz,add_assoc]
  linarith
 ·linarith [W.z1114 v Z r τ hrep hp hr hprot]
theorem z1691 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (r q:Id) (τ:ℝ) (hW:W.z6 v)
  (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hrep:W.z25 v) (hp:W.z2 v Z=2)
  (hr:r∈W.pebbles v Z) (hq:q∈W.pebbles v Y)
  (hrq:v r≤ v q) (hqτ:v q≤τ) (hprot:W.z20 v Z τ) :
  let Q:=W.exchange v Z Y {r} {q} (v q-v r)
  Q.z6 v∧W.z55 Q v Z∧Q.z20 v Z τ:=by
 classical
 obtain ⟨hrs,hrp⟩:=(W.z16 v Z r).mp hr
 obtain ⟨hqs,hqp⟩:=(W.z16 v Y q).mp hq
 have hf:=W.z1114 v Z r τ hrep hp hr hprot
 have hfund:v q-v r≤ W.fluid Z:=by linarith
 obtain ⟨hQ,heffect⟩:=W.z360 v hW hZ hY hZY hrs hqs hrp hqp hrq hfund
 let Q:=W.exchange v Z Y {r} {q} (v q-v r)
 have hcard:(W.solids Z).card=2:=by rw [← W.z65 v hrep]; exact hp
 obtain ⟨z,hrz,hs⟩:=z851 W Z r hrs hcard
 have hqZ:q∉W.solids Z:=fun hh => Finset.disjoint_left.mp (W.z35 hZY) hh hqs
 have hqz:q≠z:=by intro hh; apply hqZ; simp [hs,hh]
 have hsol:Q.solids Z={q,z}:=by
  rw [show Q= W.exchange v Z Y {r} {q} (v q-v r) from rfl,z111,
   W.z203 Z Y {r} {q} _ hZY
    (Finset.singleton_subset_iff.mpr hrs) (Finset.singleton_subset_iff.mpr hqs)]
  ext e
  simp only [hs,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  aesop
 have hfQ:Q.fluid Z= W.fluid Z-(v q-v r):=
  W.z184 Z Y {r} {q} _ hZY
 have ht:=W.z345 v Z τ hprot
 have htQ:2*τ≤ Q.z3 v Z:=by rw [heffect.values]; exact ht
 have hsum:(∑ e∈Q.solids Z,v e)= v q+v z:=by simp [hsol,hqz]
 have hqsum:τ≤ v q+Q.fluid Z:=by rw [hfQ]; linarith
 have hzsum:τ≤ v z+Q.fluid Z:=by unfold z3 at htQ; rw [hsum] at htQ; linarith
 obtain ⟨first,hfirst⟩:=z126 (Q.solids Z) v (by rw [hsol]; exact Finset.mem_insert_self _ _) hqp
 have hm:first=q∨first=z:=by simpa [hsol] using! hfirst.1
 refine ⟨hQ,heffect,⟨(z517 (Q.solids Z) (Q.fluid Z) v τ first hfirst
  (hQ.1.z43 Z hZ) ?_ ?_ htQ).toWhole⟩⟩
 ·rcases hm with rfl | rfl <;> assumption
 ·rw [hsum]
  rcases hm with rfl | rfl <;> linarith
theorem z1113 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (r q:Id) (τ:ℝ) (hW:W.z6 v)
  (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hrep:W.z25 v) (hp:W.z2 v Z=2)
  (hr:r∈W.pebbles v Z) (hq:q∈W.pebbles v Y)
  (hrq:v r≤ v q) (hqτ:v q≤τ)
  (hmax:∀ e∈W.live,v e < 1-τ)
  (hZtype:1≤ W.z3 v Z∨W.z20 v Z τ) :
  let Q:=W.exchange v Z Y {r} {q} (v q-v r)
  (v q-v r≤ W.fluid Z)∧Q.z6 v∧W.z55 Q v Z∧
   Q.z25 v∧
   (∀ c,W.z20 v c τ→ Q.z20 v c τ):=by
 have hf:=W.z1690 v Z r τ (v q) hrep hp hr hmax hZtype hqτ
 obtain ⟨hrs,hrp⟩:=(W.z16 v Z r).mp hr
 obtain ⟨hqs,hqp⟩:=(W.z16 v Y q).mp hq
 obtain ⟨hQ,heffect⟩:=W.z360 v hW hZ hY hZY hrs hqs hrp hqp hrq hf
 refine ⟨hf,hQ,heffect,heffect.z315 hrep,?_⟩
 intro c hc
 by_cases he:c=Z
 ·subst c
  exact (W.z1691 v Z Y r q τ hW hZ hY hZY hrep hp hr hq hrq hqτ hc).2.2
 ·exact heffect.protection c he τ hc
private theorem z1187 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (cut:ℕ) (q:Id) (hW:W.z6 v) (hY:Y∈W.z0)
  (hp:W.z2 v Y=3) (hq:q∈W.z159 v cut Y)
  (hearly:2≤(W.z159 v cut Y).card)
  (hleast:∀e∈W.z159 v cut Y,v q≤v e) :
  let u:=Function.update v q (min (v q) (7/18))
  let Q:=W.z100 v q (min (v q) (7/18))
  ∀c,Q.z3 u c<1→ Q.z3 u c=W.z3 v c∧
   ∀e∈W.solids c,u e=v e:=by
 classical
 dsimp only
 intro c hd
 by_cases hn:v q≤(7/18:ℝ)
 ·have hu:Function.update v q (min (v q) (7/18))=v:=by
   rw [min_eq_left hn,Function.update_eq_self]
  rw [hu] at*
  exact ⟨rfl,fun _ _ => rfl⟩
 have hclean:=W.z833 v Y cut q hW hY hp hq hearly hleast (lt_of_not_ge hn)
 have hcY:c≠Y:=by intro h; subst c; linarith
 have hqS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
 have hnot:q∉W.solids c:=fun hc => Finset.disjoint_left.mp (W.z35 hcY) hc hqS
 exact ⟨W.z623 v q _ c hnot,
  fun e he => Function.update_of_ne (by intro hh; subst e; exact hnot he) _ _⟩
theorem z15.high_cap (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (h:W.z15 v k mode) (hW:W.z6 v)
  (Y:C) (cut:ℕ) (q:Id) (hY:Y∈W.z0)
  (hp:W.z2 v Y=3) (hq:q∈W.z159 v cut Y)
  (hearly:2≤(W.z159 v cut Y).card)
  (hleast:∀e∈W.z159 v cut Y,v q≤v e) :
  let u:=Function.update v q (min (v q) (7/18))
  let Q:=W.z100 v q (min (v q) (7/18))
  Q.z6 u∧Q.z15 u k mode:=by
 classical
 let u:=Function.update v q (min (v q) (7/18))
 let Q:=W.z100 v q (min (v q) (7/18))
 obtain ⟨hQ,hl,hc,hreg,hfluid,hlists,hps,hP,hwater,hother,hval,hdefcap⟩:=
  W.z1103 v Y cut q hW hY hp hq hearly hleast
 have hqp:IsPebble v q:=(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
 have hcount:∀c,Q.z2 u c=W.z2 v c:=by
  intro c; exact congrArg Finset.card (hps c)
 have hdec:∀e,u e≤v e:=by
  intro e
  by_cases he:e=q
  ·subst e; exact (Function.update_self q _ v).trans_le (min_le_left _ _)
  ·simp only [u,Function.update_of_ne he,le_refl]
 have hfixed:=W.z1187 v Y cut q hW hY hp hq hearly hleast
 have hN (hn:W.z78 v):Q.z78 u:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc'; rw [hcount]; exact hn.min_two c hc'
  ·intro c hc' hd
   rw [hcount,hlists c hc']
   exact hn.capacity c hc' ((hfixed c hd).1 ▸ hd)
  ·intro c hc' e he
   rw [hlists c hc'] at he
   exact hn.entry_lt c hc' e he
  ·intro c hc' hp'
   by_cases hd:Q.z3 u c<1
   ·rw [(hfixed c hd).1]
    exact hn.three_deficit c hc' (hcount c ▸ hp')
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 have hprot (τ:ℝ) (hh:∀c∈W.z0,W.z3 v c<1→ W.z20 v c τ) :
   ∀c∈Q.z0,Q.z3 u c<1→ Q.z20 u c τ:=by
  intro c hc' hd
  obtain ⟨p⟩:=hh c hc' ((hfixed c hd).1 ▸ hd)
  exact ⟨p.z486 (hfixed c hd).2⟩
 have hmax:z10 Q.live.toList u 0≤ z10 W.live.toList v 0:=
  z270 W.live.toList v u
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => hdec e) 0
 refine ⟨hQ,?_⟩
 rcases hm with rfl | ⟨γ,rfl⟩ | rfl
 ·refine ⟨W.z832 v q hqp h.representation,?_,hN h.numerical,?_,hprot _ h.protection,hmax.trans_lt h.largest_lt⟩
  ·rw [hP]; exact h.pebbles_gt
  ·rw [hwater]; exact h.water_lt
 ·refine ⟨h.gamma_ge,W.z832 v q hqp h.representation,?_,hN h.numerical,?_,hprot _ h.protection,hmax.trans_lt h.largest_lt,?_,?_,?_⟩
  ·rw [hP]; exact h.pebbles_gt
  ·rw [hwater]; exact h.water_lt
  ·intro c hc' hp'
   by_cases hd:Q.z3 u c<1
   ·rw [(hfixed c hd).1]; exact h.two_deficit c hc' (hcount c ▸ hp')
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
  ·intro c hc' hp'
   by_cases hd:Q.z3 u c<1
   ·rw [(hfixed c hd).1]; exact h.three_deficit c hc' (hcount c ▸ hp')
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    linarith [(z107 γ h.gamma_ge).2.2.1]
  ·exact W.z1108 Q v u h.frontier (by linarith [h.gamma_ge])
    Finset.Subset.rfl (fun e _ => hdec e) (z1338 W.live v γ q)
 ·refine ⟨W.z832 v q hqp h.representation,?_,?_,?_,hmax.trans_lt h.largest_lt,?_⟩
  ·intro c hc'
   by_contra hh
   have hd:Q.z3 u c<1:=lt_of_not_ge hh
   have hclean:=h.clean c hc'
   rw [←(hfixed c hd).1] at hclean
   linarith
  ·rw [hP]; exact h.pebbles_gt
  ·intro c hc'; rw [hcount]; exact h.min_two c hc'
  ·rw [hwater]; exact h.water_lt
noncomputable def z746 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Option C:=by
 classical
 exact W.z0.toList.find? (fun Y => decide (W.z2 v Y=3∧
  ∀Z∈W.z0,W.z2 v Z=3→
   (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card))
noncomputable def z745 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Option C:=by
 classical
 exact W.z0.toList.find? (fun Z => decide (W.z2 v Z=2∧
  (W.z63 v (2*k-1) Z).Nonempty))
theorem z1324 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z28 v) (hrep:W.z25 v)
  (hc:W.z0.card=k) (hP:2*k<(W.z5 v).card)
  (hupper:∀Y∈W.z0,W.z2 v Y≤3) :
  ∃Y,W.z746 v k=some Y∧Y∈W.z0∧W.z2 v Y=3∧
   (∀Z∈W.z0,W.z2 v Z=3→
    (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card)∧
   ∃pre post:List C,W.z0.toList=pre++Y::post∧
    ∀Z∈pre,¬(W.z2 v Z=3∧∀B∈W.z0,W.z2 v B=3→
     (W.z63 v (2*k-1) B).card≤(W.z63 v (2*k-1) Z).card):=by
 classical
 obtain ⟨Y,hY,hp,hmax⟩:=W.z1676 v (2*k-1) hW hrep (by rwa [hc]) hupper
 cases hd:W.z746 v k with
 | none =>
  have hh:=List.find?_eq_none.mp hd
  have he:=hh Y (Finset.mem_toList.mpr hY)
  simp only [decide_eq_true_eq] at he
  exact (he ⟨hp,hmax⟩).elim
 | some X =>
  have hX:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hd)
  obtain ⟨hpred,pre,post,he,hfirst⟩:=List.find?_eq_some_iff_append.mp hd
  have hh:=of_decide_eq_true hpred
  refine ⟨X,rfl,hX,hh.1,hh.2,pre,post,he,?_⟩
  intro Z hZ
  exact of_decide_eq_false (Lean.Grind.Bool.eq_false_of_not_eq_true (hfirst Z hZ))
theorem z1323 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hk:0<k) (hc:W.z0.card=k) (hW:W.z28 v)
  (hrep:W.z25 v) (hP:2*k<(W.z5 v).card)
  (hmin:∀Z∈W.z0,2≤W.z2 v Z)
  (hupper:∀Z∈W.z0,W.z2 v Z≤3)
  (Y:C) (hY:Y∈W.z0) (hpY:W.z2 v Y=3)
  (hshort:(W.z63 v (2*k-1) Y).card<2)
  (hmax:∀Z∈W.z0,W.z2 v Z=3→
   (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card) :
  ∃Z r,W.z745 v k=some Z∧Z∈W.z0∧Z≠Y∧
   W.z2 v Z=2∧r∈W.z63 v (2*k-1) Z∧
   ∃pre post:List C,W.z0.toList=pre++Z::post∧
    ∀B∈pre,¬(W.z2 v B=2∧(W.z63 v (2*k-1) B).Nonempty):=by
 classical
 obtain ⟨Z,hZ,hZY,hp,r,hr,_⟩:=W.z1672 v hk hc hW hrep hP hmin hupper Y hY hpY hshort hmax
 cases hd:W.z745 v k with
 | none =>
  have hh:=List.find?_eq_none.mp hd
  have he:=hh Z (Finset.mem_toList.mpr hZ)
  simp only [decide_eq_true_eq] at he
  exact (he ⟨hp,⟨r,hr⟩⟩).elim
 | some B =>
  have hB:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hd)
  obtain ⟨hpred,pre,post,he,hfirst⟩:=List.find?_eq_some_iff_append.mp hd
  have hh:=of_decide_eq_true hpred
  obtain ⟨b,hb⟩:=hh.2
  refine ⟨B,b,rfl,hB,?_,hh.1,hb,pre,post,he,?_⟩
  ·intro h; subst B; omega
  ·intro B hB
   exact of_decide_eq_false (Lean.Grind.Bool.eq_false_of_not_eq_true (hfirst B hB))
theorem z1437 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (cut:ℕ) (hearly:2≤(W.z159 v cut Y).card) :
  ∃q,q∈W.z159 v cut Y∧
   (∀e∈W.z159 v cut Y,
    (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
   (∀e∈W.z159 v cut Y,v q≤v e)∧
   (∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),q∉p.isolated):=by
 classical
 let E:=W.z159 v cut Y
 let ids:=z4 v W.live.toList
 change 2≤E.card at hearly
 have hmem:∀e∈E,e∈W.pebbles v Y:=fun e he => (Finset.mem_filter.mp he).1
 have hlive:∀e∈E,e∈W.live:=fun e he => ((W.z8 Y e).mp (Finset.mem_filter.mp (hmem e he)).1).1
 obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image E ids.idxOf (Finset.card_pos.mp (show 0<E.card by omega))
 obtain ⟨e,he,heq⟩:=Finset.exists_mem_ne (show 1<E.card by omega) q
 have hr:ids.idxOf e< ids.idxOf q:=by
  have hn:ids.idxOf e≠ids.idxOf q:=fun hh => heq ((List.idxOf_inj (by simp [ids,hlive e he])).mp hh)
  have hh:=hmax e he
  omega
 exact ⟨q,hq,hmax,fun e he => W.z140 v e q (hlive e he) (hlive q hq) (hmax e he),
  fun τ p => W.z1531 v Y q e (hmem q hq) (hmem e he) hr τ p⟩
theorem z55.z694 {W M:z1 Id C} {v:Id→ ℝ} {Z:C}
  (h:W.z55 M v Z) (hN:W.z78 v):M.z78 v:=by
 refine ⟨?_,?_,?_,?_⟩
 ·intro c hc
  rw [h.pebbleCounts]
  exact hN.min_two c (h.z0 ▸ hc)
 ·intro c hc hd
  have hcW:=h.z0 ▸ hc
  rw [h.pebbleCounts,h.lists c hcW]
  exact hN.capacity c hcW (h.values c ▸ hd)
 ·intro c hc e he
  have hcW:=h.z0 ▸ hc
  rw [h.lists c hcW] at he
  exact hN.entry_lt c hcW e he
 ·intro c hc hp
  rw [h.values]
  exact hN.three_deficit c (h.z0 ▸ hc) (h.pebbleCounts c ▸ hp)
noncomputable def z831:z40→ ℝ
 | .cleanOrigin γ => z42 γ
 | _ => 4/9
theorem z15.z1379 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (h:W.z15 v k mode) (hW:W.z6 v)
  (Z Y:C) (r q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hp:W.z2 v Z=2) (hr:r∈W.pebbles v Z) (hq:q∈W.pebbles v Y)
  (hrq:v r≤v q) (hcap:v q≤(7/18:ℝ)) :
  let Q:=W.exchange v Z Y {r} {q} (v q-v r)
  v q-v r≤W.fluid Z∧Q.z6 v∧W.z55 Q v Z∧Q.z15 v k mode:=by
 classical
 let τ:=z831 mode
 have hrep:W.z25 v:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.representation
 have hτ:(7/18:ℝ)≤τ:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl
  ·norm_num [τ,z831]
  ·have hh:=(z107 γ h.gamma_ge).1
   change (7/18:ℝ)≤ z42 γ
   linarith
  ·norm_num [τ,z831]
 have hmax:∀e∈W.live,v e<1-τ:=by
  intro e he
  have hl:v e≤ z10 W.live.toList v 0:=by
   have hh:=W.z205 v hW.1.value_nonneg
    (Nat.zero_le ((z4 v W.live.toList).idxOf e))
   have hg:=List.getElem?_idxOf (show e∈z4 v W.live.toList by simpa using! he)
   simpa only [z10,z29,hg,Option.map_some,Option.getD_some] using! hh
  rcases hm with rfl|⟨γ,rfl⟩|rfl
  ·change v e<1-(4/9:ℝ); linarith [h.largest_lt]
  ·exact hl.trans_lt h.largest_lt
  ·change v e<1-(4/9:ℝ); linarith [h.largest_lt]
 have htype:1≤W.z3 v Z∨W.z20 v Z τ:=by
  by_cases hc:1≤W.z3 v Z
  ·exact Or.inl hc
  have hd:W.z3 v Z<1:=lt_of_not_ge hc
  rcases hm with rfl|⟨γ,rfl⟩|rfl
  ·exact Or.inr (h.protection Z hZ hd)
  ·exact Or.inr (h.protection Z hZ hd)
  ·exact (hc (h.clean Z hZ)).elim
 obtain ⟨hfund,hQ,hef,hrepQ,hprot⟩:=W.z1113 v Z Y r q τ hW hZ hY hZY
  hrep hp hr hq hrq (hcap.trans hτ) hmax htype
 refine ⟨hfund,hQ,hef,?_⟩
 rcases hm with rfl|⟨γ,rfl⟩|rfl
 ·refine ⟨hrepQ,?_,hef.z694 h.numerical,?_,?_,?_⟩
  ·simpa only [z5,hef.live] using! h.pebbles_gt
  ·simpa only [z18,hef.live] using! h.water_lt
  ·intro c hc hd
   exact hprot c (h.protection c (hef.z0 ▸ hc) (hef.values c ▸ hd))
  ·simpa only [hef.live] using! h.largest_lt
 ·refine ⟨h.gamma_ge,hrepQ,?_,hef.z694 h.numerical,?_,?_,?_,?_,?_,?_⟩
  ·simpa only [z5,hef.live] using! h.pebbles_gt
  ·simpa only [z18,hef.live] using! h.water_lt
  ·intro c hc hd
   exact hprot c (h.protection c (hef.z0 ▸ hc) (hef.values c ▸ hd))
  ·simpa only [hef.live] using! h.largest_lt
  ·intro c hc hp';rw [hef.values];exact h.two_deficit c (hef.z0 ▸ hc) (hef.pebbleCounts c ▸ hp')
  ·intro c hc hp';rw [hef.values];exact h.three_deficit c (hef.z0 ▸ hc) (hef.pebbleCounts c ▸ hp')
  ·simpa only [z151,hef.live] using! h.frontier
 ·refine ⟨hrepQ,?_,?_,?_,?_,?_⟩
  ·intro c hc;rw [hef.values];exact h.clean c (hef.z0 ▸ hc)
  ·simpa only [z5,hef.live] using! h.pebbles_gt
  ·intro c hc;rw [hef.pebbleCounts];exact h.min_two c (hef.z0 ▸ hc)
  ·simpa only [hef.live] using! h.largest_lt
  ·simpa only [z18,hef.live] using! h.water_lt
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [LinearOrder Id]
theorem z1395 (S:Finset Id) (v:Id→ ℝ)
  (q e:Id) (cap:ℝ) (he:e∈S) (hq:cap≤ v q) (hecap:v e < cap) :
  (z4 (Function.update v q cap) S.toList).idxOf e=
   (z4 v S.toList).idxOf e:=by
 classical
 have heq:e≠q:=by intro h; subst e; linarith
 rw [z500 S _ e he,
  z500 S v e he]
 congr 1
 apply Finset.filter_congr
 intro a _
 have hb:Function.update v q cap e= v e:=Function.update_of_ne heq _ _
 by_cases haq:a= q
 ·subst a
  have ho:z86 v q e:=Or.inl (hecap.trans_le hq)
  have hn:z86 (Function.update v q cap) q e:=by
   left
   simpa only [Function.update_self,hb] using! hecap
  simp only [ho,hn]
 ·simp only [z86,Function.update_of_ne haq,hb]
theorem z759 (S:Finset Id) (v:Id→ ℝ) (q:Id) (hq:q∈S)
  (cap:ℝ) (k:ℕ)
  (htail:∀ e∈S,k≤(z4 v S.toList).idxOf e→ v e < cap) :
  let v':=Function.update v q (min (v q) cap)
  (∀ e∈S,k≤(z4 v S.toList).idxOf e→
   (z4 v' S.toList).idxOf e=(z4 v S.toList).idxOf e)∧
  (cap < v q→ (z4 v' S.toList).idxOf q < k)∧
  (∀ cut,k≤ cut→ ∀ e∈S,
   cut≤(z4 v' S.toList).idxOf e↔
   cut≤(z4 v S.toList).idxOf e):=by
 classical
 by_cases hsmall:v q≤ cap
 ·have heq:Function.update v q (min (v q) cap)= v:=by
   rw [min_eq_left hsmall]
   exact Function.update_eq_self q v
  refine ⟨?_,?_,?_⟩
  ·intro e he hr; rw [heq]
  ·intro hh; exact (not_lt_of_ge hsmall hh).elim
  ·intro cut hc e he; rw [heq]
 have hcap:cap < v q:=lt_of_not_ge hsmall
 rw [min_eq_right hcap.le]
 let v':=Function.update v q cap
 have hfixed:∀ e∈S,k≤(z4 v S.toList).idxOf e→
   (z4 v' S.toList).idxOf e=(z4 v S.toList).idxOf e:=by
  intro e he hr
  exact z1395 S v q e cap he hcap.le (htail e he hr)
 have hqnew:(z4 v' S.toList).idxOf q < k:=by
  let ids:=z4 v S.toList
  by_cases hlen:k < ids.length
  ·let e:=ids[k]'hlen
   have heS:e∈S:=by
    exact Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
   have her:ids.idxOf e= k:=(z38 v S.nodup_toList).idxOf_getElem k hlen
   have hecap:v e < cap:=htail e heS (by change k≤ ids.idxOf e; rw [her])
   have heq:e≠q:=by intro hh; have hhval:=congrArg v hh; linarith
   have hqe:z86 v' q e:=by
    left
    simpa only [v',Function.update_self,Function.update_of_ne heq] using! hecap
   have hlt:=(z335 _ v' (z155 v' S.toList)
    (by simp [hq]) (by simp [heS]) (Ne.symm heq)).mp hqe
   have her':=hfixed e heS (by change k≤ ids.idxOf e; rw [her])
   rw [her'] at hlt
   exact her ▸ hlt
  ·have hqm:q∈z4 v' S.toList:=by simp [hq]
   have hh:=List.idxOf_lt_length_of_mem hqm
   have hle:(z4 v' S.toList).length≤ k:=by
    simpa only [ids,z85,Finset.length_toList] using! le_of_not_gt hlen
   exact hh.trans_le hle
 refine ⟨hfixed,fun _ => hqnew,?_⟩
 intro cut hcut e he
 change cut≤(z4 v' S.toList).idxOf e↔ cut≤(z4 v S.toList).idxOf e
 by_cases hlate:k≤(z4 v S.toList).idxOf e
 ·rw [hfixed e he hlate]
 by_cases heq:e= q
 ·subst e
  constructor <;> intro hh <;> omega
 ·have hdec:∀ a∈S,v' a≤ v a:=by
   intro a _
   by_cases haq:a= q
   ·subst a; simpa only [v',Function.update_self] using! hcap.le
   ·simp only [v',Function.update_of_ne haq,le_refl]
  have hefixed:v' e= v e:=Function.update_of_ne heq _ _
  have hh:=z401 S S v v'
   (fun _ hh => hh) hdec e he hefixed
  simp only [Finset.sdiff_self,Finset.filter_empty,Finset.card_empty,add_zero] at hh
  constructor <;> intro hc <;> omega
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1377 (W:z1 Id C) (v:Id→ ℝ) (q:Id) {k:ℕ}
  (hk:0<k) (hq:q∈W.live) (hqp:IsPebble v q)
  (htail:∀e∈W.live,k≤(z4 v W.live.toList).idxOf e→ v e<(7/18:ℝ)) :
  let u:=Function.update v q (min (v q) (7/18))
  let N:=W.z100 v q (min (v q) (7/18))
  (∀Y,N.z63 u (2*k-1) Y=W.z63 v (2*k-1) Y)∧
   ((7/18:ℝ)<v q→ (z4 u N.live.toList).idxOf q<k):=by
 have hr:=z759 W.live v q hq (7/18) k htail
 refine ⟨?_,hr.2.1⟩
 intro Y
 simp only [z63,W.z588 v q hqp]
 apply Finset.filter_congr
 intro e he
 exact hr.2.2 (2*k-1) (by omega) e ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1
theorem z1376 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (r q:Id) {k:ℕ} (hk:0<k) (hZY:Z≠Y)
  (hr:r∈W.z63 v (2*k-1) Z)
  (hq:q∈W.z159 v (2*k-1) Y)
  (htail:∀e∈W.live,k≤(z4 v W.live.toList).idxOf e→ v e<(7/18:ℝ)) :
  let u:=Function.update v q (min (v q) (7/18))
  let N:=W.z100 v q (min (v q) (7/18))
  let Q:=N.exchange u Z Y {r} {q} (u q-u r)
  Q.z63 u (2*k-1) Y=insert r (W.z63 v (2*k-1) Y)∧
   r∉W.z63 v (2*k-1) Y∧
   (∀B,B≠Z→ B≠Y→ Q.z63 u (2*k-1) B=W.z63 v (2*k-1) B):=by
 classical
 let u:=Function.update v q (min (v q) (7/18))
 let N:=W.z100 v q (min (v q) (7/18))
 let Q:=N.exchange u Z Y {r} {q} (u q-u r)
 have hrP:=(Finset.mem_filter.mp hr).1
 have hqP:=(Finset.mem_filter.mp hq).1
 have hrS:=(Finset.mem_filter.mp hrP).1
 have hqS:=(Finset.mem_filter.mp hqP).1
 have hrL:=((W.z8 Z r).mp hrS).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hrq:r≠q:=by intro he; subst r; exact Finset.disjoint_left.mp (W.z35 hZY) hrS hqS
 have hrn:r∉W.solids Y:=fun hh => Finset.disjoint_left.mp (W.z35 hZY) hrS hh
 have hrpu:IsPebble u r:=(z527 v q (Finset.mem_filter.mp hqP).2 r).mpr (Finset.mem_filter.mp hrP).2
 have hcap:=W.z1377 v q hk hqL (Finset.mem_filter.mp hqP).2 htail
 have htail':=(z759 W.live v q hqL (7/18) k htail).2.2 (2*k-1) (by omega)
 have hrlate:2*k-1≤(z4 u N.live.toList).idxOf r:=(htail' r hrL).mpr (Finset.mem_filter.mp hr).2
 have hqearly:¬2*k-1≤(z4 u N.live.toList).idxOf q:=by
  intro hh
  exact not_le_of_gt (Finset.mem_filter.mp hq).2 ((htail' q hqL).mp hh)
 have hsol:Q.solids Y=(N.solids Y\{q})∪{r}:=by
  exact N.z204 Z Y {r} {q} (u q-u r) hZY
   (Finset.singleton_subset_iff.mpr hrS) (Finset.singleton_subset_iff.mpr hqS)
 have hpeq:Q.pebbles u Y=(N.pebbles u Y\{q})∪{r}:=by
  ext e
  simp only [z16,hsol,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  ·rintro ⟨(⟨he,hen⟩|rfl),hp⟩
   ·exact Or.inl ⟨⟨he,hp⟩,hen⟩
   ·exact Or.inr rfl
  ·rintro (⟨⟨he,hp⟩,hen⟩|rfl)
   ·exact ⟨Or.inl ⟨he,hen⟩,hp⟩
   ·exact ⟨Or.inr rfl,hrpu⟩
 refine ⟨?_,fun he => hrn (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,?_⟩
 ·change (Q.pebbles u Y).filter _=insert r _
  rw [hpeq,←hcap.1 Y]
  change (((N.pebbles u Y\{q})∪{r}).filter
   (fun e => 2*k-1≤(z4 u N.live.toList).idxOf e))=
   insert r ((N.pebbles u Y).filter (fun e => 2*k-1≤(z4 u N.live.toList).idxOf e))
  ext e
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert]
  constructor
  ·rintro ⟨(⟨he,heq⟩|rfl),hl⟩
   ·exact Or.inr ⟨he,hl⟩
   ·exact Or.inl rfl
  ·rintro (rfl|⟨he,hl⟩)
   ·exact ⟨Or.inr rfl,hrlate⟩
   ·exact ⟨Or.inl ⟨he,fun heq => hqearly (heq ▸ hl)⟩,hl⟩
 ·intro B hBZ hBY
  have hs:Q.solids B=N.solids B:=N.z153 Z Y {r} {q} (u q-u r) B hBZ hBY
   (Finset.singleton_subset_iff.mpr hrS) (Finset.singleton_subset_iff.mpr hqS)
  have hp:Q.pebbles u B=N.pebbles u B:=by simp only [pebbles,hs]
  change (Q.pebbles u B).filter _=W.z63 v (2*k-1) B
  rw [hp]
  exact hcap.1 B
def z863 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (Y:C)
  (Q:z1 Id C) (u:Id→ ℝ):Prop:=
 ∃ Z r q,W.z745 v k=some Z∧Z∈W.z0∧Z≠Y∧
  W.z2 v Z=2∧r∈W.z63 v (2*k-1) Z∧
  q∈W.z159 v (2*k-1) Y∧
  (∀e∈W.z159 v (2*k-1) Y,
   (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
  (∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),q∉p.isolated)∧
  u=Function.update v q (min (v q) (7/18))∧
  0≤u q-u r∧u q-u r≤W.fluid Z∧
  Q=(W.z100 v q (min (v q) (7/18))).exchange u Z Y {r} {q} (u q-u r)
structure z287 (W Q:z1 Id C) (v u:Id→ ℝ) (Y:C):Prop where
 live:Q.live=W.live
 z0:Q.z0=W.z0
 registry:Q.registry=W.registry
 lists:∀c∈W.z0,Q.deficits c=W.deficits c
 pebbleCounts:∀c,Q.z2 u c=W.z2 v c
 z5:Q.z5 u=W.z5 v
 water:Q.z18 u=W.z18 v
 decrease:∀e,u e≤v e
 outsideValues:∀c,c≠Y→ Q.z3 u c=W.z3 v c
 sourceValue:Q.z3 u Y≤W.z3 v Y
theorem z15.z1385 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (h:W.z15 v k mode) (hW:W.z6 v) (hk:0<k)
  (hc:W.z0.card=k) (hupper:∀Z∈W.z0,W.z2 v Z≤3)
  (htail:∀e∈W.live,k≤(z4 v W.live.toList).idxOf e→ v e<(7/18:ℝ))
  (Y:C) (hY:Y∈W.z0) (hpY:W.z2 v Y=3)
  (hshort:(W.z63 v (2*k-1) Y).card<2)
  (hmax:∀Z∈W.z0,W.z2 v Z=3→
   (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card) :
  ∃u Q,W.z863 v k Y Q u∧Q.z6 u∧Q.z15 u k mode∧
   W.z287 Q v u Y∧
   (Q.z63 u (2*k-1) Y).card=(W.z63 v (2*k-1) Y).card+1∧
   (∀Z∈Q.z0,Q.z2 u Z=3→
    (Q.z63 u (2*k-1) Z).card≤(Q.z63 u (2*k-1) Y).card)∧
   (∀e∈Q.live,k≤(z4 u Q.live.toList).idxOf e→ u e<(7/18:ℝ)):=by
 classical
 have hrep:W.z25 v:=by rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.representation
 have hP:2*k<(W.z5 v).card:=by rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.pebbles_gt
 have hmin:∀Z∈W.z0,2≤W.z2 v Z:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl
  ·exact h.numerical.min_two
  ·exact h.numerical.min_two
  ·exact h.min_two
 obtain ⟨Z,r,hfirst,hZ,hZY,hpZ,hr,_⟩:=
  W.z1323 v hk hc hW.1 hrep hP hmin hupper Y hY hpY hshort hmax
 have hearly:=W.z1689 v (2*k-1) Y hpY hshort
 obtain ⟨q,hq,hrank,hleast,hiso⟩:=W.z1437 v Y (2*k-1) hearly
 have hrP:=(Finset.mem_filter.mp hr).1
 have hqP:=(Finset.mem_filter.mp hq).1
 have hrS:=(Finset.mem_filter.mp hrP).1
 have hqS:=(Finset.mem_filter.mp hqP).1
 have hrL:=((W.z8 Z r).mp hrS).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hrq:r≠q:=by rintro rfl; exact Finset.disjoint_left.mp (W.z35 hZY) hrS hqS
 have hvle:v r≤v q:=W.z140 v q r hqL hrL (by
  have h1:=(Finset.mem_filter.mp hr).2
  have h2:=(Finset.mem_filter.mp hq).2
  omega)
 have hrsmall:=htail r hrL (by have hh:=(Finset.mem_filter.mp hr).2; omega)
 let u:=Function.update v q (min (v q) (7/18))
 let N:=W.z100 v q (min (v q) (7/18))
 let Q:=N.exchange u Z Y {r} {q} (u q-u r)
 have huv:∀e,u e≤v e:=by
  intro e
  by_cases he:e=q
  ·subst e; simpa only [u,Function.update_self] using! (min_le_left (v q) (7/18:ℝ))
  ·simp [u,Function.update_of_ne he]
 have hur:u r=v r:=Function.update_of_ne hrq _ _
 have huq:u q=min (v q) (7/18):=by simp [u]
 have hruq:u r≤u q:=by rw [hur,huq]; exact le_min hvle hrsmall.le
 have hNc:=W.z1103 v Y (2*k-1) q hW hY hpY hq hearly hleast
 obtain ⟨hN,hModeN⟩:=z15.high_cap W v hm h hW Y (2*k-1) q hY hpY hq hearly hleast
 have hpN:N.z2 u Z=2:=by
  change (N.pebbles u Z).card=2
  rw [hNc.2.2.2.2.2.2.1 Z]
  exact hpZ
 have hrN:r∈N.pebbles u Z:=by rw [hNc.2.2.2.2.2.2.1 Z]; exact hrP
 have hqN:q∈N.pebbles u Y:=by rw [hNc.2.2.2.2.2.2.1 Y]; exact hqP
 obtain ⟨hfund,hQ,hef,hMode⟩:=z15.z1379 N u hm hModeN hN Z Y r q hZ hY hZY hpN hrN hqN hruq (by rw [huq]; exact min_le_right _ _)
 have heffect:W.z287 Q v u Y:=by
  refine ⟨hef.live,hef.z0,hef.registry,?_,?_,?_,?_,huv,?_,?_⟩
  ·intro c hc
   exact (hef.lists c hc).trans (hNc.2.2.2.2.2.1 c hc)
  ·intro c
   exact (hef.pebbleCounts c).trans (congrArg Finset.card (hNc.2.2.2.2.2.2.1 c))
  ·rw [z5,hef.live]
   exact hNc.2.2.2.2.2.2.2.1
  ·simpa only [z18,hef.live] using! hNc.2.2.2.2.2.2.2.2.1
  ·intro c hc
   exact (hef.values c).trans (hNc.2.2.2.2.2.2.2.2.2.1 c hc)
  ·rw [hef.values,hNc.2.2.2.2.2.2.2.2.2.2.1]
   linarith [min_le_left (v q) (7/18:ℝ)]
 have hprogress:=W.z1376 v Z Y r q hk hZY hr hq htail
 have hcard:(Q.z63 u (2*k-1) Y).card=(W.z63 v (2*k-1) Y).card+1:=by
  rw [hprogress.1,Finset.card_insert_of_notMem hprogress.2.1]
 refine ⟨u,Q,⟨Z,r,q,hfirst,hZ,hZY,hpZ,hr,hq,hrank,hiso,rfl,sub_nonneg.mpr hruq,hfund,rfl⟩,
  hQ,hMode,heffect,hcard,?_,?_⟩
 ·intro B hB hpB
  have hpOld:W.z2 v B=3:=(heffect.pebbleCounts B).symm.trans hpB
  by_cases hBY:B=Y
  ·subst B; exact le_rfl
  have hBZ:B≠Z:=by intro he; subst B; omega
  rw [hprogress.2.2 B hBZ hBY,hcard]
  exact (hmax B (heffect.z0 ▸ hB) hpOld).trans (Nat.le_succ _)
 ·intro e he hidx
  have heW:e∈W.live:=heffect.live ▸ he
  have hiW:k≤(z4 v W.live.toList).idxOf e:=
   ((z759 W.live v q hqL (7/18) k htail).2.2 k le_rfl e heW).mp hidx
  exact (huv e).trans_lt (htail e heW hiW)
omit [LinearOrder Id] in
theorem z287.refl (W:z1 Id C) (v:Id→ ℝ) (Y:C) :
  W.z287 W v v Y:=
 ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl,rfl,rfl,fun _ => le_rfl,fun _ _ => rfl,le_rfl⟩
omit [LinearOrder Id] in
theorem z287.trans {W Q R:z1 Id C} {v u z:Id→ ℝ} {Y:C}
  (h:W.z287 Q v u Y) (g:Q.z287 R u z Y) :
  W.z287 R v z Y:=
 ⟨g.live.trans h.live,g.z0.trans h.z0,g.registry.trans h.registry,
  fun c hc => (g.lists c (h.z0 ▸ hc)).trans (h.lists c hc),
  fun c => (g.pebbleCounts c).trans (h.pebbleCounts c),g.z5.trans h.z5,
  g.water.trans h.water,fun e => (g.decrease e).trans (h.decrease e),
  fun c hc => (g.outsideValues c hc).trans (h.outsideValues c hc),g.sourceValue.trans h.sourceValue⟩
inductive z431 (k:ℕ) (Y:C) :
  z1 Id C→ (Id→ ℝ)→ z1 Id C→ (Id→ ℝ)→ ℕ→ Prop
 | refl (W v):z431 k Y W v W v 0
 | cons {W v Q u R z n} (source:W.z2 v Y=3)
   (step:W.z863 v k Y Q u)
   (tail:z431 k Y Q u R z n) :
   z431 k Y W v R z (n+1)
theorem z15.z961 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (h:W.z15 v k mode) (hW:W.z6 v) (hk:0<k)
  (hc:W.z0.card=k) (hupper:∀Z∈W.z0,W.z2 v Z≤3)
  (htail:∀e∈W.live,k≤(z4 v W.live.toList).idxOf e→ v e<(7/18:ℝ))
  (Y:C) (hY:Y∈W.z0) (hpY:W.z2 v Y=3)
  (hmax:∀Z∈W.z0,W.z2 v Z=3→
   (W.z63 v (2*k-1) Z).card≤(W.z63 v (2*k-1) Y).card) :
  ∃n u Q,z431 k Y W v Q u n∧
   n≤2-(W.z63 v (2*k-1) Y).card∧
   Q.z6 u∧Q.z15 u k mode∧W.z287 Q v u Y∧
   Y∈Q.z0∧Q.z2 u Y=3∧
   2≤(Q.z63 u (2*k-1) Y).card:=by
 classical
 by_cases hd:2≤(W.z63 v (2*k-1) Y).card
 ·exact ⟨0,v,W,.refl W v,Nat.zero_le _,hW,h,.refl W v Y,hY,hpY,hd⟩
 ·obtain ⟨u,Q,hstep,hQ,hMode,hef,hprogress,hmaxQ,htailQ⟩:=
   z15.z1385 W v hm h hW hk hc hupper htail Y hY hpY (lt_of_not_ge hd) hmax
  have hcQ:Q.z0.card=k:=by rw [hef.z0]; exact hc
  have huQ:∀Z∈Q.z0,Q.z2 u Z≤3:=by
   intro Z hZ
   rw [hef.pebbleCounts]
   exact hupper Z (hef.z0 ▸ hZ)
  have hYQ:Y∈Q.z0:=hef.z0 ▸ hY
  have hpYQ:Q.z2 u Y=3:=(hef.pebbleCounts Y).trans hpY
  obtain ⟨n,z,R,htrace,hn,hR,hModeR,hefR,hYR,hpYR,hLate⟩:=
   z15.z961 Q u hm hMode hQ hk hcQ huQ htailQ Y hYQ hpYQ hmaxQ
  exact ⟨n+1,z,R,.cons hpY hstep htrace,by omega,hR,hModeR,hef.trans hefR,hYR,hpYR,hLate⟩
termination_by 2-(W.z63 v (2*k-1) Y).card
decreasing_by omega
theorem z1375 (W:z1 Id C) (v:Id→ ℝ)
  (X Y Z:C) (a q r:Id) {k:ℕ} (hk:0 < k)
  (ha:a∈W.pebbles v X) (har:(z4 v W.live.toList).idxOf a=0)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=3)
  (hq:q∈W.z159 v (2*k-1) Y)
  (hr:r∈W.z63 v (2*k-1) Z) :
  let u:=Function.update v q (min (v q) (7/18))
  let N:=W.z100 v q (min (v q) (7/18))
  let Q:=N.exchange u Z Y {r} {q} (u q-u r)
  u a= v a∧Q.location a= W.location a∧a∈Q.pebbles u X∧
   Q.z2 u X=2∧(z4 u Q.live.toList).idxOf a=0∧
   Q.live= W.live:=by
 classical
 let u:=Function.update v q (min (v q) (7/18))
 let N:=W.z100 v q (min (v q) (7/18))
 let Q:=N.exchange u Z Y {r} {q} (u q-u r)
 have hXY:X≠Y:=by rintro rfl; omega
 have hqP:=(Finset.mem_filter.mp hq).1
 have hrP:=(Finset.mem_filter.mp hr).1
 have haS:=(Finset.mem_filter.mp ha).1
 have hqS:=(Finset.mem_filter.mp hqP).1
 have hrS:=(Finset.mem_filter.mp hrP).1
 have haL:=((W.z8 X a).mp haS).1
 have haq:a≠q:=by
  intro he; subst a
  exact Finset.disjoint_left.mp (W.z35 hXY) haS hqS
 have harne:a≠r:=by
  intro he; subst a
  have hh:=(Finset.mem_filter.mp hr).2
  omega
 have hqpu:=(z527 v q (Finset.mem_filter.mp hqP).2 q).mpr (Finset.mem_filter.mp hqP).2
 have hu:u a= v a:=Function.update_of_ne haq _ _
 have hloc:Q.location a= W.location a:=by
  exact N.z235 Z Y {r} {q} (u q-u r)
   (by simpa using! harne) (by simpa using! haq)
 have haQ:a∈Q.pebbles u X:=by
  apply (Q.z16 u X a).mpr
  refine ⟨(Q.z8 X a).mpr ⟨haL,?_⟩,?_⟩
  ·rw [hloc]; exact ((W.z8 X a).mp haS).2
  ·change (2/9:ℝ)≤ u a
   rw [hu]; exact (Finset.mem_filter.mp ha).2
 have hu_le:∀ e∈W.live,u e≤ v e:=by
  intro e _
  by_cases he:e= q
  ·subst e; simpa only [u,Function.update_self] using! min_le_left (v q) (7/18:ℝ)
  ·exact le_of_eq (Function.update_of_ne he _ _)
 have hRank:(z4 u Q.live.toList).idxOf a=0:=by
  have hh:=z401 W.live W.live v u
   (Finset.Subset.refl _) hu_le a haL hu
  change (z4 u W.live.toList).idxOf a=0
  rw [har] at hh
  omega
 have hpQ:Q.z2 u X=2:=by
  by_cases hXZ:X= Z
  ·subst Z
   have hsol:Q.solids X=(N.solids X \ {r}) ∪ {q}:=
    N.z203 X Y {r} {q} (u q-u r) hXY
     (Finset.singleton_subset_iff.mpr hrS) (Finset.singleton_subset_iff.mpr hqS)
   have hpeb:Q.pebbles u X= insert q ((N.pebbles u X).erase r):=by
    ext e
    simp only [pebbles,hsol,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,
     Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
    constructor
    ·rintro ⟨(⟨he,hen⟩|rfl),hp⟩
     ·exact Or.inr ⟨hen,he,hp⟩
     ·exact Or.inl rfl
    ·rintro (rfl|⟨hen,he,hp⟩)
     ·exact ⟨Or.inr rfl,hqpu⟩
     ·exact ⟨Or.inl ⟨he,hen⟩,hp⟩
   have hrN:r∈N.pebbles u X:=(W.z588 v q (Finset.mem_filter.mp hqP).2 X).symm ▸ hrP
   have hqN:q∉N.pebbles u X:=by
    intro hh
    have hh':q∈W.solids X:=(Finset.mem_filter.mp hh).1
    exact Finset.disjoint_left.mp (W.z35 hXY) hh' hqS
   unfold z2
   rw [hpeb,Finset.card_insert_of_notMem (fun hh => hqN (Finset.mem_of_mem_erase hh)),
    Finset.card_erase_of_mem hrN,W.z588 v q (Finset.mem_filter.mp hqP).2 X]
   change W.z2 v X-1+1=2
   omega
  ·have hsol:Q.solids X= N.solids X:=N.z153 Z Y {r} {q}
    (u q-u r) X hXZ hXY (Finset.singleton_subset_iff.mpr hrS) (Finset.singleton_subset_iff.mpr hqS)
   have hpeb:Q.pebbles u X= N.pebbles u X:=by simp only [pebbles,hsol]
   change (Q.pebbles u X).card=2
   rw [hpeb,W.z588 v q (Finset.mem_filter.mp hqP).2 X]
   exact hpX
 exact ⟨hu,hloc,haQ,hpQ,hRank,rfl⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z287.z402 {W Q:z1 Id C} {v u:Id→ ℝ} {Y:C}
  (hef:W.z287 Q v u Y) (hW:W.z28 v)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hv:W.z7 v w i U):Q.z7 u w i U:=by
 intro r
 rw [hef.live]
 exact (z270 W.live.toList v u
  (fun e he => hW.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => hef.decrease e) r).trans (hv r)
theorem z431.anchor {k:ℕ} {Y X:C} {a:Id}
  {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z431 k Y W v Q u n) (hk:0<k)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) :
  u a=v a∧a∈Q.pebbles u X∧Q.z2 u X=2∧
   (z4 u Q.live.toList).idxOf a=0:=by
 induction ht with
 | refl => exact ⟨rfl,ha,hpX,har⟩
 | @cons W v N z Q u n hpY hs ht ih =>
  obtain ⟨Z,r,q,_,_,_,_,hr,hq,_,_,hz,_,_,hN⟩:=hs
  subst z N
  obtain ⟨hu,_,haN,hpN,hrN,_⟩:=W.z1375 v X Y Z a q r hk ha har hpX hpY hq hr
  obtain ⟨huQ,haQ,hpQ,hrQ⟩:=ih haN hpN hrN
  exact ⟨huQ.trans hu,haQ,hpQ,hrQ⟩
omit [DecidableEq C] in
theorem z1503 [DecidableEq ι] (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t]) (hk:1<A.card)
  (i:ι) (hi:i∈A) (hα:α i=1) (hW:W.z28 v)
  (hv:W.z7 v w i U) :
  ∀e∈W.live,A.card≤(z4 v W.live.toList).idxOf e→ v e<(7/18:ℝ):=by
 have hs:=W.z403 v w α i A U hi hα hv
  (step.selection.z343 hranks hk)
 intro e he hr
 have h0:=W.z205 v hW.value_nonneg (show 0≤A.card by omega)
 have hkval:=W.z205 v hW.value_nonneg hr
 rw [W.z60 v e he] at hkval
 linarith
def z1155 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (X:C) (a:Id) (R:z1 Id C) (u:Id→ ℝ):Prop:=
 W.z80 v=none∧W.z361 v k=none∧
 ∃Y n Q,W.z746 v k=some Y∧n≤2∧
  z431 k Y W v Q u n∧W.z287 Q v u Y∧
  Q.z475 u k X Y a R∧
  R.deficits Y=z34 (W.deficits Y) (R.z3 u Y)
theorem z15.z1384 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (X:C) (a:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=2)
  (har:(z4 v W.live.toList).idxOf a=0) (hhigh:(1/3:ℝ)<v a)
  (hfour:W.z80 v=none)
  (hlate:W.z361 v A.card=none) :
  step.chosen=i∨∃(R:z1 Id C) (u:Id→ ℝ) (nextMode:z40),
   (nextMode=mode∨nextMode=z326 mode)∧
   R.z6 u∧R.z7 u w i nextU∧R.z15 u nextA.card nextMode∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (∀e,u e≤v e)∧(R.z5 u).card+3=(W.z5 v).card∧
   W.z1155 v A.card X a R u:=by
 classical
 by_cases hchosen:step.chosen=i
 ·exact Or.inl hchosen
 have hk:1<A.card:=by have hh:=step.z67 hi hchosen; omega
 have hrep:W.z25 v:=by rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.representation
 have hP:2*A.card<(W.z5 v).card:=by rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.pebbles_gt
 have hupper:∀c∈W.z0,W.z2 v c≤3:=by
  have hh:∀c∈W.z0,¬4≤W.z2 v c:=by
   simpa only [z80,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq] using! hfour
  intro c hc
  have hn:=hh c hc
  omega
 obtain ⟨Y,hfirst,hY,hpY,hmax,_⟩:=W.z1324 v hW.1 hrep hc hP hupper
 have htail:=W.z1503 v step ell t hranks hk i hi hα hW.1 hv
 obtain ⟨n,u,Q,htrace,hsteps,hQ,hMode,hef,hYQ,hpYQ,hLateQ⟩:=
  z15.z961 W v hm h hW (by omega) hc hupper htail Y hY hpY hmax
 have hvQ:=hef.z402 hW.1 w i U hv
 have hcQ:Q.z0.card=A.card:=by rw [hef.z0]; exact hc
 obtain ⟨hua,haQ,hpXQ,harQ⟩:=htrace.anchor (by omega) ha hpX har
 have hXQ:X∈Q.z0:=hef.z0 ▸ hX
 obtain hchosen' | ⟨R,nextMode,hroute,hR,hvR,hmodeR,hcR,hreg,hLive,hp,hRun,hList⟩:=
  z15.z960 Q u step ell t hranks i hi hα ho hn hm hQ hMode hcQ hvQ
   X Y a hXQ hYQ haQ hpXQ harQ (by rwa [hua]) hpYQ hLateQ
 ·exact Or.inl hchosen'
 ·have hReg:R.registry=W.registry:=hreg.trans hef.registry
  have hLives:R.live⊆W.live:=by rwa [hef.live] at hLive
  have hPebbles:(R.z5 u).card+3=(W.z5 v).card:=by rwa [hef.z5] at hp
  have hList':R.deficits Y=z34 (W.deficits Y) (R.z3 u Y):=by
   rwa [hef.lists Y hY] at hList
  exact Or.inr ⟨R,u,nextMode,hroute,hR,hvR,hmodeR,hcR,hReg,hLives,hef.decrease,hPebbles,
   hfour,hlate,Y,n,Q,hfirst,by omega,htrace,hef,hRun,hList'⟩
theorem z15.z957 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 v) (h:W.z15 v A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hhigh:(1/3:ℝ)<z10 W.live.toList v 0) :
  step.chosen=i∨∃ (Q:z1 Id C) (u:Id→ ℝ) (nextMode:z40),
   (nextMode=mode∨nextMode=z326 mode)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card nextMode∧
   Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
   (∀ e,u e≤v e)∧(Q.z5 u).card+3=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hRep:W.z25 v:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.representation
 have hP:2*A.card<(W.z5 v).card:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl <;> exact h.pebbles_gt
 have hMin:∀ Z∈W.z0,2≤W.z2 v Z:=by
  rcases hm with rfl|⟨γ,rfl⟩|rfl
  ·exact h.numerical.min_two
  ·exact h.numerical.min_two
  ·exact h.min_two
 have hSolid:W.z56 v:=fun e he hp => (hRep e he).mpr hp
 obtain ⟨a,X,hX,ha,har⟩:=W.z378 v hW.1 hSolid (by omega)
 have haS:=(Finset.mem_filter.mp ha).1
 have haL:=((W.z8 X a).mp haS).1
 have haLoc:=((W.z8 X a).mp haS).2
 have hValue:z10 W.live.toList v 0=v a:=by
  simpa only [har] using! W.z60 v a haL
 have haHigh:(1/3:ℝ)<v a:=hValue ▸ hhigh
 have hLookup:(z4 v W.live.toList)[0]?=some a:=by
  have hh:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [haL])
  simpa only [har] using! hh
 by_cases hp3:3≤W.z2 v X
 ·rcases h.z1381 W v step ell t hranks i hi hα ho hn hm hW hc hv X a hX ha hp3 har haHigh with hh|⟨Q,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,hPeb⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,v,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,fun _ => le_rfl,hPeb⟩
 have hpX:W.z2 v X=2:=by have hh:=hMin X hX; omega
 cases hFour:W.z80 v with
 | some Y =>
  have hTest:W.z313 v=true:=by
   simp only [z313,hLookup,haLoc,hFour,Option.isSome_some,Bool.and_true,decide_eq_true_eq]
   exact ⟨haHigh,hpX⟩
  rcases h.z1380 W v step ell t hranks i hi hα ho hn hm hW hc hv hTest with hh|⟨Q,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,hPeb,_⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,v,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,fun _ => le_rfl,hPeb⟩
 | none =>
  cases hLate:W.z361 v A.card with
  | some Y =>
   have hTest:W.z334 v A.card=true:=by
    simp only [z334,hLookup,haLoc,hFour,hLate,Option.isSome_some,Bool.and_true,decide_eq_true_eq]
    exact ⟨haHigh,hpX,True.intro⟩
   obtain ⟨a',X',Y',_,ha',hX',hpX',har',hHigh',_,_,hY',_,hpY',hLate',_⟩:=
    W.z645 v hW.1 hRep hP hTest
   rcases h.z960 W v step ell t hranks i hi hα ho hn hm hW hc hv X' Y' a' hX' hY' ha' hpX' har' hHigh' hpY' hLate' with hh|⟨Q,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,hPeb,_,_⟩
   ·exact Or.inl hh
   ·exact Or.inr ⟨Q,v,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,fun _ => le_rfl,hPeb⟩
  | none =>
   rcases h.z1384 W v step ell t hranks i hi hα ho hn hm hW hc hv X a hX ha hpX har haHigh hFour hLate with hh|⟨Q,u,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,hDec,hPeb,_⟩
   ·exact Or.inl hh
   ·exact Or.inr ⟨Q,u,next,hNext,hQ,hQv,hMode,hCard,hReg,hLive,hDec,hPeb⟩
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
 [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z15.caseDiv
  (W:z1 Id C) (value:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  {mode:z40}
  (hm:mode=.deficitOrigin∨(∃γ,mode=.cleanOrigin γ)∨mode=.z59)
  (hW:W.z6 value) (h:W.z15 value A.card mode)
  (hc:W.z0.card=A.card) (hv:W.z7 value w i U)
  (bound:¬z10 W.live.toList value 0≤1/3) :
  (z37.z66 W).z102 value w i U A.card∨
   ∃ (Q:z1 Id C) (x:Id→ ℝ) (nextMode:z40),
    (nextMode=mode∨nextMode=z326 mode)∧
    Q.z6 x∧Q.z7 x w i nextU∧Q.z15 x nextA.card nextMode∧
    Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
    (∀ e,x e≤value e)∧(Q.z5 x).card+3=(W.z5 value).card:=by
 classical
 have hhigh:=lt_of_not_ge bound
 ·exact Or.inr ((h.z957 W value step ell t hranks i hi hα ho hn hm hW hc hv hhigh).resolve_left hne)

end z1
end MM
end

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1.H2 := by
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
 simp only [mark2,mark3,mark6,mark22] at h
 have goal {q:z40} (hq:q=.deficitOrigin∨(∃γ,q=.cleanOrigin γ)∨q=.z59)
   (hm':W.z15 v A.card q) :
   z286.{0} C w i (A.erase a) V∨z147.{0} w i A U:=by
  rcases hm'.caseDiv W v step s t hr i hi ha rfl ord (fun g _ => hn i g) hq hW hc hv h.2 with
   hd | ⟨Q,u,nm,_,hQ,hQV,hQT,hQC,_⟩
  ·exact Or.inr (z147.of_view _ v w i A U hd)
  ·exact Or.inl ⟨Id,o,Q,u,nm,hQ,hQV,hQC,hQT⟩
 rcases h.1 with hd|⟨g,hd⟩|hd
 ·exact goal (.inl rfl) hd
 ·exact goal (q:=.cleanOrigin g) (.inr (.inl ⟨g,rfl⟩)) hd
 ·exact goal (.inr (.inr rfl)) hd

