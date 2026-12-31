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
noncomputable def z166 (value:G→ ℝ):G ⊕ ℕ→ ℝ:=
 Sum.elim value (fun _ => 0)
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
theorem z1159 (value gain:ℝ) (hg:0≤ gain) :
  z26 value - z26 (value+gain)=
   min gain (z26 value):=by
 simp only [z26,max_def,min_def]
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
theorem z1524 (entry amount:ℝ) (entries:List ℝ)
  (he:entry≤ amount) :
  (z158 amount (entry ::entries)).length < (entry ::entries).length:=by
 rw [z158,if_neg (not_lt.mpr he)]
 exact lt_of_le_of_lt (z1032 entries (amount - entry))
  (Nat.lt_succ_self _)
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
theorem z853 (entries:List ℝ) (oldValue gain smallest:ℝ)
  (hr:z141 entries oldValue) (hmem:smallest∈entries)
  (hmin:∀ x∈entries,smallest≤ x) (hg:smallest≤ gain) :
  (z34 entries (oldValue+gain)).length < entries.length:=by
 have hs:0 < smallest:=hr.1 smallest hmem
 have hg0:0≤ gain:=(hs.le).trans hg
 have hsort:=z803 hr.1
 have hperm:=List.perm_insertionSort (·≤·) entries
 have hsorted:=List.pairwise_insertionSort (·≤·) entries
 generalize heq:entries.insertionSort (·≤·)= sorted at hsort hperm hsorted
 cases sorted with
 | nil =>
  have:smallest∈([]:List ℝ):=hperm.mem_iff.mpr hmem
  simp at this
 | cons first rest =>
  have hfirst:first= smallest:=by
   have hfmem:first∈entries:=hperm.mem_iff.mp (by simp)
   have hsordered:smallest∈first ::rest:=hperm.mem_iff.mpr hmem
   have hfirstmin:first≤ smallest:=by
    rcases List.mem_cons.mp hsordered with he | he
    ·exact le_of_eq he.symm
    ·exact (List.pairwise_cons.mp hsorted).1 smallest he
   exact le_antisymm hfirstmin (hmin first hfmem)
  have hsmall_sum:smallest≤ entries.sum:=by
   rw [← hperm.sum_eq,List.sum_cons,hfirst]
   exact le_add_of_nonneg_right (z1038
    (z574 hsort))
  have hrequest:smallest≤ entries.sum - z26 (oldValue+gain):=by
   rw [hr.2,z1159 _ _ hg0]
   exact le_min hg (by simpa only [← hr.2] using! hsmall_sum)
  have hdecrease:z26 (oldValue+gain) < entries.sum:=by linarith
  rw [z34,if_neg (not_lt.mpr hdecrease.le),if_pos hdecrease,heq]
  have hlt:=z1524 first
   (entries.sum - z26 (oldValue+gain)) rest (by simpa [hfirst] using! hrequest)
  simpa only [hperm.length_eq] using! hlt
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
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [DecidableEq Id]
noncomputable def z275 (ids:List Id) (v:Id→ ℝ) (amount:ℝ) :
  List Id × (Id→ ℝ):=
 match ids with
 | [] => ([],v)
 | e ::es =>
  if amount=0 then (e ::es,v)
  else if amount < v e then (e ::es,Function.update v e (v e - amount))
  else z275 es v (amount - v e)
theorem z893 (ids:List Id) (v:Id→ ℝ) (amount:ℝ) :
  (z275 ids v amount).1.Sublist ids:=by
 induction ids generalizing amount with
 | nil => exact List.Sublist.refl _
 | cons e es ih =>
  simp only [z275]
  split_ifs
  ·exact List.Sublist.refl _
  ·exact List.Sublist.refl _
  ·exact (ih _).trans (List.sublist_cons_self _ _)
theorem z1216 (ids:List Id) (v:Id→ ℝ) (amount:ℝ)
  (hids:ids.Nodup):(z275 ids v amount).1.Nodup:=
 hids.sublist (z893 ids v amount)
theorem z1215 (ids:List Id) (v:Id→ ℝ) (amount:ℝ)
  (hids:ids.Nodup) (hn:∀ e∈ids,0≤ v e)
  (ha:0≤ amount) (hfund:amount≤(ids.map v).sum) :
  let result:=z275 ids v amount
  (∀ e∈result.1,0≤ result.2 e)∧
  (result.1.map result.2).sum=(ids.map v).sum - amount∧
  (∀ e,result.2 e≤ v e)∧
  (∀ e,e∉ids→ result.2 e= v e)∧
  (∃ changed:Option Id,∀ e∈result.1,
   some e≠changed→ result.2 e= v e)∧
  (∀ e∈result.1,result.2 e≠v e→ 0 < result.2 e):=by
 induction ids generalizing amount with
 | nil =>
  have hz:amount=0:=by simpa using! le_antisymm hfund ha
  subst amount
  exact ⟨by simp [z275],by simp [z275],fun _ => le_rfl,
   fun _ _ => rfl,⟨none,by simp [z275]⟩,by simp [z275]⟩
 | cons e es ih =>
  obtain ⟨heNot,hes⟩:=List.nodup_cons.mp hids
  have htail:∀ x∈es,0≤ v x:=fun x hx => hn x (List.mem_cons_of_mem e hx)
  by_cases hz:amount=0
  ·subst amount
   simp only [z275,sub_zero]
   exact ⟨hn,rfl,fun _ => le_rfl,fun _ _ => rfl,
    ⟨none,fun _ _ _ => rfl⟩,fun _ _ h => False.elim (h rfl)⟩
  ·by_cases hp:amount < v e
   ·simp only [z275,if_neg hz,if_pos hp]
    have hrest:es.map (Function.update v e (v e - amount))= es.map v:=by
     apply List.map_congr_left
     intro x hx
     exact Function.update_of_ne (by intro heq; exact heNot (heq ▸ hx)) _ _
    refine ⟨?_,?_,?_,?_,⟨some e,?_⟩,?_⟩
    ·intro x hx
     by_cases hxe:x= e
     ·subst x; simp only [Function.update_self]; exact (sub_pos.mpr hp).le
     ·rw [Function.update_of_ne hxe]; exact hn x hx
    ·simp only [List.map_cons,List.sum_cons,Function.update_self,hrest]
     ring
    ·intro x
     by_cases hxe:x= e
     ·subst x; simp only [Function.update_self]; linarith
     ·rw [Function.update_of_ne hxe]
    ·intro x hx
     exact Function.update_of_ne (by intro hxe; exact hx (by simp [hxe])) _ _
    ·intro x _ hxe
     exact Function.update_of_ne (by intro h; exact hxe (congrArg some h)) _ _
    ·intro x _ hx
     by_cases hxe:x= e
     ·subst x; simpa only [Function.update_self] using! sub_pos.mpr hp
     ·exact False.elim (hx (Function.update_of_ne hxe _ _))
   ·simp only [z275,if_neg hz,if_neg hp]
    have hfund':amount - v e≤(es.map v).sum:=by
     simp only [List.map_cons,List.sum_cons] at hfund
     linarith
    obtain ⟨hn',hsum,hle,hout,hpartial,hpos⟩:=
     ih (amount - v e) hes htail (by linarith) hfund'
    refine ⟨hn',?_,hle,?_,hpartial,hpos⟩
    ·rw [hsum]
     simp only [List.map_cons,List.sum_cons]
     ring
    ·intro x hx
     exact hout x (fun h => hx (List.mem_cons_of_mem e h))
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z122 (W:z1 Id C) (v:Id→ ℝ) (X:C):=
 z275 W.registry.toList v (W.fluid X)
noncomputable def z162 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  z1 Id C:=
 { W with
  z0:=W.z0.erase X
  live:=(W.live \ (W.registry ∪ W.solids X)) ∪ (W.z122 v X).1.toFinset
  fluid:=fun c => if c= X then 0 else W.fluid c }
omit [DecidableEq C] in
theorem z734 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z122 v X).1.toFinset⊆W.registry:=by
 intro e he
 have hh:=(z893 W.registry.toList v (W.fluid X)).subset
  (List.mem_toFinset.mp he)
 simpa using! hh
theorem z452 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).live⊆W.live:=by
 intro e he
 rcases Finset.mem_union.mp he with he | he
 ·exact (Finset.mem_sdiff.mp he).1
 ·exact ((W.z54 e).mp (W.z734 v X he)).1
@[simp] theorem z421 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).registry=(W.z122 v X).1.toFinset:=by
 ext e
 constructor
 ·intro he
  obtain ⟨hl,hn⟩:=(z54 _ e).mp he
  rcases Finset.mem_union.mp hl with hl | hl
  ·exact False.elim ((Finset.mem_sdiff.mp hl).2
    (Finset.mem_union_left _ ((W.z54 e).mpr ⟨(Finset.mem_sdiff.mp hl).1,hn⟩)))
  ·exact hl
 ·intro he
  apply (z54 _ e).mpr
  exact ⟨Finset.mem_union_right _ he,
   ((W.z54 e).mp (W.z734 v X he)).2⟩
theorem z1083 (W:z1 Id C) (v:Id→ ℝ) (X c:C)
  (hc:c≠X):(W.z162 v X).solids c= W.solids c:=by
 ext e
 constructor
 ·intro he
  obtain ⟨hl,ho⟩:=(z8 _ c e).mp he
  exact (W.z8 c e).mpr ⟨W.z452 v X hl,ho⟩
 ·intro he
  obtain ⟨hl,ho⟩:=(W.z8 c e).mp he
  apply (z8 _ c e).mpr
  refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl,?_⟩),ho⟩
  intro hbad
  rcases Finset.mem_union.mp hbad with hr | hx
  ·have hn:=((W.z54 e).mp hr).2
   rw [hn] at ho
   contradiction
  ·exact hc (Option.some.inj (ho.symm.trans ((W.z8 X e).mp hx).2))
theorem z451 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).live=
   W.live \ (W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset)):=by
 have hs:=W.z734 v X
 have hd:=W.z397 X
 ext e
 have hh:e∈(W.z122 v X).1.toFinset→ e∈W.live:=
  fun he => ((W.z54 e).mp (hs he)).1
 have hx:e∈(W.z122 v X).1.toFinset→ e∉W.solids X:=
  fun he hx => Finset.disjoint_left.mp hd hx (hs he)
 simp only [z162,Finset.mem_union,Finset.mem_sdiff]
 tauto
omit [DecidableEq C] in
theorem z927 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (hW:W.z28 v) (hX:X∈W.z0) :
  W.fluid X≤(W.registry.toList.map v).sum:=by
 rw [← List.sum_toFinset v W.registry.nodup_toList,Finset.toList_toFinset,← hW.fluid_sum_eq]
 exact Finset.single_le_sum hW.z43 hX
theorem z549 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (hW:W.z6 v) (hX:X∈W.z0) :
  let out:=W.z162 v X
  let v':=(W.z122 v X).2
  out.z6 v'∧
  (∀ c∈out.z0,out.solids c= W.solids c∧
   out.fluid c= W.fluid c∧out.z3 v' c= W.z3 v c∧
   out.deficits c= W.deficits c)∧
  (∀ e,e∉W.registry→ v' e= v e)∧(∀ e,v' e≤ v e)∧
  (∃ changed:Option Id,∀ e∈out.registry,some e≠changed→ v' e= v e)∧
  (∀ e∈out.registry,v' e≠v e→ 0 < v' e):=by
 classical
 obtain ⟨hn,hsum,hle,hout,hone,hpos⟩:=z1215 W.registry.toList v
  (W.fluid X) W.registry.nodup_toList
  (fun e he => hW.1.value_nonneg e ((W.z54 e).mp (by simpa using! he)).1)
  (hW.1.z43 X hX) (W.z927 v X hW.1 hX)
 have hfixed:∀ e,e∉W.registry→ (W.z122 v X).2 e= v e:=by
  intro e he
  exact hout e (by simpa using! he)
 have hsolidfixed:∀ c,∀ e∈W.solids c,(W.z122 v X).2 e= v e:=by
  intro c e he
  exact hfixed e (fun hr => Finset.disjoint_left.mp (W.z397 c) he hr)
 have hcv:∀ c,c≠X→ (W.z162 v X).z3 (W.z122 v X).2 c=
   W.z3 v c:=by
  intro c hc
  unfold z3
  rw [W.z1083 v X c hc]
  have hf:(W.z162 v X).fluid c= W.fluid c:=by simp [z162,hc]
  rw [hf]
  congr 1
  exact Finset.sum_congr rfl (hsolidfixed c)
 refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,hfixed,hle,?_,?_⟩
 ·intro e he
  by_cases hr:e∈W.registry
  ·have heR:e∈(W.z122 v X).1:=by
    have hres:e∈(W.z162 v X).registry:=
     (z54 _ e).mpr ⟨he,((W.z54 e).mp hr).2⟩
    simpa only [z421,List.mem_toFinset] using! hres
   exact hn e heR
  ·rw [hfixed e hr]
   exact hW.1.value_nonneg e (W.z452 v X he)
 ·intro e he c ho
  have hl:=W.z452 v X he
  have hc:c≠X:=by
   intro heq
   subst c
   rw [W.z451 v X] at he
   exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ ((W.z8 X e).mpr ⟨hl,ho⟩))
  exact Finset.mem_erase.mpr ⟨hc,hW.1.location_mem e hl c ho⟩
 ·intro c hc
  have hh:=Finset.mem_erase.mp hc
  simpa [z162,hh.1] using! hW.1.z43 c hh.2
 ·rw [W.z421 v X]
  have hnids:=z1216 W.registry.toList v (W.fluid X) W.registry.nodup_toList
  rw [← List.sum_toFinset _ hnids] at hsum
  rw [← List.sum_toFinset v W.registry.nodup_toList,Finset.toList_toFinset] at hsum
  change (∑ c∈W.z0.erase X,(if c= X then 0 else W.fluid c))=_
  have hf:(∑ c∈W.z0.erase X,(if c= X then 0 else W.fluid c))=
    ∑ c∈W.z0.erase X,W.fluid c:=by
   apply Finset.sum_congr rfl
   intro c hc
   rw [if_neg (Finset.mem_erase.mp hc).1]
  rw [hf]
  have htotal:=Finset.sum_erase_add W.z0 W.fluid hX
  rw [hW.1.fluid_sum_eq] at htotal
  change (∑ e∈(W.z122 v X).1.toFinset,(W.z122 v X).2 e)=
   (∑ e∈W.registry,v e) - W.fluid X at hsum
  linarith
 ·intro c hc
  rw [hcv c (Finset.mem_erase.mp hc).1]
  exact hW.2 c (Finset.mem_erase.mp hc).2
 ·intro c hc
  have hn:=(Finset.mem_erase.mp hc).1
  exact ⟨W.z1083 v X c hn,by simp [z162,hn],hcv c hn,rfl⟩
 ·obtain ⟨changed,hh⟩:=hone
  exact ⟨changed,fun e he => hh e (by simpa only [z421,List.mem_toFinset] using! he)⟩
 ·intro e he
  exact hpos e (by simpa only [z421,List.mem_toFinset] using! he)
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
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z926 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hX:X∈W.z0)
  (hv:W.z7 v w i U)
  (cert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈W.solids X))) :
  (W.z162 v X).z7 (W.z122 v X).2 w i nextU:=by
 let T:=W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset)
 let cert':z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈T)):=
  { 
   matchIdentity:=cert.matchIdentity
   maps:=by
    intro g hg hd
    obtain ⟨he,hr⟩:=cert.maps g hg hd
    exact ⟨he,by simpa only [decide_eq_true_eq] using!
     (Finset.mem_union_left _ (of_decide_eq_true hr):cert.matchIdentity g∈T)⟩
   injective:=cert.injective
   rank_le:=cert.rank_le }
 have hphysical:=W.z549 v X hW hX
 intro r
 have hdec:=z270 (W.z162 v X).live.toList v
  (W.z122 v X).2
  (fun e he => hW.1.value_nonneg e (W.z452 v X (by simpa using! he)))
  (fun e _ => hphysical.2.2.2.1 e) r
 apply hdec.trans
 rw [W.z451 v X]
 exact step.z997 i W.live T v ho hn hv cert' r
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
theorem z45.z631 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) {c:C} (hc:c∈W.z0) :
  z26 (W.z3 v c)≤(1/9:ℝ):=by
 by_cases hd:W.z3 v c < 1
 ·have hh:=W.z345 v c (4/9) (h.protection c hc hd)
  rw [z26,max_eq_right (by linarith:0≤1-W.z3 v c)]
  linarith
 ·rw [(z71 _).mpr (le_of_not_gt hd)]
  norm_num
theorem z45.z1274 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v) {c:C}
  (hc:c∈W.z0) (hd:W.z3 v c < 1) :
  (W.deficits c).length≤2∧(W.z2 v c=3→ (W.deficits c).length=1):=by
 have hm:=h.numerical.min_two c hc
 have hn:=h.numerical.capacity c hc hd
 have hp:=List.length_pos_iff.mpr (W.z296 v hW hc hd)
 omega
end z1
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
theorem z932 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b:Id) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.ice v Y= W.ice v Y ∪ W.ice v X∧
   (V.ice v Y).card=(W.ice v Y).card+(W.ice v X).card:=by
 classical
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 obtain ⟨_,_,_,hSX,hSY⟩:=W.z400 hXY has.1 hbs.1
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have hs:=W.z277 v X Y {a,b} hY hXY
 rw [hSX,hSY] at hs
 change V.solids Y=_ at hs
 have hi:V.ice v Y= W.ice v Y ∪ W.ice v X:=by
  ext e
  simp only [ice,Finset.mem_filter,hs,Finset.mem_union,Finset.mem_erase]
  constructor
  ·rintro ⟨(⟨_,he⟩ | ⟨_,he⟩),hi⟩
   ·exact Or.inl ⟨he,hi⟩
   ·exact Or.inr ⟨he,hi⟩
  ·rintro (⟨he,hi⟩ | ⟨he,hi⟩)
   ·refine ⟨Or.inl ⟨?_,he⟩,hi⟩
    intro hh; subst e; exact not_lt_of_ge hbs.2 hi.2
   ·refine ⟨Or.inr ⟨?_,he⟩,hi⟩
    intro hh; subst e; exact not_lt_of_ge has.2 hi.2
 refine ⟨hi,?_⟩
 rw [hi,Finset.card_union_of_disjoint]
 exact (W.z35 hXY.symm).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
structure z432 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 z33:W.z56 v
 ice_solid:W.IceSolid v
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
theorem z432.z366 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z432 v k)
  (hu:∀ c∈W.z0,(W.ice v c).card≤1):W.z123 v k:=
 ⟨h.pebbles_ge,h.min_two,h.z33,h.ice_solid,hu,
  h.deficient_three,h.protection,h.entries_le,h.value_gt⟩
theorem z432.z68 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z432 v k)
  (c:C) (hc:c∈W.z0) (e:Id) (he:e∈W.solids c)
  (hice:IsIce v e) (hp:4≤ W.z2 v c)
  (hcap:∀ d∈W.z0,((W.ice v d).erase e).card≤1) :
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
  exact hcap d hd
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
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {ι:Type*} {m:ℕ}
theorem z32.z1311 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.z32 v k frozen) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hbk:(z4 v W.live.toList).idxOf b= k)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  (hk:0 < k) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 v w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r1))) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  (7/18:ℝ) > v b∧
  (1/18:ℝ) < V.z3 v Y-W.z3 v Y∧
  1 < V.z3 v Y∧
  V.z2 v Y+2= W.z2 v X+W.z2 v Y:=by
 have htail:=W.z465 v X a (z42 frozen) hW.1 ha ha0 h.largest_lt (by
  by_cases hc:1≤ W.z3 v X
  ·exact Or.inl hc
  ·exact Or.inr (h.protection X hX (lt_of_not_ge hc)))
 have hq:=W.z442 v w α i U hk hα ho hn hv hf (le_refl k)
 have hbL:=(W.z8 Y b).mp ((W.z16 v Y b).mp hb).1
 have heq:=W.z60 v b hbL.1
 rw [hbk] at heq
 rw [heq] at hq
 obtain ⟨hval,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
 have hτ:=(z107 frozen h.gamma_ge).1
 have hd:=h.z630 W v hW hY
 have hd':1-W.z3 v Y≤ z26 (W.z3 v Y):=le_max_right _ _
 exact ⟨hq,by linarith,by linarith,hcount⟩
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
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z32.z740 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.z32 v k frozen) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hbk:(z4 v W.live.toList).idxOf b= k)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  (hk:0 < k) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 v w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r1))) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z6 v∧V.z32 v (k-1) frozen∧
  V.live= W.live \ {a,b}∧V.registry= W.registry∧
  V.z0= W.z0.erase X∧
  (V.z5 v).card+2=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨_,hgain,hclean,hcount⟩:=h.z1311 W v hW X Y a b hX hY hXY ha hb
  ha0 hbk w α i U hk hα ho hn hv hf
 change 1 < V.z3 v Y at hclean
 change V.z2 v Y+2=_ at hcount
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Y b).mp hbs.1
 have hab:a≠b:=by
  intro he
  have hh:=W.z35 hXY
  exact Finset.disjoint_left.mp hh has.1 (he ▸ hbs.1)
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=by
  exact Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hVW:V.z6 v:=W.z189 v X Y {a,b} hW hX hY hXY hS
 have hrep:V.z25 v:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) h.representation
 have hother:∀ c∈V.z0,c≠Y→
   V.z3 v c= W.z3 v c∧V.deficits c= W.deficits c:=
  fun c hc hcy => W.z223 v X Y c {a,b} hS hc hcy hW.2
 have hs:∀ c∈V.z0,c≠Y→ V.solids c= W.solids c:=
  fun c hc hcy => W.z243 v X Y c {a,b} hS hc hcy
 have hpc:∀ c∈V.z0,c≠Y→ V.z2 v c= W.z2 v c:=by
  intro c hc hcy
  simp only [z2,pebbles,hs c hc hcy]
 have hdne:∀ c∈V.z0,V.z3 v c < 1→ c≠Y:=by
  intro c _ hd he; subst c; linarith
 have hN:V.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc
   by_cases hcy:c= Y
   ·subst c
    have hx:=h.numerical.min_two X hX
    have hy:=h.numerical.min_two Y hY
    omega
   ·rw [hpc c hc hcy]; exact h.numerical.min_two c (Finset.mem_of_mem_erase hc)
  ·intro c hc hd
   have hcy:=hdne c hc hd
   rw [hpc c hc hcy,(hother c hc hcy).2]
   exact h.numerical.capacity c (Finset.mem_of_mem_erase hc) ((hother c hc hcy).1 ▸ hd)
  ·intro c hc d hd
   by_cases hcy:c= Y
   ·subst c
    have hz:V.deficits Y=[]:=by
     apply (z180 (hVW.2 Y hc).1).mp
     rw [(hVW.2 Y hc).2]
     exact (z71 _).mpr hclean.le
    rw [hz] at hd
    exact (List.not_mem_nil hd).elim
   ·rw [(hother c hc hcy).2] at hd
    exact h.numerical.entry_lt c (Finset.mem_of_mem_erase hc) d hd
  ·intro c hc hp
   by_cases hcy:c= Y
   ·subst c; rw [(z71 _).mpr hclean.le]; norm_num
   ·rw [(hother c hc hcy).1]
    exact h.numerical.three_deficit c (Finset.mem_of_mem_erase hc) ((hpc c hc hcy).symm ▸ hp)
 have hProt:∀ c∈V.z0,V.z3 v c < 1→ V.z20 v c (z42 frozen):=by
  intro c hc hd
  have hcy:=hdne c hc hd
  have hp:=h.protection c (Finset.mem_of_mem_erase hc) ((hother c hc hcy).1 ▸ hd)
  have hfV:V.fluid c= W.fluid c:=by
   change W.fluid c+z21 (W.fluid X) Y c= W.fluid c
   simp [z21,hcy]
  simpa only [z20,hs c hc hcy,hfV] using! hp
 have hP:(V.z5 v).card+2=(W.z5 v).card:=by
  have hpS:({a,b}:Finset Id)⊆W.z5 v:=by
   exact Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
  have hpcard:=Finset.card_le_card hpS
  have hcardS:({a,b}:Finset Id).card=2:=Finset.card_pair hab
  have hfilt:({a,b}:Finset Id).filter (IsPebble v)={a,b}:=by
   apply Finset.filter_eq_self.mpr
   intro e he
   exact (W.z105 v e).mp (hpS he) |>.2
  have hh:=W.z406 v X {a,b} (fun _ => Y)
   (z21 (W.fluid X) Y) (fun e he => ((W.z105 v e).mp (hpS he)).1)
  change (V.z5 v).card=_ at hh
  rw [hfilt,hcardS] at hh
  rw [hcardS] at hpcard
  omega
 have htype:V.z32 v (k-1) frozen:=by
  refine ⟨h.gamma_ge,hrep,?_,hN,?_,hProt,?_,?_,?_,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·exact (W.z146 V v v Finset.sdiff_subset (fun _ _ => le_rfl)
    (fun _ _ _ => rfl)).trans_lt h.water_lt
  ·change z10 (W.live \ {a,b}).toList v 0 < _
   rw [z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·intro c hc hp
   by_cases hcy:c= Y
   ·subst c; rw [(z71 _).mpr hclean.le]; norm_num
   ·rw [(hother c hc hcy).1]
    exact h.two_deficit c (Finset.mem_of_mem_erase hc) ((hpc c hc hcy).symm ▸ hp)
  ·intro c hc hp
   by_cases hcy:c= Y
   ·subst c; rw [(z71 _).mpr hclean.le]
    have hh:=(z107 frozen h.gamma_ge).2.2.1; linarith
   ·rw [(hother c hc hcy).1]
    exact h.three_deficit c (Finset.mem_of_mem_erase hc) ((hpc c hc hcy).symm ▸ hp)
  ·apply h.frontier.z210 W V v v (by linarith [h.gamma_ge]) Finset.sdiff_subset
    (fun _ _ => le_rfl) (z197 _ _ _)
   exact ⟨a,haL.1,by simp [V],by rw [ha0]; exact hk⟩
 have hReg:V.registry= W.registry:=W.z119 v X {a,b} (fun _ => Y)
  (z21 (W.fluid X) Y) (W.z236 {a,b} X Y hS)
 exact ⟨hVW,htype,rfl,hReg,rfl,hP⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1204 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (hW:W.z28 v) (hX:X∈W.z0)
  (hrep:W.z25 v) (ha:a∈W.pebbles v X) :
  ((W.z2 v X-1:ℕ):ℝ)*(2/9)≤ W.z3 v X-v a:=by
 have hs:=(W.z16 v X a).mp ha
 have hc:((W.solids X).erase a).card= W.z2 v X-1:=by
  rw [Finset.card_erase_of_mem hs.1,← W.z65 v hrep]
  rfl
 have hsum:∑ e∈(W.solids X).erase a,(2/9:ℝ)≤∑ e∈(W.solids X).erase a,v e:=by
  apply Finset.sum_le_sum
  intro e he
  have hel:=(W.z8 X e).mp (Finset.mem_of_mem_erase he)
  exact (hrep e hel.1).mp ⟨X,hel.2⟩
 simp only [Finset.sum_const,nsmul_eq_mul,hc] at hsum
 have he:=Finset.sum_erase_add (W.solids X) v hs.1
 unfold z3
 linarith [hW.z43 X hX]
theorem z45.z931 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (ha0:(z4 v W.live.toList).idxOf a=0) (hvb:v b < (7/18:ℝ)) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  (4/9:ℝ)≤ W.z3 v X-v a∧
  (1/18:ℝ) < V.z3 v Y-W.z3 v Y∧
  (V.z3 v Y < 1→ W.z2 v Y=2∧
   (W.z2 v X=2∨W.z2 v X=3)):=by
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have ht:=W.z465 v X a (4/9) hW.1 ha ha0 (by convert h.largest_lt using 1; norm_num) (by
  by_cases hc:1≤ W.z3 v X
  ·exact Or.inl hc
  ·exact Or.inr (h.protection X hX (lt_of_not_ge hc)))
 obtain ⟨hv,hpc⟩:=W.z310 v X Y a b hY hXY ha hb
 change V.z3 v Y=_ at hv
 have hg:(1/18:ℝ) < V.z3 v Y-W.z3 v Y:=by linarith
 refine ⟨ht,hg,?_⟩
 intro hd
 have hdy:W.z3 v Y < 1:=by linarith
 have hpy:=(h.numerical.z242 W v hW hY hdy).1
 have hpY:W.z2 v Y=2:=by
  rcases hpy with hh | hh
  ·exact hh
  ·have hδ:=h.numerical.three_deficit Y hY hh
   have hl:1-W.z3 v Y≤ z26 (W.z3 v Y):=le_max_right _ _
   linarith
 have hpX:W.z2 v X≤3:=by
  by_contra hn
  have hp:3≤ W.z2 v X-1:=by omega
  have hp':(3:ℝ)≤((W.z2 v X-1:ℕ):ℝ):=by exact_mod_cast hp
  have ht':=W.z1204 v X a hW.1 hX h.representation ha
  have hδ:=h.z631 W v hY
  have hl:1-W.z3 v Y≤ z26 (W.z3 v Y):=le_max_right _ _
  linarith
 have hm:=h.numerical.min_two X hX
 exact ⟨hpY,by omega⟩
theorem z1205 (L : List ℝ) (old gain : ℝ)
    (hL : z141 L old) (hlen : L.length = 2)
    (hd : z26 old ≤ (1/9 : ℝ)) (hg : (1/18 : ℝ) < gain) :
    (z34 L (old+gain)).length ≤ 1 := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hlen
  have hs : a+b ≤ (1/9 : ℝ) := by simpa using! hL.2.le.trans hd
  have hh := z853 [a,b] old gain (min a b) hL
    (by by_cases hab : a ≤ b
        · rw [min_eq_left hab]; simp
        · rw [min_eq_right (le_of_not_ge hab)]; simp)
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _)
    (by have hh : min a b ≤ (1/18 : ℝ) := by
          by_cases hab : a ≤ b
          · rw [min_eq_left hab]; linarith
          · rw [min_eq_right (le_of_not_ge hab)]; linarith
        linarith)
  simpa using! Nat.le_of_lt_succ hh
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
theorem z45.z1313 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (ha0:(z4 v W.live.toList).idxOf a=0) (hvb:v b < (7/18:ℝ)) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z3 v Y < 1→ V.z20 v Y (4/9):=by
 classical
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 change V.z3 v Y < 1→ V.z20 v Y (4/9)
 intro hd
 obtain ⟨hTail,hGain,hCounts⟩:=h.z931 W v hW X Y a b hX hY hXY ha hb ha0 hvb
 obtain ⟨hpY,hpX⟩:=hCounts hd
 obtain ⟨hval,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
 change V.z2 v Y+2=_ at hcount
 change V.z3 v Y=_ at hval
 change (1/18:ℝ) < V.z3 v Y-W.z3 v Y at hGain
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 obtain ⟨_,_,_,hXerase,hYerase⟩:=W.z400 hXY has.1 hbs.1
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=
  Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hVW:V.z6 v:=W.z189 v X Y {a,b} hW hX hY hXY hS
 have hVY:Y∈V.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have hrep:V.z25 v:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) h.representation
 have hsol:V.solids Y=(W.solids Y).erase b ∪ (W.solids X).erase a:=by
  rw [W.z277 v X Y {a,b} hY hXY,hXerase,hYerase]
 have hfluid:V.fluid Y= W.fluid Y+W.fluid X:=by
  change W.fluid Y+z21 (W.fluid X) Y Y=_
  simp [z21]
 have hcardY:((W.solids Y).erase b).card=1:=by
  rw [Finset.card_erase_of_mem hbs.1,← W.z65 v h.representation]
  change W.z2 v Y-1=1
  omega
 obtain ⟨z,hz⟩:=Finset.card_eq_one.mp hcardY
 have hzY:z∈W.solids Y:=Finset.mem_of_mem_erase (by rw [hz]; simp)
 have hzV:z∈V.solids Y:=by rw [hsol,hz]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
 have hzp:IsPebble v z:=(h.representation z ((W.z8 Y z).mp hzY).1).mp
  ⟨Y,((W.z8 Y z).mp hzY).2⟩
 have hYsum:W.z3 v Y= W.fluid Y+v z+v b:=by
  have hh:=Finset.sum_erase_add (W.solids Y) v hbs.1
  rw [hz,Finset.sum_singleton] at hh
  unfold z3
  linarith
 have hYbase:=z58.z193 W v (kind:=.z87) (h.z87 W v) Y hY
 have htotal:2*(4/9:ℝ)≤ V.fluid Y+∑ e∈V.solids Y,v e:=by
  change 2*(4/9:ℝ)≤ V.z3 v Y
  linarith
 obtain ⟨first,hfirst⟩:=z126 (V.solids Y) v hzV hzp
 have hfirstz:v z≤ v first:=hfirst.value_le hzV hzp
 have hisolated:(4/9:ℝ)≤ v first+V.fluid Y:=by
  rw [hfluid]
  linarith [hW.1.z43 X hX]
 have hother:(4/9:ℝ)≤(∑ e∈V.solids Y,v e)-v first+V.fluid Y:=by
  rcases hpX with hpX | hpX
  ·have hcardX:((W.solids X).erase a).card=1:=by
    rw [Finset.card_erase_of_mem has.1,← W.z65 v h.representation]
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
  ·have hcardV:(V.solids Y).card=3:=by
    rw [← V.z65 v hrep]
    change V.z2 v Y=3
    omega
   have hc:((V.solids Y).erase first).card=2:=by
    rw [Finset.card_erase_of_mem hfirst.1,hcardV]
   have hsum:∑ e∈(V.solids Y).erase first,(2/9:ℝ)≤
     ∑ e∈(V.solids Y).erase first,v e:=by
    apply Finset.sum_le_sum
    intro e he
    have hel:=(V.z8 Y e).mp (Finset.mem_of_mem_erase he)
    exact (hrep e hel.1).mp ⟨Y,hel.2⟩
   simp only [Finset.sum_const,hc,nsmul_eq_mul] at hsum
   have hs:=Finset.sum_erase_add (V.solids Y) v hfirst.1
   linarith [hVW.1.z43 Y hVY]
 exact ⟨(z517 (V.solids Y) (V.fluid Y) v (4/9) first
  hfirst (hVW.1.z43 Y hVY) hisolated hother htotal).toWhole⟩
theorem z45.z740 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hk:0 < k) (hvb:v b < (7/18:ℝ)) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z6 v∧V.z45 v (k-1)∧
  V.live= W.live \ {a,b}∧V.registry= W.registry∧
  V.z0= W.z0.erase X∧
  (V.z5 v).card+2=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hTail,hGain,hCounts⟩:=h.z931 W v hW X Y a b hX hY hXY ha hb ha0 hvb
 obtain ⟨hvalue,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
 change V.z3 v Y=_ at hvalue
 change V.z2 v Y+2=_ at hcount
 change (1/18:ℝ) < V.z3 v Y-W.z3 v Y at hGain
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Y b).mp hbs.1
 have hab:a≠b:=by
  intro he
  have hh:=W.z35 hXY
  exact Finset.disjoint_left.mp hh has.1 (he ▸ hbs.1)
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=by
  exact Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hVW:V.z6 v:=W.z189 v X Y {a,b} hW hX hY hXY hS
 have hrep:V.z25 v:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) h.representation
 have hother:∀ c∈V.z0,c≠Y→
   V.z3 v c= W.z3 v c∧V.deficits c= W.deficits c:=
  fun c hc hcy => W.z223 v X Y c {a,b} hS hc hcy hW.2
 have hs:∀ c∈V.z0,c≠Y→ V.solids c= W.solids c:=
  fun c hc hcy => W.z243 v X Y c {a,b} hS hc hcy
 have hpc:∀ c∈V.z0,c≠Y→ V.z2 v c= W.z2 v c:=by
  intro c hc hcy
  simp only [z2,pebbles,hs c hc hcy]
 let gain:=W.z3 v X-v a-v b
 have hg:(1/18:ℝ) < gain:=by dsimp [gain]; linarith
 have hg0:0≤ gain:=by linarith
 have hvalue':V.z3 v Y= W.z3 v Y+gain:=by dsimp [gain]; linarith
 have hlist:V.deficits Y= z34 (W.deficits Y) (W.z3 v Y+gain):=by
  obtain ⟨_,_,hi,he,_⟩:=W.z400 hXY has.1 hbs.1
  rw [W.z550 v X Y {a,b} hY hXY,hi,he,Finset.sum_singleton]
  have hs:=Finset.sum_erase_add (W.solids X) v has.1
  congr 2
  unfold gain z3
  linarith
 have hlen:(V.deficits Y).length≤(W.deficits Y).length:=by
  rw [hlist]
  exact z227 _ _ _ (hW.2 Y hY) hg0
 have hN:V.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc
   by_cases hcy:c= Y
   ·subst c
    have hx:=h.numerical.min_two X hX
    have hy:=h.numerical.min_two Y hY
    omega
   ·rw [hpc c hc hcy]; exact h.numerical.min_two c (Finset.mem_of_mem_erase hc)
  ·intro c hc hd
   by_cases hcy:c= Y
   ·subst c
    obtain ⟨hpY,hpX⟩:=hCounts hd
    have hdy:W.z3 v Y < 1:=by linarith
    have hold:=(h.z1274 W v hW hY hdy).1
    rcases hpX with hpX | hpX
    ·omega
    ·have hlen':(V.deficits Y).length≤1:=by
      by_cases htwo:(W.deficits Y).length=2
      ·rw [hlist]
       exact z1205 _ _ _ (hW.2 Y hY) htwo
        (h.z631 W v hY) hg
      ·omega
     omega
   ·rw [hpc c hc hcy,(hother c hc hcy).2]
    exact h.numerical.capacity c (Finset.mem_of_mem_erase hc) ((hother c hc hcy).1 ▸ hd)
  ·intro c hc d hd
   by_cases hcy:c= Y
   ·subst c
    rw [hlist] at hd
    exact z192 _ _ _ _ (hW.2 Y hY) hg0 (h.numerical.entry_lt Y hY) d hd
   ·rw [(hother c hc hcy).2] at hd
    exact h.numerical.entry_lt c (Finset.mem_of_mem_erase hc) d hd
  ·intro c hc hp
   by_cases hcy:c= Y
   ·subst c
    by_cases hd:V.z3 v Y < 1
    ·have hbD:=h.z631 W v hY
     have hl:1-W.z3 v Y≤ z26 (W.z3 v Y):=le_max_right _ _
     rw [z26,max_eq_right (by linarith:0≤1-V.z3 v Y)]
     linarith
    ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
   ·rw [(hother c hc hcy).1]
    exact h.numerical.three_deficit c (Finset.mem_of_mem_erase hc) ((hpc c hc hcy).symm ▸ hp)
 have hProt:∀ c∈V.z0,V.z3 v c < 1→ V.z20 v c (4/9):=by
  intro c hc hd
  by_cases hcy:c= Y
  ·subst c
   exact h.z1313 W v hW X Y a b hX hY hXY ha hb ha0 hvb hd
  ·have hp:=h.protection c (Finset.mem_of_mem_erase hc) ((hother c hc hcy).1 ▸ hd)
   have hfV:V.fluid c= W.fluid c:=by
    change W.fluid c+z21 (W.fluid X) Y c= W.fluid c
    simp [z21,hcy]
   simpa only [z20,hs c hc hcy,hfV] using! hp
 have hP:(V.z5 v).card+2=(W.z5 v).card:=by
  have hpS:({a,b}:Finset Id)⊆W.z5 v:=by
   exact Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
  have hpcard:=Finset.card_le_card hpS
  have hcardS:({a,b}:Finset Id).card=2:=Finset.card_pair hab
  have hfilt:({a,b}:Finset Id).filter (IsPebble v)={a,b}:=by
   apply Finset.filter_eq_self.mpr
   intro e he
   exact (W.z105 v e).mp (hpS he) |>.2
  have hh:=W.z406 v X {a,b} (fun _ => Y)
   (z21 (W.fluid X) Y) (fun e he => ((W.z105 v e).mp (hpS he)).1)
  change (V.z5 v).card=_ at hh
  rw [hfilt,hcardS] at hh
  rw [hcardS] at hpcard
  omega
 have htype:V.z45 v (k-1):=by
  refine ⟨hrep,?_,hN,?_,hProt,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·exact (W.z146 V v v Finset.sdiff_subset (fun _ _ => le_rfl)
    (fun _ _ _ => rfl)).trans_lt h.water_lt
  ·change z10 (W.live \ {a,b}).toList v 0 < _
   rw [z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hReg:V.registry= W.registry:=W.z119 v X {a,b} (fun _ => Y)
  (z21 (W.fluid X) Y) (W.z236 {a,b} X Y hS)
 exact ⟨hVW,htype,rfl,hReg,rfl,hP⟩
theorem z45.z769 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (hk:0 < k) (X:C) (a b:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hab:a≠b)
  (route:Id→ C) (γ:C→ ℝ)
  (hr:∀ e∈W.solids X \ {a,b},route e∈W.z0.erase X)
  (hg:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  let V:=W.z11 v X {a,b} route γ
  V.z6 v∧V.z45 v (k-1)∧
  V.live= W.live \ {a,b}∧V.registry= W.registry∧
  V.z0= W.z0.erase X∧
  (V.z5 v).card+2=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b} route γ
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 X b).mp hbs.1
 have hS:({a,b}:Finset Id)⊆W.solids X:=
  Finset.insert_subset has.1 (Finset.singleton_subset_iff.mpr hbs.1)
 have hVW:V.z6 v:=W.z214 v X {a,b} route γ hW hX hS hr hg hsum
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z87) (h.z87 W v) c hc
 obtain ⟨hN,hrep,hWater,hGain,_,_,hProt,_⟩:=
  W.z424 W v X {a,b} route γ h.numerical h.representation hbase
   (z113.refl W v X) hW hS hg
 have hP:(V.z5 v).card+2=(W.z5 v).card:=by
  have hpS:({a,b}:Finset Id)⊆W.z5 v:=
   Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
  have hpcard:=Finset.card_le_card hpS
  have hcardS:({a,b}:Finset Id).card=2:=Finset.card_pair hab
  rw [W.z246 V v {a,b} rfl,Finset.card_sdiff_of_subset hpS,hcardS]
  rw [hcardS] at hpcard
  omega
 have htype:V.z45 v (k-1):=by
  refine ⟨hrep,?_,hN,hWater.trans_lt h.water_lt,?_,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·intro c hc hd
   exact hProt c hc hd (4/9)
    (h.protection c (Finset.mem_of_mem_erase hc) ((hGain c hc).trans_lt hd))
  ·change z10 (W.live \ {a,b}).toList v 0 < _
   rw [z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b} route γ
  (W.z190 {a,b} X hS),rfl,hP⟩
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
theorem z45.z798 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z45 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hj:A.card≤ j) (hranks:step.ranks= z23 j)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r1))) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z45 v nextA.card∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
 classical
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have hk2:2≤ A.card:=by
  have hm:=step.selection.z232.1
  have hh:=Finset.card_le_card (show ({step.chosen,i}:Finset ι)⊆A from
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi))
  simpa only [Finset.card_pair hne] using! hh
 have hP:A.card < (W.z5 v).card:=by have hh:=h.pebbles_gt; omega
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,ha0,hbk,hS,⟨cert⟩⟩:=
  W.z425 v step hW.1 (fun e he hp => (h.representation e he).mpr hp) hk hP hj hranks
 have hbL:=(W.z8 Y b).mp ((W.z16 v Y b).mp hb).1
 have hvb:=W.z442 v w α i U hk hα ho hn hv hf (le_refl A.card)
 have heq:=W.z60 v b hbL.1
 rw [hbk] at heq
 rw [heq] at hvb
 dsimp only
 rw [hS]
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have finish (route:Id→ C) (γ:C→ ℝ)
   (hwf:(W.z11 v X {a,b} route γ).z6 v)
   (ht:(W.z11 v X {a,b} route γ).z45 v (A.card-1))
   (hReg:(W.z11 v X {a,b} route γ).registry= W.registry)
   (hP:((W.z11 v X {a,b} route γ).z5 v).card+2=(W.z5 v).card) :
   let V:=W.z11 v X {a,b} route γ
   V.z6 v∧V.z45 v nextA.card∧V.z7 v w i nextU∧
   V.live= W.live \ {a,b}∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
  refine ⟨hwf,hnext ▸ ht,W.z117 v X {a,b} route γ step i ho hn hv cert,
   rfl,hReg,rfl,?_,hP⟩
  have hh:=W.z273 v X {a,b} route γ hX
  have hh':=step.z46
  omega
 refine ⟨X,hX,?_⟩
 by_cases hXY:X= Y
 ·subst Y
  obtain ⟨route,γ,hr,hg,hsum⟩:=W.z234 v X hW.1 hX (by omega)
  obtain ⟨hV,ht,_,hReg,_,hP⟩:=h.z769 W v hW hk X a b hX ha hb hab
   route γ (fun e _ => hr e) (fun c _ => hg c) hsum
  exact ⟨route,γ,finish route γ hV ht hReg hP⟩
 ·obtain ⟨hV,ht,_,hReg,_,hP⟩:=h.z740 W v hW X Y a b hX hY hXY ha hb
   ha0 hk hvb
  exact ⟨fun _ => Y,z21 (W.fluid X) Y,finish _ _ hV ht hReg hP⟩
theorem z45.z370 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z45 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z45 v nextA.card∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
 have hk2:1 < A.card:=by
  have hm:=step.selection.z232.1
  have hh:=Finset.card_le_card (show ({step.chosen,i}:Finset ι)⊆A from
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi))
  rw [Finset.card_pair hne] at hh
  omega
 obtain ⟨hj,hfail⟩:=step.selection.z369 hranks hk2
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfail .r1 (Or.inr (Or.inl rfl)))
 exact h.z798 W v step i hi hne hα ho hn hW hc hv hj hranks hf
theorem z15.z726 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .deficitOrigin)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card .deficitOrigin∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨X,hX,route,γ,hQ,ht,hValid,hLive,hReg,_,hCard,hP⟩:=
  h.z370 W v step i hi he hα ho hn hW hc hv hranks
 refine Or.inr ⟨_,hQ,hValid,ht,hCard,hReg,?_,hP⟩
 rw [hLive]; exact Finset.sdiff_subset
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z32.z769 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {frozen:ℝ} (h:W.z32 v k frozen) (hW:W.z6 v)
  (hk:0 < k) (X:C) (a b:Id) (hX:X∈W.z0)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X) (hab:a≠b)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (route:Id→ C) (γ:C→ ℝ)
  (hr:∀ e∈W.solids X \ {a,b},route e∈W.z0.erase X)
  (hg:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  let V:=W.z11 v X {a,b} route γ
  V.z6 v∧V.z32 v (k-1) frozen∧
  V.live= W.live \ {a,b}∧V.registry= W.registry∧
  V.z0= W.z0.erase X∧
  (V.z5 v).card+2=(W.z5 v).card:=by
 classical
 let V:=W.z11 v X {a,b} route γ
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 X b).mp hbs.1
 have hS:({a,b}:Finset Id)⊆W.solids X:=
  Finset.insert_subset has.1 (Finset.singleton_subset_iff.mpr hbs.1)
 have hVW:V.z6 v:=W.z214 v X {a,b} route γ hW hX hS hr hg hsum
 have hbase:∀ c∈W.z0,(8/9:ℝ)≤ W.z3 v c:=
  fun c hc => z58.z193 W v (kind:=.z82) (h.z82 W v hW) c hc
 obtain ⟨hN,hrep,hWater,hGain,_,hSame,hProt,hDef⟩:=
  W.z424 W v X {a,b} route γ h.numerical h.representation hbase
   (z113.refl W v X) hW hS hg
 have hP:(V.z5 v).card+2=(W.z5 v).card:=by
  have hpS:({a,b}:Finset Id)⊆W.z5 v:=
   Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
  have hpcard:=Finset.card_le_card hpS
  have hcardS:({a,b}:Finset Id).card=2:=Finset.card_pair hab
  rw [W.z246 V v {a,b} rfl,Finset.card_sdiff_of_subset hpS,hcardS]
  rw [hcardS] at hpcard
  omega
 have htype:V.z32 v (k-1) frozen:=by
  refine ⟨h.gamma_ge,hrep,?_,hN,hWater.trans_lt h.water_lt,?_,?_,?_,?_,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·intro c hc hd
   exact hProt c hc hd (z42 frozen)
    (h.protection c (Finset.mem_of_mem_erase hc) ((hGain c hc).trans_lt hd))
  ·change z10 (W.live \ {a,b}).toList v 0 < _
   rw [z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·intro c hc hp
   by_cases hd:V.z3 v c < 1
   ·have hpW:W.z2 v c=2:=(hSame c hc hd).2.symm.trans hp
    exact (hDef c hc).trans (h.two_deficit c (Finset.mem_of_mem_erase hc) hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
  ·intro c hc hp
   by_cases hd:V.z3 v c < 1
   ·have hpW:W.z2 v c=3:=(hSame c hc hd).2.symm.trans hp
    exact (hDef c hc).trans (h.three_deficit c (Finset.mem_of_mem_erase hc) hpW)
   ·rw [(z71 _).mpr (le_of_not_gt hd)]
    have hh:=(z107 frozen h.gamma_ge).2.2.1; linarith
  ·apply h.frontier.z210 W V v v (by linarith [h.gamma_ge]) Finset.sdiff_subset
    (fun _ _ => le_rfl) (z197 _ _ _)
   exact ⟨a,haL.1,by simp [V],by rw [ha0]; exact hk⟩
 exact ⟨hVW,htype,rfl,W.z119 v X {a,b} route γ
  (W.z190 {a,b} X hS),rfl,hP⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z32.z798 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z32 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hj:A.card≤ j) (hranks:step.ranks= z23 j)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r1))) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z32 v nextA.card frozen∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
 classical
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have hk2:2≤ A.card:=by
  have hm:=step.selection.z232.1
  have hh:=Finset.card_le_card (show ({step.chosen,i}:Finset ι)⊆A from
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi))
  simpa only [Finset.card_pair hne] using! hh
 have hP:A.card < (W.z5 v).card:=by have hh:=h.pebbles_gt; omega
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,ha0,hbk,hS,⟨cert⟩⟩:=
  W.z425 v step hW.1 (fun e he hp => (h.representation e he).mpr hp) hk hP hj hranks
 dsimp only
 rw [hS]
 have hnext:A.card-1= nextA.card:=by have hh:=step.z46; omega
 have finish (route:Id→ C) (γ:C→ ℝ)
   (hwf:(W.z11 v X {a,b} route γ).z6 v)
   (ht:(W.z11 v X {a,b} route γ).z32 v (A.card-1) frozen)
   (hReg:(W.z11 v X {a,b} route γ).registry= W.registry)
   (hP:((W.z11 v X {a,b} route γ).z5 v).card+2=(W.z5 v).card) :
   let V:=W.z11 v X {a,b} route γ
   V.z6 v∧V.z32 v nextA.card frozen∧V.z7 v w i nextU∧
   V.live= W.live \ {a,b}∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
  refine ⟨hwf,hnext ▸ ht,W.z117 v X {a,b} route γ step i ho hn hv cert,
   rfl,hReg,rfl,?_,hP⟩
  have hh:=W.z273 v X {a,b} route γ hX
  have hh':=step.z46
  omega
 refine ⟨X,hX,?_⟩
 by_cases hXY:X= Y
 ·subst Y
  obtain ⟨route,γ,hr,hg,hsum⟩:=W.z234 v X hW.1 hX (by omega)
  obtain ⟨hV,ht,_,hReg,_,hP⟩:=h.z769 W v hW hk X a b hX ha hb hab ha0
   route γ (fun e _ => hr e) (fun c _ => hg c) hsum
  exact ⟨route,γ,finish route γ hV ht hReg hP⟩
 ·obtain ⟨hV,ht,_,hReg,_,hP⟩:=h.z740 W v hW X Y a b hX hY hXY ha hb
   ha0 hbk w α i U hk hα ho hn hv hf
  exact ⟨fun _ => Y,z21 (W.fluid X) Y,finish _ _ hV ht hReg hP⟩
theorem z32.z370 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z32 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z32 v nextA.card frozen∧V.z7 v w i nextU∧
   V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
   V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
 have hk2:1 < A.card:=by
  have hm:=step.selection.z232.1
  have hh:=Finset.card_le_card (show ({step.chosen,i}:Finset ι)⊆A from
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi))
  rw [Finset.card_pair hne] at hh
  omega
 obtain ⟨hj,hfail⟩:=step.selection.z369 hranks hk2
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfail .r1 (Or.inr (Or.inl rfl)))
 exact h.z798 W v step i hi hne hα ho hn hW hc hv hj hranks hf
theorem z15.z713 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.cleanOrigin frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card (.cleanOrigin frozen)∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨X,hX,route,γ,hQ,ht,hValid,hLive,hReg,_,hCard,hP⟩:=
  h.z370 W v step i hi he hα ho hn hW hc hv hranks
 refine Or.inr ⟨_,hQ,hValid,ht,hCard,hReg,?_,hP⟩
 rw [hLive]; exact Finset.sdiff_subset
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
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z93.z528
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {A:Finset ι} {U:Finset (Fin m)}
  {a:ι} {ranks:List ℕ} (hs:z93 w α A U (.allocate a ranks))
  (history:z116 w α A U)
  (hp:z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  (∃ j,ranks= z23 j)∨ranks= z12 A.card .r1∨ranks= z12 A.card .r2:=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule a _ allowed _ _ ha he =>
  rcases allowed with rfl | rfl | rfl
  ·exact (history.no_r0 A.card ⟨a,ha,by simpa only [Finset.length_toList] using! he⟩).elim
  ·exact Or.inr (Or.inl (by simp only [Finset.length_toList]))
  ·exact Or.inr (Or.inr (by simp only [Finset.length_toList]))
 | pairOrdinary j _ _ _ _ _ _ => exact Or.inl ⟨j,rfl⟩
 | tripleReduction _ hnp _ _ _ => exact (hnp (by simpa only [Finset.length_toList] using! hp)).elim
 | tripleOrdinary _ _ hnp _ _ _ _ _ => exact (hnp (by simpa only [Finset.length_toList] using! hp)).elim
 | bagReduction _ hnp _ _ _ => exact (hnp (by simpa only [Finset.length_toList] using! hp)).elim
 | bagOrdinary _ _ hnp _ _ _ _ _ => exact (hnp (by simpa only [Finset.length_toList] using! hp)).elim
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z62.z797 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (hp:z41 A.toList (z17 U) (z36 w α) (z23 A.card))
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
 rcases step.selection.z528 history hp with ⟨j,hr⟩ | hr | hr
 ·obtain ⟨X,hX,route,γ,_,_,_,hQ,hQv,hRep,hClean,hMin,hL,hReg,_,hCard,hP,hWater,hMax,_⟩:=
   W.z834 v step i hi hne hα ho hn hW h.representation
    h.clean h.min_two h.pebbles_gt.le (by linarith [h.largest_lt]) hc hv hr
  let Q:=W.z11 v X
   (z22 (z4 v W.live.toList) (z23 A.card)).toFinset route γ
  have ht:Q.z62 v nextA.card:=by
   refine ⟨hRep,hClean,?_,hMin,(hMax 0).trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
   have hh:=h.pebbles_gt
   have hh':=step.z46
   change (Q.z5 v).card+2=_ at hP
   omega
  exact ⟨Q,hQ,hQv,Or.inl ht,hCard,hReg,Finset.sdiff_subset,Or.inl hP⟩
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
theorem z132.z797 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (hp:z41 A.toList (z17 U) (z36 w α) (z23 A.card))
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
 rcases step.selection.z528 history hp with ⟨j,hr⟩ | hr | hr
 ·obtain ⟨X,hX,route,γ,_,_,_,hQ,hQv,hRep,hClean,hMin,hL,hReg,_,hCard,hP,hWater,hMax,_⟩:=
   W.z834 v step i hi hne hα ho hn hW h.representation
    h.clean h.min_two h.pebbles_gt.le (by linarith [h.largest_lt]) hc hv hr
  let Q:=W.z11 v X
   (z22 (z4 v W.live.toList) (z23 A.card)).toFinset route γ
  have ht:Q.z132 v nextA.card:=by
   refine ⟨hRep,hClean,?_,hMin,(hMax 0).trans_lt h.largest_lt,hWater.trans_lt h.water_lt⟩
   have hh:=h.pebbles_gt
   have hh':=step.z46
   change (Q.z5 v).card+2=_ at hP
   omega
  exact ⟨Q,hQ,hQv,Or.inl ht,hCard,hReg,Finset.sdiff_subset,Or.inl hP⟩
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
theorem z15.z618 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (history:z116 w α A U)
  (hp:z41 A.toList (z17 U) (z36 w α) (z23 A.card))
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
   z62.z797 W v step i hi he hα ho hn history hp hW h hc hv
  rcases ht with ht | ht
  ·exact ⟨Q,.z59,Or.inl rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
  ·exact ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
 ·obtain ⟨Q,hQ,hQv,ht,hCard,hReg,hL,hP⟩:=
   z132.z797 W v step i hi he hα ho hn history hp hW h hc hv
  rcases ht with ht | ht
  ·exact ⟨Q,.pending,Or.inl rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
  ·exact ⟨Q,.equalityClean,Or.inr rfl,hQ,hQv,ht,hCard,hReg,hL,hP⟩
end z1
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
theorem StageTwoCriticalCore.z1294 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (hk:0 < k) (X:C) (hX:X∈W.z0) (hpX:W.z2 v X=2)
  (a:Id) (ha:a∈W.solids X)
  (ha0:(z4 v W.live.toList).idxOf a=0) :
  let Q:=W.z162 v X
  let v':=(W.z122 v X).2
  Q.z6 v'∧Q.StageTwoCriticalCore v' (k-1) γ∧
  (Q.z5 v').card+2=(W.z5 v).card∧
  (∀ c∈Q.z0,Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
   Q.z3 v' c= W.z3 v c∧Q.deficits c= W.deficits c)∧
  (∀ e,v' e≤ v e):=by
 classical
 let Q:=W.z162 v X
 let v':=(W.z122 v X).2
 obtain ⟨hQ,hSame,hFixed,hDec,_,_⟩:=W.z549 v X hW hX
 change Q.z6 v' at hQ
 have hSub:Q.live⊆W.live:=W.z452 v X
 have hFixedS:∀ c,∀ e∈W.solids c,v' e= v e:=by
  intro c e he
  exact hFixed e (fun hr => Finset.disjoint_left.mp (W.z397 c) he hr)
 have hRegLow:∀ e∈W.registry,v e < (4/27:ℝ):=by
  intro e he
  obtain ⟨heL,heN⟩:=(W.z54 e).mp he
  by_contra hn
  have hv:(4/27:ℝ)≤ v e:=le_of_not_gt hn
  have hs:∃ c,W.location e= some c:=by
   by_cases hp:IsPebble v e
   ·exact h.z33 e heL hp
   ·exact h.ice_solid e heL ⟨hv,lt_of_not_ge hp⟩
  obtain ⟨c,hc⟩:=hs
  rw [heN] at hc
  contradiction
 have hPeeb:Q.z56 v':=by
  intro e he hp
  have hpOld:IsPebble v e:=hp.trans (hDec e)
  exact h.z33 e (hSub he) hpOld
 have hIce:Q.IceSolid v':=by
  intro e he hi
  have hn:e∉W.registry:=by
   intro hr
   have hh:=hRegLow e hr
   have hh':=hDec e
   have hb:(4/27:ℝ)≤ v' e:=hi.1
   linarith
  have hv:v' e= v e:=hFixed e hn
  exact h.ice_solid e (hSub he) (by simpa only [IsIce,hv] using! hi)
 have hWater:Q.z48 v':=by
  intro e he hw
  by_cases hn:W.location e= none
  ·exact hn
  ·have hnR:e∉W.registry:=fun hr => hn ((W.z54 e).mp hr).2
   have hf:v' e= v e:=hFixed e hnR
   exact h.true_water e (hSub he) (hf ▸ hw)
 have hPebEq:∀ c∈Q.z0,Q.pebbles v' c= W.pebbles v c:=by
  intro c hc
  unfold pebbles
  rw [(hSame c hc).1]
  apply Finset.filter_congr
  intro e he
  simp only [IsPebble,hFixedS c e he]
 have hIceEq:∀ c∈Q.z0,Q.ice v' c= W.ice v c:=by
  intro c hc
  unfold ice
  rw [(hSame c hc).1]
  apply Finset.filter_congr
  intro e he
  simp only [IsIce,hFixedS c e he]
 have hCount:∀ c∈Q.z0,Q.z2 v' c= W.z2 v c:=
  fun c hc => congrArg Finset.card (hPebEq c hc)
 have hP:(Q.z5 v').card+2=(W.z5 v).card:=by
  rw [←Q.z529 v' hQ.1 hPeeb,
   ←W.z529 v hW.1 h.z33]
  have hh:(∑ c∈Q.z0,Q.z2 v' c)=∑ c∈W.z0.erase X,W.z2 v c:=
   Finset.sum_congr rfl hCount
  rw [hh,←hpX]
  exact Finset.sum_erase_add _ _ hX
 have haL:=((W.z8 X a).mp ha).1
 have haGone:a∉Q.live:=by
  rw [W.z451 v X]
  intro he
  exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ ha)
 have hEarly:∀ c∈Q.z0,∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k→
   (z4 v' Q.live.toList).idxOf e < k-1:=by
  intro c hc e he hr
  have heS:=(W.z16 v c e).mp he
  have heQ:e∈Q.live:=((Q.z8 c e).mp ((hSame c hc).1.symm ▸ heS.1)).1
  exact z336 W.live Q.live v v' hSub (fun e _ => hDec e)
   e a heQ (hFixedS c e heS.1) haL haGone hr (by rw [ha0]; exact hk)
 have hMax:z10 Q.live.toList v' 0 < 1-z42 γ:=by
  have hh:=z270 Q.live.toList v v'
   (fun e he => hW.1.value_nonneg e (hSub (Finset.mem_toList.mp he))) (fun e _ => hDec e) 0
  apply hh.trans_lt
  rw [W.z451 v X,z89]
  exact (z91 W.live.toList v _
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 have hCore:Q.StageTwoCriticalCore v' (k-1) γ:=by
  refine ⟨h.gamma_ge,by have hh:=h.pebbles_ge; omega,?_,hPeeb,hIce,hWater,?_,?_,?_,?_,?_,?_,?_,?_,?_,hMax,?_⟩
  ·intro c hc; rw [hCount c hc]; exact h.min_two c (Finset.mem_of_mem_erase hc)
  ·intro c hc; rw [hIceEq c hc]; exact h.ice_unique c (Finset.mem_of_mem_erase hc)
  ·intro c hc hp e he
   rw [hPebEq c hc] at he
   exact hEarly c hc e he (h.two_early c (Finset.mem_of_mem_erase hc) ((hCount c hc).symm ▸ hp) e he)
  ·intro c hc hp
   obtain ⟨e,he,hr⟩:=h.three_early c (Finset.mem_of_mem_erase hc) ((hCount c hc).symm ▸ hp)
   exact ⟨e,(hPebEq c hc).symm ▸ he,hEarly c hc e he hr⟩
  ·intro c hc hp
   rw [(hSame c hc).2.2.1]
   exact h.two_clean c (Finset.mem_of_mem_erase hc) ((hCount c hc).symm ▸ hp)
  ·intro c hc hp
   rw [(hSame c hc).2.2.1]
   exact h.z104 c (Finset.mem_of_mem_erase hc) ((hCount c hc).symm ▸ hp)
  ·intro c hc hd
   rw [hCount c hc]
   exact h.deficient_three c (Finset.mem_of_mem_erase hc) ((hSame c hc).2.2.1 ▸ hd)
  ·intro c hc hd
   rw [(hSame c hc).2.2.2]
   exact h.deficient_entry c (Finset.mem_of_mem_erase hc) ((hSame c hc).2.2.1 ▸ hd)
  ·intro c hc hd
   rw [(hSame c hc).2.2.1]
   exact h.deficit_le c (Finset.mem_of_mem_erase hc) ((hSame c hc).2.2.1 ▸ hd)
  ·intro c hc hd
   obtain ⟨p⟩:=h.protection c (Finset.mem_of_mem_erase hc) ((hSame c hc).2.2.1 ▸ hd)
   unfold z20
   rw [(hSame c hc).1,(hSame c hc).2.1]
   exact ⟨p.z486 (hFixedS c)⟩
  ·apply h.frontier.z210 W Q v v' (by linarith [h.gamma_ge]) hSub
    (fun e _ => hDec e) ?_ ⟨a,haL,haGone,by rw [ha0]; exact hk⟩
   intro e _
   by_cases he:e∈W.registry
   ·exact Or.inr (Or.inl (by have hh:=hRegLow e he; have hh':=hDec e; linarith [h.gamma_ge]))
   ·exact Or.inl (hFixed e he)
 exact ⟨hQ,hCore,hP,hSame,hDec⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z1094 (W Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a b:Id) (hk:0 < k) (ha:a∈W.live)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hQ:Q.z6 v) (hct:Q.z0= W.z0.erase X)
  (hl:Q.live= W.live \ {a,b}) (hreg:Q.registry= W.registry)
  (hP:(Q.z5 v).card+2=(W.z5 v).card)
  (hqp:Q.z56 v) (hqi:Q.IceSolid v) (hqt:Q.z48 v)
  (hY:Y∈Q.z0) (hYp:4≤ Q.z2 v Y) (hYc:1≤ Q.z3 v Y)
  (hYi:(Q.ice v Y).card≤2)
  (hsame:∀ c∈Q.z0,c≠Y→ Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
   Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (hv:Q.z7 v w i U) :
  ∃ (R:z1 Id C) (u:Id→ ℝ),
   R.z6 u∧R.StageTwoCriticalCore u (k-1) γ∧R.z7 u w i U∧
   R.live= Q.live∧R.z0= Q.z0∧R.z5 u= Q.z5 v∧
   (∀ e,u e≤ v e)∧
   ((R= Q∧u= v∧R.registry= W.registry)∨
    ∃ e∈Q.ice v Y,(Q.ice v Y).card=2∧
     R= Q.z68 v e∧u= Function.update v e (1/9)∧
     R.registry= insert e W.registry)∧
   (∀ c∈R.z0,c≠Y→ R.solids c= W.solids c∧R.fluid c= W.fluid c∧
    R.z3 u c= W.z3 v c∧R.deficits c= W.deficits c):=by
 classical
 have hactive:∀ c∈Q.z0,c∈W.z0:=fun c hc => Finset.mem_of_mem_erase (hct ▸ hc)
 have hcount:∀ c∈Q.z0,c≠Y→ Q.z2 v c= W.z2 v c:=by
  intro c hc hcy
  unfold z2 pebbles
  rw [(hsame c hc hcy).1]
 have hice:∀ c∈Q.z0,c≠Y→ Q.ice v c= W.ice v c:=by
  intro c hc hcy; unfold ice; rw [(hsame c hc hcy).1]
 have hdef:∀ c∈Q.z0,Q.z3 v c < 1→ c≠Y:=by
  intro c hc hd he; subst c; exact not_lt_of_ge hYc hd
 have hmerge:Q.z432 v (k-1):=by
  refine ⟨by have hh:=h.pebbles_ge; omega,?_,hqp,hqi,?_,?_,?_,?_⟩
  ·intro c hc; by_cases hcy:c= Y
   ·subst c; omega
   ·rw [hcount c hc hcy]; exact h.min_two c (hactive c hc)
  ·intro c hc hd
   have hcy:=hdef c hc hd
   rw [hcount c hc hcy]
   exact h.deficient_three c (hactive c hc) ((hsame c hc hcy).2.2.1 ▸ hd)
  ·intro c hc hd
   have hcy:=hdef c hc hd
   have hp:=h.protection c (hactive c hc) ((hsame c hc hcy).2.2.1 ▸ hd)
   unfold z20
   rw [(hsame c hc hcy).1,(hsame c hc hcy).2.1]
   exact z20.weaken W v hp (z107 γ h.gamma_ge).1
  ·intro c hc hd
   have hcy:=hdef c hc hd
   rw [(hsame c hc hcy).2.2.2,h.deficient_entry c (hactive c hc) ((hsame c hc hcy).2.2.1 ▸ hd)]
   norm_num
  ·intro c hc hd
   have hcy:=hdef c hc hd
   have hh:=(h.deficit_le c (hactive c hc) ((hsame c hc hcy).2.2.1 ▸ hd)).trans (min_le_right _ _)
   rw [(hsame c hc hcy).2.2.1]
   have hh':1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
   linarith
 have hex:∃ (R:z1 Id C) (u:Id→ ℝ),
   R.z6 u∧R.z123 u (k-1)∧R.z7 u w i U∧
   R.live= Q.live∧R.z0= Q.z0∧R.z5 u= Q.z5 v∧
   (∀ c,R.pebbles u c= Q.pebbles v c)∧R.z48 u∧
   1≤ R.z3 u Y∧(∀ e,u e≤ v e)∧
   (∀ e,IsPebble v e→ u e= v e)∧z240 R.live v u γ∧
   ((R= Q∧u= v∧R.registry= W.registry)∨
    ∃ e∈Q.ice v Y,(Q.ice v Y).card=2∧R= Q.z68 v e∧
     u= Function.update v e (1/9)∧R.registry= insert e W.registry)∧
   (∀ c∈R.z0,c≠Y→ R.solids c= W.solids c∧R.fluid c= W.fluid c∧
    R.z3 u c= W.z3 v c∧R.deficits c= W.deficits c)∧
   (∀ c∈R.z0,c≠Y→ ∀ e∈W.solids c,u e= v e):=by
  by_cases hi:(Q.ice v Y).card≤1
  ·have hcap:∀ c∈Q.z0,(Q.ice v c).card≤1:=by
    intro c hc; by_cases hcy:c= Y
    ·subst c; exact hi
    ·rw [hice c hc hcy]; exact h.ice_unique c (hactive c hc)
   exact ⟨Q,v,hQ,hmerge.z366 Q v hcap,hv,rfl,rfl,rfl,fun _ => rfl,hqt,hYc,
    fun _ => le_rfl,fun _ _ => rfl,z197 Q.live v γ,Or.inl ⟨rfl,rfl,hreg⟩,
    hsame,fun _ _ _ _ _ => rfl⟩
  ·have h2:(Q.ice v Y).card=2:=by omega
   obtain ⟨e,he⟩:=Finset.card_pos.mp (by omega:0 < (Q.ice v Y).card)
   obtain ⟨hes,hei⟩:=Finset.mem_filter.mp he
   let R:=Q.z68 v e
   let u:=Function.update v e (1/9:ℝ)
   have hcap:∀ c∈Q.z0,((Q.ice v c).erase e).card≤1:=by
    intro c hc; by_cases hcy:c= Y
    ·subst c; rw [Finset.card_erase_of_mem he,h2]
    ·apply Finset.card_erase_le.trans
     rw [hice c hc hcy]; exact h.ice_unique c (hactive c hc)
   have hN:=Q.z470 v e Y hes hQ
   have hn:∀ c∈Q.z0,c≠Y→ e∉Q.solids c:=
    fun c _ hcy hf => Finset.disjoint_left.mp (Q.z35 hcy) hf hes
   have hdec:∀ f,u f≤ v f:=by
    intro f; by_cases hfe:f= e
    ·subst f; simp only [u,Function.update_self]; linarith [hei.1]
    ·simp [u,Function.update_of_ne hfe]
   refine ⟨R,u,hN,hmerge.z68 Q v hQ Y hY e hes hei hYp hcap,
    Q.z791 v e hei w i U hQ.1 hv,rfl,rfl,
    Q.z455 v e hei,Q.z367 v e hei,
    Q.z663 v e hqt,Q.z568 v hQ Y hY e hes hei hYp,
    hdec,?_,z940 R.live v γ (1/9) e (by linarith [h.gamma_ge]),
    Or.inr ⟨e,he,h2,rfl,rfl,(Q.z792 v e ((Q.z8 Y e).mp hes).1).trans (congrArg (insert e) hreg)⟩,?_,?_⟩
   ·intro f hpf; apply Function.update_of_ne; intro hfe; subst f; exact not_lt_of_ge hpf hei.2
   ·intro c hc hcy
    have hcQ:c∈Q.z0:=hc
    have hnc:=hn c hcQ hcy
    have hs:R.solids c= Q.solids c:=by rw [Q.z662,Finset.erase_eq_of_notMem hnc]
    have hf:R.fluid c= Q.fluid c:=by simp [R,z68,z100,z92,hnc]
    have hd:R.deficits c= Q.deficits c:=by
     change (Q.z100 v e (1/9)).deficits c=_
     exact Q.z508 v e (1/9) Y c hes hcy hcQ hQ.2
    exact ⟨hs.trans (hsame c hcQ hcy).1,hf.trans (hsame c hcQ hcy).2.1,
     (Q.z664 v e Y c hes hcy).trans (hsame c hcQ hcy).2.2.1,
     hd.trans (hsame c hcQ hcy).2.2.2⟩
   ·intro c hc hcy f hfs
    apply Function.update_of_ne
    intro hfe; subst f
    exact hn c hc hcy ((hsame c hc hcy).1.symm ▸ hfs)
 obtain ⟨R,u,hR,hRN,hRv,hRl,hRc,hRP,hRp,hRt,hRY,hdec,hfixed,hsafe,hphys,hSame,hFixed⟩:=hex
 have hRS:R.live⊆W.live:=by rw [hRl,hl]; exact Finset.sdiff_subset
 have hRa:a∉R.live:=by rw [hRl,hl]; simp
 have hRYp:4≤ R.z2 u Y:=by unfold z2; rw [hRp]; exact hYp
 have hRC:∀ c∈R.z0,c∈W.z0:=fun c hc => hactive c (hRc ▸ hc)
 have hCnt:∀ c∈R.z0,c≠Y→ R.z2 u c= W.z2 v c:=by
  intro c hc hcy; unfold z2; rw [hRp]; exact hcount c (hRc ▸ hc) hcy
 have hEarly:∀ c∈R.z0,c≠Y→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k→
   e∈R.pebbles u c∧(z4 u R.live.toList).idxOf e < k-1:=by
  intro c hc hcy e he hr
  obtain ⟨hes,hep⟩:=(W.z16 v c e).mp he
  have hs:e∈R.solids c:=(hSame c hc hcy).1.symm ▸ hes
  have heR:=((R.z8 c e).mp hs).1
  exact ⟨(R.z16 u c e).mpr ⟨hs,by simpa only [IsPebble,hfixed e hep] using! hep⟩,
   z336 W.live R.live v u hRS (fun e _ => hdec e) e a heR
    (hfixed e hep) ha hRa hr (by rw [ha0]; exact hk)⟩
 have hCore:R.StageTwoCriticalCore u (k-1) γ:=by
  refine ⟨h.gamma_ge,hRN.pebbles_ge,hRN.min_two,hRN.z33,hRN.ice_solid,hRt,hRN.ice_unique,
   ?_,?_,?_,?_,hRN.deficient_three,?_,?_,?_,?_,?_⟩
  ·intro c hc hp e he
   have hcy:c≠Y:=by intro hh; subst c; omega
   have hpOld:W.z2 v c=2:=by rwa [hCnt c hc hcy] at hp
   have hpe:R.pebbles u c= W.pebbles v c:=by rw [hRp]; unfold pebbles; rw [(hsame c (hRc ▸ hc) hcy).1]
   have heOld:=hpe ▸ he
   exact (hEarly c hc hcy e heOld (h.two_early c (hRC c hc) hpOld e heOld)).2
  ·intro c hc hp
   have hcy:c≠Y:=by intro hh; subst c; omega
   obtain ⟨e,he,hr⟩:=h.three_early c (hRC c hc) (by rwa [hCnt c hc hcy] at hp)
   exact ⟨e,(hEarly c hc hcy e he hr).1,(hEarly c hc hcy e he hr).2⟩
  ·intro c hc hp
   have hcy:c≠Y:=by intro hh; subst c; omega
   rw [(hSame c hc hcy).2.2.1]
   exact h.two_clean c (hRC c hc) (by rwa [hCnt c hc hcy] at hp)
  ·intro c hc hp
   by_cases hcy:c= Y
   ·subst c; exact hRY
   ·rw [(hSame c hc hcy).2.2.1]; exact h.z104 c (hRC c hc) (by rwa [hCnt c hc hcy] at hp)
  ·intro c hc hd
   have hcy:c≠Y:=by intro hh; subst c; exact not_lt_of_ge hRY hd
   rw [(hSame c hc hcy).2.2.2]
   exact h.deficient_entry c (hRC c hc) ((hSame c hc hcy).2.2.1 ▸ hd)
  ·intro c hc hd
   have hcy:c≠Y:=by intro hh; subst c; exact not_lt_of_ge hRY hd
   rw [(hSame c hc hcy).2.2.1]
   exact h.deficit_le c (hRC c hc) ((hSame c hc hcy).2.2.1 ▸ hd)
  ·intro c hc hd
   have hcy:c≠Y:=by intro hh; subst c; exact not_lt_of_ge hRY hd
   obtain ⟨p⟩:=h.protection c (hRC c hc) ((hSame c hc hcy).2.2.1 ▸ hd)
   unfold z20
   rw [(hSame c hc hcy).1,(hSame c hc hcy).2.1]
   exact ⟨p.z486 (hFixed c hc hcy)⟩
  ·have hh:=z270 R.live.toList v u
    (fun e he => hW.1.value_nonneg e (hRS (Finset.mem_toList.mp he))) (fun e _ => hdec e) 0
   apply hh.trans_lt
   rw [hRl,hl,z89]
   exact (z91 W.live.toList v _
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·exact h.frontier.z210 W R v u (by linarith [h.gamma_ge]) hRS
    (fun e _ => hdec e) hsafe ⟨a,ha,hRa,by rw [ha0]; exact hk⟩
 exact ⟨R,u,hR,hCore,hRv,hRl,hRc,hRP,hdec,hphys,hSame⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
noncomputable def z627 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]?,(z4 v W.live.toList)[k]? with
  | some a,some b => match W.location a,W.location b with
   | some X,some Y => decide (3≤ W.z2 v X∧X≠Y)
   | _,_ => false
  | _,_ => false
theorem z39.z1519 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z39 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j)
  (htest:W.z627 v A.card= true) :
  ∃ a b X Y,a≠b∧X∈W.z0∧Y∈W.z0∧X≠Y∧
   a∈W.pebbles v X∧b∈W.pebbles v Y∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf b= A.card∧
   3≤ W.z2 v X∧3≤ W.z2 v Y∧
   let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
   Q.z6 v∧4≤ Q.z2 v Y∧
   (1/18:ℝ) < Q.z3 v Y-W.z3 v Y∧1 < Q.z3 v Y∧
   ∃ (R:z1 Id C) (u:Id→ ℝ),
    R.z6 u∧R.z7 u w i nextU∧
    (R.z39 u nextA.card frozen∨R.z32 u nextA.card frozen)∧
    R.z0.card= nextA.card∧R.z0= W.z0.erase X∧
    R.live= W.live \ {a,b}∧(R.z5 u).card+2=(W.z5 v).card∧
    (∀ e,u e≤ v e)∧
    ((R= Q∧u= v∧R.registry= W.registry)∨
     ∃ e∈Q.ice v Y,(Q.ice v Y).card=2∧
      R= Q.z68 v e∧u= Function.update v e (1/9)∧
      R.registry= insert e W.registry)∧
    (∀ c∈R.z0,c≠Y→ R.solids c= W.solids c∧R.fluid c= W.fluid c∧
     R.z3 u c= W.z3 v c∧R.deficits c= W.deficits c):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨hj,hfail⟩:=step.selection.z369 hranks (by omega)
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfail .r1 (Or.inr (Or.inl rfl)))
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,ha0,hbk,hPacket,⟨cert⟩⟩:=
  W.z425 v step hW.1 h.z33 hk (by have hh:=h.pebbles_ge; omega) hj hranks
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Y b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Y b).mp hbs.1
 have ham:a∈z4 v W.live.toList:=(z47 v W.live.toList a).mpr (Finset.mem_toList.mpr haL.1)
 have hbm:b∈z4 v W.live.toList:=(z47 v W.live.toList b).mpr (Finset.mem_toList.mpr hbL.1)
 have haGet:(z4 v W.live.toList)[0]?= some a:=by rw [←ha0]; exact List.getElem?_idxOf ham
 have hbGet:(z4 v W.live.toList)[A.card]?= some b:=by rw [←hbk]; exact List.getElem?_idxOf hbm
 have htest':3≤ W.z2 v X∧X≠Y:=by
  simpa only [z627,haGet,hbGet,haL.2,hbL.2,decide_eq_true_eq] using! htest
 obtain ⟨hpX,hXY⟩:=htest'
 have hpY:3≤ W.z2 v Y:=by
  have hp:=h.min_two Y hY
  by_contra hh
  have hr:=h.two_early Y hY (by omega) b hb
  omega
 have htail:=W.z465 v X a (z42 frozen) hW.1 ha ha0 h.largest_lt (by
  by_cases hh:1≤ W.z3 v X
  ·exact Or.inl hh
  ·exact Or.inr (h.protection X hX (lt_of_not_ge hh)))
 have hq:=W.z442 v w α i U hk hα ho hn hv hf (le_refl A.card)
 have heq:=W.z60 v b hbL.1
 rw [hbk] at heq
 rw [heq] at hq
 let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 obtain ⟨hval,hcount⟩:=W.z310 v X Y a b hY hXY ha hb
 have hτ:=(z107 frozen h.gamma_ge).1
 have hd:1-W.z3 v Y≤(1/27:ℝ):=by
  by_cases hh:W.z3 v Y < 1
  ·exact (le_max_right _ _).trans ((h.deficit_le Y hY hh).trans (min_le_right _ _))
  ·linarith
 have hgain:(1/18:ℝ) < Q.z3 v Y-W.z3 v Y:=by change Q.z3 v Y=_ at hval; linarith
 have hclean:1 < Q.z3 v Y:=by linarith
 have hqpY:4≤ Q.z2 v Y:=by change Q.z2 v Y+2=_ at hcount; omega
 have hSp:({a,b}:Finset Id)⊆W.z5 v:=
  Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
   (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
 have hSxy:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=
  Finset.insert_subset (Finset.mem_union_left _ has.1)
   (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbs.1))
 have hQ:Q.z6 v:=W.z189 v X Y {a,b} hW hX hY hXY hSxy
 have hreg:Q.registry= W.registry:=W.z119 v X {a,b} _ _ (W.z236 {a,b} X Y hSxy)
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b} _ _ step i ho hn hv cert
 have hP:(Q.z5 v).card+2=(W.z5 v).card:=by
  rw [W.z246 Q v {a,b} rfl,Finset.card_sdiff_of_subset hSp,Finset.card_pair hab]
  have hh:=Finset.card_le_card hSp
  rw [Finset.card_pair hab] at hh
  omega
 have hqp:Q.z56 v:=W.z88 Q (IsPebble v) Finset.sdiff_subset hreg h.z33
 have hqi:Q.IceSolid v:=W.z88 Q (IsIce v) Finset.sdiff_subset hreg h.ice_solid
 have hqt:Q.z48 v:=by
  intro e he ht
  have hw:=h.true_water e ((Finset.mem_sdiff.mp he).1) ht
  exact ((Q.z54 e).mp (hreg.symm ▸ ((W.z54 e).mpr ⟨(Finset.mem_sdiff.mp he).1,hw⟩))).2
 have hYi:(Q.ice v Y).card≤2:=by
  rw [(W.z932 v X Y a b hY hXY ha hb).2]
  have hix:=h.ice_unique X hX
  have hiy:=h.ice_unique Y hY
  omega
 have hsame:∀ c∈Q.z0,c≠Y→ Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
   Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c:=by
  intro c hc hcy
  exact ⟨W.z243 v X Y c {a,b} hSxy hc hcy,
   W.z441 v X Y c {a,b} hcy,W.z223 v X Y c {a,b} hSxy hc hcy hW.2⟩
 obtain ⟨R,u,hR,hCore,hRv,hRl,hRc,hRP,hdec,hphys,hSame⟩:=
  z1094 W Q v h.toStageTwoCriticalCore hW X Y a b hk haL.1 ha0 hQ rfl rfl hreg
   hP hqp hqi hqt (Finset.mem_erase.mpr ⟨hXY.symm,hY⟩) hqpY hclean.le hYi hsame w i nextU hQv
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hnp:0 < nextA.card:=by omega
 have hMode:R.z39 u nextA.card frozen∨R.z32 u nextA.card frozen:=by
  rw [hnk] at hCore
  by_cases hir:(R.liveIce u).Nonempty
  ·exact Or.inl ⟨hCore,hir⟩
  ·obtain ⟨he,_,hD,_⟩:=hCore.lastIce R u hR hnp hir
   exact Or.inr (he ▸ hD)
 have hct:R.z0.card= nextA.card:=by
  rw [hRc]
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem hX,hc,hnk]
 exact ⟨a,b,X,Y,hab,hX,hY,hXY,ha,hb,ha0,hbk,hpX,hpY,hQ,hqpY,hgain,hclean,
  R,u,hR,hRv,hMode,hct,hRc,hRl,by rw [hRP]; exact hP,hdec,hphys,hSame⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem StageTwoCriticalCore.z1518 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z28 v)
  (hc:W.z0.card= k) (hk:2≤ k) (X:C) (hX:X∈W.z0)
  (hpX:3≤ W.z2 v X) :
  ∃ Y∈W.z0.erase X,6≤ W.z2 v X+W.z2 v Y:=by
 classical
 by_cases hp4:4≤ W.z2 v X
 ·obtain ⟨Y,hY⟩:=z697 W.z0 X (hc ▸ hk)
  have hpY:=h.min_two Y (Finset.mem_of_mem_erase hY)
  exact ⟨Y,hY,by omega⟩
 ·have hp3:W.z2 v X=3:=by omega
  by_contra hh
  push_neg at hh
  have hs:=W.z529 v hW h.z33
  have he:=Finset.sum_erase_add W.z0 (fun c => W.z2 v c) hX
  have hub:(∑ c∈W.z0.erase X,W.z2 v c)≤2*(k-1):=by
   calc
    _≤∑ _c∈W.z0.erase X,(2:ℕ):=Finset.sum_le_sum (fun c hm => by have ht:=hh c hm; omega)
    _=_:=by simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hX,hc]; omega
  rw [hp3,hs] at he
  have hP:=h.pebbles_ge
  omega
theorem StageTwoCriticalCore.z1517 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (hc:W.z0.card= k) (hk:2≤ k) (X:C) (hX:X∈W.z0)
  (a b:Id) (hab:a≠b) (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v X)
  (hpX:3≤ W.z2 v X) :
  ∃ Y∈W.z0.erase X,
   let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
   Q.z6 v∧4≤ Q.z2 v Y∧
   (2/9:ℝ)≤ Q.z3 v Y-W.z3 v Y∧1 < Q.z3 v Y∧
   Q.ice v Y= W.ice v Y ∪ W.ice v X∧(Q.ice v Y).card≤2∧
   Q.registry= W.registry∧Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   (∀ c∈Q.z0,c≠Y→ Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
    Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c):=by
 classical
 obtain ⟨Y,hY,hpc⟩:=h.z1518 W v hW.1 hc hk X hX hpX
 have hXY:=(Finset.mem_erase.mp hY).1.symm
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v X b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 X b).mp hbs.1
 have hS:({a,b}:Finset Id)⊆W.solids X:=Finset.insert_subset has.1 (Finset.singleton_subset_iff.mpr hbs.1)
 have hSpX:({a,b}:Finset Id)⊆W.pebbles v X:=Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
 have hSp:({a,b}:Finset Id)⊆W.z5 v:=
  Finset.insert_subset (Finset.mem_filter.mpr ⟨haL.1,has.2⟩)
   (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbL.1,hbs.2⟩))
 have hSxy:=hS.trans (Finset.subset_union_left:W.solids X⊆W.solids X ∪ W.solids Y)
 let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have hQ:Q.z6 v:=W.z189 v X Y {a,b} hW hX (Finset.mem_of_mem_erase hY) hXY hSxy
 have hd:Disjoint (W.solids Y) ({a,b}:Finset Id):=(W.z35 hXY.symm).mono_right hS
 have hsol:Q.solids Y= W.solids Y ∪ (W.solids X \ {a,b}):=by
  rw [W.z277 v X Y {a,b} (Finset.mem_of_mem_erase hY) hXY,Finset.sdiff_eq_self_of_disjoint hd]
 have hpSet:Q.pebbles v Y= W.pebbles v Y ∪ (W.pebbles v X \ {a,b}):=by
  unfold pebbles
  rw [hsol,Finset.filter_union]
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  tauto
 have hpebDis:Disjoint (W.pebbles v Y) (W.pebbles v X \ {a,b}):=
  (W.z35 hXY.symm).mono (Finset.filter_subset _ _) ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
 have hqpY:4≤ Q.z2 v Y:=by
  unfold z2
  rw [hpSet,Finset.card_union_of_disjoint hpebDis,Finset.card_sdiff_of_subset hSpX,Finset.card_pair hab]
  change 6≤(W.pebbles v X).card+(W.pebbles v Y).card at hpc
  change 3≤(W.pebbles v X).card at hpX
  omega
 have hrem:(W.pebbles v X \ {a,b}).Nonempty:=by
  apply Finset.card_pos.mp
  rw [Finset.card_sdiff_of_subset hSpX,Finset.card_pair hab]
  change 3≤(W.pebbles v X).card at hpX
  omega
 obtain ⟨e,he⟩:=hrem
 have hes:=(W.z16 v X e).mp (Finset.mem_sdiff.mp he).1
 have heS:e∈W.solids X \ {a,b}:=Finset.mem_sdiff.mpr ⟨hes.1,(Finset.mem_sdiff.mp he).2⟩
 have hsum:(2/9:ℝ)≤∑ f∈W.solids X \ {a,b},v f:=hes.2.trans
  (Finset.single_le_sum (fun f hf => hW.1.value_nonneg f ((W.z8 X f).mp (Finset.mem_sdiff.mp hf).1).1) heS)
 have hval:Q.z3 v Y= W.z3 v Y+W.fluid X+(∑ f∈W.solids X \ {a,b},v f):=by
  rw [W.z331 v X Y {a,b} (Finset.mem_of_mem_erase hY) hXY,
   W.z1084 {a,b} X Y hS hXY.symm,Finset.sum_empty]
  ring
 have hgain:(2/9:ℝ)≤ Q.z3 v Y-W.z3 v Y:=by linarith [hW.1.z43 X hX]
 have hclean:1 < Q.z3 v Y:=by
  by_cases hy:W.z3 v Y < 1
  ·have hh:=(h.deficit_le Y (Finset.mem_of_mem_erase hY) hy).trans (min_le_right _ _)
   have hh':1-W.z3 v Y≤ z26 (W.z3 v Y):=le_max_right _ _
   linarith
  ·linarith
 have hice:Q.ice v Y= W.ice v Y ∪ W.ice v X:=by
  ext e
  simp only [ice,Finset.mem_filter,hsol,Finset.mem_union,Finset.mem_sdiff]
  constructor
  ·rintro ⟨hs,hi⟩; rcases hs with hy | ⟨hx,_⟩
   ·exact Or.inl ⟨hy,hi⟩
   ·exact Or.inr ⟨hx,hi⟩
  ·rintro (⟨hy,hi⟩ | ⟨hx,hi⟩)
   ·exact ⟨Or.inl hy,hi⟩
   ·refine ⟨Or.inr ⟨hx,?_⟩,hi⟩
    intro he
    have hp:=(Finset.mem_filter.mp (hSp he)).2
    exact not_lt_of_ge hp hi.2
 have hqiY:(Q.ice v Y).card≤2:=by
  rw [hice]
  have hh:=Finset.card_union_le (W.ice v Y) (W.ice v X)
  have hx:=h.ice_unique X hX
  have hy:=h.ice_unique Y (Finset.mem_of_mem_erase hY)
  omega
 have hreg:Q.registry= W.registry:=W.z119 v X {a,b} _ _ (W.z190 {a,b} X hS)
 have hqp:Q.z56 v:=W.z88 Q (IsPebble v) Finset.sdiff_subset hreg h.z33
 have hqi:Q.IceSolid v:=W.z88 Q (IsIce v) Finset.sdiff_subset hreg h.ice_solid
 have hqt:Q.z48 v:=by
  intro e he ht
  have hw:=h.true_water e (Finset.mem_sdiff.mp he).1 ht
  exact ((Q.z54 e).mp (hreg.symm ▸ ((W.z54 e).mpr ⟨(Finset.mem_sdiff.mp he).1,hw⟩))).2
 have hP:(Q.z5 v).card+2=(W.z5 v).card:=by
  rw [W.z246 Q v {a,b} rfl,Finset.card_sdiff_of_subset hSp,Finset.card_pair hab]
  have hh:=Finset.card_le_card hSp
  rw [Finset.card_pair hab] at hh
  omega
 have hsame:∀ c∈Q.z0,c≠Y→ Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
   Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c:=by
  intro c hc hcy
  exact ⟨W.z243 v X Y c {a,b} hSxy hc hcy,
   W.z441 v X Y c {a,b} hcy,W.z223 v X Y c {a,b} hSxy hc hcy hW.2⟩
 exact ⟨Y,hY,hQ,hqpY,hgain,hclean,hice,hqiY,hreg,hqp,hqi,hqt,hP,hsame⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
noncomputable def z628 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]?,(z4 v W.live.toList)[k]? with
  | some a,some b => match W.location a,W.location b with
   | some X,some Y => decide (3≤ W.z2 v X∧X= Y)
   | _,_ => false
  | _,_ => false
theorem z39.z1520 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z39 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j)
  (htest:W.z628 v A.card= true) :
  ∃ a b X Y,a≠b∧X∈W.z0∧Y∈W.z0.erase X∧
   a∈W.pebbles v X∧b∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf b= A.card∧3≤ W.z2 v X∧
   let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
   Q.z6 v∧4≤ Q.z2 v Y∧
   (2/9:ℝ)≤ Q.z3 v Y-W.z3 v Y∧1 < Q.z3 v Y∧
   ∃ (R:z1 Id C) (u:Id→ ℝ),
    R.z6 u∧R.z7 u w i nextU∧
    (R.z39 u nextA.card frozen∨R.z32 u nextA.card frozen)∧
    R.z0.card= nextA.card∧R.z0= W.z0.erase X∧
    R.live= W.live \ {a,b}∧(R.z5 u).card+2=(W.z5 v).card∧
    (∀ e,u e≤ v e)∧
    ((R= Q∧u= v∧R.registry= W.registry)∨
     ∃ e∈Q.ice v Y,(Q.ice v Y).card=2∧
      R= Q.z68 v e∧u= Function.update v e (1/9)∧
      R.registry= insert e W.registry)∧
    (∀ c∈R.z0,c≠Y→ R.solids c= W.solids c∧R.fluid c= W.fluid c∧
     R.z3 u c= W.z3 v c∧R.deficits c= W.deficits c):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨hj,_⟩:=step.selection.z369 hranks (by omega)
 obtain ⟨a,b,X,Z,hab,ha,hb,hX,hZ,ha0,hbk,hPacket,⟨cert⟩⟩:=
  W.z425 v step hW.1 h.z33 hk (by have hh:=h.pebbles_ge; omega) hj hranks
 have has:=(W.z16 v X a).mp ha
 have hbs:=(W.z16 v Z b).mp hb
 have haL:=(W.z8 X a).mp has.1
 have hbL:=(W.z8 Z b).mp hbs.1
 have ham:a∈z4 v W.live.toList:=(z47 v W.live.toList a).mpr (Finset.mem_toList.mpr haL.1)
 have hbm:b∈z4 v W.live.toList:=(z47 v W.live.toList b).mpr (Finset.mem_toList.mpr hbL.1)
 have haGet:(z4 v W.live.toList)[0]?= some a:=by rw [←ha0]; exact List.getElem?_idxOf ham
 have hbGet:(z4 v W.live.toList)[A.card]?= some b:=by rw [←hbk]; exact List.getElem?_idxOf hbm
 have htest':3≤ W.z2 v X∧X= Z:=by
  simpa only [z628,haGet,hbGet,haL.2,hbL.2,decide_eq_true_eq] using! htest
 obtain ⟨hpX,hXZ⟩:=htest'
 subst Z
 obtain ⟨Y,hY,hQ,hqpY,hgain,hclean,_,hYi,hreg,hqp,hqi,hqt,hP,hsame⟩:=
  h.toStageTwoCriticalCore.z1517 W v hW hc hk2 X hX a b hab ha hb hpX
 let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have hQv:Q.z7 v w i nextU:=W.z117 v X {a,b} _ _ step i ho hn hv cert
 obtain ⟨R,u,hR,hCore,hRv,hRl,hRc,hRP,hdec,hphys,hSame⟩:=
  z1094 W Q v h.toStageTwoCriticalCore hW X Y a b hk haL.1 ha0 hQ rfl rfl hreg
   hP hqp hqi hqt hY hqpY hclean.le hYi hsame w i nextU hQv
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hnp:0 < nextA.card:=by omega
 have hMode:R.z39 u nextA.card frozen∨R.z32 u nextA.card frozen:=by
  rw [hnk] at hCore
  by_cases hir:(R.liveIce u).Nonempty
  ·exact Or.inl ⟨hCore,hir⟩
  ·obtain ⟨he,_,hD,_⟩:=hCore.lastIce R u hR hnp hir
   exact Or.inr (he ▸ hD)
 have hct:R.z0.card= nextA.card:=by
  rw [hRc]
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem hX,hc,hnk]
 exact ⟨a,b,X,Y,hab,hX,hY,ha,hb,ha0,hbk,hpX,hQ,hqpY,hgain,hclean,
  R,u,hR,hRv,hMode,hct,hRc,hRl,by rw [hRP]; exact hP,hdec,hphys,hSame⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1666 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y)
  (hS:S⊆W.solids X ∪ W.solids Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v Y=
   W.z3 v X+W.z3 v Y-∑ e∈S,v e:=by
 classical
 have hs:(W.solids X ∩ S) ∪ (W.solids Y ∩ S)= S:=by
  ext e
  simp only [Finset.mem_union,Finset.mem_inter]
  constructor
  ·rintro (h | h) <;> exact h.2
  ·intro he
   rcases Finset.mem_union.mp (hS he) with h | h
   ·exact Or.inl ⟨h,he⟩
   ·exact Or.inr ⟨h,he⟩
 have hdis:Disjoint (W.solids X ∩ S) (W.solids Y ∩ S):=
  (W.z35 hXY).mono Finset.inter_subset_left Finset.inter_subset_left
 have hi:=Finset.sum_union (f:=v) hdis
 rw [hs] at hi
 have hx:=Finset.sum_sdiff (f:=v) (Finset.inter_subset_left:W.solids X ∩ S⊆W.solids X)
 rw [Finset.sdiff_inter_self_left] at hx
 rw [W.z331 v X Y S hY hXY]
 unfold z3
 linarith
theorem z590 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hW:W.z6 v) (hclean:W.Clean v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hk:2≤ W.z0.card)
  (hS:S⊆W.solids X ∪ W.solids Y) (hvalue:(∑ e∈S,v e) < 1)
  (hpebs:W.z56 v) (hice:W.IceSolid v) (hwater:W.z48 v) :
  ∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.Clean v∧Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
   Q.live= W.live \ S∧Q.registry= W.registry∧Q.z0= W.z0.erase X∧
   Q.z0.card+1= W.z0.card∧
   (Q.z5 v).card=(W.z5 v).card-(S.filter (IsPebble v)).card∧
   (∀ c∈Q.z0,Q.deficits c=[])∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r):=by
 classical
 have hmat:W.z49 S:=by
  intro e he
  rcases Finset.mem_union.mp (hS he) with heX | heY
  ·exact ⟨((W.z8 X e).mp heX).1,X,((W.z8 X e).mp heX).2⟩
  ·exact ⟨((W.z8 Y e).mp heY).1,Y,((W.z8 Y e).mp heY).2⟩
 have hlive:S⊆W.live:=by
  intro e he
  rcases Finset.mem_union.mp (hS he) with heX | heY
  ·exact ((W.z8 X e).mp heX).1
  ·exact ((W.z8 Y e).mp heY).1
 have hex:∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   (W.z11 v X S route γ).z6 v∧
   (W.z11 v X S route γ).Clean v:=by
  by_cases hXY:X= Y
  ·subst Y
   have hSX:S⊆W.solids X:=by simpa using! hS
   obtain ⟨route,γ,hr,hγ,hs⟩:=W.z234 v X hW.1 hX hk
   refine ⟨route,γ,fun e _ => hr e,(fun c _ => hγ c),hs,
    W.z214 v X S route γ hW hX hSX (fun e _ => hr e) (fun c _ => hγ c) hs,?_⟩
   intro c hc
   exact (hclean c (Finset.mem_of_mem_erase hc)).trans
    (W.z280 v X S route γ c hW.1 hSX hc (hγ c))
  ·obtain ⟨hr,hγ,hs⟩:=W.z741 v X Y hW.1 hX hY hXY
   refine ⟨(fun _ => Y),z21 (W.fluid X) Y,
    fun e _ => hr e,(fun c _ => hγ c),hs,
    W.z189 v X Y S hW hX hY hXY hS,?_⟩
   intro c hc
   by_cases hcY:c= Y
   ·subst c
    rw [W.z1666 v X Y S hY hXY hS]
    linarith [hclean X hX,hclean Y hY]
   ·rw [(W.z223 v X Y c S hS hc hcY hW.2).1]
    exact hclean c (Finset.mem_of_mem_erase hc)
 obtain ⟨route,γ,hr,hγ,hs,hQ,hQc⟩:=hex
 let Q:=W.z11 v X S route γ
 have hR:Q.registry= W.registry:=W.z119 v X S route γ hmat
 refine ⟨route,γ,hr,hγ,hs,hQ,hQc,
  W.z88 Q (IsPebble v) Finset.sdiff_subset hR hpebs,
  W.z88 Q (IsIce v) Finset.sdiff_subset hR hice,?_,rfl,hR,rfl,
  W.z273 v X S route γ hX,
  W.z406 v X S route γ hlive,
  fun c hc => Q.z233 v hQ.2 hQc hc,?_⟩
 ·intro e he hv
  have heW:e∈W.live:=Finset.sdiff_subset he
  have her:e∈W.registry:=(W.z54 e).mpr ⟨heW,hwater e heW hv⟩
  rw [←hR] at her
  exact ((Q.z54 e).mp her).2
 ·intro r
  change z10 (W.live \ S).toList v r≤_
  rw [z89]
  exact z91 W.live.toList v (fun e => !decide (e∈S))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) r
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
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
noncomputable def z438 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (W.z2 v X=2)
theorem z39.z1522 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z39 v A.card frozen)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) (htest:W.z438 v= true) :
  ∃ a X z,X∈W.z0∧a∈W.pebbles v X∧z∈W.pebbles v X∧z≠a∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf z < A.card∧W.z2 v X=2∧
   W.fluid X≤(W.registry.toList.map v).sum∧
   let Q:=W.z162 v X
   let v':=(W.z122 v X).2
   Q.z6 v'∧Q.z7 v' w i nextU∧
   (Q.z39 v' nextA.card frozen∨Q.z32 v' nextA.card frozen)∧
   Q.z0.card= nextA.card∧(Q.z5 v').card+2=(W.z5 v).card∧
   Q.live= W.live \ (W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset))∧
   Q.registry=(W.z122 v X).1.toFinset∧
   (∀ c∈Q.z0,Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
    Q.z3 v' c= W.z3 v c∧Q.deficits c= W.deficits c)∧
   (∀ e,v' e≤ v e):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨hj,_⟩:=step.selection.z369 hranks (by omega)
 obtain ⟨a,X,hX,ha,ha0⟩:=W.z378 v hW.1 h.z33
  (by have hh:=h.pebbles_ge; omega)
 have has:=(W.z16 v X a).mp ha
 have haL:=(W.z8 X a).mp has.1
 let ids:=z4 v W.live.toList
 have haM:a∈ids:=(z47 v W.live.toList a).mpr (Finset.mem_toList.mpr haL.1)
 have haTop:ids[0]?= some a:=by
  rw [←ha0]
  exact List.getElem?_idxOf haM
 have hpX:W.z2 v X=2:=by
  simpa only [z438,show (z4 v W.live.toList)[0]?= some a from haTop,
   haL.2,decide_eq_true_eq] using htest
 obtain ⟨z,hz,hza⟩:=Finset.exists_mem_ne (s:=W.pebbles v X) (by change 1 < W.z2 v X; omega) a
 have hzs:=(W.z16 v X z).mp hz
 have hzL:=(W.z8 X z).mp hzs.1
 have hzM:z∈ids:=(z47 v W.live.toList z).mpr (Finset.mem_toList.mpr hzL.1)
 have hzr:ids.idxOf z < A.card:=h.two_early X hX hpX z hz
 have hzr0:0 < ids.idxOf z:=by
  have hh:ids.idxOf z≠ids.idxOf a:=fun he => hza ((List.idxOf_inj hzM).mp he)
  change ids.idxOf a=0 at ha0
  omega
 have hzlen:ids.idxOf z < ids.length:=List.idxOf_lt_length_iff.mpr hzM
 have hzero:0 < ids.length:=lt_trans hzr0 hzlen
 have hmap:∀ r∈z23 j,(if r=0 then 0 else ids.idxOf z)∈z23 (ids.idxOf z):=by
  intro r hr; split_ifs <;> simp [z23]
 have hinj:∀ r∈z23 j,∀ s∈z23 j,
   (if r=0 then 0 else ids.idxOf z)=(if s=0 then 0 else ids.idxOf z)→ r= s:=by
  intro r hr s hs he
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  split_ifs at he <;> omega
 have hle:∀ r∈z23 j,(if r=0 then 0 else ids.idxOf z)≤ r:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  split_ifs <;> omega
 have hfull:∀ r∈z23 (ids.idxOf z),r < ids.length:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega
 have cert:=z416 (z17 U) ids (z23 j) (z23 (ids.idxOf z))
  (fun r => if r=0 then 0 else ids.idxOf z) (z145 U)
  (z38 v W.live.nodup_toList) hzero hmap hinj hle hfull
 have hPacket:z22 ids (z23 (ids.idxOf z))=[a,z]:=by
  simp only [z22,z23,List.filterMap_cons,haTop,List.getElem?_idxOf hzM,
   List.filterMap_nil]
 have certS:z83 (z17 U) ids
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈W.solids X)):=by
  refine { matchIdentity:=cert.matchIdentity,maps:=?_,injective:=?_,rank_le:=?_ }
  ·intro g hg hd
   have hd':decide (g∈z22 (z17 U) (z23 j))= true:=by
    simpa only [z27,hranks,List.mem_toFinset] using! hd
   obtain ⟨he,hs⟩:=cert.maps g hg hd'
   refine ⟨he,?_⟩
   have hs':cert.matchIdentity g= a∨cert.matchIdentity g= z:=by
    simpa only [hPacket,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] using! hs
   simp only [decide_eq_true_eq]
   rcases hs' with heq | heq
   ·rw [heq]; exact has.1
   ·rw [heq]; exact hzs.1
  ·simpa only [z27,hranks,List.mem_toFinset] using! cert.injective
  ·simpa only [z27,hranks,List.mem_toFinset] using! cert.rank_le
 obtain ⟨hQ,hCore,hP,hSame,hDec⟩:=h.toStageTwoCriticalCore.z1294 W v hW hk X hX hpX a has.1 ha0
 let Q:=W.z162 v X
 let v':=(W.z122 v X).2
 have hQv:Q.z7 v' w i nextU:=W.z926 v X step i ho hn hW hX hv certS
 have hnext:=step.z46
 have hnk:A.card-1= nextA.card:=by omega
 have hnp:0 < nextA.card:=by omega
 have hMode:Q.z39 v' nextA.card frozen∨Q.z32 v' nextA.card frozen:=by
  rw [hnk] at hCore
  by_cases hiQ:(Q.liveIce v').Nonempty
  ·exact Or.inl ⟨hCore,hiQ⟩
  ·obtain ⟨he,_,hD,_⟩:=hCore.lastIce Q v' hQ hnp hiQ
   exact Or.inr (he ▸ hD)
 have hct:Q.z0.card= nextA.card:=by
  change (W.z0.erase X).card=_
  rw [Finset.card_erase_of_mem hX,hc,hnk]
 exact ⟨a,X,z,hX,ha,hz,hza,ha0,hzr,hpX,W.z927 v X hW.1 hX,
  hQ,hQv,hMode,hct,hP,W.z451 v X,W.z421 v X,hSame,hDec⟩
theorem z15.z1269 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) (htest:W.z438 v= true) :
  step.chosen= i∨∃ X∈W.z0,∃ mode:z40,
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   let Q:=W.z162 v X
   let v':=(W.z122 v X).2
   Q.z6 v'∧Q.z7 v' w i nextU∧Q.z15 v' nextA.card mode∧
   Q.z0.card= nextA.card∧(Q.z5 v').card+2=(W.z5 v).card∧
   Q.live= W.live \ (W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset))∧
   Q.registry=(W.z122 v X).1.toFinset∧
   (∀ c∈Q.z0,Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
    Q.z3 v' c= W.z3 v c∧Q.deficits c= W.deficits c)∧
   (∀ e,v' e≤ v e):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨a,X,z,hX,_,_,_,_,_,_,_,hQ,hQv,hMode,hCard,hP,hL,hReg,hSame,hDec⟩:=
  z39.z1522 W v step i hi he ho hn hW h hc hv hranks htest
 refine Or.inr ?_
 rcases hMode with ht | ht
 ·exact ⟨X,hX,.critical frozen,Or.inl rfl,hQ,hQv,ht,hCard,hP,hL,hReg,hSame,hDec⟩
 ·exact ⟨X,hX,.cleanOrigin frozen,Or.inr rfl,hQ,hQv,ht,hCard,hP,hL,hReg,hSame,hDec⟩
theorem z15.z1267 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) (htest:W.z438 v= false) :
  step.chosen= i∨∃ a b X Y,a≠b∧X∈W.z0∧Y∈W.z0.erase X∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf b= A.card∧
   let Q:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
   Q.z6 v∧4≤ Q.z2 v Y∧1 < Q.z3 v Y∧
   ∃ (R:z1 Id C) (u:Id→ ℝ) (mode:z40),
    (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
    R.z6 u∧R.z7 u w i nextU∧R.z15 u nextA.card mode∧
    R.z0.card= nextA.card∧R.z0= W.z0.erase X∧
    R.live= W.live \ {a,b}∧(R.z5 u).card+2=(W.z5 v).card∧
    (∀ e,u e≤ v e)∧
    ((R= Q∧u= v∧R.registry= W.registry)∨
     ∃ e∈Q.ice v Y,(Q.ice v Y).card=2∧
      R= Q.z68 v e∧u= Function.update v e (1/9)∧
      R.registry= insert e W.registry)∧
    (∀ c∈R.z0,c≠Y→ R.solids c= W.solids c∧R.fluid c= W.fluid c∧
     R.z3 u c= W.z3 v c∧R.deficits c= W.deficits c):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hI:W.z39 v A.card frozen:=h
 have hk2:=step.z67 hi he
 have hk:0 < A.card:=by omega
 obtain ⟨hj,_⟩:=step.selection.z369 hranks (by omega)
 obtain ⟨a,b,X,Y,_,ha,hb,hX,_,ha0,hbk,_,_⟩:=
  W.z425 v step hW.1 hI.z33 hk (by have hh:=hI.pebbles_ge; omega) hj hranks
 have haL:=(W.z8 X a).mp ((W.z16 v X a).mp ha).1
 have hbL:=(W.z8 Y b).mp ((W.z16 v Y b).mp hb).1
 have ham:=(z47 v W.live.toList a).mpr (Finset.mem_toList.mpr haL.1)
 have hbm:=(z47 v W.live.toList b).mpr (Finset.mem_toList.mpr hbL.1)
 have haGet:(z4 v W.live.toList)[0]?= some a:=by rw [←ha0]; exact List.getElem?_idxOf ham
 have hbGet:(z4 v W.live.toList)[A.card]?= some b:=by rw [←hbk]; exact List.getElem?_idxOf hbm
 have hpNot:W.z2 v X≠2:=by
  simpa only [z438,haGet,haL.2,decide_eq_false_iff_not] using! htest
 have hpX:3≤ W.z2 v X:=by have hh:=hI.min_two X hX; omega
 by_cases hXY:X= Y
 ·have ht:W.z628 v A.card= true:=by
   simp only [z628,haGet,hbGet,haL.2,hbL.2,decide_eq_true_eq]
   exact ⟨hpX,hXY⟩
  obtain ⟨a,b,X,Y,hab,hX,hY,_,_,ha0,hbk,_,hQ,hp,_,hclean,R,u,hR,hRv,hMode,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩:=
   hI.z1520 W v step i hi he ho hn hW hc hv hranks ht
  refine Or.inr ⟨a,b,X,Y,hab,hX,hY,ha0,hbk,hQ,hp,hclean,?_⟩
  rcases hMode with ht | ht
  ·exact ⟨R,u,.critical frozen,Or.inl rfl,hR,hRv,ht,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩
  ·exact ⟨R,u,.cleanOrigin frozen,Or.inr rfl,hR,hRv,ht,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩
 ·have ht:W.z627 v A.card= true:=by
   simp only [z627,haGet,hbGet,haL.2,hbL.2,decide_eq_true_eq]
   exact ⟨hpX,hXY⟩
  obtain ⟨a,b,X,Y,hab,hX,hY,hXY,_,_,ha0,hbk,_,_,hQ,hp,_,hclean,R,u,hR,hRv,hMode,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩:=
   hI.z1519 W v step i hi he hα ho hn hW hc hv hranks ht
  refine Or.inr ⟨a,b,X,Y,hab,hX,Finset.mem_erase.mpr ⟨hXY.symm,hY⟩,ha0,hbk,hQ,hp,hclean,?_⟩
  rcases hMode with ht | ht
  ·exact ⟨R,u,.critical frozen,Or.inl rfl,hR,hRv,ht,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩
  ·exact ⟨R,u,.cleanOrigin frozen,Or.inr rfl,hR,hRv,ht,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩
theorem z15.z724 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {frozen:ℝ} (hW:W.z6 v) (h:W.z15 v A.card (.critical frozen))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  step.chosen= i∨∃ (R:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical frozen∨mode=.cleanOrigin frozen)∧
   R.z6 u∧R.z7 u w i nextU∧R.z15 u nextA.card mode∧
   R.z0.card= nextA.card∧R.live⊆W.live∧
   (R.z5 u).card+2=(W.z5 v).card∧(∀ e,u e≤ v e):=by
 classical
 by_cases ht:W.z438 v= true
 ·obtain he | ⟨X,hX,mode,hm,hR,hRv,hType,hct,hP,hL,hReg,hSame,hdec⟩:=
   h.z1269 W v step i hi ho hn hW hc hv hranks ht
  ·exact Or.inl he
  ·exact Or.inr ⟨_,_,mode,hm,hR,hRv,hType,hct,hL ▸ Finset.sdiff_subset,hP,hdec⟩
 ·have ht':W.z438 v= false:=Bool.eq_false_iff.mpr ht
  obtain he | ⟨a,b,X,Y,hab,hX,hY,ha0,hbk,hQ,hp,hclean,R,u,mode,hm,hR,hRv,hType,hct,hRc,hRl,hRP,hdec,hphys,hSame⟩:=
   h.z1267 W v step i hi hα ho hn hW hc hv hranks ht'
  ·exact Or.inl he
  ·exact Or.inr ⟨R,u,mode,hm,hR,hRv,hType,hct,hRl ▸ Finset.sdiff_subset,hRP,hdec⟩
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
theorem z108.z370 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z108 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.z7 v w i nextU∧Q.z108 v nextA.card∧
   Q.live= W.live \ S∧Q.registry= W.registry∧Q.z0= W.z0.erase X∧
   Q.z0.card= nextA.card∧(Q.z5 v).card+2=(W.z5 v).card∧
   Q.liveIce v= W.liveIce v∧(∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 have hk2:=step.z67 hi hne
 have hk:0 < A.card:=by omega
 obtain ⟨hj,hfail⟩:=step.selection.z369 hranks (by omega)
 have hf:=z137 w α i A U
  (z12 A.card .r1) hi (hfail .r1 (Or.inr (Or.inl rfl)))
 obtain ⟨a,b,X,Y,hab,ha,hb,hX,hY,_,hbk,hS,⟨cert⟩⟩:=
  W.z425 v step hW.1 h.z33 hk (by have hh:=h.pebbles_gt; omega) hj hranks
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
 have hva:=(W.z110 v haL.1).trans_lt h.largest_lt
 have hvb:=W.z442 v w α i U hk hα ho hn hv hf (le_refl A.card)
 have heq:=W.z60 v b hbL.1
 rw [hbk] at heq
 rw [heq] at hvb
 have hsum:(∑ e∈({a,b}:Finset Id),v e) < 1:=by
  simp only [Finset.sum_pair hab]
  linarith
 obtain ⟨route,γ,hr,hγ,hs,hQ,hClean,hPeeb,hIce,hWater,hL,hReg,hC,hCard,_,hNil,hMax⟩:=
  W.z590 v X Y {a,b} hW h.clean hX hY (by omega) hSxy hsum
   h.z33 h.ice_solid h.true_water
 let Q:=W.z11 v X {a,b} route γ
 have hP:(Q.z5 v).card+2=(W.z5 v).card:=by
  rw [W.z246 Q v {a,b} rfl,Finset.card_sdiff_of_subset hSp,Finset.card_pair hab]
  have hh:=Finset.card_le_card hSp
  rw [Finset.card_pair hab] at hh
  omega
 have hIceEq:Q.liveIce v= W.liveIce v:=by
  ext e
  simp only [liveIce,Finset.mem_filter]
  change (e∈W.live \ {a,b}∧IsIce v e)↔ (e∈W.live∧IsIce v e)
  constructor
  ·rintro ⟨he,hi⟩; exact ⟨(Finset.mem_sdiff.mp he).1,hi⟩
  ·rintro ⟨he,hi⟩
   refine ⟨Finset.mem_sdiff.mpr ⟨he,?_⟩,hi⟩
   intro hs
   have hp:=(Finset.mem_filter.mp (hSp hs)).2
   exact not_lt_of_ge hp hi.2
 have hnext:=step.z46
 have hct:Q.z0.card= nextA.card:=by change Q.z0.card+1=_ at hCard; omega
 have ht:Q.z108 v nextA.card:=by
  refine ⟨hPeeb,hIce,hWater,hClean,?_,(hMax 0).trans_lt h.largest_lt,?_⟩
  ·have hh:=h.pebbles_gt; omega
  ·rw [hIceEq]; exact h.ice_nonempty
 exact ⟨X,hX,route,γ,hr,hγ,hs,hQ,
  W.z117 v X {a,b} route γ step i ho hn hv cert,
  ht,hL,hReg,hC,hct,hP,hIceEq,hNil⟩
theorem z15.z886 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card .cleanIce)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {j:ℕ} (hranks:step.ranks= z23 j) :
  step.chosen= i∨∃ Q:z1 Id C,
   Q.z6 v∧Q.z7 v w i nextU∧Q.z15 v nextA.card .cleanIce∧
   Q.z0.card= nextA.card∧Q.registry= W.registry∧Q.live⊆W.live∧
   (Q.z5 v).card+2=(W.z5 v).card∧Q.liveIce v= W.liveIce v:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨X,hX,route,γ,_,_,_,hQ,hQv,ht,hL,hReg,_,hCard,hP,hIce,_⟩:=
  h.z370 W v step i hi he hα ho hn hW hc hv hranks
 exact Or.inr ⟨_,hQ,hQv,ht,hCard,hReg,Finset.sdiff_subset,hP,hIce⟩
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
  (hbranch:(∃ j,step.ranks=z23 j∧
    z41 A.toList (z17 U) (z36 w α) (z23 A.card))) :
  z286.{u} C w i nextA nextU:=by
 classical
 have pack {J:Type u} [LinearOrder J] (Q:z1 J C) (x:J→ ℝ)
   (nextMode:z40) (hQ:Q.z6 x) (hQV:Q.z7 x w i nextU)
   (hQC:Q.z0.card=nextA.card) (hQT:Q.z15 x nextA.card nextMode) :
   z286.{u} C w i nextA nextU:=⟨J,inferInstance,Q,x,nextMode,hQ,hQV,hQC,hQT⟩
 obtain ⟨j,hranks,hp⟩:=hbranch
 ·cases mode with
  | deficitOrigin =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z726 W value step i hi hα ho hn hW hc hv hranks).resolve_left he
   exact (pack Q value .deficitOrigin hQ hQV hQC hQT)
  | cleanOrigin γ =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z713 W value step i hi hα ho hn hW hc hv hranks).resolve_left he
   exact (pack Q value (.cleanOrigin γ) hQ hQV hQC hQT)
  | critical γ =>
   obtain ⟨Q,x,nm,_,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z724 W value step i hi hα ho hn hW hc hv hranks).resolve_left he
   exact (pack Q x nm hQ hQV hQC hQT)
  | cleanIce =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_,_⟩:=
    (h.z886 W value step i hi hα ho hn hW hc hv hranks).resolve_left he
   exact (pack Q value .cleanIce hQ hQV hQC hQT)
  | z59 =>
   obtain ⟨Q,nm,_,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z618 W value step i hi hα ho hn history hp (Or.inl rfl) hW hc hv).resolve_left he
   exact (pack Q value nm hQ hQV hQC hQT)
  | pending =>
   obtain ⟨Q,nm,_,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z618 W value step i hi hα ho hn history hp (Or.inr rfl) hW hc hv).resolve_left he
   exact (pack Q value nm hQ hQV hQC hQT)
  | equalityDeficit =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z634 W value step i hi hα ho hn hW hc hv (Or.inl ⟨j,hranks⟩)).resolve_left he
   exact (pack Q value .equalityDeficit hQ hQV hQC hQT)
  | equalityCleanOrigin γ =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_⟩:=
    (h.z635 W value step i hi hα ho hn hW hc hv (Or.inl ⟨j,hranks⟩)).resolve_left he
   exact (pack Q value (.equalityCleanOrigin γ) hQ hQV hQC hQT)
  | equalityClean =>
   obtain ⟨Q,hQ,hQV,hQT,hQC,_,_,_,_⟩:=
    (h.z633 W value step i hi hα ho hn hW hc hv (Or.inl ⟨j,hranks⟩)).resolve_left he
   exact (pack Q value .equalityClean hQ hQV hQC hQT)
end z1
end MM
end

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H1_R1.H2 := by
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
 obtain ⟨j,hj,hp⟩:=br
 exact ⟨j,hj,pairEq.mp hp⟩

