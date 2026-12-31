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
theorem z405 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z6 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  ((W.z11 v X S route γ).deficits c).length≤(W.deficits c).length:=by
 rw [W.z195 v X S route γ c hc]
 exact z227 _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc))
  (W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 hγ)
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
theorem RegularCore.z33 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.RegularCore v):W.z56 v:=
 fun e he hp => (h.representation e he).mpr hp
omit [LinearOrder Id] in
theorem z296 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):(W.deficits c)≠[]:=by
 intro he
 have hs:=(hW.2 c hc).2
 rw [he,List.sum_nil] at hs
 have hh:=(z71 _).mp hs.symm
 linarith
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
theorem z224 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 value w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2)))
  {j:ℕ} (hj:2*k≤ j):z10 W.live.toList value j < (7 / 27:ℝ):=by
 have hf:=z420 w α i U hk .r2 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,add_zero] at hf
 have hmono:=z300 w i U ho hn
 have h₁:=hmono (show 2*k - 2≤2*k by omega)
 have h₂:=hmono (show 2*k - 1≤2*k by omega)
 have h₃:=hmono hj
 have h₄:=hv j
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
noncomputable def z128:List ℝ→ ℝ
 | [a,b] => max a b
 | _ => 0
theorem z698 (entries:List ℝ)
  (oldValue gain entry:ℝ) (hr:z141 entries oldValue)
  (he:entry∈entries) (hg:entry≤ gain) :
  (z34 entries (oldValue+gain)).length < entries.length:=by
 classical
 let s:=entries.toFinset
 have hs:s.Nonempty:=⟨entry,by simpa [s] using! he⟩
 let a:=s.min' hs
 have ha:a∈entries:=by simpa [s] using! Finset.min'_mem s hs
 have ham:∀ x∈entries,a≤ x:=by
  intro x hx
  exact Finset.min'_le s x (by simpa [s] using! hx)
 exact z853 entries oldValue gain a hr ha ham ((ham entry he).trans hg)
theorem z679 (entries:List ℝ) (oldValue:ℝ)
  (hr:z141 entries oldValue) (hlen:entries.length≤2)
  (hdef:entries.sum≤(1/9:ℝ))
  (hsingle:entries.length≤1→ entries.sum < (2/27:ℝ)) :
  0≤ z128 entries∧
   z128 entries≤ entries.sum∧
   entries.sum - z128 entries < (2/27:ℝ):=by
 cases entries with
 | nil => norm_num [z128]
 | cons a entries =>
  cases entries with
  | nil =>
   have ha:=hr.1 a (by simp)
   have hs:=hsingle (by simp)
   simp only [List.sum_cons,List.sum_nil,add_zero] at hs
   simp only [z128,List.sum_cons,List.sum_nil,add_zero,sub_zero]
   exact ⟨le_rfl,ha.le,hs⟩
  | cons b entries =>
   cases entries with
   | cons c entries => simp only [List.length_cons] at hlen; omega
   | nil =>
    have ha:=hr.1 a (by simp)
    have hb:=hr.1 b (by simp)
    simp only [List.sum_cons,List.sum_nil,add_zero] at hdef ⊢
    change 0≤ max a b∧max a b≤ a+b∧a+b-max a b < 2/27
    have hmaxa:=le_max_left a b
    have hmaxb:=le_max_right a b
    refine ⟨ha.le.trans hmaxa,max_le (by linarith) (by linarith),?_⟩
    linarith
theorem z1592 (entries:List ℝ) (oldValue:ℝ)
  (hr:z141 entries oldValue) (hlen:entries.length≤2) :
  (z34 entries (oldValue+z128 entries)).length≤1:=by
 cases entries with
 | nil =>
  have hh:=z227 [] oldValue 0 hr le_rfl
  simp only [List.length_nil,add_zero] at hh
  simpa only [z128,add_zero] using! hh.trans (show 0≤1 by omega)
 | cons a entries =>
  cases entries with
  | nil =>
   simpa [z128] using! z227 [a] oldValue 0 hr le_rfl
  | cons b entries =>
   cases entries with
   | cons c entries => simp only [List.length_cons] at hlen; omega
   | nil =>
    have hh:=z698 [a,b] oldValue (max a b) a
     hr (by simp) (le_max_left _ _)
    simpa only [z128,List.length_cons,List.length_nil] using! Nat.le_of_lt_succ hh
theorem z1591 (entries:List ℝ) (oldValue loss returned:ℝ)
  (hr:z141 entries oldValue) (hloss:0≤ loss) (hreturn:loss≤ returned) :
  (z34 (z34 entries (oldValue-loss))
   (oldValue-loss+returned)).length≤ entries.length:=by
 let interim:=z34 entries (oldValue-loss)
 have hi:z141 interim (oldValue-loss):=z428 _ _ hr.1
 rcases z468 entries oldValue loss hr hloss with heq | ⟨extra,_,hextra,heq⟩
 ·have hh:=z227 interim (oldValue-loss) returned hi
   (hloss.trans hreturn)
  simpa only [interim,heq] using! hh
 ·have hem:extra∈interim:=by simp [interim,heq]
  have hh:=z698 interim (oldValue-loss) returned extra hi
   hem (hextra.trans hreturn)
  have hlen:interim.length= entries.length+1:=by simp [interim,heq]
  rw [hlen] at hh
  exact Nat.le_of_lt_succ hh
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
theorem z810 (entries:List ℝ) (oldValue loss returned cap:ℝ)
  (hr:z141 entries oldValue) (hloss:0≤ loss) (hlcap:loss < cap)
  (hreturn:0≤ returned) (hcap:∀ e∈entries,e < cap) :
  ∀ e∈z34 (z34 entries (oldValue-loss))
   (oldValue-loss+returned),e < cap:=by
 apply z192 _ _ _ cap (z428 _ _ hr.1) hreturn
 rcases z468 entries oldValue loss hr hloss with heq | ⟨extra,_,hextra,heq⟩
 ·simpa only [heq] using! hcap
 ·rw [heq]
  intro e he
  rcases List.mem_append.mp he with he | he
  ·exact hcap e he
  ·have heq:e= extra:=by simpa using! he
   exact heq ▸ hextra.trans_lt hlcap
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
theorem z55.refl (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  W.z55 W v X:=
 ⟨rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => le_rfl,
  fun _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ _ _ h => h⟩
theorem z55.trans {W Q R:z1 Id C} {v:Id→ ℝ} {X:C}
  (hWQ:W.z55 Q v X) (hQR:Q.z55 R v X) :
  W.z55 R v X where
 z0:=hQR.z0.trans hWQ.z0
 live:=hQR.live.trans hWQ.live
 registry:=hQR.registry.trans hWQ.registry
 values c:=(hQR.values c).trans (hWQ.values c)
 lists c hc:=(hQR.lists c (hWQ.z0 ▸ hc)).trans (hWQ.lists c hc)
 outsideFluid c hc:=(hWQ.outsideFluid c hc).trans (hQR.outsideFluid c hc)
 pebbleCounts c:=(hQR.pebbleCounts c).trans (hWQ.pebbleCounts c)
 nonpebbleLocations e he:=(hQR.nonpebbleLocations e he).trans (hWQ.nonpebbleLocations e he)
 materialized S hs:=hQR.materialized S (hWQ.materialized S hs)
 protection c hc τ hp:=hQR.protection c hc τ (hWQ.protection c hc τ hp)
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
theorem z45.z631 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) {c:C} (hc:c∈W.z0) :
  z26 (W.z3 v c)≤(1/9:ℝ):=by
 by_cases hd:W.z3 v c < 1
 ·have hh:=W.z345 v c (4/9) (h.protection c hc hd)
  rw [z26,max_eq_right (by linarith:0≤1-W.z3 v c)]
  linarith
 ·rw [(z71 _).mpr (le_of_not_gt hd)]
  norm_num
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z90 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):z1 Id C:=
 W.exchange v X Y ∅ {q} (v q-z128 (W.deficits X))
@[simp] theorem z298 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):(W.z90 v X Y q).live= W.live:=rfl
@[simp] theorem z721 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):(W.z90 v X Y q).z0= W.z0:=rfl
theorem z462 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hXY:X≠Y) (hq:q∈W.solids Y) :
  (W.z90 v X Y q).solids X= insert q (W.solids X)∧
   (W.z90 v X Y q).solids Y=(W.solids Y).erase q:=
 ⟨W.z1082 v X Y q hXY hq,
  W.z817 v X Y q hXY hq⟩
theorem z344 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hXY:X≠Y) (hq:q∈W.pebbles v Y) :
  (W.z90 v X Y q).z2 v X= W.z2 v X+1∧
   (W.z90 v X Y q).z2 v Y+1= W.z2 v Y∧
   (∀ c,c≠X→ c≠Y→
    (W.z90 v X Y q).z2 v c= W.z2 v c):=
 W.z1033 v X Y q hXY hq
theorem z371 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hrep:W.z25 v) (hq:q∈W.pebbles v Y) :
  (W.z90 v X Y q).z25 v:=
 W.z668 v X Y q hrep hq
theorem z349 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hW:W.z171 v)
  (hXY:X≠Y) (hq:q∈W.solids Y) :
  let Q:=W.z90 v X Y q
  let δ:=z128 (W.deficits X)
  Q.z3 v X= W.z3 v X+δ∧
   Q.z3 v Y= W.z3 v Y-δ∧
   Q.fluid X= W.fluid X-v q+δ∧Q.fluid Y= W.fluid Y+v q-δ∧
   Q.deficits X= z34 (W.deficits X) (W.z3 v X+δ)∧
   Q.deficits Y= z34 (W.deficits Y) (W.z3 v Y-δ)∧
   Q.registry= W.registry∧
   (∀ c∈W.z0,c≠X→ c≠Y→
    Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
     Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c):=by
 let δ:=z128 (W.deficits X)
 have hqx:=Finset.empty_subset (W.solids X)
 have hqy:=Finset.singleton_subset_iff.mpr hq
 have hx:(W.z90 v X Y q).z3 v X= W.z3 v X+δ:=by
  rw [z90,z254,
   W.z327 v X Y ∅ {q} _ hXY hqx hqy]
  simp only [Finset.sum_empty,Finset.sum_singleton,sub_zero]
  change W.z3 v X+v q-(v q-δ)=_
  ring
 have hy:(W.z90 v X Y q).z3 v Y= W.z3 v Y-δ:=by
  rw [z90,z254,
   W.z262 v X Y ∅ {q} _ hXY hqx hqy]
  simp only [Finset.sum_empty,Finset.sum_singleton,add_zero]
  change W.z3 v Y-v q+(v q-δ)=_
  ring
 refine ⟨hx,hy,?_,?_,?_,?_,W.z215 v X Y ∅ {q} _ hqx hqy,?_⟩
 ·rw [z90,z163,W.z184 X Y ∅ {q} _ hXY]
  ring
 ·rw [z90,z163,W.z164 X Y ∅ {q} _ hXY]
  ring
 ·change z34 (W.deficits X) ((W.z90 v X Y q).z3 v X)=_
  rw [hx]
 ·change z34 (W.deficits Y) ((W.z90 v X Y q).z3 v Y)=_
  rw [hy]
 ·intro c hc hcX hcY
  have hv:=W.z255 v X Y ∅ {q} (v q-δ) c hcX hcY hqx hqy
  exact ⟨W.z153 X Y ∅ {q} (v q-δ) c hcX hcY hqx hqy,
   W.z196 X Y ∅ {q} (v q-δ) c hcX hcY,hv,
   W.z439 v X Y ∅ {q} (v q-δ) c hc hW hv⟩
theorem z581 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.pebbles v Y) (hlen:(W.deficits X).length≤2)
  (hdef:(W.deficits X).sum≤(1/9:ℝ))
  (hsingle:(W.deficits X).length≤1→ (W.deficits X).sum < (2/27:ℝ))
  (hsmall:(∑ e∈W.solids X,v e)+v q < (25/27:ℝ)) :
  let Q:=W.z90 v X Y q
  let δ:=z128 (W.deficits X)
  0≤δ∧(0 < v q-δ)∧Q.z6 v∧
   (25/27:ℝ) < Q.z3 v X∧
   0 < Q.fluid X∧(Q.deficits X).length≤1:=by
 obtain ⟨hqsolid,hqp⟩:=(W.z16 v Y q).mp hq
 have hr:=hW.2 X hX
 obtain ⟨hd0,hdD,hremain⟩:=z679 (W.deficits X)
  (W.z3 v X) hr hlen hdef hsingle
 have hlow:1-(W.deficits X).sum≤ W.z3 v X:=by
  rw [hr.2]
  have hh:=le_max_right (0:ℝ) (1-W.z3 v X)
  change 1-z26 (W.z3 v X)≤_
  unfold z26
  linarith
 have hpositive:0 < v q-z128 (W.deficits X):=by
  change (2/9:ℝ)≤ v q at hqp
  linarith
 have hfund:v q-z128 (W.deficits X) < W.fluid X:=by
  unfold z3 at hlow
  linarith
 have ha:=W.z349 v X Y q hW.2 hXY hqsolid
 refine ⟨hd0,hpositive,?_,?_,?_,?_⟩
 ·exact W.z239 v X Y ∅ {q} _ hW hX hY hXY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hqsolid) hfund.le
   (le_trans (by linarith) (hW.1.z43 Y hY))
 ·rw [ha.1]
  linarith
 ·rw [ha.2.2.1]
  linarith
 ·rw [ha.2.2.2.2.1]
  exact z1592 _ _ hr hlen
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1061 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y:=by
 classical
 by_contra hnone
 have hle:∀ Y∈W.z0,W.z2 v Y≤2:=by
  intro Y hY
  by_cases he:Y= X
  ·simp [he,hX]
  ·by_contra hn
   exact hnone ⟨Y,hY,he,by omega⟩
 have hs:=Finset.sum_le_sum hle
 rw [W.z353 v hW hrep] at hs
 have hs':(W.z5 v).card≤2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hs
 omega
theorem z1062 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2)
  (early:Finset Id) (hE:early⊆W.z5 v)
  (hcard:early.card=2*W.z0.card) (forbidden:C→ Finset Id)
  (hf:∀ Y∈W.z0,(forbidden Y).card≤1) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y∧
   ∃ a∈early,a∈W.pebbles v Y∧a∉forbidden Y:=by
 classical
 obtain ⟨Y₀,hY₀,hne₀,hp₀⟩:=W.z1061 v hW hrep hP X hX
 by_contra hnone
 have hhigh:∀ Y∈W.z0,3≤ W.z2 v Y→
   early ∩ W.pebbles v Y⊆forbidden Y:=by
  intro Y hY hp a ha
  by_contra hna
  have hne:Y≠X:=by intro he; subst Y; omega
  exact hnone ⟨Y,hY,hne,hp,a,(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2,hna⟩
 have hle:∀ Y∈W.z0,(early ∩ W.pebbles v Y).card≤2:=by
  intro Y hY
  by_cases hp:3≤ W.z2 v Y
  ·exact ((Finset.card_le_card (hhigh Y hY hp)).trans (hf Y hY)).trans (by omega)
  ·have hs:=Finset.card_le_card (Finset.inter_subset_right:early ∩ W.pebbles v Y⊆_)
   change (early ∩ W.pebbles v Y).card≤(W.pebbles v Y).card at hs
   unfold z2 at hp
   omega
 have hstrict:(early ∩ W.pebbles v Y₀).card < 2:=by
  have hs:=(Finset.card_le_card (hhigh Y₀ hY₀ hp₀)).trans (hf Y₀ hY₀)
  omega
 have hunion:W.z0.biUnion (fun Y => early ∩ W.pebbles v Y)= early:=by
  rw [← Finset.inter_biUnion,← W.z654 v hW hrep]
  exact Finset.inter_eq_left.mpr hE
 have hsum:(∑ Y∈W.z0,(early ∩ W.pebbles v Y).card)= early.card:=by
  rw [← Finset.card_biUnion]
  ·rw [hunion]
  ·intro Y _ Z _ hYZ
   exact (W.z35 hYZ).mono
    (fun e he => (W.z16 v Y e).mp (Finset.mem_inter.mp he).2 |>.1)
    (fun e he => (W.z16 v Z e).mp (Finset.mem_inter.mp he).2 |>.1)
 have hlt:=Finset.sum_lt_sum hle ⟨Y₀,hY₀,hstrict⟩
 rw [hsum,hcard] at hlt
 have hh:2*W.z0.card < 2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hlt
 omega
omit [DecidableEq C] in
theorem z1063 (W:z1 Id C) (v:Id→ ℝ)
  (hP:2*W.z0.card≤(W.z5 v).card) :
  let early:=((z4 v W.live.toList).take (2*W.z0.card)).toFinset
  early⊆W.z5 v∧early.card=2*W.z0.card:=by
 classical
 dsimp only
 have hc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 constructor
 ·intro e he
  have hem:=List.mem_of_mem_take (List.mem_toFinset.mp he)
  have hel:e∈W.live:=by simpa using! hem
  apply (W.z105 v e).mpr
  exact ⟨hel,(W.z64 v e hel).mpr
   (lt_of_lt_of_le ((List.mem_take_iff_idxOf_lt hem).mp (List.mem_toFinset.mp he)) hP)⟩
 ·rw [List.toFinset_card_of_nodup (z38 v W.live.nodup_toList).take]
  simp only [List.length_take,z85,Finset.length_toList]
  exact Nat.min_eq_left (hP.trans hc)
theorem z58.z415 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (hX:X∈W.z0) (hp:W.z2 v X=2) :
  (W.deficits X).length≤2∧(W.deficits X).sum≤(1/9:ℝ)∧
   ((W.deficits X).length≤1→ (W.deficits X).sum < (2/27:ℝ)):=by
 have hr:=hW.2 X hX
 by_cases hd:W.z3 v X < 1
 ·cases kind with
  | z87 =>
   have hc:=hreg.count X hX hd
   have hv:=W.z345 v X (4/9) (hreg.protection X hX hd)
   have hsum:(W.deficits X).sum=1-W.z3 v X:=by
    rw [hr.2]; exact max_eq_right (by linarith)
   refine ⟨by omega,by linarith,?_⟩
   intro hlen
   cases he:W.deficits X with
   | nil => simp
   | cons a tail =>
    have ht:tail=[]:=by simpa [he] using! hlen
    have ha:=hreg.entry_lt X hX a (by simp [he])
    simpa [he,ht] using! ha
  | z82 =>
   have hv:=hreg.value_gt X hX hd
   have hsum:(W.deficits X).sum=1-W.z3 v X:=by
    rw [hr.2]; exact max_eq_right (by linarith)
   exact ⟨hreg.entries_le X hX hd,by linarith,fun _ => by linarith⟩
  | z59 => exact False.elim (not_lt_of_ge (hreg.clean X hX) hd)
 ·have hz:z26 (W.z3 v X)=0:=
   (z71 _).mpr (le_of_not_gt hd)
  have he:W.deficits X=[]:=(z180 hr.1).mp (hr.2.trans hz)
  simp [he]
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
theorem z497 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (Y:C) (a b:Id) (τ:ℝ)
  (hab:a≠b) (hsolids:W.solids Y={a,b})
  (ha:IsPebble v a) (hb:IsPebble v b)
  (hav:v a≤τ) (hbv:v b≤τ)
  (htotal:2*τ≤ W.z3 v Y):W.z20 v Y τ:=by
 classical
 have has:a∈W.solids Y:=by simp [hsolids]
 obtain ⟨first,hf⟩:=z126 (W.solids Y) v has ha
 have hfmem:first= a∨first= b:=by simpa [hsolids] using! hf.1
 have hsum:(∑ e∈W.solids Y,v e)= v a+v b:=by simp [hsolids,hab]
 have hval:2*τ≤ W.fluid Y+v a+v b:=by
  simpa only [z3,hsum,add_comm,add_left_comm,add_assoc] using! htotal
 have hfval:v first≤τ:=by rcases hfmem with rfl | rfl <;> assumption
 have hfund:τ-v first≤ W.fluid Y:=by
  rcases hfmem with rfl | rfl <;> linarith
 exact ⟨(z372 (W.solids Y) (W.fluid Y) v τ first hf hfval hfund
  (by simpa only [z3,add_comm] using! htotal)).toWhole⟩
theorem z1068 (a b c fluid q loss:ℝ)
  (hab:b≤ a) (hbc:c≤ b)
  (hloss:loss < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-loss≤ fluid) (htotal:1-loss≤ a+b+c+fluid) :
  (4/9:ℝ)≤ a+fluid∧(8/9:ℝ) < a+b+c+fluid:=by
 constructor
 ·by_cases hbc':b+c≤(5/9:ℝ)-loss
  ·linarith
  ·have hbc':(5/9:ℝ)-loss < b+c:=lt_of_not_ge hbc'
   linarith
 ·linarith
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
def z611 (W M:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (e q:Id):Prop:=
 M= W∨∃ Z a,Z∈W.z0∧Z≠X∧Z≠Y∧
  W.z2 v Z=2∧e∈W.pebbles v Z∧a∈W.pebbles v Y∧
  (z4 v W.live.toList).idxOf a < 2*W.z0.card∧
  (∀ p:z98 (W.solids Y) (W.fluid Y) v (4/9),a∉p.isolated)∧
  q= e∧M= W.exchange v Z Y {e} {a} (v a-v e)
theorem z265 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ha:a∈W.solids X) (hcard:(W.solids X).card=3)
  (har:(z4 v W.live.toList).idxOf a=0) :
  ∃ b c,W.solids X={a,b,c}∧
   0 < (z4 v W.live.toList).idxOf b∧
   (z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c:=by
 classical
 have hc:((W.solids X).erase a).card=2:=by rw [Finset.card_erase_of_mem ha,hcard]
 obtain ⟨b,c,hbc,hset⟩:=Finset.card_eq_two.mp hc
 have hb:b∈(W.solids X).erase a:=by simp [hset]
 have hc:c∈(W.solids X).erase a:=by simp [hset]
 have hs:W.solids X={a,b,c}:=by rw [← Finset.insert_erase ha,hset]
 have ham:a∈z4 v W.live.toList:=by simpa using! ((W.z8 X a).mp ha).1
 have hbm:b∈z4 v W.live.toList:=by
  simpa using! ((W.z8 X b).mp (Finset.mem_of_mem_erase hb)).1
 have hcm:c∈z4 v W.live.toList:=by
  simpa using! ((W.z8 X c).mp (Finset.mem_of_mem_erase hc)).1
 have hbr:0 < (z4 v W.live.toList).idxOf b:=by
  by_contra hh
  have heq:=(List.idxOf_inj hbm).mp (show (z4 v W.live.toList).idxOf b=
   (z4 v W.live.toList).idxOf a by omega)
  exact (Finset.mem_erase.mp hb).1 heq
 have hcr:0 < (z4 v W.live.toList).idxOf c:=by
  by_contra hh
  have heq:=(List.idxOf_inj hcm).mp (show (z4 v W.live.toList).idxOf c=
   (z4 v W.live.toList).idxOf a by omega)
  exact (Finset.mem_erase.mp hc).1 heq
 have hrne:(z4 v W.live.toList).idxOf b≠
   (z4 v W.live.toList).idxOf c:=fun hh => hbc ((List.idxOf_inj hbm).mp hh)
 by_cases hlt:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c
 ·exact ⟨b,c,hs,hbr,hlt⟩
 ·refine ⟨c,b,?_,hcr,by omega⟩
  rw [hs]
  ext e
  simp [or_comm]
noncomputable def z50 (ids:List Id) (r:ℕ) (q:Id):Id:=
 if r < ids.idxOf q then (ids[r]?).getD q else q
noncomputable def z127 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id):z1 Id C:=
 if r < ids.idxOf q then
  match ids[r]? with
  | none => W
  | some t => match W.location t with
   | none => W
   | some Y => W.exchange v X Y {q} {t} (v t-v q)
 else W
theorem z652 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hq:q∈W.solids X) (hpq:IsPebble v q)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c)
  (havoid:r < ids.idxOf q→ ∀ e∈W.solids X,e≠q→ ids.idxOf e≠r)
  (hfund:∀ t,ids[r]?= some t→ r < ids.idxOf q→ v t-v q≤ W.fluid X) :
  let Q:=W.z127 v X ids r q
  let t:=z50 ids r q
  Q.z6 v∧W.z55 Q v X∧
   Q.solids X= insert t ((W.solids X).erase q)∧
   t∈W.live∧IsPebble v t∧ids.idxOf t= min r (ids.idxOf q)∧
   v q≤ v t∧Q.fluid X= W.fluid X-(v t-v q):=by
 classical
 have hqLive:=(z8 W X q).mp hq |>.1
 have hqmem:q∈ids:=by rw [hids]; exact (z47 v _ q).mpr (Finset.mem_toList.mpr hqLive)
 by_cases hneed:r < ids.idxOf q
 ·have hr:r < ids.length:=hneed.trans (List.idxOf_lt_length_of_mem hqmem)
  let t:=ids[r]
  have ht:ids[r]?= some t:=List.getElem?_eq_getElem hr
  have htmem:t∈ids:=List.getElem_mem hr
  have htLive:t∈W.live:=by
   rw [hids] at htmem
   exact Finset.mem_toList.mp ((z47 v _ t).mp htmem)
  have htrank:ids.idxOf t= r:=by
   exact (hids ▸ z38 v W.live.nodup_toList).idxOf_getElem r hr
  have htq:t≠q:=by intro he; rw [he] at htrank; omega
  have hv:v q≤ v t:=W.z140 v t q htLive hqLive (by
   rw [← hids,htrank]; exact hneed.le)
  have hpt:IsPebble v t:=hpq.trans hv
  obtain ⟨Y,hYloc⟩:=hwhole t htLive hpt
  have hY:=hW.1.location_mem t htLive Y hYloc
  have htY:t∈W.solids Y:=(z8 W Y t).mpr ⟨htLive,hYloc⟩
  have hXY:X≠Y:=by
   intro he
   have htX:t∈W.solids X:=he ▸ htY
   exact havoid hneed t htX htq htrank
  have hsX:=W.z203 X Y {q} {t} (v t-v q) hXY
   (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr htY)
  obtain ⟨hQ,heffect⟩:=W.z360 v hW hX hY hXY hq htY hpq hpt hv (hfund t ht hneed)
  simp only [z127,z50,if_pos hneed,ht,hYloc,Option.getD_some]
  refine ⟨hQ,heffect,?_,htLive,hpt,?_,hv,?_⟩
  ·simpa only [z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using! hsX
  ·rw [htrank,min_eq_left hneed.le]
  ·exact W.z184 X Y {q} {t} (v t-v q) hXY
 ·simp only [z127,z50,if_neg hneed]
  refine ⟨hW,z55.refl W v X,?_,hqLive,hpq,?_,le_rfl,?_⟩
  ·exact (Finset.insert_erase hq).symm
  ·exact (min_eq_right (Nat.le_of_not_gt hneed)).symm
  ·simp
noncomputable def z74 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z127 v X ids ell b).z127 v X ids t c
noncomputable def z51 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C):z1 Id C:=
 W.z11 v X (W.solids X) (fun _ => Y) (z21 (W.fluid X) Y)
theorem z263 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (hW:W.z6 v) (hX:X∈W.z0)
  (hY:Y∈W.z0) (hXY:X≠Y) :
  let Q:=W.z51 v X Y
  Q.z6 v∧Q.z0= W.z0.erase X∧
   Q.live= W.live \ W.solids X∧Q.registry= W.registry∧
   Q.z0.card+1= W.z0.card∧
   ∀ c∈Q.z0,
    Q.solids c= W.solids c∧
    Q.fluid c= W.fluid c+z21 (W.fluid X) Y c∧
    Q.z3 v c= W.z3 v c+z21 (W.fluid X) Y c∧
    Q.deficits c= z34 (W.deficits c)
     (W.z3 v c+z21 (W.fluid X) Y c)∧
    (Q.deficits c).length≤(W.deficits c).length∧
    ∀ τ,W.z20 v c τ→ Q.z20 v c τ:=by
 classical
 have hsub:W.solids X⊆W.solids X ∪ W.solids Y:=Finset.subset_union_left
 refine ⟨W.z189 v X Y _ hW hX hY hXY hsub,rfl,rfl,
  W.z119 v X _ _ _ (W.z190 _ X (Finset.Subset.refl _)),
  W.z273 v X _ _ _ hX,?_⟩
 intro c hc
 have hc':c∈W.z0.erase X:=hc
 have hcX:c≠X:=(Finset.mem_erase.mp hc').1
 have hd:Disjoint (W.solids c) (W.solids X):=W.z35 hcX
 have hs:(W.z51 v X Y).solids c= W.solids c:=by
  rw [z51,z226,W.z186 X _ _ _ hc']
  simp [Finset.sdiff_eq_self_of_disjoint hd]
 have hf:(W.z51 v X Y).fluid c=
   W.fluid c+z21 (W.fluid X) Y c:=rfl
 have hdelta:W.z160 v X (W.solids X) (fun _ => Y)
   (z21 (W.fluid X) Y) c= z21 (W.fluid X) Y c:=by
  rw [W.z849 v X _ _ _ c (Finset.Subset.refl _) hcX]
  simp
 have hvalue:(W.z51 v X Y).z3 v c=
   W.z3 v c+z21 (W.fluid X) Y c:=by
  rw [z51,W.z307 v X _ _ _ c hc',hdelta]
 have hlist:(W.z51 v X Y).deficits c=
   z34 (W.deficits c) (W.z3 v c+z21 (W.fluid X) Y c):=by
  rw [z51,W.z195 v X _ _ _ c hc',hdelta]
 have hgain:=z202 (W.fluid X) Y c (hW.1.z43 X hX)
 refine ⟨hs,hf,hvalue,hlist,
  W.z405 v X _ _ _ c hW (Finset.Subset.refl _) hc' hgain,?_⟩
 intro τ hp
 obtain ⟨p⟩:=hp
 rw [z20,hs,hf]
 exact ⟨{ p with
  otherFluid:=p.otherFluid+z21 (W.fluid X) Y c
  otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg hgain
  fluid_eq:=by linarith [p.fluid_eq]
  otherValue:=by linarith [p.otherValue] }⟩
theorem z1281 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (h:W.z55 Q v X) (hQ:Q.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y) :
  (Q.z51 v X Y).z3 v Y= W.z3 v Y+Q.fluid X∧
  (Q.z51 v X Y).deficits Y=
   z34 (W.deficits Y) (W.z3 v Y+Q.fluid X)∧
  (Q.z51 v X Y).fluid Y= Q.fluid Y+Q.fluid X∧
  W.fluid Y+Q.fluid X≤(Q.z51 v X Y).fluid Y:=by
 have hX':X∈Q.z0:=h.z0 ▸ hX
 have hY':Y∈Q.z0:=h.z0 ▸ hY
 have hs:=(Q.z263 v X Y hQ hX' hY' hXY).2.2.2.2.2 Y
  (show Y∈Q.z0.erase X from Finset.mem_erase.mpr ⟨hXY.symm,hY'⟩)
 have hv:=hs.2.2.1
 have hl:=hs.2.2.2.1
 have hf:=hs.2.1
 simp only [z21,ite_true] at hv hl hf
 simp only [h.values Y,h.lists Y hY] at hv hl
 refine ⟨hv,hl,hf,?_⟩
 rw [hf]
 have hout:=h.outsideFluid Y hXY.symm
 linarith
theorem z582 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s) :
  let R:=Q.z51 v X Y
  let δ:=z128 (W.deficits X)
  Q.fluid X= W.z3 v X+δ-s∧
   R.z3 v Y= W.z3 v Y+W.z3 v X-s∧
   R.deficits Y= z34
    (z34 (W.deficits Y) (W.z3 v Y-δ))
    (W.z3 v Y-δ+Q.fluid X)∧
   W.fluid Y+v q+W.z3 v X-s≤ R.fluid Y:=by
 have hp:=W.z349 v X Y q hW.2 hXY hq
 have hr:=z1281 (W.z90 v X Y q) Q v X Y
  hI hQ hX hY hXY
 have hf:Q.fluid X= W.z3 v X+z128 (W.deficits X)-s:=by
  rw [hF,hp.1]
 refine ⟨hf,?_,?_,?_⟩
 ·rw [hr.1,hp.2.1,hf]
  ring
 ·rw [hr.2.1,hp.2.2.2.2.2.1,hp.2.1]
 ·have hh:=hr.2.2.2
  rw [hp.2.2.2.1,hf] at hh
  linarith
theorem z1064 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hd:0≤ z128 (W.deficits X))
  (hgain:s < W.z3 v X) :
  let R:=Q.z51 v X Y
  z128 (W.deficits X) < Q.fluid X∧
   W.z3 v Y < R.z3 v Y∧
   (R.deficits Y).length≤(W.deficits Y).length:=by
 have hr:=z582 W Q v X Y q s hW hX hY hXY hq hI hQ hF
 have hret:z128 (W.deficits X) < Q.fluid X:=by
  rw [hr.1]
  linarith
 refine ⟨hret,?_,?_⟩
 ·rw [hr.2.1]
  linarith
 ·rw [hr.2.2.1]
  exact z1591 _ _ _ _ (hW.2 Y hY) hd hret.le
theorem z1065 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hvalue:(8/9:ℝ)≤ W.z3 v X) (hs:s < (25/27:ℝ)) :
  let R:=Q.z51 v X Y
  let B:=max 0 (s-W.z3 v X)
  0≤ B∧B < (1/27:ℝ)∧
   W.z3 v Y-B≤ R.z3 v Y∧
   v q-B≤ R.fluid Y:=by
 have hr:=z582 W Q v X Y q s hW hX hY hXY hq hI hQ hF
 have hb0:=le_max_left (0:ℝ) (s-W.z3 v X)
 have hbb:=le_max_right (0:ℝ) (s-W.z3 v X)
 refine ⟨hb0,max_lt (by norm_num) (by linarith),?_,?_⟩
 ·rw [hr.2.1]
  linarith
 ·have hf0:=hW.1.z43 Y hY
  have hf:=hr.2.2.2
  linarith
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
theorem z728 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a b c:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hsolids:W.solids X={a,b,c})
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrb:0 < (z4 v W.live.toList).idxOf b)
  (hrbc:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c)
  (hell:0 < ell) (hellt:ell < t)
  (hrbell:(z4 v W.live.toList).idxOf b≤ ell)
  (hrct:(z4 v W.live.toList).idxOf c≤ t) :
  (W.z51 v X Y).z7 v w i nextU:=by
 have hmem:∀ e∈({a,b,c}:Finset Id),e∈z4 v W.live.toList:=by
  intro e he
  apply (z47 v _ e).mpr
  apply Finset.mem_toList.mpr
  exact (z8 W X e).mp (hsolids ▸ he) |>.1
 have cert:=z309 (z17 U) (z4 v W.live.toList)
  a b c ell t (z145 U) (z38 v W.live.nodup_toList)
  (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) hra hrb hrbc hell hellt hrbell hrct
 apply W.z117 v X _ _ _ step i ho hn hvalid
 simpa only [hranks,z27,List.mem_toFinset,hsolids] using! cert
noncomputable def z84 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z74 v X ids ell t b c).z51 v X Y
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z55.z680 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) {kind:z125} (hW:W.z6 v) (hQ:Q.z6 v)
  (hreg:W.z58 v kind) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y):(Q.z51 v X Y).z58 v kind:=by
 let R:=Q.z51 v X Y
 have hXQ:X∈Q.z0:=h.z0 ▸ hX
 have hYQ:Y∈Q.z0:=h.z0 ▸ hY
 have hd:=Q.z263 v X Y hQ hXQ hYQ hXY
 have hcore:=hreg.core W v
 have hrep:=Q.z200 v X (Q.solids X) (fun _ => Y)
  (z21 (Q.fluid X) Y) (h.z315 hcore.representation)
 have hcold:∀ c∈R.z0,c∈W.z0:=by
  intro c hc
  exact h.z0 ▸ (Finset.mem_of_mem_erase hc)
 have hcount:∀ c∈R.z0,R.z2 v c= W.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hd.2.2.2.2.2 c hc).1]
  exact h.pebbleCounts c
 have hmin:∀ c∈R.z0,2≤ R.z2 v c:=by
  intro c hc
  rw [hcount c hc]
  exact hcore.min_two c (hcold c hc)
 have hfluid0:=hQ.1.z43 X hXQ
 have hgain:∀ c∈R.z0,W.z3 v c≤ R.z3 v c:=by
  intro c hc
  rw [(hd.2.2.2.2.2 c hc).2.2.1,h.values c]
  exact le_add_of_nonneg_right (z202 _ _ _ hfluid0)
 have hlen:∀ c∈R.z0,(R.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  rw [← h.lists c (hcold c hc)]
  exact (hd.2.2.2.2.2 c hc).2.2.2.2.1
 have hprot:∀ c∈R.z0,W.z20 v c (4/9)→ R.z20 v c (4/9):=by
  intro c hc hp
  exact (hd.2.2.2.2.2 c hc).2.2.2.2.2 (4/9)
   (h.protection c (Finset.mem_erase.mp hc).1 (4/9) hp)
 have hlive:R.live⊆W.live:=by
  intro e he
  exact h.live ▸ (Finset.mem_sdiff.mp he).1
 have hwater:=W.z146 R v v hlive (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact hprot c hc (hreg.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   have hh:=hreg.count c (hcold c hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   change R.z2 v c+(R.deficits c).length≤4
   rw [hcount c hc]
   omega
  ·intro c hc e he
   have hlist:=(hd.2.2.2.2.2 c hc).2.2.2.1
   rw [h.lists c (hcold c hc),h.values c] at hlist
   rw [hlist] at he
   exact z192 _ _ _ _ (hW.2 c (hcold c hc))
    (z202 _ _ _ hfluid0) (hreg.entry_lt c (hcold c hc)) e he
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hcount c hc]
   exact hreg.z242 c (hcold c hc) ((hgain c hc).trans_lt hd)
  ·intro c hc hd
   exact hprot c hc (hreg.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hlen c hc).trans (hreg.entries_le c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hreg.value_gt c (hcold c hc) ((hgain c hc).trans_lt hd)).trans_le (hgain c hc)
 | z59 =>
  exact ⟨⟨hmin,hrep⟩,fun c hc => (hreg.clean c (hcold c hc)).trans (hgain c hc),
   hwater.trans_lt hreg.water_lt⟩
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
noncomputable def z139 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a y:Id):ℝ:=
 W.fluid X-max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))
noncomputable def z101 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id):z1 Id C:=
 W.exchange v X Y {a} {y} (W.z139 v X a y)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
inductive z231 (v:Id→ ℝ) (ids:List Id) (ell t:ℕ) :
  z1 Id C→ z1 Id C→ Prop where
 | unprepared (W:z1 Id C) (X Y:C) (b c:Id) :
   z231 v ids ell t W (W.z84 v X Y ids ell t b c)
 | prepared (W M:z1 Id C) (X Y:C) (e q b c:Id)
   (origin:W.z611 M v X Y e q) :
   z231 v ids ell t W
    ((M.z90 v X Y q).z84 v X Y ids ell t b c)
 | compressed (W R:z1 Id C) (X Y:C) (a y:Id)
   (next:z231 v ids ell t (W.z101 v X Y a y) R) :
   z231 v ids ell t W R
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
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
omit [LinearOrder Id] in
theorem RegularCore.z303 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.RegularCore v):W.z48 v:=by
 intro e he hw
 cases hl:W.location e with
 | none => rfl
 | some c =>
  have hp:=(h.representation e he).mp ⟨c,hl⟩
  unfold IsPebble at hp
  linarith
omit [LinearOrder Id] [DecidableEq C] in
theorem z1442 (W:z1 Id C) (v:Id→ ℝ)
  (hp:W.z56 v):W.z5 v⊆(z37.z66 W).z173 v:=by
 intro e he
 obtain ⟨hel,hpe⟩:=W.z105 v e |>.mp he
 obtain ⟨c,hc⟩:=hp e hel hpe
 have hpos:0 < v e:=lt_of_lt_of_le (by norm_num) hpe
 simp only [z37.z173,Finset.mem_filter,z37.z66]
 exact ⟨⟨hel,by simp [hc]⟩,hpos⟩
theorem RegularCore.z440 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hW:W.z28 v) (hc:W.z0.card= k)
  (hv:W.z7 v w i U) (hr:W.RegularCore v)
  (hfour:∀ c∈W.z0,4≤ W.z2 v c) :
  (z37.z66 W).z102 v w i U k:=by
 classical
 have hP:4*k≤(W.z5 v).card:=by
  have hh:=Finset.sum_le_sum hfour
  rw [W.z353 v hW hr.representation] at hh
  simpa only [Finset.sum_const,smul_eq_mul,hc,mul_comm] using! hh
 exact z37.z881 W v w i U k hW hv
  (hr.z33 W v) (hr.z303 W v) (by omega)
  (hP.trans (Finset.card_le_card (W.z1442 v (hr.z33 W v))))
private theorem z996 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id) :
  (W.z127 v X ids r q).live= W.live:=by
 unfold z127
 split
 ·split
  ·rfl
  ·split <;> rfl
 ·rfl
theorem z231.z199 {W R:z1 Id C} {v:Id→ ℝ}
  {ids:List Id} {ell t:ℕ} (h:z231 v ids ell t W R):R.live⊆W.live:=by
 induction h with
 | unprepared W X Y b c =>
  intro e he
  have hh:=(Finset.mem_sdiff.mp he).1
  simpa only [z74,z996] using! hh
 | prepared W M X Y e q b c horigin =>
  have hlive:M.live= W.live:=by
   rcases horigin with rfl | ⟨Z,a,_hZ,_hZX,_hZY,_hpZ,_he,_ha,_hr,_hi,_hq,rfl⟩ <;> rfl
  intro e he
  have hh:=(Finset.mem_sdiff.mp he).1
  simpa only [z74,z996,z298,hlive] using! hh
 | compressed W R X Y a y _ ih => exact ih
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
theorem z1679 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (τ:ℝ) (ha:a∈W.solids X) (hpa:IsPebble v a)
  (hall:∀ e∈W.solids X,IsPebble v e)
  (hsmall:∀ e∈W.solids X,v e≤(1/3:ℝ))
  (hp:W.z20 v X τ):τ-(1/3:ℝ)≤ W.fluid X:=by
 obtain ⟨p⟩:=hp
 obtain ⟨p,_⟩:=p.canonical ha hpa
 have hempty:p.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact p.nonpebbles_not_pebble e he (hall e (p.nonpebbles_subset he))
 have hv:=p.isolatedValue
 rw [hempty,Finset.sum_empty,add_zero] at hv
 have hf:=hsmall p.first p.first_rank.1
 linarith [p.fluid_eq,p.otherFluid_nonneg]
private theorem z1112 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a b c:Id) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hs:W.solids X={a,b,c}) :
  W.z3 v X= W.fluid X+v a+v b+v c:=by
 simp [z3,hs,hab,hac,hbc,add_assoc]
private theorem z1682 (a b c d:Id) (hab:a≠b) (hbc:b≠c) :
  insert d (({a,b,c}:Finset Id).erase b)={a,d,c}:=by
 ext e
 simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
 aesop
private theorem z1681 (a b c d:Id) (hac:a≠c) (hbc:b≠c) :
  insert d (({a,b,c}:Finset Id).erase c)={a,b,d}:=by
 ext e
 simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
 aesop
theorem z318 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (a b c:Id) (ell t:ℕ)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hsolids:W.solids X={a,b,c})
  (ha:IsPebble v a) (hb:IsPebble v b) (hc:IsPebble v c)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b)
  (hrbc:ids.idxOf b < ids.idxOf c) (hell:0 < ell) (hellt:ell < t)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ Y,W.location e= some Y)
  (hsmall:∀ e∈W.live,v e≤(1/3:ℝ))
  (hlate:z29 ids v t < (7/27:ℝ))
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hfund:((25/27:ℝ) < W.z3 v X∧v c < (7/27:ℝ))∨
   1≤ W.z3 v X∨
   ((25/27:ℝ) < W.z3 v X∧W.z20 v X τ)) :
  let Q:=W.z74 v X ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  Q.z6 v∧W.z55 Q v X∧
   Q.solids X={a,b',c'}∧
   b'∈W.live∧c'∈W.live∧IsPebble v b'∧IsPebble v c'∧
   ids.idxOf b'= min ell (ids.idxOf b)∧
   ids.idxOf c'= min t (ids.idxOf c)∧
   0 < ids.idxOf b'∧ids.idxOf b' < ids.idxOf c'∧
   Q.fluid X= W.z3 v X-(v a+v b'+v c')∧
   (t < ids.idxOf c→ v a+v b'+v c' < (25/27:ℝ))∧
   (v c < (7/27:ℝ)→ v a+v b'+v c' < (25/27:ℝ)):=by
 classical
 have hab:a≠b:=by intro h; rw [← h,hra] at hrb; omega
 have hbc:b≠c:=by intro h; rw [h] at hrbc; omega
 have hac:a≠c:=by intro h; rw [← h,hra] at hrbc; omega
 have haX:a∈W.solids X:=by simp [hsolids]
 have hbX:b∈W.solids X:=by simp [hsolids]
 have hcX:c∈W.solids X:=by simp [hsolids]
 have haL:=(z8 W X a).mp haX |>.1
 have hbL:=(z8 W X b).mp hbX |>.1
 have hcL:=(z8 W X c).mp hcX |>.1
 have hva:=hsmall a haL
 have hvb:=hsmall b hbL
 have hvc:=hsmall c hcL
 have hmass:=z1112 W v X a b c hab hac hbc hsolids
 have havoidb:ell < ids.idxOf b→ ∀ e∈W.solids X,e≠b→ ids.idxOf e≠ell:=by
  intro hneed e he hne
  have he:e= a∨e= b∨e= c:=by simpa [hsolids] using! he
  rcases he with rfl | rfl | rfl
  ·omega
  ·contradiction
  ·intro hh
   omega
 have hfundb:∀ u,ids[ell]?= some u→ ell < ids.idxOf b→ v u-v b≤ W.fluid X:=by
  intro u hu hneed
  have huL:u∈W.live:=by
   have huM:=List.mem_of_getElem? hu
   rw [hids] at huM
   exact Finset.mem_toList.mp ((z47 v _ u).mp huM)
  have hvu:=hsmall u huL
  rcases hfund with hprep | hclean | hdef
  ·linarith [hprep.1,hprep.2]
  ·linarith
  ·have hall:∀ e∈W.solids X,IsPebble v e:=by
    intro e he
    simp only [hsolids,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
   have hf:=W.z1679 v X a τ haX ha hall
    (fun e he => hsmall e ((z8 W X e).mp he).1) hdef.2
   have hpb:(2/9:ℝ)≤ v b:=hb
   linarith
 let Q₁:=W.z127 v X ids ell b
 let b':=z50 ids ell b
 obtain ⟨hQ₁,he₁,hs₁,hb'L,hpb',hrb',hvbb',hf₁⟩:=
  W.z652 v X ids ell b hids hW hX hbX hb hwhole havoidb hfundb
 have hbrank:0 < ids.idxOf b':=by dsimp [b']; rw [hrb']; omega
 have hbcrank:ids.idxOf b' < ids.idxOf c:=by dsimp [b']; rw [hrb']; omega
 have hab':a≠b':=by intro h; rw [← h,hra] at hbrank; omega
 have hb'c:b'≠c:=by intro h; rw [h] at hbcrank; omega
 have hs₁':Q₁.solids X={a,b',c}:=by
  dsimp [Q₁]
  rw [hs₁,hsolids]
  exact z1682 a b c b' hab hbc
 have hb'small:v b'≤(1/3:ℝ):=hsmall b' hb'L
 have hQ₁mass:=z1112 Q₁ v X a b' c hab' hac hb'c hs₁'
 have hQ₁value:Q₁.z3 v X= W.z3 v X:=he₁.values X
 have hQ₁ids:ids= z4 v Q₁.live.toList:=by rw [he₁.live]; exact hids
 have hQ₁X:X∈Q₁.z0:=by rw [he₁.z0]; exact hX
 have hcX₁:c∈Q₁.solids X:=by simp [hs₁']
 have hwhole₁:∀ e∈Q₁.live,IsPebble v e→ ∃ Y,Q₁.location e= some Y:=by
  intro e he hp
  have heW:e∈W.live:=he₁.live ▸ he
  obtain ⟨Y,hY⟩:=hwhole e heW hp
  have hm:W.z49 {e}:=by
   intro q hq
   have heq:q= e:=Finset.mem_singleton.mp hq
   subst q
   exact ⟨heW,Y,hY⟩
  exact (he₁.materialized {e} hm e (by simp)).2
 have havoidc:t < ids.idxOf c→ ∀ e∈Q₁.solids X,e≠c→ ids.idxOf e≠t:=by
  intro _ e he hne
  have he:e= a∨e= b'∨e= c:=by simpa [hs₁'] using! he
  rcases he with rfl | rfl | rfl
  ·omega
  ·have hh:ids.idxOf b'≤ ell:=by dsimp [b']; rw [hrb']; exact min_le_left _ _
   omega
  ·contradiction
 have hfundc:∀ u,ids[t]?= some u→ t < ids.idxOf c→ v u-v c≤ Q₁.fluid X:=by
  intro u hu _
  have hvu:v u < (7/27:ℝ):=by rwa [identityValueAt_of_getElem?_eq_some hu] at hlate
  rcases hfund with hprep | hclean | hdef
  ·linarith [hprep.1]
  ·linarith
  ·linarith [hdef.1]
 obtain ⟨hQ,he₂,hs₂,hc'L,hpc',hrc',hvcc',hf₂⟩:=
  Q₁.z652 v X ids t c hQ₁ids hQ₁ hQ₁X hcX₁ hc hwhole₁ havoidc hfundc
 let c':=z50 ids t c
 have hc'L':c'∈W.live:=he₁.live ▸ hc'L
 have hb'c'rank:ids.idxOf b' < ids.idxOf c':=by
  dsimp [c']; rw [hrc']
  have hh:ids.idxOf b'≤ ell:=by dsimp [b']; rw [hrb']; exact min_le_left _ _
  omega
 have hs₂':(W.z74 v X ids ell t b c).solids X={a,b',c'}:=by
  change (Q₁.z127 v X ids t c).solids X=_
  rw [hs₂,hs₁']
  exact z1681 a b' c c' hac hb'c
 have hlast:t < ids.idxOf c→ v c' < (7/27:ℝ):=by
  intro hn
  have hcM:c∈ids:=by rw [hids]; exact (z47 v _ c).mpr (Finset.mem_toList.mpr hcL)
  have htlen:t < ids.length:=hn.trans (List.idxOf_lt_length_of_mem hcM)
  have hu:=List.getElem?_eq_getElem htlen
  have hval:v ids[t] < (7/27:ℝ):=by rwa [identityValueAt_of_getElem?_eq_some hu] at hlate
  simpa only [c',z50,if_pos hn,hu,Option.getD_some] using! hval
 refine ⟨hQ,he₁.trans he₂,hs₂',hb'L,hc'L',hpb',hpc',hrb',hrc',
  hbrank,hb'c'rank,?_,?_,?_⟩
 ·change (Q₁.z127 v X ids t c).fluid X=_
  rw [hf₂]
  change Q₁.fluid X-(v c'-v c)=_
  linarith
 ·intro hn
  linarith [hlast hn]
 ·intro hvc'
  by_cases hn:t < ids.idxOf c
  ·linarith [hlast hn]
  ·have he:c'= c:=by simp [c',z50,hn]
   change v a+v b'+v c' < (25/27:ℝ)
   rw [he]
   linarith
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z352 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (ids:List Id)
  (a b c:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hsolids:W.solids X={a,b,c})
  (ha:IsPebble v a) (hb:IsPebble v b) (hc:IsPebble v c)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b)
  (hrbc:ids.idxOf b < ids.idxOf c) (hell:0 < ell) (hellt:ell < t)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ Z,W.location e= some Z)
  (hsmall:∀ e∈W.live,v e≤(1/3:ℝ))
  (hlate:z29 ids v t < (7/27:ℝ)) (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hfund:((25/27:ℝ) < W.z3 v X∧v c < (7/27:ℝ))∨
   1≤ W.z3 v X∨
   ((25/27:ℝ) < W.z3 v X∧W.z20 v X τ)) :
  let R:=W.z74 v X ids ell t b c
  let Q:=W.z84 v X Y ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  Q.z6 v∧Q.z7 v w i nextU∧
   Q.z0= W.z0.erase X∧
   Q.live= W.live \ {a,b',c'}∧Q.registry= W.registry∧
   Q.z0.card+1= W.z0.card∧
   R.fluid X= W.z3 v X-(v a+v b'+v c')∧
   ∀ Z∈Q.z0,
    Q.solids Z= R.solids Z∧
    Q.z2 v Z= W.z2 v Z∧
    Q.fluid Z= R.fluid Z+z21 (R.fluid X) Y Z∧
    W.fluid Z≤ R.fluid Z∧
    Q.z3 v Z= W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z= z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)∧
    (Q.deficits Z).length≤(W.deficits Z).length∧
    ∀ τ,W.z20 v Z τ→ Q.z20 v Z τ:=by
 obtain ⟨hR,he,hs,hb'L,hc'L,hpb',hpc',hrb',hrc',hb'pos,hb'c',hf,_,_⟩:=
  W.z318 v X ids a b c ell t hids hW hX hsolids ha hb hc
   hra hrb hrbc hell hellt hwhole hsmall hlate τ hτ hfund
 let R:=W.z74 v X ids ell t b c
 have hRX:X∈R.z0:=he.z0 ▸ hX
 have hRY:Y∈R.z0:=he.z0 ▸ hY
 obtain ⟨hQ,hcontainers,hlive,hregistry,hcard,hsurv⟩:=
  R.z263 v X Y hR hRX hRY hXY
 have hRvalid:R.z7 v w i U:=by
  intro r
  rw [he.live]
  exact hvalid r
 have hRids:z4 v R.live.toList= ids:=by rw [he.live,← hids]
 have hQvalid:=R.z728 v X Y a
  (z50 ids ell b) (z50 ids t c) ell t
  step hranks i ho hn hRvalid hs (by rwa [hRids]) (by rwa [hRids])
  (by rwa [hRids]) hell hellt
  (by rw [hRids,hrb']; exact min_le_left _ _)
  (by rw [hRids,hrc']; exact min_le_left _ _)
 refine ⟨hQ,hQvalid,hcontainers.trans (congrArg (fun S => S.erase X) he.z0),
  ?_,hregistry.trans he.registry,?_,hf,?_⟩
 ·change (R.z51 v X Y).live=_
  rw [hlive,he.live,hs]
 ·change (R.z51 v X Y).z0.card+1=_
  rw [hcard,he.z0]
 ·intro Z hZ
  have hz:=hsurv Z hZ
  have hZW:Z∈W.z0:=by
   have hZR:=Finset.mem_of_mem_erase (hcontainers ▸ hZ)
   exact he.z0 ▸ hZR
  have hZX:Z≠X:=(Finset.mem_erase.mp (hcontainers ▸ hZ)).1
  have hpeb:(R.z51 v X Y).z2 v Z= W.z2 v Z:=by
   unfold z2 pebbles
   rw [hz.1]
   exact he.pebbleCounts Z
  refine ⟨hz.1,hpeb,hz.2.1,he.outsideFluid Z hZX,?_,?_,?_,?_⟩
  ·exact hz.2.2.1.trans (congrArg (fun z => z+z21 (R.fluid X) Y Z) (he.values Z))
  ·change (R.z51 v X Y).deficits Z=_
   rw [hz.2.2.2.1,he.lists Z hZW,he.values Z]
  ·rw [← he.lists Z hZW]
   exact hz.2.2.2.2.1
  ·intro τ hp
   exact hz.2.2.2.2.2 τ (he.protection Z hZX τ hp)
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
theorem z55.z1663 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hQ:Q.z6 v) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) (τ:ℝ) :
  ∀ c∈(Q.z51 v X Y).z0,
   W.z20 v c τ→ (Q.z51 v X Y).z20 v c τ:=by
 have hd:=Q.z263 v X Y hQ (h.z0 ▸ hX) (h.z0 ▸ hY) hXY
 intro c hc hp
 exact (hd.2.2.2.2.2 c hc).2.2.2.2.2 τ (h.protection c (Finset.mem_erase.mp hc).1 τ hp)
theorem z55.z1099 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hW:W.z6 v) (hQ:Q.z6 v)
  (hn:W.z78 v) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y):(Q.z51 v X Y).z78 v:=by
 let R:=Q.z51 v X Y
 have hd:=Q.z263 v X Y hQ (h.z0 ▸ hX) (h.z0 ▸ hY) hXY
 have hcold:∀ c∈R.z0,c∈W.z0:=fun c hc => h.z0 ▸ Finset.mem_of_mem_erase hc
 have hcount:∀ c∈R.z0,R.z2 v c= W.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hd.2.2.2.2.2 c hc).1]
  exact h.pebbleCounts c
 have hf:=hQ.1.z43 X (h.z0 ▸ hX)
 have hgain:∀ c∈R.z0,W.z3 v c≤ R.z3 v c:=by
  intro c hc
  rw [(hd.2.2.2.2.2 c hc).2.2.1,h.values c]
  exact le_add_of_nonneg_right (z202 _ _ _ hf)
 refine ⟨?_,?_,?_,?_⟩
 ·intro c hc
  rw [hcount c hc]
  exact hn.min_two c (hcold c hc)
 ·intro c hc hdef
  have hcap:=hn.capacity c (hcold c hc) ((hgain c hc).trans_lt hdef)
  have hlen:=(hd.2.2.2.2.2 c hc).2.2.2.2.1
  rw [h.lists c (hcold c hc)] at hlen
  rw [hcount c hc]
  omega
 ·intro c hc e he
  have hl:=(hd.2.2.2.2.2 c hc).2.2.2.1
  rw [h.lists c (hcold c hc),h.values c] at hl
  rw [hl] at he
  exact z192 _ _ _ _ (hW.2 c (hcold c hc))
   (z202 _ _ _ hf) (hn.entry_lt c (hcold c hc)) e he
 ·intro c hc hp
  have hpW:W.z2 v c=3:=(hcount c hc).symm.trans hp
  exact (max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)).trans (hn.three_deficit c (hcold c hc) hpW)
theorem z55.z302 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hQ:Q.z6 v) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y) {k:ℕ} (hc:W.z0.card= k)
  (hP:2*k < (W.z5 v).card) (hpX:W.z2 v X=3) :
  let R:=Q.z51 v X Y
  R.z6 v∧R.z0.card= k-1∧
   (R.z5 v).card+3=(W.z5 v).card∧
   2*(k-1)≤(R.z5 v).card:=by
 classical
 let R:=Q.z51 v X Y
 obtain ⟨hR,hRc,hRl,_,hRk,_⟩:=Q.z263 v X Y hQ
  (h.z0 ▸ hX) (h.z0 ▸ hY) hXY
 have hpc:(R.z5 v).card+3=(W.z5 v).card:=by
  have hl:=Q.z246 R v (Q.solids X) hRl
  have hi:Q.solids X ∩ Q.z5 v= Q.pebbles v X:=by
   ext e
   simp only [Finset.mem_inter,z5,Finset.mem_filter,z16]
   constructor
   ·exact fun hh => ⟨hh.1,hh.2.2⟩
   ·exact fun hh => ⟨hh.1,((Q.z8 X e).mp hh.1).1,hh.2⟩
  have hPX:(Q.pebbles v X).card=3:=(h.pebbleCounts X).trans hpX
  have hPs:Q.z5 v= W.z5 v:=by simp only [z5,h.live]
  rw [hl,Finset.card_sdiff,hi,hPX,hPs]
  have hsub:(Q.pebbles v X).card≤(Q.z5 v).card:=Finset.card_le_card (by
   intro e he
   obtain ⟨hes,hep⟩:=(Q.z16 v X e).mp he
   exact (Q.z105 v e).mpr ⟨((Q.z8 X e).mp hes).1,hep⟩)
  rw [hPX,hPs] at hsub
  omega
 have hk0:0<k:=by rw [← hc]; exact Finset.card_pos.mpr ⟨X,hX⟩
 rw [h.z0,hc] at hRk
 refine ⟨hR,by omega,hpc,?_⟩
 change 2*(k-1)≤(R.z5 v).card
 omega
private theorem z768 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X) (Y:C) (hQ:Q.z6 v) :
  z10 (Q.z51 v X Y).live.toList v 0≤
   z10 W.live.toList v 0:=by
 change z10 (Q.live \ Q.solids X).toList v 0≤_
 rw [z89]
 exact (z91 Q.live.toList v (fun e => !decide (e∈Q.solids X))
  (fun e he => hQ.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_eq (by rw [h.live])
theorem z55.z1095 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hW:W.z6 v) (hQ:Q.z6 v)
  {k:ℕ} (hD:W.z45 v k) (hc:W.z0.card= k)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=3) :
  (Q.z51 v X Y).z149 v (k-1):=by
 let R:=Q.z51 v X Y
 have hnum:=h.z1099 Y hW hQ hD.numerical hX hY hXY
 have hreg:=h.z680 Y hW hQ (kind:=.z87) (hD.z87 W v) hX hY hXY
 have hcounts:=h.z302 Y hQ hX hY hXY hc hD.pebbles_gt hpX
 have hrep:=hreg.toRegularCore.representation
 have hw:R.z18 v < (1/27:ℝ):=(W.z146 R v v
  (by intro e he; exact h.live ▸ (Finset.mem_sdiff.mp he).1)
  (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt hD.water_lt
 have hmax:=(z768 h Y hQ).trans_lt hD.largest_lt
 by_cases hgt:2*(k-1)<(R.z5 v).card
 ·exact Or.inl ⟨hrep,hgt,hnum,hw,hreg.protection,hmax⟩
 ·have heq:(R.z5 v).card=2*(k-1):=by
   have hle:2*(k-1)≤(R.z5 v).card:=hcounts.2.2.2
   omega
  have htwo:=R.z172 v hcounts.1.1 hrep
   (by rw [hcounts.2.1]; exact heq) hnum.min_two
  exact Or.inr ⟨heq,htwo,hrep,hnum,hw,hreg.protection,hmax⟩
theorem z55.z1096 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hW:W.z6 v) (hQ:Q.z6 v)
  {k:ℕ} {γ:ℝ} (hD:W.z32 v k γ) (hc:W.z0.card= k)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=3) (a:Id) (ha:a∈Q.solids X)
  (har:(z4 v W.live.toList).idxOf a=0) :
  (Q.z51 v X Y).z150 v (k-1) γ:=by
 let R:=Q.z51 v X Y
 have hd:=Q.z263 v X Y hQ (h.z0 ▸ hX) (h.z0 ▸ hY) hXY
 have hnum:=h.z1099 Y hW hQ hD.numerical hX hY hXY
 have hreg:=h.z680 Y hW hQ (kind:=.z82) (hD.z82 W v hW) hX hY hXY
 have hcounts:=h.z302 Y hQ hX hY hXY hc hD.pebbles_gt hpX
 have hrep:=hreg.toRegularCore.representation
 have hcold:∀ c∈R.z0,c∈W.z0:=fun c hc => h.z0 ▸ Finset.mem_of_mem_erase hc
 have hgain:∀ c∈R.z0,W.z3 v c≤ R.z3 v c:=by
  intro c hc
  rw [(hd.2.2.2.2.2 c hc).2.2.1,h.values c]
  exact le_add_of_nonneg_right (z202 _ _ _ (hQ.1.z43 X (h.z0 ▸ hX)))
 have hcount:∀ c∈R.z0,R.z2 v c=W.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hd.2.2.2.2.2 c hc).1]
  exact h.pebbleCounts c
 have hprot:∀ c∈R.z0,R.z3 v c<1→ R.z20 v c (z42 γ):=by
  intro c hc hd
  exact h.z1663 Y hQ hX hY hXY _ c hc
   (hD.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
 have htwo:∀ c∈R.z0,R.z2 v c=2→ z26 (R.z3 v c)≤(1/18:ℝ):=by
  intro c hc hp
  exact (max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)).trans
   (hD.two_deficit c (hcold c hc) ((hcount c hc).symm.trans hp))
 have hthree:∀ c∈R.z0,R.z2 v c=3→ z26 (R.z3 v c)≤ z187 γ:=by
  intro c hc hp
  exact (max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)).trans
   (hD.three_deficit c (hcold c hc) ((hcount c hc).symm.trans hp))
 have hmax:=(z768 h Y hQ).trans_lt hD.largest_lt
 have hsub:R.live⊆W.live:=by intro e he; exact h.live ▸ (Finset.mem_sdiff.mp he).1
 have hw:R.z18 v < (4/27:ℝ):=(W.z146 R v v hsub
  (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt hD.water_lt
 by_cases hgt:2*(k-1)<(R.z5 v).card
 ·have hk0:0<k:=by rw [← hc]; exact Finset.card_pos.mpr ⟨X,hX⟩
  have hfront:=hD.frontier.z210 W R v v (by linarith [hD.gamma_ge]) hsub
   (fun _ _ => le_rfl) (z197 _ _ _)
   ⟨a,h.live ▸ ((Q.z8 X a).mp ha).1,by simp [R,z51,z11,z115,ha],by omega⟩
  exact Or.inl ⟨hD.gamma_ge,hrep,hgt,hnum,hw,hprot,hmax,htwo,hthree,hfront⟩
 ·have heq:(R.z5 v).card=2*(k-1):=by
   have hle:2*(k-1)≤(R.z5 v).card:=hcounts.2.2.2
   omega
  have htwoCount:=R.z172 v hcounts.1.1 hrep
   (by rw [hcounts.2.1]; exact heq) hnum.min_two
  exact Or.inr ⟨hD.gamma_ge,heq,htwoCount,hrep,hnum,hw,hprot,hmax,htwo,hthree⟩
theorem z55.z829 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) (hW:W.z6 v) (hQ:Q.z6 v)
  {k:ℕ} (hF:W.z62 v k) (hc:W.z0.card= k)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=3) :
  (Q.z51 v X Y).z207 v (k-1):=by
 let R:=Q.z51 v X Y
 have hreg:=h.z680 Y hW hQ (kind:=.z59) (hF.z59 W v) hX hY hXY
 have hcounts:=h.z302 Y hQ hX hY hXY hc hF.pebbles_gt hpX
 have hrep:=hreg.toRegularCore.representation
 have hmax:=(z768 h Y hQ).trans_lt hF.largest_lt
 by_cases hgt:2*(k-1)<(R.z5 v).card
 ·exact Or.inl ⟨hrep,hreg.clean,hgt,hreg.toRegularCore.min_two,hmax,hreg.water_lt⟩
 ·have heq:(R.z5 v).card=2*(k-1):=by
   have hle:2*(k-1)≤(R.z5 v).card:=hcounts.2.2.2
   omega
  have htwo:=R.z172 v hcounts.1.1 hrep
   (by rw [hcounts.2.1]; exact heq) hreg.toRegularCore.min_two
  exact Or.inr ⟨heq,htwo,hrep,hreg.clean,by linarith,hreg.water_lt⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z842 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hrep:W.z25 v)
  (hv:W.z7 v w i U) (hk:1<W.z0.card)
  (hX:X∈W.z0) (ha:a∈W.solids X) (hpX:W.z2 v X=3)
  (har:(z4 v W.live.toList).idxOf a=0) (haSmall:v a≤(1/3:ℝ))
  (hell:0<ell) (hellt:ell<t) (ht:2*W.z0.card≤t)
  (hf:¬z36 w α i (z22 (z17 U) (z12 W.z0.card .r2)))
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hanchor:1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X τ)) :
  ∃ Y∈W.z0,∃ b c,
   let ids:=z4 v W.live.toList
   let M:=W.z74 v X ids ell t b c
   let Q:=W.z84 v X Y ids ell t b c
   X≠Y∧M.z6 v∧W.z55 M v X∧a∈M.solids X∧
   Q.z6 v∧Q.z7 v w i nextU∧
   Q.z0=W.z0.erase X∧
   Q.live=W.live\{a,z50 ids ell b,z50 ids t c}∧
   Q.registry=W.registry∧Q.z0.card+1=W.z0.card:=by
 classical
 let ids:=z4 v W.live.toList
 have hcard:(W.solids X).card=3:=by rw [← W.z65 v hrep]; exact hpX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=W.z265 v X a ha hcard har
 have haL:=(W.z8 X a).mp ha |>.1
 have hpa:=(hrep a haL).mp ⟨X,(W.z8 X a).mp ha |>.2⟩
 have hpb:IsPebble v b:=by
  have hb:b∈W.solids X:=by simp [hs]
  have hl:=(W.z8 X b).mp hb
  exact (hrep b hl.1).mp ⟨X,hl.2⟩
 have hpc:IsPebble v c:=by
  have hc:c∈W.solids X:=by simp [hs]
  have hl:=(W.z8 X c).mp hc
  exact (hrep c hl.1).mp ⟨X,hl.2⟩
 have hwhole:∀ e∈W.live,IsPebble v e→ ∃Z,W.location e=some Z:=fun e he hp => (hrep e he).mpr hp
 have hsmall:∀e∈W.live,v e≤(1/3:ℝ):=by
  intro e he
  exact (W.z140 v a e haL he (by rw [har]; omega)).trans haSmall
 have hlate:z29 ids v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf ht
 have hfund:((25/27:ℝ)<W.z3 v X∧v c<(7/27:ℝ))∨
   1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X τ):=Or.inr hanchor
 obtain ⟨Y,hY,hYX⟩:=Finset.exists_mem_ne hk X
 obtain ⟨hM,he,hsolM,_⟩:=W.z318 v X ids a b c ell t rfl hW hX hs
  hpa hpb hpc har hbr hbcr hell hellt hwhole hsmall hlate τ hτ hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,hQk,_⟩:=W.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hW hX hY hYX.symm hs hpa hpb hpc har hbr hbcr
  hell hellt hwhole hsmall hlate τ hτ hfund
 exact ⟨Y,hY,b,c,hYX.symm,hM,he,by rw [hsolM]; exact Finset.mem_insert_self _ _,hQ,hQv,hQc,hQl,hQr,hQk⟩
theorem z45.z427 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.solids X) (hpX:W.z2 v X=3)
  (har:(z4 v W.live.toList).idxOf a=0) (haSmall:v a≤(1/3:ℝ))
  (hell:0<ell) (hellt:ell<t) (ht:2*A.card≤t)
  (hf:¬z36 w α i (z22 (z17 U) (z12 A.card .r2))) :
  ∃Y∈W.z0,∃b c,
   let Q:=W.z84 v X Y (z4 v W.live.toList) ell t b c
   Q.z6 v∧Q.z7 v w i nextU∧Q.z149 v nextA.card∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧Q.registry=W.registry:=by
 have hanchor:1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X (4/9)):=by
  by_cases hc:1≤W.z3 v X
  ·exact Or.inl hc
  ·have hd:=hD.numerical.three_deficit X hX hpX
   have hl:1-W.z3 v X≤z26 (W.z3 v X):=le_max_right _ _
   exact Or.inr ⟨by linarith,hD.protection X hX (lt_of_not_ge hc)⟩
 obtain ⟨Y,hY,b,c,hXY,hM,he,_,hQ,hQv,hQc,_hQl,hQr,_⟩:=W.z842 v
  step X a ell t hranks i hα ho hn hW hD.representation hv (by omega) hX ha hpX har haSmall
  hell hellt (by omega) (by simpa only [hcard] using! hf) (4/9) le_rfl hanchor
 have hm:=he.z1095 Y hW hM hD hcard hX hY hXY hpX
 have hc:=he.z302 Y hM hX hY hXY hcard hD.pebbles_gt hpX
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨Y,hY,b,c,hQ,hQv,?_,hQc,?_,hc.2.2.1,hQr⟩
 ·simpa only [hnext] using! hm
 ·simpa only [hnext] using! hc.2.1
theorem z32.z427 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.solids X) (hpX:W.z2 v X=3)
  (har:(z4 v W.live.toList).idxOf a=0) (haSmall:v a≤(1/3:ℝ))
  (hell:0<ell) (hellt:ell<t) (ht:2*A.card≤t)
  (hf:¬z36 w α i (z22 (z17 U) (z12 A.card .r2))) :
  ∃Y∈W.z0,∃b c,
   let Q:=W.z84 v X Y (z4 v W.live.toList) ell t b c
   Q.z6 v∧Q.z7 v w i nextU∧Q.z150 v nextA.card γ∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧Q.registry=W.registry:=by
 have hanchor:1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X (z42 γ)):=by
  by_cases hc:1≤W.z3 v X
  ·exact Or.inl hc
  ·have hd:=hD.numerical.three_deficit X hX hpX
   have hl:1-W.z3 v X≤z26 (W.z3 v X):=le_max_right _ _
   exact Or.inr ⟨by linarith,hD.protection X hX (lt_of_not_ge hc)⟩
 obtain ⟨Y,hY,b,c,hXY,hM,he,haM,hQ,hQv,hQc,_hQl,hQr,_⟩:=W.z842 v
  step X a ell t hranks i hα ho hn hW hD.representation hv (by omega) hX ha hpX har haSmall
  hell hellt (by omega) (by simpa only [hcard] using! hf) (z42 γ) (z107 γ hD.gamma_ge).1 hanchor
 have hm:=he.z1096 Y hW hM hD hcard hX hY hXY hpX a haM har
 have hc:=he.z302 Y hM hX hY hXY hcard hD.pebbles_gt hpX
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨Y,hY,b,c,hQ,hQv,?_,hQc,?_,hc.2.2.1,hQr⟩
 ·simpa only [hnext] using! hm
 ·simpa only [hnext] using! hc.2.1
theorem z62.z427 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (X:C) (a:Id) (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z62 v A.card)
  (hv:W.z7 v w i U) (hcard:W.z0.card=A.card) (hk:1<A.card)
  (hX:X∈W.z0) (ha:a∈W.solids X) (hpX:W.z2 v X=3)
  (har:(z4 v W.live.toList).idxOf a=0) (haSmall:v a≤(1/3:ℝ))
  (hell:0<ell) (hellt:ell<t) (ht:2*A.card≤t)
  (hf:¬z36 w α i (z22 (z17 U) (z12 A.card .r2))) :
  ∃Y∈W.z0,∃b c,
   let Q:=W.z84 v X Y (z4 v W.live.toList) ell t b c
   Q.z6 v∧Q.z7 v w i nextU∧Q.z207 v nextA.card∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧Q.registry=W.registry:=by
 have hanchor:1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X (4/9)):=Or.inl (hD.clean X hX)
 obtain ⟨Y,hY,b,c,hXY,hM,he,_,hQ,hQv,hQc,_hQl,hQr,_⟩:=W.z842 v
  step X a ell t hranks i hα ho hn hW hD.representation hv (by omega) hX ha hpX har haSmall
  hell hellt (by omega) (by simpa only [hcard] using! hf) (4/9) le_rfl hanchor
 have hm:=he.z829 Y hW hM hD hcard hX hY hXY hpX
 have hc:=he.z302 Y hM hX hY hXY hcard hD.pebbles_gt hpX
 have hnext:nextA.card=A.card-1:=by have:=step.z46; omega
 refine ⟨Y,hY,b,c,hQ,hQv,?_,hQc,?_,hc.2.2.1,hQr⟩
 ·simpa only [hnext] using! hm
 ·simpa only [hnext] using! hc.2.1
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
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z690 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (y:Id) (τ:ℝ) (hall:∀ e∈W.solids Y,IsPebble v e)
  (hy:z44 (W.solids Y) v y) (hp:W.z20 v Y τ) :
  τ-v y≤ W.fluid Y:=by
 obtain ⟨p⟩:=hp
 obtain ⟨p,_⟩:=p.canonical hy.1 hy.2.1
 have he:p.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hs:=p.nonpebbles_subset he
  exact p.nonpebbles_not_pebble e he (hall e hs)
 have hf:=hy.unique p.first_rank
 have hv:=p.isolatedValue
 rw [he,Finset.sum_empty,add_zero,← hf] at hv
 linarith [p.fluid_eq,p.otherFluid_nonneg]
theorem z841 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hcleanX:1≤ W.z3 v X) (hpY:W.z2 v Y≤3)
  (hallY:∀ e∈W.solids Y,IsPebble v e)
  (hYtype:1≤ W.z3 v Y∨W.z20 v Y τ)
  (hmax:∀ e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  let δ:=W.z139 v X a y
  Q.z6 v∧Q.z0= W.z0∧Q.live= W.live∧Q.registry= W.registry∧
   (W.z25 v→ Q.z25 v)∧(∀ c,Q.z2 v c= W.z2 v c)∧
   a∈Q.solids Y∧(1:ℝ)≤ Q.z3 v X∧
   W.z3 v Y≤ Q.z3 v Y∧
   -(v a-v y)≤δ∧δ≤ W.fluid X∧-δ≤ W.fluid Y∧
   Q.fluid X= max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))∧
   Q.fluid Y= W.fluid Y+δ∧
   (∀ c∈W.z0,c≠X→
    W.z3 v c≤ Q.z3 v c∧
    Q.deficits c= z34 (W.deficits c) (Q.z3 v c)∧
    (W.z20 v c τ→ Q.z20 v c τ)):=by
 classical
 let Q:=W.z101 v X Y a y
 let d:=v a-v y
 let δ:=W.z139 v X a y
 have has:=Finset.singleton_subset_iff.mpr ha
 have hys:=Finset.singleton_subset_iff.mpr hy.1
 have hay:a∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) ha he
 have hyx:y∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hy.1
 have hyl:=((W.z8 Y y).mp hy.1).1
 have had:0≤ d:=sub_nonneg.mpr (hfirst.value_le hyl hy.2.1)
 have hva:=hmax a hfirst.1
 have hvy:=hmax y hyl
 have hfundY:d≤ W.fluid Y:=by
  by_cases hdY:W.z3 v Y < 1
  ·have hprot:W.z20 v Y τ:=hYtype.resolve_left (not_le_of_gt hdY)
   have hf:=z690 W v Y y τ hallY hy hprot
   dsimp [d]
   linarith
  ·have hsum:(∑ e∈W.solids Y,v e)≤3*v y:=by
    have hle:=Finset.sum_le_sum (s:=W.solids Y) (f:=v) (g:=fun _ => v y)
     (fun e he => hy.value_le he (hallY e he))
    simp only [Finset.sum_const,nsmul_eq_mul] at hle
    have hp:(W.solids Y).card≤3:=by
     have heq:W.pebbles v Y= W.solids Y:=Finset.filter_eq_self.mpr hallY
     rw [← heq]; exact hpY
    have hpr:((W.solids Y).card:ℝ)≤3:=by exact_mod_cast hp
    have hyle:0≤ v y:=hW.1.value_nonneg y hyl
    nlinarith
   unfold z3 at hdY
   dsimp [d]
   linarith
 have hdlo:-d≤δ:=by
  have hf0:=hW.1.z43 X hX
  have hneed:max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))≤ W.fluid X+d:=by
   apply max_le
   ·linarith
   ·unfold z3 at hcleanX
    dsimp [d]
    linarith
  dsimp [δ,z139]
  linarith
 have hdhi:δ≤ W.fluid X:=sub_le_self _ (le_max_left _ _)
 have hfund:-δ≤ W.fluid Y:=by linarith
 have hQ:Q.z6 v:=W.z239 v X Y {a} {y} δ hW hX hY hXY has hys hdhi hfund
 have hsolY:Q.solids Y= insert a ((W.solids Y).erase y):=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z111,W.z204 X Y {a} {y} δ hXY has hys]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_singleton]
 have hvalX:Q.z3 v X= W.z3 v X-d-δ:=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z327 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hvalY:Q.z3 v Y= W.z3 v Y+d+δ:=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z262 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hfY:Q.fluid Y= W.fluid Y+δ:=W.z164 X Y {a} {y} δ hXY
 have hclean:1≤ Q.z3 v X:=by
  rw [hvalX]
  have hh:=le_max_right (0:ℝ) (1-((∑ e∈W.solids X,v e)-v a+v y))
  dsimp [δ,z139,d]
  unfold z3
  linarith
 have hgY:W.z3 v Y≤ Q.z3 v Y:=by rw [hvalY]; linarith
 have hrepQ:W.z25 v→ Q.z25 v:=by
  intro hrep e he
  have heold:e∈W.live:=he
  by_cases hea:e= a
  ·subst e
   exact iff_of_true ⟨Y,by simp [Q,z101,exchange,z53]⟩ hfirst.2.1
  ·by_cases hey:e= y
   ·subst e
    exact iff_of_true ⟨X,by simp [Q,z101,exchange,z53,hea]⟩ hy.2.1
   ·simpa [Q,z101,exchange,z53,hea,hey] using! hrep e heold
 have hcounts:∀ c,Q.z2 v c= W.z2 v c:=
  fun c => W.z515 v hXY ha hy.1 hfirst.2.1 hy.2.1 c
 refine ⟨hQ,rfl,rfl,W.z215 v X Y {a} {y} δ has hys,hrepQ,hcounts,
  ?_,hclean,hgY,hdlo,hdhi,hfund,?_,hfY,?_⟩
 ·rw [hsolY]; exact Finset.mem_insert_self _ _
 ·rw [show Q.fluid X= W.fluid X-δ from W.z184 X Y {a} {y} δ hXY]
  dsimp [δ,z139]
  ring
 ·intro c hc hcX
  by_cases hcY:c= Y
  ·subst c
   refine ⟨hgY,rfl,?_⟩
   intro hprot
   have hf:=z690 W v Y y τ hallY hy hprot
   have hv:=W.z345 v Y τ hprot
   have hfirstQ:z44 (Q.solids Y) v a:=by
    refine ⟨by rw [hsolY]; exact Finset.mem_insert_self _ _,hfirst.2.1,?_⟩
    intro e he hp
    exact hfirst.2.2 e ((Q.z8 Y e).mp he).1 hp
   have hFnew:τ-v a≤ Q.fluid Y:=by rw [hfY]; dsimp [d] at hdlo; linarith
   exact ⟨(z372 (Q.solids Y) (Q.fluid Y) v τ a hfirstQ
    (by linarith) hFnew (by change 2*τ≤ Q.z3 v Y; linarith)).toWhole⟩
  ·have hv:=W.z255 v X Y {a} {y} δ c hcX hcY has hys
   have hf:=W.z196 X Y {a} {y} δ c hcX hcY
   have hsc:=W.z153 X Y {a} {y} δ c hcX hcY has hys
   refine ⟨le_of_eq hv.symm,rfl,?_⟩
   intro hp
   change Nonempty (z98 (Q.solids c) (Q.fluid c) v τ)
   rw [show Q.solids c= W.solids c from hsc,show Q.fluid c= W.fluid c from hf]
   exact hp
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
theorem z1091 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hW:W.z6 v) (hN:W.z78 v) (hrep:W.z25 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hpX:4≤W.z2 v X) (hpY:W.z2 v Y≤3)
  (hYtype:1≤W.z3 v Y∨W.z20 v Y τ)
  (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  Q.z6 v∧Q.z78 v∧Q.z25 v∧
   a∈Q.solids Y∧(∀c,Q.z2 v c=W.z2 v c)∧
   (∀c∈Q.z0,Q.z3 v c<1→ c≠X∧
    W.z3 v c≤Q.z3 v c∧
    z26 (Q.z3 v c)≤z26 (W.z3 v c))∧
   (∀c∈Q.z0,Q.z3 v c<1→ W.z20 v c τ→ Q.z20 v c τ):=by
 let Q:=W.z101 v X Y a y
 have hcleanX:=hN.z104 W v hW.2 hX hpX
 obtain ⟨hQ,_,_,_,hrepQ,hcount,haQ,hclean,_,_,_,_,_,_,hout⟩:=
  W.z841 v X Y a y τ hτ hW hX hY hXY ha hfirst hy hcleanX hpY
   (fun e he => (hrep e ((W.z8 Y e).mp he).1).mp ⟨Y,((W.z8 Y e).mp he).2⟩)
   hYtype hmax
 have hdX:∀c∈Q.z0,Q.z3 v c<1→ c≠X:=by
  intro c _ hd he; subst c; exact not_lt_of_ge hclean hd
 have hlen:∀c∈Q.z0,c≠X→ (Q.deficits c).length≤(W.deficits c).length:=by
  intro c hc hcX
  rw [(hout c hc hcX).2.1]
  have hh:=z227 (W.deficits c) (W.z3 v c)
   (Q.z3 v c-W.z3 v c) (hW.2 c hc) (sub_nonneg.mpr (hout c hc hcX).1)
  simpa only [add_sub_cancel] using! hh
 have hNQ:Q.z78 v:=by
  refine ⟨?_,?_,?_,?_⟩
  ·intro c hc; rw [hcount c]; exact hN.min_two c hc
  ·intro c hc hd
   have hcx:=hdX c hc hd
   have hcap:=hN.capacity c hc ((hout c hc hcx).1.trans_lt hd)
   have hl:=hlen c hc hcx
   rw [hcount c]; omega
  ·intro c hc e he
   by_cases hcx:c=X
   ·subst c
    have hz:Q.deficits X=[]:=(z180 (hQ.2 X hc).1).mp
     ((hQ.2 X hc).2.trans ((z71 _).mpr hclean))
    simp [hz] at he
   ·rw [(hout c hc hcx).2.1] at he
    have hh:=z192 (W.deficits c) (W.z3 v c)
     (Q.z3 v c-W.z3 v c) (2/27) (hW.2 c hc)
     (sub_nonneg.mpr (hout c hc hcx).1) (hN.entry_lt c hc) e
    exact hh (by simpa only [add_sub_cancel] using! he)
  ·intro c hc hp
   by_cases hd:Q.z3 v c<1
   ·have hg:=(hout c hc (hdX c hc hd)).1
    exact (max_le_max le_rfl (sub_le_sub_left hg 1)).trans
     (hN.three_deficit c hc ((hcount c).symm.trans hp))
   ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 refine ⟨hQ,hNQ,hrepQ hrep,haQ,hcount,?_,?_⟩
 ·intro c hc hd
  have hcx:=hdX c hc hd
  have hg:=(hout c hc hcx).1
  exact ⟨hcx,hg,max_le_max le_rfl (sub_le_sub_left hg 1)⟩
 ·intro c hc hd hp
  exact (hout c hc (hdX c hc hd)).2.2 hp
theorem z45.compress (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k) (hW:W.z6 v)
  (X Y:C) (a y:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hpX:4≤W.z2 v X) (hpY:W.z2 v Y≤3)
  (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  Q.z6 v∧Q.z45 v k∧a∈Q.solids Y∧
   (∀c,Q.z2 v c=W.z2 v c):=by
 have hYtype:1≤W.z3 v Y∨W.z20 v Y (4/9):=by
  by_cases hh:1≤W.z3 v Y
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Y hY (lt_of_not_ge hh))
 obtain ⟨hQ,hN,hrep,haQ,hcount,hgain,hprot⟩:=W.z1091 v X Y a y (4/9) le_rfl
  hW h.numerical h.representation hX hY hXY ha hfirst hy hpX hpY hYtype hmax
 refine ⟨hQ,⟨hrep,h.pebbles_gt,hN,h.water_lt,?_,h.largest_lt⟩,haQ,hcount⟩
 intro c hc hd
 exact hprot c hc hd (h.protection c hc ((hgain c hc hd).2.1.trans_lt hd))
theorem z32.compress (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v)
  (X Y:C) (a y:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hpX:4≤W.z2 v X) (hpY:W.z2 v Y≤3)
  (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  Q.z6 v∧Q.z32 v k γ∧a∈Q.solids Y∧
   (∀c,Q.z2 v c=W.z2 v c):=by
 have hYtype:1≤W.z3 v Y∨W.z20 v Y (z42 γ):=by
  by_cases hh:1≤W.z3 v Y
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Y hY (lt_of_not_ge hh))
 obtain ⟨hQ,hN,hrep,haQ,hcount,hgain,hprot⟩:=W.z1091 v X Y a y (z42 γ)
  (z107 γ h.gamma_ge).1 hW h.numerical h.representation hX hY hXY ha hfirst hy hpX hpY hYtype hmax
 refine ⟨hQ,⟨h.gamma_ge,hrep,h.pebbles_gt,hN,h.water_lt,?_,h.largest_lt,?_,?_,h.frontier⟩,haQ,hcount⟩
 ·intro c hc hd
  exact hprot c hc hd (h.protection c hc ((hgain c hc hd).2.1.trans_lt hd))
 ·intro c hc hp
  by_cases hd:(W.z101 v X Y a y).z3 v c<1
  ·exact (hgain c hc hd).2.2.trans (h.two_deficit c hc ((hcount c).symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]; norm_num
 ·intro c hc hp
  by_cases hd:(W.z101 v X Y a y).z3 v c<1
  ·exact (hgain c hc hd).2.2.trans (h.three_deficit c hc ((hcount c).symm.trans hp))
  ·rw [(z71 _).mpr (le_of_not_gt hd)]
   have hh:=(z107 γ h.gamma_ge).2.2.1; linarith
theorem z62.compress (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z62 v k) (hW:W.z6 v)
  (X Y:C) (a y:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y) (hpY:W.z2 v Y≤3)
  (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  Q.z6 v∧Q.z62 v k∧a∈Q.solids Y∧
   (∀c,Q.z2 v c=W.z2 v c):=by
 obtain ⟨hQ,_,_,_,hrep,hcount,haQ,hclean,_,_,_,_,_,_,hout⟩:=
  W.z841 v X Y a y (4/9) le_rfl hW hX hY hXY ha hfirst hy
   (h.clean X hX) hpY
   (fun e he => (h.representation e ((W.z8 Y e).mp he).1).mp ⟨Y,((W.z8 Y e).mp he).2⟩)
   (Or.inl (h.clean Y hY)) hmax
 refine ⟨hQ,⟨hrep h.representation,?_,h.pebbles_gt,?_,h.largest_lt,h.water_lt⟩,haQ,hcount⟩
 ·intro c hc
  by_cases hcx:c=X
  ·subst c; exact hclean
  ·exact (h.clean c hc).trans (hout c hc hcx).1
 ·intro c hc
  rw [hcount c]; exact h.min_two c hc
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
noncomputable def z278 (W:z1 Id C) (v:Id→ ℝ):Option C:=
 W.z0.toList.find? (fun c => decide (W.z2 v c≤3))
omit [LinearOrder Id] in
theorem z493 (W:z1 Id C) (v:Id→ ℝ) :
  W.z278 v=none↔ ∀c∈W.z0,4≤W.z2 v c:=by
 simp only [z278,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq]
 constructor <;> intro h c hc <;> have:=h c hc <;> omega
omit [LinearOrder Id] in
theorem z443 (W:z1 Id C) (v:Id→ ℝ) (Y:C)
  (h:W.z278 v=some Y) :
  Y∈W.z0∧W.z2 v Y≤3∧
   ∃ pre post:List C,W.z0.toList=pre++Y::post∧
    ∀c∈pre,4≤W.z2 v c:=by
 have hm:=List.mem_of_find?_eq_some h
 have hh:=List.find?_eq_some_iff_append.mp h
 refine ⟨Finset.mem_toList.mp hm,of_decide_eq_true hh.1,?_⟩
 obtain ⟨pre,post,he,hpre⟩:=hh.2
 refine ⟨pre,post,he,?_⟩
 intro c hc
 have hh:=hpre c hc
 by_contra hbad
 have hp:W.z2 v c≤3:=by omega
 simp [hp] at hh
def z326:z40→ z40
 | .deficitOrigin => .equalityDeficit
 | .cleanOrigin γ => .equalityCleanOrigin γ
 | .z59 => .equalityClean
 | mode => mode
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
theorem z62.z924 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hF:W.z62 v k) (hW:W.z6 v)
  (X Y:C) (q:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=2) (hpY:3≤W.z2 v Y) (hq:q∈W.pebbles v Y)
  (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z90 v X Y q
  z128 (W.deficits X)=0∧Q.z6 v∧Q.z62 v k∧
   Q.z2 v X=3∧2≤Q.z2 v Y∧Q.registry=W.registry∧
   (∀c∈W.z0,Q.z3 v c=W.z3 v c∧Q.deficits c=W.deficits c)∧
   Q.solids X=insert q (W.solids X)∧Q.solids Y=(W.solids Y).erase q∧
   Q.fluid X=W.fluid X-v q∧Q.fluid Y=W.fluid Y+v q:=by
 have hnil:=W.z233 v hW.2 hF.clean hX
 have hdelta:z128 (W.deficits X)=0:=by simp [hnil,z128]
 have hqs:=(W.z16 v Y q).mp hq |>.1
 have hqL:=(W.z8 Y q).mp hqs |>.1
 have hsc:(W.solids X).card=2:=by rw [←W.z65 v hF.representation]; exact hpX
 have hsum:(∑e∈W.solids X,v e)≤(2/3:ℝ):=by
  have hs:=Finset.sum_le_sum (s:=W.solids X) (f:=v) (g:=fun _ => (1/3:ℝ))
   (fun e he => hmax e ((W.z8 X e).mp he).1)
  simpa only [Finset.sum_const,nsmul_eq_mul,hsc,Nat.cast_ofNat,mul_one_div] using! hs
 have hf:v q≤W.fluid X:=by
  have hx:=hF.clean X hX
  have hqv:=hmax q hqL
  unfold z3 at hx
  linarith
 have hQ:(W.z90 v X Y q).z6 v:=by
  unfold z90
  rw [hdelta,sub_zero]
  exact W.z239 v X Y ∅ {q} (v q) hW hX hY hXY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hqs) hf
   (le_trans (neg_nonpos.mpr (hW.1.value_nonneg q hqL)) (hW.1.z43 Y hY))
 let Q:=W.z90 v X Y q
 obtain ⟨hx,hy,hfx,hfy,_,_,hreg,hother⟩:=W.z349 v X Y q hW.2 hXY hqs
 have hcv:∀c∈W.z0,Q.z3 v c=W.z3 v c:=by
  intro c hc
  by_cases he:c=X
  ·subst c; simpa only [hdelta,add_zero] using! hx
  ·by_cases heY:c=Y
   ·subst c; simpa only [hdelta,sub_zero] using! hy
   ·exact (hother c hc he heY).2.2.1
 have hclean:∀c∈Q.z0,1≤Q.z3 v c:=by
  intro c hc
  rw [hcv c hc]
  exact hF.clean c hc
 obtain ⟨hpx,hpy,hpo⟩:=W.z344 v X Y q hXY hq
 have hpQ:Q.z2 v X=3:=by change Q.z2 v X=_ at hpx; omega
 have hpYQ:2≤Q.z2 v Y:=by change Q.z2 v Y+1=_ at hpy; omega
 have hFQ:Q.z62 v k:=by
  refine ⟨W.z371 v X Y q hF.representation hq,hclean,hF.pebbles_gt,?_,hF.largest_lt,hF.water_lt⟩
  intro c hc
  by_cases he:c=X
  ·subst c; omega
  ·by_cases heY:c=Y
   ·subst c; exact hpYQ
   ·rw [hpo c he heY]; exact hF.min_two c hc
 obtain ⟨hsx,hsy⟩:=W.z462 v X Y q hXY hqs
 refine ⟨hdelta,hQ,hFQ,hpQ,hpYQ,hreg,?_,hsx,hsy,?_,?_⟩
 ·intro c hc
  exact ⟨hcv c hc,(Q.z233 v hQ.2 hclean hc).trans
   (W.z233 v hW.2 hF.clean hc).symm⟩
 ·simpa only [hdelta,add_zero] using! hfx
 ·simpa only [hdelta,sub_zero] using! hfy
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z62.z1134 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hF:W.z62 v A.card)
  (hv:W.z7 v w i U) (hc:W.z0.card=A.card) (hk:1<A.card)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hpX:W.z2 v X=3)
  (har:(z4 v W.live.toList).idxOf a=0) (hlow:v a≤(1/3:ℝ)) :
  ∃b c,
   let ids:=z4 v W.live.toList
   let M:=W.z74 v X ids ell t b c
   let Q:=W.z84 v X Y ids ell t b c
   Q.z6 v∧Q.z7 v w i nextU∧Q.z207 v nextA.card∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧Q.registry=W.registry∧
   Q.live=W.live\{a,z50 ids ell b,z50 ids t c}∧
   Q.fluid Y=M.fluid Y+M.fluid X:=by
 classical
 let ids:=z4 v W.live.toList
 have hcard:(W.solids X).card=3:=by rw [←W.z65 v hF.representation]; exact hpX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=W.z265 v X a ha hcard har
 have hp:∀e∈W.solids X,IsPebble v e:=by
  intro e he
  have hh:=(W.z8 X e).mp he
  exact (hF.representation e hh.1).mp ⟨X,hh.2⟩
 have hpa:=hp a ha
 have hpb:=hp b (by simp [hs])
 have hpc:=hp c (by simp [hs])
 have hwhole:∀e∈W.live,IsPebble v e→ ∃Z,W.location e=some Z:=
  fun e he hp => (hF.representation e he).mpr hp
 have hsmall:∀e∈W.live,v e≤(1/3:ℝ):=by
  intro e he
  exact (W.z140 v a e ((W.z8 X a).mp ha).1 he (by rw [har]; omega)).trans hlow
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*W.z0.card≤t:=by rw [hc,ht]; exact le_max_right _ _
 have hf:¬z36 w α i (z22 (z17 U) (z12 W.z0.card .r2)):=by
  rw [hc]
  exact z137 w α i A U _ hi hfail
 have hlate:z29 ids v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf htail
 have hfund:((25/27:ℝ)<W.z3 v X∧v c<(7/27:ℝ))∨
   1≤W.z3 v X∨((25/27:ℝ)<W.z3 v X∧W.z20 v X (4/9)):=
  Or.inr (Or.inl (hF.clean X hX))
 obtain ⟨hM,he,_⟩:=W.z318 v X ids a b c ell t rfl hW hX hs
  hpa hpb hpc har hbr hbcr he0 het hwhole hsmall hlate (4/9) le_rfl hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,_,_,hsurv⟩:=W.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hW hX hY hXY hs hpa hpb hpc har hbr hbcr he0 het hwhole hsmall hlate (4/9) le_rfl hfund
 have htype:=he.z829 Y hW hM hF hc hX hY hXY hpX
 have hcounts:=he.z302 Y hM hX hY hXY hc hF.pebbles_gt hpX
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 refine ⟨b,c,hQ,hQv,?_,hQc,?_,hcounts.2.2.1,hQr,hQl,?_⟩
 ·simpa only [hnext] using! htype
 ·simpa only [hnext] using! hcounts.2.1
 ·have hyQ:Y∈(W.z84 v X Y ids ell t b c).z0:=by
   rw [hQc]
   exact Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
  have hh:=(hsurv Y hyQ).2.2.1
  simpa only [z21,if_pos rfl] using! hh
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
noncomputable def z247 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]?,(z4 v W.live.toList)[2*k]? with
  | some a,some e => match W.location a,W.location e with
   | some X,some Y => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧3≤W.z2 v Y)
   | _,_ => false
  | _,_ => false
theorem z778 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k<(W.z5 v).card) (htest:W.z247 v k=true) :
  ∃a e X Y,
   (z4 v W.live.toList)[0]?=some a∧
   (z4 v W.live.toList)[2*k]?=some e∧
   W.location a=some X∧W.location e=some Y∧
   X∈W.z0∧Y∈W.z0∧X≠Y∧
   a∈W.solids X∧e∈W.pebbles v Y∧
   W.z2 v X=2∧3≤W.z2 v Y∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf e=2*k∧v a≤(1/3:ℝ)∧
   (∀q∈W.live,v q≤(1/3:ℝ)):=by
 classical
 let ids:=z4 v W.live.toList
 have hlookup:∀r,r<(W.z5 v).card→ ∃e,ids[r]?=some e∧
   e∈W.live∧ids.idxOf e=r∧IsPebble v e:=by
  intro r hr
  have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have hlen:r< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
  let e:=ids[r]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
  have her:ids.idxOf e=r:=(z38 v W.live.nodup_toList).idxOf_getElem r hlen
  exact ⟨e,List.getElem?_eq_getElem hlen,he,her,(W.z64 v e he).mpr (by rw [her]; exact hr)⟩
 obtain ⟨a,ha,haL,har,hpa⟩:=hlookup 0 (by omega)
 obtain ⟨e,hee,heL,her,hpe⟩:=hlookup (2*k) hP
 obtain ⟨X,haX⟩:=(hrep a haL).mpr hpa
 obtain ⟨Y,heY⟩:=(hrep e heL).mpr hpe
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2∧3≤W.z2 v Y:=by
  simpa only [z247,show (z4 v W.live.toList)[0]?=some a from ha,
   show (z4 v W.live.toList)[2*k]?=some e from hee,haX,heY,decide_eq_true_eq] using htest
 have hXY:X≠Y:=by intro heq; subst Y; omega
 refine ⟨a,e,X,Y,ha,hee,haX,heY,hW.location_mem a haL X haX,hW.location_mem e heL Y heY,
  hXY,(W.z8 X a).mpr ⟨haL,haX⟩,
  (W.z16 v Y e).mpr ⟨(W.z8 Y e).mpr ⟨heL,heY⟩,hpe⟩,
  hg.2.1,hg.2.2,har,her,hg.1,?_⟩
 intro q hq
 exact (W.z140 v a q haL hq (by rw [har]; omega)).trans hg.1
def z272 (W:z1 Id C) (v:Id→ ℝ) (k ell t:ℕ)
  (R:z1 Id C):Prop:=
 ∃a e X Y b c,
  (z4 v W.live.toList)[0]?=some a∧
  (z4 v W.live.toList)[2*k]?=some e∧
  W.location a=some X∧W.location e=some Y∧
  W.z2 v X=2∧3≤W.z2 v Y∧
  R=(W.z90 v X Y e).z84 v X Y
   (z4 v W.live.toList) ell t b c
theorem z272.z199 (W R:z1 Id C) (v:Id→ ℝ)
  (k ell t:ℕ) (h:W.z272 v k ell t R):R.live⊆W.live:=by
 obtain ⟨a,e,X,Y,b,c,_,_,_,_,_,_,rfl⟩:=h
 apply z231.z199
 exact .prepared W W X Y e e b c (Or.inl rfl)
theorem z62.z308 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hF:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z247 v A.card=true) :
  ∃R:z1 Id C,W.z272 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z207 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨a,e,X,Y,ha,hee,haX,heY,hX,hY,hXY,haS,heP,hpX,hpY,har,_her,hlow,hmax⟩:=
  W.z778 v A.card hW.1 hF.representation hF.pebbles_gt htest
 obtain ⟨_hdelta,hM,hFM,hpM,_hpYM,hregM,_hvalues,hsolMX,_⟩:=
  hF.z924 W v hW X Y e hX hY hXY hpX hpY heP hmax
 let M:=W.z90 v X Y e
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 obtain ⟨b,c,hR,hRv,hRF,hRc,hRcard,hRp,hRreg,_hRl,_hReturn⟩:=
  hFM.z1134 M v step ell t hranks i hi hα ho hn hM hv hc hk X Y a hX hY hXY haM hpM har hlow
 let R:=M.z84 v X Y (z4 v W.live.toList) ell t b c
 have htrace:W.z272 v A.card ell t R:=⟨a,e,X,Y,b,c,ha,hee,haX,heY,hpX,hpY,rfl⟩
 exact ⟨R,htrace,hR,hRv,hRF,hRcard,hRreg.trans hregM,htrace.z199 W R v A.card ell t,hRp⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z314 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]?,(z4 v W.live.toList)[2*k]? with
  | some a,some e => match W.location a,W.location e with
   | some X,some Y => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.z2 v Y=2∧X≠Y)
   | _,_ => false
  | _,_ => false
theorem z1450 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k<(W.z5 v).card) (htest:W.z314 v k=true) :
  ∃a e X Y,
   (z4 v W.live.toList)[0]?=some a∧
   (z4 v W.live.toList)[2*k]?=some e∧
   W.location a=some X∧W.location e=some Y∧
   X∈W.z0∧Y∈W.z0∧X≠Y∧
   a∈W.solids X∧e∈W.pebbles v Y∧
   W.z2 v X=2∧W.z2 v Y=2∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf e=2*k∧v a≤(1/3:ℝ)∧
   (∀q∈W.live,v q≤(1/3:ℝ)):=by
 classical
 let ids:=z4 v W.live.toList
 have hlookup:∀r,r<(W.z5 v).card→ ∃e,ids[r]?=some e∧
   e∈W.live∧ids.idxOf e=r∧IsPebble v e:=by
  intro r hr
  have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have hlen:r< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
  let e:=ids[r]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
  have her:ids.idxOf e=r:=(z38 v W.live.nodup_toList).idxOf_getElem r hlen
  exact ⟨e,List.getElem?_eq_getElem hlen,he,her,(W.z64 v e he).mpr (by rw [her]; exact hr)⟩
 obtain ⟨a,ha,haL,har,hpa⟩:=hlookup 0 (by omega)
 obtain ⟨e,hee,heL,her,hpe⟩:=hlookup (2*k) hP
 obtain ⟨X,haX⟩:=(hrep a haL).mpr hpa
 obtain ⟨Y,heY⟩:=(hrep e heL).mpr hpe
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2∧W.z2 v Y=2∧X≠Y:=by
  simpa only [z314,show (z4 v W.live.toList)[0]?=some a from ha,
   show (z4 v W.live.toList)[2*k]?=some e from hee,haX,heY,decide_eq_true_eq] using htest
 have hXY:X≠Y:=hg.2.2.2
 refine ⟨a,e,X,Y,ha,hee,haX,heY,hW.location_mem a haL X haX,hW.location_mem e heL Y heY,
  hXY,(W.z8 X a).mpr ⟨haL,haX⟩,
  (W.z16 v Y e).mpr ⟨(W.z8 Y e).mpr ⟨heL,heY⟩,hpe⟩,
  hg.2.1,hg.2.2.1,har,her,hg.1,?_⟩
 intro q hq
 exact (W.z140 v a q haL hq (by rw [har]; omega)).trans hg.1
theorem z1655 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y∧
   ∃ a∈W.pebbles v Y,
    (z4 v W.live.toList).idxOf a < 2*W.z0.card∧
    ∀ τ (p:z98 (W.solids Y) (W.fluid Y) v τ),a∉p.isolated:=by
 classical
 let early:=((z4 v W.live.toList).take (2*W.z0.card)).toFinset
 let forbidden:C→ Finset Id:=fun Y => if h:∃ f,z44 (W.solids Y) v f then {Classical.choose h} else ∅
 have hf:∀ Y∈W.z0,(forbidden Y).card≤1:=by
  intro Y _
  unfold forbidden
  split_ifs <;> simp
 obtain ⟨hE,hcard⟩:=W.z1063 v hP.le
 obtain ⟨Y,hY,hYX,hp,a,haE,ha,han⟩:=
  W.z1062 v hW hrep hP X hX early hE hcard forbidden hf
 have har:=(W.z16 v Y a).mp ha
 have hex:∃ f,z44 (W.solids Y) v f:=z126 _ v har.1 har.2
 have hfirst:=Classical.choose_spec hex
 have hne:a≠Classical.choose hex:=by
  intro he
  apply han
  simp only [forbidden,dif_pos hex,Finset.mem_singleton]
  exact he
 have hal:a∈z4 v W.live.toList:=by
  simpa using! ((W.z8 Y a).mp har.1).1
 refine ⟨Y,hY,hYX,hp,a,ha,
  (List.mem_take_iff_idxOf_lt hal).mp (List.mem_toFinset.mp haE),?_⟩
 intro τ p
 exact (p.pebble_separation _ hfirst).2 a har.1 har.2 hne
noncomputable def z513 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (Y:C):Bool:=by
 classical
 exact decide (3≤W.z2 v Y∧∃a∈W.pebbles v Y,
  (z4 v W.live.toList).idxOf a<2*k∧
  (W.z3 v Y<1→ ∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),a∉p.isolated))
noncomputable def z638 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Option C:=
 W.z0.toList.find? (W.z513 v k)
theorem z1325 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z28 v) (hrep:W.z25 v)
  (hc:W.z0.card=k) (hP:2*k<(W.z5 v).card)
  (X Z:C) (hpX:W.z2 v X=2) (hpZ:W.z2 v Z=2) :
  ∃Y a,W.z638 v k=some Y∧Y∈W.z0∧Y≠X∧Z≠Y∧
   3≤W.z2 v Y∧a∈W.pebbles v Y∧(z4 v W.live.toList).idxOf a<2*k∧
   (W.z3 v Y<1→ ∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),a∉p.isolated)∧
   ∃pre post:List C,W.z0.toList=pre++Y::post∧
    ∀c∈pre,W.z513 v k c=false:=by
 classical
 have hPc:2*W.z0.card<(W.z5 v).card:=by rwa [hc]
 obtain ⟨Y₀,hY₀,_hYX₀,hp₀,a₀,ha₀,har₀,hi₀⟩:=
  W.z1655 v hW hrep hPc X hpX
 have ht₀:W.z513 v k Y₀=true:=by
  simp only [z513,decide_eq_true_eq]
  exact ⟨hp₀,a₀,ha₀,by simpa only [hc] using! har₀,fun _ => hi₀⟩
 cases hd:W.z638 v k with
 | none =>
  have hh:∀Y∈W.z0,¬W.z513 v k Y=true:=by
   simpa only [z638,List.find?_eq_none,Finset.mem_toList] using! hd
  exact (hh Y₀ hY₀ ht₀).elim
 | some Y =>
  have hm:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hd)
  have hh:=List.find?_eq_some_iff_append.mp hd
  have hg:3≤W.z2 v Y∧∃a∈W.pebbles v Y,
    (z4 v W.live.toList).idxOf a<2*k∧
    (W.z3 v Y<1→ ∀τ (p:z98 (W.solids Y) (W.fluid Y) v τ),a∉p.isolated):=by
   simpa only [z513,decide_eq_true_eq] using! hh.1
  obtain ⟨hpY,a,ha,har,hi⟩:=hg
  have hYX:Y≠X:=by rintro rfl; omega
  have hZY:Z≠Y:=by rintro rfl; omega
  exact ⟨Y,a,rfl,hm,hYX,hZY,hpY,ha,har,hi,by simpa using! hh.2⟩
def z538 (W M:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop:=
 ∃ first e X Z Y a,
  (z4 v W.live.toList)[0]?=some first∧
  (z4 v W.live.toList)[2*k]?=some e∧
  W.location first=some X∧W.location e=some Z∧X≠Z∧
  W.z2 v X=2∧W.z2 v Z=2∧3≤W.z2 v Y∧
  a∈W.pebbles v Y∧(z4 v W.live.toList).idxOf a<2*k∧
  (W.z3 v Y<1→ ∀ τ (p:z98 (W.solids Y) (W.fluid Y) v τ),a∉p.isolated)∧
  0≤v a-v e∧v a-v e≤W.fluid Z∧
  W.z638 v k=some Y∧
  M=W.exchange v Z Y {e} {a} (v a-v e)
theorem z780 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (τ:ℝ) (hτ:(4/9:ℝ)≤τ) (hτ':τ≤(13/27:ℝ))
  (hW:W.z6 v) (hrep:W.z25 v)
  (hc:W.z0.card=k) (hP:2*k<(W.z5 v).card)
  (htype:∀Z∈W.z0,1≤W.z3 v Z∨W.z20 v Z τ)
  (htest:W.z314 v k=true) :
  ∃ M Z,W.z538 M v k∧M.z6 v∧W.z55 M v Z∧
   M.z25 v∧
   (∀c,W.z20 v c τ→ M.z20 v c τ)∧
   M.z247 v k=true:=by
 classical
 obtain ⟨first,e,X,Z,hfirst,hee,hfirstX,heZ,hX,hZ,hXZ,hfirstS,heP,hpX,hpZ,_hfr,her,hlow,hmax⟩:=
  W.z1450 v k hW.1 hrep hP htest
 obtain ⟨Y,a,hfirstY,hY,hYX,hZY,hpY,ha,har,hiso,_hprefix⟩:=
  W.z1325 v hW.1 hrep hc hP X Z hpX hpZ
 obtain ⟨heS,hep⟩:=(W.z16 v Z e).mp heP
 obtain ⟨haS,_hap⟩:=(W.z16 v Y a).mp ha
 have heL:=(W.z8 Z e).mp heS |>.1
 have haL:=(W.z8 Y a).mp haS |>.1
 have hae:v e≤v a:=W.z140 v a e haL heL (by rw [her]; omega)
 have haτ:v a≤τ:=by linarith [hmax a haL]
 have hmaxτ:∀q∈W.live,v q<1-τ:=by intro q hq; linarith [hmax q hq]
 obtain ⟨hfund,hM,heffect,hrepM,hprot⟩:=
  W.z1113 v Z Y e a τ hW hZ hY hZY hrep hpZ heP ha hae haτ hmaxτ (htype Z hZ)
 let M:=W.exchange v Z Y {e} {a} (v a-v e)
 have hsol:M.solids X=W.solids X:=W.z153 Z Y {e} {a} (v a-v e) X hXZ hYX.symm
  (Finset.singleton_subset_iff.mpr heS) (Finset.singleton_subset_iff.mpr haS)
 have hfirstM:M.location first=some X:=(M.z8 X first).mp (hsol ▸ hfirstS) |>.2
 have heM:M.location e=some Y:=W.z776 Z Y {e} {a} (v a-v e) (Finset.mem_singleton_self e)
 have htestM:M.z247 v k=true:=by
  have hpXM:M.z2 v X=2:=(heffect.pebbleCounts X).trans hpX
  have hpYM:3≤M.z2 v Y:=by rw [heffect.pebbleCounts]; exact hpY
  simp only [z247,show z4 v M.live.toList=z4 v W.live.toList from rfl,
   hfirst,hee,hfirstM,heM,decide_eq_true_eq]
  exact ⟨hlow,hpXM,hpYM⟩
 refine ⟨M,Z,?_,hM,heffect,hrepM,hprot,htestM⟩
 exact ⟨first,e,X,Z,Y,a,hfirst,hee,hfirstX,heZ,hXZ,hpX,hpZ,hpY,ha,
  har,hiso,sub_nonneg.mpr hae,hfund,hfirstY,rfl⟩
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
theorem z45.z569 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z45 v k) (hW:W.z6 v)
  (hc:W.z0.card=k) (htest:W.z314 v k=true) :
  ∃ M Z,W.z538 M v k∧M.z6 v∧W.z55 M v Z∧
   M.z45 v k∧M.z247 v k=true:=by
 have htype:∀Z∈W.z0,1≤W.z3 v Z∨W.z20 v Z (4/9):=by
  intro Z hZ
  by_cases hh:1≤W.z3 v Z
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Z hZ (lt_of_not_ge hh))
 obtain ⟨M,Z,htrace,hM,hef,hrep,hprot,ht⟩:=W.z780 v k (4/9) le_rfl (by norm_num)
  hW h.representation hc h.pebbles_gt htype htest
 refine ⟨M,Z,htrace,hM,hef,?_,ht⟩
 refine ⟨hrep,?_,hef.z694 h.numerical,?_,?_,?_⟩
 ·simpa only [z5,hef.live] using! h.pebbles_gt
 ·simpa only [z18,hef.live] using! h.water_lt
 ·intro c hc hd
  exact hprot c (h.protection c (hef.z0 ▸ hc) (hef.values c ▸ hd))
 ·simpa only [hef.live] using! h.largest_lt
theorem z32.z569 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.z32 v k γ) (hW:W.z6 v)
  (hc:W.z0.card=k) (htest:W.z314 v k=true) :
  ∃ M Z,W.z538 M v k∧M.z6 v∧W.z55 M v Z∧
   M.z32 v k γ∧M.z247 v k=true:=by
 have htype:∀Z∈W.z0,1≤W.z3 v Z∨W.z20 v Z (z42 γ):=by
  intro Z hZ
  by_cases hh:1≤W.z3 v Z
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Z hZ (lt_of_not_ge hh))
 obtain ⟨M,Z,htrace,hM,hef,hrep,hprot,ht⟩:=W.z780 v k (z42 γ)
  (z107 γ h.gamma_ge).1 (z107 γ h.gamma_ge).2.1
  hW h.representation hc h.pebbles_gt htype htest
 refine ⟨M,Z,htrace,hM,hef,?_,ht⟩
 refine ⟨h.gamma_ge,hrep,?_,hef.z694 h.numerical,?_,?_,?_,?_,?_,?_⟩
 ·simpa only [z5,hef.live] using! h.pebbles_gt
 ·simpa only [z18,hef.live] using! h.water_lt
 ·intro c hc hd
  exact hprot c (h.protection c (hef.z0 ▸ hc) (hef.values c ▸ hd))
 ·simpa only [hef.live] using! h.largest_lt
 ·intro c hc hp
  rw [hef.values]
  exact h.two_deficit c (hef.z0 ▸ hc) (hef.pebbleCounts c ▸ hp)
 ·intro c hc hp
  rw [hef.values]
  exact h.three_deficit c (hef.z0 ▸ hc) (hef.pebbleCounts c ▸ hp)
 ·simpa only [z151,hef.live] using! h.frontier
theorem z62.z569 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z62 v k) (hW:W.z6 v)
  (hc:W.z0.card=k) (htest:W.z314 v k=true) :
  ∃ M Z,W.z538 M v k∧M.z6 v∧W.z55 M v Z∧
   M.z62 v k∧M.z247 v k=true:=by
 obtain ⟨M,Z,htrace,hM,hef,hrep,_hprot,ht⟩:=W.z780 v k (4/9) le_rfl (by norm_num)
  hW h.representation hc h.pebbles_gt (fun Z hZ => Or.inl (h.clean Z hZ)) htest
 refine ⟨M,Z,htrace,hM,hef,?_,ht⟩
 refine ⟨hrep,?_,?_,?_,?_,?_⟩
 ·intro c hc
  rw [hef.values]
  exact h.clean c (hef.z0 ▸ hc)
 ·simpa only [z5,hef.live] using! h.pebbles_gt
 ·intro c hc
  rw [hef.pebbleCounts]
  exact h.min_two c (hef.z0 ▸ hc)
 ·simpa only [hef.live] using! h.largest_lt
 ·simpa only [z18,hef.live] using! h.water_lt
noncomputable def z341 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]?,(z4 v W.live.toList)[2*k]? with
  | some a,some e => match W.location a with
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.location e=some X)
   | none => false
  | _,_ => false
noncomputable def z637 (W:z1 Id C) (v:Id→ ℝ):Option C:=
 W.z0.toList.find? (fun c => decide (3≤W.z2 v c))
theorem z779 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k<(W.z5 v).card) (htest:W.z341 v k=true) :
  ∃a e X,
   (z4 v W.live.toList)[0]?=some a∧
   (z4 v W.live.toList)[2*k]?=some e∧
   W.location a=some X∧W.location e=some X∧X∈W.z0∧
   a∈W.solids X∧e∈W.pebbles v X∧W.z2 v X=2∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf e=2*k∧v a≤(1/3:ℝ)∧
   (∀q∈W.live,v q≤(1/3:ℝ)):=by
 classical
 let ids:=z4 v W.live.toList
 have hlookup:∀r,r<(W.z5 v).card→ ∃e,ids[r]?=some e∧
   e∈W.live∧ids.idxOf e=r∧IsPebble v e:=by
  intro r hr
  have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have hlen:r< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
  let e:=ids[r]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
  have her:ids.idxOf e=r:=(z38 v W.live.nodup_toList).idxOf_getElem r hlen
  exact ⟨e,List.getElem?_eq_getElem hlen,he,her,(W.z64 v e he).mpr (by rw [her]; exact hr)⟩
 obtain ⟨a,ha,haL,har,hpa⟩:=hlookup 0 (by omega)
 obtain ⟨e,hee,heL,her,hpe⟩:=hlookup (2*k) hP
 obtain ⟨X,haX⟩:=(hrep a haL).mpr hpa
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2∧W.location e=some X:=by
  simpa only [z341,show (z4 v W.live.toList)[0]?=some a from ha,
   show (z4 v W.live.toList)[2*k]?=some e from hee,haX,decide_eq_true_eq] using htest
 refine ⟨a,e,X,ha,hee,haX,hg.2.2,hW.location_mem a haL X haX,
  (W.z8 X a).mpr ⟨haL,haX⟩,
  (W.z16 v X e).mpr ⟨(W.z8 X e).mpr ⟨heL,hg.2.2⟩,hpe⟩,
  hg.2.1,har,her,hg.1,?_⟩
 intro q hq
 exact (W.z140 v a q haL hq (by rw [har]; omega)).trans hg.1
theorem z744 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z28 v) (hrep:W.z25 v)
  (hc:W.z0.card=k) (hP:2*k<(W.z5 v).card)
  (X:C) (hpX:W.z2 v X=2) :
  ∃Y q,W.z637 v=some Y∧Y∈W.z0∧X≠Y∧
   3≤W.z2 v Y∧q∈W.pebbles v Y∧
   (∀r∈W.pebbles v Y,(z4 v W.live.toList).idxOf r≤(z4 v W.live.toList).idxOf q)∧
   (∀r∈W.pebbles v Y,v q≤v r)∧
   ∃pre post:List C,W.z0.toList=pre++Y::post∧
    ∀c∈pre,W.z2 v c≤2:=by
 classical
 have hex:∃Y∈W.z0,3≤W.z2 v Y:=by
  by_contra hh
  have hle:∀Y∈W.z0,W.z2 v Y≤2:=by
   intro Y hY
   by_contra hn
   exact hh ⟨Y,hY,by omega⟩
  have hs:=Finset.sum_le_sum hle
  rw [W.z353 v hW hrep] at hs
  simp only [Finset.sum_const,smul_eq_mul,hc] at hs
  omega
 cases hd:W.z637 v with
 | none =>
  obtain ⟨Y,hY,hp⟩:=hex
  have hh:∀c∈W.z0,¬3≤W.z2 v c:=by
   simpa only [z637,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq] using! hd
  exact (hh Y hY hp).elim
 | some Y =>
  have hm:=List.mem_of_find?_eq_some hd
  have hh:=List.find?_eq_some_iff_append.mp hd
  have hY:Y∈W.z0:=Finset.mem_toList.mp hm
  have hpY:3≤W.z2 v Y:=of_decide_eq_true hh.1
  have hXY:X≠Y:=by rintro rfl; omega
  obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image (W.pebbles v Y)
   (z4 v W.live.toList).idxOf (Finset.card_pos.mp (by change 0<W.z2 v Y; omega))
  refine ⟨Y,q,rfl,hY,hXY,hpY,hq,hmax,?_,?_⟩
  ·intro r hr
   exact W.z140 v r q
    ((W.z8 Y r).mp ((W.z16 v Y r).mp hr).1).1
    ((W.z8 Y q).mp ((W.z16 v Y q).mp hq).1).1 (hmax r hr)
  ·obtain ⟨pre,post,he,hpre⟩:=hh.2
   refine ⟨pre,post,he,?_⟩
   intro c hc
   have hp:=hpre c hc
   have hn:¬3≤W.z2 v c:=by simpa using! hp
   omega
def z289 (W:z1 Id C) (v:Id→ ℝ) (k ell t:ℕ)
  (R:z1 Id C):Prop:=
 ∃a e X Y q b c,
  (z4 v W.live.toList)[0]?=some a∧
  (z4 v W.live.toList)[2*k]?=some e∧
  W.location a=some X∧W.location e=some X∧W.z2 v X=2∧
  W.z637 v=some Y∧q∈W.pebbles v Y∧
  (∀r∈W.pebbles v Y,v q≤v r)∧
  R=(W.z90 v X Y q).z84 v X Y
   (z4 v W.live.toList) ell t b c
theorem z289.z199 (W R:z1 Id C) (v:Id→ ℝ)
  (k ell t:ℕ) (h:W.z289 v k ell t R):R.live⊆W.live:=by
 obtain ⟨a,e,X,Y,q,b,c,_,_,_,_,_,_,_,_,rfl⟩:=h
 apply z231.z199
 exact .prepared W W X Y q q b c (Or.inl rfl)
noncomputable def z408 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | some a => match W.location a with
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2)
   | none => false
  | none => false
theorem z782 (W:z1 Id C) (v:Id→ ℝ) (a:Id) (X:C)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hsmall:v a≤(1/3:ℝ)) (hp:W.z2 v X=2):W.z408 v=true:=by
 classical
 have h:=(W.z8 X a).mp ha
 have hg:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [h.1])
 rw [har] at hg
 simp only [z408,hg,h.2,decide_eq_true_eq]
 exact ⟨hsmall,hp⟩
theorem z781 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*k<(W.z5 v).card) (hmin:∀c∈W.z0,2≤W.z2 v c)
  (htest:W.z408 v=true) :
  W.z341 v k=true∨W.z247 v k=true∨W.z314 v k=true:=by
 classical
 let ids:=z4 v W.live.toList
 have hlookup:∀r,r<(W.z5 v).card→ ∃e,ids[r]?=some e∧
   e∈W.live∧IsPebble v e:=by
  intro r hr
  have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have hlen:r< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
  let e:=ids[r]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
  have her:ids.idxOf e=r:=(z38 v W.live.nodup_toList).idxOf_getElem r hlen
  exact ⟨e,List.getElem?_eq_getElem hlen,he,(W.z64 v e he).mpr (by rw [her]; exact hr)⟩
 obtain ⟨a,ha,haL,hpa⟩:=hlookup 0 (by omega)
 obtain ⟨e,he,heL,hpe⟩:=hlookup (2*k) hP
 obtain ⟨X,haX⟩:=(hrep a haL).mpr hpa
 obtain ⟨Y,heY⟩:=(hrep e heL).mpr hpe
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2:=by
  simpa only [z408,show (z4 v W.live.toList)[0]?=some a from ha,
   haX,decide_eq_true_eq] using htest
 have hY:=hW.location_mem e heL Y heY
 by_cases hXY:X=Y
 ·subst Y
  apply Or.inl
  simpa only [z341,show (z4 v W.live.toList)[0]?=some a from ha,
   show (z4 v W.live.toList)[2*k]?=some e from he,haX,heY,decide_eq_true_eq,
   and_true] using hg
 ·by_cases hpY:3≤W.z2 v Y
  ·apply Or.inr ∘ Or.inl
   simpa only [z247,show (z4 v W.live.toList)[0]?=some a from ha,
    show (z4 v W.live.toList)[2*k]?=some e from he,haX,heY,decide_eq_true_eq]
    using ⟨hg.1,hg.2,hpY⟩
  ·apply Or.inr ∘ Or.inr
   have hp2:W.z2 v Y=2:=by have hh:=hmin Y hY; omega
   simpa only [z314,show (z4 v W.live.toList)[0]?=some a from ha,
    show (z4 v W.live.toList)[2*k]?=some e from he,haX,heY,decide_eq_true_eq]
    using ⟨hg.1,hg.2,hp2,hXY⟩
theorem z1107
  (W:z1 Id C) (v:Id→ ℝ) (Y:C) (a b c:Id) (q loss:ℝ)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hsolids:W.solids Y={a,b,c}) (hfirst:z44 (W.solids Y) v a)
  (habv:v b≤ v a) (hbcv:v c≤ v b) (ha:v a≤(1/3:ℝ))
  (hloss:loss < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-loss≤ W.fluid Y) (htotal:1-loss≤ W.z3 v Y) :
  W.z20 v Y (4/9):=by
 have hsum:(∑ e∈W.solids Y,v e)= v a+v b+v c:=by
  simp [hsolids,hab,hac,hbc,add_assoc]
 have hv:1-loss≤ v a+v b+v c+W.fluid Y:=by
  simpa only [z3,hsum,add_comm] using! htotal
 have hh:=z1068 (v a) (v b) (v c) (W.fluid Y) q loss
  habv hbcv hloss hq hfluid hv
 exact ⟨(z372 (W.solids Y) (W.fluid Y) v (4/9) a hfirst
  (by linarith) (by linarith [hh.1]) (by rw [hsum]; linarith [hh.2])).toWhole⟩
theorem z1683 (R:z1 Id C) (v:Id→ ℝ)
  (Y:C) (q B:ℝ) (hrep:R.z25 v) (hp:R.z2 v Y=3)
  (hmax:∀ e∈R.live,v e≤(1/3:ℝ))
  (hB:B < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-B≤ R.fluid Y) (hvalue:1-B≤ R.z3 v Y) :
  R.z20 v Y (4/9):=by
 have hcard:(R.solids Y).card=3:=by
  rw [← R.z65 v hrep Y]
  exact hp
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0 < (R.solids Y).card by omega)
 have hpe:=((R.z16 v Y e).mp ((R.z65 v hrep Y).symm ▸ he)).2
 obtain ⟨a,ha⟩:=z126 (R.solids Y) v he hpe
 have herase:((R.solids Y).erase a).card=2:=by
  rw [Finset.card_erase_of_mem ha.1,hcard]
 obtain ⟨b,c,hbc,hrest⟩:=Finset.card_eq_two.mp herase
 have hb:b∈(R.solids Y).erase a:=by simp [hrest]
 have hc:c∈(R.solids Y).erase a:=by simp [hrest]
 have hab:=(Finset.mem_erase.mp hb).1.symm
 have hac:=(Finset.mem_erase.mp hc).1.symm
 have hs:R.solids Y={a,b,c}:=by rw [← Finset.insert_erase ha.1,hrest]
 have hpb:=((R.z16 v Y b).mp
  ((R.z65 v hrep Y).symm ▸ Finset.mem_of_mem_erase hb)).2
 have hpc:=((R.z16 v Y c).mp
  ((R.z65 v hrep Y).symm ▸ Finset.mem_of_mem_erase hc)).2
 have hba:=ha.value_le (Finset.mem_of_mem_erase hb) hpb
 have hca:=ha.value_le (Finset.mem_of_mem_erase hc) hpc
 have hav:=hmax a ((R.z8 Y a).mp ha.1).1
 rcases le_total (v c) (v b) with hcb | hbcv
 ·exact R.z1107 v Y a b c q B hab hac hbc hs ha
   hba hcb hav hB hq hfluid hvalue
 ·have hs':R.solids Y={a,c,b}:=by simpa only [Finset.pair_comm c b] using! hs
  exact R.z1107 v Y a c b q B hac hab hbc.symm hs' ha
   hca hbcv hav hB hq hfluid hvalue
theorem z45.z575 (W Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hD:W.z45 v k) (hW:W.z6 v)
  (hc:W.z0.card=k) (X Y:C) (q:Id) (s:ℝ)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=2) (hpY:3≤W.z2 v Y)
  (hq:q∈W.pebbles v Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hfluid:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hs:s<(25/27:ℝ)) (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let R:=Q.z51 v X Y
  R.z6 v∧R.z149 v (k-1)∧
   R.z0.card=k-1∧(R.z5 v).card+3=(W.z5 v).card∧
   R.z3 v Y=W.z3 v Y+W.z3 v X-s∧
   W.z3 v Y-(1/27:ℝ)<R.z3 v Y∧
   (R.deficits Y).length≤(W.deficits Y).length+1∧
   R.deficits Y=z34
    (z34 (W.deficits Y) (W.z3 v Y-z128 (W.deficits X)))
    (W.z3 v Y-z128 (W.deficits X)+Q.fluid X):=by
 classical
 let M:=W.z90 v X Y q
 let R:=Q.z51 v X Y
 let δ:=z128 (W.deficits X)
 have hqs:=(W.z16 v Y q).mp hq |>.1
 have hp:=W.z349 v X Y q hW.2 hXY hqs
 have hpcount:=W.z344 v X Y q hXY hq
 have hpMX:M.z2 v X=3:=by have hh:=hpcount.1; change M.z2 v X=_ at hh; omega
 have hcounts:=hI.z302 Y hQ hX hY hXY hc hD.pebbles_gt hpMX
 have hR:R.z6 v:=hcounts.1
 have hQX:X∈Q.z0:=hI.z0 ▸ hX
 have hQY:Y∈Q.z0:=hI.z0 ▸ hY
 have hdel:=Q.z263 v X Y hQ hQX hQY hXY
 have hRY:Y∈R.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hQY⟩
 have hMR:M.z25 v:=W.z371 v X Y q hD.representation hq
 have hQR:=hI.z315 hMR
 have hRR:R.z25 v:=Q.z200 v X _ _ _ hQR
 have hsub:R.live⊆W.live:=by
  intro e he
  have heQ:=(Finset.mem_sdiff.mp he).1
  simpa only [hI.live,z298] using! heQ
 have hcold:∀c∈R.z0,c∈W.z0:=by
  intro c hc
  have hh:=Finset.mem_of_mem_erase hc
  simpa only [hI.z0,z721] using! hh
 have hcX:∀c∈R.z0,c≠X:=fun _ hc => (Finset.mem_erase.mp hc).1
 have hcount:∀c∈R.z0,R.z2 v c=M.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hdel.2.2.2.2.2 c hc).1]
  exact hI.pebbleCounts c
 have hcountY:R.z2 v Y+1=W.z2 v Y:=by
  rw [hcount Y hRY]
  exact hpcount.2.1
 have hcountOther:∀c∈R.z0,c≠Y→ R.z2 v c=W.z2 v c:=by
  intro c hc hcY
  rw [hcount c hc]
  exact hpcount.2.2 c (hcX c hc) hcY
 have hother:∀c∈R.z0,c≠Y→
   R.z3 v c=W.z3 v c∧R.deficits c=W.deficits c∧
   (W.z20 v c (4/9:ℝ)→ R.z20 v c (4/9:ℝ)):=by
  intro c hc hcY
  have hmc:=hp.2.2.2.2.2.2.2 c (hcold c hc) (hcX c hc) hcY
  have hdc:=hdel.2.2.2.2.2 c hc
  refine ⟨?_,?_,?_⟩
  ·rw [hdc.2.2.1,hI.values c,hmc.2.2.1]
   simp [z21,hcY]
  ·rw [hdc.2.2.2.1,hI.lists c (show c∈M.z0 from hcold c hc),hmc.2.2.2,
    hI.values c,hmc.2.2.1]
   simp only [z21,if_neg hcY,add_zero]
   exact (z319 _ _ _ (hW.2 c (hcold c hc))).2.2.2 rfl
  ·intro hprot
   have hMprot:M.z20 v c (4/9:ℝ):=by
    change Nonempty (z98 (M.solids c) (M.fluid c) v (4/9:ℝ))
    rw [show M.solids c=W.solids c from hmc.1,show M.fluid c=W.fluid c from hmc.2.1]
    exact hprot
   exact hdc.2.2.2.2.2 _ (hI.protection c (hcX c hc) _ hMprot)
 have hb:=z58.z415 W v hW (kind:=.z87)
  (hD.z87 W v) X hX hpX
 have hd:=z679 _ _ (hW.2 X hX) hb.1 hb.2.1 hb.2.2
 have hd0:0≤δ:=hd.1
 have hdcap:δ<(2/27:ℝ):=by
  have hh:=hD.numerical.entry_lt X hX
  cases he:W.deficits X with
  | nil => simp [δ,z128,he]
  | cons a tail =>
   cases tail with
   | nil => simp [δ,z128,he]
   | cons b rest =>
    cases rest with
    | nil => simpa only [δ,he,z128] using! max_lt (hh a (by simp [he])) (hh b (by simp [he]))
    | cons c rest => simp [δ,z128,he]
 have hr:=z582 W Q v X Y q s hW hX hY hXY hqs hI hQ hfluid
 have hvX:(8/9:ℝ)≤W.z3 v X:=by
  have hh:=hD.z631 W v hX
  have hl:1-W.z3 v X≤z26 (W.z3 v X):=le_max_right _ _
  linarith
 have hnil:∀c∈W.z0,1≤W.z3 v c→ W.deficits c=[]:=by
  intro c hc hv
  exact (z180 (hW.2 c hc).1).mp
   ((hW.2 c hc).2.trans ((z71 _).mpr hv))
 have hB:=z1065 W Q v X Y q s hW hX hY hXY hqs hI hQ hfluid
  hvX hs
 let B:=max 0 (s-W.z3 v X)
 have hret0:0≤Q.fluid X:=hQ.1.z43 X hQX
 have hlen:(R.deficits Y).length≤(W.deficits Y).length+1:=by
  rw [hr.2.2.1]
  exact (z227 _ _ _ (z428 _ _ (hW.2 Y hY).1)
   hret0).trans (z699 _ _ _ (hW.2 Y hY) hd0)
 have hentryY:∀d∈R.deficits Y,d<(2/27:ℝ):=by
  rw [hr.2.2.1]
  exact z810 _ _ _ _ _ (hW.2 Y hY) hd0 hdcap
   hret0 (hD.numerical.entry_lt Y hY)
 have hqp:(2/9:ℝ)≤v q:=(W.z16 v Y q).mp hq |>.2
 have hbigClean:5≤W.z2 v Y→ 1≤R.z3 v Y:=by
  intro h5
  have h4:4≤(R.solids Y).card:=by
   rw [←R.z65 v hRR Y]
   change 4≤R.z2 v Y
   omega
  have hsum:((R.solids Y).card:ℝ)*(2/9)≤∑e∈R.solids Y,v e:=by
   calc
    _=∑_∈R.solids Y,(2/9:ℝ):=by simp
    _≤_:=Finset.sum_le_sum (fun e he => ((R.z16 v Y e).mp
     ((R.z65 v hRR Y).symm ▸ he)).2)
  have h4r:(4:ℝ)≤((R.solids Y).card:ℝ):=by exact_mod_cast h4
  have hf:=hB.2.2.2
  have hb':=hB.2.1
  unfold z3
  linarith
 have hdonor:R.z3 v Y<1→
   R.z20 v Y (4/9)∧R.z2 v Y+(R.deficits Y).length≤4:=by
  intro hdef
  have hlt5:W.z2 v Y<5:=by
   by_contra hn
   exact not_lt_of_ge (hbigClean (by omega)) hdef
  by_cases hp3:W.z2 v Y=3
  ·have hpR:R.z2 v Y=2:=by omega
   have hvY:(17/18:ℝ)≤W.z3 v Y:=by
    have hh:=hD.numerical.three_deficit Y hY hp3
    have hl:1-W.z3 v Y≤z26 (W.z3 v Y):=le_max_right _ _
    linarith
   have hvR:(8/9:ℝ)≤R.z3 v Y:=by linarith [hB.2.2.1,hB.2.1]
   have hlY:(W.deficits Y).length≤1:=by
    by_cases hdY:W.z3 v Y<1
    ·have hh:=hD.numerical.capacity Y hY hdY; omega
    ·rw [hnil Y hY (le_of_not_gt hdY)]; simp
   have hcardR:(R.solids Y).card=2:=by rw [←R.z65 v hRR]; exact hpR
   obtain ⟨b,c,hbc,hsol⟩:=Finset.card_eq_two.mp hcardR
   have hprops:∀e∈R.solids Y,IsPebble v e∧v e≤(4/9:ℝ):=by
    intro e he
    have heL:=(R.z8 Y e).mp he
    exact ⟨(hRR e heL.1).mp ⟨Y,heL.2⟩,by linarith [hmax e (hsub heL.1)]⟩
   exact ⟨R.z497 v Y b c (4/9) hbc hsol
    (hprops b (by simp [hsol])).1 (hprops c (by simp [hsol])).1
    (hprops b (by simp [hsol])).2 (hprops c (by simp [hsol])).2 (by linarith),by omega⟩
  ·have hp4:W.z2 v Y=4:=by omega
   have hpR:R.z2 v Y=3:=by omega
   have hvY:=hD.numerical.z104 W v hW.2 hY (by omega)
   have hlY:=hnil Y hY hvY
   have hval:1-B≤R.z3 v Y:=by linarith [hB.2.2.1]
   exact ⟨R.z1683 v Y (v q) B hRR hpR
    (fun e he => hmax e (hsub he)) hB.2.1 hqp hB.2.2.2 hval,
    by simp only [hlY,List.length_nil,zero_add] at hlen; omega⟩
 have hmin:∀c∈R.z0,2≤R.z2 v c:=by
  intro c hc
  by_cases hcy:c=Y
  ·subst c; omega
  ·rw [hcountOther c hc hcy]; exact hD.numerical.min_two c (hcold c hc)
 have hN:R.z78 v:=by
  refine ⟨hmin,?_,?_,?_⟩
  ·intro c hc hd
   by_cases hcy:c=Y
   ·subst c; exact (hdonor hd).2
   ·rw [hcountOther c hc hcy,(hother c hc hcy).2.1]
    exact hD.numerical.capacity c (hcold c hc) (by rwa [(hother c hc hcy).1] at hd)
  ·intro c hc d hd
   by_cases hcy:c=Y
   ·subst c; exact hentryY d hd
   ·rw [(hother c hc hcy).2.1] at hd
    exact hD.numerical.entry_lt c (hcold c hc) d hd
  ·intro c hc hp3
   by_cases hcy:c=Y
   ·subst c
    have hclean:=hD.numerical.z104 W v hW.2 hY (by omega)
    have hh:=hB.2.2.1
    have hb':=hB.2.1
    exact max_le (by norm_num) (by linarith)
   ·rw [(hother c hc hcy).1]
    exact hD.numerical.three_deficit c (hcold c hc) ((hcountOther c hc hcy).symm.trans hp3)
 have hprot:∀c∈R.z0,R.z3 v c<1→ R.z20 v c (4/9):=by
  intro c hc hd
  by_cases hcy:c=Y
  ·subst c; exact (hdonor hd).1
  ·exact (hother c hc hcy).2.2 (hD.protection c (hcold c hc) (by rwa [(hother c hc hcy).1] at hd))
 have hwater:R.z18 v<(1/27:ℝ):=(W.z146 R v v hsub
  (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt hD.water_lt
 have hmaxR:z10 R.live.toList v 0<(5/9:ℝ):=by
  change z10 (Q.live\Q.solids X).toList v 0<_
  rw [z89]
  apply (z91 Q.live.toList v (fun e => !decide (e∈Q.solids X))
   (fun e he => hQ.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt
  simpa only [hI.live,z298] using! hD.largest_lt
 have htype:R.z149 v (k-1):=by
  by_cases hhigh:2*(k-1)<(R.z5 v).card
  ·exact Or.inl ⟨hRR,hhigh,hN,hwater,hprot,hmaxR⟩
  ·have heq:(R.z5 v).card=2*(k-1):=by
    have hh:2*(k-1)≤(R.z5 v).card:=hcounts.2.2.2
    omega
   have htwoCount:=R.z172 v hR.1 hRR
    (by rw [hcounts.2.1]; exact heq) hmin
   exact Or.inr ⟨heq,htwoCount,hRR,hN,hwater,hprot,hmaxR⟩
 exact ⟨hR,htype,hcounts.2.1,hcounts.2.2.1,hr.2.1,by linarith [hB.2.2.1,hB.2.1],hlen,hr.2.2.1⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z45.z308 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z247 v A.card=true) :
  ∃R:z1 Id C,W.z272 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z149 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,e,X,Y,ha,hee,haX,heY,hX,hY,hXY,haS,heP,hpX,hpY,har,_her,hlow,hmax⟩:=
  W.z778 v A.card hW.1 hD.representation hD.pebbles_gt htest
 have heS:=(W.z16 v Y e).mp heP |>.1
 have heL:=(W.z8 Y e).mp heS |>.1
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have hlate:z29 (z4 v W.live.toList) v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf htail
 have helate:v e<(7/27:ℝ):=by
  have hh:=W.z224 v w α i U (by omega) hα ho hn hv hf (le_refl (2*A.card))
  simpa only [z10,z29,hee,Option.map_some,Option.getD_some] using! hh
 have hsX:(W.solids X).card=2:=by rw [←W.z65 v hD.representation]; exact hpX
 have hsum:(∑q∈W.solids X,v q)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.solids X) (f:=v) (g:=fun _ => (1/3:ℝ))
   (fun q hq => hmax q ((W.z8 X q).mp hq).1)
  simpa only [Finset.sum_const,nsmul_eq_mul,hsX,Nat.cast_ofNat,mul_one_div] using! hh
 have hsmall:(∑q∈W.solids X,v q)+v e<(25/27:ℝ):=by linarith
 obtain ⟨hlen,hdef,hsingle⟩:=z58.z415 W v hW (kind:=.z87)
  (hD.z87 W v) X hX hpX
 obtain ⟨_hd0,_hpay,hM,hvalue,_hfluid,_hlenM⟩:=
  W.z581 v X Y e hW hX hY hXY heP hlen hdef hsingle hsmall
 let M:=W.z90 v X Y e
 have hMR:M.z25 v:=W.z371 v X Y e hD.representation heP
 have hpMX:M.z2 v X=3:=by
  have hh:=(W.z344 v X Y e hXY heP).1
  change M.z2 v X=_ at hh
  omega
 have hsolMX:=(W.z462 v X Y e hXY heS).1
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 have heM:e∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_self _ _
 have hcardM:(M.solids X).card=3:=by rw [←M.z65 v hMR]; exact hpMX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=M.z265 v X a haM hcardM har
 have hp:∀q∈M.solids X,IsPebble v q:=by
  intro q hq
  have hh:=(M.z8 X q).mp hq
  exact (hMR q hh.1).mp ⟨X,hh.2⟩
 have hpa:=hp a haM
 have hpb:=hp b (by simp [hs])
 have hpc:=hp c (by simp [hs])
 have hea:e≠a:=by
  intro heq
  have heSX:e∈W.solids X:=heq ▸ haS
  exact Finset.disjoint_left.mp (W.z35 hXY) heSX heS
 have hebc:e=b∨e=c:=by
  have hh:e=a∨e=b∨e=c:=by simpa [hs] using! heM
  exact hh.resolve_left hea
 have hclate:v c<(7/27:ℝ):=by
  rcases hebc with heb | hec
  ·exact (M.z140 v b c
    ((M.z8 X b).mp (by simp [hs])).1
    ((M.z8 X c).mp (by simp [hs])).1 hbcr.le).trans_lt (heb ▸ helate)
  ·exact hec ▸ helate
 let ids:=z4 v W.live.toList
 have hwhole:∀q∈M.live,IsPebble v q→ ∃Z,M.location q=some Z:=
  fun q hq hp => (hMR q hq).mpr hp
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨((25/27:ℝ)<M.z3 v X∧M.z20 v X (4/9:ℝ)):=
  Or.inl ⟨hvalue,hclate⟩
 obtain ⟨hQ,hI,_hQsol,_hbL,_hcL,_hpb',_hpc',_hrb',_hrc',_hb0,_hbc',hQfluid,_hif,hSkeleton⟩:=
  M.z318 v X ids a b c ell t rfl hM hX hs hpa hpb hpc har hbr hbcr
   he0 het hwhole hmax hlate (4/9:ℝ) le_rfl hfund
 let Q:=M.z74 v X ids ell t b c
 obtain ⟨hR,hType,hCard,hP,_hNet,_hGain,_hLength,_hLists⟩:=
  hD.z575 W Q v hW hc X Y e
   (v a+v (z50 ids ell b)+v (z50 ids t c))
   hX hY hXY hpX hpY heP hI hQ hQfluid (hSkeleton hclate) hmax
 obtain ⟨_hR,hRv,_hRc,_hRl,hReg,_⟩:=M.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hM hX hY hXY hs hpa hpb hpc har hbr hbcr he0 het hwhole hmax hlate
   (4/9:ℝ) le_rfl hfund
 let R:=M.z84 v X Y ids ell t b c
 have htrace:W.z272 v A.card ell t R:=⟨a,e,X,Y,b,c,ha,hee,haX,heY,hpX,hpY,rfl⟩
 have hRegM:M.registry=W.registry:=
  (W.z349 v X Y e hW.2 hXY heS).2.2.2.2.2.2.1
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 refine ⟨R,htrace,hR,hRv,?_,?_,hReg.trans hRegM,htrace.z199 W R v A.card ell t,hP⟩
 ·simpa only [hnext] using! hType
 ·simpa only [hnext] using! hCard
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z32.z575 (W Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hD:W.z32 v k γ) (hW:W.z6 v)
  (hc:W.z0.card=k) (X Y:C) (q a:Id) (s:ℝ)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=2) (hpY:3≤W.z2 v Y)
  (hq:q∈W.pebbles v Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hfluid:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hs:s<(25/27:ℝ)) (hmax:∀e∈W.live,v e≤(1/3:ℝ))
  (ha:a∈Q.solids X) (har:(z4 v W.live.toList).idxOf a=0) :
  let R:=Q.z51 v X Y
  R.z6 v∧R.z150 v (k-1) γ∧
   R.z0.card=k-1∧(R.z5 v).card+3=(W.z5 v).card∧
   R.z3 v Y=W.z3 v Y+W.z3 v X-s∧
   (1/54:ℝ)<R.z3 v Y-W.z3 v Y∧
   (R.deficits Y).length≤(W.deficits Y).length∧
   R.deficits Y=z34
    (z34 (W.deficits Y) (W.z3 v Y-z128 (W.deficits X)))
    (W.z3 v Y-z128 (W.deficits X)+Q.fluid X):=by
 classical
 let M:=W.z90 v X Y q
 let R:=Q.z51 v X Y
 let δ:=z128 (W.deficits X)
 have hqs:=(W.z16 v Y q).mp hq |>.1
 have hp:=W.z349 v X Y q hW.2 hXY hqs
 have hpcount:=W.z344 v X Y q hXY hq
 have hpMX:M.z2 v X=3:=by have hh:=hpcount.1; change M.z2 v X=_ at hh; omega
 have hcounts:=hI.z302 Y hQ hX hY hXY hc hD.pebbles_gt hpMX
 have hR:R.z6 v:=hcounts.1
 have hQX:X∈Q.z0:=hI.z0 ▸ hX
 have hQY:Y∈Q.z0:=hI.z0 ▸ hY
 have hdel:=Q.z263 v X Y hQ hQX hQY hXY
 have hRY:Y∈R.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hQY⟩
 have hMR:M.z25 v:=W.z371 v X Y q hD.representation hq
 have hQR:=hI.z315 hMR
 have hRR:R.z25 v:=Q.z200 v X _ _ _ hQR
 have hsub:R.live⊆W.live:=by
  intro e he
  have heQ:=(Finset.mem_sdiff.mp he).1
  simpa only [hI.live,z298] using! heQ
 have hcold:∀c∈R.z0,c∈W.z0:=by
  intro c hc
  have hh:=Finset.mem_of_mem_erase hc
  simpa only [hI.z0,z721] using! hh
 have hcX:∀c∈R.z0,c≠X:=fun _ hc => (Finset.mem_erase.mp hc).1
 have hcount:∀c∈R.z0,R.z2 v c=M.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hdel.2.2.2.2.2 c hc).1]
  exact hI.pebbleCounts c
 have hcountY:R.z2 v Y+1=W.z2 v Y:=by
  rw [hcount Y hRY]
  exact hpcount.2.1
 have hcountOther:∀c∈R.z0,c≠Y→ R.z2 v c=W.z2 v c:=by
  intro c hc hcY
  rw [hcount c hc]
  exact hpcount.2.2 c (hcX c hc) hcY
 have hother:∀c∈R.z0,c≠Y→
   R.z3 v c=W.z3 v c∧R.deficits c=W.deficits c∧
   (W.z20 v c (z42 γ)→ R.z20 v c (z42 γ)):=by
  intro c hc hcY
  have hmc:=hp.2.2.2.2.2.2.2 c (hcold c hc) (hcX c hc) hcY
  have hdc:=hdel.2.2.2.2.2 c hc
  refine ⟨?_,?_,?_⟩
  ·rw [hdc.2.2.1,hI.values c,hmc.2.2.1]
   simp [z21,hcY]
  ·rw [hdc.2.2.2.1,hI.lists c (show c∈M.z0 from hcold c hc),hmc.2.2.2,
    hI.values c,hmc.2.2.1]
   simp only [z21,if_neg hcY,add_zero]
   exact (z319 _ _ _ (hW.2 c (hcold c hc))).2.2.2 rfl
  ·intro hprot
   have hMprot:M.z20 v c (z42 γ):=by
    change Nonempty (z98 (M.solids c) (M.fluid c) v (z42 γ))
    rw [show M.solids c=W.solids c from hmc.1,show M.fluid c=W.fluid c from hmc.2.1]
    exact hprot
   exact hdc.2.2.2.2.2 _ (hI.protection c (hcX c hc) _ hMprot)
 have hb:=z58.z415 W v hW (kind:=.z82)
  (hD.z82 W v hW) X hX hpX
 have hd:=z679 _ _ (hW.2 X hX) hb.1 hb.2.1 hb.2.2
 have hd0:0≤δ:=hd.1
 have hdcap:δ<(2/27:ℝ):=by
  have hle:=hd.2.1
  rw [(hW.2 X hX).2] at hle
  have hh:=hD.two_deficit X hX hpX
  dsimp [δ]
  linarith
 have hvX:(17/18:ℝ)≤W.z3 v X:=by
  have hh:=hD.two_deficit X hX hpX
  have hl:1-W.z3 v X≤z26 (W.z3 v X):=le_max_right _ _
  linarith
 have hr:=z582 W Q v X Y q s hW hX hY hXY hqs hI hQ hfluid
 have hg:=z1064 W Q v X Y q s hW hX hY hXY hqs hI hQ hfluid hd0 (by linarith)
 have hgain:∀c∈R.z0,W.z3 v c≤R.z3 v c:=by
  intro c hc
  by_cases hcy:c=Y
  ·subst c; exact hg.2.1.le
  ·exact (hother c hc hcy).1.ge
 have hdefle:∀c∈R.z0,z26 (R.z3 v c)≤z26 (W.z3 v c):=
  fun c hc => max_le_max le_rfl (sub_le_sub_left (hgain c hc) 1)
 have hlen:∀c∈R.z0,(R.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  by_cases hcy:c=Y
  ·subst c; exact hg.2.2
  ·rw [(hother c hc hcy).2.1]
 have hentryY:∀d∈R.deficits Y,d<(2/27:ℝ):=by
  rw [hr.2.2.1]
  exact z810 _ _ _ _ _ (hW.2 Y hY) hd0 hdcap
   (hQ.1.z43 X hQX) (hD.numerical.entry_lt Y hY)
 have hmin:∀c∈R.z0,2≤R.z2 v c:=by
  intro c hc
  by_cases hcy:c=Y
  ·subst c; omega
  ·rw [hcountOther c hc hcy]; exact hD.numerical.min_two c (hcold c hc)
 have hN:R.z78 v:=by
  refine ⟨hmin,?_,?_,?_⟩
  ·intro c hc hdef
   have hcap:=hD.numerical.capacity c (hcold c hc) ((hgain c hc).trans_lt hdef)
   have hl:=hlen c hc
   by_cases hcy:c=Y
   ·subst c; omega
   ·rw [hcountOther c hc hcy]; omega
  ·intro c hc d hd
   by_cases hcy:c=Y
   ·subst c; exact hentryY d hd
   ·rw [(hother c hc hcy).2.1] at hd
    exact hD.numerical.entry_lt c (hcold c hc) d hd
  ·intro c hc _
   exact (hdefle c hc).trans (hD.z630 W v hW (hcold c hc))
 have htwo:∀c∈R.z0,R.z2 v c=2→ z26 (R.z3 v c)≤(1/18:ℝ):=by
  intro c hc _
  exact (hdefle c hc).trans (hD.z630 W v hW (hcold c hc))
 have hthree:∀c∈R.z0,R.z2 v c=3→ z26 (R.z3 v c)≤ z187 γ:=by
  intro c hc hpc
  by_cases hcy:c=Y
  ·subst c
   have hclean:=hD.numerical.z104 W v hW.2 hY (by omega)
   rw [(z71 _).mpr (hclean.trans (hgain Y hRY))]
   have hh:=(z107 γ hD.gamma_ge).2.2.1
   linarith
  ·exact (hdefle c hc).trans (hD.three_deficit c (hcold c hc) ((hcountOther c hc hcy).symm.trans hpc))
 have hprotY:R.z3 v Y<1→ R.z20 v Y (z42 γ):=by
  intro hdef
  have hdefold:=(hgain Y hRY).trans_lt hdef
  have hp3:W.z2 v Y=3:=by
   have hh:=(hD.numerical.z242 W v hW hY hdefold).1
   omega
  have hpR:R.z2 v Y=2:=by omega
  have htotal:2*z42 γ≤R.z3 v Y:=by
   have hh:=hD.three_deficit Y hY hp3
   have hl:1-W.z3 v Y≤z26 (W.z3 v Y):=le_max_right _ _
   have ht:=(z107 γ hD.gamma_ge).2.1
   unfold z187 at hh
   linarith [hgain Y hRY]
  have hcardR:(R.solids Y).card=2:=by rw [←R.z65 v hRR]; exact hpR
  obtain ⟨b,c,hbc,hsol⟩:=Finset.card_eq_two.mp hcardR
  have hs:∀e∈R.solids Y,IsPebble v e∧v e≤ z42 γ:=by
   intro e he
   have heL:=(R.z8 Y e).mp he
   refine ⟨(hRR e heL.1).mp ⟨Y,heL.2⟩,?_⟩
   have hv:=hmax e (hsub heL.1)
   have ht:=(z107 γ hD.gamma_ge).1
   linarith
  exact R.z497 v Y b c (z42 γ) hbc hsol
   (hs b (by simp [hsol])).1 (hs c (by simp [hsol])).1
   (hs b (by simp [hsol])).2 (hs c (by simp [hsol])).2 htotal
 have hprot:∀c∈R.z0,R.z3 v c<1→ R.z20 v c (z42 γ):=by
  intro c hc hd
  by_cases hcy:c=Y
  ·subst c; exact hprotY hd
  ·exact (hother c hc hcy).2.2 (hD.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
 have hwater:R.z18 v<(4/27:ℝ):=(W.z146 R v v hsub
  (fun _ _ => le_rfl) (fun _ _ _ => rfl)).trans_lt hD.water_lt
 have hmaxR:z10 R.live.toList v 0<1-z42 γ:=by
  change z10 (Q.live\Q.solids X).toList v 0<_
  rw [z89]
  apply (z91 Q.live.toList v (fun e => !decide (e∈Q.solids X))
   (fun e he => hQ.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt
  simpa only [hI.live,z298] using! hD.largest_lt
 have htype:R.z150 v (k-1) γ:=by
  by_cases hhigh:2*(k-1)<(R.z5 v).card
  ·have hk0:0<k:=by rw [←hc]; exact Finset.card_pos.mpr ⟨X,hX⟩
   have hfront:=hD.frontier.z210 W R v v (by linarith [hD.gamma_ge]) hsub
    (fun _ _ => le_rfl) (z197 _ _ _)
    ⟨a,by simpa only [hI.live,z298] using! ((Q.z8 X a).mp ha).1,
     by simp [R,z51,z11,z115,ha],by omega⟩
   exact Or.inl ⟨hD.gamma_ge,hRR,hhigh,hN,hwater,hprot,hmaxR,htwo,hthree,hfront⟩
  ·have heq:(R.z5 v).card=2*(k-1):=by
    have hh:2*(k-1)≤(R.z5 v).card:=hcounts.2.2.2
    omega
   have htwoCount:=R.z172 v hR.1 hRR
    (by rw [hcounts.2.1]; exact heq) hmin
   exact Or.inr ⟨hD.gamma_ge,heq,htwoCount,hRR,hN,hwater,hprot,hmaxR,htwo,hthree⟩
 refine ⟨hR,htype,hcounts.2.1,hcounts.2.2.1,hr.2.1,?_,hg.2.2,hr.2.2.1⟩
 rw [hr.2.1]
 linarith
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z32.z308 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z247 v A.card=true) :
  ∃R:z1 Id C,W.z272 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z150 v nextA.card γ∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,e,X,Y,ha,hee,haX,heY,hX,hY,hXY,haS,heP,hpX,hpY,har,_her,hlow,hmax⟩:=
  W.z778 v A.card hW.1 hD.representation hD.pebbles_gt htest
 have heS:=(W.z16 v Y e).mp heP |>.1
 have heL:=(W.z8 Y e).mp heS |>.1
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have hlate:z29 (z4 v W.live.toList) v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf htail
 have helate:v e<(7/27:ℝ):=by
  have hh:=W.z224 v w α i U (by omega) hα ho hn hv hf (le_refl (2*A.card))
  simpa only [z10,z29,hee,Option.map_some,Option.getD_some] using! hh
 have hsX:(W.solids X).card=2:=by rw [←W.z65 v hD.representation]; exact hpX
 have hsum:(∑q∈W.solids X,v q)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.solids X) (f:=v) (g:=fun _ => (1/3:ℝ))
   (fun q hq => hmax q ((W.z8 X q).mp hq).1)
  simpa only [Finset.sum_const,nsmul_eq_mul,hsX,Nat.cast_ofNat,mul_one_div] using! hh
 have hsmall:(∑q∈W.solids X,v q)+v e<(25/27:ℝ):=by linarith
 obtain ⟨hlen,hdef,hsingle⟩:=z58.z415 W v hW (kind:=.z82)
  (hD.z82 W v hW) X hX hpX
 obtain ⟨_hd0,_hpay,hM,hvalue,_hfluid,_hlenM⟩:=
  W.z581 v X Y e hW hX hY hXY heP hlen hdef hsingle hsmall
 let M:=W.z90 v X Y e
 have hMR:M.z25 v:=W.z371 v X Y e hD.representation heP
 have hpMX:M.z2 v X=3:=by
  have hh:=(W.z344 v X Y e hXY heP).1
  change M.z2 v X=_ at hh
  omega
 have hsolMX:=(W.z462 v X Y e hXY heS).1
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 have heM:e∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_self _ _
 have hcardM:(M.solids X).card=3:=by rw [←M.z65 v hMR]; exact hpMX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=M.z265 v X a haM hcardM har
 have hp:∀q∈M.solids X,IsPebble v q:=by
  intro q hq
  have hh:=(M.z8 X q).mp hq
  exact (hMR q hh.1).mp ⟨X,hh.2⟩
 have hpa:=hp a haM
 have hpb:=hp b (by simp [hs])
 have hpc:=hp c (by simp [hs])
 have hea:e≠a:=by
  intro heq
  have heSX:e∈W.solids X:=heq ▸ haS
  exact Finset.disjoint_left.mp (W.z35 hXY) heSX heS
 have hebc:e=b∨e=c:=by
  have hh:e=a∨e=b∨e=c:=by simpa [hs] using! heM
  exact hh.resolve_left hea
 have hclate:v c<(7/27:ℝ):=by
  rcases hebc with heb | hec
  ·exact (M.z140 v b c
    ((M.z8 X b).mp (by simp [hs])).1
    ((M.z8 X c).mp (by simp [hs])).1 hbcr.le).trans_lt (heb ▸ helate)
  ·exact hec ▸ helate
 let ids:=z4 v W.live.toList
 have hwhole:∀q∈M.live,IsPebble v q→ ∃Z,M.location q=some Z:=
  fun q hq hp => (hMR q hq).mpr hp
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨((25/27:ℝ)<M.z3 v X∧M.z20 v X (z42 γ)):=
  Or.inl ⟨hvalue,hclate⟩
 obtain ⟨hQ,hI,hQsol,_hbL,_hcL,_hpb',_hpc',_hrb',_hrc',_hb0,_hbc',hQfluid,_hif,hSkeleton⟩:=
  M.z318 v X ids a b c ell t rfl hM hX hs hpa hpb hpc har hbr hbcr
   he0 het hwhole hmax hlate (z42 γ) (z107 γ hD.gamma_ge).1 hfund
 let Q:=M.z74 v X ids ell t b c
 have haQ:a∈Q.solids X:=by rw [hQsol]; exact Finset.mem_insert_self _ _
 obtain ⟨hR,hType,hCard,hP,_hNet,_hGain,_hLength,_hLists⟩:=
  hD.z575 W Q v hW hc X Y e a
   (v a+v (z50 ids ell b)+v (z50 ids t c))
   hX hY hXY hpX hpY heP hI hQ hQfluid (hSkeleton hclate) hmax haQ har
 obtain ⟨_hR,hRv,_hRc,_hRl,hReg,_⟩:=M.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hM hX hY hXY hs hpa hpb hpc har hbr hbcr he0 het hwhole hmax hlate
   (z42 γ) (z107 γ hD.gamma_ge).1 hfund
 let R:=M.z84 v X Y ids ell t b c
 have htrace:W.z272 v A.card ell t R:=⟨a,e,X,Y,b,c,ha,hee,haX,heY,hpX,hpY,rfl⟩
 have hRegM:M.registry=W.registry:=
  (W.z349 v X Y e hW.2 hXY heS).2.2.2.2.2.2.1
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 refine ⟨R,htrace,hR,hRv,?_,?_,hReg.trans hRegM,htrace.z199 W R v A.card ell t,hP⟩
 ·simpa only [hnext] using! hType
 ·simpa only [hnext] using! hCard
def z609 (W:z1 Id C) (v:Id→ ℝ) (k ell t:ℕ)
  (R:z1 Id C):Prop:=
 ∃M,W.z538 M v k∧M.z272 v k ell t R
theorem z62.z570 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z314 v A.card=true) :
  ∃R:z1 Id C,W.z609 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z207 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨M,Z,hprep,hM,hef,hmode,ht⟩:=h.z569 W v hW hc htest
 have hMv:M.z7 v w i U:=by simpa only [z7,hef.live] using! hv
 have hMc:M.z0.card=A.card:=by rw [hef.z0]; exact hc
 obtain ⟨R,htrace,hR,hRv,hmodeR,hRc,hreg,hL,hP⟩:=
  hmode.z308 M v step ell t hranks i hi hα ho hn hM hMc hMv hk ht
 refine ⟨R,⟨M,hprep,htrace⟩,hR,hRv,hmodeR,hRc,hreg.trans hef.registry,?_,?_⟩
 ·simpa only [hef.live] using! hL
 ·simpa only [z5,hef.live] using! hP
theorem z45.z570 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z314 v A.card=true) :
  ∃R:z1 Id C,W.z609 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z149 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨M,Z,hprep,hM,hef,hmode,ht⟩:=h.z569 W v hW hc htest
 have hMv:M.z7 v w i U:=by simpa only [z7,hef.live] using! hv
 have hMc:M.z0.card=A.card:=by rw [hef.z0]; exact hc
 obtain ⟨R,htrace,hR,hRv,hmodeR,hRc,hreg,hL,hP⟩:=
  hmode.z308 M v step ell t hranks i hi hα ho hn hM hMc hMv hk ht
 refine ⟨R,⟨M,hprep,htrace⟩,hR,hRv,hmodeR,hRc,hreg.trans hef.registry,?_,?_⟩
 ·simpa only [hef.live] using! hL
 ·simpa only [z5,hef.live] using! hP
theorem z32.z570 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (h:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z314 v A.card=true) :
  ∃R:z1 Id C,W.z609 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z150 v nextA.card γ∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨M,Z,hprep,hM,hef,hmode,ht⟩:=h.z569 W v hW hc htest
 have hMv:M.z7 v w i U:=by simpa only [z7,hef.live] using! hv
 have hMc:M.z0.card=A.card:=by rw [hef.z0]; exact hc
 obtain ⟨R,htrace,hR,hRv,hmodeR,hRc,hreg,hL,hP⟩:=
  hmode.z308 M v step ell t hranks i hi hα ho hn hM hMc hMv hk ht
 refine ⟨R,⟨M,hprep,htrace⟩,hR,hRv,hmodeR,hRc,hreg.trans hef.registry,?_,?_⟩
 ·simpa only [hef.live] using! hL
 ·simpa only [z5,hef.live] using! hP
theorem z45.z404 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z341 v A.card=true) :
  ∃R:z1 Id C,W.z289 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z149 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,e,X,ha,hee,haX,heX,hX,haS,heP,hpX,har,her,hlow,hmax⟩:=
  W.z779 v A.card hW.1 hD.representation hD.pebbles_gt htest
 obtain ⟨Y,q,hfirst,hY,hXY,hpY,hq,_hqr,hqsmall,_hfirstTrace⟩:=
  W.z744 v hW.1 hD.representation hc hD.pebbles_gt X hpX
 have heS:=(W.z16 v X e).mp heP |>.1
 have hqS:=(W.z16 v Y q).mp hq |>.1
 have hqL:=(W.z8 Y q).mp hqS |>.1
 have hea:e≠a:=by
  intro heq
  have hh:=congrArg (z4 v W.live.toList).idxOf heq
  rw [har,her] at hh
  omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have hlate:z29 (z4 v W.live.toList) v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf htail
 have helate:v e<(7/27:ℝ):=by
  have hh:=W.z224 v w α i U (by omega) hα ho hn hv hf (le_refl (2*A.card))
  simpa only [z10,z29,hee,Option.map_some,Option.getD_some] using! hh
 have hsX:(W.solids X).card=2:=by rw [←W.z65 v hD.representation]; exact hpX
 have hsXae:W.solids X={a,e}:=by
  apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset haS (Finset.singleton_subset_iff.mpr heS)) ?_).symm
  simp only [hsX,Finset.card_pair hea.symm]
  omega
 have hsmall:(∑r∈W.solids X,v r)+v q<(25/27:ℝ):=by
  rw [hsXae,Finset.sum_pair hea.symm]
  have hqv:=hmax q hqL
  linarith
 obtain ⟨hlen,hdef,hsingle⟩:=z58.z415 W v hW (kind:=.z87)
  (hD.z87 W v) X hX hpX
 obtain ⟨_hd0,_hpay,hM,hvalue,_hfluid,_hlenM⟩:=
  W.z581 v X Y q hW hX hY hXY hq hlen hdef hsingle hsmall
 let M:=W.z90 v X Y q
 have hMR:M.z25 v:=W.z371 v X Y q hD.representation hq
 have hpMX:M.z2 v X=3:=by
  have hh:=(W.z344 v X Y q hXY hq).1
  change M.z2 v X=_ at hh
  omega
 have hsolMX:=(W.z462 v X Y q hXY hqS).1
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 have heM:e∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem heS
 have hcardM:(M.solids X).card=3:=by rw [←M.z65 v hMR]; exact hpMX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=M.z265 v X a haM hcardM har
 have hp:∀q∈M.solids X,IsPebble v q:=by
  intro q hq
  have hh:=(M.z8 X q).mp hq
  exact (hMR q hh.1).mp ⟨X,hh.2⟩
 have hpa:=hp a haM
 have hpb:=hp b (by simp [hs])
 have hpc:=hp c (by simp [hs])
 have hebc:e=b∨e=c:=by
  have hh:e=a∨e=b∨e=c:=by simpa [hs] using! heM
  exact hh.resolve_left hea
 have hclate:v c<(7/27:ℝ):=by
  rcases hebc with heb | hec
  ·exact (M.z140 v b c
    ((M.z8 X b).mp (by simp [hs])).1
    ((M.z8 X c).mp (by simp [hs])).1 hbcr.le).trans_lt (heb ▸ helate)
  ·exact hec ▸ helate
 let ids:=z4 v W.live.toList
 have hwhole:∀q∈M.live,IsPebble v q→ ∃Z,M.location q=some Z:=
  fun q hq hp => (hMR q hq).mpr hp
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨((25/27:ℝ)<M.z3 v X∧M.z20 v X (4/9:ℝ)):=
  Or.inl ⟨hvalue,hclate⟩
 obtain ⟨hQ,hI,_hQsol,_hbL,_hcL,_hpb',_hpc',_hrb',_hrc',_hb0,_hbc',hQfluid,_hif,hSkeleton⟩:=
  M.z318 v X ids a b c ell t rfl hM hX hs hpa hpb hpc har hbr hbcr
   he0 het hwhole hmax hlate (4/9:ℝ) le_rfl hfund
 let Q:=M.z74 v X ids ell t b c
 obtain ⟨hR,hType,hCard,hP,_hNet,_hGain,_hLength,_hLists⟩:=
  hD.z575 W Q v hW hc X Y q
   (v a+v (z50 ids ell b)+v (z50 ids t c))
   hX hY hXY hpX hpY hq hI hQ hQfluid (hSkeleton hclate) hmax
 obtain ⟨_hR,hRv,_hRc,_hRl,hReg,_⟩:=M.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hM hX hY hXY hs hpa hpb hpc har hbr hbcr he0 het hwhole hmax hlate
   (4/9:ℝ) le_rfl hfund
 let R:=M.z84 v X Y ids ell t b c
 have htrace:W.z289 v A.card ell t R:=⟨a,e,X,Y,q,b,c,ha,hee,haX,heX,hpX,hfirst,hq,hqsmall,rfl⟩
 have hRegM:M.registry=W.registry:=
  (W.z349 v X Y q hW.2 hXY hqS).2.2.2.2.2.2.1
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 refine ⟨R,htrace,hR,hRv,?_,?_,hReg.trans hRegM,htrace.z199 W R v A.card ell t,hP⟩
 ·simpa only [hnext] using! hType
 ·simpa only [hnext] using! hCard
theorem z32.z404 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z341 v A.card=true) :
  ∃R:z1 Id C,W.z289 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z150 v nextA.card γ∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 obtain ⟨a,e,X,ha,hee,haX,heX,hX,haS,heP,hpX,har,her,hlow,hmax⟩:=
  W.z779 v A.card hW.1 hD.representation hD.pebbles_gt htest
 obtain ⟨Y,q,hfirst,hY,hXY,hpY,hq,_hqr,hqsmall,_hfirstTrace⟩:=
  W.z744 v hW.1 hD.representation hc hD.pebbles_gt X hpX
 have heS:=(W.z16 v X e).mp heP |>.1
 have hqS:=(W.z16 v Y q).mp hq |>.1
 have hqL:=(W.z8 Y q).mp hqS |>.1
 have hea:e≠a:=by
  intro heq
  have hh:=congrArg (z4 v W.live.toList).idxOf heq
  rw [har,her] at hh
  omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have hlate:z29 (z4 v W.live.toList) v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf htail
 have helate:v e<(7/27:ℝ):=by
  have hh:=W.z224 v w α i U (by omega) hα ho hn hv hf (le_refl (2*A.card))
  simpa only [z10,z29,hee,Option.map_some,Option.getD_some] using! hh
 have hsX:(W.solids X).card=2:=by rw [←W.z65 v hD.representation]; exact hpX
 have hsXae:W.solids X={a,e}:=by
  apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset haS (Finset.singleton_subset_iff.mpr heS)) ?_).symm
  simp only [hsX,Finset.card_pair hea.symm]
  omega
 have hsmall:(∑r∈W.solids X,v r)+v q<(25/27:ℝ):=by
  rw [hsXae,Finset.sum_pair hea.symm]
  have hqv:=hmax q hqL
  linarith
 obtain ⟨hlen,hdef,hsingle⟩:=z58.z415 W v hW (kind:=.z82)
  (hD.z82 W v hW) X hX hpX
 obtain ⟨_hd0,_hpay,hM,hvalue,_hfluid,_hlenM⟩:=
  W.z581 v X Y q hW hX hY hXY hq hlen hdef hsingle hsmall
 let M:=W.z90 v X Y q
 have hMR:M.z25 v:=W.z371 v X Y q hD.representation hq
 have hpMX:M.z2 v X=3:=by
  have hh:=(W.z344 v X Y q hXY hq).1
  change M.z2 v X=_ at hh
  omega
 have hsolMX:=(W.z462 v X Y q hXY hqS).1
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 have heM:e∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem heS
 have hcardM:(M.solids X).card=3:=by rw [←M.z65 v hMR]; exact hpMX
 obtain ⟨b,c,hs,hbr,hbcr⟩:=M.z265 v X a haM hcardM har
 have hp:∀q∈M.solids X,IsPebble v q:=by
  intro q hq
  have hh:=(M.z8 X q).mp hq
  exact (hMR q hh.1).mp ⟨X,hh.2⟩
 have hpa:=hp a haM
 have hpb:=hp b (by simp [hs])
 have hpc:=hp c (by simp [hs])
 have hebc:e=b∨e=c:=by
  have hh:e=a∨e=b∨e=c:=by simpa [hs] using! heM
  exact hh.resolve_left hea
 have hclate:v c<(7/27:ℝ):=by
  rcases hebc with heb | hec
  ·exact (M.z140 v b c
    ((M.z8 X b).mp (by simp [hs])).1
    ((M.z8 X c).mp (by simp [hs])).1 hbcr.le).trans_lt (heb ▸ helate)
  ·exact hec ▸ helate
 let ids:=z4 v W.live.toList
 have hwhole:∀q∈M.live,IsPebble v q→ ∃Z,M.location q=some Z:=
  fun q hq hp => (hMR q hq).mpr hp
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨((25/27:ℝ)<M.z3 v X∧M.z20 v X (z42 γ)):=
  Or.inl ⟨hvalue,hclate⟩
 obtain ⟨hQ,hI,hQsol,_hbL,_hcL,_hpb',_hpc',_hrb',_hrc',_hb0,_hbc',hQfluid,_hif,hSkeleton⟩:=
  M.z318 v X ids a b c ell t rfl hM hX hs hpa hpb hpc har hbr hbcr
   he0 het hwhole hmax hlate (z42 γ) (z107 γ hD.gamma_ge).1 hfund
 let Q:=M.z74 v X ids ell t b c
 have haQ:a∈Q.solids X:=by rw [hQsol]; exact Finset.mem_insert_self _ _
 obtain ⟨hR,hType,hCard,hP,_hNet,_hGain,_hLength,_hLists⟩:=
  hD.z575 W Q v hW hc X Y q a
   (v a+v (z50 ids ell b)+v (z50 ids t c))
   hX hY hXY hpX hpY hq hI hQ hQfluid (hSkeleton hclate) hmax haQ har
 obtain ⟨_hR,hRv,_hRc,_hRl,hReg,_⟩:=M.z352 v X Y ids a b c ell t
  step hranks i ho hn hv rfl hM hX hY hXY hs hpa hpb hpc har hbr hbcr he0 het hwhole hmax hlate
   (z42 γ) (z107 γ hD.gamma_ge).1 hfund
 let R:=M.z84 v X Y ids ell t b c
 have htrace:W.z289 v A.card ell t R:=⟨a,e,X,Y,q,b,c,ha,hee,haX,heX,hpX,hfirst,hq,hqsmall,rfl⟩
 have hRegM:M.registry=W.registry:=
  (W.z349 v X Y q hW.2 hXY hqS).2.2.2.2.2.2.1
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 refine ⟨R,htrace,hR,hRv,?_,?_,hReg.trans hRegM,htrace.z199 W R v A.card ell t,hP⟩
 ·simpa only [hnext] using! hType
 ·simpa only [hnext] using! hCard
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z62.z404 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hF:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z341 v A.card=true) :
  ∃R:z1 Id C,W.z289 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z207 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 obtain ⟨a,e,X,ha,hee,haX,heX,hX,haS,_heP,hpX,har,_her,hlow,hmax⟩:=
  W.z779 v A.card hW.1 hF.representation hF.pebbles_gt htest
 obtain ⟨Y,q,hfirst,hY,hXY,hpY,hq,_hqr,hqsmall,_hfirstTrace⟩:=
  W.z744 v hW.1 hF.representation hc hF.pebbles_gt X hpX
 obtain ⟨_hdelta,hM,hFM,hpM,_hpYM,hregM,_hvalues,hsolMX,_⟩:=
  hF.z924 W v hW X Y q hX hY hXY hpX hpY hq hmax
 let M:=W.z90 v X Y q
 have haM:a∈M.solids X:=by rw [hsolMX]; exact Finset.mem_insert_of_mem haS
 obtain ⟨b,c,hR,hRv,hRF,hRc,hRcard,hRp,hRreg,_hRl,_hReturn⟩:=
  hFM.z1134 M v step ell t hranks i hi hα ho hn hM hv hc hk X Y a hX hY hXY haM hpM har hlow
 let R:=M.z84 v X Y (z4 v W.live.toList) ell t b c
 have htrace:W.z289 v A.card ell t R:=⟨a,e,X,Y,q,b,c,ha,hee,haX,heX,hpX,hfirst,hq,hqsmall,rfl⟩
 exact ⟨R,htrace,hR,hRv,hRF,hRcard,hRreg.trans hregM,htrace.z199 W R v A.card ell t,hRp⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
def z610 (W:z1 Id C) (v:Id→ ℝ) (k ell t:ℕ)
  (R:z1 Id C):Prop:=
 W.z289 v k ell t R∨W.z272 v k ell t R∨W.z609 v k ell t R
theorem z45.z410 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z408 v=true) :
  ∃R:z1 Id C,W.z610 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z149 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 rcases W.z781 v A.card hW.1 hD.representation hD.pebbles_gt hD.numerical.min_two htest with hin | hdir | hout
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z404 W v step ell t hranks i hi hα ho hn hW hc hv hk hin
  exact ⟨R,Or.inl hr,hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z308 W v step ell t hranks i hi hα ho hn hW hc hv hk hdir
  exact ⟨R,Or.inr (Or.inl hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z570 W v step ell t hranks i hi hα ho hn hW hc hv hk hout
  exact ⟨R,Or.inr (Or.inr hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
theorem z32.z410 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z408 v=true) :
  ∃R:z1 Id C,W.z610 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z150 v nextA.card γ∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 rcases W.z781 v A.card hW.1 hD.representation hD.pebbles_gt hD.numerical.min_two htest with hin | hdir | hout
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z404 W v step ell t hranks i hi hα ho hn hW hc hv hk hin
  exact ⟨R,Or.inl hr,hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z308 W v step ell t hranks i hi hα ho hn hW hc hv hk hdir
  exact ⟨R,Or.inr (Or.inl hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z570 W v step ell t hranks i hi hα ho hn hW hc hv hk hout
  exact ⟨R,Or.inr (Or.inr hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
theorem z62.z410 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (htest:W.z408 v=true) :
  ∃R:z1 Id C,W.z610 v A.card ell t R∧
   R.z6 v∧R.z7 v w i nextU∧R.z207 v nextA.card∧
   R.z0.card=nextA.card∧R.registry=W.registry∧R.live⊆W.live∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 rcases W.z781 v A.card hW.1 hD.representation hD.pebbles_gt hD.min_two htest with hin | hdir | hout
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z404 W v step ell t hranks i hi hα ho hn hW hc hv hk hin
  exact ⟨R,Or.inl hr,hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z308 W v step ell t hranks i hi hα ho hn hW hc hv hk hdir
  exact ⟨R,Or.inr (Or.inl hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
 ·obtain ⟨R,hr,hR,hRv,ht,hcR,hreg,hl,hP⟩:=
   hD.z570 W v step ell t hranks i hi hα ho hn hW hc hv hk hout
  exact ⟨R,Or.inr (Or.inr hr),hR,hRv,ht,hcR,hreg,hl,hP⟩
theorem z45.z409 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z45 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (hlow:z10 W.live.toList v 0≤(1/3:ℝ)) :
  (z37.z66 W).z102 v w i U A.card∨
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z149 v nextA.card∧R.z0.card=nextA.card∧
    R.registry=W.registry∧R.live⊆W.live∧(R.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hsolid:W.z56 v:=fun e he hp => (hD.representation e he).mpr hp
 obtain ⟨a,X,hX,haP,har⟩:=W.z378 v hW.1 hsolid (by have hh:=hD.pebbles_gt; omega)
 have ha:=(W.z16 v X a).mp haP |>.1
 have haL:=(W.z8 X a).mp ha |>.1
 have haSmall:v a≤(1/3:ℝ):=by
  have hh:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [haL])
  rw [har] at hh
  simpa only [z10,z29,hh,Option.map_some,Option.getD_some] using! hlow
 have hmax:∀e∈W.live,v e≤(1/3:ℝ):=fun e he =>
  (W.z140 v a e haL he (by rw [har]; omega)).trans haSmall
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have finish (Q:z1 Id C) (hQ:Q.z6 v) (hQD:Q.z45 v A.card)
   (hcl:Q.z0.card=A.card) (hQV:Q.z7 v w i U) (Z:C) (hZ:Z∈Q.z0)
   (haQ:a∈Q.solids Z) (harQ:(z4 v Q.live.toList).idxOf a=0)
   (hpZ:Q.z2 v Z=2∨Q.z2 v Z=3) :
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z149 v nextA.card∧R.z0.card=nextA.card∧
    R.registry=Q.registry∧R.live⊆Q.live∧(R.z5 v).card+3=(Q.z5 v).card:=by
  rcases hpZ with hp2 | hp3
  ·obtain ⟨R,htrace,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=
    hQD.z410 Q v step ell t hranks i hi hα ho hn hQ hcl hQV hk
     (Q.z782 v a Z haQ harQ haSmall hp2)
   exact ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩
  ·obtain ⟨Y,hY,b,c,hR,hRV,hRT,hct,hcR,hP,hreg⟩:=
    hQD.z427 Q v step Z a ell t hranks i hα ho hn hQ hQV hcl hk
     hZ haQ hp3 harQ haSmall he0 het htail hf
   exact ⟨_,hR,hRV,hRT,hcR,hreg,z231.z199 (.unprepared Q Z Y b c),hP⟩
 have hpX:=hD.numerical.min_two X hX
 by_cases hpXS:W.z2 v X≤3
 ·exact Or.inr (finish W hW hD hc hv X hX ha har (by omega))
 ·have hpXL:4≤W.z2 v X:=by omega
  cases hselect:W.z278 v with
  | none =>
   exact Or.inl (RegularCore.z440 W v w i U A.card hW.1 hc hv
    ⟨hD.numerical.min_two,hD.representation⟩ ((W.z493 v).mp hselect))
  | some Y =>
   obtain ⟨hY,hpY,_⟩:=W.z443 v Y hselect
   have hXY:X≠Y:=by rintro rfl; omega
   have hpYmin:=hD.numerical.min_two Y hY
   obtain ⟨y0,hy0⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Y).card by change 0<W.z2 v Y; omega)
   obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
   have hfirst:=W.z311 v a haL ((W.z16 v X a).mp haP).2 har
   obtain ⟨hQ,hQD,haQ,hcounts⟩:=hD.compress W v hW X Y a y hX hY hXY ha hfirst hy hpXL hpY hmax
   let Q:=W.z101 v X Y a y
   have hregQ:Q.registry=W.registry:=W.z215 v X Y {a} {y}
    (W.z139 v X a y) (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hy.1)
   have hsmallQ:Q.z2 v Y=2∨Q.z2 v Y=3:=by rw [hcounts Y]; omega
   obtain ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=finish Q hQ hQD hc hv Y hY haQ har hsmallQ
   exact Or.inr ⟨R,hR,hRV,hRT,hcR,hreg.trans hregQ,hl,hP⟩
theorem z32.z409 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) {γ:ℝ} (hD:W.z32 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (hlow:z10 W.live.toList v 0≤(1/3:ℝ)) :
  (z37.z66 W).z102 v w i U A.card∨
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z150 v nextA.card γ∧R.z0.card=nextA.card∧
    R.registry=W.registry∧R.live⊆W.live∧(R.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hsolid:W.z56 v:=fun e he hp => (hD.representation e he).mpr hp
 obtain ⟨a,X,hX,haP,har⟩:=W.z378 v hW.1 hsolid (by have hh:=hD.pebbles_gt; omega)
 have ha:=(W.z16 v X a).mp haP |>.1
 have haL:=(W.z8 X a).mp ha |>.1
 have haSmall:v a≤(1/3:ℝ):=by
  have hh:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [haL])
  rw [har] at hh
  simpa only [z10,z29,hh,Option.map_some,Option.getD_some] using! hlow
 have hmax:∀e∈W.live,v e≤(1/3:ℝ):=fun e he =>
  (W.z140 v a e haL he (by rw [har]; omega)).trans haSmall
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have finish (Q:z1 Id C) (hQ:Q.z6 v) (hQD:Q.z32 v A.card γ)
   (hcl:Q.z0.card=A.card) (hQV:Q.z7 v w i U) (Z:C) (hZ:Z∈Q.z0)
   (haQ:a∈Q.solids Z) (harQ:(z4 v Q.live.toList).idxOf a=0)
   (hpZ:Q.z2 v Z=2∨Q.z2 v Z=3) :
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z150 v nextA.card γ∧R.z0.card=nextA.card∧
    R.registry=Q.registry∧R.live⊆Q.live∧(R.z5 v).card+3=(Q.z5 v).card:=by
  rcases hpZ with hp2 | hp3
  ·obtain ⟨R,htrace,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=
    hQD.z410 Q v step ell t hranks i hi hα ho hn hQ hcl hQV hk
     (Q.z782 v a Z haQ harQ haSmall hp2)
   exact ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩
  ·obtain ⟨Y,hY,b,c,hR,hRV,hRT,hct,hcR,hP,hreg⟩:=
    hQD.z427 Q v step Z a ell t hranks i hα ho hn hQ hQV hcl hk
     hZ haQ hp3 harQ haSmall he0 het htail hf
   exact ⟨_,hR,hRV,hRT,hcR,hreg,z231.z199 (.unprepared Q Z Y b c),hP⟩
 have hpX:=hD.numerical.min_two X hX
 by_cases hpXS:W.z2 v X≤3
 ·exact Or.inr (finish W hW hD hc hv X hX ha har (by omega))
 ·have hpXL:4≤W.z2 v X:=by omega
  cases hselect:W.z278 v with
  | none =>
   exact Or.inl (RegularCore.z440 W v w i U A.card hW.1 hc hv
    ⟨hD.numerical.min_two,hD.representation⟩ ((W.z493 v).mp hselect))
  | some Y =>
   obtain ⟨hY,hpY,_⟩:=W.z443 v Y hselect
   have hXY:X≠Y:=by rintro rfl; omega
   have hpYmin:=hD.numerical.min_two Y hY
   obtain ⟨y0,hy0⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Y).card by change 0<W.z2 v Y; omega)
   obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
   have hfirst:=W.z311 v a haL ((W.z16 v X a).mp haP).2 har
   obtain ⟨hQ,hQD,haQ,hcounts⟩:=hD.compress W v hW X Y a y hX hY hXY ha hfirst hy hpXL hpY hmax
   let Q:=W.z101 v X Y a y
   have hregQ:Q.registry=W.registry:=W.z215 v X Y {a} {y}
    (W.z139 v X a y) (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hy.1)
   have hsmallQ:Q.z2 v Y=2∨Q.z2 v Y=3:=by rw [hcounts Y]; omega
   obtain ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=finish Q hQ hQD hc hv Y hY haQ har hsmallQ
   exact Or.inr ⟨R,hR,hRV,hRT,hcR,hreg.trans hregQ,hl,hP⟩
theorem z62.z409 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (hD:W.z62 v A.card)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U) (hk:1<A.card)
  (hlow:z10 W.live.toList v 0≤(1/3:ℝ)) :
  (z37.z66 W).z102 v w i U A.card∨
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z207 v nextA.card∧R.z0.card=nextA.card∧
    R.registry=W.registry∧R.live⊆W.live∧(R.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hsolid:W.z56 v:=fun e he hp => (hD.representation e he).mpr hp
 obtain ⟨a,X,hX,haP,har⟩:=W.z378 v hW.1 hsolid (by have hh:=hD.pebbles_gt; omega)
 have ha:=(W.z16 v X a).mp haP |>.1
 have haL:=(W.z8 X a).mp ha |>.1
 have haSmall:v a≤(1/3:ℝ):=by
  have hh:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [haL])
  rw [har] at hh
  simpa only [z10,z29,hh,Option.map_some,Option.getD_some] using! hlow
 have hmax:∀e∈W.live,v e≤(1/3:ℝ):=fun e he =>
  (W.z140 v a e haL he (by rw [har]; omega)).trans haSmall
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have he0:0<ell:=by omega
 have het:ell<t:=by rw [ht]; omega
 have htail:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hf:=z137 w α i A U _ hi hfail
 have finish (Q:z1 Id C) (hQ:Q.z6 v) (hQD:Q.z62 v A.card)
   (hcl:Q.z0.card=A.card) (hQV:Q.z7 v w i U) (Z:C) (hZ:Z∈Q.z0)
   (haQ:a∈Q.solids Z) (harQ:(z4 v Q.live.toList).idxOf a=0)
   (hpZ:Q.z2 v Z=2∨Q.z2 v Z=3) :
   ∃R:z1 Id C,R.z6 v∧R.z7 v w i nextU∧
    R.z207 v nextA.card∧R.z0.card=nextA.card∧
    R.registry=Q.registry∧R.live⊆Q.live∧(R.z5 v).card+3=(Q.z5 v).card:=by
  rcases hpZ with hp2 | hp3
  ·obtain ⟨R,htrace,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=
    hQD.z410 Q v step ell t hranks i hi hα ho hn hQ hcl hQV hk
     (Q.z782 v a Z haQ harQ haSmall hp2)
   exact ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩
  ·obtain ⟨Y,hY,b,c,hR,hRV,hRT,hct,hcR,hP,hreg⟩:=
    hQD.z427 Q v step Z a ell t hranks i hα ho hn hQ hQV hcl hk
     hZ haQ hp3 harQ haSmall he0 het htail hf
   exact ⟨_,hR,hRV,hRT,hcR,hreg,z231.z199 (.unprepared Q Z Y b c),hP⟩
 have hpX:=hD.min_two X hX
 by_cases hpXS:W.z2 v X≤3
 ·exact Or.inr (finish W hW hD hc hv X hX ha har (by omega))
 ·have hpXL:4≤W.z2 v X:=by omega
  cases hselect:W.z278 v with
  | none =>
   exact Or.inl (RegularCore.z440 W v w i U A.card hW.1 hc hv
    ⟨hD.min_two,hD.representation⟩ ((W.z493 v).mp hselect))
  | some Y =>
   obtain ⟨hY,hpY,_⟩:=W.z443 v Y hselect
   have hXY:X≠Y:=by rintro rfl; omega
   have hpYmin:=hD.min_two Y hY
   obtain ⟨y0,hy0⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Y).card by change 0<W.z2 v Y; omega)
   obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
   have hfirst:=W.z311 v a haL ((W.z16 v X a).mp haP).2 har
   obtain ⟨hQ,hQD,haQ,hcounts⟩:=hD.compress W v hW X Y a y hX hY hXY ha hfirst hy hpY hmax
   let Q:=W.z101 v X Y a y
   have hregQ:Q.registry=W.registry:=W.z215 v X Y {a} {y}
    (W.z139 v X a y) (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hy.1)
   have hsmallQ:Q.z2 v Y=2∨Q.z2 v Y=3:=by rw [hcounts Y]; omega
   obtain ⟨R,hR,hRV,hRT,hcR,hreg,hl,hP⟩:=finish Q hQ hQD hc hv Y hY haQ har hsmallQ
   exact Or.inr ⟨R,hR,hRV,hRT,hcR,hreg.trans hregQ,hl,hP⟩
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
  (bound:z10 W.live.toList value 0≤1/3) :
  (z37.z66 W).z102 value w i U A.card∨
   ∃ (Q:z1 Id C) (x:Id→ ℝ) (nextMode:z40),
    (nextMode=mode∨nextMode=z326 mode)∧
    Q.z6 x∧Q.z7 x w i nextU∧Q.z15 x nextA.card nextMode∧
    Q.z0.card=nextA.card∧Q.registry=W.registry∧Q.live⊆W.live∧
    (∀ e,x e≤value e)∧(Q.z5 x).card+3=(W.z5 value).card:=by
 classical
 have hlow:=bound
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 rcases hm with rfl | ⟨γ,rfl⟩ | rfl
 ·rcases z45.z409 W value step ell t hranks i hi hα ho hn hW h hc hv hk hlow with
   hD | ⟨Q,hQ,hQV,hQT,hQC,hReg,hLive,hP⟩
  ·exact Or.inl hD
  ·rcases hQT with hQT | hQT
   ·exact Or.inr ⟨Q,value,.deficitOrigin,Or.inl rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
   ·exact Or.inr ⟨Q,value,.equalityDeficit,Or.inr rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
 ·rcases z32.z409 W value step ell t hranks i hi hα ho hn hW h hc hv hk hlow with
   hD | ⟨Q,hQ,hQV,hQT,hQC,hReg,hLive,hP⟩
  ·exact Or.inl hD
  ·rcases hQT with hQT | hQT
   ·exact Or.inr ⟨Q,value,.cleanOrigin γ,Or.inl rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
   ·exact Or.inr ⟨Q,value,.equalityCleanOrigin γ,Or.inr rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
 ·rcases z62.z409 W value step ell t hranks i hi hα ho hn hW h hc hv hk hlow with
   hD | ⟨Q,hQ,hQV,hQT,hQC,hReg,hLive,hP⟩
  ·exact Or.inl hD
  ·rcases hQT with hQT | hQT
   ·exact Or.inr ⟨Q,value,.z59,Or.inl rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
   ·exact Or.inr ⟨Q,value,.equalityClean,Or.inr rfl,hQ,hQV,hQT,hQC,hReg,hLive,fun _ => le_rfl,hP⟩
end z1
end MM
end

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1.H1 := by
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

