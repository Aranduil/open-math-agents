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
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z60 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  z10 W.live.toList v ((z4 v W.live.toList).idxOf e)= v e:=by
 have hm:e∈z4 v W.live.toList:=(z47 v _ e).mpr (Finset.mem_toList.mpr he)
 simp [z10,z29,List.getElem?_idxOf hm]
omit [LinearOrder Id] in
theorem z448 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z171 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):0 < (W.deficits c).length:=by
 by_contra hh
 have hl:W.deficits c=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hh)
 have hs:=(h c hc).2
 rw [hl,List.sum_nil] at hs
 have hv:=(z71 _).mp hs.symm
 linarith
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
theorem z340 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (e:Id) (he:e∈(W.z51 v X Y).live) :
  (W.z51 v X Y).location e= W.location e:=by
 have he':e∈W.live \ W.solids X:=he
 have hn:W.location e≠some X:=by
  intro hl
  exact (Finset.mem_sdiff.mp he').2 ((z8 W X e).mpr ⟨(Finset.mem_sdiff.mp he').1,hl⟩)
 change (if W.location e= some X then some Y else W.location e)= W.location e
 exact if_neg hn
theorem z55.z1014 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X) (Y:C) (e:Id)
  (he:e∈(Q.z51 v X Y).live) (hn:¬ IsPebble v e) :
  (Q.z51 v X Y).location e= W.location e:=
 (Q.z340 v X Y e he).trans (h.nonpebbleLocations e hn)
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
omit [DecidableEq C] in
theorem z505 (W R:z1 Id C) (v:Id→ ℝ)
  (a b c:Id) (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hpc:IsPebble v c)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hlive:R.live= W.live \ {a,b,c}) :
  (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hs:({a,b,c}:Finset Id)⊆W.z5 v:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [ha,hb,hc,hpa,hpb,hpc]
 have heq:R.z5 v= W.z5 v \ {a,b,c}:=by
  ext e
  simp only [z105,hlive,Finset.mem_sdiff]
  tauto
 rw [heq]
 have hh:=Finset.card_sdiff_add_card_eq_card hs
 simpa [hab,hac,hbc] using! hh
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
omit [LinearOrder Id] in
theorem z561 (W:z1 Id C) (v:Id→ ℝ) (c:C)
  (e:Id) (he:e∈W.ice v c) (hcard:(W.ice v c).card≤1) :
  W.ice v c={e}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨he,fun f hf =>
   Finset.card_le_one.mp hcard f hf e he⟩
noncomputable def z73 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):z1 Id C:=
 W.exchange v Z Y {a} {q} (v q-v a)
theorem z498 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.solids Z) (hq:q∈W.solids Y) (c:C) :
  (W.z73 v Z Y a q).z3 v c= W.z3 v c:=by
 classical
 have hsa:=Finset.singleton_subset_iff.mpr ha
 have hsq:=Finset.singleton_subset_iff.mpr hq
 by_cases hcZ:c= Z
 ·subst c
  rw [z73,z254,
   W.z327 v Z Y {a} {q} _ hZY hsa hsq]
  simp
  ring
 ·by_cases hcY:c= Y
  ·subst c
   rw [z73,z254,
    W.z262 v Z Y {a} {q} _ hZY hsa hsq]
   simp
  ·exact W.z255 v Z Y {a} {q} _ c hcZ hcY hsa hsq
theorem z647 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.solids Z) (hq:q∈W.solids Y)
  (hW:W.z171 v) (c:C) (hc:c∈W.z0) :
  (W.z73 v Z Y a q).deficits c= W.deficits c:=
 W.z439 v Z Y {a} {q} _ c hc hW
  (W.z498 v Z Y a q hZY ha hq c)
theorem z560 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y) :
  (W.z73 v Z Y a q).pebbles v Z= insert q (W.pebbles v Z)∧
  (W.z73 v Z Y a q).pebbles v Y=(W.pebbles v Y).erase q∧
  ∀ c,c≠Z→ c≠Y→ (W.z73 v Z Y a q).pebbles v c= W.pebbles v c:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have han:¬ IsPebble v a:=not_le.mpr (Finset.mem_filter.mp ha).2.2
 have hqs:=(W.z16 v Y q).mp hq
 have hsa:=Finset.singleton_subset_iff.mpr has
 have hsq:=Finset.singleton_subset_iff.mpr hqs.1
 refine ⟨?_,?_,?_⟩
 ·ext f
  simp only [z16,z73,z111,
   W.z203 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert]
  by_cases hfa:f= a
  ·subst f; simp [han]; intro h; subst a; exact han hqs.2
  ·by_cases hfq:f= q
   ·subst f; simp [hqs.2]
   ·simp [hfa,hfq]
 ·ext f
  simp only [z16,z73,z111,
   W.z204 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_erase]
  by_cases hfa:f= a
  ·subst f; simp [han]
  ·simp [hfa,and_comm,and_left_comm]
 ·intro c hcZ hcY
  unfold pebbles
  rw [z73,z111,
   W.z153 Z Y {a} {q} _ c hcZ hcY hsa hsq]
theorem z559 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
  (hiceZ:(W.ice v Z).card≤1) (hiceY:W.ice v Y=∅) :
  (W.z73 v Z Y a q).ice v Z=∅∧
  (W.z73 v Z Y a q).ice v Y={a}∧
  ∀ c,c≠Z→ c≠Y→ (W.z73 v Z Y a q).ice v c= W.ice v c:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hai:=(Finset.mem_filter.mp ha).2
 have hqs:=(W.z16 v Y q).mp hq
 have hqn:¬ IsIce v q:=fun h => not_lt_of_ge hqs.2 h.2
 have hsa:=Finset.singleton_subset_iff.mpr has
 have hsq:=Finset.singleton_subset_iff.mpr hqs.1
 have hZ:=W.z561 v Z a ha hiceZ
 have hZa:∀ f∈W.solids Z,IsIce v f→ f= a:=by
  intro f hf hi
  exact Finset.mem_singleton.mp (hZ ▸ Finset.mem_filter.mpr ⟨hf,hi⟩)
 have hYn:∀ f∈W.solids Y,¬ IsIce v f:=by
  intro f hf hi
  have hm:f∈W.ice v Y:=Finset.mem_filter.mpr ⟨hf,hi⟩
  simp [hiceY] at hm
 refine ⟨?_,?_,?_⟩
 ·ext f
  simp only [ice,Finset.mem_filter,z73,z111,
   W.z203 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.notMem_empty,iff_false]
  rintro ⟨(⟨hf,hfa⟩ | rfl),hi⟩
  ·exact hfa (hZa f hf hi)
  ·exact hqn hi
 ·ext f
  simp only [ice,Finset.mem_filter,z73,z111,
   W.z204 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  ·rintro ⟨(⟨hf,_⟩ | hfa),hi⟩
   ·exact False.elim (hYn f hf hi)
   ·exact hfa
  ·intro hfa; subst f; exact ⟨Or.inr rfl,hai⟩
 ·intro c hcZ hcY
  unfold ice
  rw [z73,z111,
   W.z153 Z Y {a} {q} _ c hcZ hcY hsa hsq]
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
structure z285 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 z0:Q.z0= W.z0
 live:Q.live= W.live
 gain:∀ c,c≠X→ W.z3 v c≤ Q.z3 v c
 z245:∀ c∈W.z0,c≠X→ (Q.deficits c).length≤(W.deficits c).length
 pebbleCounts:∀ c,Q.z2 v c= W.z2 v c
 nonpebbleLocations:∀ e,¬ IsPebble v e→ Q.location e= W.location e
 materialized:∀ S,W.z49 S→ Q.z49 S
 protection:∀ c,c≠X→ ∀ τ,W.z20 v c τ→ Q.z20 v c τ
theorem z55.z357 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X) :
  W.z285 Q v X:=
 ⟨h.z0,h.live,fun c _ => (h.values c).ge,
  fun c hc _ => by rw [h.lists c hc],h.pebbleCounts,h.nonpebbleLocations,h.materialized,h.protection⟩
theorem z285.ice {W Q:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z285 Q v X) (c:C):Q.ice v c= W.ice v c:=by
 classical
 ext e
 simp only [z1.ice,Finset.mem_filter,z8]
 constructor
 ·rintro ⟨⟨hl,ho⟩,hi⟩
  rw [h.nonpebbleLocations e (not_le.mpr hi.2)] at ho
  exact ⟨⟨h.live ▸ hl,ho⟩,hi⟩
 ·rintro ⟨⟨hl,ho⟩,hi⟩
  refine ⟨⟨h.live.symm ▸ hl,?_⟩,hi⟩
  rw [h.nonpebbleLocations e (not_le.mpr hi.2)]
  exact ho
theorem z55.z303 {W Q:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z55 Q v X) (hw:W.z48 v):Q.z48 v:=by
 intro e he hv
 have hn:¬ IsPebble v e:=by unfold IsPebble; linarith
 rw [h.nonpebbleLocations e hn]
 exact hw e (h.live ▸ he) hv
theorem z317 (W:z1 Id C) (v:Id→ ℝ)
  (hw:W.z48 v) (X:C) (hi:W.ice v X=∅) :
  ∀ e∈W.solids X,IsPebble v e:=by
 intro e he
 rw [W.z269 v hw X,hi,Finset.union_empty] at he
 exact (z16 W v X e).mp he |>.2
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
theorem z761 (S T:Finset Id) (v v':Id→ ℝ)
  (hTS:T⊆S) (hv:∀ a∈T,v' a≤ v a) (e a b:Id) (he:e∈T)
  (hfixed:v' e= v e) (ha:a∈S) (han:a∉T) (hb:b∈S) (hbn:b∉T)
  (hab:a≠b)
  (har:(z4 v S.toList).idxOf a < (z4 v S.toList).idxOf e)
  (hbr:(z4 v S.toList).idxOf b < (z4 v S.toList).idxOf e) :
  (z4 v' T.toList).idxOf e+2≤(z4 v S.toList).idxOf e:=by
 classical
 have hh:=z401 S T v v' hTS hv e he hfixed
 have hsub:{a,b}⊆(S \ T).filter (fun x => (z4 v S.toList).idxOf x <
   (z4 v S.toList).idxOf e):=by
  intro x hx
  rcases (show x=a∨x=b by simpa using! hx) with rfl | rfl
  ·exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,han⟩,har⟩
  ·exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,hbn⟩,hbr⟩
 have hc:=Finset.card_le_card hsub
 rw [Finset.card_pair hab] at hc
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
noncomputable def z80 (W:z1 Id C) (v:Id→ ℝ):Option C:=
 W.z0.toList.find? (fun c => decide (4≤ W.z2 v c))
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
theorem z691 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q e:Id) (hn:ids.Nodup)
  (heq:e≠q) (hr:ids.idxOf e < r) :
  (W.z127 v X ids r q).location e= W.location e:=by
 classical
 unfold z127
 split_ifs
 ·cases ht:ids[r]? with
  | none => rfl
  | some t =>
   have het:e≠t:=by
    intro hh; subst t
    have heidx:=idxOf_eq_of_getElem? hn ht
    omega
   cases ho:W.location t with
   | none => simp only [ho]
   | some Y =>
    simpa only [ho] using! W.z235 X Y {q} {t} (v t-v q)
     (by simpa using! heq) (by simpa using! het)
 ·rfl
theorem z1671 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (ell t:ℕ) (b c e:Id) (hn:ids.Nodup)
  (heb:e≠b) (hec:e≠c) (hell:ids.idxOf e < ell) (ht:ell≤ t) :
  (W.z74 v X ids ell t b c).location e= W.location e:=
 ((W.z127 v X ids ell b).z691 v X ids t c e hn
  hec (hell.trans_le ht)).trans (W.z691 v X ids ell b e hn heb hell)
theorem z692 (W:z1 Id C) (v:Id→ ℝ)
  (X Y Z:C) (a b c e:Id) (ell t k:ℕ)
  (ha:a∈W.solids X) (hb:b∈W.solids X) (hc:c∈W.solids X)
  (he:e∈W.pebbles v Z) (hZX:Z≠X)
  (har:(z4 v W.live.toList).idxOf a=0)
  (her:(z4 v W.live.toList).idxOf e < k)
  (hk:k≤ ell) (hellt:ell < t)
  (hs:(W.z74 v X (z4 v W.live.toList) ell t b c).solids X=
   {a,z50 (z4 v W.live.toList) ell b,
    z50 (z4 v W.live.toList) t c})
  (hl:(W.z74 v X (z4 v W.live.toList) ell t b c).live= W.live) :
  let Q:=W.z84 v X Y (z4 v W.live.toList) ell t b c
  e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e < k-1:=by
 classical
 let ids:=z4 v W.live.toList
 let R:=W.z74 v X ids ell t b c
 let Q:=W.z84 v X Y ids ell t b c
 have heZ:=(W.z16 v Z e).mp he
 have heL:=(W.z8 Z e).mp heZ.1
 have heb:e≠b:=by intro hh; subst e; exact Finset.disjoint_left.mp (W.z35 hZX) heZ.1 hb
 have hec:e≠c:=by intro hh; subst e; exact Finset.disjoint_left.mp (W.z35 hZX) heZ.1 hc
 have heR:R.location e= some Z:=
  (W.z1671 v X ids ell t b c e
   (z38 v W.live.nodup_toList) heb hec (her.trans_le hk) hellt.le).trans heL.2
 have heRX:e∉R.solids X:=by
  intro heX
  have hloc:=((R.z8 X e).mp heX).2
  rw [heR] at hloc
  exact hZX (Option.some.inj hloc)
 have heQ:e∈Q.live:=Finset.mem_sdiff.mpr ⟨hl ▸ heL.1,heRX⟩
 have heQloc:Q.location e= some Z:=(R.z340 v X Y e heQ).trans heR
 have haRX:a∈R.solids X:=by rw [hs]; simp
 have haL:a∈W.live:=((W.z8 X a).mp ha).1
 have haQ:a∉Q.live:=fun hh => (Finset.mem_sdiff.mp hh).2 haRX
 have hQL:Q.live⊆W.live:=fun f hf => hl ▸ (Finset.mem_sdiff.mp hf).1
 refine ⟨(Q.z16 v Z e).mpr ⟨(Q.z8 Z e).mpr ⟨heQ,heQloc⟩,heZ.2⟩,?_⟩
 exact z336 W.live Q.live v v hQL (fun _ _ => le_rfl) e a heQ rfl
  haL haQ her (by rw [har]; omega)
noncomputable def z156 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id):ℝ:=if e∈W.solids Z then 0 else v e
noncomputable def z120 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id):z1 Id C:=
 if e∈W.solids Z then W else
  W.exchange v Z ((W.location e).getD Z) ∅ {e} (v e)
omit [LinearOrder Id] [DecidableEq C] in
theorem z592 (W Q:z1 Id C) (v:Id→ ℝ)
  (hl:Q.live= W.live) (hr:Q.registry= W.registry)
  (hp:W.z56 v) (hi:W.IceSolid v) (hw:W.z48 v) :
  Q.z56 v∧Q.IceSolid v∧Q.z48 v:=by
 refine ⟨W.z88 Q (IsPebble v) (hl ▸ Finset.Subset.rfl) hr hp,
  W.z88 Q (IsIce v) (hl ▸ Finset.Subset.rfl) hr hi,?_⟩
 intro e he hv
 have heW:e∈W.live:=hl ▸ he
 have her:e∈W.registry:=(W.z54 e).mpr ⟨heW,hw e heW hv⟩
 rw [←hr] at her
 exact ((Q.z54 e).mp her).2
theorem z687 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id) (hW:W.z6 v) (hZ:Z∈W.z0)
  (he:e∈W.live) (hsolid:∃Y,W.location e= some Y)
  (hfund:W.z156 v Z e≤ W.fluid Z) :
  let Q:=W.z120 v Z e
  Q.z6 v∧Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry∧
   (∀ c,Q.z3 v c= W.z3 v c)∧
   (∀ c∈W.z0,Q.deficits c= W.deficits c)∧
   Q.solids Z= insert e (W.solids Z)∧Q.fluid Z= W.fluid Z-W.z156 v Z e∧
   (∀ f,f≠e→ Q.location f= W.location f):=by
 classical
 dsimp only
 by_cases heZ:e∈W.solids Z
 ·simpa [z120,z156,heZ] using! hW
 ·obtain ⟨Y,hYloc⟩:=hsolid
  have hY:Y∈W.z0:=hW.1.location_mem e he Y hYloc
  have heY:e∈W.solids Y:=(W.z8 Y e).mpr ⟨he,hYloc⟩
  have hZY:Z≠Y:=by intro hh; subst Y; exact heZ heY
  have hpay:v e≤ W.fluid Z:=by simpa [z156,heZ] using! hfund
  have he0:0≤ v e:=hW.1.value_nonneg e he
  have hSX:(∅:Finset Id)⊆W.solids Z:=Finset.empty_subset _
  have hSY:({e}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr heY
  simp only [z120,if_neg heZ,hYloc,Option.getD_some]
  have hvals:∀ c,(W.exchange v Z Y ∅ {e} (v e)).z3 v c= W.z3 v c:=by
   intro c
   by_cases hcZ:c= Z
   ·subst c
    rw [z254,W.z327 v Z Y ∅ {e} (v e) hZY hSX hSY]
    simp
   ·by_cases hcY:c= Y
    ·subst c
     rw [z254,W.z262 v Z Y ∅ {e} (v e) hZY hSX hSY]
     simp
    ·exact W.z255 v Z Y ∅ {e} (v e) c hcZ hcY hSX hSY
  refine ⟨W.z239 v Z Y ∅ {e} (v e) hW hZ hY hZY hSX hSY hpay
   (by linarith [hW.1.z43 Y hY]),rfl,rfl,
   W.z215 v Z Y ∅ {e} (v e) hSX hSY,hvals,
   fun c hc => W.z439 v Z Y ∅ {e} (v e) c hc hW.2 (hvals c),?_,?_,?_⟩
  ·rw [z111,W.z203 Z Y ∅ {e} (v e) hZY hSX hSY]
   simp [Finset.union_comm]
  ·rw [z163,W.z184 Z Y ∅ {e} (v e) hZY]
   simp [z156,heZ]
  ·intro f hfe
   exact W.z235 Z Y ∅ {e} (v e) (by simp) (by simpa using! hfe)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem StageTwoCriticalCore.z579 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hpX:W.z2 v X=3) (hiceX:W.ice v X=∅)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃ Y∈W.z0,X≠Y∧∃ b c,
   let ids:=z4 v W.live.toList
   let R:=W.z74 v X ids ell t b c
   let Q:=W.z84 v X Y ids ell t b c
   Q.z6 v∧Q.StageTwoCriticalCore v nextA.card γ∧Q.z7 v w i nextU∧
   Q.live= W.live \ {a,z50 ids ell b,z50 ids t c}∧
   Q.registry= W.registry∧Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.z18 v≤ W.z18 v∧
   (∀ Z∈Q.z0,Q.z2 v Z= W.z2 v Z∧
    Q.z3 v Z= W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z= z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)):=by
 classical
 let ids:=z4 v W.live.toList
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have ht2:2*A.card≤ t:=by rw [ht]; exact le_max_right _ _
 have hell0:0 < ell:=by omega
 have hellt:ell < t:=by rw [ht]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r2)):=
  fun he => hfail ⟨i,by simpa using! hi,he⟩
 have hlate:z29 ids v t < (7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf ht2
 have hall:=W.z317 v h.true_water X hiceX
 have hsolidcard:(W.solids X).card=3:=by
  have hs:W.pebbles v X= W.solids X:=Finset.filter_eq_self.mpr hall
  rw [←hs]; exact hpX
 obtain ⟨b,c,hsolids,hbr,hbcr⟩:=W.z265 v X a ha hsolidcard har
 have hbX:b∈W.solids X:=by simp [hsolids]
 have hcX:c∈W.solids X:=by simp [hsolids]
 have hpa:=hall a ha
 have hpb:=hall b hbX
 have hpc:=hall c hcX
 have hsmall:∀ e∈W.live,v e≤(1/3:ℝ):=fun e he => (W.z110 v he).trans hmax
 have hτ:=(z107 γ h.gamma_ge).1
 have hfund:((25/27:ℝ) < W.z3 v X∧v c < (7/27:ℝ))∨
   1≤ W.z3 v X∨
   ((25/27:ℝ) < W.z3 v X∧W.z20 v X (z42 γ)):=by
  by_cases hc:1≤ W.z3 v X
  ·exact Or.inr (Or.inl hc)
  ·have hd:=lt_of_not_ge hc
   have hb:=(h.deficit_le X hX hd).trans (min_le_right _ _)
   have hh:1-W.z3 v X≤ z26 (W.z3 v X):=le_max_right _ _
   exact Or.inr (Or.inr ⟨by linarith,h.protection X hX hd⟩)
 obtain ⟨Y,hY,hYX⟩:=Finset.exists_mem_ne (show 1 < W.z0.card by omega) X
 obtain ⟨hR,he,hs,hbL,hcL,hpb',hpc',hrb',hrc',hbpos,hbcpos,_,_,_⟩:=
  W.z318 v X ids a b c ell t rfl hW hX hsolids hpa hpb hpc
   har hbr hbcr hell0 hellt h.z33 hsmall hlate (z42 γ) hτ hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,hQcard,hRf,hphys⟩:=
  W.z352 v X Y ids a b c ell t step hranks i ho hn hv
   rfl hW hX hY hYX.symm hsolids hpa hpb hpc har hbr hbcr hell0 hellt
   h.z33 hsmall hlate (z42 γ) hτ hfund
 let R:=W.z74 v X ids ell t b c
 let Q:=W.z84 v X Y ids ell t b c
 let b':=z50 ids ell b
 let c':=z50 ids t c
 have hSlive:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
 have hgain:∀ Z∈Q.z0,W.z3 v Z≤ Q.z3 v Z:=by
  intro Z hZ
  rw [(hphys Z hZ).2.2.2.2.1]
  exact le_add_of_nonneg_right (z202 _ _ _ (hR.1.z43 X (he.z0 ▸ hX)))
 have hcount:∀ Z∈Q.z0,Q.z2 v Z= W.z2 v Z:=
  fun Z hZ => (hphys Z hZ).2.1
 have hactive:∀ Z∈Q.z0,Z∈W.z0:=
  fun Z hZ => Finset.mem_of_mem_erase (hQc ▸ hZ)
 have hneX:∀ Z∈Q.z0,Z≠X:=fun Z hZ => (Finset.mem_erase.mp (hQc ▸ hZ)).1
 have hearly:∀ Z∈Q.z0,∀ e∈W.pebbles v Z,
   ids.idxOf e < A.card→ e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e < A.card-1:=by
  intro Z hZ e hep her
  exact W.z692 v X Y Z a b c e ell t A.card
   ha hbX hcX hep (hneX Z hZ) har her hell hellt hs he.live
 have harIds:ids.idxOf a=0:=har
 change 0 < ids.idxOf b' at hbpos
 change ids.idxOf b' < ids.idxOf c' at hbcpos
 have hP:(Q.z5 v).card+3=(W.z5 v).card:=
  W.z505 Q v a b' c' ((W.z8 X a).mp ha).1 hbL hcL hpa hpb' hpc'
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a= ids.idxOf _ at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a= ids.idxOf _ at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf b'= ids.idxOf c' at hh'; omega) hQl
 have hQa:a∉Q.live:=by rw [hQl]; simp
 have hcore:Q.StageTwoCriticalCore v nextA.card γ:=by
  refine ⟨h.gamma_ge,by have hp:=h.pebbles_ge; omega,
   fun Z hZ => by rw [hcount Z hZ]; exact h.min_two Z (hactive Z hZ),
   W.z88 Q (IsPebble v) hSlive hQr h.z33,
   W.z88 Q (IsIce v) hSlive hQr h.ice_solid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro e heQ hev
   have heW:=hSlive heQ
   have hr:e∈W.registry:=(W.z54 e).mpr ⟨heW,h.true_water e heW hev⟩
   rw [←hQr] at hr
   exact ((Q.z54 e).mp hr).2
  ·intro Z hZ
   have hsub:Q.ice v Z⊆W.ice v Z:=by
    intro e heQ
    obtain ⟨heQ,hei⟩:=Finset.mem_filter.mp heQ
    have hem:=(Q.z8 Z e).mp heQ
    have ho:=he.z1014 Y e hem.1 (not_le.mpr hei.2)
    exact Finset.mem_filter.mpr ⟨(W.z8 Z e).mpr ⟨hSlive hem.1,ho.symm.trans hem.2⟩,hei⟩
   exact (Finset.card_le_card hsub).trans (h.ice_unique Z (hactive Z hZ))
  ·intro Z hZ hp2 e hep
   have hpOld:W.z2 v Z=2:=by rwa [hcount Z hZ] at hp2
   have hsub:W.pebbles v Z⊆Q.pebbles v Z:=fun e he =>
    (hearly Z hZ e he (h.two_early Z (hactive Z hZ) hpOld e he)).1
   have heq:W.pebbles v Z= Q.pebbles v Z:=Finset.eq_of_subset_of_card_le hsub (hcount Z hZ).le
   have heOld:e∈W.pebbles v Z:=heq ▸ hep
   have hh:=(hearly Z hZ e heOld (h.two_early Z (hactive Z hZ) hpOld e heOld)).2
   omega
  ·intro Z hZ hp3
   obtain ⟨e,hep,her⟩:=h.three_early Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp3)
   obtain ⟨heq,hrq⟩:=hearly Z hZ e hep her
   exact ⟨e,heq,by omega⟩
  ·intro Z hZ hp2
   exact (h.two_clean Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp2)).trans (hgain Z hZ)
  ·intro Z hZ hp4
   exact (h.z104 Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp4)).trans (hgain Z hZ)
  ·intro Z hZ hd
   rw [hcount Z hZ]
   exact h.deficient_three Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)
  ·intro Z hZ hd
   have hlen:=(hphys Z hZ).2.2.2.2.2.2.1
   rw [h.deficient_entry Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)] at hlen
   change (Q.deficits Z).length≤1 at hlen
   have hpos:=Q.z448 v hQ.2 hZ hd
   omega
  ·intro Z hZ hd
   apply le_trans (max_le_max le_rfl (show 1-Q.z3 v Z≤1-W.z3 v Z by linarith [hgain Z hZ]))
   exact h.deficit_le Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)
  ·intro Z hZ hd
   exact (hphys Z hZ).2.2.2.2.2.2.2 (z42 γ)
    (h.protection Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd))
  ·rw [hQl,z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b',c'}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·have hh:=h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hSlive
    (fun _ _ => le_rfl) (z197 Q.live v γ)
    ⟨a,((W.z8 X a).mp ha).1,hQa,by rw [har]; omega⟩
   have heq:nextA.card= A.card-1:=by omega
   rwa [heq]
 refine ⟨Y,hY,hYX.symm,b,c,hQ,hcore,hQv,hQl,hQr,hQc,(by change Q.z0.card= nextA.card; have hh:Q.z0.card+1= W.z0.card:=hQcard; omega),hP,
  W.z146 Q v v hSlive (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_⟩
 intro Z hZ
 exact ⟨hcount Z hZ,(hphys Z hZ).2.2.2.2.1,(hphys Z hZ).2.2.2.2.2.1⟩
theorem StageTwoCriticalCore.z673 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y) (hpX:W.z2 v X=3) (hiceX:W.ice v X=∅)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃ b c,
   let ids:=z4 v W.live.toList
   let R:=W.z74 v X ids ell t b c
   let Q:=W.z84 v X Y ids ell t b c
   Q.z6 v∧Q.StageTwoCriticalCore v nextA.card γ∧Q.z7 v w i nextU∧
   Q.live= W.live \ {a,z50 ids ell b,z50 ids t c}∧
   Q.registry= W.registry∧Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.z18 v≤ W.z18 v∧
   (∀ Z∈Q.z0,Q.z2 v Z= W.z2 v Z∧
    Q.z3 v Z= W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z= z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)):=by
 classical
 let ids:=z4 v W.live.toList
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have ht2:2*A.card≤ t:=by rw [ht]; exact le_max_right _ _
 have hell0:0 < ell:=by omega
 have hellt:ell < t:=by rw [ht]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r2)):=
  fun he => hfail ⟨i,by simpa using! hi,he⟩
 have hlate:z29 ids v t < (7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf ht2
 have hall:=W.z317 v h.true_water X hiceX
 have hsolidcard:(W.solids X).card=3:=by
  have hs:W.pebbles v X= W.solids X:=Finset.filter_eq_self.mpr hall
  rw [←hs]; exact hpX
 obtain ⟨b,c,hsolids,hbr,hbcr⟩:=W.z265 v X a ha hsolidcard har
 have hbX:b∈W.solids X:=by simp [hsolids]
 have hcX:c∈W.solids X:=by simp [hsolids]
 have hpa:=hall a ha
 have hpb:=hall b hbX
 have hpc:=hall c hcX
 have hsmall:∀ e∈W.live,v e≤(1/3:ℝ):=fun e he => (W.z110 v he).trans hmax
 have hτ:=(z107 γ h.gamma_ge).1
 have hfund:((25/27:ℝ) < W.z3 v X∧v c < (7/27:ℝ))∨
   1≤ W.z3 v X∨
   ((25/27:ℝ) < W.z3 v X∧W.z20 v X (z42 γ)):=by
  by_cases hc:1≤ W.z3 v X
  ·exact Or.inr (Or.inl hc)
  ·have hd:=lt_of_not_ge hc
   have hb:=(h.deficit_le X hX hd).trans (min_le_right _ _)
   have hh:1-W.z3 v X≤ z26 (W.z3 v X):=le_max_right _ _
   exact Or.inr (Or.inr ⟨by linarith,h.protection X hX hd⟩)
 obtain ⟨hR,he,hs,hbL,hcL,hpb',hpc',hrb',hrc',hbpos,hbcpos,_,_,_⟩:=
  W.z318 v X ids a b c ell t rfl hW hX hsolids hpa hpb hpc
   har hbr hbcr hell0 hellt h.z33 hsmall hlate (z42 γ) hτ hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,hQcard,hRf,hphys⟩:=
  W.z352 v X Y ids a b c ell t step hranks i ho hn hv
   rfl hW hX hY hXY hsolids hpa hpb hpc har hbr hbcr hell0 hellt
   h.z33 hsmall hlate (z42 γ) hτ hfund
 let R:=W.z74 v X ids ell t b c
 let Q:=W.z84 v X Y ids ell t b c
 let b':=z50 ids ell b
 let c':=z50 ids t c
 have hSlive:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
 have hgain:∀ Z∈Q.z0,W.z3 v Z≤ Q.z3 v Z:=by
  intro Z hZ
  rw [(hphys Z hZ).2.2.2.2.1]
  exact le_add_of_nonneg_right (z202 _ _ _ (hR.1.z43 X (he.z0 ▸ hX)))
 have hcount:∀ Z∈Q.z0,Q.z2 v Z= W.z2 v Z:=
  fun Z hZ => (hphys Z hZ).2.1
 have hactive:∀ Z∈Q.z0,Z∈W.z0:=
  fun Z hZ => Finset.mem_of_mem_erase (hQc ▸ hZ)
 have hneX:∀ Z∈Q.z0,Z≠X:=fun Z hZ => (Finset.mem_erase.mp (hQc ▸ hZ)).1
 have hearly:∀ Z∈Q.z0,∀ e∈W.pebbles v Z,
   ids.idxOf e < A.card→ e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e < A.card-1:=by
  intro Z hZ e hep her
  exact W.z692 v X Y Z a b c e ell t A.card
   ha hbX hcX hep (hneX Z hZ) har her hell hellt hs he.live
 have harIds:ids.idxOf a=0:=har
 change 0 < ids.idxOf b' at hbpos
 change ids.idxOf b' < ids.idxOf c' at hbcpos
 have hP:(Q.z5 v).card+3=(W.z5 v).card:=
  W.z505 Q v a b' c' ((W.z8 X a).mp ha).1 hbL hcL hpa hpb' hpc'
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a= ids.idxOf _ at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a= ids.idxOf _ at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf b'= ids.idxOf c' at hh'; omega) hQl
 have hQa:a∉Q.live:=by rw [hQl]; simp
 have hcore:Q.StageTwoCriticalCore v nextA.card γ:=by
  refine ⟨h.gamma_ge,by have hp:=h.pebbles_ge; omega,
   fun Z hZ => by rw [hcount Z hZ]; exact h.min_two Z (hactive Z hZ),
   W.z88 Q (IsPebble v) hSlive hQr h.z33,
   W.z88 Q (IsIce v) hSlive hQr h.ice_solid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro e heQ hev
   have heW:=hSlive heQ
   have hr:e∈W.registry:=(W.z54 e).mpr ⟨heW,h.true_water e heW hev⟩
   rw [←hQr] at hr
   exact ((Q.z54 e).mp hr).2
  ·intro Z hZ
   have hsub:Q.ice v Z⊆W.ice v Z:=by
    intro e heQ
    obtain ⟨heQ,hei⟩:=Finset.mem_filter.mp heQ
    have hem:=(Q.z8 Z e).mp heQ
    have ho:=he.z1014 Y e hem.1 (not_le.mpr hei.2)
    exact Finset.mem_filter.mpr ⟨(W.z8 Z e).mpr ⟨hSlive hem.1,ho.symm.trans hem.2⟩,hei⟩
   exact (Finset.card_le_card hsub).trans (h.ice_unique Z (hactive Z hZ))
  ·intro Z hZ hp2 e hep
   have hpOld:W.z2 v Z=2:=by rwa [hcount Z hZ] at hp2
   have hsub:W.pebbles v Z⊆Q.pebbles v Z:=fun e he =>
    (hearly Z hZ e he (h.two_early Z (hactive Z hZ) hpOld e he)).1
   have heq:W.pebbles v Z= Q.pebbles v Z:=Finset.eq_of_subset_of_card_le hsub (hcount Z hZ).le
   have heOld:e∈W.pebbles v Z:=heq ▸ hep
   have hh:=(hearly Z hZ e heOld (h.two_early Z (hactive Z hZ) hpOld e heOld)).2
   omega
  ·intro Z hZ hp3
   obtain ⟨e,hep,her⟩:=h.three_early Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp3)
   obtain ⟨heq,hrq⟩:=hearly Z hZ e hep her
   exact ⟨e,heq,by omega⟩
  ·intro Z hZ hp2
   exact (h.two_clean Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp2)).trans (hgain Z hZ)
  ·intro Z hZ hp4
   exact (h.z104 Z (hactive Z hZ) (by rwa [hcount Z hZ] at hp4)).trans (hgain Z hZ)
  ·intro Z hZ hd
   rw [hcount Z hZ]
   exact h.deficient_three Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)
  ·intro Z hZ hd
   have hlen:=(hphys Z hZ).2.2.2.2.2.2.1
   rw [h.deficient_entry Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)] at hlen
   change (Q.deficits Z).length≤1 at hlen
   have hpos:=Q.z448 v hQ.2 hZ hd
   omega
  ·intro Z hZ hd
   apply le_trans (max_le_max le_rfl (show 1-Q.z3 v Z≤1-W.z3 v Z by linarith [hgain Z hZ]))
   exact h.deficit_le Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd)
  ·intro Z hZ hd
   exact (hphys Z hZ).2.2.2.2.2.2.2 (z42 γ)
    (h.protection Z (hactive Z hZ) ((hgain Z hZ).trans_lt hd))
  ·rw [hQl,z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈({a,b',c'}:Finset Id)))
    (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
  ·have hh:=h.frontier.z210 W Q v v (by linarith [h.gamma_ge]) hSlive
    (fun _ _ => le_rfl) (z197 Q.live v γ)
    ⟨a,((W.z8 X a).mp ha).1,hQa,by rw [har]; omega⟩
   have heq:nextA.card= A.card-1:=by omega
   rwa [heq]
 refine ⟨b,c,hQ,hcore,hQv,hQl,hQr,hQc,(by change Q.z0.card= nextA.card; have hh:Q.z0.card+1= W.z0.card:=hQcard; omega),hP,
  W.z146 Q v v hSlive (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_⟩
 intro Z hZ
 exact ⟨hcount Z hZ,(hphys Z hZ).2.2.2.2.1,(hphys Z hZ).2.2.2.2.2.1⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem z79.z648 {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n) (X:C):Q.ice u X⊆W.ice v X:=by
 induction ht with
 | refl => exact Finset.Subset.rfl
 | @step W Q v u n c e hc he hi hp tail ih =>
  rw [W.z454] at ih
  exact ih.trans (Finset.erase_subset _ _)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z1002 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a q:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤ W.z2 v Y)
  (hretain:W.z2 v Y=4→ ∃e∈W.pebbles v Y,e≠q∧
   (z4 v W.live.toList).idxOf e<k)
  (hiceX:W.ice v X=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  let M:=W.z120 v X q
  M.z6 v∧M.StageTwoCriticalCore v k γ∧
   M.live= W.live∧M.z0= W.z0∧M.registry= W.registry∧
   (∀ Z,M.z3 v Z= W.z3 v Z)∧
   (∀ Z∈W.z0,M.deficits Z= W.deficits Z)∧
   M.z2 v X=3∧M.z2 v Y+1=W.z2 v Y∧M.ice v X=∅∧
   a∈M.solids X∧M.fluid X= W.fluid X-v q∧M.fluid Y= W.fluid Y+v q:=by
 classical
 let M:=W.z120 v X q
 have haS:=(Finset.mem_filter.mp ha).1
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hqLoc:=((W.z8 Y q).mp hqS).2
 have hqNX:q∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hqS
 have hsolX:W.solids X= W.pebbles v X:=by
  rw [W.z269 v h.true_water X,hiceX,Finset.union_empty]
 have hcX:(W.solids X).card=2:=hsolX ▸ hpX
 have hsumX:(∑ e∈W.solids X,v e)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.solids X) (fun e he =>
   (W.z110 v ((W.z8 X e).mp he).1).trans hmax)
  simpa [hcX] using! hh
 have hvq:=(W.z110 v hqL).trans hmax
 have hcleanX:=h.two_clean X hX hpX
 have hcleanY:=h.z104 Y hY (by omega)
 have hpay:v q≤ W.fluid X:=by unfold z3 at hcleanX; linarith
 obtain ⟨hM,hMl,hMc,hMr,hMv,hMd,hMX,hFX,hOtherLoc⟩:=W.z687 v X q hW hX hqL
  ⟨Y,hqLoc⟩ (by simp [z156,hqNX,hpay])
 change M.z6 v at hM
 change M.live= W.live at hMl
 change M.z0= W.z0 at hMc
 change M.registry= W.registry at hMr
 change (∀ Z,M.z3 v Z= W.z3 v Z) at hMv
 change (∀ Z∈W.z0,M.deficits Z= W.deficits Z) at hMd
 change M.solids X= insert q (W.solids X) at hMX
 change M.fluid X= W.fluid X-W.z156 v X q at hFX
 change (∀ f,f≠q→ M.location f= W.location f) at hOtherLoc
 have hm:M= W.exchange v X Y ∅ {q} (v q):=by
  simp only [M,z120,if_neg hqNX,hqLoc,Option.getD_some]
 have hsa:(∅:Finset Id)⊆W.solids X:=Finset.empty_subset _
 have hsq:({q}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr hqS
 have hMY:M.solids Y=(W.solids Y).erase q:=by
  rw [hm,z111,W.z204 X Y ∅ {q} (v q) hXY hsa hsq]
  simp [Finset.sdiff_singleton_eq_erase]
 have hMO:∀ Z,Z≠X→ Z≠Y→ M.solids Z= W.solids Z:=by
  intro Z hZX hZY
  rw [hm,z111,W.z153 X Y ∅ {q} (v q) Z hZX hZY hsa hsq]
 have hFO:∀ Z,Z≠X→ Z≠Y→ M.fluid Z= W.fluid Z:=by
  intro Z hZX hZY
  rw [hm,z163,W.z196 X Y ∅ {q} (v q) Z hZX hZY]
 have hPX:M.pebbles v X= insert q (W.pebbles v X):=by
  ext e
  simp only [pebbles,hMX,Finset.mem_filter,Finset.mem_insert]
  have hqp:=(Finset.mem_filter.mp hq).2
  by_cases he:e=q <;> simp [he,hqp]
 have hPY:M.pebbles v Y=(W.pebbles v Y).erase q:=by
  ext e; simp only [pebbles,hMY,Finset.mem_filter,Finset.mem_erase]; tauto
 have hpMX:M.z2 v X=3:=by
  unfold z2
  rw [hPX,Finset.card_insert_of_notMem (show q∉W.pebbles v X from fun he => hqNX (Finset.mem_filter.mp he).1)]
  change W.z2 v X+1=3
  omega
 have hpMYeq:M.z2 v Y+1=W.z2 v Y:=by
  unfold z2
  rw [hPY,Finset.card_erase_of_mem hq]
  change W.z2 v Y-1+1=W.z2 v Y
  omega
 have hpMY:3≤ M.z2 v Y:=by omega
 have hPO:∀ Z,Z≠X→ Z≠Y→ M.pebbles v Z= W.pebbles v Z:=by
  intro Z hZX hZY; unfold pebbles; rw [hMO Z hZX hZY]
 have hPCO:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z= W.z2 v Z:=
  fun Z hZX hZY => congrArg Finset.card (hPO Z hZX hZY)
 have hIce:∀ Z,M.ice v Z= W.ice v Z:=by
  intro Z; ext e
  have hqn:¬IsIce v q:=fun he => not_lt_of_ge (Finset.mem_filter.mp hq).2 he.2
  by_cases heq:e=q
  ·subst e; simp [ice,hqn]
  ·simp only [ice,solids,Finset.mem_filter,hMl,hOtherLoc e heq]
 obtain ⟨hps,his,htw⟩:=W.z592 M v hMl hMr h.z33 h.ice_solid h.true_water
 have hpc:(M.z5 v).card=(W.z5 v).card:=by simp only [z5,hMl]
 have hCore:M.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,hpc.symm ▸ h.pebbles_ge,?_,hps,his,htw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ
   by_cases hZX:Z=X
   ·subst Z; omega
   ·by_cases hZY:Z=Y
    ·subst Z; omega
    ·rw [hPCO Z hZX hZY]; exact h.min_two Z (hMc ▸ hZ)
  ·intro Z hZ; rw [hIce Z]; exact h.ice_unique Z (hMc ▸ hZ)
  ·intro Z hZ hp e he
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMl]
   exact h.two_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp) e ((hPO Z hZX hZY) ▸ he)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z
    have haM:a∈M.pebbles v X:=hPX ▸ Finset.mem_insert_of_mem ha
    exact ⟨a,haM,by rw [hMl,har]; have hh:=h.two_early X hX hpX a ha; omega⟩
   ·by_cases hZY:Z=Y
    ·subst Z
     obtain ⟨e,he,heq,hr⟩:=hretain (by omega)
     exact ⟨e,hPY ▸ Finset.mem_erase.mpr ⟨heq,he⟩,by rw [hMl]; exact hr⟩
    ·obtain ⟨e,he,hr⟩:=h.three_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
     exact ⟨e,(hPO Z hZX hZY).symm ▸ he,by rw [hMl]; exact hr⟩
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMv Z]
   exact h.two_clean Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hp
   by_cases hZY:Z=Y
   ·subst Z; rw [hMv Y]; exact hcleanY
   ·have hZX:Z≠X:=by rintro rfl; omega
    rw [hMv Z]
    exact h.z104 Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   rw [hPCO Z hZX hZY]
   exact h.deficient_three Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMd Z (hMc ▸ hZ)]
   exact h.deficient_entry Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMv Z]
   exact h.deficit_le Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   have hp:=h.protection Z (hMc ▸ hZ) (hMv Z ▸ hd)
   unfold z20 at hp ⊢
   rw [hMO Z hZX hZY,hFO Z hZX hZY]
   exact hp
  ·simpa only [hMl] using! h.largest_lt
  ·simpa only [z151,hMl] using! h.frontier
 refine ⟨hM,hCore,hMl,hMc,hMr,hMv,hMd,hpMX,hpMYeq,(hIce X).trans hiceX,?_,?_,?_⟩
 ·rw [hMX]; exact Finset.mem_insert_of_mem haS
 ·simpa [z156,hqNX] using! hFX
 ·change M.fluid Y= W.fluid Y+v q
  rw [hm,z163,W.z164 X Y ∅ {q} (v q) hXY]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z1453 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a q:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:5≤ W.z2 v Y)
  (hiceX:W.ice v X=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  let M:=W.z120 v X q
  M.z6 v∧M.StageTwoCriticalCore v k γ∧
   M.live= W.live∧M.z0= W.z0∧M.registry= W.registry∧
   (∀ Z,M.z3 v Z= W.z3 v Z)∧
   (∀ Z∈W.z0,M.deficits Z= W.deficits Z)∧
   M.z2 v X=3∧4≤ M.z2 v Y∧M.ice v X=∅∧
   a∈M.solids X∧M.fluid X= W.fluid X-v q∧M.fluid Y= W.fluid Y+v q:=by
 obtain ⟨hM,hCore,hMl,hMc,hMr,hMv,hMd,hpMX,hpMY,hIce,haM,hFX,hFY⟩:=
  h.z1002 W v hW X Y a q hX hY hXY ha hq hpX (by omega)
   (by intro he; omega) hiceX har hmax
 exact ⟨hM,hCore,hMl,hMc,hMr,hMv,hMd,hpMX,by omega,hIce,haM,hFX,hFY⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem z79.z377 {W Q:z1 Id C} {v u:Id→ ℝ} {n:ℕ}
  (ht:z79 W v Q u n) (X:C) (hpX:W.z2 v X<4) :
  Q.ice u X=W.ice v X:=by
 classical
 induction ht with
 | refl => rfl
 | @step W Q v u n Z e hZ he hi hp tail ih =>
  have hZX:Z≠X:=by rintro rfl; omega
  have hen:e∉W.ice v X:=fun hh => Finset.disjoint_left.mp (W.z35 hZX)
   he (Finset.mem_filter.mp hh).1
  have hpc:(W.z68 v e).z2 (Function.update v e (1/9)) X=W.z2 v X:=
   congrArg Finset.card (W.z367 v e hi X)
  rw [ih (by rw [hpc]; exact hpX),W.z454,Finset.erase_eq_of_notMem hen]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StageTwoCriticalCore.z1460 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a e q:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:5≤ W.z2 v Y)
  (he:e∈W.ice v X) (hiceY:W.ice v Y=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  let M:=W.z73 v X Y e q
  M.z6 v∧M.StageTwoCriticalCore v k γ∧
   M.live= W.live∧M.z0= W.z0∧M.registry= W.registry∧
   (∀ Z,M.z3 v Z= W.z3 v Z)∧
   (∀ Z∈W.z0,M.deficits Z= W.deficits Z)∧
   M.z2 v X=3∧4≤ M.z2 v Y∧M.ice v X=∅∧
   a∈M.solids X∧M.fluid X= W.fluid X-(v q-v e)∧M.fluid Y= W.fluid Y+(v q-v e):=by
 classical
 let M:=W.z73 v X Y e q
 have haS:=(Finset.mem_filter.mp ha).1
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hqLoc:=((W.z8 Y q).mp hqS).2
 have hqNX:q∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hqS
 have heS:=(Finset.mem_filter.mp he).1
 have heI:=(Finset.mem_filter.mp he).2
 have hIceX:=W.z561 v X e he (h.ice_unique X hX)
 have hsolX:W.solids X= W.pebbles v X ∪ {e}:=by
  rw [W.z269 v h.true_water X,hIceX]
 have hep:e∉W.pebbles v X:=fun hp => not_lt_of_ge (Finset.mem_filter.mp hp).2 heI.2
 have hsumX:(∑ f∈W.pebbles v X,v f)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.pebbles v X) (fun f hf =>
   (W.z110 v ((W.z8 X f).mp (Finset.mem_filter.mp hf).1).1).trans hmax)
  have hcard:(W.pebbles v X).card=2:=hpX
  simpa [hcard] using! hh
 have hvq:=(W.z110 v hqL).trans hmax
 have hcleanX:=h.two_clean X hX hpX
 have hcleanY:=h.z104 Y hY (by omega)
 have hpay:v q-v e≤ W.fluid X:=by
  rw [z3,hsolX,Finset.sum_union (Finset.disjoint_singleton_right.mpr hep),Finset.sum_singleton] at hcleanX
  linarith
 have hnon:0≤ v q-v e:=by have hh:=(Finset.mem_filter.mp hq).2; change (2/9:ℝ)≤ v q at hh; linarith [heI.2]
 have hM:M.z6 v:=W.z239 v X Y {e} {q} (v q-v e) hW hX hY hXY
  (Finset.singleton_subset_iff.mpr heS) (Finset.singleton_subset_iff.mpr hqS) hpay
  (by linarith [hW.1.z43 Y hY])
 have hMl:M.live=W.live:=rfl
 have hMc:M.z0=W.z0:=rfl
 have hMr:M.registry=W.registry:=W.z215 v X Y {e} {q} (v q-v e)
  (Finset.singleton_subset_iff.mpr heS) (Finset.singleton_subset_iff.mpr hqS)
 have hMv:∀ Z,M.z3 v Z=W.z3 v Z:=W.z498 v X Y e q hXY heS hqS
 have hMd:∀ Z∈W.z0,M.deficits Z=W.deficits Z:=
  fun Z hZ => W.z647 v X Y e q hXY heS hqS hW.2 Z hZ
 have hm:M= W.exchange v X Y {e} {q} (v q-v e):=rfl
 have hsa:({e}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr heS
 have hsq:({q}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr hqS
 have hMO:∀ Z,Z≠X→ Z≠Y→ M.solids Z= W.solids Z:=by
  intro Z hZX hZY
  rw [hm,z111,W.z153 X Y {e} {q} (v q-v e) Z hZX hZY hsa hsq]
 have hFO:∀ Z,Z≠X→ Z≠Y→ M.fluid Z= W.fluid Z:=by
  intro Z hZX hZY
  rw [hm,z163,W.z196 X Y {e} {q} (v q-v e) Z hZX hZY]
 obtain ⟨hPX,hPY,hPO⟩:=W.z560 v X Y e q hXY he hq
 change M.pebbles v X= insert q (W.pebbles v X) at hPX
 change M.pebbles v Y=(W.pebbles v Y).erase q at hPY
 change (∀ Z,Z≠X→ Z≠Y→ M.pebbles v Z=W.pebbles v Z) at hPO
 have hpMX:M.z2 v X=3:=by
  unfold z2
  rw [hPX,Finset.card_insert_of_notMem (show q∉W.pebbles v X from fun he => hqNX (Finset.mem_filter.mp he).1)]
  change W.z2 v X+1=3
  omega
 have hpMY:4≤ M.z2 v Y:=by
  unfold z2
  rw [hPY,Finset.card_erase_of_mem hq]
  change 4≤ W.z2 v Y-1
  omega
 have hPCO:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z= W.z2 v Z:=
  fun Z hZX hZY => congrArg Finset.card (hPO Z hZX hZY)
 obtain ⟨hIX,hIY,hIO⟩:=W.z559 v X Y e q hXY he hq (h.ice_unique X hX) hiceY
 change M.ice v X=∅ at hIX
 change M.ice v Y={e} at hIY
 change (∀ Z,Z≠X→ Z≠Y→ M.ice v Z=W.ice v Z) at hIO
 obtain ⟨hps,his,htw⟩:=W.z592 M v hMl hMr h.z33 h.ice_solid h.true_water
 have hpc:(M.z5 v).card=(W.z5 v).card:=by simp only [z5,hMl]
 have hCore:M.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,hpc.symm ▸ h.pebbles_ge,?_,hps,his,htw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ
   by_cases hZX:Z=X
   ·subst Z; omega
   ·by_cases hZY:Z=Y
    ·subst Z; omega
    ·rw [hPCO Z hZX hZY]; exact h.min_two Z (hMc ▸ hZ)
  ·intro Z hZ
   by_cases hZX:Z=X
   ·subst Z; rw [hIX]; simp
   ·by_cases hZY:Z=Y
    ·subst Z; rw [hIY]; simp
    ·rw [hIO Z hZX hZY]; exact h.ice_unique Z (hMc ▸ hZ)
  ·intro Z hZ hp e he
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMl]
   exact h.two_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp) e ((hPO Z hZX hZY) ▸ he)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z
    have haM:a∈M.pebbles v X:=hPX ▸ Finset.mem_insert_of_mem ha
    exact ⟨a,haM,by rw [hMl,har]; have hh:=h.two_early X hX hpX a ha; omega⟩
   ·have hZY:Z≠Y:=by rintro rfl; omega
    obtain ⟨e,he,hr⟩:=h.three_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
    exact ⟨e,(hPO Z hZX hZY).symm ▸ he,by rw [hMl]; exact hr⟩
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMv Z]
   exact h.two_clean Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hp
   by_cases hZY:Z=Y
   ·subst Z; rw [hMv Y]; exact hcleanY
   ·have hZX:Z≠X:=by rintro rfl; omega
    rw [hMv Z]
    exact h.z104 Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   rw [hPCO Z hZX hZY]
   exact h.deficient_three Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMd Z (hMc ▸ hZ)]
   exact h.deficient_entry Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMv Z]
   exact h.deficit_le Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   have hp:=h.protection Z (hMc ▸ hZ) (hMv Z ▸ hd)
   unfold z20 at hp ⊢
   rw [hMO Z hZX hZY,hFO Z hZX hZY]
   exact hp
  ·simpa only [hMl] using! h.largest_lt
  ·simpa only [z151,hMl] using! h.frontier
 refine ⟨hM,hCore,hMl,hMc,hMr,hMv,hMd,hpMX,hpMY,hIX,?_,?_,?_⟩
 ·have haM:a∈M.pebbles v X:=hPX ▸ Finset.mem_insert_of_mem ha
  exact (Finset.mem_filter.mp haM).1
 ·change M.fluid X= W.fluid X-(v q-v e)
  rw [hm,z163,W.z184 X Y {e} {q} (v q-v e) hXY]
 ·change M.fluid Y= W.fluid Y+(v q-v e)
  rw [hm,z163,W.z164 X Y {e} {q} (v q-v e) hXY]
theorem z1685 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (a y:Id) (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hy:z44 (W.solids Y) v y)
  (hall:∀e∈W.solids Y,IsPebble v e) (hp:W.z2 v Y=3)
  (hsmall:v a≤(1/3:ℝ)) (hysm:v y≤(1/3:ℝ))
  (htype:1≤W.z3 v Y∨W.z20 v Y τ) :
  v a-v y≤W.fluid Y:=by
 classical
 rcases htype with hclean | hprot
 ·have hs:W.pebbles v Y=W.solids Y:=Finset.filter_eq_self.mpr hall
  have hc:(W.solids Y).card=3:=by rw [←hs]; exact hp
  have hsum:(∑e∈W.solids Y,v e)≤3*v y:=by
   have hh:=Finset.sum_le_sum (fun e he => hy.value_le he (hall e he))
   simpa only [Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] using! hh
  unfold z3 at hclean
  linarith
 ·have hf:=W.z690 v Y y τ hall hy hprot
  linarith
theorem z1667 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) (τ:ℝ) (hτ:(4/9:ℝ)≤τ)
  (hW:W.z6 v) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y) (hall:∀e∈W.solids Y,IsPebble v e)
  (hpY:W.z2 v Y=3) (hsmall:∀e∈W.live,v e≤(1/3:ℝ))
  (htype:1≤W.z3 v Y∨W.z20 v Y τ) :
  let M:=W.exchange v Y X {y} {a} (v a-v y)
  M.z6 v∧W.z55 M v Y∧a∈M.solids Y∧y∈M.solids X∧
   (W.z20 v Y τ→ M.z20 v Y τ)∧
   M.fluid Y=W.fluid Y-(v a-v y)∧M.fluid X=W.fluid X+(v a-v y)∧
   (∀e,e≠a→ e≠y→ M.location e=W.location e):=by
 classical
 let M:=W.exchange v Y X {y} {a} (v a-v y)
 have hyL:=((W.z8 Y y).mp hy.1).1
 have hfund:=W.z1685 v Y a y τ hτ hy hall hpY (hsmall a hfirst.1) (hsmall y hyL) htype
 obtain ⟨hM,he⟩:=W.z360 v hW hY hX hXY.symm hy.1 ha
  hy.2.1 hfirst.2.1 (hfirst.value_le hyL hy.2.1) hfund
 have hMY:M.solids Y=insert a ((W.solids Y).erase y):=by
  simpa only [M,z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   W.z203 Y X {y} {a} (v a-v y) hXY.symm
    (Finset.singleton_subset_iff.mpr hy.1) (Finset.singleton_subset_iff.mpr ha)
 have hMX:M.solids X=insert y ((W.solids X).erase a):=by
  simpa only [M,z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   W.z204 Y X {y} {a} (v a-v y) hXY.symm
    (Finset.singleton_subset_iff.mpr hy.1) (Finset.singleton_subset_iff.mpr ha)
 have hFY:M.fluid Y=W.fluid Y-(v a-v y):=W.z184 Y X {y} {a} (v a-v y) hXY.symm
 refine ⟨hM,he,(by rw [hMY]; simp),(by rw [hMX]; simp),?_,hFY,
  W.z164 Y X {y} {a} (v a-v y) hXY.symm,?_⟩
 ·intro hp
  have hnewFirst:z44 (M.solids Y) v a:=by
   refine ⟨by rw [hMY]; simp,hfirst.2.1,?_⟩
   intro e he hpe
   exact hfirst.2.2 e (((M.z8 Y e).mp he).1) hpe
  have hf:=W.z690 v Y y τ hall hy hp
  have ht:=W.z345 v Y τ hp
  have htM:2*τ≤M.fluid Y+∑e∈M.solids Y,v e:=by
   change 2*τ≤M.z3 v Y
   rw [he.values]
   exact ht
  exact ⟨(z372 (M.solids Y) (M.fluid Y) v τ a hnewFirst
   (by linarith [hsmall a hfirst.1]) (by rw [hFY]; linarith) htM).toWhole⟩
 ·intro e hea hey
  exact W.z235 Y X {y} {a} (v a-v y)
   (by simpa using! hey) (by simpa using! hea)
theorem StageTwoCriticalCore.z1699 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:0<k)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=3) (hpY:W.z2 v Y=3)
  (hiY:W.ice v Y=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃ y,z44 (W.solids Y) v y∧
   let M:=W.exchange v Y X {y} {a} (v a-v y)
   M.z6 v∧W.z55 M v Y∧M.StageTwoCriticalCore v k γ∧
   a∈M.pebbles v Y∧y∈M.pebbles v X∧
   M.ice v Y=∅∧(∀Z,M.ice v Z=W.ice v Z)∧
   M.fluid Y=W.fluid Y-(v a-v y)∧M.fluid X=W.fluid X+(v a-v y)∧
   (z4 v M.live.toList).idxOf y<k:=by
 classical
 have haS:=(Finset.mem_filter.mp ha).1
 have haL:=((W.z8 X a).mp haS).1
 have hpa:=(Finset.mem_filter.mp ha).2
 have hf:=W.z311 v a haL hpa har
 obtain ⟨e,he,her⟩:=h.three_early Y hY hpY
 obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
 have hyL:=((W.z8 Y y).mp hy.1).1
 have hyr:(z4 v W.live.toList).idxOf y<k:=by
  by_cases hye:y=e
  ·simpa only [hye] using! her
  ·have heL:=((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1
   have hh:=(z335 _ v (z155 v W.live.toList)
    (by simpa using! hyL) (by simpa using! heL) hye).mp
    (hy.2.2 e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
   exact hh.trans her
 have ht:1≤W.z3 v Y∨W.z20 v Y (z42 γ):=by
  by_cases hh:1≤W.z3 v Y
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Y hY (lt_of_not_ge hh))
 obtain ⟨hM,hEff,haM,hyM,hProt,hFY,hFX,hLoc⟩:=W.z1667 v X Y a y
  (z42 γ) (z107 γ h.gamma_ge).1 hW hX hY hXY haS hf hy
  (W.z317 v h.true_water Y hiY) hpY
  (fun _ he => (W.z110 v he).trans hmax) ht
 let M:=W.exchange v Y X {y} {a} (v a-v y)
 have hIce:∀Z,M.ice v Z=W.ice v Z:=hEff.z357.ice
 have haP:a∈M.pebbles v Y:=Finset.mem_filter.mpr ⟨haM,hpa⟩
 have hyP:y∈M.pebbles v X:=Finset.mem_filter.mpr ⟨hyM,hy.2.1⟩
 have hOutside:∀Z,Z≠X→ Z≠Y→ M.pebbles v Z=W.pebbles v Z:=by
  intro Z hZX hZY
  ext f
  have hneq:∀f∈W.pebbles v Z,f≠a∧f≠y:=by
   intro f hf
   constructor
   ·intro hfa; subst f
    exact Finset.disjoint_left.mp (W.z35 hZX) (Finset.mem_filter.mp hf).1 haS
   ·intro hfy; subst f
    exact Finset.disjoint_left.mp (W.z35 hZY) (Finset.mem_filter.mp hf).1 hy.1
  have hsub:W.pebbles v Z⊆M.pebbles v Z:=by
   intro f hf
   have hs:=(W.z16 v Z f).mp hf
   have hl:=(W.z8 Z f).mp hs.1
   exact (M.z16 v Z f).mpr ⟨(M.z8 Z f).mpr
    ⟨hEff.live ▸ hl.1,(hLoc f (hneq f hf).1 (hneq f hf).2).trans hl.2⟩,hs.2⟩
  exact Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub (hEff.pebbleCounts Z).le).symm f
 have hCore:M.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,by simpa only [z5,hEff.live] using! h.pebbles_ge,
   fun Z hZ => by rw [hEff.pebbleCounts]; exact h.min_two Z (hEff.z0 ▸ hZ),
   W.z88 M (IsPebble v) (hEff.live ▸ Finset.Subset.refl _) hEff.registry h.z33,
   W.z88 M (IsIce v) (hEff.live ▸ Finset.Subset.refl _) hEff.registry h.ice_solid,
   hEff.z303 h.true_water,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ; rw [hIce Z]; exact h.ice_unique Z (hEff.z0 ▸ hZ)
  ·intro Z hZ hp f hfp
   have hZX:Z≠X:=by intro hz; subst Z; rw [hEff.pebbleCounts,hpX] at hp; omega
   have hZY:Z≠Y:=by intro hz; subst Z; rw [hEff.pebbleCounts,hpY] at hp; omega
   rw [hEff.live]
   exact h.two_early Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp) f ((hOutside Z hZX hZY) ▸ hfp)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z; exact ⟨y,hyP,by simpa only [hEff.live] using! hyr⟩
   ·by_cases hZY:Z=Y
    ·subst Z; exact ⟨a,haP,by rw [hEff.live,har]; exact hk⟩
    ·obtain ⟨f,hf,hfr⟩:=h.three_early Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp)
     exact ⟨f,(hOutside Z hZX hZY).symm ▸ hf,by simpa only [hEff.live] using! hfr⟩
  ·intro Z hZ hp; rw [hEff.values]; exact h.two_clean Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp)
  ·intro Z hZ hp; rw [hEff.values]; exact h.z104 Z (hEff.z0 ▸ hZ) (by rwa [hEff.pebbleCounts] at hp)
  ·intro Z hZ hd; rw [hEff.pebbleCounts]; exact h.deficient_three Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd; rw [hEff.lists Z (hEff.z0 ▸ hZ)]; exact h.deficient_entry Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd; rw [hEff.values]; exact h.deficit_le Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd
   have hp:=h.protection Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
   by_cases hZY:Z=Y
   ·subst Z; exact hProt hp
   ·exact hEff.protection Z hZY (z42 γ) hp
  ·simpa only [hEff.live] using! h.largest_lt
  ·simpa only [z151,hEff.live] using! h.frontier
 exact ⟨y,hy,hM,hEff,hCore,haP,hyP,(hIce Y).trans hiY,hIce,hFY,hFX,
  by simpa only [hEff.live] using! hyr⟩
theorem z1111 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (a y:Id) (hw:W.z48 v)
  (hy:z44 (W.solids Y) v y) (hp:W.z2 v Y=2)
  (hi:(W.ice v Y).card≤1) (hsmall:v a≤(1/3:ℝ)) (hysm:v y≤(1/3:ℝ))
  (hclean:1≤W.z3 v Y):v a-v y<W.fluid Y:=by
 classical
 have hsum:(∑e∈W.pebbles v Y,v e)≤2*v y:=by
  have hh:=Finset.sum_le_sum (s:=W.pebbles v Y)
   (fun e he => hy.value_le (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
  have hc:(W.pebbles v Y).card=2:=hp
  simpa only [Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] using! hh
 have hIce:(∑e∈W.ice v Y,v e)<(2/9:ℝ):=by
  by_cases hne:(W.ice v Y).Nonempty
  ·obtain ⟨e,he⟩:=hne
   rw [W.z561 v Y e he hi,Finset.sum_singleton]
   exact (Finset.mem_filter.mp he).2.2
  ·rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
   norm_num
 have hd:Disjoint (W.pebbles v Y) (W.ice v Y):=Finset.disjoint_left.mpr (by
  intro e he hie
  exact not_lt_of_ge (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hie).2.2)
 rw [z3,W.z269 v hw Y,Finset.sum_union hd] at hclean
 linarith
theorem StageTwoCriticalCore.z1700 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:0<k)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:W.z2 v X=3) (hpY:W.z2 v Y=2)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃y,z44 (W.solids Y) v y∧
   let M:=W.exchange v Y X {y} {a} (v a-v y)
   M.z6 v∧W.z55 M v Y∧M.StageTwoCriticalCore v k γ∧
   a∈M.pebbles v Y∧y∈M.pebbles v X∧
   (∀Z,M.ice v Z=W.ice v Z)∧
   M.fluid Y=W.fluid Y-(v a-v y)∧M.fluid X=W.fluid X+(v a-v y)∧
   0<M.fluid Y∧(z4 v M.live.toList).idxOf y<k:=by
 classical
 have haS:=(Finset.mem_filter.mp ha).1
 have haL:=((W.z8 X a).mp haS).1
 have hpa:=(Finset.mem_filter.mp ha).2
 have hf:=W.z311 v a haL hpa har
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Y).card by change 0<W.z2 v Y; omega)
 obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
 have hyP0:y∈W.pebbles v Y:=Finset.mem_filter.mpr ⟨hy.1,hy.2.1⟩
 have hyL:=((W.z8 Y y).mp hy.1).1
 have hyr:=h.two_early Y hY hpY y hyP0
 have hfund:=W.z1111 v Y a y h.true_water hy hpY (h.ice_unique Y hY)
  ((W.z110 v haL).trans hmax) ((W.z110 v hyL).trans hmax)
  (h.two_clean Y hY hpY)
 obtain ⟨hM,hEff⟩:=W.z360 v hW hY hX hXY.symm hy.1 haS
  hy.2.1 hpa (hf.value_le hyL hy.2.1) hfund.le
 let M:=W.exchange v Y X {y} {a} (v a-v y)
 have hMY:M.solids Y=insert a ((W.solids Y).erase y):=by
  simpa only [M,z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   W.z203 Y X {y} {a} (v a-v y) hXY.symm
    (Finset.singleton_subset_iff.mpr hy.1) (Finset.singleton_subset_iff.mpr haS)
 have hMX:M.solids X=insert y ((W.solids X).erase a):=by
  simpa only [M,z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   W.z204 Y X {y} {a} (v a-v y) hXY.symm
    (Finset.singleton_subset_iff.mpr hy.1) (Finset.singleton_subset_iff.mpr haS)
 have hFY:M.fluid Y=W.fluid Y-(v a-v y):=W.z184 Y X {y} {a} (v a-v y) hXY.symm
 have hFX:M.fluid X=W.fluid X+(v a-v y):=W.z164 Y X {y} {a} (v a-v y) hXY.symm
 have hLoc:∀f,f≠a→ f≠y→ M.location f=W.location f:=by
  intro f hfa hfy
  exact W.z235 Y X {y} {a} (v a-v y)
   (by simpa using! hfy) (by simpa using! hfa)
 have hIce:∀Z,M.ice v Z=W.ice v Z:=hEff.z357.ice
 have haP:a∈M.pebbles v Y:=Finset.mem_filter.mpr ⟨by rw [hMY]; simp,hpa⟩
 have hyP:y∈M.pebbles v X:=Finset.mem_filter.mpr ⟨by rw [hMX]; simp,hy.2.1⟩
 have hOutside:∀Z,Z≠X→ Z≠Y→ M.pebbles v Z=W.pebbles v Z:=by
  intro Z hZX hZY
  have hsub:W.pebbles v Z⊆M.pebbles v Z:=by
   intro f hf
   have hs:=(W.z16 v Z f).mp hf
   have hl:=(W.z8 Z f).mp hs.1
   have hfa:f≠a:=by
    intro hh; subst f
    exact Finset.disjoint_left.mp (W.z35 hZX) hs.1 haS
   have hfy:f≠y:=by
    intro hh; subst f
    exact Finset.disjoint_left.mp (W.z35 hZY) hs.1 hy.1
   exact (M.z16 v Z f).mpr ⟨(M.z8 Z f).mpr
    ⟨hEff.live ▸ hl.1,(hLoc f hfa hfy).trans hl.2⟩,hs.2⟩
  exact (Finset.eq_of_subset_of_card_le hsub (hEff.pebbleCounts Z).le).symm
 have hCore:M.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,by simpa only [z5,hEff.live] using! h.pebbles_ge,
   fun Z hZ => by rw [hEff.pebbleCounts]; exact h.min_two Z (hEff.z0 ▸ hZ),
   W.z88 M (IsPebble v) (hEff.live ▸ Finset.Subset.refl _) hEff.registry h.z33,
   W.z88 M (IsIce v) (hEff.live ▸ Finset.Subset.refl _) hEff.registry h.ice_solid,
   hEff.z303 h.true_water,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ; rw [hIce Z]; exact h.ice_unique Z (hEff.z0 ▸ hZ)
  ·intro Z hZ hp f hfp
   have hZX:Z≠X:=by intro hz; subst Z; rw [hEff.pebbleCounts,hpX] at hp; omega
   rw [hEff.live]
   by_cases hZY:Z=Y
   ·subst Z
    have hfS:=(Finset.mem_filter.mp hfp).1
    rw [hMY] at hfS
    rcases Finset.mem_insert.mp hfS with hfa | hfOld
    ·subst f; rw [har]; exact hk
    ·exact h.two_early Y hY hpY f (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hfOld,(Finset.mem_filter.mp hfp).2⟩)
   ·exact h.two_early Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp) f ((hOutside Z hZX hZY) ▸ hfp)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z; exact ⟨y,hyP,by simpa only [hEff.live] using! hyr⟩
   ·have hZY:Z≠Y:=by intro hz; subst Z; rw [hEff.pebbleCounts,hpY] at hp; omega
    obtain ⟨f,hf,hfr⟩:=h.three_early Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp)
    exact ⟨f,(hOutside Z hZX hZY).symm ▸ hf,by simpa only [hEff.live] using! hfr⟩
  ·intro Z hZ hp; rw [hEff.values]; exact h.two_clean Z (hEff.z0 ▸ hZ) ((hEff.pebbleCounts Z).symm.trans hp)
  ·intro Z hZ hp; rw [hEff.values]; exact h.z104 Z (hEff.z0 ▸ hZ) (by rwa [hEff.pebbleCounts] at hp)
  ·intro Z hZ hd; rw [hEff.pebbleCounts]; exact h.deficient_three Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd; rw [hEff.lists Z (hEff.z0 ▸ hZ)]; exact h.deficient_entry Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd; rw [hEff.values]; exact h.deficit_le Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd)
  ·intro Z hZ hd
   have hZY:Z≠Y:=by
    intro hz; subst Z
    have hvY:=h.two_clean Y hY hpY
    rw [hEff.values] at hd
    linarith
   exact hEff.protection Z hZY (z42 γ)
    (h.protection Z (hEff.z0 ▸ hZ) ((hEff.values Z) ▸ hd))
  ·simpa only [hEff.live] using! h.largest_lt
  ·simpa only [z151,hEff.live] using! h.frontier
 exact ⟨y,hy,hM,hEff,hCore,haP,hyP,hIce,hFY,hFX,by rw [hFY]; linarith,
  by simpa only [hEff.live] using! hyr⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem StageTwoCriticalCore.z583
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ)
  (h3:¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)
  (h2:¬∃Y∈W.z0,W.z2 v Y=2):W.z218 v:=by
 intro Y hY
 by_cases hp:4≤W.z2 v Y
 ·exact Or.inl hp
 have hmin:=h.min_two Y hY
 have hne:W.z2 v Y≠2:=fun hh => h2 ⟨Y,hY,hh⟩
 have hp3:W.z2 v Y=3:=by omega
 exact Or.inr ⟨hp3,Finset.nonempty_iff_ne_empty.mpr (fun hi => h3 ⟨Y,hY,hp3,hi⟩)⟩
theorem z79.z1105 {W Q:z1 Id C}
  {v u:Id→ ℝ} {n k:ℕ} {γ:ℝ} (ht:z79 W v Q u n) :
  W.z6 v→ W.StageTwoCriticalCore v k γ→
   ∀X∈Q.z0,Q.deficits X=W.deficits X:=by
 induction ht with
 | refl => intro _ _ _ _; rfl
 | @step W Q v u n Z e hZ he hi hp tail ih =>
  intro hW hCore X hX
  have hN:=W.z470 v e Z he hW
  have hNC:=hCore.z68 W v hW Z hZ e he hi hp
  rw [ih hN hNC X hX]
  have hXW:X∈W.z0:=by rw [tail.z0] at hX; exact hX
  by_cases hXZ:X=Z
  ·subst X
   have hOld:=hW.2 Z hZ
   have hNew:=hN.2 Z hZ
   have hOldNil:W.deficits Z=[]:=by
    apply (z180 hOld.1).mp
    rw [hOld.2,z71]
    exact hCore.z104 Z hZ hp
   have hNewNil:(W.z68 v e).deficits Z=[]:=by
    apply (z180 hNew.1).mp
    rw [hNew.2,z71]
    exact W.z568 v hW Z hZ e he hi hp
   exact hNewNil.trans hOldNil.symm
  ·change (W.z100 v e (1/9)).deficits X=W.deficits X
   exact W.z508 v e (1/9) Z X he hXZ hXW hW.2
def z859 (W:z1 Id C) (v:Id→ ℝ)
  (G:z1 Id C) (u:Id→ ℝ):Prop:=
 ∃n,z79 W v G u n∧n≤(W.liveIce v).card∧
  G.z218 u∧G.live=W.live∧G.z0=W.z0∧
  G.registry=W.registry ∪ (W.liveIce v\G.liveIce u)∧
  (∀X,G.pebbles u X=W.pebbles v X)∧
  (∀X∈G.z0,G.deficits X=W.deficits X)∧
  (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)
theorem StageTwoCriticalCore.z789
  (W:z1 Id C) (v:Id→ ℝ) {γ:ℝ} {k:ℕ}
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v k γ)
  (hc:W.z0.card=k) (hv:W.z7 v w i U)
  (h3:¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)
  (h2:¬∃Y∈W.z0,W.z2 v Y=2) :
  ∃G u,W.z859 v G u∧G.z6 u∧
   G.StageTwoCriticalCore u k γ∧G.z7 u w i U∧
   G.z0.card=k∧(z37.z66 G).z102 u w i U k:=by
 classical
 have hSat:=h.z583 W v h3 h2
 obtain ⟨G,u,n,hTrace,hNb,hG,hCore,hGv,hLive,hCs,hPebs,hP,hWater,hDec,hNorm⟩:=
  h.z225 W v hW w i U hv
 have hSatG:G.z218 u:=by
  intro X hX
  have hXW:X∈W.z0:=hCs ▸ hX
  have hp:G.z2 u X=W.z2 v X:=congrArg Finset.card (hPebs X)
  rcases hSat X hXW with hFour | ⟨hThree,hIce⟩
  ·exact Or.inl (hp ▸ hFour)
  ·exact Or.inr ⟨hp.trans hThree,(hTrace.z377 X (by omega)).symm ▸ hIce⟩
 have hCard:G.z0.card=k:=by rw [hCs,hc]
 have hDense:=hSatG.z548 G u w i U k hG.1 hCard hGv
  hCore.pebbles_ge hCore.z33 hCore.true_water
 refine ⟨G,u,⟨n,hTrace,hNb,hSatG,hLive,hCs,hTrace.registry,hPebs,?_,hDec,?_⟩,
  hG,hCore,hGv,hCard,hDense⟩
 ·intro X hX
  exact hTrace.z1105 hW h X hX
 ·intro e he
  exact hTrace.z118 e he
noncomputable def z330 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact decide ((¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∧
  ¬∃Y∈W.z0,W.z2 v Y=2)
noncomputable def z396 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=3∧(W.ice v X).Nonempty∧
     (¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∧
     ∃Y∈W.z0,W.z2 v Y=2)
theorem z1234 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0<k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z396 v=true) :
  ∃a X Y,(z4 v W.live.toList)[0]?=some a∧a∈W.pebbles v X∧X∈W.z0∧
   W.z2 v X=3∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   Y∈W.z0∧X≠Y∧W.z2 v Y=2∧
   (¬∃Z∈W.z0,W.z2 v Z=3∧W.ice v Z=∅):=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hX⟩:=h.z33 a haL hpa
 have hh:v a≤(1/3:ℝ)∧W.z2 v X=3∧(W.ice v X).Nonempty∧
   (¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∧
   ∃Y∈W.z0,W.z2 v Y=2:=by
  simpa only [z396,show (z4 v W.live.toList)[0]?=some a from ha,hX,
   decide_eq_true_eq] using ht
 obtain ⟨Y,hY,hpY⟩:=hh.2.2.2.2
 refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hh.2.1,hh.2.2.1,har,hh.1,hY,?_,hpY,hh.2.2.2.1⟩
 intro he; subst Y
 omega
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
theorem z39.z1472
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hk:0<k) (hW:W.z6 v) (h:W.z39 v k γ)
  (hc:W.z0.card=k) (hv:W.z7 v w i U)
  (htest:W.z396 v=true) :
  ∃M u a Y,W.z474 v M u a Y∧
   M.z6 u∧M.z39 u k γ∧M.z7 u w i U∧
   M.z0.card=k∧M.live=W.live∧
   (z4 u M.live.toList)[0]?=some a∧a∈M.pebbles u Y∧
   Y∈M.z0∧M.z2 u Y=2∧
   (z4 u M.live.toList).idxOf a=0∧z10 M.live.toList u 0≤(1/3:ℝ)∧
   (∀Z,M.z2 u Z=W.z2 v Z)∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 obtain ⟨a,X,Y,hLookup,ha,hX,hpX,hiX,har,hsmall,hY,hXY,hpY,hNoThree⟩:=
  W.z1234 v hk hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨G,u,n,hTrace,hNb,hG,hCore,hGv,hGl,hGc,hGp,hGP,hWater,hDec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have haG:a∈G.pebbles u X:=(hGp X).symm ▸ ha
 have hpGX:G.z2 u X=3:=(congrArg Finset.card (hGp X)).trans hpX
 have hpGY:G.z2 u Y=2:=(congrArg Finset.card (hGp Y)).trans hpY
 have hiGX:(G.ice u X).Nonempty:=(hTrace.z377 X (by omega)).symm ▸ hiX
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (hTrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp haG).1).1,
   hTrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨y,hy,hM,hEff,hMC,haM,hyM,hIce,hFY,hFX,hFpos,hyr⟩:=
  hCore.z1700 G u hG hk X Y a hGX hGY hXY haG hpGX hpGY harG hmaxG
 let M:=G.exchange u Y X {y} {a} (u a-u y)
 have hMcard:M.z0.card=k:=by rw [hEff.z0,hGc,hc]
 have hMv:M.z7 u w i U:=by simpa only [z7,hEff.live] using! hGv
 have hMaL:=((M.z8 Y a).mp (Finset.mem_filter.mp haM).1).1
 have harM:(z4 u M.live.toList).idxOf a=0:=by rwa [hEff.live]
 have hLookupM:(z4 u M.live.toList)[0]?=some a:=by
  have hh:=List.getElem?_idxOf (show a∈z4 u M.live.toList by simpa using! hMaL)
  rwa [harM] at hh
 have hMI:M.z39 u k γ:=by
  refine ⟨hMC,?_⟩
  obtain ⟨e,he⟩:=(hIce X).symm ▸ hiGX
  exact ⟨e,Finset.mem_filter.mpr ⟨((M.z8 X e).mp (Finset.mem_filter.mp he).1).1,
   (Finset.mem_filter.mp he).2⟩⟩
 have hLists:∀Z∈M.z0,M.deficits Z=W.deficits Z:=by
  intro Z hZ
  have hZG:Z∈G.z0:=hEff.z0 ▸ hZ
  exact (hEff.lists Z hZG).trans (hTrace.z1105 hW h.toStageTwoCriticalCore Z hZG)
 refine ⟨M,u,a,Y,⟨G,n,X,y,hTrace,hNb,hLookup,hNoThree,hpGX,hiGX,hpGY,hy,rfl,hEff,hyM,
  by rwa [hc],hIce,hFY,hFX,hFpos,hEff.registry.trans hTrace.registry,hLists⟩,
  hM,hMI,hMv,hMcard,hEff.live.trans hGl,hLookupM,haM,hEff.z0.symm ▸ hGY,
  (hEff.pebbleCounts Y).trans hpGY,harM,by rw [hEff.live]; exact hmaxG,
  fun Z => (hEff.pebbleCounts Z).trans (congrArg Finset.card (hGp Z)),hDec,
  fun e he => hTrace.z118 e he⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
structure z382 (W M:z1 Id C)
  (v:Id→ ℝ) (X Y:C) (e q:Id):Prop where
 wellFormed:M.z6 v
 live:M.live=W.live
 z0:M.z0=W.z0
 registry:M.registry=W.registry
 values:∀ Z,M.z3 v Z=W.z3 v Z
 lists:∀ Z∈W.z0,M.deficits Z=W.deficits Z
 anchorSolids:M.solids X=insert q (W.pebbles v X)
 sourceSolids:M.solids Y=insert e ((W.solids Y).erase q)
 anchorPebbles:M.pebbles v X=insert q (W.pebbles v X)
 sourcePebbles:M.pebbles v Y=(W.pebbles v Y).erase q
 outsidePebbles:∀ Z,Z≠X→ Z≠Y→ M.pebbles v Z=W.pebbles v Z
 anchorCount:M.z2 v X=3
 sourceCount:M.z2 v Y+1=W.z2 v Y
 sourceCountThree:M.z2 v Y=3
 outsideCounts:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z=W.z2 v Z
 anchorIce:M.ice v X=∅
 sourceIce:M.ice v Y={e}
 outsideIce:∀ Z,Z≠X→ Z≠Y→ M.ice v Z=W.ice v Z
 outsideSolids:∀ Z,Z≠X→ Z≠Y→ M.solids Z=W.solids Z
 outsideFluid:∀ Z,Z≠X→ Z≠Y→ M.fluid Z=W.fluid Z
 otherLocations:∀ f,f≠q→ f≠e→ M.location f=W.location f
 anchorFluid:M.fluid X=W.fluid X-(v q-v e)
 sourceFluid:M.fluid Y=W.fluid Y+(v q-v e)
 pebblesSolid:M.z56 v
 iceSolid:M.IceSolid v
 trueWater:M.z48 v
theorem StageTwoCriticalCore.z1003
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (e q:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hq:q∈W.pebbles v Y) (hpX:W.z2 v X=2) (hpY:W.z2 v Y=4)
  (he:e∈W.ice v X) (hiceY:W.ice v Y=∅)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  W.z382 (W.z73 v X Y e q) v X Y e q:=by
 classical
 let M:=W.z73 v X Y e q
 have hXY:X≠Y:=by rintro rfl; omega
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hqLoc:=((W.z8 Y q).mp hqS).2
 have hqNX:q∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hqS
 have heS:=(Finset.mem_filter.mp he).1
 have heI:=(Finset.mem_filter.mp he).2
 have hIceX:=W.z561 v X e he (h.ice_unique X hX)
 have hsolX:W.solids X= W.pebbles v X ∪ {e}:=by
  rw [W.z269 v h.true_water X,hIceX]
 have hep:e∉W.pebbles v X:=fun hp => not_lt_of_ge (Finset.mem_filter.mp hp).2 heI.2
 have hsumX:(∑ f∈W.pebbles v X,v f)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.pebbles v X) (fun f hf =>
   (W.z110 v ((W.z8 X f).mp (Finset.mem_filter.mp hf).1).1).trans hmax)
  have hcard:(W.pebbles v X).card=2:=hpX
  simpa [hcard] using! hh
 have hvq:=(W.z110 v hqL).trans hmax
 have hcleanX:=h.two_clean X hX hpX
 have hcleanY:=h.z104 Y hY (by omega)
 have hpay:v q-v e≤ W.fluid X:=by
  rw [z3,hsolX,Finset.sum_union (Finset.disjoint_singleton_right.mpr hep),Finset.sum_singleton] at hcleanX
  linarith
 have hnon:0≤ v q-v e:=by have hh:=(Finset.mem_filter.mp hq).2; change (2/9:ℝ)≤ v q at hh; linarith [heI.2]
 have hM:M.z6 v:=W.z239 v X Y {e} {q} (v q-v e) hW hX hY hXY
  (Finset.singleton_subset_iff.mpr heS) (Finset.singleton_subset_iff.mpr hqS) hpay
  (by linarith [hW.1.z43 Y hY])
 have hMl:M.live=W.live:=rfl
 have hMc:M.z0=W.z0:=rfl
 have hMr:M.registry=W.registry:=W.z215 v X Y {e} {q} (v q-v e)
  (Finset.singleton_subset_iff.mpr heS) (Finset.singleton_subset_iff.mpr hqS)
 have hMv:∀ Z,M.z3 v Z=W.z3 v Z:=W.z498 v X Y e q hXY heS hqS
 have hMd:∀ Z∈W.z0,M.deficits Z=W.deficits Z:=
  fun Z hZ => W.z647 v X Y e q hXY heS hqS hW.2 Z hZ
 have hm:M= W.exchange v X Y {e} {q} (v q-v e):=rfl
 have hsa:({e}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr heS
 have hsq:({q}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr hqS
 have hMO:∀ Z,Z≠X→ Z≠Y→ M.solids Z= W.solids Z:=by
  intro Z hZX hZY
  rw [hm,z111,W.z153 X Y {e} {q} (v q-v e) Z hZX hZY hsa hsq]
 have hFO:∀ Z,Z≠X→ Z≠Y→ M.fluid Z= W.fluid Z:=by
  intro Z hZX hZY
  rw [hm,z163,W.z196 X Y {e} {q} (v q-v e) Z hZX hZY]
 obtain ⟨hPX,hPY,hPO⟩:=W.z560 v X Y e q hXY he hq
 change M.pebbles v X= insert q (W.pebbles v X) at hPX
 change M.pebbles v Y=(W.pebbles v Y).erase q at hPY
 change (∀ Z,Z≠X→ Z≠Y→ M.pebbles v Z=W.pebbles v Z) at hPO
 have hpMX:M.z2 v X=3:=by
  unfold z2
  rw [hPX,Finset.card_insert_of_notMem (show q∉W.pebbles v X from fun he => hqNX (Finset.mem_filter.mp he).1)]
  change W.z2 v X+1=3
  omega
 have hpMY:M.z2 v Y=3:=by
  unfold z2
  rw [hPY,Finset.card_erase_of_mem hq]
  change W.z2 v Y-1=3
  omega
 have hPCO:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z= W.z2 v Z:=
  fun Z hZX hZY => congrArg Finset.card (hPO Z hZX hZY)
 obtain ⟨hIX,hIY,hIO⟩:=W.z559 v X Y e q hXY he hq (h.ice_unique X hX) hiceY
 change M.ice v X=∅ at hIX
 change M.ice v Y={e} at hIY
 change (∀ Z,Z≠X→ Z≠Y→ M.ice v Z=W.ice v Z) at hIO
 obtain ⟨hps,his,htw⟩:=W.z592 M v hMl hMr h.z33 h.ice_solid h.true_water
 have hpc:(M.z5 v).card=(W.z5 v).card:=by simp only [z5,hMl]
 have hSX:M.solids X=insert q (W.pebbles v X):=by
  rw [M.z269 v htw X,hIX,Finset.union_empty,hPX]
 have hSY:M.solids Y=insert e ((W.solids Y).erase q):=by
  rw [hm,z111,W.z204 X Y {e} {q} (v q-v e) hXY hsa hsq]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_comm]
 refine ⟨hM,hMl,hMc,hMr,hMv,hMd,hSX,hSY,hPX,hPY,hPO,hpMX,(by rw [hpMY,hpY]),hpMY,hPCO,hIX,hIY,hIO,hMO,hFO,?_,?_,?_,hps,his,htw⟩
 ·intro f hfq hfe
  exact W.z235 X Y {e} {q} (v q-v e) (by simpa using! hfe) (by simpa using! hfq)
 ·change M.fluid X=W.fluid X-(v q-v e)
  rw [hm,z163,W.z184 X Y {e} {q} (v q-v e) hXY]
 ·change M.fluid Y=W.fluid Y+(v q-v e)
  rw [hm,z163,W.z164 X Y {e} {q} (v q-v e) hXY]
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem StageTwoCriticalCore.z1467 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a q iceId:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=4)
  (hIce:iceId∈W.ice v X) (hiceY:W.ice v Y=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃ b c,
   let M:=W.z73 v X Y iceId q
   let ids:=z4 v W.live.toList
   let R:=M.z74 v X ids ell t b c
   let Q:=M.z84 v X Y ids ell t b c
   let b':=z50 ids ell b
   let c':=z50 ids t c
   W.z382 M v X Y iceId q∧
   M.solids X={a,b,c}∧0< ids.idxOf b∧ids.idxOf b< ids.idxOf c∧
   R.z6 v∧M.z55 R v X∧R.solids X={a,b',c'}∧
   b'∈W.live∧c'∈W.live∧IsPebble v b'∧IsPebble v c'∧
   ids.idxOf b'=min ell (ids.idxOf b)∧ids.idxOf c'=min t (ids.idxOf c)∧
   0< ids.idxOf b'∧ids.idxOf b'< ids.idxOf c'∧
   R.fluid X=W.z3 v X-(v a+v b'+v c')∧
   (t< ids.idxOf c→ v a+v b'+v c'<(25/27:ℝ))∧
   (v c<(7/27:ℝ)→ v a+v b'+v c'<(25/27:ℝ))∧
   Q.z6 v∧Q.z7 v w i nextU∧
   Q.live=W.live\{a,b',c'}∧Q.registry=W.registry∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.z18 v≤W.z18 v∧
   (∀ Z∈Q.z0,
    Q.solids Z=R.solids Z∧Q.z2 v Z=M.z2 v Z∧
    Q.fluid Z=R.fluid Z+z21 (R.fluid X) Y Z∧
    M.fluid Z≤R.fluid Z∧
    Q.z3 v Z=W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z=z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)∧
    (Q.deficits Z).length≤(W.deficits Z).length∧
    ∀ τ,M.z20 v Z τ→ Q.z20 v Z τ)∧
   (∀ Z∈Q.z0,∀e∈W.pebbles v Z,e≠q→ ids.idxOf e<A.card→
    e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<A.card-1):=by
 classical
 let M:=W.z73 v X Y iceId q
 let ids:=z4 v W.live.toList
 have hXY:X≠Y:=by rintro rfl; omega
 have hP:=h.z1003 W v hW X Y iceId q hX hY hq hpX hpY hIce hiceY hmax
 change W.z382 M v X Y iceId q at hP
 have hM:=hP.wellFormed
 have hMX:X∈M.z0:=hP.z0 ▸ hX
 have hMY:Y∈M.z0:=hP.z0 ▸ hY
 have hids:ids=z4 v M.live.toList:=by rw [hP.live]
 have haM:a∈M.solids X:=hP.anchorSolids ▸ Finset.mem_insert_of_mem ha
 have hiceM:M.ice v X=∅:=hP.anchorIce
 have hall:=M.z317 v hP.trueWater X hiceM
 have hsolidcard:(M.solids X).card=3:=by
  have hs:M.pebbles v X=M.solids X:=Finset.filter_eq_self.mpr hall
  rw [←hs]; exact hP.anchorCount
 have harM:(z4 v M.live.toList).idxOf a=0:=by rw [hP.live]; exact har
 obtain ⟨b,c,hsolids,hbr,hbcr⟩:=M.z265 v X a haM hsolidcard harM
 have hbX:b∈M.solids X:=by simp [hsolids]
 have hcX:c∈M.solids X:=by simp [hsolids]
 have hbrIds:0< ids.idxOf b:=by rw [hids]; exact hbr
 have hbcrIds:ids.idxOf b< ids.idxOf c:=by rw [hids]; exact hbcr
 have hpa:=hall a haM
 have hpb:=hall b hbX
 have hpc:=hall c hcX
 have hvalid:M.z7 v w i U:=fun r => by rw [hP.live]; exact hv r
 have hsmall:∀e∈M.live,v e≤(1/3:ℝ):=fun e he =>
  (W.z110 v (hP.live ▸ he)).trans hmax
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have ht2:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hell0:0<ell:=by omega
 have hellt:ell<t:=by rw [ht]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r2)):=
  fun he => hfail ⟨i,by simpa using! hi,he⟩
 have hlate:z29 ids v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf ht2
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨
   ((25/27:ℝ)<M.z3 v X∧M.z20 v X (z42 γ)):=
  Or.inr (Or.inl (by rw [hP.values]; exact h.two_clean X hX hpX))
 have hτ:=(z107 γ h.gamma_ge).1
 obtain ⟨hR,he,hs,hbL,hcL,hpb',hpc',hrb',hrc',hbpos,hbcpos,hRf,hLast,hShort⟩:=
  M.z318 v X ids a b c ell t hids hM hMX hsolids hpa hpb hpc
   har hbrIds hbcrIds hell0 hellt hP.pebblesSolid hsmall hlate (z42 γ) hτ hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,hQcard,hRf',hphys⟩:=
  M.z352 v X Y ids a b c ell t step hranks i ho hn hvalid
   hids hM hMX hMY hXY hsolids hpa hpb hpc har hbrIds hbcrIds hell0 hellt
   hP.pebblesSolid hsmall hlate (z42 γ) hτ hfund
 let R:=M.z74 v X ids ell t b c
 let Q:=M.z84 v X Y ids ell t b c
 let b':=z50 ids ell b
 let c':=z50 ids t c
 have hLive:Q.live=W.live\{a,b',c'}:=by rw [hQl,hP.live]
 have hReg:Q.registry=W.registry:=hQr.trans hP.registry
 have hCont:Q.z0=W.z0.erase X:=by rw [hQc,hP.z0]
 have harIds:ids.idxOf a=0:=har
 change 0< ids.idxOf b' at hbpos
 change ids.idxOf b'< ids.idxOf c' at hbcpos
 have hbLW:b'∈W.live:=Eq.mp (congrArg (fun S:Finset Id => b'∈S) hP.live) hbL
 have hcLW:c'∈W.live:=Eq.mp (congrArg (fun S:Finset Id => c'∈S) hP.live) hcL
 have hDrop:(Q.z5 v).card+3=(W.z5 v).card:=by
  have hLocal:=M.z505 Q v a b' c' ((M.z8 X a).mp haM).1 hbL hcL hpa hpb' hpc'
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a=ids.idxOf b' at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a=ids.idxOf c' at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf b'=ids.idxOf c' at hh'; omega) hQl
  simpa only [z5,hP.live] using! hLocal
 have hSub:Q.live⊆W.live:=hLive ▸ Finset.sdiff_subset
 refine ⟨b,c,hP,hsolids,hbrIds,hbcrIds,hR,he,hs,hbLW,hcLW,hpb',hpc',hrb',hrc',hbpos,hbcpos,?_,hLast,hShort,hQ,hQv,hLive,hReg,hCont,?_,hDrop,
  W.z146 Q v v hSub (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_,?_⟩
 ·simpa only [hP.values] using! hRf
 ·change Q.z0.card=nextA.card
  have hh:Q.z0.card+1=M.z0.card:=hQcard
  rw [hP.z0,hcard] at hh
  have hd:=step.z46
  omega
 ·intro Z hZ
  have hz:=hphys Z hZ
  have hZW:Z∈W.z0:=Finset.mem_of_mem_erase (hCont ▸ hZ)
  refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,?_,?_,?_,hz.2.2.2.2.2.2.2⟩
  ·simpa only [hP.values] using! hz.2.2.2.2.1
  ·simpa only [hP.values,hP.lists Z hZW] using! hz.2.2.2.2.2.1
  ·simpa only [hP.lists Z hZW] using! hz.2.2.2.2.2.2.1
 ·intro Z hZ e hep heq her
  have heM:e∈M.pebbles v Z:=by
   have hh:=(W.z16 v Z e).mp hep
   obtain ⟨heL,heLoc⟩:=(W.z8 Z e).mp hh.1
   exact (M.z16 v Z e).mpr ⟨(M.z8 Z e).mpr ⟨hP.live ▸ heL,(hP.otherLocations e heq (by intro heEq; subst e; exact not_lt_of_ge hh.2 (Finset.mem_filter.mp hIce).2.2)).trans heLoc⟩,hh.2⟩
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  have hHer:(z4 v M.live.toList).idxOf e<A.card:=by rw [hP.live]; exact her
  have hh:=M.z692 v X Y Z a b c e ell t A.card
   haM hbX hcX heM hZX harM hHer hell hellt (by simpa only [←hids] using! hs) (by simpa only [←hids] using! he.live)
  simpa only [←hids] using! hh
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
def z292 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop:=
 ∀ Y,Y≠X→ ∀ e∈W.solids Y,∃ d∈Q.solids Y,∃ ρ:ℝ,
  0≤ρ∧v d+ρ=v e∧W.fluid Y+ρ≤ Q.fluid Y∧
   (IsPebble v e→ IsPebble v d)
omit [LinearOrder Id] in
theorem z292.refl (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  W.z292 W v X:=by
 intro Y _ e he
 exact ⟨e,he,0,le_rfl,by ring,by simp,fun h => h⟩
omit [LinearOrder Id] in
theorem z292.trans {W Q R:z1 Id C} {v:Id→ ℝ} {X:C}
  (hWQ:W.z292 Q v X) (hQR:Q.z292 R v X) :
  W.z292 R v X:=by
 intro Y hY e he
 obtain ⟨d,hd,ρ,hρ,hv,hf,hp⟩:=hWQ Y hY e he
 obtain ⟨f,hf',σ,hσ,hv',hf'',hp'⟩:=hQR Y hY d hd
 exact ⟨f,hf',ρ+σ,add_nonneg hρ hσ,by linarith,by linarith,fun h => hp' (hp h)⟩
theorem z1308 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q t:Id) (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (hpq:IsPebble v q) (hv:v q≤ v t) :
  W.z292 (W.exchange v X Y {q} {t} (v t-v q)) v X:=by
 classical
 intro Z hZX e he
 have heq:e≠q:=by
  intro hh
  subst e
  exact Finset.disjoint_left.mp (W.z35 hZX) he hq
 by_cases hZY:Z= Y
 ·subst Z
  by_cases het:e= t
  ·subst e
   refine ⟨q,?_,v t-v q,sub_nonneg.mpr hv,by ring,?_,fun _ => hpq⟩
   ·rw [z8]
    exact ⟨(W.z8 X q).mp hq |>.1,by simp [exchange,z136,z53]⟩
   ·simp only [z163]
    rw [W.z164 X Y {q} {t} _ hZX.symm]
  ·refine ⟨e,?_,0,le_rfl,by ring,?_,fun h => h⟩
   ·rw [z8] at he ⊢
    exact ⟨he.1,by simpa [exchange,z136,z53,heq,het] using! he.2⟩
   ·simp only [z163]
    rw [W.z164 X Y {q} {t} _ hZX.symm]
    linarith
 ·have het:e≠t:=by
   intro hh
   subst e
   exact Finset.disjoint_left.mp (W.z35 hZY) he ht
  refine ⟨e,?_,0,le_rfl,by ring,?_,fun h => h⟩
  ·rw [z8] at he ⊢
   exact ⟨he.1,by simpa [exchange,z136,z53,heq,het] using! he.2⟩
  ·simp only [z163]
   rw [W.z196 X Y {q} {t} _ Z hZX hZY]
   simp
theorem z989 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id)
  (hids:ids= z4 v W.live.toList) (hq:q∈W.solids X)
  (hpq:IsPebble v q) :
  W.z292 (W.z127 v X ids r q) v X:=by
 classical
 unfold z127
 split
 next hneed =>
  cases ht:ids[r]? with
  | none => exact z292.refl W v X
  | some t =>
   cases hl:W.location t with
   | none => simpa only [hl] using! z292.refl W v X
   | some Y =>
    have htL:t∈W.live:=by
     have hm:=List.mem_of_getElem? ht
     simpa only [hids,z47,Finset.mem_toList] using! hm
    have hqL:=(W.z8 X q).mp hq |>.1
    have hr:r < ids.length:=List.getElem?_eq_some_iff.mp ht |>.1
    have htr:ids.idxOf t= r:=by
     have he:=List.getElem?_eq_getElem hr
     rw [ht] at he
     rw [Option.some.inj he]
     exact (hids ▸ z38 v W.live.nodup_toList).idxOf_getElem r hr
    have hv:=W.z140 v t q htL hqL (by rw [← hids,htr]; omega)
    simpa only [hl] using! W.z1308 v X Y q t hq
     ((W.z8 Y t).mpr ⟨htL,hl⟩) hpq hv
 next => exact z292.refl W v X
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
theorem z1488 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q e:Id)
  (he:e∈W.solids X) (heq:e≠q) :
  e∈(W.z127 v X ids r q).solids X:=by
 classical
 rw [z8] at he ⊢
 refine ⟨by simpa using! he.1,?_⟩
 unfold z127
 split
 ·split
  ·exact he.2
  ·split
   ·exact he.2
   ·simp [exchange,z136,z53,heq,he.2]
 ·exact he.2
theorem z1431 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (ell t:ℕ) (b c:Id)
  (hids:ids= z4 v W.live.toList)
  (hb:b∈W.solids X) (hc:c∈W.solids X) (hbc:b≠c)
  (hpb:IsPebble v b) (hpc:IsPebble v c) :
  W.z292 (W.z74 v X ids ell t b c) v X:=by
 apply (W.z989 v X ids ell b hids hb hpb).trans
 apply z989
 ·simpa only [z774] using! hids
 ·exact W.z1488 v X ids ell b c hc hbc.symm
 ·exact hpc
theorem z1101 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (ids:List Id) (ell t:ℕ) (b c e:Id)
  (hids:ids= z4 v W.live.toList)
  (hb:b∈W.solids X) (hc:c∈W.solids X) (hbc:b≠c)
  (hpb:IsPebble v b) (hpc:IsPebble v c) (he:e∈W.solids Y)
  (hXY:X≠Y)
  (hR:(W.z74 v X ids ell t b c).z6 v)
  (hX:X∈(W.z74 v X ids ell t b c).z0)
  (hY:Y∈(W.z74 v X ids ell t b c).z0) :
  let R:=W.z74 v X ids ell t b c
  let Q:=R.z51 v X Y
  ∃ d∈Q.solids Y,∃ ρ:ℝ,0≤ρ∧v d+ρ= v e∧
   W.fluid Y+ρ+R.fluid X≤ Q.fluid Y∧(IsPebble v e→ IsPebble v d):=by
 obtain ⟨d,hd,ρ,hρ,hv,hf,hp⟩:=
  W.z1431 v X ids ell t b c hids hb hc hbc hpb hpc Y hXY.symm e he
 let R:=W.z74 v X ids ell t b c
 have hs:=(R.z263 v X Y hR hX hY hXY).2.2.2.2.2 Y
  (show Y∈R.z0.erase X from Finset.mem_erase.mpr ⟨hXY.symm,hY⟩)
 refine ⟨d,hs.1 ▸ hd,ρ,hρ,hv,?_,hp⟩
 rw [hs.2.1]
 simp only [z21,if_true]
 linarith
theorem z1102 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (largest d original:Id) (ρ:ℝ)
  (hl:z44 (W.solids Y) v largest) (hd:d∈W.solids Y)
  (hpd:IsPebble v d) (heq:v d+ρ= v original):v original≤ v largest+ρ:=by
 have hh:=hl.value_le hd hpd
 linarith
omit [LinearOrder Id] [DecidableEq C] in
theorem z688 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (xi largest:Id) (F q iceValue remainder ρ original first second:ℝ)
  (hxi:v xi≤(1/3:ℝ)) (hb:IsPebble v largest) (hice:iceValue < (2/9:ℝ))
  (hledger:F+q-iceValue+remainder+ρ≤ W.fluid Y)
  (hcase:(ρ=0∧0≤ F∧1-first-second-q≤ remainder∧first≤(1/3:ℝ)∧second≤(1/3:ℝ))∨
   ((13/27:ℝ)≤ F+q+original∧original≤ v largest+ρ∧(2/27:ℝ) < remainder)) :
  v xi-v largest < W.fluid Y:=by
 change (2/9:ℝ)≤ v largest at hb
 rcases hcase with ⟨rfl,hF,hA,hfirst,hsecond⟩ | ⟨hF,hbρ,hA⟩ <;> linarith
noncomputable def z423 (W:z1 Id C) (v:Id→ ℝ)
  (Y B:C) (xi largest:Id):z1 Id C:=
 W.exchange v Y B {largest} {xi} (v xi-v largest)
theorem StageTwoCriticalCore.z941 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hk:0<k) :
  ∃xi,xi∈W.live∧IsPebble v xi∧(z4 v W.live.toList).idxOf xi=k:=by
 let ids:=z4 v W.live.toList
 have hc:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
 have hp:=h.pebbles_ge
 have hlen:k< ids.length:=by simp only [ids,z85,Finset.length_toList]; change (W.z5 v).card≤W.live.card at hc; omega
 let xi:=ids[k]
 have hxiL:xi∈W.live:=Finset.mem_toList.mp ((z47 v W.live.toList xi).mp (List.getElem_mem hlen))
 have hr:ids.idxOf xi=k:=(z38 v W.live.nodup_toList).idxOf_getElem k hlen
 exact ⟨xi,hxiL,(W.z64 v xi hxiL).mpr (by change ids.idxOf xi<_; rw [hr]; omega),hr⟩
theorem z1243 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hk:1<k)
  (X Y:C) (a z q xi:Id) (ell t:ℕ)
  (hX:X∈W.z0) (hXY:X≠Y) (hpX:W.z2 v X=2)
  (hsolX:W.solids X={a,z}) (haz:a≠z) (_hpa:IsPebble v a) (hpz:IsPebble v z)
  (hq:q∈W.pebbles v Y) (har:(z4 v W.live.toList).idxOf a=0)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (hxiL:xi∈W.live) (hxip:IsPebble v xi)
  (hxir:(z4 v W.live.toList).idxOf xi=k)
  (hell:k≤ell) (ht:k<t)
  (hs:((W.z120 v X q).z74 v X (z4 v W.live.toList) ell t z q).solids X=
   {a,z,z50 (z4 v W.live.toList) t q}) :
  let M:=W.z120 v X q
  let R:=M.z74 v X (z4 v W.live.toList) ell t z q
  let Q:=R.z51 v X Y
  M.z127 v X (z4 v W.live.toList) ell z=M∧
   xi∈Q.live∧Q.location xi=W.location xi∧
   (z4 v Q.live.toList).idxOf xi<k-1∧
   a∉Q.live∧z∉Q.live∧
   (∀B,B≠X→ ∀e∈W.pebbles v B,(z4 v W.live.toList).idxOf e<k→
    e∈Q.pebbles v B∧(z4 v Q.live.toList).idxOf e<k-1):=by
 classical
 let ids:=z4 v W.live.toList
 let M:=W.z120 v X q
 let R:=M.z74 v X ids ell t z q
 let Q:=R.z51 v X Y
 have hxii:ids.idxOf xi=k:=hxir
 have haI:ids.idxOf a=0:=har
 have hqI:k< ids.idxOf q:=hqr
 have haS:a∈W.solids X:=by simp [hsolX]
 have hzS:z∈W.solids X:=by simp [hsolX]
 have haL:=((W.z8 X a).mp haS).1
 have hzL:=((W.z8 X z).mp hzS).1
 have hzP:z∈W.pebbles v X:=(W.z16 v X z).mpr ⟨hzS,hpz⟩
 have hzr:ids.idxOf z<k:=h.two_early X hX hpX z hzP
 have hzOld:(z4 v W.live.toList).idxOf z<k:=hzr
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqNX:q∉W.solids X:=fun hh => Finset.disjoint_left.mp (W.z35 hXY) hh hqS
 have hqLoc:=((W.z8 Y q).mp hqS).2
 have hM:M=W.exchange v X Y ∅ {q} (v q):=by simp only [M,z120,if_neg hqNX,hqLoc,Option.getD_some]
 have hMl:M.live=W.live:=by rw [hM]; rfl
 have hMloc:∀e,e≠q→ M.location e=W.location e:=by
  intro e he
  rw [hM]
  exact W.z235 X Y ∅ {q} (v q) (by simp) (by simpa using! he)
 have hmid:M.z127 v X ids ell z=M:=by
  simp only [z127,if_neg (show ¬ell< ids.idxOf z by omega)]
 have hR:R=M.z127 v X ids t q:=by simp only [R,z74,hmid]
 have hRl:R.live=W.live:=by rw [hR,z774,hMl]
 have hloc:∀e,e≠q→ ids.idxOf e<t→ R.location e=W.location e:=by
  intro e he hr
  rw [hR]
  exact (M.z691 v X ids t q e
   (z38 v W.live.nodup_toList) he hr).trans (hMloc e he)
 have hxiq:xi≠q:=by intro he; subst xi; omega
 have hxiNX:xi∉W.solids X:=by
  intro he
  have hh:=h.two_early X hX hpX xi ((W.z16 v X xi).mpr ⟨he,hxip⟩)
  omega
 have hxiRNX:xi∉R.solids X:=by
  intro he
  have hh:=((R.z8 X xi).mp he).2
  rw [hloc xi hxiq (by omega)] at hh
  exact hxiNX ((W.z8 X xi).mpr ⟨hxiL,hh⟩)
 have hxiQ:xi∈Q.live:=Finset.mem_sdiff.mpr ⟨hRl ▸ hxiL,hxiRNX⟩
 have hQa:a∉Q.live:=by intro he; exact (Finset.mem_sdiff.mp he).2 (by rw [hs]; simp)
 have hQz:z∉Q.live:=by intro he; exact (Finset.mem_sdiff.mp he).2 (by rw [hs]; simp)
 have hQL:Q.live⊆W.live:=fun e he => hRl ▸ (Finset.mem_sdiff.mp he).1
 have hRank:=z761 W.live Q.live v v hQL (fun _ _ => le_rfl)
  xi a z hxiQ rfl haL hQa hzL hQz haz (by omega) (by omega)
 refine ⟨hmid,hxiQ,(R.z340 v X Y xi hxiQ).trans (hloc xi hxiq (by omega)),
  by change (z4 v Q.live.toList).idxOf xi<k-1; omega,hQa,hQz,?_⟩
 intro B hBX e he hr
 have heS:=(Finset.mem_filter.mp he).1
 have heP:=(Finset.mem_filter.mp he).2
 have heL:=((W.z8 B e).mp heS).1
 have heq:e≠q:=by intro hh; subst e; omega
 have herIds:ids.idxOf e<k:=hr
 have heR:=(hloc e heq (by omega)).trans ((W.z8 B e).mp heS).2
 have heRX:e∉R.solids X:=by
  intro heX
  have hh:=((R.z8 X e).mp heX).2
  rw [heR] at hh
  exact hBX (Option.some.inj hh)
 have heQ:e∈Q.live:=Finset.mem_sdiff.mpr ⟨hRl ▸ heL,heRX⟩
 have hrank:=z336 W.live Q.live v v hQL (fun _ _ => le_rfl)
  e a heQ rfl haL hQa hr (by omega)
 exact ⟨(Q.z16 v B e).mpr ⟨(Q.z8 B e).mpr
  ⟨heQ,(R.z340 v X Y e heQ).trans heR⟩,heP⟩,hrank⟩
theorem z907 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (X Y:C) (a b c q iceId:Id) (hX:X∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y) (hice:iceId∈W.ice v X) (hpX:W.z2 v X=2)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (hs:(W.z73 v X Y iceId q).solids X={a,b,c})
  (hbr:0<(z4 v W.live.toList).idxOf b)
  (hbcr:(z4 v W.live.toList).idxOf b<(z4 v W.live.toList).idxOf c)
  (har:(z4 v W.live.toList).idxOf a=0) :
  c=q∧W.pebbles v X={a,b}∧a≠b∧IsPebble v b∧
   (z4 v W.live.toList).idxOf b<k:=by
 classical
 let M:=W.z73 v X Y iceId q
 change M.solids X={a,b,c} at hs
 obtain ⟨hPX,_,_⟩:=W.z560 v X Y iceId q hXY hice hq
 change M.pebbles v X=insert q (W.pebbles v X) at hPX
 have hqNX:q∉W.pebbles v X:=by
  intro he
  exact Finset.disjoint_left.mp (W.z35 hXY) (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hq).1
 have hPM:M.z2 v X=3:=by
  unfold z2
  rw [hPX,Finset.card_insert_of_notMem hqNX]
  change W.z2 v X+1=3
  omega
 have haS:=ha
 have hqa:q≠a:=fun he => hqNX (he ▸ haS)
 have hbc:b≠c:=by intro he; subst b; omega
 have hab:a≠b:=by intro he; subst a; omega
 have hMP:M.pebbles v X=M.solids X:=by
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
  have hh:(M.solids X).card≤3:=by
   rw [hs]
   have hx:=Finset.card_insert_le a ({b,c}:Finset Id)
   rw [Finset.card_pair hbc] at hx
   exact hx
  change (M.solids X).card≤M.z2 v X
  omega
 have hcp:IsPebble v c:=(Finset.mem_filter.mp
  (show c∈M.pebbles v X by rw [hMP,hs]; simp)).2
 have hqbqc:q=b∨q=c:=by
  have hqM:q∈M.solids X:=hMP ▸ hPX ▸ Finset.mem_insert_self _ _
  simpa only [hs,Finset.mem_insert,Finset.mem_singleton,hqa,false_or] using! hqM
 have hcq:c=q:=by
  rcases hqbqc with hqb | hqc
  ·have hcOld:c∈W.pebbles v X:=by
    have hcM:c∈M.solids X:=by rw [hs]; simp
    rw [←hMP,hPX] at hcM
    exact (Finset.mem_insert.mp hcM).resolve_left (by intro he; exact hbc (hqb ▸ he.symm))
   have hce:=h.two_early X hX hpX c hcOld
   rw [←hqb] at hbcr
   omega
  ·exact hqc.symm
 subst c
 have hsol:W.pebbles v X={a,b}:=by
  have he:=hPX.symm.trans (hMP.trans hs)
  ext e
  have hh:=Finset.ext_iff.mp he e
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
  constructor
  ·intro heOld
   rcases hh.mp (Or.inr heOld) with he|he|he
   ·exact Or.inl he
   ·exact Or.inr he
   ·exact (hqNX (he ▸ heOld)).elim
  ·intro he
   have hh':=hh.mpr (by rcases he with he|he; exact Or.inl he; exact Or.inr (Or.inl he))
   exact hh'.resolve_left (fun heq => by subst e; rcases he with ha|hb; exact hqa ha; exact hbc hb.symm)
 have hbS:b∈W.pebbles v X:=by rw [hsol]; simp
 have hbM:b∈M.pebbles v X:=by rw [hMP,hs]; simp
 have hbp:=(Finset.mem_filter.mp hbM).2
 exact ⟨rfl,hsol,hab,hbp,h.two_early X hX hpX b hbS⟩
theorem z1252 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hk:1<k)
  (X Y:C) (a z q xi iceId:Id) (ell t:ℕ)
  (hX:X∈W.z0) (_hXY:X≠Y) (hpX:W.z2 v X=2)
  (hsolX:W.pebbles v X={a,z}) (haz:a≠z) (_hpa:IsPebble v a) (hpz:IsPebble v z)
  (_hq:q∈W.pebbles v Y) (hice:iceId∈W.ice v X) (har:(z4 v W.live.toList).idxOf a=0)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (hxiL:xi∈W.live) (hxip:IsPebble v xi)
  (hxir:(z4 v W.live.toList).idxOf xi=k)
  (hell:k≤ell) (ht:k<t)
  (hs:((W.z73 v X Y iceId q).z74 v X (z4 v W.live.toList) ell t z q).solids X=
   {a,z,z50 (z4 v W.live.toList) t q}) :
  let M:=W.z73 v X Y iceId q
  let R:=M.z74 v X (z4 v W.live.toList) ell t z q
  let Q:=R.z51 v X Y
  M.z127 v X (z4 v W.live.toList) ell z=M∧
   xi∈Q.live∧Q.location xi=W.location xi∧
   (z4 v Q.live.toList).idxOf xi<k-1∧
   a∉Q.live∧z∉Q.live∧
   (∀B,B≠X→ ∀e∈W.pebbles v B,(z4 v W.live.toList).idxOf e<k→
    e∈Q.pebbles v B∧(z4 v Q.live.toList).idxOf e<k-1):=by
 classical
 let ids:=z4 v W.live.toList
 let M:=W.z73 v X Y iceId q
 let R:=M.z74 v X ids ell t z q
 let Q:=R.z51 v X Y
 have hxii:ids.idxOf xi=k:=hxir
 have haI:ids.idxOf a=0:=har
 have hqI:k< ids.idxOf q:=hqr
 have haS:a∈W.solids X:=(Finset.mem_filter.mp (show a∈W.pebbles v X by rw [hsolX]; simp)).1
 have hzS:z∈W.solids X:=(Finset.mem_filter.mp (show z∈W.pebbles v X by rw [hsolX]; simp)).1
 have haL:=((W.z8 X a).mp haS).1
 have hzL:=((W.z8 X z).mp hzS).1
 have hzP:z∈W.pebbles v X:=(W.z16 v X z).mpr ⟨hzS,hpz⟩
 have hzr:ids.idxOf z<k:=h.two_early X hX hpX z hzP
 have hzOld:(z4 v W.live.toList).idxOf z<k:=hzr
 have hMl:M.live=W.live:=rfl
 have hMloc:∀e,IsPebble v e→ e≠q→ M.location e=W.location e:=by
  intro e hep heq
  have hei:e≠iceId:=by intro hh; subst e; exact not_lt_of_ge hep (Finset.mem_filter.mp hice).2.2
  exact W.z235 X Y {iceId} {q} (v q-v iceId)
   (by simpa using! hei) (by simpa using! heq)
 have hmid:M.z127 v X ids ell z=M:=by
  simp only [z127,if_neg (show ¬ell< ids.idxOf z by omega)]
 have hR:R=M.z127 v X ids t q:=by simp only [R,z74,hmid]
 have hRl:R.live=W.live:=by rw [hR,z774,hMl]
 have hloc:∀e,IsPebble v e→ e≠q→ ids.idxOf e<t→ R.location e=W.location e:=by
  intro e hep he hr
  rw [hR]
  exact (M.z691 v X ids t q e
   (z38 v W.live.nodup_toList) he hr).trans (hMloc e hep he)
 have hxiq:xi≠q:=by intro he; subst xi; omega
 have hxiNX:xi∉W.solids X:=by
  intro he
  have hh:=h.two_early X hX hpX xi ((W.z16 v X xi).mpr ⟨he,hxip⟩)
  omega
 have hxiRNX:xi∉R.solids X:=by
  intro he
  have hh:=((R.z8 X xi).mp he).2
  rw [hloc xi hxip hxiq (by omega)] at hh
  exact hxiNX ((W.z8 X xi).mpr ⟨hxiL,hh⟩)
 have hxiQ:xi∈Q.live:=Finset.mem_sdiff.mpr ⟨hRl ▸ hxiL,hxiRNX⟩
 have hQa:a∉Q.live:=by intro he; exact (Finset.mem_sdiff.mp he).2 (by rw [hs]; simp)
 have hQz:z∉Q.live:=by intro he; exact (Finset.mem_sdiff.mp he).2 (by rw [hs]; simp)
 have hQL:Q.live⊆W.live:=fun e he => hRl ▸ (Finset.mem_sdiff.mp he).1
 have hRank:=z761 W.live Q.live v v hQL (fun _ _ => le_rfl)
  xi a z hxiQ rfl haL hQa hzL hQz haz (by omega) (by omega)
 refine ⟨hmid,hxiQ,(R.z340 v X Y xi hxiQ).trans (hloc xi hxip hxiq (by omega)),
  by change (z4 v Q.live.toList).idxOf xi<k-1; omega,hQa,hQz,?_⟩
 intro B hBX e he hr
 have heS:=(Finset.mem_filter.mp he).1
 have heP:=(Finset.mem_filter.mp he).2
 have heL:=((W.z8 B e).mp heS).1
 have heq:e≠q:=by intro hh; subst e; omega
 have herIds:ids.idxOf e<k:=hr
 have heR:=(hloc e heP heq (by omega)).trans ((W.z8 B e).mp heS).2
 have heRX:e∉R.solids X:=by
  intro heX
  have hh:=((R.z8 X e).mp heX).2
  rw [heR] at hh
  exact hBX (Option.some.inj hh)
 have heQ:e∈Q.live:=Finset.mem_sdiff.mpr ⟨hRl ▸ heL,heRX⟩
 have hrank:=z336 W.live Q.live v v hQL (fun _ _ => le_rfl)
  e a heQ rfl haL hQa hr (by omega)
 exact ⟨(Q.z16 v B e).mpr ⟨(Q.z8 B e).mpr
  ⟨heQ,(R.z340 v X Y e heQ).trans heR⟩,heP⟩,hrank⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
structure z381 (W M:z1 Id C)
  (v:Id→ ℝ) (X Y:C) (q:Id):Prop where
 wellFormed:M.z6 v
 live:M.live= W.live
 z0:M.z0= W.z0
 registry:M.registry= W.registry
 values:∀ Z,M.z3 v Z= W.z3 v Z
 lists:∀ Z∈W.z0,M.deficits Z= W.deficits Z
 anchorSolids:M.solids X= insert q (W.solids X)
 sourceSolids:M.solids Y=(W.solids Y).erase q
 outsideSolids:∀ Z,Z≠X→ Z≠Y→ M.solids Z= W.solids Z
 otherLocations:∀ e,e≠q→ M.location e= W.location e
 anchorPebbles:M.pebbles v X= insert q (W.pebbles v X)
 sourcePebbles:M.pebbles v Y=(W.pebbles v Y).erase q
 anchorCount:M.z2 v X=3
 sourceCount:M.z2 v Y+1= W.z2 v Y
 outsideCounts:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z= W.z2 v Z
 ice:∀ Z,M.ice v Z= W.ice v Z
 anchorFluid:M.fluid X= W.fluid X-v q
 sourceFluid:M.fluid Y= W.fluid Y+v q
 pebblesSolid:M.z56 v
 iceSolid:M.IceSolid v
 trueWater:M.z48 v
theorem StageTwoCriticalCore.z1457
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (q:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hq:q∈W.pebbles v Y) (hpX:W.z2 v X=2)
  (hpY:4≤W.z2 v Y) (hiceX:W.ice v X=∅)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  W.z381 (W.z120 v X q) v X Y q:=by
 classical
 let M:=W.z120 v X q
 have hXY:X≠Y:=by rintro rfl; omega
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqL:=((W.z8 Y q).mp hqS).1
 have hqLoc:=((W.z8 Y q).mp hqS).2
 have hqNX:q∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hqS
 have hsolX:W.solids X= W.pebbles v X:=by
  rw [W.z269 v h.true_water X,hiceX,Finset.union_empty]
 have hcX:(W.solids X).card=2:=hsolX ▸ hpX
 have hsumX:(∑ e∈W.solids X,v e)≤(2/3:ℝ):=by
  have hh:=Finset.sum_le_sum (s:=W.solids X) (fun e he =>
   (W.z110 v ((W.z8 X e).mp he).1).trans hmax)
  simpa [hcX] using! hh
 have hvq:=(W.z110 v hqL).trans hmax
 have hcleanX:=h.two_clean X hX hpX
 have hpay:v q≤W.fluid X:=by unfold z3 at hcleanX; linarith
 obtain ⟨hM,hMl,hMc,hMr,hMv,hMd,hMX,hFX,hOtherLoc⟩:=W.z687 v X q hW hX hqL
  ⟨Y,hqLoc⟩ (by simp [z156,hqNX,hpay])
 change M.z6 v at hM
 change M.live= W.live at hMl
 change M.z0= W.z0 at hMc
 change M.registry= W.registry at hMr
 change (∀ Z,M.z3 v Z= W.z3 v Z) at hMv
 change (∀ Z∈W.z0,M.deficits Z= W.deficits Z) at hMd
 change M.solids X= insert q (W.solids X) at hMX
 change M.fluid X= W.fluid X-W.z156 v X q at hFX
 change (∀ f,f≠q→ M.location f= W.location f) at hOtherLoc
 have hm:M= W.exchange v X Y ∅ {q} (v q):=by
  simp only [M,z120,if_neg hqNX,hqLoc,Option.getD_some]
 have hsa:(∅:Finset Id)⊆W.solids X:=Finset.empty_subset _
 have hsq:({q}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr hqS
 have hMY:M.solids Y=(W.solids Y).erase q:=by
  rw [hm,z111,W.z204 X Y ∅ {q} (v q) hXY hsa hsq]
  simp [Finset.sdiff_singleton_eq_erase]
 have hMO:∀ Z,Z≠X→ Z≠Y→ M.solids Z= W.solids Z:=by
  intro Z hZX hZY
  rw [hm,z111,W.z153 X Y ∅ {q} (v q) Z hZX hZY hsa hsq]
 have hPX:M.pebbles v X= insert q (W.pebbles v X):=by
  ext e
  simp only [pebbles,hMX,Finset.mem_filter,Finset.mem_insert]
  have hqp:=(Finset.mem_filter.mp hq).2
  by_cases he:e=q <;> simp [he,hqp]
 have hPY:M.pebbles v Y=(W.pebbles v Y).erase q:=by
  ext e; simp only [pebbles,hMY,Finset.mem_filter,Finset.mem_erase]; tauto
 have hpMX:M.z2 v X=3:=by
  unfold z2
  rw [hPX,Finset.card_insert_of_notMem (show q∉W.pebbles v X from fun he => hqNX (Finset.mem_filter.mp he).1)]
  change W.z2 v X+1=3
  omega
 have hpMYeq:M.z2 v Y+1=W.z2 v Y:=by
  unfold z2
  rw [hPY,Finset.card_erase_of_mem hq]
  change W.z2 v Y-1+1=W.z2 v Y
  omega
 have hPCO:∀ Z,Z≠X→ Z≠Y→ M.z2 v Z= W.z2 v Z:=by
  intro Z hZX hZY; unfold z2 pebbles; rw [hMO Z hZX hZY]
 have hIce:∀ Z,M.ice v Z= W.ice v Z:=by
  intro Z; ext e
  have hqn:¬IsIce v q:=fun he => not_lt_of_ge (Finset.mem_filter.mp hq).2 he.2
  by_cases heq:e=q
  ·subst e; simp [ice,hqn]
  ·simp only [ice,solids,Finset.mem_filter,hMl,hOtherLoc e heq]
 obtain ⟨hps,his,htw⟩:=W.z592 M v hMl hMr h.z33 h.ice_solid h.true_water
 refine ⟨hM,hMl,hMc,hMr,hMv,hMd,hMX,hMY,hMO,hOtherLoc,hPX,hPY,hpMX,hpMYeq,hPCO,hIce,?_,?_,hps,his,htw⟩
 ·simpa [z156,hqNX] using! hFX
 ·change M.fluid Y=W.fluid Y+v q
  rw [hm,z163,W.z164 X Y ∅ {q} (v q) hXY]
theorem StageTwoCriticalCore.z1458 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a q:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:4≤W.z2 v Y)
  (hiceX:W.ice v X=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃ b c,
   let M:=W.z120 v X q
   let ids:=z4 v W.live.toList
   let R:=M.z74 v X ids ell t b c
   let Q:=M.z84 v X Y ids ell t b c
   let b':=z50 ids ell b
   let c':=z50 ids t c
   W.z381 M v X Y q∧
   M.solids X={a,b,c}∧0< ids.idxOf b∧ids.idxOf b< ids.idxOf c∧
   R.z6 v∧M.z55 R v X∧R.solids X={a,b',c'}∧
   b'∈W.live∧c'∈W.live∧IsPebble v b'∧IsPebble v c'∧
   ids.idxOf b'=min ell (ids.idxOf b)∧ids.idxOf c'=min t (ids.idxOf c)∧
   0< ids.idxOf b'∧ids.idxOf b'< ids.idxOf c'∧
   R.fluid X=W.z3 v X-(v a+v b'+v c')∧
   (t< ids.idxOf c→ v a+v b'+v c'<(25/27:ℝ))∧
   (v c<(7/27:ℝ)→ v a+v b'+v c'<(25/27:ℝ))∧
   Q.z6 v∧Q.z7 v w i nextU∧
   Q.live=W.live\{a,b',c'}∧Q.registry=W.registry∧
   Q.z0=W.z0.erase X∧Q.z0.card=nextA.card∧
   (Q.z5 v).card+3=(W.z5 v).card∧
   Q.z18 v≤W.z18 v∧
   (∀ Z∈Q.z0,
    Q.solids Z=R.solids Z∧Q.z2 v Z=M.z2 v Z∧
    Q.fluid Z=R.fluid Z+z21 (R.fluid X) Y Z∧
    M.fluid Z≤R.fluid Z∧
    Q.z3 v Z=W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z=z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)∧
    (Q.deficits Z).length≤(W.deficits Z).length∧
    ∀ τ,M.z20 v Z τ→ Q.z20 v Z τ)∧
   (∀ Z∈Q.z0,∀e∈W.pebbles v Z,e≠q→ ids.idxOf e<A.card→
    e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<A.card-1):=by
 classical
 let M:=W.z120 v X q
 let ids:=z4 v W.live.toList
 have hXY:X≠Y:=by rintro rfl; omega
 have hP:=h.z1457 W v hW X Y q hX hY hq hpX hpY hiceX hmax
 change W.z381 M v X Y q at hP
 have hM:=hP.wellFormed
 have hMX:X∈M.z0:=hP.z0 ▸ hX
 have hMY:Y∈M.z0:=hP.z0 ▸ hY
 have hids:ids=z4 v M.live.toList:=by rw [hP.live]
 have haM:a∈M.solids X:=hP.anchorSolids ▸ Finset.mem_insert_of_mem (Finset.mem_filter.mp ha).1
 have hiceM:M.ice v X=∅:=(hP.ice X).trans hiceX
 have hall:=M.z317 v hP.trueWater X hiceM
 have hsolidcard:(M.solids X).card=3:=by
  have hs:M.pebbles v X=M.solids X:=Finset.filter_eq_self.mpr hall
  rw [←hs]; exact hP.anchorCount
 have harM:(z4 v M.live.toList).idxOf a=0:=by rw [hP.live]; exact har
 obtain ⟨b,c,hsolids,hbr,hbcr⟩:=M.z265 v X a haM hsolidcard harM
 have hbX:b∈M.solids X:=by simp [hsolids]
 have hcX:c∈M.solids X:=by simp [hsolids]
 have hbrIds:0< ids.idxOf b:=by rw [hids]; exact hbr
 have hbcrIds:ids.idxOf b< ids.idxOf c:=by rw [hids]; exact hbcr
 have hpa:=hall a haM
 have hpb:=hall b hbX
 have hpc:=hall c hcX
 have hvalid:M.z7 v w i U:=fun r => by rw [hP.live]; exact hv r
 have hsmall:∀e∈M.live,v e≤(1/3:ℝ):=fun e he =>
  (W.z110 v (hP.live ▸ he)).trans hmax
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
 have ht2:2*A.card≤t:=by rw [ht]; exact le_max_right _ _
 have hell0:0<ell:=by omega
 have hellt:ell<t:=by rw [ht]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hf:¬ z36 w α i (z22 (z17 U) (z12 A.card .r2)):=
  fun he => hfail ⟨i,by simpa using! hi,he⟩
 have hlate:z29 ids v t<(7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hv hf ht2
 have hfund:((25/27:ℝ)<M.z3 v X∧v c<(7/27:ℝ))∨
   1≤M.z3 v X∨
   ((25/27:ℝ)<M.z3 v X∧M.z20 v X (z42 γ)):=
  Or.inr (Or.inl (by rw [hP.values]; exact h.two_clean X hX hpX))
 have hτ:=(z107 γ h.gamma_ge).1
 obtain ⟨hR,he,hs,hbL,hcL,hpb',hpc',hrb',hrc',hbpos,hbcpos,hRf,hLast,hShort⟩:=
  M.z318 v X ids a b c ell t hids hM hMX hsolids hpa hpb hpc
   har hbrIds hbcrIds hell0 hellt hP.pebblesSolid hsmall hlate (z42 γ) hτ hfund
 obtain ⟨hQ,hQv,hQc,hQl,hQr,hQcard,hRf',hphys⟩:=
  M.z352 v X Y ids a b c ell t step hranks i ho hn hvalid
   hids hM hMX hMY hXY hsolids hpa hpb hpc har hbrIds hbcrIds hell0 hellt
   hP.pebblesSolid hsmall hlate (z42 γ) hτ hfund
 let R:=M.z74 v X ids ell t b c
 let Q:=M.z84 v X Y ids ell t b c
 let b':=z50 ids ell b
 let c':=z50 ids t c
 have hLive:Q.live=W.live\{a,b',c'}:=by rw [hQl,hP.live]
 have hReg:Q.registry=W.registry:=hQr.trans hP.registry
 have hCont:Q.z0=W.z0.erase X:=by rw [hQc,hP.z0]
 have harIds:ids.idxOf a=0:=har
 change 0< ids.idxOf b' at hbpos
 change ids.idxOf b'< ids.idxOf c' at hbcpos
 have hbLW:b'∈W.live:=Eq.mp (congrArg (fun S:Finset Id => b'∈S) hP.live) hbL
 have hcLW:c'∈W.live:=Eq.mp (congrArg (fun S:Finset Id => c'∈S) hP.live) hcL
 have hDrop:(Q.z5 v).card+3=(W.z5 v).card:=by
  have hLocal:=M.z505 Q v a b' c' ((M.z8 X a).mp haM).1 hbL hcL hpa hpb' hpc'
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a=ids.idxOf b' at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf a=ids.idxOf c' at hh'; rw [harIds] at hh'; omega)
   (by intro hh; have hh':=congrArg ids.idxOf hh; change ids.idxOf b'=ids.idxOf c' at hh'; omega) hQl
  simpa only [z5,hP.live] using! hLocal
 have hSub:Q.live⊆W.live:=hLive ▸ Finset.sdiff_subset
 refine ⟨b,c,hP,hsolids,hbrIds,hbcrIds,hR,he,hs,hbLW,hcLW,hpb',hpc',hrb',hrc',hbpos,hbcpos,?_,hLast,hShort,hQ,hQv,hLive,hReg,hCont,?_,hDrop,
  W.z146 Q v v hSub (fun _ _ => le_rfl) (fun _ _ _ => rfl),?_,?_⟩
 ·simpa only [hP.values] using! hRf
 ·change Q.z0.card=nextA.card
  have hh:Q.z0.card+1=M.z0.card:=hQcard
  rw [hP.z0,hcard] at hh
  have hd:=step.z46
  omega
 ·intro Z hZ
  have hz:=hphys Z hZ
  have hZW:Z∈W.z0:=Finset.mem_of_mem_erase (hCont ▸ hZ)
  refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,?_,?_,?_,hz.2.2.2.2.2.2.2⟩
  ·simpa only [hP.values] using! hz.2.2.2.2.1
  ·simpa only [hP.values,hP.lists Z hZW] using! hz.2.2.2.2.2.1
  ·simpa only [hP.lists Z hZW] using! hz.2.2.2.2.2.2.1
 ·intro Z hZ e hep heq her
  have heM:e∈M.pebbles v Z:=by
   have hh:=(W.z16 v Z e).mp hep
   obtain ⟨heL,heLoc⟩:=(W.z8 Z e).mp hh.1
   exact (M.z16 v Z e).mpr ⟨(M.z8 Z e).mpr ⟨hP.live ▸ heL,(hP.otherLocations e heq).trans heLoc⟩,hh.2⟩
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  have hHer:(z4 v M.live.toList).idxOf e<A.card:=by rw [hP.live]; exact her
  have hh:=M.z692 v X Y Z a b c e ell t A.card
   haM hbX hcX heM hZX harM hHer hell hellt (by simpa only [←hids] using! hs) (by simpa only [←hids] using! he.live)
  simpa only [←hids] using! hh
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1241 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (X Y:C) (a b c q:Id) (hX:X∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y) (hpX:W.z2 v X=2)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (hP:W.z381 (W.z120 v X q) v X Y q)
  (hs:(W.z120 v X q).solids X={a,b,c})
  (hbr:0<(z4 v W.live.toList).idxOf b)
  (hbcr:(z4 v W.live.toList).idxOf b<(z4 v W.live.toList).idxOf c)
  (har:(z4 v W.live.toList).idxOf a=0) :
  c=q∧W.solids X={a,b}∧a≠b∧IsPebble v b∧
   (z4 v W.live.toList).idxOf b<k:=by
 classical
 let M:=W.z120 v X q
 change M.solids X={a,b,c} at hs
 have hPM:M.z2 v X=3:=hP.anchorCount
 have haS:=(Finset.mem_filter.mp ha).1
 have hqS:=(Finset.mem_filter.mp hq).1
 have hqNX:q∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hqS
 have hqa:q≠a:=fun he => hqNX (he ▸ haS)
 have hbc:b≠c:=by intro he; subst b; omega
 have hab:a≠b:=by intro he; subst a; omega
 have hMP:M.pebbles v X=M.solids X:=by
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
  have hh:(M.solids X).card≤3:=by
   rw [hs]
   have hx:=Finset.card_insert_le a ({b,c}:Finset Id)
   rw [Finset.card_pair hbc] at hx
   exact hx
  change (M.solids X).card≤M.z2 v X
  omega
 have hcp:IsPebble v c:=(Finset.mem_filter.mp
  (show c∈M.pebbles v X by rw [hMP,hs]; simp)).2
 have hqbqc:q=b∨q=c:=by
  have hqM:q∈M.solids X:=hP.anchorSolids ▸ Finset.mem_insert_self _ _
  simpa only [hs,Finset.mem_insert,Finset.mem_singleton,hqa,false_or] using! hqM
 have hcq:c=q:=by
  rcases hqbqc with hqb | hqc
  ·have hcOld:c∈W.solids X:=by
    have hcM:c∈M.solids X:=by rw [hs]; simp
    rw [hP.anchorSolids] at hcM
    exact (Finset.mem_insert.mp hcM).resolve_left (by intro he; exact hbc (hqb ▸ he.symm))
   have hce:=h.two_early X hX hpX c ((W.z16 v X c).mpr ⟨hcOld,hcp⟩)
   rw [←hqb] at hbcr
   omega
  ·exact hqc.symm
 subst c
 have hsol:W.solids X={a,b}:=by
  have he:=hP.anchorSolids.symm.trans hs
  ext e
  have hh:=Finset.ext_iff.mp he e
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
  constructor
  ·intro heOld
   rcases hh.mp (Or.inr heOld) with he|he|he
   ·exact Or.inl he
   ·exact Or.inr he
   ·exact (hqNX (he ▸ heOld)).elim
  ·intro he
   have hh':=hh.mpr (by rcases he with he|he; exact Or.inl he; exact Or.inr (Or.inl he))
   exact hh'.resolve_left (fun heq => by subst e; rcases he with ha|hb; exact hqa ha; exact hbc hb.symm)
 have hbS:b∈W.solids X:=by rw [hsol]; simp
 have hbM:b∈M.pebbles v X:=by rw [hMP,hs]; simp
 have hbp:=(Finset.mem_filter.mp hbM).2
 exact ⟨rfl,hsol,hab,hbp,h.two_early X hX hpX b ((W.z16 v X b).mpr ⟨hbS,hbp⟩)⟩
theorem z903 (W Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (X Y B:C) (q xi:Id) (hB:B∈Q.z0) (hBY:B≠Y)
  (hCont:Q.z0=W.z0.erase X)
  (hCount:∀Z∈Q.z0,Z≠Y→ Q.z2 v Z=W.z2 v Z)
  (hEarly:∀Z∈Q.z0,∀e∈W.pebbles v Z,e≠q→
   (z4 v W.live.toList).idxOf e<k→
   e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<k-1)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (hxir:(z4 v W.live.toList).idxOf xi=k)
  (hxi:xi∈Q.pebbles v B) :
  Q.z2 v B≠2∧
   (Q.z2 v B=3→ ∃e∈Q.pebbles v B,e≠xi∧
    (z4 v Q.live.toList).idxOf e<k-1):=by
 classical
 have hBW:B∈W.z0:=Finset.mem_of_mem_erase (hCont ▸ hB)
 have hbe:=hCount B hB hBY
 have heq:∀e,(z4 v W.live.toList).idxOf e<k→ e≠q:=by
  intro e hr he; subst e; omega
 constructor
 ·intro hp
  have hpW:W.z2 v B=2:=hbe.symm.trans hp
  have hsub:W.pebbles v B⊆Q.pebbles v B:=fun e he =>
   (hEarly B hB e he (heq e (h.two_early B hBW hpW e he)) (h.two_early B hBW hpW e he)).1
  have hsame:W.pebbles v B=Q.pebbles v B:=Finset.eq_of_subset_of_card_le hsub hbe.le
  have hh:=h.two_early B hBW hpW xi (hsame.symm ▸ hxi)
  omega
 ·intro hp
  obtain ⟨e,he,hr⟩:=h.three_early B hBW (hbe.symm.trans hp)
  obtain ⟨heQ,hrQ⟩:=hEarly B hB e he (heq e hr) hr
  exact ⟨e,heQ,(by intro he; subst e; omega),hrQ⟩
theorem z1251 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hk:1<k)
  (X Y:C) (a b c q iceId:Id) (ell t:ℕ)
  (hX:X∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y) (hIce:iceId∈W.ice v X) (hpX:W.z2 v X=2)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (har:(z4 v W.live.toList).idxOf a=0) (hell:k≤ell) (ht:k<t) :
  let M:=W.z73 v X Y iceId q
  let ids:=z4 v W.live.toList
  let R:=M.z74 v X ids ell t b c
  let Q:=R.z51 v X Y
  W.z382 M v X Y iceId q→
  M.solids X={a,b,c}→ 0< ids.idxOf b→ ids.idxOf b< ids.idxOf c→
  R.solids X={a,z50 ids ell b,z50 ids t c}→
  Q.z0=W.z0.erase X→
  (∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z)→
  ∃xi,xi∈W.live∧IsPebble v xi∧ids.idxOf xi=k∧
   xi∈Q.live∧Q.location xi=W.location xi∧
   (z4 v Q.live.toList).idxOf xi<k-1∧a∉Q.live∧b∉Q.live∧
   (∀B∈Q.z0,B≠Y→ xi∈Q.pebbles v B→
    Q.z2 v B≠2∧(Q.z2 v B=3→
     ∃e∈Q.pebbles v B,e≠xi∧(z4 v Q.live.toList).idxOf e<k-1)):=by
 classical
 dsimp only
 intro hP hsol hbr hbcr hs hCont hCounts
 let M:=W.z73 v X Y iceId q
 let ids:=z4 v W.live.toList
 let R:=M.z74 v X ids ell t b c
 let Q:=R.z51 v X Y
 obtain ⟨hcq,hOld,haz,hpb,hbrk⟩:=W.z907 v h X Y a b c q iceId hX hXY ha hq hIce hpX hqr hsol hbr hbcr har
 subst c
 have hmid:z50 ids ell b=b:=by
  simp only [z50,if_neg (show ¬ell< ids.idxOf b by
   change ¬ell<(z4 v W.live.toList).idxOf b; omega)]
 have hs':((W.z73 v X Y iceId q).z74 v X ids ell t b q).solids X={a,b,z50 ids t q}:=by
  have hmold:z50 (z4 v W.live.toList) ell b=b:=hmid
  simpa only [hmold] using! hs
 obtain ⟨xi,hxiL,hxip,hxir⟩:=h.z941 W v (by omega)
 obtain ⟨_,hxiQ,hxiLoc,hxiNew,hGoneA,hGoneB,hEarly⟩:=W.z1252 v h hk X Y a b q xi iceId ell t
  hX hXY hpX hOld haz (Finset.mem_filter.mp ha).2 hpb hq hIce har hqr hxiL hxip hxir hell ht hs'
 refine ⟨xi,hxiL,hxip,hxir,hxiQ,hxiLoc,hxiNew,hGoneA,hGoneB,?_⟩
 intro B hB hBY hXiB
 apply z903 W _ v h X Y B q xi hB hBY hCont ?_ ?_ hqr hxir hXiB
 ·intro Z hZ hZY
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  exact (hCounts Z hZ).trans (hP.outsideCounts Z hZX hZY)
 ·intro Z hZ e he _ hr
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  exact hEarly Z hZX e he hr
theorem StageTwoCriticalCore.z1455
  (W M R Q T:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:1<k)
  (X Y:C) (a q:Id) (D:Finset Id)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hpY:W.z2 v Y=4)
  (ha:a∈W.live) (haD:a∈D) (har:(z4 v W.live.toList).idxOf a=0)
  (hP:W.z381 M v X Y q)
  (hR:R.z6 v) (hIns:M.z55 R v X)
  (hQ:Q.z6 v) (hQl:Q.live=W.live\D)
  (hQr:Q.registry=W.registry) (hQc:Q.z0=W.z0.erase X)
  (hDrop:(Q.z5 v).card+3=(W.z5 v).card)
  (hphys:∀ Z∈Q.z0,
   Q.solids Z=R.solids Z∧Q.z2 v Z=M.z2 v Z∧
   Q.fluid Z=R.fluid Z+z21 (R.fluid X) Y Z∧
   M.fluid Z≤R.fluid Z∧
   Q.z3 v Z=W.z3 v Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z=z34 (W.deficits Z)
    (W.z3 v Z+z21 (R.fluid X) Y Z)∧
   (Q.deficits Z).length≤(W.deficits Z).length∧
   ∀ τ,M.z20 v Z τ→ Q.z20 v Z τ)
  (hT:Q.z55 T v Y)
  (hYearly:∃ e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<k-1)
  (hEarly:∀ Z∈Q.z0,Z≠Y→ ∀ e∈W.pebbles v Z,
   (z4 v W.live.toList).idxOf e<k→
   e∈T.pebbles v Z∧(z4 v T.live.toList).idxOf e<k-1) :
  T.StageTwoCriticalCore v (k-1) γ:=by
 classical
 have hSlive:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
 have hTlive:T.live⊆W.live:=hT.live ▸ hSlive
 have hTreg:T.registry=W.registry:=hT.registry.trans hQr
 have hactive:∀Z∈Q.z0,Z∈W.z0:=fun Z hZ => Finset.mem_of_mem_erase (hQc ▸ hZ)
 have hneX:∀Z∈Q.z0,Z≠X:=fun Z hZ => (Finset.mem_erase.mp (hQc ▸ hZ)).1
 have hTactive:∀Z∈T.z0,Z∈Q.z0:=fun Z hZ => hT.z0 ▸ hZ
 have hGain:∀Z∈Q.z0,W.z3 v Z≤Q.z3 v Z:=by
  intro Z hZ
  rw [(hphys Z hZ).2.2.2.2.1]
  exact le_add_of_nonneg_right (z202 _ _ _
   (hR.1.z43 X (hIns.z0 ▸ hP.z0 ▸ hX)))
 have hTgain:∀Z∈T.z0,W.z3 v Z≤T.z3 v Z:=by
  intro Z hZ; rw [hT.values]; exact hGain Z (hTactive Z hZ)
 have hQCount:∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z:=fun Z hZ => (hphys Z hZ).2.1
 have hTY:∀hYQ:Y∈Q.z0,T.z2 v Y=3:=by
  intro hYQ
  rw [hT.pebbleCounts,hQCount Y hYQ]
  have hh:=hP.sourceCount
  omega
 have hOtherCount:∀Z∈Q.z0,Z≠Y→ T.z2 v Z=W.z2 v Z:=by
  intro Z hZ hZY
  rw [hT.pebbleCounts,hQCount Z hZ,hP.outsideCounts Z (hneX Z hZ) hZY]
 have hYclean:1≤W.z3 v Y:=h.z104 Y hY hpY.ge
 have hIceQ:∀Z∈Q.z0,Q.ice v Z=W.ice v Z:=by
  intro Z hZ
  calc
   Q.ice v Z= R.ice v Z:=by unfold ice; rw [(hphys Z hZ).1]
   _= M.ice v Z:=by
    ext e
    simp only [ice,Finset.mem_filter,z8,hIns.live]
    constructor
    ·rintro ⟨⟨heL,heLoc⟩,hei⟩
     exact ⟨⟨heL,(hIns.nonpebbleLocations e (not_le.mpr hei.2)).symm.trans heLoc⟩,hei⟩
    ·rintro ⟨⟨heL,heLoc⟩,hei⟩
     exact ⟨⟨heL,(hIns.nonpebbleLocations e (not_le.mpr hei.2)).trans heLoc⟩,hei⟩
   _= W.ice v Z:=hP.ice Z
 have hIceT:∀Z,T.ice v Z=Q.ice v Z:=by
  intro Z
  ext e
  simp only [ice,Finset.mem_filter,z8,hT.live]
  constructor
  ·rintro ⟨⟨heL,heLoc⟩,hei⟩
   exact ⟨⟨heL,(hT.nonpebbleLocations e (not_le.mpr hei.2)).symm.trans heLoc⟩,hei⟩
  ·rintro ⟨⟨heL,heLoc⟩,hei⟩
   exact ⟨⟨heL,(hT.nonpebbleLocations e (not_le.mpr hei.2)).trans heLoc⟩,hei⟩
 refine ⟨h.gamma_ge,?_,?_,
  W.z88 T (IsPebble v) hTlive hTreg h.z33,
  W.z88 T (IsIce v) hTlive hTreg h.ice_solid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have hh:(T.z5 v).card=(Q.z5 v).card:=by simp only [z5,hT.live]
  have hg:=h.pebbles_ge
  omega
 ·intro Z hZ
  have hZQ:=hTactive Z hZ
  by_cases hZY:Z=Y
  ·subst Z; rw [hTY hZQ]; omega
  ·rw [hOtherCount Z hZQ hZY]; exact h.min_two Z (hactive Z hZQ)
 ·intro e he hev
  have hr:e∈W.registry:=(W.z54 e).mpr ⟨hTlive he,h.true_water e (hTlive he) hev⟩
  rw [←hTreg] at hr
  exact ((T.z54 e).mp hr).2
 ·intro Z hZ
  rw [hIceT Z,hIceQ Z (hTactive Z hZ)]
  exact h.ice_unique Z (hactive Z (hTactive Z hZ))
 ·intro Z hZ hp e hep
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; have hh:=hTY hZQ; omega
  have hpOld:W.z2 v Z=2:=(hOtherCount Z hZQ hZY).symm.trans hp
  have hsub:W.pebbles v Z⊆T.pebbles v Z:=fun f hf =>
   (hEarly Z hZQ hZY f hf (h.two_early Z (hactive Z hZQ) hpOld f hf)).1
  have heq:=Finset.eq_of_subset_of_card_le hsub (hOtherCount Z hZQ hZY).le
  have heOld:e∈W.pebbles v Z:=heq ▸ hep
  exact (hEarly Z hZQ hZY e heOld (h.two_early Z (hactive Z hZQ) hpOld e heOld)).2
 ·intro Z hZ hp
  by_cases hZY:Z=Y
  ·subst Z; exact hYearly
  ·have hZQ:=hTactive Z hZ
   obtain ⟨e,he,hr⟩:=h.three_early Z (hactive Z hZQ) ((hOtherCount Z hZQ hZY).symm.trans hp)
   exact ⟨e,(hEarly Z hZQ hZY e he hr).1,(hEarly Z hZQ hZY e he hr).2⟩
 ·intro Z hZ hp
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; have hh:=hTY hZQ; omega
  exact (h.two_clean Z (hactive Z hZQ) ((hOtherCount Z hZQ hZY).symm.trans hp)).trans (hTgain Z hZ)
 ·intro Z hZ hp
  have hZQ:=hTactive Z hZ
  by_cases hZY:Z=Y
  ·subst Z; exact hYclean.trans (hTgain Y hZ)
  ·exact (h.z104 Z (hactive Z hZQ) (by rwa [hOtherCount Z hZQ hZY] at hp)).trans (hTgain Z hZ)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; linarith [hTgain Y hZ]
  rw [hOtherCount Z hZQ hZY]
  exact h.deficient_three Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  rw [hT.lists Z hZQ]
  have hlen:=(hphys Z hZQ).2.2.2.2.2.2.1
  rw [h.deficient_entry Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)] at hlen
  have hpos:=Q.z448 v hQ.2 hZQ (by rwa [hT.values] at hd)
  omega
 ·intro Z hZ hd
  apply le_trans (max_le_max le_rfl (show 1-T.z3 v Z≤1-W.z3 v Z by linarith [hTgain Z hZ]))
  exact h.deficit_le Z (hactive Z (hTactive Z hZ)) ((hTgain Z hZ).trans_lt hd)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  have hZX:=hneX Z hZQ
  have hZY:Z≠Y:=by intro he; subst Z; linarith [hTgain Y hZ]
  apply hT.protection Z hZY (z42 γ)
  apply (hphys Z hZQ).2.2.2.2.2.2.2 (z42 γ)
  have hp:=h.protection Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)
  have hFluid:M.fluid Z=W.fluid Z:=by
   have hh:=hP.values Z
   unfold z3 at hh
   rw [hP.outsideSolids Z hZX hZY] at hh
   linarith
  unfold z20 at hp ⊢
  rw [hP.outsideSolids Z hZX hZY,hFluid]
  exact hp
 ·rw [hT.live,hQl,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈D))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 ·apply h.frontier.z210 W T v v (by linarith [h.gamma_ge]) hTlive
   (fun _ _ => le_rfl) (z197 T.live v γ)
  exact ⟨a,ha,(by rw [hT.live,hQl]; simp [haD]),by rw [har]; omega⟩
theorem z902
  (W Q T:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Y:C) (q xi largest:Id)
  (hqr:k≤(z4 v W.live.toList).idxOf q)
  (hxir:(z4 v W.live.toList).idxOf xi=k)
  (hlarge:largest∈Q.pebbles v Y)
  (hTlive:T.live=Q.live)
  (hLoc:∀e,e≠xi→ e≠largest→ T.location e=Q.location e)
  (hEarlyQ:∀Z∈Q.z0,∀e∈W.pebbles v Z,e≠q→
   (z4 v W.live.toList).idxOf e<k→
   e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<k-1) :
  ∀Z∈Q.z0,Z≠Y→ ∀e∈W.pebbles v Z,
   (z4 v W.live.toList).idxOf e<k→
   e∈T.pebbles v Z∧(z4 v T.live.toList).idxOf e<k-1:=by
 intro Z hZ hZY e he hr
 have heq:e≠q:=by intro hh; subst e; omega
 have hexi:e≠xi:=by intro hh; subst e; omega
 obtain ⟨heQ,hrQ⟩:=hEarlyQ Z hZ e he heq hr
 have helarge:e≠largest:=by
  intro hh; subst e
  exact Finset.disjoint_left.mp (Q.z35 hZY)
   (Finset.mem_filter.mp heQ).1 (Finset.mem_filter.mp hlarge).1
 have hs:=(Q.z16 v Z e).mp heQ
 have hl:=(Q.z8 Z e).mp hs.1
 exact ⟨(T.z16 v Z e).mpr
  ⟨(T.z8 Z e).mpr ⟨hTlive ▸ hl.1,(hLoc e hexi helarge).trans hl.2⟩,hs.2⟩,
  by simpa only [hTlive] using! hrQ⟩
theorem z904
  (W Q:z1 Id C) (v:Id→ ℝ) (k:ℕ) (Y:C) (q:Id)
  (hqr:k≤(z4 v W.live.toList).idxOf q)
  (hEarlyQ:∀Z∈Q.z0,∀e∈W.pebbles v Z,e≠q→
   (z4 v W.live.toList).idxOf e<k→
   e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<k-1) :
  ∀Z∈Q.z0,Z≠Y→ ∀e∈W.pebbles v Z,
   (z4 v W.live.toList).idxOf e<k→
   e∈Q.pebbles v Z∧(z4 v Q.live.toList).idxOf e<k-1:=by
 intro Z hZ _ e he hr
 exact hEarlyQ Z hZ e he (by intro hh; subst e; omega) hr
theorem StageTwoCriticalCore.z1462
  (W M R Q T:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:1<k)
  (X Y:C) (a q iceId:Id) (D:Finset Id)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hpY:W.z2 v Y=4)
  (ha:a∈W.live) (haD:a∈D) (har:(z4 v W.live.toList).idxOf a=0)
  (hP:W.z382 M v X Y iceId q)
  (hR:R.z6 v) (hIns:M.z55 R v X)
  (hQ:Q.z6 v) (hQl:Q.live=W.live\D)
  (hQr:Q.registry=W.registry) (hQc:Q.z0=W.z0.erase X)
  (hDrop:(Q.z5 v).card+3=(W.z5 v).card)
  (hphys:∀ Z∈Q.z0,
   Q.solids Z=R.solids Z∧Q.z2 v Z=M.z2 v Z∧
   Q.fluid Z=R.fluid Z+z21 (R.fluid X) Y Z∧
   M.fluid Z≤R.fluid Z∧
   Q.z3 v Z=W.z3 v Z+z21 (R.fluid X) Y Z∧
   Q.deficits Z=z34 (W.deficits Z)
    (W.z3 v Z+z21 (R.fluid X) Y Z)∧
   (Q.deficits Z).length≤(W.deficits Z).length∧
   ∀ τ,M.z20 v Z τ→ Q.z20 v Z τ)
  (hT:Q.z55 T v Y)
  (hYearly:∃ e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<k-1)
  (hEarly:∀ Z∈Q.z0,Z≠Y→ ∀ e∈W.pebbles v Z,
   (z4 v W.live.toList).idxOf e<k→
   e∈T.pebbles v Z∧(z4 v T.live.toList).idxOf e<k-1) :
  T.StageTwoCriticalCore v (k-1) γ:=by
 classical
 have hSlive:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
 have hTlive:T.live⊆W.live:=hT.live ▸ hSlive
 have hTreg:T.registry=W.registry:=hT.registry.trans hQr
 have hactive:∀Z∈Q.z0,Z∈W.z0:=fun Z hZ => Finset.mem_of_mem_erase (hQc ▸ hZ)
 have hneX:∀Z∈Q.z0,Z≠X:=fun Z hZ => (Finset.mem_erase.mp (hQc ▸ hZ)).1
 have hTactive:∀Z∈T.z0,Z∈Q.z0:=fun Z hZ => hT.z0 ▸ hZ
 have hGain:∀Z∈Q.z0,W.z3 v Z≤Q.z3 v Z:=by
  intro Z hZ
  rw [(hphys Z hZ).2.2.2.2.1]
  exact le_add_of_nonneg_right (z202 _ _ _
   (hR.1.z43 X (hIns.z0 ▸ hP.z0 ▸ hX)))
 have hTgain:∀Z∈T.z0,W.z3 v Z≤T.z3 v Z:=by
  intro Z hZ; rw [hT.values]; exact hGain Z (hTactive Z hZ)
 have hQCount:∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z:=fun Z hZ => (hphys Z hZ).2.1
 have hTY:∀hYQ:Y∈Q.z0,T.z2 v Y=3:=by
  intro hYQ
  rw [hT.pebbleCounts,hQCount Y hYQ]
  have hh:=hP.sourceCount
  omega
 have hOtherCount:∀Z∈Q.z0,Z≠Y→ T.z2 v Z=W.z2 v Z:=by
  intro Z hZ hZY
  rw [hT.pebbleCounts,hQCount Z hZ,hP.outsideCounts Z (hneX Z hZ) hZY]
 have hYclean:1≤W.z3 v Y:=h.z104 Y hY hpY.ge
 have hIceQ:∀Z∈Q.z0,Q.ice v Z=M.ice v Z:=by
  intro Z hZ
  calc
   Q.ice v Z= R.ice v Z:=by unfold ice; rw [(hphys Z hZ).1]
   _= M.ice v Z:=by
    ext e
    simp only [ice,Finset.mem_filter,z8,hIns.live]
    constructor
    ·rintro ⟨⟨heL,heLoc⟩,hei⟩
     exact ⟨⟨heL,(hIns.nonpebbleLocations e (not_le.mpr hei.2)).symm.trans heLoc⟩,hei⟩
    ·rintro ⟨⟨heL,heLoc⟩,hei⟩
     exact ⟨⟨heL,(hIns.nonpebbleLocations e (not_le.mpr hei.2)).trans heLoc⟩,hei⟩
 have hIceT:∀Z,T.ice v Z=Q.ice v Z:=by
  intro Z
  ext e
  simp only [ice,Finset.mem_filter,z8,hT.live]
  constructor
  ·rintro ⟨⟨heL,heLoc⟩,hei⟩
   exact ⟨⟨heL,(hT.nonpebbleLocations e (not_le.mpr hei.2)).symm.trans heLoc⟩,hei⟩
  ·rintro ⟨⟨heL,heLoc⟩,hei⟩
   exact ⟨⟨heL,(hT.nonpebbleLocations e (not_le.mpr hei.2)).trans heLoc⟩,hei⟩
 refine ⟨h.gamma_ge,?_,?_,
  W.z88 T (IsPebble v) hTlive hTreg h.z33,
  W.z88 T (IsIce v) hTlive hTreg h.ice_solid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have hh:(T.z5 v).card=(Q.z5 v).card:=by simp only [z5,hT.live]
  have hg:=h.pebbles_ge
  omega
 ·intro Z hZ
  have hZQ:=hTactive Z hZ
  by_cases hZY:Z=Y
  ·subst Z; rw [hTY hZQ]; omega
  ·rw [hOtherCount Z hZQ hZY]; exact h.min_two Z (hactive Z hZQ)
 ·intro e he hev
  have hr:e∈W.registry:=(W.z54 e).mpr ⟨hTlive he,h.true_water e (hTlive he) hev⟩
  rw [←hTreg] at hr
  exact ((T.z54 e).mp hr).2
 ·intro Z hZ
  rw [hIceT Z,hIceQ Z (hTactive Z hZ)]
  by_cases hZY:Z=Y
  ·subst Z; rw [hP.sourceIce]; simp
  ·rw [hP.outsideIce Z (hneX Z (hTactive Z hZ)) hZY]
   exact h.ice_unique Z (hactive Z (hTactive Z hZ))
 ·intro Z hZ hp e hep
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; have hh:=hTY hZQ; omega
  have hpOld:W.z2 v Z=2:=(hOtherCount Z hZQ hZY).symm.trans hp
  have hsub:W.pebbles v Z⊆T.pebbles v Z:=fun f hf =>
   (hEarly Z hZQ hZY f hf (h.two_early Z (hactive Z hZQ) hpOld f hf)).1
  have heq:=Finset.eq_of_subset_of_card_le hsub (hOtherCount Z hZQ hZY).le
  have heOld:e∈W.pebbles v Z:=heq ▸ hep
  exact (hEarly Z hZQ hZY e heOld (h.two_early Z (hactive Z hZQ) hpOld e heOld)).2
 ·intro Z hZ hp
  by_cases hZY:Z=Y
  ·subst Z; exact hYearly
  ·have hZQ:=hTactive Z hZ
   obtain ⟨e,he,hr⟩:=h.three_early Z (hactive Z hZQ) ((hOtherCount Z hZQ hZY).symm.trans hp)
   exact ⟨e,(hEarly Z hZQ hZY e he hr).1,(hEarly Z hZQ hZY e he hr).2⟩
 ·intro Z hZ hp
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; have hh:=hTY hZQ; omega
  exact (h.two_clean Z (hactive Z hZQ) ((hOtherCount Z hZQ hZY).symm.trans hp)).trans (hTgain Z hZ)
 ·intro Z hZ hp
  have hZQ:=hTactive Z hZ
  by_cases hZY:Z=Y
  ·subst Z; exact hYclean.trans (hTgain Y hZ)
  ·exact (h.z104 Z (hactive Z hZQ) (by rwa [hOtherCount Z hZQ hZY] at hp)).trans (hTgain Z hZ)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  have hZY:Z≠Y:=by intro he; subst Z; linarith [hTgain Y hZ]
  rw [hOtherCount Z hZQ hZY]
  exact h.deficient_three Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  rw [hT.lists Z hZQ]
  have hlen:=(hphys Z hZQ).2.2.2.2.2.2.1
  rw [h.deficient_entry Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)] at hlen
  have hpos:=Q.z448 v hQ.2 hZQ (by rwa [hT.values] at hd)
  omega
 ·intro Z hZ hd
  apply le_trans (max_le_max le_rfl (show 1-T.z3 v Z≤1-W.z3 v Z by linarith [hTgain Z hZ]))
  exact h.deficit_le Z (hactive Z (hTactive Z hZ)) ((hTgain Z hZ).trans_lt hd)
 ·intro Z hZ hd
  have hZQ:=hTactive Z hZ
  have hZX:=hneX Z hZQ
  have hZY:Z≠Y:=by intro he; subst Z; linarith [hTgain Y hZ]
  apply hT.protection Z hZY (z42 γ)
  apply (hphys Z hZQ).2.2.2.2.2.2.2 (z42 γ)
  have hp:=h.protection Z (hactive Z hZQ) ((hTgain Z hZ).trans_lt hd)
  have hFluid:M.fluid Z=W.fluid Z:=by
   have hh:=hP.values Z
   unfold z3 at hh
   rw [hP.outsideSolids Z hZX hZY] at hh
   linarith
  unfold z20 at hp ⊢
  rw [hP.outsideSolids Z hZX hZY,hFluid]
  exact hp
 ·rw [hT.live,hQl,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈D))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt h.largest_lt
 ·apply h.frontier.z210 W T v v (by linarith [h.gamma_ge]) hTlive
   (fun _ _ => le_rfl) (z197 T.live v γ)
  exact ⟨a,ha,(by rw [hT.live,hQl]; simp [haD]),by rw [har]; omega⟩
theorem z956 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (q b:Id) (hW:W.z28 v) (hY:Y∈W.z0)
  (hWater:W.z48 v) (hIce:W.ice v Y=∅)
  (hpY:W.z2 v Y=4) (hClean:1≤W.z3 v Y)
  (hq:q∈W.pebbles v Y)
  (hmax:∀e∈W.pebbles v Y,e≠q→ v e≤v b) :
  (13/27:ℝ)≤W.fluid Y+v q+v b:=by
 classical
 have hF:=hW.z43 Y hY
 by_cases he:(13/27:ℝ)≤v q+v b
 ·linarith
 have hqv:(2/9:ℝ)≤v q:=(Finset.mem_filter.mp hq).2
 have hb:v b<(7/27:ℝ):=by linarith
 have hs:W.solids Y=W.pebbles v Y:=by
  rw [W.z269 v hWater Y,hIce,Finset.union_empty]
 have hn:((W.pebbles v Y).erase q).card=3:=by
  rw [Finset.card_erase_of_mem hq]
  change W.z2 v Y-1=3
  omega
 have hsum:=Finset.sum_le_sum (fun e (he:e∈(W.pebbles v Y).erase q) =>
  hmax e (Finset.mem_of_mem_erase he) (Finset.mem_erase.mp he).1)
 rw [Finset.sum_const,nsmul_eq_mul,hn] at hsum
 have htotal:=Finset.sum_erase_add (s:=W.pebbles v Y) v hq
 unfold z3 at hClean
 rw [hs] at hClean
 norm_num at hsum
 linarith
theorem z1373 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (ice q b c xi:Id) (ids:List Id) (ell t:ℕ)
  (hW:W.z6 v) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hWater:W.z48 v) (hIceY:W.ice v Y=∅) (hpY:W.z2 v Y=4)
  (hCleanX:1≤W.z3 v X) (hCleanY:1≤W.z3 v Y)
  (hice:ice∈W.ice v X) (hq:q∈W.pebbles v Y) (hxi:xi∈W.live)
  (hMax:z10 W.live.toList v 0≤(1/3:ℝ))
  (hids:ids=z4 v W.live.toList) :
  let M:=W.z73 v X Y ice q
  let R:=M.z74 v X ids ell t b c
  let Q:=R.z51 v X Y
  b∈M.solids X→ c∈M.solids X→ b≠c→ IsPebble v b→ IsPebble v c→
  R.z6 v→ M.z55 R v X→ (∑e∈R.solids X,v e)<(25/27:ℝ)→
  ∃original largest d ρ,
   z44 (M.solids Y) v original∧z44 (Q.solids Y) v largest∧
   d∈Q.solids Y∧IsPebble v d∧0≤ρ∧v d+ρ=v original∧
   (13/27:ℝ)≤W.fluid Y+v q+v original∧v original≤v largest+ρ∧
   (2/27:ℝ)<R.fluid X∧W.fluid Y+v q-v ice+R.fluid X+ρ≤Q.fluid Y∧
   v xi-v largest<Q.fluid Y:=by
 classical
 dsimp only
 intro hb hc hbc hpb hpc hR hEff hSkel
 let M:=W.z73 v X Y ice q
 let R:=M.z74 v X ids ell t b c
 let Q:=R.z51 v X Y
 have hMl:M.live=W.live:=rfl
 have hMc:M.z0=W.z0:=rfl
 have hMv:∀Z,M.z3 v Z=W.z3 v Z:=
  W.z498 v X Y ice q hXY (Finset.mem_filter.mp hice).1 (Finset.mem_filter.mp hq).1
 obtain ⟨_,hPY,_⟩:=W.z560 v X Y ice q hXY hice hq
 change M.pebbles v Y=(W.pebbles v Y).erase q at hPY
 have hpM:M.z2 v Y=3:=by
  unfold z2
  rw [hPY,Finset.card_erase_of_mem hq]
  change W.z2 v Y-1=3
  omega
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(M.pebbles v Y).card from by change 0<M.z2 v Y; omega)
 obtain ⟨original,hOriginal⟩:=z126 (M.solids Y) v
  (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
 have hOriginalMax:∀e∈W.pebbles v Y,e≠q→ v e≤v original:=by
  intro e he hneq
  have heM:e∈M.pebbles v Y:=hPY ▸ Finset.mem_erase.mpr ⟨hneq,he⟩
  exact hOriginal.value_le (Finset.mem_filter.mp heM).1 (Finset.mem_filter.mp heM).2
 have hCredit:=W.z956 v Y q original hW.1 hY hWater hIceY hpY hCleanY hq hOriginalMax
 have hRX:X∈R.z0:=hEff.z0 ▸ hMc ▸ hX
 have hRY:Y∈R.z0:=hEff.z0 ▸ hMc ▸ hY
 have hIdsM:ids=z4 v M.live.toList:=by rw [hMl]; exact hids
 obtain ⟨d,hd,ρ,hρ,hDesc,hLedger,hPeb⟩:=
  M.z1101 v X Y ids ell t b c original hIdsM hb hc hbc hpb hpc
   hOriginal.1 hXY hR hRX hRY
 have hdPeb:IsPebble v d:=hPeb hOriginal.2.1
 obtain ⟨largest,hLargest⟩:=z126 (Q.solids Y) v hd hdPeb
 have hCurrentCredit:=Q.z1102 v Y largest d original ρ hLargest hd hdPeb hDesc
 have hRvalue:R.z3 v X=W.z3 v X:=(hEff.values X).trans (hMv X)
 have hRemain:(2/27:ℝ)<R.fluid X:=by
  change (∑e∈R.solids X,v e)<(25/27:ℝ) at hSkel
  unfold z3 at hRvalue hCleanX
  linarith
 have hMF:M.fluid Y=W.fluid Y+(v q-v ice):=by
  change (W.exchange v X Y {ice} {q} (v q-v ice)).fluid Y=_
  rw [z163,W.z164 X Y {ice} {q} (v q-v ice) hXY]
 have hActualLedger:W.fluid Y+v q-v ice+R.fluid X+ρ≤Q.fluid Y:=by
  change M.fluid Y+ρ+R.fluid X≤Q.fluid Y at hLedger
  rw [hMF] at hLedger
  linarith
 have hPay:v xi-v largest<Q.fluid Y:=
  Q.z688 v Y xi largest (W.fluid Y) (v q) (v ice) (R.fluid X) ρ
   (v original) 0 0 ((W.z110 v hxi).trans hMax) hLargest.2.1
   (Finset.mem_filter.mp hice).2.2 (by linarith)
   (Or.inr ⟨hCredit,hCurrentCredit,hRemain⟩)
 exact ⟨original,largest,d,ρ,hOriginal,hLargest,hd,hdPeb,hρ,hDesc,hCredit,hCurrentCredit,hRemain,hActualLedger,hPay⟩
theorem z1374 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a z ice q xi largest:Id)
  (hW:W.z28 v) (hY:Y∈W.z0) (hXY:X≠Y)
  (hCleanX:1≤W.z3 v X)
  (hice:ice∈W.ice v X) (hq:q∈W.pebbles v Y)
  (ha:a∈W.live) (hz:z∈W.live) (hxi:xi∈W.live)
  (haz:a≠z) (haq:a≠q) (hzq:z≠q)
  (hMax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  let M:=W.z73 v X Y ice q
  let Q:=M.z51 v X Y
  M.solids X={a,z,q}→ z44 (Q.solids Y) v largest→
  v xi-v largest<Q.fluid Y:=by
 classical
 dsimp only
 intro hSolids hLargest
 let M:=W.z73 v X Y ice q
 let Q:=M.z51 v X Y
 change M.solids X={a,z,q} at hSolids
 have hMv:=W.z498 v X Y ice q hXY
  (Finset.mem_filter.mp hice).1 (Finset.mem_filter.mp hq).1 X
 change M.z3 v X=W.z3 v X at hMv
 have hValue:M.z3 v X=M.fluid X+v a+v z+v q:=by
  simp [z3,hSolids,haz,haq,hzq,add_assoc]
 have hRemain:1-v a-v z-v q≤M.fluid X:=by linarith
 have hMF:M.fluid Y=W.fluid Y+(v q-v ice):=by
  change (W.exchange v X Y {ice} {q} (v q-v ice)).fluid Y=_
  rw [z163,W.z164 X Y {ice} {q} (v q-v ice) hXY]
 have hReturn:Q.fluid Y=M.fluid Y+M.fluid X:=by
  simp [Q,z51,z444,z21]
 apply Q.z688 v Y xi largest (W.fluid Y) (v q) (v ice) (M.fluid X) 0
  0 (v a) (v z) ((W.z110 v hxi).trans hMax) hLargest.2.1
  (Finset.mem_filter.mp hice).2.2
 ·rw [hReturn,hMF]; linarith
 ·exact Or.inl ⟨rfl,hW.z43 Y hY,hRemain,
   (W.z110 v ha).trans hMax,(W.z110 v hz).trans hMax⟩
theorem z1242 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hk:1<k)
  (X Y:C) (a b c q:Id) (ell t:ℕ)
  (hX:X∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y) (hpX:W.z2 v X=2)
  (hqr:k<(z4 v W.live.toList).idxOf q)
  (har:(z4 v W.live.toList).idxOf a=0) (hell:k≤ell) (ht:k<t) :
  let M:=W.z120 v X q
  let ids:=z4 v W.live.toList
  let R:=M.z74 v X ids ell t b c
  let Q:=R.z51 v X Y
  W.z381 M v X Y q→
  M.solids X={a,b,c}→ 0< ids.idxOf b→ ids.idxOf b< ids.idxOf c→
  R.solids X={a,z50 ids ell b,z50 ids t c}→
  Q.z0=W.z0.erase X→
  (∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z)→
  ∃xi,xi∈W.live∧IsPebble v xi∧ids.idxOf xi=k∧
   xi∈Q.live∧Q.location xi=W.location xi∧
   (z4 v Q.live.toList).idxOf xi<k-1∧a∉Q.live∧b∉Q.live∧
   (∀B∈Q.z0,B≠Y→ xi∈Q.pebbles v B→
    Q.z2 v B≠2∧(Q.z2 v B=3→
     ∃e∈Q.pebbles v B,e≠xi∧(z4 v Q.live.toList).idxOf e<k-1)):=by
 classical
 dsimp only
 intro hP hsol hbr hbcr hs hCont hCounts
 let M:=W.z120 v X q
 let ids:=z4 v W.live.toList
 let R:=M.z74 v X ids ell t b c
 let Q:=R.z51 v X Y
 obtain ⟨hcq,hOld,haz,hpb,hbrk⟩:=W.z1241 v h X Y a b c q hX hXY ha hq hpX hqr hP hsol hbr hbcr har
 subst c
 have hmid:z50 ids ell b=b:=by
  simp only [z50,if_neg (show ¬ell< ids.idxOf b by
   change ¬ell<(z4 v W.live.toList).idxOf b; omega)]
 have hs':((W.z120 v X q).z74 v X ids ell t b q).solids X={a,b,z50 ids t q}:=by
  have hmold:z50 (z4 v W.live.toList) ell b=b:=hmid
  simpa only [hmold] using! hs
 obtain ⟨xi,hxiL,hxip,hxir⟩:=h.z941 W v (by omega)
 obtain ⟨_,hxiQ,hxiLoc,hxiNew,hGoneA,hGoneB,hEarly⟩:=W.z1243 v h hk X Y a b q xi ell t
  hX hXY hpX hOld haz (Finset.mem_filter.mp ha).2 hpb hq har hqr hxiL hxip hxir hell ht hs'
 refine ⟨xi,hxiL,hxip,hxir,hxiQ,hxiLoc,hxiNew,hGoneA,hGoneB,?_⟩
 intro B hB hBY hXiB
 apply z903 W _ v h X Y B q xi hB hBY hCont ?_ ?_ hqr hxir hXiB
 ·intro Z hZ hZY
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  exact (hCounts Z hZ).trans (hP.outsideCounts Z hZX hZY)
 ·intro Z hZ e he _ hr
  have hZX:Z≠X:=(Finset.mem_erase.mp (hCont ▸ hZ)).1
  exact hEarly Z hZX e he hr
theorem z1372 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q xi largest b c:Id) (ids:List Id) (ell t:ℕ)
  (hW:W.z28 v) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.pebbles v Y) (hxi:xi∈W.live)
  (hMax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  let M:=W.z120 v X q
  let R:=M.z74 v X ids ell t b c
  let Q:=R.z51 v X Y
  W.z381 M v X Y q→ R.z6 v→ M.z55 R v X→
  z44 (Q.solids Y) v largest→
  v q≤Q.fluid Y∧v xi-v largest<Q.fluid Y:=by
 classical
 dsimp only
 intro hP hR hEff hLargest
 let M:=W.z120 v X q
 let R:=M.z74 v X ids ell t b c
 let Q:=R.z51 v X Y
 have hRX:X∈R.z0:=hEff.z0 ▸ hP.z0 ▸ hX
 have hF:0≤W.fluid Y:=hW.z43 Y hY
 have hFR:0≤R.fluid X:=hR.1.z43 X hRX
 have hGain:M.fluid Y≤R.fluid Y:=hEff.outsideFluid Y hXY.symm
 have hReturn:Q.fluid Y=R.fluid Y+R.fluid X:=by
  simp [Q,z51,z444,z21]
 have hQ:v q≤Q.fluid Y:=by
  rw [hP.sourceFluid] at hGain
  rw [hReturn]
  linarith
 have hqv:(2/9:ℝ)≤v q:=(Finset.mem_filter.mp hq).2
 have hlv:(2/9:ℝ)≤v largest:=hLargest.2.1
 have hxiv:=(W.z110 v hxi).trans hMax
 exact ⟨hQ,by linarith⟩
theorem z955 (Q:z1 Id C) (v:Id→ ℝ)
  (Y B:C) (xi largest:Id) (k:ℕ)
  (hQ:Q.z6 v) (hY:Y∈Q.z0) (hB:B∈Q.z0) (hYB:Y≠B)
  (hclean:1≤Q.z3 v Y)
  (hlargest:z44 (Q.solids Y) v largest) (hxi:xi∈Q.pebbles v B)
  (hxiRank:(z4 v Q.live.toList).idxOf xi<k)
  (hnoearly:∀e∈Q.pebbles v Y,k≤(z4 v Q.live.toList).idxOf e)
  (hfund:v xi-v largest≤Q.fluid Y) :
  let T:=Q.z423 v Y B xi largest
  T.z6 v∧Q.z55 T v Y∧
   1≤T.z3 v Y∧xi∈T.pebbles v Y∧
   (z4 v T.live.toList).idxOf xi<k∧
   (∀c,T.ice v c=Q.ice v c)∧
   (∀e,e≠xi→ e≠largest→ T.location e=Q.location e)∧
   T.fluid Y=Q.fluid Y-(v xi-v largest)∧
   T.fluid B=Q.fluid B+(v xi-v largest):=by
 classical
 let T:=Q.z423 v Y B xi largest
 have hxiS:=(Finset.mem_filter.mp hxi).1
 have hxiP:=(Finset.mem_filter.mp hxi).2
 have hxiL:=((Q.z8 B xi).mp hxiS).1
 have hlP:largest∈Q.pebbles v Y:=(Q.z16 v Y largest).mpr ⟨hlargest.1,hlargest.2.1⟩
 have hlL:=((Q.z8 Y largest).mp hlargest.1).1
 have hval:v largest≤v xi:=Q.z140 v xi largest hxiL hlL
  (hxiRank.le.trans (hnoearly largest hlP))
 obtain ⟨hT,hef⟩:=Q.z360 v hQ hY hB hYB
  hlargest.1 hxiS hlargest.2.1 hxiP hval hfund
 have hxiTS:xi∈T.solids Y:=by
  change xi∈(Q.exchange v Y B {largest} {xi} (v xi-v largest)).solids Y
  rw [z111,Q.z203 Y B {largest} {xi} (v xi-v largest) hYB
   (Finset.singleton_subset_iff.mpr hlargest.1) (Finset.singleton_subset_iff.mpr hxiS)]
  exact Finset.mem_union_right _ (by simp)
 refine ⟨hT,hef,(hef.values Y).symm ▸ hclean,(T.z16 v Y xi).mpr ⟨hxiTS,hxiP⟩,
  hxiRank,?_,?_,?_,?_⟩
 ·intro c
  ext e
  simp only [ice,Finset.mem_filter,z8]
  constructor
  ·rintro ⟨⟨heL,hec⟩,hei⟩
   have ho:=hef.nonpebbleLocations e (not_le.mpr hei.2)
   exact ⟨⟨heL,ho.symm.trans hec⟩,hei⟩
  ·rintro ⟨⟨heL,hec⟩,hei⟩
   have ho:=hef.nonpebbleLocations e (not_le.mpr hei.2)
   exact ⟨⟨heL,ho.trans hec⟩,hei⟩
 ·intro e hexi hel
  exact Q.z235 Y B {largest} {xi} (v xi-v largest)
   (by simpa using! hel) (by simpa using! hexi)
 ·exact Q.z184 Y B {largest} {xi} (v xi-v largest) hYB
 ·exact Q.z164 Y B {largest} {xi} (v xi-v largest) hYB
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
theorem StageTwoCriticalCore.z1468 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a q iceId:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=4)
  (hIce:iceId∈W.ice v X) (hiceY:W.ice v Y=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ))
  (hqr:A.card<(z4 v W.live.toList).idxOf q) :
  ∃T:z1 Id C,W.z602 v A.card X Y a q iceId ell t T∧
   T.z6 v∧T.z7 v w i nextU∧T.StageTwoCriticalCore v nextA.card γ∧
   T.z0.card=nextA.card∧T.registry=W.registry∧T.live⊆W.live∧
   (T.z5 v).card+3=(W.z5 v).card∧
   (∀Z∈T.z0,T.deficits Z=z34 (W.deficits Z) (T.z3 v Z)):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 have hXY:X≠Y:=by rintro rfl; omega
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 have htt:A.card<t:=by rw [ht]; have hh:=le_max_right (ell+1) (2*A.card); omega
 obtain ⟨b,c,hP,hsol,hbr,hbcr,hR,hIns,hs,hbl,hcl,hbp,hcp,hbr',hcr',hbpos,hbcpos,hRF,hSkel,hSkel',
  hQ,hQv,hQl,hQr,hQc,hQcard,hDrop,hWater,hphys,hEarly⟩:=
  h.z1467 W v X Y a q iceId ell t step hranks i hi hne hα ho hn hW hcard hv
   hX hY ha hq hpX hpY hIce hiceY har hmax
 let M:=W.z73 v X Y iceId q
 let ids:=z4 v W.live.toList
 let R:=M.z74 v X ids ell t b c
 let Q:=M.z84 v X Y ids ell t b c
 let D:Finset Id:={a,z50 ids ell b,z50 ids t c}
 have hYQ:Y∈Q.z0:=by rw [hQc]; exact Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hCounts:∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z:=fun Z hZ => (hphys Z hZ).2.1
 have hCore:∀T:z1 Id C,Q.z55 T v Y→
   (∃e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<A.card-1)→
   (∀Z∈Q.z0,Z≠Y→ ∀e∈W.pebbles v Z,(z4 v W.live.toList).idxOf e<A.card→
    e∈T.pebbles v Z∧(z4 v T.live.toList).idxOf e<A.card-1)→
   T.StageTwoCriticalCore v nextA.card γ:=by
  intro T hef hYe hE
  rw [hnext]
  exact h.z1462 W M R Q T v hW hk X Y a q iceId D hX hY hpY haL (by simp [D]) har
   hP hR hIns hQ hQl hQr hQc hDrop hphys hef hYe hE
 have hFinish:∀T:z1 Id C,Q.z55 T v Y→
   T.z6 v→ T.StageTwoCriticalCore v nextA.card γ→
   W.z602 v A.card X Y a q iceId ell t T→
   ∃T:z1 Id C,W.z602 v A.card X Y a q iceId ell t T∧
    T.z6 v∧T.z7 v w i nextU∧T.StageTwoCriticalCore v nextA.card γ∧
    T.z0.card=nextA.card∧T.registry=W.registry∧T.live⊆W.live∧
    (T.z5 v).card+3=(W.z5 v).card∧
    (∀Z∈T.z0,T.deficits Z=z34 (W.deficits Z) (T.z3 v Z)):=by
  intro T hef hT hTC hRun
  refine ⟨T,hRun,hT,?_,hTC,?_,hef.registry.trans hQr,?_,?_,?_⟩
  ·simpa only [z7,hef.live] using! hQv
  ·rw [hef.z0]; exact hQcard
  ·rw [hef.live,hQl]; exact Finset.sdiff_subset
  ·simpa only [z5,hef.live] using! hDrop
  ·intro Z hZ
   have hZQ:Z∈Q.z0:=hef.z0 ▸ hZ
   rw [hef.lists Z hZQ,hef.values Z]
   have hvZ:=(hphys Z hZQ).2.2.2.2.1
   have hdZ:=(hphys Z hZQ).2.2.2.2.2.1
   rwa [←hvZ] at hdZ
 by_cases hReady:∃e∈Q.pebbles v Y,(z4 v Q.live.toList).idxOf e<A.card-1
 ·have hE:=z904 W Q v A.card Y q hqr.le hEarly
  exact hFinish Q (.refl Q v Y) hQ (hCore Q (.refl Q v Y) hReady hE) ⟨b,c,Or.inl ⟨rfl,hReady⟩⟩
 ·have hNo:∀e∈Q.pebbles v Y,A.card-1≤(z4 v Q.live.toList).idxOf e:=by
   intro e he
   exact le_of_not_gt (fun hh => hReady ⟨e,he,hh⟩)
  obtain ⟨xi,hxiL,hxip,hxir,hxiQ,hxiLoc,hxiNew,hgoneA,hgoneB,hHost⟩:=
   W.z1251 v h hk X Y a b c q iceId ell t hX hXY ha hq hIce hpX hqr har hell htt
    hP hsol hbr hbcr hs hQc hCounts
  change (z4 v Q.live.toList).idxOf xi<A.card-1 at hxiNew
  have hQsubset:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
  have hPS:Q.z56 v:=W.z88 Q (IsPebble v) hQsubset hQr h.z33
  obtain ⟨B,hLocB⟩:=hPS xi hxiQ hxip
  have hB:B∈Q.z0:=hQ.1.location_mem xi hxiQ B hLocB
  have hXiB:xi∈Q.pebbles v B:=(Q.z16 v B xi).mpr ⟨(Q.z8 B xi).mpr ⟨hxiQ,hLocB⟩,hxip⟩
  have hBY:B≠Y:=by intro he; subst B; have hh:=hNo xi hXiB; omega
  obtain ⟨hB2,hB3⟩:=hHost B hB hBY hXiB
  have hpQY:Q.z2 v Y=3:=by
   rw [hCounts Y hYQ]
   have hh:M.z2 v Y+1=W.z2 v Y:=hP.sourceCount
   omega
  have hFunding:∃largest,z44 (Q.solids Y) v largest∧v xi-v largest<Q.fluid Y:=by
   have hbM:b∈M.solids X:=by rw [hsol]; simp
   have hcM:c∈M.solids X:=by rw [hsol]; simp
   have hall:=M.z317 v hP.trueWater X hP.anchorIce
   have hbc:b≠c:=by intro he; subst b; omega
   have hCleanX:=h.two_clean X hX hpX
   have hCleanY:=h.z104 Y hY hpY.ge
   by_cases hLast:t< ids.idxOf c
   ·have hbcn:=hSkel hLast
    let b':=z50 ids ell b
    let c':=z50 ids t c
    have hab':a≠b':=by
     intro he
     have hh:=congrArg ids.idxOf he
     change ids.idxOf a=ids.idxOf b' at hh
     have hzero:ids.idxOf a=0:=har
     change 0< ids.idxOf b' at hbpos
     omega
    have hac':a≠c':=by
     intro he
     have hh:=congrArg ids.idxOf he
     change ids.idxOf a=ids.idxOf c' at hh
     have hzero:ids.idxOf a=0:=har
     change 0< ids.idxOf b' at hbpos
     change ids.idxOf b'< ids.idxOf c' at hbcpos
     omega
    have hbc':b'≠c':=by
     intro he
     have hh:=congrArg ids.idxOf he
     change ids.idxOf b'=ids.idxOf c' at hh
     change ids.idxOf b'< ids.idxOf c' at hbcpos
     omega
    have hSum:(∑e∈R.solids X,v e)<(25/27:ℝ):=by
     change R.solids X={a,b',c'} at hs
     rw [hs]
     simpa [hab',hac',hbc',add_assoc] using! hbcn
    obtain ⟨original,largest,d,rho,_,hLargest,_,_,_,_,_,_,_,_,hPay⟩:=
     W.z1373 v X Y iceId q b c xi ids ell t hW hX hY hXY
      h.true_water hiceY hpY hCleanX hCleanY hIce hq hxiL hmax rfl
      hbM hcM hbc (hall b hbM) (hall c hcM) hR hIns hSum
    exact ⟨largest,hLargest,hPay⟩
   ·obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(Q.pebbles v Y).card by change 0<Q.z2 v Y; omega)
    obtain ⟨largest,hLargest⟩:=z126 (Q.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    obtain ⟨hcq,hOld,hab,hpb,hbrk⟩:=W.z907 v h X Y a b c q iceId
     hX hXY ha hq hIce hpX hqr hsol hbr hbcr har
    have hMid:M.z127 v X ids ell b=M:=by
     simp only [z127,if_neg (show ¬ell< ids.idxOf b by
      change ¬ell<(z4 v W.live.toList).idxOf b; omega)]
    have hRnone:R=M:=by
     change (M.z127 v X ids ell b).z127 v X ids t c=M
     rw [hMid]
     simp only [z127,if_neg hLast]
    have hQnone:Q=M.z51 v X Y:=by
     change R.z51 v X Y=M.z51 v X Y
     rw [hRnone]
    have hbW:b∈W.live:=((W.z8 X b).mp
     (Finset.mem_filter.mp (show b∈W.pebbles v X by rw [hOld]; simp)).1).1
    have haq:a≠q:=by intro he; subst a; omega
    have hbq:b≠q:=by intro he; subst b; omega
    have hPay:=W.z1374 v X Y a b iceId q xi largest
     hW.1 hY hXY hCleanX hIce hq haL hbW hxiL hab haq hbq hmax
     (by simpa only [hcq] using! hsol) (by simpa only [hQnone] using! hLargest)
    exact ⟨largest,hLargest,by simpa only [hQnone] using! hPay⟩
  obtain ⟨largest,hLargest,hPay⟩:=hFunding
  have hCleanQY:1≤Q.z3 v Y:=by
   rw [(hphys Y hYQ).2.2.2.2.1]
   exact (h.z104 Y hY hpY.ge).trans (le_add_of_nonneg_right
    (z202 _ _ _ (hR.1.z43 X (hIns.z0 ▸ hP.z0 ▸ hX))))
  obtain ⟨hT,hef,hCleanT,hXiT,hXiRT,hIce,hLoc,hFY,hFB⟩:=
   Q.z955 v Y B xi largest (A.card-1) hQ hYQ hB hBY.symm hCleanQY hLargest hXiB hxiNew hNo hPay.le
  let T:=Q.z423 v Y B xi largest
  have hLargeP:largest∈Q.pebbles v Y:=(Q.z16 v Y largest).mpr ⟨hLargest.1,hLargest.2.1⟩
  have hE:=z902 W Q T v A.card Y q xi largest hqr.le hxir hLargeP hef.live hLoc hEarly
  have hYe:∃e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<A.card-1:=⟨xi,hXiT,hXiRT⟩
  exact hFinish T hef hT (hCore T hef hYe hE) ⟨b,c,Or.inr
   ⟨xi,B,largest,hxir,hXiB,hxiNew,hgoneA,hgoneB,hB2,hB3,hLargest,hPay,rfl⟩⟩
noncomputable def z393 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty) &&
    match W.z80 v with
    | none => false
    | some Y => decide (W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e)
theorem z1231 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z393 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z393,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty)∧W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e:=by
   simpa only [z393,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2.1,ht.2.2⟩
  rintro rfl; omega
theorem z39.z1465
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} (i:ι) (U:Finset (Fin m)) {k:ℕ} {γ:ℝ}
  (hk:0<k) (hW:W.z6 v) (h:W.z39 v k γ)
  (hc:W.z0.card=k) (hv:W.z7 v w i U)
  (htest:W.z393 v=true) :
  ∃ (G:z1 Id C) (u:Id→ ℝ) (n:ℕ) (a:Id) (X Y:C) (q iceId:Id),
   z79 W v G u n∧n≤(W.liveIce v).card∧
   G.z6 u∧G.StageTwoCriticalCore u k γ∧G.z7 u w i U∧
   G.live=W.live∧G.z0=W.z0∧G.z0.card=k∧
   G.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
   G.z5 u=W.z5 v∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   (z4 v W.live.toList)[0]?=some a∧
   W.z80 v=some Y∧G.z80 u=some Y∧
   X∈G.z0∧Y∈G.z0∧X≠Y∧
   a∈G.pebbles u X∧G.z2 u X=2∧iceId∈G.ice u X∧
   G.z2 u Y=4∧G.ice u Y=∅∧
   (z4 u G.live.toList).idxOf a=0∧
   z10 G.live.toList u 0≤(1/3:ℝ)∧
   q∈G.pebbles u Y∧(∀e∈G.pebbles u Y,u q≤u e)∧
   (∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e)∧
   k<(z4 u G.live.toList).idxOf q:=by
 classical
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY,hLate⟩:=
  W.z1231 v hk hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨iceId,hIce⟩:=hiceX
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hCount:∀Z,G.z2 u Z=W.z2 v Z:=fun Z => congrArg Finset.card (hGpebs Z)
 have hpGX:G.z2 u X=2:=(hCount X).trans hpX
 have hpGY:G.z2 u Y=4:=(hCount Y).trans hpY
 have hiGX:iceId∈G.ice u X:=(htrace.z377 X (by omega)).symm ▸ hIce
 have hiGY:=hNorm Y hGY (show 4≤G.z2 u Y by omega)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 have hLateG:∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e:=by
  intro e heG
  have he:e∈W.pebbles v Y:=(hGpebs Y) ▸ heG
  rw [htrace.z169 e ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2]
  simpa only [hc] using! hLate e he
 have hFirstG:G.z80 u=some Y:=by
  unfold z80
  simp only [hGc,hCount]
  exact hfirst
 obtain ⟨b0,hb0,q,hq,_,hbrq,hqmin,_,_⟩:=G.z333 u Y hG.1 (show 4≤G.z2 u Y by omega)
 refine ⟨G,u,n,a,X,Y,q,iceId,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGc ▸ hc,htrace.registry,hGp,hdec,
  fun e he => htrace.z118 e he,hlookup,hfirst,hFirstG,hGX,hGY,hXY,hGa,hpGX,hiGX,hpGY,hiGY,harG,hmaxG,hq,hqmin,hLateG,?_⟩
 exact (hLateG b0 hb0).trans_lt hbrq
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
theorem z39.z1466 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z393 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z605 v A.card Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨G,u,n,a,X,Y,q,iceId,hTrace,hNb,hG,hCore,hGv,hGl,hGc,hCardG,hRegG,hPebs,hDec,hFixed,
  hLookup,hFirst,hFirstG,hX,hY,hXY,ha,hpX,hiceX,hpY,hiceY,har,hMax,hq,hqMin,hAllLate,hqRank⟩:=
  h.z1465 W v i U (by omega) hW hc hv htest
 obtain ⟨Q,hRun,hQ,hQv,hQC,hCard,hReg,hLive,hP,hLists⟩:=
  hCore.z1468 G u X Y a q iceId ell t step hranks i hi hne hα ho hn
   hG hCardG hGv hX hY ha hq hpX hpY hiceX hiceY har hMax hqRank
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,q,iceId,hTrace,hNb,hLookup,hFirst,hFirstG,hpX,hiceX,hpY,hiceY,
  hq,hqMin,hAllLate,hqRank,hRun,hReg.trans hRegG,hLists⟩,
  hQ,hQv,hMode,hCard,?_,?_,hDec,hFixed⟩
 ·exact hLive.trans (hGl ▸ Finset.Subset.rfl)
 ·rwa [hPebs] at hP
theorem z15.z1259 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z393 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z605 v A.card Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
  z39.z1466 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI|hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,hRun⟩
theorem StageTwoCriticalCore.z1463
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v)
  (X Y:C) (a e q:Id) (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=4)
  (he:e∈W.ice v X) (hiceY:W.ice v Y=∅)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ))
  (hRetain:∃f∈W.pebbles v Y,f≠q∧(z4 v W.live.toList).idxOf f<k) :
  let M:=W.z73 v X Y e q
  W.z382 M v X Y e q∧M.StageTwoCriticalCore v k γ∧a∈M.solids X:=by
 classical
 let M:=W.z73 v X Y e q
 have hE:=h.z1003 W v hW X Y e q hX hY hq hpX hpY he hiceY hmax
 change W.z382 M v X Y e q at hE
 have hMl:=hE.live
 have hMc:=hE.z0
 have hMv:=hE.values
 have hMd:=hE.lists
 have hPX:=hE.anchorPebbles
 have hPY:=hE.sourcePebbles
 have hPO:=hE.outsidePebbles
 have hpMX:=hE.anchorCount
 have hpMY:=hE.sourceCountThree
 have hPCO:=hE.outsideCounts
 have hIX:=hE.anchorIce
 have hIY:=hE.sourceIce
 have hIO:=hE.outsideIce
 have hMO:=hE.outsideSolids
 have hFO:=hE.outsideFluid
 have hps:=hE.pebblesSolid
 have his:=hE.iceSolid
 have htw:=hE.trueWater
 have hcleanX:=h.two_clean X hX hpX
 have hcleanY:=h.z104 Y hY hpY.ge
 have hpc:(M.z5 v).card=(W.z5 v).card:=by simp only [z5,hMl]
 have hCore:M.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,hpc.symm ▸ h.pebbles_ge,?_,hps,his,htw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ
   by_cases hZX:Z=X
   ·subst Z; omega
   ·by_cases hZY:Z=Y
    ·subst Z; omega
    ·rw [hPCO Z hZX hZY]; exact h.min_two Z (hMc ▸ hZ)
  ·intro Z hZ
   by_cases hZX:Z=X
   ·subst Z; rw [hIX]; simp
   ·by_cases hZY:Z=Y
    ·subst Z; rw [hIY]; simp
    ·rw [hIO Z hZX hZY]; exact h.ice_unique Z (hMc ▸ hZ)
  ·intro Z hZ hp e he
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMl]
   exact h.two_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp) e ((hPO Z hZX hZY) ▸ he)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z
    have haM:a∈M.pebbles v X:=hPX ▸ Finset.mem_insert_of_mem ha
    exact ⟨a,haM,by rw [hMl,har]; have hh:=h.two_early X hX hpX a ha; omega⟩
   ·by_cases hZY:Z=Y
    ·subst Z
     obtain ⟨f,hf,hfq,hfr⟩:=hRetain
     exact ⟨f,hPY ▸ Finset.mem_erase.mpr ⟨hfq,hf⟩,by rw [hMl]; exact hfr⟩
    ·obtain ⟨f,hf,hfr⟩:=h.three_early Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
     exact ⟨f,(hPO Z hZX hZY).symm ▸ hf,by rw [hMl]; exact hfr⟩
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; omega
   have hZY:Z≠Y:=by rintro rfl; omega
   rw [hMv Z]
   exact h.two_clean Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hp
   by_cases hZY:Z=Y
   ·subst Z; rw [hMv Y]; exact hcleanY
   ·have hZX:Z≠X:=by rintro rfl; omega
    rw [hMv Z]
    exact h.z104 Z (hMc ▸ hZ) ((hPCO Z hZX hZY) ▸ hp)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   rw [hPCO Z hZX hZY]
   exact h.deficient_three Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMd Z (hMc ▸ hZ)]
   exact h.deficient_entry Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   rw [hMv Z]
   exact h.deficit_le Z (hMc ▸ hZ) (hMv Z ▸ hd)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; rw [hMv _] at hd; linarith
   have hZY:Z≠Y:=by rintro rfl; rw [hMv _] at hd; linarith
   have hp:=h.protection Z (hMc ▸ hZ) (hMv Z ▸ hd)
   unfold z20 at hp ⊢
   rw [hMO Z hZX hZY,hFO Z hZX hZY]
   exact hp
  ·simpa only [hMl] using! h.largest_lt
  ·simpa only [z151,hMl] using! h.frontier
 refine ⟨hE,hCore,?_⟩
 have haM:a∈M.pebbles v X:=hPX ▸ Finset.mem_insert_of_mem ha
 exact (Finset.mem_filter.mp haM).1
noncomputable def z437 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty) &&
    match W.z80 v with
    | none => false
    | some Y => decide (W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card)
theorem z1230 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z437 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z437,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty)∧W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card:=by
   simpa only [z437,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2.1,ht.2.2⟩
  rintro rfl; omega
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
theorem z39.z1464 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z437 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z604 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY,hEarly⟩:=
  W.z1230 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨e,he⟩:=hiceX
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hpGX:G.z2 u X=2:=(congrArg Finset.card (hGpebs X)).trans hpX
 have hpGY:G.z2 u Y=4:=(congrArg Finset.card (hGpebs Y)).trans hpY
 have hFirstG:G.z80 u=some Y:=by
  have hCounts:∀Z,G.z2 u Z=W.z2 v Z:=fun Z => congrArg Finset.card (hGpebs Z)
  unfold z80
  simp only [hGc,hCounts]
  exact hfirst
 have heG:e∈G.ice u X:=(htrace.z377 X (by omega)).symm ▸ he
 have hiGY:=hNorm Y hGY (show 4≤G.z2 u Y by omega)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨b0,hb0,q,hq,hbq,hbrq,hqmin,_,_⟩:=G.z333 u Y hG.1 hpGY.ge
 have hRetain:∃f∈G.pebbles u Y,f≠q∧(z4 u G.live.toList).idxOf f<A.card:=by
  obtain ⟨f,hf,hr⟩:=hEarly
  have hfG:f∈G.pebbles u Y:=(hGpebs Y).symm ▸ hf
  have hrG:(z4 u G.live.toList).idxOf f<A.card:=by
   rw [htrace.z169 f ((W.z8 Y f).mp (Finset.mem_filter.mp hf).1).1 (Finset.mem_filter.mp hf).2]
   rwa [hc] at hr
  by_cases hfq:f=q
  ·subst f; exact ⟨b0,hb0,hbq,hbrq.trans hrG⟩
  ·exact ⟨f,hfG,hfq,hrG⟩
 let M:=G.z73 u X Y e q
 obtain ⟨hE,hMcore,haM⟩:=hCore.z1463 G u hG X Y a e q hGX hGY
  hGa hq hpGX hpGY heG hiGY harG hmaxG hRetain
 change G.z382 M u X Y e q at hE
 have hMvalid:M.z7 u w i U:=by simpa only [z7,hE.live] using! hGv
 have hMcard:M.z0.card=A.card:=by rw [hE.z0,hGc,hc]
 have harM:(z4 u M.live.toList).idxOf a=0:=by rw [hE.live]; exact harG
 have hmaxM:z10 M.live.toList u 0≤(1/3:ℝ):=by rw [hE.live]; exact hmaxG
 obtain ⟨b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hMcore.z673 M u X Y a ell t step hranks i hi hne hα ho hn hE.wellFormed hMcard hMvalid
   (hE.z0.symm ▸ hGX) (hE.z0.symm ▸ hGY) hXY hE.anchorCount hE.anchorIce haM harM hmaxM
 let Q:=M.z84 u X Y (z4 u M.live.toList) ell t b c
 have hReg:Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u):=hR.trans (hE.registry.trans htrace.registry)
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,e,q,b,c,htrace,hnb,hlookup,hfirst,hFirstG,hpGX,heG,hpGY,hiGY,hq,hqmin,
  hE.sourceCountThree,hE.sourceIce,hE.anchorFluid,hE.sourceFluid,rfl,hReg,fun Z hZ => (hphys Z hZ).2⟩,
  hQ,hQv,hMode,hCard,?_,?_,hdec,fun e he => htrace.z118 e he⟩
 ·rw [hL,hE.live,hGl]; exact Finset.sdiff_subset
 ·have hpMG:M.z5 u=G.z5 u:=by simp only [z5,hE.live]
  rwa [hpMG,hGp] at hP
theorem z15.z1258 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z437 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z604 v Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
  z39.z1464 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI|hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,hRun⟩
noncomputable def z436 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty) &&
    match W.z80 v with
    | none => false
    | some Y => decide (5≤ W.z2 v Y)
theorem z1229 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z436 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧5≤ W.z2 v Y:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z436,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty)∧5≤ W.z2 v Y:=by
   simpa only [z436,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2⟩
  rintro rfl; omega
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
theorem z39.z1461 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z436 v=true) :
  ∃(Q:z1 Id C)(u:Id→ ℝ),W.z603 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY⟩:=
  W.z1229 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨e,he⟩:=hiceX
 obtain ⟨G,g,n,htr,hnb,hG,hCore,hGv,hGl,hGc,hGp,hGP,_,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles g X:=(hGp X).symm ▸ ha
 have hpGX:G.z2 g X=2:=(congrArg Finset.card (hGp X)).trans hpX
 have hpGY:5≤G.z2 g Y:=by unfold z2; rw [hGp Y]; exact hpY
 have heG:e∈G.ice g X:=(htr.z377 X (by omega)).symm ▸ he
 have hiGY:=hNorm Y hGY (show 4≤G.z2 g Y by omega)
 have harG:(z4 g G.live.toList).idxOf a=0:=
  (htr.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList g 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 g a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htr.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨_,_,q,hq,_,_,hqmin,_,_⟩:=G.z333 g Y hG.1 (show 4≤G.z2 g Y by omega)
 let M:=G.z73 g X Y e q
 obtain ⟨hM,hMcore,hMl,hMc,hMr,_,_,hpMX,hpMY,hiMX,haM,hFX,hFY⟩:=
  hCore.z1460 G g hG X Y a e q hGX hGY hXY hGa hq hpGX hpGY heG hiGY harG hmaxG
 change M.live=G.live at hMl
 have hMv:M.z7 g w i U:=by simpa only [z7,hMl] using! hGv
 obtain ⟨N,u,n',htr',hnb',hN,hNcore,hNv,hNl,hNc,hNp,hNP,_,hdec',_⟩:=
  hMcore.z225 M g hM w i U hMv
 have haML:a∈M.live:=((M.z8 X a).mp haM).1
 have hpaG:=(Finset.mem_filter.mp hGa).2
 have haMP:a∈M.pebbles g X:=Finset.mem_filter.mpr ⟨haM,hpaG⟩
 have haNP:a∈N.pebbles u X:=(hNp X).symm ▸ haMP
 have harN:(z4 u N.live.toList).idxOf a=0:=by
  rw [htr'.z169 a haML hpaG,hMl]
  exact harG
 have hpNX:N.z2 u X=3:=(congrArg Finset.card (hNp X)).trans hpMX
 have hiNX:N.ice u X=∅:=(htr'.z377 X (by change M.z2 g X=3 at hpMX; omega)).trans hiMX
 have hNcard:N.z0.card=A.card:=by rw [hNc,hMc,hGc,hc]
 have hmaxN:z10 N.live.toList u 0≤(1/3:ℝ):=by
  rw [←harN,N.z60 u a ((N.z8 X a).mp (Finset.mem_filter.mp haNP).1).1,
   htr'.z118 a hpaG]
  have hh:=G.z60 g a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1
  rw [harG] at hh
  exact hh ▸ hmaxG
 obtain ⟨b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hNcore.z673 N u X Y a ell t step hranks i hi hne hα ho hn hN hNcard hNv
   (hNc.symm ▸ (hMc.symm ▸ hGX)) (hNc.symm ▸ (hMc.symm ▸ hGY)) hXY hpNX hiNX
   (Finset.mem_filter.mp haNP).1 harN hmaxN
 let Q:=N.z84 u X Y (z4 u N.live.toList) ell t b c
 have hReg:Q.registry=(W.registry ∪ (W.liveIce v\G.liveIce g)) ∪ (M.liveIce g\N.liveIce u):=by
  rw [hR,htr'.registry,hMr,htr.registry]
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hiQ:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hiQ⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨heq,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hiQ
   exact Or.inr (heq ▸ hD)
 refine ⟨Q,u,⟨G,g,n,a,X,Y,e,q,N,n',b,c,htr,hnb,hlookup,hfirst,hpGX,heG,hpGY,hiGY,hq,hqmin,
  htr',hnb',hFX,hFY,rfl,hReg,fun Z hZ => (hphys Z hZ).2⟩,hQ,hQv,hMode,hCard,?_,?_,fun e => (hdec' e).trans (hdec e),?_⟩
 ·rw [hL,hNl,hMl,hGl]; exact Finset.sdiff_subset
 ·have hpMG:M.z5 g=G.z5 g:=by simp only [z5,hMl]
  rwa [hNP,hpMG,hGP] at hP
 ·intro f hf
  have hg:=htr.z118 f hf
  exact (htr'.z118 f (by simpa only [IsPebble,hg] using! hf)).trans hg
theorem z15.z1257 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z436 v=true) :
  step.chosen=i∨∃(Q:z1 Id C)(u:Id→ ℝ)(mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z603 v Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z1461 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI | hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
noncomputable def z488 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty)
theorem z1236 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z488 v= true) :
  ∃ a X,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ):=by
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
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2∧(W.ice v X).Nonempty:=by
  simpa only [z488,show (z4 v W.live.toList)[0]?= some a from ha,hX,decide_eq_true_eq] using! ht
 exact ⟨a,X,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hg.2.1,hg.2.2,har,hg.1⟩
theorem StageTwoCriticalCore.z1474
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (hk:0<k) (hW:W.z28 v) (h:W.StageTwoCriticalCore v k γ)
  (hc:W.z0.card=k) (htest:W.z488 v=true) :
  W.z436 v=true∨W.z437 v=true∨
   W.z393 v=true:=by
 classical
 obtain ⟨a,X,hlookup,ha,hX,hpX,hiceX,har,hsmall⟩:=
  W.z1236 v hk hW h htest
 have haLoc:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).2
 obtain ⟨Y0,hY0,_,hpY0,_⟩:=W.z839 v k hW h.z33 hc
  (by have hh:=h.pebbles_ge; omega) h.min_two h.two_early h.three_early X hX hpX
 cases hFirst:W.z80 v with
 | none =>
  have hNo:∀Z∈W.z0,¬4≤W.z2 v Z:=by
   simpa only [z80,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq] using! hFirst
  exact (hNo Y0 hY0 hpY0).elim
 | some Y =>
  have hh:=List.find?_eq_some_iff_append.mp hFirst
  have hpY:4≤W.z2 v Y:=of_decide_eq_true hh.1
  by_cases hp5:5≤W.z2 v Y
  ·left
   simp only [z436,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
   exact ⟨⟨hsmall,hpX,hiceX⟩,hp5⟩
  ·have hp4:W.z2 v Y=4:=by omega
   by_cases hEarly:∃e∈W.pebbles v Y,(z4 v W.live.toList).idxOf e<W.z0.card
   ·right; left
    simp only [z437,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hsmall,hpX,hiceX⟩,hp4,hEarly⟩
   ·right; right
    simp only [z393,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hsmall,hpX,hiceX⟩,hp4,?_⟩
    intro e he
    exact Nat.le_of_not_gt (fun hh => hEarly ⟨e,he,hh⟩)
theorem z15.z1262 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z488 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   (W.z603 v Q u ell t∨W.z604 v Q u ell t∨
    W.z605 v A.card Q u ell t):=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hI:W.z39 v A.card γ:=h
 rcases hI.toStageTwoCriticalCore.z1474 W v (by omega) hW.1 hc htest with hFive|hEarly|hLate
 ·rcases h.z1257 W v step ell t hranks i hi hα ho hn hW hc hv hFive with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inl hRun⟩
 ·rcases h.z1258 W v step ell t hranks i hi hα ho hn hW hc hv hEarly with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inl hRun)⟩
 ·rcases h.z1259 W v step ell t hranks i hi hα ho hn hW hc hv hLate with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inr hRun)⟩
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
theorem StageTwoCriticalCore.z1456 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a q:Id) (ell t:ℕ) {γ:ℝ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hcard:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hY:Y∈W.z0)
  (ha:a∈W.pebbles v X) (hq:q∈W.pebbles v Y)
  (hpX:W.z2 v X=2) (hpY:W.z2 v Y=4)
  (hiceX:W.ice v X=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ))
  (hqr:A.card<(z4 v W.live.toList).idxOf q) :
  ∃T:z1 Id C,W.z599 v A.card X Y a q ell t T∧
   T.z6 v∧T.z7 v w i nextU∧T.StageTwoCriticalCore v nextA.card γ∧
   T.z0.card=nextA.card∧T.registry=W.registry∧T.live⊆W.live∧
   (T.z5 v).card+3=(W.z5 v).card∧
   (∀Z∈T.z0,T.deficits Z=z34 (W.deficits Z) (T.z3 v Z)):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 have hnext:nextA.card=A.card-1:=by have hh:=step.z46; omega
 have hXY:X≠Y:=by rintro rfl; omega
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 have htt:A.card<t:=by rw [ht]; have hh:=le_max_right (ell+1) (2*A.card); omega
 obtain ⟨b,c,hP,hsol,hbr,hbcr,hR,hIns,hs,hbl,hcl,hbp,hcp,hbr',hcr',hbpos,hbcpos,hRF,hSkel,hSkel',
  hQ,hQv,hQl,hQr,hQc,hQcard,hDrop,hWater,hphys,hEarly⟩:=
  h.z1458 W v X Y a q ell t step hranks i hi hne hα ho hn hW hcard hv
   hX hY ha hq hpX hpY.ge hiceX har hmax
 let M:=W.z120 v X q
 let ids:=z4 v W.live.toList
 let R:=M.z74 v X ids ell t b c
 let Q:=M.z84 v X Y ids ell t b c
 let D:Finset Id:={a,z50 ids ell b,z50 ids t c}
 have hYQ:Y∈Q.z0:=by rw [hQc]; exact Finset.mem_erase.mpr ⟨hXY.symm,hY⟩
 have haL:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1
 have hCounts:∀Z∈Q.z0,Q.z2 v Z=M.z2 v Z:=fun Z hZ => (hphys Z hZ).2.1
 have hCore:∀T:z1 Id C,Q.z55 T v Y→
   (∃e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<A.card-1)→
   (∀Z∈Q.z0,Z≠Y→ ∀e∈W.pebbles v Z,(z4 v W.live.toList).idxOf e<A.card→
    e∈T.pebbles v Z∧(z4 v T.live.toList).idxOf e<A.card-1)→
   T.StageTwoCriticalCore v nextA.card γ:=by
  intro T hef hYe hE
  rw [hnext]
  exact h.z1455 W M R Q T v hW hk X Y a q D hX hY hpY haL (by simp [D]) har
   hP hR hIns hQ hQl hQr hQc hDrop hphys hef hYe hE
 have hFinish:∀T:z1 Id C,Q.z55 T v Y→
   T.z6 v→ T.StageTwoCriticalCore v nextA.card γ→
   W.z599 v A.card X Y a q ell t T→
   ∃T:z1 Id C,W.z599 v A.card X Y a q ell t T∧
    T.z6 v∧T.z7 v w i nextU∧T.StageTwoCriticalCore v nextA.card γ∧
    T.z0.card=nextA.card∧T.registry=W.registry∧T.live⊆W.live∧
    (T.z5 v).card+3=(W.z5 v).card∧
    (∀Z∈T.z0,T.deficits Z=z34 (W.deficits Z) (T.z3 v Z)):=by
  intro T hef hT hTC hRun
  refine ⟨T,hRun,hT,?_,hTC,?_,hef.registry.trans hQr,?_,?_,?_⟩
  ·simpa only [z7,hef.live] using! hQv
  ·rw [hef.z0]; exact hQcard
  ·rw [hef.live,hQl]; exact Finset.sdiff_subset
  ·simpa only [z5,hef.live] using! hDrop
  ·intro Z hZ
   have hZQ:Z∈Q.z0:=hef.z0 ▸ hZ
   rw [hef.lists Z hZQ,hef.values Z]
   have hvZ:=(hphys Z hZQ).2.2.2.2.1
   have hdZ:=(hphys Z hZQ).2.2.2.2.2.1
   rwa [←hvZ] at hdZ
 by_cases hReady:∃e∈Q.pebbles v Y,(z4 v Q.live.toList).idxOf e<A.card-1
 ·have hE:=z904 W Q v A.card Y q hqr.le hEarly
  exact hFinish Q (.refl Q v Y) hQ (hCore Q (.refl Q v Y) hReady hE) ⟨b,c,Or.inl ⟨rfl,hReady⟩⟩
 ·have hNo:∀e∈Q.pebbles v Y,A.card-1≤(z4 v Q.live.toList).idxOf e:=by
   intro e he
   exact le_of_not_gt (fun hh => hReady ⟨e,he,hh⟩)
  obtain ⟨xi,hxiL,hxip,hxir,hxiQ,hxiLoc,hxiNew,hgoneA,hgoneB,hHost⟩:=
   W.z1242 v h hk X Y a b c q ell t hX hXY ha hq hpX hqr har hell htt
    hP hsol hbr hbcr hs hQc hCounts
  change (z4 v Q.live.toList).idxOf xi<A.card-1 at hxiNew
  have hQsubset:Q.live⊆W.live:=hQl ▸ Finset.sdiff_subset
  have hPS:Q.z56 v:=W.z88 Q (IsPebble v) hQsubset hQr h.z33
  obtain ⟨B,hLocB⟩:=hPS xi hxiQ hxip
  have hB:B∈Q.z0:=hQ.1.location_mem xi hxiQ B hLocB
  have hXiB:xi∈Q.pebbles v B:=(Q.z16 v B xi).mpr ⟨(Q.z8 B xi).mpr ⟨hxiQ,hLocB⟩,hxip⟩
  have hBY:B≠Y:=by intro he; subst B; have hh:=hNo xi hXiB; omega
  obtain ⟨hB2,hB3⟩:=hHost B hB hBY hXiB
  have hpQY:Q.z2 v Y=3:=by
   rw [hCounts Y hYQ]
   have hh:M.z2 v Y+1=W.z2 v Y:=hP.sourceCount
   omega
  obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(Q.pebbles v Y).card by change 0<Q.z2 v Y; omega)
  obtain ⟨largest,hLargest⟩:=z126 (Q.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  have hPay:=W.z1372 v X Y q xi largest b c ids ell t hW.1 hX hY hXY hq hxiL hmax hP hR hIns hLargest
  have hCleanQY:1≤Q.z3 v Y:=by
   rw [(hphys Y hYQ).2.2.2.2.1]
   exact (h.z104 Y hY hpY.ge).trans (le_add_of_nonneg_right
    (z202 _ _ _ (hR.1.z43 X (hIns.z0 ▸ hP.z0 ▸ hX))))
  obtain ⟨hT,hef,hCleanT,hXiT,hXiRT,hIce,hLoc,hFY,hFB⟩:=
   Q.z955 v Y B xi largest (A.card-1) hQ hYQ hB hBY.symm hCleanQY hLargest hXiB hxiNew hNo hPay.2.le
  let T:=Q.z423 v Y B xi largest
  have hLargeP:largest∈Q.pebbles v Y:=(Q.z16 v Y largest).mpr ⟨hLargest.1,hLargest.2.1⟩
  have hE:=z902 W Q T v A.card Y q xi largest hqr.le hxir hLargeP hef.live hLoc hEarly
  have hYe:∃e∈T.pebbles v Y,(z4 v T.live.toList).idxOf e<A.card-1:=⟨xi,hXiT,hXiRT⟩
  exact hFinish T hef hT (hCore T hef hYe hE) ⟨b,c,Or.inr
   ⟨xi,B,largest,hxir,hXiB,hxiNew,hgoneA,hgoneB,hB2,hB3,hLargest,hPay.2,rfl⟩⟩
noncomputable def z329 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅) &&
    match W.z80 v with
    | none => false
    | some Y => decide (W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e)
theorem z1228 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z329 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧W.ice v X=∅∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z329,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅)∧W.z2 v Y=4∧∀e∈W.pebbles v Y,
     W.z0.card≤(z4 v W.live.toList).idxOf e:=by
   simpa only [z329,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2.1,ht.2.2⟩
  rintro rfl; omega
theorem StageTwoCriticalCore.z783
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} (i:ι) (U:Finset (Fin m)) {k:ℕ} {γ:ℝ}
  (hk:0<k) (hW:W.z6 v) (h:W.StageTwoCriticalCore v k γ)
  (hc:W.z0.card=k) (hv:W.z7 v w i U)
  (htest:W.z329 v=true) :
  ∃ (G:z1 Id C) (u:Id→ ℝ) (n:ℕ) (a:Id) (X Y:C) (q:Id),
   z79 W v G u n∧n≤(W.liveIce v).card∧
   G.z6 u∧G.StageTwoCriticalCore u k γ∧G.z7 u w i U∧
   G.live=W.live∧G.z0=W.z0∧G.z0.card=k∧
   G.registry=W.registry ∪ (W.liveIce v \ G.liveIce u)∧
   G.z5 u=W.z5 v∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   (z4 v W.live.toList)[0]?=some a∧
   W.z80 v=some Y∧G.z80 u=some Y∧
   X∈G.z0∧Y∈G.z0∧X≠Y∧
   a∈G.pebbles u X∧G.z2 u X=2∧G.ice u X=∅∧
   G.z2 u Y=4∧G.ice u Y=∅∧
   (z4 u G.live.toList).idxOf a=0∧
   z10 G.live.toList u 0≤(1/3:ℝ)∧
   q∈G.pebbles u Y∧(∀e∈G.pebbles u Y,u q≤u e)∧
   (∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e)∧
   k<(z4 u G.live.toList).idxOf q:=by
 classical
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY,hLate⟩:=
  W.z1228 v hk hW.1 h htest
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,hNorm⟩:=
  h.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hCount:∀Z,G.z2 u Z=W.z2 v Z:=fun Z => congrArg Finset.card (hGpebs Z)
 have hpGX:G.z2 u X=2:=(hCount X).trans hpX
 have hpGY:G.z2 u Y=4:=(hCount Y).trans hpY
 have hiGX:G.ice u X=∅:=Finset.subset_empty.mp (hiceX ▸ htrace.z648 X)
 have hiGY:=hNorm Y hGY (show 4≤G.z2 u Y by omega)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 have hLateG:∀e∈G.pebbles u Y,k≤(z4 u G.live.toList).idxOf e:=by
  intro e heG
  have he:e∈W.pebbles v Y:=(hGpebs Y) ▸ heG
  rw [htrace.z169 e ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2]
  simpa only [hc] using! hLate e he
 have hFirstG:G.z80 u=some Y:=by
  unfold z80
  simp only [hGc,hCount]
  exact hfirst
 obtain ⟨b0,hb0,q,hq,_,hbrq,hqmin,_,_⟩:=G.z333 u Y hG.1 (show 4≤G.z2 u Y by omega)
 refine ⟨G,u,n,a,X,Y,q,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGc ▸ hc,htrace.registry,hGp,hdec,
  fun e he => htrace.z118 e he,hlookup,hfirst,hFirstG,hGX,hGY,hXY,hGa,hpGX,hiGX,hpGY,hiGY,harG,hmaxG,hq,hqmin,hLateG,?_⟩
 exact (hLateG b0 hb0).trans_lt hbrq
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
theorem StageTwoCriticalCore.z659 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z329 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z473 v A.card Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨G,u,n,a,X,Y,q,hTrace,hNb,hG,hCore,hGv,hGl,hGc,hCardG,hRegG,hPebs,hDec,hFixed,
  hLookup,hFirst,hFirstG,hX,hY,hXY,ha,hpX,hiceX,hpY,hiceY,har,hMax,hq,hqMin,hAllLate,hqRank⟩:=
  h.z783 W v i U (by omega) hW hc hv htest
 obtain ⟨Q,hRun,hQ,hQv,hQC,hCard,hReg,hLive,hP,hLists⟩:=
  hCore.z1456 G u X Y a q ell t step hranks i hi hne hα ho hn
   hG hCardG hGv hX hY ha hq hpX hpY hiceX har hMax hqRank
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,q,hTrace,hNb,hLookup,hFirst,hFirstG,hpX,hiceX,hpY,hiceY,
  hq,hqMin,hAllLate,hqRank,hRun,hReg.trans hRegG,hLists⟩,
  hQ,hQv,hMode,hCard,?_,?_,hDec,hFixed⟩
 ·exact hLive.trans (hGl ▸ Finset.Subset.rfl)
 ·rwa [hPebs] at hP
theorem z39.z659 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z329 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z473 v A.card Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 exact StageTwoCriticalCore.z659 W v step ell t hranks i hi hne hα ho hn hW h.toStageTwoCriticalCore hc hv htest
theorem z15.z1256 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z329 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z473 v A.card Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
  z39.z659 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI|hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,hRun⟩
noncomputable def z392 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅) &&
    match W.z80 v with
    | none => false
    | some Y => decide (W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card)
theorem z1227 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z392 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧W.ice v X=∅∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z392,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅)∧W.z2 v Y=4∧∃e∈W.pebbles v Y,
     (z4 v W.live.toList).idxOf e<W.z0.card:=by
   simpa only [z392,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2.1,ht.2.2⟩
  rintro rfl; omega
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
theorem StageTwoCriticalCore.z658 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z392 v= true) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z472 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e):=by
 classical
 have hk:1 < A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY,hEarly⟩:=
  W.z1227 v (by omega) hW.1 h htest
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,hNorm⟩:=
  h.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hpGX:G.z2 u X=2:=(congrArg Finset.card (hGpebs X)).trans hpX
 have hpGY:G.z2 u Y=4:=by
  unfold z2
  rw [hGpebs Y]
  exact hpY
 have hiGX:G.ice u X=∅:=Finset.subset_empty.mp (hiceX ▸ htrace.z648 X)
 have hiGY:=hNorm Y hGY (show 4≤ G.z2 u Y by omega)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨b0,hb0,q,hq,hbq,hbrq,hqmin,_,_⟩:=G.z333 u Y hG.1 (show 4≤ G.z2 u Y by omega)
 have hRetain:∃e∈G.pebbles u Y,e≠q∧(z4 u G.live.toList).idxOf e<A.card:=by
  obtain ⟨e,he,hr⟩:=hEarly
  have heG:e∈G.pebbles u Y:=(hGpebs Y).symm ▸ he
  have hrG:(z4 u G.live.toList).idxOf e<A.card:=by
   rw [htrace.z169 e ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2]
   rwa [hc] at hr
  by_cases heq:e=q
  ·subst e
   exact ⟨b0,hb0,hbq,hbrq.trans hrG⟩
  ·exact ⟨e,heG,heq,hrG⟩
 let M:=G.z120 u X q
 obtain ⟨hM,hMcore,hMl,hMc,hMr,hMv,hMd,hpMX,hpMY,hiMX,haM,hFX,hFY⟩:=
  hCore.z1002 G u hG X Y a q hGX hGY hXY hGa hq hpGX (by omega)
   (fun _ => hRetain) hiGX harG hmaxG
 change M.live= G.live at hMl
 have hMvld:M.z7 u w i U:=by simpa only [z7,hMl] using! hGv
 have hMcard:M.z0.card= A.card:=by rw [hMc,hGc,hc]
 have harM:(z4 u M.live.toList).idxOf a=0:=by rw [hMl]; exact harG
 have hmaxM:z10 M.live.toList u 0≤(1/3:ℝ):=by rw [hMl]; exact hmaxG
 obtain ⟨b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hMcore.z673 M u X Y a ell t step hranks i hi hne hα ho hn hM hMcard hMvld
   (hMc.symm ▸ hGX) (hMc.symm ▸ hGY) hXY hpMX hiMX haM harM hmaxM
 let ids:=z4 u M.live.toList
 let Q:=M.z84 u X Y ids ell t b c
 have hReg:Q.registry= W.registry ∪ (W.liveIce v \ G.liveIce u):=hR.trans (hMr.trans htrace.registry)
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0 < nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,q,b,c,htrace,hnb,hlookup,hfirst,hpGX,hiGX,hpGY,hiGY,hq,hqmin,
  rfl,hFX,hFY,hReg,fun Z hZ => (hphys Z hZ).2⟩,hQ,hQv,hMode,hCard,?_,?_,hdec,
  fun e he => htrace.z118 e he⟩
 ·rw [hL,hMl,hGl]; exact Finset.sdiff_subset
 ·have hpMG:M.z5 u= G.z5 u:=by simp only [z5,hMl]
  rwa [hpMG,hGp] at hP
theorem z39.z658 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z392 v= true) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z472 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e):=by
 exact StageTwoCriticalCore.z658 W v step ell t hranks i hi hne hα ho hn hW h.toStageTwoCriticalCore hc hv htest
theorem z15.z1255 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z392 v= true) :
  step.chosen= i∨∃ (Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e)∧W.z472 v Q u ell t:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z658 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI | hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
noncomputable def z391 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅) &&
    match W.z80 v with
    | none => false
    | some Y => decide (5≤ W.z2 v Y)
theorem z1226 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (htest:W.z391 v= true) :
  ∃ a X Y,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧W.ice v X=∅∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   W.z80 v= some Y∧Y∈W.z0∧X≠Y∧5≤ W.z2 v Y:=by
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
 cases hfirst:W.z80 v with
 | none => simp only [z391,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,Bool.and_false,Bool.false_eq_true] at htest
 | some Y =>
  have ht:(v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅)∧5≤ W.z2 v Y:=by
   simpa only [z391,show (z4 v W.live.toList)[0]?= some a from ha,hX,hfirst,
    Bool.and_eq_true,decide_eq_true_eq] using htest
  have hY:Y∈W.z0:=Finset.mem_toList.mp (List.mem_of_find?_eq_some hfirst)
  refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
   hW.location_mem a haL X hX,ht.1.2.1,ht.1.2.2,har,ht.1.1,rfl,hY,?_,ht.2⟩
  rintro rfl; omega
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
theorem StageTwoCriticalCore.z657 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z391 v= true) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z471 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e):=by
 classical
 have hk:1 < A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiceX,har,hsmall,hfirst,hY,hXY,hpY⟩:=
  W.z1226 v (by omega) hW.1 h htest
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,hNorm⟩:=
  h.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hpGX:G.z2 u X=2:=(congrArg Finset.card (hGpebs X)).trans hpX
 have hpGY:5≤ G.z2 u Y:=by
  unfold z2
  rw [hGpebs Y]
  exact hpY
 have hiGX:G.ice u X=∅:=Finset.subset_empty.mp (hiceX ▸ htrace.z648 X)
 have hiGY:=hNorm Y hGY (show 4≤ G.z2 u Y by omega)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨_,_,q,hq,_,_,hqmin,_,_⟩:=G.z333 u Y hG.1 (show 4≤ G.z2 u Y by omega)
 let M:=G.z120 u X q
 obtain ⟨hM,hMcore,hMl,hMc,hMr,hMv,hMd,hpMX,hpMY,hiMX,haM,hFX,hFY⟩:=
  hCore.z1453 G u hG X Y a q hGX hGY hXY hGa hq hpGX hpGY hiGX harG hmaxG
 change M.live= G.live at hMl
 have hMvld:M.z7 u w i U:=by simpa only [z7,hMl] using! hGv
 have hMcard:M.z0.card= A.card:=by rw [hMc,hGc,hc]
 have harM:(z4 u M.live.toList).idxOf a=0:=by rw [hMl]; exact harG
 have hmaxM:z10 M.live.toList u 0≤(1/3:ℝ):=by rw [hMl]; exact hmaxG
 obtain ⟨b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hMcore.z673 M u X Y a ell t step hranks i hi hne hα ho hn hM hMcard hMvld
   (hMc.symm ▸ hGX) (hMc.symm ▸ hGY) hXY hpMX hiMX haM harM hmaxM
 let ids:=z4 u M.live.toList
 let Q:=M.z84 u X Y ids ell t b c
 have hReg:Q.registry= W.registry ∪ (W.liveIce v \ G.liveIce u):=hR.trans (hMr.trans htrace.registry)
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0 < nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,q,b,c,htrace,hnb,hlookup,hfirst,hpGX,hiGX,hpGY,hiGY,hq,hqmin,
  rfl,hFX,hFY,hReg,fun Z hZ => (hphys Z hZ).2⟩,hQ,hQv,hMode,hCard,?_,?_,hdec,
  fun e he => htrace.z118 e he⟩
 ·rw [hL,hMl,hGl]; exact Finset.sdiff_subset
 ·have hpMG:M.z5 u= G.z5 u:=by simp only [z5,hMl]
  rwa [hpMG,hGp] at hP
theorem z39.z657 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z391 v= true) :
  ∃ (Q:z1 Id C) (u:Id→ ℝ),W.z471 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e):=by
 exact StageTwoCriticalCore.z657 W v step ell t hranks i hi hne hα ho hn hW h.toStageTwoCriticalCore hc hv htest
theorem z15.z1254 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z391 v= true) :
  step.chosen= i∨∃ (Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card= nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀ e,u e≤ v e)∧(∀ e,IsPebble v e→ u e= v e)∧W.z471 v Q u ell t:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z657 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI | hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
noncomputable def z358 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅)
theorem z1235 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z358 v= true) :
  ∃ a X,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧W.ice v X=∅∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ):=by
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
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2∧W.ice v X=∅:=by
  simpa only [z358,show (z4 v W.live.toList)[0]?= some a from ha,hX,decide_eq_true_eq] using! ht
 exact ⟨a,X,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hg.2.1,hg.2.2,har,hg.1⟩
theorem StageTwoCriticalCore.z1004
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (hk:0<k) (hW:W.z28 v) (h:W.StageTwoCriticalCore v k γ)
  (hc:W.z0.card=k) (htest:W.z358 v=true) :
  W.z391 v=true∨W.z392 v=true∨
   W.z329 v=true:=by
 classical
 obtain ⟨a,X,hlookup,ha,hX,hpX,hiceX,har,hsmall⟩:=
  W.z1235 v hk hW h htest
 have haLoc:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).2
 obtain ⟨Y0,hY0,_,hpY0,_⟩:=W.z839 v k hW h.z33 hc
  (by have hh:=h.pebbles_ge; omega) h.min_two h.two_early h.three_early X hX hpX
 cases hFirst:W.z80 v with
 | none =>
  have hNo:∀Z∈W.z0,¬4≤W.z2 v Z:=by
   simpa only [z80,List.find?_eq_none,Finset.mem_toList,decide_eq_true_eq] using! hFirst
  exact (hNo Y0 hY0 hpY0).elim
 | some Y =>
  have hh:=List.find?_eq_some_iff_append.mp hFirst
  have hpY:4≤W.z2 v Y:=of_decide_eq_true hh.1
  by_cases hp5:5≤W.z2 v Y
  ·left
   simp only [z391,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
   exact ⟨⟨hsmall,hpX,hiceX⟩,hp5⟩
  ·have hp4:W.z2 v Y=4:=by omega
   by_cases hEarly:∃e∈W.pebbles v Y,(z4 v W.live.toList).idxOf e<W.z0.card
   ·right; left
    simp only [z392,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hsmall,hpX,hiceX⟩,hp4,hEarly⟩
   ·right; right
    simp only [z329,hlookup,haLoc,hFirst,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hsmall,hpX,hiceX⟩,hp4,?_⟩
    intro e he
    exact Nat.le_of_not_gt (fun hh => hEarly ⟨e,he,hh⟩)
theorem z15.z1263 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z358 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   (W.z471 v Q u ell t∨W.z472 v Q u ell t∨
    W.z473 v A.card Q u ell t):=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hI:W.z39 v A.card γ:=h
 rcases hI.toStageTwoCriticalCore.z1004 W v (by omega) hW.1 hc htest with hFive|hEarly|hLate
 ·rcases h.z1254 W v step ell t hranks i hi hα ho hn hW hc hv hFive with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inl hRun⟩
 ·rcases h.z1255 W v step ell t hranks i hi hα ho hn hW hc hv hEarly with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inl hRun)⟩
 ·rcases h.z1256 W v step ell t hranks i hi hα ho hn hW hc hv hLate with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inr hRun)⟩
noncomputable def z546 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=2)
theorem z1237 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z546 v= true) :
  ∃ a X,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=2∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ):=by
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
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=2:=by
  simpa only [z546,show (z4 v W.live.toList)[0]?= some a from ha,hX,decide_eq_true_eq] using! ht
 exact ⟨a,X,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hg.2,har,hg.1⟩
theorem z626 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ha:a∈W.pebbles v X)
  (har:(z4 v W.live.toList).idxOf a=0) (hpX:W.z2 v X=2)
  (hLow:v a≤(1/3:ℝ)):W.z546 v=true:=by
 classical
 have haS:=(Finset.mem_filter.mp ha).1
 obtain ⟨haL,haLoc⟩:=(W.z8 X a).mp haS
 have hLookup:(z4 v W.live.toList)[0]?=some a:=by
  have hh:=List.getElem?_idxOf (show a∈z4 v W.live.toList by simp [haL])
  simpa only [har] using! hh
 simp only [z546,hLookup,haLoc,decide_eq_true_eq]
 exact ⟨hLow,hpX⟩
def z533 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 (W.z471 v Q u ell t∨W.z472 v Q u ell t∨
  W.z473 v k Q u ell t)∨
 (W.z603 v Q u ell t∨W.z604 v Q u ell t∨
  W.z605 v k Q u ell t)
theorem z15.z629 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z546 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z533 v A.card Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hI:W.z39 v A.card γ:=h
 obtain ⟨a,X,hLookup,ha,hX,hpX,har,hLow⟩:=
  W.z1237 v (by omega) hW.1 hI.toStageTwoCriticalCore htest
 have haLoc:=((W.z8 X a).mp (Finset.mem_filter.mp ha).1).2
 by_cases hIce:(W.ice v X).Nonempty
 ·have hTest:W.z488 v=true:=by
   simp only [z488,hLookup,haLoc,decide_eq_true_eq]
   exact ⟨hLow,hpX,hIce⟩
  rcases h.z1262 W v step ell t hranks i hi hα ho hn hW hc hv hTest with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inr hRun⟩
 ·have hEmpty:W.ice v X=∅:=Finset.not_nonempty_iff_eq_empty.mp hIce
  have hTest:W.z358 v=true:=by
   simp only [z358,hLookup,haLoc,decide_eq_true_eq]
   exact ⟨hLow,hpX,hEmpty⟩
  rcases h.z1263 W v step ell t hranks i hi hα ho hn hW hc hv hTest with hh|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
  ·exact Or.inl hh
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,Or.inl hRun⟩
theorem z474.z169
  {W M:z1 Id C} {v g:Id→ ℝ} {a:Id} {Y:C}
  (hp:W.z474 v M g a Y)
  (e:Id) (he:e∈W.live) (hep:IsPebble v e) :
  (z4 g M.live.toList).idxOf e=(z4 v W.live.toList).idxOf e:=by
 obtain ⟨G,n,X,y,htr,_,_,_,_,_,_,_,hM,hEff,_⟩:=hp
 rw [hEff.live]
 exact htr.z169 e he hep
theorem z474.z1430
  {W M H:z1 Id C} {v g u:Id→ ℝ} {a:Id} {Y:C} {n:ℕ}
  (hp:W.z474 v M g a Y)
  (ht:z79 M g H u n) (e:Id) (he:e∈W.live) (hep:IsPebble v e) :
  (z4 u H.live.toList).idxOf e=(z4 v W.live.toList).idxOf e:=by
 have hRank:=hp.z169 e he hep
 obtain ⟨G,n0,X,y,htr,_,_,_,_,_,_,_,hM,hEff,_⟩:=hp
 have heM:e∈M.live:=hEff.live ▸ htr.live ▸ he
 have heg:IsPebble g e:=by change (2/9:ℝ)≤g e; rw [htr.z118 e hep]; exact hep
 exact (ht.z169 e heM heg).trans hRank
def z860 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 ∃M g a Y,W.z474 v M g a Y∧
  M.z533 g k Q u ell t∧
  (∀e∈W.live,IsPebble v e→
   (z4 g M.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)∧
  (∀ (H:z1 Id C) (r:Id→ ℝ) (n:ℕ),z79 M g H r n→
   ∀e∈W.live,IsPebble v e→
    (z4 r H.live.toList).idxOf e=(z4 v W.live.toList).idxOf e)
theorem z15.z913 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z396 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   W.z860 v A.card Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hI:W.z39 v A.card γ:=h
 obtain ⟨M,g,a,Y,hPrep,hM,hMI,hMv,hMc,hMl,hLookup,ha,hY,hpY,har,hLow,hCounts,hMdec,hMfix⟩:=
  hI.z1472 W v w i U (by omega) hW hc hv htest
 have hSmall:g a≤(1/3:ℝ):=by
  have hval:=M.z60 g a ((M.z8 Y a).mp (Finset.mem_filter.mp ha).1).1
  rw [har] at hval
  exact hval ▸ hLow
 have hTest:=M.z626 g Y a ha har hpY hSmall
 have hMC:M.z15 g A.card (.critical γ):=hMI
 rcases hMC.z629 M g step ell t hranks i hi hα ho hn hM hMc hMv hTest with
  hReceipt | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFixed,hRun⟩
 ·exact Or.inl hReceipt
 have hMP:M.z5 g=W.z5 v:=by
  ext e
  simp only [z5,Finset.mem_filter,hMl]
  constructor
  ·rintro ⟨he,hep⟩
   exact ⟨he,le_trans hep (hMdec e)⟩
  ·rintro ⟨he,hep⟩
   exact ⟨he,by change (2/9:ℝ)≤g e; rw [hMfix e hep]; exact hep⟩
 refine Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hMl ▸ hLive,?_,
  fun e => (hDec e).trans (hMdec e),?_,⟨M,g,a,Y,hPrep,hRun,hPrep.z169,fun _ _ _ ht => hPrep.z1430 ht⟩⟩
 ·rwa [hMP] at hP
 ·intro e hep
  have hg:IsPebble g e:=by change (2/9:ℝ)≤g e; rw [hMfix e hep]; exact hep
  exact (hFixed e hg).trans (hMfix e hep)
noncomputable def z395 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=3∧(W.ice v X).Nonempty∧
     ∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)
theorem z1233 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0<k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z395 v=true) :
  ∃a X Y,(z4 v W.live.toList)[0]?=some a∧a∈W.pebbles v X∧X∈W.z0∧
   W.z2 v X=3∧(W.ice v X).Nonempty∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   Y∈W.z0∧X≠Y∧W.z2 v Y=3∧W.ice v Y=∅:=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hX⟩:=h.z33 a haL hpa
 have hh:v a≤(1/3:ℝ)∧W.z2 v X=3∧(W.ice v X).Nonempty∧
   ∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅:=by
  simpa only [z395,show (z4 v W.live.toList)[0]?=some a from ha,hX,
   decide_eq_true_eq] using ht
 obtain ⟨Y,hY,hpY,hiY⟩:=hh.2.2.2
 refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hh.2.1,hh.2.2.1,har,hh.1,hY,?_,hpY,hiY⟩
 intro he; subst Y
 exact hh.2.2.1.ne_empty hiY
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
theorem z39.z1471 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z395 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z707 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hiX,har,hsmall,hY,hXY,hpY,hiY⟩:=
  W.z1233 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨G,u,n,htr,hnb,hG,hCore,hGv,hGl,hGc,hGp,hGP,_,hdec,_⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have haG:a∈G.pebbles u X:=(hGp X).symm ▸ ha
 have hpGX:G.z2 u X=3:=(congrArg Finset.card (hGp X)).trans hpX
 have hpGY:G.z2 u Y=3:=(congrArg Finset.card (hGp Y)).trans hpY
 have hiGX:(G.ice u X).Nonempty:=(htr.z377 X (by omega)).symm ▸ hiX
 have hiGY:G.ice u Y=∅:=(htr.z377 Y (by omega)).trans hiY
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htr.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp haG).1).1,
   htr.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨y,hy,hM,hEff,hMcore,haM,_,hiMY,hMIce,hFY,hFX,hyr⟩:=
  hCore.z1699 G u hG (by omega) X Y a hGX hGY hXY haG hpGX hpGY hiGY harG hmaxG
 let M:=G.exchange u Y X {y} {a} (u a-u y)
 have hMcard:M.z0.card=A.card:=by rw [hEff.z0,hGc,hc]
 have hMv:M.z7 u w i U:=by simpa only [z7,hEff.live] using! hGv
 have hpMY:M.z2 u Y=3:=(hEff.pebbleCounts Y).trans hpGY
 obtain ⟨Z,hZ,hYZ,b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hMcore.z579 M u Y a ell t step hranks i hi hne hα ho hn hM hMcard hMv
   (hEff.z0.symm ▸ hGY) hpMY hiMY (Finset.mem_filter.mp haM).1
   (by rw [hEff.live]; exact harG) (by rw [hEff.live]; exact hmaxG)
 let Q:=M.z84 u Y Z (z4 u M.live.toList) ell t b c
 have hReg:Q.registry=W.registry ∪ (W.liveIce v\G.liveIce u):=hR.trans (hEff.registry.trans htr.registry)
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hiQ:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hiQ⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hiQ
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,y,Z,b,c,htr,hnb,hlookup,hpGX,hiGX,hpGY,hiGY,hy,rfl,hEff,hMIce,hFY,hFX,
  (by rwa [hc]),hReg,hphys⟩,hQ,hQv,hMode,hCard,?_,?_,hdec,fun e he => htr.z118 e he⟩
 ·rw [hL,hEff.live,hGl]; exact Finset.sdiff_subset
 ·have hMl:M.live=G.live:=hEff.live
  have hMP:M.z5 u=G.z5 u:=by simp only [z5,hMl]
  rwa [hMP,hGP] at hP
theorem z15.z912 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z395 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z707 v Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z1471 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI | hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
noncomputable def z394 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧W.z2 v X=3∧W.ice v X=∅)
theorem z1232 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0 < k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z394 v= true) :
  ∃ a X,(z4 v W.live.toList)[0]?= some a∧a∈W.pebbles v X∧
   X∈W.z0∧W.z2 v X=3∧W.ice v X=∅∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ):=by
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
 have hg:v a≤(1/3:ℝ)∧W.z2 v X=3∧W.ice v X=∅:=by
  simpa only [z394,show (z4 v W.live.toList)[0]?= some a from ha,hX,decide_eq_true_eq] using! ht
 exact ⟨a,X,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hg.2.1,hg.2.2,har,hg.1⟩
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
theorem z39.z1470 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z394 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z705 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,hlookup,ha,hX,hpX,hiceX,har,hsmall⟩:=
  W.z1232 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨G,u,n,htrace,hnb,hG,hCore,hGv,hGl,hGc,hGpebs,hGp,_,hdec,_⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGa:a∈G.pebbles u X:=(hGpebs X).symm ▸ ha
 have hpGX:G.z2 u X=3:=(congrArg Finset.card (hGpebs X)).trans hpX
 have hiGX:G.ice u X=∅:=Finset.subset_empty.mp (hiceX ▸ htrace.z648 X)
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp hGa).1).1,
   htrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 have hCardG:G.z0.card=A.card:=hGc ▸ hc
 obtain ⟨Y,hY,hXY,b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hCore.z579 G u X a ell t step hranks i hi hne hα ho hn hG hCardG hGv
   hGX hpGX hiGX (Finset.mem_filter.mp hGa).1 harG hmaxG
 let ids:=z4 u G.live.toList
 let Q:=G.z84 u X Y ids ell t b c
 have hReg:Q.registry=W.registry ∪ (W.liveIce v \ G.liveIce u):=hR.trans htrace.registry
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hi:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hi⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hi
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,b,c,htrace,hnb,hlookup,hpGX,hiGX,hY,hXY,rfl,hReg,hphys⟩,
  hQ,hQv,hMode,hCard,?_,?_,hdec,fun e he => htrace.z118 e he⟩
 ·rw [hL,hGl]; exact Finset.sdiff_subset
 ·rwa [hGp] at hP
theorem z15.z911 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z394 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z705 v Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z1470 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI|hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem StageTwoCriticalCore.z1212 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:0<k)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:4≤W.z2 v X) (hpY:W.z2 v Y=3)
  (hiY:W.ice v Y=∅) (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃y,z44 (W.solids Y) v y∧
   let Q:=W.z101 v X Y a y
   Q.z6 v∧Q.StageTwoCriticalCore v k γ∧
   Q.z0=W.z0∧Q.live=W.live∧Q.registry=W.registry∧
   a∈Q.pebbles v Y∧Q.ice v Y=∅∧
   (∀Z,Q.z2 v Z=W.z2 v Z)∧(∀Z,Q.ice v Z=W.ice v Z)∧
   (1:ℝ)≤Q.z3 v X∧
   Q.fluid X=max 0 (1-((∑e∈W.solids X,v e)-v a+v y))∧
   Q.fluid Y=W.fluid Y+W.z139 v X a y∧
   (∀Z∈Q.z0,Q.deficits Z=z34 (W.deficits Z) (Q.z3 v Z))∧
   (∀Z∈W.z0,Z≠X→ W.z3 v Z≤Q.z3 v Z):=by
 classical
 have haS:=(Finset.mem_filter.mp ha).1
 have haL:=((W.z8 X a).mp haS).1
 have hpa:=(Finset.mem_filter.mp ha).2
 have hf:=W.z311 v a haL hpa har
 obtain ⟨e,he,_⟩:=h.three_early Y hY hpY
 obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
 have hYtype:1≤W.z3 v Y∨W.z20 v Y (z42 γ):=by
  by_cases hh:1≤W.z3 v Y
  ·exact Or.inl hh
  ·exact Or.inr (h.protection Y hY (lt_of_not_ge hh))
 obtain ⟨hQ,hQc,hQl,hQr,_,hCounts,haQ,hClean,_,_,_,_,hFX,hFY,hOut⟩:=
  W.z841 v X Y a y (z42 γ) (z107 γ h.gamma_ge).1
   hW hX hY hXY haS hf hy (h.z104 X hX hpX) hpY.le
   (W.z317 v h.true_water Y hiY) hYtype
   (fun e he => (W.z110 v he).trans hmax)
 let Q:=W.z101 v X Y a y
 have hLoc:∀e,e≠a→ e≠y→ Q.location e=W.location e:=by
  intro e hea hey
  exact W.z235 X Y {a} {y} (W.z139 v X a y)
   (by simpa using! hea) (by simpa using! hey)
 have hIce:∀Z,Q.ice v Z=W.ice v Z:=by
  intro Z
  ext e
  have hn:IsIce v e→ Q.location e=W.location e:=by
   intro hi
   apply hLoc
   ·intro he; subst e; have hh:(2/9:ℝ)≤v a:=hpa; linarith [hi.2]
   ·intro he; subst e; have hh:(2/9:ℝ)≤v y:=hy.2.1; linarith [hi.2]
  simp only [ice,Finset.mem_filter,z8]
  constructor
  ·rintro ⟨⟨hl,ho⟩,hi⟩; exact ⟨⟨hl,(hn hi).symm ▸ ho⟩,hi⟩
  ·rintro ⟨⟨hl,ho⟩,hi⟩; exact ⟨⟨hl,(hn hi) ▸ ho⟩,hi⟩
 have hOutside:∀Z,Z≠X→ Z≠Y→ Q.pebbles v Z=W.pebbles v Z:=by
  intro Z hZX hZY
  unfold pebbles
  congr 1
  exact W.z153 X Y {a} {y} (W.z139 v X a y) Z
   hZX hZY (Finset.singleton_subset_iff.mpr haS) (Finset.singleton_subset_iff.mpr hy.1)
 have hPS:Q.z56 v:=W.z88 Q (IsPebble v)
  (hQl ▸ Finset.Subset.refl _) hQr h.z33
 have hIS:Q.IceSolid v:=W.z88 Q (IsIce v)
  (hQl ▸ Finset.Subset.refl _) hQr h.ice_solid
 have hTW:Q.z48 v:=by
  intro e he hv
  have hneA:e≠a:=by intro he; subst e; have hh:(2/9:ℝ)≤v a:=hpa; linarith
  have hneY:e≠y:=by intro he; subst e; have hh:(2/9:ℝ)≤v y:=hy.2.1; linarith
  rw [hLoc e hneA hneY]
  exact h.true_water e (hQl ▸ he) hv
 have haQP:a∈Q.pebbles v Y:=Finset.mem_filter.mpr ⟨haQ,hpa⟩
 have hCore:Q.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,by simpa only [z5,hQl] using! h.pebbles_ge,
   fun Z hZ => by rw [hCounts]; exact h.min_two Z (hQc ▸ hZ),hPS,hIS,hTW,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ; rw [hIce]; exact h.ice_unique Z (hQc ▸ hZ)
  ·intro Z hZ hp f hfp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   have hZY:Z≠Y:=by rintro rfl; rw [hCounts,hpY] at hp; omega
   rw [hQl]
   exact h.two_early Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp) f ((hOutside Z hZX hZY) ▸ hfp)
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   by_cases hZY:Z=Y
   ·subst Z; exact ⟨a,haQP,by rw [hQl,har]; exact hk⟩
   ·obtain ⟨f,hf,hfr⟩:=h.three_early Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp)
    exact ⟨f,(hOutside Z hZX hZY).symm ▸ hf,by simpa only [hQl] using! hfr⟩
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   exact (h.two_clean Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp)).trans (hOut Z (hQc ▸ hZ) hZX).1
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z; exact hClean
   ·exact (h.z104 Z (hQc ▸ hZ) (by rwa [hCounts] at hp)).trans (hOut Z (hQc ▸ hZ) hZX).1
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; exact not_lt_of_ge hClean hd
   rw [hCounts]
   exact h.deficient_three Z (hQc ▸ hZ) ((hOut Z (hQc ▸ hZ) hZX).1.trans_lt hd)
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; exact not_lt_of_ge hClean hd
   have hZold:=hQc ▸ hZ
   have hout:=hOut Z hZold hZX
   have hn:=List.length_pos_iff.mpr (Q.z296 v hQ hZ hd)
   rw [hout.2.1] at hn ⊢
   change 0<(z34 (W.deficits Z) (Q.z3 v Z)).length at hn
   change (z34 (W.deficits Z) (Q.z3 v Z)).length=1
   have hh:=z227 (W.deficits Z) (W.z3 v Z)
    (Q.z3 v Z-W.z3 v Z) (hW.2 Z hZold) (sub_nonneg.mpr hout.1)
   simp only [add_sub_cancel] at hh
   have hold:=h.deficient_entry Z hZold (hout.1.trans_lt hd)
   omega
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; exact not_lt_of_ge hClean hd
   have hg:=(hOut Z (hQc ▸ hZ) hZX).1
   have hh:=h.deficit_le Z (hQc ▸ hZ) (hg.trans_lt hd)
   exact (max_le_max le_rfl (sub_le_sub_left hg 1)).trans hh
  ·intro Z hZ hd
   have hZX:Z≠X:=by rintro rfl; exact not_lt_of_ge hClean hd
   have hout:=hOut Z (hQc ▸ hZ) hZX
   exact hout.2.2 (h.protection Z (hQc ▸ hZ) (hout.1.trans_lt hd))
  ·simpa only [hQl] using! h.largest_lt
  ·simpa only [z151,hQl] using! h.frontier
 refine ⟨y,hy,hQ,hCore,hQc,hQl,hQr,haQP,(hIce Y).trans hiY,hCounts,hIce,hClean,hFX,hFY,?_,?_⟩
 ·intro Z hZ
  rfl
 ·intro Z hZ hZX; exact (hOut Z hZ hZX).1
theorem z1240 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hw:W.z48 v) (hiceY:(W.ice v Y).card≤1)
  (hcleanX:1≤W.z3 v X) (hpY:W.z2 v Y=2)
  (hcleanY:1≤W.z3 v Y) (hmax:∀e∈W.live,v e≤(1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  let δ:=W.z139 v X a y
  Q.z6 v∧Q.z0=W.z0∧Q.live=W.live∧Q.registry=W.registry∧
   (∀Z,Q.z2 v Z=W.z2 v Z)∧
   a∈Q.solids Y∧y∈Q.solids X∧
   (1:ℝ)≤Q.z3 v X∧(1:ℝ)≤Q.z3 v Y∧
   W.z3 v Y≤Q.z3 v Y∧
   -(v a-v y)≤δ∧δ≤W.fluid X∧-δ<W.fluid Y∧
   Q.fluid X=max 0 (1-((∑e∈W.solids X,v e)-v a+v y))∧
   Q.fluid Y=W.fluid Y+δ∧
   (∀e,¬IsPebble v e→ Q.location e=W.location e)∧
   (∀Z,Q.ice v Z=W.ice v Z)∧
   (∀Z∈W.z0,Q.deficits Z=z34 (W.deficits Z) (Q.z3 v Z))∧
   (∀Z,Z≠X→ Z≠Y→ Q.solids Z=W.solids Z∧Q.fluid Z=W.fluid Z∧
    Q.z3 v Z=W.z3 v Z∧
    ∀τ,W.z20 v Z τ→ Q.z20 v Z τ):=by
 classical
 let Q:=W.z101 v X Y a y
 let d:=v a-v y
 let δ:=W.z139 v X a y
 have has:=Finset.singleton_subset_iff.mpr ha
 have hys:=Finset.singleton_subset_iff.mpr hy.1
 have hyl:=((W.z8 Y y).mp hy.1).1
 have had:0≤d:=sub_nonneg.mpr (hfirst.value_le hyl hy.2.1)
 have hfundY:d<W.fluid Y:=W.z1111 v Y a y hw hy hpY hiceY
  (hmax a hfirst.1) (hmax y hyl) hcleanY
 have hdlo:-d≤δ:=by
  have hf0:=hW.1.z43 X hX
  have hneed:max 0 (1-((∑e∈W.solids X,v e)-v a+v y))≤W.fluid X+d:=by
   apply max_le
   ·linarith
   ·unfold z3 at hcleanX
    dsimp [d]
    linarith
  dsimp [δ,z139]
  linarith
 have hdhi:δ≤W.fluid X:=sub_le_self _ (le_max_left _ _)
 have hfund:-δ<W.fluid Y:=by linarith
 have hQ:Q.z6 v:=W.z239 v X Y {a} {y} δ hW hX hY hXY has hys hdhi hfund.le
 have hsolY:Q.solids Y=insert a ((W.solids Y).erase y):=by
  rw [show Q=W.exchange v X Y {a} {y} δ from rfl,z111,
   W.z204 X Y {a} {y} δ hXY has hys]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_singleton]
 have hsolX:Q.solids X=insert y ((W.solids X).erase a):=by
  rw [show Q=W.exchange v X Y {a} {y} δ from rfl,z111,
   W.z203 X Y {a} {y} δ hXY has hys]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_singleton]
 have hvalX:Q.z3 v X=W.z3 v X-d-δ:=by
  rw [show Q=W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z327 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hvalY:Q.z3 v Y=W.z3 v Y+d+δ:=by
  rw [show Q=W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z262 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hclean:1≤Q.z3 v X:=by
  rw [hvalX]
  have hh:=le_max_right (0:ℝ) (1-((∑e∈W.solids X,v e)-v a+v y))
  dsimp [δ,z139,d]
  unfold z3
  linarith
 have hgY:W.z3 v Y≤Q.z3 v Y:=by rw [hvalY]; linarith
 have hLoc:∀e,¬IsPebble v e→ Q.location e=W.location e:=by
  intro e hn
  have hea:e≠a:=fun hh => hn (hh ▸ hfirst.2.1)
  have hey:e≠y:=fun hh => hn (hh ▸ hy.2.1)
  exact W.z235 X Y {a} {y} δ
   (by simpa using! hea) (by simpa using! hey)
 have hIce:∀Z,Q.ice v Z=W.ice v Z:=by
  intro Z
  ext e
  simp only [ice,Finset.mem_filter]
  by_cases hi:IsIce v e
  ·have hn:¬IsPebble v e:=not_le.mpr hi.2
   have he:=hLoc e hn
   change (e∈Q.solids Z∧IsIce v e)↔(e∈W.solids Z∧IsIce v e)
   simp only [hi,and_true,Q.z8,W.z8,show Q.live=W.live from rfl,he]
  ·change (e∈Q.solids Z∧IsIce v e)↔(e∈W.solids Z∧IsIce v e)
   simp only [hi,and_false]
 refine ⟨hQ,rfl,rfl,W.z215 v X Y {a} {y} δ has hys,
  (fun Z => W.z515 v hXY ha hy.1 hfirst.2.1 hy.2.1 Z),
  by rw [hsolY]; simp,by rw [hsolX]; simp,hclean,hcleanY.trans hgY,hgY,hdlo,hdhi,hfund,?_,
  W.z164 X Y {a} {y} δ hXY,hLoc,hIce,(fun _ _ => rfl),?_⟩
 ·rw [show Q.fluid X=W.fluid X-δ from W.z184 X Y {a} {y} δ hXY]
  dsimp [δ,z139]
  ring
 ·intro Z hZX hZY
  have hs:=W.z153 X Y {a} {y} δ Z hZX hZY has hys
  have hf:=W.z196 X Y {a} {y} δ Z hZX hZY
  have hv:=W.z255 v X Y {a} {y} δ Z hZX hZY has hys
  refine ⟨hs,hf,hv,?_⟩
  intro τ hp
  change Nonempty (z98 (Q.solids Z) (Q.fluid Z) v τ)
  rw [show Q.solids Z=W.solids Z from hs,show Q.fluid Z=W.fluid Z from hf]
  exact hp
theorem z1060 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) (hW:W.z28 v) (hXY:X≠Y)
  (ha:a∈W.solids X) (hy:y∈W.solids Y) (hpa:IsPebble v a) (hpy:IsPebble v y)
  (hpX:5≤W.z2 v X):(W.z101 v X Y a y).fluid X=0:=by
 classical
 let Q:=W.z101 v X Y a y
 let δ:=W.z139 v X a y
 have has:=Finset.singleton_subset_iff.mpr ha
 have hys:=Finset.singleton_subset_iff.mpr hy
 have hsol:Q.solids X=insert y ((W.solids X).erase a):=by
  rw [show Q=W.exchange v X Y {a} {y} δ from rfl,z111,
   W.z203 X Y {a} {y} δ hXY has hys]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_singleton]
 have hyX:y∉W.solids X:=fun hh => Finset.disjoint_left.mp (W.z35 hXY) hh hy
 have hsumEq:(∑e∈Q.solids X,v e)=(∑e∈W.solids X,v e)-v a+v y:=by
  rw [hsol,Finset.sum_insert (fun hh => hyX (Finset.mem_of_mem_erase hh))]
  have hh:=Finset.sum_erase_add (s:=W.solids X) v ha
  linarith
 have hpQ:5≤Q.z2 v X:=by
  have hh:Q.z2 v X=W.z2 v X:=
   W.z515 v hXY ha hy hpa hpy X
  rwa [hh]
 have hPe:(Q.z2 v X:ℝ)*(2/9)≤∑e∈Q.pebbles v X,v e:=by
  simpa [z2] using! Finset.sum_le_sum (s:=Q.pebbles v X)
   (fun e he => (Finset.mem_filter.mp he).2)
 have hSub:(∑e∈Q.pebbles v X,v e)≤∑e∈Q.solids X,v e:=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
   (fun e he _ => hW.value_nonneg e ((Q.z8 X e).mp he).1)
 have hpQR:(5:ℝ)≤Q.z2 v X:=by exact_mod_cast hpQ
 have hF:Q.fluid X=max 0 (1-((∑e∈W.solids X,v e)-v a+v y)):=by
  rw [show Q.fluid X=W.fluid X-δ from W.z184 X Y {a} {y} δ hXY]
  dsimp [δ,z139]
  ring
 rw [hF]
 apply max_eq_left
 linarith
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
noncomputable def z390 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧4≤W.z2 v X∧(¬∃Z∈W.z0,W.z2 v Z=2)∧
     ∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)
theorem z1223 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0<k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z390 v=true) :
  ∃a X Y,(z4 v W.live.toList)[0]?=some a∧a∈W.pebbles v X∧X∈W.z0∧
   4≤W.z2 v X∧(¬∃Z∈W.z0,W.z2 v Z=2)∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   Y∈W.z0∧X≠Y∧W.z2 v Y=3∧W.ice v Y=∅:=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hX⟩:=h.z33 a haL hpa
 have hh:v a≤(1/3:ℝ)∧4≤W.z2 v X∧(¬∃Z∈W.z0,W.z2 v Z=2)∧
   ∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅:=by
  simpa only [z390,show (z4 v W.live.toList)[0]?=some a from ha,hX,
   decide_eq_true_eq] using ht
 obtain ⟨Y,hY,hpY,hiY⟩:=hh.2.2.2
 refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hh.2.1,hh.2.2.1,har,hh.1,hY,?_,hpY,hiY⟩
 intro he; subst Y
 omega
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
theorem z39.z1454 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z39 v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z390 v=true) :
  ∃(Q:z1 Id C) (u:Id→ ℝ),W.z704 v Q u ell t∧
   Q.z6 u∧Q.z7 u w i nextU∧
   (Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ)∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e):=by
 classical
 have hk:1<A.card:=by have hh:=step.z67 hi hne; omega
 obtain ⟨a,X,Y,hlookup,ha,hX,hpX,hNoTwo,har,hsmall,hY,hXY,hpY,hiY⟩:=
  W.z1223 v (by omega) hW.1 h.toStageTwoCriticalCore htest
 obtain ⟨G,u,n,htr,hnb,hG,hCore,hGv,hGl,hGc,hGp,hGP,_,hdec,hNorm⟩:=
  h.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have haG:a∈G.pebbles u X:=(hGp X).symm ▸ ha
 have hpGX:4≤G.z2 u X:=by change 4≤(G.pebbles u X).card; rw [hGp]; exact hpX
 have hpGY:G.z2 u Y=3:=(congrArg Finset.card (hGp Y)).trans hpY
 have hiGX:G.ice u X=∅:=hNorm X hGX hpGX
 have hiGY:G.ice u Y=∅:=(htr.z377 Y (by omega)).trans hiY
 have harG:(z4 u G.live.toList).idxOf a=0:=
  (htr.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList u 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 u a ((G.z8 X a).mp (Finset.mem_filter.mp haG).1).1,
   htr.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨y,hy,hM,hMcore,hMc,hMl,hMr,haM,hiMY,hMp,hMIce,hMXclean,hFX,hFY,hMd,hGain⟩:=
  hCore.z1212 G u hG (by omega) X Y a hGX hGY hXY haG hpGX hpGY hiGY harG hmaxG
 let M:=G.z101 u X Y a y
 have hMcard:M.z0.card=A.card:=by rw [hMc,hGc,hc]
 have hMv:M.z7 u w i U:=by simpa only [z7,hMl] using! hGv
 have hpMY:M.z2 u Y=3:=(hMp Y).trans hpGY
 obtain ⟨Z,hZ,hYZ,b,c,hQ,hQC,hQv,hL,hR,hC,hCard,hP,_,hphys⟩:=
  hMcore.z579 M u Y a ell t step hranks i hi hne hα ho hn hM hMcard hMv
   (hMc.symm ▸ hGY) hpMY hiMY (Finset.mem_filter.mp haM).1
   (by rw [hMl]; exact harG) (by rw [hMl]; exact hmaxG)
 let Q:=M.z84 u Y Z (z4 u M.live.toList) ell t b c
 have hReg:Q.registry=W.registry ∪ (W.liveIce v\G.liveIce u):=hR.trans (hMr.trans htr.registry)
 have hMode:Q.z39 u nextA.card γ∨Q.z32 u nextA.card γ:=by
  by_cases hiQ:(Q.liveIce u).Nonempty
  ·exact Or.inl ⟨hQC,hiQ⟩
  ·have hnk:0<nextA.card:=by have hh:=step.z46; omega
   obtain ⟨he,_,hD,_⟩:=hQC.lastIce Q u hQ hnk hiQ
   exact Or.inr (he ▸ hD)
 refine ⟨Q,u,⟨G,n,a,X,Y,y,Z,b,c,htr,hnb,hlookup,hNoTwo,hpGX,hiGX,hpGY,hiGY,hy,rfl,
  (fun hpFive => G.z1060 u X Y a y hG.1 hXY
   (Finset.mem_filter.mp haG).1 hy.1 (Finset.mem_filter.mp haG).2 hy.2.1 hpFive),
  hMIce,hFX,hFY,hMd,hReg,hphys⟩,hQ,hQv,hMode,hCard,?_,?_,hdec,fun e he => htr.z118 e he⟩
 ·rw [hL,hMl,hGl]; exact Finset.sdiff_subset
 ·have hMl:M.live=G.live:=hMl
  have hMP:M.z5 u=G.z5 u:=by simp only [z5,hMl]
  rwa [hMP,hGP] at hP
theorem z15.z909 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z390 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z704 v Q u ell t:=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hdec,hfixed⟩:=
  z39.z1454 W v step ell t hranks i hi he hα ho hn hW h hc hv htest
 rcases hMode with hI | hD
 ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hdec,hfixed,hRun⟩
 ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hdec,hfixed,hRun⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem StageTwoCriticalCore.z1213 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ) (hW:W.z6 v) (hk:0<k)
  (X Y:C) (a:Id) (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hpX:4≤W.z2 v X) (hpY:W.z2 v Y=2)
  (har:(z4 v W.live.toList).idxOf a=0)
  (hmax:z10 W.live.toList v 0≤(1/3:ℝ)) :
  ∃y,z44 (W.solids Y) v y∧
   let Q:=W.z101 v X Y a y
   Q.z6 v∧Q.StageTwoCriticalCore v k γ∧
   Q.z0=W.z0∧Q.live=W.live∧Q.registry=W.registry∧
   a∈Q.pebbles v Y∧
   (∀Z,Q.z2 v Z=W.z2 v Z)∧(∀Z,Q.ice v Z=W.ice v Z)∧
   (1:ℝ)≤Q.z3 v X∧(1:ℝ)≤Q.z3 v Y∧
   Q.fluid X=max 0 (1-((∑e∈W.solids X,v e)-v a+v y))∧
   Q.fluid Y=W.fluid Y+W.z139 v X a y∧
   (∀Z∈Q.z0,Q.deficits Z=z34 (W.deficits Z) (Q.z3 v Z))∧
   (5≤W.z2 v X→ Q.fluid X=0):=by
 classical
 have haS:=(Finset.mem_filter.mp ha).1
 have haL:=((W.z8 X a).mp haS).1
 have hpa:=(Finset.mem_filter.mp ha).2
 have hf:=W.z311 v a haL hpa har
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<(W.pebbles v Y).card from by change 0<W.z2 v Y; omega)
 obtain ⟨y,hy⟩:=z126 (W.solids Y) v (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
 obtain ⟨hQ,hQc,hQl,hQr,hCounts,haQ,_,hCleanX,hCleanY,_,_,_,_,hFX,hFY,hNon,hIce,hLists,hOut⟩:=
  W.z1240 v X Y a y hW hX hY hXY haS hf hy h.true_water (h.ice_unique Y hY)
   (h.z104 X hX hpX) hpY (h.two_clean Y hY hpY)
   (fun e he => (W.z110 v he).trans hmax)
 let Q:=W.z101 v X Y a y
 have hOutside:∀Z,Z≠X→ Z≠Y→ Q.pebbles v Z=W.pebbles v Z:=by
  intro Z hZX hZY
  unfold pebbles
  rw [(hOut Z hZX hZY).1]
 have hYsol:Q.solids Y=insert a ((W.solids Y).erase y):=by
  simpa only [Q,z101,z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   W.z204 X Y {a} {y} (W.z139 v X a y) hXY
    (Finset.singleton_subset_iff.mpr haS) (Finset.singleton_subset_iff.mpr hy.1)
 have hPS:Q.z56 v:=W.z88 Q (IsPebble v)
  (hQl ▸ Finset.Subset.refl _) hQr h.z33
 have hIS:Q.IceSolid v:=W.z88 Q (IsIce v)
  (hQl ▸ Finset.Subset.refl _) hQr h.ice_solid
 have hTW:Q.z48 v:=by
  intro e he hv
  rw [hNon e (by unfold IsPebble; linarith)]
  exact h.true_water e (hQl ▸ he) hv
 have haQP:a∈Q.pebbles v Y:=Finset.mem_filter.mpr ⟨haQ,hpa⟩
 have hDefOut:∀Z,Q.z3 v Z<1→ Z≠X∧Z≠Y:=by
  intro Z hd
  constructor
  ·rintro rfl; exact not_lt_of_ge hCleanX hd
  ·rintro rfl; exact not_lt_of_ge hCleanY hd
 have hCore:Q.StageTwoCriticalCore v k γ:=by
  refine ⟨h.gamma_ge,by simpa only [z5,hQl] using! h.pebbles_ge,
   fun Z hZ => by rw [hCounts]; exact h.min_two Z (hQc ▸ hZ),hPS,hIS,hTW,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro Z hZ; rw [hIce]; exact h.ice_unique Z (hQc ▸ hZ)
  ·intro Z hZ hp f hfp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   rw [hQl]
   by_cases hZY:Z=Y
   ·subst Z
    have hfS:=(Finset.mem_filter.mp hfp).1
    rw [hYsol] at hfS
    rcases Finset.mem_insert.mp hfS with rfl|hfOld
    ·rwa [har]
    ·exact h.two_early Y hY hpY f (Finset.mem_filter.mpr
      ⟨Finset.mem_of_mem_erase hfOld,(Finset.mem_filter.mp hfp).2⟩)
   ·exact h.two_early Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp) f ((hOutside Z hZX hZY) ▸ hfp)
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   have hZY:Z≠Y:=by rintro rfl; rw [hCounts,hpY] at hp; omega
   obtain ⟨f,hf,hfr⟩:=h.three_early Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp)
   exact ⟨f,(hOutside Z hZX hZY).symm ▸ hf,by simpa only [hQl] using! hfr⟩
  ·intro Z hZ hp
   have hZX:Z≠X:=by rintro rfl; rw [hCounts] at hp; omega
   by_cases hZY:Z=Y
   ·subst Z; exact hCleanY
   ·rw [(hOut Z hZX hZY).2.2.1]
    exact h.two_clean Z (hQc ▸ hZ) ((hCounts Z).symm.trans hp)
  ·intro Z hZ hp
   by_cases hZX:Z=X
   ·subst Z; exact hCleanX
   ·have hZY:Z≠Y:=by rintro rfl; rw [hCounts,hpY] at hp; omega
    rw [(hOut Z hZX hZY).2.2.1]
    exact h.z104 Z (hQc ▸ hZ) (by rwa [hCounts] at hp)
  ·intro Z hZ hd
   obtain ⟨hZX,hZY⟩:=hDefOut Z hd
   rw [hCounts]
   exact h.deficient_three Z (hQc ▸ hZ) ((hOut Z hZX hZY).2.2.1 ▸ hd)
  ·intro Z hZ hd
   obtain ⟨hZX,hZY⟩:=hDefOut Z hd
   have hv:=(hOut Z hZX hZY).2.2.1
   have he:Q.deficits Z=W.deficits Z:=by
    rw [hLists Z (hQc ▸ hZ),hv]
    exact (z319 _ _ _ (hW.2 Z (hQc ▸ hZ))).2.2.2 rfl
   rw [he]
   exact h.deficient_entry Z (hQc ▸ hZ) (hv ▸ hd)
  ·intro Z hZ hd
   obtain ⟨hZX,hZY⟩:=hDefOut Z hd
   rw [(hOut Z hZX hZY).2.2.1]
   exact h.deficit_le Z (hQc ▸ hZ) ((hOut Z hZX hZY).2.2.1 ▸ hd)
  ·intro Z hZ hd
   obtain ⟨hZX,hZY⟩:=hDefOut Z hd
   exact (hOut Z hZX hZY).2.2.2 _ (h.protection Z (hQc ▸ hZ) ((hOut Z hZX hZY).2.2.1 ▸ hd))
  ·simpa only [hQl] using! h.largest_lt
  ·simpa only [z151,hQl] using! h.frontier
 exact ⟨y,hy,hQ,hCore,hQc,hQl,hQr,haQP,hCounts,hIce,hCleanX,hCleanY,hFX,hFY,hLists,
  fun hp => W.z1060 v X Y a y hW.1 hXY haS hy.1 hpa hy.2.1 hp⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem StageTwoCriticalCore.z1473 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.StageTwoCriticalCore v A.card γ)
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z358 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧
   (W.z471 v Q u ell t∨W.z472 v Q u ell t∨
    W.z473 v A.card Q u ell t):=by
 classical
 by_cases he:step.chosen=i
 ·exact Or.inl he
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 rcases h.z1004 W v (by omega) hW.1 hc htest with hFive|hEarly|hLate
 ·obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
   h.z657 W v step ell t hranks i hi he hα ho hn hW hc hv hFive
  rcases hMode with hI|hD
  ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,Or.inl hRun⟩
  ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,Or.inl hRun⟩
 ·obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
   h.z658 W v step ell t hranks i hi he hα ho hn hW hc hv hEarly
  rcases hMode with hI|hD
  ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inl hRun)⟩
  ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inl hRun)⟩
 ·obtain ⟨Q,u,hRun,hQ,hQv,hMode,hCard,hLive,hP,hDec,hFixed⟩:=
   h.z659 W v step ell t hranks i hi he hα ho hn hW hc hv hLate
  rcases hMode with hI|hD
  ·exact Or.inr ⟨Q,u,.critical γ,Or.inl rfl,hQ,hQv,hI,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inr hRun)⟩
  ·exact Or.inr ⟨Q,u,.cleanOrigin γ,Or.inr rfl,hQ,hQv,hD,hCard,hLive,hP,hDec,hFixed,Or.inr (Or.inr hRun)⟩
noncomputable def z435 (W:z1 Id C) (v:Id→ ℝ):Bool:=by
 classical
 exact match (z4 v W.live.toList)[0]? with
  | none => false
  | some a => match W.location a with
   | none => false
   | some X => decide (v a≤(1/3:ℝ)∧4≤W.z2 v X∧
     ∃Y∈W.z0,W.z2 v Y=2)
theorem z1224 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (hk:0<k) (hW:W.z28 v)
  (h:W.StageTwoCriticalCore v k γ) (ht:W.z435 v=true) :
  ∃a X Y,(z4 v W.live.toList)[0]?=some a∧a∈W.pebbles v X∧X∈W.z0∧
   4≤W.z2 v X∧
   (z4 v W.live.toList).idxOf a=0∧v a≤(1/3:ℝ)∧
   Y∈W.z0∧X≠Y∧W.z2 v Y=2:=by
 classical
 let ids:=z4 v W.live.toList
 have hp:=h.pebbles_ge
 have hpc:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have ha:ids[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hX⟩:=h.z33 a haL hpa
 have hh:v a≤(1/3:ℝ)∧4≤W.z2 v X∧
   ∃Y∈W.z0,W.z2 v Y=2:=by
  simpa only [z435,show (z4 v W.live.toList)[0]?=some a from ha,hX,
   decide_eq_true_eq] using ht
 obtain ⟨Y,hY,hpY⟩:=hh.2.2
 refine ⟨a,X,Y,ha,(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hX⟩,hpa⟩,
  hW.location_mem a haL X hX,hh.2.1,har,hh.1,hY,?_,hpY⟩
 intro he; subst Y
 omega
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
theorem z15.z910 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (htest:W.z435 v=true) :
  step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆W.live∧
   (Q.z5 u).card+3=(W.z5 v).card∧
   (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z858 v A.card Q u ell t:=by
 classical
 by_cases hChosen:step.chosen=i
 ·exact Or.inl hChosen
 have hk:1<A.card:=by have hh:=step.z67 hi hChosen; omega
 have hI:W.z39 v A.card γ:=h
 obtain ⟨a,X,Y,hLookup,ha,hX,hpX,har,hsmall,hY,hXY,hpY⟩:=
  W.z1224 v (by omega) hW.1 hI.toStageTwoCriticalCore htest
 obtain ⟨G,g,n,hTrace,hNb,hG,hCore,hGv,hGl,hGc,hGp,hGP,_,hDec,hNorm⟩:=
  hI.toStageTwoCriticalCore.z225 W v hW w i U hv
 have hGX:X∈G.z0:=hGc.symm ▸ hX
 have hGY:Y∈G.z0:=hGc.symm ▸ hY
 have haG:a∈G.pebbles g X:=(hGp X).symm ▸ ha
 have hpGX:4≤G.z2 g X:=by change 4≤(G.pebbles g X).card; rw [hGp]; exact hpX
 have hpGY:G.z2 g Y=2:=(congrArg Finset.card (hGp Y)).trans hpY
 have hiGX:G.ice g X=∅:=hNorm X hGX hpGX
 have harG:(z4 g G.live.toList).idxOf a=0:=
  (hTrace.z169 a ((W.z8 X a).mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2).trans har
 have hmaxG:z10 G.live.toList g 0≤(1/3:ℝ):=by
  rw [←harG,G.z60 g a ((G.z8 X a).mp (Finset.mem_filter.mp haG).1).1,
   hTrace.z118 a (Finset.mem_filter.mp ha).2]
  exact hsmall
 obtain ⟨y,hy,hM,hMC,hMc,hMl,hMr,haM,hMp,hIce,hCleanX,hCleanY,hFX,hFY,hMd,hZero⟩:=
  hCore.z1213 G g hG (by omega) X Y a hGX hGY hXY haG hpGX hpGY harG hmaxG
 let M:=G.z101 g X Y a y
 have hMcard:M.z0.card=A.card:=by rw [hMc,hGc,hc]
 have hMv:M.z7 g w i U:=by simpa only [z7,hMl] using! hGv
 have hpMY:M.z2 g Y=2:=(hMp Y).trans hpGY
 have harM:(z4 g M.live.toList).idxOf a=0:=by rwa [hMl]
 have hSmallM:g a≤(1/3:ℝ):=by rw [hTrace.z118 a (Finset.mem_filter.mp ha).2]; exact hsmall
 have hTestM:=M.z626 g Y a haM harM hpMY hSmallM
 have hAll:step.chosen=i∨∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
   (mode=.critical γ∨mode=.cleanOrigin γ)∧
   Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
   Q.z0.card=nextA.card∧Q.live⊆M.live∧
   (Q.z5 u).card+3=(M.z5 g).card∧
   (∀e,u e≤g e)∧(∀e,IsPebble g e→ u e=g e)∧M.z533 g A.card Q u ell t:=by
  by_cases hiM:(M.liveIce g).Nonempty
  ·exact (show M.z15 g A.card (.critical γ) from ⟨hMC,hiM⟩).z629
    M g step ell t hranks i hi hα ho hn hM hMcard hMv hTestM
  ·have hiMY:M.ice g Y=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    apply hiM
    exact ⟨e,Finset.mem_filter.mpr ⟨((M.z8 Y e).mp (Finset.mem_filter.mp he).1).1,
     (Finset.mem_filter.mp he).2⟩⟩
   have haLoc:=((M.z8 Y a).mp (Finset.mem_filter.mp haM).1).2
   have haL:=((M.z8 Y a).mp (Finset.mem_filter.mp haM).1).1
   have hLookupM:(z4 g M.live.toList)[0]?=some a:=by
    have hh:=List.getElem?_idxOf (show a∈z4 g M.live.toList by simpa using! haL)
    rwa [harM] at hh
   have hFreeTest:M.z358 g=true:=by
    simp only [z358,hLookupM,haLoc,decide_eq_true_eq]
    exact ⟨hSmallM,hpMY,hiMY⟩
   rcases hMC.z1473 M g step ell t hranks i hi hα ho hn hM hMcard hMv hFreeTest with
    hDone|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hdec,hFixed,hRun⟩
   ·exact Or.inl hDone
   ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hdec,hFixed,Or.inl hRun⟩
 rcases hAll with hDone|⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hdec,hFixed,hRun⟩
 ·exact Or.inl hDone
 have hPrefix:∀e∈W.live,IsPebble v e→
   (z4 g M.live.toList).idxOf e=(z4 v W.live.toList).idxOf e:=by
  intro e he hp
  rw [hMl]
  exact hTrace.z169 e he hp
 have hInner:∀ (N:z1 Id C) (r:Id→ ℝ) (j:ℕ),z79 M g N r j→
   ∀e∈W.live,IsPebble v e→
    (z4 r N.live.toList).idxOf e=(z4 v W.live.toList).idxOf e:=by
  intro N r j ht e he hp
  have heM:e∈M.live:=by rwa [hMl,hGl]
  have hpG:IsPebble g e:=by simpa only [IsPebble,hTrace.z118 e hp] using! hp
  exact (ht.z169 e heM hpG).trans (hPrefix e he hp)
 refine Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,?_,?_,?_,?_,
  ⟨G,g,n,X,Y,a,y,hTrace,hNb,hLookup,hpGX,hiGX,hpGY,hy,hIce,hFX,hFY,hZero,hMd,
   hMr.trans hTrace.registry,hPrefix,hInner,hRun⟩⟩
 ·rwa [hMl,hGl] at hLive
 ·have hMP:M.z5 g=G.z5 g:=rfl
  rwa [hMP,hGP] at hP
 ·intro e; exact (hdec e).trans (hDec e)
 ·intro e he
  have hpG:IsPebble g e:=by simpa only [IsPebble,hTrace.z118 e he] using! he
  exact (hFixed e hpG).trans (hTrace.z118 e he)
theorem StageTwoCriticalCore.z790
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {γ:ℝ}
  (h:W.StageTwoCriticalCore v k γ) :
  W.z330 v=true↔ W.z218 v:=by
 classical
 constructor
 ·intro ht
  have hh:(¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∧
    ¬∃Y∈W.z0,W.z2 v Y=2:=by
   simpa only [z330,decide_eq_true_eq] using! ht
  exact h.z583 W v hh.1 hh.2
 ·intro hs
  have h3:¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅:=by
   rintro ⟨Y,hY,hp,hi⟩
   rcases hs Y hY with h4 | ⟨_,hIce⟩
   ·omega
   ·exact hIce.ne_empty hi
  have h2:¬∃Y∈W.z0,W.z2 v Y=2:=by
   rintro ⟨Y,hY,hp⟩
   rcases hs Y hY with h4 | ⟨h3,_⟩ <;> omega
  simp only [z330,h3,h2,not_false_eq_true,and_self,decide_true]
def z706 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (Q:z1 Id C) (u:Id→ ℝ) (ell t:ℕ):Prop:=
 W.z533 v k Q u ell t∨W.z705 v Q u ell t∨
  W.z707 v Q u ell t∨W.z860 v k Q u ell t∨
  W.z704 v Q u ell t∨W.z858 v k Q u ell t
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
theorem z15.z1260 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {γ:ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1) (ho:z14 w) (hn:∀g∈U,0≤w.weight i g)
  (hW:W.z6 v) (h:W.z15 v A.card (.critical γ))
  (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
  (hLow:z10 W.live.toList v 0≤(1/3:ℝ)) :
  z147.{u} w i A U∨
   ∃(Q:z1 Id C) (u:Id→ ℝ) (mode:z40),
    (mode=.critical γ∨mode=.cleanOrigin γ)∧
    Q.z6 u∧Q.z7 u w i nextU∧Q.z15 u nextA.card mode∧
    Q.z0.card=nextA.card∧Q.live⊆W.live∧
    (Q.z5 u).card+3=(W.z5 v).card∧
    (∀e,u e≤v e)∧(∀e,IsPebble v e→ u e=v e)∧W.z706 v A.card Q u ell t:=by
 classical
 have he:=hne
 have hk:1<A.card:=by have hh:=step.z67 hi he; omega
 have hI:W.z39 v A.card γ:=h
 have hDenseExact:=hI.toStageTwoCriticalCore.z790 W v
 by_cases hSat:W.z218 v
 ·have hh:(¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∧
    ¬∃Y∈W.z0,W.z2 v Y=2:=by
   simpa only [z330,decide_eq_true_eq] using! hDenseExact.mpr hSat
  obtain ⟨G,x,_,_,_,_,_,hDense⟩:=
   hI.toStageTwoCriticalCore.z789 W v w i U hW hc hv hh.1 hh.2
  exact Or.inl (z147.of_view (z37.z66 G) x w i A U hDense)
 have hDense:W.z330 v≠true:=fun ht => hSat (hDenseExact.mp ht)
 have hSome:(∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅)∨
   ∃Y∈W.z0,W.z2 v Y=2:=by
  by_contra hh
  have h3:¬∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅:=fun h3 => hh (Or.inl h3)
  have h2:¬∃Y∈W.z0,W.z2 v Y=2:=fun h2 => hh (Or.inr h2)
  exact hDense (by simp only [z330,h3,h2,not_false_eq_true,and_self,decide_true])
 let ids:=z4 v W.live.toList
 have hPG:=hI.pebbles_ge
 have hPcard:(W.z5 v).card≤W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:0< ids.length:=by simp only [ids,z85,Finset.length_toList]; omega
 let a:=ids[0]
 have hlookup:(z4 v W.live.toList)[0]?=some a:=List.getElem?_eq_getElem hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hpa:=(W.z64 v a haL).mpr (by change ids.idxOf a<_; rw [har]; omega)
 obtain ⟨X,hLoc⟩:=hI.z33 a haL hpa
 have hX:=hW.1.location_mem a haL X hLoc
 have ha:a∈W.pebbles v X:=(W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨haL,hLoc⟩,hpa⟩
 have hpMin:=hI.min_two X hX
 have hSmall:v a≤(1/3:ℝ):=by
  have hh:=W.z60 v a haL
  change z10 W.live.toList v (ids.idxOf a)=v a at hh
  rw [har] at hh
  exact hh ▸ hLow
 by_cases hp2:W.z2 v X=2
 ·have ht:=W.z626 v X a ha har hp2 hSmall
  rcases h.z629 W v step ell t hranks i hi hα ho hn hW hc hv ht with
   hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
  ·exact (he hRec).elim
  ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inl hRun⟩
 by_cases hp3:W.z2 v X=3
 ·by_cases hIce:W.ice v X=∅
  ·have ht:W.z394 v=true:=by
    simp only [z394,hlookup,hLoc,decide_eq_true_eq]
    exact ⟨hSmall,hp3,hIce⟩
   rcases h.z911 W v step ell t hranks i hi hα ho hn hW hc hv ht with
    hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
   ·exact (he hRec).elim
   ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inr (Or.inl hRun)⟩
  ·have hIceN:=Finset.nonempty_iff_ne_empty.mpr hIce
   by_cases h3:∃Y∈W.z0,W.z2 v Y=3∧W.ice v Y=∅
   ·have ht:W.z395 v=true:=by
     simp only [z395,hlookup,hLoc,decide_eq_true_eq]
     exact ⟨hSmall,hp3,hIceN,h3⟩
    rcases h.z912 W v step ell t hranks i hi hα ho hn hW hc hv ht with
     hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
    ·exact (he hRec).elim
    ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inr (Or.inr (Or.inl hRun))⟩
   ·have h2:=hSome.resolve_left h3
    have ht:W.z396 v=true:=by
     simp only [z396,hlookup,hLoc,decide_eq_true_eq]
     exact ⟨hSmall,hp3,hIceN,h3,h2⟩
    rcases h.z913 W v step ell t hranks i hi hα ho hn hW hc hv ht with
     hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
    ·exact (he hRec).elim
    ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inr (Or.inr (Or.inr (Or.inl hRun)))⟩
 ·have hp4:4≤W.z2 v X:=by omega
  by_cases h2:∃Y∈W.z0,W.z2 v Y=2
  ·have ht:W.z435 v=true:=by
    simp only [z435,hlookup,hLoc,decide_eq_true_eq]
    exact ⟨hSmall,hp4,h2⟩
   rcases h.z910 W v step ell t hranks i hi hα ho hn hW hc hv ht with
    hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
   ·exact (he hRec).elim
   ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRun))))⟩
  ·have h3:=hSome.resolve_right h2
   have ht:W.z390 v=true:=by
    simp only [z390,hlookup,hLoc,decide_eq_true_eq]
    exact ⟨hSmall,hp4,h2,h3⟩
   rcases h.z909 W v step ell t hranks i hi hα ho hn hW hc hv ht with
    hRec | ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,hRun⟩
   ·exact (he hRec).elim
   ·exact Or.inr ⟨Q,u,mode,hMode,hQ,hQv,hContract,hCard,hLive,hP,hDec,hFix,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRun))))⟩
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

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1.H3 := by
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
 rcases hh.z1260 W v step s t hr i hi ha rfl ord (fun g _ => hn i g)
   hW hc hv hlow with hD | ⟨Q,u,md,_,hQ,hQV,hM,hc',_⟩
 ·exact Or.inr hD
 ·exact Or.inl ⟨Id,o,Q,u,md,hQ,hQV,hc',hM⟩

