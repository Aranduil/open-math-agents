import OMAReductions.R_mo_514705_R1_H2_R1_H2_R2_H1_R1

/-!
# Weighted Frankl inequality for six generators at every incidence

We prove a stronger statement with arbitrary ground size, arbitrary repeated
columns and an arbitrary nonnegative monotone weight on rows.
The main theorem six_generators applies to all maximum column incidences.
The specialization elementary works at every degree, including zero.

We adapt the signature compression and recovery arguments in
@AlexxRussell's reduction mo-514705.R1.H2.R1.H2.R2, PR 171234.
Its lemmas PhanGrid.coordinate_of_recover, PhanFive.lift_coordinate and
PhanFive.small_join_weight are used directly from the imported parent.
Source: https://github.com/lefttosolve2/open-math-agents/pull/171234

The incidence-three argument is shared with my proof of sibling H1,
PR #419564. Since H2 is the complementary range of ground sizes, it
uses that argument in full. Here I also extend the result for incidence
at least four to arbitrary monotone weights, and conclude for all six
generator systems using the existing incidence-at-most-two theorem.

Incidence three. Any three-generator column x that fails recovery exhibits an
obstruction already at a single generator c. Label the six generators p,q,r,a,b,c,
with x in p,q,r. Then a minus c lies in p and q, and b minus c lies in r.
Take y in a minus c and apply recovery again to its triple p,q,a. The obstruction
at y can only be at b. In particular b minus c lies in r and avoids a, while
c minus b lies in a and avoids r.

A row omitting x must be one of the seven unions listed in charges. The income
lemma constructs seven distinct rows containing x whose weights, after erasing x,
dominate this list with the term w(c) replaced by w(b). Interchanging x,y exchanges
b,c, so one of the two bounds suffices. This argument need not find a matching
for a single coordinate.

Incidence at least four. Failure of recovery would leave exactly two
generators missing a maximum column. They are nonempty and disjoint.
Pay for the four possible unions by the top and three distinct rows
obtained by taking all generators avoiding a specified element.
-/

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α]

def supp (G : Fin 6 → Finset α) (x : α) : Finset (Fin 6) := univ.filter (x ∈ G ·)

@[simp] lemma in_supp {G : Fin 6 → Finset α} {x : α} {i : Fin 6} :
    i ∈ supp G x ↔ x ∈ G i := by simp [supp]

def Wins (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : Prop :=
  (∑ A ∈ F.filter (x ∉ ·), w A) ≤ ∑ A ∈ F.filter (x ∈ ·), w (A.erase x)

structure Failure (G : Fin 6 → Finset α) : Prop where
  many : ∀ i, (G i).Nonempty → 3 ≤ ((G i).image (supp G)).card
  fail : ∀ x, ∃ I : Finset (Fin 6), (∀ i ∈ I, x ∉ G i) ∧
    ∀ i, x ∈ G i → ∃ a : Fin 6, x ∉ G a ∧ a ∉ I ∧
      (∃ z, z ∈ G a ∧ z ∉ I.biUnion G) ∧ (∀ t ∈ G a, t ∉ I.biUnion G → t ∈ G i)

/-- If no point wins, every row uses at least three distinct signatures.
Also, for each x some row missing x fails the recovery test for *every*
choice of a generator containing x. -/
theorem failure (F : Finset (Finset α)) (G : Fin 6 → Finset α)
    (gens : ∀ i, G i ∈ F) (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (cover : ∀ A ∈ F, A ⊆ U)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w)
    (lose : ∀ x, ¬ Wins F w x) : Failure G := by
  classical
  refine ⟨?_,?_⟩
  · intro i hi
    by_contra! h
    let sig := supp G
    let S := F.image (fun A => A.image sig)
    let w' := fun (B : Finset (Finset (Fin 6))) => w (U.filter (fun z => sig z ∈ B))
    have mono' : Monotone w' := fun A B h => mono (fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h (Finset.mem_filter.mp hz).2⟩)
    have nonneg' (B) : 0 ≤ w' B := hw _
    have add (A : Finset (Finset (Fin 6))) (ha : A ∈ S) : A ∪ (G i).image sig ∈ S := by
      obtain ⟨a,haf,rfl⟩ := Finset.mem_image.mp ha
      rw [← Finset.image_union]
      exact Finset.mem_image_of_mem _ (cl a haf _ (gens i))
    have sat (A : Finset α) (hA : A ∈ F) (z : α) (_ : z ∈ U) (t : α) (ht : t ∈ A)
        (same : sig z = sig t) : z ∈ A := by
      obtain ⟨I,rfl⟩ := gen A hA
      obtain ⟨j,hj,hjt⟩ := Finset.mem_biUnion.mp ht
      have h' : j ∈ sig z := same.symm ▸ (show j ∈ sig t from in_supp.mpr hjt)
      exact Finset.mem_biUnion.mpr ⟨j,hj,in_supp.mp h'⟩
    obtain ⟨b,hb,good⟩ := PhanFive.small_join_weight S _ (hi.image sig) (by unfold sig; omega)
      add w' nonneg' mono'
    obtain ⟨z,hz,sz⟩ := Finset.mem_image.mp hb
    exact lose z (PhanFive.lift_coordinate F U cover sig sat z
      (cover _ (gens i) hz) w mono (sz ▸ good))
  · intro x
    by_contra no
    apply lose x
    let recover (B : Finset α) :=
      (Finset.univ.filter (fun i => x ∉ G i ∧ G i ⊆ B)).biUnion G
    apply PhanGrid.coordinate_of_recover F x recover _ w hw mono
    intro A hA hx
    by_contra none
    apply no
    obtain ⟨I,rfl⟩ := gen A hA
    have sub (j : Fin 6) (hj : j ∈ I) : G j ⊆ I.biUnion G :=
      fun z hz => mem_biUnion.mpr ⟨j,hj,hz⟩
    have outs (i : Fin 6) (hi : i ∈ I) : x ∉ G i := fun h => hx (sub i hi h)
    refine ⟨I,outs,?_⟩
    intro i hi
    have big : I.biUnion G ⊆ recover (I.biUnion G ∪ G i) := by
      intro z hz
      obtain ⟨j,hj,hjz⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,outs j hj,
        (sub j hj).trans subset_union_left⟩,hjz⟩
    have bad : ¬ recover (I.biUnion G ∪ G i) ⊆ I.biUnion G :=
      fun h => none ⟨_,cl _ hA _ (gens i), mem_union_right _ hi, subset_union_left,
        Finset.Subset.antisymm h big⟩
    obtain ⟨z,hz,out⟩ := Finset.not_subset.mp bad
    obtain ⟨a,ha,za⟩ := mem_biUnion.mp hz
    obtain ⟨_,xa,le⟩ := mem_filter.mp ha
    exact ⟨a,xa,fun h => out (sub a h za),⟨z,za,out⟩,
      fun t ht nt => (mem_union.mp (le ht)).resolve_left nt⟩

structure Obstruction (G : Fin 6 → Finset α) : Prop extends Failure G where
  cap : ∀ x, (supp G x).card ≤ 3

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x : α}

/-- Positions of three marked generators and the three remaining generators. -/
def Tri (p q r : Fin 6) : Prop := p ≠ q ∧ p ≠ r ∧ q ≠ r

def Split (G : Fin 6 → Finset α) (x : α) (p q r a b c : Fin 6) : Prop :=
  Tri p q r ∧ Tri a b c ∧ (∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r) ∧
  (∀ i, x ∉ G i ↔ i = a ∨ i = b ∨ i = c)

lemma cut (hm : ∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r)
    (ht : Tri p q r) (ho : x ∉ G a ∧ x ∉ G b ∧ x ∉ G c)
    (hv : Tri a b c) : Split G x p q r a b c := by
  obtain ⟨pq,pr,qr⟩ := ht
  obtain ⟨ab,ac,bc⟩ := hv
  have K : supp G x = {p,q,r} := by ext i; simp [hm]
  have sub : ({a,b,c} : Finset (Fin 6)) ⊆ (supp G x)ᶜ := by
    simp [Finset.insert_subset_iff,ho.1,ho.2.1,ho.2.2]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    simp [K,Finset.card_compl,pq,pr,qr,ab,ac,bc])
  refine ⟨⟨pq,pr,qr⟩,⟨ab,ac,bc⟩,hm,?_⟩
  intro i
  have := congrArg (i ∈ ·) eq
  simpa using this.symm

lemma three (obs : Obstruction G) (ht : Tri p q r)
    (hp : x ∈ G p) (hq : x ∈ G q) (hr : x ∈ G r) :
    ∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r := by
  obtain ⟨pq,pr,qr⟩ := ht
  have sub : ({p,q,r} : Finset (Fin 6)) ⊆ supp G x := by
    simp [Finset.insert_subset_iff,hp,hq,hr]
  have h := Finset.eq_of_subset_of_card_le sub ((obs.cap x).trans (by simp [pq,pr,qr]))
  intro i
  simpa using (congrArg (i ∈ ·) h).symm

omit [DecidableEq α] in
lemma split_has (hs : Split G x p q r a b c) :
    p ≠ q ∧ p ≠ r ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧
    q ≠ r ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨⟨pq,pr,qr⟩,⟨ab,ac,bc⟩,hin,hout⟩ := hs
  have xp := (hin p).mpr (by simp)
  have xq := (hin q).mpr (by simp)
  have xr := (hin r).mpr (by simp)
  have xa := (hout a).mpr (by simp)
  have xb := (hout b).mpr (by simp)
  have xc := (hout c).mpr (by simp)
  grind only

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x : α}

/-- Three different swallowed generators would each be contained in the
corresponding marked generator. This forces a signature having a safe move. -/
lemma separate (obs : Obstruction G) (s : Split G x p q r a b c)
    (an : (G a).Nonempty)
    (ap : G a ⊆ G p) (bq : G b ⊆ G q) (cr : G c ⊆ G r) : False := by
  obtain ⟨pq,pr,pa,pb,pc,qr,qa,qb,qc,ra,rb,rc,ab,ac,bc⟩ := split_has s
  have ab' (z) (hz : z ∈ G a) : z ∉ G b := by
    intro hb
    have := (three obs (show Tri p a b from ⟨pa,pb,ab⟩) (ap hz) hz hb q).mp (bq hb)
    grind only
  have ac' (z) (hz : z ∈ G a) : z ∉ G c := by
    intro hc
    have := (three obs (show Tri p a c from ⟨pa,pc,ac⟩) (ap hz) hz hc r).mp (cr hc)
    grind only
  have exists_y : ∃ y ∈ G a, y ∈ G q := by
    by_contra! h
    have sub : (G a).image (supp G) ⊆ {{p,a},{p,a,r}} := by
      intro S hS
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hS
      by_cases hr : z ∈ G r
      · have ht := three obs (show Tri p a r from ⟨pa,pr,ra.symm⟩) (ap hz) hz hr
        have eq : supp G z = {p,a,r} := by ext i; simp [ht]
        simp [eq]
      have eq : supp G z = {p,a} := by
        ext i
        simp only [in_supp, mem_insert, mem_singleton]
        have := h z hz
        have := ab' z hz
        have := ac' z hz
        have := ap hz
        have all : i = p ∨ i = q ∨ i = r ∨ i = a ∨ i = b ∨ i = c := by
          by_cases hi : x ∈ G i
          · have := (s.2.2.1 i).mp hi
            grind only
          have := (s.2.2.2 i).mp hi
          grind only
        grind only
      simp [eq]
    have hsize := (obs.many _ an).trans (Finset.card_le_card sub)
    have h2 := Finset.card_insert_le ({p,a} : Finset (Fin 6)) {{p,a,r}}
    simp only [Finset.card_singleton] at h2
    omega
  obtain ⟨y,ya,yq⟩ := exists_y
  have yp := ap ya
  obtain ⟨I,hi,blocks⟩ := obs.fail y
  obtain ⟨d,dy,di,⟨z,hz,out⟩,sw⟩ := blocks a ya
  have za := sw z hz out
  have dx : x ∈ G d := by
    by_contra h
    have := (s.2.2.2 d).mp h
    have := ab' z za
    have := ac' z za
    grind only
  have rd : d = r := by
    have := (s.2.2.1 d).mp dx
    grind only
  have miss : x ∉ I.biUnion G := by
    intro hx
    obtain ⟨i,ii,xi⟩ := mem_biUnion.mp hx
    have := hi i ii
    have := (s.2.2.1 i).mp xi
    grind only
  exact (s.2.2.2 a).mpr (by simp) (sw x dx miss)

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x : α}

/-- After a single generator is used, adjoining either p or q absorbs a.
Adjoining r absorbs b. -/
def Jam (G : Fin 6 → Finset α) (x : α) (p q r a b c : Fin 6) : Prop :=
  Split G x p q r a b c ∧
  (G a \ G c).Nonempty ∧ (G b \ G c).Nonempty ∧
  G a \ G c ⊆ G p ∧ G a \ G c ⊆ G q ∧ G b \ G c ⊆ G r

/-- Two swallowed generators cannot coincide unless we have already used
another generator in the row. The repeated witness produces a second triple. -/
lemma double (obs : Obstruction G) (ht : Tri p q r)
    (hx : ∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r)
    (ha : x ∉ G a) (hb : x ∉ G b)
    {I : Finset (Fin 6)} (hi : ∀ i ∈ I, x ∉ G i) (ai : a ∉ I) (bi : b ∉ I)
    (an : (G a \ I.biUnion G).Nonempty) (bn : (G b \ I.biUnion G).Nonempty)
    (ap : G a \ I.biUnion G ⊆ G p) (aq : G a \ I.biUnion G ⊆ G q)
    (br : G b \ I.biUnion G ⊆ G r) :
    ∃ c, Jam G x p q r a b c := by
  have pq := ht.1
  have pa : p ≠ a := by rintro rfl; exact ha ((hx _).mpr (by simp))
  have qa : q ≠ a := by rintro rfl; exact ha ((hx _).mpr (by simp))
  have like (z) (hz : z ∈ G a \ I.biUnion G) :=
    three obs (show Tri p q a from ⟨pq,pa,qa⟩) (ap hz) (aq hz) (mem_sdiff.mp hz).1
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨z,hz⟩ := an
    have := (like z hz r).mp (br hz)
    have := (hx r).mpr (by simp)
    unfold Tri at ht
    grind only
  have ine : I.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have sub : (G a).image (supp G) ⊆ {{p,q,a}} := by
      intro A hA
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
      have h := like z (by simp [hz,he])
      apply mem_singleton.mpr
      ext i
      simp [h]
    have h := (obs.many _ (an.mono sdiff_subset)).trans (card_le_card sub)
    simp at h
  obtain ⟨d,hd⟩ := ine
  have hs := cut hx ht (show x ∉ G a ∧ x ∉ G b ∧ x ∉ G d from ⟨ha,hb,hi d hd⟩)
    (show Tri a b d from ⟨ab,fun e => ai (e.symm ▸ hd),fun e => bi (e.symm ▸ hd)⟩)
  have he : I = {d} := by
    ext i
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun h => h.symm ▸ hd⟩
    have := (hs.2.2.2 i).mp (hi i h)
    grind only
  rw [he,Finset.singleton_biUnion] at an bn ap aq br
  exact ⟨d,hs,an,bn,ap,aq,br⟩

lemma jam (obs : Obstruction G) (ht : Tri p q r)
    (hx : ∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r) :
    ∃ p q r a b c, Jam G x p q r a b c := by
  obtain ⟨I,hi,blocks⟩ := obs.fail x
  have hit (i) (him : x ∈ G i) : ∃ a : Fin 6, x ∉ G a ∧ a ∉ I ∧
      (G a \ I.biUnion G).Nonempty ∧ G a \ I.biUnion G ⊆ G i := by
    obtain ⟨j,hj,hji,⟨z,hz,ho⟩,sw⟩ := blocks i him
    exact ⟨j,hj,hji,⟨z,mem_sdiff.mpr ⟨hz,ho⟩⟩,fun t h =>
      sw t (mem_sdiff.mp h).1 (mem_sdiff.mp h).2⟩
  obtain ⟨a,ha,ai,an,ap⟩ := hit p ((hx _).mpr (by simp))
  obtain ⟨b,hb,bi,bn,bq⟩ := hit q ((hx _).mpr (by simp))
  obtain ⟨c,hc,ci,cn,cr⟩ := hit r ((hx _).mpr (by simp))
  by_cases ab : a = b
  · subst b
    obtain ⟨d,h⟩ := double obs ht hx ha hc hi ai ci an cn ap bq cr
    exact ⟨_,_,_,_,_,_,h⟩
  by_cases ac : a = c
  · subst c
    have ht' : Tri p r q := ⟨ht.2.1,ht.1,ht.2.2.symm⟩
    have hx' (i) : x ∈ G i ↔ i = p ∨ i = r ∨ i = q := by rw [hx]; tauto
    obtain ⟨d,h⟩ := double obs ht' hx' ha hb hi ai bi an bn ap cr bq
    exact ⟨_,_,_,_,_,_,h⟩
  by_cases bc : b = c
  · subst c
    have ht' : Tri q r p := ⟨ht.2.2,ht.1.symm,ht.2.1.symm⟩
    have hx' (i) : x ∈ G i ↔ i = q ∨ i = r ∨ i = p := by rw [hx]; tauto
    obtain ⟨d,h⟩ := double obs ht' hx' hb ha hi bi ai bn an bq cr ap
    exact ⟨_,_,_,_,_,_,h⟩
  have hs := cut hx ht (show x ∉ G a ∧ x ∉ G b ∧ x ∉ G c from ⟨ha,hb,hc⟩) ⟨ab,ac,bc⟩
  have he : I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hii
    have := (hs.2.2.2 i).mp (hi i hii)
    grind only
  simp [he] at an ap bq cr
  exact False.elim (separate obs hs an ap bq cr)

/-- In particular, for some omitted index c the loss of each safe move
can already be seen in a single row G c. -/
lemma jam_single (obs : Obstruction G) (ht : Tri p q r)
    (hx : ∀ i, x ∈ G i ↔ i = p ∨ i = q ∨ i = r) :
    ∃ c, x ∉ G c ∧ ∀ i, x ∈ G i → ∃ d, x ∉ G d ∧
      (G d \ G c).Nonempty ∧ G d \ G c ⊆ G i := by
  obtain ⟨p',q',r',a,b,c,hs,an,bn,ap,aq,br⟩ := jam obs ht hx
  have ho := hs.2.2.2
  refine ⟨c,(ho c).mpr (by simp),?_⟩
  intro i hi
  rcases (hs.2.2.1 i).mp hi with rfl|rfl|rfl
  · exact ⟨a,(ho a).mpr (by simp),an,ap⟩
  · exact ⟨a,(ho a).mpr (by simp),an,aq⟩
  · exact ⟨b,(ho b).mpr (by simp),bn,br⟩

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x y : α}

/-- In an obstruction at y, the two nonchosen rows outside y cannot
intersect off the chosen row. -/
lemma gaps (obs : Obstruction G) (s : Split G y p q a r b c)
    {j k l : Fin 6} (outside : ∀ i, y ∉ G i ↔ i = j ∨ i = k ∨ i = l)
    (sw : ∀ i, y ∈ G i → ∃ d, y ∉ G d ∧ (G d \ G j).Nonempty ∧ G d \ G j ⊆ G i)
    (yk : y ∉ G k) :
    (G k \ G j).Nonempty ∧ (∀ t ∈ G k \ G j, t ∉ G l) := by
  have pick (i) (hi : y ∈ G i) : ∃ d, (d = k ∨ d = l) ∧ (G d \ G j).Nonempty ∧
      G d \ G j ⊆ G i := by
    obtain ⟨d,hd,dn,di⟩ := sw i hi
    rcases (outside d).mp hd with h|h
    · simp [h] at dn
    exact ⟨d,h,dn,di⟩
  have force (z) (hz : z ∉ G j)
      (carry : ∀ d, d = k ∨ d = l → (G d \ G j).Nonempty → z ∈ G d)
      (w : Fin 6) (zw : z ∈ G w) (yw : y ∉ G w) : False := by
    have forced (i) (hi : y ∈ G i) : z ∈ G i := by
      obtain ⟨d,hd,dn,di⟩ := pick i hi
      exact di (mem_sdiff.mpr ⟨carry d hd dn,hz⟩)
    have h := s.2.2.1
    exact yw ((h w).mpr ((three obs s.1 (forced p ((h p).mpr (by simp)))
      (forced q ((h q).mpr (by simp))) (forced a ((h a).mpr (by simp))) w).mp zw))
  constructor
  · by_contra hn
    obtain ⟨d,hd,dn,_⟩ := pick p ((s.2.2.1 p).mpr (by simp))
    have dl : d = l := hd.resolve_left (by rintro rfl; contradiction)
    subst d
    obtain ⟨z,hz⟩ := dn
    obtain ⟨zl,zj⟩ := mem_sdiff.mp hz
    exact force z zj (by
      intro i hi hin
      rcases hi with rfl|rfl
      · contradiction
      exact zl) l zl ((outside l).mpr (by simp))
  · intro z hz zl
    obtain ⟨zk,zj⟩ := mem_sdiff.mp hz
    exact force z zj (by
      intro i hi _
      rcases hi with rfl|rfl <;> assumption) k zk yk

/-- The generators missing x are a,b,c. The generators missing y are r,b,c.
The exclusive part of b lies in r and avoids a, and the exclusive
part of c lies in a and avoids r. -/
def Facing (G : Fin 6 → Finset α) (x y : α) (p q r a b c : Fin 6) : Prop :=
  Split G x p q r a b c ∧ Split G y p q a r b c ∧
  (G b \ G c).Nonempty ∧ (∀ z ∈ G b \ G c, z ∈ G r ∧ z ∉ G a) ∧
  (G c \ G b).Nonempty ∧ (∀ z ∈ G c \ G b, z ∈ G a ∧ z ∉ G r)

lemma partner (obs : Obstruction G) (j : Jam G x p q r a b c) :
    ∃ y, Facing G x y p q r a b c := by
  obtain ⟨s,⟨y,hy⟩,bn,ap,aq,br⟩ := j
  obtain ⟨pq,pr,pa,pb,pc,qr,qa,qb,qc,ra,rb,rc,ab,ac,bc⟩ := split_has s
  have hpa : Tri p q a := ⟨pq,pa,qa⟩
  have ym := three obs hpa (ap hy) (aq hy) (mem_sdiff.mp hy).1
  have sy := cut ym hpa (show y ∉ G r ∧ y ∉ G b ∧ y ∉ G c by
    simp only [ym];grind only) (show Tri r b c from ⟨rb,rc,bc⟩)
  have yo := sy.2.2.2
  obtain ⟨i,hi,sw⟩ := jam_single obs hpa ym
  have ib : i = b := by
    rcases (yo i).mp hi with h|h|h
    · subst i
      obtain ⟨⟨t,ht⟩,avoid⟩ := gaps obs sy yo sw ((yo b).mpr (by simp))
      obtain ⟨tb,tr⟩ := mem_sdiff.mp ht
      exact False.elim (tr (br (mem_sdiff.mpr ⟨tb,avoid _ ht⟩)))
    · exact h
    · subst i
      have yo' (d) : y ∉ G d ↔ d=c ∨ d=b ∨ d=r := by rw [yo];tauto
      obtain ⟨_,avoid⟩ := gaps obs sy yo' sw ((yo b).mpr (by simp))
      obtain ⟨z,hz⟩ := bn
      exact False.elim (avoid z hz (br hz))
  subst i
  have yo' (d) : y ∉ G d ↔ d=b ∨ d=c ∨ d=r := by rw [yo];tauto
  obtain ⟨cn,avoid⟩ := gaps obs sy yo' sw ((yo c).mpr (by simp))
  have ca : G c \ G b ⊆ G a := by
    obtain ⟨d,hd,dn,da⟩ := sw a ((ym a).mpr (by simp))
    rcases (yo d).mp hd with h|h|h
    · subst d
      have xr := (s.2.2.1 r).mpr (by simp)
      have xb := (s.2.2.2 b).mpr (by simp)
      exact False.elim ((s.2.2.2 a).mpr (by simp) (da (mem_sdiff.mpr ⟨xr,xb⟩)))
    · simp [h] at dn
    · exact h ▸ da
  refine ⟨y,s,sy,bn,?_,cn,fun z hz => ⟨ca hz,avoid z hz⟩⟩
  intro z hz
  refine ⟨br hz,?_⟩
  intro za
  have he := mem_sdiff.mpr ⟨za,(mem_sdiff.mp hz).2⟩
  have := (three obs hpa (ap he) (aq he) za r).mp (br hz)
  grind only

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x y : α}

/-- One row from b but not c, then another signature in b missing a,
and a third distinct signature in b. At most one signature in b can use a,
since such a column must contain a,b,c. -/
lemma extras (obs : Obstruction G) (f : Facing G x y p q r a b c) :
    ∃ t d e u : α, t ∈ G b \ G c ∧ d ∈ G b ∧ d ∉ G a ∧ e ∈ G b ∧
      u ∈ G c \ G b ∧ supp G t ≠ supp G d ∧ supp G t ≠ supp G e ∧
      supp G d ≠ supp G e := by
  obtain ⟨s,_,⟨t,ht⟩,left,⟨u,hu⟩,_⟩ := f
  have ht' := (mem_sdiff.mp ht).1
  have many := obs.many b ⟨t,ht'⟩
  have escape (v) : ∃ z ∈ G b, supp G t ≠ supp G z ∧ v ≠ supp G z := by
    by_contra! h
    have sub : (G b).image (supp G) ⊆ {supp G t, v} := by
      intro A hA
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
      by_cases eq : supp G t = supp G z
      · simp [eq]
      simp [h z hz eq]
    have bound := many.trans (card_le_card sub)
    have h2 := card_insert_le (supp G t) {v}
    simp only [card_singleton] at h2
    omega
  obtain ⟨d,hd,td,abc⟩ := escape {a,b,c}
  obtain ⟨e,he,te,de⟩ := escape (supp G d)
  refine ⟨t,d,e,u,ht,hd,?_,he,hu,td,te,de⟩
  intro da
  have dc : d ∈ G c := by
    by_contra n
    exact (left d (mem_sdiff.mpr ⟨hd,n⟩)).2 da
  apply abc
  ext i
  simp [three obs s.2.1 da hd dc]

/-- Row represented by all generators avoiding z. -/
def dropRow (G : Fin 6 → Finset α) (z : α) : Finset α := (supp G z)ᶜ.biUnion G

lemma grow {z : α} {i : Fin 6} (hz : z ∉ G i) : G i ⊆ dropRow G z :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_compl.mpr (mt in_supp.mp hz),h⟩

lemma misses (G : Fin 6 → Finset α) (z : α) : z ∉ dropRow G z := by
  intro h
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h
  exact mem_compl.mp hi (in_supp.mpr hz)

lemma hits (obs : Obstruction G) (s : Split G x p q r a b c)
    {i : Fin 6} {z : α} (zi : z ∈ G i) (xi : x ∉ G i) : x ∈ dropRow G z := by
  by_contra absent
  have incl (j) (hj : x ∈ G j) : z ∈ G j := by
    by_contra h
    exact absent (grow h hj)
  have h := s.2.2.1
  exact xi ((h i).mpr ((three obs s.1 (incl p ((h p).mpr (by simp)))
    (incl q ((h q).mpr (by simp))) (incl r ((h r).mpr (by simp))) i).mp zi))

lemma distinguish {z t : α} (h : supp G z ≠ supp G t) : dropRow G z ≠ dropRow G t := by
  intro eq
  apply h
  ext i
  simp only [in_supp]
  constructor
  · intro hz
    by_contra ht
    have : z ∈ dropRow G t := grow ht hz
    rw [← eq] at this
    exact misses G z this
  intro ht
  by_contra hz
  have : t ∈ dropRow G z := grow hz ht
  rw [eq] at this
  exact misses G t this

lemma represented {F : Finset (Finset α)}
    (gens : ∀ i, G i ∈ F) (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (I : Finset (Fin 6)) (hi : (I.biUnion G).Nonempty) : I.biUnion G ∈ F := by
  induction I using Finset.induction_on with
  | empty => simp at hi
  | @insert a s _ ih =>
    rw [biUnion_insert]
    by_cases h : (s.biUnion G).Nonempty
    · exact cl _ (gens a) _ (ih h)
    rw [Finset.not_nonempty_iff_eq_empty.mp h,union_empty]
    exact gens a

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x y : α}

/-- Sum all listed rows, even if a row is repeated. -/
lemma upper {β : Type*} [DecidableEq β] (f : β → ℝ) (hf : ∀ i, 0 ≤ f i)
    (L : List β) : ∑ i ∈ L.toFinset, f i ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons i l ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : i ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf i))
    rw [sum_insert h]
    exact add_le_add_right ih _

/-- All rows omitting x are unions of a,b,c. The union of a,b already
contains c. Thus seven terms suffice, even including the empty row. -/
lemma charges {F : Finset (Finset α)}
    (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (f : Facing G x y p q r a b c)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) :
    (∑ A ∈ F.filter (x ∉ ·), w A) ≤
      w ∅ + w (G a) + w (G b) + w (G c) + w (G a ∪ G b) +
        w (G a ∪ G c) + w (G b ∪ G c) := by
  let L := [∅, G a, G b, G c, G a ∪ G b, G a ∪ G c, G b ∪ G c]
  have sub : F.filter (x ∉ ·) ⊆ L.toFinset := by
    intro T h
    obtain ⟨hT,xt⟩ := mem_filter.mp h
    obtain ⟨I,rfl⟩ := gen T hT
    have allow (i) (hi : i ∈ I) : i = a ∨ i = b ∨ i = c :=
      (f.1.2.2.2 i).mp (fun h => xt (mem_biUnion.mpr ⟨i,hi,h⟩))
    have cover : G a ∪ G b ∪ G c = G a ∪ G b := by
      apply union_eq_left.mpr
      intro z hz
      by_cases h : z ∈ G b
      · exact mem_union_right _ h
      exact mem_union_left _ (f.2.2.2.2.2 z (mem_sdiff.mpr ⟨hz,h⟩)).1
    have form : I = ∅ ∨ I = {a} ∨ I = {b} ∨ I = {c} ∨ I = {a,b} ∨
        I = {a,c} ∨ I = {b,c} ∨ I = {a,b,c} := by
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> by_cases hc : c ∈ I
      · right;right;right;right;right;right;right;ext i; simp only [mem_insert, mem_singleton]; grind only
      · right;right;right;right;left;ext i; simp only [mem_insert, mem_singleton]; grind only
      · right;right;right;right;right;left;ext i; simp only [mem_insert, mem_singleton]; grind only
      · right;left;ext i; simp only [mem_singleton]; grind only
      · right;right;right;right;right;right;left;ext i; simp only [mem_insert, mem_singleton]; grind only
      · right;right;left;ext i; simp only [mem_singleton]; grind only
      · right;right;right;left;ext i; simp only [mem_singleton]; grind only
      · left;ext i; simp only [notMem_empty]; grind only
    rcases form with h|h|h|h|h|h|h|h <;>
      simp only [h,biUnion_insert,singleton_biUnion,← union_assoc,cover] <;> simp [L]
  have h := (sum_le_sum_of_subset_of_nonneg (f := w) sub (fun i _ _ => hw i)).trans
    (upper w hw L)
  simpa only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {p q r a b c : Fin 6} {x y : α}

set_option maxHeartbeats 1000000 in
/-- Seven distinct rows paying for the list in charges, substituting
a second copy of b for c. Five contain y, and the last two omit y. -/
lemma income {F : Finset (Finset α)}
    (gens : ∀ i, G i ∈ F) (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (hU : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U)
    (obs : Obstruction G) (f : Facing G x y p q r a b c)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    w ∅ + w (G a) + w (G b) + w (G b) + w (G a ∪ G b) +
        w (G a ∪ G c) + w (G b ∪ G c) ≤
      ∑ A ∈ F.filter (x ∈ ·), w (A.erase x) := by
  obtain ⟨t,d,e,u,ht,db,da,eb,hu,td,te,de⟩ := extras obs f
  obtain ⟨tb,tc⟩ := mem_sdiff.mp ht
  obtain ⟨uc,ub⟩ := mem_sdiff.mp hu
  have ta := (f.2.2.2.1 t ht).2
  have ur := (f.2.2.2.2.2 u hu).2
  have xa := (f.1.2.2.2 a).mpr (by simp)
  have xb := (f.1.2.2.2 b).mpr (by simp)
  have xc := (f.1.2.2.2 c).mpr (by simp)
  have xr := (f.1.2.2.1 r).mpr (by simp)
  have yr := (f.2.1.2.2.2 r).mpr (by simp)
  have yb := (f.2.1.2.2.2 b).mpr (by simp)
  have yc := (f.2.1.2.2.2 c).mpr (by simp)
  have xU := cover _ (gens r) xr
  have yU := cover _ (gens a) ((f.2.1.2.2.1 a).mpr (by simp))
  have xt := hits obs f.1 tb xb
  have xd := hits obs f.1 db xb
  have xe := hits obs f.1 eb xb
  have xu := hits obs f.1 uc xc
  have yt := hits obs f.2.1 tb yb
  have yd := hits obs f.2.1 db yb
  have ye := hits obs f.2.1 eb yb
  have yu := hits obs f.2.1 uc yc
  let R := G r ∪ G b
  let S := R ∪ G c
  have rf : R ∈ F := cl _ (gens r) _ (gens b)
  have sf : S ∈ F := cl _ rf _ (gens c)
  have xR : x ∈ R := mem_union_left _ xr
  have xS : x ∈ S := mem_union_left _ xR
  have yR : y ∉ R := by simp [R,yr,yb]
  have yS : y ∉ S := by simp [S,yR,yc]
  have rs : R ≠ S := by
    have hu' : u ∈ S := mem_union_right _ uc
    have hu'' : u ∉ R := by simp [R,ur,ub]
    exact fun h => hu'' (h.symm ▸ hu')
  let L := [U, dropRow G t, dropRow G d, dropRow G e, dropRow G u, R, S]
  have distinct : L.Nodup := by
    have top (z : α) (i : Fin 6) (hz : z ∈ G i) : U ≠ dropRow G z :=
      fun h => misses G z (h ▸ cover _ (gens i) hz)
    have diff (z : α) (hz : z ∈ G b) : dropRow G z ≠ dropRow G u := by
      apply distinguish
      exact fun h => ub (in_supp.mp (h ▸ (in_supp.mpr hz : b ∈ supp G z)))
    have := top t b tb
    have := top d b db
    have := top e b eb
    have := top u c uc
    have := distinguish td
    have := distinguish te
    have := distinguish de
    have := diff t tb
    have := diff d db
    have := diff e eb
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind only
  have sub : L.toFinset ⊆ F.filter (x ∈ ·) := by
    have drop (z) (hz : x ∈ dropRow G z) : dropRow G z ∈ F :=
      represented gens cl _ ⟨x,hz⟩
    intro T h
    simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hU,xU⟩
    · exact mem_filter.mpr ⟨drop _ xt,xt⟩
    · exact mem_filter.mpr ⟨drop _ xd,xd⟩
    · exact mem_filter.mpr ⟨drop _ xe,xe⟩
    · exact mem_filter.mpr ⟨drop _ xu,xu⟩
    · exact mem_filter.mpr ⟨rf,xR⟩
    · exact mem_filter.mpr ⟨sf,xS⟩
  have bound := sum_le_sum_of_subset_of_nonneg
    (f := fun A => w (A.erase x)) sub (fun A _ _ => hw _)
  rw [List.sum_toFinset _ distinct] at bound
  simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at bound
  have h1 : w (G a ∪ G b) ≤ w (U.erase x) := mono (subset_erase.mpr
    ⟨union_subset (cover _ (gens a)) (cover _ (gens b)),by simp [xa,xb]⟩)
  have h2 : w (G a ∪ G c) ≤ w ((dropRow G t).erase x) := mono (subset_erase.mpr ⟨union_subset (grow ta) (grow tc),by simp [xa,xc]⟩)
  have h3 := mono (subset_erase.mpr ⟨grow da,xa⟩)
  have h4 := mono (empty_subset ((dropRow G e).erase x))
  have h5 := mono (subset_erase.mpr ⟨grow ub,xb⟩)
  have h6 : w (G b) ≤ w (R.erase x) := mono (subset_erase.mpr ⟨subset_union_right,xb⟩)
  have h7 : w (G b ∪ G c) ≤ w (S.erase x) := mono (subset_erase.mpr
    ⟨union_subset (subset_union_right.trans subset_union_left) subset_union_right,
      by simp [xb,xc]⟩)
  linarith only [bound,h1,h2,h3,h4,h5,h6,h7]

end OMA.SixHits

namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α]

/-- Every family generated by six rows, with maximum column incidence
exactly three, satisfies the weighted inequality for every nonnegative
monotone weight on rows. Repeated generators and repeated columns are allowed. -/
theorem six_middle (F : Finset (Finset α)) (G : Fin 6 → Finset α)
    (gens : ∀ i, G i ∈ F) (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (hU : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U)
    (inc : ∃ x, (supp G x).card = 3 ∧ ∀ z, (supp G z).card ≤ 3)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    ∃ x : α, Wins F w x := by
  by_contra! lose
  obtain ⟨x,hx,cap⟩ := inc
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := Finset.card_eq_three.mp hx
  have obs : Obstruction G := ⟨failure F G gens gen cl U cover w hw mono lose, cap⟩
  have start (i') : x ∈ G i' ↔ i' = i ∨ i' = j ∨ i' = k := by rw [← in_supp,h];simp
  obtain ⟨p,q,r,a,b,c,shape⟩ := jam obs (show Tri i j k from ⟨ij,ik,jk⟩) start
  obtain ⟨y,f⟩ := partner obs shape
  have bound {x y : α} {p q r a b c : Fin 6} (g : Facing G x y p q r a b c) :
      w (G b) < w (G c) := by
    have low := income gens cl U hU cover obs g w hw mono
    have high := charges gen g w hw
    have bad := lt_of_not_ge (lose x)
    linarith only [low,high,bad]
  have rev : Facing G y x p q a r c b := by
    have flip {z : α} {i j : Fin 6} (h : Split G z p q i j b c) : Split G z p q i j c b := by
      obtain ⟨h,⟨jb,jc,bc⟩,hz,out⟩ := h
      exact ⟨h,⟨jc,jb,bc.symm⟩,hz,fun t => by rw [out];tauto⟩
    exact ⟨flip f.2.1,flip f.1,f.2.2.2.2.1,f.2.2.2.2.2,f.2.2.1,f.2.2.2.1⟩
  exact lt_asymm (bound f) (bound rev)

end OMA.SixHits


namespace OMA.SixHits
open Finset
variable {α : Type*} [DecidableEq α] {G : Fin 6 → Finset α}
variable {x : α}

/-- If a maximum column x misses a generator containing z, z cannot
be present in every generator through x. -/
lemma cross (big : ∀ t, (supp G t).card ≤ (supp G x).card)
    {i : Fin 6} {z : α} (xi : x ∉ G i) (zi : z ∈ G i) :
    ∃ j, x ∈ G j ∧ z ∉ G j := by
  by_contra! h
  have sub : supp G x ⊂ supp G z := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · exact fun j hj => in_supp.mpr (h j (in_supp.mp hj))
    intro eq
    exact xi (in_supp.mp (eq.symm ▸ (in_supp.mpr zi : i ∈ supp G z)))
  exact (big z).not_gt (card_lt_card sub)

/-- At incidence at least four, failure of recovery for a maximum column
forces two nonempty disjoint generators to be the only generators missing x. -/
lemma opposite (bad : Failure G) (big : ∀ t, (supp G t).card ≤ (supp G x).card)
    (hi : 4 ≤ (supp G x).card) :
    ∃ a b, (G a).Nonempty ∧ (G b).Nonempty ∧ Disjoint (G a) (G b) ∧
      ∀ i, x ∉ G i ↔ i = a ∨ i = b := by
  obtain ⟨i,ii⟩ := card_pos.mp (show 0 < (supp G x).card by omega)
  obtain ⟨I,miss,sw⟩ := bad.fail x
  obtain ⟨a,xa,ai,⟨t,ta,nt⟩,_⟩ := sw i (in_supp.mp ii)
  obtain ⟨j,xj,tj⟩ := cross big xa ta
  obtain ⟨b,xb,bi,⟨u,ub,_⟩,bj⟩ := sw j xj
  have ab : a ≠ b := by rintro rfl; exact tj (bj t ta nt)
  have ex (j) : x ∉ G j ↔ j = a ∨ j = b := by
    have le : ({a,b} : Finset (Fin 6)) ⊆ (supp G x)ᶜ := by
      simp [Finset.insert_subset_iff,xa,xb]
    have eq := eq_of_subset_of_card_le le (by simp [card_compl,ab]; omega)
    simpa using (congrArg (j ∈ ·) eq).symm
  have empty : I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    have := (ex k).mp (miss k hk)
    grind only
  refine ⟨a,b,⟨t,ta⟩,⟨u,ub⟩,disjoint_left.mpr ?_,ex⟩
  intro z za zb
  obtain ⟨k,xk,zk⟩ := cross big xa za
  obtain ⟨d,hd,_,_,dk⟩ := sw k xk
  apply zk
  apply dk
  · rcases (ex d).mp hd with rfl|rfl <;> assumption
  simp [empty]

set_option maxHeartbeats 600000 in
/-- For arbitrary monotone weights, at maximum incidence ≥4, charge the
empty row and the single generators to three distinct complement rows. -/
lemma dense {F : Finset (Finset α)}
    (gens : ∀ i, G i ∈ F) (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (hU : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U)
    (big : ∀ t, (supp G t).card ≤ (supp G x).card) (hi : 4 ≤ (supp G x).card)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    ∃ t, Wins F w t := by
  by_contra! lose
  have bad := failure F G gens gen cl U cover w hw mono lose
  obtain ⟨a,b,ha,hb,dis,ex⟩ := opposite bad big hi
  obtain ⟨t,ta⟩ := ha
  obtain ⟨u,ub⟩ := hb
  have many := bad.many a ⟨t,ta⟩
  have diff : ∃ d ∈ G a, supp G t ≠ supp G d := by
    by_contra! h
    have le : (G a).image (supp G) ⊆ {supp G t} := by
      intro A hA
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
      exact mem_singleton.mpr (h z hz).symm
    have := many.trans (card_le_card le)
    simp at this
  obtain ⟨d,da,td⟩ := diff
  have tb : t ∉ G b := disjoint_left.mp dis ta
  have ua : u ∉ G a := disjoint_left.mp dis.symm ub
  have xa := (ex a).mpr (by simp)
  have xb := (ex b).mpr (by simp)
  have hdrop (z) (i) (hz : z ∈ G i) (hx : x ∉ G i) : x ∈ dropRow G z := by
    obtain ⟨j,xj,zj⟩ := cross big hx hz
    exact grow zj xj
  have xt := hdrop t a ta xa
  have xd := hdrop d a da xa
  have xu := hdrop u b ub xb
  have xU := cover _ (represented gens cl _ ⟨x,xt⟩) xt
  have high :
      w ∅ + w (G a) + w (G b) + w (G a ∪ G b) ≤
        ∑ A ∈ F.filter (x ∈ ·), w (A.erase x) := by
    let L := [U, dropRow G t, dropRow G d, dropRow G u]
    have distinct : L.Nodup := by
      have top (z : α) (i : Fin 6) (hz : z ∈ G i) : U ≠ dropRow G z :=
        fun h => misses G z (h ▸ cover _ (gens i) hz)
      have dd (z : α) (hz : z ∈ G a) : dropRow G z ≠ dropRow G u :=
        distinguish (fun h => ua (in_supp.mp (h ▸ (in_supp.mpr hz : a ∈ supp G z))))
      have := top t a ta
      have := top d a da
      have := top u b ub
      have := distinguish td
      have := dd t ta
      have := dd d da
      simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
      grind only
    have sub : L.toFinset ⊆ F.filter (x ∈ ·) := by
      have drop (z) (hz : x ∈ dropRow G z) : dropRow G z ∈ F :=
        represented gens cl _ ⟨x,hz⟩
      intro T h
      simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact mem_filter.mpr ⟨hU,xU⟩
      · exact mem_filter.mpr ⟨drop _ xt,xt⟩
      · exact mem_filter.mpr ⟨drop _ xd,xd⟩
      · exact mem_filter.mpr ⟨drop _ xu,xu⟩
    have bound := sum_le_sum_of_subset_of_nonneg
      (f := fun A => w (A.erase x)) sub (fun A _ _ => hw _)
    rw [List.sum_toFinset _ distinct] at bound
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at bound
    have h1 : w (G a ∪ G b) ≤ w (U.erase x) := mono (subset_erase.mpr
      ⟨union_subset (cover _ (gens a)) (cover _ (gens b)),by simp [xa,xb]⟩)
    have h2 := mono (subset_erase.mpr ⟨grow ua,xa⟩)
    have h3 := mono (empty_subset ((dropRow G d).erase x))
    have h4 := mono (subset_erase.mpr ⟨grow tb,xb⟩)
    linarith only [bound,h1,h2,h3,h4]
  apply lose x
  apply le_trans _ high
  let L := [∅, G a, G b, G a ∪ G b]
  have sub : F.filter (x ∉ ·) ⊆ L.toFinset := by
    intro T h
    obtain ⟨hT,xt⟩ := mem_filter.mp h
    obtain ⟨I,rfl⟩ := gen T hT
    have allow (i) (ii : i ∈ I) : i = a ∨ i = b :=
      (ex i).mp (fun h => xt (mem_biUnion.mpr ⟨i,ii,h⟩))
    have form : I = ∅ ∨ I = {a} ∨ I = {b} ∨ I = {a,b} := by
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
      · right;right;right;ext i; simp only [mem_insert, mem_singleton]; grind only
      · right;left;ext i; simp only [mem_singleton]; grind only
      · right;right;left;ext i; simp only [mem_singleton]; grind only
      · left;ext i; simp only [notMem_empty]; grind only
    rcases form with h|h|h|h <;> simp [h,L,biUnion_insert]
  have h := (sum_le_sum_of_subset_of_nonneg (f := w) sub (fun i _ _ => hw i)).trans
    (upper w hw L)
  simpa only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h

end OMA.SixHits

namespace OMA.SixHits
open Finset

/-- Weighted Frankl for a union-closed family generated by six sets.
The same coordinate need not work for different weights. -/
theorem six_generators {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (G : Fin 6 → Finset α) (gens : ∀ i, G i ∈ F)
    (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (active : ∃ A ∈ F, A.Nonempty)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    ∃ k : α, (∑ A ∈ F.filter (k ∉ ·), w A) ≤
      ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  let U := univ.biUnion G
  have cover (A) (hA : A ∈ F) : A ⊆ U := by
    obtain ⟨I,rfl⟩ := gen A hA
    intro z hz
    obtain ⟨i,_,zi⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,zi⟩
  obtain ⟨A,hA,h⟩ := active
  have ne := h.mono (cover A hA)
  have hU : U ∈ F := represented gens cl _ ne
  obtain ⟨x,_,best⟩ := U.exists_max_image (fun z => (supp G z).card) ne
  have big (z : α) : (supp G z).card ≤ (supp G x).card := by
    by_cases hz : z ∈ U
    · exact best z hz
    have e : supp G z = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun i hi =>
        hz (cover _ (gens i) (in_supp.mp hi))
    simp [e]
  by_cases high : 4 ≤ (supp G x).card
  · exact dense gens gen cl U hU cover big high w hw mono
  by_cases mid : (supp G x).card = 3
  · exact six_middle F G gens gen cl U hU cover
      ⟨x,mid,fun z => (big z).trans mid.le⟩ w hw mono
  exact PhanSix.six_low F G gens gen cl U hU cover ne
    (fun z => (big z).trans (by omega)) w hw mono

/-- Any elementary symmetric layer, including degree zero, is admissible. -/
theorem elementary {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (G : Fin 6 → Finset α) (gens : ∀ i, G i ∈ F)
    (gen : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (active : ∃ A ∈ F, A.Nonempty)
    (m : ℕ) (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : α, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  let w := fun (A : Finset α) => ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i
  have hw (A) : 0 ≤ w A := Finset.sum_nonneg fun B _ => Finset.prod_nonneg fun i _ => hx i
  have mono : Monotone w := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono h) fun B _ _ => Finset.prod_nonneg fun i _ => hx i
  exact six_generators F G gens gen cl active w hw mono

end OMA.SixHits

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro n m _ F G x _ top cl _ gens gen _ _ hx
  obtain ⟨U,hU,size,_⟩ := top
  exact OMA.SixHits.elementary F G gens gen cl ⟨U,hU,Finset.card_pos.mp (by omega)⟩ m x hx
