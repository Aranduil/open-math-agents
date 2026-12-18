import OMAStatements.S_arxiv_1912_03680
import Mathlib

namespace Sextet
open OMA.S_arxiv_1912_03680
abbrev Pt := ℤ × ℤ

-- A forest encoded by a root, its children, and its younger siblings.
inductive F where
  | nil
  | fork (a : Pt) (c d : F)

def F.cells : F → Finset Pt
  | .nil => ∅
  | .fork a c d => insert a (c.cells ∪ d.cells)

def F.roots : F → Finset Pt
  | .nil => ∅
  | .fork a _ d => insert a d.roots

def F.arcs : F → Finset (Pt × Pt)
  | .nil => ∅
  | .fork a c d => (c.arcs ∪ d.arcs) ∪ c.roots.image (fun v => (a,v))

def F.valid : F → Prop
  | .nil => True
  | .fork a c d => (a ∉ c.cells ∪ d.cells) ∧ Disjoint c.cells d.cells ∧ c.valid ∧ d.valid

instance F.decValid (f : F) : Decidable f.valid :=
  match f with
  | .nil => isTrue trivial
  | .fork a c d =>
    letI := c.decValid
    letI := d.decValid
    inferInstanceAs (Decidable (a ∉ c.cells ∪ d.cells ∧ Disjoint c.cells d.cells ∧ c.valid ∧ d.valid))

lemma F.root_sub (f : F) : f.roots ⊆ f.cells := by
  induction f with
  | nil => simp [F.roots, F.cells]
  | fork a c d _ hd =>
    intro x hx
    simp only [F.roots, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp [F.cells]
    · simp [F.cells, hd hx]

lemma F.arc_mem (f : F) (e : Pt × Pt) (he : e ∈ f.arcs) : e.1 ∈ f.cells ∧ e.2 ∈ f.cells := by
  induction f with
  | nil => simp [F.arcs] at he
  | fork a c d hc hd =>
    simp only [F.arcs, Finset.mem_union, Finset.mem_image] at he
    rcases he with (he | he) | ⟨v, hv, rfl⟩
    · obtain ⟨h1,h2⟩ := hc he
      simp [F.cells, h1, h2]
    · obtain ⟨h1,h2⟩ := hd he
      simp [F.cells, h1, h2]
    · simp [F.cells, c.root_sub hv]

lemma F.walk (f : F) (r : Pt → Pt → Prop) (he : ∀ e ∈ f.arcs, r e.1 e.2) (z : Pt)
    (hr : ∀ v ∈ f.roots, Relation.ReflTransGen r z v) :
    ∀ v ∈ f.cells, Relation.ReflTransGen r z v := by
  induction f with
  | nil => simp [F.cells]
  | fork a c d hc hd =>
    have ha := hr a (by simp [F.roots])
    intro v hv
    simp only [F.cells, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hv | hv
    · exact ha
    · apply hc (fun e hh => he e (by simp [F.arcs, hh])) _ v hv
      intro p hp
      exact ha.tail (he (a,p) (by simp [F.arcs, Finset.mem_image, hp]))
    · exact hd (fun e hh => he e (by simp [F.arcs, hh])) (fun p hp => hr p (by simp [F.roots, hp])) v hv

def F.ok (f : F) (S : Finset Pt) : Prop := ∀ e ∈ f.arcs, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

instance (f : F) (S : Finset Pt) : Decidable (f.ok S) :=
  inferInstanceAs (Decidable (∀ e ∈ f.arcs, ¬ (e.1 ∈ S ∧ e.2 ∈ S)))

-- The Boolean flag is false when the roots are forbidden.
def packs (f : F) (b : Bool) : Finset (Finset Pt) :=
  f.cells.powerset.filter (fun S => f.ok S ∧ (b = false → Disjoint S f.roots))

@[simp] lemma mem_packs {f : F} {b : Bool} {S : Finset Pt} :
    S ∈ packs f b ↔ S ⊆ f.cells ∧ f.ok S ∧ (b = false → Disjoint S f.roots) := by
  simp [packs]

def put (a : Pt) (p : Bool) (U V : Finset Pt) : Finset Pt :=
  if p then insert a (U ∪ V) else U ∪ V

lemma put_props {a : Pt} {c d : F} {p : Bool} {U V : Finset Pt}
    (hv : (F.fork a c d).valid) (hu : U ⊆ c.cells) (hw : V ⊆ d.cells) :
    (a ∈ put a p U V ↔ p = true) ∧
    (∀ x ∈ c.cells, x ∈ put a p U V ↔ x ∈ U) ∧
    (∀ x ∈ d.cells, x ∈ put a p U V ↔ x ∈ V) := by
  have ha : a ∉ c.cells ∧ a ∉ d.cells := by simpa only [Finset.mem_union, not_or] using hv.1
  have hd : Disjoint c.cells d.cells := hv.2.1
  refine ⟨?_, ?_, ?_⟩
  · have aU : a ∉ U := fun h => ha.1 (hu h)
    have aV : a ∉ V := fun h => ha.2 (hw h)
    cases p <;> simp [put, aU, aV]
  · intro x hx
    have hne : x ≠ a := fun h => ha.1 (h ▸ hx)
    have hnV : x ∉ V := fun h => (Finset.disjoint_left.mp hd hx) (hw h)
    cases p <;> simp [put, hne, hnV]
  · intro x hx
    have hne : x ≠ a := fun h => ha.2 (h ▸ hx)
    have hnU : x ∉ U := fun h => (Finset.disjoint_right.mp hd hx) (hu h)
    cases p <;> simp [put, hne, hnU]

lemma put_correct {a : Pt} {c d : F} {p b : Bool} {U V : Finset Pt}
    (hv : (F.fork a c d).valid) (hu : U ⊆ c.cells) (hw : V ⊆ d.cells) :
    put a p U V ∈ packs (.fork a c d) b ↔
    U ∈ packs c (!p) ∧ V ∈ packs d b ∧ (p = true → b = true) := by
  obtain ⟨pa, pc, pd⟩ := put_props (p := p) hv hu hw
  have hs : put a p U V ⊆ (F.fork a c d).cells := by
    cases p <;> simp only [put, Bool.false_eq_true, ↓reduceIte, F.cells, Finset.insert_subset_iff, Finset.mem_insert_self, true_and]
    all_goals exact Finset.union_subset_union hu hw |>.trans (Finset.subset_insert _ _)
  have h2 : (F.fork a c d).ok (put a p U V) ↔
      c.ok U ∧ d.ok V ∧ (p = true → Disjoint U c.roots) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨h1, h2⟩ := c.arc_mem e he
        simpa only [pc _ h1, pc _ h2] using h e (by simp [F.arcs, he])
      · intro e he
        obtain ⟨h1, h2⟩ := d.arc_mem e he
        simpa only [pd _ h1, pd _ h2] using h e (by simp [F.arcs, he])
      · intro hp
        rw [Finset.disjoint_right]
        intro v hv
        have hn := h (a,v) (by simp [F.arcs, Finset.mem_image, hv])
        exact fun hU => hn ⟨pa.mpr hp, (pc v (c.root_sub hv)).mpr hU⟩
    · rintro ⟨hc, hd, hr⟩ e he
      simp only [F.arcs, Finset.mem_union, Finset.mem_image] at he
      rcases he with (he | he) | ⟨v, hv, rfl⟩
      · obtain ⟨h1,h2⟩ := c.arc_mem e he
        simpa only [pc _ h1, pc _ h2] using hc e he
      · obtain ⟨h1,h2⟩ := d.arc_mem e he
        simpa only [pd _ h1, pd _ h2] using hd e he
      · rintro ⟨h1,h2⟩
        exact Finset.disjoint_right.mp (hr (pa.mp h1)) hv ((pc _ (c.root_sub hv)).mp h2)
  have h3 : Disjoint (put a p U V) (F.fork a c d).roots ↔ p ≠ true ∧ Disjoint V d.roots := by
    simp only [Finset.disjoint_right, F.roots, Finset.mem_insert, forall_eq_or_imp, pa]
    exact and_congr_right (fun _ => forall_congr' (fun x => forall_congr' (fun hx => not_congr (pd x (d.root_sub hx)))))
  simp only [mem_packs, hs, hu, hw, h2, h3, true_and]
  cases p <;> cases b <;> simp <;> tauto

def joined (a : Pt) (p : Bool) (A B : Finset (Finset Pt)) : Finset (Finset Pt) :=
  (A ×ˢ B).image (fun t => put a p t.1 t.2)

lemma packs_ex {a : Pt} {c d : F} {b : Bool} {S : Finset Pt}
    (hv : (F.fork a c d).valid) : S ∈ packs (.fork a c d) b ↔
    ∃ p U V, U ∈ packs c (!p) ∧ V ∈ packs d b ∧ (p = true → b = true) ∧ put a p U V = S := by
  constructor
  · intro hs
    let p := decide (a ∈ S)
    have hf := (mem_packs.mp hs).1
    have he : put a p (S ∩ c.cells) (S ∩ d.cells) = S := by
      ext x
      have hi : x ∈ S → x = a ∨ x ∈ c.cells ∨ x ∈ d.cells := by
        intro hx
        simpa only [F.cells, Finset.mem_insert, Finset.mem_union] using hf hx
      by_cases ha : a ∈ S
      · simp only [p, decide_eq_true ha, put, ↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        grind
      · have hh : x = a → x ∉ S := by rintro rfl; exact ha
        simp only [p, decide_eq_false ha, put, Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_inter]
        tauto
    rw [← he] at hs
    have hj := (put_correct hv Finset.inter_subset_right Finset.inter_subset_right).mp hs
    exact ⟨p, _, _, hj.1, hj.2.1, hj.2.2, he⟩
  · rintro ⟨p, U, V, hU, hV, hb, rfl⟩
    exact (put_correct hv (mem_packs.mp hU).1 (mem_packs.mp hV).1).mpr ⟨hU,hV,hb⟩

lemma packs_fork {a : Pt} {c d : F} {b : Bool} (hv : (F.fork a c d).valid) :
    packs (.fork a c d) b = joined a false (packs c true) (packs d b) ∪
      (if b then joined a true (packs c false) (packs d true) else ∅) := by
  ext S
  rw [packs_ex hv]
  constructor
  · rintro ⟨p, U, V, hU, hV, hb, rfl⟩
    cases p
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(U,V), Finset.mem_product.mpr ⟨hU,hV⟩, rfl⟩
    · have := hb rfl
      subst b
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(U,V), Finset.mem_product.mpr ⟨hU,hV⟩, rfl⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨U,V⟩, hx, he⟩ := Finset.mem_image.mp h
      obtain ⟨hU,hV⟩ := Finset.mem_product.mp hx
      exact ⟨false, U, V, hU, hV, by simp, he⟩
    · cases b
      · simp at h
      · obtain ⟨⟨U,V⟩, hx, he⟩ := Finset.mem_image.mp h
        obtain ⟨hU,hV⟩ := Finset.mem_product.mp hx
        exact ⟨true, U, V, hU, hV, by simp, he⟩

def weight {R : Type*} [CommSemiring R] (x : R) (A : Finset (Finset Pt)) : R := ∑ S ∈ A, x ^ S.card

lemma sum_put {R : Type*} [CommSemiring R] (x : R) {a : Pt} {c d : F} {p : Bool} {A B : Finset (Finset Pt)}
    (hv : (F.fork a c d).valid) (hA : ∀ U ∈ A, U ⊆ c.cells) (hB : ∀ V ∈ B, V ⊆ d.cells) :
    weight x (joined a p A B) = x ^ p.toNat * (weight x A * weight x B) := by
  have hj : Set.InjOn (fun t : Finset Pt × Finset Pt => put a p t.1 t.2) ↑(A ×ˢ B) := by
    intro ⟨U,V⟩ ht ⟨U',V'⟩ ht' he
    have h := Finset.mem_product.mp (Finset.mem_coe.mp ht)
    have h' := Finset.mem_product.mp (Finset.mem_coe.mp ht')
    obtain ⟨_, hc, hd⟩ := put_props (p := p) hv (hA U h.1) (hB V h.2)
    obtain ⟨_, hc', hd'⟩ := put_props (p := p) hv (hA U' h'.1) (hB V' h'.2)
    change put a p U V = put a p U' V' at he
    congr 1
    · ext y
      constructor
      · intro hy
        have hyC := hA U h.1 hy
        exact (hc' y hyC).mp (he ▸ (hc y hyC).mpr hy)
      · intro hy
        have hyC := hA U' h'.1 hy
        exact (hc y hyC).mp (he.symm ▸ (hc' y hyC).mpr hy)
    · ext y
      constructor
      · intro hy
        have hyD := hB V h.2 hy
        exact (hd' y hyD).mp (he ▸ (hd y hyD).mpr hy)
      · intro hy
        have hyD := hB V' h'.2 hy
        exact (hd y hyD).mp (he.symm ▸ (hd' y hyD).mpr hy)
  rw [weight, joined, Finset.sum_image hj, Finset.sum_product]
  calc
    _ = ∑ U ∈ A, ∑ V ∈ B, x ^ p.toNat * (x ^ U.card * x ^ V.card) := by
      apply Finset.sum_congr rfl
      intro U hU
      apply Finset.sum_congr rfl
      intro V hV
      have hc := Finset.card_union_of_disjoint (hv.2.1.mono (hA U hU) (hB V hV))
      have ha : a ∉ U ∪ V := fun h => hv.1 (Finset.union_subset_union (hA U hU) (hB V hV) h)
      cases p <;> simp [put, ha, hc, pow_add, pow_succ', Finset.card_insert_of_notMem]
    _ = _ := by
      simp only [weight]
      rw [Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum]

def F.value {R : Type*} [CommSemiring R] (x : R) : F → Bool → R
  | .nil, _ => 1
  | .fork _ c d, b => c.value x true * d.value x b +
    if b then x * c.value x false * d.value x true else 0

lemma value_eq {R : Type*} [CommSemiring R] (x : R) (f : F) (hv : f.valid) (b : Bool) :
    weight x (packs f b) = f.value x b := by
  induction f generalizing b with
  | nil => simp [weight, packs, F.cells, F.roots, F.arcs, F.ok, F.value]
  | fork a c d hc hd =>
    have aux (p b : Bool) := sum_put x (p := p) (A := packs c (!p)) (B := packs d b) hv
      (fun U hU => (mem_packs.mp hU).1) (fun V hV => (mem_packs.mp hV).1)
    rw [packs_fork hv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, F.value, add_zero]
      simpa [hc hv.2.2.1, hd hv.2.2.2] using aux false false
    · have hh : Disjoint (joined a false (packs c true) (packs d true)) (joined a true (packs c false) (packs d true)) := by
        rw [Finset.disjoint_left]
        intro S h h'
        obtain ⟨⟨U,V⟩, h1, h2⟩ := Finset.mem_image.mp h
        obtain ⟨⟨Y,Z⟩, h3, h4⟩ := Finset.mem_image.mp h'
        obtain ⟨hU,hV⟩ := Finset.mem_product.mp h1
        obtain ⟨hY,hZ⟩ := Finset.mem_product.mp h3
        have hn := (put_props (p := false) hv (mem_packs.mp hU).1 (mem_packs.mp hV).1).1
        have hp := (put_props (p := true) hv (mem_packs.mp hY).1 (mem_packs.mp hZ).1).1
        change put a false U V = S at h2
        change put a true Y Z = S at h4
        exact Bool.false_ne_true (hn.mp (h2.symm ▸ h4 ▸ hp.mpr rfl))
      simp only [↓reduceIte, F.value]
      have hsum := Finset.sum_union (f := fun S => x ^ S.card) hh
      change weight x (_ ∪ _) = weight x _ + weight x _ at hsum
      have hf := aux false true
      have ht := aux true true
      simp at hf ht
      rw [hsum, hf, ht]
      simp [hc hv.2.2.1, hd hv.2.2.2, mul_assoc]

-- Three rotated branches, each ending in two zigzag paths.
def path (r : Pt → Pt) (l : List Pt) : F :=
  l.foldr (fun p f => F.fork (r p) f F.nil) F.nil

def upper : List Pt := [(3,0), (5,-1), (6,0), (8,-1), (9,0), (11,-1), (12,0), (14,-1), (15,0), (17,-1)]
def lower : List Pt := [(3,-3), (5,-4), (6,-6), (8,-7), (9,-9), (11,-10), (12,-12), (14,-13), (15,-15), (17,-16)]

def paths (r : Pt → Pt) : F :=
  match upper with
  | [] => path r lower
  | p :: ps => F.fork (r p) (path r ps) (path r lower)
def branch (r : Pt → Pt) (d : F) : F := F.fork (r (2,-1)) (paths r) d

def rot (x : Pt) : Pt := (-x.1-x.2, x.1)
def rot' (x : Pt) : Pt := (x.2, -x.1-x.2)
def tree : F := F.fork (0,0) (branch id (branch rot (branch rot' F.nil))) F.nil

def H : Finset Pt := tree.cells

-- Every cell is covered internally by the same global matching.
def alt : Finset Pt :=
  insert (0,0) (({(3,0), (6,0), (9,0), (12,0), (15,0), (3,-3), (6,-6), (9,-9), (12,-12), (15,-15)} : Finset Pt).biUnion
    fun p => {p, rot p, rot' p})

def ma (a : Pt) : Finset (Pt × Pt) :=
  if a ∈ alt then {(a + (1,-1), a + (1,0)), (a + (-1,1), a + (0,1)), (a + (-1,0), a + (0,-1))}
  else {(a + (0,1), a + (1,0)), (a + (-1,0), a + (-1,1)), (a + (0,-1), a + (1,-1))}

def M : Finset (Pt × Pt) := H.biUnion ma

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma valid_tree : tree.valid := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma geo : H.Nonempty ∧ (∀ c ∈ H, 3 ∣ c.1-c.2) ∧
    2 * (verts H).card + 2 * H.card = (dedges H).card + 2 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma adjacent_tree : ∀ c ∈ H, ∀ d ∈ H, c ≠ d →
    (¬ Disjoint (corners c) (corners d) ↔ (c,d) ∈ tree.arcs ∨ (d,c) ∈ tree.arcs) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma arc_dirs : ∀ e ∈ tree.arcs, e.2 - e.1 ∈ cellDir ∧ e.1 - e.2 ∈ cellDir := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma matching_data : M ⊆ dedges H ∧
    (∀ c ∈ H, ∀ e ∈ M, e.1 ∈ corners c ↔ e.2 ∈ corners c) ∧
    (∀ v ∈ verts H, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card = 1) := by decide +kernel

def adjacent (x y : Pt) : Prop := x ∈ H ∧ y ∈ H ∧ y - x ∈ cellDir ∧ x - y ∈ cellDir

instance : Std.Symm adjacent := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩⟩

set_option maxRecDepth 10000 in
lemma hex : IsHexagonalSystem H := by
  refine ⟨geo.1, geo.2.1, ?_, geo.2.2⟩
  have hwalk : ∀ v ∈ H, Relation.ReflTransGen adjacent (0,0) v := by
    apply tree.walk
    · intro e he
      have hm := tree.arc_mem e he
      exact ⟨hm.1, hm.2, arc_dirs e he⟩
    · intro v hv
      have hh : v = (0,0) := by simpa only [tree, F.roots, Finset.mem_insert, Finset.notMem_empty, or_false] using hv
      subst v
      exact .refl
  intro c hc d hd
  have hr : Relation.ReflTransGen adjacent c d := (symm (hwalk c hc)).trans (hwalk d hd)
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.2.1, h.2.2.1⟩) c d hr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma res_iff (S : Finset Pt) : IsResonant H S ↔
    S ⊆ H ∧ (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (corners c) (corners d)) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hS, hD⟩
    refine ⟨hS, hD, M.filter (fun e => e.1 ∉ verts S ∧ e.2 ∉ verts S), ?_, ?_, ?_⟩
    · exact (Finset.filter_subset _ _).trans matching_data.1
    · exact fun e he => (Finset.mem_filter.mp he).2
    · intro v hv hvS
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (matching_data.2.2 v hv)
      have hmem : e ∈ M ∧ (e.1 = v ∨ e.2 = v) := by
        apply Finset.mem_filter.mp
        rw [he]
        simp
      have eqv : e.1 ∈ verts S ↔ e.2 ∈ verts S := by
        simp only [verts, Finset.mem_biUnion]
        constructor
        · rintro ⟨c, hc, hh⟩
          exact ⟨c, hc, (matching_data.2.1 c (hS hc) e hmem.1).mp hh⟩
        · rintro ⟨c, hc, hh⟩
          exact ⟨c, hc, (matching_data.2.1 c (hS hc) e hmem.1).mpr hh⟩
      have hout : e.1 ∉ verts S ∧ e.2 ∉ verts S := by
        rcases hmem.2 with hl | hr
        · exact ⟨fun hh => hvS (hl ▸ hh), fun hh => hvS (hl ▸ eqv.mpr hh)⟩
        · exact ⟨fun hh => hvS (hr ▸ eqv.mp hh), fun hh => hvS (hr ▸ hh)⟩
      refine ⟨e, ⟨Finset.mem_filter.mpr ⟨hmem.1, hout⟩, hmem.2⟩, ?_⟩
      rintro f ⟨hf, hfv⟩
      have h' : f ∈ M.filter (fun e => e.1 = v ∨ e.2 = v) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hfv⟩
      simpa only [he, Finset.mem_singleton] using h'

set_option maxRecDepth 10000 in
lemma res_packs (S : Finset Pt) : IsResonant H S ↔ S ∈ packs tree true := by
  rw [res_iff, mem_packs]
  simp only [Bool.true_eq_false, false_implies, and_true]
  constructor
  · rintro ⟨hS, hD⟩
    refine ⟨hS, ?_⟩
    intro e he h
    have hm := tree.arc_mem e he
    have hne : e.1 ≠ e.2 := by
      intro hh
      have g := (arc_dirs e he).1
      rw [hh, sub_self] at g
      exact (by decide : (0 : Pt) ∉ cellDir) g
    exact ((adjacent_tree e.1 hm.1 e.2 hm.2 hne).mpr (Or.inl (Prod.eta e ▸ he))) (hD e.1 h.1 e.2 h.2 hne)
  · rintro ⟨hS, ho⟩
    refine ⟨hS, ?_⟩
    intro c hc d hd hne
    by_contra hh
    rcases (adjacent_tree c (hS hc) d (hS hd) hne).mp hh with he | he
    · exact ho (c,d) he ⟨hc,hd⟩
    · exact ho (d,c) he ⟨hd,hc⟩

open Polynomial

set_option maxRecDepth 10000 in
lemma s_coeff (k : ℕ) (hk : k ≠ 0) : s H k = (tree.value (X : Polynomial ℕ) true).coeff k := by
  rw [← value_eq X tree valid_tree true, weight, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole, s, if_neg hk]
  have he : {S | IsResonant H S ∧ S.card = k} = ↑((packs tree true).filter (fun S => k = S.card)) := by
    ext S
    simp [res_packs, eq_comm]
  simp only [he, Set.ncard_coe_finset, Nat.cast_id]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma poly (x : ℕ[X]) : tree.value x true =
    let A := 1 + 9*x + 28*x^2 + 35*x^3 + 15*x^4 + x^5
    let B := 1 + 10*x + 36*x^2 + 56*x^3 + 35*x^4 + 6*x^5
    (B^2 + x*A^2)^3 + x*B^6 := by
  simp only [tree, branch, paths, path, upper, lower, List.foldr_cons, List.foldr_nil, F.value,
    ↓reduceIte, Bool.false_eq_true, mul_one, add_zero]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma fail : (tree.value (X : ℕ[X]) true).coeff 31 * (tree.value (X : ℕ[X]) true).coeff 33 >
    (tree.value (X : ℕ[X]) true).coeff 32 ^ 2 := by
  rw [poly]
  ring_nf
  norm_num [coeff_add, coeff_X, coeff_X_pow, coeff_one, coeff_natCast_mul, coeff_mul_natCast]

end Sextet

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_03680.main) := by
  intro h
  have hh := h Sextet.H Sextet.hex 31
  rw [Sextet.s_coeff 31 (by decide), Sextet.s_coeff 32 (by decide), Sextet.s_coeff 33 (by decide)] at hh
  exact (not_le_of_gt Sextet.fail) hh
