import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Marker obstructions on the arithmetic-progression table

Each vector v is a matching written by its second coordinate. In Fin 7,
2 - i - v i recovers the third coordinate because the sum is 9. The scan
below checks coverage of all matchings. Removing the prescribed one leaves
a nine-subset search. Both obligations have bounded quantifiers throughout.

The matching scan, fibres, and rows are adapted from @drdedge's reduction
lefttosolve2/open-math-agents PR #417091 (Apache-2.0), adapting PR #396481.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Finset

/-- Numerical sieve. The ten-set contains the prescribed matching p. On the
other nine choices, test only incidence counts and the two purity conditions.
The six retained pairs of counts are (1,6), (2,5), (2,6), (3,4), (3,5), (3,6),
with four-user count first, then the three-user count. -/
def H1 : Prop :=
  let C := Fin 7 × Fin 7 × Fin 7
  let V : List (Fin 7 → Fin 7) :=
    [![5,3,1,6,4,2,0],![3,4,6,1,5,2,0],![4,2,5,6,1,3,0],![4,6,1,2,5,3,0],
    ![3,6,2,5,1,4,0],![5,2,6,1,3,4,0],![3,5,2,6,4,0,1],![4,2,6,3,5,0,1],
    ![5,2,4,6,0,3,1],![6,4,2,0,5,3,1],![3,5,6,2,0,4,1],![5,2,6,3,0,4,1],
    ![6,2,3,5,0,4,1],![5,3,6,0,2,4,1],![4,5,1,6,3,0,2],![3,6,4,1,5,0,2],
    ![4,6,1,3,5,0,2],![6,3,1,4,5,0,2],![3,4,5,6,0,1,2],![4,6,3,0,5,1,2],
    ![5,6,1,3,0,4,2],![6,3,5,0,1,4,2],![4,6,1,5,2,0,3],![6,2,5,1,4,0,3],
    ![5,2,6,4,0,1,3],![5,6,2,0,4,1,3],![6,4,1,5,0,2,3],![4,5,6,0,1,2,3]]
  let row (v : Fin 7 → Fin 7) i : C := (i,v i,2-i-v i)
  let p := ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List C).toFinset
  let D := (V.map fun v => univ.image (row v)).toFinset
  ∀ b ∈ (D.erase p).powersetCard 9,
  let g := insert p b
  let U := g.biUnion id
  let u z := g.filter fun l => z ∈ l
  let n z := (u z).card
  let T r := U.filter fun z => n z = r
  let A := T 4
  let B := T 3
  let X (z w : C) := z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2
  (∀ z ∈ U, n z ≤ 4) →
  58 + (T 1).card ≤ 2 * U.card →
  A.card ≤ 4 → B.card ≤ 6 →
  A.card + B.card ≤ 9 → 3*A.card + B.card ≤ 15 →
  (∀ z ∈ A, ∀ w ∈ A, Disjoint (u z) (u w) ∨ 3 ≤ (u z ∩ u w).card) →
  (∀ z ∈ A, ∀ w ∈ A, z ≠ w → ¬ X z w) →
  4 ≤ B.card ∧ B.card ≤ 6 ∧ 1 ≤ A.card ∧ A.card ≤ 3 ∧ 7 ≤ A.card + B.card

/-- Local obstruction. Only the per-cell cap and the profile from the sieve
are required. Label the six markers 0 through 5. S lists the heavy cells
without duplication, P lists their possible masks, and L builds all
injective placements that respect coordinate clashes. For each row and
marker, allow a separate light witness if it avoids every heavy cell that
carries this marker. -/
def H2 : Prop :=
  let C := Fin 7 × Fin 7 × Fin 7
  let V : List (Fin 7 → Fin 7) :=
    [![5,3,1,6,4,2,0],![3,4,6,1,5,2,0],![4,2,5,6,1,3,0],![4,6,1,2,5,3,0],
    ![3,6,2,5,1,4,0],![5,2,6,1,3,4,0],![3,5,2,6,4,0,1],![4,2,6,3,5,0,1],
    ![5,2,4,6,0,3,1],![6,4,2,0,5,3,1],![3,5,6,2,0,4,1],![5,2,6,3,0,4,1],
    ![6,2,3,5,0,4,1],![5,3,6,0,2,4,1],![4,5,1,6,3,0,2],![3,6,4,1,5,0,2],
    ![4,6,1,3,5,0,2],![6,3,1,4,5,0,2],![3,4,5,6,0,1,2],![4,6,3,0,5,1,2],
    ![5,6,1,3,0,4,2],![6,3,5,0,1,4,2],![4,6,1,5,2,0,3],![6,2,5,1,4,0,3],
    ![5,2,6,4,0,1,3],![5,6,2,0,4,1,3],![6,4,1,5,0,2,3],![4,5,6,0,1,2,3]]
  let row (v : Fin 7 → Fin 7) i : C := (i,v i,2-i-v i)
  let p := ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List C).toFinset
  let D := (V.map fun v => univ.image (row v)).toFinset
  ∀ b ∈ (D.erase p).powersetCard 9,
  let g := insert p b
  let U := g.biUnion id
  let u z := g.filter fun l => z ∈ l
  let n z := (u z).card
  let T r := U.filter fun z => n z = r
  let A := T 4
  let B := T 3
  (∀ z ∈ U, n z ≤ 4) →
  4 ≤ B.card ∧ B.card ≤ 6 ∧ 1 ≤ A.card ∧ A.card ≤ 3 ∧ 7 ≤ A.card + B.card →
  let X (z w : C) := z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2
  let S := ((V.flatMap fun v => (List.finRange 7).map (row v)).dedup.filter
    fun z => n z == 4 || n z == 3)
  let P (z : C) : List (Finset (Fin 6)) :=
    if n z = 4 then [{1,2,3},{2,0,4},{0,1,5}]
    else [{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}]
  let L := S.foldr (fun z ts => (P z).flatMap fun m =>
    (ts.filter fun t => t.all fun q => decide
      (m ≠ q.2 ∧ (X z q.1 → Disjoint m q.2))).map fun t => (z,m)::t)
      ([[]] : List (List (C × Finset (Fin 6))))
  ∀ t ∈ L, (∀ l ∈ g, ∀ i : Fin 6, ∃ z ∈ l,
    (n z ≤ 2 ∧ ∀ q ∈ t, i ∈ q.2 → ¬ X z q.1) ∨
    ∃ q ∈ t, z = q.1 ∧ i ∈ q.2) → False


/-- Soundness of a row-by-row perfect matching search. The tail of a
partial assignment already uses distinct second and third coordinates. -/
lemma scan_sound
    {l : Finset (Fin 7 × Fin 7 × Fin 7)}
    (first : l.image Prod.fst = univ)
    (inj : ∀ p : (Fin 7 × Fin 7 × Fin 7) → Fin 7, l.image p = univ → Set.InjOn p ↑l)
    (second : l.image (fun z => z.2.1) = univ)
    (third : l.image (fun z => z.2.2) = univ)
    (rows : Fin 7 → List (Fin 7 × Fin 7 × Fin 7))
    (V : List (Fin 7 → Fin 7))
    (cover : ∀ z ∈ l, z ∈ rows z.1) (todo : List (Fin 7)) (a : List (Fin 7 × Fin 7 × Fin 7))
    (nd : todo.Nodup)
    (keep : ∀ z ∈ a, z ∈ l ∧ z.1 ∉ todo)
    (missing : ∀ z ∈ l, z ∈ a ∨ z.1 ∈ todo) :
    let row (v : Fin 7 → Fin 7) (i : Fin 7) := (i,v i,2-i-v i)
    todo.foldr (fun i next b => (rows i).all fun z =>
      if b.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)
      then next (z::b) else true)
      (fun b => V.any fun v => (List.finRange 7).map (row v) == b) a = true →
    l ∈ (V.map fun v => univ.image (row v)).toFinset := by
  intro row ok
  induction todo generalizing a with
  | nil =>
    rw [List.foldr_nil,List.any_eq_true] at ok
    obtain ⟨v,hv,e⟩ := ok
    have eq : (List.finRange 7).map (row v) = a := eq_of_beq e
    subst a
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨v,hv,?_⟩
    ext z
    have iff := (show z ∈ (List.finRange 7).map (row v) ↔ z ∈ l from
      ⟨fun hz => (keep _ hz).1,fun hz => (missing _ hz).resolve_right (by simp)⟩)
    simpa using iff
  | cons i todo ih =>
    have hi : i ∈ l.image Prod.fst := by rw [first]; exact mem_univ _
    obtain ⟨z,hz,zi⟩ := mem_image.mp hi
    have adm : a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨wl,out⟩ := keep w hw
      have ne : z ≠ w := fun e => out (List.mem_cons.mpr (.inl (e ▸ zi)))
      have h : z.2.1 ≠ w.2.1 := fun e => ne (inj _ second hz wl e)
      have k : z.2.2 ≠ w.2.2 := fun e => ne (inj _ third hz wl e)
      simp [h,k]
    rw [List.foldr_cons,List.all_eq_true] at ok
    have go := ok z (by rw [← zi]; exact cover _ hz)
    rw [if_pos adm] at go
    obtain ⟨hd,nd'⟩ := List.nodup_cons.mp nd
    refine ih (z::a) nd' ?_ ?_ go
    · intro w hw
      rcases List.mem_cons.mp hw with heq|wa
      · subst w; exact ⟨hz,by rw [zi];exact hd⟩
      exact ⟨(keep _ wa).1,fun h' => (keep _ wa).2 (List.mem_cons.mpr (.inr h'))⟩
    intro w wl
    rcases missing _ wl with wa|wi
    · exact .inl (List.mem_cons.mpr (.inr wa))
    rcases List.mem_cons.mp wi with eq|wi
    · exact .inl (List.mem_cons.mpr (.inl (inj _ first wl hz (eq.trans zi.symm))))
    exact .inr wi

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma listed
    (l : Finset (Fin 7 × Fin 7 × Fin 7))
    (fit : (∀ z ∈ l, z.1.val + z.2.1.val + z.2.2.val = 9) ∧ l.card = 7 ∧
      l.image Prod.fst = univ ∧ l.image (fun z => z.2.1) = univ ∧
      l.image (fun z => z.2.2) = univ) :
    let C := Fin 7 × Fin 7 × Fin 7
    let V : List (Fin 7 → Fin 7) :=
    [![5,3,1,6,4,2,0],![3,4,6,1,5,2,0],![4,2,5,6,1,3,0],![4,6,1,2,5,3,0],
    ![3,6,2,5,1,4,0],![5,2,6,1,3,4,0],![3,5,2,6,4,0,1],![4,2,6,3,5,0,1],
    ![5,2,4,6,0,3,1],![6,4,2,0,5,3,1],![3,5,6,2,0,4,1],![5,2,6,3,0,4,1],
    ![6,2,3,5,0,4,1],![5,3,6,0,2,4,1],![4,5,1,6,3,0,2],![3,6,4,1,5,0,2],
    ![4,6,1,3,5,0,2],![6,3,1,4,5,0,2],![3,4,5,6,0,1,2],![4,6,3,0,5,1,2],
    ![5,6,1,3,0,4,2],![6,3,5,0,1,4,2],![4,6,1,5,2,0,3],![6,2,5,1,4,0,3],
    ![5,2,6,4,0,1,3],![5,6,2,0,4,1,3],![6,4,1,5,0,2,3],![4,5,6,0,1,2,3]]
    let row (v : Fin 7 → Fin 7) i : C := (i,v i,2-i-v i)
    l ∈ (V.map fun v => univ.image (row v)).toFinset := by
  intro C V row
  obtain ⟨total,seven,x,y,z⟩ := fit
  have inj (p : C → Fin 7) (hp : l.image p = univ) : Set.InjOn p ↑l := by
    apply card_image_iff.mp
    rw [hp,card_univ,Fintype.card_fin,seven]
  let rows : Fin 7 → List C := ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,2,6),(1,3,5),(1,4,4),(1,5,3),(1,6,2)],
  [(2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2),(2,6,1)],
  [(3,0,6),(3,1,5),(3,2,4),(3,3,3),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,4,1),(4,5,0)],
  [(5,0,4),(5,1,3),(5,2,2),(5,3,1),(5,4,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
  have cover : ∀ t ∈ l, t ∈ rows t.1 := by
    rintro ⟨i,j,k⟩ h
    exact (by decide +kernel : ∀ a b c : Fin 7, a.val + b.val + c.val = 9 →
      (a,b,c) ∈ rows a) i j k (total _ h)
  refine scan_sound x inj y z rows V cover [6,5,4,3,2,1,0] [] (by decide +kernel)
    (by simp) (fun t _ => .inr ((by decide +kernel : ∀ i : Fin 7, i ∈
      ([6,5,4,3,2,1,0] : List (Fin 7))) t.1)) ?_
  decide +kernel


/-- A fold over a duplicate-free support retains any compatible palette placement.
The list need only describe the heavy cells. -/
lemma extend_palette {C : Type} [DecidableEq C]
    (X : C → C → Prop) [DecidableRel X]
    (P : C → List (Finset (Fin 6)))
    (F : C → Finset (ℝ × ℝ)) (φ : Fin 6 → ℝ × ℝ)
    (S : List C) (nd : S.Nodup)
    (labels : ∀ z ∈ S, ∃ m ∈ P z, m.image φ = F z ∧ 2 ≤ (F z).card)
    (sep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → (F z ∩ F w).card ≤ 1)
    (free : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → X z w → Disjoint (F z) (F w)) :
    ∃ t ∈ S.foldr (fun z ts => (P z).flatMap fun m =>
      (ts.filter fun t => t.all fun q => decide
        (m ≠ q.2 ∧ (X z q.1 → Disjoint m q.2))).map fun t => (z,m)::t)
        ([[]] : List (List (C × Finset (Fin 6)))),
    (∀ q ∈ t, q.1 ∈ S ∧ q.2.image φ = F q.1) ∧
      ∀ z ∈ S, ∃ q ∈ t, z = q.1 := by
  induction S with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have up : ∀ w ∈ zs, w ∈ z :: zs := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨tail,mem,correct,full⟩ := ih nd'
      (fun w hw => labels w (up _ hw))
      (fun w hw x hx => sep w (up _ hw) x (up _ hx))
      (fun w hw x hx => free w (up _ hw) x (up _ hx))
    have hz : z ∈ z :: zs := List.mem_cons_self
    obtain ⟨m,hm,image,large⟩ := labels z hz
    refine ⟨(z,m)::tail,?_,?_,?_⟩
    · rw [List.foldr_cons,List.mem_flatMap]
      refine ⟨m,hm,List.mem_map.mpr ⟨tail,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩⟩
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨inside,eq⟩ := correct q hq
      have ne : z ≠ q.1 := fun e => fresh (e.symm ▸ inside)
      apply decide_eq_true
      constructor
      · intro same
        have small := sep z hz q.1 (up _ inside) ne
        rw [← image, same, eq, inter_self] at small
        rw [← image, same, eq] at large
        omega
      intro clash
      have d := free z hz q.1 (up _ inside) ne clash
      rw [← image, ← eq] at d
      exact disjoint_left.mpr fun i ai bi =>
        disjoint_left.mp d (mem_image_of_mem φ ai) (mem_image_of_mem φ bi)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact ⟨hz,image⟩
      exact ⟨up _ (correct q h).1,(correct q h).2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨q,hq,e⟩ := full _ h
    exact ⟨q,List.mem_cons_of_mem _ hq,e⟩

lemma six {a b c d e h : ℝ × ℝ}
    (distinct : ({a,b,c,d,e,h} : Finset (ℝ × ℝ)).card = 6) :
    let φ : Fin 6 → ℝ × ℝ := ![a,b,c,d,e,h]
    Function.Injective φ ∧ ∀ i, φ i ∈ ({a,b,c,d,e,h} : Finset (ℝ × ℝ)) := by
  intro φ
  have im : (univ.image φ) = {a,b,c,d,e,h} := by
    ext p
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [φ]
    intro hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  have inj : Set.InjOn φ ↑(univ : Finset (Fin 6)) := by
    apply card_image_iff.mp
    rw [im, distinct, card_univ, Fintype.card_fin]
  exact ⟨fun _ _ => inj (mem_univ _) (mem_univ _),fun i =>
    im ▸ mem_image_of_mem φ (mem_univ i)⟩


/-- Forget low-cell labels consistently with every individual coverage request.
A three- or four-user witness is stored. A lighter witness can survive only
if it avoids every stored cell carrying the same marker. -/
lemma chart_obstruction (g : Finset (Finset (Fin 7 × Fin 7 × Fin 7)))
    (cells : List (Fin 7 × Fin 7 × Fin 7)) (cover : ∀ l ∈ g, ∀ z ∈ l, z ∈ cells) :
  let C := Fin 7 × Fin 7 × Fin 7
  let U := g.biUnion id
  let u z := g.filter fun l => z ∈ l
  let n z := (u z).card
  let T r := U.filter fun z => n z = r
  let A := T 4
  let B := T 3
  let X (z w : C) := z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2
  (∀ z ∈ U, n z ≤ 4) →
  (∃ (f : C → Finset (ℝ × ℝ)) (a b c d e h : ℝ × ℝ),
    ({a,b,c,d,e,h} : Finset (ℝ × ℝ)).card = 6 ∧
    (∀ z ∈ A, f z = {b,c,d} ∨ f z = {c,a,e} ∨ f z = {a,b,h}) ∧
    (∀ z ∈ B, f z = {a,d} ∨ f z = {b,e} ∨ f z = {c,h} ∨ f z = {d,e} ∨ f z = {d,h} ∨ f z = {e,h}) ∧
    (∀ z ∈ U, ∀ w ∈ U, z ≠ w → (f z ∩ f w).card ≤ 1) ∧
    (∀ z ∈ U, ∀ w ∈ U, z ≠ w → X z w → Disjoint (f z) (f w)) ∧
    (∀ l ∈ g, ∀ p ∈ ({a,b,c,d,e,h} : Finset (ℝ × ℝ)), ∃ z ∈ l, p ∈ f z)) →
  (let S := cells.dedup.filter fun z => n z == 4 || n z == 3
  let P (z : C) : List (Finset (Fin 6)) :=
    if n z = 4 then [{1,2,3},{2,0,4},{0,1,5}]
    else [{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}]
  let L := S.foldr (fun z ts => (P z).flatMap fun m =>
    (ts.filter fun t => t.all fun q => decide
      (m ≠ q.2 ∧ (X z q.1 → Disjoint m q.2))).map fun t => (z,m)::t)
      ([[]] : List (List (C × Finset (Fin 6))))
  ∀ t ∈ L, (∀ l ∈ g, ∀ i : Fin 6, ∃ z ∈ l,
    (n z ≤ 2 ∧ ∀ q ∈ t, i ∈ q.2 → ¬ X z q.1) ∨
    ∃ q ∈ t, z = q.1 ∧ i ∈ q.2) → False) → False := by
  intro C U u n T A B X cap chart reject
  let S := cells.dedup.filter fun z => n z == 4 || n z == 3
  let P (z : C) : List (Finset (Fin 6)) :=
    if n z = 4 then [{1,2,3},{2,0,4},{0,1,5}]
    else [{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}]
  obtain ⟨f,a,b,c,d,e,h,distinct,four,three,meet,avoid,hit⟩ := chart
  let φ : Fin 6 → ℝ × ℝ := ![a,b,c,d,e,h]
  obtain ⟨inj,inside⟩ := six distinct
  have live (z : C) (hz : z ∈ S) : z ∈ U := by
    have pos : (u z).card ≠ 0 := by
      simp [S] at hz
      change n z ≠ 0
      omega
    simpa [u,U] using pos
  have labels : ∀ z ∈ S, ∃ m ∈ P z, m.image φ = f z ∧ 2 ≤ (f z).card := by
    intro z hz
    have hU := live z hz
    have big (m : Finset (Fin 6)) (image : m.image φ = f z) (sz : 2 ≤ m.card) :
        2 ≤ (f z).card := by rw [← image,card_image_of_injective _ inj];exact sz
    have pick : ∃ m ∈ P z, m.image φ = f z := by
      by_cases e4 : n z = 4
      · rw [show P z = [{1,2,3},{2,0,4},{0,1,5}] by simp [P,e4]]
        rcases four z (mem_filter.mpr ⟨hU,e4⟩) with eq|eq|eq
        · exact ⟨{1,2,3},by simp,by simp [φ,eq]⟩
        · exact ⟨{2,0,4},by simp,by simp [φ,eq]⟩
        · exact ⟨{0,1,5},by simp,by simp [φ,eq]⟩
      have e3 : n z = 3 := by simp [S] at hz; omega
      rw [show P z = [{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}] by simp [P,e4]]
      rcases three z (mem_filter.mpr ⟨hU,e3⟩) with eq|eq|eq|eq|eq|eq
      · exact ⟨{0,3},by simp,by simp [φ,eq]⟩
      · exact ⟨{1,4},by simp,by simp [φ,eq]⟩
      · exact ⟨{2,5},by simp,by simp [φ,eq]⟩
      · exact ⟨{3,4},by simp,by simp [φ,eq]⟩
      · exact ⟨{3,5},by simp,by simp [φ,eq]⟩
      · exact ⟨{4,5},by simp,by simp [φ,eq]⟩
    obtain ⟨m,hm,eq⟩ := pick
    refine ⟨m,hm,eq,big m eq ?_⟩
    have bound : ∀ q ∈ P z, 2 ≤ q.card := by
      unfold P
      split <;> decide +kernel
    exact bound m hm
  have nd : S.Nodup := (List.nodup_dedup _).filter _
  obtain ⟨t,ht,valid,full⟩ := extend_palette X P f φ S nd labels
    (fun z hz w hw => meet z (live _ hz) w (live _ hw))
    (fun z hz w hw => avoid z (live _ hz) w (live _ hw))
  apply reject t ht
  intro l hl i
  obtain ⟨z,hz,p⟩ := hit l hl (φ i) (inside i)
  have zu : z ∈ U := mem_biUnion.mpr ⟨l,hl,hz⟩
  refine ⟨z,hz,?_⟩
  by_cases low : n z ≤ 2
  · refine .inl ⟨low,?_⟩
    intro q hq iq x
    obtain ⟨hq',eq⟩ := valid q hq
    have ne : z ≠ q.1 := by
      intro eq'
      rw [eq'] at low
      simp [S] at hq'
      omega
    have dis := avoid z zu q.1 (live _ hq') ne x
    exact disjoint_left.mp dis p (eq ▸ mem_image_of_mem φ iq)
  have hi := cap z zu
  have zs : z ∈ S := by
    simp [S,cover l hl z hz]
    omega
  obtain ⟨q,hq,eq⟩ := full _ zs
  refine .inr ⟨q,hq,eq,?_⟩
  have val := (valid q hq).2
  rw [eq, ← val] at p
  obtain ⟨j,hj,e⟩ := mem_image.mp p
  exact inj e ▸ hj

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro profiles noPlacement
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3
  intro g clash used users tier ten fit cap slots four three heavy edges pure free chart pivot
  let C := Fin 7 × Fin 7 × Fin 7
  let V : List (Fin 7 → Fin 7) :=
    [![5,3,1,6,4,2,0],![3,4,6,1,5,2,0],![4,2,5,6,1,3,0],![4,6,1,2,5,3,0],
    ![3,6,2,5,1,4,0],![5,2,6,1,3,4,0],![3,5,2,6,4,0,1],![4,2,6,3,5,0,1],
    ![5,2,4,6,0,3,1],![6,4,2,0,5,3,1],![3,5,6,2,0,4,1],![5,2,6,3,0,4,1],
    ![6,2,3,5,0,4,1],![5,3,6,0,2,4,1],![4,5,1,6,3,0,2],![3,6,4,1,5,0,2],
    ![4,6,1,3,5,0,2],![6,3,1,4,5,0,2],![3,4,5,6,0,1,2],![4,6,3,0,5,1,2],
    ![5,6,1,3,0,4,2],![6,3,5,0,1,4,2],![4,6,1,5,2,0,3],![6,2,5,1,4,0,3],
    ![5,2,6,4,0,1,3],![5,6,2,0,4,1,3],![6,4,1,5,0,2,3],![4,5,6,0,1,2,3]]
  let row (v : Fin 7 → Fin 7) i : C := (i,v i,2-i-v i)
  let p := ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List C).toFinset
  let D := (V.map fun v => univ.image (row v)).toFinset
  have sub : g ⊆ D := fun l hl => listed l (fit l hl)
  have cover : ∀ l ∈ g, ∀ z ∈ l,
      z ∈ V.flatMap fun v => (List.finRange 7).map (row v) := by
    intro l hl z hz
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hl))
    rw [← e] at hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hz
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,by simp,hi⟩⟩
  obtain ⟨b,hb,rfl⟩ : ∃ b ∈ (D.erase p).powersetCard 9, g = insert p b := by
    refine ⟨g.erase p,mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,
      (insert_erase pivot).symm⟩
    rw [card_erase_of_mem pivot,ten]
  have cuts := profiles b hb cap slots four three heavy edges pure free
  have reject := noPlacement b hb cap cuts
  exact chart_obstruction _ _ cover cap (chart cuts.1) reject


end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
