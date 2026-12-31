import OMAStatements.S_oeis_a319926

-- Problem: A319926, isomer counts of compound perfect squared squares.
-- Credit: @nbtedit. The question is due to Stuart E. Anderson.
-- Prior work: the contributor of LTS note 1610528 supplied the boards
-- for 14, 22 and 44, and an imperfect starting layout for 21.
-- See the A319926 notes of 6 December 2026 at 01:40, 02:02 and 03:44 UTC.
-- The construction uses simple dissections from the squaring.net catalogues.
-- Every coordinate and every move is checked below.

open OMA.S_oeis_a319926

namespace SquaredBoards

abbrev R := Rectangle
abbrev Row := List R

def sq (x y a : ℕ) : R := ⟨x, y, a, a⟩

def Apart (a b : R) : Prop :=
  a.x + a.width ≤ b.x ∨ b.x + b.width ≤ a.x ∨
  a.y + a.height ≤ b.y ∨ b.y + b.height ≤ a.y

def apartB (a b : R) : Bool :=
  decide (a.x + a.width ≤ b.x) || decide (b.x + b.width ≤ a.x) ||
  decide (a.y + a.height ≤ b.y) || decide (b.y + b.height ≤ a.y)

theorem apart_true {a b : R} : apartB a b = true ↔ Apart a b := by
  simp [apartB, Apart, or_assoc]

def hasB (r s : R) : Bool :=
  decide (r.x ≤ s.x) && decide (r.y ≤ s.y) &&
  decide (s.x + s.width ≤ r.x + r.width) &&
  decide (s.y + s.height ≤ r.y + r.height)

theorem has_true {a b : R} : hasB a b = true ↔ Contains a b := by
  simp [hasB, Contains, and_assoc]

theorem contains_cell {r s : R} {x y : ℕ} (a : Contains r s) (b : CoversCell s x y) :
    CoversCell r x y := by
  unfold Contains at a
  unfold CoversCell at *
  omega

theorem apart_cells {r s : R} {x y : ℕ} (a : Apart r s)
    (b : CoversCell r x y) (c : CoversCell s x y) : False := by
  unfold Apart at a
  unfold CoversCell at b c
  omega

theorem inside_mem {r s : R} {t : Arrangement} :
    s ∈ inside r t ↔ s ∈ t ∧ Contains r s := by
  classical
  exact Finset.mem_filter

theorem same_rect {a b : R} (h : Contains a b) (g : Contains b a) : a = b := by
  cases a
  cases b
  simp only [Contains] at h g
  congr 1 <;> omega

theorem tile_unique {r : R} {t : Arrangement} (h : Tiles r t) {s u : R}
    (hs : s ∈ t) (hu : u ∈ t) {x y : ℕ} (cs : CoversCell s x y)
    (cu : CoversCell u x y) : s = u :=
  (h.2.2.2 x y (contains_cell (h.2.2.1 s hs).1 cs)).unique ⟨hs, cs⟩ ⟨hu, cu⟩

def cells (s : R) : Finset (ℕ × ℕ) :=
  Finset.Ico s.x (s.x + s.width) ×ˢ Finset.Ico s.y (s.y + s.height)

theorem mem_cells {s : R} {p : ℕ × ℕ} : p ∈ cells s ↔ CoversCell s p.1 p.2 := by
  simp [cells, CoversCell, and_assoc]

theorem area_cells (s : R) : (cells s).card = s.width * s.height := by
  simp [cells, Finset.card_product, Nat.card_Ico]

def area : Row → ℕ
  | [] => 0
  | s :: t => s.width * s.height + area t

def spaced : Row → Bool
  | [] => true
  | s :: t => (t.all fun u => apartB s u && !(s.width == u.width)) && spaced t

theorem spaced_spec {l : Row} (h : spaced l = true) :
    (l.toFinset.biUnion cells).card = area l ∧
    Perfect l.toFinset ∧
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Apart a b := by
  induction l with
  | nil => simp [area, OMA.S_oeis_a319926.Perfect]
  | cons s t ih =>
    simp only [spaced, Bool.and_eq_true, List.all_eq_true, apart_true,
      Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨hc, hp, hd⟩ := ih h.2
    have dis : Disjoint (cells s) (t.toFinset.biUnion cells) := by
      apply Finset.disjoint_left.mpr
      intro p hs ht
      obtain ⟨b, hb, hbp⟩ := Finset.mem_biUnion.mp ht
      exact apart_cells (h.1 b (List.mem_toFinset.mp hb)).1
        (mem_cells.mp hs) (mem_cells.mp hbp)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert, Finset.card_union_of_disjoint dis,
        area_cells, hc, area]
    · intro a ha b hb e
      simp only [List.mem_toFinset, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact ((h.1 _ hb).2 e).elim
      · exact ((h.1 _ ha).2 e.symm).elim
      · exact hp _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb) e
    · intro a ha b hb ne
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · exact (ne rfl).elim
      · exact (h.1 _ hbt).1
      · have e := (h.1 _ hat).1
        unfold Apart at e ⊢
        tauto
      · exact hd _ hat _ hbt ne

def rootOK (n : ℕ) (l : Row) : Bool :=
  decide (0 < n) && (area l == n * n) && spaced l &&
  l.all fun s => hasB (board n) s && decide (0 < s.width) && (s.width == s.height)

theorem root_spec {n : ℕ} {l : Row} (h : rootOK n l = true) :
    Tiles (board n) l.toFinset ∧ Perfect l.toFinset := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    has_true, and_assoc] at h
  obtain ⟨hn, ha, hd, hm⟩ := h
  obtain ⟨hc, hp, hs⟩ := spaced_spec hd
  have equal : l.toFinset.biUnion cells = cells (board n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hx
      obtain ⟨s, hsl, hsp⟩ := Finset.mem_biUnion.mp hx
      exact mem_cells.mpr (contains_cell (hm s (List.mem_toFinset.mp hsl)).1 (mem_cells.mp hsp))
    · rw [area_cells, hc, ha]
      exact le_rfl
  refine ⟨⟨hn, hn, fun s hsl => hm s (List.mem_toFinset.mp hsl), ?_⟩, hp⟩
  intro x y hxy
  have hmem : (x,y) ∈ l.toFinset.biUnion cells := equal.symm ▸
    (show (x,y) ∈ cells (board n) from mem_cells.mpr hxy)
  obtain ⟨a, h₁, h₂⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨a, ⟨h₁, mem_cells.mp h₂⟩, ?_⟩
  rintro b ⟨h₃, h₄⟩
  by_contra ne
  exact apart_cells (hs b (List.mem_toFinset.mp h₃) a (List.mem_toFinset.mp h₁) ne)
    h₄ (mem_cells.mp h₂)


-- A unit cell is itself a rectangle. This makes the same inverse work
-- both for cells and for tiles, including at the right and bottom edges.

def ix (i j k : Bool) : Bool := if k then j else i

theorem unturn {r s : R} (i j k : Bool) (ok : k = true → r.width = r.height)
    (hs : Contains r s) :
    reorient r (ix i j k) (ix j i k) k (reorient r i j k s) = s := by
  cases s
  cases i <;> cases j <;> cases k <;>
    simp [ix, reorient, Contains] at ok hs ⊢ <;> omega

theorem return_turn {r s : R} (i j k : Bool) (ok : k = true → r.width = r.height)
    (hs : Contains r s) :
    reorient r i j k (reorient r (ix i j k) (ix j i k) k s) = s := by
  cases k
  · exact unturn i j false ok hs
  · exact unturn j i true ok hs

theorem turn_in {r s : R} (i j k : Bool) (ok : k = true → r.width = r.height)
    (hs : Contains r s) : Contains r (reorient r i j k s) := by
  cases i <;> cases j <;> cases k <;>
    simp [reorient, Contains] at ok hs ⊢ <;> omega

theorem turn_sub {r s p : R} (i j k : Bool) (hs : Contains r s) (hp : Contains r p) :
    Contains (reorient r i j k s) (reorient r i j k p) ↔ Contains s p := by
  cases i <;> cases j <;> cases k <;>
    simp [reorient, Contains] at hs hp ⊢ <;> omega

theorem turn_shape {r s : R} (i j k : Bool) (hs : s.width = s.height) :
    (reorient r i j k s).width = s.width ∧ (reorient r i j k s).height = s.width := by
  cases k <;> simp [reorient, hs]

theorem turn_id {r s : R} (h : Contains r s) :
    reorient r false false false s = s := by
  cases s
  simp [reorient, Contains] at h ⊢
  omega

theorem cell_box {r p : R} (hw : p.width = 1) (hh : p.height = 1) :
    Contains r p ↔ CoversCell r p.x p.y := by
  unfold Contains CoversCell
  omega

theorem turn_tiles {r : R} {t : Arrangement} (ht : Tiles r t)
    (i j k : Bool) (ok : k = true → r.width = r.height) :
    Tiles r (t.image (reorient r i j k)) := by
  refine ⟨ht.1, ht.2.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨cs, ps, es⟩ := ht.2.2.1 s hs
    obtain ⟨ew, eh⟩ := turn_shape (r := r) i j k es
    exact ⟨turn_in i j k ok cs, ew.symm ▸ ps, ew.trans eh.symm⟩
  intro x y hxy
  let p := sq x y 1
  let q := reorient r (ix i j k) (ix j i k) k p
  have cp : Contains r p := (cell_box (p := p) rfl rfl).mpr hxy
  have cq : Contains r q := turn_in _ _ _ ok cp
  have back : reorient r i j k q = p := return_turn i j k ok cp
  have one : q.width = 1 ∧ q.height = 1 :=
    turn_shape (s := p) (r := r) _ _ _ rfl
  have cov : ∀ s ∈ t, CoversCell (reorient r i j k s) x y ↔ CoversCell s q.x q.y := by
    intro s hs
    rw [← cell_box one.1 one.2]
    change CoversCell (reorient r i j k s) p.x p.y ↔ _
    rw [← cell_box (p := p) rfl rfl]
    have z := turn_sub i j k (ht.2.2.1 s hs).1 cq
    rw [back] at z
    exact z
  obtain ⟨a, ⟨ha, ca⟩, un⟩ :=
    ht.2.2.2 q.x q.y ((cell_box one.1 one.2).mp cq)
  refine ⟨reorient r i j k a, ⟨Finset.mem_image_of_mem _ ha, (cov a ha).mpr ca⟩, ?_⟩
  rintro b ⟨hb, cb⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg _ (un s ⟨hs, (cov s hs).mp cb⟩)

noncomputable def rotated (r : R) (i j k : Bool) (t : Arrangement) : Arrangement :=
  (t \ inside r t) ∪ (inside r t).image (reorient r i j k)

theorem move_symm {n : ℕ} {t u : Arrangement} (h : IsomerMove n t u) :
    IsomerMove n u t := by
  classical
  obtain ⟨r, ⟨cr, nr, ht, mt⟩, f, ⟨i, j, k, ok, rfl⟩, rfl⟩ := h
  let a := inside r t
  let b := a.image (reorient r i j k)
  let d := t \ a
  have hb : Tiles r b := turn_tiles ht i j k ok
  have eq : inside r (d ∪ b) = b := by
    ext s
    rw [inside_mem, Finset.mem_union]
    constructor
    · rintro ⟨hd | hs, c⟩
      · obtain ⟨st, ns⟩ := Finset.mem_sdiff.mp hd
        exact (ns (inside_mem.mpr ⟨st, c⟩)).elim
      · exact hs
    · exact fun hs => ⟨Or.inr hs, (hb.2.2.1 s hs).1⟩
  have inv : ∀ s ∈ a, reorient r (ix i j k) (ix j i k) k (reorient r i j k s) = s :=
    fun s hs => unturn i j k ok (ht.2.2.1 s hs).1
  have invSet : b.image (reorient r (ix i j k) (ix j i k) k) = a := by
    unfold b
    rw [Finset.image_image]
    exact (Finset.image_congr inv).trans Finset.image_id
  have mc : b.card = a.card := by
    apply Finset.card_image_of_injOn
    intro s hs s' hs' e
    exact (inv s hs).symm.trans ((congrArg _ e).trans (inv s' hs'))
  have back : (d ∪ b) \ b = d := by
    ext s
    rw [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun h => h.1.resolve_right h.2
    · intro hs
      refine ⟨Or.inl hs, fun hs' => ?_⟩
      obtain ⟨st, ns⟩ := Finset.mem_sdiff.mp hs
      exact ns (inside_mem.mpr ⟨st, (hb.2.2.1 s hs').1⟩)
  change IsomerMove n (d ∪ b) t
  refine ⟨r, ⟨cr, nr, by rw [eq]; exact hb, by rw [eq, mc]; exact mt⟩,
    a, ⟨ix i j k, ix j i k, k, ok, ?_⟩, ?_⟩
  · rw [eq, invSet]
  · rw [eq, back]
    exact (Finset.sdiff_union_of_subset
      (show a ⊆ t from fun _ hs => (inside_mem.mp hs).1)).symm


theorem cut_clean {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) {r : R}
    (hr : IsSquaredSubrectangle n t r) {s : R} (hs : s ∈ t) :
    Contains r s ∨ Apart r s := by
  by_cases sep : Apart r s
  · exact Or.inr sep
  left
  obtain ⟨_, sp, ss⟩ := ht.2.2.1 s hs
  have rw0 := hr.2.2.1.1
  have rh0 := hr.2.2.1.2.1
  let x := max r.x s.x
  let y := max r.y s.y
  have meet : CoversCell r x y ∧ CoversCell s x y := by
    unfold Apart at sep
    unfold CoversCell x y
    omega
  obtain ⟨u, ⟨hu, cu⟩, _⟩ := hr.2.2.1.2.2.2 x y meet.1
  have a := inside_mem.mp hu
  have eq := tile_unique ht hs a.1 meet.2 cu
  exact eq.symm ▸ a.2

theorem outside_apart {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) {r : R}
    (hr : IsSquaredSubrectangle n t r) {s : R} (hs : s ∈ t \ inside r t) : Apart r s := by
  obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hs
  exact (cut_clean ht hr mem).resolve_left (fun h => out (inside_mem.mpr ⟨mem, h⟩))

theorem unique_change {P Q : R → Prop} (e : ∀ s, P s ↔ Q s) (h : ∃! s, P s) :
    ∃! s, Q s := by
  obtain ⟨a, h₁, h₂⟩ := h
  exact ⟨a, (e a).mp h₁, fun s hs => h₂ s ((e s).mpr hs)⟩

theorem rotated_tiles {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) {r : R}
    (hr : IsSquaredSubrectangle n t r) (i j k : Bool) (ok : k = true → r.width = r.height) :
    Tiles (board n) (rotated r i j k t) := by
  let b := (inside r t).image (reorient r i j k)
  have hb : Tiles r b := turn_tiles hr.2.2.1 i j k ok
  refine ⟨ht.1, ht.2.1, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact ht.2.2.1 s (Finset.mem_sdiff.mp h).1
    · obtain ⟨cs, ps, es⟩ := hb.2.2.1 s h
      refine ⟨?_, ps, es⟩
      have hc := hr.1
      unfold Contains at *
      omega
  intro x y hxy
  by_cases h : CoversCell r x y
  · refine unique_change ?_ (hb.2.2.2 x y h)
    intro s
    constructor
    · exact fun hs => ⟨Finset.mem_union_right _ hs.1, hs.2⟩
    · rintro ⟨hs, cs⟩
      rcases Finset.mem_union.mp hs with hd | hi
      · exact (apart_cells (outside_apart ht hr hd) h cs).elim
      · exact ⟨hi, cs⟩
  · refine unique_change ?_ (ht.2.2.2 x y hxy)
    intro s
    constructor
    · rintro ⟨hs, cs⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨hs, fun hh => h (contains_cell (inside_mem.mp hh).2 cs)⟩), cs⟩
    · rintro ⟨hs, cs⟩
      rcases Finset.mem_union.mp hs with hd | hi
      · exact ⟨(Finset.mem_sdiff.mp hd).1, cs⟩
      · exact (h (contains_cell (hb.2.2.1 s hi).1 cs)).elim

def relocate (r : R) (i j k : Bool) (s : R) : R :=
  if hasB r s then reorient r i j k s else s

theorem rotated_eq (r : R) (i j k : Bool) (t : Arrangement) :
    rotated r i j k t = t.image (relocate r i j k) := by
  ext s
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hd | hi
    · obtain ⟨hs, no⟩ := Finset.mem_sdiff.mp hd
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      have nh : ¬ hasB r s = true := fun z => no (inside_mem.mpr ⟨hs, has_true.mp z⟩)
      exact if_neg nh
    · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hi
      obtain ⟨ha, ca⟩ := inside_mem.mp ha
      exact Finset.mem_image.mpr ⟨a, ha, (if_pos (has_true.mpr ca)).trans e⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    unfold rotated relocate
    split
    next c =>
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (inside_mem.mpr ⟨ha, has_true.mp c⟩))
    next c =>
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨ha, fun h => c (has_true.mpr (inside_mem.mp h).2)⟩)

theorem rotated_perfect {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) (hp : Perfect t)
    (r : R) (i j k : Bool) : Perfect (rotated r i j k t) := by
  rw [rotated_eq]
  have width : ∀ a ∈ t, (relocate r i j k a).width = a.width := by
    intro a ha
    unfold relocate
    split
    · exact (turn_shape i j k (ht.2.2.1 a ha).2.2).1
    · rfl
  intro a ha b hb e
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
  rw [width s hs, width u hu] at e
  rw [hp s hs u hu e]

theorem sub_of_clean {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) {r : R}
    (cr : Contains (board n) r) (nr : r ≠ board n) (pw : 0 < r.width) (ph : 0 < r.height)
    (clean : ∀ s ∈ t, (Contains r s ∧ s ≠ r) ∨ Apart r s) : IsSquaredSubrectangle n t r := by
  have insideT : Tiles r (inside r t) := by
    refine ⟨pw, ph, ?_, ?_⟩
    · intro s hs
      obtain ⟨ms, cs⟩ := inside_mem.mp hs
      exact ⟨cs, (ht.2.2.1 s ms).2⟩
    · intro x y cov
      refine unique_change ?_ (ht.2.2.2 x y (contains_cell cr cov))
      intro s
      constructor
      · rintro ⟨ms, cs⟩
        have h := (clean s ms).resolve_right (fun d => apart_cells d cov cs)
        exact ⟨inside_mem.mpr ⟨ms, h.1⟩, cs⟩
      · exact fun g => ⟨(inside_mem.mp g.1).1, g.2⟩
  refine ⟨cr, nr, insideT, ?_⟩
  have lo : CoversCell r r.x r.y := by unfold CoversCell; omega
  have hi : CoversCell r (r.x+r.width-1) (r.y+r.height-1) := by unfold CoversCell; omega
  obtain ⟨s, ⟨ms, cs⟩, _⟩ := insideT.2.2.2 _ _ lo
  obtain ⟨u, ⟨mu, cu⟩, _⟩ := insideT.2.2.2 _ _ hi
  apply Finset.one_lt_card.mpr
  refine ⟨s, ms, u, mu, ?_⟩
  rintro rfl
  have z := (clean s (inside_mem.mp ms).1).resolve_right (fun d => apart_cells d lo cs)
  apply z.2
  apply same_rect _ z.1
  unfold CoversCell at cs cu
  unfold Contains
  omega


-- A state stores only the tiles which may change position. Fixed tiles
-- are common to all rows. They are checked just once at the root.

def arr (f m : Row) : Arrangement := (f ++ m).toFinset

theorem arr_mem {f m : Row} {s : R} : s ∈ arr f m ↔ s ∈ f ∨ s ∈ m := by
  simp [arr]

def sameB (a b : R) : Bool :=
  (a.x == b.x) && (a.y == b.y) && (a.width == b.width) && (a.height == b.height)

theorem same_true {a b : R} : sameB a b = true ↔ a = b := by
  cases a
  cases b
  simp [sameB, and_assoc]

def clearB (f : Row) (r : R) : Bool :=
  f.all fun s => apartB r s && !hasB r s

def cutB (m : Row) (r : R) : Bool :=
  m.all fun s => apartB r s || (hasB r s && !sameB s r)

def legalB (n : ℕ) (f m : Row) (r : R) : Bool :=
  hasB (board n) r && !sameB r (board n) && decide (0 < r.width) &&
  decide (0 < r.height) && clearB f r && cutB m r

theorem legal_spec {n : ℕ} {f m : Row} {r : R} (ht : Tiles (board n) (arr f m))
    (h : legalB n f m r = true) : IsSquaredSubrectangle n (arr f m) r := by
  simp only [legalB, Bool.and_eq_true, has_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, same_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨cr, nr, pw, ph, hf, hm⟩ := h
  apply sub_of_clean ht cr nr pw ph
  intro s hs
  rcases arr_mem.mp hs with hsf | hsm
  · exact Or.inr (apart_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hf s hsf)).1)
  · have z := List.all_eq_true.mp hm s hsm
    simp only [Bool.or_eq_true, Bool.and_eq_true, apart_true, has_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, same_true] at z
    exact z.symm

structure Spin where
  a : Bool
  b : Bool
  c : Bool

def permitted (r : R) (o : Spin) : Bool := !o.c || (r.width == r.height)

def act (r : R) (o : Spin) : R → R := relocate r o.a o.b o.c

def paired (r : R) (o : Spin) : Row → Row → Bool
  | [], [] => true
  | a :: xs, b :: ys => sameB (act r o a) b && paired r o xs ys
  | _, _ => false

theorem paired_spec {r : R} {o : Spin} {m v : Row} (h : paired r o m v = true) :
    m.map (act r o) = v := by
  induction m generalizing v with
  | nil => cases v <;> simp_all [paired]
  | cons a m ih =>
    cases v with
    | nil => simp [paired] at h
    | cons b v =>
      simp only [paired, Bool.and_eq_true, same_true] at h
      rw [List.map_cons, h.1, ih h.2]

theorem transition {r : R} {o : Spin} {f m v : Row} (hf : clearB f r = true)
    (h : paired r o m v = true) : rotated r o.a o.b o.c (arr f m) = arr f v := by
  have e : f.map (act r o) = f := by
    refine Eq.trans (b := f.map id) ?_ (by simp)
    apply List.map_congr_left
    intro s hs
    have hc := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hf s hs)).2
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at hc
    exact if_neg hc
  have mapEq : ((f ++ m).map (act r o)).toFinset =
      (f ++ m).toFinset.image (relocate r o.a o.b o.c) := by
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, act]
  rw [rotated_eq, arr, arr, ← mapEq, List.map_append, e, paired_spec h]

structure Entry where
  tiles : Row
  parent : ℕ
  region : R
  spin : Spin
  links : List (R × List ℕ)

def advance (n : ℕ) (f m : Row) (e : Entry) : Bool :=
  legalB n f m e.region && permitted e.region e.spin &&
  paired e.region e.spin m e.tiles

def reached (n : ℕ) (f : Row) : List Row → List Entry → Bool
  | _, [] => true
  | seen, e :: es =>
    (match seen[e.parent]? with
     | none => false
     | some m => advance n f m e) && reached n f (e.tiles :: seen) es

def Good (n : ℕ) (f start m : Row) : Prop :=
  Relation.EqvGen (IsomerMove n) (arr f start) (arr f m) ∧
  Tiles (board n) (arr f m) ∧ Perfect (arr f m)

theorem advance_spec {n : ℕ} {f start m : Row} {e : Entry} (g : Good n f start m)
    (h : advance n f m e = true) : Good n f start e.tiles := by
  simp only [advance, Bool.and_eq_true] at h
  have hr := legal_spec g.2.1 h.1.1
  have hf : clearB f e.region = true := by
    have v := h.1.1
    simp only [legalB, Bool.and_eq_true] at v
    exact v.1.2
  have ok : e.spin.c = true → e.region.width = e.region.height := by
    intro a
    have q := h.1.2
    simpa [permitted, a] using q
  have eq := transition hf h.2
  refine ⟨?_, eq ▸ rotated_tiles g.2.1 hr e.spin.a e.spin.b e.spin.c ok,
    eq ▸ rotated_perfect g.2.1 g.2.2 e.region e.spin.a e.spin.b e.spin.c⟩
  have mv : IsomerMove n (arr f m) (arr f e.tiles) :=
    ⟨e.region, hr, _, ⟨e.spin.a, e.spin.b, e.spin.c, ok, rfl⟩, eq.symm⟩
  exact .trans _ _ _ g.1 (.rel _ _ mv)

theorem reached_spec {n : ℕ} {f start : Row} {seen : List Row} {es : List Entry}
    (g : ∀ m ∈ seen, Good n f start m) (h : reached n f seen es = true) :
    ∀ e ∈ es, Good n f start e.tiles := by
  induction es generalizing seen with
  | nil => simp
  | cons e es ih =>
    simp only [reached, Bool.and_eq_true] at h
    have ge : Good n f start e.tiles := by
      have hit := h.1
      cases q : seen[e.parent]? with
      | none => simp [q] at hit
      | some m =>
        rw [q] at hit
        exact advance_spec (g m (List.mem_iff_getElem?.mpr ⟨_, q⟩)) hit
    intro a ha
    rcases List.mem_cons.mp ha with h₁ | h₂
    · exact h₁.symm ▸ ge
    · apply ih _ h.2 a h₂
      intro m hm
      rcases List.mem_cons.mp hm with h₃ | h₄
      · exact h₃.symm ▸ ge
      · exact g m h₄


def spins (r : R) : List Spin :=
  [⟨false,false,false⟩, ⟨true,false,false⟩, ⟨false,true,false⟩, ⟨true,true,false⟩] ++
  if r.width == r.height then
    [⟨false,false,true⟩, ⟨true,false,true⟩, ⟨false,true,true⟩, ⟨true,true,true⟩]
  else []

theorem spin_mem (r : R) (i j k : Bool) (h : k = true → r.width = r.height) :
    (⟨i,j,k⟩ : Spin) ∈ spins r := by
  cases i <;> cases j <;> cases k <;> simp_all [spins]

def routes (allRows : List Row) (m : Row) (r : R) : List Spin → List ℕ → Bool
  | [], _ => true
  | o :: os, p :: ps =>
    (match allRows[p]? with
     | none => false
     | some v => paired r o m v) && routes allRows m r os ps
  | _, _ => false

theorem routes_spec {allRows : List Row} {m : Row} {r : R} {os : List Spin} {ps : List ℕ}
    (h : routes allRows m r os ps = true) (o : Spin) (ho : o ∈ os) :
    ∃ v ∈ allRows, paired r o m v = true := by
  induction os generalizing ps with
  | nil => simp at ho
  | cons a os ih =>
    cases ps with
    | nil => simp [routes] at h
    | cons p ps =>
      simp only [routes, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ho with rfl | hm
      · have q := h.1
        cases e : allRows[p]? with
        | none => simp [e] at q
        | some v =>
          rw [e] at q
          exact ⟨v, List.mem_iff_getElem?.mpr ⟨_, e⟩, q⟩
      · exact ih h.2 hm

def exits (f : Row) (allRows : List Row) (e : Entry) : Bool :=
  e.links.all fun a =>
    clearB f a.1 && routes allRows e.tiles a.1 (spins a.1) a.2

def listed (e : Entry) (r : R) : Bool := e.links.any fun a => sameB a.1 r

theorem exits_spec {f : Row} {allRows : List Row} {e : Entry} (h : exits f allRows e = true)
    {r : R} (mem : listed e r = true) (i j k : Bool) (ok : k = true → r.width = r.height) :
    ∃ v ∈ allRows, rotated r i j k (arr f e.tiles) = arr f v := by
  obtain ⟨⟨s, ps⟩, hs, eq⟩ := List.any_eq_true.mp mem
  change sameB s r = true at eq
  obtain rfl := same_true.mp eq
  obtain ⟨hf, hq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ hs)
  obtain ⟨v, hv, ep⟩ := routes_spec hq _ (spin_mem s i j k ok)
  exact ⟨v, hv, transition hf ep⟩

def AllListed (n : ℕ) (f : Row) (e : Entry) : Prop :=
  ∀ r, IsSquaredSubrectangle n (arr f e.tiles) r → listed e r = true

theorem closed {n : ℕ} {f : Row} {es : List Entry}
    (h : ∀ e ∈ es, AllListed n f e)
    (hx : ∀ e ∈ es, exits f (es.map Entry.tiles) e = true)
    {t u : Arrangement} (mem : t ∈ (es.map Entry.tiles).map (arr f)) (mv : IsomerMove n t u) :
    u ∈ (es.map Entry.tiles).map (arr f) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, hr, _, ⟨i,j,k,ok,rfl⟩,rfl⟩ := mv
  obtain ⟨v, hv, eq⟩ := exits_spec (hx e he) (h e he r hr) i j k ok
  exact List.mem_map.mpr ⟨v, hv, eq.symm⟩

theorem chain_closed {n : ℕ} {S : Arrangement → Prop}
    (h : ∀ {t u}, S t → IsomerMove n t u → S u) {t u : Arrangement}
    (g : Relation.EqvGen (IsomerMove n) t u) : S t ↔ S u := by
  induction g with
  | rel a b m => exact ⟨fun z => h z m, fun z => h z (move_symm m)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂


-- A fixed tile in a position with trivial stabilizer eliminates all
-- identifications between distinct rows by whole-square symmetries.

def pinB (n : ℕ) (f : Row) (a : R) : Bool :=
  (f.any fun b => sameB b a) &&
  (spins (board n)).all fun o =>
    !(o.a || o.b || o.c) || !sameB (reorient (board n) o.a o.b o.c a) a

theorem self_orient {n : ℕ} {t : Arrangement} (ht : Tiles (board n) t) :
    t ∈ symmetryClass n t := by
  refine ⟨false, false, false, by simp, ?_⟩
  symm
  refine Eq.trans ?_ (show t.image id = t from Finset.image_id)
  apply Finset.image_congr
  intro s hs
  exact turn_id (ht.2.2.1 s hs).1

theorem pin_spec {n : ℕ} {f m v : Row} {a : R} (pin : pinB n f a = true)
    (hm : Tiles (board n) (arr f m)) (hv : Tiles (board n) (arr f v))
    (hp : Perfect (arr f v))
    (eq : symmetryClass n (arr f m) = symmetryClass n (arr f v)) :
    arr f m = arr f v := by
  obtain ⟨hf, hs⟩ := Bool.and_eq_true_iff.mp pin
  obtain ⟨b, hb, ba⟩ := List.any_eq_true.mp hf
  have ha : a ∈ f := (same_true.mp ba) ▸ hb
  have am : a ∈ arr f m := arr_mem.mpr (Or.inl ha)
  have av : a ∈ arr f v := arr_mem.mpr (Or.inl ha)
  have mem : arr f v ∈ symmetryClass n (arr f m) := by rw [eq]; exact self_orient hv
  obtain ⟨i, j, k, ok, e⟩ := mem
  have mi : reorient (board n) i j k a ∈ arr f v := by
    rw [e]
    exact Finset.mem_image_of_mem _ am
  have fix := hp _ mi _ av (turn_shape i j k (hm.2.2.1 a am).2.2).1
  have chk := List.all_eq_true.mp hs _ (spin_mem _ i j k ok)
  have ident : i = false ∧ j = false ∧ k = false := by
    change (!(i || j || k) || !sameB (reorient (board n) i j k a) a) = true at chk
    simpa [fix, sameB, and_assoc] using chk
  rcases ident with ⟨rfl,rfl,rfl⟩
  rw [e]
  symm
  refine Eq.trans ?_ (show (arr f m).image id = arr f m from Finset.image_id)
  apply Finset.image_congr
  intro s hs'
  exact turn_id (hm.2.2.1 s hs').1

def different (p q : R) : Bool := (p.width == q.width) && !sameB p q

def distinguish : Row → Row → Bool
  | a :: b :: _, c :: d :: _ => different a c || different b d
  | _, _ => false

def distB : List Entry → Bool
  | [] => true
  | e :: es => (es.all fun b => distinguish e.tiles b.tiles) && distB es

theorem different_spec {t : Arrangement} (h : Perfect t) {a b : R} (ma : a ∈ t)
    (mb : b ∈ t) (d : different a b = true) : False := by
  obtain ⟨e, z⟩ := Bool.and_eq_true_iff.mp d
  have w := h _ ma _ mb (beq_iff_eq.mp e)
  simp [same_true.mpr w] at z

theorem distinguish_spec {f m v : Row} (hp : Perfect (arr f m))
    (d : distinguish m v = true) (e : arr f m = arr f v) : False := by
  have h₁ : ∀ a ∈ m, a ∈ arr f m := fun a h => arr_mem.mpr (Or.inr h)
  have h₂ : ∀ a ∈ v, a ∈ arr f m := fun a h => e.symm ▸ (arr_mem.mpr (Or.inr h))
  match m, v with
  | a :: b :: _, c :: d' :: _ =>
    rcases Bool.or_eq_true_iff.mp d with h | h
    · exact different_spec hp (h₁ a (by simp)) (h₂ c (by simp)) h
    · exact different_spec hp (h₁ b (by simp)) (h₂ d' (by simp)) h
  | [], _ => simp [distinguish] at d
  | [_], _ => simp [distinguish] at d
  | _ :: _ :: _, [] => simp [distinguish] at d
  | _ :: _ :: _, [_] => simp [distinguish] at d

theorem nodup_classes {n : ℕ} {f start : Row} {a : R} {es : List Entry}
    (pin : pinB n f a = true) (d : distB es = true)
    (good : ∀ e ∈ es, Good n f start e.tiles) :
    (((es.map Entry.tiles).map (arr f)).map (symmetryClass n)).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨g, gs⟩ := List.forall_mem_cons.mp good
    obtain ⟨h, ds⟩ := Bool.and_eq_true_iff.mp d
    rw [List.map_cons, List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ds gs⟩
    intro mem
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp mem
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have gb := gs b hb
    have same := pin_spec pin g.2.1 gb.2.1 gb.2.2 eq.symm
    exact distinguish_spec g.2.2 (List.all_eq_true.mp h b hb) same

theorem count_spec {n : ℕ} {f : Row} {a : R} {first : Entry} {es : List Entry}
    (pin : pinB n f a = true)
    (d : distB (first :: es) = true)
    (good : ∀ e ∈ first :: es, Good n f first.tiles e.tiles)
    (h : ∀ e ∈ first :: es, AllListed n f e)
    (hx : ∀ e ∈ first :: es, exits f ((first :: es).map Entry.tiles) e = true) :
    isomerCount n (arr f first.tiles) = (first :: es).length := by
  classical
  let l := ((first :: es).map Entry.tiles).map (arr f)
  have start : arr f first.tiles ∈ l := by simp [l]
  have eq : symmetryClass n '' {u | Relation.EqvGen (IsomerMove n) (arr f first.tiles) u} =
      ↑(l.map (symmetryClass n)).toFinset := by
    ext z
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (chain_closed (S := fun v => v ∈ l) (closed h hx) hu).mp start, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact ⟨_, (good e he).1, rfl⟩
  unfold isomerCount
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_classes pin d good)]
  simp


-- A small index for corner lookups. Hash collisions only add candidates.
-- In particular, none of the proofs requires injectivity of the hash.
inductive Bin where
  | empty
  | leaf (tiles : Row)
  | node (l r : Bin)

def Bin.left : Bin → Bin
  | .node l _ => l
  | _ => .empty

def Bin.right : Bin → Bin
  | .node _ r => r
  | _ => .empty

def Bin.read : Bin → Row
  | .leaf l => l
  | _ => []

def put : ℕ → ℕ → R → Bin → Bin
  | 0, _, s, z => .leaf (s :: z.read)
  | d+1, k, s, z =>
    if k % 2 == 0 then .node (put d (k / 2) s z.left) z.right
    else .node z.left (put d (k / 2) s z.right)

def findAt : ℕ → ℕ → Bin → Row
  | 0, _, z => z.read
  | d+1, k, z =>
    if k % 2 == 0 then findAt d (k / 2) z.left
    else findAt d (k / 2) z.right

theorem put_mem (d k : ℕ) (s : R) (z : Bin) :
    s ∈ findAt d k (put d k s z) := by
  induction d generalizing k z with
  | zero => simp [findAt, put, Bin.read]
  | succ d ih =>
    by_cases h : k % 2 == 0 <;>
      simp [findAt, put, h, Bin.left, Bin.right, ih]

theorem put_keep (d k l : ℕ) (s a : R) (z : Bin)
    (h : a ∈ findAt d k z) : a ∈ findAt d k (put d l s z) := by
  induction d generalizing k l z with
  | zero => exact List.mem_cons_of_mem _ h
  | succ d ih =>
    by_cases hk : k % 2 == 0 <;> by_cases hl : l % 2 == 0 <;>
      simp [findAt, put, hk, hl, Bin.left, Bin.right] at h ⊢ <;>
      first | exact h | exact ih _ _ _ h

def addRows (depth : ℕ) (key : R → ℕ) (z : Bin) : Row → Bin
  | [] => z
  | a :: t => put depth (key a) a (addRows depth key z t)

theorem row_mem {depth : ℕ} {key : R → ℕ} {z : Bin} {s : R} {m : Row}
    (h : s ∈ m ∨ s ∈ findAt depth (key s) z) :
    s ∈ findAt depth (key s) (addRows depth key z m) := by
  induction m with
  | nil => simpa [addRows] using h
  | cons a m ih =>
    rw [List.mem_cons, or_assoc] at h
    rw [addRows]
    rcases h with rfl | h
    · exact put_mem _ _ _ _
    · exact put_keep _ _ _ _ _ _ (ih h)

def ixRow (d : ℕ) (key : R → ℕ) (f m : Row) : Bin :=
  addRows d key (addRows d key .empty f) m

theorem ixRow_mem (d : ℕ) (key : R → ℕ) {f m : Row} {s : R} (h : s ∈ arr f m) :
    s ∈ findAt d (key s) (ixRow d key f m) := by
  apply row_mem
  rcases arr_mem.mp h with hf | hm
  · exact Or.inr (row_mem (Or.inl hf))
  · exact Or.inl hm

def mix (v : ℕ) : ℕ := (v * 7919) % 104729

def keyX (s : R) : ℕ := mix s.x
def keyY (s : R) : ℕ := mix s.y
def keyD (x y : ℕ) : ℕ := mix (x + 131 * y)
def far (s : R) : ℕ := keyD (s.x + s.width) (s.y + s.height)

structure Corners where
  cols : Bin
  rows : Bin
  ends : Bin

def corners (f m : Row) : Corners :=
  ⟨ixRow 7 keyX f m, ixRow 7 keyY f m, ixRow 8 far f m⟩

def hasEnd (z : Corners) (x y : ℕ) : Bool :=
  (findAt 8 (keyD x y) z.ends).any fun s =>
    (s.x + s.width == x) && (s.y + s.height == y)

theorem hasEnd_true {f m : Row} {s : R} (hs : s ∈ arr f m) :
    hasEnd (corners f m) (s.x + s.width) (s.y + s.height) = true := by
  exact List.any_eq_true.mpr ⟨s, ixRow_mem 8 far hs, by simp⟩

theorem four_corners {n : ℕ} {t : Arrangement} {r : R} (hr : IsSquaredSubrectangle n t r) :
    ∃ a ∈ t, Contains r a ∧ a.x = r.x ∧ a.y = r.y ∧ a ≠ r ∧
    (∃ b ∈ t, b.y = r.y ∧ b.x + b.width = r.x + r.width) ∧
    (∃ c ∈ t, c.x = r.x ∧ c.y + c.height = r.y + r.height) ∧
    ∃ d ∈ t, d.x + d.width = r.x + r.width ∧ d.y + d.height = r.y + r.height := by
  have ht := hr.2.2.1
  have w := ht.1
  have h := ht.2.1
  obtain ⟨a, ⟨ma, ca⟩, _⟩ := ht.2.2.2 r.x r.y (by unfold CoversCell; omega)
  have ne : a ≠ r := by
    intro e
    have all : ∀ s ∈ inside r t, s = a := by
      intro s hs
      obtain ⟨cr, ps, ss⟩ := ht.2.2.1 s hs
      have cs : CoversCell s s.x s.y := by unfold CoversCell; omega
      exact tile_unique ht hs ma cs (e.symm ▸ contains_cell cr cs)
    have z := Finset.card_le_one.mpr
      (show ∀ s ∈ inside r t, ∀ u ∈ inside r t, s = u from
        fun s hs u hu => (all s hs).trans (all u hu).symm)
    have y := hr.2.2.2
    omega
  obtain ⟨mat, ar⟩ := inside_mem.mp ma
  have xy : a.x = r.x ∧ a.y = r.y := by
    unfold Contains at ar
    unfold CoversCell at ca
    omega
  refine ⟨a, mat, ar, xy.1, xy.2, ne, ?_, ?_, ?_⟩
  · obtain ⟨b, ⟨mb, cb⟩, _⟩ :=
      ht.2.2.2 (r.x + r.width - 1) r.y (by unfold CoversCell; omega)
    obtain ⟨mb, cr⟩ := inside_mem.mp mb
    refine ⟨b, mb, ?_⟩
    unfold Contains at cr
    unfold CoversCell at cb
    omega
  · obtain ⟨c, ⟨mc, cc⟩, _⟩ :=
      ht.2.2.2 r.x (r.y + r.height - 1) (by unfold CoversCell; omega)
    obtain ⟨mc, cr⟩ := inside_mem.mp mc
    refine ⟨c, mc, ?_⟩
    unfold Contains at cr
    unfold CoversCell at cc
    omega
  · obtain ⟨d, ⟨md, cd⟩, _⟩ :=
      ht.2.2.2 (r.x + r.width - 1) (r.y + r.height - 1) (by unfold CoversCell; omega)
    obtain ⟨md, cr⟩ := inside_mem.mp md
    refine ⟨d, md, ?_⟩
    unfold Contains at cr
    unfold CoversCell at cd
    omega


def testEnds (n : ℕ) (accept : R → Bool) (a : R) (x y : ℕ) : Bool :=
  ((x == a.x + a.width) && (y == a.y + a.height)) ||
  let r : R := ⟨a.x, a.y, x - a.x, y - a.y⟩
  sameB r (board n) || accept r

def sweep (n : ℕ) (z : Corners) (accept : R → Bool) (a : R) : Bool :=
  (findAt 7 (keyY a) z.rows).all fun b =>
    (a.y != b.y) || decide (b.x + b.width < a.x + a.width) ||
    (findAt 7 (keyX a) z.cols).all fun c =>
      (a.x != c.x) || decide (c.y + c.height < a.y + a.height) ||
      testEnds n accept a (b.x + b.width) (c.y + c.height)

theorem sweep_spec {n : ℕ} {f m : Row} {test : R → Bool} {a b c r : R}
    (hs : sweep n (corners f m) test a = true)
    (hb : b ∈ arr f m) (hc : c ∈ arr f m)
    (nr : r ≠ board n) (ar : Contains r a) (ax : a.x = r.x) (ay : a.y = r.y) (ne : a ≠ r)
    (byy : b.y = r.y) (bx : b.x + b.width = r.x + r.width)
    (cxx : c.x = r.x) (cy : c.y + c.height = r.y + r.height) : test r = true := by
  have eb : a.y = b.y := ay.trans byy.symm
  have ec : a.x = c.x := ax.trans cxx.symm
  have bmem : b ∈ findAt 7 (keyY a) (corners f m).rows := by
    have eq : keyY a = keyY b := congrArg mix eb
    rw [eq]
    exact ixRow_mem 7 keyY hb
  have cmem : c ∈ findAt 7 (keyX a) (corners f m).cols := by
    have eq : keyX a = keyX c := congrArg mix ec
    rw [eq]
    exact ixRow_mem 7 keyX hc
  unfold Contains at ar
  have nb : ¬ b.x + b.width < a.x + a.width := by omega
  have nc : ¬ c.y + c.height < a.y + a.height := by omega
  have q := List.all_eq_true.mp hs b bmem
  simp only [← eb, bne_self_eq_false, decide_eq_false nb, Bool.false_or] at q
  have t := List.all_eq_true.mp q c cmem
  simp only [← ec, bne_self_eq_false, decide_eq_false nc, Bool.false_or] at t
  have eq : (⟨a.x, a.y, b.x + b.width - a.x, c.y + c.height - a.y⟩ : R) = r := by
    rw [ax, ay, bx, cy, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  unfold testEnds at t
  dsimp only at t
  rw [eq] at t
  rcases Bool.or_eq_true_iff.mp t with one | rest
  · simp only [Bool.and_eq_true, beq_iff_eq] at one
    exact (ne (same_rect (by unfold Contains; omega) ar)).elim
  · exact (Bool.or_eq_true_iff.mp rest).resolve_left (fun z => nr (same_true.mp z))

def blocked (l : Row) (r : R) : Bool :=
  l.any fun s => !(apartB r s || hasB r s)

theorem no_block {n : ℕ} {t : Arrangement} {r : R}
    (ht : Tiles (board n) t) (hr : IsSquaredSubrectangle n t r)
    {l : Row} (sub : ∀ s ∈ l, s ∈ t) : blocked l r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s, hs, bad⟩ := List.any_eq_true.mp h
  rcases cut_clean ht hr (sub s hs) with h | h
  · simp [has_true.mpr h] at bad
  · simp [apart_true.mpr h] at bad

def enough (z : Corners) (f : Row) (e : Entry) (r : R) : Bool :=
  !hasEnd z (r.x + r.width) (r.y + r.height) ||
  listed e r || blocked e.tiles r || blocked f r

theorem enough_spec {n : ℕ} {f : Row} {e : Entry} {r : R}
    (ht : Tiles (board n) (arr f e.tiles)) (hr : IsSquaredSubrectangle n (arr f e.tiles) r)
    {d : R} (md : d ∈ arr f e.tiles)
    (dx : d.x + d.width = r.x + r.width) (dy : d.y + d.height = r.y + r.height)
    (h : enough (corners f e.tiles) f e r = true) : listed e r = true := by
  have hd := hasEnd_true md
  rw [dx, dy] at hd
  have bm : blocked e.tiles r = false := no_block ht hr (fun s hs => arr_mem.mpr (Or.inr hs))
  have bf : blocked f r = false := no_block ht hr (fun s hs => arr_mem.mpr (Or.inl hs))
  simpa only [enough, hd, bm, bf, Bool.not_true, Bool.false_or, Bool.or_false] using h

def completeB (n : ℕ) (f : Row) (e : Entry) : Bool :=
  let z := corners f e.tiles
  (f ++ e.tiles).all (sweep n z (enough z f e))

theorem complete_spec {n : ℕ} {f : Row} {e : Entry}
    (ht : Tiles (board n) (arr f e.tiles)) (h : completeB n f e = true) : AllListed n f e := by
  intro r hr
  obtain ⟨a, ma, ar, ax, ay, ne, ⟨b, mb, byy, bx⟩, ⟨c, mc, cxx, cy⟩,
    d, md, dx, dy⟩ := four_corners hr
  have am : a ∈ f ++ e.tiles := List.mem_toFinset.mp ma
  exact enough_spec ht hr md dx dy
    (sweep_spec (List.all_eq_true.mp h a am) mb mc hr.2.1 ar ax ay ne byy bx cxx cy)


def Realizes (k : ℕ) : Prop :=
  ∃ (n : ℕ) (t : Arrangement), Tiles (board n) t ∧ Perfect t ∧
    (∃ r, IsSquaredSubrectangle n t r) ∧ isomerCount n t = k

theorem realize {k n : ℕ} {f : Row} {a r : R} {first : Entry} {es : List Entry}
    (size : (first :: es).length = k)
    (root : rootOK n (f ++ first.tiles) = true)
    (compound : legalB n f first.tiles r = true)
    (reach : reached n f [first.tiles] es = true)
    (pin : pinB n f a = true)
    (distinct : distB (first :: es) = true)
    (outer : (first :: es).all (exits f ((first :: es).map Entry.tiles)) = true)
    (exhaust : (first :: es).all (completeB n f) = true) :
    Realizes k := by
  obtain ⟨ht,hp⟩ := root_spec root
  have init : Good n f first.tiles first.tiles := ⟨.refl _, ht, hp⟩
  have good : ∀ e ∈ first :: es, Good n f first.tiles e.tiles := by
    rw [List.forall_mem_cons]
    refine ⟨init, reached_spec ?_ reach⟩
    intro m h
    rw [List.mem_singleton.mp h]
    exact init
  refine ⟨n, arr f first.tiles, ht, hp, ⟨r,legal_spec ht compound⟩, ?_⟩
  refine (count_spec pin distinct good ?_ (List.all_eq_true.mp outer)).trans size
  exact fun e he => complete_spec (good e he).2.1 (List.all_eq_true.mp exhaust e he)


-- Split the finite checks into independent batches so that kernel
-- normalization can discard the intermediate terms for each batch.

theorem join_all {p : Entry → Bool} {l m : List Entry} (hl : l.all p = true)
    (hm : m.all p = true) : (l ++ m).all p = true := by
  rw [List.all_append, hl, hm]
  rfl

-- Compare the two lists before transporting the predicate. This keeps
-- elaboration of the concatenation from reducing the whole computation.
theorem transport_all (p : Entry → Bool) (t : List Entry) {m : List Entry}
    (h : m.all p = true) (ht : t = m) : t.all p = true := by
  rw [ht, h]

def pass (n : ℕ) (base : Row) (states : List Row) (e : Entry) : Bool :=
  exits base states e && completeB n base e

theorem finish {k n : ℕ} {f : Row} {a r : R} {first : Entry} {es : List Entry}
    (size : (first :: es).length = k)
    (root : rootOK n (f ++ first.tiles) = true)
    (compound : legalB n f first.tiles r = true)
    (reach : reached n f [first.tiles] es = true)
    (pin : pinB n f a = true)
    (distinct : distB (first :: es) = true)
    (checked : (first :: es).all (pass n f ((first :: es).map Entry.tiles)) = true) :
    Realizes k := by
  apply realize size root compound reach pin distinct
  · exact List.all_eq_true.mpr fun e he =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked e he)).1
  · exact List.all_eq_true.mpr fun e he =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked e he)).2

namespace Ex14

def side : ℕ := 7280
def pin : R := sq 5239 3562 2041
def base : Row := [pin,sq 0 0 3718,sq 0 3718 1638,sq 0 5356 1924,sq 1638 3718 1352,sq 1638 5070 286,sq 1924 5070 1066,sq 1924 6136 1144,sq 2990 3718 884,sq 2990 6058 78,sq 3068 6058 1222,sq 3718 0 3562] ++
  [sq 3718 3562 156,sq 4199 4927 1040,sq 4199 5967 91,sq 4290 5967 1313,sq 5239 5603 364,sq 5603 5603 1677]
def r0 : R := ⟨2990,4602,1209,1456⟩
def r1 : R := ⟨3874,3562,1365,1365⟩
def d0 : Row := [sq 4594 4457 5,sq 4599 4707 30,sq 4439 4532 45,sq 4214 4532 70,sq 4849 4457 80,sq 4199 4602 85,sq 4484 4262 90,sq 4594 4352 105,sq 4484 4352 110,sq 4484 4462 115,sq 4574 4227 125,sq 4284 4532 155] ++
  [sq 4439 4577 160,sq 4439 4737 190,sq 4629 4707 220,sq 4699 4227 230,sq 4199 4687 240,sq 4599 4457 250,sq 4214 4262 270,sq 4929 4227 310]
def d1 : Row := [sq 4514 4457 5,sq 4484 4707 30,sq 4629 4532 45,sq 4829 4532 70,sq 4184 4457 80,sq 4829 4602 85,sq 4539 4262 90,sq 4414 4352 105,sq 4519 4352 110,sq 4514 4462 115,sq 4414 4227 125,sq 4674 4532 155] ++
  [sq 4514 4577 160,sq 4484 4737 190,sq 4264 4707 220,sq 4184 4227 230,sq 4674 4687 240,sq 4264 4457 250,sq 4629 4262 270,sq 3874 4227 310]
def d2 : Row := [sq 4594 4027 5,sq 4599 3752 30,sq 4439 3912 45,sq 4214 3887 70,sq 4849 3952 80,sq 4199 3802 85,sq 4484 4137 90,sq 4594 4032 105,sq 4484 4027 110,sq 4484 3912 115,sq 4574 4137 125,sq 4284 3802 155] ++
  [sq 4439 3752 160,sq 4439 3562 190,sq 4629 3562 220,sq 4699 4032 230,sq 4199 3562 240,sq 4599 3782 250,sq 4214 3957 270,sq 4929 3952 310]
def d3 : Row := [sq 4514 4027 5,sq 4484 3752 30,sq 4629 3912 45,sq 4829 3887 70,sq 4184 3952 80,sq 4829 3802 85,sq 4539 4137 90,sq 4414 4032 105,sq 4519 4027 110,sq 4514 3912 115,sq 4414 4137 125,sq 4674 3802 155] ++
  [sq 4514 3752 160,sq 4484 3562 190,sq 4264 3562 220,sq 4184 4032 230,sq 4674 3562 240,sq 4264 3782 250,sq 4629 3957 270,sq 3874 3952 310]
def d4 : Row := [sq 4769 4282 5,sq 5019 4287 30,sq 4844 4127 45,sq 4844 3902 70,sq 4769 4537 80,sq 4914 3887 85,sq 4574 4172 90,sq 4664 4282 105,sq 4664 4172 110,sq 4774 4172 115,sq 4539 4262 125,sq 4844 3972 155] ++
  [sq 4889 4127 160,sq 5049 4127 190,sq 5019 4317 220,sq 4539 4387 230,sq 4999 3887 240,sq 4769 4287 250,sq 4574 3902 270,sq 4539 4617 310]
def d5 : Row := [sq 4769 4202 5,sq 5019 4172 30,sq 4844 4317 45,sq 4844 4517 70,sq 4769 3872 80,sq 4914 4517 85,sq 4574 4227 90,sq 4664 4102 105,sq 4664 4207 110,sq 4774 4202 115,sq 4539 4102 125,sq 4844 4362 155] ++
  [sq 4889 4202 160,sq 5049 4172 190,sq 5019 3952 220,sq 4539 3872 230,sq 4999 4362 240,sq 4769 3952 250,sq 4574 4317 270,sq 4539 3562 310]
def d6 : Row := [sq 4339 4282 5,sq 4064 4287 30,sq 4224 4127 45,sq 4199 3902 70,sq 4264 4537 80,sq 4114 3887 85,sq 4449 4172 90,sq 4344 4282 105,sq 4339 4172 110,sq 4224 4172 115,sq 4449 4262 125,sq 4114 3972 155] ++
  [sq 4064 4127 160,sq 3874 4127 190,sq 3874 4317 220,sq 4344 4387 230,sq 3874 3887 240,sq 4094 4287 250,sq 4269 3902 270,sq 4264 4617 310]
def d7 : Row := [sq 4339 4202 5,sq 4064 4172 30,sq 4224 4317 45,sq 4199 4517 70,sq 4264 3872 80,sq 4114 4517 85,sq 4449 4227 90,sq 4344 4102 105,sq 4339 4207 110,sq 4224 4202 115,sq 4449 4102 125,sq 4114 4362 155] ++
  [sq 4064 4202 160,sq 3874 4172 190,sq 3874 3952 220,sq 4344 3872 230,sq 3874 4362 240,sq 4094 3952 250,sq 4269 4317 270,sq 4264 3562 310]
def d8 : Row := [sq 3692 4784 39,sq 3419 5395 117,sq 3731 4784 143,sq 3692 4602 182,sq 3471 4602 221,sq 3471 4823 260,sq 3419 5083 312,sq 2990 5083 429,sq 3731 4927 468,sq 2990 4602 481,sq 2990 5512 546]
def d9 : Row := [sq 3458 4784 39,sq 3653 5395 117,sq 3315 4784 143,sq 3315 4602 182,sq 3497 4602 221,sq 3458 4823 260,sq 3458 5083 312,sq 3770 5083 429,sq 2990 4927 468,sq 3718 4602 481,sq 3653 5512 546]
def d10 : Row := [sq 3692 5837 39,sq 3419 5148 117,sq 3731 5733 143,sq 3692 5876 182,sq 3471 5837 221,sq 3471 5577 260,sq 3419 5265 312,sq 2990 5148 429,sq 3731 5265 468,sq 2990 5577 481,sq 2990 4602 546]
def d11 : Row := [sq 3458 5837 39,sq 3653 5148 117,sq 3315 5733 143,sq 3315 5876 182,sq 3497 5837 221,sq 3458 5577 260,sq 3458 5265 312,sq 3770 5148 429,sq 2990 5265 468,sq 3718 5577 481,sq 3653 4602 546]
def d12 : Row := [sq 3874 4602 325]
def d13 : Row := [sq 2990 4602 325]
def d14 : Row := [sq 3874 5733 325]
def d15 : Row := [sq 2990 5733 325]
def d16 : Row := [sq 4914 4602 325]
def d17 : Row := [sq 3874 3562 325]
def d18 : Row := [sq 4914 3562 325]
def d19 : Row := [sq 4849 4537 390,sq 3874 3562 700]
def d20 : Row := [sq 3874 4537 390,sq 4539 3562 700]
def d21 : Row := [sq 4849 3562 390,sq 3874 4227 700]
def d22 : Row := [sq 3874 3562 390,sq 4539 4227 700]
def d23 : Row := [sq 4574 3562 665]
def d24 : Row := [sq 3874 3562 665]
def d25 : Row := [sq 4574 4262 665]
def d26 : Row := [sq 3874 4262 665]
def e0 : Entry := ⟨[sq 3874 4262 340,sq 3536 5395 663] ++ d0 ++ d8 ++ d12 ++ d19 ++ d23,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,5,6,7,8,9,10])]⟩
def e1 : Entry := ⟨[sq 3874 4262 340,sq 2990 5395 663] ++ d0 ++ d9 ++ d13 ++ d19 ++ d23,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2])]⟩
def e2 : Entry := ⟨[sq 3874 4262 340,sq 3536 4602 663] ++ d0 ++ d10 ++ d14 ++ d19 ++ d23,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1])]⟩
def e3 : Entry := ⟨[sq 3874 4262 340,sq 2990 4602 663] ++ d0 ++ d11 ++ d15 ++ d19 ++ d23,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0])]⟩
def e4 : Entry := ⟨[sq 4899 4262 340,sq 3536 5395 663] ++ d1 ++ d8 ++ d16 ++ d20 ++ d24,3,r1,⟨true,false,false⟩,[(r1,[4,0,6,5,8,7,10,9])]⟩
def e5 : Entry := ⟨[sq 3874 3887 340,sq 3536 5395 663] ++ d2 ++ d8 ++ d17 ++ d21 ++ d25,0,r1,⟨true,true,false⟩,[(r1,[5,6,0,4,9,10,7,8])]⟩
def e6 : Entry := ⟨[sq 4899 3887 340,sq 3536 5395 663] ++ d3 ++ d8 ++ d18 ++ d22 ++ d26,0,r1,⟨true,false,false⟩,[(r1,[6,5,4,0,10,9,8,7])]⟩
def e7 : Entry := ⟨[sq 4574 3562 340,sq 3536 5395 663] ++ d4 ++ d8 ++ d18 ++ d19 ++ d26,0,r1,⟨true,true,true⟩,[(r1,[7,9,8,10,0,5,4,6])]⟩
def e8 : Entry := ⟨[sq 4574 4587 340,sq 3536 5395 663] ++ d5 ++ d8 ++ d16 ++ d21 ++ d24,0,r1,⟨false,true,false⟩,[(r1,[8,10,7,9,4,6,0,5])]⟩
def e9 : Entry := ⟨[sq 4199 3562 340,sq 3536 5395 663] ++ d6 ++ d8 ++ d17 ++ d20 ++ d25,0,r1,⟨true,true,false⟩,[(r1,[9,7,10,8,5,0,6,4])]⟩
def e10 : Entry := ⟨[sq 4199 4587 340,sq 3536 5395 663] ++ d7 ++ d8 ++ d12 ++ d22 ++ d23,0,r1,⟨false,true,false⟩,[(r0,[10,11,12,13]),(r1,[10,8,9,7,6,4,5,0])]⟩
def e11 : Entry := ⟨[sq 4199 4587 340,sq 2990 5395 663] ++ d7 ++ d9 ++ d13 ++ d22 ++ d23,0,r0,⟨true,false,false⟩,[(r0,[11,10,13,12])]⟩
def e12 : Entry := ⟨[sq 4199 4587 340,sq 3536 4602 663] ++ d7 ++ d10 ++ d14 ++ d22 ++ d23,0,r0,⟨true,true,false⟩,[(r0,[12,13,10,11])]⟩
def e13 : Entry := ⟨[sq 4199 4587 340,sq 2990 4602 663] ++ d7 ++ d11 ++ d15 ++ d22 ++ d23,0,r0,⟨true,false,false⟩,[(r0,[13,12,11,10])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 14 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13])
    (join_all (hb0) hb1) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1

theorem certificate : Realizes 14 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex14

namespace Ex21

def side : ℕ := 10987200
def pin : R := sq 3780000 7938000 3049200
def base : Row := [pin,sq 0 0 1789200,sq 0 1789200 1184400,sq 0 2973600 615888,sq 0 3589488 663264,sq 0 4252752 402696,sq 0 4655448 497448,sq 0 5152896 426384,sq 0 5579280 1249920,sq 402696 4252752 307944,sq 402696 4560696 94752,sq 426384 5152896 71064] ++
  [sq 426384 5223960 355320,sq 497448 4560696 379008,sq 497448 4939704 284256,sq 615888 2973600 568512,sq 615888 3542112 47376,sq 663264 3542112 521136,sq 663264 4063248 189504,sq 710640 4252752 142128,sq 710640 4394880 165816,sq 781704 4939704 639576,sq 852768 4063248 331632,sq 876456 4394880 544824] ++
  [sq 1184400 1789200 882000,sq 1184400 2671200 446040,sq 1184400 3117240 371700,sq 1184400 3488940 669060,sq 1184400 4158000 236880,sq 1249920 5579280 517440,sq 1249920 6096720 732480,sq 1421280 4158000 772800,sq 1421280 4930800 648480,sq 1556100 3117240 74340,sq 1556100 3191580 297360,sq 1630440 2671200 520380] ++
  [sq 1767360 5579280 302400,sq 1767360 5881680 215040,sq 1789200 0 1097280,sq 1789200 1097280 691920,sq 1853460 3191580 396480,sq 1853460 3588060 569940,sq 1982400 5881680 258720,sq 1982400 6140400 688800,sq 2066400 1789200 414720,sq 2066400 2203920 467280,sq 2069760 4930800 178080,sq 2069760 5108880 601440] ++
  [sq 2069760 5710320 171360,sq 2150820 2671200 421260,sq 2150820 3092460 99120,sq 2194080 4158000 477120,sq 2194080 4635120 193200,sq 2194080 4828320 102480,sq 2241120 5710320 430080,sq 2247840 4930800 48720,sq 2247840 4979520 129360,sq 2249940 3092460 322140,sq 2249940 3414600 173460,sq 2296560 4828320 90720] ++
  [sq 2296560 4919040 60480,sq 2357040 4919040 38640,sq 2357040 4957680 21840,sq 2377200 4979520 6720,sq 2377200 4986240 18480,sq 2377200 5004720 104160,sq 2378880 4957680 16800,sq 2378880 4974480 5040,sq 2383920 4974480 11760,sq 2387280 4635120 283920,sq 2395680 4919040 85680,sq 2423400 3414600 148680] ++
  [sq 2423400 3563280 346920,sq 2423400 3910200 247800,sq 2481120 1097280 221760,sq 2481120 1319040 259920,sq 2481120 1578960 572400,sq 2481120 2151360 52560,sq 2481360 4919040 189840,sq 2533680 2151360 519840,sq 2572080 2671200 693840,sq 2572080 3365040 198240,sq 2671200 3910200 693000,sq 2671200 4603200 701400] ++
  [sq 2702880 1097280 183600,sq 2702880 1280880 38160,sq 2741040 1280880 145440,sq 2741040 1426320 152640,sq 2770320 3365040 545160,sq 2886480 0 1419120,sq 2886480 1419120 7200,sq 2893680 1419120 159840,sq 3053520 1419120 1252080,sq 3265920 2671200 644280,sq 3265920 3315480 49560,sq 3315480 3315480 594720] ++
  [sq 3364200 3910200 684600,sq 3364200 4594800 8400,sq 3372600 4594800 435400,sq 3372600 5030200 274400,sq 3647000 5030200 116200,sq 3647000 5146400 158200,sq 3763200 5030200 74200,sq 3763200 5104400 42000,sq 3805200 5104400 32200,sq 3805200 5136600 168000,sq 3808000 4594800 240800,sq 3808000 4835600 165200] ++
  [sq 3808000 5000800 29400,sq 3837400 5000800 135800,sq 3910200 2671200 784000,sq 3910200 3455200 455000,sq 3973200 4835600 469000,sq 4048800 3910200 532000,sq 4048800 4442200 393400,sq 4305600 0 1269450,sq 4305600 1269450 671625,sq 4305600 1941075 730125,sq 4365200 3455200 239400,sq 4365200 3694600 215600] ++
  [sq 4442200 4442200 862400,sq 4580800 3694600 23800,sq 4580800 3718400 723800,sq 4604600 3455200 263200,sq 4694200 2671200 610400,sq 4694200 3281600 173600,sq 4867800 3281600 436800,sq 4977225 1269450 613125,sq 4977225 1882575 58500,sq 5035725 1882575 288450,sq 5035725 2171025 231300,sq 5035725 2402325 268875] ++
  [sq 5267025 2171025 57150,sq 5267025 2228175 136575,sq 5267025 2364750 37575,sq 5304600 2364750 128250,sq 5324175 1882575 266175,sq 5324175 2148750 79425,sq 5403600 2148750 186750,sq 5403600 2335500 29250,sq 5432850 2335500 157500,sq 5575050 0 1254150,sq 5575050 1254150 15300,sq 5590350 1254150 1238850] ++
  [sq 8116200 3780000 2871000]
def r0 : R := ⟨2671200,5304600,5445000,2633400⟩
def r1 : R := ⟨5304600,2493000,2811600,5445000⟩
def r2 : R := ⟨5304600,5304600,2811600,2633400⟩
def r3 : R := ⟨6829200,6651000,4158000,4336200⟩
def r4 : R := ⟨2671200,5304600,2811600,2633400⟩
def r5 : R := ⟨5304600,2493000,2811600,2633400⟩
def r6 : R := ⟨6829200,0,4158000,3780000⟩
def r7 : R := ⟨0,6829200,3780000,4158000⟩
def d0 : Row := [sq 8071200 1233000 9000,sq 8080200 2457000 36000,sq 8899200 2754000 54000,sq 9727200 2664000 144000,sq 8656200 2754000 243000,sq 9727200 2385000 279000,sq 8656200 2457000 297000,sq 8953200 2457000 351000,sq 9304200 2385000 423000,sq 8116200 2457000 540000,sq 9304200 1683000 702000,sq 8116200 2997000 783000] ++
  [sq 8899200 2808000 972000,sq 10006200 1683000 981000,sq 9871200 2664000 1116000,sq 8080200 1233000 1224000,sq 8071200 0 1233000,sq 6829200 0 1242000,sq 6829200 1242000 1251000,sq 9304200 0 1683000]
def d1 : Row := [sq 9736200 1233000 9000,sq 9700200 2457000 36000,sq 8863200 2754000 54000,sq 7945200 2664000 144000,sq 8917200 2754000 243000,sq 7810200 2385000 279000,sq 8863200 2457000 297000,sq 8512200 2457000 351000,sq 8089200 2385000 423000,sq 9160200 2457000 540000,sq 7810200 1683000 702000,sq 8917200 2997000 783000] ++
  [sq 7945200 2808000 972000,sq 6829200 1683000 981000,sq 6829200 2664000 1116000,sq 8512200 1233000 1224000,sq 8512200 0 1233000,sq 9745200 0 1242000,sq 9736200 1242000 1251000,sq 6829200 0 1683000]
def d2 : Row := [sq 8071200 2538000 9000,sq 8080200 1287000 36000,sq 8899200 972000 54000,sq 9727200 972000 144000,sq 8656200 783000 243000,sq 9727200 1116000 279000,sq 8656200 1026000 297000,sq 8953200 972000 351000,sq 9304200 972000 423000,sq 8116200 783000 540000,sq 9304200 1395000 702000,sq 8116200 0 783000] ++
  [sq 8899200 0 972000,sq 10006200 1116000 981000,sq 9871200 0 1116000,sq 8080200 1323000 1224000,sq 8071200 2547000 1233000,sq 6829200 2538000 1242000,sq 6829200 1287000 1251000,sq 9304200 2097000 1683000]
def d3 : Row := [sq 9736200 2538000 9000,sq 9700200 1287000 36000,sq 8863200 972000 54000,sq 7945200 972000 144000,sq 8917200 783000 243000,sq 7810200 1116000 279000,sq 8863200 1026000 297000,sq 8512200 972000 351000,sq 8089200 972000 423000,sq 9160200 783000 540000,sq 7810200 1395000 702000,sq 8917200 0 783000] ++
  [sq 7945200 0 972000,sq 6829200 1116000 981000,sq 6829200 0 1116000,sq 8512200 1323000 1224000,sq 8512200 2547000 1233000,sq 9745200 2538000 1242000,sq 9736200 1287000 1251000,sq 6829200 2097000 1683000]
def d4 : Row := [sq 8446200 8103000 33000,sq 7753200 10063200 46200,sq 8116200 7872000 66000,sq 7799400 9093000 184800,sq 7984200 7938000 198000,sq 8182200 7872000 264000,sq 8116200 7542000 330000,sq 7984200 8136000 495000,sq 8479200 8103000 528000,sq 8446200 7542000 561000,sq 7984200 8631000 646800,sq 7799400 9277800 831600] ++
  [sq 7753200 10109400 877800,sq 8116200 6651000 891000,sq 6829200 10063200 924000,sq 6829200 9093000 970200,sq 6829200 7938000 1155000,sq 9007200 6651000 1980000,sq 8631000 8631000 2356200]
def d5 : Row := [sq 9337200 8103000 33000,sq 10017000 10063200 46200,sq 9634200 7872000 66000,sq 9832200 9093000 184800,sq 9634200 7938000 198000,sq 9370200 7872000 264000,sq 9370200 7542000 330000,sq 9337200 8136000 495000,sq 8809200 8103000 528000,sq 8809200 7542000 561000,sq 9185400 8631000 646800,sq 9185400 9277800 831600] ++
  [sq 9185400 10109400 877800,sq 8809200 6651000 891000,sq 10063200 10063200 924000,sq 10017000 9093000 970200,sq 9832200 7938000 1155000,sq 6829200 6651000 1980000,sq 6829200 8631000 2356200]
def d6 : Row := [sq 8446200 9502200 33000,sq 7753200 7528800 46200,sq 8116200 9700200 66000,sq 7799400 8360400 184800,sq 7984200 9502200 198000,sq 8182200 9502200 264000,sq 8116200 9766200 330000,sq 7984200 9007200 495000,sq 8479200 9007200 528000,sq 8446200 9535200 561000,sq 7984200 8360400 646800,sq 7799400 7528800 831600] ++
  [sq 7753200 6651000 877800,sq 8116200 10096200 891000,sq 6829200 6651000 924000,sq 6829200 7575000 970200,sq 6829200 8545200 1155000,sq 9007200 9007200 1980000,sq 8631000 6651000 2356200]
def d7 : Row := [sq 9337200 9502200 33000,sq 10017000 7528800 46200,sq 9634200 9700200 66000,sq 9832200 8360400 184800,sq 9634200 9502200 198000,sq 9370200 9502200 264000,sq 9370200 9766200 330000,sq 9337200 9007200 495000,sq 8809200 9007200 528000,sq 8809200 9535200 561000,sq 9185400 8360400 646800,sq 9185400 7528800 831600] ++
  [sq 9185400 6651000 877800,sq 8809200 10096200 891000,sq 10063200 6651000 924000,sq 10017000 7575000 970200,sq 9832200 8545200 1155000,sq 6829200 9007200 1980000,sq 6829200 6651000 2356200]
def d8 : Row := [sq 1663200 9525600 37800,sq 2079000 7421400 75600,sq 1663200 9563400 163800,sq 1461600 9525600 201600,sq 1461600 9727200 365400,sq 1285200 9109800 415800,sq 1701000 9109800 453600,sq 2154600 7421400 516600,sq 1827000 9563400 529200,sq 2079000 6829200 592200,sq 1411200 6829200 667800,sq 1411200 7497000 743400] ++
  [sq 1285200 8240400 869400,sq 1461600 10092600 894600,sq 0 8240400 1285200,sq 0 6829200 1411200,sq 2356200 9563400 1423800,sq 0 9525600 1461600]
def d9 : Row := [sq 2079000 9525600 37800,sq 1625400 7421400 75600,sq 1953000 9563400 163800,sq 2116800 9525600 201600,sq 1953000 9727200 365400,sq 2079000 9109800 415800,sq 1625400 9109800 453600,sq 1108800 7421400 516600,sq 1423800 9563400 529200,sq 1108800 6829200 592200,sq 1701000 6829200 667800,sq 1625400 7497000 743400] ++
  [sq 1625400 8240400 869400,sq 1423800 10092600 894600,sq 2494800 8240400 1285200,sq 2368800 6829200 1411200,sq 0 9563400 1423800,sq 2318400 9525600 1461600]
def d10 : Row := [sq 1663200 8253000 37800,sq 2079000 10319400 75600,sq 1663200 8089200 163800,sq 1461600 8089200 201600,sq 1461600 7723800 365400,sq 1285200 8290800 415800,sq 1701000 8253000 453600,sq 2154600 9878400 516600,sq 1827000 7723800 529200,sq 2079000 10395000 592200,sq 1411200 10319400 667800,sq 1411200 9576000 743400] ++
  [sq 1285200 8706600 869400,sq 1461600 6829200 894600,sq 0 8290800 1285200,sq 0 9576000 1411200,sq 2356200 6829200 1423800,sq 0 6829200 1461600]
def d11 : Row := [sq 2079000 8253000 37800,sq 1625400 10319400 75600,sq 1953000 8089200 163800,sq 2116800 8089200 201600,sq 1953000 7723800 365400,sq 2079000 8290800 415800,sq 1625400 8253000 453600,sq 1108800 9878400 516600,sq 1423800 7723800 529200,sq 1108800 10395000 592200,sq 1701000 10319400 667800,sq 1625400 9576000 743400] ++
  [sq 1625400 8706600 869400,sq 1423800 6829200 894600,sq 2494800 8290800 1285200,sq 2368800 9576000 1411200,sq 0 6829200 1423800,sq 2318400 6829200 1461600]
def d12 : Row := [sq 7066800 6225300 89100,sq 7155900 5948100 118800,sq 7274700 5938200 128700,sq 6878700 6225300 188100,sq 7274700 5730300 207900,sq 7056900 5730300 217800,sq 6829200 6413400 237600,sq 7155900 6066900 247500,sq 6878700 5948100 277200,sq 7066800 6314400 336600,sq 7056900 5304600 425700,sq 6413400 5948100 465300] ++
  [sq 7482600 5304600 633600,sq 6413400 5304600 643500,sq 7403400 5938200 712800,sq 5304600 6413400 1524600]
def d13 : Row := [sq 3631500 6225300 89100,sq 3512700 5948100 118800,sq 3384000 5938200 128700,sq 3720600 6225300 188100,sq 3304800 5730300 207900,sq 3512700 5730300 217800,sq 3720600 6413400 237600,sq 3384000 6066900 247500,sq 3631500 5948100 277200,sq 3384000 6314400 336600,sq 3304800 5304600 425700,sq 3908700 5948100 465300] ++
  [sq 2671200 5304600 633600,sq 3730500 5304600 643500,sq 2671200 5938200 712800,sq 3958200 6413400 1524600]
def d14 : Row := [sq 7066800 6928200 89100,sq 7155900 7175700 118800,sq 7274700 7175700 128700,sq 6878700 6829200 188100,sq 7274700 7304400 207900,sq 7056900 7294500 217800,sq 6829200 6591600 237600,sq 7155900 6928200 247500,sq 6878700 7017300 277200,sq 7066800 6591600 336600,sq 7056900 7512300 425700,sq 6413400 6829200 465300] ++
  [sq 7482600 7304400 633600,sq 6413400 7294500 643500,sq 7403400 6591600 712800,sq 5304600 5304600 1524600]
def d15 : Row := [sq 3631500 6928200 89100,sq 3512700 7175700 118800,sq 3384000 7175700 128700,sq 3720600 6829200 188100,sq 3304800 7304400 207900,sq 3512700 7294500 217800,sq 3720600 6591600 237600,sq 3384000 6928200 247500,sq 3631500 7017300 277200,sq 3384000 6591600 336600,sq 3304800 7512300 425700,sq 3908700 6829200 465300] ++
  [sq 2671200 7304400 633600,sq 3730500 7294500 643500,sq 2671200 6591600 712800,sq 3958200 5304600 1524600]
def d16 : Row := [sq 6264900 6225300 89100,sq 6146100 5948100 118800,sq 6017400 5938200 128700,sq 6354000 6225300 188100,sq 5938200 5730300 207900,sq 6146100 5730300 217800,sq 6354000 6413400 237600,sq 6017400 6066900 247500,sq 6264900 5948100 277200,sq 6017400 6314400 336600,sq 5938200 5304600 425700,sq 6542100 5948100 465300] ++
  [sq 5304600 5304600 633600,sq 6363900 5304600 643500,sq 5304600 5938200 712800,sq 6591600 6413400 1524600]
def d17 : Row := [sq 7066800 4116600 89100,sq 7155900 4364100 118800,sq 7274700 4364100 128700,sq 6878700 4017600 188100,sq 7274700 4492800 207900,sq 7056900 4482900 217800,sq 6829200 3780000 237600,sq 7155900 4116600 247500,sq 6878700 4205700 277200,sq 7066800 3780000 336600,sq 7056900 4700700 425700,sq 6413400 4017600 465300] ++
  [sq 7482600 4492800 633600,sq 6413400 4482900 643500,sq 7403400 3780000 712800,sq 5304600 2493000 1524600]
def d18 : Row := [sq 6264900 4116600 89100,sq 6146100 4364100 118800,sq 6017400 4364100 128700,sq 6354000 4017600 188100,sq 5938200 4492800 207900,sq 6146100 4482900 217800,sq 6354000 3780000 237600,sq 6017400 4116600 247500,sq 6264900 4205700 277200,sq 6017400 3780000 336600,sq 5938200 4700700 425700,sq 6542100 4017600 465300] ++
  [sq 5304600 4492800 633600,sq 6363900 4482900 643500,sq 5304600 3780000 712800,sq 6591600 2493000 1524600]
def d19 : Row := [sq 6264900 6928200 89100,sq 6146100 7175700 118800,sq 6017400 7175700 128700,sq 6354000 6829200 188100,sq 5938200 7304400 207900,sq 6146100 7294500 217800,sq 6354000 6591600 237600,sq 6017400 6928200 247500,sq 6264900 7017300 277200,sq 6017400 6591600 336600,sq 5938200 7512300 425700,sq 6542100 6829200 465300] ++
  [sq 5304600 7304400 633600,sq 6363900 7294500 643500,sq 5304600 6591600 712800,sq 6591600 5304600 1524600]
def d20 : Row := [sq 4433400 6225300 89100,sq 4522500 5948100 118800,sq 4641300 5938200 128700,sq 4245300 6225300 188100,sq 4641300 5730300 207900,sq 4423500 5730300 217800,sq 4195800 6413400 237600,sq 4522500 6066900 247500,sq 4245300 5948100 277200,sq 4433400 6314400 336600,sq 4423500 5304600 425700,sq 3780000 5948100 465300] ++
  [sq 4849200 5304600 633600,sq 3780000 5304600 643500,sq 4770000 5938200 712800,sq 2671200 6413400 1524600]
def d21 : Row := [sq 4433400 6928200 89100,sq 4522500 7175700 118800,sq 4641300 7175700 128700,sq 4245300 6829200 188100,sq 4641300 7304400 207900,sq 4423500 7294500 217800,sq 4195800 6591600 237600,sq 4522500 6928200 247500,sq 4245300 7017300 277200,sq 4433400 6591600 336600,sq 4423500 7512300 425700,sq 3780000 6829200 465300] ++
  [sq 4849200 7304400 633600,sq 3780000 7294500 643500,sq 4770000 6591600 712800,sq 2671200 5304600 1524600]
def d22 : Row := [sq 7066800 3413700 89100,sq 7155900 3136500 118800,sq 7274700 3126600 128700,sq 6878700 3413700 188100,sq 7274700 2918700 207900,sq 7056900 2918700 217800,sq 6829200 3601800 237600,sq 7155900 3255300 247500,sq 6878700 3136500 277200,sq 7066800 3502800 336600,sq 7056900 2493000 425700,sq 6413400 3136500 465300] ++
  [sq 7482600 2493000 633600,sq 6413400 2493000 643500,sq 7403400 3126600 712800,sq 5304600 3601800 1524600]
def d23 : Row := [sq 6264900 3413700 89100,sq 6146100 3136500 118800,sq 6017400 3126600 128700,sq 6354000 3413700 188100,sq 5938200 2918700 207900,sq 6146100 2918700 217800,sq 6354000 3601800 237600,sq 6017400 3255300 247500,sq 6264900 3136500 277200,sq 6017400 3502800 336600,sq 5938200 2493000 425700,sq 6542100 3136500 465300] ++
  [sq 5304600 2493000 633600,sq 6363900 2493000 643500,sq 5304600 3126600 712800,sq 6591600 3601800 1524600]
def d24 : Row := [sq 5304600 5304600 1108800]
def d25 : Row := [sq 4374000 5304600 1108800]
def d26 : Row := [sq 5304600 6829200 1108800]
def d27 : Row := [sq 4374000 6829200 1108800]
def d28 : Row := [sq 7007400 5304600 1108800]
def d29 : Row := [sq 5304600 4017600 1108800]
def d30 : Row := [sq 7007400 4017600 1108800]
def d31 : Row := [sq 7007400 6829200 1108800]
def d32 : Row := [sq 2671200 5304600 1108800]
def d33 : Row := [sq 2671200 6829200 1108800]
def d34 : Row := [sq 5304600 2493000 1108800]
def d35 : Row := [sq 7007400 2493000 1108800]
def d36 : Row := [sq 0 6829200 1108800]
def d37 : Row := [sq 2671200 9878400 1108800]
def d38 : Row := [sq 0 9878400 1108800]
def d39 : Row := [sq 2671200 5304600 2633400]
def d40 : Row := [sq 5482800 5304600 2633400]
def d41 : Row := [sq 5304600 2493000 2811600]
def d42 : Row := [sq 5304600 5126400 2811600]
def e0 : Entry := ⟨[sq 6829200 6651000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d12 ++ d24 ++ d39 ++ d41,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,5,6]),(r2,[0,4,2,7]),(r3,[0,8,9,10])]⟩
def e1 : Entry := ⟨[sq 2671200 6651000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d13 ++ d25 ++ d40 ++ d41,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r4,[1,11,3,12])]⟩
def e2 : Entry := ⟨[sq 6829200 5304600 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d14 ++ d26 ++ d39 ++ d41,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,7,13,14]),(r2,[2,7,0,4])]⟩
def e3 : Entry := ⟨[sq 2671200 5304600 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d15 ++ d27 ++ d40 ++ d41,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r4,[3,12,1,11])]⟩
def e4 : Entry := ⟨[sq 5304600 6651000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d16 ++ d28 ++ d39 ++ d41,1,r2,⟨true,true,false⟩,[(r0,[4,11,7,12]),(r1,[4,0,6,5]),(r2,[4,0,7,2])]⟩
def e5 : Entry := ⟨[sq 6829200 2493000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d17 ++ d29 ++ d39 ++ d42,0,r1,⟨true,true,false⟩,[(r1,[5,6,0,4]),(r5,[5,6,13,14]),(r6,[5,15,16,17])]⟩
def e6 : Entry := ⟨[sq 5304600 2493000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d18 ++ d30 ++ d39 ++ d42,0,r1,⟨true,false,false⟩,[(r1,[6,5,4,0]),(r5,[6,5,14,13])]⟩
def e7 : Entry := ⟨[sq 5304600 5304600 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d19 ++ d31 ++ d39 ++ d41,2,r0,⟨false,true,false⟩,[(r0,[7,12,4,11]),(r1,[7,2,14,13]),(r2,[7,2,4,0])]⟩
def e8 : Entry := ⟨[sq 9700200 6651000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d5 ++ d8 ++ d12 ++ d24 ++ d39 ++ d41,7,r3,⟨true,false,false⟩,[(r3,[8,0,10,9])]⟩
def e9 : Entry := ⟨[sq 6829200 9700200 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d6 ++ d8 ++ d12 ++ d24 ++ d39 ++ d41,0,r3,⟨true,true,false⟩,[(r3,[9,10,0,8])]⟩
def e10 : Entry := ⟨[sq 9700200 9700200 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d7 ++ d8 ++ d12 ++ d24 ++ d39 ++ d41,0,r3,⟨true,false,false⟩,[(r3,[10,9,8,0])]⟩
def e11 : Entry := ⟨[sq 4195800 6651000 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d20 ++ d32 ++ d40 ++ d41,3,r0,⟨true,true,false⟩,[(r0,[11,4,12,7]),(r4,[11,1,12,3])]⟩
def e12 : Entry := ⟨[sq 4195800 5304600 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d21 ++ d33 ++ d40 ++ d41,0,r0,⟨false,true,false⟩,[(r0,[12,7,11,4]),(r4,[12,3,11,1]),(r7,[12,18,19,20])]⟩
def e13 : Entry := ⟨[sq 6829200 3839400 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d22 ++ d34 ++ d39 ++ d42,5,r1,⟨true,true,false⟩,[(r1,[13,14,2,7]),(r5,[13,14,5,6])]⟩
def e14 : Entry := ⟨[sq 5304600 3839400 1287000,sq 2154600 7938000 1625400] ++ d0 ++ d4 ++ d8 ++ d23 ++ d35 ++ d39 ++ d42,0,r1,⟨true,false,false⟩,[(r1,[14,13,7,2]),(r5,[14,13,6,5])]⟩
def e15 : Entry := ⟨[sq 9700200 2493000 1287000,sq 2154600 7938000 1625400] ++ d1 ++ d4 ++ d8 ++ d17 ++ d29 ++ d39 ++ d42,9,r6,⟨true,false,false⟩,[(r6,[15,5,17,16])]⟩
def e16 : Entry := ⟨[sq 6829200 0 1287000,sq 2154600 7938000 1625400] ++ d2 ++ d4 ++ d8 ++ d17 ++ d29 ++ d39 ++ d42,0,r6,⟨true,true,false⟩,[(r6,[16,17,5,15])]⟩
def e17 : Entry := ⟨[sq 9700200 0 1287000,sq 2154600 7938000 1625400] ++ d3 ++ d4 ++ d8 ++ d17 ++ d29 ++ d39 ++ d42,0,r6,⟨true,false,false⟩,[(r6,[17,16,15,5])]⟩
def e18 : Entry := ⟨[sq 4195800 5304600 1287000,sq 0 7938000 1625400] ++ d0 ++ d4 ++ d9 ++ d21 ++ d36 ++ d40 ++ d41,5,r7,⟨true,false,false⟩,[(r7,[18,12,20,19])]⟩
def e19 : Entry := ⟨[sq 4195800 5304600 1287000,sq 2154600 8253000 1625400] ++ d0 ++ d4 ++ d10 ++ d21 ++ d37 ++ d40 ++ d41,0,r7,⟨true,true,false⟩,[(r7,[19,20,12,18])]⟩
def e20 : Entry := ⟨[sq 4195800 5304600 1287000,sq 0 8253000 1625400] ++ d0 ++ d4 ++ d11 ++ d21 ++ d38 ++ d40 ++ d41,0,r7,⟨true,false,false⟩,[(r7,[20,19,18,12])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 21 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20])
    (join_all (hb0) hb1) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1

theorem certificate : Realizes 21 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex21

namespace Ex22

def side : ℕ := 3640
def pin : R := sq 1210 2440 1200
def base : Row := [pin,sq 0 0 1520,sq 0 1520 910,sq 0 2430 1210,sq 910 1520 610,sq 910 2130 300,sq 1210 2130 310,sq 1520 0 1080,sq 1520 1550 890,sq 2410 1830 580,sq 2410 2410 1230,sq 2600 0 1040] ++
  [sq 2600 1040 40,sq 2640 1040 280,sq 2920 1040 720,sq 2920 1760 70,sq 2990 1760 650]
def r0 : R := ⟨1520,1080,1120,470⟩
def r1 : R := ⟨1990,1080,650,470⟩
def r2 : R := ⟨2410,1320,510,510⟩
def r3 : R := ⟨1520,1080,650,470⟩
def d0 : Row := [sq 2765 1550 1,sq 2804 1544 7,sq 2544 1672 12,sq 2789 1551 22,sq 2765 1551 24,sq 2740 1550 25,sq 2811 1544 29,sq 2804 1513 31,sq 2729 1513 37,sq 2766 1513 38,sq 2666 1624 48,sq 2740 1575 49] ++
  [sq 2789 1573 51,sq 2729 1461 52,sq 2781 1459 54,sq 2666 1550 74,sq 2840 1544 80,sq 2835 1459 85,sq 2640 1461 89,sq 2544 1550 122,sq 2410 1550 134,sq 2640 1320 141]
def d1 : Row := [sq 2564 1550 1,sq 2519 1544 7,sq 2774 1672 12,sq 2519 1551 22,sq 2541 1551 24,sq 2565 1550 25,sq 2490 1544 29,sq 2495 1513 31,sq 2564 1513 37,sq 2526 1513 38,sq 2616 1624 48,sq 2541 1575 49] ++
  [sq 2490 1573 51,sq 2549 1461 52,sq 2495 1459 54,sq 2590 1550 74,sq 2410 1544 80,sq 2410 1459 85,sq 2601 1461 89,sq 2664 1550 122,sq 2786 1550 134,sq 2549 1320 141]
def d2 : Row := [sq 2765 1599 1,sq 2804 1599 7,sq 2544 1466 12,sq 2789 1577 22,sq 2765 1575 24,sq 2740 1575 25,sq 2811 1577 29,sq 2804 1606 31,sq 2729 1600 37,sq 2766 1599 38,sq 2666 1478 48,sq 2740 1526 49] ++
  [sq 2789 1526 51,sq 2729 1637 52,sq 2781 1637 54,sq 2666 1526 74,sq 2840 1526 80,sq 2835 1606 85,sq 2640 1600 89,sq 2544 1478 122,sq 2410 1466 134,sq 2640 1689 141]
def d3 : Row := [sq 2564 1599 1,sq 2519 1599 7,sq 2774 1466 12,sq 2519 1577 22,sq 2541 1575 24,sq 2565 1575 25,sq 2490 1577 29,sq 2495 1606 31,sq 2564 1600 37,sq 2526 1599 38,sq 2616 1478 48,sq 2541 1526 49] ++
  [sq 2490 1526 51,sq 2549 1637 52,sq 2495 1637 54,sq 2590 1526 74,sq 2410 1526 80,sq 2410 1606 85,sq 2601 1600 89,sq 2664 1478 122,sq 2786 1466 134,sq 2549 1689 141]
def d4 : Row := [sq 2640 1675 1,sq 2634 1714 7,sq 2762 1454 12,sq 2641 1699 22,sq 2641 1675 24,sq 2640 1650 25,sq 2634 1721 29,sq 2603 1714 31,sq 2603 1639 37,sq 2603 1676 38,sq 2714 1576 48,sq 2665 1650 49] ++
  [sq 2663 1699 51,sq 2551 1639 52,sq 2549 1691 54,sq 2640 1576 74,sq 2634 1750 80,sq 2549 1745 85,sq 2551 1550 89,sq 2640 1454 122,sq 2640 1320 134,sq 2410 1550 141]
def d5 : Row := [sq 2640 1474 1,sq 2634 1429 7,sq 2762 1684 12,sq 2641 1429 22,sq 2641 1451 24,sq 2640 1475 25,sq 2634 1400 29,sq 2603 1405 31,sq 2603 1474 37,sq 2603 1436 38,sq 2714 1526 48,sq 2665 1451 49] ++
  [sq 2663 1400 51,sq 2551 1459 52,sq 2549 1405 54,sq 2640 1500 74,sq 2634 1320 80,sq 2549 1320 85,sq 2551 1511 89,sq 2640 1574 122,sq 2640 1696 134,sq 2410 1459 141]
def d6 : Row := [sq 2689 1675 1,sq 2689 1714 7,sq 2556 1454 12,sq 2667 1699 22,sq 2665 1675 24,sq 2665 1650 25,sq 2667 1721 29,sq 2696 1714 31,sq 2690 1639 37,sq 2689 1676 38,sq 2568 1576 48,sq 2616 1650 49] ++
  [sq 2616 1699 51,sq 2727 1639 52,sq 2727 1691 54,sq 2616 1576 74,sq 2616 1750 80,sq 2696 1745 85,sq 2690 1550 89,sq 2568 1454 122,sq 2556 1320 134,sq 2779 1550 141]
def d7 : Row := [sq 2689 1474 1,sq 2689 1429 7,sq 2556 1684 12,sq 2667 1429 22,sq 2665 1451 24,sq 2665 1475 25,sq 2667 1400 29,sq 2696 1405 31,sq 2690 1474 37,sq 2689 1436 38,sq 2568 1526 48,sq 2616 1451 49] ++
  [sq 2616 1400 51,sq 2727 1459 52,sq 2727 1405 54,sq 2616 1500 74,sq 2616 1320 80,sq 2696 1320 85,sq 2690 1511 89,sq 2568 1574 122,sq 2556 1696 134,sq 2779 1459 141]
def d8 : Row := [sq 2210 1270 30,sq 2350 1270 50,sq 2350 1320 60,sq 2240 1270 110,sq 2240 1380 170,sq 2210 1080 190,sq 1990 1080 220,sq 2400 1080 240,sq 1990 1300 250]
def d9 : Row := [sq 1920 1270 30,sq 1760 1270 50,sq 1750 1320 60,sq 1810 1270 110,sq 1750 1380 170,sq 1760 1080 190,sq 1950 1080 220,sq 1520 1080 240,sq 1920 1300 250]
def d10 : Row := [sq 2210 1330 30,sq 2350 1310 50,sq 2350 1250 60,sq 2240 1250 110,sq 2240 1080 170,sq 2210 1360 190,sq 1990 1330 220,sq 2400 1310 240,sq 1990 1080 250]
def d11 : Row := [sq 1920 1330 30,sq 1760 1310 50,sq 1750 1250 60,sq 1810 1250 110,sq 1750 1080 170,sq 1760 1360 190,sq 1950 1330 220,sq 1520 1310 240,sq 1920 1080 250]
def d12 : Row := [sq 2390 1270 30,sq 2230 1270 50,sq 2220 1320 60,sq 2280 1270 110,sq 2220 1380 170,sq 2230 1080 190,sq 2420 1080 220,sq 1990 1080 240,sq 2390 1300 250]
def d13 : Row := [sq 2390 1330 30,sq 2230 1310 50,sq 2220 1250 60,sq 2280 1250 110,sq 2220 1080 170,sq 2230 1360 190,sq 2420 1330 220,sq 1990 1310 240,sq 2390 1080 250]
def d14 : Row := [sq 1740 1270 30,sq 1880 1270 50,sq 1880 1320 60,sq 1770 1270 110,sq 1770 1380 170,sq 1740 1080 190,sq 1520 1080 220,sq 1930 1080 240,sq 1520 1300 250]
def d15 : Row := [sq 1740 1330 30,sq 1880 1310 50,sq 1880 1250 60,sq 1770 1250 110,sq 1770 1080 170,sq 1740 1360 190,sq 1520 1330 220,sq 1930 1310 240,sq 1520 1080 250]
def d16 : Row := [sq 2781 1320 139,sq 2410 1684 146]
def d17 : Row := [sq 2410 1320 139,sq 2774 1684 146]
def d18 : Row := [sq 2781 1691 139,sq 2410 1320 146]
def d19 : Row := [sq 2410 1691 139,sq 2774 1320 146]
def d20 : Row := [sq 2714 1624 206]
def d21 : Row := [sq 2410 1624 206]
def d22 : Row := [sq 2714 1320 206]
def d23 : Row := [sq 2410 1320 206]
def d24 : Row := [sq 1520 1080 470]
def d25 : Row := [sq 2170 1080 470]
def e0 : Entry := ⟨[sq 2410 1320 230,sq 2556 1672 158] ++ d0 ++ d8 ++ d16 ++ d20 ++ d24,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,2,5]),(r2,[0,6,7,8,9,10,11,12])]⟩
def e1 : Entry := ⟨[sq 1520 1320 230,sq 2556 1672 158] ++ d0 ++ d9 ++ d16 ++ d20 ++ d25,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r3,[1,13,3,14])]⟩
def e2 : Entry := ⟨[sq 2410 1080 230,sq 2556 1672 158] ++ d0 ++ d10 ++ d16 ++ d20 ++ d24,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,5,0,4])]⟩
def e3 : Entry := ⟨[sq 1520 1080 230,sq 2556 1672 158] ++ d0 ++ d11 ++ d16 ++ d20 ++ d25,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r3,[3,14,1,13])]⟩
def e4 : Entry := ⟨[sq 1990 1320 230,sq 2556 1672 158] ++ d0 ++ d12 ++ d16 ++ d20 ++ d24,1,r1,⟨true,true,false⟩,[(r0,[4,13,5,14]),(r1,[4,0,5,2])]⟩
def e5 : Entry := ⟨[sq 1990 1080 230,sq 2556 1672 158] ++ d0 ++ d13 ++ d16 ++ d20 ++ d24,0,r0,⟨false,true,false⟩,[(r0,[5,14,4,13]),(r1,[5,2,4,0])]⟩
def e6 : Entry := ⟨[sq 2690 1320 230,sq 2616 1672 158] ++ d1 ++ d8 ++ d17 ++ d21 ++ d24,5,r2,⟨true,false,false⟩,[(r2,[6,0,8,7,10,9,12,11])]⟩
def e7 : Entry := ⟨[sq 2410 1600 230,sq 2556 1320 158] ++ d2 ++ d8 ++ d18 ++ d22 ++ d24,0,r2,⟨true,true,false⟩,[(r2,[7,8,0,6,11,12,9,10])]⟩
def e8 : Entry := ⟨[sq 2690 1600 230,sq 2616 1320 158] ++ d3 ++ d8 ++ d19 ++ d23 ++ d24,0,r2,⟨true,false,false⟩,[(r2,[8,7,6,0,12,11,10,9])]⟩
def e9 : Entry := ⟨[sq 2410 1320 230,sq 2762 1466 158] ++ d4 ++ d8 ++ d19 ++ d20 ++ d24,0,r2,⟨true,true,true⟩,[(r0,[9,15,16,17]),(r1,[9,18,16,19]),(r2,[9,11,10,12,0,7,6,8])]⟩
def e10 : Entry := ⟨[sq 2410 1600 230,sq 2762 1526 158] ++ d5 ++ d8 ++ d17 ++ d22 ++ d24,0,r2,⟨false,true,false⟩,[(r2,[10,12,9,11,6,8,0,7])]⟩
def e11 : Entry := ⟨[sq 2690 1320 230,sq 2410 1466 158] ++ d6 ++ d8 ++ d18 ++ d21 ++ d24,0,r2,⟨true,true,false⟩,[(r2,[11,9,12,10,7,0,8,6])]⟩
def e12 : Entry := ⟨[sq 2690 1600 230,sq 2410 1526 158] ++ d7 ++ d8 ++ d16 ++ d23 ++ d24,0,r2,⟨false,true,false⟩,[(r2,[12,10,11,9,8,6,7,0])]⟩
def e13 : Entry := ⟨[sq 1940 1320 230,sq 2556 1672 158] ++ d0 ++ d14 ++ d16 ++ d20 ++ d25,7,r0,⟨true,true,false⟩,[(r0,[13,4,14,5]),(r3,[13,1,14,3])]⟩
def e14 : Entry := ⟨[sq 1940 1080 230,sq 2556 1672 158] ++ d0 ++ d15 ++ d16 ++ d20 ++ d25,0,r0,⟨false,true,false⟩,[(r0,[14,5,13,4]),(r3,[14,3,13,1])]⟩
def e15 : Entry := ⟨[sq 1520 1320 230,sq 2762 1466 158] ++ d4 ++ d9 ++ d19 ++ d20 ++ d25,5,r0,⟨true,false,false⟩,[(r0,[15,9,17,16]),(r3,[15,20,17,21])]⟩
def e16 : Entry := ⟨[sq 2410 1080 230,sq 2762 1466 158] ++ d4 ++ d10 ++ d19 ++ d20 ++ d24,0,r0,⟨true,true,false⟩,[(r0,[16,17,9,15]),(r1,[16,19,9,18])]⟩
def e17 : Entry := ⟨[sq 1520 1080 230,sq 2762 1466 158] ++ d4 ++ d11 ++ d19 ++ d20 ++ d25,0,r0,⟨true,false,false⟩,[(r0,[17,16,15,9]),(r3,[17,21,15,20])]⟩
def e18 : Entry := ⟨[sq 1990 1320 230,sq 2762 1466 158] ++ d4 ++ d12 ++ d19 ++ d20 ++ d24,1,r1,⟨true,true,false⟩,[(r0,[18,20,19,21]),(r1,[18,9,19,16])]⟩
def e19 : Entry := ⟨[sq 1990 1080 230,sq 2762 1466 158] ++ d4 ++ d13 ++ d19 ++ d20 ++ d24,0,r0,⟨false,true,false⟩,[(r0,[19,21,18,20]),(r1,[19,16,18,9])]⟩
def e20 : Entry := ⟨[sq 1940 1320 230,sq 2762 1466 158] ++ d4 ++ d14 ++ d19 ++ d20 ++ d25,0,r0,⟨true,true,false⟩,[(r0,[20,18,21,19]),(r3,[20,15,21,17])]⟩
def e21 : Entry := ⟨[sq 1940 1080 230,sq 2762 1466 158] ++ d4 ++ d15 ++ d19 ++ d20 ++ d25,0,r0,⟨false,true,false⟩,[(r0,[21,19,20,18]),(r3,[21,17,20,15])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 22 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21])
    (join_all (hb0) hb1) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1

theorem certificate : Realizes 22 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex22

namespace Ex33

def side : ℕ := 322378056000
def pin : R := sq 177837660000 223783560000 71891820000
def base : Row := [pin,sq 0 92432340000 57864807000,sq 0 150297147000 49873824000,sq 0 200170971000 122207085000,sq 49873824000 150297147000 7990983000,sq 49873824000 158288130000 41882841000,sq 57864807000 92432340000 32675643000,sq 57864807000 125107983000 15450435000,sq 57864807000 140558418000 17729712000,sq 73315242000 125107983000 13171158000,sq 73315242000 138279141000 2279277000,sq 75594519000 138279141000 20008989000] ++
  [sq 86486400000 125107983000 4054050000,sq 86486400000 129162033000 9117108000,sq 90540450000 92432340000 12543277500,sq 90540450000 104975617500 9458865000,sq 90540450000 114434482500 9664492500,sq 90540450000 124098975000 5063058000,sq 91756665000 158288130000 11432421000,sq 91756665000 169720551000 30450420000,sq 95603508000 124098975000 26603577000,sq 95603508000 150702552000 7585578000,sq 99999315000 104975617500 4935060000,sq 99999315000 109910677500 4523805000] ++
  [sq 100204942500 114434482500 4318177500,sq 100204942500 118752660000 5346315000,sq 103083727500 92432340000 10692630000,sq 103083727500 103124970000 1850647500,sq 103189086000 150702552000 19017999000,sq 104523120000 109910677500 411255000,sq 104523120000 110321932500 7402590000,sq 104523120000 117724522500 1028137500,sq 104934375000 103124970000 7196962500,sq 105551257500 117724522500 6374452500,sq 111925710000 110321932500 3495667500,sq 111925710000 113817600000 10281375000] ++
  [sq 112131337500 103124970000 3906922500,sq 112131337500 107031892500 3290040000,sq 113776357500 92432340000 2529218250,sq 113776357500 94961558250 2107681875,sq 113776357500 97069240125 3793827375,sq 113776357500 100863067500 2261902500,sq 115421377500 107031892500 6785707500,sq 115884039375 94961558250 421536375,sq 115884039375 95383094625 1686145500,sq 116038260000 100863067500 6168825000,sq 116305575750 92432340000 2950754625,sq 117570184875 95383094625 2248194000] ++
  [sq 117570184875 97631288625 3231778875,sq 119256330375 92432340000 2388706125,sq 119256330375 94821046125 562048500,sq 119818378875 94821046125 1826657625,sq 119818378875 96647703750 983584875,sq 120801963750 96647703750 843072750,sq 120801963750 97490776500 1967169750,sq 120801963750 99457946250 1405121250,sq 121645036500 92432340000 3934339500,sq 121645036500 96366679500 1124097000,sq 122207085000 99457946250 6006243750,sq 122207085000 105464190000 9284193750] ++
  [sq 122207085000 114748383750 16159893750,sq 122207085000 130908277500 19161016875,sq 122207085000 150069294375 18083690625,sq 122207085000 168152985000 35090055000,sq 122207085000 243468225000 24520245750,sq 122207085000 267988470750 13693680000,sq 122207085000 281682150750 13137374250,sq 122207085000 294819525000 27558531000,sq 122769133500 96366679500 3091266750,sq 125579376000 92432340000 3653315250,sq 125579376000 96085655250 281024250,sq 125860400250 96085655250 3372291000] ++
  [sq 128213328750 99457946250 1019362500,sq 128213328750 100477308750 1708931250,sq 128213328750 102186240000 3277950000,sq 129232691250 92432340000 5506556250,sq 129232691250 97938896250 2538412500,sq 129922260000 100477308750 889443750,sq 129922260000 101366752500 819487500,sq 130741747500 101366752500 69956250,sq 130741747500 101436708750 749531250,sq 130811703750 100477308750 959400000,sq 131491278750 101436708750 279825000,sq 131491278750 101716533750 13031850000] ++
  [sq 131771103750 97938896250 3777637500,sq 134739247500 92432340000 4652090625,sq 134739247500 97084430625 854465625,sq 135344459250 281682150750 556305750,sq 135344459250 282238456500 3979725750,sq 135344459250 286218182250 8601342750,sq 135548741250 97938896250 44971875,sq 135548741250 97983868125 944409375,sq 135548741250 98928277500 2788256250,sq 135593713125 97084430625 899437500,sq 135900765000 267988470750 10826565750,sq 135900765000 278815036500 3423420000] ++
  [sq 136493150625 97084430625 1843846875,sq 138336997500 97084430625 1054340625,sq 138336997500 98138771250 649593750,sq 138336997500 98788365000 894440625,sq 138336997500 99682805625 2033728125,sq 138366978750 114748383750 8849465625,sq 138366978750 123597849375 7310428125,sq 138986591250 98138771250 404746875,sq 138986591250 98543518125 244846875,sq 139231438125 98543518125 1139287500,sq 139324185000 278815036500 7403145750,sq 139391338125 92432340000 5131790625] ++
  [sq 139391338125 97564130625 979387500,sq 140290775625 150069294375 1077326250,sq 140290775625 151146620625 17006364375,sq 140370725625 97564130625 4152403125,sq 141368101875 130908277500 4309305000,sq 141368101875 135217582500 15929038125,sq 143945802000 286218182250 2781528750,sq 143945802000 288999711000 5819814000,sq 144523128750 92432340000 12774011250,sq 144523128750 105206351250 4463208750,sq 144523128750 109669560000 2385508125,sq 144523128750 112055068125 2693315625] ++
  [sq 145677406875 123597849375 11619733125,sq 146727330750 243468225000 31110329250,sq 146727330750 274578554250 11382871500,sq 146727330750 285961425750 3038285250,sq 146908636875 109669560000 2077700625,sq 146908636875 111747260625 307807500,sq 147216444375 111747260625 1769893125,sq 147216444375 113517153750 10080695625,sq 148986337500 105206351250 8310802500,sq 149765616000 285961425750 8344586250,sq 149765616000 294306012000 6485479000,sq 149765616000 300791491000 7493486000] ++
  [sq 149765616000 308284977000 14093079000,sq 156251095000 294306012000 2586584000,sq 156251095000 296892596000 2149147000,sq 156251095000 299041743000 1749748000,sq 157259102000 300791491000 893893000,sq 157259102000 301685384000 6599593000,sq 158000843000 299041743000 399399000,sq 158000843000 299441142000 1198197000,sq 158000843000 300639339000 152152000,sq 158110202250 274578554250 19727457750,sq 158152995000 300639339000 1046045000,sq 158400242000 296892596000 437437000] ++
  [sq 158400242000 297330033000 2111109000,sq 158837679000 294306012000 3024021000,sq 159199040000 299441142000 2244242000,sq 160511351000 297330033000 1350349000,sq 160511351000 298680382000 760760000,sq 161272111000 298680382000 589589000,sq 161272111000 299269971000 171171000,sq 161443282000 299269971000 2415413000,sq 161861700000 294306012000 4963959000,sq 163858695000 299269971000 2966964000,sq 163858695000 302236935000 6162156000,sq 163858695000 308399091000 6709903200] ++
  [sq 163858695000 315108994200 7269061800,sq 166825659000 294306012000 4735731000,sq 166825659000 299041743000 3195192000,sq 170020851000 299041743000 1540539000,sq 170020851000 300582282000 7816809000,sq 170568598200 308399091000 6150744600,sq 170568598200 314549835600 559158600,sq 171127756800 314549835600 7828220400,sq 171561390000 294306012000 6276270000,sq 176719342800 308399091000 3914110200,sq 176719342800 312313201200 2236634400,sq 177837660000 295675380000 9927918000] ++
  [sq 177837660000 305603298000 2795793000,sq 178955977200 312313201200 1677475800,sq 178955977200 313990677000 3634530900,sq 178955977200 317625207900 4752848100,sq 180633453000 305603298000 6430323900,sq 180633453000 312033621900 1957055100,sq 181621440000 0 68108040000,sq 182590508100 312033621900 4473268800,sq 182590508100 316506890700 1118317200,sq 183708825300 316506890700 5871165300,sq 187063776900 305603298000 7548641100,sq 187063776900 313151939100 3354951600] ++
  [sq 187765578000 295675380000 5682877200,sq 187765578000 301358257200 4245040800,sq 189579990600 316506890700 838737900,sq 189579990600 317345628600 5032427400,sq 190418728500 313151939100 4193689500,sq 192010618800 301358257200 1437836400,sq 192010618800 302796093600 2807204400,sq 193448455200 295675380000 5751345600,sq 193448455200 301426725600 1369368000,sq 194612418000 305603298000 205405200,sq 194612418000 305808703200 16569352800,sq 194817823200 301426725600 4381977600] ++
  [sq 199199800800 295675380000 10133323200,sq 209333124000 295675380000 5956750800,sq 209333124000 301632130800 4176572400,sq 211181770800 305808703200 4724319600,sq 211181770800 310533022800 11845033200,sq 213509696400 301632130800 1780178400,sq 213509696400 303412309200 2396394000,sq 215289874800 295675380000 7736929200,sq 215906090400 303412309200 7120713600,sq 223026804000 295675380000 26702676000,sq 249729480000 0 19209960000,sq 249729480000 19209960000 13970880000] ++
  [sq 249729480000 33180840000 34927200000,sq 263700360000 19209960000 5239080000,sq 263700360000 24449040000 3841992000,sq 263700360000 28291032000 4889808000,sq 267542352000 24449040000 2794176000,sq 267542352000 27243216000 1047816000,sq 268590168000 27243216000 5937624000,sq 268939440000 0 23051952000,sq 268939440000 23051952000 1397088000,sq 270270000000 68108040000 16518902400,sq 270270000000 84626942400 13405392000,sq 270270000000 98032334400 24043219200] ++
  [sq 270270000000 122075553600 29059430400,sq 270270000000 151134984000 52108056000,sq 270336528000 23051952000 4191264000,sq 274527792000 23051952000 10128888000,sq 283675392000 84626942400 3113510400,sq 283675392000 87740452800 10291881600,sq 284656680000 23051952000 7334712000,sq 284656680000 30386664000 10094958720,sq 284656680000 40481622720 5783944320,sq 284656680000 46265567040 7005398400,sq 284656680000 53270965440 5927644800,sq 284656680000 59198610240 8909429760] ++
  [sq 286788902400 68108040000 19632412800,sq 290440624320 40481622720 4562490240,sq 290440624320 45044112960 1221454080,sq 290584324800 53270965440 3700287360,sq 290584324800 56971252800 2227357440,sq 291662078400 45044112960 8226852480,sq 291991392000 0 30386664000,sq 292811682240 56971252800 1472929920,sq 292811682240 58444182720 754427520,sq 293566109760 58444182720 9663857280,sq 293967273600 87740452800 9945936000,sq 293967273600 97686388800 345945600] ++
  [sq 294284612160 53270965440 5173217280,sq 294313219200 97686388800 13362148800,sq 294313219200 111048537600 11027016000,sq 294751638720 30386664000 4454714880,sq 294751638720 34841378880 4311014400,sq 294751638720 39152393280 1329229440,sq 295003114560 40481622720 1077753600,sq 295003114560 41559376320 3484736640,sq 296080868160 39152393280 2406983040,sq 298487851200 39152393280 574801920,sq 298487851200 39727195200 5316917760,sq 299062653120 34841378880 143700480] ++
  [sq 299062653120 34985079360 4742115840,sq 299206353600 30386664000 4598415360,sq 299329430400 122075553600 6010804800,sq 299329430400 128086358400 23048625600,sq 299457829440 53270965440 1401079680,sq 299457829440 54672045120 3772137600,sq 299888930880 45044112960 3915838080,sq 299888930880 48959951040 3341036160,sq 299888930880 52300987200 969978240,sq 300858909120 52300987200 2371057920,sq 303229967040 48959951040 8616640032,sq 303229967040 57576591072 7340100768] ++
  [sq 303229967040 64916691840 3191348160,sq 303804768960 30386664000 18573287040,sq 303913209600 87740452800 6183777600,sq 303913209600 93924230400 3762158400,sq 305340235200 111048537600 17037820800,sq 306421315200 64916691840 4467887424,sq 306421315200 69384579264 7020965952,sq 306421315200 76405545216 7659235584,sq 306421315200 84064780800 3675672000,sq 307675368000 93924230400 2421619200,sq 307675368000 96345849600 14702688000,sq 310096987200 84064780800 12281068800] ++
  [sq 310570067808 57576591072 5106157056,sq 310570067808 62682748128 2233943712,sq 310889202624 64916691840 1914808896,sq 310889202624 66831500736 2553078528,sq 311846607072 48959951040 4787022240,sq 311846607072 53746973280 3829617792,sq 312804011520 62682748128 4148752608,sq 313442281152 66831500736 8935774848,sq 313442281152 75767275584 638269632,sq 314080550784 75767275584 8297505216,sq 315676224864 53746973280 957404448,sq 315676224864 54704377728 6701831136] ++
  [sq 315676224864 61406208864 1276539264,sq 316633629312 48959951040 5744426688,sq 316952764128 61406208864 5425291872]
def r0 : R := ⟨0,0,181621440000,92432340000⟩
def r1 : R := ⟨92432340000,0,89189100000,92432340000⟩
def r2 : R := ⟨157297140000,68108040000,70270200000,42702660000⟩
def r3 : R := ⟨157297140000,68108040000,112972860000,42702660000⟩
def r4 : R := ⟨157297140000,68108040000,112972860000,155675520000⟩
def r5 : R := ⟨0,0,89189100000,92432340000⟩
def r6 : R := ⟨199999800000,68108040000,70270200000,42702660000⟩
def r7 : R := ⟨157297140000,181080900000,70270200000,42702660000⟩
def r8 : R := ⟨157297140000,181080900000,112972860000,42702660000⟩
def r9 : R := ⟨199999800000,181080900000,70270200000,42702660000⟩
def r10 : R := ⟨122207085000,203243040000,55630575000,40225185000⟩
def r11 : R := ⟨249729480000,203243040000,72648576000,46486440000⟩
def r12 : R := ⟨249729480000,203243040000,72648576000,119135016000⟩
def r13 : R := ⟨249729480000,275891616000,72648576000,46486440000⟩
def d0 : Row := [sq 285188904000 218378160000 216216000,sq 294486192000 224864640000 3027024000,sq 270270000000 218378160000 5405400000,sq 294486192000 218594376000 6270264000,sq 285188904000 218594376000 9297288000,sq 275675400000 218378160000 9513504000,sq 270270000000 203243040000 15135120000,sq 285405120000 203243040000 15351336000,sq 300756456000 203243040000 21621600000,sq 275675400000 227891664000 21837816000,sq 297513216000 224864640000 24864840000,sq 249729480000 223783560000 25945920000]
def d1 : Row := [sq 286702416000 218378160000 216216000,sq 274594320000 224864640000 3027024000,sq 296432136000 218378160000 5405400000,sq 271351080000 218594376000 6270264000,sq 277621344000 218594376000 9297288000,sq 286918632000 218378160000 9513504000,sq 286702416000 203243040000 15135120000,sq 271351080000 203243040000 15351336000,sq 249729480000 203243040000 21621600000,sq 274594320000 227891664000 21837816000,sq 249729480000 224864640000 24864840000,sq 296432136000 223783560000 25945920000]
def d2 : Row := [sq 285188904000 234378144000 216216000,sq 294486192000 225080856000 3027024000,sq 270270000000 229188960000 5405400000,sq 294486192000 228107880000 6270264000,sq 285188904000 225080856000 9297288000,sq 275675400000 225080856000 9513504000,sq 270270000000 234594360000 15135120000,sq 285405120000 234378144000 15351336000,sq 300756456000 228107880000 21621600000,sq 275675400000 203243040000 21837816000,sq 297513216000 203243040000 24864840000,sq 249729480000 203243040000 25945920000]
def d3 : Row := [sq 286702416000 234378144000 216216000,sq 274594320000 225080856000 3027024000,sq 296432136000 229188960000 5405400000,sq 271351080000 228107880000 6270264000,sq 277621344000 225080856000 9297288000,sq 286918632000 225080856000 9513504000,sq 286702416000 234594360000 15135120000,sq 271351080000 234378144000 15351336000,sq 249729480000 228107880000 21621600000,sq 274594320000 203243040000 21837816000,sq 249729480000 203243040000 24864840000,sq 296432136000 203243040000 25945920000]
def d4 : Row := [sq 285188904000 307026720000 216216000,sq 294486192000 297729432000 3027024000,sq 270270000000 301837536000 5405400000,sq 294486192000 300756456000 6270264000,sq 285188904000 297729432000 9297288000,sq 275675400000 297729432000 9513504000,sq 270270000000 307242936000 15135120000,sq 285405120000 307026720000 15351336000,sq 300756456000 300756456000 21621600000,sq 275675400000 275891616000 21837816000,sq 297513216000 275891616000 24864840000,sq 249729480000 275891616000 25945920000]
def d5 : Row := [sq 286702416000 307026720000 216216000,sq 274594320000 297729432000 3027024000,sq 296432136000 301837536000 5405400000,sq 271351080000 300756456000 6270264000,sq 277621344000 297729432000 9297288000,sq 286918632000 297729432000 9513504000,sq 286702416000 307242936000 15135120000,sq 271351080000 307026720000 15351336000,sq 249729480000 300756456000 21621600000,sq 274594320000 275891616000 21837816000,sq 249729480000 275891616000 24864840000,sq 296432136000 275891616000 25945920000]
def d6 : Row := [sq 285188904000 291026736000 216216000,sq 294486192000 297513216000 3027024000,sq 270270000000 291026736000 5405400000,sq 294486192000 291242952000 6270264000,sq 285188904000 291242952000 9297288000,sq 275675400000 291026736000 9513504000,sq 270270000000 275891616000 15135120000,sq 285405120000 275891616000 15351336000,sq 300756456000 275891616000 21621600000,sq 275675400000 300540240000 21837816000,sq 297513216000 297513216000 24864840000,sq 249729480000 296432136000 25945920000]
def d7 : Row := [sq 286702416000 291026736000 216216000,sq 274594320000 297513216000 3027024000,sq 296432136000 291026736000 5405400000,sq 271351080000 291242952000 6270264000,sq 277621344000 291242952000 9297288000,sq 286918632000 291026736000 9513504000,sq 286702416000 275891616000 15135120000,sq 271351080000 275891616000 15351336000,sq 249729480000 275891616000 21621600000,sq 274594320000 300540240000 21837816000,sq 249729480000 297513216000 24864840000,sq 296432136000 296432136000 25945920000]
def d8 : Row := [sq 205405200000 90270180000 1621620000,sq 175675500000 92432340000 5945940000,sq 181621440000 91891800000 6486480000,sq 175675500000 98378280000 12432420000,sq 157297140000 92432340000 18378360000,sq 188107920000 91891800000 18918900000,sq 205405200000 68108040000 22162140000,sq 181621440000 68108040000 23783760000]
def d9 : Row := [sq 177837660000 90270180000 1621620000,sq 203243040000 92432340000 5945940000,sq 196756560000 91891800000 6486480000,sq 196756560000 98378280000 12432420000,sq 209188980000 92432340000 18378360000,sq 177837660000 91891800000 18918900000,sq 157297140000 68108040000 22162140000,sq 179459280000 68108040000 23783760000]
def d10 : Row := [sq 205405200000 87026940000 1621620000,sq 175675500000 80540460000 5945940000,sq 181621440000 80540460000 6486480000,sq 175675500000 68108040000 12432420000,sq 157297140000 68108040000 18378360000,sq 188107920000 68108040000 18918900000,sq 205405200000 88648560000 22162140000,sq 181621440000 87026940000 23783760000]
def d11 : Row := [sq 177837660000 87026940000 1621620000,sq 203243040000 80540460000 5945940000,sq 196756560000 80540460000 6486480000,sq 196756560000 68108040000 12432420000,sq 209188980000 68108040000 18378360000,sq 177837660000 68108040000 18918900000,sq 157297140000 88648560000 22162140000,sq 179459280000 87026940000 23783760000]
def d12 : Row := [sq 220540320000 90270180000 1621620000,sq 245945700000 92432340000 5945940000,sq 239459220000 91891800000 6486480000,sq 239459220000 98378280000 12432420000,sq 251891640000 92432340000 18378360000,sq 220540320000 91891800000 18918900000,sq 199999800000 68108040000 22162140000,sq 222161940000 68108040000 23783760000]
def d13 : Row := [sq 220540320000 87026940000 1621620000,sq 245945700000 80540460000 5945940000,sq 239459220000 80540460000 6486480000,sq 239459220000 68108040000 12432420000,sq 251891640000 68108040000 18378360000,sq 220540320000 68108040000 18918900000,sq 199999800000 88648560000 22162140000,sq 222161940000 87026940000 23783760000]
def d14 : Row := [sq 205405200000 199999800000 1621620000,sq 175675500000 193513320000 5945940000,sq 181621440000 193513320000 6486480000,sq 175675500000 181080900000 12432420000,sq 157297140000 181080900000 18378360000,sq 188107920000 181080900000 18918900000,sq 205405200000 201621420000 22162140000,sq 181621440000 199999800000 23783760000]
def d15 : Row := [sq 220540320000 199999800000 1621620000,sq 245945700000 193513320000 5945940000,sq 239459220000 193513320000 6486480000,sq 239459220000 181080900000 12432420000,sq 251891640000 181080900000 18378360000,sq 220540320000 181080900000 18918900000,sq 199999800000 201621420000 22162140000,sq 222161940000 199999800000 23783760000]
def d16 : Row := [sq 248107860000 90270180000 1621620000,sq 218378160000 92432340000 5945940000,sq 224324100000 91891800000 6486480000,sq 218378160000 98378280000 12432420000,sq 199999800000 92432340000 18378360000,sq 230810580000 91891800000 18918900000,sq 248107860000 68108040000 22162140000,sq 224324100000 68108040000 23783760000]
def d17 : Row := [sq 248107860000 87026940000 1621620000,sq 218378160000 80540460000 5945940000,sq 224324100000 80540460000 6486480000,sq 218378160000 68108040000 12432420000,sq 199999800000 68108040000 18378360000,sq 230810580000 68108040000 18918900000,sq 248107860000 88648560000 22162140000,sq 224324100000 87026940000 23783760000]
def d18 : Row := [sq 177837660000 199999800000 1621620000,sq 203243040000 193513320000 5945940000,sq 196756560000 193513320000 6486480000,sq 196756560000 181080900000 12432420000,sq 209188980000 181080900000 18378360000,sq 177837660000 181080900000 18918900000,sq 157297140000 201621420000 22162140000,sq 179459280000 199999800000 23783760000]
def d19 : Row := [sq 248107860000 199999800000 1621620000,sq 218378160000 193513320000 5945940000,sq 224324100000 193513320000 6486480000,sq 218378160000 181080900000 12432420000,sq 199999800000 181080900000 18378360000,sq 230810580000 181080900000 18918900000,sq 248107860000 201621420000 22162140000,sq 224324100000 199999800000 23783760000]
def d20 : Row := [sq 205405200000 203243040000 1621620000,sq 175675500000 205405200000 5945940000,sq 181621440000 204864660000 6486480000,sq 175675500000 211351140000 12432420000,sq 157297140000 205405200000 18378360000,sq 188107920000 204864660000 18918900000,sq 205405200000 181080900000 22162140000,sq 181621440000 181080900000 23783760000]
def d21 : Row := [sq 220540320000 203243040000 1621620000,sq 245945700000 205405200000 5945940000,sq 239459220000 204864660000 6486480000,sq 239459220000 211351140000 12432420000,sq 251891640000 205405200000 18378360000,sq 220540320000 204864660000 18918900000,sq 199999800000 181080900000 22162140000,sq 222161940000 181080900000 23783760000]
def d22 : Row := [sq 177837660000 203243040000 1621620000,sq 203243040000 205405200000 5945940000,sq 196756560000 204864660000 6486480000,sq 196756560000 211351140000 12432420000,sq 209188980000 205405200000 18378360000,sq 177837660000 204864660000 18918900000,sq 157297140000 181080900000 22162140000,sq 179459280000 181080900000 23783760000]
def d23 : Row := [sq 248107860000 203243040000 1621620000,sq 218378160000 205405200000 5945940000,sq 224324100000 204864660000 6486480000,sq 218378160000 211351140000 12432420000,sq 199999800000 205405200000 18378360000,sq 230810580000 204864660000 18918900000,sq 248107860000 181080900000 22162140000,sq 224324100000 181080900000 23783760000]
def d24 : Row := [sq 141035895000 219504285000 2567565000,sq 153017865000 219504285000 4279275000,sq 153017865000 223783560000 5135130000,sq 143603460000 219504285000 9414405000,sq 143603460000 228918690000 14549535000,sq 141035895000 203243040000 16261245000,sq 122207085000 203243040000 18828810000,sq 158152995000 223783560000 19684665000,sq 122207085000 222071850000 21396375000]
def d25 : Row := [sq 156441285000 219504285000 2567565000,sq 142747605000 219504285000 4279275000,sq 141891750000 223783560000 5135130000,sq 147026880000 219504285000 9414405000,sq 141891750000 228918690000 14549535000,sq 142747605000 203243040000 16261245000,sq 159008850000 203243040000 18828810000,sq 122207085000 223783560000 19684665000,sq 156441285000 222071850000 21396375000]
def d26 : Row := [sq 141035895000 224639415000 2567565000,sq 153017865000 222927705000 4279275000,sq 153017865000 217792575000 5135130000,sq 143603460000 217792575000 9414405000,sq 143603460000 203243040000 14549535000,sq 141035895000 227206980000 16261245000,sq 122207085000 224639415000 18828810000,sq 158152995000 203243040000 19684665000,sq 122207085000 203243040000 21396375000]
def d27 : Row := [sq 156441285000 224639415000 2567565000,sq 142747605000 222927705000 4279275000,sq 141891750000 217792575000 5135130000,sq 147026880000 217792575000 9414405000,sq 141891750000 203243040000 14549535000,sq 142747605000 227206980000 16261245000,sq 159008850000 224639415000 18828810000,sq 122207085000 203243040000 19684665000,sq 156441285000 203243040000 21396375000]
def d28 : Row := [sq 154053900000 68108040000 3243240000,sq 136216080000 48648600000 4864860000,sq 141080940000 40540500000 12972960000,sq 136216080000 53513460000 17837820000,sq 136216080000 71351280000 21081060000,sq 154053900000 40540500000 27567540000,sq 141080940000 0 40540500000,sq 92432340000 48648600000 43783740000]
def d29 : Row := [sq 24324300000 68108040000 3243240000,sq 40540500000 48648600000 4864860000,sq 27567540000 40540500000 12972960000,sq 27567540000 53513460000 17837820000,sq 24324300000 71351280000 21081060000,sq 0 40540500000 27567540000,sq 0 0 40540500000,sq 45405360000 48648600000 43783740000]
def d30 : Row := [sq 154053900000 21081060000 3243240000,sq 136216080000 38918880000 4864860000,sq 141080940000 38918880000 12972960000,sq 136216080000 21081060000 17837820000,sq 136216080000 0 21081060000,sq 154053900000 24324300000 27567540000,sq 141080940000 51891840000 40540500000,sq 92432340000 0 43783740000]
def d31 : Row := [sq 24324300000 21081060000 3243240000,sq 40540500000 38918880000 4864860000,sq 27567540000 38918880000 12972960000,sq 27567540000 21081060000 17837820000,sq 24324300000 0 21081060000,sq 0 24324300000 27567540000,sq 0 51891840000 40540500000,sq 45405360000 0 43783740000]
def d32 : Row := [sq 116756640000 68108040000 3243240000,sq 132972840000 48648600000 4864860000,sq 119999880000 40540500000 12972960000,sq 119999880000 53513460000 17837820000,sq 116756640000 71351280000 21081060000,sq 92432340000 40540500000 27567540000,sq 92432340000 0 40540500000,sq 137837700000 48648600000 43783740000]
def d33 : Row := [sq 116756640000 21081060000 3243240000,sq 132972840000 38918880000 4864860000,sq 119999880000 38918880000 12972960000,sq 119999880000 21081060000 17837820000,sq 116756640000 0 21081060000,sq 92432340000 24324300000 27567540000,sq 92432340000 51891840000 40540500000,sq 137837700000 0 43783740000]
def d34 : Row := [sq 61621560000 68108040000 3243240000,sq 43783740000 48648600000 4864860000,sq 48648600000 40540500000 12972960000,sq 43783740000 53513460000 17837820000,sq 43783740000 71351280000 21081060000,sq 61621560000 40540500000 27567540000,sq 48648600000 0 40540500000,sq 0 48648600000 43783740000]
def d35 : Row := [sq 61621560000 21081060000 3243240000,sq 43783740000 38918880000 4864860000,sq 48648600000 38918880000 12972960000,sq 43783740000 21081060000 17837820000,sq 43783740000 0 21081060000,sq 61621560000 24324300000 27567540000,sq 48648600000 51891840000 40540500000,sq 0 0 43783740000]
def d36 : Row := [sq 157297140000 68108040000 24324300000]
def d37 : Row := [sq 0 68108040000 24324300000]
def d38 : Row := [sq 157297140000 0 24324300000]
def d39 : Row := [sq 0 0 24324300000]
def d40 : Row := [sq 92432340000 68108040000 24324300000]
def d41 : Row := [sq 92432340000 0 24324300000]
def d42 : Row := [sq 203243040000 68108040000 24324300000]
def d43 : Row := [sq 157297140000 86486400000 24324300000]
def d44 : Row := [sq 203243040000 86486400000 24324300000]
def d45 : Row := [sq 245945700000 68108040000 24324300000]
def d46 : Row := [sq 245945700000 86486400000 24324300000]
def d47 : Row := [sq 157297140000 199459260000 24324300000]
def d48 : Row := [sq 245945700000 199459260000 24324300000]
def d49 : Row := [sq 64864800000 68108040000 24324300000]
def d50 : Row := [sq 64864800000 0 24324300000]
def d51 : Row := [sq 199999800000 68108040000 24324300000]
def d52 : Row := [sq 199999800000 86486400000 24324300000]
def d53 : Row := [sq 203243040000 199459260000 24324300000]
def d54 : Row := [sq 199999800000 199459260000 24324300000]
def d55 : Row := [sq 157297140000 181080900000 24324300000]
def d56 : Row := [sq 245945700000 181080900000 24324300000]
def d57 : Row := [sq 203243040000 181080900000 24324300000]
def d58 : Row := [sq 199999800000 181080900000 24324300000]
def d59 : Row := [sq 227567340000 68108040000 42702660000]
def d60 : Row := [sq 157297140000 68108040000 42702660000]
def d61 : Row := [sq 227567340000 181080900000 42702660000]
def d62 : Row := [sq 157297140000 181080900000 42702660000]
def d63 : Row := [sq 249729480000 249729480000 72648576000]
def d64 : Row := [sq 249729480000 203243040000 72648576000]
def d65 : Row := [sq 0 0 92432340000]
def d66 : Row := [sq 89189100000 0 92432340000]
def d67 : Row := [sq 157297140000 110810700000 112972860000]
def d68 : Row := [sq 157297140000 68108040000 112972860000]
def e0 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d8 ++ d24 ++ d28 ++ d36 ++ d59 ++ d63 ++ d65 ++ d67,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,2,5]),(r2,[0,6,7,8]),(r3,[0,9,7,10]),(r4,[0,9,11,12])]⟩
def e1 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 40540500000 0 48648600000] ++ d0 ++ d8 ++ d24 ++ d29 ++ d37 ++ d59 ++ d63 ++ d66 ++ d67,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r5,[1,13,3,14])]⟩
def e2 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 92432340000 43783740000 48648600000] ++ d0 ++ d8 ++ d24 ++ d30 ++ d38 ++ d59 ++ d63 ++ d65 ++ d67,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,5,0,4])]⟩
def e3 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 40540500000 43783740000 48648600000] ++ d0 ++ d8 ++ d24 ++ d31 ++ d39 ++ d59 ++ d63 ++ d66 ++ d67,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r5,[3,14,1,13])]⟩
def e4 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 132972840000 0 48648600000] ++ d0 ++ d8 ++ d24 ++ d32 ++ d40 ++ d59 ++ d63 ++ d65 ++ d67,1,r1,⟨true,true,false⟩,[(r0,[4,13,5,14]),(r1,[4,0,5,2])]⟩
def e5 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 132972840000 43783740000 48648600000] ++ d0 ++ d8 ++ d24 ++ d33 ++ d41 ++ d59 ++ d63 ++ d65 ++ d67,0,r0,⟨false,true,false⟩,[(r0,[5,14,4,13]),(r1,[5,2,4,0])]⟩
def e6 : Entry := ⟨[sq 157297140000 90270180000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d9 ++ d24 ++ d28 ++ d42 ++ d59 ++ d63 ++ d65 ++ d67,5,r2,⟨true,false,false⟩,[(r2,[6,0,8,7]),(r3,[6,15,8,16]),(r4,[6,15,17,18])]⟩
def e7 : Entry := ⟨[sq 207026820000 68108040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d10 ++ d24 ++ d28 ++ d43 ++ d59 ++ d63 ++ d65 ++ d67,0,r2,⟨true,true,false⟩,[(r2,[7,8,0,6]),(r3,[7,10,0,9]),(r4,[7,10,19,20])]⟩
def e8 : Entry := ⟨[sq 157297140000 68108040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d11 ++ d24 ++ d28 ++ d44 ++ d59 ++ d63 ++ d65 ++ d67,0,r2,⟨true,false,false⟩,[(r2,[8,7,6,0]),(r3,[8,16,6,15]),(r4,[8,16,21,22])]⟩
def e9 : Entry := ⟨[sq 199999800000 90270180000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d12 ++ d24 ++ d28 ++ d45 ++ d60 ++ d63 ++ d65 ++ d67,1,r3,⟨true,true,false⟩,[(r3,[9,0,10,7]),(r4,[9,0,12,11]),(r6,[9,15,10,16])]⟩
def e10 : Entry := ⟨[sq 199999800000 68108040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d13 ++ d24 ++ d28 ++ d46 ++ d60 ++ d63 ++ d65 ++ d67,0,r3,⟨false,true,false⟩,[(r3,[10,7,9,0]),(r4,[10,7,20,19]),(r6,[10,16,9,15])]⟩
def e11 : Entry := ⟨[sq 207026820000 181080900000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d14 ++ d24 ++ d28 ++ d47 ++ d61 ++ d63 ++ d65 ++ d68,1,r4,⟨true,true,false⟩,[(r4,[11,12,0,9]),(r7,[11,17,19,21]),(r8,[11,12,19,20])]⟩
def e12 : Entry := ⟨[sq 199999800000 181080900000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d15 ++ d24 ++ d28 ++ d48 ++ d62 ++ d63 ++ d65 ++ d68,0,r4,⟨true,false,false⟩,[(r4,[12,11,9,0]),(r8,[12,11,20,19]),(r9,[12,18,20,22])]⟩
def e13 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 0 0 48648600000] ++ d0 ++ d8 ++ d24 ++ d34 ++ d49 ++ d59 ++ d63 ++ d66 ++ d67,7,r0,⟨true,true,false⟩,[(r0,[13,4,14,5]),(r5,[13,1,14,3])]⟩
def e14 : Entry := ⟨[sq 207026820000 90270180000 20540520000,sq 0 43783740000 48648600000] ++ d0 ++ d8 ++ d24 ++ d35 ++ d50 ++ d59 ++ d63 ++ d66 ++ d67,0,r0,⟨false,true,false⟩,[(r0,[14,5,13,4]),(r5,[14,3,13,1])]⟩
def e15 : Entry := ⟨[sq 249729480000 90270180000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d16 ++ d24 ++ d28 ++ d51 ++ d60 ++ d63 ++ d65 ++ d67,4,r6,⟨true,true,false⟩,[(r3,[15,6,16,8]),(r4,[15,6,18,17]),(r6,[15,9,16,10])]⟩
def e16 : Entry := ⟨[sq 249729480000 68108040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d17 ++ d24 ++ d28 ++ d52 ++ d60 ++ d63 ++ d65 ++ d67,0,r3,⟨false,true,false⟩,[(r3,[16,8,15,6]),(r4,[16,8,22,21]),(r6,[16,10,15,9])]⟩
def e17 : Entry := ⟨[sq 157297140000 181080900000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d18 ++ d24 ++ d28 ++ d53 ++ d61 ++ d63 ++ d65 ++ d68,1,r4,⟨true,true,false⟩,[(r4,[17,18,6,15]),(r7,[17,11,21,19]),(r8,[17,18,21,22])]⟩
def e18 : Entry := ⟨[sq 249729480000 181080900000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d19 ++ d24 ++ d28 ++ d54 ++ d62 ++ d63 ++ d65 ++ d68,0,r4,⟨true,false,false⟩,[(r4,[18,17,15,6]),(r8,[18,17,22,21]),(r9,[18,12,22,20])]⟩
def e19 : Entry := ⟨[sq 207026820000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d20 ++ d24 ++ d28 ++ d55 ++ d61 ++ d63 ++ d65 ++ d68,1,r7,⟨true,true,false⟩,[(r4,[19,20,7,10]),(r7,[19,21,11,17]),(r8,[19,20,11,12])]⟩
def e20 : Entry := ⟨[sq 199999800000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d21 ++ d24 ++ d28 ++ d56 ++ d62 ++ d63 ++ d65 ++ d68,0,r4,⟨true,false,false⟩,[(r4,[20,19,10,7]),(r8,[20,19,12,11]),(r9,[20,22,12,18])]⟩
def e21 : Entry := ⟨[sq 157297140000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d22 ++ d24 ++ d28 ++ d57 ++ d61 ++ d63 ++ d65 ++ d68,1,r7,⟨true,false,false⟩,[(r4,[21,22,8,16]),(r7,[21,19,17,11]),(r8,[21,22,17,18]),(r10,[21,23,24,25])]⟩
def e22 : Entry := ⟨[sq 249729480000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d63 ++ d65 ++ d68,0,r4,⟨true,false,false⟩,[(r4,[22,21,16,8]),(r8,[22,21,18,17]),(r9,[22,20,18,12]),(r11,[22,26,27,28]),(r12,[22,26,29,30])]⟩
def e23 : Entry := ⟨[sq 122207085000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d22 ++ d25 ++ d28 ++ d57 ++ d61 ++ d63 ++ d65 ++ d68,1,r10,⟨true,false,false⟩,[(r10,[23,21,25,24])]⟩
def e24 : Entry := ⟨[sq 157297140000 222927705000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d22 ++ d26 ++ d28 ++ d57 ++ d61 ++ d63 ++ d65 ++ d68,0,r10,⟨true,true,false⟩,[(r10,[24,25,21,23])]⟩
def e25 : Entry := ⟨[sq 122207085000 222927705000 20540520000,sq 92432340000 0 48648600000] ++ d0 ++ d22 ++ d27 ++ d28 ++ d57 ++ d61 ++ d63 ++ d65 ++ d68,0,r10,⟨true,false,false⟩,[(r10,[25,24,23,21])]⟩
def e26 : Entry := ⟨[sq 301837536000 203243040000 20540520000,sq 92432340000 0 48648600000] ++ d1 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d63 ++ d65 ++ d68,3,r11,⟨true,false,false⟩,[(r11,[26,22,28,27]),(r12,[26,22,30,29])]⟩
def e27 : Entry := ⟨[sq 249729480000 229188960000 20540520000,sq 92432340000 0 48648600000] ++ d2 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d63 ++ d65 ++ d68,0,r11,⟨true,true,false⟩,[(r11,[27,28,22,26]),(r12,[27,28,31,32])]⟩
def e28 : Entry := ⟨[sq 301837536000 229188960000 20540520000,sq 92432340000 0 48648600000] ++ d3 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d63 ++ d65 ++ d68,0,r11,⟨true,false,false⟩,[(r11,[28,27,26,22]),(r12,[28,27,32,31])]⟩
def e29 : Entry := ⟨[sq 249729480000 301837536000 20540520000,sq 92432340000 0 48648600000] ++ d4 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d64 ++ d65 ++ d68,2,r12,⟨true,true,false⟩,[(r12,[29,30,22,26]),(r13,[29,30,31,32])]⟩
def e30 : Entry := ⟨[sq 301837536000 301837536000 20540520000,sq 92432340000 0 48648600000] ++ d5 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d64 ++ d65 ++ d68,0,r12,⟨true,false,false⟩,[(r12,[30,29,26,22]),(r13,[30,29,32,31])]⟩
def e31 : Entry := ⟨[sq 249729480000 275891616000 20540520000,sq 92432340000 0 48648600000] ++ d6 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d64 ++ d65 ++ d68,0,r13,⟨true,true,false⟩,[(r12,[31,32,27,28]),(r13,[31,32,29,30])]⟩
def e32 : Entry := ⟨[sq 301837536000 275891616000 20540520000,sq 92432340000 0 48648600000] ++ d7 ++ d23 ++ d24 ++ d28 ++ d58 ++ d62 ++ d64 ++ d65 ++ d68,0,r12,⟨true,false,false⟩,[(r12,[32,31,28,27]),(r13,[32,31,30,29])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28] ++
  [e29,e30,e31,e32]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 33 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all p = true)
    (hb2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23] ++ [e24,e25,e26,e27,e28,e29,e30,e31,e32])
    (join_all (join_all (hb0) hb1) hb2) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1 b2

theorem certificate : Realizes 33 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex33

namespace Ex42

def side : ℕ := 6984450
def pin : R := sq 4157010 2373030 2827440
def base : Row := [pin,sq 0 4695570 1050390,sq 0 5745960 1238490,sq 1050390 4695570 394020,sq 1050390 5089590 287100,sq 1050390 5376690 181170,sq 1050390 5557860 188100,sq 1231560 5376690 174240,sq 1231560 5550930 6930,sq 1238490 5550930 366300,sq 1238490 5917230 338030,sq 1238490 6255260 297220] ++
  [sq 1238490 6552480 431970,sq 1337490 5089590 106920,sq 1337490 5196510 111870,sq 1337490 5308380 68310,sq 1405800 5308380 43560,sq 1405800 5351940 198990,sq 1444410 4695570 340560,sq 1444410 5036130 160380,sq 1449360 5196510 155430,sq 1535710 6255260 40810,sq 1535710 6296070 121660,sq 1535710 6417730 134750] ++
  [sq 1576520 5917230 297990,sq 1576520 6215220 80850,sq 1604790 5036130 180180,sq 1604790 5216310 700920,sq 1657370 6215220 142450,sq 1657370 6357670 60060,sq 1670460 6417730 46970,sq 1670460 6464700 211750,sq 1670460 6676450 308000,sq 1717430 6357670 107030,sq 1784970 4695570 520740,sq 1799820 6215220 74690] ++
  [sq 1799820 6289910 67760,sq 1824460 6357670 49280,sq 1824460 6406950 57750,sq 1867580 6289910 61600,sq 1867580 6351510 6160,sq 1873740 6351510 55440,sq 1874510 5917230 200970,sq 1874510 6118200 171710,sq 1882210 6406950 173250,sq 1882210 6580200 96250,sq 1929180 6289910 117040,sq 1978460 6580200 77000] ++
  [sq 1978460 6657200 157080,sq 1978460 6814280 170170,sq 2046220 6118200 29260,sq 2046220 6147460 259490,sq 2055460 6406950 250250,sq 2075480 5917230 230230,sq 2135540 6657200 143990,sq 2135540 6801190 13090,sq 2148630 6801190 183260,sq 2279530 6657200 91630,sq 2279530 6748830 52360,sq 2305710 5985870 605880] ++
  [sq 2305710 6591750 65450,sq 2331890 6748830 39270,sq 2331890 6788100 85085,sq 2331890 6873185 111265,sq 2371160 6591750 150535,sq 2371160 6742285 45815,sq 2416975 6742285 104720,sq 2416975 6847005 26180,sq 2443155 6847005 137445,sq 2521695 6591750 176715,sq 2521695 6768465 78540,sq 2580600 6847005 19635] ++
  [sq 2580600 6866640 117810,sq 2600235 6768465 98175,sq 2698410 6591750 149226,sq 2698410 6740976 243474,sq 2810610 0 648720,sq 2810610 648720 599760,sq 2810610 1248480 820080,sq 2810610 2068560 775710,sq 2810610 2844270 1346400,sq 2847636 6591750 63954,sq 2847636 6655704 85272,sq 2911590 5985870 460020] ++
  [sq 2911590 6445890 188496,sq 2911590 6634386 21318,sq 2932908 6634386 79662,sq 2932908 6714048 26928,sq 2941884 6740976 17952,sq 2941884 6758928 62832,sq 2941884 6821760 162690,sq 2959836 6714048 44880,sq 3004716 6714048 7854,sq 3004716 6721902 99858,sq 3012570 6634386 87516,sq 3100086 6445890 271524] ++
  [sq 3100086 6717414 4488,sq 3104574 6717414 267036,sq 3410370 648720 48960,sq 3410370 697680 324360,sq 3410370 1022040 226440,sq 3459330 0 209304,sq 3459330 209304 174420,sq 3459330 383724 313956,sq 3586320 2068560 205020,sq 3586320 2273580 570690,sq 3630690 1248480 133110,sq 3630690 1381590 526320] ++
  [sq 3630690 1907910 160650,sq 3633750 209304 34884,sq 3633750 244188 139536,sq 3636810 1022040 97920,sq 3636810 1119960 128520,sq 3668634 0 244188,sq 3734730 697680 422280,sq 3763800 1248480 1530,sq 3763800 1250010 131580,sq 3765330 1119960 130050,sq 3773286 244188 186048,sq 3773286 430236 267444] ++
  [sq 3791340 1907910 365670,sq 3895380 1119960 261630,sq 3912822 0 197676,sq 3912822 197676 46512,sq 3959334 197676 151164,sq 3959334 348840 81396,sq 4040730 348840 69768,sq 4040730 418608 162792,sq 4040730 581400 116280,sq 4110498 0 325584,sq 4110498 325584 93024,sq 4157010 581400 387000] ++
  [sq 4157010 968400 338400,sq 4157010 1306800 478170,sq 4157010 1784970 588060,sq 4203522 325584 255816,sq 4436082 0 302328,sq 4436082 302328 23256,sq 4459338 302328 279072,sq 4495410 968400 48600,sq 4495410 1017000 289800,sq 4544010 581400 194400,sq 4544010 775800 241200,sq 4635180 1306800 326700] ++
  [sq 4635180 1633500 151470,sq 4738410 0 725400,sq 4738410 725400 50400,sq 4745070 1784970 41580,sq 4745070 1826550 59400,sq 4745070 1885950 136620,sq 4745070 2022570 350460,sq 4785210 775800 3600,sq 4785210 779400 57600,sq 4785210 837000 71100,sq 4785210 908100 155700,sq 4785210 1063800 243000] ++
  [sq 4786650 1633500 175230,sq 4786650 1808730 17820,sq 4788810 725400 54000,sq 4804470 1808730 77220,sq 4842810 725400 98100,sq 4842810 823500 13500,sq 4856310 823500 84600,sq 4881690 1808730 213840,sq 4940910 725400 251100,sq 4940910 976500 87300,sq 4961880 1306800 501930,sq 5028210 976500 143100] ++
  [sq 5028210 1119600 187200,sq 5095530 1808730 564300,sq 5171310 976500 20700,sq 5171310 997200 122400,sq 5192010 725400 271800,sq 5215410 1119600 78300,sq 5215410 1197900 108900,sq 5293710 997200 170100,sq 5293710 1167300 30600,sq 5324310 1167300 139500,sq 5463810 0 1520640,sq 5463810 1520640 288090] ++
  [sq 5659830 1808730 92070,sq 5659830 1900800 472230,sq 5751900 1520640 380160,sq 6132060 1520640 852390]
def r0 : R := ⟨2305710,4190670,1851300,1795200⟩
def r1 : R := ⟨3371610,5200470,1828860,1783980⟩
def r2 : R := ⟨3371610,5200470,3612840,1783980⟩
def r3 : R := ⟨0,0,2810610,4695570⟩
def r4 : R := ⟨0,2810610,2810610,1884960⟩
def r5 : R := ⟨1884960,2810610,925650,1884960⟩
def r6 : R := ⟨1884960,3736260,925650,959310⟩
def r7 : R := ⟨5155590,5200470,1828860,1783980⟩
def r8 : R := ⟨0,2810610,925650,1884960⟩
def r9 : R := ⟨0,3736260,925650,959310⟩
def r10 : R := ⟨0,0,2810610,1884960⟩
def r11 : R := ⟨1884960,0,925650,959310⟩
def r12 : R := ⟨1884960,0,925650,1884960⟩
def r13 : R := ⟨0,0,925650,959310⟩
def r14 : R := ⟨0,0,925650,1884960⟩
def r15 : R := ⟨1884960,2810610,925650,959310⟩
def r16 : R := ⟨0,2810610,925650,959310⟩
def r17 : R := ⟨1884960,925650,925650,959310⟩
def r18 : R := ⟨0,925650,925650,959310⟩
def d0 : Row := [sq 2137410 3955050 33660,sq 2305710 4140180 50490,sq 2171070 4140180 134640,sq 2171070 3955050 185130,sq 2137410 3736260 218790,sq 1884960 3736260 252450,sq 1884960 3988710 286110,sq 1884960 4274820 420750,sq 2356200 3736260 454410]
def d1 : Row := [sq 639540 3955050 33660,sq 454410 4140180 50490,sq 504900 4140180 134640,sq 454410 3955050 185130,sq 454410 3736260 218790,sq 673200 3736260 252450,sq 639540 3988710 286110,sq 504900 4274820 420750,sq 0 3736260 454410]
def d2 : Row := [sq 2137410 706860 33660,sq 2305710 504900 50490,sq 2171070 420750 134640,sq 2171070 555390 185130,sq 2137410 740520 218790,sq 1884960 706860 252450,sq 1884960 420750 286110,sq 1884960 0 420750,sq 2356200 504900 454410]
def d3 : Row := [sq 639540 706860 33660,sq 454410 504900 50490,sq 504900 420750 134640,sq 454410 555390 185130,sq 454410 740520 218790,sq 673200 706860 252450,sq 639540 420750 286110,sq 504900 0 420750,sq 0 504900 454410]
def d4 : Row := [sq 2137410 3517470 33660,sq 2305710 3315510 50490,sq 2171070 3231360 134640,sq 2171070 3366000 185130,sq 2137410 3551130 218790,sq 1884960 3517470 252450,sq 1884960 3231360 286110,sq 1884960 2810610 420750,sq 2356200 3315510 454410]
def d5 : Row := [sq 639540 3517470 33660,sq 454410 3315510 50490,sq 504900 3231360 134640,sq 454410 3366000 185130,sq 454410 3551130 218790,sq 673200 3517470 252450,sq 639540 3231360 286110,sq 504900 2810610 420750,sq 0 3315510 454410]
def d6 : Row := [sq 2524500 3955050 33660,sq 2339370 4140180 50490,sq 2389860 4140180 134640,sq 2339370 3955050 185130,sq 2339370 3736260 218790,sq 2558160 3736260 252450,sq 2524500 3988710 286110,sq 2389860 4274820 420750,sq 1884960 3736260 454410]
def d7 : Row := [sq 2524500 3517470 33660,sq 2339370 3315510 50490,sq 2389860 3231360 134640,sq 2339370 3366000 185130,sq 2339370 3551130 218790,sq 2558160 3517470 252450,sq 2524500 3231360 286110,sq 2389860 2810610 420750,sq 1884960 3315510 454410]
def d8 : Row := [sq 2137410 4443120 33660,sq 2305710 4241160 50490,sq 2171070 4157010 134640,sq 2171070 4291650 185130,sq 2137410 4476780 218790,sq 1884960 4443120 252450,sq 1884960 4157010 286110,sq 1884960 3736260 420750,sq 2356200 4241160 454410]
def d9 : Row := [sq 2524500 4443120 33660,sq 2339370 4241160 50490,sq 2389860 4157010 134640,sq 2339370 4291650 185130,sq 2339370 4476780 218790,sq 2558160 4443120 252450,sq 2524500 4157010 286110,sq 2389860 3736260 420750,sq 1884960 4241160 454410]
def d10 : Row := [sq 252450 3955050 33660,sq 420750 4140180 50490,sq 286110 4140180 134640,sq 286110 3955050 185130,sq 252450 3736260 218790,sq 0 3736260 252450,sq 0 3988710 286110,sq 0 4274820 420750,sq 471240 3736260 454410]
def d11 : Row := [sq 252450 3517470 33660,sq 420750 3315510 50490,sq 286110 3231360 134640,sq 286110 3366000 185130,sq 252450 3551130 218790,sq 0 3517470 252450,sq 0 3231360 286110,sq 0 2810610 420750,sq 471240 3315510 454410]
def d12 : Row := [sq 639540 4443120 33660,sq 454410 4241160 50490,sq 504900 4157010 134640,sq 454410 4291650 185130,sq 454410 4476780 218790,sq 673200 4443120 252450,sq 639540 4157010 286110,sq 504900 3736260 420750,sq 0 4241160 454410]
def d13 : Row := [sq 252450 4443120 33660,sq 420750 4241160 50490,sq 286110 4157010 134640,sq 286110 4291650 185130,sq 252450 4476780 218790,sq 0 4443120 252450,sq 0 4157010 286110,sq 0 3736260 420750,sq 471240 4241160 454410]
def d14 : Row := [sq 2137410 1144440 33660,sq 2305710 1329570 50490,sq 2171070 1329570 134640,sq 2171070 1144440 185130,sq 2137410 925650 218790,sq 1884960 925650 252450,sq 1884960 1178100 286110,sq 1884960 1464210 420750,sq 2356200 925650 454410]
def d15 : Row := [sq 639540 1144440 33660,sq 454410 1329570 50490,sq 504900 1329570 134640,sq 454410 1144440 185130,sq 454410 925650 218790,sq 673200 925650 252450,sq 639540 1178100 286110,sq 504900 1464210 420750,sq 0 925650 454410]
def d16 : Row := [sq 2524500 706860 33660,sq 2339370 504900 50490,sq 2389860 420750 134640,sq 2339370 555390 185130,sq 2339370 740520 218790,sq 2558160 706860 252450,sq 2524500 420750 286110,sq 2389860 0 420750,sq 1884960 504900 454410]
def d17 : Row := [sq 2137410 218790 33660,sq 2305710 403920 50490,sq 2171070 403920 134640,sq 2171070 218790 185130,sq 2137410 0 218790,sq 1884960 0 252450,sq 1884960 252450 286110,sq 1884960 538560 420750,sq 2356200 0 454410]
def d18 : Row := [sq 2524500 218790 33660,sq 2339370 403920 50490,sq 2389860 403920 134640,sq 2339370 218790 185130,sq 2339370 0 218790,sq 2558160 0 252450,sq 2524500 252450 286110,sq 2389860 538560 420750,sq 1884960 0 454410]
def d19 : Row := [sq 2524500 1144440 33660,sq 2339370 1329570 50490,sq 2389860 1329570 134640,sq 2339370 1144440 185130,sq 2339370 925650 218790,sq 2558160 925650 252450,sq 2524500 1178100 286110,sq 2389860 1464210 420750,sq 1884960 925650 454410]
def d20 : Row := [sq 252450 706860 33660,sq 420750 504900 50490,sq 286110 420750 134640,sq 286110 555390 185130,sq 252450 740520 218790,sq 0 706860 252450,sq 0 420750 286110,sq 0 0 420750,sq 471240 504900 454410]
def d21 : Row := [sq 639540 218790 33660,sq 454410 403920 50490,sq 504900 403920 134640,sq 454410 218790 185130,sq 454410 0 218790,sq 673200 0 252450,sq 639540 252450 286110,sq 504900 538560 420750,sq 0 0 454410]
def d22 : Row := [sq 252450 218790 33660,sq 420750 403920 50490,sq 286110 403920 134640,sq 286110 218790 185130,sq 252450 0 218790,sq 0 0 252450,sq 0 252450 286110,sq 0 538560 420750,sq 471240 0 454410]
def d23 : Row := [sq 252450 1144440 33660,sq 420750 1329570 50490,sq 286110 1329570 134640,sq 286110 1144440 185130,sq 252450 925650 218790,sq 0 925650 252450,sq 0 1178100 286110,sq 0 1464210 420750,sq 471240 925650 454410]
def d24 : Row := [sq 2137410 3029400 33660,sq 2305710 3214530 50490,sq 2171070 3214530 134640,sq 2171070 3029400 185130,sq 2137410 2810610 218790,sq 1884960 2810610 252450,sq 1884960 3063060 286110,sq 1884960 3349170 420750,sq 2356200 2810610 454410]
def d25 : Row := [sq 2524500 3029400 33660,sq 2339370 3214530 50490,sq 2389860 3214530 134640,sq 2339370 3029400 185130,sq 2339370 2810610 218790,sq 2558160 2810610 252450,sq 2524500 3063060 286110,sq 2389860 3349170 420750,sq 1884960 2810610 454410]
def d26 : Row := [sq 639540 3029400 33660,sq 454410 3214530 50490,sq 504900 3214530 134640,sq 454410 3029400 185130,sq 454410 2810610 218790,sq 673200 2810610 252450,sq 639540 3063060 286110,sq 504900 3349170 420750,sq 0 2810610 454410]
def d27 : Row := [sq 252450 3029400 33660,sq 420750 3214530 50490,sq 286110 3214530 134640,sq 286110 3029400 185130,sq 252450 2810610 218790,sq 0 2810610 252450,sq 0 3063060 286110,sq 0 3349170 420750,sq 471240 2810610 454410]
def d28 : Row := [sq 2137410 1632510 33660,sq 2305710 1430550 50490,sq 2171070 1346400 134640,sq 2171070 1481040 185130,sq 2137410 1666170 218790,sq 1884960 1632510 252450,sq 1884960 1346400 286110,sq 1884960 925650 420750,sq 2356200 1430550 454410]
def d29 : Row := [sq 2524500 1632510 33660,sq 2339370 1430550 50490,sq 2389860 1346400 134640,sq 2339370 1481040 185130,sq 2339370 1666170 218790,sq 2558160 1632510 252450,sq 2524500 1346400 286110,sq 2389860 925650 420750,sq 1884960 1430550 454410]
def d30 : Row := [sq 639540 1632510 33660,sq 454410 1430550 50490,sq 504900 1346400 134640,sq 454410 1481040 185130,sq 454410 1666170 218790,sq 673200 1632510 252450,sq 639540 1346400 286110,sq 504900 925650 420750,sq 0 1430550 454410]
def d31 : Row := [sq 252450 1632510 33660,sq 420750 1430550 50490,sq 286110 1346400 134640,sq 286110 1481040 185130,sq 252450 1666170 218790,sq 0 1632510 252450,sq 0 1346400 286110,sq 0 925650 420750,sq 471240 1430550 454410]
def d32 : Row := [sq 3652110 5424870 56100,sq 3091110 5200470 224400,sq 3315510 5032170 392700,sq 3708210 5032170 448800,sq 3091110 5424870 561000,sq 3315510 4190670 841500,sq 2305710 4190670 1009800]
def d33 : Row := [sq 2754510 5424870 56100,sq 3147210 5200470 224400,sq 2754510 5032170 392700,sq 2305710 5032170 448800,sq 2810610 5424870 561000,sq 2305710 4190670 841500,sq 3147210 4190670 1009800]
def d34 : Row := [sq 3652110 4695570 56100,sq 3091110 4751670 224400,sq 3315510 4751670 392700,sq 3708210 4695570 448800,sq 3091110 4190670 561000,sq 3315510 5144370 841500,sq 2305710 4976070 1009800]
def d35 : Row := [sq 2754510 4695570 56100,sq 3147210 4751670 224400,sq 2754510 4751670 392700,sq 2305710 4695570 448800,sq 2810610 4190670 561000,sq 2305710 5144370 841500,sq 3147210 4976070 1009800]
def d36 : Row := [sq 4448730 5896110 89760,sq 4650690 5750250 145860,sq 4370190 5985870 168300,sq 4448730 5694150 201960,sq 4538490 5896110 258060,sq 4157010 5694150 291720,sq 4796550 5750250 403920,sq 4157010 5200470 493680,sq 4650690 5200470 549780,sq 4370190 6154170 830280]
def d37 : Row := [sq 4033590 5896110 89760,sq 3775530 5750250 145860,sq 4033590 5985870 168300,sq 3921390 5694150 201960,sq 3775530 5896110 258060,sq 4123350 5694150 291720,sq 3371610 5750250 403920,sq 3921390 5200470 493680,sq 3371610 5200470 549780,sq 3371610 6154170 830280]
def d38 : Row := [sq 4448730 6199050 89760,sq 4650690 6288810 145860,sq 4370190 6030750 168300,sq 4448730 6288810 201960,sq 4538490 6030750 258060,sq 4157010 6199050 291720,sq 4796550 6030750 403920,sq 4157010 6490770 493680,sq 4650690 6434670 549780,sq 4370190 5200470 830280]
def d39 : Row := [sq 4033590 6199050 89760,sq 3775530 6288810 145860,sq 4033590 6030750 168300,sq 3921390 6288810 201960,sq 3775530 6030750 258060,sq 4123350 6199050 291720,sq 3371610 6030750 403920,sq 3921390 6490770 493680,sq 3371610 6434670 549780,sq 3371610 5200470 830280]
def d40 : Row := [sq 5817570 5896110 89760,sq 5559510 5750250 145860,sq 5817570 5985870 168300,sq 5705370 5694150 201960,sq 5559510 5896110 258060,sq 5907330 5694150 291720,sq 5155590 5750250 403920,sq 5705370 5200470 493680,sq 5155590 5200470 549780,sq 5155590 6154170 830280]
def d41 : Row := [sq 5817570 6199050 89760,sq 5559510 6288810 145860,sq 5817570 6030750 168300,sq 5705370 6288810 201960,sq 5559510 6030750 258060,sq 5907330 6199050 291720,sq 5155590 6030750 403920,sq 5705370 6490770 493680,sq 5155590 6434670 549780,sq 5155590 5200470 830280]
def d42 : Row := [sq 6232710 5896110 89760,sq 6434670 5750250 145860,sq 6154170 5985870 168300,sq 6232710 5694150 201960,sq 6322470 5896110 258060,sq 5940990 5694150 291720,sq 6580530 5750250 403920,sq 5940990 5200470 493680,sq 6434670 5200470 549780,sq 6154170 6154170 830280]
def d43 : Row := [sq 6232710 6199050 89760,sq 6434670 6288810 145860,sq 6154170 6030750 168300,sq 6232710 6288810 201960,sq 6322470 6030750 258060,sq 5940990 6199050 291720,sq 6580530 6030750 403920,sq 5940990 6490770 493680,sq 6434670 6434670 549780,sq 6154170 5200470 830280]
def d44 : Row := [sq 2305710 5200470 785400]
def d45 : Row := [sq 3371610 5200470 785400]
def d46 : Row := [sq 2305710 4190670 785400]
def d47 : Row := [sq 3371610 4190670 785400]
def d48 : Row := [sq 4415070 5200470 785400]
def d49 : Row := [sq 3371610 6199050 785400]
def d50 : Row := [sq 4415070 6199050 785400]
def d51 : Row := [sq 6199050 5200470 785400]
def d52 : Row := [sq 6199050 6199050 785400]
def d53 : Row := [sq 5155590 5200470 785400]
def d54 : Row := [sq 5155590 6199050 785400]
def d55 : Row := [sq 1884960 2810610 925650]
def d56 : Row := [sq 0 2810610 925650]
def d57 : Row := [sq 1884960 959310 925650]
def d58 : Row := [sq 0 959310 925650]
def d59 : Row := [sq 1884960 3769920 925650]
def d60 : Row := [sq 0 3769920 925650]
def d61 : Row := [sq 1884960 0 925650]
def d62 : Row := [sq 0 0 925650]
def d63 : Row := [sq 5200470 5200470 1783980]
def d64 : Row := [sq 3371610 5200470 1783980]
def d65 : Row := [sq 0 2810610 1884960]
def d66 : Row := [sq 925650 2810610 1884960]
def d67 : Row := [sq 0 0 1884960]
def d68 : Row := [sq 925650 0 1884960]
def d69 : Row := [sq 0 0 2810610]
def d70 : Row := [sq 0 1884960 2810610]
def e0 : Entry := ⟨[sq 3652110 5480970 504900,sq 3371610 5985870 998580] ++ d0 ++ d32 ++ d36 ++ d44 ++ d55 ++ d63 ++ d65 ++ d69,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3])]⟩
def e1 : Entry := ⟨[sq 2305710 5480970 504900,sq 3371610 5985870 998580] ++ d0 ++ d33 ++ d36 ++ d45 ++ d55 ++ d63 ++ d65 ++ d69,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r1,[1,4,5,6]),(r2,[1,7,5,8])]⟩
def e2 : Entry := ⟨[sq 3652110 4190670 504900,sq 3371610 5985870 998580] ++ d0 ++ d34 ++ d36 ++ d46 ++ d55 ++ d63 ++ d65 ++ d69,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1])]⟩
def e3 : Entry := ⟨[sq 2305710 4190670 504900,sq 3371610 5985870 998580] ++ d0 ++ d35 ++ d36 ++ d47 ++ d55 ++ d63 ++ d65 ++ d69,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r3,[3,9,10,11]),(r4,[3,9,12,13]),(r5,[3,14,12,15]),(r6,[3,14,16,17])]⟩
def e4 : Entry := ⟨[sq 2305710 5480970 504900,sq 4201890 5985870 998580] ++ d0 ++ d33 ++ d37 ++ d48 ++ d55 ++ d63 ++ d65 ++ d69,2,r1,⟨true,false,false⟩,[(r1,[4,1,6,5]),(r2,[4,18,6,19])]⟩
def e5 : Entry := ⟨[sq 2305710 5480970 504900,sq 3371610 5200470 998580] ++ d0 ++ d33 ++ d38 ++ d49 ++ d55 ++ d63 ++ d65 ++ d69,0,r1,⟨true,true,false⟩,[(r1,[5,6,1,4]),(r2,[5,8,1,7])]⟩
def e6 : Entry := ⟨[sq 2305710 5480970 504900,sq 4201890 5200470 998580] ++ d0 ++ d33 ++ d39 ++ d50 ++ d55 ++ d63 ++ d65 ++ d69,0,r1,⟨true,false,false⟩,[(r1,[6,5,4,1]),(r2,[6,19,4,18])]⟩
def e7 : Entry := ⟨[sq 2305710 5480970 504900,sq 5985870 5985870 998580] ++ d0 ++ d33 ++ d40 ++ d51 ++ d55 ++ d64 ++ d65 ++ d69,1,r2,⟨true,true,false⟩,[(r2,[7,1,8,5]),(r7,[7,18,8,19])]⟩
def e8 : Entry := ⟨[sq 2305710 5480970 504900,sq 5985870 5200470 998580] ++ d0 ++ d33 ++ d41 ++ d52 ++ d55 ++ d64 ++ d65 ++ d69,0,r2,⟨false,true,false⟩,[(r2,[8,5,7,1]),(r7,[8,19,7,18])]⟩
def e9 : Entry := ⟨[sq 0 4190670 504900,sq 3371610 5985870 998580] ++ d1 ++ d35 ++ d36 ++ d47 ++ d56 ++ d63 ++ d66 ++ d69,5,r3,⟨true,false,false⟩,[(r3,[9,3,11,10]),(r4,[9,3,13,12]),(r8,[9,20,13,21]),(r9,[9,20,22,23])]⟩
def e10 : Entry := ⟨[sq 2305710 0 504900,sq 3371610 5985870 998580] ++ d2 ++ d35 ++ d36 ++ d47 ++ d57 ++ d63 ++ d67 ++ d70,0,r3,⟨true,true,false⟩,[(r3,[10,11,3,9]),(r10,[10,11,24,25]),(r11,[10,26,27,28]),(r12,[10,26,24,29])]⟩
def e11 : Entry := ⟨[sq 0 0 504900,sq 3371610 5985870 998580] ++ d3 ++ d35 ++ d36 ++ d47 ++ d58 ++ d63 ++ d68 ++ d70,0,r3,⟨true,false,false⟩,[(r3,[11,10,9,3]),(r10,[11,10,25,24]),(r13,[11,30,31,32]),(r14,[11,30,25,33])]⟩
def e12 : Entry := ⟨[sq 2305710 2810610 504900,sq 3371610 5985870 998580] ++ d4 ++ d35 ++ d36 ++ d47 ++ d59 ++ d63 ++ d65 ++ d69,2,r4,⟨true,true,false⟩,[(r3,[12,13,24,25]),(r4,[12,13,3,9]),(r5,[12,15,3,14]),(r15,[12,15,34,35])]⟩
def e13 : Entry := ⟨[sq 0 2810610 504900,sq 3371610 5985870 998580] ++ d5 ++ d35 ++ d36 ++ d47 ++ d60 ++ d63 ++ d66 ++ d69,0,r3,⟨true,false,false⟩,[(r3,[13,12,25,24]),(r4,[13,12,9,3]),(r8,[13,21,9,20]),(r16,[13,21,36,37])]⟩
def e14 : Entry := ⟨[sq 1884960 4190670 504900,sq 3371610 5985870 998580] ++ d6 ++ d35 ++ d36 ++ d47 ++ d55 ++ d63 ++ d65 ++ d69,1,r5,⟨true,true,false⟩,[(r3,[14,20,26,30]),(r4,[14,20,15,21]),(r5,[14,3,15,12]),(r6,[14,3,17,16])]⟩
def e15 : Entry := ⟨[sq 1884960 2810610 504900,sq 3371610 5985870 998580] ++ d7 ++ d35 ++ d36 ++ d47 ++ d59 ++ d63 ++ d65 ++ d69,0,r4,⟨false,true,false⟩,[(r3,[15,21,29,33]),(r4,[15,21,14,20]),(r5,[15,12,14,3]),(r15,[15,12,35,34])]⟩
def e16 : Entry := ⟨[sq 2305710 3736260 504900,sq 3371610 5985870 998580] ++ d8 ++ d35 ++ d36 ++ d47 ++ d55 ++ d63 ++ d65 ++ d69,1,r6,⟨true,true,false⟩,[(r3,[16,22,27,31]),(r4,[16,22,34,36]),(r5,[16,17,34,35]),(r6,[16,17,3,14])]⟩
def e17 : Entry := ⟨[sq 1884960 3736260 504900,sq 3371610 5985870 998580] ++ d9 ++ d35 ++ d36 ++ d47 ++ d55 ++ d63 ++ d65 ++ d69,0,r5,⟨true,false,false⟩,[(r3,[17,23,28,32]),(r4,[17,23,35,37]),(r5,[17,16,35,34]),(r6,[17,16,14,3])]⟩
def e18 : Entry := ⟨[sq 2305710 5480970 504900,sq 5155590 5985870 998580] ++ d0 ++ d33 ++ d42 ++ d53 ++ d55 ++ d64 ++ d65 ++ d69,9,r7,⟨true,true,false⟩,[(r2,[18,4,19,6]),(r7,[18,7,19,8])]⟩
def e19 : Entry := ⟨[sq 2305710 5480970 504900,sq 5155590 5200470 998580] ++ d0 ++ d33 ++ d43 ++ d54 ++ d55 ++ d64 ++ d65 ++ d69,0,r2,⟨false,true,false⟩,[(r2,[19,6,18,4]),(r7,[19,8,18,7])]⟩
def e20 : Entry := ⟨[sq 420750 4190670 504900,sq 3371610 5985870 998580] ++ d10 ++ d35 ++ d36 ++ d47 ++ d56 ++ d63 ++ d66 ++ d69,4,r4,⟨true,true,false⟩,[(r3,[20,14,30,26]),(r4,[20,14,21,15]),(r8,[20,9,21,13]),(r9,[20,9,23,22])]⟩
def e21 : Entry := ⟨[sq 420750 2810610 504900,sq 3371610 5985870 998580] ++ d11 ++ d35 ++ d36 ++ d47 ++ d60 ++ d63 ++ d66 ++ d69,0,r4,⟨false,true,false⟩,[(r3,[21,15,33,29]),(r4,[21,15,20,14]),(r8,[21,13,20,9]),(r16,[21,13,37,36])]⟩
def e22 : Entry := ⟨[sq 0 3736260 504900,sq 3371610 5985870 998580] ++ d12 ++ d35 ++ d36 ++ d47 ++ d56 ++ d63 ++ d66 ++ d69,1,r9,⟨true,true,false⟩,[(r3,[22,16,31,27]),(r4,[22,16,36,34]),(r8,[22,23,36,37]),(r9,[22,23,9,20])]⟩
def e23 : Entry := ⟨[sq 420750 3736260 504900,sq 3371610 5985870 998580] ++ d13 ++ d35 ++ d36 ++ d47 ++ d56 ++ d63 ++ d66 ++ d69,0,r8,⟨true,false,false⟩,[(r3,[23,17,32,28]),(r4,[23,17,37,35]),(r8,[23,22,37,36]),(r9,[23,22,20,9])]⟩
def e24 : Entry := ⟨[sq 2305710 1380060 504900,sq 3371610 5985870 998580] ++ d14 ++ d35 ++ d36 ++ d47 ++ d61 ++ d63 ++ d67 ++ d70,10,r3,⟨true,true,false⟩,[(r3,[24,25,12,13]),(r10,[24,25,10,11]),(r12,[24,29,10,26]),(r17,[24,29,38,39])]⟩
def e25 : Entry := ⟨[sq 0 1380060 504900,sq 3371610 5985870 998580] ++ d15 ++ d35 ++ d36 ++ d47 ++ d62 ++ d63 ++ d68 ++ d70,0,r3,⟨true,false,false⟩,[(r3,[25,24,13,12]),(r10,[25,24,11,10]),(r14,[25,33,11,30]),(r18,[25,33,40,41])]⟩
def e26 : Entry := ⟨[sq 1884960 0 504900,sq 3371610 5985870 998580] ++ d16 ++ d35 ++ d36 ++ d47 ++ d57 ++ d63 ++ d67 ++ d70,1,r12,⟨true,true,false⟩,[(r3,[26,30,14,20]),(r10,[26,30,29,33]),(r11,[26,10,28,27]),(r12,[26,10,29,24])]⟩
def e27 : Entry := ⟨[sq 2305710 454410 504900,sq 3371610 5985870 998580] ++ d17 ++ d35 ++ d36 ++ d47 ++ d57 ++ d63 ++ d67 ++ d70,0,r11,⟨true,true,false⟩,[(r3,[27,31,16,22]),(r10,[27,31,38,40]),(r11,[27,28,10,26]),(r12,[27,28,38,39])]⟩
def e28 : Entry := ⟨[sq 1884960 454410 504900,sq 3371610 5985870 998580] ++ d18 ++ d35 ++ d36 ++ d47 ++ d57 ++ d63 ++ d67 ++ d70,0,r11,⟨true,false,false⟩,[(r3,[28,32,17,23]),(r10,[28,32,39,41]),(r11,[28,27,26,10]),(r12,[28,27,39,38])]⟩
def e29 : Entry := ⟨[sq 1884960 1380060 504900,sq 3371610 5985870 998580] ++ d19 ++ d35 ++ d36 ++ d47 ++ d61 ++ d63 ++ d67 ++ d70,2,r10,⟨false,true,false⟩,[(r3,[29,33,15,21]),(r10,[29,33,26,30]),(r12,[29,24,26,10]),(r17,[29,24,39,38])]⟩
def e30 : Entry := ⟨[sq 420750 0 504900,sq 3371610 5985870 998580] ++ d20 ++ d35 ++ d36 ++ d47 ++ d58 ++ d63 ++ d68 ++ d70,0,r10,⟨true,true,false⟩,[(r3,[30,26,20,14]),(r10,[30,26,33,29]),(r13,[30,11,32,31]),(r14,[30,11,33,25])]⟩
def e31 : Entry := ⟨[sq 0 454410 504900,sq 3371610 5985870 998580] ++ d21 ++ d35 ++ d36 ++ d47 ++ d58 ++ d63 ++ d68 ++ d70,0,r13,⟨true,true,false⟩,[(r3,[31,27,22,16]),(r10,[31,27,40,38]),(r13,[31,32,11,30]),(r14,[31,32,40,41])]⟩
def e32 : Entry := ⟨[sq 420750 454410 504900,sq 3371610 5985870 998580] ++ d22 ++ d35 ++ d36 ++ d47 ++ d58 ++ d63 ++ d68 ++ d70,0,r13,⟨true,false,false⟩,[(r3,[32,28,23,17]),(r10,[32,28,41,39]),(r13,[32,31,30,11]),(r14,[32,31,41,40])]⟩
def e33 : Entry := ⟨[sq 420750 1380060 504900,sq 3371610 5985870 998580] ++ d23 ++ d35 ++ d36 ++ d47 ++ d62 ++ d63 ++ d68 ++ d70,2,r10,⟨false,true,false⟩,[(r3,[33,29,21,15]),(r10,[33,29,30,26]),(r14,[33,25,30,11]),(r18,[33,25,41,40])]⟩
def e34 : Entry := ⟨[sq 2305710 3265020 504900,sq 3371610 5985870 998580] ++ d24 ++ d35 ++ d36 ++ d47 ++ d59 ++ d63 ++ d65 ++ d69,11,r4,⟨true,true,false⟩,[(r3,[34,36,38,40]),(r4,[34,36,16,22]),(r5,[34,35,16,17]),(r15,[34,35,12,15])]⟩
def e35 : Entry := ⟨[sq 1884960 3265020 504900,sq 3371610 5985870 998580] ++ d25 ++ d35 ++ d36 ++ d47 ++ d59 ++ d63 ++ d65 ++ d69,0,r5,⟨true,false,false⟩,[(r3,[35,37,39,41]),(r4,[35,37,17,23]),(r5,[35,34,17,16]),(r15,[35,34,15,12])]⟩
def e36 : Entry := ⟨[sq 0 3265020 504900,sq 3371610 5985870 998580] ++ d26 ++ d35 ++ d36 ++ d47 ++ d60 ++ d63 ++ d66 ++ d69,1,r3,⟨true,false,false⟩,[(r3,[36,34,40,38]),(r4,[36,34,22,16]),(r8,[36,37,22,23]),(r16,[36,37,13,21])]⟩
def e37 : Entry := ⟨[sq 420750 3265020 504900,sq 3371610 5985870 998580] ++ d27 ++ d35 ++ d36 ++ d47 ++ d60 ++ d63 ++ d66 ++ d69,0,r8,⟨true,false,false⟩,[(r3,[37,35,41,39]),(r4,[37,35,23,17]),(r8,[37,36,23,22]),(r16,[37,36,21,13])]⟩
def e38 : Entry := ⟨[sq 2305710 925650 504900,sq 3371610 5985870 998580] ++ d28 ++ d35 ++ d36 ++ d47 ++ d61 ++ d63 ++ d67 ++ d70,1,r3,⟨true,true,false⟩,[(r3,[38,40,34,36]),(r10,[38,40,27,31]),(r12,[38,39,27,28]),(r17,[38,39,24,29])]⟩
def e39 : Entry := ⟨[sq 1884960 925650 504900,sq 3371610 5985870 998580] ++ d29 ++ d35 ++ d36 ++ d47 ++ d61 ++ d63 ++ d67 ++ d70,0,r12,⟨true,false,false⟩,[(r3,[39,41,35,37]),(r10,[39,41,28,32]),(r12,[39,38,28,27]),(r17,[39,38,29,24])]⟩
def e40 : Entry := ⟨[sq 0 925650 504900,sq 3371610 5985870 998580] ++ d30 ++ d35 ++ d36 ++ d47 ++ d62 ++ d63 ++ d68 ++ d70,1,r3,⟨true,false,false⟩,[(r3,[40,38,36,34]),(r10,[40,38,31,27]),(r14,[40,41,31,32]),(r18,[40,41,25,33])]⟩
def e41 : Entry := ⟨[sq 420750 925650 504900,sq 3371610 5985870 998580] ++ d31 ++ d35 ++ d36 ++ d47 ++ d62 ++ d63 ++ d68 ++ d70,0,r14,⟨true,false,false⟩,[(r3,[41,39,37,35]),(r10,[41,39,32,28]),(r14,[41,40,32,31]),(r18,[41,40,33,25])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28] ++
  [e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 42 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b3 : [e36,e37,e38,e39,e40,e41].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all p = true)
    (hb2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all p = true)
    (hb3 : [e36,e37,e38,e39,e40,e41].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23] ++ [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35] ++ [e36,e37,e38,e39,e40,e41])
    (join_all (join_all (join_all (hb0) hb1) hb2) hb3) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1 b2 b3

theorem certificate : Realizes 42 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex42

namespace Ex44

def side : ℕ := 123900
def pin : R := sq 43960 87640 36260
def base : Row := [pin,sq 0 46830 33110,sq 0 79940 43960,sq 33110 46830 22260,sq 33110 69090 10850,sq 43960 69090 18550,sq 55370 46830 12040,sq 55370 58870 5880,sq 55370 64750 4340,sq 59710 64750 1540,sq 59710 66290 2800,sq 61250 58870 6160] ++
  [sq 61250 65030 1260,sq 62510 65030 4900,sq 62510 69930 17710,sq 67410 46830 23100,sq 80220 69930 10290,sq 80220 80220 43680]
def r0 : R := ⟨0,0,100380,46830⟩
def r1 : R := ⟨46830,0,53550,46830⟩
def r2 : R := ⟨90510,36960,33390,43260⟩
def r3 : R := ⟨100380,0,23520,36960⟩
def r4 : R := ⟨0,0,53550,46830⟩
def d0 : Row := [sq 90510 36750 210,sq 84420 10710 630,sq 80430 35910 840,sq 81270 24150 3150,sq 81690 7350 3360,sq 85050 7350 3990,sq 81690 0 7350,sq 81270 27300 9450,sq 90720 27300 9660,sq 80430 36750 10080,sq 70980 0 10710,sq 69510 35910 10920] ++
  [sq 89040 0 11340,sq 69510 24150 11760,sq 70980 10710 13440,sq 84420 11340 15960,sq 46830 24150 22680,sq 46830 0 24150]
def d1 : Row := [sq 9660 36750 210,sq 15330 10710 630,sq 19110 35910 840,sq 15960 24150 3150,sq 15330 7350 3360,sq 11340 7350 3990,sq 11340 0 7350,sq 9660 27300 9450,sq 0 27300 9660,sq 9870 36750 10080,sq 18690 0 10710,sq 19950 35910 10920] ++
  [sq 0 0 11340,sq 19110 24150 11760,sq 15960 10710 13440,sq 0 11340 15960,sq 30870 24150 22680,sq 29400 0 24150]
def d2 : Row := [sq 90510 9870 210,sq 84420 35490 630,sq 80430 10080 840,sq 81270 19530 3150,sq 81690 36120 3360,sq 85050 35490 3990,sq 81690 39480 7350,sq 81270 10080 9450,sq 90720 9870 9660,sq 80430 0 10080,sq 70980 36120 10710,sq 69510 0 10920] ++
  [sq 89040 35490 11340,sq 69510 10920 11760,sq 70980 22680 13440,sq 84420 19530 15960,sq 46830 0 22680,sq 46830 22680 24150]
def d3 : Row := [sq 9660 9870 210,sq 15330 35490 630,sq 19110 10080 840,sq 15960 19530 3150,sq 15330 36120 3360,sq 11340 35490 3990,sq 11340 39480 7350,sq 9660 10080 9450,sq 0 9870 9660,sq 9870 0 10080,sq 18690 36120 10710,sq 19950 0 10920] ++
  [sq 0 35490 11340,sq 19110 10920 11760,sq 15960 22680 13440,sq 0 19530 15960,sq 30870 0 22680,sq 29400 22680 24150]
def d4 : Row := [sq 56490 36750 210,sq 62160 10710 630,sq 65940 35910 840,sq 62790 24150 3150,sq 62160 7350 3360,sq 58170 7350 3990,sq 58170 0 7350,sq 56490 27300 9450,sq 46830 27300 9660,sq 56700 36750 10080,sq 65520 0 10710,sq 66780 35910 10920] ++
  [sq 46830 0 11340,sq 65940 24150 11760,sq 62790 10710 13440,sq 46830 11340 15960,sq 77700 24150 22680,sq 76230 0 24150]
def d5 : Row := [sq 56490 9870 210,sq 62160 35490 630,sq 65940 10080 840,sq 62790 19530 3150,sq 62160 36120 3360,sq 58170 35490 3990,sq 58170 39480 7350,sq 56490 10080 9450,sq 46830 9870 9660,sq 56700 0 10080,sq 65520 36120 10710,sq 66780 0 10920] ++
  [sq 46830 35490 11340,sq 65940 10920 11760,sq 62790 22680 13440,sq 46830 19530 15960,sq 77700 0 22680,sq 76230 22680 24150]
def d6 : Row := [sq 43680 36750 210,sq 37590 10710 630,sq 33600 35910 840,sq 34440 24150 3150,sq 34860 7350 3360,sq 38220 7350 3990,sq 34860 0 7350,sq 34440 27300 9450,sq 43890 27300 9660,sq 33600 36750 10080,sq 24150 0 10710,sq 22680 35910 10920] ++
  [sq 42210 0 11340,sq 22680 24150 11760,sq 24150 10710 13440,sq 37590 11340 15960,sq 0 24150 22680,sq 0 0 24150]
def d7 : Row := [sq 43680 9870 210,sq 37590 35490 630,sq 33600 10080 840,sq 34440 19530 3150,sq 34860 36120 3360,sq 38220 35490 3990,sq 34860 39480 7350,sq 34440 10080 9450,sq 43890 9870 9660,sq 33600 0 10080,sq 24150 36120 10710,sq 22680 0 10920] ++
  [sq 42210 35490 11340,sq 22680 10920 11760,sq 24150 22680 13440,sq 37590 19530 15960,sq 0 0 22680,sq 0 22680 24150]
def d8 : Row := [sq 119868 17568 576,sq 120444 17568 960,sq 119292 20832 1152,sq 119868 16032 1536,sq 117756 16032 2112,sq 121404 16032 2496,sq 117756 18144 2688,sq 110556 20832 2976,sq 120444 18528 3456,sq 114012 9888 3744,sq 119292 21984 4608,sq 113532 20832 5760] ++
  [sq 117756 9888 6144,sq 110556 13632 7200,sq 114012 0 9888,sq 100380 13632 10176,sq 113532 26592 10368,sq 100380 23808 13152]
def d9 : Row := [sq 103836 17568 576,sq 102876 17568 960,sq 103836 20832 1152,sq 102876 16032 1536,sq 104412 16032 2112,sq 100380 16032 2496,sq 103836 18144 2688,sq 110748 20832 2976,sq 100380 18528 3456,sq 106524 9888 3744,sq 100380 21984 4608,sq 104988 20832 5760] ++
  [sq 100380 9888 6144,sq 106524 13632 7200,sq 100380 0 9888,sq 113724 13632 10176,sq 100380 26592 10368,sq 110748 23808 13152]
def d10 : Row := [sq 119868 18816 576,sq 120444 18432 960,sq 119292 14976 1152,sq 119868 19392 1536,sq 117756 18816 2112,sq 121404 18432 2496,sq 117756 16128 2688,sq 110556 13152 2976,sq 120444 14976 3456,sq 114012 23328 3744,sq 119292 10368 4608,sq 113532 10368 5760] ++
  [sq 117756 20928 6144,sq 110556 16128 7200,sq 114012 27072 9888,sq 100380 13152 10176,sq 113532 0 10368,sq 100380 0 13152]
def d11 : Row := [sq 103836 18816 576,sq 102876 18432 960,sq 103836 14976 1152,sq 102876 19392 1536,sq 104412 18816 2112,sq 100380 18432 2496,sq 103836 16128 2688,sq 110748 13152 2976,sq 100380 14976 3456,sq 106524 23328 3744,sq 100380 10368 4608,sq 104988 10368 5760] ++
  [sq 100380 20928 6144,sq 106524 16128 7200,sq 100380 27072 9888,sq 113724 13152 10176,sq 100380 0 10368,sq 110748 0 13152]
def d12 : Row := [sq 101535 54390 1785,sq 98070 46830 2310,sq 106995 52500 2625,sq 100380 46200 2940,sq 103320 52500 3675,sq 101535 61635 3780,sq 109620 51240 3885,sq 98070 49140 5250,sq 101535 56175 5460,sq 103320 46200 6300,sq 106995 55125 6510,sq 90510 46830 7560] ++
  [sq 100380 36960 9240,sq 113505 51240 10395,sq 90510 54390 11025,sq 109620 36960 14280,sq 90510 65415 14805,sq 105315 61635 18585]
def d13 : Row := [sq 111090 54390 1785,sq 114030 46830 2310,sq 104790 52500 2625,sq 111090 46200 2940,sq 107415 52500 3675,sq 109095 61635 3780,sq 100905 51240 3885,sq 111090 49140 5250,sq 107415 56175 5460,sq 104790 46200 6300,sq 100905 55125 6510,sq 116340 46830 7560] ++
  [sq 104790 36960 9240,sq 90510 51240 10395,sq 112875 54390 11025,sq 90510 36960 14280,sq 109095 65415 14805,sq 90510 61635 18585]
def d14 : Row := [sq 101535 61005 1785,sq 98070 68040 2310,sq 106995 62055 2625,sq 100380 68040 2940,sq 103320 61005 3675,sq 101535 51765 3780,sq 109620 62055 3885,sq 98070 62790 5250,sq 101535 55545 5460,sq 103320 64680 6300,sq 106995 55545 6510,sq 90510 62790 7560] ++
  [sq 100380 70980 9240,sq 113505 55545 10395,sq 90510 51765 11025,sq 109620 65940 14280,sq 90510 36960 14805,sq 105315 36960 18585]
def d15 : Row := [sq 111090 61005 1785,sq 114030 68040 2310,sq 104790 62055 2625,sq 111090 68040 2940,sq 107415 61005 3675,sq 109095 51765 3780,sq 100905 62055 3885,sq 111090 62790 5250,sq 107415 55545 5460,sq 104790 64680 6300,sq 100905 55545 6510,sq 116340 62790 7560] ++
  [sq 104790 70980 9240,sq 90510 55545 10395,sq 112875 51765 11025,sq 90510 65940 14280,sq 109095 36960 14805,sq 90510 36960 18585]
def d16 : Row := [sq 0 0 46830]
def d17 : Row := [sq 53550 0 46830]
def e0 : Entry := ⟨[sq 90510 36960 9870,sq 100380 0 13632] ++ d0 ++ d8 ++ d12 ++ d16,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,2,5]),(r2,[0,6,7,8]),(r3,[0,9,10,11])]⟩
def e1 : Entry := ⟨[sq 0 36960 9870,sq 100380 0 13632] ++ d1 ++ d8 ++ d12 ++ d17,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r3,[1,14,15,16]),(r4,[1,12,3,13])]⟩
def e2 : Entry := ⟨[sq 90510 0 9870,sq 100380 0 13632] ++ d2 ++ d8 ++ d12 ++ d16,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,5,0,4]),(r3,[2,17,18,19])]⟩
def e3 : Entry := ⟨[sq 0 0 9870,sq 100380 0 13632] ++ d3 ++ d8 ++ d12 ++ d17,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r3,[3,20,21,22]),(r4,[3,13,1,12])]⟩
def e4 : Entry := ⟨[sq 46830 36960 9870,sq 100380 0 13632] ++ d4 ++ d8 ++ d12 ++ d16,1,r1,⟨true,true,false⟩,[(r0,[4,12,5,13]),(r1,[4,0,5,2]),(r3,[4,23,24,25])]⟩
def e5 : Entry := ⟨[sq 46830 0 9870,sq 100380 0 13632] ++ d5 ++ d8 ++ d12 ++ d16,0,r0,⟨false,true,false⟩,[(r0,[5,13,4,12]),(r1,[5,2,4,0]),(r3,[5,26,27,28])]⟩
def e6 : Entry := ⟨[sq 114030 36960 9870,sq 100380 0 13632] ++ d0 ++ d8 ++ d13 ++ d16,5,r2,⟨true,false,false⟩,[(r2,[6,0,8,7]),(r3,[6,29,30,31])]⟩
def e7 : Entry := ⟨[sq 90510 70350 9870,sq 100380 0 13632] ++ d0 ++ d8 ++ d14 ++ d16,0,r2,⟨true,true,false⟩,[(r2,[7,8,0,6]),(r3,[7,32,33,34])]⟩
def e8 : Entry := ⟨[sq 114030 70350 9870,sq 100380 0 13632] ++ d0 ++ d8 ++ d15 ++ d16,0,r2,⟨true,false,false⟩,[(r2,[8,7,6,0]),(r3,[8,35,36,37])]⟩
def e9 : Entry := ⟨[sq 90510 36960 9870,sq 110268 0 13632] ++ d0 ++ d9 ++ d12 ++ d16,8,r3,⟨true,false,false⟩,[(r0,[9,14,17,20]),(r1,[9,23,17,26]),(r2,[9,29,32,35]),(r3,[9,0,11,10])]⟩
def e10 : Entry := ⟨[sq 90510 36960 9870,sq 100380 23328 13632] ++ d0 ++ d10 ++ d12 ++ d16,0,r3,⟨true,true,false⟩,[(r0,[10,15,18,21]),(r1,[10,24,18,27]),(r2,[10,30,33,36]),(r3,[10,11,0,9])]⟩
def e11 : Entry := ⟨[sq 90510 36960 9870,sq 110268 23328 13632] ++ d0 ++ d11 ++ d12 ++ d16,0,r3,⟨true,false,false⟩,[(r0,[11,16,19,22]),(r1,[11,25,19,28]),(r2,[11,31,34,37]),(r3,[11,10,9,0])]⟩
def e12 : Entry := ⟨[sq 43680 36960 9870,sq 100380 0 13632] ++ d6 ++ d8 ++ d12 ++ d17,6,r0,⟨true,true,false⟩,[(r0,[12,4,13,5]),(r3,[12,38,39,40]),(r4,[12,1,13,3])]⟩
def e13 : Entry := ⟨[sq 43680 0 9870,sq 100380 0 13632] ++ d7 ++ d8 ++ d12 ++ d17,0,r0,⟨false,true,false⟩,[(r0,[13,5,12,4]),(r3,[13,41,42,43]),(r4,[13,3,12,1])]⟩
def e14 : Entry := ⟨[sq 0 36960 9870,sq 110268 0 13632] ++ d1 ++ d9 ++ d12 ++ d17,4,r0,⟨true,false,false⟩,[(r0,[14,9,20,17]),(r3,[14,1,16,15]),(r4,[14,38,20,41])]⟩
def e15 : Entry := ⟨[sq 0 36960 9870,sq 100380 23328 13632] ++ d1 ++ d10 ++ d12 ++ d17,0,r3,⟨true,true,false⟩,[(r0,[15,10,21,18]),(r3,[15,16,1,14]),(r4,[15,39,21,42])]⟩
def e16 : Entry := ⟨[sq 0 36960 9870,sq 110268 23328 13632] ++ d1 ++ d11 ++ d12 ++ d17,0,r3,⟨true,false,false⟩,[(r0,[16,11,22,19]),(r3,[16,15,14,1]),(r4,[16,40,22,43])]⟩
def e17 : Entry := ⟨[sq 90510 0 9870,sq 110268 0 13632] ++ d2 ++ d9 ++ d12 ++ d16,2,r0,⟨true,true,false⟩,[(r0,[17,20,9,14]),(r1,[17,26,9,23]),(r3,[17,2,19,18])]⟩
def e18 : Entry := ⟨[sq 90510 0 9870,sq 100380 23328 13632] ++ d2 ++ d10 ++ d12 ++ d16,0,r3,⟨true,true,false⟩,[(r0,[18,21,10,15]),(r1,[18,27,10,24]),(r3,[18,19,2,17])]⟩
def e19 : Entry := ⟨[sq 90510 0 9870,sq 110268 23328 13632] ++ d2 ++ d11 ++ d12 ++ d16,0,r3,⟨true,false,false⟩,[(r0,[19,22,11,16]),(r1,[19,28,11,25]),(r3,[19,18,17,2])]⟩
def e20 : Entry := ⟨[sq 0 0 9870,sq 110268 0 13632] ++ d3 ++ d9 ++ d12 ++ d17,2,r0,⟨true,false,false⟩,[(r0,[20,17,14,9]),(r3,[20,3,22,21]),(r4,[20,41,14,38])]⟩
def e21 : Entry := ⟨[sq 0 0 9870,sq 100380 23328 13632] ++ d3 ++ d10 ++ d12 ++ d17,0,r3,⟨true,true,false⟩,[(r0,[21,18,15,10]),(r3,[21,22,3,20]),(r4,[21,42,15,39])]⟩
def e22 : Entry := ⟨[sq 0 0 9870,sq 110268 23328 13632] ++ d3 ++ d11 ++ d12 ++ d17,0,r3,⟨true,false,false⟩,[(r0,[22,19,16,11]),(r3,[22,21,20,3]),(r4,[22,43,16,40])]⟩
def e23 : Entry := ⟨[sq 46830 36960 9870,sq 110268 0 13632] ++ d4 ++ d9 ++ d12 ++ d16,5,r1,⟨true,true,false⟩,[(r0,[23,38,26,41]),(r1,[23,9,26,17]),(r3,[23,4,25,24])]⟩
def e24 : Entry := ⟨[sq 46830 36960 9870,sq 100380 23328 13632] ++ d4 ++ d10 ++ d12 ++ d16,0,r3,⟨true,true,false⟩,[(r0,[24,39,27,42]),(r1,[24,10,27,18]),(r3,[24,25,4,23])]⟩
def e25 : Entry := ⟨[sq 46830 36960 9870,sq 110268 23328 13632] ++ d4 ++ d11 ++ d12 ++ d16,0,r3,⟨true,false,false⟩,[(r0,[25,40,28,43]),(r1,[25,11,28,19]),(r3,[25,24,23,4])]⟩
def e26 : Entry := ⟨[sq 46830 0 9870,sq 110268 0 13632] ++ d5 ++ d9 ++ d12 ++ d16,2,r0,⟨false,true,false⟩,[(r0,[26,41,23,38]),(r1,[26,17,23,9]),(r3,[26,5,28,27])]⟩
def e27 : Entry := ⟨[sq 46830 0 9870,sq 100380 23328 13632] ++ d5 ++ d10 ++ d12 ++ d16,0,r3,⟨true,true,false⟩,[(r0,[27,42,24,39]),(r1,[27,18,24,10]),(r3,[27,28,5,26])]⟩
def e28 : Entry := ⟨[sq 46830 0 9870,sq 110268 23328 13632] ++ d5 ++ d11 ++ d12 ++ d16,0,r3,⟨true,false,false⟩,[(r0,[28,43,25,40]),(r1,[28,19,25,11]),(r3,[28,27,26,5])]⟩
def e29 : Entry := ⟨[sq 114030 36960 9870,sq 110268 0 13632] ++ d0 ++ d9 ++ d13 ++ d16,19,r2,⟨true,false,false⟩,[(r2,[29,9,35,32]),(r3,[29,6,31,30])]⟩
def e30 : Entry := ⟨[sq 114030 36960 9870,sq 100380 23328 13632] ++ d0 ++ d10 ++ d13 ++ d16,0,r3,⟨true,true,false⟩,[(r2,[30,10,36,33]),(r3,[30,31,6,29])]⟩
def e31 : Entry := ⟨[sq 114030 36960 9870,sq 110268 23328 13632] ++ d0 ++ d11 ++ d13 ++ d16,0,r3,⟨true,false,false⟩,[(r2,[31,11,37,34]),(r3,[31,30,29,6])]⟩
def e32 : Entry := ⟨[sq 90510 70350 9870,sq 110268 0 13632] ++ d0 ++ d9 ++ d14 ++ d16,2,r2,⟨true,true,false⟩,[(r2,[32,35,9,29]),(r3,[32,7,34,33])]⟩
def e33 : Entry := ⟨[sq 90510 70350 9870,sq 100380 23328 13632] ++ d0 ++ d10 ++ d14 ++ d16,0,r3,⟨true,true,false⟩,[(r2,[33,36,10,30]),(r3,[33,34,7,32])]⟩
def e34 : Entry := ⟨[sq 90510 70350 9870,sq 110268 23328 13632] ++ d0 ++ d11 ++ d14 ++ d16,0,r3,⟨true,false,false⟩,[(r2,[34,37,11,31]),(r3,[34,33,32,7])]⟩
def e35 : Entry := ⟨[sq 114030 70350 9870,sq 110268 0 13632] ++ d0 ++ d9 ++ d15 ++ d16,2,r2,⟨true,false,false⟩,[(r2,[35,32,29,9]),(r3,[35,8,37,36])]⟩
def e36 : Entry := ⟨[sq 114030 70350 9870,sq 100380 23328 13632] ++ d0 ++ d10 ++ d15 ++ d16,0,r3,⟨true,true,false⟩,[(r2,[36,33,30,10]),(r3,[36,37,8,35])]⟩
def e37 : Entry := ⟨[sq 114030 70350 9870,sq 110268 23328 13632] ++ d0 ++ d11 ++ d15 ++ d16,0,r3,⟨true,false,false⟩,[(r2,[37,34,31,11]),(r3,[37,36,35,8])]⟩
def e38 : Entry := ⟨[sq 43680 36960 9870,sq 110268 0 13632] ++ d6 ++ d9 ++ d12 ++ d17,11,r0,⟨true,true,false⟩,[(r0,[38,23,41,26]),(r3,[38,12,40,39]),(r4,[38,14,41,20])]⟩
def e39 : Entry := ⟨[sq 43680 36960 9870,sq 100380 23328 13632] ++ d6 ++ d10 ++ d12 ++ d17,0,r3,⟨true,true,false⟩,[(r0,[39,24,42,27]),(r3,[39,40,12,38]),(r4,[39,15,42,21])]⟩
def e40 : Entry := ⟨[sq 43680 36960 9870,sq 110268 23328 13632] ++ d6 ++ d11 ++ d12 ++ d17,0,r3,⟨true,false,false⟩,[(r0,[40,25,43,28]),(r3,[40,39,38,12]),(r4,[40,16,43,22])]⟩
def e41 : Entry := ⟨[sq 43680 0 9870,sq 110268 0 13632] ++ d7 ++ d9 ++ d12 ++ d17,2,r0,⟨false,true,false⟩,[(r0,[41,26,38,23]),(r3,[41,13,43,42]),(r4,[41,20,38,14])]⟩
def e42 : Entry := ⟨[sq 43680 0 9870,sq 100380 23328 13632] ++ d7 ++ d10 ++ d12 ++ d17,0,r3,⟨true,true,false⟩,[(r0,[42,27,39,24]),(r3,[42,43,13,41]),(r4,[42,21,39,15])]⟩
def e43 : Entry := ⟨[sq 43680 0 9870,sq 110268 23328 13632] ++ d7 ++ d11 ++ d12 ++ d17,0,r3,⟨true,false,false⟩,[(r0,[43,28,40,25]),(r3,[43,42,41,13]),(r4,[43,22,40,16])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28] ++
  [e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42] ++
  [e43]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 44 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b3 : [e36,e37,e38,e39,e40,e41,e42,e43].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all p = true)
    (hb2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all p = true)
    (hb3 : [e36,e37,e38,e39,e40,e41,e42,e43].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23] ++ [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35] ++ [e36,e37,e38,e39,e40,e41,e42,e43])
    (join_all (join_all (join_all (hb0) hb1) hb2) hb3) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1 b2 b3

theorem certificate : Realizes 44 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex44

namespace Ex66

def side : ℕ := 9048480
def pin : R := sq 2688000 0 4074000
def base : Row := [pin,sq 0 4443600 2318400,sq 0 6762000 629440,sq 0 7391440 644000,sq 0 8035440 1013040,sq 629440 6762000 288400,sq 629440 7050400 157360,sq 629440 7207760 183680,sq 644000 7391440 274960,sq 644000 7666400 369040,sq 786800 7050400 131040,sq 786800 7181440 26320] ++
  [sq 813120 7181440 210000,sq 917840 6762000 419440,sq 918960 7391440 104160,sq 918960 7495600 170800,sq 1013040 7666400 76720,sq 1013040 7743120 388080,sq 1013040 8131200 361620,sq 1013040 8492820 555660,sq 1023120 7181440 314160,sq 1089760 7495600 247520,sq 1337280 6762000 981120,sq 1374660 8131200 26460] ++
  [sq 1374660 8157660 41895,sq 1374660 8199555 99225,sq 1374660 8298780 194040,sq 1401120 7743120 326340,sq 1401120 8069460 72765,sq 1401120 8142225 15435,sq 1416555 8142225 57330,sq 1473885 8069460 229320,sq 1568700 8298780 359856,sq 1568700 8658636 389844,sq 1703205 8069460 87465,sq 1703205 8156925 141855] ++
  [sq 1727460 7743120 218295,sq 1727460 7961415 108045,sq 1790670 8069460 33075,sq 1790670 8102535 54390,sq 1823745 8069460 11760,sq 1823745 8081220 21315,sq 1835505 7961415 110250,sq 1835505 8071665 9555,sq 1845060 8071665 227115,sq 1928556 8298780 329868,sq 1928556 8628648 29988,sq 1945755 7743120 202125] ++
  [sq 1945755 7945245 126420,sq 1958544 8628648 419832,sq 2072175 7945245 107310,sq 2072175 8052555 246225,sq 2147880 7743120 170520,sq 2147880 7913640 31605,sq 2179485 7913640 138915,sq 2258424 8298780 209916,sq 2258424 8508696 119952,sq 2318400 6745200 698460,sq 2318400 7443660 705180,sq 2318400 8148840 149940] ++
  [sq 2378376 8508696 89964,sq 2378376 8598660 194922,sq 2378376 8793582 254898,sq 2468340 8148840 344862,sq 2468340 8493702 104958,sq 2573298 8493702 239904,sq 2573298 8733606 59976,sq 2633274 8733606 314874,sq 2813202 8148840 404838,sq 2813202 8553678 179928,sq 2948148 8733606 44982,sq 2948148 8778588 269892] ++
  [sq 2993130 8553678 224910,sq 3016860 6745200 461580,sq 3016860 7206780 236880,sq 3023580 7443660 242340,sq 3023580 7686000 268380,sq 3023580 7954380 194460,sq 3218040 7954380 147420,sq 3218040 8101800 946680,sq 3253740 7206780 224700,sq 3253740 7431480 12180,sq 3265920 7431480 228480,sq 3265920 7659960 26040] ++
  [sq 3291960 7659960 202440,sq 3291960 7862400 91980,sq 3365460 7954380 18480,sq 3365460 7972860 128940,sq 3383940 7862400 110460,sq 3478440 6745200 686280,sq 3494400 7431480 670320,sq 4164720 6745200 2303280,sq 6762000 0 2286480,sq 6762000 2286480 707280,sq 6762000 2993760 446880,sq 6762000 3440640 633360] ++
  [sq 6871200 4074000 505440,sq 6871200 4579440 777600,sq 6871200 5357040 984960,sq 7208880 2993760 260400,sq 7208880 3254160 186480,sq 7376640 4074000 302400,sq 7376640 4376400 203040,sq 7395360 3254160 73920,sq 7395360 3328080 745920,sq 7469280 2286480 698880,sq 7469280 2985360 342720,sq 7579680 4376400 133920] ++
  [sq 7579680 4510320 69120,sq 7648800 4510320 64800,sq 7648800 4575120 574560,sq 7648800 5149680 207360,sq 7679040 4074000 267840,sq 7679040 4341840 34560,sq 7713600 4341840 233280,sq 7812000 2985360 174720,sq 7812000 3160080 168000,sq 7856160 5149680 1192320,sq 7946880 4074000 501120,sq 7980000 3160080 6720] ++
  [sq 7980000 3166800 161280,sq 7986720 2985360 181440,sq 8141280 3166800 229500,sq 8141280 3396300 188100,sq 8141280 3584400 133650,sq 8141280 3718050 151200,sq 8141280 3869250 204750,sq 8168160 2286480 880320,sq 8223360 4575120 224640,sq 8223360 4799760 349920,sq 8274930 3584400 54450,sq 8274930 3638850 79200] ++
  [sq 8292480 3718050 57150,sq 8292480 3775200 37800,sq 8292480 3813000 56250,sq 8329380 3396300 41400,sq 8329380 3437700 176400,sq 8329380 3614100 24750,sq 8330280 3775200 19350,sq 8330280 3794550 18450,sq 8346030 3869250 2700,sq 8346030 3871950 202050,sq 8348730 3794550 77400,sq 8349630 3718050 76500] ++
  [sq 8354130 3614100 103950,sq 8370780 3166800 270900,sq 8426130 3718050 31950,sq 8426130 3750000 121950,sq 8448000 4074000 100080,sq 8448000 4174080 230184,sq 8448000 4404264 270216,sq 8448000 4674480 125280,sq 8458080 3614100 45900,sq 8458080 3660000 90000,sq 8503980 3614100 1800,sq 8503980 3615900 44100] ++
  [sq 8505780 3437700 135900,sq 8505780 3573600 42300,sq 8548080 3573600 240192,sq 8548080 3813792 220176,sq 8548080 4033968 140112,sq 8573280 4674480 475200,sq 8641680 3166800 406800,sq 8678184 4174080 70056,sq 8678184 4244136 160128,sq 8688192 4033968 80064,sq 8688192 4114032 60048,sq 8718216 4404264 120096] ++
  [sq 8718216 4524360 150120,sq 8748240 4114032 130104,sq 8768256 3813792 20016,sq 8768256 3833808 280224,sq 8788272 3573600 260208,sq 8838312 4244136 40032,sq 8838312 4284168 210168,sq 8838312 4494336 30024,sq 8868336 4494336 180144,sq 8878344 4114032 170136]
def r0 : R := ⟨2318400,4074000,1092000,789600⟩
def r1 : R := ⟨2318400,4074000,1881600,789600⟩
def r2 : R := ⟨2318400,4074000,1881600,2671200⟩
def r3 : R := ⟨2318400,4074000,4552800,2671200⟩
def r4 : R := ⟨0,0,2688000,4443600⟩
def r5 : R := ⟨0,2688000,2688000,1755600⟩
def r6 : R := ⟨1755600,2688000,932400,1755600⟩
def r7 : R := ⟨1755600,3620400,932400,823200⟩
def r8 : R := ⟨3108000,4074000,1092000,789600⟩
def r9 : R := ⟨2318400,5955600,1092000,789600⟩
def r10 : R := ⟨2318400,5955600,1881600,789600⟩
def r11 : R := ⟨3108000,5955600,1092000,789600⟩
def r12 : R := ⟨4989600,4074000,1881600,789600⟩
def r13 : R := ⟨4989600,4074000,1881600,2671200⟩
def r14 : R := ⟨5779200,4074000,1092000,789600⟩
def r15 : R := ⟨4989600,5955600,1881600,789600⟩
def r16 : R := ⟨5779200,5955600,1092000,789600⟩
def r17 : R := ⟨0,2688000,932400,1755600⟩
def r18 : R := ⟨0,3620400,932400,823200⟩
def r19 : R := ⟨0,0,2688000,1755600⟩
def r20 : R := ⟨1755600,0,932400,823200⟩
def r21 : R := ⟨1755600,0,932400,1755600⟩
def r22 : R := ⟨0,0,932400,823200⟩
def r23 : R := ⟨0,0,932400,1755600⟩
def r24 : R := ⟨1755600,2688000,932400,823200⟩
def r25 : R := ⟨0,2688000,932400,823200⟩
def r26 : R := ⟨6468000,6342000,2580480,2706480⟩
def r27 : R := ⟨4989600,4074000,1092000,789600⟩
def r28 : R := ⟨4989600,5955600,1092000,789600⟩
def r29 : R := ⟨1755600,932400,932400,823200⟩
def r30 : R := ⟨0,932400,932400,823200⟩
def d0 : Row := [sq 2234400 4074000 25200,sq 2226000 4099200 33600,sq 2259600 4074000 58800,sq 2226000 4132800 92400,sq 2100000 4099200 126000,sq 2100000 4225200 218400,sq 1755600 4099200 344400,sq 2234400 3620400 453600,sq 1755600 3620400 478800]
def d1 : Row := [sq 428400 4074000 25200,sq 428400 4099200 33600,sq 369600 4074000 58800,sq 369600 4132800 92400,sq 462000 4099200 126000,sq 369600 4225200 218400,sq 588000 4099200 344400,sq 0 3620400 453600,sq 453600 3620400 478800]
def d2 : Row := [sq 2234400 344400 25200,sq 2226000 310800 33600,sq 2259600 310800 58800,sq 2226000 218400 92400,sq 2100000 218400 126000,sq 2100000 0 218400,sq 1755600 0 344400,sq 2234400 369600 453600,sq 1755600 344400 478800]
def d3 : Row := [sq 428400 344400 25200,sq 428400 310800 33600,sq 369600 310800 58800,sq 369600 218400 92400,sq 462000 218400 126000,sq 369600 0 218400,sq 588000 0 344400,sq 0 369600 453600,sq 453600 344400 478800]
def d4 : Row := [sq 2234400 3032400 25200,sq 2226000 2998800 33600,sq 2259600 2998800 58800,sq 2226000 2906400 92400,sq 2100000 2906400 126000,sq 2100000 2688000 218400,sq 1755600 2688000 344400,sq 2234400 3057600 453600,sq 1755600 3032400 478800]
def d5 : Row := [sq 428400 3032400 25200,sq 428400 2998800 33600,sq 369600 2998800 58800,sq 369600 2906400 92400,sq 462000 2906400 126000,sq 369600 2688000 218400,sq 588000 2688000 344400,sq 0 3057600 453600,sq 453600 3032400 478800]
def d6 : Row := [sq 2184000 4074000 25200,sq 2184000 4099200 33600,sq 2125200 4074000 58800,sq 2125200 4132800 92400,sq 2217600 4099200 126000,sq 2125200 4225200 218400,sq 2343600 4099200 344400,sq 1755600 3620400 453600,sq 2209200 3620400 478800]
def d7 : Row := [sq 2184000 3032400 25200,sq 2184000 2998800 33600,sq 2125200 2998800 58800,sq 2125200 2906400 92400,sq 2217600 2906400 126000,sq 2125200 2688000 218400,sq 2343600 2688000 344400,sq 1755600 3057600 453600,sq 2209200 3032400 478800]
def d8 : Row := [sq 2234400 3964800 25200,sq 2226000 3931200 33600,sq 2259600 3931200 58800,sq 2226000 3838800 92400,sq 2100000 3838800 126000,sq 2100000 3620400 218400,sq 1755600 3620400 344400,sq 2234400 3990000 453600,sq 1755600 3964800 478800]
def d9 : Row := [sq 2184000 3964800 25200,sq 2184000 3931200 33600,sq 2125200 3931200 58800,sq 2125200 3838800 92400,sq 2217600 3838800 126000,sq 2125200 3620400 218400,sq 2343600 3620400 344400,sq 1755600 3990000 453600,sq 2209200 3964800 478800]
def d10 : Row := [sq 478800 4074000 25200,sq 470400 4099200 33600,sq 504000 4074000 58800,sq 470400 4132800 92400,sq 344400 4099200 126000,sq 344400 4225200 218400,sq 0 4099200 344400,sq 478800 3620400 453600,sq 0 3620400 478800]
def d11 : Row := [sq 478800 3032400 25200,sq 470400 2998800 33600,sq 504000 2998800 58800,sq 470400 2906400 92400,sq 344400 2906400 126000,sq 344400 2688000 218400,sq 0 2688000 344400,sq 478800 3057600 453600,sq 0 3032400 478800]
def d12 : Row := [sq 428400 3964800 25200,sq 428400 3931200 33600,sq 369600 3931200 58800,sq 369600 3838800 92400,sq 462000 3838800 126000,sq 369600 3620400 218400,sq 588000 3620400 344400,sq 0 3990000 453600,sq 453600 3964800 478800]
def d13 : Row := [sq 478800 3964800 25200,sq 470400 3931200 33600,sq 504000 3931200 58800,sq 470400 3838800 92400,sq 344400 3838800 126000,sq 344400 3620400 218400,sq 0 3620400 344400,sq 478800 3990000 453600,sq 0 3964800 478800]
def d14 : Row := [sq 2234400 1386000 25200,sq 2226000 1411200 33600,sq 2259600 1386000 58800,sq 2226000 1444800 92400,sq 2100000 1411200 126000,sq 2100000 1537200 218400,sq 1755600 1411200 344400,sq 2234400 932400 453600,sq 1755600 932400 478800]
def d15 : Row := [sq 428400 1386000 25200,sq 428400 1411200 33600,sq 369600 1386000 58800,sq 369600 1444800 92400,sq 462000 1411200 126000,sq 369600 1537200 218400,sq 588000 1411200 344400,sq 0 932400 453600,sq 453600 932400 478800]
def d16 : Row := [sq 2184000 344400 25200,sq 2184000 310800 33600,sq 2125200 310800 58800,sq 2125200 218400 92400,sq 2217600 218400 126000,sq 2125200 0 218400,sq 2343600 0 344400,sq 1755600 369600 453600,sq 2209200 344400 478800]
def d17 : Row := [sq 2234400 453600 25200,sq 2226000 478800 33600,sq 2259600 453600 58800,sq 2226000 512400 92400,sq 2100000 478800 126000,sq 2100000 604800 218400,sq 1755600 478800 344400,sq 2234400 0 453600,sq 1755600 0 478800]
def d18 : Row := [sq 2184000 453600 25200,sq 2184000 478800 33600,sq 2125200 453600 58800,sq 2125200 512400 92400,sq 2217600 478800 126000,sq 2125200 604800 218400,sq 2343600 478800 344400,sq 1755600 0 453600,sq 2209200 0 478800]
def d19 : Row := [sq 2184000 1386000 25200,sq 2184000 1411200 33600,sq 2125200 1386000 58800,sq 2125200 1444800 92400,sq 2217600 1411200 126000,sq 2125200 1537200 218400,sq 2343600 1411200 344400,sq 1755600 932400 453600,sq 2209200 932400 478800]
def d20 : Row := [sq 478800 344400 25200,sq 470400 310800 33600,sq 504000 310800 58800,sq 470400 218400 92400,sq 344400 218400 126000,sq 344400 0 218400,sq 0 0 344400,sq 478800 369600 453600,sq 0 344400 478800]
def d21 : Row := [sq 428400 453600 25200,sq 428400 478800 33600,sq 369600 453600 58800,sq 369600 512400 92400,sq 462000 478800 126000,sq 369600 604800 218400,sq 588000 478800 344400,sq 0 0 453600,sq 453600 0 478800]
def d22 : Row := [sq 478800 453600 25200,sq 470400 478800 33600,sq 504000 453600 58800,sq 470400 512400 92400,sq 344400 478800 126000,sq 344400 604800 218400,sq 0 478800 344400,sq 478800 0 453600,sq 0 0 478800]
def d23 : Row := [sq 478800 1386000 25200,sq 470400 1411200 33600,sq 504000 1386000 58800,sq 470400 1444800 92400,sq 344400 1411200 126000,sq 344400 1537200 218400,sq 0 1411200 344400,sq 478800 932400 453600,sq 0 932400 478800]
def d24 : Row := [sq 2234400 3141600 25200,sq 2226000 3166800 33600,sq 2259600 3141600 58800,sq 2226000 3200400 92400,sq 2100000 3166800 126000,sq 2100000 3292800 218400,sq 1755600 3166800 344400,sq 2234400 2688000 453600,sq 1755600 2688000 478800]
def d25 : Row := [sq 2184000 3141600 25200,sq 2184000 3166800 33600,sq 2125200 3141600 58800,sq 2125200 3200400 92400,sq 2217600 3166800 126000,sq 2125200 3292800 218400,sq 2343600 3166800 344400,sq 1755600 2688000 453600,sq 2209200 2688000 478800]
def d26 : Row := [sq 428400 3141600 25200,sq 428400 3166800 33600,sq 369600 3141600 58800,sq 369600 3200400 92400,sq 462000 3166800 126000,sq 369600 3292800 218400,sq 588000 3166800 344400,sq 0 2688000 453600,sq 453600 2688000 478800]
def d27 : Row := [sq 478800 3141600 25200,sq 470400 3166800 33600,sq 504000 3141600 58800,sq 470400 3200400 92400,sq 344400 3166800 126000,sq 344400 3292800 218400,sq 0 3166800 344400,sq 478800 2688000 453600,sq 0 2688000 478800]
def d28 : Row := [sq 2234400 1276800 25200,sq 2226000 1243200 33600,sq 2259600 1243200 58800,sq 2226000 1150800 92400,sq 2100000 1150800 126000,sq 2100000 932400 218400,sq 1755600 932400 344400,sq 2234400 1302000 453600,sq 1755600 1276800 478800]
def d29 : Row := [sq 2184000 1276800 25200,sq 2184000 1243200 33600,sq 2125200 1243200 58800,sq 2125200 1150800 92400,sq 2217600 1150800 126000,sq 2125200 932400 218400,sq 2343600 932400 344400,sq 1755600 1302000 453600,sq 2209200 1276800 478800]
def d30 : Row := [sq 428400 1276800 25200,sq 428400 1243200 33600,sq 369600 1243200 58800,sq 369600 1150800 92400,sq 462000 1150800 126000,sq 369600 932400 218400,sq 588000 932400 344400,sq 0 1302000 453600,sq 453600 1276800 478800]
def d31 : Row := [sq 478800 1276800 25200,sq 470400 1243200 33600,sq 504000 1243200 58800,sq 470400 1150800 92400,sq 344400 1150800 126000,sq 344400 932400 218400,sq 0 932400 344400,sq 478800 1302000 453600,sq 0 1276800 478800]
def d32 : Row := [sq 2688000 4494000 50400,sq 2923200 4460400 84000,sq 2923200 4359600 100800,sq 2738400 4359600 184800,sq 2738400 4074000 285600,sq 2688000 4544400 319200,sq 3024000 4074000 386400,sq 2318400 4074000 420000]
def d33 : Row := [sq 2990400 4494000 50400,sq 2721600 4460400 84000,sq 2704800 4359600 100800,sq 2805600 4359600 184800,sq 2704800 4074000 285600,sq 2721600 4544400 319200,sq 2318400 4074000 386400,sq 2990400 4074000 420000]
def d34 : Row := [sq 2688000 4393200 50400,sq 2923200 4393200 84000,sq 2923200 4477200 100800,sq 2738400 4393200 184800,sq 2738400 4578000 285600,sq 2688000 4074000 319200,sq 3024000 4477200 386400,sq 2318400 4443600 420000]
def d35 : Row := [sq 2990400 4393200 50400,sq 2721600 4393200 84000,sq 2704800 4477200 100800,sq 2805600 4393200 184800,sq 2704800 4578000 285600,sq 2721600 4074000 319200,sq 2318400 4477200 386400,sq 2990400 4443600 420000]
def d36 : Row := [sq 3780000 4494000 50400,sq 3511200 4460400 84000,sq 3494400 4359600 100800,sq 3595200 4359600 184800,sq 3494400 4074000 285600,sq 3511200 4544400 319200,sq 3108000 4074000 386400,sq 3780000 4074000 420000]
def d37 : Row := [sq 3780000 4393200 50400,sq 3511200 4393200 84000,sq 3494400 4477200 100800,sq 3595200 4393200 184800,sq 3494400 4578000 285600,sq 3511200 4074000 319200,sq 3108000 4477200 386400,sq 3780000 4443600 420000]
def d38 : Row := [sq 2688000 6274800 50400,sq 2923200 6274800 84000,sq 2923200 6358800 100800,sq 2738400 6274800 184800,sq 2738400 6459600 285600,sq 2688000 5955600 319200,sq 3024000 6358800 386400,sq 2318400 6325200 420000]
def d39 : Row := [sq 3780000 6274800 50400,sq 3511200 6274800 84000,sq 3494400 6358800 100800,sq 3595200 6274800 184800,sq 3494400 6459600 285600,sq 3511200 5955600 319200,sq 3108000 6358800 386400,sq 3780000 6325200 420000]
def d40 : Row := [sq 6451200 4494000 50400,sq 6182400 4460400 84000,sq 6165600 4359600 100800,sq 6266400 4359600 184800,sq 6165600 4074000 285600,sq 6182400 4544400 319200,sq 5779200 4074000 386400,sq 6451200 4074000 420000]
def d41 : Row := [sq 6451200 6274800 50400,sq 6182400 6274800 84000,sq 6165600 6358800 100800,sq 6266400 6274800 184800,sq 6165600 6459600 285600,sq 6182400 5955600 319200,sq 5779200 6358800 386400,sq 6451200 6325200 420000]
def d42 : Row := [sq 3477600 4494000 50400,sq 3712800 4460400 84000,sq 3712800 4359600 100800,sq 3528000 4359600 184800,sq 3528000 4074000 285600,sq 3477600 4544400 319200,sq 3813600 4074000 386400,sq 3108000 4074000 420000]
def d43 : Row := [sq 3477600 4393200 50400,sq 3712800 4393200 84000,sq 3712800 4477200 100800,sq 3528000 4393200 184800,sq 3528000 4578000 285600,sq 3477600 4074000 319200,sq 3813600 4477200 386400,sq 3108000 4443600 420000]
def d44 : Row := [sq 2990400 6274800 50400,sq 2721600 6274800 84000,sq 2704800 6358800 100800,sq 2805600 6274800 184800,sq 2704800 6459600 285600,sq 2721600 5955600 319200,sq 2318400 6358800 386400,sq 2990400 6325200 420000]
def d45 : Row := [sq 3477600 6274800 50400,sq 3712800 6274800 84000,sq 3712800 6358800 100800,sq 3528000 6274800 184800,sq 3528000 6459600 285600,sq 3477600 5955600 319200,sq 3813600 6358800 386400,sq 3108000 6325200 420000]
def d46 : Row := [sq 6148800 4494000 50400,sq 6384000 4460400 84000,sq 6384000 4359600 100800,sq 6199200 4359600 184800,sq 6199200 4074000 285600,sq 6148800 4544400 319200,sq 6484800 4074000 386400,sq 5779200 4074000 420000]
def d47 : Row := [sq 6148800 6274800 50400,sq 6384000 6274800 84000,sq 6384000 6358800 100800,sq 6199200 6274800 184800,sq 6199200 6459600 285600,sq 6148800 5955600 319200,sq 6484800 6358800 386400,sq 5779200 6325200 420000]
def d48 : Row := [sq 2688000 6375600 50400,sq 2923200 6342000 84000,sq 2923200 6241200 100800,sq 2738400 6241200 184800,sq 2738400 5955600 285600,sq 2688000 6426000 319200,sq 3024000 5955600 386400,sq 2318400 5955600 420000]
def d49 : Row := [sq 3780000 6375600 50400,sq 3511200 6342000 84000,sq 3494400 6241200 100800,sq 3595200 6241200 184800,sq 3494400 5955600 285600,sq 3511200 6426000 319200,sq 3108000 5955600 386400,sq 3780000 5955600 420000]
def d50 : Row := [sq 6451200 4393200 50400,sq 6182400 4393200 84000,sq 6165600 4477200 100800,sq 6266400 4393200 184800,sq 6165600 4578000 285600,sq 6182400 4074000 319200,sq 5779200 4477200 386400,sq 6451200 4443600 420000]
def d51 : Row := [sq 6451200 6375600 50400,sq 6182400 6342000 84000,sq 6165600 6241200 100800,sq 6266400 6241200 184800,sq 6165600 5955600 285600,sq 6182400 6426000 319200,sq 5779200 5955600 386400,sq 6451200 5955600 420000]
def d52 : Row := [sq 2990400 6375600 50400,sq 2721600 6342000 84000,sq 2704800 6241200 100800,sq 2805600 6241200 184800,sq 2704800 5955600 285600,sq 2721600 6426000 319200,sq 2318400 5955600 386400,sq 2990400 5955600 420000]
def d53 : Row := [sq 3477600 6375600 50400,sq 3712800 6342000 84000,sq 3712800 6241200 100800,sq 3528000 6241200 184800,sq 3528000 5955600 285600,sq 3477600 6426000 319200,sq 3813600 5955600 386400,sq 3108000 5955600 420000]
def d54 : Row := [sq 6148800 4393200 50400,sq 6384000 4393200 84000,sq 6384000 4477200 100800,sq 6199200 4393200 184800,sq 6199200 4578000 285600,sq 6148800 4074000 319200,sq 6484800 4477200 386400,sq 5779200 4443600 420000]
def d55 : Row := [sq 6148800 6375600 50400,sq 6384000 6342000 84000,sq 6384000 6241200 100800,sq 6199200 6241200 184800,sq 6199200 5955600 285600,sq 6148800 6426000 319200,sq 6484800 5955600 386400,sq 5779200 5955600 420000]
def d56 : Row := [sq 5359200 4494000 50400,sq 5594400 4460400 84000,sq 5594400 4359600 100800,sq 5409600 4359600 184800,sq 5409600 4074000 285600,sq 5359200 4544400 319200,sq 5695200 4074000 386400,sq 4989600 4074000 420000]
def d57 : Row := [sq 5359200 6274800 50400,sq 5594400 6274800 84000,sq 5594400 6358800 100800,sq 5409600 6274800 184800,sq 5409600 6459600 285600,sq 5359200 5955600 319200,sq 5695200 6358800 386400,sq 4989600 6325200 420000]
def d58 : Row := [sq 5359200 4393200 50400,sq 5594400 4393200 84000,sq 5594400 4477200 100800,sq 5409600 4393200 184800,sq 5409600 4578000 285600,sq 5359200 4074000 319200,sq 5695200 4477200 386400,sq 4989600 4443600 420000]
def d59 : Row := [sq 5359200 6375600 50400,sq 5594400 6342000 84000,sq 5594400 6241200 100800,sq 5409600 6241200 184800,sq 5409600 5955600 285600,sq 5359200 6426000 319200,sq 5695200 5955600 386400,sq 4989600 5955600 420000]
def d60 : Row := [sq 5661600 4494000 50400,sq 5392800 4460400 84000,sq 5376000 4359600 100800,sq 5476800 4359600 184800,sq 5376000 4074000 285600,sq 5392800 4544400 319200,sq 4989600 4074000 386400,sq 5661600 4074000 420000]
def d61 : Row := [sq 5661600 6274800 50400,sq 5392800 6274800 84000,sq 5376000 6358800 100800,sq 5476800 6274800 184800,sq 5376000 6459600 285600,sq 5392800 5955600 319200,sq 4989600 6358800 386400,sq 5661600 6325200 420000]
def d62 : Row := [sq 5661600 4393200 50400,sq 5392800 4393200 84000,sq 5376000 4477200 100800,sq 5476800 4393200 184800,sq 5376000 4578000 285600,sq 5392800 4074000 319200,sq 4989600 4477200 386400,sq 5661600 4443600 420000]
def d63 : Row := [sq 5661600 6375600 50400,sq 5392800 6342000 84000,sq 5376000 6241200 100800,sq 5476800 6241200 184800,sq 5376000 5955600 285600,sq 5392800 6426000 319200,sq 4989600 5955600 386400,sq 5661600 5955600 420000]
def d64 : Row := [sq 6871200 6679680 65520,sq 6936720 6951840 262080,sq 6936720 6679680 272160,sq 6871200 6342000 337680,sq 7198800 7571760 372960,sq 6468000 6745200 468720,sq 7208880 6342000 609840,sq 7198800 6951840 619920,sq 6468000 7213920 730800,sq 6468000 7944720 1103760,sq 7818720 6342000 1229760]
def d65 : Row := [sq 8579760 6679680 65520,sq 8317680 6951840 262080,sq 8307600 6679680 272160,sq 8307600 6342000 337680,sq 7944720 7571760 372960,sq 8579760 6745200 468720,sq 7697760 6342000 609840,sq 7697760 6951840 619920,sq 8317680 7213920 730800,sq 7944720 7944720 1103760,sq 6468000 6342000 1229760]
def d66 : Row := [sq 6871200 8645280 65520,sq 6936720 8176560 262080,sq 6936720 8438640 272160,sq 6871200 8710800 337680,sq 7198800 7445760 372960,sq 6468000 8176560 468720,sq 7208880 8438640 609840,sq 7198800 7818720 619920,sq 6468000 7445760 730800,sq 6468000 6342000 1103760,sq 7818720 7818720 1229760]
def d67 : Row := [sq 8579760 8645280 65520,sq 8317680 8176560 262080,sq 8307600 8438640 272160,sq 8307600 8710800 337680,sq 7944720 7445760 372960,sq 8579760 8176560 468720,sq 7697760 8438640 609840,sq 7697760 7818720 619920,sq 8317680 7445760 730800,sq 7944720 6342000 1103760,sq 6468000 7818720 1229760]
def d68 : Row := [sq 3007200 4460400 403200]
def d69 : Row := [sq 2318400 4460400 403200]
def d70 : Row := [sq 3007200 4074000 403200]
def d71 : Row := [sq 2318400 4074000 403200]
def d72 : Row := [sq 3108000 4460400 403200]
def d73 : Row := [sq 3108000 4074000 403200]
def d74 : Row := [sq 3007200 5955600 403200]
def d75 : Row := [sq 3108000 5955600 403200]
def d76 : Row := [sq 5779200 4460400 403200]
def d77 : Row := [sq 5779200 5955600 403200]
def d78 : Row := [sq 3796800 4460400 403200]
def d79 : Row := [sq 3796800 4074000 403200]
def d80 : Row := [sq 2318400 5955600 403200]
def d81 : Row := [sq 3796800 5955600 403200]
def d82 : Row := [sq 6468000 4460400 403200]
def d83 : Row := [sq 6468000 5955600 403200]
def d84 : Row := [sq 3007200 6342000 403200]
def d85 : Row := [sq 3108000 6342000 403200]
def d86 : Row := [sq 5779200 4074000 403200]
def d87 : Row := [sq 5779200 6342000 403200]
def d88 : Row := [sq 2318400 6342000 403200]
def d89 : Row := [sq 3796800 6342000 403200]
def d90 : Row := [sq 6468000 4074000 403200]
def d91 : Row := [sq 6468000 6342000 403200]
def d92 : Row := [sq 5678400 4460400 403200]
def d93 : Row := [sq 5678400 5955600 403200]
def d94 : Row := [sq 5678400 4074000 403200]
def d95 : Row := [sq 5678400 6342000 403200]
def d96 : Row := [sq 4989600 4460400 403200]
def d97 : Row := [sq 4989600 5955600 403200]
def d98 : Row := [sq 4989600 4074000 403200]
def d99 : Row := [sq 4989600 6342000 403200]
def d100 : Row := [sq 8645280 6342000 403200]
def d101 : Row := [sq 6468000 8645280 403200]
def d102 : Row := [sq 8645280 8645280 403200]
def d103 : Row := [sq 3410400 4074000 789600]
def d104 : Row := [sq 2318400 4074000 789600]
def d105 : Row := [sq 3410400 5955600 789600]
def d106 : Row := [sq 2318400 5955600 789600]
def d107 : Row := [sq 4989600 4074000 789600]
def d108 : Row := [sq 4989600 5955600 789600]
def d109 : Row := [sq 6081600 4074000 789600]
def d110 : Row := [sq 6081600 5955600 789600]
def d111 : Row := [sq 1755600 2688000 932400]
def d112 : Row := [sq 0 2688000 932400]
def d113 : Row := [sq 1755600 823200 932400]
def d114 : Row := [sq 0 823200 932400]
def d115 : Row := [sq 1755600 3511200 932400]
def d116 : Row := [sq 0 3511200 932400]
def d117 : Row := [sq 1755600 0 932400]
def d118 : Row := [sq 0 0 932400]
def d119 : Row := [sq 0 2688000 1755600]
def d120 : Row := [sq 932400 2688000 1755600]
def d121 : Row := [sq 0 0 1755600]
def d122 : Row := [sq 932400 0 1755600]
def d123 : Row := [sq 2318400 4863600 1881600]
def d124 : Row := [sq 2318400 4074000 1881600]
def d125 : Row := [sq 4989600 4863600 1881600]
def d126 : Row := [sq 4989600 4074000 1881600]
def d127 : Row := [sq 4200000 4074000 2671200]
def d128 : Row := [sq 2318400 4074000 2671200]
def d129 : Row := [sq 0 0 2688000]
def d130 : Row := [sq 0 1755600 2688000]
def e0 : Entry := ⟨[sq 2318400 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d32 ++ d64 ++ d68 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3]),(r1,[0,4,2,5]),(r2,[0,4,6,7]),(r3,[0,8,6,9])]⟩
def e1 : Entry := ⟨[sq 3040800 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d33 ++ d64 ++ d69 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2]),(r1,[1,10,3,11]),(r2,[1,10,12,13]),(r3,[1,14,12,15])]⟩
def e2 : Entry := ⟨[sq 2318400 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d34 ++ d64 ++ d70 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,5,0,4]),(r2,[2,5,25,26]),(r3,[2,27,25,28]),(r4,[2,16,17,18]),(r5,[2,16,19,20]),(r6,[2,21,19,22]),(r7,[2,21,23,24])]⟩
def e3 : Entry := ⟨[sq 3040800 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d35 ++ d64 ++ d71 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0]),(r1,[3,11,1,10]),(r2,[3,11,29,30]),(r3,[3,31,29,32])]⟩
def e4 : Entry := ⟨[sq 3830400 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d36 ++ d64 ++ d72 ++ d104 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,1,r1,⟨true,true,false⟩,[(r1,[4,0,5,2]),(r2,[4,0,7,6]),(r3,[4,33,7,34]),(r8,[4,10,5,11])]⟩
def e5 : Entry := ⟨[sq 3830400 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d37 ++ d64 ++ d73 ++ d104 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r1,⟨false,true,false⟩,[(r1,[5,2,4,0]),(r2,[5,2,26,25]),(r3,[5,35,26,36]),(r8,[5,11,4,10])]⟩
def e6 : Entry := ⟨[sq 2318400 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d38 ++ d64 ++ d74 ++ d105 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,1,r2,⟨true,true,false⟩,[(r2,[6,7,0,4]),(r3,[6,9,0,8]),(r9,[6,12,25,29]),(r10,[6,7,25,26])]⟩
def e7 : Entry := ⟨[sq 3830400 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d39 ++ d64 ++ d75 ++ d106 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,0,r2,⟨true,false,false⟩,[(r2,[7,6,4,0]),(r3,[7,34,4,33]),(r10,[7,6,26,25]),(r11,[7,13,26,30])]⟩
def e8 : Entry := ⟨[sq 6501600 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d40 ++ d64 ++ d76 ++ d107 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r3,⟨true,true,false⟩,[(r3,[8,0,9,6]),(r12,[8,33,27,35]),(r13,[8,33,9,34]),(r14,[8,14,27,31])]⟩
def e9 : Entry := ⟨[sq 6501600 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d41 ++ d64 ++ d77 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[9,6,8,0]),(r13,[9,34,8,33]),(r15,[9,34,28,36]),(r16,[9,15,28,32])]⟩
def e10 : Entry := ⟨[sq 3108000 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d42 ++ d64 ++ d78 ++ d104 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,4,r8,⟨true,true,false⟩,[(r1,[10,1,11,3]),(r2,[10,1,13,12]),(r3,[10,37,13,38]),(r8,[10,4,11,5])]⟩
def e11 : Entry := ⟨[sq 3108000 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d43 ++ d64 ++ d79 ++ d104 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r1,⟨false,true,false⟩,[(r1,[11,3,10,1]),(r2,[11,3,30,29]),(r3,[11,39,30,40]),(r8,[11,5,10,4])]⟩
def e12 : Entry := ⟨[sq 3040800 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d44 ++ d64 ++ d80 ++ d105 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,1,r2,⟨true,true,false⟩,[(r2,[12,13,1,10]),(r3,[12,15,1,14]),(r9,[12,6,29,25]),(r10,[12,13,29,30])]⟩
def e13 : Entry := ⟨[sq 3108000 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d45 ++ d64 ++ d81 ++ d106 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,0,r2,⟨true,false,false⟩,[(r2,[13,12,10,1]),(r3,[13,38,10,37]),(r10,[13,12,30,29]),(r11,[13,7,30,26])]⟩
def e14 : Entry := ⟨[sq 5779200 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d46 ++ d64 ++ d82 ++ d107 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r3,⟨true,true,false⟩,[(r3,[14,1,15,12]),(r12,[14,37,31,39]),(r13,[14,37,15,38]),(r14,[14,8,31,27])]⟩
def e15 : Entry := ⟨[sq 5779200 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d47 ++ d64 ++ d83 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[15,12,14,1]),(r13,[15,38,14,37]),(r15,[15,38,32,40]),(r16,[15,9,32,28])]⟩
def e16 : Entry := ⟨[sq 0 4074000 369600,sq 7571760 7571760 1476720] ++ d1 ++ d34 ++ d64 ++ d70 ++ d103 ++ d112 ++ d120 ++ d123 ++ d127 ++ d129,13,r4,⟨true,false,false⟩,[(r4,[16,2,18,17]),(r5,[16,2,20,19]),(r17,[16,41,20,42]),(r18,[16,41,43,44])]⟩
def e17 : Entry := ⟨[sq 2318400 0 369600,sq 7571760 7571760 1476720] ++ d2 ++ d34 ++ d64 ++ d70 ++ d103 ++ d113 ++ d121 ++ d123 ++ d127 ++ d130,0,r4,⟨true,true,false⟩,[(r4,[17,18,2,16]),(r19,[17,18,45,46]),(r20,[17,47,48,49]),(r21,[17,47,45,50])]⟩
def e18 : Entry := ⟨[sq 0 0 369600,sq 7571760 7571760 1476720] ++ d3 ++ d34 ++ d64 ++ d70 ++ d103 ++ d114 ++ d122 ++ d123 ++ d127 ++ d130,0,r4,⟨true,false,false⟩,[(r4,[18,17,16,2]),(r19,[18,17,46,45]),(r22,[18,51,52,53]),(r23,[18,51,46,54])]⟩
def e19 : Entry := ⟨[sq 2318400 2688000 369600,sq 7571760 7571760 1476720] ++ d4 ++ d34 ++ d64 ++ d70 ++ d103 ++ d115 ++ d119 ++ d123 ++ d127 ++ d129,2,r5,⟨true,true,false⟩,[(r4,[19,20,45,46]),(r5,[19,20,2,16]),(r6,[19,22,2,21]),(r24,[19,22,55,56])]⟩
def e20 : Entry := ⟨[sq 0 2688000 369600,sq 7571760 7571760 1476720] ++ d5 ++ d34 ++ d64 ++ d70 ++ d103 ++ d116 ++ d120 ++ d123 ++ d127 ++ d129,0,r4,⟨true,false,false⟩,[(r4,[20,19,46,45]),(r5,[20,19,16,2]),(r17,[20,42,16,41]),(r25,[20,42,57,58])]⟩
def e21 : Entry := ⟨[sq 1755600 4074000 369600,sq 7571760 7571760 1476720] ++ d6 ++ d34 ++ d64 ++ d70 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,1,r6,⟨true,true,false⟩,[(r4,[21,41,47,51]),(r5,[21,41,22,42]),(r6,[21,2,22,19]),(r7,[21,2,24,23])]⟩
def e22 : Entry := ⟨[sq 1755600 2688000 369600,sq 7571760 7571760 1476720] ++ d7 ++ d34 ++ d64 ++ d70 ++ d103 ++ d115 ++ d119 ++ d123 ++ d127 ++ d129,0,r5,⟨false,true,false⟩,[(r4,[22,42,50,54]),(r5,[22,42,21,41]),(r6,[22,19,21,2]),(r24,[22,19,56,55])]⟩
def e23 : Entry := ⟨[sq 2318400 3620400 369600,sq 7571760 7571760 1476720] ++ d8 ++ d34 ++ d64 ++ d70 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,1,r7,⟨true,true,false⟩,[(r4,[23,43,48,52]),(r5,[23,43,55,57]),(r6,[23,24,55,56]),(r7,[23,24,2,21])]⟩
def e24 : Entry := ⟨[sq 1755600 3620400 369600,sq 7571760 7571760 1476720] ++ d9 ++ d34 ++ d64 ++ d70 ++ d103 ++ d111 ++ d119 ++ d123 ++ d127 ++ d129,0,r6,⟨true,false,false⟩,[(r4,[24,44,49,53]),(r5,[24,44,56,58]),(r6,[24,23,56,55]),(r7,[24,23,21,2])]⟩
def e25 : Entry := ⟨[sq 2318400 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d48 ++ d64 ++ d84 ++ d105 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,12,r9,⟨true,true,false⟩,[(r2,[25,26,2,5]),(r3,[25,28,2,27]),(r9,[25,29,6,12]),(r10,[25,26,6,7])]⟩
def e26 : Entry := ⟨[sq 3830400 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d49 ++ d64 ++ d85 ++ d106 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,0,r2,⟨true,false,false⟩,[(r2,[26,25,5,2]),(r3,[26,36,5,35]),(r10,[26,25,7,6]),(r11,[26,30,7,13])]⟩
def e27 : Entry := ⟨[sq 6501600 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d50 ++ d64 ++ d86 ++ d107 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r3,⟨true,true,false⟩,[(r3,[27,2,28,25]),(r12,[27,35,8,33]),(r13,[27,35,28,36]),(r14,[27,31,8,14])]⟩
def e28 : Entry := ⟨[sq 6501600 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d51 ++ d64 ++ d87 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[28,25,27,2]),(r13,[28,36,27,35]),(r15,[28,36,9,34]),(r16,[28,32,9,15])]⟩
def e29 : Entry := ⟨[sq 3040800 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d52 ++ d64 ++ d88 ++ d105 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,3,r9,⟨true,false,false⟩,[(r2,[29,30,3,11]),(r3,[29,32,3,31]),(r9,[29,25,12,6]),(r10,[29,30,12,13])]⟩
def e30 : Entry := ⟨[sq 3108000 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d53 ++ d64 ++ d89 ++ d106 ++ d111 ++ d119 ++ d124 ++ d127 ++ d129,0,r2,⟨true,false,false⟩,[(r2,[30,29,11,3]),(r3,[30,40,11,39]),(r10,[30,29,13,12]),(r11,[30,26,13,7])]⟩
def e31 : Entry := ⟨[sq 5779200 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d54 ++ d64 ++ d90 ++ d107 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r3,⟨true,true,false⟩,[(r3,[31,3,32,29]),(r12,[31,39,14,37]),(r13,[31,39,32,40]),(r14,[31,27,14,8])]⟩
def e32 : Entry := ⟨[sq 5779200 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d55 ++ d64 ++ d91 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[32,29,31,3]),(r13,[32,40,31,39]),(r15,[32,40,15,38]),(r16,[32,28,15,9]),(r26,[32,59,60,61])]⟩
def e33 : Entry := ⟨[sq 4989600 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d56 ++ d64 ++ d92 ++ d109 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,5,r12,⟨true,true,false⟩,[(r3,[33,4,34,7]),(r12,[33,8,35,27]),(r13,[33,8,34,9]),(r27,[33,37,35,39])]⟩
def e34 : Entry := ⟨[sq 4989600 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d57 ++ d64 ++ d93 ++ d110 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[34,7,33,4]),(r13,[34,9,33,8]),(r15,[34,9,36,28]),(r28,[34,38,36,40])]⟩
def e35 : Entry := ⟨[sq 4989600 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d58 ++ d64 ++ d94 ++ d109 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r12,⟨false,true,false⟩,[(r3,[35,5,36,26]),(r12,[35,27,33,8]),(r13,[35,27,36,28]),(r27,[35,39,33,37])]⟩
def e36 : Entry := ⟨[sq 4989600 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d59 ++ d64 ++ d95 ++ d110 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[36,26,35,5]),(r13,[36,28,35,27]),(r15,[36,28,34,9]),(r28,[36,40,34,38])]⟩
def e37 : Entry := ⟨[sq 5712000 4494000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d60 ++ d64 ++ d96 ++ d109 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r27,⟨true,true,false⟩,[(r3,[37,10,38,13]),(r12,[37,14,39,31]),(r13,[37,14,38,15]),(r27,[37,33,39,35])]⟩
def e38 : Entry := ⟨[sq 5712000 5955600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d61 ++ d64 ++ d97 ++ d110 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[38,13,37,10]),(r13,[38,15,37,14]),(r15,[38,15,40,32]),(r28,[38,34,40,36])]⟩
def e39 : Entry := ⟨[sq 5712000 4074000 369600,sq 7571760 7571760 1476720] ++ d0 ++ d62 ++ d64 ++ d98 ++ d109 ++ d111 ++ d119 ++ d125 ++ d128 ++ d129,1,r12,⟨false,true,false⟩,[(r3,[39,11,40,30]),(r12,[39,31,37,14]),(r13,[39,31,40,32]),(r27,[39,35,37,33])]⟩
def e40 : Entry := ⟨[sq 5712000 6375600 369600,sq 7571760 7571760 1476720] ++ d0 ++ d63 ++ d64 ++ d99 ++ d110 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r3,⟨false,true,false⟩,[(r3,[40,30,39,11]),(r13,[40,32,39,31]),(r15,[40,32,38,15]),(r28,[40,36,38,34])]⟩
def e41 : Entry := ⟨[sq 562800 4074000 369600,sq 7571760 7571760 1476720] ++ d10 ++ d34 ++ d64 ++ d70 ++ d103 ++ d112 ++ d120 ++ d123 ++ d127 ++ d129,18,r5,⟨true,true,false⟩,[(r4,[41,21,51,47]),(r5,[41,21,42,22]),(r17,[41,16,42,20]),(r18,[41,16,44,43])]⟩
def e42 : Entry := ⟨[sq 562800 2688000 369600,sq 7571760 7571760 1476720] ++ d11 ++ d34 ++ d64 ++ d70 ++ d103 ++ d116 ++ d120 ++ d123 ++ d127 ++ d129,0,r5,⟨false,true,false⟩,[(r4,[42,22,54,50]),(r5,[42,22,41,21]),(r17,[42,20,41,16]),(r25,[42,20,58,57])]⟩
def e43 : Entry := ⟨[sq 0 3620400 369600,sq 7571760 7571760 1476720] ++ d12 ++ d34 ++ d64 ++ d70 ++ d103 ++ d112 ++ d120 ++ d123 ++ d127 ++ d129,1,r18,⟨true,true,false⟩,[(r4,[43,23,52,48]),(r5,[43,23,57,55]),(r17,[43,44,57,58]),(r18,[43,44,16,41])]⟩
def e44 : Entry := ⟨[sq 562800 3620400 369600,sq 7571760 7571760 1476720] ++ d13 ++ d34 ++ d64 ++ d70 ++ d103 ++ d112 ++ d120 ++ d123 ++ d127 ++ d129,0,r17,⟨true,false,false⟩,[(r4,[44,24,53,49]),(r5,[44,24,58,56]),(r17,[44,43,58,57]),(r18,[44,43,41,16])]⟩
def e45 : Entry := ⟨[sq 2318400 1386000 369600,sq 7571760 7571760 1476720] ++ d14 ++ d34 ++ d64 ++ d70 ++ d103 ++ d117 ++ d121 ++ d123 ++ d127 ++ d130,24,r4,⟨true,true,false⟩,[(r4,[45,46,19,20]),(r19,[45,46,17,18]),(r21,[45,50,17,47]),(r29,[45,50,62,63])]⟩
def e46 : Entry := ⟨[sq 0 1386000 369600,sq 7571760 7571760 1476720] ++ d15 ++ d34 ++ d64 ++ d70 ++ d103 ++ d118 ++ d122 ++ d123 ++ d127 ++ d130,0,r4,⟨true,false,false⟩,[(r4,[46,45,20,19]),(r19,[46,45,18,17]),(r23,[46,54,18,51]),(r30,[46,54,64,65])]⟩
def e47 : Entry := ⟨[sq 1755600 0 369600,sq 7571760 7571760 1476720] ++ d16 ++ d34 ++ d64 ++ d70 ++ d103 ++ d113 ++ d121 ++ d123 ++ d127 ++ d130,1,r21,⟨true,true,false⟩,[(r4,[47,51,21,41]),(r19,[47,51,50,54]),(r20,[47,17,49,48]),(r21,[47,17,50,45])]⟩
def e48 : Entry := ⟨[sq 2318400 453600 369600,sq 7571760 7571760 1476720] ++ d17 ++ d34 ++ d64 ++ d70 ++ d103 ++ d113 ++ d121 ++ d123 ++ d127 ++ d130,0,r20,⟨true,true,false⟩,[(r4,[48,52,23,43]),(r19,[48,52,62,64]),(r20,[48,49,17,47]),(r21,[48,49,62,63])]⟩
def e49 : Entry := ⟨[sq 1755600 453600 369600,sq 7571760 7571760 1476720] ++ d18 ++ d34 ++ d64 ++ d70 ++ d103 ++ d113 ++ d121 ++ d123 ++ d127 ++ d130,0,r20,⟨true,false,false⟩,[(r4,[49,53,24,44]),(r19,[49,53,63,65]),(r20,[49,48,47,17]),(r21,[49,48,63,62])]⟩
def e50 : Entry := ⟨[sq 1755600 1386000 369600,sq 7571760 7571760 1476720] ++ d19 ++ d34 ++ d64 ++ d70 ++ d103 ++ d117 ++ d121 ++ d123 ++ d127 ++ d130,2,r19,⟨false,true,false⟩,[(r4,[50,54,22,42]),(r19,[50,54,47,51]),(r21,[50,45,47,17]),(r29,[50,45,63,62])]⟩
def e51 : Entry := ⟨[sq 562800 0 369600,sq 7571760 7571760 1476720] ++ d20 ++ d34 ++ d64 ++ d70 ++ d103 ++ d114 ++ d122 ++ d123 ++ d127 ++ d130,0,r19,⟨true,true,false⟩,[(r4,[51,47,41,21]),(r19,[51,47,54,50]),(r22,[51,18,53,52]),(r23,[51,18,54,46])]⟩
def e52 : Entry := ⟨[sq 0 453600 369600,sq 7571760 7571760 1476720] ++ d21 ++ d34 ++ d64 ++ d70 ++ d103 ++ d114 ++ d122 ++ d123 ++ d127 ++ d130,0,r22,⟨true,true,false⟩,[(r4,[52,48,43,23]),(r19,[52,48,64,62]),(r22,[52,53,18,51]),(r23,[52,53,64,65])]⟩
def e53 : Entry := ⟨[sq 562800 453600 369600,sq 7571760 7571760 1476720] ++ d22 ++ d34 ++ d64 ++ d70 ++ d103 ++ d114 ++ d122 ++ d123 ++ d127 ++ d130,0,r22,⟨true,false,false⟩,[(r4,[53,49,44,24]),(r19,[53,49,65,63]),(r22,[53,52,51,18]),(r23,[53,52,65,64])]⟩
def e54 : Entry := ⟨[sq 562800 1386000 369600,sq 7571760 7571760 1476720] ++ d23 ++ d34 ++ d64 ++ d70 ++ d103 ++ d118 ++ d122 ++ d123 ++ d127 ++ d130,2,r19,⟨false,true,false⟩,[(r4,[54,50,42,22]),(r19,[54,50,51,47]),(r23,[54,46,51,18]),(r30,[54,46,65,64])]⟩
def e55 : Entry := ⟨[sq 2318400 3141600 369600,sq 7571760 7571760 1476720] ++ d24 ++ d34 ++ d64 ++ d70 ++ d103 ++ d115 ++ d119 ++ d123 ++ d127 ++ d129,11,r5,⟨true,true,false⟩,[(r4,[55,57,62,64]),(r5,[55,57,23,43]),(r6,[55,56,23,24]),(r24,[55,56,19,22])]⟩
def e56 : Entry := ⟨[sq 1755600 3141600 369600,sq 7571760 7571760 1476720] ++ d25 ++ d34 ++ d64 ++ d70 ++ d103 ++ d115 ++ d119 ++ d123 ++ d127 ++ d129,0,r6,⟨true,false,false⟩,[(r4,[56,58,63,65]),(r5,[56,58,24,44]),(r6,[56,55,24,23]),(r24,[56,55,22,19])]⟩
def e57 : Entry := ⟨[sq 0 3141600 369600,sq 7571760 7571760 1476720] ++ d26 ++ d34 ++ d64 ++ d70 ++ d103 ++ d116 ++ d120 ++ d123 ++ d127 ++ d129,1,r4,⟨true,false,false⟩,[(r4,[57,55,64,62]),(r5,[57,55,43,23]),(r17,[57,58,43,44]),(r25,[57,58,20,42])]⟩
def e58 : Entry := ⟨[sq 562800 3141600 369600,sq 7571760 7571760 1476720] ++ d27 ++ d34 ++ d64 ++ d70 ++ d103 ++ d116 ++ d120 ++ d123 ++ d127 ++ d129,0,r17,⟨true,false,false⟩,[(r4,[58,56,65,63]),(r5,[58,56,44,24]),(r17,[58,57,44,43]),(r25,[58,57,42,20])]⟩
def e59 : Entry := ⟨[sq 5779200 6375600 369600,sq 6468000 7571760 1476720] ++ d0 ++ d55 ++ d65 ++ d100 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,26,r26,⟨true,false,false⟩,[(r26,[59,32,61,60])]⟩
def e60 : Entry := ⟨[sq 5779200 6375600 369600,sq 7571760 6342000 1476720] ++ d0 ++ d55 ++ d66 ++ d101 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r26,⟨true,true,false⟩,[(r26,[60,61,32,59])]⟩
def e61 : Entry := ⟨[sq 5779200 6375600 369600,sq 6468000 6342000 1476720] ++ d0 ++ d55 ++ d67 ++ d102 ++ d108 ++ d111 ++ d119 ++ d126 ++ d128 ++ d129,0,r26,⟨true,false,false⟩,[(r26,[61,60,59,32])]⟩
def e62 : Entry := ⟨[sq 2318400 932400 369600,sq 7571760 7571760 1476720] ++ d28 ++ d34 ++ d64 ++ d70 ++ d103 ++ d117 ++ d121 ++ d123 ++ d127 ++ d130,4,r4,⟨true,true,false⟩,[(r4,[62,64,55,57]),(r19,[62,64,48,52]),(r21,[62,63,48,49]),(r29,[62,63,45,50])]⟩
def e63 : Entry := ⟨[sq 1755600 932400 369600,sq 7571760 7571760 1476720] ++ d29 ++ d34 ++ d64 ++ d70 ++ d103 ++ d117 ++ d121 ++ d123 ++ d127 ++ d130,0,r21,⟨true,false,false⟩,[(r4,[63,65,56,58]),(r19,[63,65,49,53]),(r21,[63,62,49,48]),(r29,[63,62,50,45])]⟩
def e64 : Entry := ⟨[sq 0 932400 369600,sq 7571760 7571760 1476720] ++ d30 ++ d34 ++ d64 ++ d70 ++ d103 ++ d118 ++ d122 ++ d123 ++ d127 ++ d130,1,r4,⟨true,false,false⟩,[(r4,[64,62,57,55]),(r19,[64,62,52,48]),(r23,[64,65,52,53]),(r30,[64,65,46,54])]⟩
def e65 : Entry := ⟨[sq 562800 932400 369600,sq 7571760 7571760 1476720] ++ d31 ++ d34 ++ d64 ++ d70 ++ d103 ++ d118 ++ d122 ++ d123 ++ d127 ++ d130,0,r23,⟨true,false,false⟩,[(r4,[65,63,58,56]),(r19,[65,63,53,49]),(r23,[65,64,53,52]),(r30,[65,64,54,46])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28] ++
  [e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42] ++
  [e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56] ++
  [e57,e58,e59,e60,e61,e62,e63,e64,e65]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 66 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b3 : [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b4 : [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b5 : [e60,e61,e62,e63,e64,e65].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all p = true)
    (hb2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all p = true)
    (hb3 : [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47].all p = true)
    (hb4 : [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59].all p = true)
    (hb5 : [e60,e61,e62,e63,e64,e65].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23] ++ [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35] ++ [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47] ++ [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59] ++ [e60,e61,e62,e63,e64,e65])
    (join_all (join_all (join_all (join_all (join_all (hb0) hb1) hb2) hb3) hb4) hb5) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1 b2 b3 b4 b5

theorem certificate : Realizes 66 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex66

namespace Ex99

def side : ℕ := 3146312400
def pin : R := sq 1608891900 514240650 858049500
def base : Row := [pin,sq 0 1608891900 769849080,sq 0 2378740980 767571420,sq 767571420 2378740980 162852690,sq 767571420 2541593670 199388376,sq 767571420 2740982046 161258328,sq 767571420 2902240374 244072026,sq 769849080 1608891900 602441070,sq 769849080 2211332970 167408010,sq 846199200 0 368820375,sq 846199200 368820375 477378825,sq 928829748 2740982046 78444630] ++
  [sq 928829748 2819426676 82813698,sq 930424110 2378740980 6832980,sq 930424110 2385573960 44414370,sq 930424110 2429988330 111605340,sq 937257090 2211332970 104772360,sq 937257090 2316105330 31887240,sq 937257090 2347992570 37581390,sq 966959796 2541593670 159073794,sq 966959796 2700667464 40314582,sq 969144330 2316105330 26193090,sq 969144330 2342298420 5694150,sq 974838480 2342298420 20498940] ++
  [sq 974838480 2362797360 67190970,sq 995337420 2316105330 46692030,sq 1007274378 2700667464 118759212,sq 1011643446 2819426676 114390144,sq 1011643446 2933816820 54017568,sq 1011643446 2987834388 56003508,sq 1011643446 3043837896 102474504,sq 1042029450 2211332970 330260700,sq 1065661014 2933816820 38527236,sq 1065661014 2972344056 13504392,sq 1065661014 2985848448 1985940,sq 1067646954 2985848448 11518452] ++
  [sq 1067646954 2997366900 46470996,sq 1079165406 2972344056 25022844,sq 1104188250 2933816820 63550080,sq 1114117950 2997366900 148945500,sq 1126033590 2541593670 246256560,sq 1126033590 2787850230 104261850,sq 1126033590 2892112080 41704740,sq 1167738330 2892112080 105254820,sq 1215019575 0 204590925,sq 1215019575 204590925 96032475,sq 1215019575 300623400 68196975,sq 1230295440 2787850230 61564140] ++
  [sq 1230295440 2849414370 42697710,sq 1263063450 2997366900 39718800,sq 1263063450 3037085700 49152015,sq 1263063450 3086237715 27306675,sq 1263063450 3113544390 32768010,sq 1272993150 2849414370 18866430,sq 1272993150 2868280800 99297000,sq 1272993150 2967577800 29789100,sq 1283216550 300623400 27835500,sq 1283216550 328458900 40361475,sq 1290370125 3086237715 21845340,sq 1290370125 3108083055 5461335] ++
  [sq 1291859580 2787850230 80430570,sq 1295831460 3108083055 38229345,sq 1302782250 2967577800 69507900,sq 1311052050 204590925 123867975,sq 1312215465 3037085700 41870235,sq 1312215465 3078955935 29127120,sq 1323578025 328458900 111342000,sq 1323578025 439800900 121084425,sq 1323578025 560885325 285313875,sq 1334060805 3108083055 7281780,sq 1334060805 3115364835 30947565,sq 1341342585 3078955935 12743115] ++
  [sq 1341342585 3091699050 23665785,sq 1354085700 3037085700 18204450,sq 1354085700 3055290150 25486230,sq 1354085700 3080776380 10922670,sq 1365008370 3080776380 14563560,sq 1365008370 3095339940 50972460,sq 1372290150 1904398650 820743000,sq 1372290150 2725141650 214442250,sq 1372290150 2939583900 115706250,sq 1379571930 3055290150 40049790,sq 1415980830 3095339940 3640890,sq 1415980830 3098980830 47331570] ++
  [sq 1419610500 0 98426328,sq 1419610500 98426328 90855072,sq 1419610500 189281400 15309525,sq 1419621720 3055290150 43690680,sq 1434920025 189281400 173971875,sq 1434920025 363253275 66805200,sq 1434920025 430058475 9742425,sq 1444662450 430058475 57062775,sq 1444662450 487121250 73764075,sq 1463312400 3055290150 24684000,sq 1463312400 3079974150 66338250,sq 1487996400 2939583900 98736000] ++
  [sq 1487996400 3038319900 41654250,sq 1501725225 363253275 107166675,sq 1501725225 470419950 16701300,sq 1510465572 98426328 7571256,sq 1510465572 105997584 83283816,sq 1518036828 0 105997584,sq 1518426525 470419950 90465375,sq 1529650650 3038319900 107992500,sq 1586732400 2725141650 185130000,sq 1586732400 2910271650 40111500,sq 1586732400 2950383150 37026000,sq 1586732400 2987409150 50910750] ++
  [sq 1593749388 105997584 30285024,sq 1593749388 136282608 52998792,sq 1608891900 189281400 37856280,sq 1608891900 227137680 131358150,sq 1608891900 358495830 155744820,sq 1623758400 2950383150 3085500,sq 1623758400 2953468650 20055750,sq 1623758400 2973524400 13884750,sq 1624034412 0 64355676,sq 1624034412 64355676 49213164,sq 1624034412 113568840 22713768,sq 1626843900 2910271650 43197000] ++
  [sq 1637643150 2973524400 6171000,sq 1637643150 2979695400 32397750,sq 1637643150 3012093150 134219250,sq 1643814150 2953468650 26226750,sq 1646748180 113568840 26499396,sq 1646748180 140068236 87069444,sq 1670040900 2910271650 101821500,sq 1673247576 64355676 15142512,sq 1673247576 79498188 60570048,sq 1688390088 0 79498188,sq 1733817624 79498188 45427536,sq 1733817624 124925724 102211956] ++
  [sq 1740250050 227137680 95779530,sq 1740250050 322917210 35578620,sq 1764636720 358495830 11191950,sq 1764636720 369687780 57962520,sq 1764636720 427650300 86590350,sq 1767888276 0 68141304,sq 1767888276 68141304 11356884,sq 1771862400 2725141650 421170750,sq 1775828670 322917210 46770570,sq 1779245160 68141304 56784420,sq 1822599240 322917210 13430340,sq 1822599240 336347550 62674920] ++
  [sq 1822599240 399022470 28627830,sq 1836029580 0 287102970,sq 1836029580 287102970 49244580,sq 1851227070 399022470 115218180,sq 1885274160 287102970 111919500,sq 1966445250 399022470 30748410,sq 1966445250 429770880 11663190,sq 1966445250 441434070 17318070,sq 1966445250 458752140 55488510,sq 1978108440 429770880 7304220,sq 1978108440 437075100 4358970,sq 1982467410 437075100 2945250] ++
  [sq 1982467410 440020350 1413720,sq 1983763320 441434070 117810,sq 1983763320 441551880 17200260,sq 1983881130 440020350 1531530,sq 1985412660 429770880 11781000,sq 1997193660 287102970 125938890,sq 1997193660 413041860 24740100,sq 1997193660 437781960 3769920,sq 2000963580 437781960 20970180,sq 2021933760 413041860 101198790,sq 2123132550 0 208327350,sq 2123132550 208327350 130376400] ++
  [sq 2123132550 338703750 175536900,sq 2253508950 208327350 77950950,sq 2253508950 286278300 52425450,sq 2298669450 338703750 7264950,sq 2298669450 345968700 168271950,sq 2305934400 286278300 59690400,sq 2331459900 0 70450380,sq 2331459900 70450380 65031120,sq 2331459900 135481500 64010100,sq 2331459900 199491600 56548800,sq 2331459900 256040400 30237900,sq 2361697800 256040400 26310900] ++
  [sq 2361697800 282351300 3927000,sq 2365624800 282351300 22383900,sq 2365624800 304735200 41233500,sq 2388008700 199491600 7461300,sq 2388008700 206952900 78932700,sq 2388008700 285885600 18849600,sq 2395470000 135481500 71471400,sq 2396491020 70450380 5419260,sq 2396491020 75869640 59611860,sq 2401910280 0 75869640,sq 2406858300 285885600 60083100,sq 2456102880 75869640 21677040] ++
  [sq 2456102880 97546680 37934820,sq 2466941400 135481500 27096300,sq 2466941400 162577800 46802700,sq 2466941400 209380500 51045050,sq 2466941400 260425550 373654050,sq 2466941400 634079600 317039800,sq 2466941400 951119400 679371000,sq 2477779920 0 46063710,sq 2477779920 46063710 35225190,sq 2477779920 81288900 16257780,sq 2494037700 81288900 18967410,sq 2494037700 100256310 62321490] ++
  [sq 2513005110 46063710 10838520,sq 2513005110 56902230 43354080,sq 2513744100 162577800 42560350,sq 2513744100 205138150 4242350,sq 2517986450 205138150 55287400,sq 2523843630 0 56902230,sq 2556304450 162577800 25590950,sq 2556304450 188168750 16969400,sq 2556359190 56902230 32515560,sq 2556359190 89417790 73160010,sq 2573273850 188168750 8621550,sq 2573273850 196790300 63635250] ++
  [sq 2580745860 0 48773340,sq 2580745860 48773340 8128890,sq 2581895400 162577800 34212500,sq 2588874750 48773340 40644450,sq 2616107900 162577800 13411300,sq 2616107900 175989100 20801200,sq 2629519200 0 97847750,sq 2629519200 97847750 42149800,sq 2629519200 139997550 28601650,sq 2629519200 168599200 7389900,sq 2636909100 168599200 36265250,sq 2636909100 204864450 17790500] ++
  [sq 2636909100 222654950 37770600,sq 2654699600 204864450 8347850,sq 2654699600 213212300 9442650,sq 2658120850 139997550 13548150,sq 2658120850 153545700 15053500,sq 2663047450 204864450 7253050,sq 2663047450 212117500 1094800,sq 2664142250 212117500 10537450,sq 2670300500 204864450 2873850,sq 2670300500 207738300 4379200,sq 2671669000 97847750 55697950,sq 2673174350 153545700 54192600] ++
  [sq 2674679700 207738300 52687250,sq 2727366950 0 181165600,sq 2727366950 181165600 79259950,sq 2783981200 634079600 147197050,sq 2783981200 781276650 169842750,sq 2806626900 181165600 45291400,sq 2806626900 226457000 33968550,sq 2840595450 226457000 11322850,sq 2840595450 237779850 305716950,sq 2840595450 543496800 90582800,sq 2851918300 181165600 56614250,sq 2908532550 0 237779850] ++
  [sq 2931178250 543496800 215134150,sq 2931178250 758630950 22645700,sq 2953823950 758630950 192488450]
def r0 : R := ⟨1372290150,1372290150,1094651250,532108500⟩
def r1 : R := ⟨0,846199200,1608891900,762692700⟩
def r2 : R := ⟨762692700,846199200,846199200,762692700⟩
def r3 : R := ⟨2193033150,1630490400,953279250,562542750⟩
def r4 : R := ⟨2193033150,1630490400,953279250,1515822000⟩
def r5 : R := ⟨0,0,846199200,1608891900⟩
def r6 : R := ⟨0,846199200,846199200,762692700⟩
def r7 : R := ⟨2193033150,2583769650,953279250,562542750⟩
def r8 : R := ⟨0,0,846199200,762692700⟩
def d0 : Row := [sq 2193033150 1646198400 15708000,sq 1608891900 1667796900 58905000,sq 1903416900 1661906400 62832000,sq 1786588650 1607910150 116828250,sq 1667796900 1607910150 118791750,sq 1608891900 1726701900 177696750,sq 1786588650 1724738400 179660250,sq 1667796900 1372290150 235620000,sq 1966248900 1661906400 242492250,sq 2208741150 1646198400 258200250,sq 1903416900 1372290150 289616250,sq 1372290150 1372290150 295506750]
def d1 : Row := [sq 1630490400 1646198400 15708000,sq 2171434650 1667796900 58905000,sq 1872982650 1661906400 62832000,sq 1935814650 1607910150 116828250,sq 2052642900 1607910150 118791750,sq 2052642900 1726701900 177696750,sq 1872982650 1724738400 179660250,sq 1935814650 1372290150 235620000,sq 1630490400 1661906400 242492250,sq 1372290150 1646198400 258200250,sq 1646198400 1372290150 289616250,sq 2171434650 1372290150 295506750]
def d2 : Row := [sq 2193033150 1614782400 15708000,sq 1608891900 1549986900 58905000,sq 1903416900 1551950400 62832000,sq 1786588650 1551950400 116828250,sq 1667796900 1549986900 118791750,sq 1608891900 1372290150 177696750,sq 1786588650 1372290150 179660250,sq 1667796900 1668778650 235620000,sq 1966248900 1372290150 242492250,sq 2208741150 1372290150 258200250,sq 1903416900 1614782400 289616250,sq 1372290150 1608891900 295506750]
def d3 : Row := [sq 1630490400 1614782400 15708000,sq 2171434650 1549986900 58905000,sq 1872982650 1551950400 62832000,sq 1935814650 1551950400 116828250,sq 2052642900 1549986900 118791750,sq 2052642900 1372290150 177696750,sq 1872982650 1372290150 179660250,sq 1935814650 1668778650 235620000,sq 1630490400 1372290150 242492250,sq 1372290150 1372290150 258200250,sq 1646198400 1614782400 289616250,sq 2171434650 1608891900 295506750]
def d4 : Row := [sq 1352805300 1372290150 19484850,sq 1132904850 1194142950 22268400,sq 1274865900 1052181900 64021650,sq 1274865900 1116203550 77939400,sq 1132904850 1052181900 141961050,sq 1155173250 1194142950 197632050,sq 1132904850 846199200 205982700,sq 1155173250 1391775000 217116900,sq 1352805300 1116203550 256086600,sq 1338887550 846199200 270004350,sq 762692700 846199200 370212150,sq 762692700 1216411350 392480550]
def d5 : Row := [sq 236601750 1372290150 19484850,sq 453718650 1194142950 22268400,sq 270004350 1052181900 64021650,sq 256086600 1116203550 77939400,sq 334026000 1052181900 141961050,sq 256086600 1194142950 197632050,sq 270004350 846199200 205982700,sq 236601750 1391775000 217116900,sq 0 1116203550 256086600,sq 0 846199200 270004350,sq 475987050 846199200 370212150,sq 453718650 1216411350 392480550]
def d6 : Row := [sq 1352805300 1063316100 19484850,sq 1132904850 1238679750 22268400,sq 1274865900 1338887550 64021650,sq 1274865900 1260948150 77939400,sq 1132904850 1260948150 141961050,sq 1155173250 1063316100 197632050,sq 1132904850 1402909200 205982700,sq 1155173250 846199200 217116900,sq 1352805300 1082800950 256086600,sq 1338887550 1338887550 270004350,sq 762692700 1238679750 370212150,sq 762692700 846199200 392480550]
def d7 : Row := [sq 236601750 1063316100 19484850,sq 453718650 1238679750 22268400,sq 270004350 1338887550 64021650,sq 256086600 1260948150 77939400,sq 334026000 1260948150 141961050,sq 256086600 1063316100 197632050,sq 270004350 1402909200 205982700,sq 236601750 846199200 217116900,sq 0 1082800950 256086600,sq 0 1338887550 270004350,sq 475987050 1238679750 370212150,sq 453718650 846199200 392480550]
def d8 : Row := [sq 999294450 1372290150 19484850,sq 1216411350 1194142950 22268400,sq 1032697050 1052181900 64021650,sq 1018779300 1116203550 77939400,sq 1096718700 1052181900 141961050,sq 1018779300 1194142950 197632050,sq 1032697050 846199200 205982700,sq 999294450 1391775000 217116900,sq 762692700 1116203550 256086600,sq 762692700 846199200 270004350,sq 1238679750 846199200 370212150,sq 1216411350 1216411350 392480550]
def d9 : Row := [sq 999294450 1063316100 19484850,sq 1216411350 1238679750 22268400,sq 1032697050 1338887550 64021650,sq 1018779300 1260948150 77939400,sq 1096718700 1260948150 141961050,sq 1018779300 1063316100 197632050,sq 1032697050 1402909200 205982700,sq 999294450 846199200 217116900,sq 762692700 1082800950 256086600,sq 762692700 1338887550 270004350,sq 1238679750 1238679750 370212150,sq 1216411350 846199200 392480550]
def d10 : Row := [sq 590112600 1372290150 19484850,sq 370212150 1194142950 22268400,sq 512173200 1052181900 64021650,sq 512173200 1116203550 77939400,sq 370212150 1052181900 141961050,sq 392480550 1194142950 197632050,sq 370212150 846199200 205982700,sq 392480550 1391775000 217116900,sq 590112600 1116203550 256086600,sq 576194850 846199200 270004350,sq 0 846199200 370212150,sq 0 1216411350 392480550]
def d11 : Row := [sq 236601750 217116900 19484850,sq 453718650 392480550 22268400,sq 270004350 492688350 64021650,sq 256086600 414748950 77939400,sq 334026000 414748950 141961050,sq 256086600 217116900 197632050,sq 270004350 556710000 205982700,sq 236601750 0 217116900,sq 0 236601750 256086600,sq 0 492688350 270004350,sq 475987050 392480550 370212150,sq 453718650 0 392480550]
def d12 : Row := [sq 590112600 217116900 19484850,sq 370212150 392480550 22268400,sq 512173200 492688350 64021650,sq 512173200 414748950 77939400,sq 370212150 414748950 141961050,sq 392480550 217116900 197632050,sq 370212150 556710000 205982700,sq 392480550 0 217116900,sq 590112600 236601750 256086600,sq 576194850 492688350 270004350,sq 0 392480550 370212150,sq 0 0 392480550]
def d13 : Row := [sq 590112600 1063316100 19484850,sq 370212150 1238679750 22268400,sq 512173200 1338887550 64021650,sq 512173200 1260948150 77939400,sq 370212150 1260948150 141961050,sq 392480550 1063316100 197632050,sq 370212150 1402909200 205982700,sq 392480550 846199200 217116900,sq 590112600 1082800950 256086600,sq 576194850 1338887550 270004350,sq 0 1238679750 370212150,sq 0 846199200 392480550]
def d14 : Row := [sq 236601750 526090950 19484850,sq 453718650 347943750 22268400,sq 270004350 205982700 64021650,sq 256086600 270004350 77939400,sq 334026000 205982700 141961050,sq 256086600 347943750 197632050,sq 270004350 0 205982700,sq 236601750 545575800 217116900,sq 0 270004350 256086600,sq 0 0 270004350,sq 475987050 0 370212150,sq 453718650 370212150 392480550]
def d15 : Row := [sq 590112600 526090950 19484850,sq 370212150 347943750 22268400,sq 512173200 205982700 64021650,sq 512173200 270004350 77939400,sq 370212150 205982700 141961050,sq 392480550 347943750 197632050,sq 370212150 0 205982700,sq 392480550 545575800 217116900,sq 590112600 270004350 256086600,sq 576194850 0 270004350,sq 0 0 370212150,sq 0 370212150 392480550]
def d16 : Row := [sq 2639729400 1830767400 44178750,sq 2840006400 1936796400 50069250,sq 2568061650 1803278400 71667750,sq 2481667650 1904398650 86394000,sq 2466941400 1803278400 101120250,sq 2568061650 1874946150 115846500,sq 2683908150 1830767400 156098250,sq 2466941400 1630490400 172788000,sq 2639729400 1630490400 200277000,sq 2481667650 1990792650 202240500,sq 2683908150 1986865650 206167500,sq 2890075650 1936796400 256236750] ++
  [sq 2193033150 1904398650 288634500]
def d17 : Row := [sq 2655437400 1830767400 44178750,sq 2449269900 1936796400 50069250,sq 2699616150 1803278400 71667750,sq 2771283900 1904398650 86394000,sq 2771283900 1803278400 101120250,sq 2655437400 1874946150 115846500,sq 2499339150 1830767400 156098250,sq 2699616150 1630490400 172788000,sq 2499339150 1630490400 200277000,sq 2655437400 1990792650 202240500,sq 2449269900 1986865650 206167500,sq 2193033150 1936796400 256236750] ++
  [sq 2857677900 1904398650 288634500]
def d18 : Row := [sq 2639729400 1948577400 44178750,sq 2840006400 1836657900 50069250,sq 2568061650 1948577400 71667750,sq 2481667650 1832730900 86394000,sq 2466941400 1919124900 101120250,sq 2568061650 1832730900 115846500,sq 2683908150 1836657900 156098250,sq 2466941400 2020245150 172788000,sq 2639729400 1992756150 200277000,sq 2481667650 1630490400 202240500,sq 2683908150 1630490400 206167500,sq 2890075650 1630490400 256236750] ++
  [sq 2193033150 1630490400 288634500]
def d19 : Row := [sq 2655437400 1948577400 44178750,sq 2449269900 1836657900 50069250,sq 2699616150 1948577400 71667750,sq 2771283900 1832730900 86394000,sq 2771283900 1919124900 101120250,sq 2655437400 1832730900 115846500,sq 2499339150 1836657900 156098250,sq 2699616150 2020245150 172788000,sq 2499339150 1992756150 200277000,sq 2655437400 1630490400 202240500,sq 2449269900 1630490400 206167500,sq 2193033150 1630490400 256236750] ++
  [sq 2857677900 1630490400 288634500]
def d20 : Row := [sq 2639729400 2901856650 44178750,sq 2840006400 2789937150 50069250,sq 2568061650 2901856650 71667750,sq 2481667650 2786010150 86394000,sq 2466941400 2872404150 101120250,sq 2568061650 2786010150 115846500,sq 2683908150 2789937150 156098250,sq 2466941400 2973524400 172788000,sq 2639729400 2946035400 200277000,sq 2481667650 2583769650 202240500,sq 2683908150 2583769650 206167500,sq 2890075650 2583769650 256236750] ++
  [sq 2193033150 2583769650 288634500]
def d21 : Row := [sq 2655437400 2901856650 44178750,sq 2449269900 2789937150 50069250,sq 2699616150 2901856650 71667750,sq 2771283900 2786010150 86394000,sq 2771283900 2872404150 101120250,sq 2655437400 2786010150 115846500,sq 2499339150 2789937150 156098250,sq 2699616150 2973524400 172788000,sq 2499339150 2946035400 200277000,sq 2655437400 2583769650 202240500,sq 2449269900 2583769650 206167500,sq 2193033150 2583769650 256236750] ++
  [sq 2857677900 2583769650 288634500]
def d22 : Row := [sq 2639729400 2784046650 44178750,sq 2840006400 2890075650 50069250,sq 2568061650 2756557650 71667750,sq 2481667650 2857677900 86394000,sq 2466941400 2756557650 101120250,sq 2568061650 2828225400 115846500,sq 2683908150 2784046650 156098250,sq 2466941400 2583769650 172788000,sq 2639729400 2583769650 200277000,sq 2481667650 2944071900 202240500,sq 2683908150 2940144900 206167500,sq 2890075650 2890075650 256236750] ++
  [sq 2193033150 2857677900 288634500]
def d23 : Row := [sq 2655437400 2784046650 44178750,sq 2449269900 2890075650 50069250,sq 2699616150 2756557650 71667750,sq 2771283900 2857677900 86394000,sq 2771283900 2756557650 101120250,sq 2655437400 2828225400 115846500,sq 2499339150 2784046650 156098250,sq 2699616150 2583769650 172788000,sq 2499339150 2583769650 200277000,sq 2655437400 2944071900 202240500,sq 2449269900 2940144900 206167500,sq 2193033150 2890075650 256236750] ++
  [sq 2857677900 2857677900 288634500]
def d24 : Row := [sq 2193033150 1372290150 273908250]
def d25 : Row := [sq 1372290150 1372290150 273908250]
def d26 : Row := [sq 2193033150 1630490400 273908250]
def d27 : Row := [sq 1372290150 1630490400 273908250]
def d28 : Row := [sq 2872404150 1630490400 273908250]
def d29 : Row := [sq 2193033150 1919124900 273908250]
def d30 : Row := [sq 2872404150 1919124900 273908250]
def d31 : Row := [sq 2193033150 2872404150 273908250]
def d32 : Row := [sq 2872404150 2872404150 273908250]
def d33 : Row := [sq 2193033150 2583769650 273908250]
def d34 : Row := [sq 2872404150 2583769650 273908250]
def d35 : Row := [sq 0 846199200 762692700]
def d36 : Row := [sq 846199200 846199200 762692700]
def d37 : Row := [sq 0 0 846199200]
def d38 : Row := [sq 0 762692700 846199200]
def d39 : Row := [sq 2193033150 2193033150 953279250]
def d40 : Row := [sq 2193033150 1630490400 953279250]
def e0 : Entry := ⟨[sq 1372290150 1667796900 236601750,sq 2840006400 1630490400 306306000] ++ d0 ++ d4 ++ d16 ++ d24 ++ d35 ++ d37 ++ d39,0,r0,⟨false,false,false⟩,[(r0,[0,1,2,3])]⟩
def e1 : Entry := ⟨[sq 2230339650 1667796900 236601750,sq 2840006400 1630490400 306306000] ++ d1 ++ d4 ++ d16 ++ d25 ++ d35 ++ d37 ++ d39,0,r0,⟨true,false,false⟩,[(r0,[1,0,3,2])]⟩
def e2 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d4 ++ d16 ++ d26 ++ d35 ++ d37 ++ d39,0,r0,⟨true,true,false⟩,[(r0,[2,3,0,1]),(r1,[2,4,5,6]),(r2,[2,7,5,8]),(r3,[2,9,10,11]),(r4,[2,9,12,13])]⟩
def e3 : Entry := ⟨[sq 2230339650 1372290150 236601750,sq 2840006400 1630490400 306306000] ++ d3 ++ d4 ++ d16 ++ d27 ++ d35 ++ d37 ++ d39,0,r0,⟨true,false,false⟩,[(r0,[3,2,1,0])]⟩
def e4 : Entry := ⟨[sq 0 1372290150 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d5 ++ d16 ++ d26 ++ d36 ++ d37 ++ d39,1,r1,⟨true,false,false⟩,[(r1,[4,2,6,5]),(r3,[4,18,19,20]),(r4,[4,18,21,22]),(r5,[4,14,15,16]),(r6,[4,14,6,17])]⟩
def e5 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d6 ++ d16 ++ d26 ++ d35 ++ d37 ++ d39,0,r1,⟨true,true,false⟩,[(r1,[5,6,2,4]),(r2,[5,8,2,7]),(r3,[5,23,24,25]),(r4,[5,23,26,27])]⟩
def e6 : Entry := ⟨[sq 0 846199200 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d7 ++ d16 ++ d26 ++ d36 ++ d37 ++ d39,0,r1,⟨true,false,false⟩,[(r1,[6,5,4,2]),(r3,[6,30,31,32]),(r4,[6,30,33,34]),(r5,[6,17,28,29]),(r6,[6,17,4,14])]⟩
def e7 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d8 ++ d16 ++ d26 ++ d35 ++ d37 ++ d39,1,r2,⟨true,true,false⟩,[(r1,[7,14,8,17]),(r2,[7,2,8,5]),(r3,[7,35,36,37]),(r4,[7,35,38,39])]⟩
def e8 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d9 ++ d16 ++ d26 ++ d35 ++ d37 ++ d39,0,r1,⟨false,true,false⟩,[(r1,[8,17,7,14]),(r2,[8,5,7,2]),(r3,[8,40,41,42]),(r4,[8,40,43,44])]⟩
def e9 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d4 ++ d17 ++ d28 ++ d35 ++ d37 ++ d39,6,r3,⟨true,false,false⟩,[(r1,[9,18,23,30]),(r2,[9,35,23,40]),(r3,[9,2,11,10]),(r4,[9,2,13,12])]⟩
def e10 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d4 ++ d18 ++ d29 ++ d35 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[10,19,24,31]),(r2,[10,36,24,41]),(r3,[10,11,2,9]),(r4,[10,11,45,46])]⟩
def e11 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d4 ++ d19 ++ d30 ++ d35 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[11,20,25,32]),(r2,[11,37,25,42]),(r3,[11,10,9,2]),(r4,[11,10,46,45])]⟩
def e12 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d4 ++ d20 ++ d31 ++ d35 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[12,21,26,33]),(r2,[12,38,26,43]),(r4,[12,13,2,9]),(r7,[12,13,45,46])]⟩
def e13 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d4 ++ d21 ++ d32 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[13,22,27,34]),(r2,[13,39,27,44]),(r4,[13,12,9,2]),(r7,[13,12,46,45])]⟩
def e14 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d10 ++ d16 ++ d26 ++ d36 ++ d37 ++ d39,5,r1,⟨true,true,false⟩,[(r1,[14,7,17,8]),(r3,[14,47,48,49]),(r4,[14,47,50,51]),(r5,[14,4,16,15]),(r6,[14,4,17,6])]⟩
def e15 : Entry := ⟨[sq 0 0 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d11 ++ d16 ++ d26 ++ d36 ++ d38 ++ d39,0,r5,⟨true,true,false⟩,[(r3,[15,52,53,54]),(r4,[15,52,55,56]),(r5,[15,16,4,14]),(r8,[15,16,28,29])]⟩
def e16 : Entry := ⟨[sq 609597450 0 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d12 ++ d16 ++ d26 ++ d36 ++ d38 ++ d39,0,r5,⟨true,false,false⟩,[(r3,[16,57,58,59]),(r4,[16,57,60,61]),(r5,[16,15,14,4]),(r8,[16,15,29,28])]⟩
def e17 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d13 ++ d16 ++ d26 ++ d36 ++ d37 ++ d39,2,r1,⟨false,true,false⟩,[(r1,[17,8,14,7]),(r3,[17,62,63,64]),(r4,[17,62,65,66]),(r5,[17,6,29,28]),(r6,[17,6,14,4])]⟩
def e18 : Entry := ⟨[sq 0 1372290150 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d5 ++ d17 ++ d28 ++ d36 ++ d37 ++ d39,8,r1,⟨true,false,false⟩,[(r1,[18,9,30,23]),(r3,[18,4,20,19]),(r4,[18,4,22,21]),(r5,[18,47,52,57]),(r6,[18,47,30,62])]⟩
def e19 : Entry := ⟨[sq 0 1372290150 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d5 ++ d18 ++ d29 ++ d36 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[19,10,31,24]),(r3,[19,20,4,18]),(r4,[19,20,67,68]),(r5,[19,48,53,58]),(r6,[19,48,31,63])]⟩
def e20 : Entry := ⟨[sq 0 1372290150 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d5 ++ d19 ++ d30 ++ d36 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[20,11,32,25]),(r3,[20,19,18,4]),(r4,[20,19,68,67]),(r5,[20,49,54,59]),(r6,[20,49,32,64])]⟩
def e21 : Entry := ⟨[sq 0 1372290150 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d5 ++ d20 ++ d31 ++ d36 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[21,12,33,26]),(r4,[21,22,4,18]),(r5,[21,50,55,60]),(r6,[21,50,33,65]),(r7,[21,22,67,68])]⟩
def e22 : Entry := ⟨[sq 0 1372290150 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d5 ++ d21 ++ d32 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[22,13,34,27]),(r4,[22,21,18,4]),(r5,[22,51,56,61]),(r6,[22,51,34,66]),(r7,[22,21,68,67])]⟩
def e23 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d6 ++ d17 ++ d28 ++ d35 ++ d37 ++ d39,4,r1,⟨true,true,false⟩,[(r1,[23,30,9,18]),(r2,[23,40,9,35]),(r3,[23,5,25,24]),(r4,[23,5,27,26])]⟩
def e24 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d6 ++ d18 ++ d29 ++ d35 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[24,31,10,19]),(r2,[24,41,10,36]),(r3,[24,25,5,23]),(r4,[24,25,69,70])]⟩
def e25 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d6 ++ d19 ++ d30 ++ d35 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[25,32,11,20]),(r2,[25,42,11,37]),(r3,[25,24,23,5]),(r4,[25,24,70,69])]⟩
def e26 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d6 ++ d20 ++ d31 ++ d35 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[26,33,12,21]),(r2,[26,43,12,38]),(r4,[26,27,5,23]),(r7,[26,27,69,70])]⟩
def e27 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d6 ++ d21 ++ d32 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[27,34,13,22]),(r2,[27,44,13,39]),(r4,[27,26,23,5]),(r7,[27,26,70,69])]⟩
def e28 : Entry := ⟨[sq 0 526090950 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d14 ++ d16 ++ d26 ++ d36 ++ d38 ++ d39,10,r5,⟨true,true,false⟩,[(r3,[28,71,72,73]),(r4,[28,71,74,75]),(r5,[28,29,6,17]),(r8,[28,29,15,16])]⟩
def e29 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2840006400 1630490400 306306000] ++ d2 ++ d15 ++ d16 ++ d26 ++ d36 ++ d38 ++ d39,0,r5,⟨true,false,false⟩,[(r3,[29,76,77,78]),(r4,[29,76,79,80]),(r5,[29,28,17,6]),(r8,[29,28,16,15])]⟩
def e30 : Entry := ⟨[sq 0 846199200 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d7 ++ d17 ++ d28 ++ d36 ++ d37 ++ d39,6,r1,⟨true,false,false⟩,[(r1,[30,23,18,9]),(r3,[30,6,32,31]),(r4,[30,6,34,33]),(r5,[30,62,71,76]),(r6,[30,62,18,47])]⟩
def e31 : Entry := ⟨[sq 0 846199200 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d7 ++ d18 ++ d29 ++ d36 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[31,24,19,10]),(r3,[31,32,6,30]),(r4,[31,32,81,82]),(r5,[31,63,72,77]),(r6,[31,63,19,48])]⟩
def e32 : Entry := ⟨[sq 0 846199200 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d7 ++ d19 ++ d30 ++ d36 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[32,25,20,11]),(r3,[32,31,30,6]),(r4,[32,31,82,81]),(r5,[32,64,73,78]),(r6,[32,64,20,49])]⟩
def e33 : Entry := ⟨[sq 0 846199200 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d7 ++ d20 ++ d31 ++ d36 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[33,26,21,12]),(r4,[33,34,6,30]),(r5,[33,65,74,79]),(r6,[33,65,21,50]),(r7,[33,34,81,82])]⟩
def e34 : Entry := ⟨[sq 0 846199200 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d7 ++ d21 ++ d32 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[34,27,22,13]),(r4,[34,33,30,6]),(r5,[34,66,75,80]),(r6,[34,66,22,51]),(r7,[34,33,82,81])]⟩
def e35 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d8 ++ d17 ++ d28 ++ d35 ++ d37 ++ d39,11,r2,⟨true,true,false⟩,[(r1,[35,47,40,62]),(r2,[35,9,40,23]),(r3,[35,7,37,36]),(r4,[35,7,39,38])]⟩
def e36 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d8 ++ d18 ++ d29 ++ d35 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[36,48,41,63]),(r2,[36,10,41,24]),(r3,[36,37,7,35]),(r4,[36,37,83,84])]⟩
def e37 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d8 ++ d19 ++ d30 ++ d35 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[37,49,42,64]),(r2,[37,11,42,25]),(r3,[37,36,35,7]),(r4,[37,36,84,83])]⟩
def e38 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d8 ++ d20 ++ d31 ++ d35 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[38,50,43,65]),(r2,[38,12,43,26]),(r4,[38,39,7,35]),(r7,[38,39,83,84])]⟩
def e39 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d8 ++ d21 ++ d32 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[39,51,44,66]),(r2,[39,13,44,27]),(r4,[39,38,35,7]),(r7,[39,38,84,83])]⟩
def e40 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d9 ++ d17 ++ d28 ++ d35 ++ d37 ++ d39,4,r1,⟨false,true,false⟩,[(r1,[40,62,35,47]),(r2,[40,23,35,9]),(r3,[40,8,42,41]),(r4,[40,8,44,43])]⟩
def e41 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d9 ++ d18 ++ d29 ++ d35 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[41,63,36,48]),(r2,[41,24,36,10]),(r3,[41,42,8,40]),(r4,[41,42,85,86])]⟩
def e42 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d9 ++ d19 ++ d30 ++ d35 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[42,64,37,49]),(r2,[42,25,37,11]),(r3,[42,41,40,8]),(r4,[42,41,86,85])]⟩
def e43 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d9 ++ d20 ++ d31 ++ d35 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[43,65,38,50]),(r2,[43,26,38,12]),(r4,[43,44,8,40]),(r7,[43,44,85,86])]⟩
def e44 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d9 ++ d21 ++ d32 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[44,66,39,51]),(r2,[44,27,39,13]),(r4,[44,43,40,8]),(r7,[44,43,86,85])]⟩
def e45 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d4 ++ d22 ++ d33 ++ d35 ++ d37 ++ d40,31,r7,⟨true,true,false⟩,[(r1,[45,67,69,81]),(r2,[45,83,69,85]),(r4,[45,46,10,11]),(r7,[45,46,12,13])]⟩
def e46 : Entry := ⟨[sq 1372290150 1372290150 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d4 ++ d23 ++ d34 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[46,68,70,82]),(r2,[46,84,70,86]),(r4,[46,45,11,10]),(r7,[46,45,13,12])]⟩
def e47 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d10 ++ d17 ++ d28 ++ d36 ++ d37 ++ d39,6,r1,⟨true,true,false⟩,[(r1,[47,35,62,40]),(r3,[47,14,49,48]),(r4,[47,14,51,50]),(r5,[47,18,57,52]),(r6,[47,18,62,30])]⟩
def e48 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d10 ++ d18 ++ d29 ++ d36 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[48,36,63,41]),(r3,[48,49,14,47]),(r4,[48,49,87,88]),(r5,[48,19,58,53]),(r6,[48,19,63,31])]⟩
def e49 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d10 ++ d19 ++ d30 ++ d36 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[49,37,64,42]),(r3,[49,48,47,14]),(r4,[49,48,88,87]),(r5,[49,20,59,54]),(r6,[49,20,64,32])]⟩
def e50 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d10 ++ d20 ++ d31 ++ d36 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[50,38,65,43]),(r4,[50,51,14,47]),(r5,[50,21,60,55]),(r6,[50,21,65,33]),(r7,[50,51,87,88])]⟩
def e51 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d10 ++ d21 ++ d32 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[51,39,66,44]),(r4,[51,50,47,14]),(r5,[51,22,61,56]),(r6,[51,22,66,34]),(r7,[51,50,88,87])]⟩
def e52 : Entry := ⟨[sq 0 0 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d11 ++ d17 ++ d28 ++ d36 ++ d38 ++ d39,4,r5,⟨true,true,false⟩,[(r3,[52,15,54,53]),(r4,[52,15,56,55]),(r5,[52,57,18,47]),(r8,[52,57,71,76])]⟩
def e53 : Entry := ⟨[sq 0 0 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d11 ++ d18 ++ d29 ++ d36 ++ d38 ++ d39,0,r3,⟨true,true,false⟩,[(r3,[53,54,15,52]),(r4,[53,54,89,90]),(r5,[53,58,19,48]),(r8,[53,58,72,77])]⟩
def e54 : Entry := ⟨[sq 0 0 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d11 ++ d19 ++ d30 ++ d36 ++ d38 ++ d39,0,r3,⟨true,false,false⟩,[(r3,[54,53,52,15]),(r4,[54,53,90,89]),(r5,[54,59,20,49]),(r8,[54,59,73,78])]⟩
def e55 : Entry := ⟨[sq 0 0 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d11 ++ d20 ++ d31 ++ d36 ++ d38 ++ d40,2,r4,⟨true,true,false⟩,[(r4,[55,56,15,52]),(r5,[55,60,21,50]),(r7,[55,56,89,90]),(r8,[55,60,74,79])]⟩
def e56 : Entry := ⟨[sq 0 0 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d11 ++ d21 ++ d32 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[56,55,52,15]),(r5,[56,61,22,51]),(r7,[56,55,90,89]),(r8,[56,61,75,80])]⟩
def e57 : Entry := ⟨[sq 609597450 0 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d12 ++ d17 ++ d28 ++ d36 ++ d38 ++ d39,4,r5,⟨true,false,false⟩,[(r3,[57,16,59,58]),(r4,[57,16,61,60]),(r5,[57,52,47,18]),(r8,[57,52,76,71])]⟩
def e58 : Entry := ⟨[sq 609597450 0 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d12 ++ d18 ++ d29 ++ d36 ++ d38 ++ d39,0,r3,⟨true,true,false⟩,[(r3,[58,59,16,57]),(r4,[58,59,91,92]),(r5,[58,53,48,19]),(r8,[58,53,77,72])]⟩
def e59 : Entry := ⟨[sq 609597450 0 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d12 ++ d19 ++ d30 ++ d36 ++ d38 ++ d39,0,r3,⟨true,false,false⟩,[(r3,[59,58,57,16]),(r4,[59,58,92,91]),(r5,[59,54,49,20]),(r8,[59,54,78,73])]⟩
def e60 : Entry := ⟨[sq 609597450 0 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d12 ++ d20 ++ d31 ++ d36 ++ d38 ++ d40,2,r4,⟨true,true,false⟩,[(r4,[60,61,16,57]),(r5,[60,55,50,21]),(r7,[60,61,91,92]),(r8,[60,55,79,74])]⟩
def e61 : Entry := ⟨[sq 609597450 0 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d12 ++ d21 ++ d32 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[61,60,57,16]),(r5,[61,56,51,22]),(r7,[61,60,92,91]),(r8,[61,56,80,75])]⟩
def e62 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d13 ++ d17 ++ d28 ++ d36 ++ d37 ++ d39,14,r1,⟨false,true,false⟩,[(r1,[62,40,47,35]),(r3,[62,17,64,63]),(r4,[62,17,66,65]),(r5,[62,30,76,71]),(r6,[62,30,47,18])]⟩
def e63 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d13 ++ d18 ++ d29 ++ d36 ++ d37 ++ d39,0,r3,⟨true,true,false⟩,[(r1,[63,41,48,36]),(r3,[63,64,17,62]),(r4,[63,64,93,94]),(r5,[63,31,77,72]),(r6,[63,31,48,19])]⟩
def e64 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d13 ++ d19 ++ d30 ++ d36 ++ d37 ++ d39,0,r3,⟨true,false,false⟩,[(r1,[64,42,49,37]),(r3,[64,63,62,17]),(r4,[64,63,94,93]),(r5,[64,32,78,73]),(r6,[64,32,49,20])]⟩
def e65 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d13 ++ d20 ++ d31 ++ d36 ++ d37 ++ d40,2,r4,⟨true,true,false⟩,[(r1,[65,43,50,38]),(r4,[65,66,17,62]),(r5,[65,33,79,74]),(r6,[65,33,50,21]),(r7,[65,66,93,94])]⟩
def e66 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d13 ++ d21 ++ d32 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[66,44,51,39]),(r4,[66,65,62,17]),(r5,[66,34,80,75]),(r6,[66,34,51,22]),(r7,[66,65,94,93])]⟩
def e67 : Entry := ⟨[sq 0 1372290150 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d5 ++ d22 ++ d33 ++ d36 ++ d37 ++ d40,21,r1,⟨true,false,false⟩,[(r1,[67,45,81,69]),(r4,[67,68,19,20]),(r5,[67,87,89,91]),(r6,[67,87,81,93]),(r7,[67,68,21,22])]⟩
def e68 : Entry := ⟨[sq 0 1372290150 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d5 ++ d23 ++ d34 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[68,46,82,70]),(r4,[68,67,20,19]),(r5,[68,88,90,92]),(r6,[68,88,82,94]),(r7,[68,67,22,21])]⟩
def e69 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d6 ++ d22 ++ d33 ++ d35 ++ d37 ++ d40,1,r1,⟨true,true,false⟩,[(r1,[69,81,45,67]),(r2,[69,85,45,83]),(r4,[69,70,24,25]),(r7,[69,70,26,27])]⟩
def e70 : Entry := ⟨[sq 1372290150 846199200 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d6 ++ d23 ++ d34 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[70,82,46,68]),(r2,[70,86,46,84]),(r4,[70,69,25,24]),(r7,[70,69,27,26])]⟩
def e71 : Entry := ⟨[sq 0 526090950 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d14 ++ d17 ++ d28 ++ d36 ++ d38 ++ d39,8,r5,⟨true,true,false⟩,[(r3,[71,28,73,72]),(r4,[71,28,75,74]),(r5,[71,76,30,62]),(r8,[71,76,52,57])]⟩
def e72 : Entry := ⟨[sq 0 526090950 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d14 ++ d18 ++ d29 ++ d36 ++ d38 ++ d39,0,r3,⟨true,true,false⟩,[(r3,[72,73,28,71]),(r4,[72,73,95,96]),(r5,[72,77,31,63]),(r8,[72,77,53,58])]⟩
def e73 : Entry := ⟨[sq 0 526090950 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d14 ++ d19 ++ d30 ++ d36 ++ d38 ++ d39,0,r3,⟨true,false,false⟩,[(r3,[73,72,71,28]),(r4,[73,72,96,95]),(r5,[73,78,32,64]),(r8,[73,78,54,59])]⟩
def e74 : Entry := ⟨[sq 0 526090950 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d14 ++ d20 ++ d31 ++ d36 ++ d38 ++ d40,2,r4,⟨true,true,false⟩,[(r4,[74,75,28,71]),(r5,[74,79,33,65]),(r7,[74,75,95,96]),(r8,[74,79,55,60])]⟩
def e75 : Entry := ⟨[sq 0 526090950 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d14 ++ d21 ++ d32 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[75,74,71,28]),(r5,[75,80,34,66]),(r7,[75,74,96,95]),(r8,[75,80,56,61])]⟩
def e76 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2193033150 1630490400 306306000] ++ d2 ++ d15 ++ d17 ++ d28 ++ d36 ++ d38 ++ d39,4,r5,⟨true,false,false⟩,[(r3,[76,29,78,77]),(r4,[76,29,80,79]),(r5,[76,71,62,30]),(r8,[76,71,57,52])]⟩
def e77 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2840006400 1886727150 306306000] ++ d2 ++ d15 ++ d18 ++ d29 ++ d36 ++ d38 ++ d39,0,r3,⟨true,true,false⟩,[(r3,[77,78,29,76]),(r4,[77,78,97,98]),(r5,[77,72,63,31]),(r8,[77,72,58,53])]⟩
def e78 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2193033150 1886727150 306306000] ++ d2 ++ d15 ++ d19 ++ d30 ++ d36 ++ d38 ++ d39,0,r3,⟨true,false,false⟩,[(r3,[78,77,76,29]),(r4,[78,77,98,97]),(r5,[78,73,64,32]),(r8,[78,73,59,54])]⟩
def e79 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2840006400 2840006400 306306000] ++ d2 ++ d15 ++ d20 ++ d31 ++ d36 ++ d38 ++ d40,2,r4,⟨true,true,false⟩,[(r4,[79,80,29,76]),(r5,[79,74,65,33]),(r7,[79,80,97,98]),(r8,[79,74,60,55])]⟩
def e80 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2193033150 2840006400 306306000] ++ d2 ++ d15 ++ d21 ++ d32 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[80,79,76,29]),(r5,[80,75,66,34]),(r7,[80,79,98,97]),(r8,[80,75,61,56])]⟩
def e81 : Entry := ⟨[sq 0 846199200 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d7 ++ d22 ++ d33 ++ d36 ++ d37 ++ d40,11,r1,⟨true,false,false⟩,[(r1,[81,69,67,45]),(r4,[81,82,31,32]),(r5,[81,93,95,97]),(r6,[81,93,67,87]),(r7,[81,82,33,34])]⟩
def e82 : Entry := ⟨[sq 0 846199200 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d7 ++ d23 ++ d34 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[82,70,68,46]),(r4,[82,81,32,31]),(r5,[82,94,96,98]),(r6,[82,94,68,88]),(r7,[82,81,34,33])]⟩
def e83 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d8 ++ d22 ++ d33 ++ d35 ++ d37 ++ d40,13,r2,⟨true,true,false⟩,[(r1,[83,87,85,93]),(r2,[83,45,85,69]),(r4,[83,84,36,37]),(r7,[83,84,38,39])]⟩
def e84 : Entry := ⟨[sq 762692700 1372290150 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d8 ++ d23 ++ d34 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[84,88,86,94]),(r2,[84,46,86,70]),(r4,[84,83,37,36]),(r7,[84,83,39,38])]⟩
def e85 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d9 ++ d22 ++ d33 ++ d35 ++ d37 ++ d40,1,r1,⟨false,true,false⟩,[(r1,[85,93,83,87]),(r2,[85,69,83,45]),(r4,[85,86,41,42]),(r7,[85,86,43,44])]⟩
def e86 : Entry := ⟨[sq 762692700 846199200 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d9 ++ d23 ++ d34 ++ d35 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[86,94,84,88]),(r2,[86,70,84,46]),(r4,[86,85,42,41]),(r7,[86,85,44,43])]⟩
def e87 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d10 ++ d22 ++ d33 ++ d36 ++ d37 ++ d40,1,r1,⟨true,true,false⟩,[(r1,[87,83,93,85]),(r4,[87,88,48,49]),(r5,[87,67,91,89]),(r6,[87,67,93,81]),(r7,[87,88,50,51])]⟩
def e88 : Entry := ⟨[sq 609597450 1372290150 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d10 ++ d23 ++ d34 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[88,84,94,86]),(r4,[88,87,49,48]),(r5,[88,68,92,90]),(r6,[88,68,94,82]),(r7,[88,87,51,50])]⟩
def e89 : Entry := ⟨[sq 0 0 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d11 ++ d22 ++ d33 ++ d36 ++ d38 ++ d40,1,r5,⟨true,true,false⟩,[(r4,[89,90,53,54]),(r5,[89,91,67,87]),(r7,[89,90,55,56]),(r8,[89,91,95,97])]⟩
def e90 : Entry := ⟨[sq 0 0 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d11 ++ d23 ++ d34 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[90,89,54,53]),(r5,[90,92,68,88]),(r7,[90,89,56,55]),(r8,[90,92,96,98])]⟩
def e91 : Entry := ⟨[sq 609597450 0 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d12 ++ d22 ++ d33 ++ d36 ++ d38 ++ d40,1,r5,⟨true,false,false⟩,[(r4,[91,92,58,59]),(r5,[91,89,87,67]),(r7,[91,92,60,61]),(r8,[91,89,97,95])]⟩
def e92 : Entry := ⟨[sq 609597450 0 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d12 ++ d23 ++ d34 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[92,91,59,58]),(r5,[92,90,88,68]),(r7,[92,91,61,60]),(r8,[92,90,98,96])]⟩
def e93 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d13 ++ d22 ++ d33 ++ d36 ++ d37 ++ d40,5,r1,⟨false,true,false⟩,[(r1,[93,85,87,83]),(r4,[93,94,63,64]),(r5,[93,81,97,95]),(r6,[93,81,87,67]),(r7,[93,94,65,66])]⟩
def e94 : Entry := ⟨[sq 609597450 846199200 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d13 ++ d23 ++ d34 ++ d36 ++ d37 ++ d40,0,r4,⟨true,false,false⟩,[(r1,[94,86,88,84]),(r4,[94,93,64,63]),(r5,[94,82,98,96]),(r6,[94,82,88,68]),(r7,[94,93,66,65])]⟩
def e95 : Entry := ⟨[sq 0 526090950 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d14 ++ d22 ++ d33 ++ d36 ++ d38 ++ d40,1,r5,⟨true,true,false⟩,[(r4,[95,96,72,73]),(r5,[95,97,81,93]),(r7,[95,96,74,75]),(r8,[95,97,89,91])]⟩
def e96 : Entry := ⟨[sq 0 526090950 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d14 ++ d23 ++ d34 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[96,95,73,72]),(r5,[96,98,82,94]),(r7,[96,95,75,74]),(r8,[96,98,90,92])]⟩
def e97 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2840006400 2583769650 306306000] ++ d2 ++ d15 ++ d22 ++ d33 ++ d36 ++ d38 ++ d40,1,r5,⟨true,false,false⟩,[(r4,[97,98,77,78]),(r5,[97,95,93,81]),(r7,[97,98,79,80]),(r8,[97,95,91,89])]⟩
def e98 : Entry := ⟨[sq 609597450 526090950 236601750,sq 2193033150 2583769650 306306000] ++ d2 ++ d15 ++ d23 ++ d34 ++ d36 ++ d38 ++ d40,0,r4,⟨true,false,false⟩,[(r4,[98,97,78,77]),(r5,[98,96,94,82]),(r7,[98,97,80,79]),(r8,[98,96,92,90])]⟩
def tail : List Entry := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14] ++
  [e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28] ++
  [e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42] ++
  [e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56] ++
  [e57,e58,e59,e60,e61,e62,e63,e64,e65,e66,e67,e68,e69,e70] ++
  [e71,e72,e73,e74,e75,e76,e77,e78,e79,e80,e81,e82,e83,e84] ++
  [e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98]
def table : List Entry := e0 :: tail
def states : List Row := table.map Entry.tiles

theorem sized : table.length = 99 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem initial : rootOK side (base ++ e0.tiles) = true := by decide +kernel

theorem proper : legalB side base e0.tiles e0.region = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem paths : reached side base [e0.tiles] tail = true := by decide +kernel

theorem loc : pinB side base pin = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem diff : distB table = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b3 : [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b4 : [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b5 : [e60,e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b6 : [e72,e73,e74,e75,e76,e77,e78,e79,e80,e81,e82,e83].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b7 : [e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem b8 : [e96,e97,e98].all (pass side base states) = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem chunks (p : Entry → Bool)
    (hb0 : [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11].all p = true)
    (hb1 : [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23].all p = true)
    (hb2 : [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35].all p = true)
    (hb3 : [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47].all p = true)
    (hb4 : [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59].all p = true)
    (hb5 : [e60,e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71].all p = true)
    (hb6 : [e72,e73,e74,e75,e76,e77,e78,e79,e80,e81,e82,e83].all p = true)
    (hb7 : [e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95].all p = true)
    (hb8 : [e96,e97,e98].all p = true) :
    table.all p = true :=
  transport_all p table
    (m := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] ++ [e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23] ++ [e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35] ++ [e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47] ++ [e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59] ++ [e60,e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71] ++ [e72,e73,e74,e75,e76,e77,e78,e79,e80,e81,e82,e83] ++ [e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95] ++ [e96,e97,e98])
    (join_all (join_all (join_all (join_all (join_all (join_all (join_all (join_all (hb0) hb1) hb2) hb3) hb4) hb5) hb6) hb7) hb8) rfl

theorem verified : table.all (pass side base states) = true :=
  chunks (pass side base states) b0 b1 b2 b3 b4 b5 b6 b7 b8

theorem certificate : Realizes 99 :=
  finish (first := e0) (es := tail) sized initial proper paths loc diff verified

end Ex99

end SquaredBoards

theorem OMA.solution : type_of% @OMA.S_oeis_a319926.main := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SquaredBoards.Ex14.certificate
  · exact SquaredBoards.Ex21.certificate
  · exact SquaredBoards.Ex22.certificate
  · exact SquaredBoards.Ex33.certificate
  · exact SquaredBoards.Ex42.certificate
  · exact SquaredBoards.Ex44.certificate
  · exact SquaredBoards.Ex66.certificate
  · exact SquaredBoards.Ex99.certificate
