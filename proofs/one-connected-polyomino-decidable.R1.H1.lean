import OMAReductions.R_one_connected_polyomino_decidable_R1

-- Step one-connected-polyomino-decidable.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420772
-- Source: Demaine and Langerman, https://arxiv.org/abs/2612.35666, p. 4 (parent question)

/-!
# An enclosed pocket obstructs even a finite cover

For any reference point, a farthest cell of the pocket has a neighbor
even farther away. That neighbor must lie in the enclosing tile.
Use this fact first to keep the pocket in the tested square and then
twice to show its Manhattan diameter is smaller than the tile's.
A different copy entering the pocket cannot escape by an edge path.
-/

open OMA.S_one_connected_polyomino_decidable

namespace OMA.PolyominoPocket

abbrev Placement := Fin 8 × Cell

def point (t : Placement) (p : Cell) : Cell := sym t.1 p + t.2

def covers (P : List Cell) (t : Placement) (x : Cell) : Prop :=
  x - t.2 ∈ P.map (sym t.1)

def gap (p q : Cell) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

variable {P : List Cell} {t u : Placement} {x y : Cell}

lemma covers_iff : covers P t x ↔ ∃ p ∈ P, point t p = x := by
  unfold covers
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, by rw [point, h, sub_add_cancel]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by rw [point, add_sub_cancel_right]⟩

lemma gap_comm (p q : Cell) : gap p q = gap q p := by
  unfold gap
  omega

lemma gap_point (t : Placement) (p q : Cell) :
    gap (point t p) (point t q) = gap p q := by
  simp only [gap, point, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  simp only [sym]
  split_ifs <;> (try dsimp) <;> omega

lemma point_injective (t : Placement) : Function.Injective (point t) := by
  intro p q eq
  have h := gap_point t p q
  rw [eq] at h
  simp only [gap, sub_self, Int.natAbs_zero] at h
  exact Prod.ext (by omega) (by omega)

lemma point_surjective (t : Placement) : Function.Surjective (point t) := by
  intro z
  let x := z - t.2
  let a := if t.1.val % 2 = 1 then -x.1 else x.1
  let b := if t.1.val / 2 % 2 = 1 then -x.2 else x.2
  let p : Cell := if t.1.val / 4 = 1 then (b, a) else (a, b)
  have h : sym t.1 p = x := by
    simp only [sym, p, a, b]
    split_ifs <;> simp
  exact ⟨p, by rw [point, h]; exact sub_add_cancel _ _⟩

/-- Move horizontally away from z, choosing either direction at a tie. -/
lemma farther (z p : Cell) : ∃ q, adj p q ∧ gap z p < gap z q := by
  by_cases h : z.1 ≤ p.1
  · exact ⟨(p.1 + 1, p.2), by unfold adj; dsimp; omega, by unfold gap; dsimp; omega⟩
  · exact ⟨(p.1 - 1, p.2), by unfold adj; dsimp; omega, by unfold gap; dsimp; omega⟩

/-- From any reference point, some boundary cell beats the entire pocket. -/
lemma beyond (B : Finset Cell) (ne : B.Nonempty) (wall : Cell → Prop)
    (closed : ∀ x ∈ B, ∀ y, adj x y → y ∈ B ∨ wall y) (z : Cell) :
    ∃ y, wall y ∧ ∀ x ∈ B, gap z x < gap z y := by
  obtain ⟨p, hp, best⟩ := B.exists_max_image (gap z) ne
  obtain ⟨q, step, lt⟩ := farther z p
  have out : q ∉ B := fun h => (best q h).not_gt lt
  exact ⟨q, (closed p hp q step).resolve_left out, fun x hx => lt_of_le_of_lt (best x hx) lt⟩

/-- Move the pocket with a tile. Its only exits still enter that tile. -/
lemma transport (A : Finset Cell) (ne : A.Nonempty)
    (pocket : ∀ a ∈ A, a ∉ P ∧ ∀ b, adj a b → b ∈ A ∨ b ∈ P) (t : Placement) :
    ∃ B : Finset Cell, B.Nonempty ∧ (∀ x ∈ B, ¬ covers P t x) ∧
      ∀ x ∈ B, ∀ y, adj x y → y ∈ B ∨ covers P t y := by
  refine ⟨A.image (point t), ne.image _, ?_, ?_⟩
  · intro x hx h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp, eq⟩ := covers_iff.mp h
    exact (pocket a ha).1 ((point_injective t eq) ▸ hp)
  · intro x hx y step
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, rfl⟩ := point_surjective t y
    change gap (point t a) (point t b) = 1 at step
    rw [gap_point] at step
    rcases (pocket a ha).2 b step with hb | hb
    · exact Or.inl (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    · exact Or.inr (covers_iff.mpr ⟨b, hb, rfl⟩)

/-- Any disjoint connected copy that touches the pocket lies wholly inside.
Only disjointness from the enclosing tile is needed. -/
lemma trapped (B : Finset Cell) (conn : Connected P)
    (closed : ∀ x ∈ B, ∀ y, adj x y → y ∈ B ∨ covers P t y)
    (avoid : ∀ y, covers P t y → covers P u y → False)
    (hx : x ∈ B) (hit : covers P u x) : ∀ y, covers P u y → y ∈ B := by
  obtain ⟨p, hp, rfl⟩ := covers_iff.mp hit
  intro y hy
  obtain ⟨q, hq, rfl⟩ := covers_iff.mp hy
  have stay {r} (path : Reach P p r) : point u r ∈ B := by
    induction path with
    | refl _ => exact hx
    | @tail a b _ step hb ih =>
      have edge : gap (point u a) (point u b) = 1 := (gap_point u a b).trans step
      exact (closed _ ih _ edge).resolve_right fun bad =>
        avoid _ bad (covers_iff.mpr ⟨b, hb, rfl⟩)
  exact stay (conn.2 _ hp _ hq)

/-- Apply the boundary estimate twice, once for each endpoint of a
diameter of B. A congruent copy would preserve the larger distance. -/
lemma too_small (B : Finset Cell) (ne : B.Nonempty)
    (closed : ∀ x ∈ B, ∀ y, adj x y → y ∈ B ∨ covers P t y)
    (inside : ∀ y, covers P u y → y ∈ B) : False := by
  obtain ⟨⟨a, b⟩, mem, best⟩ :=
    (B ×ˢ B).exists_max_image (fun r => gap r.1 r.2) (ne.product ne)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp mem
  obtain ⟨x, hx, far⟩ := beyond B ne _ closed a
  obtain ⟨y, hy, farther'⟩ := beyond B ne _ closed x
  have large : gap a b < gap x y := by
    calc
      gap a b < gap a x := far b hb
      _ = gap x a := gap_comm a x
      _ < gap x y := farther' a ha
  obtain ⟨p, hp, rfl⟩ := covers_iff.mp hx
  obtain ⟨q, hq, rfl⟩ := covers_iff.mp hy
  have hu (r : Cell) (hr : r ∈ P) : point u r ∈ B :=
    inside _ (covers_iff.mpr ⟨r, hr, rfl⟩)
  have small : gap (point u p) (point u q) ≤ gap a b :=
    best (point u p, point u q) (Finset.mem_product.mpr ⟨hu p hp, hu q hq⟩)
  rw [gap_point] at large small
  exact large.not_ge small

/-- Two cells of one tile are at most twice its coordinate budget apart. -/
lemma bounded (hx : covers P t x) (hy : covers P t y) :
    gap x y ≤ 2 * P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0 := by
  have bx := OMA.R_one_connected_polyomino_decidable_R1.radius_bound P t.1 (x - t.2) hx
  have by' := OMA.R_one_connected_polyomino_decidable_R1.radius_bound P t.1 (y - t.2) hy
  simp only [Prod.fst_sub, Prod.snd_sub] at bx by'
  unfold gap
  omega

end OMA.PolyominoPocket

open OMA.PolyominoPocket

theorem OMA.solution : OMA.R_one_connected_polyomino_decidable_R1.H1 := by
  rintro P _ conn N wide ⟨T, cover⟩ ⟨A, hA, pocket⟩
  let r := P.foldr (fun p n => p.1.natAbs + p.2.natAbs + n) 0
  change 4 * r < N at wide
  let z : Cell := (2 * (r : ℤ), 2 * (r : ℤ))
  let box := (Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N)
  have fits (x : Cell) (h : gap z x ≤ 2 * r) : x ∈ box := by
    simp only [box, Finset.mem_product, Finset.mem_Ico]
    simp only [gap, z] at h
    omega
  obtain ⟨t, ⟨ht, hz⟩, _⟩ := cover z (fits z (by simp [gap]))
  have tile (x : Cell) (hx : covers P t x) : x ∈ box :=
    fits x (bounded (P := P) (t := t) hz hx)
  obtain ⟨B, ne, disjoint, closed⟩ := transport A hA pocket t
  obtain ⟨y, hy, far⟩ := beyond B ne _ closed z
  obtain ⟨x, hx⟩ := ne
  have inBox := fits x ((far x hx).le.trans (bounded (P := P) (t := t) hz hy))
  obtain ⟨u, ⟨hu, hit⟩, _⟩ := cover x inBox
  have avoid (w : Cell) (hw : covers P t w) (hw' : covers P u w) : False := by
    have eq : u = t := (cover w (tile w hw)).unique ⟨hu, hw'⟩ ⟨ht, hw⟩
    exact disjoint x hx (eq ▸ hit)
  exact too_small B ⟨x, hx⟩ closed (trapped B conn closed avoid hx hit)
