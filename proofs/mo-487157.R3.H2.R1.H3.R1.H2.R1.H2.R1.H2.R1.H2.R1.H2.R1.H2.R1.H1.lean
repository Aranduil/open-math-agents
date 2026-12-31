import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER

/-!
# Thin T tiles on an odd square

Use the intersection of the two bars as the junction of each tile.
Some coordinate takes each board value exactly once on the junctions.
Otherwise a cell with both coordinates missing could not be covered.

Project onto that axis. At a position x, all tiles meeting the line
contribute one cell each, with extra cells only from the tile whose
junction is at x. Hence the number of intervals containing x is exactly
the projected width of that tile. Compare this count at the outer two
lines on each side. Only a stem of length one can survive the first
comparison, and a second comparison rules out that length as well.
-/

open OMA.S_mo_487157 Finset

namespace ThinCross

structure Seg where
  lo : ℤ
  mid : ℤ
  hi : ℤ

def Wide (a b : ℤ) (s : Seg) : Prop :=
  (s.mid - s.lo = a ∧ s.hi - s.mid = b) ∨ (s.mid - s.lo = b ∧ s.hi - s.mid = a)

def Stem (c : ℤ) (s : Seg) : Prop :=
  (s.mid = s.lo ∧ s.hi - s.mid = c) ∨ (s.mid = s.hi ∧ s.mid - s.lo = c)

def Paired (a b c : ℤ) (s t : Seg) : Prop :=
  (Wide a b s ∧ Stem c t) ∨ (Stem c s ∧ Wide a b t)

def Cross (P : Finset Cell) (s t : Seg) : Prop :=
  ∀ z : Cell, z ∈ P ↔
    (s.lo ≤ z.1 ∧ z.1 ≤ s.hi ∧ z.2 = t.mid) ∨
    (t.lo ≤ z.2 ∧ z.2 ≤ t.hi ∧ z.1 = s.mid)

def hits {p : ℕ} (f : Fin p → Seg) (x : ℤ) : Finset (Fin p) :=
  univ.filter fun i => (f i).lo ≤ x ∧ x ≤ (f i).hi

def Axis {p : ℕ} (a b c : ℤ) (f : Fin p → Seg) : Prop :=
  (∀ i, Wide a b (f i) ∨ Stem c (f i)) ∧
  (∀ i, 0 ≤ (f i).lo ∧ (f i).hi < (p : ℤ)) ∧
  Function.Injective (fun i => (f i).mid) ∧
  (∀ x : ℤ, 0 ≤ x → x < (p : ℤ) → ∃ i, (f i).mid = x) ∧
  (∀ i, ((hits f (f i).mid).card : ℤ) = (f i).hi - (f i).lo + 1)

private def moveSeg (d e : ℤ) (s : Seg) : Seg :=
  if e = 1 then ⟨d + s.lo, d + s.mid, d + s.hi⟩
  else ⟨d - s.hi, d - s.mid, d - s.lo⟩

private theorem moveWide {a b : ℤ} {s : Seg} (h : Wide a b s) (d e : ℤ) :
    Wide a b (moveSeg d e s) := by
  unfold Wide at *
  unfold moveSeg
  split <;> dsimp <;> omega

private theorem moveStem {c : ℤ} {s : Seg} (h : Stem c s) (d e : ℤ) :
    Stem c (moveSeg d e s) := by
  unfold Stem at *
  unfold moveSeg
  split <;> dsimp <;> omega

private def onPlus (s t : Seg) (z : Cell) : Prop :=
  (s.lo ≤ z.1 ∧ z.1 ≤ s.hi ∧ z.2 = t.mid) ∨
  (t.lo ≤ z.2 ∧ z.2 ≤ t.hi ∧ z.1 = s.mid)

private theorem movePlus (s t : Seg) (z d : Cell) (e k : ℤ)
    (he : e = 1 ∨ e = -1) (hk : k = 1 ∨ k = -1) :
    onPlus (moveSeg d.1 e s) (moveSeg d.2 k t) (d.1 + e * z.1, d.2 + k * z.2) ↔
      onPlus s t z := by
  rcases he with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [onPlus, moveSeg] <;> omega

private def rigid (d : Cell) (e k : ℤ) (w : Bool) (z : Cell) : Cell :=
  let u := if w then (z.2, z.1) else z
  (d.1 + e * u.1, d.2 + k * u.2)

private theorem rigidSurj (d : Cell) (e k : ℤ) (w : Bool)
    (he : e = 1 ∨ e = -1) (hk : k = 1 ∨ k = -1) :
    Function.Surjective (rigid d e k w) := by
  rintro ⟨x, y⟩
  let a := e * (x - d.1)
  let b := k * (y - d.2)
  refine ⟨if w then (b, a) else (a, b), ?_⟩
  cases w <;> rcases he with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [rigid, a, b]

private theorem congruentPlus {a b c : ℤ} {P Q : Finset Cell} {s t : Seg}
    (hp : Paired a b c s t) (hm : Cross P s t) (hq : Congruent P Q) :
    ∃ u v : Seg, Paired a b c u v ∧ Cross Q u v := by
  obtain ⟨d, e, k, w, he, hk, hq⟩ := hq
  let u := if w then t else s
  let v := if w then s else t
  have hp' : Paired a b c u v := by
    cases w
    · exact hp
    · rcases hp with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact Or.inr ⟨ht, hs⟩
      · exact Or.inl ⟨ht, hs⟩
  refine ⟨moveSeg d.1 e u, moveSeg d.2 k v, ?_, ?_⟩
  · rcases hp' with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨moveWide hu _ _, moveStem hv _ _⟩
    · exact Or.inr ⟨moveStem hu _ _, moveWide hv _ _⟩
  have aux (z : Cell) :
      z ∈ P ↔ onPlus (moveSeg d.1 e u) (moveSeg d.2 k v) (rigid d e k w z) := by
    rw [hm z]
    unfold rigid
    dsimp only
    rw [movePlus _ _ _ _ _ _ he hk]
    cases w
    · rfl
    · exact or_comm
  intro z
  rw [hq z]
  constructor
  · rintro ⟨x, hx, hzx⟩
    change z = rigid d e k w x at hzx
    rw [hzx]
    exact (aux x).mp hx
  · intro hz
    obtain ⟨x, rfl⟩ := rigidSurj d e k w he hk z
    exact ⟨x, (aux x).mpr hz, rfl⟩

theorem shapes {p : ℕ} {tiles : Fin p → Finset Cell}
    (hcong : ∀ i j, Congruent (tiles i) (tiles j))
    (i : Fin p) (a b c : ℤ) (r : Cell) (v s : Bool)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ z, z ∈ tiles i ↔
      let x := if v then z.2 - r.2 else z.1 - r.1
      let y := if v then z.1 - r.1 else z.2 - r.2
      (-a ≤ x ∧ x ≤ b ∧ y = 0) ∨
        (x = 0 ∧ if s then 1 ≤ y ∧ y ≤ c else -c ≤ y ∧ y ≤ -1)) :
    ∃ f g : Fin p → Seg, (∀ j, Paired a b c (f j) (g j)) ∧
      (∀ j, Cross (tiles j) (f j) (g j)) := by
  have start : ∃ u t : Seg, Paired a b c u t ∧ Cross (tiles i) u t := by
    cases v <;> cases s
    case' false.false =>
      refine ⟨⟨r.1 - a, r.1, r.1 + b⟩, ⟨r.2 - c, r.2, r.2⟩, Or.inl ⟨?_, ?_⟩, ?_⟩
    case' false.true =>
      refine ⟨⟨r.1 - a, r.1, r.1 + b⟩, ⟨r.2, r.2, r.2 + c⟩, Or.inl ⟨?_, ?_⟩, ?_⟩
    case' true.false =>
      refine ⟨⟨r.1 - c, r.1, r.1⟩, ⟨r.2 - a, r.2, r.2 + b⟩, Or.inr ⟨?_, ?_⟩, ?_⟩
    case' true.true =>
      refine ⟨⟨r.1, r.1, r.1 + c⟩, ⟨r.2 - a, r.2, r.2 + b⟩, Or.inr ⟨?_, ?_⟩, ?_⟩
    all_goals
      first
      | unfold Wide; dsimp; omega
      | unfold Stem; dsimp; omega
      | intro z; rw [h z]; simp; omega
  obtain ⟨u, t, hp, ht⟩ := start
  choose f g hfg using fun j => congruentPlus hp ht (hcong i j)
  exact ⟨f, g, fun j => (hfg j).1, fun j => (hfg j).2⟩

private theorem project_dims {a b c : ℤ} {s t : Seg}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Paired a b c s t) :
    s.lo ≤ s.mid ∧ s.mid ≤ s.hi ∧ t.lo ≤ t.mid ∧ t.mid ≤ t.hi ∧
    s.hi - s.lo + (t.hi - t.lo) = a + b + c := by
  unfold Paired Wide Stem at h
  omega

private theorem project_area {a b c : ℤ} {s t : Seg} {P : Finset Cell}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Paired a b c s t)
    (hx : Cross P s t) : (P.card : ℤ) = a + b + c + 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := project_dims ha hb hc h
  let L : Finset Cell := Icc s.lo s.hi ×ˢ {t.mid}
  let R : Finset Cell := {s.mid} ×ˢ Icc t.lo t.hi
  have hu : L ∪ R = P := by
    ext z
    simp only [hx z, L, R, mem_union, mem_product, mem_Icc, mem_singleton]
    tauto
  have hi : L ∩ R = {(s.mid,t.mid)} := by
    ext ⟨x,y⟩
    simp only [L, R, mem_inter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    omega
  have hsz := card_union_add_card_inter L R
  rw [hu, hi, card_singleton] at hsz
  simp only [L, R, card_product, card_singleton, mul_one, one_mul, Int.card_Icc] at hsz
  omega

private def project_cell (s t : Seg) (x y : ℤ) : Prop :=
  (s.lo ≤ x ∧ x ≤ s.hi ∧ y = t.mid) ∨ (t.lo ≤ y ∧ y ≤ t.hi ∧ x = s.mid)

private theorem project_swap (s t : Seg) (x y : ℤ) :
    project_cell s t x y ↔ project_cell t s y x := or_comm

private theorem project_bound {p : ℕ} {a b c : ℤ} {f g : Fin p → Seg}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : ∀ i, Paired a b c (f i) (g i))
    (fill : ∀ x y, (∃ i, project_cell (f i) (g i) x y) ↔
      0 ≤ x ∧ x < (p : ℤ) ∧ 0 ≤ y ∧ y < (p : ℤ)) (i : Fin p) :
    0 ≤ (f i).lo ∧ (f i).hi < (p : ℤ) := by
  obtain ⟨h₁,h₂,_⟩ := project_dims ha hb hc (hp i)
  have hle := h₁.trans h₂
  exact ⟨((fill _ _).mp ⟨i, Or.inl ⟨le_rfl,hle,rfl⟩⟩).1,
    ((fill _ _).mp ⟨i, Or.inl ⟨hle,le_rfl,rfl⟩⟩).2.1⟩

private theorem project_axis {p : ℕ} {a b c : ℤ} {f g : Fin p → Seg}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsize : (p : ℤ) = a+b+c+1)
    (hp : ∀ i, Paired a b c (f i) (g i))
    (fill : ∀ x y, (∃ i, project_cell (f i) (g i) x y) ↔
      0 ≤ x ∧ x < (p : ℤ) ∧ 0 ≤ y ∧ y < (p : ℤ))
    (uniq : ∀ i j x y, project_cell (f i) (g i) x y →
      project_cell (f j) (g j) x y → i = j)
    (cov : ∀ x : ℤ, 0 ≤ x → x < (p : ℤ) → ∃ i, (f i).mid = x) :
    Axis a b c f := by
  have bound := project_bound ha hb hc hp fill
  have mid (i : Fin p) : 0 ≤ (f i).mid ∧ (f i).mid < (p : ℤ) := by
    obtain ⟨h₁,h₂,_⟩ := project_dims ha hb hc (hp i)
    exact ⟨(bound i).1.trans h₁, h₂.trans_lt (bound i).2⟩
  have inj : Function.Injective (fun i => (f i).mid) := by
    have hi : univ.image (fun i => (f i).mid) = Ico 0 (p : ℤ) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_Ico]
      exact ⟨by rintro ⟨i,rfl⟩; exact mid i, fun h => cov x h.1 h.2⟩
    have ht : (univ.image (fun i => (f i).mid)).card = (univ : Finset (Fin p)).card := by
      rw [hi, Int.card_Ico]
      simp
    exact fun _ _ h => (card_image_iff.mp ht) (mem_univ _) (mem_univ _) h
  refine ⟨?_,bound,inj,cov,?_⟩
  · intro i
    exact (hp i).imp And.left And.left
  intro i
  let x := (f i).mid
  let S := (hits f x).image fun j => (g j).mid
  let T := Icc (g i).lo (g i).hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := project_dims ha hb hc (hp i)
  have hit {j} (hj : j ∈ hits f x) : project_cell (f j) (g j) x (g j).mid := by
    obtain ⟨-,l,r⟩ := mem_filter.mp hj
    exact Or.inl ⟨l,r,rfl⟩
  have vert {y} (hy : y ∈ T) : project_cell (f i) (g i) x y := by
    exact Or.inr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,rfl⟩
  have hS : S.card = (hits f x).card := by
    apply card_image_of_injOn
    intro j hj k hk he
    change (g j).mid = (g k).mid at he
    exact uniq j k x (g k).mid (he ▸ hit hj) (hit hk)
  have hu : S ∪ T = Ico 0 (p : ℤ) := by
    ext y
    rw [mem_union, mem_Ico]
    constructor
    · rintro (h | h)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact ((fill _ _).mp ⟨j,hit hj⟩).2.2
      · exact ((fill _ _).mp ⟨i,vert h⟩).2.2
    · intro hy
      obtain ⟨j,hj⟩ := (fill x y).mpr ⟨(mid i).1,(mid i).2,hy⟩
      rcases hj with ⟨l,r,h⟩ | ⟨l,r,h⟩
      · exact Or.inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,l,r⟩,h.symm⟩)
      · have eq : i = j := inj h
        subst j
        exact Or.inr (mem_Icc.mpr ⟨l,r⟩)
  have hi : S ∩ T = {(g i).mid} := by
    ext y
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have eq := uniq j i _ _ (hit hj) (vert h')
      rw [eq]
    · rintro rfl
      exact ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩,rfl⟩,
        mem_Icc.mpr ⟨h₃,h₄⟩⟩
  have hsz := card_union_add_card_inter S T
  rw [hu, hi, card_singleton, Int.card_Ico, hS] at hsz
  simp only [T, Int.card_Icc] at hsz
  change ((hits f x).card : ℤ) = _
  omega

theorem project {p : ℕ} {tiles : Fin p → Finset Cell} {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcard : ∀ i, (tiles i).card = p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hboard : ∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))
    (f g : Fin p → Seg) (hp : ∀ i, Paired a b c (f i) (g i))
    (hx : ∀ i, Cross (tiles i) (f i) (g i)) (h0 : 0 < p) :
    (p : ℤ) = a+b+c+1 ∧ (Axis a b c f ∨ Axis a b c g) := by
  let idx : Fin p := ⟨0,h0⟩
  have hsize := project_area ha hb hc (hp idx) (hx idx)
  rw [hcard idx] at hsize
  have rep (i : Fin p) (x y : ℤ) :
      (x,y) ∈ tiles i ↔ project_cell (f i) (g i) x y := hx i (x,y)
  have fill (x y : ℤ) : (∃ i, project_cell (f i) (g i) x y) ↔
      0 ≤ x ∧ x < (p : ℤ) ∧ 0 ≤ y ∧ y < (p : ℤ) :=
    (exists_congr (fun i => (rep i x y).symm)).trans (hboard (x,y))
  have uniq (i j : Fin p) (x y : ℤ) (hi : project_cell (f i) (g i) x y)
      (hj : project_cell (f j) (g j) x y) : i = j := by
    by_contra ne
    exact disjoint_left.mp (hd i j ne) ((rep i x y).mpr hi) ((rep j x y).mpr hj)
  refine ⟨hsize,?_⟩
  by_cases cov : ∀ x : ℤ, 0 ≤ x → x < (p : ℤ) → ∃ i, (f i).mid = x
  · exact Or.inl (project_axis ha hb hc hsize hp fill uniq cov)
  push Not at cov
  obtain ⟨x,x0,xp,hxmiss⟩ := cov
  have cover (y : ℤ) (y0 : 0 ≤ y) (yp : y < (p : ℤ)) : ∃ i, (g i).mid = y := by
    obtain ⟨i,hi⟩ := (fill x y).mpr ⟨x0,xp,y0,yp⟩
    rcases hi with ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact ⟨i,h.symm⟩
    · exact (hxmiss i h.symm).elim
  have hg (i : Fin p) : Paired a b c (g i) (f i) := by
    rcases hp i with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  refine Or.inr (project_axis ha hb hc hsize hg ?_ ?_ cover)
  · intro y z
    rw [exists_congr (fun i => project_swap (g i) (f i) y z), fill]
    tauto
  · intro i j y z hi hj
    exact uniq i j z y ((project_swap _ _ _ _).mp hi) ((project_swap _ _ _ _).mp hj)

/-- Unit stems alone would permute an odd number of positions by steps of size one. -/
theorem noShorts {p : ℕ} {a b c : ℤ} {f : Fin p → Seg} (h : Axis a b c f)
    (ho : Odd p) (hw : ∀ i, Stem 1 (f i)) : False := by
  obtain ⟨_, _, hinj, _, hcount⟩ := h
  have hex (i : Fin p) : ∃ j : Fin p, (f i).mid = (f j).lo + (f j).hi - (f j).mid := by
    have hcard : (hits f (f i).mid).card = 2 := by
      have := hcount i
      rcases hw i with h | h <;> omega
    have hn : ¬ hits f (f i).mid ⊆ {i} := by
      intro hs
      have hh := Finset.card_le_card hs
      rw [Finset.card_singleton, hcard] at hh
      omega
    obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hn
    have hne : (f j).mid ≠ (f i).mid := fun he => hji (Finset.mem_singleton.mpr (hinj he))
    have hbd := (Finset.mem_filter.mp hj).2
    refine ⟨j, ?_⟩
    rcases hw j with h | h <;> omega
  choose g hg using hex
  have ginj : Function.Injective g := by
    intro i j he
    apply hinj
    change (f i).mid = (f j).mid
    rw [hg i, hg j, he]
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  have hs : (∑ i, (f (g i)).mid) = ∑ i, (f i).mid := e.sum_comp (fun i => (f i).mid)
  have ht (i : Fin p) : ∃ k : ℤ, (f i).mid - (f (g i)).mid = 2 * k + 1 := by
    have := hg i
    rcases hw (g i) with h | h
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  choose k hk using ht
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hk i)
  rw [Finset.sum_sub_distrib, hs, sub_self, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at he
  obtain ⟨t, ht'⟩ := ho
  omega

@[simp] private theorem hit_iff {p : ℕ} {f : Fin p → Seg} {x : ℤ} {i : Fin p} :
    i ∈ hits f x ↔ (f i).lo ≤ x ∧ x ≤ (f i).hi := by
  simp [hits]

private theorem limits {p : ℕ} {a b c : ℤ} {f : Fin p → Seg}
    (h : Axis a b c f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Fin p) :
    0 ≤ (f i).lo ∧ (f i).lo ≤ (f i).mid ∧ (f i).mid ≤ (f i).hi ∧
    (f i).hi < (p : ℤ) ∧ (f i).lo < (f i).hi ∧
    ((f i).hi - (f i).lo = a+b ∨ (f i).hi - (f i).lo = c) := by
  have h1 := h.2.1 i
  have h2 := h.1 i
  unfold Wide Stem at h2
  omega

/-- Edge columns have a junction at the tip or base of a stem. -/
private theorem edge {p : ℕ} {a b c : ℤ} {f : Fin p → Seg}
    (h : Axis a b c f) (ha : 0 < a) (hb : 0 < b) (hp : 5 ≤ p)
    (z : ℤ) (hz : z = 0 ∨ z = (p : ℤ) - 1) :
    ((hits f z).card : ℤ) = c + 1 := by
  obtain ⟨i, hi⟩ := h.2.2.2.1 z (by omega) (by omega)
  have e := h.2.2.2.2 i
  rw [hi] at e
  have h1 := h.2.1 i
  have h2 := h.1 i
  unfold Wide Stem at h2
  omega

/-- If a junction one step from the edge has a horizontal stem, every
interval reaching the edge also reaches it. Equality in the count then
forces the stem to point back, leaving no room for a long bar. -/
private theorem inner {p : ℕ} {a b c : ℤ} {f : Fin p → Seg}
    (h : Axis a b c f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 5 ≤ p)
    (he : (p : ℤ) = a+b+c+1) (ns : (∀ i, Stem 1 (f i)) → False)
    (z x : ℤ) (hz : z = 0 ∧ x = 1 ∨ z = (p : ℤ) - 1 ∧ x = (p : ℤ) - 2) :
    ((hits f x).card : ℤ) = a+b+1 := by
  obtain ⟨i, hi⟩ := h.2.2.2.1 x (by omega) (by omega)
  have ex := h.2.2.2.2 i
  rw [hi] at ex
  rcases h.1 i with hiw | his
  · unfold Wide at hiw
    omega
  exfalso
  have ez := edge h ha hb hp z (by omega)
  have eq : hits f z = hits f x := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      have hj' := limits h ha hb hc j
      rw [hit_iff] at hj ⊢
      omega
    · unfold Stem at his
      omega
  have hiz : i ∈ hits f z := by
    rw [eq, hit_iff]
    have := limits h ha hb hc i
    omega
  rw [hit_iff] at hiz
  have ec : c = 1 := by
    have := h.2.1 i
    unfold Stem at his
    omega
  obtain ⟨k, hk⟩ := h.2.2.2.1 z (by omega) (by omega)
  have hik : i ≠ k := by
    intro e
    rw [e] at hi
    omega
  have small : hits f x = {i,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hit_iff.mpr (by have := limits h ha hb hc j; omega)
      · rw [← eq, hit_iff]
        have := limits h ha hb hc j
        omega
    · rw [← eq, card_pair hik]
      omega
  apply ns
  intro j
  rcases h.1 j with hw | hs
  · exfalso
    have hj := h.2.1 j
    unfold Wide at hw
    have hm : j ∈ hits f x := hit_iff.mpr (by omega)
    rw [small, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · unfold Stem at his
      omega
    · omega
  · rwa [← ec]

private theorem sum_bound {p : ℕ} (A B : Finset (Fin p)) :
    A.card + B.card ≤ p + (A ∩ B).card := by
  rw [← Finset.card_union_add_card_inter]
  have h := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at h
  omega

/-- The two counts at one step from the ends leave too many intervals
reaching both of them. -/
theorem impossible {p : ℕ} {a b c : ℤ} {f : Fin p → Seg}
    (h : Axis a b c f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 5 ≤ p)
    (he : (p : ℤ) = a+b+c+1) (ns : (∀ i, Stem 1 (f i)) → False) : False := by
  have l := edge h ha hb hp 0 (Or.inl rfl)
  have r := edge h ha hb hp (p-1 : ℤ) (Or.inr rfl)
  have l' := inner h ha hb hc hp he ns 0 1 (Or.inl ⟨rfl,rfl⟩)
  have r' := inner h ha hb hc hp he ns (p-1 : ℤ) (p-2 : ℤ) (Or.inr ⟨rfl,rfl⟩)
  have ec : c = 1 := by
    have sb := sum_bound (hits f 1) (hits f (p-1 : ℤ))
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (show 0 < (hits f 1 ∩ hits f (p-1 : ℤ)).card by omega)
    simp only [mem_inter, hit_iff] at hi
    have := limits h ha hb hc i
    omega
  obtain ⟨u, hu⟩ := h.2.2.2.1 0 (by omega) (by omega)
  obtain ⟨v, hv⟩ := h.2.2.2.1 (p-1 : ℤ) (by omega) (by omega)
  have hu' : u ∈ hits f 0 := hit_iff.mpr (by have := limits h ha hb hc u; omega)
  have hv' : v ∈ hits f (p-1 : ℤ) := hit_iff.mpr (by have := limits h ha hb hc v; omega)
  have sub : hits f 1 ∩ hits f (p-2 : ℤ) ⊆
      (hits f 0).erase u ∪ (hits f (p-1 : ℤ)).erase v := by
    intro i hi
    simp only [mem_inter, hit_iff] at hi
    have hi' := h.2.1 i
    have ht := h.1 i
    unfold Wide Stem at ht
    have iu : i ≠ u := by
      intro e
      subst i
      omega
    have iv : i ≠ v := by
      intro e
      subst i
      omega
    simp only [mem_union, mem_erase, hit_iff]
    omega
  have ub := (card_le_card sub).trans (Finset.card_union_le _ _)
  rw [card_erase_of_mem hu', card_erase_of_mem hv'] at ub
  have sb := sum_bound (hits f 1) (hits f (p-2 : ℤ))
  omega

end ThinCross

open ThinCross

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro p tiles hp hp5 ht hcong hd hboard ⟨i, a, b, c, r, v, s, ha, hb, hc, htshape⟩
  obtain ⟨f, g, hfg, hx⟩ := shapes hcong i a b c r v s ha hb hc htshape
  obtain ⟨he, hf | hg⟩ := project ha hb hc (fun j => (ht j).1) hd hboard f g hfg hx hp.pos
  · exact impossible hf ha hb hc hp5 he (noShorts hf (hp.odd_of_ne_two (by omega)))
  · exact impossible hg ha hb hc hp5 he (noShorts hg (hp.odd_of_ne_two (by omega)))
