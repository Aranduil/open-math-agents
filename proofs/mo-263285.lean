import OMAStatements.S_mo_263285

-- Credit: @parton69
-- Source: Tom Solberg, https://mathoverflow.net/questions/263285
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f013206b24faae34e2c87bb3b8add64b230e450d/proofs/mo-263285.lean

namespace OMA.S_mo_263285

private theorem interval_clear (strict : Bool) {l r a b : ℝ} (hlr : l < r)
    (h : ∀ x, min a b ≤ x → x ≤ max a b →
      ¬ (before (!strict) l x ∧ before (!strict) x r)) :
    (before strict a l ∧ before strict b l) ∨ (before strict r a ∧ before strict r b) := by
  have hab : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  cases strict with
  | false =>
      change (a ≤ l ∧ b ≤ l) ∨ (r ≤ a ∧ r ≤ b)
      rw [← max_le_iff, ← le_min_iff]
      by_contra hn
      have hl := lt_of_not_ge (not_or.mp hn).1
      have hr := lt_of_not_ge (not_or.mp hn).2
      let lo := max (min a b) l
      let hi := min (max a b) r
      have h₁ : min a b ≤ lo := le_max_left _ _
      have h₂ : l ≤ lo := le_max_right _ _
      have h₃ : lo ≤ hi := max_le (le_min hab hr.le) (le_min hl.le hlr.le)
      have h₄ : hi ≤ max a b := min_le_left _ _
      have h₅ : hi ≤ r := min_le_right _ _
      have h₆ : lo < r := max_lt hr hlr
      have h₇ : l < hi := lt_min hl hlr
      exact h ((lo + hi) / 2) (by linarith) (by linarith)
        ⟨(show l < (lo + hi) / 2 by linarith), (show (lo + hi) / 2 < r by linarith)⟩
  | true =>
      change (a < l ∧ b < l) ∨ (r < a ∧ r < b)
      rw [← max_lt_iff, ← lt_min_iff]
      by_contra hn
      have hl := le_of_not_gt (not_or.mp hn).1
      have hr := le_of_not_gt (not_or.mp hn).2
      let x := max (min a b) l
      exact h x (le_max_left _ _) (max_le hab hl) ⟨le_max_right _ _, max_le hr hlr.le⟩

private theorem between_left (p q : Point) : Between p q p :=
  ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩

private theorem between_right (p q : Point) : Between p q q :=
  ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

private theorem between_corner (p q : Point) : Between p q (q.1, p.2) :=
  ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩

-- The whole coordinate box is clear. If its horizontal projection meets
-- the forbidden interval, that witness forces its vertical projection clear.
private theorem one_side (strict : Bool) (r : Rectangle) (a b : Point)
    (hr : ValidRectangle r)
    (clear : ∀ w, Between a b w → ¬ Forbidden strict r w) :
    ∃ s : Side, SideCondition strict r s a ∧ SideCondition strict r s b := by
  rcases hr with ⟨_, hw, _, _, hh, _⟩
  by_cases hx : ∃ x, min a.1 b.1 ≤ x ∧ x ≤ max a.1 b.1 ∧
      before (!strict) r.left x ∧ before (!strict) x r.right
  · obtain ⟨x, hlo, hhi, hleft, hright⟩ := hx
    rcases interval_clear strict hh (a := a.2) (b := b.2) (fun y lo hi hy =>
        clear (x, y) ⟨⟨hlo, hhi⟩, lo, hi⟩ ⟨hleft, hright, hy⟩) with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rcases interval_clear strict hw (a := a.1) (b := b.1)
        (fun x lo hi h => hx ⟨x, lo, hi, h⟩) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem segment_label {n : ℕ} {strict : Bool}
    {rectangles : Fin n → Rectangle} {ignore : Fin n → Prop} {p q : Point}
    (hrect : ∀ j, ValidRectangle (rectangles j))
    (hclear : ClearSegment strict rectangles ignore p q) :
    ∃ label, p ∈ region strict rectangles ignore label ∧
      q ∈ region strict rectangles ignore label := by
  classical
  have hlabel (j : Fin n) : ∃ s : Side, ¬ ignore j →
      SideCondition strict (rectangles j) s p ∧ SideCondition strict (rectangles j) s q := by
    by_cases hj : ignore j
    · exact ⟨0, fun h => (h hj).elim⟩
    · obtain ⟨s, hs⟩ := one_side strict (rectangles j) p q (hrect j)
        (fun w hw => (hclear.2 w hw).2 j hj)
      exact ⟨s, fun _ => hs⟩
  choose label hlabel using hlabel
  exact ⟨label, ⟨(hclear.2 p (between_left p q)).1, fun j hj => (hlabel j hj).1⟩,
    ⟨(hclear.2 q (between_right p q)).1, fun j hj => (hlabel j hj).2⟩⟩

private theorem side_between (strict : Bool) (r : Rectangle) (s : Side)
    {p q w : Point} (hw : Between p q w)
    (hp : SideCondition strict r s p) (hq : SideCondition strict r s q) :
    SideCondition strict r s w := by
  fin_cases s <;> cases strict
  all_goals
    simp [SideCondition, before] at hp hq ⊢
    first
    | exact hw.1.2.trans (max_le hp hq)
    | exact hw.1.2.trans_lt (max_lt hp hq)
    | exact (le_min hp hq).trans hw.1.1
    | exact (lt_min hp hq).trans_le hw.1.1
    | exact hw.2.2.trans (max_le hp hq)
    | exact hw.2.2.trans_lt (max_lt hp hq)
    | exact (le_min hp hq).trans hw.2.1
    | exact (lt_min hp hq).trans_le hw.2.1

private theorem side_outside (strict : Bool) (r : Rectangle) (s : Side)
    {p : Point} (h : SideCondition strict r s p) : ¬ Forbidden strict r p := by
  intro hforbidden
  rcases hforbidden with ⟨hx, hx', hy, hy'⟩
  fin_cases s <;> cases strict <;> simp [SideCondition, before] at * <;> linarith

section
variable {n : ℕ} {strict : Bool} {rectangles : Fin n → Rectangle} {ignore : Fin n → Prop}
  {label : Fin n → Side} {p q w : Point}

private theorem region_between (hp : p ∈ region strict rectangles ignore label)
    (hq : q ∈ region strict rectangles ignore label) (hw : Between p q w) :
    w ∈ region strict rectangles ignore label := by
  refine ⟨⟨⟨(le_min hp.1.1.1 hq.1.1.1).trans hw.1.1,
      hw.1.2.trans (max_le hp.1.1.2 hq.1.1.2)⟩,
    ⟨(le_min hp.1.2.1 hq.1.2.1).trans hw.2.1,
      hw.2.2.trans (max_le hp.1.2.2 hq.1.2.2)⟩⟩, fun j hj => ?_⟩
  exact side_between strict (rectangles j) (label j) hw (hp.2 j hj) (hq.2 j hj)

private theorem axis_in_region (hp : p ∈ region strict rectangles ignore label)
    (hq : q ∈ region strict rectangles ignore label)
    (haxis : p.1 = q.1 ∨ p.2 = q.2) : ClearSegment strict rectangles ignore p q := by
  refine ⟨haxis, fun w hw => ?_⟩
  have hm := region_between hp hq hw
  exact ⟨hm.1, fun j hj => side_outside strict (rectangles j) (label j) (hm.2 j hj)⟩

private theorem route_from_geometry
    (hrect : ∀ j, ValidRectangle (rectangles j))
    (r : OrthogonalPath (ClearSegment strict rectangles ignore) p q) :
    ∃ s : Route (region strict rectangles ignore) p q, s.cost = r.cost := by
  induction r with
  | nil p => exact ⟨Route.nil p, rfl⟩
  | @step p q t hclear rest ih =>
      obtain ⟨label, hp, hq⟩ := segment_label hrect hclear
      obtain ⟨s, hs⟩ := ih
      exact ⟨Route.step label hp hq s, by simp only [Route.cost, OrthogonalPath.cost, hs]⟩

private theorem geometry_from_route
    (r : Route (region strict rectangles ignore) p q) :
    ∃ s : OrthogonalPath (ClearSegment strict rectangles ignore) p q, s.cost = r.cost := by
  induction r with
  | nil p => exact ⟨OrthogonalPath.nil p, rfl⟩
  | @step p q t label hp hq rest ih =>
      obtain ⟨s, hs⟩ := ih
      have hm := region_between hp hq (between_corner p q)
      have h₁ := axis_in_region hp hm (Or.inr rfl)
      have h₂ := axis_in_region hm hq (Or.inl rfl)
      refine ⟨OrthogonalPath.step h₁ (OrthogonalPath.step h₂ s), ?_⟩
      simp only [Route.cost, OrthogonalPath.cost, manhattan, sub_self, abs_zero, add_zero,
        zero_add, hs, add_assoc]

end

private theorem manhattan_triangle (a b c : Point) :
    manhattan a c ≤ manhattan a b + manhattan b c := by
  unfold manhattan
  linarith [abs_sub_le a.1 b.1 c.1, abs_sub_le a.2 b.2 c.2]

private theorem shortcut {α : Type*} {regions : α → Set Point} (label : α)
    {a b t : Point} (ha : a ∈ regions label) (r : Route regions b t)
    (h : label ∈ r.labels) :
    ∃ q : Route regions a t, q.labels.Sublist r.labels ∧ q.cost ≤ manhattan a b + r.cost := by
  induction r with
  | nil b => simp [Route.labels] at h
  | @step b c t first hb hc rest ih =>
      by_cases he : first = label
      · subst first
        refine ⟨Route.step label ha hc rest, List.Sublist.refl _, ?_⟩
        simp only [Route.cost]
        linarith [manhattan_triangle a b c]
      · have ht : label ∈ rest.labels := by
          simpa [Route.labels, Ne.symm he] using h
        obtain ⟨q, hsub, hcost⟩ := ih ht
        refine ⟨q, List.Sublist.cons _ hsub, ?_⟩
        simp only [Route.cost]
        linarith [manhattan_triangle a b c]

private theorem compress {α : Type*} {regions : α → Set Point} {a t : Point}
    (r : Route regions a t) :
    ∃ q : Route regions a t, q.labels.Nodup ∧ q.cost ≤ r.cost := by
  induction r with
  | nil p =>
      exact ⟨Route.nil p, List.nodup_nil, le_rfl⟩
  | @step a b t label ha hb rest ih =>
      obtain ⟨r, hn, hcost⟩ := ih
      by_cases hm : label ∈ r.labels
      · obtain ⟨q, hsub, hq⟩ := shortcut label ha r hm
        exact ⟨q, hn.sublist hsub, hq.trans (add_le_add_right hcost _)⟩
      · refine ⟨Route.step label ha hb r, List.nodup_cons.mpr ⟨hm, hn⟩, ?_⟩
        exact add_le_add_right hcost _

private theorem label_card {m : ℕ} (l : List (Fin m → Side)) (h : l.Nodup) :
    l.length ≤ 4 ^ m := by
  have hcard : Fintype.card Side = 4 := by decide
  simpa [Fintype.card_fun, Fintype.card_fin, hcard] using h.length_le_card

theorem solution : ∀ (m k : ℕ) (strict : Bool) (fixed : Fin m → Rectangle)
    (dimensions : Fin k → Point) (budget : ℝ),
    OrthogonalFeasible strict fixed dimensions budget ↔
      BoundedFeasible strict fixed dimensions budget := by
  intro m k strict fixed dimensions budget
  classical
  constructor
  · rintro ⟨placed, hplaced, r, hbudget⟩
    choose p hp using fun pair : CentrePair k => route_from_geometry hplaced.1 (r pair)
    choose q hn hcost using fun pair : CentrePair k => compress (p pair)
    refine ⟨placed, hplaced, q, le_trans ?_ hbudget, fun pair => ⟨hn pair, label_card _ (hn pair)⟩⟩
    unfold totalCost
    exact Finset.sum_le_sum (fun pair _ => (hcost pair).trans_eq (hp pair))
  · rintro ⟨placed, hplaced, r, hbudget, _⟩
    choose p hp using fun pair : CentrePair k => geometry_from_route (r pair)
    exact ⟨placed, hplaced, p, (Finset.sum_congr rfl fun pair _ => hp pair).trans_le hbudget⟩

end OMA.S_mo_263285

theorem OMA.solution : type_of% @OMA.S_mo_263285.main := by
  exact OMA.S_mo_263285.solution
