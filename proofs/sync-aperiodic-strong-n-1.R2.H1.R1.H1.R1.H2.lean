import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1

/-!
# Meeting before the common target
Credit: @mikkolaaks0

When two arcs to q are missing, the two states have exactly the same
language of paths into the q-fiber. On a shortest accepting word of
length d both trajectories visit every distance layer from d down to 1.
Their disjoint initial segments therefore have to be short. The resulting
merger can be put after an exit from the q-fiber.

The imported path lemmas are due to @Qwert-ly and the three-output
reduction to @winsid96.
-/

open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R2 Finset

namespace TwinPaths

variable {n k : ℕ} {δ : Aut n k}

/-- Two equal-length shortest paths into the same set can only intersect
at equal indices. Both use the same word here. -/
lemma align (T : Finset (Fin n)) (v : List (Fin k)) (x y : Fin n)
    (hx : act δ v x ∈ T) (hy : act δ v y ∈ T)
    (mx : ∀ w, act δ w x ∈ T → v.length ≤ w.length)
    (my : ∀ w, act δ w y ∈ T → v.length ≤ w.length)
    (i j : ℕ) (hi : i < v.length) (hj : j < v.length)
    (e : act δ (v.take i) x = act δ (v.take j) y) : i = j := by
  have a := mx (v.take i ++ v.drop j) (by
    rw [act_append, e, ← act_append, List.take_append_drop]
    exact hy)
  have b := my (v.take j ++ v.drop i) (by
    rw [act_append, ← e, ← act_append, List.take_append_drop]
    exact hx)
  simp only [List.length_append, List.length_take, List.length_drop] at a b
  omega

/-- Count a full trajectory and the part of the second trajectory
strictly before its first meeting with the first. -/
lemma meet (hs : Strong δ) (T : Finset (Fin n)) (hT : T.Nonempty)
    (p r : Fin n) (s : ℕ) (small : 4 * s < n) (cap : T.card ≤ 2 * s)
    (same : ∀ w, act δ w p ∈ T ↔ act δ w r ∈ T)
    (far : ∀ w, act δ w p ∈ T → n ≤ 2 * s + w.length) :
    ∃ a, a.length + T.card ≤ 2 * s ∧ act δ a p = act δ a r := by
  obtain ⟨v, hp, mp, outside, _⟩ := shortest_path_to_set hs p T hT
  have hr := (same v).mp hp
  have mr (w) (h : act δ w r ∈ T) := mp w ((same w).mpr h)
  have dist := far v hp
  let t := 2 * s - T.card + 1
  have ht : t ≤ v.length := by dsimp [t]; omega
  by_contra none
  let f (z : Fin n) (i : ℕ) := act δ (v.take i) z
  let P := (range v.length).image (f p)
  let R := (range t).image (f r)
  have cp : P.card = v.length := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro i hi j hj e
    exact align T v p p hp hp mp mp i j (mem_range.mp hi) (mem_range.mp hj) e
  have cr : R.card = t := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro i hi j hj e
    exact align T v r r hr hr mr mr i j (lt_of_lt_of_le (mem_range.mp hi) ht)
      (lt_of_lt_of_le (mem_range.mp hj) ht) e
  have pr : Disjoint P R := by
    rw [disjoint_left]
    intro z zp zr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp zp
    obtain ⟨j, hj, e⟩ := mem_image.mp zr
    have hj' := mem_range.mp hj
    have ij := align T v p r hp hr mp mr i j (mem_range.mp hi)
      (lt_of_lt_of_le hj' ht) e.symm
    subst i
    apply none
    refine ⟨v.take j, ?_, e.symm⟩
    rw [List.length_take]
    dsimp [t] at hj'
    omega
  have away : Disjoint T (P ∪ R) := by
    rw [disjoint_left]
    intro z hz h
    rcases mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact outside i (mem_range.mp hi) hz
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact outside j (lt_of_lt_of_le (mem_range.mp hj) ht) ((same _).mpr hz)
  have b := card_le_univ (T ∪ (P ∪ R))
  rw [card_union_of_disjoint away, card_union_of_disjoint pr, cp, cr, Fintype.card_fin] at b
  dsimp [t] at b
  omega

end TwinPaths

theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro n k δ hn hs _ rank u p q r small _ _ cover ep eq er _ _ blocked
  let T := univ.filter fun z => act δ u z = q
  have hit (x : Fin n) (w : List (Fin k)) :
      act δ w x ∈ T ↔ act δ (w ++ u) x = q := by
    simp [T, act_append]
  have same (w) : act δ w p ∈ T ↔ act δ w r ∈ T := by
    rw [hit, hit]
    constructor
    · intro e
      obtain ⟨y, h⟩ := (blocked.1.1 w e).1
      have a := h p
      have b := h r
      rw [act_append, ep, e] at a
      rw [act_append, er] at b
      exact b.trans a.symm
    · intro e
      obtain ⟨y, h⟩ := (blocked.2.1 w e).1
      have a := h p
      have b := h r
      rw [act_append, ep] at a
      rw [act_append, er, e] at b
      exact a.trans b.symm
  obtain ⟨a, budget, meet⟩ := TwinPaths.meet hs T ⟨q, by simp [T, eq]⟩ p r
    u.length small blocked.1.2.1 same (fun w h => (blocked.1.1 w ((hit _ _).mp h)).2)
  obtain ⟨t, hq, _⟩ := rank u small q q
  obtain ⟨b, cost, exit⟩ := exit_fiber hs u q ⟨t, hq⟩
  change b.length ≤ T.card at cost
  refine ⟨u ++ ((b ++ u) ++ a), by simp only [List.length_append]; omega, act δ a p, ?_⟩
  intro x
  rw [act_append, act_append]
  have outside : act δ (b ++ u) (act δ u x) ≠ q := by
    rcases cover x with h | h | h <;> rw [h]
    · intro e
      obtain ⟨y, hy⟩ := (blocked.1.1 b e).1
      have f := hy p
      have g := hy q
      rw [act_append, ep, e] at f
      rw [act_append, eq] at g
      exact exit (g.trans f.symm)
    · exact exit
    · intro e
      obtain ⟨y, hy⟩ := (blocked.2.1 b e).1
      have f := hy r
      have g := hy q
      rw [act_append, er, e] at f
      rw [act_append, eq] at g
      exact exit (g.trans f.symm)
  rw [act_append] at outside ⊢
  rcases cover (act δ b (act δ u x)) with h | h | h
  · rw [h]
  · exact (outside h).elim
  · rw [h, meet]
