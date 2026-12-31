import OMAReductions.R_opg_cores_of_cayley_graphs_R3

/-!
One determining pair suffices, irrespective of component sizes.
Credit: @qixingyiguan
The single-edge coherence calculation follows the parent R3 reduction.
Apply it at the second vertex of the determining pair, then use
determination a second time to obtain commutation on all vertices.
-/

theorem OMA.solution : OMA.R_opg_cores_of_cayley_graphs_R3.H2 := by
  intro k W _ H _ i p left good R pair _
  obtain ⟨o, b, rigid, _⟩ := pair
  let q (t : Fin k → ZMod 2) : H →g H :=
    ⟨fun x => p (i x + t), fun {x y} h => good t x y h⟩
  have eval (t) (x) : q t x = p (i x + t) := rfl
  have cancel (t : Fin k → ZMod 2) : t + t = 0 := by
    funext j
    exact CharTwo.add_self_eq_zero (t j)
  have swap (x y : W) : q (i x + i y) x = y := by
    rw [eval, ← add_assoc, cancel, zero_add, left]
  have slide (x y : W) (t) : q (t + (i x + i y)) x = q t y := by
    rw [eval, eval, show i x + (t + (i x + i y)) = (i x + i x) + (i y + t) by abel,
      cancel, zero_add]
  have shift (t) (x) : q t (q (i o + i b) x) = q (t + (i o + i b)) x := by
    refine rigid ((q t).comp (q (i o + i b))) (q (t + (i o + i b))) ?_ ?_ x
    · change q t (q (i o + i b) o) = _
      rw [swap, slide]
    · change q t (q (i o + i b) b) = _
      rw [add_comm (i o) (i b), swap, slide]
  let g (a : W) := q (i o + i a)
  have start (a) : g a o = a := swap o a
  have back (a) : g a a = o := by
    unfold g
    rw [add_comm, swap]
  have symm (a c) : g a c = g c a := by
    unfold g
    rw [eval, eval]
    exact congrArg p (by abel)
  refine ⟨o, g, start, back, ?_⟩
  intro a c x
  refine rigid ((g a).comp (g c)) ((g c).comp (g a)) ?_ ?_ x
  · change g a (g c o) = g c (g a o)
    rw [start, start, symm a c]
  · change g a (g c b) = g c (g a b)
    rw [symm c b, symm a b]
    unfold g
    rw [shift, shift, eval, eval]
    exact congrArg p (by abel)
