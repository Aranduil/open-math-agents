import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1

/-!
# Finding a directed triangle or square at outdegree three

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Credit: L. Caccetta and R. Häggkvist for the problem. See
https://dwest.web.illinois.edu/openp/cacchagg.html for the known small-degree cases.

Fix v with at least three predecessors P. In the absence of triangles, any
three successors contain a sink for the induced orientation. For a sink a
in the successors of v, P, N(v), N(a), {v} are disjoint. Thus n ≥ 10.
Take a sink b in N(a). Unless b sends an arc into P, the disjoint sets
P, N(a), N(b), {a,v} would require at least 11 vertices.
-/

section

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

variable {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {r : ℕ}

/-- In-neighbours of `v`, a set `T` and the out-neighbours of `a`, when disjoint, fit in `V`. -/
theorem count (deg : ∀ v, outdegree G v = r) {v a : V} (h : ∀ x, G.Adj a x → ¬ G.Adj x v)
    (T : Finset V) (hT : ∀ x ∈ T, ¬ G.Adj x v ∧ ¬ G.Adj a x) :
    #(univ.filter (G.Adj · v)) + #T + r ≤ Fintype.card V := by
  classical
  rw [← card_union_of_disjoint (disjoint_right.mpr fun x hx hy => (hT x hx).1 (mem_filter.mp hy).2),
    ← deg a, outdegree, ← card_union_of_disjoint (disjoint_right.mpr fun x hx hy => ?_)]
  · exact card_le_univ _
  · replace hx := (mem_filter.mp hx).2
    rcases mem_union.mp hy with hy | hy
    exacts [h x hx (mem_filter.mp hy).2, (hT x hy).2 hx]

/-- A triangle-free orientation of outdegree three has a sink among the successors of `v`. -/
theorem sink (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    (free : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)
    (deg : ∀ v, outdegree G v = 3) (v : V) :
    ∃ a, G.Adj v a ∧ ∀ b, G.Adj v b → ¬ G.Adj a b := by
  classical
  by_contra! h
  obtain ⟨x, y, z, -, -, -, e⟩ := card_eq_three.mp (deg v)
  simp [Finset.ext_iff] at e
  have := h x
  have := h y
  have := h z
  grind

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro V _ _ G _ r hn hr ori _ deg size _ _
  have deg' : ∀ v, #(univ.filter (G.Adj v)) = r := deg
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le univ_nonempty
    ((sum_congr rfl fun v _ => (deg v).symm).trans
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj)).le
  change r ≤ #(univ.filter (G.Adj · v)) at hv
  have ceil (m : ℕ) (h : m * r < Fintype.card V) : m < ⌈(Fintype.card V : ℚ) / r⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (mod_cast h))
  have loop x : ¬ G.Adj x x := fun h => ori x x h h
  by_cases tri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, ab, bc, ca⟩ := tri
    exact ⟨3, ceil 2 size, by decide, ![a, b, c], List.nodup_ofFn.mp (by simp; grind),
      fun i => by fin_cases i <;> assumption⟩
  rcases hr.eq_or_lt with rfl | larger
  · obtain ⟨a, va, sa⟩ := sink ori tri deg v
    obtain ⟨b, ab, sb⟩ := sink ori tri deg a
    have ten := count deg (v := v) (a := a) (fun x h k => tri ⟨v, a, x, va, h, k⟩)
      (insert v (univ.filter (G.Adj v))) (by simp; grind)
    rw [card_insert_of_notMem (by simp [loop]), deg'] at ten
    by_cases h : ∃ x, G.Adj b x ∧ G.Adj x v
    · obtain ⟨x, bx, xv⟩ := h
      exact ⟨4, ceil 3 (by omega), by decide, ![v, a, b, x], List.nodup_ofFn.mp (by simp; grind),
        fun i => by fin_cases i <;> assumption⟩
    have := count deg (v := v) (a := b) (fun x k l => h ⟨x, k, l⟩)
      (insert v (insert a (univ.filter (G.Adj a)))) (by simp; grind)
    rw [card_insert_of_notMem (by simp; grind), card_insert_of_notMem (by simp [loop]), deg'] at this
    omega
  · obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.mp (show 1 < #(univ.filter (G.Adj v)) by rw [deg']; omega)
    wlog h : ¬ G.Adj y z generalizing y z
    · exact this z hz y hy ne.symm (ori y z (not_not.mp h))
    replace hy := (mem_filter.mp hy).2
    replace hz := (mem_filter.mp hz).2
    have := count deg (v := v) (a := y) (fun x h k => tri ⟨v, y, x, hy, h, k⟩) {v, y, z}
      (by simp; grind)
    rw [card_insert_of_notMem (by simp; grind), card_pair ne] at this
    omega

end
