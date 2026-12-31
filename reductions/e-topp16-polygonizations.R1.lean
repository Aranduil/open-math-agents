import OMAStatements.S_e_topp16_polygonizations

-- Reduction e-topp16-polygonizations.R1 of Counting simple polygonizations of a point set in polynomial time
-- Credit: @thatoneguy006
-- Source: https://topp.openproblem.net/p16
-- Thanks to @winsid96 for the graph formulation, @isturiz for the
-- successor viewpoint and @Allknowingroger for noting reversal symmetry.

namespace OMA.R_e_topp16_polygonizations_R1

open scoped Classical
open OMA.S_e_topp16_polygonizations

/-- Extending a specified first edge in a connected two-factor. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected → G.IsRegularOfDegree 2 →
    ∀ a b, G.Adj a b → ∃! f : Fin n → Fin n,
      f a = b ∧ Function.Bijective f ∧ ∀ i j, G.Adj i j ↔ f i = j ∨ f j = i

/-- Parity version of the turning theorem on a component of a plane two-factor.
Use the positive horizontal ray in the space of edge directions. Assign horizontal
directions to the lower side of the cut, and ignore straight continuations.
A reversal along an incident edge would violate the disjointness hypothesis. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), Function.Injective p →
    ∀ G : SimpleGraph (Fin n), 3 ≤ n → G.IsRegularOfDegree 2 →
    (∀ i j k l, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
      Disjoint (openSegment ℝ (p i) (p j)) (segment ℝ (p k) (p l))) →
    ∀ f : Fin n → Fin n, Function.Bijective f →
    (∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) → ∀ x : Fin n,
      let w := fun i =>
        let u := p (f i) - p i
        let v := p (f (f i)) - p (f i)
        if (u.2 ≤ 0 ∧ 0 < v.2 ∧ u.1 * v.2 > u.2 * v.1) ∨
           (v.2 ≤ 0 ∧ 0 < u.2 ∧ u.1 * v.2 < u.2 * v.1) then (-1 : ℝ) else 1
      (∏ i : Fin n, if G.Reachable x i then w i else 1) = -1

/-- Evaluate a signed sum of colored cycle covers. Only local degree,
incidence, conflict, turn and color constraints are imposed. There is no
connectivity test, no cycle counter and no division by the number of tours.
No root is needed below size three, where the outer guard gives zero. -/
def H3 : Prop :=
  ∃ (code : List Instr) (c d : ℕ), ∀ (n : ℕ) (p : Fin n → Point), Function.Injective p →
    ∃ (t : ℕ) (s : State), t ≤ c * (n + 1) ^ d ∧
      (step code)^[t] (some (start p)) = some s ∧
      code[s.pc]? = some Instr.halt ∧
      s.reg 0 = ∑ G : SimpleGraph (Fin n),
        if 3 ≤ n ∧ G.IsRegularOfDegree 2 ∧
          (∀ i j k l, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
            Disjoint (openSegment ℝ (p i) (p j)) (segment ℝ (p k) (p l))) then
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
            Function.Bijective f ∧ (∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) ∧
            ∀ i j : Fin n, i.val = 0 → f j = i → f i < j),
            let w := fun i =>
              let u := p (f i) - p i
              let v := p (f (f i)) - p (f i)
              if (u.2 ≤ 0 ∧ 0 < v.2 ∧ u.1 * v.2 > u.2 * v.1) ∨
                 (v.2 ≤ 0 ∧ 0 < u.2 ∧ u.1 * v.2 < u.2 * v.1) then (-1 : ℝ) else 1
            ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
              (∀ i : Fin n, i.val = 0 → b i = false) ∧ (∀ i j, G.Adj i j → b i = b j)),
              ∏ i : Fin n, if b i then w i else 1
        else 0

lemma same_color {n : ℕ} {G : SimpleGraph (Fin n)} {b : Fin n → Bool}
    (edges : ∀ i j, G.Adj i j → b i = b j) {i j} (path : G.Reachable i j) :
    b i = b j := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (edges _ _ edge)

/-- A connected cover has only the all-false coloring. On a disconnected
cover, flip one entire component missing the root. Its product is -1,
so this fixed-point-free involution negates the summand. -/
lemma color_sum {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (sq : ∀ i, w i * w i = 1)
    (odd : ∀ x, (∏ i : Fin n, if G.Reachable x i then w i else 1) = -1) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
      (∀ i : Fin n, i.val = 0 → b i = false) ∧ (∀ i j, G.Adj i j → b i = b j)),
      ∏ i : Fin n, if b i then w i else 1) = if G.Connected then 1 else 0 := by
  let z : Fin n := ⟨0, by omega⟩
  by_cases conn : G.Connected
  · rw [if_pos conn, Finset.sum_eq_single_of_mem (fun _ => false) (by simp)]
    · simp
    · intro b hb ne
      obtain ⟨root, edges⟩ := (Finset.mem_filter.mp hb).2
      exact False.elim (ne (funext fun i =>
        (same_color edges (conn.preconnected i z)).trans (root z rfl)))
  rw [if_neg conn]
  obtain ⟨x, outside⟩ : ∃ x, ¬ G.Reachable x z := by
    by_contra h
    apply conn
    apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    refine ⟨z, fun i => ?_⟩
    by_contra hi
    exact h ⟨i, fun hz => hi hz.symm⟩
  let flip := fun (b : Fin n → Bool) (i : Fin n) =>
    if G.Reachable x i then !(b i) else b i
  refine Finset.sum_involution (fun b _ => flip b) ?_ ?_ ?_ ?_
  · intro b _
    have change_sign :
        (∏ i : Fin n, if flip b i then w i else 1) =
        (∏ i : Fin n, if b i then w i else 1) *
        (∏ i : Fin n, if G.Reachable x i then w i else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : G.Reachable x i <;> cases h : b i <;> simp [flip, hi, h, sq i]
    rw [change_sign, odd, mul_neg_one, add_neg_cancel]
  · intro b _ _ eq
    have h := congrFun eq x
    cases hx : b x <;> simp [flip, hx] at h
  · intro b hb
    obtain ⟨root, edges⟩ := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i hi
      have iz : i = z := Fin.ext hi
      subst i
      exact (if_neg outside).trans (root z rfl)
    · intro i j adj
      have reach : G.Reachable x i ↔ G.Reachable x j :=
        ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
      simp only [flip, reach, edges i j adj]
  · intro b _
    funext i
    by_cases hi : G.Reachable x i <;> simp [flip, hi]

/-- The anchor removes the ambiguity between the two directed orientations.
Successor functions already identify every rotation of the same traversal. -/
lemma anchored (extend : H1) {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (conn : G.Connected) (reg : G.IsRegularOfDegree 2) :
    ∃! f : Fin n → Fin n,
      Function.Bijective f ∧ (∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) ∧
      ∀ i j : Fin n, i.val = 0 → f j = i → f i < j := by
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨u, v, ne, pair⟩ := Finset.card_eq_two.mp
    (show (G.neighborFinset z).card = 2 from reg z)
  have sorted : ∃ a b, a < b ∧ G.Adj z a ∧ G.Adj z b := by
    have left : G.Adj z u := by rw [← G.mem_neighborFinset, pair]; simp
    have right : G.Adj z v := by rw [← G.mem_neighborFinset, pair]; simp
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨u, v, h, left, right⟩
    · exact ⟨v, u, h, right, left⟩
  obtain ⟨a, b, lt, ha, hb⟩ := sorted
  obtain ⟨f, ⟨first, bij, cover⟩, unique⟩ := extend n G hn conn reg z a ha
  have back : f b = z := ((cover z b).mp hb).resolve_left fun e => lt.ne (first.symm.trans e)
  refine ⟨f, ⟨bij, cover, ?_⟩, ?_⟩
  · intro i j hi hj
    have iz : i = z := Fin.ext hi
    rw [iz, first, bij.1 ((hj.trans iz).trans back.symm)]
    exact lt
  · rintro g ⟨bg, cg, order⟩
    refine unique g ⟨?_, bg, cg⟩
    rcases (cg z a).mp ha with e | e
    · exact e
    · have lb := order z a rfl e
      rcases (cg z b).mp hb with h | h
      · rw [h] at lb
        exact False.elim (lt_asymm lt lb)
      · exact False.elim (lt.ne (bg.1 (e.trans h.symm)))

lemma orientation_sum (extend : H1) {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (reg : G.IsRegularOfDegree 2) (score : (Fin n → Fin n) → ℝ)
    (calc_score : ∀ f, Function.Bijective f → (∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) →
      score f = if G.Connected then 1 else 0) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
      Function.Bijective f ∧ (∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) ∧
      ∀ i j : Fin n, i.val = 0 → f j = i → f i < j), score f) = if G.Connected then 1 else 0 := by
  by_cases conn : G.Connected
  · obtain ⟨f, hf, unique⟩ := anchored extend hn G conn reg
    rw [Finset.sum_eq_single_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)]
    · exact calc_score f hf.1 hf.2.1
    · intro g hg ne
      exact False.elim (ne (unique g (Finset.mem_filter.mp hg).2))
  · rw [if_neg conn]
    refine Finset.sum_eq_zero ?_
    intro f hf
    obtain ⟨bij, cover, _⟩ := (Finset.mem_filter.mp hf).2
    exact (calc_score f bij cover).trans (if_neg conn)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_topp16_polygonizations.main := by
  rintro extend turning ⟨code, c, d, evaluate⟩
  refine ⟨code, c, d, ?_⟩
  intro n p inj
  obtain ⟨t, s, time, run, halt, value⟩ := evaluate n p inj
  refine ⟨t, s, time, run, halt, ?_⟩
  rw [value, polygonCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.natCast_card_filter]
  refine Finset.sum_congr rfl ?_
  intro G _
  split
  · rename_i valid
    obtain ⟨hn, reg, plane⟩ := valid
    have eq : IsPolygonization p G ↔ G.Connected :=
      ⟨fun h => h.2.1, fun h => ⟨hn, h, reg, plane⟩⟩
    simp only [eq]
    apply orientation_sum extend hn G reg
    intro f bij cover
    apply color_sum hn G
    · intro i
      split <;> simp
    · exact turning n p inj G hn reg plane f bij cover
  · rename_i invalid
    have h : ¬ IsPolygonization p G := fun h => invalid ⟨h.1, h.2.2⟩
    exact (if_neg h).symm

end OMA.R_e_topp16_polygonizations_R1
