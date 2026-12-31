import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1_H2_R1

/-!
Index the two parts of the bipartite prism by the same vertex set.
The diagonal consists of the rungs. A split of the closed adjacency
matrix into two matrices with line sums two gives the two factors.

On graphs without a nontrivial three-edge cut we test strict expansion
only up to half the rows. At a three-edge cut we test each shore
separately and link the rows of the crossing entries. There are only
six possible crossing entries, counting both directions.
-/

open scoped Classical
variable {V : Type}
section
variable [Fintype V]

private def Lines (R : V → V → Prop) : Prop :=
  (∀ x, {y | R x y}.ncard = 2) ∧ (∀ y, {x | R x y}.ncard = 2)

private def Expands (R : V → V → Prop) (s : Finset V) : Prop :=
  s.card < {y | ∃ x ∈ s, R x y}.ncard

private def SmallTest (R : V → V → Prop) : Prop :=
  ∀ s : Finset V, s.Nonempty → 2 * s.card ≤ Fintype.card V → Expands R s

private def Port (R : V → V → Prop) (U : Set V) (x : V) : Prop :=
  ∃ y, R x y ∧ ¬ (x ∈ U ↔ y ∈ U)

private def ShoreTest (R : V → V → Prop) (U : Set V) : Prop :=
  (∀ s : Finset V, s.Nonempty → ((s : Set V) ⊆ U ∨ (s : Set V) ⊆ Uᶜ) → Expands R s) ∧
  ∀ x y, Port R U x → Port R U y →
    Relation.ReflTransGen (fun a b => ∃ z, R a z ∧ R b z) x y

private def ThreeCut (G : SimpleGraph V) (U : Set V) : Prop :=
  1 < U.ncard ∧ 1 < Uᶜ.ncard ∧
    {e : V × V | e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2}.ncard = 3

private def Split (G : SimpleGraph V) (test : (V → V → Prop) → Prop) : Prop :=
  ∃ R B : V → V → Prop, Lines R ∧ Lines B ∧
    (∀ x y, R x y → x = y ∨ G.Adj x y) ∧
    (∀ x y, B x y ↔ (x = y ∨ G.Adj x y) ∧ ¬ R x y) ∧ test R ∧ test B

private def Uniform (R : V → V → Prop) : Prop :=
  ∀ P : V → Prop, (∀ x y z, R x z → R y z → P x → P y) → ∀ x y, P x → P y

/-- A union of components has exactly as many columns as rows. -/
private theorem tight {R : V → V → Prop} (h : Lines R)
    (P : V → Prop) (closed : ∀ x y z, R x z → R y z → P x → P y) :
    ¬ Expands R (Finset.univ.filter P) := by
  let s := Finset.univ.filter P
  let t := Finset.univ.filter fun z => ∃ x ∈ s, R x z
  have rows (x) (hx : x ∈ s) : (Finset.bipartiteAbove R t x).card = 2 := by
    have e : (Finset.bipartiteAbove R t x : Set V) = {y | R x y} := by
      ext y
      change y ∈ t.filter (R x) ↔ R x y
      exact ⟨fun a => (Finset.mem_filter.mp a).2, fun a =>
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, a⟩, a⟩⟩
    simpa only [Set.ncard_coe_finset] using (congrArg Set.ncard e).trans (h.1 x)
  have cols (z) (hz : z ∈ t) : (Finset.bipartiteBelow R s z).card = 2 := by
    obtain ⟨x, hx, hxz⟩ := (Finset.mem_filter.mp hz).2
    have e : (Finset.bipartiteBelow R s z : Set V) = {y | R y z} := by
      ext y
      change y ∈ s.filter (fun w => R w z) ↔ R y z
      exact ⟨fun a => (Finset.mem_filter.mp a).2, fun a =>
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, closed x y z hxz a (Finset.mem_filter.mp hx).2⟩, a⟩⟩
    simpa only [Set.ncard_coe_finset] using (congrArg Set.ncard e).trans (h.2 z)
  have eq := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := s) (t := t)
  rw [Finset.sum_congr rfl rows, Finset.sum_congr rfl cols] at eq
  have e : {y | ∃ x ∈ s, R x y} = (t : Set V) := by ext; simp [t]
  change ¬ s.card < {y | ∃ x ∈ s, R x y}.ncard
  rw [e, Set.ncard_coe_finset]
  simp only [Finset.sum_const, smul_eq_mul] at eq
  omega

private theorem small_uniform {R : V → V → Prop} (h : Lines R) (test : SmallTest R) :
    Uniform R := by
  intro P cl x y hx
  by_contra hy
  have left := tight h P cl
  have right := tight h (fun z => ¬ P z) (fun a b z ha hb hn hp => hn (cl b a z hb ha hp))
  have big : ¬ 2 * (Finset.univ.filter P).card ≤ Fintype.card V :=
    fun le => left (test _ ⟨x, by simp [hx]⟩ le)
  apply right
  apply test _ ⟨y, by simp [hy]⟩
  have card := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at card
  have le : 2 * (Finset.univ.filter fun z => ¬ P z).card ≤ Fintype.card V := by omega
  convert le using 4

private theorem shore_uniform {R : V → V → Prop} {U : Set V}
    (h : Lines R) (test : ShoreTest R U) : Uniform R := by
  have hit (P : V → Prop) (cl : ∀ x y z, R x z → R y z → P x → P y)
      (x : V) (hx : P x) : ∃ y, P y ∧ Port R U y := by
    let Q := fun y => P y ∧ (x ∈ U ↔ y ∈ U)
    by_contra no
    have same (a b) (ha : P a) (hab : R a b) : a ∈ U ↔ b ∈ U :=
      by_contra fun ne => no ⟨a, ha, b, hab, ne⟩
    have stable : ∀ a b z, R a z → R b z → Q a → Q b := by
      intro a b z ha hb hq
      have pb := cl a b z ha hb hq.1
      exact ⟨pb, (hq.2.trans (same a z hq.1 ha)).trans (same b z pb hb).symm⟩
    apply tight h Q stable
    have sub (A : V → Prop) (ha : ∀ y, A y → (x ∈ U ↔ y ∈ U)) :
        (↑(Finset.univ.filter A) : Set V) ⊆ U ∨ (↑(Finset.univ.filter A) : Set V) ⊆ Uᶜ := by
      by_cases hxu : x ∈ U
      · exact .inl fun y hy => (ha y (Finset.mem_filter.mp hy).2).mp hxu
      · exact .inr fun y hy h => hxu ((ha y (Finset.mem_filter.mp hy).2).mpr h)
    exact test.1 _ ⟨x, by simp [Q, hx]⟩ (sub Q fun _ hq => hq.2)
  intro P cl x y hx
  by_contra hy
  obtain ⟨a, ha, pa⟩ := hit P cl x hx
  obtain ⟨b, hb, pb⟩ := hit (fun z => ¬ P z)
    (fun a b z ha hb hn hp => hn (cl b a z hb ha hp)) y hy
  have path := test.2 a b pa pb
  apply hb
  clear hb pb
  induction path with
  | refl => exact ha
  | tail _ step ih =>
    obtain ⟨z, hu, hv⟩ := step
    exact cl _ _ z hu hv ih

end

private def Horizontal (s : V → Fin 2) (R : V → V → Prop) (i : Fin 2) (x y : V) : Prop :=
  x ≠ y ∧ if i = s x then R x y else R y x

private def Across (s : V → Fin 2) (R : V → V → Prop) : Prop :=
  ∀ x y, R x y → x ≠ y → s x ≠ s y

private def layers (s : V → Fin 2) (R : V → V → Prop) (h : Across s R)
    (i : Fin 2) : SimpleGraph V where
  Adj := Horizontal s R i
  symm := ⟨by
    rintro x y ⟨ne, a⟩
    refine ⟨ne.symm, ?_⟩
    split at a
    · have := h x y a ne
      rw [if_neg (show i ≠ s y by omega)]
      exact a
    · have := h y x a ne.symm
      rw [if_pos (show i = s y by omega)]
      exact a⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

private theorem horizontal_count (s : V → Fin 2) {R : V → V → Prop} (h : Lines R)
    (i : Fin 2) (v : V) :
    {w | Horizontal s R i v w}.ncard = if R v v then 1 else 2 := by
  let t := {w | if i = s v then R v w else R w v}
  have ht : t.ncard = 2 := by
    by_cases a : i = s v
    · simpa [t, a] using h.1 v
    · simpa [t, a] using h.2 v
  have eq : {w | Horizontal s R i v w} = t \ {v} := by
    ext w
    simp only [Horizontal, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, t]
    tauto
  rw [eq]
  by_cases hv : R v v
  · rw [Set.ncard_sdiff_singleton_of_mem (by simp [t, hv]), ht, if_pos hv]
  · have e : t \ {v} = t := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact and_iff_left_of_imp fun hy he => (show v ∉ t by simp [t, hv]) (he ▸ hy)
    rw [e, ht, if_neg hv]

private def Spans (A : Fin 2 → SimpleGraph V) (r : V → Bool) : Prop :=
  ∀ Q : V → Fin 2 → Prop,
    (∀ x y i, (A i).Adj x y → (Q x i ↔ Q y i)) →
    (∀ x, r x = true → ∀ i j, Q x i ↔ Q x j) →
    ∀ x i y j, Q x i → Q y j

private theorem spans_of_matrix {s : V → Fin 2} {R : V → V → Prop}
    (h : Lines R) (ac : Across s R) (u : Uniform R)
    (A : Fin 2 → SimpleGraph V) (r : V → Bool)
    (ha : ∀ i x y, Horizontal s R i x y → (A i).Adj x y)
    (hr : ∀ x, R x x → r x = true) : Spans A r := by
  intro Q horizontal vertical
  let opp (x : V) : Fin 2 := ⟨1 - (s x).val, by omega⟩
  have link (x y : V) (a : R x y) : Q x (s x) ↔ Q y (opp y) := by
    by_cases e : x = y
    · subst y
      exact vertical x (hr x a) _ _
    have diff := ac x y a e
    have eq : opp y = s x := by apply Fin.ext; simp only [opp]; omega
    rw [eq]
    exact horizontal x y _ (ha _ _ _ ⟨e, by simp [a]⟩)
  have rows (x y : V) : Q x (s x) → Q y (s y) :=
    u (fun z => Q z (s z)) (fun a b z az bz => ((link a z az).trans (link b z bz).symm).mp) x y
  have rep (x : V) (i : Fin 2) : ∃ y, Q x i ↔ Q y (s y) := by
    by_cases e : i = s x
    · exact ⟨x, by rw [e]⟩
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := {y | R y x}) (by rw [h.2 x]; decide)
    have eq : i = opp x := by apply Fin.ext; simp only [opp]; omega
    exact ⟨y, by rw [eq]; exact (link y x hy).symm⟩
  intro x i y j q
  obtain ⟨a, ea⟩ := rep x i
  obtain ⟨b, eb⟩ := rep y j
  exact eb.mpr (rows a b (ea.mp q))

private def ends (A : Fin 2 → SimpleGraph V) (r : V → Bool) :
    SimpleGraph {v : V // r v = true} where
  Adj x y := x ≠ y ∧ ∃ i, (A i).Reachable x.val y.val
  symm := ⟨by
    rintro x y ⟨h, i, p⟩
    exact ⟨h.symm, i, p.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem to_rung {A : Fin 2 → SimpleGraph V} {r : V → Bool} (h : Spans A r)
    (i : Fin 2) (v : V) : ∃ w, r w = true ∧ (A i).Reachable v w := by
  by_contra no
  let Q (x : V) (j : Fin 2) := j = i ∧ (A i).Reachable v x
  have hor (x y : V) (j : Fin 2) (a : (A j).Adj x y) : Q x j ↔ Q y j := by
    by_cases e : j = i
    · subst j
      exact ⟨fun p => ⟨rfl, p.2.trans a.reachable⟩, fun p => ⟨rfl, p.2.trans a.symm.reachable⟩⟩
    · simp [Q, e]
  have vert (x : V) (hx : r x = true) (j k : Fin 2) : Q x j ↔ Q x k :=
    ⟨fun p => (no ⟨x,hx,p.2⟩).elim, fun p => (no ⟨x,hx,p.2⟩).elim⟩
  have all := h Q hor vert v i v (if i = 0 then 1 else 0) ⟨rfl, .rfl⟩
  have := all.1
  split at this <;> omega

private theorem joined {A : Fin 2 → SimpleGraph V} {r : V → Bool} (h : Spans A r) :
    (ends A r).Preconnected := by
  intro a b
  let Q (x : V) (i : Fin 2) :=
    ∃ y, (ends A r).Reachable a y ∧ (A i).Reachable y.val x
  have move (x y : V) (i : Fin 2) (adj : (A i).Adj x y) : Q x i → Q y i := by
    rintro ⟨z, hz, p⟩
    exact ⟨z, hz, p.trans adj.reachable⟩
  have arrive (x : {v : V // r v = true}) (i : Fin 2) (q : Q x.val i) :
      (ends A r).Reachable a x := by
    obtain ⟨y, hy, p⟩ := q
    by_cases e : y = x
    · exact e ▸ hy
    exact hy.trans (Adj.reachable (show (ends A r).Adj y x from ⟨e, i, p⟩))
  have jump (x : V) (hx : r x = true) (i j : Fin 2) : Q x i → Q x j :=
    fun q => ⟨⟨x, hx⟩, arrive ⟨x, hx⟩ i q, .rfl⟩
  exact arrive b 0 (h Q (fun x y i e => ⟨move x y i e, move y x i e.symm⟩)
    (fun x hx i j => ⟨jump x hx i j, jump x hx j i⟩) a.val 0 b.val 0 ⟨a, .rfl, .rfl⟩)


private def Diagram {m : ℕ} (G : SimpleGraph (Fin (2 * m))) : Prop :=
  2 ≤ m ∧ IsKVertexConnected G 3 ∧
    ∃ p : Fin (2 * m) → Fin (2 * m), Function.Involutive p ∧ (∀ v, p v ≠ v) ∧
      (∀ v, ¬ (cycleGraph (2 * m)).Adj v (p v)) ∧
      (∀ u v, G.Adj u v ↔ (cycleGraph (2 * m)).Adj u v ∨ p u = v) ∧
      (∀ v, v.val % 2 ≠ (p v).val % 2) ∧
      ∃ page : Fin (2 * m) → Bool, (∀ v, page (p v) = page v) ∧
        ∀ i j, ((i < j ∧ j < p i ∧ p i < p j) ∨ (j < i ∧ i < p j ∧ p j < p i)) →
          page i ≠ page j

private def side {m : ℕ} (x : Fin (2 * m)) : Fin 2 := ⟨x.val % 2, by omega⟩

private theorem opposite {m : ℕ} {G : SimpleGraph (Fin (2 * m))} (h : Diagram G)
    (x y) (a : G.Adj x y) : side x ≠ side y := by
  obtain ⟨_, _, p, _, _, _, adj, par, _⟩ := h
  have one (u v : Fin (2 * m)) (e : (u - v).val = 1) : side u ≠ side v := by
    rw [Fin.sub_def] at e
    have d : 2 ∣ 2 * m := dvd_mul_right _ _
    have r := congrArg (fun n : ℕ => n % 2) e
    change (2 * m - v.val + u.val) % (2 * m) % 2 = 1 % 2 at r
    rw [Nat.mod_mod_of_dvd _ d] at r
    intro eq
    have k := congrArg Fin.val eq
    simp only [side] at k
    omega
  rcases (adj x y).mp a with c | e
  · rcases cycleGraph_adj'.mp c with k | k
    · exact one x y k
    · exact (one y x k).symm
  · subst y
    exact fun he => par x (congrArg Fin.val he)

/-- Diagrams with no proper three-edge separation. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))), Diagram G →
    (¬ ∃ U, ThreeCut G U) → Split G SmallTest

/-- At any proper three-edge separation, construct the two matrices
with strict expansion on each shore and linked crossing rows. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))), Diagram G →
    ∀ U, ThreeCut G U → Split G (fun R => ShoreTest R U)

lemma matrices (h1 : H1) (h2 : H2) {m : ℕ} {G : SimpleGraph (Fin (2 * m))}
    (h : Diagram G) : Split G Uniform := by
  by_cases cut : ∃ U, ThreeCut G U
  · obtain ⟨U, hu⟩ := cut
    obtain ⟨R, B, hr, hb, a, b, tr, tb⟩ := h2 m G h U hu
    exact ⟨R, B, hr, hb, a, b, shore_uniform hr tr, shore_uniform hb tb⟩
  · obtain ⟨R, B, hr, hb, a, b, tr, tb⟩ := h1 m G h cut
    exact ⟨R, B, hr, hb, a, b, small_uniform hr tr, small_uniform hb tb⟩

theorem main : H1 → H2 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1.H2 := by
  intro h1 h2 m hm p hp hn ha ht hc ho
  let G : SimpleGraph (Fin (2 * m)) := cycleGraph (2 * m) ⊔
    { Adj := fun u v => p u = v
      symm := ⟨by intro u v e; rw [← e, hp u]⟩
      loopless := ⟨hn⟩ }
  have h : Diagram G := ⟨hm, hc, p, hp, hn, ha, fun _ _ => Iff.rfl, ho, ht⟩
  obtain ⟨R, B, hr, hb, a, b, tr, tb⟩ := matrices h1 h2 h
  have ac : Across side R := fun x y e ne => opposite h x y ((a x y e).resolve_left ne)
  have bc : Across side B := fun x y e ne =>
    opposite h x y (((b x y).mp e).1.resolve_left ne)
  let A := layers side R ac
  let r := fun x => decide (R x x)
  have sub (i) : A i ≤ G := by
    intro x y e
    obtain ⟨ne, val⟩ := (show Horizontal side R i x y from e)
    split at val
    · exact (a x y val).resolve_left ne
    · exact ((a y x val).resolve_left ne.symm).symm
  have red : Spans A r :=
    spans_of_matrix hr ac tr A r (fun _ _ _ e => e) (fun _ e => decide_eq_true e)
  have blue : Spans (fun i => G \ A i) (fun x => !r x) := by
    apply spans_of_matrix hb bc tb
    · intro i x y e
      obtain ⟨ne, val⟩ := e
      change G.Adj x y ∧ ¬ Horizontal side R i x y
      split at val
      · rename_i eq
        obtain ⟨adj, no⟩ := (b x y).mp val
        exact ⟨adj.resolve_left ne, fun z => no (by simpa only [if_pos eq] using z.2)⟩
      · rename_i eq
        obtain ⟨adj, no⟩ := (b y x).mp val
        exact ⟨(adj.resolve_left ne.symm).symm, fun z => no (by simpa only [if_neg eq] using z.2)⟩
    · intro x e
      simp [r, ((b x x).mp e).2]
  refine ⟨A, r, sub, ?_, ?_, ?_⟩
  · intro i v
    change {w | Horizontal side R i v w}.ncard = if r v then 1 else 2
    simpa only [r, decide_eq_true_eq] using horizontal_count side hr i v
  · constructor
    · exact to_rung red
    · exact joined red
  · constructor
    · exact to_rung blue
    · exact joined blue

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1_H2_R1
