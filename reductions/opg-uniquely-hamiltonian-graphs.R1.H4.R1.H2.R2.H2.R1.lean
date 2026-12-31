import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2

-- Reduction opg-uniquely-hamiltonian-graphs.R1.H4.R1.H2.R2.H2.R1 of step opg-uniquely-hamiltonian-graphs.R1.H4.R1.H2.R2.H2
-- Credit: @kumagi

/-!
# From support to an exact trace obstruction

A successful branch in the signed walk expansion contributes a full unit
of 2^n. If each vertex has at most two supported neighbours, distinct
successful children are impossible. The quartic case is reduced to
excluding a single scalar value on just half the sign assignments.
We use #402766 by @kumagi for the sign flip and walk extraction.
The leaf and path arguments below adapt its proofs of full_positive
and close_edge to exact weights and two simultaneous continuations.
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2_H2_R1

open SimpleGraph Finset OMA.S_opg_uniquely_hamiltonian_graphs
open OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2
  (walk_positive close_edge missing_cancel)
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V →
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    ∀ x y, B x y → (2 : ℤ)^Fintype.card V ≤ U x y ∧
      ((∀ i, #(univ.filter (B i)) ≤ 2) → U x y = (2 : ℤ)^Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 → ∀ r : V,
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    (∑ s ∈ univ.filter (fun s : V → Bool => s r = false),
      (∏ i, t s i) * Matrix.trace (A s ^ Fintype.card V)) ≠
      (Fintype.card V : ℤ) * 2^Fintype.card V

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem leaf (l : List V) (hl : l.length = Fintype.card V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let b := ∑ s : V → Bool, (∏ i, t s i) * (l.map (t s)).prod
    b = 0 ∨ (b = (2 : ℤ)^Fintype.card V ∧ ∀ a : V, a ∈ l) := by
  intro t b
  by_cases h : ∀ a : V, a ∈ l
  · refine Or.inr ⟨?_, h⟩
    have all : l.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (h i)
    have nod : l.Nodup := by
      apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp
      change l.toFinset.card = l.length
      rw [all, card_univ, hl]
    have one (s : V → Bool) : (∏ i, t s i) * (l.map (t s)).prod = 1 := by
      rw [← List.prod_toFinset (t s) nod, all, ← Finset.prod_mul_distrib]
      exact prod_eq_one fun i _ => by cases e : s i <;> simp [t, e]
    simp [b, one]
  · obtain ⟨a, ha⟩ := not_forall.mp h
    exact Or.inl (missing_cancel l a ha)

/-- A vertex y with predecessor b and a productive continuation to z.
Reading the rest of the cycle in either direction certifies both neighbours. -/
private theorem turn {x y b z : V} (p : G.Walk b x) (w : G.Walk z x)
    (hyb : G.Adj y b) (hyz : G.Adj y z) (hn : 3 ≤ Fintype.card V)
    (hl : p.length + w.length + 2 = Fintype.card V)
    (hall : ∀ a, a = y ∨ a ∈ p.support ∨ a ∈ w.support) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    b ≠ z ∧ B y b ∧ B y z := by
  intro t A U B
  have useEdge {i j : V} (h : G.Adj y i) (e : G.Adj y j) (q : G.Walk i x) (r : G.Walk j x)
      (len : r.length + q.length + 2 = Fintype.card V)
      (cov : ∀ a, a = y ∨ a ∈ r.support ∨ a ∈ q.support) :
      i ≠ j ∧ B y i := by
    let a := (q.append r.reverse).concat e.symm
    have la : a.length = Fintype.card V - 1 := by
      simp only [a, Walk.length_concat, Walk.length_append, Walk.length_reverse]
      omega
    have fa (v : V) : v ∈ a.support := by
      simp only [a, Walk.support_concat, List.mem_append, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse, List.mem_singleton]
      exact (cov v).elim (fun hv => Or.inr hv) (fun hv => Or.inl hv.symm)
    have hp : a.IsPath := by
      rw [Walk.isPath_def]
      apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (a.support : Multiset V))).mp
      change a.support.toFinset.card = a.support.length
      rw [show a.support.toFinset = univ from eq_univ_of_forall fun v =>
        List.mem_toFinset.mpr (fa v), card_univ, Walk.length_support, la]
      omega
    refine ⟨?_, h, ne_of_gt ?_⟩
    · rintro rfl
      unfold a at hp
      rw [Walk.concat_eq_append] at hp
      have he := (Walk.isPath_iff_nil.mp hp.of_append_left).eq_nil
      have le := congrArg Walk.length he
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_nil] at le
      omega
    · have val := (walk_positive G y i (Fintype.card V - 1) [] (by simp; omega)).2
        a la (fun v => Or.inr (fa v))
      simpa only [List.map_nil, List.prod_nil, mul_one] using val
  obtain ⟨ne, hz⟩ := useEdge hyz hyb w p hl hall
  exact ⟨ne.symm, (useEdge hyb hyz p w (by omega) fun a => (hall a).imp_right Or.symm).2, hz⟩

omit [Fintype V] in
private theorem third {S : Finset V} {i j k : V}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (cap : #S ≤ 2) : j = k := by
  have sub : ({i,j} : Finset V) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  have e := eq_of_subset_of_card_le sub (by simpa [hij] using cap)
  rw [← e] at hk
  exact ((mem_insert.mp hk).resolve_left hik.symm |> mem_singleton.mp).symm

/-- Keep the prefix backwards, excluding y itself. Its support supplies
precisely the factors held fixed in the expansion. -/
theorem branch (hn : 3 ≤ Fintype.card V) (x : V) (k : ℕ) {b y : V}
    (p : G.Walk b x) (hyb : G.Adj y b) (hlen : p.length + k + 1 = Fintype.card V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    let f := ∑ s : V → Bool, ((∏ i, t s i) * (p.support.map (t s)).prod) * (A s ^ k) y x
    f ≠ 0 →
      ((∃ w : G.Walk y x, w.length = k ∧ ∀ a, a ∈ p.support ∨ a ∈ w.support) ∧
      (2 : ℤ)^Fintype.card V ≤ f ∧
      ((∀ i, #(univ.filter (B i)) ≤ 2) → f = (2 : ℤ)^Fintype.card V)) := by
  induction k generalizing b y with
  | zero =>
    intro t A U B f hf
    by_cases he : y = x
    · subst y
      have e : f = ∑ s : V → Bool, (∏ i, t s i) * (p.support.map (t s)).prod := by simp [f]
      rw [e] at hf ⊢
      obtain ⟨hval, hall⟩ := (leaf p.support (by simpa using hlen)).resolve_left hf
      exact ⟨⟨.nil, rfl, fun a => Or.inl (hall a)⟩, hval.ge, fun _ => hval⟩
    · exact (hf (by simp [f, he])).elim
  | succ k ih =>
    intro t A U B f hf
    let q := Walk.cons hyb p
    let g (z : V) := ∑ s : V → Bool,
      ((∏ i, t s i) * (q.support.map (t s)).prod) * (A s ^ k) z x
    let F (z : V) := if G.Adj y z then g z else 0
    have expansion : f = ∑ z, F z := by
      simp only [f, pow_succ', Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases e : G.Adj y z
      · simp [F, g, q, A, e, mul_assoc, mul_left_comm]
      · simp [F, A, e]
    have live (z : V) (hz : F z ≠ 0) :
        G.Adj y z ∧ b ≠ z ∧ B y b ∧ B y z ∧
        (∃ w : G.Walk z x, w.length = k ∧ ∀ a, a ∈ q.support ∨ a ∈ w.support) ∧
        (2 : ℤ)^Fintype.card V ≤ F z ∧
        ((∀ i, #(univ.filter (B i)) ≤ 2) → F z = (2 : ℤ)^Fintype.card V) := by
      have e : G.Adj y z := by by_contra h; simp [F, h] at hz
      have ez : F z = g z := if_pos e
      rw [ez] at hz ⊢
      obtain ⟨⟨w, hw, hall⟩, lower, exactVal⟩ := ih q e.symm
        (by simp only [q, Walk.length_cons]; omega) hz
      obtain ⟨hne, prev, next⟩ := turn p w hyb e hn (by omega) (fun a => by
        simpa only [q, Walk.support_cons, List.mem_cons, or_assoc] using hall a)
      exact ⟨e, hne, prev, next, ⟨w, hw, hall⟩, lower, exactVal⟩
    rw [expansion] at hf ⊢
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨e, hne, prev, nxt, ⟨w, hw, hall⟩, lower, exactVal⟩ := live z hz
    refine ⟨⟨.cons e w, by simp [hw], fun a => ?_⟩, lower.trans ?_, fun cap => ?_⟩
    · simpa [q, or_assoc, or_comm, or_left_comm] using hall a
    · apply single_le_sum (f := F) _ (mem_univ z)
      intro j _
      by_cases h : F j = 0
      · exact h.ge
      · exact le_trans (by positivity) (live j h).2.2.2.2.2.1
    · rw [sum_eq_single_of_mem z (mem_univ z) ?_]
      · exact exactVal cap
      intro j _ hj
      by_contra h
      obtain ⟨_, hb, _, bj, _⟩ := live j h
      exact hj (third (mem_filter.mpr ⟨mem_univ b, prev⟩)
        (mem_filter.mpr ⟨mem_univ j, bj⟩) (mem_filter.mpr ⟨mem_univ z, nxt⟩) hb hne (cap y))

theorem quantized : H1 := by
  intro V _ _ G _ hn t A U B x y h
  have e := branch hn x (Fintype.card V - 1) (.nil : G.Walk x x) h.1.symm (by simp; omega)
  simp only [Walk.support_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] at e
  exact (e h.2).2

theorem two_at_every_root (hn : 3 ≤ Fintype.card V) (v : V) (c : G.Walk v v)
    (hc : IsHamiltonCycle G c) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    ∀ i, 2 ≤ #(univ.filter (B i)) := by
  intro t A U B i
  have run {j : V} (w : G.Walk i j) (h : G.Adj i j)
      (hl : w.length = Fintype.card V - 1) (hall : ∀ a, a ∈ w.support) :
      2 ≤ #(univ.filter (B i)) := by
    cases w with
    | nil => exact (G.irrefl h).elim
    | @cons _ z _ e w =>
      rw [Walk.length_cons] at hl
      obtain ⟨hne, hj, hz⟩ := turn (.nil : G.Walk j j) w h e hn (by simp; omega)
        (fun a => by
          rcases List.mem_cons.mp (hall a) with ha | ha
          · exact Or.inl ha
          · exact Or.inr (Or.inr ha))
      have sub : ({j,z} : Finset V) ⊆ univ.filter (B i) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hz⟩))
      exact (card_pair_eq_two_iff.mpr hne).symm.le.trans (card_le_card sub)
  suffices ∀ d : G.Walk i i, IsHamiltonCycle G d → 2 ≤ #(univ.filter (B i)) from
    this (c.rotate i (hc.2 i)) ⟨by simpa using hc.1, fun a =>
      (c.mem_support_rotate_iff i (hc.2 i)).mpr (hc.2 a)⟩
  intro d hd
  cases d with
  | nil => exact (hd.1.ne_nil rfl).elim
  | @cons _ j _ h w =>
    have hp := ((Walk.cons_isCycle_iff w h).mp hd.1).1
    have full (a : V) : a ∈ w.support := by
      rcases List.mem_cons.mp (hd.2 a) with ha | ha
      · rw [ha]; exact w.end_mem_support
      · exact ha
    exact run w.reverse h (by rw [Walk.length_reverse, (hp.isHamiltonian_of_mem full).length_eq])
      (by simpa only [Walk.support_reverse, List.mem_reverse] using full)


theorem trace_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    (∑ s : V → Bool, (∏ i, t s i) * Matrix.trace (A s ^ Fintype.card V)) =
      ∑ i, ∑ j ∈ univ.filter (B i), U i j := by
  intro t A U B
  have step (s : V → Bool) : A s ^ Fintype.card V = A s * A s ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [step, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · have a : (∑ s, (∏ k, t s k) * (A s i j * (A s ^ (Fintype.card V - 1)) j i)) = U i j := by
      simp [U, A, e, mul_assoc]
    rw [a]
    by_cases h : U i j = 0 <;> simp [e, h]
  · simp [A, e]

/-- At the exact exceptional trace, every vertex has precisely two supported
neighbours. Conversely a nonempty support with cap two forces equality. -/
theorem scalar (q : H1) (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let U := fun x y => ∑ s : V → Bool,
      ((∏ i, t s i) * t s x) * (A s ^ (Fintype.card V - 1)) y x
    let B := fun x y => G.Adj x y ∧ U x y ≠ 0
    (∑ s : V → Bool, (∏ i, t s i) * Matrix.trace (A s ^ Fintype.card V)) =
        (Fintype.card V : ℤ) * (2 * 2^Fintype.card V) ↔
      (∃ x y, B x y) ∧ ∀ i, #(univ.filter (B i)) ≤ 2 := by
  intro t A U B
  let S i := univ.filter (B i)
  let u := (2 : ℤ)^Fintype.card V
  have pos : 0 < u := by unfold u; positivity
  have lower (i j : V) (hj : j ∈ S i) : u ≤ U i j := (q V G hn i j (mem_filter.mp hj).2).1
  have hits (h : ∃ x y, B x y) : ∀ i, 2 ≤ #(S i) := by
    obtain ⟨x, y, e, ne⟩ := h
    obtain ⟨d, hd, _⟩ := close_edge G hn x y e ne
    exact two_at_every_root hn x d hd
  have ident := trace_sum G (by omega)
  change (∑ s : V → Bool, (∏ i, t s i) * Matrix.trace (A s ^ Fintype.card V)) =
    ∑ i, ∑ j ∈ S i, U i j at ident
  rw [ident, show (Fintype.card V : ℤ) * (2 * 2^Fintype.card V) =
    ∑ _i : V, 2 * u by simp [u]]
  constructor
  · intro he
    have h : ∃ x y, B x y := by
      by_contra! h
      have hz (i : V) : S i = ∅ := filter_eq_empty_iff.mpr fun j _ => h i j
      have np : 0 < (Fintype.card V : ℤ) := by omega
      simp only [hz, sum_empty, sum_const_zero, sum_const, card_univ, nsmul_eq_mul] at he
      exact (ne_of_gt (show 0 < (Fintype.card V : ℤ) * (2 * u) by positivity)) he.symm
    refine ⟨h, fun i => ?_⟩
    by_contra! hi
    have base (x : V) : (#(S x) : ℤ) * u ≤ ∑ j ∈ S x, U x j := by
      simpa using sum_le_sum (lower x)
    apply he.symm.not_lt
    apply sum_lt_sum
    · intro x _
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hits h x) pos.le) (base x)
    · exact ⟨i, mem_univ i, lt_of_lt_of_le
        (mul_lt_mul_of_pos_right (by exact_mod_cast hi) pos) (base i)⟩
  · rintro ⟨h, cap⟩
    refine sum_congr rfl fun i _ => ?_
    have exactU (j : V) (hj : j ∈ S i) : U i j = u := (q V G hn i j (mem_filter.mp hj).2).2 cap
    rw [sum_congr rfl exactU, sum_const, show #(S i) = 2 from le_antisymm (cap i) (hits h i)]
    simp

/-- Complementary sign assignments make identical contributions. -/
theorem half_trace (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    let t := fun (s : V → Bool) (i : V) => if s i then (-1 : ℤ) else 1
    let A := fun s => Matrix.of (fun i j => if G.Adj i j then t s i else 0)
    let f := fun s => (∏ i, t s i) * Matrix.trace (A s ^ Fintype.card V)
    (∑ s, f s) = 2 * ∑ s ∈ univ.filter (fun s : V → Bool => s r = false), f s := by
  intro t A f
  let flip := fun (s : V → Bool) (i : V) => !(s i)
  have inv : Function.Involutive flip := by intro s; funext i; simp [flip]
  have same (s : V → Bool) : f (flip s) = f s := by
    have ht (i : V) : t (flip s) i = -t s i := by cases h : s i <;> simp [flip, t, h]
    have ha : A (flip s) = -A s := by
      ext i j
      by_cases e : G.Adj i j <;> simp [A, ht, e]
    unfold f
    rw [ha, ← neg_one_smul ℤ (A s), smul_pow, Matrix.trace_smul]
    simp only [ht, Finset.prod_neg, card_univ, smul_eq_mul]
    have e : (-1 : ℤ)^Fintype.card V * (-1)^Fintype.card V = 1 := by
      rw [← mul_pow]; simp
    rw [mul_mul_mul_comm, e, one_mul]
  let g (s : V → Bool) := if s r = false then f s else 0
  rw [Finset.sum_filter, two_mul]
  change _ = (∑ s, g s) + ∑ s, g s
  conv_rhs => rhs; rw [← Equiv.sum_comp (inv.toPerm) g]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  change f s = g s + g (flip s)
  unfold g
  rw [same]
  cases h : s r <;> simp [flip, h]

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2.H2 := by
  intro q gap V _ _ G _ reg t A B h
  obtain ⟨x, _, _⟩ := id h
  have hn := G.degree_lt_card_verts x
  rw [reg x] at hn
  by_contra! hc
  have e := (scalar q (by omega) G).mpr ⟨h, hc⟩
  rw [half_trace G x] at e
  apply gap V G reg x
  rw [← mul_left_cancel_iff_of_pos (show (0 : ℤ) < 2 by decide), e]
  ring

theorem criterion : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2.H2 ↔ H2 := by
  refine ⟨?_, main quantized⟩
  intro orig V _ _ G _ reg r t A e
  have hn := G.degree_lt_card_verts r
  rw [reg r] at hn
  obtain ⟨h, cap⟩ := (scalar quantized (by omega) G).mp (by
    rw [half_trace G r, e]
    ring)
  obtain ⟨i, hi⟩ := orig V G reg h
  exact hi.not_ge (cap i)

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R2_H2_R1
