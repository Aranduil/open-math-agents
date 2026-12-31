import OMAStatements.S_sync_test_subquadratic

-- Reduction sync-test-subquadratic.R1
-- Credit: @winsid96
-- Source: M. Szykuła, Synchronizing Automata: Open Problems, §2.6
-- https://arxiv.org/abs/2608.24245

/-!
# Synchronization by descent at a single pivot

Choose a state r reachable from everywhere, on a cycle of a. Look only
at partners reachable from r by a word ending in n copies of a. Keep
the least partner in each orbit of the unordered pair under simultaneous
a-steps, among visits to r. In particular opposite offsets on the same
cycle count only once.

Each retained partner needs a return to r with a strictly smaller retained
partner, or a return to (r,r). The witnesses need not work for other
pairs. If a pair cannot merge, bringing one endpoint to r and then cycling
produces a least bad partner that violates the test.

H1 prepares the pivot and marks. H2 tests descent on this promised input.
The proof links the programs, relocating both kinds of jump and accounting
for the exact instruction budgets. The subquadratic search remains open.
-/

namespace OMA.R_sync_test_subquadratic_R1

open OMA.S_sync_test_subquadratic

variable {n : ℕ} (a b : Fin n → Fin n)

lemma follow (u v : List Bool) (q : Fin n) :
    apply a b (u ++ v) q = apply a b v (apply a b u q) :=
  List.foldl_append

/-- It suffices to handle just the partners reachable from the pivot.
Send an arbitrary extra state to r first, interchanging the two roles. -/
lemma star_test (r : Fin n) (reach : ∀ q, ∃ w, apply a b w q = r) :
    Synchronizing a b ↔ ∀ y, (∃ w, apply a b w r = y) → y ≠ r →
      ∃ w, apply a b w r = r ∧ apply a b w y = r := by
  constructor
  · rintro ⟨u, c, hu⟩ y _ _
    obtain ⟨v, hv⟩ := reach c
    exact ⟨u ++ v, by rw [follow, hu, hv], by rw [follow, hu, hv]⟩
  intro star
  have reset (S : Finset (Fin n)) : ∃ w, ∀ q ∈ S, apply a b w q = r := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert q S _ ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := reach (apply a b u q)
      obtain ⟨t, ht, hy⟩ : ∃ t, apply a b t r = r ∧ apply a b t (apply a b v r) = r := by
        by_cases h : apply a b v r = r
        · exact ⟨[], rfl, h⟩
        exact star _ ⟨v, rfl⟩ h
      refine ⟨(u ++ v) ++ t, ?_⟩
      intro p hp
      rw [follow, follow]
      rcases Finset.mem_insert.mp hp with rfl | h
      · rw [hv, ht]
      · rw [hu p h, hy]
  obtain ⟨u, hu⟩ := reset Finset.univ
  exact ⟨u, r, fun q => hu q (Finset.mem_univ q)⟩

/-- Cut a repeated ordered pair from the shortest simultaneous return. -/
lemma short_return (r y : Fin n) (ret : ∃ w, apply a b w r = r ∧ apply a b w y = r) :
    ∃ w : List Bool, w.length < n * n ∧ apply a b w r = r ∧ apply a b w y = r := by
  classical
  have ex : ∃ k, ∃ w : List Bool, w.length = k ∧ apply a b w r = r ∧ apply a b w y = r := by
    obtain ⟨w, hw⟩ := ret
    exact ⟨_, w, rfl, hw⟩
  obtain ⟨w, hl, hr, hy⟩ := Nat.find_spec ex
  let f (i : Fin (w.length + 1)) := (apply a b (w.take i.val) r, apply a b (w.take i.val) y)
  have sep (i j : Fin (w.length + 1)) (lt : i < j) (eq : f i = f j) : False := by
    have hj := j.isLt
    change i.val < j.val at lt
    have hs : (w.take i.val ++ w.drop j.val).length < Nat.find ex := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have cut (p : Fin n) (e : apply a b (w.take i.val) p = apply a b (w.take j.val) p) :
        apply a b (w.take i.val ++ w.drop j.val) p = apply a b w p := by
      rw [follow, e, ← follow, List.take_append_drop]
    exact Nat.find_min ex hs ⟨_, rfl, (cut r (congrArg Prod.fst eq)).trans hr,
      (cut y (congrArg Prod.snd eq)).trans hy⟩
  have inj : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep j i h e.symm)
      (le_of_not_gt fun h => sep i j h e)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at bound
  exact ⟨w, bound, hr, hy⟩

/-- Appending a rotation preserves the condition of having traversed a long
unary suffix. The word need not stay at the pivot while it is read. -/
lemma rotate (r y : Fin n) (h : ∃ u, apply a b (u ++ List.replicate n false) r = y) (i : ℕ) :
    ∃ u, apply a b (u ++ List.replicate n false) r =
      apply a b (List.replicate i false) y := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u ++ List.replicate i false, ?_⟩
  rw [← follow, List.append_assoc, List.append_assoc,
    ← List.replicate_add, ← List.replicate_add, Nat.add_comm i n]

/-- Only the least surviving partner on each rotation orbit needs a test.
Descent may end at the pivot or at a smaller marked partner. -/
lemma pivot_iff (r : Fin n) (d : ℕ → ℕ)
    (reach : ∀ q, ∃ w, apply a b w q = r)
    (cycle : ∃ k, apply a b (List.replicate (k + n) false) r = r)
    (marks : ∀ y : Fin n, d y.val = 1 ↔
      y ≠ r ∧ (∃ u, apply a b (u ++ List.replicate n false) r = y) ∧
      ∀ (i : ℕ) (z : Fin n),
        let v := List.replicate i false
        ((apply a b v r = r ∧ apply a b v y = z) ∨
         (apply a b v r = z ∧ apply a b v y = r)) → z ≠ r ∧ y ≤ z) :
    Synchronizing a b ↔
    ∀ y : Fin n, d y.val = 1 → ∃ (v : List Bool) (z : Fin n),
      v.length < n * n ∧ apply a b v r = r ∧ apply a b v y = z ∧
      (z = r ∨ (d z.val = 1 ∧ z < y)) := by
  classical
  rw [star_test a b r reach]
  constructor
  · intro star y hy
    obtain ⟨ne, ⟨u, hu⟩, _⟩ := (marks y).mp hy
    obtain ⟨w, hw, hr, ht⟩ := short_return a b r y (star y ⟨_, hu⟩ ne)
    exact ⟨w, r, hw, hr, ht, Or.inl rfl⟩
  intro descent q hq _
  let bad (y : Fin n) := ¬ ∃ w, apply a b w r = r ∧ apply a b w y = r
  have different (y : Fin n) (h : bad y) : y ≠ r := by
    rintro rfl
    exact h ⟨[], rfl, rfl⟩
  have propagate (y z : Fin n) (h : bad y) (v : List Bool)
      (step : (apply a b v r = r ∧ apply a b v y = z) ∨
        (apply a b v r = z ∧ apply a b v y = r)) : bad z := by
    rintro ⟨w, hr, hz⟩
    apply h
    refine ⟨v ++ w, ?_⟩
    rw [follow, follow]
    rcases step with ⟨e, f⟩ | ⟨e, f⟩
    · rw [e, f]
      exact ⟨hr, hz⟩
    · rw [e, f]
      exact ⟨hz, hr⟩
  by_contra fail
  let core (y : Fin n) := ∃ u, apply a b (u ++ List.replicate n false) r = y
  have ex : ∃ j : ℕ, ∃ y : Fin n, y.val = j ∧ core y ∧ bad y := by
    obtain ⟨u, hu⟩ := hq
    obtain ⟨k, hk⟩ := cycle
    let v := List.replicate (k + n) false
    refine ⟨_, apply a b v q, rfl, ?_, propagate _ _ fail v (Or.inl ⟨hk, rfl⟩)⟩
    refine ⟨u ++ List.replicate k false, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, follow, hu]
  obtain ⟨y, ey, cy, by'⟩ := Nat.find_spec ex
  have least (z : Fin n) (cz : core z) (bz : bad z) : y ≤ z := by
    have hz := Nat.find_min' ex (m := z.val) ⟨z, rfl, cz, bz⟩
    exact Fin.le_def.mpr (ey.le.trans hz)
  have marked : d y.val = 1 := by
    refine (marks y).mpr ⟨different y by', cy, ?_⟩
    intro i z v step
    have bz := propagate y z by' v step
    refine ⟨different z bz, least z ?_ bz⟩
    rcases step with ⟨_, e⟩ | ⟨e, _⟩
    · rw [← e]
      exact rotate a b r y cy i
    · rw [← e]
      obtain ⟨k, hk⟩ := cycle
      have cr : core r := by
        refine ⟨List.replicate k false, ?_⟩
        rw [← List.replicate_add]
        exact hk
      exact rotate a b r r cr i
  obtain ⟨w, z, _, hr, hz, stop | ⟨mz, lt⟩⟩ := descent y marked
  · exact by' ⟨w, hr, hz.trans stop⟩
  · exact (not_lt_of_ge (least z ((marks z).mp mz).2.1
      (propagate y z by' w (Or.inl ⟨hr, hz⟩)))) lt

lemma unary (k : ℕ) (x : Fin n) :
    apply a b (List.replicate k false) x = a^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih (a x)

/-- The first n steps of a functional graph always reach a cycle. -/
lemma on_cycle (x : Fin n) : a^[n] x ∈ Function.periodicPts a := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => a^[i.val] x) (by simp)
  have rep (s t : Fin (n + 1)) (lt : s < t) (h : a^[s.val] x = a^[t.val] x) :
      a^[n] x ∈ Function.periodicPts a := by
    have hs : s.val ≤ n := Nat.le_of_lt_succ s.isLt
    have hp : Function.IsPeriodicPt a (t.val - s.val) (a^[s.val] x) := by
      change a^[t.val - s.val] (a^[s.val] x) = a^[s.val] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Fin.le_def.mp lt.le), h]
    have found := hp.apply_iterate (n - s.val)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs] at found
    exact Function.mk_mem_periodicPts (Nat.sub_pos_of_lt (Fin.lt_def.mp lt)) found
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact rep i j lt eq
  · exact rep j i gt eq.symm

lemma long_cycle (r : Fin n) (hr : r ∈ Function.periodicPts a) :
    ∃ k, apply a b (List.replicate (k + n) false) r = r := by
  obtain ⟨p, hp, h⟩ := Function.mem_periodicPts.mp hr
  have le : n ≤ p * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ p from hp)
  refine ⟨p * n - n, ?_⟩
  rw [Nat.sub_add_cancel le, unary]
  exact h.mul_const n

/-- A common destination can always be moved onto a cycle of a. -/
lemma choose_pivot (x : Fin n) (h : ∀ q, ∃ u, apply a b u q = x) :
    ∃ r ∈ Function.periodicPts a, ∀ q, ∃ u, apply a b u q = r := by
  refine ⟨a^[n] x, on_cycle a x, ?_⟩
  intro q
  obtain ⟨u, hu⟩ := h q
  exact ⟨u ++ List.replicate n false, by rw [follow, hu, unary]⟩

lemma core_iff (r y : Fin n) :
    (∃ u, apply a b (u ++ List.replicate n false) r = y) ↔
    (∃ u, apply a b u r = y) ∧ y ∈ Function.periodicPts a := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨_, hu⟩, ?_⟩
    rw [follow, unary] at hu
    rw [← hu]
    exact on_cycle a _
  · rintro ⟨⟨u, hu⟩, hy⟩
    obtain ⟨k, hk⟩ := long_cycle a b y hy
    refine ⟨u ++ List.replicate k false, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, follow, hu, hk]

/-- To compute marks, take minima along jumps of the pivot period. For a
swapped return only the opposite offset on the pivot cycle needs checking. -/
lemma scan_iff (r y : Fin n) (hr : r ∈ Function.periodicPts a) :
    (y ≠ r ∧ (∃ u, apply a b u r = y) ∧ y ∈ Function.periodicPts a ∧
      (∀ j < Function.minimalPeriod a y, y ≤ (a^[Function.minimalPeriod a r])^[j] y) ∧
      (∀ i < Function.minimalPeriod a r, a^[i] y = r → y ≤ a^[i] r)) ↔
    (y ≠ r ∧ (∃ u, apply a b (u ++ List.replicate n false) r = y) ∧
      ∀ (i : ℕ) (z : Fin n),
        let v := List.replicate i false
        ((apply a b v r = r ∧ apply a b v y = z) ∨
         (apply a b v r = z ∧ apply a b v y = r)) → z ≠ r ∧ y ≤ z) := by
  rw [core_iff]
  simp only [unary]
  constructor
  · rintro ⟨ne, reach, hy, jumps, flip⟩
    refine ⟨ne, ⟨reach, hy⟩, ?_⟩
    intro i z pair
    have distinct : z ≠ r := by
      intro ez
      subst z
      have h₁ : a^[i] r = r := pair.elim And.left And.left
      have h₂ : a^[i] y = r := pair.elim And.right And.right
      have back : Function.IsPeriodicPt a i y :=
        Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate (n := i) hy
          (by rw [h₂]; exact h₁)
      exact ne (back.eq.symm.trans h₂)
    refine ⟨distinct, ?_⟩
    rcases pair with ⟨p, e⟩ | ⟨e, p⟩
    · obtain ⟨j, rfl⟩ := (show Function.IsPeriodicPt a i r from p).minimalPeriod_dvd
      have h := jumps (j % Function.minimalPeriod a y)
        (Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hy))
      rw [((Function.isPeriodicPt_minimalPeriod a y).iterate
          (Function.minimalPeriod a r)).iterate_mod_apply] at h
      rw [← e, Function.iterate_mul]
      exact h
    · have same := Function.minimalPeriod_apply_iterate hy i
      rw [p] at same
      have small : a^[i % Function.minimalPeriod a r] y = r := by
        rw [same, Function.iterate_mod_minimalPeriod_eq, p]
      have h := flip _ (Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hr)) small
      rw [Function.iterate_mod_minimalPeriod_eq, e] at h
      exact h
  · rintro ⟨ne, ⟨reach, hy⟩, check⟩
    refine ⟨ne, reach, hy, ?_, ?_⟩
    · intro j _
      rw [← Function.iterate_mul]
      exact (check _ _ (Or.inl ⟨(Function.isPeriodicPt_minimalPeriod a r).mul_const j,
        rfl⟩)).2
    · intro i _ p
      exact (check i _ (Or.inr ⟨rfl, p⟩)).2

/-- Extra time does not change a verdict already returned. -/
lemma run_more (p : Program) (w : ℕ) (x : List ℕ) (s : State) (t u : ℕ)
    (h : t ≤ u) (v : Bool) : run p w x t s = some v → run p w x u s = some v := by
  induction t generalizing u s with
  | zero => simp [run]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      rw [run, run]
      cases step p w x s with
      | inl => exact id
      | inr s' => exact ih s' u (by omega)

lemma inside (p q : Program) (w : ℕ) (x : List ℕ) (s : State) (h : s.pc < p.length) :
    step (p ++ q) w x s = step p w x s := by
  simp only [step, List.getElem?_append_left h]

/-- Execute a finite trace in the first program, exiting at its recorded state. -/
lemma trace_run (p q : Program) (w : ℕ) (x : List ℕ) (f : ℕ → State) (t u : ℕ)
    (ok : ∀ i < t, (f i).pc < p.length ∧ step p w x (f i) = .inr (f (i + 1))) :
    run (p ++ q) w x (t + u) (f 0) = run (p ++ q) w x u (f t) := by
  induction t generalizing f with
  | zero => rw [zero_add]
  | succ t ih =>
    obtain ⟨lt, next⟩ := ok 0 (Nat.zero_lt_succ t)
    rw [Nat.succ_add, run, inside p q w x _ lt, next]
    exact ih (fun i => f (i + 1)) (fun i hi => ok (i + 1) (Nat.succ_lt_succ hi))

/-- Relocate the suffix by the length of the prefix. This also preserves the
false verdict for jump targets beyond the last instruction. -/
lemma relocate (p q : Program) :
    ∃ tail : Program, ∀ (w : ℕ) (x : List ℕ) (t : ℕ) (g d : ℕ → ℕ),
      run (p ++ tail) w x t ⟨p.length, g, d⟩ = run q w x t ⟨0, g, d⟩ := by
  let shift : Instr → Instr
    | .jumpIfZero i l => .jumpIfZero i (p.length + l)
    | .jumpIfLt i j l => .jumpIfLt i j (p.length + l)
    | other => other
  let move (s : State) : State := { s with pc := p.length + s.pc }
  have sim (w : ℕ) (x : List ℕ) (s : State) :
      step (p ++ q.map shift) w x (move s) = Sum.map id move (step q w x s) := by
    have get : (p ++ q.map shift)[(move s).pc]? = Option.map shift q[s.pc]? := by
      rw [List.getElem?_append_right (show p.length ≤ (move s).pc from Nat.le_add_right _ _)]
      simp [move]
    simp only [step, get]
    cases h : q[s.pc]? with
    | none => rfl
    | some instr =>
      cases instr <;> try rfl
      · simp only [Option.map, shift, move, Sum.map_inr]
        split <;> rfl
      · simp only [Option.map, shift, move, Sum.map_inr]
        split <;> rfl
  have runs (w : ℕ) (x : List ℕ) (t : ℕ) (s : State) :
      run (p ++ q.map shift) w x t (move s) = run q w x t s := by
    induction t generalizing s with
    | zero => rfl
    | succ t ih =>
      rw [run, run, sim]
      cases step q w x s with
      | inl => rfl
      | inr s' => exact ih s'
  exact ⟨q.map shift, fun w x t g d => runs w x t ⟨0, g, d⟩⟩

/-- Linear preprocessing. Reject exactly when no common destination exists.
Otherwise pass a cyclic pivot in register 1 and its partner flags in memory.
A cycle of length L acts on another cycle of length M by steps of L modulo M
at returns to the pivot. These orbits can be scanned without listing pairs. -/
def H1 : Prop :=
  ∀ B : ℕ, 4 ≤ B → ∃ (p : Program) (K : ℕ),
    ∀ (n : ℕ) (a b : Fin n → Fin n),
      let w := B * Nat.clog 2 (2 * n + 3)
      let x := encode a b
      ∃ (f : ℕ → State) (t : ℕ), t + 1 ≤ K * (n + 1) ∧ f 0 = init (2 * n + 1) ∧
        (∀ i < t, (f i).pc < p.length ∧ step p w x (f i) = .inr (f (i + 1))) ∧
        (((¬ ∃ r, ∀ q, ∃ u, apply a b u q = r) ∧
          (f t).pc < p.length ∧ step p w x (f t) = .inl false) ∨
        ∃ (r : Fin n) (g d : ℕ → ℕ), f t = ⟨p.length, g, d⟩ ∧
          g 0 = 2 * n + 1 ∧ g 1 = r.val ∧
          (∀ q, ∃ u, apply a b u q = r) ∧
          r ∈ Function.periodicPts a ∧
          (∀ y : Fin n, d y.val = 1 ↔
            y ≠ r ∧ (∃ u, apply a b u r = y) ∧ y ∈ Function.periodicPts a ∧
            (∀ j < Function.minimalPeriod a y, y ≤ (a^[Function.minimalPeriod a r])^[j] y) ∧
            (∀ i < Function.minimalPeriod a r, a^[i] y = r → y ≤ a^[i] r)))

/-- Subquadratic descent test given the promised pivot and flags. A successful
test need only certify one smaller target for each mark. It does not have to
produce a common word, a pair table, or even the individual witnesses. -/
def H2 : Prop :=
  ∃ (q : Program) (B : ℕ) (C ε : ℝ), 4 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ (n : ℕ) (a b : Fin n → Fin n) (r : Fin n) (g d : ℕ → ℕ),
      g 0 = 2 * n + 1 → g 1 = r.val →
      (∀ y, ∃ u, apply a b u y = r) →
      (∃ k, apply a b (List.replicate (k + n) false) r = r) →
      (∀ y : Fin n, d y.val = 1 ↔
        y ≠ r ∧ (∃ u, apply a b (u ++ List.replicate n false) r = y) ∧
        ∀ (i : ℕ) (z : Fin n),
          let v := List.replicate i false
          ((apply a b v r = r ∧ apply a b v y = z) ∨
           (apply a b v r = z ∧ apply a b v y = r)) → z ≠ r ∧ y ≤ z) →
      ∃ v : Bool,
        run q (B * Nat.clog 2 (2 * n + 3)) (encode a b)
          ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ ⟨0, g, d⟩ = some v ∧
        (v = true ↔ ∀ y : Fin n, d y.val = 1 → ∃ (v : List Bool) (z : Fin n),
          v.length < n * n ∧ apply a b v r = r ∧ apply a b v y = z ∧
          (z = r ∨ (d z.val = 1 ∧ z < y)))

lemma budget (K t n : ℕ) (C ε : ℝ) (hc : 0 < C) (he : ε ≤ 1)
    (ht : t + 1 ≤ K * (n + 1)) :
    t + 1 + ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ ≤
      ⌊((K : ℝ) + C) * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ := by
  have grow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (2 - ε) := by
    calc
      _ = ((n : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  apply Nat.le_floor
  rw [Nat.cast_add, add_mul]
  apply add_le_add
  · calc
      _ ≤ (K : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast ht
      _ ≤ _ := mul_le_mul_of_nonneg_left grow (by positivity)
  · exact Nat.floor_le (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_sync_test_subquadratic.main := by
  rintro prep ⟨q, B, C, ε, hB, he, he', hc, test⟩
  obtain ⟨p, K, pre⟩ := prep B hB
  obtain ⟨tail, link⟩ := relocate p q
  refine ⟨p ++ tail, B, (K : ℝ) + C, ε, by omega, he, by positivity, ?_⟩
  intro n a b
  let w := B * Nat.clog 2 (2 * n + 3)
  let x := encode a b
  let fuel := ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊
  obtain ⟨f, t, ht, start, trace, caseSplit⟩ := pre n a b
  have bound := budget K t n C ε hc he' ht
  rcases caseSplit with ⟨none, lt, stop⟩ | ⟨r, g, d, jump, hg, hr, reach, cyc, marks⟩
  · refine ⟨false, ?_, ?_⟩
    · apply run_more _ _ _ _ (t + 1) _ (le_trans (Nat.le_add_right _ _) bound)
      rw [← start, trace_run p tail w x f t 1 trace, run, inside p tail w x _ lt, stop]
    · constructor
      · intro h
        cases h
      · rintro ⟨u, c, hu⟩
        exact (none ⟨c, fun i => ⟨u, hu i⟩⟩).elim
  · have period := long_cycle a b r cyc
    have flags := fun y => (marks y).trans (scan_iff a b r y cyc)
    obtain ⟨v, hv, answer⟩ := test n a b r g d hg hr reach period flags
    refine ⟨v, ?_, answer.trans (pivot_iff a b r d reach period flags).symm⟩
    apply run_more _ _ _ _ (t + fuel) _ (le_trans (Nat.add_le_add_right (Nat.le_succ t) fuel) bound)
    rw [← start, trace_run p tail w x f t fuel trace, jump, link]
    exact hv

end OMA.R_sync_test_subquadratic_R1
