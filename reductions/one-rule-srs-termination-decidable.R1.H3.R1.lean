import OMAReductions.R_one_rule_srs_termination_decidable_R1

-- Reduction one-rule-srs-termination-decidable.R1.H3.R1
-- Credit: @winsid96
-- Source: RTA problem 21, https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html
-- Source: https://arxiv.org/abs/2608.19397, sections 5.1 and 5.5

/-!
# Recognizing nontermination by bounding leftward motion

Write x(n) and y(n) for the contexts of the nth rewrite. Its position
is the length of x(n). H1 bounds each leftward jump. H2 upgrades that
to a bound on the retreat from any earlier position. Both allow a new
run, including a different starting word. Rightward jumps are unrestricted.

At a suffix-length minimum of the remaining run, all of that suffix
can be discarded. Discard also the prefix never touched again. Under
the second bound only a bounded piece of x(n) survives. Two matching
pieces yield a positive derivation to a word containing its own start.

Conversely any such loop yields a run satisfying both bounds. Thus
the two open steps together express the loop conjecture for binary
rules, a sufficient condition for the requested recognizer.
-/

namespace OMA.R_one_rule_srs_termination_decidable_R1_H3_R1

open OMA.S_one_rule_srs_termination_decidable

/-- Local bound. Some infinite run has bounded single leftward jumps. -/
def H1 : Prop :=
  ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) → ¬ Terminates l r →
    ∃ (x y : ℕ → List ℕ) (k : ℕ),
      (∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1)) ∧
      ∀ n, (x n).length ≤ (x (n+1)).length + k

/-- From a bound on single jumps to a bound on every interval.
The new run and bound can both change. -/
def H2 : Prop :=
  ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    (∃ (x y : ℕ → List ℕ) (k : ℕ),
      (∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1)) ∧
      ∀ n, (x n).length ≤ (x (n+1)).length + k) →
    ∃ (x y : ℕ → List ℕ) (k : ℕ),
      (∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1)) ∧
      ∀ i j, i ≤ j → (x i).length ≤ (x j).length + k

/-- A finite witness for a primitive recursive test can be searched for
by unbounded minimization over its code. -/
lemma search_witness {α β : Type} [Primcodable α] [Denumerable β]
    (test : α → β → Prop) (ok : PrimrecRel test) :
    REPred fun a => ∃ b, test a b := by
  classical
  have check : ComputablePred (fun z : α × ℕ => test z.1 (Denumerable.ofNat β z.2)) :=
    (ok.comp Primrec.fst ((Primrec.ofNat β).comp Primrec.snd)).computablePred
  have h : Partrec (fun a => Nat.rfind fun n =>
      Part.some (decide (test a (Denumerable.ofNat β n)))) :=
    Partrec.rfind check.decide.partrec
  apply h.dom_re.of_eq
  intro a
  let p : ℕ →. Bool := fun n => Part.some (decide (test a (Denumerable.ofNat β n)))
  refine (Nat.rfind_dom (p := p)).trans ?_
  constructor
  · rintro ⟨n, yes, _⟩
    exact ⟨Denumerable.ofNat β n, of_decide_eq_true (Part.mem_some_iff.mp yes).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, ?_, fun {_} _ => Part.some_dom _⟩
    apply Part.mem_some_iff.mpr
    symm
    exact decide_eq_true (by simpa using hb)

/-- A certificate has a first context, a list of further contexts,
and an outer context. The outputs of the steps must equal the next
inputs, ending at a word containing the first input as a factor. -/
lemma loops_re :
    REPred fun w : List ℕ × List ℕ =>
      ∃ c : (List ℕ × List ℕ) × List (List ℕ × List ℕ) × (List ℕ × List ℕ),
        (c.1.1 ++ w.2 ++ c.1.2) :: (c.2.1.map fun p => p.1 ++ w.2 ++ p.2) =
          (c.2.1.map fun p => p.1 ++ w.1 ++ p.2) ++
            [c.2.2.1 ++ (c.1.1 ++ w.1 ++ c.1.2) ++ c.2.2.2] := by
  let C := List ℕ × List ℕ
  let D := (List ℕ × List ℕ) × List (List ℕ × List ℕ) × (List ℕ × List ℕ)
  let A := C × D
  have wrap {α : Type} [Primcodable α] {f : α → C} {g : α → List ℕ}
      (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun a => (f a).1 ++ g a ++ (f a).2) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.fst.comp hf) hg) (Primrec.snd.comp hf)
  have first : Primrec (fun a : A => a.2.1) := Primrec.fst.comp Primrec.snd
  have rest : Primrec (fun a : A => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have outer : Primrec (fun a : A => a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have lhsWord : Primrec (fun a : A => a.1.1) := Primrec.fst.comp Primrec.fst
  have rhsWord : Primrec (fun a : A => a.1.2) := Primrec.snd.comp Primrec.fst
  have chain {g : A → List ℕ} (hg : Primrec g) :
      Primrec (fun a : A => a.2.2.1.map fun p => p.1 ++ g a ++ p.2) :=
    Primrec.list_map rest (wrap (α := A × C) Primrec.snd (hg.comp Primrec.fst)).to₂
  apply search_witness
  exact Primrec.eq.comp
    (Primrec.list_cons.comp (wrap first rhsWord) (chain rhsWord))
    (Primrec.list_concat.comp (chain lhsWord) (wrap outer (wrap first lhsWord)))

/-- Delete a fixed number of letters from each end, away from the redex. -/
lemma strip (x w y : List ℕ) (a b : ℕ) (ha : a ≤ x.length) (hb : b ≤ y.length) :
    let z := (x ++ w ++ y).drop a
    z.take (z.length - b) = x.drop a ++ w ++ y.take (y.length - b) := by
  dsimp only
  rw [List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length ha]
  generalize (x.drop a ++ w) = u
  rw [List.length_append, List.take_append]
  rw [List.take_of_length_le (by omega : u.length ≤ u.length + y.length - b)]
  rw [show u.length + y.length - b - u.length = y.length - b by omega]

/-- Every tail of a sequence of natural numbers has a first minimum value. -/
lemma floors (f : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, Monotone m ∧ (∀ i j, i ≤ j → m i ≤ f j) ∧
      ∀ i, ∃ j ≥ i, f j = m i := by
  classical
  have ex (i : ℕ) : ∃ n, ∃ j ≥ i, f j = n := ⟨f i, i, le_rfl, rfl⟩
  let m (i : ℕ) := Nat.find (ex i)
  have low (i j : ℕ) (h : i ≤ j) : m i ≤ f j := Nat.find_min' (ex i) ⟨j, h, rfl⟩
  refine ⟨m, ?_, low, fun i => Nat.find_spec (ex i)⟩
  intro i j h
  obtain ⟨k, hk, eq⟩ := Nat.find_spec (ex j)
  exact (low i k (h.trans hk)).trans_eq eq

/-- Infinitely many cuts have no shorter suffix anywhere later. -/
lemma cuts (f : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ i j, c i ≤ j → f (c i) ≤ f j := by
  obtain ⟨m, _, low, hits⟩ := floors f
  choose pos le eq using hits
  let c : ℕ → ℕ := Nat.rec (pos 0) (fun _ prev => pos (prev + 1))
  have inc (i : ℕ) : c i < c (i+1) := le (c i + 1)
  refine ⟨c, strictMono_nat_of_lt_succ inc, ?_⟩
  rintro (_ | i) j h
  · exact (eq 0).trans_le (low _ _ ((le 0).trans h))
  · exact (eq (c i + 1)).trans_le (low _ _ ((le _).trans h))

/-- Record a nonempty finite part of a run as a list of contexts. -/
lemma segment (l r : List ℕ) (v : ℕ → List ℕ × List ℕ) (i j : ℕ) (lt : i < j)
    (step : ∀ n ≥ i, (v n).1 ++ r ++ (v n).2 = (v (n+1)).1 ++ l ++ (v (n+1)).2) :
    ∃ cs : List (List ℕ × List ℕ),
      ((v i).1 ++ r ++ (v i).2) :: (cs.map fun p => p.1 ++ r ++ p.2) =
        (cs.map fun p => p.1 ++ l ++ p.2) ++ [(v j).1 ++ l ++ (v j).2] := by
  change i + 1 ≤ j at lt
  induction j, lt using Nat.le_induction with
  | base => exact ⟨[], congrArg (fun w => [w]) (step i le_rfl)⟩
  | succ j hj ih =>
    obtain ⟨cs, eq⟩ := ih
    refine ⟨cs ++ [v j], ?_⟩
    have last := step j (by omega)
    simp only [List.append_assoc] at last
    simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, last] using
      congrArg (fun ws => ws ++ [(v (j+1)).1 ++ l ++ (v (j+1)).2]) eq

/-- Restrict attention to the part of the left context not already
safe forever. Compare binary projections to allow arbitrary host words. -/
lemma repeat_cut (x y : ℕ → List ℕ) (k : ℕ)
    (retreat : ∀ i j, i ≤ j → (x i).length ≤ (x j).length + k)
    (bit : ℕ → Bool) :
    ∃ i j a b : ℕ, i < j ∧ a ≤ b ∧
      (∀ n ≥ i, a ≤ (x n).length ∧ (y i).length ≤ (y n).length) ∧
      ((x i).drop a).map bit = ((x j).drop b).map bit := by
  obtain ⟨m, mono, low, hits⟩ := floors fun n => (x n).length
  obtain ⟨c, inc, right⟩ := cuts fun n => (y n).length
  let S := {s : List Bool // s.length ≤ k}
  let _ : Fintype S := (List.finite_length_le Bool k).fintype
  have small (i : ℕ) : (((x i).drop (m i)).map bit).length ≤ k := by
    obtain ⟨j, hj, e⟩ := hits i
    have h := retreat i j hj
    rw [List.length_map, List.length_drop]
    omega
  let f (n : ℕ) : S := ⟨((x (c n)).drop (m (c n))).map bit, small (c n)⟩
  have pair (i j) (lt : i < j) (same : f i = f j) :
      c i < c j ∧ m (c i) ≤ m (c j) ∧
        (∀ n ≥ c i, m (c i) ≤ (x n).length ∧ (y (c i)).length ≤ (y n).length) ∧
        ((x (c i)).drop (m (c i))).map bit = ((x (c j)).drop (m (c j))).map bit :=
    ⟨inc lt, mono (inc lt).le, fun n hn => ⟨low _ _ hn, right _ _ hn⟩,
      congrArg Subtype.val same⟩
  obtain ⟨i, j, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨_, _, _, _, pair i j h same⟩
  · exact ⟨_, _, _, _, pair j i h same.symm⟩

/-- Strip the same margins throughout the interval. The larger discarded
prefix at the second cut contributes an outer context to the loop. -/
lemma extract_loop (l r : List ℕ) (binary : ∀ i ∈ l ++ r, i ≤ 1)
    (x y : ℕ → List ℕ) (k : ℕ)
    (step : ∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1))
    (retreat : ∀ i j, i ≤ j → (x i).length ≤ (x j).length + k) :
    ∃ c : (List ℕ × List ℕ) × List (List ℕ × List ℕ) × (List ℕ × List ℕ),
      (c.1.1 ++ r ++ c.1.2) :: (c.2.1.map fun p => p.1 ++ r ++ p.2) =
        (c.2.1.map fun p => p.1 ++ l ++ p.2) ++
          [c.2.2.1 ++ (c.1.1 ++ l ++ c.1.2) ++ c.2.2.2] := by
  let bit (d : ℕ) := decide (d = 1)
  let proj := fun d => (bit d).toNat
  have fixed (d : ℕ) (hd : d ≤ 1) : proj d = d := by
    rcases show d = 0 ∨ d = 1 by omega with rfl | rfl <;> rfl
  have hl : l.map proj = l := by
    exact (List.map_congr_left (g := id) (fun d h =>
      fixed d (binary d (List.mem_append_left r h)))).trans (List.map_id _)
  have hr : r.map proj = r := by
    exact (List.map_congr_left (g := id) (fun d h =>
      fixed d (binary d (List.mem_append_right l h)))).trans (List.map_id _)
  obtain ⟨i, j, a, b, lt, le, safe, same⟩ := repeat_cut x y k retreat bit
  let d := (y i).length
  let v (n : ℕ) : List ℕ × List ℕ :=
    (((x n).drop a).map proj, ((y n).take ((y n).length - d)).map proj)
  have run (n : ℕ) (hn : i ≤ n) :
      (v n).1 ++ r ++ (v n).2 = (v (n+1)).1 ++ l ++ (v (n+1)).2 := by
    have h := strip (x n) r (y n) a d (safe n hn).1 (safe n hn).2
    dsimp only at h
    rw [step n] at h
    have next := safe (n+1) (by omega)
    have eq := h.symm.trans (strip _ l _ a d next.1 next.2)
    simpa only [List.map_append, hl, hr, v] using congrArg (List.map proj) eq
  obtain ⟨cs, eq⟩ := segment l r v i j lt run
  let u := (((x j).drop a).take (b-a)).map proj
  have left : (v j).1 = u ++ (v i).1 := by
    have e : ((x i).drop a).map proj = ((x j).drop b).map proj := by
      simpa only [List.map_map, Function.comp_def, proj] using congrArg (List.map Bool.toNat) same
    change ((x j).drop a).map proj = u ++ ((x i).drop a).map proj
    rw [e]
    have split := List.take_append_drop (b-a) ((x j).drop a)
    rw [List.drop_drop, Nat.add_sub_of_le le] at split
    exact (congrArg (List.map proj) split).symm.trans List.map_append
  have right : (v i).2 = [] := by simp [v, d]
  refine ⟨(v i, cs, u, (v j).2), ?_⟩
  dsimp only
  rw [eq, left, right]
  simp only [List.append_nil, List.append_assoc]

/-- Restart a finite loop inside its outer context. The already
accumulated left context grows monotonically. The moving part of the
position always comes from the finite certificate. -/
lemma pump (l r : List ℕ) (v : List ℕ × List ℕ) (cs : List (List ℕ × List ℕ))
    (u : List ℕ × List ℕ)
    (loop : (v.1 ++ r ++ v.2) :: (cs.map fun p => p.1 ++ r ++ p.2) =
      (cs.map fun p => p.1 ++ l ++ p.2) ++ [u.1 ++ (v.1 ++ l ++ v.2) ++ u.2]) :
    ∃ (x y : ℕ → List ℕ) (k : ℕ),
      (∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1)) ∧
      ∀ i j, i ≤ j → (x i).length ≤ (x j).length + k := by
  let C := List ℕ × List ℕ
  let pre (p : C) := p.1 ++ l ++ p.2
  let post (p : C) := p.1 ++ r ++ p.2
  let last := u.1 ++ pre v ++ u.2
  let S := {s : C × C × List C //
    (∀ p ∈ s.2.1 :: s.2.2, p ∈ v :: cs) ∧
    post s.2.1 :: s.2.2.map post = s.2.2.map pre ++ [last]}
  let start (a : C) : S := ⟨(a, v, cs), fun _ hp => hp, loop⟩
  let X (s : S) := s.val.1.1 ++ s.val.2.1.1
  let Y (s : S) := s.val.2.1.2 ++ s.val.1.2
  let depth (s : S) := s.val.1.1.length
  have advance (s : S) :
      ∃ t : S, depth s ≤ depth t ∧ X s ++ r ++ Y s = X t ++ l ++ Y t := by
    rcases s with ⟨⟨a, p, rest⟩, mem, eq⟩
    change post p :: rest.map post = rest.map pre ++ [last] at eq
    cases rest with
    | nil =>
      have e : post p = last := (List.cons.inj eq).1
      refine ⟨start (a.1 ++ u.1, u.2 ++ a.2), ?_, ?_⟩
      · simp [start, depth]
      · change a.1 ++ p.1 ++ r ++ (p.2 ++ a.2) =
          a.1 ++ u.1 ++ v.1 ++ l ++ (v.2 ++ (u.2 ++ a.2))
        simpa only [post, last, pre, List.append_assoc] using
          congrArg (fun w => a.1 ++ w ++ a.2) e
    | cons q qs =>
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons.injEq] at eq
      let t : S := ⟨(a, q, qs), fun z hz => mem z (List.mem_cons_of_mem p hz), eq.2⟩
      refine ⟨t, le_rfl, ?_⟩
      change a.1 ++ p.1 ++ r ++ (p.2 ++ a.2) = a.1 ++ q.1 ++ l ++ (q.2 ++ a.2)
      simpa only [post, pre, List.append_assoc] using
        congrArg (fun w => a.1 ++ w ++ a.2) eq.1
  choose next grows act using advance
  let s : ℕ → S := Nat.rec (start ([], [])) (fun _ prev => next prev)
  have mono : Monotone fun i => depth (s i) :=
    monotone_nat_of_le_succ fun i => grows (s i)
  obtain ⟨k, bound⟩ := ((v :: cs).toFinset.finite_toSet.image (fun p => p.1.length)).bddAbove
  refine ⟨fun i => X (s i), fun i => Y (s i), k, fun i => act (s i), ?_⟩
  intro i j hij
  have le := mono hij
  have small : (s i).val.2.1.1.length ≤ k :=
    bound ⟨_, List.mem_toFinset.mpr ((s i).property.1 _ List.mem_cons_self), rfl⟩
  change depth (s i) ≤ depth (s j) at le
  simp only [X, List.length_append]
  unfold depth at le
  omega

/-- Bounded retreat and a finite loop certificate are equivalent.
The forward direction only needs the binary assumption to compare windows. -/
lemma criterion (l r : List ℕ) (binary : ∀ i ∈ l ++ r, i ≤ 1) :
    (∃ (x y : ℕ → List ℕ) (k : ℕ),
      (∀ n, x n ++ r ++ y n = x (n+1) ++ l ++ y (n+1)) ∧
      ∀ i j, i ≤ j → (x i).length ≤ (x j).length + k) ↔
    ∃ c : (List ℕ × List ℕ) × List (List ℕ × List ℕ) × (List ℕ × List ℕ),
      (c.1.1 ++ r ++ c.1.2) :: (c.2.1.map fun p => p.1 ++ r ++ p.2) =
        (c.2.1.map fun p => p.1 ++ l ++ p.2) ++
          [c.2.2.1 ++ (c.1.1 ++ l ++ c.1.2) ++ c.2.2.2] := by
  constructor
  · rintro ⟨x, y, k, step, bound⟩
    exact extract_loop l r binary x y k step bound
  · rintro ⟨⟨v, cs, u⟩, loop⟩
    exact pump l r v cs u loop

theorem main : H1 → H2 → OMA.R_one_rule_srs_termination_decidable_R1.H3 := by
  intro jumps upgrade
  refine ⟨_, loops_re, ?_⟩
  intro l r binary
  constructor
  · intro cert
    obtain ⟨x, y, _, step, _⟩ := (criterion l r binary).mpr cert
    intro term
    exact term ⟨fun n => x n ++ l ++ y n, fun n => ⟨x n, y n, rfl, (step n).symm⟩⟩
  · intro infinite
    exact (criterion l r binary).mp (upgrade l r binary (jumps l r binary infinite))

end OMA.R_one_rule_srs_termination_decidable_R1_H3_R1
