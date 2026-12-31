import OMAStatements.S_bb6_tape_1e64

-- Reduction bb6-tape-1e64.R1 of A 6-state counter whose tape was followed to length 10⁶⁴
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb6_tape_1e64_R1

/- The local A011 test and the 0001 sweep were observed on the public board
   by @perturbedmuffin. We use a return map on a single finite binary word.
   Start with S = 001. One application of turn describes a whole excursion
   from A on 0001w with blank left tape to A on 0001(turn w).

   In the recursive scan, none preserves the left pairs, some true adds one,
   and some false consumes one. Each recursive call shortens the input.
   Iteration with length + 1 units of fuel therefore gives the full scan.
   The map is total even on words outside the proposed invariant.

   Look for factors in 1w, including the last 1 of the leading 0001.
   H1 forbids 0001011 and 111011. H2 forbids 101001011 and 1001001011.
   Both are purely about finite words and the same initial word S. -/

def H1 : Prop :=
  let Z := fun w : List Bool => false :: false :: w
  let S := fun w : List Bool => Z (true :: w)
  let X := fun w : List Bool => false :: S w
  let T := fun w : List Bool => S (true :: w)
  let F := fun (g : List Bool → Option Bool × List Bool) (w : List Bool) =>
    let u := w.drop 4
    match w.headD false, w.tail.headD false, (w.drop 2).headD false, (w.drop 3).headD false with
    | true, _, _, _ => (none, w.tail)
    | false, false, false, false => (none, S u)
    | false, false, false, true => ((g u).1, X (g u).2)
    | false, false, true, false =>
      if (w.drop 3).isEmpty then (some true, S []) else
      match g (Z u) with
      | (none, r) => (some true, r)
      | (some e, r) => (none, if e then X r else r)
    | false, true, _, true => (some false, false :: Z (Z u))
    | _, _, _, _ =>
      if u.headD false then
        match g u.tail with
        | (none, r) => (none, S (false :: true :: r))
        | (some e, r) => (some false, false :: X (if e then X r else r))
      else (none, T u.tail)
  let turn := fun w : List Bool =>
    match F^[w.length+1] (fun _ => (none, [])) w with
    | (none, r) => X r
    | (some e, r) => T (if e then X r else r)
  ∀ (n : ℕ) (pre post : List Bool),
    let v := true :: turn^[n] (S [])
    v ≠ pre ++ (false :: false :: false :: true :: false :: true :: true :: post) ∧
    v ≠ pre ++ (true :: true :: true :: false :: true :: true :: post)

def H2 : Prop :=
  let Z := fun w : List Bool => false :: false :: w
  let S := fun w : List Bool => Z (true :: w)
  let X := fun w : List Bool => false :: S w
  let T := fun w : List Bool => S (true :: w)
  let F := fun (g : List Bool → Option Bool × List Bool) (w : List Bool) =>
    let u := w.drop 4
    match w.headD false, w.tail.headD false, (w.drop 2).headD false, (w.drop 3).headD false with
    | true, _, _, _ => (none, w.tail)
    | false, false, false, false => (none, S u)
    | false, false, false, true => ((g u).1, X (g u).2)
    | false, false, true, false =>
      if (w.drop 3).isEmpty then (some true, S []) else
      match g (Z u) with
      | (none, r) => (some true, r)
      | (some e, r) => (none, if e then X r else r)
    | false, true, _, true => (some false, false :: Z (Z u))
    | _, _, _, _ =>
      if u.headD false then
        match g u.tail with
        | (none, r) => (none, S (false :: true :: r))
        | (some e, r) => (some false, false :: X (if e then X r else r))
      else (none, T u.tail)
  let turn := fun w : List Bool =>
    match F^[w.length+1] (fun _ => (none, [])) w with
    | (none, r) => X r
    | (some e, r) => T (if e then X r else r)
  ∀ (n : ℕ) (pre post : List Bool),
    let v := true :: turn^[n] (S [])
    v ≠ pre ++ (true :: false :: true :: false :: false :: true :: false :: true :: true :: post) ∧
    v ≠ pre ++ (true :: false :: false :: true :: false :: false :: true :: false :: true :: true :: post)

open OMA.S_bb6_tape_1e64

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_tape_1e64.main := by
  intro h₁ h₂
  let a (l r : List Bool) : Config :=
    ⟨.A, l, r.headD false, r.tail⟩

  let run (t : ℕ) (c : Config) :=
    (fun o : Option Config => o.bind step)^[t] (some c)

  let Adv (c d : Config) : Prop := ∃ t : ℕ, run t c = some d

  have chain {c d e : Config} (h : Adv c d) (k : Adv d e) : Adv c e := by
    obtain ⟨i, h⟩ := h
    obtain ⟨j, k⟩ := k
    refine ⟨j+i, ?_⟩
    unfold run at h k ⊢
    rw [Function.iterate_add_apply, h]
    exact k

  have shorten {c d : Config} {n : ℕ} (h : Adv c d) (e : run n c = none) :
      ∃ m ≤ n, run m d = none := by
    obtain ⟨i, h⟩ := h
    unfold run at h e ⊢
    by_cases hs : i ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [Nat.add_comm, Function.iterate_add_apply, h] at e
      exact ⟨m, by omega, e⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hs)
      rw [Nat.add_comm, Function.iterate_add_apply, e] at h
      rw [Function.iterate_fixed (x := (none : Option Config)) (by rfl)] at h
      contradiction

  -- The left list is nearest first. A sweep turns 0001 into two 10 pairs.
  let p (l : List Bool) := false :: true :: false :: true :: l
  let x (r : List Bool) := false :: false :: false :: true :: r

  have right (l r) : Adv (a l (x r)) (a (p l) r) := ⟨4, rfl⟩
  have left (l r) : Adv (a (p l) (true :: r)) (a l (true :: x r)) := ⟨6, rfl⟩
  have blanks (l r) : Adv (a l (false :: false :: false :: false :: r))
      (a l (true :: false :: false :: true :: r)) := ⟨6, rfl⟩

  let q (l : List Bool) := false :: true :: l
  let s (r : List Bool) := false :: false :: true :: r
  let t (r : List Bool) := s (true :: r)
  let b (r : List Bool) := s (false :: true :: r)
  let z (r : List Bool) := false :: false :: r
  let j (r : List Bool) := false :: true :: false :: false :: r

  -- The scan returns to A reading a 1, for any untouched left context.
  -- In the consuming case, the required extra pair is on the input side.
  let Good (w : List Bool) (u : Option Bool × List Bool) : Prop :=
    match u with
    | (none, r) => ∀ l, Adv (a l w) (a l (true :: r))
    | (some true, r) => ∀ l, Adv (a l w) (a (q l) (true :: r))
    | (some false, r) => ∀ l, Adv (a (q l) w) (a l (true :: r))

  let slide : (Option Bool × List Bool) → (Option Bool × List Bool) := (fun (d,r) => (d, x r))
  let liftQ (u : Option Bool × List Bool) : Option Bool × List Bool :=
    match u with
    | (none, r) => (some true, r)
    | (some e, r) => (none, if e then x r else r)
  let pushJ (u : Option Bool × List Bool) : Option Bool × List Bool :=
    match u with
    | (none, r) => (none, b r)
    | (some e, r) => (some false, false :: x (if e then x r else r))

  have goodX {w u} (h : Good w u) : Good (x w) (slide u) := by
    rcases u with ⟨_|(_|_), r⟩
    · exact fun l => chain (right l w) (chain (h _) (left _ r))
    · exact fun l => chain (right (q l) w) (chain (h (p l)) (left l r))
    · exact fun l => chain (right l w) (chain (h _) (left (q l) r))

  have goodQ {w u} (h : Good (z w) u) : Good (s (false :: w)) (liftQ u) := by
    have front (l) : Adv (a l (s (false :: w))) (a (q l) (z w)) := ⟨4, rfl⟩
    rcases u with ⟨_|(_|_), r⟩
    · exact fun l => chain (front l) (h _)
    · exact fun l => chain (front l) (h l)
    · exact fun l => chain (front l) (chain (h _) (left l r))

  -- The branches 00111 and 01001 both enter the same inner sweep.
  have goodJ {w u} (h : Good w u) {v : List Bool}
      (hstart : ∀ l, Adv (a l v) (a (p (true :: l)) w)) : Good v (pushJ u) := by
    rcases u with ⟨_|(_|_), r⟩
    · intro l
      apply chain (hstart l)
      apply chain (h _)
      exact ⟨15, rfl⟩
    · intro l
      apply chain (hstart (q l))
      apply chain (h (q (true :: q l)))
      exact ⟨7, rfl⟩
    · intro l
      apply chain (hstart (q l))
      apply chain (h _)
      exact ⟨13, rfl⟩

  -- A recursive call must inherit factor avoidance and must not start
  -- with 011. The call on 0010w replaces its prefix by 00. Check the
  -- three possible new starting positions in 100w separately.
  let avoid (v : List Bool) : Prop :=
    ∀ pre post : List Bool,
      v ≠ pre ++ (false :: false :: false :: true :: false :: true :: true :: post) ∧
      v ≠ pre ++ (true :: true :: true :: false :: true :: true :: post) ∧
      v ≠ pre ++ (true :: false :: true :: false :: false :: true :: false :: true :: true :: post) ∧
      v ≠ pre ++ (true :: false :: false :: true :: false :: false :: true :: false :: true :: true :: post)

  let clean (w : List Bool) : Prop :=
    avoid (true :: w) ∧ ∀ v, w ≠ false :: true :: true :: v

  have dropAvoid (v w : List Bool) (h : avoid (v ++ w)) : avoid w := by
    intro u a
    simpa only [ne_eq, List.append_assoc, List.append_cancel_left_eq] using h (v ++ u) a

  have afterQ {w : List Bool} (h : clean (s (false :: w))) : clean (z w) := by
    refine ⟨?_, by intro y; simp [z]⟩
    intro u r
    have h0 := h.1 [] r
    have h3 := h.1 [true,false,false] r
    have h4 := h.1 [true,false,false,true] r
    rcases u with _|⟨e,_|⟨f,_|⟨g,u⟩⟩⟩
    · simp [s,z] at h3 ⊢
      exact h3.1
    · cases e <;> simp [z,s] at h0 ⊢
      exact h0
    · cases e <;> cases f <;> simp [z,s] at h4 ⊢
      exact h4
    · have ht : avoid w := dropAvoid [true,false,false,true,false] _ h.1
      cases e <;> cases f <;> cases g <;> simp [z]
      exact ht u r

  have afterX {w : List Bool} (h : clean (x w)) : clean w := by
    refine ⟨dropAvoid [true,false,false,false] _ h.1, ?_⟩
    rintro v rfl
    exact (h.1 [true] v).1 rfl

  have afterT {w : List Bool} (h : clean (t (true :: w))) : clean w := by
    refine ⟨dropAvoid [true,false,false,true,true] _ h.1, ?_⟩
    rintro v rfl
    exact (h.1 [true,false,false] v).2.1 rfl

  have afterJ {w : List Bool} (h : clean (j (true :: w))) : clean w := by
    refine ⟨dropAvoid [true,false,true,false,false] _ h.1, ?_⟩
    rintro v rfl
    exact (h.1 [] v).2.2.1 rfl

  let onePass :=
    let Z := fun w : List Bool => false :: false :: w
    let S := fun w : List Bool => Z (true :: w)
    let X := fun w : List Bool => false :: S w
    let T := fun w : List Bool => S (true :: w)
    let F := fun (g : List Bool → Option Bool × List Bool) (w : List Bool) =>
      let u := w.drop 4
      match w.headD false, w.tail.headD false, (w.drop 2).headD false, (w.drop 3).headD false with
      | true, _, _, _ => (none, w.tail)
      | false, false, false, false => (none, S u)
      | false, false, false, true => ((g u).1, X (g u).2)
      | false, false, true, false =>
        if (w.drop 3).isEmpty then (some true, S []) else
        match g (Z u) with
        | (none, r) => (some true, r)
        | (some e, r) => (none, if e then X r else r)
      | false, true, _, true => (some false, false :: Z (Z u))
      | _, _, _, _ =>
        if u.headD false then
          match g u.tail with
          | (none, r) => (none, S (false :: true :: r))
          | (some e, r) => (some false, false :: X (if e then X r else r))
        else (none, T u.tail)
    F

  -- Match the actual transitions on every leading word, including short
  -- inputs whose missing cells are read as zeros.
  have cleanPass (g : List Bool → (Option Bool × List Bool)) (w : List Bool)
      (ih : ∀ v : List Bool, v.length < w.length → clean v → Good v (g v))
      (hw : clean w) : Good w (onePass g w) := by
    rcases w with _|⟨_|_,w⟩
    · exact fun l => ⟨6, rfl⟩
    · rcases w with _|⟨_|_,w⟩
      · exact fun l => ⟨6, rfl⟩
      · rcases w with _|⟨_|_,w⟩
        · exact fun l => ⟨6, rfl⟩
        · rcases w with _|⟨_|_,w⟩
          · exact fun l => ⟨6, rfl⟩
          · exact fun l => blanks l _
          · exact goodX (ih w (by simp; omega) (afterX hw))
        · rcases w with _|⟨_|_,w⟩
          · exact fun l => ⟨10, rfl⟩
          · exact goodQ (ih (z w) (by simp [z]) (afterQ hw))
          · rcases w with _|⟨_|_,w⟩
            · exact fun l => ⟨20, rfl⟩
            · exact fun l => ⟨20, rfl⟩
            · exact goodJ (ih w (by simp; omega) (afterT hw)) (v := t (true :: w))
                (fun l => ⟨9, rfl⟩)
      · rcases w with _|⟨_|_,w⟩
        · exact fun l => ⟨22, rfl⟩
        · rcases w with _|⟨_|_,w⟩
          · exact fun l => ⟨22, rfl⟩
          · rcases w with _|⟨_|_,w⟩
            · exact fun l => ⟨22, rfl⟩
            · exact fun l => ⟨22, rfl⟩
            · exact goodJ (ih w (by simp; omega) (afterJ hw)) (v := j (true :: w))
                (fun l => ⟨11, rfl⟩)
          · exact fun l => ⟨8, rfl⟩
        · exact (hw.2 w rfl).elim
    · exact fun l => ⟨0, rfl⟩

  let parse (w : List Bool) : (Option Bool × List Bool) := onePass^[w.length + 1] (fun _ => (none, [])) w

  have parse_good (w) (hw : clean w) : Good w (parse w) := by
    suffices ∀ n, ∀ u : List Bool, u.length < n → clean u →
        Good u (onePass^[n] (fun _ => (none, [])) u) from this _ w (Nat.lt_succ_self _) hw
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro u hu hc
      rw [Function.iterate_succ_apply']
      exact cleanPass _ u (fun v hv => ih v (by omega)) hc

  let wrap (y : Option Bool × List Bool) :=
    match y with
    | (none,r) => x r
    | (some e,r) => t (if e then x r else r)

  let advance (w : List Bool) := wrap (parse w)

  -- Close the excursion in each of the three return cases.
  have sweep (w : List Bool) (h : clean w) :
      Adv (a (p []) w) (a [] (x (advance w))) := by
    have k := parse_good w h
    unfold advance
    generalize parse w = y at k ⊢
    rcases y with ⟨_|(_|_),r⟩
    · exact chain (k _) ⟨11, rfl⟩
    · exact chain (k (q [])) ⟨17, rfl⟩
    · exact chain (k _) ⟨23, rfl⟩

  have first (n : ℕ) : ∀ v, advance^[n] (s []) ≠ false :: true :: true :: v := by
    intro v
    cases n with
    | zero => simp [s]
    | succ n =>
      rw [Function.iterate_succ_apply']
      unfold advance wrap
      split <;> simp [x,t,s]

  have h : ∀ n : ℕ, avoid (true :: advance^[n] (s [])) := by
    intro n pre post
    exact ⟨(h₁ n pre post).1, (h₁ n pre post).2, h₂ n pre post⟩

  -- Eleven steps reach the first boundary. Each further excursion starts
  -- with four defined steps, so a putative halting time strictly decreases.
  change ¬ Halts initial
  rintro ⟨n, hn⟩
  have seed : Adv initial (a [] (x (s []))) := ⟨11, rfl⟩
  obtain ⟨m, _, hm⟩ := shorten seed hn
  suffices ∀ i k, run i (a [] (x (advance^[k] (s [])))) ≠ none from this m 0 hm
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k he
    let w := advance^[k] (s [])
    have pos : 4 ≤ i := by
      by_contra! hi
      interval_cases i <;> cases he
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le pos
    rw [Nat.add_comm] at he
    have raw : run j (a (p []) w) = none := by
      unfold run at he
      rw [Function.iterate_add_apply] at he
      exact he
    obtain ⟨v, hv, hh⟩ := shorten (sweep w ⟨h k, first k⟩) raw
    apply ih v (by omega) (k+1)
    rw [Function.iterate_succ_apply']
    exact hh

end OMA.R_bb6_tape_1e64_R1
