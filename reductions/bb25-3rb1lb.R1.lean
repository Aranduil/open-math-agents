import OMAStatements.S_bb25_3rb1lb

-- Reduction bb25-3rb1lb.R1 of BB(2,5): does the machine 1RB3RB1LB2RA---_2LA2RB1LA4LB0RA ever halt?
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The halting channel (no 4 left of the head, no 3 right of it, 44 only from 33, 33 only next to 31) follows the
-- desk note of @perturbedmuffin (27 Dec 2026); here it is proved in Lean as one invariant.

/-!
Proved here, with no hypothesis, by induction on `run`: along the run, as long as neither pattern of `H1`, `H2` occurs,
* no `4` is left of the head and no `3` is right of it;
* no two adjacent `4` are right of the head and no two adjacent `3` are left of it;
* the head is never on a `4` with a `4` to its right, nor on a `3` with a `3` to its left or a `4` to its right;
* the head is never in state `A` on a `1` with a `3` to its left, nor in state `A` on a `4` (the only halting entry).
The only way to break this is to enter state `A` on the `1` of a pair `3 1` left of the head, which needs the head in
state `B` on a `0` (`H1`) or on a `2` (`H2`) just right of that pair.

Open: `H1`, `H2`. Checked numerically: in 2e9 steps from the blank tape neither pattern occurs (a pair `3 1` left of
the head is made only 3 times, all before step 3.2e6). A window search (windows of 2 to 6 cells around the head,
with and without consistent n-grams) reaches both patterns, so they are not excluded by a local invariant.
-/

namespace OMA.R_bb25_3rb1lb_R1
open OMA.S_bb25_3rb1lb
open State Symbol

/-- no two adjacent cells equal to `x` -/
private def C (x : Symbol) : List Symbol → Prop
  | a :: b :: t => ¬(a = x ∧ b = x) ∧ C x (b :: t)
  | _ => True

private theorem C_tail {x : Symbol} : ∀ {l : List Symbol}, C x l → C x l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

private theorem C_cons {x w : Symbol} {l : List Symbol} (h : C x l) (hw : w = x → l.headD s0 ≠ x) :
    C x (w :: l) := by
  cases l with
  | nil => trivial
  | cons y t => exact ⟨fun ⟨h1, h2⟩ => hw h1 h2, h⟩

private theorem C_two {x : Symbol} (hx : x ≠ s0) : ∀ {l : List Symbol}, C x l → l.headD s0 = x →
    l.tail.headD s0 ≠ x
  | [], _, _ => fun e => hx e.symm
  | [_], _, _ => fun e => hx e.symm
  | _ :: _ :: _, h, hl => fun hz => h.1 ⟨hl, hz⟩

private theorem headD_ne {x : Symbol} {l : List Symbol} (h : x ∉ l) (hx : x ≠ s0) : l.headD s0 ≠ x := by
  cases l with
  | nil => exact fun e => hx e.symm
  | cons y t => intro e; exact h (e ▸ List.mem_cons_self ..)

private theorem nm_tail {x : Symbol} {l : List Symbol} (h : x ∉ l) : x ∉ l.tail :=
  fun hm => h (List.mem_of_mem_tail hm)

/-- the local invariant -/
private def inv (c : Cfg) : Prop :=
  s4 ∉ c.l ∧ s3 ∉ c.r ∧ C s4 c.r ∧ C s3 c.l ∧
  (c.h = s4 → c.r.headD s0 ≠ s4) ∧ (c.h = s3 → c.l.headD s0 ≠ s3) ∧ (c.h = s3 → c.r.headD s0 ≠ s4) ∧
  (c.q = A → c.h = s1 → c.l.headD s0 ≠ s3) ∧ (c.q = A → c.h ≠ s4)

private theorem s4ne : s4 ≠ s0 := fun e => Symbol.noConfusion e
private theorem s3ne : s3 ≠ s0 := fun e => Symbol.noConfusion e

private theorem pair13 : ∀ {l : List Symbol}, l.headD s0 = s1 → l.tail.headD s0 = s3 →
    ∃ l', l = s1 :: s3 :: l'
  | [], h1, _ => Symbol.noConfusion h1
  | [_], _, h2 => Symbol.noConfusion h2
  | _ :: _ :: t, h1, h2 => ⟨t, by simp only [List.headD_cons, List.tail_cons] at h1 h2; subst h1; subst h2; rfl⟩

/-- one step keeps the invariant, unless the machine sits on one of the two patterns of `H1`, `H2` -/
private theorem inv_step (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol)
    (hi : inv ⟨q, l, h, r⟩) (n1 : ∀ l', (⟨q, l, h, r⟩ : Cfg) ≠ ⟨B, s1 :: s3 :: l', s0, r⟩)
    (n2 : ∀ l', (⟨q, l, h, r⟩ : Cfg) ≠ ⟨B, s1 :: s3 :: l', s2, r⟩) :
    ∃ d, step ⟨q, l, h, r⟩ = some d ∧ inv d := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hi
  simp only at i1 i2 i3 i4 i5 i6 i7 i8 i9
  have rh3 : r.headD s0 ≠ s3 := headD_ne i2 s3ne
  have lh4 : l.headD s0 ≠ s4 := headD_ne i1 s4ne
  cases q <;> cases h
  · -- A0: 1RB
    exact ⟨_, rfl, by simpa using i1, nm_tail i2, C_tail i3, C_cons i4 (fun e => Symbol.noConfusion e),
      fun hh => C_two s4ne i3 hh, fun hh => absurd hh rh3, fun hh => absurd hh rh3,
      fun e => State.noConfusion e, fun e => State.noConfusion e⟩
  · -- A1: 3RB
    exact ⟨_, rfl, by simpa using i1, nm_tail i2, C_tail i3, C_cons i4 (fun _ => i8 rfl rfl),
      fun hh => C_two s4ne i3 hh, fun hh => absurd hh rh3, fun hh => absurd hh rh3,
      fun e => State.noConfusion e, fun e => State.noConfusion e⟩
  · -- A2: 1LB
    exact ⟨_, rfl, nm_tail i1, by simpa using i2, C_cons i3 (fun e => Symbol.noConfusion e), C_tail i4,
      fun hh => absurd hh lh4, fun hh => C_two s3ne i4 hh, fun _ e => Symbol.noConfusion e,
      fun e => State.noConfusion e, fun e => State.noConfusion e⟩
  · -- A3: 2RA
    exact ⟨_, rfl, by simpa using i1, nm_tail i2, C_tail i3, C_cons i4 (fun e => Symbol.noConfusion e),
      fun hh => C_two s4ne i3 hh, fun hh => absurd hh rh3, fun hh => absurd hh rh3,
      fun _ _ e => Symbol.noConfusion e, fun _ => i7 rfl⟩
  · -- A4: the halting entry, excluded by the invariant
    exact absurd rfl (i9 rfl)
  · -- B0: 2LA
    exact ⟨_, rfl, nm_tail i1, by simpa using i2, C_cons i3 (fun e => Symbol.noConfusion e), C_tail i4,
      fun hh => absurd hh lh4, fun hh => C_two s3ne i4 hh, fun _ e => Symbol.noConfusion e,
      fun _ h1 h2 => by obtain ⟨l', rfl⟩ := pair13 h1 h2; exact n1 l' rfl, fun _ => lh4⟩
  · -- B1: 2RB
    exact ⟨_, rfl, by simpa using i1, nm_tail i2, C_tail i3, C_cons i4 (fun e => Symbol.noConfusion e),
      fun hh => C_two s4ne i3 hh, fun hh => absurd hh rh3, fun hh => absurd hh rh3,
      fun e => State.noConfusion e, fun e => State.noConfusion e⟩
  · -- B2: 1LA
    exact ⟨_, rfl, nm_tail i1, by simpa using i2, C_cons i3 (fun e => Symbol.noConfusion e), C_tail i4,
      fun hh => absurd hh lh4, fun hh => C_two s3ne i4 hh, fun _ e => Symbol.noConfusion e,
      fun _ h1 h2 => by obtain ⟨l', rfl⟩ := pair13 h1 h2; exact n2 l' rfl, fun _ => lh4⟩
  · -- B3: 4LB
    exact ⟨_, rfl, nm_tail i1, by simpa using i2, C_cons i3 (fun _ => i7 rfl), C_tail i4,
      fun hh => absurd hh lh4, fun hh => C_two s3ne i4 hh, fun hh _ => i6 rfl hh,
      fun e => State.noConfusion e, fun e => State.noConfusion e⟩
  · -- B4: 0RA
    exact ⟨_, rfl, by simpa using i1, nm_tail i2, C_tail i3, C_cons i4 (fun e => Symbol.noConfusion e),
      fun hh => C_two s4ne i3 hh, fun hh => absurd hh rh3, fun hh => absurd hh rh3,
      fun _ _ e => Symbol.noConfusion e, fun _ => i5 rfl⟩

def H1 : Prop := ∀ (n : ℕ) (l r : List Symbol), run n ≠ some ⟨B, s1 :: s3 :: l, s0, r⟩

def H2 : Prop := ∀ (n : ℕ) (l r : List Symbol), run n ≠ some ⟨B, s1 :: s3 :: l, s2, r⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_3rb1lb.main := by
  intro h1 h2
  have key : ∀ n, ∃ c, run n = some c ∧ inv c := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, rfl, ?_⟩
      simp [inv, C]
    | succ n ih =>
      obtain ⟨⟨q, l, h, r⟩, hr, hi⟩ := ih
      obtain ⟨d, hd, hdi⟩ := inv_step q l h r hi
        (fun l' e => h1 n l' r (hr.trans (congrArg some e)))
        (fun l' e => h2 n l' r (hr.trans (congrArg some e)))
      exact ⟨d, by rw [run, hr]; exact hd, hdi⟩
  intro n
  obtain ⟨c, hc, -⟩ := key n
  rw [hc]
  exact Option.some_ne_none c

end OMA.R_bb25_3rb1lb_R1
