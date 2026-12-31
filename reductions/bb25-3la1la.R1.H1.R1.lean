import OMAReductions.R_bb25_3la1la_R1

/-!
# A two-letter automaton and a regular obstruction for 3LA1LA
Credit: @mikkolaaks0
Source: https://github.com/lefttosolve2/open-math-agents/pull/399831
The original private sweep model is due to @Pampasgras, following the
signal interpretation of @SirMacke and @survexman. We use 0 for false
and 1 for true. The pair machine B is fuel-free: 10 stops the forward
pass, and 00, 01, 11 recurse two letters farther. On an odd sweep AA
simply holds the first letter fixed and applies B to the rest.

A failure must match the regular language
    (00 | 01 | 11)* 01 (00)* (empty with true end | 0 with false end).
The three values none, some false, some true encode the three possible
pairs in the prefix. The two outstanding tasks exclude this pattern
on even and odd passes respectively, using only the two-letter system.
-/
namespace OMA.R_bb25_3la1la_R1_H1_R1

/-- No even pass reaches the forbidden pattern in the pair dynamics. -/
def H1 : Prop :=
  ∀ B : List Bool → Bool → Option ((List Bool × Bool) ⊕ ℕ),
  (∀ e, B [] e = if e then some (.inr 1) else some (.inl ([],true))) →
  (∀ e, B [false] e = if e then some (.inl ([false,true],false)) else some (.inr 3)) →
  (∀ e, B [true] e = some (.inl ([true,!e],!e))) →
  (∀ (a b : Bool) w e, B (a::b::w) e =
    if a && !b then some (.inl (true::true::w,e)) else
    match B w e with
    | none => none
    | some (.inl (v,u)) => some (.inl (a::(!a && b)::v,u))
    | some (.inr c) =>
      if a then some (.inl (false::true::true::
        ((List.replicate (c/2) [false,true]).flatten ++ [true]),true))
      else if b then none else some (.inr (c+2))) →
  ∀ (k : ℕ) (w : ℕ → List Bool) (e : ℕ → Bool),
    w 0 = [true,true,true,false,true,true] → e 0 = true →
    (∀ i < k, if i % 2 = 0 then B (w i) (e i) = some (.inl (w (i+1),e (i+1)))
      else ∃ a u v, w i = a::u ∧ w (i+1) = a::v ∧ B u (e i) = some (.inl (v,e (i+1)))) →
    k % 2 = 0 → ∀ (l : List (Option Bool)) (m : ℕ), e k = decide (m%2 = 0) →
    w k ≠ l.flatMap (fun p => [p.getD false,p.isSome]) ++ false :: true :: List.replicate m false

/-- No odd pass reaches the forbidden pattern in the pair dynamics. -/
def H2 : Prop :=
  ∀ B : List Bool → Bool → Option ((List Bool × Bool) ⊕ ℕ),
  (∀ e, B [] e = if e then some (.inr 1) else some (.inl ([],true))) →
  (∀ e, B [false] e = if e then some (.inl ([false,true],false)) else some (.inr 3)) →
  (∀ e, B [true] e = some (.inl ([true,!e],!e))) →
  (∀ (a b : Bool) w e, B (a::b::w) e =
    if a && !b then some (.inl (true::true::w,e)) else
    match B w e with
    | none => none
    | some (.inl (v,u)) => some (.inl (a::(!a && b)::v,u))
    | some (.inr c) =>
      if a then some (.inl (false::true::true::
        ((List.replicate (c/2) [false,true]).flatten ++ [true]),true))
      else if b then none else some (.inr (c+2))) →
  ∀ (k : ℕ) (w : ℕ → List Bool) (e : ℕ → Bool),
    w 0 = [true,true,true,false,true,true] → e 0 = true →
    (∀ i < k, if i % 2 = 0 then B (w i) (e i) = some (.inl (w (i+1),e (i+1)))
      else ∃ a u v, w i = a::u ∧ w (i+1) = a::v ∧ B u (e i) = some (.inl (v,e (i+1)))) →
    k % 2 = 1 → ∀ (l : List (Option Bool)) (m : ℕ), e k = decide (m%2 = 0) →
    (w k).tail ≠ l.flatMap (fun p => [p.getD false,p.isSome]) ++ false :: true :: List.replicate m false

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_bb25_3la1la_R1.H1 := by
  intro even odd
  -- Local forms of the five private recursive operations of @Pampasgras.
  -- Recursion on the budget is written using the same Nat.brecOn as the parent.
  let ot := fun n => Nat.brecOn (motive := fun _ => List Bool) n fun j h =>
    (match (motive := (k : ℕ) → Nat.below (motive := fun _ => List Bool) k → List Bool) j with
    | 0 => fun _ => []
    | _+1 => fun hist => false :: true :: hist.1) h
  let tailw (j : ℕ) : List Bool := false :: true :: true :: (ot j ++ [true])
  let Out := Option ((List Bool × Bool) ⊕ ℕ)
  let F := List Bool → Bool → Bool → Out
  let proc (n : ℕ) := Nat.brecOn (motive := fun _ => F) n fun f h w e b =>
    (match (motive := (k : ℕ) → List Bool → Bool → Bool → Nat.below (motive := fun _ => F) k → Out)
     f, w, e, b with
    | 0, _, _, _ => fun _ => none
    | _ + 1, [], false, true => fun _ => some (.inl ([], true))
    | _ + 1, [], false, false => fun _ => some (.inl ([true], true))
    | _ + 1, [], true, false => fun _ => some (.inl ([false], false))
    | _ + 1, [], true, true => fun _ => some (.inr 1)
    | _ + 1, false :: w, e, false => fun _ => some (.inl (true :: w, e))
    | _ + 1, false :: w, e, true => fun hist =>
      match hist.1 w e false with
      | some (.inl (w1, e1)) =>
        match hist.1 w1 e1 false with
        | some (.inl (w2, e2)) => some (.inl (false :: w2, e2))
        | some (.inr c) => some (.inr (c + 1))
        | none => none
      | _ => none
    | _ + 1, true :: w, e, false => fun hist =>
      match hist.1 w e true with
      | some (.inl (w1, e1)) => some (.inl (false :: w1, e1))
      | some (.inr c) => some (.inr (c + 1))
      | none => none
    | _ + 1, true :: w, e, true => fun hist =>
      match hist.1 w e false with
      | some (.inl (w1, e1)) => some (.inl (true :: w1, e1))
      | some (.inr c) => if c % 2 = 0 ∧ 0 < c then some (.inl (tailw (c / 2 - 1), true)) else none
      | none => none) h
  let sw (k : ℕ) (w : List Bool) (e : Bool) : Option ((List Bool × Bool) ⊕ ℕ) :=
    if k % 2 = 0 then proc (2 * w.length + 16) w e true
    else
      match proc (2 * w.length + 16) w e false with
      | some (.inl (w1, e1)) => proc (2 * w1.length + 16) w1 e1 false
      | r => r
  let ar := fun n => Nat.brecOn (motive := fun _ => Option (List Bool × Bool)) n fun j h =>
    (match (motive := (k : ℕ) → Nat.below (motive := fun _ => Option (List Bool × Bool)) k →
        Option (List Bool × Bool)) j with
    | 0 => fun _ => some ([true,true,true,false,true,true], true)
    | k + 1 => fun hist =>
      match hist.1 with
      | some (w,e) =>
        match sw k w e with
        | some (.inl p) => some p
        | _ => none
      | none => none) h
  have agree : OMA.R_bb25_3la1la_R1.H1 =
      (∀ k w e, ar k = some (w,e) → sw k w e ≠ none) := by
    unfold OMA.R_bb25_3la1la_R1.H1
    rfl'
  have hop : ∀ j, ot j = (List.replicate j [false,true]).flatten := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change false :: true :: ot j = _
      simp [List.replicate_succ, ih]
  let R (f : ℕ) (w : List Bool) (e : Bool) := proc f w e true
  let L (f : ℕ) (w : List Bool) (e : Bool) := proc f w e false
  let pad (a : Bool) (r : Out) : Out :=
    match r with
    | some (.inl (v,u)) => some (.inl (a::v,u))
    | some (.inr c) => some (.inr (c+1))
    | none => none
  have LA (f : ℕ) (u : List Bool) (e : Bool) :
      L (f+1) (false::u) e = some (.inl (true::u,e)) := by rfl'
  have LB (f : ℕ) (u : List Bool) (e : Bool) :
      L (f+1) (true::u) e = pad false (R f u e) := by rfl'
  have RA (f : ℕ) (u : List Bool) (e : Bool) :
      R (f+1) (false::u) e =
        match L f u e with
        | some (.inl (v,d)) => pad false (L f v d)
        | _ => none := by rfl'
  have RB (f : ℕ) (u : List Bool) (e : Bool) :
      R (f+1) (true::u) e =
        match L f u e with
        | some (.inl (v,d)) => some (.inl (true::v,d))
        | some (.inr c) => if c%2 = 0 ∧ 0 < c then some (.inl (tailw (c/2-1),true)) else none
        | none => none := by rfl'
  have nil (f : ℕ) (e : Bool) : R (f+3) [] e =
      if e then some (.inr 1) else some (.inl ([],true)) := by cases e <;> rfl'
  have one0 (f : ℕ) (e : Bool) : R (f+3) [false] e =
      if e then some (.inl ([false,true],false)) else some (.inr 3) := by cases e <;> rfl'
  have one1 (f : ℕ) (e : Bool) : R (f+3) [true] e =
      some (.inl ([true,!e],!e)) := by cases e <;> rfl'
  let delta (a b : Bool) (w : List Bool) (e : Bool) (r : Out) : Out :=
    if a && !b then some (.inl (true::true::w,e)) else
    match r with
    | none => none
    | some (.inl (v,u)) => some (.inl (a::(!a && b)::v,u))
    | some (.inr c) =>
      if a then some (.inl (false::true::true::
        ((List.replicate (c/2) [false,true]).flatten ++ [true]),true))
      else if b then none else some (.inr (c+2))
  have two (f : ℕ) (a b : Bool) (w : List Bool) (e : Bool)
      (odd : ∀ c, R f w e = some (.inr c) → c%2 = 1) :
      R (f+1+1) (a::b::w) e = delta a b w e (R f w e) := by
    cases a <;> cases b
    · rw [RA (f+1) (false::w) e, LA f w e]
      simp only
      rw [LB f w e]
      cases h : R f w e with
      | none => rfl
      | some z => rcases z with ⟨v,u⟩|c <;> rfl
    · rw [RA (f+1) (true::w) e, LB f w e]
      cases h : R f w e with
      | none => rfl
      | some z =>
        rcases z with ⟨v,u⟩|c
        · simp only [pad]
          rw [LA f v u]
          rfl
        · rfl
    · rw [RB (f+1) (false::w) e, LA f w e]
      rfl
    · rw [RB (f+1) (true::w) e, LB f w e]
      cases h : R f w e with
      | none => rfl
      | some z =>
        rcases z with ⟨v,u⟩|c
        · rfl
        · have ho := odd c h
          have hp : (c+1)%2 = 0 := by omega
          simp [pad, hp, delta, tailw, hop, show (c+1)/2-1 = c/2 by omega]
  -- The three prefix pairs are exactly the pairs other than 10.
  let bad (w : List Bool) (e : Bool) :=
    ∃ (l : List (Option Bool)) (m : ℕ), e = decide (m%2 = 0) ∧
      w = l.flatMap (fun p => [p.getD false,p.isSome]) ++ false :: true :: List.replicate m false
  let ok (w : List Bool) (e : Bool) (r : Out) : Prop :=
    match r with
    | none => bad w e
    | some (.inr c) => c%2 = 1 ∧ ∃ m : ℕ, e = decide (m%2 = 0) ∧ w = List.replicate m false
    | some (.inl (v,_)) => w ≠ [] → v ≠ []
  have prepend (o : Option Bool) (w : List Bool) (e : Bool) (h : bad w e) :
      bad (o.getD false :: o.isSome :: w) e := by
    obtain ⟨l,m,he,rfl⟩ := h
    exact ⟨o::l,m,he,rfl⟩
  have preserve (a b : Bool) (w : List Bool) (e : Bool) (r : Out) (hr : ok w e r) :
      ok (a::b::w) e (delta a b w e r) := by
    cases r with
    | none =>
      cases a <;> cases b
      · exact prepend none w e hr
      · exact prepend (some false) w e hr
      · exact fun _ => List.cons_ne_nil _ _
      · exact prepend (some true) w e hr
    | some r =>
      rcases r with ⟨v,u⟩|c
      · cases a <;> cases b <;> exact fun _ => List.cons_ne_nil _ _
      · change c%2 = 1 ∧ ∃ m : ℕ, e = decide (m%2 = 0) ∧ w = List.replicate m false at hr
        obtain ⟨hc,m,he,hw⟩ := hr
        cases a <;> cases b
        · refine ⟨show (c+2)%2 = 1 by omega, m+2, ?_, ?_⟩
          · rw [he, show (m+2)%2 = m%2 by omega]
          · simp [hw, List.replicate_succ]
        · exact ⟨[],m,he,by rw [hw]; rfl⟩
        · exact fun _ => List.cons_ne_nil _ _
        · exact fun _ => List.cons_ne_nil _ _
  let B (w : List Bool) (e : Bool) := R (w.length+3) w e
  have st : ∀ (n : ℕ) (w : List Bool) (e : Bool), w.length ≤ n →
      ok w e (B w e) ∧ ∀ f, w.length+3 ≤ f → R f w e = B w e := by
    intro n
    induction n with
    | zero =>
      intro w e h
      have hw : w = [] := by simpa using h
      subst w
      constructor
      · change ok [] e (R (0+3) [] e)
        rw [nil]
        cases e
        · exact fun h => (h rfl).elim
        · exact ⟨by decide,0,rfl,rfl⟩
      · intro f hf
        rw [show f = (f-3)+3 by omega, nil]
        exact (nil 0 e).symm
    | succ n ih =>
      intro w e h
      by_cases hw : w.length ≤ n
      · exact ih w e hw
      match w with
      | [] => simp at hw
      | [a] =>
        constructor
        · change ok [a] e (R (1+3) [a] e)
          cases a
          · rw [one0]
            cases e
            · exact ⟨by decide,1,rfl,rfl⟩
            · exact fun _ => List.cons_ne_nil _ _
          · rw [one1]
            exact fun _ => List.cons_ne_nil _ _
        · intro f hf
          rw [show f = (f-3)+3 by omega]
          cases a
          · rw [one0]; exact (one0 1 e).symm
          · rw [one1]; exact (one1 1 e).symm
      | a::b::w =>
        simp only [List.length_cons] at h
        obtain ⟨ho,hs⟩ := ih w e (by omega)
        have rel (f : ℕ) (hf : w.length+3 ≤ f) :
            R (f+1+1) (a::b::w) e = delta a b w e (B w e) := by
          rw [two, hs f hf]
          intro c hc
          rw [hs f hf] at hc
          rw [hc] at ho
          exact ho.1
        have hB : B (a::b::w) e = delta a b w e (B w e) := by
          exact rel (w.length+3) (Nat.le_refl _)
        rw [hB]
        refine ⟨preserve a b w e _ ho, ?_⟩
        intro f hf
        simp only [List.length_cons] at hf
        rw [show f = (f-2)+1+1 by omega]
        exact rel (f-2) (by omega)
  have spec (w : List Bool) (e : Bool) := st w.length w e (Nat.le_refl _)
  have rules (a b : Bool) (w : List Bool) (e : Bool) :
      B (a::b::w) e = delta a b w e (B w e) := by
    apply two (w.length+3)
    intro c h
    have h' := (spec w e).1
    change B w e = some (.inr c) at h
    rw [h] at h'
    exact h'.1
  have pass (k : ℕ) (w : List Bool) (e : Bool) (hk : k%2=0) :
      sw k w e = B w e := by
    unfold sw
    rw [if_pos hk]
    exact (spec w e).2 (2*w.length+16) (by omega)
  have tailpass (k : ℕ) (a : Bool) (w : List Bool) (e : Bool) (hk : k%2 ≠ 0) :
      sw k (a::w) e = pad a (B w e) := by
    unfold sw
    rw [if_neg hk]
    let f := 2 * (w.length+1) + 15
    have calcB : R f w e = B w e := (spec w e).2 f (by unfold f; omega)
    change (match L (f+1) (a::w) e with
      | some (.inl (v,u)) => L (2*v.length+16) v u
      | r => r) = _
    cases a
    · rw [LA f w e]
      simp only [List.length_cons]
      rw [LB (2*(w.length+1)+15), show 2*(w.length+1)+15 = f from rfl, calcB]
    · rw [LB f w e, calcB]
      cases h : B w e with
      | none => rfl
      | some z =>
        rcases z with ⟨v,u⟩|c
        · simp only [pad, List.length_cons]
          exact LA (2*(v.length+1)+15) v u
        · rfl
  have arstep (j : ℕ) : ar (j+1) =
      match ar j with
      | some (w,e) =>
        match sw j w e with
        | some (.inl p) => some p
        | _ => none
      | none => none := by rfl'
  let w (i : ℕ) := ((ar i).getD ([],false)).1
  let e (i : ℕ) := ((ar i).getD ([],false)).2
  have initial : ar 0 = some ([true,true,true,false,true,true], true) := by rfl'
  have start : w 0 = [true,true,true,false,true,true] := by simp [w,initial]
  have endbit : e 0 = true := by simp [e,initial]
  let edge (i : ℕ) := if i % 2 = 0 then B (w i) (e i) = some (.inl (w (i+1),e (i+1)))
      else ∃ a u v, w i = a::u ∧ w (i+1) = a::v ∧ B u (e i) = some (.inl (v,e (i+1)))
  have run (k : ℕ) (u : List Bool) (b : Bool) (h : ar k = some (u,b)) :
      w k ≠ [] ∧ ∀ i < k, edge i := by
    induction k generalizing u b with
    | zero => simp [start]
    | succ k ih =>
      have wh : w (k+1) = u := by simp [w,h]
      have eh : e (k+1) = b := by simp [e,h]
      rw [arstep] at h
      cases ha : ar k with
      | none => simp [ha] at h
      | some z =>
        obtain ⟨v,d⟩ := z
        obtain ⟨hne,earlier⟩ := ih v d ha
        have wv : w k = v := by simp [w,ha]
        have ed : e k = d := by simp [e,ha]
        rw [ha] at h
        simp only at h
        have hs : sw k v d = some (.inl (u,b)) := by
          cases hh : sw k v d with
          | none => simp [hh] at h
          | some z =>
            rw [hh] at h
            rcases z with p|c
            · simp only [Option.some.injEq] at h
              rw [h]
            · simp at h
        suffices w (k+1) ≠ [] ∧ edge k by
          refine ⟨this.1, ?_⟩
          intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hie|rfl
          · exact earlier _ hie
          · exact this.2
        unfold edge
        rw [wh,eh,wv,ed]
        rw [wv] at hne
        by_cases hk : k%2=0
        · rw [pass k v d hk] at hs
          have ho := (spec v d).1
          rw [hs] at ho
          rw [if_pos hk]
          exact ⟨ho hne,hs⟩
        · rw [if_neg hk]
          cases v with
          | nil => exact (hne rfl).elim
          | cons a t =>
            rw [tailpass k a t d hk] at hs
            cases ht : B t d with
            | none => simp [ht,pad] at hs
            | some z =>
              rw [ht] at hs
              rcases z with ⟨r,j⟩|c
              · simp only [pad, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl,rfl⟩
                exact ⟨List.cons_ne_nil _ _,a,t,r,rfl,rfl,ht⟩
              · simp [pad] at hs
  rw [agree]
  intro k v d h hs
  obtain ⟨hne,run⟩ := run k v d h
  have hw : w k = v := by simp [w,h]
  have he : e k = d := by simp [e,h]
  rw [← hw, ← he] at hs
  have hnil (b : Bool) : B [] b = if b then some (.inr 1) else some (.inl ([],true)) :=
    nil 0 b
  have h0 (b : Bool) : B [false] b = if b then some (.inl ([false,true],false)) else some (.inr 3) :=
    one0 1 b
  have h1 (b : Bool) : B [true] b = some (.inl ([true,!b],!b)) := one1 1 b
  by_cases hk : k%2=0
  · rw [pass _ _ _ hk] at hs
    have ho := (spec (w k) (e k)).1
    rw [hs] at ho
    obtain ⟨l,m,hm,hl⟩ := ho
    exact even B hnil h0 h1 rules k w e start endbit run hk l m hm hl
  · have hb : B (w k).tail (e k) = none := by
      cases hw' : w k with
      | nil => exact (hne hw').elim
      | cons a t =>
        rw [hw', tailpass k a t _ hk] at hs
        change B t (e k) = none
        cases hh : B t (e k) with
        | none => rfl
        | some z =>
          rw [hh] at hs
          rcases z with ⟨r,j⟩|c <;> simp [pad] at hs
    have ho := (spec (w k).tail (e k)).1
    rw [hb] at ho
    obtain ⟨l,m,hm,hl⟩ := ho
    exact odd B hnil h0 h1 rules k w e start endbit run (by omega) l m hm hl

end OMA.R_bb25_3la1la_R1_H1_R1
