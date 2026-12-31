import OMAReductions.R_bb25_3la1la_R1

/-!
# No escape into the counter in the 3LA1LA sweep model
Credit: @mikkolaaks0
A local invariant tracks the *end* of an all-false word. In particular,
a left-moving B escaping from a B call would force a particular end bit
determined by the length. The previous AA sweep forbids exactly this.
For the opposite parity the same test applies to the tail.
No claim is made here about termination inside the word (H1).
-/
namespace SweepEscape

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/bb25-3la1la.R1.lean
-- Credit: @Pampasgras, following the sweep interpretation of @SirMacke and @survexman.
-- The five functions below restate the private definitions in that reduction.
private def ot : ℕ → List Bool
  | 0 => []
  | j + 1 => false :: true :: ot j

/-- the new end `1 3 3 (1 3)^j 3`, followed by a final `2` -/
private def tailw (j : ℕ) : List Bool := false :: true :: true :: (ot j ++ [true])

private def proc : ℕ → List Bool → Bool → Bool → Option ((List Bool × Bool) ⊕ ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], false, true => some (.inl ([], true))
  | _ + 1, [], false, false => some (.inl ([true], true))
  | _ + 1, [], true, false => some (.inl ([false], false))
  | _ + 1, [], true, true => some (.inr 1)
  | _ + 1, false :: w, e, false => some (.inl (true :: w, e))
  | f + 1, false :: w, e, true =>
    match proc f w e false with
    | some (.inl (w1, e1)) =>
      match proc f w1 e1 false with
      | some (.inl (w2, e2)) => some (.inl (false :: w2, e2))
      | some (.inr c) => some (.inr (c + 1))
      | none => none
    | _ => none
  | f + 1, true :: w, e, false =>
    match proc f w e true with
    | some (.inl (w1, e1)) => some (.inl (false :: w1, e1))
    | some (.inr c) => some (.inr (c + 1))
    | none => none
  | f + 1, true :: w, e, true =>
    match proc f w e false with
    | some (.inl (w1, e1)) => some (.inl (true :: w1, e1))
    | some (.inr c) => if c % 2 = 0 ∧ 0 < c then some (.inl (tailw (c / 2 - 1), true)) else none
    | none => none

/-- sweep `k` on the word `w e` -/
private def sw (k : ℕ) (w : List Bool) (e : Bool) : Option ((List Bool × Bool) ⊕ ℕ) :=
  if k % 2 = 0 then proc (2 * w.length + 16) w e true
  else
    match proc (2 * w.length + 16) w e false with
    | some (.inl (w1, e1)) => proc (2 * w1.length + 16) w1 e1 false
    | r => r

/-- the word after `k` sweeps, from the record at step 42 -/
private def ar : ℕ → Option (List Bool × Bool)
  | 0 => some ([true, true, true, false, true, true], true)
  | k + 1 =>
    match ar k with
    | some (w, e) =>
      match sw k w e with
      | some (.inl p) => some p
      | _ => none
    | none => none

/-- All letters are false and the end bit is true exactly at even lengths. -/
private def Z : List Bool → Bool → Prop
  | [], e => e = true
  | b :: w, e => b = false ∧ Z w (!e)

private def J (w : List Bool) (e : Bool) : Prop :=
  w.head? = some true ∧ Z w.tail e

private def M (w v : List Bool) : Prop :=
  min w.length 2 ≤ min v.length 2

private theorem liftM (a b : Bool) {w v : List Bool} (h : M w v) :
    M (a :: w) (b :: v) := by
  unfold M at *
  simp only [List.length_cons]
  omega

private def Aok (w : List Bool) (e : Bool) :
    Option ((List Bool × Bool) ⊕ ℕ) → Prop
  | none => True
  | some (.inr _) => J w e
  | some (.inl (v,d)) => M w v ∧ v ≠ [] ∧ (w ≠ [] → ¬Z v d) ∧ (J v d → Z (false :: w) e)

private def Bok (w : List Bool) (e : Bool) :
    Option ((List Bool × Bool) ⊕ ℕ) → Prop
  | none => True
  | some (.inr _) => Z w e
  | some (.inl (v,d)) => M w v ∧ ¬Z v (!d) ∧ (2 ≤ w.length → ¬Z v.tail d)

/-- Both directions of the signal are analyzed at the same fuel. No
successful return is assumed, even at the inner call of a double pass. -/
private theorem sound (f : ℕ) :
    (∀ w e, Aok w e (proc f w e false)) ∧ (∀ w e, Bok w e (proc f w e true)) := by
  induction f with
  | zero =>
    constructor <;> intro w e <;> simp [proc, Aok, Bok]
  | succ f ih =>
    constructor
    · intro w e
      match w with
      | [] => cases e <;> simp [proc, Aok, M, J, Z]
      | false :: u =>
        simp [proc, Aok, M, J, Z]
      | true :: u =>
        have hb := ih.2 u e
        rw [proc]
        cases h : proc f u e true with
        | none => trivial
        | some z =>
          rw [h] at hb
          rcases z with ⟨v,d⟩|c
          · change M u v ∧ ¬Z v (!d) ∧ _ at hb
            refine ⟨liftM _ _ hb.1, by simp, ?_, ?_⟩
            · exact fun _ hz => hb.2.1 hz.2
            · simp [J]
          · exact ⟨rfl,hb⟩
    · intro w e
      match w with
      | [] => cases e <;> simp [proc, Bok, M, Z]
      | true :: u =>
        have ha := ih.1 u e
        rw [proc]
        cases h : proc f u e false with
        | none => trivial
        | some z =>
          rw [h] at ha
          rcases z with ⟨v,d⟩|c
          · change M u v ∧ v ≠ [] ∧ (u ≠ [] → ¬Z v d) ∧ _ at ha
            refine ⟨liftM _ _ ha.1, by simp [Z], ?_⟩
            intro hl
            apply ha.2.2.1
            rintro rfl
            simp at hl
          · simp only
            split <;> simp [Bok, M, tailw, Z]
            omega
      | false :: u =>
        have ha := ih.1 u e
        rw [proc]
        cases h : proc f u e false with
        | none => trivial
        | some z =>
          rw [h] at ha
          rcases z with ⟨v,d⟩|c
          · have ha' := ih.1 v d
            simp only [Aok] at ha
            simp only
            cases h' : proc f v d false with
            | none => trivial
            | some z' =>
              rw [h'] at ha'
              rcases z' with ⟨t,b⟩|c'
              · simp only [Aok] at ha'
                have hno := ha'.2.2.1 ha.2.1
                have mm : M u t := Nat.le_trans ha.1 ha'.1
                refine ⟨liftM _ _ mm, ?_, fun _ => hno⟩
                simpa [Z] using hno
              · exact ha.2.2.2 ha'
          · trivial

private def good (k : ℕ) (w : List Bool) (e : Bool) : Prop :=
  2 ≤ w.length ∧ (if k % 2 = 0 then ¬Z w e else ¬Z w.tail e)

private def post (k : ℕ) : Option ((List Bool × Bool) ⊕ ℕ) → Prop
  | none => True
  | some (.inr _) => False
  | some (.inl (v,d)) => good (k+1) v d

private theorem next (k : ℕ) (w : List Bool) (e : Bool) (hg : good k w e) :
    post k (sw k w e) := by
  obtain ⟨hl,hn⟩ := hg
  rw [sw]
  by_cases hk : k % 2 = 0
  · rw [if_pos hk] at hn ⊢
    have hb := (sound (2*w.length+16)).2 w e
    cases h : proc (2*w.length+16) w e true with
    | none => trivial
    | some z =>
      rw [h] at hb
      rcases z with ⟨v,d⟩|c
      · simp only [Bok, M] at hb
        have hpar : (k+1) % 2 ≠ 0 := by omega
        simp only [post, good, if_neg hpar]
        exact ⟨by omega,hb.2.2 hl⟩
      · exact hn hb
  · rw [if_neg hk] at hn ⊢
    have ha := (sound (2*w.length+16)).1 w e
    cases h : proc (2*w.length+16) w e false with
    | none => trivial
    | some z =>
      rw [h] at ha
      rcases z with ⟨v,d⟩|c
      · simp only [Aok, M] at ha
        have ha' := (sound (2*v.length+16)).1 v d
        simp only
        cases hh : proc (2*v.length+16) v d false with
        | none => trivial
        | some z' =>
          rw [hh] at ha'
          rcases z' with ⟨t,b⟩|c'
          · simp only [Aok, M] at ha'
            have hpar : (k+1) % 2 = 0 := by omega
            simp only [post, good, if_pos hpar]
            exact ⟨by omega,ha'.2.2.1 ha.2.1⟩
          · have hz := ha.2.2.2 ha'
            apply hn
            cases w with
            | nil => simp at hl
            | cons q u =>
              simp only [Z, Bool.not_not] at hz
              exact hz.2.2
      · exact hn ha.2

private theorem reached (k : ℕ) (w : List Bool) (e : Bool) (hr : ar k = some (w,e)) :
    good k w e := by
  induction k generalizing w e with
  | zero =>
    simp [ar] at hr
    rcases hr with ⟨rfl,rfl⟩
    simp [good,Z]
  | succ k ih =>
    rw [ar] at hr
    cases h : ar k with
    | none => simp [h] at hr
    | some z =>
      rcases z with ⟨u,b⟩
      have hp := next k u b (ih u b h)
      rw [h] at hr
      simp only at hr
      cases hs : sw k u b with
      | none => simp [hs] at hr
      | some z =>
        rw [hs] at hp hr
        rcases z with ⟨v,d⟩|c
        · simp only [Option.some.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨rfl,rfl⟩
          exact hp
        · simp at hr

theorem no_escape : ∀ (k : ℕ) (w : List Bool) (e : Bool) (c : ℕ),
    ar k = some (w,e) → sw k w e ≠ some (.inr c) := by
  intro k w e c hr hs
  have hp := next k w e (reached k w e hr)
  rw [hs] at hp
  exact hp

end SweepEscape

theorem OMA.solution : OMA.R_bb25_3la1la_R1.H2 := by
  have agree : OMA.R_bb25_3la1la_R1.H2 = (∀ (k : ℕ) (w : List Bool) (e : Bool) (c : ℕ),
      SweepEscape.ar k = some (w,e) → SweepEscape.sw k w e ≠ some (.inr c)) := by
    unfold OMA.R_bb25_3la1la_R1.H2
    rfl'
  exact agree.mpr SweepEscape.no_escape
