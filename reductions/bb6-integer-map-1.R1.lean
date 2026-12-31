import OMAStatements.S_bb6_integer_map_1
import Mathlib

-- Reduction bb6-integer-map-1.R1
-- Credit: @thatoneguy006
-- Thanks to @survexman and @SirMacke for the block observations, and
-- @edenholst for highlighting the scope of the Cryptids fixed-arity result.

namespace OMA.R_bb6_integer_map_1_R1

open OMA.S_bb6_integer_map_1
open OMA.S_bb6_integer_map_1.Symbol

/-- At a B reversal on two zeros, B writes one and C reads the left zero.
    From that C cell onward there is no internal triple zero. -/
def H1 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol), run n = some ⟨.B, l, .s0, r⟩ →
    l.headD .s0 = .s0 → ∀ p t : List Symbol,
    s0 :: s1 :: r = p ++ (s0 :: s0 :: s0 :: t) → s1 ∉ t

/-- At the same type of reversal, the final one on the right is isolated.
    Every adjacent pair of ones still has a one strictly farther right. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol), run n = some ⟨.B, l, .s0, r⟩ →
    l.headD .s0 = .s0 → ∀ p t : List Symbol,
    s1 :: r = p ++ (s1 :: s1 :: t) → s1 ∈ t

-- P is needed only when C sees zero. The two continuations of a scan
-- through 110 and 1110 return to C with the indicated suffix.
lemma protect (P : List Symbol → Prop)
    (entry : ∀ (n : ℕ) (l r : List Symbol), run n = some ⟨.B,l,.s0,r⟩ →
      l.headD .s0 = .s0 → P (s1 :: r))
    (scan : ∀ r : List Symbol, P r →
      (r.headD .s0 = .s0 → r.tail.headD .s0 = .s1) ∧
      (r.headD .s0 = .s1 → r.tail.headD .s0 = .s1 →
        (r.tail.tail.headD .s0 = .s0 → P r.tail.tail.tail) ∧
        (r.tail.tail.headD .s0 = .s1 → r.tail.tail.tail.headD .s0 = .s0 →
          P r.tail.tail.tail.tail))) :
    ∀ n : ℕ, run n ≠ none := by
  let first := fun r : List Symbol => r.headD .s0
  let one := fun r : List Symbol => first r = .s0 → P r.tail
  let two := fun r : List Symbol => one r ∧ (first r = .s1 → one r.tail)
  let good := fun (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) =>
    match q with
    | .A => first l = s0 ∧ (h = s1 → two r)
    | .B => h = s0 → first l = s1 → first l.tail = s1 → first r = s1
    | .C => (h = s0 → P r) ∧ (h = s1 → first l = s1 → two r)
    | .D => (h = s0 → first r = s1) ∧ (h = s1 → first r = s1 → two r.tail)
    | .E => h = s1 ∧ first l = s1
    | .F => (h = s0 → first l = s1 ∧ P r) ∧ (h = s1 → one r)
  have live (n : ℕ) : ∃ q l h r, run n = some ⟨q,l,h,r⟩ ∧ good q l h r := by
    induction n with
    | zero => exact ⟨.A, [], .s0, [], rfl, rfl, by intro e; cases e⟩
    | succ n ih =>
      obtain ⟨q, l, h, r, e, hg⟩ := ih
      rw [run, e]
      cases q <;> cases h <;> dsimp only [good] at hg
      · refine ⟨.B, s1 :: l, first r, r.tail, rfl, ?_⟩
        intro _ _ hl
        cases hg.1.symm.trans hl
      · have ht := hg.2 rfl
        exact ⟨.F, s1 :: l, first r, r.tail, rfl, fun h => ⟨rfl, ht.1 h⟩, ht.2⟩
      · refine ⟨.C, l.tail, first l, s1 :: r, rfl, entry n l r e, ?_⟩
        intro hl hll
        have hr := hg rfl hl hll
        refine ⟨?_, ?_⟩
        · intro h
          change s1 = s0 at h
          cases h
        · intro _ h
          cases hr.symm.trans h
      · exact ⟨.B, l.tail, first l, s1 :: r, rfl, fun _ _ _ => rfl⟩
      · have hs := scan r (hg.1 rfl)
        exact ⟨.D, s1 :: l, first r, r.tail, rfl, hs.1, hs.2⟩
      · exact ⟨.D, l.tail, first l, s1 :: r, rfl, fun _ => rfl,
          fun hl _ => hg.2 rfl hl⟩
      · exact ⟨.E, s1 :: l, first r, r.tail, rfl, hg.1 rfl, rfl⟩
      · exact ⟨.A, s0 :: l, first r, r.tail, rfl, rfl, hg.2 rfl⟩
      · cases hg.1
      · refine ⟨.B, l.tail, first l, s0 :: r, rfl, ?_⟩
        intro h
        cases hg.2.symm.trans h
      · obtain ⟨hl, hp⟩ := hg.1 rfl
        refine ⟨.F, l.tail, first l, s0 :: r, rfl, ?_, fun _ _ => hp⟩
        intro h
        cases hl.symm.trans h
      · refine ⟨.C, s0 :: l, first r, r.tail, rfl, hg.2 rfl, ?_⟩
        intro _ h
        change s0 = s1 at h
        cases h
  intro n
  obtain ⟨q, l, h, r, e, _⟩ := live n
  rw [e]
  exact Option.some_ne_none _

theorem main : H1 → H2 → type_of% @OMA.S_bb6_integer_map_1.main := by
  intro h₁ h₂
  let P := fun r : List Symbol =>
    s1 ∈ r ∧
    (∀ p t : List Symbol, s0 :: r = p ++ (s0 :: s0 :: s0 :: t) → s1 ∉ t) ∧
    (∀ p t : List Symbol, r = p ++ (s1 :: s1 :: t) → s1 ∈ t)
  -- Both restrictions descend through a scanned block. Its last two
  -- consecutive ones force a surviving one after the separating zero.
  have suffix (a t : List Symbol) (hp : P (a ++ (s0 :: t))) (hm : s1 ∈ t) : P t := by
    refine ⟨hm, ?_, ?_⟩
    · intro p u e
      apply hp.2.1 (s0 :: (a ++ p)) u
      simp only [List.cons_append, List.append_assoc, ← e]
    · intro p u e
      apply hp.2.2 (a ++ (s0 :: p)) u
      simp only [List.cons_append, List.append_assoc, ← e]
  apply protect P
  · intro n l r e hl
    exact ⟨by simp, h₁ n l r e hl, h₂ n l r e hl⟩
  intro r hp
  constructor
  · intro h
    cases r with
    | nil => have hm := hp.1; simp at hm
    | cons a r =>
      change a = s0 at h
      subst a
      cases r with
      | nil => have hm := hp.1; simp at hm
      | cons b t =>
        cases b with
        | s0 => exact False.elim (hp.2.1 [] t rfl (by simpa using hp.1))
        | s1 => rfl
  · intro h k
    cases r with
    | nil => cases h
    | cons a r =>
      change a = s1 at h
      subst a
      cases r with
      | nil => cases k
      | cons b r =>
        change b = s1 at k
        subst b
        have hm := hp.2.2 [] r rfl
        constructor
        · intro h0
          cases r with
          | nil => simp at hm
          | cons c t =>
            change c = s0 at h0
            subst c
            exact suffix [s1,s1] t hp (by simpa using hm)
        · intro h1 h0
          cases r with
          | nil => simp at hm
          | cons c r =>
            change c = s1 at h1
            subst c
            have hm' := hp.2.2 [s1] r rfl
            cases r with
            | nil => simp at hm'
            | cons d t =>
              change d = s0 at h0
              subst d
              exact suffix [s1,s1,s1] t hp (by simpa using hm')

end OMA.R_bb6_integer_map_1_R1
