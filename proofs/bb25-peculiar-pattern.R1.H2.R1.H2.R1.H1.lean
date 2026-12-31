import OMAReductions.R_bb25_peculiar_pattern_R1_H2_R1_H2_R1
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- A4 is impossible with this right list at every time, including startup.
-- The predecessor check permits arbitrary left context. Blanks may be
-- explicit or implicit. The stack invariants are preserved by step.
-- No assumption about B1 is used.

namespace PecBoundary
open OMA.S_bb25_peculiar_pattern State Symbol

-- A node denotes all configurations whose left list starts with l
-- and whose right list is exactly r. Check predecessors, consuming one
-- unit of fuel per edge. A false result gives no information.
private def low : Symbol → Bool
  | s3 | s4 => false
  | _ => true

private def L (f : State → List Symbol → Symbol → List Symbol → Bool)
    (q : State) (x : Symbol) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
  match h with
  | s0 => !l.isEmpty
  | _ => f q (h::l) x r

private def R (f : State → List Symbol → Symbol → List Symbol → Bool)
    (q : State) (x : Symbol) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
  f q l x (h::r) && match h,r with
    | s0,[] => f q l x []
    | _,_ => true

private def lefts (f : State → List Symbol → Symbol → List Symbol → Bool)
    (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
  match q,r with
  | A,s1::t => L f A s2 l h t
  | A,s2::t => L f A s3 l h t
  | A,s0::t => L f B s3 l h t
  | B,s1::t => L f B s0 l h t
  | _,_ => true

private def rights (f : State → List Symbol → Symbol → List Symbol → Bool)
    (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
  (!low h) || match q,l with
    | _,[] => false
    | A,s3::t => R f A s4 t h r
    | A,s2::t => R f B s1 t h r
    | B,s1::t => R f A s0 t h r
    | B,s3::t => R f A s1 t h r
    | B,s4::t => R f B s2 t h r
    | _,_ => true

private def clear : ℕ → State → List Symbol → Symbol → List Symbol → Bool
  | 0,_,_,_,_ => false
  | n+1,q,l,h,r => lefts (clear n) q l h r && rights (clear n) q l h r

-- The longest reverse path has 85 edges.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
private theorem boundary :
    clear 86 A [] s4 [s2,s2,s2,s2,s2,s2,s2,s1,s0,s1,s1,s1] = true := by
  decide +kernel

private def good (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) : Prop :=
  (∀ a ∈ l, a ≠ s0) ∧ (∀ b ∈ r, low b = true) ∧
  ∀ (n : ℕ) (u v : List Symbol), l = u ++ v → clear n q u h r = true → False

private theorem toLeft {p q : State} {l r : List Symbol} {x b : Symbol}
    (old : good p l x r) (wb : low b = true)
    (e : ∀ (n : ℕ) u h, lefts (clear n) q u h (b::r) = L (clear n) p x u h r) :
    good q l.tail (l.headD s0) (b::r) := by
  obtain ⟨hl,hr,no⟩ := old
  refine ⟨fun a ha => hl a (List.mem_of_mem_tail ha),?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact wb
    · exact hr a ha
  intro n u v eq c
  cases n with
  | zero => contradiction
  | succ n =>
    have h := (Bool.and_eq_true_iff.mp c).1
    rw [e] at h
    cases l with
    | nil =>
      cases u <;> simp [L] at h eq
    | cons a t =>
      change t = u ++ v at eq
      have nz := hl a (by simp)
      apply no n (a::u) v (by rw [eq];rfl)
      cases a <;> first | exact h | exact (nz rfl).elim

private theorem toRight {p q : State} {l r : List Symbol} {x b : Symbol}
    (old : good p l x r) (wb : b ≠ s0)
    (e : ∀ (n : ℕ) u h t, low h = true →
      rights (clear n) q (b::u) h t = R (clear n) p x u h t) :
    good q (b::l) (r.headD s0) r.tail := by
  obtain ⟨hl,hr,no⟩ := old
  have sm : low (r.headD s0) = true := by
    cases r with
    | nil => rfl
    | cons a t => exact hr a (by simp)
  refine ⟨?_,fun a ha => hr a (List.mem_of_mem_tail ha),?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact wb
    · exact hl a ha
  intro n u v eq c
  cases n with
  | zero => contradiction
  | succ n =>
    have h := (Bool.and_eq_true_iff.mp c).2
    cases u with
    | nil => unfold rights at h; rw [sm] at h; contradiction
    | cons a t =>
      obtain ⟨rfl,hh⟩ := List.cons.inj eq
      rw [e _ _ _ _ sm] at h
      apply no n t v hh
      cases r with
      | nil => exact (Bool.and_eq_true_iff.mp h).2
      | cons a t => exact (Bool.and_eq_true_iff.mp h).1

private theorem reachable (i : ℕ) (c : Cfg) (e : run i = some c) :
    good c.q c.l c.h c.r := by
  induction i generalizing c with
  | zero =>
    rw [run] at e
    obtain rfl := Option.some.inj e
    refine ⟨by simp,by simp,?_⟩
    intro n u v eq h
    cases u with
    | cons => contradiction
    | nil =>
      cases n with
      | zero => contradiction
      | succ n => exact Bool.false_ne_true (Bool.and_eq_true_iff.mp h).2
  | succ i ih =>
    rw [run] at e
    cases ho : run i with
    | none => rw [ho] at e; contradiction
    | some a =>
      have old := ih a ho
      rw [ho] at e
      rcases a with ⟨q,l,x,r⟩
      change step ⟨q,l,x,r⟩ = some c at e
      cases q <;> cases x <;> simp only [step, table] at e <;>
        first | contradiction | (obtain rfl := Option.some.inj e)
      · exact toRight old (by intro h; contradiction) (by intro n u h t z; simp [rights,z])
      · exact toRight old (by intro h; contradiction) (by intro n u h t z; simp [rights,z])
      · exact toLeft old rfl (by intros; rfl)
      · exact toLeft old rfl (by intros; rfl)
      · exact toRight old (by intro h; contradiction) (by intro n u h t z; simp [rights,z])
      · exact toLeft old rfl (by intros; rfl)
      · exact toRight old (by intro h; contradiction) (by intro n u h t z; simp [rights,z])
      · exact toRight old (by intro h; contradiction) (by intro n u h t z; simp [rights,z])
      · exact toLeft old rfl (by intros; rfl)

theorem impossible (i : ℕ) (l : List Symbol) :
    run i ≠ some ⟨A,l,s4,[s2,s2,s2,s2,s2,s2,s2,s1,s0,s1,s1,s1]⟩ := by
  intro h
  exact (reachable i _ h).2.2 86 [] l rfl boundary

end PecBoundary

theorem OMA.solution : OMA.R_bb25_peculiar_pattern_R1_H2_R1_H2_R1.H1 := by
  intro t _ l
  exact PecBoundary.impossible t l
