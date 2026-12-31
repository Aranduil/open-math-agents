import OMAReductions.R_bb25_mixed_base_R1
import Mathlib.Tactic.IntervalCases

-- A single three-cell frontier obstruction for 1RB2LA0RB4LB1RA_1LA3RA1RA---0LA.
-- Credit: @PythonProgrammer77. Uses the formulation by @thatoneguy006,
-- @Pampasgras's reduction, and the observation about right-hand zeros
-- in @chelindos-eng's proof of R1.H3 (#401838).
namespace OMA.R_bb25_mixed_base_R1_H1_R1
open OMA.S_bb25_mixed_base
open State Symbol

-- Two kinds of entry to A reading 2 with exactly 21 remaining.
-- A short exact sweep shows that the first case with B1 halts
-- in 67 iterations, regardless of the left stack.
def H1 : Prop :=
  ∀ (n : ℕ) (l : List Symbol) (a : Symbol),
    run n = some ⟨B,l,a,[s2,s2,s1]⟩ → a ≠ s1 ∧ a ≠ s2

def H2 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨A,l,s4,[s2,s2,s1]⟩

theorem noTwo (n : ℕ) (c : Cfg) (e : run n = some c) : s2 ∉ c.l := by
  induction n generalizing c with
  | zero =>
    simp [run] at e
    subst c
    simp
  | succ n ih =>
    rw [run] at e
    cases prev : run n with
    | none => simp [prev] at e
    | some z =>
      have h := ih z prev
      have tl : s2 ∉ z.l.tail := fun t => h (List.mem_of_mem_tail t)
      rw [prev] at e
      change step z = _ at e
      rcases z with ⟨q,l,h0,r⟩
      cases q <;> cases h0 <;> simp [step,table] at e <;> subst c <;> simp_all

theorem edgeOfBoth (hb : H1) (ha : H2) (n : ℕ) (l : List Symbol) :
    run n ≠ some ⟨A,l,s2,[s2,s1]⟩ := by
  intro e
  cases n with
  | zero => simp [run] at e
  | succ m =>
    rw [run] at e
    cases c : run m with
    | none => simp [c] at e
    | some z =>
      rw [c] at e
      rcases z with ⟨q,u,h,r⟩
      change step ⟨q,u,h,r⟩ = _ at e
      have no : u.headD s0 ≠ s2 := by
        have hh : s2 ∉ u := noTwo m _ c
        cases u <;> simp_all
        exact fun eq => hh.1 eq.symm
      have right : r.headD s0 = s2 → r.tail = [s2,s1] →
          (q = A → h ≠ s4) ∧ (q = B → h ≠ s1 ∧ h ≠ s2) := by
        intro hd tl
        have rr : r = [s2,s2,s1] := by
          cases r <;> simp_all
        subst r
        constructor
        · rintro rfl rfl
          exact ha _ _ c
        · rintro rfl
          exact hb _ _ _ c
      cases q <;> cases h <;> simp [step,table, -List.headD_eq_head?_getD, no] at e <;>
        obtain ⟨_,hd,tl⟩ := e <;> have hh := right hd tl <;> simp at hh

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_bb25_mixed_base_R1.H1 := by
  intro hb ha
  have edge := edgeOfBoth hb ha
  -- Nearest symbols first. Every left 3 has a zero and then a
  -- nonzero to its left. Each nonempty clean right stack ends in
  -- 1 and, if long enough, has a penultimate 2.
  let left : List Symbol → Prop :=
    List.rec (motive := fun _ : List Symbol => Prop) True (fun a l good =>
      good ∧ a ≠ s2 ∧ a ≠ s4 ∧ (a = s0 → l.headD s0 ≠ s0) ∧ (a = s3 → l.headD s0 = s0 ∧ l.tail.headD s0 ≠ s0))
  have left_nil : left [] = True := rfl
  have left_cons (a : Symbol) (l : List Symbol) :
      left (a::l) = (left l ∧ a ≠ s2 ∧ a ≠ s4 ∧ (a = s0 → l.headD s0 ≠ s0) ∧ (a = s3 → l.headD s0 = s0 ∧ l.tail.headD s0 ≠ s0)) := rfl
  let right : List Symbol → Prop :=
    List.rec (motive := fun _ : List Symbol => Prop) True (fun a r good =>
      good ∧ a ≠ s0 ∧ a ≠ s3 ∧ (r = [] → a = s1) ∧ (r = [s1] → a = s2))
  have right_nil : right [] = True := rfl
  have right_cons (a : Symbol) (r : List Symbol) :
      right (a::r) = (right r ∧ a ≠ s0 ∧ a ≠ s3 ∧ (r = [] → a = s1) ∧ (r = [s1] → a = s2)) := rfl
  let permit (l : List Symbol) (h : Symbol) (r : List Symbol) : Prop :=
    match h with
    | s0 => (right r ∨ ∃ u, r = s0 :: u ∧ right u ∧ u ≠ [] ∧ u ≠ [s1]) ∧
       r.headD s0 ≠ s1 ∧ r.headD s0 ≠ s4 ∧ r ≠ [s2,s1] ∧ (r = [] → l.headD s0 ≠ s0)
    | s1 => right r ∧ r ≠ [] ∧ (r = [s1] → l.headD s0 ≠ s0)
    | s2 => right r ∧ r ≠ [] ∧ l.headD s0 ≠ s0
    | s3 => right r ∧ r ≠ [] ∧ r ≠ [s1] ∧ l.headD s0 = s0 ∧ l.tail.headD s0 ≠ s0
    | s4 => right r ∧ r ≠ [s1]

  let ready (l : List Symbol) (h : Symbol) (r : List Symbol) : Prop :=
    right r ∧ r ≠ [s1] ∧ h ≠ s3 ∧
    (h = s0 → l.headD s0 ≠ s0 ∧ (r = [] → l.headD s0 = s1 ∧ l.tail.headD s0 ≠ s0)) ∧
    (h = s1 → l.headD s0 = s0 ∧ l.tail.headD s0 ≠ s0) ∧
    (h = s4 → l.headD s0 = s0 ∧ r ≠ [])

  let inv (c : Cfg) := left c.l ∧ match c.q with
    | A => permit c.l c.h c.r
    | B => ready c.l c.h c.r

  have toA {l r : List Symbol} (ll : left l) (non : l.headD s0 ≠ s0)
      (rr : right r) (nr : r ≠ [s1]) :
      inv ⟨A,l,r.headD s0,r.tail⟩ := by
    clear hb ha edge
    refine ⟨ll, ?_⟩
    change permit l (r.headD s0) r.tail
    cases r with
    | nil => simp_all [permit]
    | cons a t =>
      rw [right_cons] at rr
      obtain ⟨rt, nz, nt, last, pen⟩ := rr
      cases a <;> simp_all [permit]

  have toB {l r : List Symbol} (ll : left l) (non : l.headD s0 ≠ s0)
      (rr : right r) (ne : r ≠ []) (nr : r ≠ [s2,s1]) :
      inv ⟨B,s0::l,r.headD s0,r.tail⟩ := by
    clear hb ha edge toA
    cases r with
    | nil => contradiction
    | cons a t =>
      rw [right_cons] at rr
      obtain ⟨rt, nz, nt, last, pen⟩ := rr
      have no : t ≠ [s1] := by
        intro e
        exact nr (by rw [pen e,e])
      cases a <;> simp_all [inv, ready, List.head?_eq_getElem?]

  have fromZero {l r : List Symbol} (ll : left l) (p : permit l s0 r) :
      inv ⟨B,s1::l,r.headD s0,r.tail⟩ := by
    clear hb ha edge toA toB
    obtain ⟨rr, not1, not4, not21, empty⟩ := p
    have t : left (s1::l) := by simp [left_cons,ll]
    refine ⟨t, ?_⟩
    change ready (s1::l) (r.headD s0) r.tail
    rcases rr with rr | ⟨u,rfl,ru,ne,nu⟩
    · cases r with
      | nil => simp_all [ready, List.head?_eq_getElem?]
      | cons a u =>
        rw [right_cons] at rr
        obtain ⟨ru, nz, nt, last, pen⟩ := rr
        have no : u ≠ [s1] := fun e => not21 (by rw [pen e,e])
        simp_all [ready]
    · simp_all [ready]

  have afterA1 {l r : List Symbol} (ll : left l) (p : permit l s1 r) :
      inv ⟨A,l.tail,l.headD s0,s2::r⟩ := by
    clear hb ha edge toA toB fromZero
    obtain ⟨rr, ne, cond⟩ := p
    have rt : right (s2::r) := by simp [right_cons,rr,ne]
    cases l with
    | nil => simp_all [inv,permit]
    | cons a t =>
      rw [left_cons] at ll
      obtain ⟨lt,n2,n4,z,t3⟩ := ll
      cases a <;> simp_all [inv,permit]

  have afterB0 {l r : List Symbol} (ll : left l) (p : ready l s0 r) :
      inv ⟨A,l.tail,l.headD s0,s1::r⟩ := by
    clear hb ha edge toA toB fromZero afterA1
    obtain ⟨rr, nr, _, zero, _, _⟩ := p
    obtain ⟨nz, cond⟩ := zero rfl
    have rt : right (s1::r) := by simp [right_cons,rr,nr]
    cases l with
    | nil => simp at nz
    | cons a t =>
      rw [left_cons] at ll
      obtain ⟨lt,n2,n4,z,t3⟩ := ll
      cases a <;> simp_all [inv,permit]

  have preserves (c : Cfg) (hc : inv c)
      (edge : c.q = A → c.h = s2 → c.r ≠ [s2,s1]) :
      ∃ c', step c = some c' ∧ inv c' := by
    rcases c with ⟨q,l,h,r⟩
    obtain ⟨ll,p⟩ := hc
    change left l at ll
    have push : left (s1::l) := by simp [left_cons,ll]
    cases q <;> cases h <;> simp only [step,table] <;> try refine ⟨_,rfl,?_⟩
    · exact fromZero ll p
    · exact afterA1 ll p
    · obtain ⟨rr,ne,non⟩ := p
      exact toB (l:=l) (r:=r) ll non rr ne (edge rfl rfl)
    · obtain ⟨rr,ne,nr,h0,t0⟩ := p
      have lt : left l.tail := by
        cases l with
        | nil => exact ll
        | cons a l => exact (show left (a::l) from ll).1
      have rt : right (s4::r) := by simp [right_cons,rr,ne,nr]
      clear toA toB fromZero afterA1 afterB0
      simp_all [inv,ready]
    · exact toA (l:=s1::l) (r:=r) push (by simp) p.1 p.2
    · exact afterB0 ll p
    · obtain ⟨rr,nr,_,_,one,_⟩ := p
      have ok := one rfl
      exact toA (l:=s3::l) (r:=r) (by rw [left_cons]; exact ⟨ll, by simp, by simp, by simp, fun _ => ok⟩) (by simp) rr nr
    · exact toA (l:=s1::l) (r:=r) push (by simp) p.1 p.2.1
    · exact (p.2.2.1 rfl).elim
    · obtain ⟨rr,nr,_,_,_,four⟩ := p
      obtain ⟨hd,ne⟩ := four rfl
      have lt : left l.tail := by
        cases l with
        | nil => exact ll
        | cons a l => exact (show left (a::l) from ll).1
      clear toA toB fromZero afterA1 afterB0
      simp_all [inv,permit]

  have live (n : ℕ) : ∃ c, run (12+n) = some c ∧ inv c := by
    induction n with
    | zero =>
      refine ⟨⟨A,[s1,s0,s1,s1],s0,[]⟩, rfl, ?_⟩
      simp [inv,left_nil,left_cons,permit,right_nil]
    | succ n ih =>
      obtain ⟨c,reach,ok⟩ := ih
      have no : c.q = A → c.h = s2 → c.r ≠ [s2,s1] := by
        rcases c with ⟨q,l,h,r⟩
        intro eq eh er
        change q = A at eq
        change h = s2 at eh
        change r = [s2,s1] at er
        subst q h r
        exact edge _ _ reach
      obtain ⟨y,stepy,safe⟩ := preserves c ok no
      refine ⟨y,?_,safe⟩
      rw [← Nat.add_assoc, run, reach]
      exact stepy

  intro n l r reach
  by_cases p : n < 12
  · interval_cases n <;> simp [run, step, table] at reach
  obtain ⟨c,rc,ic⟩ := live (n-12)
  rw [Nat.add_sub_of_le (by omega : 12 ≤ n), reach] at rc
  cases rc
  exact ic.2.2.2.2.2

end OMA.R_bb25_mixed_base_R1_H1_R1
