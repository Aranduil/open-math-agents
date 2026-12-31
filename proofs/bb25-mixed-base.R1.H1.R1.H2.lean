import OMAReductions.R_bb25_mixed_base_R1_H1_R1

-- Step bb25-mixed-base.R1.H1.R1.H2: state A never reads 4 with exactly 2 2 1 left on its right.
-- Credit: @Pampasgras
-- Shorter proof: @mikkolaaks0. Retain the four suffixes of @Pampasgras.
-- Instead of a table of intermediate configurations, close the invariant
-- backwards under a safe step. Each return through the four cells then
-- needs at most 24 direct steps, including the entry configuration.

namespace OMA.P_bb25_mixed_base_R1_H1_R1_H2
open OMA.S_bb25_mixed_base State Symbol

inductive Out : List Symbol → Prop
  | e0 : Out [s1, s4, s2, s1]
  | e1 : Out [s2, s1, s2, s1]
  | e2 : Out [s2, s2, s2, s1]
  | e3 : Out [s2, s4, s2, s1]
  | cons (x : Symbol) {t : List Symbol} : Out t → Out (x :: t)

inductive Good : Option Cfg → Prop
  | out {q l h r} : Out r → Good (some ⟨q,l,h,r⟩)
  | back {c : Cfg} : (c.h = s4 → c.r ≠ [s2,s2,s1]) → Good (step c) → Good (some c)

set_option maxHeartbeats 1200000 in
theorem visits (q : State) (l : List Symbol) {r : List Symbol} (hr : Out r) :
    Good (some ⟨q,l,r.headD s0,r.tail⟩) := by
  cases hr with
  | cons _ ht => exact .out ht
  | _ =>
    cases q <;>
      repeat
        first
        | exact .out .e0
        | exact .out .e1
        | exact .out .e2
        | exact .out .e3
        | refine Good.back (by simp) ?_
          simp only [step, table, List.headD, List.tail]

theorem good_step {c d : Cfg} (hc : Good (some c)) (hs : step c = some d) :
    Good (some d) := by
  cases hc with
  | back _ h => rwa [hs] at h
  | @out q l h r hr =>
    cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      first
        | exact visits _ _ hr
        | exact .out (.cons _ hr)

set_option maxHeartbeats 1200000 in
theorem good_run (n : ℕ) : ∀ c, run n = some c → Good (some c) := by
  induction n with
  | zero =>
    intro c hc
    rw [← hc, run]
    repeat
      first
      | exact .out .e0
      | refine Good.back (by simp) ?_
        simp only [step, table, List.headD, List.tail]
  | succ n ih =>
    intro c hc
    rw [run, Option.bind_eq_some_iff] at hc
    obtain ⟨b, hb, hs⟩ := hc
    exact good_step (ih b hb) hs

theorem out_ne {r : List Symbol} (hr : Out r) : r ≠ [s2, s2, s1] := by
  rintro rfl
  cases hr with
  | cons _ h => cases h with
    | cons _ h => cases h with
      | cons _ h => cases h

end OMA.P_bb25_mixed_base_R1_H1_R1_H2

open OMA.S_bb25_mixed_base OMA.P_bb25_mixed_base_R1_H1_R1_H2 State Symbol in
theorem OMA.solution : OMA.R_bb25_mixed_base_R1_H1_R1.H2 := by
  intro n l h
  cases good_run n _ h with
  | out hr => exact out_ne hr rfl
  | back bad _ => exact bad rfl rfl
