import OMAReductions.R_bb25_ca_2lb_R1

-- Step bb25-ca-2lb.R1.H1: hypothesis H1 of reduction bb25-ca-2lb.R1
-- Credit: @chelindos-eng
-- Source: 65-word closure certificate for the 9-cell window transition in OMA.R_bb25_ca_2lb_R1.H1.

namespace OMA.P_bb25_ca_2lb_R1_H1

def pop (z : List Bool × ℕ) : List Bool × ℕ :=
  (z.1.replace true false, if true ∈ z.1 then z.2 else z.2 + 1)

def push (z : List Bool × ℕ) (x : ℕ) : List Bool × ℕ :=
  let t := if x = 3 then pop z else z
  (decide (x = 1) :: t.1, t.2)

def carry (w : List ℕ) : List ℕ :=
  (if w.headD 0 = 3 then 1 else 2) :: w.tail

def put (w : List ℕ) (b : Bool) : List ℕ :=
  if b then 3 :: carry w else 1 :: w

def header (d : ℕ) : List ℕ :=
  match d with
  | 0 => [2] | 1 => [3] | 2 => [1]
  | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]

def emit (z : List Bool × ℕ) : List ℕ :=
  let w := z.1.foldl put []
  header z.2 ++ (if z.2 = 1 then carry w else w)

def G : List (List ℕ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 3, 1, 1, 1],
  [2, 1, 1, 1, 1, 3, 1, 1, 2],
  [2, 1, 1, 1, 1, 3, 1, 2, 1],
  [2, 1, 1, 1, 1, 3, 2, 1, 1],
  [2, 1, 1, 1, 3, 1, 1, 1, 1],
  [2, 1, 1, 1, 3, 1, 1, 1, 2],
  [2, 1, 1, 1, 3, 1, 1, 2, 1],
  [2, 1, 1, 1, 3, 1, 1, 2, 3],
  [2, 1, 1, 1, 3, 1, 2, 1, 1],
  [2, 1, 1, 1, 3, 1, 2, 3, 1],
  [2, 1, 1, 1, 3, 1, 2, 3, 2],
  [2, 1, 1, 1, 3, 2, 1, 1, 1],
  [2, 1, 1, 1, 3, 2, 1, 1, 3],
  [2, 1, 1, 1, 3, 2, 3, 1, 1],
  [2, 1, 1, 1, 3, 2, 3, 1, 2],
  [2, 1, 1, 1, 3, 2, 3, 2, 1],
  [2, 1, 3, 1, 1, 1, 1, 1, 1],
  [2, 1, 3, 1, 1, 1, 1, 1, 2],
  [2, 1, 3, 1, 1, 1, 1, 2, 1],
  [2, 1, 3, 1, 1, 1, 2, 1, 1],
  [2, 1, 3, 1, 1, 2, 1, 1, 1],
  [2, 1, 3, 1, 1, 2, 1, 1, 3],
  [2, 1, 3, 1, 1, 2, 1, 3, 1],
  [2, 1, 3, 1, 1, 2, 1, 3, 2],
  [2, 1, 3, 1, 2, 1, 1, 1, 1],
  [2, 1, 3, 1, 2, 1, 1, 3, 1],
  [2, 1, 3, 1, 2, 1, 1, 3, 2],
  [2, 1, 3, 1, 2, 1, 3, 1, 1],
  [2, 1, 3, 1, 2, 1, 3, 1, 2],
  [2, 1, 3, 1, 2, 1, 3, 2, 1],
  [2, 1, 3, 1, 2, 1, 3, 2, 3],
  [2, 1, 3, 2, 1, 1, 1, 1, 1],
  [2, 1, 3, 2, 1, 1, 1, 1, 3],
  [2, 1, 3, 3, 2, 1, 1, 1, 1],
  [2, 3, 1, 1, 1, 1, 1, 1, 1],
  [2, 3, 1, 1, 1, 1, 1, 1, 2],
  [2, 3, 1, 1, 1, 1, 1, 2, 1],
  [2, 3, 1, 1, 1, 1, 2, 1, 1],
  [2, 3, 1, 1, 1, 2, 1, 1, 1],
  [3, 2, 1, 1, 1, 1, 1, 1, 1],
  [3, 2, 1, 1, 1, 1, 3, 1, 1],
  [3, 2, 1, 1, 1, 1, 3, 1, 2],
  [3, 2, 1, 1, 1, 1, 3, 2, 1],
  [3, 2, 1, 1, 1, 3, 1, 1, 1],
  [3, 2, 1, 1, 1, 3, 1, 1, 2],
  [3, 2, 1, 1, 1, 3, 1, 2, 1],
  [3, 2, 1, 1, 1, 3, 1, 2, 3],
  [3, 2, 1, 1, 1, 3, 2, 1, 1],
  [3, 2, 1, 1, 1, 3, 2, 3, 1],
  [3, 2, 1, 1, 1, 3, 2, 3, 2],
  [3, 2, 1, 3, 1, 1, 1, 1, 1],
  [3, 2, 1, 3, 1, 1, 1, 1, 2],
  [3, 2, 1, 3, 1, 1, 1, 2, 1],
  [3, 2, 1, 3, 1, 1, 1, 2, 3],
  [3, 2, 1, 3, 1, 1, 2, 1, 1],
  [3, 2, 1, 3, 1, 1, 2, 1, 3],
  [3, 2, 1, 3, 1, 1, 2, 3, 1],
  [3, 2, 1, 3, 1, 1, 2, 3, 2],
  [3, 2, 1, 3, 1, 2, 1, 1, 1],
  [3, 2, 1, 3, 1, 2, 1, 1, 3],
  [3, 2, 1, 3, 1, 2, 1, 3, 1],
  [3, 2, 1, 3, 1, 2, 1, 3, 2],
  [3, 2, 1, 3, 2, 1, 1, 1, 1]
]

-- Check each output directly against the same invariant. No table of
-- successor indices or separate enumeration of inputs is needed.
def closed (u : List ℕ) : Bool :=
  (u.length == 9) && (List.finRange 6).all fun k =>
    let z := pop^[k.val] (u.foldl push ([],0))
    decide (z.2 ≤ 5) && G.contains ((emit z).take 9)

theorem check : G.all closed = true := by decide

end OMA.P_bb25_ca_2lb_R1_H1

open OMA.P_bb25_ca_2lb_R1_H1 in
theorem OMA.solution : OMA.R_bb25_ca_2lb_R1.H1 := by
  refine ⟨G, by decide, ?_⟩
  intro u hu
  have h := List.all_eq_true.mp check u hu
  simp only [closed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, List.contains_iff_mem] at h
  exact h
