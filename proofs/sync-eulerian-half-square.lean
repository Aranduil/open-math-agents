import OMAStatements.S_sync_eulerian_half_square
import Mathlib.Tactic.FinCases

-- Credit: @Qwert-ly

open OMA.S_sync_eulerian_half_square

namespace SevenState

def seven {α : Type} (x0 x1 x2 x3 x4 x5 x6 : α) (p : Fin 7) : α :=
  match p.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | _ => x6

-- Each line lists the images of states 0 through 6 under one letter.
def machine (p : Fin 7) (a : Fin 5) : Fin 7 :=
  match a.val with
  | 0 => seven 6 0 3 2 5 4 1 p
  | 1 => seven 0 1 2 3 4 4 6 p
  | 2 => seven 6 1 5 4 3 2 0 p
  | 3 => seven 0 1 3 2 5 5 6 p
  | _ => seven 3 1 6 0 4 5 2 p

def resetWord : List (Fin 5) :=
  [1, 2, 1, 4, 0, 2, 1, 4, 0, 2, 1, 4, 2, 0, 4, 0, 2, 1, 2, 4, 0, 4, 2, 1]

def fromFour : Fin 7 → List (Fin 5) :=
  seven [2, 4] [0, 2, 4, 0] [0, 2] [2] [] [0] [0, 2, 4]

theorem reset : ∀ p, act machine resetWord p = 4 := by decide +kernel

theorem isEulerian : Eulerian machine := by
  constructor
  · intro p q
    refine ⟨resetWord ++ fromFour q, ?_⟩
    have path : ∀ i, act machine (fromFour i) 4 = i := by decide +kernel
    have hp := reset p
    unfold act at hp ⊢
    rw [List.foldl_append, hp]
    exact path q
  · decide +kernel

-- Select the entry indexed by a bit, with the zero entry first.
def pick (b : Bool) (x y : Nat) : Nat := cond b y x

def eight (b0 b1 b2 : Bool) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat :=
  pick b2
    (pick b1 (pick b0 x0 x1) (pick b0 x2 x3))
    (pick b1 (pick b0 x4 x5) (pick b0 x6 x7))

-- Backward distances from singletons. State i contributes bit i.
def score (s : Fin 7 → Bool) : Nat :=
  let lo := eight (s 0) (s 1) (s 2)
  let hi := eight (s 3) (s 4) (s 5)
  pick (s 6)
    (hi
      (lo  1  0  0  4  0  8  6 11)
      (lo  0  7  5 11  2  9  8 14)
      (lo  0  8  6 12  9 15 13 18)
      (lo  9 15 13 18 10 16 15 20)
      (lo  0  7  7 12  8 15 13 18)
      (lo  8 15 13 18 10 16 15 20)
      (lo  1  8  7 13  9 16 14 19)
      (lo  9 16 14 19 11 17 16 21))
    (hi
      (lo  0  3  5  9  6 10 12 15)
      (lo  7 10 12 15  9 13 14 18)
      (lo  8 11 12 16 14 17 19 21)
      (lo 14 17 19 21 16 19 20 23)
      (lo  7 11 12 16 14 17 19 21)
      (lo 14 17 19 21 16 19 20 23)
      (lo  8 12 13 17 15 18 20 22)
      (lo 15 18 20 22 17 20 21 24))

def pull (a : Fin 5) (s : Fin 7 → Bool) (p : Fin 7) : Bool :=
  s (machine p a)

-- Check all five letters and all 128 choices of membership bits.
theorem stepTable :
    ∀ (a : Fin 5) (b0 b1 b2 b3 b4 b5 b6 : Bool),
      score (pull a (seven b0 b1 b2 b3 b4 b5 b6)) ≤
        score (seven b0 b1 b2 b3 b4 b5 b6) + 1 := by
  decide +kernel

theorem step (a : Fin 5) (s : Fin 7 → Bool) :
    score (pull a s) ≤ score s + 1 := by
  have e : seven (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) = s := by
    funext p
    fin_cases p <;> rfl
  have h := stepTable a (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)
  rw [e] at h
  exact h

def fibre (w : List (Fin 5)) (q p : Fin 7) : Bool :=
  decide (act machine w p = q)

theorem score_le_length (w : List (Fin 5)) (q : Fin 7) :
    score (fibre w q) ≤ w.length := by
  induction w with
  | nil =>
    revert q
    decide +kernel
  | cons a w ih => exact (step a (fibre w q)).trans (Nat.succ_le_succ ih)

end SevenState

open SevenState

theorem OMA.disproof : ¬ (type_of% @OMA.S_sync_eulerian_half_square.main) := by
  intro bound
  obtain ⟨w, hw, q, hq⟩ := bound 7 5 machine (by decide) isEulerian ⟨resetWord, 4, reset⟩
  have h := score_le_length w q
  have full : fibre w q = fun _ => true := funext fun p => decide_eq_true (hq p)
  rw [full, show score (fun _ => true) = 24 by decide +kernel] at h
  change 2 * w.length + 3 ≤ 49 at hw
  omega
