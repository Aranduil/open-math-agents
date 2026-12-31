import OMAStatements.S_oeis_a289107

open OMA.S_oeis_a289107

def Z := List.cons false
def I := List.cons true

-- Each state stands for a prefix. Run s w means that w can finish a
-- word whose initial bits have brought the scanner to state s.
inductive Run : ℕ → List Bool → Prop
  | a : Run 0 (Z (Z []))
  | b : Run 1 w → Run 0 (Z (Z (I (Z w))))
  | c : Run 1 []
  | d : Run 2 w → Run 1 (Z (Z w))
  | e : Run 3 w → Run 1 (Z (I w))
  | f : Run 4 w → Run 1 (I (I w))
  | g : Run 2 []
  | h : Run 5 w → Run 2 (Z w)
  | i : Run 4 w → Run 2 (I (I w))
  | j : Run 6 w → Run 3 (Z w)
  | k : Run 1 w → Run 4 (Z w)
  | l : Run 5 []
  | m : Run 2 w → Run 5 (Z w)
  | n : Run 3 w → Run 5 (I w)
  | o : Run 6 []
  | p : Run 2 w → Run 6 (Z w)
  | q : Run 3 w → Run 6 (I w)

-- A pass changes the state and may leave one pending bit to scan.
theorem advance {s w} (path : Run s w) :
    Run (match s with | 0 => 0 | 1 => 5 | 2 | 5 => 6 | 4 => 3 | _ => 4)
      (rewrite (match s with | 4 => I w | 5 | 6 => Z w | _ => w)) := by
  induction path <;> simp [Z, I, rewrite] at *
  all_goals repeat first | assumption | constructor

-- A nonempty prefix always begins 0010.
def pre : ℕ → List Bool → List Bool
  | 0, w => w
  | i+1, w => Z (Z (I (Z (match i with
    | 0 => w
    | 1 => Z (Z w)
    | 2 => Z (I w)
    | 3 => I (I w)
    | 4 => Z (Z (Z w))
    | _ => Z (I (Z w))))))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

-- All paths satisfy the same recurrence once their prefix is restored.
theorem lengths {s w} (path : Run s w) :
    let u := pre s w
    L u 5 = 2 * L u 4 - L u 2 := by
  induction path <;>
    simp only [pre, L, Z, I, rewrite, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289107.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b
  rw [reference, ← a, ← b]
  let rec p : ∀ m, Run 0 (word m)
    | 0 => .a
    | m+1 => advance (p m)
  exact lengths (p n)
