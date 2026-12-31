import OMAStatements.S_oeis_a289131

open OMA.S_oeis_a289131

def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

-- Each state stands for a prefix. Path s w means that w can finish a
-- word whose initial bits have brought the scanner to state s.
inductive Path : ℕ → List Bool → Prop
  | a : Path 0 (Z (Z []))
  | b {w} : Path 1 w → Path 0 (Z (Z (I (Z w))))
  | c : Path 1 []
  | d {w} : Path 2 w → Path 1 (Z (I w))
  | e {w} : Path 3 w → Path 1 (I (I w))
  | f {w} : Path 4 w → Path 2 (Z w)
  | g {w} : Path 1 w → Path 3 (Z w)
  | h : Path 4 []
  | i {w} : Path 1 w → Path 4 (Z w)
  | j {w} : Path 2 w → Path 4 (I w)

-- A pass changes the state and may leave one pending bit to scan.
def Next (s : ℕ) (w : List Bool) := match s with
  | 0 => Path 0 (rewrite w)
  | 1 => Path 4 (rewrite w)
  | 2 => Path 3 (rewrite w)
  | 3 => Path 2 (rewrite (I w))
  | _ => Path 3 (rewrite (Z w))

theorem step {s w} (path : Path s w) : Next s w := by
  induction path <;> simp only [Next, Z, I, rewrite, List.cons_append, List.nil_append] at *
  all_goals repeat first | assumption | constructor

def pre (s : ℕ) (w : List Bool) := match s with
  | 0 => w
  | 1 => Z (Z (I (Z w)))
  | 2 => Z (Z (I (Z (Z (I w)))))
  | 3 => Z (Z (I (Z (I (I w)))))
  | _ => Z (Z (I (Z (Z (I (Z w))))))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

-- All paths satisfy the same recurrence once their prefix is restored.
theorem lengths {s w} (path : Path s w) :
    let u := pre s w
    L u 6 = L u 5 + 3 * L u 4 - 3 * L u 3 - 2 * L u 2 + 2 * L u 1 := by
  induction path <;>
    simp only [pre, L, Z, I, rewrite, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289131.main := by
  intro n
  induction n using reference.induct <;> try solve | simp [reference, word, rewrite]
  rename_i n a b c d e
  rw [reference, ← a, ← b, ← c, ← d, ← e]
  have p (m) : Path 0 (word m) := by
    induction m with
    | zero => exact .a
    | succ m ih => exact step ih
  exact lengths (p n)
