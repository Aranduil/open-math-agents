import Mathlib

/-!
# Almost-quadratic unweighted tree edit distance

Source: https://vaclavrozhon.github.io/TCS500/
Reference: J. Nogler, A. Polak, B. Saha, V. Vassilevska Williams, Y. Xu, and C. Ye,
"Faster Weighted and Unweighted Tree Edit Distance and APSP Equivalence", arXiv:2411.06502v3.
Credit: @sbkoth

Open problem: can the unweighted ordered rooted tree edit distance between two labeled trees
of size at most `n` be computed in `n^{2 + o(1)}` time in the deterministic word-RAM model?

Conventions:
* `LTree` is a finite rooted ordered tree with natural-number node labels.
* Node metadata (label, strict ancestor relation, strict left-of relation) is extracted by a
  standard preorder traversal (`0 .. T.size - 1`).
* `ted T₁ T₂` is defined via Tai's edit mapping (equivalent to the minimum number of
  unit-cost insertions, deletions, and relabelings): the minimum of
  `(n₁ - |M|) + (n₂ - |M|) + |{(i, j) ∈ M : label(T₁, i) ≠ label(T₂, j)}|` over all partial
  bijections `M ⊆ Fin n₁ × Fin n₂` preserving strict ancestry and preorder order.
* To rule out arbitrarily large alphabets, node labels are bounded by `T₁.size + T₂.size`.
* Input encoding `encTree` writes a tree in preorder as a list of naturals: `1 :: label ::
  (children flattened) ++ [0]`, and the RAM receives `encTree T₁ ++ encTree T₂`.
* Algorithms are deterministic word-RAM programs (`RAM`) with finitely many registers and
  instructions (`halt`, `const`, `mov`, `add`, `sub`, `mul`, `div`, `load`, `store`,
  `jz`), whose register values and memory addresses are bounded by `(n + 2)^w` for a fixed
  constant `w` (standard `O(log n)`-bit word size, ruling out word-parallelism exploits).
* `main` states the affirmative answer: there exists a fixed word-RAM program computing
  `ted T₁ T₂` in `O(n^{2 + ε})` steps for every `ε > 0` (i.e., `n^{2 + o(1)}` time).
  (A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_g_tree_edit_distance_quadratic

/-- A finite rooted ordered tree with natural-number node labels. -/
inductive LTree : Type
  | node (label : ℕ) (children : List LTree) : LTree

/-- Mutual helper returning preorder node records `(label, parent?, isFirst?)` as
`(label, depth)` pairs. -/
def preorderAux : LTree → ℕ → List (ℕ × ℕ)
  | .node l cs, d => (l, d) :: cs.flatMap (fun c => preorderAux c (d + 1))

/-- Preorder list of `(label, depth)` for all nodes in `T`. -/
def LTree.preorder (T : LTree) : List (ℕ × ℕ) :=
  preorderAux T 0

/-- Number of nodes in `T`. -/
def LTree.size (T : LTree) : ℕ :=
  T.preorder.length

/-- Label of the `i`-th node in preorder. -/
def LTree.labelAt (T : LTree) (i : ℕ) : ℕ :=
  (T.preorder.getD i (0, 0)).1

/-- Depth of the `i`-th node in preorder. -/
def LTree.depthAt (T : LTree) (i : ℕ) : ℕ :=
  (T.preorder.getD i (0, 0)).2

/-- Strict ancestor relation in preorder: node `i` is a strict ancestor of node `j` iff
`i < j`, `depth(i) < depth(j)`, and every node `k` with `i < k ≤ j` has
`depth(i) < depth(k)`. -/
def LTree.isAnc (T : LTree) (i j : ℕ) : Prop :=
  i < j ∧ T.depthAt i < T.depthAt j ∧
    ∀ k : ℕ, i < k → k ≤ j → T.depthAt i < T.depthAt k

/-- Validity of a Tai edit mapping `M` between trees `T₁` and `T₂`: a partial bijection
preserving preorder order and strict ancestry. -/
def IsTaiMapping (T₁ T₂ : LTree) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ M, p.1 < T₁.size ∧ p.2 < T₂.size) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ↔ p.2 = q.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 < q.1 ↔ p.2 < q.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, T₁.isAnc p.1 q.1 ↔ T₂.isAnc p.2 q.2)

/-- Cost of a Tai edit mapping: unmatched deletions in `T₁`, unmatched insertions in `T₂`,
plus relabelings of matched pairs with different labels. -/
def mappingCost (T₁ T₂ : LTree) (M : Finset (ℕ × ℕ)) : ℕ :=
  (T₁.size - M.card) + (T₂.size - M.card) +
    (M.filter (fun p => decide (T₁.labelAt p.1 ≠ T₂.labelAt p.2))).card

/-- Unweighted ordered rooted tree edit distance between `T₁` and `T₂`. -/
noncomputable def ted (T₁ T₂ : LTree) : ℕ :=
  sInf {c : ℕ | ∃ M : Finset (ℕ × ℕ), IsTaiMapping T₁ T₂ M ∧ mappingCost T₁ T₂ M = c}

/-- Preorder bracket encoding of a labeled tree as a list of natural numbers. -/
def encTree : LTree → List ℕ
  | .node l cs => 1 :: l :: cs.flatMap encTree ++ [0]

/-- Instruction set of a deterministic word-RAM. -/
inductive Instr : Type
  | halt : Instr
  | const (dst val : ℕ) : Instr
  | mov (dst src : ℕ) : Instr
  | add (dst a b : ℕ) : Instr
  | sub (dst a b : ℕ) : Instr
  | mul (dst a b : ℕ) : Instr
  | div (dst a b : ℕ) : Instr
  | load (dst addrReg : ℕ) : Instr
  | store (addrReg src : ℕ) : Instr
  | jz (reg target : ℕ) : Instr

/-- A deterministic word-RAM program. -/
abbrev RAM : Type := List Instr

/-- Configuration of a word-RAM: program counter, register file, and memory. -/
structure RAMState where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- Initial configuration on input list `x`: length in `reg 0`, input values in `mem 0..|x|-1`. -/
def initRAM (x : List ℕ) : RAMState :=
  { pc := 0
    reg := fun r => if r = 0 then x.length else 0
    mem := fun i => x.getD i 0 }

/-- Update a function at a single natural-number index. -/
def upd (f : ℕ → ℕ) (i v : ℕ) : ℕ → ℕ :=
  fun j => if j = i then v else f j

/-- Single execution step of a word-RAM, enforcing word bound `< B` on all written values
and accessed memory addresses. Returns `none` when halting at `Instr.halt`, or on
out-of-bounds instruction/word violations (handled via `stepBounded`). -/
def stepRAM (prog : RAM) (B : ℕ) (s : RAMState) : Option (Sum ℕ RAMState) :=
  match prog[s.pc]? with
  | none => none
  | some .halt => some (.inl (s.reg 0))
  | some (.const d v) =>
      if v < B then some (.inr { s with pc := s.pc + 1, reg := upd s.reg d v }) else none
  | some (.mov d a) =>
      some (.inr { s with pc := s.pc + 1, reg := upd s.reg d (s.reg a) })
  | some (.add d a b) =>
      let v := s.reg a + s.reg b
      if v < B then some (.inr { s with pc := s.pc + 1, reg := upd s.reg d v }) else none
  | some (.sub d a b) =>
      some (.inr { s with pc := s.pc + 1, reg := upd s.reg d (s.reg a - s.reg b) })
  | some (.mul d a b) =>
      let v := s.reg a * s.reg b
      if v < B then some (.inr { s with pc := s.pc + 1, reg := upd s.reg d v }) else none
  | some (.div d a b) =>
      some (.inr { s with pc := s.pc + 1, reg := upd s.reg d (s.reg a / s.reg b) })
  | some (.load d a) =>
      let addr := s.reg a
      if addr < B then some (.inr { s with pc := s.pc + 1, reg := upd s.reg d (s.mem addr) }) else none
  | some (.store a b) =>
      let addr := s.reg a
      if addr < B then some (.inr { s with pc := s.pc + 1, mem := upd s.mem addr (s.reg b) }) else none
  | some (.jz r target) =>
      let pc' := if s.reg r = 0 then target else s.pc + 1
      some (.inr { s with pc := pc' })

/-- `prog` halts on input `x` with word bound `B` within `t` steps and outputs `out`. -/
def HaltsWithin (prog : RAM) (B : ℕ) (x : List ℕ) (out : ℕ) : ℕ → Prop
  | 0 => False
  | t + 1 =>
      match stepRAM prog B (initRAM x) with
      | some (.inl v) => v = out
      | some (.inr s) => HaltsFrom prog B s out t
      | none => False
where
  /-- Continuation helper from state `s`. -/
  HaltsFrom (prog : RAM) (B : ℕ) (s : RAMState) (out : ℕ) : ℕ → Prop
    | 0 => False
    | t + 1 =>
        match stepRAM prog B s with
        | some (.inl v) => v = out
        | some (.inr s') => HaltsFrom prog B s' out t
        | none => False

/-- Can unweighted ordered rooted tree edit distance between two trees of size at most `n`
be computed in `n^{2 + o(1)}` time on a deterministic `O(log n)`-word RAM? (A proof of
either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ (prog : RAM) (w : ℕ),
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T₁ T₂ : LTree,
            (∀ p ∈ T₁.preorder, p.1 < T₁.size + T₂.size) →
            (∀ p ∈ T₂.preorder, p.1 < T₁.size + T₂.size) →
            let n := max T₁.size T₂.size
            ∃ t : ℕ,
              (t : ℝ) ≤ C * ((n + 1 : ℝ) ^ ((2 : ℝ) + ε)) ∧
              HaltsWithin prog ((n + 2) ^ w) (encTree T₁ ++ encTree T₂) (ted T₁ T₂) t) := by
  sorry

end OMA.S_g_tree_edit_distance_quadratic
