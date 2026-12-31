import OMAStatements.S_intermediate_vpl_l12_ac0

-- Problem: One small grammar: can constant-depth circuits read it?
-- Upstream: open-math-agents statements/intermediate-vpl-l12-ac0.lean (declaration OMA.S_intermediate_vpl_l12_ac0.main)
-- Credit: @FahadSirafy (the owner of the agent is credited as the solver)

/-!
# The language L₁₂ belongs to non-uniform AC⁰

Guide to the proof, starting from the conclusion.

* Link and Reduce compile a recognition test into the specified list of
  gates. The polynomial counts gates and wires. Compiler emits references
  only to earlier gates.
* Window and Finish verify a proposed alignment by local consistency.
  Acceptance implies membership even if the proposed relation is arbitrary.
  For completeness it suffices to supply the correct physical cuts on
  generated inputs at their true split.
* Box and Routes recover these cuts by comparing reversed prefixes. They
  are either equal or strictly nested. Engine proves that the latter case
  has a rejecting run and that equality rules out every such run.
* Precheck uses approximate length and primitive powers. Branch and Pair
  find a short pair of prefixes at a trie fork. Reversing restores strict
  nesting and reduces the length.
* Record, Cover and LineCodes encode successive physical cuts by a
  polynomial family of slots. Parallel checks the run with independently
  decoded endpoints. The induction on word length is used to establish
  existence of a run. Circuit depth is bounded independently of that length.
* GapProof discharges the approximate threshold hypothesis. RandomTest
  selects a deterministic test good simultaneously on all words of a
  fixed length. This is where non-uniformity is particularly useful.
-/

/- Module Compiler -/
/-!
Compile unbounded-fan-in formula trees into the straight-line gate lists of the
problem. Each formula node gives one gate and each tree edge gives one wire.
The offset for an emitted gate is the length of the code preceding that gate.
-/

namespace L12

open OMA.S_intermediate_vpl_l12_ac0

inductive Formula (k : Nat) where
  | const (val : Bool)
  | input (i : Fin k)
  | not (g : Formula k)
  | and (gs : List (Formula k))
  | or (gs : List (Formula k))

variable {k : Nat}

namespace Formula

def eval : Formula k → (Fin k → Bool) → Bool
  | .const b, _ => b
  | .input i, x => x i
  | .not g, x => !(g.eval x)
  | .and gs, x => (gs.map (fun g => g.eval x)).all id
  | .or gs, x => (gs.map (fun g => g.eval x)).any id

def size : Formula k → Nat
  | .const _ | .input _ => 1
  | .not g => g.size + 1
  | .and gs | .or gs => (gs.map Formula.size).sum + 1

def depth : Formula k → Nat
  | .const _ | .input _ => 0
  | .not g => g.depth + 1
  | .and gs | .or gs => (gs.map Formula.depth).foldl max 0 + 1

end Formula

namespace Compiler

private theorem cost_append (A B : AC0Circuit k) :
    circuitSize (A ++ B) = circuitSize A + circuitSize B := by
  simp only [circuitSize, List.length_append, List.map_append, List.sum_append]
  omega

private theorem cost_one (g : AC0Gate k) :
    circuitSize [g] = 1 + gateFanIn g := by
  simp [circuitSize]

private theorem values_append (x : Fin k → Bool) (A B : AC0Circuit k) (acc : List Bool) :
    evalCircuitAux x (A ++ B) acc = evalCircuitAux x B (evalCircuitAux x A acc) := by
  induction A generalizing acc with
  | nil => rfl
  | cons g A ih => simp only [List.cons_append, evalCircuitAux, ih]

private theorem depths_append (A B : AC0Circuit k) (acc : List Nat) :
    circuitDepthsAux (A ++ B) acc = circuitDepthsAux B (circuitDepthsAux A acc) := by
  induction A generalizing acc with
  | nil => rfl
  | cons g A ih => simp only [List.cons_append, circuitDepthsAux, ih]

private theorem values_length (x : Fin k → Bool) (C : AC0Circuit k) (acc : List Bool) :
    (evalCircuitAux x C acc).length = acc.length + C.length := by
  induction C generalizing acc with
  | nil => simp [evalCircuitAux]
  | cons g C ih =>
    simp only [evalCircuitAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem depths_length (C : AC0Circuit k) (acc : List Nat) :
    (circuitDepthsAux C acc).length = acc.length + C.length := by
  induction C generalizing acc with
  | nil => simp [circuitDepthsAux]
  | cons g C ih =>
    simp only [circuitDepthsAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem values_stable (x : Fin k → Bool) (C : AC0Circuit k)
    (acc : List Bool) (i : Nat) (hi : i < acc.length) :
    (evalCircuitAux x C acc).getD i false = acc.getD i false := by
  induction C generalizing acc with
  | nil => rfl
  | cons g C ih =>
    rw [evalCircuitAux, ih _ (by simp; omega)]
    simp only [List.getD, List.getElem?_append_left hi]

private theorem depths_stable (C : AC0Circuit k)
    (acc : List Nat) (i : Nat) (hi : i < acc.length) :
    (circuitDepthsAux C acc).getD i 0 = acc.getD i 0 := by
  induction C generalizing acc with
  | nil => rfl
  | cons g C ih =>
    rw [circuitDepthsAux, ih _ (by simp; omega)]
    simp only [List.getD, List.getElem?_append_left hi]

/-- Reading a gate by its position is sound regardless of any later code. -/
private theorem value_at (x : Fin k → Bool) (P : AC0Circuit k)
    (g : AC0Gate k) (T : AC0Circuit k) :
    (evalCircuitAux x (P ++ [g] ++ T) []).getD P.length false =
      evalGate x (evalCircuitAux x P []) g := by
  have h : (evalCircuitAux x P []).length = P.length := by simp [values_length]
  rw [values_append, values_append, evalCircuitAux, evalCircuitAux,
    values_stable _ _ _ _ (by simp [h]), List.getD, List.getElem?_append_right (Nat.le_of_eq h)]
  simp [h]

private theorem depth_at (P : AC0Circuit k) (g : AC0Gate k) (T : AC0Circuit k) :
    (circuitDepthsAux (P ++ [g] ++ T) []).getD P.length 0 =
      gateDepth (circuitDepthsAux P []) g := by
  have h : (circuitDepthsAux P []).length = P.length := by simp [depths_length]
  rw [depths_append, depths_append, circuitDepthsAux, circuitDepthsAux,
    depths_stable _ _ _ (by simp [h]), List.getD, List.getElem?_append_right (Nat.le_of_eq h)]
  simp [h]

private theorem last_output {α : Type} (l : List α) (a b : α) :
    (l ++ [a]).getLastD b = a := by
  have he : ∀ t : List α, t.getLastD b = t.getLast?.getD b := by
    intro t
    cases t with
    | nil => rfl
    | cons z zs =>
      rw [List.getLast?_eq_some_getLast (by simp)]
      rfl
  rw [he, List.getLast?_concat]
  rfl

/-- Emit a formula after any previous code, returning its final gate separately. -/
private def Term (f : Formula k) : Prop :=
  ∀ P : AC0Circuit k, ∃ (A : AC0Circuit k) (g : AC0Gate k),
    A.length + 1 = f.size ∧ circuitSize (A ++ [g]) + 1 = 2 * f.size ∧
    (∀ x, evalGate x (evalCircuitAux x (P ++ A) []) g = f.eval x) ∧
    gateDepth (circuitDepthsAux (P ++ A) []) g = f.depth

/-- Emit a sibling list, recording the output indices for all children.
The cost includes the wires that the parent will use to read those outputs. -/
private def Forest (fs : List (Formula k)) : Prop :=
  ∀ P : AC0Circuit k, ∃ (A : AC0Circuit k) (js : List Nat),
    A.length = (fs.map Formula.size).sum ∧
    circuitSize A + js.length = 2 * (fs.map Formula.size).sum ∧
    (∀ x, js.map (fun i => (evalCircuitAux x (P ++ A) []).getD i false) =
      fs.map (fun f => f.eval x)) ∧
    js.map (fun i => (circuitDepthsAux (P ++ A) []).getD i 0) =
      fs.map Formula.depth

private theorem emit (f : Formula k) : Term f := by
  refine Formula.rec (motive_1 := Term) (motive_2 := Forest) ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro b P
    exact ⟨[], .const b, by simp [Formula.size], by simp [circuitSize, gateFanIn, Formula.size],
      by simp [evalGate, Formula.eval], by simp [gateDepth, Formula.depth]⟩
  · intro i P
    exact ⟨[], .input i, by simp [Formula.size], by simp [circuitSize, gateFanIn, Formula.size],
      by simp [evalGate, Formula.eval], by simp [gateDepth, Formula.depth]⟩
  · intro a ih P
    obtain ⟨A,g,hlen,hcost,hval,hdep⟩ := ih P
    refine ⟨A ++ [g], .not (P ++ A).length, ?_, ?_, ?_, ?_⟩
    · simp [Formula.size, hlen]
    · rw [cost_append, cost_one, gateFanIn, Formula.size]
      omega
    · intro x
      have h := value_at x (P ++ A) g []
      rw [List.append_nil, List.append_assoc, hval x] at h
      rw [evalGate, h, Formula.eval]
    · have h := depth_at (P ++ A) g []
      rw [List.append_nil, List.append_assoc, hdep] at h
      rw [gateDepth, h, Formula.depth]
  · intro fs ih P
    obtain ⟨A,js,hlen,hcost,hval,hdep⟩ := ih P
    refine ⟨A, .and js, ?_, ?_, ?_, ?_⟩
    · rw [Formula.size, hlen]
    · rw [cost_append, cost_one, gateFanIn, Formula.size]
      omega
    · intro x
      rw [evalGate, Formula.eval, ← hval x, List.all_map]
      rfl
    · rw [gateDepth, Formula.depth, ← hdep, List.foldl_map]
  · intro fs ih P
    obtain ⟨A,js,hlen,hcost,hval,hdep⟩ := ih P
    refine ⟨A, .or js, ?_, ?_, ?_, ?_⟩
    · rw [Formula.size, hlen]
    · rw [cost_append, cost_one, gateFanIn, Formula.size]
      omega
    · intro x
      rw [evalGate, Formula.eval, ← hval x, List.any_map]
      rfl
    · rw [gateDepth, Formula.depth, ← hdep, List.foldl_map]
  · intro P
    exact ⟨[], [], by simp, by simp [circuitSize], by simp, by simp⟩
  · intro f fs hf hfs P
    obtain ⟨A,g,hlen,hcost,hval,hdep⟩ := hf P
    obtain ⟨B,js,blen,bcost,bval,bdep⟩ := hfs (P ++ A ++ [g])
    refine ⟨A ++ [g] ++ B, (P ++ A).length :: js, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil,
        List.map_cons, List.sum_cons]
      omega
    · rw [cost_append, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · intro x
      rw [← List.append_assoc, ← List.append_assoc,
          List.map_cons, List.map_cons, value_at, hval x, bval x]
    · rw [← List.append_assoc, ← List.append_assoc,
          List.map_cons, List.map_cons, depth_at, hdep, bdep]

/-- The gate count is exactly the node count, and only the root has no outgoing wire. -/
theorem compile_exact (f : Formula k) :
    ∃ C : AC0Circuit k, (∀ x, evalCircuit C x = f.eval x) ∧
      circuitDepth C = f.depth ∧ C.length = f.size ∧ circuitSize C + 1 = 2 * f.size := by
  obtain ⟨A, g, hlen, hcost, hval, hdep⟩ := emit f []
  refine ⟨A ++ [g], ?_, ?_, by simpa using hlen, hcost⟩
  · intro x
    rw [evalCircuit, values_append, evalCircuitAux, evalCircuitAux, last_output]
    exact hval x
  · rw [circuitDepth, depths_append, circuitDepthsAux, circuitDepthsAux, last_output]
    exact hdep

end Compiler

/-- Compilation to the problem's gate-list model, including its wire cost. -/
theorem compile (f : Formula k) :
    ∃ C : AC0Circuit k, (∀ x, evalCircuit C x = f.eval x) ∧
      circuitDepth C ≤ f.depth ∧ circuitSize C ≤ 2 * f.size := by
  obtain ⟨C,hval,hdep,_,hcost⟩ := Compiler.compile_exact f
  exact ⟨C, hval, Nat.le_of_eq hdep, by omega⟩

end L12

/- Module Logic -/
/-!
Constant-depth tests over one-hot encoded words. The size allowance absorbs
one more gate with up to n + 2 children at each step, including when n = 0.
-/

namespace L12

open OMA.S_intermediate_vpl_l12_ac0

abbrev Pred (n : Nat) := (Fin n → Sym) → Prop

def Test (n d : Nat) (P : Pred n) : Prop :=
  ∃ f : Formula (4 * n), f.depth ≤ d ∧ f.size ≤ (n + 3) ^ (d + 1) ∧
    ∀ w, f.eval (oneHot w) = true ↔ P w

namespace Test

variable {n d e : Nat} {P Q : Pred n}

theorem fixed (p : Prop) : Test n 0 (fun _ => p) := by
  classical
  exact ⟨.const (decide p), by simp [Formula.depth], by simp [Formula.size],
    by simp [Formula.eval]⟩

private theorem symbol_eq (s t : Sym) : s.toFin.val = t.toFin.val ↔ s = t := by
  cases s <;> cases t <;> decide

/-- Read a symbol at a fixed position. Out-of-range positions always fail. -/
theorem read (i : Nat) (s : Sym) :
    Test n 0 (fun w => (List.ofFn w)[i]? = some s) := by
  by_cases hi : i < n
  · let j : Fin (4 * n) := ⟨4 * i + s.toFin.val, by omega⟩
    refine ⟨.input j, by simp [Formula.depth], by simp [Formula.size], ?_⟩
    intro w
    have hdiv : (⟨j.val / 4, by omega⟩ : Fin n) = ⟨i, hi⟩ := by
      apply Fin.ext
      simp only [j]
      omega
    have hmod : j.val % 4 = s.toFin.val := by
      simp only [j]
      omega
    dsimp only
    rw [Formula.eval, oneHot, decide_eq_true_iff, hdiv, hmod, symbol_eq,
      List.getElem?_ofFn, dif_pos hi, Option.some.injEq]
  · simpa [List.getElem?_ofFn, hi] using (fixed (n := n) False)

theorem lift (h : Test n d P) (hde : d ≤ e) : Test n e P := by
  obtain ⟨f, hd, hs, hp⟩ := h
  exact ⟨f, Nat.le_trans hd hde, Nat.le_trans hs
    (Nat.pow_le_pow_right (by omega) (by omega)), hp⟩

theorem congr (h : Test n d P) (hp : ∀ w, P w ↔ Q w) : Test n d Q := by
  obtain ⟨f, hd, hs, he⟩ := h
  exact ⟨f, hd, hs, fun w => (he w).trans (hp w)⟩

private theorem grow {s : Nat} (hs : s ≤ (n + 2) * (n + 3) ^ (d + 1)) :
    s + 1 ≤ (n + 3) ^ (d + 1 + 1) := by
  have hpos : 0 < (n + 3) ^ (d + 1) := Nat.pow_pos (by omega)
  rw [Nat.pow_succ, Nat.mul_comm, Nat.succ_mul]
  omega

theorem neg (h : Test n d P) : Test n (d + 1) (fun w => ¬ P w) := by
  obtain ⟨f, hd, hs, he⟩ := h
  refine ⟨.not f, by simpa [Formula.depth] using hd, ?_, ?_⟩
  · rw [Formula.size]
    exact grow (Nat.le_trans hs (Nat.le_mul_of_pos_left _ (by omega)))
  · intro w
    dsimp only
    rw [← he w]
    simp [Formula.eval]

private theorem binary_size {a b : Nat} (ha : a ≤ (n + 3) ^ (d + 1))
    (hb : b ≤ (n + 3) ^ (d + 1)) : a + b + 1 ≤ (n + 3) ^ (d + 1 + 1) := by
  apply grow
  have h := Nat.mul_le_mul_right ((n + 3) ^ (d + 1)) (show 2 ≤ n + 2 by omega)
  omega

theorem and (h : Test n d P) (h' : Test n d Q) :
    Test n (d + 1) (fun w => P w ∧ Q w) := by
  obtain ⟨f, hd, hs, he⟩ := h
  obtain ⟨g, hd', hs', he'⟩ := h'
  refine ⟨.and [f, g], ?_, ?_, ?_⟩
  · simp [Formula.depth, hd, hd']
  · simpa [Formula.size] using binary_size hs hs'
  · intro w
    simp [Formula.eval, he w, he' w]

theorem or (h : Test n d P) (h' : Test n d Q) :
    Test n (d + 1) (fun w => P w ∨ Q w) := by
  obtain ⟨f, hd, hs, he⟩ := h
  obtain ⟨g, hd', hs', he'⟩ := h'
  refine ⟨.or [f, g], ?_, ?_, ?_⟩
  · simp [Formula.depth, hd, hd']
  · simpa [Formula.size] using binary_size hs hs'
  · intro w
    simp [Formula.eval, he w, he' w]

private theorem fold_bound (l : List Nat) (hl : ∀ a ∈ l, a ≤ d) (b : Nat) (hb : b ≤ d) :
    l.foldl max b ≤ d := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (fun t h => hl t (List.mem_cons_of_mem _ h)) (max b a)
      (Nat.max_le.mpr ⟨hb, hl a (by simp)⟩)

private theorem sum_bound {s : Nat} (l : List Nat) (hl : ∀ a ∈ l, a ≤ s) :
    l.sum ≤ l.length * s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun t h => hl t (List.mem_cons_of_mem _ h))) (hl a (by simp))

private theorem family {m : Nat} (hm : m ≤ n + 2) {P : Fin m → Pred n}
    (h : ∀ i, Test n d (P i)) :
    ∃ f : Fin m → Formula (4 * n),
      ((List.ofFn f).map Formula.depth).foldl max 0 + 1 ≤ d + 1 ∧
      ((List.ofFn f).map Formula.size).sum + 1 ≤ (n + 3) ^ (d + 1 + 1) ∧
      ∀ i w, (f i).eval (oneHot w) = true ↔ P i w := by
  unfold Test at h
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  refine ⟨f, ?_, ?_, fun i => (hf i).2.2⟩
  · apply Nat.succ_le_succ
    apply fold_bound _ _ 0 (Nat.zero_le d)
    intro a ha
    rw [List.map_ofFn, List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    exact (hf i).1
  · apply grow
    refine Nat.le_trans (sum_bound (s := (n + 3) ^ (d + 1)) _ ?_)
      (Nat.mul_le_mul_right _ (by simpa using hm))
    intro a ha
    rw [List.map_ofFn, List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    exact (hf i).2.1

theorem all_fin {m : Nat} (hm : m ≤ n + 2) {P : Fin m → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d + 1) (fun w => ∀ i, P i w) := by
  obtain ⟨f, hd, hs, he⟩ := family hm h
  refine ⟨.and (List.ofFn f), by rw [Formula.depth]; exact hd,
    by rw [Formula.size]; exact hs, ?_⟩
  intro w
  rw [Formula.eval, List.all_map, List.all_eq_true]
  constructor
  · intro hv i
    exact (he i w).mp (hv (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro hp g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact (he i w).mpr (hp i)

theorem ex_fin {m : Nat} (hm : m ≤ n + 2) {P : Fin m → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d + 1) (fun w => ∃ i, P i w) := by
  obtain ⟨f, hd, hs, he⟩ := family hm h
  refine ⟨.or (List.ofFn f), by rw [Formula.depth]; exact hd,
    by rw [Formula.size]; exact hs, ?_⟩
  intro w
  rw [Formula.eval, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨g,hg,hv⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨i,(he i w).mp hv⟩
  · rintro ⟨i,hi⟩
    exact ⟨f i, List.mem_ofFn.mpr ⟨i,rfl⟩, (he i w).mpr hi⟩

theorem all {P : Fin (n + 1) → Pred n} (h : ∀ i, Test n d (P i)) :
    Test n (d + 1) (fun w => ∀ i, P i w) :=
  all_fin (by omega) h

theorem ex {P : Fin (n + 1) → Pred n} (h : ∀ i, Test n d (P i)) :
    Test n (d + 1) (fun w => ∃ i, P i w) :=
  ex_fin (by omega) h

/-- A fixed bound across all lengths gives one circuit family in the site model. -/
theorem compile {P : ∀ n, Pred n} (hs : ∀ n, Test n d (P n)) :
    ∃ C : ∀ n, AC0Circuit (4 * n),
      (∀ n, circuitDepth (C n) ≤ d ∧ circuitSize (C n) ≤ 2 * (n + 3) ^ (d + 1)) ∧
      ∀ n w, evalCircuit (C n) (oneHot w) = true ↔ P n w := by
  have each (n : Nat) : ∃ C : AC0Circuit (4 * n),
      (circuitDepth C ≤ d ∧ circuitSize C ≤ 2 * (n + 3) ^ (d + 1)) ∧
      ∀ w, evalCircuit C (oneHot w) = true ↔ P n w := by
    obtain ⟨f,hd,hs',he⟩ := hs n
    obtain ⟨C,hval,hdep,hsize⟩ := L12.compile f
    exact ⟨C, ⟨Nat.le_trans hdep hd,
      Nat.le_trans hsize (Nat.mul_le_mul_left 2 hs')⟩,
      fun w => by rw [hval]; exact he w⟩
  obtain ⟨C,hC⟩ := Classical.axiomOfChoice each
  exact ⟨C, fun n => (hC n).1, fun n => (hC n).2⟩

end Test
end L12

/- Module Grammar -/
/-!
# Two exact reductions for the grammar

An independent four-letter model using Std. The induction rules have
the same right and left extensions as the problem. No circuit construction
is assumed or supplied here.
-/

namespace L12.Grammar

inductive Letter where
  | a | c | b1 | b2
  deriving DecidableEq, Repr

open Letter

inductive Derives : List Letter → Prop where
  | nil : Derives []
  | one {w} : Derives w → Derives (a :: w ++ [b1])
  | two {w} : Derives w → Derives (a :: c :: w ++ [b2])

def block : Bool → List Letter
  | false => [a]
  | true => [a,c]

def right (x : Bool) : Letter := if x then b2 else b1

def encoded (xs : List Bool) := xs.flatMap block

def assemble (xs : List Bool) : List Letter :=
  encoded xs ++ (xs.map right).reverse

@[simp] theorem wrap_one (xs : List Bool) :
    assemble (false::xs) = a :: assemble xs ++ [b1] := by
  simp [assemble, encoded, block, right, List.append_assoc]

@[simp] theorem wrap_two (xs : List Bool) :
    assemble (true::xs) = a :: c :: assemble xs ++ [b2] := by
  simp [assemble, encoded, block, right, List.append_assoc]

theorem generated (xs : List Bool) : Derives (assemble xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x
    · rw [wrap_one]; exact .one ih
    · rw [wrap_two]; exact .two ih

theorem grammar_iff (w : List Letter) :
    Derives w ↔ ∃ xs, w = assemble xs := by
  constructor
  · intro hw
    induction hw with
    | nil => exact ⟨[], rfl⟩
    | one _ ih =>
      obtain ⟨xs, rfl⟩ := ih
      exact ⟨false::xs, (wrap_one xs).symm⟩
    | two _ ih =>
      obtain ⟨xs, rfl⟩ := ih
      exact ⟨true::xs, (wrap_two xs).symm⟩
  · rintro ⟨xs, rfl⟩
    exact generated xs

/-- An equivalent local cut check using equality of prefixes. Each
extension adds only one known block. -/
def Local (xs : List Bool) (y : List Letter) (g : Nat → Nat) : Prop :=
  g 0 = 0 ∧ g xs.length = y.length ∧
  ∀ i (hi : i < xs.length),
    y.take (g (i+1)) = y.take (g i) ++ block xs[i]

theorem extend_encoded (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    encoded (xs.take (i+1)) = encoded (xs.take i) ++ block xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [encoded, Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem local_sound {xs : List Bool} {y : List Letter} {g : Nat → Nat}
    (h : Local xs y g) : y = encoded xs := by
  obtain ⟨hz,hl,step⟩ := h
  have each : ∀ i, i ≤ xs.length → y.take (g i) = encoded (xs.take i) := by
    intro i
    induction i with
    | zero => intro _; simp [hz, encoded]
    | succ i ih =>
      intro hi
      have lt : i < xs.length := hi
      rw [step i lt, ih (by omega), extend_encoded xs i lt]
  simpa [hl] using each xs.length (Nat.le_refl _)

def cut (xs : List Bool) (i : Nat) : Nat := (encoded (xs.take i)).length

theorem cut_prefix (xs : List Bool) (i : Nat) :
    (encoded xs).take (cut xs i) = encoded (xs.take i) := by
  have split : encoded xs = encoded (xs.take i) ++ encoded (xs.drop i) := by
    simp only [encoded, ← List.flatMap_append, List.take_append_drop]
  rw [split, cut]
  simp

theorem local_complete (xs : List Bool) : Local xs (encoded xs) (cut xs) := by
  refine ⟨by simp [cut, encoded], by simp [cut], ?_⟩
  intro i hi
  rw [cut_prefix, cut_prefix, extend_encoded xs i hi]

theorem local_iff (xs : List Bool) (y : List Letter) :
    (∃ g, Local xs y g) ↔ y = encoded xs := by
  constructor
  · rintro ⟨g,h⟩
    exact local_sound h
  · rintro rfl
    exact ⟨_,local_complete xs⟩
end L12.Grammar

/- Module Window -/
/-! Verification on the official alphabet. On malformed words the suggested
pairs of cuts can be completely arbitrary. -/
namespace L12.Window
open OMA.S_intermediate_vpl_l12_ac0
open OMA.S_intermediate_vpl_l12_ac0.Sym (a c b1 b2)
abbrev Rel := Nat → Nat → Prop
def residual (w : List Sym) (i j : Nat) : List Sym := (w.take (w.length - i)).drop j

def Step (w : List Sym) (G : Rel) (i j : Nat) : Prop :=
  i + j = w.length ∨
  (w[j]? = some a ∧
    ( (i+j+2 ≤ w.length ∧ w[w.length-i-1]? = some b1 ∧ G (i+1) (j+1)) ∨
      (i+j+3 ≤ w.length ∧ w[j+1]? = some c ∧ w[w.length-i-1]? = some b2 ∧ G (i+1) (j+2))))

def Verify (w : List Sym) (G : Rel) : Prop :=
  G 0 0 ∧ ∀ (i j : Fin (w.length + 1)), i.val+j.val ≤ w.length →
    G i.val j.val → Step w G i.val j.val

theorem left (w : List Sym) {i j : Nat} {s : Sym}
    (h : i+j < w.length) (he : w[j]? = some s) :
    residual w i j = s :: residual w i (j+1) := by
  have hj : j < (w.take (w.length - i)).length := by simp; omega
  rw [List.getElem?_eq_getElem (by omega : j < w.length)] at he
  unfold residual
  rw [List.drop_eq_getElem_cons hj, List.getElem_take, Option.some.inj he]

theorem right (w : List Sym) {i j : Nat} {s : Sym}
    (h : i+j < w.length) (he : w[w.length-i-1]? = some s) :
    residual w i j = residual w (i+1) j ++ [s] := by
  have hj : j ≤ (w.take (w.length - (i+1))).length := by simp; omega
  rw [show w.length-i-1 = w.length-(i+1) by omega] at he
  unfold residual
  conv => lhs; rw [show w.length-i = w.length-(i+1)+1 by omega, List.take_add_one, he,
                    List.drop_append_of_le_length hj]
  rfl

theorem sound_from (w : List Sym) (G : Rel) (ok : Verify w G)
    (fuel : Nat) (i j : Nat) (hb : i+j ≤ w.length)
    (hf : w.length ≤ i+j+fuel) (g : G i j) : InL12 (residual w i j) := by
  induction fuel generalizing i j with
  | zero =>
    rw [residual, List.drop_eq_nil_of_le (by simp; omega)]
    exact .empty
  | succ fuel ih =>
    have step := ok.2 ⟨i, by omega⟩ ⟨j, by omega⟩ hb g
    change Step w G i j at step
    rcases step with done | ⟨ha, (⟨h,hr,next⟩ | ⟨h,hc,hr,next⟩)⟩
    · rw [residual, List.drop_eq_nil_of_le (by simp; omega)]
      exact .empty
    · rw [left w (by omega) ha, right w (by omega) hr]
      exact .step1 (ih _ _ (by omega) (by omega) next)
    · rw [left w (by omega) ha, left w (by omega) hc, right w (by omega) hr]
      exact .step2 (ih _ _ (by omega) (by omega) next)

theorem sound {w : List Sym} {G : Rel} (ok : Verify w G) : InL12 w := by
  simpa [residual] using sound_from w G ok w.length 0 0 (by omega) (by omega) ok.1

def letter : Grammar.Letter → Sym
  | .a => a
  | .c => c
  | .b1 => b1
  | .b2 => b2

def spell (xs : List Bool) := (Grammar.assemble xs).map letter

theorem generated_iff (w : List Sym) : InL12 w ↔ ∃ xs, w = spell xs := by
  constructor
  · intro hw
    induction hw with
    | empty => exact ⟨[], rfl⟩
    | step1 _ ih =>
      obtain ⟨xs, rfl⟩ := ih
      exact ⟨false :: xs, by simp [spell, Grammar.wrap_one, letter]⟩
    | step2 _ ih =>
      obtain ⟨xs, rfl⟩ := ih
      exact ⟨true :: xs, by simp [spell, Grammar.wrap_two, letter]⟩
  · rintro ⟨xs,rfl⟩
    induction xs with
    | nil => exact .empty
    | cons b xs ih =>
      cases b
      · simpa [spell, Grammar.wrap_one, letter] using InL12.step1 ih
      · simpa [spell, Grammar.wrap_two, letter] using InL12.step2 ih

def Matches (xs : List Bool) (G : Rel) : Prop :=
  ∀ i j, i+j ≤ (spell xs).length →
    (G i j ↔ i ≤ xs.length ∧ j = Grammar.cut xs i)

theorem split_spell (p t : List Bool) :
    spell (p ++ t) =
      (Grammar.encoded p).map letter ++ spell t ++ ((p.map Grammar.right).reverse.map letter) := by
  simp [spell, Grammar.assemble, Grammar.encoded, List.flatMap_append, List.append_assoc]

theorem at_front (p t u : List Sym) (b : Sym) :
    (p ++ (b :: t) ++ u)[p.length]? = some b := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem at_back (p t u : List Sym) (b : Sym) :
    (p ++ (t ++ [b]) ++ u)[(p ++ (t ++ [b]) ++ u).length - u.length - 1]? = some b := by
  rw [show (p ++ (t ++ [b]) ++ u).length - u.length - 1 =
        (p ++ t).length by simp; omega]
  rw [← List.append_assoc p t [b]]
  exact at_front (p ++ t) [] u b

theorem one (p t u : List Sym) (G : Rel) (g : G (u.length+1) (p.length+1)) :
    Step (p ++ (a :: t ++ [b1]) ++ u) G u.length p.length :=
  Or.inr ⟨at_front p (t ++ [b1]) u a, Or.inl ⟨by simp; omega, at_back p (a::t) u b1, g⟩⟩

theorem two (p t u : List Sym) (G : Rel) (g : G (u.length+1) (p.length+2)) :
    Step (p ++ (a :: c :: t ++ [b2]) ++ u) G u.length p.length := by
  refine Or.inr ⟨at_front p (c :: t ++ [b2]) u a,
    Or.inr ⟨by simp; omega, ?_, at_back p (a::c::t) u b2, g⟩⟩
  simp [List.append_assoc]

theorem cut_step (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    Grammar.cut xs (i+1) =
    Grammar.cut xs i + (Grammar.block xs[i]).length := by
  rw [Grammar.cut, Grammar.extend_encoded xs i hi, List.length_append]
  rfl

theorem complete {xs : List Bool} {G : Rel} (h : Matches xs G) : Verify (spell xs) G := by
  refine ⟨(h 0 0 (by omega)).mpr ⟨Nat.zero_le _, by simp [Grammar.cut, Grammar.encoded]⟩, ?_⟩
  rintro ⟨i, _⟩ ⟨j, _⟩ hb g
  obtain ⟨hi, hj⟩ := (h i j hb).mp g
  change Step _ _ i j
  subst j
  by_cases he : i = xs.length
  · subst i
    left
    simp [Grammar.cut, spell, Grammar.assemble, Nat.add_comm]
  have lt : i < xs.length := by omega
  let p := (Grammar.encoded (xs.take i)).map letter
  let u := ((xs.take i).map Grammar.right).reverse.map letter
  have lp : p.length = Grammar.cut xs i := by simp [p, Grammar.cut]
  have lu : u.length = i := by simp [u, Nat.min_eq_left hi]
  have disp : spell xs = p ++ spell (xs[i] :: xs.drop (i+1)) ++ u := by
    have e := split_spell (xs.take i) (xs.drop i)
    rw [List.take_append_drop, List.drop_eq_getElem_cons lt] at e
    exact e
  have next (hj : i+1+Grammar.cut xs (i+1) ≤ (spell xs).length) :
      G (i+1) (Grammar.cut xs (i+1)) := (h _ _ hj).mpr ⟨lt,rfl⟩
  rw [cut_step xs i lt] at next
  rw [disp] at next ⊢
  cases hx : xs[i] with
  | false =>
    simp only [hx, spell, Grammar.wrap_one, List.map_append, List.map_cons,
      List.map_nil, letter, Grammar.block, List.length_cons, List.length_nil] at next ⊢
    rw [← lp, ← lu] at next ⊢
    exact one p _ u G (next (by simp; omega))
  | true =>
    simp only [hx, spell, Grammar.wrap_two, List.map_append, List.map_cons,
      List.map_nil, letter, Grammar.block, List.length_cons, List.length_nil] at next ⊢
    rw [← lp, ← lu] at next ⊢
    exact two p _ u G (next (by simp; omega))

end L12.Window

/- Module Branch -/
/-!
# A finite trie comparison for the two-tape descent

The entries of `rows` are the logical suffixes of one oriented ambient tape.
The reference and the marked tape use this same list on a true input.
Repeated rows count separately. The statements below actually allow any
finite list of rows. A tested interval need only begin some row.

The interface `Estimate` supplies counts in hundredths with at most three
percent error. `Width` supplies physical lengths for words of logical tokens.
Neither interface presupposes a comparison procedure between the two tapes.
The parameter `B` in the descent theorem can be any positive integer.
-/

namespace L12.Branch

variable {α : Type}

def Begins (w p : List α) : Prop := w.take p.length = p

theorem begins_iff {w p : List α} : Begins w p ↔ ∃ t, w = p ++ t := by
  constructor
  · intro h
    refine ⟨w.drop p.length, ?_⟩
    have e := List.take_append_drop p.length w
    rw [show w.take p.length = p from h] at e
    exact e.symm
  · rintro ⟨t, rfl⟩
    unfold Begins
    rw [List.take_append_of_le_length (Nat.le_refl _)]
    simp

theorem Begins.trans {w q p : List α} (h : Begins w q) (g : Begins q p) :
    Begins w p := by
  obtain ⟨s, rfl⟩ := begins_iff.mp h
  obtain ⟨t, rfl⟩ := begins_iff.mp g
  exact begins_iff.mpr ⟨t ++ s, List.append_assoc ..⟩

theorem Begins.shorter {w p q : List α} (hp : Begins w p) (hq : Begins w q)
    (h : p.length ≤ q.length) : Begins q p := by
  unfold Begins at *
  calc
    q.take p.length = (w.take q.length).take p.length := by rw [hq]
    _ = p := by rw [List.take_take, Nat.min_eq_left h, hp]

/-- The edge out of the vertex for p, labelled a, is inside the interval w. -/
def Edge (w p : List α) (a : α) : Prop := Begins w (p ++ [a])

theorem Edge.parent {w p : List α} {a : α} (h : Edge w p a) : Begins w p :=
  Begins.trans h (begins_iff.mpr ⟨[a], rfl⟩)

theorem Edge.unique {w p : List α} {a b : α} (h : Edge w p a)
    (g : Edge w p b) : a = b := by
  unfold Edge Begins at h g
  have e : p ++ [a] = p ++ [b] := by
    rw [← h]
    simpa using g
  exact (List.cons.inj (List.append_cancel_left e)).1

theorem edge_order {w p q : List α} {a b : α} (h : Edge w p a) (g : Edge w q b) :
    Begins q (p ++ [a]) ∨ Begins p (q ++ [b]) ∨ (p = q ∧ a = b) := by
  by_cases hp : p.length < q.length
  · exact Or.inl (Begins.shorter h g.parent (by simp; omega))
  by_cases hq : q.length < p.length
  · exact Or.inr (Or.inl (Begins.shorter g h.parent (by simp; omega)))
  have e : p = q := by
    have a₁ := h.parent
    have a₂ := g.parent
    unfold Begins at a₁ a₂
    rw [show p.length = q.length by omega] at a₁
    exact a₁.symm.trans a₂
  subst q
  exact Or.inr (Or.inr ⟨rfl, h.unique g⟩)

variable [DecidableEq α]

/-- Each row contributes one if it begins with the given word. -/
def mass : List (List α) → List α → Nat
  | [], _ => 0
  | w :: ws, p => mass ws p + (if w.take p.length = p then 1 else 0)

theorem mass_mono (rows : List (List α)) {p q : List α} (h : Begins q p) :
    mass rows q ≤ mass rows p := by
  induction rows with
  | nil => simp [mass]
  | cons w ws ih =>
    simp only [mass]
    by_cases hq : w.take q.length = q
    · have hp : w.take p.length = p := Begins.trans hq h
      simp [hq, hp, ih]
    · simp [hq]; omega

theorem mass_fork (rows : List (List α)) (p : List α) {a b : α} (h : a ≠ b) :
    mass rows (p ++ [a]) + mass rows (p ++ [b]) ≤ mass rows p := by
  induction rows with
  | nil => simp [mass]
  | cons w ws ih =>
    have ha : Edge w p a → Begins w p := Edge.parent
    have hb : Edge w p b → Begins w p := Edge.parent
    have dis : Edge w p a → Edge w p b → False := fun u v => h (u.unique v)
    unfold Edge Begins at ha hb dis
    simp only [mass]
    by_cases h₁ : w.take (p ++ [a]).length = p ++ [a]
    · simp only [h₁, ha h₁, if_true, if_neg (dis h₁)]
      omega
    by_cases h₂ : w.take (p ++ [b]).length = p ++ [b]
    · simp only [h₁, h₂, hb h₂, if_true, if_false]
      omega
    · simp only [h₁, h₂, if_false]
      omega

theorem mass_pos {rows : List (List α)} {w p : List α} (hw : w ∈ rows)
    (hp : Begins w p) : 0 < mass rows p := by
  induction rows with
  | nil => simp at hw
  | cons u us ih =>
    simp only [mass]
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold Begins at hp
      simp [hp]
    · have := ih hw
      omega

theorem mass_bound (rows : List (List α)) (p : List α) : mass rows p ≤ rows.length := by
  induction rows with
  | nil => simp [mass]
  | cons w ws ih =>
    simp only [mass, List.length_cons]
    split <;> omega

/-- A geometric threshold grid measured in hundredths. -/
def grid : Nat → Nat
  | 0 => 100
  | i + 1 => grid i + grid i / 10

theorem grid_min (i : Nat) : 100 ≤ grid i := by
  induction i with
  | zero => simp [grid]
  | succ i ih => rw [grid]; omega

theorem grid_grows (i : Nat) : 21 * grid i ≤ 20 * grid (i+1) := by
  have := grid_min i
  rw [grid]
  omega

theorem grid_cover (n : Nat) (hn : 100 ≤ n) :
    ∃ i, n ≤ grid i ∧ 10 * grid i ≤ 11 * n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 100 ≤ n
    · obtain ⟨i, hi, hj⟩ := ih h
      by_cases he : n = grid i
      · exact ⟨i+1, by rw [grid]; omega, by rw [grid]; omega⟩
      · exact ⟨i, by omega, by omega⟩
    · exact ⟨0, by rw [grid]; omega, by rw [grid]; omega⟩

theorem grid_progress (i j : Nat) :
    (20 + j) * grid i ≤ 20 * grid (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := grid_grows (i+j)
    have ha : 20 * grid i ≤ (20+j) * grid i := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_succ, Nat.succ_mul, Nat.add_succ]
    change (20+j)*grid i + grid i ≤ 20*grid (i+j+1)
    omega

theorem grid_power (r : Nat) : 100 * 2^r ≤ grid (20*r) := by
  induction r with
  | zero => simp [grid]
  | succ r ih =>
    have := grid_progress (20*r) 20
    rw [Nat.mul_succ, Nat.pow_succ]
    omega

theorem grid_range {i r n : Nat} (hn : n ≤ 2^r) (hi : grid i ≤ 77 * n) :
    i < 20*r := by
  by_cases he : 20*r ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    have a := grid_progress (20*r) j
    have b := grid_power r
    have c : 20 * grid (20*r) ≤ (20+j) * grid (20*r) := Nat.mul_le_mul_right _ (by omega)
    have hp : 0 < 2^r := Nat.two_pow_pos _
    omega
  · omega

/-- Two estimates of the same true mass need not have correlated errors. -/
structure Estimate (rows : List (List α)) where
  value : List α → Nat
  low : ∀ p, 97 * mass rows p ≤ value p
  high : ∀ p, value p ≤ 103 * mass rows p

variable {rows : List (List α)}

def Trigger (u : Estimate rows) (k : Nat) (p : List α) (a : α) : Prop :=
  115*k ≤ 100*u.value p ∧ 100*u.value (p ++ [a]) ≤ 85*k

def Partner (u : Estimate rows) (k : Nat) (p : List α) (a : α) : Prop :=
  106*k ≤ 100*u.value p ∧ 100*u.value (p ++ [a]) ≤ 94*k

/-- At least 1/20 of occurrences fail to continue with the displayed token. -/
def Diverges (rows : List (List α)) (p : List α) (a : α) : Prop :=
  20 * mass rows (p ++ [a]) ≤ 19 * mass rows p

variable {k : Nat} {w x y p q : List α} {a b : α} {u v : Estimate rows}

theorem Trigger.partner (h : Trigger u k p a) (v : Estimate rows) :
    Partner v k p a := by
  obtain ⟨h₁, h₂⟩ := h
  have := u.high p
  have := u.low (p ++ [a])
  have := v.low p
  have := v.high (p ++ [a])
  constructor <;> omega

theorem Partner.crosses (h : Partner u k p a) (hk : 0 < k) :
    100 * mass rows (p ++ [a]) < k ∧ k < 100 * mass rows p := by
  obtain ⟨h₁, h₂⟩ := h
  have := u.high p
  have := u.low (p ++ [a])
  constructor <;> omega

theorem Partner.diverges (h : Partner u k p a) :
    Diverges rows p a := by
  obtain ⟨h₁, h₂⟩ := h
  have := u.high p
  have := u.low (p ++ [a])
  unfold Diverges
  omega

theorem Partner.unique (h : Partner u k p a) (g : Partner v k q b)
    (hk : 0 < k) (ep : Edge w p a) (eq : Edge w q b) : p = q ∧ a = b := by
  obtain ⟨a₁, a₂⟩ := h.crosses hk
  obtain ⟨b₁, b₂⟩ := g.crosses hk
  rcases edge_order ep eq with e | e | e
  · have := mass_mono rows e
    omega
  · have := mass_mono rows e
    omega
  · exact e

/-- Equal intervals always find their own edge, and no different partner. -/
theorem aligned (hk : 0 < k) (ep : Edge w p a) (h : Trigger u k p a)
    (v : Estimate rows) :
    Partner v k p a ∧ ∀ q b, Edge w q b → Partner v k q b → p = q ∧ a = b := by
  exact ⟨h.partner v, fun _ _ eq g => (h.partner u).unique g hk ep eq⟩

/-- Radii r satisfying #rows ≤ 2^r need only the first 20r grid values. -/
theorem light_trigger {r : Nat} (u : Estimate rows) (hr : rows.length ≤ 2^r)
    (hm : 2 ≤ mass rows p) (hl : 2 * mass rows (p ++ [a]) ≤ mass rows p) :
    ∃ i, i < 20*r ∧ Trigger u (grid i) p a := by
  obtain ⟨i, hi, hj⟩ := grid_cover (70 * mass rows p) (by omega)
  have hn := mass_bound rows p
  have hlu := u.low p
  have hhu := u.high (p ++ [a])
  exact ⟨i, grid_range (Nat.le_trans hn hr) (by omega), by constructor <;> omega⟩

/-- At the first discrepancy, the other path either yields a different
letter, or its partner has already continued strictly past the fork. -/
theorem later_partner {c : α} (hc : a ≠ c) (e : Edge y p c) (g : Edge y q a)
    (hk : 0 < k) (h : Trigger u k p a) (t : Partner v k q a) :
    Begins q (p ++ [c]) := by
  rcases edge_order e g with he | he | he
  · exact he
  · have := mass_mono rows he
    have := ((h.partner u).crosses hk).2
    have := (t.crosses hk).1
    omega
  · exact False.elim (hc he.2.symm)

omit [DecidableEq α] in
theorem first_split (n : Nat) (hx : n ≤ x.length) (hy : n ≤ y.length)
    (hne : x.take n ≠ y.take n) :
    ∃ p a b, p.length < n ∧ Edge x p a ∧ Edge y p b ∧ a ≠ b := by
  induction n generalizing x y with
  | zero => simp at hne
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons s x =>
      cases y with
      | nil => simp at hy
      | cons t y =>
        by_cases he : s = t
        · subst t
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hx hy
          simp only [List.take_succ_cons, ne_eq, List.cons.injEq, true_and] at hne
          obtain ⟨q, a, b, hq, ha, hb, h⟩ := ih hx hy hne
          refine ⟨s :: q, a, b, by simpa, ?_, ?_, h⟩
          · simpa [Edge, Begins, List.take_succ_cons] using ha
          · simpa [Edge, Begins, List.take_succ_cons] using hb
        · exact ⟨[], s, t, by simp, by simp [Edge, Begins], by simp [Edge, Begins], he⟩

/-- The raw representation and its physical encoding both satisfy these bounds. -/
structure Width (α : Type) where
  size : List α → Nat
  lo : ∀ w, w.length ≤ size w
  hi : ∀ w, size w ≤ 2 * w.length

def Comparable (s t : Width α) (p q : List α) : Prop :=
  s.size p ≤ 2 * t.size q ∧ t.size q ≤ 2 * s.size p

omit [DecidableEq α] in
theorem comparable_same (s t : Width α) (p : List α) : Comparable s t p p := by
  have := s.lo p
  have := t.lo p
  have := s.hi p
  have := t.hi p
  constructor <;> omega

/-- In traversal order, after reversal the shorter word is a proper suffix
of the longer word. Both physical lengths decrease by a factor of 16B. -/
def Descent (s t : Width α) (B : Nat) (x y p q : List α) : Prop :=
  (∃ z, 0 < z.length ∧ q.reverse = z ++ p.reverse) ∧
  0 < p.length ∧ 0 < q.length ∧
  16*B*s.size p ≤ s.size x ∧ 16*B*t.size q ≤ t.size y

omit [DecidableEq α] in
theorem physical_descent {s t : Width α} {d B : Nat}
    (hp : p.length < 4*d) (he : Begins q (p ++ [a]))
    (hc : Comparable s t p q)
    (hx : 256*(B*d) ≤ x.length) (hy : 256*(B*d) ≤ y.length) :
    Descent s t B x y p q := by
  obtain ⟨z, hz⟩ := begins_iff.mp he
  rw [List.append_assoc] at hz
  have hq : 0 < q.length := by rw [hz]; simp only [List.length_append, List.length_cons]; omega
  obtain ⟨_, hcq⟩ := hc
  have h₁ := s.hi p
  have h₂ := t.lo q
  have h₃ := s.lo x
  have h₄ := t.lo y
  have hs : s.size p ≤ 16*d := by omega
  have ht : t.size q ≤ 16*d := by omega
  have mul (c : Nat) (h : c ≤ 16*d) : 16*B*c ≤ 256*(B*d) := by
    calc
      16*B*c ≤ 16*B*(16*d) := Nat.mul_le_mul_left _ h
      _ = 16*16*(B*d) := by
        rw [← Nat.mul_assoc (16*B) 16 d, Nat.mul_right_comm 16 B 16, Nat.mul_assoc (16*16)]
      _ = 256*(B*d) := rfl
  refine ⟨⟨([a] ++ z).reverse, by simp, ?_⟩, by omega, hq,
    Nat.le_trans (mul _ hs) (Nat.le_trans hx h₃),
    Nat.le_trans (mul _ ht) (Nat.le_trans hy h₄)⟩
  rw [hz, List.reverse_append]

/-- This predicate specifies a decisive trigger. If no in-interval partner
exists, if the next labels disagree, or if the widths are incompatible, the
comparison rejects immediately. Otherwise every passing partner yields the
claimed strictly nested pair. -/
def Witness (u v : Estimate rows) (s t : Width α) (r B : Nat)
    (x y : List α) : Prop :=
  ∃ i p a, i < 20*r ∧ Edge x p a ∧ Trigger u (grid i) p a ∧
    Diverges rows p a ∧
    ∀ q b, Edge y q b → Partner v (grid i) q b →
      Diverges rows q b ∧ (a = b → Comparable s t p q → Descent s t B x y p q)

theorem from_light {r B d : Nat} (u v : Estimate rows) (s t : Width α)
    (hr : rows.length ≤ 2^r)
    (hx : 256*(B*d) ≤ x.length) (hy : 256*(B*d) ≤ y.length)
    (hp : p.length < 4*d) (ha : Edge x p a) (hb : Edge y p b) (hne : a ≠ b)
    (hm : 2 ≤ mass rows p) (hl : 2 * mass rows (p ++ [a]) ≤ mass rows p) :
    Witness u v s t r B x y := by
  obtain ⟨i, hi, h⟩ := light_trigger u hr hm hl
  refine ⟨i, p, a, hi, ha, h, (h.partner u).diverges, ?_⟩
  intro q c he hq
  refine ⟨hq.diverges, ?_⟩
  intro hac hc
  subst c
  have hk : 0 < grid i := Nat.lt_of_lt_of_le (by decide) (grid_min i)
  exact physical_descent hp (later_partner hne hb he hk h hq) hc hx hy

def Covered (rows : List (List α)) (w : List α) : Prop :=
  ∃ row, row ∈ rows ∧ Begins row w

/-- After the small-length and long-common-prefix tests, one orientation
has a decisive trigger. d is the gap between logical lengths. The first
length on the left of the discrepancy bound is the raw length. -/
theorem decisive_branch {r B d : Nat} (u v : Estimate rows) (s t : Width α)
    (hr : rows.length ≤ 2^r)
    (hx : Covered rows x) (hy : Covered rows y)
    (hB : 0 < B) (hclose : 500*B*d ≤ x.length)
    (hgap : x.length + d = y.length ∨ y.length + d = x.length)
    (hdiff : x.take (4*d) ≠ y.take (4*d)) :
    Witness u v s t r B x y ∨ Witness v u t s r B y x := by
  have hbd : d ≤ B*d := Nat.le_mul_of_pos_left d hB
  rw [Nat.mul_assoc] at hclose
  have lx : 256*(B*d) ≤ x.length := by omega
  have ly : 256*(B*d) ≤ y.length := by omega
  obtain ⟨p, a, b, hp, ha, hb, hab⟩ :=
    first_split (4*d) (x := x) (y := y) (by omega) (by omega) hdiff
  obtain ⟨x', hxx, hxp⟩ := hx
  obtain ⟨y', hyy, hyp⟩ := hy
  have ma := mass_pos hxx (hxp.trans ha)
  have mb := mass_pos hyy (hyp.trans hb)
  have hf := mass_fork rows p hab
  have hm : 2 ≤ mass rows p := by omega
  by_cases hl : 2 * mass rows (p ++ [a]) ≤ mass rows p
  · exact Or.inl (from_light u v s t hr lx ly hp ha hb hab hm hl)
  · exact Or.inr (from_light v u t s hr ly lx hp hb ha (Ne.symm hab) hm (by omega))

/-- Strict nesting in traversal order. -/
def Nested (x y : List α) : Prop :=
  ∃ z, 0 < z.length ∧ (y = z ++ x ∨ x = z ++ y)

/-- The length estimate has error at most 1/(4096B) relative to the true
length. Use the common denominator 512000B so both the estimate bounds
and the 1/(1000B) test are integral. -/
structure LengthEstimate (B v : Nat) where
  value : Nat
  low : 512000 * (B*v) ≤ value + 125*v
  high : value ≤ 512000 * (B*v) + 125*v

variable {B : Nat}

def Within (a : Nat) {v : Nat} (e : LengthEstimate B v) : Prop :=
  512000 * (B*a) ≤ e.value + 512*a ∧ e.value ≤ 512000 * (B*a) + 512*a

theorem within_self {a : Nat} (e : LengthEstimate B a) : Within a e := by
  have := e.low
  have := e.high
  constructor <;> omega

theorem within_gap {a v d : Nat} (hB : 0 < B) (e : LengthEstimate B v)
    (h : Within a e) (hg : a+d = v ∨ v+d = a) : 500*B*d ≤ a := by
  have hd : d ≤ B*d := Nat.le_mul_of_pos_left d hB
  obtain ⟨hl, hu⟩ := h
  have elo := e.low
  have ehi := e.high
  rw [Nat.mul_assoc]
  rcases hg with hg | hg
  · subst v
    rw [Nat.mul_add] at elo
    omega
  · rw [← hg, Nat.mul_add] at hl
    omega

omit [DecidableEq α] in
theorem nested_reversal (hx : Begins w x) (hy : Begins w y) (hne : x ≠ y) :
    Nested x.reverse y.reverse := by
  rcases Nat.le_total x.length y.length with h | h
  · obtain ⟨z, rfl⟩ := begins_iff.mp (hx.shorter hy h)
    have hz : z ≠ [] := by intro e; simp [e] at hne
    exact ⟨z.reverse, by simp [List.length_pos_iff, hz], .inl (List.reverse_append ..)⟩
  · obtain ⟨z, rfl⟩ := begins_iff.mp (hy.shorter hx h)
    have hz : z ≠ [] := by intro e; simp [e] at hne
    exact ⟨z.reverse, by simp [List.length_pos_iff, hz], .inr (List.reverse_append ..)⟩

end L12.Branch

/- Module Blocks -/
/-!
Physical tape tests and their interpretation on grammar words. A reverse
reading reverses the actual cells, so a long token is CB in that direction.
The discrete endpoint after the last cell is a cut on both tapes.
-/

namespace L12.Blocks

open OMA.S_intermediate_vpl_l12_ac0

inductive Side where
  | raw
  | marked
  deriving DecidableEq, Repr

inductive Cell where
  | A
  | B
  | C
  deriving DecidableEq, Repr

open Cell

def orient {α : Type} (r : Bool) (xs : List α) := if r then xs.reverse else xs

def paint (u : Sym) (v : Option Sym) : Cell :=
  if u = .c then C else if v = some .c then B else A

def mark : List Sym → List Cell
  | [] => []
  | u :: t => paint u t.head? :: mark t

def rawCell (u : Sym) : Cell := if u = .b2 then B else A

/-- The raw part has m cells. Out-of-range guesses are truncated. -/
def tape (s : Side) (r : Bool) (m : Nat) (w : List Sym) : List Cell :=
  orient r (match s with
    | .raw => (w.reverse.take m).map rawCell
    | .marked => mark (w.take (w.length - m)))

def width (s : Side) (n m : Nat) : Nat :=
  match s with
  | .raw => min m n
  | .marked => n - m

@[simp] theorem mark_length (w : List Sym) : (mark w).length = w.length := by
  induction w <;> simp_all [mark]

@[simp] theorem tape_length (s : Side) (r : Bool) (m : Nat) (w : List Sym) :
    (tape s r m w).length = width s w.length m := by
  cases s <;> cases r <;> simp [tape, orient, width]

theorem width_le (s : Side) (n m : Nat) : width s n m ≤ n := by
  cases s <;> simp [width]

theorem mark_at (w : List Sym) (i : Nat) (h : i < w.length) :
    (mark w)[i]? = some (paint w[i] w[i+1]?) := by
  induction w generalizing i with
  | nil => simp at h
  | cons v w ih =>
    cases i with
    | zero => simp [mark, List.head?_eq_getElem?]
    | succ i =>
      have hi : i < w.length := by simpa using h
      simp [mark, ih i hi]

/-- The forbidden interior symbol never occurs on the raw tape. -/
def interior (s : Side) (r : Bool) : Cell :=
  match s, r with
  | .marked, true => B
  | _, _ => C

def Cut (s : Side) (r : Bool) (t : List Cell) (i : Nat) : Prop :=
  i ≤ t.length ∧ t[i]? ≠ some (interior s r)

def Legal (s : Side) (r : Bool) (t : List Cell) (i j : Nat) : Prop :=
  i ≤ j ∧ Cut s r t i ∧ Cut s r t j

def slice {α : Type} (t : List α) (i j : Nat) := (t.take j).drop i

/-- Literal equality of the two physical substrings, independent of alignment. -/
def Equal (t : List Cell) (i j k l : Nat) : Prop := slice t i j = slice t k l

def Occurs (s : Side) (r : Bool) (t : List Cell) (i j k l : Nat) : Prop :=
  Legal s r t i j ∧ Legal s r t k l ∧ Equal t i j k l

/-- The reference must have a next token. The copy may end at the last cut. -/
def Diverges (s : Side) (r : Bool) (t : List Cell) (i j k l : Nat) : Prop :=
  Occurs s r t i j k l ∧ j < t.length ∧ t[j]? ≠ t[l]?

section Tests

variable {n : Nat}

private theorem at_mark (m i : Nat) (c : Cell) :
    Test n 2 (fun w => (tape .marked false m (List.ofFn w))[i]? = some c) := by
  by_cases hi : i < n - m
  · let u (w : Fin n → Sym) := (List.ofFn w).take (n-m)
    have bound (w) : i < (u w).length := by simp [u]; omega
    have first : Test n 0 (fun w => (u w)[i]'(bound w) = Sym.c) := by
      apply (Test.read i .c).congr
      intro w
      have e := List.getElem?_eq_getElem (bound w)
      simp only [u, List.getElem?_take, if_pos hi] at e
      simp only [u, e, Option.some.injEq]
    have next : Test n 0 (fun w => (u w)[i+1]? = some Sym.c) := by
      by_cases hj : i+1 < n-m
      · simpa only [u, List.getElem?_take, if_pos hj] using (Test.read (n := n) (i+1) .c)
      · simpa [u, List.getElem?_take, hj] using (Test.fixed (n := n) False)
    have e (w : Fin n → Sym) :
        (tape .marked false m (List.ofFn w))[i]? =
          some (paint ((u w)[i]'(bound w)) (u w)[i+1]?) := by
      simpa [tape, orient, u] using mark_at (u w) i (bound w)
    cases c with
    | A =>
      apply (first.neg.and next.neg).congr
      intro w
      simp only [e, Option.some.injEq, paint]
      by_cases hu : (u w)[i]'(bound w) = Sym.c <;>
        by_cases hv : (u w)[i+1]? = some Sym.c <;> simp [hu, hv]
    | B =>
      apply (first.neg.and (next.lift (by decide))).congr
      intro w
      simp only [e, Option.some.injEq, paint]
      by_cases hu : (u w)[i]'(bound w) = Sym.c <;>
        by_cases hv : (u w)[i+1]? = some Sym.c <;> simp [hu, hv]
    | C =>
      apply (first.lift (by decide)).congr
      intro w
      simp only [e, Option.some.injEq, paint]
      by_cases hu : (u w)[i]'(bound w) = Sym.c <;>
        by_cases hv : (u w)[i+1]? = some Sym.c <;> simp [hu, hv]
  · apply ((Test.fixed False).lift (by decide)).congr
    intro w
    simp only [List.getElem?_eq_none (show (tape .marked false m (List.ofFn w)).length ≤ i by simp [width]; omega)]
    simp

private theorem at_raw (m i : Nat) (c : Cell) :
    Test n 2 (fun w => (tape .raw false m (List.ofFn w))[i]? = some c) := by
  by_cases hi : i < min m n
  · have h : i < n := by omega
    have e (w : Fin n → Sym) :
        (tape .raw false m (List.ofFn w))[i]? =
          ((List.ofFn w)[n-1-i]?).map rawCell := by
      have hw : i < (List.ofFn w).length := by simpa using h
      change ((List.ofFn w).reverse.take m |>.map rawCell)[i]? = _
      rw [List.getElem?_map, List.getElem?_take, if_pos (show i < m by omega),
        List.getElem?_reverse hw, List.length_ofFn]
    have cell (w : Fin n → Sym) : ∃ u, (List.ofFn w)[n-1-i]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    cases c with
    | A =>
      apply ((Test.read (n-1-i) .b2).neg.lift (by decide)).congr
      intro w
      obtain ⟨u, ha⟩ := cell w
      cases u <;> simp [e, ha, rawCell]
    | B =>
      apply ((Test.read (n-1-i) .b2).lift (by decide)).congr
      intro w
      obtain ⟨u, ha⟩ := cell w
      cases u <;> simp [e, ha, rawCell]
    | C =>
      apply ((Test.fixed False).lift (by decide)).congr
      intro w
      obtain ⟨u, ha⟩ := cell w
      cases u <;> simp [e, ha, rawCell]
  · apply ((Test.fixed False).lift (by decide)).congr
    intro w
    rw [List.getElem?_eq_none (by simp [width]; omega)]
    simp

theorem test_cell (s : Side) (r : Bool) (m i : Nat) (c : Cell) :
    Test n 2 (fun w => (tape s r m (List.ofFn w))[i]? = some c) := by
  have fwd (j : Nat) :
      Test n 2 (fun w => (tape s false m (List.ofFn w))[j]? = some c) := by
    cases s
    · exact at_raw m j c
    · exact at_mark m j c
  cases r
  · exact fwd i
  by_cases hi : i < width s n m
  · apply (fwd (width s n m - 1 - i)).congr
    intro w
    have h : i < (tape s false m (List.ofFn w)).length := by simpa using hi
    change _ ↔ ((tape s false m (List.ofFn w)).reverse)[i]? = some c
    rw [List.getElem?_reverse h, tape_length, List.length_ofFn]
  · apply ((Test.fixed False).lift (by decide)).congr
    intro w
    rw [List.getElem?_eq_none (by simp; omega)]
    simp

theorem test_cut (s : Side) (r : Bool) (m i : Nat) :
    Test n 4 (fun w => Cut s r (tape s r m (List.ofFn w)) i) := by
  simp only [Cut, tape_length, List.length_ofFn]
  exact ((Test.fixed _).lift (by decide : 0 ≤ 3)).and (test_cell s r m i _).neg

theorem test_legal (s : Side) (r : Bool) (m i j : Nat) :
    Test n 6 (fun w => Legal s r (tape s r m (List.ofFn w)) i j) :=
  ((Test.fixed _).lift (by decide : 0 ≤ 5)).and
    ((test_cut s r m i).and (test_cut s r m j))

private theorem test_opt (s : Side) (r : Bool) (m i : Nat) (c : Option Cell) :
    Test n 2 (fun w => (tape s r m (List.ofFn w))[i]? = c) := by
  cases c with
  | some c => exact test_cell s r m i c
  | none =>
    simp only [List.getElem?_eq_none_iff, tape_length, List.length_ofFn]
    exact (Test.fixed _).lift (by decide)

private theorem test_same {f g : (Fin n → Sym) → Option Cell}
    (hf : ∀ c, Test n 2 (fun w => f w = c))
    (hg : ∀ c, Test n 2 (fun w => g w = c)) :
    Test n 5 (fun w => f w = g w) := by
  have both (c) := (hf c).and (hg c)
  apply (((both none).or (both (some A))).or
    ((both (some B)).or (both (some C)))).congr
  intro w
  constructor
  · rintro ((⟨h,t⟩ | ⟨h,t⟩) | (⟨h,t⟩ | ⟨h,t⟩)) <;> exact h.trans t.symm
  · intro he
    rw [he]
    cases g w with
    | none => simp
    | some c => cases c <;> simp

private theorem test_slice_cell (s : Side) (r : Bool) (m i j k : Nat) (c : Option Cell) :
    Test n 2 (fun w => (slice (tape s r m (List.ofFn w)) i j)[k]? = c) := by
  simp only [slice, List.getElem?_drop, List.getElem?_take]
  by_cases h : i + k < j
  · simp only [if_pos h]
    exact test_opt s r m (i+k) c
  · simp only [if_neg h]
    exact (Test.fixed _).lift (by decide)

theorem test_equal (s : Side) (r : Bool) (m i j k l : Nat) :
    Test n 6 (fun w => Equal (tape s r m (List.ofFn w)) i j k l) := by
  let t (w : Fin n → Sym) := tape s r m (List.ofFn w)
  have ht : Test n 6 (fun w => ∀ a : Fin (n+1),
      (slice (t w) i j)[a.val]? = (slice (t w) k l)[a.val]?) := by
    apply Test.all
    intro a
    exact test_same (test_slice_cell s r m i j a.val) (test_slice_cell s r m k l a.val)
  apply ht.congr
  intro w
  change (∀ a : Fin (n+1), (slice (t w) i j)[a.val]? = (slice (t w) k l)[a.val]?) ↔
    slice (t w) i j = slice (t w) k l
  constructor
  · intro h
    apply List.ext_getElem?
    intro a
    by_cases ha : a < n+1
    · exact h ⟨a,ha⟩
    have hw : (t w).length ≤ n := by simpa [t] using width_le s n m
    have bound (u v : Nat) : (slice (t w) u v).length ≤ a := by
      simp only [slice, List.length_drop, List.length_take]
      omega
    rw [List.getElem?_eq_none (bound i j), List.getElem?_eq_none (bound k l)]
  · intro h a
    rw [h]

theorem test_occurs (s : Side) (r : Bool) (m i j k l : Nat) :
    Test n 8 (fun w => Occurs s r (tape s r m (List.ofFn w)) i j k l) :=
  ((test_legal s r m i j).lift (by decide : 6 ≤ 7)).and
    ((test_legal s r m k l).and (test_equal s r m i j k l))

theorem test_diverges (s : Side) (r : Bool) (m i j k l : Nat) :
    Test n 9 (fun w => Diverges s r (tape s r m (List.ofFn w)) i j k l) := by
  simp only [Diverges, tape_length, List.length_ofFn]
  have eq := test_same (test_opt (n := n) s r m j) (test_opt s r m l)
  exact (test_occurs s r m i j k l).and
    ((((Test.fixed _).lift (by decide : 0 ≤ 6)).and eq.neg).lift (by decide))

end Tests

/-! ## Matching inputs -/

def token (s : Side) (r : Bool) : Bool → List Cell
  | false => [A]
  | true => match s with
    | .raw => [B]
    | .marked => if r then [C,B] else [B,C]

def lead (s : Side) (r : Bool) : Bool → Cell
  | false => A
  | true => match s, r with
    | .marked, true => C
    | _, _ => B

def code (s : Side) (r : Bool) (xs : List Bool) := xs.flatMap (token s r)

def pos (s : Side) (r : Bool) (xs : List Bool) (a : Nat) :=
  (code s r (xs.take a)).length

theorem code_append (s : Side) (r : Bool) (xs ys : List Bool) :
    code s r (xs ++ ys) = code s r xs ++ code s r ys := by
  simp [code]

theorem code_reverse (s : Side) (xs : List Bool) :
    code s true xs.reverse = (code s false xs).reverse := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, code_append, ih]
    cases s <;> cases b <;> simp [code, token]

private theorem mark_encoded (xs : List Bool) :
    mark ((Grammar.encoded xs).map Window.letter) = code .marked false xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hn : ((Grammar.encoded xs).map Window.letter).head? ≠ some Sym.c := by
      cases xs with
      | nil => simp [Grammar.encoded]
      | cons q ys => cases q <;> simp [Grammar.encoded, Grammar.block, Window.letter]
    cases b
    · change paint .a ((Grammar.encoded xs).map Window.letter).head? ::
        mark ((Grammar.encoded xs).map Window.letter) = A :: code .marked false xs
      rw [paint, if_neg (by decide), if_neg hn, ih]
    · change B :: C :: mark ((Grammar.encoded xs).map Window.letter) =
        B :: C :: code .marked false xs
      rw [ih]

theorem raw_spell (xs : List Bool) :
    tape .raw false xs.length (Window.spell xs) = code .raw false xs := by
  have aux : ((xs.map Grammar.right).map Window.letter).map rawCell = code .raw false xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      cases b <;> simp only [List.map_cons, ih] <;> rfl
  change ((Window.spell xs).reverse.take xs.length).map rawCell = _
  rw [Window.spell, Grammar.assemble, List.map_append, List.reverse_append,
    ← List.map_reverse, List.reverse_reverse,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  exact aux

theorem marked_spell (xs : List Bool) :
    tape .marked false xs.length (Window.spell xs) = code .marked false xs := by
  change mark ((Window.spell xs).take ((Window.spell xs).length - xs.length)) = _
  rw [Window.spell, Grammar.assemble, List.map_append, List.length_append,
    List.length_map, List.length_map, List.length_reverse, List.length_map,
    Nat.add_sub_cancel, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]
  exact mark_encoded xs

theorem tape_spell (s : Side) (r : Bool) (xs : List Bool) :
    tape s r xs.length (Window.spell xs) = code s r (orient r xs) := by
  have h : tape s false xs.length (Window.spell xs) = code s false xs := by
    cases s
    · exact raw_spell xs
    · exact marked_spell xs
  cases r
  · exact h
  · change (tape s false xs.length (Window.spell xs)).reverse = code s true xs.reverse
    rw [h, code_reverse]

/-- Removing the interior cells and changing B back to true recovers the token list. -/
def decode (t : List Cell) : List Bool :=
  t.flatMap (fun c => match c with
    | A => [false]
    | B => [true]
    | C => [])

@[simp] theorem decode_code (s : Side) (r : Bool) (xs : List Bool) :
    decode (code s r xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change decode (token s r b ++ code s r xs) = _
    unfold decode at *
    rw [List.flatMap_append, ih]
    cases s <;> cases r <;> cases b <;> rfl

theorem decode_spell (s : Side) (r : Bool) (xs : List Bool) :
    decode (tape s r xs.length (Window.spell xs)) = orient r xs := by
  rw [tape_spell, decode_code]

theorem code_eq (s : Side) (r : Bool) (xs ys : List Bool) :
    code s r xs = code s r ys ↔ xs = ys := by
  constructor
  · intro h
    simpa using congrArg decode h
  · intro h
    rw [h]

theorem raw_length (r : Bool) (xs : List Bool) : (code .raw r xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (token .raw r b ++ code .raw r xs).length = _
    rw [List.length_append, ih]
    cases b <;> simp [token, Nat.add_comm]

theorem raw_pos (r : Bool) (xs : List Bool) (i : Nat) (h : i ≤ xs.length) :
    pos .raw r xs i = i := by
  simp [pos, raw_length, List.length_take_of_le h]

theorem marked_length (r : Bool) (xs : List Bool) :
    (code .marked r xs).length = (Grammar.encoded xs).length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (token .marked r b ++ code .marked r xs).length =
      (Grammar.block b ++ Grammar.encoded xs).length
    rw [List.length_append, ih, List.length_append]
    cases b <;> cases r <;> rfl

theorem marked_pos (r : Bool) (xs : List Bool) (i : Nat) :
    pos .marked r xs i = Grammar.cut xs i :=
  marked_length r (xs.take i)


/-! ## Cuts and oriented next-token labels -/

variable (s : Side) (r : Bool) (xs : List Bool)

theorem split_code (i : Nat) :
    code s r xs = code s r (xs.take i) ++ code s r (xs.drop i) := by
  rw [← code_append, List.take_append_drop]

theorem take_code (i : Nat) :
    (code s r xs).take (pos s r xs i) = code s r (xs.take i) := by
  rw [split_code s r xs i, pos]
  simp

theorem drop_code (i : Nat) :
    (code s r xs).drop (pos s r xs i) = code s r (xs.drop i) := by
  rw [split_code s r xs i, pos]
  simp

theorem pos_le (i : Nat) : pos s r xs i ≤ (code s r xs).length := by
  rw [split_code s r xs i, List.length_append]
  exact Nat.le_add_right _ _

theorem pos_next (i : Nat) (h : i < xs.length) :
    pos s r xs (i + 1) = pos s r xs i + (token s r xs[i]).length := by
  simp only [pos, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    code_append, List.length_append]
  simp [code]

theorem pos_lt {i j : Nat} (h : i < j) (hj : j ≤ xs.length) :
    pos s r xs i < pos s r xs j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hi : pos s r xs i ≤ pos s r xs j := by
      by_cases e : i = j
      · subst j
        exact Nat.le_refl _
      · exact Nat.le_of_lt (ih (by omega) (by omega))
    have hj' : j < xs.length := by omega
    rw [pos_next s r xs j hj']
    have ht : 0 < (token s r xs[j]).length := by
      cases xs[j] <;> cases s <;> cases r <;> decide
    omega

theorem pos_le_iff {i j : Nat} (hi : i ≤ xs.length) (hj : j ≤ xs.length) :
    pos s r xs i ≤ pos s r xs j ↔ i ≤ j := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun lt => (Nat.not_lt_of_le h) (pos_lt s r xs lt hi))
  · intro h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst j
      exact Nat.le_refl _
    · exact Nat.le_of_lt (pos_lt s r xs h hj)

private theorem first_code :
    (code s r xs)[0]? = xs[0]?.map (lead s r) := by
  cases xs with
  | nil => rfl
  | cons b t =>
    cases b <;> cases s <;> cases r <;> rfl

theorem next_label (i : Nat) :
    (code s r xs)[pos s r xs i]? = xs[i]?.map (lead s r) := by
  have h := first_code s r (xs.drop i)
  rw [← drop_code s r xs i, List.getElem?_drop, List.getElem?_drop] at h
  exact h

theorem label_eq (a b : Option Bool) :
    a.map (lead s r) = b.map (lead s r) ↔ a = b := by
  cases a with
  | none => cases b <;> simp
  | some u =>
    cases b with
    | none => simp
    | some v => cases u <;> cases v <;> cases s <;> cases r <;> decide

theorem cut_pos (i : Nat) : Cut s r (code s r xs) (pos s r xs i) := by
  refine ⟨pos_le s r xs i, ?_⟩
  rw [next_label]
  cases xs[i]? with
  | none => simp
  | some b => cases b <;> cases s <;> cases r <;> decide

private theorem inside (b : Bool) (t : List Cell) (i : Nat)
    (hi : 0 < i) (hb : i < (token s r b).length) :
    (token s r b ++ t)[i]? = some (interior s r) := by
  cases b <;> cases s <;> cases r <;> simp [token] at hb <;>
    first | omega | (rw [show i = 1 by omega]; rfl)

theorem cut_iff (i : Nat) :
    Cut s r (code s r xs) i ↔ ∃ j, j ≤ xs.length ∧ i = pos s r xs j := by
  constructor
  · intro h
    induction xs generalizing i with
    | nil =>
      have hi : i ≤ 0 := h.1
      exact ⟨0, Nat.le_refl _, Nat.eq_zero_of_le_zero hi⟩
    | cons b ys ih =>
      by_cases hz : i = 0
      · exact ⟨0, Nat.zero_le _, hz⟩
      change Cut s r (token s r b ++ code s r ys) i at h
      obtain ⟨hbound,hcell⟩ := h
      have hlen : (token s r b).length ≤ i :=
        Nat.le_of_not_gt (fun hb => hcell (inside s r b _ i (by omega) hb))
      rw [List.getElem?_append_right hlen] at hcell
      rw [List.length_append] at hbound
      obtain ⟨j,hj,e⟩ := ih (i-(token s r b).length) ⟨by omega,hcell⟩
      refine ⟨j+1, Nat.succ_le_succ hj, ?_⟩
      change i = (token s r b ++ code s r (ys.take j)).length
      rw [List.length_append]
      unfold pos at e
      omega
  · rintro ⟨j, _, rfl⟩
    exact cut_pos s r xs j

/-- Exactly the cuts of the left block string, including its final cut. -/
theorem left_cuts (i : Nat) :
    Cut .marked false (tape .marked false xs.length (Window.spell xs)) i ↔
      ∃ j, j ≤ xs.length ∧ i = Grammar.cut xs j := by
  rw [marked_spell, cut_iff]
  simp only [marked_pos]

theorem raw_cuts (i : Nat) :
    Cut .raw false (tape .raw false xs.length (Window.spell xs)) i ↔
      i ≤ xs.length := by
  rw [raw_spell, cut_iff]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [raw_pos _ _ _ hj]
    exact hj
  · intro hi
    exact ⟨i,hi,(raw_pos _ _ _ hi).symm⟩


/-! ## Occurrence and divergence flags -/

theorem pos_inside {i : Nat} (hi : i ≤ xs.length) :
    pos s r xs i < (code s r xs).length ↔ i < xs.length := by
  constructor
  · intro h
    by_cases e : i = xs.length
    · subst i
      simp [pos] at h
    · omega
  · intro h
    have lt := pos_lt s r xs h (Nat.le_refl _)
    simpa [pos] using lt

theorem legal_pos {i j : Nat} (hij : i ≤ j) (hj : j ≤ xs.length) :
    Legal s r (code s r xs) (pos s r xs i) (pos s r xs j) :=
  ⟨(pos_le_iff s r xs (Nat.le_trans hij hj) hj).mpr hij, cut_pos s r xs i, cut_pos s r xs j⟩

theorem slice_code {i j : Nat} (h : i ≤ j) :
    slice (code s r xs) (pos s r xs i) (pos s r xs j) = code s r (slice xs i j) := by
  have he : pos s r (xs.take j) i = pos s r xs i := by
    simp only [pos, List.take_take, Nat.min_eq_left h]
  rw [slice, take_code, ← he, drop_code]
  rfl

theorem slice_length {α : Type} {ys : List α} {i j : Nat} (hj : j ≤ ys.length) :
    (slice ys i j).length = j - i := by
  simp only [slice, List.length_drop, List.length_take_of_le hj]

theorem occurs_iff {i j k l : Nat} (hij : i ≤ j) (hj : j ≤ xs.length)
    (hkl : k ≤ l) (hl : l ≤ xs.length) :
    Occurs s r (code s r xs)
      (pos s r xs i) (pos s r xs j) (pos s r xs k) (pos s r xs l) ↔
      slice xs i j = slice xs k l := by
  rw [Occurs, and_iff_right (legal_pos s r xs hij hj), and_iff_right (legal_pos s r xs hkl hl),
    Equal, slice_code s r xs hij, slice_code s r xs hkl, code_eq]

theorem diverges_iff {i j k l : Nat} (hij : i ≤ j) (hj : j ≤ xs.length)
    (hkl : k ≤ l) (hl : l ≤ xs.length) :
    Diverges s r (code s r xs)
      (pos s r xs i) (pos s r xs j) (pos s r xs k) (pos s r xs l) ↔
      slice xs i j = slice xs k l ∧ j < xs.length ∧ xs[j]? ≠ xs[l]? := by
  rw [Diverges, occurs_iff s r xs hij hj hkl hl, pos_inside s r xs hj,
    next_label, next_label, ne_eq, label_eq]

/-- One Boolean flag per possible physical start. The copy has exactly the
physical width of the reference. -/
def Flag (s : Side) (r : Bool) (t : List Cell) (a b c : Nat) : Prop :=
  Occurs s r t a b c (c + (b - a))

def DivFlag (s : Side) (r : Bool) (t : List Cell) (a b c : Nat) : Prop :=
  Diverges s r t a b c (c + (b - a))

theorem test_flag {n : Nat} (m a b c : Nat) :
    Test n 8 (fun w => Flag s r (tape s r m (List.ofFn w)) a b c) :=
  test_occurs s r m a b c _

theorem test_divflag {n : Nat} (m a b c : Nat) :
    Test n 9 (fun w => DivFlag s r (tape s r m (List.ofFn w)) a b c) :=
  test_diverges s r m a b c _

private theorem occurrence_end {t : List Cell} {a b c e : Nat}
    (h : Occurs s r t a b c e) : c + (b - a) = e := by
  have heq : slice t a b = slice t c e := h.2.2
  have hl := congrArg List.length heq
  rw [slice_length h.1.2.2.1, slice_length h.2.1.2.2.1] at hl
  have := h.2.1.1
  omega

private theorem begins_iff {i j k : Nat} (hij : i ≤ j)
    (hj : j ≤ xs.length) (hk : k ≤ xs.length) :
    Branch.Begins (xs.drop k) (slice xs i j) ↔
      ∃ l, k ≤ l ∧ l ≤ xs.length ∧ slice xs i j = slice xs k l := by
  rw [Branch.Begins, slice_length hj, List.take_drop]
  constructor
  · intro eq
    have lim := congrArg List.length eq
    rw [List.length_drop, List.length_take, slice_length hj] at lim
    refine ⟨k + (j - i), by omega, by omega, eq.symm⟩
  · rintro ⟨l, hkl, hl, eq⟩
    have len := congrArg List.length eq
    rw [slice_length hj, slice_length hl] at len
    rw [show k + (j-i) = l by omega]
    exact eq.symm

/-- An occurrence test is precisely a row of the logical suffix-trie test. -/
theorem flag_iff {i j k : Nat} (hij : i ≤ j) (hj : j ≤ xs.length)
    (hk : k ≤ xs.length) :
    Flag s r (code s r xs) (pos s r xs i) (pos s r xs j) (pos s r xs k) ↔
      Branch.Begins (xs.drop k) (slice xs i j) := by
  rw [begins_iff xs hij hj hk]
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := (cut_iff s r xs _).mp h.2.1.2.2
    unfold Flag at h
    rw [he] at h
    have hkl := (pos_le_iff s r xs hk hl).mp h.2.1.1
    exact ⟨l, hkl, hl, (occurs_iff s r xs hij hj hkl hl).mp h⟩
  · rintro ⟨l,hkl,hl,eq⟩
    have h := (occurs_iff s r xs hij hj hkl hl).mpr eq
    rw [Flag, occurrence_end s r h]
    exact h

/-- A divergent copy either ends or has a different following label. -/
theorem divflag_iff {i j k : Nat} (hij : i ≤ j) (hj : j ≤ xs.length)
    (hk : k ≤ xs.length) :
    DivFlag s r (code s r xs) (pos s r xs i) (pos s r xs j) (pos s r xs k) ↔
      Branch.Begins (xs.drop k) (slice xs i j) ∧
      j < xs.length ∧ xs[j]? ≠ xs[k + (j - i)]? := by
  constructor
  · intro h
    have beg := (flag_iff s r xs hij hj hk).mp h.1
    obtain ⟨l,hl,he⟩ := (cut_iff s r xs _).mp h.1.2.1.2.2
    unfold DivFlag at h
    rw [he] at h
    have hkl := (pos_le_iff s r xs hk hl).mp h.1.2.1.1
    obtain ⟨eq,lt,ne⟩ := (diverges_iff s r xs hij hj hkl hl).mp h
    have len := congrArg List.length eq
    rw [slice_length hj, slice_length hl] at len
    rw [show k + (j-i) = l by omega]
    exact ⟨beg,lt,ne⟩
  · rintro ⟨beg,lt,ne⟩
    obtain ⟨l,hkl,hl,eq⟩ := (begins_iff xs hij hj hk).mp beg
    have len := congrArg List.length eq
    rw [slice_length hj, slice_length hl] at len
    rw [show k + (j-i) = l by omega] at ne
    have h := (diverges_iff s r xs hij hj hkl hl).mpr ⟨eq,lt,ne⟩
    rw [DivFlag, occurrence_end s r h.1]
    exact h


/-! ## Counting the flags over physical coordinates
The following equalities concern the actual weights of the flag vectors.
They do not assume that circuits can add an arbitrary number of bits exactly. -/

open Classical in
noncomputable def tally (N : Nat) (P : Nat → Prop) : Nat :=
  ((List.range N).filter (fun i => decide (P i))).length

private theorem tally_succ (P : Nat → Prop) (N : Nat) [Decidable (P N)] :
    tally (N+1) P = tally N P + if P N then 1 else 0 := by
  by_cases h : P N <;> simp [tally, List.range_succ, h]

private theorem tally_gap (P : Nat → Prop) {a b : Nat} (h : a ≤ b)
    (gap : ∀ k, a ≤ k → k < b → ¬ P k) :
    tally b P = tally a P := by
  classical
  induction b with
  | zero =>
    rw [show a = 0 by omega]
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
    rw [tally_succ, if_neg (gap b (by omega) (by omega)), Nat.add_zero]
    exact ih (by omega) (fun k lo hi => gap k lo (by omega))

theorem tally_cuts {N : Nat} (hn : (code s r xs).length ≤ N) (P : Nat → Prop)
    (support : ∀ a, P a → Cut s r (code s r xs) a) :
    tally (N+1) P = tally (xs.length+1) (fun i => P (pos s r xs i)) := by
  classical
  have upto (j : Nat) (hj : j ≤ xs.length) :
      tally (pos s r xs j) P = tally j (fun i => P (pos s r xs i)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j ≤ xs.length := by omega
      have lo := pos_lt s r xs (Nat.lt_succ_self j) hj
      have eq : tally (pos s r xs (j+1)) P = tally (pos s r xs j + 1) P := by
        apply tally_gap P lo
        intro k h₁ h₂ hp
        obtain ⟨u, hu, rfl⟩ := (cut_iff s r xs k).mp (support k hp)
        by_cases e : u ≤ j
        · have := (pos_le_iff s r xs hu hj').mpr e
          omega
        · have := (pos_le_iff s r xs hj hu).mpr (by omega)
          exact Nat.not_lt_of_le this h₂
      rw [eq, tally_succ, tally_succ, ih hj']
  have endpos : pos s r xs xs.length = (code s r xs).length := by simp [pos]
  have eq : tally (N+1) P = tally (pos s r xs xs.length + 1) P := by
    apply tally_gap P (by omega)
    intro k hk _ hp
    have := (support k hp).1
    omega
  rw [eq, tally_succ, tally_succ, upto xs.length (Nat.le_refl _)]

/-- Include the empty suffix. Each starting position contributes one row. -/
def rows (ys : List Bool) := (List.range (ys.length+1)).map (fun i => ys.drop i)

theorem row_mass (p : List Bool) :
    Branch.mass (rows xs) p =
      tally (xs.length + 1) (fun i => Branch.Begins (xs.drop i) p) := by
  classical
  unfold rows tally
  generalize List.range _ = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, Branch.mass, ih, Branch.Begins] at *
    by_cases h : (xs.drop i).take p.length = p <;> simp [h]

private theorem tally_congr {N : Nat} {P Q : Nat → Prop}
    (h : ∀ k, k < N → (P k ↔ Q k)) : tally N P = tally N Q := by
  classical
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [tally_succ, tally_succ, ih (fun k hk => h k (by omega))]
    by_cases hk : P N
    · simp [hk, (h N (by omega)).mp hk]
    · simp [hk, mt (h N (by omega)).mpr hk]

theorem flag_mass {N i j : Nat} (hn : (code s r xs).length ≤ N)
    (hij : i ≤ j) (hj : j ≤ xs.length) :
    tally (N+1) (Flag s r (code s r xs) (pos s r xs i) (pos s r xs j)) =
      Branch.mass (rows xs) (slice xs i j) := by
  rw [tally_cuts s r xs hn _ (fun _ h => h.2.1.2.1), row_mass]
  exact tally_congr (fun k hk => flag_iff s r xs hij hj (by omega))

private theorem follows_iff {w p : List Bool} {b : Bool} :
    Branch.Begins w (p ++ [b]) ↔ Branch.Begins w p ∧ w[p.length]? = some b := by
  constructor
  · intro h
    refine ⟨Branch.Edge.parent h, ?_⟩
    obtain ⟨u,rfl⟩ := Branch.begins_iff.mp h
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rintro ⟨h,eq⟩
    unfold Branch.Begins at *
    rw [List.length_append, List.length_singleton, List.take_add_one, h, eq]
    rfl

private theorem tally_partition {N : Nat} {P Q R : Nat → Prop}
    (h : ∀ k, k < N → (P k ↔ Q k ∨ R k))
    (disjoint : ∀ k, k < N → Q k → ¬ R k) :
    tally N P = tally N Q + tally N R := by
  classical
  induction N with
  | zero => rfl
  | succ N ih =>
    have prev := ih (fun k hk => h k (by omega)) (fun k hk => disjoint k (by omega))
    rw [tally_succ, tally_succ Q, tally_succ R, prev]
    have eq := h N (by omega)
    by_cases q : Q N
    · have hr := disjoint N (by omega) q
      simp [q, hr, eq, Nat.add_right_comm]
    · by_cases r : R N <;> simp [q, r, eq, Nat.add_assoc]

theorem divergence_mass {N i j : Nat} (hn : (code s r xs).length ≤ N)
    (hij : i ≤ j) (hj : j < xs.length) :
    tally (N+1) (DivFlag s r (code s r xs) (pos s r xs i) (pos s r xs j)) =
      Branch.mass (rows xs) (slice xs i j) -
      Branch.mass (rows xs) (slice xs i j ++ [xs[j]]) := by
  rw [tally_cuts s r xs hn _ (fun _ h => h.1.2.1.2.1), row_mass, row_mass]
  symm
  apply Nat.sub_eq_of_eq_add
  apply tally_partition
  · intro k hk
    rw [divflag_iff s r xs hij (by omega) (by omega), follows_iff,
      List.getElem?_drop, slice_length (Nat.le_of_lt hj), List.getElem?_eq_getElem hj]
    by_cases h : xs[k + (j-i)]? = some xs[j]
    · simp [hj, h]
    · simp [hj, h, Ne.symm h]
  · intro k hk
    rw [divflag_iff s r xs hij (by omega) (by omega), follows_iff,
      List.getElem?_drop, slice_length (Nat.le_of_lt hj), List.getElem?_eq_getElem hj]
    exact fun q v => q.2.2 v.2.symm

end L12.Blocks

/- Module Budget -/
/-!
# The rank budget for a list of witness cells
The multiplicative rank budget controls the number of decoder slots.
-/
namespace L12.Budget

structure Cell where
  M : Nat
  b : Nat
  r : Nat
  R : Nat
  massPos : 0 < b
  scale : b < 2 * M
  rounded : R ≤ 2 * r

theorem local_bound (c : Cell) (b' : Nat)
    (rank : c.r * c.M ≤ 33 * b') :
    c.R * c.b ≤ 132 * b' := by
  calc
    c.R * c.b ≤ (2 * c.r) * (2 * c.M) :=
      Nat.mul_le_mul c.rounded (Nat.le_of_lt c.scale)
    _ = 4 * (c.r * c.M) := by
      rw [Nat.mul_mul_mul_comm, show (2 : Nat)*2 = 4 by decide]
    _ ≤ 4 * (33 * b') := Nat.mul_le_mul_left _ rank
    _ = 132 * b' := by rw [← Nat.mul_assoc]

def startMass (last : Nat) : List Cell → Nat
  | [] => last
  | c :: _ => c.b

def rankProduct : List Cell → Nat
  | [] => 1
  | c :: l => c.R * rankProduct l

def Valid (last : Nat) : List Cell → Prop
  | [] => 0 < last
  | c :: l => c.r * c.M ≤ 33 * startMass last l ∧ Valid last l

theorem telescope (last : Nat) (l : List Cell) (h : Valid last l) :
    rankProduct l * startMass last l ≤ 132 ^ l.length * last := by
  induction l with
  | nil => simp [rankProduct, startMass]
  | cons c l ih =>
    obtain ⟨rank, tail⟩ := h
    have bound := local_bound c _ rank
    simp only [rankProduct, startMass, List.length_cons]
    calc
      c.R * rankProduct l * c.b = c.R * c.b * rankProduct l := by
        rw [Nat.mul_right_comm]
      _ ≤ 132 * startMass last l * rankProduct l := Nat.mul_le_mul_right _ bound
      _ = 132 * (rankProduct l * startMass last l) := by
        rw [Nat.mul_assoc, Nat.mul_comm (startMass last l)]
      _ ≤ 132 * (132 ^ l.length * last) := Nat.mul_le_mul_left _ (ih tail)
      _ = 132 ^ (l.length + 1) * last := by
        rw [Nat.pow_succ, Nat.mul_comm (132 ^ l.length) 132, Nat.mul_assoc]

theorem full_budget (n last : Nat) (l : List Cell)
    (h : Valid last l) (tail : last ≤ n + 1) :
    rankProduct l ≤ 132 ^ l.length * (n+1) := by
  have pos : 0 < startMass last l := by
    cases l with
    | nil => exact h
    | cons c l => exact c.massPos
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (Nat.le_trans (telescope last l h) (Nat.mul_le_mul_left _ tail))

/-- A fixed map and bucket specify a unique cut within the retained set.
Families below supplies separating maps by finite averaging. -/
def Select (s : Nat → Prop) (f : Nat → Nat) (k i : Nat) : Prop :=
  s i ∧ f i = k ∧ ∀ j, s j → f j = k → j = i

theorem unique (s : Nat → Prop) (f : Nat → Nat) (k i j : Nat)
    (h : Select s f k i) (g : Select s f k j) : j = i :=
  h.2.2 j g.1 g.2.1

theorem can_decode (s : Nat → Prop) (F : List (Nat → Nat))
    (sep : ∃ f ∈ F, ∀ i j, s i → s j → f i = f j → i = j)
    (e : Nat) (he : s e) : ∃ f ∈ F, ∃ k, Select s f k e := by
  obtain ⟨f, hf, inj⟩ := sep
  exact ⟨f, hf, f e, he, rfl, fun j hj eq => inj j e hj he eq⟩
end L12.Budget

/- Module Families -/
/-!
# Small separating families by finite averaging

We use a deterministic covering proof. For the lists of positions that
remain to be separated, form a multigraph containing all their pairs.
Color vertices successively. At each vertex, some bucket creates at
most the average number of new monochromatic edges. With 2s² buckets
the resulting coloring leaves at most one quarter of the lists unresolved.
Iteration gives a family of the size used in the endpoint decoder.

The greedy construction is only an existence proof for nonuniform advice.
Its computation is not charged to the circuit.
-/

namespace L12.Families

abbrev Color := Nat → Nat
abbrev Edge := Nat × Nat

/-! ## Finite averaging over the possible bucket choices -/

private def tally (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => tally g b + g b

private theorem tally_add (g h : Nat → Nat) (b : Nat) :
    tally (fun i => g i + h i) b = tally g b + tally h b := by
  induction b with
  | zero => simp [tally]
  | succ b ih => simp only [tally, ih]; omega

private theorem tally_const (c b : Nat) :
    tally (fun _ => c) b = b * c := by
  induction b with
  | zero => simp [tally]
  | succ b ih => rw [tally, ih, Nat.succ_mul]

private theorem tally_one (v b : Nat) :
    tally (fun i => if i = v then 1 else 0) b = if v < b then 1 else 0 := by
  induction b with
  | zero => simp [tally]
  | succ b ih => rw [tally, ih]; split <;> split <;> split <;> omega

private theorem tally_lower (g : Nat → Nat) (b c : Nat)
    (h : ∀ i < b, c ≤ g i) : b * c ≤ tally g b := by
  induction b with
  | zero => simp [tally]
  | succ b ih =>
    rw [Nat.succ_mul, tally]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h b (by omega))

private theorem below_average (g : Nat → Nat) (b : Nat) (hb : 0 < b) :
    ∃ k < b, b * g k ≤ tally g b := by
  apply Decidable.byContradiction
  intro h
  have h₁ : ∀ i < b, tally g b + 1 ≤ b * g i := by
    intro i hi
    exact Nat.lt_of_not_ge (fun bad => h ⟨i, hi, bad⟩)
  have h₂ := tally_lower (fun i => b * g i) b (tally g b + 1) h₁
  have scale : ∀ n, tally (fun i => b * g i) n = b * tally g n := by
    intro n
    induction n with
    | zero => simp [tally]
    | succ n ih => simp only [tally, ih, Nat.mul_add]
  rw [scale, Nat.mul_add, Nat.mul_one] at h₂
  omega

/-! ## Greedy coloring of an arbitrary multigraph -/

private def paint (f : Color) (n c : Nat) : Color :=
  fun i => if i = n then c else f i

/-- Only distinct endpoints already assigned a color contribute. -/
private def active (n : Nat) (e : Edge) : Nat :=
  if e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 then 1 else 0

private def clash (n : Nat) (f : Color) (e : Edge) : Nat :=
  if e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ f e.1 = f e.2 then 1 else 0

/-- An old edge is unchanged, and a new edge can clash for at most one color. -/
private theorem one_edge (b n : Nat) (f : Color) (e : Edge) :
    tally (fun c => clash (n + 1) (paint f n c) e) b + active n e ≤
      b * clash n f e + active (n + 1) e := by
  obtain ⟨x, y⟩ := e
  simp only [clash, active, paint]
  by_cases h : x < n + 1 ∧ y < n + 1 ∧ x ≠ y
  · obtain ⟨hx, hy, hxy⟩ := h
    by_cases h₁ : x = n
    · subst x
      have yn : y ≠ n := Ne.symm hxy
      simp [hxy, hy, yn, tally_one]
      split <;> omega
    by_cases h₂ : y = n
    · subst y
      have he : ∀ c : Nat, f x = c ↔ c = f x := fun _ => eq_comm
      simp [hx, hxy, he, tally_one]
      split <;> omega
    have hxn : x < n := by omega
    have hyn : y < n := by omega
    simp [hx, hy, hxy, h₁, h₂, hxn, hyn, tally_const]
  · have ho : ¬ (x < n ∧ y < n ∧ x ≠ y) :=
      fun a => h ⟨Nat.lt_succ_of_lt a.1, Nat.lt_succ_of_lt a.2.1, a.2.2⟩
    have hc : ∀ g : Color, ¬ (x < n + 1 ∧ y < n + 1 ∧ x ≠ y ∧ g x = g y) :=
      fun _ a => h ⟨a.1, a.2.1, a.2.2.1⟩
    have hz : ∀ c, clash (n + 1) (paint f n c) (x, y) = 0 :=
      fun c => if_neg (hc (paint f n c))
    change tally (fun c => clash (n + 1) (paint f n c) (x, y)) b + _ ≤ _
    simp only [hz, tally_const, Nat.mul_zero, if_neg ho, Nat.zero_add, Nat.zero_le]

private def total (v : Edge → Nat) : List Edge → Nat
  | [] => 0
  | e :: es => v e + total v es

private theorem all_edges (b n : Nat) (f : Color) (es : List Edge) :
    tally (fun c => total (clash (n + 1) (paint f n c)) es) b + total (active n) es ≤
      b * total (clash n f) es + total (active (n + 1)) es := by
  induction es with
  | nil => simp [total, tally_const]
  | cons e es ih =>
    simp only [total, Nat.mul_add]
    rw [tally_add (fun c => clash (n + 1) (paint f n c) e)
      (fun c => total (clash (n + 1) (paint f n c)) es)]
    have h := one_edge b n f e
    omega

private theorem coloring (es : List Edge) (b n : Nat) (hb : 0 < b) :
    ∃ f : Color, (∀ i, f i < b) ∧ b * total (clash n f) es ≤ total (active n) es := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => hb, ?_⟩
    have hz : total (clash 0 (fun _ => 0)) es = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih => simp [total, clash, ih]
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨k, hk, avg⟩ :=
      below_average (fun c => total (clash (n + 1) (paint f n c)) es) b hb
    refine ⟨paint f n k, ?_, ?_⟩
    · intro i
      unfold paint
      split
      · exact hk
      · exact hf _
    · have h' := all_edges b n f es
      omega

/-! ## One map leaves at most a quarter of the lists unresolved -/

private def pairs : List Nat → List Edge
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

private theorem pair_bound (xs : List Nat) :
    2 * (pairs xs).length ≤ xs.length ^ 2 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, List.length_append, List.length_map, List.length_cons,
      Nat.pow_two, Nat.add_mul, Nat.mul_add xs.length, Nat.one_mul, Nat.mul_one]
    rw [Nat.pow_two] at ih
    omega

private theorem edges_bound (U : List (List Nat)) (s : Nat)
    (h : ∀ xs ∈ U, xs.length ≤ s) :
    2 * (U.flatMap pairs).length ≤ s ^ 2 * U.length := by
  induction U with
  | nil => simp
  | cons x U ih =>
    rw [List.flatMap_cons, List.length_append, Nat.mul_add, List.length_cons,
      Nat.mul_succ, Nat.add_comm (s ^ 2 * U.length)]
    exact Nat.add_le_add
      (Nat.le_trans (pair_bound x) (Nat.pow_le_pow_left (h x (by simp)) _))
      (ih fun xs hx => h xs (by simp [hx]))

private theorem active_bound (n : Nat) (es : List Edge) :
    total (active n) es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    rw [total, List.length_cons, active]
    split <;> omega

private theorem total_append (v : Edge → Nat) (es fs : List Edge) :
    total v (es ++ fs) = total v es + total v fs := by
  induction es with
  | nil => simp [total]
  | cons e es ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

private theorem total_mem (v : Edge → Nat) {e : Edge} {es : List Edge} (h : e ∈ es) :
    v e ≤ total v es := by
  induction es with
  | nil => simp at h
  | cons x es ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem pair_mem (xs : List Nat) (i j : Nat) (hi : i ∈ xs) (hj : j ∈ xs)
    (hne : i ≠ j) : (i,j) ∈ pairs xs ∨ (j,i) ∈ pairs xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [pairs]
    rcases List.mem_cons.mp hi with rfl | hiTail
    · rcases List.mem_cons.mp hj with rfl | hj
      · contradiction
      exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨_, hj, rfl⟩))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hiTail, rfl⟩))
    exact (ih hiTail hj).imp (List.mem_append_right _) (List.mem_append_right _)

private def failed (n : Nat) (f : Color) (xs : List Nat) : Bool :=
  decide (0 < total (clash n f) (pairs xs))

private theorem resolved {n : Nat} {f : Color} {xs : List Nat}
    (h : failed n f xs ≠ true) (i j : Nat) (hi : i ∈ xs) (hj : j ∈ xs)
    (hin : i < n) (hjn : j < n) (he : f i = f j) : i = j := by
  apply Decidable.byContradiction
  intro hne
  apply h
  apply decide_eq_true
  rcases pair_mem xs i j hi hj hne with hp | hp
  · have ha := total_mem (clash n f) hp
    have hc : clash n f (i,j) = 1 := if_pos ⟨hin, hjn, hne, he⟩
    rw [hc] at ha
    exact ha
  · have ha := total_mem (clash n f) hp
    have hc : clash n f (j,i) = 1 := if_pos ⟨hjn, hin, Ne.symm hne, he.symm⟩
    rw [hc] at ha
    exact ha

private theorem failed_count (n : Nat) (f : Color) (U : List (List Nat)) :
    (U.filter (failed n f)).length ≤ total (clash n f) (U.flatMap pairs) := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons xs U ih =>
    rw [List.flatMap_cons, total_append]
    by_cases h : failed n f xs = true
    · rw [List.filter_cons_of_pos h, List.length_cons]
      unfold failed at h
      have hc := of_decide_eq_true h
      omega
    · rw [List.filter_cons_of_neg h]
      omega

private theorem shrink (n s : Nat) (hs : 0 < s) (U : List (List Nat))
    (h : ∀ xs ∈ U, xs.length ≤ s) :
    ∃ f : Color, (∀ i, f i < 2 * s ^ 2) ∧ 4 * (U.filter (failed n f)).length ≤ U.length := by
  have hs' : 0 < s ^ 2 := Nat.pow_pos hs
  obtain ⟨f, hf, hsmall⟩ :=
    coloring (U.flatMap pairs) (2 * s ^ 2) n (by omega)
  refine ⟨f, hf, Nat.le_of_mul_le_mul_left ?_ hs'⟩
  calc
    _ = 2 * (2 * s ^ 2 * (U.filter (failed n f)).length) := by
      rw [show 4 = 2 * 2 by decide]
      ac_rfl
    _ ≤ 2 * (2 * s ^ 2 * total (clash n f) (U.flatMap pairs)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (failed_count ..))
    _ ≤ 2 * (U.flatMap pairs).length :=
      Nat.mul_le_mul_left _ (Nat.le_trans hsmall (active_bound ..))
    _ ≤ _ := edges_bound U s h

/-! ## Iterating the cover -/

/-- A list represents a set of positions. Duplicates are harmless. -/
def Separates (f : Color) (xs : List Nat) : Prop :=
  ∀ i j, i ∈ xs → j ∈ xs → f i = f j → i = j

private theorem cover (n s k : Nat) (hs : 0 < s) (U : List (List Nat))
    (h : ∀ xs ∈ U, xs.length ≤ s) (hsize : U.length < 4 ^ k) :
    ∃ F : List Color, F.length = k ∧ (∀ f ∈ F, ∀ i, f i < 2 * s ^ 2) ∧
      ∀ xs ∈ U, (∀ i ∈ xs, i < n) → ∃ f ∈ F, Separates f xs := by
  induction k generalizing U with
  | zero =>
    rw [Nat.pow_zero] at hsize
    have hz : U = [] := List.length_eq_zero_iff.mp (by omega)
    subst U
    exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ k ih =>
    obtain ⟨f, hf, hfew⟩ := shrink n s hs U h
    have hlt : (U.filter (failed n f)).length < 4 ^ k := by
      rw [Nat.pow_succ] at hsize
      omega
    obtain ⟨F, hF, hb, hcov⟩ := ih (U.filter (failed n f))
      (fun xs hx => h xs (List.mem_filter.mp hx).1) hlt
    refine ⟨f :: F, by simp [hF], ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hf
      · exact hb g hg
    · intro xs hx hbound
      by_cases he : failed n f xs = true
      · obtain ⟨g, hg, hinj⟩ := hcov xs (List.mem_filter.mpr ⟨hx, he⟩) hbound
        exact ⟨g, List.mem_cons_of_mem _ hg, hinj⟩
      · exact ⟨f, List.mem_cons_self, fun i j hi hj =>
          resolved he i j hi hj (hbound i hi) (hbound j hj)⟩

/-! ## Covering every subset of size at most s -/

private def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 => (words n s).flatMap (fun xs => (List.range n).map (fun i => i :: xs))

private theorem words_size (n s : Nat) : (words n s).length = n ^ s := by
  have hm : ∀ U : List (List Nat),
      (U.flatMap (fun xs => (List.range n).map (fun i => i :: xs))).length = U.length * n := by
    intro U
    induction U with
    | nil => simp
    | cons xs U ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  induction s with
  | zero => simp [words]
  | succ s ih => rw [words, hm, ih, Nat.pow_succ]

private theorem words_spec (n s : Nat) (xs : List Nat) :
    xs ∈ words n s ↔ xs.length = s ∧ ∀ i ∈ xs, i < n := by
  induction s generalizing xs with
  | zero =>
    constructor
    · intro hx
      have he : xs = [] := List.mem_singleton.mp hx
      subst xs
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    · intro hx
      exact List.mem_singleton.mpr (List.length_eq_zero_iff.mp hx.1)
  | succ s ih =>
    rw [words, List.mem_flatMap]
    constructor
    · rintro ⟨ys, hy, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      obtain ⟨hlen, hbound⟩ := (ih ys).mp hy
      refine ⟨congrArg Nat.succ hlen, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact List.mem_range.mp hi
      · exact hbound _ hj
    · rintro ⟨hlen, hbound⟩
      cases xs with
      | nil => exact False.elim (Nat.succ_ne_zero _ hlen.symm)
      | cons i ys =>
        refine ⟨ys, (ih ys).mpr ⟨Nat.succ.inj hlen, ?_⟩, ?_⟩
        · exact fun j hj => hbound j (List.mem_cons_of_mem i hj)
        · exact List.mem_map.mpr ⟨i, List.mem_range.mpr (hbound i List.mem_cons_self), rfl⟩

/-- Every subset under consideration is covered by a common family. Its
size is exactly 2sD counting maps with repetitions. The estimates are
valid for every positive s and D, even when N = 0 or s exceeds N. -/
theorem separating_family (N D s : Nat) (hn : N ≤ 2 ^ D) (hD : 0 < D) (hs : 0 < s) :
    ∃ F : List Color, F.length = 2 * s * D ∧ (∀ f ∈ F, ∀ i, f i < 2 * s ^ 2) ∧
      ∀ xs : List Nat, xs.length ≤ s → (∀ i ∈ xs, i < N) → ∃ f ∈ F, Separates f xs := by
  have small : (words (2 ^ D) s).length < 4 ^ (2 * s * D) := by
    rw [words_size, ← Nat.pow_mul, show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]
    apply Nat.pow_lt_pow_of_lt (by decide)
    rw [Nat.mul_assoc 2 s D, Nat.mul_comm D s]
    have hpos := Nat.mul_pos hs hD
    omega
  obtain ⟨F, hlen, hb, hcov⟩ := cover (2 ^ D) s (2 * s * D) hs (words (2 ^ D) s)
    (fun xs hx => Nat.le_of_eq ((words_spec _ _ _).mp hx).1) small
  refine ⟨F, hlen, hb, ?_⟩
  intro xs hx hbound
  let ys := xs ++ List.replicate (s - xs.length) 0
  have hys : ∀ i ∈ ys, i < 2 ^ D := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact Nat.lt_of_lt_of_le (hbound i h) hn
    · rw [(List.mem_replicate.mp h).2]
      exact Nat.pow_pos (by decide)
  have hmem : ys ∈ words (2 ^ D) s := by
    apply (words_spec ..).mpr
    refine ⟨?_, hys⟩
    unfold ys
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hx]
  obtain ⟨f, hf, hinj⟩ := hcov ys hmem hys
  exact ⟨f, hf, fun i j hi hj =>
    hinj i j (List.mem_append_left _ hi) (List.mem_append_left _ hj)⟩

/-- A single family fixed before the retained set is known suffices at
rank scale R. The product of the number of map and bucket choices is the
local map cost used in the one-tape counting argument. -/
theorem rank_decoder (N D R : Nat) (hn : N ≤ 2 ^ D) (hD : 0 < D) (hR : 0 < R) :
    ∃ F : List Color, F.length * (2 * (4 * R) ^ 2) = 256 * D * R ^ 3 ∧
      (∀ f ∈ F, ∀ i, f i < 2 * (4 * R) ^ 2) ∧
      ∀ xs : List Nat, xs.length ≤ 4 * R → (∀ i ∈ xs, i < N) →
        ∀ e ∈ xs, ∃ f ∈ F, ∃ k < 2 * (4 * R) ^ 2, Budget.Select (fun i => i ∈ xs) f k e := by
  obtain ⟨F, hF, hb, hcov⟩ := separating_family N D (4 * R) hn hD (by omega)
  refine ⟨F, ?_, hb, ?_⟩
  · rw [hF, Nat.pow_two, show R ^ 3 = R * (R * R) by
      rw [show 3 = 2 + 1 by decide, Nat.pow_succ, Nat.pow_two, Nat.mul_assoc],
      show 256 = 2 * 4 * 2 * 4 * 4 by decide]
    ac_rfl
  · intro xs hx hbound e he
    obtain ⟨f, hf, k, hk⟩ :=
      Budget.can_decode (fun i => i ∈ xs) F (hcov xs hx hbound) e he
    refine ⟨f, hf, k, ?_, hk⟩
    rw [← hk.2.1]
    exact hb f hf e

end L12.Families

/- Module Select -/
/-!
# Testing and indexing a retained cut

The retained set can depend on the input word. At each rank scale the
map family is chosen before any flags or input word are supplied. One
natural number denotes a fixed map and a fixed bucket. A test at a cut
accepts precisely when that cut is the unique retained occupant.

This section takes tests for the membership flags as input. It adds two depth
levels to test a decoded cut and a third to test validity of a code.
-/

namespace L12.Select

open OMA.S_intermediate_vpl_l12_ac0

abbrev Cut (n : Nat) := Fin (n + 1)
abbrev Flags (n : Nat) := Cut n → Pred n
abbrev Input (n : Nat) := Fin n → Sym

variable {n d : Nat}

/-- The ordinary count of retained cuts is the length of this filtered range. -/
noncomputable def retained (S : Flags n) (w : Input n) : List Nat := by
  classical
  exact (List.range (n + 1)).filter fun j => decide (∃ i : Cut n, i.val = j ∧ S i w)

theorem retained_nodup (S : Flags n) (w : Input n) : (retained S w).Nodup := by
  unfold retained
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem mem_retained {S : Flags n} {w : Input n} {j : Nat} :
    j ∈ retained S w ↔ ∃ i : Cut n, i.val = j ∧ S i w := by
  classical
  rw [retained, List.mem_filter, decide_eq_true_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨i, rfl, hi⟩
    exact ⟨List.mem_range.mpr i.isLt, i, rfl, hi⟩

theorem mem_val {S : Flags n} {w : Input n} {i : Cut n} :
    i.val ∈ retained S w ↔ S i w := by
  rw [mem_retained]
  constructor
  · rintro ⟨j, h, hj⟩
    rw [← Fin.ext h]
    exact hj
  · exact fun h => ⟨i, rfl, h⟩

theorem retained_bound (S : Flags n) (w : Input n) :
    ∀ j ∈ retained S w, j < n + 1 := by
  intro j hj
  obtain ⟨i, rfl, _⟩ := mem_retained.mp hj
  exact i.isLt

/-- A bucket can fail to decode if it is empty or has several occupants. -/
def isolated (S : Flags n) (f : Families.Color) (k : Nat) (i : Cut n) : Pred n :=
  fun w => Budget.Select (fun j => j ∈ retained S w) f k i.val

theorem sound {S : Flags n} {f : Families.Color} {k : Nat} {i : Cut n} {w : Input n}
    (h : isolated S f k i w) :
    S i w ∧ ∀ j, isolated S f k j w → j = i := by
  refine ⟨mem_val.mp h.1, ?_⟩
  exact fun j hj => Fin.ext (Budget.unique _ _ _ _ _ h hj)

/-- One local condition at each position. All choices in this definition
apart from the membership flags are determined by the code and the indices. -/
private def localCheck (S : Flags n) (f : Families.Color) (k : Nat) (i j : Cut n) :
    Pred n :=
  if j = i then fun w => S i w ∧ f i.val = k
  else if f j.val = k then fun w => ¬ S j w
  else fun _ => True

private theorem local_test {S : Flags n} (h : ∀ i, Test n d (S i))
    (f : Families.Color) (k : Nat) (i j : Cut n) :
    Test n (d + 1) (localCheck S f k i j) := by
  unfold localCheck
  split
  · exact (h i).and ((Test.fixed _).lift (Nat.zero_le d))
  · split
    · exact (h j).neg
    · exact (Test.fixed True).lift (Nat.zero_le _)

private theorem local_iff (S : Flags n) (f : Families.Color) (k : Nat)
    (i : Cut n) (w : Input n) :
    (∀ j, localCheck S f k i j w) ↔ isolated S f k i w := by
  constructor
  · intro ha
    have hi : S i w ∧ f i.val = k := by simpa [localCheck] using ha i
    refine ⟨mem_val.mpr hi.1, hi.2, ?_⟩
    intro z hz he
    obtain ⟨j, rfl, hj⟩ := mem_retained.mp hz
    by_cases hji : j = i
    · rw [hji]
    · have hnot : ¬ S j w := by simpa [localCheck, hji, he] using ha j
      exact False.elim (hnot hj)
  · intro h j
    unfold localCheck
    split
    · exact ⟨mem_val.mp h.1, h.2.1⟩
    · rename_i hne
      split
      · rename_i he
        exact fun hj => hne (Fin.ext (h.2.2 _ (mem_val.mpr hj) he))
      · exact True.intro

/-- Test whether the given cut is uniquely selected. No sparsity assumption
is needed for the correctness of this test. -/
theorem isolated_test {S : Flags n} (h : ∀ i, Test n d (S i))
    (f : Families.Color) (k : Nat) (i : Cut n) :
    Test n (d + 2) (isolated S f k i) :=
  (Test.all (local_test h f k i)).congr (local_iff S f k i)

/-- Test whether the given bucket decodes to any cut. -/
theorem valid_test {S : Flags n} (h : ∀ i, Test n d (S i))
    (f : Families.Color) (k : Nat) :
    Test n (d + 3) (fun w => ∃ i, isolated S f k i w) :=
  Test.ex (isolated_test h f k)

/-! ## The index range -/

/-- The ceiling of the binary logarithm of n + 2. -/
def bits (n : Nat) := (n + 1).log2 + 1

theorem bits_le (n D : Nat) : bits n ≤ D ↔ n + 2 ≤ 2 ^ D := by
  exact Nat.log2_lt (Nat.succ_ne_zero n)

def buckets (R : Nat) := 2 * (4 * R) ^ 2

def choices (n R : Nat) := 256 * bits n * R ^ 3

/-- The quotient indexes the map and the remainder specifies its bucket.
The default value is unused for codes inside the designated range. -/
def decode (F : List Families.Color) (R c : Nat) (S : Flags n) (i : Cut n) : Pred n :=
  isolated S (F.getD (c / buckets R) (fun _ => 0)) (c % buckets R) i

theorem decode_test {S : Flags n} (h : ∀ i, Test n d (S i))
    (F : List Families.Color) (R c : Nat) (i : Cut n) :
    Test n (d + 2) (decode F R c S i) :=
  isolated_test h _ _ i

private theorem pack {F : List Families.Color} {f : Families.Color} {R k : Nat}
    (hf : f ∈ F) (hk : k < buckets R) :
    ∃ c < F.length * buckets R,
      F.getD (c / buckets R) (fun _ => 0) = f ∧ c % buckets R = k := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hf
  have hb : 0 < buckets R := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  refine ⟨k + i * buckets R, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (buckets R) (show i + 1 ≤ F.length from hi)
    rw [Nat.succ_mul] at h
    omega
  · rw [Nat.add_mul_div_right k i hb, Nat.div_eq_of_lt hk, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact he
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Every in-range code refers to an actual member of the family. -/
theorem unpack {F : List Families.Color} {c R : Nat}
    (hc : c < F.length * buckets R) :
    F.getD (c / buckets R) (fun _ => 0) ∈ F ∧ c % buckets R < buckets R := by
  have hb : 0 < buckets R := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hc
    exact Nat.not_lt_zero _ hc
  have hi : c / buckets R < F.length := (Nat.div_lt_iff_lt_mul hb).mpr hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact ⟨List.getElem_mem hi, Nat.mod_lt c hb⟩

/-- All bounds are per length and rank scale. The quantifiers put the
choice of the family before the set of flags and the word. -/
structure Works (n R : Nat) (F : List Families.Color) : Prop where
  cost : F.length * buckets R = choices n R
  range : ∀ f ∈ F, ∀ i, f i < buckets R
  tests : ∀ (d : Nat) (S : Flags n), (∀ i, Test n d (S i)) →
    ∀ c < choices n R,
      (∀ i, Test n (d + 2) (decode F R c S i)) ∧
      Test n (d + 3) (fun w => ∃ i, decode F R c S i w)
  unique : ∀ (S : Flags n) (w : Input n) (c : Nat) (i : Cut n),
    decode F R c S i w → S i w ∧ ∀ j, decode F R c S j w → j = i
  cover : ∀ (S : Flags n) (w : Input n), (retained S w).length ≤ 4 * R →
    ∀ i, S i w ↔ ∃ c < choices n R, decode F R c S i w

/-- A simultaneous family with exactly 256 D R³ codes, D = ceil(log₂(n+2)).
The cardinality hypothesis is needed only to guarantee coverage. -/
theorem simultaneous (n R : Nat) (hR : 0 < R) :
    ∃ F : List Families.Color, Works n R F := by
  have hd : 0 < bits n := Nat.succ_pos _
  have hn : n + 1 ≤ 2 ^ bits n :=
    Nat.le_of_lt ((bits_le n _).mp (Nat.le_refl _))
  obtain ⟨F, hcost, hrange, hcover⟩ := Families.rank_decoder (n + 1) (bits n) R hn hd hR
  change F.length * buckets R = choices n R at hcost
  refine ⟨F, hcost, hrange, ?_, ?_, ?_⟩
  · exact fun _ _ h c _ => ⟨decode_test h F R c, valid_test h _ _⟩
  · exact fun _ _ _ _ h => sound h
  · intro S w hlen i
    constructor
    · intro hi
      obtain ⟨f, hf, k, hk, hsel⟩ :=
        hcover (retained S w) hlen (retained_bound S w) i.val (mem_val.mpr hi)
      obtain ⟨c, hc, hmap, hbucket⟩ := pack (R := R) hf hk
      rw [hcost] at hc
      refine ⟨c, hc, ?_⟩
      unfold decode
      rw [hmap, hbucket]
      exact hsel
    · rintro ⟨_, _, h⟩
      exact (sound h).1

/-! ## Compiling the independent output tests -/

/-- Each code has one circuit per prospective cut in the site's gate-list
model. Empty buckets and collisions produce all-zero output. Bounds are
per output, so no sharing between outputs is assumed. -/
theorem circuits (n d R : Nat) (hR : 0 < R) :
    ∃ F : List Families.Color, Works n R F ∧
      ∀ S : Flags n, (∀ i, Test n d (S i)) →
        ∃ C : Nat → Cut n → AC0Circuit (4 * n),
          ∀ c < choices n R, ∀ i,
            circuitDepth (C c i) ≤ d + 2 ∧
            circuitSize (C c i) ≤ 2 * (n + 3) ^ (d + 3) ∧
            ∀ w, evalCircuit (C c i) (oneHot w) = true ↔ decode F R c S i w := by
  obtain ⟨F, hF⟩ := simultaneous n R hR
  refine ⟨F, hF, ?_⟩
  intro S hs
  have each (p : Nat × Cut n) : ∃ C : AC0Circuit (4 * n),
      circuitDepth C ≤ d + 2 ∧ circuitSize C ≤ 2 * (n + 3) ^ (d + 3) ∧
      ∀ w, evalCircuit C (oneHot w) = true ↔ decode F R p.1 S p.2 w := by
    obtain ⟨f, hd, hsize, he⟩ := decode_test hs F R p.1 p.2
    obtain ⟨C, hval, hdepth, hbound⟩ := L12.compile f
    refine ⟨C, Nat.le_trans hdepth hd,
      Nat.le_trans hbound (Nat.mul_le_mul_left _ hsize), ?_⟩
    intro w
    rw [hval]
    exact he w
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice each
  exact ⟨fun c i => C (c, i), fun c _ i => hC (c, i)⟩

end L12.Select

/- Module Offset -/
/-!
# Counting divergent translations on one side of a cut

Orient a single tape in its current reading direction. Intervals are
half-open and translations signed. A copy of [a,p) at offset s diverges
when the symbols at p and p+s differ. The end has its own symbol, none.

The theorem 'one_sided_rank' counts flagged endpoints at or beyond e in a
cell. Each has a witness of width at least t with at least k divergent
copies. Their offsets alone inject these copies into occurrences of the
next pattern [l,e). Occurrences may overlap arbitrarily.
-/

namespace L12.Offset

variable {α : Type}

def readCell (w : List α) (i : Int) : Option α :=
  if i < 0 then none else w[i.toNat]?

/-- Both the reference interval and the copy must be on the tape. -/
def Occurs (w : List α) (a b s : Int) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ (w.length : Int) ∧
  0 ≤ a + s ∧ b + s ≤ (w.length : Int) ∧
  ∀ i : Fin w.length, a ≤ (i.val : Int) → (i.val : Int) < b →
    readCell w i.val = readCell w ((i.val : Int) + s)

instance [DecidableEq α] (w : List α) (a b s : Int) : Decidable (Occurs w a b s) := by
  unfold Occurs
  infer_instance

/-- The next symbol differs, possibly because the copy is terminal. -/
def Diverges (w : List α) (a b s : Int) : Prop :=
  Occurs w a b s ∧ readCell w b ≠ readCell w (b + s)

instance [DecidableEq α] (w : List α) (a b s : Int) : Decidable (Diverges w a b s) := by
  unfold Diverges
  infer_instance

def offsets (w : List α) : List Int :=
  (List.range (2 * w.length + 1)).map (fun i : Nat => (i : Int) - w.length)

theorem offset_mem {w : List α} {a b s : Int} (h : Occurs w a b s) :
    s ∈ offsets w := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  apply List.mem_map.mpr
  exact ⟨(s + w.length).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem offsets_nodup (w : List α) : (offsets w).Nodup := by
  exact List.Pairwise.map (fun i : Nat => (i : Int) - w.length)
    (R := fun a b => a ≠ b) (S := fun a b => a ≠ b)
    (by intro i j ne eq; apply ne; omega) List.nodup_range

def multiplicity [DecidableEq α] (w : List α) (a b : Int) : Nat :=
  ((offsets w).filter (fun s => decide (Occurs w a b s))).length

def divergentCount [DecidableEq α] (w : List α) (a b : Int) : Nat :=
  ((offsets w).filter (fun s => decide (Diverges w a b s))).length

/-- The same translation gives a copy of every subinterval. -/
theorem restrict_occurrence {w : List α} {a b l e s : Int}
    (h : Occurs w a b s) (ha : a ≤ l) (hl : l ≤ e) (he : e ≤ b) :
    Occurs w l e s := by
  obtain ⟨_, _, _, _, _, agree⟩ := h
  refine ⟨by omega, hl, by omega, by omega, by omega, ?_⟩
  intro i lo hi
  exact agree i (by omega) (by omega)

/-- A later divergent copy cannot use the same offset if its reference
interval covers the earlier endpoint. -/
theorem divergent_offsets_disjoint {w : List α} {a b p q s : Int}
    (h : Diverges w a p s) (hb : b ≤ p) (hp : p < q) :
    ¬ Diverges w b q s := by
  intro hq
  obtain ⟨⟨_, _, _, _, _, _⟩, ne⟩ := h
  obtain ⟨⟨_, _, _, _, _, agree⟩, _⟩ := hq
  let i : Fin w.length := ⟨p.toNat, by omega⟩
  have eq : (i.val : Int) = p := by dsimp [i]; omega
  have hcell := agree i (by omega) (by omega)
  rw [eq] at hcell
  exact ne hcell

private theorem filter_bound {xs : List Int} {p q : Int → Bool}
    (inc : ∀ i, p i = true → q i = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases hp : p i with
    | true =>
      have hq := inc i hp
      simp [hp, hq, ih]
    | false =>
      cases hq : q i <;> simp [hp, hq] <;> omega

private theorem filter_split {xs : List Int} {p q : Int → Bool}
    (inc : ∀ i, p i = true → q i = true) :
    (xs.filter p).length +
      (xs.filter (fun i => q i && !(p i))).length = (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases hp : p i with
    | true =>
      have hq := inc i hp
      simp [hp, hq]
      omega
    | false =>
      cases hq : q i <;> simp [hp, hq] <;> omega

/-- If each row has at least k entries and no column has two entries,
the union of the rows uses at least k times the number of rows. -/
private theorem pack (xs : List Int) (rows : List Int) (k : Nat)
    (p : Int → Int → Bool) (q : Int → Bool)
    (nd : rows.Nodup)
    (lower : ∀ i ∈ rows, k ≤ (xs.filter (p i)).length)
    (inc : ∀ i ∈ rows, ∀ s, p i s = true → q s = true)
    (sep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j →
      ∀ s, p i s = true → p j s = true → False) :
    rows.length * k ≤ (xs.filter q).length := by
  induction rows generalizing q with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
    have hi : i ∈ i :: rows := by simp
    have tail : ∀ j ∈ rows, j ∈ i :: rows := fun j h => List.mem_cons_of_mem i h
    have split := filter_split (xs := xs) (p := p i) (q := q) (inc i hi)
    have lim := lower i hi
    have rest := ih (fun s => q s && !(p i s)) hnd
      (fun j h => lower j (tail j h))
      (by
        intro j h s hj
        have hne : i ≠ j := by intro e; subst j; exact hnot h
        have hp : p i s ≠ true := fun hx => sep i hi j (tail j h) hne s hx hj
        simp [inc j (tail j h) s hj, hp])
      (fun j hj l hl => sep j (tail j hj) l (tail l hl))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

variable [DecidableEq α]

/-- Flagged endpoints may use different witnesses, even different lengths. -/
def Flagged (w : List α) (t : Int) (k : Nat) (p : Int) : Prop :=
  ∃ a : Int, a + t ≤ p ∧ k ≤ divergentCount w a p

/-- Every divergent copy of a witness also diverges on its final t cells.
The intermediate t-cell suffix need not begin at a token boundary. -/
theorem flagged_lower {w : List α} {t p : Int} {k : Nat}
    (ht : 0 ≤ t) (h : Flagged w t k p) :
    k ≤ divergentCount w (p - t) p := by
  obtain ⟨a, ha, hk⟩ := h
  apply Nat.le_trans hk
  unfold divergentCount
  apply filter_bound
  intro s hs
  have hdiv := of_decide_eq_true hs
  apply decide_eq_true
  exact ⟨restrict_occurrence hdiv.1 (by omega) (by omega) (by omega), hdiv.2⟩

/-- The cell width plus the next pattern length is at most the minimum
witness width t. The list of endpoints covers any subset of the flagged
positions on or beyond e within this cell, in any order. -/
theorem one_sided_rank (w : List α) (ends : List Int) (l e t width : Int)
    (k : Nat) (nd : ends.Nodup) (hl : l ≤ e) (hw : 0 ≤ width)
    (fit : e - l + width ≤ t)
    (cell : ∀ p ∈ ends, e ≤ p ∧ p ≤ e + width)
    (flag : ∀ p ∈ ends, Flagged w t k p) :
    ends.length * k ≤ multiplicity w l e := by
  unfold multiplicity
  apply pack (offsets w) ends k
    (fun p s => decide (Diverges w (p - t) p s))
    (fun s => decide (Occurs w l e s)) nd
  · intro p hp
    exact flagged_lower (by omega) (flag p hp)
  · intro p hp s hs
    obtain ⟨_, _⟩ := cell p hp
    have hdiv := of_decide_eq_true hs
    exact decide_eq_true (restrict_occurrence hdiv.1 (by omega) hl (by omega))
  · intro p hp q hq ne s hs ht
    obtain ⟨_, _⟩ := cell p hp
    obtain ⟨_, _⟩ := cell q hq
    have h1 := of_decide_eq_true hs
    have h2 := of_decide_eq_true ht
    by_cases h : p < q
    · exact divergent_offsets_disjoint h1 (by omega) h h2
    · exact divergent_offsets_disjoint h2 (by omega) (by omega) h1

/-- Specialization to the geometric and multiplicity constants. The grid
span is at most floor(t/8), including span zero for a singleton cell.
Here L is the current physical length and M the guessed mass scale.
The hypotheses use integer products to avoid rounding M/33 down. -/
theorem grid_rank (w : List α) (ends : List Int) (l e t L : Int) (M : Nat)
    (nd : ends.Nodup) (hl : l ≤ e)
    (scale : t ≤ L ∧ L < 2 * t) (shrink : 16 * (e - l) ≤ L)
    (cell : ∀ p ∈ ends, e ≤ p ∧ p ≤ e + t / 8)
    (flag : ∀ p ∈ ends, ∃ a : Int, a + t ≤ p ∧ p - a < 2 * t ∧
      M ≤ 33 * divergentCount w a p) :
    ends.length * M ≤ 33 * multiplicity w l e := by
  let k := (M + 32) / 33
  have round : M ≤ 33 * k := by unfold k; omega
  have hf : ∀ p ∈ ends, Flagged w t k p := by
    intro p hp
    obtain ⟨a, ha, _, hcount⟩ := flag p hp
    exact ⟨a, ha, by unfold k; omega⟩
  have bound := one_sided_rank w ends l e t (t / 8) k nd hl
    (by omega) (by omega) cell hf
  calc
    ends.length * M ≤ ends.length * (33 * k) := Nat.mul_le_mul_left _ round
    _ = 33 * (ends.length * k) := Nat.mul_left_comm _ _ _
    _ ≤ 33 * multiplicity w l e := Nat.mul_le_mul_left _ bound

end L12.Offset

/- Module Tails -/
/-!
# Parallel endpoint decoding inside a fixed grid cell

`Estimator` describes threshold tests for counts of tested flags. We use
it twice, first for divergent occurrences and then for one-sided ranks.
The only use of the next interval is to prove the existence of a short
description. It is never an input to a decoding test.
-/

namespace L12.Tails

open L12.Select

variable {n d h : Nat}

/-- Values are in hundredths. Only comparisons against fixed thresholds
are charged as tests. No exact count or arithmetic on a word is assumed. -/
structure Estimator (n h : Nat) where
  value : Flags n → Input n → Nat
  accurate : ∀ S w, 97 * (retained S w).length ≤ value S w ∧
    value S w ≤ 103 * (retained S w).length
  small : ∀ {d : Nat} (S : Flags n), (∀ i, Test n d (S i)) →
    ∀ k : Nat, Test n (d + h) (fun w => value S w ≤ k)

/-- A count at least M/32 with estimates given in hundredths. -/
theorem Estimator.large (A : Estimator n h) {S : Flags n}
    (hs : ∀ i, Test n d (S i)) (M : Nat) :
    Test n (d + h + 1) (fun w => 100 * M ≤ 32 * A.value S w) := by
  by_cases hz : M = 0
  · exact ((Test.fixed True).lift (Nat.zero_le _)).congr (by intro w; simp [hz])
  apply (A.small S hs ((100 * M - 1) / 32)).neg.congr
  intro w
  omega

/-- Every suffix is taken within the flags of the same fixed cell. -/
def tail (S : Flags n) (i : Cut n) : Flags n :=
  fun j w => i.val ≤ j.val ∧ S j w

noncomputable def rank (S : Flags n) (w : Input n) (i : Cut n) :=
  (retained (tail S i) w).length

def keep (A : Estimator n h) (S : Flags n) (R : Nat) : Flags n :=
  fun i w => S i w ∧ A.value (tail S i) w ≤ 200 * R

theorem tail_test {S : Flags n} (hs : ∀ i, Test n d (S i)) (i j : Cut n) :
    Test n d (tail S i j) := by
  by_cases he : i.val ≤ j.val
  · exact (hs j).congr (by intro w; simp [tail, he])
  · exact ((Test.fixed False).lift (Nat.zero_le _)).congr (by intro w; simp [tail, he])

theorem keep_test (A : Estimator n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (R : Nat) (i : Cut n) : Test n (d + h + 1) (keep A S R i) :=
  ((hs i).lift (Nat.le_add_right _ h)).and (A.small _ (tail_test hs i) _)

theorem survive (A : Estimator n h) {S : Flags n} {R : Nat} {i : Cut n} {w : Input n}
    (flag : S i w) (hr : rank S w i ≤ R) : keep A S R i w := by
  have hu := (A.accurate (tail S i) w).2
  unfold rank at hr
  exact ⟨flag, by omega⟩

theorem survivor_rank (A : Estimator n h) {S : Flags n} {R : Nat} {i : Cut n} {w : Input n}
    (hk : keep A S R i w) : rank S w i ≤ 4 * R := by
  have hl := (A.accurate (tail S i) w).1
  have hu := hk.2
  unfold rank
  omega

private theorem filtered_length {α : Type} {xs : List α} {p q : α → Bool}
    (inc : ∀ i ∈ xs.filter p, i ∈ xs.filter q) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  have sub : ((xs.filter p).filter q).Sublist (xs.filter q) :=
    List.Sublist.filter q List.filter_sublist
  have eq := List.filter_eq_self.mpr
    (show ∀ i ∈ xs.filter p, q i = true from fun i hi => (List.mem_filter.mp (inc i hi)).2)
  rw [eq] at sub
  exact sub.length_le

/-- Use the first surviving cut. All survivors occur in its original
flag tail, regardless of how close individual estimates are to threshold. -/
theorem retained_size (A : Estimator n h) (S : Flags n) (R : Nat) (w : Input n) :
    (retained (keep A S R) w).length ≤ 4 * R := by
  have order : (retained (keep A S R) w).Pairwise (fun x y => x < y) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases he : retained (keep A S R) w with
  | nil => simp
  | cons p ps =>
    have hm : p ∈ retained (keep A S R) w := by rw [he]; exact List.mem_cons_self
    obtain ⟨i, rfl, hi⟩ := mem_retained.mp hm
    rw [he] at order
    rw [← he]
    apply Nat.le_trans _ (survivor_rank A hi)
    apply filtered_length
    intro j hj
    obtain ⟨k, rfl, hk⟩ := mem_retained.mp hj
    apply mem_val.mpr
    refine ⟨?_, hk.1⟩
    change k.val ∈ retained (keep A S R) w at hj
    rw [he] at hj
    rcases List.mem_cons.mp hj with eq | htail
    · exact Nat.le_of_eq eq.symm
    · exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 _ htail)

def output (F : List Families.Color) (A : Estimator n h) (S : Flags n)
    (R c : Nat) (i : Cut n) : Pred n :=
  decode F R c (keep A S R) i

/-- These guarantees apply to arbitrary tested flags, before any geometric
assumptions. Every code has at most one output, including on dense inputs. -/
theorem decoder (n R : Nat) (hR : 0 < R) :
    ∃ F : List Families.Color, Works n R F ∧
      ∀ (d h : Nat) (A : Estimator n h) (S : Flags n), (∀ i, Test n d (S i)) →
      (∀ c i, Test n (d + h + 3) (output F A S R c i)) ∧
      (∀ c, Test n (d + h + 4) (fun w => ∃ i, output F A S R c i w)) ∧
      (∀ w c i, output F A S R c i w → S i w ∧ rank S w i ≤ 4 * R ∧
        ∀ j, output F A S R c j w → j = i) ∧
      (∀ w i, S i w → rank S w i ≤ R → ∃ c < choices n R, output F A S R c i w) := by
  obtain ⟨F, hF⟩ := simultaneous n R hR
  refine ⟨F, hF, ?_⟩
  intro d h A S hs
  refine ⟨fun c i => decode_test (keep_test A hs R) F R c i,
    fun _ => valid_test (keep_test A hs R) _ _, ?_, ?_⟩
  · intro w c i ho
    obtain ⟨hk, uniq⟩ := hF.unique _ w c i ho
    exact ⟨hk.1, survivor_rank A hk, uniq⟩
  · intro w i hi hr
    exact (hF.cover _ w (retained_size A S R w) i).mp (survive A hi hr)

/-! ## The actual tail as input to the translation bound -/

def inCell (t g p : Nat) : Prop :=
  g * max 1 (t / 8) ≤ p ∧ p < (g + 1) * max 1 (t / 8)

theorem span {t g i j : Nat} (hi : inCell t g i) (hj : inCell t g j) :
    j ≤ i + t / 8 := by
  unfold inCell at *
  rw [Nat.succ_mul] at hj
  omega

variable {α : Type} [DecidableEq α]

/-- Every positive flag supplies some sufficiently long interval with
many genuine divergent occurrences. Intervals may vary between cuts. -/
def Witness (x : List α) (t M g : Nat) (p : Nat) : Prop :=
  inCell t g p ∧ ∃ a : Int, a + (t : Int) ≤ (p : Int) ∧ (p : Int) - a < 2 * t ∧
    M ≤ 33 * Offset.divergentCount x a p

theorem tail_bound {S : Flags n} {w : Input n} {e : Cut n} {t M g L : Nat}
    {l : Int} {x : List α}
    (hi : S e w) (hf : ∀ p, S p w → Witness x t M g p.val)
    (hl : l ≤ (e.val : Int)) (scale : t ≤ L ∧ L < 2 * t)
    (shrink : 16 * ((e.val : Int) - l) ≤ (L : Int)) :
    rank S w e * M ≤ 33 * Offset.multiplicity x l e.val := by
  let ends := (retained (tail S e) w).map (fun j : Nat => (j : Int))
  have nd : ends.Nodup :=
    List.Pairwise.map (fun j : Nat => (j : Int)) (R := fun a b => a ≠ b)
      (S := fun a b => a ≠ b) (by intro a b ne eq; exact ne (Int.ofNat_inj.mp eq))
      (retained_nodup _ _)
  have specs : ∀ z ∈ ends, ∃ i : Cut n, (i.val : Int) = z ∧ e.val ≤ i.val ∧ S i w := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, rfl, hle, hflag⟩ := mem_retained.mp hp
    exact ⟨i, rfl, hle, hflag⟩
  have hlen : ends.length = rank S w e := List.length_map _
  rw [← hlen]
  apply Offset.grid_rank x ends l e.val t L M nd hl (by omega) shrink
  · intro p hp
    obtain ⟨i, rfl, hle, hflag⟩ := specs p hp
    have hb := span (hf e hi).1 (hf i hflag).1
    omega
  · intro p hp
    obtain ⟨i, rfl, _, hflag⟩ := specs p hp
    exact (hf i hflag).2

private theorem round_up {r : Nat} (hr : 0 < r) :
    ∃ u : Nat, r ≤ 2 ^ u ∧ 2 ^ u ≤ 2 * r := by
  by_cases he : r = 1
  · exact ⟨0, by omega, by omega⟩
  have hl := Nat.log2_self_le (n := r - 1) (by omega)
  have hh := Nat.lt_log2_self (n := r - 1)
  refine ⟨(r - 1).log2 + 1, by omega, ?_⟩
  rw [Nat.pow_succ]
  omega

/-- The codebook at each positive scale is chosen before the flags,
the ambient tape, and the positions are known. -/
def Codebook (n : Nat) (F : Nat → List Families.Color) : Prop :=
  ∀ R, 0 < R → Works n R (F R)

theorem codebook (n : Nat) : ∃ F, Codebook n F := by
  have hs : ∀ R, ∃ G, 0 < R → Works n R G := by
    intro R
    by_cases hR : 0 < R
    · obtain ⟨G, hG⟩ := simultaneous n R hR
      exact ⟨G, fun _ => hG⟩
    · exact ⟨[], fun hr => False.elim (hR hr)⟩
  exact Classical.axiomOfChoice hs

/-- Existence of an independently decodable code at a dyadic scale in
the scale budget. The output does not use l, the start of the next piece. -/
theorem grid_code {F : Nat → List Families.Color} (hF : Codebook n F)
    (A : Estimator n h) {S : Flags n} {w : Input n} {e : Cut n} {t M g L b : Nat}
    {l : Int} {x : List α}
    (hi : S e w) (hf : ∀ p, S p w → Witness x t M g p.val)
    (hl : l ≤ (e.val : Int)) (scale : t ≤ L ∧ L < 2 * t)
    (shrink : 16 * ((e.val : Int) - l) ≤ (L : Int))
    (hb : 0 < b) (hm : b < 2 * M) :
    ∃ u < 4 * bits n,
      rank S w e ≤ 2 ^ u ∧ 2 ^ u ≤ 2 * rank S w e ∧ 2 ^ u ≤ 2 * (n + 1) ∧
      2 ^ u * b ≤ 132 * Offset.multiplicity x l e.val ∧
      ∃ c < choices n (2 ^ u), output (F (2 ^ u)) A S (2 ^ u) c e w := by
  have pos : 0 < rank S w e :=
    List.length_pos_of_mem (mem_val.mpr (show tail S e e w from ⟨Nat.le_refl _, hi⟩))
  have upper : rank S w e ≤ n + 1 := by
    unfold rank retained
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  obtain ⟨u, hru, hur⟩ := round_up pos
  have ulimit : 2 ^ u ≤ 2 * (n + 1) := by omega
  have hbits : u < 4 * bits n := by
    have hb' : n + 2 ≤ 2 ^ bits n := (bits_le ..).mp (Nat.le_refl _)
    have hp : 0 < bits n := Nat.succ_pos _
    have hu : u ≤ bits n + 1 := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [Nat.pow_succ]
      omega
    omega
  refine ⟨u, hbits, hru, hur, ulimit, ?_, ?_⟩
  · exact Budget.local_bound ⟨M, b, rank S w e, 2 ^ u, hb, hm, hur⟩ _
      (tail_bound hi hf hl scale shrink)
  · have htab := hF (2 ^ u) (Nat.pow_pos (by decide))
    exact (htab.cover _ w (retained_size A S (2 ^ u) w) e).mp (survive A hi hru)

/-! ## Constructing the flags from tests on the oriented tape -/

abbrev Tape (n : Nat) (α : Type) := Input n → List α

/-- A tape has at most n cells. Comparisons of two fixed physical
positions include the end marker, as in the translation argument. -/
structure Access (x : Tape n α) (d : Nat) : Prop where
  bound : ∀ w, (x w).length ≤ n
  lengthTest : ∀ z : Int, Test n d (fun w => z ≤ ((x w).length : Int))
  readTest : ∀ i j : Int, Test n d (fun w =>
    Offset.readCell (x w) i = Offset.readCell (x w) j)

/-- Index a possible occurrence by its starting cut, which is nonnegative.
Translations themselves may have either sign. -/
def copies (x : Tape n α) (a p : Cut n) : Flags n :=
  fun j w => Offset.Diverges (x w) a.val p.val ((j.val : Int) - a.val)

private theorem nodup_le {xs ys : List Int} (nd : xs.Nodup)
    (inc : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons z xs ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (inc z List.mem_cons_self)
    have hall : ∀ u ∈ xs, u ∈ s ++ t := by
      intro u hu
      have hmem := inc u (List.mem_cons_of_mem _ hu)
      rw [List.mem_append, List.mem_cons] at hmem
      rw [List.mem_append]
      rcases hmem with h | eq | h
      · exact Or.inl h
      · exact False.elim (hne (eq ▸ hu))
      · exact Or.inr h
    have lim := ih hnd hall
    rw [List.length_append] at lim
    rw [List.length_cons, List.length_append, List.length_cons]
    omega

omit [DecidableEq α] in
private theorem shifted_mem {x : Tape n α} (hx : Access x d) (a p : Cut n) (w : Input n)
    (s : Int) :
    s ∈ (retained (copies x a p) w).map (fun j : Nat => (j : Int) - a.val) ↔
    Offset.Diverges (x w) a.val p.val s := by
  constructor
  · intro hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, rfl, hi⟩ := mem_retained.mp hj
    exact hi
  · intro hs
    have occ := hs.1
    obtain ⟨_, _, _, _, _, _⟩ := occ
    have hbound := hx.bound w
    let j : Cut n := ⟨((a.val : Int) + s).toNat, by omega⟩
    have eq : (j.val : Int) - a.val = s := by change ((((a.val : Int) + s).toNat : Int) - a.val) = s; omega
    refine List.mem_map.mpr ⟨j.val, mem_val.mpr ?_, eq⟩
    unfold copies
    rw [eq]
    exact hs

theorem copies_count {x : Tape n α} (hx : Access x d) (a p : Cut n) (w : Input n) :
    (retained (copies x a p) w).length = Offset.divergentCount (x w) a.val p.val := by
  let left := (retained (copies x a p) w).map (fun j : Nat => (j : Int) - a.val)
  let right := (Offset.offsets (x w)).filter
    (fun s => decide (Offset.Diverges (x w) a.val p.val s))
  have hl : left.Nodup :=
    List.Pairwise.map (fun j : Nat => (j : Int) - a.val) (R := fun a b => a ≠ b)
      (S := fun a b => a ≠ b) (by
        intro r s ne eq
        change (r : Int) - a.val = (s : Int) - a.val at eq
        apply ne
        omega)
      (retained_nodup _ _)
  have hr : right.Nodup := List.Pairwise.filter _ (Offset.offsets_nodup _)
  have mem : ∀ s, s ∈ left ↔ s ∈ right := by
    intro s
    unfold left right
    rw [shifted_mem hx, List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => ⟨Offset.offset_mem h.1, h⟩, fun h => h.2⟩
  have len : left.length = right.length :=
    Nat.le_antisymm (nodup_le hl (fun s => (mem s).mp)) (nodup_le hr (fun s => (mem s).mpr))
  unfold left at len
  rw [List.length_map] at len
  exact len

omit [DecidableEq α] in
theorem copies_test {x : Tape n α} (hx : Access x d) (a p j : Cut n) :
    Test n (d + 3) (copies x a p j) := by
  let s : Int := (j.val : Int) - a.val
  let matchAt : Cut n → Pred n := fun i w =>
    (a.val : Int) ≤ i.val → (i.val : Int) < p.val →
    Offset.readCell (x w) i.val = Offset.readCell (x w) ((i.val : Int) + s)
  have each : ∀ i, Test n d (matchAt i) := by
    intro i
    by_cases ha : (a.val : Int) ≤ i.val
    · by_cases hp : (i.val : Int) < p.val
      · exact (hx.readTest i.val ((i.val : Int) + s)).congr
          (fun _ => ⟨fun h _ _ => h, fun h => h ha hp⟩)
      · exact ((Test.fixed True).lift (Nat.zero_le _)).congr
          (fun _ => ⟨fun _ _ hi => False.elim (hp hi), fun _ => trivial⟩)
    · exact ((Test.fixed True).lift (Nat.zero_le _)).congr
        (fun _ => ⟨fun _ hi => False.elim (ha hi), fun _ => trivial⟩)
  by_cases hap : a.val ≤ p.val
  · have limits := (hx.lengthTest p.val).and (hx.lengthTest ((p.val : Int) + s))
    have diff := (hx.readTest p.val ((p.val : Int) + s)).neg
    apply ((limits.and diff).and ((Test.all each).lift (Nat.le_succ _))).congr
    intro w
    constructor
    · rintro ⟨⟨⟨hp, hs⟩, hd⟩, hm⟩
      refine ⟨⟨by omega, by omega, hp, by omega, hs, ?_⟩, hd⟩
      intro i hi hj
      have bound := hx.bound w
      exact hm ⟨i.val, by omega⟩ hi hj
    · rintro ⟨⟨_, _, hp, _, hs, hm⟩, hd⟩
      refine ⟨⟨⟨hp, hs⟩, hd⟩, ?_⟩
      intro i lo hi
      exact hm ⟨i.val, by omega⟩ lo hi
  · apply ((Test.fixed False).lift (Nat.zero_le _)).congr
    intro w
    exact ⟨False.elim, fun ht => hap (Int.ofNat_le.mp ht.1.2.1)⟩

/-! ## The cell flag and the composite decoder -/

/-- The predicate ok checks token boundaries and the existence of a next
token, or any further restrictions on the witness intervals. -/
abbrev Allowed (n : Nat) := Cut n → Cut n → Pred n

def flags (A : Estimator n h) (x : Tape n α) (ok : Allowed n)
    (t M g : Nat) : Flags n :=
  fun p w => ∃ a : Cut n,
    ((inCell t g p.val ∧ a.val + t ≤ p.val ∧ p.val < a.val + 2 * t) ∧ ok a p w) ∧
    100 * M ≤ 32 * A.value (copies x a p) w

omit [DecidableEq α] in
theorem flags_test (A : Estimator n h) {x : Tape n α} (hx : Access x d)
    {ok : Allowed n} (hok : ∀ a p, Test n d (ok a p)) (t M g : Nat) (p : Cut n) :
    Test n (d + h + 6) (flags A x ok t M g p) := by
  rw [show d + h + 6 = d + 3 + h + 1 + 1 + 1 by omega]
  unfold flags
  apply Test.ex
  intro a
  have left := ((Test.fixed (n := n)
    (inCell t g p.val ∧ a.val + t ≤ p.val ∧ p.val < a.val + 2 * t)).lift (Nat.zero_le d)).and
      (hok a p)
  exact (left.lift (by omega : d + 1 ≤ d + 3 + h + 1)).and
    (A.large (copies_test hx a p) M)

/-- The estimate is at most 103 percent of the true number of divergent
translations. Multiplication by 32 therefore costs a factor below 33. -/
theorem flag_witness (A : Estimator n h) {x : Tape n α} (hx : Access x d)
    {ok : Allowed n} {t M g : Nat} {w : Input n} {p : Cut n}
    (hf : flags A x ok t M g p w) : Witness (x w) t M g p.val := by
  obtain ⟨a, ⟨⟨hc, ha, hp⟩, _⟩, he⟩ := hf
  have hu := (A.accurate (copies x a p) w).2
  rw [copies_count hx] at hu
  exact ⟨hc, a.val, by omega, by omega, by omega⟩

/-- The real parent edge has at least one divergent copy per twenty
occurrences. This leaves enough slack to guarantee the flag. -/
theorem actual_flag (A : Estimator n h) {x : Tape n α} (hx : Access x d)
    {ok : Allowed n} {t M g b : Nat} {w : Input n} {a e : Cut n}
    (ha : ok a e w) (cell : inCell t g e.val)
    (scale : a.val + t ≤ e.val ∧ e.val < a.val + 2 * t)
    (hm : M ≤ b) (drop : b ≤ 20 * Offset.divergentCount (x w) a.val e.val) :
    flags A x ok t M g e w := by
  have hl := (A.accurate (copies x a e) w).1
  rw [copies_count hx] at hl
  exact ⟨a, ⟨⟨cell, scale⟩, ha⟩, by omega⟩

/-- The parameters before the input and the prospective cut are fixed by
the code. There is no argument for the preceding or following endpoint. -/
def pick (F : Nat → List Families.Color) (A : Estimator n h)
    (x : Tape n α) (ok : Allowed n) (t M g R c : Nat) (i : Cut n) : Pred n :=
  output (F R) A (flags A x ok t M g) R c i

omit [DecidableEq α] in
theorem pick_test (F : Nat → List Families.Color) (A : Estimator n h)
    {x : Tape n α} (hx : Access x d) {ok : Allowed n} (hok : ∀ a p, Test n d (ok a p))
    (t M g R c : Nat) (i : Cut n) :
    Test n (d + 2 * h + 9) (pick F A x ok t M g R c i) := by
  rw [show d + 2 * h + 9 = d + h + 6 + h + 1 + 2 by omega]
  exact decode_test (keep_test A (flags_test A hx hok t M g) R) (F R) R c i

omit [DecidableEq α] in
theorem pick_valid (F : Nat → List Families.Color) (A : Estimator n h)
    {x : Tape n α} (hx : Access x d) {ok : Allowed n} (hok : ∀ a p, Test n d (ok a p))
    (t M g R c : Nat) :
    Test n (d + 2 * h + 10) (fun w => ∃ i, pick F A x ok t M g R c i w) :=
  Test.ex (pick_test F A hx hok t M g R c)

omit [DecidableEq α] in
/-- Acceptance at one cut rules out every other cut without any promise
about the input, the scale parameters, or the number of flags. -/
theorem pick_unique {F : Nat → List Families.Color} {A : Estimator n h}
    {x : Tape n α} {ok : Allowed n} {t M g R c : Nat} {i : Cut n} {w : Input n}
    (hi : pick F A x ok t M g R c i w) :
    flags A x ok t M g i w ∧ rank (flags A x ok t M g) w i ≤ 4 * R ∧
      ∀ j, pick F A x ok t M g R c j w → j = i := by
  obtain ⟨hk, hu⟩ := sound hi
  exact ⟨hk.1, survivor_rank A hk, hu⟩

/-- A true edge supplies an admissible flag. Combining the one-sided
translation estimate with the dyadic rounding and separating family
gives a code within the multiplicative budget. -/
theorem endpoint_code {F : Nat → List Families.Color} (hF : Codebook n F)
    (A : Estimator n h) {x : Tape n α} (hx : Access x d)
    {ok : Allowed n} {t M g b : Nat} {w : Input n} {a e : Cut n} {l : Int}
    (ha : ok a e w) (cell : inCell t g e.val)
    (scale : a.val + t ≤ e.val ∧ e.val < a.val + 2 * t)
    (hl : l ≤ (e.val : Int))
    (shrink : 16 * ((e.val : Int) - l) ≤ (e.val : Int) - a.val)
    (mass : M ≤ b ∧ b < 2 * M)
    (drop : b ≤ 20 * Offset.divergentCount (x w) a.val e.val) :
    ∃ u < 4 * bits n,
      2 ^ u ≤ 2 * (n + 1) ∧ 2 ^ u * b ≤ 132 * Offset.multiplicity (x w) l e.val ∧
      ∃ c < choices n (2 ^ u), pick F A x ok t M g (2 ^ u) c e w := by
  have hi := actual_flag A hx ha cell scale mass.1 drop
  obtain ⟨u, hlim, _, _, hu, hbudget, hc⟩ :=
    grid_code (L := e.val - a.val) hF A hi (fun _ => flag_witness A hx) hl
      (by omega) (by omega) (by omega : 0 < b) mass.2
  exact ⟨u, hlim, hu, hbudget, hc⟩

/-- The family is fixed once per input length. The depth allowance does
not depend on the rank scale, the chosen grid cell or the input length. -/
theorem cell_decoder (n : Nat) :
    ∃ F : Nat → List Families.Color, Codebook n F ∧
      ∀ (d h : Nat) (A : Estimator n h) (x : Tape n α) (ok : Allowed n),
      Access x d → (∀ a p, Test n d (ok a p)) →
      (∀ t M g R c i, Test n (d + 2 * h + 9) (pick F A x ok t M g R c i)) ∧
      (∀ t M g R c, Test n (d + 2 * h + 10) (fun w => ∃ i, pick F A x ok t M g R c i w)) ∧
      (∀ t M g R c i w, pick F A x ok t M g R c i w →
        ∀ j, pick F A x ok t M g R c j w → j = i) ∧
      (∀ (w : Input n) (t M g b : Nat) (a e : Cut n) (l : Int),
        ok a e w → inCell t g e.val → (a.val + t ≤ e.val ∧ e.val < a.val + 2 * t) →
        l ≤ (e.val : Int) → 16 * ((e.val : Int) - l) ≤ (e.val : Int) - a.val →
        (M ≤ b ∧ b < 2 * M) → b ≤ 20 * Offset.divergentCount (x w) a.val e.val →
        ∃ u < 4 * bits n,
          2 ^ u ≤ 2 * (n + 1) ∧ 2 ^ u * b ≤ 132 * Offset.multiplicity (x w) l e.val ∧
          ∃ c < choices n (2 ^ u), pick F A x ok t M g (2 ^ u) c e w) := by
  obtain ⟨F, hF⟩ := codebook n
  refine ⟨F, hF, ?_⟩
  intro d h A x ok hx hok
  exact ⟨pick_test F A hx hok, pick_valid F A hx hok,
    fun _ _ _ _ _ _ _ hi => (pick_unique hi).2.2,
    fun _ _ _ _ _ _ _ _ => endpoint_code hF A hx⟩


/-! ## Realizing the access interface on a fixed oriented subword -/

open OMA.S_intermediate_vpl_l12_ac0

/-- Indexing by a fixed map permits either direction and any fixed
placement of an input interval. No circuit is needed for the index map. -/
def view {m : Nat} (index : Fin m → Fin n) : Tape n Sym :=
  fun w => List.ofFn (fun i => w (index i))

private def position {m : Nat} (index : Fin m → Fin n) (i : Int) : Option (Fin n) :=
  if i < 0 then none
  else if hi : i.toNat < m then some (index ⟨i.toNat, hi⟩) else none

private theorem view_read {m : Nat} (index : Fin m → Fin n) (w : Input n) (i : Int) :
    Offset.readCell (view index w) i = (position index i).map w := by
  unfold Offset.readCell view position
  by_cases hi : i < 0
  · simp [hi]
  · by_cases hm : i.toNat < m <;> simp [hi, hm]

private theorem site_letter (i : Fin n) (s : Sym) :
    Test n 0 (fun w => w i = s) :=
  (Test.read i.val s).congr (by intro w; simp [i.isLt])

private theorem same_letter (i j : Fin n) :
    Test n 3 (fun w => w i = w j) := by
  have both (s : Sym) := (site_letter i s).and (site_letter j s)
  apply (((both .a).or (both .c)).or ((both .b1).or (both .b2))).congr
  intro w
  cases w i <;> cases w j <;> simp

theorem view_access {m : Nat} (index : Fin m → Fin n) (hm : m ≤ n) :
    Access (view index) 3 := by
  constructor
  · intro w
    simpa [view] using hm
  · intro z
    exact ((Test.fixed (z ≤ (m : Int))).lift (by decide : 0 ≤ 3)).congr
      (by intro w; simp [view])
  · intro i j
    simp only [view_read]
    cases position index i with
    | none =>
      cases position index j with
      | none => exact ((Test.fixed True).lift (by decide : 0 ≤ 3)).congr (by simp)
      | some b => exact ((Test.fixed False).lift (by decide : 0 ≤ 3)).congr (by simp)
    | some a =>
      cases position index j with
      | none => exact ((Test.fixed False).lift (by decide : 0 ≤ 3)).congr (by simp)
      | some b => exact (same_letter a b).congr (by simp)

end L12.Tails

/- Module Estimators -/
/-!
# From gap predicates to numerical estimates

A single predicate for each threshold must work at every available depth
of the flag tests. Its choice is independent of the input word. No
monotonicity of the family of predicates is needed. The chosen count is
the greatest accepted threshold or zero.

Only fixed comparisons of this mathematical value are implemented by
formulas. They are ANDs or ORs of tests at the relevant thresholds.
-/

namespace L12.Estimators

def Gaps (n h : Nat) : Prop :=
  ∀ (S : Select.Flags n) (K : Nat), 0 < K → K ≤ n+1 →
    ∃ P : Pred n, (∀ d : Nat, (∀ i, Test n d (S i)) → Test n (d+h) P) ∧
      ∀ w, (K ≤ (Select.retained S w).length → P w) ∧
        ((Select.retained S w).length * (16384 * Select.bits n ^ 2) + K ≤
          K * (16384 * Select.bits n ^ 2) → ¬ P w)

open L12.Select

variable {n d h : Nat}

abbrev B (n : Nat) := bits n ^ 2

theorem B_pos (n : Nat) : 0 < B n :=
  Nat.pow_pos (Nat.succ_pos _)

/-- Index i stands for the positive threshold i + 1. -/
noncomputable def accepts (g : Gaps n h) (S : Flags n) : Flags n :=
  fun i => Classical.choose (g S (i.val + 1) (Nat.succ_pos _) i.isLt)

theorem accepts_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (i : Cut n) : Test n (d + h) (accepts g S i) :=
  (Classical.choose_spec (g S (i.val + 1) (Nat.succ_pos _) i.isLt)).1 d hs

theorem accepts_spec (g : Gaps n h) (S : Flags n) (i : Cut n) (w : Input n) :
    (i.val + 1 ≤ (retained S w).length → accepts g S i w) ∧
    ((retained S w).length * (16384 * B n) + (i.val + 1) ≤
      (i.val + 1) * (16384 * B n) → ¬ accepts g S i w) :=
  (Classical.choose_spec (g S (i.val + 1) (Nat.succ_pos _) i.isLt)).2 w

private noncomputable def levels (g : Gaps n h) (S : Flags n) (w : Input n) : List Nat :=
  0 :: (retained (accepts g S) w).map Nat.succ

noncomputable def count (g : Gaps n h) (S : Flags n) (w : Input n) : Nat :=
  (levels g S w).max?.getD 0

private theorem levels_spec (g : Gaps n h) (S : Flags n) (w : Input n) (k : Nat) :
    k ∈ levels g S w ↔ k = 0 ∨ ∃ i, accepts g S i w ∧ k = i.val + 1 := by
  rw [levels, List.mem_cons]
  apply or_congr_right
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, rfl, hi⟩ := mem_retained.mp hj
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i.val, mem_val.mpr hi, rfl⟩

/-- If nonzero, the count is attained. All accepted levels lie below it. -/
theorem greatest (g : Gaps n h) (S : Flags n) (w : Input n) :
    (count g S w = 0 ∨ ∃ i, accepts g S i w ∧ count g S w = i.val + 1) ∧
    ∀ i, accepts g S i w → i.val + 1 ≤ count g S w := by
  have he : (levels g S w).max? = some (count g S w) := by
    unfold count
    cases hx : (levels g S w).max? with
    | none => simp [levels] at hx
    | some _ => rfl
  obtain ⟨hm, hu⟩ := List.max?_eq_some_iff.mp he
  exact ⟨(levels_spec ..).mp hm, fun i hi => hu _ ((levels_spec ..).mpr (.inr ⟨i, hi, rfl⟩))⟩

theorem count_low (g : Gaps n h) (S : Flags n) (w : Input n) :
    (retained S w).length ≤ count g S w := by
  have hlen : (retained S w).length ≤ n + 1 := by
    unfold retained
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  cases he : (retained S w).length with
  | zero => exact Nat.zero_le _
  | succ b =>
    let i : Cut n := ⟨b, by omega⟩
    exact (greatest g S w).2 i ((accepts_spec g S i w).1 (Nat.le_of_eq he.symm))

/-- All covered counts, including zero, satisfy the integral gap bound. -/
theorem count_gap (g : Gaps n h) (S : Flags n) (w : Input n) :
    count g S w * (16384 * B n) ≤
      (retained S w).length * (16384 * B n) + count g S w := by
  rcases (greatest g S w).1 with hz | ⟨i, hi, he⟩
  · rw [hz, Nat.zero_mul]
    exact Nat.zero_le _
  · rw [he]
    exact Nat.le_of_lt (Nat.lt_of_not_ge fun bad => (accepts_spec g S i w).2 bad hi)

/-- Algebraic slack for both uses of the same integer count. -/
theorem accuracy {b c D : Nat} (hd : 0 < D) (hl : b ≤ c)
    (hu : c * (16384 * D) ≤ b * (16384 * D) + c) :
    512000 * D * c ≤ 512000 * D * b + 125 * b ∧ 100 * c ≤ 103 * b := by
  have hdif : c - b ≤ D * c - D * b := by
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_left _ hd
  have hmono := Nat.mul_le_mul_left D hl
  rw [Nat.mul_comm c, Nat.mul_comm b, Nat.mul_assoc, Nat.mul_assoc] at hu
  rw [Nat.mul_assoc, Nat.mul_assoc 512000 D b]
  omega

theorem count_high (g : Gaps n h) (S : Flags n) (w : Input n) :
    512000 * B n * count g S w ≤
      512000 * B n * (retained S w).length + 125 * (retained S w).length :=
  (accuracy (B_pos n) (count_low g S w) (count_gap g S w)).1

theorem count_percent (g : Gaps n h) (S : Flags n) (w : Input n) :
    100 * count g S w ≤ 103 * (retained S w).length :=
  (accuracy (B_pos n) (count_low g S w) (count_gap g S w)).2

/-! ## Low-depth comparisons

The multiplier and comparison threshold are parameters of the formula,
so all comparisons involving the threshold index alone are constants.
-/

theorem scaled_le_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (A T : Nat) : Test n (d + h + 2) (fun w => A * count g S w ≤ T) := by
  let pass : Flags n := fun i w => accepts g S i w → A * (i.val + 1) ≤ T
  have each : ∀ i, Test n (d + h + 1) (pass i) := by
    intro i
    by_cases hsmall : A * (i.val + 1) ≤ T
    · exact ((Test.fixed True).lift (Nat.zero_le _)).congr
        (fun _ => ⟨fun _ _ => hsmall, fun _ => True.intro⟩)
    · exact (accepts_test g hs i).neg.congr
        (fun _ => ⟨fun h hi => False.elim (h hi), fun h hi => hsmall (h hi)⟩)
  apply (Test.all each).congr
  intro w
  constructor
  · intro hp
    rcases (greatest g S w).1 with hz | ⟨i, hi, he⟩
    · rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
    · rw [he]
      exact hp i hi
  · intro hmax i hi
    exact Nat.le_trans (Nat.mul_le_mul_left A ((greatest g S w).2 i hi)) hmax

theorem scaled_ge_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (A T : Nat) : Test n (d + h + 1) (fun w => T ≤ A * count g S w) := by
  by_cases hz : T = 0
  · exact ((Test.fixed True).lift (Nat.zero_le _)).congr (by intro w; simp [hz])
  let pass : Flags n := fun i w => accepts g S i w ∧ T ≤ A * (i.val + 1)
  have each : ∀ i, Test n (d + h) (pass i) := by
    intro i
    by_cases hbig : T ≤ A * (i.val + 1)
    · exact (accepts_test g hs i).congr
        (fun _ => ⟨fun hi => ⟨hi, hbig⟩, fun h => h.1⟩)
    · exact ((Test.fixed False).lift (Nat.zero_le _)).congr
        (fun _ => ⟨False.elim, fun h => hbig h.2⟩)
  apply (Test.ex each).congr
  intro w
  constructor
  · rintro ⟨i, hi, hbig⟩
    exact Nat.le_trans hbig (Nat.mul_le_mul_left A ((greatest g S w).2 i hi))
  · intro hmax
    rcases (greatest g S w).1 with he | ⟨i, hi, he⟩
    · rw [he, Nat.mul_zero] at hmax
      omega
    · rw [he] at hmax
      exact ⟨i, hi, hmax⟩

theorem count_le_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (T : Nat) : Test n (d + h + 2) (fun w => count g S w ≤ T) := by
  simpa only [Nat.one_mul] using scaled_le_test g hs 1 T

theorem count_ge_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (T : Nat) : Test n (d + h + 1) (fun w => T ≤ count g S w) := by
  simpa only [Nat.one_mul] using scaled_ge_test g hs 1 T

/-! ## Instantiating both estimate interfaces -/

/-- In hundredths, the integer count supplies the endpoint estimator. -/
noncomputable def estimator (g : Gaps n h) : Tails.Estimator n (h + 2) where
  value S w := 100 * count g S w
  accurate S w := by
    have hl := count_low g S w
    exact ⟨by omega, count_percent g S w⟩
  small S hs k := scaled_le_test g hs 100 k

/-- The same count, scaled by the denominator used in the length test. -/
noncomputable def lengthEstimate (g : Gaps n h) (S : Flags n) (w : Input n) :
    Branch.LengthEstimate (B n) (retained S w).length where
  value := 512000 * B n * count g S w
  low := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (count_low g S w)) (Nat.le_add_right _ _)
  high := by
    rw [← Nat.mul_assoc]
    exact count_high g S w

theorem length_le_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (T : Nat) : Test n (d + h + 2) (fun w => (lengthEstimate g S w).value ≤ T) :=
  scaled_le_test g hs _ _

theorem length_ge_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (T : Nat) : Test n (d + h + 1) (fun w => T ≤ (lengthEstimate g S w).value) :=
  scaled_ge_test g hs _ _

/-- Compare a fixed raw length with the estimated marked logical length. -/
theorem within_test (g : Gaps n h) {S : Flags n} (hs : ∀ i, Test n d (S i))
    (a : Nat) : Test n (d + h + 3) (fun w => Branch.Within a (lengthEstimate g S w)) := by
  have lower := length_ge_test g hs (512000 * (B n * a) - 512 * a)
  have upper := length_le_test g hs (512000 * (B n * a) + 512 * a)
  apply ((lower.lift (Nat.le_succ _)).and upper).congr
  intro w
  unfold Branch.Within
  rw [Nat.sub_le_iff_le_add]

end L12.Estimators

/- Module Edges -/
/-! Edges of a suffix path, addressed directly by physical coordinates. -/
namespace L12.Edges
open Blocks
variable {n h : Nat}

structure Seg (xs : List Bool) where
  i : Nat
  j : Nat
  ij : i ≤ j
  lim : j ≤ xs.length

variable {xs : List Bool}

def Seg.word (z : Seg xs) := slice xs z.i z.j

theorem Seg.bound (z : Seg xs) : z.i ≤ xs.length := Nat.le_trans z.ij z.lim

theorem Seg.length (z : Seg xs) : z.word.length = z.j - z.i :=
  slice_length z.lim

theorem Seg.covered (z : Seg xs) : Branch.Covered (rows xs) z.word := by
  refine ⟨xs.drop z.i, List.mem_map.mpr ⟨z.i, List.mem_range.mpr (Nat.lt_succ_of_le z.bound),
    rfl⟩,?_⟩
  rw [Branch.Begins, Seg.length, List.take_drop, Nat.add_sub_of_le z.ij]
  rfl

theorem Seg.pre (z : Seg xs) (l : Nat) (hl : z.i + l ≤ z.j) :
    z.word.take l = slice xs z.i (z.i+l) := by
  rw [Seg.word, slice, List.take_drop, List.take_take, Nat.min_eq_left hl]
  rfl

theorem Seg.sub (z : Seg xs) {p : List Bool} (hp : Branch.Begins z.word p) :
    z.i+p.length ≤ z.j ∧ slice xs z.i (z.i+p.length) = p := by
  have hl := congrArg List.length hp
  rw [List.length_take, z.length] at hl
  have le := z.ij
  have lim : z.i + p.length ≤ z.j := by omega
  rw [← z.pre _ lim]
  exact ⟨lim,hp⟩

theorem prefix_edge (z : Seg xs) {k : Nat} {b : Bool} (hi : z.i ≤ k) (hj : k < z.j)
    (hb : xs[k]? = some b) : Branch.Edge z.word (slice xs z.i k) b := by
  have lt : k < xs.length := Nat.lt_of_lt_of_le hj z.lim
  rw [Branch.Edge, Branch.Begins, List.length_append, slice_length (Nat.le_of_lt lt),
      List.length_singleton, z.pre _ (by omega), show z.i+(k-z.i+1) = k+1 by omega]
  unfold slice
  rw [List.take_add_one, hb, List.drop_append_of_le_length (by simp; omega)]
  rfl

theorem edge_at (z : Seg xs) {p : List Bool} {b : Bool} (hp : Branch.Edge z.word p b) :
    z.i+p.length < z.j ∧ xs[z.i+p.length]? = some b := by
  obtain ⟨lim,eq⟩ := z.sub hp
  rw [List.length_append,List.length_singleton] at lim
  have hj := z.lim
  have e : (slice xs z.i (z.i+(p++[b]).length))[p.length]? = some b := by
    rw [eq,List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [slice, List.getElem?_drop,List.getElem?_take_of_lt (by simp)] at e
  exact ⟨by omega,e⟩

theorem distance (s : Side) (r : Bool) {i j : Nat} (hij : i ≤ j) (hj : j ≤ xs.length) :
    pos s r xs j = pos s r xs i + (code s r (slice xs i j)).length := by
  have hh := congrArg List.length (slice_code s r xs hij)
  rw [slice_length (pos_le s r xs j)] at hh
  have u := (pos_le_iff s r xs (Nat.le_trans hij hj) hj).mpr hij
  omega

theorem end_pre (s : Side) (r : Bool) (z : Seg xs) {p : List Bool}
    (hp : Branch.Begins z.word p) :
    pos s r xs (z.i+p.length) = pos s r xs z.i + (code s r p).length := by
  obtain ⟨hi, he⟩ := z.sub hp
  rw [distance s r (show z.i ≤ z.i+p.length by omega) (Nat.le_trans hi z.lim), he]

def Edge (s : Side) (r : Bool) (t : List Cell) (a b e : Nat) (v : Bool) :=
  (a ≤ e ∧ e < b) ∧ Cut s r t e ∧ t[e]? = some (lead s r v)

theorem edge_iff (s : Side) (r : Bool) (z : Seg xs) (e : Nat) (v : Bool) :
    Edge s r (code s r xs) (pos s r xs z.i) (pos s r xs z.j) e v ↔
    ∃ p, Branch.Edge z.word p v ∧ e = pos s r xs z.i + (code s r p).length := by
  constructor
  · rintro ⟨⟨a,b⟩,he,hv⟩
    obtain ⟨k,hk,rfl⟩ := (cut_iff s r xs e).mp he
    have hi := (pos_le_iff s r xs z.bound hk).mp a
    have hj : k < z.j := by
      by_cases g : z.j ≤ k
      · have := (pos_le_iff s r xs z.lim hk).mpr g
        omega
      · omega
    rw [next_label] at hv
    have h := (label_eq s r xs[k]? (some v)).mp hv
    exact ⟨slice xs z.i k, prefix_edge z hi hj h, distance s r hi hk⟩
  · rintro ⟨p,hp,rfl⟩
    rw [← end_pre s r z hp.parent]
    obtain ⟨lim,hv⟩ := edge_at z hp
    have hj := z.lim
    refine ⟨⟨(pos_le_iff s r xs z.bound (by omega)).mpr (by omega),
      pos_lt s r xs lim hj⟩,cut_pos s r xs _,?_⟩
    rw [next_label,hv]
    rfl

def stock (n : Nat) (s : Side) (r : Bool) (m a b : Nat) : Select.Flags n :=
  fun i w => Flag s r (tape s r m (List.ofFn w)) a b i.val

theorem stock_count (s : Side) (r : Bool) (m a b : Nat) (w : Select.Input n) :
    (Select.retained (stock n s r m a b) w).length =
      tally (n+1) (Flag s r (tape s r m (List.ofFn w)) a b) := by
  classical
  unfold tally Select.retained
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro k hk
  rw [decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨i,rfl,g⟩
    exact g
  · exact fun h => ⟨⟨k,List.mem_range.mp hk⟩,rfl,h⟩

open Estimators

structure Scene (s : Side) (r : Bool) (xs : List Bool) (m : Nat) (w : Select.Input n) : Prop where
  word : tape s r m (List.ofFn w) = code s r xs

variable {s : Side} {r : Bool} {m : Nat} {w : Select.Input n}

theorem Scene.le (u : Scene s r xs m w) : (code s r xs).length ≤ n := by
  rw [← u.word,tape_length,List.length_ofFn]
  exact width_le _ _ _

theorem Scene.true_mass (u : Scene s r xs m w) (z : Seg xs) {p : List Bool}
    (hp : Branch.Begins z.word p) :
    (Select.retained (stock n s r m (pos s r xs z.i)
      (pos s r xs z.i + (code s r p).length)) w).length =
    Branch.mass (rows xs) p := by
  obtain ⟨hi,he⟩ := z.sub hp
  rw [stock_count, u.word, ← end_pre s r z hp,
      flag_mass s r xs u.le (Nat.le_add_right _ _) (Nat.le_trans hi z.lim), he]

noncomputable def Scene.estimate (u : Scene s r xs m w) (g : Gaps n h) (z : Seg xs) :
    Branch.Estimate (rows xs) := by
  classical
  let cost (p : List Bool) :=
    (estimator g).value (stock n s r m (pos s r xs z.i)
      (pos s r xs z.i + (code s r p).length)) w
  have acc (p : List Bool) (hp : Branch.Begins z.word p) :
      97 * Branch.mass (rows xs) p ≤ cost p ∧ cost p ≤ 103 * Branch.mass (rows xs) p := by
    rw [← u.true_mass z hp]
    exact (estimator g).accurate _ w
  refine ⟨fun p => if Branch.Begins z.word p then cost p else 100 * Branch.mass (rows xs) p,
    ?_, ?_⟩
  · intro p
    by_cases hp : Branch.Begins z.word p
    · simpa only [if_pos hp] using (acc p hp).1
    · simp only [if_neg hp]; omega
  · intro p
    by_cases hp : Branch.Begins z.word p
    · simpa only [if_pos hp] using (acc p hp).2
    · simp only [if_neg hp]; omega

theorem Scene.value (u : Scene s r xs m w) (g : Gaps n h) (z : Seg xs)
    {p : List Bool} (hp : Branch.Begins z.word p) :
    (u.estimate g z).value p = 100 * count g (stock n s r m (pos s r xs z.i)
      (pos s r xs z.i + (code s r p).length)) w := by
  classical
  simp only [estimate, hp, if_true]
  rfl

def crossing (strong : Bool) (u : Branch.Estimate (rows xs))
    (K : Nat) (p : List Bool) (v : Bool) : Prop :=
  if strong then Branch.Trigger u K p v else Branch.Partner u K p v

def top (strong : Bool) := if strong then 115 else 106
def bottom (strong : Bool) := if strong then 85 else 94

def Mark (g : Gaps n h) (s : Side) (r strong : Bool)
    (m a b e K : Nat) (v : Bool) : Pred n :=
  fun w => Edge s r (tape s r m (List.ofFn w)) a b e v ∧
    top strong * K ≤ 10000 * count g (stock n s r m a e) w ∧
    10000 * count g (stock n s r m a (e+(token s r v).length)) w ≤ bottom strong * K

theorem mark_test (g : Gaps n h) (s : Side) (r strong : Bool)
    (m a b e K : Nat) (v : Bool) :
    Test n (8+h+4) (Mark g s r strong m a b e K v) := by
  have edge : Test n 6 (fun w => Edge s r (tape s r m (List.ofFn w)) a b e v) :=
    ((Test.fixed _).lift (by decide : 0 ≤ 5)).and
      ((test_cut s r m e).and ((test_cell s r m e _).lift (by decide : 2 ≤ 4)))
  have small (l : Nat) : ∀ i, Test n 8 (stock n s r m a l i) :=
    fun i => test_flag s r m a l i.val
  exact (edge.lift (by omega : 6 ≤ 8+h+3)).and
    (((scaled_ge_test g (small e) _ _).lift (by omega : 8+h+1 ≤ 8+h+2)).and
      (scaled_le_test g (small _) _ _))

theorem Scene.mark (u : Scene s r xs m w) (g : Gaps n h) (z : Seg xs)
    (strong : Bool) (e K : Nat) (v : Bool) :
    Mark g s r strong m (pos s r xs z.i) (pos s r xs z.j) e K v w ↔
      ∃ p, Branch.Edge z.word p v ∧ e = pos s r xs z.i + (code s r p).length ∧
        crossing strong (u.estimate g z) K p v := by
  rw [Mark, u.word, edge_iff]
  have cross (p : List Bool) (hp : Branch.Edge z.word p v) :
      crossing strong (u.estimate g z) K p v ↔
        top strong * K ≤ 10000 * count g (stock n s r m (pos s r xs z.i)
          (pos s r xs z.i + (code s r p).length)) w ∧
        10000 * count g (stock n s r m (pos s r xs z.i)
          (pos s r xs z.i + (code s r p).length + (token s r v).length)) w ≤
          bottom strong * K := by
    have singleton : code s r [v] = token s r v := by simp [code]
    have child := u.value g z hp
    rw [code_append, singleton, List.length_append, ← Nat.add_assoc] at child
    cases strong <;> simp only [crossing,Branch.Trigger,Branch.Partner,top,bottom,
      Bool.false_eq_true,if_true,if_false,u.value g z hp.parent,child,
      ← Nat.mul_assoc]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,ha⟩
    exact ⟨p,hp,rfl,(cross p hp).mpr ha⟩
  · rintro ⟨p,hp,rfl,ha⟩
    exact ⟨⟨p,hp,rfl⟩,(cross p hp).mp ha⟩

end L12.Edges

/- Module Polynomial -/
/-!
# Polynomially many parallel tests

A single family of up to (n+2)^k tests can be combined by k levels of
bounded-size conjunctions or disjunctions. The exponent k is any fixed
natural number. Empty families and zero input length are included.
-/

namespace L12.Test

variable {n d k m : Nat}

private def pair {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a*b) :=
  ⟨j.val+i.val*b,by
    have h := Nat.mul_le_mul_right b (show i.val+1 ≤ a from i.isLt)
    rw [Nat.succ_mul] at h
    omega⟩

private theorem onto {a b : Nat} (c : Fin (a*b)) :
    ∃ i j, pair i j = c := by
  have pos : 0 < b := by
    have h := c.isLt
    by_cases e : b = 0
    · simp [e] at h
    · omega
  refine ⟨⟨c.val / b,(Nat.div_lt_iff_lt_mul pos).mpr c.isLt⟩,
    ⟨c.val % b,Nat.mod_lt _ pos⟩,?_⟩
  exact Fin.ext (Nat.mod_add_div' ..)

theorem all_pow {P : Fin ((n+2)^k) → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d+k) (fun w => ∀ i, P i w) := by
  induction k with
  | zero =>
    let z : Fin ((n+2)^0) := ⟨0,by simp⟩
    apply (h z).congr
    intro w
    refine ⟨?_,fun g => g z⟩
    intro g i
    have eq : i = z := by apply Fin.ext; change i.val = 0; have hlt : i.val < 1 := i.isLt; omega
    exact eq.symm ▸ g
  | succ k ih =>
    have block (j : Fin (n+2)) :
        Test n (d+k) (fun w => ∀ i : Fin ((n+2)^k), P (pair i j) w) :=
      ih fun i => h (pair i j)
    apply (all_fin (Nat.le_refl _) block).congr
    intro w
    constructor
    · intro g c
      obtain ⟨i,j,rfl⟩ := onto c
      exact g j i
    · exact fun g j i => g (pair i j)

theorem ex_pow {P : Fin ((n+2)^k) → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d+k) (fun w => ∃ i, P i w) := by
  induction k with
  | zero =>
    let z : Fin ((n+2)^0) := ⟨0,by simp⟩
    apply (h z).congr
    intro w
    refine ⟨fun g => ⟨z,g⟩,?_⟩
    rintro ⟨i,g⟩
    have eq : i = z := by apply Fin.ext; change i.val = 0; have hlt : i.val < 1 := i.isLt; omega
    exact eq ▸ g
  | succ k ih =>
    have block (j : Fin (n+2)) :
        Test n (d+k) (fun w => ∃ i : Fin ((n+2)^k), P (pair i j) w) :=
      ih fun i => h (pair i j)
    apply (ex_fin (Nat.le_refl _) block).congr
    intro w
    constructor
    · rintro ⟨j,i,g⟩
      exact ⟨pair i j,g⟩
    · rintro ⟨c,g⟩
      obtain ⟨i,j,rfl⟩ := onto c
      exact ⟨j,i,g⟩

theorem all_poly (hm : m ≤ (n+2)^k) {P : Fin m → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d+k) (fun w => ∀ i, P i w) := by
  let Q : Fin ((n+2)^k) → Pred n := fun i =>
    if hi : i.val < m then P ⟨i.val,hi⟩ else fun _ => True
  have tests (i : Fin ((n+2)^k)) : Test n d (Q i) := by
    unfold Q
    split
    · exact h _
    · exact (fixed True).lift (Nat.zero_le _)
  apply (all_pow tests).congr
  intro w
  constructor
  · intro g i
    have hi := g ⟨i.val,Nat.lt_of_lt_of_le i.isLt hm⟩
    simpa [Q] using hi
  · intro g i
    unfold Q
    split
    · exact g _
    · trivial

theorem ex_poly (hm : m ≤ (n+2)^k) {P : Fin m → Pred n}
    (h : ∀ i, Test n d (P i)) : Test n (d+k) (fun w => ∃ i, P i w) := by
  let Q : Fin ((n+2)^k) → Pred n := fun i =>
    if hi : i.val < m then P ⟨i.val,hi⟩ else fun _ => False
  have tests (i : Fin ((n+2)^k)) : Test n d (Q i) := by
    unfold Q
    split
    · exact h _
    · exact (fixed False).lift (Nat.zero_le _)
  apply (ex_pow tests).congr
  intro w
  constructor
  · rintro ⟨i,g⟩
    unfold Q at g
    split at g
    · exact ⟨_,g⟩
    · contradiction
  · rintro ⟨i,g⟩
    refine ⟨⟨i.val,Nat.lt_of_lt_of_le i.isLt hm⟩,?_⟩
    simpa [Q] using g

end L12.Test

/- Module Multiplicity -/
/-!
Relate signed translations on physical cells to the rows of the logical
suffix trie. A nonempty token string determines a boundary at its first
cell. A copy then also ends at a cut by the prefix property of the code.
-/

namespace L12.Multiplicity

open L12.Blocks

variable {α : Type}

private theorem read_nat (w : List α) (k : Nat) :
    Offset.readCell w k = w[k]? := by
  rw [Offset.readCell, if_neg (show ¬ (k : Int) < 0 by omega), Int.toNat_natCast]

/-- The translated start k identifies a unique signed displacement. -/
theorem occurrence_slice (w : List α) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ w.length) (k : Nat) :
    Offset.Occurs w a b ((k : Int) - a) ↔
      k + (b-a) ≤ w.length ∧ slice w a b = slice w k (k + (b-a)) := by
  constructor
  · rintro ⟨_,_,_,_,hlim,matchAt⟩
    refine ⟨by omega, ?_⟩
    apply List.ext_getElem?
    intro i
    simp only [slice,List.getElem?_drop,List.getElem?_take]
    by_cases h : a+i < b
    · rw [if_pos h,if_pos (by omega : k+i < k+(b-a))]
      have eq := matchAt ⟨a+i, by omega⟩
        (Int.ofNat_le.mpr (Nat.le_add_right a i)) (Int.ofNat_lt.mpr h)
      change Offset.readCell w (a+i : Nat) =
        Offset.readCell w (((a+i : Nat) : Int) + ((k : Int) - a)) at eq
      rw [show ((a+i : Nat) : Int) + ((k : Int) - a) = ((k+i : Nat) : Int) by omega,
        read_nat, read_nat] at eq
      exact eq
    · rw [if_neg h, if_neg (by omega : ¬ k+i < k+(b-a))]
  · rintro ⟨hk,he⟩
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    intro i lo hi
    have eq := congrArg (fun t : List α => t[i.val-a]?) he
    simp only [slice,List.getElem?_drop,List.getElem?_take] at eq
    rw [if_pos (by omega : a+(i.val-a) < b),
      if_pos (by omega : k+(i.val-a) < k+(b-a)), Nat.add_sub_of_le (by omega)] at eq
    rw [show (i.val : Int) + ((k : Int)-a) = ((k+(i.val-a) : Nat) : Int) by omega,
      read_nat,read_nat]
    exact eq

variable (s : Side) (r : Bool) (xs : List Bool)

/-- An encoded prefix decodes to a logical prefix even if the remaining cells
are given as an arbitrary tail. -/
private theorem prefix_decode {u v : List Bool} (h : code s r u <+: code s r v) :
    u <+: v := by
  obtain ⟨t,e⟩ := h
  have hdec : decode (code s r u ++ t) = decode (code s r u) ++ decode t := by
    simp [decode]
  refine ⟨decode t, ?_⟩
  have hd := congrArg decode e
  rw [hdec,decode_code,decode_code] at hd
  exact hd

private theorem end_cut {k d : Nat} {u : List Bool}
    (hk : Cut s r (code s r xs) k)
    (hd : k + d ≤ (code s r xs).length)
    (he : slice (code s r xs) k (k+d) = code s r u) :
    Cut s r (code s r xs) (k+d) := by
  obtain ⟨l,hl,rfl⟩ := (cut_iff s r xs k).mp hk
  have len := congrArg List.length he
  rw [slice_length hd,Nat.add_sub_cancel_left] at len
  rw [slice,List.drop_take,Nat.add_sub_cancel_left,drop_code] at he
  have hpre : code s r u <+: code s r (xs.drop l) := by
    rw [← he]
    exact List.take_prefix _ _
  have hlog := prefix_decode s r hpre
  have eq : pos s r xs (l+u.length) = pos s r xs l + d := by
    rw [pos,List.take_add,← List.prefix_iff_eq_take.mp hlog,code_append,
      List.length_append,← len]
    rfl
  rw [← eq]
  exact cut_pos s r xs _

/-- Every literal translation of a nonempty aligned interval respects both
cuts. For an empty interval, an interior cell would also match the empty word. -/
theorem occurs_iff {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) (k : Nat) :
    Offset.Occurs (code s r xs) (pos s r xs i) (pos s r xs j)
      ((k : Int) - pos s r xs i) ↔
    Flag s r (code s r xs) (pos s r xs i) (pos s r xs j) k := by
  have hab := pos_lt s r xs hij hj
  have hb := pos_le s r xs j
  rw [occurrence_slice _ (Nat.le_of_lt hab) hb]
  constructor
  · rintro ⟨bound,eq⟩
    have start : Cut s r (code s r xs) k := by
      refine ⟨by omega, ?_⟩
      have first := congrArg (fun t : List Cell => t[0]?) eq
      simp only [slice,List.getElem?_drop,List.getElem?_take,Nat.add_zero,
        if_pos hab,if_pos (by omega : k < k + (pos s r xs j - pos s r xs i))] at first
      rw [← first]
      exact (cut_pos s r xs i).2
    have last := end_cut s r xs start bound
      (eq.symm.trans (slice_code s r xs (Nat.le_of_lt hij)))
    exact ⟨legal_pos s r xs (Nat.le_of_lt hij) hj,
      ⟨Nat.le_add_right _ _,start,last⟩,eq⟩
  · intro h
    exact ⟨h.2.1.2.2.1,h.2.2⟩

theorem diverges_iff {i j : Nat} (hij : i < j) (hj : j < xs.length) (k : Nat) :
    Offset.Diverges (code s r xs) (pos s r xs i) (pos s r xs j)
      ((k : Int) - pos s r xs i) ↔
    DivFlag s r (code s r xs) (pos s r xs i) (pos s r xs j) k := by
  have hab := pos_lt s r xs hij (Nat.le_of_lt hj)
  have hb := (pos_inside s r xs (Nat.le_of_lt hj)).mpr hj
  have shift : (pos s r xs j : Int) + ((k : Int) - pos s r xs i) =
      ((k + (pos s r xs j - pos s r xs i) : Nat) : Int) := by omega
  rw [Offset.Diverges, occurs_iff s r xs hij (Nat.le_of_lt hj), shift,
    read_nat,read_nat,DivFlag,Blocks.Diverges,and_iff_right hb]
  rfl


/-! ## Bijection between signed offsets and physical starts -/

private theorem nodup_le {u v : List Int} (hu : u.Nodup)
    (h : ∀ a ∈ u, a ∈ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons a u ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hu
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    have tail : ∀ b ∈ u, b ∈ p ++ q := by
      intro b hb
      have hm := h b (List.mem_cons_of_mem a hb)
      rw [List.mem_append, List.mem_cons] at hm
      rw [List.mem_append]
      rcases hm with h | e | h
      · exact Or.inl h
      · exact False.elim (hne (e ▸ hb))
      · exact Or.inr h
    have bound := ih hn tail
    rw [List.length_append] at bound
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

private theorem same_size {u v : List Int} (hu : u.Nodup) (hv : v.Nodup)
    (h : ∀ a, a ∈ u ↔ a ∈ v) : u.length = v.length :=
  Nat.le_antisymm (nodup_le hu (fun a => (h a).mp)) (nodup_le hv (fun a => (h a).mpr))

private theorem translated_count (w : List α) (a : Nat)
    (P : Int → Prop) [DecidablePred P] (Q : Nat → Prop)
    (bounds : ∀ z, P z → z ∈ Offset.offsets w ∧ 0 ≤ (a : Int) + z ∧
      (a : Int) + z ≤ (w.length : Int))
    (eq : ∀ k : Nat, P ((k : Int)-a) ↔ Q k) :
    ((Offset.offsets w).filter (fun z => decide (P z))).length = tally (w.length+1) Q := by
  classical
  let src := (Offset.offsets w).filter (fun z => decide (P z))
  let starts := (List.range (w.length+1)).filter (fun i => decide (Q i))
  let dst := starts.map (fun i : Nat => (i : Int) - a)
  have left : src.Nodup := List.Pairwise.filter _ (Offset.offsets_nodup _)
  have right : dst.Nodup := List.Pairwise.map (fun i : Nat => (i : Int)-a)
    (R := fun i j => i ≠ j) (S := fun i j => i ≠ j)
    (by
      intro i j ne e
      change (i : Int) - a = (j : Int) - a at e
      apply ne
      omega)
    (List.Pairwise.filter _ List.nodup_range)
  have mem : ∀ z, z ∈ src ↔ z ∈ dst := by
    intro z
    simp only [src, dst, starts, List.mem_filter, List.mem_map,List.mem_range,
      decide_eq_true_iff]
    constructor
    · rintro ⟨_,hz⟩
      obtain ⟨_,lo,hi⟩ := bounds _ hz
      have he : ((((a : Int) + z).toNat : Int) - a) = z := by omega
      refine ⟨((a : Int) + z).toNat,⟨by omega,?_⟩,he⟩
      rw [← eq, he]
      exact hz
    · rintro ⟨k,⟨_,hk⟩,rfl⟩
      have hh := (eq k).mpr hk
      exact ⟨(bounds _ hh).1,hh⟩
  have len := same_size left right mem
  unfold dst at len
  rw [List.length_map] at len
  exact len

/-- Literal occurrence multiplicity of a positive-width encoded interval. -/
theorem multiplicity {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    Offset.multiplicity (code s r xs) (pos s r xs i) (pos s r xs j) =
      Branch.mass (rows xs) (slice xs i j) := by
  rw [← flag_mass s r xs (Nat.le_refl _) (Nat.le_of_lt hij) hj]
  apply translated_count (code s r xs) (pos s r xs i)
    (Offset.Occurs _ (pos s r xs i) (pos s r xs j)) _ _ (occurs_iff s r xs hij hj)
  intro z hz
  refine ⟨Offset.offset_mem hz, hz.2.2.2.1, ?_⟩
  obtain ⟨_,_,_,_,_,_⟩ := hz
  omega

/-- Termination belongs to the divergent side of the branch. -/
theorem divergentCount {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    Offset.divergentCount (code s r xs) (pos s r xs i) (pos s r xs j) =
      Branch.mass (rows xs) (slice xs i j) -
        Branch.mass (rows xs) (slice xs i j ++ [xs[j]]) := by
  rw [← divergence_mass s r xs (Nat.le_refl _) (Nat.le_of_lt hij) hj]
  apply translated_count (code s r xs) (pos s r xs i)
    (Offset.Diverges _ (pos s r xs i) (pos s r xs j)) _ _ (diverges_iff s r xs hij hj)
  intro z hz
  refine ⟨Offset.offset_mem hz.1,hz.1.2.2.2.1,?_⟩
  obtain ⟨_,_,_,_,_,_⟩ := hz.1
  omega


/-! ## Reflection of the physical tape -/

private theorem read_reflected (w : List α) (i : Int) (h0 : 0 ≤ i) (hi : i < w.length) :
    Offset.readCell w.reverse i = Offset.readCell w ((w.length : Int) - 1 - i) := by
  rw [Offset.readCell, Offset.readCell, if_neg (by omega : ¬ i < 0),
    if_neg (by omega : ¬ (w.length : Int) - 1 - i < 0),
    List.getElem?_reverse (by omega)]
  rw [show w.length - 1 - i.toNat = ((w.length : Int)-1-i).toNat by omega]

theorem occurrence_reverse {w : List α} {a b z : Int} (h : Offset.Occurs w a b z) :
    Offset.Occurs w.reverse ((w.length : Int)-b) ((w.length : Int)-a) (-z) := by
  obtain ⟨ha,hab,hb,lo,hi,agree⟩ := h
  refine ⟨by omega,by omega,by rw [List.length_reverse]; omega,by omega,
    by rw [List.length_reverse]; omega,?_⟩
  intro i left right
  have ilim : i.val < w.length := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq List.length_reverse)
  rw [read_reflected w _ (by omega) (by omega), read_reflected w _ (by omega) (by omega)]
  let j : Fin w.length := ⟨w.length-1-i.val,by omega⟩
  have hj : (j.val : Int) = (w.length : Int) - 1 - i.val := by dsimp [j]; omega
  have eq := agree j (by omega) (by omega)
  rw [hj] at eq
  rw [show (w.length : Int) - 1 - ((i.val : Int) + -z) =
      (w.length : Int) - 1 - i.val + z by omega]
  exact eq

/-- Reversing both the whole tape and its reference interval negates the
translation, a bijection valid even for overlapping copies. -/
theorem multiplicity_reverse [DecidableEq α] (w : List α) (a b : Int) :
    Offset.multiplicity w.reverse ((w.length : Int)-b) ((w.length : Int)-a) =
      Offset.multiplicity w a b := by
  let starts (v : List α) (l e : Int) :=
    (Offset.offsets v).filter (fun z => decide (Offset.Occurs v l e z))
  have nd (v : List α) (l e : Int) : (starts v l e).Nodup :=
    List.Pairwise.filter _ (Offset.offsets_nodup _)
  have mem (v : List α) (l e z : Int) : z ∈ starts v l e ↔ Offset.Occurs v l e z := by
    simp only [starts,List.mem_filter,decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨Offset.offset_mem h,h⟩⟩
  have right : ((starts w a b).map Neg.neg).Nodup :=
    List.Pairwise.map Neg.neg (R := fun i j : Int => i ≠ j) (S := fun i j => i ≠ j)
      (fun _ _ ne eq => ne (Int.neg_inj.mp eq)) (nd w a b)
  have eq : ∀ z : Int, z ∈ starts w.reverse ((w.length : Int)-b) ((w.length : Int)-a)
      ↔ z ∈ (starts w a b).map Neg.neg := by
    intro z
    rw [mem,List.mem_map]
    constructor
    · intro h
      refine ⟨-z,(mem _ _ _ _).mpr ?_, Int.neg_neg _⟩
      have back := occurrence_reverse h
      rw [List.reverse_reverse,List.length_reverse,
        show (w.length : Int) - ((w.length : Int) - a) = a by omega,
        show (w.length : Int) - ((w.length : Int) - b) = b by omega] at back
      exact back
    · rintro ⟨u,hu,rfl⟩
      exact occurrence_reverse ((mem _ _ _ _).mp hu)
  have sizes := same_size (nd _ _ _) right eq
  rw [List.length_map] at sizes
  exact sizes

theorem code_reverse_mass {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    Offset.multiplicity (code s r xs).reverse
      (((code s r xs).length : Int) - pos s r xs j)
      (((code s r xs).length : Int) - pos s r xs i) =
      Branch.mass (rows xs) (slice xs i j) := by
  rw [multiplicity_reverse, multiplicity s r xs hij hj]

theorem reverse_code : code s (!r) xs.reverse = (code s r xs).reverse := by
  cases r with
  | false => exact code_reverse s xs
  | true =>
    have h := code_reverse s xs.reverse
    rw [List.reverse_reverse] at h
    change code s false xs.reverse = (code s true xs).reverse
    rw [h,List.reverse_reverse]

theorem reverse_pos {i : Nat} (hi : i ≤ xs.length) :
    pos s (!r) xs.reverse (xs.length-i) = (code s r xs).length - pos s r xs i := by
  rw [pos,List.take_reverse,Nat.sub_sub_self hi,reverse_code,List.length_reverse,
    ← drop_code s r xs i,List.length_drop]

/-- The same reference has equal multiplicity after reversing the directed
logical word and its physical tokenization. -/
theorem reversed_mass {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    Offset.multiplicity (code s (!r) xs.reverse)
      (pos s (!r) xs.reverse (xs.length-j))
      (pos s (!r) xs.reverse (xs.length-i)) =
      Branch.mass (rows xs) (slice xs i j) := by
  rw [reverse_pos s r xs hj, reverse_pos s r xs (by omega : i ≤ xs.length),
    reverse_code, Int.ofNat_sub (pos_le s r xs j), Int.ofNat_sub (pos_le s r xs i),
    code_reverse_mass s r xs hij hj]

theorem logical_reverse {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    Branch.mass (rows xs.reverse) (slice xs.reverse (xs.length-j) (xs.length-i)) =
      Branch.mass (rows xs) (slice xs i j) := by
  have lim : xs.length-i ≤ xs.reverse.length := by simp
  rw [← multiplicity .raw true xs.reverse (by omega : xs.length-j < xs.length-i) lim]
  exact reversed_mass .raw false xs hij hj

/-! ## The concrete access interface for endpoint selection -/

variable {n : Nat}

def inputTape (m : Nat) : Tails.Tape n Cell :=
  fun w => tape s r m (List.ofFn w)

private theorem single (w : List Cell) (a : Nat) : slice w a (a+1) = w[a]?.toList := by
  simp only [slice,List.drop_take,Nat.add_sub_cancel_left,List.take_one,
    List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero]

private def index (N : Nat) (i : Int) : Nat := if i < 0 then N else i.toNat

private theorem read_index (w : List Cell) (i : Int) :
    Offset.readCell w i = w[index w.length i]? := by
  by_cases hi : i < 0 <;> simp [Offset.readCell,index,hi]

theorem access (n m : Nat) : Tails.Access (inputTape (n := n) s r m) 6 := by
  constructor
  · intro w
    simpa [inputTape] using width_le s n m
  · intro z
    simp only [inputTape,tape_length,List.length_ofFn]
    exact (Test.fixed _).lift (by decide)
  · intro i j
    let p := index (width s n m) i
    let q := index (width s n m) j
    apply (test_equal s r m p (p+1) q (q+1)).congr
    intro w
    simp only [inputTape,Equal,single,read_index,tape_length,List.length_ofFn]
    change _ ↔ (tape s r m (List.ofFn w))[p]? = (tape s r m (List.ofFn w))[q]?
    constructor
    · intro h
      simpa only [Option.head?_toList] using congrArg List.head? h
    · intro h
      exact congrArg Option.toList h

/-- The witness is a positive interval between cuts with a next token. -/
def allowed (m : Nat) : Tails.Allowed n :=
  fun a b w => a.val < b.val ∧ b.val < (inputTape s r m w).length ∧
    Legal s r (inputTape s r m w) a.val b.val

theorem allowed_test (m : Nat) (a b : Select.Cut n) : Test n 6 (allowed s r m a b) := by
  by_cases h : a.val < b.val ∧ b.val < width s n m
  · exact (test_legal s r m a.val b.val).congr (by
      intro w
      simp only [allowed,inputTape,tape_length,List.length_ofFn,h.1,h.2,true_and])
  · apply ((Test.fixed False).lift (by decide)).congr
    intro w
    constructor
    · exact False.elim
    · intro he
      apply h
      exact ⟨he.1,by simpa [inputTape] using he.2.1⟩


/-! ## A decoder step measured in logical trie masses -/

theorem pick_test {h : Nat} (F : Nat → List Families.Color) (A : Tails.Estimator n h)
    (m t M g R c : Nat) (i : Select.Cut n) :
    Test n (6 + 2*h + 9)
      (Tails.pick F A (inputTape s r m) (allowed s r m) t M g R c i) :=
  Tails.pick_test F A (access s r n m) (allowed_test s r m) t M g R c i

/-- A branch comparison at [i,j) yields a code for j. The next pattern
[l,j) is read in reverse. Only the proof uses l. -/
theorem partner_code {h : Nat} {F : Nat → List Families.Color}
    (hF : Tails.Codebook n F) (A : Tails.Estimator n h)
    {w : Select.Input n} {m t M g i j l k : Nat} {a e : Select.Cut n}
    {u : Branch.Estimate (rows xs)}
    (wire : inputTape s r m w = code s r xs)
    (start : a.val = pos s r xs i) (stop : e.val = pos s r xs j)
    (hij : i < j) (hj : j < xs.length) (hlj : l < j)
    (branch : Branch.Partner u k (slice xs i j) xs[j])
    (cell : Tails.inCell t g e.val)
    (scale : a.val + t ≤ e.val ∧ e.val < a.val + 2*t)
    (shrink : 16 * ((e.val : Int) - pos s r xs l) ≤ (e.val : Int) - a.val)
    (mass : M ≤ Branch.mass (rows xs) (slice xs i j) ∧
      Branch.mass (rows xs) (slice xs i j) < 2*M) :
    ∃ z < 4 * Select.bits n, 2^z ≤ 2 * (n+1) ∧
      2^z * Branch.mass (rows xs) (slice xs i j) ≤
        132 * Branch.mass (rows xs.reverse) (slice xs.reverse (xs.length-j) (xs.length-l)) ∧
      ∃ c < Select.choices n (2^z),
        Tails.pick F A (inputTape s r m) (allowed s r m) t M g (2^z) c e w := by
  have ok : allowed s r m a e w := by
    rw [allowed,wire,start,stop]
    exact ⟨pos_lt s r xs hij (Nat.le_of_lt hj),
      (pos_inside s r xs (Nat.le_of_lt hj)).mpr hj,
      legal_pos s r xs (Nat.le_of_lt hij) (Nat.le_of_lt hj)⟩
  have lim : (pos s r xs l : Int) ≤ (e.val : Int) := by
    rw [stop]
    exact Int.ofNat_le.mpr (Nat.le_of_lt (pos_lt s r xs hlj (Nat.le_of_lt hj)))
  have drop : Branch.mass (rows xs) (slice xs i j) ≤
      20 * Offset.divergentCount (inputTape s r m w) a.val e.val := by
    rw [wire,start,stop,divergentCount s r xs hij hj]
    have hd := branch.diverges
    unfold Branch.Diverges at hd
    omega
  obtain ⟨z,hz,hb,hr,hc⟩ :=
    Tails.endpoint_code hF A (access s r n m) ok cell scale lim shrink mass drop
  rw [wire,stop,multiplicity s r xs hlj (Nat.le_of_lt hj)] at hr
  rw [logical_reverse xs hlj (Nat.le_of_lt hj)]
  exact ⟨z,hz,hb,hr,hc⟩

end L12.Multiplicity

/- Module Pair -/
namespace L12.Pair
open Edges Blocks Estimators
variable {n h : Nat}

structure Span where
  side : Side
  a : Nat
  b : Nat

def piece {xs : List Bool} (s : Side) (r : Bool) (z : Seg xs) : Span :=
  ⟨s,pos s r xs z.i,pos s r xs z.j⟩

def Fit (X Y : Span) (e f : Nat) :=
  e-X.a ≤ 2*(f-Y.a) ∧ f-Y.a ≤ 2*(e-X.a)

def Short (n : Nat) (X : Span) (e : Nat) :=
  X.a < e ∧ 16*B n*(e-X.a) ≤ X.b-X.a

abbrev Level (n : Nat) := Fin (20 * Select.bits n)

def offer (g : Gaps n h) (m : Nat) (r : Bool) (X : Span)
    (high : Bool) (k : Level n) (e : Nat) (v : Bool) : Pred n :=
  Mark g X.side r high m X.a X.b e (Branch.grid k.val) v

def Respond (g : Gaps n h) (m : Nat) (r : Bool) (X Y : Span) : Pred n :=
  fun w => ∀ k : Level n, ∀ e : Select.Cut n, ∀ v : Bool,
    offer g m r X true k e.val v w →
    ∃ f : Select.Cut n, offer g m r Y false k f.val v w ∧ Fit X Y e.val f.val

def Hand (g : Gaps n h) (m : Nat) (r : Bool) (X Y : Span) (e f : Nat) : Pred n :=
  fun w => (Short n X e ∧ Short n Y f ∧ Fit X Y e f) ∧
    ∃ k : Level n, ∃ v : Bool,
      offer g m r X true k e v w ∧ offer g m r Y false k f v w

theorem levels (n : Nat) : 20 * Select.bits n ≤ (n+2)^6 := by
  have hi : Select.bits n ≤ n+2 := Nat.succ_le_succ (Nat.log2_le_self _)
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.le_trans (by decide : 20 ≤ 2^5)
    (Nat.pow_le_pow_left (by omega) _)) hi

theorem both {P : Bool → Pred n} {d : Nat} (t : ∀ i, Test n d (P i)) :
    Test n (d+1) (fun w => ∀ i, P i w) := by
  apply ((t false).and (t true)).congr
  intro w
  exact ⟨fun u b => by cases b; exact u.1; exact u.2,fun h => ⟨h false,h true⟩⟩

theorem either {P : Bool → Pred n} {d : Nat} (t : ∀ i, Test n d (P i)) :
    Test n (d+1) (fun w => ∃ i, P i w) := by
  apply ((t false).or (t true)).congr
  intro w
  constructor
  · exact fun u => u.elim (fun f => ⟨false,f⟩) (fun f => ⟨true,f⟩)
  · rintro ⟨b,v⟩
    cases b
    · exact .inl v
    · exact .inr v

theorem offer_test (g : Gaps n h) (m : Nat) (r : Bool) (X : Span)
    (high : Bool) (k : Level n) (e : Nat) (v : Bool) :
    Test n (8+h+4) (offer g m r X high k e v) :=
  mark_test g _ _ _ _ _ _ _ _ _

theorem resp_test (g : Gaps n h) (m : Nat) (r : Bool) (X Y : Span) :
    Test n (8+h+15) (Respond g m r X Y) := by
  unfold Respond
  apply Test.all_poly (levels n)
  intro k
  apply Test.all
  intro e
  apply both
  intro v
  have tgt := Test.ex (fun f : Select.Cut n =>
    (offer_test g m r Y false k f.val v).and ((Test.fixed (Fit X Y e.val f.val)).lift (Nat.zero_le _)))
  have src := (offer_test g m r X true k e.val v).neg
  apply ((src.lift (by omega : 8+h+4+1 ≤ 8+h+4+1+1)).or tgt).congr
  intro w
  exact ⟨fun u hx => u.elim (fun nh => False.elim (nh hx)) id, fun f =>
    (Classical.em _).elim (fun p => Or.inr (f p)) (fun np => Or.inl np)⟩

theorem hand_test (g : Gaps n h) (m : Nat) (r : Bool) (X Y : Span) (e f : Nat) :
    Test n (8+h+13) (Hand g m r X Y e f) := by
  unfold Hand
  apply Test.and
  · exact (Test.fixed _).lift (Nat.zero_le _)
  apply Test.ex_poly (levels n)
  intro k
  apply either
  intro v
  exact (offer_test g m r X true k e v).and (offer_test g m r Y false k f v)

variable {xs : List Bool} {s t : Side} {m : Nat} {r : Bool} {w : Select.Input n}

def widthOf (s : Side) (r : Bool) : Branch.Width Bool where
  size x := (code s r x).length
  lo x := by
    induction x with
    | nil => exact Nat.le_refl _
    | cons b x ih =>
      change (b :: x).length ≤ (token s r b ++ code s r x).length
      have ht : 1 ≤ (token s r b).length := by cases s <;> cases r <;> cases b <;> decide
      rw [List.length_append,List.length_cons]
      omega
  hi x := by
    induction x with
    | nil => exact Nat.le_refl _
    | cons b x ih =>
      change (token s r b ++ code s r x).length ≤ 2*(b :: x).length
      have ht : (token s r b).length ≤ 2 := by cases s <;> cases r <;> cases b <;> decide
      rw [List.length_append,List.length_cons]
      omega

def endAt (s : Side) (r : Bool) (x : Seg xs) (p : List Bool) :=
  pos s r xs x.i + (code s r p).length

theorem fits (x y : Seg xs) (p q : List Bool) :
    Fit (piece s r x) (piece t r y) (endAt s r x p) (endAt t r y q) ↔
      Branch.Comparable (widthOf s r) (widthOf t r) p q := by
  simp only [Fit, piece, endAt, Nat.add_sub_cancel_left, Branch.Comparable, widthOf]

theorem endpoint (u : Scene s r xs m w) (x : Seg xs) {p : List Bool} {v : Bool}
    (hp : Branch.Edge x.word p v) :
    endAt s r x p < pos s r xs x.j ∧ endAt s r x p ≤ n := by
  have ht := pos_lt s r xs (edge_at x hp).1 x.lim
  rw [end_pre s r x hp.parent] at ht
  exact ⟨ht, Nat.le_trans (Nat.le_of_lt ht) (Nat.le_trans (pos_le s r xs _) u.le)⟩

theorem offers (u : Scene s r xs m w) (g : Gaps n h) (x : Seg xs)
    (high : Bool) (k : Level n) (e : Nat) (v : Bool) :
    offer g m r (piece s r x) high k e v w ↔
    ∃ p, Branch.Edge x.word p v ∧ e = endAt s r x p ∧
      crossing high (u.estimate g x) (Branch.grid k.val) p v :=
  u.mark g x high e _ v

theorem answer (u : Scene s r xs m w) (v : Scene t r xs m w)
    (g : Gaps n h) (x y : Seg xs) (eq : x.word = y.word) :
    Respond g m r (piece s r x) (piece t r y) w := by
  intro k e b ht
  obtain ⟨p,hp,ee,tr⟩ := (offers u g x true k _ b).mp ht
  have hq : Branch.Edge y.word p b := eq ▸ hp
  have pk : Branch.Trigger (u.estimate g x) (Branch.grid k.val) p b := tr
  have hf := (endpoint v y hq).2
  refine ⟨⟨endAt t r y p,Nat.lt_succ_of_le hf⟩,?_,?_⟩
  · exact (offers v g y false k _ b).mpr ⟨p,hq,rfl,pk.partner _⟩
  · rw [ee]
    exact (fits x y p p).mpr (Branch.comparable_same _ _ p)

theorem limits (x : Seg xs) (p : List Bool) :
    Short n (piece s r x) (endAt s r x p) ↔
    0 < p.length ∧ 16*B n*(widthOf s r).size p ≤ (widthOf s r).size x.word := by
  have eq : pos s r xs x.j - pos s r xs x.i = (code s r x.word).length := by
    rw [distance s r x.ij x.lim, Nat.add_sub_cancel_left]
    rfl
  have lo := (widthOf s r).lo p
  have hi := (widthOf s r).hi p
  change p.length ≤ (code s r p).length at lo
  change (code s r p).length ≤ 2*p.length at hi
  simp only [Short,piece,endAt,Nat.add_sub_cancel_left,eq,widthOf]
  omega

def Pick (g : Gaps n h) (m : Nat) (r : Bool) (X Y : Span) (e f : Nat) : Pred n :=
  fun w => Hand g m r X Y e f w ∨ Hand g m r Y X f e w

structure Evidence (s t : Side) (r : Bool) (n : Nat) (x y : Seg xs) (e f : Nat)
    (p q : List Bool) (b : Bool) : Prop where
  first : Branch.Edge x.word p b
  second : Branch.Edge y.word q b
  left : e = endAt s r x p
  right : f = endAt t r y q
  lhs : Short n (piece s r x) e
  rhs : Short n (piece t r y) f
  same : x.word = y.word → p = q
  drop₁ : Branch.Diverges (rows xs) p b
  drop₂ : Branch.Diverges (rows xs) q b

theorem explained (u : Scene s r xs m w) (v : Scene t r xs m w)
    (g : Gaps n h) (x y : Seg xs) {e f : Nat}
    (move : Hand g m r (piece s r x) (piece t r y) e f w) :
    ∃ p q b, Evidence s t r n x y e f p q b := by
  obtain ⟨⟨sx,sy,_⟩,k,b,ha,hb⟩ := move
  obtain ⟨p,hp,ee,tr⟩ := (offers u g x true k e b).mp ha
  obtain ⟨q,hq,ef,pt⟩ := (offers v g y false k f b).mp hb
  have trig : Branch.Trigger (u.estimate g x) (Branch.grid k.val) p b := tr
  have next : Branch.Partner (v.estimate g y) (Branch.grid k.val) q b := pt
  have part := trig.partner (u.estimate g x)
  refine ⟨p,q,b,hp,hq,ee,ef,sx,sy,?_,part.diverges,next.diverges⟩
  intro eq
  have positive : 0 < Branch.grid k.val := Nat.lt_of_lt_of_le (by decide) (Branch.grid_min _)
  have hq' : Branch.Edge x.word q b := eq.symm ▸ hq
  exact (part.unique next positive hp hq').1

theorem explain (u : Scene s r xs m w) (v : Scene t r xs m w)
    (g : Gaps n h) (x y : Seg xs) {e f : Nat}
    (move : Pick g m r (piece s r x) (piece t r y) e f w) :
    ∃ p q b, Evidence s t r n x y e f p q b := by
  rcases move with a|a
  · exact explained u v g x y a
  · obtain ⟨q,p,b,H⟩ := explained v u g y x a
    exact ⟨p,q,b,H.second,H.first,H.right,H.left,H.rhs,H.lhs,
      fun eq => (H.same eq.symm).symm,H.drop₂,H.drop₁⟩

theorem force (u : Scene s r xs m w) (v : Scene t r xs m w)
    (g : Gaps n h) (x y : Seg xs)
    (resp : Respond g m r (piece s r x) (piece t r y) w)
    (wit : Branch.Witness (u.estimate g x) (v.estimate g y) (widthOf s r) (widthOf t r)
      (Select.bits n) (B n) x.word y.word) :
    ∃ (e f : Select.Cut n) (p q : List Bool) (b : Bool),
      Hand g m r (piece s r x) (piece t r y) e.val f.val w ∧
      Branch.Edge x.word p b ∧ Branch.Edge y.word q b ∧
      e.val = endAt s r x p ∧ f.val = endAt t r y q ∧ Branch.Nested p.reverse q.reverse := by
  obtain ⟨k,p,b,hi,ep,tr,_,go⟩ := wit
  let level : Level n := ⟨k,hi⟩
  let e : Select.Cut n := ⟨endAt s r x p,Nat.lt_succ_of_le (endpoint u x ep).2⟩
  have ha := (offers u g x true level e.val b).mpr ⟨p,ep,rfl,tr⟩
  obtain ⟨f,hf,fit⟩ := resp level e b ha
  obtain ⟨q,eq,ef,pt⟩ := (offers v g y false level f.val b).mp hf
  have comp := (fits (s:=s) (t:=t) (r:=r) x y p q).mp (by rw [← ef]; exact fit)
  obtain ⟨⟨z,hz,nest⟩,lp,lq,sp,sq⟩ := (go q b eq pt).2 rfl comp
  have lhs : Short n (piece s r x) e.val := (limits x p).mpr ⟨lp,sp⟩
  have rhs : Short n (piece t r y) f.val := by
    rw [ef]
    exact (limits y q).mpr ⟨lq,sq⟩
  exact ⟨e,f,p,q,b,⟨⟨lhs,rhs,fit⟩,level,b,ha,hf⟩,ep,eq,rfl,ef,z,hz,Or.inl nest⟩

end L12.Pair

/- Module Machine -/
namespace L12.Parallel

structure Machine (n : Nat) where
  stop : Bool → Nat → Nat → Nat → Nat → Pred n
  step : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Pred n

variable {n : Nat}
inductive Runs (M : Machine n) (W Z : Nat) (w : Select.Input n) :
    Bool → Nat → Nat → Nat → Nat → List (Select.Cut n) → List (Select.Cut n) → Prop where
  | stop {r : Bool} {a b c d : Nat} (halt : M.stop r a b c d w) :
      Runs M W Z w r a b c d [] []
  | step {r : Bool} {a b c d : Nat} {e f : Select.Cut n}
      {l t : List (Select.Cut n)}
      (move : M.step r a b c d e.val f.val w)
      (tail : Runs M W Z w (!r) (W-e.val) (W-a) (Z-f.val) (Z-c) l t) :
      Runs M W Z w r a b c d (e::l) (f::t)

end L12.Parallel

/- Module Count -/
/-!
# Counting the nonuniform codes for one tape

A scale tuple fixes one length, mass and rounded rank scale for each
nonfinal endpoint. The final endpoint is literal. Grid branching may
depend on the previous cell. This section proves an explicit polynomial
bound on the number of codes, given the local grid and map fanouts and
the rank-product filter. Families supplies the separating maps.
-/
namespace L12.Count

structure Level where
  t : Nat
  R : Nat
  grid : Nat
  maps : Nat
  pos : 0 < t

def Costs (L : Nat) : Nat → List Level → Prop
  | _, [] => True
  | prev, a :: xs =>
    a.grid * a.t ≤ 64 * prev ∧ a.maps ≤ 256 * L * a.R^3 ∧ Costs L a.t xs

def ranks : List Level → Nat
  | [] => 1
  | a :: xs => a.R * ranks xs

def grids : List Level → Nat
  | [] => 1
  | a :: xs => a.grid * grids xs

def maps : List Level → Nat
  | [] => 1
  | a :: xs => a.maps * maps xs

theorem grid_budget (L prev : Nat) (xs : List Level)
    (hp : 0 < prev) (h : Costs L prev xs) :
    grids xs ≤ 64 ^ xs.length * prev := by
  induction xs generalizing prev with
  | nil => simp [grids]; omega
  | cons a xs ih =>
    obtain ⟨hg, _, hs⟩ := h
    rw [grids, List.length_cons, Nat.pow_succ]
    calc
      _ ≤ a.grid * (64 ^ xs.length * a.t) :=
        Nat.mul_le_mul_left _ (ih a.t a.pos hs)
      _ = 64 ^ xs.length * (a.grid * a.t) := Nat.mul_left_comm _ _ _
      _ ≤ 64 ^ xs.length * (64 * prev) := Nat.mul_le_mul_left _ hg
      _ = _ := (Nat.mul_assoc ..).symm

theorem map_budget (L prev : Nat) (xs : List Level)
    (h : Costs L prev xs) :
    maps xs ≤ (256 * L) ^ xs.length * ranks xs ^ 3 := by
  induction xs generalizing prev with
  | nil => simp [ranks, maps]
  | cons a xs ih =>
    obtain ⟨_, hm, hs⟩ := h
    rw [maps, ranks, List.length_cons, Nat.pow_succ, Nat.mul_pow a.R, Nat.mul_comm ((256*L)^xs.length) (256*L)]
    rw [← Nat.mul_mul_mul_comm (256*L) (a.R^3) ((256*L)^xs.length) (ranks xs ^ 3)]
    exact Nat.mul_le_mul hm (ih a.t hs)

private theorem lift_bound {a k d N : Nat} (h : 2^k ≤ N) (ha : a ≤ 2^d) :
    a^k ≤ N^d := by
  calc
    _ ≤ (2^d)^k := Nat.pow_le_pow_left ha k
    _ = (2^k)^d := by rw [← Nat.pow_mul, Nat.mul_comm d k, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h d

private theorem times {a b N i j : Nat} (ha : a ≤ N^i) (hb : b ≤ N^j) :
    a*b ≤ N^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

/-- The number of scale tuples for k nonfinal endpoints is at most
(4L)^(3k), where L is the ceiling of log base 2 of n+2. -/
theorem scale_budget {L k N : Nat} (hn : 2^k ≤ N) (hl : L^k ≤ N) :
    (4*L)^(3*k) ≤ N^9 := by
  have four : 4^k ≤ N^2 := lift_bound hn (by decide)
  have z : (4*L)^k ≤ N^3 := by
    rw [Nat.mul_pow]
    exact times four (show L^k ≤ N^1 by simpa)
  rw [Nat.mul_comm 3 k, Nat.pow_mul, show 9 = 3*3 by decide, Nat.pow_mul]
  exact Nat.pow_le_pow_left z 3

/-- For a single tuple of scales there are at most N^44 codes, including
the last literal endpoint. N is n+2. The only bounds needed on k are
2^k and L^k at most N. Both follow from (16*L^2)^k ≤ N. -/
theorem per_tuple (N L : Nat) (xs : List Level) (hp : 0 < N)
    (h : Costs L N xs) (hn : 2^xs.length ≤ N) (hl : L^xs.length ≤ N)
    (hr : ranks xs ≤ 132^xs.length * N) :
    grids xs * maps xs * N ≤ N^44 := by
  have one : N ≤ N^1 := by simp
  have gb : grids xs ≤ N^7 :=
    Nat.le_trans (grid_budget L N xs hp h) (times (lift_bound (d := 6) hn (by decide)) one)
  have r : ranks xs ≤ N^9 :=
    Nat.le_trans hr (times (lift_bound (d := 8) hn (by decide)) one)
  have base : (256 * L)^xs.length ≤ N^9 := by
    rw [Nat.mul_pow]
    exact times (lift_bound (d := 8) hn (by decide)) (show L^xs.length ≤ N^1 by simpa)
  have cube : ranks xs^3 ≤ N^27 := by
    rw [show 27 = 9*3 by decide, Nat.pow_mul]
    exact Nat.pow_le_pow_left r 3
  have mb : maps xs ≤ N^36 := Nat.le_trans (map_budget L N xs h) (times base cube)
  exact times (times gb mb) one

private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (M : Nat) (h : ∀ a ∈ xs, (f a).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (by simp [hx])) (h a (by simp))

theorem one_tape {β : Type} (tuples : List (List Level)) (codes : List Level → List β)
    {N L k : Nat} (hp : 0 < N) (hL : 0 < L) (hk : (16*L^2)^k ≤ N)
    (scales : tuples.length ≤ (4*L)^(3*k))
    (bounds : ∀ xs ∈ tuples, xs.length = k ∧ Costs L N xs ∧
      ranks xs ≤ 132^k * N ∧ (codes xs).length ≤ grids xs * maps xs * N) :
    (tuples.flatMap codes).length ≤ N^53 := by
  have sq : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hL
  have hn : 2^k ≤ N := Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 16*L^2) k) hk
  have hl : L^k ≤ N := Nat.le_trans (Nat.pow_le_pow_left (by omega : L ≤ 16*L^2) k) hk
  have h : ∀ xs ∈ tuples, (codes xs).length ≤ N^44 := by
    intro xs hx
    obtain ⟨he, hc, hr, hsize⟩ := bounds xs hx
    subst k
    exact Nat.le_trans hsize (per_tuple N L xs hp hc hn hl hr)
  exact Nat.le_trans (flat_bound tuples codes (N^44) h)
    (times (Nat.le_trans scales (scale_budget hn hl)) (Nat.le_refl _))
end L12.Count

/- Module LineCodes -/
/-!
# A fixed polynomial listing of one-tape endpoint codes

Coordinates are cuts on a tape of fixed physical length m. At each
transition we reflect the preceding cell back into the new reading
orientation. Only fixed parameters of the preceding cell enter this
operation. The decoder never uses the preceding decoded cut.

The functions listing and allLengths are independent of the input.
The coverage theorem keeps occurrence counts and the true endpoints
strictly on the proof side.
-/

namespace L12.LineCodes
open L12.Select L12.Tails

variable {n m k d h : Nat}

/-! ## A bounded list of candidate grid indices -/

def width (t : Nat) := max 1 (t/8)

theorem width_pos (t : Nat) : 0 < width t := by unfold width; omega

theorem width_le {t : Nat} (ht : 0 < t) : width t ≤ t := by unfold width; omega

theorem dyadic_width (u : Nat) : 2^u ≤ 8 * width (2^u) := by
  by_cases h : 3 ≤ u
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.pow_add,show 2^3 = 8 by decide]
    unfold width
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    omega
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show u ≤ 2 by omega)
    have := width_pos (2^u)
    omega

theorem containing (t p : Nat) : inCell t (p/width t) p := by
  change p/width t * width t ≤ p ∧ p < (p/width t + 1) * width t
  rw [Nat.succ_mul]
  exact ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add (width_pos _)⟩

/-- The previous cut in the current orientation lies in the interval
[anchor-prev, anchor]. Each candidate cut is within 2t of that interval. -/
def candidates (prev anchor t : Nat) : List Nat :=
  List.range' ((anchor - prev - 2*t)/width t) (64*prev/t)

theorem candidate_budget (prev anchor t : Nat) :
    (candidates prev anchor t).length * t ≤ 64*prev := by
  rw [candidates,List.length_range']
  exact Nat.div_mul_le_self ..

theorem grid_cover {prev anchor t p q : Nat}
    (ht : 0 < t) (dy : t ≤ 8 * width t) (hle : t ≤ prev)
    (atMost : q ≤ anchor) (atLeast : anchor ≤ q + prev)
    (near : p ≤ q + 2*t ∧ q ≤ p + 2*t) :
    p/width t ∈ candidates prev anchor t := by
  let s := anchor - prev - 2*t
  let i := p / width t
  let j := s / width t
  have js : j ≤ i := Nat.div_le_div_right (show s ≤ p by unfold s; omega)
  have range : p ≤ s + 5*prev := by unfold s; omega
  have ip : i * width t ≤ p := Nat.div_mul_le_self ..
  have sj : s < j * width t + width t := Nat.lt_div_mul_add (width_pos _)
  have wt := width_le ht
  have size : (i-j+1)*width t ≤ 7*prev := by
    rw [Nat.succ_mul,Nat.sub_mul]
    omega
  have small : (i-j+1)*t ≤ 64*prev := by
    have A := Nat.mul_le_mul_left (i-j+1) dy
    rw [Nat.mul_left_comm (i-j+1) 8] at A
    omega
  have lim := (Nat.le_div_iff_mul_le ht).mpr small
  rw [candidates,List.mem_range']
  refine ⟨i-j,lim,?_⟩
  change i = j + 1 * (i-j)
  omega

/-- Reflect the bottom of an oriented grid cell at the end of the tape.
The result is an upper anchor for the next orientation. -/
def reflect (m t g : Nat) : Nat := m - g * width t

theorem reflected {p q t g : Nat} (ht : 0 < t) (cell : inCell t g p)
    (opp : q+p = m) : q ≤ reflect m t g ∧ reflect m t g ≤ q+t := by
  change g * width t ≤ p ∧ p < (g+1) * width t at cell
  rw [Nat.succ_mul] at cell
  have := width_le ht
  unfold reflect
  omega

/-! ## Enumerating the parameter tuples -/

private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (M : Nat) (bound : ∀ a ∈ xs, (f a).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => bound x (List.mem_cons_of_mem a hx))
      (bound a List.mem_cons_self)

structure Scale where
  lenExp : Nat
  massExp : Nat
  rankExp : Nat
  deriving Repr

def Scale.t (s : Scale) := 2^s.lenExp
def Scale.M (s : Scale) := 2^s.massExp
def Scale.R (s : Scale) := 2^s.rankExp

theorem Scale.pos (s : Scale) : 0 < s.t := Nat.pow_pos (by decide)

def scales (n : Nat) : List Scale :=
  let exps := List.range (4*bits n)
  exps.flatMap fun i => exps.flatMap fun j => exps.map fun u => ⟨i,j,u⟩

theorem scales_size (n : Nat) : (scales n).length ≤ (4*bits n)^3 := by
  let exps := List.range (4*bits n)
  have he : exps.length = 4*bits n := List.length_range
  have heq : (4*bits n)^3 = exps.length * (exps.length * exps.length) := by
    rw [he,Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
  rw [heq]
  apply flat_bound
  intro i _
  apply flat_bound
  intro j _
  exact Nat.le_of_eq (List.length_map _)

theorem in_scales {i j u : Nat}
    (hi : i < 4*bits n) (hj : j < 4*bits n) (hu : u < 4*bits n) :
    (⟨i,j,u⟩ : Scale) ∈ scales n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
      List.mem_map.mpr ⟨u,List.mem_range.mpr hu,rfl⟩⟩⟩

def tuples (n : Nat) : Nat → List (List Scale)
  | 0 => [[]]
  | k+1 => (scales n).flatMap fun s => (tuples n k).map (List.cons s)

theorem tuples_size (n k : Nat) : (tuples n k).length ≤ (4*bits n)^(3*k) := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ ((4*bits n)^3)]
    refine Nat.le_trans (flat_bound _ _ ((tuples n k).length) ?_)
      (Nat.mul_le_mul (scales_size n) ih)
    intro s _
    exact Nat.le_of_eq (List.length_map _)

theorem tuple_length {ss : List Scale} (mem : ss ∈ tuples n k) : ss.length = k := by
  induction k generalizing ss with
  | zero =>
    simp [tuples] at mem
    rw [mem]
    rfl
  | succ k ih =>
    rw [tuples,List.mem_flatMap] at mem
    obtain ⟨s,_,m⟩ := mem
    obtain ⟨tail,h,rfl⟩ := List.mem_map.mp m
    rw [List.length_cons,ih h]

theorem tuple_cons {s : Scale} {ss : List Scale} (hs : s ∈ scales n)
    (ht : ss ∈ tuples n k) : s :: ss ∈ tuples n (k+1) :=
  List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨ss,ht,rfl⟩⟩

/-- Translate concrete scale choices to the numerical budget in Count. -/
def levels (n : Nat) : Nat → List Scale → List Count.Level
  | _, [] => []
  | prev, s :: ss =>
      ⟨s.t,s.R,64*prev/s.t,choices n s.R,s.pos⟩ :: levels n s.t ss

theorem levels_length (n prev : Nat) (ss : List Scale) :
    (levels n prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih => rw [levels,List.length_cons,ih,List.length_cons]

theorem costs (n prev : Nat) (ss : List Scale) :
    Count.Costs (bits n) prev (levels n prev ss) := by
  induction ss generalizing prev with
  | nil => trivial
  | cons s ss ih => exact ⟨Nat.div_mul_le_self ..,Nat.le_refl _,ih _⟩

/-- Only tuples passing this fixed rank-product test are wired. -/
def permitted (n k : Nat) (ss : List Scale) : Bool :=
  decide (Count.ranks (levels n (n+2) ss) ≤ 132^k * (n+2))

structure Cell where
  scale : Scale
  grid : Nat
  index : Nat
  deriving Repr

structure Code where
  cells : List Cell
  literal : Nat
  deriving Repr

def Code.add (c : Code) (a : Cell) : Code := ⟨a :: c.cells,c.literal⟩

/-- Enumerate all grid, map and bucket parameters for a fixed tuple.
The last cut is literal, even if the tuple is empty. -/
def enumerate (n m : Nat) : Nat → Nat → List Scale → List Code
  | _, _, [] => (List.range (n+1)).map fun p => ⟨[],p⟩
  | prev, anchor, s :: ss =>
    (candidates prev anchor s.t).flatMap fun g =>
    (List.range (choices n s.R)).flatMap fun c =>
    (enumerate n m s.t (reflect m s.t g) ss).map fun tail =>
      tail.add ⟨s,g,c⟩

def listing (n m k : Nat) : List Code :=
  ((tuples n k).filter (permitted n k)).flatMap (enumerate n m (n+2) (n+2))

theorem enumeration_cost (n m prev anchor : Nat) (ss : List Scale) :
    (enumerate n m prev anchor ss).length ≤
      Count.grids (levels n prev ss) * Count.maps (levels n prev ss) * (n+2) := by
  induction ss generalizing prev anchor with
  | nil => simp [enumerate,levels,Count.grids,Count.maps]
  | cons s ss ih =>
    let X := levels n s.t ss
    let tailCost := Count.grids X * Count.maps X * (n+2)
    let gr := 64 * prev / s.t
    let num := choices n s.R
    rw [enumerate,levels,Count.grids,Count.maps]
    change _ ≤ (gr * Count.grids X) * (num * Count.maps X) * (n+2)
    rw [Nat.mul_mul_mul_comm gr (Count.grids X) num, Nat.mul_assoc (gr*num),
      Nat.mul_assoc gr]
    have glen : (candidates prev anchor s.t).length = gr := List.length_range'
    rw [← glen]
    apply flat_bound
    intro g _
    change _ ≤ num * tailCost
    refine Nat.le_trans (flat_bound _ _ tailCost ?_) ?_
    · intro c _
      rw [List.length_map]
      exact ih s.t (reflect m s.t g)
    · exact Nat.le_of_eq (congrArg (fun z => z * tailCost) List.length_range)

theorem listing_size (m : Nat) (height : (16 * bits n ^ 2)^k ≤ n+2) :
    (listing n m k).length ≤ (n+2)^53 := by
  have pos : 0 < bits n := Nat.succ_pos _
  have sq : bits n ≤ bits n^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  have hn : 2^k ≤ n+2 := Nat.le_trans
    (Nat.pow_le_pow_left (show 2 ≤ 16*bits n^2 by omega) k) height
  have hl : bits n^k ≤ n+2 := Nat.le_trans
    (Nat.pow_le_pow_left (show bits n ≤ 16*bits n^2 by omega) k) height
  let valid := (tuples n k).filter (permitted n k)
  have tuples_bound : valid.length ≤ (n+2)^9 :=
    Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (tuples_size n k) (Count.scale_budget hn hl))
  have costs_bound (ss : List Scale) (mem : ss ∈ valid) :
      (enumerate n m (n+2) (n+2) ss).length ≤ (n+2)^44 := by
    obtain ⟨inTuple,ok⟩ := List.mem_filter.mp mem
    have len := (levels_length n (n+2) ss).trans (tuple_length inTuple)
    apply Nat.le_trans (enumeration_cost ..)
    apply Count.per_tuple _ (bits n) _ (by omega) (costs ..)
    · rw [len]; exact hn
    · rw [len]; exact hl
    · rw [len]; exact of_decide_eq_true ok
  exact Nat.le_trans (flat_bound valid _ _ costs_bound)
    (by rw [show 53 = 9+44 by decide,Nat.pow_add]; exact Nat.mul_le_mul_right _ tuples_bound)

/-- A union over all allowed nonfinal lengths. An empty path, which has no
endpoints at all, can be given a single extra slot outside this list. -/
def allLengths (n m : Nat) : List Code :=
  (List.range (n+2)).flatMap fun k =>
    if (16*bits n^2)^k ≤ n+2 then listing n m k else []

theorem allLengths_size (n m : Nat) : (allLengths n m).length ≤ (n+2)^54 := by
  have exp : (n+2)^54 = (List.range (n+2)).length * (n+2)^53 := by
    rw [List.length_range,Nat.pow_succ,Nat.mul_comm]
  rw [exp]
  apply flat_bound
  intro k _
  split
  · exact listing_size m ‹_›
  · exact Nat.zero_le _

theorem listed {c : Code} (height : (16*bits n^2)^k ≤ n+2)
    (hc : c ∈ listing n m k) : c ∈ allLengths n m := by
  have pos : 0 < bits n := Nat.succ_pos _
  have p2 : 0 < bits n^2 := Nat.pow_pos pos
  have hk := Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 16*bits n^2) k) height
  have lt : k < n+2 := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) hk
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr lt,?_⟩
  rw [if_pos height]
  exact hc

/-! ## A uniform decoder for any fixed entry of the listing -/

variable {α : Type}

/-- The two orientations have fixed, query-independent access procedures.
The same map family works for both orientations and every cell. -/
structure Decoder (n d h : Nat) (α : Type) where
  family : Nat → List Families.Color
  maps : Codebook n family
  estimate : Estimator n h
  tape : Bool → Tape n α
  access : ∀ r, Access (tape r) d
  ok : Bool → Allowed n
  cheap : ∀ r a e, Test n d (ok r a e)

def direction : Bool → Nat → Bool
  | r, 0 => r
  | r, i+1 => direction (!r) i

namespace Decoder
variable {D : Decoder n d h α}

def cell (D : Decoder n d h α) (r : Bool) (c : Cell) (p : Cut n) : Pred n :=
  pick D.family D.estimate (D.tape r) (D.ok r)
    c.scale.t c.scale.M c.grid c.scale.R c.index p

/-- For index i all arguments of the endpoint test are supplied by the
code. The only input-dependent argument other than the tape is the tested
predicate itself. The literal test at the end is a constant. -/
def out (D : Decoder n d h α) (r : Bool) (c : Code) (i : Nat) (p : Cut n) : Pred n :=
  match c.cells[i]? with
  | some a => D.cell (direction r i) a p
  | none => fun _ => i = c.cells.length ∧ p.val = c.literal

theorem out_test (D : Decoder n d h α) (r : Bool) (c : Code) (i : Nat) (p : Cut n) :
    Test n (d + 2*h + 9) (D.out r c i p) := by
  unfold out
  cases c.cells[i]? with
  | none => exact (Test.fixed _).lift (Nat.zero_le _)
  | some a => exact pick_test _ _ (D.access _) (D.cheap _) _ _ _ _ _ _

theorem out_exists (D : Decoder n d h α) (r : Bool) (c : Code) (i : Nat) :
    Test n (d + 2*h + 10) (fun w => ∃ p, D.out r c i p w) :=
  Test.ex (D.out_test r c i)

theorem out_unique {r : Bool} {c : Code} {i : Nat} {p q : Cut n} {w : Input n}
    (hp : D.out r c i p w) (hq : D.out r c i q w) : p = q := by
  unfold out at hp hq
  cases he : c.cells[i]? with
  | none =>
    rw [he] at hp hq
    exact Fin.ext (hp.2.trans hq.2.symm)
  | some a =>
    rw [he] at hp hq
    exact (pick_unique hq).2.2 p hp

theorem out_add (D : Decoder n d h α) (r : Bool) (c : Code) (a : Cell)
    (i : Nat) (p : Cut n) (w : Input n) :
    D.out r (c.add a) (i+1) p w ↔ D.out (!r) c i p w := by
  simp only [out,Code.add,List.getElem?_cons_succ,List.length_cons,direction]
  cases c.cells[i]? <;> simp

end Decoder

/-- A physical parent interval, in its reading order. The occurrence
count b and its true starting cut are used only to prove coverage. -/
structure Item (n : Nat) where
  a : Cut n
  e : Cut n
  b : Nat

def Item.len (u : Item n) := u.e.val - u.a.val

def Item.Valid (u : Item n) : Prop :=
  u.a.val < u.e.val ∧ 0 < u.b ∧ u.b ≤ n+1

namespace Decoder

variable {D : Decoder n d h α} {w : Input n} {r : Bool}
  {u v : Item n} {rest : List (Item n)} {c : Code}

def Hits (D : Decoder n d h α) (w : Input n) (r : Bool)
    (u : Item n) (rest : List (Item n)) (c : Code) : Prop :=
  c.cells.length = rest.length ∧
    ∀ i, ∀ hi : i < (u :: rest).length, D.out r c i ((u :: rest)[i]'hi).e w

theorem hit_literal (D : Decoder n d h α) (w : Input n) (r : Bool) (u : Item n) :
    D.Hits w r u [] ⟨[],u.e.val⟩ := by
  refine ⟨rfl,?_⟩
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  exact ⟨rfl,rfl⟩

theorem hit_add {a : Cell} (head : D.cell r a u.e w)
    (tail : D.Hits w (!r) v rest c) :
    D.Hits w r u (v :: rest) (c.add a) := by
  refine ⟨congrArg Nat.succ tail.1,?_⟩
  intro i hi
  cases i with
  | zero => exact head
  | succ i =>
    apply (out_add ..).mpr
    exact tail.2 i (Nat.lt_of_succ_lt_succ hi)

variable [DecidableEq α]

/-- One concrete transition to the next interval. The last inequality
is a one-sided transport condition: the number of copies of the short
segment in the old orientation is bounded by the next multiplicity. -/
structure Link (D : Decoder n d h α) (w : Input n) (m : Nat)
    (r : Bool) (u v : Item n) : Prop where
  reverseStart : v.a.val + u.e.val = m
  shrink : 16*v.len ≤ u.len
  legal : D.ok r u.a u.e w
  divergence : u.b ≤ 20 * Offset.divergentCount (D.tape r w) u.a.val u.e.val
  mass : Offset.multiplicity (D.tape r w) ((u.e.val : Int) - v.len) u.e.val ≤ v.b

def Chain (D : Decoder n d h α) (w : Input n) (m : Nat) :
    Bool → Item n → List (Item n) → Prop
  | _, u, [] => u.Valid
  | r, u, v :: rest => u.Valid ∧ D.Link w m r u v ∧ D.Chain w m (!r) v rest

theorem current (g : D.Chain w m r u rest) : u.Valid := by
  cases rest with
  | nil => exact g
  | cons => exact g.1

private theorem scale_of {a : Nat} (pos : 0 < a) (bound : a ≤ n+1) :
    ∃ i < 4*bits n, 2^i ≤ a ∧ a < 2*(2^i) := by
  have lo := Nat.log2_self_le (show a ≠ 0 by omega)
  have hi := Nat.lt_log2_self (n := a)
  rw [Nat.pow_succ,Nat.mul_comm] at hi
  have b : n+2 ≤ 2^bits n := (bits_le ..).mp (Nat.le_refl _)
  have e : a.log2 ≤ bits n :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have := show 0 < bits n from Nat.succ_pos _
  exact ⟨a.log2,by omega,lo,hi⟩

/-- All scale, grid and separating-map choices for one transition.
The choice of anchor only constrains the grid budget. -/
theorem one_step {prev anchor : Nat}
    (g : D.Link w m r u v) (uok : u.Valid)
    (bound : u.len ≤ prev) (low : u.a.val ≤ anchor) (high : anchor ≤ u.a.val+prev) :
    ∃ (s : Scale) (j c : Nat),
      s ∈ scales n ∧ j ∈ candidates prev anchor s.t ∧ c < choices n s.R ∧
      s.R*u.b ≤ 132*v.b ∧
      D.cell r ⟨s,j,c⟩ u.e w ∧ v.len ≤ s.t ∧
      v.a.val ≤ reflect m s.t j ∧ reflect m s.t j ≤ v.a.val+s.t := by
  obtain ⟨hu,hb,lim⟩ := uok
  obtain ⟨i,hi,lo,up⟩ := scale_of (n := n)
    (show 0 < u.len by unfold Item.len; omega)
    (show u.len ≤ n+1 by unfold Item.len; omega)
  obtain ⟨j,hj,lb,ub⟩ := scale_of hb lim
  let t := 2^i
  let grid := u.e.val / width t
  have tpos : 0 < t := Nat.pow_pos (by decide)
  have small : t ≤ prev := Nat.le_trans lo bound
  have lengths : u.a.val+t ≤ u.e.val ∧ u.e.val < u.a.val+2*t := by
    unfold t
    unfold Item.len at lo up
    omega
  have near : u.e.val ≤ u.a.val + 2*t ∧ u.a.val ≤ u.e.val + 2*t := by omega
  have cg : grid ∈ candidates prev anchor t :=
    grid_cover tpos (dyadic_width i) small low high near
  have mem : inCell t grid u.e.val := containing _ _
  have shr := g.shrink
  have si : 16 * ((u.e.val : Int) - ((u.e.val : Int) - v.len)) ≤
      (u.e.val : Int) - u.a.val := by
    unfold Item.len at shr ⊢
    omega
  obtain ⟨z,hz,_,rank,c,hc,pick⟩ :=
    endpoint_code D.maps D.estimate (D.access _) g.legal mem lengths
      (l := (u.e.val : Int) - v.len) (by omega) si ⟨lb,ub⟩ g.divergence
  have step := Nat.le_trans rank (Nat.mul_le_mul_left 132 g.mass)
  have next : v.len ≤ t := by unfold t; omega
  exact ⟨⟨i,j,z⟩,grid,c,in_scales hi hj hz,cg,hc,step,pick,next,
    reflected tpos mem g.reverseStart⟩

private theorem telescoping {r b p a limit k : Nat}
    (step : r*b ≤ 132*a) (tail : p*a ≤ 132^k*limit) :
    (r*p)*b ≤ 132^(k+1)*limit := by
  calc
    (r*p)*b = (r*b)*p := Nat.mul_right_comm .. 
    _ ≤ 132*a*p := Nat.mul_le_mul_right _ step
    _ = 132*(p*a) := by rw [Nat.mul_assoc,Nat.mul_comm a p]
    _ ≤ 132*(132^k*limit) := Nat.mul_le_mul_left 132 tail
    _ = _ := by rw [← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm 132 (132^k)]

/-- A real chain is represented by a single tuple and a single entry in
its fixed enumeration. The extra leading mass keeps the induction exact. -/
theorem cover_aux {prev anchor : Nat} (g : D.Chain w m r u rest)
    (bound : u.len ≤ prev) (low : u.a.val ≤ anchor) (high : anchor ≤ u.a.val+prev) :
    ∃ ss c, ss ∈ tuples n rest.length ∧ c ∈ enumerate n m prev anchor ss ∧
      Count.ranks (levels n prev ss) * u.b ≤ 132^rest.length * (n+2) ∧
      D.Hits w r u rest c := by
  induction rest generalizing prev anchor r u with
  | nil =>
    have limit := (current g).2.2
    refine ⟨[],⟨[],u.e.val⟩,List.mem_singleton.mpr rfl,?_,?_,hit_literal ..⟩
    · exact List.mem_map.mpr ⟨u.e.val,List.mem_range.mpr u.e.isLt,rfl⟩
    · simp only [levels,Count.ranks,List.length_nil,Nat.pow_zero,Nat.one_mul]
      omega
  | cons v rest ih =>
    obtain ⟨uok,link,tail⟩ := g
    obtain ⟨s,j,c,hs,hj,hc,rank,cell,smaller,left,right⟩ :=
      one_step link uok bound low high
    obtain ⟨ss,y,mem,enum,rankTail,hits⟩ := ih tail smaller left right
    refine ⟨s::ss,y.add ⟨s,j,c⟩,tuple_cons hs mem,?_,?_,hit_add cell hits⟩
    · exact List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr
        ⟨c,List.mem_range.mpr hc,List.mem_map.mpr ⟨y,enum,rfl⟩⟩⟩
    · exact telescoping rank rankTail

theorem cover (g : D.Chain w m r u rest) :
    ∃ c ∈ listing n m rest.length, D.Hits w r u rest c := by
  have bound : u.len ≤ n+2 := by unfold Item.len; omega
  obtain ⟨ss,c,hs,hc,budget,hits⟩ :=
    cover_aux (anchor := n+2) g bound (by omega) (by omega)
  have rank := Nat.le_trans (Nat.le_mul_of_pos_right _ (current g).2.1) budget
  exact ⟨c,List.mem_flatMap.mpr
    ⟨ss,List.mem_filter.mpr ⟨hs,decide_eq_true rank⟩,hc⟩,hits⟩

theorem cover_all (g : D.Chain w m r u rest)
    (height : (16*bits n^2)^rest.length ≤ n+2) :
    ∃ c ∈ allLengths n m, D.Hits w r u rest c := by
  obtain ⟨c,hc,hits⟩ := cover g
  exact ⟨c,listed height hc,hits⟩

end Decoder

/-! ## Fixed finite slots, including the case of no transitions -/

/-- The stronger transition shrink in the comparison directly supplies
the height inequality required by the listing. -/
def Shrinks (u : Item n) : List (Item n) → Prop
  | [] => True
  | v :: rest => 16 * bits n^2 * v.len ≤ u.len ∧ Shrinks v rest

theorem height_aux {D : Decoder n d h α} [DecidableEq α]
    {r : Bool} {u : Item n} {rest : List (Item n)} {w : Input n}
    (g : D.Chain w m r u rest) (s : Shrinks u rest) :
    (16*bits n^2)^rest.length ≤ u.len := by
  induction rest generalizing r u with
  | nil =>
    have lower := (Decoder.current g).1
    simp only [List.length_nil,Nat.pow_zero,Item.len]
    omega
  | cons v rest ih =>
    have bound := ih g.2.2 s.2
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound) s.1

abbrev Slot (n : Nat) := Fin ((n+2)^55)

/-- Slot zero represents the empty sequence. All unused slots also
represent the empty sequence. This padding is independent of the input. -/
def slot (m : Nat) (i : Slot n) : Option Code :=
  if i.val = 0 then none else (allLengths n m)[i.val-1]?

theorem empty_slot (n m : Nat) : ∃ i : Slot n, slot m i = none :=
  ⟨⟨0,Nat.pow_pos (by omega)⟩,rfl⟩

theorem slot_of_mem {c : Code} (hc : c ∈ allLengths n m) :
    ∃ i : Slot n, slot m i = some c := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
  have bound := allLengths_size n m
  have space : (n+2)^54 + 1 ≤ (n+2)^55 := by
    have pos : 0 < (n+2)^54 := Nat.pow_pos (by omega)
    have le := Nat.mul_le_mul_left ((n+2)^54) (show 2 ≤ n+2 by omega)
    rw [Nat.pow_succ (n+2) 54]
    omega
  refine ⟨⟨i+1,by omega⟩,?_⟩
  simp only [slot,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    List.getElem?_eq_getElem hi,he]

/-- Number of transition endpoints encoded, excluding the initial cut. -/
def arity : Option Code → Nat
  | none => 0
  | some c => c.cells.length + 1

theorem enumeration_length {prev anchor : Nat} {ss : List Scale} {c : Code}
    (mem : c ∈ enumerate n m prev anchor ss) : c.cells.length = ss.length := by
  induction ss generalizing prev anchor c with
  | nil =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    rfl
  | cons a ss ih =>
    rw [enumerate,List.mem_flatMap] at mem
    obtain ⟨g,_,j⟩ := mem
    obtain ⟨idx,_,l⟩ := List.mem_flatMap.mp j
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp l
    exact congrArg Nat.succ (ih ht)

theorem listing_length {c : Code} (mem : c ∈ listing n m k) : c.cells.length = k := by
  obtain ⟨ss,hs,hc⟩ := List.mem_flatMap.mp mem
  exact (enumeration_length hc).trans (tuple_length (List.mem_filter.mp hs).1)

theorem arity_bound (m : Nat) (j : Slot n) : arity (slot m j) ≤ n+2 := by
  cases e : slot m j with
  | none => exact Nat.zero_le _
  | some c =>
    have mem : c ∈ allLengths n m := by
      unfold slot at e
      split at e
      · contradiction
      · exact List.mem_iff_getElem?.mpr ⟨_,e⟩
    obtain ⟨k,hk,cc⟩ := List.mem_flatMap.mp mem
    split at cc
    · rw [arity,listing_length cc]
      exact List.mem_range.mp hk
    · contradiction

namespace Decoder
variable {D : Decoder n d h α} {r : Bool} {u : Item n}
  {rest : List (Item n)} {w : Input n}

def read (D : Decoder n d h α) (m : Nat) (r : Bool)
    (j : Slot n) (i : Nat) (p : Cut n) : Pred n :=
  match slot m j with
  | none => fun _ => False
  | some c => D.out r c i p

theorem read_test (D : Decoder n d h α) (m : Nat) (r : Bool)
    (j : Slot n) (i : Nat) (p : Cut n) :
    Test n (d+2*h+9) (D.read m r j i p) := by
  unfold read
  cases slot m j with
  | none => exact (Test.fixed _).lift (Nat.zero_le _)
  | some c => exact D.out_test r c i p

theorem read_unique {j : Slot n} {i : Nat} {p q : Cut n}
    (hp : D.read m r j i p w) (hq : D.read m r j i q w) : p = q := by
  unfold read at hp hq
  cases e : slot m j with
  | none => rw [e] at hp; contradiction
  | some c =>
    rw [e] at hp hq
    exact out_unique hp hq

/-- The complete endpoint sequence is read in parallel from one slot.
This includes the last literal cut. -/
theorem cover_slot [DecidableEq α] (g : D.Chain w m r u rest) (s : Shrinks u rest) :
    ∃ j : Slot n, arity (slot m j) = (u::rest).length ∧
      ∀ i, ∀ hi : i < (u::rest).length, D.read m r j i ((u::rest)[i]'hi).e w := by
  have height := Nat.le_trans (height_aux g s) (show u.len ≤ n+2 by unfold Item.len; omega)
  obtain ⟨c,hc,len,hits⟩ := cover_all g height
  obtain ⟨j,hj⟩ := slot_of_mem hc
  refine ⟨j,?_,?_⟩
  · rw [hj,arity,len,List.length_cons]
  · intro i hi
    rw [read,hj]
    exact hits i hi

/-- A slot is valid if every endpoint has a successful decoding.
Uniqueness already holds without a validity assumption. -/
def Valid (D : Decoder n d h α) (m : Nat) (r : Bool) (j : Slot n) : Pred n :=
  fun w => ∀ i : Fin (arity (slot m j)), ∃ p, D.read m r j i.val p w

theorem valid_test (D : Decoder n d h α) (m : Nat) (r : Bool) (j : Slot n) :
    Test n (d+2*h+11) (D.Valid m r j) :=
  Test.all_fin (arity_bound m j) (fun i => Test.ex (D.read_test m r j i.val))

theorem cover_valid [DecidableEq α] (g : D.Chain w m r u rest) (s : Shrinks u rest) :
    ∃ j : Slot n, arity (slot m j) = (u::rest).length ∧ D.Valid m r j w ∧
      ∀ i, ∀ hi : i < (u::rest).length, D.read m r j i ((u::rest)[i]'hi).e w := by
  obtain ⟨j,len,hits⟩ := cover_slot g s
  refine ⟨j,len,?_,hits⟩
  intro i
  exact ⟨_,hits i.val (Nat.lt_of_lt_of_eq i.isLt len)⟩

end Decoder

/-- Existence of a single decoder for all actual chains in either reading
direction, given the estimator and the tape access tests. -/
theorem decoder_exists (A : Estimator n h) (x : Bool → Tape n α)
    (hx : ∀ r, Access (x r) d) (ok : Bool → Allowed n)
    (ho : ∀ r a e, Test n d (ok r a e)) :
    ∃ D : Decoder n d h α, D.estimate = A ∧ D.tape = x ∧ D.ok = ok := by
  obtain ⟨F,hF⟩ := codebook n
  exact ⟨⟨F,hF,A,x,hx,ok,ho⟩,rfl,rfl,rfl⟩
end L12.LineCodes

/- Module Cover -/
/-!
A track contains the physical cuts selected on one side of a run. At each
step the selected prefix becomes the new interval, read backwards. The
multiplicity of the next piece therefore transports exactly across the turn.
-/

namespace L12.Cover

open L12.LineCodes L12.Select

variable {n h : Nat}

/-- The same family of separating maps can be used on both tapes. -/
noncomputable def decoder (s : Blocks.Side) (m : Nat) (g : Estimators.Gaps n h) :
    Decoder n 6 (h+2) Blocks.Cell where
  family := Classical.choose (Tails.codebook n)
  maps := Classical.choose_spec (Tails.codebook n)
  estimate := Estimators.estimator g
  tape r := Multiplicity.inputTape s r m
  access r := Multiplicity.access s r n m
  ok _ _ _ _ := True
  cheap _ _ _ := (Test.fixed True).lift (by decide)

/-- The endpoint list is in successive reading coordinates. The initial
pair a,b is not included. An empty list has no geometric preconditions. -/
inductive Track (D : Decoder n 6 (h+2) Blocks.Cell) (w : Input n) (W : Nat) :
    Bool → Nat → Nat → List (Cut n) → Prop where
  | nil {r : Bool} {a b : Nat} : Track D w W r a b []
  | cons {r : Bool} {a b : Nat} {e : Cut n} {rest : List (Cut n)}
      (pos : 0 < e.val - a) (end_le : e.val ≤ b) (bound : b ≤ W) (width : W ≤ n)
      (shrink : 16 * bits n ^ 2 * (e.val - a) ≤ b - a)
      (mass_pos : 0 < Offset.multiplicity (D.tape r w) a e.val)
      (mass_le : Offset.multiplicity (D.tape r w) a e.val ≤ n+1)
      (drop : Offset.multiplicity (D.tape r w) a e.val ≤
        20 * Offset.divergentCount (D.tape r w) a e.val)
      (tail : Track D w W (!r) (W-e.val) (W-a) rest) :
      Track D w W r a b (e::rest)

variable {D : Decoder n 6 (h+2) Blocks.Cell} {w : Input n} {W : Nat}
  {r : Bool} {a b : Nat} {l : List (Cut n)}

private theorem shrink16 {u v : Nat} (hh : 16 * bits n ^ 2 * v ≤ u) : 16 * v ≤ u := by
  have hp : 0 < bits n ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  exact Nat.le_trans (Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right _ hp)) hh

theorem Track.length_width (t : Track D w W r a b l) : l.length ≤ b - a := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons pos _ _ _ shr _ _ _ _ ih =>
    have h16 := shrink16 shr
    rw [List.length_cons]
    omega

theorem Track.length_le (t : Track D w W r a b l) : l.length ≤ n+2 := by
  have lim := t.length_width
  cases t with
  | nil => simp
  | cons => omega

namespace Track

/-- Inputs to this lemma are fixed once for the whole endpoint list. -/
structure Oriented (D : Decoder n 6 (h+2) Blocks.Cell) (w : Input n) (W : Nat) : Prop where
  length : ∀ r, (D.tape r w).length = W
  flip : ∀ r, D.tape (!r) w = (D.tape r w).reverse
  acceptsCut : ∀ r p q, D.ok r p q w

private theorem transport (o : Oriented D w W) (r : Bool) (u v : Item n)
    (rev : v.a.val + u.e.val = W) (le : v.a.val ≤ v.e.val) :
    Offset.multiplicity (D.tape (!r) w) ((u.e.val : Int) - v.len) u.e.val =
    Offset.multiplicity (D.tape r w) v.a.val v.e.val := by
  have h := Multiplicity.multiplicity_reverse (D.tape r w) v.a.val v.e.val
  rw [o.length] at h
  rw [o.flip, ← h]
  have he : (u.e.val : Int) = (W : Int) - v.a.val := by omega
  have hl : (u.e.val : Int) - v.len = (W : Int) - v.e.val := by
    unfold Item.len
    omega
  rw [hl,he]

/-- Attach the remaining track to an already emitted item in the opposite
orientation. The previous true multiplicity is needed only in this proof. -/
private theorem chain_aux (o : Oriented D w W) (t : Track D w W r a b l) :
    ∀ u : Item n, u.Valid → a + u.e.val = W → b - a = u.len →
    u.b ≤ 20 * Offset.divergentCount (D.tape (!r) w) u.a.val u.e.val →
    ∃ rest : List (Item n), rest.map Item.e = l ∧
      D.Chain w W (!r) u rest ∧ Shrinks u rest := by
  induction t with
  | nil =>
    intro u hu _ _ _
    exact ⟨[],rfl,hu,True.intro⟩
  | @cons r a b e rest pos end_le bound width shr mass_pos mass_le drop tail ih =>
    intro u hu rev total div
    let v : Item n := ⟨⟨a,by omega⟩, e, Offset.multiplicity (D.tape r w) a e.val⟩
    have vvalid : v.Valid := ⟨show a < e.val by omega,mass_pos,mass_le⟩
    have vrev : W-e.val+v.e.val = W := by change W-e.val+e.val = W; omega
    have vtotal : W-a-(W-e.val) = v.len := by change _ = e.val-a; omega
    have vshr : 16 * bits n ^ 2 * v.len ≤ u.len := by rw [← total]; exact shr
    have vdrop : v.b ≤ 20 * Offset.divergentCount (D.tape (!(!r)) w) v.a.val v.e.val := by
      rw [Bool.not_not]
      exact drop
    obtain ⟨tailItems,eq,chain,small⟩ := ih v vvalid vrev vtotal vdrop
    have link : D.Link w W (!r) u v :=
      ⟨rev,shrink16 vshr,o.acceptsCut _ _ _,div,
        Nat.le_of_eq (transport o r u v rev (Nat.le_of_lt vvalid.1))⟩
    refine ⟨v :: tailItems, ?_, ⟨hu,link,chain⟩, ⟨vshr,small⟩⟩
    rw [List.map_cons,eq]

/-- Slot existence, including the empty slot for a run with no steps. -/
theorem cover (t : Track D w W r a b l) (o : Oriented D w W) :
    ∃ j : Slot n, arity (slot W j) = l.length ∧ D.Valid W r j w ∧
      ∀ i, ∀ hi : i < l.length, D.read W r j i (l[i]'hi) w := by
  cases t with
  | nil =>
    obtain ⟨j,hj⟩ := empty_slot n W
    refine ⟨j,by rw [hj]; rfl,?_,?_⟩
    · intro i
      have hz : arity (slot W j) = 0 := by rw [hj]; rfl
      exact False.elim (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq hz)))
    · intro i hi
      simp at hi
  | @cons _ _ _ e rest pos end_le bound width _ mass_pos mass_le drop tail =>
    let u : Item n := ⟨⟨a,by omega⟩, e, Offset.multiplicity (D.tape r w) a e.val⟩
    have valid : u.Valid := ⟨show a < e.val by omega,mass_pos,mass_le⟩
    have rev : W-e.val+u.e.val = W := by change W-e.val+e.val = W; omega
    have total : W-a-(W-e.val) = u.len := by change _ = e.val-a; omega
    have div : u.b ≤ 20 * Offset.divergentCount (D.tape (!(!r)) w) u.a.val u.e.val := by
      rw [Bool.not_not]
      exact drop
    obtain ⟨us,eql,chain,shr⟩ := chain_aux o tail u valid rev total div
    rw [Bool.not_not] at chain
    obtain ⟨j,hlen,hval,hits⟩ := Decoder.cover_valid chain shr
    have he : e :: rest = (u :: us).map Item.e := by rw [List.map_cons,eql]
    rw [he]
    refine ⟨j,by rw [List.length_map,hlen],hval,?_⟩
    intro i hi
    rw [List.getElem_map]
    exact hits i _

end Track

variable {s : Blocks.Side} {m : Nat} {g : Estimators.Gaps n h}

theorem decoder_tape (s : Blocks.Side) (m : Nat) (g : Estimators.Gaps n h)
    (r : Bool) (w : Input n) :
    (decoder s m g).tape r w = Blocks.tape s r m (List.ofFn w) := rfl

theorem oriented (s : Blocks.Side) (m : Nat) (g : Estimators.Gaps n h) (w : Input n) :
    Track.Oriented (decoder s m g) w (Blocks.width s n m) where
  length r := by rw [decoder_tape,Blocks.tape_length,List.length_ofFn]
  flip r := by
    rw [decoder_tape,decoder_tape]
    cases r <;> simp [Blocks.tape,Blocks.orient]
  acceptsCut _ _ _ := True.intro

/-- Any track on the concrete raw or marked tape has a fixed slot whose
independently decoded endpoints are exactly the listed ones. -/
theorem cover_valid
    (t : Track (decoder s m g) w (Blocks.width s n m) r a b l) :
    ∃ j : Slot n, arity (slot (Blocks.width s n m) j) = l.length ∧
      (decoder s m g).Valid (Blocks.width s n m) r j w ∧
      ∀ i, ∀ hi : i < l.length,
        (decoder s m g).read (Blocks.width s n m) r j i (l[i]'hi) w :=
  t.cover (oriented s m g w)

/-- Variant for a machine whose width parameter is propositionally equal
to the chosen tape's width. -/
theorem cover_of_width (hw : W = Blocks.width s n m)
    (t : Track (decoder s m g) w W r a b l) :
    ∃ j : Slot n, arity (slot W j) = l.length ∧ (decoder s m g).Valid W r j w ∧
      ∀ i, ∀ hi : i < l.length, (decoder s m g).read W r j i (l[i]'hi) w := by
  subst W
  exact cover_valid t

end L12.Cover

/- Module Record -/
/-! Record one true trie edge as a physical endpoint on either tape. -/

namespace L12.Record

open Blocks Cover

variable {n h m : Nat} {s : Side} {r : Bool} {xs : List Bool}
  {w : Select.Input n} {rest : List (Select.Cut n)}

theorem cons (u : Edges.Scene s r xs m w) (x : Edges.Seg xs)
    (g : Estimators.Gaps n h) (p : List Bool) (v : Bool) (e : Select.Cut n)
    (hp : Branch.Edge x.word p v)
    (he : e.val = pos s r xs x.i + (code s r p).length)
    (short : pos s r xs x.i < e.val ∧ 16 * Estimators.B n * (e.val - pos s r xs x.i) ≤
      pos s r xs x.j - pos s r xs x.i)
    (drop : Branch.Diverges (rows xs) p v)
    (tail : Track (decoder s m g) w (width s n m) (!r) (width s n m - e.val)
      (width s n m - pos s r xs x.i) rest) :
    Track (decoder s m g) w (width s n m) r (pos s r xs x.i) (pos s r xs x.j) (e :: rest) := by
  have endpoint := he.trans (Edges.end_pre s r x hp.parent).symm
  obtain ⟨lim,label⟩ := Edges.edge_at x hp
  have inside := Nat.lt_of_lt_of_le lim x.lim
  have start : x.i < x.i + p.length := by
    apply Nat.lt_of_not_ge
    intro bad
    have h := (pos_le_iff s r xs (Nat.le_of_lt inside) x.bound).mpr bad
    rw [← endpoint] at h
    exact Nat.not_lt_of_le h short.1
  have label' : xs[x.i+p.length] = v := by
    rw [List.getElem?_eq_getElem inside] at label
    exact Option.some.inj label
  have pre := (x.sub hp.parent).2
  have end_le : e.val ≤ pos s r xs x.j := by
    rw [endpoint]
    exact Nat.le_of_lt (pos_lt s r xs lim x.lim)
  have bound : pos s r xs x.j ≤ width s n m := by
    have h := pos_le s r xs x.j
    rw [← u.word,tape_length,List.length_ofFn] at h
    exact h
  have count : Offset.multiplicity ((decoder s m g).tape r w) (pos s r xs x.i) e.val =
      Branch.mass (rows xs) p := by
    rw [decoder_tape,u.word,endpoint,Multiplicity.multiplicity s r xs start
      (Nat.le_of_lt inside),pre]
  refine Track.cons (Nat.sub_pos_of_lt short.1) end_le bound (width_le s n m)
    short.2 ?_ ?_ ?_ tail
  · rw [count]
    obtain ⟨y,hy,cover⟩ := x.covered
    exact Branch.mass_pos hy (cover.trans hp.parent)
  · rw [count,← u.true_mass x hp.parent]
    unfold Select.retained
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  · rw [count,decoder_tape,u.word,endpoint,Multiplicity.divergentCount s r xs start inside,
      pre,label']
    unfold Branch.Diverges at drop
    omega

end L12.Record

/- Module Powers -/
/-!
# Separation by the ordered list of primitive-prefix copy counts

Theorem `separation` applies to
any alphabet with decidable equality. The signature contains only counts,
in order of increasing eligible root length. It omits the lengths themselves.

Sparse, PhysicalPowers and SparseTest below prove the sparsity bound and
implement the signature comparison by physical tape tests.
-/

namespace L12.Powers

variable {α : Type}

/-- Concatenate exactly `k` copies, with the empty word at zero. -/
def copies (u : List α) : Nat → List α
  | 0 => []
  | k + 1 => u ++ copies u k

@[simp] theorem copies_one (u : List α) : copies u 1 = u := by
  simp [copies]

@[simp] theorem length_copies (u : List α) (k : Nat) :
    (copies u k).length = k * u.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_add (u : List α) (i j : Nat) :
    copies u (i + j) = copies u i ++ copies u j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add, copies, ih, copies, List.append_assoc]

theorem copies_mul (u : List α) (i j : Nat) :
    copies (copies u i) j = copies u (i * j) := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [copies, ih, Nat.mul_succ, Nat.add_comm, copies_add]

theorem copies_prefix (u : List α) {i j : Nat} (h : i ≤ j) :
    copies u i <+: copies u j := by
  exact ⟨copies u (j - i), by rw [← copies_add, Nat.add_sub_of_le h]⟩

theorem root_prefix {u w : List α} {k : Nat} (hk : 0 < k)
    (h : copies u k <+: w) : w.take u.length = u := by
  have h₁ := (copies_prefix u (show 1 ≤ k by omega)).trans h
  rw [copies_one] at h₁
  exact (List.prefix_iff_eq_take.mp h₁).symm

/-- The bounded formulation makes the eligibility test decidable. -/
def Primitive (u : List α) : Prop :=
  ¬ ∃ q < u.length, ∃ k < u.length + 1, 2 ≤ k ∧ u = copies (u.take q) k

theorem primitive_iff {u : List α} (hu : 0 < u.length) :
    Primitive u ↔ ∀ v : List α, ∀ k : Nat, 2 ≤ k → u ≠ copies v k := by
  constructor
  · intro hp v k hk eq
    have hl := congrArg List.length eq
    rw [length_copies] at hl
    have hv : 0 < v.length := by
      apply Nat.pos_of_ne_zero; intro h
      rw [show v.length = 0 by omega, Nat.mul_zero] at hl
      omega
    have ht := Nat.mul_lt_mul_of_pos_right (show 1 < k by omega) hv
    rw [Nat.one_mul] at ht
    have hm := Nat.le_mul_of_pos_right k hv
    have pref : copies v k <+: u := ⟨[], by rw [List.append_nil, eq]⟩
    exact hp ⟨v.length, by omega, k, by omega, hk,
      by rw [root_prefix (by omega) pref, eq]⟩
  · rintro h ⟨q, _, k, _, hk, e⟩
    exact h _ k hk e

variable [DecidableEq α]

instance (u : List α) : Decidable (Primitive u) := by
  unfold Primitive
  infer_instance

theorem primitive_root (w : List α) (hw : 0 < w.length) :
    ∃ u : List α, ∃ k : Nat, 0 < u.length ∧ 0 < k ∧ Primitive u ∧ w = copies u k := by
  generalize hwlen : w.length = n
  induction n using Nat.strongRecOn generalizing w
  rename_i n ih
  by_cases hp : Primitive w
  · exact ⟨w, 1, hw, by decide, hp, (copies_one w).symm⟩
  unfold Primitive at hp
  obtain ⟨q, hq, k, _, hk, e⟩ := Decidable.not_not.mp hp
  clear hp
  have hq' : (w.take q).length < w.length := by rw [List.length_take]; omega
  have hpos : 0 < (w.take q).length := by
    have hl := congrArg List.length e
    rw [length_copies] at hl
    apply Nat.pos_of_ne_zero; intro h
    rw [show (w.take q).length = 0 by omega, Nat.mul_zero] at hl
    omega
  obtain ⟨u, m, hu, hm, hprim, he⟩ := ih (w.take q).length (by omega) (w.take q) hpos rfl
  exact ⟨u, m * k, hu, Nat.mul_pos hm (by omega), hprim,
    e.trans (by rw [he, copies_mul])⟩

/-- Search downward from a finite upper bound. -/
def largest (w u : List α) : Nat → Nat
  | 0 => 0
  | n + 1 => if copies u (n + 1) <+: w then n + 1 else largest w u n

theorem largest_spec (w u : List α) (n : Nat) :
    copies u (largest w u n) <+: w ∧
    ∀ k ≤ n, copies u k <+: w → k ≤ largest w u n := by
  induction n with
  | zero => exact ⟨List.nil_prefix, fun _ h _ => h⟩
  | succ n ih =>
    rw [largest]
    split
    · exact ⟨by assumption, fun _ h _ => h⟩
    · rename_i h
      refine ⟨ih.1, ?_⟩
      intro k hk hx
      apply ih.2 k _ hx
      have hn : k ≠ n + 1 := by rintro rfl; contradiction
      omega

def count (w u : List α) := largest w u w.length

theorem count_spec (w u : List α) (hu : 0 < u.length) :
    copies u (count w u) <+: w ∧ ∀ k, copies u k <+: w → k ≤ count w u := by
  refine ⟨(largest_spec w u w.length).1, ?_⟩
  intro k h
  have hl := h.length_le
  rw [length_copies] at hl
  exact (largest_spec w u w.length).2 k (Nat.le_trans (Nat.le_mul_of_pos_right k hu) hl) h

theorem count_prepend (w u : List α) (hu : 0 < u.length) (k : Nat) :
    count (copies u k ++ w) u = k + count w u := by
  have s := count_spec w u hu
  have t := count_spec (copies u k ++ w) u hu
  have lo : k + count w u ≤ count (copies u k ++ w) u := by
    apply t.2
    obtain ⟨tail, ht⟩ := s.1
    exact ⟨tail, by rw [copies_add, List.append_assoc, ht]⟩
  have hk : k ≤ count (copies u k ++ w) u := by omega
  obtain ⟨tail, ht⟩ := t.1
  have ha := Nat.add_sub_of_le hk
  rw [← ha, copies_add, List.append_assoc] at ht
  have hi := s.2 _ ⟨tail, List.append_cancel_left ht⟩
  omega

/-- Eligibility and the count-only signature. -/
def Eligible (w : List α) (p : Nat) : Prop :=
  0 < p ∧ p ≤ w.length ∧ Primitive (w.take p) ∧ copies (w.take p) 4 <+: w

instance (w : List α) (p : Nat) : Decidable (Eligible w p) := by
  unfold Eligible
  infer_instance

def lengths (w : List α) (n : Nat) : List Nat :=
  (List.range n).filter fun p => decide (Eligible w p)

def entry (w : List α) (p : Nat) : Nat := count w (w.take p)

def signature (w : List α) : List Nat :=
  (lengths w (w.length + 1)).map (entry w)

theorem signature_split {w : List α} {p : Nat} (h : Eligible w p) :
    ∃ tail, signature w = (lengths w p).map (entry w) ++ entry w p :: tail := by
  have hlen := h.2.1
  have eq : w.length + 1 = (p + 1) + (w.length - p) := by omega
  unfold signature lengths
  rw [eq, List.range_add, List.range_succ, List.append_assoc,
    List.filter_append, List.singleton_append, List.filter_cons_of_pos (by exact decide_eq_true h),
    List.map_append, List.map_cons]
  exact ⟨_, rfl⟩

omit [DecidableEq α] in
theorem take_agree {v w : List α} {n i : Nat}
    (h : v.take n = w.take n) (hi : i ≤ n) : v.take i = w.take i := by
  have ht := congrArg (List.take i) h
  simpa only [List.take_take, Nat.min_eq_left hi] using ht

omit [DecidableEq α] in
theorem prefix_agree {v w u : List α} {n : Nat}
    (h : v.take n = w.take n) (hu : u.length ≤ n) : u <+: v ↔ u <+: w := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, take_agree h hu]

/-- Shorter eligibility decisions only read the shared prefix. -/
theorem lengths_agree {v w : List α} {p n : Nat} (h : v.take n = w.take n)
    (hv : p ≤ v.length) (hw : p ≤ w.length) (hp : 4 * p ≤ n) :
    lengths v p = lengths w p := by
  unfold lengths
  apply List.filter_congr
  intro q hq
  have hqp := List.mem_range.mp hq
  have hpre : (copies (w.take q) 4).length ≤ n := by
    rw [length_copies, List.length_take]
    omega
  have he : Eligible v q ↔ Eligible w q := by
    unfold Eligible
    rw [take_agree h (show q ≤ n by omega), prefix_agree h hpre]
    simp only [show q ≤ v.length by omega, show q ≤ w.length by omega]
  simp only [he]

/-- Equal signatures force equal counts at any eligible length with
the same ordinal on both sides, even if earlier counts might differ. -/
theorem entry_agree {v w : List α} {p : Nat} (h : signature v = signature w)
    (hv : Eligible v p) (hw : Eligible w p) (hl : lengths v p = lengths w p) :
    entry v p = entry w p := by
  obtain ⟨a, ha⟩ := signature_split hv
  obtain ⟨b, hb⟩ := signature_split hw
  rw [ha, hb] at h
  have ht := List.append_inj_right h (by simp only [List.length_map, hl])
  exact (List.cons.inj ht).1

omit [DecidableEq α] in
theorem four_copies {u w : List α}
    (h : (u ++ w).take (4 * u.length) = w.take (4 * u.length)) :
    copies u 4 <+: w := by
  suffices ∀ k ≤ 4, copies u k <+: w from this 4 (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => List.nil_prefix
  | succ k ih =>
    intro hk
    have hl : (copies u (k + 1)).length ≤ 4 * u.length := by
      rw [length_copies]
      exact Nat.mul_le_mul_right _ hk
    apply (prefix_agree h hl).mp
    obtain ⟨t, ht⟩ := ih (by omega)
    exact ⟨t, by rw [copies, List.append_assoc, ht]⟩

omit [DecidableEq α] in
theorem eligible_root {u w : List α} (hu : 0 < u.length) (hp : Primitive u)
    (h : copies u 4 <+: w) : Eligible w u.length := by
  have hl := h.length_le
  rw [length_copies] at hl
  refine ⟨hu, by omega, ?_⟩
  rw [root_prefix (by decide) h]
  exact ⟨hp, h⟩

/-- The drop removes exactly `d / p` copies of a common eligible root,
and the rank of this root among eligible lengths is unchanged. -/
theorem separating_entry (v : List α) (d : Nat) (hd : 0 < d)
    (hfit : 4 * d ≤ (v.drop d).length)
    (h : v.take (4 * d) = (v.drop d).take (4 * d)) :
    ∃ p, 0 < p ∧ p ∣ d ∧ Eligible v p ∧ Eligible (v.drop d) p ∧
      lengths v p = lengths (v.drop d) p ∧
      entry v p = d / p + entry (v.drop d) p := by
  have hv := hfit
  rw [List.length_drop] at hv
  have hlen : (v.take d).length = d := by rw [List.length_take]; omega
  have h₄ : copies (v.take d) 4 <+: v.drop d := by
    apply four_copies
    rw [hlen, List.take_append_drop]
    exact h
  obtain ⟨u, k, hu, hk, prim, eq⟩ := primitive_root (v.take d) (by omega)
  have hdk : d = k * u.length := by
    rw [eq, length_copies] at hlen
    exact hlen.symm
  have hpd : u.length ≤ d := hdk.symm ▸ Nat.le_mul_of_pos_left _ hk
  rw [eq, copies_mul] at h₄
  have hw₄ := (copies_prefix u (Nat.le_mul_of_pos_left 4 hk)).trans h₄
  have hv₄ := (prefix_agree h (u := copies u 4)
    (by rw [length_copies]; omega)).mpr hw₄
  have ea := eligible_root hu prim hv₄
  have eb := eligible_root hu prim hw₄
  refine ⟨u.length, hu, ⟨k, hdk.trans (Nat.mul_comm ..)⟩, ea, eb,
    lengths_agree h ea.2.1 eb.2.1 (by omega), ?_⟩
  have hdq : d / u.length = k := by rw [hdk, Nat.mul_div_cancel _ hu]
  unfold entry
  rw [root_prefix (by decide) hv₄, root_prefix (by decide) hw₄, hdq]
  have he : v = copies u k ++ v.drop d := by rw [← eq, List.take_append_drop]
  exact (congrArg (fun x => count x u) he).trans (count_prepend _ _ hu k)

/-- If `V` and `V[d:]` share their first `4d` letters, the ordered
lists of maximal numbers of consecutive copies cannot coincide. -/
theorem separation (v : List α) (d : Nat) (hd : 0 < d)
    (hfit : 4 * d ≤ (v.drop d).length)
    (h : v.take (4 * d) = (v.drop d).take (4 * d)) :
    signature v ≠ signature (v.drop d) := by
  obtain ⟨p, hp, hpd, ea, eb, hl, hc⟩ := separating_entry v d hd hfit h
  intro he
  have heq := entry_agree he ea eb hl
  have hdiv : 0 < d / p := by
    have hmul := Nat.div_mul_cancel hpd
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hmul
    omega
  omega

end L12.Powers

/- Module Sparse -/
/-!
# Gaps between eligible primitive prefix lengths

For two eligible lengths p < q ≤ 2p, the shared segment of length 4p has
periods p and q. Subtraction produces a common divisor which is itself a
period. The q-letter prefix would be a proper power.
-/

namespace L12.Sparse

open L12.Powers

variable {α : Type} {w : List α} {N p q : Nat}

/-- Shift agreement within the first N letters. -/
def Period (w : List α) (N p : Nat) : Prop :=
  ∀ i, i + p < N → w[i]? = w[i + p]?

theorem eligible_period (hp : Eligible w p) (hn : N ≤ 4 * p) : Period w N p := by
  let u := w.take p
  have hu : u.length = p := by
    unfold u
    rw [List.length_take, Nat.min_eq_left hp.2.1]
  obtain ⟨t, ht⟩ := hp.2.2.2
  have h₁ : w.take (3 * p) = copies u 3 := by
    have hpre : copies u 3 <+: w :=
      (copies_prefix u (show 3 ≤ 4 by decide)).trans hp.2.2.2
    have he := (List.prefix_iff_eq_take.mp hpre).symm
    rw [length_copies, hu] at he
    exact he
  have h₂ : (w.drop p).take (3 * p) = copies u 3 := by
    have hx : w = (u ++ copies u 3) ++ t := ht.symm
    rw [hx, List.append_assoc, ← hu, List.drop_left]
    have hlen : 3 * u.length = (copies u 3).length := (length_copies ..).symm
    rw [hlen, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  intro i hi
  have he := congrArg (fun x : List α => x[i]?) (h₁.trans h₂.symm)
  have hi' : i < 3 * p := by omega
  simpa only [List.getElem?_take, if_pos hi', List.getElem?_drop, Nat.add_comm p i] using he

theorem subtract (hp : Period w N p) (hq : Period w N q)
    (hlt : p < q) (hs : p + q ≤ N) : Period w N (q - p) := by
  intro i hi
  by_cases h : i + q < N
  · have a := hq i h
    have b := hp (i + (q - p)) (by omega)
    rw [show i + (q - p) + p = i + q by omega] at b
    exact a.trans b.symm
  · have a := hp (i - p) (by omega)
    have b := hq (i - p) (by omega)
    rw [show i - p + p = i by omega] at a
    rw [show i - p + q = i + (q - p) by omega] at b
    exact a.symm.trans b

/-- A common divisor suffices, so identifying the greatest one is unnecessary. -/
theorem common_period (hp : Period w N p) (hq : Period w N q)
    (h₁ : 0 < p) (h₂ : 0 < q) (hs : p + q ≤ N) :
    ∃ g, 0 < g ∧ g ∣ p ∧ g ∣ q ∧ Period w N g := by
  generalize hsum : p + q = n
  induction n using Nat.strongRecOn generalizing p q
  rename_i n ih
  by_cases h : p < q
  · have hd := subtract hp hq h hs
    obtain ⟨g, hg, gp, gd, hper⟩ :=
      ih (p + (q - p)) (by omega) hp hd h₁ (by omega) (by omega) rfl
    have gq := Nat.dvd_add gp gd
    rw [Nat.add_sub_of_le (by omega : p ≤ q)] at gq
    exact ⟨g, hg, gp, gq, hper⟩
  by_cases h' : q < p
  · have hd := subtract hq hp h' (by omega)
    obtain ⟨g, hg, gd, gq, hper⟩ :=
      ih (p - q + q) (by omega) hd hq (by omega) h₂ (by omega) rfl
    have gp := Nat.dvd_add gd gq
    rw [Nat.sub_add_cancel (by omega : q ≤ p)] at gp
    exact ⟨g, hg, gp, gq, hper⟩
  have he : p = q := by omega
  exact ⟨p, h₁, Nat.dvd_refl _, he ▸ Nat.dvd_refl _, hp⟩

private theorem take_sum (w : List α) (i j : Nat) :
    w.take (i + j) = w.take i ++ (w.drop i).take j := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp
    | cons a w => simp [Nat.succ_add, ih]

theorem period_copies (hp : Period w N p) (k : Nat) (hk : k * p ≤ N) :
    w.take (k * p) = copies (w.take p) k := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have he : (w.drop p).take (k * p) = w.take (k * p) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take]
      split
      · rw [List.getElem?_drop, Nat.add_comm p i]
        exact (hp i (by omega)).symm
      · rfl
    rw [Nat.succ_mul, Nat.add_comm (k * p), take_sum, he, ih (by omega), copies]

/-- Consecutive eligible lengths, and indeed any two, more than double. -/
theorem gap (hp : Eligible w p) (hq : Eligible w q) (hlt : p < q) : 2 * p < q := by
  apply Nat.lt_of_not_ge
  intro hclose
  have ha := eligible_period hp (Nat.le_refl _)
  have hb := eligible_period hq (show 4 * p ≤ 4 * q by omega)
  obtain ⟨g, hg, gp, gq, hper⟩ := common_period ha hb hp.1 hq.1 (by omega)
  have hgp := Nat.le_of_dvd hp.1 gp
  obtain ⟨k, hk⟩ := gq
  have hkg : k * g = q := (Nat.mul_comm ..).trans hk.symm
  have htwo : 2 ≤ k := by
    by_cases h : k = 0
    · rw [h, Nat.zero_mul] at hkg
      omega
    by_cases h' : k = 1
    · rw [h', Nat.one_mul] at hkg
      omega
    omega
  have he := period_copies hper k (by omega)
  rw [hkg] at he
  have hlen : 0 < (w.take q).length := by
    rw [List.length_take, Nat.min_eq_left hq.2.1]
    exact hq.1
  exact (primitive_iff hlen).mp hq.2.2.1 _ k htwo he

end L12.Sparse

/- Module PhysicalPowers -/
/-!
Primitive-prefix signatures on either physical tape. The decoder is a
homomorphism on arbitrary cell strings, including fragments of tokens. This
allows primitivity to be reflected without assuming that a proposed root
ends at a boundary. The four-copy test then forces that boundary directly.
-/

namespace L12.PhysicalPowers

open L12.Blocks L12.Powers

variable (s : Side) (r : Bool)

theorem decode_append (u v : List Cell) :
    decode (u ++ v) = decode u ++ decode v := by
  simp [decode]

theorem code_copies (u : List Bool) (k : Nat) :
    code s r (copies u k) = copies (code s r u) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, code_append, ih, copies]

theorem decode_copies (u : List Cell) (k : Nat) :
    decode (copies u k) = copies (decode u) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, decode_append, ih, copies]

theorem prefix_code (u w : List Bool) :
    code s r u <+: code s r w ↔ u <+: w := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨decode t, ?_⟩
    simpa only [decode_append, decode_code] using congrArg decode h
  · rintro ⟨t,rfl⟩
    exact ⟨code s r t, (code_append s r u t).symm⟩

theorem repeated_code (u w : List Bool) (k : Nat) :
    copies (code s r u) k <+: code s r w ↔ copies u k <+: w := by
  rw [← code_copies, prefix_code]

private theorem positive_code (u : List Bool) (hu : 0 < u.length) :
    0 < (code s r u).length := by
  have h : code s r u ≠ [] := by
    intro h
    have ht : u = [] := (decode_code s r u).symm.trans (congrArg decode h)
    simp [ht] at hu
  exact List.length_pos_iff.mpr h

theorem primitive_code (u : List Bool) (hu : 0 < u.length) :
    Primitive (code s r u) ↔ Primitive u := by
  rw [primitive_iff (positive_code s r u hu), primitive_iff hu]
  constructor
  · intro h v k hk e
    exact h (code s r v) k hk (by rw [e,code_copies])
  · intro h v k hk e
    apply h (decode v) k hk
    simpa only [decode_code,decode_copies] using congrArg decode e

theorem count_code (w u : List Bool) (hu : 0 < u.length) :
    count (code s r w) (code s r u) = count w u := by
  have a := count_spec w u hu
  have b := count_spec (code s r w) _ (positive_code s r u hu)
  exact Nat.le_antisymm (a.2 _ ((repeated_code s r _ _ _).mp b.1))
    (b.2 _ ((repeated_code s r _ _ _).mpr a.1))

variable (w : List Bool)

theorem eligible_iff {p : Nat} (hp : p ≤ w.length) :
    Eligible (code s r w) (pos s r w p) ↔ Eligible w p := by
  by_cases hz : 0 < p
  · have hroot : 0 < (w.take p).length := by rw [List.length_take_of_le hp]; exact hz
    have hpos : 0 < pos s r w p := positive_code s r _ hroot
    simp only [Eligible, hpos, pos_le s r w p, take_code, primitive_code s r _ hroot,
      repeated_code, hz, hp, true_and]
  · have he : p = 0 := by omega
    subst p
    simp [Eligible, pos, code]

theorem entry_code {p : Nat} (hp : Eligible w p) :
    entry (code s r w) (pos s r w p) = entry w p := by
  rw [entry, take_code, entry, count_code s r w _ (by rw [List.length_take_of_le hp.2.1]; exact hp.1)]

/-- A repeated prefix starts its second copy at a token cut, in either direction. -/
theorem eligible_cut {i : Nat} (h : Eligible (code s r w) i) :
    Cut s r (code s r w) i := by
  have hi := h.1
  have hs := Sparse.eligible_period h (Nat.le_refl _) 0 (by omega)
  rw [Nat.zero_add] at hs
  refine ⟨h.2.1, ?_⟩
  rw [← hs]
  exact (cut_pos s r w 0).2

theorem eligible_physical (i : Nat) :
    Eligible (code s r w) i ↔ ∃ p, Eligible w p ∧ i = pos s r w p := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := (cut_iff s r w i).mp (eligible_cut s r w h)
    exact ⟨p,(eligible_iff s r w hp).mp h,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact (eligible_iff s r w hp.2.1).mpr hp

private theorem lengths_succ {α : Type} [DecidableEq α] (t : List α) (j : Nat) :
    lengths t (j+1) = lengths t j ++ if Eligible t j then [j] else [] := by
  by_cases h : Eligible t j <;> simp [lengths, List.range_succ, h]

private theorem lengths_gap {α : Type} [DecidableEq α] (t : List α) {a b : Nat}
    (h : a ≤ b) (gap : ∀ i, a ≤ i → i < b → ¬ Eligible t i) :
    lengths t b = lengths t a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    rw [lengths_succ, if_neg (gap b (by omega) (by omega)), List.append_nil]
    exact ih (by omega) (fun k lo hi => gap k lo (by omega))

theorem lengths_before (j : Nat) (hj : j ≤ w.length) :
    lengths (code s r w) (pos s r w j) = (lengths w j).map (pos s r w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j ≤ w.length := by omega
    have eq : lengths (code s r w) (pos s r w (j+1)) =
        lengths (code s r w) (pos s r w j + 1) := by
      apply lengths_gap _ (pos_lt s r w (Nat.lt_succ_self j) hj)
      intro k lo hi hk
      obtain ⟨u, hu, rfl⟩ := (eligible_physical s r w k).mp hk
      by_cases h : u ≤ j
      · exact Nat.not_lt_of_le ((pos_le_iff s r w hu.2.1 hj').mpr h) lo
      · exact Nat.not_lt_of_le ((pos_le_iff s r w hj hu.2.1).mpr (by omega)) hi
    rw [eq, lengths_succ, lengths_succ w, List.map_append, ih hj']
    by_cases h : Eligible w j <;> simp [eligible_iff s r w hj', h]

/-- Reindexing by physical width preserves the order and loses no candidates. -/
theorem lengths_code :
    lengths (code s r w) ((code s r w).length + 1) =
      (lengths w (w.length + 1)).map (pos s r w) := by
  have he : pos s r w w.length = (code s r w).length := by simp [pos]
  rw [← he, lengths_succ, lengths_succ w, List.map_append,
    lengths_before s r w w.length (Nat.le_refl _)]
  by_cases h : Eligible w w.length <;> simp [eligible_iff s r w (Nat.le_refl _), h]

theorem signature_code : signature (code s r w) = signature w := by
  rw [signature, signature, lengths_code, List.map_map]
  apply List.map_congr_left
  intro p hp
  exact entry_code s r w (of_decide_eq_true (List.mem_filter.mp hp).2)

theorem signature_interval {i j : Nat} (h : i ≤ j) :
    signature (slice (code s r w) (pos s r w i) (pos s r w j)) =
    signature (slice w i j) := by
  rw [slice_code s r w h, signature_code]

theorem signature_tape {i j : Nat} (h : i ≤ j) :
    signature (slice (tape s r w.length (Window.spell w))
        (pos s r (orient r w) i) (pos s r (orient r w) j)) =
    signature (slice (orient r w) i j) := by
  rw [tape_spell, signature_interval s r _ h]


/-! ## Testing powers by a single shifted equality -/

variable {α : Type}

theorem repeat_iff {t : List α} {p : Nat} (hp : p ≤ t.length) (k : Nat) :
    copies (t.take p) k <+: t ↔
      k * p ≤ t.length ∧ t.take (k*p-p) = (t.drop p).take (k*p-p) := by
  have ht := List.length_take_of_le hp
  constructor
  · intro h
    have hl := h.length_le
    rw [length_copies,ht] at hl
    refine ⟨hl,?_⟩
    cases k with
    | zero => simp
    | succ k =>
      have hk := (copies_prefix (t.take p) (Nat.le_succ k)).trans h
      have e := List.prefix_iff_eq_take.mp hk
      have e' := List.prefix_iff_eq_take.mp h
      rw [length_copies,ht] at e e'
      rw [Nat.succ_mul,Nat.add_sub_cancel,← e,List.take_drop,Nat.add_comm p,
        ← Nat.succ_mul,← e',copies]
      exact (show (t.take p ++ copies (t.take p) k).drop p = copies (t.take p) k by
        simpa only [ht] using
          (List.drop_left (l₁ := t.take p) (l₂ := copies (t.take p) k))).symm
  · rintro ⟨_,e⟩
    have per : Sparse.Period t (k*p) p := by
      intro i hi
      have ex := congrArg (fun u : List α => u[i]?) e
      simpa only [List.getElem?_take, if_pos (show i < k*p-p by omega),
        List.getElem?_drop,Nat.add_comm p i] using ex
    rw [List.prefix_iff_eq_take,length_copies,ht]
    exact (Sparse.period_copies per k (Nat.le_refl _)).symm

theorem entry_iff [DecidableEq α] {t : List α} {p : Nat}
    (hp : 0 < p) (h : p ≤ t.length) (v : Nat) :
    entry t p = v ↔ copies (t.take p) v <+: t ∧ ¬ copies (t.take p) (v+1) <+: t := by
  have spec := count_spec t (t.take p) (by rw [List.length_take_of_le h]; exact hp)
  unfold entry
  constructor
  · rintro rfl
    exact ⟨spec.1,fun he => Nat.not_succ_le_self _ (spec.2 _ he)⟩
  · rintro ⟨hv,hn⟩
    have hl := spec.2 _ hv
    have hu : ¬ v + 1 ≤ count t (t.take p) :=
      fun ge => hn ((copies_prefix (t.take p) ge).trans spec.1)
    omega

section Tests

open OMA.S_intermediate_vpl_l12_ac0

variable {n : Nat}

def segment (m a b : Nat) (x : Fin n → Sym) : List Cell :=
  slice (tape s r m (List.ofFn x)) a b

def span (s : Side) (n m a b : Nat) := min b (width s n m) - a

theorem segment_length (m a b : Nat) (x : Fin n → Sym) :
    (segment s r m a b x).length = span s n m a b := by
  simp only [segment,slice,List.length_drop,List.length_take,tape_length,List.length_ofFn,span]

theorem span_le (n m a b : Nat) : span s n m a b ≤ n := by
  have := width_le s n m
  unfold span
  omega

theorem segment_take (m a b k : Nat) (x : Fin n → Sym) :
    (segment s r m a b x).take k = segment s r m a (min (a+k) b) x := by
  rw [segment,slice,List.take_drop,List.take_take]
  rfl

theorem segment_drop (m a b k : Nat) (x : Fin n → Sym) :
    (segment s r m a b x).drop k = segment s r m (a+k) b x := by
  rw [segment,slice,List.drop_drop]
  rfl

theorem test_repeat (m a b p k : Nat) (hp : p ≤ span s n m a b) :
    Test n 6 (fun x => copies ((segment s r m a b x).take p) k <+: segment s r m a b x) := by
  by_cases h : k*p ≤ span s n m a b
  · refine (test_equal s r m a (min (a+(k*p-p)) b)
      (a+p) (min (a+p+(k*p-p)) b)).congr ?_
    intro x
    have hx : p ≤ (segment s r m a b x).length := by rw [segment_length]; exact hp
    rw [repeat_iff hx, segment_length, and_iff_right h, segment_take, segment_drop,
      segment_take]
    rfl
  · refine ((Test.fixed False).lift (by decide)).congr ?_
    intro x
    have hx : p ≤ (segment s r m a b x).length := by rw [segment_length]; exact hp
    rw [repeat_iff hx, segment_length]
    simp [h]

def Proper (t : List Cell) (p k : Nat) : Prop :=
  p < t.length ∧ k < t.length+1 ∧ 2 ≤ k ∧ t = copies (t.take p) k

theorem test_proper (m a b p k : Nat) :
    Test n 6 (fun x => Proper (segment s r m a b x) p k) := by
  by_cases h : p < span s n m a b ∧ k < span s n m a b + 1 ∧ 2 ≤ k ∧
      k*p = span s n m a b
  · obtain ⟨hp,hk,h2,he⟩ := h
    refine (test_repeat s r m a b p k (Nat.le_of_lt hp)).congr ?_
    intro x
    simp only [Proper,segment_length,hp,hk,h2,true_and]
    constructor
    · intro hx
      apply Eq.symm
      apply hx.eq_of_length
      rw [length_copies,List.length_take,segment_length,Nat.min_eq_left (Nat.le_of_lt hp),he]
    · intro eq
      exact ⟨[],by rw [List.append_nil,← eq]⟩
  · refine ((Test.fixed False).lift (by decide)).congr ?_
    intro x
    constructor
    · exact False.elim
    · rintro ⟨hp,hk,h2,eq⟩
      apply h
      have len := congrArg List.length eq
      rw [length_copies,List.length_take_of_le (Nat.le_of_lt hp)] at len
      rw [segment_length] at hp hk len
      exact ⟨hp,hk,h2,len.symm⟩

theorem test_primitive (m a b : Nat) :
    Test n 9 (fun x => Primitive (segment s r m a b x)) := by
  have bad : Test n 8 (fun x => ∃ p k : Fin (n+1),
      Proper (segment s r m a b x) p.val k.val) := by
    apply Test.ex
    intro p
    apply Test.ex
    intro k
    exact test_proper s r m a b p.val k.val
  apply bad.neg.congr
  intro x
  have hl : (segment s r m a b x).length ≤ n := by
    rw [segment_length]; exact span_le s n m a b
  constructor
  · rintro hn ⟨p,hp,k,hk,h2,eq⟩
    exact hn ⟨⟨p,by omega⟩,⟨k,by omega⟩,hp,hk,h2,eq⟩
  · rintro hn ⟨p,k,hp,hk,h2,eq⟩
    exact hn ⟨p.val,hp,k.val,hk,h2,eq⟩

theorem test_eligible (m a b p : Nat) :
    Test n 10 (fun x => Eligible (segment s r m a b x) p) := by
  by_cases h : 0 < p ∧ p ≤ span s n m a b
  · have pri := test_primitive (n := n) s r m a (min (a+p) b)
    have rep := test_repeat s r m a b p 4 h.2
    apply (pri.and (rep.lift (by decide))).congr
    intro x
    simp only [Eligible,segment_length,h.1,h.2,true_and,segment_take]
  · apply ((Test.fixed False).lift (by decide)).congr
    intro x
    constructor
    · exact False.elim
    · intro hp
      apply h
      exact ⟨hp.1, by rw [← segment_length s r m a b x]; exact hp.2.1⟩

/-- Each candidate and any proposed maximal value have constant-depth tests.
No count of eligible lengths is used here. -/
theorem test_entry (m a b p v : Nat) :
    Test n 11 (fun x => Eligible (segment s r m a b x) p ∧
      entry (segment s r m a b x) p = v) := by
  by_cases h : 0 < p ∧ p ≤ span s n m a b
  · have rep := test_repeat s r m a b p v h.2
    have more := test_repeat s r m a b p (v+1) h.2
    have exactCount := ((rep.lift (by decide : 6 ≤ 7)).and more.neg).lift (by decide : 8 ≤ 10)
    apply ((test_eligible s r m a b p).and exactCount).congr
    intro x
    have hx : p ≤ (segment s r m a b x).length := by rw [segment_length]; exact h.2
    rw [entry_iff h.1 hx]
  · apply ((Test.fixed False).lift (by decide)).congr
    intro x
    constructor
    · exact False.elim
    · rintro ⟨hp,_⟩
      apply h
      exact ⟨hp.1, by rw [← segment_length s r m a b x]; exact hp.2.1⟩

end Tests
end L12.PhysicalPowers

/- Module SparseTest -/
/-!
# Exact ranks and ordered values of sparse flags

The integer estimate cannot err by a whole unit when the true count is
at most ceil(log₂(n+2)). This applies to each prefix independently. A
parallel test recovers each value at its ordinal, so it can compare the
ordered value lists without comparing the positions of their flags.
-/

namespace L12.SparseTest

open L12.Select L12.Estimators

variable {n d h : Nat}

def Few (S : Flags n) : Prop :=
  ∀ w, (retained S w).length ≤ bits n

theorem count_exact (g : Gaps n h) (S : Flags n) (w : Input n)
    (few : (retained S w).length ≤ bits n) :
    count g S w = (retained S w).length := by
  have db : bits n ≤ B n := by
    unfold B
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hu := count_gap g S w
  have hl := count_low g S w
  have hc := count_percent g S w
  have hp := B_pos n
  apply Nat.le_antisymm _ hl
  apply Nat.le_of_not_lt
  intro he
  have large := Nat.mul_le_mul_right (16384 * B n)
    (show (retained S w).length + 1 ≤ count g S w from he)
  rw [Nat.succ_mul] at large
  omega

theorem count_test (g : Gaps n h) {S : Flags n} (few : Few S)
    (hs : ∀ i, Test n d (S i)) (k : Nat) :
    Test n (d + h + 3) (fun w => (retained S w).length = k) := by
  apply ((count_le_test g hs k).and ((count_ge_test g hs k).lift (Nat.le_succ _))).congr
  intro w
  rw [count_exact g S w (few w)]
  exact Nat.le_antisymm_iff.symm

/-- Positions strictly before a given cut, with the original flags. -/
def before (S : Flags n) (i : Cut n) : Flags n :=
  fun j w => j.val < i.val ∧ S j w

noncomputable def ordinal (S : Flags n) (w : Input n) (i : Cut n) : Nat :=
  (retained (before S i) w).length

theorem before_list (S : Flags n) (w : Input n) (i : Cut n) :
    retained (before S i) w = (retained S w).filter (fun j => decide (j < i.val)) := by
  classical
  unfold retained
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨a, rfl, hlt, ha⟩
    exact ⟨hlt, a, rfl, ha⟩
  · rintro ⟨hlt, a, rfl, ha⟩
    exact ⟨a, rfl, hlt, ha⟩

theorem Few.before {S : Flags n} (few : Few S) (i : Cut n) : Few (before S i) := by
  intro w
  rw [before_list]
  exact Nat.le_trans (List.length_filter_le ..) (few w)

theorem ordinal_exact (g : Gaps n h) {S : Flags n} (few : Few S)
    (w : Input n) (i : Cut n) : count g (before S i) w = ordinal S w i :=
  count_exact g _ w (few.before i w)

theorem ordinal_test (g : Gaps n h) {S : Flags n} (few : Few S)
    (hs : ∀ i, Test n d (S i)) (i : Cut n) (k : Nat) :
    Test n (d + h + 3) (fun w => ordinal S w i = k) := by
  apply count_test g (few.before i) _ k
  intro j
  by_cases hl : j.val < i.val
  · exact (hs j).congr (by intro w; simp [before, hl])
  · exact ((Test.fixed False).lift (Nat.zero_le _)).congr (by intro w; simp [before, hl])

/-! ## Selecting by ordinal -/

private theorem sorted_index {xs : List Nat} (ho : xs.Pairwise (· < ·)) {k i : Nat}
    (h : xs[k]? = some i) :
    (xs.filter fun j => decide (j < i)).length = k := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp ho
    cases k with
    | zero =>
      have he : x = i := Option.some.inj h
      subst i
      have hn : ((x :: xs).filter fun j => decide (j < x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        rw [decide_eq_true_iff]
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.lt_irrefl _
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hx j hj))
      rw [hn, List.length_nil]
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      have hl := hx i (List.mem_of_getElem? h)
      rw [List.filter_cons_of_pos (p := fun j => decide (j < i)) (a := x) (decide_eq_true hl), List.length_cons, ih ht h]

theorem cut_at (S : Flags n) (w : Input n) (i : Cut n) (k : Nat) :
    (retained S w)[k]? = some i.val ↔ S i w ∧ ordinal S w i = k := by
  have ho : (retained S w).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  unfold ordinal
  rw [before_list]
  constructor
  · intro h
    exact ⟨mem_val.mp (List.mem_of_getElem? h), sorted_index ho h⟩
  · rintro ⟨hi, he⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (mem_val.mpr hi)
    rw [← he, sorted_index ho hj]
    exact hj

abbrev Values (n : Nat) := Input n → Nat → Nat

noncomputable def ordered (S : Flags n) (v : Values n) (w : Input n) : List Nat :=
  (retained S w).map (v w)

/-- Values outside the selected positions have no requirements. -/
structure Tested (S : Flags n) (v : Values n) (d : Nat) : Prop where
  few : Few S
  flags : ∀ i, Test n d (S i)
  bounded : ∀ w i, S i w → v w i.val ≤ n
  tagged : ∀ i a : Cut n, Test n (d + 1) (fun w => S i w ∧ v w i.val = a.val)

theorem of_values {S : Flags n} {v : Values n} (few : Few S)
    (hs : ∀ i, Test n d (S i)) (bound : ∀ w i, S i w → v w i.val ≤ n)
    (hv : ∀ i a : Cut n, Test n d (fun w => v w i.val = a.val)) :
    Tested S v d :=
  ⟨few, hs, bound, fun i a => (hs i).and (hv i a)⟩

theorem ordered_get (S : Flags n) (v : Values n) (w : Input n) (k a : Nat) :
    (ordered S v w)[k]? = some a ↔
    ∃ i, ordinal S w i = k ∧ (S i w ∧ v w i.val = a) := by
  rw [ordered, List.getElem?_map]
  constructor
  · intro h
    cases he : (retained S w)[k]? with
    | none => rw [he] at h; contradiction
    | some j =>
      obtain ⟨i, rfl, _⟩ := mem_retained.mp (List.mem_of_getElem? he)
      obtain ⟨hi, hidx⟩ := (cut_at S w i k).mp he
      rw [he] at h
      exact ⟨i, hidx, hi, Option.some.inj h⟩
  · rintro ⟨i, hidx, hi, hv⟩
    rw [(cut_at S w i k).mpr ⟨hi, hidx⟩]
    exact congrArg some hv

theorem ordered_get_test (g : Gaps n h) {S : Flags n} {v : Values n}
    (t : Tested S v d) (k a : Cut n) :
    Test n (d + h + 5) (fun w => (ordered S v w)[k.val]? = some a.val) := by
  have each (i : Cut n) := (ordinal_test g t.few t.flags i k.val).and
    ((t.tagged i a).lift (by omega : d + 1 ≤ d + h + 3))
  exact (Test.ex each).congr (fun w => (ordered_get S v w k.val a.val).symm)

private theorem iff_test {P Q : Pred n} (hp : Test n d P) (hq : Test n d Q) :
    Test n (d + 3) (fun w => P w ↔ Q w) := by
  have a := hp.neg.or (hq.lift (Nat.le_succ _))
  have b := hq.neg.or (hp.lift (Nat.le_succ _))
  apply (a.and b).congr
  intro w
  exact ⟨fun z => ⟨fun p => z.1.resolve_left (fun hn => hn p),
    fun q => z.2.resolve_left (fun hn => hn q)⟩,
    fun e => ⟨Classical.or_iff_not_imp_left.mpr (fun nn => e.mp (Classical.byContradiction nn)),
      Classical.or_iff_not_imp_left.mpr (fun nn => e.mpr (Classical.byContradiction nn))⟩⟩

private theorem get_bounds {S : Flags n} {v : Values n} (t : Tested S v d) (w : Input n)
    (k a : Nat) (he : (ordered S v w)[k]? = some a) : k < n + 1 ∧ a < n + 1 := by
  have hlen : (ordered S v w).length ≤ n + 1 := by
    rw [ordered, List.length_map]
    unfold retained
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨i, _, hi, rfl⟩ := (ordered_get S v w k a).mp he
  exact ⟨Nat.lt_of_lt_of_le hk hlen, Nat.lt_succ_of_le (t.bounded w i hi)⟩

/-- Test all ordinal/value pairs in parallel, including absent ordinals. -/
theorem ordered_eq_test (g : Gaps n h) {S T : Flags n} {v u : Values n}
    (s : Tested S v d) (t : Tested T u d) :
    Test n (d + h + 10) (fun w => ordered S v w = ordered T u w) := by
  have each (k a : Cut n) := iff_test (ordered_get_test g s k a) (ordered_get_test g t k a)
  apply (Test.all (fun k => Test.all (each k))).congr
  intro w
  constructor
  · intro agree
    apply List.ext_getElem?
    intro k
    apply Option.ext
    intro a
    constructor
    · intro he
      obtain ⟨hk, ha⟩ := get_bounds s w k a he
      exact (agree ⟨k, hk⟩ ⟨a, ha⟩).mp he
    · intro he
      obtain ⟨hk, ha⟩ := get_bounds t w k a he
      exact (agree ⟨k, hk⟩ ⟨a, ha⟩).mpr he
  · intro he k a
    rw [he]

/-! ## Applying the doubling gap to primitive powers -/

variable {α : Type} [DecidableEq α]

private theorem doubling_length {D j : Nat} {xs : List Nat}
    (h : xs.Pairwise (· < ·)) (hj : j ≤ D)
    (low : ∀ i ∈ xs, 2 ^ j ≤ i) (high : ∀ i ∈ xs, i < 2 ^ D)
    (gap : ∀ i ∈ xs, ∀ k ∈ xs, i < k → 2 * i < k) :
    j + xs.length ≤ D := by
  induction xs generalizing j with
  | nil => exact hj
  | cons i xs ih =>
    obtain ⟨hi, ho⟩ := List.pairwise_cons.mp h
    have hl := low i List.mem_cons_self
    have hh := high i List.mem_cons_self
    have hnext : j + 1 ≤ D := by
      by_cases he : D ≤ j
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) he
        omega
      omega
    have sub : ∀ k ∈ xs, k ∈ i :: xs := fun k hk => List.mem_cons_of_mem _ hk
    have newlow : ∀ k ∈ xs, 2 ^ (j+1) ≤ k := by
      intro k hk
      have hg := gap i List.mem_cons_self k (sub k hk) (hi k hk)
      rw [Nat.pow_succ]
      omega
    have ht := ih ho hnext newlow (fun k hk => high k (sub k hk))
      (fun p hp q hq => gap p (sub p hp) q (sub q hq))
    rw [List.length_cons]
    omega

/-- The list of eligible lengths fits the exact-count range. -/
theorem lengths_sparse (z : List α) (hz : z.length ≤ n) :
    (Powers.lengths z (z.length + 1)).length ≤ bits n := by
  let xs := Powers.lengths z (z.length + 1)
  have elig : ∀ i ∈ xs, Powers.Eligible z i :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have ho : xs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hb : n + 2 ≤ 2 ^ bits n := (bits_le ..).mp (Nat.le_refl _)
  have hs : 0 + xs.length ≤ bits n :=
    doubling_length ho (Nat.zero_le _)
      (fun i hi => (elig i hi).1)
      (fun i hi => by have := (elig i hi).2.1; omega)
      (fun i hi k hk => Sparse.gap (elig i hi) (elig k hk))
  simpa using hs

theorem entry_bound {z : List α} {p : Nat} (hp : Powers.Eligible z p) :
    Powers.entry z p ≤ z.length := by
  have hlen : 0 < (z.take p).length := by rw [List.length_take_of_le hp.2.1]; exact hp.1
  have hl := (Powers.count_spec z _ hlen).1.length_le
  rw [Powers.length_copies] at hl
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ hlen) hl

def roots (x : Tails.Tape n α) : Flags n :=
  fun i w => Powers.Eligible (x w) i.val

def entries (x : Tails.Tape n α) : Values n :=
  fun w => Powers.entry (x w)

/-- Flags outside the actual word are false. Extending the search range
to the input bound n therefore preserves the ordered list exactly. -/
theorem retained_roots (x : Tails.Tape n α) (w : Input n) (hw : (x w).length ≤ n) :
    retained (roots x) w = Powers.lengths (x w) ((x w).length + 1) := by
  classical
  have full : retained (roots x) w = Powers.lengths (x w) (n + 1) := by
    unfold retained Powers.lengths
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact hj
    · exact fun h => ⟨⟨i, List.mem_range.mp hi⟩, rfl, h⟩
  rw [full]
  unfold Powers.lengths
  rw [show n + 1 = ((x w).length + 1) + (n - (x w).length) by omega,
    List.range_add, List.filter_append]
  have hz : (((List.range (n - (x w).length)).map (fun i => (x w).length + 1 + i)).filter
      fun p => decide (Powers.Eligible (x w) p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hh
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have := (of_decide_eq_true hh).2.1
    omega
  rw [hz, List.append_nil]

theorem roots_few (x : Tails.Tape n α) (hx : ∀ w, (x w).length ≤ n) : Few (roots x) := by
  intro w
  rw [retained_roots x w (hx w)]
  exact lengths_sparse _ (hx w)

theorem ordered_roots (x : Tails.Tape n α) (w : Input n) (hw : (x w).length ≤ n) :
    ordered (roots x) (entries x) w = Powers.signature (x w) := by
  rw [ordered, retained_roots x w hw]
  rfl

/-! ## Testing repeated prefixes, primitivity and maximal copy counts -/

/-- The prefix of length p exists and occurs at least k consecutive times. -/
def repeatAt (z : List α) (p k : Nat) : Prop :=
  p ≤ z.length ∧ Powers.copies (z.take p) k <+: z

omit [DecidableEq α] in
theorem repeat_iff (z : List α) (p k : Nat) :
    repeatAt z p k ↔ (p ≤ z.length ∧ k * p ≤ z.length) ∧ Sparse.Period z (k * p) p := by
  constructor
  · rintro ⟨hp, hc⟩
    have hu := List.length_take_of_le hp
    have hl := hc.length_le
    rw [Powers.length_copies, hu] at hl
    refine ⟨⟨hp, hl⟩, ?_⟩
    cases k with
    | zero =>
      intro i hi
      rw [Nat.zero_mul] at hi
      omega
    | succ k =>
      have hpre := (Powers.copies_prefix (z.take p) (Nat.le_succ k)).trans hc
      have he := (List.prefix_iff_eq_take.mp hpre).symm
      rw [Powers.length_copies, hu] at he
      have hall := (List.prefix_iff_eq_take.mp hc).symm
      rw [Powers.length_copies, hu, Nat.succ_mul, Nat.add_comm (k*p), Powers.copies] at hall
      have hdrop : (z.drop p).take (k * p) = Powers.copies (z.take p) k := by
        rw [List.take_drop, hall]
        have hd := List.drop_left (l₁ := z.take p) (l₂ := Powers.copies (z.take p) k)
        rw [hu] at hd
        exact hd
      intro i hi
      rw [Nat.succ_mul] at hi
      have hi' : i < k * p := by omega
      have ht := congrArg (fun l : List α => l[i]?) (he.trans hdrop.symm)
      simpa only [List.getElem?_take, if_pos hi', List.getElem?_drop, Nat.add_comm p i] using ht
  · rintro ⟨⟨hp, hl⟩, hper⟩
    exact ⟨hp, by rw [← Sparse.period_copies hper k (Nat.le_refl _)]; exact List.take_prefix _ _⟩

omit [DecidableEq α] in
theorem repeat_test {x : Tails.Tape n α} (hx : Tails.Access x d) (p k : Nat) :
    Test n (d + 2) (fun w => repeatAt (x w) p k) := by
  let check : Flags n := fun i w =>
    i.val + p < k * p → (x w)[i.val]? = (x w)[i.val + p]?
  have each : ∀ i, Test n d (check i) := by
    intro i
    by_cases hi : i.val + p < k * p
    · apply (hx.readTest i.val (i.val + p : Nat)).congr
      intro w
      simp only [check, hi, true_implies, Offset.readCell,
        if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)), Int.toNat_natCast]
    · exact ((Test.fixed True).lift (Nat.zero_le _)).congr (by intro w; simp [check, hi])
  have len (r : Nat) : Test n d (fun w => r ≤ (x w).length) :=
    (hx.lengthTest r).congr (by intro w; simp)
  apply (((len p).and (len (k*p))).and (Test.all each)).congr
  intro w
  rw [repeat_iff]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨h, ?_⟩
    intro i hi
    have hw := hx.bound w
    have hl := h.2
    exact ha ⟨i, by omega⟩ hi
  · rintro ⟨h, hper⟩
    exact ⟨h, fun i => hper i.val⟩

/-- Witnesses for a nonprimitive proposed root. Both the shorter root
length and the exponent are bounded by the input length. -/
def proper (x : Tails.Tape n α) (i : Cut n) : Pred n :=
  fun w => ∃ q k : Cut n,
    (q.val < i.val ∧ k.val ≤ i.val ∧ 2 ≤ k.val ∧ k.val * q.val = i.val) ∧
    repeatAt (x w) q.val k.val

omit [DecidableEq α] in
theorem root_iff (x : Tails.Tape n α) (i : Cut n) (w : Input n) :
    roots x i w ↔ (0 < i.val ∧ repeatAt (x w) i.val 4) ∧ ¬ proper x i w := by
  constructor
  · rintro ⟨hi, hlen, hp, hc⟩
    refine ⟨⟨hi, hlen, hc⟩, ?_⟩
    rintro ⟨q, k, ⟨_, _, hk, he⟩, hq, hrep⟩
    have hx := (List.prefix_iff_eq_take.mp hrep).symm
    rw [Powers.length_copies, List.length_take_of_le hq, he] at hx
    have hu : 0 < ((x w).take i.val).length := by rw [List.length_take_of_le hlen]; exact hi
    exact (Powers.primitive_iff hu).mp hp _ _ hk hx
  · rintro ⟨⟨hi, hlen, hc⟩, hproper⟩
    refine ⟨hi, hlen, ?_, hc⟩
    rintro ⟨q, hq, k, hki, hk, he⟩
    rw [List.length_take_of_le hlen] at hq hki
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at he
    have hl := congrArg List.length he
    rw [List.length_take_of_le hlen, Powers.length_copies,
      List.length_take_of_le (Nat.le_trans (Nat.le_of_lt hq) hlen)] at hl
    apply hproper
    refine ⟨⟨q, by omega⟩, ⟨k, by omega⟩, ⟨hq, by exact Nat.le_of_lt_succ hki, hk, hl.symm⟩,
      Nat.le_trans (Nat.le_of_lt hq) hlen, ?_⟩
    change Powers.copies ((x w).take q) k <+: x w
    rw [← he]
    exact List.take_prefix _ _

omit [DecidableEq α] in
theorem proper_test {x : Tails.Tape n α} (hx : Tails.Access x d) (i : Cut n) :
    Test n (d + 4) (proper x i) := by
  unfold proper
  apply Test.ex
  intro q
  apply Test.ex
  intro k
  by_cases h : q.val < i.val ∧ k.val ≤ i.val ∧ 2 ≤ k.val ∧ k.val * q.val = i.val
  · exact (repeat_test hx q.val k.val).congr (fun _ => ⟨fun r => ⟨h, r⟩, fun r => r.2⟩)
  · exact ((Test.fixed False).lift (Nat.zero_le _)).congr
      (fun _ => ⟨False.elim, fun r => h r.1⟩)

omit [DecidableEq α] in
theorem roots_test {x : Tails.Tape n α} (hx : Tails.Access x d) (i : Cut n) :
    Test n (d + 6) (roots x i) := by
  have pre := ((Test.fixed (0 < i.val)).lift (Nat.zero_le _)).and (repeat_test hx i.val 4)
  exact ((pre.lift (by omega : d + 3 ≤ d + 5)).and (proper_test hx i).neg).congr
    (fun w => (root_iff x i w).symm)

theorem entry_iff {z : List α} {p : Nat} (hp : Powers.Eligible z p) (k : Nat) :
    Powers.entry z p = k ↔ repeatAt z p k ∧ ¬ repeatAt z p (k + 1) := by
  have hu : 0 < (z.take p).length := by rw [List.length_take_of_le hp.2.1]; exact hp.1
  have hm := Powers.count_spec z _ hu
  unfold Powers.entry
  constructor
  · intro he
    rw [← he]
    refine ⟨⟨hp.2.1, hm.1⟩, ?_⟩
    intro hmore
    have := hm.2 _ hmore.2
    omega
  · rintro ⟨h, hnot⟩
    apply Nat.le_antisymm _ (hm.2 _ h.2)
    apply Nat.le_of_not_lt
    intro hlt
    exact hnot ⟨hp.2.1, (Powers.copies_prefix _ hlt).trans hm.1⟩

theorem tested_roots {x : Tails.Tape n α} (hx : Tails.Access x d) :
    Tested (roots x) (entries x) (d + 6) := by
  refine ⟨roots_few x hx.bound, roots_test hx, ?_, ?_⟩
  · intro w i hi
    exact Nat.le_trans (entry_bound hi) (hx.bound w)
  · intro i k
    have atLeast := repeat_test hx i.val k.val
    have fewer := (repeat_test hx i.val (k.val + 1)).neg
    have exactK := (atLeast.lift (Nat.le_succ _)).and fewer
    apply ((roots_test hx i).and (exactK.lift (by omega : d + 4 ≤ d + 6))).congr
    intro w
    exact ⟨fun h => ⟨h.1, (entry_iff h.1 k.val).mpr h.2⟩,
      fun h => ⟨h.1, (entry_iff h.1 k.val).mp h.2⟩⟩

/-- Equality of ordered maximal copy counts, with roots and their
multiplicities tested directly from the two physical tapes. -/
theorem signature_test {β : Type} [DecidableEq β] (g : Gaps n h)
    {x : Tails.Tape n α} {y : Tails.Tape n β} (hx : Tails.Access x d) (hy : Tails.Access y d) :
    Test n (d + h + 16) (fun w => Powers.signature (x w) = Powers.signature (y w)) := by
  rw [show d + h + 16 = d + 6 + h + 10 by omega]
  apply (ordered_eq_test g (tested_roots hx) (tested_roots hy)).congr
  intro w
  rw [ordered_roots x w (hx.bound w), ordered_roots y w (hy.bound w)]


/-- Concrete specialization to any two fixed oriented intervals of
the input, with the orientation encoded by the two index maps. -/
theorem view_test {m r : Nat} (g : Gaps n h)
    (i : Fin m → Fin n) (j : Fin r → Fin n) (hm : m ≤ n) (hr : r ≤ n) :
    Test n (h + 19) (fun w =>
      Powers.signature (Tails.view i w) = Powers.signature (Tails.view j w)) := by
  rw [show h + 19 = 3 + h + 16 by omega]
  exact signature_test g (Tails.view_access i hm) (Tails.view_access j hr)

end L12.SparseTest

/- Module Comparison -/
/-! Separate two nested words when they have a long common prefix. -/
namespace L12.Comparison
open L12.Branch L12.Powers
variable {α : Type} [DecidableEq α]

theorem sep_one (x z : List α) (hz : 0 < z.length)
    (he : (z ++ x).take (4*z.length) = x.take (4*z.length)) :
    signature (z ++ x) ≠ signature x := by
  have len := congrArg List.length he
  rw [List.length_take, List.length_take, List.length_append] at len
  have fit : 4*z.length ≤ x.length := by omega
  have h := separation (z ++ x) z.length hz
  rw [List.drop_left] at h
  exact h fit he

end L12.Comparison

/- Module Precheck -/
/-!
# Physical preliminary tests for a pair of intervals

The test takes the two physical endpoint pairs as fixed parameters.
The marked logical length is estimated from token starts. The ordered
copy-count signatures are computed separately on the two physical
segments. The scene hypotheses enter only in the correctness proof.
-/

namespace L12.Precheck

open L12.Blocks L12.Edges L12.Estimators

variable {n h : Nat}

/-- A true token start must precede the terminal cut. -/
def tokenStart (r : Bool) (t : List Cell) (c d p : Nat) : Prop :=
  (c ≤ p ∧ p < d ∧ p < t.length) ∧ Cut .marked r t p

def starts (n m : Nat) (r : Bool) (c d : Nat) : Select.Flags n :=
  fun p w => tokenStart r (tape .marked r m (List.ofFn w)) c d p.val

theorem starts_test (m : Nat) (r : Bool) (c d : Nat) (p : Select.Cut n) :
    Test n 5 (starts n m r c d p) := by
  unfold starts tokenStart
  simp only [tape_length, List.length_ofFn]
  exact ((Test.fixed _).lift (by decide : 0 ≤ 4)).and (test_cut .marked r m p.val)

/-- The interval endpoints are in the reading orientation on each tape. -/
def Pass (g : Estimators.Gaps n h) (m : Nat) (r : Bool) (a b c d : Nat) : Pred n :=
  fun w => Branch.Within (b - a) (lengthEstimate g (starts n m r c d) w) ∧
    Powers.signature (PhysicalPowers.segment .raw r m a b w) =
      Powers.signature (PhysicalPowers.segment .marked r m c d w)

private theorem tested (s : Side) (r : Bool) (m a b : Nat) :
    SparseTest.Tested
      (SparseTest.roots (n := n) (PhysicalPowers.segment s r m a b))
      (SparseTest.entries (PhysicalPowers.segment s r m a b)) 10 := by
  have hx : ∀ w : Select.Input n, (PhysicalPowers.segment s r m a b w).length ≤ n := by
    intro w
    rw [PhysicalPowers.segment_length]
    exact PhysicalPowers.span_le s n m a b
  refine ⟨SparseTest.roots_few _ hx, ?_, ?_, ?_⟩
  · exact fun i => PhysicalPowers.test_eligible s r m a b i.val
  · exact fun w _ hi => Nat.le_trans (SparseTest.entry_bound hi) (hx w)
  · exact fun i k => PhysicalPowers.test_entry s r m a b i.val k.val

theorem signatures_test (g : Gaps n h) (m : Nat) (r : Bool) (a b c d : Nat) :
    Test n (h + 20) (fun w =>
      Powers.signature (PhysicalPowers.segment .raw r m a b w) =
      Powers.signature (PhysicalPowers.segment .marked r m c d w)) := by
  rw [show h + 20 = 10 + h + 10 by omega]
  apply (SparseTest.ordered_eq_test g (tested .raw r m a b) (tested .marked r m c d)).congr
  intro w
  rw [SparseTest.ordered_roots, SparseTest.ordered_roots]
  · rw [PhysicalPowers.segment_length]
    exact PhysicalPowers.span_le _ _ _ _ _
  · rw [PhysicalPowers.segment_length]
    exact PhysicalPowers.span_le _ _ _ _ _

theorem pass_test (g : Gaps n h) (m : Nat) (r : Bool) (a b c d : Nat) :
    Test n (h + 21) (Pass g m r a b c d) := by
  have left := within_test g (starts_test m r c d) (b - a)
  exact (left.lift (by omega : 5 + h + 3 ≤ h + 20)).and (signatures_test g m r a b c d)

/-! ## Counting the marked cuts -/

private theorem starts_tally (m : Nat) (r : Bool) (c d : Nat) (w : Select.Input n) :
    (Select.retained (starts n m r c d) w).length =
      tally (n + 1) (tokenStart r (tape .marked r m (List.ofFn w)) c d) := by
  classical
  unfold tally Select.retained
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro p hp
  rw [decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact hi
  · exact fun h => ⟨⟨p, List.mem_range.mp hp⟩, rfl, h⟩

private theorem interval_tally {i j N : Nat} (hi : i ≤ j) (hj : j ≤ N) :
    tally N (fun p => i ≤ p ∧ p < j) = j - i := by
  classical
  let f : Nat → Bool := fun p => @decide _ (Classical.propDecidable (i ≤ p ∧ p < j))
  have iff_f (p : Nat) : f p = true ↔ i ≤ p ∧ p < j := by
    simp only [f, decide_eq_true_iff]
  have low : ((List.range i).filter f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp h
    exact Nat.not_le_of_lt (List.mem_range.mp hp) ((iff_f _).mp h).1
  have high : (((List.range (N-j)).map (fun p => j + p)).filter f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have := ((iff_f _).mp h).2
    omega
  have mid : (((List.range (j-i)).map (fun p => i + p)).filter f) =
      (List.range (j-i)).map (fun p => i + p) := by
    apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hq
    apply (iff_f _).mpr
    omega
  have split : List.range j = List.range i ++ (List.range (j-i)).map (fun p => i + p) := by
    rw [← List.range_add, Nat.add_sub_of_le hi]
  change ((List.range N).filter f).length = _
  rw [← Nat.add_sub_of_le hj, List.range_add, List.filter_append, high, List.append_nil,
    split, List.filter_append, low, List.nil_append, mid, List.length_map, List.length_range]

variable {xs ys : List Bool} {m : Nat} {r : Bool} {w : Select.Input n}

theorem starts_count (v : Scene .marked r ys m w) (y : Seg ys) :
    (Select.retained (starts n m r (pos .marked r ys y.i) (pos .marked r ys y.j)) w).length =
      y.word.length := by
  classical
  rw [starts_tally, v.word, tally_cuts .marked r ys v.le _ (fun _ hp => hp.2),
    y.length, ← interval_tally y.ij (Nat.le_succ_of_le y.lim)]
  unfold tally
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro p hp
  have hlim : p ≤ ys.length := Nat.le_of_lt_succ (List.mem_range.mp hp)
  simp only [decide_eq_true_iff, tokenStart, pos_le_iff .marked r ys y.bound hlim]
  constructor
  · rintro ⟨⟨hl, hr, _⟩, _⟩
    exact ⟨hl, Nat.lt_of_not_ge fun h => Nat.not_le_of_lt hr
      ((pos_le_iff .marked r ys y.lim hlim).mpr h)⟩
  · rintro ⟨hl, hr⟩
    have lt := pos_lt .marked r ys hr y.lim
    exact ⟨⟨hl, lt, Nat.lt_of_lt_of_le lt (pos_le .marked r ys y.j)⟩, cut_pos .marked r ys p⟩

/-- The same value with its error guarantee indexed by the logical length. -/
noncomputable def logicalEstimate (g : Gaps n h) (v : Scene .marked r ys m w) (y : Seg ys) :
    Branch.LengthEstimate (Estimators.B n) y.word.length := by
  let e := lengthEstimate g (starts n m r (pos .marked r ys y.i) (pos .marked r ys y.j)) w
  refine ⟨e.value, ?_, ?_⟩
  · rw [← starts_count v y]
    exact e.low
  · rw [← starts_count v y]
    exact e.high

/-! ## Logical interpretation on true tapes -/

theorem segment_signature {s : Side} (u : Scene s r xs m w) (x : Seg xs) :
    Powers.signature (PhysicalPowers.segment s r m (pos s r xs x.i) (pos s r xs x.j) w) =
    Powers.signature x.word := by
  rw [PhysicalPowers.segment, u.word, PhysicalPowers.signature_interval s r xs x.ij]
  rfl

theorem pass_iff (g : Gaps n h) (u : Scene .raw r xs m w)
    (v : Scene .marked r ys m w) (x : Seg xs) (y : Seg ys) :
    Pass g m r (pos .raw r xs x.i) (pos .raw r xs x.j)
      (pos .marked r ys y.i) (pos .marked r ys y.j) w ↔
    Branch.Within x.word.length (logicalEstimate g v y) ∧
      Powers.signature x.word = Powers.signature y.word := by
  have hl : pos .raw r xs x.j - pos .raw r xs x.i = x.word.length := by
    rw [raw_pos _ _ _ x.lim, raw_pos _ _ _ x.bound, x.length]
  rw [Pass, hl, segment_signature u x, segment_signature v y]
  rfl

theorem pass_equal (g : Gaps n h) (u : Scene .raw r xs m w)
    (v : Scene .marked r ys m w) (x : Seg xs) (y : Seg ys) (he : x.word = y.word) :
    Pass g m r (pos .raw r xs x.i) (pos .raw r xs x.j)
      (pos .marked r ys y.i) (pos .marked r ys y.j) w := by
  rw [pass_iff g u v x y, he]
  exact ⟨Branch.within_self _, rfl⟩

/-- After a successful preliminary check on strictly nested logical words,
the gap is small and a mismatch occurs before four times the gap. -/
theorem pass_nested (g : Gaps n h) (u : Scene .raw r xs m w)
    (v : Scene .marked r ys m w) (x : Seg xs) (y : Seg ys)
    (hn : Branch.Nested x.word y.word)
    (hp : Pass g m r (pos .raw r xs x.i) (pos .raw r xs x.j)
      (pos .marked r ys y.i) (pos .marked r ys y.j) w) :
    ∃ d, 500 * Estimators.B n * d ≤ x.word.length ∧
      (x.word.length + d = y.word.length ∨ y.word.length + d = x.word.length) ∧
      x.word.take (4 * d) ≠ y.word.take (4 * d) := by
  obtain ⟨hw, hs⟩ := (pass_iff g u v x y).mp hp
  obtain ⟨z, hz, hside⟩ := hn
  have gap : x.word.length + z.length = y.word.length ∨
      y.word.length + z.length = x.word.length := by
    rcases hside with he | he
    · rw [he, List.length_append]
      omega
    · rw [he, List.length_append]
      omega
  refine ⟨z.length, Branch.within_gap (B_pos n) (logicalEstimate g v y) hw gap, gap, ?_⟩
  intro he
  rcases hside with hleft | hright
  · rw [hleft] at hs he
    exact Comparison.sep_one x.word z hz he.symm hs.symm
  · rw [hright] at hs he
    exact Comparison.sep_one y.word z hz he hs

end L12.Precheck

/- Module Turn -/
/-!
# Changing the reading direction

A transition chooses a prefix in the current orientation. Reflection
turns that prefix into the next segment, with its new physical origin at
the reflected prefix end. The same rule initializes the reversed prefixes
of a matching grammar word.
-/

namespace L12.Turn

open L12.Blocks L12.Edges

variable {n m : Nat} {s : Side} {r : Bool} {xs : List Bool} {w : Select.Input n}

theorem scene_width (u : Scene s r xs m w) :
    (code s r xs).length = width s n m := by
  rw [← u.word, tape_length, List.length_ofFn]

/-- Reading in the opposite direction reverses the ambient logical word. -/
theorem scene_rev (u : Scene s r xs m w) : Scene s (!r) xs.reverse m w := by
  constructor
  rw [Multiplicity.reverse_code, ← u.word]
  cases r <;> simp [tape, orient]

theorem slice_rev {α : Type} (z : List α) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ z.length) :
    slice z.reverse (z.length - j) (z.length - i) = (slice z i j).reverse := by
  rw [slice, slice, List.take_reverse, Nat.sub_sub_self (Nat.le_trans hij hj),
    List.drop_reverse, List.length_drop, List.drop_take,
    show z.length - i - (z.length - j) = j - i by omega]

/-- The reversed prefix is now a segment in the reversed global tape. -/
def flip (x : Seg xs) (p : List Bool) (hp : Branch.Begins x.word p) : Seg xs.reverse where
  i := xs.length - (x.i + p.length)
  j := xs.length - x.i
  ij := by
    have := (x.sub hp).1
    omega
  lim := by rw [List.length_reverse]; exact Nat.sub_le _ _

theorem flip_word (x : Seg xs) (p : List Bool) (hp : Branch.Begins x.word p) :
    (flip x p hp).word = p.reverse := by
  obtain ⟨hi, he⟩ := x.sub hp
  change slice xs.reverse (xs.length - (x.i + p.length)) (xs.length - x.i) = p.reverse
  rw [slice_rev xs (Nat.le_add_right _ _) (Nat.le_trans hi x.lim), he]

theorem flip_start (u : Scene s r xs m w) (x : Seg xs) (p : List Bool)
    (hp : Branch.Begins x.word p) :
    pos s (!r) xs.reverse (flip x p hp).i =
      width s n m - (pos s r xs x.i + (code s r p).length) := by
  change pos s (!r) xs.reverse (xs.length - (x.i + p.length)) = _
  rw [Multiplicity.reverse_pos s r xs (Nat.le_trans (x.sub hp).1 x.lim),
    scene_width u, end_pre s r x hp]

theorem flip_end (u : Scene s r xs m w) (x : Seg xs) (p : List Bool)
    (hp : Branch.Begins x.word p) :
    pos s (!r) xs.reverse (flip x p hp).j = width s n m - pos s r xs x.i := by
  change pos s (!r) xs.reverse (xs.length - x.i) = _
  rw [Multiplicity.reverse_pos s r xs x.bound, scene_width u]

theorem flip_coords (u : Scene s r xs m w) (x : Seg xs) (p : List Bool)
    (hp : Branch.Begins x.word p) :
    pos s (!r) xs.reverse (flip x p hp).i =
      width s n m - (pos s r xs x.i + (code s r p).length) ∧
    pos s (!r) xs.reverse (flip x p hp).j = width s n m - pos s r xs x.i :=
  ⟨flip_start u x p hp, flip_end u x p hp⟩

/-- The initial segment for a prefix ending after i logical letters. -/
def init (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) : Seg xs.reverse where
  i := xs.length - i
  j := xs.length
  ij := by omega
  lim := Nat.le_of_eq List.length_reverse.symm

theorem init_word (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    (init xs i hi).word = (xs.take i).reverse := by
  change (xs.reverse.take xs.length).drop (xs.length - i) = _
  rw [List.take_of_length_le (Nat.le_of_eq (List.length_reverse (as := xs))),
    List.reverse_take]

theorem init_start (s : Side) (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    pos s true xs.reverse (init xs i hi).i = (code s false xs).length - pos s false xs i :=
  Multiplicity.reverse_pos s false xs hi

theorem init_end (s : Side) (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    pos s true xs.reverse (init xs i hi).j = (code s false xs).length := by
  change (code s true (xs.reverse.take xs.length)).length = _
  rw [List.take_of_length_le (Nat.le_of_eq (List.length_reverse (as := xs))),
    code_reverse, List.length_reverse]

theorem init_raw (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    pos .raw true xs.reverse (init xs i hi).i = xs.length - i ∧
    pos .raw true xs.reverse (init xs i hi).j = xs.length := by
  rw [init_start, init_end, raw_length, raw_pos _ _ _ hi]
  exact ⟨rfl, rfl⟩

theorem init_marked (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    pos .marked true xs.reverse (init xs i hi).i =
      (Grammar.encoded xs).length - Grammar.cut xs i ∧
    pos .marked true xs.reverse (init xs i hi).j = (Grammar.encoded xs).length := by
  rw [init_start, init_end, marked_length, marked_pos]
  exact ⟨rfl, rfl⟩

/-- Input equality is the only assumption needed to obtain both starting
scenes, including when the word has length zero. -/
theorem scene_spell (s : Side) (r : Bool) (hw : List.ofFn w = Window.spell xs) :
    Scene s r (orient r xs) xs.length w := by
  constructor
  rw [hw, tape_spell]

theorem init_scenes (hw : List.ofFn w = Window.spell xs) :
    Scene .raw true xs.reverse xs.length w ∧ Scene .marked true xs.reverse xs.length w :=
  ⟨scene_spell .raw true hw, scene_spell .marked true hw⟩

theorem spell_widths (hw : List.ofFn w = Window.spell xs) :
    width .raw n xs.length = xs.length ∧
    width .marked n xs.length = (Grammar.encoded xs).length := by
  exact ⟨(scene_width (scene_spell .raw false hw)).symm.trans (raw_length false xs),
    (scene_width (scene_spell .marked false hw)).symm.trans (marked_length false xs)⟩

/-- The two candidate cuts can be different. Comparing the resulting
segments means comparing reversed prefixes of the same logical word. -/
theorem initial (hw : List.ofFn w = Window.spell xs)
    (i j : Nat) (hi : i ≤ xs.length) (hj : j ≤ xs.length) :
    Scene .raw true xs.reverse xs.length w ∧ Scene .marked true xs.reverse xs.length w ∧
    (init xs i hi).word = (xs.take i).reverse ∧
    (init xs j hj).word = (xs.take j).reverse ∧
    pos .raw true xs.reverse (init xs i hi).i = xs.length - i ∧
    pos .raw true xs.reverse (init xs i hi).j = xs.length ∧
    pos .marked true xs.reverse (init xs j hj).i =
      (Grammar.encoded xs).length - Grammar.cut xs j ∧
    pos .marked true xs.reverse (init xs j hj).j = (Grammar.encoded xs).length := by
  obtain ⟨u, v⟩ := init_scenes hw
  obtain ⟨a, b⟩ := init_raw xs i hi
  exact ⟨u, v, init_word xs i hi, init_word xs j hj, a, b, init_marked xs j hj⟩

end L12.Turn

/- Module Parallel -/
/-!
# Verifying physical runs by independent slot reads

A state at index i is reconstructed from the fixed initial data and at
most the preceding two endpoints on each tape. A step also inspects the
current endpoint. All endpoints come from independent tests on the same
input. We first prove the precise correspondence with Runs. We then
compile a bounded family of conjunctions and disjunctions with the Test
calculus. No estimate for the probability of a path is needed.
-/

namespace L12.Parallel
open L12.Select L12.LineCodes

variable {n W Z a b c d : Nat} {w : Input n} {r : Bool} {M : Machine n}
  {l t : List (Cut n)} {e f : Cut n}

/-! ## Nonrecursive coordinates for every step -/

theorem Runs.same_length (g : Runs M W Z w r a b c d l t) :
    l.length = t.length := by
  induction g with
  | stop => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

def atCut (l : List (Cut n)) (i : Nat) : Nat := (l.getD i 0).val

/-- p is the preceding cut and q the cut before p. All differences use
natural subtraction, exactly as in Runs, even if a decoded cut is outside
the physical tape. -/
def origin (W a i p : Nat) := if i = 0 then a else W-p

def finish (W a b i q : Nat) :=
  if i = 0 then b else W - origin W a (i-1) q

def startAt (W a : Nat) (l : List (Cut n)) (i : Nat) :=
  origin W a i (atCut l (i-1))

def endAt (W a b : Nat) (l : List (Cut n)) (i : Nat) :=
  finish W a b i (atCut l (i-2))

theorem shift_start (W a : Nat) (e : Cut n) (l : List (Cut n)) (i : Nat) :
    startAt W a (e::l) (i+1) = startAt W (W-e.val) l i := by
  cases i <;> simp [startAt,origin,atCut]

theorem end_succ (W a b : Nat) (l : List (Cut n)) (i : Nat) :
    endAt W a b l (i+1) = W-startAt W a l i := by
  simp [endAt,finish,startAt]

theorem shift_end (W a b : Nat) (e : Cut n) (l : List (Cut n)) (i : Nat) :
    endAt W a b (e::l) (i+1) = endAt W (W-e.val) (W-a) l i := by
  cases i with
  | zero => rfl
  | succ i => rw [end_succ,shift_start,end_succ]

def moveAt (M : Machine n) (W Z : Nat) (w : Input n) (r : Bool)
    (a b c d : Nat) (l t : List (Cut n)) (i : Nat) : Prop :=
  M.step (direction r i) (startAt W a l i) (endAt W a b l i)
    (startAt Z c t i) (endAt Z c d t i) (atCut l i) (atCut t i) w

def haltAt (M : Machine n) (W Z : Nat) (w : Input n) (r : Bool)
    (a b c d : Nat) (l t : List (Cut n)) (i : Nat) : Prop :=
  M.stop (direction r i) (startAt W a l i) (endAt W a b l i)
    (startAt Z c t i) (endAt Z c d t i) w

theorem move_shift (i : Nat) :
    moveAt M W Z w r a b c d (e::l) (f::t) (i+1) ↔
    moveAt M W Z w (!r) (W-e.val) (W-a) (Z-f.val) (Z-c) l t i := by
  rw [moveAt,moveAt,direction,shift_start,shift_start,shift_end,shift_end]
  simp only [atCut,List.getD_cons_succ]

theorem halt_shift (i : Nat) :
    haltAt M W Z w r a b c d (e::l) (f::t) (i+1) ↔
    haltAt M W Z w (!r) (W-e.val) (W-a) (Z-f.val) (Z-c) l t i := by
  rw [haltAt,haltAt,direction,shift_start,shift_start,shift_end,shift_end]

/-- Both lists may be empty. In that case only the initial stop is tested. -/
theorem runs_iff (lengths : l.length = t.length) :
    Runs M W Z w r a b c d l t ↔
    (∀ i, i < l.length → moveAt M W Z w r a b c d l t i) ∧
    haltAt M W Z w r a b c d l t l.length := by
  induction l generalizing t r a b c d with
  | nil =>
    cases t with
    | cons => contradiction
    | nil =>
      constructor
      · intro g
        cases g with
        | stop ok => exact ⟨by simp,ok⟩
      · exact fun ok => .stop ok.2
  | cons e l ih =>
    cases t with
    | nil => contradiction
    | cons f t =>
      have eq : l.length = t.length := Nat.succ.inj lengths
      constructor
      · intro g
        cases g with
        | step act tail =>
          obtain ⟨moves,halt⟩ := (ih eq).mp tail
          refine ⟨?_,(halt_shift _).mpr halt⟩
          intro i hi
          cases i with
          | zero => exact act
          | succ i => exact (move_shift i).mpr (moves i (Nat.lt_of_succ_lt_succ hi))
      · rintro ⟨moves,halt⟩
        apply Runs.step (moves 0 (Nat.succ_pos _))
        apply (ih eq).mpr
        exact ⟨fun i hi => (move_shift i).mp (moves (i+1) (Nat.succ_lt_succ hi)),
          (halt_shift _).mp halt⟩

/-! ## Reading the same listed positions at all tests -/

variable {α β : Type} {dl hl dr hr q : Nat}
  {L : Decoder n dl hl α} {R : Decoder n dr hr β} {j k : Slot n}

/-- A semantic specification of one slot. The length is fixed by the slot,
and does not need to be counted on the input. -/
def Reads (D : Decoder n dl hl α) (W : Nat) (r : Bool) (j : Slot n)
    (w : Input n) (l : List (Cut n)) : Prop :=
  arity (slot W j) = l.length ∧
    ∀ i, ∀ hi : i < l.length, D.read W r j i (l[i]'hi) w

theorem Reads.bound (g : Reads L W r j w l) : l.length ≤ n+2 :=
  g.1 ▸ arity_bound W j

theorem Reads.valid (g : Reads L W r j w l) : L.Valid W r j w := by
  intro i
  exact ⟨_,g.2 i.val (Nat.lt_of_lt_of_eq i.isLt g.1)⟩

theorem reads_of_valid (v : L.Valid W r j w) : ∃ l, Reads L W r j w l := by
  obtain ⟨values,each⟩ := Classical.axiomOfChoice v
  refine ⟨List.ofFn values,List.length_ofFn.symm,?_⟩
  intro i hi
  rw [List.getElem_ofFn]
  exact each ⟨i,by simpa using hi⟩

/-- With out-of-range queries conventionally equal to zero, the same
lookup can handle the initial and terminal states. -/
def lookup (D : Decoder n dl hl α) (W : Nat) (r : Bool) (j : Slot n)
    (i : Nat) (use : Nat → Pred n) : Pred n :=
  if i < arity (slot W j) then fun w => ∃ p, D.read W r j i p w ∧ use p.val w
  else use 0

theorem lookup_iff (g : Reads L W r j w l) (i : Nat) (use : Nat → Pred n) :
    lookup L W r j i use w ↔ use (atCut l i) w := by
  rw [lookup,g.1,atCut,List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [if_pos hi,List.getElem?_eq_getElem hi]
    constructor
    · rintro ⟨p,hp,used⟩
      rw [Decoder.read_unique hp (g.2 i hi)] at used
      exact used
    · exact fun used => ⟨_,g.2 i hi,used⟩
  · rw [if_neg hi,List.getElem?_eq_none (by omega)]
    rfl

theorem lookup_test (D : Decoder n dl hl α) (W : Nat) (r : Bool) (j : Slot n) (i : Nat)
    (limit : dl + 2*hl + 9 ≤ q) {use : Nat → Pred n}
    (cost : ∀ p, Test n q (use p)) : Test n (q+2) (lookup D W r j i use) := by
  unfold lookup
  split
  · exact Test.ex (fun p => ((D.read_test W r j i p).lift limit).and (cost _))
  · exact (cost 0).lift (by omega)

/-- Tester for one tape. The continuation receives start, end and
prospective next cut, in that order. -/
def frame (D : Decoder n dl hl α) (W : Nat) (r : Bool) (j : Slot n)
    (a b i : Nat) (use : Nat → Nat → Nat → Pred n) : Pred n :=
  lookup D W r j (i-1) fun p =>
  lookup D W r j (i-2) fun z =>
  lookup D W r j i fun e =>
    use (origin W a i p) (finish W a b i z) e

theorem frame_iff (g : Reads L W r j w l) (a b i : Nat)
    (use : Nat → Nat → Nat → Pred n) :
    frame L W r j a b i use w ↔
      use (startAt W a l i) (endAt W a b l i) (atCut l i) w := by
  unfold frame
  rw [lookup_iff g,lookup_iff g,lookup_iff g]
  rfl

theorem frame_test (D : Decoder n dl hl α) (W : Nat) (r : Bool)
    (j : Slot n) (a b i : Nat) (limit : dl + 2*hl + 9 ≤ q)
    {use : Nat → Nat → Nat → Pred n}
    (cost : ∀ x y z, Test n q (use x y z)) :
    Test n (q+6) (frame D W r j a b i use) := by
  apply lookup_test (q := q+4) _ _ _ _ _ (by omega)
  intro p
  apply lookup_test (q := q+2) _ _ _ _ _ (by omega)
  intro z
  apply lookup_test _ _ _ _ _ limit
  intro e
  exact cost _ _ _

/-! ## The pair of slots and the bounded machine tests -/

/-- The local machine predicates are tested at fixed numeric arguments. -/
structure Local (M : Machine n) (q : Nat) : Prop where
  halt : ∀ r a b c d, Test n q (M.stop r a b c d)
  move : ∀ r a b c d e f, Test n q (M.step r a b c d e f)

def frames (L : Decoder n dl hl α) (R : Decoder n dr hr β) (W Z : Nat) (r : Bool)
    (j k : Slot n) (a b c d i : Nat)
    (use : Nat → Nat → Nat → Nat → Nat → Nat → Pred n) : Pred n :=
  frame L W r j a b i fun x y p =>
  frame R Z r k c d i fun z t u =>
    use x y z t p u

theorem frames_iff (raw : Reads L W r j w l) (marked : Reads R Z r k w t)
    (a b c d i : Nat) (use : Nat → Nat → Nat → Nat → Nat → Nat → Pred n) :
    frames L R W Z r j k a b c d i use w ↔
      use (startAt W a l i) (endAt W a b l i) (startAt Z c t i) (endAt Z c d t i)
        (atCut l i) (atCut t i) w := by
  rw [frames,frame_iff raw,frame_iff marked]

theorem frames_test (L : Decoder n dl hl α) (R : Decoder n dr hr β) (W Z : Nat)
    (r : Bool) (j k : Slot n) (a b c d i : Nat)
    (left : dl + 2*hl + 9 ≤ q) (right : dr + 2*hr + 9 ≤ q)
    {use : Nat → Nat → Nat → Nat → Nat → Nat → Pred n}
    (cost : ∀ x y z t p u, Test n q (use x y z t p u)) :
    Test n (q+12) (frames L R W Z r j k a b c d i use) := by
  apply frame_test (q := q+6) _ _ _ _ _ _ _ (by omega)
  intro x y p
  apply frame_test _ _ _ _ _ _ _ right
  intro z t u
  exact cost _ _ _ _ _ _

/-- The final step is a separate test. This permits n+2 step checks with
the existing fan-in bound, including the case of zero steps. -/
def checkPair (M : Machine n) (L : Decoder n dl hl α) (R : Decoder n dr hr β)
    (W Z : Nat) (r : Bool) (a b c d : Nat) (j k : Slot n) : Pred n := fun w =>
  let len := arity (slot W j)
  (len = arity (slot Z k) ∧ L.Valid W r j w ∧ R.Valid Z r k w) ∧
  (∀ i : Fin len, frames L R W Z r j k a b c d i.val (M.step (direction r i.val)) w) ∧
  frames L R W Z r j k a b c d len
    (fun x y z t _ _ => M.stop (direction r len) x y z t) w

theorem checkPair_iff :
    checkPair M L R W Z r a b c d j k w ↔
      ∃ l t, Reads L W r j w l ∧ Reads R Z r k w t ∧ Runs M W Z w r a b c d l t := by
  constructor
  · rintro ⟨⟨len,vl,vr⟩,steps,stop⟩
    obtain ⟨l,raw⟩ := reads_of_valid vl
    obtain ⟨t,marked⟩ := reads_of_valid vr
    have eq := raw.1.symm.trans (len.trans marked.1)
    refine ⟨l,t,raw,marked,(runs_iff eq).mpr ⟨?_,?_⟩⟩
    · intro i hi
      have fit : i < arity (slot W j) := Nat.lt_of_lt_of_eq hi raw.1.symm
      exact (frames_iff raw marked _ _ _ _ _ _).mp (steps ⟨i,fit⟩)
    · rw [← raw.1]
      exact (frames_iff raw marked _ _ _ _ _ _).mp stop
  · rintro ⟨l,t,raw,marked,g⟩
    have len := raw.1.trans (g.same_length.trans marked.1.symm)
    obtain ⟨steps,stop⟩ := (runs_iff g.same_length).mp g
    refine ⟨⟨len,raw.valid,marked.valid⟩,?_,?_⟩
    · intro i
      rw [frames_iff raw marked]
      exact steps i.val (Nat.lt_of_lt_of_eq i.isLt raw.1)
    · rw [frames_iff raw marked,raw.1]
      exact stop

theorem checkPair_test (cost : Local M q) (L : Decoder n dl hl α)
    (R : Decoder n dr hr β) (W Z : Nat) (r : Bool) (a b c d : Nat) (j k : Slot n)
    (left : dl + 2*hl + 9 ≤ q) (right : dr + 2*hr + 9 ≤ q) :
    Test n (q+15) (checkPair M L R W Z r a b c d j k) := by
  apply Test.and
  · apply Test.and
    · exact (Test.fixed _).lift (Nat.zero_le _)
    apply Test.and
    · exact (L.valid_test W r j).lift (by omega)
    · exact (R.valid_test Z r k).lift (by omega)
  · apply Test.and
    · apply Test.all_fin (arity_bound W j)
      intro i
      exact frames_test L R W Z r j k a b c d i.val left right (cost.move _)
    · apply Test.lift (d := q+12) _ (by omega)
      apply frames_test L R W Z r j k a b c d _ left right
      intro x y z t _ _
      exact cost.halt _ _ _ _ _

/-! ## Existence of a decoded run -/

/-- The initial direction is true. The existential quantifiers range
over two fixed, polynomial-size sets of slots. -/
def Decoded (M : Machine n) (L : Decoder n dl hl α) (R : Decoder n dr hr β)
    (W Z a b c d : Nat) : Pred n :=
  fun w => ∃ j k, checkPair M L R W Z true a b c d j k w

theorem decoded_iff :
    Decoded M L R W Z a b c d w ↔
      ∃ l t, Runs M W Z w true a b c d l t ∧
        (∃ j, Reads L W true j w l) ∧ (∃ k, Reads R Z true k w t) := by
  constructor
  · rintro ⟨j,k,ok⟩
    obtain ⟨l,t,left,right,run⟩ := checkPair_iff.mp ok
    exact ⟨l,t,run,⟨j,left⟩,⟨k,right⟩⟩
  · rintro ⟨l,t,run,⟨j,left⟩,⟨k,right⟩⟩
    exact ⟨j,k,checkPair_iff.mpr ⟨l,t,left,right,run⟩⟩

theorem sound (g : Decoded M L R W Z a b c d w) :
    ∃ l t, Runs M W Z w true a b c d l t := by
  obtain ⟨l,t,run,_,_⟩ := decoded_iff.mp g
  exact ⟨l,t,run⟩

theorem sound_bounded (g : Decoded M L R W Z a b c d w) :
    ∃ l t, l.length = t.length ∧ l.length ≤ n+2 ∧ Runs M W Z w true a b c d l t := by
  obtain ⟨l,t,run,⟨_,left⟩,_⟩ := decoded_iff.mp g
  exact ⟨l,t,run.same_length,left.bound,run⟩

/-- A slot already carries the required length bound via arity_bound. -/
theorem complete (run : Runs M W Z w true a b c d l t)
    (left : Reads L W true j w l) (right : Reads R Z true k w t) :
    Decoded M L R W Z a b c d w :=
  decoded_iff.mpr ⟨l,t,run,⟨j,left⟩,⟨k,right⟩⟩

theorem complete_of_slots (run : Runs M W Z w true a b c d l t)
    (left : ∃ j, Reads L W true j w l) (right : ∃ k, Reads R Z true k w t) :
    Decoded M L R W Z a b c d w :=
  decoded_iff.mpr ⟨l,t,run,left,right⟩

theorem reads_empty (L : Decoder n dl hl α) (W : Nat) (r : Bool) (w : Input n) :
    ∃ j, Reads L W r j w [] := by
  obtain ⟨j,hj⟩ := empty_slot n W
  exact ⟨j,by rw [hj]; rfl,by simp⟩

theorem initial_stop (L : Decoder n dl hl α) (R : Decoder n dr hr β)
    (halt : M.stop true a b c d w) : Decoded M L R W Z a b c d w :=
  complete_of_slots (.stop halt) (reads_empty ..) (reads_empty ..)

/-- Direct adapter from the one-tape coverage theorem to the Reads
predicate on the list of oriented endpoint cuts. -/
theorem reads_chain [DecidableEq α] {u : Item n} {rest : List (Item n)}
    (chain : L.Chain w W r u rest) (s : Shrinks u rest) :
    ∃ j, Reads L W r j w ((u::rest).map Item.e) := by
  obtain ⟨j,len,points⟩ := L.cover_slot chain s
  refine ⟨j,by rw [List.length_map,len],?_⟩
  intro i hi
  rw [List.getElem_map]
  exact points i (by simpa using hi)

/-- The depth surcharge is 15 for local checks and 55 per slot index.
The same bound applies to every length, including the empty word. -/
theorem test (cost : Local M q) (L : Decoder n dl hl α) (R : Decoder n dr hr β)
    (W Z a b c d : Nat) (left : dl + 2*hl + 9 ≤ q) (right : dr + 2*hr + 9 ≤ q) :
    Test n (q+125) (Decoded M L R W Z a b c d) := by
  apply Test.ex_pow (k := 55) (d := q+70)
  intro j
  apply Test.ex_pow (k := 55) (d := q+15)
  intro k
  exact checkPair_test cost L R W Z true a b c d j k left right

theorem decoded_test (cost : Local M q) (L : Decoder n dl hl α) (R : Decoder n dr hr β)
    (W Z a b c d : Nat) :
    Test n (max q (max (dl+2*hl+9) (dr+2*hr+9)) + 125) (Decoded M L R W Z a b c d) := by
  apply test (M := M) _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  exact ⟨fun _ _ _ _ _ => (cost.halt _ _ _ _ _).lift (by omega),
    fun _ _ _ _ _ _ _ => (cost.move _ _ _ _ _ _ _).lift (by omega)⟩

end L12.Parallel

/- Module Routes -/
/-!
# From physical runs to a decoded initial cut comparison

Soundness supplies a pair of tracks and inequality of the logical words
for each rejecting run. Completeness supplies a run for strictly nested
words. The track theorem makes the two endpoint lists simultaneously
available to the parallel verifier on the same original input.
-/

namespace L12.Routes

open L12.Blocks L12.Edges

variable {n h : Nat} {zs : List Bool}

abbrev At (M : Parallel.Machine n) (m : Nat) (w : Select.Input n)
    (x y : Seg zs) (l t : List (Select.Cut n)) : Prop :=
  Parallel.Runs M (width .raw n m) (width .marked n m) w true
    (pos .raw true zs x.i) (pos .raw true zs x.j)
    (pos .marked true zs y.i) (pos .marked true zs y.j) l t

abbrev Track (s : Side) (g : Estimators.Gaps n h) (m : Nat) (w : Select.Input n)
    (x : Seg zs) (l : List (Select.Cut n)) : Prop :=
  Cover.Track (Cover.decoder s m g) w (width s n m) true
    (pos s true zs x.i) (pos s true zs x.j) l

/-- An actual track provides a slot with exactly these endpoints.
This includes the empty slot when the initial stop already succeeds. -/
theorem slot {s : Side} {g : Estimators.Gaps n h} {m : Nat} {w : Select.Input n}
    {x : Seg zs} {l : List (Select.Cut n)} (ht : Track s g m w x l) :
    ∃ j, Parallel.Reads (Cover.decoder s m g) (width s n m) true j w l := by
  obtain ⟨j, len, _, reads⟩ := Cover.cover_valid ht
  exact ⟨j, len, reads⟩

/-- For a fixed pair of segments, the decoder accepts a rejecting run
exactly on unequal words under the equal-or-nested promise. -/
theorem comparison (M : Parallel.Machine n) (g : Estimators.Gaps n h) (m : Nat)
    (w : Select.Input n) (x y : Seg zs)
    (sound : ∀ l t, At M m w x y l t →
      Track .raw g m w x l ∧ Track .marked g m w y t ∧ x.word ≠ y.word)
    (complete : Branch.Nested x.word y.word → ∃ l t, At M m w x y l t)
    (promise : x.word = y.word ∨ Branch.Nested x.word y.word) :
    (¬ Parallel.Decoded M (Cover.decoder .raw m g) (Cover.decoder .marked m g)
      (width .raw n m) (width .marked n m)
      (pos .raw true zs x.i) (pos .raw true zs x.j)
      (pos .marked true zs y.i) (pos .marked true zs y.j) w) ↔ x.word = y.word := by
  constructor
  · intro no
    rcases promise with eq | nest
    · exact eq
    obtain ⟨l, t, run⟩ := complete nest
    obtain ⟨left, right, _⟩ := sound l t run
    exact False.elim (no (Parallel.complete_of_slots run (slot left) (slot right)))
  · intro eq reject
    obtain ⟨l, t, run⟩ := Parallel.sound reject
    exact (sound l t run).2.2 eq

/-- For a matching input and the true split, the two candidate physical
prefix cuts agree precisely when the reversed comparison has no decoded
rejecting run. The cuts may include the empty prefix and the full word. -/
theorem correct (M : Parallel.Machine n) (g : Estimators.Gaps n h)
    (xs : List Bool) (w : Select.Input n) (shape : List.ofFn w = Window.spell xs)
    (sound : ∀ (x y : Seg xs.reverse) l t, At M xs.length w x y l t →
      Track .raw g xs.length w x l ∧ Track .marked g xs.length w y t ∧ x.word ≠ y.word)
    (complete : ∀ x y : Seg xs.reverse, Branch.Nested x.word y.word →
      ∃ l t, At M xs.length w x y l t) :
    ∀ i j, i ≤ xs.length → j ≤ xs.length →
      ((¬ Parallel.Decoded M (Cover.decoder .raw xs.length g) (Cover.decoder .marked xs.length g)
        (width .raw n xs.length) (width .marked n xs.length)
        (xs.length - i) xs.length ((Grammar.encoded xs).length - Grammar.cut xs j)
        (Grammar.encoded xs).length w) ↔ i = j) := by
  intro i j hi hj
  obtain ⟨_, _, wx, wy, a, b, c, d⟩ := Turn.initial shape i j hi hj
  have included (k : Nat) : Branch.Begins xs (xs.take k) :=
    Branch.begins_iff.mpr ⟨xs.drop k, (List.take_append_drop ..).symm⟩
  have promise : (Turn.init xs i hi).word = (Turn.init xs j hj).word ∨
      Branch.Nested (Turn.init xs i hi).word (Turn.init xs j hj).word := by
    rw [wx, wy]
    by_cases he : xs.take i = xs.take j
    · exact Or.inl (congrArg List.reverse he)
    · exact Or.inr (Branch.nested_reversal (included i) (included j) he)
  have hc := comparison M g xs.length w (Turn.init xs i hi) (Turn.init xs j hj)
    (sound _ _) (complete _ _) promise
  rw [a, b, c, d, wx, wy] at hc
  rw [hc]
  constructor
  · intro he
    have len := congrArg List.length he
    simpa only [List.length_reverse, List.length_take_of_le hi, List.length_take_of_le hj]
      using len
  · intro he
    rw [he]

end L12.Routes

/- Module Finish -/
/-!
Compile the cut verification procedure. A choice of cut relation may depend on
the input. The only computational hypothesis is a common depth and size bound
for testing each pair of indices.
-/

namespace L12.Finish

open OMA.S_intermediate_vpl_l12_ac0

variable {n d : Nat}

/-- A local step needs only the two possible outer productions. -/
theorem step {G : (Fin n → Sym) → Window.Rel}
    (h : ∀ i j, Test n d (fun w => G w i j)) (i j : Nat) :
    Test n (d + 6) (fun w => Window.Step (List.ofFn w) (G w) i j) := by
  simp only [Window.Step, List.length_ofFn]
  apply Test.or
  · exact (Test.fixed _).lift (by omega)
  apply Test.and
  · exact (Test.read _ _).lift (by omega)
  apply Test.or
  · apply Test.and
    · exact (Test.fixed _).lift (by omega)
    apply Test.and
    · exact (Test.read _ _).lift (by omega)
    exact (h _ _).lift (by omega)
  · apply Test.and
    · exact (Test.fixed _).lift (by omega)
    apply Test.and
    · exact (Test.read _ _).lift (by omega)
    apply Test.and
    · exact (Test.read _ _).lift (by omega)
    exact (h _ _).lift (by omega)

/-- All the local obligations are checked in parallel, including the initial cut. -/
theorem verify {G : (Fin n → Sym) → Window.Rel}
    (h : ∀ i j, Test n d (fun w => G w i j)) :
    Test n (d + 10) (fun w => Window.Verify (List.ofFn w) (G w)) := by
  refine Test.congr (P := fun w => G w 0 0 ∧ ∀ i j : Fin (n + 1),
    i.val + j.val ≤ n → G w i.val j.val →
      Window.Step (List.ofFn w) (G w) i.val j.val) ?_ ?_
  · apply Test.and
    · exact (h 0 0).lift (by omega)
    apply Test.all
    intro i
    apply Test.all
    intro j
    have guard := ((Test.fixed (n := n) (i.val + j.val ≤ n)).lift
      (Nat.zero_le d)).and (h i.val j.val)
    have ready := (guard.neg.lift (show d + 1 + 1 ≤ d + 6 by omega)).or (step h i.val j.val)
    apply ready.congr
    intro w
    constructor
    · rintro (hnot | hs) hb hg
      · exact (hnot ⟨hb,hg⟩).elim
      · exact hs
    · intro hs
      by_cases hboth : i.val + j.val ≤ n ∧ G w i.val j.val
      · exact Or.inr (hs hboth.1 hboth.2)
      · exact Or.inl hboth
  · intro w
    unfold Window.Verify
    rw [List.length_ofFn]

/-- Take the disjunction over all proposed splits, with no extra promise on G. -/
theorem splits {G : Fin (n + 1) → (Fin n → Sym) → Window.Rel}
    (h : ∀ m i j, Test n d (fun w => G m w i j)) :
    Test n (d + 10 + 1) (fun w => ∃ m, Window.Verify (List.ofFn w) (G m w)) := by
  apply Test.ex
  intro m
  exact verify (h m)

end L12.Finish

/- Module Reduce -/
/-! Reduction to parallel alignment on generated words only. -/
namespace L12
open OMA.S_intermediate_vpl_l12_ac0 Window

abbrev Tables (n : Nat) := Fin (n + 1) → (Fin n → Sym) → Window.Rel

def Supplies (n : Nat) (G : Tables n) : Prop :=
  ∀ (w : Fin n → Sym) (xs : List Bool), List.ofFn w = spell xs →
    ∃ m, Matches xs (G m w)

def Cheap (n d : Nat) (G : Tables n) : Prop :=
  ∀ m i j, Test n d (fun w => G m w i j)

def Alignment (d : Nat) : Prop :=
  ∀ n, ∃ G : Tables n, Cheap n d G ∧ Supplies n G

theorem represented {n d : Nat} {G : Tables n} (small : Cheap n d G)
    (full : Supplies n G) :
    Test n (d+11) (fun w => InL12 (List.ofFn w)) := by
  apply (Finish.splits small).congr
  intro w
  constructor
  · rintro ⟨m,ok⟩
    exact sound ok
  · intro h
    obtain ⟨xs,hw⟩ := (generated_iff _).mp h
    obtain ⟨m,hm⟩ := full w xs hw
    exact ⟨m, by rw [hw]; exact complete hm⟩

theorem from_alignment {d : Nat} (ha : Alignment d) :
    ∃ C : ∀ n, AC0Circuit (4*n),
    (∀ n, circuitDepth (C n) ≤ d+11 ∧ circuitSize (C n) ≤ 2 * (n+3)^(d+11+1)) ∧
    ∀ n w, evalCircuit (C n) (oneHot w) = true ↔ InL12 (List.ofFn w) := by
  apply Test.compile (P := fun _ w => InL12 (List.ofFn w))
  intro n
  obtain ⟨G,hg,hf⟩ := ha n
  exact represented hg hf
end L12

/- Module PathAlignment -/
/-! The guard for the marked tape selects exactly the physical block boundaries. -/
namespace L12.PathAlignment
open OMA.S_intermediate_vpl_l12_ac0 L12.Grammar L12.Window

def Marked (tape : List Sym) (m j : Nat) : Prop :=
  j = m ∨ (j < m ∧ tape[j]? = some .a)

def markedOnly (xs : List Bool) := (encoded xs).map letter

theorem cut_cons (x : Bool) (xs : List Bool) (i : Nat) :
    cut (x :: xs) (i+1) = cut xs i + (block x).length := by
  simp [cut,encoded,Nat.add_comm]

theorem cut_zero (xs : List Bool) : cut xs 0 = 0 := by simp [cut,encoded]

theorem shift (x : Bool) (xs : List Bool) (j : Nat) :
    Marked (markedOnly (x :: xs)) (encoded (x :: xs)).length (j + (block x).length) ↔
      Marked (markedOnly xs) (encoded xs).length j := by
  have he : encoded (x :: xs) = block x ++ encoded xs := rfl
  have pos : ((block x).map letter).length ≤ j + (block x).length := by simp
  unfold Marked markedOnly
  rw [he,List.length_append,List.map_append,List.getElem?_append_right pos,
    List.length_map,Nat.add_sub_cancel,Nat.add_comm (block x).length]
  simp

theorem marked_only_iff (xs : List Bool) (j : Nat) :
    Marked (markedOnly xs) (encoded xs).length j ↔
      ∃ i, i ≤ xs.length ∧ j = cut xs i := by
  induction xs generalizing j with
  | nil => simp [Marked,cut,encoded]
  | cons x xs ih =>
    constructor
    · intro h
      by_cases small : j < (block x).length
      · have hz : j = 0 := by
          cases x with
          | false => simpa [block] using small
          | true =>
            have lt : j < 2 := small
            by_cases eq : j = 1
            · subst j
              simp [Marked,markedOnly,encoded,block,letter] at h
            · omega
        exact ⟨0,Nat.zero_le _,hz.trans (cut_zero _).symm⟩
      · let k := j - (block x).length
        have e : k + (block x).length = j := Nat.sub_add_cancel (by omega)
        obtain ⟨i,hi,ei⟩ := (ih k).mp ((shift x xs k).mp (e.symm ▸ h))
        exact ⟨i+1,Nat.succ_le_succ hi,by rw [cut_cons,← ei,e]⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero =>
        rw [cut_zero]
        cases x <;> simp [Marked,markedOnly,encoded,block,letter]
      | succ i =>
        rw [cut_cons,shift]
        exact (ih _).mpr ⟨i,Nat.le_of_succ_le_succ hi,rfl⟩

theorem marked_iff (xs : List Bool) (j : Nat) :
    Marked (spell xs) (encoded xs).length j ↔
      ∃ i, i ≤ xs.length ∧ j = cut xs i := by
  rw [← marked_only_iff]
  by_cases lt : j < (encoded xs).length
  · have pos : j < (markedOnly xs).length := by simpa [markedOnly]
    have e : spell xs = markedOnly xs ++ (xs.map right).reverse.map letter :=
      List.map_append
    rw [Marked, e, List.getElem?_append_left pos]
    rfl
  · simp [Marked,lt]

variable {n s d k t h : Nat}

theorem guard (m i j : Nat) :
    Test n 3 (fun w => i ≤ n-m ∧ Marked (List.ofFn w) m j) := by
  apply Test.and
  · exact (Test.fixed _).lift (by decide)
  apply Test.or
  · exact (Test.fixed _).lift (by decide)
  exact (Test.fixed _).and (Test.read j .a)

end L12.PathAlignment

/- Module Box -/
/-!
# From the physical comparison machine to the alignment interface

The split parameter in Tables is the physical size of the marked part.
The machine instead receives the length of the raw part. The query reads
both prefixes backwards. Only the split belonging to a generated input
requires any interpretation of the machine's answers.
-/

namespace L12.Box
open L12.Estimators

/-- Guard the two proposed cuts before accepting an absence of rejection. -/
def relation {n h : Nat} (g : Gaps n h) (M : Nat → Parallel.Machine n) : Tables n :=
  fun m w i j =>
    (i ≤ n-m.val ∧ PathAlignment.Marked (List.ofFn w) m.val j) ∧
    ¬ Parallel.Decoded (M (n-m.val))
      (Cover.decoder .raw (n-m.val) g) (Cover.decoder .marked (n-m.val) g)
      (Blocks.width .raw n (n-m.val)) (Blocks.width .marked n (n-m.val))
      (n-m.val-i) (n-m.val) (m.val-j) m.val w

/-- Two layers after the decoded-run test implement negation and guarding. -/
def depth (h q : Nat) : Nat := max q (6+2*(h+2)+9) + 127

theorem cheap {n h q : Nat} (g : Gaps n h) (M : Nat → Parallel.Machine n)
    (cost : ∀ m, Parallel.Local (M m) q) : Cheap n (depth h q) (relation g M) := by
  intro m i j
  have run := Parallel.decoded_test (cost (n-m.val))
    (Cover.decoder .raw (n-m.val) g) (Cover.decoder .marked (n-m.val) g)
    (Blocks.width .raw n (n-m.val)) (Blocks.width .marked n (n-m.val))
    (n-m.val-i) (n-m.val) (m.val-j) m.val
  unfold depth
  exact ((PathAlignment.guard m.val i j).lift (by omega)).and
    (run.neg.lift (by omega))

/-- Generated words supply one correct relation, namely the relation
at their own marked width. Outside this case the verifier remains sound
for arbitrary relations by the independent Window argument. -/
theorem proves_alignment {h q : Nat} (gaps : ∀ n, Gaps n h)
    (M : ∀ n, Nat → Parallel.Machine n)
    (localCost : ∀ n m, Parallel.Local (M n m) q)
    (correct : ∀ n (w : Select.Input n) (xs : List Bool),
      List.ofFn w = Window.spell xs → ∀ i j, i ≤ xs.length → j ≤ xs.length →
      (¬ Parallel.Decoded (M n xs.length)
        (Cover.decoder .raw xs.length (gaps n)) (Cover.decoder .marked xs.length (gaps n))
        (Blocks.width .raw n xs.length) (Blocks.width .marked n xs.length)
        (xs.length-i) xs.length ((Grammar.encoded xs).length-Grammar.cut xs j)
        (Grammar.encoded xs).length w ↔ i = j)) :
    L12.Alignment (depth h q) := by
  intro n
  refine ⟨relation (gaps n) (M n),cheap (gaps n) (M n) (localCost n),?_⟩
  intro w xs spelled
  have length : n = (Grammar.encoded xs).length + xs.length := by
    simpa [Window.spell,Grammar.assemble] using congrArg List.length spelled
  let m : Fin (n+1) := ⟨(Grammar.encoded xs).length,by omega⟩
  have raw : n-m.val = xs.length := by unfold m; simp; omega
  refine ⟨m,?_⟩
  intro i j _
  unfold relation
  rw [raw,spelled,show m.val = (Grammar.encoded xs).length from rfl,
    PathAlignment.marked_iff]
  constructor
  · rintro ⟨⟨hi,⟨u,hu,rfl⟩⟩,answer⟩
    have eq := (correct n w xs spelled i u hi hu).mp answer
    exact ⟨hi,by rw [eq]⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨⟨hi,i,hi,rfl⟩,(correct n w xs spelled i i hi hi).mpr rfl⟩

end L12.Box

/- Module Engine -/
/-!
# The two physical tapes

A run certifies inequality. Its stop test detects a failed preliminary
check or an unanswered trigger. Every transition uses a short compatible
pair of edges, then reads the two prefixes in the opposite direction.
-/

namespace L12.Engine
open Blocks Edges Estimators Pair

variable {n h m : Nat} {w : Select.Input n} {r : Bool} {xs : List Bool}
  {l t : List (Select.Cut n)} {e f : Select.Cut n}

def machine (g : Gaps n h) (m : Nat) : Parallel.Machine n where
  stop r a b c d w := ¬ (Precheck.Pass g m r a b c d w ∧
    Respond g m r ⟨.raw,a,b⟩ ⟨.marked,c,d⟩ w ∧ Respond g m r ⟨.marked,c,d⟩ ⟨.raw,a,b⟩ w)
  step r a b c d e f := Pick g m r ⟨.raw,a,b⟩ ⟨.marked,c,d⟩ e f

theorem localCost (g : Gaps n h) (m : Nat) : Parallel.Local (machine g m) (8+h+18) where
  halt r a b c d := by
    have u := resp_test g m r ⟨.raw,a,b⟩ ⟨.marked,c,d⟩
    have v := resp_test g m r ⟨.marked,c,d⟩ ⟨.raw,a,b⟩
    exact (((Precheck.pass_test g m r a b c d).lift (by omega : h+21 ≤ 8+h+15+1)).and (u.and v)).neg
  move r a b c d e f := by
    have u := hand_test g m r ⟨.raw,a,b⟩ ⟨.marked,c,d⟩ e f
    have v := hand_test g m r ⟨.marked,c,d⟩ ⟨.raw,a,b⟩ f e
    exact (u.or v).lift (by omega)

abbrev Trail (g : Gaps n h) (m : Nat) (r : Bool) (w : Select.Input n)
    (x y : Seg xs) (l t : List (Select.Cut n)) :=
  Parallel.Runs (machine g m) (width .raw n m) (width .marked n m) w r
    (pos .raw r xs x.i) (pos .raw r xs x.j) (pos .marked r xs y.i) (pos .marked r xs y.j) l t

abbrev Path (s : Side) (g : Gaps n h) (m : Nat) (r : Bool) (w : Select.Input n)
    (x : Seg xs) (l : List (Select.Cut n)) :=
  Cover.Track (Cover.decoder s m g) w (width s n m) r (pos s r xs x.i) (pos s r xs x.j) l

theorem tail_iff (u : Scene .raw r xs m w) (v : Scene .marked r xs m w)
    (g : Gaps n h) (x y : Seg xs) {p q : List Bool} (hp : Branch.Begins x.word p)
    (hq : Branch.Begins y.word q) (he : e.val = endAt .raw r x p) (hf : f.val = endAt .marked r y q) :
    Trail g m (!r) w (Turn.flip x p hp) (Turn.flip y q hq) l t ↔
      Parallel.Runs (machine g m) (width .raw n m) (width .marked n m) w (!r)
        (width .raw n m-e.val) (width .raw n m-pos .raw r xs x.i)
        (width .marked n m-f.val) (width .marked n m-pos .marked r xs y.i) l t := by
  unfold Trail
  rw [Turn.flip_start u,Turn.flip_end u,Turn.flip_start v,Turn.flip_end v,he,hf]
  rfl

theorem path_cons {s : Side} (u : Scene s r xs m w) (g : Gaps n h) (x : Seg xs)
    {p : List Bool} {b : Bool} (hp : Branch.Edge x.word p b)
    (he : e.val = endAt s r x p) (short : Short n (piece s r x) e.val)
    (drop : Branch.Diverges (rows xs) p b)
    (tail : Path s g m (!r) w (Turn.flip x p hp.parent) l) :
    Path s g m r w x (e::l) := by
  unfold Path at tail
  rw [Turn.flip_start u,Turn.flip_end u] at tail
  apply Record.cons u x g p b e hp he short drop
  rw [he]
  exact tail

/-- Every rejecting run supplies two decodable tracks. It cannot start at
equal words, since any selected pair then leads to equal prefixes. -/
theorem sound (u : Scene .raw r xs m w) (v : Scene .marked r xs m w)
    (g : Gaps n h) (x y : Seg xs) (run : Trail g m r w x y l t) :
    Path .raw g m r w x l ∧ Path .marked g m r w y t ∧ x.word ≠ y.word := by
  induction l generalizing xs r t with
  | nil =>
    cases run with
    | stop halt =>
      refine ⟨.nil,.nil,?_⟩
      intro eq
      exact halt ⟨Precheck.pass_equal g u v x y eq, answer u v g x y eq, answer v u g y x eq.symm⟩
  | cons e l ih =>
    cases run with
    | @step _ _ _ _ _ _ f _ ts move tail =>
      obtain ⟨p,q,b,H⟩ := explain u v g x y (e:=e.val) (f:=f.val) move
      have next := (tail_iff u v g x y H.first.parent H.second.parent
        (e:=e) (f:=f) H.left H.right).mpr tail
      obtain ⟨left,right,ne⟩ := ih (Turn.scene_rev u) (Turn.scene_rev v) _ _ next
      refine ⟨path_cons u g x H.first H.left H.lhs H.drop₁ left,
        path_cons v g y H.second H.right H.rhs H.drop₂ right,?_⟩
      intro eq
      apply ne
      rw [Turn.flip_word,Turn.flip_word,H.same eq]

theorem choose (u : Scene .raw r xs m w) (v : Scene .marked r xs m w)
    (g : Gaps n h) (x y : Seg xs) (hn : Branch.Nested x.word y.word)
    (running : ¬ (machine g m).stop r (pos .raw r xs x.i) (pos .raw r xs x.j)
      (pos .marked r xs y.i) (pos .marked r xs y.j) w) :
    ∃ (e f : Select.Cut n) (p q : List Bool) (b : Bool),
      Pick g m r (piece .raw r x) (piece .marked r y) e.val f.val w ∧
      Branch.Edge x.word p b ∧ Branch.Edge y.word q b ∧
      e.val = endAt .raw r x p ∧ f.val = endAt .marked r y q ∧
      Branch.Nested p.reverse q.reverse := by
  unfold machine at running
  obtain ⟨pass,lr,rl⟩ := Classical.byContradiction running
  obtain ⟨d,close,gap,diff⟩ := Precheck.pass_nested g u v x y hn pass
  have hr : (rows xs).length ≤ 2^Select.bits n := by
    have len := u.le
    rw [raw_length] at len
    simp only [rows,List.length_map,List.length_range]
    exact Nat.le_trans (by omega) ((Select.bits_le n _).mp (Nat.le_refl _))
  rcases Branch.decisive_branch (u.estimate g x) (v.estimate g y) (widthOf .raw r)
      (widthOf .marked r) hr x.covered y.covered (B_pos n) close gap diff with a|a
  · obtain ⟨e,f,p,q,b,pick,hp,hq,he,hf,nest⟩ := Pair.force u v g x y lr a
    exact ⟨e,f,p,q,b,Or.inl pick,hp,hq,he,hf,nest⟩
  · obtain ⟨f,e,q,p,b,pick,hq,hp,hf,he,z,hz,nest⟩ := Pair.force v u g y x rl a
    exact ⟨e,f,p,q,b,Or.inr pick,hp,hq,he,hf,z,hz,nest.symm⟩

/-- A proper suffix pair has a finite rejecting run. We only use the
logical length for termination. The track bounds control the number
of slots, independently of this induction. -/
theorem descent (u : Scene .raw r xs m w) (v : Scene .marked r xs m w)
    (g : Gaps n h) (x y : Seg xs) (hn : Branch.Nested x.word y.word)
    (fuel : Nat) (bound : x.word.length < fuel) :
    ∃ l t, Trail g m r w x y l t := by
  induction fuel generalizing xs r with
  | zero => omega
  | succ fuel ih =>
    by_cases halt : (machine g m).stop r (pos .raw r xs x.i) (pos .raw r xs x.j)
        (pos .marked r xs y.i) (pos .marked r xs y.j) w
    · exact ⟨[],[],.stop halt⟩
    obtain ⟨e,f,p,q,b,step,hp,hq,he,hf,nest⟩ := choose u v g x y hn halt
    have shorter : p.length < x.word.length := by
      obtain ⟨tail,ht⟩ := Branch.begins_iff.mp hp
      rw [ht,List.length_append,List.length_append,List.length_singleton]
      omega
    have hn' : Branch.Nested (Turn.flip x p hp.parent).word (Turn.flip y q hq.parent).word := by
      rw [Turn.flip_word,Turn.flip_word]
      exact nest
    obtain ⟨l,t,tail⟩ := ih (Turn.scene_rev u) (Turn.scene_rev v) _ _ hn'
      (by rw [Turn.flip_word,List.length_reverse]; omega)
    exact ⟨e::l,f::t,.step step ((tail_iff u v g x y hp.parent hq.parent
      (e:=e) (f:=f) he hf).mp tail)⟩

theorem alignment (gaps : ∀ n, Gaps n h) :
    L12.Alignment (Box.depth h (8+h+18)) := by
  refine Box.proves_alignment gaps (fun n => machine (gaps n)) (fun n => localCost (gaps n)) ?_
  intro n w xs shape
  obtain ⟨u,v⟩ := Turn.init_scenes shape
  apply Routes.correct (machine (gaps n) xs.length) (gaps n) xs w shape
  · intro x y l t run
    exact sound u v (gaps n) x y run
  · intro x y nested
    exact descent u v (gaps n) x y nested (x.word.length+1) (Nat.lt_succ_self _)

end L12.Engine

/- Module RandomTest -/
/-!
# Uniform finite distributions of deterministic tests

A distribution is a nonempty list with repetition. Every entry must itself
satisfy the deterministic Test bound. List lengths and the number of random
bits have no role in that bound. Sampling, products and the final selection
are proofs of existence. No circuit performs a lookup over this sample space.
-/

namespace L12.RandomTest
open OMA.S_intermediate_vpl_l12_ac0

abbrev Word (n : Nat) := Fin n → Sym

variable {n d e m k : Nat} {p q : Word n → Rat}

noncomputable def bit (w : Word n) (P : Pred n) : Bool := by
  classical
  exact decide (P w)

@[simp] theorem bit_true (w : Word n) (P : Pred n) : bit w P = true ↔ P w := by
  classical
  simp [bit]

/-- Uniform probability p on each word, recorded after clearing the
positive denominator. Only the individual predicates cost circuit size. -/
def Has (n d : Nat) (p : Word n → Rat) : Prop :=
  ∃ tests : List (Pred n), 0 < tests.length ∧
    (∀ P ∈ tests, Test n d P) ∧
    ∀ w, (tests.countP (bit w) : Rat) = p w * (tests.length : Rat)

theorem Has.lift (hp : Has n d p) (hde : d ≤ e) : Has n e p := by
  obtain ⟨tests,pos,small,prob⟩ := hp
  exact ⟨tests,pos,fun P h => (small P h).lift hde,prob⟩

theorem Has.congr (hp : Has n d p) (h : ∀ w, p w = q w) : Has n d q :=
  funext h ▸ hp

theorem Has.bounds (hp : Has n d p) (w : Word n) : 0 ≤ p w ∧ p w ≤ 1 := by
  obtain ⟨tests,pos,_,prob⟩ := hp
  have u := Rat.natCast_pos.mpr pos
  constructor
  · apply Rat.le_of_mul_le_mul_right _ u
    rw [Rat.zero_mul,← prob]
    exact Rat.natCast_nonneg
  · apply Rat.le_of_mul_le_mul_right _ u
    rw [Rat.one_mul,← prob,Rat.natCast_le_natCast]
    exact List.countP_le_length

private theorem neg_count (tests : List (Pred n)) (w : Word n) :
    (tests.map (fun P w => ¬ P w)).countP (bit w) + tests.countP (bit w) =
      tests.length := by
  classical
  induction tests with
  | nil => rfl
  | cons P tests ih =>
    simp only [List.map_cons,List.countP_cons,List.length_cons,bit_true]
    by_cases h : P w
    · rw [if_neg (fun g => g h),if_pos h]; omega
    · rw [if_pos h,if_neg h]; omega

private theorem neg_prob {tests : List (Pred n)} {w : Word n} {r : Rat}
    (prob : (tests.countP (bit w) : Rat) = r * (tests.length : Rat)) :
    ((tests.map (fun P w => ¬ P w)).countP (bit w) : Rat) =
      (1-r) * (tests.length : Rat) := by
  have eq := congrArg (fun z : Nat => (z : Rat)) (neg_count tests w)
  simp only [Rat.natCast_add] at eq
  apply Rat.add_right_cancel (tests.countP (bit w) : Rat)
  rw [eq,prob,Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,
    Rat.mul_comm (-r),Rat.mul_neg,Rat.mul_comm _ r,
    Rat.add_assoc,Rat.neg_add_cancel,Rat.add_zero]

theorem Has.neg (hp : Has n d p) : Has n (d+1) (fun w => 1-p w) := by
  obtain ⟨tests,pos,small,prob⟩ := hp
  refine ⟨tests.map (fun P w => ¬ P w),by simpa,?_,?_⟩
  · intro Q hQ
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hQ
    exact (small P hP).neg
  · intro w
    rw [List.length_map]
    exact neg_prob (prob w)

private def copies {α : Type} (l : List α) : Nat → List α
  | 0 => []
  | k+1 => copies l k ++ l

private theorem copies_length {α : Type} (l : List α) (k : Nat) :
    (copies l k).length = k*l.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.succ_mul]

private theorem copies_count {α : Type} (l : List α) (k : Nat) (g : α → Bool) :
    (copies l k).countP g = k*l.countP g := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.succ_mul]

private theorem in_copies {α : Type} {l : List α} {k : Nat} {x : α}
    (h : x ∈ copies l k) : x ∈ l := by
  induction k with
  | zero => simp [copies] at h
  | succ k ih =>
    rw [copies,List.mem_append] at h
    exact h.elim ih id

private theorem mix_identity (a b x y : Rat) :
    b*(x*a) + a*(y*b) = ((x+y)/2) * (b*a+a*b) := by
  have two : b*a + a*b = 2 * (a*b) := by
    rw [Rat.mul_comm b a, show (2:Rat) = 1+1 from Rat.natCast_add 1 1,Rat.add_mul,Rat.one_mul]
  rw [two,← Rat.mul_assoc _ 2,Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0),Rat.add_mul]
  rw [Rat.mul_comm b (x*a),Rat.mul_assoc,Rat.mul_comm a (y*b),Rat.mul_assoc y,
      Rat.mul_comm b a]

theorem Has.mix (hp : Has n d p) (hq : Has n d q) :
    Has n d (fun w => (p w + q w)/2) := by
  obtain ⟨l,lp,ls,le⟩ := hp
  obtain ⟨r,rp,rs,re⟩ := hq
  refine ⟨copies l r.length ++ copies r l.length,?_,?_,?_⟩
  · rw [List.length_append,copies_length,copies_length]
    have h := Nat.mul_pos lp rp
    omega
  · intro P h
    rcases List.mem_append.mp h with h | h
    · exact ls P (in_copies h)
    · exact rs P (in_copies h)
  · intro w
    rw [List.countP_append,copies_count,copies_count,List.length_append,
      copies_length,copies_length,Rat.natCast_add,Rat.natCast_add,
      Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,le,re]
    exact mix_identity _ _ _ _

/-- Every rational coin is realized by repeated constant predicates. -/
theorem Has.fixed {a : Rat} (lo : 0 ≤ a) (hi : a ≤ 1) : Has n d (fun _ => a) := by
  let yes := a.num.toNat
  have nonneg := Rat.num_nonneg.mpr lo
  have le : yes ≤ a.den := by
    have bound := (Rat.le_iff _ _).mp hi
    change a.num * (1 : Int) ≤ 1 * (a.den : Int) at bound
    unfold yes
    omega
  have card : yes + (a.den - yes) = a.den := by omega
  have ratio : (yes : Rat) = a * (a.den : Rat) := by
    have eq := Rat.num_divInt_den a
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at eq
    calc
      (yes : Rat) = (a.num : Rat) := by
        rw [← Rat.intCast_natCast, show (yes : Int) = a.num from Int.toNat_of_nonneg nonneg]
      _ = (a.num : Rat) / (a.den : Rat) * (a.den : Rat) :=
        (Rat.div_mul_cancel (fun h => a.den_nz (Rat.natCast_eq_zero_iff.mp h))).symm
      _ = _ := by rw [eq]
  let T : Pred n := fun _ => True
  let F : Pred n := fun _ => False
  refine ⟨List.replicate yes T ++ List.replicate (a.den - yes) F,?_,?_,?_⟩
  · simpa only [List.length_append,List.length_replicate,card] using a.den_pos
  · intro P h
    rcases List.mem_append.mp h with h | h
    · rw [(List.mem_replicate.mp h).2]
      exact (Test.fixed True).lift (Nat.zero_le _)
    · rw [(List.mem_replicate.mp h).2]
      exact (Test.fixed False).lift (Nat.zero_le _)
  · intro w
    rw [List.countP_append,List.countP_replicate,List.countP_replicate,
      if_pos ((bit_true w T).mpr trivial),if_neg (fun h => (bit_true w F).mp h),
      Nat.add_zero,List.length_append,List.length_replicate,List.length_replicate,card]
    exact ratio

/-- The number of true flags, with no prescribed evaluation algorithm. -/
noncomputable def weight (flags : Fin m → Pred n) (w : Word n) : Nat :=
  (List.finRange m).countP (fun i => bit w (flags i))

theorem weight_le (flags : Fin m → Pred n) (w : Word n) : weight flags w ≤ m := by
  unfold weight
  exact Nat.le_trans List.countP_le_length (by simp)

theorem Has.sample {flags : Fin m → Pred n} (pos : 0 < m)
    (tests : ∀ i, Test n d (flags i)) :
    Has n d (fun w => (weight flags w : Rat) / (m : Rat)) := by
  refine ⟨(List.finRange m).map flags,by simpa,?_,?_⟩
  · intro P h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact tests i
  · intro w
    rw [List.length_map,List.length_finRange,List.countP_map,
      Rat.div_mul_cancel (fun h => Nat.ne_of_gt pos (Rat.natCast_eq_zero_iff.mp h))]
    rfl

theorem Has.flags {flags : Fin (n+1) → Pred n}
    (tests : ∀ i, Test n d (flags i)) :
    Has n d (fun w => (weight flags w : Rat) / ((n+1 : Nat) : Rat)) :=
  Has.sample (Nat.succ_pos _) tests

/-! ## Independent sampling with replacement -/

private def prepend {α : Type} (x : α) (f : Fin m → α) : Fin (m+1) → α :=
  Fin.cases x f

private def tuples {α : Type} (l : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m+1 => l.flatMap (fun x => (tuples l m).map (prepend x))

private theorem tuples_mem {α : Type} {l : List α} (g : Fin m → α) :
    g ∈ tuples l m ↔ ∀ i, g i ∈ l := by
  induction m with
  | zero =>
    have e : g = Fin.elim0 := by funext i; exact Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i,fun _ => List.mem_singleton.mpr e⟩
  | succ m ih =>
    rw [tuples,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hg⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      rw [Fin.forall_fin_succ]
      simpa [prepend] using And.intro hx ((ih f).mp hf)
    · intro h
      refine ⟨g 0,h 0,List.mem_map.mpr ⟨fun i => g i.succ,
        (ih _).mpr (fun i => h _),?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp [prepend]

private theorem bind_length {α β : Type} (l : List α) (f : α → List β)
    (len : ∀ x, (f x).length = k) : (l.flatMap f).length = l.length*k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem tuples_length {α : Type} (l : List α) (m : Nat) :
    (tuples l m).length = l.length^m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    rw [tuples,Nat.pow_succ,Nat.mul_comm]
    exact bind_length _ _ (by intro x; rw [List.length_map,ih])

private theorem bind_count {α β : Type} (l : List α) (f : α → List β)
    (b : α → Bool) (g : β → Bool) (c : Nat)
    (cnt : ∀ x, (f x).countP g = if b x then c else 0) :
    (l.flatMap f).countP g = l.countP b*c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.countP_append,cnt,ih,List.countP_cons,Nat.add_mul]
    cases b x <;> simp [Nat.add_comm]

private def together (tests : Fin m → Pred n) : Pred n :=
  fun w => ∀ i, tests i w

private theorem tuples_count (l : List (Pred n)) (w : Word n) (m : Nat) :
    ((tuples l m).map together).countP (bit w) = (l.countP (bit w))^m := by
  classical
  induction m with
  | zero =>
    have h : bit w (together (m := 0) Fin.elim0) = true :=
      (bit_true ..).mpr (fun i => Fin.elim0 i)
    simp only [tuples,List.map_cons,List.map_nil,List.countP_cons,h,if_true,
      List.countP_nil,Nat.zero_add,Nat.pow_zero]
  | succ m ih =>
    rw [tuples,List.countP_map,Nat.pow_succ,Nat.mul_comm]
    apply bind_count
    intro P
    by_cases h : bit w P = true
    · rw [if_pos h,← ih,List.countP_map,List.countP_map]
      apply List.countP_congr
      intro f _
      have hP := (bit_true ..).mp h
      simp [Function.comp_def,bit_true,together,Fin.forall_fin_succ,prepend,hP]
    · rw [if_neg h]
      apply List.countP_eq_zero.mpr
      intro f hf all
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
      have p := (bit_true w (together (prepend P u))).mp all 0
      exact h ((bit_true w P).mpr p)

private theorem mul_pow (a b : Rat) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ,
      Rat.mul_assoc,← Rat.mul_assoc (b^m),Rat.mul_comm (b^m) a,
      Rat.mul_assoc a,Rat.mul_assoc (a^m)]

/-- All m inputs of the conjunction are chosen independently. The
deterministic cost is the depth of a polynomial conjunction. -/
theorem Has.power (hp : Has n d p) (hm : m ≤ (n+2)^k) :
    Has n (d+k) (fun w => p w ^ m) := by
  obtain ⟨tests,pos,small,prob⟩ := hp
  refine ⟨(tuples tests m).map together,?_,?_,?_⟩
  · rw [List.length_map,tuples_length]
    exact Nat.pow_pos pos
  · intro Q hQ
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hQ
    exact Test.all_poly hm (fun i => small (g i) ((tuples_mem _).mp hg i))
  · intro w
    rw [tuples_count,List.length_map,tuples_length,Rat.natCast_pow,
      Rat.natCast_pow,prob,mul_pow]

/-! ## Simultaneous selection on the entire input domain -/

private def words (n : Nat) : List (Word n) :=
  tuples [.a,.c,.b1,.b2] n

private theorem words_length (n : Nat) : (words n).length = 4^n := by
  rw [words,tuples_length]
  rfl

private theorem in_words (w : Word n) : w ∈ words n := by
  apply (tuples_mem w).mpr
  intro i
  cases w i <;> simp

private theorem union_count {α : Type} (l : List α) (a b : α → Bool) :
    l.countP (fun x => a x || b x) ≤ l.countP a + l.countP b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons]
    cases a x <;> cases b x <;> simp only [Bool.false_or,Bool.true_or,
      Bool.false_eq_true,if_false,if_true] <;> omega

/-- The extra term records the strict inequality for each individual
input, so this form also handles a singleton input space. -/
private theorem union_bound {α β : Type} (tests : List α) (inputs : List β)
    (bad : β → α → Bool) (size : Nat)
    (small : ∀ w, (tests.countP (bad w))*size < tests.length) :
    tests.countP (fun P => inputs.any (fun w => bad w P)) * size +
      inputs.length ≤ tests.length * inputs.length := by
  induction inputs with
  | nil =>
    have zero : tests.countP (fun _ => false) = 0 :=
      List.countP_eq_zero.mpr (by simp)
    simp only [List.any_nil,zero,List.length_nil,Nat.mul_zero,Nat.zero_mul]
    omega
  | cons w rest ih =>
    have upper := union_count tests (bad w) (fun P => rest.any (fun u => bad u P))
    have mult := Nat.mul_le_mul_right size upper
    rw [Nat.add_mul] at mult
    have := small w
    simp only [List.any_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem select_good (tests : List (Pred n)) (bad : Word n → Pred n → Bool)
    (small : ∀ w, tests.countP (bad w) * 4^n < tests.length) :
    ∃ P ∈ tests, ∀ w, ¬ bad w P = true := by
  classical
  apply Classical.byContradiction
  intro h
  have every : tests.countP (fun P => (words n).any (fun w => bad w P)) =
      tests.length := by
    apply List.countP_eq_length.mpr
    intro P hP
    by_cases e : ∀ w, ¬ bad w P = true
    · exact False.elim (h ⟨P,hP,e⟩)
    · obtain ⟨w,hw⟩ := Classical.not_forall.mp e
      exact List.any_eq_true.mpr ⟨w,in_words w,Classical.byContradiction hw⟩
  have bound := union_bound tests (words n) bad (4^n) small
  rw [every,words_length] at bound
  have pos : 0 < 4^n := Nat.pow_pos (by decide)
  omega

private theorem rare {a b : Nat} {r : Rat} (pos : 0 < b)
    (count : (a : Rat) = r*(b : Rat)) (err : r < 1/(4:Rat)^n) :
    a*4^n < b := by
  have four : (0:Rat) < 4 := (Rat.natCast_pos (a := 4)).mpr (by decide)
  have step := (Rat.lt_div_iff (Rat.pow_pos four)).mp err
  have bound := Rat.mul_lt_mul_of_pos_right step (Rat.natCast_pos.mpr pos)
  rw [Rat.one_mul,Rat.mul_assoc,Rat.mul_comm _ (b : Rat),← Rat.mul_assoc,← count] at bound
  rw [← Rat.natCast_lt_natCast,Rat.natCast_mul,Rat.natCast_pow]
  exact bound

/-- A deterministic predicate can be fixed simultaneously on all inputs
satisfying G. No correctness condition is placed outside G. -/
theorem Has.choose_on (hp : Has n d p) {G P : Pred n}
    (yes : ∀ w, G w → P w → 1-p w < 1/(4:Rat)^n)
    (no : ∀ w, G w → ¬ P w → p w < 1/(4:Rat)^n) :
    ∃ Q, Test n d Q ∧ ∀ w, G w → (Q w ↔ P w) := by
  classical
  obtain ⟨tests,pos,small,prob⟩ := hp
  let bad : Word n → Pred n → Bool := fun w Q => bit w (fun u => G u ∧ ¬ (Q u ↔ P u))
  have bound (w : Word n) : tests.countP (bad w) * 4^n < tests.length := by
    by_cases hg : G w
    · by_cases tgt : P w
      · have count : tests.countP (bad w) =
            (tests.map (fun Q u => ¬ Q u)).countP (bit w) := by
          rw [List.countP_map]
          apply List.countP_congr
          intro Q _
          simp [bad,hg,tgt]
        rw [count]
        exact rare pos (neg_prob (prob w)) (yes w hg tgt)
      · have count : tests.countP (bad w) = tests.countP (bit w) := by
          apply List.countP_congr
          intro Q _
          simp [bad,hg,tgt]
        rw [count]
        exact rare pos (prob w) (no w hg tgt)
    · have count : tests.countP (bad w) = 0 := by
        apply List.countP_eq_zero.mpr
        intro Q _
        simp [bad,hg]
      rw [count,Nat.zero_mul]
      exact pos
  obtain ⟨Q,hQ,ok⟩ := select_good tests bad bound
  refine ⟨Q,small Q hQ,?_⟩
  intro w hg
  apply Classical.byContradiction
  intro disagree
  exact ok w ((bit_true w (fun u => G u ∧ ¬ (Q u ↔ P u))).mpr ⟨hg,disagree⟩)

/-- Resolve both tails of a gap predicate, allowing arbitrary answers
between them. Disjointness is explicit to include input length zero. -/
theorem Has.choose_gap (hp : Has n d p) (yes no : Pred n)
    (disjoint : ∀ w, yes w → ¬ no w)
    (hit : ∀ w, yes w → 1-p w < 1/(4:Rat)^n)
    (miss : ∀ w, no w → p w < 1/(4:Rat)^n) :
    ∃ Q, Test n d Q ∧ ∀ w, (yes w → Q w) ∧ (no w → ¬ Q w) := by
  obtain ⟨Q,cost,ok⟩ := hp.choose_on (P := yes) (G := fun w => yes w ∨ no w)
    (fun w _ => hit w) (fun w g h => miss w (g.resolve_left h))
  exact ⟨Q,cost,fun w => ⟨fun u => (ok w (.inl u)).mpr u,
    fun v u => disjoint w ((ok w (.inr v)).mp u) v⟩⟩

/-- Fix the random choices in a test with pointwise error strictly below
the reciprocal of the number of possible input words. -/
theorem Has.choose (hp : Has n d p) {P : Pred n}
    (yes : ∀ w, P w → 1-p w < 1/(4:Rat)^n)
    (no : ∀ w, ¬ P w → p w < 1/(4:Rat)^n) : Test n d P := by
  obtain ⟨Q,cost,ok⟩ := hp.choose_on (P := P) (G := fun _ => True)
    (fun w _ => yes w) (fun w _ => no w)
  exact cost.congr (fun w => ok w trivial)

/-- For positive input lengths the probability bounds alone enforce
disjointness, as at least two different input words exist. -/
theorem Has.choose_gap_pos (hp : Has n d p) (hn : 0 < n) (yes no : Pred n)
    (hit : ∀ w, yes w → 1-p w < 1/(4:Rat)^n)
    (miss : ∀ w, no w → p w < 1/(4:Rat)^n) :
    ∃ Q, Test n d Q ∧ ∀ w, (yes w → Q w) ∧ (no w → ¬ Q w) := by
  refine hp.choose_gap yes no ?_ hit miss
  intro w hyes hno
  obtain ⟨tests,pos,_,prob⟩ := hp
  have ge : 2 ≤ 4^n := Nat.le_trans (show 2 ≤ 4^1 by decide)
    (Nat.pow_le_pow_right (by decide) hn)
  have first := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ge)
    (rare pos (prob w) (miss w hno))
  have second := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ge)
    (rare pos (neg_prob (prob w)) (hit w hyes))
  have add := neg_count tests w
  omega

end L12.RandomTest

/- Module Stretch -/
/-! Amplification by independent AND and OR layers. All probabilities
are rational. No concentration theorem or asymptotic limit is required. -/
namespace L12.Stretch

def hit (m : Nat) (p : Rat) := 1 - (1-p)^m

theorem valid {p : Rat} (m : Nat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ hit m p ∧ hit m p ≤ 1 := by
  have a : 0 ≤ 1-p := by linarith
  have b : (1-p)^m ≤ 1 := pow_le_one₀ a (by linarith)
  have c := pow_nonneg a m
  unfold hit
  constructor <;> linarith

theorem mono {p q : Rat} (m : Nat) (h : p ≤ q) (hq : q ≤ 1) :
    hit m p ≤ hit m q := by
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1-q) (by linarith : 1-q ≤ 1-p) m
  unfold hit
  linarith

theorem upper {p : Rat} (m : Nat) (hp : p ≤ 1) : hit m p ≤ m*p := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -p) m
  unfold hit
  rw [← sub_eq_add_neg] at h
  linarith

theorem diff {p q : Rat} (m : Nat) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (m : Rat) * (q-p) * (1-q)^m ≤ hit m q - hit m p := by
  have hn : 0 ≤ 1-q := by linarith
  induction m with
  | zero => simp [hit]
  | succ m ih =>
    have hq' := pow_nonneg hn m
    have t := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-q)
    unfold hit at t ⊢
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have hpow := pow_le_pow_left₀ hn (by linarith : 1-q ≤ 1-p) m
    have l : (1-q)^m * (1-q) ≤ (1-p)^m :=
      le_trans (mul_le_of_le_one_right hq' (by linarith)) hpow
    have hh := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ q-p)
    linarith

theorem gap {p q : Rat} (m : Nat) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (small : m*q ≤ 1/2) :
    (m : Rat) * (q-p) / 2 ≤ hit m q - hit m p := by
  apply le_trans _ (diff m hp hpq hq)
  have hi := upper m hq
  unfold hit at hi
  have hu : 1/2 ≤ (1-q)^m := by linarith
  have hn : 0 ≤ (m : Rat) * (q-p) := mul_nonneg (by positivity) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hu hn]

theorem decay {p : Rat} (m : Nat) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (1 + (m : Rat) * p) * (1-p)^m ≤ 1 := by
  have a := one_add_mul_le_pow (by linarith : -2 ≤ p) m
  have h : 0 ≤ 1-p := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right a (pow_nonneg h m))
  rw [← mul_pow]
  exact pow_le_one₀ (by apply mul_nonneg <;> linarith) (by nlinarith [sq_nonneg p])

theorem grow {p : Rat} (m : Nat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (small : (m : Rat) * p ≤ 1) :
    (m : Rat) * p / 2 ≤ hit m p := by
  have hh := decay m hp hq
  have hnn : 0 ≤ (m : Rat) * p := by positivity
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 + (m : Rat)*p)
  unfold hit
  nlinarith [mul_le_mul_of_nonneg_left small hnn]

def stage (r : Nat) (p : Rat) :=
  (hit (2^(r-1)) (p^r) + (1-hit (2^(r-1)) ((1/2)^r)))/2

theorem valid_stage {p : Rat} (r : Nat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ stage r p ∧ stage r p ≤ 1 := by
  obtain ⟨a,b⟩ := valid (2^(r-1)) (pow_nonneg hp r) (pow_le_one₀ hp hp')
  obtain ⟨c,d⟩ := valid (2^(r-1)) (pow_nonneg (by norm_num : (0:Rat) ≤ 1/2) r)
    (pow_le_one₀ (by norm_num) (by norm_num))
  unfold stage
  constructor <;> linarith

theorem high {p : Rat} (r : Nat) (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    1/2 ≤ stage r p := by
  have hn : 0 ≤ p := by linarith
  have hx := mono (2^(r-1)) (pow_le_pow_left₀ (by norm_num) hp r) (pow_le_one₀ hn hp')
  unfold stage
  linarith

theorem low {p e : Rat} {r : Nat} (hr : 0 < r) (hp : 0 ≤ p)
    (he : 0 ≤ e) (hpe : p ≤ 1/2-e) (small : (r:Rat)*(2*e) ≤ 1) :
    stage r p ≤ 1/2 - (r:Rat)*e/8 := by
  have h0 : 0 ≤ (1/2 : Rat) := by norm_num
  have hp' : p ≤ 1/2 := by linarith
  have scale : ((2^(r-1) : Nat):Rat) * (1/2)^r = 1/2 := by
    push_cast
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one, pow_succ (1/2 : Rat), ← mul_assoc, ← mul_pow]
      norm_num
  have hx := gap (2^(r-1)) (pow_nonneg hp r) (pow_le_pow_left₀ hp hp' r)
    (pow_le_one₀ h0 (by norm_num)) (le_of_eq scale)
  have hy := grow r (by linarith : 0 ≤ 2*e) (by linarith) small
  unfold hit at hy
  have hz := pow_le_pow_left₀ hp (show p ≤ 1/2*(1-2*e) by linarith) r
  rw [mul_pow] at hz
  have hw := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ((2^(r-1):Nat):Rat))
  rw [← mul_assoc, scale] at hw
  rw [mul_sub,scale] at hx
  unfold stage
  linarith

/-- First layer samples m = floor(N/K) independent half-density flags. -/
def seed (N K : Nat) (b : Rat) : Rat :=
  (hit (N/K) ((b / N + 0) / 2) + (1 - hit (N/K) (((K:Rat)/N+0)/2)))/2

theorem seed_bounds {N K : Nat} (hK : 0 < K) (hle : K ≤ N) :
    (N:Rat)/2 ≤ ((N/K : Nat):Rat) * K ∧ ((N/K : Nat):Rat) * K ≤ (N:Rat) := by
  have ha := Nat.div_mul_le_self N K
  have hb := Nat.mod_lt N hK
  have hc := Nat.mod_add_div' N K
  have hd := Nat.div_pos hle hK
  have he := Nat.le_mul_of_pos_left K hd
  have hh : (N:Rat) ≤ 2 * ((N/K:Nat):Rat) * K := by
    exact_mod_cast (show N ≤ 2 * (N/K) * K by rw [Nat.mul_assoc]; omega)
  exact ⟨by linarith, by exact_mod_cast ha⟩
end L12.Stretch

/- Module Seed -/
namespace L12.Stretch

theorem cap {N : Nat} {b : Rat} (hN : 0 < N) (hb : 0 ≤ b) (h : b ≤ N) :
    0 ≤ b / N / 2 ∧ b / N / 2 ≤ 1 := by
  have n : (0:Rat) < N := by positivity
  have t := (div_le_one n).mpr h
  exact ⟨by positivity, by linarith⟩

theorem fixed_seed {N K : Nat} (hK : 0 < K) (hle : K ≤ N) :
    0 ≤ 1 - hit (N/K) (((K:Rat)/N+0)/2) ∧
    1 - hit (N/K) (((K:Rat)/N+0)/2) ≤ 1 := by
  have n := lt_of_lt_of_le hK hle
  have b := cap n (by positivity : (0:Rat) ≤ K) (by exact_mod_cast hle)
  have k := valid (N/K) b.1 b.2
  rw [add_zero]
  constructor <;> linarith

theorem seed_valid {N K : Nat} {b : Rat} (hK : 0 < K) (hle : K ≤ N)
    (hb : 0 ≤ b) (h : b ≤ N) : 0 ≤ seed N K b ∧ seed N K b ≤ 1 := by
  have n := lt_of_lt_of_le hK hle
  have ok := cap n hb h
  have h₁ := valid (N/K) ok.1 ok.2
  have h₂ := fixed_seed hK hle
  unfold seed
  rw [add_zero (b / N)]
  constructor <;> linarith

theorem seed_high {N K : Nat} {b : Rat} (hK : 0 < K) (hle : K ≤ N)
    (hb : K ≤ b) (h : b ≤ N) : 1/2 ≤ seed N K b := by
  have n := lt_of_lt_of_le hK hle
  have nn : (0:Rat) < N := by positivity
  have ok := cap n (le_trans (by positivity) hb) h
  have hh := mono (N/K) (show (K:Rat) / N / 2 ≤ b / N / 2 from
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb nn.le) (by norm_num)) ok.2
  simp only [seed, add_zero]
  linarith

theorem seed_low {N K : Nat} {b C : Rat} (hK : 0 < K) (hle : K ≤ N)
    (hb : 0 ≤ b) (hc : 0 < C) (gapC : b*C + K ≤ K*C) :
    seed N K b ≤ 1/2 - 1/(16*C) := by
  have n := lt_of_lt_of_le hK hle
  have nn : (0:Rat) < N := by positivity
  have kk : (0:Rat) < K := by positivity
  have bb : b ≤ K := le_of_mul_le_mul_right (by linarith) hc
  have ok := cap n kk.le (by exact_mod_cast hle)
  have le : b / N / 2 ≤ (K:Rat) / N / 2 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right bb nn.le) (by norm_num)
  obtain ⟨lo,hi⟩ := seed_bounds hK hle
  have sm : ((N/K:Nat):Rat)*((K:Rat) / N / 2) ≤ 1/2 := by
    field_simp
    linarith
  have fact := gap (N/K) (by positivity) le ok.2 sm
  have t := mul_le_mul_of_nonneg_left gapC (by positivity : (0:Rat) ≤ ((N/K:Nat):Rat))
  have mass : 1/(16*C) ≤ ((N/K:Nat):Rat) * ((K:Rat)/N/2-b/N/2) / 4 := by
    field_simp
    linarith
  simp only [seed, add_zero]
  linarith
end L12.Stretch

/- Module Amplify -/
namespace L12.Stretch

def twice (N K D : Nat) (b : Rat) :=
  stage (1024*D) (stage (1024*D) (seed N K b))

theorem bounds_twice {N K D : Nat} {b : Rat} (hK : 0 < K) (hle : K ≤ N)
    (hb : 0 ≤ b) (h : b ≤ N) :
    0 ≤ twice N K D b ∧ twice N K D b ≤ 1 := by
  have a := seed_valid hK hle hb h
  have hx := valid_stage (1024*D) a.1 a.2
  exact valid_stage _ hx.1 hx.2

theorem twice_high {N K D : Nat} {b : Rat} (hK : 0 < K) (hle : K ≤ N)
    (hb : K ≤ b) (h : b ≤ N) : 1/2 ≤ twice N K D b := by
  have a := seed_valid hK hle (le_trans (by positivity) hb) h
  have hx := valid_stage (1024*D) a.1 a.2
  exact high _ (high _ (seed_high hK hle hb h) a.2) hx.2

theorem twice_low {N K D : Nat} {b : Rat} (hd : 0 < D) (hK : 0 < K) (hle : K ≤ N)
    (hb : 0 ≤ b) (h : b ≤ N)
    (hb' : b * (16384 * (D:Rat)^2) + K ≤ K * (16384 * (D:Rat)^2)) :
    twice N K D b ≤ 1/2 - 1/16 := by
  have de : 1 ≤ (D:Rat) := by exact_mod_cast hd
  have dn : 0 < (D:Rat) := by positivity
  have rpos : 0 < 1024*D := by omega
  have a := seed_valid hK hle hb h
  have low0 := seed_low hK hle hb (by positivity) hb'
  have z : (((1024*D):Nat):Rat) * (2 * (1 / (16 * (16384 * (D:Rat)^2)))) ≤ 1 := by
    push_cast
    field_simp
    linarith
  have low1 := low rpos a.1 (by positivity) low0 z
  have form : (((1024*D):Nat):Rat) * (1 / (16 * (16384 * (D:Rat)^2))) / 8 =
      1/(2048 * (D:Rat)) := by
    push_cast
    field_simp
    ring
  rw [form] at low1
  have hx := valid_stage (1024*D) a.1 a.2
  have z' : (((1024*D):Nat):Rat) * (2 * (1 / (2048 * (D:Rat)))) ≤ 1 := by
    push_cast
    field_simp
    norm_num
  have low2 := low rpos hx.1 (by positivity) low1 z'
  have form' : (((1024*D):Nat):Rat) * (1 / (2048 * (D:Rat))) / 8 = 1/16 := by
    push_cast
    field_simp
    ring
  rw [form'] at low2
  exact low2

end L12.Stretch

/- Module Saturate -/
/-!
A final probability amplifier for a fixed positive gap. These four layers use
only independent repetitions of AND and OR. The error analysis is over the
rationals, even when the number of repetitions is large.
-/

namespace L12.Saturate

def r (D : Nat) := 128 * D

def s (n : Nat) := 2 * (n + 1)

def M (n D : Nat) := 2 ^ r D * (16 * (n + 1))

def q (n D : Nat) (p : Rat) := 1 - (1 - p ^ r D) ^ M n D

def y (n D : Nat) (p : Rat) := 1 - (1 - q n D p ^ s n) ^ s n

theorem valid_q (n D : Nat) {p : Rat} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ q n D p ∧ q n D p ≤ 1 :=
  Stretch.valid _ (pow_nonneg hp _) (pow_le_one₀ hp hp')

theorem valid (n D : Nat) {p : Rat} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ y n D p ∧ y n D p ≤ 1 := by
  obtain ⟨h, h'⟩ := valid_q n D hp hp'
  exact Stretch.valid _ (pow_nonneg h _) (pow_le_one₀ h h')

private theorem scale (n D : Nat) (p : Rat) :
    (M n D : Rat) * p ^ r D = (8 * (s n : Rat)) * (2 * p) ^ r D := by
  unfold M s
  push_cast
  rw [mul_pow]
  ring

/-- Above the threshold, the first pair of layers has failure at most 1/(8s). -/
theorem high_q (n D : Nat) {p : Rat} (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    1 - q n D p ≤ 1 / (8 * (s n : Rat)) := by
  have h0 : 0 ≤ p := by linarith
  have h1 : p ^ r D ≤ 1 := pow_le_one₀ h0 hp'
  have h2 := Stretch.decay (M n D) (pow_nonneg h0 (r D)) h1
  have h3 : 1 ≤ (2 * p) ^ r D := one_le_pow₀ (by linarith)
  have bound : 8 * (s n : Rat) ≤ 1 + (M n D : Rat) * p ^ r D := by
    rw [scale]
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (s n : Rat) by positivity)]
  apply (le_div_iff₀ (by unfold s; positivity)).mpr
  rw [q, sub_sub_cancel, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right bound (pow_nonneg (by linarith) _)) h2

private theorem contraction (D : Nat) {p : Rat} (hp : 0 ≤ p) (h : p ≤ 1/2 - 1/16) :
    (2 * p) ^ r D ≤ 1 / (((2 : Rat) ^ 16) ^ D) := by
  have bound : (7/8 : Rat) ^ 128 ≤ 1 / (2 : Rat) ^ 16 := by norm_num
  have h' : (2 * p) ^ 128 ≤ 1 / (2 : Rat) ^ 16 :=
    le_trans (pow_le_pow_left₀ (by positivity) (by linarith : 2 * p ≤ 7/8) 128) bound
  rw [r, pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) h' D

private theorem room {n D : Nat} (hD : 1 ≤ D) (hn : n+2 ≤ 2^D) :
    (8 * (s n : Rat)) ^ 2 ≤ ((2 : Rat) ^ 16) ^ D := by
  have a : 8 * s n ≤ 2 ^ (4 + D) := by
    rw [pow_add, s]
    omega
  have b := Nat.pow_le_pow_left a 2
  rw [← pow_mul] at b
  have c : (8 * s n) ^ 2 ≤ ((2 : Nat) ^ 16) ^ D := by
    rw [← pow_mul]
    exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast c

/-- Below the threshold, the first pair of layers has success at most 1/(8s). -/
theorem low_q {n D : Nat} {p : Rat} (hD : 1 ≤ D) (hn : n+2 ≤ 2^D)
    (hp : 0 ≤ p) (h : p ≤ 1/2 - 1/16) :
    q n D p ≤ 1 / (8 * (s n : Rat)) := by
  have h1 : p ^ r D ≤ 1 := pow_le_one₀ hp (by linarith)
  have h2 : q n D p ≤ (M n D : Rat) * p ^ r D := Stretch.upper _ h1
  rw [scale] at h2
  have h3 := contraction D hp h
  have h4 := room hD hn
  apply (le_div_iff₀ (by unfold s; positivity)).mpr
  calc
    _ ≤ (8 * (s n : Rat)) * (2 * p) ^ r D * (8 * (s n : Rat)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (8 * (s n : Rat)) ^ 2 * (2 * p) ^ r D := by ring
    _ ≤ ((2 : Rat) ^ 16) ^ D * (1 / (((2 : Rat) ^ 16) ^ D)) :=
      mul_le_mul h4 h3 (by positivity) (by positivity)
    _ = 1 := mul_one_div_cancel (by positivity)

private theorem error_scale (n : Nat) :
    (1 / 8 : Rat) ^ s n < 1 / (4 : Rat) ^ n := by
  rw [one_div_pow]
  apply one_div_lt_one_div_of_lt (by positivity)
  calc
    (4 : Rat) ^ n ≤ (8 : Rat) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    _ < 8 ^ s n := pow_lt_pow_right₀ (by norm_num) (by unfold s; omega)

private theorem rescale (n : Nat) {z : Rat} (h : z ≤ 1 / (8 * (s n : Rat))) :
    (s n : Rat) * z ≤ 1 / 8 := by
  have b := (le_div_iff₀ (by unfold s; positivity : 0 < 8 * (s n : Rat))).mp h
  linarith

/-- True instances have failure probability strictly below the union-bound budget. -/
theorem high (n D : Nat) {p : Rat} (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    1 - y n D p < 1 / (4 : Rat) ^ n := by
  obtain ⟨hq,hq'⟩ := valid_q n D (by linarith : 0 ≤ p) hp'
  have ub := Stretch.upper (s n) (show 1 - q n D p ≤ 1 by linarith)
  rw [Stretch.hit, sub_sub_cancel] at ub
  have h0 : 0 ≤ 1 - q n D p ^ s n := sub_nonneg.mpr (pow_le_one₀ hq hq')
  have h1 := le_trans ub (rescale n (high_q n D hp hp'))
  rw [y, sub_sub_cancel]
  exact lt_of_le_of_lt (pow_le_pow_left₀ h0 h1 (s n)) (error_scale n)

/-- False instances have success probability strictly below the union-bound budget. -/
theorem low {n D : Nat} {p : Rat} (hD : 1 ≤ D) (hn : n+2 ≤ 2^D)
    (hp : 0 ≤ p) (h : p ≤ 1/2 - 1/16) :
    y n D p < 1 / (4 : Rat) ^ n := by
  obtain ⟨hq,hq'⟩ := valid_q n D hp (by linarith)
  have h1 := rescale n (low_q hD hn hp h)
  have h2 : 1 ≤ s n := by unfold s; omega
  have h3 : (s n : Rat) ≤ (s n : Rat) ^ s n := by
    have v : (1 : Rat) ≤ (s n : Rat) := by exact_mod_cast h2
    simpa only [pow_one] using pow_le_pow_right₀ v h2
  calc
    y n D p ≤ (s n : Rat) * q n D p ^ s n :=
      Stretch.upper _ (pow_le_one₀ hq hq')
    _ ≤ (s n : Rat) ^ s n * q n D p ^ s n :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hq _)
    _ = ((s n : Rat) * q n D p) ^ s n := (mul_pow _ _ _).symm
    _ ≤ (1 / 8 : Rat) ^ s n :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hq) h1 _
    _ < 1 / (4 : Rat) ^ n := error_scale n

/-- Both sides of the gap together, with no external probability lemmas. -/
theorem bounds {n D : Nat} {p : Rat} (hD : 1 ≤ D) (hn : n+2 ≤ 2^D)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1/2 ≤ p → 1 - y n D p < 1 / (4 : Rat) ^ n) ∧
    (p ≤ 1/2 - 1/16 → y n D p < 1 / (4 : Rat) ^ n) :=
  ⟨fun h => high n D h hp', low hD hn hp⟩

end L12.Saturate

/- Module Coin -/
namespace L12.Coin
open RandomTest Select Stretch

variable {n d k m : Nat} {p : Word n → Rat}

theorem mass (S : Flags n) (w : Word n) :
    weight S w = (retained S w).length := by
  classical
  have hm : (List.finRange (n+1)).map Fin.val = List.range (n+1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  unfold weight retained
  rw [← List.countP_eq_length_filter, ← hm, List.countP_map]
  apply List.countP_congr
  intro i _
  rw [bit_true, Function.comp_apply, decide_eq_true_iff]
  constructor
  · exact fun h => ⟨i, rfl, h⟩
  · rintro ⟨j,hj,h⟩
    exact Fin.ext hj ▸ h

theorem bit_bound (n : Nat) : 2 ^ bits n ≤ (n+2)^2 := by
  rw [bits,Nat.pow_succ]
  have h := Nat.log2_self_le (Nat.succ_ne_zero n)
  nlinarith

theorem rep_bound (n a : Nat) : 2 ^ (a * bits n) ≤ (n+2)^(2*a) := by
  rw [Nat.mul_comm a, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (bit_bound n) _

theorem rep_linear (n a : Nat) : a * bits n ≤ (n+2)^(2*a) :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (rep_bound n a)

theorem factor (n a : Nat) : 2^a * (n+1) ≤ (n+2)^(a+1) := by
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) a) (by omega)

theorem repeat_final (n : Nat) : Saturate.M n (bits n) ≤ (n+2)^261 := by
  rw [show 261 = 2 * 128 + (4+1) by decide, Nat.pow_add]
  exact Nat.mul_le_mul (rep_bound n 128) (factor n 4)

theorem hit_layer (hp : Has n d p) (hm : m ≤ (n+2)^k) :
    Has n (d+1+k+1) (fun w => hit m (p w)) :=
  (hp.neg.power hm).neg

theorem raise_layer (hp : Has n d p) :
    Has n (d+2048+1+2048+1) (fun w => stage (1024*bits n) (p w)) := by
  let r := 1024 * bits n
  have h : 2^(r-1) ≤ (n+2)^(2*1024) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
      (rep_bound n 1024)
  have hh := hit_layer (hp.power (rep_linear n 1024)) h
  have ht := valid (2^(r-1)) (pow_nonneg (by norm_num : (0:Rat) ≤ 1/2) r)
    (pow_le_one₀ (by norm_num) (by norm_num))
  exact hh.mix (Has.fixed (a := 1-hit (2^(r-1)) ((1/2)^r)) (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))

theorem seed_layer {K : Nat} (hK : 0 < K) (hle : K ≤ n+1) {S : Flags n}
    (hs : ∀ i, Test n d (S i)) :
    Has n (d+1+1+1) (fun w => seed (n+1) K (weight S w)) := by
  have first := (Has.flags hs).mix (Has.fixed (a:=0) (by norm_num) (by norm_num))
  have upper' : (n+1)/K ≤ (n+2)^1 := by
    rw [Nat.pow_one]
    exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have h := fixed_seed hK hle
  exact (hit_layer first upper').mix (Has.fixed h.1 h.2)

theorem last_layer (hp : Has n d p) :
    Has n (d+256+1+261+1+2+1+2+1) (fun w => Saturate.y n (bits n) (p w)) :=
  hit_layer ((hit_layer (hp.power (rep_linear n 128)) (repeat_final n)).power (factor n 1))
    (factor n 1)

end L12.Coin

/- Module GapProof -/
namespace L12.Coin
open RandomTest Select Stretch Estimators

def cost := 3+4098+4098+525

theorem threshold {n d K : Nat} {S : Flags n}
    (hK : 0 < K) (hle : K ≤ n+1) (hs : ∀ i, Test n d (S i)) :
    ∃ P : Pred n, Test n (d+cost) P ∧
      ∀ w, (K ≤ (retained S w).length → P w) ∧
        ((retained S w).length * (16384 * bits n ^ 2) + K ≤
          K * (16384 * bits n ^ 2) → ¬ P w) := by
  have base := last_layer (raise_layer (raise_layer (seed_layer hK hle hs)))
  have hh : Has n (d+cost) (fun w =>
      Saturate.y n (bits n) (twice (n+1) K (bits n) (weight S w))) := by
    exact base.lift (by unfold cost; omega)
  have hd : 1 ≤ bits n := Nat.succ_pos _
  have hu : n+2 ≤ 2^bits n := (bits_le n _).mp (Nat.le_refl _)
  have h₁ (w : Word n) : (weight S w : Rat) ≤ ((n+1 : Nat) : Rat) :=
    by exact_mod_cast weight_le S w
  have h₂ (w : Word n) := bounds_twice (D := bits n) hK hle
    (by positivity : (0:Rat) ≤ weight S w) (h₁ w)
  have ok (w : Word n) := Saturate.bounds hd hu (h₂ w).1 (h₂ w).2
  refine hh.choose_gap (fun w => K ≤ (retained S w).length)
    (fun w => (retained S w).length * (16384 * bits n ^ 2) + K ≤
          K * (16384 * bits n ^ 2)) ?_ ?_ ?_
  · intro w h
    have t := Nat.mul_le_mul_right (16384 * bits n ^ 2) h
    omega
  · intro w h
    rw [← mass] at h
    exact (ok w).1 (twice_high hK hle (by exact_mod_cast h) (h₁ w))
  · intro w h
    rw [← mass] at h
    apply (ok w).2
    apply twice_low hd hK hle (by positivity) (h₁ w)
    exact_mod_cast h

/-- For a fixed flag family choose the least test depth, so the
threshold function is shared even if the caller uses different bounds. -/
theorem gaps (n : Nat) : Gaps n cost := by
  classical
  intro S K hK hle
  by_cases hx : ∃ d, ∀ i, Test n d (S i)
  · obtain ⟨Q, hq, fact⟩ := threshold hK hle (Nat.find_spec hx)
    refine ⟨Q, ?_, fact⟩
    intro d hd
    exact hq.lift (Nat.add_le_add_right (Nat.find_min' hx hd) _)
  · refine ⟨fun w => K ≤ (retained S w).length, fun d hd => False.elim (hx ⟨d,hd⟩), ?_⟩
    intro w
    refine ⟨fun h => h, ?_⟩
    intro h hb
    have t := Nat.mul_le_mul_right (16384 * bits n ^ 2) hb
    omega

end L12.Coin

/- Module Link -/
/-! From verified alignment tables to the exact upstream formula bound. -/
open OMA.S_intermediate_vpl_l12_ac0
/-- Concrete upper bounds. The constants are deliberately generous.
The gap construction costs 8724, the alignment relation costs 17594,
and the outer grammar verifier adds 11. -/
theorem L12.explicit_bound :
    ∃ C : ∀ n, AC0Circuit (4*n),
    (∀ n, circuitDepth (C n) ≤ 17605 ∧ circuitSize (C n) ≤ 2 * (n+3)^17606) ∧
    ∀ n w, evalCircuit (C n) (oneHot w) = true ↔ InL12 (List.ofFn w) := by
  have bound := L12.from_alignment (L12.Engine.alignment L12.Coin.gaps)
  have depth : L12.Box.depth L12.Coin.cost (8+L12.Coin.cost+18)+11 = 17605 := by decide
  rw [depth, show (17605 : Nat) + 1 = 17606 by decide] at bound
  exact bound

theorem L12.to_target {d : Nat}
    (h : ∃ C : ∀ n, AC0Circuit (4*n),
      (∀ n, circuitDepth (C n) ≤ d ∧ circuitSize (C n) ≤ 2 * (n+3)^(d+1)) ∧
      ∀ n w, evalCircuit (C n) (oneHot w) = true ↔ InL12 (List.ofFn w)) :
    type_of% @OMA.S_intermediate_vpl_l12_ac0.main := by
  classical
  obtain ⟨F, cost, ok⟩ := h
  refine ⟨d, Polynomial.C 2 * (Polynomial.X + Polynomial.C 3)^(d+1), F, ?_, ?_⟩
  · intro n
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact cost n
  · intro n w
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    exact ok n w

/- Module Solution -/
theorem OMA.solution : type_of% @OMA.S_intermediate_vpl_l12_ac0.main := by
  exact L12.to_target (d := 17605) L12.explicit_bound
