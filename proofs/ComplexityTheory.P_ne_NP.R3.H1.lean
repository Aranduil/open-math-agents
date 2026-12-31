import OMAReductions.R_ComplexityTheory_P_ne_NP_R3

-- Credit: @NotoriousPyro

/-
# Direct micro-step circuit simulation of polynomial-time `FinTM2` deciders (P ⊆ P/poly)

Directly compiles any `TM2ComputableInPolyTime` decider into a polynomial-size Boolean circuit
over arbitrary 2-input gates by unrolling one-hot micro-steps of `TM2.stepAux`.
-/

namespace OMA.DirectPPoly

open ComplexityTheory BitstringEncoding Turing Turing.TM2
open scoped Classical

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

/- ### Circuit builder with prefix-monotone wire invariants -/

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

private def ValidGates (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i

private lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih => simp only [evalWires, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega

private lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  simp [evalWires, List.foldl_append]

private lemma evalWires_getElem?_of_lt (gs : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (evalWires gs x)[i]? = x[i]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hlt : i < (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]).length := by
      simp; omega
    change (evalWires gs (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]))[i]? = x[i]?
    rw [ih _ hlt, List.getElem?_append_left hi]

private lemma evalWires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    evalWires (gs ++ [g]) x =
      evalWires gs x ++
        [g.1 ((evalWires gs x)[g.2.1]?.getD false) ((evalWires gs x)[g.2.2]?.getD false)] := by
  rw [evalWires_append]; rfl

private lemma validGates_snoc {n : ℕ} {gs : List Gate} {g : Gate} (hv : ValidGates n gs)
    (h1 : g.2.1 < n + gs.length) (h2 : g.2.2 < n + gs.length) :
    ValidGates n (gs ++ [g]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]; exact hv i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨h1, h2⟩

private structure Wire (n : ℕ) (gs : List Gate) (f : List Bool → Bool) where
  idx : ℕ
  lt : idx < n + gs.length
  eval : ∀ x, x.length = n → (evalWires gs x)[idx]?.getD false = f x

private def Wire.weaken {n : ℕ} {gs₁ gs₂ : List Gate} {f : List Bool → Bool}
    (hp : gs₁ <+: gs₂) (w : Wire n gs₁ f) : Wire n gs₂ f where
  idx := w.idx
  lt := lt_of_lt_of_le w.lt (Nat.add_le_add_left hp.length_le n)
  eval x hx := by
    obtain ⟨suf, rfl⟩ := hp
    rw [evalWires_append, evalWires_getElem?_of_lt]
    · exact w.eval x hx
    · rw [evalWires_length, hx]; exact w.lt

private structure CRes (n : ℕ) (gs₀ : List Gate) (B : ℕ) (α : List Gate → Type) where
  gs : List Gate
  pref : gs₀ <+: gs
  valid : ValidGates n gs
  len_le : gs.length ≤ gs₀.length + B
  val : α gs

private def emitGate {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (op : Bool → Bool → Bool) {fu fv : List Bool → Bool}
    (u : Wire n gs fu) (v : Wire n gs fv) :
    CRes n gs 1 (fun gs' => Wire n gs' (fun x => op (fu x) (fv x))) where
  gs := gs ++ [(op, u.idx, v.idx)]
  pref := List.prefix_append gs _
  valid := validGates_snoc hv u.lt v.lt
  len_le := by simp
  val := {
    idx := n + gs.length
    lt := by simp
    eval := fun x hx => by
      rw [evalWires_snoc]
      have hlen : (evalWires gs x).length = n + gs.length := by rw [evalWires_length, hx]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp [u.eval x hx, v.eval x hx]
  }

private def emitOrList {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (z : Wire n gs (fun _ => false)) :
    (items : List (Σ f : List Bool → Bool, Wire n gs f)) →
    CRes n gs items.length (fun gs' => Wire n gs' (fun x => items.any (fun p => p.1 x)))
  | [] => {
      gs := gs, pref := List.prefix_refl gs, valid := hv, len_le := by simp
      val := {
        idx := z.idx, lt := z.lt
        eval := fun x hx => by simpa using z.eval x hx
      }
    }
  | ⟨f, w⟩ :: rest => by
    let r1 := emitOrList hv z rest
    let r2 := emitGate r1.valid or (w.weaken r1.pref) r1.val
    refine {
      gs := r2.gs
      pref := r1.pref.trans r2.pref
      valid := r2.valid
      len_le := by have := r1.len_le; have := r2.len_le; simp; omega
      val := {
        idx := r2.val.idx, lt := r2.val.lt
        eval := fun x hx => by simpa [List.any_cons] using r2.val.eval x hx
      }
    }

private noncomputable def emitTabGo {ι : Type} {n B : ℕ} {spec : ι → List Bool → Bool}
    {gs : List Gate}
    (build : ∀ (gs' : List Gate), gs <+: gs' → ValidGates n gs' → (i : ι) →
      CRes n gs' B (fun gs'' => Wire n gs'' (spec i))) :
    (xs : List ι) → (gs' : List Gate) → gs <+: gs' → ValidGates n gs' →
    CRes n gs' (xs.length * B) (fun gs'' => ∀ i ∈ xs, Wire n gs'' (spec i))
  | [], gs', _, hv' => {
      gs := gs', pref := List.prefix_refl _, valid := hv', len_le := by simp
      val := fun _ h => (List.not_mem_nil h).elim
    }
  | i :: rest, gs', hp', hv' =>
      let r1 := build gs' hp' hv' i
      let r2 := emitTabGo build rest r1.gs (hp'.trans r1.pref) r1.valid
      { gs := r2.gs, pref := r1.pref.trans r2.pref, valid := r2.valid
        len_le := by
          have := r1.len_le; have := r2.len_le
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        val := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact r1.val.weaken r2.pref
          · exact r2.val j (by simpa [hji] using hj) }

private noncomputable def emitTab {ι : Type} [Fintype ι] {n B : ℕ} {spec : ι → List Bool → Bool}
    {gs : List Gate} (hv : ValidGates n gs)
    (build : ∀ (gs' : List Gate), gs <+: gs' → ValidGates n gs' → (i : ι) →
      CRes n gs' B (fun gs'' => Wire n gs'' (spec i))) :
    CRes n gs (Fintype.card ι * B) (fun gs' => ∀ i : ι, Wire n gs' (spec i)) :=
  let items := (Finset.univ : Finset ι).toList
  have hlen : items.length = Fintype.card ι := by simp [items]
  let r := emitTabGo build items gs (List.prefix_refl gs) hv
  { gs := r.gs, pref := r.pref, valid := r.valid
    len_le := by simpa [hlen] using r.len_le
    val := fun i => r.val i (by simp [items]) }

/- ### Micro-step semantics of `FinTM2` with bounded stack height -/

section Sim

variable (L : DecisionProblem)
variable (c : TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
  (bitEncode : Bool → List Bool) L)

private def stmtSubs : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → List (TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
  | .push k f q => .push k f q :: stmtSubs q
  | .peek k f q => .peek k f q :: stmtSubs q
  | .pop k f q => .pop k f q :: stmtSubs q
  | .load f q => .load f q :: stmtSubs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (stmtSubs q₁ ++ stmtSubs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

private lemma self_mem_stmtSubs (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) : q ∈ stmtSubs L c q := by
  cases q <;> simp [stmtSubs]

private lemma stmtSubs_trans {q₁ q₂ q₃ : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ}
    (h1 : q₁ ∈ stmtSubs L c q₂) (h2 : q₂ ∈ stmtSubs L c q₃) : q₁ ∈ stmtSubs L c q₃ := by
  induction q₃ with
  | push k f q ih =>
    simp only [stmtSubs, List.mem_cons] at h2
    rcases h2 with rfl | h2
    · exact h1
    · simp only [stmtSubs, List.mem_cons]; exact Or.inr (ih h2)
  | peek k f q ih =>
    simp only [stmtSubs, List.mem_cons] at h2
    rcases h2 with rfl | h2
    · exact h1
    · simp only [stmtSubs, List.mem_cons]; exact Or.inr (ih h2)
  | pop k f q ih =>
    simp only [stmtSubs, List.mem_cons] at h2
    rcases h2 with rfl | h2
    · exact h1
    · simp only [stmtSubs, List.mem_cons]; exact Or.inr (ih h2)
  | load f q ih =>
    simp only [stmtSubs, List.mem_cons] at h2
    rcases h2 with rfl | h2
    · exact h1
    · simp only [stmtSubs, List.mem_cons]; exact Or.inr (ih h2)
  | branch f q₁' q₂' ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · simp only [stmtSubs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (ih₁ h2))
    · simp only [stmtSubs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (ih₂ h2))
  | goto f =>
    simp only [stmtSubs, List.mem_singleton] at h2; subst h2; exact h1
  | halt =>
    simp only [stmtSubs, List.mem_singleton] at h2; subst h2; exact h1

private def stmtDepth : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 1
  | .halt => 1

private noncomputable def allStmts : List (TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :=
  ((Finset.univ : Finset c.tm.Λ).toList.map c.tm.m).flatMap (stmtSubs L c)

private noncomputable def maxDepth : ℕ :=
  Finset.univ.sup (fun l : c.tm.Λ => stmtDepth L c (c.tm.m l)) + 1

private lemma depth_le_maxDepth (l : c.tm.Λ) : stmtDepth L c (c.tm.m l) ≤ maxDepth L c := by
  have := Finset.le_sup (f := fun l : c.tm.Λ => stmtDepth L c (c.tm.m l)) (Finset.mem_univ l)
  dsimp [maxDepth]; omega

private lemma mem_allStmts_m (l : c.tm.Λ) : c.tm.m l ∈ allStmts L c := by
  simp only [allStmts, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨c.tm.m l, ⟨l, rfl⟩, self_mem_stmtSubs L c _⟩

private lemma mem_allStmts_of_sub {q₁ q₂ : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ}
    (h1 : q₁ ∈ stmtSubs L c q₂) (h2 : q₂ ∈ allStmts L c) : q₁ ∈ allStmts L c := by
  simp only [allStmts, List.mem_flatMap] at h2 ⊢
  obtain ⟨q₃, hq₃, h23⟩ := h2
  exact ⟨q₃, hq₃, stmtSubs_trans L c h1 h23⟩

private noncomputable abbrev StmtIdx := Fin (allStmts L c).length

private noncomputable def stmtIdxOf (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (hq : q ∈ allStmts L c) : StmtIdx L c :=
  ⟨(allStmts L c).idxOf q, List.idxOf_lt_length_iff.mpr hq⟩

private lemma getElem_stmtIdxOf {q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ} (hq : q ∈ allStmts L c) :
    (allStmts L c)[(stmtIdxOf L c q hq).val] = q := by
  simp [stmtIdxOf]

private noncomputable def stmtSyms (k : c.tm.K) :
    TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → List (c.tm.Γ k)
  | .push k' f q =>
      (if h : k' = k then (Finset.univ : Finset c.tm.σ).toList.map (fun v => h ▸ f v) else []) ++
        stmtSyms k q
  | .peek _ _ q => stmtSyms k q
  | .pop _ _ q => stmtSyms k q
  | .load _ q => stmtSyms k q
  | .branch _ q₁ q₂ => stmtSyms k q₁ ++ stmtSyms k q₂
  | .goto _ => []
  | .halt => []

private noncomputable def syms (k : c.tm.K) : List (c.tm.Γ k) :=
  ((if h : k = c.tm.k₀ then [h ▸ c.inputAlphabet.symm false, h ▸ c.inputAlphabet.symm true] else []) ++
   (if h : k = c.tm.k₁ then [h ▸ c.outputAlphabet.symm false, h ▸ c.outputAlphabet.symm true] else []) ++
   ((allStmts L c).flatMap (stmtSyms L c k))).dedup

private lemma nodup_syms (k : c.tm.K) : (syms L c k).Nodup := List.nodup_dedup _

private lemma mem_syms_in (b : Bool) : c.inputAlphabet.symm b ∈ syms L c c.tm.k₀ := by
  simp only [syms, List.mem_dedup, List.mem_append, ↓reduceDIte]
  cases b <;> simp

private lemma mem_syms_out (b : Bool) : c.outputAlphabet.symm b ∈ syms L c c.tm.k₁ := by
  simp only [syms, List.mem_dedup, List.mem_append, ↓reduceDIte]
  cases b <;> simp

private lemma mem_syms_push {k : c.tm.K} {f : c.tm.σ → c.tm.Γ k}
    {q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ} (hq : TM2.Stmt.push k f q ∈ allStmts L c) (v : c.tm.σ) :
    f v ∈ syms L c k := by
  simp only [syms, List.mem_dedup, List.mem_append, List.mem_flatMap]
  right
  exact ⟨TM2.Stmt.push k f q, hq, by simp [stmtSyms]⟩

private noncomputable abbrev Val (k : c.tm.K) := Option (Fin (syms L c k).length)

private noncomputable def valToOpt (k : c.tm.K) : Val L c k → Option (c.tm.Γ k)
  | none => none
  | some i => some ((syms L c k)[i.val])

private noncomputable def optToVal (k : c.tm.K) : Option (c.tm.Γ k) → Val L c k
  | none => none
  | some a =>
      if h : a ∈ syms L c k then
        some ⟨(syms L c k).idxOf a, List.idxOf_lt_length_iff.mpr h⟩
      else none

private lemma valToOpt_optToVal {k : c.tm.K} {a : c.tm.Γ k} (ha : a ∈ syms L c k) :
    valToOpt L c k (optToVal L c k (some a)) = some a := by
  simp [optToVal, valToOpt, ha]

private lemma optToVal_inj {k : c.tm.K} {a b : c.tm.Γ k}
    (ha : a ∈ syms L c k) (hb : b ∈ syms L c k) :
    optToVal L c k (some a) = optToVal L c k (some b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg (valToOpt L c k) h
    rw [valToOpt_optToVal L c ha, valToOpt_optToVal L c hb] at this
    exact Option.some.inj this
  · rintro rfl; rfl

private noncomputable abbrev Ctrl := Option (StmtIdx L c) × c.tm.σ

private structure MCfg (H : ℕ) where
  ctrl : Ctrl L c
  stk : ∀ k : c.tm.K, Fin H → Val L c k

private noncomputable def ctrlStepStmt (H : ℕ) (v : c.tm.σ) (top : ∀ k : c.tm.K, Val L c k) :
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) → q ∈ allStmts L c → Ctrl L c
  | .halt, _ => (none, v)
  | .goto f, _ => (some (stmtIdxOf L c (c.tm.m (f v)) (mem_allStmts_m L c _)), v)
  | .load f q', hi =>
      (some (stmtIdxOf L c q' (mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hi)), f v)
  | .branch f q₁ q₂, hi =>
      let q' := cond (f v) q₁ q₂
      have hq' : q' ∈ allStmts L c := by
        cases hf : f v <;> exact mem_allStmts_of_sub L c (by simp [q', hf, stmtSubs, self_mem_stmtSubs]) hi
      (some (stmtIdxOf L c q' hq'), v)
  | .peek k f q', hi =>
      (some (stmtIdxOf L c q' (mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hi)),
        f v (if 0 < H then valToOpt L c k (top k) else none))
  | .push _ _ q', hi =>
      (some (stmtIdxOf L c q' (mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hi)), v)
  | .pop k f q', hi =>
      (some (stmtIdxOf L c q' (mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hi)),
        f v (if 0 < H then valToOpt L c k (top k) else none))

private noncomputable def ctrlStep (H : ℕ) (ctrl : Ctrl L c) (top : ∀ k : c.tm.K, Val L c k) :
    Ctrl L c :=
  match ctrl.1 with
  | none => ctrl
  | some i => ctrlStepStmt L c H ctrl.2 top (allStmts L c)[i.val] (List.getElem_mem i.isLt)

private lemma ctrlStep_stmtIdxOf (H : ℕ) (v : c.tm.σ) (top : ∀ k : c.tm.K, Val L c k)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (hq : q ∈ allStmts L c) :
    ctrlStep L c H (some (stmtIdxOf L c q hq), v) top = ctrlStepStmt L c H v top q hq := by
  have haux : ∀ q' (hq' : q' ∈ allStmts L c), q' = q →
      ctrlStepStmt L c H v top q' hq' = ctrlStepStmt L c H v top q hq := by
    rintro _ _ rfl; rfl
  exact haux _ _ (getElem_stmtIdxOf L c hq)

private noncomputable def isPushK (k : c.tm.K) (ctrl : Ctrl L c) : Bool :=
  match ctrl.1 with
  | none => false
  | some i =>
    match (allStmts L c)[i.val] with
    | .push k' _ _ => decide (k' = k)
    | _ => false

private noncomputable def isPopK (k : c.tm.K) (ctrl : Ctrl L c) : Bool :=
  match ctrl.1 with
  | none => false
  | some i =>
    match (allStmts L c)[i.val] with
    | .pop k' _ _ => decide (k' = k)
    | _ => false

private noncomputable def isPushValK (k : c.tm.K) (a : Val L c k) (ctrl : Ctrl L c) : Bool :=
  match ctrl.1 with
  | none => false
  | some i =>
    match (allStmts L c)[i.val] with
    | .push k' f _ => if h : k' = k then decide (optToVal L c k (some (h ▸ f ctrl.2)) = a) else false
    | _ => false

private noncomputable def stkStep (H : ℕ) (ctrl : Ctrl L c) (stk : ∀ k : c.tm.K, Fin H → Val L c k)
    (k : c.tm.K) (j : Fin H) : Val L c k :=
  match ctrl.1 with
  | none => stk k j
  | some i =>
    match (allStmts L c)[i.val] with
    | .push k' f _ =>
        if hk : k' = k then
          if h0 : j.val = 0 then optToVal L c k (some (hk ▸ f ctrl.2))
          else stk k ⟨j.val - 1, by omega⟩
        else stk k j
    | .pop k' _ _ =>
        if k' = k then
          if h1 : j.val + 1 < H then stk k ⟨j.val + 1, h1⟩ else none
        else stk k j
    | _ => stk k j

private noncomputable def microStep (H : ℕ) (mc : MCfg L c H) : MCfg L c H where
  ctrl := ctrlStep L c H mc.ctrl (fun k => if h0 : 0 < H then mc.stk k ⟨0, h0⟩ else none)
  stk := stkStep L c H mc.ctrl mc.stk

private lemma microStep_halted (H : ℕ) (mc : MCfg L c H) (h : mc.ctrl.1 = none) :
    microStep L c H mc = mc := by
  cases mc with
  | mk ctrl stk =>
    cases ctrl with
    | mk pc v =>
      simp only at h; subst h
      simp only [microStep, ctrlStep]; congr 1

private lemma microStep_halted_iter (H k : ℕ) (mc : MCfg L c H) (h : mc.ctrl.1 = none) :
    (microStep L c H)^[k] mc = mc := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, microStep_halted L c H mc h, ih]

private def MatchStk (H : ℕ) (stk : ∀ k : c.tm.K, Fin H → Val L c k)
    (S : ∀ k : c.tm.K, List (c.tm.Γ k)) (rem : ℕ) : Prop :=
  ∀ k : c.tm.K,
    (S k).length + rem < H ∧
    (∀ a ∈ S k, a ∈ syms L c k) ∧
    (∀ j : Fin H, stk k j = optToVal L c k ((S k)[j.val]?))

private lemma matchStk_mono {H rem₁ rem₂ : ℕ} {stk S}
    (h : MatchStk L c H stk S rem₂) (hle : rem₁ ≤ rem₂) : MatchStk L c H stk S rem₁ := by
  intro k; obtain ⟨h1, h2, h3⟩ := h k; exact ⟨by omega, h2, h3⟩

private lemma matchStk_top {H rem : ℕ} {stk S} (h : MatchStk L c H stk S rem) (k : c.tm.K) :
    (if h0 : 0 < H then valToOpt L c k (stk k ⟨0, h0⟩) else none) = (S k).head? := by
  obtain ⟨hlen, hmem, hj⟩ := h k
  have h0 : 0 < H := by omega
  rw [dif_pos h0, hj ⟨0, h0⟩]
  cases hs : S k with
  | nil => rfl
  | cons a rest =>
    simp only [List.getElem?_cons_zero, List.head?_cons]
    exact valToOpt_optToVal L c (hmem a (by simp [hs]))

private lemma matchStk_push {H rem : ℕ} {stk S} (h : MatchStk L c H stk S (rem + 1))
    (k : c.tm.K) {a : c.tm.Γ k} (ha : a ∈ syms L c k) :
    MatchStk L c H
      (Function.update stk k (fun j => if j.val = 0 then optToVal L c k (some a) else stk k ⟨j.val - 1, by omega⟩))
      (Function.update S k (a :: S k)) rem := by
  intro k'
  obtain ⟨hlen, hmem, hj⟩ := h k'
  by_cases hk : k' = k
  · subst hk
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro b hb; simp only [Function.update_self, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ha
      · exact hmem b hb
    · intro j
      simp only [Function.update_self]
      rcases j with ⟨_ | j, hjlt⟩
      · simp
      · simp [hj ⟨j, by omega⟩]
  · simp only [Function.update_of_ne hk]
    exact ⟨by omega, hmem, hj⟩

private lemma matchStk_pop {H rem : ℕ} {stk S} (h : MatchStk L c H stk S (rem + 1)) (k : c.tm.K) :
    MatchStk L c H
      (Function.update stk k (fun j => if h1 : j.val + 1 < H then stk k ⟨j.val + 1, h1⟩ else none))
      (Function.update S k (S k).tail) rem := by
  intro k'
  obtain ⟨hlen, hmem, hj⟩ := h k'
  by_cases hk : k' = k
  · subst hk
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro b hb; simp only [Function.update_self] at hb
      exact hmem b (List.mem_of_mem_tail hb)
    · intro j
      simp only [Function.update_self]
      by_cases h1 : j.val + 1 < H
      · rw [dif_pos h1, hj ⟨j.val + 1, h1⟩]
        cases hs : S k' with
        | nil => simp
        | cons _ rest => simp
      · rw [dif_neg h1]
        have : (S k').tail.length ≤ j.val := by simp; omega
        rw [List.getElem?_eq_none this]; rfl
  · simp only [Function.update_of_ne hk]
    exact ⟨by omega, hmem, hj⟩

private lemma microStep_stmtAux (H : ℕ) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (hq : q ∈ allStmts L c) (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k))
    (stk : ∀ k, Fin H → Val L c k) (rem : ℕ)
    (hrem : stmtDepth L c q ≤ rem) (hm : MatchStk L c H stk S rem) :
    let r := TM2.stepAux q v S
    ∃ d : ℕ, d ≤ stmtDepth L c q ∧
      let mc' := (microStep L c H)^[d] ⟨(some (stmtIdxOf L c q hq), v), stk⟩
      mc'.ctrl = (r.l.map (fun l => stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)), r.var) ∧
      MatchStk L c H mc'.stk r.stk (rem - d) := by
  induction q generalizing v S stk rem with
  | halt =>
    refine ⟨1, le_rfl, ?_, ?_⟩
    · simp only [Function.iterate_one, microStep, ctrlStep_stmtIdxOf, ctrlStepStmt, TM2.stepAux, Option.map_none]
    · have hstk : stkStep L c H (some (stmtIdxOf L c .halt hq), v) stk = stk := by
        funext k j; simp [stkStep, getElem_stmtIdxOf]
      simp only [Function.iterate_one, microStep, hstk, TM2.stepAux]
      exact matchStk_mono L c hm (by omega)
  | goto f =>
    refine ⟨1, le_rfl, ?_, ?_⟩
    · simp only [Function.iterate_one, microStep, ctrlStep_stmtIdxOf, ctrlStepStmt, TM2.stepAux, Option.map_some]
    · have hstk : stkStep L c H (some (stmtIdxOf L c (.goto f) hq), v) stk = stk := by
        funext k j; simp [stkStep, getElem_stmtIdxOf]
      simp only [Function.iterate_one, microStep, hstk, TM2.stepAux]
      exact matchStk_mono L c hm (by omega)
  | load f q ih =>
    have hq' : q ∈ allStmts L c :=
      mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
    have hm1 : MatchStk L c H stk S (rem - 1) := matchStk_mono L c hm (by omega)
    obtain ⟨d, hd, hc, hms⟩ := ih hq' (f v) S stk (rem - 1) (by simp [stmtDepth] at hrem; omega) hm1
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.load f q) hq), v), stk⟩ =
        ⟨(some (stmtIdxOf L c q hq'), f v), stk⟩ := by
      refine congrArg₂ MCfg.mk ?_ (by funext k j; simp [stkStep, getElem_stmtIdxOf])
      simp only [ctrlStep_stmtIdxOf, ctrlStepStmt]
    rw [hstep]
    simpa [TM2.stepAux, Nat.sub_sub, Nat.add_comm] using And.intro hc hms
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f v with
    | true =>
      have hq' : q₁ ∈ allStmts L c :=
        mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
      have hm1 : MatchStk L c H stk S (rem - 1) := matchStk_mono L c hm (by omega)
      obtain ⟨d, hd, hc, hms⟩ := ih₁ hq' v S stk (rem - 1) (by simp [stmtDepth] at hrem; omega) hm1
      refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.branch f q₁ q₂) hq), v), stk⟩ =
          ⟨(some (stmtIdxOf L c q₁ hq'), v), stk⟩ := by
        refine congrArg₂ MCfg.mk ?_ (by funext k j; simp [stkStep, getElem_stmtIdxOf])
        simp only [ctrlStep_stmtIdxOf, ctrlStepStmt, hf, cond_true]
      rw [hstep]
      simpa [TM2.stepAux, hf, Nat.sub_sub, Nat.add_comm] using And.intro hc hms
    | false =>
      have hq' : q₂ ∈ allStmts L c :=
        mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
      have hm1 : MatchStk L c H stk S (rem - 1) := matchStk_mono L c hm (by omega)
      obtain ⟨d, hd, hc, hms⟩ := ih₂ hq' v S stk (rem - 1) (by simp [stmtDepth] at hrem; omega) hm1
      refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.branch f q₁ q₂) hq), v), stk⟩ =
          ⟨(some (stmtIdxOf L c q₂ hq'), v), stk⟩ := by
        refine congrArg₂ MCfg.mk ?_ (by funext k j; simp [stkStep, getElem_stmtIdxOf])
        simp only [ctrlStep_stmtIdxOf, ctrlStepStmt, hf, cond_false]
      rw [hstep]
      simpa [TM2.stepAux, hf, Nat.sub_sub, Nat.add_comm] using And.intro hc hms
  | peek k f q ih =>
    have hq' : q ∈ allStmts L c :=
      mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
    have hm1 : MatchStk L c H stk S (rem - 1) := matchStk_mono L c hm (by omega)
    obtain ⟨d, hd, hc, hms⟩ := ih hq' (f v (S k).head?) S stk (rem - 1)
      (by simp [stmtDepth] at hrem; omega) hm1
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have htop := matchStk_top L c hm k
    have htop' : (if 0 < H then valToOpt L c k (if h0 : 0 < H then stk k ⟨0, h0⟩ else none) else none) =
        (S k).head? := by by_cases h0 : 0 < H <;> simp [h0] at htop ⊢ <;> exact htop
    have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.peek k f q) hq), v), stk⟩ =
        ⟨(some (stmtIdxOf L c q hq'), f v (S k).head?), stk⟩ := by
      refine congrArg₂ MCfg.mk ?_ (by funext k' j; simp [stkStep, getElem_stmtIdxOf])
      simp only [ctrlStep_stmtIdxOf, ctrlStepStmt, htop']
    rw [hstep]
    simpa [TM2.stepAux, Nat.sub_sub, Nat.add_comm] using And.intro hc hms
  | push k f q ih =>
    have hq' : q ∈ allStmts L c :=
      mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
    have hrem1 : rem = (rem - 1) + 1 := by simp [stmtDepth] at hrem; omega
    have hm1 := matchStk_push L c (hrem1 ▸ hm) k (mem_syms_push L c hq v)
    let stk' := Function.update stk k (fun j =>
      if j.val = 0 then optToVal L c k (some (f v)) else stk k ⟨j.val - 1, by omega⟩)
    obtain ⟨d, hd, hc, hms⟩ := ih hq' v (Function.update S k (f v :: S k)) stk' (rem - 1)
      (by simp [stmtDepth] at hrem; omega) hm1
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.push k f q) hq), v), stk⟩ =
        ⟨(some (stmtIdxOf L c q hq'), v), stk'⟩ := by
      refine congrArg₂ MCfg.mk ?_ ?_
      · simp only [ctrlStep_stmtIdxOf, ctrlStepStmt]
      · funext k' j; simp only [stkStep, getElem_stmtIdxOf, stk']
        by_cases hk : k = k'
        · subst hk; simp
        · have hk' : k' ≠ k := Ne.symm hk; simp [hk, hk']
    rw [hstep]
    simpa [TM2.stepAux, Nat.sub_sub, Nat.add_comm] using And.intro hc hms
  | pop k f q ih =>
    have hq' : q ∈ allStmts L c :=
      mem_allStmts_of_sub L c (by simp [stmtSubs, self_mem_stmtSubs]) hq
    have hrem1 : rem = (rem - 1) + 1 := by simp [stmtDepth] at hrem; omega
    have hm1 := matchStk_pop L c (hrem1 ▸ hm) k
    let stk' := Function.update stk k (fun j =>
      if h1 : j.val + 1 < H then stk k ⟨j.val + 1, h1⟩ else none)
    obtain ⟨d, hd, hc, hms⟩ := ih hq' (f v (S k).head?) (Function.update S k (S k).tail) stk' (rem - 1)
      (by simp [stmtDepth] at hrem; omega) hm1
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have htop := matchStk_top L c hm k
    have htop' : (if 0 < H then valToOpt L c k (if h0 : 0 < H then stk k ⟨0, h0⟩ else none) else none) =
        (S k).head? := by by_cases h0 : 0 < H <;> simp [h0] at htop ⊢ <;> exact htop
    have hstep : microStep L c H ⟨(some (stmtIdxOf L c (.pop k f q) hq), v), stk⟩ =
        ⟨(some (stmtIdxOf L c q hq'), f v (S k).head?), stk'⟩ := by
      refine congrArg₂ MCfg.mk ?_ ?_
      · simp only [ctrlStep_stmtIdxOf, ctrlStepStmt, htop']
      · funext k' j; simp only [stkStep, getElem_stmtIdxOf, stk']
        by_cases hk : k = k'
        · subst hk; simp
        · have hk' : k' ≠ k := Ne.symm hk; simp [hk, hk']
    rw [hstep]
    simpa [TM2.stepAux, Nat.sub_sub, Nat.add_comm] using And.intro hc hms

private lemma microStep_run (H : ℕ) (steps : ℕ) (cfg₁ cfg₂ : c.tm.Cfg)
    (stk : ∀ k, Fin H → Val L c k) (rem : ℕ)
    (hrem : steps * maxDepth L c ≤ rem)
    (hm : MatchStk L c H stk cfg₁.stk rem)
    (hrun : (flip bind c.tm.step)^[steps] (some cfg₁) = some cfg₂) :
    ∃ d : ℕ, d ≤ steps * maxDepth L c ∧
      let mc' := (microStep L c H)^[d]
        ⟨(cfg₁.l.map (fun l => stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)), cfg₁.var), stk⟩
      mc'.ctrl = (cfg₂.l.map (fun l => stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)), cfg₂.var) ∧
      MatchStk L c H mc'.stk cfg₂.stk (rem - d) := by
  induction steps generalizing cfg₁ stk rem with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
    subst hrun
    exact ⟨0, Nat.zero_le _, rfl, by simpa using hm⟩
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at hrun
    rcases cfg₁ with ⟨_ | l, v, S⟩
    · have hnone : ∀ m, (flip bind c.tm.step)^[m] none = none := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      change (flip bind c.tm.step)^[steps] none = some cfg₂ at hrun
      rw [hnone] at hrun; cases hrun
    · simp only [flip, FinTM2.step] at hrun
      have hd_le := depth_le_maxDepth L c l
      have hrem' : steps * maxDepth L c + maxDepth L c ≤ rem := by
        simpa [Nat.succ_mul] using hrem
      obtain ⟨d₁, hd₁, hc₁, hm₁⟩ := microStep_stmtAux L c H (c.tm.m l) (mem_allStmts_m L c l)
        v S stk rem (by omega) hm
      let mc₁ := (microStep L c H)^[d₁]
        ⟨(some (stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)), v), stk⟩
      obtain ⟨d₂, hd₂, hc₂, hm₂⟩ := ih (TM2.stepAux (c.tm.m l) v S) mc₁.stk (rem - d₁)
        (by omega) hm₁ hrun
      refine ⟨d₁ + d₂, by simp only [Nat.succ_mul]; omega, ?_⟩
      have hcomp : (microStep L c H)^[d₁ + d₂]
          ⟨(some (stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)), v), stk⟩ =
          (microStep L c H)^[d₂] mc₁ := by
        dsimp only [mc₁]; rw [Nat.add_comm, Function.iterate_add_apply]
      simp only [Option.map_some]
      rw [hcomp]
      have hmc₁ : mc₁ = ⟨((TM2.stepAux (c.tm.m l) v S).l.map
          (fun l => stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)),
          (TM2.stepAux (c.tm.m l) v S).var), mc₁.stk⟩ := by
        have hmk : mc₁ = ⟨mc₁.ctrl, mc₁.stk⟩ := rfl
        rw [hmk]; exact congrArg (fun x => MCfg.mk x mc₁.stk) hc₁
      rw [hmc₁]
      simpa [Nat.sub_sub] using And.intro hc₂ hm₂

/- ### Initial configuration and one-hot circuit compilation -/

private noncomputable def initMCfg (H : ℕ) (x : List Bool) : MCfg L c H where
  ctrl := (some (stmtIdxOf L c (c.tm.m c.tm.main) (mem_allStmts_m L c _)), c.tm.initialState)
  stk k j :=
    if hk : k = c.tm.k₀ then
      if hlt : j.val < 3 * x.length then
        match j.val % 3 with
        | 0 => optToVal L c k (some (hk ▸ c.inputAlphabet.symm true))
        | 1 => optToVal L c k (some (hk ▸ c.inputAlphabet.symm (x[j.val / 3]'(by omega))))
        | _ => optToVal L c k (some (hk ▸ c.inputAlphabet.symm false))
      else none
    else none

private lemma bitEncode_getElem? (x : List Bool) (j : ℕ) :
    (bitEncode x)[j]? =
      if hlt : j < 3 * x.length then
        some (match j % 3 with
          | 0 => true
          | 1 => x[j / 3]'(by omega)
          | _ => false)
      else none := by
  induction x generalizing j with
  | nil => change ([] : List Bool)[j]? = _; simp
  | cons b xs ih =>
    have hcons : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    rw [hcons]
    match j with
    | 0 => simp
    | 1 => simp; omega
    | 2 => simp; omega
    | j + 3 =>
      simp only [List.getElem?_cons_succ, List.length_cons]
      rw [ih j]
      have hmod : (j + 3) % 3 = j % 3 := by omega
      have hdiv : (j + 3) / 3 = j / 3 + 1 := by omega
      split_ifs with h1 h2
      · simp only [hmod, hdiv, List.getElem_cons_succ]
      · omega
      · omega
      · rfl

private lemma bitEncode_list_len : ∀ x : List Bool, (bitEncode x).length = 3 * x.length
  | [] => rfl
  | b :: xs => by
      change (true :: b :: false :: bitEncode xs).length = 3 * (xs.length + 1)
      have ih := bitEncode_list_len xs; simp only [List.length_cons]; omega

private lemma initMCfg_matchStk {H rem : ℕ} (x : List Bool) (hH : 3 * x.length + rem < H) :
    MatchStk L c H (initMCfg L c H x).stk
      (initList c.tm ((bitEncode x).map c.inputAlphabet.symm)).stk rem := by
  intro k
  have hlen_be := bitEncode_list_len x
  by_cases hk : k = c.tm.k₀
  · subst hk
    have hstk0 : (initList c.tm ((bitEncode x).map c.inputAlphabet.symm)).stk c.tm.k₀ =
        (bitEncode x).map c.inputAlphabet.symm := by simp [initList]
    refine ⟨by rw [hstk0, List.length_map, hlen_be]; omega, ?_, ?_⟩
    · intro a ha; rw [hstk0, List.mem_map] at ha
      rcases ha with ⟨b, _, rfl⟩; exact mem_syms_in L c b
    · intro j
      rw [hstk0, List.getElem?_map, bitEncode_getElem?]
      simp only [initMCfg, ↓reduceDIte]
      split_ifs with hlt
      · match hm : j.val % 3 with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | m + 3 => omega
      · rfl
  · simp [initMCfg, initList, hk, optToVal]; omega

private structure StateWires (n H : ℕ) (gs : List Gate) (f : List Bool → MCfg L c H) where
  cFalse : Wire n gs (fun _ => false)
  cTrue : Wire n gs (fun _ => true)
  ctrlW : ∀ ctrl : Ctrl L c, Wire n gs (fun x => decide ((f x).ctrl = ctrl))
  stkW : ∀ (k : c.tm.K) (j : Fin H) (a : Val L c k),
    Wire n gs (fun x => decide ((f x).stk k j = a))

private noncomputable def weakenSW {n H : ℕ} {gs₁ gs₂ : List Gate} {f : List Bool → MCfg L c H}
    (hp : gs₁ <+: gs₂) (sw : StateWires L c n H gs₁ f) : StateWires L c n H gs₂ f where
  cFalse := sw.cFalse.weaken hp
  cTrue := sw.cTrue.weaken hp
  ctrlW ctrl := (sw.ctrlW ctrl).weaken hp
  stkW k j a := (sw.stkW k j a).weaken hp

private noncomputable def compileInit (n H : ℕ) (hn : 0 < n) :
    CRes n [] (n + 2) (fun gs => StateWires L c n H gs (initMCfg L c H)) := by
  have w0 : Wire n [] (fun x => x[0]?.getD false) :=
    ⟨0, by simp [hn], fun _ _ => rfl⟩
  let rF := emitGate (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ _ => false) w0 w0
  let rT := emitGate rF.valid (fun _ _ => true) (w0.weaken rF.pref) (w0.weaken rF.pref)
  let cF : Wire n rT.gs (fun _ => false) := rF.val.weaken rT.pref
  let cT : Wire n rT.gs (fun _ => true) := rT.val
  let rNot := emitTab (ι := Fin n) (B := 1)
    (spec := fun i x => !(x[i.val]?.getD false)) rT.valid
    (fun gs' _ hv' i =>
      let wi : Wire n gs' (fun x => x[i.val]?.getD false) :=
        ⟨i.val, by omega, fun x hx => by
          rw [evalWires_getElem?_of_lt _ _ (by omega)]⟩
      emitGate hv' (fun b _ => !b) wi wi)
  let cF' := cF.weaken rNot.pref
  let cT' := cT.weaken rNot.pref
  refine {
    gs := rNot.gs
    pref := List.nil_prefix
    valid := rNot.valid
    len_le := by
      have h1 := rF.len_le; have h2 := rT.len_le; have h3 := rNot.len_le
      simp only [List.length_nil, Fintype.card_fin, Nat.mul_one] at h1 h2 h3 ⊢; omega
    val := {
      cFalse := cF'
      cTrue := cT'
      ctrlW := fun ctrl =>
        if h : (some (stmtIdxOf L c (c.tm.m c.tm.main) (mem_allStmts_m L c _)), c.tm.initialState) = ctrl then
          ⟨cT'.idx, cT'.lt, fun x hx => by simpa [initMCfg, h] using cT'.eval x hx⟩
        else
          ⟨cF'.idx, cF'.lt, fun x hx => by simpa [initMCfg, h] using cF'.eval x hx⟩
      stkW := fun k j a =>
        if hk : k = c.tm.k₀ then
          if hlt : j.val < 3 * n then
            match hm : j.val % 3 with
            | 0 =>
              if ha : optToVal L c k (some (hk ▸ c.inputAlphabet.symm true)) = a then
                ⟨cT'.idx, cT'.lt, fun x hx => by
                  simpa [initMCfg, hk, hx, hlt, hm, ha] using cT'.eval x hx⟩
              else
                ⟨cF'.idx, cF'.lt, fun x hx => by
                  simpa [initMCfg, hk, hx, hlt, hm, ha] using cF'.eval x hx⟩
            | 1 =>
              let idx : Fin n := ⟨j.val / 3, by omega⟩
              if haT : optToVal L c k (some (hk ▸ c.inputAlphabet.symm true)) = a then
                ⟨idx.val, by omega, fun x hx => by
                  rw [evalWires_getElem?_of_lt _ _ (by omega)]
                  have hget : x[j.val / 3]?.getD false = x[j.val / 3]'(by omega) := by
                    simp [List.getElem?_eq_getElem (by omega : j.val / 3 < x.length)]
                  rw [hget]
                  simp only [initMCfg, hk, hx, hlt, hm, ↓reduceDIte]
                  subst hk; subst haT
                  simp only [optToVal_inj L c (mem_syms_in L c _) (mem_syms_in L c _)]
                  cases x[j.val / 3]'(by omega) <;> simp⟩
              else if haF : optToVal L c k (some (hk ▸ c.inputAlphabet.symm false)) = a then
                ⟨(rNot.val idx).idx, (rNot.val idx).lt, fun x hx => by
                  rw [(rNot.val idx).eval x hx]
                  have hget : x[j.val / 3]?.getD false = x[j.val / 3]'(by omega) := by
                    simp [List.getElem?_eq_getElem (by omega : j.val / 3 < x.length)]
                  rw [hget]
                  simp only [initMCfg, hk, hx, hlt, hm, ↓reduceDIte]
                  subst hk; subst haF
                  simp only [optToVal_inj L c (mem_syms_in L c _) (mem_syms_in L c _)]
                  cases x[j.val / 3]'(by omega) <;> simp⟩
              else
                ⟨cF'.idx, cF'.lt, fun x hx => by
                  rw [cF'.eval x hx]
                  simp only [initMCfg, hk, hx, hlt, hm, ↓reduceDIte]
                  cases hb : x[j.val / 3]'(by omega) <;> simp [haT, haF]⟩
            | 2 =>
              if ha : optToVal L c k (some (hk ▸ c.inputAlphabet.symm false)) = a then
                ⟨cT'.idx, cT'.lt, fun x hx => by
                  simpa [initMCfg, hk, hx, hlt, hm, ha] using cT'.eval x hx⟩
              else
                ⟨cF'.idx, cF'.lt, fun x hx => by
                  simpa [initMCfg, hk, hx, hlt, hm, ha] using cF'.eval x hx⟩
            | _ + 3 => absurd hm (by omega)
          else
            if ha : none = a then
              ⟨cT'.idx, cT'.lt, fun x hx => by
                simpa [initMCfg, hk, hx, hlt, ha] using cT'.eval x hx⟩
            else
              ⟨cF'.idx, cF'.lt, fun x hx => by
                simpa [initMCfg, hk, hx, hlt, ha] using cF'.eval x hx⟩
        else
          if ha : none = a then
            ⟨cT'.idx, cT'.lt, fun x hx => by simpa [initMCfg, hk, ha] using cT'.eval x hx⟩
          else
            ⟨cF'.idx, cF'.lt, fun x hx => by simpa [initMCfg, hk, ha] using cF'.eval x hx⟩
    }
  }

private noncomputable def maxValCard : ℕ :=
  Finset.univ.sup (fun k : c.tm.K => Fintype.card (Val L c k)) + 1

private noncomputable def stepCtrlBudget : ℕ :=
  Fintype.card (Ctrl L c) * (2 * maxValCard L c + 1)

private noncomputable def stepLayerBudget (H : ℕ) : ℕ :=
  Fintype.card (Ctrl L c) * stepCtrlBudget L c +
  Fintype.card c.tm.K * (3 * Fintype.card (Ctrl L c) + maxValCard L c * Fintype.card (Ctrl L c)) +
  Fintype.card c.tm.K * H * maxValCard L c * 6

private noncomputable def singleTop (k : c.tm.K) (a : Val L c k) : ∀ k', Val L c k' :=
  fun k' => if h : k = k' then h ▸ a else none

private lemma ctrlStep_eq_iff (H : ℕ) (h0 : 0 < H) (mc : MCfg L c H) (target : Ctrl L c) :
    (decide ((microStep L c H mc).ctrl = target)) =
      (Finset.univ : Finset (Ctrl L c)).toList.any (fun ctrl =>
        match ctrl.1 with
        | none => decide (mc.ctrl = ctrl) && decide (ctrl = target)
        | some i =>
          match (allStmts L c)[i.val] with
          | .peek k _ _ =>
              (Finset.univ : Finset (Val L c k)).toList.any (fun a =>
                decide (mc.ctrl = ctrl) && decide (mc.stk k ⟨0, h0⟩ = a) &&
                  decide (ctrlStep L c H ctrl (singleTop L c k a) = target))
          | .pop k _ _ =>
              (Finset.univ : Finset (Val L c k)).toList.any (fun a =>
                decide (mc.ctrl = ctrl) && decide (mc.stk k ⟨0, h0⟩ = a) &&
                  decide (ctrlStep L c H ctrl (singleTop L c k a) = target))
          | _ =>
              decide (mc.ctrl = ctrl) &&
                decide (ctrlStep L c H ctrl (fun _ => none) = target)) := by
  have hctrl_indep : ∀ (ctrl : Ctrl L c) (top₁ top₂ : ∀ k, Val L c k),
      (∀ k, (match ctrl.1 with
        | some i => match (allStmts L c)[i.val] with | .peek k' _ _ | .pop k' _ _ => k' = k | _ => False
        | none => False) → top₁ k = top₂ k) →
      ctrlStep L c H ctrl top₁ = ctrlStep L c H ctrl top₂ := by
    intro ctrl top₁ top₂ h
    rcases ctrl with ⟨_ | i, v⟩
    · rfl
    · simp only [ctrlStep]
      have haux : ∀ q (hq : q ∈ allStmts L c), q = (allStmts L c)[i.val] →
          ctrlStepStmt L c H v top₁ q hq = ctrlStepStmt L c H v top₂ q hq := by
        intro q hq heq; cases q with
        | peek k _ _ | pop k _ _ => simp only [ctrlStepStmt]; rw [h k (by simp [← heq])]
        | halt | goto _ | load _ _ | branch _ _ _ | push _ _ _ => rfl
      exact haux _ _ rfl
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · intro heq
    refine ⟨mc.ctrl, ?_⟩
    rcases hpc : mc.ctrl.1 with _ | i
    · simp [microStep, ctrlStep, hpc] at heq; simp [heq]
    · dsimp only
      split
      · rename_i k _ _ hst
        simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨mc.stk k ⟨0, h0⟩, by simp, ?_⟩
        rw [← heq]; simp only [microStep]
        apply hctrl_indep; intro k' hk'
        simp only [hpc, hst] at hk'; subst hk'; simp [singleTop, h0]
      · rename_i k _ _ hst
        simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨mc.stk k ⟨0, h0⟩, by simp, ?_⟩
        rw [← heq]; simp only [microStep]
        apply hctrl_indep; intro k' hk'
        simp only [hpc, hst] at hk'; subst hk'; simp [singleTop, h0]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
        rw [← heq]; simp only [microStep]
        apply hctrl_indep; intro k' hk'
        simp only [hpc] at hk'
  · rintro ⟨ctrl, hc⟩
    rcases hpc : ctrl.1 with _ | i
    · simp only [hpc, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨h1, rfl⟩
      rw [← h1]; simp [microStep, ctrlStep, h1, hpc]
    · simp only [hpc] at hc
      split at hc
      · rename_i k _ _ hst
        simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨a, ⟨h1, h2⟩, h3⟩
        rw [← h3]; simp only [microStep, h1]
        apply hctrl_indep; intro k' hk'
        simp only [hpc, hst] at hk'; subst hk'; simp [singleTop, h0, h2]
      · rename_i k _ _ hst
        simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨a, ⟨h1, h2⟩, h3⟩
        rw [← h3]; simp only [microStep, h1]
        apply hctrl_indep; intro k' hk'
        simp only [hpc, hst] at hk'; subst hk'; simp [singleTop, h0, h2]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨h1, h2⟩
        rw [← h2]; simp only [microStep, h1]
        apply hctrl_indep; intro k' hk'
        simp only [hpc] at hk'

private lemma stkStep_eq_iff (H : ℕ) (mc : MCfg L c H) (k : c.tm.K) (j : Fin H) (a : Val L c k) :
    decide ((microStep L c H mc).stk k j = a) =
      ((if j.val = 0 then isPushValK L c k a mc.ctrl
        else isPushK L c k mc.ctrl && decide (mc.stk k ⟨j.val - 1, by omega⟩ = a)) ||
       ((!isPushK L c k mc.ctrl && !isPopK L c k mc.ctrl) && decide (mc.stk k j = a)) ||
       (isPopK L c k mc.ctrl &&
        if h1 : j.val + 1 < H then decide (mc.stk k ⟨j.val + 1, h1⟩ = a) else decide (none = a))) := by
  rcases mc with ⟨⟨_ | i, v⟩, stk⟩
  · simp [microStep, stkStep, isPushK, isPopK, isPushValK]
  · simp only [microStep, stkStep, isPushK, isPopK, isPushValK]
    cases hst : (allStmts L c)[i.val] with
    | push k' f q =>
      by_cases hk : k' = k
      · subst hk; by_cases h0 : j.val = 0 <;> simp [h0]
      · simp [hk]
    | pop k' f q =>
      by_cases hk : k' = k
      · subst hk; by_cases h1 : j.val + 1 < H <;> simp [h1]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

private noncomputable def compileCtrlPeekPop (n H : ℕ) (h0 : 0 < H) {gs₂ : List Gate}
    (hv₂ : ValidGates n gs₂) {f : List Bool → MCfg L c H}
    (sw₂ : StateWires L c n H gs₂ f) (ctrl target : Ctrl L c) (k : c.tm.K) :
    CRes n gs₂ (2 * maxValCard L c) (fun gs => Wire n gs (fun x =>
      (Finset.univ : Finset (Val L c k)).toList.any (fun a =>
        decide ((f x).ctrl = ctrl) && decide ((f x).stk k ⟨0, h0⟩ = a) &&
          decide (ctrlStep L c H ctrl (singleTop L c k a) = target)))) := by
  let rTerms := emitTab (ι := Val L c k) (B := 1)
    (spec := fun a x =>
      decide ((f x).ctrl = ctrl) && decide ((f x).stk k ⟨0, h0⟩ = a) &&
        decide (ctrlStep L c H ctrl (singleTop L c k a) = target)) hv₂
    (fun gs₃ hp₃ hv₃ a =>
      let sw₃ := weakenSW L c hp₃ sw₂
      if h : ctrlStep L c H ctrl (singleTop L c k a) = target then
        let rg := emitGate hv₃ and (sw₃.ctrlW ctrl) (sw₃.stkW k ⟨0, h0⟩ a)
        { gs := rg.gs, pref := rg.pref, valid := rg.valid, len_le := rg.len_le
          val := ⟨rg.val.idx, rg.val.lt, fun x hx => by simpa [h] using rg.val.eval x hx⟩ }
      else
        { gs := gs₃, pref := List.prefix_refl _, valid := hv₃, len_le := by omega
          val := ⟨sw₃.cFalse.idx, sw₃.cFalse.lt, fun x hx => by simpa [h] using sw₃.cFalse.eval x hx⟩ })
  let items := (Finset.univ : Finset (Val L c k)).toList.map
    (fun a => (⟨_, rTerms.val a⟩ : Σ f, Wire n rTerms.gs f))
  let rOr := emitOrList rTerms.valid (sw₂.cFalse.weaken rTerms.pref) items
  have hcard : Fintype.card (Val L c k) < maxValCard L c := by
    have := Finset.le_sup (f := fun k : c.tm.K => Fintype.card (Val L c k)) (Finset.mem_univ k)
    dsimp [maxValCard]; omega
  refine {
    gs := rOr.gs, pref := rTerms.pref.trans rOr.pref, valid := rOr.valid
    len_le := by
      have h1 := rTerms.len_le; have h2 := rOr.len_le
      have hlen : items.length = Fintype.card (Val L c k) := by simp [items]
      omega
    val := ⟨rOr.val.idx, rOr.val.lt, fun x hx => by
      rw [rOr.val.eval x hx]; simp [items, List.any_map, Function.comp_def]⟩
  }

private noncomputable def compileCtrlStep (n H : ℕ) (h0 : 0 < H) {gs₀ : List Gate}
    (hv₀ : ValidGates n gs₀) {f : List Bool → MCfg L c H}
    (sw : StateWires L c n H gs₀ f) :
    CRes n gs₀ (Fintype.card (Ctrl L c) * stepCtrlBudget L c)
      (fun gs => ∀ target : Ctrl L c, Wire n gs (fun x => decide ((microStep L c H (f x)).ctrl = target))) :=
  emitTab (ι := Ctrl L c) (B := stepCtrlBudget L c) hv₀ fun gs₁ hp₁ hv₁ target => by
    let sw₁ := weakenSW L c hp₁ sw
    let rEach := emitTab (ι := Ctrl L c) (B := 2 * maxValCard L c)
      (spec := fun ctrl x =>
        match ctrl.1 with
        | none => decide ((f x).ctrl = ctrl) && decide (ctrl = target)
        | some i =>
          match (allStmts L c)[i.val] with
          | .peek k _ _ =>
              (Finset.univ : Finset (Val L c k)).toList.any (fun a =>
                decide ((f x).ctrl = ctrl) && decide ((f x).stk k ⟨0, h0⟩ = a) &&
                  decide (ctrlStep L c H ctrl (singleTop L c k a) = target))
          | .pop k _ _ =>
              (Finset.univ : Finset (Val L c k)).toList.any (fun a =>
                decide ((f x).ctrl = ctrl) && decide ((f x).stk k ⟨0, h0⟩ = a) &&
                  decide (ctrlStep L c H ctrl (singleTop L c k a) = target))
          | _ =>
              decide ((f x).ctrl = ctrl) &&
                decide (ctrlStep L c H ctrl (fun _ => none) = target)) hv₁
      (fun gs₂ hp₂ hv₂ ctrl => by
        let sw₂ := weakenSW L c hp₂ sw₁
        rcases hpc : ctrl.1 with _ | i
        · exact {
            gs := gs₂, pref := List.prefix_refl _, valid := hv₂, len_le := by omega
            val := if h : ctrl = target then
              ⟨(sw₂.ctrlW ctrl).idx, (sw₂.ctrlW ctrl).lt, fun x hx => by
                simpa [hpc, h] using (sw₂.ctrlW ctrl).eval x hx⟩
            else
              ⟨sw₂.cFalse.idx, sw₂.cFalse.lt, fun x hx => by
                simpa [hpc, h] using sw₂.cFalse.eval x hx⟩
          }
        · dsimp only
          cases hst : (allStmts L c)[i.val] with
          | peek k _ _ => exact compileCtrlPeekPop L c n H h0 hv₂ sw₂ ctrl target k
          | pop k _ _ => exact compileCtrlPeekPop L c n H h0 hv₂ sw₂ ctrl target k
          | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
            exact {
              gs := gs₂, pref := List.prefix_refl _, valid := hv₂, len_le := by omega
              val := if h : ctrlStep L c H ctrl (fun _ => none) = target then
                ⟨(sw₂.ctrlW ctrl).idx, (sw₂.ctrlW ctrl).lt, fun x hx => by
                  simpa [h] using (sw₂.ctrlW ctrl).eval x hx⟩
              else
                ⟨sw₂.cFalse.idx, sw₂.cFalse.lt, fun x hx => by
                  simpa [h] using sw₂.cFalse.eval x hx⟩
            })
    let items := (Finset.univ : Finset (Ctrl L c)).toList.map
      (fun ctrl => (⟨_, rEach.val ctrl⟩ : Σ f, Wire n rEach.gs f))
    let rOr := emitOrList rEach.valid (sw₁.cFalse.weaken rEach.pref) items
    exact {
      gs := rOr.gs, pref := rEach.pref.trans rOr.pref, valid := rOr.valid
      len_le := by
        have h1 := rEach.len_le; have h2 := rOr.len_le
        have hlen : items.length = Fintype.card (Ctrl L c) := by simp [items]
        dsimp [stepCtrlBudget]
        have : Fintype.card (Ctrl L c) * (2 * maxValCard L c + 1) =
            Fintype.card (Ctrl L c) * (2 * maxValCard L c) + Fintype.card (Ctrl L c) := by ring
        omega
      val := ⟨rOr.val.idx, rOr.val.lt, fun x hx => by
        rw [rOr.val.eval x hx, ctrlStep_eq_iff L c H h0 (f x) target]
        simp [items, List.any_map, Function.comp_def]⟩
    }

private noncomputable def compileFlagTab {ι : Type} [Fintype ι] (n H : ℕ) {gs₀ : List Gate}
    (hv₀ : ValidGates n gs₀) {f : List Bool → MCfg L c H}
    (sw : StateWires L c n H gs₀ f) (pred : ι → Ctrl L c → Bool) :
    CRes n gs₀ (Fintype.card ι * Fintype.card (Ctrl L c))
      (fun gs => ∀ i : ι, Wire n gs (fun x => pred i (f x).ctrl)) :=
  emitTab (ι := ι) (B := Fintype.card (Ctrl L c)) hv₀ fun gs₁ hp₁ hv₁ i => by
    let sw₁ := weakenSW L c hp₁ sw
    let fl := (Finset.univ : Finset (Ctrl L c)).toList.filter (pred i)
    let items := fl.map (fun ctrl => (⟨_, sw₁.ctrlW ctrl⟩ : Σ f, Wire n gs₁ f))
    let rOr := emitOrList hv₁ sw₁.cFalse items
    have hfl : items.length ≤ Fintype.card (Ctrl L c) := by
      simpa [items, fl] using List.length_filter_le (pred i) (Finset.univ : Finset (Ctrl L c)).toList
    exact {
      gs := rOr.gs, pref := rOr.pref, valid := rOr.valid, len_le := by have := rOr.len_le; omega
      val := ⟨rOr.val.idx, rOr.val.lt, fun x hx => by
        rw [rOr.val.eval x hx]
        apply Bool.eq_iff_iff.mpr
        simp only [items, fl, List.any_map, Function.comp_def, List.any_eq_true, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨ctrl, hp, he⟩ => he ▸ hp, fun hp => ⟨(f x).ctrl, hp, rfl⟩⟩⟩
    }

private noncomputable def compileStkCell (n H : ℕ) {gs₁ : List Gate} (hv₁ : ValidGates n gs₁)
    {f : List Bool → MCfg L c H} (sw₁ : StateWires L c n H gs₁ f) (k : c.tm.K) (j : Fin H) (a : Val L c k)
    (wPush : Wire n gs₁ (fun x => isPushK L c k (f x).ctrl))
    (wPop : Wire n gs₁ (fun x => isPopK L c k (f x).ctrl))
    (wStay : Wire n gs₁ (fun x => !isPushK L c k (f x).ctrl && !isPopK L c k (f x).ctrl))
    (wPushV : Wire n gs₁ (fun x => isPushValK L c k a (f x).ctrl)) :
    CRes n gs₁ 6 (fun gs => Wire n gs (fun x => decide ((microStep L c H (f x)).stk k j = a))) := by
  let r1 : CRes n gs₁ 1 (fun gs' => Wire n gs' (fun x =>
      if j.val = 0 then isPushValK L c k a (f x).ctrl
      else isPushK L c k (f x).ctrl && decide ((f x).stk k ⟨j.val - 1, by omega⟩ = a))) :=
    if hj0 : j.val = 0 then
      { gs := gs₁, pref := List.prefix_refl _, valid := hv₁, len_le := by omega
        val := ⟨wPushV.idx, wPushV.lt, fun x hx => by simpa [hj0] using wPushV.eval x hx⟩ }
    else
      let rg := emitGate hv₁ and wPush (sw₁.stkW k ⟨j.val - 1, by omega⟩ a)
      { gs := rg.gs, pref := rg.pref, valid := rg.valid, len_le := rg.len_le
        val := ⟨rg.val.idx, rg.val.lt, fun x hx => by simpa [hj0] using rg.val.eval x hx⟩ }
  let r2 := emitGate r1.valid and (wStay.weaken r1.pref) ((sw₁.stkW k j a).weaken r1.pref)
  let wPopSrc : Wire n r2.gs (fun x =>
      if h1 : j.val + 1 < H then decide ((f x).stk k ⟨j.val + 1, h1⟩ = a)
      else decide (none = a)) :=
    if h1 : j.val + 1 < H then
      let w := (sw₁.stkW k ⟨j.val + 1, h1⟩ a).weaken (r1.pref.trans r2.pref)
      ⟨w.idx, w.lt, fun x hx => by simpa [h1] using w.eval x hx⟩
    else if ha : none = a then
      let w := sw₁.cTrue.weaken (r1.pref.trans r2.pref)
      ⟨w.idx, w.lt, fun x hx => by simpa [h1, ha] using w.eval x hx⟩
    else
      let w := sw₁.cFalse.weaken (r1.pref.trans r2.pref)
      ⟨w.idx, w.lt, fun x hx => by simpa [h1, ha] using w.eval x hx⟩
  let r3 := emitGate r2.valid and (wPop.weaken (r1.pref.trans r2.pref)) wPopSrc
  let r4 := emitGate r3.valid or (r1.val.weaken (r2.pref.trans r3.pref)) (r2.val.weaken r3.pref)
  let r5 := emitGate r4.valid or r4.val (r3.val.weaken r4.pref)
  exact {
    gs := r5.gs
    pref := r1.pref.trans (r2.pref.trans (r3.pref.trans (r4.pref.trans r5.pref)))
    valid := r5.valid
    len_le := by
      have := r1.len_le; have := r2.len_le; have := r3.len_le
      have := r4.len_le; have := r5.len_le; omega
    val := ⟨r5.val.idx, r5.val.lt, fun x hx => by
      rw [r5.val.eval x hx, stkStep_eq_iff L c H (f x) k j a]⟩
  }

private noncomputable def compileStep (n H : ℕ) (h0 : 0 < H) {gs₀ : List Gate}
    (hv₀ : ValidGates n gs₀) {f : List Bool → MCfg L c H}
    (sw : StateWires L c n H gs₀ f) :
    CRes n gs₀ (stepLayerBudget L c H) (fun gs => StateWires L c n H gs (fun x => microStep L c H (f x))) := by
  let rCtrl := compileCtrlStep L c n H h0 hv₀ sw
  let swA := weakenSW L c rCtrl.pref sw
  let rPush := compileFlagTab L c n H rCtrl.valid swA (fun k ctrl => isPushK L c k ctrl)
  let swB := weakenSW L c rPush.pref swA
  let rPop := compileFlagTab L c n H rPush.valid swB (fun k ctrl => isPopK L c k ctrl)
  let swC := weakenSW L c rPop.pref swB
  let rStay := compileFlagTab L c n H rPop.valid swC (fun k ctrl => !isPushK L c k ctrl && !isPopK L c k ctrl)
  let swD := weakenSW L c rStay.pref swC
  let rPushVal := compileFlagTab L c (ι := Σ k : c.tm.K, Val L c k) n H rStay.valid swD
    (fun p ctrl => isPushValK L c p.1 p.2 ctrl)
  let swE := weakenSW L c rPushVal.pref swD
  let pPush : rPush.gs <+: rPushVal.gs := rPop.pref.trans (rStay.pref.trans rPushVal.pref)
  let pPop : rPop.gs <+: rPushVal.gs := rStay.pref.trans rPushVal.pref
  let pStay : rStay.gs <+: rPushVal.gs := rPushVal.pref
  let rStk := emitTab (ι := Σ k : c.tm.K, Fin H × Val L c k) (B := 6)
    (spec := fun p x => decide ((microStep L c H (f x)).stk p.1 p.2.1 = p.2.2)) rPushVal.valid
    (fun gs₁ hp₁ hv₁ ⟨k, j, a⟩ =>
      compileStkCell L c n H hv₁ (weakenSW L c hp₁ swE) k j a
        ((rPush.val k).weaken (pPush.trans hp₁))
        ((rPop.val k).weaken (pPop.trans hp₁))
        ((rStay.val k).weaken (pStay.trans hp₁))
        ((rPushVal.val ⟨k, a⟩).weaken hp₁))
  have hcardPV : Fintype.card (Σ k : c.tm.K, Val L c k) ≤ Fintype.card c.tm.K * maxValCard L c := by
    rw [Fintype.card_sigma]
    calc ∑ k : c.tm.K, Fintype.card (Val L c k)
      ≤ ∑ _k : c.tm.K, maxValCard L c := Finset.sum_le_sum fun k _ => by
          have := Finset.le_sup (f := fun k : c.tm.K => Fintype.card (Val L c k)) (Finset.mem_univ k)
          dsimp [maxValCard]; omega
      _ = Fintype.card c.tm.K * maxValCard L c := by simp
  have hcardStk : Fintype.card (Σ k : c.tm.K, Fin H × Val L c k) ≤
      Fintype.card c.tm.K * H * maxValCard L c := by
    rw [Fintype.card_sigma]
    calc ∑ k : c.tm.K, Fintype.card (Fin H × Val L c k)
      ≤ ∑ _k : c.tm.K, H * maxValCard L c := Finset.sum_le_sum fun k _ => by
          rw [Fintype.card_prod, Fintype.card_fin]
          apply Nat.mul_le_mul_left
          have := Finset.le_sup (f := fun k : c.tm.K => Fintype.card (Val L c k)) (Finset.mem_univ k)
          dsimp [maxValCard]; omega
      _ = Fintype.card c.tm.K * H * maxValCard L c := by simp [Nat.mul_assoc]
  let pAll : rCtrl.gs <+: rStk.gs :=
    rPush.pref.trans (rPop.pref.trans (rStay.pref.trans (rPushVal.pref.trans rStk.pref)))
  refine {
    gs := rStk.gs
    pref := rCtrl.pref.trans pAll
    valid := rStk.valid
    len_le := by
      have h1 := rCtrl.len_le; have h2 := rPush.len_le; have h3 := rPop.len_le
      have h4 := rStay.len_le; have h5 := rPushVal.len_le; have h6 := rStk.len_le
      dsimp [stepLayerBudget]
      have hmul5 : Fintype.card (Σ k : c.tm.K, Val L c k) * Fintype.card (Ctrl L c) ≤
          Fintype.card c.tm.K * maxValCard L c * Fintype.card (Ctrl L c) :=
        Nat.mul_le_mul_right _ hcardPV
      have hmul6 : Fintype.card (Σ k : c.tm.K, Fin H × Val L c k) * 6 ≤
          Fintype.card c.tm.K * H * maxValCard L c * 6 :=
        Nat.mul_le_mul_right _ hcardStk
      have h34 : Fintype.card c.tm.K * (3 * Fintype.card (Ctrl L c) + maxValCard L c * Fintype.card (Ctrl L c)) =
          Fintype.card c.tm.K * Fintype.card (Ctrl L c) +
          Fintype.card c.tm.K * Fintype.card (Ctrl L c) +
          Fintype.card c.tm.K * Fintype.card (Ctrl L c) +
          Fintype.card c.tm.K * maxValCard L c * Fintype.card (Ctrl L c) := by ring
      omega
    val := {
      cFalse := swE.cFalse.weaken rStk.pref
      cTrue := swE.cTrue.weaken rStk.pref
      ctrlW := fun ctrl => (rCtrl.val ctrl).weaken pAll
      stkW := fun k j a => rStk.val ⟨k, j, a⟩
    }
  }

private noncomputable def compileIter (n H : ℕ) (h0 : 0 < H) :
    (t : ℕ) → {gs₀ : List Gate} → ValidGates n gs₀ →
    {f : List Bool → MCfg L c H} → StateWires L c n H gs₀ f →
    CRes n gs₀ (t * stepLayerBudget L c H)
      (fun gs => StateWires L c n H gs (fun x => (microStep L c H)^[t] (f x)))
  | 0, gs₀, hv₀, _, sw => {
      gs := gs₀, pref := List.prefix_refl _, valid := hv₀, len_le := by simp
      val := sw
    }
  | t + 1, gs₀, hv₀, _, sw => by
    let r1 := compileStep L c n H h0 hv₀ sw
    let r2 := compileIter n H h0 t r1.valid r1.val
    refine {
      gs := r2.gs, pref := r1.pref.trans r2.pref, valid := r2.valid
      len_le := by
        have := r1.len_le; have := r2.len_le
        simp only [Nat.add_mul, Nat.one_mul]; omega
      val := {
        cFalse := r2.val.cFalse
        cTrue := r2.val.cTrue
        ctrlW := fun ctrl => ⟨(r2.val.ctrlW ctrl).idx, (r2.val.ctrlW ctrl).lt, fun x hx => by
          rw [(r2.val.ctrlW ctrl).eval x hx, Function.iterate_succ_apply]⟩
        stkW := fun k j a => ⟨(r2.val.stkW k j a).idx, (r2.val.stkW k j a).lt, fun x hx => by
          rw [(r2.val.stkW k j a).eval x hx, Function.iterate_succ_apply]⟩
      }
    }

private lemma poly_le_const_pow (q : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, q.eval (3 * n) ≤ C * (n + 1) ^ d := by
  refine ⟨(q.eval 1 + 1) * 3 ^ q.natDegree, q.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (3 * n) ^ i
    ≤ ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (3 * (n + 1)) ^ q.natDegree := by
        apply Finset.sum_le_sum; intro i hi
        apply Nat.mul_le_mul_left
        calc (3 * n) ^ i ≤ (3 * (n + 1)) ^ i := Nat.pow_le_pow_left (by omega) i
          _ ≤ (3 * (n + 1)) ^ q.natDegree :=
              Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
    _ = (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) * (3 * (n + 1)) ^ q.natDegree := by
        rw [Finset.sum_mul]
    _ = q.eval 1 * (3 ^ q.natDegree * (n + 1) ^ q.natDegree) := by
        rw [Polynomial.eval_eq_sum_range, mul_pow]; simp
    _ ≤ (q.eval 1 + 1) * 3 ^ q.natDegree * (n + 1) ^ q.natDegree := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem simulate_P (c : TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
    (bitEncode : Bool → List Bool) L) :
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ circ : List Gate × ℕ,
        (circ.2 < n + circ.1.length ∧ ValidGates n circ.1) ∧
        circ.1.length ≤ A * (n + 1) ^ d ∧
        ∀ x : List Bool, x.length = n → (evalWires circ.1 x)[circ.2]?.getD false = L x := by
  obtain ⟨Ct, dt, hCt⟩ := poly_le_const_pow c.time
  let D := maxDepth L c
  let K1 := Fintype.card (Ctrl L c) * stepCtrlBudget L c +
    Fintype.card c.tm.K * (3 * Fintype.card (Ctrl L c) + maxValCard L c * Fintype.card (Ctrl L c))
  let K2 := Fintype.card c.tm.K * maxValCard L c * 6
  let d := 2 * (dt + 1)
  let A := 3 + (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D))
  refine ⟨A, d, fun n hn => ?_⟩
  let T := c.time.eval (3 * n)
  let Tm := T * D
  let H := 3 * n + Tm + 2
  have hH0 : 0 < H := by omega
  let rInit := compileInit L c n H hn
  let rRun := compileIter L c n H hH0 Tm rInit.valid rInit.val
  let outWire := rRun.val.stkW c.tm.k₁ ⟨0, hH0⟩ (optToVal L c c.tm.k₁ (some (c.outputAlphabet.symm true)))
  refine ⟨(rRun.gs, outWire.idx), ⟨outWire.lt, rRun.valid⟩, ?_, ?_⟩
  · have hT : T ≤ (Ct + 1) * (n + 1) ^ (dt + 1) := by
      calc T ≤ Ct * (n + 1) ^ dt := hCt n
        _ ≤ (Ct + 1) * (n + 1) ^ dt := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (Ct + 1) * (n + 1) ^ (dt + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have hTm : Tm ≤ (Ct + 1) * D * (n + 1) ^ (dt + 1) := by
      dsimp [Tm]; calc T * D ≤ ((Ct + 1) * (n + 1) ^ (dt + 1)) * D := Nat.mul_le_mul_right _ hT
        _ = (Ct + 1) * D * (n + 1) ^ (dt + 1) := by ring
    have h1pow : 1 ≤ (n + 1) ^ (dt + 1) := Nat.one_le_pow _ _ (by omega)
    have hn1 : n + 1 ≤ (n + 1) ^ (dt + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (dt + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hHle : H ≤ (5 + (Ct + 1) * D) * (n + 1) ^ (dt + 1) := by
      dsimp [H]
      have : (5 + (Ct + 1) * D) * (n + 1) ^ (dt + 1) =
          5 * (n + 1) ^ (dt + 1) + (Ct + 1) * D * (n + 1) ^ (dt + 1) := by ring
      omega
    have hB : stepLayerBudget L c H ≤ (K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ (dt + 1) := by
      have hBdef : stepLayerBudget L c H = K1 + K2 * H := by
        dsimp [stepLayerBudget, K1, K2]; ring
      rw [hBdef]
      calc K1 + K2 * H ≤ K1 * (n + 1) ^ (dt + 1) + K2 * ((5 + (Ct + 1) * D) * (n + 1) ^ (dt + 1)) := by
            apply Nat.add_le_add
            · exact Nat.le_mul_of_pos_right _ (by omega)
            · exact Nat.mul_le_mul_left _ hHle
        _ = (K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ (dt + 1) := by ring
    have hpow2 : (n + 1) ^ (dt + 1) * (n + 1) ^ (dt + 1) = (n + 1) ^ d := by
      dsimp [d]; rw [← pow_add]; congr 1; omega
    have hlen1 := rInit.len_le
    have hlen2 := rRun.len_le
    simp only [List.length_nil, zero_add] at hlen1
    have hmul : Tm * stepLayerBudget L c H ≤
        (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ d := by
      calc Tm * stepLayerBudget L c H
        ≤ ((Ct + 1) * D * (n + 1) ^ (dt + 1)) *
            ((K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ (dt + 1)) :=
            Nat.mul_le_mul hTm hB
        _ = (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D)) *
            ((n + 1) ^ (dt + 1) * (n + 1) ^ (dt + 1)) := by ring
        _ = (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ d := by rw [hpow2]
    have hpow_ge : n + 2 ≤ 3 * (n + 1) ^ d := by
      have : n + 1 ≤ (n + 1) ^ d := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    dsimp [A]
    have hA : (3 + (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D))) * (n + 1) ^ d =
        3 * (n + 1) ^ d + (Ct + 1) * D * (K1 + K2 * (5 + (Ct + 1) * D)) * (n + 1) ^ d := by ring
    omega
  · intro x hx
    rw [outWire.eval x hx]
    have hout := c.outputsFun x
    have hlen_be : (bitEncode x).length = 3 * n := by rw [← hx]; exact bitEncode_list_len x
    have hsteps_le : hout.steps ≤ T :=
      hout.steps_le_m.trans (le_of_eq (congrArg (fun k => c.time.eval k) hlen_be))
    have hinitM := initMCfg_matchStk L c (H := H) (rem := Tm) x (by dsimp [H]; omega)
    obtain ⟨m, hm_le, hctrl, hms⟩ := microStep_run L c H hout.steps
      (initList c.tm ((bitEncode x).map c.inputAlphabet.symm))
      (haltList c.tm (([L x]).map c.outputAlphabet.symm))
      (initMCfg L c H x).stk Tm (Nat.mul_le_mul_right D hsteps_le) hinitM hout.evals_in_steps
    have hEqInit : (⟨((initList c.tm ((bitEncode x).map c.inputAlphabet.symm)).l.map
        (fun l => stmtIdxOf L c (c.tm.m l) (mem_allStmts_m L c l)),
        (initList c.tm ((bitEncode x).map c.inputAlphabet.symm)).var),
        (initMCfg L c H x).stk⟩ : MCfg L c H) = initMCfg L c H x := rfl
    rw [hEqInit] at hctrl hms
    have hTm_ge : m ≤ Tm := hm_le.trans (Nat.mul_le_mul_right D hsteps_le)
    have hsplit : (microStep L c H)^[Tm] (initMCfg L c H x) =
        (microStep L c H)^[Tm - m] ((microStep L c H)^[m] (initMCfg L c H x)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hTm_ge]
    rw [hsplit, microStep_halted_iter L c H (Tm - m) _ (by simpa [haltList] using congrArg Prod.fst hctrl)]
    obtain ⟨_, _, hj⟩ := hms c.tm.k₁
    rw [hj ⟨0, hH0⟩]
    have htop : ((haltList c.tm (([L x]).map c.outputAlphabet.symm)).stk c.tm.k₁)[0]? =
        some (c.outputAlphabet.symm (L x)) := by
      simp [haltList]
    rw [htop]
    simp only [optToVal_inj L c (mem_syms_out L c (L x)) (mem_syms_out L c true)]
    cases L x <;> simp

end Sim

end OMA.DirectPPoly

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3.H1 := by
  intro L ⟨c⟩
  exact OMA.DirectPPoly.simulate_P L c
