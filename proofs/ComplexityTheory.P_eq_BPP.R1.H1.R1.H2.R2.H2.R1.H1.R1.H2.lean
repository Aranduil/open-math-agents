import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H1_R1

-- Credit: @damred
-- Credit: @DothWalrus
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-p-vs-np.R8.H2.lean
/- The composition and finite-state transduction results up to
   transducerComputable are adapted from the above proof. The pair decoder
   and the polynomial conversion below specialize them to bitEncode. -/

open Turing Computability StateTransition Function

namespace PairedTape

/-! ### Generic facts about iterating a step function -/

/-- If `emb` commutes with one step, it commutes with any number of steps. -/
theorem iterate_map {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a, g (emb a) = (f a).map emb) (n : ℕ) (o : Option α) :
    (flip bind g)^[n] (o.map emb) = ((flip bind f)^[n] o).map emb := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    have : flip bind g (o.map emb) = (flip bind f o).map emb := by
      cases o with
      | none => rfl
      | some a => exact h a
    rw [this, ih]

/-- Polynomials with natural-number coefficients are monotone. -/
theorem eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

/-! ### Initial and halting configurations in explicit form -/

theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]
/-! ### Chaining runs of a step function -/

/-- `b` is reached from `a` in exactly `n` steps. -/
def Reach {α : Type} (f : α → Option α) (n : ℕ) (a b : α) : Prop :=
  (flip bind f)^[n] (some a) = some b

theorem Reach.refl {α : Type} (f : α → Option α) (a : α) : Reach f 0 a a := rfl

theorem Reach.trans {α : Type} {f : α → Option α} {m k : ℕ} {a b c : α}
    (h₁ : Reach f m a b) (h₂ : Reach f k b c) : Reach f (m + k) a c := by
  unfold Reach at *
  rw [Nat.add_comm, iterate_add_apply, h₁]
  exact h₂

theorem Reach.head {α : Type} {f : α → Option α} {n : ℕ} {a b c : α}
    (h₁ : f a = some b) (h₂ : Reach f n b c) : Reach f (n + 1) a c := by
  unfold Reach at *
  rw [iterate_succ_apply]
  have : flip bind f (some a) = some b := h₁
  rw [this]
  exact h₂

theorem Reach.single {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : Reach f 1 a b := h
/-! ### Partial simulations -/

theorem iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih

/-- A partial simulation: `emb` need only commute with steps that succeed. -/
theorem iterate_emb {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a a', f a = some a' → g (emb a) = some (emb a')) (n : ℕ) :
    ∀ a b, (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  induction n with
  | zero =>
    intro a b hab
    cases hab
    rfl
  | succ n ih =>
    intro a b hab
    rw [iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have : flip bind f (some a) = none := hfa
      rw [this, iterate_none] at hab
      cases hab
    | some a' =>
      have h₁ : flip bind f (some a) = some a' := hfa
      have h₂ : flip bind g (some (emb a)) = some (emb a') := h a a' hfa
      rw [h₁] at hab
      rw [h₂]
      exact ih a' b hab

theorem haltList_eq (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [h]

section Comp

/-! ## Sequential composition of two machines -/

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- Stack alphabets of the composite. `none` is the scratch stack,
`some (Sum.inl k)` is stack `k` of `M₁`, `some (Sum.inr k)` is stack `k` of `M₂`. -/
abbrev Γ' : Option (M₁.K ⊕ M₂.K) → Type
  | none => M₂.Γ M₂.k₀
  | some (Sum.inl k) => M₁.Γ k
  | some (Sum.inr k) => M₂.Γ k

/-- Labels of the composite: labels of `M₁`, the phase B loop (`false`), the
phase C loop (`true`), labels of `M₂`. -/
abbrev Λ' : Type := M₁.Λ ⊕ (Bool ⊕ M₂.Λ)

/-- Internal states of the composite: a state of each machine and a register
for the symbol in transit during phases B and C. -/
abbrev σ' : Type := M₁.σ × M₂.σ × Option (M₂.Γ M₂.k₀)

section PushOpt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

open Classical in
/-- Push the symbol `get s` if there is one. No default symbol is needed: if
the alphabet is empty the push is omitted. -/
noncomputable def pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    TM2.Stmt Γ Λ σ :=
  if h : Nonempty (Γ k) then .push k (fun s => (get s).getD (Classical.choice h)) q else q

theorem stepAux_pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (g : Γ k) (hg : get v = some g) :
    TM2.stepAux (pushOpt k get q) v S = TM2.stepAux q v (update S k (g :: S k)) := by
  have h : Nonempty (Γ k) := ⟨g⟩
  simp [pushOpt, h, TM2.stepAux, hg]

end PushOpt

/-- A statement of `M₁`, relabelled for the composite; `halt` jumps to phase B. -/
def tr₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr₁ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr₁ q₁) (tr₁ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- A statement of `M₂`, relabelled for the composite. -/
def tr₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (tr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr₂ q₁) (tr₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.1)))
  | .halt => .halt

/-- The program of the composite. -/
noncomputable def prog : Λ' M₁ M₂ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | Sum.inl l => tr₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inl false) =>
    .pop (some (Sum.inl M₁.k₁)) (fun s (o : Option (M₁.Γ M₁.k₁)) => (s.1, s.2.1, o.map t))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inl true))
        (pushOpt (Γ := Γ' M₁ M₂) none (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl false))))
  | Sum.inr (Sum.inl true) =>
    .pop none (fun s (o : Option (M₂.Γ M₂.k₀)) => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inr M₂.main))
        (pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀)) (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl true))))
  | Sum.inr (Sum.inr l) => tr₂ M₁ M₂ (M₂.m l)

/-- The composite as a bundled machine. -/
noncomputable def compTM : FinTM2 where
  K := Option (M₁.K ⊕ M₂.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M₁.kFin
    letI := M₂.kFin
    exact inferInstance
  k₀ := some (Sum.inl M₁.k₀)
  k₁ := some (Sum.inr M₂.k₁)
  Γ := Γ' M₁ M₂
  Λ := Λ' M₁ M₂
  main := Sum.inl M₁.main
  ΛFin := by
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    exact inferInstance
  σ := σ' M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  σFin := by
    letI := M₁.σFin
    letI := M₂.σFin
    letI := M₂.Γk₀Fin
    exact inferInstance
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ t

/-! ### Stacks of the composite -/

/-- The stacks of the composite, given the scratch stack and the stacks of
the two machines. -/
def mkStk (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k, List (Γ' M₁ M₂ k)
  | none => scr
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

variable {M₁ M₂}

@[simp] theorem mkStk_scr (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) : mkStk M₁ M₂ scr S₁ S₂ none = scr := rfl

@[simp] theorem mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inl k)) = S₁ k := rfl

@[simp] theorem mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inr k)) = S₂ k := rfl

theorem update_mkStk_scr (scr scr' : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) none scr' = mkStk M₁ M₂ scr' S₁ S₂ := by
  funext k
  rcases k with _ | k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem update_mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x = mkStk M₁ M₂ scr (update S₁ k x) S₂ := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k')) x (some (Sum.inl k')) =
        update S₁ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inl k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inl k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x (some (Sum.inl k')) =
        update S₁ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl
  · exact update_of_ne (by simp) ..

theorem update_mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x = mkStk M₁ M₂ scr S₁ (update S₂ k x) := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k')) x (some (Sum.inr k')) =
        update S₂ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inr k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inr k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x (some (Sum.inr k')) =
        update S₂ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem mkStk_nil :
    mkStk M₁ M₂ [] (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | k | k <;> rfl

theorem update_nil_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    update (fun _ => [] : ∀ k, List (Γ k)) k [] = fun _ => [] :=
  update_eq_self k (fun _ => [] : ∀ k, List (Γ k))

/-! ### Phases A and D: simulation of the two machines -/

/-- A configuration of `M₁` as a configuration of the composite. A halted
configuration of `M₁` becomes the entry point of phase B. -/
def emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) Sum.inl), (c.var, v₂, r), mkStk M₁ M₂ scr c.stk S₂⟩

/-- A configuration of `M₂` as a configuration of the composite. -/
def emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inr l)), (v₁, c.var, r), mkStk M₁ M₂ scr S₁ c.stk⟩

theorem stepAux_tr₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
    (S : ∀ k, List (M₁.Γ k)) :
    TM2.stepAux (tr₁ M₁ M₂ q) (v, v₂, r) (mkStk M₁ M₂ scr S S₂) =
      emb₁ v₂ r scr S₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | peek k f q ih => simpa [tr₁] using ih _ _
  | pop k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | load f q ih => simpa [tr₁] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₁, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem stepAux_tr₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ)
    (S : ∀ k, List (M₂.Γ k)) :
    TM2.stepAux (tr₂ M₁ M₂ q) (v₁, v, r) (mkStk M₁ M₂ scr S₁ S) =
      emb₂ v₁ r scr S₁ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | peek k f q ih => simpa [tr₂] using ih _ _
  | pop k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | load f q ih => simpa [tr₂] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₂, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem step_emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ)
    (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ t) (emb₁ v₂ r scr S₂ c) = some (emb₁ v₂ r scr S₂ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₁.m l) v S) = some c' := h
    cases h'
    exact congrArg some (stepAux_tr₁ v₂ r scr S₂ (M₁.m l) v S)

theorem step_emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.step (prog M₁ M₂ t) (emb₂ v₁ r scr S₁ c) =
      (TM2.step M₂.m c).map (emb₂ v₁ r scr S₁) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (stepAux_tr₂ v₁ r scr S₁ (M₂.m l) v S)

/-! ### Phase B: move `M₁`'s output onto the scratch stack, translating -/

theorem step_B_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₁.Γ M₁.k₁)
    (w : List (M₁.Γ M₁.k₁)) (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
        mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_one, update_self, List.head?_cons,
    Option.map_some, Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_one,
    update_idem]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) none
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some (t g)) _ (t g) rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_scr]

theorem step_B_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, none),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_one]

theorem B_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (w : List (M₁.Γ M₁.k₁)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[w.length]
          (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
            mkStk M₁ M₂ scr (update S₁ M₁.k₁ w) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r'),
          mkStk M₁ M₂ ((w.map t).reverse ++ scr) (update S₁ M₁.k₁ []) S₂⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (t g)) (t g :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
          mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
          mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ :=
      step_B_cons t v₁ v₂ r g w scr S₁ S₂
    rw [this, hr']
    simp

/-! ### Phase C: move the scratch stack onto `M₂`'s input stack -/

theorem step_C_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₂.Γ M₂.k₀)
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ (g :: scr) S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
        mkStk M₁ M₂ scr S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_scr, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_scr]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀))
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some g) _ g rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_two]

theorem step_C_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ [] S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ [] S₁ S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_scr]

theorem C_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (u : List (M₂.Γ M₂.k₀)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[u.length]
          (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ u S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r'),
          mkStk M₁ M₂ [] S₁ (update S₂ M₂.k₀ (u.reverse ++ S₂ M₂.k₀))⟩ := by
  induction u with
  | nil =>
    intro r S₂
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g u ih =>
    intro r S₂
    obtain ⟨r', hr'⟩ := ih (some g) (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ (g :: u) S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
          mkStk M₁ M₂ u S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ :=
      step_C_cons t v₁ v₂ r g u S₁ S₂
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Initial and halting configurations of the composite -/

theorem initList_compTM (inp : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ t) inp =
      ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩ := by
  refine (initList_eq (compTM M₁ M₂ t) inp).trans ?_
  show (⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inl M₁.k₀)) inp⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_one, mkStk_nil]
  rfl

theorem haltList_compTM (out : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ t) out =
      ⟨none, (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩ := by
  refine (haltList_eq (compTM M₁ M₂ t) out).trans ?_
  show (⟨none, (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inr M₂.k₁)) out⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_two, mkStk_nil]
  rfl

/-! ### The whole run -/

/-- If `M₁` maps `inp` to `mid` in `n₁` steps and `M₂` maps the translation
of `mid` to `out` in `n₂` steps, the composite maps `inp` to `out` in
`n₂ + (1 + (|mid| + (1 + (|mid| + n₁))))` steps. -/
theorem comp_run (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁))
    (mid' : List (M₂.Γ M₂.k₀)) (hmid : mid.map t = mid') (out : List (M₂.Γ M₂.k₁))
    (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ mid')) = some (haltList M₂ out)) :
    (flip bind (compTM M₁ M₂ t).step)^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
        (some (initList (compTM M₁ M₂ t) inp)) =
      some (haltList (compTM M₁ M₂ t) out) := by
  subst hmid
  rw [initList_compTM, haltList_compTM]
  show (flip bind (TM2.step (prog M₁ M₂ t)))^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
    some ⟨none, (M₁.initialState, M₂.initialState, none),
      mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩
  rw [initList_eq, haltList_eq] at h₁ h₂
  have hA : (flip bind (TM2.step (prog M₁ M₂ t)))^[n₁]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ mid) (fun _ => [])⟩ :=
    iterate_emb (TM2.step M₁.m) (TM2.step (prog M₁ M₂ t))
      (emb₁ M₂.initialState none [] (fun _ => []))
      (step_emb₁ t M₂.initialState none [] (fun _ => [])) n₁ _ _ h₁
  obtain ⟨r₁, hB⟩ := B_loop t M₁.initialState M₂.initialState (fun _ => []) (fun _ => [])
    mid none []
  rw [List.append_nil, update_nil_nil] at hB
  obtain ⟨r₂, hC⟩ := C_loop t M₁.initialState M₂.initialState (fun _ => [])
    (mid.map t).reverse none (fun _ => [])
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at hC
  have hD := iterate_map (TM2.step M₂.m) (TM2.step (prog M₁ M₂ t))
    (emb₂ M₁.initialState none [] (fun _ => []))
    (step_emb₂ t M₁.initialState none [] (fun _ => [])) n₂
    (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩)
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, hA, hB,
    iterate_one]
  have s₁ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, r₁),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩ := by
    have := step_B_nil t M₁.initialState M₂.initialState r₁ (mid.map t).reverse
      (fun _ => []) (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  rw [s₁, hC]
  have s₂ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, r₂),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₀ (mid.map t))⟩) = _ :=
    step_C_nil t M₁.initialState M₂.initialState r₂ _ _
  rw [s₂]
  have h₂' : (flip bind (TM2.step M₂.m))^[n₂]
      (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩) =
      some ⟨none, M₂.initialState, update (fun _ => []) M₂.k₁ out⟩ := h₂
  rw [h₂'] at hD
  exact hD

theorem map_trans {A B C : Type} (e₁ : A ≃ B) (e₂ : C ≃ B) (l : List B) :
    (l.map e₁.invFun).map (fun x => e₂.invFun (e₁ x)) = l.map e₂.invFun := by
  rw [List.map_map]
  congr 1
  funext x
  simp
end Comp

section Within

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T' T₁ T₂ : ℕ → ℕ}

/-- `f` is computed by a machine that halts within `T n` steps on every input
whose encoding has length `n`. -/
def ComputesWithin (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (T : ℕ → ℕ) : Prop :=
  ∃ M : TM2ComputableInTime ea eb f, ∀ n, M.time n ≤ T n

theorem ComputesWithin.of_poly (h : TM2ComputableInPolyTime ea eb f) :
    ComputesWithin ea eb f (fun n => h.time.eval n) :=
  ⟨h.toTM2ComputableInTime, fun _ => le_rfl⟩

theorem ComputesWithin.mono (h : ComputesWithin ea eb f T) (hT : ∀ n, T n ≤ T' n) :
    ComputesWithin ea eb f T' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun n => le_trans (hM n) (hT n)⟩

theorem ComputesWithin.congr {f' : α → β} (h : ComputesWithin ea eb f T) (hf : ∀ a, f a = f' a) :
    ComputesWithin ea eb f' T := by
  have e : f = f' := funext hf
  rw [← e]
  exact h

/-- Sequential composition with arbitrary time bounds: if the encoded output
of `f` has length at most `ℓ n` on inputs of length `n` and `T₂` is monotone,
the composite runs within `T₂ (ℓ n) + 2 ℓ n + 2 + T₁ n` steps. -/
theorem ComputesWithin.comp (hf : ComputesWithin ea eb f T₁) (hg : ComputesWithin eb ec g T₂)
    (hT₂ : Monotone T₂) (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length) :
    ComputesWithin ea ec (g ∘ f) (fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))) := by
  obtain ⟨M₁, h₁⟩ := hf
  obtain ⟨M₂, h₂⟩ := hg
  refine ⟨{ tm := compTM M₁.tm M₂.tm (fun x => M₂.inputAlphabet.invFun (M₁.outputAlphabet x))
            inputAlphabet := M₁.inputAlphabet
            outputAlphabet := M₂.outputAlphabet
            time := fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))
            outputsFun := fun a =>
              ⟨⟨_, comp_run _ _ _ _ (map_trans M₁.outputAlphabet M₂.inputAlphabet _) _ _ _
                (M₁.outputsFun a).evals_in_steps (M₂.outputsFun (f a)).evals_in_steps⟩, ?_⟩ },
    fun n => le_rfl⟩
  have a₁ := le_trans (M₁.outputsFun a).steps_le_m (h₁ _)
  have a₂ := le_trans (le_trans (M₂.outputsFun (f a)).steps_le_m (h₂ _)) (hT₂ (hℓ a))
  have a₃ := hℓ a
  simp only [List.length_map]
  omega

end Within


/-! ## Finite-state transducers -/

/-- Output of a deterministic finite-state transducer with transition/output
function `δ` and end-of-input output `fin`, started in state `s`. -/
def trRun {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) : S → List A → List B
  | s, [] => fin s
  | s, a :: l => (δ s a).2 ++ trRun δ fin (δ s a).1 l
section Transducer


/-- The three stacks of the transducer machine. -/
inductive TrK
  | inp | scr | out
  deriving DecidableEq

instance : Fintype TrK :=
  ⟨{.inp, .scr, .out}, fun k => by cases k <;> simp⟩

/-- The three phases of the transducer machine. -/
inductive TrL
  | read | emit | move
  deriving DecidableEq

instance : Fintype TrL :=
  ⟨{.read, .emit, .move}, fun k => by cases k <;> simp⟩

/-- Scratch symbols: letter number `i` of the emission of state `s` on `o`. -/
abbrev TrI (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1)

/-- Stack alphabets. -/
abbrev trΓ (A B S : Type) (c : ℕ) : TrK → Type
  | .inp => A
  | .scr => TrI A S c
  | .out => B

/-- Internal states: transducer state, last input letter, emission counter,
last scratch symbol. -/
abbrev Trσ (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1) × Option (TrI A S c)

variable {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) (c : ℕ)

/-- The emission of state `s` on input letter `o` (`none` is end of input). -/
def trEm (s : S) : Option A → List B
  | some a => (δ s a).2
  | none => fin s

/-- The next state. -/
def trNx (s : S) : Option A → S
  | some a => (δ s a).1
  | none => s

/-- The output letter denoted by a scratch symbol. -/
def trDec (x : TrI A S c) : Option B := (trEm δ fin x.1 x.2.1)[x.2.2.val]?

/-- The program. -/
noncomputable def trProg : TrL → TM2.Stmt (trΓ A B S c) TrL (Trσ A S c)
  | .read =>
    .pop .inp (fun v (o : Option A) => (v.1, o, 0, v.2.2.2)) (.goto fun _ => .emit)
  | .emit =>
    .branch (fun v => decide (v.2.2.1.val < (trEm δ fin v.1 v.2.1).length))
      (.push .scr (fun v => (v.1, v.2.1, v.2.2.1))
        (.load (fun v => (v.1, v.2.1, v.2.2.1 + 1, v.2.2.2)) (.goto fun _ => .emit)))
      (.branch (fun v => v.2.1.isNone) (.goto fun _ => .move)
        (.load (fun v => (trNx δ v.1 v.2.1, none, 0, v.2.2.2)) (.goto fun _ => .read)))
  | .move =>
    .pop .scr (fun v (o : Option (TrI A S c)) => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isNone) (.load (fun _ => (s₀, none, 0, none)) .halt)
        (pushOpt (Γ := trΓ A B S c) .out (fun v => v.2.2.2.bind (trDec δ fin c))
          (.goto fun _ => .move)))

/-- The transducer machine. -/
noncomputable def trTM [Fintype A] [Fintype S] : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := trΓ A B S c
  Λ := TrL
  main := .read
  σ := Trσ A S c
  initialState := (s₀, none, 0, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := trProg δ fin s₀ c

/-- The three stacks, given their contents. -/
def trStk (i : List A) (L : List (TrI A S c)) (o : List B) : ∀ k, List (trΓ A B S c k)
  | .inp => i
  | .scr => L
  | .out => o

theorem trStk_inp (i i' : List A) (L : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .inp i' = trStk c i' L o := by
  funext k
  cases k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem trStk_scr (i : List A) (L L' : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .scr L' = trStk c i L' o := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem trStk_out (i : List A) (L : List (TrI A S c)) (o o' : List B) :
    update (trStk c i L o) .out o' = trStk c i L o' := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_self ..

/-! ### Single steps -/

section Steps

variable (s : S) (o : Option A) (i : Fin (c + 1)) (r : Option (TrI A S c))
  (inp : List A) (L : List (TrI A S c)) (out : List B)

theorem tr_step_read :
    TM2.step (trProg δ fin s₀ c) ⟨some .read, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, inp.head?, 0, r), trStk c inp.tail L out⟩ := by
  simp [trProg, trStk, trStk_inp]

theorem tr_step_emit_push (h : i.val < (trEm δ fin s o).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, o, i + 1, r), trStk c inp ((s, o, i) :: L) out⟩ := by
  simp [trProg, trStk, trStk_scr, h]

theorem tr_step_emit_next (a : A) (h : ¬ i.val < (trEm δ fin s (some a)).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, some a, i, r), trStk c inp L out⟩ =
      some ⟨some .read, ((δ s a).1, none, 0, r), trStk c inp L out⟩ := by
  simp [trProg, h, trNx]

theorem tr_step_emit_end (h : ¬ i.val < (trEm δ fin s none).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, none, i, r), trStk c inp L out⟩ =
      some ⟨some .move, (s, none, i, r), trStk c inp L out⟩ := by
  simp [trProg, h]

theorem tr_step_move_cons (x : TrI A S c) (b : B) (h : trDec δ fin c x = some b) :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some ⟨some .move, (s, o, i, some x), trStk c inp L (b :: out)⟩ := by
  have e : TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some (TM2.stepAux (pushOpt (Γ := trΓ A B S c) (Λ := TrL) TrK.out
        (fun v : Trσ A S c => v.2.2.2.bind (trDec δ fin c)) (.goto fun _ => TrL.move))
        (s, o, i, some x) (trStk c inp L out)) := by
    simp [trProg, trStk, trStk_scr]
  rw [e, stepAux_pushOpt _ _ _ _ _ b (by simpa using h)]
  simp [trStk, trStk_out]

theorem tr_step_move_nil :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp [] out⟩ =
      some ⟨none, (s₀, none, 0, none), trStk c inp [] out⟩ := by
  simp [trProg, trStk, trStk_scr]

end Steps

/-! ### Loops -/

/-- The emission loop: push the remaining letters of the current emission. -/
theorem tr_emit_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (s : S) (o : Option A)
    (r : Option (TrI A S c)) (inp : List A) (out : List B) (m : ℕ) :
    ∀ (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      i.val + m = (trEm δ fin s o).length → L.map (trDec δ fin c) = bs.map some →
      ∃ (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) m
          ⟨some .emit, (s, o, i, r), trStk c inp L out⟩
          ⟨some .emit, (s, o, i', r), trStk c inp L' out⟩ ∧
        ¬ i'.val < (trEm δ fin s o).length ∧
        L'.map (trDec δ fin c) =
          (((trEm δ fin s o).drop i.val).reverse ++ bs).map some := by
  induction m with
  | zero =>
    intro i L bs hi hL
    refine ⟨i, L, Reach.refl _ _, by omega, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simpa using hL
  | succ m ih =>
    intro i L bs hi hL
    have hlt : i.val < (trEm δ fin s o).length := by omega
    have hc' := hc s o
    have hv : (i + 1).val = i.val + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp [Fin.last]; omega))
    have hd : trDec δ fin c (s, o, i) = some ((trEm δ fin s o)[i.val]) := by
      simp [trDec, hlt]
    obtain ⟨i', L', hR, hi', hL'⟩ := ih (i + 1) ((s, o, i) :: L)
      ((trEm δ fin s o)[i.val] :: bs) (by omega) (by simp [hd, hL])
    refine ⟨i', L', ?_, hi', ?_⟩
    · have h := Reach.head (tr_step_emit_push δ fin s₀ c s o i r inp L out hlt) hR
      exact h
    · have hdr : ((trEm δ fin s o).drop i.val).reverse =
          ((trEm δ fin s o).drop (i.val + 1)).reverse ++ [(trEm δ fin s o)[i.val]] := by
        rw [List.drop_eq_getElem_cons hlt, List.reverse_cons]
      rw [hL', hv, hdr, List.append_assoc]
      rfl

/-- Reading the whole input. -/
theorem tr_read_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (r : Option (TrI A S c))
    (l : List A) :
    ∀ (s : S) (o : Option A) (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      L.map (trDec δ fin c) = bs.map some →
      ∃ (s' : S) (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) ((trRun δ fin s l).length + 2 * l.length + 2)
          ⟨some .read, (s, o, i, r), trStk c l L ([] : List B)⟩
          ⟨some .move, (s', none, i', r), trStk c [] L' []⟩ ∧
        L'.map (trDec δ fin c) = ((trRun δ fin s l).reverse ++ bs).map some := by
  induction l with
  | nil =>
    intro s o i L bs hL
    obtain ⟨i', L', hR, hi', hL'⟩ := tr_emit_loop δ fin s₀ c hc s none r [] []
      (trEm δ fin s none).length 0 L bs (by simp) hL
    refine ⟨s, i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r [] L [])
        (hR.trans (Reach.single (tr_step_emit_end δ fin s₀ c s i' r [] L' [] hi')))
      have e : (trRun δ fin s ([] : List A)).length + 2 * ([] : List A).length + 2 =
          (trEm δ fin s none).length + 1 + 1 := rfl
      rw [e]
      exact h
    · simpa [trRun, trEm] using hL'
  | cons a l ih =>
    intro s o i L bs hL
    obtain ⟨i₁, L₁, hR₁, hi₁, hL₁⟩ := tr_emit_loop δ fin s₀ c hc s (some a) r l []
      (trEm δ fin s (some a)).length 0 L bs (by simp) hL
    obtain ⟨s', i', L', hR₂, hL'⟩ := ih (δ s a).1 none 0 L₁ _ hL₁
    refine ⟨s', i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r (a :: l) L [])
        ((hR₁.trans (Reach.single (tr_step_emit_next δ fin s₀ c s i₁ r l L₁ [] a hi₁))).trans
          hR₂)
      have e : (trRun δ fin s (a :: l)).length + 2 * (a :: l).length + 2 =
          (trEm δ fin s (some a)).length + 1 +
            ((trRun δ fin (δ s a).1 l).length + 2 * l.length + 2) + 1 := by
        simp only [trRun, trEm, List.length_append, List.length_cons]
        omega
      rw [e]
      exact h
    · rw [hL']
      simp [trRun, trEm]

/-- Moving the scratch stack to the output stack. -/
theorem tr_move_loop (s : S) (o : Option A) (i : Fin (c + 1)) (inp : List A)
    (L : List (TrI A S c)) :
    ∀ (r : Option (TrI A S c)) (bs out : List B), L.map (trDec δ fin c) = bs.map some →
      ∃ r', Reach (TM2.step (trProg δ fin s₀ c)) L.length
        ⟨some .move, (s, o, i, r), trStk c inp L out⟩
        ⟨some .move, (s, o, i, r'), trStk c inp [] (bs.reverse ++ out)⟩ := by
  induction L with
  | nil =>
    intro r bs out hL
    cases bs with
    | nil => exact ⟨r, Reach.refl _ _⟩
    | cons b bs => simp at hL
  | cons x L ih =>
    intro r bs out hL
    cases bs with
    | nil => simp at hL
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨r', hR⟩ := ih (some x) bs (b :: out) hL.2
      refine ⟨r', ?_⟩
      have h := Reach.head (tr_step_move_cons δ fin s₀ c s o i r inp L out x b hL.1) hR
      simpa using h

/-! ### The whole run -/

theorem tr_initList [Fintype A] [Fintype S] (l : List A) :
    initList (trTM δ fin s₀ c) l =
      ⟨some TrL.read, (s₀, none, 0, none), trStk c l [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_haltList [Fintype A] [Fintype S] (out : List B) :
    haltList (trTM δ fin s₀ c) out =
      ⟨none, (s₀, none, 0, none), trStk c [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_run [Fintype A] [Fintype S] (hc : ∀ s o, (trEm δ fin s o).length ≤ c)
    (l : List A) :
    (flip bind (trTM δ fin s₀ c).step)^[2 * (trRun δ fin s₀ l).length + 2 * l.length + 3]
        (some (initList (trTM δ fin s₀ c) l)) =
      some (haltList (trTM δ fin s₀ c) (trRun δ fin s₀ l)) := by
  have hh := tr_haltList δ fin s₀ c (trRun δ fin s₀ l)
  rw [tr_initList]
  obtain ⟨s', i', L', hR₁, hL'⟩ := tr_read_loop δ fin s₀ c hc none l s₀ none 0 [] [] rfl
  rw [List.append_nil] at hL'
  obtain ⟨r', hR₂⟩ := tr_move_loop δ fin s₀ c s' none i' [] L' none _ [] hL'
  have hlen : L'.length = (trRun δ fin s₀ l).length := by
    have := congrArg List.length hL'
    simpa using this
  rw [List.reverse_reverse, List.append_nil, hlen] at hR₂
  have key := (hR₁.trans hR₂).trans
    (Reach.single (tr_step_move_nil δ fin s₀ c s' none i' r' [] (trRun δ fin s₀ l)))
  have e : 2 * (trRun δ fin s₀ l).length + 2 * l.length + 3 =
      (trRun δ fin s₀ l).length + 2 * l.length + 2 + (trRun δ fin s₀ l).length + 1 := by
    omega
  rw [e]
  have key' : (flip bind (TM2.step (trProg δ fin s₀ c)))^[_] (some _) = some _ := key
  exact key'.trans (congrArg some hh.symm)

theorem tr_out_length (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (l : List A) :
    ∀ s, (trRun δ fin s l).length ≤ c * (l.length + 1) := by
  induction l with
  | nil =>
    intro s
    have := hc s none
    simpa [trRun, trEm] using this
  | cons a l ih =>
    intro s
    have h₁ := hc s (some a)
    have h₂ := ih (δ s a).1
    simp only [trRun, List.length_append, List.length_cons]
    simp only [trEm] at h₁
    have : c * (l.length + 1 + 1) = c * (l.length + 1) + c := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The emission bound: the longest emission. -/
noncomputable def trC [Fintype A] [Fintype S] : ℕ :=
  Finset.univ.sup fun p : S × Option A => (trEm δ fin p.1 p.2).length

theorem trC_spec [Fintype A] [Fintype S] (s : S) (o : Option A) :
    (trEm δ fin s o).length ≤ trC δ fin :=
  Finset.le_sup (f := fun p : S × Option A => (trEm δ fin p.1 p.2).length)
    (Finset.mem_univ (s, o))

theorem tr_time (c n m : ℕ) (h : m ≤ c * (n + 1)) :
    2 * m + 2 * n + 3 ≤
      (Polynomial.C (2 + 2 * c) * Polynomial.X + Polynomial.C (3 + 2 * c) :
        Polynomial ℕ).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have : c * (n + 1) = c * n + c := by rw [Nat.mul_add, Nat.mul_one]
  have h₂ : (2 + 2 * c) * n = 2 * n + 2 * (c * n) := by rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem tr_outputs [Fintype A] [Fintype S] (l : List A) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin)) l (some (trRun δ fin s₀ l))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval l.length)) :=
  ⟨⟨⟨_, tr_run δ fin s₀ (trC δ fin) (trC_spec δ fin) l⟩,
    tr_time _ _ _ (tr_out_length δ fin (trC δ fin) (trC_spec δ fin) l s₀)⟩⟩

theorem tr_outputs' {α : Type} [Fintype A] [Fintype S] (ea : α → List A) (a : α) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin))
      (List.map (Equiv.refl A).invFun (ea a))
      (some (List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a)))))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval (ea a).length)) := by
  have e1 : List.map (Equiv.refl A).invFun (ea a) = ea a := by simp
  have e2 : List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a))) =
      trRun δ fin s₀ (ea a) := by simp
  have h := (tr_outputs δ fin s₀ (ea a)).some
  exact ⟨e1.symm ▸ e2.symm ▸ h⟩

end Transducer

/-- A function computed by a deterministic finite-state transducer is
computable in polynomial (linear) time. -/
noncomputable def transducerComputable {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) :
    TM2ComputableInPolyTime ea (id : List B → List B) (fun a => trRun δ fin s₀ (ea a)) where
  tm := trTM δ fin s₀ (trC δ fin)
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin)
  outputsFun a := (tr_outputs' δ fin s₀ ea a).some

end PairedTape

namespace PairedTape

open BitstringEncoding

private abbrev Input := List Bool × List Bool

private def tape (p : Input) : List (Option Bool) :=
  p.1.map some ++ [none] ++ p.2.map some

/- Each bit of the left list has two layers of delimiters and is read as
   1 1 1 b 1 0. A single 0 instead of the leading 1 ends the left list.
   Each bit of the right list is read as 1 b 0. Since the specification
   concerns encoded inputs, no malformed-input check is needed. -/
private def parseBit (s : Fin 9) (b : Bool) : Fin 9 × List (Option Bool) :=
  match s.val with
  | 0 => if b then (1, []) else (6, [none])
  | 1 => (2, [])
  | 2 => (3, [])
  | 3 => (4, [some b])
  | 4 => (5, [])
  | 5 => (0, [])
  | 6 => (7, [])
  | 7 => (8, [some b])
  | _ => (6, [])

private def finishTape (_ : Fin 9) : List (Option Bool) := []

private lemma readRight (ys : List Bool) :
    trRun parseBit finishTape 6 (bitEncode ys) = ys.map some := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    change some b :: trRun parseBit finishTape 6 (bitEncode ys) =
      some b :: ys.map some
    rw [ih]

private lemma readBoth (xs ys : List Bool) :
    trRun parseBit finishTape 0 (delimit (bitEncode xs) ++ bitEncode ys) =
      xs.map some ++ [none] ++ ys.map some := by
  induction xs with
  | nil =>
    change none :: trRun parseBit finishTape 6 (bitEncode ys) = none :: ys.map some
    rw [readRight]
  | cons b xs ih =>
    change some b :: trRun parseBit finishTape 0 (delimit (bitEncode xs) ++ bitEncode ys) =
      some b :: (xs.map some ++ [none] ++ ys.map some)
    rw [ih]

private lemma readTape (p : Input) :
    trRun parseBit finishTape 0 (bitEncode p) = tape p :=
  readBoth p.1 p.2

private lemma tape_bound (p : Input) : (tape p).length ≤ (bitEncode p).length := by
  have right (ys : List Bool) : (bitEncode ys).length = 3 * ys.length := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      change (true :: b :: false :: bitEncode ys).length = 3 * (b :: ys).length
      simp only [List.length_cons]
      omega
  have left (xs : List Bool) :
      (delimit (bitEncode xs)).length = 6 * xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change (true :: true :: true :: b :: true :: false :: delimit (bitEncode xs)).length =
        6 * (b :: xs).length + 1
      simp only [List.length_cons]
      omega
  change (tape p).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
  simp only [tape, List.length_append, List.length_map, List.length_cons, List.length_nil,
    left, right]
  omega

private noncomputable def decoder :
    TM2ComputableInPolyTime bitEncode tape (id : Input → Input) :=
  let m := transducerComputable (bitEncode : Input → List Bool) parseBit finishTape 0
  { tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := fun p => by
      have h := m.outputsFun p
      change TM2OutputsInTime m.tm (List.map m.inputAlphabet.invFun (bitEncode p))
        (some (List.map m.outputAlphabet.invFun (trRun parseBit finishTape 0 (bitEncode p))))
        (m.time.eval (bitEncode p).length) at h
      rw [readTape] at h
      exact h }

private theorem convertTime (F : Input → Bool)
    (M : TM2ComputableInPolyTime tape (fun b => [b]) F) :
    ComplexityTheory.IsPolyTime F := by
  obtain ⟨N, hN⟩ := (ComputesWithin.of_poly decoder).comp
    (ComputesWithin.of_poly M) (fun _ _ h => eval_mono M.time h) id tape_bound
  let bound : Polynomial ℕ :=
    M.time + (1 + (Polynomial.X + (1 + (Polynomial.X + decoder.time))))
  have h (n : ℕ) : N.time n ≤ bound.eval n := by
    simpa [bound] using hN n
  exact ⟨{ tm := N.tm
           inputAlphabet := N.inputAlphabet
           outputAlphabet := N.outputAlphabet
           time := bound
           outputsFun := fun p =>
             ⟨(N.outputsFun p).toEvalsTo,
               (N.outputsFun p).steps_le_m.trans (h (bitEncode p).length)⟩ }⟩

end PairedTape

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  rintro F ⟨M⟩
  exact PairedTape.convertTime F M
