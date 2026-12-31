import OMAStatements.S_mo_199797
import Mathlib

-- ==================== stage1_pt.lean ====================
namespace OMA.S_mo_199797.Toolkit

namespace ComplexityTheory

class BitstringEncoding (α : Type) where
  bitEncode : α → List Bool

namespace BitstringEncoding

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

structure SimpleEnc (α : Type) where
  encode : α → List Bool

def toEncoding {α : Type} [BitstringEncoding α] : SimpleEnc α :=
  ⟨BitstringEncoding.bitEncode⟩

end BitstringEncoding

instance : BitstringEncoding Bool := ⟨fun b => [b]⟩
instance : BitstringEncoding ℕ := ⟨Nat.bits⟩
instance : BitstringEncoding (List Bool) := ⟨id⟩
instance {α β : Type} [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) :=
  ⟨fun p => BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
    BitstringEncoding.bitEncode p.2⟩

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ m : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := β)).encode f,
    ∀ k : m.tm.K, Finite (m.tm.Γ k)

lemma isPolyTime_iff_bitPolynomialTime (f : List Bool → List Bool) :
    IsPolyTime f ↔ OMA.S_mo_199797.bitPolynomialTime f := Iff.rfl

theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (fun a : α => a) := by
  let tm : Turing.FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Unit
      initialState := ()
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := fun _ => .halt }
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 1
            outputsFun := fun a => ?_ }, fun _ => (inferInstance : Finite Bool)⟩
  have key : ∀ l : List Bool,
      Turing.TM2OutputsInTime tm l (some l) 1 := fun l =>
    ⟨⟨1, by
      show tm.step (Turing.initList tm l) = some (Turing.haltList tm l)
      simp [tm, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        Turing.initList, Turing.haltList]
      rfl⟩, le_rfl⟩
  rw [Polynomial.eval_C]; exact key _

end ComplexityTheory

-- ===== part: H3 =====
section
/- Polynomial-time computable functions (FinTM2 model) are closed under pairing, composition
and precomposition with the first projection; the machines are built by hand. -/

open ComplexityTheory
open Turing Computability

namespace Erdos78Pair

/- Reachability of a configuration within a step budget, as a Prop. -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/- Growth of stacks: one step pushes at most a bounded number of symbols. -/

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

lemma exists_pushBound (M : FinTM2) : ∃ B : ℕ, ∀ l, pushCount (M.m l) ≤ B := by
  let _ : Fintype M.Λ := M.ΛFin
  exact ⟨Finset.univ.sup (fun l => pushCount (M.m l)),
    fun l => Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)⟩

lemma step_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    exact (stepAux_len (M.m l) v S k).trans (Nat.add_le_add_left (hB l) _)

lemma iterate_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B) (n : ℕ)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * B := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      have h1 := ih c₁ h
      have h2 := step_len M hB hs k
      rw [Nat.succ_mul]
      omega

lemma initList_stk_len (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma out_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) : out.length ≤ s.length + T * B := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have h1 := iterate_len M hB n (initList M s) (haltList M out) hn M.k₁
  rw [haltList_stk_self] at h1
  have h2 := initList_stk_len M s M.k₁
  have h3 : n * B ≤ T * B := Nat.mul_le_mul_right B hle
  omega

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk = Function.update (fun _ => []) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_eq (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ :
      TM2.Cfg M.Γ M.Λ M.σ) = initList M s := by
  have : initList M s = ⟨some M.main, M.initialState, (initList M s).stk⟩ := rfl
  rw [this, initList_stk]

lemma foldl_delimit {Γ : Type} (e : Bool → Γ) (s t : List Bool) :
    s.reverse.foldl (fun acc b => e true :: e b :: acc) (e false :: t.map e) =
      (BitstringEncoding.delimit s ++ t).map e := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [List.foldl_append, BitstringEncoding.delimit, ih]

/- The pairing machine. Stacks: inl false is the input stack, inl true a scratch stack,
then the stacks of M and the stacks of N. The output stack is the output stack of N. -/

namespace Pr

inductive Ph
  | a
  | b
  | c
  | d
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.a, Ph.b, Ph.c, Ph.d}, by intro x; cases x <;> simp⟩

variable (M N : FinTM2) (eMi : M.Γ M.k₀ ≃ Bool) (eMo : M.Γ M.k₁ ≃ Bool)
  (eNi : N.Γ N.k₀ ≃ Bool) (eNo : N.Γ N.k₁ ≃ Bool)

abbrev PK : Type := Bool ⊕ (M.K ⊕ N.K)

abbrev PL : Type := M.Λ ⊕ (N.Λ ⊕ Ph)

abbrev PV : Type := M.σ × N.σ × Option Bool

abbrev PG : PK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool)
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' M.Γ N.Γ)

def pliftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (pliftM q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (pliftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (pliftM q₁) (pliftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl N.main))

def pliftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (pliftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (pliftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (pliftN q₁) (pliftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr Ph.c))

def pprog : PL M N → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | Sum.inl l => pliftM M N (M.m l)
  | Sum.inr (Sum.inl l) => pliftN M N (N.m l)
  | Sum.inr (Sum.inr Ph.a) =>
    .pop (Sum.inl false) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.a))
        (.goto fun _ => Sum.inr (Sum.inr Ph.b))
  | Sum.inr (Sum.inr Ph.b) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M.k₀)) (fun v => eMi.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₀)) (fun v => eNi.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.b))
        (.goto fun _ => Sum.inl M.main)
  | Sum.inr (Sum.inr Ph.c) =>
    .pop (Sum.inr (Sum.inl M.k₁)) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eMo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.c))
        (.push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
  | Sum.inr (Sum.inr Ph.d) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr N.k₁)) (fun v => eNo.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm true) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
        .halt

def PM : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := PK M N
    k₀ := Sum.inl false
    k₁ := Sum.inr (Sum.inr N.k₁)
    Γ := PG M N
    Λ := PL M N
    main := Sum.inr (Sum.inr Ph.a)
    σ := PV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pprog M N eMi eMo eNi eNo }

def pmk (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    ∀ k : PK M N, List (PG M N k)
  | Sum.inl false => i
  | Sum.inl true => z
  | Sum.inr (Sum.inl k) => SM k
  | Sum.inr (Sum.inr k) => SN k

def pliftCfgM (SN : ∀ k, List (N.Γ k)) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl N.main)) Sum.inl), (c.var, N.initialState, none),
    pmk M N [] [] c.stk SN⟩

def pliftCfgN (SM : ∀ k, List (M.Γ k)) (c : TM2.Cfg N.Γ N.Λ N.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr Ph.c)) (fun l => Sum.inr (Sum.inl l))),
    (M.initialState, c.var, none), pmk M N [] [] SM c.stk⟩

def pcfg (p : Ph) (o : Option Bool) (i z : List Bool) (SM : ∀ k, List (M.Γ k))
    (SN : ∀ k, List (N.Γ k)) : TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (Sum.inr (Sum.inr p)), (M.initialState, N.initialState, o), pmk M N i z SM SN⟩

def pfin (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨none, (M.initialState, N.initialState, none), pmk M N [] [] SM SN⟩

variable {M N} {eMi eMo eNi eNo}

lemma pupd_I (i z : List Bool) (i' : List (PG M N (Sum.inl false)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl false) i' = pmk M N i' z SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_Z (i z : List Bool) (z' : List (PG M N (Sum.inl true)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl true) z' = pmk M N i z' SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_M (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : M.K)
    (v : List (PG M N (Sum.inr (Sum.inl k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inl k)) v =
      pmk M N i z (Function.update SM k v) SN := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]
  · simp [Function.update, pmk]

lemma pupd_N (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : N.K)
    (v : List (PG M N (Sum.inr (Sum.inr k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inr k)) v =
      pmk M N i z SM (Function.update SN k v) := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]

/- Simulation of the two machines inside the pairing machine. -/

lemma pstepAux_liftM (SN : ∀ k, List (N.Γ k)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pliftM M N q) (v, N.initialState, none) (pmk M N [] [] S SN) =
      pliftCfgM M N SN (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | load a q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftM (SN : ∀ k, List (N.Γ k)) {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : M.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c) = some (pliftCfgM M N SN c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftM M N (M.m l)) (v, N.initialState, none)
      (pmk M N [] [] S SN)) = _
    exact congrArg some (pstepAux_liftM SN (M.m l) v S)

lemma piterate_liftM (SN : ∀ k, List (N.Γ k)) (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgM M N SN c)) =
      some (pliftCfgM M N SN c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftM SN hs]
      exact ih c₁ h

lemma pstepAux_liftN (SM : ∀ k, List (M.Γ k)) (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ)
    (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (pliftN M N q) (M.initialState, v, none) (pmk M N [] [] SM S) =
      pliftCfgN M N SM (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | load a q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftN (SM : ∀ k, List (M.Γ k)) {c c' : TM2.Cfg N.Γ N.Λ N.σ}
    (h : N.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c) = some (pliftCfgN M N SM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (N.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftN M N (N.m l)) (M.initialState, v, none)
      (pmk M N [] [] SM S)) = _
    exact congrArg some (pstepAux_liftN SM (N.m l) v S)

lemma piterate_liftN (SM : ∀ k, List (M.Γ k)) (n : ℕ) (c c' : TM2.Cfg N.Γ N.Λ N.σ)
    (h : (flip bind N.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgN M N SM c)) =
      some (pliftCfgN M N SM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind N.step)^[n] (N.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c)) = _
    cases hs : N.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftN SM hs]
      exact ih c₁ h

lemma prun_M (SN : ∀ k, List (N.Γ k)) {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN (initList M s))
      (some (pliftCfgM M N SN (haltList M out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftM SN n (initList M s) (haltList M out) hn⟩

lemma prun_N (SM : ∀ k, List (M.Γ k)) {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM (initList N s))
      (some (pliftCfgN M N SM (haltList N out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftN SM n (initList N s) (haltList N out) hn⟩

/- One step of each phase. -/

lemma pstep_a_cons (o : Option Bool) (c : Bool) (i z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o (c :: i) z SM SN) =
      some (pcfg M N Ph.a (some c) i (c :: z) SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N (c :: i) z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_a_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o [] z SM SN) =
      some (pcfg M N Ph.b none [] z SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_b_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] (c :: z) SM SN) =
      some (pcfg M N Ph.b (some c) [] z (Function.update SM M.k₀ (eMi.symm c :: SM M.k₀))
        (Function.update SN N.k₀ (eNi.symm c :: SN N.k₀))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg]

lemma pstep_b_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] [] SM SN) =
      some (pliftCfgM M N SN ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pliftCfgM]

lemma pstep_c_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁)) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = c :: s) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.c (some (eMo c)) [] (eMo c :: z) (Function.update SM M.k₁ s) SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_c_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = []) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.d none [] z (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_d_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] (c :: z) SM SN) =
      some (pcfg M N Ph.d (some c) [] z SM
        (Function.update SN N.k₁ (eNo.symm true :: eNo.symm c :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pcfg]

lemma pstep_d_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] [] SM SN) =
      some (pfin M N SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pfin]

/- The four phases. -/

lemma prun_a (i : List Bool) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o i z SM SN)
      (some (pcfg M N Ph.b none [] (i.reverse ++ z) SM SN)) (i.length + 1) := by
  induction i generalizing o z with
  | nil => exact RIn.single (pstep_a_nil o z SM SN)
  | cons c i ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_a_cons o c i z SM SN)
    have := RIn.trans h1 (ih (some c) (c :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_b (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] z SM SN)
      (some (pliftCfgM M N
        (Function.update SN N.k₀ ((z.map eNi.symm).reverse ++ SN N.k₀))
        ⟨some M.main, M.initialState,
          Function.update SM M.k₀ ((z.map eMi.symm).reverse ++ SM M.k₀)⟩))
      (z.length + 1) := by
  induction z generalizing o SM SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (pstep_b_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_b_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _ _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_c (s : List (M.Γ M.k₁)) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = s) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN)
      (some (pcfg M N Ph.d none [] ((s.map eMo).reverse ++ z) (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁)))) (s.length + 1) := by
  induction s generalizing o z SM with
  | nil => exact RIn.single (pstep_c_nil o z SM SN h)
  | cons c s ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_c_cons o c s z SM SN h)
    have h2 := ih (some (eMo c)) (eMo c :: z) (Function.update SM M.k₁ s)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_d (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] z SM SN)
      (some (pfin M N SM (Function.update SN N.k₁
        (z.foldl (fun acc b => eNo.symm true :: eNo.symm b :: acc) (SN N.k₁)))))
      (z.length + 1) := by
  induction z generalizing o SN with
  | nil =>
    simp only [List.foldl_nil, Function.update_eq_self]
    exact RIn.single (pstep_d_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_d_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [Nat.add_comm] using this

/- Initial and final configurations. -/

lemma pinitList (x : List Bool) :
    initList (PM M N eMi eMo eNi eNo) x =
      pcfg M N Ph.a none x [] (fun _ => []) (fun _ => []) := by
  simp only [initList, pcfg]
  congr 1
  funext k
  rcases k with (_ | _) | k | k <;> rfl

lemma phaltList (w : List (N.Γ N.k₁)) :
    pfin M N (fun _ => []) (Function.update (fun _ => []) N.k₁ w) =
      haltList (PM M N eMi eMo eNi eNo) w := by
  simp only [pfin, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [pmk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [pmk, h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inr k) : PK M N) = Sum.inr (Sum.inr N.k₁)))) h
      · rfl

/-- The pairing machine: on input x it runs M and N on x and outputs the delimited output of M
followed by the output of N. -/
lemma pair_run {x s t : List Bool} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M (List.map eMi.symm x) (some (List.map eMo.symm s)) T₁)
    (h₂ : TM2OutputsInTime N (List.map eNi.symm x) (some (List.map eNo.symm t)) T₂) :
    RIn (PM M N eMi eMo eNi eNo).step (initList (PM M N eMi eMo eNi eNo) x)
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t))))
      ((x.length + 1) + (x.length + 1) + T₁ + T₂ + (s.length + 1) + (s.length + 1)) := by
  rw [pinitList]
  have a1 := prun_a (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) x none []
    (fun _ => []) (fun _ => [])
  have a2 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.b none [] (x.reverse ++ []) (fun _ => []) (fun _ => []))
      (some (pliftCfgM M N (initList N (List.map eNi.symm x)).stk
        (initList M (List.map eMi.symm x)))) (x.length + 1) := by
    have := prun_b (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (x.reverse ++ []) none
      (fun _ => []) (fun _ => [])
    have e1 : (List.map eMi.symm (x.reverse ++ [])).reverse ++ [] = List.map eMi.symm x := by
      simp [List.map_reverse]
    have e2 : (List.map eNi.symm (x.reverse ++ [])).reverse ++ [] = List.map eNi.symm x := by
      simp [List.map_reverse]
    have e3 : (x.reverse ++ []).length = x.length := by simp
    rw [e1, e2, e3, initList_eq, ← initList_stk] at this
    exact this
  have a3 := prun_M (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
    (initList N (List.map eNi.symm x)).stk h₁
  have a4 : RIn (PM M N eMi eMo eNi eNo).step
      (pliftCfgM M N (initList N (List.map eNi.symm x)).stk (haltList M (List.map eMo.symm s)))
      (some (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)) T₂ :=
    prun_N (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
      (haltList M (List.map eMo.symm s)).stk h₂
  have a5 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)
      (some (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))))
      (s.length + 1) := by
    have := prun_c (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (List.map eMo.symm s)
      none [] (haltList M (List.map eMo.symm s)).stk (haltList N (List.map eNo.symm t)).stk
      (haltList_stk_self M _)
    have e1 : (List.map eMo (List.map eMo.symm s)).reverse ++ [] = s.reverse := by simp
    have e2 : (List.map eMo.symm s).length = s.length := by simp
    rw [e1, e2, haltList_stk_update, haltList_stk_self, haltList_stk N, Function.update_idem]
      at this
    rw [haltList_stk N]
    exact this
  have a6 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t)))
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t)))) (s.length + 1) := by
    have := prun_d (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) s.reverse none
      (fun _ => [])
      (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))
    have e1 : s.reverse.length = s.length := by simp
    rw [Function.update_self, Function.update_idem, foldl_delimit, e1, phaltList] at this
    exact this
  exact ((((a1.trans a2).trans a3).trans a4).trans a5).trans a6

end Pr

open Pr in
/-- Polynomial-time computable functions are closed under pairing. -/
theorem pair_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : α → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a : α => (f a, g a)) := by
  obtain ⟨M, hMfin⟩ := hf
  obtain ⟨N, hNfin⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := N.outputAlphabet
            time := Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
              Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)
            outputsFun := fun a => ?_ }, ?_⟩
  swap
  · rintro (k | (k | k))
    · exact (inferInstance : Finite Bool)
    · exact hMfin k
    · exact hNfin k
  have hM := M.outputsFun a
  have hN := N.outputsFun a
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set s := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hs
  set t := (BitstringEncoding.toEncoding (α := γ)).encode (g a) with ht
  have henc : (BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a) =
      BitstringEncoding.delimit s ++ t := rfl
  have hlen : s.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := pair_run (M := M.tm) (N := N.tm) (eMi := M.inputAlphabet)
    (eMo := M.outputAlphabet) (eNi := N.inputAlphabet) (eNo := N.outputAlphabet)
    (x := x) (s := s) (t := t) hM hN
  have hb : (x.length + 1) + (x.length + 1) + M.time.eval x.length + N.time.eval x.length +
      (s.length + 1) + (s.length + 1) ≤
      (Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
        Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    generalize M.time.eval x.length * B = W at *
    omega
  have hin : List.map ((Equiv.refl Bool :
      (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).Γ
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).k₀ ≃
      Bool).invFun) x = x := List.map_id _
  have key : ∀ l : List Bool, l = x →
      TM2OutputsInTime
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet) l
        (some (List.map N.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a))))
        ((Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
          Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length) := by
    rintro l rfl
    rw [henc]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

/- The composition machine. -/

namespace Cm

/- The composed machine. Stacks: the stacks of M, the stacks of N and one helper stack. -/

variable (M N : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : N.Γ N.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ (N.K ⊕ Unit)

abbrev LL : Type := M.Λ ⊕ (N.Λ ⊕ Bool)

abbrev VV : Type := M.σ × N.σ × Option Bool

abbrev GG : KK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' N.Γ (fun _ => Bool))

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def liftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftN q₁) (liftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

def prog : LL M N → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | Sum.inl l => liftM M N (M.m l)
  | Sum.inr (Sum.inl l) => liftN M N (N.m l)
  | Sum.inr (Sum.inr false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | Sum.inr (Sum.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl N.k₀)) (fun v => ei.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl N.main))

def Cmp : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := KK M N
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inr (Sum.inl N.k₁)
    Γ := GG M N
    Λ := LL M N
    main := Sum.inl M.main
    σ := VV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M N eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    ∀ k : KK M N, List (GG M N k)
  | Sum.inl k => SM k
  | Sum.inr (Sum.inl k) => SN k
  | Sum.inr (Sum.inr _) => a

variable {M N} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M N (Sum.inl k))) :
    Function.update (mk M N SM SN a) (Sum.inl k) v = mk M N (Function.update SM k v) SN a := by
  funext k'
  rcases k' with k' | k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma upd_N (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : N.K)
    (v : List (GG M N (Sum.inr (Sum.inl k)))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inl k)) v =
      mk M N SM (Function.update SN k v) a := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (v : List (GG M N (Sum.inr (Sum.inr ())))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inr ())) v = mk M N SM SN v := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma mk_nil : mk M N (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | k | k <;> rfl

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Cmp M N eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, N.initialState, none),
    mk M N c.stk (fun _ => []) []⟩

def liftCfgN (c : TM2.Cfg N.Γ N.Λ N.σ) : (Cmp M N eo ei).Cfg :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M.initialState, c.var, none),
    mk M N (fun _ => []) c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k))
    (a : List Bool) : (Cmp M N eo ei).Cfg :=
  ⟨some (Sum.inr (Sum.inr b)), (M.initialState, N.initialState, o), mk M N SM SN a⟩

/- Simulation of the first machine. -/

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M N q) (v, N.initialState, none) (mk M N S (fun _ => []) []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Cmp M N eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M N (M.m l)) (v, N.initialState, none)
      (mk M N S (fun _ => []) [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Cmp M N eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Cmp M N eo ei).step)^[n] ((Cmp M N eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

/- Simulation of the second machine. -/

lemma stepAux_liftN (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ) (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftN M N q) (M.initialState, v, none) (mk M N (fun _ => []) S []) =
      liftCfgN (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | load a q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftN (c : TM2.Cfg N.Γ N.Λ N.σ) :
    (Cmp M N eo ei).step (liftCfgN c) = (N.step c).map liftCfgN := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftN M N (N.m l)) (M.initialState, v, none)
      (mk M N (fun _ => []) S [])) = _
    rw [stepAux_liftN]
    rfl

lemma iterate_liftN (n : ℕ) (o : Option (TM2.Cfg N.Γ N.Λ N.σ)) :
    (flip bind (Cmp M N eo ei).step)^[n] (o.map liftCfgN) =
      ((flip bind N.step)^[n] o).map liftCfgN := by
  have hs : Function.Semiconj (Option.map (liftCfgN (M := M) (N := N) (eo := eo) (ei := ei)))
      (flip bind N.step) (flip bind (Cmp M N eo ei).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (N.step c).map liftCfgN = (Cmp M N eo ei).step (liftCfgN c)
      rw [step_liftN]
  exact ((hs.iterate_right n) o).symm

/- One step of each transfer phase. -/

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = c :: s) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) SN (eo c :: a)) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg true none (Function.update SM M.k₁ []) SN a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    (Cmp M N eo ei).step (cfg true o SM SN (c :: a)) =
      some (cfg true (some c) SM (Function.update SN N.k₀ (ei.symm c :: SN N.k₀)) a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N SM SN (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    (Cmp M N eo ei).step (cfg true o (fun _ => []) SN []) =
      some (liftCfgN ⟨some N.main, N.initialState, SN⟩) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N (fun _ => []) SN [])) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, liftCfgN]
  rfl

/- The two transfer phases. -/

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Cmp M N eo ei).step (cfg false o SM SN a)
      (some (cfg true none (Function.update SM M.k₁ []) SN ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM SN a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM SN a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    RIn (Cmp M N eo ei).step (cfg true o (fun _ => []) SN a)
      (some (liftCfgN ⟨some N.main, N.initialState,
        Function.update SN N.k₀ ((a.map ei.symm).reverse ++ SN N.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SN)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c (fun _ => []) SN a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

/- Initial and final configurations. -/

lemma initList_Cmp (s : List (M.Γ M.k₀)) :
    initList (Cmp M N eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M N) = Sum.inl M.k₀)) h
      · rfl
  · rfl
  · rfl

lemma initList_N (s : List (N.Γ N.k₀)) :
    liftCfgN (eo := eo) (ei := ei)
      ⟨some N.main, N.initialState, Function.update (fun _ => []) N.k₀ s⟩ =
      liftCfgN (eo := eo) (ei := ei) (initList N s) := by
  have : (initList N s) = ⟨some N.main, N.initialState, (initList N s).stk⟩ := rfl
  rw [this, initList_stk]

lemma haltList_Cmp (s : List (N.Γ N.k₁)) :
    liftCfgN (eo := eo) (ei := ei) (haltList N s) = haltList (Cmp M N eo ei) s := by
  simp only [liftCfgN, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inl k) : KK M N) = Sum.inr (Sum.inl N.k₁)))) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (cfg false none (haltList M out).stk (fun _ => []) [])) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  rw [initList_Cmp]
  exact iterate_liftM n (initList M s) (haltList M out) hn

lemma run_N {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (Cmp M N eo ei).step (liftCfgN (initList N s))
      (some (haltList (Cmp M N eo ei) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_liftN (M := M) (N := N) (eo := eo) (ei := ei) n (some (initList N s))
  change (flip bind (Cmp M N eo ei).step)^[n] (Option.map liftCfgN (some (initList N s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfgN) hn).trans ?_
  show some (liftCfgN (haltList N out)) = _
  rw [haltList_Cmp]

lemma transfer_run (out : List (M.Γ M.k₁)) :
    RIn (Cmp M N eo ei).step (cfg false none (haltList M out).stk (fun _ => []) [])
      (some (liftCfgN (initList N (List.map ei.symm (List.map eo out)))))
      ((out.length + 1) + (out.length + 1)) := by
  have h2 := mv1_run (eo := eo) (ei := ei) out none (haltList M out).stk (fun _ => []) []
    (haltList_stk_self M out)
  rw [haltList_stk_update] at h2
  have h3 := mv2_run (M := M) (eo := eo) (ei := ei) ((out.map eo).reverse ++ []) none
    (fun _ => [])
  have hcfg : (List.map ei.symm ((out.map eo).reverse ++ [])).reverse ++ [] =
      List.map ei.symm (List.map eo out) := by
    simp [List.map_reverse]
  rw [hcfg, initList_N] at h3
  have hlen : ((out.map eo).reverse ++ []).length = out.length := by simp
  rw [hlen] at h3
  exact h2.trans h3

/-- Composition of two machines: the composed machine computes the composite within the
sum of the time budgets. -/
lemma comp_run {s : List (M.Γ M.k₀)} {mid : List Bool} {out : List (N.Γ N.k₁)} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M s (some (List.map eo.symm mid)) T₁)
    (h₂ : TM2OutputsInTime N (List.map ei.symm mid) (some out) T₂) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (haltList (Cmp M N eo ei) out))
      (T₁ + ((mid.length + 1) + (mid.length + 1)) + T₂) := by
  have a1 := run_M (N := N) (eo := eo) (ei := ei) h₁
  have a2 := transfer_run (M := M) (N := N) (eo := eo) (ei := ei) (List.map eo.symm mid)
  have a3 := run_N (M := M) (eo := eo) (ei := ei) h₂
  have hmid : List.map eo (List.map eo.symm mid) = mid := by simp
  have hlen : (List.map eo.symm mid).length = mid.length := by simp
  rw [hmid, hlen] at a2
  exact (a1.trans a2).trans a3

end Cm

open Cm in
/-- Polynomial-time computable functions are closed under composition. -/
theorem comp_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : β → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M, hMfin⟩ := hf
  obtain ⟨N, hNfin⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := Cmp M.tm N.tm M.outputAlphabet N.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
              N.time.comp (Polynomial.X + M.time * Polynomial.C B)
            outputsFun := fun a => ?_ }, ?_⟩
  swap
  · rintro (k | (k | k))
    · exact hMfin k
    · exact hNfin k
    · exact (inferInstance : Finite Bool)
  have hM := M.outputsFun a
  have hN := N.outputsFun (f a)
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set y := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hy
  have hlen : y.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := comp_run (M := M.tm) (N := N.tm) (eo := M.outputAlphabet)
    (ei := N.inputAlphabet) (mid := y) hM hN
  have hb : M.time.eval x.length + ((y.length + 1) + (y.length + 1)) + N.time.eval y.length ≤
      (M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
        N.time.comp (Polynomial.X + M.time * Polynomial.C B)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have := eval_mono N.time hlen
    generalize M.time.eval x.length * B = W at *
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)


/- The first-projection machine: parse the first block of a pair, erase the rest, run M. -/

namespace Fs

/- The new machine. Stacks: `inl false` is the new input stack, `inl true` an auxiliary
stack, `inr k` the stack `k` of the simulated decider. -/

inductive Ph
  | parse
  | erase
  | move
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.parse, Ph.erase, Ph.move}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .parse =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr .parse)
        (.goto fun _ => Sum.inr .erase)
  | Sum.inr .erase =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr .erase)
        (.goto fun _ => Sum.inr .move)
  | Sum.inr .move =>
    .pop (Sum.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr .move)
        (.goto fun _ => Sum.inl M.main)

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Bool ⊕ M.K
    k₀ := Sum.inl false
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .parse
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (G M k)
  | Sum.inl false => i
  | Sum.inl true => a
  | Sum.inr k => S k

variable {M} {e}

lemma upd_inp (i a : List Bool) (i' : List (G M (Sum.inl false))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl false) i' = mk M i' a S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List (G M (Sum.inl true))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl true) a' = mk M i a' S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_inr (i a : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (G M (Sum.inr k))) :
    Function.update (mk M i a S) (Sum.inr k) v = mk M i a (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, none), mk M [] [] c.stk⟩

def cfg (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, o), mk M i a S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, none) (mk M [] [] S) = liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, none) (mk M [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

/- One step of each phase. -/

lemma step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (false :: rest) a S) = some (cfg .erase (some false) rest a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (false :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (true :: c :: rest) a S) =
      some (cfg .parse (some c) rest (c :: a) S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (true :: c :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o (b :: t) a S) = some (cfg .erase (some b) t a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o)
    (mk M (b :: t) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o [] a S) = some (cfg .move none [] a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o) (mk M [] a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] (c :: a) S) =
      some (cfg .move (some c) [] a
        (Function.update S M.k₀ (e.symm c :: S M.k₀))) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] (c :: a) S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] [] S) = some (liftCfg ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] [] S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

/- The three phases. -/

lemma parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
    (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .parse o (BitstringEncoding.delimit s ++ rest) a S)
      (some (cfg .erase (some false) rest (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact RIn.single (step_parse_false o rest a S)
  | cons c s ih =>
    have h1 := RIn.single (step_parse_true (M := M) (e := e) o c (BitstringEncoding.delimit s ++ rest) a S)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .erase o t a S) (some (cfg .move none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact RIn.single (step_erase_nil o a S)
  | cons b t ih =>
    have := RIn.trans (RIn.single (step_erase_cons (M := M) (e := e) o b t a S)) (ih (some b))
    simpa [Nat.add_comm] using this

lemma move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .move o [] a S)
      (some (liftCfg ⟨some M.main, M.initialState,
        Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_move_nil o S)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_move_cons (M := M) (e := e) o c a S)) (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

/- Initial and final configurations. -/

lemma initList_N (l : List Bool) :
    initList (N M e) l = cfg .parse none l [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · rfl

lemma initList_M (s : List (M.Γ M.k₀)) :
    liftCfg (e := e) ⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ =
      liftCfg (e := e) (initList M s) := by
  simp only [initList]
  congr 3
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_lift (s : List (M.Γ M.k₁)) : liftCfg (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp only [mk]
      split
      · split
        · rfl
        · rename_i hne
          exact absurd rfl hne
      · rename_i hne
        exact absurd trivial hne
    · simp only [mk, dif_neg h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ M.K) = Sum.inr M.k₁)) h
      · rfl

variable (M e) in
lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (e := e) (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_lift (M := M) (e := e) n (some (initList M s))
  change (flip bind (N M e).step)^[n] (Option.map liftCfg (some (initList M s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfg) hn).trans ?_
  show some (liftCfg (haltList M out)) = _
  rw [haltList_lift]

end Fs

open Fs in
/-- If f is computable in polynomial time, then so is the map sending a pair p to f p.1. -/
theorem comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M, hMfin⟩ := hf
  refine ⟨{ tm := N M.tm M.inputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }, ?_⟩
  swap
  · rintro (k | k)
    · exact (inferInstance : Finite Bool)
    · exact hMfin k
  set s := BitstringEncoding.bitEncode p.1 with hs
  set t := BitstringEncoding.bitEncode p.2 with ht
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃
      Bool).invFun) ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : RIn (N M.tm M.inputAlphabet).step (initList (N M.tm M.inputAlphabet) (BitstringEncoding.delimit s ++ t))
      (some (haltList (N M.tm M.inputAlphabet) (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))))
      ((s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length) := by
    rw [initList_N]
    have h1 := parse_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
    have h2 := erase_run (M := M.tm) (e := M.inputAlphabet) t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (M := M.tm) (e := M.inputAlphabet) (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M M.tm M.inputAlphabet (M.outputsFun p.1)
    have hcfg : (List.map M.inputAlphabet.symm (s.reverse ++ [])).reverse ++ [] =
        List.map M.inputAlphabet.invFun s := by
      simp [List.map_reverse]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact ((h1.trans h2).trans h3).trans h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


end Erdos78Pair

end

-- ===== part: While =====
section
open ComplexityTheory
open Turing Computability

namespace Erdos78While

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

-- The encoding of a pair (flag, state).

lemma enc_pair {α : Type} [BitstringEncoding α] (p : Bool × α) :
    (BitstringEncoding.toEncoding (α := Bool × α)).encode p =
      true :: p.1 :: false :: BitstringEncoding.bitEncode p.2 := rfl

-- The looping machine. Stacks: the stacks of M and one helper stack.
-- Labels: the labels of M, then: none = read the header of the output of M,
-- some false = move the output stack of M to the helper stack,
-- some true = move the helper stack to the input stack of M.

variable (M : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : M.Γ M.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ Unit

abbrev LL : Type := M.Λ ⊕ Option Bool

abbrev VV : Type := M.σ × Option Bool

abbrev GG : KK M → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ (fun _ => Bool)

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M) (LL M) (VV M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr none)

def prog : LL M → TM2.Stmt (GG M) (LL M) (VV M)
  | Sum.inl l => liftM M (M.m l)
  | Sum.inr none =>
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
      .branch (fun v => v.2 == some true)
        (.load (fun v => (v.1, none)) .halt)
        (.goto fun _ => Sum.inr (some false))
  | Sum.inr (some false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr ()) (fun v => v.2.getD false) <|
          .goto fun _ => Sum.inr (some false))
        (.goto fun _ => Sum.inr (some true))
  | Sum.inr (some true) =>
    .pop (Sum.inr ()) (fun v (o : Option Bool) => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl M.k₀) (fun v => ei.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr (some true))
        (.goto fun _ => Sum.inl M.main)

def Wh : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := KK M
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inl M.k₁
    Γ := GG M
    Λ := LL M
    main := Sum.inl M.main
    σ := VV M
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (a : List Bool) : ∀ k : KK M, List (GG M k)
  | Sum.inl k => SM k
  | Sum.inr _ => a

variable {M} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M (Sum.inl k))) :
    Function.update (mk M SM a) (Sum.inl k) v = mk M (Function.update SM k v) a := by
  funext k'
  rcases k' with k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (v : List (GG M (Sum.inr ()))) :
    Function.update (mk M SM a) (Sum.inr ()) v = mk M SM v := by
  funext k'
  rcases k' with k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]

-- Lifted configuration of M (helper stack empty, flag register empty).
def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Wh M eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr none) Sum.inl), (c.var, none), mk M c.stk []⟩

-- Configuration of the two transfer phases.
def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr (some b)), (M.initialState, o), mk M SM a⟩

-- Configuration just after M halted.
def post (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr none), (M.initialState, none), mk M SM []⟩

-- Halted configuration of the looping machine.
def fin (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨none, (M.initialState, none), mk M SM []⟩

-- Simulation of M.

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M q) (v, none) (mk M S []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Wh M eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M (M.m l)) (v, none) (mk M S [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Wh M eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Wh M eo ei).step)^[n] ((Wh M eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

-- The header-reading step.

lemma step_post_true (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = true) :
    (Wh M eo ei).step (post SM) = some (fin (Function.update SM M.k₁ s)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, fin, h, hc]
  rfl

lemma step_post_false (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = false) :
    (Wh M eo ei).step (post SM) =
      some (cfg false (some false) (Function.update SM M.k₁ s) []) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, cfg, h, hc]
  rfl

-- One step of each transfer phase.

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = c :: s) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg true none (Function.update SM M.k₁ []) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).step (cfg true o SM (c :: a)) =
      some (cfg true (some c) (Function.update SM M.k₀ (ei.symm c :: SM M.k₀)) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    (Wh M eo ei).step (cfg true o SM []) =
      some (liftCfgM ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, liftCfgM]
  rfl

-- The two transfer phases.

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Wh M eo ei).step (cfg false o SM a)
      (some (cfg true none (Function.update SM M.k₁ []) ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    RIn (Wh M eo ei).step (cfg true o SM a)
      (some (liftCfgM ⟨some M.main, M.initialState,
        Function.update SM M.k₀ ((a.map ei.symm).reverse ++ SM M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SM with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SM)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c SM a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

-- Initial and final configurations.

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma haltList_stk_upd (M : FinTM2) (s t : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ t = (haltList M t).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_Wh (s : List (M.Γ M.k₀)) :
    initList (Wh M eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₀)) h
      · rfl
  · rfl

lemma fin_haltList (s : List (M.Γ M.k₁)) :
    fin (eo := eo) (ei := ei) (haltList M s).stk = haltList (Wh M eo ei) s := by
  simp only [fin, haltList]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₁)) h
      · rfl
  · rfl

-- One round of the loop.

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (post (haltList M out).stk)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, iterate_liftM n (initList M s) (haltList M out) hn⟩

lemma round_true {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: true :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (haltList (Wh M eo ei) (List.map eo.symm r))) (T + 1) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: true :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm true :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_true (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd, fin_haltList] at a2
  exact a1.trans a2

lemma round_false {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: false :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (liftCfgM (initList M (List.map ei.symm r))))
      (T + 1 + ((r.length + 1) + (r.length + 1))) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: false :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm false :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_false (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd] at a2
  have a3 := mv1_run (eo := eo) (ei := ei) (List.map eo.symm r) (some false)
    (haltList M (List.map eo.symm r)).stk [] (haltList_stk_self M _)
  rw [haltList_stk_update] at a3
  have a4 := mv2_run (eo := eo) (ei := ei) ((List.map eo (List.map eo.symm r)).reverse ++ [])
    none (fun _ => [])
  have hcfg : (List.map ei.symm ((List.map eo (List.map eo.symm r)).reverse ++ [])).reverse ++ [] =
      List.map ei.symm r := by
    simp [List.map_reverse]
  have hinit : (⟨some M.main, M.initialState,
      Function.update (fun _ => []) M.k₀ (List.map ei.symm r)⟩ : TM2.Cfg M.Γ M.Λ M.σ) =
      initList M (List.map ei.symm r) := by
    have : initList M (List.map ei.symm r) =
        ⟨some M.main, M.initialState, (initList M (List.map ei.symm r)).stk⟩ := rfl
    rw [this, initList_stk]
  rw [hcfg, hinit] at a4
  have hlen1 : (List.map eo.symm r).length = r.length := by simp
  have hlen2 : ((List.map eo (List.map eo.symm r)).reverse ++ []).length = r.length := by simp
  rw [hlen1] at a3
  rw [hlen2] at a4
  exact (a1.trans a2).trans (a3.trans a4)

-- The whole loop, by induction on the number of rounds.

lemma loop_run {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (Mc : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := Bool × α)).encode F) (L : ℕ) (n : ℕ) :
    ∀ a : α,
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] a)).length ≤ L) →
      (∀ i < n, (F ((fun a => (F a).2)^[i] a)).1 = false) →
      (F ((fun a => (F a).2)^[n] a)).1 = true →
      RIn (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet).step
        (liftCfgM (initList Mc.tm
          (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))))
        (some (haltList (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet)
          (List.map Mc.outputAlphabet.symm
            (BitstringEncoding.bitEncode (F ((fun a => (F a).2)^[n] a)).2))))
        ((n + 1) * (Mc.time.eval L + 2 * L + 3)) := by
  induction n with
  | zero =>
    intro a hL _ htrue
    have h0 : (F a).1 = true := htrue
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 le_rfl
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: true :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_true (ei := Mc.inputAlphabet) hM
    have ht := eval_mono Mc.time hlen
    exact hr.mono (by omega)
  | succ n ih =>
    intro a hL hfalse htrue
    have h0 : (F a).1 = false := hfalse 0 (by omega)
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 (by omega)
    have hlen' : (BitstringEncoding.bitEncode (F a).2).length ≤ L := hL 1 (by omega)
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: false :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_false (ei := Mc.inputAlphabet) hM
    have hi := ih (F a).2 (fun i hi => hL (i + 1) (by omega))
      (fun i hi => hfalse (i + 1) (by omega)) htrue
    have ht := eval_mono Mc.time hlen
    have hmul : (n + 1 + 1) * (Mc.time.eval L + 2 * L + 3) =
        (n + 1) * (Mc.time.eval L + 2 * L + 3) + (Mc.time.eval L + 2 * L + 3) := by ring
    refine (hr.trans hi).mono ?_
    rw [hmul]
    generalize (n + 1) * (Mc.time.eval L + 2 * L + 3) = Y
    omega

end Erdos78While

open Erdos78While

-- Polynomial-time computable functions are closed under polynomially bounded
-- WHILE-iteration.
theorem Erdos78While.while_polyTime {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G := by
  obtain ⟨Mc, hMcfin⟩ := hF
  refine ⟨{ tm := Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet
            inputAlphabet := Mc.inputAlphabet
            outputAlphabet := Mc.outputAlphabet
            time := (pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)
            outputsFun := fun x => ?_ }, ?_⟩
  swap
  · rintro (k | k)
    · exact hMcfin k
    · exact (inferInstance : Finite Bool)
  exact Classical.choice (by
    obtain ⟨n, hn, hB, hfl, htr, hGx⟩ := hG x
    have hrun := loop_run F Mc (pB.eval (BitstringEncoding.bitEncode x).length) n x hB hfl htr
    rw [← initList_Wh, ← hGx] at hrun
    have hb : (n + 1) * (Mc.time.eval (pB.eval (BitstringEncoding.bitEncode x).length) +
        2 * pB.eval (BitstringEncoding.bitEncode x).length + 3) ≤
        ((pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)).eval
          (BitstringEncoding.bitEncode x).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)
end

-- ===== part: Prim1 =====
section
open ComplexityTheory
open Turing Computability

-- Toolkit facts on polynomial-time computability in the FinTM2 model:
-- second projection, constant functions and selection by a Boolean flag.
-- Mathlib has no closure lemmas for poly-time machines, so each machine is built by hand.
-- All machines have two stacks of bits: stack false is the main stack (input and output),
-- stack true is a scratch stack. The finite state is the last popped symbol.

namespace Erdos78Prim1

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

-- A two-stack machine over bits with label type L.

def mach (L : Type) [Fintype L] (main : L)
    (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := L
    main := main
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {L : Type} (l : Option L) (o : Option Bool) (i a : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) :=
  ⟨l, o, mk i a⟩

/-- The step function of a program, with the configuration type spelled out. -/
def stp {L : Type} (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) →
      Option (TM2.Cfg (fun _ : Bool => Bool) L (Option Bool)) :=
  TM2.step prog

section generic

variable {L : Type} [Fintype L] (main : L)
  (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool))

lemma initList_mach (l : List Bool) :
    initList (mach L main prog) l = cfg (some main) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_mach (l : List Bool) :
    haltList (mach L main prog) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

/-- A machine mapping encodings to encodings within a polynomial step budget gives IsPolyTime. -/
lemma polyTime_of_run {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (p : Polynomial ℕ)
    (h : ∀ x : α, RIn (stp prog)
      (cfg (some main) none (BitstringEncoding.bitEncode x) [])
      (some (cfg none none (BitstringEncoding.bitEncode (f x)) []))
      (p.eval (BitstringEncoding.bitEncode x).length)) :
    IsPolyTime f := by
  refine ⟨{ tm := mach L main prog
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p
            outputsFun := fun x => ?_ }, fun _ => (inferInstance : Finite Bool)⟩
  have key : ∀ l l' : List Bool, l = BitstringEncoding.bitEncode x →
      l' = BitstringEncoding.bitEncode (f x) →
      TM2OutputsInTime (mach L main prog) l (some l')
        (p.eval (BitstringEncoding.bitEncode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      have h' : RIn (mach L main prog).step
          (initList (mach L main prog) (BitstringEncoding.bitEncode x))
          (some (haltList (mach L main prog) (BitstringEncoding.bitEncode (f x))))
          (p.eval (BitstringEncoding.bitEncode x).length) := by
        rw [initList_mach, haltList_mach]
        exact h x
      obtain ⟨n, hle, he⟩ := h'
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ (List.map_id _) (List.map_id _)

end generic

lemma eval_X_add_one (n : ℕ) : (Polynomial.X + 1 : Polynomial ℕ).eval n = n + 1 := by
  simp

-- Second projection: pop the first self-delimiting block, keep the rest.

def progSnd : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => ())
        (.load (fun _ => none) <| .halt)

lemma step_snd_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (true :: c :: rest) a) =
      some (cfg (some ()) (some c) rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (true :: c :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma step_snd_false (o : Option Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (false :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma snd_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSnd) (cfg (some ()) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_snd_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_snd_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

/-- The second projection of a pair is computable in polynomial time. -/
theorem snd_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine polyTime_of_run () progSnd _ (Polynomial.X + 1) fun x => ?_
  have henc : BitstringEncoding.bitEncode x =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x.1) ++
        BitstringEncoding.bitEncode x.2 := rfl
  rw [henc, eval_X_add_one]
  refine (snd_run _ _ [] none).mono ?_
  simp only [List.length_append, BitstringEncoding.length_delimit]
  omega

-- Selection: the input is a flag and two blocks, the output is one of the blocks.
-- Labels: none reads the header; some (false, false) skips the first block and halts;
-- some (false, true) moves the payload of the first block to the scratch stack;
-- some (true, false) erases the rest of the input; some (true, true) pours the scratch
-- stack back on the main stack.

def progSel : Option (Bool × Bool) → TM2.Stmt (fun _ : Bool => Bool) (Option (Bool × Bool))
    (Option Bool)
  | none =>
    .pop false (fun _ o => o) <|
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, true))
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, false))
  | some (false, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => some (false, false))
        (.load (fun _ => none) <| .halt)
  | some (false, true) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <|
          .push true (fun v => v.getD false) <| .goto fun _ => some (false, true))
        (.goto fun _ => some (true, false))
  | some (true, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => some (true, false))
        (.goto fun _ => some (true, true))
  | some (true, true) =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some (true, true))
        (.load (fun _ => none) <| .halt)

lemma step_sel_hdr_true (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: true :: false :: rest) a) =
      some (cfg (some (some (false, true))) (some true) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: true :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_hdr_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: false :: false :: rest) a) =
      some (cfg (some (some (false, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: false :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, false))) (some c) rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, true))) (some c) rest (c :: a)) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_parse_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (false :: rest) a) =
      some (cfg (some (some (true, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o (c :: i) a) =
      some (cfg (some (some (true, false))) (some c) i a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk (c :: i) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_erase_nil (o : Option Bool) (a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o [] a) =
      some (cfg (some (some (true, true))) none [] a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk [] a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i (c :: a)) =
      some (cfg (some (some (true, true))) (some c) (c :: i) a) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i (c :: a))) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_pour_nil (o : Option Bool) (i : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i []) =
      some (cfg none none i []) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i [])) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma sel_skip_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, false))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_sel_skip_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_skip_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

lemma sel_parse_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, true))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg (some (some (true, false))) (some false) rest (s.reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing a o with
  | nil =>
    have := RIn.single (step_sel_parse_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_parse_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm]
      using this

lemma sel_erase_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, false))) o i a)
      (some (cfg (some (some (true, true))) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_sel_erase_nil o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_sel_erase_cons o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma sel_pour_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, true))) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_sel_pour_nil o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_sel_pour_cons o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma sel_run_true (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: true :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none s [])) (2 * s.length + t.length + 4) := by
  have h1 := RIn.single (step_sel_hdr_true none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_parse_run s t [] (some true)
  have h3 := sel_erase_run t (s.reverse ++ []) (some false)
  have h4 := sel_pour_run [] (s.reverse ++ []) none
  have h := ((h1.trans h2).trans h3).trans h4
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h
  exact h.mono (by omega)

lemma sel_run_false (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: false :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none t [])) (s.length + 2) := by
  have h1 := RIn.single (step_sel_hdr_false none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_skip_run s t [] (some false)
  exact (h1.trans h2).mono (by omega)

/-- Selecting one of two values by a Boolean flag is computable in polynomial time. -/
theorem sel_polyTime {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) := by
  refine polyTime_of_run none progSel _ (Polynomial.X + 1) fun x => ?_
  obtain ⟨flag, y, z⟩ := x
  have henc : BitstringEncoding.bitEncode (flag, y, z) =
      true :: flag :: false :: (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode z) := rfl
  rw [henc, eval_X_add_one]
  cases flag
  · refine (sel_run_false _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega
  · refine (sel_run_true _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega

-- Constant functions: erase the input, then push the fixed output in one step.

def pushAll {L : Type} : List Bool → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool) →
    TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)
  | [], q => q
  | b :: l, q => .push false (fun _ => b) (pushAll l q)

lemma stepAux_pushAll {L : Type} (w : List Bool)
    (q : TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (pushAll w q) v (mk i a) = TM2.stepAux q v (mk (w.reverse ++ i) a) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have h : TM2.stepAux (pushAll (b :: w) q) v (mk i a) =
        TM2.stepAux (pushAll w q) v (mk (b :: i) a) := by
      simp [pushAll, TM2.stepAux, mk, upd_main]
    rw [h, ih]
    simp [List.reverse_cons, List.append_assoc]

def progConst (w : List Bool) : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => ())
        (pushAll w (.load (fun _ => none) <| .halt))

lemma step_const_cons (w : List Bool) (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o (c :: i) a) =
      some (cfg (some ()) (some c) i a) := by
  show some (TM2.stepAux (progConst w ()) o (mk (c :: i) a)) = _
  simp [progConst, TM2.stepAux, mk, upd_main, cfg]

lemma step_const_nil (w : List Bool) (o : Option Bool) (a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o [] a) =
      some (cfg none none w.reverse a) := by
  show some (TM2.stepAux (progConst w ()) o (mk [] a)) = _
  have h : TM2.stepAux (progConst w ()) o (mk [] a) =
      TM2.stepAux (pushAll w (.load (fun _ => none) <| .halt)) none (mk [] a) := by
    simp [progConst, TM2.stepAux, mk, upd_main]
  rw [h, stepAux_pushAll]
  simp [TM2.stepAux, cfg]

lemma const_run (w i a : List Bool) (o : Option Bool) :
    RIn (stp (progConst w)) (cfg (some ()) o i a)
      (some (cfg none none w.reverse a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_const_nil w o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_const_cons w o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

/-- Constant functions are computable in polynomial time. -/
theorem const_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  refine polyTime_of_run () (progConst (BitstringEncoding.bitEncode c).reverse) _
    (Polynomial.X + 1) fun x => ?_
  rw [eval_X_add_one]
  have h := const_run (BitstringEncoding.bitEncode c).reverse (BitstringEncoding.bitEncode x)
    [] none
  rw [List.reverse_reverse] at h
  exact h

end Erdos78Prim1
end

-- ===== part: Prim2 =====
section
open ComplexityTheory
open Turing Computability

-- Toolkit: five basic bit operations on natural numbers are computable in polynomial time
-- (doubling, doubling plus one, halving, parity test, zero test).
-- Mathlib has no such lemmas, so one small generic machine is built by hand and used five times.
-- Two stacks: the main stack (input and output) and a scratch stack.
-- The machine pops the first input symbol and emits a short fixed list that depends on it.
-- In keep mode the rest of the input stays where it is and the run takes one step.
-- In drop mode the rest of the input is erased, and the emitted list (first written on the
-- scratch stack) is poured back on the main stack.

namespace Erdos78Prim2

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

-- The binary encoding of a natural number is its list of bits.

lemma encodeNat_eq_bits (n : ℕ) : (BitstringEncoding.toEncoding (α := ℕ)).encode n = Nat.bits n := rfl

lemma bits_eq_nil_iff (n : ℕ) : Nat.bits n = [] ↔ n = 0 := by
  constructor
  · intro h
    have h1 := Nat.size_eq_bits_len n
    rw [h] at h1
    exact Nat.size_eq_zero.mp h1.symm
  · rintro rfl
    simp

-- The machine. Stack false is the main stack, stack true the scratch stack.
-- Label none is the start, label some false the erase loop, label some true the pour loop.

abbrev St : Type := TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool)

/-- Push a fixed list on stack k, first element first. -/
def emit (k : Bool) : List Bool → St → St
  | [], q => q
  | b :: l, q => .push k (fun _ => b) (emit k l q)

/-- Run the statement selected by the current value of the register. -/
def onHead (body : Option Bool → St) : St :=
  .branch (fun v => v == none) (body none)
    (.branch (fun v => v == some true) (body (some true)) (body (some false)))

def prog (hd : Option Bool → List Bool) (keep : Bool) : Option Bool → St
  | none =>
    .pop false (fun _ o => o) <| onHead fun v =>
      cond keep (emit false (hd v).reverse (.load (fun _ => none) .halt))
        (emit true (hd v) (.goto fun _ => some false))
  | some false =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => some false)
        (.load (fun _ => none) <| .goto fun _ => some true)
  | some true =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some true)
        (.load (fun _ => none) <| .halt)

def N (hd : Option Bool → List Bool) (keep : Bool) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Option Bool
    main := none
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog hd keep }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {hd : Option Bool → List Bool} {keep : Bool} (l : Option (Option Bool))
    (o : Option Bool) (i a : List Bool) : (N hd keep).Cfg :=
  ⟨l, o, mk i a⟩

lemma stepAux_emit_main (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit false l q) v (mk i a) = TM2.stepAux q v (mk (l.reverse ++ i) a) := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_main, ih]
    simp [mk]

lemma stepAux_emit_aux (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit true l q) v (mk i a) = TM2.stepAux q v (mk i (l.reverse ++ a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_aux, ih]
    simp [mk]

lemma stepAux_onHead (body : Option Bool → St) (v : Option Bool)
    (S : ∀ k : Bool, List ((fun _ : Bool => Bool) k)) :
    TM2.stepAux (onHead body) v S = TM2.stepAux (body v) v S := by
  rcases v with _ | _ | _ <;> simp [onHead, TM2.stepAux]

variable (hd : Option Bool → List Bool) (keep : Bool)

-- One step from each label.

lemma step_start_keep (o : Option Bool) (l a : List Bool) :
    (N hd true).step (cfg (some none) o l a) =
      some (cfg none none (hd l.head? ++ l.tail) a) := by
  show some (TM2.stepAux (prog hd true none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_true]
  rw [upd_main, stepAux_emit_main]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_start_drop (o : Option Bool) (l a : List Bool) :
    (N hd false).step (cfg (some none) o l a) =
      some (cfg (some (some false)) l.head? l.tail ((hd l.head?).reverse ++ a)) := by
  show some (TM2.stepAux (prog hd false none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_false]
  rw [upd_main, stepAux_emit_aux]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o (c :: i) a) =
      some (cfg (some (some false)) (some c) i a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk (c :: i) a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o [] a) =
      some (cfg (some (some true)) none [] a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk [] a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i (c :: a)) =
      some (cfg (some (some true)) (some c) (c :: i) a) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma step_pour_nil (o : Option Bool) (i : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i []) = some (cfg none none i []) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i [])) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

-- The two loops.

lemma erase_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some false)) o i a)
      (some (cfg (some (some true)) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_erase_nil hd keep o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_erase_cons hd keep o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma pour_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some true)) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_pour_nil hd keep o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_pour_cons hd keep o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

-- Initial and final configurations.

lemma initList_N (l : List Bool) :
    initList (N hd keep) l = cfg (some none) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_N (l : List Bool) : haltList (N hd keep) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

/-- The list function computed by the machine. -/
def phi (hd : Option Bool → List Bool) (keep : Bool) (l : List Bool) : List Bool :=
  hd l.head? ++ cond keep l.tail []

/-- The whole run of the machine, with a linear step budget. -/
lemma full_run (l : List Bool) :
    RIn (N hd keep).step (initList (N hd keep) l)
      (some (haltList (N hd keep) (phi hd keep l)))
      (l.length + (hd l.head?).length + 3) := by
  rw [initList_N, haltList_N]
  cases keep with
  | true =>
    exact (RIn.single (step_start_keep hd none l [])).mono (by omega)
  | false =>
    have h1 := RIn.single (step_start_drop hd none l [])
    have h2 := erase_run hd false l.tail ((hd l.head?).reverse ++ []) l.head?
    have h3 := pour_run hd false [] ((hd l.head?).reverse ++ []) none
    have h := (h1.trans h2).trans h3
    simp only [List.append_nil, List.reverse_reverse] at h
    have h' : RIn (N hd false).step (cfg (some none) none l [])
        (some (cfg none none (phi hd false l) []))
        (1 + (l.tail.length + 1) + ((hd l.head?).reverse.length + 1)) := by
      simpa [phi] using h
    refine h'.mono ?_
    simp only [List.length_reverse, List.length_tail]
    omega

/-- A constant bounding the length of the emitted list. -/
def hdBound (hd : Option Bool → List Bool) : ℕ :=
  (hd none).length + (hd (some true)).length + (hd (some false)).length

lemma hd_le (o : Option Bool) : (hd o).length ≤ hdBound hd := by
  rcases o with _ | _ | _ <;> simp only [hdBound] <;> omega

/-- Any function that acts on encodings as phi does is computable in polynomial time. -/
theorem polyTime_of_phi {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (hd : Option Bool → List Bool) (keep : Bool)
    (h : ∀ a, (BitstringEncoding.toEncoding (α := β)).encode (f a) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode a)) :
    IsPolyTime f := by
  refine ⟨{ tm := N hd keep
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C (hdBound hd + 3)
            outputsFun := fun x => ?_ }, fun _ => (inferInstance : Finite Bool)⟩
  have hin : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α)).encode x) =
      (BitstringEncoding.toEncoding (α := α)).encode x := List.map_id _
  have hout : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₁ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := β)).encode (f x)) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) := by
    rw [h]; exact List.map_id _
  have hb : ((BitstringEncoding.toEncoding (α := α)).encode x).length +
      (hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?).length + 3 ≤
      (Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
        ((BitstringEncoding.toEncoding (α := α)).encode x).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have := hd_le hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?
    omega
  have key : ∀ l l' : List Bool, l = (BitstringEncoding.toEncoding (α := α)).encode x →
      l' = phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) →
      TM2OutputsInTime (N hd keep) l (some l')
        ((Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := α)).encode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := (full_run hd keep _).mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ hin hout

-- The five bit operations.

/-- Doubling is computable in polynomial time. -/
theorem double_polyTime : IsPolyTime (fun n : ℕ => 2 * n) := by
  refine polyTime_of_phi _ (fun o => o.elim [] (fun b => [false, b])) true (fun n => ?_)
  show (BitstringEncoding.toEncoding (α := ℕ)).encode (2 * n) = phi _ true ((BitstringEncoding.toEncoding (α := ℕ)).encode n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · rw [Nat.bit0_bits n hn]
    cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi]

/-- Doubling plus one is computable in polynomial time. -/
theorem doubleSucc_polyTime : IsPolyTime (fun n : ℕ => 2 * n + 1) := by
  refine polyTime_of_phi _ (fun o => o.elim [true] (fun b => [true, b])) true (fun n => ?_)
  show (BitstringEncoding.toEncoding (α := ℕ)).encode (2 * n + 1) = phi _ true ((BitstringEncoding.toEncoding (α := ℕ)).encode n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, Nat.bit1_bits]
  cases Nat.bits n <;> simp [phi]

/-- Halving (rounded down) is computable in polynomial time. -/
theorem half_polyTime : IsPolyTime (fun n : ℕ => n / 2) := by
  refine polyTime_of_phi _ (fun _ => []) true (fun n => ?_)
  show (BitstringEncoding.toEncoding (α := ℕ)).encode (n / 2) = phi _ true ((BitstringEncoding.toEncoding (α := ℕ)).encode n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, ← Nat.div2_val, Nat.div2_bits_eq_tail]
  simp [phi]

/-- The parity test is computable in polynomial time. -/
theorem odd_polyTime : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := by
  refine polyTime_of_phi _ (fun o => [o.getD false]) false (fun n => ?_)
  show [decide (n % 2 = 1)] = phi _ false ((BitstringEncoding.toEncoding (α := ℕ)).encode n)
  rw [encodeNat_eq_bits]
  have h1 : decide (n % 2 = 1) = n.bodd := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> simp
  have h2 : (Nat.bits n).head?.getD false = n.bodd := by
    rw [Nat.bodd_eq_bits_head]
    cases Nat.bits n <;> rfl
  simp [phi, h1, h2]

/-- The zero test is computable in polynomial time. -/
theorem isZero_polyTime : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  refine polyTime_of_phi _ (fun o => [o.isNone]) false (fun n => ?_)
  show [decide (n = 0)] = phi _ false ((BitstringEncoding.toEncoding (α := ℕ)).encode n)
  rw [encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi, hn]

end Erdos78Prim2
end

-- ===== part: Toolkit =====
section
open ComplexityTheory

/- Uniform names for the polynomial-time toolkit (all proved by hand-built machines). -/
namespace PT

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

theorem id' : IsPolyTime (fun a : α => a) := isPolyTime_id

theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) :=
  Erdos78Pair.comp_polyTime f g hf hg

theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) :=
  Erdos78Pair.pair_polyTime f g hf hg

theorem fst : IsPolyTime (Prod.fst : α × β → α) :=
  Erdos78Pair.comp_fst (fun a : α => a) isPolyTime_id

theorem snd : IsPolyTime (Prod.snd : α × β → β) := Erdos78Prim1.snd_polyTime

theorem const (c : β) : IsPolyTime (fun _ : α => c) := Erdos78Prim1.const_polyTime c

theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun a => if c a then f a else g a) :=
  comp (g := fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) Erdos78Prim1.sel_polyTime
    (pair hc (pair hf hg))

theorem double : IsPolyTime (fun n : ℕ => 2 * n) := Erdos78Prim2.double_polyTime
theorem doubleSucc : IsPolyTime (fun n : ℕ => 2 * n + 1) := Erdos78Prim2.doubleSucc_polyTime
theorem half : IsPolyTime (fun n : ℕ => n / 2) := Erdos78Prim2.half_polyTime
theorem odd : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := Erdos78Prim2.odd_polyTime
theorem isZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := Erdos78Prim2.isZero_polyTime

/-- Raw while-iteration closure. -/
theorem whileRaw (F : α → Bool × α) (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G :=
  Erdos78While.while_polyTime F hF pT pB G hG

/-- While-loop closure in cond/step form: repeat step while cond holds. -/
theorem loop (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧ G x = step^[n] x) :
    IsPolyTime G := by
  have hF : IsPolyTime (fun a : α => (!cond a, if cond a then step a else a)) :=
    pair (comp (g := fun b : Bool => !b)
      (ite (c := fun b : Bool => b) (f := fun _ => false) (g := fun _ => true) id' (const false)
        (const true) |> fun h => by simpa using h) hc) (ite hc hs id')
  refine whileRaw (fun a : α => (!cond a, if cond a then step a else a)) hF pT pB G ?_
  intro x
  obtain ⟨n, hn, hsz, hct, hcf, hGx⟩ := hG x
  have hit : ∀ i ≤ n, (fun a : α => if cond a then step a else a)^[i] x = step^[i] x := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      simp [hct i (by omega)]
  refine ⟨n, hn, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hit i hi
    simp only at this ⊢
    rw [this]
    exact hsz i hi
  · intro i hi
    have := hit i hi.le
    simp only at this ⊢
    rw [this]
    simp [hct i hi]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf, hGx]

/-- The binary arithmetic facts used by the programs (proved in Erdos78_avoid_Arith). -/
structure ArithFacts : Prop where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  log2 : IsPolyTime (fun n : ℕ => Nat.log2 n)
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
  shiftRight : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
  lowBits : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2)

end PT
end

-- ===== part: Arith1 =====
section
open ComplexityTheory

-- Binary arithmetic on natural numbers is polynomial-time computable.
-- Everything is functional programming on top of the toolkit: four while-loops
-- (pour, bit-serial, bit count, shift) plus invariants and size bounds.
namespace Erdos78Arith1

open BitstringEncoding

-- Fuel-driven while loops

/-- Repeat step while cond holds, at most the given number of times. -/
def whileFuel {α : Type} (cond : α → Bool) (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if cond x then whileFuel cond step k (step x) else x

/-- The while loop, with the measure as fuel. -/
def W {α : Type} (cond : α → Bool) (step : α → α) (μ : α → ℕ) (x : α) : α := whileFuel cond step (μ x) x

section loops

variable {α : Type} {cond : α → Bool} {step : α → α} {μ : α → ℕ}

theorem whileFuel_succ_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step (k + 1) x = whileFuel cond step k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ¬ cond x = true := by
      intro h
      have := hμ x h
      omega
    simp [whileFuel, hc]
  | succ k ih =>
    intro x hx
    by_cases hc : cond x = true
    · have := hμ x hc
      show (if cond x then whileFuel cond step (k + 1) (step x) else x)
        = (if cond x then whileFuel cond step k (step x) else x)
      rw [ih (step x) (by omega)]
    · simp [whileFuel, hc]

theorem whileFuel_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step k x = whileFuel cond step (μ x) x := by
  intro k x hx
  induction k, hx using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [whileFuel_succ_eq hμ k x hk, ih]

theorem W_unfold (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    W cond step μ x = if cond x then W cond step μ (step x) else x := by
  unfold W
  by_cases hc : cond x = true
  · have h1 := hμ x hc
    obtain ⟨m, hm⟩ : ∃ m, μ x = m + 1 := ⟨μ x - 1, by omega⟩
    rw [hm]
    show (if cond x then whileFuel cond step m (step x) else x) = _
    rw [if_pos hc, if_pos hc, whileFuel_eq hμ m (step x) (by omega)]
  · rw [if_neg hc]
    cases μ x with
    | zero => rfl
    | succ m =>
      show (if cond x then whileFuel cond step m (step x) else x) = x
      rw [if_neg hc]

theorem W_induction (hμ : ∀ a, cond a = true → μ (step a) < μ a) {motive : α → Prop}
    (h : ∀ x, (cond x = true → motive (step x)) → motive x) (x : α) : motive x := by
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    exact h x (fun hc => ih (μ (step x)) (by have := hμ x hc; omega) (step x) rfl)

theorem W_iter (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    ∃ n, n ≤ μ x ∧ (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x := by
  refine W_induction (μ := μ) hμ (motive := fun x => ∃ n, n ≤ μ x ∧
    (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x) ?_ x
  intro x ih
  by_cases hc : cond x = true
  · obtain ⟨n, hn, h1, h2, h3⟩ := ih hc
    refine ⟨n + 1, by have := hμ x hc; omega, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hc
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]
      exact h2
    · rw [W_unfold hμ, if_pos hc, Function.iterate_succ_apply]
      exact h3
  · refine ⟨0, Nat.zero_le _, by intro i hi; omega, by simpa using hc, ?_⟩
    rw [W_unfold hμ, if_neg hc]
    rfl

end loops

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Encoding lengths

/-- Encoding length. -/
def len (a : α) : ℕ := (bitEncode a).length

theorem len_nat (n : ℕ) : len n = Nat.size n := Nat.size_eq_bits_len n

theorem len_bool (b : Bool) : len b = 1 := rfl

theorem len_pair (a : α) (b : β) : len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]

theorem size_half {n : ℕ} (h : n ≠ 0) : Nat.size (n / 2) + 1 = Nat.size n := by
  have h1 := Nat.size_bit (b := n.bodd) (n := n.div2) (by rw [Nat.bit_bodd_div2]; exact h)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at h1
  omega

theorem size_half_le (n : ℕ) : Nat.size (n / 2) ≤ Nat.size n :=
  Nat.size_le_size (Nat.div_le_self n 2)

theorem size_le_succ {m n : ℕ} (h : m ≤ 2 * n + 1) : Nat.size m ≤ Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

-- Generic helpers

theorem of_eq {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

theorem bool3 (g : Bool → Bool → Bool → Bool) {x y z : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime (fun a => g (x a) (y a) (z a)) := by
  refine of_eq (PT.ite hx
    (PT.ite hy
      (PT.ite hz (PT.const (g true true true)) (PT.const (g true true false)))
      (PT.ite hz (PT.const (g true false true)) (PT.const (g true false false))))
    (PT.ite hy
      (PT.ite hz (PT.const (g false true true)) (PT.const (g false true false)))
      (PT.ite hz (PT.const (g false false true)) (PT.const (g false false false))))) ?_
  intro a
  cases x a <;> cases y a <;> cases z a <;> simp

theorem bool2 (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime (fun a => g (x a) (y a)) :=
  bool3 (fun a b _ => g a b) hx hy (PT.const true)

theorem bool1 (g : Bool → Bool) {x : α → Bool} (hx : IsPolyTime x) :
    IsPolyTime (fun a => g (x a)) :=
  bool3 (fun a _ _ => g a) hx (PT.const true) (PT.const true)

-- The loop closure

/-- The loop closure in the form used below: a measure bounded by the encoding length that
  drops each round, and a state that grows by at most a constant each round. -/
theorem loopW (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (μ : α → ℕ) (c : ℕ) (hμ : ∀ a, cond a = true → μ (step a) < μ a)
    (hT : ∀ x, μ x ≤ len x) (hlen : ∀ a, cond a = true → len (step a) ≤ len a + c) :
    IsPolyTime (W cond step μ) := by
  refine PT.loop cond step hc hs Polynomial.X (Polynomial.C (c + 1) * Polynomial.X) _ ?_
  intro x
  obtain ⟨n, hn, h1, h2, h3⟩ := W_iter hμ x
  have hnx : n ≤ len x := hn.trans (hT x)
  refine ⟨n, by simpa [len] using hnx, ?_, h1, h2, h3⟩
  have key : ∀ i ≤ n, len (step^[i] x) ≤ len x + c * i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h5 := hlen _ (h1 i (by omega))
      have h6 := ih (by omega)
      rw [Nat.mul_succ]
      omega
  intro i hi
  have h7 := key i hi
  have h4 : c * i ≤ c * len x := Nat.mul_le_mul_left _ (hi.trans hnx)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  show len (step^[i] x) ≤ (c + 1) * len x
  rw [Nat.succ_mul]
  omega

-- Pushing a bit on a number, and pouring a sentinel stack into an accumulator

/-- Append a bit at the low end. -/
def push (b : Bool) (s : ℕ) : ℕ := if b then 2 * s + 1 else 2 * s

theorem push_pt {b : α → Bool} {s : α → ℕ} (hb : IsPolyTime b) (hs : IsPolyTime s) :
    IsPolyTime (fun a => push (b a) (s a)) :=
  PT.ite hb (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hs)
    (PT.comp (g := fun n : ℕ => 2 * n) PT.double hs)

theorem push_eq (b : Bool) (s : ℕ) : push b s = 2 * s + b.toNat := by
  cases b <;> simp [push]

theorem push_div (b : Bool) (s : ℕ) : push b s / 2 = s := by
  cases b <;> simp [push]
  omega

theorem push_odd (b : Bool) (s : ℕ) : decide (push b s % 2 = 1) = b := by
  cases b <;> simp [push]

theorem push_ne_zero (b : Bool) {s : ℕ} (h : s ≠ 0) : push b s ≠ 0 := by
  rw [push_eq]
  omega

theorem size_push_le (b : Bool) (s : ℕ) : Nat.size (push b s) ≤ Nat.size s + 1 := by
  apply size_le_succ
  rw [push_eq]
  cases b <;> simp

/-- Pour loop guard: the stack still has a bit above the sentinel. -/
def pcond (x : ℕ × ℕ) : Bool := !decide (x.2 / 2 = 0)

/-- Pour loop body: move the low bit of the stack to the low end of the accumulator. -/
def pstep (x : ℕ × ℕ) : ℕ × ℕ := (push (decide (x.2 % 2 = 1)) x.1, x.2 / 2)

/-- Pour loop measure. -/
def pmu (x : ℕ × ℕ) : ℕ := Nat.size x.2

theorem pour_dec : ∀ a, pcond a = true → pmu (pstep a) < pmu a := by
  rintro ⟨r, s⟩ h
  have hs : s ≠ 0 := by
    rintro rfl
    simp [pcond] at h
  have := size_half hs
  show Nat.size (s / 2) < Nat.size s
  omega

/-- The pour loop. -/
def pourW : ℕ × ℕ → ℕ × ℕ := W pcond pstep pmu

theorem pour_pt : IsPolyTime pourW := by
  refine loopW pcond pstep ?_ ?_ pmu 2 pour_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero (PT.comp PT.half PT.snd))
  · exact PT.pair (push_pt (PT.comp PT.odd PT.snd) PT.fst) (PT.comp PT.half PT.snd)
  · rintro ⟨r, s⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size s ≤ _
    omega
  · rintro ⟨r, s⟩ _
    show len (push (decide (s % 2 = 1)) r, s / 2) ≤ len (r, s) + 2
    rw [len_pair, len_pair, len_nat, len_nat, len_nat, len_nat]
    have h1 := size_push_le (decide (s % 2 = 1)) r
    have h2 := size_half_le s
    omega

/-- Pour the stack s (sentinel on top) into the accumulator r. -/
def P (r s : ℕ) : ℕ := (pourW (r, s)).1

theorem P_pt {r s : α → ℕ} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime (fun a => P (r a) (s a)) :=
  PT.comp PT.fst (PT.comp pour_pt (PT.pair hr hs))

theorem P_one (r : ℕ) : P r 1 = r := by
  unfold P pourW
  rw [W_unfold pour_dec]
  simp [pcond]

theorem P_push (r : ℕ) (b : Bool) {s : ℕ} (h : s ≠ 0) : P r (push b s) = P (push b r) s := by
  unfold P pourW
  rw [W_unfold pour_dec]
  have hc : pcond (r, push b s) = true := by simp [pcond, push_div, h]
  rw [if_pos hc]
  simp [pstep, push_div, push_odd]

-- The bit-serial loop

/-- Guard: one of the two numbers still has bits. -/
def scond (x : (ℕ × ℕ) × (Bool × ℕ)) : Bool := !(decide (x.1.1 = 0) && decide (x.1.2 = 0))

/-- Body: consume the low bits of both numbers, update the carry, push the output bit. -/
def sstep (out next : Bool → Bool → Bool → Bool) (x : (ℕ × ℕ) × (Bool × ℕ)) :
    (ℕ × ℕ) × (Bool × ℕ) :=
  ((x.1.1 / 2, x.1.2 / 2),
    (next (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1,
      push (out (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1) x.2.2))

/-- Measure: total number of bits left. -/
def smu (x : (ℕ × ℕ) × (Bool × ℕ)) : ℕ := Nat.size x.1.1 + Nat.size x.1.2

theorem ser_dec (out next : Bool → Bool → Bool → Bool) :
    ∀ a, scond a = true → smu (sstep out next a) < smu a := by
  rintro ⟨⟨a, b⟩, c, s⟩ h
  show Nat.size (a / 2) + Nat.size (b / 2) < Nat.size a + Nat.size b
  have h1 := size_half_le a
  have h2 := size_half_le b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      simp [scond, ha] at h
    have := size_half hb
    omega
  · have := size_half ha
    omega

/-- The bit-serial loop. -/
def serW (out next : Bool → Bool → Bool → Bool) : (ℕ × ℕ) × (Bool × ℕ) → (ℕ × ℕ) × (Bool × ℕ) :=
  W scond (sstep out next) smu

theorem ser_pt (out next : Bool → Bool → Bool → Bool) : IsPolyTime (serW out next) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.1) := PT.comp PT.fst PT.fst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.2) := PT.comp PT.snd PT.fst
  have hc : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.1) := PT.comp PT.fst PT.snd
  have hs : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.2) := PT.comp PT.snd PT.snd
  refine loopW scond (sstep out next) ?_ ?_ smu 1 (ser_dec out next) ?_ ?_
  · exact bool2 (fun p q => !(p && q)) (PT.comp PT.isZero ha) (PT.comp PT.isZero hb)
  · exact PT.pair (PT.pair (PT.comp PT.half ha) (PT.comp PT.half hb))
      (PT.pair (bool3 next (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc)
        (push_pt (bool3 out (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc) hs))
  · rintro ⟨⟨a, b⟩, c, s⟩
    rw [len_pair, len_pair, len_nat, len_nat]
    show Nat.size a + Nat.size b ≤ _
    omega
  · rintro ⟨⟨a, b⟩, c, s⟩ _
    show len ((a / 2, b / 2), (next (decide (a % 2 = 1)) (decide (b % 2 = 1)) c,
      push (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s)) ≤ len ((a, b), (c, s)) + 1
    simp only [len_pair, len_nat, len_bool]
    have h1 := size_push_le (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s
    have h2 := size_half_le a
    have h3 := size_half_le b
    omega

-- Addition

/-- Sum bit. -/
def bxor3 (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

/-- Carry out of a full adder. -/
def bmaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Borrow out of a full subtractor. -/
def bbor (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem add_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bmaj) (motive := fun x => x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs
  have hs' : s ≠ 0 := hs
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bmaj)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs')
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 + b / 2 + (bmaj (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a + b + c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bmaj] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    show P 0 (push c s) = P (0 + 0 + c.toNat) s
    rw [P_push _ _ hs', push_eq]

theorem add_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bmaj (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bmaj) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (push (serW bxor3 bmaj (p, (false, 1))).2.1
      (serW bxor3 bmaj (p, (false, 1))).2.2)) :=
    P_pt (PT.const 0) (push_pt (PT.comp PT.fst (PT.comp PT.snd h1))
      (PT.comp PT.snd (PT.comp PT.snd h1)))
  refine of_eq h2 ?_
  intro p
  have := (add_spec (p, (false, 1)) (by simp)).2
  rw [this, P_one]
  simp

theorem succ_pt : IsPolyTime (fun n : ℕ => n + 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 + p.2) add_polyTime (PT.pair PT.id' (PT.const 1))

-- Comparison and truncated subtraction

theorem lt_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ),
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat) := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x =>
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat)) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc, ih hc]
    show decide (a / 2 < b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      = decide (a < b + c.toNat)
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rw [decide_eq_decide]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    show c = decide (0 < 0 + c.toNat)
    cases c <;> simp

theorem sub_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 → x.1.2 + x.2.1.toNat ≤ x.1.1 →
    (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x => x.2.2 ≠ 0 →
    x.1.2 + x.2.1.toNat ≤ x.1.1 → (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs hle
  have hs' : s ≠ 0 := hs
  have hle' : b + c.toNat ≤ a := hle
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  have ea := Nat.div_add_mod a 2
  have eb := Nat.div_add_mod b 2
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    have hle2 : b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat ≤ a / 2 := by
      revert hle'
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        cases c <;> simp [ha, hb, bbor] <;> omega
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs') hle2
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 - b / 2 - (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a - b - c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    revert hle' hle2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    have hc0 : c = false := by
      revert hle'
      cases c <;> simp
    subst hc0
    rfl

theorem lt_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => (serW bxor3 bbor (p, (false, 1))).2.1) :=
    PT.comp PT.fst (PT.comp PT.snd h1)
  refine of_eq h2 ?_
  intro p
  rw [lt_spec]
  simp

theorem sub_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp PT.snd h1))
  have h3 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 < p.2) then 0
      else P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    PT.ite lt_polyTime (PT.const 0) h2
  refine of_eq h3 ?_
  intro p
  by_cases h : p.1 < p.2
  · simp [h]
    omega
  · have := (sub_spec (p, (false, 1)) (by simp) (by simp; omega)).2
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [this, P_one]
    simp

theorem eq_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have hswap : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
    PT.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) lt_polyTime (PT.pair PT.snd PT.fst)
  refine of_eq (bool2 (fun x y => !x && !y) lt_polyTime hswap) ?_
  intro p
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h2 : ¬ p.2 < p.1 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]
  · simp [h]
  · have h2 : ¬ p.1 < p.2 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]

theorem pred_pt : IsPolyTime (fun n : ℕ => n - 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 - p.2) sub_polyTime (PT.pair PT.id' (PT.const 1))

-- Bit length and binary logarithm

/-- Guard of the counting loop. -/
def zcond (x : ℕ × ℕ) : Bool := !decide (x.1 = 0)

/-- Body of the counting loop: halve and count. -/
def zstep (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2, x.2 + 1)

/-- Measure of the counting loop. -/
def zmu (x : ℕ × ℕ) : ℕ := Nat.size x.1

theorem z_dec : ∀ a, zcond a = true → zmu (zstep a) < zmu a := by
  rintro ⟨n, k⟩ h
  have hn : n ≠ 0 := by simpa [zcond] using h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem z_pt : IsPolyTime (W zcond zstep zmu) := by
  refine loopW zcond zstep ?_ ?_ zmu 1 z_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero PT.fst)
  · exact PT.pair (PT.comp PT.half PT.fst) (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  · rintro ⟨n, k⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨n, k⟩ _
    show len (n / 2, k + 1) ≤ len (n, k) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (k + 1) ≤ Nat.size k + 1 := size_le_succ (by omega)
    omega

theorem z_spec : ∀ x : ℕ × ℕ, (W zcond zstep zmu x).2 = x.2 + Nat.size x.1 := by
  intro x
  refine W_induction z_dec (motive := fun x =>
    (W zcond zstep zmu x).2 = x.2 + Nat.size x.1) ?_ x
  rintro ⟨n, k⟩ ih
  rw [W_unfold z_dec]
  by_cases hc : zcond (n, k) = true
  · rw [if_pos hc, ih hc]
    have hn : n ≠ 0 := by simpa [zcond] using hc
    have := size_half hn
    show k + 1 + Nat.size (n / 2) = k + Nat.size n
    omega
  · rw [if_neg hc]
    have hn : n = 0 := by simpa [zcond] using hc
    subst hn
    simp

theorem size_pt : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h : IsPolyTime (fun n : ℕ => (W zcond zstep zmu (n, 0)).2) :=
    PT.comp PT.snd (PT.comp z_pt (PT.pair PT.id' (PT.const 0)))
  refine of_eq h ?_
  intro n
  rw [z_spec]
  simp

theorem log2_eq (n : ℕ) : Nat.log2 n = Nat.size n - 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [Nat.log2_eq_log_two]
    have h1 : Nat.size n ≤ Nat.log 2 n + 1 := by
      rw [Nat.size_le]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : Nat.log 2 n < Nat.size n := by
      rw [Nat.lt_size]
      exact Nat.pow_log_le_self 2 hn
    omega

theorem log2_polyTime : IsPolyTime (fun n : ℕ => Nat.log2 n) := by
  refine of_eq (PT.comp (g := fun n : ℕ => n - 1) pred_pt size_pt) ?_
  intro n
  rw [log2_eq]

-- Shifts, bit tests and low bits

/-- Guard of the shift loop: bits left and shift count left. -/
def hcond (x : (ℕ × ℕ) × ℕ) : Bool := !(decide (x.1.1 = 0) || decide (x.1.2 = 0))

/-- Body of the shift loop: drop the low bit, count down, remember the bit. -/
def hstep (x : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((x.1.1 / 2, x.1.2 - 1), push (decide (x.1.1 % 2 = 1)) x.2)

/-- Measure of the shift loop. -/
def hmu (x : (ℕ × ℕ) × ℕ) : ℕ := Nat.size x.1.1

theorem h_dec : ∀ a, hcond a = true → hmu (hstep a) < hmu a := by
  rintro ⟨⟨n, i⟩, s⟩ h
  have hn : n ≠ 0 := by
    rintro rfl
    simp [hcond] at h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem h_pt : IsPolyTime (W hcond hstep hmu) := by
  have hn : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := PT.comp PT.fst PT.fst
  have hi : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := PT.comp PT.snd PT.fst
  refine loopW hcond hstep ?_ ?_ hmu 1 h_dec ?_ ?_
  · exact bool2 (fun p q => !(p || q)) (PT.comp PT.isZero hn) (PT.comp PT.isZero hi)
  · exact PT.pair (PT.pair (PT.comp PT.half hn) (PT.comp (g := fun n : ℕ => n - 1) pred_pt hi))
      (push_pt (PT.comp PT.odd hn) PT.snd)
  · rintro ⟨⟨n, i⟩, s⟩
    rw [len_pair, len_pair, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨⟨n, i⟩, s⟩ _
    show len ((n / 2, i - 1), push (decide (n % 2 = 1)) s) ≤ len ((n, i), s) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (i - 1) ≤ Nat.size i := Nat.size_le_size (Nat.sub_le i 1)
    have h3 := size_push_le (decide (n % 2 = 1)) s
    omega

theorem h_spec : ∀ x : (ℕ × ℕ) × ℕ, (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2) := by
  intro x
  refine W_induction h_dec (motive := fun x =>
    (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2)) ?_ x
  rintro ⟨⟨n, i⟩, s⟩ ih
  rw [W_unfold h_dec]
  by_cases hc : hcond ((n, i), s) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc
    have hni : n ≠ 0 ∧ i ≠ 0 := by simpa [hcond] using hc
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : n / 2 / 2 ^ j = n / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have e2 : push (decide (n % 2 = 1)) (n / 2 % 2 ^ j) = n % 2 ^ (j + 1) := by
      rw [push_eq, pow_succ', Nat.mod_mul]
      have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
      omega
    refine ⟨h1.trans e1, ?_⟩
    intro hs
    have hs' : s ≠ 0 := hs
    obtain ⟨h3, h4⟩ := h2 (push_ne_zero _ hs')
    refine ⟨h3, h4.trans ?_⟩
    show P (n / 2 % 2 ^ j) (push (decide (n % 2 = 1)) s) = P (n % 2 ^ (j + 1)) s
    rw [P_push _ _ hs', e2]
  · rw [if_neg hc]
    have hni : n = 0 ∨ i = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hc (by simp [hcond, hcon.1, hcon.2])
    rcases hni with rfl | rfl
    · simp
    · simp [Nat.mod_one]

theorem shiftRight_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => (W hcond hstep hmu (p, 1)).1.1) :=
    PT.comp PT.fst (PT.comp PT.fst (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  exact (h_spec (p, 1)).1

theorem testBit_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  refine of_eq (PT.comp (g := fun n : ℕ => decide (n % 2 = 1)) PT.odd shiftRight_polyTime) ?_
  intro p
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem lowBits_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => P 0 (W hcond hstep hmu (p, 1)).2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  have := ((h_spec (p, 1)).2 (by simp)).2
  rw [this, P_one]

end Erdos78Arith1
end

-- ===== part: Arith2 =====
section
open ComplexityTheory

/- Multiplication, division and remainder of binary naturals are polynomial-time computable,
  given addition, subtraction and comparison. Pure functional programming over the toolkit. -/
namespace Erdos78Arith2

/- Size bookkeeping. -/

theorem len_nat (n : ℕ) : (BitstringEncoding.bitEncode n).length = Nat.size n := Nat.size_eq_bits_len n

theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (BitstringEncoding.bitEncode (a, b)).length =
      2 * (BitstringEncoding.bitEncode a).length + 1 + (BitstringEncoding.bitEncode b).length := by
  show (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
    BitstringEncoding.bitEncode b).length = _
  simp [BitstringEncoding.length_delimit]

theorem size_mul_pow (a i : ℕ) : Nat.size (a * 2 ^ i) ≤ Nat.size a + i := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem size_div_pow (b i : ℕ) : Nat.size (b / 2 ^ i) ≤ Nat.size b :=
  Nat.size_le_size (Nat.div_le_self _ _)

/- A loop driven by a counter that is halved every round: it runs exactly as many rounds as the
  counter has bits. -/
theorem counterLoop {α : Type} [BitstringEncoding α] (step : α → α) (cnt : α → ℕ)
    (hs : IsPolyTime step) (hc : IsPolyTime cnt) (hcnt : ∀ x, cnt (step x) = cnt x / 2)
    (pB : Polynomial ℕ)
    (hT : ∀ x, Nat.size (cnt x) ≤ (BitstringEncoding.bitEncode x).length)
    (hB : ∀ x i, i ≤ Nat.size (cnt x) →
      (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) :
    IsPolyTime (fun x => step^[Nat.size (cnt x)] x) := by
  have hiter : ∀ x i, cnt (step^[i] x) = cnt x / 2 ^ i := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', hcnt, ih, Nat.div_div_eq_div_mul, pow_succ]
  have hcond : IsPolyTime (fun x : α => if decide (cnt x = 0) then false else true) :=
    PT.ite (PT.comp PT.isZero hc) (PT.const false) (PT.const true)
  refine PT.loop _ step hcond hs Polynomial.X pB _ ?_
  intro x
  refine ⟨Nat.size (cnt x), ?_, hB x, ?_, ?_, rfl⟩
  · simpa using hT x
  · intro i hi
    have h2 : 2 ^ i ≤ cnt x := Nat.lt_size.1 hi
    have h3 : cnt x / 2 ^ i ≠ 0 := (Nat.div_pos h2 (by positivity)).ne'
    simp [hiter, h3]
  · have h3 : cnt x / 2 ^ Nat.size (cnt x) = 0 := Nat.div_eq_of_lt (Nat.lt_size_self _)
    simp [hiter, h3]

/- Multiplication by shift-and-add. State (a, b, acc). -/

def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * s.1, s.2.1 / 2, if decide (s.2.1 % 2 = 1) then s.2.2 + s.1 else s.2.2)

theorem mulStep_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime mulStep :=
  PT.pair (PT.comp PT.double PT.fst)
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.ite (PT.comp PT.odd (PT.comp PT.fst PT.snd))
        (PT.comp hadd (PT.pair (PT.comp PT.snd PT.snd) PT.fst)) (PT.comp PT.snd PT.snd)))

theorem mulStep_iter (a b acc i : ℕ) :
    mulStep^[i] (a, b, acc) = (a * 2 ^ i, b / 2 ^ i, acc + a * (b % 2 ^ i)) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : 2 * (a * 2 ^ i) = a * 2 ^ (i + 1) := by ring
    have h2 : b / 2 ^ i / 2 = b / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have h3 : b % 2 ^ (i + 1) = b % 2 ^ i + 2 ^ i * (b / 2 ^ i % 2) := Nat.mod_pow_succ
    have h4 : b / 2 ^ i % 2 = 0 ∨ b / 2 ^ i % 2 = 1 := by omega
    simp only [mulStep, h1, h2, h3]
    rcases h4 with h | h
    · simp [h]
    · simp [h]; ring

theorem mulLoop_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ => mulStep^[Nat.size s.2.1] s) := by
  refine counterLoop mulStep (fun s => s.2.1) (mulStep_polyTime hadd) (PT.comp PT.fst PT.snd)
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨a, b, acc⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨a, b, acc⟩ i hi
    rw [mulStep_iter]
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 := size_mul_pow a i
    have h2 := size_div_pow b i
    have h3 : Nat.size (acc + a * (b % 2 ^ i)) ≤ Nat.size acc + Nat.size a + i + 1 := by
      rw [Nat.size_le]
      have e1 : acc < 2 ^ Nat.size acc := Nat.lt_size_self acc
      have e2 : a * (b % 2 ^ i) < 2 ^ Nat.size a * 2 ^ i :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.mod_lt _ (by positivity))
      have e3 : 2 ^ Nat.size acc ≤ 2 ^ (Nat.size acc + Nat.size a + i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have e4 : 2 ^ Nat.size a * 2 ^ i ≤ 2 ^ (Nat.size acc + Nat.size a + i) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have e5 : 2 ^ (Nat.size acc + Nat.size a + i + 1) =
          2 * 2 ^ (Nat.size acc + Nat.size a + i) := by ring
      omega
    simp only at hi
    omega

theorem mulLoop_val (a b : ℕ) :
    mulStep^[Nat.size b] (a, b, 0) = (a * 2 ^ Nat.size b, 0, a * b) := by
  rw [mulStep_iter, Nat.div_eq_of_lt (Nat.lt_size_self b), Nat.mod_eq_of_lt (Nat.lt_size_self b),
    zero_add]

theorem mul_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have h := PT.comp (PT.comp PT.snd PT.snd)
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.fst (PT.pair PT.snd (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.1 * p.2) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.2] (p.1, p.2, 0)).2.2) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

/-- Shifting up: the second argument times two to the bit length of the first. -/
theorem shiftUp_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) := by
  have h := PT.comp PT.fst
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.snd (PT.pair PT.fst (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.1] (p.2, p.1, 0)).1) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

/- Division with remainder by shift-and-subtract. State (r, d, q, c): remainder so far, the
  shifted divisor, quotient so far, and a counter. -/

def divStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (if decide (s.1 < s.2.1) then s.1 else s.1 - s.2.1, s.2.1 / 2,
    if decide (s.1 < s.2.1) then 2 * s.2.2.1 else 2 * s.2.2.1 + 1, s.2.2.2 / 2)

theorem divStep_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) : IsPolyTime divStep :=
  have hc : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.1 < s.2.1)) :=
    PT.comp hlt (PT.pair PT.fst (PT.comp PT.fst PT.snd))
  have hq : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1) :=
    PT.comp PT.fst (PT.comp PT.snd PT.snd)
  PT.pair (PT.ite hc PT.fst (PT.comp hsub (PT.pair PT.fst (PT.comp PT.fst PT.snd))))
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.pair (PT.ite hc (PT.comp (g := fun n : ℕ => 2 * n) PT.double hq)
        (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hq))
        (PT.comp PT.half (PT.comp PT.snd (PT.comp PT.snd PT.snd)))))

theorem divStep_bound (r d q c i : ℕ) :
    (divStep^[i] (r, d, q, c)).1 ≤ r ∧ (divStep^[i] (r, d, q, c)).2.1 ≤ d ∧
      (divStep^[i] (r, d, q, c)).2.2.1 + 1 ≤ (q + 1) * 2 ^ i ∧
      (divStep^[i] (r, d, q, c)).2.2.2 ≤ c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize divStep^[i] (r, d, q, c) = s at ih
    obtain ⟨r', d', q', c'⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only at h1 h2 h3 h4
    have e : (q + 1) * 2 ^ (i + 1) = 2 * ((q + 1) * 2 ^ i) := by ring
    simp only [divStep, e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split <;> omega
    · omega
    · split <;> omega
    · omega

theorem divLoop_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => divStep^[Nat.size s.2.2.2] s) := by
  refine counterLoop divStep (fun s => s.2.2.2) (divStep_polyTime hsub hlt)
    (PT.comp PT.snd (PT.comp PT.snd PT.snd))
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨r, d, q, c⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨r, d, q, c⟩ i hi
    obtain ⟨h1, h2, h3, h4⟩ := divStep_bound r d q c i
    generalize divStep^[i] (r, d, q, c) = s at h1 h2 h3 h4
    obtain ⟨r', d', q', c'⟩ := s
    simp only at h1 h2 h3 h4 hi
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have g1 := Nat.size_le_size h1
    have g2 := Nat.size_le_size h2
    have g4 := Nat.size_le_size h4
    have g3 : Nat.size q' ≤ Nat.size q + i := by
      rw [Nat.size_le, pow_add]
      have e1 : q + 1 ≤ 2 ^ Nat.size q := Nat.lt_size_self q
      have e2 : (q + 1) * 2 ^ i ≤ 2 ^ Nat.size q * 2 ^ i := Nat.mul_le_mul_right _ e1
      omega
    omega

/-- Correctness of the division loop: started with the divisor shifted up by j places and a
  remainder below twice that, j + 1 rounds leave a remainder below the divisor and preserve
  quotient times divisor plus remainder. -/
theorem divStep_run (b : ℕ) : ∀ j r q c : ℕ, r < b * 2 ^ (j + 1) →
    (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 < b ∧
      q * (b * 2 ^ (j + 1)) + r =
        (divStep^[j + 1] (r, b * 2 ^ j, q, c)).2.2.1 * b + (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 := by
  intro j
  induction j with
  | zero =>
    intro r q c hr
    simp only [zero_add, pow_one, pow_zero, mul_one, Function.iterate_one] at hr ⊢
    by_cases h : r < b
    · have e : divStep (r, b, q, c) = (r, b / 2, 2 * q, c / 2) := by simp [divStep, h]
      rw [e]
      exact ⟨h, by ring⟩
    · have e : divStep (r, b, q, c) = (r - b, b / 2, 2 * q + 1, c / 2) := by simp [divStep, h]
      rw [e]
      have e3 : (2 * q + 1) * b = q * (b * 2) + b := by ring
      simp only [e3]
      constructor <;> omega
  | succ j ih =>
    intro r q c hr
    rw [Function.iterate_succ_apply]
    have hd : b * 2 ^ (j + 1) / 2 = b * 2 ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e2 : b * 2 ^ (j + 1 + 1) = 2 * (b * 2 ^ (j + 1)) := by ring
    by_cases h : r < b * 2 ^ (j + 1)
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) = (r, b * 2 ^ j, 2 * q, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih r (2 * q) (c / 2) h
      refine ⟨h1, ?_⟩
      rw [← h2]
      ring
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) =
          (r - b * 2 ^ (j + 1), b * 2 ^ j, 2 * q + 1, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih (r - b * 2 ^ (j + 1)) (2 * q + 1) (c / 2) (by omega)
      refine ⟨h1, ?_⟩
      rw [← h2]
      have e3 : (2 * q + 1) * (b * 2 ^ (j + 1)) = q * (2 * (b * 2 ^ (j + 1))) + b * 2 ^ (j + 1) := by
        ring
      rw [e2, e3]
      omega

/-- The start state of the division loop. -/
def divInit (p : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1, p.2 * 2 ^ Nat.size p.1, 0, 1 * 2 ^ Nat.size p.1)

theorem divInit_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) : IsPolyTime divInit :=
  PT.pair PT.fst (PT.pair (shiftUp_polyTime hadd)
    (PT.pair (PT.const 0) (PT.comp (g := fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1)
      (shiftUp_polyTime hadd) (PT.pair PT.fst (PT.const 1)))))

theorem divLoop_val (a b : ℕ) (hb : 0 < b) :
    (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).2.2.1 = a / b ∧
      (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).1 = a % b := by
  have hsz : Nat.size (divInit (a, b)).2.2.2 = Nat.size a + 1 := by
    simp only [divInit, one_mul]
    exact Nat.size_pow
  rw [hsz]
  have hr : a < b * 2 ^ (Nat.size a + 1) := by
    have e1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have e2 : 2 ^ Nat.size a ≤ b * 2 ^ Nat.size a := Nat.le_mul_of_pos_left _ hb
    have e3 : b * 2 ^ (Nat.size a + 1) = 2 * (b * 2 ^ Nat.size a) := by ring
    omega
  obtain ⟨h1, h2⟩ := divStep_run b (Nat.size a) a 0 (1 * 2 ^ Nat.size a) hr
  simp only [divInit]
  generalize divStep^[Nat.size a + 1] (a, b * 2 ^ Nat.size a, 0, 1 * 2 ^ Nat.size a) = s
    at h1 h2 ⊢
  rw [zero_mul, zero_add] at h2
  have hc := Nat.mul_comm b s.2.2.1
  have key := (Nat.div_mod_unique hb).2 ⟨(by omega : s.1 + b * s.2.2.1 = a), h1⟩
  exact ⟨key.1.symm, key.2.symm⟩

theorem divMod_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2))
    (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) ∧ IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  have hrun : IsPolyTime (fun p : ℕ × ℕ => divStep^[Nat.size (divInit p).2.2.2] (divInit p)) :=
    PT.comp (divLoop_polyTime hsub hlt) (divInit_polyTime hadd)
  have hz : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) := PT.comp PT.isZero PT.snd
  have hq := PT.ite hz (PT.const 0) (PT.comp (PT.comp PT.fst (PT.comp PT.snd PT.snd)) hrun)
  have hr := PT.ite hz PT.fst (PT.comp PT.fst hrun)
  have eq : (fun p : ℕ × ℕ => p.1 / p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then 0 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).2.2.1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).1.symm
  have er : (fun p : ℕ × ℕ => p.1 % p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then p.1 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).2.symm
  rw [eq, er]
  exact ⟨hq, hr⟩

end Erdos78Arith2
end


-- Extra List Bool primitives and arithmetic helpers
section ExtraPT
open ComplexityTheory Turing Computability

theorem listIsNil_polyTime : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun o => [o.isNone]) false (fun l => ?_)
  cases l <;> simp [Erdos78Prim2.phi, BitstringEncoding.toEncoding, BitstringEncoding.bitEncode]

theorem listHead_polyTime : IsPolyTime (fun l : List Bool => l.head?.getD false) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun o => [o.getD false]) false (fun l => ?_)
  cases l <;> simp [Erdos78Prim2.phi, BitstringEncoding.toEncoding, BitstringEncoding.bitEncode]

theorem listTail_polyTime : IsPolyTime (fun l : List Bool => l.tail) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun _ => []) true (fun l => ?_)
  cases l <;> simp [Erdos78Prim2.phi, BitstringEncoding.toEncoding, BitstringEncoding.bitEncode]

namespace ListConsMach
open Erdos78Prim1

def progCons : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ _ => none) <|
      .pop false (fun _ o => o) <|
        .pop false (fun v _ => v) <|
          .push false (fun v => v.getD false) <|
            .load (fun _ => none) .halt

theorem listCons_polyTime : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  refine polyTime_of_run () progCons _ (Polynomial.C 1) fun ⟨b, l⟩ => ?_
  have henc : BitstringEncoding.bitEncode (b, l) = true :: b :: false :: l := rfl
  rw [henc]
  refine ⟨1, by simp, ?_⟩
  show some (TM2.stepAux (progCons ()) none (mk (true :: b :: false :: l) [])) =
    some (cfg none none (b :: l) [])
  simp [progCons, TM2.stepAux, mk, upd_main, cfg]

end ListConsMach

end ExtraPT

end OMA.S_mo_199797.Toolkit

-- ==================== stage2_analytic.lean ====================
open Filter
namespace OMA.S_mo_199797.Analytic

private noncomputable def roots (A : InputNFA) (i : ℕ) : ℝ :=
  (wordCount A (i + 1) : ℝ) ^ (1 / ((i : ℝ) + 1))

private lemma roots_le (A : InputNFA) (i : ℕ) : roots A i ≤ A.alphabetSize := by
  classical
  have hc : wordCount A (i + 1) ≤ A.alphabetSize ^ (i + 1) := by
    unfold wordCount
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  unfold roots
  rw [one_div, ← Nat.cast_succ, Real.rpow_inv_le_iff_of_pos (by positivity)
    (by positivity) (by positivity), Real.rpow_natCast]
  exact_mod_cast hc

private lemma roots_bounded (A : InputNFA) :
    IsBoundedUnder (· ≤ ·) atTop (roots A) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (roots_le A))

theorem growth_nonneg (A : InputNFA) : 0 ≤ growthRate A := by
  change 0 ≤ limsup (roots A) atTop
  refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
    (roots_bounded A)
  intro i
  unfold roots
  positivity

theorem growth_le_alphabet (A : InputNFA) : growthRate A ≤ A.alphabetSize := by
  have hn : ∀ᶠ i in atTop, 0 ≤ roots A i :=
    Eventually.of_forall fun i => by unfold roots; positivity
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hn.frequently)
    (Eventually.of_forall (roots_le A))

private lemma rate_from_subsequence (A : InputNFA) (b d t : ℕ) (hd : 0 < d)
    (h : ∀ n : ℕ, b ^ n ≤ wordCount A (d * n + t)) :
    (b : ℝ) ≤ growthRate A ^ d := by
  by_contra! hlt
  have hn := growth_nonneg A
  have hr : growthRate A < (b : ℝ) ^ (d : ℝ)⁻¹ := by
    rw [Real.lt_rpow_inv_iff_of_pos hn (by positivity) (by positivity), Real.rpow_natCast]
    exact hlt
  obtain ⟨x, hx, hy⟩ := exists_between hr
  have hx0 := lt_of_le_of_lt hn hx
  rw [Real.lt_rpow_inv_iff_of_pos hx0.le (by positivity) (by positivity),
      Real.rpow_natCast] at hy
  change limsup (roots A) atTop < x at hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hx (roots_bounded A))
  have hb : 1 < (b : ℝ) / x ^ d := (one_lt_div (by positivity)).mpr hy
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x ^ t) hb
  let n := j + N + 1
  have hbig : x ^ t < ((b : ℝ) / x ^ d) ^ n :=
    hj.trans_le (pow_le_pow_right₀ hb.le (show j ≤ n by unfold n; omega))
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul, mul_comm, ← pow_add] at hbig
  have hlen : N < d * n + t := by
    have := Nat.le_mul_of_pos_left n hd
    unfold n at *
    omega
  have hu := hN (d * n + t - 1) (by omega)
  unfold roots at hu
  rw [one_div, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
    Real.rpow_inv_lt_iff_of_pos (by positivity) hx0.le (by positivity), Real.rpow_natCast] at hu
  exact (hu.trans hbig).not_ge (by exact_mod_cast h n)

abbrev Letter (A : InputNFA) := Fin A.alphabetSize
abbrev State (A : InputNFA) := Fin A.stateCount

def Runs (A : InputNFA) (S T : Set (State A)) (w : List (Letter A)) : Prop :=
  ∃ q ∈ T, q ∈ A.toNFA.evalFrom S w

noncomputable def words (A : InputNFA) (S T : Set (State A)) (n : ℕ) :
    Finset (List (Letter A)) := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Letter A => Runs A S T (List.ofFn w))).image
    List.ofFn

lemma mem_words {A : InputNFA} {S T : Set (State A)} {n : ℕ} {w : List (Letter A)} :
    w ∈ words A S T n ↔ w.length = n ∧ Runs A S T w := by
  classical
  simp only [words, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨List.length_ofFn, hf⟩
  · rintro ⟨rfl, hw⟩
    exact ⟨w.get, by simpa using hw, List.ofFn_get w⟩

lemma count_words (A : InputNFA) (n : ℕ) :
    (words A A.toNFA.start A.toNFA.accept n).card = wordCount A n := by
  classical
  unfold words wordCount
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Fintype.card_subtype]
  rfl

lemma append_runs {A : InputNFA} {S T : Set (State A)} {p : State A}
    {u v : List (Letter A)} (hu : Runs A S {p} u) (hv : Runs A {p} T v) :
    Runs A S T (u ++ v) := by
  obtain ⟨q, hq, h⟩ := hu
  obtain ⟨r, hr, hr'⟩ := hv
  have : q = p := hq
  subst q
  refine ⟨r, hr, ?_⟩
  rw [NFA.evalFrom_append]
  exact NFA.mem_evalFrom_iff_exists.mpr ⟨p, h, hr'⟩

private lemma cat_count (A : InputNFA) (S T : Set (State A)) (p : State A) (m n : ℕ) :
    (words A S {p} m).card * (words A {p} T n).card ≤
      (words A S T (m + n)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z => z.1 ++ z.2)
  · intro z hz
    obtain ⟨hl, hu⟩ := mem_words.mp (Finset.mem_product.mp hz).1
    obtain ⟨hr, hv⟩ := mem_words.mp (Finset.mem_product.mp hz).2
    exact mem_words.mpr ⟨by simp [hl, hr], append_runs hu hv⟩
  · intro x hx y hy he
    have hl := (mem_words.mp (Finset.mem_product.mp hx).1).1
    have hr := (mem_words.mp (Finset.mem_product.mp hy).1).1
    exact Prod.ext_iff.mpr (List.append_inj he (hl.trans hr.symm))

private lemma loop_count (A : InputNFA) (p : State A) (d n : ℕ) :
    (words A {p} {p} d).card ^ n ≤ (words A {p} {p} (d * n)).card := by
  induction n with
  | zero =>
    rw [pow_zero, mul_zero]
    exact Finset.card_pos.mpr ⟨[], mem_words.mpr ⟨rfl, p, rfl, rfl⟩⟩
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (cat_count A _ _ p _ _)

private lemma loop_bound (A : InputNFA) (p : State A) (d : ℕ) (hd : 0 < d)
    (u v : List (Letter A)) (hu : Runs A A.toNFA.start {p} u)
    (hv : Runs A {p} A.toNFA.accept v) :
    ((words A {p} {p} d).card : ℝ) ≤ growthRate A ^ d := by
  apply rate_from_subsequence A _ d (u.length + v.length) hd
  intro n
  have hp : 1 ≤ (words A A.toNFA.start {p} u.length).card :=
    Finset.card_pos.mpr ⟨u, mem_words.mpr ⟨rfl, hu⟩⟩
  have hq : 1 ≤ (words A {p} A.toNFA.accept v.length).card :=
    Finset.card_pos.mpr ⟨v, mem_words.mpr ⟨rfl, hv⟩⟩
  rw [← count_words, show d * n + (u.length + v.length) = u.length + d * n + v.length by omega]
  exact (show _ ≤ _ from (by
    simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul hp
      (loop_count A p d n)) hq :
      (words A {p} {p} d).card ^ n ≤
        (words A A.toNFA.start {p} u.length).card * (words A {p} {p} (d * n)).card *
          (words A {p} A.toNFA.accept v.length).card)).trans
    ((Nat.mul_le_mul_right _ (cat_count A _ _ p _ _)).trans (cat_count A _ _ p _ _))

lemma words_le_nat (A : InputNFA) (S T : Set (State A)) (m : ℕ) :
    (words A S T m).card ≤ A.alphabetSize ^ m := by
  classical
  unfold words
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Letter]

private lemma words_le (A : InputNFA) (S T : Set (State A)) (m : ℕ) :
    ((words A S T m).card : ℝ) ≤ (A.alphabetSize : ℝ) ^ m := by
  exact_mod_cast words_le_nat A S T m

private lemma split_count (A : InputNFA) (S T : Set (State A)) (m n : ℕ) :
    ((words A S T (m + n)).card : ℝ) ≤
      ∑ q : State A, ((words A S {q} m).card : ℝ) * (words A {q} T n).card := by
  classical
  let F := fun q : State A => ((words A S {q} m) ×ˢ (words A {q} T n)).image
    (fun z => z.1 ++ z.2)
  have hs : words A S T (m + n) ⊆ Finset.univ.biUnion F := by
    intro w hw
    obtain ⟨hl, r, hr, h⟩ := mem_words.mp hw
    rw [← List.take_append_drop m w, NFA.evalFrom_append] at h
    obtain ⟨q, hq, hv⟩ := NFA.mem_evalFrom_iff_exists.mp h
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, Finset.mem_image.mpr ⟨(w.take m, w.drop m), ?_,
      List.take_append_drop m w⟩⟩
    exact Finset.mem_product.mpr ⟨mem_words.mpr ⟨by simp [hl], q, rfl, hq⟩,
      mem_words.mpr ⟨by simp [hl], r, hr, hv⟩⟩
  have H : (words A S T (m + n)).card ≤
      ∑ q : State A, (words A S {q} m).card * (words A {q} T n).card := by
    apply (Finset.card_le_card hs).trans
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro q _
    exact Finset.card_image_le.trans (Finset.card_product _ _).le
  exact_mod_cast H

def Reaches (A : InputNFA) (S : Set (State A)) (q : State A) : Prop :=
  ∃ w, Runs A S {q} w

private noncomputable def desc (A : InputNFA) (p : State A) : Finset (State A) := by
  classical
  exact Finset.univ.filter (Reaches A {p})

private lemma mem_desc {A : InputNFA} {p q : State A} :
    q ∈ desc A p ↔ Reaches A {p} q := by
  classical
  simp [desc]

private lemma desc_sub {A : InputNFA} {p q : State A} (h : Reaches A {p} q) :
    desc A q ⊆ desc A p := by
  rintro r hr
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := mem_desc.mp hr
  exact mem_desc.mpr ⟨u ++ v, append_runs hu hv⟩

def Active (A : InputNFA) (p : State A) : Prop :=
  Reaches A A.toNFA.start p ∧ ∃ v, Runs A {p} A.toNFA.accept v

private lemma weight_bound (A : InputNFA) (m : ℕ) (x C : ℝ) (hx : 0 < x)
    (hc : 1 ≤ C) (hb : (A.stateCount : ℝ) * (A.alphabetSize : ℝ) ^ m ≤ x ^ m * C)
    (bound : ∀ p q : State A, Active A p → Reaches A {q} p →
      (A.stateCount : ℝ) * (words A {p} {q} m).card ≤ x ^ m)
    (p q : State A) (hp : Active A p) (hpq : Reaches A {p} q) :
    (A.stateCount : ℝ) * (words A {p} {q} m).card * C ^ (desc A q).card ≤
      x ^ m * C ^ (desc A p).card := by
  have hsub := desc_sub hpq
  have hc0 : 0 < C := by linarith
  by_cases h : Reaches A {q} p
  · exact mul_le_mul (bound p q hp h)
      (pow_le_pow_right₀ hc (Finset.card_le_card hsub)) (by positivity) (by positivity)
  have hlt : (desc A q).card < (desc A p).card := by
    apply Finset.card_lt_card
    refine ⟨hsub, fun he => h (mem_desc.mp (he ?_))⟩
    exact mem_desc.mpr ⟨[], p, rfl, rfl⟩
  calc
    _ ≤ (x ^ m * C) * C ^ (desc A q).card := by
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (words_le A _ _ _) (by positivity)).trans hb)
          (by positivity)
    _ = x ^ m * C ^ ((desc A q).card + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hlt) (by positivity)

private lemma suffix_bound (A : InputNFA) (m : ℕ) (hm : 0 < m)
    (x C : ℝ) (hx : 0 < x) (hc : 1 ≤ C)
    (ha : (A.alphabetSize : ℝ) ≤ C * x)
    (hb : (A.stateCount : ℝ) * (A.alphabetSize : ℝ) ^ m ≤ x ^ m * C)
    (bound : ∀ p q : State A, Active A p → Reaches A {q} p →
      (A.stateCount : ℝ) * (words A {p} {q} m).card ≤ x ^ m)
    (n : ℕ) (p : State A) (hp : Reaches A A.toNFA.start p) :
    ((words A {p} A.toNFA.accept n).card : ℝ) ≤
      C ^ (desc A p).card * C ^ m * x ^ n := by
  have hc0 : 0 < C := by linarith
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n < m
    · apply (words_le A _ _ _).trans
      apply (pow_le_pow_left₀ (by positivity) ha n).trans
      rw [mul_pow, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (by positivity)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    apply (split_count A _ _ m k).trans
    have hn0 : 0 < (A.stateCount : ℝ) := by exact_mod_cast p.pos
    apply le_of_mul_le_mul_left _ hn0
    rw [Finset.mul_sum]
    let B := C ^ (desc A p).card * C ^ m * x ^ (m + k)
    calc
      _ ≤ ∑ _q : State A, B := by
        apply Finset.sum_le_sum
        intro q _
        dsimp [B]
        by_cases h1 : (words A {p} {q} m).card = 0
        · rw [h1, Nat.cast_zero, zero_mul, mul_zero]
          positivity
        by_cases h2 : (words A {q} A.toNFA.accept k).card = 0
        · rw [h2, Nat.cast_zero, mul_zero, mul_zero]
          positivity
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2)
        have hpu := (mem_words.mp hu).2
        have ha' : Active A p := ⟨hp, u ++ v, append_runs hpu (mem_words.mp hv).2⟩
        obtain ⟨w, hw⟩ := hp
        have hq := ih k (by omega) q ⟨w ++ u, append_runs hw hpu⟩
        have hw' := weight_bound A m x C hx hc hb bound p q ha' ⟨u, hpu⟩
        rw [← mul_assoc]
        apply (mul_le_mul_of_nonneg_left hq (by positivity :
          (0 : ℝ) ≤ (A.stateCount : ℝ) * (words A {p} {q} m).card)).trans
        rw [pow_add]
        convert mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ C ^ m * x ^ k)
          using 1 <;> ring
      _ = _ := by simp [State, B]

private lemma rate_upper (A : InputNFA) (K x : ℝ) (hx : 0 < x)
    (h : ∀ n, (wordCount A n : ℝ) ≤ K * x ^ n) :
    growthRate A ≤ x := by
  by_contra! hlt
  obtain ⟨y, hxy, hy⟩ := exists_between hlt
  have hrat : 1 < y / x := (one_lt_div hx).mpr hxy
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K hrat
  have hn : ∀ᶠ i in atTop, 0 ≤ roots A i :=
    Eventually.of_forall fun i => by unfold roots; positivity
  change y < limsup (roots A) atTop at hy
  obtain ⟨i, hi, hi'⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup (IsCoboundedUnder.of_frequently_ge hn.frequently) hy) j
  have hl : K < (y / x) ^ (i + 1) := hj.trans_le (pow_le_pow_right₀ hrat.le (by omega))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hl
  unfold roots at hi'
  rw [one_div, ← Nat.cast_succ, Real.lt_rpow_inv_iff_of_pos (hx.trans hxy).le
    (by positivity) (by positivity), Real.rpow_natCast] at hi'
  exact (hl.trans hi').not_ge (h _)

private lemma block_upper (A : InputNFA) (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 < x)
    (bound : ∀ p q : State A, Active A p → Reaches A {q} p →
      (A.stateCount : ℝ) * (words A {p} {q} m).card ≤ x ^ m) :
    growthRate A ≤ x := by
  let C := max (max 1 ((A.alphabetSize : ℝ) / x))
    ((A.stateCount : ℝ) * (A.alphabetSize : ℝ) ^ m / x ^ m)
  have hc : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc0 : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have ha : (A.alphabetSize : ℝ) ≤ C * x :=
    (div_le_iff₀ hx).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hb : (A.stateCount : ℝ) * (A.alphabetSize : ℝ) ^ m ≤ x ^ m * C := by
    rw [mul_comm (x ^ m)]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  apply rate_upper A (A.stateCount * (C ^ A.stateCount * C ^ m)) x hx
  intro n
  rw [← count_words]
  apply (show ((words A A.toNFA.start A.toNFA.accept n).card : ℝ) ≤ _ from
    (by simpa only [zero_add] using split_count A A.toNFA.start A.toNFA.accept 0 n :
      ((words A A.toNFA.start A.toNFA.accept n).card : ℝ) ≤
        ∑ p : State A, ((words A A.toNFA.start {p} 0).card : ℝ) *
          (words A {p} A.toNFA.accept n).card)).trans
  calc
    _ ≤ ∑ _p : State A, C ^ A.stateCount * C ^ m * x ^ n := by
      apply Finset.sum_le_sum
      intro p _
      by_cases h0 : (words A A.toNFA.start {p} 0).card = 0
      · rw [h0, Nat.cast_zero, zero_mul]
        positivity
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hp : Reaches A A.toNFA.start p := ⟨u, (mem_words.mp hu).2⟩
      have hd : (desc A p).card ≤ A.stateCount := by
        simpa [State] using Finset.card_le_univ (desc A p)
      have h1 := words_le A A.toNFA.start {p} 0
      rw [pow_zero] at h1
      apply (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
      rw [one_mul]
      apply (suffix_bound A m hm x C hx hc ha hb bound n p hp).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hc hd) (by positivity)) (by positivity)
    _ = _ := by simp [State, mul_assoc]

noncomputable def maxBlock (A : InputNFA) (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z : State A × State A =>
    Active A z.1 ∧ Reaches A {z.2} z.1)).sup (fun z => (words A {z.1} {z.2} m).card)

lemma maxBlock_le_pow (A : InputNFA) (m : ℕ) : maxBlock A m ≤ A.alphabetSize ^ m := by
  classical
  unfold maxBlock
  refine Finset.sup_le ?_
  intro z _
  exact words_le_nat A {z.1} {z.2} m

private lemma maxBlock_lower (A : InputNFA) (m : ℕ) (hm : 0 < m) :
    growthRate A ^ m ≤ (A.stateCount : ℝ) * maxBlock A m := by
  classical
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  let x := b ^ (m : ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have he : x ^ m = b := Real.rpow_inv_natCast_pow hb0.le hm.ne'
  have hu : growthRate A ≤ x := by
    apply block_upper A m hm x hx
    intro p q hp hq
    have hcard : (words A {p} {q} m).card ≤ maxBlock A m := by
      unfold maxBlock
      exact Finset.le_sup (f := fun z : State A × State A =>
        (words A {z.1} {z.2} m).card) (b := (p, q))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq⟩)
    rw [he]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans hb.le
  rw [← he] at hb'
  exact hb'.not_ge (pow_le_pow_left₀ (growth_nonneg A) hu m)

private lemma short_return {A : InputNFA} {p q : State A} (h : Reaches A {q} p) :
    ∃ w, Runs A {q} {p} w ∧ w.length < A.stateCount := by
  classical
  have hex : ∃ n : ℕ, ∃ w, Runs A {q} {p} w ∧ w.length = n := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  have split : ∀ i : Fin (w.length + 1), ∃ r : State A,
      Runs A {q} {r} (w.take i.val) ∧ Runs A {r} {p} (w.drop i.val) := by
    intro i
    obtain ⟨s, hs, ht⟩ := hw
    rw [← List.take_append_drop i.val w, NFA.evalFrom_append] at ht
    obtain ⟨r, hr, hr'⟩ := NFA.mem_evalFrom_iff_exists.mp ht
    exact ⟨r, ⟨r, rfl, hr⟩, ⟨s, hs, hr'⟩⟩
  choose f hf hg using split
  have hle : ∀ i j, f i = f j → j.val ≤ i.val := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    have hmin := Nat.find_min' hex ⟨_, append_runs hi (hg j), rfl⟩
    rw [List.length_append, List.length_take, List.length_drop] at hmin
    omega
  have hinj : Function.Injective f := fun i j he =>
    Fin.ext (le_antisymm (hle j i he.symm) (hle i j he))
  refine ⟨w, hw, ?_⟩
  simpa [State, Nat.succ_le_iff] using Fintype.card_le_of_injective f hinj

private lemma maxBlock_upper (A : InputNFA) (m : ℕ) (hm : 0 < m) (ha : 0 < A.alphabetSize) :
    (maxBlock A m : ℝ) ≤ growthRate A ^ m * (A.alphabetSize : ℝ) ^ A.stateCount := by
  classical
  have hn := growth_nonneg A
  by_cases hz : maxBlock A m = 0
  · rw [hz, Nat.cast_zero]
    positivity
  let S := Finset.univ.filter (fun z : State A × State A =>
    Active A z.1 ∧ Reaches A {z.2} z.1)
  have hs : S.Nonempty := by
    by_contra he
    have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    apply hz
    change S.sup (fun z => (words A {z.1} {z.2} m).card) = 0
    rw [he', Finset.sup_empty]
    rfl
  obtain ⟨⟨p, q⟩, hz', he⟩ := Finset.exists_mem_eq_sup S hs
    (fun z => (words A {z.1} {z.2} m).card)
  change maxBlock A m = (words A {p} {q} m).card at he
  obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hr⟩ := (Finset.mem_filter.mp hz').2
  obtain ⟨w, hw, hl⟩ := short_return hr
  have h1 : 1 ≤ (words A {q} {p} w.length).card :=
    Finset.card_pos.mpr ⟨w, mem_words.mpr ⟨rfl, hw⟩⟩
  have h2 : maxBlock A m ≤ (words A {p} {p} (m + w.length)).card := by
    rw [he]
    exact (Nat.le_mul_of_pos_right _ h1).trans (cat_count A _ _ q _ _)
  apply (Nat.cast_le.mpr h2).trans
  apply (loop_bound A p _ (by omega) u v hu hv).trans
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn _)
  exact (pow_le_pow_left₀ hn (growth_le_alphabet A) _).trans
    (pow_le_pow_right₀ (by exact_mod_cast ha : (1 : ℝ) ≤ A.alphabetSize) hl.le)

theorem growth_block_bounds (A : InputNFA) (m : ℕ) (hm : 0 < m) (ha : 0 < A.alphabetSize) :
    growthRate A ^ m ≤ (A.stateCount : ℝ) * maxBlock A m ∧
    (maxBlock A m : ℝ) ≤ growthRate A ^ m * (A.alphabetSize : ℝ) ^ A.stateCount :=
  ⟨maxBlock_lower A m hm, maxBlock_upper A m hm ha⟩

theorem maxBlock_zero_imp_growthRate_zero (A : InputNFA) (m : ℕ) (hm : 0 < m)
    (ha : 0 < A.alphabetSize) (hz : maxBlock A m = 0) : growthRate A = 0 := by
  have hlo := (growth_block_bounds A m hm ha).1
  rw [hz, Nat.cast_zero, mul_zero] at hlo
  have hnn := growth_nonneg A
  by_contra hne
  have hpos : 0 < growthRate A := lt_of_le_of_ne hnn (Ne.symm hne)
  exact (pow_pos hpos m).not_ge hlo

theorem block_accuracy16 (A : InputNFA) (m : ℕ) (hm : 0 < m) (ha : 0 < A.alphabetSize)
    (k y : ℝ) (hk : 0 < k) (hy : 0 ≤ y)
    (hlo : (A.stateCount : ℝ) * maxBlock A m ≤ y ^ m)
    (hhi : y ^ m ≤ 16 * A.stateCount * maxBlock A m)
    (hsize : 16 * A.stateCount * (A.alphabetSize : ℝ) ^ A.stateCount ≤ (1 + 1 / k) ^ m) :
    |y - growthRate A| ≤ growthRate A / k := by
  obtain ⟨hl, hu⟩ := growth_block_bounds A m hm ha
  have hn := growth_nonneg A
  have h := (pow_le_pow_iff_left₀ hn hy hm.ne').mp (hl.trans hlo)
  have h' : y ≤ growthRate A * (1 + 1 / k) := by
    apply (pow_le_pow_iff_left₀ hy (by positivity) hm.ne').mp
    apply hhi.trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsize (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at h'
  linarith

/-- Polynomial block length guaranteeing the accuracy threshold for factor-16 estimates. -/
def blockLen (n σ k : ℕ) : ℕ := k * (n * σ + n + 5)

lemma blockLen_pos (n σ k : ℕ) (hk : 2 ≤ k) : 0 < blockLen n σ k := by
  unfold blockLen
  have : 0 < n * σ + n + 5 := by omega
  exact Nat.mul_pos (by omega) this

lemma blockLen_hsize (n σ k : ℕ) (hk : 2 ≤ k) :
    16 * (n : ℝ) * (σ : ℝ) ^ n ≤ (1 + 1 / (k : ℝ)) ^ blockLen n σ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (k : ℝ) by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith) k
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    linarith
  have hpow : (2 : ℝ) ^ (n * σ + n + 5) ≤ (1 + 1 / (k : ℝ)) ^ blockLen n σ k := by
    unfold blockLen
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 _
  have hnat : 16 * n * σ ^ n ≤ 2 ^ (n * σ + n + 5) := by
    have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have hσ : σ ≤ 2 ^ σ := Nat.le_of_lt Nat.lt_two_pow_self
    have hσn : σ ^ n ≤ 2 ^ (n * σ) := by
      calc σ ^ n ≤ (2 ^ σ) ^ n := Nat.pow_le_pow_left hσ n
        _ = 2 ^ (σ * n) := (pow_mul 2 σ n).symm
        _ = 2 ^ (n * σ) := by rw [Nat.mul_comm]
    calc 16 * n * σ ^ n ≤ 32 * 2 ^ n * 2 ^ (n * σ) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 16 ≤ 32) hn) hσn
          simpa [Nat.mul_assoc] using this
      _ = 2 ^ 5 * 2 ^ n * 2 ^ (n * σ) := by norm_num
      _ = 2 ^ (n * σ + n + 5) := by rw [← pow_add, ← pow_add]; ring_nf
  exact (by exact_mod_cast hnat : 16 * (n : ℝ) * (σ : ℝ) ^ n ≤ (2 : ℝ) ^ (n * σ + n + 5)).trans hpow

/-- Dyadic exponent `e` chosen so `2 ^ e > 2 * m`. -/
def dyadicExp (m : ℕ) : ℕ := Nat.size (2 * m)

lemma dyadicExp_spec (m : ℕ) : 2 * m < 2 ^ dyadicExp m :=
  Nat.lt_size_self (2 * m)

/-- Binary search step finding the smallest `a` in `[lo, hi]` with `T ≤ a ^ m`. -/
def bsearchStep (m T : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let lo := p.1
  let hi := p.2
  if lo < hi then
    let mid := (lo + hi) / 2
    if T ≤ mid ^ m then (lo, mid) else (mid + 1, hi)
  else p

def dyadicRootBound (n σ m : ℕ) : ℕ :=
  8 * n * 2 ^ Nat.size σ * 2 ^ dyadicExp m

def dyadicRoot (n σ m E : ℕ) : ℕ :=
  let hi := dyadicRootBound n σ m
  let T := n * E * 2 ^ (dyadicExp m * m)
  (bsearchStep m T)^[Nat.size hi + 1] (0, hi) |>.1

private lemma bsearch_inv (m T : ℕ) :
    ∀ k lo hi, lo ≤ hi → T ≤ hi ^ m → (lo = 0 ∨ (lo - 1) ^ m < T) →
      hi - lo < 2 ^ k →
      let res := (bsearchStep m T)^[k] (lo, hi)
      res.1 = res.2 ∧ T ≤ res.1 ^ m ∧ (res.1 = 0 ∨ (res.1 - 1) ^ m < T) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hhi hlo hdiff
    have heq : lo = hi := by simp at hdiff; omega
    subst heq
    simp [hhi, hlo]
  | succ k ih =>
    intro lo hi hle hhi hlo hdiff
    rw [Function.iterate_succ_apply]
    by_cases hlt : lo < hi
    · simp only [bsearchStep, hlt, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      by_cases hT : T ≤ mid ^ m
      · simp only [hT, ↓reduceIte]
        exact ih lo mid hmid_lo hT hlo (by rw [pow_succ] at hdiff; omega)
      · simp only [hT, ↓reduceIte]
        have hlt' : mid ^ m < T := Nat.lt_of_not_ge hT
        exact ih (mid + 1) hi (by omega) hhi (Or.inr (by simpa using hlt'))
          (by rw [pow_succ] at hdiff; omega)
    · have heq : lo = hi := by omega
      subst heq
      simp only [bsearchStep, lt_irrefl, ↓reduceIte]
      exact ih lo lo le_rfl hhi hlo (by simp)

lemma dyadicRoot_spec (n σ m E : ℕ) (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (hE1 : 1 ≤ E) (hEhi : E ≤ 8 * σ ^ m) :
    let e := dyadicExp m
    let a := dyadicRoot n σ m E
    ((n : ℝ) * E) ≤ ((a : ℝ) / (2 : ℝ) ^ e) ^ m ∧
      ((a : ℝ) / (2 : ℝ) ^ e) ^ m ≤ 2 * (n : ℝ) * E := by
  set e := dyadicExp m
  set hi := dyadicRootBound n σ m
  set T := n * E * 2 ^ (e * m)
  have hT_pos : 1 ≤ T := by
    have : 1 ≤ n * E := Nat.mul_pos hn hE1
    have : 1 ≤ 2 ^ (e * m) := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos (by omega) this
  have hT_le : T ≤ hi ^ m := by
    have hσlt : σ ≤ 2 ^ Nat.size σ := Nat.le_of_lt (Nat.lt_size_self σ)
    have h8n : n * 8 ≤ (8 * n) ^ m := by
      calc n * 8 = (8 * n) ^ 1 := by ring
        _ ≤ (8 * n) ^ m := Nat.pow_le_pow_right (by omega) hm
    calc T = n * E * 2 ^ (e * m) := rfl
      _ ≤ n * (8 * σ ^ m) * 2 ^ (e * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hEhi)
      _ = (n * 8) * σ ^ m * (2 ^ e) ^ m := by rw [pow_mul]; ring
      _ ≤ (8 * n) ^ m * (2 ^ Nat.size σ) ^ m * (2 ^ e) ^ m := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h8n (Nat.pow_le_pow_left hσlt m))
      _ = (8 * n * 2 ^ Nat.size σ * 2 ^ e) ^ m := by rw [← mul_pow, ← mul_pow]
      _ = hi ^ m := rfl
  have hdiff : hi - 0 < 2 ^ (Nat.size hi + 1) := by
    have := Nat.lt_size_self hi
    rw [pow_succ]
    omega
  obtain ⟨_, ha_hi, ha_lo⟩ := bsearch_inv m T (Nat.size hi + 1) 0 hi (Nat.zero_le _) hT_le
    (Or.inl rfl) hdiff
  set a := dyadicRoot n σ m E
  have ha_ge : T ≤ a ^ m := ha_hi
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow (by omega)] at ha_ge
    omega
  have ha_prev : (a - 1) ^ m < T := by
    change a = 0 ∨ (a - 1) ^ m < T at ha_lo
    rcases ha_lo with h0 | hlt
    · omega
    · exact hlt
  have h2e_le_a : 2 ^ e ≤ a := by
    have hpow : (2 ^ e) ^ m ≤ a ^ m := by
      rw [← pow_mul]
      have : 1 ≤ n * E := Nat.mul_pos hn hE1
      calc 2 ^ (e * m) = 1 * 2 ^ (e * m) := (one_mul _).symm
        _ ≤ (n * E) * 2 ^ (e * m) := Nat.mul_le_mul_right _ this
        _ ≤ a ^ m := ha_ge
    exact (Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp hpow
  have h2m_le_a : 2 * m ≤ a := le_trans (Nat.le_of_lt (dyadicExp_spec m)) h2e_le_a
  have hlow_real : (n : ℝ) * E ≤ ((a : ℝ) / (2 : ℝ) ^ e) ^ m := by
    rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul]
    exact_mod_cast ha_ge
  have hhigh_real : ((a : ℝ) / (2 : ℝ) ^ e) ^ m ≤ 2 * (n : ℝ) * E := by
    rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul]
    have haR_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (a : ℝ)) by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
      have : (1 : ℝ) / a ≤ 1 := (div_le_one haR_pos).mpr this
      linarith) m
    have hhalf : (1 : ℝ) / 2 ≤ (1 + -(1 / (a : ℝ))) ^ m := by
      have h2mR : (2 : ℝ) * m ≤ a := by exact_mod_cast h2m_le_a
      have hma : (m : ℝ) / a ≤ 1 / 2 := by
        rw [div_le_div_iff₀ haR_pos (by norm_num)]
        linarith
      have h1 : (1 : ℝ) + m * -(1 / (a : ℝ)) = 1 - m / a := by ring
      linarith
    have hratio : (1 + -(1 / (a : ℝ))) = ((a - 1 : ℕ) : ℝ) / a := by
      rw [Nat.cast_sub ha_pos, Nat.cast_one]
      field_simp
      ring
    rw [hratio, div_pow, le_div_iff₀ (by positivity)] at hhalf
    have hprevR : (((a - 1 : ℕ) : ℝ)) ^ m ≤ (T : ℝ) := by exact_mod_cast ha_prev.le
    have hTR : (T : ℝ) = (n : ℝ) * E * (2 : ℝ) ^ (e * m) := by
      dsimp [T]
      push_cast
      rfl
    nlinarith
  exact ⟨hlow_real, hhigh_real⟩

/-- Encode a dyadic `a / 2^e` in the statement's output bit format. -/
def encodeDyadic (e a : ℕ) : List Bool :=
  unary e ++ Nat.bits a

lemma decodeNat_bits (a : ℕ) : decodeNat (Nat.bits a) = a := by
  induction a using Nat.binaryRec with
  | zero => simp [decodeNat]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [decodeNat]
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn0 => h ⟨rfl, hn0⟩
          simpa [Nat.bit] using Nat.bit0_bits n hn
        · simpa [Nat.bit] using Nat.bit1_bits n
      rw [hbits, decodeNat, ih]
      cases b <;> simp [Nat.bit] <;> ring

lemma decodeOutput_nil : decodeOutput [] = 0 := by
  simp [decodeOutput, decodeNat]

lemma decodeOutput_encodeDyadic (e a : ℕ) :
    decodeOutput (encodeDyadic e a) = (a : ℝ) / (2 : ℝ) ^ e := by
  unfold decodeOutput encodeDyadic unary
  have htw : (List.replicate e true ++ [false] ++ Nat.bits a).takeWhile id =
      List.replicate e true := by
    rw [List.append_assoc, List.takeWhile_append_of_pos (by intro x hx; simpa using List.eq_of_mem_replicate hx)]
    simp
  have hlen : ((List.replicate e true ++ [false] ++ Nat.bits a).takeWhile id).length = e := by
    rw [htw, List.length_replicate]
  simp only [hlen]
  have hdrop : (List.replicate e true ++ [false] ++ Nat.bits a).drop (e + 1) = Nat.bits a := by
    have : (List.replicate e true ++ [false]).length = e + 1 := by simp
    rw [← this, List.drop_left]
  rw [hdrop, decodeNat_bits]

/-- Master analytic reduction from a factor-8 estimate of `maxBlock A m` to `growthRate A`. -/
theorem analytic_reduction (A : InputNFA) (k : ℕ) (ha : 0 < A.alphabetSize) (hk : 2 ≤ k) :
    let m := blockLen A.stateCount A.alphabetSize k
    (maxBlock A m = 0 →
      |decodeOutput [] - growthRate A| ≤ growthRate A / (k : ℝ)) ∧
    (∀ E : ℕ, 0 < maxBlock A m → maxBlock A m ≤ E → E ≤ 8 * maxBlock A m →
      |decodeOutput (encodeDyadic (dyadicExp m) (dyadicRoot A.stateCount A.alphabetSize m E))
        - growthRate A| ≤ growthRate A / (k : ℝ)) := by
  intro m
  have hm : 0 < m := blockLen_pos A.stateCount A.alphabetSize k hk
  constructor
  · intro hz
    rw [decodeOutput_nil, maxBlock_zero_imp_growthRate_zero A m hm ha hz]
    simp
  · intro E hpos hloE hhiE
    rw [decodeOutput_encodeDyadic]
    have hn : 1 ≤ A.stateCount := by
      by_contra h0
      have h0' : A.stateCount = 0 := by omega
      have : maxBlock A m = 0 := by
        classical
        unfold maxBlock
        haveI : IsEmpty (State A) := by simp [State, h0']; infer_instance
        have : (Finset.univ.filter (fun z : State A × State A =>
            Active A z.1 ∧ Reaches A {z.2} z.1)) = ∅ := by
          ext z; exact IsEmpty.elim' inferInstance z.1
        rw [this, Finset.sup_empty]
        rfl
      omega
    have hEhi : E ≤ 8 * A.alphabetSize ^ m :=
      hhiE.trans (Nat.mul_le_mul_left 8 (maxBlock_le_pow A m))
    obtain ⟨hdlo, hdhi⟩ := dyadicRoot_spec A.stateCount A.alphabetSize m E hn ha hm
      (by omega) hEhi
    have hlo' : (A.stateCount : ℝ) * maxBlock A m ≤
        ((dyadicRoot A.stateCount A.alphabetSize m E : ℝ) / (2 : ℝ) ^ dyadicExp m) ^ m := by
      have : (A.stateCount : ℝ) * maxBlock A m ≤ (A.stateCount : ℝ) * E :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hloE) (by positivity)
      exact this.trans hdlo
    have hhi' : ((dyadicRoot A.stateCount A.alphabetSize m E : ℝ) / (2 : ℝ) ^ dyadicExp m) ^ m ≤
        16 * (A.stateCount : ℝ) * maxBlock A m := by
      have h1 : 2 * (A.stateCount : ℝ) * E ≤ 2 * (A.stateCount : ℝ) * (8 * maxBlock A m) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hhiE) (by positivity)
      linarith
    exact block_accuracy16 A m hm ha k _ (by exact_mod_cast (by omega : 0 < k)) (by positivity)
      hlo' hhi' (blockLen_hsize A.stateCount A.alphabetSize k hk)

end OMA.S_mo_199797.Analytic

-- ==================== stage3a_prob_tools.lean ====================
namespace OMA.S_mo_199797.ProbTools

/-!
# Elementary finite-uniform probability tools, median boosting, and adaptive decision trees
All probability is exact finite counting over `A → Bool` (size `2 ^ Fintype.card A`).
-/

section UniformProb

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Uniform expectation over `A → Bool`. -/
noncomputable def uExp (f : (A → Bool) → ℝ) : ℝ :=
  (∑ ω : A → Bool, f ω) / (2 : ℝ) ^ Fintype.card A

/-- Uniform probability of a decidable event over `A → Bool`. -/
noncomputable def uProb (P : (A → Bool) → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ Fintype.card A

lemma uProb_eq_uExp (P : (A → Bool) → Prop) [DecidablePred P] :
    uProb P = uExp (fun ω => if P ω then (1 : ℝ) else 0) := by
  unfold uProb uExp
  congr 1
  simp [Finset.sum_boole]

lemma uExp_const (c : ℝ) : uExp (fun _ : A → Bool => c) = c := by
  unfold uExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card A := by positivity
  field_simp

lemma uExp_add (f g : (A → Bool) → ℝ) :
    uExp (fun ω => f ω + g ω) = uExp f + uExp g := by
  unfold uExp
  rw [Finset.sum_add_distrib, add_div]

lemma uExp_sub (f g : (A → Bool) → ℝ) :
    uExp (fun ω => f ω - g ω) = uExp f - uExp g := by
  unfold uExp
  rw [Finset.sum_sub_distrib, sub_div]

lemma uExp_const_mul (c : ℝ) (f : (A → Bool) → ℝ) :
    uExp (fun ω => c * f ω) = c * uExp f := by
  unfold uExp
  rw [← Finset.mul_sum, mul_div_assoc]

lemma uExp_mul_const (f : (A → Bool) → ℝ) (c : ℝ) :
    uExp (fun ω => f ω * c) = uExp f * c := by
  unfold uExp
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma uExp_sum {ι : Type*} (s : Finset ι) (f : ι → (A → Bool) → ℝ) :
    uExp (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, uExp (f i) := by
  unfold uExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma uExp_mono {f g : (A → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) : uExp f ≤ uExp g := by
  unfold uExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

lemma uExp_nonneg {f : (A → Bool) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ uExp f := by
  unfold uExp
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (by positivity)

lemma uProb_nonneg (P : (A → Bool) → Prop) [DecidablePred P] : 0 ≤ uProb P := by
  unfold uProb; positivity

lemma uProb_le_one (P : (A → Bool) → Prop) [DecidablePred P] : uProb P ≤ 1 := by
  rw [uProb_eq_uExp]
  exact (uExp_mono fun ω => by by_cases h : P ω <;> simp [h]).trans_eq (uExp_const 1)

lemma uProb_mono {P Q : (A → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω → Q ω) : uProb P ≤ uProb Q := by
  unfold uProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω)

lemma uProb_or_le (P Q : (A → Bool) → Prop) [DecidablePred P] [DecidablePred Q] :
    uProb (fun ω => P ω ∨ Q ω) ≤ uProb P + uProb Q := by
  rw [uProb_eq_uExp, uProb_eq_uExp, uProb_eq_uExp, ← uExp_add]
  exact uExp_mono fun ω => by by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma uProb_exists_le {ι : Type*} (s : Finset ι) (P : ι → (A → Bool) → Prop)
    [∀ i, DecidablePred (P i)] :
    uProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, uProb (P i) := by
  rw [uProb_eq_uExp]
  simp_rw [uProb_eq_uExp]
  rw [← uExp_sum]
  refine uExp_mono fun ω => ?_
  by_cases h : ∃ i ∈ s, P i ω
  · rw [if_pos h]
    obtain ⟨i, hi, hPi⟩ := h
    calc (1 : ℝ) = (if P i ω then (1 : ℝ) else 0) := by simp [hPi]
      _ ≤ ∑ j ∈ s, (if P j ω then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j => if P j ω then (1 : ℝ) else 0)
            (fun j _ => by by_cases hPj : P j ω <;> simp [hPj]) hi
  · rw [if_neg h]
    exact Finset.sum_nonneg fun j _ => by by_cases hPj : P j ω <;> simp [hPj]

/-- Markov's inequality for finite uniform probability. -/
lemma uProb_markov {f : (A → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    uProb (fun ω => t ≤ f ω) ≤ uExp f / t := by
  rw [le_div_iff₀ ht, uProb_eq_uExp, ← uExp_mul_const]
  refine uExp_mono fun ω => ?_
  by_cases h : t ≤ f ω
  · simp [h]
  · simp [h, hf ω]

/-- Chebyshev's inequality for finite uniform probability. -/
lemma uProb_chebyshev (f : (A → Bool) → ℝ) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    uProb (fun ω => ε < |f ω - μ|) ≤ uExp (fun ω => (f ω - μ) ^ 2) / ε ^ 2 := by
  have hsub : ∀ ω, ε < |f ω - μ| → ε ^ 2 ≤ (f ω - μ) ^ 2 := fun ω h => by
    have hle : ε ≤ |f ω - μ| := h.le
    have := sq_le_sq' (by linarith [abs_nonneg (f ω - μ)]) hle
    simpa [sq_abs] using this
  exact (uProb_mono hsub).trans (uProb_markov (fun ω => sq_nonneg _) (pow_pos hε 2))

/-- Transporting `uExp` across an equivalence of index sets. -/
lemma uExp_equiv {B : Type*} [Fintype B] [DecidableEq B] (e : A ≃ B) (f : (B → Bool) → ℝ) :
    uExp (fun ω : A → Bool => f (ω ∘ e.symm)) = uExp f := by
  unfold uExp
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun ω => by
    simp [Equiv.arrowCongr, Function.comp]

/-- Fubini / splitting `uExp` over a disjoint union `A ⊕ B`. -/
lemma uExp_sum_type {B : Type*} [Fintype B] [DecidableEq B] (f : (A ⊕ B → Bool) → ℝ) :
    uExp f = uExp (fun x : A → Bool => uExp (fun y : B → Bool => f (Sum.elim x y))) := by
  unfold uExp
  rw [Fintype.card_sum, pow_add]
  have hsum : ∑ ω : A ⊕ B → Bool, f ω =
      ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B Bool) _ _ fun ω => by
      congr 1; ext (a | b) <;> rfl
  rw [hsum, ← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ Fintype.card B)]

/-- Product expectation for independent functions on `A ⊕ B → Bool`. -/
lemma uExp_mul_indep {B : Type*} [Fintype B] [DecidableEq B]
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) :
    uExp (fun ω : A ⊕ B → Bool => f (ω ∘ Sum.inl) * g (ω ∘ Sum.inr)) = uExp f * uExp g := by
  rw [uExp_sum_type]
  have hinner : ∀ x : A → Bool,
      uExp (fun y : B → Bool => f (Sum.elim x y ∘ Sum.inl) * g (Sum.elim x y ∘ Sum.inr)) =
        f x * uExp g := fun x => by
    have : (fun y : B → Bool => f (Sum.elim x y ∘ Sum.inl) * g (Sum.elim x y ∘ Sum.inr)) =
        (fun y => f x * g y) := by
      funext y; congr 1
    rw [this, uExp_const_mul]
  simp_rw [hinner]
  rw [uExp_mul_const]

private lemma uExp_unit (g : (Unit → Bool) → ℝ) :
    uExp g = (g (fun _ => false) + g (fun _ => true)) / 2 := by
  unfold uExp
  simp only [Fintype.card_unique, pow_one]
  have huniv : (Finset.univ : Finset (Unit → Bool)) = {fun _ => false, fun _ => true} := by
    ext h
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hh : h ()
    · left; funext ⟨⟩; exact hh
    · right; funext ⟨⟩; exact hh
  rw [huniv, Finset.sum_pair (by intro h; exact Bool.false_ne_true (congrFun h ()))]

/-- Splitting `Fin (R₁ + R₂) → Bool` into prefix and suffix slices. -/
lemma uExp_fin_add (R₁ R₂ : ℕ) (f : (Fin (R₁ + R₂) → Bool) → ℝ) :
    uExp f = uExp (fun x : Fin R₁ → Bool => uExp (fun y : Fin R₂ → Bool =>
      f (Fin.append x y))) := by
  let e : Fin R₁ ⊕ Fin R₂ ≃ Fin (R₁ + R₂) := finSumFinEquiv
  rw [← uExp_equiv e f, uExp_sum_type]
  congr 1; funext x; congr 1; funext y
  congr 1; funext i
  have h1 : (Sum.elim x y ∘ e.symm) i = Fin.append x y i := by
    simp only [Function.comp_apply, e]
    rcases hi : finSumFinEquiv.symm i with a | b
    · have ha : i = finSumFinEquiv (Sum.inl a) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [ha]
      simp [finSumFinEquiv_apply_left, Fin.append_left]
    · have hb : i = finSumFinEquiv (Sum.inr b) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hb]
      simp [finSumFinEquiv_apply_right, Fin.append_right]
  exact h1

/-- Reading only the first `R₁` bits of a longer tape `Fin (R₁ + R₂) → Bool` preserves `uExp`. -/
lemma uExp_fin_prefix (R₁ R₂ : ℕ) (f : (Fin R₁ → Bool) → ℝ) :
    uExp (fun t : Fin (R₁ + R₂) → Bool => f (fun i => t (Fin.castAdd R₂ i))) = uExp f := by
  rw [uExp_fin_add]
  have hinner : ∀ x : Fin R₁ → Bool,
      uExp (fun y : Fin R₂ → Bool => f (fun i => Fin.append x y (Fin.castAdd R₂ i))) = f x :=
    fun x => by
      have : (fun y : Fin R₂ → Bool => f (fun i => Fin.append x y (Fin.castAdd R₂ i))) =
          fun _ => f x := by
        funext y; congr 1; funext i; simp [Fin.append_left]
      rw [this, uExp_const]
  simp_rw [hinner]

/-- Splitting a single bit from `Fin (R + 1) → Bool`. -/
lemma uExp_fin_succ (R : ℕ) (f : (Fin (R + 1) → Bool) → ℝ) :
    uExp f = (uExp (fun t : Fin R → Bool => f (Fin.cons false t)) +
              uExp (fun t : Fin R → Bool => f (Fin.cons true t))) / 2 := by
  let e : Unit ⊕ Fin R ≃ Fin (R + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := by rintro (⟨⟩ | i) <;> simp
      right_inv := by intro i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← uExp_equiv e f, uExp_sum_type, uExp_unit]
  have hfalse : (fun t : Fin R → Bool => f (Sum.elim (fun _ => false) t ∘ e.symm)) =
      (fun t => f (Fin.cons false t)) := by
    funext t; congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  have htrue : (fun t : Fin R → Bool => f (Sum.elim (fun _ => true) t ∘ e.symm)) =
      (fun t => f (Fin.cons true t)) := by
    funext t; congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  rw [hfalse, htrue]

/-- Splitting a single coordinate `a` out of `S → Bool` (for `Finset` domains). -/
lemma uExp_erase {α : Type*} [DecidableEq α] (S : Finset α) {a : α} (ha : a ∈ S)
    (f : (S → Bool) → ℝ) :
    uExp f = (uExp (fun ω : (S.erase a) → Bool =>
                f (fun x => if h : x.1 = a then false else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩)) +
              uExp (fun ω : (S.erase a) → Bool =>
                f (fun x => if h : x.1 = a then true else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩))) / 2 := by
  let e : Unit ⊕ (S.erase a) ≃ S :=
    { toFun := Sum.elim (fun _ => ⟨a, ha⟩) (fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
      invFun := fun x => if h : x.1 = a then Sum.inl () else Sum.inr ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
      left_inv := by
        rintro (⟨⟩ | ⟨x, hx⟩)
        · simp
        · have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          simp [hne]
      right_inv := by
        rintro ⟨x, hx⟩
        by_cases h : x = a
        · subst h; simp
        · simp [h] }
  rw [← uExp_equiv e f, uExp_sum_type, uExp_unit]
  have hfalse : (fun ω : (S.erase a) → Bool => f (Sum.elim (fun _ => false) ω ∘ e.symm)) =
      (fun ω => f (fun x => if h : x.1 = a then false else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩)) := by
    funext ω; congr 1; funext ⟨x, hx⟩; by_cases h : x = a <;> simp [e, h]
  have htrue : (fun ω : (S.erase a) → Bool => f (Sum.elim (fun _ => true) ω ∘ e.symm)) =
      (fun ω => f (fun x => if h : x.1 = a then true else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩)) := by
    funext ω; congr 1; funext ⟨x, hx⟩; by_cases h : x = a <;> simp [e, h]
  rw [hfalse, htrue]

/-- Slicing `Fin (T * R) → Bool` into `T` independent tapes of length `R`. -/
def sliceTape (T R : ℕ) (t : Fin (T * R) → Bool) (i : Fin T) (j : Fin R) : Bool :=
  t ⟨i.1 * R + j.1, by
    have hi := i.2; have hj := j.2
    have h1 : (i.1 + 1) * R ≤ T * R := Nat.mul_le_mul_right R hi
    linarith⟩

/-- Product of `T` independent expectations over `T` slices of length `R`. -/
lemma uExp_fin_prod (T R : ℕ) (g : Fin T → (Fin R → Bool) → ℝ) :
    uExp (fun t : Fin (T * R) → Bool => ∏ i : Fin T, g i (sliceTape T R t i)) =
      ∏ i : Fin T, uExp (g i) := by
  induction T with
  | zero =>
    simp [uExp_const]
  | succ T ih =>
    have hlen : (T + 1) * R = R + T * R := by ring
    let e : Fin (R + T * R) ≃ Fin ((T + 1) * R) := finCongr hlen.symm
    rw [← uExp_equiv e (fun t => ∏ i : Fin (T + 1), g i (sliceTape (T + 1) R t i)), uExp_fin_add]
    have hsplit : ∀ (x : Fin R → Bool) (y : Fin (T * R) → Bool),
        (∏ i : Fin (T + 1), g i (sliceTape (T + 1) R ((Fin.append x y) ∘ e.symm) i)) =
        g 0 x * ∏ i : Fin T, g i.succ (sliceTape T R y i) := by
      intro x y
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1; funext j
        have hidx : (⟨0 * R + j.1, by
            have := j.2; omega⟩ : Fin (R + T * R)) = Fin.castAdd (T * R) j := by
          ext; simp
        simp only [sliceTape, Function.comp_apply, e, finCongr_symm, finCongr_apply]
        change Fin.append x y ⟨0 * R + j.1, _⟩ = x j
        rw [hidx, Fin.append_left]
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; funext j
        simp only [sliceTape, Function.comp_apply, e, finCongr_symm, finCongr_apply]
        change Fin.append x y ⟨(i.1 + 1) * R + j.1, _⟩ = y ⟨i.1 * R + j.1, _⟩
        have hidx : (⟨(i.1 + 1) * R + j.1, by
            have := i.2; have := j.2; nlinarith⟩ : Fin (R + T * R)) =
            Fin.natAdd R ⟨i.1 * R + j.1, by have := i.2; have := j.2; nlinarith⟩ := by
          ext; simp; ring
        rw [hidx, Fin.append_right]
    simp_rw [hsplit, uExp_const_mul]
    have hih := ih (fun i => g i.succ)
    simp_rw [hih, uExp_mul_const]
    rw [Fin.prod_univ_succ]

/-- Variance of average of `T` independent copies of `f` with mean `μ`. -/
lemma uExp_avg_sq_indep (T R : ℕ) (hT : 0 < T) (f : (Fin R → Bool) → ℝ) (μ : ℝ)
    (hmean : uExp f = μ) :
    uExp (fun t : Fin (T * R) → Bool =>
      ((∑ i : Fin T, f (sliceTape T R t i)) / (T : ℝ) - μ) ^ 2) =
      uExp (fun x : Fin R → Bool => (f x - μ) ^ 2) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hrewrite : ∀ t : Fin (T * R) → Bool,
      ((∑ i : Fin T, f (sliceTape T R t i)) / (T : ℝ) - μ) ^ 2 =
      (1 / (T : ℝ) ^ 2) * ∑ i : Fin T, ∑ j : Fin T,
        (f (sliceTape T R t i) - μ) * (f (sliceTape T R t j) - μ) := fun t => by
    have h1 : (∑ i : Fin T, f (sliceTape T R t i)) / (T : ℝ) - μ =
        (∑ i : Fin T, (f (sliceTape T R t i) - μ)) / (T : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ μ hTpos.ne']
    rw [h1, div_pow, sq (∑ i : Fin T, (f (sliceTape T R t i) - μ)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm, one_div]
    simp_rw [Finset.mul_sum]
  simp_rw [hrewrite, uExp_const_mul, uExp_sum]
  have hpair : ∀ i j : Fin T,
      uExp (fun t : Fin (T * R) → Bool =>
        (f (sliceTape T R t i) - μ) * (f (sliceTape T R t j) - μ)) =
      if i = j then uExp (fun x => (f x - μ) ^ 2) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      let g : Fin T → (Fin R → Bool) → ℝ := fun k x =>
        if k = i then (f x - μ) ^ 2 else 1
      have hprod : (fun t : Fin (T * R) → Bool =>
          (f (sliceTape T R t i) - μ) * (f (sliceTape T R t i) - μ)) =
          (fun t => ∏ k : Fin T, g k (sliceTape T R t k)) := by
        funext t
        dsimp [g]
        rw [Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), sq]
      rw [hprod, uExp_fin_prod T R g]
      have : ∀ k : Fin T, uExp (g k) = if k = i then uExp (fun x => (f x - μ) ^ 2) else 1 := fun k => by
        dsimp [g]; by_cases hk : k = i <;> simp [hk, uExp_const]
      simp_rw [this]
      rw [Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    · rw [if_neg hij]
      let g : Fin T → (Fin R → Bool) → ℝ := fun k x =>
        if k = i then (f x - μ) else if k = j then (f x - μ) else 1
      have hprod : (fun t : Fin (T * R) → Bool =>
          (f (sliceTape T R t i) - μ) * (f (sliceTape T R t j) - μ)) =
          (fun t => ∏ k : Fin T, g k (sliceTape T R t k)) := by
        funext t
        dsimp [g]
        have h1 : ∀ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then (f (sliceTape T R t k) - μ)
             else if k = j then (f (sliceTape T R t k) - μ) else 1) = 1 := fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk1, hk2]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            Finset.prod_eq_one h1]
        simp [Ne.symm hij]
      rw [hprod, uExp_fin_prod T R g]
      have hzero : uExp (g i) = 0 := by
        simp [g, uExp_sub, uExp_const, hmean]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  simp_rw [hpair]
  simp [Finset.sum_ite_eq', Finset.card_univ, Fintype.card_fin]
  field_simp

end UniformProb

/-! ### Order-statistic median without sorting + Binomial median boosting -/

section MedianBoost

/-- Compute the lower median of a function `v : Fin T → ℕ` (for odd `T = 2*h + 1`, unique). -/
def finMedian {T : ℕ} (v : Fin T → ℕ) : ℕ :=
  let h := T / 2
  ((List.finRange T).find? fun i =>
    decide (((Finset.univ.filter fun j => v j < v i).card ≤ h) ∧
            (h + 1 ≤ (Finset.univ.filter fun j => v j ≤ v i).card))).elim 0 v

lemma exists_median_index {T : ℕ} (hT : 0 < T) (v : Fin T → ℕ) :
    ∃ i : Fin T,
      (Finset.univ.filter fun j => v j < v i).card ≤ T / 2 ∧
      T / 2 + 1 ≤ (Finset.univ.filter fun j => v j ≤ v i).card := by
  let S := Finset.univ.image v
  have hS : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let good := S.filter (fun y => T / 2 + 1 ≤ (Finset.univ.filter fun j => v j ≤ y).card)
  have hgood : good.Nonempty := by
    let ymax := S.max' hS
    have hymax : ymax ∈ S := S.max'_mem hS
    refine ⟨ymax, Finset.mem_filter.mpr ⟨hymax, ?_⟩⟩
    have hall : Finset.univ.filter (fun j => v j ≤ ymax) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' S (v j) (Finset.mem_image_of_mem v (Finset.mem_univ j))
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  let y := good.min' hgood
  have hy_mem : y ∈ good := Finset.min'_mem good hgood
  have hy_S : y ∈ S := (Finset.mem_filter.mp hy_mem).1
  have hy_ge : T / 2 + 1 ≤ (Finset.univ.filter fun j => v j ≤ y).card :=
    (Finset.mem_filter.mp hy_mem).2
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy_S
  rw [← hi] at hy_ge
  refine ⟨i, ?_, hy_ge⟩
  by_contra hgt
  push_neg at hgt
  let L := Finset.univ.filter fun j => v j < v i
  have hLpos : 0 < L.card := by change 0 < (Finset.univ.filter fun j => v j < v i).card; omega
  have hL : L.Nonempty := Finset.card_pos.mp hLpos
  let z := (L.image v).max' (Finset.image_nonempty.mpr hL)
  have hz_mem : z ∈ L.image v := Finset.max'_mem _ _
  obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.mem_image.mp hz_mem
  have hj₀_lt : v j₀ < v i := (Finset.mem_filter.mp hj₀).2
  have hsub : L ⊆ Finset.univ.filter fun j => v j ≤ v j₀ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hj₀eq]
    exact Finset.le_max' (L.image v) (v j) (Finset.mem_image_of_mem v hj)
  have hcard : T / 2 + 1 ≤ (Finset.univ.filter fun j => v j ≤ v j₀).card :=
    (show T / 2 + 1 ≤ L.card by change T / 2 + 1 ≤ (Finset.univ.filter fun j => v j < v i).card; omega).trans
      (Finset.card_le_card hsub)
  have hj₀_good : v j₀ ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ j₀), hcard⟩
  have hle : y ≤ v j₀ := Finset.min'_le good (v j₀) hj₀_good
  rw [← hi] at hle
  omega

lemma finMedian_in_interval {h lo hi : ℕ} (v : Fin (2 * h + 1) → ℕ)
    (hgood : h + 1 ≤ (Finset.univ.filter fun j => lo ≤ v j ∧ v j ≤ hi).card) :
    lo ≤ finMedian v ∧ finMedian v ≤ hi := by
  have hex := exists_median_index (by omega : 0 < 2 * h + 1) v
  have hdiv : (2 * h + 1) / 2 = h := by omega
  unfold finMedian
  simp only [hdiv]
  let pred : Fin (2 * h + 1) → Bool := fun i =>
    decide ((Finset.univ.filter fun j => v j < v i).card ≤ h ∧
            h + 1 ≤ (Finset.univ.filter fun j => v j ≤ v i).card)
  have hfind : ∃ i, (List.finRange (2 * h + 1)).find? pred = some i := by
    obtain ⟨i₀, h1, h2⟩ := hex
    rw [hdiv] at h1 h2
    have hmem : i₀ ∈ List.finRange (2 * h + 1) := List.mem_finRange i₀
    cases hf : (List.finRange (2 * h + 1)).find? pred with
    | none =>
      have := List.find?_eq_none.mp hf i₀ hmem
      simp [pred, h1] at this
      omega
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hi_find⟩ := hfind
  change ((List.finRange (2 * h + 1)).find? pred).elim 0 v |> fun m => lo ≤ m ∧ m ≤ hi
  rw [hi_find]
  simp only [Option.elim_some]
  have hprop := List.find?_some hi_find
  simp only [pred, decide_eq_true_eq] at hprop
  obtain ⟨hlt_le, hle_ge⟩ := hprop
  constructor
  · by_contra hlt
    push_neg at hlt
    let Aset := Finset.univ.filter fun j : Fin (2 * h + 1) => v j ≤ v i
    let Bset := Finset.univ.filter fun j : Fin (2 * h + 1) => lo ≤ v j ∧ v j ≤ hi
    have hdisj : Disjoint Aset Bset := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    have hsum : (Aset ∪ Bset).card = Aset.card + Bset.card := Finset.card_union_of_disjoint hdisj
    have hle_univ : (Aset ∪ Bset).card ≤ 2 * h + 1 := by
      simpa using Finset.card_le_univ (Aset ∪ Bset)
    change h + 1 ≤ Aset.card at hle_ge
    change h + 1 ≤ Bset.card at hgood
    omega
  · by_contra hgt
    push_neg at hgt
    let Aset := Finset.univ.filter fun j : Fin (2 * h + 1) => lo ≤ v j ∧ v j ≤ hi
    let Bset := Finset.univ.filter fun j : Fin (2 * h + 1) => v j < v i
    have hsub : Aset ⊆ Bset := by
      intro j hj
      simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have hle := Finset.card_le_card hsub
    change h + 1 ≤ Aset.card at hgood
    change Bset.card ≤ h at hlt_le
    omega

/-- Binomial tail for `2*h + 1` independent trials each failing with probability `≤ 1/8`. -/
lemma median_boost_bound (h R : ℕ) (good : (Fin R → Bool) → Prop) [DecidablePred good]
    (hfail : uProb (fun x => ¬ good x) ≤ 1 / 8) :
    uProb (fun t : Fin ((2 * h + 1) * R) → Bool =>
      (Finset.univ.filter fun i : Fin (2 * h + 1) => good (sliceTape (2 * h + 1) R t i)).card ≤ h) ≤
      1 / (2 : ℝ) ^ (h + 2) := by
  let T := 2 * h + 1
  let badSets := (Finset.univ : Finset (Finset (Fin T))).filter (fun S => h + 1 ≤ S.card)
  have hcover : ∀ t : Fin (T * R) → Bool,
      (Finset.univ.filter fun i : Fin T => good (sliceTape T R t i)).card ≤ h →
      ∃ S ∈ badSets, ∀ i ∈ S, ¬ good (sliceTape T R t i) := by
    intro t hcard
    let B := Finset.univ.filter fun i : Fin T => ¬ good (sliceTape T R t i)
    have hcompl : (Finset.univ.filter fun i : Fin T => good (sliceTape T R t i)).card + B.card = T := by
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin T => good (sliceTape T R t i))
      simpa [B] using this
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have h1 := (uProb_mono hcover).trans (uProb_exists_le badSets
    (fun S t => ∀ i ∈ S, ¬ good (sliceTape T R t i)))
  have hterm : ∀ S ∈ badSets,
      uProb (fun t : Fin (T * R) → Bool => ∀ i ∈ S, ¬ good (sliceTape T R t i)) ≤
        (1 / 8 : ℝ) ^ (h + 1) := by
    intro S hS
    have hScard : h + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
    rw [uProb_eq_uExp]
    let g : Fin T → (Fin R → Bool) → ℝ := fun i x =>
      if i ∈ S then (if ¬ good x then (1 : ℝ) else 0) else 1
    have hprod : (fun t : Fin (T * R) → Bool =>
        if (∀ i ∈ S, ¬ good (sliceTape T R t i)) then (1 : ℝ) else 0) =
        (fun t => ∏ i : Fin T, g i (sliceTape T R t i)) := by
      funext t
      dsimp [g]
      by_cases hall : ∀ i ∈ S, ¬ good (sliceTape T R t i)
      · rw [if_pos hall]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [hi, hall i hi]
        · simp [hi]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨i, hi, hgi⟩ := hall
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hgi])
    rw [hprod, uExp_fin_prod T R g]
    have hfactor : ∀ i : Fin T, uExp (g i) ≤ if i ∈ S then (1 / 8 : ℝ) else 1 := fun i => by
      dsimp [g]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [← uProb_eq_uExp]
        exact hfail
      · simp [hi, uExp_const]
    calc ∏ i : Fin T, uExp (g i)
        ≤ ∏ i : Fin T, (if i ∈ S then (1 / 8 : ℝ) else 1) :=
          Finset.prod_le_prod (fun i _ => uExp_nonneg fun x => by
            dsimp [g]; by_cases hi : i ∈ S <;> by_cases hgx : good x <;> simp [hi, hgx])
            (fun i _ => hfactor i)
      _ = (1 / 8 : ℝ) ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 1
          simp
      _ ≤ (1 / 8 : ℝ) ^ (h + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hScard
  calc uProb (fun t : Fin (T * R) → Bool =>
        (Finset.univ.filter fun i : Fin T => good (sliceTape T R t i)).card ≤ h)
      ≤ ∑ S ∈ badSets, uProb (fun t => ∀ i ∈ S, ¬ good (sliceTape T R t i)) := h1
    _ ≤ ∑ _S ∈ badSets, (1 / 8 : ℝ) ^ (h + 1) := Finset.sum_le_sum hterm
    _ = (badSets.card : ℝ) * (1 / 8 : ℝ) ^ (h + 1) := by simp
    _ ≤ (2 : ℝ) ^ T * (1 / 8 : ℝ) ^ (h + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : badSets.card ≤ 2 ^ T := by
          calc badSets.card ≤ (Finset.univ : Finset (Finset (Fin T))).card :=
                Finset.card_le_univ _
            _ = 2 ^ T := by simp [Fintype.card_finset]
        exact_mod_cast hle
    _ = 1 / (2 : ℝ) ^ (h + 2) := by
        have h8 : (1 / 8 : ℝ) ^ (h + 1) = 1 / ((2 : ℝ) ^ 3) ^ (h + 1) := by
          rw [one_div, one_div, inv_pow]; norm_num
        rw [h8, ← pow_mul]
        have hpow : (2 : ℝ) ^ (3 * (h + 1)) = (2 : ℝ) ^ (2 * h + 1) * (2 : ℝ) ^ (h + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [show T = 2 * h + 1 from rfl, hpow]
        field_simp

end MedianBoost

/-! ### Adaptive Query Decision Tree Uniformity Lemma -/

section QueryTree

/-- An `R`-step adaptive binary decision tree querying addresses in `Addr`. -/
inductive QTree (Addr : Type*) (β : Type*) : ℕ → Type _
  | leaf (b : β) : QTree Addr β 0
  | node (a : Addr) (next : Bool → QTree Addr β R) : QTree Addr β (R + 1)

/-- Validity: every query lies in the remaining available set `avail`, and is never re-queried. -/
def QTree.Valid {Addr : Type*} [DecidableEq Addr] {β : Type*} :
    ∀ {R : ℕ}, Finset Addr → QTree Addr β R → Prop
  | 0, _, .leaf _ => True
  | _ + 1, avail, .node a next => a ∈ avail ∧ ∀ b, (next b).Valid (avail.erase a)

/-- Evaluate a query tree against an ideal full-address oracle `ω : Addr → Bool`. -/
def QTree.evalIdeal {Addr : Type*} {β : Type*} :
    ∀ {R : ℕ}, (Addr → Bool) → QTree Addr β R → β
  | 0, _, .leaf b => b
  | _ + 1, ω, .node a next => (next (ω a)).evalIdeal ω

/-- Evaluate a query tree against a finite sequential bit tape `t : Fin R → Bool`. -/
def QTree.evalTape {Addr : Type*} {β : Type*} :
    ∀ {R : ℕ}, (Fin R → Bool) → QTree Addr β R → β
  | 0, _, .leaf b => b
  | _ + 1, t, .node _ next => (next (t 0)).evalTape (fun i => t i.succ)

/-- Evaluate a valid query tree against a partial oracle defined on `avail`. -/
def QTree.evalSub {Addr : Type*} [DecidableEq Addr] {β : Type*} :
    ∀ {R : ℕ} {avail : Finset Addr}, (avail → Bool) → (T : QTree Addr β R) → T.Valid avail → β
  | 0, _, _, .leaf b, _ => b
  | _ + 1, _, ω, .node a next, hV =>
      (next (ω ⟨a, hV.1⟩)).evalSub (fun x => ω ⟨x.1, Finset.mem_of_mem_erase x.2⟩) (hV.2 _)

lemma QTree.evalSub_eq_evalIdeal {Addr : Type*} [DecidableEq Addr] {β : Type*} :
    ∀ {R : ℕ} {avail : Finset Addr} (ω : Addr → Bool) (T : QTree Addr β R) (hV : T.Valid avail),
      T.evalSub (fun x => ω x.1) hV = T.evalIdeal ω
  | 0, _, _, .leaf _, _ => rfl
  | _ + 1, _, ω, .node _ next, hV =>
      QTree.evalSub_eq_evalIdeal ω (next _) (hV.2 _)

/-- **Decision-Tree Uniformity Lemma**: For any valid non-repeating adaptive query tree,
evaluating against uniform `avail → Bool` gives the exact same expectation as evaluating
against a uniform sequential tape `Fin R → Bool`. -/
lemma QTree.uExp_evalSub_eq_evalTape {Addr : Type*} [DecidableEq Addr] {β : Type*} :
    ∀ {R : ℕ} {avail : Finset Addr} (T : QTree Addr β R) (hV : T.Valid avail) (g : β → ℝ),
      uExp (fun ω : avail → Bool => g (T.evalSub ω hV)) =
      uExp (fun t : Fin R → Bool => g (T.evalTape t))
  | 0, _, .leaf b, _, g => by
      simp [QTree.evalSub, QTree.evalTape, uExp_const]
  | R + 1, avail, .node a next, hV, g => by
      rw [uExp_erase avail hV.1, uExp_fin_succ R]
      have hf : (fun ω : avail.erase a → Bool =>
            g ((QTree.node a next).evalSub
              (fun x => if h : x.1 = a then false else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩)
              hV)) =
            (fun ω : avail.erase a → Bool => g ((next false).evalSub ω (hV.2 false))) := by
        funext ω
        simp only [QTree.evalSub, ↓reduceDIte]
        congr 2
        funext ⟨x, hx⟩
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [hne]
      have ht : (fun ω : avail.erase a → Bool =>
            g ((QTree.node a next).evalSub
              (fun x => if h : x.1 = a then true else ω ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩)
              hV)) =
            (fun ω : avail.erase a → Bool => g ((next true).evalSub ω (hV.2 true))) := by
        funext ω
        simp only [QTree.evalSub, ↓reduceDIte]
        congr 2
        funext ⟨x, hx⟩
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [hne]
      rw [hf, ht,
          QTree.uExp_evalSub_eq_evalTape (next false) (hV.2 false) g,
          QTree.uExp_evalSub_eq_evalTape (next true) (hV.2 true) g]
      rfl

theorem QTree.uExp_evalIdeal_eq_evalTape {Addr : Type*} [Fintype Addr] [DecidableEq Addr]
    {β : Type*} {R : ℕ} (T : QTree Addr β R) (hV : T.Valid Finset.univ) (g : β → ℝ) :
    uExp (fun ω : Addr → Bool => g (T.evalIdeal ω)) =
    uExp (fun t : Fin R → Bool => g (T.evalTape t)) := by
  let e : { x : Addr // x ∈ (Finset.univ : Finset Addr) } ≃ Addr :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← uExp_equiv e, ← QTree.uExp_evalSub_eq_evalTape T hV g]
  congr 1; funext ω
  have h1 : (fun x : { x : Addr // x ∈ (Finset.univ : Finset Addr) } => (ω ∘ e.symm) x.1) = ω := by
    funext ⟨x, hx⟩; rfl
  rw [← QTree.evalSub_eq_evalIdeal (ω ∘ e.symm) T hV, h1]

theorem QTree.uProb_evalIdeal_eq_evalTape {Addr : Type*} [Fintype Addr] [DecidableEq Addr]
    {β : Type*} {R : ℕ} (T : QTree Addr β R) (hV : T.Valid Finset.univ)
    (P : β → Prop) [DecidablePred P] :
    uProb (fun ω : Addr → Bool => P (T.evalIdeal ω)) =
    uProb (fun t : Fin R → Bool => P (T.evalTape t)) := by
  rw [uProb_eq_uExp, uProb_eq_uExp]
  exact QTree.uExp_evalIdeal_eq_evalTape T hV (fun b => if P b then 1 else 0)

end QueryTree

end OMA.S_mo_199797.ProbTools

-- ==================== stage3b_nfa_ideal.lean ====================
namespace OMA.S_mo_199797.NFAIdeal

open OMA.S_mo_199797.Analytic OMA.S_mo_199797.ProbTools

/-!
# Ideal Single-Trial Layer-Split Meel-de Colnet Estimator
Proves exact first-order probability, second-order upper bound via derivation runs,
variance bound, and expected sample size bound on the ideal product space `TrialAddr → Bool`.
-/

section DisjointSupport

variable {Addr : Type*} [Fintype Addr] [DecidableEq Addr]

lemma uProb_congr {P Q : (Addr → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω ↔ Q ω) : uProb P = uProb Q := by
  unfold uProb
  congr 1
  exact_mod_cast congrArg Finset.card (Finset.filter_congr fun ω _ => h ω)

/-- A function `f : (Addr → Bool) → ℝ` depends only on coordinates in `S : Finset Addr`. -/
def DependsOn (S : Finset Addr) (f : (Addr → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Addr → Bool, (∀ a ∈ S, ω₁ a = ω₂ a) → f ω₁ = f ω₂

/-- Expectation of a product of two functions with disjoint coordinate supports factors! -/
lemma uExp_mul_of_disjoint {S₁ S₂ : Finset Addr} (hdisj : Disjoint S₁ S₂)
    {f g : (Addr → Bool) → ℝ} (hf : DependsOn S₁ f) (hg : DependsOn S₂ g) :
    uExp (fun ω => f ω * g ω) = uExp f * uExp g := by
  let e : {a // a ∈ S₁} ⊕ {a // a ∉ S₁} ≃ Addr :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun a => if h : a ∈ S₁ then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
      left_inv := by rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> simp [ha]
      right_inv := by intro a; by_cases h : a ∈ S₁ <;> simp [h] }
  let f' : ({a // a ∈ S₁} → Bool) → ℝ := fun x =>
    f (fun a => if h : a ∈ S₁ then x ⟨a, h⟩ else false)
  let g' : ({a // a ∉ S₁} → Bool) → ℝ := fun y =>
    g (fun a => if h : a ∉ S₁ then y ⟨a, h⟩ else false)
  have hf_eq : ∀ ω : {a // a ∈ S₁} ⊕ {a // a ∉ S₁} → Bool,
      f (ω ∘ e.symm) = f' (ω ∘ Sum.inl) := fun ω => by
    apply hf
    intro a ha
    simp [e, ha]
  have hg_eq : ∀ ω : {a // a ∈ S₁} ⊕ {a // a ∉ S₁} → Bool,
      g (ω ∘ e.symm) = g' (ω ∘ Sum.inr) := fun ω => by
    apply hg
    intro a ha
    have hnot : a ∉ S₁ := Finset.disjoint_right.mp hdisj ha
    simp [e, hnot]
  rw [← uExp_equiv e (fun ω => f ω * g ω), ← uExp_equiv e f, ← uExp_equiv e g]
  have h1 : (fun ω => f (ω ∘ e.symm) * g (ω ∘ e.symm)) =
      (fun ω => f' (ω ∘ Sum.inl) * g' (ω ∘ Sum.inr)) := by
    funext ω; rw [hf_eq, hg_eq]
  have h2 : (fun ω => f (ω ∘ e.symm)) =
      (fun ω => f' (ω ∘ Sum.inl) * (fun _ => (1 : ℝ)) (ω ∘ Sum.inr)) := by
    funext ω; simp [hf_eq]
  have h3 : (fun ω => g (ω ∘ e.symm)) =
      (fun ω => (fun _ => (1 : ℝ)) (ω ∘ Sum.inl) * g' (ω ∘ Sum.inr)) := by
    funext ω; simp [hg_eq]
  rw [h1, h2, h3,
      uExp_mul_indep f' g',
      uExp_mul_indep f' (fun _ => (1 : ℝ)),
      uExp_mul_indep (fun _ => (1 : ℝ)) g',
      uExp_const, uExp_const]
  ring

lemma uProb_and_of_disjoint {S₁ S₂ : Finset Addr} (hdisj : Disjoint S₁ S₂)
    {P Q : (Addr → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : DependsOn S₁ (fun ω => if P ω then (1 : ℝ) else 0))
    (hQ : DependsOn S₂ (fun ω => if Q ω then (1 : ℝ) else 0)) :
    uProb (fun ω => P ω ∧ Q ω) = uProb P * uProb Q := by
  rw [uProb_eq_uExp, uProb_eq_uExp, uProb_eq_uExp, ← uExp_mul_of_disjoint hdisj hP hQ]
  congr 1; funext ω
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]

lemma dependsOn_ite {S : Finset Addr} {P : (Addr → Bool) → Prop} [DecidablePred P]
    (h : ∀ ω₁ ω₂ : Addr → Bool, (∀ a ∈ S, ω₁ a = ω₂ a) → (P ω₁ ↔ P ω₂)) :
    DependsOn S (fun ω => if P ω then (1 : ℝ) else 0) := by
  intro ω₁ ω₂ heq
  dsimp only
  rw [if_congr (h ω₁ ω₂ heq) rfl rfl]

/-- Probability that `d` distinct addresses are all `true` is `1 / 2 ^ d`. -/
lemma uProb_allTrue_finset (S : Finset Addr) :
    uProb (fun ω : Addr → Bool => ∀ a ∈ S, ω a = true) = 1 / (2 : ℝ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [uProb_eq_uExp]
    simp [uExp_const]
  | @insert a S ha ih =>
    have hdisj : Disjoint ({a} : Finset Addr) S := Finset.disjoint_singleton_left.mpr ha
    rw [uProb_congr (Q := fun ω => ω a = true ∧ ∀ x ∈ S, ω x = true)
          (fun ω => by simp [Finset.mem_insert]),
        uProb_and_of_disjoint hdisj]
    · have hsingle : uProb (fun ω : Addr → Bool => ω a = true) = 1 / 2 := by
        rw [uProb_eq_uExp]
        let e : {x // x ∈ (Finset.univ : Finset Addr)} ≃ Addr :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, Finset.mem_univ x⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← uExp_equiv e]
        rw [uExp_erase Finset.univ (Finset.mem_univ a)]
        simp [e, uExp_const]
      rw [hsingle, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · exact dependsOn_ite fun ω₁ ω₂ h => by rw [h a (Finset.mem_singleton_self a)]
    · exact dependsOn_ite fun ω₁ ω₂ h => by
        constructor <;> intro hx x hxS <;> [rw [← h x hxS]; rw [h x hxS]] <;> exact hx x hxS

end DisjointSupport

/-! ### Unrolled NFA Languages, Canonical Predecessors, and Derivation Runs -/

section DerivationRuns

variable (A : InputNFA)

/-- Set of length-`ℓ` words (as `Fin ℓ → Fin σ`) running from `p` to `v`. -/
noncomputable def lang (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount) :
    Finset (Fin ℓ → Fin A.alphabetSize) := by
  classical
  exact Finset.univ.filter fun w => v ∈ A.toNFA.evalFrom {p} (List.ofFn w)

noncomputable def reachBool (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount) : Bool := by
  classical
  exact decide ((lang A p ℓ v).Nonempty)

lemma mem_lang {p : Fin A.stateCount} {ℓ : ℕ} {v : Fin A.stateCount}
    {w : Fin ℓ → Fin A.alphabetSize} :
    w ∈ lang A p ℓ v ↔ v ∈ A.toNFA.evalFrom {p} (List.ofFn w) := by
  classical
  simp [lang]

lemma lang_card_eq_words (p v : Fin A.stateCount) (ℓ : ℕ) :
    (lang A p ℓ v).card = (Analytic.words A {p} {v} ℓ).card := by
  classical
  unfold lang Analytic.words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  congr 1; ext w
  simp [Analytic.Runs]

lemma lang_zero_mem {p v : Fin A.stateCount} {w : Fin 0 → Fin A.alphabetSize} :
    w ∈ lang A p 0 v ↔ v = p := by
  rw [mem_lang]
  simp [List.ofFn_zero]

lemma lang_zero_card (p : Fin A.stateCount) : (lang A p 0 p).card = 1 := by
  have hall : lang A p 0 p = Finset.univ := by
    ext w; simp only [lang_zero_mem, Finset.mem_univ]
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp

lemma list_ofFn_init_snoc {α : Type*} {ℓ : ℕ} (w : Fin (ℓ + 1) → α) :
    List.ofFn w = List.ofFn (Fin.init w) ++ [w (Fin.last ℓ)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma mem_lang_succ {p v : Fin A.stateCount} {ℓ : ℕ} {w : Fin (ℓ + 1) → Fin A.alphabetSize} :
    w ∈ lang A p (ℓ + 1) v ↔
      ∃ u : Fin A.stateCount, Fin.init w ∈ lang A p ℓ u ∧
        A.transition u (w (Fin.last ℓ)) v = true := by
  rw [mem_lang, list_ofFn_init_snoc, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  constructor
  · rintro ⟨u, hu, hv⟩
    rw [NFA.evalFrom_singleton, NFA.mem_stepSet] at hv
    obtain ⟨u', hu', hstep⟩ := hv
    have heq : u' = u := hu'
    rw [heq] at hstep
    exact ⟨u, (mem_lang A).mpr hu, hstep⟩
  · rintro ⟨u, hu, hstep⟩
    refine ⟨u, (mem_lang A).mp hu, ?_⟩
    rw [NFA.evalFrom_singleton, NFA.mem_stepSet]
    exact ⟨u, rfl, hstep⟩

lemma lang_card_mono_edge {p u v : Fin A.stateCount} {ℓ : ℕ} {a : Fin A.alphabetSize}
    (htr : A.transition u a v = true) :
    (lang A p ℓ u).card ≤ (lang A p (ℓ + 1) v).card := by
  refine Finset.card_le_card_of_injOn (fun w => Fin.snoc w a) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, mem_lang_succ]
    refine ⟨u, ?_, ?_⟩
    · simpa [Fin.init_snoc] using hw
    · simpa [Fin.snoc_last] using htr
  · intro w₁ _ w₂ _ heq
    funext i
    have h := congrFun heq i.castSucc
    simpa [Fin.snoc_castSucc] using h

/-- Canonical smallest predecessor of `w` into `v` at layer `ℓ + 1`. -/
noncomputable def canonPred (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount)
    (w : Fin (ℓ + 1) → Fin A.alphabetSize) : Fin A.stateCount := by
  classical
  exact ((List.finRange A.stateCount).find? fun u =>
    decide (Fin.init w ∈ lang A p ℓ u ∧ A.transition u (w (Fin.last ℓ)) v = true)).getD p

lemma canonPred_spec {p v : Fin A.stateCount} {ℓ : ℕ} {w : Fin (ℓ + 1) → Fin A.alphabetSize}
    (hw : w ∈ lang A p (ℓ + 1) v) :
    let u := canonPred A p ℓ v w
    Fin.init w ∈ lang A p ℓ u ∧
    A.transition u (w (Fin.last ℓ)) v = true ∧
    ∀ u' : Fin A.stateCount, u' < u → A.transition u' (w (Fin.last ℓ)) v = true →
      Fin.init w ∉ lang A p ℓ u' := by
  classical
  obtain ⟨u₀, hu₀_lang, hu₀_tr⟩ := (mem_lang_succ A).mp hw
  unfold canonPred
  generalize_proofs
  set pred : Fin A.stateCount → Bool := fun u =>
    decide (Fin.init w ∈ lang A p ℓ u ∧ A.transition u (w (Fin.last ℓ)) v = true)
  cases hf : (List.finRange A.stateCount).find? pred with
  | none =>
    have := List.find?_eq_none.mp hf u₀ (List.mem_finRange u₀)
    simp [pred, hu₀_lang, hu₀_tr] at this
  | some u =>
    simp only [Option.getD_some]
    obtain ⟨hpred, idx, hidx_lt, hidx_eq, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
    simp only [pred, decide_eq_true_eq] at hpred
    refine ⟨hpred.1, hpred.2, ?_⟩
    intro u' hu'_lt hu'_tr hu'_lang
    have hlen : (List.finRange A.stateCount).length = A.stateCount := List.length_finRange
    have hu_eq : u.1 = idx := by
      have hget : (List.finRange A.stateCount)[idx]'hidx_lt = ⟨idx, by omega⟩ := by simp
      rw [← hidx_eq, hget]
    have hu'_lt_idx : u'.1 < idx := by omega
    have hbad := hbefore u'.1 hu'_lt_idx
    have hget : (List.finRange A.stateCount)[u'.1]'(by omega) = u' := by simp
    rw [hget] at hbad
    simp [pred, hu'_lang, hu'_tr] at hbad

lemma canonPred_unique {p v u : Fin A.stateCount} {ℓ : ℕ} {w : Fin (ℓ + 1) → Fin A.alphabetSize}
    (h1 : Fin.init w ∈ lang A p ℓ u) (h2 : A.transition u (w (Fin.last ℓ)) v = true)
    (h3 : ∀ u' : Fin A.stateCount, u' < u → A.transition u' (w (Fin.last ℓ)) v = true →
      Fin.init w ∉ lang A p ℓ u') :
    canonPred A p ℓ v w = u := by
  have hw : w ∈ lang A p (ℓ + 1) v := (mem_lang_succ A).mpr ⟨u, h1, h2⟩
  obtain ⟨hc1, hc2, hc3⟩ := canonPred_spec A hw
  set c := canonPred A p ℓ v w
  rcases lt_trichotomy c u with hlt | heq | hgt
  · exact absurd hc1 (h3 c hlt hc2)
  · exact heq
  · exact absurd h1 (hc3 u hgt h2)

/-- Take the prefix of length `j ≤ ℓ` of a word `w : Fin ℓ → Fin σ`. -/
def takeWord {σ ℓ j : ℕ} (hj : j ≤ ℓ) (w : Fin ℓ → Fin σ) : Fin j → Fin σ :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩

/-- Suffix of length `ℓ - j` of `w : Fin ℓ → Fin σ`. -/
def dropWord {σ ℓ j : ℕ} (hj : j ≤ ℓ) (w : Fin ℓ → Fin σ) : Fin (ℓ - j) → Fin σ :=
  fun i => w ⟨j + i.1, by omega⟩

lemma takeWord_ofFn_append {σ ℓ j : ℕ} (hj : j ≤ ℓ) (w : Fin ℓ → Fin σ) :
    List.ofFn (takeWord hj w) ++ List.ofFn (dropWord hj w) = List.ofFn w := by
  refine List.ext_getElem (by simp; omega) ?_
  intro k hk1 hk2
  simp only [List.length_append, List.length_ofFn] at hk1 hk2
  by_cases hkj : k < j
  · rw [List.getElem_append_left (by simpa using hkj)]
    simp [takeWord]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkj)]
    simp only [List.length_ofFn, List.getElem_ofFn, dropWord]
    congr 1; ext; dsimp only; omega

/-- State at level `j ≤ ℓ` along the derivation run of `w` into `v`. -/
noncomputable def derivState (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v : Fin A.stateCount) (w : Fin ℓ → Fin A.alphabetSize) (j : ℕ), j ≤ ℓ →
      Fin A.stateCount
  | 0, v, _, _, _ => v
  | ℓ + 1, v, w, j, hj =>
      if h : j = ℓ + 1 then v
      else derivState p ℓ (canonPred A p ℓ v w) (Fin.init w) j (by omega)

lemma derivState_self (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount)
    (w : Fin ℓ → Fin A.alphabetSize) :
    derivState A p ℓ v w ℓ le_rfl = v := by
  cases ℓ <;> simp [derivState]

lemma derivState_spec (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v : Fin A.stateCount) (w : Fin ℓ → Fin A.alphabetSize),
      w ∈ lang A p ℓ v →
      ∀ (j : ℕ) (hj : j ≤ ℓ),
        takeWord hj w ∈ lang A p j (derivState A p ℓ v w j hj) ∧
        v ∈ A.toNFA.evalFrom {derivState A p ℓ v w j hj} (List.ofFn (dropWord hj w))
  | 0, v, w, hw, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      have hv : v = p := (lang_zero_mem A).mp hw
      subst hv
      simp [derivState, lang_zero_mem, List.ofFn_zero]
  | ℓ + 1, v, w, hw, j, hj => by
      by_cases htop : j = ℓ + 1
      · subst htop
        rw [derivState_self]
        constructor
        · have : takeWord le_rfl w = w := by funext i; rfl
          rw [this]; exact hw
        · have : List.ofFn (dropWord (le_rfl : ℓ + 1 ≤ ℓ + 1) w) = [] := by
            simp [List.ofFn_zero]
          rw [this]; simp
      · have hj' : j ≤ ℓ := by omega
        obtain ⟨hinit, htr, _⟩ := canonPred_spec A hw
        set u := canonPred A p ℓ v w
        have hrec := derivState_spec p ℓ u (Fin.init w) hinit j hj'
        have hds : derivState A p (ℓ + 1) v w j hj = derivState A p ℓ u (Fin.init w) j hj' := by
          simp [derivState, htop, u]
        rw [hds]
        constructor
        · have htw : takeWord hj w = takeWord hj' (Fin.init w) := by
            funext i; rfl
          rw [htw]; exact hrec.1
        · have hdw : List.ofFn (dropWord hj w) =
              List.ofFn (dropWord hj' (Fin.init w)) ++ [w (Fin.last ℓ)] := by
            refine List.ext_getElem (by simp; omega) ?_
            intro k hk1 hk2
            simp only [List.length_ofFn, List.length_append, List.length_singleton] at hk1 hk2
            by_cases hk : k < ℓ - j
            · rw [List.getElem_append_left (by simpa using hk)]
              simp [dropWord, Fin.init]
            · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hk)]
              have hk' : k = ℓ - j := by omega
              subst hk'
              simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn,
                dropWord]
              congr 1; ext; simp; omega
          rw [hdw, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
          refine ⟨u, hrec.2, ?_⟩
          rw [NFA.evalFrom_singleton, NFA.mem_stepSet]
          exact ⟨u, rfl, htr⟩

/-- Recursive last common prefix level of two derivation runs at layer `ℓ`. -/
noncomputable def lcpLevel (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v₁ v₂ : Fin A.stateCount) (w₁ w₂ : Fin ℓ → Fin A.alphabetSize), ℕ
  | 0, _, _, _, _ => 0
  | ℓ + 1, v₁, v₂, w₁, w₂ =>
      let u₁ := canonPred A p ℓ v₁ w₁
      let u₂ := canonPred A p ℓ v₂ w₂
      if u₁ = u₂ ∧ Fin.init w₁ = Fin.init w₂ then ℓ
      else lcpLevel p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂)

lemma lcpLevel_lt (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v₁ v₂ : Fin A.stateCount) (w₁ w₂ : Fin (ℓ + 1) → Fin A.alphabetSize),
      lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ ≤ ℓ
  | 0, _, _, _, _ => by simp [lcpLevel]
  | ℓ + 1, v₁, v₂, w₁, w₂ => by
      unfold lcpLevel
      dsimp only
      by_cases h : canonPred A p (ℓ + 1) v₁ w₁ = canonPred A p (ℓ + 1) v₂ w₂ ∧
          Fin.init w₁ = Fin.init w₂
      · rw [if_pos h]
      · rw [if_neg h]
        exact Nat.le_succ_of_le (lcpLevel_lt p ℓ _ _ _ _)

lemma lcpLevel_spec (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v₁ v₂ : Fin A.stateCount) (w₁ w₂ : Fin ℓ → Fin A.alphabetSize),
      w₁ ∈ lang A p ℓ v₁ → w₂ ∈ lang A p ℓ v₂ →
      ∀ (j : ℕ) (hj : j ≤ ℓ), j = lcpLevel A p ℓ v₁ v₂ w₁ w₂ →
        takeWord hj w₁ = takeWord hj w₂ ∧
        derivState A p ℓ v₁ w₁ j hj = derivState A p ℓ v₂ w₂ j hj
  | 0, v₁, v₂, w₁, w₂, hw₁, hw₂, j, hj, _ => by
      have hj0 : j = 0 := by omega
      subst hj0
      have h1 : v₁ = p := (lang_zero_mem A).mp hw₁
      have h2 : v₂ = p := (lang_zero_mem A).mp hw₂
      subst h1; subst h2
      refine ⟨by funext i; exact Fin.elim0 i, rfl⟩
  | ℓ + 1, v₁, v₂, w₁, w₂, hw₁, hw₂, j, hj, hjeq => by
      have hlt : j ≤ ℓ := by rw [hjeq]; exact lcpLevel_lt A p ℓ v₁ v₂ w₁ w₂
      have hne : j ≠ ℓ + 1 := by omega
      simp only [derivState, hne, ↓reduceDIte]
      simp only [lcpLevel] at hjeq
      set u₁ := canonPred A p ℓ v₁ w₁
      set u₂ := canonPred A p ℓ v₂ w₂
      by_cases hsame : u₁ = u₂ ∧ Fin.init w₁ = Fin.init w₂
      · rw [if_pos hsame] at hjeq
        subst hjeq
        obtain ⟨hu, hwi⟩ := hsame
        rw [hu, hwi]
        constructor
        · funext i
          exact congrFun hwi i
        · rfl
      · rw [if_neg hsame] at hjeq
        obtain ⟨h1, _, _⟩ := canonPred_spec A hw₁
        obtain ⟨h2, _, _⟩ := canonPred_spec A hw₂
        have hrec := lcpLevel_spec p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂) h1 h2 j hlt hjeq
        constructor
        · funext i
          exact congrFun hrec.1 i
        · exact hrec.2

/-- **Derivation-path cardinality bound** (Meel-de Colnet Lemma 1):
The number of words `w' ∈ lang A p ℓ v` diverging from `w` at level `j < ℓ` is at most
`|lang A p ℓ v| / |lang A p j u_j|`. -/
lemma derivation_path_card (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount)
    (w : Fin ℓ → Fin A.alphabetSize) (hw : w ∈ lang A p ℓ v) (j : ℕ) (hj : j ≤ ℓ) :
    let u_j := derivState A p ℓ v w j hj
    let Iset := (lang A p ℓ v).filter fun w' => w' ≠ w ∧ lcpLevel A p ℓ v v w w' = j
    (lang A p j u_j).card * Iset.card ≤ (lang A p ℓ v).card := by
  intro u_j Iset
  rw [← Finset.card_product]
  let glue : (Fin j → Fin A.alphabetSize) × (Fin ℓ → Fin A.alphabetSize) →
      (Fin ℓ → Fin A.alphabetSize) := fun z i =>
    if h : i.1 < j then z.1 ⟨i.1, h⟩ else z.2 i
  refine Finset.card_le_card_of_injOn glue ?_ ?_
  · rintro ⟨x, w'⟩ hmem
    obtain ⟨hx, hw'⟩ := Finset.mem_product.mp hmem
    obtain ⟨hw'_lang, _, hjeq⟩ := Finset.mem_filter.mp hw'
    have hlcp := lcpLevel_spec A p ℓ v v w w' hw hw'_lang j hj hjeq.symm
    have hrun := (derivState_spec A p ℓ v w' hw'_lang j hj).2
    rw [← hlcp.2] at hrun
    have hofFn : List.ofFn (glue (x, w')) =
        List.ofFn x ++ List.ofFn (dropWord hj w') := by
      refine List.ext_getElem (by simp; omega) ?_
      intro k hk1 hk2
      simp only [List.length_ofFn, List.length_append] at hk1 hk2
      by_cases hkj : k < j
      · rw [List.getElem_append_left (by simpa using hkj)]
        simp [glue, hkj]
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkj)]
        simp only [List.length_ofFn, List.getElem_ofFn, glue, hkj, ↓reduceDIte, dropWord]
        congr 1; ext; dsimp only; omega
    rw [Finset.mem_coe, mem_lang, hofFn, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨u_j, (mem_lang A).mp hx, hrun⟩
  · rintro ⟨x₁, w₁'⟩ h1 ⟨x₂, w₂'⟩ h2 heq
    obtain ⟨hx₁, hw₁'⟩ := Finset.mem_product.mp h1
    obtain ⟨hx₂, hw₂'⟩ := Finset.mem_product.mp h2
    obtain ⟨hw₁'_lang, _, hj₁⟩ := Finset.mem_filter.mp hw₁'
    obtain ⟨hw₂'_lang, _, hj₂⟩ := Finset.mem_filter.mp hw₂'
    have hlcp₁ := (lcpLevel_spec A p ℓ v v w w₁' hw hw₁'_lang j hj hj₁.symm).1
    have hlcp₂ := (lcpLevel_spec A p ℓ v v w w₂' hw hw₂'_lang j hj hj₂.symm).1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun heq ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩
      simpa [glue, i.2] using this
    · by_cases hij : i.1 < j
      · have h1i := congrFun hlcp₁ ⟨i.1, hij⟩
        have h2i := congrFun hlcp₂ ⟨i.1, hij⟩
        simp only [takeWord] at h1i h2i
        exact h1i.symm.trans h2i
      · have := congrFun heq i
        simpa [glue, hij] using this

end DerivationRuns

/-! ### Ideal Single-Trial Process: First-Order, Second-Order, Variance, and Markov Bounds -/

section IdealTrial

variable (A : InputNFA) (p : Fin A.stateCount)

/-- Bit budget per coin flip for length `m`: `σ ^ m < 2 ^ expCap A m`. -/
def expCap (m : ℕ) : ℕ := m * Nat.size A.alphabetSize + 2

/-- Maximum exponent among reachable predecessors of `v` at layer `ℓ`. -/
noncomputable def predMaxExp (e : ℕ → Fin A.stateCount → ℕ) (ℓ : ℕ) (v : Fin A.stateCount) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : Fin A.stateCount =>
    reachBool A p ℓ u = true ∧ ∃ a : Fin A.alphabetSize, A.transition u a v = true).sup (e ℓ)

lemma le_predMaxExp {e : ℕ → Fin A.stateCount → ℕ} {ℓ : ℕ} {u v : Fin A.stateCount}
    {a : Fin A.alphabetSize} (hu : (lang A p ℓ u).Nonempty) (htr : A.transition u a v = true) :
    e ℓ u ≤ predMaxExp A p e ℓ v := by
  classical
  unfold predMaxExp
  exact Finset.le_sup (f := e ℓ) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, by simp [reachBool, hu], ⟨a, htr⟩⟩)

lemma predMaxExp_le_cap {e : ℕ → Fin A.stateCount → ℕ} {B ℓ : ℕ} {v : Fin A.stateCount}
    (hB : ∀ u, e ℓ u ≤ B) : predMaxExp A p e ℓ v ≤ B := by
  classical
  unfold predMaxExp
  exact Finset.sup_le fun u _ => hB u

/-- Addresses for all independent random bits used in one ideal trial up to layer `k_lay`. -/
inductive TrialAddr (n σ k_lay B : ℕ) : Type
  | edge (ℓ : Fin k_lay) (v u : Fin n) (a : Fin σ) (w : Fin ℓ.1 → Fin σ) (bit : Fin B)
  | post (ℓ : Fin k_lay) (v : Fin n) (w : Fin (ℓ.1 + 1) → Fin σ) (bit : Fin B)
  deriving DecidableEq

/-- Explicit `Fintype` instance for `TrialAddr`. -/
instance instFintypeTrialAddr (n σ k_lay B : ℕ) : Fintype (TrialAddr n σ k_lay B) :=
  let T1 := Σ ℓ : Fin k_lay, Fin n × Fin n × Fin σ × (Fin ℓ.1 → Fin σ) × Fin B
  let T2 := Σ ℓ : Fin k_lay, Fin n × (Fin (ℓ.1 + 1) → Fin σ) × Fin B
  let equiv : TrialAddr n σ k_lay B ≃ T1 ⊕ T2 :=
    { toFun := fun
        | .edge ℓ v u a w bit => Sum.inl ⟨ℓ, v, u, a, w, bit⟩
        | .post ℓ v w bit => Sum.inr ⟨ℓ, v, w, bit⟩
      invFun := fun
        | Sum.inl ⟨ℓ, v, u, a, w, bit⟩ => .edge ℓ v u a w bit
        | Sum.inr ⟨ℓ, v, w, bit⟩ => .post ℓ v w bit
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩) <;> rfl }
  Fintype.ofEquiv (T1 ⊕ T2) equiv.symm

/-- Layer index of an address: `edge` at `ℓ` has layer `2*ℓ`, `post` at `ℓ` has layer `2*ℓ + 1`. -/
def addrLayer {n σ k_lay B : ℕ} : TrialAddr n σ k_lay B → ℕ
  | .edge ℓ _ _ _ _ _ => 2 * ℓ.1
  | .post ℓ _ _ _ => 2 * ℓ.1 + 1

/-- Sub-layer support finset of all addresses strictly below layer `L`. -/
def belowLayer (n σ k_lay B L : ℕ) : Finset (TrialAddr n σ k_lay B) :=
  Finset.univ.filter fun a => addrLayer a < L

/-- Coin flip of probability `2 ^ (-d)`: first `d` bits of `f` are `true`. -/
def coinPass {n σ k_lay B : ℕ} (ω : TrialAddr n σ k_lay B → Bool)
    (f : Fin B → TrialAddr n σ k_lay B) (d : ℕ) : Prop :=
  ∀ i : Fin B, i.1 < d → ω (f i) = true

instance {n σ k_lay B : ℕ} (ω : TrialAddr n σ k_lay B → Bool)
    (f : Fin B → TrialAddr n σ k_lay B) (d : ℕ) : Decidable (coinPass ω f d) := by
  unfold coinPass; infer_instance

/-- Support finset of a `coinPass` check. -/
def coinSupp {n σ k_lay B : ℕ} (f : Fin B → TrialAddr n σ k_lay B) (d : ℕ) :
    Finset (TrialAddr n σ k_lay B) :=
  (Finset.univ.filter fun i : Fin B => i.1 < d).image f

lemma coinPass_iff_forall_supp {n σ k_lay B : ℕ} (ω : TrialAddr n σ k_lay B → Bool)
    (f : Fin B → TrialAddr n σ k_lay B) (d : ℕ) :
    coinPass ω f d ↔ ∀ a ∈ coinSupp f d, ω a = true := by
  simp [coinPass, coinSupp]

lemma coinSupp_card {n σ k_lay B : ℕ} {f : Fin B → TrialAddr n σ k_lay B}
    (hf : Function.Injective f) {d : ℕ} (hd : d ≤ B) :
    (coinSupp f d).card = d := by
  unfold coinSupp
  rw [Finset.card_image_of_injective _ hf]
  have heq : (Finset.univ.filter fun i : Fin B => i.1 < d).card =
      (Finset.range d).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨⟨k, Nat.lt_of_lt_of_le hk hd⟩, by simp [hk], rfl⟩
  rw [heq, Finset.card_range]

lemma uProb_coinPass {n σ k_lay B : ℕ} {f : Fin B → TrialAddr n σ k_lay B}
    (hf : Function.Injective f) {d : ℕ} (hd : d ≤ B) :
    uProb (fun ω : TrialAddr n σ k_lay B → Bool => coinPass ω f d) = 1 / (2 : ℝ) ^ d := by
  rw [uProb_congr (fun ω => coinPass_iff_forall_supp ω f d), uProb_allTrue_finset, coinSupp_card hf hd]

/-- Ideal membership `w ∈ S(ℓ, v)` and `w ∈ S_hat(ℓ, v)` for `ℓ ≤ k_lay`. -/
def inS {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool) :
    ∀ (ℓ : ℕ), ℓ ≤ k_lay → Fin A.stateCount → (Fin ℓ → Fin A.alphabetSize) → Prop
  | 0, _, v, _ => v = p
  | ℓ + 1, hℓ, v, w =>
      w ∈ lang A p (ℓ + 1) v ∧
      let u := canonPred A p ℓ v w
      inS e ω ℓ (Nat.le_of_succ_le hℓ) u (Fin.init w) ∧
      coinPass ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
        (predMaxExp A p e ℓ v - e ℓ u) ∧
      coinPass ω (TrialAddr.post ⟨ℓ, hℓ⟩ v w)
        (e (ℓ + 1) v - predMaxExp A p e ℓ v)

def inSHat {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount) (w : Fin (ℓ + 1) → Fin A.alphabetSize) : Prop :=
  w ∈ lang A p (ℓ + 1) v ∧
  let u := canonPred A p ℓ v w
  inS A p e ω ℓ (Nat.le_of_lt hℓ) u (Fin.init w) ∧
  coinPass ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
    (predMaxExp A p e ℓ v - e ℓ u)

noncomputable instance instDecInS {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (v : Fin A.stateCount) (w : Fin ℓ → Fin A.alphabetSize),
      Decidable (inS A p e ω ℓ hℓ v w)
  | 0, _, v, _ => by unfold inS; infer_instance
  | ℓ + 1, hℓ, v, w => by
      classical
      unfold inS; infer_instance

noncomputable instance instDecInSHat {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount) (w : Fin (ℓ + 1) → Fin A.alphabetSize) :
    Decidable (inSHat A p e ω ℓ hℓ v w) := by
  classical
  unfold inSHat; infer_instance

lemma inS_succ_iff {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount) (w : Fin (ℓ + 1) → Fin A.alphabetSize) :
    inS A p e ω (ℓ + 1) hℓ v w ↔
      inSHat A p e ω ℓ hℓ v w ∧
      coinPass ω (TrialAddr.post ⟨ℓ, hℓ⟩ v w) (e (ℓ + 1) v - predMaxExp A p e ℓ v) := by
  simp [inS, inSHat, and_assoc]

/-- Support lemma: `inS ... ℓ` depends only on addresses with `addrLayer < 2 * ℓ`. -/
lemma inS_dependsOn {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (v : Fin A.stateCount) (w : Fin ℓ → Fin A.alphabetSize)
      (ω₁ ω₂ : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool),
      (∀ a ∈ belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ), ω₁ a = ω₂ a) →
      (inS A p e ω₁ ℓ hℓ v w ↔ inS A p e ω₂ ℓ hℓ v w)
  | 0, _, _, _, _, _, _ => Iff.rfl
  | ℓ + 1, hℓ, v, w, ω₁, ω₂, h => by
      simp only [inS]
      have hrec := inS_dependsOn e ℓ (Nat.le_of_succ_le hℓ) (canonPred A p ℓ v w) (Fin.init w)
        ω₁ ω₂ (fun a ha => h a (by
          simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega))
      have hedge : coinPass ω₁ (TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w))
            (predMaxExp A p e ℓ v - e ℓ (canonPred A p ℓ v w)) ↔
          coinPass ω₂ (TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w))
            (predMaxExp A p e ℓ v - e ℓ (canonPred A p ℓ v w)) := by
        simp only [coinPass]
        refine forall₂_congr fun i _ => ?_
        have hmem : TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w) i ∈
            belowLayer A.stateCount A.alphabetSize k_lay B (2 * (ℓ + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [addrLayer]; omega⟩
        rw [h _ hmem]
      have hpost : coinPass ω₁ (TrialAddr.post ⟨ℓ, hℓ⟩ v w) (e (ℓ + 1) v - predMaxExp A p e ℓ v) ↔
          coinPass ω₂ (TrialAddr.post ⟨ℓ, hℓ⟩ v w) (e (ℓ + 1) v - predMaxExp A p e ℓ v) := by
        simp only [coinPass]
        refine forall₂_congr fun i _ => ?_
        have hmem : TrialAddr.post ⟨ℓ, hℓ⟩ v w i ∈
            belowLayer A.stateCount A.alphabetSize k_lay B (2 * (ℓ + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [addrLayer]; omega⟩
        rw [h _ hmem]
      rw [hrec, hedge, hpost]

lemma inSHat_dependsOn {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount) (w : Fin (ℓ + 1) → Fin A.alphabetSize)
    (ω₁ ω₂ : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (h : ∀ a ∈ belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ + 1), ω₁ a = ω₂ a) :
    inSHat A p e ω₁ ℓ hℓ v w ↔ inSHat A p e ω₂ ℓ hℓ v w := by
  simp only [inSHat]
  have hrec := inS_dependsOn A p e ℓ (Nat.le_of_lt hℓ) (canonPred A p ℓ v w) (Fin.init w)
    ω₁ ω₂ (fun a ha => h a (by
      simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega))
  have hedge : coinPass ω₁ (TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w))
        (predMaxExp A p e ℓ v - e ℓ (canonPred A p ℓ v w)) ↔
      coinPass ω₂ (TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w))
        (predMaxExp A p e ℓ v - e ℓ (canonPred A p ℓ v w)) := by
    simp only [coinPass]
    refine forall₂_congr fun i _ => ?_
    have hmem : TrialAddr.edge ⟨ℓ, hℓ⟩ v (canonPred A p ℓ v w) (w (Fin.last ℓ)) (Fin.init w) i ∈
        belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [addrLayer]; omega⟩
    rw [h _ hmem]
  rw [hrec, hedge]

/-- Valid monotone bounded exponent table up to layer `k_lay`. -/
structure ValidExp (k_lay B : ℕ) (e : ℕ → Fin A.stateCount → ℕ) : Prop where
  base : e 0 p = 0
  cap : ∀ ℓ v, e ℓ v ≤ B
  mono : ∀ ℓ < k_lay, ∀ v, reachBool A p (ℓ + 1) v = true →
    predMaxExp A p e ℓ v ≤ e (ℓ + 1) v

/-- **First-Order Probability Lemma**: for every `w ∈ lang A p ℓ v`,
`uProb (inS ... ℓ v w) = 1 / 2 ^ e ℓ v`. -/
theorem proba_first_order {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (v : Fin A.stateCount) (w : Fin ℓ → Fin A.alphabetSize),
      w ∈ lang A p ℓ v →
      uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
        inS A p e ω ℓ hℓ v w) = 1 / (2 : ℝ) ^ e ℓ v
  | 0, _, v, w, hw => by
      have hv : v = p := (lang_zero_mem A).mp hw
      subst hv
      rw [hV.base, pow_zero, div_one, uProb_eq_uExp]
      simp [inS, uExp_const]
  | ℓ + 1, hℓ, v, w, hw => by
      classical
      set u := canonPred A p ℓ v w
      obtain ⟨hinit, htr, _⟩ := canonPred_spec A hw
      have hreach_v : reachBool A p (ℓ + 1) v = true := by
        simp [reachBool]; exact ⟨w, hw⟩
      have hle1 : e ℓ u ≤ predMaxExp A p e ℓ v :=
        le_predMaxExp A p ⟨Fin.init w, hinit⟩ htr
      have hle2 : predMaxExp A p e ℓ v ≤ e (ℓ + 1) v := hV.mono ℓ hℓ v hreach_v
      have hcap1 : predMaxExp A p e ℓ v - e ℓ u ≤ B := by
        have := predMaxExp_le_cap A p (hV.cap ℓ) (v := v); omega
      have hcap2 : e (ℓ + 1) v - predMaxExp A p e ℓ v ≤ B := by
        have := hV.cap (ℓ + 1) v; omega
      have hhat : uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
          inSHat A p e ω ℓ hℓ v w) = 1 / (2 : ℝ) ^ predMaxExp A p e ℓ v := by
        rw [uProb_congr
              (Q := fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u (Fin.init w) ∧
                coinPass ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
                  (predMaxExp A p e ℓ v - e ℓ u))
              (fun ω => by simp [inSHat, hw, u]),
            uProb_and_of_disjoint
              (S₁ := belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ))
              (S₂ := coinSupp (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
                (predMaxExp A p e ℓ v - e ℓ u))]
        · rw [proba_first_order hV ℓ (Nat.le_of_lt hℓ) u (Fin.init w) hinit,
              uProb_coinPass (fun _ _ h => by injection h) hcap1]
          rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hle1]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
          simp only [coinSupp, Finset.mem_image] at ha2
          obtain ⟨i, _, rfl⟩ := ha2
          simp [addrLayer] at ha1
        · exact dependsOn_ite (inS_dependsOn A p e ℓ (Nat.le_of_lt hℓ) u (Fin.init w))
        · exact dependsOn_ite fun ω₁ ω₂ h => by
            simp only [coinPass_iff_forall_supp]
            exact forall₂_congr fun a ha => by rw [h a ha]
      rw [uProb_congr (fun ω => inS_succ_iff A p e ω ℓ hℓ v w),
          uProb_and_of_disjoint
            (S₁ := belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ + 1))
            (S₂ := coinSupp (TrialAddr.post ⟨ℓ, hℓ⟩ v w) (e (ℓ + 1) v - predMaxExp A p e ℓ v))]
      · rw [hhat, uProb_coinPass (fun _ _ h => by injection h) hcap2]
        rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hle2]
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
        simp only [coinSupp, Finset.mem_image] at ha2
        obtain ⟨i, _, rfl⟩ := ha2
        simp [addrLayer] at ha1
      · exact dependsOn_ite (inSHat_dependsOn A p e ℓ hℓ v w)
      · exact dependsOn_ite fun ω₁ ω₂ h => by
          simp only [coinPass_iff_forall_supp]
          exact forall₂_congr fun a ha => by rw [h a ha]

lemma proba_first_order_hat {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount)
    (w : Fin (ℓ + 1) → Fin A.alphabetSize) (hw : w ∈ lang A p (ℓ + 1) v) :
    uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      inSHat A p e ω ℓ hℓ v w) = 1 / (2 : ℝ) ^ predMaxExp A p e ℓ v := by
  classical
  set u := canonPred A p ℓ v w
  obtain ⟨hinit, htr, _⟩ := canonPred_spec A hw
  have hle1 : e ℓ u ≤ predMaxExp A p e ℓ v :=
    le_predMaxExp A p ⟨Fin.init w, hinit⟩ htr
  have hcap1 : predMaxExp A p e ℓ v - e ℓ u ≤ B := by
    have := predMaxExp_le_cap A p (hV.cap ℓ) (v := v); omega
  rw [uProb_congr
        (Q := fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u (Fin.init w) ∧
          coinPass ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
            (predMaxExp A p e ℓ v - e ℓ u))
        (fun ω => by simp [inSHat, hw, u]),
      uProb_and_of_disjoint
        (S₁ := belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ))
        (S₂ := coinSupp (TrialAddr.edge ⟨ℓ, hℓ⟩ v u (w (Fin.last ℓ)) (Fin.init w))
          (predMaxExp A p e ℓ v - e ℓ u))]
  · rw [proba_first_order A p hV ℓ (Nat.le_of_lt hℓ) u (Fin.init w) hinit,
        uProb_coinPass (fun _ _ h => by injection h) hcap1]
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hle1]
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
    simp only [coinSupp, Finset.mem_image] at ha2
    obtain ⟨i, _, rfl⟩ := ha2
    simp [addrLayer] at ha1
  · exact dependsOn_ite (inS_dependsOn A p e ℓ (Nat.le_of_lt hℓ) u (Fin.init w))
  · exact dependsOn_ite fun ω₁ ω₂ h => by
      simp only [coinPass_iff_forall_supp]
      exact forall₂_congr fun a ha => by rw [h a ha]

/-- Helper: joint probability of two `inSHat` events for distinct `(v₁, w₁) ≠ (v₂, w₂)`. -/
private lemma uProb_inSHat_pair {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) (ℓ : ℕ) (hℓ : ℓ < k_lay)
    (v₁ v₂ : Fin A.stateCount) (w₁ w₂ : Fin (ℓ + 1) → Fin A.alphabetSize)
    (hw₁ : w₁ ∈ lang A p (ℓ + 1) v₁) (hw₂ : w₂ ∈ lang A p (ℓ + 1) v₂)
    (hne : (v₁, w₁) ≠ (v₂, w₂)) :
    let u₁ := canonPred A p ℓ v₁ w₁
    let u₂ := canonPred A p ℓ v₂ w₂
    uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      inSHat A p e ω ℓ hℓ v₁ w₁ ∧ inSHat A p e ω ℓ hℓ v₂ w₂) =
      uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
        inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
        inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) *
      (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) *
      (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) := by
  classical
  intro u₁ u₂
  obtain ⟨hinit₁, htr₁, _⟩ := canonPred_spec A hw₁
  obtain ⟨hinit₂, htr₂, _⟩ := canonPred_spec A hw₂
  have hcap₁ : predMaxExp A p e ℓ v₁ - e ℓ u₁ ≤ B := by
    have := predMaxExp_le_cap A p (hV.cap ℓ) (v := v₁); omega
  have hcap₂ : predMaxExp A p e ℓ v₂ - e ℓ u₂ ≤ B := by
    have := predMaxExp_le_cap A p (hV.cap ℓ) (v := v₂); omega
  let f₁ := TrialAddr.edge (B := B) ⟨ℓ, hℓ⟩ v₁ u₁ (w₁ (Fin.last ℓ)) (Fin.init w₁)
  let f₂ := TrialAddr.edge (B := B) ⟨ℓ, hℓ⟩ v₂ u₂ (w₂ (Fin.last ℓ)) (Fin.init w₂)
  let d₁ := predMaxExp A p e ℓ v₁ - e ℓ u₁
  let d₂ := predMaxExp A p e ℓ v₂ - e ℓ u₂
  have hdisj_coins : Disjoint (coinSupp f₁ d₁) (coinSupp f₂ d₂) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [coinSupp, Finset.mem_image] at ha1 ha2
    obtain ⟨i₁, _, rfl⟩ := ha1
    obtain ⟨i₂, _, heq⟩ := ha2
    dsimp [f₁, f₂] at heq
    injection heq with _ hv _ ha hinit _
    apply hne
    refine Prod.ext hv.symm ?_
    funext k
    refine Fin.lastCases ?_ ?_ k
    · exact ha.symm
    · intro j
      have := congrFun hinit j
      simpa [Fin.init] using this.symm
  rw [uProb_congr (fun ω => show (inSHat A p e ω ℓ hℓ v₁ w₁ ∧ inSHat A p e ω ℓ hℓ v₂ w₂) ↔
        ((inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
          inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) ∧
         (coinPass ω f₁ d₁ ∧ coinPass ω f₂ d₂)) by
        simp only [inSHat, hw₁, hw₂, true_and, f₁, f₂, d₁, d₂, u₁, u₂]; tauto),
      uProb_and_of_disjoint
        (S₁ := belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ))
        (S₂ := coinSupp f₁ d₁ ∪ coinSupp f₂ d₂)]
  · rw [uProb_and_of_disjoint hdisj_coins (P := fun ω => coinPass ω f₁ d₁)
          (Q := fun ω => coinPass ω f₂ d₂),
        uProb_coinPass (f := f₁) (fun _ _ h => by injection h) hcap₁,
        uProb_coinPass (f := f₂) (fun _ _ h => by injection h) hcap₂, mul_assoc]
    · exact dependsOn_ite fun ω₁ ω₂ h => by
        simp only [coinPass_iff_forall_supp]
        exact forall₂_congr fun a ha => by rw [h a ha]
    · exact dependsOn_ite fun ω₁ ω₂ h => by
        simp only [coinPass_iff_forall_supp]
        exact forall₂_congr fun a ha => by rw [h a ha]
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
    rcases Finset.mem_union.mp ha2 with h | h <;>
    · simp only [coinSupp, Finset.mem_image] at h
      obtain ⟨i, _, rfl⟩ := h
      simp [f₁, f₂, addrLayer] at ha1
  · exact dependsOn_ite fun ω₁ ω₂ h =>
      and_congr (inS_dependsOn A p e ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ω₁ ω₂ h)
                (inS_dependsOn A p e ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂) ω₁ ω₂ h)
  · exact dependsOn_ite fun ω₁ ω₂ h => by
      simp only [coinPass_iff_forall_supp]
      exact and_congr
        (forall₂_congr fun a ha => by rw [h a (Finset.mem_union_left _ ha)])
        (forall₂_congr fun a ha => by rw [h a (Finset.mem_union_right _ ha)])

/-- **Second-Order Probability Bound**: for distinct `(v₁, w₁) ≠ (v₂, w₂)` at layer `ℓ`,
`uProb (inS ... v₁ w₁ ∧ inS ... v₂ w₂) ≤ (1 / 2^(e ℓ v₁)) * (1 / 2^(e ℓ v₂)) * 2^(e j u_j)`
where `j = lcpLevel` and `u_j = derivState ... j`. -/
theorem proba_second_order {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (v₁ v₂ : Fin A.stateCount)
      (w₁ w₂ : Fin ℓ → Fin A.alphabetSize),
      w₁ ∈ lang A p ℓ v₁ → w₂ ∈ lang A p ℓ v₂ → (v₁, w₁) ≠ (v₂, w₂) →
      let j := lcpLevel A p ℓ v₁ v₂ w₁ w₂
      have hj : j ≤ ℓ := by
        cases ℓ with
        | zero => exact le_rfl
        | succ ℓ' => exact Nat.le_succ_of_le (lcpLevel_lt A p ℓ' v₁ v₂ w₁ w₂)
      let u_j := derivState A p ℓ v₁ w₁ j hj
      uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
        inS A p e ω ℓ hℓ v₁ w₁ ∧ inS A p e ω ℓ hℓ v₂ w₂) ≤
        (1 / (2 : ℝ) ^ e ℓ v₁) * (1 / (2 : ℝ) ^ e ℓ v₂) * (2 : ℝ) ^ e j u_j
  | 0, _, v₁, v₂, w₁, w₂, hw₁, hw₂, hne => by
      have h1 : v₁ = p := (lang_zero_mem A).mp hw₁
      have h2 : v₂ = p := (lang_zero_mem A).mp hw₂
      exfalso; apply hne
      exact Prod.ext (h1.trans h2.symm) (by funext i; exact Fin.elim0 i)
  | ℓ + 1, hℓ, v₁, v₂, w₁, w₂, hw₁, hw₂, hne => by
      classical
      set u₁ := canonPred A p ℓ v₁ w₁
      set u₂ := canonPred A p ℓ v₂ w₂
      obtain ⟨hinit₁, htr₁, _⟩ := canonPred_spec A hw₁
      obtain ⟨hinit₂, htr₂, _⟩ := canonPred_spec A hw₂
      have hle₁ : e ℓ u₁ ≤ predMaxExp A p e ℓ v₁ :=
        le_predMaxExp A p ⟨Fin.init w₁, hinit₁⟩ htr₁
      have hle₂ : e ℓ u₂ ≤ predMaxExp A p e ℓ v₂ :=
        le_predMaxExp A p ⟨Fin.init w₂, hinit₂⟩ htr₂
      have hreach₁ : reachBool A p (ℓ + 1) v₁ = true := by simp [reachBool]; exact ⟨w₁, hw₁⟩
      have hreach₂ : reachBool A p (ℓ + 1) v₂ = true := by simp [reachBool]; exact ⟨w₂, hw₂⟩
      have hmono₁ : predMaxExp A p e ℓ v₁ ≤ e (ℓ + 1) v₁ := hV.mono ℓ hℓ v₁ hreach₁
      have hmono₂ : predMaxExp A p e ℓ v₂ ≤ e (ℓ + 1) v₂ := hV.mono ℓ hℓ v₂ hreach₂
      have hcap₁ : e (ℓ + 1) v₁ - predMaxExp A p e ℓ v₁ ≤ B := by
        have := hV.cap (ℓ + 1) v₁; omega
      have hcap₂ : e (ℓ + 1) v₂ - predMaxExp A p e ℓ v₂ ≤ B := by
        have := hV.cap (ℓ + 1) v₂; omega
      let g₁ := TrialAddr.post (B := B) ⟨ℓ, hℓ⟩ v₁ w₁
      let g₂ := TrialAddr.post (B := B) ⟨ℓ, hℓ⟩ v₂ w₂
      let c₁ := e (ℓ + 1) v₁ - predMaxExp A p e ℓ v₁
      let c₂ := e (ℓ + 1) v₂ - predMaxExp A p e ℓ v₂
      have hdisj_post : Disjoint (coinSupp g₁ c₁) (coinSupp g₂ c₂) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [coinSupp, Finset.mem_image] at ha1 ha2
        obtain ⟨i₁, _, rfl⟩ := ha1
        obtain ⟨i₂, _, heq⟩ := ha2
        dsimp [g₁, g₂] at heq
        injection heq with _ hv hw _
        exact hne (Prod.ext hv.symm hw.symm)
      have hpost_split :
          uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
            inS A p e ω (ℓ + 1) hℓ v₁ w₁ ∧ inS A p e ω (ℓ + 1) hℓ v₂ w₂) =
          uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
            inSHat A p e ω ℓ hℓ v₁ w₁ ∧ inSHat A p e ω ℓ hℓ v₂ w₂) *
          (1 / (2 : ℝ) ^ c₁) * (1 / (2 : ℝ) ^ c₂) := by
        rw [uProb_congr (fun ω => show (inS A p e ω (ℓ + 1) hℓ v₁ w₁ ∧ inS A p e ω (ℓ + 1) hℓ v₂ w₂) ↔
              ((inSHat A p e ω ℓ hℓ v₁ w₁ ∧ inSHat A p e ω ℓ hℓ v₂ w₂) ∧
               (coinPass ω g₁ c₁ ∧ coinPass ω g₂ c₂)) by
              rw [inS_succ_iff, inS_succ_iff]; simp only [g₁, g₂, c₁, c₂]; tauto),
            uProb_and_of_disjoint
              (S₁ := belowLayer A.stateCount A.alphabetSize k_lay B (2 * ℓ + 1))
              (S₂ := coinSupp g₁ c₁ ∪ coinSupp g₂ c₂)]
        · rw [uProb_and_of_disjoint hdisj_post (P := fun ω => coinPass ω g₁ c₁)
                (Q := fun ω => coinPass ω g₂ c₂),
              uProb_coinPass (f := g₁) (fun _ _ h => by injection h) hcap₁,
              uProb_coinPass (f := g₂) (fun _ _ h => by injection h) hcap₂, mul_assoc]
          · exact dependsOn_ite fun ω₁ ω₂ h => by
              simp only [coinPass_iff_forall_supp]
              exact forall₂_congr fun a ha => by rw [h a ha]
          · exact dependsOn_ite fun ω₁ ω₂ h => by
              simp only [coinPass_iff_forall_supp]
              exact forall₂_congr fun a ha => by rw [h a ha]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [belowLayer, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
          rcases Finset.mem_union.mp ha2 with h | h <;>
          · simp only [coinSupp, Finset.mem_image] at h
            obtain ⟨i, _, rfl⟩ := h
            simp [g₁, g₂, addrLayer] at ha1
        · exact dependsOn_ite fun ω₁ ω₂ h =>
            and_congr (inSHat_dependsOn A p e ℓ hℓ v₁ w₁ ω₁ ω₂ h)
                      (inSHat_dependsOn A p e ℓ hℓ v₂ w₂ ω₁ ω₂ h)
        · exact dependsOn_ite fun ω₁ ω₂ h => by
            simp only [coinPass_iff_forall_supp]
            exact and_congr
              (forall₂_congr fun a ha => by rw [h a (Finset.mem_union_left _ ha)])
              (forall₂_congr fun a ha => by rw [h a (Finset.mem_union_right _ ha)])
      have hhat_split := uProb_inSHat_pair A p hV ℓ hℓ v₁ v₂ w₁ w₂ hw₁ hw₂ hne
      dsimp only at hhat_split ⊢
      rw [hpost_split, hhat_split]
      have hpow₁ : (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) * (1 / (2 : ℝ) ^ c₁) =
          (2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ e (ℓ + 1) v₁ := by
        dsimp [c₁]
        rw [one_div_mul_one_div, ← pow_add,
            show (predMaxExp A p e ℓ v₁ - e ℓ u₁) + (e (ℓ + 1) v₁ - predMaxExp A p e ℓ v₁) =
              e (ℓ + 1) v₁ - e ℓ u₁ by omega]
        have hle : e ℓ u₁ ≤ e (ℓ + 1) v₁ := le_trans hle₁ hmono₁
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
            Nat.add_sub_of_le hle]
      have hpow₂ : (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) * (1 / (2 : ℝ) ^ c₂) =
          (2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ e (ℓ + 1) v₂ := by
        dsimp [c₂]
        rw [one_div_mul_one_div, ← pow_add,
            show (predMaxExp A p e ℓ v₂ - e ℓ u₂) + (e (ℓ + 1) v₂ - predMaxExp A p e ℓ v₂) =
              e (ℓ + 1) v₂ - e ℓ u₂ by omega]
        have hle : e ℓ u₂ ≤ e (ℓ + 1) v₂ := le_trans hle₂ hmono₂
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
            Nat.add_sub_of_le hle]
      by_cases hsame : u₁ = u₂ ∧ Fin.init w₁ = Fin.init w₂
      · obtain ⟨hu_eq, hw_eq⟩ := hsame
        have hlcp : lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ = ℓ := by
          simp [lcpLevel, u₁, u₂, hu_eq, hw_eq]
        have hkey : e (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
            (derivState A p (ℓ + 1) v₁ w₁ (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
              (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v₁ v₂ w₁ w₂))) = e ℓ u₁ := by
          have hds : derivState A p (ℓ + 1) v₁ w₁ (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
              (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v₁ v₂ w₁ w₂)) = u₁ := by
            have hne_top : lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ ≠ ℓ + 1 := by omega
            simp only [derivState, hne_top, ↓reduceDIte]
            have h2 : derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
                (lcpLevel_lt A p ℓ v₁ v₂ w₁ w₂) = derivState A p ℓ u₁ (Fin.init w₁) ℓ le_rfl := by
              congr 1
            rw [h2, derivState_self]
          rw [hds, hlcp]
        rw [hkey]
        have hsame_ev :
            uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
              inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
              inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) =
            1 / (2 : ℝ) ^ e ℓ u₁ := by
          rw [uProb_congr (fun ω => by rw [← hu_eq, ← hw_eq, and_self]),
              proba_first_order A p hV ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) hinit₁]
        rw [hsame_ev]
        calc (1 / (2 : ℝ) ^ e ℓ u₁) *
              (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) *
              (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) *
              (1 / (2 : ℝ) ^ c₁) * (1 / (2 : ℝ) ^ c₂)
            = (1 / (2 : ℝ) ^ e ℓ u₁) *
              ((1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) * (1 / (2 : ℝ) ^ c₁)) *
              ((1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) * (1 / (2 : ℝ) ^ c₂)) := by ring
          _ = (1 / (2 : ℝ) ^ e ℓ u₁) *
              ((2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ e (ℓ + 1) v₁) *
              ((2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ e (ℓ + 1) v₂) := by rw [hpow₁, hpow₂]
          _ = (1 / (2 : ℝ) ^ e (ℓ + 1) v₁) * (1 / (2 : ℝ) ^ e (ℓ + 1) v₂) * (2 : ℝ) ^ e ℓ u₁ := by
              rw [← hu_eq]; field_simp
          _ ≤ _ := le_rfl
      · have hne' : (u₁, Fin.init w₁) ≠ (u₂, Fin.init w₂) := fun h =>
          hsame ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hlcp : lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ =
            lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂) := by
          simp [lcpLevel, u₁, u₂, hsame]
        have hlt_lcp : lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ ≤ ℓ := lcpLevel_lt A p ℓ v₁ v₂ w₁ w₂
        have hlt_lcp' : lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂) ≤ ℓ := by
          rw [← hlcp]; exact hlt_lcp
        have hkey : e (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
            (derivState A p (ℓ + 1) v₁ w₁ (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
              (Nat.le_succ_of_le hlt_lcp)) =
            e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
              (derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
                hlt_lcp') := by
          have hne_top : lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂ ≠ ℓ + 1 := by omega
          have hds : derivState A p (ℓ + 1) v₁ w₁ (lcpLevel A p (ℓ + 1) v₁ v₂ w₁ w₂)
              (Nat.le_succ_of_le hlt_lcp) =
              derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
                hlt_lcp' := by
            simp only [derivState, hne_top, ↓reduceDIte]
            congr 1
          rw [hds, hlcp]
        rw [hkey]
        have hih := proba_second_order hV ℓ (Nat.le_of_lt hℓ) u₁ u₂ (Fin.init w₁) (Fin.init w₂)
          hinit₁ hinit₂ hne'
        dsimp only at hih
        calc uProb (fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
                inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) *
              (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) *
              (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) *
              (1 / (2 : ℝ) ^ c₁) * (1 / (2 : ℝ) ^ c₂)
            = uProb (fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
                inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) *
              ((1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₁ - e ℓ u₁)) * (1 / (2 : ℝ) ^ c₁)) *
              ((1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v₂ - e ℓ u₂)) * (1 / (2 : ℝ) ^ c₂)) := by ring
          _ = uProb (fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
                inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) *
              ((2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ e (ℓ + 1) v₁) *
              ((2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ e (ℓ + 1) v₂) := by rw [hpow₁, hpow₂]
          _ ≤ ((1 / (2 : ℝ) ^ e ℓ u₁) * (1 / (2 : ℝ) ^ e ℓ u₂) *
                (2 : ℝ) ^ e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
                  (derivState A p ℓ u₁ (Fin.init w₁)
                    (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂)) hlt_lcp')) *
              ((2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ e (ℓ + 1) v₁) *
              ((2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ e (ℓ + 1) v₂) := by
              gcongr
          _ = (1 / (2 : ℝ) ^ e (ℓ + 1) v₁) * (1 / (2 : ℝ) ^ e (ℓ + 1) v₂) *
              (2 : ℝ) ^ e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
                (derivState A p ℓ u₁ (Fin.init w₁)
                  (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂)) hlt_lcp') := by
              field_simp

/-- Second-order bound for `inSHat` at layer `ℓ + 1` (same state `v`, distinct words `w₁ ≠ w₂`). -/
theorem proba_second_order_hat {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount)
    (w₁ w₂ : Fin (ℓ + 1) → Fin A.alphabetSize)
    (hw₁ : w₁ ∈ lang A p (ℓ + 1) v) (hw₂ : w₂ ∈ lang A p (ℓ + 1) v) (hne : w₁ ≠ w₂) :
    let j := lcpLevel A p (ℓ + 1) v v w₁ w₂
    let hj : j ≤ ℓ + 1 := Nat.le_succ_of_le (lcpLevel_lt A p ℓ v v w₁ w₂)
    let u_j := derivState A p (ℓ + 1) v w₁ j hj
    uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      inSHat A p e ω ℓ hℓ v w₁ ∧ inSHat A p e ω ℓ hℓ v w₂) ≤
      (1 / (2 : ℝ) ^ predMaxExp A p e ℓ v) ^ 2 * (2 : ℝ) ^ e j u_j := by
  classical
  have hne_pair : (v, w₁) ≠ (v, w₂) := fun h => hne (congrArg Prod.snd h)
  have hsplit := uProb_inSHat_pair A p hV ℓ hℓ v v w₁ w₂ hw₁ hw₂ hne_pair
  dsimp only at hsplit ⊢
  rw [hsplit]
  set u₁ := canonPred A p ℓ v w₁
  set u₂ := canonPred A p ℓ v w₂
  obtain ⟨hinit₁, htr₁, _⟩ := canonPred_spec A hw₁
  obtain ⟨hinit₂, htr₂, _⟩ := canonPred_spec A hw₂
  have hle₁ : e ℓ u₁ ≤ predMaxExp A p e ℓ v := le_predMaxExp A p ⟨Fin.init w₁, hinit₁⟩ htr₁
  have hle₂ : e ℓ u₂ ≤ predMaxExp A p e ℓ v := le_predMaxExp A p ⟨Fin.init w₂, hinit₂⟩ htr₂
  have hpow : ∀ u, e ℓ u ≤ predMaxExp A p e ℓ v →
      (1 / (2 : ℝ) ^ (predMaxExp A p e ℓ v - e ℓ u)) =
      (2 : ℝ) ^ e ℓ u / (2 : ℝ) ^ predMaxExp A p e ℓ v := fun u hle => by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpow u₁ hle₁, hpow u₂ hle₂]
  by_cases hsame : u₁ = u₂ ∧ Fin.init w₁ = Fin.init w₂
  · obtain ⟨hu_eq, hw_eq⟩ := hsame
    have hlcp : lcpLevel A p (ℓ + 1) v v w₁ w₂ = ℓ := by simp [lcpLevel, u₁, u₂, hu_eq, hw_eq]
    have hkey : e (lcpLevel A p (ℓ + 1) v v w₁ w₂)
        (derivState A p (ℓ + 1) v w₁ (lcpLevel A p (ℓ + 1) v v w₁ w₂)
          (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v v w₁ w₂))) = e ℓ u₁ := by
      have hds : derivState A p (ℓ + 1) v w₁ (lcpLevel A p (ℓ + 1) v v w₁ w₂)
          (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v v w₁ w₂)) = u₁ := by
        have hne_top : lcpLevel A p (ℓ + 1) v v w₁ w₂ ≠ ℓ + 1 := by omega
        simp only [derivState, hne_top, ↓reduceDIte]
        have h2 : derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p (ℓ + 1) v v w₁ w₂)
            (lcpLevel_lt A p ℓ v v w₁ w₂) = derivState A p ℓ u₁ (Fin.init w₁) ℓ le_rfl := by
          congr 1
        rw [h2, derivState_self]
      rw [hds, hlcp]
    rw [hkey]
    have hsame_ev :
        uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
          inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
          inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) =
        1 / (2 : ℝ) ^ e ℓ u₁ := by
      rw [uProb_congr (fun ω => by rw [← hu_eq, ← hw_eq, and_self]),
          proba_first_order A p hV ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) hinit₁]
    rw [hsame_ev, ← hu_eq]
    field_simp
    exact le_rfl
  · have hne' : (u₁, Fin.init w₁) ≠ (u₂, Fin.init w₂) := fun h =>
      hsame ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hlcp : lcpLevel A p (ℓ + 1) v v w₁ w₂ =
        lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂) := by
      simp [lcpLevel, u₁, u₂, hsame]
    have hlt_lcp : lcpLevel A p (ℓ + 1) v v w₁ w₂ ≤ ℓ := lcpLevel_lt A p ℓ v v w₁ w₂
    have hlt_lcp' : lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂) ≤ ℓ := by
      rw [← hlcp]; exact hlt_lcp
    have hkey : e (lcpLevel A p (ℓ + 1) v v w₁ w₂)
        (derivState A p (ℓ + 1) v w₁ (lcpLevel A p (ℓ + 1) v v w₁ w₂)
          (Nat.le_succ_of_le hlt_lcp)) =
        e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
          (derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
            hlt_lcp') := by
      have hne_top : lcpLevel A p (ℓ + 1) v v w₁ w₂ ≠ ℓ + 1 := by omega
      have hds : derivState A p (ℓ + 1) v w₁ (lcpLevel A p (ℓ + 1) v v w₁ w₂)
          (Nat.le_succ_of_le hlt_lcp) =
          derivState A p ℓ u₁ (Fin.init w₁) (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
            hlt_lcp' := by
        simp only [derivState, hne_top, ↓reduceDIte]
        congr 1
      rw [hds, hlcp]
    rw [hkey]
    have hih := proba_second_order A p hV ℓ (Nat.le_of_lt hℓ) u₁ u₂ (Fin.init w₁) (Fin.init w₂)
      hinit₁ hinit₂ hne'
    dsimp only at hih
    calc uProb (fun ω => inS A p e ω ℓ (Nat.le_of_lt hℓ) u₁ (Fin.init w₁) ∧
            inS A p e ω ℓ (Nat.le_of_lt hℓ) u₂ (Fin.init w₂)) *
          ((2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ predMaxExp A p e ℓ v) *
          ((2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ predMaxExp A p e ℓ v)
        ≤ ((1 / (2 : ℝ) ^ e ℓ u₁) * (1 / (2 : ℝ) ^ e ℓ u₂) *
            (2 : ℝ) ^ e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
              (derivState A p ℓ u₁ (Fin.init w₁)
                (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂)) hlt_lcp')) *
          ((2 : ℝ) ^ e ℓ u₁ / (2 : ℝ) ^ predMaxExp A p e ℓ v) *
          ((2 : ℝ) ^ e ℓ u₂ / (2 : ℝ) ^ predMaxExp A p e ℓ v) := by
          gcongr
      _ = (1 / (2 : ℝ) ^ predMaxExp A p e ℓ v) ^ 2 *
          (2 : ℝ) ^ e (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂))
            (derivState A p ℓ u₁ (Fin.init w₁)
              (lcpLevel A p ℓ u₁ u₂ (Fin.init w₁) (Fin.init w₂)) hlt_lcp') := by
          field_simp

/-- A history `e` is `GoodHist` up to layer `k` if for all `ℓ < k` and reachable `u`:
`1 / (4 * |L(ℓ, u)|) ≤ 1 / 2^(e ℓ u) ≤ 2 / |L(ℓ, u)|`, equivalently
`|L(ℓ, u)| ≤ 2 * 2^(e ℓ u) ∧ 2^(e ℓ u) ≤ 4 * |L(ℓ, u)|`. -/
def GoodHist (k : ℕ) (e : ℕ → Fin A.stateCount → ℕ) : Prop :=
  ∀ ℓ < k, ∀ u : Fin A.stateCount, (lang A p ℓ u).Nonempty →
    (lang A p ℓ u).card ≤ 2 * 2 ^ e ℓ u ∧ 2 ^ e ℓ u ≤ 4 * (lang A p ℓ u).card

/-- Ideal sample counts at layer `ℓ` and `k_lay`. -/
noncomputable def idealSHatCard {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (v : Fin A.stateCount) : ℕ :=
  ((lang A p (ℓ + 1) v).filter fun w => inSHat A p e ω ℓ hℓ v w).card

noncomputable def idealSCard {k_lay B : ℕ} (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool)
    (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (v : Fin A.stateCount) : ℕ :=
  ((lang A p ℓ v).filter fun w => inS A p e ω ℓ hℓ v w).card

/-- Expected total size of `S` across all layers `0 .. k_lay - 1` is at most `2 * k_lay * n`. -/
theorem idealTotalS_uExp_le {k_lay B : ℕ} {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) (hG : GoodHist A p k_lay e) :
    uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      ∑ ℓ : Fin k_lay, ∑ v : Fin A.stateCount,
        (idealSCard A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v : ℝ)) ≤
      2 * (k_lay : ℝ) * (A.stateCount : ℝ) := by
  simp_rw [uExp_sum]
  have hterm : ∀ (ℓ : Fin k_lay) (v : Fin A.stateCount),
      uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
        (idealSCard A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v : ℝ)) ≤ 2 := by
    intro ℓ v
    have hsum : ∀ ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool,
        (idealSCard A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v : ℝ) =
        ∑ w ∈ lang A p ℓ.1 v, (if inS A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v w then (1 : ℝ) else 0) :=
      fun ω => by simp [idealSCard, Finset.sum_boole]
    simp_rw [hsum, uExp_sum, ← uProb_eq_uExp]
    by_cases hne : (lang A p ℓ.1 v).Nonempty
    · have h1 : ∀ w ∈ lang A p ℓ.1 v,
          uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
            inS A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v w) = 1 / (2 : ℝ) ^ e ℓ.1 v :=
        fun w hw => proba_first_order A p hV ℓ.1 (Nat.le_of_lt ℓ.2) v w hw
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (hG ℓ.1 ℓ.2 v hne).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  calc ∑ ℓ : Fin k_lay, ∑ v : Fin A.stateCount,
        uExp (fun ω => (idealSCard A p e ω ℓ.1 (Nat.le_of_lt ℓ.2) v : ℝ))
      ≤ ∑ _ℓ : Fin k_lay, ∑ _v : Fin A.stateCount, (2 : ℝ) :=
        Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun v _ => hterm ℓ v
    _ = 2 * (k_lay : ℝ) * (A.stateCount : ℝ) := by simp; ring

/-- Mean and second-moment / variance bound for `idealSHatCard` at layer `k_lay`. -/
theorem idealSHatCard_mean_var {k_lay B : ℕ} (hk : 1 ≤ k_lay) {e : ℕ → Fin A.stateCount → ℕ}
    (hV : ValidExp A p k_lay B e) (hG : GoodHist A p k_lay e)
    (v : Fin A.stateCount) :
    let ℓ := k_lay - 1
    have hℓ : ℓ < k_lay := by omega
    let ρ : ℝ := 1 / (2 : ℝ) ^ predMaxExp A p e ℓ v
    let L : ℝ := ((lang A p (ℓ + 1) v).card : ℝ)
    let μ : ℝ := ρ * L
    uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      (idealSHatCard A p e ω ℓ hℓ v : ℝ)) = μ ∧
    uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      ((idealSHatCard A p e ω ℓ hℓ v : ℝ) - μ) ^ 2) ≤ μ + 4 * (k_lay : ℝ) * μ ^ 2 := by
  intro ℓ hℓ ρ L μ
  have hmean : uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      (idealSHatCard A p e ω ℓ hℓ v : ℝ)) = μ := by
    have hsum : ∀ ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool,
        (idealSHatCard A p e ω ℓ hℓ v : ℝ) =
        ∑ w ∈ lang A p (ℓ + 1) v, (if inSHat A p e ω ℓ hℓ v w then (1 : ℝ) else 0) :=
      fun ω => by simp [idealSHatCard, Finset.sum_boole]
    simp_rw [hsum, uExp_sum, ← uProb_eq_uExp]
    have h1 : ∀ w ∈ lang A p (ℓ + 1) v,
        uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
          inSHat A p e ω ℓ hℓ v w) = ρ :=
      fun w hw => proba_first_order_hat A p hV ℓ hℓ v w hw
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨hmean, ?_⟩
  have hvar_le : uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
      ((idealSHatCard A p e ω ℓ hℓ v : ℝ) - μ) ^ 2) ≤
      uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
        (idealSHatCard A p e ω ℓ hℓ v : ℝ) ^ 2) := by
    have hexp : ∀ ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool,
        ((idealSHatCard A p e ω ℓ hℓ v : ℝ) - μ) ^ 2 =
        (idealSHatCard A p e ω ℓ hℓ v : ℝ) ^ 2 - 2 * μ * (idealSHatCard A p e ω ℓ hℓ v : ℝ) + μ ^ 2 :=
      fun ω => by ring
    simp_rw [hexp, uExp_add, uExp_sub, uExp_const_mul, uExp_const, hmean]
    nlinarith [sq_nonneg μ]
  refine hvar_le.trans ?_
  have hsq : ∀ ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool,
      (idealSHatCard A p e ω ℓ hℓ v : ℝ) ^ 2 =
      (idealSHatCard A p e ω ℓ hℓ v : ℝ) +
      ∑ w ∈ lang A p (ℓ + 1) v, ∑ w' ∈ (lang A p (ℓ + 1) v).erase w,
        (if inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w' then (1 : ℝ) else 0) := by
    intro ω
    have hsum : (idealSHatCard A p e ω ℓ hℓ v : ℝ) =
        ∑ w ∈ lang A p (ℓ + 1) v, (if inSHat A p e ω ℓ hℓ v w then (1 : ℝ) else 0) := by
      simp [idealSHatCard, Finset.sum_boole]
    rw [sq, hsum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ w ∈ lang A p (ℓ + 1) v,
        ∑ w' ∈ lang A p (ℓ + 1) v,
          (if inSHat A p e ω ℓ hℓ v w then (1 : ℝ) else 0) *
          (if inSHat A p e ω ℓ hℓ v w' then (1 : ℝ) else 0) =
        (if inSHat A p e ω ℓ hℓ v w then (1 : ℝ) else 0) +
        ∑ w' ∈ (lang A p (ℓ + 1) v).erase w,
          (if inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w' then (1 : ℝ) else 0) := by
      intro w hw
      rw [← Finset.add_sum_erase _ _ hw]
      congr 1
      · by_cases h : inSHat A p e ω ℓ hℓ v w <;> simp [h]
      · refine Finset.sum_congr rfl fun w' _ => ?_
        by_cases h1 : inSHat A p e ω ℓ hℓ v w <;> by_cases h2 : inSHat A p e ω ℓ hℓ v w' <;>
          simp [h1, h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp_rw [hsq, uExp_add, uExp_sum, ← uProb_eq_uExp, hmean]
  have hinner : ∀ w ∈ lang A p (ℓ + 1) v,
      ∑ w' ∈ (lang A p (ℓ + 1) v).erase w,
        uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
          inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w') ≤
      4 * (k_lay : ℝ) * ρ ^ 2 * L := by
    intro w hw
    let f : (Fin (ℓ + 1) → Fin A.alphabetSize) → ℕ := fun w' => lcpLevel A p (ℓ + 1) v v w w'
    have hmap : ∀ w' ∈ (lang A p (ℓ + 1) v).erase w, f w' ∈ Finset.range (ℓ + 1) := fun w' _ => by
      simp only [Finset.mem_range, f]
      exact Nat.lt_succ_of_le (lcpLevel_lt A p ℓ v v w w')
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfiber : ∀ j ∈ Finset.range (ℓ + 1),
        ∑ w' ∈ ((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j),
          uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
            inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w') ≤
        4 * ρ ^ 2 * L := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hj_le : j ≤ ℓ + 1 := Nat.le_of_lt hj
      have hj_k : j < k_lay := by omega
      let u_j := derivState A p (ℓ + 1) v w j hj_le
      have hu_ne : (lang A p j u_j).Nonempty :=
        ⟨takeWord hj_le w, (derivState_spec A p (ℓ + 1) v w hw j hj_le).1⟩
      have hterm_le : ∀ w' ∈ ((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j),
          uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
            inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w') ≤
          ρ ^ 2 * (2 : ℝ) ^ e j u_j := by
        intro w' hw'
        obtain ⟨hw'e, hfeq⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hne, hw'l⟩ := Finset.mem_erase.mp hw'e
        have hsec := proba_second_order_hat A p hV ℓ hℓ v w w' hw hw'l (Ne.symm hne)
        dsimp only at hsec
        have hfeq' : lcpLevel A p (ℓ + 1) v v w w' = j := hfeq
        have hkey : e (lcpLevel A p (ℓ + 1) v v w w')
            (derivState A p (ℓ + 1) v w (lcpLevel A p (ℓ + 1) v v w w')
              (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v v w w'))) = e j u_j := by
          have hds_eq : derivState A p (ℓ + 1) v w (lcpLevel A p (ℓ + 1) v v w w')
              (Nat.le_succ_of_le (lcpLevel_lt A p ℓ v v w w')) = u_j := by
            simp only [u_j]; congr 1
          rw [hds_eq, hfeq']
        rw [hkey] at hsec
        exact hsec
      have hcard_eq : (((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j)).card =
          ((lang A p (ℓ + 1) v).filter (fun w' => w' ≠ w ∧ lcpLevel A p (ℓ + 1) v v w w' = j)).card := by
        congr 1; ext w'; simp [f, Finset.mem_erase, and_assoc, and_comm]
      have hdp := derivation_path_card A p (ℓ + 1) v w hw j hj_le
      dsimp only at hdp
      have hG_upper : (2 : ℝ) ^ e j u_j ≤ 4 * ((lang A p j u_j).card : ℝ) := by
        exact_mod_cast (hG j hj_k u_j hu_ne).2
      have hdpR : ((lang A p j u_j).card : ℝ) *
          (((lang A p (ℓ + 1) v).filter (fun w' => w' ≠ w ∧ lcpLevel A p (ℓ + 1) v v w w' = j)).card : ℝ) ≤ L := by
        dsimp only [L, u_j]
        exact_mod_cast hdp
      calc ∑ w' ∈ ((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j),
            uProb (fun ω => inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w')
          ≤ ∑ _w' ∈ ((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j),
              (ρ ^ 2 * (2 : ℝ) ^ e j u_j) := Finset.sum_le_sum hterm_le
        _ = ((((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j)).card : ℝ) *
              (ρ ^ 2 * (2 : ℝ) ^ e j u_j) := by simp
        _ = (((lang A p (ℓ + 1) v).filter (fun w' => w' ≠ w ∧ lcpLevel A p (ℓ + 1) v v w w' = j)).card : ℝ) *
              (ρ ^ 2 * (2 : ℝ) ^ e j u_j) := by rw [hcard_eq]
        _ ≤ (((lang A p (ℓ + 1) v).filter (fun w' => w' ≠ w ∧ lcpLevel A p (ℓ + 1) v v w w' = j)).card : ℝ) *
              (ρ ^ 2 * (4 * ((lang A p j u_j).card : ℝ))) := by gcongr
        _ = 4 * ρ ^ 2 * (((lang A p j u_j).card : ℝ) *
              (((lang A p (ℓ + 1) v).filter (fun w' => w' ≠ w ∧ lcpLevel A p (ℓ + 1) v v w w' = j)).card : ℝ)) := by ring
        _ ≤ 4 * ρ ^ 2 * L := by gcongr
    calc ∑ j ∈ Finset.range (ℓ + 1),
          ∑ w' ∈ ((lang A p (ℓ + 1) v).erase w).filter (fun w' => f w' = j),
            uProb (fun ω => inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w')
        ≤ ∑ _j ∈ Finset.range (ℓ + 1), (4 * ρ ^ 2 * L) := Finset.sum_le_sum hfiber
      _ = ((ℓ + 1 : ℕ) : ℝ) * (4 * ρ ^ 2 * L) := by simp
      _ = 4 * (k_lay : ℝ) * ρ ^ 2 * L := by
          have : ℓ + 1 = k_lay := by omega
          rw [this]; ring
  have hsum_all : ∑ w ∈ lang A p (ℓ + 1) v,
      ∑ w' ∈ (lang A p (ℓ + 1) v).erase w,
        uProb (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay B → Bool =>
          inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w') ≤
      4 * (k_lay : ℝ) * μ ^ 2 := by
    calc ∑ w ∈ lang A p (ℓ + 1) v,
          ∑ w' ∈ (lang A p (ℓ + 1) v).erase w,
            uProb (fun ω => inSHat A p e ω ℓ hℓ v w ∧ inSHat A p e ω ℓ hℓ v w')
        ≤ ∑ _w ∈ lang A p (ℓ + 1) v, (4 * (k_lay : ℝ) * ρ ^ 2 * L) := Finset.sum_le_sum hinner
      _ = L * (4 * (k_lay : ℝ) * ρ ^ 2 * L) := by simp [L]
      _ = 4 * (k_lay : ℝ) * μ ^ 2 := by dsimp [μ]; ring
  linarith

end IdealTrial

end OMA.S_mo_199797.NFAIdeal

-- ==================== stage3c_nfa_concrete.lean ====================
namespace OMA.S_mo_199797.NFAConcrete

open OMA.S_mo_199797.Analytic OMA.S_mo_199797.ProbTools OMA.S_mo_199797.NFAIdeal

private lemma uProb_dec_irrel {A : Type*} [Fintype A] [DecidableEq A]
    {P : (A → Bool) → Prop} {d₁ d₂ : DecidablePred P} :
    @uProb A _ _ P d₁ = @uProb A _ _ P d₂ := by
  rw [uProb_eq_uExp, uProb_eq_uExp]
  congr 1; funext x; by_cases h : P x <;> simp [h]

private lemma uProb_union_bound {A ι : Type*} [Fintype A] [DecidableEq A]
    (s : Finset ι) (P : ι → (A → Bool) → Prop)
    [dAll : DecidablePred (fun ω => ∃ i ∈ s, P i ω)]
    [dEach : ∀ i, DecidablePred (P i)] :
    @uProb A _ _ (fun ω => ∃ i ∈ s, P i ω) dAll ≤ ∑ i ∈ s, @uProb A _ _ (P i) (dEach i) := by
  have h1 : @uProb A _ _ (fun ω => ∃ i ∈ s, P i ω) dAll =
      @uProb A _ _ (fun ω => ∃ i ∈ s, P i ω) (fun ω => Finset.decidableExistsAndFinset) :=
    uProb_dec_irrel
  rw [h1]
  exact @uProb_exists_le A _ _ ι s P dEach

private lemma uProb_union_bound_le {A ι : Type*} [Fintype A] [DecidableEq A]
    (s : Finset ι) (P : ι → (A → Bool) → Prop)
    [dAll : DecidablePred (fun ω => ∃ i ∈ s, P i ω)]
    [dEach : ∀ i, DecidablePred (P i)] (c : ℝ)
    (h : ∀ i ∈ s, @uProb A _ _ (P i) (dEach i) ≤ c) :
    @uProb A _ _ (fun ω => ∃ i ∈ s, P i ω) dAll ≤ (s.card : ℝ) * c := by
  refine (uProb_union_bound s P).trans ?_
  calc ∑ i ∈ s, @uProb A _ _ (P i) (dEach i) ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = (s.card : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]

/-!
# Concrete Bitmask-List Layer-Split `#NFA` Estimator & Exact Probability Proof
1. `uExp_comp_inj`: pulling back uniform bits along an injection preserves `uExp`.
2. Computable bitmask NFA transitions (`wordMask`, `stepMask`, `reachMask`, `allReachMask`, `isActive`).
3. Concrete single-trial bitmask-list algorithm `concreteTrial` & exact layer-by-layer
   equivalence with `NFAIdeal` via `uExp_comp_inj` + Fubini.
4. Full `coreRun`, `outerMedian`, `concreteRun`, polynomial tape bound `tapePoly`,
   and `concreteRun_correct` matching the exact target inequality in `OMA.S_mo_199797.main`.
-/

section PullbackInj

/-- Pulling back a uniform bit-vector along an injection `ι : A ↪ B` preserves `uExp`. -/
lemma uExp_comp_inj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ι : A ↪ B) (g : (A → Bool) → ℝ) :
    uExp (fun ω : B → Bool => g (ω ∘ ι)) = uExp g := by
  let R : Finset B := Finset.univ.image ι
  let invR : ∀ b : B, b ∈ R → A := fun b hb =>
    Classical.choose (Finset.mem_image.mp hb)
  have hinvR_spec : ∀ (b : B) (hb : b ∈ R), ι (invR b hb) = b := fun b hb =>
    (Classical.choose_spec (Finset.mem_image.mp hb)).2
  let e : A ⊕ {b : B // b ∉ R} ≃ B :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun b => if h : b ∈ R then Sum.inl (invR b h) else Sum.inr ⟨b, h⟩
      left_inv := by
        rintro (a | ⟨b, hb⟩)
        · have ha : ι a ∈ R := Finset.mem_image_of_mem ι (Finset.mem_univ a)
          simp only [Sum.elim_inl, ha, ↓reduceDIte]
          exact congrArg Sum.inl (ι.injective (hinvR_spec (ι a) ha))
        · simp [hb]
      right_inv := by
        intro b
        by_cases h : b ∈ R
        · simp [h, hinvR_spec b h]
        · simp [h] }
  rw [← uExp_equiv e (fun ω : B → Bool => g (ω ∘ ι)), uExp_sum_type]
  have hinner : ∀ x : A → Bool,
      uExp (fun y : {b : B // b ∉ R} → Bool => g ((Sum.elim x y ∘ e.symm) ∘ ι)) = g x := fun x => by
    have hconst : (fun y : {b : B // b ∉ R} → Bool => g ((Sum.elim x y ∘ e.symm) ∘ ι)) =
        (fun _ => g x) := by
      funext y; congr 1; funext a
      have ha : ι a ∈ R := Finset.mem_image_of_mem ι (Finset.mem_univ a)
      simp only [Function.comp_apply, e, ha, ↓reduceDIte, Equiv.coe_fn_symm_mk]
      have hia : invR (ι a) ha = a := ι.injective (hinvR_spec (ι a) ha)
      simp [hia]
    rw [hconst, uExp_const]
  simp_rw [hinner]

/-- If `f` on `B → Bool` factors through an injection `ι : A ↪ B`, its `uExp` equals `uExp g`. -/
lemma uExp_eq_of_inj_factor {A B₁ B₂ : Type*} [Fintype A] [DecidableEq A]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (ι₁ : A ↪ B₁) (ι₂ : A ↪ B₂) (f₁ : (B₁ → Bool) → ℝ) (f₂ : (B₂ → Bool) → ℝ)
    (g : (A → Bool) → ℝ)
    (h₁ : ∀ ω : B₁ → Bool, f₁ ω = g (ω ∘ ι₁))
    (h₂ : ∀ ω : B₂ → Bool, f₂ ω = g (ω ∘ ι₂)) :
    uExp f₁ = uExp f₂ := by
  have hf₁ : f₁ = fun ω => g (ω ∘ ι₁) := funext h₁
  have hf₂ : f₂ = fun ω => g (ω ∘ ι₂) := funext h₂
  rw [hf₁, hf₂, uExp_comp_inj, uExp_comp_inj]

end PullbackInj

/-! ### Bitmask Helpers and Computable Reachability -/

section Bitmasks

variable (A : InputNFA)

/-- `testBit` of a sum of distinct powers of two over `Fin n`. -/
lemma testBit_sum_pow_two {n : ℕ} (P : Fin n → Bool) (v : Fin n) :
    (∑ u : Fin n, if P u = true then 2 ^ u.1 else 0).testBit v.1 = P v := by
  have hgen : ∀ (m : ℕ) (Q : Fin m → Bool) (k : ℕ),
      (∑ u : Fin m, if Q u = true then 2 ^ u.1 else 0).testBit k =
      if h : k < m then Q ⟨k, h⟩ else false := by
    intro m
    induction m with
    | zero => intro Q k; simp
    | succ m ih =>
      intro Q k
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      set S := ∑ u : Fin m, if Q u.castSucc = true then 2 ^ u.1 else 0
      have hS_lt : S < 2 ^ m := by
        calc S ≤ ∑ u : Fin m, 2 ^ u.1 := Finset.sum_le_sum fun u _ => by
              split_ifs
              · exact le_rfl
              · exact Nat.zero_le _
          _ = ∑ i ∈ Finset.range m, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
          _ < 2 ^ m := by
              clear S ih Q
              induction m with
              | zero => simp
              | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
      by_cases hlast : Q (Fin.last m) = true
      · simp only [Fin.val_last, hlast, ↓reduceIte]
        by_cases hkm : k < m
        · have hkm' : k < m + 1 := by omega
          simp only [hkm', ↓reduceDIte]
          have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have heven : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
          have hbit : (S + 2 ^ m).testBit k = S.testBit k := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
                Nat.add_mul_div_right _ _ (by positivity)]
            obtain ⟨c, hc⟩ := heven
            rw [hc, Nat.add_mul_mod_self_left]
          rw [hbit, ih (fun u => Q u.castSucc) k]
          simp [hkm]
        · by_cases heq : k = m
          · subst k
            have hbit : (S + 2 ^ m).testBit m = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
                  Nat.div_eq_of_lt hS_lt]
              simp
            have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
            rw [hbit, dif_pos (Nat.lt_succ_self m), hlast_eq, hlast]
          · have hgt : ¬ k < m + 1 := by omega
            have hlt_pow : S + 2 ^ m < 2 ^ k := by
              calc S + 2 ^ m < 2 ^ m + 2 ^ m := by omega
                _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            simp only [hgt, ↓reduceDIte]
            exact Nat.testBit_lt_two_pow hlt_pow
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ih (fun u => Q u.castSucc) k]
        by_cases hkm : k < m
        · have hkm' : k < m + 1 := by omega
          simp [hkm, hkm']
        · by_cases heq : k = m
          · subst k
            have hf : Q (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
            have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
            rw [dif_neg (lt_irrefl m), dif_pos (Nat.lt_succ_self m), hlast_eq, hf]
          · have hgt : ¬ k < m + 1 := by omega
            simp [hkm, hgt]
  have := hgen n P v.1
  simpa [v.2] using this

/-- Compute the reachable-state bitmask after advancing `mask` by letter `a`. -/
def stepMask (mask : ℕ) (a : Fin A.alphabetSize) : ℕ :=
  ∑ v : Fin A.stateCount,
    if (Finset.univ.filter fun u : Fin A.stateCount =>
      mask.testBit u.1 = true ∧ A.transition u a v = true).Nonempty
    then 2 ^ v.1 else 0

lemma testBit_stepMask (mask : ℕ) (a : Fin A.alphabetSize) (v : Fin A.stateCount) :
    (stepMask A mask a).testBit v.1 =
      decide (∃ u : Fin A.stateCount, mask.testBit u.1 = true ∧ A.transition u a v = true) := by
  unfold stepMask
  let P : Fin A.stateCount → Bool := fun v =>
    decide (∃ u : Fin A.stateCount, mask.testBit u.1 = true ∧ A.transition u a v = true)
  have heq : (∑ v : Fin A.stateCount,
      if (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧ A.transition u a v = true).Nonempty
      then 2 ^ v.1 else 0) =
      ∑ v : Fin A.stateCount, if P v = true then 2 ^ v.1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧ A.transition u a v = true).Nonempty ↔ P v = true := by
      simp [P, Finset.Nonempty]
    by_cases h : P v = true
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [heq, testBit_sum_pow_two]

/-- Bitmask of all states reachable from `p` on word `w`. -/
noncomputable def wordMask (p : Fin A.stateCount) {ℓ : ℕ} (w : Fin ℓ → Fin A.alphabetSize) : ℕ := by
  classical
  exact ∑ v : Fin A.stateCount, if decide (w ∈ lang A p ℓ v) = true then 2 ^ v.1 else 0

lemma testBit_wordMask (p : Fin A.stateCount) {ℓ : ℕ} (w : Fin ℓ → Fin A.alphabetSize)
    (v : Fin A.stateCount) :
    (wordMask A p w).testBit v.1 = true ↔ w ∈ lang A p ℓ v := by
  classical
  unfold wordMask
  rw [testBit_sum_pow_two]
  simp

lemma wordMask_zero (p : Fin A.stateCount) (w : Fin 0 → Fin A.alphabetSize) :
    wordMask A p w = 2 ^ p.1 := by
  classical
  unfold wordMask
  have h : (∑ v : Fin A.stateCount, if decide (w ∈ lang A p 0 v) = true then 2 ^ v.1 else 0) =
      ∑ v : Fin A.stateCount, if v = p then 2 ^ v.1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [lang_zero_mem]
  rw [h, Finset.sum_ite_eq' Finset.univ p]
  simp

lemma stepMask_wordMask (p : Fin A.stateCount) {ℓ : ℕ} (w : Fin ℓ → Fin A.alphabetSize)
    (a : Fin A.alphabetSize) :
    stepMask A (wordMask A p w) a = wordMask A p (Fin.snoc w a) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < A.stateCount
  · let v : Fin A.stateCount := ⟨k, hk⟩
    change (stepMask A (wordMask A p w) a).testBit v.1 = (wordMask A p (Fin.snoc w a)).testBit v.1
    rw [testBit_stepMask]
    apply Bool.eq_iff_iff.mpr
    rw [testBit_wordMask, mem_lang_succ]
    simp only [decide_eq_true_eq, testBit_wordMask, Fin.init_snoc, Fin.snoc_last]
  · have hlt1 : stepMask A (wordMask A p w) a < 2 ^ A.stateCount := by
      unfold stepMask
      calc _ ≤ ∑ v : Fin A.stateCount, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
        _ = ∑ i ∈ Finset.range A.stateCount, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
        _ < 2 ^ A.stateCount := by
            clear hk; induction A.stateCount with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hlt2 : wordMask A p (Fin.snoc w a) < 2 ^ A.stateCount := by
      unfold wordMask
      calc _ ≤ ∑ v : Fin A.stateCount, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
        _ = ∑ i ∈ Finset.range A.stateCount, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
        _ < 2 ^ A.stateCount := by
            clear hk; induction A.stateCount with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hge : A.stateCount ≤ k := Nat.le_of_not_lt hk
    rw [Nat.testBit_lt_two_pow (hlt1.trans_le (Nat.pow_le_pow_right (by omega) hge)),
        Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right (by omega) hge))]

/-- Canonical-predecessor check using only the bitmask `mask`. -/
def isCanonMask (mask : ℕ) (a : Fin A.alphabetSize) (v u : Fin A.stateCount) : Bool :=
  decide (∀ u' : Fin A.stateCount, u' < u → A.transition u' a v = true → mask.testBit u'.1 = false)

lemma isCanonMask_wordMask {p : Fin A.stateCount} {ℓ : ℕ} {w : Fin ℓ → Fin A.alphabetSize}
    {a : Fin A.alphabetSize} {v u : Fin A.stateCount}
    (hu : w ∈ lang A p ℓ u) (htr : A.transition u a v = true) :
    isCanonMask A (wordMask A p w) a v u = true ↔
      canonPred A p ℓ v (Fin.snoc w a) = u := by
  unfold isCanonMask
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    refine canonPred_unique A (by simpa [Fin.init_snoc] using hu) (by simpa [Fin.snoc_last] using htr) ?_
    intro u' hu' htr' hmem
    simp only [Fin.init_snoc, Fin.snoc_last] at htr' hmem
    have hf := h u' hu' htr'
    have ht := (testBit_wordMask A p w u').mpr hmem
    rw [ht] at hf
    exact Bool.noConfusion hf
  · intro hcp u' hu' htr'
    have hw : Fin.snoc w a ∈ lang A p (ℓ + 1) v :=
      (mem_lang_succ A).mpr ⟨u, by simpa [Fin.init_snoc] using hu, by simpa [Fin.snoc_last] using htr⟩
    obtain ⟨_, _, hmin⟩ := canonPred_spec A hw
    rw [hcp] at hmin
    have hnot : w ∉ lang A p ℓ u' := by
      have := hmin u' hu' (by simpa [Fin.snoc_last] using htr')
      simpa [Fin.init_snoc] using this
    exact Bool.eq_false_iff.mpr fun ht => hnot ((testBit_wordMask A p w u').mp ht)

/-- Computable reachability mask at layer `ℓ` from start state `p`. -/
def stepAnyMask (mask : ℕ) : ℕ :=
  ∑ v : Fin A.stateCount,
    if (Finset.univ.filter fun u : Fin A.stateCount =>
      mask.testBit u.1 = true ∧
      (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).Nonempty
    then 2 ^ v.1 else 0

lemma testBit_stepAnyMask (mask : ℕ) (v : Fin A.stateCount) :
    (stepAnyMask A mask).testBit v.1 =
      decide (∃ u : Fin A.stateCount, mask.testBit u.1 = true ∧
        ∃ a : Fin A.alphabetSize, A.transition u a v = true) := by
  unfold stepAnyMask
  let P : Fin A.stateCount → Bool := fun v =>
    decide (∃ u : Fin A.stateCount, mask.testBit u.1 = true ∧
      ∃ a : Fin A.alphabetSize, A.transition u a v = true)
  have heq : (∑ v : Fin A.stateCount,
      if (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧
        (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).Nonempty
      then 2 ^ v.1 else 0) =
      ∑ v : Fin A.stateCount, if P v = true then 2 ^ v.1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧
        (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).Nonempty ↔
        P v = true := by
      simp [P, Finset.Nonempty]
    by_cases h : P v = true
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [heq, testBit_sum_pow_two]

def reachMask (p : Fin A.stateCount) : ℕ → ℕ
  | 0 => 2 ^ p.1
  | ℓ + 1 => stepAnyMask A (reachMask p ℓ)

lemma reachBool_eq_true_iff (p : Fin A.stateCount) (ℓ : ℕ) (v : Fin A.stateCount) :
    reachBool A p ℓ v = true ↔ (lang A p ℓ v).Nonempty := by
  unfold reachBool
  exact decide_eq_true_iff

lemma testBit_reachMask (p : Fin A.stateCount) :
    ∀ (ℓ : ℕ) (v : Fin A.stateCount), (reachMask A p ℓ).testBit v.1 = reachBool A p ℓ v
  | 0, v => by
      unfold reachMask
      rw [Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, reachBool_eq_true_iff]
      simp only [Finset.Nonempty, lang_zero_mem]
      constructor
      · intro h; exact ⟨Fin.elim0, Fin.ext h.symm⟩
      · rintro ⟨_, hv⟩; exact congrArg Fin.val hv.symm
  | ℓ + 1, v => by
      unfold reachMask
      rw [testBit_stepAnyMask]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, reachBool_eq_true_iff]
      simp only [testBit_reachMask p ℓ, reachBool_eq_true_iff, Finset.Nonempty]
      constructor
      · rintro ⟨u, ⟨w, hw⟩, a, htr⟩
        exact ⟨Fin.snoc w a, (mem_lang_succ A).mpr ⟨u, by simpa using hw, by simpa using htr⟩⟩
      · rintro ⟨w, hw⟩
        obtain ⟨u, hu, htr⟩ := (mem_lang_succ A).mp hw
        exact ⟨u, ⟨Fin.init w, hu⟩, w (Fin.last ℓ), htr⟩

/-- Computable all-lengths reachability mask from `p` (iterating `mask ↦ mask ||| stepAnyMask mask`). -/
def reachOrStep (mask : ℕ) : ℕ :=
  ∑ v : Fin A.stateCount,
    if mask.testBit v.1 = true ∨ (stepAnyMask A mask).testBit v.1 = true then 2 ^ v.1 else 0

lemma testBit_reachOrStep (mask : ℕ) (v : Fin A.stateCount) :
    (reachOrStep A mask).testBit v.1 = (mask.testBit v.1 || (stepAnyMask A mask).testBit v.1) := by
  unfold reachOrStep
  let P : Fin A.stateCount → Bool := fun v => mask.testBit v.1 || (stepAnyMask A mask).testBit v.1
  have heq : (∑ v : Fin A.stateCount,
      if mask.testBit v.1 = true ∨ (stepAnyMask A mask).testBit v.1 = true then 2 ^ v.1 else 0) =
      ∑ v : Fin A.stateCount, if P v = true then 2 ^ v.1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [P]
  rw [heq, testBit_sum_pow_two]

def allReachMask (p : Fin A.stateCount) : ℕ :=
  (reachOrStep A)^[A.stateCount] (2 ^ p.1)

private lemma testBit_allReach_iter (p : Fin A.stateCount) :
    ∀ (t : ℕ) (v : Fin A.stateCount),
      ((reachOrStep A)^[t] (2 ^ p.1)).testBit v.1 = true ↔
        ∃ w : List (Fin A.alphabetSize), w.length ≤ t ∧ v ∈ A.toNFA.evalFrom {p} w
  | 0, v => by
      simp only [Function.iterate_zero, id_eq, Nat.testBit_two_pow, decide_eq_true_eq,
        Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨[], rfl, by simp [Fin.ext h.symm]⟩
      · rintro ⟨w, rfl, hv⟩
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hv
        exact congrArg Fin.val hv.symm
  | t + 1, v => by
      rw [Function.iterate_succ_apply', testBit_reachOrStep, Bool.or_eq_true, testBit_stepAnyMask]
      simp only [decide_eq_true_eq, testBit_allReach_iter p t]
      constructor
      · rintro (⟨w, hwlen, hw⟩ | ⟨u, ⟨w, hwlen, hw⟩, a, htr⟩)
        · exact ⟨w, by omega, hw⟩
        · refine ⟨w ++ [a], by simp; omega, ?_⟩
          rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
          refine ⟨u, hw, ?_⟩
          rw [NFA.evalFrom_singleton, NFA.mem_stepSet]
          exact ⟨u, rfl, htr⟩
      · rintro ⟨w, hwlen, hw⟩
        by_cases hle : w.length ≤ t
        · exact Or.inl ⟨w, hle, hw⟩
        · have hpos : 0 < w.length := by omega
          have hne : w ≠ [] := List.ne_nil_of_length_pos hpos
          rw [← List.dropLast_append_getLast hne] at hw
          rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hw
          obtain ⟨u, hu, hv⟩ := hw
          rw [NFA.evalFrom_singleton, NFA.mem_stepSet] at hv
          obtain ⟨u', hu', htr⟩ := hv
          have heq : u' = u := hu'
          rw [heq] at htr
          exact Or.inr ⟨u, ⟨w.dropLast, by simp; omega, hu⟩, w.getLast hne, htr⟩

lemma testBit_allReachMask (p v : Fin A.stateCount) :
    (allReachMask A p).testBit v.1 = true ↔ Analytic.Reaches A {p} v := by
  unfold allReachMask
  rw [testBit_allReach_iter]
  constructor
  · rintro ⟨w, _, hw⟩; exact ⟨w, v, rfl, hw⟩
  · intro h
    -- Reuse shortest path bound: if `v` is reachable from `p`, there is a path of length `< n`
    classical
    have hex : ∃ k : ℕ, ∃ w : List (Fin A.alphabetSize), w.length = k ∧ v ∈ A.toNFA.evalFrom {p} w := by
      obtain ⟨w, r, hr, hrun⟩ := h
      have : r = v := hr
      subst this
      exact ⟨w.length, w, rfl, hrun⟩
    obtain ⟨w, hwlen, hrun⟩ := Nat.find_spec hex
    have hsplit : ∀ i : Fin (w.length + 1), ∃ r : Fin A.stateCount,
        r ∈ A.toNFA.evalFrom {p} (w.take i.1) ∧ v ∈ A.toNFA.evalFrom {r} (w.drop i.1) := by
      intro i
      rw [← List.take_append_drop i.1 w, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hrun
      exact hrun
    choose f hf1 hf2 using hsplit
    have hle : ∀ i j : Fin (w.length + 1), f i = f j → j.1 ≤ i.1 := by
      intro i j he
      have hrun' : v ∈ A.toNFA.evalFrom {p} (w.take i.1 ++ w.drop j.1) := by
        rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
        exact ⟨f j, he ▸ hf1 i, hf2 j⟩
      have hmin := Nat.find_min' hex ⟨w.take i.1 ++ w.drop j.1, rfl, hrun'⟩
      rw [List.length_append, List.length_take, List.length_drop] at hmin
      omega
    have hinj : Function.Injective f := fun i j he =>
      Fin.ext (le_antisymm (hle j i he.symm) (hle i j he))
    have hcard : w.length + 1 ≤ A.stateCount := by
      simpa using Fintype.card_le_of_injective f hinj
    exact ⟨w, by omega, hrun⟩

/-- Computable check whether `p` is an active state (`Active A p`). -/
def isActiveBool (p : Fin A.stateCount) : Bool :=
  decide ((∃ q₀ : Fin A.stateCount, A.initial q₀ = true ∧ (allReachMask A q₀).testBit p.1 = true) ∧
          (∃ qf : Fin A.stateCount, A.final qf = true ∧ (allReachMask A p).testBit qf.1 = true))

lemma isActiveBool_iff (p : Fin A.stateCount) :
    isActiveBool A p = true ↔ Analytic.Active A p := by
  unfold isActiveBool Analytic.Active Analytic.Reaches Analytic.Runs
  simp only [decide_eq_true_eq, testBit_allReachMask]
  constructor
  · rintro ⟨⟨q₀, hq₀, ⟨w₁, r₁, hr₁, hrun₁⟩⟩, ⟨qf, hqf, ⟨w₂, r₂, hr₂, hrun₂⟩⟩⟩
    have hr₁' : r₁ = p := hr₁
    have hr₂' : r₂ = qf := hr₂
    subst r₁; subst r₂
    refine ⟨⟨w₁, p, rfl, ?_⟩, ⟨w₂, qf, hqf, hrun₂⟩⟩
    exact NFA.mem_evalFrom_iff_exists.mpr ⟨q₀, hq₀, hrun₁⟩
  · rintro ⟨⟨w₁, r₁, hr₁, hrun₁⟩, ⟨w₂, qf, hqf, hrun₂⟩⟩
    have hr₁' : r₁ = p := hr₁
    subst r₁
    obtain ⟨q₀, hq₀, hrun₁'⟩ := NFA.mem_evalFrom_iff_exists.mp hrun₁
    exact ⟨⟨q₀, hq₀, ⟨w₁, p, rfl, hrun₁'⟩⟩, ⟨qf, hqf, ⟨w₂, qf, rfl, hrun₂⟩⟩⟩

/-- Computable `predMaxExp` using `reachMask`. -/
def predMaxExpComp (p : Fin A.stateCount) (e : ℕ → Fin A.stateCount → ℕ)
    (ℓ : ℕ) (v : Fin A.stateCount) : ℕ :=
  (Finset.univ.filter fun u : Fin A.stateCount =>
    (reachMask A p ℓ).testBit u.1 = true ∧
    (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).sup (e ℓ)

lemma predMaxExpComp_eq (p : Fin A.stateCount) (e : ℕ → Fin A.stateCount → ℕ)
    (ℓ : ℕ) (v : Fin A.stateCount) :
    predMaxExpComp A p e ℓ v = predMaxExp A p e ℓ v := by
  classical
  unfold predMaxExpComp predMaxExp
  congr 1; ext u
  simp [testBit_reachMask, Finset.Nonempty]

end Bitmasks

/-! ### Parameters and Concrete Layer-Split Algorithm -/

section Parameters

def paramB (σ m : ℕ) : ℕ := m * Nat.size σ + 2
def paramNs (m : ℕ) : ℕ := 128 * (m + 1)
def paramHt (n m : ℕ) : ℕ := Nat.size (16 * (m + 1) * n) + 1
def paramNt (n m : ℕ) : ℕ := 2 * paramHt n m + 1
def paramGamma (n m : ℕ) : ℕ := paramNs m * paramNt n m
def paramTheta (n m : ℕ) : ℕ := 32 * m * paramGamma n m * (m + 1) * n
def paramLayerBits (n σ m : ℕ) : ℕ := n * σ * paramTheta n m * (2 * paramB σ m)
def paramTrialBits (n σ m : ℕ) : ℕ := m * paramLayerBits n σ m
def paramCoreBits (n σ m : ℕ) : ℕ := m * (paramGamma n m * paramTrialBits n σ m)
def paramHout (n s : ℕ) : ℕ := s + 2 * Nat.size n + 2
def paramTouter (n s : ℕ) : ℕ := 2 * paramHout n s + 1
def paramTotalBits (n σ m s : ℕ) : ℕ := paramTouter n s * paramCoreBits n σ m

lemma paramB_eq (A : InputNFA) (m : ℕ) : paramB A.alphabetSize m = expCap A m := rfl

lemma paramTheta_gt_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 < paramTheta n m := by
  unfold paramTheta paramGamma paramNs paramNt
  have h1 : 1 ≤ 128 * (m + 1) := by omega
  have h2 : 1 ≤ 2 * paramHt n m + 1 := by omega
  have h3 : 1 ≤ 128 * (m + 1) * (2 * paramHt n m + 1) := Nat.mul_pos h1 h2
  have h4 : 1 ≤ m * (128 * (m + 1) * (2 * paramHt n m + 1)) := Nat.mul_pos hm h3
  have h5 : 1 ≤ m * (128 * (m + 1) * (2 * paramHt n m + 1)) * (m + 1) := Nat.mul_pos h4 (by omega)
  have h6 : 1 ≤ m * (128 * (m + 1) * (2 * paramHt n m + 1)) * (m + 1) * n := Nat.mul_pos h5 hn
  have : 32 * (m * (128 * (m + 1) * (2 * paramHt n m + 1)) * (m + 1) * n) =
      32 * m * (128 * (m + 1) * (2 * paramHt n m + 1)) * (m + 1) * n := by ring
  omega

end Parameters

/-! ### Concrete Single-Trial Bitmask-List Execution & Exact Equivalence with `NFAIdeal` -/

section ConcreteTrial

variable (A : InputNFA) (p : Fin A.stateCount)

/-- Structured bit-index for ONE layer of ONE trial: `(v, a, idx, which, bit)`. -/
abbrev LayerBitIdx (n σ θ B : ℕ) := Fin n × Fin σ × Fin θ × Bool × Fin B

/-- Equivalence between structured `LayerBitIdx` and flat `Fin (n * σ * θ * (2 * B))`. -/
def layerBitEquiv (n σ θ B : ℕ) :
    LayerBitIdx n σ θ B ≃ Fin (n * σ * θ * (2 * B)) :=
  let eBool : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => decide (i.1 = 1)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by intro ⟨i, hi⟩; interval_cases i <;> rfl }
  let e1 : (Bool × Fin B) ≃ Fin (2 * B) :=
    (Equiv.prodCongr eBool (Equiv.refl _)).trans finProdFinEquiv
  let e2 : (Fin n × Fin σ) ≃ Fin (n * σ) := finProdFinEquiv
  let e3 : (Fin (n * σ) × Fin θ) ≃ Fin (n * σ * θ) := finProdFinEquiv
  let e4 : (Fin (n * σ * θ) × Fin (2 * B)) ≃ Fin (n * σ * θ * (2 * B)) := finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin n))
    (Equiv.prodCongr (Equiv.refl (Fin σ))
      (Equiv.prodCongr (Equiv.refl (Fin θ)) e1))).trans <|
    ((Equiv.prodAssoc (Fin n) (Fin σ) _).symm.trans <|
      (Equiv.prodCongr e2 (Equiv.refl _)).trans <|
        ((Equiv.prodAssoc (Fin (n * σ)) (Fin θ) _).symm.trans <|
          (Equiv.prodCongr e3 (Equiv.refl _)).trans e4))

lemma layerBitEquiv_val (n σ θ B : ℕ) (v : Fin n) (a : Fin σ) (idx : Fin θ)
    (wh : Bool) (bit : Fin B) :
    (layerBitEquiv n σ θ B (v, a, idx, wh, bit)).1 =
      (((v.1 * σ + a.1) * θ + idx.1) * 2 + (if wh then 1 else 0)) * B + bit.1 := by
  cases wh <;> simp [layerBitEquiv, finProdFinEquiv] <;> ring

/-- Check if the first `d` bits of a `Fin B → Bool` vector are all `true`. -/
def bitsPass {B : ℕ} (bits : Fin B → Bool) (d : ℕ) : Bool :=
  decide (∀ i : Fin B, i.1 < d → bits i = true)

/-- One layer step of the concrete bitmask-list trial (given layer bits `layerBits`).
For intermediate layers (`isLast = false`), builds `nextList` capped so `totalS + nextList.length < θ`.
For the final layer (`isLast = true`), counts surviving words per target state `v`. -/
def concreteLayerStep (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (ℓ : ℕ) (isLast : Bool)
    (layerBits : LayerBitIdx A.stateCount A.alphabetSize (paramTheta A.stateCount m)
      (paramB A.alphabetSize m) → Bool)
    (aborted : Bool) (totalS : ℕ) (curList : List (Fin A.stateCount × ℕ)) :
    Bool × ℕ × List (Fin A.stateCount × ℕ) × (Fin A.stateCount → ℕ) :=
  let n := A.stateCount
  let σ := A.alphabetSize
  let θ := paramTheta n m
  let B := paramB σ m
  if aborted then (true, totalS, [], fun _ => 0)
  else
    let allCandidates : List (Fin n × Fin σ × Fin curList.length) :=
      (List.finRange n).flatMap fun v =>
        (List.finRange σ).flatMap fun a =>
          (List.finRange curList.length).map fun idx => (v, a, idx)
    let passedEdge := allCandidates.filter fun ⟨v, a, idx⟩ =>
      let entry := curList[idx]
      let u := entry.1
      let mask := entry.2
      (reachMask A p (ℓ + 1)).testBit v.1 &&
      A.transition u a v &&
      isCanonMask A mask a v u &&
      if h : idx.1 < θ then
        bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, false, bit))
          (predMaxExpComp A p e ℓ v - e ℓ u)
      else false
    if isLast then
      let cnt : Fin n → ℕ := fun v => (passedEdge.filter fun z => decide (z.1 = v)).length
      (false, totalS, [], cnt)
    else
      let passedPost := passedEdge.filter fun ⟨v, a, idx⟩ =>
        if h : idx.1 < θ then
          bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, true, bit))
            (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
        else false
      if θ ≤ totalS + passedPost.length then
        (true, θ, [], fun _ => 0)
      else
        let nextList := passedPost.map fun ⟨v, a, idx⟩ =>
          (v, stepMask A (curList[idx]).2 a)
        (false, totalS + passedPost.length, nextList, fun _ => 0)

/-- Full concrete trial running layers `0, ..., k_lay - 1` (for `1 ≤ k_lay ≤ m`). -/
def concreteTrialAux (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (k_lay : ℕ)
    (t : Fin (paramTrialBits A.stateCount A.alphabetSize m) → Bool) :
    ℕ → Bool × ℕ × List (Fin A.stateCount × ℕ) × (Fin A.stateCount → ℕ)
  | 0 => (false, 1, [(p, 2 ^ p.1)], fun _ => 0)
  | ℓ + 1 =>
      let prev := concreteTrialAux m e k_lay t ℓ
      if hℓ : ℓ < m then
        let flatLayer := sliceTape m (paramLayerBits A.stateCount A.alphabetSize m) t ⟨ℓ, hℓ⟩
        let layerBits := flatLayer ∘ layerBitEquiv A.stateCount A.alphabetSize
          (paramTheta A.stateCount m) (paramB A.alphabetSize m)
        concreteLayerStep A p m e ℓ (decide (ℓ + 1 = k_lay)) layerBits prev.1 prev.2.1 prev.2.2.1
      else prev

def concreteTrial (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (k_lay : ℕ)
    (t : Fin (paramTrialBits A.stateCount A.alphabetSize m) → Bool) :
    Bool × (Fin A.stateCount → ℕ) :=
  let res := concreteTrialAux A p m e k_lay t k_lay
  (res.1, res.2.2.2)

/-- Parallel word-carrying version of `concreteLayerStep` operating on `List (Fin n × (Fin ℓ → Fin σ))`
and ideal layer bits `LayerIdealAddr` (so we can couple `concreteTrial` directly with `NFAIdeal`!). -/
noncomputable def idealLayerStep {k_lay : ℕ} (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (ℓ : ℕ) (hℓ : ℓ < k_lay)
    (isLast : Bool)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool)
    (aborted : Bool) (totalS : ℕ)
    (curWords : List (Fin A.stateCount × (Fin ℓ → Fin A.alphabetSize))) :
    Bool × ℕ × List (Fin A.stateCount × (Fin (ℓ + 1) → Fin A.alphabetSize)) × (Fin A.stateCount → ℕ) :=
  let n := A.stateCount
  let σ := A.alphabetSize
  let θ := paramTheta n m
  if aborted then (true, totalS, [], fun _ => 0)
  else
    let allCandidates : List (Fin n × Fin σ × Fin curWords.length) :=
      (List.finRange n).flatMap fun v =>
        (List.finRange σ).flatMap fun a =>
          (List.finRange curWords.length).map fun idx => (v, a, idx)
    let passedEdge := allCandidates.filter fun ⟨v, a, idx⟩ =>
      let entry := curWords[idx]
      let u := entry.1
      let w := entry.2
      (reachMask A p (ℓ + 1)).testBit v.1 &&
      A.transition u a v &&
      isCanonMask A (wordMask A p w) a v u &&
      bitsPass (fun bit => ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v u a w bit))
        (predMaxExpComp A p e ℓ v - e ℓ u)
    if isLast then
      let cnt : Fin n → ℕ := fun v => (passedEdge.filter fun z => decide (z.1 = v)).length
      (false, totalS, [], cnt)
    else
      let passedPost := passedEdge.filter fun ⟨v, a, idx⟩ =>
        let w := (curWords[idx]).2
        bitsPass (fun bit => ω (TrialAddr.post ⟨ℓ, hℓ⟩ v (Fin.snoc w a) bit))
          (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
      if θ ≤ totalS + passedPost.length then
        (true, θ, [], fun _ => 0)
      else
        let nextWords := passedPost.map fun ⟨v, a, idx⟩ =>
          (v, Fin.snoc (curWords[idx]).2 a)
        (false, totalS + passedPost.length, nextWords, fun _ => 0)

/-- Ideal capped trial running `idealLayerStep` from `0` to `k_lay`. -/
noncomputable def idealTrialAux {k_lay : ℕ} (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool) :
    ∀ (ℓ : ℕ), ℓ ≤ k_lay →
      Bool × ℕ × List (Fin A.stateCount × (Fin ℓ → Fin A.alphabetSize)) × (Fin A.stateCount → ℕ)
  | 0, _ => (false, 1, [(p, Fin.elim0)], fun _ => 0)
  | ℓ + 1, hℓ =>
      let prev := idealTrialAux m e ω ℓ (Nat.le_of_succ_le hℓ)
      idealLayerStep A p m e ℓ hℓ (decide (ℓ + 1 = k_lay)) ω prev.1 prev.2.1 prev.2.2.1

/-- State invariant connecting `curWords` at layer `ℓ` with `inS` in `NFAIdeal`. -/
def WordsMatch {k_lay : ℕ} (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool)
    (ℓ : ℕ) (hℓ : ℓ ≤ k_lay) (curWords : List (Fin A.stateCount × (Fin ℓ → Fin A.alphabetSize))) :
    Prop :=
  curWords.Nodup ∧
  ∀ u w, (u, w) ∈ curWords ↔ w ∈ lang A p ℓ u ∧ inS A p e ω ℓ hℓ u w

/-- Step preservation for `idealLayerStep`: exact bijection with `inSHat` and `inS`! -/
lemma idealLayerStep_spec {k_lay : ℕ} (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (isLast : Bool)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool)
    (totalS : ℕ) (curWords : List (Fin A.stateCount × (Fin ℓ → Fin A.alphabetSize)))
    (hMatch : WordsMatch A p m e ω ℓ (Nat.le_of_lt hℓ) curWords) :
    let res := idealLayerStep A p m e ℓ hℓ isLast ω false totalS curWords
    (isLast = true →
      res.1 = false ∧
      ∀ v : Fin A.stateCount, res.2.2.2 v = idealSHatCard A p e ω ℓ hℓ v) ∧
    (isLast = false →
      let nextSum := ∑ v : Fin A.stateCount, idealSCard A p e ω (ℓ + 1) hℓ v
      (res.1 = true ↔ paramTheta A.stateCount m ≤ totalS + nextSum) ∧
      (res.1 = false →
        res.2.1 = totalS + nextSum ∧
        res.2.1 < paramTheta A.stateCount m ∧
        WordsMatch A p m e ω (ℓ + 1) hℓ res.2.2.1)) := by
  classical
  let n := A.stateCount
  let σ := A.alphabetSize
  let allCandidates : List (Fin n × Fin σ × Fin curWords.length) :=
    (List.finRange n).flatMap fun v =>
      (List.finRange σ).flatMap fun a =>
        (List.finRange curWords.length).map fun idx => (v, a, idx)
  have hall_nodup : allCandidates.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
      · exact (List.nodup_finRange _).map fun _ _ h => by injection h with _ h2; injection h2
      · refine (List.nodup_finRange σ).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
        intro z hz1 hz2
        simp only [List.mem_map] at hz1 hz2
        obtain ⟨_, _, rfl⟩ := hz1
        obtain ⟨_, _, heq⟩ := hz2
        have ha : a₂ = a₁ := by injection heq with _ h2; injection h2
        exact hne ha.symm
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun v₁ _ v₂ _ hne => ?_
      intro z hz1 hz2
      simp only [List.mem_flatMap, List.mem_map] at hz1 hz2
      obtain ⟨_, _, _, _, rfl⟩ := hz1
      obtain ⟨_, _, _, _, heq⟩ := hz2
      have hv : v₂ = v₁ := by injection heq
      exact hne hv.symm
  have hall_mem : ∀ z : Fin n × Fin σ × Fin curWords.length, z ∈ allCandidates := fun ⟨v, a, idx⟩ => by
    simp [allCandidates]
  let passedEdge := allCandidates.filter fun ⟨v, a, idx⟩ =>
    let entry := curWords[idx]
    (reachMask A p (ℓ + 1)).testBit v.1 &&
    A.transition entry.1 a v &&
    isCanonMask A (wordMask A p entry.2) a v entry.1 &&
    bitsPass (fun bit => ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v entry.1 a entry.2 bit))
      (predMaxExpComp A p e ℓ v - e ℓ entry.1)
  have hpe_nodup : passedEdge.Nodup := hall_nodup.filter _
  -- Key characterization of `passedEdge`:
  have hpe_mem : ∀ v a idx, (v, a, idx) ∈ passedEdge ↔
      let u := (curWords[idx]).1
      let w := (curWords[idx]).2
      Fin.snoc w a ∈ lang A p (ℓ + 1) v ∧
      canonPred A p ℓ v (Fin.snoc w a) = u ∧
      inSHat A p e ω ℓ hℓ v (Fin.snoc w a) := by
    intro v a idx
    simp only [passedEdge, List.mem_filter, hall_mem, true_and, Bool.and_eq_true]
    set u := (curWords[idx]).1
    set w := (curWords[idx]).2
    have hmem_cur : (u, w) ∈ curWords := List.getElem_mem idx.2
    obtain ⟨hw_lang, hw_inS⟩ := (hMatch.2 u w).mp hmem_cur
    constructor
    · rintro ⟨⟨⟨hreach, htr⟩, hcan⟩, hcoin⟩
      have hw_snoc : Fin.snoc w a ∈ lang A p (ℓ + 1) v :=
        (mem_lang_succ A).mpr ⟨u, by simpa using hw_lang, by simpa using htr⟩
      have hcp : canonPred A p ℓ v (Fin.snoc w a) = u :=
        (isCanonMask_wordMask A hw_lang htr).mp hcan
      refine ⟨hw_snoc, hcp, hw_snoc, ?_, ?_⟩
      · simpa [hcp, Fin.init_snoc] using hw_inS
      · simp only [bitsPass, decide_eq_true_eq, predMaxExpComp_eq] at hcoin
        simpa [coinPass, hcp, Fin.init_snoc, Fin.snoc_last] using hcoin
    · rintro ⟨hw_snoc, hcp, _, _, hcoin⟩
      obtain ⟨_, htr', _⟩ := canonPred_spec A hw_snoc
      have htr : A.transition u a v = true := by simpa [hcp, Fin.snoc_last] using htr'
      have hreach : (reachMask A p (ℓ + 1)).testBit v.1 = true := by
        rw [testBit_reachMask]; simp [reachBool]; exact ⟨Fin.snoc w a, hw_snoc⟩
      have hcan : isCanonMask A (wordMask A p w) a v u = true :=
        (isCanonMask_wordMask A hw_lang htr).mpr hcp
      refine ⟨⟨⟨hreach, htr⟩, hcan⟩, ?_⟩
      simp only [bitsPass, decide_eq_true_eq, predMaxExpComp_eq]
      simpa [coinPass, hcp, Fin.init_snoc, Fin.snoc_last] using hcoin
  -- Map `(v, a, idx) ↦ (v, Fin.snoc (curWords[idx]).2 a)` is injective on `passedEdge`!
  have hmap_inj : ∀ z₁ ∈ passedEdge, ∀ z₂ ∈ passedEdge,
      (z₁.1, Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[z₁.2.2]).2 z₁.2.1) =
      (z₂.1, Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[z₂.2.2]).2 z₂.2.1) →
      z₁ = z₂ := by
    rintro ⟨v₁, a₁, idx₁⟩ hz₁ ⟨v₂, a₂, idx₂⟩ hz₂ heq
    have hv : v₁ = v₂ := congrArg Prod.fst heq
    subst hv
    have hsnoc : Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx₁]).2 a₁ =
        Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx₂]).2 a₂ := by
      simpa using congrArg Prod.snd heq
    have ha : a₁ = a₂ := by
      have := congrFun hsnoc (Fin.last ℓ)
      simpa [Fin.snoc_last] using this
    subst ha
    have hw : (curWords[idx₁]).2 = (curWords[idx₂]).2 := by
      funext i
      have := congrFun hsnoc i.castSucc
      simpa [Fin.snoc_castSucc] using this
    have hcp₁ := ((hpe_mem v₁ a₁ idx₁).mp hz₁).2.1
    have hcp₂ := ((hpe_mem v₁ a₁ idx₂).mp hz₂).2.1
    have hu : (curWords[idx₁]).1 = (curWords[idx₂]).1 := by
      rw [← hcp₁, ← hcp₂, hw]
    have hentry : curWords[idx₁] = curWords[idx₂] := Prod.ext hu hw
    have hidx : idx₁ = idx₂ := Fin.ext ((List.Nodup.getElem_inj_iff hMatch.1).mp hentry)
    subst hidx; rfl
  -- Bijection between `passedEdge.filter (·.1 = v)` and `(lang (ℓ+1) v).filter (inSHat ...)`
  have hcnt_eq : ∀ v : Fin n,
      (passedEdge.filter fun z => decide (z.1 = v)).length = idealSHatCard A p e ω ℓ hℓ v := by
    intro v
    let L := passedEdge.filter fun z => decide (z.1 = v)
    have hL_nodup : L.Nodup := hpe_nodup.filter _
    rw [← List.toFinset_card_of_nodup hL_nodup]
    unfold idealSHatCard
    refine Finset.card_bij (fun z _ => Fin.snoc (curWords[z.2.2]).2 z.2.1) ?_ ?_ ?_
    · intro z hz
      rw [List.mem_toFinset] at hz
      obtain ⟨hzpe, hzv⟩ := List.mem_filter.mp hz
      simp only [decide_eq_true_eq] at hzv
      subst hzv
      obtain ⟨hwl, _, hhat⟩ := (hpe_mem z.1 z.2.1 z.2.2).mp hzpe
      exact Finset.mem_filter.mpr ⟨hwl, hhat⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [List.mem_toFinset] at hz₁ hz₂
      obtain ⟨hz₁pe, hv₁⟩ := List.mem_filter.mp hz₁
      obtain ⟨hz₂pe, hv₂⟩ := List.mem_filter.mp hz₂
      simp only [decide_eq_true_eq] at hv₁ hv₂
      exact hmap_inj z₁ hz₁pe z₂ hz₂pe (Prod.ext (hv₁.trans hv₂.symm) heq)
    · intro w hw
      obtain ⟨hwl, hhat⟩ := Finset.mem_filter.mp hw
      obtain ⟨hinit_lang, htr, _⟩ := canonPred_spec A hwl
      set u := canonPred A p ℓ v w
      have hinit_inS : inS A p e ω ℓ (Nat.le_of_lt hℓ) u (Fin.init w) := hhat.2.1
      have hmem_cur : (u, Fin.init w) ∈ curWords := (hMatch.2 u (Fin.init w)).mpr ⟨hinit_lang, hinit_inS⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_cur
      let z : Fin n × Fin σ × Fin curWords.length := (v, w (Fin.last ℓ), ⟨idx, hidx_lt⟩)
      have hsnoc_eq : Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)) = w := by
        rw [hidx_eq]
        exact Fin.snoc_init_self w
      have hzpe : z ∈ passedEdge := by
        rw [hpe_mem]
        refine ⟨?_, ?_, ?_⟩
        · change Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)) ∈ lang A p (ℓ + 1) v
          rw [hsnoc_eq]; exact hwl
        · change canonPred A p ℓ v (Fin.snoc (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ))) =
            (curWords[idx]'hidx_lt).1
          rw [hidx_eq, Fin.snoc_init_self]
        · change inSHat A p e ω ℓ hℓ v (Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)))
          rw [hsnoc_eq]; exact hhat
      refine ⟨z, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hzpe, by simp [z]⟩), hsnoc_eq⟩
  constructor
  · intro hlast
    simp only [idealLayerStep, hlast, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hcnt_eq⟩
  · intro hnotlast
    simp only [idealLayerStep, hnotlast, Bool.false_eq_true, ↓reduceIte]
    let passedPost := passedEdge.filter fun ⟨v, a, idx⟩ =>
      bitsPass (fun bit => ω (TrialAddr.post ⟨ℓ, hℓ⟩ v (Fin.snoc (curWords[idx]).2 a) bit))
        (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
    let nextWords := passedPost.map fun ⟨v, a, idx⟩ =>
      (v, Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]).2 a)
    have hpp_nodup : passedPost.Nodup := hpe_nodup.filter _
    have hnw_nodup : nextWords.Nodup := by
      refine List.Nodup.map_on ?_ hpp_nodup
      intro z₁ hz₁ z₂ hz₂ heq
      exact hmap_inj z₁ (List.mem_filter.mp hz₁).1 z₂ (List.mem_filter.mp hz₂).1 heq
    have hnw_mem : ∀ v w, (v, w) ∈ nextWords ↔
        w ∈ lang A p (ℓ + 1) v ∧ inS A p e ω (ℓ + 1) hℓ v w := by
      intro v w
      constructor
      · intro hm
        obtain ⟨⟨v', a, idx⟩, hpp, heq⟩ := List.mem_map.mp hm
        have hv : v' = v := congrArg Prod.fst heq
        subst v'
        have hw : Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]).2 a = w := by
          simpa using congrArg Prod.snd heq
        obtain ⟨hzpe, hpost⟩ := List.mem_filter.mp hpp
        obtain ⟨hwl, _, hhat⟩ := (hpe_mem v a idx).mp hzpe
        rw [hw] at hwl hhat
        simp only [bitsPass, decide_eq_true_eq, predMaxExpComp_eq, hw] at hpost
        exact ⟨hwl, (inS_succ_iff A p e ω ℓ hℓ v w).mpr ⟨hhat, hpost⟩⟩
      · rintro ⟨hwl, hinS⟩
        obtain ⟨hhat, hpost⟩ := (inS_succ_iff A p e ω ℓ hℓ v w).mp hinS
        obtain ⟨hinit_lang, _, _⟩ := canonPred_spec A hwl
        set u := canonPred A p ℓ v w
        have hmem_cur : (u, Fin.init w) ∈ curWords :=
          (hMatch.2 u (Fin.init w)).mpr ⟨hinit_lang, hhat.2.1⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_cur
        let z : Fin n × Fin σ × Fin curWords.length := (v, w (Fin.last ℓ), ⟨idx, hidx_lt⟩)
        have hsnoc_eq : Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)) = w := by
          rw [hidx_eq]; exact Fin.snoc_init_self w
        have hzpe : z ∈ passedEdge := by
          rw [hpe_mem]
          refine ⟨?_, ?_, ?_⟩
          · change Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)) ∈ lang A p (ℓ + 1) v
            rw [hsnoc_eq]; exact hwl
          · change canonPred A p ℓ v (Fin.snoc (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ))) =
              (curWords[idx]'hidx_lt).1
            rw [hidx_eq, Fin.snoc_init_self]
          · change inSHat A p e ω ℓ hℓ v (Fin.snoc (α := fun _ => Fin A.alphabetSize) (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ)))
            rw [hsnoc_eq]; exact hhat
        have hzpp : z ∈ passedPost := by
          refine List.mem_filter.mpr ⟨hzpe, ?_⟩
          simp only [bitsPass, decide_eq_true_eq, predMaxExpComp_eq]
          change ∀ i : Fin (paramB A.alphabetSize m),
            i.1 < e (ℓ + 1) v - predMaxExp A p e ℓ v →
              ω (TrialAddr.post ⟨ℓ, hℓ⟩ v (Fin.snoc (α := fun _ => Fin A.alphabetSize)
                (curWords[idx]'hidx_lt).2 (w (Fin.last ℓ))) i) = true
          rw [hsnoc_eq]; exact hpost
        exact List.mem_map.mpr ⟨z, hzpp, Prod.ext rfl hsnoc_eq⟩
    have hlen_eq : passedPost.length = ∑ v : Fin n, idealSCard A p e ω (ℓ + 1) hℓ v := by
      have h1 : passedPost.length = nextWords.length := (List.length_map _).symm
      rw [h1, ← List.toFinset_card_of_nodup hnw_nodup]
      have hfin : nextWords.toFinset =
          Finset.univ.biUnion fun v : Fin n =>
            ((lang A p (ℓ + 1) v).filter fun w => inS A p e ω (ℓ + 1) hℓ v w).image (fun w => (v, w)) := by
        ext ⟨v, w⟩
        simp only [List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, hnw_mem]
        constructor
        · intro h; exact ⟨v, w, h, rfl, rfl⟩
        · rintro ⟨v', w', h, rfl, rfl⟩; exact h
      rw [hfin, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ fun _ _ h => by injection h]
        rfl
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
        exact hne (congrArg Prod.fst heq).symm
    change let res := if paramTheta A.stateCount m ≤ totalS + passedPost.length then
        (true, paramTheta A.stateCount m, [], fun _ => 0)
      else (false, totalS + passedPost.length, nextWords, fun _ => 0)
      (res.1 = true ↔ paramTheta A.stateCount m ≤ totalS + ∑ v, idealSCard A p e ω (ℓ + 1) hℓ v) ∧
      (res.1 = false → res.2.1 = totalS + ∑ v, idealSCard A p e ω (ℓ + 1) hℓ v ∧
        res.2.1 < paramTheta A.stateCount m ∧ WordsMatch A p m e ω (ℓ + 1) hℓ res.2.2.1)
    rw [← hlen_eq]
    by_cases hcap : paramTheta A.stateCount m ≤ totalS + passedPost.length
    · simp [hcap]
    · simp only [hcap, ↓reduceIte, Bool.false_eq_true, false_iff, true_implies]
      exact ⟨trivial, trivial, by omega, ⟨hnw_nodup, hnw_mem⟩⟩

/-- Ideal capped trial matches `NFAIdeal` counts whenever total ideal `S` size `< θ`. -/
lemma idealTrialAux_spec {k_lay : ℕ} (m : ℕ) (hk : 1 ≤ k_lay) (hkm : k_lay ≤ m)
    (hn : 1 ≤ A.stateCount) (e : ℕ → Fin A.stateCount → ℕ)
    (ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k_lay),
      let res := idealTrialAux A p m e ω ℓ hℓ
      (ℓ < k_lay →
        let prefSum := ∑ j : Fin (ℓ + 1), ∑ v : Fin A.stateCount,
          idealSCard A p e ω j.1 (by omega) v
        (res.1 = true ↔ paramTheta A.stateCount m ≤ prefSum) ∧
        (res.1 = false → res.2.1 = prefSum ∧ res.2.1 < paramTheta A.stateCount m ∧
          WordsMatch A p m e ω ℓ hℓ res.2.2.1)) ∧
      (ℓ = k_lay →
        let fullSum := ∑ j : Fin k_lay, ∑ v : Fin A.stateCount,
          idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v
        (res.1 = true ↔ paramTheta A.stateCount m ≤ fullSum) ∧
        (res.1 = false →
          ∀ v : Fin A.stateCount, res.2.2.2 v = idealSHatCard A p e ω (k_lay - 1) (by omega) v))
  | 0, hℓ => by
      have hθ : 1 < paramTheta A.stateCount m := paramTheta_gt_one hn (by omega)
      have hsum0 : (∑ j : Fin 1, ∑ v : Fin A.stateCount, idealSCard A p e ω j.1 (by omega) v) = 1 := by
        rw [Fin.sum_univ_one]
        have hv : ∀ v : Fin A.stateCount,
            idealSCard A p e ω 0 (Nat.zero_le k_lay) v = if v = p then 1 else 0 := fun v => by
          unfold idealSCard
          by_cases hvp : v = p
          · subst v
            have : (lang A p 0 p).filter (fun w => inS A p e ω 0 (Nat.zero_le k_lay) p w) =
                lang A p 0 p := by
              ext w; simp [inS]
            rw [this, lang_zero_card, if_pos rfl]
          · have : (lang A p 0 v).filter (fun w => inS A p e ω 0 (Nat.zero_le k_lay) v w) = ∅ := by
              ext w; simp [inS, hvp]
            rw [this, Finset.card_empty, if_neg hvp]
        simp [hv]
      constructor
      · intro _
        simp only [idealTrialAux, hsum0]
        refine ⟨by simp [show ¬ paramTheta A.stateCount m ≤ 1 by omega], fun _ => ⟨trivial, hθ, ?_⟩⟩
        refine ⟨List.nodup_singleton _, fun u w => ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq, lang_zero_mem, inS]
        constructor
        · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, _⟩; exact ⟨rfl, funext fun i => Fin.elim0 i⟩
      · intro h0; omega
  | ℓ + 1, hℓ => by
      have hprev := idealTrialAux_spec m hk hkm hn e ω ℓ (Nat.le_of_succ_le hℓ)
      have hprev_lt := hprev.1 (by omega)
      generalize hprev_eq : idealTrialAux A p m e ω ℓ (Nat.le_of_succ_le hℓ) = prev at hprev_lt
      by_cases hlast : ℓ + 1 = k_lay
      · constructor
        · intro hlt; omega
        · intro _
          simp only [idealTrialAux, hprev_eq]
          rw [decide_eq_true hlast]
          have hsum_eq : (∑ j : Fin (ℓ + 1), ∑ v : Fin A.stateCount, idealSCard A p e ω j.1 (by omega) v) =
              ∑ j : Fin k_lay, ∑ v : Fin A.stateCount, idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v := by
            subst hlast; rfl
          by_cases hab : prev.1 = true
          · simp only [idealLayerStep, hab, ↓reduceIte, true_iff, Bool.true_eq_false, false_implies, and_true]
            rw [← hsum_eq]
            exact hprev_lt.1.mp hab
          · have habf : prev.1 = false := Bool.eq_false_iff.mpr hab
            obtain ⟨_, _, hMatch⟩ := hprev_lt.2 habf
            have hstep := (idealLayerStep_spec A p m e ℓ hℓ true ω prev.2.1 prev.2.2.1 hMatch).1 rfl
            rw [habf]
            refine ⟨?_, fun _ v => ?_⟩
            · simp only [hstep.1, Bool.false_eq_true, false_iff, ← hsum_eq]
              exact fun hge => hab (hprev_lt.1.mpr hge)
            · have hℓeq : ℓ = k_lay - 1 := by omega
              rw [hstep.2 v]
              subst hℓeq; rfl
      · constructor
        · intro _
          simp only [idealTrialAux, hprev_eq]
          rw [decide_eq_false hlast]
          have hsum_succ : (∑ j : Fin (ℓ + 2), ∑ v : Fin A.stateCount, idealSCard A p e ω j.1 (by omega) v) =
              (∑ j : Fin (ℓ + 1), ∑ v : Fin A.stateCount, idealSCard A p e ω j.1 (by omega) v) +
              ∑ v : Fin A.stateCount, idealSCard A p e ω (ℓ + 1) hℓ v := by
            rw [Fin.sum_univ_castSucc]; rfl
          by_cases hab : prev.1 = true
          · simp only [idealLayerStep, hab, ↓reduceIte, true_iff, Bool.true_eq_false, false_implies, and_true]
            rw [hsum_succ]
            exact (hprev_lt.1.mp hab).trans (Nat.le_add_right _ _)
          · have habf : prev.1 = false := Bool.eq_false_iff.mpr hab
            obtain ⟨htot, _, hMatch⟩ := hprev_lt.2 habf
            have hstep := (idealLayerStep_spec A p m e ℓ hℓ false ω prev.2.1 prev.2.2.1 hMatch).2 rfl
            rw [habf, hsum_succ, ← htot]
            exact hstep
        · intro heq; exact absurd heq hlast

/-- Layer coupling: for fixed `Nodup` `curWords` with `curWords.length < θ` and `(u, w) ∈ curWords → w ∈ lang A p ℓ u`,
the pushforward of `concreteLayerStep` over `layerBits` equals the pushforward of `idealLayerStep` over `ω_ℓ`! -/
lemma uExp_layerStep_eq {k_lay : ℕ} (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ)
    (ℓ : ℕ) (hℓ : ℓ < k_lay) (isLast : Bool) (aborted : Bool) (totalS : ℕ)
    (curWords : List (Fin A.stateCount × (Fin ℓ → Fin A.alphabetSize)))
    (hNodup : curWords.Nodup) (hLen : curWords.length < paramTheta A.stateCount m)
    (hLang : ∀ u w, (u, w) ∈ curWords → w ∈ lang A p ℓ u)
    (F : Bool × ℕ × List (Fin A.stateCount × ℕ) × (Fin A.stateCount → ℕ) → ℝ) :
    let curMasks := curWords.map fun z => (z.1, wordMask A p z.2)
    uExp (fun flat : Fin (paramLayerBits A.stateCount A.alphabetSize m) → Bool =>
      let layerBits := flat ∘ layerBitEquiv A.stateCount A.alphabetSize
        (paramTheta A.stateCount m) (paramB A.alphabetSize m)
      F (concreteLayerStep A p m e ℓ isLast layerBits aborted totalS curMasks)) =
    uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool =>
      let res := idealLayerStep A p m e ℓ hℓ isLast ω aborted totalS curWords
      F (res.1, res.2.1, res.2.2.1.map fun z => (z.1, wordMask A p z.2), res.2.2.2)) := by
  classical
  dsimp only
  let n := A.stateCount
  let σ := A.alphabetSize
  let θ := paramTheta n m
  let B := paramB σ m
  let curMasks := curWords.map fun z => (z.1, wordMask A p z.2)
  -- Transport flat tape to `LayerBitIdx n σ θ B → Bool`
  have htr_uExp : uExp (fun flat : Fin (paramLayerBits n σ m) → Bool =>
      F (concreteLayerStep A p m e ℓ isLast (flat ∘ layerBitEquiv n σ θ B) aborted totalS curMasks)) =
      uExp (fun layerBits : LayerBitIdx n σ θ B → Bool =>
        F (concreteLayerStep A p m e ℓ isLast layerBits aborted totalS curMasks)) :=
    uExp_equiv (layerBitEquiv n σ θ B).symm (fun layerBits =>
      F (concreteLayerStep A p m e ℓ isLast layerBits aborted totalS curMasks))
  rw [htr_uExp]
  -- Define the subtype of USED layer bit coordinates (only canonical valid transitions)
  let ActiveEdge : Fin n × Fin σ × Fin curWords.length → Prop := fun ⟨v, a, idx⟩ =>
    let u := (curWords[idx]).1
    let w := (curWords[idx]).2
    (reachMask A p (ℓ + 1)).testBit v.1 = true ∧
    A.transition u a v = true ∧
    isCanonMask A (wordMask A p w) a v u = true
  let UsedBit := { z : Fin n × Fin σ × Fin curWords.length × Bool × Fin B //
    ActiveEdge (z.1, z.2.1, z.2.2.1) }
  -- Injection 1: UsedBit ↪ LayerBitIdx n σ θ B
  let ι₁ : UsedBit ↪ LayerBitIdx n σ θ B :=
    { toFun := fun ⟨⟨v, a, idx, wh, bit⟩, _⟩ => (v, a, ⟨idx.1, lt_trans idx.2 hLen⟩, wh, bit)
      inj' := by
        rintro ⟨⟨v₁, a₁, idx₁, wh₁, bit₁⟩, _⟩ ⟨⟨v₂, a₂, idx₂, wh₂, bit₂⟩, _⟩ heq
        injection heq with hv h1
        injection h1 with ha h2
        injection h2 with hidx h3
        injection h3 with hwh hbit
        have hidx' : idx₁ = idx₂ := Fin.ext (by injection hidx)
        subst hv; subst ha; subst hidx'; subst hwh; subst hbit; rfl }
  -- Injection 2: UsedBit ↪ TrialAddr n σ k_lay B
  let ι₂ : UsedBit ↪ TrialAddr n σ k_lay B :=
    { toFun := fun ⟨⟨v, a, idx, wh, bit⟩, _⟩ =>
        let entry := curWords[idx]
        if wh then TrialAddr.post ⟨ℓ, hℓ⟩ v (Fin.snoc entry.2 a) bit
        else TrialAddr.edge ⟨ℓ, hℓ⟩ v entry.1 a entry.2 bit
      inj' := by
        rintro ⟨⟨v₁, a₁, idx₁, wh₁, bit₁⟩, ha₁⟩ ⟨⟨v₂, a₂, idx₂, wh₂, bit₂⟩, ha₂⟩ heq
        cases wh₁ <;> cases wh₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
        · injection heq with _ hv hu ha hw hbit
          subst hv; subst ha; subst hbit
          have hentry : curWords[idx₁] = curWords[idx₂] := Prod.ext hu hw
          have hidx : idx₁ = idx₂ := Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hentry)
          subst hidx; rfl
        · cases heq
        · cases heq
        · injection heq with _ hv hsnoc hbit
          subst hv; subst hbit
          have ha : a₁ = a₂ := by
            have := congrFun hsnoc (Fin.last ℓ); simpa [Fin.snoc_last] using this
          subst ha
          have hw : (curWords[idx₁]).2 = (curWords[idx₂]).2 := by
            funext i; have := congrFun hsnoc i.castSucc; simpa [Fin.snoc_castSucc] using this
          have hlang₁ := hLang _ _ (List.getElem_mem idx₁.2)
          have hlang₂ := hLang _ _ (List.getElem_mem idx₂.2)
          have hcp₁ : canonPred A p ℓ v₁ (Fin.snoc (curWords[idx₁]).2 a₁) = (curWords[idx₁]).1 :=
            (isCanonMask_wordMask A hlang₁ ha₁.2.1).mp ha₁.2.2
          have hcp₂ : canonPred A p ℓ v₁ (Fin.snoc (curWords[idx₂]).2 a₁) = (curWords[idx₂]).1 :=
            (isCanonMask_wordMask A hlang₂ ha₂.2.1).mp ha₂.2.2
          have hu : (curWords[idx₁]).1 = (curWords[idx₂]).1 := by rw [← hcp₁, ← hcp₂, hw]
          have hentry : curWords[idx₁] = curWords[idx₂] := Prod.ext hu hw
          have hidx : idx₁ = idx₂ := Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hentry)
          subst hidx; rfl }
  -- Common deterministic function `G : (UsedBit → Bool) → ℝ`
  let G : (UsedBit → Bool) → ℝ := fun u =>
    if aborted then F (true, totalS, [], fun _ => 0)
    else
      let allC : List (Fin n × Fin σ × Fin curWords.length) :=
        (List.finRange n).flatMap fun v =>
          (List.finRange σ).flatMap fun a =>
            (List.finRange curWords.length).map fun idx => (v, a, idx)
      let pE := allC.filter fun ⟨v, a, idx⟩ =>
        if h : ActiveEdge (v, a, idx) then
          bitsPass (fun bit => u ⟨(v, a, idx, false, bit), h⟩)
            (predMaxExpComp A p e ℓ v - e ℓ (curWords[idx]).1)
        else false
      if isLast then
        F (false, totalS, [], fun v => (pE.filter fun z => decide (z.1 = v)).length)
      else
        let pP := pE.filter fun ⟨v, a, idx⟩ =>
          if h : ActiveEdge (v, a, idx) then
            bitsPass (fun bit => u ⟨(v, a, idx, true, bit), h⟩)
              (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
          else false
        if θ ≤ totalS + pP.length then F (true, θ, [], fun _ => 0)
        else F (false, totalS + pP.length,
          pP.map fun ⟨v, a, idx⟩ => (v, stepMask A (wordMask A p (curWords[idx]).2) a),
          fun _ => 0)
  refine uExp_eq_of_inj_factor ι₁ ι₂ _ _ G ?_ ?_
  · intro layerBits
    by_cases hab : aborted = true
    · simp [concreteLayerStep, G, hab]
    · have habf : aborted = false := Bool.eq_false_iff.mpr hab
      simp only [concreteLayerStep, G, habf, Bool.false_eq_true, ↓reduceIte]
      have hlen_m : curMasks.length = curWords.length := List.length_map _
      let reidx : Fin n × Fin σ × Fin curMasks.length → Fin n × Fin σ × Fin curWords.length :=
        fun ⟨v, a, idx⟩ => (v, a, ⟨idx.1, hlen_m ▸ idx.2⟩)
      have hall_map : ((List.finRange n).flatMap fun v =>
          (List.finRange σ).flatMap fun a =>
            (List.finRange curMasks.length).map fun idx => (v, a, idx)).map reidx =
          (List.finRange n).flatMap fun v =>
            (List.finRange σ).flatMap fun a =>
              (List.finRange curWords.length).map fun idx => (v, a, idx) := by
        simp only [List.map_flatMap, List.map_map]
        refine List.flatMap_congr fun v _ => List.flatMap_congr fun a _ => ?_
        refine List.ext_getElem (by simp [hlen_m]) fun k hk1 hk2 => ?_
        simp [reidx]
      let peM := ((List.finRange n).flatMap fun v =>
          (List.finRange σ).flatMap fun a =>
            (List.finRange curMasks.length).map fun idx => (v, a, idx)).filter fun ⟨v, a, idx⟩ =>
              (reachMask A p (ℓ + 1)).testBit v.1 &&
              A.transition (curMasks[idx]).1 a v &&
              isCanonMask A (curMasks[idx]).2 a v (curMasks[idx]).1 &&
              if h : idx.1 < θ then
                bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, false, bit))
                  (predMaxExpComp A p e ℓ v - e ℓ (curMasks[idx]).1)
              else false
      let peW := ((List.finRange n).flatMap fun v =>
            (List.finRange σ).flatMap fun a =>
              (List.finRange curWords.length).map fun idx => (v, a, idx)).filter fun ⟨v, a, idx⟩ =>
                if h : ActiveEdge (v, a, idx) then
                  bitsPass (fun bit => (layerBits ∘ ι₁) ⟨(v, a, idx, false, bit), h⟩)
                    (predMaxExpComp A p e ℓ v - e ℓ (curWords[idx]).1)
                else false
      have hpE_eq : peM.map reidx = peW := by
        dsimp only [peM, peW]
        rw [← hall_map, List.filter_map]
        congr 1
        refine List.filter_congr fun ⟨v, a, idx⟩ _ => ?_
        have hget : curMasks[idx] = ((curWords[idx.1]'(hlen_m ▸ idx.2)).1,
            wordMask A p (curWords[idx.1]'(hlen_m ▸ idx.2)).2) := by
          simp [curMasks]
        have hlt : idx.1 < θ := lt_trans (hlen_m ▸ idx.2) hLen
        dsimp only [Function.comp_apply, reidx]
        rw [hget, dif_pos hlt]
        by_cases hae : ActiveEdge (v, a, ⟨idx.1, hlen_m ▸ idx.2⟩)
        · rw [dif_pos hae]
          obtain ⟨h1, h2, h3⟩ := hae
          dsimp only [Fin.getElem_fin] at h1 h2 h3
          conv_lhs => dsimp only [Fin.getElem_fin]; rw [h1, h2, h3]
          simp only [Bool.true_and]
          rfl
        · rw [dif_neg hae]
          by_cases h1 : (reachMask A p (ℓ + 1)).testBit v.1 = true
          · by_cases h2 : A.transition (curWords[idx.1]'(hlen_m ▸ idx.2)).1 a v = true
            · by_cases h3 : isCanonMask A (wordMask A p (curWords[idx.1]'(hlen_m ▸ idx.2)).2) a v
                  (curWords[idx.1]'(hlen_m ▸ idx.2)).1 = true
              · exact absurd ⟨h1, h2, h3⟩ hae
              · rw [h1, h2, Bool.eq_false_iff.mpr h3]; rfl
            · rw [h1, Bool.eq_false_iff.mpr h2]; rfl
          · rw [Bool.eq_false_iff.mpr h1]; rfl
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let ppM := peM.filter fun ⟨v, a, idx⟩ =>
          if h : idx.1 < θ then
            bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, true, bit))
              (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
          else false
        let ppW := peW.filter fun ⟨v, a, idx⟩ =>
          if h : ActiveEdge (v, a, idx) then
            bitsPass (fun bit => (layerBits ∘ ι₁) ⟨(v, a, idx, true, bit), h⟩)
              (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
          else false
        have hpP_eq : ppM.map reidx = ppW := by
          dsimp only [ppM, ppW]
          rw [← hpE_eq, List.filter_map]
          congr 1
          refine List.filter_congr fun ⟨v, a, idx⟩ hmem => ?_
          have hmem' : reidx (v, a, idx) ∈ peW := hpE_eq ▸ List.mem_map_of_mem hmem
          have hfilt := (List.mem_filter.mp hmem').2
          have hae : ActiveEdge (reidx (v, a, idx)) := by
            by_contra hno; simp [hno] at hfilt
          have hlt : idx.1 < θ := lt_trans (hlen_m ▸ idx.2) hLen
          dsimp only [Function.comp_apply, reidx] at hae ⊢
          rw [dif_pos hlt, dif_pos hae]
          rfl
        have hlen_pp : ppM.length = ppW.length :=
          (List.length_map (f := reidx)).symm.trans (congrArg List.length hpP_eq)
        change F (if θ ≤ totalS + ppM.length then (true, θ, [], fun _ => 0)
            else (false, totalS + ppM.length, ppM.map fun ⟨v, a, idx⟩ => (v, stepMask A (curMasks[idx]).2 a), fun _ => 0)) =
          if θ ≤ totalS + ppW.length then F (true, θ, [], fun _ => 0)
          else F (false, totalS + ppW.length, ppW.map fun ⟨v, a, idx⟩ => (v, stepMask A (wordMask A p (curWords[idx]).2) a), fun _ => 0)
        rw [hlen_pp]
        split_ifs with hcap
        · rfl
        · congr 1; congr 1; congr 1; congr 1
          rw [← hpP_eq, List.map_map]
          refine List.map_congr_left fun ⟨v, a, idx⟩ _ => ?_
          simp [reidx, curMasks]
      · simp only [↓reduceIte]
        change F (false, totalS, [], fun v => (peM.filter fun z => decide (z.1 = v)).length) =
          F (false, totalS, [], fun v => (peW.filter fun z => decide (z.1 = v)).length)
        congr 1; congr 1; congr 1; congr 1; funext v
        have hf_eq : (peW.filter fun z => decide (z.1 = v)) =
            (peM.filter fun z => decide (z.1 = v)).map reidx := by
          rw [← hpE_eq, List.filter_map]; rfl
        exact (List.length_map (f := reidx)).symm.trans
          (congrArg List.length hf_eq.symm)
  · intro ω
    by_cases hab : aborted = true
    · simp [idealLayerStep, G, hab]
    · have habf : aborted = false := Bool.eq_false_iff.mpr hab
      simp only [idealLayerStep, G, habf, Bool.false_eq_true, ↓reduceIte]
      let peI := ((List.finRange n).flatMap fun v =>
          (List.finRange σ).flatMap fun a =>
            (List.finRange curWords.length).map fun idx => (v, a, idx)).filter fun ⟨v, a, idx⟩ =>
              (reachMask A p (ℓ + 1)).testBit v.1 &&
              A.transition (curWords[idx]).1 a v &&
              isCanonMask A (wordMask A p (curWords[idx]).2) a v (curWords[idx]).1 &&
              bitsPass (fun bit => ω (TrialAddr.edge ⟨ℓ, hℓ⟩ v (curWords[idx]).1 a (curWords[idx]).2 bit))
                (predMaxExpComp A p e ℓ v - e ℓ (curWords[idx]).1)
      let peW := ((List.finRange n).flatMap fun v =>
            (List.finRange σ).flatMap fun a =>
              (List.finRange curWords.length).map fun idx => (v, a, idx)).filter fun ⟨v, a, idx⟩ =>
                if h : ActiveEdge (v, a, idx) then
                  bitsPass (fun bit => (ω ∘ ι₂) ⟨(v, a, idx, false, bit), h⟩)
                    (predMaxExpComp A p e ℓ v - e ℓ (curWords[idx]).1)
                else false
      have hpE_eq : peI = peW := by
        dsimp only [peI, peW]
        refine List.filter_congr fun ⟨v, a, idx⟩ _ => ?_
        by_cases hae : ActiveEdge (v, a, idx)
        · rw [dif_pos hae]
          obtain ⟨h1, h2, h3⟩ := hae
          dsimp only [Fin.getElem_fin] at h1 h2 h3
          conv_lhs => dsimp only [Fin.getElem_fin]; rw [h1, h2, h3]
          simp only [Bool.true_and]
          rfl
        · rw [dif_neg hae]
          by_cases h1 : (reachMask A p (ℓ + 1)).testBit v.1 = true
          · by_cases h2 : A.transition (curWords[idx]).1 a v = true
            · by_cases h3 : isCanonMask A (wordMask A p (curWords[idx]).2) a v (curWords[idx]).1 = true
              · exact absurd ⟨h1, h2, h3⟩ hae
              · rw [h1, h2, Bool.eq_false_iff.mpr h3]; rfl
            · rw [h1, Bool.eq_false_iff.mpr h2]; rfl
          · rw [Bool.eq_false_iff.mpr h1]; rfl
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let ppI := peI.filter fun ⟨v, a, idx⟩ =>
          bitsPass (fun bit => ω (TrialAddr.post ⟨ℓ, hℓ⟩ v (Fin.snoc (curWords[idx]).2 a) bit))
            (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
        let ppW := peW.filter fun ⟨v, a, idx⟩ =>
          if h : ActiveEdge (v, a, idx) then
            bitsPass (fun bit => (ω ∘ ι₂) ⟨(v, a, idx, true, bit), h⟩)
              (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
          else false
        have hpP_eq : ppI = ppW := by
          dsimp only [ppI, ppW]
          rw [hpE_eq]
          refine List.filter_congr fun ⟨v, a, idx⟩ hmem => ?_
          have hfilt := (List.mem_filter.mp hmem).2
          have hae : ActiveEdge (v, a, idx) := by
            by_contra hno; simp [hno] at hfilt
          rw [dif_pos hae]
          rfl
        change (let res := if θ ≤ totalS + ppI.length then (true, θ, [], fun _ => 0)
            else (false, totalS + ppI.length, ppI.map fun ⟨v, a, idx⟩ => (v, Fin.snoc (curWords[idx]).2 a), fun _ => 0)
          F (res.1, res.2.1, res.2.2.1.map fun z => (z.1, wordMask A p z.2), res.2.2.2)) =
          if θ ≤ totalS + ppW.length then F (true, θ, [], fun _ => 0)
          else F (false, totalS + ppW.length, ppW.map fun ⟨v, a, idx⟩ => (v, stepMask A (wordMask A p (curWords[idx]).2) a), fun _ => 0)
        rw [hpP_eq]
        split_ifs with hcap
        · simp
        · simp only [List.map_map]
          congr 1; congr 1; congr 1; congr 1
          refine List.map_congr_left fun ⟨v, a, idx⟩ _ => ?_
          simp [stepMask_wordMask]
      · simp only [↓reduceIte, List.map_nil]
        change F (false, totalS, [], fun v => (peI.filter fun z => decide (z.1 = v)).length) =
          F (false, totalS, [], fun v => (peW.filter fun z => decide (z.1 = v)).length)
        rw [hpE_eq]

/-- **Full Single-Trial Distributional Equivalence**:
For ANY function `F : Bool × (Fin n → ℕ) → ℝ`, the expectation of `F (concreteTrial ... t)`
over a uniform tape `t : Fin R_trial → Bool` equals the expectation of `F` on `idealTrialAux ... ω`
over the ideal product space `TrialAddr → Bool`! -/
theorem uExp_concreteTrial_eq_ideal {k_lay : ℕ} (m : ℕ) (hk : 1 ≤ k_lay) (hkm : k_lay ≤ m)
    (hn : 1 ≤ A.stateCount) (e : ℕ → Fin A.stateCount → ℕ)
    (F : Bool × (Fin A.stateCount → ℕ) → ℝ) :
    uExp (fun t : Fin (paramTrialBits A.stateCount A.alphabetSize m) → Bool =>
      F (concreteTrial A p m e k_lay t)) =
    uExp (fun ω : TrialAddr A.stateCount A.alphabetSize k_lay (paramB A.alphabetSize m) → Bool =>
      let res := idealTrialAux A p m e ω k_lay le_rfl
      F (res.1, res.2.2.2)) := by
  classical
  -- Prove by induction on `step ≤ k_lay` that the entire state tuple has equal `uExp`
  -- when viewing layers `0 .. step - 1` vs `step .. k_lay - 1`!
  let n := A.stateCount
  let σ := A.alphabetSize
  let LB := paramLayerBits n σ m
  let B := paramB σ m
  have hmain : ∀ (step : ℕ) (hstep : step ≤ k_lay)
      (G : Bool × ℕ × List (Fin n × ℕ) × (Fin n → ℕ) → ℝ),
      uExp (fun t : Fin (m * LB) → Bool =>
        let r := concreteTrialAux A p m e k_lay t step
        G r) =
      uExp (fun ω : TrialAddr n σ k_lay B → Bool =>
        let r := idealTrialAux A p m e ω step hstep
        G (r.1, r.2.1, r.2.2.1.map fun z => (z.1, wordMask A p z.2), r.2.2.2)) := by
    intro step
    induction step with
    | zero =>
      intro _ G
      simp only [concreteTrialAux, idealTrialAux, List.map_cons, List.map_nil, wordMask_zero, uExp_const]
    | succ ℓ ih =>
      intro hstep G
      have hℓm : ℓ < m := Nat.lt_of_lt_of_le hstep hkm
      -- Split `t : Fin (m * LB) → Bool` into remaining slices (left) and `slice ℓ` (right)!
      let eSplit : ({i : Fin m // i.1 ≠ ℓ} × Fin LB) ⊕ Fin LB ≃ Fin (m * LB) :=
        { toFun := Sum.elim
            (fun z => ⟨z.1.1.1 * LB + z.2.1, by have := z.1.1.2; have := z.2.2; nlinarith⟩)
            (fun j => ⟨ℓ * LB + j.1, by have := j.2; nlinarith⟩)
          invFun := fun idx =>
            have hLBpos : 0 < LB := by
              by_contra h0
              have hLB0 : LB = 0 := by omega
              have h2 : idx.1 < m * LB := idx.2
              have h3 : m * LB = 0 := by rw [hLB0, mul_zero]
              omega
            let i := idx.1 / LB
            let j := idx.1 % LB
            have hi : i < m := (Nat.div_lt_iff_lt_mul hLBpos).mpr (by simpa [Nat.mul_comm] using idx.2)
            have hj : j < LB := Nat.mod_lt _ hLBpos
            if h : i = ℓ then Sum.inr ⟨j, hj⟩ else Sum.inl (⟨⟨i, hi⟩, h⟩, ⟨j, hj⟩)
          left_inv := by
            rintro (⟨⟨⟨i, hi⟩, hne⟩, ⟨j, hj⟩⟩ | ⟨j, hj⟩)
            · have hLBpos : 0 < LB := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
              have hdiv : (i * LB + j) / LB = i := by
                rw [Nat.mul_comm, Nat.mul_add_div hLBpos, Nat.div_eq_of_lt hj, add_zero]
              have hmod : (i * LB + j) % LB = j := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              simp [hdiv, hmod, hne]
            · have hLBpos : 0 < LB := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
              have hdiv : (ℓ * LB + j) / LB = ℓ := by
                rw [Nat.mul_comm, Nat.mul_add_div hLBpos, Nat.div_eq_of_lt hj, add_zero]
              have hmod : (ℓ * LB + j) % LB = j := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              simp [hdiv, hmod]
          right_inv := by
            intro ⟨idx, hidx⟩
            have hLBpos : 0 < LB := by
              by_contra h0
              have hLB0 : LB = 0 := by omega
              rw [hLB0, mul_zero] at hidx
              omega
            by_cases h : idx / LB = ℓ
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp only; rw [← h, Nat.mul_comm, Nat.div_add_mod]
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod] }
      -- Also split `TrialAddr n σ k_lay B` into `belowLayer (2 * ℓ)` and complement!
      let Sprev := belowLayer n σ k_lay B (2 * ℓ)
      let eIdeal : {a // a ∈ Sprev} ⊕ {a // a ∉ Sprev} ≃ TrialAddr n σ k_lay B :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun a => if h : a ∈ Sprev then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
          left_inv := by rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> simp [ha]
          right_inv := by intro a; by_cases h : a ∈ Sprev <;> simp [h] }
      -- Define helper: concreteTrialAux ... ℓ only depends on slices < ℓ (hence `≠ ℓ`)!
      have hconc_indep : ∀ (step' : ℕ) (hstep' : step' ≤ ℓ)
          (t₁ t₂ : Fin (m * LB) → Bool),
          (∀ j : Fin m, j.1 < step' → sliceTape m LB t₁ j = sliceTape m LB t₂ j) →
          concreteTrialAux A p m e k_lay t₁ step' = concreteTrialAux A p m e k_lay t₂ step' := by
        intro step'
        induction step' with
        | zero => intro _ _ _ _; rfl
        | succ s ihs =>
          intro hs t₁ t₂ heq
          simp only [concreteTrialAux]
          rw [ihs (Nat.le_of_succ_le hs) t₁ t₂ (fun j hj => heq j (Nat.lt_succ_of_lt hj))]
          split_ifs with hsm
          · rw [heq ⟨s, hsm⟩ (Nat.lt_succ_self s)]
          · rfl
      -- Ideal trial up to ℓ only depends on `Sprev` (`addrLayer < 2 * ℓ`)!
      have hideal_indep : ∀ (step' : ℕ) (hstep' : step' ≤ ℓ)
          (ω₁ ω₂ : TrialAddr n σ k_lay B → Bool),
          (∀ a ∈ belowLayer n σ k_lay B (2 * step'), ω₁ a = ω₂ a) →
          idealTrialAux A p m e ω₁ step' (le_trans hstep' (Nat.le_of_succ_le hstep)) =
          idealTrialAux A p m e ω₂ step' (le_trans hstep' (Nat.le_of_succ_le hstep)) := by
        intro step'
        induction step' with
        | zero => intro _ _ _ _; rfl
        | succ s ihs =>
          intro hs ω₁ ω₂ heq
          simp only [idealTrialAux]
          have hsub : ∀ a ∈ belowLayer n σ k_lay B (2 * s), ω₁ a = ω₂ a := fun a ha =>
            heq a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp ha).2; omega⟩)
          rw [ihs (Nat.le_of_succ_le hs) ω₁ ω₂ hsub]
          unfold idealLayerStep
          have hedge_eq : ∀ (v u : Fin n) (a : Fin σ) (w : Fin s → Fin σ) (bit : Fin B),
              ω₁ (TrialAddr.edge ⟨s, by omega⟩ v u a w bit) =
              ω₂ (TrialAddr.edge ⟨s, by omega⟩ v u a w bit) :=
            fun v u a w bit => heq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [addrLayer]⟩)
          have hpost_eq : ∀ (v : Fin n) (w : Fin (s + 1) → Fin σ) (bit : Fin B),
              ω₁ (TrialAddr.post ⟨s, by omega⟩ v w bit) =
              ω₂ (TrialAddr.post ⟨s, by omega⟩ v w bit) :=
            fun v w bit => heq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [addrLayer]; omega⟩)
          simp only [hedge_eq, hpost_eq]
      -- Step 1: On the LHS, average over `slice ℓ` first, keeping the rest fixed!
      let G_prev : Bool × ℕ × List (Fin n × ℕ) × (Fin n → ℕ) → ℝ := fun prev =>
        uExp (fun flat : Fin LB → Bool =>
          let layerBits := flat ∘ layerBitEquiv n σ (paramTheta n m) B
          G (concreteLayerStep A p m e ℓ (decide (ℓ + 1 = k_lay)) layerBits prev.1 prev.2.1 prev.2.2.1))
      have hLHS : uExp (fun t : Fin (m * LB) → Bool => G (concreteTrialAux A p m e k_lay t (ℓ + 1))) =
          uExp (fun t : Fin (m * LB) → Bool => G_prev (concreteTrialAux A p m e k_lay t ℓ)) := by
        rw [← uExp_equiv eSplit, uExp_sum_type,
            ← uExp_equiv eSplit (fun t => G_prev (concreteTrialAux A p m e k_lay t ℓ)), uExp_sum_type]
        congr 1; funext rest
        -- For fixed `rest`, `concreteTrialAux ... ℓ` does not depend on `flat`!
        let t0 : Fin (m * LB) → Bool := (Sum.elim rest (fun _ => false)) ∘ eSplit.symm
        have hprev_eq : ∀ flat : Fin LB → Bool,
            concreteTrialAux A p m e k_lay (Sum.elim rest flat ∘ eSplit.symm) ℓ =
            concreteTrialAux A p m e k_lay t0 ℓ := fun flat => by
          apply hconc_indep ℓ le_rfl
          intro j hj
          funext b
          have hne : j.1 ≠ ℓ := by omega
          have hev : ∀ hlt, eSplit.symm ⟨j.1 * LB + b.1, hlt⟩ = Sum.inl (⟨j, hne⟩, b) := fun hlt => by
            apply eSplit.injective
            rw [Equiv.apply_symm_apply]
            rfl
          change Sum.elim rest flat (eSplit.symm ⟨j.1 * LB + b.1, _⟩) =
            Sum.elim rest (fun _ => false) (eSplit.symm ⟨j.1 * LB + b.1, _⟩)
          rw [hev]
          rfl
        have hslice_eq : ∀ flat : Fin LB → Bool,
            sliceTape m (paramLayerBits A.stateCount A.alphabetSize m)
              (Sum.elim rest flat ∘ eSplit.symm) ⟨ℓ, hℓm⟩ = flat := fun flat => by
          funext b
          have hLBpos : 0 < LB := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
          have hdiv : (ℓ * LB + b.1) / LB = ℓ := by
            rw [Nat.mul_comm, Nat.mul_add_div hLBpos, Nat.div_eq_of_lt b.2, add_zero]
          have hmod : (ℓ * LB + b.1) % LB = b.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
          simp only [sliceTape, Function.comp_apply, eSplit, Equiv.coe_fn_symm_mk]
          change (Sum.elim rest flat (if h : (ℓ * LB + b.1) / LB = ℓ then
            Sum.inr ⟨(ℓ * LB + b.1) % LB, _⟩ else Sum.inl _)) = flat b
          simp only [hdiv, ↓reduceDIte, Sum.elim_inr]
          exact congrArg flat (Fin.ext hmod)
        have h1 : ∀ flat : Fin LB → Bool,
            G (concreteTrialAux A p m e k_lay (Sum.elim rest flat ∘ eSplit.symm) (ℓ + 1)) =
            G (concreteLayerStep A p m e ℓ (decide (ℓ + 1 = k_lay))
              (flat ∘ layerBitEquiv n σ (paramTheta n m) B)
              (concreteTrialAux A p m e k_lay t0 ℓ).1
              (concreteTrialAux A p m e k_lay t0 ℓ).2.1
              (concreteTrialAux A p m e k_lay t0 ℓ).2.2.1) := fun flat => by
          simp only [concreteTrialAux, hℓm, ↓reduceDIte]
          rw [hprev_eq flat]
          congr 1; congr 1
          exact congrArg (· ∘ layerBitEquiv n σ (paramTheta n m) B) (hslice_eq flat)
        calc uExp (fun flat : Fin LB → Bool =>
                G (concreteTrialAux A p m e k_lay (Sum.elim rest flat ∘ eSplit.symm) (ℓ + 1)))
            = uExp (fun flat : Fin LB → Bool =>
                G (concreteLayerStep A p m e ℓ (decide (ℓ + 1 = k_lay))
                  (flat ∘ layerBitEquiv n σ (paramTheta n m) B)
                  (concreteTrialAux A p m e k_lay t0 ℓ).1
                  (concreteTrialAux A p m e k_lay t0 ℓ).2.1
                  (concreteTrialAux A p m e k_lay t0 ℓ).2.2.1)) := by
                congr 1; funext flat; exact h1 flat
          _ = G_prev (concreteTrialAux A p m e k_lay t0 ℓ) := rfl
          _ = uExp (fun _ : Fin LB → Bool => G_prev (concreteTrialAux A p m e k_lay t0 ℓ)) :=
                (uExp_const _).symm
          _ = uExp (fun flat : Fin LB → Bool =>
                G_prev (concreteTrialAux A p m e k_lay (Sum.elim rest flat ∘ eSplit.symm) ℓ)) := by
                congr 1; funext flat; rw [hprev_eq flat]
      -- Step 2: Apply IH to `G_prev`!
      rw [hLHS, ih (Nat.le_of_succ_le hstep) G_prev]
      -- Step 3: On the RHS, split `ω` into `Sprev` and complement, and apply `uExp_layerStep_eq`!
      rw [← uExp_equiv eIdeal, uExp_sum_type,
          ← uExp_equiv eIdeal (fun ω => let r := idealTrialAux A p m e ω (ℓ + 1) hstep;
            G (r.1, r.2.1, r.2.2.1.map fun z => (z.1, wordMask A p z.2), r.2.2.2)),
          uExp_sum_type]
      congr 1; funext x
      let ω0 : TrialAddr n σ k_lay B → Bool := Sum.elim x (fun _ => false) ∘ eIdeal.symm
      have hprev_ideal : ∀ y : {a // a ∉ Sprev} → Bool,
          idealTrialAux A p m e (Sum.elim x y ∘ eIdeal.symm) ℓ (Nat.le_of_succ_le hstep) =
          idealTrialAux A p m e ω0 ℓ (Nat.le_of_succ_le hstep) := fun y => by
        apply hideal_indep ℓ le_rfl
        intro a ha
        simp [ω0, eIdeal, Sprev, ha]
      have hspec0 := (idealTrialAux_spec A p m hk hkm hn e ω0 ℓ (Nat.le_of_succ_le hstep)).1 (by omega)
      generalize hprevI : idealTrialAux A p m e ω0 ℓ (Nat.le_of_succ_le hstep) = prevI at hprev_ideal hspec0
      have hLconst : (fun y : {a // a ∉ Sprev} → Bool =>
          let r := idealTrialAux A p m e (Sum.elim x y ∘ eIdeal.symm) ℓ (Nat.le_of_succ_le hstep)
          G_prev (r.1, r.2.1, r.2.2.1.map fun z => (z.1, wordMask A p z.2), r.2.2.2)) =
          (fun _ => G_prev (prevI.1, prevI.2.1, prevI.2.2.1.map fun z => (z.1, wordMask A p z.2), prevI.2.2.2)) := by
        funext y; dsimp only; rw [hprev_ideal y]
      rw [hLconst, uExp_const]
      -- Now show `G_prev (mapped prevI) = uExp_y [G (mapped (idealLayerStep ... (Sum.elim x y ∘ eIdeal.symm) prevI))]`!
      by_cases hab : prevI.1 = true
      · simp only [G_prev, idealTrialAux, concreteLayerStep, idealLayerStep, hprev_ideal, hab,
          ↓reduceIte, List.map_nil, uExp_const]
      · have habf : prevI.1 = false := Bool.eq_false_iff.mpr hab
        obtain ⟨htot_eq, hlt_tot, hMatch⟩ := hspec0.2 habf
        have hLen : prevI.2.2.1.length < paramTheta n m := by
          have hcard : prevI.2.2.1.length = ∑ v : Fin n, idealSCard A p e ω0 ℓ (Nat.le_of_succ_le hstep) v := by
            rw [← List.toFinset_card_of_nodup hMatch.1]
            have hfin : prevI.2.2.1.toFinset =
                Finset.univ.biUnion fun v : Fin n =>
                  ((lang A p ℓ v).filter fun w => inS A p e ω0 ℓ (Nat.le_of_succ_le hstep) v w).image (fun w => (v, w)) := by
              ext ⟨v, w⟩
              simp only [List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, hMatch.2]
              constructor
              · intro h; exact ⟨v, w, h, rfl, rfl⟩
              · rintro ⟨v', w', h, rfl, rfl⟩; exact h
            rw [hfin, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.card_image_of_injective _ fun _ _ h => by injection h]; rfl
            · intro v₁ _ v₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
              obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
              exact hne (congrArg Prod.fst heq).symm
          have hle_sum : ∑ v : Fin n, idealSCard A p e ω0 ℓ (Nat.le_of_succ_le hstep) v ≤ prevI.2.1 := by
            let g : Fin (ℓ + 1) → ℕ := fun j =>
              ∑ v : Fin n, idealSCard A p e ω0 j.1 (by omega) v
            have hglast : g (Fin.last ℓ) = ∑ v : Fin n, idealSCard A p e ω0 ℓ (Nat.le_of_succ_le hstep) v := rfl
            rw [← hglast, htot_eq]
            exact Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last ℓ))
          dsimp only [n] at hcard hle_sum ⊢
          omega
        have hLang : ∀ u w, (u, w) ∈ prevI.2.2.1 → w ∈ lang A p ℓ u := fun u w hm =>
          ((hMatch.2 u w).mp hm).1
        -- Use `uExp_layerStep_eq`!
        have hstep_eq := uExp_layerStep_eq A p m e ℓ hstep (decide (ℓ + 1 = k_lay))
          prevI.1 prevI.2.1 prevI.2.2.1 hMatch.1 hLen hLang G
        dsimp only [G_prev] at hstep_eq ⊢
        rw [hstep_eq]
        -- Finally show `uExp_ω [idealLayerStep ω prevI]` = `uExp_y [idealLayerStep (Sum.elim x y ∘ eIdeal.symm) prevI]`
        -- because `idealLayerStep` at layer `ℓ` ONLY reads addresses outside `Sprev` (`addrLayer ≥ 2 * ℓ`)!
        rw [← uExp_equiv eIdeal, uExp_sum_type]
        have hindep_x : ∀ (x' : {a // a ∈ Sprev} → Bool) (y : {a // a ∉ Sprev} → Bool),
            idealLayerStep A p m e ℓ hstep (decide (ℓ + 1 = k_lay))
              (Sum.elim x' y ∘ eIdeal.symm) prevI.1 prevI.2.1 prevI.2.2.1 =
            idealLayerStep A p m e ℓ hstep (decide (ℓ + 1 = k_lay))
              (Sum.elim x y ∘ eIdeal.symm) prevI.1 prevI.2.1 prevI.2.2.1 := by
          intro x' y
          unfold idealLayerStep
          have hedge : ∀ v u a w bit,
              (Sum.elim x' y ∘ eIdeal.symm) (TrialAddr.edge ⟨ℓ, hstep⟩ v u a w bit) =
              (Sum.elim x y ∘ eIdeal.symm) (TrialAddr.edge ⟨ℓ, hstep⟩ v u a w bit) := fun v u a w bit => by
            have hnot : TrialAddr.edge ⟨ℓ, hstep⟩ v u a w bit ∉ Sprev := by
              simp only [Sprev, belowLayer, Finset.mem_filter, Finset.mem_univ, true_and]
              change ¬ (2 * ℓ < 2 * ℓ)
              omega
            simp [eIdeal, hnot]
          have hpost : ∀ v w bit,
              (Sum.elim x' y ∘ eIdeal.symm) (TrialAddr.post ⟨ℓ, hstep⟩ v w bit) =
              (Sum.elim x y ∘ eIdeal.symm) (TrialAddr.post ⟨ℓ, hstep⟩ v w bit) := fun v w bit => by
            have hnot : TrialAddr.post ⟨ℓ, hstep⟩ v w bit ∉ Sprev := by
              simp only [Sprev, belowLayer, Finset.mem_filter, Finset.mem_univ, true_and]
              change ¬ (2 * ℓ + 1 < 2 * ℓ)
              omega
            simp [eIdeal, hnot]
          simp only [hedge, hpost]
        have hconst_x : ∀ x' : {a // a ∈ Sprev} → Bool,
            uExp (fun y : {a // a ∉ Sprev} → Bool =>
              let res := idealLayerStep A p m e ℓ hstep (decide (ℓ + 1 = k_lay))
                (Sum.elim x' y ∘ eIdeal.symm) prevI.1 prevI.2.1 prevI.2.2.1
              G (res.1, res.2.1, res.2.2.1.map fun z => (z.1, wordMask A p z.2), res.2.2.2)) =
            uExp (fun y : {a // a ∉ Sprev} → Bool =>
              let res := idealTrialAux A p m e (Sum.elim x y ∘ eIdeal.symm) (ℓ + 1) hstep
              G (res.1, res.2.1, res.2.2.1.map fun z => (z.1, wordMask A p z.2), res.2.2.2)) := fun x' => by
          congr 1; funext y
          simp only [idealTrialAux, hprev_ideal y, hindep_x x' y]
        simp_rw [hconst_x, uExp_const]
  exact hmain k_lay le_rfl (fun r => F (r.1, r.2.2.2))

end ConcreteTrial

/-! ### Multi-Layer Core Run, Outer Median, All-Pairs Max, and Full Correctness Proof -/

section CoreAndFull

variable (A : InputNFA)

private lemma batch_idx_lt {ns nt : ℕ} (j : Fin nt) (r : Fin ns) :
    j.1 * ns + r.1 < ns * nt := by
  have h1 : (j.1 + 1) * ns ≤ nt * ns := Nat.mul_le_mul_right ns j.2
  have h2 : j.1 * ns + ns = (j.1 + 1) * ns := by ring
  have h3 : nt * ns = ns * nt := Nat.mul_comm nt ns
  omega

/-- Update exponents at layer `k_lay` (`1 ≤ k_lay ≤ m`) from `γ` fresh concrete trials. -/
def layerUpdate (p : Fin A.stateCount) (m : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (k_lay : ℕ)
    (tLayer : Fin (paramGamma A.stateCount m * paramTrialBits A.stateCount A.alphabetSize m) → Bool) :
    Bool × (ℕ → Fin A.stateCount → ℕ) :=
  let n := A.stateCount
  let σ := A.alphabetSize
  let ns := paramNs m
  let nt := paramNt n m
  let γ := paramGamma n m
  let Rtr := paramTrialBits n σ m
  let B := paramB σ m
  let trialRes : Fin γ → Bool × (Fin n → ℕ) := fun r =>
    concreteTrial A p m e k_lay (sliceTape γ Rtr tLayer r)
  let anyAborted : Bool := decide (∃ r : Fin γ, (trialRes r).1 = true)
  let e_new : ℕ → Fin n → ℕ := fun ℓ v =>
    if ℓ = k_lay then
      if (reachMask A p k_lay).testBit v.1 = true then
        let emax := predMaxExpComp A p e (k_lay - 1) v
        let batchMeans : Fin nt → ℕ := fun j =>
          let sum_j := ∑ r : Fin ns,
            (trialRes ⟨j.1 * ns + r.1, batch_idx_lt j r⟩).2 v
          (2 ^ emax * sum_j) / ns
        let M := finMedian batchMeans
        min B (max emax (Nat.size M))
      else 0
    else e ℓ v
  (anyAborted, e_new)

/-- Core run for one pair `(p, q_tgt)` over layers `1 .. m`. Returns `0` if aborted or unreachable,
otherwise `2 ^ (e m q_tgt + 1)`. -/
def coreRunAux (p : Fin A.stateCount) (m : ℕ)
    (tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool) :
    ℕ → Bool × (ℕ → Fin A.stateCount → ℕ)
  | 0 => (false, fun ℓ _ => if ℓ = 0 then 0 else paramB A.alphabetSize m)
  | k + 1 =>
      let prev := coreRunAux p m tCore k
      if prev.1 then (true, prev.2)
      else if hk : k < m then
        let tLayer := sliceTape m (paramGamma A.stateCount m *
          paramTrialBits A.stateCount A.alphabetSize m) tCore ⟨k, hk⟩
        layerUpdate A p m prev.2 (k + 1) tLayer
      else prev

def coreRun (p q_tgt : Fin A.stateCount) (m : ℕ)
    (tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool) : ℕ :=
  if (reachMask A p m).testBit q_tgt.1 = false then 0
  else
    let res := coreRunAux A p m tCore m
    if res.1 then 0 else 2 ^ (res.2 m q_tgt + 1)

open Classical in
/-- Single-layer success probability: given `ValidExp` up to `m + 1`, `e ℓ v = B` for `ℓ ≥ k_lay`,
and `GoodHist` up to `k_lay`, `layerUpdate` produces `aborted = false`, `ValidExp (m + 1)`,
`e_new ℓ v = B` for `ℓ ≥ k_lay + 1`, and `GoodHist (k_lay + 1)` with failure probability `≤ 1 / (8 * (m + 1))`! -/
lemma layerUpdate_fail_le (p : Fin A.stateCount) (m k_lay : ℕ)
    (hn : 1 ≤ A.stateCount) (hσ : 1 ≤ A.alphabetSize) (hk : 1 ≤ k_lay) (hkm : k_lay ≤ m)
    (e : ℕ → Fin A.stateCount → ℕ)
    (hVfull : ValidExp A p (m + 1) (paramB A.alphabetSize m) e)
    (hFut : ∀ ℓ ≥ k_lay, ∀ v, e ℓ v = paramB A.alphabetSize m)
    (hG : GoodHist A p k_lay e) :
    let n := A.stateCount
    let γ := paramGamma n m
    let Rtr := paramTrialBits n A.alphabetSize m
    uProb (fun tLayer : Fin (γ * Rtr) → Bool =>
      let res := layerUpdate A p m e k_lay tLayer
      res.1 = true ∨ ¬ ValidExp A p (m + 1) (paramB A.alphabetSize m) res.2 ∨
        ¬ (∀ ℓ ≥ k_lay + 1, ∀ v, res.2 ℓ v = paramB A.alphabetSize m) ∨
        ¬ GoodHist A p (k_lay + 1) res.2) ≤ 1 / (8 * ((m : ℝ) + 1)) := by
  let n := A.stateCount
  let σ := A.alphabetSize
  let ns := paramNs m
  let nt := paramNt n m
  let γ := paramGamma n m
  let Rtr := paramTrialBits n σ m
  let B := paramB σ m
  let θ := paramTheta n m
  have hV : ValidExp A p k_lay B e := ⟨hVfull.base, hVfull.cap, fun ℓ hℓ => hVfull.mono ℓ (by omega)⟩
  let trialRes : (Fin (γ * Rtr) → Bool) → Fin γ → Bool × (Fin n → ℕ) := fun tL r =>
    concreteTrial A p m e k_lay (sliceTape γ Rtr tL r)
  -- First, note `ValidExp (m + 1)` and `hFut (k_lay + 1)` ALWAYS hold for `res.2`!
  have hFut_always : ∀ tLayer : Fin (γ * Rtr) → Bool,
      ∀ ℓ ≥ k_lay + 1, ∀ v, (layerUpdate A p m e k_lay tLayer).2 ℓ v = B := fun tLayer ℓ hℓ v => by
    simp only [layerUpdate, show ℓ ≠ k_lay by omega, ↓reduceIte]
    exact hFut ℓ (by omega) v
  have hV_always : ∀ tLayer : Fin (γ * Rtr) → Bool,
      ValidExp A p (m + 1) B (layerUpdate A p m e k_lay tLayer).2 := by
    intro tLayer
    have hcap : ∀ ℓ v, (layerUpdate A p m e k_lay tLayer).2 ℓ v ≤ B := by
      intro ℓ v
      by_cases hℓ : ℓ = k_lay
      · subst hℓ
        simp only [layerUpdate, ↓reduceIte]
        split_ifs
        · exact Nat.min_le_left _ _
        · exact Nat.zero_le _
      · simp only [layerUpdate, hℓ, ↓reduceIte]
        exact hVfull.cap ℓ v
    refine ⟨?_, hcap, ?_⟩
    · simp [layerUpdate, show (0 : ℕ) ≠ k_lay by omega, hVfull.base]
    · intro ℓ hℓ v hrv
      by_cases hlt : ℓ + 1 < k_lay
      · have hpred_eq : predMaxExp A p (layerUpdate A p m e k_lay tLayer).2 ℓ v =
            predMaxExp A p e ℓ v := by
          unfold predMaxExp
          refine Finset.sup_congr rfl fun u _ => ?_
          simp [layerUpdate, show ℓ ≠ k_lay by omega]
        rw [hpred_eq]
        simp only [layerUpdate, show ℓ + 1 ≠ k_lay by omega, ↓reduceIte]
        exact hVfull.mono ℓ hℓ v hrv
      · by_cases htop : ℓ + 1 = k_lay
        · have hpred_eq : predMaxExp A p (layerUpdate A p m e k_lay tLayer).2 ℓ v =
              predMaxExp A p e ℓ v := by
            unfold predMaxExp
            refine Finset.sup_congr rfl fun u _ => ?_
            simp [layerUpdate, show ℓ ≠ k_lay by omega]
          rw [hpred_eq]
          rw [htop] at hrv ⊢
          have hrm : (reachMask A p k_lay).testBit v.1 = true := by
            rw [testBit_reachMask]; exact hrv
          simp only [layerUpdate, ↓reduceIte, hrm]
          rw [show k_lay - 1 = ℓ by omega, predMaxExpComp_eq]
          exact le_min (predMaxExp_le_cap A p (hVfull.cap ℓ)) (le_max_left _ _)
        · have hgt : ℓ + 1 ≥ k_lay + 1 := by omega
          rw [hFut_always tLayer (ℓ + 1) hgt v]
          exact predMaxExp_le_cap A p (hcap ℓ)
  -- Event A: some trial r aborts.
  have hAbort_single : ∀ r : Fin γ,
      uProb (fun t : Fin Rtr → Bool => (concreteTrial A p m e k_lay t).1 = true) ≤
        1 / (16 * (γ : ℝ) * ((m : ℝ) + 1)) := fun _ => by
    rw [uProb_eq_uExp, uExp_concreteTrial_eq_ideal A p m hk hkm hn e
        (fun z => if z.1 = true then (1 : ℝ) else 0), ← uProb_eq_uExp]
    rw [uProb_congr (fun ω => (idealTrialAux_spec A p m hk hkm hn e ω k_lay le_rfl).2 rfl |>.1)]
    have hmarkov := uProb_markov (A := TrialAddr n σ k_lay B)
      (f := fun ω => ∑ j : Fin k_lay, ∑ v : Fin n, (idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v : ℝ))
      (fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (show (0 : ℝ) < θ by exact_mod_cast (lt_trans Nat.zero_lt_one (paramTheta_gt_one hn (by omega))))
    have hmono : uProb (fun ω : TrialAddr n σ k_lay B → Bool =>
        θ ≤ ∑ j : Fin k_lay, ∑ v : Fin n, idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v) ≤
        uProb (fun ω : TrialAddr n σ k_lay B → Bool =>
        (θ : ℝ) ≤ ∑ j : Fin k_lay, ∑ v : Fin n, (idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v : ℝ)) :=
      uProb_mono fun ω h => by exact_mod_cast h
    refine (hmono.trans hmarkov).trans ?_
    have hexp : uExp (fun ω : TrialAddr n σ k_lay B → Bool =>
        ∑ j : Fin k_lay, ∑ v : Fin n, (idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v : ℝ)) ≤
        2 * (k_lay : ℝ) * (n : ℝ) := idealTotalS_uExp_le A p hV hG
    have hkmR : (k_lay : ℝ) ≤ m := by exact_mod_cast hkm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hγpos : (0 : ℝ) < γ := by
      have : 0 < paramGamma n m := by
        unfold paramGamma paramNs paramNt; exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hθR : (θ : ℝ) = 32 * (m : ℝ) * (γ : ℝ) * ((m : ℝ) + 1) * (n : ℝ) := by
      dsimp [θ, paramTheta]; push_cast; ring
    rw [hθR, div_le_div_iff₀ (by positivity) (by positivity)]
    calc uExp (fun ω : TrialAddr n σ k_lay B → Bool =>
            ∑ j : Fin k_lay, ∑ v : Fin n, (idealSCard A p e ω j.1 (Nat.le_of_lt j.2) v : ℝ)) *
            (16 * (γ : ℝ) * ((m : ℝ) + 1))
        ≤ (2 * (k_lay : ℝ) * (n : ℝ)) * (16 * (γ : ℝ) * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = 32 * (k_lay : ℝ) * (γ : ℝ) * ((m : ℝ) + 1) * (n : ℝ) := by ring
      _ ≤ 32 * (m : ℝ) * (γ : ℝ) * ((m : ℝ) + 1) * (n : ℝ) := by gcongr
      _ = 1 * (32 * (m : ℝ) * (γ : ℝ) * ((m : ℝ) + 1) * (n : ℝ)) := by ring
  have hAbort_all :
      uProb (fun tL : Fin (γ * Rtr) → Bool => (layerUpdate A p m e k_lay tL).1 = true) ≤
        1 / (16 * ((m : ℝ) + 1)) := by
    have hiff_ab : ∀ tL : Fin (γ * Rtr) → Bool,
        (layerUpdate A p m e k_lay tL).1 = true ↔
          ∃ r ∈ (Finset.univ : Finset (Fin γ)), (trialRes tL r).1 = true := fun tL => by
      simp only [layerUpdate, decide_eq_true_eq, Finset.mem_univ, true_and]; rfl
    rw [uProb_congr hiff_ab]
    have hterm : ∀ r : Fin γ,
        uProb (fun tL : Fin (γ * Rtr) → Bool => (trialRes tL r).1 = true) ≤
          1 / (16 * (γ : ℝ) * ((m : ℝ) + 1)) := fun r => by
      rw [uProb_eq_uExp]
      let g : Fin γ → (Fin Rtr → Bool) → ℝ := fun i x =>
        if i = r then (if (concreteTrial A p m e k_lay x).1 = true then 1 else 0) else 1
      have hprod : (fun tL : Fin (γ * Rtr) → Bool =>
          if (trialRes tL r).1 = true then (1 : ℝ) else 0) =
          (fun tL => ∏ i : Fin γ, g i (sliceTape γ Rtr tL i)) := by
        funext tL; dsimp [g, trialRes]
        rw [Finset.prod_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
      rw [hprod, uExp_fin_prod γ Rtr g]
      have hgi : ∀ i : Fin γ, uExp (g i) =
          if i = r then uProb (fun t : Fin Rtr → Bool => (concreteTrial A p m e k_lay t).1 = true) else 1 :=
        fun i => by dsimp [g]; by_cases hi : i = r <;> simp [hi, uProb_eq_uExp, uExp_const]
      simp_rw [hgi]
      rw [Finset.prod_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
      exact hAbort_single r
    refine (uProb_union_bound_le (Finset.univ : Finset (Fin γ))
      (fun r tL => (trialRes tL r).1 = true)
      (1 / (16 * (γ : ℝ) * ((m : ℝ) + 1)))
      (fun r _ => uProb_dec_irrel.trans_le (hterm r))).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    have hγpos : (0 : ℝ) < γ := by
      have : 0 < paramGamma n m := by
        unfold paramGamma paramNs paramNt; exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    field_simp
    exact le_rfl
  -- Event B: for a fixed reachable state `v` at layer `k_lay`, `e_new k_lay v` fails GoodHist!
  -- Define `idealCountOf (t : Fin Rtr → Bool) (v : Fin n) : ℕ`:
  -- On non-aborted runs, `(concreteTrial t).2 v` equals the exact `idealSHatCard`!
  -- Even simpler: let `GoodBatch v (tBatch : Fin (ns * Rtr) → Bool)` say:
  -- `(lang A p k_lay v).card / 2 ≤ (2^emax * ∑ r, (concreteTrial (slice r)).2 v) / ns ≤ 3 * card / 2`!
  -- Note: If `¬ anyAborted`, `trialRes` uses the exact counts; Wait: what if one trial inside a batch aborted?
  -- When we union-bound `anyAborted ∨ (¬ anyAborted ∧ ¬ GoodHist)`, notice that on a single trial `t`:
  -- `concreteTrial t` returns `(true, 0)` if aborted and `(false, idealSHatCard)` if not aborted.
  --Wait: EVEN BETTER!! Compare directly with `idealTrial` by defining `batchGood` on the **IDEAL** counts,
  -- OR prove directly that `uProb [¬ anyAborted ∧ ¬ GoodBatch_concrete]` ≤ `uProb [¬ GoodBatch_ideal]`!
  -- YES!! Look how clean that is:
  -- For EVERY fixed `v` with `(lang A p k_lay v).Nonempty`, define a surrogate function
  -- `trialCnt (t : Fin Rtr → Bool) : ℕ` = `(concreteTrial t).2 v`, WAIT: `concreteTrial t` returns `0` when aborted,
  -- which can shift the mean of `concreteTrial` slightly if we don't separate `aborted`!
  -- SO DO IT ON THE **IDEAL** PROCESS `TrialAddr → Bool` FIRST, THEN TRANSPORT VIA `uExp_concreteTrial_eq_ideal`!
  -- Wait: `uExp_concreteTrial_eq_ideal` gives equality of `(aborted, cnt)` for EACH trial `r`!
  -- In `idealTrialAux`, when `aborted = false`, `cnt v = idealSHatCard`!
  -- So for ANY single `tL` where `¬ anyAborted`, EVERY trial `r` has `(concreteTrial (slice r)).1 = false`!
  -- Therefore, on `Fin (γ * Rtr) → Bool`, let `f_conc (t : Fin Rtr → Bool) := concreteTrial A p m e k_lay t`
  -- and `f_ideal (ω : TrialAddr n σ k_lay B → Bool) := let r := idealTrialAux A p m e ω k_lay le_rfl; (r.1, r.2.2.2)`.
  -- By `uExp_concreteTrial_eq_ideal`, `f_conc` and `f_ideal` have the **IDENTICAL** distribution on `Bool × (Fin n → ℕ)`!
  -- Therefore, ANY event on `(f_conc (slice r))_{r ∈ Fin γ}` has the **EXACT SAME PROBABILITY** as
  -- the same event on `(f_ideal (ω_r))_{r ∈ Fin γ}` (by `uExp_fin_prod` / induction on `γ`)!!
  -- AND on `(f_ideal (ω_r))_{r ∈ Fin γ}`, if `∀ r, (f_ideal (ω_r)).1 = false`, then `(f_ideal (ω_r)).2 v = idealSHatCard ω_r`!!
  have hNode_fail : ∀ v : Fin n, (lang A p k_lay v).Nonempty →
      uProb (fun tL : Fin (γ * Rtr) → Bool =>
        (layerUpdate A p m e k_lay tL).1 = false ∧
        ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ∧
           2 ^ (layerUpdate A p k_lay v |> fun _ => (layerUpdate A p m e k_lay tL).2 k_lay v) ≤
             4 * (lang A p k_lay v).card)) ≤ 1 / (16 * ((m : ℝ) + 1) * (n : ℝ)) := by
    intro v hv
    set L := (lang A p k_lay v).card
    have hL_pos : 1 ≤ L := Finset.card_pos.mpr hv
    set ℓ := k_lay - 1
    have hℓ : ℓ < k_lay := by omega
    have hℓ1 : ℓ + 1 = k_lay := by omega
    set emax := predMaxExpComp A p e ℓ v
    have hemax_eq : emax = predMaxExp A p e ℓ v := predMaxExpComp_eq A p e ℓ v
    -- Show `2 ^ emax ≤ 4 * L`
    have hemax_le : 2 ^ emax ≤ 4 * L := by
      rw [hemax_eq]
      unfold predMaxExp
      have hsup : (Finset.univ.filter fun u : Fin n =>
          reachBool A p ℓ u = true ∧ ∃ a : Fin σ, A.transition u a v = true).sup (fun u => 2 ^ e ℓ u) ≤
          4 * L := by
        refine Finset.sup_le fun u hu => ?_
        obtain ⟨_, hr, a, htr⟩ := Finset.mem_filter.mp hu
        have hu_ne : (lang A p ℓ u).Nonempty := by simpa [reachBool] using hr
        have h1 : 2 ^ e ℓ u ≤ 4 * (lang A p ℓ u).card := (hG ℓ hℓ u hu_ne).2
        have h2 : (lang A p ℓ u).card ≤ L := by
          have := lang_card_mono_edge A (p := p) (ℓ := ℓ) htr
          rw [hℓ1] at this
          exact this
        omega
      -- Use monotonicity of `2 ^ ·`
      have hmono : 2 ^ ((Finset.univ.filter fun u : Fin n =>
          reachBool A p ℓ u = true ∧ ∃ a : Fin σ, A.transition u a v = true).sup (e ℓ)) ≤
          max 1 ((Finset.univ.filter fun u : Fin n =>
          reachBool A p ℓ u = true ∧ ∃ a : Fin σ, A.transition u a v = true).sup (fun u => 2 ^ e ℓ u)) := by
        by_cases hne : (Finset.univ.filter fun u : Fin n =>
            reachBool A p ℓ u = true ∧ ∃ a : Fin σ, A.transition u a v = true).Nonempty
        · obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne (e ℓ)
          rw [hmax]
          exact le_trans (Finset.le_sup (f := fun u => 2 ^ e ℓ u) hu₀) (le_max_right _ _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
          simp
      exact hmono.trans (max_le (by omega) hsup)
    -- Show that if `L / 2 ≤ M ∧ M ≤ 3 * L / 2`, then `e_new k_lay v` satisfies `GoodHist`!
    have hM_good : ∀ M : ℕ, L / 2 ≤ M → M ≤ 3 * L / 2 →
        let e_v := min B (max emax (Nat.size M))
        L ≤ 2 * 2 ^ e_v ∧ 2 ^ e_v ≤ 4 * L := by
      intro M hMlo hMhi e_v
      have hL_pow : L ≤ σ ^ m := by
        have h1 : L ≤ σ ^ k_lay := by
          rw [show L = (Analytic.words A {p} {v} k_lay).card from lang_card_eq_words A p v k_lay]
          exact words_le_nat A {p} {v} k_lay
        exact h1.trans (Nat.pow_le_pow_right hσ hkm)
      have hM_lt_B : M < 2 ^ B := by
        have hσlt : σ < 2 ^ Nat.size σ := Nat.lt_size_self σ
        have hσm : σ ^ m ≤ (2 ^ Nat.size σ) ^ m := Nat.pow_le_pow_left hσlt.le m
        rw [← pow_mul, Nat.mul_comm] at hσm
        have : 2 ^ B = 4 * 2 ^ (m * Nat.size σ) := by
          dsimp [B, paramB]; rw [pow_add]; ring
        omega
      have hsz_le_B : Nat.size M ≤ B := Nat.size_le.mpr hM_lt_B
      have hemax_le_B : emax ≤ B := by
        rw [hemax_eq]; exact predMaxExp_le_cap A p (hV.cap ℓ)
      have hev_eq : e_v = max emax (Nat.size M) := min_eq_right (max_le hemax_le_B hsz_le_B)
      rw [hev_eq]
      constructor
      · have h1 : M < 2 ^ Nat.size M := Nat.lt_size_self M
        have h2 : 2 ^ Nat.size M ≤ 2 ^ max emax (Nat.size M) :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        omega
      · have hsz_upper : 2 ^ Nat.size M ≤ 4 * L := by
          by_cases hM0 : M = 0
          · subst hM0; simp; omega
          · have hpos : 0 < Nat.size M := Nat.size_pos.mpr (Nat.pos_of_ne_zero hM0)
            have hhalf : 2 ^ (Nat.size M - 1) ≤ M := Nat.lt_size.mp (by omega)
            have h2 : 2 ^ Nat.size M = 2 * 2 ^ (Nat.size M - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            omega
        rcases le_total emax (Nat.size M) with h | h
        · rw [max_eq_right h]; exact hsz_upper
        · rw [max_eq_left h]; exact hemax_le
    -- Now bound the single-batch failure probability on `Fin (ns * Rtr) → Bool`!
    let batchGood : (Fin (ns * Rtr) → Bool) → Prop := fun tB =>
      let ab := ∃ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape ns Rtr tB r)).1 = true
      let sum := ∑ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape ns Rtr tB r)).2 v
      let M := (2 ^ emax * sum) / ns
      ab ∨ (L / 2 ≤ M ∧ M ≤ 3 * L / 2)
    have hbatch_fail : uProb (fun tB : Fin (ns * Rtr) → Bool => ¬ batchGood tB) ≤ 1 / 8 := by
      -- Compare with `idealSHatCard` on `Fin ns → (TrialAddr → Bool)` via `uExp_concreteTrial_eq_ideal`!
      -- Step 1: On a single trial `t : Fin Rtr → Bool`, define the indicator + count:
      -- Let `X_conc t := if (concreteTrial t).1 then L else (2^emax * (concreteTrial t).2 v)`?
      -- Even cleaner: prove directly that for ANY `k` and ANY function `Φ : (Fin k → Bool × (Fin n → ℕ)) → ℝ`:
      -- `uExp_{t : Fin (k * Rtr) → Bool} [Φ (fun r => concreteTrial (slice r))]` =
      -- `uExp_{ω : Fin k → TrialAddr → Bool} [Φ (fun r => idealTrial (ω r))]`!
      have hvec_eq : ∀ (k : ℕ) (Φ : (Fin k → Bool × (Fin n → ℕ)) → ℝ),
          uExp (fun t : Fin (k * Rtr) → Bool =>
            Φ (fun r => concreteTrial A p m e k_lay (sliceTape k Rtr t r))) =
          uExp (fun ω : Fin k × TrialAddr n σ k_lay B → Bool =>
            Φ (fun r => let z := idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl; (z.1, z.2.2.2))) := by
        intro k
        induction k with
        | zero =>
          intro Φ
          have h1 : ∀ t : Fin (0 * Rtr) → Bool,
              (fun r : Fin 0 => concreteTrial A p m e k_lay (sliceTape 0 Rtr t r)) = Fin.elim0 :=
            fun _ => funext fun r => Fin.elim0 r
          have h2 : ∀ ω : Fin 0 × TrialAddr n σ k_lay B → Bool,
              (fun r : Fin 0 => let z := idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl; (z.1, z.2.2.2)) =
              Fin.elim0 := fun _ => funext fun r => Fin.elim0 r
          simp_rw [h1, h2, uExp_const]
        | succ k ihk =>
          intro Φ
          have hlen : (k + 1) * Rtr = Rtr + k * Rtr := by ring
          let e1 : Fin (Rtr + k * Rtr) ≃ Fin ((k + 1) * Rtr) := finCongr hlen.symm
          let e2 : TrialAddr n σ k_lay B ⊕ (Fin k × TrialAddr n σ k_lay B) ≃
              Fin (k + 1) × TrialAddr n σ k_lay B :=
            { toFun := Sum.elim (fun a => (0, a)) (fun z => (z.1.succ, z.2))
              invFun := fun z => Fin.cases (Sum.inl z.2) (fun i => Sum.inr (i, z.2)) z.1
              left_inv := by rintro (a | ⟨i, a⟩) <;> simp
              right_inv := by rintro ⟨i, a⟩; refine Fin.cases ?_ ?_ i <;> simp }
          rw [← uExp_equiv e1, uExp_fin_add, ← uExp_equiv e2, uExp_sum_type]
          have hsplit1 : ∀ (x : Fin Rtr → Bool) (y : Fin (k * Rtr) → Bool),
              (fun r : Fin (k + 1) => concreteTrial A p m e k_lay
                (sliceTape (k + 1) Rtr (Fin.append x y ∘ e1.symm) r)) =
              Fin.cons (concreteTrial A p m e k_lay x)
                (fun r : Fin k => concreteTrial A p m e k_lay (sliceTape k Rtr y r)) := by
            intro x y; funext r
            refine Fin.cases ?_ ?_ r
            · congr 1; funext j
              simp only [sliceTape, Function.comp_apply, e1, finCongr_symm, finCongr_apply, Fin.cons_zero]
              change Fin.append x y ⟨0 * Rtr + j.1, _⟩ = x j
              have hidx : (⟨0 * Rtr + j.1, by have := j.2; omega⟩ : Fin (Rtr + k * Rtr)) =
                  Fin.castAdd (k * Rtr) j := by ext; simp
              rw [hidx, Fin.append_left]
            · intro i
              congr 1; funext j
              simp only [sliceTape, Function.comp_apply, e1, finCongr_symm, finCongr_apply, Fin.cons_succ]
              change Fin.append x y ⟨(i.1 + 1) * Rtr + j.1, _⟩ = y ⟨i.1 * Rtr + j.1, _⟩
              have hidx : (⟨(i.1 + 1) * Rtr + j.1, by have := i.2; have := j.2; nlinarith⟩ :
                  Fin (Rtr + k * Rtr)) =
                  Fin.natAdd Rtr ⟨i.1 * Rtr + j.1, by have := i.2; have := j.2; nlinarith⟩ := by
                ext; simp; ring
              rw [hidx, Fin.append_right]
          have hsplit2 : ∀ (x : TrialAddr n σ k_lay B → Bool) (y : Fin k × TrialAddr n σ k_lay B → Bool),
              (fun r : Fin (k + 1) =>
                let z := idealTrialAux A p m e (fun a => (Sum.elim x y ∘ e2.symm) (r, a)) k_lay le_rfl
                (z.1, z.2.2.2)) =
              Fin.cons (let z := idealTrialAux A p m e x k_lay le_rfl; (z.1, z.2.2.2))
                (fun r : Fin k => let z := idealTrialAux A p m e (fun a => y (r, a)) k_lay le_rfl; (z.1, z.2.2.2)) := by
            intro x y; funext r
            refine Fin.cases ?_ ?_ r <;> simp [e2]
          simp_rw [hsplit1, hsplit2]
          have hinner_eq : ∀ x : Fin Rtr → Bool,
              uExp (fun y : Fin (k * Rtr) → Bool =>
                Φ (Fin.cons (concreteTrial A p m e k_lay x)
                  (fun r : Fin k => concreteTrial A p m e k_lay (sliceTape k Rtr y r)))) =
              uExp (fun y : Fin k × TrialAddr n σ k_lay B → Bool =>
                Φ (Fin.cons (concreteTrial A p m e k_lay x)
                  (fun r : Fin k => let z := idealTrialAux A p m e (fun a => y (r, a)) k_lay le_rfl;
                    (z.1, z.2.2.2)))) := fun x => ihk (fun v => Φ (Fin.cons (concreteTrial A p m e k_lay x) v))
          simp_rw [hinner_eq]
          exact uExp_concreteTrial_eq_ideal A p m hk hkm hn e (fun z0 =>
            uExp (fun y : Fin k × TrialAddr n σ k_lay B → Bool =>
              Φ (Fin.cons z0 (fun r : Fin k =>
                let z := idealTrialAux A p m e (fun a => y (r, a)) k_lay le_rfl; (z.1, z.2.2.2)))))
      -- Transport `uProb (¬ batchGood)` to `Fin ns × TrialAddr → Bool`!
      rw [uProb_eq_uExp]
      let Φ : (Fin ns → Bool × (Fin n → ℕ)) → ℝ := fun vec =>
        if ¬ ((∃ r : Fin ns, (vec r).1 = true) ∨
          (let M := (2 ^ emax * ∑ r : Fin ns, (vec r).2 v) / ns
           L / 2 ≤ M ∧ M ≤ 3 * L / 2)) then 1 else 0
      change uExp (fun tB : Fin (ns * Rtr) → Bool =>
        Φ (fun r => concreteTrial A p m e k_lay (sliceTape ns Rtr tB r))) ≤ 1 / 8
      rw [hvec_eq ns Φ]
      -- On `Fin ns × TrialAddr → Bool`, if `¬ ∃ r, aborted r`, then `(vec r).2 v = idealSHatCard`!
      -- So `Φ ≤ indicator (|M_real - L| > L / 2)`!
      let ρ : ℝ := 1 / (2 : ℝ) ^ predMaxExp A p e ℓ v
      let M_real : (Fin ns × TrialAddr n σ k_lay B → Bool) → ℝ := fun ω =>
        ((2 : ℝ) ^ emax * ∑ r : Fin ns, (idealSHatCard A p e (fun a => ω (r, a)) ℓ hℓ v : ℝ)) / (ns : ℝ)
      have hle_ind : ∀ ω : Fin ns × TrialAddr n σ k_lay B → Bool,
          Φ (fun r => let z := idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl; (z.1, z.2.2.2)) ≤
          if (L : ℝ) / 2 < |M_real ω - (L : ℝ)| then (1 : ℝ) else 0 := by
        intro ω
        dsimp [Φ]
        by_cases hgood : (∃ r : Fin ns, (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).1 = true) ∨
            (L / 2 ≤ (2 ^ emax * ∑ r : Fin ns,
                (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).2.2.2 v) / ns ∧
             (2 ^ emax * ∑ r : Fin ns,
                (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).2.2.2 v) / ns ≤ 3 * L / 2)
        · rw [if_neg (not_not.mpr hgood)]
          split_ifs <;> norm_num
        · rw [if_pos hgood]
          by_cases h2 : (L : ℝ) / 2 < |M_real ω - (L : ℝ)|
          · rw [if_pos h2]
          · exfalso; apply hgood; right
            have hnoab : ∀ r : Fin ns, (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).1 = false := by
              intro r
              cases hab : (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).1
              · rfl
              · exfalso; exact hgood (Or.inl ⟨r, hab⟩)
            have hsum_eq : (∑ r : Fin ns, (idealTrialAux A p m e (fun a => ω (r, a)) k_lay le_rfl).2.2.2 v) =
                ∑ r : Fin ns, idealSHatCard A p e (fun a => ω (r, a)) ℓ hℓ v := by
              refine Finset.sum_congr rfl fun r _ => ?_
              exact (idealTrialAux_spec A p m hk hkm hn e (fun a => ω (r, a)) k_lay le_rfl).2 rfl |>.2 (hnoab r) v
            rw [hsum_eq]
            have hclose : |M_real ω - (L : ℝ)| ≤ (L : ℝ) / 2 := le_of_not_gt h2
            rw [abs_le] at hclose
            set S := 2 ^ emax * ∑ r : Fin ns, idealSHatCard A p e (fun a => ω (r, a)) ℓ hℓ v
            have hMreal : M_real ω = (S : ℝ) / (ns : ℝ) := by
              dsimp [M_real, S]; push_cast; rfl
            have hns_pos : 0 < ns := by dsimp [ns, paramNs]; omega
            have hnsR : (0 : ℝ) < ns := by exact_mod_cast hns_pos
            rw [hMreal] at hclose
            constructor
            · have hlo : (L : ℝ) / 2 ≤ (S : ℝ) / (ns : ℝ) := by linarith
              have hlo' : (L / 2 : ℕ) * ns ≤ S := by
                have h1' : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
                  have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
                  have : (2 : ℝ) * (L / 2 : ℕ) ≤ L := by exact_mod_cast this
                  linarith
                have h2' : ((L / 2 : ℕ) : ℝ) * (ns : ℝ) ≤ (S : ℝ) := by
                  rw [le_div_iff₀ hnsR] at hlo; nlinarith
                exact_mod_cast h2'
              exact (Nat.le_div_iff_mul_le hns_pos).mpr hlo'
            · have hhi : (S : ℝ) / (ns : ℝ) ≤ 3 * (L : ℝ) / 2 := by linarith
              have hhi' : S < (3 * L / 2 + 1) * ns := by
                have h1' : 3 * (L : ℝ) / 2 < ((3 * L / 2 + 1 : ℕ) : ℝ) := by
                  have : 3 * L < 2 * (3 * L / 2 + 1) := by omega
                  have : (3 : ℝ) * L < 2 * ((3 * L / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
                  linarith
                have h2' : (S : ℝ) < ((3 * L / 2 + 1 : ℕ) : ℝ) * (ns : ℝ) := by
                  rw [div_le_iff₀ hnsR] at hhi; nlinarith
                exact_mod_cast h2'
              have hdiv_lt : S / ns < 3 * L / 2 + 1 := (Nat.div_lt_iff_lt_mul hns_pos).mpr hhi'
              omega
      refine (uExp_mono hle_ind).trans ?_
      rw [← uProb_eq_uExp]
      -- Apply Chebyshev to `M_real`!
      have hLposR : (0 : ℝ) < (L : ℝ) / 2 := by
        have : (0 : ℝ) < L := by exact_mod_cast hL_pos
        linarith
      refine (uProb_chebyshev M_real (L : ℝ) hLposR).trans ?_
      -- Rewrite `uExp [(M_real - L)^2]` using `uExp_avg_sq_indep` via `TrialAddr ≃ Fin (Fintype.card TrialAddr)`!
      let eA : TrialAddr n σ k_lay B ≃ Fin (Fintype.card (TrialAddr n σ k_lay B)) := Fintype.equivFin _
      let R_id := Fintype.card (TrialAddr n σ k_lay B)
      let eProd : Fin (ns * R_id) ≃ Fin ns × TrialAddr n σ k_lay B :=
        finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eA.symm)
      let f_one : (Fin R_id → Bool) → ℝ := fun x =>
        (2 : ℝ) ^ emax * (idealSHatCard A p e (x ∘ eA) ℓ hℓ v : ℝ)
      have hM_eq : ∀ t : Fin (ns * R_id) → Bool,
          M_real (t ∘ eProd.symm) = (∑ r : Fin ns, f_one (sliceTape ns R_id t r)) / (ns : ℝ) := by
        intro t
        dsimp [M_real, f_one]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hω : (fun a => t (eProd.symm (r, a))) = sliceTape ns R_id t r ∘ eA := by
          funext a
          simp only [sliceTape, Function.comp_apply, eProd, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
            Prod.map_apply, id_eq]
          congr 1; ext; simp [finProdFinEquiv]; ring
        rw [hω]
      have hmean_one : uExp f_one = (L : ℝ) := by
        dsimp [f_one]
        rw [uExp_const_mul]
        have hu := uExp_equiv eA.symm (fun ω : TrialAddr n σ k_lay B → Bool =>
          (idealSHatCard A p e ω ℓ hℓ v : ℝ))
        have hcomp : (fun x : Fin R_id → Bool => (idealSHatCard A p e (x ∘ eA) ℓ hℓ v : ℝ)) =
            (fun x : Fin R_id → Bool => (idealSHatCard A p e (x ∘ eA.symm.symm) ℓ hℓ v : ℝ)) := rfl
        rw [hcomp, hu]
        have hmv : uExp (fun ω : TrialAddr n σ k_lay B → Bool => (idealSHatCard A p e ω ℓ hℓ v : ℝ)) =
            (1 / (2 : ℝ) ^ predMaxExp A p e ℓ v) * ((lang A p (ℓ + 1) v).card : ℝ) :=
          (idealSHatCard_mean_var A p hk hV hG v).1
        rw [hmv, hemax_eq, hℓ1]
        dsimp only [L]
        have h2ne : ((2 : ℝ) ^ predMaxExp A p e ℓ v) ≠ 0 := by positivity
        field_simp [h2ne]
      have hvar_one : uExp (fun x : Fin R_id → Bool => (f_one x - (L : ℝ)) ^ 2) ≤
          (4 + 4 * (k_lay : ℝ)) * (L : ℝ) ^ 2 := by
        have hfactor : ∀ x : Fin R_id → Bool,
            (f_one x - (L : ℝ)) ^ 2 =
            ((2 : ℝ) ^ emax) ^ 2 * ((idealSHatCard A p e (x ∘ eA) ℓ hℓ v : ℝ) - ρ * (L : ℝ)) ^ 2 := by
          intro x
          dsimp [f_one, ρ]
          rw [hemax_eq]
          have h1 : (2 : ℝ) ^ predMaxExp A p e ℓ v * (1 / (2 : ℝ) ^ predMaxExp A p e ℓ v * (L : ℝ)) = (L : ℝ) := by
            field_simp
          calc ((2 : ℝ) ^ predMaxExp A p e ℓ v * (idealSHatCard A p e (x ∘ eA) ℓ hℓ v : ℝ) - (L : ℝ)) ^ 2
              = ((2 : ℝ) ^ predMaxExp A p e ℓ v * ((idealSHatCard A p e (x ∘ eA) ℓ hℓ v : ℝ) -
                  1 / (2 : ℝ) ^ predMaxExp A p e ℓ v * (L : ℝ))) ^ 2 := by rw [mul_sub, h1]
            _ = _ := by rw [mul_pow]
        simp_rw [hfactor, uExp_const_mul]
        have hu := uExp_equiv eA.symm (fun ω : TrialAddr n σ k_lay B → Bool =>
          ((idealSHatCard A p e ω ℓ hℓ v : ℝ) - ρ * (L : ℝ)) ^ 2)
        change ((2 : ℝ) ^ emax) ^ 2 * uExp (fun x : Fin R_id → Bool =>
            ((idealSHatCard A p e (x ∘ eA.symm.symm) ℓ hℓ v : ℝ) - ρ * (L : ℝ)) ^ 2) ≤ _
        rw [hu]
        have hmv := (idealSHatCard_mean_var A p hk hV hG v).2
        rw [hℓ1] at hmv
        have hemaxR : (2 : ℝ) ^ emax ≤ 4 * (L : ℝ) := by exact_mod_cast hemax_le
        calc ((2 : ℝ) ^ emax) ^ 2 * uExp (fun ω => ((idealSHatCard A p e ω ℓ hℓ v : ℝ) - ρ * (L : ℝ)) ^ 2)
            ≤ ((2 : ℝ) ^ emax) ^ 2 * (ρ * (L : ℝ) + 4 * (k_lay : ℝ) * (ρ * (L : ℝ)) ^ 2) := by
              exact mul_le_mul_of_nonneg_left hmv (by positivity)
          _ = (2 : ℝ) ^ emax * (L : ℝ) + 4 * (k_lay : ℝ) * (L : ℝ) ^ 2 := by
              dsimp [ρ]; rw [hemax_eq]; field_simp
          _ ≤ (4 * (L : ℝ)) * (L : ℝ) + 4 * (k_lay : ℝ) * (L : ℝ) ^ 2 := by
              have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
              nlinarith
          _ = (4 + 4 * (k_lay : ℝ)) * (L : ℝ) ^ 2 := by ring
      rw [← uExp_equiv eProd]
      simp_rw [hM_eq]
      rw [uExp_avg_sq_indep ns R_id (by dsimp [ns, paramNs]; omega) f_one (L : ℝ) hmean_one]
      have hkmR : (k_lay : ℝ) ≤ m := by exact_mod_cast hkm
      have hnsR : (ns : ℝ) = 128 * ((m : ℝ) + 1) := by dsimp [ns, paramNs]; push_cast; ring
      have hns_posR : (0 : ℝ) < ns := by rw [hnsR]; positivity
      have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := by exact_mod_cast hL_pos
        positivity
      rw [div_div, div_le_iff₀ (by positivity)]
      calc uExp (fun x => (f_one x - (L : ℝ)) ^ 2)
          ≤ (4 + 4 * (k_lay : ℝ)) * (L : ℝ) ^ 2 := hvar_one
        _ ≤ 4 * ((m : ℝ) + 1) * (L : ℝ) ^ 2 := by nlinarith
        _ = 1 / 8 * ((ns : ℝ) * ((L : ℝ) / 2) ^ 2) := by rw [hnsR]; ring
    -- Apply `median_boost_bound` over the `nt = 2 * ht + 1` batches!
    let ht := paramHt n m
    have hγ_eq : γ * Rtr = (2 * ht + 1) * (ns * Rtr) := by
      dsimp [γ, paramGamma, nt, paramNt, ht]; ring
    let eBatch : Fin ((2 * ht + 1) * (ns * Rtr)) ≃ Fin (γ * Rtr) := finCongr hγ_eq.symm
    have hboost := median_boost_bound ht (ns * Rtr) batchGood hbatch_fail
    -- Show: if `¬ anyAborted` and `e_new k_lay v` fails `GoodHist`, then at most `ht` batches are `batchGood`!
    rw [uProb_eq_uExp, ← uExp_equiv eBatch, ← uProb_eq_uExp]
    have hsub : uProb (fun t : Fin ((2 * ht + 1) * (ns * Rtr)) → Bool =>
        (layerUpdate A p m e k_lay (t ∘ eBatch.symm)).1 = false ∧
        ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ (layerUpdate A p m e k_lay (t ∘ eBatch.symm)).2 k_lay v ∧
           2 ^ (layerUpdate A p m e k_lay (t ∘ eBatch.symm)).2 k_lay v ≤ 4 * (lang A p k_lay v).card)) ≤
        uProb (fun t : Fin ((2 * ht + 1) * (ns * Rtr)) → Bool =>
          (Finset.univ.filter fun j : Fin (2 * ht + 1) =>
            batchGood (sliceTape (2 * ht + 1) (ns * Rtr) t j)).card ≤ ht) := by
      refine uProb_mono fun t ⟨hnoab, hbad⟩ => ?_
      by_contra hgt
      push Not at hgt
      -- Extract the batch means from `layerUpdate`
      have hrm : (reachMask A p k_lay).testBit v.1 = true := by
        rw [testBit_reachMask]; simp [reachBool, hv]
      have hnoab_r : ∀ r : Fin γ, (concreteTrial A p m e k_lay (sliceTape γ Rtr (t ∘ eBatch.symm) r)).1 = false := by
        intro r
        by_contra htr
        have htr' : (concreteTrial A p m e k_lay (sliceTape γ Rtr (t ∘ eBatch.symm) r)).1 = true :=
          Bool.eq_true_of_not_eq_false htr
        have : (layerUpdate A p m e k_lay (t ∘ eBatch.symm)).1 = true := by
          simp only [layerUpdate, decide_eq_true_eq]
          exact ⟨r, htr'⟩
        rw [hnoab] at this
        exact Bool.false_ne_true this
      -- Each batch mean in `layerUpdate` equals the batch mean from `sliceTape`!
      let batchMeans : Fin (2 * ht + 1) → ℕ := fun j =>
        let tB := sliceTape (2 * ht + 1) (ns * Rtr) t j
        (2 ^ emax * ∑ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape ns Rtr tB r)).2 v) / ns
      have hbm_eq : (layerUpdate A p m e k_lay (t ∘ eBatch.symm)).2 k_lay v =
          min B (max emax (Nat.size (finMedian batchMeans))) := by
        simp only [layerUpdate, ↓reduceIte, hrm]
        have hfn : (fun j : Fin nt =>
            (2 ^ predMaxExpComp A p e (k_lay - 1) v * ∑ r : Fin ns,
              (concreteTrial A p m e k_lay
                (sliceTape γ Rtr (t ∘ eBatch.symm) ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) / ns) =
            batchMeans := by
          funext j
          dsimp only [batchMeans, emax, ℓ]
          have hsum_eq : (∑ r : Fin ns,
              (concreteTrial A p m e k_lay
                (sliceTape γ Rtr (t ∘ eBatch.symm) ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) =
              ∑ r : Fin ns, (concreteTrial A p m e k_lay
                (sliceTape ns Rtr (sliceTape (2 * ht + 1) (ns * Rtr) t j) r)).2 v := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hsl : sliceTape γ Rtr (t ∘ eBatch.symm) ⟨j.1 * ns + r.1, batch_idx_lt j r⟩ =
                sliceTape ns Rtr (sliceTape (2 * ht + 1) (ns * Rtr) t j) r := by
              funext bit
              simp only [sliceTape, Function.comp_apply, eBatch, finCongr_symm, finCongr_apply]
              exact congrArg t (Fin.ext (by simp only [Fin.val_cast, Fin.val_mk]; ring))
            rw [hsl]
          rw [hsum_eq]
        change min B (max emax (Nat.size (finMedian _))) = min B (max emax (Nat.size (finMedian batchMeans)))
        rw [hfn]
        rfl
      have hgood_cnt : ht + 1 ≤ (Finset.univ.filter fun j : Fin (2 * ht + 1) =>
          L / 2 ≤ batchMeans j ∧ batchMeans j ≤ 3 * L / 2).card := by
        refine (show ht + 1 ≤ (Finset.univ.filter fun j : Fin (2 * ht + 1) =>
          batchGood (sliceTape (2 * ht + 1) (ns * Rtr) t j)).card by omega).trans ?_
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with ⟨r, hr⟩ | hgood_j
        · exfalso
          let r_full : Fin γ := ⟨j.1 * ns + r.1, batch_idx_lt j r⟩
          have hslice : sliceTape ns Rtr (sliceTape (2 * ht + 1) (ns * Rtr) t j) r =
              sliceTape γ Rtr (t ∘ eBatch.symm) r_full := by
            funext bit
            simp only [sliceTape, Function.comp_apply, eBatch, finCongr_symm, finCongr_apply]
            exact congrArg t (Fin.ext (by simp only [r_full, Fin.val_cast, Fin.val_mk]; ring))
          rw [hslice, hnoab_r r_full] at hr
          exact Bool.false_ne_true hr
        · exact hgood_j
      obtain ⟨hmed_lo, hmed_hi⟩ := finMedian_in_interval batchMeans hgood_cnt
      rw [hbm_eq] at hbad
      exact hbad (hM_good (finMedian batchMeans) hmed_lo hmed_hi)
    refine (hsub.trans hboost).trans ?_
    have hpow_gt : 16 * (m + 1) * n < 2 ^ (ht + 2) := by
      have h1 : 16 * (m + 1) * n < 2 ^ Nat.size (16 * (m + 1) * n) := Nat.lt_size_self _
      have h2 : 2 ^ Nat.size (16 * (m + 1) * n) ≤ 2 ^ (ht + 2) :=
        Nat.pow_le_pow_right (by omega) (by dsimp [ht, paramHt]; omega)
      omega
    have hpowR : 16 * ((m : ℝ) + 1) * (n : ℝ) ≤ (2 : ℝ) ^ (ht + 2) := by
      exact_mod_cast hpow_gt.le
    exact one_div_le_one_div_of_le (by positivity) hpowR
  -- Combine Event A (aborted) + Event B (union bound over all `v : Fin n`)!
  have hcover : ∀ tL : Fin (γ * Rtr) → Bool,
      let res := layerUpdate A p m e k_lay tL
      (res.1 = true ∨ ¬ ValidExp A p (m + 1) B res.2 ∨
        ¬ (∀ ℓ ≥ k_lay + 1, ∀ v, res.2 ℓ v = B) ∨ ¬ GoodHist A p (k_lay + 1) res.2) →
      res.1 = true ∨ ∃ v ∈ (Finset.univ : Finset (Fin n)),
        (lang A p k_lay v).Nonempty ∧ res.1 = false ∧
        ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ res.2 k_lay v ∧
           2 ^ res.2 k_lay v ≤ 4 * (lang A p k_lay v).card) := by
    intro tL res hbad
    rcases hbad with hab | hnoV | hnoF | hnoG
    · exact Or.inl hab
    · exact absurd (hV_always tL) hnoV
    · exact absurd (hFut_always tL) hnoF
    · by_cases hab : res.1 = true
      · exact Or.inl hab
      · right
        have habf : res.1 = false := Bool.eq_false_iff.mpr hab
        unfold GoodHist at hnoG
        rw [not_forall] at hnoG; obtain ⟨ℓ, hnoG⟩ := hnoG
        rw [not_forall] at hnoG; obtain ⟨hℓ, hnoG⟩ := hnoG
        rw [not_forall] at hnoG; obtain ⟨v, hnoG⟩ := hnoG
        rw [not_forall] at hnoG; obtain ⟨hv, hfail⟩ := hnoG
        by_cases hℓeq : ℓ = k_lay
        · subst hℓeq
          exact ⟨v, Finset.mem_univ v, hv, habf, hfail⟩
        · exfalso
          have hℓlt : ℓ < k_lay := by omega
          have heq : res.2 ℓ v = e ℓ v := by simp [res, layerUpdate, hℓeq]
          rw [heq] at hfail
          exact hfail (hG ℓ hℓlt v hv)
  refine (uProb_mono hcover).trans ((uProb_or_le _ _).trans ?_)
  have hB_all : uProb (fun tL : Fin (γ * Rtr) → Bool =>
      ∃ v ∈ (Finset.univ : Finset (Fin n)),
        (lang A p k_lay v).Nonempty ∧ (layerUpdate A p m e k_lay tL).1 = false ∧
        ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ∧
           2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ≤ 4 * (lang A p k_lay v).card)) ≤
      1 / (16 * ((m : ℝ) + 1)) := by
    refine (uProb_union_bound_le (Finset.univ : Finset (Fin n))
      (fun v (tL : Fin (γ * Rtr) → Bool) =>
        (lang A p k_lay v).Nonempty ∧ (layerUpdate A p m e k_lay tL).1 = false ∧
        ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ∧
           2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ≤ 4 * (lang A p k_lay v).card))
      (1 / (16 * ((m : ℝ) + 1) * (n : ℝ))) fun v _ => ?_).trans ?_
    · by_cases hv : (lang A p k_lay v).Nonempty
      · exact (uProb_mono fun _ h => h.2).trans (uProb_dec_irrel.trans_le (hNode_fail v hv))
      · rw [uProb_congr (Q := fun _ => False) (fun _ => by simp [hv]), uProb_eq_uExp]
        simp only [↓reduceIte, uExp_const]
        positivity
    · simp only [Finset.card_univ, Fintype.card_fin]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      exact le_rfl
  calc uProb (fun tL : Fin (γ * Rtr) → Bool => (layerUpdate A p m e k_lay tL).1 = true) +
        uProb (fun tL : Fin (γ * Rtr) → Bool =>
          ∃ v ∈ (Finset.univ : Finset (Fin n)),
            (lang A p k_lay v).Nonempty ∧ (layerUpdate A p m e k_lay tL).1 = false ∧
            ¬ ((lang A p k_lay v).card ≤ 2 * 2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ∧
               2 ^ (layerUpdate A p m e k_lay tL).2 k_lay v ≤ 4 * (lang A p k_lay v).card))
      ≤ 1 / (16 * ((m : ℝ) + 1)) + 1 / (16 * ((m : ℝ) + 1)) :=
        add_le_add (uProb_dec_irrel.trans_le hAbort_all)
          (uProb_dec_irrel.trans_le hB_all)
    _ = 1 / (8 * ((m : ℝ) + 1)) := by field_simp; ring

/-- **Core Run Theorem**: for reachable `(p, q_tgt)` at length `m ≥ 1`, `coreRun` returns
a value in `[|L(m, q_tgt)|, 8 * |L(m, q_tgt)|]` with failure probability `≤ 1 / 8`! -/
theorem coreRun_fail_le (p q_tgt : Fin A.stateCount) (m : ℕ)
    (hn : 1 ≤ A.stateCount) (hσ : 1 ≤ A.alphabetSize) (hm : 1 ≤ m)
    (hreach : (lang A p m q_tgt).Nonempty) :
    uProb (fun tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool =>
      ¬ ((lang A p m q_tgt).card ≤ coreRun A p q_tgt m tCore ∧
         coreRun A p q_tgt m tCore ≤ 8 * (lang A p m q_tgt).card)) ≤ 1 / 8 := by
  classical
  let n := A.stateCount
  let σ := A.alphabetSize
  let RL := paramGamma n m * paramTrialBits n σ m
  let B := paramB σ m
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      uProb (fun tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool =>
        let res := coreRunAux A p m tCore k
        res.1 = true ∨ ¬ ValidExp A p (m + 1) B res.2 ∨
          ¬ (∀ ℓ ≥ k + 1, ∀ v, res.2 ℓ v = B) ∨ ¬ GoodHist A p (k + 1) res.2) ≤
      (k : ℝ) / (8 * ((m : ℝ) + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hgood0 : ∀ tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool,
          ¬ ((coreRunAux A p m tCore 0).1 = true ∨
             ¬ ValidExp A p (m + 1) B (coreRunAux A p m tCore 0).2 ∨
             ¬ (∀ ℓ ≥ 1, ∀ v, (coreRunAux A p m tCore 0).2 ℓ v = B) ∨
             ¬ GoodHist A p 1 (coreRunAux A p m tCore 0).2) := by
        intro tCore
        simp only [coreRunAux, Bool.false_eq_true, false_or, not_or, not_not]
        refine ⟨⟨by simp, fun ℓ _ => by split_ifs; exact Nat.zero_le _; exact le_rfl, fun ℓ _ v _ => ?_⟩,
            fun ℓ hℓ _ => by simp only [show ℓ ≠ 0 by omega, ↓reduceIte]; rfl, ?_⟩
        · simp only [show ℓ + 1 ≠ 0 by omega, ↓reduceIte]
          exact predMaxExp_le_cap A p (fun _ => by split_ifs; exact Nat.zero_le _; exact le_rfl)
        · intro ℓ hℓ u hu
          have hℓ0 : ℓ = 0 := by omega
          subst hℓ0
          obtain ⟨w, hw⟩ := hu
          have hup : u = p := (lang_zero_mem A).mp hw
          subst hup
          rw [lang_zero_card]; simp
      rw [uProb_congr (Q := fun _ => False) (fun t => iff_false_intro (hgood0 t)), uProb_eq_uExp]
      simp [uExp_const]
    | succ k ih =>
      intro hk
      have hkm : k < m := hk
      let eSplit : ({i : Fin m // i.1 ≠ k} × Fin RL) ⊕ Fin RL ≃
          Fin (paramCoreBits A.stateCount A.alphabetSize m) :=
        { toFun := Sum.elim
            (fun z => ⟨z.1.1.1 * RL + z.2.1, by
              change z.1.1.1 * RL + z.2.1 < m * RL
              have := z.1.1.2; have := z.2.2; nlinarith⟩)
            (fun j => ⟨k * RL + j.1, by
              change k * RL + j.1 < m * RL
              have := j.2; nlinarith⟩)
          invFun := fun idx =>
            have hidx_lt : idx.1 < m * RL := idx.2
            have hRLpos : 0 < RL := by
              by_contra h0
              have hRL0 : RL = 0 := by omega
              have h3 : m * RL = 0 := by rw [hRL0, mul_zero]
              omega
            let i := idx.1 / RL
            let j := idx.1 % RL
            have hi : i < m := (Nat.div_lt_iff_lt_mul hRLpos).mpr (by simpa [Nat.mul_comm] using hidx_lt)
            have hj : j < RL := Nat.mod_lt _ hRLpos
            if h : i = k then Sum.inr ⟨j, hj⟩ else Sum.inl (⟨⟨i, hi⟩, h⟩, ⟨j, hj⟩)
          left_inv := by
            rintro (⟨⟨⟨i, hi⟩, hne⟩, ⟨j, hj⟩⟩ | ⟨j, hj⟩)
            · have hRLpos : 0 < RL := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
              have hdiv : (i * RL + j) / RL = i := by
                rw [Nat.mul_comm, Nat.mul_add_div hRLpos, Nat.div_eq_of_lt hj, add_zero]
              have hmod : (i * RL + j) % RL = j := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              simp [hdiv, hmod, hne]
            · have hRLpos : 0 < RL := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
              have hdiv : (k * RL + j) / RL = k := by
                rw [Nat.mul_comm, Nat.mul_add_div hRLpos, Nat.div_eq_of_lt hj, add_zero]
              have hmod : (k * RL + j) % RL = j := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              simp [hdiv, hmod]
          right_inv := by
            intro ⟨idx, hidx⟩
            have hidx_lt : idx < m * RL := hidx
            have hRLpos : 0 < RL := by
              by_contra h0
              have hRL0 : RL = 0 := by omega
              rw [hRL0, mul_zero] at hidx_lt
              omega
            by_cases h : idx / RL = k
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp only; rw [← h, Nat.mul_comm, Nat.div_add_mod]
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod] }
      have haux_indep : ∀ (s : ℕ) (hs : s ≤ k)
          (t₁ t₂ : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool),
          (∀ j : Fin m, j.1 < s → sliceTape m RL t₁ j = sliceTape m RL t₂ j) →
          coreRunAux A p m t₁ s = coreRunAux A p m t₂ s := by
        intro s
        induction s with
        | zero => intro _ _ _ _; rfl
        | succ s ihs =>
          intro hs t₁ t₂ heq
          simp only [coreRunAux]
          rw [ihs (Nat.le_of_succ_le hs) t₁ t₂ (fun j hj => heq j (Nat.lt_succ_of_lt hj))]
          split_ifs with h1 h2
          · rfl
          · rw [heq ⟨s, h2⟩ (Nat.lt_succ_self s)]
          · rfl
      let BadK : (Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool) → Prop := fun tCore =>
        let r := coreRunAux A p m tCore k
        r.1 = true ∨ ¬ ValidExp A p (m + 1) B r.2 ∨
          ¬ (∀ ℓ ≥ k + 1, ∀ v, r.2 ℓ v = B) ∨ ¬ GoodHist A p (k + 1) r.2
      let BadStep : (Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool) → Prop := fun tCore =>
        ¬ BadK tCore ∧
        let r := coreRunAux A p m tCore (k + 1)
        r.1 = true ∨ ¬ ValidExp A p (m + 1) B r.2 ∨
          ¬ (∀ ℓ ≥ k + 2, ∀ v, r.2 ℓ v = B) ∨ ¬ GoodHist A p (k + 2) r.2
      have hcov : ∀ tCore, (let r := coreRunAux A p m tCore (k + 1);
          r.1 = true ∨ ¬ ValidExp A p (m + 1) B r.2 ∨
            ¬ (∀ ℓ ≥ k + 2, ∀ v, r.2 ℓ v = B) ∨ ¬ GoodHist A p (k + 2) r.2) →
          BadK tCore ∨ BadStep tCore := fun tCore h => by
        by_cases hK : BadK tCore
        · exact Or.inl hK
        · exact Or.inr ⟨hK, h⟩
      refine (uProb_mono hcov).trans ((uProb_or_le BadK BadStep).trans ?_)
      have hstep_le : uProb BadStep ≤ 1 / (8 * ((m : ℝ) + 1)) := by
        rw [uProb_eq_uExp, ← uExp_equiv eSplit, uExp_sum_type]
        have hinner : ∀ rest : {i : Fin m // i.1 ≠ k} × Fin RL → Bool,
            uExp (fun tL : Fin RL → Bool =>
              if BadStep (Sum.elim rest tL ∘ eSplit.symm) then (1 : ℝ) else 0) ≤
            1 / (8 * ((m : ℝ) + 1)) := by
          intro rest
          let t0 : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool :=
            Sum.elim rest (fun _ => false) ∘ eSplit.symm
          have hprev_eq : ∀ tL : Fin RL → Bool,
              coreRunAux A p m (Sum.elim rest tL ∘ eSplit.symm) k = coreRunAux A p m t0 k := fun tL => by
            apply haux_indep k le_rfl
            intro j hj; funext b
            have hne : j.1 ≠ k := by omega
            let idxFin : Fin (paramCoreBits A.stateCount A.alphabetSize m) :=
              ⟨j.1 * RL + b.1, by
                have h1 : (j.1 + 1) * RL ≤ m * RL := Nat.mul_le_mul_right RL j.2
                have h2 : j.1 * RL + RL = (j.1 + 1) * RL := by ring
                exact lt_of_lt_of_le (Nat.add_lt_add_left b.2 (j.1 * RL)) (h2.le.trans h1)⟩
            have hev : eSplit.symm idxFin = Sum.inl (⟨j, hne⟩, b) := by
              apply eSplit.injective
              rw [Equiv.apply_symm_apply]
              rfl
            change Sum.elim rest tL (eSplit.symm idxFin) =
              Sum.elim rest (fun _ => false) (eSplit.symm idxFin)
            rw [hev]
            rfl
          have hslice_eq : ∀ tL : Fin RL → Bool,
              sliceTape m RL (Sum.elim rest tL ∘ eSplit.symm) ⟨k, hkm⟩ = tL := fun tL => by
            funext b
            have hRLpos : 0 < RL := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
            have hdiv : (k * RL + b.1) / RL = k := by
              rw [Nat.mul_comm, Nat.mul_add_div hRLpos, Nat.div_eq_of_lt b.2, add_zero]
            have hmod : (k * RL + b.1) % RL = b.1 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
            simp only [sliceTape, Function.comp_apply, eSplit, Equiv.coe_fn_symm_mk]
            change (Sum.elim rest tL (if h : (k * RL + b.1) / RL = k then
              Sum.inr ⟨(k * RL + b.1) % RL, _⟩ else Sum.inl _)) = tL b
            simp only [hdiv, ↓reduceDIte, Sum.elim_inr]
            exact congrArg tL (Fin.ext hmod)
          by_cases hK : BadK t0
          · have hzero : ∀ tL : Fin RL → Bool, ¬ BadStep (Sum.elim rest tL ∘ eSplit.symm) := fun tL hS => by
              apply hS.1
              dsimp only [BadK]
              rw [hprev_eq tL]
              exact hK
            simp only [hzero, ↓reduceIte, uExp_const]
            positivity
          · have hgood := hK
            simp only [BadK, not_or, not_not] at hgood
            obtain ⟨hnoab, hVk, hFk, hGk⟩ := hgood
            have hnoabf : (coreRunAux A p m t0 k).1 = false := Bool.eq_false_iff.mpr hnoab
            have hstep_fun : ∀ tL : Fin RL → Bool,
                coreRunAux A p m (Sum.elim rest tL ∘ eSplit.symm) (k + 1) =
                layerUpdate A p m (coreRunAux A p m t0 k).2 (k + 1) tL := fun tL => by
              simp only [coreRunAux]
              rw [hprev_eq tL, hnoabf]
              simp only [Bool.false_eq_true, ↓reduceIte, hkm]
              exact congrArg (layerUpdate A p m (coreRunAux A p m t0 k).2 (k + 1)) (hslice_eq tL)
            rw [← uProb_eq_uExp]
            refine (uProb_mono fun tL hS => ?_).trans
              (layerUpdate_fail_le A p m (k + 1) hn hσ (by omega) hk (coreRunAux A p m t0 k).2 hVk hFk hGk)
            have h2 := hS.2
            dsimp only at h2
            rw [hstep_fun tL] at h2
            exact h2
        exact (uExp_mono hinner).trans_eq (uExp_const _)
      calc uProb BadK + uProb BadStep
          ≤ (k : ℝ) / (8 * ((m : ℝ) + 1)) + 1 / (8 * ((m : ℝ) + 1)) :=
            add_le_add (ih (Nat.le_of_succ_le hk)) hstep_le
        _ = ((k + 1 : ℕ) : ℝ) / (8 * ((m : ℝ) + 1)) := by push_cast; ring
  have hrm : (reachMask A p m).testBit q_tgt.1 = true := by
    rw [testBit_reachMask, reachBool_eq_true_iff]; exact hreach
  have hsub : uProb (fun tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool =>
      ¬ ((lang A p m q_tgt).card ≤ coreRun A p q_tgt m tCore ∧
         coreRun A p q_tgt m tCore ≤ 8 * (lang A p m q_tgt).card)) ≤
      uProb (fun tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool =>
        let res := coreRunAux A p m tCore m
        res.1 = true ∨ ¬ ValidExp A p (m + 1) B res.2 ∨
          ¬ (∀ ℓ ≥ m + 1, ∀ v, res.2 ℓ v = B) ∨ ¬ GoodHist A p (m + 1) res.2) := by
    refine uProb_mono fun tCore hbad => ?_
    by_contra hgood
    simp only [not_or, not_not] at hgood
    obtain ⟨hnoab, _, _, hGm⟩ := hgood
    have hnoabf : (coreRunAux A p m tCore m).1 = false := Bool.eq_false_iff.mpr hnoab
    have hcr : coreRun A p q_tgt m tCore = 2 ^ ((coreRunAux A p m tCore m).2 m q_tgt + 1) := by
      simp [coreRun, hrm, hnoabf]
    obtain ⟨h1, h2⟩ := hGm m (Nat.lt_succ_self m) q_tgt hreach
    rw [hcr, pow_succ] at hbad
    exact hbad ⟨by omega, by omega⟩
  refine ((uProb_congr (fun _ => Iff.rfl)).trans_le (hsub.trans (hind m le_rfl))).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Outer median estimator for a single pair `(p, q_tgt)`. -/
def outerMedian (p q_tgt : Fin A.stateCount) (m s : ℕ)
    (tPair : Fin (paramTotalBits A.stateCount A.alphabetSize m s) → Bool) : ℕ :=
  let T := paramTouter A.stateCount s
  let Rc := paramCoreBits A.stateCount A.alphabetSize m
  finMedian fun i : Fin T => coreRun A p q_tgt m (sliceTape T Rc tPair i)

lemma outerMedian_fail_le (p q_tgt : Fin A.stateCount) (m s : ℕ)
    (hn : 1 ≤ A.stateCount) (hσ : 1 ≤ A.alphabetSize) (hm : 1 ≤ m) :
    uProb (fun tPair : Fin (paramTotalBits A.stateCount A.alphabetSize m s) → Bool =>
      ¬ ((lang A p m q_tgt).card ≤ outerMedian A p q_tgt m s tPair ∧
         outerMedian A p q_tgt m s tPair ≤ 8 * (lang A p m q_tgt).card)) ≤
      1 / ((2 : ℝ) ^ s * (A.stateCount : ℝ) ^ 2) := by
  classical
  by_cases hreach : (lang A p m q_tgt).Nonempty
  · let hout := paramHout A.stateCount s
    let Rc := paramCoreBits A.stateCount A.alphabetSize m
    let good : (Fin Rc → Bool) → Prop := fun tCore =>
      (lang A p m q_tgt).card ≤ coreRun A p q_tgt m tCore ∧
      coreRun A p q_tgt m tCore ≤ 8 * (lang A p m q_tgt).card
    have hfail := coreRun_fail_le A p q_tgt m hn hσ hm hreach
    have hboost := median_boost_bound hout Rc good ((uProb_congr (fun _ => Iff.rfl)).trans_le hfail)
    have hsub : uProb (fun tPair : Fin ((2 * hout + 1) * Rc) → Bool =>
        ¬ ((lang A p m q_tgt).card ≤ outerMedian A p q_tgt m s tPair ∧
           outerMedian A p q_tgt m s tPair ≤ 8 * (lang A p m q_tgt).card)) ≤
        uProb (fun tPair : Fin ((2 * hout + 1) * Rc) → Bool =>
          (Finset.univ.filter fun i : Fin (2 * hout + 1) =>
            good (sliceTape (2 * hout + 1) Rc tPair i)).card ≤ hout) := by
      refine uProb_mono fun tPair hbad => ?_
      by_contra hgt
      push Not at hgt
      dsimp only [good] at hgt
      exact hbad (finMedian_in_interval (fun i => coreRun A p q_tgt m (sliceTape (2 * hout + 1) Rc tPair i))
        (by omega))
    refine (uProb_dec_irrel.trans_le (hsub.trans hboost)).trans ?_
    have hn_lt : A.stateCount < 2 ^ Nat.size A.stateCount := Nat.lt_size_self _
    have hn2 : A.stateCount ^ 2 < 2 ^ (2 * Nat.size A.stateCount) := by
      calc A.stateCount ^ 2 < (2 ^ Nat.size A.stateCount) ^ 2 := Nat.pow_lt_pow_left hn_lt (by omega)
        _ = 2 ^ (2 * Nat.size A.stateCount) := by rw [← pow_mul, Nat.mul_comm]
    have hpow : 2 ^ s * A.stateCount ^ 2 ≤ 2 ^ (hout + 2) := by
      have : 2 ^ (hout + 2) = 2 ^ s * 2 ^ (2 * Nat.size A.stateCount) * 16 := by
        dsimp [hout, paramHout]; rw [pow_add, pow_add]; ring
      have h1 : 2 ^ s * A.stateCount ^ 2 ≤ 2 ^ s * 2 ^ (2 * Nat.size A.stateCount) :=
        Nat.mul_le_mul_left _ hn2.le
      omega
    have hpowR : (2 : ℝ) ^ s * (A.stateCount : ℝ) ^ 2 ≤ (2 : ℝ) ^ (hout + 2) := by
      exact_mod_cast hpow
    exact one_div_le_one_div_of_le (by positivity) hpowR
  · have hcard0 : (lang A p m q_tgt).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hreach)
    have hrmf : (reachMask A p m).testBit q_tgt.1 = false := by
      rw [testBit_reachMask]; exact Bool.eq_false_iff.mpr fun ht => hreach ((reachBool_eq_true_iff A p m q_tgt).mp ht)
    have hzero : ∀ tPair, outerMedian A p q_tgt m s tPair = 0 := fun tPair => by
      have hcr0 : ∀ i : Fin (2 * paramHout A.stateCount s + 1),
          coreRun A p q_tgt m (sliceTape (2 * paramHout A.stateCount s + 1)
            (paramCoreBits A.stateCount A.alphabetSize m) tPair i) = 0 := fun i => by
        simp [coreRun, hrmf]
      have hmed := finMedian_in_interval (h := paramHout A.stateCount s) (lo := 0) (hi := 0)
        (fun i => coreRun A p q_tgt m (sliceTape (2 * paramHout A.stateCount s + 1)
          (paramCoreBits A.stateCount A.alphabetSize m) tPair i)) (by
        have hall : (Finset.univ.filter fun i : Fin (2 * paramHout A.stateCount s + 1) =>
            0 ≤ coreRun A p q_tgt m (sliceTape (2 * paramHout A.stateCount s + 1)
              (paramCoreBits A.stateCount A.alphabetSize m) tPair i) ∧
            coreRun A p q_tgt m (sliceTape (2 * paramHout A.stateCount s + 1)
              (paramCoreBits A.stateCount A.alphabetSize m) tPair i) ≤ 0) = Finset.univ := by
          ext i; simp [hcr0 i]
        rw [hall, Finset.card_univ, Fintype.card_fin]; omega)
      exact Nat.eq_zero_of_le_zero hmed.2
    rw [uProb_congr (Q := fun _ => False) (fun tPair => by simp [hcard0, hzero]), uProb_eq_uExp]
    simp only [↓reduceIte, uExp_const]
    positivity

/-- Check deterministically if any active strongly-connected pair `(p, q)` has a length-`m` walk. -/
def hasActiveBlock (m : ℕ) : Bool :=
  decide (∃ p q : Fin A.stateCount,
    isActiveBool A p = true ∧
    (allReachMask A q).testBit p.1 = true ∧
    (reachMask A p m).testBit q.1 = true)

lemma hasActiveBlock_eq_false_iff (m : ℕ) :
    hasActiveBlock A m = false ↔ maxBlock A m = 0 := by
  classical
  unfold hasActiveBlock maxBlock
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h
    have hle : (Finset.univ.filter (fun z : State A × State A =>
        Active A z.1 ∧ Reaches A {z.2} z.1)).sup (fun z => (words A {z.1} {z.2} m).card) ≤ 0 := by
      refine Finset.sup_le fun ⟨p, q⟩ hz => ?_
      obtain ⟨_, hp, hqp⟩ := Finset.mem_filter.mp hz
      have h1 : isActiveBool A p = true := (isActiveBool_iff A p).mpr hp
      have h2 : (allReachMask A q).testBit p.1 = true := (testBit_allReachMask A q p).mpr hqp
      have h3 : ¬ (lang A p m q).Nonempty := fun hne =>
        h p q h1 h2 (by rw [testBit_reachMask, reachBool_eq_true_iff]; exact hne)
      rw [← lang_card_eq_words A p q m]
      exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h3)).le
    exact Nat.eq_zero_of_le_zero hle
  · intro hz p q h1 h2 h3
    have hp : Active A p := (isActiveBool_iff A p).mp h1
    have hqp : Reaches A {q} p := (testBit_allReachMask A q p).mp h2
    rw [testBit_reachMask, reachBool_eq_true_iff] at h3
    have hpos : 0 < (words A {p} {q} m).card := by
      rw [← lang_card_eq_words A p q m]; exact Finset.card_pos.mpr h3
    have hle : (words A {p} {q} m).card ≤ maxBlock A m :=
      Finset.le_sup (f := fun z : State A × State A => (words A {z.1} {z.2} m).card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hp, hqp⟩)
    unfold maxBlock at hle
    omega

/-- Max of `outerMedian` over all active strongly-connected pairs `(p, q)` (reusing the same tape!). -/
def allPairsEst (m s : ℕ) (tPair : Fin (paramTotalBits A.stateCount A.alphabetSize m s) → Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin A.stateCount × Fin A.stateCount =>
    isActiveBool A z.1 = true ∧ (allReachMask A z.2).testBit z.1.1 = true).sup
    (fun z => outerMedian A z.1 z.2 m s tPair)

lemma allPairsEst_fail_le (m s : ℕ) (hn : 1 ≤ A.stateCount) (hσ : 1 ≤ A.alphabetSize) (hm : 1 ≤ m) :
    uProb (fun tPair : Fin (paramTotalBits A.stateCount A.alphabetSize m s) → Bool =>
      ¬ (maxBlock A m ≤ allPairsEst A m s tPair ∧
         allPairsEst A m s tPair ≤ 8 * maxBlock A m)) ≤ 1 / (2 : ℝ) ^ s := by
  classical
  let S : Finset (Fin A.stateCount × Fin A.stateCount) :=
    Finset.univ.filter fun z : Fin A.stateCount × Fin A.stateCount =>
      Active A z.1 ∧ Reaches A {z.2} z.1
  let wCard : Fin A.stateCount × Fin A.stateCount → ℕ := fun z => (words A {z.1} {z.2} m).card
  have hmax_eq : maxBlock A m = S.sup wCard := by
    unfold maxBlock
    refine Finset.sup_congr ?_ fun _ _ => rfl
    ext ⟨p, q⟩; simp [S]
  have hall_eq : ∀ tPair (om : Fin A.stateCount × Fin A.stateCount → ℕ),
      (∀ z, outerMedian A z.1 z.2 m s tPair = om z) →
      allPairsEst A m s tPair = S.sup om := fun tPair om hom => by
    unfold allPairsEst
    refine Finset.sup_congr ?_ fun z _ => hom z
    ext ⟨p, q⟩; simp [S, isActiveBool_iff, testBit_allReachMask]
  have hsup_bound : ∀ (T : Finset (Fin A.stateCount × Fin A.stateCount)) (f g : Fin A.stateCount × Fin A.stateCount → ℕ),
      (∀ z ∈ T, f z ≤ g z ∧ g z ≤ 8 * f z) → T.sup f ≤ T.sup g ∧ T.sup g ≤ 8 * T.sup f := by
    intro T f g hfg
    constructor
    · exact Finset.sup_le fun z hz => (hfg z hz).1.trans (Finset.le_sup (f := g) hz)
    · refine Finset.sup_le fun z hz => ?_
      have h1 := (hfg z hz).2
      have h2 : f z ≤ T.sup f := Finset.le_sup (f := f) hz
      omega
  have hcov : ∀ tPair, ¬ (maxBlock A m ≤ allPairsEst A m s tPair ∧
        allPairsEst A m s tPair ≤ 8 * maxBlock A m) →
      ∃ z ∈ (Finset.univ : Finset (Fin A.stateCount × Fin A.stateCount)),
        ¬ ((lang A z.1 m z.2).card ≤ outerMedian A z.1 z.2 m s tPair ∧
           outerMedian A z.1 z.2 m s tPair ≤ 8 * (lang A z.1 m z.2).card) := by
    intro tPair hbad
    generalize hom : (fun z : Fin A.stateCount × Fin A.stateCount => outerMedian A z.1 z.2 m s tPair) = om
    have hom_eq : ∀ z, outerMedian A z.1 z.2 m s tPair = om z := fun z => congrFun hom z
    rw [hmax_eq, hall_eq tPair om hom_eq] at hbad
    by_contra hall
    push Not at hall
    apply hbad
    refine hsup_bound S wCard om fun z _ => ?_
    have h1 := hall z (Finset.mem_univ z)
    rw [lang_card_eq_words, hom_eq z] at h1
    exact h1
  refine (uProb_mono hcov).trans ?_
  refine (uProb_union_bound_le (Finset.univ : Finset (Fin A.stateCount × Fin A.stateCount))
    (fun z tPair => ¬ ((lang A z.1 m z.2).card ≤ outerMedian A z.1 z.2 m s tPair ∧
      outerMedian A z.1 z.2 m s tPair ≤ 8 * (lang A z.1 m z.2).card))
    (1 / ((2 : ℝ) ^ s * (A.stateCount : ℝ) ^ 2))
    (fun z _ => uProb_dec_irrel.trans_le (outerMedian_fail_le A z.1 z.2 m s hn hσ hm))).trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have hnpos : (0 : ℝ) < A.stateCount := by exact_mod_cast hn
  rw [← sq]
  have heq : (A.stateCount : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ s * (A.stateCount : ℝ) ^ 2)) = 1 / (2 : ℝ) ^ s := by
    field_simp
  exact heq.le

/-- Explicit polynomial upper bound on `paramTotalBits n σ (blockLen n σ k) s` in terms of
`L = (encodeInstance A k s).length`. -/
noncomputable def tapePoly : Polynomial ℕ :=
  -- Generous explicit polynomial: `L ≥ n, σ, k, s` and `L ≥ 4`.
  -- `m ≤ 7 * L^3`, `B ≤ 7 * L^4 + 2 ≤ 9 * L^4`,
  -- `ns ≤ 1024 * L^3`, `nt ≤ 256 * L^4`, `γ ≤ 2^18 * L^7`,
  -- `θ ≤ 2^28 * L^14`, `layerBits ≤ 2^34 * L^20`, `trialBits ≤ 2^37 * L^23`,
  -- `coreBits ≤ 2^58 * L^33`, `Touter ≤ 16 * L`, `totalBits ≤ 2^62 * L^34`.
  Polynomial.C (2 ^ 64) * (Polynomial.X + 1) ^ 35

lemma encodeInstance_ge (A : InputNFA) (k s : ℕ) :
    let L := (encodeInstance A k s).length
    A.stateCount ≤ L ∧ A.alphabetSize ≤ L ∧ k ≤ L ∧ s ≤ L ∧ 1 ≤ L := by
  unfold encodeInstance unary
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_ofFn]
  omega

lemma paramTotalBits_le_tapePoly (A : InputNFA) (k s : ℕ) :
    let m := blockLen A.stateCount A.alphabetSize k
    paramTotalBits A.stateCount A.alphabetSize m s ≤
      tapePoly.eval (encodeInstance A k s).length := by
  intro m
  set L := (encodeInstance A k s).length
  obtain ⟨hnL, hσL, hkL, hsL, hL1⟩ := encodeInstance_ge A k s
  set P := L + 1
  have hP1 : 1 ≤ P := by omega
  have hP2 : 2 ≤ P := by omega
  have hn : A.stateCount ≤ P := by omega
  have hσ : A.alphabetSize ≤ P := by omega
  have hk : k ≤ P := by omega
  have hs : s ≤ P := by omega
  have hsz_le : ∀ x, Nat.size x ≤ x := fun x => Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : m ≤ 7 * P ^ 3 := by
    dsimp [m, blockLen]
    have h1 : A.stateCount * A.alphabetSize ≤ P * P := Nat.mul_le_mul hn hσ
    have h2 : A.stateCount * A.alphabetSize + A.stateCount + 5 ≤ 7 * P ^ 2 := by
      have : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
      nlinarith
    calc k * (A.stateCount * A.alphabetSize + A.stateCount + 5)
        ≤ P * (7 * P ^ 2) := Nat.mul_le_mul hk h2
      _ = 7 * P ^ 3 := by ring
  have hm1 : m + 1 ≤ 8 * P ^ 3 := by
    have : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1
    omega
  have hB : paramB A.alphabetSize m ≤ 9 * P ^ 4 := by
    dsimp [paramB]
    have h1 : Nat.size A.alphabetSize ≤ P := (hsz_le _).trans hσ
    have h2 : m * Nat.size A.alphabetSize ≤ (7 * P ^ 3) * P := Nat.mul_le_mul hm h1
    have : 1 ≤ P ^ 4 := Nat.one_le_pow 4 P hP1
    nlinarith
  have hNs : paramNs m ≤ 1024 * P ^ 3 := by
    dsimp [paramNs]; omega
  have hNt : paramNt A.stateCount m ≤ 256 * P ^ 4 + 3 := by
    dsimp [paramNt, paramHt]
    have h1 : Nat.size (16 * (m + 1) * A.stateCount) ≤ 16 * (m + 1) * A.stateCount := hsz_le _
    have h2 : 16 * (m + 1) * A.stateCount ≤ 16 * (8 * P ^ 3) * P :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hm1) hn
    nlinarith
  have hNt' : paramNt A.stateCount m ≤ 260 * P ^ 4 := by
    have : 1 ≤ P ^ 4 := Nat.one_le_pow 4 P hP1
    omega
  have hGamma : paramGamma A.stateCount m ≤ 2 ^ 19 * P ^ 7 := by
    dsimp [paramGamma]
    calc paramNs m * paramNt A.stateCount m
        ≤ (1024 * P ^ 3) * (260 * P ^ 4) := Nat.mul_le_mul hNs hNt'
      _ = 266240 * P ^ 7 := by ring
      _ ≤ 2 ^ 19 * P ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
  have hTheta : paramTheta A.stateCount m ≤ 2 ^ 30 * P ^ 14 := by
    dsimp [paramTheta]
    calc 32 * m * paramGamma A.stateCount m * (m + 1) * A.stateCount
        ≤ 32 * (7 * P ^ 3) * (2 ^ 19 * P ^ 7) * (8 * P ^ 3) * P := by
          gcongr
      _ = 1792 * 2 ^ 19 * P ^ 14 := by ring
      _ ≤ 2 ^ 30 * P ^ 14 := Nat.mul_le_mul_right _ (by norm_num)
  have hLB : paramLayerBits A.stateCount A.alphabetSize m ≤ 2 ^ 35 * P ^ 20 := by
    dsimp [paramLayerBits]
    calc A.stateCount * A.alphabetSize * paramTheta A.stateCount m * (2 * paramB A.alphabetSize m)
        ≤ P * P * (2 ^ 30 * P ^ 14) * (2 * (9 * P ^ 4)) := by gcongr
      _ = 18 * 2 ^ 30 * P ^ 20 := by ring
      _ ≤ 2 ^ 35 * P ^ 20 := Nat.mul_le_mul_right _ (by norm_num)
  have hTB : paramTrialBits A.stateCount A.alphabetSize m ≤ 2 ^ 38 * P ^ 23 := by
    dsimp [paramTrialBits]
    calc m * paramLayerBits A.stateCount A.alphabetSize m
        ≤ (7 * P ^ 3) * (2 ^ 35 * P ^ 20) := Nat.mul_le_mul hm hLB
      _ = 7 * 2 ^ 35 * P ^ 23 := by ring
      _ ≤ 2 ^ 38 * P ^ 23 := Nat.mul_le_mul_right _ (by norm_num)
  have hCB : paramCoreBits A.stateCount A.alphabetSize m ≤ 2 ^ 60 * P ^ 33 := by
    dsimp [paramCoreBits]
    calc m * (paramGamma A.stateCount m * paramTrialBits A.stateCount A.alphabetSize m)
        ≤ (7 * P ^ 3) * ((2 ^ 19 * P ^ 7) * (2 ^ 38 * P ^ 23)) := by gcongr
      _ = 7 * 2 ^ 57 * P ^ 33 := by ring
      _ ≤ 2 ^ 60 * P ^ 33 := Nat.mul_le_mul_right _ (by norm_num)
  have hTout : paramTouter A.stateCount s ≤ 16 * P := by
    dsimp [paramTouter, paramHout]
    have h1 : Nat.size A.stateCount ≤ P := (hsz_le _).trans hn
    omega
  have hTot : paramTotalBits A.stateCount A.alphabetSize m s ≤ 2 ^ 64 * P ^ 34 := by
    dsimp [paramTotalBits]
    calc paramTouter A.stateCount s * paramCoreBits A.stateCount A.alphabetSize m
        ≤ (16 * P) * (2 ^ 60 * P ^ 33) := Nat.mul_le_mul hTout hCB
      _ = 2 ^ 64 * P ^ 34 := by ring
  have hEval : tapePoly.eval L = 2 ^ 64 * P ^ 35 := by
    simp [tapePoly, P]
  rw [hEval]
  have hP34 : P ^ 34 ≤ P ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
  exact hTot.trans (Nat.mul_le_mul_left _ hP34)

/-- Full concrete randomized algorithm on a tape of length `r := tapePoly.eval (encodeInstance A k s).length`. -/
noncomputable def concreteRun (k s : ℕ) (tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool) :
    List Bool :=
  let m := blockLen A.stateCount A.alphabetSize k
  if hasActiveBlock A m = false then []
  else
    let R := paramTotalBits A.stateCount A.alphabetSize m s
    let hR : R ≤ tapePoly.eval (encodeInstance A k s).length := paramTotalBits_le_tapePoly A k s
    let tPair : Fin R → Bool := fun i => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩
    let E := allPairsEst A m s tPair
    encodeDyadic (dyadicExp m) (dyadicRoot A.stateCount A.alphabetSize m E)

/-- **Master Correctness Theorem** for `concreteRun`: meets the exact statement bound! -/
theorem concreteRun_correct (k s : ℕ) (ha : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    let r := tapePoly.eval (encodeInstance A k s).length
    (2 ^ s - 1) * 2 ^ r ≤ 2 ^ s *
      (Finset.univ.filter fun tape : Fin r → Bool =>
        |decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ)).card := by
  classical
  intro r
  set m := blockLen A.stateCount A.alphabetSize k
  have hm : 1 ≤ m := blockLen_pos A.stateCount A.alphabetSize k hk
  obtain ⟨hred0, hred_pos⟩ := analytic_reduction A k ha hk
  by_cases hact : hasActiveBlock A m = false
  · have hmax0 : maxBlock A m = 0 := (hasActiveBlock_eq_false_iff A m).mp hact
    have hall : (Finset.univ.filter fun tape : Fin r → Bool =>
        |decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ)) = Finset.univ := by
      ext tape
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hcr : concreteRun A k s tape = [] := by
        unfold concreteRun
        change (if hasActiveBlock A m = false then [] else _) = []
        rw [if_pos hact]
      rw [hcr]
      exact hred0 hmax0
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · have hact_t : hasActiveBlock A m = true := Bool.eq_true_of_not_eq_false hact
    have hmax_pos : 0 < maxBlock A m := by
      by_contra h0
      have : maxBlock A m = 0 := by omega
      exact hact ((hasActiveBlock_eq_false_iff A m).mpr this)
    have hn : 1 ≤ A.stateCount := by
      by_contra h0
      have h0' : A.stateCount = 0 := by omega
      have : hasActiveBlock A m = false := by
        unfold hasActiveBlock
        haveI : IsEmpty (Fin A.stateCount) := by rw [h0']; infer_instance
        simp
      exact hact this
    let R := paramTotalBits A.stateCount A.alphabetSize m s
    have hR : R ≤ r := paramTotalBits_le_tapePoly A k s
    have hfail_R := allPairsEst_fail_le A m s hn ha hm
    -- Lift `uProb` from `Fin R → Bool` to `Fin r → Bool` via `uExp_fin_prefix`!
    let eR : Fin (R + (r - R)) ≃ Fin r := finCongr (Nat.add_sub_of_le hR)
    have hfail_r : uProb (fun tape : Fin r → Bool =>
        ¬ (|decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ))) ≤
        1 / (2 : ℝ) ^ s := by
      have hsub : uProb (fun tape : Fin r → Bool =>
          ¬ (|decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ))) ≤
          uProb (fun tape : Fin r → Bool =>
            ¬ (maxBlock A m ≤ allPairsEst A m s (fun i : Fin R => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩) ∧
               allPairsEst A m s (fun i : Fin R => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩) ≤ 8 * maxBlock A m)) := by
        refine uProb_mono fun tape hbad hgood => ?_
        apply hbad
        have hcr : concreteRun A k s tape =
            encodeDyadic (dyadicExp m) (dyadicRoot A.stateCount A.alphabetSize m
              (allPairsEst A m s (fun i : Fin R => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩))) := by
          unfold concreteRun
          change (if hasActiveBlock A m = false then [] else _) = _
          rw [if_neg hact]
        rw [hcr]
        exact hred_pos _ hmax_pos hgood.1 hgood.2
      refine hsub.trans ?_
      rw [uProb_eq_uExp, ← uExp_equiv eR]
      let fR : (Fin R → Bool) → ℝ := fun x =>
        if ¬ (maxBlock A m ≤ allPairsEst A m s x ∧ allPairsEst A m s x ≤ 8 * maxBlock A m)
        then (1 : ℝ) else 0
      have hpref : (fun t : Fin (R + (r - R)) → Bool =>
          if ¬ (maxBlock A m ≤ allPairsEst A m s (fun i : Fin R => (t ∘ eR.symm) ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩) ∧
                allPairsEst A m s (fun i : Fin R => (t ∘ eR.symm) ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩) ≤ 8 * maxBlock A m)
          then (1 : ℝ) else 0) =
          (fun t => fR (fun i => t (Fin.castAdd (r - R) i))) := by
        funext t
        have heq_f : (fun i : Fin R => (t ∘ eR.symm) ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩) =
            (fun i : Fin R => t (Fin.castAdd (r - R) i)) := by
          funext i; simp only [Function.comp_apply, eR, finCongr_symm, finCongr_apply]; congr 1
        dsimp only [fR]
        rw [heq_f]
      rw [hpref, uExp_fin_prefix R (r - R) fR]
      dsimp only [fR]
      rw [← uProb_eq_uExp]
      exact (uProb_congr (fun _ => Iff.rfl)).trans_le hfail_R
    -- Convert `uProb (¬ good) ≤ 1 / 2^s` to the exact natural-number inequality!
    set goodCard := (Finset.univ.filter fun tape : Fin r → Bool =>
      |decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ)).card
    set badCard := (Finset.univ.filter fun tape : Fin r → Bool =>
      ¬ (|decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ))).card
    have hsum : goodCard + badCard = 2 ^ r := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun tape : Fin r → Bool =>
          |decodeOutput (concreteRun A k s tape) - growthRate A| ≤ growthRate A / (k : ℝ))
      simpa [goodCard, badCard] using this
    unfold uProb at hfail_r
    simp only [Fintype.card_fin] at hfail_r
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hfail_r
    have hbad_nat : badCard * 2 ^ s ≤ 2 ^ r := by exact_mod_cast hfail_r
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
    have h2 : (2 ^ s - 1) * 2 ^ r + 2 ^ r = 2 ^ s * 2 ^ r := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    have h3 : 2 ^ s * goodCard + badCard * 2 ^ s = 2 ^ s * 2 ^ r := by
      rw [Nat.mul_comm badCard, ← Nat.mul_add, hsum]
    omega

end CoreAndFull

end OMA.S_mo_199797.NFAConcrete

-- ==================== stage4a_pt_loops.lean ====================
namespace OMA.S_mo_199797.PolyCompile

open OMA.S_mo_199797.Toolkit
open OMA.S_mo_199797.Toolkit.ComplexityTheory
open OMA.S_mo_199797.Toolkit.Erdos78Arith1
open OMA.S_mo_199797.Toolkit.Erdos78Arith2 hiding len_nat len_pair
open OMA.S_mo_199797.Analytic
open OMA.S_mo_199797.ProbTools
open OMA.S_mo_199797.NFAIdeal
open OMA.S_mo_199797.NFAConcrete

/-!
# Stage 4A: General Bounded For-Loop Combinator, Bit-Packing, and Basic `PT` Operations
-/

section BasicPT

variable {α : Type} [BitstringEncoding α]

lemma len_list (l : List Bool) : len l = l.length := rfl

lemma len_fst_le {β : Type} [BitstringEncoding β] (p : α × β) : len p.1 ≤ len p := by
  rcases p with ⟨a, b⟩; simp only [len_pair]; omega

lemma len_snd_le {β : Type} [BitstringEncoding β] (p : α × β) : len p.2 ≤ len p := by
  rcases p with ⟨a, b⟩; simp only [len_pair]; omega

lemma nat_size_le_len (n : ℕ) : Nat.size n ≤ len n := by
  rw [len_nat]

theorem pt_add {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x + g x) :=
  PT.comp add_polyTime (PT.pair hf hg)

theorem pt_sub {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x - g x) :=
  PT.comp sub_polyTime (PT.pair hf hg)

theorem pt_mul {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x * g x) :=
  PT.comp (mul_polyTime add_polyTime) (PT.pair hf hg)

theorem pt_div {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x / g x) :=
  PT.comp (divMod_polyTime add_polyTime sub_polyTime lt_polyTime).1 (PT.pair hf hg)

theorem pt_mod {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x % g x) :=
  PT.comp (divMod_polyTime add_polyTime sub_polyTime lt_polyTime).2 (PT.pair hf hg)

theorem pt_lt {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) :=
  PT.comp lt_polyTime (PT.pair hf hg)

theorem pt_le {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x ≤ g x)) := by
  refine of_eq (bool1 (fun b => !b) (pt_lt hg hf)) fun x => ?_
  by_cases h : f x ≤ g x
  · simp [h, show ¬ (g x < f x) by omega]
  · simp [h, show g x < f x by omega]

theorem pt_eq {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) :=
  PT.comp eq_polyTime (PT.pair hf hg)

theorem pt_max {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => max (f x) (g x)) := by
  refine of_eq (PT.ite (pt_le hf hg) hg hf) fun x => ?_
  by_cases h : f x ≤ g x <;> simp [h, max_eq_right, max_eq_left, Nat.le_of_not_ge]

theorem pt_min {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => min (f x) (g x)) := by
  refine of_eq (PT.ite (pt_le hf hg) hf hg) fun x => ?_
  by_cases h : f x ≤ g x <;> simp [h, min_eq_left, min_eq_right, Nat.le_of_not_ge]

theorem pt_size {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime (fun x => Nat.size (f x)) :=
  PT.comp size_pt hf

theorem pt_shiftRight {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x / 2 ^ g x) :=
  PT.comp shiftRight_polyTime (PT.pair hf hg)

theorem pt_testBit {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).testBit (g x)) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1.testBit p.2) testBit_polyTime (PT.pair hf hg)

theorem pt_lowBits {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x % 2 ^ g x) :=
  PT.comp lowBits_polyTime (PT.pair hf hg)

theorem pt_and {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) :=
  bool2 (fun a b => a && b) hf hg

theorem pt_or {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) :=
  bool2 (fun a b => a || b) hf hg

theorem pt_not {f : α → Bool} (hf : IsPolyTime f) : IsPolyTime (fun x => !f x) :=
  bool1 (fun a => !a) hf

theorem pt_listIsEmpty {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  PT.comp listIsNil_polyTime hf

theorem pt_listHead {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).head?.getD false) :=
  PT.comp listHead_polyTime hf

theorem pt_listTail {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) :=
  PT.comp listTail_polyTime hf

theorem pt_listCons {b : α → Bool} {l : α → List Bool} (hb : IsPolyTime b) (hl : IsPolyTime l) :
    IsPolyTime (fun x => b x :: l x) :=
  PT.comp ListConsMach.listCons_polyTime (PT.pair hb hl)

lemma eval_poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have h1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have h2 : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h3 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]; omega

lemma le_eight_cube {x S : ℕ} (hS : 1 ≤ S) (hx : x ≤ S) : x ≤ 8 * S * S * S := by
  have h1 : S ≤ S * S := Nat.le_mul_of_pos_right S hS
  have h2 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) hS
  have h3 : 8 * S * S * S = 8 * (S * S * S) := by ring
  omega

lemma four_cube_le_eight_cube (S : ℕ) : 4 * S * S * S ≤ 8 * S * S * S := by
  have : 8 * S * S * S = 4 * S * S * S + 4 * S * S * S := by ring
  omega

end BasicPT

/-! ### Self-Policing Bounded `for`-Loop Combinator -/

section ForCapped

/-- Uncapped `for`-loop iterating `i = 0, 1, ..., n - 1`. -/
def forAux {E S : Type} (body : E × ℕ × S → S) (env : E) (acc : S) : ℕ → S
  | 0 => acc
  | i + 1 => body (env, i, forAux body env acc i)

/-- Self-policing capped `for`-loop: guards every state update with `ok (env, raw)`. -/
def forCappedAux {E S : Type} (body : E × ℕ × S → S) (ok : E × S → Bool) (defS : S)
    (env : E) (acc : S) : ℕ → S
  | 0 => acc
  | i + 1 =>
      let raw := body (env, i, forCappedAux body ok defS env acc i)
      if ok (env, raw) then raw else defS

lemma forCappedAux_eq_forAux {E S : Type} (body : E × ℕ × S → S) (ok : E × S → Bool) (defS : S)
    (env : E) (acc : S) :
    ∀ k : ℕ, (∀ i < k, ok (env, forAux body env acc (i + 1)) = true) →
      forCappedAux body ok defS env acc k = forAux body env acc k
  | 0, _ => rfl
  | k + 1, hok => by
      simp only [forCappedAux, forAux]
      rw [forCappedAux_eq_forAux body ok defS env acc k (fun i hi => hok i (Nat.lt_succ_of_lt hi))]
      have h1 : ok (env, body (env, k, forAux body env acc k)) = true := hok k (Nat.lt_succ_self k)
      simp [h1]

/-- **Master Bounded For-Loop Theorem**:
For ANY `E, S` with `BitstringEncoding`, ANY `IsPolyTime` `body`, `limit`, `ok`,
if `limit env ≤ pT.eval (len env)` and `ok (env, s) = true → len s ≤ pS.eval (len env)`,
then `(env, acc) ↦ forCappedAux body ok defS env acc (limit env)` is `IsPolyTime`! -/
theorem forCapped_polyTime {E S : Type} [BitstringEncoding E] [BitstringEncoding S]
    (body : E × ℕ × S → S) (limit : E → ℕ) (ok : E × S → Bool) (defS : S)
    (hbody : IsPolyTime body) (hlim : IsPolyTime limit) (hok : IsPolyTime ok)
    (pT pS : Polynomial ℕ)
    (hT : ∀ env : E, limit env ≤ pT.eval (len env))
    (hS : ∀ (env : E) (s : S), ok (env, s) = true → len s ≤ pS.eval (len env)) :
    IsPolyTime (fun p : E × S => forCappedAux body ok defS p.1 p.2 (limit p.1)) := by
  let cond : (E × ℕ) × S → Bool := fun st => decide (st.1.2 < limit st.1.1)
  let step : (E × ℕ) × S → (E × ℕ) × S := fun st =>
    let raw := body (st.1.1, st.1.2, st.2)
    ((st.1.1, st.1.2 + 1), if ok (st.1.1, raw) then raw else defS)
  have hcond : IsPolyTime cond :=
    pt_lt (PT.comp PT.snd PT.fst) (PT.comp hlim (PT.comp PT.fst PT.fst))
  have hraw : IsPolyTime (fun st : (E × ℕ) × S => body (st.1.1, st.1.2, st.2)) :=
    PT.comp hbody (PT.pair (PT.comp PT.fst PT.fst) (PT.pair (PT.comp PT.snd PT.fst) PT.snd))
  have hstep : IsPolyTime step :=
    PT.pair
      (PT.pair (PT.comp PT.fst PT.fst) (pt_add (PT.comp PT.snd PT.fst) (PT.const 1)))
      (PT.ite (PT.comp hok (PT.pair (PT.comp PT.fst PT.fst) hraw)) hraw (PT.const defS))
  let G : (E × ℕ) × S → (E × ℕ) × S := fun st =>
    step^[limit st.1.1 - st.1.2] st
  have hstep_iter_fst : ∀ (st : (E × ℕ) × S) (k : ℕ),
      (step^[k] st).1 = (st.1.1, st.1.2 + k) := by
    intro st k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [step, ih, Prod.mk.injEq, true_and]
      omega
  have hstep_iter_len : ∀ (st : (E × ℕ) × S) (k : ℕ), k ≥ 1 →
      len (step^[k] st).2 ≤ pS.eval (len st.1.1) + len defS := by
    intro st k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    have heq1 : (step^[j] st).1.1 = st.1.1 := by rw [hstep_iter_fst st j]
    simp only [step, heq1]
    split_ifs with h
    · exact (hS st.1.1 _ h).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
  -- Polynomial size bound for `step^[k] st`:
  let pB : Polynomial ℕ :=
    Polynomial.C 12 * Polynomial.X + Polynomial.C 4 * pT + pS + Polynomial.C (len defS + 10)
  have hG_pt : IsPolyTime G := by
    refine PT.loop cond step hcond hstep pT pB G ?_
    intro st
    refine ⟨limit st.1.1 - st.1.2, ?_, ?_, ?_, ?_, rfl⟩
    · exact (Nat.sub_le _ _).trans ((hT st.1.1).trans (eval_poly_mono pT
        ((len_fst_le st.1).trans (len_fst_le st))))
    · intro k hk
      have hfst := hstep_iter_fst st k
      have hle_env : len st.1.1 ≤ len st := (len_fst_le st.1).trans (len_fst_le st)
      have hle_i : len st.1.2 ≤ len st := (len_snd_le st.1).trans (len_fst_le st)
      have hle_s : len st.2 ≤ len st := len_snd_le st
      have hlen_k : Nat.size k ≤ pT.eval (len st) := by
        have hk1 : k ≤ limit st.1.1 := hk.trans (Nat.sub_le _ _)
        have hk2 : k ≤ pT.eval (len st) :=
          hk1.trans ((hT st.1.1).trans (eval_poly_mono pT hle_env))
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk2
      have hlen_ik : len (st.1.2 + k) ≤ len st + pT.eval (len st) + 1 := by
        rw [len_nat]
        have := size_add_le st.1.2 k
        rw [len_nat] at hle_i
        omega
      have hlen_acc : len (step^[k] st).2 ≤ len st + pS.eval (len st) + len defS := by
        by_cases hk0 : k = 0
        · subst hk0; simp; omega
        · have h1 := hstep_iter_len st k (by omega)
          have h2 := eval_poly_mono pS hle_env
          omega
      change len (step^[k] st) ≤ pB.eval (len st)
      rw [show step^[k] st = ((step^[k] st).1, (step^[k] st).2) from rfl, len_pair, hfst, len_pair]
      simp only [pB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · intro k hk
      simp only [cond, hstep_iter_fst, decide_eq_true_eq]
      omega
    · simp only [cond, hstep_iter_fst, decide_eq_false_iff_not]
      omega
  have hzero : ∀ (env : E) (acc : S) (k : ℕ),
      (step^[k] ((env, 0), acc)).2 = forCappedAux body ok defS env acc k := by
    intro env acc k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hfst := hstep_iter_fst ((env, 0), acc) k
      simp only [step, forCappedAux, hfst, zero_add, ih]
  have hcomp : IsPolyTime (fun p : E × S => (G ((p.1, 0), p.2)).2) :=
    PT.comp PT.snd (PT.comp hG_pt (PT.pair (PT.pair PT.fst (PT.const 0)) PT.snd))
  refine of_eq hcomp fun ⟨env, acc⟩ => ?_
  simp only [G, Nat.sub_zero, hzero]

/-- Special case: capped `for`-loop with `S = ℕ` where `ok (env, raw)` is `Nat.size raw ≤ cap env`. -/
def forNatCapped {E : Type} (body : E × ℕ × ℕ → ℕ) (limit cap : E → ℕ) (env : E) (acc : ℕ) : ℕ :=
  forCappedAux body (fun p => decide (Nat.size p.2 ≤ cap p.1)) 0 env acc (limit env)

theorem forNatCapped_polyTime {E : Type} [BitstringEncoding E]
    (body : E × ℕ × ℕ → ℕ) (limit cap : E → ℕ)
    (hbody : IsPolyTime body) (hlim : IsPolyTime limit) (hcap : IsPolyTime cap)
    (pT pC : Polynomial ℕ)
    (hT : ∀ env : E, limit env ≤ pT.eval (len env))
    (hC : ∀ env : E, cap env ≤ pC.eval (len env)) :
    IsPolyTime (fun p : E × ℕ => forNatCapped body limit cap p.1 p.2) := by
  refine forCapped_polyTime body limit (fun p => decide (Nat.size p.2 ≤ cap p.1)) 0 hbody hlim
    (pt_le (pt_size PT.snd) (PT.comp hcap PT.fst)) pT pC hT ?_
  intro env s hs
  rw [len_nat]
  simp only [decide_eq_true_eq] at hs
  exact hs.trans (hC env)

end ForCapped

/-! ### Capped Shift-Left, Power-of-2, Power, `bitsPack`, `countOnes`, and `encodeDyadicP` -/

section BitTools

/-- `a * 2 ^ k`, capped at `k ≤ cap` (where `cap` is bounded by a polynomial in `len U`). -/
def shiftLeftStep (p : (ℕ × ℕ × ℕ) × ℕ × ℕ) : ℕ := 2 * p.2.2

def shiftLeftU (U cap a k : ℕ) : ℕ :=
  forNatCapped (E := ℕ × ℕ × ℕ × ℕ)
    (fun p => 2 * p.2.2)
    (fun e => min e.2.2.2 (min e.2.1 (Nat.size e.1)))
    (fun e => Nat.size e.2.2.1 + min e.2.1 (Nat.size e.1) + 1)
    (U, cap, a, k) a

/-- Even cleaner: `shiftLeftCapped (U a k)` computes `a * 2 ^ k` for any `k ≤ (Nat.size U) ^ 2`! -/
def shiftLeftSq (U a k : ℕ) : ℕ :=
  forNatCapped (E := ℕ × ℕ × ℕ)
    (fun p => 2 * p.2.2)
    (fun e => min e.2.2 (Nat.size e.1 * Nat.size e.1))
    (fun e => Nat.size e.2.1 + Nat.size e.1 * Nat.size e.1 + 1)
    (U, a, k) a

theorem shiftLeftSq_polyTime :
    IsPolyTime (fun p : ℕ × ℕ × ℕ => shiftLeftSq p.1 p.2.1 p.2.2) := by
  let E := ℕ × ℕ × ℕ
  have hU : IsPolyTime (fun e : E => e.1) := PT.fst
  have ha : IsPolyTime (fun e : E => e.2.1) := PT.comp PT.fst PT.snd
  have hk : IsPolyTime (fun e : E => e.2.2) := PT.comp PT.snd PT.snd
  have hszU : IsPolyTime (fun e : E => Nat.size e.1) := pt_size hU
  have hsq : IsPolyTime (fun e : E => Nat.size e.1 * Nat.size e.1) := pt_mul hszU hszU
  have hcore := forNatCapped_polyTime (E := E)
    (fun p => 2 * p.2.2)
    (fun e => min e.2.2 (Nat.size e.1 * Nat.size e.1))
    (fun e => Nat.size e.2.1 + Nat.size e.1 * Nat.size e.1 + 1)
    (PT.comp PT.double (PT.comp PT.snd PT.snd))
    (pt_min hk hsq)
    (pt_add (pt_add (pt_size ha) hsq) (PT.const 1))
    (Polynomial.X ^ 2)
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 1)
    (fun e => by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      exact (Nat.min_le_right _ _).trans (by rw [sq]; exact Nat.mul_le_mul h1 h1))
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      have h2 : Nat.size e.2.1 ≤ len e :=
        (nat_size_le_len e.2.1).trans ((len_fst_le e.2).trans (len_snd_le e))
      have h3 : Nat.size e.1 * Nat.size e.1 ≤ len e ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega)
  exact PT.comp hcore (PT.pair PT.id' ha)

lemma shiftLeftSq_eq (U a k : ℕ) (hk : k ≤ Nat.size U * Nat.size U) :
    shiftLeftSq U a k = a * 2 ^ k := by
  unfold shiftLeftSq forNatCapped
  dsimp only
  have hmin : min k (Nat.size U * Nat.size U) = k := min_eq_left hk
  rw [hmin]
  have hfor : ∀ i, forAux (E := ℕ × ℕ × ℕ) (fun p => 2 * p.2.2) (U, a, k) a i = a * 2 ^ i := by
    intro i; induction i with
    | zero => simp [forAux]
    | succ i ih => simp only [forAux, ih, pow_succ]; ring
  rw [forCappedAux_eq_forAux]
  · exact hfor k
  · intro i hi
    rw [hfor (i + 1)]
    simp only [decide_eq_true_eq]
    have h1 : Nat.size (a * 2 ^ (i + 1)) ≤ Nat.size a + (i + 1) := size_mul_pow a (i + 1)
    omega

/-- `a * 2 ^ k` for `k ≤ 8 * (Nat.size U) ^ 3` (sufficient for `ePack` offsets `(m+1)*n*wE`!). -/
def shiftLeftCube (U a k : ℕ) : ℕ :=
  let L := Nat.size U
  let lim := 8 * L * L * L
  forNatCapped (E := ℕ × ℕ × ℕ)
    (fun p => 2 * p.2.2)
    (fun e => min e.2.2 (8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1))
    (fun e => Nat.size e.2.1 + 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1 + 1)
    (U, a, k) a

theorem shiftLeftCube_polyTime :
    IsPolyTime (fun p : ℕ × ℕ × ℕ => shiftLeftCube p.1 p.2.1 p.2.2) := by
  let E := ℕ × ℕ × ℕ
  have hU : IsPolyTime (fun e : E => e.1) := PT.fst
  have ha : IsPolyTime (fun e : E => e.2.1) := PT.comp PT.fst PT.snd
  have hk : IsPolyTime (fun e : E => e.2.2) := PT.comp PT.snd PT.snd
  have hszU : IsPolyTime (fun e : E => Nat.size e.1) := pt_size hU
  have hcube : IsPolyTime (fun e : E => 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1) :=
    pt_mul (pt_mul (pt_mul (PT.const 8) hszU) hszU) hszU
  have hcore := forNatCapped_polyTime (E := E)
    (fun p => 2 * p.2.2)
    (fun e => min e.2.2 (8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1))
    (fun e => Nat.size e.2.1 + 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1 + 1)
    (PT.comp PT.double (PT.comp PT.snd PT.snd))
    (pt_min hk hcube)
    (pt_add (pt_add (pt_size ha) hcube) (PT.const 1))
    (Polynomial.C 8 * Polynomial.X ^ 3)
    (Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.X + Polynomial.C 1)
    (fun e => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      have h3 : 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1 ≤ 8 * len e ^ 3 := by
        calc 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1
            = 8 * (Nat.size e.1) ^ 3 := by ring
          _ ≤ 8 * len e ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 3)
      exact (Nat.min_le_right _ _).trans h3)
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      have h2 : Nat.size e.2.1 ≤ len e :=
        (nat_size_le_len e.2.1).trans ((len_fst_le e.2).trans (len_snd_le e))
      have h3 : 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1 ≤ 8 * len e ^ 3 := by
        calc 8 * Nat.size e.1 * Nat.size e.1 * Nat.size e.1
            = 8 * (Nat.size e.1) ^ 3 := by ring
          _ ≤ 8 * len e ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 3)
      omega)
  exact PT.comp hcore (PT.pair PT.id' ha)

lemma shiftLeftCube_eq (U a k : ℕ) (hk : k ≤ 8 * Nat.size U * Nat.size U * Nat.size U) :
    shiftLeftCube U a k = a * 2 ^ k := by
  unfold shiftLeftCube forNatCapped
  dsimp only
  have hmin : min k (8 * Nat.size U * Nat.size U * Nat.size U) = k := min_eq_left hk
  rw [hmin]
  have hfor : ∀ i, forAux (E := ℕ × ℕ × ℕ) (fun p => 2 * p.2.2) (U, a, k) a i = a * 2 ^ i := by
    intro i; induction i with
    | zero => simp [forAux]
    | succ i ih => simp only [forAux, ih, pow_succ]; ring
  rw [forCappedAux_eq_forAux]
  · exact hfor k
  · intro i hi
    rw [hfor (i + 1)]
    simp only [decide_eq_true_eq]
    have h1 : Nat.size (a * 2 ^ (i + 1)) ≤ Nat.size a + (i + 1) := size_mul_pow a (i + 1)
    omega

/-- `2 ^ k` for `k ≤ 8 * (Nat.size U) ^ 3`. -/
def pow2Cube (U k : ℕ) : ℕ := shiftLeftCube U 1 k

theorem pow2Cube_polyTime : IsPolyTime (fun p : ℕ × ℕ => pow2Cube p.1 p.2) :=
  PT.comp shiftLeftCube_polyTime (PT.pair PT.fst (PT.pair (PT.const 1) PT.snd))

lemma pow2Cube_eq (U k : ℕ) (hk : k ≤ 8 * Nat.size U * Nat.size U * Nat.size U) :
    pow2Cube U k = 2 ^ k := by
  unfold pow2Cube; rw [shiftLeftCube_eq U 1 k hk, one_mul]

/-- `a ^ m` for `m ≤ Nat.size U` and `Nat.size (a ^ i) ≤ 8 * (Nat.size U)^2`. -/
def powU (U a m : ℕ) : ℕ :=
  forNatCapped (E := ℕ × ℕ × ℕ)
    (fun p => p.2.2 * p.1.2.1)
    (fun e => min e.2.2 (Nat.size e.1))
    (fun e => 8 * Nat.size e.1 * Nat.size e.1)
    (U, a, m) 1

theorem powU_polyTime : IsPolyTime (fun p : ℕ × ℕ × ℕ => powU p.1 p.2.1 p.2.2) := by
  let E := ℕ × ℕ × ℕ
  have hU : IsPolyTime (fun e : E => e.1) := PT.fst
  have ha : IsPolyTime (fun e : E => e.2.1) := PT.comp PT.fst PT.snd
  have hm : IsPolyTime (fun e : E => e.2.2) := PT.comp PT.snd PT.snd
  have hszU : IsPolyTime (fun e : E => Nat.size e.1) := pt_size hU
  have hcap : IsPolyTime (fun e : E => 8 * Nat.size e.1 * Nat.size e.1) :=
    pt_mul (pt_mul (PT.const 8) hszU) hszU
  have hcore := forNatCapped_polyTime (E := E)
    (fun p => p.2.2 * p.1.2.1)
    (fun e => min e.2.2 (Nat.size e.1))
    (fun e => 8 * Nat.size e.1 * Nat.size e.1)
    (pt_mul (PT.comp PT.snd PT.snd) (PT.comp PT.fst (PT.comp PT.snd PT.fst)))
    (pt_min hm hszU)
    hcap
    Polynomial.X
    (Polynomial.C 8 * Polynomial.X ^ 2)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((nat_size_le_len e.1).trans (len_fst_le e)))
    (fun e => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      calc 8 * Nat.size e.1 * Nat.size e.1 = 8 * (Nat.size e.1) ^ 2 := by ring
        _ ≤ 8 * len e ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 2))
  exact PT.comp hcore (PT.pair PT.id' (PT.const 1))

lemma powU_eq (U a m : ℕ) (hm : m ≤ Nat.size U) (hsz : m * Nat.size a ≤ 8 * Nat.size U * Nat.size U) :
    powU U a m = a ^ m := by
  unfold powU forNatCapped
  dsimp only
  rw [min_eq_left hm]
  have hfor : ∀ i, forAux (E := ℕ × ℕ × ℕ) (fun p => p.2.2 * p.1.2.1) (U, a, m) 1 i = a ^ i := by
    intro i; induction i with
    | zero => simp [forAux]
    | succ i ih => simp only [forAux, ih, pow_succ]
  rw [forCappedAux_eq_forAux]
  · exact hfor m
  · intro i hi
    rw [hfor (i + 1)]
    simp only [decide_eq_true_eq]
    have hpow_sz : Nat.size (a ^ (i + 1)) ≤ (i + 1) * Nat.size a := by
      rw [Nat.size_le, mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_size_self a) (by omega)
    have hle : (i + 1) * Nat.size a ≤ m * Nat.size a := Nat.mul_le_mul_right _ hi
    omega

/-- Pack `bits : List Bool` into `2 ^ bits.length + decodeNat bits` in polytime. -/
def bitsPack (bits : List Bool) : ℕ :=
  2 ^ bits.length + decodeNat bits

theorem bitsPack_polyTime : IsPolyTime bitsPack := by
  -- Phase 1: reverse `bits` into `rev : List Bool` via `PT.loop`
  let cond1 : List Bool × List Bool → Bool := fun p => !p.1.isEmpty
  let step1 : List Bool × List Bool → List Bool × List Bool := fun p =>
    (p.1.tail, p.1.head?.getD false :: p.2)
  have hc1 : IsPolyTime cond1 := pt_not (pt_listIsEmpty PT.fst)
  have hs1 : IsPolyTime step1 :=
    PT.pair (pt_listTail PT.fst) (pt_listCons (pt_listHead PT.fst) PT.snd)
  have hrev_iter : ∀ (l acc : List Bool),
      step1^[l.length] (l, acc) = ([], l.reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b t ih =>
      intro acc
      simp only [List.length_cons, Function.iterate_succ_apply]
      change step1^[t.length] (t, b :: acc) = ([], (b :: t).reverse ++ acc)
      rw [ih (b :: acc), List.reverse_cons, List.append_assoc]; rfl
  have hrev_step_len : ∀ (p : List Bool × List Bool) (k : ℕ), k ≤ p.1.length →
      (step1^[k] p).1.length = p.1.length - k ∧ (step1^[k] p).2.length = p.2.length + k := by
    intro p k
    induction k generalizing p with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply]
      rcases p with ⟨l, acc⟩
      cases l with
      | nil => simp at hk
      | cons b t =>
        dsimp only at hk ⊢
        simp only [List.length_cons] at hk ⊢
        have := ih (t, b :: acc) (by dsimp only; omega)
        simpa [step1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hrev_pt : IsPolyTime (fun p : List Bool × List Bool => (([] : List Bool), p.1.reverse ++ p.2)) := by
    refine PT.loop cond1 step1 hc1 hs1 Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) _ ?_
    intro p
    refine ⟨p.1.length, ?_, ?_, ?_, ?_, (hrev_iter p.1 p.2).symm⟩
    · simp only [Polynomial.eval_X]
      exact len_fst_le p
    · intro k hk
      obtain ⟨h1, h2⟩ := hrev_step_len p k hk
      change len (step1^[k] p) ≤ _
      rw [show step1^[k] p = ((step1^[k] p).1, (step1^[k] p).2) from rfl, len_pair, len_list, len_list, h1, h2]
      have hp : (BitstringEncoding.bitEncode p).length = 2 * p.1.length + 1 + p.2.length := by
        rcases p with ⟨l1, l2⟩; exact len_pair l1 l2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · intro k hk
      obtain ⟨h1, _⟩ := hrev_step_len p k (Nat.le_of_lt hk)
      have hne : (step1^[k] p).1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases h : (step1^[k] p).1 with
      | nil => exact absurd h hne
      | cons _ _ => simp [cond1, h]
    · rw [hrev_iter]; simp [cond1]
  have hrev : IsPolyTime (fun l : List Bool => l.reverse) := by
    refine of_eq (PT.comp PT.snd (PT.comp hrev_pt (PT.pair PT.id' (PT.const ([] : List Bool))))) fun l => by simp
  -- Phase 2: fold reversed bits into `acc := 2 * acc + (if b then 1 else 0)` starting from `1`
  let cond2 : List Bool × ℕ → Bool := fun p => !p.1.isEmpty
  let step2 : List Bool × ℕ → List Bool × ℕ := fun p =>
    (p.1.tail, if p.1.head?.getD false then 2 * p.2 + 1 else 2 * p.2)
  have hc2 : IsPolyTime cond2 := pt_not (pt_listIsEmpty PT.fst)
  have hs2 : IsPolyTime step2 := by
    have hFst : IsPolyTime (fun p : List Bool × ℕ => p.1) := PT.fst
    have hSnd : IsPolyTime (fun p : List Bool × ℕ => p.2) := PT.snd
    have hd : IsPolyTime (fun p : List Bool × ℕ => 2 * p.2) := PT.comp PT.double hSnd
    have hds : IsPolyTime (fun p : List Bool × ℕ => 2 * p.2 + 1) := pt_add hd (PT.const 1)
    exact PT.pair (pt_listTail hFst) (PT.ite (pt_listHead hFst) hds hd)
  have hfold_iter : ∀ (l : List Bool) (acc : ℕ),
      step2^[l.length] (l, acc) = ([], acc * 2 ^ l.length + decodeNat l.reverse) := by
    intro l
    induction l with
    | nil => intro acc; simp [decodeNat]
    | cons b t ih =>
      intro acc
      simp only [List.length_cons, Function.iterate_succ_apply]
      change step2^[t.length] (t, if b then 2 * acc + 1 else 2 * acc) = _
      rw [ih]
      have hdn : decodeNat (b :: t).reverse = decodeNat t.reverse + (if b then 1 else 0) * 2 ^ t.length := by
        have happ : ∀ (u v : List Bool), decodeNat (u ++ v) = decodeNat u + decodeNat v * 2 ^ u.length := by
          intro u; induction u with
          | nil => intro v; simp [decodeNat]
          | cons c cs ihu =>
            intro v; simp only [List.cons_append, decodeNat, List.length_cons, ihu v, pow_succ']; ring
        rw [List.reverse_cons, happ, List.length_reverse]
        simp [decodeNat]
      rw [hdn, pow_succ']
      cases b <;> simp <;> ring
  have hfold_step_len : ∀ (p : List Bool × ℕ) (k : ℕ), k ≤ p.1.length →
      (step2^[k] p).1.length = p.1.length - k ∧
      Nat.size (step2^[k] p).2 ≤ Nat.size p.2 + k := by
    intro p k
    induction k generalizing p with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply]
      rcases p with ⟨l, acc⟩
      cases l with
      | nil => simp at hk
      | cons b t =>
        have hst : step2 (b :: t, acc) = (t, if b = true then 2 * acc + 1 else 2 * acc) := by
          cases b <;> rfl
        rw [hst]
        simp only [List.length_cons] at hk ⊢
        have ⟨h1, h2⟩ := ih (t, if b = true then 2 * acc + 1 else 2 * acc) (by dsimp only; omega)
        dsimp only at h1 h2
        have hsz : Nat.size (if b = true then 2 * acc + 1 else 2 * acc) ≤ Nat.size acc + 1 := by
          rw [Nat.size_le, pow_succ']
          have := Nat.lt_size_self acc
          cases b <;> simp <;> omega
        exact ⟨by omega, by omega⟩
  have hfold_pt : IsPolyTime (fun p : List Bool × ℕ => (([] : List Bool), p.2 * 2 ^ p.1.length + decodeNat p.1.reverse)) := by
    refine PT.loop cond2 step2 hc2 hs2 Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) _ ?_
    intro p
    refine ⟨p.1.length, ?_, ?_, ?_, ?_, (hfold_iter p.1 p.2).symm⟩
    · simp only [Polynomial.eval_X]; exact len_fst_le p
    · intro k hk
      obtain ⟨h1, h2⟩ := hfold_step_len p k hk
      change len (step2^[k] p) ≤ _
      rw [show step2^[k] p = ((step2^[k] p).1, (step2^[k] p).2) from rfl, len_pair, len_list, len_nat, h1]
      have hp : (BitstringEncoding.bitEncode p).length = 2 * p.1.length + 1 + Nat.size p.2 := by
        rcases p with ⟨l1, n2⟩; exact (len_pair l1 n2).trans (by rw [len_list, len_nat])
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · intro k hk
      obtain ⟨h1, _⟩ := hfold_step_len p k (Nat.le_of_lt hk)
      have hne : (step2^[k] p).1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases h : (step2^[k] p).1 with
      | nil => exact absurd h hne
      | cons _ _ => simp [cond2, h]
    · rw [hfold_iter]; simp [cond2]
  have hcomp := PT.comp (g := Prod.snd) PT.snd (PT.comp hfold_pt (PT.pair hrev (PT.const (α := List Bool) 1)))
  refine of_eq hcomp fun bits => ?_
  simp [bitsPack]

lemma decodeNat_lt_two_pow (bits : List Bool) : decodeNat bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [decodeNat]
  | cons b t ih =>
    simp only [decodeNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsPack_size (bits : List Bool) : Nat.size (bitsPack bits) = bits.length + 1 := by
  unfold bitsPack
  have hlt := decodeNat_lt_two_pow bits
  have hle : Nat.size (2 ^ bits.length + decodeNat bits) ≤ bits.length + 1 := by
    rw [Nat.size_le, pow_succ]; omega
  have hge : bits.length < Nat.size (2 ^ bits.length + decodeNat bits) := by
    rw [Nat.lt_size]; omega
  omega

lemma bitsPack_testBit (bits : List Bool) (i : ℕ) (hi : i < bits.length) :
    (bitsPack bits).testBit i = bits[i] := by
  have hdn : ∀ (l : List Bool) (k : ℕ), (decodeNat l).testBit k = if h : k < l.length then l[k] else false := by
    intro l
    induction l with
    | nil => intro k; simp [decodeNat]
    | cons b t ih =>
      intro k
      cases k with
      | zero =>
        simp only [decodeNat, Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero]
        cases b <;> simp
      | succ k =>
        simp only [decodeNat, Nat.testBit_succ, List.length_cons, Nat.add_lt_add_iff_right,
          List.getElem_cons_succ]
        have hdiv : ((if b then 1 else 0) + 2 * decodeNat t) / 2 = decodeNat t := by
          cases b <;> simp <;> omega
        rw [hdiv, ih k]
  unfold bitsPack
  have hpow : 2 ^ bits.length = 2 ^ (bits.length - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have heven : 2 ∣ 2 ^ (bits.length - i) := dvd_pow_self 2 (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity)]
  obtain ⟨c, hc⟩ := heven
  rw [hc, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, hdn bits i]
  simp [hi]

/-- Count consecutive `true` bits of `U` starting at `off`, scanning up to `Nat.size U` steps. -/
def countOnes (U off : ℕ) : ℕ :=
  (forCappedAux (E := ℕ × ℕ) (S := Bool × ℕ)
    (fun p => if !p.2.2.1 && p.1.1.testBit (p.1.2 + p.2.1)
              then (false, p.2.2.2 + 1)
              else (true, p.2.2.2))
    (fun p => decide (Nat.size p.2.2 ≤ Nat.size p.1.1 + 1))
    (true, 0)
    (U, off) (false, 0) (Nat.size U)).2

theorem countOnes_polyTime : IsPolyTime (fun p : ℕ × ℕ => countOnes p.1 p.2) := by
  let E := ℕ × ℕ
  let S := Bool × ℕ
  let body : E × ℕ × S → S := fun p =>
    if !p.2.2.1 && p.1.1.testBit (p.1.2 + p.2.1)
    then (false, p.2.2.2 + 1)
    else (true, p.2.2.2)
  let ok : E × S → Bool := fun p => decide (Nat.size p.2.2 ≤ Nat.size p.1.1 + 1)
  have hbody : IsPolyTime body :=
    PT.ite
      (pt_and (pt_not (PT.comp PT.fst (PT.comp PT.snd PT.snd)))
        (pt_testBit (PT.comp PT.fst PT.fst) (pt_add (PT.comp PT.snd PT.fst) (PT.comp PT.fst PT.snd))))
      (PT.pair (PT.const false) (pt_add (PT.comp PT.snd (PT.comp PT.snd PT.snd)) (PT.const 1)))
      (PT.pair (PT.const true) (PT.comp PT.snd (PT.comp PT.snd PT.snd)))
  have hok : IsPolyTime ok :=
    pt_le (pt_size (PT.comp PT.snd PT.snd)) (pt_add (pt_size (PT.comp PT.fst PT.fst)) (PT.const 1))
  have hcore := forCapped_polyTime body (fun e : E => Nat.size e.1) ok (true, 0) hbody
    (pt_size PT.fst) hok Polynomial.X (Polynomial.X + Polynomial.C 4)
    (fun e => by simp only [Polynomial.eval_X]; exact (nat_size_le_len e.1).trans (len_fst_le e))
    (fun e s hs => by
      simp only [ok, decide_eq_true_eq] at hs
      rw [show s = (s.1, s.2) from rfl, len_pair, len_bool, len_nat]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  exact PT.comp PT.snd (PT.comp hcore (PT.pair PT.id' (PT.const (false, 0))))

lemma countOnes_unary (bits : List Bool) (off n : ℕ)
    (hlen : off + n + 1 ≤ bits.length)
    (h1 : ∀ i (hi : i < n), bits[off + i]'(by omega) = true)
    (h0 : bits[off + n]'(by omega) = false) :
    countOnes (bitsPack bits) off = n := by
  set U := bitsPack bits
  have hsz : Nat.size U = bits.length + 1 := bitsPack_size bits
  let body : (ℕ × ℕ) × ℕ × (Bool × ℕ) → Bool × ℕ := fun p =>
    if !p.2.2.1 && p.1.1.testBit (p.1.2 + p.2.1)
    then (false, p.2.2.2 + 1)
    else (true, p.2.2.2)
  have hfor : ∀ k ≤ Nat.size U,
      forAux body (U, off) (false, 0) k = (decide (n < k), min k n) := by
    intro k
    induction k with
    | zero => intro _; simp [forAux]
    | succ k ih =>
      intro hk
      rw [forAux, ih (by omega)]
      by_cases hkn : k < n
      · have hnot : ¬ n < k := by omega
        have hnot1 : ¬ n < k + 1 := by omega
        have htb : U.testBit (off + k) = true := by
          rw [bitsPack_testBit bits (off + k) (by omega)]
          exact h1 k hkn
        simp only [body, hnot, decide_false, Bool.not_false, htb, Bool.and_self, ↓reduceIte,
          hnot1]
        congr 1; omega
      · by_cases hkeq : k = n
        · subst hkeq
          have htb : U.testBit (off + k) = false := by
            rw [bitsPack_testBit bits (off + k) (by omega)]
            exact h0
          simp only [body, lt_irrefl, decide_false, Bool.not_false, htb, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self, decide_true]
          congr 1; omega
        · have hgt : n < k := by omega
          have hgt1 : n < k + 1 := by omega
          simp only [body, hgt, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, hgt1]
          congr 1; omega
  unfold countOnes
  rw [forCappedAux_eq_forAux]
  · rw [hfor (Nat.size U) le_rfl]
    dsimp only; omega
  · intro i hi
    rw [hfor (i + 1) hi]
    simp only [decide_eq_true_eq]
    have hle : min (i + 1) n ≤ Nat.size U := by omega
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hle.trans (Nat.le_succ _))

/-- Polytime encoding of `encodeDyadic e a = unary e ++ Nat.bits a` given unary clock `U`
with `e ≤ 10 * Nat.size U`. -/
def encodeDyadicP (U e a : ℕ) : List Bool :=
  let bitsA : List Bool :=
    forCappedAux (E := ℕ × ℕ) (S := List Bool)
      (fun p => p.1.2.testBit (Nat.size p.1.2 - 1 - p.2.1) :: p.2.2)
      (fun p => decide (p.2.length ≤ Nat.size p.1.2 + 1))
      []
      (U, a) [] (Nat.size a)
  forCappedAux (E := ℕ × ℕ × ℕ) (S := List Bool)
    (fun p => true :: p.2.2)
    (fun p => decide (p.2.length ≤ 10 * Nat.size p.1.1 + Nat.size p.1.2.2 + 2))
    []
    (U, e, a) (false :: bitsA) (min e (10 * Nat.size U))

/-- Helper: list-length in polytime via `PT.loop`. -/
theorem listLen_polyTime : IsPolyTime (fun l : List Bool => l.length) := by
  let cond : List Bool × ℕ → Bool := fun p => !p.1.isEmpty
  let step : List Bool × ℕ → List Bool × ℕ := fun p => (p.1.tail, p.2 + 1)
  have hc : IsPolyTime cond := pt_not (pt_listIsEmpty PT.fst)
  have hs : IsPolyTime step := PT.pair (pt_listTail PT.fst) (pt_add PT.snd (PT.const 1))
  have hiter : ∀ (l : List Bool) (acc : ℕ), step^[l.length] (l, acc) = ([], acc + l.length) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons b t ih =>
      intro acc
      simp only [List.length_cons, Function.iterate_succ_apply]
      change step^[t.length] (t, acc + 1) = ([], acc + (t.length + 1))
      rw [ih]; ring_nf
  have hstep_len : ∀ (p : List Bool × ℕ) (k : ℕ), k ≤ p.1.length →
      (step^[k] p).1.length = p.1.length - k ∧ (step^[k] p).2 = p.2 + k := by
    intro p k; induction k generalizing p with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Function.iterate_succ_apply]
      rcases p with ⟨l, acc⟩; cases l with
      | nil => simp at hk
      | cons b t =>
        change (step^[k] (t, acc + 1)).1.length = (t.length + 1) - (k + 1) ∧
          (step^[k] (t, acc + 1)).2 = acc + (k + 1)
        dsimp only at hk
        simp only [List.length_cons] at hk
        have hih := ih (t, acc + 1) (by dsimp only; omega)
        dsimp only at hih
        exact ⟨by omega, by omega⟩
  have hloop : IsPolyTime (fun p : List Bool × ℕ => (([] : List Bool), p.2 + p.1.length)) := by
    refine PT.loop cond step hc hs Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) _ ?_
    intro p
    refine ⟨p.1.length, ?_, ?_, ?_, ?_, (hiter p.1 p.2).symm⟩
    · simp only [Polynomial.eval_X]; exact len_fst_le p
    · intro k hk
      obtain ⟨h1, h2⟩ := hstep_len p k hk
      change len (step^[k] p) ≤ _
      rw [show step^[k] p = ((step^[k] p).1, (step^[k] p).2) from rfl, len_pair, len_list, len_nat, h1, h2]
      have hp : (BitstringEncoding.bitEncode p).length = 2 * p.1.length + 1 + Nat.size p.2 := by
        rcases p with ⟨l1, n2⟩; exact (len_pair l1 n2).trans (by rw [len_list, len_nat])
      have hsz : Nat.size (p.2 + k) ≤ Nat.size p.2 + k + 1 := by
        have := size_add_le p.2 k
        have hk' : Nat.size k ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · intro k hk
      obtain ⟨h1, _⟩ := hstep_len p k (Nat.le_of_lt hk)
      have hne : (step^[k] p).1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases h : (step^[k] p).1 with
      | nil => exact absurd h hne
      | cons _ _ => simp [cond, h]
    · rw [hiter]; simp [cond]
  refine of_eq (PT.comp PT.snd (PT.comp hloop (PT.pair PT.id' (PT.const 0)))) fun l => by simp

theorem encodeDyadicP_polyTime :
    IsPolyTime (fun p : ℕ × ℕ × ℕ => encodeDyadicP p.1 p.2.1 p.2.2) := by
  -- Step 1: `bitsA`
  let body1 : (ℕ × ℕ) × ℕ × List Bool → List Bool := fun p =>
    p.1.2.testBit (Nat.size p.1.2 - 1 - p.2.1) :: p.2.2
  let ok1 : (ℕ × ℕ) × List Bool → Bool := fun p => decide (p.2.length ≤ Nat.size p.1.2 + 1)
  have hbitsA_core := forCapped_polyTime body1 (fun e : ℕ × ℕ => Nat.size e.2) ok1 []
    (pt_listCons
      (pt_testBit (PT.comp PT.snd PT.fst)
        (pt_sub (pt_sub (pt_size (PT.comp PT.snd PT.fst)) (PT.const 1)) (PT.comp PT.fst PT.snd)))
      (PT.comp PT.snd PT.snd))
    (pt_size PT.snd)
    (pt_le (PT.comp listLen_polyTime PT.snd) (pt_add (pt_size (PT.comp PT.snd PT.fst)) (PT.const 1)))
    Polynomial.X (Polynomial.X + Polynomial.C 1)
    (fun e => by simp only [Polynomial.eval_X]; exact (nat_size_le_len e.2).trans (len_snd_le e))
    (fun e s hs => by
      simp only [ok1, decide_eq_true_eq] at hs
      rw [len_list]
      have h1 : Nat.size e.2 ≤ len e := (nat_size_le_len e.2).trans (len_snd_le e)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega)
  have hbitsA : IsPolyTime (fun p : ℕ × ℕ × ℕ =>
      forCappedAux body1 ok1 [] (p.1, p.2.2) [] (Nat.size p.2.2)) :=
    PT.comp hbitsA_core (PT.pair (PT.pair PT.fst (PT.comp PT.snd PT.snd)) (PT.const []))
  -- Step 2: prepend `min e (10 * Nat.size U)` copies of `true` onto `false :: bitsA`
  let E2 := ℕ × ℕ × ℕ
  let body2 : E2 × ℕ × List Bool → List Bool := fun p => true :: p.2.2
  let lim2 : E2 → ℕ := fun e => min e.2.1 (10 * Nat.size e.1)
  let ok2 : E2 × List Bool → Bool := fun p =>
    decide (p.2.length ≤ 10 * Nat.size p.1.1 + Nat.size p.1.2.2 + 2)
  have hstep2 := forCapped_polyTime body2 lim2 ok2 []
    (pt_listCons (PT.const true) (PT.comp PT.snd PT.snd))
    (pt_min (PT.comp PT.fst PT.snd) (pt_mul (PT.const 10) (pt_size PT.fst)))
    (pt_le (PT.comp listLen_polyTime PT.snd)
      (pt_add (pt_add (pt_mul (PT.const 10) (pt_size (PT.comp PT.fst PT.fst)))
        (pt_size (PT.comp PT.snd (PT.comp PT.snd PT.fst)))) (PT.const 2)))
    (Polynomial.C 10 * Polynomial.X) (Polynomial.C 11 * Polynomial.X + Polynomial.C 2)
    (fun e => by
      simp only [lim2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      exact (Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 10 h1))
    (fun e s hs => by
      simp only [ok2, decide_eq_true_eq] at hs
      rw [len_list]
      have h1 : Nat.size e.1 ≤ len e := (nat_size_le_len e.1).trans (len_fst_le e)
      have h2 : Nat.size e.2.2 ≤ len e :=
        (nat_size_le_len e.2.2).trans ((len_snd_le e.2).trans (len_snd_le e))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  exact PT.comp hstep2 (PT.pair PT.id' (pt_listCons (PT.const false) hbitsA))

lemma bits_eq_ofFn_testBit (a : ℕ) :
    Nat.bits a = List.ofFn (fun i : Fin (Nat.size a) => a.testBit i.1) := by
  induction a using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [Nat.bit]
    · have hne : Nat.bit b n ≠ 0 := by cases b <;> simp [Nat.bit] at h ⊢ <;> omega
      have hsz : Nat.size (Nat.bit b n) = Nat.size n + 1 := Nat.size_bit hne
      have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn0 => h ⟨rfl, hn0⟩
          simpa [Nat.bit] using Nat.bit0_bits n hn
        · simpa [Nat.bit] using Nat.bit1_bits n
      rw [hbits, ih]
      refine List.ext_getElem (by simp [hsz]) fun i hi1 hi2 => ?_
      simp only [List.length_cons, List.length_ofFn] at hi1 hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_ofFn, Nat.testBit_zero]
        cases b <;> simp [Nat.bit]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, Nat.testBit_succ]
        have hdiv : Nat.bit b n / 2 = n := by cases b <;> simp [Nat.bit] <;> omega
        rw [hdiv]

lemma encodeDyadicP_eq (U e a : ℕ) (he : e ≤ 10 * Nat.size U) :
    encodeDyadicP U e a = encodeDyadic e a := by
  unfold encodeDyadicP encodeDyadic unary
  rw [min_eq_left he]
  -- Phase 1: `bitsA = Nat.bits a`
  let body1 : (ℕ × ℕ) × ℕ × List Bool → List Bool := fun p =>
    p.1.2.testBit (Nat.size p.1.2 - 1 - p.2.1) :: p.2.2
  have hfor1 : ∀ k ≤ Nat.size a,
      forAux body1 (U, a) [] k = List.ofFn (fun i : Fin k => a.testBit (Nat.size a - k + i.1)) := by
    intro k
    induction k with
    | zero => intro _; simp [forAux]
    | succ k ih =>
      intro hk
      rw [forAux, ih (by omega)]
      simp only [body1]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.length_cons, List.length_ofFn] at hi1 hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_ofFn]
        congr 1; omega
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        congr 1; omega
  have hbitsA : forCappedAux body1 (fun p => decide (p.2.length ≤ Nat.size p.1.2 + 1)) [] (U, a) [] (Nat.size a) =
      Nat.bits a := by
    rw [forCappedAux_eq_forAux]
    · rw [hfor1 (Nat.size a) le_rfl, bits_eq_ofFn_testBit]
      congr 1; funext i; simp
    · intro i hi
      rw [hfor1 (i + 1) hi]
      simp only [decide_eq_true_eq, List.length_ofFn]; omega
  rw [hbitsA]
  -- Phase 2: prepend `e` copies of `true` onto `false :: Nat.bits a`
  let body2 : (ℕ × ℕ × ℕ) × ℕ × List Bool → List Bool := fun p => true :: p.2.2
  have hfor2 : ∀ k, forAux body2 (U, e, a) (false :: Nat.bits a) k =
      List.replicate k true ++ (false :: Nat.bits a) := by
    intro k
    induction k with
    | zero => simp [forAux]
    | succ k ih => simp [forAux, body2, ih, List.replicate_succ]
  rw [forCappedAux_eq_forAux]
  · rw [hfor2 e]; simp [List.append_assoc]
  · intro i hi
    rw [hfor2 (i + 1)]
    simp only [decide_eq_true_eq, List.length_append, List.length_replicate, List.length_cons]
    have hblen : (Nat.bits a).length = Nat.size a := Nat.size_eq_bits_len a
    omega

end BitTools

/-! ### Generic Polytime Order-Statistic Median (`finMedianP`) -/

section FinMedianPoly

/-- Generic polytime median over `i = 0, ..., 2 * hFn env` computing `finMedian (fun i => valFn (env, i.1))`. -/
def finMedianCountsBody {E : Type} (valFn : E × ℕ → ℕ) (q : (E × ℕ) × ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
  let vj := valFn (q.1.1, q.2.1)
  (if decide (vj < q.1.2) then q.2.2.1 + 1 else q.2.2.1,
   if decide (vj ≤ q.1.2) then q.2.2.2 + 1 else q.2.2.2)

def finMedianCountsOk {E : Type} (hFn : E → ℕ) (q : (E × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (Nat.size q.2.1 ≤ Nat.size (2 * hFn q.1.1 + 1) + 1) &&
  decide (Nat.size q.2.2 ≤ Nat.size (2 * hFn q.1.1 + 1) + 1)

def finMedianCounts {E : Type} (hFn : E → ℕ) (valFn : E × ℕ → ℕ) (env : E) (vi : ℕ) : ℕ × ℕ :=
  forCappedAux (E := E × ℕ) (S := ℕ × ℕ)
    (finMedianCountsBody valFn) (finMedianCountsOk hFn) (0, 0) (env, vi) (0, 0) (2 * hFn env + 1)

def finMedianBody {E : Type} (hFn : E → ℕ) (valFn : E × ℕ → ℕ) (p : E × ℕ × (Bool × ℕ)) : Bool × ℕ :=
  if p.2.2.1 then p.2.2
  else
    let vi := valFn (p.1, p.2.1)
    let c := finMedianCounts hFn valFn p.1 vi
    if decide (c.1 ≤ hFn p.1) && decide (hFn p.1 + 1 ≤ c.2) then (true, vi)
    else (false, 0)

def finMedianOk {E : Type} (valCap : E → ℕ) (p : E × (Bool × ℕ)) : Bool :=
  decide (Nat.size p.2.2 ≤ valCap p.1)

def finMedianP {E : Type} (hFn valCap : E → ℕ) (valFn : E × ℕ → ℕ) (env : E) : ℕ :=
  (forCappedAux (E := E) (S := Bool × ℕ)
    (finMedianBody hFn valFn) (finMedianOk valCap) (false, 0) env (false, 0) (2 * hFn env + 1)).2

theorem finMedianCounts_polyTime {E : Type} [BitstringEncoding E]
    (hFn : E → ℕ) (valFn : E × ℕ → ℕ)
    (hh : IsPolyTime hFn) (hval : IsPolyTime valFn)
    (pH : Polynomial ℕ) (hH : ∀ env : E, hFn env ≤ pH.eval (len env)) :
    IsPolyTime (fun p : E × ℕ => finMedianCounts hFn valFn p.1 p.2) := by
  let E1 := E × ℕ
  have hq0 : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q) := PT.id'
  have hqE1 : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q.1) := PT.comp PT.fst hq0
  have hqSnd : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q.2) := PT.comp PT.snd hq0
  have hvj : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => valFn (q.1.1, q.2.1)) :=
    PT.comp hval (PT.pair (PT.comp PT.fst hqE1) (PT.comp PT.fst hqSnd))
  have hvi1 : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q.1.2) := PT.comp PT.snd hqE1
  have hc1 : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q.2.2.1) := PT.comp PT.fst (PT.comp PT.snd hqSnd)
  have hc2 : IsPolyTime (fun q : E1 × ℕ × (ℕ × ℕ) => q.2.2.2) := PT.comp PT.snd (PT.comp PT.snd hqSnd)
  have hbody1 : IsPolyTime (finMedianCountsBody valFn) :=
    PT.pair
      (PT.ite (pt_lt hvj hvi1) (pt_add hc1 (PT.const 1)) hc1)
      (PT.ite (pt_le hvj hvi1) (pt_add hc2 (PT.const 1)) hc2)
  have hlim1 : IsPolyTime (fun e : E1 => 2 * hFn e.1 + 1) :=
    pt_add (PT.comp PT.double (PT.comp hh PT.fst)) (PT.const 1)
  have hok0 : IsPolyTime (fun q : E1 × (ℕ × ℕ) => q) := PT.id'
  have hlim1_sz : IsPolyTime (fun q : E1 × (ℕ × ℕ) => Nat.size (2 * hFn q.1.1 + 1) + 1) :=
    pt_add (pt_size (pt_add (PT.comp PT.double (PT.comp hh (PT.comp PT.fst (PT.comp PT.fst hok0)))) (PT.const 1))) (PT.const 1)
  have hok1 : IsPolyTime (finMedianCountsOk hFn) :=
    pt_and
      (pt_le (pt_size (PT.comp PT.fst (PT.comp PT.snd hok0))) hlim1_sz)
      (pt_le (pt_size (PT.comp PT.snd (PT.comp PT.snd hok0))) hlim1_sz)
  have hcounts_core := forCapped_polyTime (finMedianCountsBody valFn) (fun e : E1 => 2 * hFn e.1 + 1)
    (finMedianCountsOk hFn) (0, 0) hbody1 hlim1 hok1
    (Polynomial.C 2 * pH + Polynomial.C 1) (Polynomial.C 6 * pH + Polynomial.C 10)
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have := (hH e.1).trans (eval_poly_mono pH (len_fst_le e))
      omega)
    (fun e s hs => by
      rcases s with ⟨s1, s2⟩
      simp only [finMedianCountsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [len_pair, len_nat]
      have h1 : Nat.size (2 * hFn e.1 + 1) ≤ 2 * hFn e.1 + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 := (hH e.1).trans (eval_poly_mono pH (len_fst_le e))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega)
  have h := PT.comp hcounts_core (PT.pair PT.id' (PT.const (0, 0)))
  exact of_eq h fun p => rfl

theorem finMedianBody_polyTime {E : Type} [BitstringEncoding E]
    (hFn : E → ℕ) (valFn : E × ℕ → ℕ) (countsFn : E × ℕ → ℕ × ℕ)
    (hh : IsPolyTime hFn) (hval : IsPolyTime valFn) (hcounts : IsPolyTime countsFn) :
    IsPolyTime (fun p : E × ℕ × (Bool × ℕ) =>
      if p.2.2.1 then p.2.2
      else
        let vi := valFn (p.1, p.2.1)
        let c := countsFn (p.1, vi)
        if decide (c.1 ≤ hFn p.1) && decide (hFn p.1 + 1 ≤ c.2) then (true, vi)
        else (false, 0)) := by
  let D := E × ℕ × (Bool × ℕ)
  have hp0 : IsPolyTime (fun p : D => p) := PT.id'
  have hpE : IsPolyTime (fun p : D => p.1) := PT.comp PT.fst hp0
  have hpSnd : IsPolyTime (fun p : D => p.2) := PT.comp PT.snd hp0
  have hpState : IsPolyTime (fun p : D => p.2.2) := PT.comp PT.snd hpSnd
  have hpFlag : IsPolyTime (fun p : D => p.2.2.1) := PT.comp PT.fst hpState
  have hvi : IsPolyTime (fun p : D => valFn (p.1, p.2.1)) :=
    PT.comp hval (PT.pair hpE (PT.comp PT.fst hpSnd))
  have hc : IsPolyTime (fun p : D => countsFn (p.1, valFn (p.1, p.2.1))) :=
    PT.comp hcounts (PT.pair hpE hvi)
  have hh_p : IsPolyTime (fun p : D => hFn p.1) := PT.comp hh hpE
  have hcond : IsPolyTime (fun p : D =>
      decide ((countsFn (p.1, valFn (p.1, p.2.1))).1 ≤ hFn p.1) &&
      decide (hFn p.1 + 1 ≤ (countsFn (p.1, valFn (p.1, p.2.1))).2)) :=
    pt_and (pt_le (PT.comp PT.fst hc) hh_p) (pt_le (pt_add hh_p (PT.const (α := D) 1)) (PT.comp PT.snd hc))
  have hinner : IsPolyTime (fun p : D =>
      if decide ((countsFn (p.1, valFn (p.1, p.2.1))).1 ≤ hFn p.1) &&
         decide (hFn p.1 + 1 ≤ (countsFn (p.1, valFn (p.1, p.2.1))).2)
      then (true, valFn (p.1, p.2.1)) else (false, 0)) :=
    PT.ite hcond (PT.pair (PT.const (α := D) true) hvi) (PT.const (α := D) (false, 0))
  exact PT.ite hpFlag hpState hinner

theorem finMedianP_polyTime {E : Type} [BitstringEncoding E]
    (hFn valCap : E → ℕ) (valFn : E × ℕ → ℕ)
    (hh : IsPolyTime hFn) (hcap : IsPolyTime valCap) (hval : IsPolyTime valFn)
    (pH pV : Polynomial ℕ)
    (hH : ∀ env : E, hFn env ≤ pH.eval (len env))
    (hV : ∀ env : E, valCap env ≤ pV.eval (len env)) :
    IsPolyTime (finMedianP hFn valCap valFn) := by
  have hcounts := finMedianCounts_polyTime hFn valFn hh hval pH hH
  have hbody2 : IsPolyTime (finMedianBody hFn valFn) :=
    finMedianBody_polyTime hFn valFn (fun p => finMedianCounts hFn valFn p.1 p.2) hh hval hcounts
  have hok2 : IsPolyTime (finMedianOk valCap) :=
    pt_le (pt_size (PT.comp PT.snd (PT.comp PT.snd (PT.id' (α := E × (Bool × ℕ))))))
      (PT.comp hcap (PT.comp PT.fst (PT.id' (α := E × (Bool × ℕ)))))
  have hlim2 : IsPolyTime (fun e : E => 2 * hFn e + 1) :=
    pt_add (PT.comp PT.double hh) (PT.const (α := E) 1)
  have hcore2 := forCapped_polyTime (finMedianBody hFn valFn) (fun e : E => 2 * hFn e + 1)
    (finMedianOk valCap) (false, 0) hbody2 hlim2 hok2
    (Polynomial.C 2 * pH + Polynomial.C 1) (pV + Polynomial.C 4)
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have := hH e; omega)
    (fun e s hs => by
      rcases s with ⟨b, n⟩
      simp only [finMedianOk, decide_eq_true_eq] at hs
      simp only [len_pair, len_bool, len_nat]
      have := hV e
      simp only [Polynomial.eval_add, Polynomial.eval_C]; omega)
  have hinit : IsPolyTime (fun e : E => (e, (false, 0))) :=
    PT.pair (PT.id' (α := E)) (PT.const (α := E) (false, 0))
  exact PT.comp (g := Prod.snd) PT.snd (PT.comp hcore2 hinit)

lemma finMedianCounts_eq {E : Type} (hFn : E → ℕ) (valFn : E × ℕ → ℕ) (env : E) (vi : ℕ) :
    let h := hFn env
    let v : Fin (2 * h + 1) → ℕ := fun j => valFn (env, j.1)
    finMedianCounts hFn valFn env vi =
      ((Finset.univ.filter fun j : Fin (2 * h + 1) => v j < vi).card,
       (Finset.univ.filter fun j : Fin (2 * h + 1) => v j ≤ vi).card) := by
  intro h v
  set T := 2 * h + 1
  have hfor : ∀ k ≤ T,
      forAux (finMedianCountsBody valFn) (env, vi) (0, 0) k =
        (((Finset.range k).filter fun j => valFn (env, j) < vi).card,
         ((Finset.range k).filter fun j => valFn (env, j) ≤ vi).card) := by
    intro k
    induction k with
    | zero => intro _; simp [forAux]
    | succ k ih =>
      intro hk
      rw [forAux, ih (by omega)]
      simp only [finMedianCountsBody, Finset.range_add_one, Finset.filter_insert]
      have hnot : k ∉ Finset.range k := by simp
      have hnot1 : k ∉ (Finset.range k).filter (fun j => valFn (env, j) < vi) :=
        fun hm => hnot (Finset.mem_filter.mp hm).1
      have hnot2 : k ∉ (Finset.range k).filter (fun j => valFn (env, j) ≤ vi) :=
        fun hm => hnot (Finset.mem_filter.mp hm).1
      ext
      · by_cases hlt : valFn (env, k) < vi <;> simp [hlt, hnot1]
      · by_cases hle : valFn (env, k) ≤ vi <;> simp [hle, hnot2]
  unfold finMedianCounts
  rw [forCappedAux_eq_forAux]
  · rw [hfor T le_rfl]
    have hbij : ∀ (P : ℕ → Prop) [DecidablePred P],
        ((Finset.range T).filter P).card = (Finset.univ.filter fun j : Fin T => P j.1).card := by
      intro P _
      refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; simp [(Finset.mem_filter.mp hj).2]
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro j hj; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    exact Prod.ext (hbij (fun j => valFn (env, j) < vi)) (hbij (fun j => valFn (env, j) ≤ vi))
  · intro i hi
    rw [hfor (i + 1) hi]
    simp only [finMedianCountsOk, Bool.and_eq_true, decide_eq_true_eq]
    have h1 : ((Finset.range (i + 1)).filter fun j => valFn (env, j) < vi).card ≤ T := by
      calc _ ≤ (Finset.range (i + 1)).card := Finset.card_filter_le _ _
        _ = i + 1 := Finset.card_range _
        _ ≤ T := hi
    have h2 : ((Finset.range (i + 1)).filter fun j => valFn (env, j) ≤ vi).card ≤ T := by
      calc _ ≤ (Finset.range (i + 1)).card := Finset.card_filter_le _ _
        _ = i + 1 := Finset.card_range _
        _ ≤ T := hi
    exact ⟨(Nat.size_le_size h1).trans (Nat.le_succ _), (Nat.size_le_size h2).trans (Nat.le_succ _)⟩

lemma finMedianP_eq_finMedian {E : Type} (hFn valCap : E → ℕ) (valFn : E × ℕ → ℕ) (env : E)
    (hcap : ∀ i < 2 * hFn env + 1, Nat.size (valFn (env, i)) ≤ valCap env) :
    finMedianP hFn valCap valFn env =
      finMedian (fun i : Fin (2 * hFn env + 1) => valFn (env, i.1)) := by
  set h := hFn env
  set T := 2 * h + 1
  let v : Fin T → ℕ := fun i => valFn (env, i.1)
  let pred : Fin T → Bool := fun i =>
    decide ((Finset.univ.filter fun j : Fin T => v j < v i).card ≤ h ∧
            h + 1 ≤ (Finset.univ.filter fun j : Fin T => v j ≤ v i).card)
  -- Characterize `forAux (finMedianBody hFn valFn) env (false, 0) k` using `(List.finRange T).take k`!
  have hfor : ∀ k ≤ T,
      forAux (finMedianBody hFn valFn) env (false, 0) k =
        match ((List.finRange T).take k).find? pred with
        | some i => (true, v i)
        | none => (false, 0) := by
    intro k
    induction k with
    | zero => intro _; simp [forAux]
    | succ k ih =>
      intro hk
      rw [forAux, ih (by omega)]
      have htake : (List.finRange T).take (k + 1) =
          (List.finRange T).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.find?_append]
      cases hfind : ((List.finRange T).take k).find? pred with
      | some i =>
        simp [finMedianBody]
      | none =>
        dsimp only [Option.or]
        simp only [List.find?_cons, List.find?_nil, finMedianBody,
          Bool.false_eq_true, ↓reduceIte]
        have hpred_eq : (decide ((finMedianCounts hFn valFn env (valFn (env, k))).1 ≤ h) &&
            decide (h + 1 ≤ (finMedianCounts hFn valFn env (valFn (env, k))).2)) =
            pred ⟨k, hk⟩ := by
          apply Bool.eq_iff_iff.mpr
          rw [finMedianCounts_eq]
          simp [pred, v, T, h]
        rw [hpred_eq]
        cases pred ⟨k, hk⟩ <;> simp [v]
  unfold finMedianP finMedian
  have hhalf : T / 2 = h := by dsimp [T]; omega
  rw [forCappedAux_eq_forAux]
  · rw [hfor T le_rfl]
    have htakeT : (List.finRange T).take T = List.finRange T := List.take_of_length_le (by simp)
    rw [htakeT]
    simp only [hhalf]
    cases (List.finRange T).find? pred <;> rfl
  · intro i hi
    rw [hfor (i + 1) hi]
    cases ((List.finRange T).take (i + 1)).find? pred with
    | none => simp [finMedianOk]
    | some j =>
      simp only [finMedianOk, decide_eq_true_eq]
      exact hcap j.1 j.2

end FinMedianPoly

end OMA.S_mo_199797.PolyCompile

-- ==================== stage4b_nfa_poly.lean ====================
/-!
# Stage 4B: Polytime Compilation of `concreteRun` and Exact Equality Proof
-/

namespace OMA.S_mo_199797.PolyCompile

open OMA.S_mo_199797.Toolkit
open OMA.S_mo_199797.Toolkit.ComplexityTheory
open OMA.S_mo_199797.Toolkit.Erdos78Arith1
open OMA.S_mo_199797.Toolkit.Erdos78Arith2 hiding len_nat len_pair
open OMA.S_mo_199797.Analytic
open OMA.S_mo_199797.ProbTools
open OMA.S_mo_199797.NFAIdeal
open OMA.S_mo_199797.NFAConcrete

/-! ### Parsed Instance Representation & Projections -/

section InstDef

/-- Parsed instance tuple: `((U, (n, σ)), ((k, s), tapeOff))`. -/
abbrev Inst := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

def iU (I : Inst) : ℕ := I.1.1
def iN (I : Inst) : ℕ := I.1.2.1
def iSig (I : Inst) : ℕ := I.1.2.2
def iK (I : Inst) : ℕ := I.2.1.1
def iS (I : Inst) : ℕ := I.2.1.2
def iTapeOff (I : Inst) : ℕ := I.2.2

def iInitOff (I : Inst) : ℕ := iN I + iSig I + 2
def iFinalOff (I : Inst) : ℕ := 2 * iN I + iSig I + 2
def iTransOff (I : Inst) : ℕ := 3 * iN I + iSig I + 2

def iM (I : Inst) : ℕ := blockLen (iN I) (iSig I) (iK I)
def iB (I : Inst) : ℕ := paramB (iSig I) (iM I)
def iNs (I : Inst) : ℕ := paramNs (iM I)
def iHt (I : Inst) : ℕ := paramHt (iN I) (iM I)
def iNt (I : Inst) : ℕ := paramNt (iN I) (iM I)
def iGamma (I : Inst) : ℕ := paramGamma (iN I) (iM I)
def iTheta (I : Inst) : ℕ := paramTheta (iN I) (iM I)
def iLayerBits (I : Inst) : ℕ := paramLayerBits (iN I) (iSig I) (iM I)
def iTrialBits (I : Inst) : ℕ := paramTrialBits (iN I) (iSig I) (iM I)
def iCoreBits (I : Inst) : ℕ := paramCoreBits (iN I) (iSig I) (iM I)
def iHout (I : Inst) : ℕ := paramHout (iN I) (iS I)
def iTouter (I : Inst) : ℕ := paramTouter (iN I) (iS I)
def iWEntry (I : Inst) : ℕ := iN I + Nat.size (iN I) + 1
def iWE (I : Inst) : ℕ := Nat.size (iB I) + 1

def initBitP (I : Inst) (q : ℕ) : Bool := (iU I).testBit (iInitOff I + q)
def finalBitP (I : Inst) (q : ℕ) : Bool := (iU I).testBit (iFinalOff I + q)
def transBitP (I : Inst) (u a v : ℕ) : Bool :=
  (iU I).testBit (iTransOff I + (u * iSig I + a) * iN I + v)
def tapeBitP (I : Inst) (idx : ℕ) : Bool := (iU I).testBit (iTapeOff I + idx)

lemma iU_size_le_len (I : Inst) : Nat.size (iU I) ≤ len I :=
  (nat_size_le_len (iU I)).trans ((len_fst_le I.1).trans (len_fst_le I))

theorem iU_pt : IsPolyTime iU := by unfold iU; exact PT.comp PT.fst PT.fst
theorem iN_pt : IsPolyTime iN := by unfold iN; exact PT.comp PT.fst (PT.comp PT.snd PT.fst)
theorem iSig_pt : IsPolyTime iSig := by unfold iSig; exact PT.comp PT.snd (PT.comp PT.snd PT.fst)
theorem iK_pt : IsPolyTime iK := by unfold iK; exact PT.comp PT.fst (PT.comp PT.fst PT.snd)
theorem iS_pt : IsPolyTime iS := by unfold iS; exact PT.comp PT.snd (PT.comp PT.fst PT.snd)
theorem iTapeOff_pt : IsPolyTime iTapeOff := by unfold iTapeOff; exact PT.comp PT.snd PT.snd

theorem iInitOff_pt : IsPolyTime iInitOff :=
  pt_add (pt_add iN_pt iSig_pt) (PT.const 2)
theorem iFinalOff_pt : IsPolyTime iFinalOff :=
  pt_add (pt_add (pt_mul (PT.const 2) iN_pt) iSig_pt) (PT.const 2)
theorem iTransOff_pt : IsPolyTime iTransOff :=
  pt_add (pt_add (pt_mul (PT.const 3) iN_pt) iSig_pt) (PT.const 2)

theorem iM_pt : IsPolyTime iM :=
  pt_mul iK_pt (pt_add (pt_add (pt_mul iN_pt iSig_pt) iN_pt) (PT.const 5))
theorem iB_pt : IsPolyTime iB :=
  pt_add (pt_mul iM_pt (pt_size iSig_pt)) (PT.const 2)
theorem iNs_pt : IsPolyTime iNs :=
  pt_mul (PT.const 128) (pt_add iM_pt (PT.const 1))
theorem iHt_pt : IsPolyTime iHt :=
  pt_add (pt_size (pt_mul (pt_mul (PT.const 16) (pt_add iM_pt (PT.const 1))) iN_pt)) (PT.const 1)
theorem iNt_pt : IsPolyTime iNt :=
  pt_add (pt_mul (PT.const 2) iHt_pt) (PT.const 1)
theorem iGamma_pt : IsPolyTime iGamma := pt_mul iNs_pt iNt_pt
theorem iTheta_pt : IsPolyTime iTheta :=
  pt_mul (pt_mul (pt_mul (pt_mul (PT.const 32) iM_pt) iGamma_pt) (pt_add iM_pt (PT.const 1))) iN_pt
theorem iLayerBits_pt : IsPolyTime iLayerBits :=
  pt_mul (pt_mul (pt_mul iN_pt iSig_pt) iTheta_pt) (pt_mul (PT.const 2) iB_pt)
theorem iTrialBits_pt : IsPolyTime iTrialBits := pt_mul iM_pt iLayerBits_pt
theorem iCoreBits_pt : IsPolyTime iCoreBits := pt_mul iM_pt (pt_mul iGamma_pt iTrialBits_pt)
theorem iHout_pt : IsPolyTime iHout :=
  pt_add (pt_add iS_pt (pt_mul (PT.const 2) (pt_size iN_pt))) (PT.const 2)
theorem iTouter_pt : IsPolyTime iTouter :=
  pt_add (pt_mul (PT.const 2) iHout_pt) (PT.const 1)
theorem iWEntry_pt : IsPolyTime iWEntry :=
  pt_add (pt_add iN_pt (pt_size iN_pt)) (PT.const 1)
theorem iWE_pt : IsPolyTime iWE := pt_add (pt_size iB_pt) (PT.const 1)

theorem initBitP_pt : IsPolyTime (fun p : Inst × ℕ => initBitP p.1 p.2) :=
  pt_testBit (PT.comp iU_pt PT.fst) (pt_add (PT.comp iInitOff_pt PT.fst) PT.snd)
theorem finalBitP_pt : IsPolyTime (fun p : Inst × ℕ => finalBitP p.1 p.2) :=
  pt_testBit (PT.comp iU_pt PT.fst) (pt_add (PT.comp iFinalOff_pt PT.fst) PT.snd)
theorem transBitP_pt : IsPolyTime (fun p : Inst × ℕ × ℕ × ℕ => transBitP p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  pt_testBit (PT.comp iU_pt PT.fst)
    (pt_add (pt_add (PT.comp iTransOff_pt PT.fst)
      (pt_mul (pt_add (pt_mul (PT.comp PT.fst PT.snd) (PT.comp iSig_pt PT.fst))
        (PT.comp PT.fst (PT.comp PT.snd PT.snd))) (PT.comp iN_pt PT.fst)))
      (PT.comp PT.snd (PT.comp PT.snd PT.snd)))
theorem tapeBitP_pt : IsPolyTime (fun p : Inst × ℕ => tapeBitP p.1 p.2) :=
  pt_testBit (PT.comp iU_pt PT.fst) (pt_add (PT.comp iTapeOff_pt PT.fst) PT.snd)

/-- Parse `bits : List Bool` into `Inst`. -/
def parseInst (bits : List Bool) : Inst :=
  let U := bitsPack bits
  let n := countOnes U 0
  let σ := countOnes U (n + 1)
  let o3 := (3 * n + σ + 2) + n * σ * n
  let k := countOnes U o3
  let o4 := o3 + k + 1
  let s := countOnes U o4
  let tapeOff := o4 + s + 1
  ((U, (n, σ)), ((k, s), tapeOff))

theorem parseInst_polyTime : IsPolyTime parseInst := by
  have hU : IsPolyTime bitsPack := bitsPack_polyTime
  have hn : IsPolyTime (fun bits => countOnes (bitsPack bits) 0) :=
    PT.comp (g := fun p : ℕ × ℕ => countOnes p.1 p.2) countOnes_polyTime (PT.pair hU (PT.const 0))
  have hσ : IsPolyTime (fun bits => countOnes (bitsPack bits) (countOnes (bitsPack bits) 0 + 1)) :=
    PT.comp (g := fun p : ℕ × ℕ => countOnes p.1 p.2) countOnes_polyTime (PT.pair hU (pt_add hn (PT.const 1)))
  have ho3 : IsPolyTime (fun bits =>
      let n := countOnes (bitsPack bits) 0
      let σ := countOnes (bitsPack bits) (n + 1)
      (3 * n + σ + 2) + n * σ * n) :=
    pt_add (pt_add (pt_add (pt_mul (PT.const 3) hn) hσ) (PT.const 2)) (pt_mul (pt_mul hn hσ) hn)
  have hk : IsPolyTime (fun bits =>
      let n := countOnes (bitsPack bits) 0
      let σ := countOnes (bitsPack bits) (n + 1)
      countOnes (bitsPack bits) ((3 * n + σ + 2) + n * σ * n)) :=
    PT.comp (g := fun p : ℕ × ℕ => countOnes p.1 p.2) countOnes_polyTime (PT.pair hU ho3)
  have ho4 := pt_add (pt_add ho3 hk) (PT.const 1)
  have hs := PT.comp (g := fun p : ℕ × ℕ => countOnes p.1 p.2) countOnes_polyTime (PT.pair hU ho4)
  have hto := pt_add (pt_add ho4 hs) (PT.const 1)
  exact PT.pair (PT.pair hU (PT.pair hn hσ)) (PT.pair (PT.pair hk hs) hto)

/-- Helper: flattening length and element access for `encodeInstance`. -/
lemma transFlatten_len (A : InputNFA) :
    ((List.ofFn fun q : Fin A.stateCount =>
      (List.ofFn fun a : Fin A.alphabetSize =>
        List.ofFn (A.transition q a)).flatten).flatten).length =
      A.stateCount * A.alphabetSize * A.stateCount := by
  have hinner : ∀ q : Fin A.stateCount,
      ((List.ofFn fun a : Fin A.alphabetSize => List.ofFn (A.transition q a)).flatten).length =
        A.alphabetSize * A.stateCount := fun q => by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp [Finset.sum_const, smul_eq_mul]
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

lemma list_flatten_getElem_const {α : Type*} {m k : ℕ} (f : Fin m → List α)
    (hlen : ∀ i, (f i).length = k) (i : Fin m) (j : Fin k) :
    ((List.ofFn f).flatten)[i.1 * k + j.1]'(by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply, hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have := i.2; have := j.2; nlinarith) = (f i)[j.1]'(by rw [hlen]; exact j.2) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
    · intro i'
      have hge : (f 0).length ≤ (i'.succ.1 * k + j.1) := by
        rw [hlen 0, Fin.val_succ]; nlinarith
      rw [List.getElem_append_right hge]
      have hsub : i'.succ.1 * k + j.1 - (f 0).length = i'.1 * k + j.1 := by
        rw [hlen 0, Fin.val_succ, Nat.add_mul, one_mul]; omega
      simp only [hsub]
      exact ih (fun x => f x.succ) (fun x => hlen x.succ) i'

lemma transFlatten_getElem (A : InputNFA) (u : Fin A.stateCount) (a : Fin A.alphabetSize)
    (v : Fin A.stateCount) :
    ((List.ofFn fun q : Fin A.stateCount =>
      (List.ofFn fun b : Fin A.alphabetSize =>
        List.ofFn (A.transition q b)).flatten).flatten)[(u.1 * A.alphabetSize + a.1) * A.stateCount + v.1]'(by
          rw [transFlatten_len]
          have := u.2; have := a.2; have := v.2
          have h1 : u.1 * A.alphabetSize + a.1 < A.stateCount * A.alphabetSize := by nlinarith
          nlinarith) = A.transition u a v := by
  let f1 : Fin A.stateCount → List Bool := fun q =>
    (List.ofFn fun b : Fin A.alphabetSize => List.ofFn (A.transition q b)).flatten
  have hf1_len : ∀ q, (f1 q).length = A.alphabetSize * A.stateCount := fun q => by
    dsimp [f1]; rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp [Finset.sum_const, smul_eq_mul]
  have hidx1 : (u.1 * A.alphabetSize + a.1) * A.stateCount + v.1 =
      u.1 * (A.alphabetSize * A.stateCount) + (a.1 * A.stateCount + v.1) := by ring
  have hlt1 : a.1 * A.stateCount + v.1 < A.alphabetSize * A.stateCount := by
    have := a.2; have := v.2; nlinarith
  have step1 := list_flatten_getElem_const f1 hf1_len u ⟨a.1 * A.stateCount + v.1, hlt1⟩
  have step2 := list_flatten_getElem_const (fun b : Fin A.alphabetSize => List.ofFn (A.transition u b))
    (fun _ => List.length_ofFn) a v
  simp only [List.getElem_ofFn] at step2
  calc _ = ((List.ofFn f1).flatten)[u.1 * (A.alphabetSize * A.stateCount) + (a.1 * A.stateCount + v.1)]'(by
            rw [← hidx1, transFlatten_len]
            have := u.2; have := a.2; have := v.2
            have h1 : u.1 * A.alphabetSize + a.1 < A.stateCount * A.alphabetSize := by nlinarith
            nlinarith) := by congr 1
    _ = (f1 u)[a.1 * A.stateCount + v.1]'(by rw [hf1_len]; exact hlt1) := step1
    _ = A.transition u a v := step2

/-- Specification of `parseInst` on a valid encoded instance + tape. -/
structure ValidInst (A : InputNFA) (k s : ℕ)
    (tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool) (I : Inst) : Prop where
  u_eq : iU I = bitsPack (encodeInstance A k s ++ List.ofFn tape)
  n_eq : iN I = A.stateCount
  sig_eq : iSig I = A.alphabetSize
  k_eq : iK I = k
  s_eq : iS I = s
  tapeOff_eq : iTapeOff I = (encodeInstance A k s).length
  init_eq : ∀ q : Fin A.stateCount, initBitP I q.1 = A.initial q
  final_eq : ∀ q : Fin A.stateCount, finalBitP I q.1 = A.final q
  trans_eq : ∀ (u : Fin A.stateCount) (a : Fin A.alphabetSize) (v : Fin A.stateCount),
    transBitP I u.1 a.1 v.1 = A.transition u a v
  tape_eq : ∀ i : Fin (tapePoly.eval (encodeInstance A k s).length), tapeBitP I i.1 = tape i

lemma parseInst_valid (A : InputNFA) (k s : ℕ)
    (tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool) :
    ValidInst A k s tape (parseInst (encodeInstance A k s ++ List.ofFn tape)) := by
  set bits := encodeInstance A k s ++ List.ofFn tape
  set n := A.stateCount
  set σ := A.alphabetSize
  set initL := List.ofFn A.initial
  set finalL := List.ofFn A.final
  set transL := (List.ofFn fun q : Fin n =>
    (List.ofFn fun a : Fin σ => List.ofFn (A.transition q a)).flatten).flatten
  have hbits_eq : bits =
      unary n ++ unary σ ++ initL ++ finalL ++ transL ++ unary k ++ unary s ++ List.ofFn tape := by
    simp [bits, encodeInstance, initL, finalL, transL, n, σ, List.append_assoc]
  have hlen_un : ∀ x, (unary x).length = x + 1 := fun x => by simp [unary]
  have hlen_init : initL.length = n := List.length_ofFn
  have hlen_final : finalL.length = n := List.length_ofFn
  have hlen_trans : transL.length = n * σ * n := transFlatten_len A
  have hlen_enc : (encodeInstance A k s).length = (3 * n + σ + 2) + n * σ * n + k + 1 + s + 1 := by
    unfold encodeInstance unary
    simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_ofFn]
    have ht := transFlatten_len A
    dsimp only [n, σ] at ht ⊢
    omega
  have hlen_bits : bits.length = (encodeInstance A k s).length + tapePoly.eval (encodeInstance A k s).length := by
    simp [bits]
  -- Helpers for safe dependent `List.getElem` rewriting and `unary` lookups
  have hget_eq : ∀ {l₁ l₂ : List Bool} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
      l₁[i]'hi = l₂[i]'(h ▸ hi) := by
    rintro l₁ _ rfl _ _; rfl
  have hget_mid : ∀ (l1 l2 l3 : List Bool) (i : ℕ) (hi : i < l2.length),
      (l1 ++ l2 ++ l3)[l1.length + i]'(by simp; omega) = l2[i] := fun l1 l2 l3 i hi => by
    have h1 := hget_eq (List.append_assoc l1 l2 l3) (l1.length + i) (by simp; omega)
    rw [h1, List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hi]
  have hget_un_lt : ∀ (m i : ℕ) (hi : i < m), (unary m)[i]'(by rw [hlen_un]; omega) = true := fun m i hi => by
    unfold unary; rw [List.getElem_append_left (by simp; exact hi), List.getElem_replicate]
  have hget_un_eq : ∀ (m : ℕ), (unary m)[m]'(by rw [hlen_un]; omega) = false := fun m => by
    unfold unary; rw [List.getElem_append_right (by simp)]; simp
  -- Count unary `n` at offset `0`
  have hn_eq : countOnes (bitsPack bits) 0 = n := by
    have hsplit : bits = [] ++ unary n ++ (unary σ ++ initL ++ finalL ++ transL ++ unary k ++ unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp [List.append_assoc]
    refine countOnes_unary bits 0 n (by omega) (fun i hi => ?_) ?_
    · exact (hget_eq hsplit (0 + i) (by omega)).trans ((hget_mid [] (unary n) _ i (by rw [hlen_un]; omega)).trans (hget_un_lt n i hi))
    · exact (hget_eq hsplit (0 + n) (by omega)).trans ((hget_mid [] (unary n) _ n (by rw [hlen_un]; omega)).trans (hget_un_eq n))
  -- Count unary `σ` at offset `n + 1`
  have hσ_eq : countOnes (bitsPack bits) (n + 1) = σ := by
    have hsplit : bits = unary n ++ unary σ ++ (initL ++ finalL ++ transL ++ unary k ++ unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp [List.append_assoc]
    refine countOnes_unary bits (n + 1) σ (by omega) (fun i hi => ?_) ?_
    · have h1 := (hget_eq hsplit ((unary n).length + i) (by rw [hlen_un]; omega)).trans
        (hget_mid (unary n) (unary σ) _ i (by rw [hlen_un]; omega))
      simpa only [hlen_un] using h1.trans (hget_un_lt σ i hi)
    · have h1 := (hget_eq hsplit ((unary n).length + σ) (by rw [hlen_un]; omega)).trans
        (hget_mid (unary n) (unary σ) _ σ (by rw [hlen_un]; omega))
      simpa only [hlen_un] using h1.trans (hget_un_eq σ)
  -- Count unary `k` at offset `o3 = (3 * n + σ + 2) + n * σ * n`
  set prefK := unary n ++ unary σ ++ initL ++ finalL ++ transL
  have hlen_prefK : prefK.length = (3 * n + σ + 2) + n * σ * n := by
    simp only [prefK, List.length_append, hlen_un, hlen_init, hlen_final, hlen_trans]; omega
  have hk_eq : countOnes (bitsPack bits) ((3 * n + σ + 2) + n * σ * n) = k := by
    have hsplit : bits = prefK ++ unary k ++ (unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp [prefK, List.append_assoc]
    refine countOnes_unary bits ((3 * n + σ + 2) + n * σ * n) k (by omega) (fun i hi => ?_) ?_
    · have h1 := (hget_eq hsplit (prefK.length + i) (by rw [hlen_prefK]; omega)).trans
        (hget_mid prefK (unary k) _ i (by rw [hlen_un]; omega))
      simpa only [hlen_prefK] using h1.trans (hget_un_lt k i hi)
    · have h1 := (hget_eq hsplit (prefK.length + k) (by rw [hlen_prefK]; omega)).trans
        (hget_mid prefK (unary k) _ k (by rw [hlen_un]; omega))
      simpa only [hlen_prefK] using h1.trans (hget_un_eq k)
  -- Count unary `s` at offset `o4`
  set prefS := prefK ++ unary k
  have hlen_prefS : prefS.length = (3 * n + σ + 2) + n * σ * n + k + 1 := by
    simp only [prefS, List.length_append, hlen_prefK, hlen_un]; omega
  have hs_eq : countOnes (bitsPack bits) ((3 * n + σ + 2) + n * σ * n + k + 1) = s := by
    have hsplit : bits = prefS ++ unary s ++ List.ofFn tape := by
      simp [hbits_eq, prefS, prefK, List.append_assoc]
    refine countOnes_unary bits ((3 * n + σ + 2) + n * σ * n + k + 1) s (by omega) (fun i hi => ?_) ?_
    · have h1 := (hget_eq hsplit (prefS.length + i) (by rw [hlen_prefS]; omega)).trans
        (hget_mid prefS (unary s) _ i (by rw [hlen_un]; omega))
      simpa only [hlen_prefS] using h1.trans (hget_un_lt s i hi)
    · have h1 := (hget_eq hsplit (prefS.length + s) (by rw [hlen_prefS]; omega)).trans
        (hget_mid prefS (unary s) _ s (by rw [hlen_un]; omega))
      simpa only [hlen_prefS] using h1.trans (hget_un_eq s)
  set I := parseInst bits
  have hU : iU I = bitsPack bits := rfl
  have hN : iN I = n := hn_eq
  have hSig : iSig I = σ := by simp only [I, parseInst, iSig]; rw [hn_eq, hσ_eq]
  have hK : iK I = k := by simp only [I, parseInst, iK]; rw [hn_eq, hσ_eq, hk_eq]
  have hS : iS I = s := by simp only [I, parseInst, iS]; rw [hn_eq, hσ_eq, hk_eq, hs_eq]
  have hTO : iTapeOff I = (encodeInstance A k s).length := by
    simp only [I, parseInst, iTapeOff]; rw [hn_eq, hσ_eq, hk_eq, hs_eq, hlen_enc]
  refine ⟨hU, hN, hSig, hK, hS, hTO, ?_, ?_, ?_, ?_⟩
  · intro q
    have h1 : iInitOff I = (unary n ++ unary σ).length := by
      unfold iInitOff; rw [hN, hSig, List.length_append, hlen_un, hlen_un]; omega
    have hlt_b : (unary n ++ unary σ).length + q.1 < bits.length := by
      rw [hlen_bits, hlen_enc, List.length_append, hlen_un, hlen_un]; have := q.2; omega
    unfold initBitP
    rw [hU, h1, bitsPack_testBit bits _ hlt_b]
    have hsplit : bits = (unary n ++ unary σ) ++ initL ++ (finalL ++ transL ++ unary k ++ unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp only [prefS, prefK, List.append_assoc]
    have hget := (hget_eq hsplit ((unary n ++ unary σ).length + q.1) hlt_b).trans
      (hget_mid (unary n ++ unary σ) initL _ q.1 (by rw [hlen_init]; exact q.2))
    rw [hget]; simp [initL]
  · intro q
    have h1 : iFinalOff I = (unary n ++ unary σ ++ initL).length := by
      unfold iFinalOff; rw [hN, hSig]; simp only [List.length_append, hlen_un, hlen_init]; omega
    have hlt_b : (unary n ++ unary σ ++ initL).length + q.1 < bits.length := by
      rw [hlen_bits, hlen_enc]; simp only [List.length_append, hlen_un, hlen_init]; have := q.2; omega
    unfold finalBitP
    rw [hU, h1, bitsPack_testBit bits _ hlt_b]
    have hsplit : bits = (unary n ++ unary σ ++ initL) ++ finalL ++ (transL ++ unary k ++ unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp only [prefS, prefK, List.append_assoc]
    have hget := (hget_eq hsplit ((unary n ++ unary σ ++ initL).length + q.1) hlt_b).trans
      (hget_mid (unary n ++ unary σ ++ initL) finalL _ q.1 (by rw [hlen_final]; exact q.2))
    rw [hget]; simp [finalL]
  · intro u a v
    have h1 : iTransOff I = (unary n ++ unary σ ++ initL ++ finalL).length := by
      unfold iTransOff; rw [hN, hSig]; simp only [List.length_append, hlen_un, hlen_init, hlen_final]; omega
    have hlt_t : (u.1 * σ + a.1) * n + v.1 < transL.length := by
      rw [hlen_trans]
      have hu : u.1 + 1 ≤ n := u.2
      have ha : a.1 < σ := a.2
      have hv : v.1 < n := v.2
      have h1' : u.1 * σ + a.1 + 1 ≤ n * σ := by
        have hmul : (u.1 + 1) * σ ≤ n * σ := Nat.mul_le_mul_right σ hu
        have hring : u.1 * σ + σ = (u.1 + 1) * σ := by ring
        omega
      have h2' : (u.1 * σ + a.1 + 1) * n ≤ n * σ * n := Nat.mul_le_mul_right n h1'
      have h3' : (u.1 * σ + a.1) * n + n = (u.1 * σ + a.1 + 1) * n := by ring
      omega
    have hlt_b : (unary n ++ unary σ ++ initL ++ finalL).length + ((u.1 * σ + a.1) * n + v.1) < bits.length := by
      rw [hlen_bits, hlen_enc]; simp only [List.length_append, hlen_un, hlen_init, hlen_final]
      rw [hlen_trans] at hlt_t; omega
    unfold transBitP
    rw [hU, h1, hN, hSig, Nat.add_assoc, bitsPack_testBit bits _ hlt_b]
    have hsplit : bits = (unary n ++ unary σ ++ initL ++ finalL) ++ transL ++ (unary k ++ unary s ++ List.ofFn tape) := by
      rw [hbits_eq]; simp only [prefS, prefK, List.append_assoc]
    have hget := (hget_eq hsplit ((unary n ++ unary σ ++ initL ++ finalL).length + ((u.1 * σ + a.1) * n + v.1)) hlt_b).trans
      (hget_mid (unary n ++ unary σ ++ initL ++ finalL) transL _ _ hlt_t)
    rw [hget]
    exact transFlatten_getElem A u a v
  · intro i
    unfold tapeBitP
    rw [hU, hTO, bitsPack_testBit bits _ (by rw [hlen_bits]; have := i.2; omega)]
    have hget_app_r : ∀ (xs ys : List Bool) (j : ℕ) (hj : j < ys.length),
        (xs ++ ys)[xs.length + j]'(by rw [List.length_append]; omega) = ys[j]'hj := by
      intro xs ys j hj
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have hget := hget_app_r (encodeInstance A k s) (List.ofFn tape) i.1 (by rw [List.length_ofFn]; exact i.2)
    change (encodeInstance A k s ++ List.ofFn tape)[(encodeInstance A k s).length + i.1]'_ = tape i
    rw [hget, List.getElem_ofFn]

/-- Dominance bounds: on any valid instance (`0 < σ`, `2 ≤ k`, `1 ≤ s`), ALL algorithm parameters
are `≤ Nat.size (iU I)` (and `≤ 8 * (Nat.size (iU I))^2` for quadratic bit widths)! -/
lemma validInst_bounds {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    let U := iU I
    let S := Nat.size U
    let n := A.stateCount
    let σ := A.alphabetSize
    let m := blockLen n σ k
    n ≤ S ∧ σ ≤ S ∧ k ≤ S ∧ s ≤ S ∧ m ≤ S ∧ paramB σ m ≤ S ∧
    paramNs m ≤ S ∧ paramHt n m ≤ S ∧ paramNt n m ≤ S ∧ paramGamma n m ≤ S ∧
    paramTheta n m ≤ S ∧ paramLayerBits n σ m ≤ S ∧ paramTrialBits n σ m ≤ S ∧
    paramCoreBits n σ m ≤ S ∧ paramHout n s ≤ S ∧ paramTouter n s ≤ S ∧
    paramTotalBits n σ m s ≤ S ∧
    n * n ≤ S ∧ n * σ * paramTheta n m ≤ S ∧ dyadicExp m ≤ S ∧
    (m + 1) * n * (Nat.size (paramB σ m) + 1) ≤ 8 * S * S * S ∧
    paramTheta n m * (n + Nat.size n + 1) ≤ 4 * S * S ∧
    Nat.size (dyadicRootBound n σ m) + 1 ≤ 8 * S := by
  intro U S n σ m
  set L := (encodeInstance A k s).length
  obtain ⟨hnL, hσL, hkL, hsL, hL1⟩ := encodeInstance_ge A k s
  have hS_eq : S = L + tapePoly.eval L + 1 := by
    dsimp [S, U]; rw [hV.u_eq, bitsPack_size, List.length_append, List.length_ofFn]
  have htot_le : paramTotalBits n σ m s ≤ S := by
    have htp : paramTotalBits n σ m s ≤ tapePoly.eval L := paramTotalBits_le_tapePoly A k s
    omega
  have hP1 : 1 ≤ L + 1 := by omega
  have hS_ge_pow : 2 ^ 64 * (L + 1) ^ 35 ≤ S := by
    have : tapePoly.eval L = 2 ^ 64 * (L + 1) ^ 35 := by simp [tapePoly]
    omega
  have hm_pos : 1 ≤ m := blockLen_pos n σ k hk
  have hB_pos : 1 ≤ paramB σ m := by dsimp [paramB]; omega
  have hNs_pos : 1 ≤ paramNs m := by dsimp [paramNs]; omega
  have hNt_pos : 1 ≤ paramNt n m := by dsimp [paramNt]; omega
  have hGamma_pos : 1 ≤ paramGamma n m := Nat.mul_pos hNs_pos hNt_pos
  have hTouter_pos : 1 ≤ paramTouter n s := by dsimp [paramTouter]; omega
  have hsz_le : ∀ x, Nat.size x ≤ x := fun x => Nat.size_le.mpr Nat.lt_two_pow_self
  have hP : ∀ d, (L + 1) ^ d ≤ (L + 1) ^ 35 → 2 ^ 64 * (L + 1) ^ d ≤ S := fun d hd =>
    (Nat.mul_le_mul_left (2 ^ 64) hd).trans hS_ge_pow
  -- Quick polynomial upper bounds (all ≤ 2^64 * (L+1)^35 ≤ S!)
  have hP_ge : L ≤ L + 1 := Nat.le_succ L
  have hm_le : m ≤ 7 * (L + 1) ^ 3 := by
    dsimp [m, blockLen]
    have h1 : n * σ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ hP1
    have h3 : n * σ + n + 5 ≤ 7 * (L + 1) ^ 2 := by nlinarith
    calc k * (n * σ + n + 5) ≤ (L + 1) * (7 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h3
      _ = 7 * (L + 1) ^ 3 := by ring
  have hm_S : m ≤ S := by
    have h1 : (L + 1) ^ 3 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h2 : 7 * (L + 1) ^ 3 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc 7 * (L + 1) ^ 3 ≤ 2 ^ 64 * (L + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul_left _ h1
    omega
  have hB_S : paramB σ m ≤ S := by
    dsimp [paramB]
    have h1 : Nat.size σ ≤ L + 1 := (hsz_le σ).trans (by omega)
    have h2 : m * Nat.size σ ≤ 7 * (L + 1) ^ 4 := by
      calc m * Nat.size σ ≤ (7 * (L + 1) ^ 3) * (L + 1) := Nat.mul_le_mul hm_le h1
        _ = 7 * (L + 1) ^ 4 := by ring
    have h3 : (L + 1) ^ 4 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h4 : 1 ≤ (L + 1) ^ 35 := Nat.one_le_pow 35 _ hP1
    have h5 : 7 * (L + 1) ^ 4 + 2 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc 7 * (L + 1) ^ 4 + 2 ≤ 7 * (L + 1) ^ 35 + 2 * (L + 1) ^ 35 := by omega
        _ = 9 * (L + 1) ^ 35 := by ring
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hNs_S : paramNs m ≤ S := by
    dsimp [paramNs]
    have h1 : (L + 1) ^ 3 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h2 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ hP1
    have h3 : 128 * (m + 1) ≤ 1024 * (L + 1) ^ 3 := by omega
    have h4 : 1024 * (L + 1) ^ 3 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc 1024 * (L + 1) ^ 3 ≤ 2 ^ 64 * (L + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul_left _ h1
    omega
  have hNt_S : paramNt n m ≤ S := by
    dsimp [paramNt, paramHt]
    have h1 : Nat.size (16 * (m + 1) * n) ≤ 16 * (m + 1) * n := hsz_le _
    have h2 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ hP1
    have h3 : 16 * (m + 1) * n ≤ 128 * (L + 1) ^ 4 := by
      calc 16 * (m + 1) * n ≤ 16 * (8 * (L + 1) ^ 3) * (L + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
        _ = 128 * (L + 1) ^ 4 := by ring
    have h4 : (L + 1) ^ 4 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h5 : 1 ≤ (L + 1) ^ 35 := Nat.one_le_pow 35 _ hP1
    have h6 : 2 * (128 * (L + 1) ^ 4 + 1) + 1 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc _ ≤ 260 * (L + 1) ^ 35 := by omega
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hHt_S : paramHt n m ≤ S := by dsimp [paramNt] at hNt_S; omega
  have hGamma_S : paramGamma n m ≤ S := by
    dsimp [paramGamma]
    have h1 : paramNs m ≤ 1024 * (L + 1) ^ 3 := by
      dsimp [paramNs]; have : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ hP1; omega
    have h2 : paramNt n m ≤ 260 * (L + 1) ^ 4 := by
      dsimp [paramNt, paramHt]
      have ha : Nat.size (16 * (m + 1) * n) ≤ 16 * (m + 1) * n := hsz_le _
      have hb : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ hP1
      have hc : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow 4 _ hP1
      have hd : 16 * (m + 1) * n ≤ 128 * (L + 1) ^ 4 := by
        calc _ ≤ 16 * (8 * (L + 1) ^ 3) * (L + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
          _ = 128 * (L + 1) ^ 4 := by ring
      omega
    have h3 : paramNs m * paramNt n m ≤ 2 ^ 19 * (L + 1) ^ 7 := by
      calc _ ≤ (1024 * (L + 1) ^ 3) * (260 * (L + 1) ^ 4) := Nat.mul_le_mul h1 h2
        _ = 266240 * (L + 1) ^ 7 := by ring
        _ ≤ 2 ^ 19 * (L + 1) ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
    have h4 : (L + 1) ^ 7 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h5 : 2 ^ 19 * (L + 1) ^ 7 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc _ ≤ 2 ^ 64 * (L + 1) ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul_left _ h4
    omega
  -- For `Theta`, `LayerBits`, `TrialBits`, `CoreBits`: note `n = 0` gives `0 ≤ S`, `n ≥ 1` gives `≤ paramTotalBits ≤ S`!
  have hTheta_S : paramTheta n m ≤ S := by
    by_cases hn0 : n = 0
    · simp [paramTheta, hn0]
    · have hLB_ge : paramTheta n m ≤ paramLayerBits n σ m := by
        dsimp [paramLayerBits]
        have h1 : 1 ≤ n * σ := Nat.mul_pos (by omega) hσ
        have h2 : 1 ≤ 2 * paramB σ m := by omega
        calc paramTheta n m = 1 * paramTheta n m * 1 := by ring
          _ ≤ (n * σ) * paramTheta n m * (2 * paramB σ m) := by gcongr
      have hTB_ge : paramLayerBits n σ m ≤ paramTrialBits n σ m := by
        dsimp [paramTrialBits]; exact Nat.le_mul_of_pos_left _ hm_pos
      have hCB_ge : paramTrialBits n σ m ≤ paramCoreBits n σ m := by
        dsimp [paramCoreBits]
        have h1 : 1 ≤ m * paramGamma n m := Nat.mul_pos hm_pos hGamma_pos
        calc paramTrialBits n σ m = 1 * paramTrialBits n σ m := (one_mul _).symm
          _ ≤ m * paramGamma n m * paramTrialBits n σ m := Nat.mul_le_mul_right _ h1
          _ = m * (paramGamma n m * paramTrialBits n σ m) := by ring
      have hTot_ge : paramCoreBits n σ m ≤ paramTotalBits n σ m s := by
        dsimp [paramTotalBits]; exact Nat.le_mul_of_pos_left _ hTouter_pos
      omega
  have hLB_S : paramLayerBits n σ m ≤ S := by
    have hTB_ge : paramLayerBits n σ m ≤ paramTrialBits n σ m := by
      dsimp [paramTrialBits]; exact Nat.le_mul_of_pos_left _ hm_pos
    have hCB_ge : paramTrialBits n σ m ≤ paramCoreBits n σ m := by
      dsimp [paramCoreBits]
      have h1 : 1 ≤ m * paramGamma n m := Nat.mul_pos hm_pos hGamma_pos
      calc paramTrialBits n σ m = 1 * paramTrialBits n σ m := (one_mul _).symm
        _ ≤ m * paramGamma n m * paramTrialBits n σ m := Nat.mul_le_mul_right _ h1
        _ = m * (paramGamma n m * paramTrialBits n σ m) := by ring
    have hTot_ge : paramCoreBits n σ m ≤ paramTotalBits n σ m s := by
      dsimp [paramTotalBits]; exact Nat.le_mul_of_pos_left _ hTouter_pos
    omega
  have hTB_S : paramTrialBits n σ m ≤ S := by
    have hCB_ge : paramTrialBits n σ m ≤ paramCoreBits n σ m := by
      dsimp [paramCoreBits]
      have h1 : 1 ≤ m * paramGamma n m := Nat.mul_pos hm_pos hGamma_pos
      calc paramTrialBits n σ m = 1 * paramTrialBits n σ m := (one_mul _).symm
        _ ≤ m * paramGamma n m * paramTrialBits n σ m := Nat.mul_le_mul_right _ h1
        _ = m * (paramGamma n m * paramTrialBits n σ m) := by ring
    have hTot_ge : paramCoreBits n σ m ≤ paramTotalBits n σ m s := by
      dsimp [paramTotalBits]; exact Nat.le_mul_of_pos_left _ hTouter_pos
    omega
  have hCB_S : paramCoreBits n σ m ≤ S := by
    have hTot_ge : paramCoreBits n σ m ≤ paramTotalBits n σ m s := by
      dsimp [paramTotalBits]; exact Nat.le_mul_of_pos_left _ hTouter_pos
    omega
  have hTouter_S : paramTouter n s ≤ S := by
    dsimp [paramTouter, paramHout]
    have h1 : Nat.size n ≤ L := (hsz_le n).trans hnL
    have h2 : (L + 1) ^ 1 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h3 : 2 * (s + 2 * L + 2) + 1 ≤ 2 ^ 64 * (L + 1) ^ 35 := by
      calc _ ≤ 10 * (L + 1) := by omega
        _ = 10 * (L + 1) ^ 1 := by ring
        _ ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul (by norm_num) h2
    omega
  have hHout_S : paramHout n s ≤ S := by dsimp [paramTouter] at hTouter_S; omega
  have hnn_S : n * n ≤ S := by
    have h1 : n * n ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h3 : (L + 1) ^ 35 ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hcand_S : n * σ * paramTheta n m ≤ S := by
    have h1 : n * σ * paramTheta n m ≤ paramLayerBits n σ m := by
      dsimp [paramLayerBits]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans hLB_S
  have hde_S : dyadicExp m ≤ S := by
    dsimp [dyadicExp]
    have h1 : Nat.size (2 * m) ≤ 2 * m := hsz_le _
    have h2 : (L + 1) ^ 3 ≤ (L + 1) ^ 35 := Nat.pow_le_pow_right hP1 (by omega)
    have h3 : 14 * (L + 1) ^ 3 ≤ 2 ^ 64 * (L + 1) ^ 35 := Nat.mul_le_mul (by norm_num) h2
    omega
  have hS_pos : 1 ≤ S := by omega
  have hePack_S : (m + 1) * n * (Nat.size (paramB σ m) + 1) ≤ 8 * S * S * S := by
    have h1 : m + 1 ≤ 2 * S := by omega
    have h2 : Nat.size (paramB σ m) + 1 ≤ 2 * S := by have := hsz_le (paramB σ m); omega
    calc (m + 1) * n * (Nat.size (paramB σ m) + 1)
        ≤ (2 * S) * S * (2 * S) := by gcongr; omega
      _ = 4 * S * S * S := by ring
      _ ≤ 8 * S * S * S := four_cube_le_eight_cube S
  have hlPack_S : paramTheta n m * (n + Nat.size n + 1) ≤ 4 * S * S := by
    have h1 : n + Nat.size n + 1 ≤ 3 * S := by have := hsz_le n; omega
    calc paramTheta n m * (n + Nat.size n + 1)
        ≤ S * (3 * S) := Nat.mul_le_mul hTheta_S h1
      _ = 3 * S * S := by ring
      _ ≤ 4 * S * S := by
        have h43 : 4 * S * S = 3 * S * S + S * S := by ring
        omega
  have hhi_S : Nat.size (dyadicRootBound n σ m) + 1 ≤ 8 * S := by
    have h1 : dyadicRootBound n σ m < 2 ^ (4 + Nat.size n + Nat.size σ + dyadicExp m) := by
      dsimp [dyadicRootBound]
      have hn' : n < 2 ^ Nat.size n := Nat.lt_size_self n
      have h8n : 8 * n < 2 ^ (4 + Nat.size n) := by
        rw [pow_add]; norm_num; omega
      calc 8 * n * 2 ^ Nat.size σ * 2 ^ dyadicExp m
          < 2 ^ (4 + Nat.size n) * 2 ^ Nat.size σ * 2 ^ dyadicExp m := by
            gcongr
        _ = 2 ^ (4 + Nat.size n + Nat.size σ + dyadicExp m) := by rw [← pow_add, ← pow_add]
    have h2 : Nat.size (dyadicRootBound n σ m) ≤ 4 + Nat.size n + Nat.size σ + dyadicExp m :=
      Nat.size_le.mpr h1
    have h3 : Nat.size n ≤ S := (hsz_le n).trans (by omega)
    have h4 : Nat.size σ ≤ S := (hsz_le σ).trans (by omega)
    omega
  exact ⟨by omega, by omega, by omega, by omega, hm_S, hB_S, hNs_S, hHt_S, hNt_S, hGamma_S,
    hTheta_S, hLB_S, hTB_S, hCB_S, hHout_S, hTouter_S, htot_le, hnn_S, hcand_S, hde_S,
    hePack_S, hlPack_S, hhi_S⟩

end InstDef

/-! ### Golden Loop Combinators: `existsP`, `sumMaskP`, `supP`, `sumP` -/

section GoldenCombinators

def existsP {E : Type} (lim : E → ℕ) (pred : E × ℕ → Bool) (env : E) : Bool :=
  forCappedAux (E := E) (S := Bool)
    (fun p => p.2.2 || pred (p.1, p.2.1))
    (fun _ => true) false env false (lim env)

theorem existsP_polyTime {E : Type} [BitstringEncoding E]
    (lim : E → ℕ) (pred : E × ℕ → Bool)
    (hlim : IsPolyTime lim) (hpred : IsPolyTime pred)
    (pT : Polynomial ℕ) (hT : ∀ env, lim env ≤ pT.eval (len env)) :
    IsPolyTime (existsP lim pred) := by
  have hbody : IsPolyTime (fun p : E × ℕ × Bool => p.2.2 || pred (p.1, p.2.1)) :=
    pt_or (PT.comp PT.snd PT.snd) (PT.comp hpred (PT.pair PT.fst (PT.comp PT.fst PT.snd)))
  have hcore := forCapped_polyTime _ lim (fun _ : E × Bool => true) false hbody hlim (PT.const true)
    pT (Polynomial.C 1) hT (fun _ _ _ => by rw [len_bool]; simp)
  have hres := PT.comp hcore (PT.pair PT.id' (PT.const false))
  exact hres

lemma existsP_eq {E : Type} (lim : E → ℕ) (pred : E × ℕ → Bool) (env : E) :
    existsP lim pred env = decide (∃ i : Fin (lim env), pred (env, i.1) = true) := by
  let body : E × ℕ × Bool → Bool := fun p => p.2.2 || pred (p.1, p.2.1)
  have hfor : ∀ k, forAux body env false k = decide (∃ i < k, pred (env, i) = true) := by
    intro k
    induction k with
    | zero => simp [forAux]
    | succ k ih =>
      rw [forAux, ih]
      simp only [body]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨i, hi, hp⟩ | hp)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
        · exact ⟨k, Nat.lt_succ_self k, hp⟩
      · rintro ⟨i, hi, hp⟩
        by_cases hik : i < k
        · exact Or.inl ⟨i, hik, hp⟩
        · have heq : i = k := by omega
          subst heq; exact Or.inr hp
  unfold existsP
  rw [forCappedAux_eq_forAux body (fun _ => true) false env false (lim env) (fun _ _ => rfl), hfor]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hp⟩; exact ⟨⟨i, hi⟩, hp⟩
  · rintro ⟨i, hp⟩; exact ⟨i.1, i.2, hp⟩

lemma fin_exists_congr_eq {m n : ℕ} (h : m = n) (P : ℕ → Prop) :
    (∃ i : Fin m, P i.1) ↔ ∃ i : Fin n, P i.1 := by subst h; rfl

lemma decide_fin_exists_congr {m n : ℕ} (h : m = n) (P : ℕ → Bool) :
    decide (∃ i : Fin m, P i.1 = true) = decide (∃ i : Fin n, P i.1 = true) := by subst h; rfl

lemma fin_sum_congr_eq {m n : ℕ} (h : m = n) (f : ℕ → ℕ) :
    (∑ i : Fin m, f i.1) = ∑ i : Fin n, f i.1 := by subst h; rfl

lemma fin_sup_congr_eq {m n : ℕ} (h : m = n) (f : ℕ → ℕ) :
    (Finset.univ.sup fun i : Fin m => f i.1) = Finset.univ.sup fun i : Fin n => f i.1 := by
  subst h; rfl

def sumMaskP {E : Type} (getU lim : E → ℕ) (pred : E × ℕ → Bool) (env : E) : ℕ :=
  forNatCapped (E := E)
    (fun p => if pred (p.1, p.2.1) then p.2.2 + pow2Cube (getU p.1) p.2.1 else p.2.2)
    lim (fun e => lim e + 1) env 0

theorem sumMaskP_polyTime {E : Type} [BitstringEncoding E]
    (getU lim : E → ℕ) (pred : E × ℕ → Bool)
    (hU : IsPolyTime getU) (hlim : IsPolyTime lim) (hpred : IsPolyTime pred)
    (pT : Polynomial ℕ) (hT : ∀ env, lim env ≤ pT.eval (len env)) :
    IsPolyTime (sumMaskP getU lim pred) := by
  have hbody : IsPolyTime (fun p : E × ℕ × ℕ =>
      if pred (p.1, p.2.1) then p.2.2 + pow2Cube (getU p.1) p.2.1 else p.2.2) :=
    PT.ite (PT.comp hpred (PT.pair PT.fst (PT.comp PT.fst PT.snd)))
      (pt_add (PT.comp PT.snd PT.snd)
        (PT.comp pow2Cube_polyTime (PT.pair (PT.comp hU PT.fst) (PT.comp PT.fst PT.snd))))
      (PT.comp PT.snd PT.snd)
  have hcore := forNatCapped_polyTime _ lim (fun e => lim e + 1) hbody hlim
    (pt_add hlim (PT.const 1)) pT (pT + Polynomial.C 1) hT (fun env => by
      simp only [Polynomial.eval_add, Polynomial.eval_C]; have := hT env; omega)
  have hres := PT.comp hcore (PT.pair PT.id' (PT.const 0))
  exact hres

lemma sumMaskP_eq {E : Type} (getU lim : E → ℕ) (pred : E × ℕ → Bool) (env : E)
    (hlim : lim env ≤ 8 * Nat.size (getU env) * Nat.size (getU env) * Nat.size (getU env)) :
    sumMaskP getU lim pred env =
      ∑ v : Fin (lim env), if pred (env, v.1) = true then 2 ^ v.1 else 0 := by
  let body : E × ℕ × ℕ → ℕ := fun p =>
    if pred (p.1, p.2.1) then p.2.2 + pow2Cube (getU p.1) p.2.1 else p.2.2
  have hfor : ∀ k ≤ lim env,
      forAux body env 0 k = ∑ v : Fin k, if pred (env, v.1) = true then 2 ^ v.1 else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [forAux]
    | succ k ih =>
      intro hk
      rw [forAux, ih (by omega), Fin.sum_univ_castSucc]
      simp only [body, Fin.val_castSucc, Fin.val_last]
      rw [pow2Cube_eq (getU env) k (by omega)]
      split_ifs <;> simp
  have hlt_pow : ∀ k, (∑ v : Fin k, if pred (env, v.1) = true then 2 ^ v.1 else 0) < 2 ^ k := by
    intro k
    calc _ ≤ ∑ v : Fin k, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
            split_ifs; exact le_rfl; exact Nat.zero_le _
      _ = ∑ i ∈ Finset.range k, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
      _ < 2 ^ k := by
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, pow_succ]; omega
  unfold sumMaskP forNatCapped
  rw [forCappedAux_eq_forAux]
  · exact hfor (lim env) le_rfl
  · intro i hi
    rw [hfor (i + 1) hi]
    simp only [decide_eq_true_eq]
    have h1 : Nat.size (∑ v : Fin (i + 1), if pred (env, v.1) = true then 2 ^ v.1 else 0) ≤ i + 1 :=
      Nat.size_le.mpr (hlt_pow (i + 1))
    omega

def supP {E : Type} (lim cap : E → ℕ) (val : E × ℕ → ℕ) (env : E) : ℕ :=
  forNatCapped (E := E) (fun p => max p.2.2 (val (p.1, p.2.1))) lim cap env 0

theorem supP_polyTime {E : Type} [BitstringEncoding E]
    (lim cap : E → ℕ) (val : E × ℕ → ℕ)
    (hlim : IsPolyTime lim) (hcap : IsPolyTime cap) (hval : IsPolyTime val)
    (pT pC : Polynomial ℕ)
    (hT : ∀ env, lim env ≤ pT.eval (len env)) (hC : ∀ env, cap env ≤ pC.eval (len env)) :
    IsPolyTime (supP lim cap val) := by
  have hbody : IsPolyTime (fun p : E × ℕ × ℕ => max p.2.2 (val (p.1, p.2.1))) :=
    pt_max (PT.comp PT.snd PT.snd) (PT.comp hval (PT.pair PT.fst (PT.comp PT.fst PT.snd)))
  have hcore := forNatCapped_polyTime _ lim cap hbody hlim hcap pT pC hT hC
  have hres := PT.comp hcore (PT.pair PT.id' (PT.const 0))
  exact hres

lemma supP_eq {E : Type} (lim cap : E → ℕ) (val : E × ℕ → ℕ) (env : E)
    (hcap : ∀ i < lim env, Nat.size (val (env, i)) ≤ cap env) :
    supP lim cap val env = Finset.univ.sup (fun i : Fin (lim env) => val (env, i.1)) := by
  let body : E × ℕ × ℕ → ℕ := fun p => max p.2.2 (val (p.1, p.2.1))
  have hfor : ∀ k, forAux body env 0 k = (Finset.range k).sup (fun i => val (env, i)) := by
    intro k
    induction k with
    | zero => simp [forAux]
    | succ k ih =>
      rw [forAux, ih, Finset.range_add_one, Finset.sup_insert, max_comm]
  unfold supP forNatCapped
  rw [forCappedAux_eq_forAux]
  · rw [hfor (lim env)]
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      exact Finset.le_sup (f := fun j : Fin (lim env) => val (env, j.1))
        (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)
    · refine Finset.sup_le fun i _ => ?_
      exact Finset.le_sup (f := fun j => val (env, j)) (Finset.mem_range.mpr i.2)
  · intro i hi
    rw [hfor (i + 1)]
    simp only [decide_eq_true_eq]
    rw [Nat.size_le]
    have hlt : (Finset.range (i + 1)).sup (fun j => val (env, j)) < 2 ^ cap env := by
      refine Finset.sup_lt_iff (by positivity) |>.mpr fun j hj => ?_
      have hj' : j < lim env := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
      exact Nat.size_le.mp (hcap j hj')
    exact hlt

def sumP {E : Type} (lim cap : E → ℕ) (val : E × ℕ → ℕ) (env : E) : ℕ :=
  forNatCapped (E := E) (fun p => p.2.2 + val (p.1, p.2.1)) lim cap env 0

theorem sumP_polyTime {E : Type} [BitstringEncoding E]
    (lim cap : E → ℕ) (val : E × ℕ → ℕ)
    (hlim : IsPolyTime lim) (hcap : IsPolyTime cap) (hval : IsPolyTime val)
    (pT pC : Polynomial ℕ)
    (hT : ∀ env, lim env ≤ pT.eval (len env)) (hC : ∀ env, cap env ≤ pC.eval (len env)) :
    IsPolyTime (sumP lim cap val) := by
  have hbody : IsPolyTime (fun p : E × ℕ × ℕ => p.2.2 + val (p.1, p.2.1)) :=
    pt_add (PT.comp PT.snd PT.snd) (PT.comp hval (PT.pair PT.fst (PT.comp PT.fst PT.snd)))
  have hcore := forNatCapped_polyTime _ lim cap hbody hlim hcap pT pC hT hC
  have hres := PT.comp hcore (PT.pair PT.id' (PT.const 0))
  exact hres

lemma sumP_eq {E : Type} (lim cap : E → ℕ) (val : E × ℕ → ℕ) (env : E)
    (hcap : Nat.size (∑ i : Fin (lim env), val (env, i.1)) ≤ cap env) :
    sumP lim cap val env = ∑ i : Fin (lim env), val (env, i.1) := by
  let body : E × ℕ × ℕ → ℕ := fun p => p.2.2 + val (p.1, p.2.1)
  have hfor : ∀ k, forAux body env 0 k = ∑ i ∈ Finset.range k, val (env, i) := by
    intro k
    induction k with
    | zero => simp [forAux]
    | succ k ih => rw [forAux, ih, Finset.sum_range_succ]
  unfold sumP forNatCapped
  rw [forCappedAux_eq_forAux]
  · rw [hfor (lim env), ← Fin.sum_univ_eq_sum_range (fun i => val (env, i))]
  · intro i hi
    rw [hfor (i + 1)]
    simp only [decide_eq_true_eq]
    have hle : (∑ j ∈ Finset.range (i + 1), val (env, j)) ≤ ∑ j : Fin (lim env), val (env, j.1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => val (env, j))]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    exact (Nat.size_le_size hle).trans hcap

end GoldenCombinators

/-! ### Polytime Bitmask & Reachability Operations -/

section BitmasksPoly

def clampN (I : Inst) : ℕ := min (iN I) (Nat.size (iU I))
def clampSig (I : Inst) : ℕ := min (iSig I) (Nat.size (iU I))
def clampM (I : Inst) : ℕ := min (iM I) (Nat.size (iU I))

theorem clampN_pt : IsPolyTime clampN := pt_min iN_pt (pt_size iU_pt)
theorem clampSig_pt : IsPolyTime clampSig := pt_min iSig_pt (pt_size iU_pt)
theorem clampM_pt : IsPolyTime clampM := pt_min iM_pt (pt_size iU_pt)

lemma clampN_le (I : Inst) : clampN I ≤ len I :=
  (Nat.min_le_right _ _).trans (iU_size_le_len I)
lemma clampSig_le (I : Inst) : clampSig I ≤ len I :=
  (Nat.min_le_right _ _).trans (iU_size_le_len I)
lemma clampM_le (I : Inst) : clampM I ≤ len I :=
  (Nat.min_le_right _ _).trans (iU_size_le_len I)

def stepMaskP (I : Inst) (mask a : ℕ) : ℕ :=
  sumMaskP (E := Inst × ℕ × ℕ) (fun e => iU e.1) (fun e => clampN e.1)
    (fun p => existsP (E := (Inst × ℕ × ℕ) × ℕ) (fun q => clampN q.1.1)
      (fun q => q.1.1.2.1.testBit q.2 && transBitP q.1.1.1 q.2 q.1.1.2.2 q.1.2) p)
    (I, mask, a)

theorem stepMaskP_polyTime : IsPolyTime (fun p : Inst × ℕ × ℕ => stepMaskP p.1 p.2.1 p.2.2) := by
  let Q := ((Inst × ℕ × ℕ) × ℕ) × ℕ
  have hq0 : IsPolyTime (fun q : Q => q) := PT.id'
  have hqI : IsPolyTime (fun q : Q => q.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst hq0))
  have hqMask : IsPolyTime (fun q : Q => q.1.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hq0)))
  have hqA : IsPolyTime (fun q : Q => q.1.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hq0)))
  have hqV : IsPolyTime (fun q : Q => q.1.2) := PT.comp PT.snd (PT.comp PT.fst hq0)
  have hqU : IsPolyTime (fun q : Q => q.2) := PT.comp PT.snd hq0
  have hqTr := PT.comp transBitP_pt (PT.pair hqI (PT.pair hqU (PT.pair hqA hqV)))
  have hqPred : IsPolyTime (fun q : Q => q.1.1.2.1.testBit q.2 && transBitP q.1.1.1 q.2 q.1.1.2.2 q.1.2) :=
    pt_and (pt_testBit hqMask hqU) hqTr
  have hinner := existsP_polyTime (E := (Inst × ℕ × ℕ) × ℕ) (fun q => clampN q.1.1)
    (fun q => q.1.1.2.1.testBit q.2 && transBitP q.1.1.1 q.2 q.1.1.2.2 q.1.2)
    (PT.comp clampN_pt (PT.comp PT.fst PT.fst)) hqPred
    Polynomial.X (fun q => by
      simp only [Polynomial.eval_X]
      exact (clampN_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q)))
  exact sumMaskP_polyTime (E := Inst × ℕ × ℕ) (fun e => iU e.1) (fun e => clampN e.1) _
    (PT.comp iU_pt PT.fst) (PT.comp clampN_pt PT.fst) hinner Polynomial.X (fun e => by
      simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))

lemma stepMaskP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (mask : ℕ) (a : Fin A.alphabetSize) :
    stepMaskP I mask a.1 = stepMask A mask a := by
  have hcl : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  unfold stepMaskP
  rw [sumMaskP_eq (hlim := by dsimp only; rw [hcl]; exact le_eight_cube hS1 hnS)]
  dsimp only
  rw [fin_sum_congr_eq hcl (fun v => if existsP (E := (Inst × ℕ × ℕ) × ℕ) (fun q => clampN q.1.1)
    (fun q => q.1.1.2.1.testBit q.2 && transBitP q.1.1.1 q.2 q.1.1.2.2 q.1.2) ((I, mask, a.1), v) = true
    then 2 ^ v else 0)]
  unfold stepMask
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [existsP_eq]
  dsimp only
  rw [decide_fin_exists_congr hcl (fun u => mask.testBit u && transBitP I u a.1 v.1)]
  have hiff : (∃ u : Fin A.stateCount, (mask.testBit u.1 && transBitP I u.1 a.1 v.1) = true) ↔
      (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧ A.transition u a v = true).Nonempty := by
    simp only [Bool.and_eq_true, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hm, ht⟩; exact ⟨u, hm, by rw [← hV.trans_eq u a v]; exact ht⟩
    · rintro ⟨u, hm, ht⟩; exact ⟨u, hm, by rw [hV.trans_eq u a v]; exact ht⟩
  by_cases h : (Finset.univ.filter fun u : Fin A.stateCount =>
      mask.testBit u.1 = true ∧ A.transition u a v = true).Nonempty
  · rw [if_pos (decide_eq_true (hiff.mpr h)), if_pos h]
  · rw [decide_eq_false (mt hiff.mp h), if_neg h]; simp

def isCanonMaskP (I : Inst) (mask a v u : ℕ) : Bool :=
  !existsP (E := (Inst × ℕ) × (ℕ × ℕ × ℕ)) (fun e => min e.2.2.2 (Nat.size (iU e.1.1)))
    (fun p => transBitP p.1.1.1 p.2 p.1.2.1 p.1.2.2.1 && p.1.1.2.testBit p.2)
    ((I, mask), (a, v, u))

theorem isCanonMaskP_polyTime :
    IsPolyTime (fun p : (Inst × ℕ) × (ℕ × ℕ × ℕ) => isCanonMaskP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := (Inst × ℕ) × (ℕ × ℕ × ℕ)
  have hp0 : IsPolyTime (fun p : E × ℕ => p) := PT.id'
  have hpI : IsPolyTime (fun p : E × ℕ => p.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst hp0))
  have hpMask : IsPolyTime (fun p : E × ℕ => p.1.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hp0))
  have hpA : IsPolyTime (fun p : E × ℕ => p.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst hp0))
  have hpV : IsPolyTime (fun p : E × ℕ => p.1.2.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst hp0)))
  have hpU : IsPolyTime (fun p : E × ℕ => p.2) := PT.comp PT.snd hp0
  have hpTr := PT.comp transBitP_pt (PT.pair hpI (PT.pair hpU (PT.pair hpA hpV)))
  have hpPred : IsPolyTime (fun p : E × ℕ => transBitP p.1.1.1 p.2 p.1.2.1 p.1.2.2.1 && p.1.1.2.testBit p.2) :=
    pt_and hpTr (pt_testBit hpMask hpU)
  have hEx := existsP_polyTime (E := E) (fun e => min e.2.2.2 (Nat.size (iU e.1.1)))
    (fun p => transBitP p.1.1.1 p.2 p.1.2.1 p.1.2.2.1 && p.1.1.2.testBit p.2)
    (pt_min (PT.comp PT.snd (PT.comp PT.snd PT.snd)) (pt_size (PT.comp iU_pt (PT.comp PT.fst PT.fst))))
    hpPred
    Polynomial.X (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e))))
  exact pt_not hEx

lemma isCanonMaskP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (mask : ℕ) (a : Fin A.alphabetSize) (v u : Fin A.stateCount) :
    isCanonMaskP I mask a.1 v.1 u.1 = isCanonMask A mask a v u := by
  unfold isCanonMaskP isCanonMask
  have hmin : min u.1 (Nat.size (iU I)) = u.1 := min_eq_left (le_trans (Nat.le_of_lt u.2) hnS)
  rw [existsP_eq]
  dsimp only
  rw [decide_fin_exists_congr hmin (fun u' => transBitP I u' a.1 v.1 && mask.testBit u')]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_exists,
    Bool.and_eq_true]
  constructor
  · intro h u' hu' htr
    have h1 := h ⟨u'.1, hu'⟩
    rw [hV.trans_eq u' a v] at h1
    exact Bool.eq_false_iff.mpr fun ht => h1 ⟨htr, ht⟩
  · intro h ⟨u', hu'⟩ ⟨htr, ht⟩
    let u'_fin : Fin A.stateCount := ⟨u', lt_trans hu' u.2⟩
    have htr' : A.transition u'_fin a v = true := by rw [← hV.trans_eq u'_fin a v]; exact htr
    have hf := h u'_fin hu' htr'
    rw [ht] at hf; exact Bool.noConfusion hf

def stepAnyMaskP (I : Inst) (mask : ℕ) : ℕ :=
  sumMaskP (E := Inst × ℕ) (fun e => iU e.1) (fun e => clampN e.1)
    (fun p => existsP (E := (Inst × ℕ) × ℕ) (fun q => clampN q.1.1)
      (fun q => q.1.1.2.testBit q.2 &&
        existsP (E := ((Inst × ℕ) × ℕ) × ℕ) (fun r => clampSig r.1.1.1)
          (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2) q) p)
    (I, mask)

theorem stepAnyMaskP_polyTime : IsPolyTime (fun p : Inst × ℕ => stepAnyMaskP p.1 p.2) := by
  let E1 := ((Inst × ℕ) × ℕ) × ℕ -- (((I, mask), v), u)
  have hr0 : IsPolyTime (fun r : E1 × ℕ => r) := PT.id'
  have hrI : IsPolyTime (fun r : E1 × ℕ => r.1.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst hr0)))
  have hrV : IsPolyTime (fun r : E1 × ℕ => r.1.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hr0))
  have hrU : IsPolyTime (fun r : E1 × ℕ => r.1.2) := PT.comp PT.snd (PT.comp PT.fst hr0)
  have hrA : IsPolyTime (fun r : E1 × ℕ => r.2) := PT.comp PT.snd hr0
  have hrPred := PT.comp transBitP_pt (PT.pair hrI (PT.pair hrU (PT.pair hrA hrV)))
  have hExA := existsP_polyTime (E := E1) (fun r => clampSig r.1.1.1)
    (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2)
    (PT.comp clampSig_pt (PT.comp PT.fst (PT.comp PT.fst PT.fst))) hrPred
    Polynomial.X (fun r => by
      simp only [Polynomial.eval_X]
      exact (clampSig_le r.1.1.1).trans ((len_fst_le r.1.1).trans ((len_fst_le r.1).trans (len_fst_le r))))
  let E2 := (Inst × ℕ) × ℕ -- ((I, mask), v)
  have hExU := existsP_polyTime (E := E2) (fun q => clampN q.1.1)
    (fun q => q.1.1.2.testBit q.2 && existsP (E := E1) (fun r => clampSig r.1.1.1)
      (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2) q)
    (PT.comp clampN_pt (PT.comp PT.fst PT.fst))
    (pt_and (pt_testBit (PT.comp PT.snd (PT.comp PT.fst PT.fst)) PT.snd) hExA)
    Polynomial.X (fun q => by
      simp only [Polynomial.eval_X]
      exact (clampN_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q)))
  exact sumMaskP_polyTime (E := Inst × ℕ) (fun e => iU e.1) (fun e => clampN e.1) _
    (PT.comp iU_pt PT.fst) (PT.comp clampN_pt PT.fst) hExU Polynomial.X (fun e => by
      simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))

lemma stepAnyMaskP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I)) (mask : ℕ) :
    stepAnyMaskP I mask = stepAnyMask A mask := by
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hclS : clampSig I = A.alphabetSize := by unfold clampSig; rw [hV.sig_eq, min_eq_left hσS]
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  unfold stepAnyMaskP
  rw [sumMaskP_eq (hlim := by dsimp only; rw [hclN]; exact le_eight_cube hS1 hnS)]
  dsimp only
  rw [fin_sum_congr_eq hclN (fun v => if existsP (E := (Inst × ℕ) × ℕ) (fun q => clampN q.1.1)
    (fun q => q.1.1.2.testBit q.2 &&
      existsP (E := ((Inst × ℕ) × ℕ) × ℕ) (fun r => clampSig r.1.1.1)
        (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2) q) ((I, mask), v) = true
    then 2 ^ v else 0)]
  unfold stepAnyMask
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [existsP_eq]
  dsimp only
  rw [decide_fin_exists_congr hclN (fun u =>
    mask.testBit u && existsP (E := ((Inst × ℕ) × ℕ) × ℕ) (fun r => clampSig r.1.1.1)
      (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2) (((I, mask), v.1), u))]
  have hiff : (∃ u : Fin A.stateCount, (mask.testBit u.1 &&
      existsP (fun r => clampSig r.1.1.1) (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2) (((I, mask), v.1), u.1)) = true) ↔
      (Finset.univ.filter fun u : Fin A.stateCount =>
        mask.testBit u.1 = true ∧
        (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).Nonempty := by
    simp only [Bool.and_eq_true, existsP_eq, decide_eq_true_eq, Finset.Nonempty,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hinner : ∀ u : Fin A.stateCount,
        (∃ a : Fin (clampSig I), transBitP I u.1 a.1 v.1 = true) ↔
        (∃ a : Fin A.alphabetSize, transBitP I u.1 a.1 v.1 = true) :=
      fun u => fin_exists_congr_eq hclS (fun a => transBitP I u.1 a v.1 = true)
    simp only [hinner]
    constructor
    · rintro ⟨u, hm, a, ht⟩; exact ⟨u, hm, a, by rw [← hV.trans_eq u a v]; exact ht⟩
    · rintro ⟨u, hm, a, ht⟩; exact ⟨u, hm, a, by rw [hV.trans_eq u a v]; exact ht⟩
  by_cases h : (Finset.univ.filter fun u : Fin A.stateCount =>
      mask.testBit u.1 = true ∧
      (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty).Nonempty
  · rw [if_pos (decide_eq_true (hiff.mpr h)), if_pos h]
  · rw [decide_eq_false (mt hiff.mp h), if_neg h]; simp

def reachMaskP (I : Inst) (p ℓ : ℕ) : ℕ :=
  forNatCapped (E := Inst × ℕ × ℕ)
    (fun q => stepAnyMaskP q.1.1 q.2.2)
    (fun e => min e.2.2 (Nat.size (iU e.1)))
    (fun e => clampN e.1 + 1)
    (I, p, ℓ) (pow2Cube (iU I) (min p (Nat.size (iU I))))

theorem reachMaskP_polyTime : IsPolyTime (fun p : Inst × ℕ × ℕ => reachMaskP p.1 p.2.1 p.2.2) := by
  let E := Inst × ℕ × ℕ
  have hcore := forNatCapped_polyTime (E := E)
    (fun q => stepAnyMaskP q.1.1 q.2.2)
    (fun e => min e.2.2 (Nat.size (iU e.1)))
    (fun e => clampN e.1 + 1)
    (PT.comp stepAnyMaskP_polyTime (PT.pair (PT.comp PT.fst PT.fst) (PT.comp PT.snd PT.snd)))
    (pt_min (PT.comp PT.snd PT.snd) (pt_size (PT.comp iU_pt PT.fst)))
    (pt_add (PT.comp clampN_pt PT.fst) (PT.const 1))
    Polynomial.X (Polynomial.X + Polynomial.C 1)
    (fun e => by simp only [Polynomial.eval_X]; exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1).trans (len_fst_le e)))
    (fun e => by simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; have := (clampN_le e.1).trans (len_fst_le e); omega)
  have hres := PT.comp hcore (PT.pair PT.id'
    (PT.comp pow2Cube_polyTime (PT.pair (PT.comp iU_pt PT.fst)
      (pt_min (PT.comp PT.fst PT.snd) (pt_size (PT.comp iU_pt PT.fst))))))
  exact hres

lemma reachMask_lt_two_pow (A : InputNFA) (p : Fin A.stateCount) :
    ∀ ℓ, reachMask A p ℓ < 2 ^ A.stateCount
  | 0 => by simp only [reachMask]; exact Nat.pow_lt_pow_right (by omega) p.2
  | ℓ + 1 => by
      unfold reachMask stepAnyMask
      calc _ ≤ ∑ v : Fin A.stateCount, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
              split_ifs; exact le_rfl; exact Nat.zero_le _
        _ = ∑ i ∈ Finset.range A.stateCount, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
        _ < 2 ^ A.stateCount := by
            clear p ℓ; induction A.stateCount with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma reachMaskP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I)) (p : Fin A.stateCount) (ℓ : ℕ)
    (hℓS : ℓ ≤ Nat.size (iU I)) :
    reachMaskP I p.1 ℓ = reachMask A p ℓ := by
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  have hpS : p.1 ≤ Nat.size (iU I) := le_trans (Nat.le_of_lt p.2) hnS
  have hp2 : pow2Cube (iU I) (min p.1 (Nat.size (iU I))) = 2 ^ p.1 := by
    rw [min_eq_left hpS, pow2Cube_eq (iU I) p.1 (le_eight_cube hS1 hpS)]
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  unfold reachMaskP forNatCapped
  dsimp only
  rw [min_eq_left hℓS, hp2]
  have hfor : ∀ t, forAux (E := Inst × ℕ × ℕ) (fun q => stepAnyMaskP q.1.1 q.2.2) (I, p.1, ℓ) (2 ^ p.1) t =
      reachMask A p t := by
    intro t; induction t with
    | zero => rfl
    | succ t iht => simp only [forAux, iht, reachMask]; exact stepAnyMaskP_eq hV hnS hσS _
  rw [forCappedAux_eq_forAux]
  · exact hfor ℓ
  · intro i _
    rw [hfor (i + 1)]
    simp only [hclN, decide_eq_true_eq]
    exact (Nat.size_le.mpr (reachMask_lt_two_pow A p (i + 1))).trans (Nat.le_succ _)

def reachOrStepP (I : Inst) (mask : ℕ) : ℕ :=
  let next := stepAnyMaskP I mask
  sumMaskP (E := Inst × ℕ × ℕ) (fun e => iU e.1) (fun e => clampN e.1)
    (fun p => p.1.2.1.testBit p.2 || p.1.2.2.testBit p.2) (I, mask, next)

theorem reachOrStepP_polyTime : IsPolyTime (fun p : Inst × ℕ => reachOrStepP p.1 p.2) := by
  have hsum := sumMaskP_polyTime (E := Inst × ℕ × ℕ) (fun e => iU e.1) (fun e => clampN e.1)
    (fun p => p.1.2.1.testBit p.2 || p.1.2.2.testBit p.2)
    (PT.comp iU_pt PT.fst) (PT.comp clampN_pt PT.fst)
    (pt_or (pt_testBit (PT.comp PT.fst (PT.comp PT.snd PT.fst)) PT.snd)
      (pt_testBit (PT.comp PT.snd (PT.comp PT.snd PT.fst)) PT.snd))
    Polynomial.X (fun e => by simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))
  have hres := PT.comp hsum (PT.pair PT.fst (PT.pair PT.snd stepAnyMaskP_polyTime))
  exact hres

lemma reachOrStepP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I)) (mask : ℕ) :
    reachOrStepP I mask = reachOrStep A mask := by
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  unfold reachOrStepP
  rw [stepAnyMaskP_eq hV hnS hσS mask, sumMaskP_eq (hlim := by dsimp only; rw [hclN]; exact le_eight_cube hS1 hnS)]
  dsimp only
  rw [fin_sum_congr_eq hclN (fun v => if (mask.testBit v || (stepAnyMask A mask).testBit v) = true then 2 ^ v else 0)]
  unfold reachOrStep
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : mask.testBit v.1 = true ∨ (stepAnyMask A mask).testBit v.1 = true
  · rw [if_pos (Bool.or_eq_true _ _ |>.mpr h), if_pos h]
  · rw [if_neg (fun ht => h (Bool.or_eq_true _ _ |>.mp ht)), if_neg h]

def allReachMaskP (I : Inst) (p : ℕ) : ℕ :=
  forNatCapped (E := Inst × ℕ)
    (fun q => reachOrStepP q.1.1 q.2.2)
    (fun e => clampN e.1)
    (fun e => clampN e.1 + 1)
    (I, p) (pow2Cube (iU I) (min p (Nat.size (iU I))))

theorem allReachMaskP_polyTime : IsPolyTime (fun p : Inst × ℕ => allReachMaskP p.1 p.2) := by
  have hcore := forNatCapped_polyTime (E := Inst × ℕ)
    (fun q => reachOrStepP q.1.1 q.2.2)
    (fun e => clampN e.1)
    (fun e => clampN e.1 + 1)
    (PT.comp reachOrStepP_polyTime (PT.pair (PT.comp PT.fst PT.fst) (PT.comp PT.snd PT.snd)))
    (PT.comp clampN_pt PT.fst)
    (pt_add (PT.comp clampN_pt PT.fst) (PT.const 1))
    Polynomial.X (Polynomial.X + Polynomial.C 1)
    (fun e => by simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))
    (fun e => by simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; have := (clampN_le e.1).trans (len_fst_le e); omega)
  have hres := PT.comp hcore (PT.pair PT.id'
    (PT.comp pow2Cube_polyTime (PT.pair (PT.comp iU_pt PT.fst)
      (pt_min PT.snd (pt_size (PT.comp iU_pt PT.fst))))))
  exact hres

lemma allReachMaskP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I)) (p : Fin A.stateCount) :
    allReachMaskP I p.1 = allReachMask A p := by
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  have hpS : p.1 ≤ Nat.size (iU I) := le_trans (Nat.le_of_lt p.2) hnS
  have hp2 : pow2Cube (iU I) (min p.1 (Nat.size (iU I))) = 2 ^ p.1 := by
    rw [min_eq_left hpS, pow2Cube_eq (iU I) p.1 (le_eight_cube hS1 hpS)]
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  unfold allReachMaskP allReachMask forNatCapped
  dsimp only
  rw [hclN, hp2]
  have hfor : ∀ t, forAux (E := Inst × ℕ) (fun q => reachOrStepP q.1.1 q.2.2) (I, p.1) (2 ^ p.1) t =
      (reachOrStep A)^[t] (2 ^ p.1) := by
    intro t; induction t with
    | zero => rfl
    | succ t iht => rw [forAux, iht, Function.iterate_succ_apply']; exact reachOrStepP_eq hV hnS hσS _
  have hlt : ∀ t, (reachOrStep A)^[t + 1] (2 ^ p.1) < 2 ^ A.stateCount := fun t => by
    rw [Function.iterate_succ_apply']
    unfold reachOrStep
    calc _ ≤ ∑ v : Fin A.stateCount, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
            split_ifs; exact le_rfl; exact Nat.zero_le _
      _ = ∑ i ∈ Finset.range A.stateCount, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
      _ < 2 ^ A.stateCount := by
          generalize A.stateCount = N; induction N with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  rw [forCappedAux_eq_forAux]
  · exact hfor A.stateCount
  · intro i _
    rw [hfor (i + 1)]
    simp only [hclN, decide_eq_true_eq]
    exact (Nat.size_le.mpr (hlt i)).trans (Nat.le_succ _)

def isActiveP (I : Inst) (p : ℕ) : Bool :=
  existsP (E := Inst × ℕ) (fun e => clampN e.1)
    (fun q => initBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.2).testBit q.1.2) (I, p) &&
  existsP (E := Inst × ℕ) (fun e => clampN e.1)
    (fun q => finalBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.1.2).testBit q.2) (I, p)

theorem isActiveP_polyTime : IsPolyTime (fun p : Inst × ℕ => isActiveP p.1 p.2) := by
  have hq0 : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q) := PT.id'
  have hqI : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.1.1) := PT.comp PT.fst (PT.comp PT.fst hq0)
  have hqP : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.1.2) := PT.comp PT.snd (PT.comp PT.fst hq0)
  have hqJ : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.2) := PT.comp PT.snd hq0
  have hInit := PT.comp initBitP_pt (PT.pair hqI hqJ)
  have hFin := PT.comp finalBitP_pt (PT.pair hqI hqJ)
  have h1pred : IsPolyTime (fun q : (Inst × ℕ) × ℕ => initBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.2).testBit q.1.2) :=
    pt_and hInit (pt_testBit (PT.comp allReachMaskP_polyTime (PT.pair hqI hqJ)) hqP)
  have h2pred : IsPolyTime (fun q : (Inst × ℕ) × ℕ => finalBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.1.2).testBit q.2) :=
    pt_and hFin (pt_testBit (PT.comp allReachMaskP_polyTime (PT.pair hqI hqP)) hqJ)
  have h1 := existsP_polyTime (E := Inst × ℕ) (fun e => clampN e.1)
    (fun q => initBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.2).testBit q.1.2)
    (PT.comp clampN_pt PT.fst) h1pred
    Polynomial.X (fun e => by simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))
  have h2 := existsP_polyTime (E := Inst × ℕ) (fun e => clampN e.1)
    (fun q => finalBitP q.1.1 q.2 && (allReachMaskP q.1.1 q.1.2).testBit q.2)
    (PT.comp clampN_pt PT.fst) h2pred
    Polynomial.X (fun e => by simp only [Polynomial.eval_X]; exact (clampN_le e.1).trans (len_fst_le e))
  exact pt_and h1 h2

lemma isActiveP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I)) (p : Fin A.stateCount) :
    isActiveP I p.1 = isActiveBool A p := by
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  unfold isActiveP isActiveBool
  rw [existsP_eq, existsP_eq]
  dsimp only
  rw [decide_fin_exists_congr hclN (fun q0 => initBitP I q0 && (allReachMaskP I q0).testBit p.1),
      decide_fin_exists_congr hclN (fun qf => finalBitP I qf && (allReachMaskP I p.1).testBit qf)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q0, h1, h2⟩, ⟨qf, h3, h4⟩⟩
    exact ⟨⟨q0, by rw [← hV.init_eq q0]; exact h1, by rw [← allReachMaskP_eq hV hnS hσS q0]; exact h2⟩,
           ⟨qf, by rw [← hV.final_eq qf]; exact h3, by rw [← allReachMaskP_eq hV hnS hσS p]; exact h4⟩⟩
  · rintro ⟨⟨q0, h1, h2⟩, ⟨qf, h3, h4⟩⟩
    exact ⟨⟨q0, by rw [hV.init_eq q0]; exact h1, by rw [allReachMaskP_eq hV hnS hσS q0]; exact h2⟩,
           ⟨qf, by rw [hV.final_eq qf]; exact h3, by rw [allReachMaskP_eq hV hnS hσS p]; exact h4⟩⟩

def hasActiveBlockP (I : Inst) : Bool :=
  existsP (E := Inst) (fun e => clampN e)
    (fun p => existsP (E := Inst × ℕ) (fun q => clampN q.1)
      (fun q => isActiveP q.1.1 q.1.2 &&
        (allReachMaskP q.1.1 q.2).testBit q.1.2 &&
        (reachMaskP q.1.1 q.1.2 (iM q.1.1)).testBit q.2) p) I

theorem hasActiveBlockP_polyTime : IsPolyTime hasActiveBlockP := by
  have hq0 : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q) := PT.id'
  have hqI : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.1.1) := PT.comp PT.fst (PT.comp PT.fst hq0)
  have hqP : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.1.2) := PT.comp PT.snd (PT.comp PT.fst hq0)
  have hqQ : IsPolyTime (fun q : (Inst × ℕ) × ℕ => q.2) := PT.comp PT.snd hq0
  have hqPred : IsPolyTime (fun q : (Inst × ℕ) × ℕ =>
      isActiveP q.1.1 q.1.2 &&
      (allReachMaskP q.1.1 q.2).testBit q.1.2 &&
      (reachMaskP q.1.1 q.1.2 (iM q.1.1)).testBit q.2) :=
    pt_and (pt_and (PT.comp isActiveP_polyTime (PT.pair hqI hqP))
      (pt_testBit (PT.comp allReachMaskP_polyTime (PT.pair hqI hqQ)) hqP))
      (pt_testBit (PT.comp reachMaskP_polyTime (PT.pair hqI (PT.pair hqP (PT.comp iM_pt hqI)))) hqQ)
  have hinner := existsP_polyTime (E := Inst × ℕ) (fun q => clampN q.1)
    (fun q => isActiveP q.1.1 q.1.2 &&
      (allReachMaskP q.1.1 q.2).testBit q.1.2 &&
      (reachMaskP q.1.1 q.1.2 (iM q.1.1)).testBit q.2)
    (PT.comp clampN_pt PT.fst) hqPred
    Polynomial.X (fun q => by simp only [Polynomial.eval_X]; exact (clampN_le q.1).trans (len_fst_le q))
  exact existsP_polyTime (E := Inst) clampN _ clampN_pt hinner Polynomial.X (fun e => by
    simp only [Polynomial.eval_X]; exact clampN_le e)

lemma hasActiveBlockP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    hasActiveBlockP I = hasActiveBlock A (blockLen A.stateCount A.alphabetSize k) := by
  have hb := validInst_bounds hV hσ hk hs
  have hnS : A.stateCount ≤ Nat.size (iU I) := hb.1
  have hσS : A.alphabetSize ≤ Nat.size (iU I) := hb.2.1
  have hmS : blockLen A.stateCount A.alphabetSize k ≤ Nat.size (iU I) := hb.2.2.2.2.1
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hm_eq : iM I = blockLen A.stateCount A.alphabetSize k := by
    unfold iM; rw [hV.n_eq, hV.sig_eq, hV.k_eq]
  unfold hasActiveBlockP hasActiveBlock
  rw [existsP_eq]
  rw [decide_fin_exists_congr hclN (fun p =>
    existsP (E := Inst × ℕ) (fun q => clampN q.1)
      (fun q => isActiveP q.1.1 q.1.2 && (allReachMaskP q.1.1 q.2).testBit q.1.2 &&
        (reachMaskP q.1.1 q.1.2 (iM q.1.1)).testBit q.2) (I, p))]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, existsP_eq, Bool.and_eq_true, hm_eq]
  constructor
  · rintro ⟨p, q, ⟨h1, h2⟩, h3⟩
    have hq' : q.1 < A.stateCount := hclN ▸ q.2
    let qf : Fin A.stateCount := ⟨q.1, hq'⟩
    exact ⟨p, qf, by rw [← isActiveP_eq hV hnS hσS p]; exact h1,
      by rw [← allReachMaskP_eq hV hnS hσS qf]; exact h2,
      by rw [← reachMaskP_eq hV hnS hσS p _ hmS]; exact h3⟩
  · rintro ⟨p, q, h1, h2, h3⟩
    exact ⟨p, ⟨q.1, hclN.symm ▸ q.2⟩, ⟨by rw [isActiveP_eq hV hnS hσS p]; exact h1,
      by rw [allReachMaskP_eq hV hnS hσS q]; exact h2⟩,
      by rw [reachMaskP_eq hV hnS hσS p _ hmS]; exact h3⟩

end BitmasksPoly

/-! ### Flat Bit-Array Packing (`ePack`, `listPack`) & `predMaxExpP` -/

section PackedTables

/-- Generic flat bit-array helper: reading and appending fixed-width slots of width `w`. -/
def getSlot (arr w idx : ℕ) : ℕ := (arr / 2 ^ (idx * w)) % 2 ^ w

lemma getSlot_zero (w idx : ℕ) : getSlot 0 w idx = 0 := by
  simp [getSlot]

lemma getSlot_append {arr w idx val : ℕ} (harr : arr < 2 ^ (idx * w)) (hval : val < 2 ^ w) :
    let arr' := arr + val * 2 ^ (idx * w)
    arr' < 2 ^ ((idx + 1) * w) ∧
    getSlot arr' w idx = val ∧
    ∀ j < idx, getSlot arr' w j = getSlot arr w j := by
  intro arr'
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (idx + 1) * w = w + idx * w := by ring
    rw [h1, pow_add]
    have h2 : val + 1 ≤ 2 ^ w := hval
    have h3 : (val + 1) * 2 ^ (idx * w) ≤ 2 ^ w * 2 ^ (idx * w) := Nat.mul_le_mul_right _ h2
    have h4 : val * 2 ^ (idx * w) + 2 ^ (idx * w) = (val + 1) * 2 ^ (idx * w) := by ring
    omega
  · unfold getSlot arr'
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt harr, zero_add,
        Nat.mod_eq_of_lt hval]
  · intro j hj
    unfold getSlot arr'
    have hsub : idx * w = (idx - j) * w + j * w := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hj)]
    have hge1 : w ≤ (idx - j) * w := by
      have : 1 ≤ idx - j := by omega
      calc w = 1 * w := (one_mul w).symm
        _ ≤ (idx - j) * w := Nat.mul_le_mul_right w this
    have hpow_split : 2 ^ (idx * w) = 2 ^ ((idx - j) * w) * 2 ^ (j * w) := by
      rw [hsub, pow_add]
    have hdvd : 2 ^ w ∣ 2 ^ ((idx - j) * w) := Nat.pow_dvd_pow 2 hge1
    rw [hpow_split, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, show val * (2 ^ w * c) = (val * c) * 2 ^ w by ring, Nat.add_mul_mod_self_right]

/-- Read/write exponent table `ePack` (slot `(ℓ * n + v)` of width `wE = size B + 1`). -/
def getE (I : Inst) (ePack ℓ v : ℕ) : ℕ :=
  getSlot ePack (iWE I) (ℓ * iN I + v)

def setE (I : Inst) (ePack ℓ v val : ℕ) : ℕ :=
  ePack + shiftLeftCube (iU I) val ((ℓ * iN I + v) * iWE I)

theorem getE_polyTime : IsPolyTime (fun p : (Inst × ℕ) × (ℕ × ℕ) => getE p.1.1 p.1.2 p.2.1 p.2.2) := by
  let X := (Inst × ℕ) × (ℕ × ℕ)
  have hp0 : IsPolyTime (fun p : X => p) := PT.id'
  have hI : IsPolyTime (fun p : X => p.1.1) := PT.comp PT.fst (PT.comp PT.fst hp0)
  have heP : IsPolyTime (fun p : X => p.1.2) := PT.comp PT.snd (PT.comp PT.fst hp0)
  have hℓ : IsPolyTime (fun p : X => p.2.1) := PT.comp PT.fst (PT.comp PT.snd hp0)
  have hv : IsPolyTime (fun p : X => p.2.2) := PT.comp PT.snd (PT.comp PT.snd hp0)
  have hslot := pt_mul (pt_add (pt_mul hℓ (PT.comp iN_pt hI)) hv) (PT.comp iWE_pt hI)
  exact pt_lowBits (pt_shiftRight heP hslot) (PT.comp iWE_pt hI)

theorem setE_polyTime :
    IsPolyTime (fun p : ((Inst × ℕ) × (ℕ × ℕ)) × ℕ => setE p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let X := ((Inst × ℕ) × (ℕ × ℕ)) × ℕ
  have hp0 : IsPolyTime (fun p : X => p) := PT.id'
  have hI : IsPolyTime (fun p : X => p.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst hp0))
  have hePack : IsPolyTime (fun p : X => p.1.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hp0))
  have hℓ : IsPolyTime (fun p : X => p.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst hp0))
  have hv : IsPolyTime (fun p : X => p.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst hp0))
  have hval : IsPolyTime (fun p : X => p.2) := PT.comp PT.snd hp0
  have hsh := pt_mul (pt_add (pt_mul hℓ (PT.comp iN_pt hI)) hv) (PT.comp iWE_pt hI)
  exact pt_add hePack (PT.comp shiftLeftCube_polyTime (PT.pair (PT.comp iU_pt hI) (PT.pair hval hsh)))

/-- Predicate: `ePack` agrees with `e` on all layers `ℓ < k_lay` and all states `v < n`,
and is strictly below `2 ^ (k_lay * n * wE)`. -/
def EPackMatches (A : InputNFA) (I : Inst) (k_lay : ℕ) (e : ℕ → Fin A.stateCount → ℕ) (ePack : ℕ) : Prop :=
  ePack < 2 ^ (k_lay * A.stateCount * iWE I) ∧
  ∀ ℓ < k_lay, ∀ v : Fin A.stateCount, getE I ePack ℓ v.1 = e ℓ v

/-- Pack/unpack list of `(u, mask)` entries (each `entry = u * 2^n + mask`, width `wEntry = n + size n + 1`). -/
def entryOf (I : Inst) (u mask : ℕ) : ℕ := shiftLeftSq (iU I) u (iN I) + mask
def getListU (I : Inst) (lPack idx : ℕ) : ℕ := getSlot lPack (iWEntry I) idx / 2 ^ iN I
def getListMask (I : Inst) (lPack idx : ℕ) : ℕ := getSlot lPack (iWEntry I) idx % 2 ^ iN I
def pushList (I : Inst) (lPack len u mask : ℕ) : ℕ :=
  lPack + shiftLeftCube (iU I) (entryOf I u mask) (len * iWEntry I)

theorem entryOf_polyTime : IsPolyTime (fun p : Inst × ℕ × ℕ => entryOf p.1 p.2.1 p.2.2) :=
  pt_add (PT.comp shiftLeftSq_polyTime
    (PT.pair (PT.comp iU_pt PT.fst) (PT.pair (PT.comp PT.fst PT.snd) (PT.comp iN_pt PT.fst))))
    (PT.comp PT.snd PT.snd)

theorem getListU_polyTime : IsPolyTime (fun p : Inst × ℕ × ℕ => getListU p.1 p.2.1 p.2.2) := by
  have hslot := pt_lowBits
    (pt_shiftRight (PT.comp PT.fst PT.snd)
      (pt_mul (PT.comp PT.snd PT.snd) (PT.comp iWEntry_pt PT.fst)))
    (PT.comp iWEntry_pt PT.fst)
  exact pt_shiftRight hslot (PT.comp iN_pt PT.fst)

theorem getListMask_polyTime : IsPolyTime (fun p : Inst × ℕ × ℕ => getListMask p.1 p.2.1 p.2.2) := by
  have hslot := pt_lowBits
    (pt_shiftRight (PT.comp PT.fst PT.snd)
      (pt_mul (PT.comp PT.snd PT.snd) (PT.comp iWEntry_pt PT.fst)))
    (PT.comp iWEntry_pt PT.fst)
  exact pt_lowBits hslot (PT.comp iN_pt PT.fst)

theorem pushList_polyTime :
    IsPolyTime (fun p : (Inst × ℕ × ℕ) × (ℕ × ℕ) => pushList p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let X := (Inst × ℕ × ℕ) × (ℕ × ℕ)
  have hp0 : IsPolyTime (fun p : X => p) := PT.id'
  have hI : IsPolyTime (fun p : X => p.1.1) := PT.comp PT.fst (PT.comp PT.fst hp0)
  have hlPack : IsPolyTime (fun p : X => p.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst hp0))
  have hlen : IsPolyTime (fun p : X => p.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst hp0))
  have hu : IsPolyTime (fun p : X => p.2.1) := PT.comp PT.fst (PT.comp PT.snd hp0)
  have hm : IsPolyTime (fun p : X => p.2.2) := PT.comp PT.snd (PT.comp PT.snd hp0)
  have hent := PT.comp entryOf_polyTime (PT.pair hI (PT.pair hu hm))
  have hsh := pt_mul hlen (PT.comp iWEntry_pt hI)
  exact pt_add hlPack (PT.comp shiftLeftCube_polyTime (PT.pair (PT.comp iU_pt hI) (PT.pair hent hsh)))

/-- Predicate: `(curLen, curPack)` faithfully encodes `curList : List (Fin A.stateCount × ℕ)`. -/
def ListPackMatches (A : InputNFA) (I : Inst) (curList : List (Fin A.stateCount × ℕ))
    (curLen curPack : ℕ) : Prop :=
  curLen = curList.length ∧
  curPack < 2 ^ (curLen * iWEntry I) ∧
  ∀ idx : Fin curList.length,
    (curList[idx]).2 < 2 ^ A.stateCount ∧
    getListU I curPack idx.1 = (curList[idx]).1.1 ∧
    getListMask I curPack idx.1 = (curList[idx]).2

lemma entryOf_spec {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (u : Fin A.stateCount) (mask : ℕ) (hm : mask < 2 ^ A.stateCount) :
    entryOf I u.1 mask = u.1 * 2 ^ A.stateCount + mask ∧
    entryOf I u.1 mask < 2 ^ iWEntry I ∧
    entryOf I u.1 mask / 2 ^ A.stateCount = u.1 ∧
    entryOf I u.1 mask % 2 ^ A.stateCount = mask := by
  have hS1 : 1 ≤ Nat.size (iU I) := by rw [hV.u_eq, bitsPack_size]; omega
  have heq : entryOf I u.1 mask = u.1 * 2 ^ A.stateCount + mask := by
    unfold entryOf; rw [hV.n_eq, shiftLeftSq_eq (iU I) u.1 A.stateCount (by nlinarith)]
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]; unfold iWEntry; rw [hV.n_eq]
    have hu_lt : u.1 + 1 ≤ 2 ^ Nat.size A.stateCount := by
      have h1 : A.stateCount < 2 ^ Nat.size A.stateCount := Nat.lt_size_self _
      have := u.2; omega
    have hpow : 2 ^ (A.stateCount + Nat.size A.stateCount + 1) =
        2 * (2 ^ Nat.size A.stateCount * 2 ^ A.stateCount) := by
      rw [pow_succ, pow_add]; ring
    have h1 : (u.1 + 1) * 2 ^ A.stateCount ≤ 2 ^ Nat.size A.stateCount * 2 ^ A.stateCount :=
      Nat.mul_le_mul_right _ hu_lt
    have h2 : u.1 * 2 ^ A.stateCount + 2 ^ A.stateCount = (u.1 + 1) * 2 ^ A.stateCount := by ring
    omega
  · rw [heq, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]
  · rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- Computable polytime `predMaxExpComp` on `ePack`. -/
def predMaxExpP (I : Inst) (p ePack ℓ v : ℕ) : ℕ :=
  let rm := reachMaskP I p ℓ
  supP (E := (Inst × ℕ × ℕ) × (ℕ × ℕ)) (fun e => clampN e.1.1) (fun e => iWE e.1.1)
    (fun q =>
      if q.1.2.2.testBit q.2 &&
         existsP (E := ((Inst × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (fun r => clampSig r.1.1.1)
           (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1) q
      then getE q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
      else 0)
    ((I, ePack, ℓ), (v, rm))

theorem predMaxExpP_polyTime :
    IsPolyTime (fun p : (Inst × ℕ × ℕ) × (ℕ × ℕ) => predMaxExpP p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  -- Arguments packed as `((I, p, ePack), (ℓ, v))`
  let E := (Inst × ℕ × ℕ) × (ℕ × ℕ) -- ((I, ePack, ℓ), (v, rm))
  have hr0 : IsPolyTime (fun r : (E × ℕ) × ℕ => r) := PT.id'
  have hrI : IsPolyTime (fun r : (E × ℕ) × ℕ => r.1.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst hr0)))
  have hrU : IsPolyTime (fun r : (E × ℕ) × ℕ => r.1.2) := PT.comp PT.snd (PT.comp PT.fst hr0)
  have hrA : IsPolyTime (fun r : (E × ℕ) × ℕ => r.2) := PT.comp PT.snd hr0
  have hrV : IsPolyTime (fun r : (E × ℕ) × ℕ => r.1.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst hr0)))
  have hrPred := PT.comp transBitP_pt (PT.pair hrI (PT.pair hrU (PT.pair hrA hrV)))
  have hExA := existsP_polyTime (E := E × ℕ) (fun r => clampSig r.1.1.1)
    (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1)
    (PT.comp clampSig_pt (PT.comp PT.fst (PT.comp PT.fst PT.fst))) hrPred
    Polynomial.X (fun r => by
      simp only [Polynomial.eval_X]
      exact (clampSig_le r.1.1.1).trans ((len_fst_le r.1.1).trans ((len_fst_le r.1).trans (len_fst_le r))))
  have hI_q : IsPolyTime (fun q : E × ℕ => q.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have heP_q : IsPolyTime (fun q : E × ℕ => q.1.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hℓ_q : IsPolyTime (fun q : E × ℕ => q.1.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hrm_q : IsPolyTime (fun q : E × ℕ => q.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hval : IsPolyTime (fun q : E × ℕ =>
      if q.1.2.2.testBit q.2 &&
         existsP (E := E × ℕ) (fun r => clampSig r.1.1.1)
           (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1) q
      then getE q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
      else 0) :=
    PT.ite (pt_and (pt_testBit hrm_q PT.snd) hExA)
      (PT.comp getE_polyTime (PT.pair (PT.pair hI_q heP_q) (PT.pair hℓ_q PT.snd)))
      (PT.const 0)
  have hsup := supP_polyTime (E := E) (fun e => clampN e.1.1) (fun e => iWE e.1.1) _
    (PT.comp clampN_pt (PT.comp PT.fst PT.fst))
    (PT.comp iWE_pt (PT.comp PT.fst PT.fst))
    hval
    Polynomial.X (Polynomial.C 6 * Polynomial.X + Polynomial.C 12)
    (fun e => by simp only [Polynomial.eval_X]; exact (clampN_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
    (fun e => by
      unfold iWE iB iM paramB blockLen
      have h1 : Nat.size (iN e.1.1) ≤ len e.1.1 :=
        (nat_size_le_len _).trans ((len_fst_le e.1.1.1.2).trans ((len_snd_le e.1.1.1).trans (len_fst_le e.1.1)))
      have h2 : Nat.size (iSig e.1.1) ≤ len e.1.1 :=
        (nat_size_le_len _).trans ((len_snd_le e.1.1.1.2).trans ((len_snd_le e.1.1.1).trans (len_fst_le e.1.1)))
      have h3 : Nat.size (iK e.1.1) ≤ len e.1.1 :=
        (nat_size_le_len _).trans ((len_fst_le e.1.1.2.1).trans ((len_fst_le e.1.1.2).trans (len_snd_le e.1.1)))
      have hle_e : len e.1.1 ≤ len e := (len_fst_le e.1).trans (len_fst_le e)
      have hsz_mul : ∀ x y, Nat.size (x * y) ≤ Nat.size x + Nat.size y := fun x y => by
        rw [Nat.size_le, pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
      have hsz_nσ : Nat.size (iN e.1.1 * iSig e.1.1) ≤ 2 * len e.1.1 := (hsz_mul _ _).trans (by omega)
      have hsz_sum : Nat.size (iN e.1.1 * iSig e.1.1 + iN e.1.1 + 5) ≤ 3 * len e.1.1 + 5 := by
        have ha := size_add_le (iN e.1.1 * iSig e.1.1) (iN e.1.1)
        have hb := size_add_le (iN e.1.1 * iSig e.1.1 + iN e.1.1) 5
        have h5 : Nat.size 5 = 3 := by decide
        omega
      have hsz_m : Nat.size (iK e.1.1 * (iN e.1.1 * iSig e.1.1 + iN e.1.1 + 5)) ≤ 4 * len e.1.1 + 5 :=
        (hsz_mul _ _).trans (by omega)
      have hsz_ss : Nat.size (Nat.size (iSig e.1.1)) ≤ len e.1.1 :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans h2
      have hsz_B : Nat.size (iK e.1.1 * (iN e.1.1 * iSig e.1.1 + iN e.1.1 + 5) * Nat.size (iSig e.1.1) + 2) ≤
          5 * len e.1.1 + 9 := by
        have ha := hsz_mul (iK e.1.1 * (iN e.1.1 * iSig e.1.1 + iN e.1.1 + 5)) (Nat.size (iSig e.1.1))
        have hb := size_add_le (iK e.1.1 * (iN e.1.1 * iSig e.1.1 + iN e.1.1 + 5) * Nat.size (iSig e.1.1)) 2
        have h2s : Nat.size 2 = 2 := by decide
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  -- Wire inputs `((I, p, ePack), (ℓ, v)) ↦ ((I, ePack, ℓ), (v, reachMaskP I p ℓ))`
  let X := (Inst × ℕ × ℕ) × (ℕ × ℕ)
  have hx0 : IsPolyTime (fun p : X => p) := PT.id'
  have hI : IsPolyTime (fun p : X => p.1.1) := PT.comp PT.fst (PT.comp PT.fst hx0)
  have hp : IsPolyTime (fun p : X => p.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst hx0))
  have heP : IsPolyTime (fun p : X => p.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst hx0))
  have hℓ : IsPolyTime (fun p : X => p.2.1) := PT.comp PT.fst (PT.comp PT.snd hx0)
  have hv : IsPolyTime (fun p : X => p.2.2) := PT.comp PT.snd (PT.comp PT.snd hx0)
  have hrm := PT.comp reachMaskP_polyTime (PT.pair hI (PT.pair hp hℓ))
  have hres := PT.comp hsup (PT.pair (PT.pair hI (PT.pair heP hℓ)) (PT.pair hv hrm))
  exact hres

lemma predMaxExpP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hnS : A.stateCount ≤ Nat.size (iU I))
    (hσS : A.alphabetSize ≤ Nat.size (iU I))
    {k_lay : ℕ} {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ}
    (hE : EPackMatches A I k_lay e ePack)
    (p : Fin A.stateCount) (ℓ : ℕ) (hℓ : ℓ < k_lay) (hℓS : ℓ ≤ Nat.size (iU I))
    (v : Fin A.stateCount) :
    predMaxExpP I p.1 ePack ℓ v.1 = predMaxExpComp A p e ℓ v := by
  have hclN : clampN I = A.stateCount := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hclS : clampSig I = A.alphabetSize := by unfold clampSig; rw [hV.sig_eq, min_eq_left hσS]
  unfold predMaxExpP
  rw [reachMaskP_eq hV hnS hσS p ℓ hℓS, supP_eq (hcap := fun u _ => by
    dsimp only; split_ifs
    · unfold getE getSlot
      exact Nat.size_le.mpr (Nat.mod_lt _ (by positivity))
    · simp)]
  dsimp only
  rw [fin_sup_congr_eq hclN (fun u =>
    if ((reachMask A p ℓ).testBit u &&
        existsP (E := ((Inst × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (fun r => clampSig r.1.1.1)
          (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1) (((I, ePack, ℓ), (v.1, reachMask A p ℓ)), u)) = true
    then getE I ePack ℓ u else 0)]
  unfold predMaxExpComp
  apply le_antisymm
  · refine Finset.sup_le fun u _ => ?_
    rw [existsP_eq]
    dsimp only
    rw [decide_fin_exists_congr hclS (fun a => transBitP I u.1 a v.1)]
    by_cases hcond : ((reachMask A p ℓ).testBit u.1 &&
        decide (∃ a : Fin A.alphabetSize, transBitP I u.1 a.1 v.1 = true)) = true
    · rw [if_pos hcond, hE.2 ℓ hℓ u]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hrm, a, htr⟩ := hcond
      have hmem : u ∈ Finset.univ.filter (fun u : Fin A.stateCount =>
          (reachMask A p ℓ).testBit u.1 = true ∧
          (Finset.univ.filter fun a : Fin A.alphabetSize => A.transition u a v = true).Nonempty) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hrm, ⟨a, ?_⟩⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ a, by rw [← hV.trans_eq u a v]; exact htr⟩
      exact Finset.le_sup (f := e ℓ) hmem
    · rw [if_neg hcond]; exact Nat.zero_le _
  · refine Finset.sup_le fun u hu => ?_
    obtain ⟨_, hrm, a, ha⟩ := Finset.mem_filter.mp hu
    have htr : transBitP I u.1 a.1 v.1 = true := by
      rw [hV.trans_eq u a v]; exact (Finset.mem_filter.mp ha).2
    have hcond : ((reachMask A p ℓ).testBit u.1 &&
        existsP (fun r => clampSig r.1.1.1) (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1)
          (((I, ePack, ℓ), (v.1, reachMask A p ℓ)), u.1)) = true := by
      rw [existsP_eq]; dsimp only
      rw [decide_fin_exists_congr hclS (fun a' => transBitP I u.1 a' v.1)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hrm, a, htr⟩
    have hle := Finset.le_sup (f := fun u : Fin A.stateCount =>
      if ((reachMask A p ℓ).testBit u.1 &&
          existsP (fun r => clampSig r.1.1.1) (fun r => transBitP r.1.1.1.1 r.1.2 r.2 r.1.1.2.1)
            (((I, ePack, ℓ), (v.1, reachMask A p ℓ)), u.1)) = true
      then getE I ePack ℓ u.1 else 0) (Finset.mem_univ u)
    rw [if_pos hcond, hE.2 ℓ hℓ u] at hle
    exact hle

end PackedTables

/-! ### Polytime `concreteLayerStep`, `concreteTrial`, and `layerUpdate` -/

section TrialAndLayerPoly

/-- Check if all bits `baseOff + bit` (`bit < d`) in the tape are `true`. -/
def bitsPassP (I : Inst) (baseOff d : ℕ) : Bool :=
  !existsP (E := Inst × ℕ × ℕ) (fun e => min (iB e.1) (Nat.size (iU e.1)))
    (fun q => decide (q.2 < q.1.2.2) && !tapeBitP q.1.1 (q.1.2.1 + q.2))
    (I, baseOff, d)

theorem bitsPassP_polyTime :
    IsPolyTime (fun p : Inst × ℕ × ℕ => bitsPassP p.1 p.2.1 p.2.2) := by
  let E := Inst × ℕ × ℕ
  have hq0 : IsPolyTime (fun q : E × ℕ => q) := PT.id'
  have hqI : IsPolyTime (fun q : E × ℕ => q.1.1) := PT.comp PT.fst (PT.comp PT.fst hq0)
  have hqOff : IsPolyTime (fun q : E × ℕ => q.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst hq0))
  have hqD : IsPolyTime (fun q : E × ℕ => q.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst hq0))
  have hqB : IsPolyTime (fun q : E × ℕ => q.2) := PT.comp PT.snd hq0
  have hTb := PT.comp tapeBitP_pt (PT.pair hqI (pt_add hqOff hqB))
  have hqPred : IsPolyTime (fun q : E × ℕ => decide (q.2 < q.1.2.2) && !tapeBitP q.1.1 (q.1.2.1 + q.2)) :=
    pt_and (pt_lt hqB hqD) (pt_not hTb)
  have hEx := existsP_polyTime (E := E) (fun e => min (iB e.1) (Nat.size (iU e.1)))
    (fun q => decide (q.2 < q.1.2.2) && !tapeBitP q.1.1 (q.1.2.1 + q.2))
    (pt_min (PT.comp iB_pt PT.fst) (pt_size (PT.comp iU_pt PT.fst))) hqPred
    Polynomial.X (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1).trans (len_fst_le e)))
  exact pt_not hEx

lemma bitsPassP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I)
    (hBS : paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤ Nat.size (iU I))
    (baseOff d : ℕ)
    (hbase : baseOff + paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length) :
    bitsPassP I baseOff d =
      bitsPass (fun bit : Fin (paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k)) =>
        tape ⟨baseOff + bit.1, Nat.lt_of_lt_of_le (by have := bit.2; omega) hbase⟩) d := by
  set B := paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k)
  have hB_eq : iB I = B := by unfold iB iM; rw [hV.n_eq, hV.sig_eq, hV.k_eq]
  have hmin : min (iB I) (Nat.size (iU I)) = B := by rw [hB_eq, min_eq_left hBS]
  unfold bitsPassP bitsPass
  rw [existsP_eq]
  dsimp only
  rw [decide_fin_exists_congr hmin (fun bit => decide (bit < d) && !tapeBitP I (baseOff + bit))]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_exists,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h bit hlt
    have h1 := h bit
    rw [hV.tape_eq ⟨baseOff + bit.1, Nat.lt_of_lt_of_le (by have := bit.2; omega) hbase⟩] at h1
    cases hb : tape ⟨baseOff + bit.1, Nat.lt_of_lt_of_le (by have := bit.2; omega) hbase⟩
    · exfalso; exact h1 ⟨hlt, hb⟩
    · rfl
  · intro h bit ⟨hlt, hf⟩
    have ht := h bit hlt
    rw [hV.tape_eq ⟨baseOff + bit.1, Nat.lt_of_lt_of_le (by have := bit.2; omega) hbase⟩] at hf
    rw [ht] at hf; exact Bool.noConfusion hf

/-- Candidate-list flattening lemma: `candList n σ L` has length `n * σ * L` and known `c`-th entry! -/
def candList (n σ L : ℕ) : List (Fin n × Fin σ × Fin L) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange σ).flatMap fun a =>
      (List.finRange L).map fun idx => (v, a, idx)

lemma candList_length (n σ L : ℕ) : (candList n σ L).length = n * σ * L := by
  have h1 : ∀ (v : Fin n),
      ((List.finRange σ).flatMap fun a => (List.finRange L).map fun idx => (v, a, idx)).length =
      σ * L := fun v => by
    simp only [List.length_flatMap, Function.comp_def, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  unfold candList
  simp only [List.length_flatMap, Function.comp_def, h1, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  ring

lemma candList_getElem (n σ L : ℕ) (c : ℕ) (hc : c < n * σ * L) :
    have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hc
    have hσ : 0 < σ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hc
    have hv : (c / L) / σ < n := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hL hσ)]
      have : n * (L * σ) = n * σ * L := by ring
      omega
    (candList n σ L)[c]'(by rw [candList_length]; exact hc) =
      (⟨(c / L) / σ, hv⟩, ⟨(c / L) % σ, Nat.mod_lt _ hσ⟩, ⟨c % L, Nat.mod_lt _ hL⟩) := by
  intro hL hσ hv
  let v : Fin n := ⟨(c / L) / σ, hv⟩
  let a : Fin σ := ⟨(c / L) % σ, Nat.mod_lt _ hσ⟩
  let idx : Fin L := ⟨c % L, Nat.mod_lt _ hL⟩
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β), l.flatMap g = (l.map g).flatten := by
    intro α β l g; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hmap_fr : ∀ {α : Type} (k : ℕ) (g : Fin k → α), (List.finRange k).map g = List.ofFn g :=
    fun k g => List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
  have hc_eq : c = (v.1 * σ + a.1) * L + idx.1 := by
    have h1 : (c / L) / σ * σ + (c / L) % σ = c / L := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (c / L) σ
    have h2 : c / L * L + c % L = c := by rw [Nat.mul_comm]; exact Nat.div_add_mod c L
    dsimp [v, a, idx]; rw [h1, h2]
  have h1 : ∀ v' : Fin n,
      ((List.finRange σ).flatMap fun a' => (List.finRange L).map fun idx' => (v', a', idx')).length =
        σ * L := fun v' => by
    simp only [List.length_flatMap, Function.comp_def, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  let f1 : Fin n → List (Fin n × Fin σ × Fin L) := fun v' =>
    (List.finRange σ).flatMap fun a' => (List.finRange L).map fun idx' => (v', a', idx')
  have hcand_eq : candList n σ L = (List.ofFn f1).flatten := by
    unfold candList; rw [hflat, hmap_fr]
  have hlt_aL : a.1 * L + idx.1 < σ * L := by
    have ha' : a.1 + 1 ≤ σ := a.2
    have hi' : idx.1 < L := idx.2
    have hm : (a.1 + 1) * L ≤ σ * L := Nat.mul_le_mul_right L ha'
    have hr : a.1 * L + L = (a.1 + 1) * L := by ring
    omega
  have hstep1 := list_flatten_getElem_const f1 h1 v ⟨a.1 * L + idx.1, hlt_aL⟩
  have hf1_eq : f1 v = (List.ofFn fun a' : Fin σ => (List.finRange L).map fun idx' => (v, a', idx')).flatten := by
    dsimp [f1]; rw [hflat, hmap_fr]
  have hstep2 := list_flatten_getElem_const
    (fun a' : Fin σ => (List.finRange L).map fun idx' => (v, a', idx'))
    (fun _ => by simp) a idx
  have hmul_eq : v.1 * (σ * L) + (a.1 * L + idx.1) = c := by rw [hc_eq]; ring
  have hget1 : (candList n σ L)[c]'(by rw [candList_length]; exact hc) =
      (List.ofFn f1).flatten[v.1 * (σ * L) + (a.1 * L + idx.1)]'(by
        rw [← hcand_eq, candList_length, hmul_eq]; exact hc) := by
    simp only [hcand_eq, hmul_eq]
  rw [hget1, hstep1]
  simp only [hf1_eq]
  rw [hstep2]
  simp [v, a, idx]

/-- Edge-pass predicate for candidate `c` in `layerStepP`. -/
def candEdgePass (I : Inst) (p ePack ℓ layerOff curLen curPack rmNext cand : ℕ) : Bool :=
  let idx := cand % curLen
  let va := cand / curLen
  let a := va % iSig I
  let v := va / iSig I
  let u := getListU I curPack idx
  let mask := getListMask I curPack idx
  let emax := predMaxExpP I p ePack ℓ v
  let eu := getE I ePack ℓ u
  let bitBase := layerOff + (((v * iSig I + a) * iTheta I + idx) * 2) * iB I
  rmNext.testBit v &&
  transBitP I u a v &&
  isCanonMaskP I mask a v u &&
  decide (idx < iTheta I) &&
  bitsPassP I bitBase (emax - eu)

/-- Post-pass predicate for candidate `c` in `layerStepP`. -/
def candPostPass (I : Inst) (p ePack ℓ layerOff curLen cand : ℕ) : Bool :=
  let idx := cand % curLen
  let va := cand / curLen
  let a := va % iSig I
  let v := va / iSig I
  let emax := predMaxExpP I p ePack ℓ v
  let ev1 := getE I ePack (ℓ + 1) v
  let bitBase := layerOff + (((v * iSig I + a) * iTheta I + idx) * 2 + 1) * iB I
  decide (idx < iTheta I) &&
  bitsPassP I bitBase (ev1 - emax)

/-- Environment tuple for `layerStepP`:
`((I, p, ePack, ℓ), (layerOff, curLen, curPack, rmNext))`. -/
abbrev LStepEnv := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))

def lsI (E : LStepEnv) : Inst := E.1.1.1
def lsP (E : LStepEnv) : ℕ := E.1.1.2
def lsEPack (E : LStepEnv) : ℕ := E.1.2.1
def lsEll (E : LStepEnv) : ℕ := E.1.2.2
def lsOff (E : LStepEnv) : ℕ := E.2.1.1
def lsLen (E : LStepEnv) : ℕ := E.2.1.2
def lsPack (E : LStepEnv) : ℕ := E.2.2.1
def lsRm (E : LStepEnv) : ℕ := E.2.2.2

theorem lsI_pt : IsPolyTime lsI := by unfold lsI; exact PT.comp PT.fst (PT.comp PT.fst PT.fst)
theorem lsP_pt : IsPolyTime lsP := by unfold lsP; exact PT.comp PT.snd (PT.comp PT.fst PT.fst)
theorem lsEPack_pt : IsPolyTime lsEPack := by unfold lsEPack; exact PT.comp PT.fst (PT.comp PT.snd PT.fst)
theorem lsEll_pt : IsPolyTime lsEll := by unfold lsEll; exact PT.comp PT.snd (PT.comp PT.snd PT.fst)
theorem lsOff_pt : IsPolyTime lsOff := by unfold lsOff; exact PT.comp PT.fst (PT.comp PT.fst PT.snd)
theorem lsLen_pt : IsPolyTime lsLen := by unfold lsLen; exact PT.comp PT.snd (PT.comp PT.fst PT.snd)
theorem lsPack_pt : IsPolyTime lsPack := by unfold lsPack; exact PT.comp PT.fst (PT.comp PT.snd PT.snd)
theorem lsRm_pt : IsPolyTime lsRm := by unfold lsRm; exact PT.comp PT.snd (PT.comp PT.snd PT.snd)

theorem candEdgePass_polyTime :
    IsPolyTime (fun p : LStepEnv × ℕ =>
      candEdgePass (lsI p.1) (lsP p.1) (lsEPack p.1) (lsEll p.1) (lsOff p.1) (lsLen p.1) (lsPack p.1) (lsRm p.1) p.2) := by
  have hp0 : IsPolyTime (fun p : LStepEnv × ℕ => p) := PT.id'
  have hFst : IsPolyTime (fun p : LStepEnv × ℕ => p.1) := PT.comp PT.fst hp0
  have hC : IsPolyTime (fun p : LStepEnv × ℕ => p.2) := PT.comp PT.snd hp0
  have hI := PT.comp lsI_pt hFst
  have hP := PT.comp lsP_pt hFst
  have hEP := PT.comp lsEPack_pt hFst
  have hEll := PT.comp lsEll_pt hFst
  have hOff := PT.comp lsOff_pt hFst
  have hLen := PT.comp lsLen_pt hFst
  have hPack := PT.comp lsPack_pt hFst
  have hRm := PT.comp lsRm_pt hFst
  have hIdx := pt_mod hC hLen
  have hVA := pt_div hC hLen
  have hSig := PT.comp iSig_pt hI
  have hA := pt_mod hVA hSig
  have hV := pt_div hVA hSig
  have hU := PT.comp getListU_polyTime (PT.pair hI (PT.pair hPack hIdx))
  have hMask := PT.comp getListMask_polyTime (PT.pair hI (PT.pair hPack hIdx))
  have hEmax := PT.comp predMaxExpP_polyTime (PT.pair (PT.pair hI (PT.pair hP hEP)) (PT.pair hEll hV))
  have hEu := PT.comp getE_polyTime (PT.pair (PT.pair hI hEP) (PT.pair hEll hU))
  have hBase := pt_add hOff (pt_mul (pt_mul (pt_add (pt_mul (pt_add (pt_mul hV hSig) hA)
    (PT.comp iTheta_pt hI)) hIdx) (PT.const 2)) (PT.comp iB_pt hI))
  have hres := pt_and (pt_and (pt_and (pt_and
      (pt_testBit hRm hV)
      (PT.comp transBitP_pt (PT.pair hI (PT.pair hU (PT.pair hA hV)))))
      (PT.comp isCanonMaskP_polyTime (PT.pair (PT.pair hI hMask) (PT.pair hA (PT.pair hV hU)))))
      (pt_lt hIdx (PT.comp iTheta_pt hI)))
      (PT.comp bitsPassP_polyTime (PT.pair hI (PT.pair hBase (pt_sub hEmax hEu))))
  exact hres

theorem candPostPass_polyTime :
    IsPolyTime (fun p : LStepEnv × ℕ =>
      candPostPass (lsI p.1) (lsP p.1) (lsEPack p.1) (lsEll p.1) (lsOff p.1) (lsLen p.1) p.2) := by
  have hp0 : IsPolyTime (fun p : LStepEnv × ℕ => p) := PT.id'
  have hFst : IsPolyTime (fun p : LStepEnv × ℕ => p.1) := PT.comp PT.fst hp0
  have hC : IsPolyTime (fun p : LStepEnv × ℕ => p.2) := PT.comp PT.snd hp0
  have hI := PT.comp lsI_pt hFst
  have hP := PT.comp lsP_pt hFst
  have hEP := PT.comp lsEPack_pt hFst
  have hEll := PT.comp lsEll_pt hFst
  have hOff := PT.comp lsOff_pt hFst
  have hLen := PT.comp lsLen_pt hFst
  have hIdx := pt_mod hC hLen
  have hVA := pt_div hC hLen
  have hSig := PT.comp iSig_pt hI
  have hA := pt_mod hVA hSig
  have hV := pt_div hVA hSig
  have hEmax := PT.comp predMaxExpP_polyTime (PT.pair (PT.pair hI (PT.pair hP hEP)) (PT.pair hEll hV))
  have hEv1 := PT.comp getE_polyTime (PT.pair (PT.pair hI hEP) (PT.pair (pt_add hEll (PT.const 1)) hV))
  have hBase := pt_add hOff (pt_mul (pt_add (pt_mul (pt_add (pt_mul (pt_add (pt_mul hV hSig) hA)
    (PT.comp iTheta_pt hI)) hIdx) (PT.const 2)) (PT.const 1)) (PT.comp iB_pt hI))
  have hres := pt_and
    (pt_lt hIdx (PT.comp iTheta_pt hI))
    (PT.comp bitsPassP_polyTime (PT.pair hI (PT.pair hBase (pt_sub hEv1 hEmax))))
  exact hres

/-- Final-layer (`isLast = true`) counter for target state `vTgt`. -/
def layerCountLastP (E : LStepEnv) (vTgt : ℕ) : ℕ :=
  let I := lsI E
  let tot := min (iN I * iSig I * lsLen E) (Nat.size (iU I))
  sumP (E := LStepEnv × ℕ)
    (fun q => min (iN (lsI q.1) * iSig (lsI q.1) * lsLen q.1) (Nat.size (iU (lsI q.1))))
    (fun q => Nat.size (iU (lsI q.1)) + 1)
    (fun p =>
      let E' := p.1.1
      let cand := p.2
      let v := (cand / lsLen E') / iSig (lsI E')
      if decide (v = p.1.2) &&
         candEdgePass (lsI E') (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') (lsPack E') (lsRm E') cand
      then 1 else 0)
    (E, vTgt)

theorem layerCountLastP_polyTime : IsPolyTime (fun p : LStepEnv × ℕ => layerCountLastP p.1 p.2) := by
  let E0 := LStepEnv × ℕ
  have hI0 : IsPolyTime (fun q : E0 => lsI q.1) := PT.comp lsI_pt PT.fst
  have hlim : IsPolyTime (fun q : E0 =>
      min (iN (lsI q.1) * iSig (lsI q.1) * lsLen q.1) (Nat.size (iU (lsI q.1)))) :=
    pt_min (pt_mul (pt_mul (PT.comp iN_pt hI0) (PT.comp iSig_pt hI0)) (PT.comp lsLen_pt PT.fst))
      (pt_size (PT.comp iU_pt hI0))
  have hcap : IsPolyTime (fun q : E0 => Nat.size (iU (lsI q.1)) + 1) :=
    pt_add (pt_size (PT.comp iU_pt hI0)) (PT.const 1)
  have hE' : IsPolyTime (fun p : E0 × ℕ => p.1.1) := PT.comp PT.fst PT.fst
  have hI' : IsPolyTime (fun p : E0 × ℕ => lsI p.1.1) := PT.comp lsI_pt hE'
  have hV : IsPolyTime (fun p : E0 × ℕ => (p.2 / lsLen p.1.1) / iSig (lsI p.1.1)) :=
    pt_div (pt_div PT.snd (PT.comp lsLen_pt hE')) (PT.comp iSig_pt hI')
  have hval : IsPolyTime (fun p : E0 × ℕ =>
      if decide ((p.2 / lsLen p.1.1) / iSig (lsI p.1.1) = p.1.2) &&
         candEdgePass (lsI p.1.1) (lsP p.1.1) (lsEPack p.1.1) (lsEll p.1.1) (lsOff p.1.1)
           (lsLen p.1.1) (lsPack p.1.1) (lsRm p.1.1) p.2
      then 1 else 0) :=
    PT.ite (pt_and (pt_eq hV (PT.comp PT.snd PT.fst))
      (PT.comp candEdgePass_polyTime (PT.pair hE' PT.snd))) (PT.const 1) (PT.const 0)
  exact sumP_polyTime _ _ _ hlim hcap hval Polynomial.X (Polynomial.X + Polynomial.C 1)
    (fun q => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len (lsI q.1)).trans
        ((len_fst_le q.1.1.1).trans ((len_fst_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q))))))
    (fun q => by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have := (iU_size_le_len (lsI q.1)).trans
        ((len_fst_le q.1.1.1).trans ((len_fst_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q))))
      omega)

/-- Intermediate-layer (`isLast = false`) builder returning `(passedPostLen, nextPack)`. -/
def layerNextListP (E : LStepEnv) (totalS : ℕ) : ℕ × ℕ :=
  forCappedAux (E := LStepEnv × ℕ) (S := ℕ × ℕ)
    (fun p =>
      let E' := p.1.1
      let totS := p.1.2
      let cand := p.2.1
      let nLen := p.2.2.1
      let nPack := p.2.2.2
      let I := lsI E'
      if candEdgePass I (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') (lsPack E') (lsRm E') cand &&
         candPostPass I (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') cand
      then
        let idx := cand % lsLen E'
        let va := cand / lsLen E'
        let a := va % iSig I
        let v := va / iSig I
        let mask := getListMask I (lsPack E') idx
        if decide (totS + nLen < iTheta I) then
          (nLen + 1, pushList I nPack nLen v (stepMaskP I mask a))
        else (nLen + 1, nPack)
      else (nLen, nPack))
    (fun p =>
      let S := Nat.size (iU (lsI p.1.1))
      decide (Nat.size p.2.1 ≤ S + 1) && decide (Nat.size p.2.2 ≤ 4 * S * S + 1))
    (0, 0)
    (E, totalS) (0, 0)
    (min (iN (lsI E) * iSig (lsI E) * lsLen E) (Nat.size (iU (lsI E))))

theorem layerNextListP_polyTime :
    IsPolyTime (fun p : LStepEnv × ℕ => layerNextListP p.1 p.2) := by
  let E0 := LStepEnv × ℕ
  let hE' : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => p.1.1) := PT.comp PT.fst PT.fst
  let hI' : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => lsI p.1.1) := PT.comp lsI_pt hE'
  let hTotS : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => p.1.2) := PT.comp PT.snd PT.fst
  let hCand : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => p.2.1) := PT.comp PT.fst PT.snd
  let hNLen : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => p.2.2.1) := PT.comp PT.fst (PT.comp PT.snd PT.snd)
  let hNPack : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) => p.2.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.snd)
  let hCond := pt_and
    (PT.comp candEdgePass_polyTime (PT.pair hE' hCand))
    (PT.comp candPostPass_polyTime (PT.pair hE' hCand))
  let hLen' := PT.comp lsLen_pt hE'
  let hIdx := pt_mod hCand hLen'
  let hVA := pt_div hCand hLen'
  let hSig := PT.comp iSig_pt hI'
  let hA := pt_mod hVA hSig
  let hV := pt_div hVA hSig
  let hMask := PT.comp getListMask_polyTime (PT.pair hI' (PT.pair (PT.comp lsPack_pt hE') hIdx))
  let hNextMask := PT.comp stepMaskP_polyTime (PT.pair hI' (PT.pair hMask hA))
  let hPushed := PT.comp pushList_polyTime (PT.pair (PT.pair hI' (PT.pair hNPack hNLen)) (PT.pair hV hNextMask))
  let hBody : IsPolyTime (fun p : E0 × ℕ × (ℕ × ℕ) =>
      let E' := p.1.1
      let totS := p.1.2
      let cand := p.2.1
      let nLen := p.2.2.1
      let nPack := p.2.2.2
      let I := lsI E'
      if candEdgePass I (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') (lsPack E') (lsRm E') cand &&
         candPostPass I (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') cand
      then
        let idx := cand % lsLen E'
        let va := cand / lsLen E'
        let a := va % iSig I
        let v := va / iSig I
        let mask := getListMask I (lsPack E') idx
        if decide (totS + nLen < iTheta I) then
          (nLen + 1, pushList I nPack nLen v (stepMaskP I mask a))
        else (nLen + 1, nPack)
      else (nLen, nPack)) :=
    PT.ite hCond
      (PT.ite (pt_lt (pt_add hTotS hNLen) (PT.comp iTheta_pt hI'))
        (PT.pair (pt_add hNLen (PT.const 1)) hPushed)
        (PT.pair (pt_add hNLen (PT.const 1)) hNPack))
      (PT.pair hNLen hNPack)
  let hI0 : IsPolyTime (fun q : E0 => lsI q.1) := PT.comp lsI_pt PT.fst
  let hLim : IsPolyTime (fun q : E0 =>
      min (iN (lsI q.1) * iSig (lsI q.1) * lsLen q.1) (Nat.size (iU (lsI q.1)))) :=
    pt_min (pt_mul (pt_mul (PT.comp iN_pt hI0) (PT.comp iSig_pt hI0)) (PT.comp lsLen_pt PT.fst))
      (pt_size (PT.comp iU_pt hI0))
  let hSz0 : IsPolyTime (fun p : E0 × (ℕ × ℕ) => Nat.size (iU (lsI p.1.1))) :=
    pt_size (PT.comp iU_pt (PT.comp lsI_pt (PT.comp PT.fst PT.fst)))
  let hOk : IsPolyTime (fun p : E0 × (ℕ × ℕ) =>
      let S := Nat.size (iU (lsI p.1.1))
      decide (Nat.size p.2.1 ≤ S + 1) && decide (Nat.size p.2.2 ≤ 4 * S * S + 1)) :=
    pt_and
      (pt_le (pt_size (PT.comp PT.fst PT.snd)) (pt_add hSz0 (PT.const 1)))
      (pt_le (pt_size (PT.comp PT.snd PT.snd)) (pt_add (pt_mul (pt_mul (PT.const 4) hSz0) hSz0) (PT.const 1)))
  have hcore := forCapped_polyTime _ _ _ (0, 0) hBody hLim hOk
    Polynomial.X (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 6)
    (fun q => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len (lsI q.1)).trans
        ((len_fst_le q.1.1.1).trans ((len_fst_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q))))))
    (fun q s hs => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [show s = (s.1, s.2) from rfl, len_pair, len_nat, len_nat]
      have hS : Nat.size (iU (lsI q.1)) ≤ len q :=
        (iU_size_le_len (lsI q.1)).trans
          ((len_fst_le q.1.1.1).trans ((len_fst_le q.1.1).trans ((len_fst_le q.1).trans (len_fst_le q))))
      have hsq : 4 * Nat.size (iU (lsI q.1)) * Nat.size (iU (lsI q.1)) ≤ 4 * len q ^ 2 := by
        calc _ = 4 * (Nat.size (iU (lsI q.1))) ^ 2 := by ring
          _ ≤ 4 * len q ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS 2)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      omega)
  exact PT.comp hcore (PT.pair PT.id' (PT.const (0, 0)))

/-- Full concrete layer step state: `((aborted, totalS), ((curLen, curPack), cnt))`. -/
abbrev TrialSt := (Bool × ℕ) × ((ℕ × ℕ) × ℕ)

def layerStepP (I : Inst) (p ePack ℓ : ℕ) (isLast : Bool) (layerOff vTgt : ℕ) (st : TrialSt) : TrialSt :=
  let ab := st.1.1
  let totalS := st.1.2
  let curLen := st.2.1.1
  let curPack := st.2.1.2
  if ab then ((true, totalS), ((0, 0), 0))
  else
    let rmNext := reachMaskP I p (ℓ + 1)
    let E : LStepEnv := (((I, p), (ePack, ℓ)), ((layerOff, curLen), (curPack, rmNext)))
    if isLast then
      ((false, totalS), ((0, 0), layerCountLastP E vTgt))
    else
      let res := layerNextListP E totalS
      if decide (iTheta I ≤ totalS + res.1) then
        ((true, iTheta I), ((0, 0), 0))
      else
        ((false, totalS + res.1), ((res.1, res.2), 0))

theorem layerStepP_polyTime :
    IsPolyTime (fun p : (((Inst × ℕ) × (ℕ × ℕ)) × ((Bool × ℕ) × ℕ)) × TrialSt =>
      layerStepP p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) := by
  let X := (((Inst × ℕ) × (ℕ × ℕ)) × ((Bool × ℕ) × ℕ)) × TrialSt
  have hI : IsPolyTime (fun p : X => p.1.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst PT.fst))
  have hP : IsPolyTime (fun p : X => p.1.1.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst PT.fst))
  have hEP : IsPolyTime (fun p : X => p.1.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hEll : IsPolyTime (fun p : X => p.1.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hLast : IsPolyTime (fun p : X => p.1.2.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.snd PT.fst))
  have hOff : IsPolyTime (fun p : X => p.1.2.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.snd PT.fst))
  have hVTgt : IsPolyTime (fun p : X => p.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hAb : IsPolyTime (fun p : X => p.2.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.snd)
  have hTotS : IsPolyTime (fun p : X => p.2.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.snd)
  have hCLen : IsPolyTime (fun p : X => p.2.2.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.snd PT.snd))
  have hCPack : IsPolyTime (fun p : X => p.2.2.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.snd PT.snd))
  have hRm := PT.comp reachMaskP_polyTime (PT.pair hI (PT.pair hP (pt_add hEll (PT.const 1))))
  have hEnv : IsPolyTime (fun p : X => (((p.1.1.1.1, p.1.1.1.2), (p.1.1.2.1, p.1.1.2.2)),
      ((p.1.2.1.2, p.2.2.1.1), (p.2.2.1.2, reachMaskP p.1.1.1.1 p.1.1.1.2 (p.1.1.2.2 + 1))))) :=
    PT.pair (PT.pair (PT.pair hI hP) (PT.pair hEP hEll)) (PT.pair (PT.pair hOff hCLen) (PT.pair hCPack hRm))
  have hCnt := PT.comp layerCountLastP_polyTime (PT.pair hEnv hVTgt)
  have hRes := PT.comp layerNextListP_polyTime (PT.pair hEnv hTotS)
  have hRes1 := PT.comp PT.fst hRes
  have hRes2 := PT.comp PT.snd hRes
  have hTh := PT.comp iTheta_pt hI
  exact PT.ite hAb
    (PT.pair (PT.pair (PT.const true) hTotS) (PT.const ((0, 0), 0)))
    (PT.ite hLast
      (PT.pair (PT.pair (PT.const false) hTotS) (PT.pair (PT.const (0, 0)) hCnt))
      (PT.ite (pt_le hTh (pt_add hTotS hRes1))
        (PT.pair (PT.pair (PT.const true) hTh) (PT.const ((0, 0), 0)))
        (PT.pair (PT.pair (PT.const false) (pt_add hTotS hRes1)) (PT.pair (PT.pair hRes1 hRes2) (PT.const 0)))))

/-- Full concrete trial `trialP I p ePack k_lay trialOff vTgt`, returning `(aborted, cnt vTgt)`. -/
def trialP (I : Inst) (p ePack k_lay trialOff vTgt : ℕ) : Bool × ℕ :=
  let initPack := entryOf I p (pow2Cube (iU I) (min p (Nat.size (iU I))))
  let initSt : TrialSt := ((false, 1), ((1, initPack), 0))
  let res := forCappedAux (E := ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (S := TrialSt)
    (fun q =>
      let I' := q.1.1.1.1
      let p' := q.1.1.1.2
      let eP := q.1.1.2.1
      let kl := q.1.1.2.2
      let tOff := q.1.2.1
      let vt := q.1.2.2
      let ℓ := q.2.1
      let st := q.2.2
      layerStepP I' p' eP ℓ (decide (ℓ + 1 = kl)) (tOff + ℓ * iLayerBits I') vt st)
    (fun q =>
      let S := Nat.size (iU q.1.1.1.1)
      let st := q.2
      decide (Nat.size st.1.2 ≤ S + 1) &&
      decide (Nat.size st.2.1.1 ≤ S + 1) &&
      decide (Nat.size st.2.1.2 ≤ 4 * S * S + 1) &&
      decide (Nat.size st.2.2 ≤ S + 1))
    ((true, 0), ((0, 0), 0))
    (((I, p), (ePack, k_lay)), (trialOff, vTgt))
    initSt
    (min k_lay (Nat.size (iU I)))
  (res.1.1, res.2.2)

theorem trialP_polyTime :
    IsPolyTime (fun p : ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      trialP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let E := ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  have hI : IsPolyTime (fun e : E => e.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have hP : IsPolyTime (fun e : E => e.1.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.fst)
  have hEP : IsPolyTime (fun e : E => e.1.2.1) := PT.comp PT.fst (PT.comp PT.snd PT.fst)
  have hKL : IsPolyTime (fun e : E => e.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hTOff : IsPolyTime (fun e : E => e.2.1) := PT.comp PT.fst PT.snd
  have hVT : IsPolyTime (fun e : E => e.2.2) := PT.comp PT.snd PT.snd
  have hBody : IsPolyTime (fun q : E × ℕ × TrialSt =>
      layerStepP q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.2.1 (decide (q.2.1 + 1 = q.1.1.2.2))
        (q.1.2.1 + q.2.1 * iLayerBits q.1.1.1.1) q.1.2.2 q.2.2) := by
    have hq0 : IsPolyTime (fun q : E × ℕ × TrialSt => q) := PT.id'
    have hFst : IsPolyTime (fun q : E × ℕ × TrialSt => q.1) := PT.comp PT.fst hq0
    have hSnd : IsPolyTime (fun q : E × ℕ × TrialSt => q.2) := PT.comp PT.snd hq0
    let hIq := PT.comp hI hFst
    let hPq := PT.comp hP hFst
    let hEPq := PT.comp hEP hFst
    let hKLq := PT.comp hKL hFst
    let hTOq := PT.comp hTOff hFst
    let hVTq := PT.comp hVT hFst
    let hEll := PT.comp PT.fst hSnd
    let hSt := PT.comp PT.snd hSnd
    have hres := PT.comp layerStepP_polyTime
      (PT.pair (PT.pair (PT.pair (PT.pair hIq hPq) (PT.pair hEPq hEll))
        (PT.pair (PT.pair (pt_eq (pt_add hEll (PT.const 1)) hKLq)
          (pt_add hTOq (pt_mul hEll (PT.comp iLayerBits_pt hIq)))) hVTq)) hSt)
    exact hres
  have hLim : IsPolyTime (fun e : E => min e.1.2.2 (Nat.size (iU e.1.1.1))) :=
    pt_min hKL (pt_size (PT.comp iU_pt hI))
  have hSz : IsPolyTime (fun q : E × TrialSt => Nat.size (iU q.1.1.1.1)) := by
    have hqF : IsPolyTime (fun q : E × TrialSt => q.1) := PT.fst
    have hIq := PT.comp hI hqF
    have hres := pt_size (PT.comp iU_pt hIq)
    exact hres
  have hOk : IsPolyTime (fun q : E × TrialSt =>
      let S := Nat.size (iU q.1.1.1.1)
      let st := q.2
      decide (Nat.size st.1.2 ≤ S + 1) &&
      decide (Nat.size st.2.1.1 ≤ S + 1) &&
      decide (Nat.size st.2.1.2 ≤ 4 * S * S + 1) &&
      decide (Nat.size st.2.2 ≤ S + 1)) :=
    pt_and (pt_and (pt_and
      (pt_le (pt_size (PT.comp PT.snd (PT.comp PT.fst PT.snd))) (pt_add hSz (PT.const 1)))
      (pt_le (pt_size (PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.snd PT.snd)))) (pt_add hSz (PT.const 1))))
      (pt_le (pt_size (PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.snd PT.snd))))
        (pt_add (pt_mul (pt_mul (PT.const 4) hSz) hSz) (PT.const 1))))
      (pt_le (pt_size (PT.comp PT.snd (PT.comp PT.snd PT.snd))) (pt_add hSz (PT.const 1)))
  have hcore := forCapped_polyTime _ _ _ ((true, 0), ((0, 0), 0)) hBody hLim hOk
    Polynomial.X (Polynomial.C 16 * Polynomial.X ^ 2 + Polynomial.C 32 * Polynomial.X + Polynomial.C 40)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1.1.1).trans
        ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))))
    (fun e st hs => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      have hS : Nat.size (iU e.1.1.1) ≤ len e :=
        (iU_size_le_len e.1.1.1).trans ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
      have hsq : 4 * Nat.size (iU e.1.1.1) * Nat.size (iU e.1.1.1) ≤ 4 * len e ^ 2 := by
        calc _ = 4 * (Nat.size (iU e.1.1.1)) ^ 2 := by ring
          _ ≤ 4 * len e ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS 2)
      change len st ≤ _
      rw [show st = ((st.1.1, st.1.2), ((st.2.1.1, st.2.1.2), st.2.2)) from rfl]
      simp only [len_pair, len_bool, len_nat, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      omega)
  have hInitPack := PT.comp entryOf_polyTime (PT.pair hI (PT.pair hP
    (PT.comp pow2Cube_polyTime (PT.pair (PT.comp iU_pt hI) (pt_min hP (pt_size (PT.comp iU_pt hI)))))))
  have hInitSt : IsPolyTime (fun e : E => ((false, 1), ((1, entryOf e.1.1.1 e.1.1.2
      (pow2Cube (iU e.1.1.1) (min e.1.1.2 (Nat.size (iU e.1.1.1))))), 0))) :=
    PT.pair (PT.const (false, 1)) (PT.pair (PT.pair (PT.const 1) hInitPack) (PT.const 0))
  have hRes := PT.comp hcore (PT.pair PT.id' hInitSt)
  exact PT.pair (PT.comp PT.fst (PT.comp PT.fst hRes)) (PT.comp PT.snd (PT.comp PT.snd hRes))

end TrialAndLayerPoly

/-! ### Polytime `layerUpdate`, `coreRun`, `outerMedian`, `allPairsEst`, `dyadicRoot`, and `packedRun` -/

section CoreAndTopPoly

/-- Compute one batch mean `(2^emax * ∑_{r < ns} cnt_{j*ns+r}) / ns` for state `v`. -/
def batchMeanP (I : Inst) (p ePack k_lay layerSliceOff v emax j : ℕ) : ℕ :=
  let ns := min (iNs I) (Nat.size (iU I))
  let sumJ := sumP (E := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))
    (fun e => min (iNs e.1.1.1) (Nat.size (iU e.1.1.1)))
    (fun e => 2 * Nat.size (iU e.1.1.1) + 1)
    (fun q =>
      let I' := q.1.1.1.1
      let p' := q.1.1.1.2
      let eP := q.1.1.2.1
      let kl := q.1.1.2.2
      let lOff := q.1.2.1.1
      let v' := q.1.2.1.2
      let j' := q.1.2.2
      let r := q.2
      (trialP I' p' eP kl (lOff + (j' * iNs I' + r) * iTrialBits I') v').2)
    (((I, p), (ePack, k_lay)), ((layerSliceOff, v), j))
  (pow2Cube (iU I) (min emax (Nat.size (iU I))) * sumJ) / iNs I

theorem batchMeanP_polyTime :
    IsPolyTime (fun p : (((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      batchMeanP p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) := by
  -- Input packed as `((((I, p), (ePack, k_lay)), ((lOff, v), emax)), j)`
  let E0 := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) -- (((I, p), (ePack, kl)), ((lOff, v), j))
  have hI0 : IsPolyTime (fun e : E0 => e.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have hP0 : IsPolyTime (fun e : E0 => e.1.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.fst)
  have hEP0 : IsPolyTime (fun e : E0 => e.1.2.1) := PT.comp PT.fst (PT.comp PT.snd PT.fst)
  have hKL0 : IsPolyTime (fun e : E0 => e.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hLOff0 : IsPolyTime (fun e : E0 => e.2.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.snd)
  have hV0 : IsPolyTime (fun e : E0 => e.2.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.snd)
  have hJ0 : IsPolyTime (fun e : E0 => e.2.2) := PT.comp PT.snd PT.snd
  have hsum := sumP_polyTime (E := E0)
    (fun e => min (iNs e.1.1.1) (Nat.size (iU e.1.1.1)))
    (fun e => 2 * Nat.size (iU e.1.1.1) + 1)
    (fun q =>
      let I' := q.1.1.1.1
      (trialP I' q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
        (q.1.2.1.1 + (q.1.2.2 * iNs I' + q.2) * iTrialBits I') q.1.2.1.2).2)
    (pt_min (PT.comp iNs_pt hI0) (pt_size (PT.comp iU_pt hI0)))
    (pt_add (pt_mul (PT.const 2) (pt_size (PT.comp iU_pt hI0))) (PT.const 1))
    (PT.comp PT.snd (PT.comp trialP_polyTime
      (PT.pair (PT.pair (PT.pair (PT.comp hI0 PT.fst) (PT.comp hP0 PT.fst))
        (PT.pair (PT.comp hEP0 PT.fst) (PT.comp hKL0 PT.fst)))
        (PT.pair (pt_add (PT.comp hLOff0 PT.fst)
          (pt_mul (pt_add (pt_mul (PT.comp hJ0 PT.fst) (PT.comp iNs_pt (PT.comp hI0 PT.fst))) PT.snd)
            (PT.comp iTrialBits_pt (PT.comp hI0 PT.fst))))
          (PT.comp hV0 PT.fst)))))
    Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1.1.1).trans
        ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))))
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := (iU_size_le_len e.1.1.1).trans ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
      omega)
  let X := (((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ
  have hIx : IsPolyTime (fun x : X => x.1.1.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.fst PT.fst))
  have hPx : IsPolyTime (fun x : X => x.1.1.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.fst PT.fst))
  have hEPx : IsPolyTime (fun x : X => x.1.1.2.1) := PT.comp PT.fst (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hKLx : IsPolyTime (fun x : X => x.1.1.2.2) := PT.comp PT.snd (PT.comp PT.snd (PT.comp PT.fst PT.fst))
  have hLOffx : IsPolyTime (fun x : X => x.1.2.1.1) := PT.comp PT.fst (PT.comp PT.fst (PT.comp PT.snd PT.fst))
  have hVx : IsPolyTime (fun x : X => x.1.2.1.2) := PT.comp PT.snd (PT.comp PT.fst (PT.comp PT.snd PT.fst))
  have hEmaxx : IsPolyTime (fun x : X => x.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hJx : IsPolyTime (fun x : X => x.2) := PT.snd
  have hS_x := PT.comp hsum (PT.pair (PT.pair (PT.pair hIx hPx) (PT.pair hEPx hKLx))
    (PT.pair (PT.pair hLOffx hVx) hJx))
  have hPow := PT.comp pow2Cube_polyTime (PT.pair (PT.comp iU_pt hIx)
    (pt_min hEmaxx (pt_size (PT.comp iU_pt hIx))))
  exact pt_div (pt_mul hPow hS_x) (PT.comp iNs_pt hIx)

/-- Polytime `layerUpdate`: returns `(anyAborted, ePack')`. -/
def layerUpdateP (I : Inst) (p ePack k_lay layerSliceOff : ℕ) : Bool × ℕ :=
  let anyAb := existsP (E := ((Inst × ℕ) × (ℕ × ℕ)) × ℕ)
    (fun e => min (iGamma e.1.1.1) (Nat.size (iU e.1.1.1)))
    (fun q => (trialP q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
      (q.1.2 + q.2 * iTrialBits q.1.1.1.1) 0).1)
    (((I, p), (ePack, k_lay)), layerSliceOff)
  let rmK := reachMaskP I p k_lay
  let ePack' := forNatCapped (E := ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (fun q =>
      let I' := q.1.1.1.1
      let p' := q.1.1.1.2
      let eOld := q.1.1.2.1
      let kl := q.1.1.2.2
      let lOff := q.1.2.1
      let rm := q.1.2.2
      let v := q.2.1
      let eCur := q.2.2
      if rm.testBit v then
        let emax := predMaxExpP I' p' eOld (kl - 1) v
        let M := finMedianP (E := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))
          (fun e => min (iHt e.1.1.1) (Nat.size (iU e.1.1.1)))
          (fun e => 3 * Nat.size (iU e.1.1.1) + 2)
          (fun z => batchMeanP z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2
            z.1.2.1.1 z.1.2.1.2 z.1.2.2 z.2)
          (((I', p'), (eOld, kl)), ((lOff, v), emax))
        let ev := min (iB I') (max emax (Nat.size M))
        setE I' eCur kl v ev
      else eCur)
    (fun e => clampN e.1.1.1)
    (fun e => 8 * Nat.size (iU e.1.1.1) * Nat.size (iU e.1.1.1) * Nat.size (iU e.1.1.1) + 1)
    (((I, p), (ePack, k_lay)), (layerSliceOff, rmK))
    ePack
  (anyAb, ePack')

theorem layerUpdateP_polyTime :
    IsPolyTime (fun p : ((Inst × ℕ) × (ℕ × ℕ)) × ℕ =>
      layerUpdateP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let Eab := ((Inst × ℕ) × (ℕ × ℕ)) × ℕ
  have hIab : IsPolyTime (fun e : Eab => e.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have hPab : IsPolyTime (fun e : Eab => e.1.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.fst)
  have hEPab : IsPolyTime (fun e : Eab => e.1.2.1) := PT.comp PT.fst (PT.comp PT.snd PT.fst)
  have hKLab : IsPolyTime (fun e : Eab => e.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hLOffab : IsPolyTime (fun e : Eab => e.2) := PT.snd
  have hanyAb := existsP_polyTime (E := Eab)
    (fun e => min (iGamma e.1.1.1) (Nat.size (iU e.1.1.1)))
    (fun q => (trialP q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
      (q.1.2 + q.2 * iTrialBits q.1.1.1.1) 0).1)
    (pt_min (PT.comp iGamma_pt hIab) (pt_size (PT.comp iU_pt hIab)))
    (PT.comp PT.fst (PT.comp trialP_polyTime
      (PT.pair (PT.pair (PT.pair (PT.comp hIab PT.fst) (PT.comp hPab PT.fst))
        (PT.pair (PT.comp hEPab PT.fst) (PT.comp hKLab PT.fst)))
        (PT.pair (pt_add (PT.comp hLOffab PT.fst)
          (pt_mul PT.snd (PT.comp iTrialBits_pt (PT.comp hIab PT.fst)))) (PT.const 0)))))
    Polynomial.X (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1.1.1).trans
        ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))))
  let Em := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)
  have hIm : IsPolyTime (fun e : Em => e.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have hMed := finMedianP_polyTime (E := Em)
    (fun e => min (iHt e.1.1.1) (Nat.size (iU e.1.1.1)))
    (fun e => 3 * Nat.size (iU e.1.1.1) + 2)
    (fun z => batchMeanP z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2.1.1 z.1.2.1.2 z.1.2.2 z.2)
    (pt_min (PT.comp iHt_pt hIm) (pt_size (PT.comp iU_pt hIm)))
    (pt_add (pt_mul (PT.const 3) (pt_size (PT.comp iU_pt hIm))) (PT.const 2))
    batchMeanP_polyTime
    Polynomial.X (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1.1.1).trans
        ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))))
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := (iU_size_le_len e.1.1.1).trans ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
      omega)
  let Ef := ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  have hIf : IsPolyTime (fun e : Ef => e.1.1.1) := PT.comp PT.fst (PT.comp PT.fst PT.fst)
  have hPf : IsPolyTime (fun e : Ef => e.1.1.2) := PT.comp PT.snd (PT.comp PT.fst PT.fst)
  have hEPf : IsPolyTime (fun e : Ef => e.1.2.1) := PT.comp PT.fst (PT.comp PT.snd PT.fst)
  have hKLf : IsPolyTime (fun e : Ef => e.1.2.2) := PT.comp PT.snd (PT.comp PT.snd PT.fst)
  have hLOfff : IsPolyTime (fun e : Ef => e.2.1) := PT.comp PT.fst PT.snd
  have hRmf : IsPolyTime (fun e : Ef => e.2.2) := PT.comp PT.snd PT.snd
  have hBody : IsPolyTime (fun q : Ef × ℕ × ℕ =>
      let I' := q.1.1.1.1
      let p' := q.1.1.1.2
      let eOld := q.1.1.2.1
      let kl := q.1.1.2.2
      let lOff := q.1.2.1
      let rm := q.1.2.2
      let v := q.2.1
      let eCur := q.2.2
      if rm.testBit v then
        let emax := predMaxExpP I' p' eOld (kl - 1) v
        let M := finMedianP (E := Em) (fun e => min (iHt e.1.1.1) (Nat.size (iU e.1.1.1)))
          (fun e => 3 * Nat.size (iU e.1.1.1) + 2)
          (fun z => batchMeanP z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2.1.1 z.1.2.1.2 z.1.2.2 z.2)
          (((I', p'), (eOld, kl)), ((lOff, v), emax))
        setE I' eCur kl v (min (iB I') (max emax (Nat.size M)))
      else eCur) := by
    have hq0 : IsPolyTime (fun q : Ef × ℕ × ℕ => q) := PT.id'
    have hFst : IsPolyTime (fun q : Ef × ℕ × ℕ => q.1) := PT.comp PT.fst hq0
    have hSnd : IsPolyTime (fun q : Ef × ℕ × ℕ => q.2) := PT.comp PT.snd hq0
    let hIq := PT.comp hIf hFst
    let hPq := PT.comp hPf hFst
    let hEPq := PT.comp hEPf hFst
    let hKLq := PT.comp hKLf hFst
    let hLOq := PT.comp hLOfff hFst
    let hRmq := PT.comp hRmf hFst
    let hV := PT.comp PT.fst hSnd
    let hCur := PT.comp PT.snd hSnd
    let hEmax := PT.comp predMaxExpP_polyTime
      (PT.pair (PT.pair hIq (PT.pair hPq hEPq)) (PT.pair (pt_sub hKLq (PT.const 1)) hV))
    let hM := PT.comp hMed (PT.pair (PT.pair (PT.pair hIq hPq) (PT.pair hEPq hKLq))
      (PT.pair (PT.pair hLOq hV) hEmax))
    let hEv := pt_min (PT.comp iB_pt hIq) (pt_max hEmax (pt_size hM))
    have hres := PT.ite (pt_testBit hRmq hV)
      (PT.comp setE_polyTime (PT.pair (PT.pair (PT.pair hIq hCur) (PT.pair hKLq hV)) hEv))
      hCur
    exact hres
  have hSzf := pt_size (PT.comp iU_pt hIf)
  have hCapf := pt_add (pt_mul (pt_mul (pt_mul (PT.const 8) hSzf) hSzf) hSzf) (PT.const 1)
  have hLoop := forNatCapped_polyTime _ _ _ hBody (PT.comp clampN_pt hIf) hCapf
    Polynomial.X (Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.C 1)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (clampN_le e.1.1.1).trans ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e))))
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hS := (iU_size_le_len e.1.1.1).trans ((len_fst_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
      have h3 : 8 * Nat.size (iU e.1.1.1) * Nat.size (iU e.1.1.1) * Nat.size (iU e.1.1.1) ≤ 8 * len e ^ 3 := by
        calc _ = 8 * (Nat.size (iU e.1.1.1)) ^ 3 := by ring
          _ ≤ 8 * len e ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hS 3)
      omega)
  have hRm := PT.comp reachMaskP_polyTime (PT.pair hIab (PT.pair hPab hKLab))
  have hePack' := PT.comp hLoop
    (PT.pair (PT.pair PT.fst (PT.pair hLOffab hRm)) hEPab)
  exact PT.pair hanyAb hePack'

/-- Polytime `coreRun` for pair `(p, q_tgt)` starting at tape offset `coreOff`. -/
def coreRunP (I : Inst) (p q_tgt coreOff : ℕ) : ℕ :=
  if !(reachMaskP I p (iM I)).testBit q_tgt then 0
  else
    let res := forCappedAux (E := (Inst × ℕ) × (ℕ × ℕ)) (S := Bool × ℕ)
      (fun q =>
        let I' := q.1.1.1
        let p' := q.1.1.2
        let cOff := q.1.2.2
        let k := q.2.1
        let ab := q.2.2.1
        let ePack := q.2.2.2
        if ab then (true, ePack)
        else layerUpdateP I' p' ePack (k + 1) (cOff + k * (iGamma I' * iTrialBits I')))
      (fun q =>
        let S := Nat.size (iU q.1.1.1)
        decide (Nat.size q.2.2 ≤ 8 * S * S * S + 1))
      (true, 0)
      ((I, p), (q_tgt, coreOff))
      (false, 0)
      (clampM I)
    if res.1 then 0 else pow2Cube (iU I) (min (getE I res.2 (iM I) q_tgt + 1) (Nat.size (iU I) + 1))

theorem coreRunP_polyTime :
    IsPolyTime (fun p : (Inst × ℕ) × (ℕ × ℕ) => coreRunP p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := (Inst × ℕ) × (ℕ × ℕ)
  have hI : IsPolyTime (fun e : E => e.1.1) := PT.comp PT.fst PT.fst
  have hP : IsPolyTime (fun e : E => e.1.2) := PT.comp PT.snd PT.fst
  have hQ : IsPolyTime (fun e : E => e.2.1) := PT.comp PT.fst PT.snd
  have hCOff : IsPolyTime (fun e : E => e.2.2) := PT.comp PT.snd PT.snd
  have hBody : IsPolyTime (fun q : E × ℕ × (Bool × ℕ) =>
      let I' := q.1.1.1
      let p' := q.1.1.2
      let cOff := q.1.2.2
      let k := q.2.1
      let ab := q.2.2.1
      let ePack := q.2.2.2
      if ab then (true, ePack)
      else layerUpdateP I' p' ePack (k + 1) (cOff + k * (iGamma I' * iTrialBits I'))) := by
    have hq0 : IsPolyTime (fun q : E × ℕ × (Bool × ℕ) => q) := PT.id'
    have hFst : IsPolyTime (fun q : E × ℕ × (Bool × ℕ) => q.1) := PT.comp PT.fst hq0
    have hSnd : IsPolyTime (fun q : E × ℕ × (Bool × ℕ) => q.2) := PT.comp PT.snd hq0
    let hIq := PT.comp hI hFst
    let hPq := PT.comp hP hFst
    let hCOq := PT.comp hCOff hFst
    let hK := PT.comp PT.fst hSnd
    let hAb := PT.comp PT.fst (PT.comp PT.snd hSnd)
    let hEP := PT.comp PT.snd (PT.comp PT.snd hSnd)
    let hSliceOff := pt_add hCOq (pt_mul hK (pt_mul (PT.comp iGamma_pt hIq) (PT.comp iTrialBits_pt hIq)))
    have hres := PT.ite hAb (PT.pair (PT.const true) hEP)
      (PT.comp layerUpdateP_polyTime
        (PT.pair (PT.pair (PT.pair hIq hPq) (PT.pair hEP (pt_add hK (PT.const 1)))) hSliceOff))
    exact hres
  have hSz : IsPolyTime (fun q : E × (Bool × ℕ) => Nat.size (iU q.1.1.1)) := by
    have hqF : IsPolyTime (fun q : E × (Bool × ℕ) => q.1) := PT.fst
    have hIq := PT.comp hI hqF
    have hres := pt_size (PT.comp iU_pt hIq)
    exact hres
  have hOk : IsPolyTime (fun q : E × (Bool × ℕ) =>
      let S := Nat.size (iU q.1.1.1)
      decide (Nat.size q.2.2 ≤ 8 * S * S * S + 1)) :=
    pt_le (pt_size (PT.comp PT.snd PT.snd))
      (pt_add (pt_mul (pt_mul (pt_mul (PT.const 8) hSz) hSz) hSz) (PT.const 1))
  have hLoop := forCapped_polyTime _ _ _ (true, 0) hBody
    (PT.comp clampM_pt hI) hOk Polynomial.X (Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.C 10)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (clampM_le e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e)))
    (fun e s hs => by
      simp only [decide_eq_true_eq] at hs
      rw [show s = (s.1, s.2) from rfl, len_pair, len_bool, len_nat]
      have hS := (iU_size_le_len e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e))
      have h3 : 8 * Nat.size (iU e.1.1) * Nat.size (iU e.1.1) * Nat.size (iU e.1.1) ≤ 8 * len e ^ 3 := by
        calc _ = 8 * (Nat.size (iU e.1.1)) ^ 3 := by ring
          _ ≤ 8 * len e ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hS 3)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      omega)
  have hRes := PT.comp hLoop (PT.pair PT.id' (PT.const (false, 0)))
  have hRm := pt_testBit (PT.comp reachMaskP_polyTime (PT.pair hI (PT.pair hP (PT.comp iM_pt hI)))) hQ
  have hExp := pt_add (PT.comp getE_polyTime (PT.pair (PT.pair hI (PT.comp PT.snd hRes))
    (PT.pair (PT.comp iM_pt hI) hQ))) (PT.const 1)
  have hVal := PT.comp pow2Cube_polyTime (PT.pair (PT.comp iU_pt hI)
    (pt_min hExp (pt_add (pt_size (PT.comp iU_pt hI)) (PT.const 1))))
  exact PT.ite (pt_not hRm) (PT.const 0) (PT.ite (PT.comp PT.fst hRes) (PT.const 0) hVal)

/-- Polytime `outerMedian` for pair `(p, q_tgt)`. -/
def outerMedianP (I : Inst) (p q_tgt : ℕ) : ℕ :=
  finMedianP (E := Inst × ℕ × ℕ)
    (fun e => min (iHout e.1) (Nat.size (iU e.1)))
    (fun e => Nat.size (iU e.1) + 2)
    (fun z => coreRunP z.1.1 z.1.2.1 z.1.2.2 (z.2 * iCoreBits z.1.1))
    (I, p, q_tgt)

theorem outerMedianP_polyTime :
    IsPolyTime (fun p : Inst × ℕ × ℕ => outerMedianP p.1 p.2.1 p.2.2) := by
  let E := Inst × ℕ × ℕ
  exact finMedianP_polyTime (E := E)
    (fun e => min (iHout e.1) (Nat.size (iU e.1)))
    (fun e => Nat.size (iU e.1) + 2)
    (fun z => coreRunP z.1.1 z.1.2.1 z.1.2.2 (z.2 * iCoreBits z.1.1))
    (pt_min (PT.comp iHout_pt PT.fst) (pt_size (PT.comp iU_pt PT.fst)))
    (pt_add (pt_size (PT.comp iU_pt PT.fst)) (PT.const 2))
    (PT.comp coreRunP_polyTime
      (PT.pair (PT.pair (PT.comp PT.fst PT.fst) (PT.comp PT.fst (PT.comp PT.snd PT.fst)))
        (PT.pair (PT.comp PT.snd (PT.comp PT.snd PT.fst))
          (pt_mul PT.snd (PT.comp iCoreBits_pt (PT.comp PT.fst PT.fst))))))
    Polynomial.X (Polynomial.X + Polynomial.C 2)
    (fun e => by
      simp only [Polynomial.eval_X]
      exact (Nat.min_le_right _ _).trans ((iU_size_le_len e.1).trans (len_fst_le e)))
    (fun e => by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have := (iU_size_le_len e.1).trans (len_fst_le e); omega)

/-- Polytime `allPairsEst`: max of `outerMedianP` over active strongly-connected `(p, q)`. -/
def allPairsEstP (I : Inst) : ℕ :=
  supP (E := Inst) (fun e => min (iN e * iN e) (Nat.size (iU e)))
    (fun e => Nat.size (iU e) + 2)
    (fun z =>
      let I' := z.1
      let pq := z.2
      let p := pq / iN I'
      let q := pq % iN I'
      if isActiveP I' p && (allReachMaskP I' q).testBit p then outerMedianP I' p q else 0)
    I

theorem allPairsEstP_polyTime : IsPolyTime allPairsEstP := by
  have hI : IsPolyTime (fun z : Inst × ℕ => z.1) := PT.fst
  have hN := PT.comp iN_pt hI
  have hP := pt_div PT.snd hN
  have hQ := pt_mod PT.snd hN
  have hCond := pt_and
    (PT.comp isActiveP_polyTime (PT.pair hI hP))
    (pt_testBit (PT.comp allReachMaskP_polyTime (PT.pair hI hQ)) hP)
  have hVal := PT.ite hCond (PT.comp outerMedianP_polyTime (PT.pair hI (PT.pair hP hQ))) (PT.const 0)
  exact supP_polyTime (E := Inst) (fun e => min (iN e * iN e) (Nat.size (iU e)))
    (fun e => Nat.size (iU e) + 2) _
    (pt_min (pt_mul iN_pt iN_pt) (pt_size iU_pt))
    (pt_add (pt_size iU_pt) (PT.const 2))
    hVal Polynomial.X (Polynomial.X + Polynomial.C 2)
    (fun e => by simp only [Polynomial.eval_X]; exact (Nat.min_le_right _ _).trans (iU_size_le_len e))
    (fun e => by simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; have := iU_size_le_len e; omega)

/-- Polytime `dyadicRoot n σ m E`. -/
def dyadicRootP (I : Inst) (E : ℕ) : ℕ :=
  let U := iU I
  let S := Nat.size U
  let n := iN I
  let σ := iSig I
  let m := iM I
  let e := Nat.size (2 * m)
  let hi := 8 * n * pow2Cube U (min (Nat.size σ) S) * pow2Cube U (min e S)
  let T := n * E * pow2Cube U (min (e * m) (8 * S * S * S))
  (forCappedAux (E := (Inst × ℕ) × (ℕ × ℕ)) (S := ℕ × ℕ)
    (fun q =>
      let I' := q.1.1.1
      let T' := q.1.1.2
      let m' := q.1.2.1
      let lo := q.2.2.1
      let hi' := q.2.2.2
      if decide (lo < hi') then
        let mid := (lo + hi') / 2
        if decide (T' ≤ powU (iU I') mid m') then (lo, mid) else (mid + 1, hi')
      else (lo, hi'))
    (fun q =>
      let S' := Nat.size (iU q.1.1.1)
      decide (Nat.size q.2.1 ≤ 8 * S' + 1) && decide (Nat.size q.2.2 ≤ 8 * S' + 1))
    (0, 0)
    ((I, T), (m, hi))
    (0, hi)
    (min (Nat.size hi + 1) (8 * S))).1

theorem dyadicRootP_polyTime : IsPolyTime (fun p : Inst × ℕ => dyadicRootP p.1 p.2) := by
  let E0 := (Inst × ℕ) × (ℕ × ℕ) -- ((I, T), (m, hi))
  have hI0 : IsPolyTime (fun e : E0 => e.1.1) := PT.comp PT.fst PT.fst
  have hT0 : IsPolyTime (fun e : E0 => e.1.2) := PT.comp PT.snd PT.fst
  have hM0 : IsPolyTime (fun e : E0 => e.2.1) := PT.comp PT.fst PT.snd
  have hHi0 : IsPolyTime (fun e : E0 => e.2.2) := PT.comp PT.snd PT.snd
  have hBody : IsPolyTime (fun q : E0 × ℕ × (ℕ × ℕ) =>
      let lo := q.2.2.1
      let hi' := q.2.2.2
      if decide (lo < hi') then
        let mid := (lo + hi') / 2
        if decide (q.1.1.2 ≤ powU (iU q.1.1.1) mid q.1.2.1) then (lo, mid) else (mid + 1, hi')
      else (lo, hi')) := by
    have hq0 : IsPolyTime (fun q : E0 × ℕ × (ℕ × ℕ) => q) := PT.id'
    have hFst : IsPolyTime (fun q : E0 × ℕ × (ℕ × ℕ) => q.1) := PT.comp PT.fst hq0
    have hSnd : IsPolyTime (fun q : E0 × ℕ × (ℕ × ℕ) => q.2) := PT.comp PT.snd hq0
    let hIq := PT.comp hI0 hFst
    let hTq := PT.comp hT0 hFst
    let hMq := PT.comp hM0 hFst
    let hLo := PT.comp PT.fst (PT.comp PT.snd hSnd)
    let hHi := PT.comp PT.snd (PT.comp PT.snd hSnd)
    let hMid := PT.comp PT.half (pt_add hLo hHi)
    let hPow := PT.comp powU_polyTime (PT.pair (PT.comp iU_pt hIq) (PT.pair hMid hMq))
    have hres := PT.ite (pt_lt hLo hHi)
      (PT.ite (pt_le hTq hPow) (PT.pair hLo hMid) (PT.pair (pt_add hMid (PT.const 1)) hHi))
      (PT.pair hLo hHi)
    exact hres
  have hLim : IsPolyTime (fun e : E0 => min (Nat.size e.2.2 + 1) (8 * Nat.size (iU e.1.1))) :=
    pt_min (pt_add (pt_size hHi0) (PT.const 1)) (pt_mul (PT.const 8) (pt_size (PT.comp iU_pt hI0)))
  have hSz : IsPolyTime (fun q : E0 × (ℕ × ℕ) => Nat.size (iU q.1.1.1)) := by
    have hqF : IsPolyTime (fun q : E0 × (ℕ × ℕ) => q.1) := PT.fst
    have hIq := PT.comp hI0 hqF
    have hres := pt_size (PT.comp iU_pt hIq)
    exact hres
  have hOk : IsPolyTime (fun q : E0 × (ℕ × ℕ) =>
      let S' := Nat.size (iU q.1.1.1)
      decide (Nat.size q.2.1 ≤ 8 * S' + 1) && decide (Nat.size q.2.2 ≤ 8 * S' + 1)) :=
    pt_and
      (pt_le (pt_size (PT.comp PT.fst PT.snd)) (pt_add (pt_mul (PT.const 8) hSz) (PT.const 1)))
      (pt_le (pt_size (PT.comp PT.snd PT.snd)) (pt_add (pt_mul (PT.const 8) hSz) (PT.const 1)))
  have hLoop := forCapped_polyTime _ _ _ (0, 0) hBody hLim hOk
    (Polynomial.C 8 * Polynomial.X) (Polynomial.C 24 * Polynomial.X + Polynomial.C 10)
    (fun e => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hS := (iU_size_le_len e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e))
      exact (Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 8 hS))
    (fun e s hs => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [show s = (s.1, s.2) from rfl, len_pair, len_nat, len_nat]
      have hS := (iU_size_le_len e.1.1).trans ((len_fst_le e.1).trans (len_fst_le e))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hI : IsPolyTime (fun p : Inst × ℕ => p.1) := PT.fst
  have hE : IsPolyTime (fun p : Inst × ℕ => p.2) := PT.snd
  have hU := PT.comp iU_pt hI
  have hS := pt_size hU
  have hN := PT.comp iN_pt hI
  have hSig := PT.comp iSig_pt hI
  have hM := PT.comp iM_pt hI
  have he := pt_size (PT.comp PT.double hM)
  have hHi := pt_mul (pt_mul (pt_mul (PT.const 8) hN)
    (PT.comp pow2Cube_polyTime (PT.pair hU (pt_min (pt_size hSig) hS))))
    (PT.comp pow2Cube_polyTime (PT.pair hU (pt_min he hS)))
  have hCube := pt_mul (pt_mul (pt_mul (PT.const 8) hS) hS) hS
  have hT := pt_mul (pt_mul hN hE)
    (PT.comp pow2Cube_polyTime (PT.pair hU (pt_min (pt_mul he hM) hCube)))
  exact PT.comp PT.fst (PT.comp hLoop
    (PT.pair (PT.pair (PT.pair hI hT) (PT.pair hM hHi)) (PT.pair (PT.const 0) hHi)))

/-- **Final Polytime Algorithm `packedRun : List Bool → List Bool`**! -/
def packedRun (bits : List Bool) : List Bool :=
  let I := parseInst bits
  if !hasActiveBlockP I then []
  else
    let E := allPairsEstP I
    let a := dyadicRootP I E
    encodeDyadicP (iU I) (dyadicExp (iM I)) a

theorem packedRun_polyTime : IsPolyTime packedRun := by
  have hI := parseInst_polyTime
  have hAct := PT.comp hasActiveBlockP_polyTime hI
  have hE := PT.comp allPairsEstP_polyTime hI
  have hA := PT.comp dyadicRootP_polyTime (PT.pair hI hE)
  have hOut := PT.comp encodeDyadicP_polyTime
    (PT.pair (PT.comp iU_pt hI) (PT.pair (pt_size (PT.comp PT.double (PT.comp iM_pt hI))) hA))
  exact PT.ite (pt_not hAct) (PT.const []) hOut

end CoreAndTopPoly


/-! ### Exact Functional Equivalence: `packedRun = concreteRun` -/

section ExactEquivalence

/-- Helper: all derived parameter accessors on a valid instance match the exact parameters of `A, k, s`. -/
lemma validInst_params {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) :
    let n := A.stateCount
    let σ := A.alphabetSize
    let m := blockLen n σ k
    iM I = m ∧ iB I = paramB σ m ∧ iNs I = paramNs m ∧ iHt I = paramHt n m ∧
    iNt I = paramNt n m ∧ iGamma I = paramGamma n m ∧ iTheta I = paramTheta n m ∧
    iLayerBits I = paramLayerBits n σ m ∧ iTrialBits I = paramTrialBits n σ m ∧
    iCoreBits I = paramCoreBits n σ m ∧ iHout I = paramHout n s ∧ iTouter I = paramTouter n s ∧
    iWEntry I = n + Nat.size n + 1 ∧ iWE I = Nat.size (paramB σ m) + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [iM, iB, iNs, iHt, iNt, iGamma, iTheta, iLayerBits, iTrialBits, iCoreBits,
      iHout, iTouter, iWEntry, iWE, hV.n_eq, hV.sig_eq, hV.k_eq, hV.s_eq]

/-- Helper: `stepMask` always produces a bitmask strictly below `2 ^ A.stateCount`. -/
lemma stepMask_lt_two_pow (A : InputNFA) (mask : ℕ) (a : Fin A.alphabetSize) :
    stepMask A mask a < 2 ^ A.stateCount := by
  unfold stepMask
  calc _ ≤ ∑ v : Fin A.stateCount, 2 ^ v.1 := Finset.sum_le_sum fun v _ => by
            split_ifs; exact le_rfl; exact Nat.zero_le _
    _ = ∑ i ∈ Finset.range A.stateCount, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
    _ < 2 ^ A.stateCount := by
        generalize A.stateCount = N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Helper: `(L.filter P).length = ∑ c : Fin L.length, if P L[c] then 1 else 0`. -/
lemma list_filter_length_eq_sum {α : Type*} (L : List α) (P : α → Bool) :
    (L.filter P).length = ∑ c : Fin L.length, if P L[c] then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    cases hpx : P x <;> simp [hpx, ih, Nat.add_comm]

/-- Helper: `coreRunAux` exponents are ALWAYS `≤ paramB A.alphabetSize m` for every tape. -/
lemma coreRunAux_le_B (A : InputNFA) (p : Fin A.stateCount) (m : ℕ)
    (tCore : Fin (paramCoreBits A.stateCount A.alphabetSize m) → Bool) :
    ∀ step ℓ v, (coreRunAux A p m tCore step).2 ℓ v ≤ paramB A.alphabetSize m := by
  intro step
  induction step with
  | zero =>
    intro ℓ v; simp only [coreRunAux]; split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  | succ step ih =>
    intro ℓ v
    simp only [coreRunAux]
    split_ifs with h1 h2
    · exact ih ℓ v
    · simp only [layerUpdate]
      split_ifs
      · exact Nat.min_le_left _ _
      · exact Nat.zero_le _
      · exact ih ℓ v
    · exact ih ℓ v

/-- Helper: `predMaxExpComp` is `≤ B` whenever `e ℓ u ≤ B` for all `u`. -/
lemma predMaxExpComp_le_cap (A : InputNFA) (p : Fin A.stateCount) {e : ℕ → Fin A.stateCount → ℕ}
    {ℓ B : ℕ} (hcap : ∀ u, e ℓ u ≤ B) (v : Fin A.stateCount) :
    predMaxExpComp A p e ℓ v ≤ B := by
  unfold predMaxExpComp
  exact Finset.sup_le fun u _ => hcap u

/-- Helper: `finMedian` preserves uniform size bounds. -/
lemma finMedian_size_le {T M : ℕ} {v : Fin T → ℕ} (hv : ∀ i, Nat.size (v i) ≤ M) :
    Nat.size (finMedian v) ≤ M := by
  unfold finMedian
  have hopt : ∀ o : Option (Fin T), Nat.size (o.elim 0 v) ≤ M := fun o => by
    cases o with
    | none => simp
    | some i => exact hv i
  exact hopt _

/-- Helper: `finMedian` congruence across equal `h₁ = h₂`. -/
lemma finMedian_congr {h₁ h₂ : ℕ} (hh : h₁ = h₂) {f : Fin (2 * h₁ + 1) → ℕ} {g : Fin (2 * h₂ + 1) → ℕ}
    (hfg : ∀ (i : ℕ) (hi₁ : i < 2 * h₁ + 1) (hi₂ : i < 2 * h₂ + 1), f ⟨i, hi₁⟩ = g ⟨i, hi₂⟩) :
    finMedian f = finMedian g := by
  subst hh; congr 1; funext i; exact hfg i.1 i.2 i.2

/-- Exact equality of `candEdgePass` with the edge-filter predicate in `concreteLayerStep`. -/
lemma candEdgePass_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay ℓ : ℕ} (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    (hℓ : ℓ < k_lay)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    {curList : List (Fin A.stateCount × ℕ)} {curLen curPack : ℕ}
    (hL : ListPackMatches A I curList curLen curPack)
    (hcurθ : curList.length < paramTheta A.stateCount (blockLen A.stateCount A.alphabetSize k))
    (layerOff : ℕ)
    (hOff : layerOff + paramLayerBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length)
    (c : ℕ) (hc : c < A.stateCount * A.alphabetSize * curList.length) :
    let m := blockLen A.stateCount A.alphabetSize k
    let θ := paramTheta A.stateCount m
    let B := paramB A.alphabetSize m
    let LB := paramLayerBits A.stateCount A.alphabetSize m
    let flatLayer : Fin LB → Bool := fun b => tape ⟨layerOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerOff) hOff⟩
    let layerBits := flatLayer ∘ layerBitEquiv A.stateCount A.alphabetSize θ B
    let z := (candList A.stateCount A.alphabetSize curList.length)[c]'(by rw [candList_length]; exact hc)
    candEdgePass I p.1 ePack ℓ layerOff curLen curPack (reachMask A p (ℓ + 1)) c =
      ((reachMask A p (ℓ + 1)).testBit z.1.1 &&
       A.transition (curList[z.2.2]).1 z.2.1 z.1 &&
       isCanonMask A (curList[z.2.2]).2 z.2.1 z.1 (curList[z.2.2]).1 &&
       if h : z.2.2.1 < θ then
         bitsPass (fun bit => layerBits (z.1, z.2.1, ⟨z.2.2.1, h⟩, false, bit))
           (predMaxExpComp A p e ℓ z.1 - e ℓ (curList[z.2.2]).1)
       else false) := by
  intro m θ B LB flatLayer layerBits z
  let n := A.stateCount
  let σ := A.alphabetSize
  obtain ⟨hiM, hiB, _, _, _, _, hiθ, hiLB, _, _, _, _, _, _⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, hBS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hcurL : curLen = curList.length := hL.1
  have hLpos : 0 < curList.length :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc; exact Nat.not_lt_zero c hc
  have hv_lt : (c / curList.length) / A.alphabetSize < A.stateCount := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hLpos hσ)]
    rw [show A.stateCount * (curList.length * A.alphabetSize) = A.stateCount * A.alphabetSize * curList.length by ring]
    exact hc
  let v : Fin A.stateCount := ⟨(c / curList.length) / A.alphabetSize, hv_lt⟩
  let a : Fin A.alphabetSize := ⟨(c / curList.length) % A.alphabetSize, Nat.mod_lt _ hσ⟩
  let idx : Fin curList.length := ⟨c % curList.length, Nat.mod_lt _ hLpos⟩
  have hz : z = (v, a, idx) := candList_getElem A.stateCount A.alphabetSize curList.length c hc
  have hcurθ' : curList.length < θ := hcurθ
  have hidxθ : idx.1 < θ := lt_trans idx.2 hcurθ'
  obtain ⟨hmask_lt, hu_eq, hmask_eq⟩ := hL.2.2 idx
  have hbase_lt : (((v.1 * σ + a.1) * θ + idx.1) * 2) * B + B ≤ LB := by
    change (((v.1 * σ + a.1) * θ + idx.1) * 2) * B + B ≤ n * σ * θ * (2 * B)
    have hv' : v.1 + 1 ≤ n := v.2
    have ha' : a.1 < σ := a.2
    have h1 : v.1 * σ + a.1 + 1 ≤ n * σ := by
      have hm1 : (v.1 + 1) * σ ≤ n * σ := Nat.mul_le_mul_right σ hv'
      have hr1 : v.1 * σ + σ = (v.1 + 1) * σ := by ring
      omega
    have h2 : (v.1 * σ + a.1) * θ + idx.1 + 1 ≤ n * σ * θ := by
      have hm2 : (v.1 * σ + a.1 + 1) * θ ≤ n * σ * θ := Nat.mul_le_mul_right θ h1
      have hr2 : (v.1 * σ + a.1) * θ + θ = (v.1 * σ + a.1 + 1) * θ := by ring
      omega
    have h3 : ((v.1 * σ + a.1) * θ + idx.1) * 2 + 1 ≤ n * σ * θ * 2 := by omega
    calc (((v.1 * σ + a.1) * θ + idx.1) * 2) * B + B
        = (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B := by ring
      _ ≤ (n * σ * θ * 2) * B := Nat.mul_le_mul_right B h3
      _ = n * σ * θ * (2 * B) := by ring
  have hOff' : layerOff + LB ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  have hbitBase_eq : layerOff + (((v.1 * σ + a.1) * θ + idx.1) * 2) * B + B ≤
      tapePoly.eval (encodeInstance A k s).length := by omega
  have hℓS : ℓ ≤ Nat.size (iU I) := by
    have : k_lay ≤ m := hkm
    have : m ≤ Nat.size (iU I) := hmS
    omega
  have hrhs_fn : ∀ (w₁ w₂ : Fin A.stateCount × Fin A.alphabetSize × Fin curList.length), w₁ = w₂ →
      ((reachMask A p (ℓ + 1)).testBit w₁.1.1 &&
       A.transition (curList[w₁.2.2]).1 w₁.2.1 w₁.1 &&
       isCanonMask A (curList[w₁.2.2]).2 w₁.2.1 w₁.1 (curList[w₁.2.2]).1 &&
       if h : w₁.2.2.1 < θ then
         bitsPass (fun bit => layerBits (w₁.1, w₁.2.1, ⟨w₁.2.2.1, h⟩, false, bit))
           (predMaxExpComp A p e ℓ w₁.1 - e ℓ (curList[w₁.2.2]).1)
       else false) =
      ((reachMask A p (ℓ + 1)).testBit w₂.1.1 &&
       A.transition (curList[w₂.2.2]).1 w₂.2.1 w₂.1 &&
       isCanonMask A (curList[w₂.2.2]).2 w₂.2.1 w₂.1 (curList[w₂.2.2]).1 &&
       if h : w₂.2.2.1 < θ then
         bitsPass (fun bit => layerBits (w₂.1, w₂.2.1, ⟨w₂.2.2.1, h⟩, false, bit))
           (predMaxExpComp A p e ℓ w₂.1 - e ℓ (curList[w₂.2.2]).1)
       else false) := by rintro w _ rfl; rfl
  refine Eq.trans ?_ (hrhs_fn z (v, a, idx) hz).symm
  dsimp only [layerBits, flatLayer, Function.comp_apply]
  unfold candEdgePass
  simp only [hcurL, hV.sig_eq, hiθ, hiB]
  change ((reachMask A p (ℓ + 1)).testBit v.1 &&
      transBitP I (getListU I curPack idx.1) a.1 v.1 &&
      isCanonMaskP I (getListMask I curPack idx.1) a.1 v.1 (getListU I curPack idx.1) &&
      decide (idx.1 < θ) &&
      bitsPassP I (layerOff + (((v.1 * σ + a.1) * θ + idx.1) * 2) * B)
        (predMaxExpP I p.1 ePack ℓ v.1 - getE I ePack ℓ (getListU I curPack idx.1))) = _
  rw [hu_eq, hmask_eq, hV.trans_eq, isCanonMaskP_eq hV hnS _ a v _,
      predMaxExpP_eq hV hnS hσS hE p ℓ hℓ hℓS v, hE.2 ℓ hℓ _,
      dif_pos hidxθ, decide_eq_true hidxθ, Bool.and_true,
      bitsPassP_eq hV hBS _ _ hbitBase_eq]
  congr 1; congr 1
  funext bit
  have hval := layerBitEquiv_val n σ θ B v a ⟨idx.1, hidxθ⟩ false bit
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
  exact congrArg tape (Fin.ext (by dsimp only; rw [hval]; omega))

/-- Exact equality of `candPostPass` with the post-filter predicate in `concreteLayerStep`
(when `ℓ + 1 < k_lay`, i.e., `isLast = false`). -/
lemma candPostPass_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay ℓ : ℕ} (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    (hℓ1 : ℓ + 1 < k_lay)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    {curList : List (Fin A.stateCount × ℕ)} {curLen curPack : ℕ}
    (hL : ListPackMatches A I curList curLen curPack)
    (hcurθ : curList.length < paramTheta A.stateCount (blockLen A.stateCount A.alphabetSize k))
    (layerOff : ℕ)
    (hOff : layerOff + paramLayerBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length)
    (c : ℕ) (hc : c < A.stateCount * A.alphabetSize * curList.length) :
    let m := blockLen A.stateCount A.alphabetSize k
    let θ := paramTheta A.stateCount m
    let B := paramB A.alphabetSize m
    let LB := paramLayerBits A.stateCount A.alphabetSize m
    let flatLayer : Fin LB → Bool := fun b => tape ⟨layerOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerOff) hOff⟩
    let layerBits := flatLayer ∘ layerBitEquiv A.stateCount A.alphabetSize θ B
    let z := (candList A.stateCount A.alphabetSize curList.length)[c]'(by rw [candList_length]; exact hc)
    candPostPass I p.1 ePack ℓ layerOff curLen c =
      (if h : z.2.2.1 < θ then
         bitsPass (fun bit => layerBits (z.1, z.2.1, ⟨z.2.2.1, h⟩, true, bit))
           (e (ℓ + 1) z.1 - predMaxExpComp A p e ℓ z.1)
       else false) := by
  intro m θ B LB flatLayer layerBits z
  let n := A.stateCount
  let σ := A.alphabetSize
  obtain ⟨hiM, hiB, _, _, _, _, hiθ, hiLB, _, _, _, _, _, _⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, hBS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hcurL : curLen = curList.length := hL.1
  have hLpos : 0 < curList.length :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc; exact Nat.not_lt_zero c hc
  have hv_lt : (c / curList.length) / A.alphabetSize < A.stateCount := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hLpos hσ)]
    rw [show A.stateCount * (curList.length * A.alphabetSize) = A.stateCount * A.alphabetSize * curList.length by ring]
    exact hc
  let v : Fin A.stateCount := ⟨(c / curList.length) / A.alphabetSize, hv_lt⟩
  let a : Fin A.alphabetSize := ⟨(c / curList.length) % A.alphabetSize, Nat.mod_lt _ hσ⟩
  let idx : Fin curList.length := ⟨c % curList.length, Nat.mod_lt _ hLpos⟩
  have hz : z = (v, a, idx) := candList_getElem A.stateCount A.alphabetSize curList.length c hc
  have hcurθ' : curList.length < θ := hcurθ
  have hidxθ : idx.1 < θ := lt_trans idx.2 hcurθ'
  have hbase_lt : (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B + B ≤ LB := by
    change (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B + B ≤ n * σ * θ * (2 * B)
    have hv' : v.1 + 1 ≤ n := v.2
    have ha' : a.1 < σ := a.2
    have h1 : v.1 * σ + a.1 + 1 ≤ n * σ := by
      have hm1 : (v.1 + 1) * σ ≤ n * σ := Nat.mul_le_mul_right σ hv'
      have hr1 : v.1 * σ + σ = (v.1 + 1) * σ := by ring
      omega
    have h2 : (v.1 * σ + a.1) * θ + idx.1 + 1 ≤ n * σ * θ := by
      have hm2 : (v.1 * σ + a.1 + 1) * θ ≤ n * σ * θ := Nat.mul_le_mul_right θ h1
      have hr2 : (v.1 * σ + a.1) * θ + θ = (v.1 * σ + a.1 + 1) * θ := by ring
      omega
    have h3 : ((v.1 * σ + a.1) * θ + idx.1) * 2 + 2 ≤ n * σ * θ * 2 := by omega
    calc (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B + B
        = (((v.1 * σ + a.1) * θ + idx.1) * 2 + 2) * B := by ring
      _ ≤ (n * σ * θ * 2) * B := Nat.mul_le_mul_right B h3
      _ = n * σ * θ * (2 * B) := by ring
  have hOff' : layerOff + LB ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  have hbitBase_eq : layerOff + (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B + B ≤
      tapePoly.eval (encodeInstance A k s).length := by omega
  have hℓS : ℓ ≤ Nat.size (iU I) := by
    have : k_lay ≤ m := hkm
    have : m ≤ Nat.size (iU I) := hmS
    omega
  generalize hzg : z = w
  rcases w with ⟨w1, w2, w3⟩
  have hw1 : w1 = v := congrArg Prod.fst (hzg.symm.trans hz)
  have hw2 : w2 = a := congrArg (fun t => t.2.1) (hzg.symm.trans hz)
  have hw3 : w3 = idx := congrArg (fun t => t.2.2) (hzg.symm.trans hz)
  subst hw1 hw2 hw3
  dsimp only [layerBits, flatLayer, Function.comp_apply]
  unfold candPostPass
  simp only [hcurL, hV.sig_eq, hiθ, hiB]
  change (decide (idx.1 < θ) &&
      bitsPassP I (layerOff + (((v.1 * σ + a.1) * θ + idx.1) * 2 + 1) * B)
        (getE I ePack (ℓ + 1) v.1 - predMaxExpP I p.1 ePack ℓ v.1)) = _
  rw [predMaxExpP_eq hV hnS hσS hE p ℓ (by omega) hℓS v, hE.2 (ℓ + 1) hℓ1 v,
      dif_pos hidxθ, decide_eq_true hidxθ, Bool.true_and,
      bitsPassP_eq hV hBS _ _ hbitBase_eq]
  congr 1
  funext bit
  have hval := layerBitEquiv_val n σ θ B v a ⟨idx.1, hidxθ⟩ true bit
  simp only [↓reduceIte] at hval
  exact congrArg tape (Fin.ext (by dsimp only; rw [hval]; omega))

/-- Exact equality of `layerCountLastP` with final-layer count in `concreteLayerStep`. -/
lemma layerCountLastP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay ℓ : ℕ} (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    (hℓ : ℓ < k_lay)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    {curList : List (Fin A.stateCount × ℕ)} {curLen curPack : ℕ}
    (hL : ListPackMatches A I curList curLen curPack)
    (hcurθ : curList.length < paramTheta A.stateCount (blockLen A.stateCount A.alphabetSize k))
    (layerOff : ℕ)
    (hOff : layerOff + paramLayerBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length)
    (vTgt : Fin A.stateCount) :
    let m := blockLen A.stateCount A.alphabetSize k
    let θ := paramTheta A.stateCount m
    let B := paramB A.alphabetSize m
    let LB := paramLayerBits A.stateCount A.alphabetSize m
    let flatLayer : Fin LB → Bool := fun b => tape ⟨layerOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerOff) hOff⟩
    let layerBits := flatLayer ∘ layerBitEquiv A.stateCount A.alphabetSize θ B
    let E : LStepEnv := (((I, p.1), (ePack, ℓ)), ((layerOff, curLen), (curPack, reachMask A p (ℓ + 1))))
    let passedEdge := (candList A.stateCount A.alphabetSize curList.length).filter fun ⟨v, a, idx⟩ =>
      (reachMask A p (ℓ + 1)).testBit v.1 &&
      A.transition (curList[idx]).1 a v &&
      isCanonMask A (curList[idx]).2 a v (curList[idx]).1 &&
      if h : idx.1 < θ then
        bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, false, bit))
          (predMaxExpComp A p e ℓ v - e ℓ (curList[idx]).1)
      else false
    layerCountLastP E vTgt.1 = (passedEdge.filter fun z => decide (z.1 = vTgt)).length := by
  intro m θ B LB flatLayer layerBits E passedEdge
  let n := A.stateCount
  let σ := A.alphabetSize
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcandS, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hcurL : curLen = curList.length := hL.1
  have hcurθ' : curList.length < θ := hcurθ
  have hcandS' : n * σ * θ ≤ Nat.size (iU I) := hcandS
  have htot_le : n * σ * curList.length ≤ Nat.size (iU I) := by
    have : n * σ * curList.length ≤ n * σ * θ := Nat.mul_le_mul_left _ (Nat.le_of_lt hcurθ')
    exact this.trans hcandS'
  have hmin : min (iN I * iSig I * curLen) (Nat.size (iU I)) = n * σ * curList.length := by
    rw [hV.n_eq, hV.sig_eq, hcurL, min_eq_left htot_le]
  unfold layerCountLastP
  rw [sumP_eq (hcap := by
    dsimp only [E, lsI, lsP, lsEPack, lsEll, lsOff, lsLen, lsPack, lsRm]
    have hsum_le : (∑ c : Fin (min (iN I * iSig I * curLen) (Nat.size (iU I))),
        if (decide ((c.1 / curLen) / iSig I = vTgt.1) &&
           candEdgePass I p.1 ePack ℓ layerOff curLen curPack (reachMask A p (ℓ + 1)) c.1) = true
        then 1 else 0) ≤ Nat.size (iU I) := by
      calc _ ≤ ∑ _c : Fin (min (iN I * iSig I * curLen) (Nat.size (iU I))), 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = min (iN I * iSig I * curLen) (Nat.size (iU I)) := by simp
        _ ≤ Nat.size (iU I) := Nat.min_le_right _ _
    have hsz : Nat.size (Nat.size (iU I)) ≤ Nat.size (iU I) :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    exact ((Nat.size_le_size hsum_le).trans hsz).trans (Nat.le_succ _))]
  dsimp only [E, lsI, lsP, lsEPack, lsEll, lsOff, lsLen, lsPack, lsRm, passedEdge, layerBits, flatLayer,
    Function.comp_apply]
  rw [List.filter_filter, list_filter_length_eq_sum]
  have hlen_c : (candList n σ curList.length).length = n * σ * curList.length := candList_length n σ curList.length
  let eFin : Fin (min (iN I * iSig I * curLen) (Nat.size (iU I))) ≃ Fin (candList n σ curList.length).length :=
    finCongr (by rw [hmin, hlen_c])
  refine Fintype.sum_equiv eFin _ _ fun c => ?_
  have hc_lt : c.1 < n * σ * curList.length := by rw [← hmin]; exact c.2
  have hz := candList_getElem n σ curList.length c.1 hc_lt
  have hce := candEdgePass_eq hV hσ hk hs p hkm hℓ hE hL hcurθ layerOff hOff c.1 hc_lt
  dsimp only at hce
  have hidx_eq : (candList n σ curList.length)[eFin c] =
      (candList n σ curList.length)[c.1]'(by rw [hlen_c]; exact hc_lt) := rfl
  have hv_eq : decide ((c.1 / curLen) / iSig I = vTgt.1) =
      decide (((candList n σ curList.length)[c.1]'(by rw [hlen_c]; exact hc_lt)).1 = vTgt) := by
    have hdiv_eq : (c.1 / curLen) / iSig I = (c.1 / curList.length) / σ := by
      generalize c.1 = x; rw [hcurL, hV.sig_eq]
    rw [hdiv_eq, hz]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.ext_iff]
  refine congrArg (fun b : Bool => if b = true then (1 : ℕ) else 0) ?_
  rw [hidx_eq, hv_eq, hce, Bool.and_comm]

/- Exact equality of `layerNextListP` with `passedPost` and `nextList` in `concreteLayerStep`
(when `ℓ + 1 < k_lay`). -/
set_option maxHeartbeats 600000 in
lemma layerNextListP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay ℓ : ℕ} (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    (hℓ1 : ℓ + 1 < k_lay)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    {curList : List (Fin A.stateCount × ℕ)} {curLen curPack : ℕ}
    (hL : ListPackMatches A I curList curLen curPack)
    (hcurθ : curList.length < paramTheta A.stateCount (blockLen A.stateCount A.alphabetSize k))
    (layerOff totalS : ℕ)
    (hOff : layerOff + paramLayerBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length) :
    let m := blockLen A.stateCount A.alphabetSize k
    let θ := paramTheta A.stateCount m
    let B := paramB A.alphabetSize m
    let LB := paramLayerBits A.stateCount A.alphabetSize m
    let flatLayer : Fin LB → Bool := fun b => tape ⟨layerOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerOff) hOff⟩
    let layerBits := flatLayer ∘ layerBitEquiv A.stateCount A.alphabetSize θ B
    let E : LStepEnv := (((I, p.1), (ePack, ℓ)), ((layerOff, curLen), (curPack, reachMask A p (ℓ + 1))))
    let passedEdge := (candList A.stateCount A.alphabetSize curList.length).filter fun ⟨v, a, idx⟩ =>
      (reachMask A p (ℓ + 1)).testBit v.1 &&
      A.transition (curList[idx]).1 a v &&
      isCanonMask A (curList[idx]).2 a v (curList[idx]).1 &&
      if h : idx.1 < θ then
        bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, false, bit))
          (predMaxExpComp A p e ℓ v - e ℓ (curList[idx]).1)
      else false
    let passedPost := passedEdge.filter fun ⟨v, a, idx⟩ =>
      if h : idx.1 < θ then
        bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, true, bit))
          (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
      else false
    let res := layerNextListP E totalS
    res.1 = passedPost.length ∧
    (totalS + passedPost.length < θ →
      ListPackMatches A I (passedPost.map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a))
        res.1 res.2) := by
  intro m θ B LB flatLayer layerBits E passedEdge passedPost res
  let n := A.stateCount
  let σ := A.alphabetSize
  let S := Nat.size (iU I)
  obtain ⟨_, _, _, _, _, _, hiθ, _, _, _, _, _, hiWE, _⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, _, _, _, _, _, _, hθS, _, _, _, _, _, _, _, hcandS, _, _, hlPackS, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hcurL : curLen = curList.length := hL.1
  have hcurθ' : curList.length < θ := hcurθ
  have hcandS' : n * σ * θ ≤ S := hcandS
  have hlPackS' : θ * (n + Nat.size n + 1) ≤ 4 * S * S := hlPackS
  have htot_le : n * σ * curList.length ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt hcurθ')).trans hcandS'
  have hmin : min (iN I * iSig I * curLen) S = n * σ * curList.length := by
    rw [hV.n_eq, hV.sig_eq, hcurL, min_eq_left htot_le]
  let edgeP : Fin n × Fin σ × Fin curList.length → Bool := fun ⟨v, a, idx⟩ =>
    (reachMask A p (ℓ + 1)).testBit v.1 &&
    A.transition (curList[idx]).1 a v &&
    isCanonMask A (curList[idx]).2 a v (curList[idx]).1 &&
    if h : idx.1 < θ then
      bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, false, bit))
        (predMaxExpComp A p e ℓ v - e ℓ (curList[idx]).1)
    else false
  let postP : Fin n × Fin σ × Fin curList.length → Bool := fun ⟨v, a, idx⟩ =>
    if h : idx.1 < θ then
      bitsPass (fun bit => layerBits (v, a, ⟨idx.1, h⟩, true, bit))
        (e (ℓ + 1) v - predMaxExpComp A p e ℓ v)
    else false
  let bothP : Fin n × Fin σ × Fin curList.length → Bool := fun z => edgeP z && postP z
  let body : (LStepEnv × ℕ) × ℕ × (ℕ × ℕ) → ℕ × ℕ := fun q =>
    let E' := q.1.1
    let totS := q.1.2
    let cand := q.2.1
    let nLen := q.2.2.1
    let nPack := q.2.2.2
    let I' := lsI E'
    if candEdgePass I' (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') (lsPack E') (lsRm E') cand &&
       candPostPass I' (lsP E') (lsEPack E') (lsEll E') (lsOff E') (lsLen E') cand
    then
      let idx := cand % lsLen E'
      let va := cand / lsLen E'
      let a := va % iSig I'
      let v := va / iSig I'
      let mask := getListMask I' (lsPack E') idx
      if decide (totS + nLen < iTheta I') then
        (nLen + 1, pushList I' nPack nLen v (stepMaskP I' mask a))
      else (nLen + 1, nPack)
    else (nLen, nPack)
  -- Prefix invariant for `forAux body (E, totalS) (0, 0) j`:
  have hfor : ∀ j ≤ n * σ * curList.length,
      let pref := ((candList n σ curList.length).take j).filter bothP
      let st := forAux body (E, totalS) (0, 0) j
      st.1 = pref.length ∧
      st.2 < 2 ^ (θ * iWEntry I) ∧
      (totalS + pref.length < θ →
        ListPackMatches A I (pref.map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a)) st.1 st.2) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp [forAux], by positivity, fun _ => ?_⟩
      refine ⟨by simp [forAux], by simp [forAux], fun idx => Fin.elim0 idx⟩
    | succ j ih =>
      intro hj
      have hj_lt : j < n * σ * curList.length := hj
      obtain ⟨hLen_j, hPack_j, hMatch_j⟩ := ih (Nat.le_of_lt hj_lt)
      set prefJ := ((candList n σ curList.length).take j).filter bothP
      set stJ := forAux body (E, totalS) (0, 0) j
      obtain ⟨z, hz_def⟩ : ∃ z : Fin A.stateCount × Fin A.alphabetSize × Fin curList.length,
          z = (candList n σ curList.length)[j]'(by rw [candList_length]; exact hj_lt) := ⟨_, rfl⟩
      have htake : (candList n σ curList.length).take (j + 1) =
          (candList n σ curList.length).take j ++ [z] := by
        rw [hz_def]; exact List.take_succ_eq_append_getElem (by rw [candList_length]; exact hj_lt)
      have hfilt : ((candList n σ curList.length).take (j + 1)).filter bothP =
          if bothP z = true then prefJ ++ [z] else prefJ := by
        rw [htake, List.filter_append, List.filter_cons, List.filter_nil]
        cases bothP z <;> simp [prefJ]
      have hcond_eq : (candEdgePass I p.1 ePack ℓ layerOff curLen curPack (reachMask A p (ℓ + 1)) j &&
          candPostPass I p.1 ePack ℓ layerOff curLen j) = bothP z := by
        have hce := candEdgePass_eq hV hσ hk hs p hkm (ℓ := ℓ) (by omega) hE hL hcurθ layerOff hOff j hj_lt
        have hcp := candPostPass_eq hV hσ hk hs p hkm hℓ1 hE hL hcurθ layerOff hOff j hj_lt
        dsimp only at hce hcp
        rw [hce, hcp]
        exact (congrArg bothP hz_def).symm
      rw [forAux]
      change (let pref := ((candList n σ curList.length).take (j + 1)).filter bothP
        let st := body ((E, totalS), j, stJ)
        st.1 = pref.length ∧ st.2 < 2 ^ (θ * iWEntry I) ∧
        (totalS + pref.length < θ →
          ListPackMatches A I (pref.map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a)) st.1 st.2))
      dsimp only [body, E, lsI, lsP, lsEPack, lsEll, lsOff, lsLen, lsPack, lsRm]
      rw [hfilt]
      by_cases hbz : bothP z = true
      · have hct : (candEdgePass I p.1 ePack ℓ layerOff curLen curPack (reachMask A p (ℓ + 1)) j &&
            candPostPass I p.1 ePack ℓ layerOff curLen j) = true := hcond_eq.trans hbz
        simp only [hct, hbz, ↓reduceIte, List.length_append, List.length_singleton, hLen_j, hiθ]
        by_cases hcap : totalS + prefJ.length < θ
        · rw [if_pos (decide_eq_true hcap)]
          obtain ⟨hM_len, hM_pack, hM_get⟩ := hMatch_j hcap
          have hz_eq := hz_def.trans (candList_getElem n σ curList.length j hj_lt)
          have hv_eq : (j / curLen) / iSig I = z.1.1 := by
            rw [hcurL, hV.sig_eq]; exact (congrArg (fun t => t.1.1) hz_eq).symm
          have ha_eq : (j / curLen) % iSig I = z.2.1.1 := by
            rw [hcurL, hV.sig_eq]; exact (congrArg (fun t => t.2.1.1) hz_eq).symm
          have hidx_eq : j % curLen = z.2.2.1 := by
            rw [hcurL]; exact (congrArg (fun t => t.2.2.1) hz_eq).symm
          have hmask_get : getListMask I curPack (j % curLen) = (curList[z.2.2]).2 := by
            rw [hidx_eq]; exact (hL.2.2 z.2.2).2.2
          let sm := stepMask A (curList[z.2.2]).2 z.2.1
          have hsm_eq : stepMaskP I (getListMask I curPack (j % curLen)) ((j / curLen) % iSig I) = sm := by
            rw [hmask_get, ha_eq]; exact stepMaskP_eq hV hnS _ z.2.1
          have hsm_lt : sm < 2 ^ n := stepMask_lt_two_pow A _ _
          obtain ⟨_, hent_lt, hent_u, hent_m⟩ := entryOf_spec hV hnS z.1 sm hsm_lt
          have hsh_le : prefJ.length * iWEntry I ≤ 8 * S * S * S := by
            have h1 : prefJ.length * iWEntry I ≤ θ * iWEntry I :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : θ * iWEntry I ≤ 4 * S * S := by rw [hiWE]; exact hlPackS'
            have h3 : 4 * S * S ≤ 8 * S * S * S := by
              have ha : 4 * S * S ≤ 4 * S * S * S := Nat.le_mul_of_pos_right _ hS1
              have hb := four_cube_le_eight_cube S
              omega
            exact (h1.trans h2).trans h3
          have hpush_eq : pushList I stJ.2 prefJ.length ((j / curLen) / iSig I)
              (stepMaskP I (getListMask I curPack (j % curLen)) ((j / curLen) % iSig I)) =
              stJ.2 + entryOf I z.1.1 sm * 2 ^ (prefJ.length * iWEntry I) := by
            unfold pushList
            rw [hv_eq, hsm_eq, shiftLeftCube_eq (iU I) _ _ hsh_le]
          have hst_lt : stJ.2 < 2 ^ (prefJ.length * iWEntry I) := by rw [← hLen_j]; exact hM_pack
          obtain ⟨hnew_lt, hnew_last, hnew_prev⟩ := getSlot_append hst_lt hent_lt
          have hle_θ : (prefJ.length + 1) * iWEntry I ≤ θ * iWEntry I :=
            Nat.mul_le_mul_right _ (by omega)
          refine ⟨rfl, ?_, fun _ => ?_⟩
          · rw [hpush_eq]; exact lt_of_lt_of_le hnew_lt (Nat.pow_le_pow_right (by omega) hle_θ)
          · refine ⟨by simp, ?_, ?_⟩
            · rw [hpush_eq]; exact hnew_lt
            · intro idx
              have hmap_app : ((prefJ ++ [z]).map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a)) =
                  (prefJ.map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a)) ++
                    [(z.1, stepMask A (curList[z.2.2]).2 z.2.1)] := by simp
              by_cases hlt : idx.1 < prefJ.length
              · have hget_eq : (((prefJ ++ [z]).map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a))[idx]) =
                    (prefJ.map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a))[idx.1]'(by simp; exact hlt) := by
                  simp only [hmap_app]
                  dsimp only [Fin.getElem_fin]
                  rw [List.getElem_append_left (by simpa only [List.length_map] using hlt)]
                obtain ⟨h1, h2, h3⟩ := hM_get ⟨idx.1, by simp; exact hlt⟩
                rw [hget_eq]
                refine ⟨h1, ?_, ?_⟩
                · unfold getListU; rw [hpush_eq, hnew_prev idx.1 hlt]; exact h2
                · rw [hpush_eq]; unfold getListMask; rw [hnew_prev idx.1 hlt]; exact h3
              · have heq_idx : idx.1 = prefJ.length := by have := idx.2; simp at this; omega
                have hget_eq : (((prefJ ++ [z]).map fun ⟨v, a, idx⟩ => (v, stepMask A (curList[idx]).2 a))[idx]) =
                    (z.1, stepMask A (curList[z.2.2]).2 z.2.1) := by
                  simp only [hmap_app]
                  dsimp only [Fin.getElem_fin]
                  rw [List.getElem_append_right (by rw [List.length_map]; exact heq_idx.ge)]
                  simp [heq_idx]
                rw [hget_eq]
                refine ⟨hsm_lt, ?_, ?_⟩
                · unfold getListU; rw [hpush_eq, heq_idx, hnew_last, hV.n_eq]; exact hent_u
                · rw [hpush_eq]; unfold getListMask; rw [heq_idx, hnew_last, hV.n_eq]; exact hent_m
        · rw [if_neg (show ¬decide (totalS + prefJ.length < θ) = true from
            fun h => hcap (of_decide_eq_true h))]
          exact ⟨rfl, hPack_j, fun hbad => by omega⟩
      · have hcf : (candEdgePass I p.1 ePack ℓ layerOff curLen curPack (reachMask A p (ℓ + 1)) j &&
            candPostPass I p.1 ePack ℓ layerOff curLen j) = false := hcond_eq.trans (Bool.eq_false_iff.mpr hbz)
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, if_neg hbz]
        exact ⟨hLen_j, hPack_j, hMatch_j⟩
  dsimp only [res]
  unfold layerNextListP
  dsimp only [E, lsI, lsLen]
  rw [hmin, forCappedAux_eq_forAux]
  · have htake_all : (candList n σ curList.length).take (n * σ * curList.length) =
        candList n σ curList.length := List.take_of_length_le (by rw [candList_length])
    obtain ⟨h1, _, h3⟩ := hfor (n * σ * curList.length) le_rfl
    dsimp only at h1 h3
    rw [htake_all] at h1 h3
    have hpp_eq : passedPost = (candList n σ curList.length).filter bothP := by
      change ((candList n σ curList.length).filter edgeP).filter postP = _
      rw [List.filter_filter]
      refine List.filter_congr fun z _ => Bool.and_comm _ _
    rw [hpp_eq]
    exact ⟨h1, h3⟩
  · intro i hi
    obtain ⟨h1, h2, _⟩ := hfor (i + 1) hi
    dsimp only [E, lsI]
    have hlen_le : ((candList n σ curList.length).take (i + 1) |>.filter bothP).length ≤ S := by
      calc _ ≤ ((candList n σ curList.length).take (i + 1)).length := List.length_filter_le _ _
        _ ≤ (candList n σ curList.length).length := by rw [List.length_take]; exact Nat.min_le_right _ _
        _ = n * σ * curList.length := candList_length _ _ _
        _ ≤ S := htot_le
    have hsz1 : Nat.size (forAux body (E, totalS) (0, 0) (i + 1)).1 ≤ S + 1 :=
      ((by rw [h1]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hlen_le : Nat.size _ ≤ S)).trans (Nat.le_succ _)
    have hsz2 : Nat.size (forAux body (E, totalS) (0, 0) (i + 1)).2 ≤ 4 * S * S + 1 := by
      have hsz : Nat.size (forAux body (E, totalS) (0, 0) (i + 1)).2 ≤ 4 * S * S := by
        rw [Nat.size_le]
        have hle : θ * iWEntry I ≤ 4 * S * S := by rw [hiWE]; exact hlPackS'
        exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hle)
      exact hsz.trans (Nat.le_succ _)
    exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hsz1, decide_eq_true hsz2⟩

private lemma trial_next_bounds (A : InputNFA) (I : Inst)
    (step k_lay θ total : ℕ) (v : Fin A.stateCount) (r : ℕ × ℕ)
    {L : ℕ} {xs : List (Fin A.stateCount × ℕ)}
    (hlen : r.1 = L)
    (hmatch : total + L < θ → ListPackMatches A I xs r.1 r.2) :
    let stP : TrialSt :=
      if decide (θ ≤ total + r.1) then ((true, θ), ((0, 0), 0))
      else ((false, total + r.1), ((r.1, r.2), 0))
    let stC : Bool × ℕ × List (Fin A.stateCount × ℕ) × (Fin A.stateCount → ℕ) :=
      if θ ≤ total + L then (true, θ, [], fun _ => 0)
      else (false, total + L, xs, fun _ => 0)
    stP.1.1 = stC.1 ∧ stP.1.2 = stC.2.1 ∧ stP.2.2 = stC.2.2.2 v ∧
    stP.1.2 ≤ θ ∧ stP.2.1.1 ≤ θ ∧ stP.2.1.2 < 2 ^ (θ * iWEntry I) ∧
    stP.2.2 ≤ A.stateCount * A.alphabetSize * θ ∧
    (step + 1 < k_lay → stC.1 = false →
      stC.2.1 < θ ∧ stC.2.2.1.length < θ ∧ ListPackMatches A I stC.2.2.1 stP.2.1.1 stP.2.1.2) := by
  subst L
  dsimp only
  by_cases hc : θ ≤ total + r.1
  · rw [if_pos (decide_eq_true hc), if_pos hc]
    exact ⟨rfl, rfl, rfl, le_rfl, Nat.zero_le _, pow_pos (by decide : 0 < (2 : ℕ)) _,
      Nat.zero_le _, fun _ he => by cases he⟩
  · have ht := Nat.lt_of_not_ge hc
    have hr : r.1 < θ := (Nat.le_add_left _ _).trans_lt ht
    have hm := hmatch ht
    have hp := lt_of_lt_of_le hm.2.1 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ hr.le))
    rw [if_neg (show ¬decide (θ ≤ total + r.1) = true from
      fun h => hc (of_decide_eq_true h)), if_neg hc]
    exact ⟨rfl, rfl, rfl, ht.le, hr.le, hp, Nat.zero_le _,
      fun _ _ => ⟨ht, hm.1 ▸ hr, hm⟩⟩

/-- Exact equality of `trialP` with `concreteTrial` for any target state `vTgt : Fin n`. -/
lemma trialP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay : ℕ} (hk1 : 1 ≤ k_lay)
    (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    (trialOff : ℕ)
    (hOff : trialOff + paramTrialBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length)
    (vTgt : Fin A.stateCount) :
    let m := blockLen A.stateCount A.alphabetSize k
    let TB := paramTrialBits A.stateCount A.alphabetSize m
    let tTrial : Fin TB → Bool := fun b => tape ⟨trialOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 trialOff) hOff⟩
    trialP I p.1 ePack k_lay trialOff vTgt.1 =
      ((concreteTrial A p m e k_lay tTrial).1, (concreteTrial A p m e k_lay tTrial).2 vTgt) := by
  intro m TB tTrial
  let n := A.stateCount
  let σ := A.alphabetSize
  let θ := paramTheta n m
  let B := paramB σ m
  let LB := paramLayerBits n σ m
  let S := Nat.size (iU I)
  obtain ⟨_, _, _, _, _, _, hiθ, hiLB, _, _, _, _, hiWE, _⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, _, _, _, _, _, hθS, _, _, _, _, _, _, _, hcandS, _, _, hlPackS, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
  have hm1 : 1 ≤ m := blockLen_pos n σ k hk
  have hθgt1 : 1 < θ := paramTheta_gt_one hn1 hm1
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hkm' : k_lay ≤ m := hkm
  have hmS' : m ≤ S := hmS
  have hθS' : θ ≤ S := hθS
  have hcandS' : n * σ * θ ≤ S := hcandS
  have hlPackS' : θ * (n + Nat.size n + 1) ≤ 4 * S * S := hlPackS
  have hOff' : trialOff + m * LB ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  let E : ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) := (((I, p.1), (ePack, k_lay)), (trialOff, vTgt.1))
  let body : (((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ × TrialSt → TrialSt := fun q =>
    layerStepP q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.2.1 (decide (q.2.1 + 1 = q.1.1.2.2))
      (q.1.2.1 + q.2.1 * iLayerBits q.1.1.1.1) q.1.2.2 q.2.2
  have hp2_lt : 2 ^ p.1 < 2 ^ n := Nat.pow_lt_pow_right (by omega) p.2
  have hinit_pow : pow2Cube (iU I) (min p.1 S) = 2 ^ p.1 := by
    have hpS : p.1 ≤ S := (Nat.le_of_lt p.2).trans hnS
    rw [min_eq_left hpS, pow2Cube_eq (iU I) p.1 (le_eight_cube hS1 hpS)]
  let initSt : TrialSt := ((false, 1), ((1, entryOf I p.1 (pow2Cube (iU I) (min p.1 S))), 0))
  -- Induction invariant over `step ≤ k_lay`:
  have hfor : ∀ step ≤ k_lay,
      let stP := forAux body E initSt step
      let stC := concreteTrialAux A p m e k_lay tTrial step
      stP.1.1 = stC.1 ∧ stP.1.2 = stC.2.1 ∧ stP.2.2 = stC.2.2.2 vTgt ∧
      stP.1.2 ≤ θ ∧ stP.2.1.1 ≤ θ ∧ stP.2.1.2 < 2 ^ (θ * iWEntry I) ∧
      stP.2.2 ≤ n * σ * θ ∧
      (step < k_lay → stC.1 = false →
        stC.2.1 < θ ∧ stC.2.2.1.length < θ ∧ ListPackMatches A I stC.2.2.1 stP.2.1.1 stP.2.1.2) := by
    intro step
    induction step with
    | zero =>
      intro _
      obtain ⟨_, hent_lt, hent_u, hent_m⟩ := entryOf_spec hV hnS p (2 ^ p.1) hp2_lt
      have hle_θ : 1 * iWEntry I ≤ θ * iWEntry I := Nat.mul_le_mul_right _ (by omega)
      refine ⟨rfl, rfl, rfl, by dsimp [forAux, initSt]; omega, by dsimp [forAux, initSt]; omega, ?_, Nat.zero_le _, fun _ _ => ?_⟩
      · simp only [forAux, initSt, hinit_pow]
        exact lt_of_lt_of_le hent_lt (by rw [one_mul] at hle_θ; exact Nat.pow_le_pow_right (by omega) hle_θ)
      · refine ⟨hθgt1, hθgt1, rfl, ?_, fun idx => ?_⟩
        · simp only [forAux, initSt, hinit_pow, one_mul]; exact hent_lt
        · have hi0 : idx.1 = 0 := by have := idx.2; simp only [concreteTrialAux, List.length_singleton] at this; omega
          have hget : (concreteTrialAux A p m e k_lay tTrial 0).2.2.1[idx] = (p, 2 ^ p.1) := by
            change ([(p, 2 ^ p.1)])[idx.1]'(by simpa [concreteTrialAux] using idx.2) = (p, 2 ^ p.1)
            simp [hi0]
          rw [hget]
          refine ⟨hp2_lt, ?_, ?_⟩
          · simp only [forAux, initSt, hinit_pow, getListU, getSlot, hi0, zero_mul, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt hent_lt, hV.n_eq]
            exact hent_u
          · simp only [forAux, initSt, hinit_pow, getListMask, getSlot, hi0, zero_mul, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt hent_lt, hV.n_eq]
            exact hent_m
    | succ step ih =>
      intro hstep
      have hstep_lt : step < k_lay := hstep
      have hstep_m : step < m := lt_of_lt_of_le hstep_lt hkm
      obtain ⟨hAb, hTot, hCnt, hTot_le, _, _, _, hInv⟩ := ih (Nat.le_of_lt hstep_lt)
      rw [forAux]
      simp only [body, E, concreteTrialAux, hstep_m, ↓reduceDIte]
      set stP := forAux body E initSt step
      set stC := concreteTrialAux A p m e k_lay tTrial step
      unfold layerStepP
      dsimp only
      rw [hAb, hTot]
      by_cases hab : stC.1 = true
      · simp only [hab, ↓reduceIte, concreteLayerStep]
        exact ⟨trivial, trivial, trivial, by rw [← hTot]; exact hTot_le, Nat.zero_le _, by positivity,
          Nat.zero_le _, fun _ hbad => by simp [hab] at hbad⟩
      · have habf : stC.1 = false := Bool.eq_false_iff.mpr hab
        obtain ⟨hTot_lt, hCur_lt, hLMatch⟩ := hInv hstep_lt habf
        have hrm_eq : reachMaskP I p.1 (step + 1) = reachMask A p (step + 1) :=
          reachMaskP_eq hV hnS hσS p (step + 1) (by change step + 1 ≤ S; omega)
        have hOff_step : trialOff + step * LB + LB ≤ tapePoly.eval (encodeInstance A k s).length := by
          have h1 : (step + 1) * LB ≤ m * LB := Nat.mul_le_mul_right LB hstep_m
          have h2 : step * LB + LB = (step + 1) * LB := by ring
          omega
        have hflat_eq : sliceTape m LB tTrial ⟨step, hstep_m⟩ =
            fun b : Fin LB => tape ⟨trialOff + step * LB + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 _) hOff_step⟩ := by
          funext b; simp only [sliceTape, tTrial]; exact congrArg tape (Fin.ext (by dsimp only; omega))
        simp only [habf, Bool.false_eq_true, ↓reduceIte, hrm_eq, hiLB, concreteLayerStep]
        rw [hflat_eq]
        by_cases hlast : step + 1 = k_lay
        · simp only [decide_eq_true hlast, ↓reduceIte]
          have hcnt_eq := layerCountLastP_eq hV hσ hk hs p hkm hstep_lt hE hLMatch hCur_lt
            (trialOff + step * LB) hOff_step vTgt
          dsimp only at hcnt_eq
          have hcnt_le : ∀ (p1 p2 : Fin n × Fin σ × Fin stC.2.2.1.length → Bool),
              (((candList n σ stC.2.2.1.length).filter p1).filter p2).length ≤ n * σ * θ := fun p1 p2 => by
            calc _ ≤ (candList n σ stC.2.2.1.length).length :=
                  (List.length_filter_le _ _).trans (List.length_filter_le _ _)
              _ = n * σ * stC.2.2.1.length := candList_length _ _ _
              _ ≤ n * σ * θ := Nat.mul_le_mul_left _ (Nat.le_of_lt hCur_lt)
          refine ⟨trivial, trivial, hcnt_eq, by rw [← hTot]; exact hTot_le, Nat.zero_le _, by positivity, ?_, fun hbad _ => by omega⟩
          rw [hcnt_eq]; exact hcnt_le _ _
        · have hstep1_lt : step + 1 < k_lay := by omega
          simp only [decide_eq_false hlast, Bool.false_eq_true, ↓reduceIte, hiθ]
          obtain ⟨hLen_eq, hNext_match⟩ := layerNextListP_eq hV hσ hk hs p hkm hstep1_lt hE hLMatch hCur_lt
            (trialOff + step * LB) stC.2.1 hOff_step
          dsimp only at hLen_eq hNext_match
          set nextRes := layerNextListP
            (((I, p.1), (ePack, step)), ((trialOff + step * LB, stP.2.1.1), (stP.2.1.2, reachMask A p (step + 1))))
            stC.2.1
          exact trial_next_bounds A I step k_lay θ stC.2.1 vTgt nextRes hLen_eq hNext_match
  unfold trialP concreteTrial
  dsimp only
  have hmin : min k_lay S = k_lay := min_eq_left (hkm.trans hmS)
  rw [hmin, forCappedAux_eq_forAux]
  · obtain ⟨h1, _, h3, _, _, _, _, _⟩ := hfor k_lay le_rfl
    exact Prod.ext h1 h3
  · intro i hi
    obtain ⟨_, _, _, hTot_le, hLen_le, hPack_lt, hCnt_le, _⟩ := hfor (i + 1) hi
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hsz1 : Nat.size (forAux body E initSt (i + 1)).1.2 ≤ S + 1 :=
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hTot_le.trans hθS')).trans (Nat.le_succ _)
    have hsz2 : Nat.size (forAux body E initSt (i + 1)).2.1.1 ≤ S + 1 :=
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hLen_le.trans hθS')).trans (Nat.le_succ _)
    have hsz3 : Nat.size (forAux body E initSt (i + 1)).2.1.2 ≤ 4 * S * S + 1 := by
      have h1 : Nat.size (forAux body E initSt (i + 1)).2.1.2 ≤ 4 * S * S := by
        rw [Nat.size_le]
        have hle : θ * iWEntry I ≤ 4 * S * S := by rw [hiWE]; exact hlPackS'
        exact lt_of_lt_of_le hPack_lt (Nat.pow_le_pow_right (by omega) hle)
      omega
    have hsz4 : Nat.size (forAux body E initSt (i + 1)).2.2 ≤ S + 1 :=
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hCnt_le.trans hcandS')).trans (Nat.le_succ _)
    exact ⟨⟨⟨hsz1, hsz2⟩, hsz3⟩, hsz4⟩

/-- Exact equality of `batchMeanP` with one batch mean in `layerUpdate`, plus size bound. -/
lemma batchMeanP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay : ℕ} (hk1 : 1 ≤ k_lay)
    (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ} (hE : EPackMatches A I k_lay e ePack)
    (layerSliceOff : ℕ)
    (hOff : layerSliceOff + paramGamma A.stateCount (blockLen A.stateCount A.alphabetSize k) *
      paramTrialBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length)
    (v : Fin A.stateCount) (emax : ℕ) (hemax : emax ≤ paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k))
    (j : Fin (paramNt A.stateCount (blockLen A.stateCount A.alphabetSize k))) :
    let n := A.stateCount
    let σ := A.alphabetSize
    let m := blockLen n σ k
    let ns := paramNs m
    let γ := paramGamma n m
    let TB := paramTrialBits n σ m
    let tLayer : Fin (γ * TB) → Bool := fun b => tape ⟨layerSliceOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerSliceOff) hOff⟩
    batchMeanP I p.1 ePack k_lay layerSliceOff v.1 emax j.1 =
      (2 ^ emax * ∑ r : Fin ns,
        (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) / ns ∧
    Nat.size (batchMeanP I p.1 ePack k_lay layerSliceOff v.1 emax j.1) ≤ 3 * Nat.size (iU I) + 2 := by
  intro n σ m ns γ TB tLayer
  let S := Nat.size (iU I)
  obtain ⟨_, _, hiNs, _, _, _, _, _, hiTB, _, _, _, _, _⟩ := validInst_params hV
  obtain ⟨_, _, _, _, _, hBS, hNsS, _, _, _, _, _, _, _, _, _, _, _, hcandS, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hOff' : layerSliceOff + γ * TB ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  have hmin_ns : min (iNs I) S = ns := by rw [hiNs, min_eq_left hNsS]
  have htrial_eq : ∀ r : Fin ns,
      (trialP I p.1 ePack k_lay (layerSliceOff + (j.1 * ns + r.1) * TB) v.1).2 =
      (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v := fun r => by
    have hidx_lt : j.1 * ns + r.1 < γ := batch_idx_lt j r
    have hOff_r : layerSliceOff + (j.1 * ns + r.1) * TB + TB ≤ tapePoly.eval (encodeInstance A k s).length := by
      have h1 : (j.1 * ns + r.1 + 1) * TB ≤ γ * TB := Nat.mul_le_mul_right TB hidx_lt
      have h2 : (j.1 * ns + r.1) * TB + TB = (j.1 * ns + r.1 + 1) * TB := by ring
      omega
    have heq := congrArg Prod.snd (trialP_eq hV hσ hk hs p hk1 hkm hE
      (layerSliceOff + (j.1 * ns + r.1) * TB) hOff_r v)
    dsimp only at heq
    rw [heq]
    exact congrArg (fun t => (concreteTrial A p m e k_lay t).2 v) (by
      funext b; simp only [sliceTape, tLayer]; exact congrArg tape (Fin.ext (by dsimp only; omega)))
  -- Bound each trial count ≤ n * σ * θ ≤ S (from `concreteTrialAux`)
  have hcnt_le_S : ∀ r : Fin ns,
      (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v ≤ S := by
    intro r
    have haux_le : ∀ (t : Fin TB → Bool) (step : ℕ), step < m →
        (concreteTrialAux A p m e k_lay t step).2.2.1.length < paramTheta n m →
        (concreteTrialAux A p m e k_lay t (step + 1)).2.2.2 v ≤ n * σ * paramTheta n m := by
      intro t step hsm hlen
      simp only [concreteTrialAux, hsm, ↓reduceDIte]
      unfold concreteLayerStep
      dsimp only
      split_ifs
      · exact Nat.zero_le _
      · calc _ ≤ (candList n σ (concreteTrialAux A p m e k_lay t step).2.2.1.length).length :=
              (List.length_filter_le _ _).trans (List.length_filter_le _ _)
          _ = n * σ * (concreteTrialAux A p m e k_lay t step).2.2.1.length := candList_length _ _ _
          _ ≤ n * σ * paramTheta n m := Nat.mul_le_mul_left _ (Nat.le_of_lt hlen)
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hlen_lt : ∀ (t : Fin TB → Bool) (step : ℕ),
        (concreteTrialAux A p m e k_lay t step).2.2.1.length < paramTheta n m := by
      intro t step
      induction step with
      | zero =>
        simp only [concreteTrialAux, List.length_singleton]
        exact paramTheta_gt_one (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2) (blockLen_pos n σ k hk)
      | succ step ih =>
        simp only [concreteTrialAux]
        split_ifs
        · unfold concreteLayerStep
          dsimp only
          split_ifs with h1 h2 h3
          · simp; exact lt_trans Nat.zero_lt_one (paramTheta_gt_one (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2) (blockLen_pos n σ k hk))
          · simp; exact lt_trans Nat.zero_lt_one (paramTheta_gt_one (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2) (blockLen_pos n σ k hk))
          · simp; exact lt_trans Nat.zero_lt_one (paramTheta_gt_one (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2) (blockLen_pos n σ k hk))
          · simp only [List.length_map]; change _ < paramTheta A.stateCount m; omega
        · exact ih
    have hk_m : k_lay - 1 < m := by have : k_lay ≤ m := hkm; omega
    have hres := haux_le (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩) (k_lay - 1) hk_m
      (hlen_lt _ (k_lay - 1))
    rw [show k_lay - 1 + 1 = k_lay by omega] at hres
    exact hres.trans hcandS
  have hsum_le : (∑ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) ≤ S * S := by
    calc _ ≤ ∑ _r : Fin ns, S := Finset.sum_le_sum fun r _ => hcnt_le_S r
      _ = ns * S := by simp
      _ ≤ S * S := Nat.mul_le_mul_right S hNsS
  have hsum_sz : Nat.size (∑ r : Fin ns,
      (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) ≤ 2 * S + 1 := by
    have h1 : S * S < 2 ^ (2 * S) := by
      have hS_lt : S < 2 ^ S := Nat.lt_two_pow_self
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hS_lt hS_lt
    have h2 : Nat.size (S * S) ≤ 2 * S := Nat.size_le.mpr h1
    exact (Nat.size_le_size hsum_le).trans (by omega)
  have hval_eq : batchMeanP I p.1 ePack k_lay layerSliceOff v.1 emax j.1 =
      (2 ^ emax * ∑ r : Fin ns,
        (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) / ns := by
    unfold batchMeanP
    have hsum_eq : sumP (E := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))
        (fun e' => min (iNs e'.1.1.1) (Nat.size (iU e'.1.1.1)))
        (fun e' => 2 * Nat.size (iU e'.1.1.1) + 1)
        (fun q => (trialP q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
          (q.1.2.1.1 + (q.1.2.2 * iNs q.1.1.1.1 + q.2) * iTrialBits q.1.1.1.1) q.1.2.1.2).2)
        (((I, p.1), (ePack, k_lay)), ((layerSliceOff, v.1), j.1)) =
        ∑ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v := by
      rw [sumP_eq]
      · dsimp only
        have hoff_eq : ∀ x : ℕ, layerSliceOff + (j.1 * iNs I + x) * iTrialBits I =
            layerSliceOff + (j.1 * ns + x) * TB := fun x => by rw [hiNs, hiTB]
        refine Fintype.sum_equiv (finCongr hmin_ns) _ _ fun r => ?_
        rw [hoff_eq r.1]; exact htrial_eq ⟨r.1, hmin_ns ▸ r.2⟩
      · dsimp only
        have hoff_eq : ∀ x : ℕ, layerSliceOff + (j.1 * iNs I + x) * iTrialBits I =
            layerSliceOff + (j.1 * ns + x) * TB := fun x => by rw [hiNs, hiTB]
        have hsum_rw : (∑ r : Fin (min (iNs I) S),
            (trialP I p.1 ePack k_lay (layerSliceOff + (j.1 * iNs I + r.1) * iTrialBits I) v.1).2) =
            ∑ r : Fin ns, (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v := by
          refine Fintype.sum_equiv (finCongr hmin_ns) _ _ fun r => ?_
          rw [hoff_eq r.1]; exact htrial_eq ⟨r.1, hmin_ns ▸ r.2⟩
        rw [hsum_rw]; exact hsum_sz
    rw [hsum_eq, hiNs, min_eq_left (hemax.trans hBS),
        pow2Cube_eq (iU I) emax (le_eight_cube hS1 (hemax.trans hBS))]
  refine ⟨hval_eq, ?_⟩
  rw [hval_eq, Nat.size_le]
  have h1 : (2 ^ emax * ∑ r : Fin ns,
      (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 v) / ns ≤
      2 ^ emax * (S * S) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hsum_le)
  have h2 : 2 ^ emax * (S * S) < 2 ^ (3 * S + 2) := by
    have hpow_em : 2 ^ emax ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (hemax.trans hBS)
    have hSS : S * S < 2 ^ (2 * S + 2) := by
      have hS_lt : S < 2 ^ S := Nat.lt_two_pow_self
      have hSS1 : S * S < 2 ^ (2 * S) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hS_lt hS_lt
      exact lt_of_lt_of_le hSS1 (Nat.pow_le_pow_right (by omega) (by omega))
    calc 2 ^ emax * (S * S) ≤ 2 ^ S * (S * S) := Nat.mul_le_mul_right _ hpow_em
      _ < 2 ^ S * 2 ^ (2 * S + 2) := Nat.mul_lt_mul_of_pos_left hSS (by positivity)
      _ = 2 ^ (3 * S + 2) := by rw [← pow_add]; congr 1; omega
  exact lt_of_le_of_lt h1 h2

/-- Exact equality of `layerUpdateP` with `layerUpdate`! -/
lemma layerUpdateP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p : Fin A.stateCount) {k_lay : ℕ} (hk1 : 1 ≤ k_lay)
    (hkm : k_lay ≤ blockLen A.stateCount A.alphabetSize k)
    {e : ℕ → Fin A.stateCount → ℕ} {ePack : ℕ}
    (hE : EPackMatches A I k_lay e ePack)
    (hEcap : ∀ ℓ v, e ℓ v ≤ paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k))
    (layerSliceOff : ℕ)
    (hOff : layerSliceOff + paramGamma A.stateCount (blockLen A.stateCount A.alphabetSize k) *
      paramTrialBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length) :
    let m := blockLen A.stateCount A.alphabetSize k
    let γ := paramGamma A.stateCount m
    let TB := paramTrialBits A.stateCount A.alphabetSize m
    let tLayer : Fin (γ * TB) → Bool := fun b => tape ⟨layerSliceOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 layerSliceOff) hOff⟩
    let resP := layerUpdateP I p.1 ePack k_lay layerSliceOff
    let resC := layerUpdate A p m e k_lay tLayer
    resP.1 = resC.1 ∧ EPackMatches A I (k_lay + 1) resC.2 resP.2 := by
  intro m γ TB tLayer resP resC
  let n := A.stateCount
  let σ := A.alphabetSize
  let B := paramB σ m
  let ns := paramNs m
  let ht := paramHt n m
  let nt := paramNt n m
  let S := Nat.size (iU I)
  obtain ⟨_, hiB, hiNs, hiHt, _, hiγ, _, _, hiTB, _, _, _, _, hiWE⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, hBS, _, hHtS, _, hγS, _, _, _, _, _, _, _, _, _, _, hePackS, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hkm' : k_lay ≤ m := hkm
  have hmS' : m ≤ S := hmS
  have hOff' : layerSliceOff + γ * TB ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  have hePackS' : (m + 1) * n * (Nat.size B + 1) ≤ 8 * S * S * S := hePackS
  -- Part 1: `anyAb` matches `(layerUpdate ...).1`!
  have hab_eq : (layerUpdateP I p.1 ePack k_lay layerSliceOff).1 = (layerUpdate A p m e k_lay tLayer).1 := by
    unfold layerUpdateP layerUpdate
    dsimp only
    rw [existsP_eq]
    have hmin_γ : min (iGamma I) S = γ := by rw [hiγ, min_eq_left hγS]
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr⟩
      have hrγ : r.1 < γ := hmin_γ ▸ r.2
      have hOff_r : layerSliceOff + r.1 * TB + TB ≤ tapePoly.eval (encodeInstance A k s).length := by
        have h1 : (r.1 + 1) * TB ≤ γ * TB := Nat.mul_le_mul_right TB hrγ
        have h2 : r.1 * TB + TB = (r.1 + 1) * TB := by ring
        omega
      have htr := congrArg Prod.fst (trialP_eq hV hσ hk hs p hk1 hkm hE (layerSliceOff + r.1 * TB) hOff_r ⟨0, hn1⟩)
      dsimp only at htr
      rw [hiTB, htr] at hr
      refine ⟨⟨r.1, hrγ⟩, ?_⟩
      have hsl : sliceTape γ TB tLayer ⟨r.1, hrγ⟩ =
          fun b : Fin TB => tape ⟨layerSliceOff + r.1 * TB + b.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 (layerSliceOff + r.1 * TB)) hOff_r⟩ := by
        funext b; simp only [sliceTape, tLayer]; exact congrArg tape (Fin.ext (by dsimp only; omega))
      rw [hsl]; exact hr
    · rintro ⟨r, hr⟩
      have hOff_r : layerSliceOff + r.1 * TB + TB ≤ tapePoly.eval (encodeInstance A k s).length := by
        have h1 : (r.1 + 1) * TB ≤ γ * TB := Nat.mul_le_mul_right TB r.2
        have h2 : r.1 * TB + TB = (r.1 + 1) * TB := by ring
        omega
      have htr := congrArg Prod.fst (trialP_eq hV hσ hk hs p hk1 hkm hE (layerSliceOff + r.1 * TB) hOff_r ⟨0, hn1⟩)
      dsimp only at htr
      refine ⟨⟨r.1, hmin_γ.symm ▸ r.2⟩, ?_⟩
      rw [hiTB, htr]
      have hsl : sliceTape γ TB tLayer r =
          fun b : Fin TB => tape ⟨layerSliceOff + r.1 * TB + b.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 (layerSliceOff + r.1 * TB)) hOff_r⟩ := by
        funext b; simp only [sliceTape, tLayer]; exact congrArg tape (Fin.ext (by dsimp only; omega))
      rw [← hsl]; exact hr
  -- Part 2: `ePack'` satisfies `EPackMatches A I (k_lay + 1) (layerUpdate ...).2 ePack'`!
  have hrm_eq : reachMaskP I p.1 k_lay = reachMask A p k_lay :=
    reachMaskP_eq hV hnS hσS p k_lay (hkm.trans hmS)
  have hclN : clampN I = n := by unfold clampN; rw [hV.n_eq, min_eq_left hnS]
  have hmin_ht : min (iHt I) S = ht := by rw [hiHt, min_eq_left hHtS]
  let Ef := ((Inst × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  let Em := ((Inst × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)
  let envF : Ef := (((I, p.1), (ePack, k_lay)), (layerSliceOff, reachMask A p k_lay))
  let bodyF : Ef × ℕ × ℕ → ℕ := fun q =>
    let I' := q.1.1.1.1
    let p' := q.1.1.1.2
    let eOld := q.1.1.2.1
    let kl := q.1.1.2.2
    let lOff := q.1.2.1
    let rm := q.1.2.2
    let v := q.2.1
    let eCur := q.2.2
    if rm.testBit v then
      let emax := predMaxExpP I' p' eOld (kl - 1) v
      let M := finMedianP (E := Em)
        (fun e' => min (iHt e'.1.1.1) (Nat.size (iU e'.1.1.1)))
        (fun e' => 3 * Nat.size (iU e'.1.1.1) + 2)
        (fun z => batchMeanP z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2
          z.1.2.1.1 z.1.2.1.2 z.1.2.2 z.2)
        (((I', p'), (eOld, kl)), ((lOff, v), emax))
      let ev := min (iB I') (max emax (Nat.size M))
      setE I' eCur kl v ev
    else eCur
  have hfor : ∀ v ≤ n,
      let eCur := forAux bodyF envF ePack v
      eCur < 2 ^ ((k_lay * n + v) * iWE I) ∧
      (∀ ℓ < k_lay, ∀ u : Fin n, getE I eCur ℓ u.1 = e ℓ u) ∧
      (∀ u : Fin n, u.1 < v → getE I eCur k_lay u.1 = (layerUpdate A p m e k_lay tLayer).2 k_lay u) := by
    intro v
    induction v with
    | zero =>
      intro _
      refine ⟨by simpa [forAux] using hE.1, fun ℓ hℓ u => hE.2 ℓ hℓ u, fun u hu => by omega⟩
    | succ v ih =>
      intro hv
      have hv_lt : v < n := hv
      obtain ⟨hCur_lt, hPrev, hCurr⟩ := ih (Nat.le_of_lt hv_lt)
      set eCur := forAux bodyF envF ePack v
      set vf : Fin n := ⟨v, hv_lt⟩
      rw [forAux]
      dsimp only [bodyF, envF]
      by_cases hrmv : (reachMask A p k_lay).testBit v = true
      · rw [if_pos hrmv]
        have hemax_eq : predMaxExpP I p.1 ePack (k_lay - 1) v = predMaxExpComp A p e (k_lay - 1) vf :=
          predMaxExpP_eq hV hnS hσS hE p (k_lay - 1) (by omega) (by change k_lay - 1 ≤ S; omega) vf
        have hemax_le : predMaxExpComp A p e (k_lay - 1) vf ≤ B :=
          predMaxExpComp_le_cap A p (hEcap (k_lay - 1)) vf
        have hM_eq : finMedianP (E := Em)
            (fun e' => min (iHt e'.1.1.1) (Nat.size (iU e'.1.1.1)))
            (fun e' => 3 * Nat.size (iU e'.1.1.1) + 2)
            (fun z => batchMeanP z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2
              z.1.2.1.1 z.1.2.1.2 z.1.2.2 z.2)
            (((I, p.1), (ePack, k_lay)), ((layerSliceOff, v), predMaxExpComp A p e (k_lay - 1) vf)) =
            finMedian (fun j : Fin nt =>
              (2 ^ predMaxExpComp A p e (k_lay - 1) vf * ∑ r : Fin ns,
                (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 vf) / ns) := by
          rw [finMedianP_eq_finMedian]
          · dsimp only
            exact finMedian_congr hmin_ht fun j _ hj2 =>
              (batchMeanP_eq hV hσ hk hs p hk1 hkm hE layerSliceOff hOff vf _ hemax_le ⟨j, hj2⟩).1
          · intro j hj
            have hj_nt : j < nt := by change j < 2 * ht + 1; rw [← hmin_ht]; exact hj
            exact (batchMeanP_eq hV hσ hk hs p hk1 hkm hE layerSliceOff hOff vf _ hemax_le ⟨j, hj_nt⟩).2
        rw [hemax_eq, hM_eq, hiB]
        set ev := min B (max (predMaxExpComp A p e (k_lay - 1) vf)
          (Nat.size (finMedian (fun j : Fin nt =>
            (2 ^ predMaxExpComp A p e (k_lay - 1) vf * ∑ r : Fin ns,
              (concreteTrial A p m e k_lay (sliceTape γ TB tLayer ⟨j.1 * ns + r.1, batch_idx_lt j r⟩)).2 vf) / ns))))
        have hev_lt : ev < 2 ^ iWE I := by
          rw [hiWE, pow_succ]
          have h1 : ev ≤ B := Nat.min_le_left _ _
          have h2 : B < 2 ^ Nat.size (paramB A.alphabetSize (blockLen A.stateCount A.alphabetSize k)) :=
            Nat.lt_size_self B
          omega
        have hsh_le : (k_lay * n + v) * iWE I ≤ 8 * S * S * S := by
          have h1 : k_lay * n + v ≤ (m + 1) * n := by
            have : k_lay * n + n = (k_lay + 1) * n := by ring
            have : (k_lay + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
            omega
          calc (k_lay * n + v) * iWE I ≤ (m + 1) * n * iWE I := Nat.mul_le_mul_right _ h1
            _ ≤ 8 * S * S * S := by rw [hiWE]; exact hePackS'
        have hset_eq : setE I eCur k_lay v ev = eCur + ev * 2 ^ ((k_lay * n + v) * iWE I) := by
          unfold setE; rw [hV.n_eq, shiftLeftCube_eq (iU I) ev _ hsh_le]
        obtain ⟨hnew_lt, hnew_last, hnew_prev⟩ := getSlot_append hCur_lt hev_lt
        refine ⟨by rw [hset_eq]; exact hnew_lt, ?_, ?_⟩
        · intro ℓ hℓ u
          have hlt_slot : ℓ * n + u.1 < k_lay * n + v := by
            have : (ℓ + 1) * n ≤ k_lay * n := Nat.mul_le_mul_right n hℓ
            have : ℓ * n + n = (ℓ + 1) * n := by ring
            have := u.2; omega
          have hp := hPrev ℓ hℓ u
          unfold getE at hp ⊢
          rw [hset_eq, hV.n_eq, hnew_prev _ hlt_slot]
          rw [hV.n_eq] at hp; exact hp
        · intro u hu
          by_cases huv : u.1 < v
          · have hlt_slot : k_lay * n + u.1 < k_lay * n + v := by omega
            have hc := hCurr u huv
            unfold getE at hc ⊢
            rw [hset_eq, hV.n_eq, hnew_prev _ hlt_slot]
            rw [hV.n_eq] at hc; exact hc
          · have hequ : u = vf := Fin.ext (by change u.1 = v; omega)
            subst hequ
            unfold getE; rw [hset_eq, hV.n_eq, hnew_last]
            simp only [layerUpdate, ↓reduceIte, show (reachMask A p k_lay).testBit vf.1 = true from hrmv]; rfl
      · rw [if_neg hrmv]
        have hrmf : (reachMask A p k_lay).testBit v = false := Bool.eq_false_iff.mpr hrmv
        refine ⟨lt_of_lt_of_le hCur_lt (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_right _ (Nat.le_succ _))), hPrev, ?_⟩
        intro u hu
        by_cases huv : u.1 < v
        · exact hCurr u huv
        · have hequ : u = vf := Fin.ext (by change u.1 = v; omega)
          subst hequ
          have hzero : getE I eCur k_lay v = 0 := by
            unfold getE getSlot
            rw [hV.n_eq, Nat.div_eq_of_lt hCur_lt, Nat.zero_mod]
          rw [hzero]
          simp only [layerUpdate, ↓reduceIte, show (reachMask A p k_lay).testBit vf.1 = false from hrmf,
            Bool.false_eq_true]
  refine ⟨hab_eq, ?_⟩
  dsimp only [resP, resC]
  unfold layerUpdateP
  dsimp only
  rw [hrm_eq]
  unfold forNatCapped
  rw [forCappedAux_eq_forAux]
  · dsimp only
    obtain ⟨hlt, hPrev, hCurr⟩ := hfor n le_rfl
    have hmul : k_lay * n + n = (k_lay + 1) * n := by ring
    rw [hclN]
    refine ⟨by rw [← hmul]; exact hlt, ?_⟩
    intro ℓ hℓ u
    by_cases hlt' : ℓ < k_lay
    · rw [hPrev ℓ hlt' u]
      simp [layerUpdate, show ℓ ≠ k_lay by omega]
    · have heqℓ : ℓ = k_lay := by omega
      subst heqℓ
      exact hCurr u u.2
  · intro i hi
    have hi_le : i + 1 ≤ n := by rw [← hclN]; exact hi
    obtain ⟨hlt, _, _⟩ := hfor (i + 1) hi_le
    have h1 : (k_lay * n + (i + 1)) * iWE I ≤ 8 * S * S * S := by
      have h2 : k_lay * n + (i + 1) ≤ (m + 1) * n := by
        have : k_lay * n + n = (k_lay + 1) * n := by ring
        have : (k_lay + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      calc _ ≤ (m + 1) * n * iWE I := Nat.mul_le_mul_right _ h2
        _ ≤ 8 * S * S * S := by rw [hiWE]; exact hePackS'
    have hsz : Nat.size (forAux bodyF envF ePack (i + 1)) ≤ 8 * S * S * S :=
      Nat.size_le.mpr (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h1))
    exact decide_eq_true (hsz.trans (Nat.le_succ _))

/-- Exact equality of `coreRunP` with `coreRun`, plus size bound `≤ S + 2`. -/
lemma coreRunP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p q_tgt : Fin A.stateCount) (coreOff : ℕ)
    (hOff : coreOff + paramCoreBits A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) ≤
      tapePoly.eval (encodeInstance A k s).length) :
    let m := blockLen A.stateCount A.alphabetSize k
    let Rc := paramCoreBits A.stateCount A.alphabetSize m
    let tCore : Fin Rc → Bool := fun b => tape ⟨coreOff + b.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 coreOff) hOff⟩
    coreRunP I p.1 q_tgt.1 coreOff = coreRun A p q_tgt m tCore ∧
    Nat.size (coreRun A p q_tgt m tCore) ≤ Nat.size (iU I) + 2 := by
  intro m Rc tCore
  let n := A.stateCount
  let σ := A.alphabetSize
  let B := paramB σ m
  let γ := paramGamma n m
  let TB := paramTrialBits n σ m
  let S := Nat.size (iU I)
  obtain ⟨hiM, _, _, _, _, hiγ, _, _, hiTB, _, _, _, _, hiWE⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, hBS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hePackS, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hB_S : paramB A.alphabetSize m ≤ S := hBS
  have hOff' : coreOff + m * (γ * TB) ≤ tapePoly.eval (encodeInstance A k s).length := hOff
  have hePackS' : (m + 1) * n * (Nat.size B + 1) ≤ 8 * S * S * S := hePackS
  have hsize_cr : Nat.size (coreRun A p q_tgt m tCore) ≤ S + 2 := by
    dsimp only [coreRun]
    split_ifs
    · simp
    · simp
    · have hle : (coreRunAux A p m tCore m).2 m q_tgt + 1 ≤ S + 1 := by
        have := coreRunAux_le_B A p m tCore m m q_tgt; omega
      have hlt : 2 ^ ((coreRunAux A p m tCore m).2 m q_tgt + 1) < 2 ^ (S + 2) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.size_le.mpr hlt
  refine ⟨?_, hsize_cr⟩
  have hrm_eq : reachMaskP I p.1 (iM I) = reachMask A p m := by
    rw [hiM]; exact reachMaskP_eq hV hnS hσS p m hmS
  have hclM : clampM I = m := by unfold clampM; rw [hiM, min_eq_left hmS]
  unfold coreRunP coreRun
  rw [hrm_eq]
  by_cases hrm : (reachMask A p m).testBit q_tgt.1 = false
  · simp [hrm]
  · have hrmt : (reachMask A p m).testBit q_tgt.1 = true := Bool.eq_true_of_not_eq_false hrm
    simp only [hrmt, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    let E := (Inst × ℕ) × (ℕ × ℕ)
    let env : E := ((I, p.1), (q_tgt.1, coreOff))
    let body : E × ℕ × (Bool × ℕ) → Bool × ℕ := fun q =>
      let I' := q.1.1.1
      let p' := q.1.1.2
      let cOff := q.1.2.2
      let k' := q.2.1
      let ab := q.2.2.1
      let ePack := q.2.2.2
      if ab then (true, ePack)
      else layerUpdateP I' p' ePack (k' + 1) (cOff + k' * (iGamma I' * iTrialBits I'))
    have hfor : ∀ step ≤ m,
        let stP := forAux body env (false, 0) step
        let stC := coreRunAux A p m tCore step
        stP.1 = stC.1 ∧
        stP.2 < 2 ^ ((m + 1) * n * iWE I) ∧
        (stC.1 = false → EPackMatches A I (step + 1) stC.2 stP.2) := by
      intro step
      induction step with
      | zero =>
        intro _
        refine ⟨rfl, by simp [forAux], fun _ => ⟨by simp [forAux], ?_⟩⟩
        intro ℓ hℓ u
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        simp [forAux, coreRunAux, getE, getSlot]
      | succ step ih =>
        intro hstep
        have hstep_lt : step < m := hstep
        obtain ⟨hAb, hPack_lt, hMatch⟩ := ih (Nat.le_of_lt hstep_lt)
        rw [forAux]
        simp only [body, env, coreRunAux, hstep_lt, ↓reduceDIte]
        set stP := forAux body env (false, 0) step
        set stC := coreRunAux A p m tCore step
        rw [hAb]
        by_cases hab : stC.1 = true
        · simp only [hab, ↓reduceIte]
          exact ⟨trivial, hPack_lt, fun hbad => by simp [hab] at hbad⟩
        · have habf : stC.1 = false := Bool.eq_false_iff.mpr hab
          simp only [habf, Bool.false_eq_true, ↓reduceIte, hiγ, hiTB]
          have hOff_step : coreOff + step * (γ * TB) + γ * TB ≤ tapePoly.eval (encodeInstance A k s).length := by
            have h1 : (step + 1) * (γ * TB) ≤ m * (γ * TB) := Nat.mul_le_mul_right _ hstep_lt
            have h2 : step * (γ * TB) + γ * TB = (step + 1) * (γ * TB) := by ring
            omega
          obtain ⟨hAb', hEM'⟩ := layerUpdateP_eq hV hσ hk hs p (by omega : 1 ≤ step + 1) hstep
            (hMatch habf) (coreRunAux_le_B A p m tCore step) (coreOff + step * (γ * TB)) hOff_step
          have hslice : sliceTape m (γ * TB) tCore ⟨step, hstep_lt⟩ =
              fun b : Fin (γ * TB) => tape ⟨coreOff + step * (γ * TB) + b.1,
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 _) hOff_step⟩ := by
            funext b; simp only [sliceTape, tCore]; exact congrArg tape (Fin.ext (by dsimp only; omega))
          rw [hslice]
          have hlt' : (layerUpdateP I p.1 stP.2 (step + 1) (coreOff + step * (γ * TB))).2 <
              2 ^ ((m + 1) * n * iWE I) := by
            have h1 : (step + 2) * n * iWE I ≤ (m + 1) * n * iWE I :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (by omega))
            exact lt_of_lt_of_le hEM'.1 (Nat.pow_le_pow_right (by omega) h1)
          exact ⟨hAb', hlt', fun _ => hEM'⟩
    rw [hclM, forCappedAux_eq_forAux]
    · obtain ⟨hAb, _, hMatch⟩ := hfor m le_rfl
      rw [hAb]
      by_cases hab : (coreRunAux A p m tCore m).1 = true
      · simp only [hab, ↓reduceIte]
      · have habf : (coreRunAux A p m tCore m).1 = false := Bool.eq_false_iff.mpr hab
        simp only [habf, Bool.false_eq_true, ↓reduceIte]
        have hget : getE I (forAux body env (false, 0) m).2 (iM I) q_tgt.1 =
            (coreRunAux A p m tCore m).2 m q_tgt := by
          rw [hiM]; exact (hMatch habf).2 m (Nat.lt_succ_self m) q_tgt
        have hle_S1 : (coreRunAux A p m tCore m).2 m q_tgt + 1 ≤ S + 1 := by
          have := coreRunAux_le_B A p m tCore m m q_tgt; omega
        have hle_cube : (coreRunAux A p m tCore m).2 m q_tgt + 1 ≤ 8 * S * S * S := by
          have h1 : S + 1 ≤ 2 * S := by omega
          have h2 : S ≤ S * S := Nat.le_mul_of_pos_right S hS1
          have h3 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) hS1
          have h4 : 8 * S * S * S = 8 * (S * S * S) := by ring
          omega
        rw [hget, min_eq_left hle_S1, pow2Cube_eq (iU I) _ hle_cube]
    · intro i hi
      obtain ⟨_, hPack_lt, _⟩ := hfor (i + 1) hi
      simp only [decide_eq_true_eq]
      have hsz : Nat.size (forAux body env (false, 0) (i + 1)).2 ≤ 8 * S * S * S :=
        Nat.size_le.mpr (lt_of_lt_of_le hPack_lt (Nat.pow_le_pow_right (by omega) (by rw [hiWE]; exact hePackS')))
      exact hsz.trans (Nat.le_succ _)

/-- Exact equality of `outerMedianP` with `outerMedian`, plus size bound `≤ S + 2`. -/
lemma outerMedianP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (p q_tgt : Fin A.stateCount) :
    let m := blockLen A.stateCount A.alphabetSize k
    let R := paramTotalBits A.stateCount A.alphabetSize m s
    let hR : R ≤ tapePoly.eval (encodeInstance A k s).length := paramTotalBits_le_tapePoly A k s
    let tPair : Fin R → Bool := fun i => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩
    outerMedianP I p.1 q_tgt.1 = outerMedian A p q_tgt m s tPair ∧
    Nat.size (outerMedian A p q_tgt m s tPair) ≤ Nat.size (iU I) + 2 := by
  intro m R hR tPair
  let n := A.stateCount
  let σ := A.alphabetSize
  let Rc := paramCoreBits n σ m
  let hout := paramHout n s
  let T := paramTouter n s
  let S := Nat.size (iU I)
  obtain ⟨_, _, _, _, _, _, _, _, _, hiRc, hiHout, _, _, _⟩ := validInst_params hV
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hHoutS, _, _, _, _, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hmin_h : min (iHout I) S = hout := by rw [hiHout, min_eq_left hHoutS]
  have hitem : ∀ i : Fin (2 * hout + 1),
      coreRunP I p.1 q_tgt.1 (i.1 * Rc) = coreRun A p q_tgt m (sliceTape T Rc tPair i) ∧
      Nat.size (coreRun A p q_tgt m (sliceTape T Rc tPair i)) ≤ S + 2 := fun i => by
    have hOff_i : i.1 * Rc + Rc ≤ tapePoly.eval (encodeInstance A k s).length := by
      have h1 : (i.1 + 1) * Rc ≤ T * Rc := Nat.mul_le_mul_right Rc i.2
      have h2 : i.1 * Rc + Rc = (i.1 + 1) * Rc := by ring
      have h3 : T * Rc ≤ tapePoly.eval (encodeInstance A k s).length := hR
      omega
    obtain ⟨heq, hsz⟩ := coreRunP_eq hV hσ hk hs p q_tgt (i.1 * Rc) hOff_i
    have hsl : sliceTape T Rc tPair i = fun b : Fin Rc => tape ⟨i.1 * Rc + b.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.2 _) hOff_i⟩ := by
      funext b; simp only [sliceTape, tPair]
    rw [hsl]
    exact ⟨heq, hsz⟩
  have hmed_eq : outerMedianP I p.1 q_tgt.1 = outerMedian A p q_tgt m s tPair := by
    unfold outerMedianP outerMedian
    rw [finMedianP_eq_finMedian]
    · dsimp only
      exact finMedian_congr hmin_h fun i _ hi2 => by rw [hiRc]; exact (hitem ⟨i, hi2⟩).1
    · intro i hi
      have hiT : i < 2 * hout + 1 := by rw [← hmin_h]; exact hi
      rw [hiRc, (hitem ⟨i, hiT⟩).1]
      exact (hitem ⟨i, hiT⟩).2
  refine ⟨hmed_eq, ?_⟩
  unfold outerMedian
  exact finMedian_size_le fun idx => (hitem idx).2

/-- Exact equality of `allPairsEstP` with `allPairsEst`! -/
lemma allPairsEstP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    let m := blockLen A.stateCount A.alphabetSize k
    let R := paramTotalBits A.stateCount A.alphabetSize m s
    let hR : R ≤ tapePoly.eval (encodeInstance A k s).length := paramTotalBits_le_tapePoly A k s
    let tPair : Fin R → Bool := fun i => tape ⟨i.1, Nat.lt_of_lt_of_le i.2 hR⟩
    allPairsEstP I = allPairsEst A m s tPair := by
  intro m R hR tPair
  let n := A.stateCount
  let S := Nat.size (iU I)
  obtain ⟨hnS, hσS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnnS, _, _, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hmin_nn : min (iN I * iN I) S = n * n := by rw [hV.n_eq, min_eq_left hnnS]
  let f : Fin A.stateCount × Fin A.stateCount → ℕ := fun z => outerMedian A z.1 z.2 m s tPair
  have hom : ∀ (p q : Fin A.stateCount), outerMedianP I p.1 q.1 = f (p, q) :=
    fun p q => (outerMedianP_eq hV hσ hk hs p q).1
  have hom_sz : ∀ (p q : Fin A.stateCount), Nat.size (f (p, q)) ≤ S + 2 :=
    fun p q => (outerMedianP_eq hV hσ hk hs p q).2
  unfold allPairsEstP
  rw [supP_eq (hcap := by
    intro pq hpq
    dsimp only
    have hpq' : pq < n * n := by rw [← hmin_nn]; exact hpq
    have hn1 : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpq'
    let p : Fin A.stateCount := ⟨pq / n, Nat.div_lt_of_lt_mul (by omega)⟩
    let q : Fin A.stateCount := ⟨pq % n, Nat.mod_lt _ hn1⟩
    rw [hV.n_eq]
    split_ifs
    · change Nat.size (outerMedianP I p.1 q.1) ≤ S + 2
      rw [hom p q]; exact hom_sz p q
    · simp)]
  dsimp only
  rw [fin_sup_congr_eq hmin_nn (fun pq =>
    if isActiveP I (pq / iN I) && (allReachMaskP I (pq % iN I)).testBit (pq / iN I)
    then outerMedianP I (pq / iN I) (pq % iN I) else 0)]
  unfold allPairsEst
  change _ = (Finset.univ.filter fun z : Fin A.stateCount × Fin A.stateCount =>
    isActiveBool A z.1 = true ∧ (allReachMask A z.2).testBit z.1.1 = true).sup f
  by_cases hn0 : A.stateCount = 0
  · have : IsEmpty (Fin A.stateCount) := by rw [hn0]; infer_instance
    have hn0' : A.stateCount * A.stateCount = 0 := by rw [hn0, mul_zero]
    have : IsEmpty (Fin (A.stateCount * A.stateCount)) := by rw [hn0']; infer_instance
    simp
  · have hn1 : 0 < A.stateCount := Nat.pos_of_ne_zero hn0
    apply le_antisymm
    · refine Finset.sup_le fun pq _ => ?_
      let p : Fin A.stateCount := ⟨pq.1 / A.stateCount, Nat.div_lt_of_lt_mul pq.2⟩
      let q : Fin A.stateCount := ⟨pq.1 % A.stateCount, Nat.mod_lt _ hn1⟩
      rw [hV.n_eq]
      change (if isActiveP I p.1 && (allReachMaskP I q.1).testBit p.1 then outerMedianP I p.1 q.1 else 0) ≤ _
      rw [isActiveP_eq hV hnS hσS p, allReachMaskP_eq hV hnS hσS q, hom p q]
      split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond
        exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hcond⟩)
      · exact Nat.zero_le _
    · refine Finset.sup_le fun ⟨p, q⟩ hmem => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
      have hpq_lt : p.1 * A.stateCount + q.1 < A.stateCount * A.stateCount := by
        have hp' : p.1 + 1 ≤ A.stateCount := p.2
        have hq' : q.1 < A.stateCount := q.2
        have hm : (p.1 + 1) * A.stateCount ≤ A.stateCount * A.stateCount := Nat.mul_le_mul_right _ hp'
        have hr : p.1 * A.stateCount + A.stateCount = (p.1 + 1) * A.stateCount := by ring
        omega
      let pq : Fin (A.stateCount * A.stateCount) := ⟨p.1 * A.stateCount + q.1, hpq_lt⟩
      have hdiv : pq.1 / A.stateCount = p.1 := by
        dsimp [pq]; rw [Nat.mul_comm, Nat.mul_add_div hn1, Nat.div_eq_of_lt q.2, add_zero]
      have hmod : pq.1 % A.stateCount = q.1 := by
        dsimp [pq]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
      have hle := Finset.le_sup (f := fun pq' : Fin (A.stateCount * A.stateCount) =>
        if isActiveP I (pq'.1 / iN I) && (allReachMaskP I (pq'.1 % iN I)).testBit (pq'.1 / iN I)
        then outerMedianP I (pq'.1 / iN I) (pq'.1 % iN I) else 0) (Finset.mem_univ pq)
      have hval_pq : (if isActiveP I (pq.1 / iN I) && (allReachMaskP I (pq.1 % iN I)).testBit (pq.1 / iN I)
          then outerMedianP I (pq.1 / iN I) (pq.1 % iN I) else 0) = f (p, q) := by
        rw [hV.n_eq, hdiv, hmod, isActiveP_eq hV hnS hσS p, allReachMaskP_eq hV hnS hσS q,
            hom p q, h1, h2]
        simp
      exact hval_pq ▸ hle

/-- Exact equality of `dyadicRootP` with `dyadicRoot`! -/
lemma dyadicRootP_eq {A : InputNFA} {k s : ℕ}
    {tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool} {I : Inst}
    (hV : ValidInst A k s tape I) (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s) (E : ℕ) :
    dyadicRootP I E = dyadicRoot A.stateCount A.alphabetSize (blockLen A.stateCount A.alphabetSize k) E := by
  let n := A.stateCount
  let σ := A.alphabetSize
  let m := blockLen n σ k
  let e := dyadicExp m
  let hi := dyadicRootBound n σ m
  let T := n * E * 2 ^ (e * m)
  let S := Nat.size (iU I)
  obtain ⟨hiM, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validInst_params hV
  obtain ⟨_, hσS, _, _, hmS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdeS, _, _, hhiS⟩ :=
    validInst_bounds hV hσ hk hs
  have hS1 : 1 ≤ S := by change 1 ≤ Nat.size (iU I); rw [hV.u_eq, bitsPack_size]; omega
  have hszσ_S : Nat.size σ ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hσS
  have hpowσ : pow2Cube (iU I) (min (Nat.size σ) S) = 2 ^ Nat.size σ := by
    rw [min_eq_left hszσ_S, pow2Cube_eq (iU I) _ (le_eight_cube hS1 hszσ_S)]
  have hpowe : pow2Cube (iU I) (min e S) = 2 ^ e := by
    rw [min_eq_left hdeS, pow2Cube_eq (iU I) _ (le_eight_cube hS1 hdeS)]
  have hhiS' : Nat.size hi + 1 ≤ 8 * S := hhiS
  have hem_le : e * m ≤ 8 * S * S * S := by
    have h1 : e * m ≤ S * S := Nat.mul_le_mul hdeS hmS
    have h2 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) hS1
    have h3 : 8 * S * S * S = 8 * (S * S * S) := by ring
    omega
  have hpowem : pow2Cube (iU I) (min (e * m) (8 * S * S * S)) = 2 ^ (e * m) := by
    rw [min_eq_left hem_le, pow2Cube_eq (iU I) _ hem_le]
  let body : ((Inst × ℕ) × (ℕ × ℕ)) × ℕ × (ℕ × ℕ) → ℕ × ℕ := fun q =>
    let I' := q.1.1.1
    let T' := q.1.1.2
    let m' := q.1.2.1
    let lo := q.2.2.1
    let hi' := q.2.2.2
    if decide (lo < hi') then
      let mid := (lo + hi') / 2
      if decide (T' ≤ powU (iU I') mid m') then (lo, mid) else (mid + 1, hi')
    else (lo, hi')
  have hfor : ∀ step,
      let res := forAux body ((I, T), (m, hi)) (0, hi) step
      res = (bsearchStep m T)^[step] (0, hi) ∧ res.1 ≤ hi ∧ res.2 ≤ hi := by
    intro step
    induction step with
    | zero => exact ⟨rfl, Nat.zero_le _, le_rfl⟩
    | succ step ih =>
      obtain ⟨heq, h1, h2⟩ := ih
      rw [forAux, Function.iterate_succ_apply', ← heq]
      set cur := forAux body ((I, T), (m, hi)) (0, hi) step
      dsimp only [body, bsearchStep]
      by_cases hlt : cur.1 < cur.2
      · simp only [decide_eq_true hlt, ↓reduceIte, hlt]
        set mid := (cur.1 + cur.2) / 2
        have hmid_le : mid ≤ hi := by omega
        have hmid_sz : m * Nat.size mid ≤ 8 * S * S := by
          have hs1 : Nat.size mid ≤ Nat.size hi := Nat.size_le_size hmid_le
          have hs2 : Nat.size hi ≤ 8 * S := by omega
          calc m * Nat.size mid ≤ S * (8 * S) := Nat.mul_le_mul hmS (hs1.trans hs2)
            _ = 8 * S * S := by ring
        rw [powU_eq (iU I) mid m hmS hmid_sz]
        by_cases hT : T ≤ mid ^ m
        · simp only [hT, ↓reduceIte]; exact ⟨rfl, h1, hmid_le⟩
        · simp only [hT, ↓reduceIte]
          have hmid1_le : mid + 1 ≤ hi := by dsimp only [mid]; omega
          exact ⟨rfl, hmid1_le, h2⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨rfl, h1, h2⟩
  unfold dyadicRootP dyadicRoot
  simp only [hV.n_eq, hV.sig_eq, hiM]
  change (forCappedAux body _ (0, 0) ((I, n * E * pow2Cube (iU I) (min (e * m) (8 * S * S * S))),
    (m, 8 * n * pow2Cube (iU I) (min (Nat.size σ) S) * pow2Cube (iU I) (min e S)))
    (0, 8 * n * pow2Cube (iU I) (min (Nat.size σ) S) * pow2Cube (iU I) (min e S))
    (min (Nat.size (8 * n * pow2Cube (iU I) (min (Nat.size σ) S) * pow2Cube (iU I) (min e S)) + 1) (8 * S))).1 = _
  rw [hpowσ, hpowe, hpowem]
  change (forCappedAux body _ (0, 0) ((I, T), (m, hi)) (0, hi) (min (Nat.size hi + 1) (8 * S))).1 = _
  rw [min_eq_left hhiS, forCappedAux_eq_forAux]
  · exact congrArg Prod.fst (hfor (Nat.size hi + 1)).1
  · intro i _
    obtain ⟨_, h1, h2⟩ := hfor (i + 1)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(Nat.size_le_size h1).trans (by omega), (Nat.size_le_size h2).trans (by omega)⟩

/-- **Exact Equivalence Theorem**: `packedRun` produces the EXACT same output as `concreteRun`
on every valid encoded instance + random tape! -/
theorem packedRun_eq_concreteRun (A : InputNFA) (k s : ℕ)
    (hσ : 0 < A.alphabetSize) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (tape : Fin (tapePoly.eval (encodeInstance A k s).length) → Bool) :
    packedRun (encodeInstance A k s ++ List.ofFn tape) = concreteRun A k s tape := by
  set I := parseInst (encodeInstance A k s ++ List.ofFn tape)
  have hV : ValidInst A k s tape I := parseInst_valid A k s tape
  obtain ⟨hiM, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validInst_params hV
  obtain ⟨hnS, hσS, _, _, hmS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdeS, _, _, _⟩ :=
    validInst_bounds hV hσ hk hs
  have hact : hasActiveBlockP I = hasActiveBlock A (blockLen A.stateCount A.alphabetSize k) :=
    hasActiveBlockP_eq hV hσ hk hs
  unfold packedRun concreteRun
  dsimp only
  rw [hact]
  cases h : hasActiveBlock A (blockLen A.stateCount A.alphabetSize k)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    have hE_eq := allPairsEstP_eq hV hσ hk hs
    dsimp only at hE_eq
    rw [hiM, hE_eq, dyadicRootP_eq hV hσ hk hs,
        encodeDyadicP_eq (iU I) (dyadicExp _) _ (by omega)]

end ExactEquivalence

end OMA.S_mo_199797.PolyCompile

/-- **Master Solution Theorem for `mo-199797`**! -/
theorem OMA.solution : type_of% @OMA.S_mo_199797.main := by
  refine ⟨OMA.S_mo_199797.PolyCompile.packedRun, OMA.S_mo_199797.NFAConcrete.tapePoly,
    OMA.S_mo_199797.PolyCompile.packedRun_polyTime, ?_⟩
  intro A k s ha hk hs
  have hcard : OMA.S_mo_199797.successfulTapes OMA.S_mo_199797.PolyCompile.packedRun A k s
      (OMA.S_mo_199797.NFAConcrete.tapePoly.eval (OMA.S_mo_199797.encodeInstance A k s).length) =
      (Finset.univ.filter fun tape : Fin (OMA.S_mo_199797.NFAConcrete.tapePoly.eval
          (OMA.S_mo_199797.encodeInstance A k s).length) → Bool =>
        |OMA.S_mo_199797.decodeOutput (OMA.S_mo_199797.NFAConcrete.concreteRun A k s tape) -
          OMA.S_mo_199797.growthRate A| ≤ OMA.S_mo_199797.growthRate A / (k : ℝ)).card := by
    unfold OMA.S_mo_199797.successfulTapes
    exact congrArg Finset.card (by
      ext tape
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        OMA.S_mo_199797.PolyCompile.packedRun_eq_concreteRun A k s ha hk hs tape])
  dsimp only
  rw [hcard]
  exact OMA.S_mo_199797.NFAConcrete.concreteRun_correct A k s ha hk hs
