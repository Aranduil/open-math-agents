import OMAReductions.R_prg_from_hsg_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_prg_from_hsg_R1_H2

open OMA.S_prg_from_hsg
open Turing StateTransition Function Finset

section BasicHelpers

local instance instKDec (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instKFin (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instΛFin (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instσFin (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instΓk₀Fin (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evalsToInTime_single {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m : ℕ} (h1 : f a = some b) (h2 : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) :=
  EvalsToInTime.trans f 1 m a b c (evalsToInTime_single h1) h2

private def evalsToInTime_trans' {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ : ℕ} (h1 : EvalsToInTime f a (some b) m₁) (h2 : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsToInTime_mono (EvalsToInTime.trans f m₁ m₂ a b c h1 h2) (by omega)

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

private def totalStkLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k : tm.K, (S k).length

private lemma totalStkLen_update_cons (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (x : tm.Γ k) :
    totalStkLen tm (update S k (x :: S k)) = totalStkLen tm S + 1 := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (x :: S k) j).length) =
      update (fun j => (S j).length) k ((S k).length + 1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  omega

private lemma totalStkLen_update_tail (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    totalStkLen tm (update S k (S k).tail) ≤ totalStkLen tm S := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (S k).tail j).length) =
      update (fun j => (S j).length) k (S k).tail.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have htail : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

private lemma totalStkLen_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    totalStkLen tm (TM2.stepAux q v S).stk ≤ totalStkLen tm S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    rw [totalStkLen_update_cons] at h1
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail tm S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih2 v S
      omega
    · simp only [Bool.cond_true]
      have h := ih1 v S
      omega
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

private def maxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => pushCount (tm.m l))

private lemma iter_bind_none {α : Type*} (f : α → Option α) :
    ∀ k, (flip bind f)^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact iter_bind_none f k

private lemma totalStkLen_iter (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') :
    totalStkLen tm c'.stk ≤ totalStkLen tm c.stk + maxPush tm * t := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep, iter_bind_none] at h
      cases h
    | some lbl =>
      have hstep : flip bind tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (tm.m lbl) v S) := rfl
      rw [hstep] at h
      have hrec := ih (TM2.stepAux (tm.m lbl) v S) h
      have h1 := totalStkLen_stepAux tm (tm.m lbl) v S
      have h2 : pushCount (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (Finset.mem_univ lbl)
      have hmul : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
      dsimp only
      omega

private lemma totalStkLen_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    totalStkLen tm (initList tm s).stk = s.length := by
  unfold totalStkLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

private lemma totalStkLen_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    totalStkLen tm (haltList tm s).stk = s.length := by
  unfold totalStkLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

private lemma outLen_le {g : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id g) (a : List Bool) :
    (g a).length ≤ a.length + maxPush M.tm * M.time.eval a.length := by
  have h := M.outputsFun a
  have hiter := totalStkLen_iter M.tm h.steps
    (initList M.tm (a.map M.inputAlphabet.symm))
    (haltList M.tm ((g a).map M.outputAlphabet.symm)) h.evals_in_steps
  rw [totalStkLen_initList, totalStkLen_haltList, List.length_map, List.length_map] at hiter
  have hle : maxPush M.tm * h.steps ≤ maxPush M.tm * M.time.eval a.length :=
    Nat.mul_le_mul_left _ h.steps_le_m
  omega

private lemma initList_stk_eq_update (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k
  unfold initList
  by_cases h : k = tm.k₀
  · subst h; simp [Function.update]
  · simp [Function.update, h]

private lemma haltList_stk_eq_update (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = update (fun _ => []) tm.k₁ s := by
  funext k
  unfold haltList
  by_cases h : k = tm.k₁
  · subst h; simp [Function.update]
  · simp [Function.update, h]

private lemma update_empty_self {K : Type*} [DecidableEq K] {Γ : K → Type*} (k : K) :
    update (fun j : K => ([] : List (Γ j))) k [] = fun _ => [] := by
  funext j
  by_cases h : j = k
  · subst h; simp [Function.update]
  · simp [Function.update, h]

end BasicHelpers

section TwoSubTM

local instance instKDec2 (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instKFin2 (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instΛFin2 (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instσFin2 (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instΓk₀Fin2 (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

variable {HK HΛ Hσ : Type} [DecidableEq HK] [Fintype HK] [Fintype HΛ] [Fintype Hσ]
variable {g₁ g₂ : List Bool → List Bool}

private abbrev TwoK (HK : Type) (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂) :=
  HK ⊕ M₁.tm.K ⊕ M₂.tm.K

private abbrev twoΓ (HK : Type) (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂) :
    TwoK HK M₁ M₂ → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl k) => M₁.tm.Γ k
  | Sum.inr (Sum.inr k) => M₂.tm.Γ k

private abbrev TwoΛ (HΛ : Type) (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂) :=
  HΛ ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ

private abbrev Twoσ (Hσ : Type) (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂) :=
  Hσ × M₁.tm.σ × M₂.tm.σ

private def mkTwoStk {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k : TwoK HK M₁ M₂, List (twoΓ HK M₁ M₂ k)
  | Sum.inl k => SH k
  | Sum.inr (Sum.inl k) => S₁ k
  | Sum.inr (Sum.inr k) => S₂ k

private lemma mkTwoStk_updateH {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    [d : DecidableEq (TwoK HK M₁ M₂)]
    (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : HK) (val : List Bool) :
    @update (TwoK HK M₁ M₂) (fun j => List (twoΓ HK M₁ M₂ j)) d
        (mkTwoStk SH S₁ S₂) (Sum.inl k) val =
      mkTwoStk (update SH k val) S₁ S₂ := by
  funext j
  rcases j with jH | (j1 | j2)
  · by_cases h : jH = k
    · subst h; simp [Function.update, mkTwoStk]
    · simp [Function.update, mkTwoStk, h]
  · simp [Function.update, mkTwoStk]
  · simp [Function.update, mkTwoStk]

private lemma mkTwoStk_update1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    [d : DecidableEq (TwoK HK M₁ M₂)]
    (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₁.tm.K) (val : List (M₁.tm.Γ k)) :
    @update (TwoK HK M₁ M₂) (fun j => List (twoΓ HK M₁ M₂ j)) d
        (mkTwoStk SH S₁ S₂) (Sum.inr (Sum.inl k)) val =
      mkTwoStk SH (update S₁ k val) S₂ := by
  funext j
  rcases j with jH | (j1 | j2)
  · simp [Function.update, mkTwoStk]
  · by_cases h : j1 = k
    · subst h; simp [Function.update, mkTwoStk]
    · simp [Function.update, mkTwoStk, h]
  · simp [Function.update, mkTwoStk]

private lemma mkTwoStk_update2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    [d : DecidableEq (TwoK HK M₁ M₂)]
    (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₂.tm.K) (val : List (M₂.tm.Γ k)) :
    @update (TwoK HK M₁ M₂) (fun j => List (twoΓ HK M₁ M₂ j)) d
        (mkTwoStk SH S₁ S₂) (Sum.inr (Sum.inr k)) val =
      mkTwoStk SH S₁ (update S₂ k val) := by
  funext j
  rcases j with jH | (j1 | j2)
  · simp [Function.update, mkTwoStk]
  · simp [Function.update, mkTwoStk]
  · by_cases h : j2 = k
    · subst h; simp [Function.update, mkTwoStk]
    · simp [Function.update, mkTwoStk, h]

private def liftStmt1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (ret₁ : HΛ) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ →
      TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun s => f s.2.1) (liftStmt1 ret₁ q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt1 ret₁ q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt1 ret₁ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt1 ret₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt1 ret₁ q₁) (liftStmt1 ret₁ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .goto (fun _ => Sum.inl ret₁)

private def liftStmt2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (ret₂ : HΛ) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ →
      TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun s => f s.2.2) (liftStmt2 ret₂ q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun s o => (s.1, s.2.1, f s.2.2 o)) (liftStmt2 ret₂ q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun s o => (s.1, s.2.1, f s.2.2 o)) (liftStmt2 ret₂ q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (liftStmt2 ret₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (liftStmt2 ret₂ q₁) (liftStmt2 ret₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.2)))
  | .halt => .goto (fun _ => Sum.inl ret₂)

private def twoSubTM {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂)) : FinTM2 where
  K := TwoK HK M₁ M₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl inK
  k₁ := Sum.inl outK
  Γ := twoΓ HK M₁ M₂
  Λ := TwoΛ HΛ M₁ M₂
  main := Sum.inl hMain
  ΛFin := inferInstance
  σ := Twoσ Hσ M₁ M₂
  initialState := (hInit, M₁.tm.initialState, M₂.tm.initialState)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := fun l =>
    match l with
    | Sum.inl lh => hProg lh
    | Sum.inr (Sum.inl l1) => liftStmt1 ret₁ (M₁.tm.m l1)
    | Sum.inr (Sum.inr l2) => liftStmt2 ret₂ (M₂.tm.m l2)

private lemma twoSubTM_finite_Γ {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (hFin₁ : ∀ k, Finite (M₁.tm.Γ k)) (hFin₂ : ∀ k, Finite (M₂.tm.Γ k))
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂)) :
    ∀ k, Finite ((twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).Γ k) := by
  intro k
  rcases k with _ | (k1 | k2)
  · exact inferInstanceAs (Finite Bool)
  · exact hFin₁ k1
  · exact hFin₂ k2

private lemma initList_twoSubTM {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (x : List Bool) :
    initList (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg) x =
      ⟨some (Sum.inl hMain), (hInit, M₁.tm.initialState, M₂.tm.initialState),
        mkTwoStk (update (fun _ => []) inK x) (fun _ => []) (fun _ => [])⟩ := by
  unfold initList twoSubTM
  congr 1
  funext k
  rcases k with jH | (j1 | j2)
  · by_cases h : jH = inK
    · subst h; simp [Function.update, mkTwoStk]
    · simp [Function.update, mkTwoStk, h]
  · simp [mkTwoStk]
  · simp [mkTwoStk]

private lemma haltList_twoSubTM {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (y : List Bool) :
    haltList (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg) y =
      ⟨none, (hInit, M₁.tm.initialState, M₂.tm.initialState),
        mkTwoStk (update (fun _ => []) outK y) (fun _ => []) (fun _ => [])⟩ := by
  unfold haltList twoSubTM
  congr 1
  funext k
  rcases k with jH | (j1 | j2)
  · by_cases h : jH = outK
    · subst h; simp [Function.update, mkTwoStk]
    · simp [Function.update, mkTwoStk, h]
  · simp [mkTwoStk]
  · simp [mkTwoStk]

private def twoSubTM_outputs {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (x y : List Bool) (m : ℕ)
    (h : EvalsToInTime (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
      ⟨some (Sum.inl hMain), (hInit, M₁.tm.initialState, M₂.tm.initialState),
        mkTwoStk (update (fun _ => []) inK x) (fun _ => []) (fun _ => [])⟩
      (some (haltList (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg) y)) m) :
    TM2OutputsInTime (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg)
      (List.map (Equiv.refl Bool : (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).Γ
        (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).k₀ ≃ Bool).invFun (id x))
      (some (List.map (Equiv.refl Bool : (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).Γ
        (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).k₁ ≃ Bool).invFun (id y))) m := by
  have hx : List.map (Equiv.refl Bool).invFun x = x := List.map_id x
  have hy : List.map (Equiv.refl Bool).invFun y = y := List.map_id y
  have h' : EvalsToInTime (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
      (initList (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg) x)
      (some (haltList (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg) y)) m := by
    rw [initList_twoSubTM]
    exact h
  exact hx.symm ▸ hy.symm ▸ h'

private def embedCfg1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₂ : M₂.tm.σ) (SH : HK → List Bool) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (c : M₁.tm.Cfg) : (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).Cfg where
  l := match c.l with
       | some l1 => some (Sum.inr (Sum.inl l1))
       | none => some (Sum.inl ret₁)
  var := (hv, c.var, v₂)
  stk := mkTwoStk SH c.stk S₂

private def embedCfg2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₁ : M₁.tm.σ) (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k))
    (c : M₂.tm.Cfg) : (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).Cfg where
  l := match c.l with
       | some l2 => some (Sum.inr (Sum.inr l2))
       | none => some (Sum.inl ret₂)
  var := (hv, v₁, c.var)
  stk := mkTwoStk SH S₁ c.stk

private lemma stepAux_liftStmt1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₂ : M₂.tm.σ) (SH : HK → List Bool) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v₁ : M₁.tm.σ) (S₁ : ∀ k, List (M₁.tm.Γ k)) :
    TM2.stepAux (liftStmt1 (HK := HK) (HΛ := HΛ) (Hσ := Hσ) (M₂ := M₂) ret₁ q)
        (hv, v₁, v₂) (mkTwoStk SH S₁ S₂) =
      embedCfg1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂ (TM2.stepAux q v₁ S₁) := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mkTwoStk, mkTwoStk_update1]
    exact ih v₁ (update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mkTwoStk]
    exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mkTwoStk, mkTwoStk_update1]
    exact ih (f v₁ (S₁ k).head?) (update S₁ k (S₁ k).tail)
  | load f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v₁) S₁
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [liftStmt1, TM2.stepAux]
    cases f v₁
    · exact ih2 v₁ S₁
    · exact ih1 v₁ S₁
  | goto f => rfl
  | halt => rfl

private lemma stepAux_liftStmt2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₁ : M₁.tm.σ) (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k))
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v₂ : M₂.tm.σ) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    TM2.stepAux (liftStmt2 (HK := HK) (HΛ := HΛ) (Hσ := Hσ) (M₁ := M₁) ret₂ q)
        (hv, v₁, v₂) (mkTwoStk SH S₁ S₂) =
      embedCfg2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁ (TM2.stepAux q v₂ S₂) := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mkTwoStk, mkTwoStk_update2]
    exact ih v₂ (update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mkTwoStk]
    exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mkTwoStk, mkTwoStk_update2]
    exact ih (f v₂ (S₂ k).head?) (update S₂ k (S₂ k).tail)
  | load f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v₂) S₂
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [liftStmt2, TM2.stepAux]
    cases f v₂
    · exact ih2 v₂ S₂
    · exact ih1 v₂ S₂
  | goto f => rfl
  | halt => rfl

private lemma iter_embed1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₂ : M₂.tm.σ) (SH : HK → List Bool) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[t] (some c) = some c') :
    (flip bind (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step)^[t]
        (some (embedCfg1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂ c)) =
      some (embedCfg1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v₁, S₁⟩
    cases l with
    | none =>
      have h0 : flip bind M₁.tm.step (some ⟨none, v₁, S₁⟩) = none := rfl
      rw [h0, iter_bind_none] at h
      cases h
    | some l1 =>
      have h1 : flip bind M₁.tm.step (some ⟨some l1, v₁, S₁⟩) =
          some (TM2.stepAux (M₁.tm.m l1) v₁ S₁) := rfl
      rw [h1] at h
      have h2 : flip bind (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
          (some (embedCfg1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂ ⟨some l1, v₁, S₁⟩)) =
          some (embedCfg1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂
            (TM2.stepAux (M₁.tm.m l1) v₁ S₁)) := by
        change some (TM2.stepAux (liftStmt1 ret₁ (M₁.tm.m l1)) (hv, v₁, v₂) (mkTwoStk SH S₁ S₂)) = _
        rw [stepAux_liftStmt1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂]
        rfl
      rw [h2]
      exact ih _ h

private lemma iter_embed2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₁ : M₁.tm.σ) (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k))
    (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[t] (some c) = some c') :
    (flip bind (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step)^[t]
        (some (embedCfg2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁ c)) =
      some (embedCfg2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v₂, S₂⟩
    cases l with
    | none =>
      have h0 : flip bind M₂.tm.step (some ⟨none, v₂, S₂⟩) = none := rfl
      rw [h0, iter_bind_none] at h
      cases h
    | some l2 =>
      have h1 : flip bind M₂.tm.step (some ⟨some l2, v₂, S₂⟩) =
          some (TM2.stepAux (M₂.tm.m l2) v₂ S₂) := rfl
      rw [h1] at h
      have h2 : flip bind (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
          (some (embedCfg2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁ ⟨some l2, v₂, S₂⟩)) =
          some (embedCfg2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁
            (TM2.stepAux (M₂.tm.m l2) v₂ S₂)) := by
        change some (TM2.stepAux (liftStmt2 ret₂ (M₂.tm.m l2)) (hv, v₁, v₂) (mkTwoStk SH S₁ S₂)) = _
        rw [stepAux_liftStmt2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁]
        rfl
      rw [h2]
      exact ih _ h

private def runSub1 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₂ : M₂.tm.σ) (SH : HK → List Bool) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (arg : List Bool) :
    EvalsToInTime (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
      ⟨some (Sum.inr (Sum.inl M₁.tm.main)), (hv, M₁.tm.initialState, v₂),
        mkTwoStk SH (update (fun _ => []) M₁.tm.k₀ (arg.map M₁.inputAlphabet.symm)) S₂⟩
      (some ⟨some (Sum.inl ret₁), (hv, M₁.tm.initialState, v₂),
        mkTwoStk SH (update (fun _ => []) M₁.tm.k₁ ((g₁ arg).map M₁.outputAlphabet.symm)) S₂⟩)
      (M₁.time.eval arg.length) := by
  let h := M₁.outputsFun arg
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  have he := iter_embed1 inK outK hMain ret₁ ret₂ hInit hProg hv v₂ SH S₂ h.steps
    (initList M₁.tm (arg.map M₁.inputAlphabet.symm))
    (haltList M₁.tm ((g₁ arg).map M₁.outputAlphabet.symm)) h.evals_in_steps
  dsimp only [embedCfg1] at he
  rw [initList_stk_eq_update, haltList_stk_eq_update] at he
  exact he

private def runSub2 {M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₁}
    {M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) id g₂}
    (inK outK : HK) (hMain ret₁ ret₂ : HΛ) (hInit : Hσ)
    (hProg : HΛ → TM2.Stmt (twoΓ HK M₁ M₂) (TwoΛ HΛ M₁ M₂) (Twoσ Hσ M₁ M₂))
    (hv : Hσ) (v₁ : M₁.tm.σ) (SH : HK → List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k))
    (arg : List Bool) :
    EvalsToInTime (twoSubTM inK outK hMain ret₁ ret₂ hInit hProg).step
      ⟨some (Sum.inr (Sum.inr M₂.tm.main)), (hv, v₁, M₂.tm.initialState),
        mkTwoStk SH S₁ (update (fun _ => []) M₂.tm.k₀ (arg.map M₂.inputAlphabet.symm))⟩
      (some ⟨some (Sum.inl ret₂), (hv, v₁, M₂.tm.initialState),
        mkTwoStk SH S₁ (update (fun _ => []) M₂.tm.k₁ ((g₂ arg).map M₂.outputAlphabet.symm))⟩)
      (M₂.time.eval arg.length) := by
  let h := M₂.outputsFun arg
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  have he := iter_embed2 inK outK hMain ret₁ ret₂ hInit hProg hv v₁ SH S₁ h.steps
    (initList M₂.tm (arg.map M₂.inputAlphabet.symm))
    (haltList M₂.tm ((g₂ arg).map M₂.outputAlphabet.symm)) h.evals_in_steps
  dsimp only [embedCfg2] at he
  rw [initList_stk_eq_update, haltList_stk_eq_update] at he
  exact he

end TwoSubTM

section MathHelpers

private def hornerCap (n : ℕ) : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => hornerCap n bs (min (2 * acc + if b then 1 else 0) n)

private lemma hornerCap_le (n : ℕ) (bs : List Bool) (acc : ℕ) (hacc : acc ≤ n) :
    hornerCap n bs acc ≤ n := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons b bs ih => exact ih _ (Nat.min_le_right _ _)

private def hornerVal : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => hornerVal bs (2 * acc + if b then 1 else 0)

private lemma hornerVal_append (l₁ l₂ : List Bool) (acc : ℕ) :
    hornerVal (l₁ ++ l₂) acc = hornerVal l₂ (hornerVal l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih _

private lemma hornerVal_bits (m : ℕ) : hornerVal (Nat.bits m).reverse 0 = m := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, List.reverse_cons, hornerVal_append, ih]
    cases b <;> simp [hornerVal, Nat.bit]

private lemma hornerVal_ge (bs : List Bool) (a : ℕ) : a ≤ hornerVal bs a := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [hornerVal]
    exact le_trans (by cases b <;> omega) (ih _)

private lemma hornerCap_eq_hornerVal (n : ℕ) (bs : List Bool) (acc : ℕ)
    (h : hornerVal bs acc ≤ n) :
    hornerCap n bs acc = hornerVal bs acc := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [hornerCap, hornerVal] at h ⊢
    have hstep : 2 * acc + (if b then 1 else 0) ≤ hornerVal bs (2 * acc + if b then 1 else 0) :=
      hornerVal_ge bs _
    rw [Nat.min_eq_left (le_trans hstep h)]
    exact ih _ h

private lemma hornerCap_bits {s n : ℕ} (hsn : s ≤ n) :
    hornerCap n (Nat.bits s).reverse 0 = s := by
  rw [hornerCap_eq_hornerVal, hornerVal_bits]
  rwa [hornerVal_bits]

private lemma bits_eq_cons_div2 {m : ℕ} (hm : 0 < m) :
    Nat.bits m = Nat.bodd m :: Nat.bits (m / 2) := by
  have hbit : Nat.bit (Nat.bodd m) (m / 2) = m := by
    rw [← Nat.div2_val]
    exact Nat.bit_bodd_div2 m
  have hne : m / 2 = 0 → Nat.bodd m = true := by
    intro hd
    cases hb : Nat.bodd m
    · exfalso
      have h0 : m = 0 := by rw [← hbit, hd, hb]; rfl
      omega
    · rfl
  have h := Nat.bits_append_bit (m / 2) (Nat.bodd m) hne
  rwa [hbit] at h

private lemma bits_length_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m =>
      rw [bits_eq_cons_div2 (show 0 < m + 1 by omega), List.length_cons]
      have h1 := ih ((m + 1) / 2) (Nat.div_lt_self (by omega) (by omega))
      omega

private def RfFun (Sf : List Bool → List Bool) (x : List Bool) : List Bool :=
  let n := x.length
  let s := hornerCap n (Sf x).reverse 0
  if s = 0 then []
  else Nat.bits (((n - 1) / s) * s)

private def splitTruePrefix : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: xs => let p := splitTruePrefix xs; (p.1 + 1, p.2)
  | false :: xs => (0, xs)

private lemma splitTruePrefix_valid (n : ℕ) (u : List Bool) :
    splitTruePrefix (List.replicate n true ++ [false] ++ u) = (n, u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, splitTruePrefix]
    rw [ih]

private lemma splitTruePrefix_len (x : List Bool) :
    (splitTruePrefix x).1 + (splitTruePrefix x).2.length ≤ x.length := by
  induction x with
  | nil => simp [splitTruePrefix]
  | cons b xs ih =>
    cases b
    · simp [splitTruePrefix]
    · simp only [splitTruePrefix, List.length_cons]
      omega

private def xorPad : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, [] => (a ^^ false) :: xorPad as []
  | a :: as, b :: bs => (a ^^ b) :: xorPad as bs

private lemma xorPad_length (a b : List Bool) : (xorPad a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [xorPad, ih]
    | cons y ys => simp [xorPad, ih]

private lemma xorPad_ofFn {n : ℕ} (a b : Fin n → Bool) :
    xorPad (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => a i ^^ b i) := by
  induction n with
  | zero => simp [xorPad]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, xorPad]
    congr 1
    exact ih (fun i => a i.succ) (fun i => b i.succ)

private def xorLoopStep (Gf : List Bool → List Bool) (n s : ℕ) :
    List Bool → List Bool → List Bool
  | acc, u =>
    if _hs : s = 0 then acc
    else if _hu : s ≤ u.length then
      let y := Gf (List.replicate n true ++ [false] ++ u.take s)
      xorLoopStep Gf n s (xorPad acc y) (u.drop s)
    else acc
termination_by _ u => u.length
decreasing_by
  simp only [List.length_drop]
  omega

private lemma xorLoopStep_eq_fold {n s : ℕ} (hs : 1 ≤ s)
    (G : (Fin s → Bool) → Fin n → Bool) (Gf : List Bool → List Bool)
    (hG : ∀ z : Fin s → Bool, Gf (List.replicate n true ++ [false] ++ List.ofFn z) = List.ofFn (G z)) :
    ∀ (k : ℕ) (acc : Fin n → Bool) (u : Fin (k * s) → Bool),
      xorLoopStep Gf n s (List.ofFn acc) (List.ofFn u) =
        List.ofFn ((List.ofFn (fun j : Fin k => fun i : Fin s =>
          u (finProdFinEquiv (j, i)))).foldl (fun (a : Fin n → Bool) z i =>
          a i ^^ G z i) acc) := by
  intro k
  induction k with
  | zero =>
    intro acc u
    unfold xorLoopStep
    have hs0 : s ≠ 0 := by omega
    have hlen : (List.ofFn u).length = 0 := by simp
    simp [hs0, show ¬(s ≤ 0) by omega]
  | succ k ih =>
    intro acc u
    unfold xorLoopStep
    have hs0 : s ≠ 0 := by omega
    have hlen : s ≤ (List.ofFn u).length := by
      simp only [List.length_ofFn]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (k + 1) * s := Nat.mul_le_mul_right s (by omega)
    simp only [hs0, ↓reduceDIte, hlen]
    let z0 : Fin s → Bool := fun i => u (finProdFinEquiv (⟨0, Nat.succ_pos k⟩, i))
    let u' : Fin (k * s) → Bool := fun idx =>
      u ⟨s + idx.val, by
        have := idx.isLt
        have : s + k * s = (k + 1) * s := by ring
        omega⟩
    have htake : (List.ofFn u).take s = List.ofFn z0 := by
      apply List.ext_getElem
      · simp
        exact Nat.le_mul_of_pos_left s (Nat.succ_pos k)
      · intro i hi1 hi2
        simp [z0, finProdFinEquiv]
    have hdrop : (List.ofFn u).drop s = List.ofFn u' := by
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_ofFn]
        have : (k + 1) * s = s + k * s := by ring
        omega
      · intro i hi1 hi2
        simp [u']
    rw [htake, hdrop, hG z0, xorPad_ofFn]
    rw [ih (fun i => acc i ^^ G z0 i) u']
    rw [List.ofFn_succ, List.foldl_cons]
    congr 2
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn]
      funext i
      dsimp [u']
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      ring

private def FfFun (Sf Gf : List Bool → List Bool) (x : List Bool) : List Bool :=
  let p := splitTruePrefix x
  let n := p.1
  let u := p.2
  let s := hornerCap n (Sf (List.replicate n true)).reverse 0
  xorLoopStep Gf n s (List.replicate n false) u

end MathHelpers

section RMachine

local instance instKDecR (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instKFinR (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instΛFinR (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instσFinR (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instΓk₀FinR (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private abbrev RK := Fin 11
private abbrev rkIn : RK := 0
private abbrev rkTmp : RK := 1
private abbrev rkN1 : RK := 2
private abbrev rkN2 : RK := 3
private abbrev rkBRev : RK := 4
private abbrev rkS : RK := 5
private abbrev rkTmpS : RK := 6
private abbrev rkAns : RK := 7
private abbrev rkHalf : RK := 8
private abbrev rkBitsRev : RK := 9
private abbrev rkOut : RK := 10

private def mkRStk (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) (k : RK) : List Bool :=
  match k.val with
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => s4 | 5 => s5 | 6 => s6 | 7 => s7
  | 8 => s8 | 9 => s9 | _ => s10

private lemma mkRStk_0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkIn = s0 := rfl
private lemma mkRStk_1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkTmp = s1 := rfl
private lemma mkRStk_2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkN1 = s2 := rfl
private lemma mkRStk_3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkN2 = s3 := rfl
private lemma mkRStk_4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkBRev = s4 := rfl
private lemma mkRStk_5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkS = s5 := rfl
private lemma mkRStk_6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkTmpS = s6 := rfl
private lemma mkRStk_7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkAns = s7 := rfl
private lemma mkRStk_8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkHalf = s8 := rfl
private lemma mkRStk_9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkBitsRev = s9 := rfl
private lemma mkRStk_10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 rkOut = s10 := rfl

private lemma mkRStk_u0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkIn v = mkRStk v s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkTmp v = mkRStk s0 v s2 s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkN1 v = mkRStk s0 s1 v s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkN2 v = mkRStk s0 s1 s2 v s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkBRev v = mkRStk s0 s1 s2 s3 v s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkS v = mkRStk s0 s1 s2 s3 s4 v s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkTmpS v = mkRStk s0 s1 s2 s3 s4 s5 v s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkAns v = mkRStk s0 s1 s2 s3 s4 s5 s6 v s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkHalf v = mkRStk s0 s1 s2 s3 s4 s5 s6 s7 v s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkBitsRev v = mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 v s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkRStk_u10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) rkOut v = mkRStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 v := by
  funext j; fin_cases j <;> rfl

private lemma update_empty_rkIn (x : List Bool) :
    update (fun _ : RK => ([] : List Bool)) rkIn x = mkRStk x [] [] [] [] [] [] [] [] [] [] := by
  funext j; fin_cases j <;> rfl

private lemma update_empty_rkOut (y : List Bool) :
    update (fun _ : RK => ([] : List Bool)) rkOut y = mkRStk [] [] [] [] [] [] [] [] [] [] y := by
  funext j; fin_cases j <;> rfl

end RMachine

section RMachineFull

local instance instKDecRF (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instKFinRF (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instΛFinRF (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instσFinRF (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instΓk₀FinRF (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private abbrev RL := Fin 17
private abbrev rReadIn : RL := 0
private abbrev rLoadS : RL := 1
private abbrev rDrainS : RL := 2
private abbrev rHornerPop : RL := 3
private abbrev rHornerDbl : RL := 4
private abbrev rHornerBack : RL := 5
private abbrev rClearN1 : RL := 6
private abbrev rSubCheck : RL := 7
private abbrev rSubStep : RL := 8
private abbrev rSubOk : RL := 9
private abbrev rSubFail : RL := 10
private abbrev rClearS : RL := 11
private abbrev rClearN2 : RL := 12
private abbrev rBitsCheck : RL := 13
private abbrev rBitsDiv : RL := 14
private abbrev rBitsBack : RL := 15
private abbrev rRevOut : RL := 16

private abbrev Rσ := Bool × Option Bool

variable {Sf Gf : List Bool → List Bool}
variable (MS : TM2ComputableInPolyTime (id : List Bool → List Bool) id Sf)
variable (MG : TM2ComputableInPolyTime (id : List Bool → List Bool) id Gf)

private def rProg (l : RL) : TM2.Stmt (twoΓ RK MS MG) (TwoΛ RL MS MG) (Twoσ Rσ MS MG) :=
  match l.val with
  | 0 => -- rReadIn
    .pop (Sum.inl rkIn) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkTmp) (fun s => s.1.2.getD false)
          (.push (Sum.inl rkN1) (fun _ => true)
            (.push (Sum.inl rkN2) (fun _ => true)
              (.load (fun s => ((false, none), s.2))
                (.goto (fun _ => Sum.inl rReadIn))))))
        (.goto (fun _ => Sum.inl rLoadS)))
  | 1 => -- rLoadS
    .pop (Sum.inl rkTmp) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inr (Sum.inl MS.tm.k₀)) (fun s => MS.inputAlphabet.symm (s.1.2.getD false))
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rLoadS))))
        (.pop (Sum.inl rkN2) (fun s _ => ((false, none), s.2))
          (.goto (fun _ => Sum.inr (Sum.inl MS.tm.main)))))
  | 2 => -- rDrainS
    .pop (Sum.inr (Sum.inl MS.tm.k₁)) (fun s o => ((s.1.1, o.map MS.outputAlphabet), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkBRev) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rDrainS))))
        (.goto (fun _ => Sum.inl rHornerPop)))
  | 3 => -- rHornerPop
    .pop (Sum.inl rkBRev) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((s.1.2.getD false, none), s.2))
          (.goto (fun _ => Sum.inl rHornerDbl)))
        (.goto (fun _ => Sum.inl rClearN1)))
  | 4 => -- rHornerDbl
    .pop (Sum.inl rkS) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkTmp) (fun _ => true)
          (.pop (Sum.inl rkN1) (fun s o => ((s.1.1, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.push (Sum.inl rkTmp) (fun _ => true)
                (.load (fun s => ((s.1.1, none), s.2))
                  (.goto (fun _ => Sum.inl rHornerDbl))))
              (.load (fun s => ((s.1.1, none), s.2))
                (.goto (fun _ => Sum.inl rHornerDbl))))))
        (.branch (fun s => s.1.1)
          (.pop (Sum.inl rkN1) (fun s o => ((false, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.push (Sum.inl rkTmp) (fun _ => true)
                (.load (fun s => ((false, none), s.2))
                  (.goto (fun _ => Sum.inl rHornerBack))))
              (.load (fun s => ((false, none), s.2))
                (.goto (fun _ => Sum.inl rHornerBack)))))
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rHornerBack)))))
  | 5 => -- rHornerBack
    .pop (Sum.inl rkTmp) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkS) (fun _ => true)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rHornerBack))))
        (.goto (fun _ => Sum.inl rHornerPop)))
  | 6 => -- rClearN1
    .pop (Sum.inl rkN1) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rClearN1)))
        (.goto (fun _ => Sum.inl rSubCheck)))
  | 7 => -- rSubCheck
    .peek (Sum.inl rkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rSubStep)))
        (.goto (fun _ => Sum.inl rClearN2)))
  | 8 => -- rSubStep
    .pop (Sum.inl rkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkTmpS) (fun _ => true)
          (.pop (Sum.inl rkN2) (fun s o => ((false, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.load (fun s => ((false, none), s.2))
                (.goto (fun _ => Sum.inl rSubStep)))
              (.goto (fun _ => Sum.inl rSubFail)))))
        (.goto (fun _ => Sum.inl rSubOk)))
  | 9 => -- rSubOk
    .pop (Sum.inl rkTmpS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkS) (fun _ => true)
          (.push (Sum.inl rkAns) (fun _ => true)
            (.load (fun s => ((false, none), s.2))
              (.goto (fun _ => Sum.inl rSubOk)))))
        (.goto (fun _ => Sum.inl rSubStep)))
  | 10 => -- rSubFail
    .pop (Sum.inl rkTmpS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rSubFail)))
        (.goto (fun _ => Sum.inl rClearS)))
  | 11 => -- rClearS
    .pop (Sum.inl rkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rClearS)))
        (.goto (fun _ => Sum.inl rClearN2)))
  | 12 => -- rClearN2
    .pop (Sum.inl rkN2) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rClearN2)))
        (.goto (fun _ => Sum.inl rBitsCheck)))
  | 13 => -- rBitsCheck
    .peek (Sum.inl rkAns) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl rBitsDiv)))
        (.goto (fun _ => Sum.inl rRevOut)))
  | 14 => -- rBitsDiv
    .pop (Sum.inl rkAns) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.branch (fun s => s.1.1)
          (.push (Sum.inl rkHalf) (fun _ => true)
            (.load (fun s => ((false, none), s.2))
              (.goto (fun _ => Sum.inl rBitsDiv))))
          (.load (fun s => ((true, none), s.2))
            (.goto (fun _ => Sum.inl rBitsDiv))))
        (.push (Sum.inl rkBitsRev) (fun s => s.1.1)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rBitsBack)))))
  | 15 => -- rBitsBack
    .pop (Sum.inl rkHalf) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkAns) (fun _ => true)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rBitsBack))))
        (.goto (fun _ => Sum.inl rBitsCheck)))
  | _ => -- rRevOut
    .pop (Sum.inl rkBitsRev) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl rkOut) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl rRevOut))))
        .halt)

private abbrev rTM : FinTM2 :=
  twoSubTM (M₁ := MS) (M₂ := MG) rkIn rkOut rReadIn rDrainS rRevOut (false, none) (rProg MS MG)

private abbrev rInitSt : Twoσ Rσ MS MG := ((false, none), MS.tm.initialState, MG.tm.initialState)

private def rReadIn_evals (xs acc : List Bool) (c : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rReadIn), rInitSt MS MG,
        mkTwoStk (mkRStk xs acc (List.replicate c true) (List.replicate c true) [] [] [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rLoadS), rInitSt MS MG,
        mkTwoStk (mkRStk [] (xs.reverse ++ acc)
          (List.replicate (xs.length + c) true) (List.replicate (xs.length + c) true)
          [] [] [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (xs.length + 1) := by
  induction xs generalizing acc c with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rReadIn) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_0, mkRStk_u0]; rfl)
  | cons b xs ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rReadIn), rInitSt MS MG,
          mkTwoStk (mkRStk (b :: xs) acc (List.replicate c true) (List.replicate c true)
            [] [] [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rReadIn), rInitSt MS MG,
          mkTwoStk (mkRStk xs (b :: acc) (List.replicate (c + 1) true) (List.replicate (c + 1) true)
            [] [] [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rReadIn) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_0, mkRStk_1, mkRStk_2, mkRStk_3,
        mkRStk_u0, mkRStk_u1, mkRStk_u2, mkRStk_u3, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc) (c + 1))
    have heq1 : xs.reverse ++ (b :: acc) = (b :: xs).reverse ++ acc := by simp
    have heq2 : xs.length + (c + 1) = (b :: xs).length + c := by simp only [List.length_cons]; omega
    rw [heq1, heq2] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def rLoadS_evals (xs acc : List Bool) (n : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rLoadS), rInitSt MS MG,
        mkTwoStk (mkRStk [] xs (List.replicate n true) (List.replicate n true) [] [] [] [] [] [] [])
          (update (fun _ => []) MS.tm.k₀ (acc.map MS.inputAlphabet.symm)) (fun _ => [])⟩
      (some ⟨some (Sum.inr (Sum.inl MS.tm.main)), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true)
          [] [] [] [] [] [] [])
          (update (fun _ => []) MS.tm.k₀ ((xs.reverse ++ acc).map MS.inputAlphabet.symm))
          (fun _ => [])⟩)
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rLoadS) _ _) = _
      have htail : (List.replicate n true).tail = List.replicate (n - 1) true := by
        cases n <;> simp [List.replicate_succ]
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_1, mkRStk_3, mkRStk_u1, mkRStk_u3, htail]; rfl)
  | cons b xs ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rLoadS), rInitSt MS MG,
          mkTwoStk (mkRStk [] (b :: xs) (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] [] [])
            (update (fun _ => []) MS.tm.k₀ (acc.map MS.inputAlphabet.symm)) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rLoadS), rInitSt MS MG,
          mkTwoStk (mkRStk [] xs (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] [] [])
            (update (fun _ => []) MS.tm.k₀ ((b :: acc).map MS.inputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rLoadS) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update1,
        mkRStk_1, mkRStk_u1, Function.update_self, Function.update_idem]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : xs.reverse ++ (b :: acc) = (b :: xs).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def rDrainS_evals (ys acc : List Bool) (n : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rDrainS), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true)
          acc [] [] [] [] [] [])
          (update (fun _ => []) MS.tm.k₁ (ys.map MS.outputAlphabet.symm)) (fun _ => [])⟩
      (some ⟨some (Sum.inl rHornerPop), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true)
          (ys.reverse ++ acc) [] [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (ys.length + 1) := by
  induction ys generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rDrainS) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_update1]; rfl)
  | cons b ys ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rDrainS), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true)
            acc [] [] [] [] [] [])
            (update (fun _ => []) MS.tm.k₁ ((b :: ys).map MS.outputAlphabet.symm)) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rDrainS), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true)
            (b :: acc) [] [] [] [] [] [])
            (update (fun _ => []) MS.tm.k₁ (ys.map MS.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rDrainS) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update1,
        mkRStk_4, mkRStk_u4, Function.update_self, Function.update_idem]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : ys.reverse ++ (b :: acc) = (b :: ys).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def rHornerDbl_evals (bit : Bool) (bs : List Bool) (n2 a r t : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
        mkTwoStk (mkRStk [] (List.replicate t true) (List.replicate r true) (List.replicate n2 true)
          bs (List.replicate a true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rHornerBack), rInitSt MS MG,
        mkTwoStk (mkRStk [] (List.replicate (t + min (2 * a + if bit then 1 else 0) (a + r)) true)
          (List.replicate (r - (min (2 * a + if bit then 1 else 0) (a + r) - a)) true)
          (List.replicate n2 true) bs [] [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (a + 1) := by
  induction a generalizing r t with
  | zero =>
    cases bit with
    | false =>
      exact evalsToInTime_single (by
        change some (TM2.stepAux (rProg MS MG rHornerDbl) _ _) = _
        simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_5, mkRStk_u5]; rfl)
    | true =>
      cases r with
      | zero =>
        exact evalsToInTime_single (by
          change some (TM2.stepAux (rProg MS MG rHornerDbl) _ _) = _
          simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
            mkRStk_2, mkRStk_5, mkRStk_u2, mkRStk_u5]; rfl)
      | succ r =>
        exact evalsToInTime_single (by
          change some (TM2.stepAux (rProg MS MG rHornerDbl) _ _) = _
          have hmin : min (2 * 0 + 1) (0 + (r + 1)) = 1 := by omega
          simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
            mkRStk_1, mkRStk_2, mkRStk_5,
            mkRStk_u1, mkRStk_u2, mkRStk_u5, List.replicate_succ]; rfl)
  | succ a ih =>
    cases r with
    | zero =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] (List.replicate t true) [] (List.replicate n2 true)
              bs (List.replicate (a + 1) true) [] [] [] [] [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] (List.replicate (t + 1) true) [] (List.replicate n2 true)
              bs (List.replicate a true) [] [] [] [] [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rHornerDbl) _ _) = _
        simp [rProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_1, mkRStk_2, mkRStk_5,
          mkRStk_u1, mkRStk_u2, mkRStk_u5, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih 0 (t + 1))
      have heq1 : t + 1 + min (2 * a + if bit then 1 else 0) (a + 0) =
          t + min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + 0) := by cases bit <;> omega
      have heq2 : 0 - (min (2 * a + if bit then 1 else 0) (a + 0) - a) =
          0 - (min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + 0) - (a + 1)) := by omega
      rw [heq1, heq2] at h1
      exact h1
    | succ r =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] (List.replicate t true) (List.replicate (r + 1) true)
              (List.replicate n2 true) bs (List.replicate (a + 1) true) [] [] [] [] [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] (List.replicate (t + 2) true) (List.replicate r true)
              (List.replicate n2 true) bs (List.replicate a true) [] [] [] [] [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rHornerDbl) _ _) = _
        simp [rProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_1, mkRStk_2, mkRStk_5,
          mkRStk_u1, mkRStk_u2, mkRStk_u5, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih r (t + 2))
      have heq1 : t + 2 + min (2 * a + if bit then 1 else 0) (a + r) =
          t + min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + (r + 1)) := by cases bit <;> omega
      have heq2 : r - (min (2 * a + if bit then 1 else 0) (a + r) - a) =
          r + 1 - (min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + (r + 1)) - (a + 1)) := by
        cases bit <;> omega
      rw [heq1, heq2] at h1
      exact h1

private def rHornerBack_evals (bs : List Bool) (r n2 t a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rHornerBack), rInitSt MS MG,
        mkTwoStk (mkRStk [] (List.replicate t true) (List.replicate r true) (List.replicate n2 true)
          bs (List.replicate a true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rHornerPop), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate r true) (List.replicate n2 true)
          bs (List.replicate (t + a) true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t generalizing a with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rHornerBack) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_1, mkRStk_u1]; rfl)
  | succ t ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rHornerBack), rInitSt MS MG,
          mkTwoStk (mkRStk [] (List.replicate (t + 1) true) (List.replicate r true)
            (List.replicate n2 true) bs (List.replicate a true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rHornerBack), rInitSt MS MG,
          mkTwoStk (mkRStk [] (List.replicate t true) (List.replicate r true)
            (List.replicate n2 true) bs (List.replicate (a + 1) true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rHornerBack) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_1, mkRStk_5, mkRStk_u1, mkRStk_u5, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (a + 1))
    have heq : t + (a + 1) = (t + 1) + a := by omega
    rw [heq] at h1
    exact h1

private def rHorner_evals (n n2 : ℕ) (bs : List Bool) (a : ℕ) (ha : a ≤ n) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rHornerPop), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate (n - a) true) (List.replicate n2 true)
          bs (List.replicate a true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rClearN1), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate (n - hornerCap n bs a) true) (List.replicate n2 true)
          [] (List.replicate (hornerCap n bs a) true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (bs.length * (2 * n + 3) + 1) := by
  induction bs generalizing a with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rHornerPop) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_4, mkRStk_u4, hornerCap]; rfl)
  | cons bit bs ih =>
    have h1 : (rTM MS MG).step
        ⟨some (Sum.inl rHornerPop), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] (List.replicate (n - a) true) (List.replicate n2 true)
            (bit :: bs) (List.replicate a true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
          mkTwoStk (mkRStk [] [] (List.replicate (n - a) true) (List.replicate n2 true)
            bs (List.replicate a true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rHornerPop) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_4, mkRStk_u4]; rfl
    let a' := min (2 * a + if bit then 1 else 0) n
    have ha' : a' ≤ n := Nat.min_le_right _ _
    let h2 := rHornerDbl_evals MS MG bit bs n2 a (n - a) 0
    have heq_ar : a + (n - a) = n := by omega
    have heq_t : 0 + min (2 * a + if bit then 1 else 0) (a + (n - a)) = a' := by
      rw [heq_ar]; simp [a']
    have heq_r : n - a - (min (2 * a + if bit then 1 else 0) (a + (n - a)) - a) = n - a' := by
      rw [heq_ar]; dsimp [a']; cases bit <;> omega
    rw [heq_t, heq_r] at h2
    let h3 := rHornerBack_evals MS MG bs (n - a') n2 a' 0
    simp only [Nat.add_zero] at h3
    let h4 := ih a' ha'
    let htot := evalsToInTime_step h1 (evalsToInTime_trans' h2 (evalsToInTime_trans' h3 h4))
    refine evalsToInTime_mono htot ?_
    simp only [List.length_cons]
    have hmul : (bs.length + 1) * (2 * n + 3) = bs.length * (2 * n + 3) + (2 * n + 3) := by ring
    omega

private def rClearN1_evals (r n2 s : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rClearN1), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] (List.replicate r true) (List.replicate n2 true)
          [] (List.replicate s true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rSubCheck), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate n2 true)
          [] (List.replicate s true) [] [] [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (r + 1) := by
  induction r with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rClearN1) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_2, mkRStk_u2]; rfl)
  | succ r ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rClearN1), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] (List.replicate (r + 1) true) (List.replicate n2 true)
            [] (List.replicate s true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rClearN1), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] (List.replicate r true) (List.replicate n2 true)
            [] (List.replicate s true) [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rClearN1) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_2, mkRStk_u2, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def rClearN2_evals (n2 a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rClearN2), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate n2 true)
          [] [] [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rBitsCheck), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] []
          [] [] [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (n2 + 1) := by
  induction n2 with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rClearN2) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_3, mkRStk_u3]; rfl)
  | succ n2 ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rClearN2), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] (List.replicate (n2 + 1) true)
            [] [] [] (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rClearN2), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] (List.replicate n2 true)
            [] [] [] (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rClearN2) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_3, mkRStk_u3, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def rClearS_evals (s a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rClearS), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rClearN2), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (s + 1) := by
  induction s with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rClearS) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_5, mkRStk_u5]; rfl)
  | succ s ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rClearS), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] (List.replicate (s + 1) true) [] (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rClearS), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) [] (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rClearS) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_5, mkRStk_u5, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def rSubFail_evals (t s a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rSubFail), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) (List.replicate t true)
          (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rClearS), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rSubFail) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_6, mkRStk_u6]; rfl)
  | succ t ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rSubFail), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) (List.replicate (t + 1) true)
            (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rSubFail), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] (List.replicate s true) (List.replicate t true)
            (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rSubFail) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_6, mkRStk_u6, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def rSubOk_evals (n2 s t a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rSubOk), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate n2 true) [] (List.replicate s true)
          (List.replicate t true) (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rSubStep), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate n2 true) [] (List.replicate (t + s) true)
          [] (List.replicate (t + a) true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t generalizing s a with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rSubOk) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_6, mkRStk_u6]; rfl)
  | succ t ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rSubOk), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] (List.replicate n2 true) [] (List.replicate s true)
            (List.replicate (t + 1) true) (List.replicate a true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rSubOk), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] (List.replicate n2 true) [] (List.replicate (s + 1) true)
            (List.replicate t true) (List.replicate (a + 1) true) [] [] [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rSubOk) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_5, mkRStk_6, mkRStk_7,
        mkRStk_u5, mkRStk_u6, mkRStk_u7, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (s + 1) (a + 1))
    have heq1 : t + (s + 1) = (t + 1) + s := by omega
    have heq2 : t + (a + 1) = (t + 1) + a := by omega
    rw [heq1, heq2] at h1
    exact h1

private def rSubStep_ok (m s t a : ℕ) (hsm : s ≤ m) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rSubStep), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate m true) [] (List.replicate s true)
          (List.replicate t true) (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rSubOk), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate (m - s) true) [] []
          (List.replicate (s + t) true) (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (s + 1) := by
  induction s generalizing m t with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rSubStep) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_5, mkRStk_u5]; rfl)
  | succ s ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rSubStep), rInitSt MS MG,
            mkTwoStk (mkRStk [] [] [] (List.replicate (m' + 1) true) [] (List.replicate (s + 1) true)
              (List.replicate t true) (List.replicate a true) [] [] [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rSubStep), rInitSt MS MG,
            mkTwoStk (mkRStk [] [] [] (List.replicate m' true) [] (List.replicate s true)
              (List.replicate (t + 1) true) (List.replicate a true) [] [] [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rSubStep) _ _) = _
        simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_3, mkRStk_5, mkRStk_6,
          mkRStk_u3, mkRStk_u5, mkRStk_u6, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih m' (t + 1) (by omega))
      have heq1 : m' - s = m' + 1 - (s + 1) := by omega
      have heq2 : s + (t + 1) = (s + 1) + t := by omega
      rw [heq1, heq2] at h1
      exact h1

private def rSubStep_fail (m s t a : ℕ) (hms : m < s) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rSubStep), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate m true) [] (List.replicate s true)
          (List.replicate t true) (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rSubFail), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] (List.replicate (s - m - 1) true)
          (List.replicate (m + 1 + t) true) (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (m + 1) := by
  induction m generalizing s t with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      exact evalsToInTime_single (by
        change some (TM2.stepAux (rProg MS MG rSubStep) _ _) = _
        have heq : 0 + 1 + t = t + 1 := by omega
        simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_3, mkRStk_5, mkRStk_6,
          mkRStk_u3, mkRStk_u5, mkRStk_u6, List.replicate_succ, heq]; rfl)
  | succ m ih =>
    cases s with
    | zero => omega
    | succ s' =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rSubStep), rInitSt MS MG,
            mkTwoStk (mkRStk [] [] [] (List.replicate (m + 1) true) [] (List.replicate (s' + 1) true)
              (List.replicate t true) (List.replicate a true) [] [] [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rSubStep), rInitSt MS MG,
            mkTwoStk (mkRStk [] [] [] (List.replicate m true) [] (List.replicate s' true)
              (List.replicate (t + 1) true) (List.replicate a true) [] [] [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rSubStep) _ _) = _
        simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_3, mkRStk_5, mkRStk_6,
          mkRStk_u3, mkRStk_u5, mkRStk_u6, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih s' (t + 1) (by omega))
      have heq1 : s' - m - 1 = s' + 1 - (m + 1) - 1 := by omega
      have heq2 : m + 1 + (t + 1) = (m + 1) + 1 + t := by omega
      rw [heq1, heq2] at h1
      exact h1

private def rSubLoop_evals (s : ℕ) (hs : 1 ≤ s) (m a : ℕ) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rSubStep), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] (List.replicate m true) [] (List.replicate s true)
          [] (List.replicate a true) [] [] [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rBitsCheck), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (a + (m / s) * s) true) [] [] [])
          (fun _ => []) (fun _ => [])⟩)
      (4 * m + s + 5) :=
  if hsm : s ≤ m then by
    let h1 := rSubStep_ok MS MG m s 0 a hsm
    simp only [Nat.add_zero] at h1
    let h2 := rSubOk_evals MS MG (m - s) 0 s a
    simp only [Nat.add_zero] at h2
    let h3 := rSubLoop_evals s hs (m - s) (s + a)
    have hdiv : (s + a) + ((m - s) / s) * s = a + (m / s) * s := by
      have hq : m / s = (m - s) / s + 1 := Nat.div_eq_sub_div (by omega) hsm
      rw [hq]; ring
    rw [hdiv] at h3
    exact evalsToInTime_mono (evalsToInTime_trans' h1 (evalsToInTime_trans' h2 h3)) (by omega)
  else by
    have hms : m < s := by omega
    let h1 := rSubStep_fail MS MG m s 0 a hms
    simp only [Nat.add_zero] at h1
    let h2 := rSubFail_evals MS MG (m + 1) (s - m - 1) a
    let h3 := rClearS_evals MS MG (s - m - 1) a
    let h4 := rClearN2_evals MS MG 0 a
    have hdiv : a = a + (m / s) * s := by
      rw [Nat.div_eq_of_lt hms]; simp
    rw [← hdiv]
    exact evalsToInTime_mono
      (evalsToInTime_trans' h1 (evalsToInTime_trans' h2 (evalsToInTime_trans' h3 h4)))
      (by omega)
termination_by m
decreasing_by omega

private def rBitsDiv_evals (m h : ℕ) (odd : Bool) (bs : List Bool) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rBitsDiv), ((odd, none), MS.tm.initialState, MG.tm.initialState),
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate m true) (List.replicate h true) bs [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rBitsBack), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] []
          (List.replicate (h + (m + if odd then 1 else 0) / 2) true)
          (Nat.bodd (m + if odd then 1 else 0) :: bs) [])
          (fun _ => []) (fun _ => [])⟩)
      (m + 1) := by
  induction m generalizing h odd with
  | zero =>
    cases odd <;> exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rBitsDiv) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_7, mkRStk_9, mkRStk_u7, mkRStk_u9]; rfl)
  | succ m ih =>
    cases odd with
    | false =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rBitsDiv), ((false, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (m + 1) true)
              (List.replicate h true) bs [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rBitsDiv), ((true, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate m true)
              (List.replicate h true) bs [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rBitsDiv) _ _) = _
        simp [rProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_7, mkRStk_u7, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih h true)
      have heq1 : h + (m + if true then 1 else 0) / 2 =
          h + (m + 1 + if false then 1 else 0) / 2 := by simp
      have heq2 : Nat.bodd (m + if true then 1 else 0) =
          Nat.bodd (m + 1 + if false then 1 else 0) := by simp
      rw [heq1, heq2] at h1
      exact h1
    | true =>
      have hstep : (rTM MS MG).step
          ⟨some (Sum.inl rBitsDiv), ((true, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (m + 1) true)
              (List.replicate h true) bs [])
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl rBitsDiv), ((false, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate m true)
              (List.replicate (h + 1) true) bs [])
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (rProg MS MG rBitsDiv) _ _) = _
        simp [rProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkRStk_7, mkRStk_8, mkRStk_u7, mkRStk_u8, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih (h + 1) false)
      have heq1 : h + 1 + (m + if false then 1 else 0) / 2 =
          h + (m + 1 + if true then 1 else 0) / 2 := by simp; omega
      have heq2 : Nat.bodd (m + if false then 1 else 0) =
          Nat.bodd (m + 1 + if true then 1 else 0) := by
        simp
      rw [heq1, heq2] at h1
      exact h1

private def rBitsBack_evals (h a : ℕ) (bs : List Bool) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rBitsBack), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate a true) (List.replicate h true) bs [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rBitsCheck), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (h + a) true) [] bs [])
          (fun _ => []) (fun _ => [])⟩)
      (h + 1) := by
  induction h generalizing a with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rBitsBack) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_8, mkRStk_u8]; rfl)
  | succ h ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rBitsBack), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate a true)
            (List.replicate (h + 1) true) bs [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rBitsBack), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (a + 1) true)
            (List.replicate h true) bs [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rBitsBack) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_7, mkRStk_8, mkRStk_u7, mkRStk_u8, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (a + 1))
    have heq : h + (a + 1) = (h + 1) + a := by omega
    rw [heq] at h1
    exact h1

private def rBitsLoop_evals (m : ℕ) (bs : List Bool) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rBitsCheck), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate m true) [] bs [])
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl rRevOut), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] [] [] ((Nat.bits m).reverse ++ bs) [])
          (fun _ => []) (fun _ => [])⟩)
      (7 * m + 1) :=
  match m with
  | 0 =>
    evalsToInTime_single (by
      change some (TM2.stepAux (rProg MS MG rBitsCheck) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkRStk_7]; rfl)
  | m + 1 => by
    have h1 : (rTM MS MG).step
        ⟨some (Sum.inl rBitsCheck), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (m + 1) true) [] bs [])
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rBitsDiv), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] (List.replicate (m + 1) true) [] bs [])
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rBitsCheck) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkRStk_7, List.replicate_succ]; rfl
    let h2 := rBitsDiv_evals MS MG (m + 1) 0 false bs
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at h2
    let h3 := rBitsBack_evals MS MG ((m + 1) / 2) 0 (Nat.bodd (m + 1) :: bs)
    simp only [Nat.add_zero] at h3
    let h4 := rBitsLoop_evals ((m + 1) / 2) (Nat.bodd (m + 1) :: bs)
    have heq : (Nat.bits ((m + 1) / 2)).reverse ++ (Nat.bodd (m + 1) :: bs) =
        (Nat.bits (m + 1)).reverse ++ bs := by
      rw [bits_eq_cons_div2 (Nat.succ_pos m), List.reverse_cons, List.append_assoc]
      rfl
    rw [heq] at h4
    exact evalsToInTime_mono
      (evalsToInTime_step h1 (evalsToInTime_trans' h2 (evalsToInTime_trans' h3 h4)))
      (by omega)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by omega)

private def rRevOut_evals (bs acc : List Bool) :
    EvalsToInTime (rTM MS MG).step
      ⟨some (Sum.inl rRevOut), rInitSt MS MG,
        mkTwoStk (mkRStk [] [] [] [] [] [] [] [] [] bs acc)
          (fun _ => []) (fun _ => [])⟩
      (some (haltList (rTM MS MG) (bs.reverse ++ acc)))
      (bs.length + 1) := by
  induction bs generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      rw [haltList_twoSubTM, update_empty_rkOut]
      change some (TM2.stepAux (rProg MS MG rRevOut) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkRStk_9, mkRStk_u9]; rfl)
  | cons b bs ih =>
    have hstep : (rTM MS MG).step
        ⟨some (Sum.inl rRevOut), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] [] [] (b :: bs) acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl rRevOut), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] [] [] [] [] [] [] bs (b :: acc))
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (rProg MS MG rRevOut) _ _) = _
      simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkRStk_9, mkRStk_10, mkRStk_u9, mkRStk_u10]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private noncomputable def rTimePoly : Polynomial ℕ :=
  let B := Polynomial.X + Polynomial.C (maxPush MS.tm) * MS.time
  Polynomial.C 20 * Polynomial.X + MS.time + B * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
    Polynomial.C 30

private noncomputable def rComputable :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (RfFun Sf) where
  tm := rTM MS MG
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := rTimePoly MS
  outputsFun x := by
    refine twoSubTM_outputs rkIn rkOut rReadIn rDrainS rRevOut (false, none) (rProg MS MG)
      x (RfFun Sf x) ((rTimePoly MS).eval x.length) ?_
    rw [update_empty_rkIn]
    set n := x.length
    let h1 := rReadIn_evals MS MG x [] 0
    simp only [List.append_nil, Nat.add_zero] at h1
    let h2 := rLoadS_evals MS MG x.reverse [] n
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
      List.map_nil, update_empty_self] at h2
    let h3 := runSub1 (HK := RK) (HΛ := RL) (Hσ := Rσ) (M₁ := MS) (M₂ := MG)
      rkIn rkOut rReadIn rDrainS rRevOut (false, none) (rProg MS MG)
      (false, none) MG.tm.initialState
      (mkRStk [] [] (List.replicate n true) (List.replicate (n - 1) true) [] [] [] [] [] [] [])
      (fun _ => []) x
    let h4 := rDrainS_evals MS MG (Sf x) [] n
    simp only [List.append_nil] at h4
    let h5 := rHorner_evals MS MG n (n - 1) (Sf x).reverse 0 (Nat.zero_le n)
    simp only [Nat.sub_zero, List.length_reverse] at h5
    set s := hornerCap n (Sf x).reverse 0
    have hsle : s ≤ n := hornerCap_le n (Sf x).reverse 0 (Nat.zero_le n)
    let h6 := rClearN1_evals MS MG (n - s) (n - 1) s
    let hSubToEnd : EvalsToInTime (rTM MS MG).step
        ⟨some (Sum.inl rSubCheck), rInitSt MS MG,
          mkTwoStk (mkRStk [] [] [] (List.replicate (n - 1) true) [] (List.replicate s true)
            [] [] [] [] [])
            (fun _ => []) (fun _ => [])⟩
        (some (haltList (rTM MS MG) (RfFun Sf x)))
        (13 * n + 10) := by
      cases hs_eq : s with
      | zero =>
        have hcheck : (rTM MS MG).step
            ⟨some (Sum.inl rSubCheck), rInitSt MS MG,
              mkTwoStk (mkRStk [] [] [] (List.replicate (n - 1) true) [] (List.replicate 0 true)
                [] [] [] [] [])
                (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl rClearN2), rInitSt MS MG,
              mkTwoStk (mkRStk [] [] [] (List.replicate (n - 1) true) [] []
                [] [] [] [] [])
                (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (rProg MS MG rSubCheck) _ _) = _
          simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkRStk_5]; rfl
        let hc := rClearN2_evals MS MG (n - 1) 0
        let hb := rBitsLoop_evals MS MG 0 []
        let hr := rRevOut_evals MS MG [] []
        have hbits0 : Nat.bits 0 = [] := rfl
        simp only [hbits0, List.reverse_nil, List.append_nil, List.length_nil] at hb hr
        have hrf : RfFun Sf x = [] := by simp [RfFun, s, n, hs_eq]
        rw [hrf]
        exact evalsToInTime_mono
          (evalsToInTime_step hcheck (evalsToInTime_trans' hc (evalsToInTime_trans' hb hr)))
          (by omega)
      | succ s' =>
        have hs1 : 1 ≤ s' + 1 := by omega
        have hcheck : (rTM MS MG).step
            ⟨some (Sum.inl rSubCheck), rInitSt MS MG,
              mkTwoStk (mkRStk [] [] [] (List.replicate (n - 1) true) [] (List.replicate (s' + 1) true)
                [] [] [] [] [])
                (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl rSubStep), rInitSt MS MG,
              mkTwoStk (mkRStk [] [] [] (List.replicate (n - 1) true) [] (List.replicate (s' + 1) true)
                [] [] [] [] [])
                (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (rProg MS MG rSubCheck) _ _) = _
          simp [rProg, rInitSt, TM2.stepAux, mkTwoStk, mkRStk_5, List.replicate_succ]; rfl
        let hloop := rSubLoop_evals MS MG (s' + 1) hs1 (n - 1) 0
        simp only [Nat.zero_add] at hloop
        set m := ((n - 1) / (s' + 1)) * (s' + 1)
        have hmle : m ≤ n := le_trans (Nat.div_mul_le_self (n - 1) (s' + 1)) (Nat.sub_le n 1)
        let hb := rBitsLoop_evals MS MG m []
        simp only [List.append_nil] at hb
        let hr := rRevOut_evals MS MG (Nat.bits m).reverse []
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hr
        have hblen : (Nat.bits m).length ≤ m := bits_length_le m
        have hrf : RfFun Sf x = Nat.bits m := by
          simp [RfFun, s, n, hs_eq, m]
        rw [hrf]
        exact evalsToInTime_mono
          (evalsToInTime_step hcheck (evalsToInTime_trans' hloop (evalsToInTime_trans' hb hr)))
          (by omega)
    let hfull := evalsToInTime_trans' h1 (evalsToInTime_trans' h2
      (evalsToInTime_trans' h3 (evalsToInTime_trans' h4
      (evalsToInTime_trans' h5 (evalsToInTime_trans' h6 hSubToEnd)))))
    refine evalsToInTime_mono hfull ?_
    have hlenS : (Sf x).length ≤ n + maxPush MS.tm * MS.time.eval n := outLen_le MS x
    have hmul : (Sf x).length * (2 * n + 3) + (Sf x).length = (Sf x).length * (2 * n + 4) := by ring
    have hmul2 : (Sf x).length * (2 * n + 4) ≤ (n + maxPush MS.tm * MS.time.eval n) * (2 * n + 4) :=
      Nat.mul_le_mul_right _ hlenS
    simp only [rTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    change (n + 1) + ((n + 1) + (MS.time.eval n + (((Sf x).length + 1) +
      (((Sf x).length * (2 * n + 3) + 1) + ((n - s + 1) + (13 * n + 10)))))) ≤
      20 * n + MS.time.eval n + (n + maxPush MS.tm * MS.time.eval n) * (2 * n + 4) + 30
    omega

private lemma polyTime_RfFun (hFinS : ∀ k, Finite (MS.tm.Γ k)) (hFinG : ∀ k, Finite (MG.tm.Γ k)) :
    PolyTimeFun (RfFun Sf) :=
  ⟨rComputable MS MG, twoSubTM_finite_Γ hFinS hFinG _ _ _ _ _ _ _⟩

end RMachineFull

section FMachine

local instance instKDecF (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instKFinF (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instΛFinF (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instσFinF (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instΓk₀FinF (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private abbrev FK := Fin 11
private abbrev fkIn : FK := 0
private abbrev fkU : FK := 1
private abbrev fkTmp : FK := 2
private abbrev fkN : FK := 3
private abbrev fkRem : FK := 4
private abbrev fkBRev : FK := 5
private abbrev fkS : FK := 6
private abbrev fkTmpS : FK := 7
private abbrev fkZRev : FK := 8
private abbrev fkAccRev : FK := 9
private abbrev fkOut : FK := 10

private def mkFStk (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) (k : FK) : List Bool :=
  match k.val with
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => s4 | 5 => s5 | 6 => s6 | 7 => s7
  | 8 => s8 | 9 => s9 | _ => s10

private lemma mkFStk_0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkIn = s0 := rfl
private lemma mkFStk_1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkU = s1 := rfl
private lemma mkFStk_2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkTmp = s2 := rfl
private lemma mkFStk_3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkN = s3 := rfl
private lemma mkFStk_4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkRem = s4 := rfl
private lemma mkFStk_5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkBRev = s5 := rfl
private lemma mkFStk_6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkS = s6 := rfl
private lemma mkFStk_7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkTmpS = s7 := rfl
private lemma mkFStk_8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkZRev = s8 := rfl
private lemma mkFStk_9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkAccRev = s9 := rfl
private lemma mkFStk_10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : List Bool) :
    mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 fkOut = s10 := rfl

private lemma mkFStk_u0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkIn v = mkFStk v s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkU v = mkFStk s0 v s2 s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkTmp v = mkFStk s0 s1 v s3 s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkN v = mkFStk s0 s1 s2 v s4 s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkRem v = mkFStk s0 s1 s2 s3 v s5 s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkBRev v = mkFStk s0 s1 s2 s3 s4 v s6 s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkS v = mkFStk s0 s1 s2 s3 s4 s5 v s7 s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkTmpS v = mkFStk s0 s1 s2 s3 s4 s5 s6 v s8 s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkZRev v = mkFStk s0 s1 s2 s3 s4 s5 s6 s7 v s9 s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkAccRev v = mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 v s10 := by
  funext j; fin_cases j <;> rfl
private lemma mkFStk_u10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 v : List Bool) :
    update (mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) fkOut v = mkFStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 v := by
  funext j; fin_cases j <;> rfl

private lemma update_empty_fkIn (x : List Bool) :
    update (fun _ : FK => ([] : List Bool)) fkIn x = mkFStk x [] [] [] [] [] [] [] [] [] [] := by
  funext j; fin_cases j <;> rfl

private lemma update_empty_fkOut (y : List Bool) :
    update (fun _ : FK => ([] : List Bool)) fkOut y = mkFStk [] [] [] [] [] [] [] [] [] [] y := by
  funext j; fin_cases j <;> rfl

private abbrev FL := Fin 23
private abbrev flParseN : FL := 0
private abbrev flMoveU1 : FL := 1
private abbrev flMoveU2 : FL := 2
private abbrev flCallS : FL := 3
private abbrev flDrainS : FL := 4
private abbrev flHornerPop : FL := 5
private abbrev flHornerDbl : FL := 6
private abbrev flHornerBack : FL := 7
private abbrev flClearRem : FL := 8
private abbrev flLoopCheck : FL := 9
private abbrev flSliceChunk : FL := 10
private abbrev flRestoreS : FL := 11
private abbrev flPushZ : FL := 12
private abbrev flPushN1 : FL := 13
private abbrev flPushN2 : FL := 14
private abbrev flXorStep : FL := 15
private abbrev flDrainG : FL := 16
private abbrev flRestoreAcc : FL := 17
private abbrev flAbortZ : FL := 18
private abbrev flCleanTmpS : FL := 19
private abbrev flCleanU : FL := 20
private abbrev flCleanS : FL := 21
private abbrev flCleanN : FL := 22

private abbrev Fσ := Bool × Option Bool

variable {Sf Gf : List Bool → List Bool}
variable (MS : TM2ComputableInPolyTime (id : List Bool → List Bool) id Sf)
variable (MG : TM2ComputableInPolyTime (id : List Bool → List Bool) id Gf)

private def fProg (l : FL) : TM2.Stmt (twoΓ FK MS MG) (TwoΛ FL MS MG) (Twoσ Fσ MS MG) :=
  match l.val with
  | 0 => -- flParseN
    .pop (Sum.inl fkIn) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.branch (fun s => s.1.2.getD false)
          (.push (Sum.inl fkN) (fun _ => true)
            (.push (Sum.inl fkRem) (fun _ => true)
              (.push (Sum.inr (Sum.inl MS.tm.k₀)) (fun _ => MS.inputAlphabet.symm true)
                (.push (Sum.inl fkOut) (fun _ => false)
                  (.load (fun s => ((false, none), s.2))
                    (.goto (fun _ => Sum.inl flParseN)))))))
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flMoveU1))))
        (.goto (fun _ => Sum.inl flCallS)))
  | 1 => -- flMoveU1
    .pop (Sum.inl fkIn) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkTmp) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flMoveU1))))
        (.goto (fun _ => Sum.inl flMoveU2)))
  | 2 => -- flMoveU2
    .pop (Sum.inl fkTmp) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkU) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flMoveU2))))
        (.goto (fun _ => Sum.inl flCallS)))
  | 3 => -- flCallS
    .goto (fun _ => Sum.inr (Sum.inl MS.tm.main))
  | 4 => -- flDrainS
    .pop (Sum.inr (Sum.inl MS.tm.k₁)) (fun s o => ((false, o.map MS.outputAlphabet), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkBRev) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flDrainS))))
        (.goto (fun _ => Sum.inl flHornerPop)))
  | 5 => -- flHornerPop
    .pop (Sum.inl fkBRev) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((s.1.2.getD false, none), s.2))
          (.goto (fun _ => Sum.inl flHornerDbl)))
        (.goto (fun _ => Sum.inl flClearRem)))
  | 6 => -- flHornerDbl
    .pop (Sum.inl fkS) (fun s o => ((s.1.1, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkTmp) (fun _ => true)
          (.pop (Sum.inl fkRem) (fun s o => ((s.1.1, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.push (Sum.inl fkTmp) (fun _ => true)
                (.load (fun s => ((s.1.1, none), s.2))
                  (.goto (fun _ => Sum.inl flHornerDbl))))
              (.load (fun s => ((s.1.1, none), s.2))
                (.goto (fun _ => Sum.inl flHornerDbl))))))
        (.branch (fun s => s.1.1)
          (.pop (Sum.inl fkRem) (fun s o => ((false, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.push (Sum.inl fkTmp) (fun _ => true)
                (.load (fun s => ((false, none), s.2))
                  (.goto (fun _ => Sum.inl flHornerBack))))
              (.load (fun s => ((false, none), s.2))
                (.goto (fun _ => Sum.inl flHornerBack)))))
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flHornerBack)))))
  | 7 => -- flHornerBack
    .pop (Sum.inl fkTmp) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkS) (fun _ => true)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flHornerBack))))
        (.goto (fun _ => Sum.inl flHornerPop)))
  | 8 => -- flClearRem
    .pop (Sum.inl fkRem) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flClearRem)))
        (.goto (fun _ => Sum.inl flLoopCheck)))
  | 9 => -- flLoopCheck
    .peek (Sum.inl fkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flSliceChunk)))
        (.goto (fun _ => Sum.inl flCleanU)))
  | 10 => -- flSliceChunk
    .pop (Sum.inl fkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkTmpS) (fun _ => true)
          (.pop (Sum.inl fkU) (fun s o => ((false, o), s.2))
            (.branch (fun s => s.1.2.isSome)
              (.push (Sum.inl fkZRev) (fun s => s.1.2.getD false)
                (.load (fun s => ((false, none), s.2))
                  (.goto (fun _ => Sum.inl flSliceChunk))))
              (.goto (fun _ => Sum.inl flAbortZ)))))
        (.goto (fun _ => Sum.inl flRestoreS)))
  | 11 => -- flRestoreS
    .pop (Sum.inl fkTmpS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkS) (fun _ => true)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flRestoreS))))
        (.goto (fun _ => Sum.inl flPushZ)))
  | 12 => -- flPushZ
    .pop (Sum.inl fkZRev) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inr (Sum.inr MG.tm.k₀)) (fun s => MG.inputAlphabet.symm (s.1.2.getD false))
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flPushZ))))
        (.push (Sum.inr (Sum.inr MG.tm.k₀)) (fun _ => MG.inputAlphabet.symm false)
          (.goto (fun _ => Sum.inl flPushN1))))
  | 13 => -- flPushN1
    .pop (Sum.inl fkN) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkTmp) (fun _ => true)
          (.push (Sum.inr (Sum.inr MG.tm.k₀)) (fun _ => MG.inputAlphabet.symm true)
            (.load (fun s => ((false, none), s.2))
              (.goto (fun _ => Sum.inl flPushN1)))))
        (.goto (fun _ => Sum.inl flPushN2)))
  | 14 => -- flPushN2
    .pop (Sum.inl fkTmp) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkN) (fun _ => true)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flPushN2))))
        (.goto (fun _ => Sum.inr (Sum.inr MG.tm.main))))
  | 15 => -- flXorStep
    .pop (Sum.inl fkOut) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((s.1.2.getD false, none), s.2))
          (.pop (Sum.inr (Sum.inr MG.tm.k₁)) (fun s o => ((s.1.1, o.map MG.outputAlphabet), s.2))
            (.push (Sum.inl fkAccRev) (fun s => s.1.1 ^^ s.1.2.getD false)
              (.load (fun s => ((false, none), s.2))
                (.goto (fun _ => Sum.inl flXorStep))))))
        (.goto (fun _ => Sum.inl flDrainG)))
  | 16 => -- flDrainG
    .pop (Sum.inr (Sum.inr MG.tm.k₁)) (fun s o => ((false, o.map MG.outputAlphabet), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flDrainG)))
        (.goto (fun _ => Sum.inl flRestoreAcc)))
  | 17 => -- flRestoreAcc
    .pop (Sum.inl fkAccRev) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.push (Sum.inl fkOut) (fun s => s.1.2.getD false)
          (.load (fun s => ((false, none), s.2))
            (.goto (fun _ => Sum.inl flRestoreAcc))))
        (.goto (fun _ => Sum.inl flSliceChunk)))
  | 18 => -- flAbortZ
    .pop (Sum.inl fkZRev) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flAbortZ)))
        (.goto (fun _ => Sum.inl flCleanTmpS)))
  | 19 => -- flCleanTmpS
    .pop (Sum.inl fkTmpS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flCleanTmpS)))
        (.goto (fun _ => Sum.inl flCleanU)))
  | 20 => -- flCleanU
    .pop (Sum.inl fkU) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flCleanU)))
        (.goto (fun _ => Sum.inl flCleanS)))
  | 21 => -- flCleanS
    .pop (Sum.inl fkS) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flCleanS)))
        (.goto (fun _ => Sum.inl flCleanN)))
  | _ => -- flCleanN
    .pop (Sum.inl fkN) (fun s o => ((false, o), s.2))
      (.branch (fun s => s.1.2.isSome)
        (.load (fun s => ((false, none), s.2))
          (.goto (fun _ => Sum.inl flCleanN)))
        .halt)

private abbrev fTM : FinTM2 :=
  twoSubTM (M₁ := MS) (M₂ := MG) fkIn fkOut flParseN flDrainS flXorStep (false, none) (fProg MS MG)

private abbrev fInitSt : Twoσ Fσ MS MG := ((false, none), MS.tm.initialState, MG.tm.initialState)

private def flMoveU2_evals (xs acc : List Bool) (n : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flMoveU2), fInitSt MS MG,
        mkTwoStk (mkFStk [] acc xs (List.replicate n true) (List.replicate n true)
          [] [] [] [] [] (List.replicate n false))
          (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩
      (some ⟨some (Sum.inl flCallS), fInitSt MS MG,
        mkTwoStk (mkFStk [] (xs.reverse ++ acc) [] (List.replicate n true) (List.replicate n true)
          [] [] [] [] [] (List.replicate n false))
          (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩)
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flMoveU2) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_2, mkFStk_u2]; rfl)
  | cons b xs ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flMoveU2), fInitSt MS MG,
          mkTwoStk (mkFStk [] acc (b :: xs) (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ =
        some ⟨some (Sum.inl flMoveU2), fInitSt MS MG,
          mkTwoStk (mkFStk [] (b :: acc) xs (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flMoveU2) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_1, mkFStk_2, mkFStk_u1, mkFStk_u2]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : xs.reverse ++ (b :: acc) = (b :: xs).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flMoveU1_evals (xs acc : List Bool) (n : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flMoveU1), fInitSt MS MG,
        mkTwoStk (mkFStk xs [] acc (List.replicate n true) (List.replicate n true)
          [] [] [] [] [] (List.replicate n false))
          (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩
      (some ⟨some (Sum.inl flMoveU2), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] (xs.reverse ++ acc) (List.replicate n true) (List.replicate n true)
          [] [] [] [] [] (List.replicate n false))
          (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩)
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flMoveU1) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_0, mkFStk_u0]; rfl)
  | cons b xs ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flMoveU1), fInitSt MS MG,
          mkTwoStk (mkFStk (b :: xs) [] acc (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ =
        some ⟨some (Sum.inl flMoveU1), fInitSt MS MG,
          mkTwoStk (mkFStk xs [] (b :: acc) (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flMoveU1) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_0, mkFStk_2, mkFStk_u0, mkFStk_u2]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : xs.reverse ++ (b :: acc) = (b :: xs).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flParseN_evals (xs : List Bool) (c : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flParseN), fInitSt MS MG,
        mkTwoStk (mkFStk xs [] [] (List.replicate c true) (List.replicate c true)
          [] [] [] [] [] (List.replicate c false))
          (update (fun _ => []) MS.tm.k₀ ((List.replicate c true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩
      (some ⟨some (Sum.inl flCallS), fInitSt MS MG,
        mkTwoStk (mkFStk [] (splitTruePrefix xs).2 []
          (List.replicate ((splitTruePrefix xs).1 + c) true)
          (List.replicate ((splitTruePrefix xs).1 + c) true)
          [] [] [] [] [] (List.replicate ((splitTruePrefix xs).1 + c) false))
          (update (fun _ => []) MS.tm.k₀
            ((List.replicate ((splitTruePrefix xs).1 + c) true).map MS.inputAlphabet.symm))
          (fun _ => [])⟩)
      (2 * xs.length + 3) := by
  induction xs generalizing c with
  | nil =>
    exact evalsToInTime_mono (evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flParseN) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_0, mkFStk_u0, splitTruePrefix]; rfl))
      (by omega)
  | cons b xs ih =>
    cases b with
    | false =>
      have h1 : (fTM MS MG).step
          ⟨some (Sum.inl flParseN), fInitSt MS MG,
            mkTwoStk (mkFStk (false :: xs) [] [] (List.replicate c true) (List.replicate c true)
              [] [] [] [] [] (List.replicate c false))
              (update (fun _ => []) MS.tm.k₀ ((List.replicate c true).map MS.inputAlphabet.symm))
              (fun _ => [])⟩ =
          some ⟨some (Sum.inl flMoveU1), fInitSt MS MG,
            mkTwoStk (mkFStk xs [] [] (List.replicate c true) (List.replicate c true)
              [] [] [] [] [] (List.replicate c false))
              (update (fun _ => []) MS.tm.k₀ ((List.replicate c true).map MS.inputAlphabet.symm))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flParseN) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_0, mkFStk_u0]; rfl
      let h2 := flMoveU1_evals MS MG xs [] c
      simp only [List.append_nil] at h2
      let h3 := flMoveU2_evals MS MG xs.reverse [] c
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
      let htot := evalsToInTime_step h1 (evalsToInTime_trans' h2 h3)
      simp only [splitTruePrefix, Nat.zero_add]
      exact evalsToInTime_mono htot (by simp only [List.length_cons]; omega)
    | true =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flParseN), fInitSt MS MG,
            mkTwoStk (mkFStk (true :: xs) [] [] (List.replicate c true) (List.replicate c true)
              [] [] [] [] [] (List.replicate c false))
              (update (fun _ => []) MS.tm.k₀ ((List.replicate c true).map MS.inputAlphabet.symm))
              (fun _ => [])⟩ =
          some ⟨some (Sum.inl flParseN), fInitSt MS MG,
            mkTwoStk (mkFStk xs [] [] (List.replicate (c + 1) true) (List.replicate (c + 1) true)
              [] [] [] [] [] (List.replicate (c + 1) false))
              (update (fun _ => []) MS.tm.k₀ ((List.replicate (c + 1) true).map MS.inputAlphabet.symm))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flParseN) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update1,
          mkFStk_0, mkFStk_3, mkFStk_4, mkFStk_10,
          mkFStk_u0, mkFStk_u3, mkFStk_u4, mkFStk_u10,
          Function.update_self, Function.update_idem, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih (c + 1))
      have heq : (splitTruePrefix xs).1 + (c + 1) = (splitTruePrefix (true :: xs)).1 + c := by
        simp only [splitTruePrefix]; omega
      have heq2 : (splitTruePrefix xs).2 = (splitTruePrefix (true :: xs)).2 := rfl
      rw [heq, heq2] at h1
      exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flDrainS_evals (u ys acc : List Bool) (n : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flDrainS), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
          acc [] [] [] [] (List.replicate n false))
          (update (fun _ => []) MS.tm.k₁ (ys.map MS.outputAlphabet.symm)) (fun _ => [])⟩
      (some ⟨some (Sum.inl flHornerPop), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
          (ys.reverse ++ acc) [] [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩)
      (ys.length + 1) := by
  induction ys generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flDrainS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_update1]; rfl)
  | cons b ys ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flDrainS), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
            acc [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₁ ((b :: ys).map MS.outputAlphabet.symm)) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flDrainS), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
            (b :: acc) [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₁ (ys.map MS.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flDrainS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update1,
        mkFStk_5, mkFStk_u5, Function.update_self, Function.update_idem]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : ys.reverse ++ (b :: acc) = (b :: ys).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flHornerDbl_evals (bit : Bool) (u bs : List Bool) (n a r t : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
        mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true)
          (List.replicate r true) bs (List.replicate a true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flHornerBack), fInitSt MS MG,
        mkTwoStk (mkFStk [] u
          (List.replicate (t + min (2 * a + if bit then 1 else 0) (a + r)) true)
          (List.replicate n true)
          (List.replicate (r - (min (2 * a + if bit then 1 else 0) (a + r) - a)) true)
          bs [] [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩)
      (a + 1) := by
  induction a generalizing r t with
  | zero =>
    cases bit with
    | false =>
      exact evalsToInTime_single (by
        change some (TM2.stepAux (fProg MS MG flHornerDbl) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_6, mkFStk_u6]; rfl)
    | true =>
      cases r with
      | zero =>
        exact evalsToInTime_single (by
          change some (TM2.stepAux (fProg MS MG flHornerDbl) _ _) = _
          simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
            mkFStk_4, mkFStk_6, mkFStk_u4, mkFStk_u6]; rfl)
      | succ r =>
        exact evalsToInTime_single (by
          change some (TM2.stepAux (fProg MS MG flHornerDbl) _ _) = _
          have hmin : min (2 * 0 + 1) (0 + (r + 1)) = 1 := by omega
          simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
            mkFStk_2, mkFStk_4, mkFStk_6,
            mkFStk_u2, mkFStk_u4, mkFStk_u6, List.replicate_succ]; rfl)
  | succ a ih =>
    cases r with
    | zero =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true)
              [] bs (List.replicate (a + 1) true) [] [] [] (List.replicate n false))
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkFStk [] u (List.replicate (t + 1) true) (List.replicate n true)
              [] bs (List.replicate a true) [] [] [] (List.replicate n false))
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flHornerDbl) _ _) = _
        simp [fProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkFStk_2, mkFStk_4, mkFStk_6,
          mkFStk_u2, mkFStk_u4, mkFStk_u6, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih 0 (t + 1))
      have heq1 : t + 1 + min (2 * a + if bit then 1 else 0) (a + 0) =
          t + min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + 0) := by cases bit <;> omega
      have heq2 : 0 - (min (2 * a + if bit then 1 else 0) (a + 0) - a) =
          0 - (min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + 0) - (a + 1)) := by omega
      rw [heq1, heq2] at h1
      exact h1
    | succ r =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true)
              (List.replicate (r + 1) true) bs (List.replicate (a + 1) true) [] [] []
              (List.replicate n false))
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
            mkTwoStk (mkFStk [] u (List.replicate (t + 2) true) (List.replicate n true)
              (List.replicate r true) bs (List.replicate a true) [] [] []
              (List.replicate n false))
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flHornerDbl) _ _) = _
        simp [fProg, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkFStk_2, mkFStk_4, mkFStk_6,
          mkFStk_u2, mkFStk_u4, mkFStk_u6, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih r (t + 2))
      have heq1 : t + 2 + min (2 * a + if bit then 1 else 0) (a + r) =
          t + min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + (r + 1)) := by cases bit <;> omega
      have heq2 : r - (min (2 * a + if bit then 1 else 0) (a + r) - a) =
          r + 1 - (min (2 * (a + 1) + if bit then 1 else 0) (a + 1 + (r + 1)) - (a + 1)) := by
        cases bit <;> omega
      rw [heq1, heq2] at h1
      exact h1

private def flHornerBack_evals (u bs : List Bool) (n r t a : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flHornerBack), fInitSt MS MG,
        mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true)
          (List.replicate r true) bs (List.replicate a true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flHornerPop), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true)
          (List.replicate r true) bs (List.replicate (t + a) true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t generalizing a with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flHornerBack) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_2, mkFStk_u2]; rfl)
  | succ t ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flHornerBack), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate (t + 1) true) (List.replicate n true)
            (List.replicate r true) bs (List.replicate a true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flHornerBack), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true)
            (List.replicate r true) bs (List.replicate (a + 1) true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flHornerBack) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_2, mkFStk_6, mkFStk_u2, mkFStk_u6, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (a + 1))
    have heq : t + (a + 1) = (t + 1) + a := by omega
    rw [heq] at h1
    exact h1

private def flHorner_evals (u : List Bool) (n : ℕ) (bs : List Bool) (a : ℕ) (ha : a ≤ n) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flHornerPop), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate (n - a) true)
          bs (List.replicate a true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flClearRem), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true)
          (List.replicate (n - hornerCap n bs a) true)
          [] (List.replicate (hornerCap n bs a) true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩)
      (bs.length * (2 * n + 3) + 1) := by
  induction bs generalizing a with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flHornerPop) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_5, mkFStk_u5, hornerCap]; rfl)
  | cons bit bs ih =>
    have h1 : (fTM MS MG).step
        ⟨some (Sum.inl flHornerPop), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate (n - a) true)
            (bit :: bs) (List.replicate a true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flHornerDbl), ((bit, none), MS.tm.initialState, MG.tm.initialState),
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate (n - a) true)
            bs (List.replicate a true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flHornerPop) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_5, mkFStk_u5]; rfl
    let a' := min (2 * a + if bit then 1 else 0) n
    have ha' : a' ≤ n := Nat.min_le_right _ _
    let h2 := flHornerDbl_evals MS MG bit u bs n a (n - a) 0
    have heq_ar : a + (n - a) = n := by omega
    have heq_t : 0 + min (2 * a + if bit then 1 else 0) (a + (n - a)) = a' := by
      rw [heq_ar]; simp [a']
    have heq_r : n - a - (min (2 * a + if bit then 1 else 0) (a + (n - a)) - a) = n - a' := by
      rw [heq_ar]; dsimp [a']; cases bit <;> omega
    rw [heq_t, heq_r] at h2
    let h3 := flHornerBack_evals MS MG u bs n (n - a') a' 0
    simp only [Nat.add_zero] at h3
    let h4 := ih a' ha'
    let htot := evalsToInTime_step h1 (evalsToInTime_trans' h2 (evalsToInTime_trans' h3 h4))
    refine evalsToInTime_mono htot ?_
    simp only [List.length_cons]
    have hmul : (bs.length + 1) * (2 * n + 3) = bs.length * (2 * n + 3) + (2 * n + 3) := by ring
    omega

private def flClearRem_evals (u : List Bool) (n r s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flClearRem), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate r true)
          [] (List.replicate s true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flLoopCheck), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) []
          [] (List.replicate s true) [] [] [] (List.replicate n false))
          (fun _ => []) (fun _ => [])⟩)
      (r + 1) := by
  induction r with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flClearRem) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_4, mkFStk_u4]; rfl)
  | succ r ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flClearRem), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate (r + 1) true)
            [] (List.replicate s true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flClearRem), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate r true)
            [] (List.replicate s true) [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flClearRem) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_4, mkFStk_u4, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def flCleanN_evals (n : ℕ) (acc : List Bool) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flCleanN), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] [] [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some (haltList (fTM MS MG) acc))
      (n + 1) := by
  induction n with
  | zero =>
    exact evalsToInTime_single (by
      rw [haltList_twoSubTM, update_empty_fkOut]
      change some (TM2.stepAux (fProg MS MG flCleanN) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_3, mkFStk_u3]; rfl)
  | succ n ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flCleanN), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate (n + 1) true) [] [] [] [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flCleanN), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] [] [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flCleanN) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_3, mkFStk_u3, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def flCleanS_evals (n s : ℕ) (acc : List Bool) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flCleanS), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true) [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flCleanN), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] [] [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (s + 1) := by
  induction s with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flCleanS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_6, mkFStk_u6]; rfl)
  | succ s ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flCleanS), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate (s + 1) true)
            [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flCleanS), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flCleanS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_6, mkFStk_u6, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def flCleanU_evals (u : List Bool) (n s : ℕ) (acc : List Bool) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flCleanU), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true) [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flCleanS), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true) [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (u.length + 1) := by
  induction u with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flCleanU) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_1, mkFStk_u1]; rfl)
  | cons b u ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flCleanU), fInitSt MS MG,
          mkTwoStk (mkFStk [] (b :: u) [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flCleanU), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flCleanU) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_1, mkFStk_u1]; rfl
    exact evalsToInTime_mono (evalsToInTime_step hstep ih) (by simp only [List.length_cons]; omega)

private def flCleanTmpS_evals (n s t : ℕ) (acc : List Bool) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flCleanTmpS), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) [] [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flCleanU), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flCleanTmpS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_7, mkFStk_u7]; rfl)
  | succ t ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flCleanTmpS), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
            (List.replicate (t + 1) true) [] [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flCleanTmpS), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
            (List.replicate t true) [] [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flCleanTmpS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_7, mkFStk_u7, List.replicate_succ]; rfl
    exact evalsToInTime_step hstep ih

private def flAbortZ_evals (z : List Bool) (n s t : ℕ) (acc : List Bool) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flAbortZ), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) z [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flCleanTmpS), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) [] [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (z.length + 1) := by
  induction z with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flAbortZ) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_8, mkFStk_u8]; rfl)
  | cons b z ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flAbortZ), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
            (List.replicate t true) (b :: z) [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flAbortZ), fInitSt MS MG,
          mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] [] (List.replicate s true)
            (List.replicate t true) z [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flAbortZ) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_8, mkFStk_u8]; rfl
    exact evalsToInTime_mono (evalsToInTime_step hstep ih) (by simp only [List.length_cons]; omega)

private def flSliceChunk_ok (u z acc : List Bool) (n s t : ℕ) (hsu : s ≤ u.length) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) z [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flRestoreS), fInitSt MS MG,
        mkTwoStk (mkFStk [] (u.drop s) [] (List.replicate n true) [] [] []
          (List.replicate (s + t) true) ((u.take s).reverse ++ z) [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (s + 1) := by
  induction s generalizing u z t with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flSliceChunk) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_6, mkFStk_u6]; rfl)
  | succ s ih =>
    cases u with
    | nil => simp at hsu
    | cons b u =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
            mkTwoStk (mkFStk [] (b :: u) [] (List.replicate n true) [] []
              (List.replicate (s + 1) true) (List.replicate t true) z [] acc)
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] []
              (List.replicate s true) (List.replicate (t + 1) true) (b :: z) [] acc)
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flSliceChunk) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkFStk_1, mkFStk_6, mkFStk_7, mkFStk_8,
          mkFStk_u1, mkFStk_u6, mkFStk_u7, mkFStk_u8, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih u (b :: z) (t + 1) (by simp only [List.length_cons] at hsu; omega))
      have heq1 : s + (t + 1) = (s + 1) + t := by omega
      have heq2 : (u.take s).reverse ++ (b :: z) = ((b :: u).take (s + 1)).reverse ++ z := by
        simp [List.take_succ_cons]
      have heq3 : u.drop s = (b :: u).drop (s + 1) := by simp
      rw [heq1, heq2, heq3] at h1
      exact h1

private def flSliceChunk_fail (u z acc : List Bool) (n s t : ℕ) (hus : u.length < s) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) z [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flAbortZ), fInitSt MS MG,
        mkTwoStk (mkFStk [] [] [] (List.replicate n true) [] []
          (List.replicate (s - u.length - 1) true)
          (List.replicate (u.length + 1 + t) true) (u.reverse ++ z) [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (u.length + 1) := by
  induction u generalizing s t z with
  | nil =>
    cases s with
    | zero => simp at hus
    | succ s' =>
      exact evalsToInTime_single (by
        change some (TM2.stepAux (fProg MS MG flSliceChunk) _ _) = _
        have heq : 0 + 1 + t = t + 1 := by omega
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkFStk_1, mkFStk_6, mkFStk_7,
          mkFStk_u1, mkFStk_u6, mkFStk_u7, List.replicate_succ, heq]; rfl)
  | cons b u ih =>
    cases s with
    | zero => simp at hus
    | succ s' =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
            mkTwoStk (mkFStk [] (b :: u) [] (List.replicate n true) [] []
              (List.replicate (s' + 1) true) (List.replicate t true) z [] acc)
              (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] []
              (List.replicate s' true) (List.replicate (t + 1) true) (b :: z) [] acc)
              (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (fProg MS MG flSliceChunk) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
          mkFStk_1, mkFStk_6, mkFStk_7, mkFStk_8,
          mkFStk_u1, mkFStk_u6, mkFStk_u7, mkFStk_u8, List.replicate_succ]; rfl
      let h1 := evalsToInTime_step hstep (ih (b :: z) s' (t + 1) (by simp only [List.length_cons] at hus; omega))
      have heq1 : s' - u.length - 1 = s' + 1 - (b :: u).length - 1 := by simp only [List.length_cons]; omega
      have heq2 : u.length + 1 + (t + 1) = (b :: u).length + 1 + t := by simp only [List.length_cons]; omega
      have heq3 : u.reverse ++ (b :: z) = (b :: u).reverse ++ z := by simp
      rw [heq1, heq2, heq3] at h1
      exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flRestoreS_evals (u z acc : List Bool) (n s t : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flRestoreS), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          (List.replicate t true) z [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flPushZ), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate (t + s) true)
          [] z [] acc)
          (fun _ => []) (fun _ => [])⟩)
      (t + 1) := by
  induction t generalizing s with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flRestoreS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_7, mkFStk_u7]; rfl)
  | succ t ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flRestoreS), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            (List.replicate (t + 1) true) z [] acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flRestoreS), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate (s + 1) true)
            (List.replicate t true) z [] acc)
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flRestoreS) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_6, mkFStk_7, mkFStk_u6, mkFStk_u7, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (s + 1))
    have heq : t + (s + 1) = (t + 1) + s := by omega
    rw [heq] at h1
    exact h1

private def flPushZ_evals (u z gacc acc : List Bool) (n s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flPushZ), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] z [] acc)
          (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩
      (some ⟨some (Sum.inl flPushN1), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] [] acc)
          (fun _ => [])
          (update (fun _ => []) MG.tm.k₀ ((false :: (z.reverse ++ gacc)).map MG.inputAlphabet.symm))⟩)
      (z.length + 1) := by
  induction z generalizing gacc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flPushZ) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update2,
        mkFStk_8, mkFStk_u8, Function.update_self, Function.update_idem]; rfl)
  | cons b z ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flPushZ), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] (b :: z) [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl flPushZ), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] z [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ ((b :: gacc).map MG.inputAlphabet.symm))⟩ := by
      change some (TM2.stepAux (fProg MS MG flPushZ) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update2,
        mkFStk_8, mkFStk_u8, Function.update_self, Function.update_idem]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: gacc))
    have heq : z.reverse ++ (b :: gacc) = (b :: z).reverse ++ gacc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flPushN1_evals (u gacc acc : List Bool) (n t s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flPushN1), fInitSt MS MG,
        mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true) [] []
          (List.replicate s true) [] [] [] acc)
          (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩
      (some ⟨some (Sum.inl flPushN2), fInitSt MS MG,
        mkTwoStk (mkFStk [] u (List.replicate (n + t) true) [] [] []
          (List.replicate s true) [] [] [] acc)
          (fun _ => [])
          (update (fun _ => []) MG.tm.k₀ ((List.replicate n true ++ gacc).map MG.inputAlphabet.symm))⟩)
      (n + 1) := by
  induction n generalizing t gacc with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flPushN1) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_3, mkFStk_u3]; rfl)
  | succ n ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flPushN1), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate (n + 1) true) [] []
            (List.replicate s true) [] [] [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl flPushN1), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate (t + 1) true) (List.replicate n true) [] []
            (List.replicate s true) [] [] [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ ((true :: gacc).map MG.inputAlphabet.symm))⟩ := by
      change some (TM2.stepAux (fProg MS MG flPushN1) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update2,
        mkFStk_2, mkFStk_3, mkFStk_u2, mkFStk_u3,
        Function.update_self, Function.update_idem, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (true :: gacc) (t + 1))
    have heq1 : n + (t + 1) = (n + 1) + t := by omega
    have heq2 : List.replicate n true ++ (true :: gacc) = List.replicate (n + 1) true ++ gacc := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [heq1, heq2] at h1
    exact h1

private def flPushN2_evals (u gacc acc : List Bool) (t n s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flPushN2), fInitSt MS MG,
        mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate n true) [] []
          (List.replicate s true) [] [] [] acc)
          (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩
      (some ⟨some (Sum.inr (Sum.inr MG.tm.main)), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate (t + n) true) [] []
          (List.replicate s true) [] [] [] acc)
          (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩)
      (t + 1) := by
  induction t generalizing n with
  | zero =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flPushN2) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_2, mkFStk_u2]; rfl)
  | succ t ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flPushN2), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate (t + 1) true) (List.replicate n true) [] []
            (List.replicate s true) [] [] [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl flPushN2), fInitSt MS MG,
          mkTwoStk (mkFStk [] u (List.replicate t true) (List.replicate (n + 1) true) [] []
            (List.replicate s true) [] [] [] acc)
            (fun _ => []) (update (fun _ => []) MG.tm.k₀ (gacc.map MG.inputAlphabet.symm))⟩ := by
      change some (TM2.stepAux (fProg MS MG flPushN2) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_2, mkFStk_3, mkFStk_u2, mkFStk_u3, List.replicate_succ]; rfl
    let h1 := evalsToInTime_step hstep (ih (n + 1))
    have heq : t + (n + 1) = (t + 1) + n := by omega
    rw [heq] at h1
    exact h1

private def flXorStep_evals (u acc y accRev : List Bool) (n s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flXorStep), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] accRev acc)
          (fun _ => []) (update (fun _ => []) MG.tm.k₁ (y.map MG.outputAlphabet.symm))⟩
      (some ⟨some (Sum.inl flDrainG), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] ((xorPad acc y).reverse ++ accRev) [])
          (fun _ => []) (update (fun _ => []) MG.tm.k₁ ((y.drop acc.length).map MG.outputAlphabet.symm))⟩)
      (acc.length + 1) := by
  induction acc generalizing y accRev with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flXorStep) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_10, mkFStk_u10, xorPad]; rfl)
  | cons a acc ih =>
    cases y with
    | nil =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flXorStep), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
              [] [] accRev (a :: acc))
              (fun _ => []) (update (fun _ => []) MG.tm.k₁ (([] : List Bool).map MG.outputAlphabet.symm))⟩ =
          some ⟨some (Sum.inl flXorStep), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
              [] [] ((a ^^ false) :: accRev) acc)
              (fun _ => []) (update (fun _ => []) MG.tm.k₁ (([] : List Bool).map MG.outputAlphabet.symm))⟩ := by
        change some (TM2.stepAux (fProg MS MG flXorStep) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update2,
          mkFStk_9, mkFStk_10, mkFStk_u9, mkFStk_u10]; rfl
      let h1 := evalsToInTime_step hstep (ih [] ((a ^^ false) :: accRev))
      have heq : (xorPad acc []).reverse ++ ((a ^^ false) :: accRev) =
          (xorPad (a :: acc) []).reverse ++ accRev := by simp [xorPad]
      have heq2 : ([] : List Bool).drop acc.length = ([] : List Bool).drop (a :: acc).length := by simp
      rw [heq, heq2] at h1
      exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)
    | cons b y =>
      have hstep : (fTM MS MG).step
          ⟨some (Sum.inl flXorStep), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
              [] [] accRev (a :: acc))
              (fun _ => []) (update (fun _ => []) MG.tm.k₁ ((b :: y).map MG.outputAlphabet.symm))⟩ =
          some ⟨some (Sum.inl flXorStep), fInitSt MS MG,
            mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
              [] [] ((a ^^ b) :: accRev) acc)
              (fun _ => []) (update (fun _ => []) MG.tm.k₁ (y.map MG.outputAlphabet.symm))⟩ := by
        change some (TM2.stepAux (fProg MS MG flXorStep) _ _) = _
        simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkTwoStk_update2,
          mkFStk_9, mkFStk_10, mkFStk_u9, mkFStk_u10]; rfl
      let h1 := evalsToInTime_step hstep (ih y ((a ^^ b) :: accRev))
      have heq : (xorPad acc y).reverse ++ ((a ^^ b) :: accRev) =
          (xorPad (a :: acc) (b :: y)).reverse ++ accRev := by simp [xorPad]
      have heq2 : y.drop acc.length = (b :: y).drop (a :: acc).length := by simp
      rw [heq, heq2] at h1
      exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flDrainG_evals (u y accRev : List Bool) (n s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flDrainG), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] accRev [])
          (fun _ => []) (update (fun _ => []) MG.tm.k₁ (y.map MG.outputAlphabet.symm))⟩
      (some ⟨some (Sum.inl flRestoreAcc), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] accRev [])
          (fun _ => []) (fun _ => [])⟩)
      (y.length + 1) := by
  induction y with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flDrainG) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_update2]; rfl)
  | cons b y ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flDrainG), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] accRev [])
            (fun _ => []) (update (fun _ => []) MG.tm.k₁ ((b :: y).map MG.outputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl flDrainG), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] accRev [])
            (fun _ => []) (update (fun _ => []) MG.tm.k₁ (y.map MG.outputAlphabet.symm))⟩ := by
      change some (TM2.stepAux (fProg MS MG flDrainG) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_update2, Function.update_self,
        Function.update_idem]; rfl
    exact evalsToInTime_mono (evalsToInTime_step hstep ih) (by simp only [List.length_cons]; omega)

private def flRestoreAcc_evals (u accRev acc : List Bool) (n s : ℕ) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flRestoreAcc), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] accRev acc)
          (fun _ => []) (fun _ => [])⟩
      (some ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] [] (accRev.reverse ++ acc))
          (fun _ => []) (fun _ => [])⟩)
      (accRev.length + 1) := by
  induction accRev generalizing acc with
  | nil =>
    exact evalsToInTime_single (by
      change some (TM2.stepAux (fProg MS MG flRestoreAcc) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH, mkFStk_9, mkFStk_u9]; rfl)
  | cons b accRev ih =>
    have hstep : (fTM MS MG).step
        ⟨some (Sum.inl flRestoreAcc), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] (b :: accRev) acc)
            (fun _ => []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl flRestoreAcc), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] accRev (b :: acc))
            (fun _ => []) (fun _ => [])⟩ := by
      change some (TM2.stepAux (fProg MS MG flRestoreAcc) _ _) = _
      simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkTwoStk_updateH,
        mkFStk_9, mkFStk_10, mkFStk_u9, mkFStk_u10]; rfl
    let h1 := evalsToInTime_step hstep (ih (b :: acc))
    have heq : accRev.reverse ++ (b :: acc) = (b :: accRev).reverse ++ acc := by simp
    rw [heq] at h1
    exact evalsToInTime_mono h1 (by simp only [List.length_cons]; omega)

private def flMainLoop_evals (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (L : ℕ) (hnL : n ≤ L)
    (u acc : List Bool) (hacc : acc.length = n) :
    EvalsToInTime (fTM MS MG).step
      ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
        mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
          [] [] [] acc)
          (fun _ => []) (fun _ => [])⟩
      (some (haltList (fTM MS MG) (xorLoopStep Gf n s acc u)))
      (u.length * (9 * L + 10 + (maxPush MG.tm + 1) * MG.time.eval (2 * L + 1)) + 4 * L + 6) :=
  if hsu : s ≤ u.length then by
    let stepB := 9 * L + 10 + (maxPush MG.tm + 1) * MG.time.eval (2 * L + 1)
    let h1 := flSliceChunk_ok MS MG u [] acc n s 0 hsu
    simp only [Nat.add_zero, List.append_nil] at h1
    let h2 := flRestoreS_evals MS MG (u.drop s) (u.take s).reverse acc n 0 s
    simp only [Nat.add_zero] at h2
    let h3 := flPushZ_evals MS MG (u.drop s) (u.take s).reverse [] acc n s
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
      List.map_nil, update_empty_self] at h3
    let h4 := flPushN1_evals MS MG (u.drop s) (false :: u.take s) acc n 0 s
    simp only [Nat.add_zero] at h4
    let h5 := flPushN2_evals MS MG (u.drop s) (List.replicate n true ++ (false :: u.take s)) acc n 0 s
    simp only [Nat.add_zero] at h5
    set arg := List.replicate n true ++ [false] ++ u.take s
    have harg_eq : List.replicate n true ++ (false :: u.take s) = arg := by
      simp [arg, List.append_assoc]
    rw [harg_eq] at h4 h5
    let h6 := runSub2 (HK := FK) (HΛ := FL) (Hσ := Fσ) (M₁ := MS) (M₂ := MG)
      fkIn fkOut flParseN flDrainS flXorStep (false, none) (fProg MS MG)
      (false, none) MS.tm.initialState
      (mkFStk [] (u.drop s) [] (List.replicate n true) [] [] (List.replicate s true) [] [] [] acc)
      (fun _ => []) arg
    let h7 := flXorStep_evals MS MG (u.drop s) acc (Gf arg) [] n s
    simp only [List.append_nil] at h7
    let h8 := flDrainG_evals MS MG (u.drop s) ((Gf arg).drop acc.length) (xorPad acc (Gf arg)).reverse n s
    let h9 := flRestoreAcc_evals MS MG (u.drop s) (xorPad acc (Gf arg)).reverse [] n s
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, xorPad_length] at h9
    let hrec := flMainLoop_evals n s hs hsn L hnL (u.drop s) (xorPad acc (Gf arg))
      (by rw [xorPad_length, hacc])
    have hxor_eq : xorLoopStep Gf n s acc u = xorLoopStep Gf n s (xorPad acc (Gf arg)) (u.drop s) := by
      conv_lhs => unfold xorLoopStep
      have hs0 : s ≠ 0 := by omega
      simp [hs0, hsu, arg]
    rw [hxor_eq]
    let hcomb := evalsToInTime_trans' h1 (evalsToInTime_trans' h2
      (evalsToInTime_trans' h3 (evalsToInTime_trans' h4
      (evalsToInTime_trans' h5 (evalsToInTime_trans' h6
      (evalsToInTime_trans' h7 (evalsToInTime_trans' h8
      (evalsToInTime_trans' h9 hrec))))))))
    refine evalsToInTime_mono hcomb ?_
    have htake_len : (u.take s).length = s := List.length_take_of_le hsu
    have harg_len : arg.length ≤ 2 * L + 1 := by
      simp only [arg, List.length_append, List.length_replicate, List.length_singleton, htake_len]
      omega
    have htimeG : MG.time.eval arg.length ≤ MG.time.eval (2 * L + 1) :=
      poly_eval_mono MG.time harg_len
    have hlenG : (Gf arg).length ≤ arg.length + maxPush MG.tm * MG.time.eval arg.length :=
      outLen_le MG arg
    have hdropG : ((Gf arg).drop acc.length).length ≤ (Gf arg).length := by simp
    have hmul_max : maxPush MG.tm * MG.time.eval arg.length ≤
        maxPush MG.tm * MG.time.eval (2 * L + 1) :=
      Nat.mul_le_mul_left _ htimeG
    have hdrop_u : (u.drop s).length + 1 ≤ u.length := by
      simp only [List.length_drop]; omega
    have hstep_mul : (u.drop s).length * stepB + stepB ≤ u.length * stepB := by
      calc (u.drop s).length * stepB + stepB = ((u.drop s).length + 1) * stepB := by ring
        _ ≤ u.length * stepB := Nat.mul_le_mul_right _ hdrop_u
    have hstep_expand : stepB = 9 * L + 10 + maxPush MG.tm * MG.time.eval (2 * L + 1) +
        MG.time.eval (2 * L + 1) := by dsimp [stepB]; ring
    have hmp : (u.drop s).length * (9 * L + 10 + (maxPush MG.tm + 1) * MG.time.eval (2 * L + 1)) =
        (u.drop s).length * stepB := rfl
    change _ ≤ u.length * stepB + 4 * L + 6
    omega
  else by
    have hus : u.length < s := by omega
    let h1 := flSliceChunk_fail MS MG u [] acc n s 0 hus
    simp only [Nat.add_zero, List.append_nil] at h1
    let h2 := flAbortZ_evals MS MG u.reverse n (s - u.length - 1) (u.length + 1) acc
    simp only [List.length_reverse] at h2
    let h3 := flCleanTmpS_evals MS MG n (s - u.length - 1) (u.length + 1) acc
    let h4 := flCleanU_evals MS MG [] n (s - u.length - 1) acc
    simp only [List.length_nil] at h4
    let h5 := flCleanS_evals MS MG n (s - u.length - 1) acc
    let h6 := flCleanN_evals MS MG n acc
    have hxor_eq : xorLoopStep Gf n s acc u = acc := by
      conv_lhs => unfold xorLoopStep
      have hs0 : s ≠ 0 := by omega
      simp [hs0, hsu]
    rw [hxor_eq]
    exact evalsToInTime_mono
      (evalsToInTime_trans' h1 (evalsToInTime_trans' h2
        (evalsToInTime_trans' h3 (evalsToInTime_trans' h4
        (evalsToInTime_trans' h5 h6)))))
      (by omega)
termination_by u.length
decreasing_by simp only [List.length_drop]; omega

private noncomputable def fTimePoly : Polynomial ℕ :=
  let B := Polynomial.X + Polynomial.C (maxPush MS.tm) * MS.time
  let TG := MG.time.comp (Polynomial.C 2 * Polynomial.X + 1)
  let stepP := Polynomial.C 9 * Polynomial.X + Polynomial.C 10 +
    Polynomial.C (maxPush MG.tm + 1) * TG
  Polynomial.C 10 * Polynomial.X + MS.time +
    B * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
    Polynomial.X * stepP + Polynomial.C 20

private noncomputable def fComputable :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (FfFun Sf Gf) where
  tm := fTM MS MG
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := fTimePoly MS MG
  outputsFun x := by
    refine twoSubTM_outputs fkIn fkOut flParseN flDrainS flXorStep (false, none) (fProg MS MG)
      x (FfFun Sf Gf x) ((fTimePoly MS MG).eval x.length) ?_
    rw [update_empty_fkIn]
    set L := x.length
    set p := splitTruePrefix x
    set n := p.1
    set u := p.2
    have hnu : n + u.length ≤ L := splitTruePrefix_len x
    have hnL : n ≤ L := by omega
    have huL : u.length ≤ L := by omega
    let h1 := flParseN_evals MS MG x 0
    simp only [List.replicate_zero, List.map_nil, update_empty_self, Nat.add_zero] at h1
    have h2 : (fTM MS MG).step
        ⟨some (Sum.inl flCallS), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ =
        some ⟨some (Sum.inr (Sum.inl MS.tm.main)), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
            [] [] [] [] [] (List.replicate n false))
            (update (fun _ => []) MS.tm.k₀ ((List.replicate n true).map MS.inputAlphabet.symm))
            (fun _ => [])⟩ := rfl
    let h3 := runSub1 (HK := FK) (HΛ := FL) (Hσ := Fσ) (M₁ := MS) (M₂ := MG)
      fkIn fkOut flParseN flDrainS flXorStep (false, none) (fProg MS MG)
      (false, none) MG.tm.initialState
      (mkFStk [] u [] (List.replicate n true) (List.replicate n true)
        [] [] [] [] [] (List.replicate n false))
      (fun _ => []) (List.replicate n true)
    simp only [List.length_replicate] at h3
    let h4 := flDrainS_evals MS MG u (Sf (List.replicate n true)) [] n
    simp only [List.append_nil] at h4
    let h5 := flHorner_evals MS MG u n (Sf (List.replicate n true)).reverse 0 (Nat.zero_le n)
    simp only [Nat.sub_zero, List.length_reverse] at h5
    set s := hornerCap n (Sf (List.replicate n true)).reverse 0
    have hsle : s ≤ n := hornerCap_le n (Sf (List.replicate n true)).reverse 0 (Nat.zero_le n)
    let h6 := flClearRem_evals MS MG u n (n - s) s
    set stepB := 9 * L + 10 + (maxPush MG.tm + 1) * MG.time.eval (2 * L + 1)
    let hLoopToEnd : EvalsToInTime (fTM MS MG).step
        ⟨some (Sum.inl flLoopCheck), fInitSt MS MG,
          mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate s true)
            [] [] [] (List.replicate n false))
            (fun _ => []) (fun _ => [])⟩
        (some (haltList (fTM MS MG) (FfFun Sf Gf x)))
        (u.length * stepB + 4 * L + 7) := by
      have hff : FfFun Sf Gf x = xorLoopStep Gf n s (List.replicate n false) u := rfl
      rw [hff]
      cases hs_eq : s with
      | zero =>
        have hchk : (fTM MS MG).step
            ⟨some (Sum.inl flLoopCheck), fInitSt MS MG,
              mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate 0 true)
                [] [] [] (List.replicate n false))
                (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl flCleanU), fInitSt MS MG,
              mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] []
                [] [] [] (List.replicate n false))
                (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (fProg MS MG flLoopCheck) _ _) = _
          simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkFStk_6]; rfl
        let hc1 := flCleanU_evals MS MG u n 0 (List.replicate n false)
        let hc2 := flCleanS_evals MS MG n 0 (List.replicate n false)
        let hc3 := flCleanN_evals MS MG n (List.replicate n false)
        have hxor0 : xorLoopStep Gf n 0 (List.replicate n false) u = List.replicate n false := by
          unfold xorLoopStep; simp
        rw [hxor0]
        exact evalsToInTime_mono
          (evalsToInTime_step hchk (evalsToInTime_trans' hc1 (evalsToInTime_trans' hc2 hc3)))
          (by omega)
      | succ s' =>
        have hs1 : 1 ≤ s' + 1 := by omega
        have hchk : (fTM MS MG).step
            ⟨some (Sum.inl flLoopCheck), fInitSt MS MG,
              mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate (s' + 1) true)
                [] [] [] (List.replicate n false))
                (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl flSliceChunk), fInitSt MS MG,
              mkTwoStk (mkFStk [] u [] (List.replicate n true) [] [] (List.replicate (s' + 1) true)
                [] [] [] (List.replicate n false))
                (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (fProg MS MG flLoopCheck) _ _) = _
          simp [fProg, fInitSt, TM2.stepAux, mkTwoStk, mkFStk_6, List.replicate_succ]; rfl
        let hml := flMainLoop_evals MS MG n (s' + 1) hs1 (by omega) L hnL u (List.replicate n false) (by simp)
        have hmp : u.length * (9 * L + 10 + (maxPush MG.tm + 1) * MG.time.eval (2 * L + 1)) =
            u.length * stepB := rfl
        exact evalsToInTime_mono (evalsToInTime_step hchk hml) (by omega)
    let hfull := evalsToInTime_trans' h1 (evalsToInTime_step h2
      (evalsToInTime_trans' h3 (evalsToInTime_trans' h4
      (evalsToInTime_trans' h5 (evalsToInTime_trans' h6 hLoopToEnd)))))
    refine evalsToInTime_mono hfull ?_
    have htimeS : MS.time.eval n ≤ MS.time.eval L := poly_eval_mono MS.time hnL
    have hlenS : (Sf (List.replicate n true)).length ≤
        L + maxPush MS.tm * MS.time.eval L := by
      have h0 := outLen_le MS (List.replicate n true)
      simp only [List.length_replicate] at h0
      have hm := Nat.mul_le_mul_left (maxPush MS.tm) htimeS
      omega
    have hmulS : (Sf (List.replicate n true)).length * (2 * n + 3) +
        (Sf (List.replicate n true)).length ≤
        (L + maxPush MS.tm * MS.time.eval L) * (2 * L + 4) := by
      calc (Sf (List.replicate n true)).length * (2 * n + 3) +
            (Sf (List.replicate n true)).length
          = (Sf (List.replicate n true)).length * (2 * n + 4) := by ring
        _ ≤ (Sf (List.replicate n true)).length * (2 * L + 4) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ (L + maxPush MS.tm * MS.time.eval L) * (2 * L + 4) :=
            Nat.mul_le_mul_right _ hlenS
    have huStep : u.length * stepB ≤ L * stepB := Nat.mul_le_mul_right _ huL
    have hcomp : (MG.time.comp (Polynomial.C 2 * Polynomial.X + 1)).eval L =
        MG.time.eval (2 * L + 1) := by
      simp [Polynomial.eval_comp]
    simp only [fTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hcomp]
    change _ ≤ 10 * L + MS.time.eval L +
      (L + maxPush MS.tm * MS.time.eval L) * (2 * L + 4) +
      L * stepB + 20
    omega

private lemma polyTime_FfFun (hFinS : ∀ k, Finite (MS.tm.Γ k)) (hFinG : ∀ k, Finite (MG.tm.Γ k)) :
    PolyTimeFun (FfFun Sf Gf) :=
  ⟨fComputable MS MG, twoSubTM_finite_Γ hFinS hFinG _ _ _ _ _ _ _⟩

end FMachine

end OMA.P_prg_from_hsg_R1_H2

theorem OMA.solution : OMA.R_prg_from_hsg_R1.H2 := by
  intro s G Sf Gf hSf hGf hspec
  obtain ⟨MS, hFinS⟩ := hSf
  obtain ⟨MG, hFinG⟩ := hGf
  refine ⟨OMA.P_prg_from_hsg_R1_H2.RfFun Sf, OMA.P_prg_from_hsg_R1_H2.FfFun Sf Gf,
    OMA.P_prg_from_hsg_R1_H2.polyTime_RfFun MS MG hFinS hFinG,
    OMA.P_prg_from_hsg_R1_H2.polyTime_FfFun MS MG hFinS hFinG, ?_⟩
  intro n hn
  obtain ⟨hs1, hsn, hSval, hGval⟩ := hspec n hn
  have hs0 : s n ≠ 0 := by omega
  have hhorner : OMA.P_prg_from_hsg_R1_H2.hornerCap n (Sf (List.replicate n true)).reverse 0 = s n := by
    rw [hSval]
    exact OMA.P_prg_from_hsg_R1_H2.hornerCap_bits (le_of_lt hsn)
  refine ⟨?_, ?_⟩
  · unfold OMA.P_prg_from_hsg_R1_H2.RfFun
    simp only [List.length_replicate, hhorner, hs0, ↓reduceIte]
  · intro u
    unfold OMA.P_prg_from_hsg_R1_H2.FfFun
    rw [OMA.P_prg_from_hsg_R1_H2.splitTruePrefix_valid]
    dsimp only
    rw [hhorner]
    have hrep : List.replicate n false = List.ofFn (fun _ : Fin n => false) := by
      apply List.ext_getElem <;> simp
    rw [hrep]
    exact OMA.P_prg_from_hsg_R1_H2.xorLoopStep_eq_fold hs1 (G n) Gf hGval ((n - 1) / s n)
      (fun _ => false) u
