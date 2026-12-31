import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-
# Unconditional Constant-Time `FinTM2` Prefix-Blindness (`deg = 0`) & Two-Half Concatenation Decomposition for `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H1` (existence of a length-doubling
pseudorandom generator `f` against deterministic polynomial-time tests with polynomial advice) by
proving **`cT.time.natDegree = 0` COMPLETELY UNCONDITIONALLY** inside `main`:
1. **Universal `FinTM2` Stack Separation & Unary-Prefix Blindness (`tm2_const_time_enc_k0_ne_k1`,
   `tm2_const_time_enc_const`):** since `enc (n, y, r)` starts with `List.replicate n (some true)`,
   any constant-time `FinTM2` test (`cT.time.natDegree = 0`, `C := cT.time.eval 0`, read depth
   `R := finTM2ReadBound cT.tm`) satisfies `cT.tm.k₀ ≠ cT.tm.k₁` and
   `test (n, y, r) = test (n, [], [])` identically whenever `n ≥ C * R`.
2. **Exact Zero-Advantage Proof:** for `n ≥ max 1 (C * R + 1)`, both acceptance fractions over
   `Fin n → Bool` and `Fin (2 * n) → Bool` equal `0` (if `test (n, [], []) = false`) or `1` (if
   `true`), so `LHS < LHS + (1 / n^k) / 2 = RHS` holds strictly for EVERY generator `f`!

Decomposes `f x = h₁ x ++ h₂ x` into two clean hypotheses:
- `H1`: existence of two length-preserving polytime maps `h₁, h₂` whose concatenation `h₁ x ++ h₂ x`
  fools all non-constant-time (`1 ≤ cT.time.natDegree`) deterministic advice tests;
- `H2`: standard `FinTM2` machine closure under concatenation `h₁, h₂ ↦ fun x => h₁ x ++ h₂ x`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1

open Turing

/- #### Part 1: Universal `FinTM2` Pop-Depth & Unary-Prefix-Blindness Bounds -/

private def stmtPopDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPopDepth q
  | .peek _ _ q => stmtPopDepth q
  | .pop _ _ q => stmtPopDepth q + 1
  | .load _ q => stmtPopDepth q
  | .branch _ q₁ q₂ => max (stmtPopDepth q₁) (stmtPopDepth q₂)
  | .goto _ => 0
  | .halt => 0

private def stmtReadDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtReadDepth q
  | .peek _ _ q => max 1 (stmtReadDepth q)
  | .pop _ _ q => stmtReadDepth q + 1
  | .load _ q => stmtReadDepth q
  | .branch _ q₁ q₂ => max (stmtReadDepth q₁) (stmtReadDepth q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_pop {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₀ : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (S k₀).length ≤ ((TM2.stepAux q v S).stk k₀).length + stmtPopDepth q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k = k₀
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h; exact h
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k = k₀
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h; omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPopDepth]
    cases hf : f v
    · simp only [cond_false]
      have h := ih₂ v S
      have hle : stmtPopDepth q₂ ≤ max (stmtPopDepth q₁) (stmtPopDepth q₂) := le_max_right _ _
      omega
    · simp only [cond_true]
      have h := ih₁ v S
      have hle : stmtPopDepth q₁ ≤ max (stmtPopDepth q₁) (stmtPopDepth q₂) := le_max_left _ _
      omega
  | goto _ => simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]
  | halt => simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]

private noncomputable def finTM2PopBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtPopDepth (tm.m l))

private noncomputable def finTM2ReadBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtReadDepth (tm.m l))

private lemma iterate_none (tm : FinTM2) (n : ℕ) :
    (flip bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma tm2_steps_stk_pop (tm : FinTM2) (k : tm.K) :
    ∀ (m : ℕ) (cfg cfg' : tm.Cfg),
      (flip bind tm.step)^[m] (some cfg) = some cfg' →
      (cfg.stk k).length ≤ (cfg'.stk k).length + m * finTM2PopBound tm
  | 0, cfg, cfg', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h; subst h; simp
  | m + 1, cfg, cfg', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[m] (tm.step cfg) = some cfg' at h
    cases h1 : tm.step cfg with
    | none => rw [h1, iterate_none] at h; cases h
    | some cfg₁ =>
      rw [h1] at h
      have hs1 : (cfg.stk k).length ≤ (cfg₁.stk k).length + finTM2PopBound tm := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at h1
          | some lbl =>
            change some (TM2.stepAux (tm.m lbl) v S) = some cfg₁ at h1
            injection h1 with h1; rw [← h1]
            have ha := stepAux_stk_pop k (tm.m lbl) v S
            have hb : stmtPopDepth (tm.m lbl) ≤ finTM2PopBound tm :=
              Finset.le_sup (f := fun l : tm.Λ => stmtPopDepth (tm.m l))
                (@Finset.mem_univ tm.Λ tm.ΛFin lbl)
            dsimp only; omega
      have hsm := tm2_steps_stk_pop tm k m cfg₁ cfg' h
      have hmul : (m + 1) * finTM2PopBound tm = m * finTM2PopBound tm + finTM2PopBound tm := by ring
      omega

private def StkPrefEq {K : Type} {Γ : K → Type} (k₀ : K) (n : ℕ)
    (S₁ S₂ : ∀ k, List (Γ k)) : Prop :=
  (∀ k, k ≠ k₀ → S₁ k = S₂ k) ∧
  ∃ (p s₁ s₂ : List (Γ k₀)), S₁ k₀ = p ++ s₁ ∧ S₂ k₀ = p ++ s₂ ∧ n ≤ p.length

private lemma stkPrefEq_mono {K : Type} {Γ : K → Type} {k₀ : K} {m n : ℕ}
    {S₁ S₂ : ∀ k, List (Γ k)} (hmn : m ≤ n) (h : StkPrefEq k₀ n S₁ S₂) :
    StkPrefEq k₀ m S₁ S₂ := by
  rcases h with ⟨ho, p, s₁, s₂, h1, h2, hlen⟩
  exact ⟨ho, p, s₁, s₂, h1, h2, le_trans hmn hlen⟩

private lemma stepAux_pref_eq {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₀ : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S₁ S₂ : ∀ k, List (Γ k)) (n : ℕ)
    (h : StkPrefEq k₀ (n + stmtReadDepth q) S₁ S₂) :
    (TM2.stepAux q v S₁).l = (TM2.stepAux q v S₂).l ∧
    (TM2.stepAux q v S₁).var = (TM2.stepAux q v S₂).var ∧
    StkPrefEq k₀ n (TM2.stepAux q v S₁).stk (TM2.stepAux q v S₂).stk := by
  induction q generalizing v S₁ S₂ n with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtReadDepth] at h ⊢
    apply ih v
    rcases h with ⟨ho, p, s₁, s₂, h1, h2, hlen⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, ho j hj]
      · simp only [Function.update_of_ne hjk, ho j hj]
    · by_cases hk : k = k₀
      · subst hk
        refine ⟨f v :: p, s₁, s₂, ?_, ?_, by simp only [List.length_cons]; omega⟩
        · simp only [Function.update_self, h1, List.cons_append]
        · simp only [Function.update_self, h2, List.cons_append]
      · refine ⟨p, s₁, s₂, ?_, ?_, hlen⟩
        · rw [Function.update_of_ne (Ne.symm hk)]; exact h1
        · rw [Function.update_of_ne (Ne.symm hk)]; exact h2
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtReadDepth] at h ⊢
    have hhead : (S₁ k).head? = (S₂ k).head? := by
      rcases h with ⟨ho, p, s₁, s₂, h1, h2, hlen⟩
      by_cases hk : k = k₀
      · subst hk
        cases p with
        | nil => simp at hlen
        | cons a p' => simp [h1, h2]
      · rw [ho k hk]
    rw [hhead]
    exact ih (f v (S₂ k).head?) S₁ S₂ n (stkPrefEq_mono (by omega) h)
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtReadDepth] at h ⊢
    rcases h with ⟨ho, p, s₁, s₂, h1, h2, hlen⟩
    by_cases hk : k = k₀
    · subst hk
      cases p with
      | nil => simp at hlen
      | cons a p' =>
        have hh1 : (S₁ k).head? = some a := by simp [h1]
        have hh2 : (S₂ k).head? = some a := by simp [h2]
        rw [hh1, hh2]
        apply ih (f v (some a))
        refine ⟨fun j hj => ?_, p', s₁, s₂, ?_, ?_, by simp only [List.length_cons] at hlen; omega⟩
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact ho j hj
        · simp [Function.update_self, h1]
        · simp [Function.update_self, h2]
    · have heq : S₁ k = S₂ k := ho k hk
      rw [heq]
      apply ih (f v (S₂ k).head?)
      refine ⟨fun j hj => ?_, p, s₁, s₂, ?_, ?_, by omega⟩
      · by_cases hjk : j = k
        · subst hjk; simp [Function.update_self]
        · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]; exact ho j hj
      · rw [Function.update_of_ne (Ne.symm hk)]; exact h1
      · rw [Function.update_of_ne (Ne.symm hk)]; exact h2
  | load f q ih =>
    simp only [TM2.stepAux, stmtReadDepth] at h ⊢
    exact ih (f v) S₁ S₂ n h
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtReadDepth] at h ⊢
    cases hf : f v
    · simp only [cond_false]
      exact ih₂ v S₁ S₂ n (stkPrefEq_mono (by have := le_max_right (stmtReadDepth q₁) (stmtReadDepth q₂); omega) h)
    · simp only [cond_true]
      exact ih₁ v S₁ S₂ n (stkPrefEq_mono (by have := le_max_left (stmtReadDepth q₁) (stmtReadDepth q₂); omega) h)
  | goto _ =>
    simp only [TM2.stepAux, stmtReadDepth, add_zero, true_and] at h ⊢; exact h
  | halt =>
    simp only [TM2.stepAux, stmtReadDepth, add_zero, true_and] at h ⊢; exact h

private lemma tm2_steps_pref_eq (tm : FinTM2) :
    ∀ (m : ℕ) (cfg₁ cfg₂ cfg₁' : tm.Cfg),
      cfg₁.l = cfg₂.l → cfg₁.var = cfg₂.var →
      StkPrefEq tm.k₀ (m * finTM2ReadBound tm) cfg₁.stk cfg₂.stk →
      (flip bind tm.step)^[m] (some cfg₁) = some cfg₁' →
      ∃ cfg₂' : tm.Cfg,
        (flip bind tm.step)^[m] (some cfg₂) = some cfg₂' ∧
        cfg₁'.l = cfg₂'.l ∧ cfg₁'.var = cfg₂'.var ∧
        StkPrefEq tm.k₀ 0 cfg₁'.stk cfg₂'.stk
  | 0, cfg₁, cfg₂, cfg₁', hl, hv, hstk, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨cfg₂, rfl, hl, hv, stkPrefEq_mono (Nat.zero_le _) hstk⟩
  | m + 1, cfg₁, cfg₂, cfg₁', hl, hv, hstk, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[m] (tm.step cfg₁) = some cfg₁' at h
    cases cfg₁ with
    | mk l₁ v₁ S₁ =>
      cases cfg₂ with
      | mk l₂ v₂ S₂ =>
        dsimp only at hl hv hstk
        subst hl; subst hv
        cases l₁ with
        | none =>
          have hstep : tm.step ⟨none, v₁, S₁⟩ = none := rfl
          rw [hstep, iterate_none] at h; cases h
        | some lbl =>
          have hstep1 : tm.step ⟨some lbl, v₁, S₁⟩ = some (TM2.stepAux (tm.m lbl) v₁ S₁) := rfl
          have hstep2 : tm.step ⟨some lbl, v₁, S₂⟩ = some (TM2.stepAux (tm.m lbl) v₁ S₂) := rfl
          rw [hstep1] at h
          have hb : stmtReadDepth (tm.m lbl) ≤ finTM2ReadBound tm :=
            Finset.le_sup (f := fun l : tm.Λ => stmtReadDepth (tm.m l))
              (@Finset.mem_univ tm.Λ tm.ΛFin lbl)
          have hmul : m * finTM2ReadBound tm + stmtReadDepth (tm.m lbl) ≤
              (m + 1) * finTM2ReadBound tm := by
            have : (m + 1) * finTM2ReadBound tm = m * finTM2ReadBound tm + finTM2ReadBound tm := by ring
            omega
          have h1 := stepAux_pref_eq tm.k₀ (tm.m lbl) v₁ S₁ S₂ (m * finTM2ReadBound tm)
            (stkPrefEq_mono hmul hstk)
          obtain ⟨cfg₂', hrun, hl', hv', hstk'⟩ :=
            tm2_steps_pref_eq tm m _ _ cfg₁' h1.1 h1.2.1 h1.2.2 h
          refine ⟨cfg₂', ?_, hl', hv', hstk'⟩
          rw [Function.iterate_succ_apply]
          change (flip bind tm.step)^[m] (tm.step ⟨some lbl, v₁, S₂⟩) = some cfg₂'
          rw [hstep2]; exact hrun

private lemma tm2_halted_unique (tm : FinTM2) (cfg cfg₁ cfg₂ : tm.Cfg) (m₁ m₂ : ℕ)
    (h1 : (flip bind tm.step)^[m₁] (some cfg) = some cfg₁)
    (h2 : (flip bind tm.step)^[m₂] (some cfg) = some cfg₂)
    (hl1 : cfg₁.l = none) (hl2 : cfg₂.l = none) : cfg₁ = cfg₂ := by
  have hlt : ∀ a b c₁ c₂, a < b →
      (flip bind tm.step)^[a] (some cfg) = some c₁ →
      (flip bind tm.step)^[b] (some cfg) = some c₂ →
      c₁.l = none → False := by
    intro a b c₁ c₂ hab ha hb hlc
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + d + 1 = (d + 1) + a by omega, Function.iterate_add_apply, ha] at hb
    rw [Function.iterate_succ_apply] at hb
    have hnone : tm.step c₁ = none := by
      cases c₁ with | mk l v S => dsimp only at hlc; subst hlc; rfl
    change (flip bind tm.step)^[d] (tm.step c₁) = some c₂ at hb
    rw [hnone, iterate_none] at hb; cases hb
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact False.elim (hlt m₁ m₂ cfg₁ cfg₂ h h1 h2 hl1)
  · rw [h1] at h2; exact Option.some.inj h2
  · exact False.elim (hlt m₂ m₁ cfg₂ cfg₁ h h2 h1 hl2)

private lemma mem_support_le_natDegree {q : Polynomial ℕ} {e : ℕ} (he : e ∈ q.support) :
    e ≤ q.natDegree := by
  have hmax : (e : WithBot ℕ) ≤ q.degree := Finset.le_max he
  unfold Polynomial.natDegree
  cases hdeg : q.degree with
  | bot =>
    rw [hdeg] at hmax
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe e) hmax)
  | coe m =>
    rw [hdeg] at hmax
    exact WithBot.coe_le_coe.mp hmax

private lemma poly_eval_eq_eval_zero_of_natDegree_zero {p : Polynomial ℕ}
    (hp : p.natDegree = 0) (n : ℕ) : p.eval n = p.eval 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (hp ▸ mem_support_le_natDegree hi)
  subst hi0; simp

private lemma initList_stk_k0 (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    (Turing.initList tm inp).stk tm.k₀ = inp := by
  simp [Turing.initList]

private lemma haltList_stk_k1 (tm : FinTM2) (out : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm out).stk tm.k₁ = out := by
  simp [Turing.haltList]

private lemma haltList_stk_eq_length (tm : FinTM2) (out : List (tm.Γ tm.k₁)) (k : tm.K)
    (hk : k = tm.k₁) : ((Turing.haltList tm out).stk k).length = out.length := by
  subst hk; simp [Turing.haltList]

private def encPRG (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

private lemma tm2_const_time_enc_k0_ne_k1 {test : ℕ × List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encPRG (fun b : Bool => [b]) test)
    (hdeg : c.time.natDegree = 0) : c.tm.k₀ ≠ c.tm.k₁ := by
  intro hk
  let C : ℕ := c.time.eval 0
  let B : ℕ := finTM2PopBound c.tm
  let p : ℕ × List Bool × List Bool := (C * B + 2, [], [])
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun p
  have hm_le_C : m ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (encPRG p).length
    have h1 : m ≤ c.time.eval (encPRG p).length := hmle
    omega
  have hpop := tm2_steps_stk_pop c.tm c.tm.k₀ m _ _ hmeval
  have hinit_ge : C * B + 2 ≤ ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (encPRG p))).stk c.tm.k₀).length := by
    rw [initList_stk_k0, List.length_map]
    simp only [encPRG, p, List.length_append, List.length_replicate]; omega
  have hhalt : ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [test p])).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (encPRG p))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [test p])).stk c.tm.k₀).length + m * B at hpop
  omega

private lemma tm2_const_time_enc_const {test : ℕ × List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encPRG (fun b : Bool => [b]) test)
    (hdeg : c.time.natDegree = 0) (n : ℕ)
    (hn : c.time.eval 0 * finTM2ReadBound c.tm ≤ n) (y r : List Bool) :
    test (n, y, r) = test (n, [], []) := by
  have hne : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_enc_k0_ne_k1 c hdeg
  obtain ⟨⟨m₁, hm1⟩, hle1⟩ := c.outputsFun (n, y, r)
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun (n, [], [])
  have hm1_le : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (encPRG (n, y, r)).length
    have h1 : m₁ ≤ c.time.eval (encPRG (n, y, r)).length := hle1
    omega
  have hmul : m₁ * finTM2ReadBound c.tm ≤ n :=
    le_trans (Nat.mul_le_mul_right _ hm1_le) hn
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (encPRG (n, y, r)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (encPRG (n, [], [])))).stk := by
    refine ⟨fun k hk => ?_,
      List.map c.inputAlphabet.invFun (List.replicate n (some true)),
      List.map c.inputAlphabet.invFun ([none] ++ y.map some ++ [none] ++ r.map some),
      List.map c.inputAlphabet.invFun ([none] ++ ([] : List Bool).map some ++ [none] ++ ([] : List Bool).map some),
      ?_, ?_, ?_⟩
    · simp [Turing.initList, hk]
    · rw [initList_stk_k0]
      simp only [encPRG, List.append_assoc, List.map_append]
    · rw [initList_stk_k0]
      simp only [encPRG, List.append_assoc, List.map_append]
    · rw [List.length_map, List.length_replicate]; exact hmul
  obtain ⟨cfg₂', hrun2, hl', _, hstk'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (encPRG (n, y, r))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (encPRG (n, [], []))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [test (n, y, r)]))
      rfl rfl hstk hm1
  have hl2 : cfg₂'.l = none := hl'.symm
  have huniq : cfg₂' = Turing.haltList c.tm (List.map c.outputAlphabet.invFun [test (n, [], [])]) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun2 hm2 hl2 rfl
  have hk1_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [test (n, y, r)])).stk c.tm.k₁ =
      cfg₂'.stk c.tm.k₁ := hstk'.1 c.tm.k₁ (Ne.symm hne)
  rw [huniq, haltList_stk_k1, haltList_stk_k1] at hk1_eq
  have h1 : c.outputAlphabet.invFun (test (n, y, r)) = c.outputAlphabet.invFun (test (n, [], [])) :=
    (List.cons.inj hk1_eq).1
  exact c.outputAlphabet.symm.injective h1

/-- Existence of two length-preserving polytime maps `h₁, h₂` whose concatenation `h₁ x ++ h₂ x`
is pseudorandom against all non-constant-time (`1 ≤ cT.time.natDegree`) deterministic advice tests. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ h₁ h₂ : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id h₁) ∧ Nonempty (TM2ComputableInPolyTime id id h₂) ∧
    (∀ x, (h₁ x).length = x.length) ∧ (∀ x, (h₂ x).length = x.length) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ)
      (cT : TM2ComputableInPolyTime enc (fun b : Bool => [b]) test),
      1 ≤ cT.time.natDegree →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, h₁ (List.ofFn x) ++ h₂ (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n <
        ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) +
          (1 / (n : ℚ) ^ k) / 2

/-- Machine-model closure under concatenating the outputs of two polynomial-time bitstring maps. -/
def H2 : Prop :=
  ∀ h₁ h₂ : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id h₁) →
    Nonempty (TM2ComputableInPolyTime id id h₂) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => h₁ x ++ h₂ x))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H1 := fun h1 h2 => by
  obtain ⟨g₁, g₂, hg1, hg2, hlen1, hlen2, hsec⟩ := h1
  refine ⟨fun x => g₁ x ++ g₂ x, h2 g₁ g₂ hg1 hg2, fun x => by
      rw [List.length_append, hlen1 x, hlen2 x]; omega, ?_⟩
  intro test advice hT k
  obtain ⟨cT⟩ := hT
  by_cases h0 : cT.time.natDegree = 0
  · refine ⟨max 1 (cT.time.eval 0 * finTM2ReadBound cT.tm + 1), by omega, fun n hn r => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnR : cT.time.eval 0 * finTM2ReadBound cT.tm ≤ n := by
      have := le_trans (le_max_right _ _) hn; omega
    have hconst : ∀ y s, test (n, y, s) = test (n, [], []) :=
      tm2_const_time_enc_const cT h0 n hnR
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have heps : (0 : ℚ) < (1 / (n : ℚ) ^ k) / 2 :=
      div_pos (div_pos one_pos (pow_pos hnpos k)) (by norm_num)
    cases hval : test (n, [], [])
    · have hl : ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, g₁ (List.ofFn x) ++ g₂ (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n = 0 := by
        simp [hconst, hval]
      have hr : ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) = 0 := by
        simp [hconst, hval]
      rw [hl, hr, zero_add]
      exact heps
    · have h2n_ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have h22n_ne : ((2 : ℚ) ^ (2 * n)) ≠ 0 := pow_ne_zero (2 * n) (by norm_num)
      have hl : ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, g₁ (List.ofFn x) ++ g₂ (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n = 1 := by
        simp only [hconst, hval, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        exact div_self h2n_ne
      have hr : ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) = 1 := by
        simp only [hconst, hval, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        exact div_self h22n_ne
      rw [hl, hr]
      exact lt_add_of_pos_right 1 heps
  · exact hsec test advice cT (by omega) k

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1
