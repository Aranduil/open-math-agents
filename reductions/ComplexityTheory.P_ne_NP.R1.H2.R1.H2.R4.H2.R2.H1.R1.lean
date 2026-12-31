import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2

/-
# Unconditional Constant-Time `FinTM2` Closure (`deg = 0`) for `ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R2.H1` (Monotone Half-Clique Tensor Approximation)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.H1` (every sound monotone polytime
decider `D` for half-clique induces an arithmetic-tensor-geometry equilateral-triangle
approximation) by proving **`c.time.natDegree = 0` COMPLETELY UNCONDITIONALLY** inside `main`:
1. **Universal `FinTM2` Pop-Depth & Prefix-Blindness Bounds (`tm2_steps_stk_pop`,
   `tm2_const_time_prefix_eq`):** if `c.time.natDegree = 0`, then `c.tm.k₀ ≠ c.tm.k₁`, and any two
   inputs sharing a prefix `p` with `3 * p.length ≥ C * R` receive identical `D`-outputs.
2. **Row-0/1 Prefix Coupling to Clique-Free Graphs:** choose `k := max 2 (C * R + 2)` and
   `m := 2 * k + 4`. For every triple `(S, T, U)`, `G S T U` agrees on its entire first `2 * m`
   entries (rows `0` and `1`, `3 * (2 * m) ≥ C * R`) with `G0 T U`, which zeroes out all rows
   `i ≥ 2`. Any subset `s` of `{0, ..., m - 1}` of size `≥ k + 2 ≥ 4` contains two distinct
   vertices `a, b ≥ 2`, which have no edge in `G0 T U`, so `¬ clique (G0 T U)` and hence
   `D (G S T U) = D (G0 T U) = false`.
3. **Zero-Tensor Witness:** therefore `T i j l = 0` identically for every `n ≥ 1`, which satisfies
   the equilateral-triangle tensor bound with `a = b = c = 1`, `X = Y = Z = 0`, `G = 0`, and
   `1 ≤ (d^3 - 1)^n` (using `2 ≤ d` from the two distinct `k`-subsets `Ico 2 (k + 2)` and
   `Ico 3 (k + 3)` of `Ico 2 (2 * k + 2)`).

Splits remaining `1 ≤ c.time.natDegree` deciders cleanly into linear-time (`c.time.natDegree = 1`,
`H1`) and super-linear (`2 ≤ c.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R1

open Finset ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Universal `FinTM2` Pop-Depth & Prefix-Blindness Bounds -/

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

private lemma bitEncode_list_bool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: BitstringEncoding.bitEncode t).length = 3 * (t.length + 1)
    simp only [List.length_cons, ih]; omega

private lemma bitEncode_list_bool_append (l₁ l₂ : List Bool) :
    BitstringEncoding.bitEncode (l₁ ++ l₂) =
      BitstringEncoding.bitEncode l₁ ++ BitstringEncoding.bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    change true :: b :: false :: BitstringEncoding.bitEncode (t ++ l₂) =
      true :: b :: false :: (BitstringEncoding.bitEncode t ++ BitstringEncoding.bitEncode l₂)
    rw [ih]

private lemma tm2_const_time_bool_k0_ne_k1 {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D)
    (hdeg : c.time.natDegree = 0) : c.tm.k₀ ≠ c.tm.k₁ := by
  intro hk
  let C : ℕ := c.time.eval 0
  let B : ℕ := finTM2PopBound c.tm
  let x : List Bool := List.replicate (C * B + 2) false
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun x
  have hm_le_C : m ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length
    have h1 : m ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length :=
      hmle
    omega
  have hpop := tm2_steps_stk_pop c.tm c.tm.k₀ m _ _ hmeval
  have hinit : ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₀).length =
      3 * x.length := by
    dsimp only [Turing.initList]; rw [dif_pos rfl]; simp [bitEncode_list_bool_length]
  have hhalt : ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D x)))).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hx_len : x.length = C * B + 2 := List.length_replicate
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D x)))).stk c.tm.k₀).length +
      m * B at hpop
  omega

private lemma tm2_const_time_take_eq {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D)
    (hdeg : c.time.natDegree = 0)
    (x₁ x₂ : List Bool) (L : ℕ) (hL : c.time.eval 0 * finTM2ReadBound c.tm ≤ 3 * L)
    (h1 : L ≤ x₁.length) (htake : x₁.take L = x₂.take L) :
    D x₁ = D x₂ := by
  have hk : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_bool_k0_ne_k1 c hdeg
  let p := x₁.take L
  have hx1 : x₁ = p ++ x₁.drop L := (List.take_append_drop L x₁).symm
  have hx2 : x₂ = p ++ x₂.drop L := by
    simpa only [p, htake] using (List.take_append_drop L x₂).symm
  have hplen : p.length = L := by simp [p, h1]
  obtain ⟨⟨m₁, hm1⟩, hm1le⟩ := c.outputsFun x₁
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun x₂
  have hm1_le_C : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x₁).length
    have hle : m₁ ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x₁).length :=
      hm1le
    omega
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x₁))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x₂))).stk := by
    refine ⟨fun k hne => ?_,
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode p),
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (x₁.drop L)),
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (x₂.drop L)), ?_, ?_, ?_⟩
    · dsimp only [Turing.initList]; rw [dif_neg hne, dif_neg hne]
    · conv_lhs => rw [initList_stk_k0, hx1, bitEncode_list_bool_append, List.map_append]
    · conv_lhs => rw [initList_stk_k0, hx2, bitEncode_list_bool_append, List.map_append]
    · rw [List.length_map, bitEncode_list_bool_length, hplen]
      have : m₁ * finTM2ReadBound c.tm ≤ c.time.eval 0 * finTM2ReadBound c.tm :=
        Nat.mul_le_mul_right _ hm1_le_C
      omega
  obtain ⟨cfg₂', hrun₂', hl₂', _, hstk₂'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x₁)))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x₂)))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D x₁))))
      rfl rfl hstk hm1
  have hcfg_eq : cfg₂' = Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D x₂))) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂' hm2 (by simpa [Turing.haltList] using hl₂'.symm) rfl
  have hstk1 := hstk₂'.1 c.tm.k₁ (Ne.symm hk)
  rw [hcfg_eq, haltList_stk_k1, haltList_stk_k1] at hstk1
  have hmap : BitstringEncoding.bitEncode (D x₁) = BitstringEncoding.bitEncode (D x₂) :=
    List.map_injective_iff.mpr c.outputAlphabet.symm.injective hstk1
  exact BitstringEncoding.bitEncode_injective hmap

/- #### Part 2: Clique-Free Row-0/1 Coupling Discharging `deg = 0` -/

private lemma powersetCard_two_le (k : ℕ) (hk : 2 ≤ k) :
    2 ≤ ((Ico 2 (2 * k + 2)).powersetCard k).card := by
  let A : Finset ℕ := Ico 2 (k + 2)
  let B : Finset ℕ := Ico 3 (k + 3)
  have hA : A ∈ (Ico 2 (2 * k + 2)).powersetCard k := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, by simp only [A, Nat.card_Ico]; omega⟩
    have := Finset.mem_Ico.mp hx; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
  have hB : B ∈ (Ico 2 (2 * k + 2)).powersetCard k := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, by simp only [B, Nat.card_Ico]; omega⟩
    have := Finset.mem_Ico.mp hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hne : A ≠ B := by
    intro heq
    have h2A : 2 ∈ A := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [heq] at h2A
    have := Finset.mem_Ico.mp h2A; omega
  have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ (Ico 2 (2 * k + 2)).powersetCard k := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hA
    · rw [Finset.mem_singleton.mp hx]; exact hB
  have hc : ({A, B} : Finset (Finset ℕ)).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  rw [hc] at hle
  exact hle

/-- Linear-time (`c.time.natDegree = 1`) monotone sound deciders for half-clique induce an
equilateral-triangle arithmetic tensor approximation. -/
def H1 : Prop :=
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∀ (D : List Bool → Bool)
    (cD : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D),
    cD.time.natDegree = 1 →
    (∀ x, D x = true → clique x) →
    (∀ x y : List Bool, x.length = y.length →
      (∀ i : ℕ, x[i]? = some true → y[i]? = some true) →
      D x = true → D y = true) →
    ∃ k : ℕ, 2 ≤ k ∧
    let m := 2 * k + 4
    let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    let F := (Ico 2 (2 * k + 2)).powersetCard k
    let d := F.card
    ∀ n : ℕ, 1 ≤ n →
    let I := Fin n → ↥F
    let T := fun i j l : I => if ∀ s, D (G (i s).val (j s).val (l s).val) = true then (1 : ℚ) else 0
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a * b * c) ^ 2 ≤ (d ^ 3 - 1) ^ n ∧
    ∃ (X : I → Fin a → Fin b → ℚ) (Y : I → Fin a → Fin c → ℚ)
      (Z : I → Fin b → Fin c → ℚ) (G : I → I → I → ℤ),
    let W := fun i j l : I => ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z l v w
    (∀ i j l, ∃ z : ℤ, (2 : ℚ) ^ n * W i j l = z) ∧
    (n : ℚ) * (∑ i, ∑ j, ∑ l,
      (T i j l - W i j l - (2 : ℚ) ^ (n * n) * G i j l) ^ 2) ≤ (d : ℚ) ^ n

/-- Super-linear (`2 ≤ c.time.natDegree`) monotone sound deciders for half-clique induce an
equilateral-triangle arithmetic tensor approximation. -/
def H2 : Prop :=
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∀ (D : List Bool → Bool)
    (cD : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D),
    2 ≤ cD.time.natDegree →
    (∀ x, D x = true → clique x) →
    (∀ x y : List Bool, x.length = y.length →
      (∀ i : ℕ, x[i]? = some true → y[i]? = some true) →
      D x = true → D y = true) →
    ∃ k : ℕ, 2 ≤ k ∧
    let m := 2 * k + 4
    let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    let F := (Ico 2 (2 * k + 2)).powersetCard k
    let d := F.card
    ∀ n : ℕ, 1 ≤ n →
    let I := Fin n → ↥F
    let T := fun i j l : I => if ∀ s, D (G (i s).val (j s).val (l s).val) = true then (1 : ℚ) else 0
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a * b * c) ^ 2 ≤ (d ^ 3 - 1) ^ n ∧
    ∃ (X : I → Fin a → Fin b → ℚ) (Y : I → Fin a → Fin c → ℚ)
      (Z : I → Fin b → Fin c → ℚ) (G : I → I → I → ℤ),
    let W := fun i j l : I => ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z l v w
    (∀ i j l, ∃ z : ℤ, (2 : ℚ) ^ n * W i j l = z) ∧
    (n : ℚ) * (∑ i, ∑ j, ∑ l,
      (T i j l - W i j l - (2 : ℚ) ^ (n * n) * G i j l) ^ 2) ≤ (d : ℚ) ^ n

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.H1 := fun h1 h2 => by
  intro D hD hsound hmono
  obtain ⟨cD⟩ := hD
  by_cases h0 : cD.time.natDegree = 0
  · let k : ℕ := max 2 (cD.time.eval 0 * finTM2ReadBound cD.tm + 2)
    have hk2 : 2 ≤ k := le_max_left _ _
    have hkR : cD.time.eval 0 * finTM2ReadBound cD.tm + 2 ≤ k := le_max_right _ _
    refine ⟨k, hk2, ?_⟩
    let m : ℕ := 2 * k + 4
    let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    have hDfalse : ∀ S T U : Finset ℕ, D (G S T U) = false := by
      intro S T U
      let G0 : List Bool := List.ofFn fun p : Fin (m * m) =>
        let i := p.val / m
        let j := p.val % m
        if i = 0 then decide (j = 1 ∨ j ∈ T)
        else if i = 1 then decide (j ∈ U)
        else false
      have htake : (G S T U).take (2 * m) = G0.take (2 * m) := by
        apply List.ext_getElem?
        intro idx
        by_cases hi : idx < 2 * m
        · have him : idx < m * m := by
            have h2m : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
            omega
          have hdiv : idx / m < 2 :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
          simp only [List.getElem?_take, if_pos hi, G, G0, List.getElem?_ofFn, dif_pos him]
          cases hq : idx / m with
          | zero => simp
          | succ q =>
            cases q with
            | zero => simp
            | succ _ => rw [hq] at hdiv; omega
        · simp only [List.getElem?_take, if_neg hi]
      have heq : D (G S T U) = D G0 := by
        apply tm2_const_time_take_eq cD h0 (G S T U) G0 (2 * m)
        · simp only [m]; omega
        · simp only [G, List.length_ofFn]
          exact Nat.mul_le_mul_right m (by omega)
        · exact htake
      rw [heq]
      cases hval : D G0
      · rfl
      · exfalso
        obtain ⟨m', s, _, hlen', hnd, hcard, hlt, hedge⟩ := hsound G0 hval
        have hmm : m' = m := by
          simp only [G0, List.length_ofFn] at hlen'
          rcases lt_trichotomy m' m with hlt' | heq' | hgt'
          · have := Nat.mul_lt_mul_of_lt_of_lt hlt' hlt'; omega
          · exact heq'
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt' hgt'; omega
        subst hmm
        have hs4 : 4 ≤ s.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd]; omega
        have hrem : 2 ≤ (s.toFinset \ {0, 1}).card := by
          have h1 : (s.toFinset \ {0, 1}).card + (s.toFinset ∩ {0, 1}).card = s.toFinset.card :=
            Finset.card_sdiff_add_card_inter _ _
          have h2 : (s.toFinset ∩ {0, 1}).card ≤ ({0, 1} : Finset ℕ).card :=
            Finset.card_le_card Finset.inter_subset_right
          have h3 : ({0, 1} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.toFinset \ {0, 1}).card)
        have haS : a ∈ s := List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
        have hbS : b ∈ s := List.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1
        have ha2 : 2 ≤ a := by
          have hna := (Finset.mem_sdiff.mp ha).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna; omega
        have hb2 : 2 ≤ b := by
          have hnb := (Finset.mem_sdiff.mp hb).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnb; omega
        have hfalse : ∀ u v, 2 ≤ u → u < m → v < m → G0[u * m + v]? ≠ some true := by
          intro u v hu2 hum hvm hget
          have hltm : u * m + v < m * m := by
            have h1 : (u + 1) * m ≤ m * m := Nat.mul_le_mul_right m hum
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          simp only [G0, List.getElem?_ofFn, dif_pos hltm] at hget
          have hdiv : (u * m + v) / m = u := by
            rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hvm, add_zero]
          rw [hdiv] at hget
          have h0' : u ≠ 0 := by omega
          have h1' : u ≠ 1 := by omega
          simp [h0', h1'] at hget
        rcases lt_or_gt_of_ne hab with hlt' | hgt'
        · exact hfalse a b ha2 (hlt a haS) (hlt b hbS) (hedge a haS b hbS hlt')
        · exact hfalse b a hb2 (hlt b hbS) (hlt a haS) (hedge b hbS a haS hgt')
    dsimp only
    intro n hn
    let F := (Ico 2 (2 * k + 2)).powersetCard k
    let d := F.card
    have hd2 : 2 ≤ d := powersetCard_two_le k hk2
    have hd3 : 1 ≤ d ^ 3 - 1 := by
      have : 2 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hd2 3
      omega
    have hpow : 1 ≤ (d ^ 3 - 1) ^ n := Nat.one_le_pow n _ hd3
    refine ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos, by simpa only [mul_one, one_pow] using hpow,
      fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_, ?_⟩
    · intro i j l; exact ⟨0, by simp⟩
    · dsimp only
      have hterm0 : ∀ i j l : Fin n → ↥F,
          ((if ∀ s : Fin n, D (G (i s).val (j s).val (l s).val) = true then (1 : ℚ) else 0) -
            (∑ u : Fin 1, ∑ v : Fin 1, ∑ w : Fin 1, (0 : ℚ) * 0 * 0) -
            (2 : ℚ) ^ (n * n) * ((0 : ℤ) : ℚ)) ^ 2 = 0 := by
        intro i j l
        have hneg : ¬ ∀ s : Fin n, D (G (i s).val (j s).val (l s).val) = true := by
          intro hall
          have h0s := hall ⟨0, by omega⟩
          rw [hDfalse] at h0s; cases h0s
        rw [if_neg hneg]
        simp
      have hsum0 : (∑ i : Fin n → ↥F, ∑ j : Fin n → ↥F, ∑ l : Fin n → ↥F,
          ((if ∀ s : Fin n, D (G (i s).val (j s).val (l s).val) = true then (1 : ℚ) else 0) -
            (∑ u : Fin 1, ∑ v : Fin 1, ∑ w : Fin 1, (0 : ℚ) * 0 * 0) -
            (2 : ℚ) ^ (n * n) * ((0 : ℤ) : ℚ)) ^ 2) = 0 := by
        simp only [hterm0, sum_const_zero]
      change (n : ℚ) * _ ≤ (d : ℚ) ^ n
      rw [hsum0, mul_zero]
      exact_mod_cast Nat.zero_le (d ^ n)
  · by_cases hdeg1 : cD.time.natDegree = 1
    · exact h1 D cD hdeg1 hsound hmono
    · exact h2 D cD (by omega) hsound hmono

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R1
