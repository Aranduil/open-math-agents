import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-
# Unconditional Constant-Time `FinTM2` Impossibility (`deg = 0`) for `ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2` (Monotone 1-in-3 SAT `∉ P`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2` (Monotone
1-in-3 SAT is not in `P`) by proving an unconditional `Turing.FinTM2` pop-depth lower bound
inside `main`:
1. **Universal `FinTM2` Pop-Depth Lower Bound (`tm2_steps_stk_length`):** defines the finite
   per-step pop bound `finTM2PopBound tm` over `tm.Λ` and proves by structural induction on
   `TM2.Stmt` that `m` steps shrink `(cfg.stk tm.k₀).length` by at most `m * finTM2PopBound tm`.
2. **Unconditional Degree-Zero Impossibility (`no_const_time_poly_tm2`):** any `q : Polynomial ℕ`
   with `q.natDegree = 0` is constant (`q.eval n = q.eval 0` for all `n`), so on
   `x = List.replicate (C * D + 1) true` (encoded length `3 * (C * D + 1)`), `Turing.haltList`
   leaves at most `1` symbol on `tm.k₀`, contradicting `3 * (C * D + 1) ≤ 1 + C * D`.

Unconditionally discharges all constant-time `FinTM2` deciders (`c.time.natDegree = 0`) and
splits remaining polynomial-time deciders for Monotone 1-in-3 SAT into:
- `H1`: no linear-time `FinTM2` decider (`c.time.natDegree = 1`),
- `H2`: no super-linear polynomial-time `FinTM2` decider (`2 ≤ c.time.natDegree`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Universal `FinTM2` Pop-Depth Lower Bound (`c.time.natDegree = 0` Impossibility) -/

private def stmtPopDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPopDepth q
  | .peek _ _ q => stmtPopDepth q
  | .pop _ _ q => stmtPopDepth q + 1
  | .load _ q => stmtPopDepth q
  | .branch _ q₁ q₂ => max (stmtPopDepth q₁) (stmtPopDepth q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₀ : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (S k₀).length ≤ ((TM2.stepAux q v S).stk k₀).length + stmtPopDepth q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h
      exact h
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    exact ih (f v) S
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
  | goto f =>
    simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]
  | halt =>
    simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]

private noncomputable def finTM2PopBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtPopDepth (tm.m l))

private lemma tm2_step_stk_length (tm : FinTM2) (cfg cfg' : tm.Cfg)
    (hstep : tm.step cfg = some cfg') :
    (cfg.stk tm.k₀).length ≤ (cfg'.stk tm.k₀).length + finTM2PopBound tm := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some lbl =>
      change some (TM2.stepAux (tm.m lbl) v S) = some cfg' at hstep
      injection hstep with hstep
      rw [← hstep]
      have h1 := stepAux_stk_length tm.k₀ (tm.m lbl) v S
      have h2 : stmtPopDepth (tm.m lbl) ≤ finTM2PopBound tm := by
        unfold finTM2PopBound
        exact Finset.le_sup (f := fun l : tm.Λ => stmtPopDepth (tm.m l))
          (@Finset.mem_univ tm.Λ tm.ΛFin lbl)
      dsimp only
      omega

private lemma tm2_steps_stk_length (tm : FinTM2) :
    ∀ (m : ℕ) (cfg cfg' : tm.Cfg),
      (flip bind tm.step)^[m] (some cfg) = some cfg' →
      (cfg.stk tm.k₀).length ≤ (cfg'.stk tm.k₀).length + m * finTM2PopBound tm
  | 0, cfg, cfg', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | m + 1, cfg, cfg', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[m] (tm.step cfg) = some cfg' at h
    cases h1 : tm.step cfg with
    | none =>
      rw [h1] at h
      have hnone : ∀ n : ℕ, (flip bind tm.step)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h
      cases h
    | some cfg₁ =>
      rw [h1] at h
      have hs1 := tm2_step_stk_length tm cfg cfg₁ h1
      have hsm := tm2_steps_stk_length tm m cfg₁ cfg' h
      have hmul : (m + 1) * finTM2PopBound tm = m * finTM2PopBound tm + finTM2PopBound tm := by
        ring
      omega

private lemma haltList_stk_length_le_one (tm : FinTM2) (b : Bool)
    (out : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    ((Turing.haltList tm (List.map out.invFun [b])).stk k).length ≤ 1 := by
  dsimp only [Turing.haltList]
  by_cases h : k = tm.k₁
  · subst h
    simp
  · rw [dif_neg h]
    simp

private lemma bitEncode_list_bool_length (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (delimit [b] ++ BitstringEncoding.bitEncode xs).length = 3 * (xs.length + 1)
    have hd : (delimit [b]).length = 3 := rfl
    rw [List.length_append, hd, ih]
    omega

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

private lemma poly_eval_eq_eval_zero_of_natDegree_zero {q : Polynomial ℕ}
    (hd : q.natDegree = 0) (n : ℕ) : q.eval n = q.eval 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum]
  apply Finset.sum_congr rfl
  intro e he
  have he0 : e = 0 := Nat.eq_zero_of_le_zero (hd ▸ mem_support_le_natDegree he)
  subst he0
  simp

private lemma no_const_time_poly_tm2 (L : DecisionProblem)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (hdeg : c.time.natDegree = 0) : False := by
  let D : ℕ := finTM2PopBound c.tm
  let C : ℕ := c.time.eval 0
  let x : List Bool := List.replicate (C * D + 1) true
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun x
  have hm_le_C : m ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length
    have h1 : m ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length :=
      hmle
    omega
  have hlen := tm2_steps_stk_length c.tm m _ _ hmeval
  have hinit_len : ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk
      c.tm.k₀).length = 3 * x.length := by
    dsimp only [Turing.initList]
    rw [dif_pos rfl]
    simp [bitEncode_list_bool_length]
  have hhalt_len := haltList_stk_length_le_one c.tm (L x) c.outputAlphabet c.tm.k₀
  have hx_len : x.length = C * D + 1 := List.length_replicate
  have hmul_le : m * D ≤ C * D := Nat.mul_le_mul_right D hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [L x])).stk c.tm.k₀).length + m * D at hlen
  omega

/-- No linear-time `FinTM2` (`c.time.natDegree = 1`) decides Monotone 1-in-3 SAT. -/
def H1 : Prop :=
  ¬ ∃ c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun x : List Bool =>
        match undelimit x with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (ℕ × ℕ × ℕ))) with
          | none => false
          | some cs =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ c ∈ cs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n) ∧
              ∃ a : Fin n → Bool, ∀ c ∈ cs,
                ∀ (h1 : c.1 < n) (h2 : c.2.1 < n) (h3 : c.2.2 < n),
                  let b1 := a ⟨c.1, h1⟩
                  let b2 := a ⟨c.2.1, h2⟩
                  let b3 := a ⟨c.2.2, h3⟩
                  (b1 = true ∧ b2 = false ∧ b3 = false) ∨
                  (b1 = false ∧ b2 = true ∧ b3 = false) ∨
                  (b1 = false ∧ b2 = false ∧ b3 = true))
              (Classical.propDecidable _)),
    c.time.natDegree = 1

/-- No super-linear polynomial-time `FinTM2` (`2 ≤ c.time.natDegree`) decides Monotone
1-in-3 SAT. -/
def H2 : Prop :=
  ¬ ∃ c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun x : List Bool =>
        match undelimit x with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (ℕ × ℕ × ℕ))) with
          | none => false
          | some cs =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ c ∈ cs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n) ∧
              ∃ a : Fin n → Bool, ∀ c ∈ cs,
                ∀ (h1 : c.1 < n) (h2 : c.2.1 < n) (h3 : c.2.2 < n),
                  let b1 := a ⟨c.1, h1⟩
                  let b2 := a ⟨c.2.1, h2⟩
                  let b3 := a ⟨c.2.2, h3⟩
                  (b1 = true ∧ b2 = false ∧ b3 = false) ∨
                  (b1 = false ∧ b2 = true ∧ b3 = false) ∨
                  (b1 = false ∧ b2 = false ∧ b3 = true))
              (Classical.propDecidable _)),
    2 ≤ c.time.natDegree

/-- Main reduction theorem: discharges `c.time.natDegree = 0` unconditionally via the universal
`FinTM2` pop-depth lower bound `no_const_time_poly_tm2`, and splits `1 ≤ c.time.natDegree`
between linear (`H1`) and super-linear (`H2`) polynomial time. -/
theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro h₁ h₂ ⟨c⟩
  rcases Nat.eq_zero_or_pos c.time.natDegree with h0 | hpos
  · exact no_const_time_poly_tm2 _ c h0
  · by_cases hdeg1 : c.time.natDegree = 1
    · exact h₁ ⟨c, hdeg1⟩
    · exact h₂ ⟨c, by omega⟩

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
