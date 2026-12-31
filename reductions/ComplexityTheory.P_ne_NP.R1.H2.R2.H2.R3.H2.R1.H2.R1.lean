import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1

/-
# Unconditional Constant-Time `FinTM2` Verifier Impossibility (`deg = 0`) for `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2` (`3-DNF-TAUT ∉ NP`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1.H2` (no polynomial-time verifier `R`
witnesses `3-DNF-TAUT`) by proving unconditionally inside `main` that NO constant-time `FinTM2`
verifier (`c.time.natDegree = 0`) decides `3-DNF-TAUT`:
1. **Universal `FinTM2` Pop-Depth & Pair-Prefix-Blindness Bounds (`tm2_steps_stk_pop`,
   `tm2_const_time_prod_prefix_eq`):**
   - For `BitstringEncoding (List Bool × List Bool)`, `bitEncode (y, w) = delimit (bitEncode y) ++
     bitEncode w`. When `y₁ = p ++ s₁` and `y₂ = p ++ s₂`, `bitEncode (y₁, w)` and
     `bitEncode (y₂, w)` share a common prefix of length `6 * p.length`, independent of `w`!
   - If `tm.k₀ = tm.k₁`, pop-depth forces `6 * y.length ≤ 1 + C * B`, impossible for long `y`.
   - If `tm.k₀ ≠ tm.k₁`, prefix-blindness forces `R (p ++ s₁, w) = R (p ++ s₂, w)` for ALL `w`
     whenever `6 * p.length ≥ C * R_read`.
2. **Equal-Length Tautology vs. Non-Tautology Separation:** set `K := C * R_read + 1`,
   `clPos := [true, false, true, false, true, false]` (`x₀ ∧ x₀ ∧ x₀`),
   `clNeg := [false, false, false, false, false, false]` (`¬x₀ ∧ ¬x₀ ∧ ¬x₀`), and
   `pref := (List.replicate K clPos).flatten` (length `6 * K`):
   - `y₁ := pref ++ clNeg` and `y₂ := pref ++ clPos` have the **EXACT SAME LENGTH** `6 * K + 6`,
     hence identical witness lengths `p.eval y₁.length + 1 = p.eval y₂.length + 1`.
   - `y₁` parses to `K` copies of `x₀ ∧ x₀ ∧ x₀` plus `¬x₀ ∧ ¬x₀ ∧ ¬x₀`, which is satisfied by
     every assignment `w` (`D y₁ = true`).
   - `y₂` parses to `K + 1` copies of `x₀ ∧ x₀ ∧ x₀`, falsified by all-`false` `w` (`D y₂ = false`).
   - Yet `R (y₁, w) = R (y₂, w)` for all `w`, contradiction!

Splits remaining `1 ≤ c.time.natDegree` verifiers into linear-time (`c.time.natDegree = 1`, `H1`)
and super-linear (`2 ≤ c.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Universal `FinTM2` Pop-Depth & Pair-Prefix-Blindness Bounds -/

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

private def delimitPref : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: delimitPref l

private lemma delimitPref_length (l : List Bool) : (delimitPref l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [delimitPref, List.length_cons, ih]; omega

private lemma delimit_append (l₁ l₂ : List Bool) :
    BitstringEncoding.delimit (l₁ ++ l₂) = delimitPref l₁ ++ BitstringEncoding.delimit l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    simp only [List.cons_append, BitstringEncoding.delimit, delimitPref, ih]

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

private lemma tm2_const_time_prod_k0_ne_k1 {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R)
    (hdeg : c.time.natDegree = 0) : c.tm.k₀ ≠ c.tm.k₁ := by
  intro hk
  let C : ℕ := c.time.eval 0
  let B : ℕ := finTM2PopBound c.tm
  let y : List Bool := List.replicate (C * B + 2) false
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun (y, [])
  have hm_le_C : m ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode (y, [])).length
    have h1 : m ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode (y, [])).length :=
      hmle
    omega
  have hpop := tm2_steps_stk_pop c.tm c.tm.k₀ m _ _ hmeval
  have hinit_ge : 6 * y.length ≤ ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (y, ([] : List Bool))))).stk c.tm.k₀).length := by
    rw [initList_stk_k0, List.length_map]
    change 6 * y.length ≤ (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++ BitstringEncoding.bitEncode ([] : List Bool)).length
    have hda : BitstringEncoding.delimit (BitstringEncoding.bitEncode y) =
        delimitPref (BitstringEncoding.bitEncode y) ++ [false] := by
      simpa [BitstringEncoding.delimit] using delimit_append (BitstringEncoding.bitEncode y) []
    rw [hda, List.length_append, List.length_append, delimitPref_length, bitEncode_list_bool_length]
    omega
  have hhalt : ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (R (y, []))))).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hy_len : y.length = C * B + 2 := List.length_replicate
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (y, ([] : List Bool))))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (R (y, []))))).stk c.tm.k₀).length +
      m * B at hpop
  omega

private lemma tm2_const_time_prod_prefix_eq {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R)
    (hdeg : c.time.natDegree = 0)
    (pref s₁ s₂ w : List Bool) (hp : c.time.eval 0 * finTM2ReadBound c.tm ≤ 6 * pref.length) :
    R (pref ++ s₁, w) = R (pref ++ s₂, w) := by
  have hk : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_prod_k0_ne_k1 c hdeg
  obtain ⟨⟨m₁, hm1⟩, hm1le⟩ := c.outputsFun (pref ++ s₁, w)
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun (pref ++ s₂, w)
  have hm1_le_C : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode (pref ++ s₁, w)).length
    have hle : m₁ ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode (pref ++ s₁, w)).length :=
      hm1le
    omega
  have henc : ∀ s : List Bool,
      BitstringEncoding.bitEncode (pref ++ s, w) =
        delimitPref (BitstringEncoding.bitEncode pref) ++
        (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ BitstringEncoding.bitEncode w) := by
    intro s
    change BitstringEncoding.delimit (BitstringEncoding.bitEncode (pref ++ s)) ++ BitstringEncoding.bitEncode w = _
    rw [bitEncode_list_bool_append, delimit_append, List.append_assoc]
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (pref ++ s₁, w)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (pref ++ s₂, w)))).stk := by
    refine ⟨fun k hne => ?_,
      List.map c.inputAlphabet.invFun (delimitPref (BitstringEncoding.bitEncode pref)),
      List.map c.inputAlphabet.invFun
        (BitstringEncoding.delimit (BitstringEncoding.bitEncode s₁) ++ BitstringEncoding.bitEncode w),
      List.map c.inputAlphabet.invFun
        (BitstringEncoding.delimit (BitstringEncoding.bitEncode s₂) ++ BitstringEncoding.bitEncode w),
      ?_, ?_, ?_⟩
    · dsimp only [Turing.initList]; rw [dif_neg hne, dif_neg hne]
    · rw [initList_stk_k0, henc s₁, List.map_append]
    · rw [initList_stk_k0, henc s₂, List.map_append]
    · rw [List.length_map, delimitPref_length, bitEncode_list_bool_length]
      have : m₁ * finTM2ReadBound c.tm ≤ c.time.eval 0 * finTM2ReadBound c.tm :=
        Nat.mul_le_mul_right _ hm1_le_C
      omega
  obtain ⟨cfg₂', hrun₂', hl₂', _, hstk₂'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (pref ++ s₁, w))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (pref ++ s₂, w))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (R (pref ++ s₁, w)))))
      rfl rfl hstk hm1
  have hcfg_eq : cfg₂' = Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (R (pref ++ s₂, w)))) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂' hm2 (by simpa [Turing.haltList] using hl₂'.symm) rfl
  have hstk1 := hstk₂'.1 c.tm.k₁ (Ne.symm hk)
  rw [hcfg_eq, haltList_stk_k1, haltList_stk_k1] at hstk1
  have hmap : BitstringEncoding.bitEncode (R (pref ++ s₁, w)) =
      BitstringEncoding.bitEncode (R (pref ++ s₂, w)) :=
    List.map_injective_iff.mpr c.outputAlphabet.symm.injective hstk1
  exact BitstringEncoding.bitEncode_injective hmap

/- #### Part 2: Equal-Length `3-DNF-TAUT` vs. Non-Tautology Witness -/

private def unaryAux : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def litAux : List Bool → Option ((Bool × ℕ) × List Bool)
  | [] => none
  | p :: rest => (unaryAux rest).map (fun a => ((p, a.1), a.2))

private def clauseAux : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
  fun bits => do
    let (a, rest) ← litAux bits; let (b, rest) ← litAux rest; let (c, rest) ← litAux rest
    some ((a, b, c), rest)

private def formulaAux : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ prev bits => if bits.isEmpty then some [] else do
      let (c, rest) ← clauseAux bits; let cs ← prev rest; some (c :: cs))

private def clPosBits : List Bool := [true, false, true, false, true, false]
private def clNegBits : List Bool := [false, false, false, false, false, false]
private def clPosVal : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) := ((true, 0), (true, 0), (true, 0))
private def clNegVal : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) := ((false, 0), (false, 0), (false, 0))

private lemma clauseAux_pos (rest : List Bool) :
    clauseAux (clPosBits ++ rest) = some (clPosVal, rest) := rfl

private lemma clauseAux_neg (rest : List Bool) :
    clauseAux (clNegBits ++ rest) = some (clNegVal, rest) := rfl

private lemma formulaAux_pos_rep : ∀ (K fuel : ℕ) (tail : List Bool) (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))),
    K ≤ fuel → formulaAux (fuel - K) tail = some cs →
    formulaAux fuel ((List.replicate K clPosBits).flatten ++ tail) =
      some (List.replicate K clPosVal ++ cs)
  | 0, fuel, tail, cs, _, htail => by simpa using htail
  | K + 1, fuel, tail, cs, hle, htail => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hsub : fuel' + 1 - (K + 1) = fuel' - K := by omega
      rw [hsub] at htail
      have ih := formulaAux_pos_rep K fuel' tail cs (by omega) htail
      have hflat : (List.replicate (K + 1) clPosBits).flatten ++ tail =
          clPosBits ++ ((List.replicate K clPosBits).flatten ++ tail) := by
        simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
      rw [hflat]
      change (if (clPosBits ++ ((List.replicate K clPosBits).flatten ++ tail)).isEmpty then some []
        else (clauseAux (clPosBits ++ ((List.replicate K clPosBits).flatten ++ tail))).bind
          (fun p => (formulaAux fuel' p.2).bind (fun r => some (p.1 :: r)))) = _
      have hne : (clPosBits ++ ((List.replicate K clPosBits).flatten ++ tail)).isEmpty = false := rfl
      rw [hne, if_neg Bool.false_ne_true, clauseAux_pos, Option.bind_some, ih, Option.bind_some]
      simp [List.replicate_succ]

private lemma any_replicate_pos_false (n m : ℕ) :
    (List.replicate n clPosVal).any
      (fun cl => ((List.replicate m false)[cl.1.2]?.getD false == cl.1.1) &&
        ((List.replicate m false)[cl.2.1.2]?.getD false == cl.2.1.1) &&
        ((List.replicate m false)[cl.2.2.2]?.getD false == cl.2.2.1)) = false := by
  induction n with
  | zero => rfl
  | succ j ih =>
    have hget0 : (List.replicate m false)[0]?.getD false = false := by cases m <;> rfl
    rw [List.replicate_succ, List.any_cons, ih]
    simp [clPosVal, hget0]

private lemma const_time_3dnf_fails (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R)
    (hdeg : c.time.natDegree = 0)
    (hspec :
      let Lit := Bool × ℕ
      let Clause := Lit × Lit × Lit
      let unary : List Bool → Option (ℕ × List Bool) :=
        List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
      let lit : List Bool → Option (Lit × List Bool)
        | [] => none
        | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
      let clause : List Bool → Option (Clause × List Bool) := fun bits => do
        let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
      let formula : ℕ → List Bool → Option (List Clause) :=
        Nat.rec (fun bits => if bits.isEmpty then some [] else none)
          (fun _ prev bits => if bits.isEmpty then some [] else do
            let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
      let D := fun (y : List Bool) =>
        @decide (∀ w : List Bool, w.length = y.length+1 →
          (match formula y.length y with
          | none => false
          | some cs =>
            let v := fun (l : Lit) => w[l.2]?.getD false == l.1
            cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
      ∀ y, D y ↔ ∃ w : List Bool, w.length = p.eval y.length + 1 ∧ R (y, w)) : False := by
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  have hlit : ∀ bs, lit bs = litAux bs := fun bs => by cases bs <;> rfl
  have hcl : ∀ bs, clause bs = clauseAux bs := fun bs => by
    change (lit bs).bind (fun p1 => (lit p1.2).bind (fun p2 => (lit p2.2).bind
      (fun p3 => some ((p1.1, p2.1, p3.1), p3.2)))) =
      (litAux bs).bind (fun p1 => (litAux p1.2).bind (fun p2 => (litAux p2.2).bind
      (fun p3 => some ((p1.1, p2.1, p3.1), p3.2))))
    simp only [hlit]; rfl
  have hfeq : ∀ k bs, formula k bs = formulaAux k bs := by
    intro k
    induction k with
    | zero => intro bs; rfl
    | succ j ih =>
      intro bs
      change (if bs.isEmpty then some [] else (clause bs).bind (fun q => (formula j q.2).bind (fun cs => some (q.1 :: cs)))) =
        (if bs.isEmpty then some [] else (clauseAux bs).bind (fun q => (formulaAux j q.2).bind (fun cs => some (q.1 :: cs))))
      split_ifs
      · rfl
      · rw [hcl bs]
        exact congrArg (Option.bind (clauseAux bs)) (funext fun q => by rw [ih q.2])
  let K : ℕ := c.time.eval 0 * finTM2ReadBound c.tm + 1
  let pref : List Bool := (List.replicate K clPosBits).flatten
  let y₁ : List Bool := pref ++ clNegBits
  let y₂ : List Bool := pref ++ clPosBits
  have hpref_len : pref.length = 6 * K := by
    simp only [pref, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    change K * 6 = 6 * K; ring
  have hy1_len : y₁.length = 6 * K + 6 := by simp [y₁, hpref_len, clNegBits]
  have hy2_len : y₂.length = 6 * K + 6 := by simp [y₂, hpref_len, clPosBits]
  have hf_neg : formulaAux (y₁.length - K) clNegBits = some [clNegVal] := by
    have hpos : ∃ r, y₁.length - K = r + 1 := ⟨5 * K + 5, by omega⟩
    rcases hpos with ⟨r, hr⟩; rw [hr]
    change (if clNegBits.isEmpty then some []
      else (clauseAux clNegBits).bind (fun q => (formulaAux r q.2).bind (fun cs => some (q.1 :: cs)))) = _
    have hcl : clauseAux clNegBits = some (clNegVal, []) := rfl
    have hnil : formulaAux r [] = some [] := by cases r <;> rfl
    rw [show clNegBits.isEmpty = false from rfl, if_neg Bool.false_ne_true,
        hcl, Option.bind_some, hnil, Option.bind_some]
  have hf_pos : formulaAux (y₂.length - K) clPosBits = some [clPosVal] := by
    have hpos : ∃ r, y₂.length - K = r + 1 := ⟨5 * K + 5, by omega⟩
    rcases hpos with ⟨r, hr⟩; rw [hr]
    change (if clPosBits.isEmpty then some []
      else (clauseAux clPosBits).bind (fun q => (formulaAux r q.2).bind (fun cs => some (q.1 :: cs)))) = _
    have hcl : clauseAux clPosBits = some (clPosVal, []) := rfl
    have hnil : formulaAux r [] = some [] := by cases r <;> rfl
    rw [show clPosBits.isEmpty = false from rfl, if_neg Bool.false_ne_true,
        hcl, Option.bind_some, hnil, Option.bind_some]
  have hf1 : formula y₁.length y₁ = some (List.replicate K clPosVal ++ [clNegVal]) := by
    rw [hfeq]; exact formulaAux_pos_rep K y₁.length clNegBits [clNegVal] (by omega) hf_neg
  have hf2 : formula y₂.length y₂ = some (List.replicate K clPosVal ++ [clPosVal]) := by
    rw [hfeq]; exact formulaAux_pos_rep K y₂.length clPosBits [clPosVal] (by omega) hf_pos
  have hD1 : (@decide (∀ w : List Bool, w.length = y₁.length + 1 →
      (match formula y₁.length y₁ with
      | none => false
      | some cs =>
        let v := fun (l : Bool × ℕ) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)) = true := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    intro w _
    rw [hf1]
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, clPosVal, clNegVal]
    cases hb : w[0]?.getD false
    · simp [hb]
    · have hK : ∃ K', K = K' + 1 := ⟨c.time.eval 0 * finTM2ReadBound c.tm, rfl⟩
      rcases hK with ⟨K', hK'⟩
      rw [hK', List.replicate_succ, List.any_cons]; simp [hb]
  have hD2 : (@decide (∀ w : List Bool, w.length = y₂.length + 1 →
      (match formula y₂.length y₂ with
      | none => false
      | some cs =>
        let v := fun (l : Bool × ℕ) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)) = false := by
    rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
    intro hall
    have h0 := hall (List.replicate (y₂.length + 1) false) List.length_replicate
    rw [hf2] at h0
    have hrep := any_replicate_pos_false K (y₂.length + 1)
    dsimp only at h0
    rw [List.any_append, hrep] at h0
    simp [clPosVal] at h0
  obtain ⟨w, hwlen, hRw1⟩ := (hspec y₁).mp hD1
  have hReq : R (y₁, w) = R (y₂, w) :=
    tm2_const_time_prod_prefix_eq c hdeg pref clNegBits clPosBits w (by omega)
  have hRw2 : R (y₂, w) = true := hReq.symm.trans hRw1
  have hD2true : (@decide (∀ w : List Bool, w.length = y₂.length + 1 →
      (match formula y₂.length y₂ with
      | none => false
      | some cs =>
        let v := fun (l : Bool × ℕ) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)) = true :=
    (hspec y₂).mpr ⟨w, by rw [hy2_len, ← hy1_len]; exact hwlen, hRw2⟩
  rw [hD2] at hD2true; cases hD2true

/-- No linear-time (`c.time.natDegree = 1`) `FinTM2` verifier decides `3-DNF-TAUT`. -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a, rest) ← lit bits; let (b, rest) ← lit rest; let (c, rest) ← lit rest; some ((a, b, c), rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length + 1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
    c.time.natDegree = 1 ∧
    ∀ y, D y ↔ ∃ w : List Bool, w.length = p.eval y.length + 1 ∧ R (y, w)

/-- No super-linear (`2 ≤ c.time.natDegree`) `FinTM2` verifier decides `3-DNF-TAUT`. -/
def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a, rest) ← lit bits; let (b, rest) ← lit rest; let (c, rest) ← lit rest; some ((a, b, c), rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length + 1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
    2 ≤ c.time.natDegree ∧
    ∀ y, D y ↔ ∃ w : List Bool, w.length = p.eval y.length + 1 ∧ R (y, w)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1.H2 := fun h1 h2 => by
  rintro ⟨p, R, ⟨c⟩, hspec⟩
  by_cases h0 : c.time.natDegree = 0
  · exact const_time_3dnf_fails p R c h0 hspec
  · by_cases hdeg1 : c.time.natDegree = 1
    · exact h1 ⟨p, R, c, hdeg1, hspec⟩
    · exact h2 ⟨p, R, c, by omega, hspec⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1
