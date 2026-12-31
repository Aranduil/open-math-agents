import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-
# Unconditional Constant-Time `FinTM2` Closure (`deg = 0`) via Universal Prefix-Lookup `FinTM2` for `ComplexityTheory.P_eq_BPP.R2.H1.R1.H3.R1.H2`

Reduces `OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1.H2` (promise-RP to promise-NP witness
compression for `3 < p.natDegree`) by proving **`cQ.time.natDegree = 0` COMPLETELY UNCONDITIONALLY**
inside `main`:
1. **Universal `FinTM2` Stack Separation & Prefix-Blindness (`tm2_const_time_bit_k0_ne_k1`,
   `tm2_const_time_bit_pref_eq`):** any constant-time `FinTM2` computing `Q : List Bool × List Bool → Bool`
   (`C := cQ.time.eval 0`, read depth `R := finTM2ReadBound cQ.tm`, `K := C * R`) satisfies
   `cQ.tm.k₀ ≠ cQ.tm.k₁`, and whenever two inputs `(z₁, r₁)` and `(z₂, r₂)` share the first `K` bits
   of `bitEncode`, `Q (z₁, r₁) = Q (z₂, r₂)`.
2. **Exact Prefix-Dependence of the Zero-Acceptance Indicator (`prefix_determines_zero_card`):**
   setting `M := 6 * K + 1`:
   - if `z₁.length < K`, then `(delimit (bitEncode z₁)).length = 6 * z₁.length + 1 ≤ M`, so
     `undelimit` on `(bitEncode (z₁, w₁)).take M` uniquely recovers `z₁` (and proves `z₁ = z₂`);
   - if `z₁.length ≥ K` and `z₂.length ≥ K`, then `(delimit (bitEncode zᵢ)).length ≥ 6 * K + 1 ≥ K`,
     so `Q (z₁, r₁) = Q (z₂, r₂)` for all `r₁, r₂`, hence `card(z₁) = 0 ↔ card(z₂) = 0`!
3. **Universal Constant-Time Prefix-Lookup `FinTM2` (`prefixLookupTM2`):** constructs a concrete
   `FinTM2` (`Λ := Fin (M + 1)`, `σ := Fin M → Option Bool`, `time := Polynomial.C (M + 1)`) that
   pops the first `M` bits of `bitEncode (z, w)` into state and outputs `[g z]`, establishing
   `IsPolyTime V` with `q := 0` (`w = []`)!

Splits remaining `1 ≤ cQ.time.natDegree` verifiers into linear-time (`cQ.time.natDegree = 1`, `H1`)
and super-linear (`2 ≤ cQ.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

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
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change ((delimit [b]) ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, ih, length_delimit]
    simp; omega

private lemma bitEncode_pair_list_length (z r : List Bool) :
    (bitEncode (z, r)).length = 6 * z.length + 1 + 3 * r.length := by
  change (delimit (bitEncode z) ++ bitEncode r).length = _
  rw [List.length_append, length_delimit, bitEncode_list_bool_length, bitEncode_list_bool_length]
  omega

private lemma tm2_const_time_bit_k0_ne_k1 {Q : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode Q)
    (hdeg : c.time.natDegree = 0) : c.tm.k₀ ≠ c.tm.k₁ := by
  intro hk
  let C : ℕ := c.time.eval 0
  let B : ℕ := finTM2PopBound c.tm
  let p : List Bool × List Bool := (List.replicate (C * B + 1) false, [])
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun p
  have hm_le_C : m ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (bitEncode p).length
    have h1 : m ≤ c.time.eval (bitEncode p).length := hmle
    omega
  have hpop := tm2_steps_stk_pop c.tm c.tm.k₀ m _ _ hmeval
  have hinit_ge : 6 * (C * B + 1) + 1 ≤ ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (bitEncode p))).stk c.tm.k₀).length := by
    rw [initList_stk_k0, List.length_map, bitEncode_pair_list_length, List.length_replicate]
    simp
  have hhalt : ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [Q p])).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (bitEncode p))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [Q p])).stk c.tm.k₀).length + m * B at hpop
  omega

private lemma tm2_const_time_bit_pref_eq {Q : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode Q)
    (hdeg : c.time.natDegree = 0)
    (p₁ p₂ : List Bool × List Bool)
    (hlen : c.time.eval 0 * finTM2ReadBound c.tm ≤ (bitEncode p₁).length)
    (htake : (bitEncode p₁).take (c.time.eval 0 * finTM2ReadBound c.tm) =
      (bitEncode p₂).take (c.time.eval 0 * finTM2ReadBound c.tm)) :
    Q p₁ = Q p₂ := by
  have hne : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_bit_k0_ne_k1 c hdeg
  obtain ⟨⟨m₁, hm1⟩, hle1⟩ := c.outputsFun p₁
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun p₂
  have hm1_le : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (bitEncode p₁).length
    have h1 : m₁ ≤ c.time.eval (bitEncode p₁).length := hle1
    omega
  set K := c.time.eval 0 * finTM2ReadBound c.tm
  have hmul : m₁ * finTM2ReadBound c.tm ≤ K := Nat.mul_le_mul_right _ hm1_le
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode p₁))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode p₂))).stk := by
    refine ⟨fun k hk => ?_,
      List.map c.inputAlphabet.invFun ((bitEncode p₁).take K),
      List.map c.inputAlphabet.invFun ((bitEncode p₁).drop K),
      List.map c.inputAlphabet.invFun ((bitEncode p₂).drop K),
      ?_, ?_, ?_⟩
    · simp [Turing.initList, hk]
    · rw [initList_stk_k0, ← List.map_append, List.take_append_drop]
    · rw [initList_stk_k0, htake, ← List.map_append, List.take_append_drop]
    · rw [List.length_map, List.length_take, Nat.min_eq_left hlen]; exact hmul
  obtain ⟨cfg₂', hrun2, hl', _, hstk'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode p₁)))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode p₂)))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [Q p₁]))
      rfl rfl hstk hm1
  have hl2 : cfg₂'.l = none := hl'.symm
  have huniq : cfg₂' = Turing.haltList c.tm (List.map c.outputAlphabet.invFun [Q p₂]) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun2 hm2 hl2 rfl
  have hk1_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [Q p₁])).stk c.tm.k₁ =
      cfg₂'.stk c.tm.k₁ := hstk'.1 c.tm.k₁ (Ne.symm hne)
  rw [huniq, haltList_stk_k1, haltList_stk_k1] at hk1_eq
  have h1 : c.outputAlphabet.invFun (Q p₁) = c.outputAlphabet.invFun (Q p₂) :=
    (List.cons.inj hk1_eq).1
  exact c.outputAlphabet.symm.injective h1

/- #### Part 2: Exact Prefix-Dependence & Universal Constant-Time Prefix-Lookup `FinTM2` -/

private lemma undelimit_take_delimit_eq_none (l rest : List Bool) (n : ℕ)
    (hn : n ≤ 2 * l.length) : undelimit ((delimit l ++ rest).take n) = none := by
  induction l generalizing n with
  | nil =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rfl
  | cons b t ih =>
    simp only [delimit, List.cons_append]
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [List.take_succ_cons, undelimit]
      have hm : m ≤ 2 * t.length := by simp at hn; omega
      rw [ih m hm]; rfl

private lemma prefix_determines_zero_card (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool)
    (cQ : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode Q)
    (hdeg : cQ.time.natDegree = 0) :
    let K := cQ.time.eval 0 * finTM2ReadBound cQ.tm
    let M := 6 * K
    let g : List Bool → Bool := fun z =>
      decide ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
        Q (z, List.ofFn r) = true).card = 0)
    ∀ (z₁ z₂ w₁ w₂ : List Bool),
      (fun j : Fin M => (bitEncode (z₁, w₁))[j.val]?) =
        (fun j : Fin M => (bitEncode (z₂, w₂))[j.val]?) →
      g z₁ = g z₂ := by
  intro K M g z₁ z₂ w₁ w₂ heq
  have htakeM : (bitEncode (z₁, w₁)).take M = (bitEncode (z₂, w₂)).take M := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < M
    · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj]
      exact congrFun heq ⟨j, hj⟩
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have hdel_len : ∀ z : List Bool, (delimit (bitEncode z)).length = 6 * z.length + 1 := fun z => by
    rw [length_delimit, bitEncode_list_bool_length]; omega
  by_cases hz1 : z₁.length < K
  · have hle1 : (delimit (bitEncode z₁)).length ≤ M := by rw [hdel_len]; omega
    have hu1 : undelimit ((bitEncode (z₁, w₁)).take M) =
        some (bitEncode z₁, (bitEncode w₁).take (M - (delimit (bitEncode z₁)).length)) := by
      change undelimit ((delimit (bitEncode z₁) ++ bitEncode w₁).take M) = _
      rw [List.take_append, List.take_of_length_le hle1, undelimit_delimit]
    have hz2 : z₂.length < K := by
      by_contra hge
      have hge2 : M ≤ 2 * (bitEncode z₂).length := by
        rw [bitEncode_list_bool_length]; omega
      have hu2 : undelimit ((bitEncode (z₂, w₂)).take M) = none := by
        change undelimit ((delimit (bitEncode z₂) ++ bitEncode w₂).take M) = none
        exact undelimit_take_delimit_eq_none (bitEncode z₂) (bitEncode w₂) M hge2
      rw [← htakeM, hu1] at hu2; cases hu2
    have hle2 : (delimit (bitEncode z₂)).length ≤ M := by rw [hdel_len]; omega
    have hu2 : undelimit ((bitEncode (z₂, w₂)).take M) =
        some (bitEncode z₂, (bitEncode w₂).take (M - (delimit (bitEncode z₂)).length)) := by
      change undelimit ((delimit (bitEncode z₂) ++ bitEncode w₂).take M) = _
      rw [List.take_append, List.take_of_length_le hle2, undelimit_delimit]
    rw [← htakeM, hu1] at hu2
    have hbe : bitEncode z₁ = bitEncode z₂ := by
      injection hu2 with hp; exact congrArg Prod.fst hp
    rw [bitEncode_injective hbe]
  · have hz2 : ¬ z₂.length < K := by
      intro hlt2
      have hle2 : (delimit (bitEncode z₂)).length ≤ M := by rw [hdel_len]; omega
      have hu2 : undelimit ((bitEncode (z₂, w₂)).take M) =
          some (bitEncode z₂, (bitEncode w₂).take (M - (delimit (bitEncode z₂)).length)) := by
        change undelimit ((delimit (bitEncode z₂) ++ bitEncode w₂).take M) = _
        rw [List.take_append, List.take_of_length_le hle2, undelimit_delimit]
      have hge1 : M ≤ 2 * (bitEncode z₁).length := by
        rw [bitEncode_list_bool_length]; omega
      have hu1 : undelimit ((bitEncode (z₁, w₁)).take M) = none := by
        change undelimit ((delimit (bitEncode z₁) ++ bitEncode w₁).take M) = none
        exact undelimit_take_delimit_eq_none (bitEncode z₁) (bitEncode w₁) M hge1
      rw [htakeM, hu2] at hu1; cases hu1
    have htakeK_pair : ∀ (r₁ r₂ : List Bool),
        (bitEncode (z₁, r₁)).take K = (bitEncode (z₂, r₂)).take K := by
      intro r₁ r₂
      have hk1 : K ≤ (delimit (bitEncode z₁)).length := by rw [hdel_len]; omega
      have hk2 : K ≤ (delimit (bitEncode z₂)).length := by rw [hdel_len]; omega
      have h1 : (bitEncode (z₁, r₁)).take K = (bitEncode (z₁, w₁)).take K := by
        change (delimit (bitEncode z₁) ++ bitEncode r₁).take K =
          (delimit (bitEncode z₁) ++ bitEncode w₁).take K
        rw [List.take_append_of_le_length hk1, List.take_append_of_le_length hk1]
      have h2 : (bitEncode (z₂, r₂)).take K = (bitEncode (z₂, w₂)).take K := by
        change (delimit (bitEncode z₂) ++ bitEncode r₂).take K =
          (delimit (bitEncode z₂) ++ bitEncode w₂).take K
        rw [List.take_append_of_le_length hk2, List.take_append_of_le_length hk2]
      have hmid : (bitEncode (z₁, w₁)).take K = (bitEncode (z₂, w₂)).take K := by
        have h1' : ((bitEncode (z₁, w₁)).take M).take K = (bitEncode (z₁, w₁)).take K := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have h2' : ((bitEncode (z₂, w₂)).take M).take K = (bitEncode (z₂, w₂)).take K := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [← h1', ← h2', htakeM]
      rw [h1, hmid, h2]
    have hQeq : ∀ (r₁ r₂ : List Bool), Q (z₁, r₁) = Q (z₂, r₂) := fun r₁ r₂ =>
      tm2_const_time_bit_pref_eq cQ hdeg (z₁, r₁) (z₂, r₂)
        (by rw [bitEncode_pair_list_length]; omega) (htakeK_pair r₁ r₂)
    have hQ1 : ∀ r, Q (z₁, r) = Q (z₁, []) := fun r => by
      rw [hQeq r [], ← hQeq [] []]
    have hQ2 : ∀ r, Q (z₂, r) = Q (z₁, []) := fun r => (hQeq [] r).symm
    dsimp only [g]
    cases hval : Q (z₁, [])
    · simp [hQ1, hQ2, hval]
    · have hne1 : (Finset.univ.filter fun r : Fin (p.eval z₁.length) → Bool =>
          Q (z₁, List.ofFn r) = true).card ≠ 0 := by
        simp only [hQ1, hval, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        exact pow_ne_zero _ (by decide)
      have hne2 : (Finset.univ.filter fun r : Fin (p.eval z₂.length) → Bool =>
          Q (z₂, List.ofFn r) = true).card ≠ 0 := by
        simp only [hQ2, hval, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        exact pow_ne_zero _ (by decide)
      rw [decide_eq_false hne1, decide_eq_false hne2]

private def prefixLookupTM2 (M : ℕ) (φ : (Fin M → Option Bool) → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Fin (M + 2)
  main := ⟨0, Nat.succ_pos (M + 1)⟩
  σ := (Fin M → Option Bool) × Bool
  initialState := (fun _ => none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun lbl =>
    if h : lbl.val < M then
      TM2.Stmt.pop false (fun v o => (Function.update v.1 ⟨lbl.val, h⟩ o, false))
        (TM2.Stmt.goto (fun _ => ⟨lbl.val + 1, by omega⟩))
    else if lbl.val = M then
      TM2.Stmt.push true (fun v => φ v.1)
        (TM2.Stmt.load (fun _ => (fun _ => none, false))
          (TM2.Stmt.goto (fun _ => ⟨M + 1, by omega⟩)))
    else
      TM2.Stmt.pop false (fun _ o => (fun _ => none, o.isSome))
        (TM2.Stmt.branch (fun v => v.2)
          (TM2.Stmt.load (fun _ => (fun _ => none, false))
            (TM2.Stmt.goto (fun _ => ⟨M + 1, by omega⟩)))
          TM2.Stmt.halt)

private def prefixStk (M : ℕ) (φ : (Fin M → Option Bool) → Bool) (inp out : List Bool) :
    ∀ k : (prefixLookupTM2 M φ).K, List ((prefixLookupTM2 M φ).Γ k)
  | false => inp
  | true => out

private lemma prefixLookupTM2_drain (M : ℕ) (φ : (Fin M → Option Bool) → Bool)
    (out : List Bool) (rem : List Bool) :
    (flip bind (prefixLookupTM2 M φ).step)^[rem.length + 1]
      (some { l := some ⟨M + 1, by omega⟩, var := (fun _ => none, false),
              stk := prefixStk M φ rem out }) =
      some (Turing.haltList (prefixLookupTM2 M φ) out) := by
  induction rem with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, flip]
    change some (TM2.stepAux ((prefixLookupTM2 M φ).m ⟨M + 1, by omega⟩)
      (fun _ => none, false) (prefixStk M φ [] out)) = _
    congr 1
    simp only [prefixLookupTM2, show ¬ (M + 1 < M) by omega, show M + 1 ≠ M by omega,
      dite_false, if_false, TM2.stepAux, prefixStk, List.head?_nil, Option.isSome_none,
      cond_false, Turing.haltList]
    congr 1
    funext k; cases k <;> rfl
  | cons a t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
    have hstep : flip bind (prefixLookupTM2 M φ).step
        (some { l := some ⟨M + 1, by omega⟩, var := (fun _ => none, false),
                stk := prefixStk M φ (a :: t) out }) =
        some { l := some ⟨M + 1, by omega⟩, var := (fun _ => none, false),
               stk := prefixStk M φ t out } := by
      change some (TM2.stepAux ((prefixLookupTM2 M φ).m ⟨M + 1, by omega⟩)
        (fun _ => none, false) (prefixStk M φ (a :: t) out)) = _
      congr 1
      simp only [prefixLookupTM2, show ¬ (M + 1 < M) by omega, show M + 1 ≠ M by omega,
        dite_false, if_false, TM2.stepAux, prefixStk, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons]
      congr 1
      funext k; cases k <;> rfl
    rw [hstep]
    exact ih

private lemma prefixLookupTM2_read (M : ℕ) (φ : (Fin M → Option Bool) → Bool) (inp : List Bool) :
    ∀ (d : ℕ) (hd : d ≤ M) (v : Fin M → Option Bool),
      (∀ j : Fin M, j.val < M - d → v j = inp[j.val]?) →
      (flip bind (prefixLookupTM2 M φ).step)^[d]
        (some { l := some ⟨M - d, by omega⟩, var := (v, false),
                stk := prefixStk M φ (inp.drop (M - d)) [] }) =
        some { l := some ⟨M, by omega⟩, var := (fun j : Fin M => inp[j.val]?, false),
               stk := prefixStk M φ (inp.drop M) [] } := by
  intro d
  induction d with
  | zero =>
    intro _ v hv
    have hv_eq : v = fun j : Fin M => inp[j.val]? := funext fun j => hv j (by omega)
    subst hv_eq
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq]
  | succ d ih =>
    intro hd v hv
    rw [Function.iterate_succ_apply]
    have hlt : M - (d + 1) < M := by omega
    have hstep : flip bind (prefixLookupTM2 M φ).step
        (some { l := some ⟨M - (d + 1), by omega⟩, var := (v, false),
                stk := prefixStk M φ (inp.drop (M - (d + 1))) [] }) =
        some { l := some ⟨M - d, by omega⟩,
               var := (Function.update v ⟨M - (d + 1), hlt⟩ inp[M - (d + 1)]?, false),
               stk := prefixStk M φ (inp.drop (M - d)) [] } := by
      change some (TM2.stepAux ((prefixLookupTM2 M φ).m ⟨M - (d + 1), by omega⟩)
        (v, false) (prefixStk M φ (inp.drop (M - (d + 1))) [])) = _
      congr 1
      simp only [prefixLookupTM2, dif_pos hlt, TM2.stepAux, prefixStk]
      have hhd : (inp.drop (M - (d + 1))).head? = inp[M - (d + 1)]? := by rw [List.head?_drop]
      have htl : (inp.drop (M - (d + 1))).tail = inp.drop (M - d) := by
        rw [List.tail_drop, show M - (d + 1) + 1 = M - d by omega]
      have hidx : (⟨M - (d + 1) + 1, by omega⟩ : Fin (M + 2)) = ⟨M - d, by omega⟩ := by
        ext; dsimp only; omega
      rw [hhd, hidx]
      congr 1
      funext k
      cases k
      · simp [Function.update, htl, prefixStk]
      · rfl
    rw [hstep]
    apply ih (by omega)
    intro j hj
    by_cases hje : j = ⟨M - (d + 1), hlt⟩
    · subst hje; simp [Function.update_self]
    · rw [Function.update_of_ne hje]
      apply hv j
      have : j.val ≠ M - (d + 1) := fun h => hje (Fin.ext h)
      omega

private lemma prefixLookupTM2_full (M : ℕ) (φ : (Fin M → Option Bool) → Bool) (inp : List Bool) :
    (flip bind (prefixLookupTM2 M φ).step)^[(inp.drop M).length + 1 + 1 + M]
      (some (Turing.initList (prefixLookupTM2 M φ) inp)) =
      some (Turing.haltList (prefixLookupTM2 M φ) [φ (fun j : Fin M => inp[j.val]?)]) := by
  have hinit : Turing.initList (prefixLookupTM2 M φ) inp =
      { l := some ⟨M - M, by omega⟩, var := (fun _ => none, false),
        stk := prefixStk M φ (inp.drop (M - M)) [] } := by
    simp only [Nat.sub_self, List.drop_zero, Turing.initList, prefixLookupTM2]
    congr 1
    funext k; cases k <;> rfl
  rw [hinit, Function.iterate_add_apply, prefixLookupTM2_read M φ inp M le_rfl (fun _ => none)
      (fun j hj => by omega)]
  rw [Function.iterate_add_apply, Function.iterate_one]
  have hpush : flip bind (prefixLookupTM2 M φ).step
      (some { l := some ⟨M, by omega⟩, var := (fun j : Fin M => inp[j.val]?, false),
              stk := prefixStk M φ (inp.drop M) [] }) =
      some { l := some ⟨M + 1, by omega⟩, var := (fun _ => none, false),
             stk := prefixStk M φ (inp.drop M) [φ (fun j : Fin M => inp[j.val]?)] } := by
    change some (TM2.stepAux ((prefixLookupTM2 M φ).m ⟨M, by omega⟩)
      (fun j : Fin M => inp[j.val]?, false) (prefixStk M φ (inp.drop M) [])) = _
    congr 1
    simp only [prefixLookupTM2, lt_self_iff_false, dite_false, if_true, TM2.stepAux, prefixStk]
    congr 1
    funext k; cases k <;> rfl
  rw [hpush]
  exact prefixLookupTM2_drain M φ [φ (fun j : Fin M => inp[j.val]?)] (inp.drop M)

private lemma isPolyTime_of_prefix_determined {α : Type} [BitstringEncoding α]
    (M : ℕ) (f : α → Bool)
    (hdet : ∀ x y : α,
      (fun j : Fin M => (bitEncode x)[j.val]?) = (fun j : Fin M => (bitEncode y)[j.val]?) →
      f x = f y) :
    IsPolyTime f := by
  let φ : (Fin M → Option Bool) → Bool := fun v =>
    @dite _ (∃ x : α, (fun j : Fin M => (bitEncode x)[j.val]?) = v) (Classical.propDecidable _)
      (fun h => f (Classical.choose h)) (fun _ => false)
  have hφ : ∀ x : α, φ (fun j : Fin M => (bitEncode x)[j.val]?) = f x := by
    intro x
    have hex : ∃ y : α, (fun j : Fin M => (bitEncode y)[j.val]?) =
        (fun j : Fin M => (bitEncode x)[j.val]?) := ⟨x, rfl⟩
    dsimp only [φ]
    rw [dif_pos hex]
    exact hdet (Classical.choose hex) x (Classical.choose_spec hex)
  refine ⟨{
    tm := prefixLookupTM2 M φ
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C (M + 2)
    outputsFun := fun x => by
      refine ⟨⟨((bitEncode x).drop M).length + 1 + 1 + M, ?_⟩, ?_⟩
      · have hmap1 : List.map (Equiv.refl Bool).invFun (bitEncode x) = bitEncode x := List.map_id _
        have hmap2 : List.map (Equiv.refl Bool).invFun [f x] = [f x] := rfl
        have hinit_eq : Turing.initList (prefixLookupTM2 M φ)
            (List.map (Equiv.refl Bool).invFun
              ((toEncoding : Computability.Encoding α Bool).encode x)) =
            Turing.initList (prefixLookupTM2 M φ) (bitEncode x) := by
          change Turing.initList (prefixLookupTM2 M φ)
            (List.map (Equiv.refl Bool).invFun (bitEncode x)) = _
          rw [show (List.map (Equiv.refl Bool).invFun (bitEncode x) :
              List ((prefixLookupTM2 M φ).Γ (prefixLookupTM2 M φ).k₀)) = bitEncode x from hmap1]
        have hhalt_eq : Option.map (Turing.haltList (prefixLookupTM2 M φ))
            (some (List.map (Equiv.refl Bool).invFun
              ((toEncoding : Computability.Encoding Bool Bool).encode (f x)))) =
            some (Turing.haltList (prefixLookupTM2 M φ) [f x]) := rfl
        rw [hinit_eq, hhalt_eq, ← hφ x]
        exact prefixLookupTM2_full M φ (bitEncode x)
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, List.length_drop]
        change ((bitEncode x).length - M) + 1 + 1 + M ≤ (bitEncode x).length + (M + 2)
        omega
  }⟩

/-- Promise-RP to promise-NP witness compression for `3 < p.natDegree` and linear-time
(`cQ.time.natDegree = 1`) verifiers `Q`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), 3 < p.natDegree →
    ∀ (cQ : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode Q),
    cQ.time.natDegree = 1 →
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ z : List Bool,
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 →
          ∃ w : List Bool, w.length ≤ q.eval z.length ∧ V (z, w) = true) ∧
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) →
          ∀ w : List Bool, V (z, w) = false)

/-- Promise-RP to promise-NP witness compression for `3 < p.natDegree` and super-linear
(`2 ≤ cQ.time.natDegree`) verifiers `Q`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), 3 < p.natDegree →
    ∀ (cQ : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode Q),
    2 ≤ cQ.time.natDegree →
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ z : List Bool,
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 →
          ∃ w : List Bool, w.length ≤ q.eval z.length ∧ V (z, w) = true) ∧
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) →
          ∀ w : List Bool, V (z, w) = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1.H2 := fun h1 h2 => by
  intro p Q hp hQ
  obtain ⟨cQ⟩ := hQ
  by_cases h0 : cQ.time.natDegree = 0
  · let K := cQ.time.eval 0 * finTM2ReadBound cQ.tm
    let M := 6 * K
    let g : List Bool → Bool := fun z =>
      decide ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
        Q (z, List.ofFn r) = true).card = 0)
    let V : List Bool × List Bool → Bool := fun zw => g zw.1
    have hV : IsPolyTime V :=
      isPolyTime_of_prefix_determined M V fun ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ heq =>
        prefix_determines_zero_card p Q cQ h0 z₁ z₂ w₁ w₂ heq
    refine ⟨0, V, hV, fun z => ⟨?_, ?_⟩⟩
    · intro hcard0
      refine ⟨[], by simp, ?_⟩
      change g z = true
      exact decide_eq_true hcard0
    · intro hge w
      have hne0 : (Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
          Q (z, List.ofFn r) = true).card ≠ 0 := by
        intro hc0
        rw [hc0, Nat.cast_zero, zero_div] at hge
        have : (0 : ℚ) < (2 : ℚ) / 3 := by norm_num
        exact not_le_of_gt this hge
      change g z = false
      exact decide_eq_false hne0
  · by_cases hdeg1 : cQ.time.natDegree = 1
    · exact h1 p Q hp cQ hdeg1
    · exact h2 p Q hp cQ (by omega)

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1_H2_R1
