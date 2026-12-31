import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-
# Unconditional Constant-Time `FinTM2` Generator Closure (`deg = 0`) for `ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`

Reduces `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1` (pseudorandom generator fooling
polytime `R : List Bool × List Bool → Bool` on linear randomness `p.natDegree = 1`) by proving
**`cR.time.natDegree = 0` COMPLETELY UNCONDITIONALLY** inside `main` with **EXACT ERROR `0 < 1/6`**:
1. **Universal `FinTM2` Stack Separation & Prefix-Blindness (`tm2_const_time_bit_k0_ne_k1`,
   `tm2_const_time_bit_pref_eq`):** any constant-time `FinTM2` computing `R` (`K := max 1 (C * D)`)
   satisfies `R (x, r) = R (x, [])` identically whenever `x.length ≥ K`.
2. **Explicit Linear-Time `FinTM2` Generator (`constPRGTM2`):** since `p.natDegree = 1`,
   `p.eval n = a * n + b` with `a := p.coeff 1 ≥ 1`, `b := p.coeff 0`. Setting `M := a * K + b`
   and `q := Polynomial.C (2 ^ M)`, we construct a concrete linear-time `FinTM2` (`IsPolyTime G`)
   that:
   - on short inputs `x.length < K` (`i < 2^M`), reads the first `6 * K + 1 + B` bits into finite
     state and outputs `List.ofFn (fun j : Fin (p.eval x.length) => i.testBit j.val)`, hitting
     every `r : Fin (p.eval x.length) → Bool` exactly `2 ^ (M - p.eval x.length)` times over
     `i ∈ range (2 ^ M)` — yielding **exact discrepancy `0 < 1 / 6`**;
   - on long inputs `x.length ≥ K`, streams the remaining 6-bit `delimit` blocks of `0^|x|` and
     emits `List.replicate (a * x.length + b) false` — where `R (x, r)` is independent of `r`,
     again yielding **exact discrepancy `0 < 1 / 6`**!

Splits remaining `1 ≤ cR.time.natDegree` verifiers into linear-time (`cR.time.natDegree = 1`, `H1`)
and super-linear (`2 ≤ cR.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private lemma poly_eval_of_natDegree_one {p : Polynomial ℕ} (hp : p.natDegree = 1) (n : ℕ) :
    p.eval n = p.coeff 1 * n + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  have hsub : p.support ⊆ {0, 1} := by
    intro e he
    have hle : e ≤ 1 := hp ▸ mem_support_le_natDegree he
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [pow_zero, pow_one]; ring
  · intro e _ hne
    have h0 : p.coeff e = 0 := Polynomial.notMem_support_iff.mp hne
    simp [h0]

private lemma poly_coeff_one_pos_of_natDegree_one {p : Polynomial ℕ} (hp : p.natDegree = 1) :
    1 ≤ p.coeff 1 := by
  by_contra h0
  have hc0 : p.coeff 1 = 0 := by omega
  have hne : p ≠ 0 := by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hp; omega
  have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [hp, hc0] at hlead
  exact hlead rfl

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

private lemma tm2_const_time_bit_k0_ne_k1 {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode R)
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
      (List.map c.outputAlphabet.invFun [R p])).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (bitEncode p))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [R p])).stk c.tm.k₀).length + m * B at hpop
  omega

private lemma tm2_const_time_R_indep {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode R)
    (hdeg : c.time.natDegree = 0)
    (x : List Bool) (hx : c.time.eval 0 * finTM2ReadBound c.tm ≤ x.length) (r : List Bool) :
    R (x, r) = R (x, []) := by
  have hne : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_bit_k0_ne_k1 c hdeg
  obtain ⟨⟨m₁, hm1⟩, hle1⟩ := c.outputsFun (x, r)
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun (x, ([] : List Bool))
  have hm1_le : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (bitEncode (x, r)).length
    have h1 : m₁ ≤ c.time.eval (bitEncode (x, r)).length := hle1
    omega
  have hmul : m₁ * finTM2ReadBound c.tm ≤ (delimit (bitEncode x)).length := by
    have h1 : m₁ * finTM2ReadBound c.tm ≤ x.length :=
      le_trans (Nat.mul_le_mul_right _ hm1_le) hx
    rw [length_delimit, bitEncode_list_bool_length]; omega
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (x, r)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (x, ([] : List Bool))))).stk := by
    refine ⟨fun k hk => ?_,
      List.map c.inputAlphabet.invFun (delimit (bitEncode x)),
      List.map c.inputAlphabet.invFun (bitEncode r),
      List.map c.inputAlphabet.invFun (bitEncode ([] : List Bool)),
      ?_, ?_, ?_⟩
    · simp [Turing.initList, hk]
    · rw [initList_stk_k0, ← List.map_append]; rfl
    · rw [initList_stk_k0, ← List.map_append]; rfl
    · rw [List.length_map]; exact hmul
  obtain ⟨cfg₂', hrun2, hl', _, hstk'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (x, r))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (x, ([] : List Bool)))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (x, r)]))
      rfl rfl hstk hm1
  have hl2 : cfg₂'.l = none := hl'.symm
  have huniq : cfg₂' = Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (x, [])]) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun2 hm2 hl2 rfl
  have hk1_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (x, r)])).stk c.tm.k₁ =
      cfg₂'.stk c.tm.k₁ := hstk'.1 c.tm.k₁ (Ne.symm hne)
  rw [huniq, haltList_stk_k1, haltList_stk_k1] at hk1_eq
  have h1 : c.outputAlphabet.invFun (R (x, r)) = c.outputAlphabet.invFun (R (x, [])) :=
    (List.cons.inj hk1_eq).1
  exact c.outputAlphabet.symm.injective h1

/- #### Part 2: Explicit Linear-Time `FinTM2` Generator (`constPRGTM2`) & Exact Uniformity -/

private lemma bitEncode_replicate_false (m : ℕ) :
    bitEncode (List.replicate m false) = (List.replicate m [true, false, false]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change delimit [false] ++ bitEncode (List.replicate m false) = _
    rw [ih]
    rfl

private lemma delimit_bitEncode_replicate_false (n : ℕ) :
    delimit (bitEncode (List.replicate n false)) =
      (List.replicate n [true, true, true, false, true, false]).flatten ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitEncode_replicate_false, List.replicate_succ, List.flatten_cons]
    simp only [delimit, List.cons_append, List.nil_append]
    rw [← bitEncode_replicate_false, ih]
    rfl

private def countSixBlocks : List Bool → ℕ
  | true :: _ :: _ :: _ :: _ :: _ :: rest => countSixBlocks rest + 1
  | _ => 0

private lemma countSixBlocks_replicate_false (k : ℕ) (rest : List Bool) :
    countSixBlocks ((List.replicate k [true, true, true, false, true, false]).flatten ++
      false :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      countSixBlocks]
    exact congrArg (· + 1) ih

private def isShortPrefix (K : ℕ) (v : Fin (6 * K) → Option Bool) : Bool :=
  (List.finRange K).any fun r => decide (v ⟨6 * r.val, by omega⟩ = some false)

private lemma isShortPrefix_replicate_false_lt (K n : ℕ) (hn : n < K) (i : ℕ) :
    isShortPrefix K (fun j : Fin (6 * K) =>
      (bitEncode (List.replicate n false, i))[j.val]?) = true := by
  unfold isShortPrefix
  rw [List.any_eq_true]
  refine ⟨⟨n, hn⟩, List.mem_finRange _, ?_⟩
  change decide ((delimit (bitEncode (List.replicate n false)) ++ bitEncode i)[6 * n]? = some false) = true
  rw [delimit_bitEncode_replicate_false, List.append_assoc, List.singleton_append]
  have hlen : ((List.replicate n [true, true, true, false, true, false]).flatten).length = 6 * n := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]; omega
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private lemma isShortPrefix_replicate_false_ge (K n : ℕ) (hn : K ≤ n) (i : ℕ) :
    isShortPrefix K (fun j : Fin (6 * K) =>
      (bitEncode (List.replicate n false, i))[j.val]?) = false := by
  unfold isShortPrefix
  rw [List.any_eq_false]
  intro r _
  change ¬ decide ((delimit (bitEncode (List.replicate n false)) ++ bitEncode i)[6 * r.val]? = some false) = true
  rw [delimit_bitEncode_replicate_false, List.append_assoc, List.singleton_append]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hr : r.val < K + d := by omega
  have hsplit : (List.replicate (K + d) [true, true, true, false, true, false]).flatten =
      (List.replicate r.val [true, true, true, false, true, false]).flatten ++
      [true, true, true, false, true, false] ++
      (List.replicate (K + d - r.val - 1) [true, true, true, false, true, false]).flatten := by
    have h1 : K + d = r.val + (1 + (K + d - r.val - 1)) := by omega
    conv_lhs => rw [h1, List.replicate_add, List.replicate_add, List.flatten_append,
      List.flatten_append, List.replicate_one, List.flatten_singleton, ← List.append_assoc]
  rw [hsplit, List.append_assoc, List.append_assoc]
  have hlen : ((List.replicate r.val [true, true, true, false, true, false]).flatten).length = 6 * r.val := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]; omega
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private abbrev GenLbl (K a b M B : ℕ) :=
  Fin (6 * K) ⊕ Unit ⊕ Fin (1 + B) ⊕ Fin (3 * M) ⊕
    Fin (3 * (a * K + b)) ⊕ Unit ⊕ Fin 5 ⊕ Fin (3 * a) ⊕ Unit

private abbrev GenState (K B : ℕ) :=
  (Fin (6 * K) → Option Bool) × (Fin (1 + B) → Option Bool) × Bool

private def genInitState (K B : ℕ) : GenState K B :=
  (fun _ => none, fun _ => none, false)

private def lblReadU {K a b M B : ℕ} (j : Fin (6 * K)) : GenLbl K a b M B := Sum.inl j
private def lblBranch {K a b M B : ℕ} : GenLbl K a b M B := Sum.inr (Sum.inl ())
private def lblReadI {K a b M B : ℕ} (j : Fin (1 + B)) : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inl j))
private def lblEmitS {K a b M B : ℕ} (j : Fin (3 * M)) : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
private def lblEmitI {K a b M B : ℕ} (j : Fin (3 * (a * K + b))) : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
private def lblLoop {K a b M B : ℕ} : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
private def lblSkip5 {K a b M B : ℕ} (j : Fin 5) : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
private def lblEmitA {K a b M B : ℕ} (j : Fin (3 * a)) : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))
private def lblDrain {K a b M B : ℕ} : GenLbl K a b M B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))

private def constPRGTM2 (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := GenLbl K a b M B
  main := lblReadU ⟨0, by omega⟩
  σ := GenState K B
  initialState := genInitState K B
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun lbl =>
    match lbl with
    | Sum.inl j =>
      TM2.Stmt.pop false (fun v o => (Function.update v.1 j o, v.2.1, false))
        (if h : j.val + 1 < 6 * K then TM2.Stmt.goto (fun _ => lblReadU ⟨j.val + 1, h⟩)
         else TM2.Stmt.goto (fun _ => lblBranch))
    | Sum.inr (Sum.inl ()) =>
      TM2.Stmt.branch (fun v => isShortPrefix K v.1)
        (TM2.Stmt.goto (fun _ => lblReadI ⟨0, by omega⟩))
        (TM2.Stmt.goto (fun _ => lblEmitI ⟨0, by have : 1 ≤ a * K := Nat.mul_pos ha hK; omega⟩))
    | Sum.inr (Sum.inr (Sum.inl j)) =>
      TM2.Stmt.pop false (fun v o => (v.1, Function.update v.2.1 j o, false))
        (if h : j.val + 1 < 1 + B then TM2.Stmt.goto (fun _ => lblReadI ⟨j.val + 1, h⟩)
         else TM2.Stmt.goto (fun _ => lblEmitS ⟨0, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      let next := if h : j.val + 1 < 3 * M then TM2.Stmt.goto (fun _ => lblEmitS ⟨j.val + 1, h⟩)
        else TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblDrain))
      TM2.Stmt.branch (fun v => ((φ v.1 v.2.1).reverse[j.val]?).isSome)
        (TM2.Stmt.push true (fun v => ((φ v.1 v.2.1).reverse[j.val]?).getD false) next)
        next
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =>
      TM2.Stmt.push true (fun _ => decide (j.val % 3 = 2))
        (if h : j.val + 1 < 3 * (a * K + b) then TM2.Stmt.goto (fun _ => lblEmitI ⟨j.val + 1, h⟩)
         else TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblLoop)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) =>
      TM2.Stmt.pop false (fun _ o => (fun _ => none, fun _ => none, o == some true))
        (TM2.Stmt.branch (fun v => v.2.2)
          (TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblSkip5 ⟨0, by decide⟩)))
          (TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblDrain))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =>
      TM2.Stmt.pop false (fun _ o => (fun _ => none, fun _ => none, o.isSome))
        (TM2.Stmt.branch (fun v => v.2.2)
          (if h : j.val + 1 < 5 then
            TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblSkip5 ⟨j.val + 1, h⟩))
           else
            TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblEmitA ⟨0, by omega⟩)))
          (TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblDrain))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))) =>
      TM2.Stmt.push true (fun _ => decide (j.val % 3 = 2))
        (if h : j.val + 1 < 3 * a then TM2.Stmt.goto (fun _ => lblEmitA ⟨j.val + 1, h⟩)
         else TM2.Stmt.goto (fun _ => lblLoop))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) =>
      TM2.Stmt.pop false (fun _ o => (fun _ => none, fun _ => none, o.isSome))
        (TM2.Stmt.branch (fun v => v.2.2)
          (TM2.Stmt.load (fun _ => genInitState K B) (TM2.Stmt.goto (fun _ => lblDrain)))
          TM2.Stmt.halt)

private def genStk (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (inp out : List Bool) :
    ∀ k : (constPRGTM2 K a b M B hK ha hM φ).K, List ((constPRGTM2 K a b M B hK ha hM φ).Γ k)
  | false => inp
  | true => out

private lemma gen_drain (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (out rem : List Bool) :
    (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[rem.length + 1]
      (some { l := some lblDrain, var := genInitState K B,
              stk := genStk K a b M B hK ha hM φ rem out }) =
      some (Turing.haltList (constPRGTM2 K a b M B hK ha hM φ) out) := by
  induction rem with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, flip]
    change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblDrain)
      (genInitState K B) (genStk K a b M B hK ha hM φ [] out)) = _
    congr 1
    simp only [constPRGTM2, lblDrain, TM2.stepAux, genStk, genInitState, List.head?_nil,
      Option.isSome_none, cond_false, Turing.haltList]
    congr 1; funext k; cases k <;> rfl
  | cons x t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
    have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
        (some { l := some lblDrain, var := genInitState K B,
                stk := genStk K a b M B hK ha hM φ (x :: t) out }) =
        some { l := some lblDrain, var := genInitState K B,
               stk := genStk K a b M B hK ha hM φ t out } := by
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblDrain)
        (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) out)) = _
      congr 1
      simp only [constPRGTM2, lblDrain, TM2.stepAux, genStk, genInitState, List.head?_cons,
        Option.isSome_some, cond_true, List.tail_cons]
      congr 1; funext k; cases k <;> rfl
    rw [hstep]; exact ih

private lemma gen_readU (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (inp : List Bool) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 6 * K) (v1 : Fin (6 * K) → Option Bool),
      (∀ j : Fin (6 * K), j.val < 6 * K - d → v1 j = inp[j.val]?) →
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[d]
        (some { l := some (lblReadU ⟨6 * K - d, by omega⟩), var := (v1, fun _ => none, false),
                stk := genStk K a b M B hK ha hM φ (inp.drop (6 * K - d)) [] }) =
        some { l := some lblBranch,
               var := (fun j : Fin (6 * K) => inp[j.val]?, fun _ => none, false),
               stk := genStk K a b M B hK ha hM φ (inp.drop (6 * K)) [] } := by
  intro d
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd v1 hv1
    by_cases hd0 : d = 0
    · subst hd0
      rw [Function.iterate_one]
      have hidx : 6 * K - 1 < 6 * K := by omega
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblReadU ⟨6 * K - 1, hidx⟩))
        (v1, fun _ => none, false) (genStk K a b M B hK ha hM φ (inp.drop (6 * K - 1)) [])) = _
      congr 1
      simp only [constPRGTM2, lblReadU, TM2.stepAux, genStk, show ¬ (6 * K - 1 + 1 < 6 * K) by omega,
        dite_false]
      have hhd : (inp.drop (6 * K - 1)).head? = inp[6 * K - 1]? := List.head?_drop
      have htl : (inp.drop (6 * K - 1)).tail = inp.drop (6 * K) := by
        rw [List.tail_drop, show 6 * K - 1 + 1 = 6 * K by omega]
      have hv_eq : Function.update v1 ⟨6 * K - 1, hidx⟩ (inp.drop (6 * K - 1)).head? =
          fun j : Fin (6 * K) => inp[j.val]? := by
        funext j
        by_cases hje : j = ⟨6 * K - 1, hidx⟩
        · subst hje; simp [Function.update_self, hhd]
        · rw [Function.update_of_ne hje]
          apply hv1 j
          have : j.val ≠ 6 * K - 1 := fun h => hje (Fin.ext h)
          omega
      rw [hv_eq]
      congr 1; funext k; cases k
      · simp [Function.update, htl, genStk]
      · rfl
    · rw [Function.iterate_succ_apply]
      have hlt : 6 * K - (d + 1) + 1 < 6 * K := by omega
      have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblReadU ⟨6 * K - (d + 1), by omega⟩),
                  var := (v1, fun _ => none, false),
                  stk := genStk K a b M B hK ha hM φ (inp.drop (6 * K - (d + 1))) [] }) =
          some { l := some (lblReadU ⟨6 * K - d, by omega⟩),
                 var := (Function.update v1 ⟨6 * K - (d + 1), by omega⟩ inp[6 * K - (d + 1)]?,
                         fun _ => none, false),
                 stk := genStk K a b M B hK ha hM φ (inp.drop (6 * K - d)) [] } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
          (lblReadU ⟨6 * K - (d + 1), by omega⟩))
          (v1, fun _ => none, false) (genStk K a b M B hK ha hM φ (inp.drop (6 * K - (d + 1))) [])) = _
        congr 1
        simp only [constPRGTM2, lblReadU, TM2.stepAux, genStk, dif_pos hlt]
        have hhd : (inp.drop (6 * K - (d + 1))).head? = inp[6 * K - (d + 1)]? := List.head?_drop
        have htl : (inp.drop (6 * K - (d + 1))).tail = inp.drop (6 * K - d) := by
          rw [List.tail_drop, show 6 * K - (d + 1) + 1 = 6 * K - d by omega]
        have hfin : (⟨6 * K - (d + 1) + 1, hlt⟩ : Fin (6 * K)) = ⟨6 * K - d, by omega⟩ := by
          ext; dsimp only; omega
        rw [hhd, hfin]
        congr 1; funext k; cases k
        · simp [Function.update, htl, genStk]
        · rfl
      rw [hstep]
      apply ih (by omega) (by omega)
      intro j hj
      by_cases hje : j = ⟨6 * K - (d + 1), by omega⟩
      · rw [hje, Function.update_self]
      · rw [Function.update_of_ne hje]
        apply hv1 j
        have : j.val ≠ 6 * K - (d + 1) := fun h => hje (Fin.ext h)
        omega

private lemma gen_readI (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (v1 : Fin (6 * K) → Option Bool) (rem : List Bool) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 1 + B) (v2 : Fin (1 + B) → Option Bool),
      (∀ j : Fin (1 + B), j.val < (1 + B) - d → v2 j = rem[j.val]?) →
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[d]
        (some { l := some (lblReadI ⟨(1 + B) - d, by omega⟩), var := (v1, v2, false),
                stk := genStk K a b M B hK ha hM φ (rem.drop ((1 + B) - d)) [] }) =
        some { l := some (lblEmitS ⟨0, by omega⟩),
               var := (v1, fun j : Fin (1 + B) => rem[j.val]?, false),
               stk := genStk K a b M B hK ha hM φ (rem.drop (1 + B)) [] } := by
  intro d
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd v2 hv2
    by_cases hd0 : d = 0
    · subst hd0
      rw [Function.iterate_one]
      have hidx : (1 + B) - 1 < 1 + B := by omega
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblReadI ⟨(1 + B) - 1, hidx⟩))
        (v1, v2, false) (genStk K a b M B hK ha hM φ (rem.drop ((1 + B) - 1)) [])) = _
      congr 1
      simp only [constPRGTM2, lblReadI, TM2.stepAux, genStk, show ¬ ((1 + B) - 1 + 1 < 1 + B) by omega,
        dite_false]
      have hhd : (rem.drop ((1 + B) - 1)).head? = rem[(1 + B) - 1]? := List.head?_drop
      have htl : (rem.drop ((1 + B) - 1)).tail = rem.drop (1 + B) := by
        rw [List.tail_drop, show (1 + B) - 1 + 1 = 1 + B by omega]
      have hv_eq : Function.update v2 ⟨(1 + B) - 1, hidx⟩ (rem.drop ((1 + B) - 1)).head? =
          fun j : Fin (1 + B) => rem[j.val]? := by
        funext j
        by_cases hje : j = ⟨(1 + B) - 1, hidx⟩
        · subst hje; simp [Function.update_self]
        · rw [Function.update_of_ne hje]
          apply hv2 j
          have : j.val ≠ (1 + B) - 1 := fun h => hje (Fin.ext h)
          omega
      rw [hv_eq]
      congr 1; funext k; cases k
      · simp [Function.update, genStk]; rw [Nat.add_comm]
      · rfl
    · rw [Function.iterate_succ_apply]
      have hlt : (1 + B) - (d + 1) + 1 < 1 + B := by omega
      have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblReadI ⟨(1 + B) - (d + 1), by omega⟩),
                  var := (v1, v2, false),
                  stk := genStk K a b M B hK ha hM φ (rem.drop ((1 + B) - (d + 1))) [] }) =
          some { l := some (lblReadI ⟨(1 + B) - d, by omega⟩),
                 var := (v1, Function.update v2 ⟨(1 + B) - (d + 1), by omega⟩ rem[(1 + B) - (d + 1)]?,
                         false),
                 stk := genStk K a b M B hK ha hM φ (rem.drop ((1 + B) - d)) [] } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
          (lblReadI ⟨(1 + B) - (d + 1), by omega⟩))
          (v1, v2, false) (genStk K a b M B hK ha hM φ (rem.drop ((1 + B) - (d + 1))) [])) = _
        congr 1
        simp only [constPRGTM2, lblReadI, TM2.stepAux, genStk, dif_pos hlt]
        have hhd : (rem.drop ((1 + B) - (d + 1))).head? = rem[(1 + B) - (d + 1)]? := List.head?_drop
        have htl : (rem.drop ((1 + B) - (d + 1))).tail = rem.drop ((1 + B) - d) := by
          rw [List.tail_drop, show (1 + B) - (d + 1) + 1 = (1 + B) - d by omega]
        have hfin : (⟨(1 + B) - (d + 1) + 1, hlt⟩ : Fin (1 + B)) = ⟨(1 + B) - d, by omega⟩ := by
          ext; dsimp only; omega
        rw [hhd, hfin]
        congr 1; funext k; cases k
        · simp [Function.update, htl, genStk]
        · rfl
      rw [hstep]
      apply ih (by omega) (by omega)
      intro j hj
      by_cases hje : j = ⟨(1 + B) - (d + 1), by omega⟩
      · rw [hje, Function.update_self]
      · rw [Function.update_of_ne hje]
        apply hv2 j
        have : j.val ≠ (1 + B) - (d + 1) := fun h => hje (Fin.ext h)
        omega

private lemma list_take_rev_succ {α : Type} (l : List α) (k : ℕ) :
    (match l.reverse[k]? with
     | some b => b :: (l.reverse.take k).reverse
     | none => (l.reverse.take k).reverse) = (l.reverse.take (k + 1)).reverse := by
  by_cases hk : k < l.length
  · have hkr : k < l.reverse.length := by simpa using hk
    rw [List.getElem?_eq_getElem hkr, List.take_succ_eq_append_getElem hkr, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  · have hkr : l.reverse.length ≤ k := by simp; omega
    rw [List.getElem?_eq_none hkr, List.take_of_length_le hkr,
      List.take_of_length_le (by omega)]

private lemma gen_emitS (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (v1 : Fin (6 * K) → Option Bool) (v2 : Fin (1 + B) → Option Bool)
    (hlen : (φ v1 v2).length ≤ 3 * M) (rem : List Bool) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 3 * M),
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[d]
        (some { l := some (lblEmitS ⟨3 * M - d, by omega⟩), var := (v1, v2, false),
                stk := genStk K a b M B hK ha hM φ rem
                  (((φ v1 v2).reverse.take (3 * M - d)).reverse) }) =
        some { l := some lblDrain, var := genInitState K B,
               stk := genStk K a b M B hK ha hM φ rem (φ v1 v2) } := by
  intro d
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [Function.iterate_one]
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblEmitS ⟨3 * M - 1, by omega⟩))
        (v1, v2, false) (genStk K a b M B hK ha hM φ rem
          (((φ v1 v2).reverse.take (3 * M - 1)).reverse))) = _
      have hfull : ((φ v1 v2).reverse.take (3 * M - 1 + 1)).reverse = φ v1 v2 := by
        rw [show 3 * M - 1 + 1 = 3 * M by omega,
          List.take_of_length_le (by simpa using hlen), List.reverse_reverse]
      have hout := list_take_rev_succ (φ v1 v2) (3 * M - 1)
      rw [hfull] at hout
      congr 1
      simp only [constPRGTM2, lblEmitS, show ¬ (3 * M - 1 + 1 < 3 * M) by omega, dite_false,
        TM2.stepAux, genStk]
      cases hget : (φ v1 v2).reverse[3 * M - 1]? with
      | none =>
        rw [hget] at hout
        simp only [Option.isSome_none, cond_false]
        congr 1; funext k; cases k
        · rfl
        · exact hout
      | some bit =>
        rw [hget] at hout
        simp only [Option.isSome_some, Option.getD_some, cond_true]
        congr 1; funext k; cases k
        · rfl
        · simp only [genStk]; exact hout
    · rw [Function.iterate_succ_apply]
      have hlt : 3 * M - (d + 1) + 1 < 3 * M := by omega
      have hout := list_take_rev_succ (φ v1 v2) (3 * M - (d + 1))
      rw [show 3 * M - (d + 1) + 1 = 3 * M - d by omega] at hout
      have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblEmitS ⟨3 * M - (d + 1), by omega⟩), var := (v1, v2, false),
                  stk := genStk K a b M B hK ha hM φ rem
                    (((φ v1 v2).reverse.take (3 * M - (d + 1))).reverse) }) =
          some { l := some (lblEmitS ⟨3 * M - d, by omega⟩), var := (v1, v2, false),
                 stk := genStk K a b M B hK ha hM φ rem
                   (((φ v1 v2).reverse.take (3 * M - d)).reverse) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
          (lblEmitS ⟨3 * M - (d + 1), by omega⟩))
          (v1, v2, false) (genStk K a b M B hK ha hM φ rem
            (((φ v1 v2).reverse.take (3 * M - (d + 1))).reverse))) = _
        have hfin : (⟨3 * M - (d + 1) + 1, hlt⟩ : Fin (3 * M)) = ⟨3 * M - d, by omega⟩ := by
          ext; dsimp only; omega
        congr 1
        simp only [constPRGTM2, lblEmitS, dif_pos hlt, hfin, TM2.stepAux, genStk]
        cases hget : (φ v1 v2).reverse[3 * M - (d + 1)]? with
        | none =>
          rw [hget] at hout
          simp only [Option.isSome_none, cond_false]
          congr 1; funext k; cases k
          · rfl
          · exact hout
        | some bit =>
          rw [hget] at hout
          simp only [Option.isSome_some, Option.getD_some, cond_true]
          congr 1; funext k; cases k
          · rfl
          · simp only [genStk]; exact hout
      rw [hstep]; exact ih (by omega) (by omega)

private lemma push_mod3_blocks (m : ℕ) (base : List Bool) :
    (List.ofFn fun j : Fin (3 * m) => decide (j.val % 3 = 2)).reverse ++ base =
      bitEncode (List.replicate m false) ++ base := by
  rw [bitEncode_replicate_false]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih =>
    have hsplit : (List.ofFn fun j : Fin (3 * (m + 1)) => decide (j.val % 3 = 2)) =
        (List.ofFn fun j : Fin (3 * m) => decide (j.val % 3 = 2)) ++ [false, false, true] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hlt : i < 3 * m
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          have hcase : i = 3 * m ∨ i = 3 * m + 1 ∨ i = 3 * m + 2 := by simp at hi1; omega
          rcases hcase with rfl | rfl | rfl <;>
            simp [show 3 * m + 1 - 3 * m = 1 by omega, show 3 * m + 2 - 3 * m = 2 by omega]
    rw [hsplit, List.reverse_append, ih]
    simp [List.replicate_succ, List.flatten_cons]

private lemma gen_emitI (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (v : GenState K B) (rem : List Bool) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 3 * (a * K + b)),
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[d]
        (some { l := some (lblEmitI ⟨3 * (a * K + b) - d, by omega⟩), var := v,
                stk := genStk K a b M B hK ha hM φ rem
                  ((List.ofFn fun j : Fin (3 * (a * K + b) - d) => decide (j.val % 3 = 2)).reverse) }) =
        some { l := some lblLoop, var := genInitState K B,
               stk := genStk K a b M B hK ha hM φ rem (bitEncode (List.replicate (a * K + b) false)) } := by
  intro d
  have hN : 1 ≤ 3 * (a * K + b) := by have := Nat.mul_pos ha hK; omega
  have hstep_rev : ∀ k : ℕ,
      decide (k % 3 = 2) :: (List.ofFn fun j : Fin k => decide (j.val % 3 = 2)).reverse =
      (List.ofFn fun j : Fin (k + 1) => decide (j.val % 3 = 2)).reverse := by
    intro k
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    rfl
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [Function.iterate_one]
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
        (lblEmitI ⟨3 * (a * K + b) - 1, by omega⟩)) v
        (genStk K a b M B hK ha hM φ rem
          ((List.ofFn fun j : Fin (3 * (a * K + b) - 1) => decide (j.val % 3 = 2)).reverse))) = _
      congr 1
      simp only [constPRGTM2, lblEmitI, show ¬ (3 * (a * K + b) - 1 + 1 < 3 * (a * K + b)) by omega,
        dite_false, TM2.stepAux, genStk]
      congr 1; funext k; cases k
      · rfl
      · simp only [genStk]
        have h1 := hstep_rev (3 * (a * K + b) - 1)
        rw [show 3 * (a * K + b) - 1 + 1 = 3 * (a * K + b) by omega] at h1
        rw [h1]
        exact (List.append_nil _).symm.trans ((push_mod3_blocks (a * K + b) []).trans (List.append_nil _))
    · rw [Function.iterate_succ_apply]
      have hlt : 3 * (a * K + b) - (d + 1) + 1 < 3 * (a * K + b) := by omega
      have hfin : (⟨3 * (a * K + b) - (d + 1) + 1, hlt⟩ : Fin (3 * (a * K + b))) =
          ⟨3 * (a * K + b) - d, by omega⟩ := by ext; dsimp only; omega
      have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblEmitI ⟨3 * (a * K + b) - (d + 1), by omega⟩), var := v,
                  stk := genStk K a b M B hK ha hM φ rem
                    ((List.ofFn fun j : Fin (3 * (a * K + b) - (d + 1)) => decide (j.val % 3 = 2)).reverse) }) =
          some { l := some (lblEmitI ⟨3 * (a * K + b) - d, by omega⟩), var := v,
                 stk := genStk K a b M B hK ha hM φ rem
                   ((List.ofFn fun j : Fin (3 * (a * K + b) - d) => decide (j.val % 3 = 2)).reverse) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
          (lblEmitI ⟨3 * (a * K + b) - (d + 1), by omega⟩)) v
          (genStk K a b M B hK ha hM φ rem
            ((List.ofFn fun j : Fin (3 * (a * K + b) - (d + 1)) => decide (j.val % 3 = 2)).reverse))) = _
        congr 1
        simp only [constPRGTM2, lblEmitI, dif_pos hlt, hfin, TM2.stepAux, genStk]
        congr 1; funext k; cases k
        · rfl
        · simp only [genStk]
          have h1 := hstep_rev (3 * (a * K + b) - (d + 1))
          rw [show 3 * (a * K + b) - (d + 1) + 1 = 3 * (a * K + b) - d by omega] at h1
          exact h1
      rw [hstep]; exact ih (by omega) (by omega)

private lemma gen_emitA (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool)
    (rem base : List Bool) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 3 * a),
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[d]
        (some { l := some (lblEmitA ⟨3 * a - d, by omega⟩), var := genInitState K B,
                stk := genStk K a b M B hK ha hM φ rem
                  ((List.ofFn fun j : Fin (3 * a - d) => decide (j.val % 3 = 2)).reverse ++ base) }) =
        some { l := some lblLoop, var := genInitState K B,
               stk := genStk K a b M B hK ha hM φ rem
                 (bitEncode (List.replicate a false) ++ base) } := by
  intro d
  have hstep_rev : ∀ k : ℕ,
      decide (k % 3 = 2) :: ((List.ofFn fun j : Fin k => decide (j.val % 3 = 2)).reverse ++ base) =
      (List.ofFn fun j : Fin (k + 1) => decide (j.val % 3 = 2)).reverse ++ base := by
    intro k
    rw [← List.cons_append, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    rfl
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [Function.iterate_one]
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblEmitA ⟨3 * a - 1, by omega⟩))
        (genInitState K B) (genStk K a b M B hK ha hM φ rem
          ((List.ofFn fun j : Fin (3 * a - 1) => decide (j.val % 3 = 2)).reverse ++ base))) = _
      congr 1
      simp only [constPRGTM2, lblEmitA, show ¬ (3 * a - 1 + 1 < 3 * a) by omega,
        dite_false, TM2.stepAux, genStk]
      congr 1; funext k; cases k
      · rfl
      · simp only [genStk]
        have h1 := hstep_rev (3 * a - 1)
        rw [show 3 * a - 1 + 1 = 3 * a by omega] at h1
        rw [h1]
        exact push_mod3_blocks a base
    · rw [Function.iterate_succ_apply]
      have hlt : 3 * a - (d + 1) + 1 < 3 * a := by omega
      have hfin : (⟨3 * a - (d + 1) + 1, hlt⟩ : Fin (3 * a)) = ⟨3 * a - d, by omega⟩ := by
        ext; dsimp only; omega
      have hstep : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblEmitA ⟨3 * a - (d + 1), by omega⟩), var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ rem
                    ((List.ofFn fun j : Fin (3 * a - (d + 1)) => decide (j.val % 3 = 2)).reverse ++ base) }) =
          some { l := some (lblEmitA ⟨3 * a - d, by omega⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ rem
                   ((List.ofFn fun j : Fin (3 * a - d) => decide (j.val % 3 = 2)).reverse ++ base) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m
          (lblEmitA ⟨3 * a - (d + 1), by omega⟩)) (genInitState K B)
          (genStk K a b M B hK ha hM φ rem
            ((List.ofFn fun j : Fin (3 * a - (d + 1)) => decide (j.val % 3 = 2)).reverse ++ base))) = _
        congr 1
        simp only [constPRGTM2, lblEmitA, dif_pos hlt, hfin, TM2.stepAux, genStk]
        congr 1; funext k; cases k
        · rfl
        · simp only [genStk]
          have h1 := hstep_rev (3 * a - (d + 1))
          rw [show 3 * a - (d + 1) + 1 = 3 * a - d by omega] at h1
          exact h1
      rw [hstep]; exact ih (by omega) (by omega)

private def loopSteps (a : ℕ) : List Bool → ℕ
  | [] => 2
  | false :: rest => rest.length + 2
  | [true] => 3
  | [true, _] => 4
  | [true, _, _] => 5
  | [true, _, _, _] => 6
  | [true, _, _, _, _] => 7
  | true :: _ :: _ :: _ :: _ :: _ :: rest => loopSteps a rest + (3 * a + 6)

private lemma gen_loop (K a b M B : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool) :
    ∀ (n : ℕ) (rem : List Bool) (m : ℕ), rem.length ≤ n →
      loopSteps a rem ≤ (3 * a + 7) * rem.length + 2 ∧
      (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[loopSteps a rem]
        (some { l := some lblLoop, var := genInitState K B,
                stk := genStk K a b M B hK ha hM φ rem (bitEncode (List.replicate m false)) }) =
        some (Turing.haltList (constPRGTM2 K a b M B hK ha hM φ)
          (bitEncode (List.replicate (a * countSixBlocks rem + m) false))) := by
  intro n
  induction n with
  | zero =>
    intro rem m hlen
    have hr : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    refine ⟨by simp [loopSteps], ?_⟩
    change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[2] _ = _
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
        (some { l := some lblLoop, var := genInitState K B,
                stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
        some { l := some lblDrain, var := genInitState K B,
               stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
      change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
        (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
      congr 1
      simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_nil,
        List.tail_nil]
      have hbeq : ((none : Option Bool) == some true) = false := rfl
      rw [hbeq]
      simp only [cond_false]
      congr 1; funext k; cases k <;> rfl
    rw [h1]
    simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
  | succ n ih =>
    intro rem m hlen
    match rem with
    | [] =>
      exact ih [] m (by simp)
    | false :: rest =>
      refine ⟨?_, ?_⟩
      · have hle : rest.length + 1 ≤ (3 * a + 7) * (rest.length + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        simp only [loopSteps, List.length_cons]; omega
      · change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[rest.length + 2] _ = _
        rw [show rest.length + 2 = (rest.length + 1) + 1 by omega, Function.iterate_add_apply,
          Function.iterate_one]
        have h1 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some lblLoop, var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (false :: rest) (bitEncode (List.replicate m false)) }) =
            some { l := some lblDrain, var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ rest (bitEncode (List.replicate m false)) } := by
          change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
            (genInitState K B) (genStk K a b M B hK ha hM φ (false :: rest)
              (bitEncode (List.replicate m false)))) = _
          congr 1
          simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
            List.tail_cons]
          have hbeq : (some false == some true) = false := rfl
          rw [hbeq]
          simp only [cond_false]
          congr 1; funext k; cases k <;> rfl
        rw [h1]
        simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) rest
    | [true] =>
      refine ⟨by simp [loopSteps], ?_⟩
      change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[3] _ = _
      rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one]
      have h1 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some lblLoop, var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [true] (bitEncode (List.replicate m false)) }) =
          some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
          (genInitState K B) (genStk K a b M B hK ha hM φ [true] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
          beq_self_eq_true, cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      have h2 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
          some { l := some lblDrain, var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 ⟨0, by decide⟩))
          (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_nil,
          Option.isSome_none, cond_false, List.tail_nil]
        congr 1; funext k; cases k <;> rfl
      rw [h1, h2]
      simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
    | [true, b1] =>
      refine ⟨by simp [loopSteps], ?_⟩
      change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[4] _ = _
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one]
      have hstep : ∀ (j : Fin 5) (hj : j.val + 1 < 5) (x : Bool) (t : List Bool),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
            some { l := some (lblSkip5 ⟨j.val + 1, hj⟩), var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
        intro j hj x t
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
          Option.isSome_some, cond_true, dif_pos hj, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      have hnil : ∀ (j : Fin 5),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
            some { l := some lblDrain, var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        intro j
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_nil,
          Option.isSome_none, cond_false, List.tail_nil]
        congr 1; funext k; cases k <;> rfl
      have h0 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some lblLoop, var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [true, b1] (bitEncode (List.replicate m false)) }) =
          some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [b1] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
          (genInitState K B) (genStk K a b M B hK ha hM φ [true, b1] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
          beq_self_eq_true, cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      rw [h0, hstep ⟨0, by decide⟩ (by decide), hnil ⟨1, by decide⟩]
      simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
    | [true, b1, b2] =>
      refine ⟨by simp [loopSteps], ?_⟩
      change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[5] _ = _
      rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one]
      have hstep : ∀ (j : Fin 5) (hj : j.val + 1 < 5) (x : Bool) (t : List Bool),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
            some { l := some (lblSkip5 ⟨j.val + 1, hj⟩), var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
        intro j hj x t
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
          Option.isSome_some, cond_true, dif_pos hj, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      have hnil : ∀ (j : Fin 5),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
            some { l := some lblDrain, var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        intro j
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_nil,
          Option.isSome_none, cond_false, List.tail_nil]
        congr 1; funext k; cases k <;> rfl
      have h0 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some lblLoop, var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [true, b1, b2] (bitEncode (List.replicate m false)) }) =
          some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [b1, b2] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
          (genInitState K B) (genStk K a b M B hK ha hM φ [true, b1, b2] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
          beq_self_eq_true, cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      rw [h0, hstep ⟨0, by decide⟩ (by decide), hstep ⟨1, by decide⟩ (by decide), hnil ⟨2, by decide⟩]
      simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
    | [true, b1, b2, b3] =>
      refine ⟨by simp [loopSteps], ?_⟩
      change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[6] _ = _
      rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one]
      have hstep : ∀ (j : Fin 5) (hj : j.val + 1 < 5) (x : Bool) (t : List Bool),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
            some { l := some (lblSkip5 ⟨j.val + 1, hj⟩), var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
        intro j hj x t
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
          Option.isSome_some, cond_true, dif_pos hj, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      have hnil : ∀ (j : Fin 5),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
            some { l := some lblDrain, var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        intro j
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_nil,
          Option.isSome_none, cond_false, List.tail_nil]
        congr 1; funext k; cases k <;> rfl
      have h0 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some lblLoop, var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [true, b1, b2, b3] (bitEncode (List.replicate m false)) }) =
          some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [b1, b2, b3] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
          (genInitState K B) (genStk K a b M B hK ha hM φ [true, b1, b2, b3] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
          beq_self_eq_true, cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      rw [h0, hstep ⟨0, by decide⟩ (by decide), hstep ⟨1, by decide⟩ (by decide),
        hstep ⟨2, by decide⟩ (by decide), hnil ⟨3, by decide⟩]
      simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
    | [true, b1, b2, b3, b4] =>
      refine ⟨by simp [loopSteps], ?_⟩
      change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[7] _ = _
      rw [show (7 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
      have hstep : ∀ (j : Fin 5) (hj : j.val + 1 < 5) (x : Bool) (t : List Bool),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
            some { l := some (lblSkip5 ⟨j.val + 1, hj⟩), var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
        intro j hj x t
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
          Option.isSome_some, cond_true, dif_pos hj, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      have hnil : ∀ (j : Fin 5),
          flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some (lblSkip5 j), var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) }) =
            some { l := some lblDrain, var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)) } := by
        intro j
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
          (genInitState K B) (genStk K a b M B hK ha hM φ [] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_nil,
          Option.isSome_none, cond_false, List.tail_nil]
        congr 1; funext k; cases k <;> rfl
      have h0 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
          (some { l := some lblLoop, var := genInitState K B,
                  stk := genStk K a b M B hK ha hM φ [true, b1, b2, b3, b4] (bitEncode (List.replicate m false)) }) =
          some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                 stk := genStk K a b M B hK ha hM φ [b1, b2, b3, b4] (bitEncode (List.replicate m false)) } := by
        change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
          (genInitState K B) (genStk K a b M B hK ha hM φ [true, b1, b2, b3, b4] (bitEncode (List.replicate m false)))) = _
        congr 1
        simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
          beq_self_eq_true, cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      rw [h0, hstep ⟨0, by decide⟩ (by decide), hstep ⟨1, by decide⟩ (by decide),
        hstep ⟨2, by decide⟩ (by decide), hstep ⟨3, by decide⟩ (by decide), hnil ⟨4, by decide⟩]
      simpa [countSixBlocks] using gen_drain K a b M B hK ha hM φ (bitEncode (List.replicate m false)) []
    | true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
      have hrest : rest.length ≤ n := by simp at hlen; omega
      obtain ⟨ht_le, ht_eval⟩ := ih rest (a + m) hrest
      refine ⟨?_, ?_⟩
      · simp only [loopSteps, List.length_cons]
        have hmul : (3 * a + 7) * (rest.length + 1 + 1 + 1 + 1 + 1 + 1) =
            (3 * a + 7) * rest.length + 6 * (3 * a + 7) := by ring
        omega
      · change (flip bind (constPRGTM2 K a b M B hK ha hM φ).step)^[loopSteps a rest + (3 * a + 6)] _ = _
        rw [Function.iterate_add_apply, show (3 * a + 6 : ℕ) = 3 * a + (1 + 1 + 1 + 1 + 1 + 1) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one]
        have hstep : ∀ (j : Fin 5) (hj : j.val + 1 < 5) (x : Bool) (t : List Bool),
            flip bind (constPRGTM2 K a b M B hK ha hM φ).step
              (some { l := some (lblSkip5 j), var := genInitState K B,
                      stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
              some { l := some (lblSkip5 ⟨j.val + 1, hj⟩), var := genInitState K B,
                     stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
          intro j hj x t
          change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 j))
            (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
          congr 1
          simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
            Option.isSome_some, cond_true, dif_pos hj, List.tail_cons]
          congr 1; funext k; cases k <;> rfl
        have hlast : ∀ (x : Bool) (t : List Bool),
            flip bind (constPRGTM2 K a b M B hK ha hM φ).step
              (some { l := some (lblSkip5 ⟨4, by decide⟩), var := genInitState K B,
                      stk := genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)) }) =
              some { l := some (lblEmitA ⟨0, by omega⟩), var := genInitState K B,
                     stk := genStk K a b M B hK ha hM φ t (bitEncode (List.replicate m false)) } := by
          intro x t
          change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m (lblSkip5 ⟨4, by decide⟩))
            (genInitState K B) (genStk K a b M B hK ha hM φ (x :: t) (bitEncode (List.replicate m false)))) = _
          congr 1
          simp only [constPRGTM2, lblSkip5, TM2.stepAux, genStk, genInitState, List.head?_cons,
            Option.isSome_some, cond_true, show ¬ (4 + 1 < 5) by omega, dite_false, List.tail_cons]
          congr 1; funext k; cases k <;> rfl
        have h0 : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
            (some { l := some lblLoop, var := genInitState K B,
                    stk := genStk K a b M B hK ha hM φ (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)
                      (bitEncode (List.replicate m false)) }) =
            some { l := some (lblSkip5 ⟨0, by decide⟩), var := genInitState K B,
                   stk := genStk K a b M B hK ha hM φ (b1 :: b2 :: b3 :: b4 :: b5 :: rest)
                     (bitEncode (List.replicate m false)) } := by
          change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblLoop)
            (genInitState K B) (genStk K a b M B hK ha hM φ (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)
              (bitEncode (List.replicate m false)))) = _
          congr 1
          simp only [constPRGTM2, lblLoop, TM2.stepAux, genStk, genInitState, List.head?_cons,
            beq_self_eq_true, cond_true, List.tail_cons]
          congr 1; funext k; cases k <;> rfl
        rw [h0, hstep ⟨0, by decide⟩ (by decide), hstep ⟨1, by decide⟩ (by decide),
          hstep ⟨2, by decide⟩ (by decide), hstep ⟨3, by decide⟩ (by decide), hlast]
        have hemit := gen_emitA K a b M B hK ha hM φ rest (bitEncode (List.replicate m false))
          (3 * a) (by omega) le_rfl
        simp only [Nat.sub_self, List.ofFn_zero, List.reverse_nil, List.nil_append] at hemit
        rw [hemit]
        have happ : bitEncode (List.replicate a false) ++ bitEncode (List.replicate m false) =
            bitEncode (List.replicate (a + m) false) := by
          rw [bitEncode_replicate_false, bitEncode_replicate_false, bitEncode_replicate_false,
            List.replicate_add, List.flatten_append]
        rw [happ, ht_eval]
        have hcnt : a * countSixBlocks (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) + m =
            a * countSixBlocks rest + (a + m) := by
          simp only [countSixBlocks]; ring
        rw [hcnt]

private lemma card_filter_testBit_range (m M : ℕ) (hm : m ≤ M) (P : (Fin m → Bool) → Prop)
    [DecidablePred P] :
    ((Finset.range (2 ^ M)).filter fun i =>
        P (fun j : Fin m => i.testBit j.val)).card =
      2 ^ (M - m) * (Finset.univ.filter fun r : Fin m → Bool => P r).card := by
  let e : Fin (2 ^ m) × Fin (2 ^ (M - m)) ≃ Fin (2 ^ M) :=
    { toFun := fun p => ⟨p.1.val + 2 ^ m * p.2.val, by
        have h1 : p.1.val < 2 ^ m := p.1.isLt
        have h2 : p.2.val + 1 ≤ 2 ^ (M - m) := p.2.isLt
        have h3 : 2 ^ m * (p.2.val + 1) ≤ 2 ^ m * 2 ^ (M - m) := Nat.mul_le_mul_left _ h2
        have h4 : 2 ^ m * 2 ^ (M - m) = 2 ^ M := by rw [← pow_add, Nat.add_sub_cancel' hm]
        rw [Nat.mul_add, Nat.mul_one] at h3
        omega⟩
      invFun := fun i => ⟨⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨i.val / 2 ^ m, by
          have h4 : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
          have hi : i.val < 2 ^ m * 2 ^ (M - m) := by rw [← h4]; exact i.isLt
          exact Nat.div_lt_of_lt_mul hi⟩⟩
      left_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
        · dsimp only
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, zero_add]
      right_inv := fun ⟨i, hi⟩ => by
        ext; dsimp only; exact Nat.mod_add_div i (2 ^ m) }
  have hbij_bit : Function.Bijective (fun (u : Fin (2 ^ m)) (j : Fin m) => u.val.testBit j.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro u v huv
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < m
    · exact congrFun huv ⟨r, hr⟩
    · have hge : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt hge),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hge)]
  let b_eq : Fin (2 ^ m) ≃ (Fin m → Bool) := Equiv.ofBijective _ hbij_bit
  have h1 : ((Finset.range (2 ^ M)).filter fun i => P (fun j : Fin m => i.testBit j.val)).card =
      ((Finset.univ : Finset (Fin (2 ^ M))).filter fun i =>
        P (fun j : Fin m => i.val.testBit j.val)).card := by
    refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
        (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  rw [h1]
  have h2 : ((Finset.univ : Finset (Fin (2 ^ M))).filter fun i =>
        P (fun j : Fin m => i.val.testBit j.val)).card =
      ((Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ (M - m)))).filter fun q =>
        P (fun j : Fin m => q.1.val.testBit j.val)).card := by
    refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => ?_)
      (fun _ _ _ _ h => e.symm.injective h) (fun q hq => ⟨e q, ?_, e.symm_apply_apply q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have htb : ∀ j : Fin m, (e.symm i).1.val.testBit j.val = i.val.testBit j.val := fun j => by
        change (i.val % 2 ^ m).testBit j.val = i.val.testBit j.val
        rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
      simpa only [htb] using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have htb : ∀ j : Fin m, (e q).val.testBit j.val = q.1.val.testBit j.val := fun j => by
        have hmod : (q.1.val + 2 ^ m * q.2.val) % 2 ^ m = q.1.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt]
        change (q.1.val + 2 ^ m * q.2.val).testBit j.val = q.1.val.testBit j.val
        calc (q.1.val + 2 ^ m * q.2.val).testBit j.val
            = ((q.1.val + 2 ^ m * q.2.val) % 2 ^ m).testBit j.val := by
              rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
          _ = q.1.val.testBit j.val := by rw [hmod]
      simpa only [htb] using hq
  rw [h2]
  have h3 : ((Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ (M - m)))).filter fun q =>
        P (fun j : Fin m => q.1.val.testBit j.val)) =
      ((Finset.univ : Finset (Fin (2 ^ m))).filter fun u =>
        P (fun j : Fin m => u.val.testBit j.val)) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (M - m)))) := by
    ext ⟨u, v⟩; simp
  rw [h3, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  congr 1
  refine Finset.card_bij (fun u _ => b_eq u) (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu)
    (fun _ _ _ _ h => b_eq.injective h) (fun r hr => ⟨b_eq.symm r, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have heq : (fun j : Fin m => (b_eq.symm r).val.testBit j.val) = r := b_eq.apply_symm_apply r
      rw [heq]; exact hr, b_eq.apply_symm_apply r⟩)

/-- Pseudorandom generator fooling linear-time (`cR.time.natDegree = 1`) verifiers `R` on linear
randomness (`p.natDegree = 1`). -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), p.natDegree ≤ 3 → p.natDegree = 1 →
    ∀ (cR : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode R),
    cR.time.natDegree = 1 →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

/-- Pseudorandom generator fooling super-linear (`2 ≤ cR.time.natDegree`) verifiers `R` on linear
randomness (`p.natDegree = 1`). -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), p.natDegree ≤ 3 → p.natDegree = 1 →
    ∀ (cR : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode R),
    2 ≤ cR.time.natDegree →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := fun h1 h2 => by
  intro p R hp3 hp1 hR
  obtain ⟨cR⟩ := hR
  by_cases h0 : cR.time.natDegree = 0
  · let K := max 1 (cR.time.eval 0 * finTM2ReadBound cR.tm)
    have hK : 1 ≤ K := le_max_left _ _
    have hKR : cR.time.eval 0 * finTM2ReadBound cR.tm ≤ K := le_max_right _ _
    let a := p.coeff 1
    let b := p.coeff 0
    have ha : 1 ≤ a := poly_coeff_one_pos_of_natDegree_one hp1
    let M := a * K + b
    have hM : 1 ≤ M := by have := Nat.mul_pos ha hK; omega
    let B := (Finset.range (2 ^ M)).sup fun i => (bitEncode i).length
    let shortOutList : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool :=
      fun v1 v2 =>
        @dite _ (∃ (n : ℕ) (i : ℕ), n < K ∧ i < 2 ^ M ∧
            (fun j : Fin (6 * K) => (bitEncode (List.replicate n false, i))[j.val]?) = v1 ∧
            (fun j : Fin (1 + B) => ((bitEncode (List.replicate n false, i)).drop (6 * K))[j.val]?) = v2)
          (Classical.propDecidable _)
          (fun h =>
            let n := Classical.choose h
            let i := Classical.choose (Classical.choose_spec h)
            List.ofFn fun j : Fin (p.eval n) => i.testBit j.val)
          (fun _ => [])
    let φ : (Fin (6 * K) → Option Bool) → (Fin (1 + B) → Option Bool) → List Bool :=
      fun v1 v2 => bitEncode (shortOutList v1 v2)
    have hφ_len : ∀ v1 v2, (φ v1 v2).length ≤ 3 * M := by
      intro v1 v2
      dsimp only [φ, shortOutList]
      split_ifs with h
      · rw [bitEncode_list_bool_length, List.length_ofFn, poly_eval_of_natDegree_one hp1]
        have hn : Classical.choose h < K := (Classical.choose_spec (Classical.choose_spec h)).1
        have hmul : a * Classical.choose h ≤ a * K := Nat.mul_le_mul_left a (le_of_lt hn)
        change 3 * (a * Classical.choose h + b) ≤ 3 * (a * K + b)
        omega
      · exact Nat.zero_le _
    have hshort_exact : ∀ (n i : ℕ), n < K → i < 2 ^ M →
        shortOutList
          (fun j : Fin (6 * K) => (bitEncode (List.replicate n false, i))[j.val]?)
          (fun j : Fin (1 + B) => ((bitEncode (List.replicate n false, i)).drop (6 * K))[j.val]?) =
        List.ofFn fun j : Fin (p.eval n) => i.testBit j.val := by
      intro n i hn hi
      have hex : ∃ (n' : ℕ) (i' : ℕ), n' < K ∧ i' < 2 ^ M ∧
          (fun j : Fin (6 * K) => (bitEncode (List.replicate n' false, i'))[j.val]?) =
            (fun j : Fin (6 * K) => (bitEncode (List.replicate n false, i))[j.val]?) ∧
          (fun j : Fin (1 + B) => ((bitEncode (List.replicate n' false, i')).drop (6 * K))[j.val]?) =
            (fun j : Fin (1 + B) => ((bitEncode (List.replicate n false, i)).drop (6 * K))[j.val]?) :=
        ⟨n, i, hn, hi, rfl, rfl⟩
      dsimp only [shortOutList]
      rw [dif_pos hex]
      set n' := Classical.choose hex
      set i' := Classical.choose (Classical.choose_spec hex)
      have hspec : n' < K ∧ i' < 2 ^ M ∧
          (fun j : Fin (6 * K) => (bitEncode (List.replicate n' false, i'))[j.val]?) =
            (fun j : Fin (6 * K) => (bitEncode (List.replicate n false, i))[j.val]?) ∧
          (fun j : Fin (1 + B) => ((bitEncode (List.replicate n' false, i')).drop (6 * K))[j.val]?) =
            (fun j : Fin (1 + B) => ((bitEncode (List.replicate n false, i)).drop (6 * K))[j.val]?) :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hlen_le : ∀ m k, m < K → k < 2 ^ M →
          (bitEncode (List.replicate m false, k)).length ≤ 6 * K + (1 + B) := by
        intro m k hm hk
        change (delimit (bitEncode (List.replicate m false)) ++ bitEncode k).length ≤ _
        rw [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_replicate]
        have hkB : (bitEncode k).length ≤ B :=
          Finset.le_sup (f := fun t => (bitEncode t).length) (Finset.mem_range.mpr hk)
        omega
      have hbe_eq : bitEncode (List.replicate n' false, i') = bitEncode (List.replicate n false, i) := by
        apply List.ext_getElem?
        intro t
        by_cases ht1 : t < 6 * K
        · exact congrFun hspec.2.2.1 ⟨t, ht1⟩
        · by_cases ht2 : t < 6 * K + (1 + B)
          · have h2 := congrFun hspec.2.2.2 ⟨t - 6 * K, by omega⟩
            simp only [List.getElem?_drop, show 6 * K + (t - 6 * K) = t by omega] at h2
            exact h2
          · rw [List.getElem?_eq_none (le_trans (hlen_le n' i' hspec.1 hspec.2.1) (by omega)),
              List.getElem?_eq_none (le_trans (hlen_le n i hn hi) (by omega))]
      have hpair := bitEncode_injective hbe_eq
      have hni : n' = n := by
        have hrep : List.replicate n' false = List.replicate n false := congrArg Prod.fst hpair
        simpa using congrArg List.length hrep
      have hii : i' = i := congrArg Prod.snd hpair
      change (List.ofFn fun j : Fin (p.eval n') => i'.testBit j.val) =
        (List.ofFn fun j : Fin (p.eval n) => i.testBit j.val)
      rw [hni, hii]
    let G : List Bool × ℕ → List Bool := fun z =>
      let inp := bitEncode z
      let v1 : Fin (6 * K) → Option Bool := fun j => inp[j.val]?
      if isShortPrefix K v1 then
        shortOutList v1 (fun j => (inp.drop (6 * K))[j.val]?)
      else
        List.replicate (a * countSixBlocks (inp.drop (6 * K)) + (a * K + b)) false
    have hG_poly : IsPolyTime G := by
      refine ⟨{
        tm := constPRGTM2 K a b M B hK ha hM φ
        inputAlphabet := Equiv.refl Bool
        outputAlphabet := Equiv.refl Bool
        time := Polynomial.C (3 * a + 7) * Polynomial.X +
          Polynomial.C (6 * K + 3 * (a * K + b) + 3 * M + B + 10)
        outputsFun := fun z => by
          let inp := bitEncode z
          let v1 : Fin (6 * K) → Option Bool := fun j => inp[j.val]?
          have hinit_eq : Turing.initList (constPRGTM2 K a b M B hK ha hM φ)
              (List.map (Equiv.refl Bool).invFun
                ((toEncoding : Computability.Encoding (List Bool × ℕ) Bool).encode z)) =
              { l := some (lblReadU ⟨0, by omega⟩), var := (fun _ => none, fun _ => none, false),
                stk := genStk K a b M B hK ha hM φ (inp.drop 0) [] } := by
            have hmap : List.map (Equiv.refl Bool).invFun inp = inp := List.map_id _
            change Turing.initList (constPRGTM2 K a b M B hK ha hM φ)
              (List.map (Equiv.refl Bool).invFun inp) = _
            rw [show (List.map (Equiv.refl Bool).invFun inp :
                List ((constPRGTM2 K a b M B hK ha hM φ).Γ
                  (constPRGTM2 K a b M B hK ha hM φ).k₀)) = inp from hmap]
            simp only [Turing.initList, constPRGTM2, List.drop_zero]
            congr 1; funext k; cases k <;> rfl
          have hhalt_eq : Option.map (Turing.haltList (constPRGTM2 K a b M B hK ha hM φ))
              (some (List.map (Equiv.refl Bool).invFun
                ((toEncoding : Computability.Encoding (List Bool) Bool).encode (G z)))) =
              some (Turing.haltList (constPRGTM2 K a b M B hK ha hM φ) (bitEncode (G z))) := by
            have hmap : List.map (Equiv.refl Bool).invFun (bitEncode (G z)) = bitEncode (G z) :=
              List.map_id _
            change some (Turing.haltList (constPRGTM2 K a b M B hK ha hM φ)
              (List.map (Equiv.refl Bool).invFun (bitEncode (G z)))) = _
            rw [show (List.map (Equiv.refl Bool).invFun (bitEncode (G z)) :
                List ((constPRGTM2 K a b M B hK ha hM φ).Γ
                  (constPRGTM2 K a b M B hK ha hM φ).k₁)) = bitEncode (G z) from hmap]
          by_cases hsh : isShortPrefix K v1 = true
          · let rem1 := inp.drop (6 * K)
            let rem2 := rem1.drop (1 + B)
            refine ⟨⟨(rem2.length + 1) + (3 * M) + (1 + B) + 1 + (6 * K), ?_⟩, ?_⟩
            · rw [hinit_eq, hhalt_eq]
              have hreadU := gen_readU K a b M B hK ha hM φ inp (6 * K) (by omega) le_rfl
                (fun _ => none) (fun j hj => by omega)
              simp only [Nat.sub_self] at hreadU
              rw [Function.iterate_add_apply, hreadU, Function.iterate_add_apply, Function.iterate_one]
              have hbr : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
                  (some { l := some lblBranch, var := (v1, fun _ => none, false),
                          stk := genStk K a b M B hK ha hM φ rem1 [] }) =
                  some { l := some (lblReadI ⟨0, by omega⟩),
                         var := (v1, fun _ => none, false),
                         stk := genStk K a b M B hK ha hM φ (rem1.drop 0) [] } := by
                change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblBranch)
                  (v1, fun _ => none, false) (genStk K a b M B hK ha hM φ rem1 [])) = _
                congr 1
                simp only [constPRGTM2, lblBranch, TM2.stepAux, hsh, cond_true, List.drop_zero]
              rw [hbr, Function.iterate_add_apply]
              have hreadI := gen_readI K a b M B hK ha hM φ v1 rem1 (1 + B) (by omega) le_rfl
                (fun _ => none) (fun j hj => by omega)
              simp only [Nat.sub_self] at hreadI
              rw [hreadI, Function.iterate_add_apply]
              have hemit := gen_emitS K a b M B hK ha hM φ v1
                (fun j : Fin (1 + B) => rem1[j.val]?) (hφ_len _ _) rem2 (3 * M) (by omega) le_rfl
              simp only [Nat.sub_self, List.take_zero, List.reverse_nil] at hemit
              rw [hemit, gen_drain]
              have hGz : bitEncode (G z) = φ v1 (fun j : Fin (1 + B) => rem1[j.val]?) := by
                dsimp only [G, φ, inp, v1, rem1]; rw [if_pos hsh]
              rw [hGz]
            · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                rem2, rem1, List.length_drop]
              have hlen_le : inp.length ≤ (3 * a + 7) * inp.length :=
                Nat.le_mul_of_pos_left _ (by omega)
              change (inp.length - 6 * K - (1 + B) + 1) + 3 * M + (1 + B) + 1 + 6 * K ≤
                (3 * a + 7) * inp.length + (6 * K + 3 * (a * K + b) + 3 * M + B + 10)
              omega
          · let rem1 := inp.drop (6 * K)
            have hloop := gen_loop K a b M B hK ha hM φ rem1.length rem1 (a * K + b) le_rfl
            refine ⟨⟨loopSteps a rem1 + 3 * (a * K + b) + 1 + 6 * K, ?_⟩, ?_⟩
            · rw [hinit_eq, hhalt_eq]
              have hreadU := gen_readU K a b M B hK ha hM φ inp (6 * K) (by omega) le_rfl
                (fun _ => none) (fun j hj => by omega)
              simp only [Nat.sub_self] at hreadU
              rw [Function.iterate_add_apply, hreadU, Function.iterate_add_apply, Function.iterate_one]
              have hshf : isShortPrefix K v1 = false := by
                cases h : isShortPrefix K v1 <;> simp_all
              have hbr : flip bind (constPRGTM2 K a b M B hK ha hM φ).step
                  (some { l := some lblBranch, var := (v1, fun _ => none, false),
                          stk := genStk K a b M B hK ha hM φ rem1 [] }) =
                  some { l := some (lblEmitI ⟨0, by have := Nat.mul_pos ha hK; omega⟩),
                         var := (v1, fun _ => none, false),
                         stk := genStk K a b M B hK ha hM φ rem1 [] } := by
                change some (TM2.stepAux ((constPRGTM2 K a b M B hK ha hM φ).m lblBranch)
                  (v1, fun _ => none, false) (genStk K a b M B hK ha hM φ rem1 [])) = _
                congr 1
                simp only [constPRGTM2, lblBranch, TM2.stepAux, hshf, cond_false]
              rw [hbr, Function.iterate_add_apply]
              have hemitI := gen_emitI K a b M B hK ha hM φ (v1, fun _ => none, false) rem1
                (3 * (a * K + b)) (by have := Nat.mul_pos ha hK; omega) le_rfl
              simp only [Nat.sub_self, List.ofFn_zero, List.reverse_nil] at hemitI
              rw [hemitI, hloop.2]
              have hGz : bitEncode (G z) =
                  bitEncode (List.replicate (a * countSixBlocks rem1 + (a * K + b)) false) := by
                dsimp only [G, inp, v1, rem1]; rw [if_neg hsh]
              rw [hGz]
            · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                rem1]
              have hmul : (3 * a + 7) * (inp.length - 6 * K) ≤ (3 * a + 7) * inp.length :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              change loopSteps a rem1 + 3 * (a * K + b) + 1 + 6 * K ≤
                (3 * a + 7) * inp.length + (6 * K + 3 * (a * K + b) + 3 * M + B + 10)
              have ht_le' : loopSteps a rem1 ≤ (3 * a + 7) * (inp.length - 6 * K) + 2 := by
                simpa [rem1, List.length_drop] using hloop.1
              omega
      }⟩
    refine ⟨Polynomial.C (2 ^ M), G, hG_poly, fun x => ?_⟩
    simp only [Polynomial.eval_C]
    refine ⟨Nat.pow_pos (by decide), ?_, ?_⟩
    · intro i hi
      by_cases hxK : x.length < K
      · have hsh := isShortPrefix_replicate_false_lt K x.length hxK i
        have hGval : G (List.replicate x.length false, i) =
            List.ofFn fun j : Fin (p.eval x.length) => i.testBit j.val := by
          dsimp only [G]
          rw [if_pos hsh]
          exact hshort_exact x.length i hxK hi
        rw [hGval, List.length_ofFn]
      · have hge : K ≤ x.length := by omega
        have hsh := isShortPrefix_replicate_false_ge K x.length hge i
        have hdrop : (bitEncode (List.replicate x.length false, i)).drop (6 * K) =
            (List.replicate (x.length - K) [true, true, true, false, true, false]).flatten ++
              false :: bitEncode i := by
          change (delimit (bitEncode (List.replicate x.length false)) ++ bitEncode i).drop (6 * K) = _
          rw [delimit_bitEncode_replicate_false, List.append_assoc, List.singleton_append]
          have hsplit : x.length = K + (x.length - K) := by omega
          conv_lhs => rw [hsplit, List.replicate_add, List.flatten_append, List.append_assoc]
          have hlenK : ((List.replicate K [true, true, true, false, true, false]).flatten).length = 6 * K := by
            simp [List.length_flatten, List.map_replicate, List.sum_replicate]; omega
          rw [List.drop_append, hlenK, Nat.sub_self, List.drop_of_length_le (by rw [hlenK]),
            List.nil_append, List.drop_zero]
        have hGval : G (List.replicate x.length false, i) =
            List.replicate (p.eval x.length) false := by
          dsimp only [G]
          rw [if_neg (by rw [hsh]; decide), hdrop, countSixBlocks_replicate_false,
            poly_eval_of_natDegree_one hp1]
          congr 1
          have : a * (x.length - K) + (a * K + b) = a * x.length + b := by
            have h1 : a * (x.length - K) + a * K = a * x.length := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hge]
            omega
          exact this
        rw [hGval, List.length_replicate]
    · by_cases hxK : x.length < K
      · have hleM : p.eval x.length ≤ M := by
          rw [poly_eval_of_natDegree_one hp1]
          have := Nat.mul_le_mul_left a (le_of_lt hxK)
          change a * x.length + b ≤ a * K + b
          omega
        have hfilt : ((Finset.range (2 ^ M)).filter fun i =>
              R (x, G (List.replicate x.length false, i)) = true) =
            ((Finset.range (2 ^ M)).filter fun i =>
              R (x, List.ofFn fun j : Fin (p.eval x.length) => i.testBit j.val) = true) := by
          apply Finset.filter_congr
          intro i hi
          have hsh := isShortPrefix_replicate_false_lt K x.length hxK i
          have hGval : G (List.replicate x.length false, i) =
              List.ofFn fun j : Fin (p.eval x.length) => i.testBit j.val := by
            dsimp only [G]; rw [if_pos hsh]
            exact hshort_exact x.length i hxK (Finset.mem_range.mp hi)
          rw [hGval]
        rw [hfilt, card_filter_testBit_range (p.eval x.length) M hleM
          (fun r => R (x, List.ofFn r) = true)]
        have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - p.eval x.length) * (2 : ℚ) ^ (p.eval x.length) := by
          rw [← pow_add, Nat.sub_add_cancel hleM]
        have hne : (2 : ℚ) ^ (M - p.eval x.length) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, hpow,
          mul_div_mul_left _ _ hne, sub_self, abs_zero]
        norm_num
      · have hge : K ≤ x.length := by omega
        have hRind : ∀ r, R (x, r) = R (x, []) :=
          tm2_const_time_R_indep cR h0 x (le_trans hKR hge)
        cases hval : R (x, [])
        · simp [hRind, hval]
        · have hne1 : ((2 : ℚ) ^ M) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hne2 : ((2 : ℚ) ^ (p.eval x.length)) ≠ 0 := pow_ne_zero _ (by norm_num)
          simp only [hRind, hval, Finset.filter_true, Finset.card_range, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
            div_self hne1, div_self hne2, sub_self, abs_zero]
          norm_num
  · by_cases hdeg1 : cR.time.natDegree = 1
    · exact h1 p R hp3 hp1 cR hdeg1
    · exact h2 p R hp3 hp1 cR (by omega)

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
