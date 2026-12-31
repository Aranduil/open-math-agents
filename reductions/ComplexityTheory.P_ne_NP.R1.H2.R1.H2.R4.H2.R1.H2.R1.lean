import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1

/-
# Unconditional Constant-Time `FinTM2` Prefix-Blindness (`deg = 0`) for `ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R1.H2` (Half-Vertex-Cover `∉ P`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1.H2` (every sound polytime decider `D`
for half-size Vertex Cover misses some YES instance) by proving unconditionally inside `main` that
NO constant-time `FinTM2` (`c.time.natDegree = 0`) is a sound decider for all YES instances:
1. **Universal `FinTM2` Pop-Depth & Prefix-Blindness Bounds (`tm2_steps_stk_pop`,
   `tm2_const_time_prefix_eq`):**
   - If `tm.k₀ = tm.k₁`, `tm2_steps_stk_pop` forces `3 * x.length ≤ 1 + C * D`, impossible for
     long inputs `x`.
   - If `tm.k₀ ≠ tm.k₁`, any two inputs whose `bitEncode` shares a prefix of length `≥ C * R`
     produce identical `Bool` outputs in `≤ C` steps (`tm2_const_time_prefix_eq`).
2. **Planted-Clique vs. Empty-Graph Separation:** set `k := C * R + 2` and `m := 2 * k + 4`:
   - `x₁ := List.replicate (m * m) false` (empty graph on `m` vertices) satisfies `vcover x₁`
     with `c = []`.
   - `x₂` is `false` on the first `k * m` entries (all rows `< k`) and places a `(k + 4)`-clique
     on `{k, ..., 2 * k + 3}`. Any vertex cover of a `(k + 4)`-clique omits at most 1 clique
     vertex, so `c.length ≥ k + 3`, contradicting `2 * c.length ≤ m = 2 * k + 4`.
   - Thus `¬ vcover x₂`, hence `D x₂ = false` by soundness, hence `D x₁ = D x₂ = false` by
     prefix-blindness (`3 * (k * m) ≥ C * R`).

Splits remaining `1 ≤ c.time.natDegree` deciders into linear-time (`c.time.natDegree = 1`, `H1`)
and super-linear (`2 ≤ c.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R1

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
    simp only [TM2.stepAux, stmtReadDepth, add_zero, true_and] at h ⊢
    exact h
  | halt =>
    simp only [TM2.stepAux, stmtReadDepth, add_zero, true_and] at h ⊢
    exact h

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

private lemma tm2_const_time_prefix_eq {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D)
    (hdeg : c.time.natDegree = 0)
    (p s₁ s₂ : List Bool) (hp : c.time.eval 0 * finTM2ReadBound c.tm ≤ 3 * p.length) :
    D (p ++ s₁) = D (p ++ s₂) := by
  have hk : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_bool_k0_ne_k1 c hdeg
  obtain ⟨⟨m₁, hm1⟩, hm1le⟩ := c.outputsFun (p ++ s₁)
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun (p ++ s₂)
  have hm1_le_C : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode (p ++ s₁)).length
    have h1 : m₁ ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode (p ++ s₁)).length :=
      hm1le
    omega
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (p ++ s₁)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (p ++ s₂)))).stk := by
    refine ⟨fun k hne => ?_,
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode p),
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode s₁),
      List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode s₂), ?_, ?_, ?_⟩
    · dsimp only [Turing.initList]; rw [dif_neg hne, dif_neg hne]
    · rw [initList_stk_k0, bitEncode_list_bool_append, List.map_append]
    · rw [initList_stk_k0, bitEncode_list_bool_append, List.map_append]
    · rw [List.length_map, bitEncode_list_bool_length]
      have : m₁ * finTM2ReadBound c.tm ≤ c.time.eval 0 * finTM2ReadBound c.tm :=
        Nat.mul_le_mul_right _ hm1_le_C
      omega
  obtain ⟨cfg₂', hrun₂', hl₂', _, hstk₂'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (p ++ s₁))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (p ++ s₂))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D (p ++ s₁)))))
      rfl rfl hstk hm1
  have hcfg_eq : cfg₂' = Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (D (p ++ s₂)))) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂' hm2 (by simpa [Turing.haltList] using hl₂'.symm) rfl
  have hstk1 := hstk₂'.1 c.tm.k₁ (Ne.symm hk)
  rw [hcfg_eq, haltList_stk_k1, haltList_stk_k1] at hstk1
  have hmap : BitstringEncoding.bitEncode (D (p ++ s₁)) = BitstringEncoding.bitEncode (D (p ++ s₂)) :=
    List.map_injective_iff.mpr c.outputAlphabet.symm.injective hstk1
  exact BitstringEncoding.bitEncode_injective hmap

/- #### Part 2: Planted-Clique vs. Empty-Graph Witness Discharging `deg = 0` -/

private lemma const_time_vcover_fails (D : List Bool → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D)
    (hdeg : c.time.natDegree = 0)
    (hsound : ∀ x, D x = true →
      ∃ (m : ℕ) (vc : List ℕ), 0 < m ∧ x.length = m * m ∧
        vc.Nodup ∧ 2 * vc.length ≤ m ∧ (∀ i ∈ vc, i < m) ∧
        ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ vc ∨ j ∈ vc) :
    ∃ x, (∃ (m : ℕ) (vc : List ℕ), 0 < m ∧ x.length = m * m ∧
      vc.Nodup ∧ 2 * vc.length ≤ m ∧ (∀ i ∈ vc, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ vc ∨ j ∈ vc) ∧
      D x = false := by
  let k : ℕ := c.time.eval 0 * finTM2ReadBound c.tm + 2
  let m : ℕ := 2 * k + 4
  let p : List Bool := List.replicate (k * m) false
  let s₁ : List Bool := List.replicate ((k + 4) * m) false
  let s₂ : List Bool := List.ofFn fun idx : Fin ((k + 4) * m) => decide (k ≤ idx.val % m)
  have hlen1 : (p ++ s₁).length = m * m := by
    simp only [p, s₁, m, List.length_append, List.length_replicate]; ring
  have hlen2 : (p ++ s₂).length = m * m := by
    simp only [p, s₂, m, List.length_append, List.length_replicate, List.length_ofFn]; ring
  have hv1 : ∃ (m' : ℕ) (vc : List ℕ), 0 < m' ∧ (p ++ s₁).length = m' * m' ∧
      vc.Nodup ∧ 2 * vc.length ≤ m' ∧ (∀ i ∈ vc, i < m') ∧
      ∀ i < m', ∀ j < m', i < j → (p ++ s₁)[i * m' + j]? = some true → i ∈ vc ∨ j ∈ vc := by
    refine ⟨m, [], by omega, hlen1, List.nodup_nil, by simp, by simp, fun i _ j _ _ hget => ?_⟩
    have hrep : p ++ s₁ = List.replicate (m * m) false := by
      simp only [p, s₁, ← List.replicate_add]
      congr 1; simp only [m]; ring
    rw [hrep] at hget
    have hlt : i * m + j < m * m := by
      by_contra hge
      rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)] at hget; cases hget
    rw [List.getElem?_replicate, if_pos hlt] at hget; cases hget
  have hnv2 : ¬ ∃ (m' : ℕ) (vc : List ℕ), 0 < m' ∧ (p ++ s₂).length = m' * m' ∧
      vc.Nodup ∧ 2 * vc.length ≤ m' ∧ (∀ i ∈ vc, i < m') ∧
      ∀ i < m', ∀ j < m', i < j → (p ++ s₂)[i * m' + j]? = some true → i ∈ vc ∨ j ∈ vc := by
    rintro ⟨m', vc, _, hlen', hnd, hcard, _, hcov⟩
    have hmm : m' = m := by
      rw [hlen2] at hlen'
      rcases lt_trichotomy m' m with hlt | heq | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · exact heq
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    subst hmm
    let cliq : Finset ℕ := Finset.Ico k m
    let miss : Finset ℕ := cliq.filter (fun v => v ∉ vc)
    have hmiss_le : miss.card ≤ 1 := by
      by_contra hgt
      have h1lt : 1 < miss.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hak : k ≤ a ∧ a < m := Finset.mem_Ico.mp ha'.1
      have hbk : k ≤ b ∧ b < m := Finset.mem_Ico.mp hb'.1
      have hedge : ∀ u v, k ≤ u → u < m → k ≤ v → v < m → u < v →
          (p ++ s₂)[u * m + v]? = some true := by
        intro u v huk hum hvk hvm huv
        have hidx_ge : k * m ≤ u * m + v := by
          have := Nat.mul_le_mul_right m huk; omega
        have hsub_lt : u * m + v - k * m < (k + 4) * m := by
          have h1 : (u + 1) * m ≤ m * m := Nat.mul_le_mul_right m hum
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : m * m = k * m + (k + 4) * m := by simp only [m]; ring
          omega
        have hplen : p.length = k * m := List.length_replicate
        rw [List.getElem?_append_right (by omega), hplen]
        have hget : s₂[u * m + v - k * m]? = some (decide (k ≤ (u * m + v - k * m) % m)) := by
          simp only [s₂, List.getElem?_ofFn, dif_pos hsub_lt]
        rw [hget]
        have hmod : (u * m + v - k * m) % m = v := by
          have hrew : u * m + v - k * m = (u - k) * m + v := by
            have : k * m ≤ u * m := Nat.mul_le_mul_right m huk
            rw [Nat.sub_mul]; omega
          rw [hrew, Nat.mul_add_mod_of_lt hvm]
        rw [hmod, decide_eq_true hvk]
      rcases lt_or_gt_of_ne hab with hlt | hgt'
      · rcases hcov a hak.2 b hbk.2 hlt (hedge a b hak.1 hak.2 hbk.1 hbk.2 hlt) with h1 | h2
        · exact ha'.2 h1
        · exact hb'.2 h2
      · rcases hcov b hbk.2 a hak.2 hgt' (hedge b a hbk.1 hbk.2 hak.1 hak.2 hgt') with h1 | h2
        · exact hb'.2 h1
        · exact ha'.2 h2
    have hcliq_card : cliq.card = k + 4 := by
      simp only [cliq, Nat.card_Ico, m]; omega
    have hcliq_sub : cliq ⊆ vc.toFinset ∪ miss := by
      intro v hv
      by_cases hvc : v ∈ vc
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvc)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvc⟩)
    have hle1 : cliq.card ≤ (vc.toFinset ∪ miss).card := Finset.card_le_card hcliq_sub
    have hle2 : (vc.toFinset ∪ miss).card ≤ vc.toFinset.card + miss.card :=
      Finset.card_union_le _ _
    have hle3 : vc.toFinset.card ≤ vc.length := List.toFinset_card_le vc
    omega
  have hd2 : D (p ++ s₂) = false := by
    cases h : D (p ++ s₂)
    · rfl
    · exact False.elim (hnv2 (hsound _ h))
  have hd12 : D (p ++ s₁) = D (p ++ s₂) := by
    apply tm2_const_time_prefix_eq c hdeg p s₁ s₂
    have hp_len : p.length = k * m := List.length_replicate
    have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
    omega
  exact ⟨p ++ s₁, hv1, hd12.trans hd2⟩

/-- Every sound linear-time (`c.time.natDegree = 1`) `FinTM2` decider for half-size Vertex Cover
misses some YES instance. -/
def H1 : Prop :=
  let vcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 2 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  ∀ (D : List Bool → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D),
    c.time.natDegree = 1 →
    (∀ x, D x = true → vcover x) → ∃ x, vcover x ∧ D x = false

/-- Every sound super-linear (`2 ≤ c.time.natDegree`) `FinTM2` decider for half-size Vertex Cover
misses some YES instance. -/
def H2 : Prop :=
  let vcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 2 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  ∀ (D : List Bool → Bool)
    (c : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode D),
    2 ≤ c.time.natDegree →
    (∀ x, D x = true → vcover x) → ∃ x, vcover x ∧ D x = false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1.H2 := fun h1 h2 => by
  intro D hD hsound
  obtain ⟨c⟩ := hD
  by_cases h0 : c.time.natDegree = 0
  · exact const_time_vcover_fails D c h0 hsound
  · by_cases hdeg1 : c.time.natDegree = 1
    · exact h1 D c hdeg1 hsound
    · exact h2 D c (by omega) hsound

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R1
