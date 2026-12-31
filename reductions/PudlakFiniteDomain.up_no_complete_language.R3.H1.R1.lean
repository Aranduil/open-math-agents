import OMAReductions.R_PudlakFiniteDomain_up_no_complete_language_R3

/-
Reduction of `PudlakFiniteDomain.up_no_complete_language.R3.H1` (Hartmanis–Hemachandra /
Pudlák conjecture: no `UP`-complete language accepts the empty string `[]`).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. Explicit 1-step `FinTM2` construction proving `constFalse := fun _ => false` belongs to `UP`,
   yielding unconditional nontriviality `∃ y₀, L y₀ = false` for every `UP`-complete `L`.
2. **Constant-Time Unambiguous Verifier Impossibility (`cR.time.natDegree = 0` with `p ≠ 0`):**
   For any `UP`-complete language `L` with `{x | L x = true}.Infinite` and unambiguous verifier
   `(p, R, cR)` having `p ≠ 0`, `cR.time.natDegree = 0` is impossible: since `{x | x.length < M}`
   is finite, there exists `x` with `L x = true` and `x.length ≥ max (K + 1) 1`; since `p ≠ 0`,
   `1 ≤ p.eval x.length`, and `FinTM2` pair prefix-blindness forces `R (x, []) = true` and
   `R (x, [false]) = true`, contradicting `UP` witness uniqueness `[] = [false]`.

The surviving `UP`-complete languages accepting `[]` are split cleanly into the degenerate
finite-or-witness-free regime (`{x | L x = true}.Finite ∨ p = 0`, `H1`) and the genuine infinite
non-constant-time regime (`{x | L x = true}.Infinite`, `p ≠ 0`, `1 ≤ cR.time.natDegree`, `H2`).
-/

namespace OMA.R_PudlakFiniteDomain_up_no_complete_language_R3_H1_R1

open ComplexityTheory PudlakFiniteDomain BitstringEncoding Turing

private def constBoolFinTM2 (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    TM2.Stmt.pop () (fun _ a => a.isSome)
      (TM2.Stmt.branch id (TM2.Stmt.goto (fun _ => ())) (TM2.Stmt.push () (fun _ => b) TM2.Stmt.halt))

private lemma constBoolFinTM2_steps (b : Bool) (l : List Bool) (v : Bool) :
    (flip bind (constBoolFinTM2 b).step)^[l.length + 1]
      (some ({ l := some (), var := v, stk := fun _ => l } : (constBoolFinTM2 b).Cfg)) =
    some ({ l := none, var := false, stk := fun _ => [b] } : (constBoolFinTM2 b).Cfg) := by
  induction l generalizing v with
  | nil =>
    have hstk : Function.update (Function.update (fun _ : Unit => ([] : List Bool)) () []) () [b] =
        (fun _ : Unit => [b]) := by
      funext u; cases u; rfl
    exact congrArg (fun S => some ({ l := none, var := false, stk := S } : (constBoolFinTM2 b).Cfg)) hstk
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    have hstk : Function.update (fun _ : Unit => a :: rest) () rest = (fun _ : Unit => rest) := by
      funext u; cases u; rfl
    have hstep : (constBoolFinTM2 b).step
        ({ l := some (), var := v, stk := fun _ => a :: rest } : (constBoolFinTM2 b).Cfg) =
        some ({ l := some (), var := true, stk := fun _ => rest } : (constBoolFinTM2 b).Cfg) :=
      congrArg (fun S => some ({ l := some (), var := true, stk := S } : (constBoolFinTM2 b).Cfg)) hstk
    change (flip bind (constBoolFinTM2 b).step)^[rest.length + 1]
      ((constBoolFinTM2 b).step ({ l := some (), var := v, stk := fun _ => a :: rest } : (constBoolFinTM2 b).Cfg)) = _
    rw [hstep]
    exact ih true

private lemma isPolyTime_const_pair_bool (b : Bool) :
    IsPolyTime (fun _ : List Bool × List Bool => b) := by
  refine ⟨{
    tm := constBoolFinTM2 b
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_ }⟩
  refine ⟨⟨(bitEncode p).length + 1, ?_⟩, ?_⟩
  · have hinit : Turing.initList (constBoolFinTM2 b) (bitEncode p) =
        ({ l := some (), var := false, stk := fun _ => bitEncode p } : (constBoolFinTM2 b).Cfg) := by
      unfold Turing.initList
      congr 1
    have hhalt : ({ l := none, var := false, stk := fun _ => [b] } : (constBoolFinTM2 b).Cfg) =
        Turing.haltList (constBoolFinTM2 b) [b] := by
      unfold Turing.haltList
      congr 1
    have hrun : (flip bind (constBoolFinTM2 b).step)^[(bitEncode p).length + 1]
        (some (Turing.initList (constBoolFinTM2 b) (bitEncode p))) =
      some (Turing.haltList (constBoolFinTM2 b) [b]) := by
      rw [hinit, ← hhalt]
      exact constBoolFinTM2_steps b (bitEncode p) false
    have hm1 : (List.map (Equiv.refl Bool).invFun (bitEncode p) :
        List ((constBoolFinTM2 b).Γ (constBoolFinTM2 b).k₀)) = bitEncode p :=
      List.map_id (bitEncode p)
    have hm2 : (List.map (Equiv.refl Bool).invFun [b] :
        List ((constBoolFinTM2 b).Γ (constBoolFinTM2 b).k₁)) = [b] := rfl
    change (flip bind (constBoolFinTM2 b).step)^[(bitEncode p).length + 1]
        (some (Turing.initList (constBoolFinTM2 b)
          (List.map (Equiv.refl Bool).invFun (bitEncode p)))) =
      Option.map (Turing.haltList (constBoolFinTM2 b))
        (some (List.map (Equiv.refl Bool).invFun [b]))
    rw [Option.map_some, hm1, hm2]
    exact hrun
  · change (bitEncode p).length + 1 ≤ (Polynomial.X + Polynomial.C 1).eval (bitEncode p).length
    simp

private lemma constFalse_mem_UP : (fun _ : List Bool => false) ∈ UP := by
  refine ⟨0, fun _ => false, isPolyTime_const_pair_bool false, ?_, ?_⟩
  · intro x; simp
  · intro x w w' _ _ h; cases h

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
      have hmul : (m + 1) * finTM2PopBound tm = m * finTM2PopBound tm + finTM2PopBound tm :=
        Nat.add_mul m 1 (finTM2PopBound tm) |> fun e => by simpa [Nat.one_mul] using e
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
            have e : (m + 1) * finTM2ReadBound tm = m * finTM2ReadBound tm + finTM2ReadBound tm :=
              Nat.add_mul m 1 (finTM2ReadBound tm) |> fun h => by simpa [Nat.one_mul] using h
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

private lemma bitEncode_list_bool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    change delimit [b] ++ bitEncode (t ++ l₂) = (delimit [b] ++ bitEncode t) ++ bitEncode l₂
    rw [ih, List.append_assoc]

private lemma delimit_append_prefix (l₁ l₂ : List Bool) :
    ∃ r : List Bool, delimit (l₁ ++ l₂) = l₁.flatMap (fun b => [true, b]) ++ r := by
  induction l₁ with
  | nil => exact ⟨delimit l₂, by simp⟩
  | cons b t ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    change true :: b :: delimit (t ++ l₂) = true :: b :: (t.flatMap (fun x => [true, x]) ++ r)
    rw [hr]

private lemma flatMap_double_length (l : List Bool) :
    (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private lemma tm2_const_time_pair_k0_ne_k1 {R : (List Bool × List Bool) → Bool}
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
    rw [initList_stk_k0, List.length_map]
    change 6 * (C * B + 1) + 1 ≤
      (delimit (bitEncode (List.replicate (C * B + 1) false)) ++ bitEncode ([] : List Bool)).length
    rw [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_replicate]
    simp; omega
  have hhalt : ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [R p])).stk c.tm.k₀).length = 1 := by
    rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map]; rfl
  have hmul : m * B ≤ C * B := Nat.mul_le_mul_right B hm_le_C
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (bitEncode p))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [R p])).stk c.tm.k₀).length + m * B at hpop
  omega

private lemma tm2_const_time_pair_witness_indep {R : (List Bool × List Bool) → Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
      (toEncoding : Computability.Encoding Bool Bool).encode R)
    (hdeg : c.time.natDegree = 0)
    (y w₁ w₂ : List Bool)
    (hylen : c.time.eval 0 * finTM2ReadBound c.tm ≤ y.length) :
    R (y, w₁) = R (y, w₂) := by
  have hk_ne : c.tm.k₀ ≠ c.tm.k₁ := tm2_const_time_pair_k0_ne_k1 c hdeg
  let C : ℕ := c.time.eval 0
  let Bd : ℕ := finTM2ReadBound c.tm
  obtain ⟨⟨m₁, hm1eval⟩, hm1le⟩ := c.outputsFun (y, w₁)
  obtain ⟨⟨m₂, hm2eval⟩, _⟩ := c.outputsFun (y, w₂)
  have hm1_le_C : m₁ ≤ C := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (bitEncode (y, w₁)).length
    have h1 : m₁ ≤ c.time.eval (bitEncode (y, w₁)).length := hm1le
    omega
  obtain ⟨r, hr⟩ := delimit_append_prefix (bitEncode y) []
  rw [List.append_nil] at hr
  let prefBits : List Bool := (bitEncode y).flatMap (fun b => [true, b])
  have hstk_init : StkPrefEq c.tm.k₀ (m₁ * Bd)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (y, w₁)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (y, w₂)))).stk := by
    refine ⟨fun k hk => by simp [Turing.initList, hk],
      List.map c.inputAlphabet.invFun prefBits,
      List.map c.inputAlphabet.invFun (r ++ bitEncode w₁),
      List.map c.inputAlphabet.invFun (r ++ bitEncode w₂), ?_, ?_, ?_⟩
    · rw [initList_stk_k0, ← List.map_append]
      congr 1
      change delimit (bitEncode y) ++ bitEncode w₁ = prefBits ++ (r ++ bitEncode w₁)
      rw [hr, List.append_assoc]
    · rw [initList_stk_k0, ← List.map_append]
      congr 1
      change delimit (bitEncode y) ++ bitEncode w₂ = prefBits ++ (r ++ bitEncode w₂)
      rw [hr, List.append_assoc]
    · rw [List.length_map, flatMap_double_length, bitEncode_list_bool_length]
      have hmul : m₁ * Bd ≤ c.time.eval 0 * finTM2ReadBound c.tm :=
        Nat.mul_le_mul_right Bd hm1_le_C
      omega
  obtain ⟨cfg₂', hrun₂, hl', _, hstk'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (y, w₁))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (y, w₂))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₁)]))
      rfl rfl hstk_init hm1eval
  have hl_halt1 : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₁)])).l = none := rfl
  have hl_halt2 : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₂)])).l = none := rfl
  have hcfg_eq : cfg₂' = Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₂)]) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂ hm2eval (hl'.symm.trans hl_halt1) hl_halt2
  have hk1_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₁)])).stk c.tm.k₁ =
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun [R (y, w₂)])).stk c.tm.k₁ := by
    rw [← hcfg_eq]
    exact hstk'.1 c.tm.k₁ (Ne.symm hk_ne)
  rw [haltList_stk_k1, haltList_stk_k1] at hk1_eq
  simp only [List.map_cons, List.map_nil] at hk1_eq
  exact c.outputAlphabet.symm.injective (List.cons.inj hk1_eq).1

private lemma finite_list_bool_length_le (N : ℕ) :
    Set.Finite {l : List Bool | l.length ≤ N} := by
  induction N with
  | zero =>
    have hsub : {l : List Bool | l.length ≤ 0} ⊆ {[]} := by
      intro l hl
      change l.length ≤ 0 at hl
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    exact (Set.finite_singleton []).subset hsub
  | succ n ih =>
    have hsub : {l : List Bool | l.length ≤ n + 1} ⊆
        {[]} ∪ ((fun t => true :: t) '' {l : List Bool | l.length ≤ n}) ∪
          ((fun t => false :: t) '' {l : List Bool | l.length ≤ n}) := by
      intro l hl
      change l.length ≤ n + 1 at hl
      cases l with
      | nil => exact Or.inl (Or.inl rfl)
      | cons b t =>
        have ht : t.length ≤ n := by simp only [List.length_cons] at hl; omega
        cases b with
        | true => exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
        | false => exact Or.inr ⟨t, ht, rfl⟩
    exact (((Set.finite_singleton []).union (ih.image _)).union (ih.image _)).subset hsub

private lemma poly_eval_pos_of_ne_zero {p : Polynomial ℕ} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ p.eval n := by
  have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  rcases hsupp with ⟨e, he⟩
  have hcoeff : 1 ≤ p.coeff e := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp he)
  have hpow : 1 ≤ n ^ e := one_le_pow₀ hn
  have hterm : 1 ≤ p.coeff e * n ^ e := Nat.mul_pos hcoeff hpow
  have hle : p.coeff e * n ^ e ≤ p.eval n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun i => p.coeff i * n ^ i) (fun i _ => Nat.zero_le _) he
  omega

/-- Degenerate `UP`-complete language accepting `[]` whose accepting set is finite or which
admits a witness-free (`p = 0`) `UP` verifier. -/
def H1 : Prop :=
  ¬ ∃ L : DecisionProblem, IsCompleteFor UP L ∧ L [] = true ∧ (∃ y₀, L y₀ = false) ∧
    ({x | L x = true}.Finite ∨
      ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧ ∀ x, L x ↔ R (x, []))

/-- Infinite `UP`-complete language accepting `[]` whose unambiguous verifier has nonzero
witness bound `p ≠ 0` and super-constant time (`1 ≤ cR.time.natDegree`). -/
def H2 : Prop :=
  ¬ ∃ L : DecisionProblem, IsCompleteFor UP L ∧ L [] = true ∧ (∃ y₀, L y₀ = false) ∧
    {x | L x = true}.Infinite ∧
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
      (cR : TM2ComputableInPolyTime
        (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
        (toEncoding : Computability.Encoding Bool Bool).encode R),
      p ≠ 0 ∧ 1 ≤ cR.time.natDegree ∧
      (∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) ∧
      ∀ x w w', w.length ≤ p.eval x.length → w'.length ≤ p.eval x.length →
        R (x, w) → R (x, w') → w = w'

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_up_no_complete_language_R3.H1 := by
  intro h1 h2
  rintro ⟨L, hLcomp, hLnil⟩
  have hLfalse : ∃ y₀, L y₀ = false := by
    obtain ⟨f, _, hred⟩ := hLcomp.2 (fun _ => false) constFalse_mem_UP
    exact ⟨f [], (hred []).symm⟩
  by_cases hfin : {x | L x = true}.Finite
  · exact h1 ⟨L, hLcomp, hLnil, hLfalse, Or.inl hfin⟩
  have hinf : {x | L x = true}.Infinite := hfin
  rcases hLcomp.1 with ⟨p, R, ⟨cR⟩, hacc, huniq⟩
  by_cases hp0 : p = 0
  · refine h1 ⟨L, hLcomp, hLnil, hLfalse, Or.inr ⟨R, ⟨cR⟩, fun x => ?_⟩⟩
    rw [hacc x]
    constructor
    · rintro ⟨w, hwlen, hRw⟩
      rw [hp0, Polynomial.eval_zero] at hwlen
      have hwnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hwlen)
      rwa [hwnil] at hRw
    · intro hR0
      exact ⟨[], by simp, hR0⟩
  by_cases hdeg0 : cR.time.natDegree = 0
  · let M : ℕ := max (cR.time.eval 0 * finTM2ReadBound cR.tm) 1
    have hfinM : Set.Finite {x : List Bool | x.length ≤ M} := finite_list_bool_length_le M
    have hex_long : ∃ x : List Bool, L x = true ∧ M < x.length := by
      by_contra hall
      have hsub : {x | L x = true} ⊆ {x : List Bool | x.length ≤ M} := by
        intro x hx
        by_contra hgt
        exact hall ⟨x, hx, Nat.lt_of_not_ge hgt⟩
      exact hinf (hfinM.subset hsub)
    rcases hex_long with ⟨x, hLx, hxlen⟩
    have hxK : cR.time.eval 0 * finTM2ReadBound cR.tm ≤ x.length :=
      le_trans (le_max_left _ _) (le_of_lt hxlen)
    have hx1 : 1 ≤ x.length := le_trans (le_max_right _ _) (le_of_lt hxlen)
    have hpge1 : 1 ≤ p.eval x.length := poly_eval_pos_of_ne_zero hp0 hx1
    obtain ⟨w₀, _, hRw0⟩ := (hacc x).mp hLx
    have hRnil : R (x, []) = true :=
      (tm2_const_time_pair_witness_indep cR hdeg0 x w₀ [] hxK).symm.trans hRw0
    have hRone : R (x, [false]) = true :=
      (tm2_const_time_pair_witness_indep cR hdeg0 x w₀ [false] hxK).symm.trans hRw0
    have heq : ([] : List Bool) = [false] :=
      huniq x [] [false] (by simp) (by simpa using hpge1) hRnil hRone
    cases heq
  · exact h2 ⟨L, hLcomp, hLnil, hLfalse, hinf, p, R, cR, hp0, by omega, hacc, huniq⟩

end OMA.R_PudlakFiniteDomain_up_no_complete_language_R3_H1_R1
