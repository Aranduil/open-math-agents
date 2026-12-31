import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3

/-
Reduction of `PudlakFiniteDomain.sat_no_p_optimal_proof_system.R3.H1` (Pudlák's conjecture `SAT`:
no `NP`-complete language has a p-optimal proof system).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. Explicit 1-step `FinTM2` constructions proving `constTrue := fun _ => true` and
   `constFalse := fun _ => false` both belong to `NP`, yielding unconditional nontriviality
   `(∃ y₁, L y₁ = true) ∧ (∃ y₀, L y₀ = false)` for every `NP`-complete `L` (and discarding the
   redundant `Nonempty DecisionProblem` assumption).
2. **Unconditional Impossibility of 0-Step Proof Systems (`cP.time = 0`):** If `cP.time = 0`,
   the initial label `some cP.tm.main` cannot equal the halted label `none`, closing `cP.time = 0`
   for EVERY `FinTM2` computing `P`.
3. **Unconditional Impossibility of Constant-Time Separate-Stack Proof Systems
   (`cP.time.natDegree = 0 ∧ cP.tm.k₀ ≠ cP.tm.k₁`) for Infinite `NP`-Complete Languages:**
   By `FinTM2` prefix-blindness, `P π` depends only on `(bitEncode π).take K` where
   `K = cP.time.eval 0 * finTM2ReadBound cP.tm`, forcing `{y | L y = true} = Set.range P` to be
   finite (covered by `{l : List Bool | l.length ≤ K}`).

The surviving regime splits cleanly into finite `NP`-complete languages (`H1`) and infinite
`NP`-complete languages with a p-optimal proof system `cP` satisfying `cP.time ≠ 0` and
`1 ≤ cP.time.natDegree ∨ cP.tm.k₀ = cP.tm.k₁` (`H2`).
-/

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3_H1_R1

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

private lemma constTrue_mem_NP : (fun _ : List Bool => true) ∈ NP := by
  refine ⟨0, fun _ => true, isPolyTime_const_pair_bool true, fun x => ?_⟩
  simp only [true_iff]
  exact ⟨[], by simp, trivial⟩

private lemma constFalse_mem_NP : (fun _ : List Bool => false) ∈ NP := by
  refine ⟨0, fun _ => false, isPolyTime_const_pair_bool false, fun x => ?_⟩
  simp

private def stmtReadDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtReadDepth q
  | .peek _ _ q => max 1 (stmtReadDepth q)
  | .pop _ _ q => stmtReadDepth q + 1
  | .load _ q => stmtReadDepth q
  | .branch _ q₁ q₂ => max (stmtReadDepth q₁) (stmtReadDepth q₂)
  | .goto _ => 0
  | .halt => 0

private noncomputable def finTM2ReadBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtReadDepth (tm.m l))

private lemma iterate_none (tm : FinTM2) (n : ℕ) :
    (flip bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl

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

private lemma tm2_time_ne_zero {P : List Bool → List Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool) Bool).encode
      (toEncoding : Computability.Encoding (List Bool) Bool).encode P) :
    c.time ≠ 0 := by
  intro ht0
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun []
  rw [ht0, Polynomial.eval_zero] at hmle
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmle
  subst hm0
  simp only [Function.iterate_zero, id_eq, Option.map_some, Option.some.injEq] at hmeval
  have hl : (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode ([] : List Bool)))).l =
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P [])))).l :=
    congrArg TM2.Cfg.l hmeval
  have hinit_ne : (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode ([] : List Bool)))).l =
      some c.tm.main := rfl
  have hhalt_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P [])))).l =
      none := rfl
  rw [hinit_ne, hhalt_eq] at hl
  cases hl

private lemma tm2_const_time_sep_stack_finite_range {P : List Bool → List Bool}
    (c : TM2ComputableInPolyTime
      (toEncoding : Computability.Encoding (List Bool) Bool).encode
      (toEncoding : Computability.Encoding (List Bool) Bool).encode P)
    (hdeg : c.time.natDegree = 0) (hk_ne : c.tm.k₀ ≠ c.tm.k₁) :
    (Set.range P).Finite := by
  classical
  let K : ℕ := c.time.eval 0 * finTM2ReadBound c.tm
  have hsame : ∀ π₁ π₂ : List Bool,
      (bitEncode π₁).take K = (bitEncode π₂).take K → P π₁ = P π₂ := by
    intro π₁ π₂ htake
    by_cases hlen : K ≤ (bitEncode π₁).length
    · obtain ⟨⟨m₁, hm1eval⟩, hm1le⟩ := c.outputsFun π₁
      obtain ⟨⟨m₂, hm2eval⟩, _⟩ := c.outputsFun π₂
      have hm1_le : m₁ ≤ c.time.eval 0 := by
        have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (bitEncode π₁).length
        have h1 : m₁ ≤ c.time.eval (bitEncode π₁).length := hm1le
        omega
      have hstk_init : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
          (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode π₁))).stk
          (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode π₂))).stk := by
        refine ⟨fun k hk => by simp [Turing.initList, hk],
          List.map c.inputAlphabet.invFun ((bitEncode π₁).take K),
          List.map c.inputAlphabet.invFun ((bitEncode π₁).drop K),
          List.map c.inputAlphabet.invFun ((bitEncode π₂).drop K), ?_, ?_, ?_⟩
        · rw [initList_stk_k0, ← List.map_append, List.take_append_drop]
        · rw [initList_stk_k0, ← List.map_append, htake, List.take_append_drop]
        · rw [List.length_map, List.length_take]
          have hmul : m₁ * finTM2ReadBound c.tm ≤ K := Nat.mul_le_mul_right _ hm1_le
          omega
      obtain ⟨cfg₂', hrun₂, hl', _, hstk'⟩ :=
        tm2_steps_pref_eq c.tm m₁
          (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode π₁)))
          (Turing.initList c.tm (List.map c.inputAlphabet.invFun (bitEncode π₂)))
          (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P π₁))))
          rfl rfl hstk_init hm1eval
      have hcfg_eq : cfg₂' =
          Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P π₂))) :=
        tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂ hm2eval hl'.symm rfl
      have hk1_eq : (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P π₁)))).stk c.tm.k₁ =
          (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (P π₂)))).stk c.tm.k₁ := by
        rw [← hcfg_eq]
        exact hstk'.1 c.tm.k₁ (Ne.symm hk_ne)
      rw [haltList_stk_k1, haltList_stk_k1] at hk1_eq
      have henc : bitEncode (P π₁) = bitEncode (P π₂) :=
        List.map_injective_iff.mpr c.outputAlphabet.symm.injective hk1_eq
      exact bitEncode_injective henc
    · have hlt : (bitEncode π₁).length < K := Nat.lt_of_not_ge hlen
      have heq1 : (bitEncode π₁).take K = bitEncode π₁ := List.take_of_length_le (le_of_lt hlt)
      have hlt2 : (bitEncode π₂).length < K := by
        have hl : ((bitEncode π₂).take K).length = (bitEncode π₁).length := by
          rw [← htake, heq1]
        rw [List.length_take] at hl
        omega
      have heq2 : (bitEncode π₂).take K = bitEncode π₂ := List.take_of_length_le (le_of_lt hlt2)
      have henc : bitEncode π₁ = bitEncode π₂ := by rw [← heq1, htake, heq2]
      exact congrArg P (bitEncode_injective henc)
  let tag : List Bool → List Bool := fun π => (bitEncode π).take K
  let pick : List Bool → List Bool := fun t =>
    if h : ∃ π : List Bool, tag π = t then P h.choose else []
  have hsub : Set.range P ⊆ pick '' {l : List Bool | l.length ≤ K} := by
    rintro y ⟨π, rfl⟩
    refine ⟨tag π, List.length_take_le K _, ?_⟩
    have hex : ∃ π' : List Bool, tag π' = tag π := ⟨π, rfl⟩
    simp only [pick, dif_pos hex]
    exact hsame hex.choose π hex.choose_spec
  exact ((finite_list_bool_length_le K).image pick).subset hsub

/-- Finite nontrivial `NP`-complete languages have no p-optimal proof system. -/
def H1 : Prop :=
  ∀ L : DecisionProblem, IsCompleteFor NP L →
    (∃ y₁, L y₁ = true) → (∃ y₀, L y₀ = false) → {y | L y = true}.Finite →
    ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

/-- Infinite nontrivial `NP`-complete languages have no p-optimal proof system `P` computed by
a nonzero-time `FinTM2` `cP` satisfying `1 ≤ cP.time.natDegree ∨ cP.tm.k₀ = cP.tm.k₁`. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, IsCompleteFor NP L →
    (∃ y₁, L y₁ = true) → (∃ y₀, L y₀ = false) → {y | L y = true}.Infinite →
    ¬ ∃ (P : List Bool → List Bool)
      (cP : TM2ComputableInPolyTime
        (toEncoding : Computability.Encoding (List Bool) Bool).encode
        (toEncoding : Computability.Encoding (List Bool) Bool).encode P),
      cP.time ≠ 0 ∧ (1 ≤ cP.time.natDegree ∨ cP.tm.k₀ = cP.tm.k₁) ∧
      IsPOptimalProofSystem L P

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3.H1 := by
  intro h1 h2 L hLcomp _
  have hLtrue : ∃ y₁, L y₁ = true := by
    obtain ⟨f, _, hred⟩ := hLcomp.2 (fun _ => true) constTrue_mem_NP
    exact ⟨f [], (hred []).symm⟩
  have hLfalse : ∃ y₀, L y₀ = false := by
    obtain ⟨f, _, hred⟩ := hLcomp.2 (fun _ => false) constFalse_mem_NP
    exact ⟨f [], (hred []).symm⟩
  by_cases hfin : {y | L y = true}.Finite
  · exact h1 L hLcomp hLtrue hLfalse hfin
  have hinf : {y | L y = true}.Infinite := hfin
  rintro ⟨P, hPopt⟩
  rcases hPopt.1.1 with ⟨cP⟩
  have htne : cP.time ≠ 0 := tm2_time_ne_zero cP
  by_cases hdeg0 : cP.time.natDegree = 0
  · by_cases hk : cP.tm.k₀ = cP.tm.k₁
    · exact h2 L hLcomp hLtrue hLfalse hinf ⟨P, cP, htne, Or.inr hk, hPopt⟩
    · have hrf : (Set.range P).Finite := tm2_const_time_sep_stack_finite_range cP hdeg0 hk
      have heq : {y | L y = true} = Set.range P := by
        ext y; exact hPopt.1.2 y
      rw [heq] at hinf
      exact hinf hrf
  · exact h2 L hLcomp hLtrue hLfalse hinf ⟨P, cP, htne, Or.inl (by omega), hPopt⟩

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3_H1_R1
