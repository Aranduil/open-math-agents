import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R3

/-
# Unconditional Constant-Time `FinTM2` Impossibility (`deg = 0`) for `ComplexityTheory.P_ne_NP.R12.H1.R3.H2` (`PLS`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3.H2` (no polynomial-time `f : List Bool → List Bool`
solves the `PLS` local-search problem) by proving unconditionally inside `main` that NO
constant-time `FinTM2` (`c.time.natDegree = 0`) solves it (`const_time_pls_fails`):
1. **Universal `FinTM2` Pop-Depth & Push-Depth Bounds (`tm2_steps_stk_pop`, `tm2_steps_stk_push`):**
   for any `FinTM2` running in `m` steps, every stack `k` shrinks by at most `m * finTM2PopBound tm`
   and grows by at most `m * finTM2PushBound tm`.
2. **Case `tm.k₀ = tm.k₁` (Invalid Input Witness):** on `x = List.replicate (C * D + 1) true`,
   `unary x = none`, so the `PLS` relation requires `(f x).isEmpty = true`, contradicting
   `3 * (C * D + 1) ≤ 3 * (f x).length + C * D`.
3. **Case `tm.k₀ ≠ tm.k₁` (Large Valid Dual-Circuit Witness):** stack `tm.k₁` starts empty, so
   `3 * (f x).length ≤ C * P`. Taking `n := C * P + 1` and encoding two 0-gate `n`-output
   circuits yields a valid `n`-bit `PLS` instance where the relation requires
   `(f x).length = n > C * P`, contradiction!

Unconditionally discharges `c.time.natDegree = 0` and splits remaining `1 ≤ c.time.natDegree`
solvers into linear-time (`c.time.natDegree = 1`, `H1`) vs super-linear (`2 ≤ c.time.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3_H2_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Universal `FinTM2` Pop-Depth & Push-Depth Stack Bounds -/

private def stmtPopDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPopDepth q
  | .peek _ _ q => stmtPopDepth q
  | .pop _ _ q => stmtPopDepth q + 1
  | .load _ q => stmtPopDepth q
  | .branch _ q₁ q₂ => max (stmtPopDepth q₁) (stmtPopDepth q₂)
  | .goto _ => 0
  | .halt => 0

private def stmtPushDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushDepth q + 1
  | .peek _ _ q => stmtPushDepth q
  | .pop _ _ q => stmtPushDepth q
  | .load _ q => stmtPushDepth q
  | .branch _ q₁ q₂ => max (stmtPushDepth q₁) (stmtPushDepth q₂)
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
    simp only [TM2.stepAux, stmtPopDepth]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k = k₀
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h; omega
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
  | goto _ => simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]
  | halt => simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]

private lemma stepAux_stk_push {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₁ : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k₁).length ≤ (S k₁).length + stmtPushDepth q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushDepth]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k = k₁
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h; omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushDepth]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushDepth]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k = k₁
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h; exact h
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushDepth]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushDepth]
    cases hf : f v
    · simp only [cond_false]
      have h := ih₂ v S
      have hle : stmtPushDepth q₂ ≤ max (stmtPushDepth q₁) (stmtPushDepth q₂) := le_max_right _ _
      omega
    · simp only [cond_true]
      have h := ih₁ v S
      have hle : stmtPushDepth q₁ ≤ max (stmtPushDepth q₁) (stmtPushDepth q₂) := le_max_left _ _
      omega
  | goto _ => simp only [TM2.stepAux, stmtPushDepth, add_zero, le_refl]
  | halt => simp only [TM2.stepAux, stmtPushDepth, add_zero, le_refl]

private noncomputable def finTM2PopBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtPopDepth (tm.m l))

private noncomputable def finTM2PushBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtPushDepth (tm.m l))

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
    | none =>
      rw [h1] at h
      have hnone : ∀ n : ℕ, (flip bind tm.step)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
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

private lemma tm2_steps_stk_push (tm : FinTM2) (k : tm.K) :
    ∀ (m : ℕ) (cfg cfg' : tm.Cfg),
      (flip bind tm.step)^[m] (some cfg) = some cfg' →
      (cfg'.stk k).length ≤ (cfg.stk k).length + m * finTM2PushBound tm
  | 0, cfg, cfg', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h; subst h; simp
  | m + 1, cfg, cfg', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[m] (tm.step cfg) = some cfg' at h
    cases h1 : tm.step cfg with
    | none =>
      rw [h1] at h
      have hnone : ∀ n : ℕ, (flip bind tm.step)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
    | some cfg₁ =>
      rw [h1] at h
      have hs1 : (cfg₁.stk k).length ≤ (cfg.stk k).length + finTM2PushBound tm := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at h1
          | some lbl =>
            change some (TM2.stepAux (tm.m lbl) v S) = some cfg₁ at h1
            injection h1 with h1; rw [← h1]
            have ha := stepAux_stk_push k (tm.m lbl) v S
            have hb : stmtPushDepth (tm.m lbl) ≤ finTM2PushBound tm :=
              Finset.le_sup (f := fun l : tm.Λ => stmtPushDepth (tm.m l))
                (@Finset.mem_univ tm.Λ tm.ΛFin lbl)
            dsimp only; omega
      have hsm := tm2_steps_stk_push tm k m cfg₁ cfg' h
      have hmul : (m + 1) * finTM2PushBound tm = m * finTM2PushBound tm + finTM2PushBound tm := by ring
      omega

private lemma bitEncode_list_bool_length (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (delimit [b] ++ BitstringEncoding.bitEncode xs).length = 3 * (xs.length + 1)
    have hd : (delimit [b]).length = 3 := rfl
    rw [List.length_append, hd, ih]; omega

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
  subst he0; simp

private lemma haltList_stk_eq_length (tm : FinTM2) (out : List (tm.Γ tm.k₁))
    (k : tm.K) (hk : k = tm.k₁) :
    ((Turing.haltList tm out).stk k).length = out.length := by
  subst hk
  simp [Turing.haltList]

private def unaryAux : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def natsAux : ℕ → List Bool → Option (List ℕ × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do let (a, bs) ← unaryAux bs; let (as, bs) ← prev bs; some (a :: as, bs))

private lemma unaryAux_replicate_true (k : ℕ) :
    unaryAux (List.replicate k true) = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (unaryAux (List.replicate m true)).map (fun p => (p.1 + 1, p.2)) = none
    rw [ih]; rfl

private lemma unaryAux_enc (n : ℕ) (rest : List Bool) :
    unaryAux (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (unaryAux (List.replicate m true ++ false :: rest)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]; rfl

private lemma natsAux_replicate_false (n : ℕ) (rest : List Bool) :
    natsAux n (List.replicate n false ++ rest) = some (List.replicate n 0, rest) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h0 : unaryAux (false :: (List.replicate m false ++ rest)) =
        some (0, List.replicate m false ++ rest) := rfl
    change (unaryAux (false :: (List.replicate m false ++ rest))).bind
      (fun p => (natsAux m p.2).bind (fun q => some (p.1 :: q.1, q.2))) = _
    rw [h0, Option.bind_some, ih, Option.bind_some]
    rfl

private def gatesAux : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do let (a, bs) ← unaryAux bs; let (b, bs) ← unaryAux bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))

private def circAux (n : ℕ) (bs : List Bool) : Option ((List (ℕ × ℕ) × List ℕ) × List Bool) := do
  let (g, bs) ← unaryAux bs; let (gs, bs) ← gatesAux g bs; let (os, bs) ← natsAux n bs; some ((gs, os), bs)

private lemma circAux_zero_gates (n : ℕ) (rest : List Bool) :
    circAux n (false :: (List.replicate n false ++ rest)) =
      some (([], List.replicate n 0), rest) := by
  have h0 : unaryAux (false :: (List.replicate n false ++ rest)) =
      some (0, List.replicate n false ++ rest) := rfl
  have hg : gatesAux 0 (List.replicate n false ++ rest) =
      some ([], List.replicate n false ++ rest) := rfl
  have hn := natsAux_replicate_false n rest
  change (unaryAux (false :: (List.replicate n false ++ rest))).bind
    (fun p => (gatesAux p.1 p.2).bind
      (fun q => (natsAux n q.2).bind (fun r => some ((q.1, r.1), r.2)))) = _
  rw [h0, Option.bind_some, hg, Option.bind_some, hn, Option.bind_some]

private lemma const_time_pls_fails (f : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f)
    (hdeg : c.time.natDegree = 0) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
      Nat.rec (fun bs => some ([], bs))
        (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
    let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
      Nat.rec (fun bs => some ([], bs))
        (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
    let circ := fun (n : ℕ) (bs : List Bool) => do
      let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
    let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
      let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
      c.2.map (fun i => ws[i]?.getD false)
    let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
    let R : List Bool × List Bool → Bool := fun xw =>
      match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
      | none => xw.2.isEmpty
      | some (n, cC, cN) =>
        if n = 0 then xw.2.isEmpty
        else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
    ∃ x : List Bool, R (x, f x) = false := by
  let C : ℕ := c.time.eval 0
  by_cases hk : c.tm.k₀ = c.tm.k₁
  · let D : ℕ := finTM2PopBound c.tm
    let x : List Bool := List.replicate (C * D + 1) true
    refine ⟨x, ?_⟩
    have hun : unaryAux x = none := unaryAux_replicate_true (C * D + 1)
    have hparse : (unaryAux x).bind (fun p => (circAux p.1 p.2).bind
        (fun q => (circAux p.1 q.2).bind (fun r => some (p.1, q.1, r.1)))) = none := by
      rw [hun]; rfl
    change (match (unaryAux x).bind (fun p => (circAux p.1 p.2).bind
        (fun q => (circAux p.1 q.2).bind (fun r => some (p.1, q.1, r.1)))) with
      | none => (f x).isEmpty
      | some (n', cC, cN) =>
        if n' = 0 then (f x).isEmpty
        else
          let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
            let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
            c.2.map (fun i => ws[i]?.getD false)
          let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
          decide ((f x).length = n') && decide (val (eval cC (f x)) ≤ val (eval cC (eval cN (f x))))) = false
    rw [hparse]
    dsimp only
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
        (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (f x)))).stk c.tm.k₀).length =
        3 * (f x).length := by
      rw [haltList_stk_eq_length c.tm _ c.tm.k₀ hk, List.length_map, bitEncode_list_bool_length]
    have hx_len : x.length = C * D + 1 := List.length_replicate
    have hmul : m * D ≤ C * D := Nat.mul_le_mul_right D hm_le_C
    change ((Turing.initList c.tm
        (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₀).length ≤
      ((Turing.haltList c.tm
        (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (f x)))).stk c.tm.k₀).length +
        m * D at hpop
    have hpos : 0 < (f x).length := by omega
    cases hfx : f x with
    | nil => simp [hfx] at hpos
    | cons _ _ => rfl
  · let P : ℕ := finTM2PushBound c.tm
    let n : ℕ := C * P + 1
    let tail2 : List Bool := false :: (List.replicate n false ++ [])
    let x : List Bool := List.replicate n true ++ false :: false :: (List.replicate n false ++ tail2)
    refine ⟨x, ?_⟩
    have hun : unaryAux x = some (n, false :: (List.replicate n false ++ tail2)) :=
      unaryAux_enc n (false :: (List.replicate n false ++ tail2))
    have hc1 : circAux n (false :: (List.replicate n false ++ tail2)) =
        some (([], List.replicate n 0), tail2) := circAux_zero_gates n tail2
    have hc2 : circAux n tail2 = some (([], List.replicate n 0), []) := circAux_zero_gates n []
    have hparse : (unaryAux x).bind (fun p => (circAux p.1 p.2).bind
        (fun q => (circAux p.1 q.2).bind (fun r => some (p.1, q.1, r.1)))) =
        some (n, ([], List.replicate n 0), ([], List.replicate n 0)) := by
      rw [hun, Option.bind_some, hc1, Option.bind_some, hc2, Option.bind_some]
    change (match (unaryAux x).bind (fun p => (circAux p.1 p.2).bind
        (fun q => (circAux p.1 q.2).bind (fun r => some (p.1, q.1, r.1)))) with
      | none => (f x).isEmpty
      | some (n', cC, cN) =>
        if n' = 0 then (f x).isEmpty
        else
          let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
            let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
            c.2.map (fun i => ws[i]?.getD false)
          let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
          decide ((f x).length = n') && decide (val (eval cC (f x)) ≤ val (eval cC (eval cN (f x))))) = false
    rw [hparse]
    dsimp only
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun x
    have hm_le_C : m ≤ C := by
      have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length
      have h1 : m ≤ c.time.eval
          ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length :=
        hmle
      omega
    have hpush := tm2_steps_stk_push c.tm c.tm.k₁ m _ _ hmeval
    have hinit : ((Turing.initList c.tm
        (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₁).length = 0 := by
      dsimp only [Turing.initList]; rw [dif_neg (Ne.symm hk)]; rfl
    have hhalt : ((Turing.haltList c.tm
        (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (f x)))).stk c.tm.k₁).length =
        3 * (f x).length := by
      dsimp only [Turing.haltList]; rw [dif_pos rfl]; simp [bitEncode_list_bool_length]
    have hmul : m * P ≤ C * P := Nat.mul_le_mul_right P hm_le_C
    change ((Turing.haltList c.tm
        (List.map c.outputAlphabet.invFun (BitstringEncoding.bitEncode (f x)))).stk c.tm.k₁).length ≤
      ((Turing.initList c.tm
        (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₁).length +
        m * P at hpush
    have hne : (f x).length ≠ n := by omega
    rw [decide_eq_false hne, Bool.false_and]

/-- Every linear-time `FinTM2` (`c.time.natDegree = 1`) fails on some `PLS` instance. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
    | none => xw.2.isEmpty
    | some (n, cC, cN) =>
      if n = 0 then xw.2.isEmpty
      else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
  ∀ (f : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f),
    c.time.natDegree = 1 → ∃ x : List Bool, R (x, f x) = false

/-- Every super-linear polynomial-time `FinTM2` (`2 ≤ c.time.natDegree`) fails on some `PLS`
instance. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
    | none => xw.2.isEmpty
    | some (n, cC, cN) =>
      if n = 0 then xw.2.isEmpty
      else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
  ∀ (f : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f),
    2 ≤ c.time.natDegree → ∃ x : List Bool, R (x, f x) = false

/-- Main reduction theorem: discharges `c.time.natDegree = 0` unconditionally via `FinTM2`
pop-depth & push-depth bounds (`const_time_pls_fails`), and splits `1 ≤ c.time.natDegree`
between linear (`H1`) and super-linear (`H2`) polynomial time. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3.H2 := by
  rintro h₁ h₂ f ⟨c⟩
  rcases Nat.eq_zero_or_pos c.time.natDegree with h0 | hpos
  · exact const_time_pls_fails f c h0
  · by_cases hdeg1 : c.time.natDegree = 1
    · exact h₁ f c hdeg1
    · exact h₂ f c (by omega)

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3_H2_R1
