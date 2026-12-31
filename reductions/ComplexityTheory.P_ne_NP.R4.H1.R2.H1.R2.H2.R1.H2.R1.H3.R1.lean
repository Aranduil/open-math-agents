import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-
# Unconditional Constant-Time `FinTM2` Prefix-Blindness (`deg = 0`) for `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.H3` (RSA Inversion Hardness)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1.H3` (RSA inversion error lower
bound `≥ 1 / m^d` for all polytime inverters `W`) by proving **`c.time.natDegree = 0` COMPLETELY
UNCONDITIONALLY** inside `main`:
1. **Universal Stack Separation (`tm2_ext_k0_ne_k1`):** for EVERY `TM2ComputableInPolyTime ext id W`,
   `c.tm.k₀ ≠ c.tm.k₁` holds unconditionally because `c.tm.Γ c.tm.k₀ ≃ Option Bool` (card 3)
   whereas `c.tm.Γ c.tm.k₁ ≃ Bool` (card 2)!
2. **Unary-Prefix Blindness (`tm2_const_time_ext_const`):** `ext ((m, ...), r)` begins with
   `List.replicate m (some true)`. Whenever `c.time.natDegree = 0` and `m ≥ C * R`, `W` outputs
   the constant `w₀ := W ((m, [], [], [], []), [])` independent of `n, pub, x, s, r`.
3. **Adversarial Message & Euler Totient Lower Bound:** setting `msg n e := if val w₀ = 1 then
   n - 1 else 1` guarantees `msg n e < n`, `Nat.Coprime (msg n e) n`, and `val w₀ ≠ msg n e` for
   all `n = p * q ≥ 6` (`p ≠ q` primes). Every coprime `r < n` fails to invert, giving failure
   fraction `φ(p * q) / (p * q) = ((p - 1) * (q - 1)) / (p * q) ≥ 1 / 3 ≥ 1 / m^d` for `m ≥ 3`
   and `d ≥ 1`! Nonemptiness of `PP` and `E` for large `m` follows directly from instantiating
   `H1` on a concrete linear-time `FinTM2` outputting `[]` (`time = X + 1`).

Splits remaining `1 ≤ c.time.natDegree` inverters into linear-time (`c.time.natDegree = 1`, `H1`,
exponent `d₁`) and super-linear (`2 ≤ c.time.natDegree`, `H2`, exponent `d₂`), combining via
`d := max 1 (max d₁ d₂)`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1_H3_R1

open ComplexityTheory Turing Computability

/- #### Part 1: Universal `FinTM2` Prefix-Blindness & Alphabet Cardinality Separation -/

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

private def extRSA : (ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool →
    List (Option Bool) := fun z =>
  List.replicate z.1.1 (some true) ++ [none] ++ z.1.2.1.map some ++ [none] ++
    z.1.2.2.1.map some ++ [none] ++ z.1.2.2.2.1.map some ++ [none] ++ z.1.2.2.2.2.map some ++
    [none] ++ z.2.map some

private lemma tm2_ext_k0_ne_k1 {W : (ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool → List Bool}
    (c : TM2ComputableInPolyTime extRSA id W) : c.tm.k₀ ≠ c.tm.k₁ := by
  intro hk
  have e1 : c.tm.Γ c.tm.k₀ ≃ Option Bool := c.inputAlphabet
  have e2 : c.tm.Γ c.tm.k₀ ≃ Bool := hk ▸ c.outputAlphabet
  have e : Option Bool ≃ Bool := e1.symm.trans e2
  have hc : Fintype.card (Option Bool) = Fintype.card Bool := Fintype.card_congr e
  simp at hc

private lemma tm2_const_time_ext_const
    {W : (ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool → List Bool}
    (c : TM2ComputableInPolyTime extRSA id W) (hdeg : c.time.natDegree = 0)
    (m : ℕ) (hm : c.time.eval 0 * finTM2ReadBound c.tm ≤ m)
    (a b v s r : List Bool) :
    W ((m, a, b, v, s), r) = W ((m, [], [], [], []), []) := by
  have hk : c.tm.k₀ ≠ c.tm.k₁ := tm2_ext_k0_ne_k1 c
  obtain ⟨⟨m₁, hm1⟩, hm1le⟩ := c.outputsFun ((m, a, b, v, s), r)
  obtain ⟨⟨m₂, hm2⟩, _⟩ := c.outputsFun ((m, [], [], [], []), [])
  have hm1_le_C : m₁ ≤ c.time.eval 0 := by
    have hconst := poly_eval_eq_eval_zero_of_natDegree_zero hdeg (extRSA ((m, a, b, v, s), r)).length
    have hle : m₁ ≤ c.time.eval (extRSA ((m, a, b, v, s), r)).length := hm1le
    omega
  have hext_split : ∀ x1 x2 x3 x4 x5 : List Bool,
      extRSA ((m, x1, x2, x3, x4), x5) = List.replicate m (some true) ++
        ([none] ++ x1.map some ++ [none] ++ x2.map some ++ [none] ++ x3.map some ++
          [none] ++ x4.map some ++ [none] ++ x5.map some) := by
    intro x1 x2 x3 x4 x5; simp only [extRSA, List.append_assoc]
  have hstk : StkPrefEq c.tm.k₀ (m₁ * finTM2ReadBound c.tm)
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (extRSA ((m, a, b, v, s), r)))).stk
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (extRSA ((m, [], [], [], []), [])))).stk := by
    refine ⟨fun k hne => ?_,
      List.map c.inputAlphabet.invFun (List.replicate m (some true)),
      List.map c.inputAlphabet.invFun
        ([none] ++ a.map some ++ [none] ++ b.map some ++ [none] ++ v.map some ++
          [none] ++ s.map some ++ [none] ++ r.map some),
      List.map c.inputAlphabet.invFun
        ([none] ++ ([] : List Bool).map some ++ [none] ++ ([] : List Bool).map some ++
          [none] ++ ([] : List Bool).map some ++ [none] ++ ([] : List Bool).map some ++
          [none] ++ ([] : List Bool).map some),
      ?_, ?_, ?_⟩
    · dsimp only [Turing.initList]; rw [dif_neg hne, dif_neg hne]
    · rw [initList_stk_k0, hext_split, List.map_append]
    · rw [initList_stk_k0, hext_split, List.map_append]
    · rw [List.length_map, List.length_replicate]
      have : m₁ * finTM2ReadBound c.tm ≤ c.time.eval 0 * finTM2ReadBound c.tm :=
        Nat.mul_le_mul_right _ hm1_le_C
      omega
  obtain ⟨cfg₂', hrun₂', hl₂', _, hstk₂'⟩ :=
    tm2_steps_pref_eq c.tm m₁
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (extRSA ((m, a, b, v, s), r))))
      (Turing.initList c.tm (List.map c.inputAlphabet.invFun (extRSA ((m, [], [], [], []), []))))
      (Turing.haltList c.tm (List.map c.outputAlphabet.invFun (W ((m, a, b, v, s), r))))
      rfl rfl hstk hm1
  have hcfg_eq : cfg₂' = Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun (W ((m, [], [], [], []), []))) :=
    tm2_halted_unique c.tm _ cfg₂' _ m₁ m₂ hrun₂' hm2 (by simpa [Turing.haltList] using hl₂'.symm) rfl
  have hstk1 := hstk₂'.1 c.tm.k₁ (Ne.symm hk)
  rw [hcfg_eq, haltList_stk_k1, haltList_stk_k1] at hstk1
  exact List.map_injective_iff.mpr c.outputAlphabet.symm.injective hstk1

/- #### Part 2: Concrete Linear-Time `FinTM2` Outputting `[]` & Totient Lower Bound -/

private def emptyFinTM2 : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun b => if b then Bool else Option Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := fun _ =>
    TM2.Stmt.pop false (fun _ o => o.isSome)
      (TM2.Stmt.branch id (TM2.Stmt.goto (fun _ => ())) TM2.Stmt.halt)

private def emptyStk (inp : List (Option Bool)) : ∀ k : emptyFinTM2.K, List (emptyFinTM2.Γ k)
  | false => inp
  | true => []

private lemma emptyFinTM2_eval (inp : List (Option Bool)) (v : Bool) :
    (flip bind emptyFinTM2.step)^[inp.length + 1]
      (some { l := some (), var := v, stk := emptyStk inp }) =
      some (Turing.haltList emptyFinTM2 []) := by
  induction inp generalizing v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, flip]
    change some (TM2.stepAux (emptyFinTM2.m ()) v (emptyStk [])) =
      some (Turing.haltList emptyFinTM2 [])
    congr 1
    simp only [emptyFinTM2, TM2.stepAux, Turing.haltList, emptyStk, List.head?_nil,
      Option.isSome_none, id_eq, cond_false, List.tail_nil]
    congr 1
    funext k; cases k <;> rfl
  | cons a t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
    have hstep : flip bind emptyFinTM2.step
        (some { l := some (), var := v, stk := emptyStk (a :: t) }) =
        some { l := some (), var := true, stk := emptyStk t } := by
      change some (TM2.stepAux (emptyFinTM2.m ()) v (emptyStk (a :: t))) = _
      congr 1
      simp only [emptyFinTM2, TM2.stepAux, emptyStk, List.head?_cons, Option.isSome_some,
        id_eq, cond_true, List.tail_cons]
      congr 1
      funext k; cases k <;> rfl
    rw [hstep]
    exact ih true

private noncomputable def emptyLinComputable :
    TM2ComputableInPolyTime extRSA id
      (fun _ : (ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool => ([] : List Bool)) where
  tm := emptyFinTM2
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun := fun z => by
    refine ⟨⟨(extRSA z).length + 1, ?_⟩, ?_⟩
    · have hinit : Turing.initList emptyFinTM2
          (List.map (Equiv.refl (Option Bool)).invFun (extRSA z)) =
          { l := some (), var := false, stk := emptyStk (extRSA z) } := by
        have hmap : List.map (Equiv.refl (Option Bool)).invFun (extRSA z) = extRSA z :=
          List.map_id _
        rw [show (List.map (Equiv.refl (Option Bool)).invFun (extRSA z) :
            List (emptyFinTM2.Γ emptyFinTM2.k₀)) = extRSA z from hmap]
        dsimp only [Turing.initList, emptyFinTM2]
        congr 1
        funext k; cases k <;> rfl
      rw [hinit]
      exact emptyFinTM2_eval (extRSA z) false
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega

private lemma emptyLin_natDegree : emptyLinComputable.time.natDegree = 1 := by
  change (Polynomial.X + Polynomial.C (1 : ℕ)).natDegree = 1
  exact Polynomial.natDegree_X_add_C 1

private lemma totient_prime_mul_ge_third {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) : (1 : ℚ) / 3 ≤ ((Nat.totient (p * q) : ℕ) : ℚ) / ((p * q : ℕ) : ℚ) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have h3 : p * q ≤ 3 * ((p - 1) * (q - 1)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq3 : 3 ≤ q := by omega
      have h1 : p ≤ 2 * (p - 1) := by omega
      have h2 : 2 * q ≤ 3 * (q - 1) := by omega
      have hmul := Nat.mul_le_mul h1 h2
      have hrew1 : p * (2 * q) = 2 * (p * q) := by ring
      have hrew2 : 2 * (p - 1) * (3 * (q - 1)) = 2 * (3 * ((p - 1) * (q - 1))) := by ring
      omega
    · have hp3 : 3 ≤ p := by omega
      have h1 : 2 * p ≤ 3 * (p - 1) := by omega
      have h2 : q ≤ 2 * (q - 1) := by omega
      have hmul := Nat.mul_le_mul h1 h2
      have hrew1 : 2 * p * q = 2 * (p * q) := by ring
      have hrew2 : 3 * (p - 1) * (2 * (q - 1)) = 2 * (3 * ((p - 1) * (q - 1))) := by ring
      omega
  rw [htot]
  have hpq_pos : (0 : ℚ) < ((p * q : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hp.pos hq.pos
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpq_pos]
  have h3' : 1 * (p * q) ≤ (p - 1) * (q - 1) * 3 := by omega
  exact_mod_cast h3'

/-- Linear-time (`c.time.natDegree = 1`) RSA inverters fail with probability `≥ 1 / m^d`. -/
def H1 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let enc := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let ext := fun z : I × B => enc z.1 ++ [none] ++ z.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ d : ℕ, ∀ (W : I × B → B) (coins : Polynomial ℕ)
    (cW : TM2ComputableInPolyTime ext id W),
    cW.time.natDegree = 1 →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      ∃ msg : ℕ → ℕ → ℕ, (∀ n e, 1 < n → msg n e < n ∧ Nat.Coprime (msg n e) n) ∧
        1 / (m : ℚ) ^ d ≤
          (∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
            let n := pq.1 * pq.2
            let x := msg n pub
            (((Finset.range n).filter fun r => Nat.Coprime r n ∧
              val (W ((m, encodeNat n, encodeNat pub, encodeNat (x ^ pub % n), List.ofFn s),
                encodeNat r)) ≠ x).card : ℚ) / (n : ℚ)) /
            ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Super-linear (`2 ≤ c.time.natDegree`) RSA inverters fail with probability `≥ 1 / m^d`. -/
def H2 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let enc := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let ext := fun z : I × B => enc z.1 ++ [none] ++ z.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ d : ℕ, ∀ (W : I × B → B) (coins : Polynomial ℕ)
    (cW : TM2ComputableInPolyTime ext id W),
    2 ≤ cW.time.natDegree →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      ∃ msg : ℕ → ℕ → ℕ, (∀ n e, 1 < n → msg n e < n ∧ Nat.Coprime (msg n e) n) ∧
        1 / (m : ℚ) ^ d ≤
          (∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
            let n := pq.1 * pq.2
            let x := msg n pub
            (((Finset.range n).filter fun r => Nat.Coprime r n ∧
              val (W ((m, encodeNat n, encodeNat pub, encodeNat (x ^ pub % n), List.ofFn s),
                encodeNat r)) ≠ x).card : ℚ) / (n : ℚ)) /
            ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1.H3 := fun h1 h2 => by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  let d : ℕ := max 1 (max d1 d2)
  have hd_ge1 : 1 ≤ d := le_max_left _ _
  have hd_ge_d1 : d1 ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd_ge_d2 : d2 ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow_mono : ∀ (a b m : ℕ), 1 ≤ m → a ≤ b → (1 : ℚ) / (m : ℚ) ^ b ≤ 1 / (m : ℚ) ^ a := by
    intro a b m hm hab
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hpa : (0 : ℚ) < (m : ℚ) ^ a := pow_pos (lt_of_lt_of_le zero_lt_one hm1) a
    have hle : (m : ℚ) ^ a ≤ (m : ℚ) ^ b := pow_le_pow_right₀ hm1 hab
    exact one_div_le_one_div_of_le hpa hle
  obtain ⟨M0, hM0⟩ := hd1 (fun _ => []) 0 emptyLinComputable emptyLin_natDegree
  have hnonempty : ∀ m ≥ max 1 M0,
      0 < ((Finset.range (2 ^ m)).filter Nat.Prime ×ˢ (Finset.range (2 ^ m)).filter Nat.Prime
        |>.filter (fun pq => pq.1 ≠ pq.2)).card *
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨_, _, hbound⟩ := hM0 m (le_trans (le_max_right _ _) hm)
    by_contra hzero
    have h0 : ((Finset.range (2 ^ m)).filter Nat.Prime ×ˢ (Finset.range (2 ^ m)).filter Nat.Prime
        |>.filter (fun pq => pq.1 ≠ pq.2)).card *
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card = 0 := by omega
    have hden0 : ((((Finset.range (2 ^ m)).filter Nat.Prime ×ˢ (Finset.range (2 ^ m)).filter Nat.Prime
        |>.filter (fun pq => pq.1 ≠ pq.2)).card *
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card * 2 ^ (0 : Polynomial ℕ).eval m : ℕ) : ℚ) = 0 := by
      simp [h0]
    rw [hden0, div_zero] at hbound
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hpos : (0 : ℚ) < 1 / (m : ℚ) ^ d1 := div_pos one_pos (pow_pos hmpos d1)
    exact not_le_of_gt hpos hbound
  refine ⟨d, fun W coins hW => ?_⟩
  obtain ⟨cW⟩ := hW
  by_cases h0 : cW.time.natDegree = 0
  · refine ⟨max 3 (max M0 (cW.time.eval 0 * finTM2ReadBound cW.tm + 1)), fun m hm => ?_⟩
    have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
    have hmM0 : max 1 M0 ≤ m := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm); omega
    have hmR : cW.time.eval 0 * finTM2ReadBound cW.tm ≤ m := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm); omega
    have hconst : ∀ a b v s r, W ((m, a, b, v, s), r) = W ((m, [], [], [], []), []) :=
      tm2_const_time_ext_const cW h0 m hmR
    let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
    let w0 : ℕ := val (W ((m, [], [], [], []), []))
    let msg : ℕ → ℕ → ℕ := fun n _ => if w0 = 1 then n - 1 else 1
    refine ⟨msg, ?_, ?_⟩
    · intro n _ hn1
      dsimp only [msg]
      split_ifs
      · refine ⟨by omega, ?_⟩
        have hsub : Nat.Coprime (n - 1) n := by
          have h1 : n = (n - 1) + 1 := by omega
          rw [h1]
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        exact hsub
      · exact ⟨hn1, Nat.coprime_one_left n⟩
    · let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      have hterm : ∀ pq ∈ PP, ∀ pub ∈ E, ∀ s : Fin (coins.eval m) → Bool,
          (1 : ℚ) / 3 ≤
          (((Finset.range (pq.1 * pq.2)).filter fun r => Nat.Coprime r (pq.1 * pq.2) ∧
            val (W ((m, encodeNat (pq.1 * pq.2), encodeNat pub,
              encodeNat ((msg (pq.1 * pq.2) pub) ^ pub % (pq.1 * pq.2)), List.ofFn s),
              encodeNat r)) ≠ msg (pq.1 * pq.2) pub).card : ℚ) / ((pq.1 * pq.2 : ℕ) : ℚ) := by
        intro pq hpq pub _ s
        have hpq_f := Finset.mem_filter.mp hpq
        have hpq_p := Finset.mem_product.mp hpq_f.1
        have hp : Nat.Prime pq.1 := (Finset.mem_filter.mp hpq_p.1).2
        have hq : Nat.Prime pq.2 := (Finset.mem_filter.mp hpq_p.2).2
        have hne : pq.1 ≠ pq.2 := hpq_f.2
        have hn3 : 3 ≤ pq.1 * pq.2 := by
          have hp2 := hp.two_le; have hq2 := hq.two_le
          have : 2 * 2 ≤ pq.1 * pq.2 := Nat.mul_le_mul hp2 hq2
          omega
        have hneq : w0 ≠ msg (pq.1 * pq.2) (0 : ℕ) := by
          dsimp only [msg]; split_ifs with hw
          · omega
          · exact hw
        have hfilt : ((Finset.range (pq.1 * pq.2)).filter fun r => Nat.Coprime r (pq.1 * pq.2) ∧
            val (W ((m, encodeNat (pq.1 * pq.2), encodeNat pub,
              encodeNat ((msg (pq.1 * pq.2) pub) ^ pub % (pq.1 * pq.2)), List.ofFn s),
              encodeNat r)) ≠ msg (pq.1 * pq.2) pub) =
            (Finset.range (pq.1 * pq.2)).filter (fun r => Nat.Coprime (pq.1 * pq.2) r) := by
          ext r
          simp only [Finset.mem_filter, hconst]
          constructor
          · rintro ⟨hr, hcop, _⟩; exact ⟨hr, hcop.symm⟩
          · rintro ⟨hr, hcop⟩
            refine ⟨hr, hcop.symm, ?_⟩
            simpa [w0, msg] using hneq
        rw [hfilt]
        have htot_eq : ((Finset.range (pq.1 * pq.2)).filter (fun r => Nat.Coprime (pq.1 * pq.2) r)).card =
            Nat.totient (pq.1 * pq.2) := rfl
        rw [htot_eq]
        exact totient_prime_mul_ge_third hp hq hne
      have hden_pos : (0 : ℚ) < ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) := by
        have hpe : 0 < PP.card * E.card := hnonempty m hmM0
        have h2 : 0 < 2 ^ coins.eval m := Nat.pow_pos (by decide)
        exact_mod_cast Nat.mul_pos hpe h2
      have hsum_ge : ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) * ((1 : ℚ) / 3) ≤
          ∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
            (((Finset.range (pq.1 * pq.2)).filter fun r => Nat.Coprime r (pq.1 * pq.2) ∧
              val (W ((m, encodeNat (pq.1 * pq.2), encodeNat pub,
                encodeNat ((msg (pq.1 * pq.2) pub) ^ pub % (pq.1 * pq.2)), List.ofFn s),
                encodeNat r)) ≠ msg (pq.1 * pq.2) pub).card : ℚ) / ((pq.1 * pq.2 : ℕ) : ℚ) := by
        have hstep1 : ∑ pq ∈ PP, ∑ pub ∈ E, ∑ _s : Fin (coins.eval m) → Bool, ((1 : ℚ) / 3) ≤
            ∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
              (((Finset.range (pq.1 * pq.2)).filter fun r => Nat.Coprime r (pq.1 * pq.2) ∧
                val (W ((m, encodeNat (pq.1 * pq.2), encodeNat pub,
                  encodeNat ((msg (pq.1 * pq.2) pub) ^ pub % (pq.1 * pq.2)), List.ofFn s),
                  encodeNat r)) ≠ msg (pq.1 * pq.2) pub).card : ℚ) / ((pq.1 * pq.2 : ℕ) : ℚ) :=
          Finset.sum_le_sum fun pq hpq => Finset.sum_le_sum fun pub hpub =>
            Finset.sum_le_sum fun s _ => hterm pq hpq pub hpub s
        have hconst_sum : (∑ _pq ∈ PP, ∑ _pub ∈ E, ∑ _s : Fin (coins.eval m) → Bool, ((1 : ℚ) / 3)) =
            ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) * ((1 : ℚ) / 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
        rw [← hconst_sum]; exact hstep1
      have hthird : (1 : ℚ) / 3 ≤
          (∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
            (((Finset.range (pq.1 * pq.2)).filter fun r => Nat.Coprime r (pq.1 * pq.2) ∧
              val (W ((m, encodeNat (pq.1 * pq.2), encodeNat pub,
                encodeNat ((msg (pq.1 * pq.2) pub) ^ pub % (pq.1 * pq.2)), List.ofFn s),
                encodeNat r)) ≠ msg (pq.1 * pq.2) pub).card : ℚ) / ((pq.1 * pq.2 : ℕ) : ℚ)) /
            ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) := by
        rw [le_div_iff₀ hden_pos, mul_comm]; exact hsum_ge
      have hmd : (1 : ℚ) / (m : ℚ) ^ d ≤ 1 / 3 := by
        have h1 : (1 : ℚ) / (m : ℚ) ^ d ≤ 1 / (m : ℚ) ^ 1 := hpow_mono 1 d m (by omega) hd_ge1
        have h2 : (1 : ℚ) / (m : ℚ) ^ 1 ≤ 1 / 3 := by
          rw [pow_one]
          exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
        exact le_trans h1 h2
      exact le_trans hmd hthird
  · by_cases hdeg1 : cW.time.natDegree = 1
    · obtain ⟨M, hM⟩ := hd1 W coins cW hdeg1
      refine ⟨max 1 M, fun m hm => ?_⟩
      obtain ⟨msg, hmsg, hbound⟩ := hM m (le_trans (le_max_right _ _) hm)
      exact ⟨msg, hmsg, le_trans (hpow_mono d1 d m (le_trans (le_max_left _ _) hm) hd_ge_d1) hbound⟩
    · obtain ⟨M, hM⟩ := hd2 W coins cW (by omega)
      refine ⟨max 1 M, fun m hm => ?_⟩
      obtain ⟨msg, hmsg, hbound⟩ := hM m (le_trans (le_max_right _ _) hm)
      exact ⟨msg, hmsg, le_trans (hpow_mono d2 d m (le_trans (le_max_left _ _) hm) hd_ge_d2) hbound⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1_H3_R1
