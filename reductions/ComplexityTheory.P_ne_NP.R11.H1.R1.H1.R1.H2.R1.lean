import OMAReductions.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1

/-
# Unconditional Constant-Exponent Collapse (`deg p' = 0 ⇒ succ3SATᶜ ∈ NP`) for `ComplexityTheory.P_ne_NP.R11.H1.R1.H1.R1.H2`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1.H2` (`succ3SATᶜ ∉ NEXP`) by proving
unconditionally inside `main` that any `NEXP` verifier `(p', R')` whose witness-exponent
polynomial has degree `0` (`p'.natDegree = 0`) places `succ3SATᶜ` directly in `NP`:
- `poly_eval_eq_eval_zero_of_natDegree_zero`: if `p'.natDegree = 0`, then `p'.eval n = p'.eval 0`
  for all `n : ℕ`.
- `const_exp_nexp_mem_NP`: setting the `NP` witness-length polynomial to
  `Polynomial.C (2 ^ p'.eval 0)` yields `w.length ≤ (Polynomial.C (2 ^ p'.eval 0)).eval x.length`
  iff `w.length ≤ 2 ^ p'.eval x.length`, proving `succ3SATᶜ ∈ NP`.

Discharges all constant-exponent `NEXP` verifiers (`p'.natDegree = 0`) unconditionally against
`H1 : succ3SATᶜ ∉ NP`, leaving only genuinely super-constant exponents (`1 ≤ p'.natDegree`) in
`H2`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1_H2_R1

open ComplexityTheory BitstringEncoding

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

private lemma const_exp_nexp_mem_NP (M : DecisionProblem) (p' : Polynomial ℕ)
    (R' : List Bool × List Bool → Bool) (hR' : IsPolyTime R') (hdeg : p'.natDegree = 0)
    (hspec : ∀ x : List Bool, M x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p'.eval x.length ∧ R' (x, w) = true) :
    M ∈ NP := by
  refine ⟨Polynomial.C (2 ^ p'.eval 0), R', hR', fun x => ?_⟩
  rw [hspec x, poly_eval_eq_eval_zero_of_natDegree_zero hdeg x.length, Polynomial.eval_C]

/-- The complement of succinct 3-SAT lies outside `NP` (discharges `p'.natDegree = 0`
unconditionally). -/
def H1 : Prop :=
  let succ3SAT : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some gs =>
        let n := nBits.length
        @decide (∃ w : List Bool, w.length = 2 ^ n ∧
          ∀ i < 2 ^ n,
            let wires := gs.foldl
              (fun (ws : List Bool) (g : ℕ × ℕ) =>
                ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)])
              ((List.range n).map i.testBit)
            let out := wires.reverse
            let lit := fun (s : List Bool) =>
              (w[(s.tail.take n).foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false) ==
                s.headD false
            (lit out || lit (out.drop (n + 1)) || lit ((out.drop (n + 1)).drop (n + 1))) = true)
          (Classical.propDecidable _)
  succ3SATᶜ ∉ NP

/-- The complement of succinct 3-SAT admits no `NEXP` verifier with a non-constant witness
exponent polynomial (`1 ≤ p'.natDegree`). -/
def H2 : Prop :=
  let succ3SAT : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => false
      | some gs =>
        let n := nBits.length
        @decide (∃ w : List Bool, w.length = 2 ^ n ∧
          ∀ i < 2 ^ n,
            let wires := gs.foldl
              (fun (ws : List Bool) (g : ℕ × ℕ) =>
                ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)])
              ((List.range n).map i.testBit)
            let out := wires.reverse
            let lit := fun (s : List Bool) =>
              (w[(s.tail.take n).foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false) ==
                s.headD false
            (lit out || lit (out.drop (n + 1)) || lit ((out.drop (n + 1)).drop (n + 1))) = true)
          (Classical.propDecidable _)
  ¬ ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool), 1 ≤ p'.natDegree ∧
    IsPolyTime R' ∧ ∀ x : List Bool, succ3SATᶜ x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p'.eval x.length ∧ R' (x, w) = true

/-- Main reduction theorem: discharges constant-exponent `NEXP` verifiers (`p'.natDegree = 0`)
unconditionally via `const_exp_nexp_mem_NP` against `H1`, and rules out `1 ≤ p'.natDegree`
via `H2`. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1.H2 := by
  rintro h₁ h₂ ⟨p', R', hR', hspec⟩
  rcases Nat.eq_zero_or_pos p'.natDegree with h0 | hpos
  · exact h₁ (const_exp_nexp_mem_NP _ p' R' hR' h0 hspec)
  · exact h₂ ⟨p', R', hpos, hR', hspec⟩

end OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1_H1_R1_H2_R1
