import OMAStatements.S_oeis_a259215

-- Original proof by @ceejcake.

open OMA.S_oeis_a259215 PowerSeries

private abbrev Row := Fin 2 → Fin 2

private def Tr (p c : Row) : Prop := goodPattern [p 0, p 1, c 1, c 0]

private instance (p c : Row) : Decidable (Tr p c) := by unfold Tr; infer_instance

private theorem valid_cons (n : ℕ) (c : Row) (y : Fin (n + 1) → Row) :
    valid (n + 1) (Fin.cons c y) ↔ Tr c (y 0) ∧ valid n y := by
  unfold valid Tr
  rw [Fin.forall_fin_succ]
  simp [Fin.cons_succ]

private theorem sum_row (g : Row → ℕ) :
    ∑ c : Row, g c = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  have h : (Finset.univ : Finset Row) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem row_cases (p : Row) :
    p = ![0, 0] ∨ p = ![0, 1] ∨ p = ![1, 0] ∨ p = ![1, 1] := by
  revert p; decide

/-- Adjacent rows agree in whether their bits match, and cannot both be 11. -/
private theorem tr_iff : ∀ p c : Row, Tr p c ↔
    (p 0 = p 1 ↔ c 0 = c 1) ∧ (p 0 = 0 ∨ p 1 = 0 ∨ c 0 = 0 ∨ c 1 = 0) := by
  decide

-- Equal-bit rows follow Fibonacci, unequal-bit rows have two choices.
private theorem count (n : ℕ) : a n = (n+3).fib + 2^(n+1) := by
  let f (m : ℕ) (p : Row) :=
    ∑ x : Fin m → Row, if valid m (Fin.cons p x) then 1 else 0
  have h (m : ℕ) (p : Row) : f m p =
      if p = ![0,0] then (m+2).fib else if p = ![1,1] then (m+1).fib else 2^m := by
    induction m generalizing p with
    | zero => simp [f,valid]
    | succ m ih =>
      have e : f (m+1) p = ∑ c : Row, if Tr p c then f m c else 0 := by
        unfold f
        rw [← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases g : Tr p c <;> simp [Fin.consEquiv,valid_cons,g]
      rw [e,sum_row]
      rcases row_cases p with rfl|rfl|rfl|rfl <;>
        simp (disch := decide) [ih,tr_iff,pow_succ,Nat.fib_add_two (n := m+1)] <;> first | omega | (simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have e : a n = ∑ p, f n p := by
    rw [a,Finset.card_filter,← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
    rfl
  rw [e,sum_row]
  simp (disch := decide) [h,pow_succ,Nat.fib_add_two (n := n+1)]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

private theorem recA (n : ℕ) : a (n+3) + a (n+1) + 2*a n = 3*a (n+2) := by
  simp only [count,pow_succ,Nat.fib_add_two]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a259215.main := by
  constructor
  · have r := recA
    have h : a 1 = 7 ∧ a 2 = 13 ∧ a 3 = 24 := by simp only [count]; decide
    generalize a = b at *
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [-eq_intCast,←map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_X_pow_mul',h.1,h.2.1,h.2.2] <;>
      try norm_num
    have := r (n+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at this ⊢
    omega
  intro n _
  rw [count,zpow_neg,zpow_natCast]
  push_cast
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((1 + Real.sqrt 5) / 2) ^ 3 = 2 + Real.sqrt 5 := by
    linear_combination ((3 + Real.sqrt 5) / 8) * hs
  have hm : ((1 - Real.sqrt 5) / 2) ^ 3 = 2 - Real.sqrt 5 := by
    linear_combination ((3 - Real.sqrt 5) / 8) * hs
  simp only [Real.coe_fib_eq, Real.goldenRatio, Real.goldenConj, pow_add, hp, hm]
  simp only [div_pow]
  ring
