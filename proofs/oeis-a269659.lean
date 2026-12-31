import OMAStatements.S_oeis_a269659
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a4520cc828fbb5d67716e36fed4c90e27e337688/proofs/oeis-a269659.lean

open OMA.S_oeis_a269659 PowerSeries
open scoped Classical BigOperators

private abbrev W (n : ℕ) := Fin 6 → Fin (n + 1)
private noncomputable def I (p : Prop) : ℤ := if p then 1 else 0

private lemma rc (n : ℕ) (i j : Fin 5) (a b : Fin 6)
    (hp : Function.Bijective ![i.castSucc, i.succ, j.castSucc, j.succ, a, b]) :
    Nat.card {w : W n // repeated w i j} = n * (n + 1) ^ 2 := by
  let q := Equiv.ofBijective _ hp
  have s0 : q.symm i.castSucc = 0 := q.symm_apply_apply 0
  let e : {w : W n // repeated w i j} ≃ Fin n × Fin (n + 1) × Fin (n + 1) := {
    toFun := fun w => (⟨(w.1 i.castSucc).val, by have := w.2.1; have := (w.1 i.succ).isLt; omega⟩,
      w.1 a, w.1 b)
    invFun := fun t => ⟨fun k =>
      ![t.1.castSucc,t.1.succ,t.1.castSucc,t.1.succ,t.2.1,t.2.2] (q.symm k), by
      have f : q.symm i.succ = 1 := q.symm_apply_apply 1
      have g : q.symm j.castSucc = 2 := q.symm_apply_apply 2
      have u : q.symm j.succ = 3 := q.symm_apply_apply 3
      simp [repeated,s0,f,g,u]⟩
    left_inv := fun w => Subtype.ext <| funext fun k => by
      obtain ⟨m,rfl⟩ := q.surjective k
      simp only [q.symm_apply_apply]
      have ⟨h1,h2,h3⟩ := w.2
      fin_cases m <;> simp [q,Fin.ext_iff] at h1 h2 h3 ⊢ <;> omega
    right_inv := fun ⟨x, y, z⟩ => by
      have s4 : q.symm a = 4 := q.symm_apply_apply 4
      have s5 : q.symm b = 5 := q.symm_apply_apply 5
      simp [s0, s4, s5] }
  rw [Nat.card_congr e]; simp [pow_two]

set_option maxHeartbeats 1100000 in
private lemma a_poly (n : ℕ) :
    a n = (n : ℤ) ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 + 3 * n := by
  by_cases hn : n = 0
  · subst n; simp [a]
  have hind : ∀ w : W n, I (∀ i j : Fin 5, i < j → ¬ repeated w i j) = 1 -
      (I (repeated w 0 2) + I (repeated w 0 3) + I (repeated w 0 4) +
       I (repeated w 1 3) + I (repeated w 1 4) + I (repeated w 2 4)) +
      2 * I (repeated w 0 2 ∧ repeated w 0 4) + I (repeated w 0 3 ∧ repeated w 1 4) := fun w => by
    have hv : (∀ i j : Fin 5, i < j → ¬ repeated w i j) ↔
        ¬ (repeated w 0 2 ∨ repeated w 0 3 ∨ repeated w 0 4 ∨
           repeated w 1 3 ∨ repeated w 1 4 ∨ repeated w 2 4) := by
      constructor
      · rintro h (r | r | r | r | r | r) <;> exact h _ _ (by decide) r
      · intro h i j hij r
        by_cases hadj : j.val = i.val + 1
        · have : i.succ = j.castSucc := Fin.ext (by simp [hadj])
          rcases r with ⟨r1, r2, _⟩; rw [this, ← r2] at r1; omega
        · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    simp only [I, hv]
    simp only [repeated, Fin.ext_iff]
    grind (splits := 24)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (W n))) rfl fun w _ => hind w
  have hsi : ∀ p : W n → Prop, (∑ w, I (p w)) = (Nat.card {w // p w} : ℤ) := fun p => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.sum_boole p _
  have ct : Nat.card {w : W n // repeated w 0 2 ∧ repeated w 0 4} = n := by
    let e : {w : W n // repeated w 0 2 ∧ repeated w 0 4} ≃ Fin n := {
      toFun := fun w => ⟨(w.1 0).val, by
        have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1; have := (w.1 1).isLt; omega⟩
      invFun := fun x => ⟨fun k => if k.val % 2 = 0 then x.castSucc else x.succ,
        ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      left_inv := fun w => Subtype.ext <| funext fun j => by
        have ⟨⟨h1, h2, h3⟩, _, h4, h5⟩ := w.2
        fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  have cd : Nat.card {w : W n // repeated w 0 3 ∧ repeated w 1 4} = n - 1 := by
    let e : {w : W n // repeated w 0 3 ∧ repeated w 1 4} ≃ Fin (n - 1) := {
      toFun := fun w => ⟨(w.1 0).val, by
        have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
        have h2 : (w.1 1).val + 1 = (w.1 2).val := w.2.2.1
        have := (w.1 2).isLt; omega⟩
      invFun := fun x => ⟨fun k => ⟨x.val + k.val % 3, by have := x.isLt; omega⟩,
        ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      left_inv := fun w => Subtype.ext <| funext fun j => by
        have ⟨⟨h1, h3, h4⟩, h2, _, h5⟩ := w.2
        fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsi,
    rc n 0 2 4 5 (by decide), rc n 0 3 2 5 (by decide), rc n 0 4 2 3 (by decide),
    rc n 1 3 0 5 (by decide), rc n 1 4 0 3 (by decide), rc n 2 4 0 1 (by decide),
    ct, cd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin] at h
  rw [a, if_neg hn, h]
  push_cast [Int.ofNat_sub (show 1 ≤ n by omega)]
  ring

set_option maxHeartbeats 650000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269659.main := by
  constructor
  · rw [mul_comm _ (mk _),show ((1-X)^7 : ℤ⟦X⟧) = 1 - 7*X + 21*X^2 - 35*X^3 + 35*X^4 - 21*X^5 + 7*X^6 - X^7 by ring]
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat C] <;>
      simp (disch := omega) [a_poly]
    ring
  · rintro (_|_|_|_|_|_|_|_|m) hn <;> try omega
    simp (disch := omega) [Nat.add_assoc,a_poly]
    ring
