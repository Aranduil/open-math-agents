import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1
import Mathlib

/-!
# From search hardness to a monomial decision lower bound

A query for a prefix p of a witness for y is encoded as a unary length,
a zero, p, and y. The decision witness has exactly one more bit than
the query. Its first |y| bits carry the proposed solution.

Greedy reconstruction asks only about the extension by a one. A negative
reply forces the zero extension to remain feasible, even for relations
with many solutions. The machine obligations concern a single padded
test and a bounded loop with one bit of growth per call.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1

open ComplexityTheory
open scoped Classical

/-- Some efficient relation on equal-length words has no efficient selector
on its domain. There is no promise of uniqueness or of totality. -/
def H1 : Prop :=
  ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    ∀ S : List Bool → List Bool, IsPolyTime S →
      ∃ y : List Bool, (∃ w : List Bool, w.length = y.length ∧ R (y, w) = true) ∧
        ¬ ((S y).length = y.length ∧ R (y, S y) = true)

/-- Decode a unary frame and test the relevant part of a padded certificate. -/
def H2 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
    IsPolyTime (fun z : List Bool × List Bool =>
      let i := (z.1.takeWhile id).length
      let rest := z.1.drop (i + 1)
      let y := rest.drop i
      let w := z.2.take y.length
      decide (z.2.length = z.1.length + 1) && (w.take i == rest.take i) && R (y, w))

/-- Polynomial time is closed under a linear number of adaptive binary
queries with the transcript framed ahead of the original input. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun y : List Bool =>
      (fun p : List Bool =>
        let q := p ++ [true]
        p ++ [D (List.replicate q.length true ++ (false :: (q ++ y)))])^[y.length] [])

lemma frame (i : ℕ) (t : List Bool) :
    let x := List.replicate i true ++ (false :: t)
    (x.takeWhile id).length = i ∧ x.drop (i + 1) = t := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons_of_pos
      (show id true = true from rfl), List.length_cons, List.drop_succ_cons]
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

lemma as_bits (w : List Bool) (n : ℕ) (h : w.length = n) :
    ∃ f : Fin n → Bool, List.ofFn f = w := by
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

/-- The decision procedure need only be correct on well-framed queries. -/
lemma reconstruct (R : List Bool × List Bool → Bool) (D : List Bool → Bool)
    (y : List Bool) (hy : ∃ w : List Bool, w.length = y.length ∧ R (y, w) = true)
    (correct : ∀ q : List Bool,
      D (List.replicate q.length true ++ (false :: (q ++ y))) = true ↔
        ∃ w : List Bool, w.length = y.length ∧ R (y, w) = true ∧ w.take q.length = q) :
    let step := fun p : List Bool =>
      let q := p ++ [true]
      p ++ [D (List.replicate q.length true ++ (false :: (q ++ y)))]
    let out := step^[y.length] []
    out.length = y.length ∧ R (y, out) = true := by
  intro step out
  have inv (i : ℕ) (hi : i ≤ y.length) :
      ∃ w : List Bool, w.length = y.length ∧ R (y, w) = true ∧
        w.take i = step^[i] [] := by
    induction i with
    | zero =>
      obtain ⟨w, hw, hr⟩ := hy
      exact ⟨w, hw, hr, rfl⟩
    | succ i ih =>
      obtain ⟨w, hw, hr, hp⟩ := ih (by omega)
      have hlt : i < w.length := by omega
      rw [Function.iterate_succ_apply', ← hp]
      let q := w.take i ++ [true]
      have hq : q.length = i + 1 := by simp [q, Nat.min_eq_left hlt.le]
      change ∃ v : List Bool, v.length = y.length ∧ R (y, v) = true ∧
        v.take (i + 1) = w.take i ++ [D (List.replicate q.length true ++ (false :: (q ++ y)))]
      cases h : D (List.replicate q.length true ++ (false :: (q ++ y))) with
      | true =>
        obtain ⟨v, hv, ht, he⟩ := (correct q).mp h
        rw [hq] at he
        exact ⟨v, hv, ht, he⟩
      | false =>
        refine ⟨w, hw, hr, ?_⟩
        rw [List.take_succ_eq_append_getElem hlt]
        have hb : w[i] = false := by
          by_contra hn
          have ht : w[i] = true := Bool.eq_true_of_not_eq_false hn
          have yes := (correct q).mpr ⟨w, hw, hr, by
            rw [hq, List.take_succ_eq_append_getElem hlt, ht]⟩
          simp [h] at yes
        rw [hb]
  obtain ⟨w, hw, hr, he⟩ := inv y.length le_rfl
  rw [List.take_of_length_le hw.le] at he
  change w = out at he
  rw [← he]
  exact ⟨hw, hr⟩

/-- Any machine meeting the raw monomial bound also meets a polynomial
bound measured in the encoded input length. -/
lemma machine_time (D : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool)
    (c : ℕ) (h : ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
      (some (List.map M.outputAlphabet.invFun [D x])) ((x.length + 2) ^ c))) :
    IsPolyTime D := by
  have bound (x : List Bool) : x.length ≤ (BitstringEncoding.bitEncode x).length := by
    induction x with
    | nil => exact le_rfl
    | cons b t ih =>
      change t.length + 1 ≤ (true :: b :: false :: BitstringEncoding.bitEncode t).length
      simp only [List.length_cons]
      omega
  refine ⟨⟨M, (Polynomial.X + Polynomial.C 2) ^ c, fun x => ?_⟩⟩
  let run := Classical.choice (h x)
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (bound x) 2) c

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H2 := by
  rintro ⟨R, hR, hard⟩ verify loop
  let V := fun z : List Bool × List Bool =>
    let i := (z.1.takeWhile id).length
    let rest := z.1.drop (i + 1)
    let y := rest.drop i
    let w := z.2.take y.length
    decide (z.2.length = z.1.length + 1) && (w.take i == rest.take i) && R (y, w)
  refine ⟨1, V, ?_⟩
  intro D
  refine ⟨verify R hR, ?_, ?_⟩
  · intro x w hw
    have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
    simpa only [pow_one] using of_decide_eq_true he
  intro M c
  by_contra! uniform
  have hD : IsPolyTime D := machine_time D M c uniform
  obtain ⟨y, hy, fail⟩ := hard _ (loop D hD)
  apply fail
  apply reconstruct R D y hy
  intro q
  let x := List.replicate q.length true ++ (false :: (q ++ y))
  have size : y.length ≤ x.length + 1 := by simp [x]; omega
  have parse (v : List Bool) (hv : v.length = x.length + 1) :
      V (x, v) = true ↔
        R (y, v.take y.length) = true ∧ (v.take y.length).take q.length = q := by
    obtain ⟨hi, ht⟩ := frame q.length (q ++ y)
    change (x.takeWhile id).length = q.length at hi
    change x.drop (q.length + 1) = q ++ y at ht
    simp only [V, hi, ht, List.drop_left, List.take_left, hv, decide_true,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq, and_comm]
  change (if ∃ b : Fin (x.length ^ 1 + 1) → Bool, V (x, List.ofFn b) = true
    then true else false) = true ↔ _
  rw [pow_one]
  simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hr, hq⟩ := (parse _ List.length_ofFn).mp hb
    exact ⟨(List.ofFn b).take y.length, by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left size], hr, hq⟩
  · rintro ⟨w, hw, hr, hq⟩
    let v := w ++ List.replicate (x.length + 1 - y.length) false
    have hv : v.length = x.length + 1 := by
      simp only [v, List.length_append, List.length_replicate, hw]
      omega
    have take : v.take y.length = w := by
      rw [← hw]
      exact List.take_left
    obtain ⟨b, hb⟩ := as_bits v _ hv
    refine ⟨b, ?_⟩
    rw [hb, parse v hv, take]
    exact ⟨hr, hq⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1
