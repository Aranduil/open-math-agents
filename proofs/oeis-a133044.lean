import OMAStatements.S_oeis_a133044
import Mathlib.Tactic

namespace A133044P
open OMA.S_oeis_a133044 PowerSeries

private lemma hp (n : ℕ) : p (n + 3) = p n + p (n + 1) := rfl

private lemma area (n : ℕ) :
    a n = 2 * p n * (p (n + 2) - p n) - (p (n + 2) - p (n + 1)) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih]
    simp only [Nat.add_assoc, Nat.reduceAdd, hp]
    ring

lemma rec (n : ℕ) (hn : 7 ≤ n) :
    a n = a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) - a (n - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff, area, Nat.add_assoc, Nat.reduceAdd, hp]
  ring

lemma gf : mk (fun n => (a n : ℚ)) * ((X ^ 3 - X ^ 2 + 2 * X - 1) * (X ^ 3 - X - 1) : ℚ⟦X⟧) =
      X * (X ^ 3 + X + 1) := by
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | m) <;>
    simp (disch := omega) [coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X, coeff_X] <;>
    try (norm_num [a, p, Finset.sum_range_succ]; done)
  have h := rec (m + 7) (by omega)
  qify at h
  simp only [Nat.reduceSubDiff] at h
  linarith

end A133044P

theorem OMA.solution : type_of% @OMA.S_oeis_a133044.main := ⟨A133044P.rec, A133044P.gf⟩
