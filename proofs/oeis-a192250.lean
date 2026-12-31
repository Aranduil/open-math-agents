import OMAStatements.S_oeis_a192250
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1, (u n).2.2.1 + (n+1).centralBinom * (u n).2.1,
      (u n).2.2.2 + (n+1).centralBinom * ((u n).1 + (u n).2.1))

open Polynomial OMA OMA.S_oeis_a192250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192250.main := by
  have A (n : ℕ) : a (n+1) = (u n).2.2.1 := by
    have ⟨t,s,ht,hs⟩ : ∃ t s, (X:ℤ[X])^n = C (u n).2.1*X+C (u n).1+(X^2-X-1)*t ∧
        p n = C (u n).2.2.2*X+C (u n).2.2.1+(X^2-X-1)*s :=
      n.rec ⟨0,0,by simp [u,p]⟩ fun n ⟨t,s,ht,hs⟩ => by
        refine ⟨X*t+C (u n).2.1, s + C ((n+1).centralBinom : ℤ)*(X*t+C (u n).2.1), ?_, ?_⟩
        · simp [u,pow_succ,ht];ring
        · unfold p at hs ⊢
          rw [Finset.sum_range_succ,hs,pow_succ X n,ht]
          simp [u];ring
    rw [a,Nat.add_sub_cancel,(div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (j : ℕ) : ((j+1).centralBinom : ℚ) = 2*(2*j+1)/(j+1) * j.centralBinom := by
    have := j.succ_mul_centralBinom_succ
    qify at this
    field_simp
    linear_combination this
  simp [A, u]
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  simp only [e]
  push_cast
  field_simp
  ring
