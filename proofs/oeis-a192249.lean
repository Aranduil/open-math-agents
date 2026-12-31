import OMAStatements.S_oeis_a192249
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1, (u n).2.2.1 + (n+5).choose 4 * (u n).2.1,
      (u n).2.2.2 + (n+5).choose 4 * ((u n).1 + (u n).2.1))

set_option maxHeartbeats 4000000 in
open Polynomial OMA OMA.S_oeis_a192249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192249.main := by
  have A (n : ℕ) : a (n+1) = (u n).2.2.2 := by
    have ⟨t,s,ht,hs⟩ : ∃ t s, (X:ℤ[X])^n = C (u n).2.1*X+C (u n).1+(X^2-X-1)*t ∧
        p n = C (u n).2.2.2*X+C (u n).2.2.1+(X^2-X-1)*s :=
      n.rec ⟨0,0,by simp [u,p]⟩ fun n ⟨t,s,ht,hs⟩ => by
        refine ⟨X*t+C (u n).2.1, s + C ((n+5).choose 4 : ℤ)*(X*t+C (u n).2.1), ?_, ?_⟩
        · simp [u,pow_succ,ht];ring
        · unfold p at hs ⊢
          rw [Finset.sum_range_succ,hs,pow_succ X n,ht]
          simp [u];ring
    rw [a,Nat.add_sub_cancel,(div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast]
  have q (n : ℕ) : (((n+4).choose 4 : ℕ) : ℚ) = (n+1)*(n+2)*(n+3)*(n+4)/24 := by
    norm_num [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right]
    ring
  simp_rw [A]
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [PowerSeries.coeff_X_pow_mul', mul_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), u, q] <;> ring
