import OMAReductions.R_mse_5094186_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5094186_R1_H2

open OMA.S_mse_5094186

theorem gaps_unbounded (M : ℕ) : ∃ n, M < primeGap n := by
  classical
  let B := (M + 2).factorial
  have hB : 0 < B := Nat.factorial_pos _
  have composite (q : ℕ) (hq1 : B + 2 ≤ q) (hq2 : q ≤ B + (M + 2)) :
      ¬ Nat.Prime q := by
    intro hq
    let d := q - B
    have hd1 : 2 ≤ d := by dsimp [d]; omega
    have hd2 : d ≤ M + 2 := by dsimp [d]; omega
    have hq_eq : B + d = q := by dsimp [d]; omega
    have hdiv : d ∣ q :=
      hq_eq ▸ dvd_add (Nat.dvd_factorial (by omega) hd2) (dvd_refl d)
    rcases hq.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega
  have e : ∃ n, B + 2 ≤ Nat.nth Nat.Prime n :=
    ⟨_, Nat.le_nth_count Nat.infinite_setOfPred_prime _⟩
  have hmin := Nat.find_spec e
  cases hj : Nat.find e with
  | zero =>
      rw [hj, Nat.nth_prime_zero_eq_two] at hmin
      omega
  | succ n =>
      rw [hj] at hmin
      have hbefore : Nat.nth Nat.Prime n < B + 2 :=
        lt_of_not_ge (Nat.find_min e (by rw [hj]; omega))
      have hafter : B + (M + 2) < Nat.nth Nat.Prime (n + 1) :=
        lt_of_not_ge (fun h => composite _ hmin h (Nat.prime_nth_prime _))
      exact ⟨n, by unfold primeGap; omega⟩

end OMA.P_mse_5094186_R1_H2

theorem OMA.solution : OMA.R_mse_5094186_R1.H2 := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B := (Finset.range (N + 1)).sup OMA.S_mse_5094186.primeGap
  have e : ∃ n, B < OMA.S_mse_5094186.primeGap n := OMA.P_mse_5094186_R1_H2.gaps_unbounded B
  have hmin := Nat.find_spec e
  refine ⟨Nat.find e, ?_, ?_⟩
  · intro m hm
    exact (le_of_not_gt (Nat.find_min e hm)).trans_lt hmin
  · by_contra! h
    have hmem : Nat.find e ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact hmin.not_ge (Finset.le_sup (f := OMA.S_mse_5094186.primeGap) hmem)
