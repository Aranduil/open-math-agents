import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1

-- Step oeis-a066023.R4.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a066023.R4.H1.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A066023 (R. J. Mathar's conjecture)
-- Completing the square excludes the entire chart at these indices.
namespace ChartBound

def disc (n : ℕ) : ℕ :=
  (4 * (n : ℤ)^3 - 3 * (n : ℤ)^2 + 4).natAbs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bad : (List.range 301).all (fun n => n == 0 || (disc n).sqrt ^ 2 != disc n) = true := by
  decide +kernel

lemma exclude (n : ℕ) (hn : n ≤ 300) (hp : 1 < n) (y : ℤ)
    (hy : y^2 + (n:ℤ)*y = (n:ℤ)^3 - (n:ℤ)^2 + 1) : False := by
  have h : (2*y + (n:ℤ))^2 = 4*(n:ℤ)^3 - 3*(n:ℤ)^2 + 4 := by
    linear_combination 4 * hy
  have e : disc n = (2*y + (n:ℤ)).natAbs ^ 2 := by
    unfold disc
    rw [← h, Int.natAbs_pow]
  have eq : (disc n).sqrt ^ 2 = disc n := by
    simp only [e, sq, Nat.sqrt_eq]
  have v := List.all_eq_true.mp bad n (List.mem_range.mpr (by omega))
  simp [eq, show n ≠ 0 by omega] at v

end ChartBound

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro n A L D k hn hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy
  obtain ⟨y, hy⟩ := hy
  exact (ChartBound.exclude n hn hp y hy).elim
