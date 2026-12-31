import OMAReductions.R_oeis_a367711_R1_H2_R2_H2_R1

namespace OMA.F1A367711B

open OMA.S_oeis_a367711

def L : List ℕ := [70, 49, 68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2]

theorem C : ∀ k < 59, L.getD (58 - k) 0 :: L.drop (59 - k) = L.drop (58 - k) ∧
    (0 < L.getD (58 - k) 0 ∧ L.getD (58 - k) 0 ∉ L.drop (59 - k) ∧
      1 < Nat.gcd (L.getD (58 - k) 0) (sopfr ((L.drop (59 - k)).headD 0))) ∧
    ∀ m < L.getD (58 - k) 0, ¬ (0 < m ∧ m ∉ L.drop (59 - k) ∧ 1 < Nat.gcd m (sopfr ((L.drop (59 - k)).headD 0))) := by
  decide +kernel

theorem T (k : ℕ) (hk : k ≤ 59) : terms k = L.drop (59 - k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h, hv, hm⟩ := C k (by omega)
    rw [terms, ih (by omega), show 59 - (k + 1) = 58 - k by omega, ← h]
    congr 1
    unfold next
    exact le_antisymm (Nat.sInf_le hv) (le_csInf ⟨_, hv⟩ fun m h' => by by_contra c; exact hm m (by omega) h')

end OMA.F1A367711B

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H2_R1.H1 := by
  intro n h1 h2
  rw [OMA.S_oeis_a367711.a, if_neg (by omega), OMA.F1A367711B.T n (by omega)]
  interval_cases n <;> decide +kernel
