import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A083339
namespace OMA.SixPartitions

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

/-- For m divisible by 4 this counts each unordered pair just once, smaller prime first. -/
def smaller (m : ℕ) : List ℕ :=
  (List.range (m / 2)).filter (fun q => decide (q.Prime ∧ (m - q).Prime))

set_option maxHeartbeats 3000000 in
theorem six (m : ℕ) (lo : 240 ≤ m) (hi : m ≤ 600) (h : m % 4 = 0) :
    6 ≤ (smaller m).length := by
  have tab : ∀ i : Fin 91, 6 ≤ (smaller (240 + 4 * i.val)).length := by
    decide +kernel
  have hm := tab ⟨m / 4 - 60, by omega⟩
  change 6 ≤ (smaller (240 + 4 * (m / 4 - 60))).length at hm
  rwa [show 240 + 4 * (m / 4 - 60) = m by omega] at hm

theorem multiplicity {n p : ℕ} (lo : 300 < n) (hi : n ≤ 600) (odd : Odd p)
    (div : p ∣ n) (lt : p < n) (r : n % 4 = p % 4) :
    6 ≤ (smaller (n - p)).length := by
  have bound : p * 5 ≤ n := by
    obtain ⟨a, ha⟩ := div
    by_cases h : 5 ≤ a
    · exact (Nat.mul_le_mul_left p h).trans_eq ha.symm
    obtain ⟨j, hj⟩ := odd
    have hl : a ≤ 4 := by omega
    interval_cases a <;> omega
  exact six _ (by omega) (by omega) (by omega)

theorem sharp : Nat.Prime 83 ∧ 83 ∣ (415 : ℕ) ∧ 415 % 4 = 83 % 4 ∧
    smaller (415 - 83) = [19, 61, 103, 109, 139, 151] := by
  decide +kernel

theorem sound {m q : ℕ} (h : q ∈ smaller m) :
    q < m / 2 ∧ q.Prime ∧ (m - q).Prime := by
  obtain ⟨hl, hpr⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hl, of_decide_eq_true hpr⟩

end OMA.SixPartitions

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n p lo hi _ odd div lt r
  have h := OMA.SixPartitions.multiplicity lo hi odd div lt r
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos (lt_of_lt_of_le (by decide : 0 < 6) h)
  obtain ⟨hh, hp, hr⟩ := OMA.SixPartitions.sound hq
  exact ⟨q, n - p - q, hp, hr, by omega⟩
