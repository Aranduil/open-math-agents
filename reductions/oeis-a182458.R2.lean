import OMAStatements.S_oeis_a182458

-- Reduction oeis-a182458.R2 of A182458: a(0)=1, a(1)=2, a(n) = (a(n-2)*a(n-1)+1) mod n.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a182458_R2

open OMA.S_oeis_a182458 Finset

/-- On geometric prefixes, the number of visits to 2 exceeds k by arbitrarily much. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ,
  k + B < ((range (3 ^ k)).filter fun i => a (i + 5) = 2).card

/-- A logarithmic upper bound counting only proper modular inverse pairs. -/
def H2 : Prop := ∃ C : ℕ, ∀ k : ℕ,
  ((range (3 ^ k)).filter fun i =>
    i + 5 < a (i + 3) * a (i + 4) ∧
    (a (i + 3) * a (i + 4)) % (i + 5) = 1).card ≤ k + C

lemma step (i : ℕ) : a (i + 2) = (a i * a (i + 1) + 1) % (i + 2) := by
  rw [a]

lemma reset (i : ℕ) : a (i + 3) * a (i + 4) = 1 ↔ a (i + 2) = 0 := by
  constructor
  · intro h
    have hx : a (i + 3) = 1 := Nat.eq_one_of_dvd_one ⟨_, h.symm⟩
    have hy : a (i + 4) = 1 := by simpa only [hx, Nat.one_mul] using h
    have hb : a (i + 2) < i + 2 := by
      rw [step]
      exact Nat.mod_lt _ (by omega)
    rw [step (i + 2), hx, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hy
    omega
  · intro h
    have hx : a (i + 3) = 1 := by
      rw [step (i + 1), h, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [step (i + 2), h, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
      hx, Nat.mul_one]

lemma two_mod (p n : ℕ) (hn : 2 < n) :
    (p + 1) % n = 2 ↔ p = 1 ∨ (n < p ∧ p % n = 1) := by
  have bound := Nat.mod_lt p (show 0 < n by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases h : p % n + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    by_cases small : p < n
    · rw [Nat.mod_eq_of_lt small]
      omega
    · have aux : p = n → p % n = 0 := by
        rintro rfl
        exact Nat.mod_self _
      omega
  · rw [show p % n + 1 = n by omega, Nat.mod_self]
    have aux : p = 1 → p % n = 1 := by
      rintro rfl
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- The count of proper modular inverse pairs is precisely the error in using
    twos to count zeros three indices earlier. This holds for every prefix. -/
lemma count_twos (N : ℕ) :
    ((range N).filter fun i => a (i + 5) = 2).card =
    ((range N).filter fun i => a (i + 2) = 0).card +
    ((range N).filter fun i => i + 5 < a (i + 3) * a (i + 4) ∧
      (a (i + 3) * a (i + 4)) % (i + 5) = 1).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union, step (i + 3), two_mod _ (i + 5) (by omega),
      reset i, and_or_left]
  · refine disjoint_left.mpr ?_
    intro i hi hj
    have h := (reset i).mpr (mem_filter.mp hi).2
    have hlt := (mem_filter.mp hj).2.1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182458.main := by
  intro many sparse hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨C, hC⟩ := sparse
  obtain ⟨k, hk⟩ := many (M + C)
  rw [count_twos] at hk
  have hz : ((range (3 ^ k)).filter fun i => a (i + 2) = 0).card ≤ M := by
    refine le_trans (card_le_card (t := range M) ?_) (card_range M).le
    intro i hi
    have h : i + 2 ≤ M := hM (show i + 2 ∈ {n : ℕ | a n = 0} from (mem_filter.mp hi).2)
    exact mem_range.mpr (by omega)
  have := hC k
  omega

end OMA.R_oeis_a182458_R2
