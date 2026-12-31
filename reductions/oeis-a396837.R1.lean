import OMAStatements.S_oeis_a396837
import Mathlib

-- Reduction oeis-a396837.R1 of A396837: Lexicographically earliest sequence of distinct nonnegative integers whose binary values, when written on a square spiral, one bit
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` constructs the greedy sequence, and the conjecture is reduced to its surjectivity, split at 10.

* Existence. Suppose the 0-cells written so far have no pair a knight's move apart. Then
  `2^K - 1` is eligible for large `K` (`exists_eligible`): all its bits are 1, so it writes no
  0-cell, and it exceeds every earlier term. The invariant holds after the first term `0`
  (`inv_one`: a single 0-cell), and every eligible choice preserves it (`inv_succ`).
  `Eligible a n v` only reads `a` below `n` (`eligible_congr`). So the prefixes defined by
  `sInf` build a sequence with `a 0 = 0` that is least-eligible at every step `n > 0`.
* Surjectivity is split at 10. `H1`: every `v ≤ 10` occurs; the greedy sequence
  `0, 1, 2, 3, 5, 7, 6, 15, 14, 12, 4, 29, 8, 9, 13, 10, 31, 11, …` contains them by index 15.
  `H2`: every `v > 10` occurs, which is the open conjecture of the entry. Both quantify over
  every greedy sequence; it is unique, since each term is the least eligible value.
-/

namespace OMA.R_oeis_a396837_R1

open OMA.S_oeis_a396837

/-- The finite range of the conjecture: every value in `[0, 10]` occurs in the greedy sequence. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, v ≤ 10 → ∃ n : ℕ, a n = v

/-- The open tail of the conjecture: every value above 10 occurs in the greedy sequence. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 10 < v → ∃ n : ℕ, a n = v

theorem knight_self (p : ℤ × ℤ) : ¬ KnightMove p p := by
  intro hp
  simp [KnightMove] at hp

theorem bitLength_two_pow_sub_one {K : ℕ} (hK : 0 < K) : bitLength (2 ^ K - 1) ≤ K := by
  have h1 : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h2 : (2 ^ K - 1).log2 < K := (Nat.log2_lt (by omega)).2 (by omega)
  unfold bitLength
  omega

/-- `2^K - 1` has no 0-bit. -/
theorem not_zeroAt_two_pow_sub_one {s K i : ℕ} (hK : 0 < K) : ¬ ZeroAt s (2 ^ K - 1) i := by
  rintro ⟨k, hk, -, hb⟩
  have hl := bitLength_two_pow_sub_one hK
  rw [Nat.testBit_two_pow_sub_one] at hb
  simp only [decide_eq_false_iff_not, not_lt] at hb
  omega

theorem bitOffset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    ∀ m, m ≤ n → bitOffset a m = bitOffset b m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    show bitOffset a m + bitLength (a m) = bitOffset b m + bitLength (b m)
    rw [ih (by omega), h m (by omega)]

/-- `Eligible a n v` only reads `a` below `n`. -/
theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j)
    (he : Eligible a n v) : Eligible b n v := by
  have hoff := bitOffset_congr h
  simp only [Eligible, Set.mem_ofPred_eq] at he ⊢
  obtain ⟨hv, hk⟩ := he
  have conv : ∀ i, ((∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i) ∨
      ZeroAt (bitOffset b n) v i) →
      ((∃ j, j < n ∧ ZeroAt (bitOffset a j) (a j) i) ∨ ZeroAt (bitOffset a n) v i) := by
    rw [hoff n le_rfl]
    rintro i (⟨j, hj, hi⟩ | hi)
    · refine Or.inl ⟨j, hj, ?_⟩
      rw [hoff j hj.le, h j hj]
      exact hi
    · exact Or.inr hi
  refine ⟨fun j hj => by rw [← h j hj]; exact hv j hj, ?_⟩
  intro i hi i' hi'
  exact hk i (conv i hi) i' (conv i' hi')

/-- If the 0-cells written so far have no pair a knight's move apart, then a large `2^K - 1` is
eligible: it writes no 0-cell and exceeds every earlier term. -/
theorem exists_eligible (b : ℕ → ℕ) (n : ℕ)
    (hinv : ∀ i i', (∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i) →
      (∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i') →
      ¬ KnightMove (position i) (position i')) :
    ∃ v, Eligible b n v := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ Finset.range n, b j := ⟨_, rfl⟩
  refine ⟨2 ^ (M + 1) - 1, ?_⟩
  have hbig : ∀ j < n, b j < 2 ^ (M + 1) - 1 := by
    intro j hj
    have h1 : b j ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_range.mpr hj)
    have h2 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
    omega
  simp only [Eligible, Set.mem_ofPred_eq]
  refine ⟨fun j hj => (hbig j hj).ne, ?_⟩
  have cls : ∀ i, ((∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i) ∨
      ZeroAt (bitOffset b n) (2 ^ (M + 1) - 1) i) →
      (∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i) := by
    rintro i (hi | hi)
    · exact hi
    · exact absurd hi (not_zeroAt_two_pow_sub_one (by omega))
  intro i hi i' hi'
  exact hinv i i' (cls i hi) (cls i' hi')

/-- The 0-cells written after step `n` have no pair a knight's move apart. -/
theorem inv_succ (b : ℕ → ℕ) (n : ℕ) (h : Eligible b n (b n)) :
    ∀ i i', (∃ j, j < n + 1 ∧ ZeroAt (bitOffset b j) (b j) i) →
      (∃ j, j < n + 1 ∧ ZeroAt (bitOffset b j) (b j) i') →
      ¬ KnightMove (position i) (position i') := by
  simp only [Eligible, Set.mem_ofPred_eq] at h
  obtain ⟨-, h⟩ := h
  have conv : ∀ i, (∃ j, j < n + 1 ∧ ZeroAt (bitOffset b j) (b j) i) →
      (∃ j, j < n ∧ ZeroAt (bitOffset b j) (b j) i) ∨ ZeroAt (bitOffset b n) (b n) i := by
    rintro i ⟨j, hj, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, hi⟩
    · exact Or.inr hi
  intro i i' hi hi'
  exact h i (conv i hi) i' (conv i' hi')

/-- The base case: the first term `0` writes a single 0-cell. -/
theorem inv_one (b : ℕ → ℕ) (hb : b 0 = 0) :
    ∀ i i', (∃ j, j < 1 ∧ ZeroAt (bitOffset b j) (b j) i) →
      (∃ j, j < 1 ∧ ZeroAt (bitOffset b j) (b j) i') →
      ¬ KnightMove (position i) (position i') := by
  have cls : ∀ i, (∃ j, j < 1 ∧ ZeroAt (bitOffset b j) (b j) i) → i = 0 := by
    rintro i ⟨j, hj, k, hk, hi, -⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have h0 : bitOffset b 0 = 0 := rfl
    have hl : bitLength (b 0) = 1 := by
      rw [hb]
      unfold bitLength
      rw [Nat.log2_zero]
    omega
  intro i i' hi hi'
  rw [cls i hi, cls i' hi']
  exact knight_self _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396837.main := by
  intro h1 h2
  -- the prefixes of the greedy sequence
  obtain ⟨pre, hpre0, hpreS⟩ : ∃ pre : ℕ → List ℕ, pre 0 = [0] ∧ ∀ m, pre (m + 1) =
      pre m ++ [sInf {v : ℕ | Eligible (fun j => (pre m).getD j 0) (m + 1) v}] :=
    ⟨fun n => Nat.rec (motive := fun _ => List ℕ) [0]
      (fun m l => l ++ [sInf {v : ℕ | Eligible (fun j => l.getD j 0) (m + 1) v}]) n,
      rfl, fun _ => rfl⟩
  have hlen : ∀ m, (pre m).length = m + 1 := by
    intro m
    induction m with
    | zero => rw [hpre0]; rfl
    | succ m ih => rw [hpreS, List.length_append, ih]; rfl
  -- prefix stability
  have hstab : ∀ j m, j ≤ m → (pre m).getD j 0 = (pre j).getD j 0 := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hjm ih =>
      rw [hpreS, List.getD_append _ _ _ _ (by rw [hlen]; omega), ih]
  have hlast : ∀ m, (pre (m + 1)).getD (m + 1) 0 =
      sInf {v : ℕ | Eligible (fun j => (pre m).getD j 0) (m + 1) v} := by
    intro m
    rw [hpreS, List.getD_append_right _ _ _ _ (by rw [hlen])]
    simp [hlen]
  -- the greedy sequence
  have ha0 : (fun j => (pre j).getD j 0) 0 = 0 := by
    show (pre 0).getD 0 0 = 0
    rw [hpre0]
    rfl
  -- agreement of `a` with the prefix function below `m + 1`
  have agree : ∀ m, ∀ j < m + 1,
      (fun j => (pre j).getD j 0) j = (fun j => (pre m).getD j 0) j :=
    fun m j hj => (hstab j m (by omega)).symm
  have greedy : ∀ m, IsLeast {v : ℕ | Eligible (fun j => (pre j).getD j 0) (m + 1) v}
      ((pre (m + 1)).getD (m + 1) 0) := by
    intro m
    induction m with
    | zero =>
      have hne : ({v : ℕ | Eligible (fun j => (pre 0).getD j 0) (0 + 1) v} : Set ℕ).Nonempty :=
        exists_eligible _ _ (inv_one _ (by show (pre 0).getD 0 0 = 0; rw [hpre0]; rfl))
      rw [hlast]
      refine ⟨eligible_congr (fun j hj => (agree 0 j hj).symm) (Nat.sInf_mem hne), ?_⟩
      intro v hv
      exact Nat.sInf_le (eligible_congr (agree 0) hv)
    | succ m ih =>
      have hprev : Eligible (fun j => (pre (m + 1)).getD j 0) (m + 1)
          ((fun j => (pre (m + 1)).getD j 0) (m + 1)) :=
        eligible_congr (fun j hj => agree (m + 1) j (by omega)) ih.1
      have hne : ({v : ℕ | Eligible (fun j => (pre (m + 1)).getD j 0) (m + 1 + 1) v} :
          Set ℕ).Nonempty :=
        exists_eligible _ _ (inv_succ _ _ hprev)
      rw [hlast]
      refine ⟨eligible_congr (fun j hj => (agree (m + 1) j hj).symm) (Nat.sInf_mem hne), ?_⟩
      intro v hv
      exact Nat.sInf_le (eligible_congr (agree (m + 1)) hv)
  have hgreedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible (fun j => (pre j).getD j 0) n v}
      ((fun j => (pre j).getD j 0) n) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact greedy m
  refine ⟨fun j => (pre j).getD j 0, ha0, hgreedy, ?_⟩
  intro v
  rcases Nat.lt_or_ge 10 v with hv' | hv'
  · exact h2 (fun j => (pre j).getD j 0) ha0 hgreedy v hv'
  · exact h1 (fun j => (pre j).getD j 0) ha0 hgreedy v hv'

end OMA.R_oeis_a396837_R1
