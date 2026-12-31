import OMAReductions.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2

/-!
Count prime-free intervals by the second moment of the prime gaps.

The starts up to the square root of X contribute at most that square
root. Each remaining start lies between consecutive primes whose gap
is at least X raised to half the exponent. A gap of length g covers
at most g starts, even if its right endpoint exceeds X.
-/

open Finset Real

private noncomputable abbrev p (i : ℕ) := Nat.nth Nat.Prime i
private noncomputable abbrev gap (i : ℕ) := p (i + 1) - p i

private lemma bracket {x : ℕ} (hx : 2 ≤ x) :
    ∃ i < x, p i ≤ x ∧ x < p (i + 1) := by
  have hn : x.primeCounting ≠ 0 := by
    intro h
    have := Nat.primeCounting_eq_zero_iff.mp h
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  change Nat.count Nat.Prime (x + 1) = i + 1 at hi
  have hl : Nat.nth Nat.Prime i < x + 1 :=
    Nat.nth_lt_of_lt_count (by rw [hi]; exact Nat.lt_succ_self i)
  have hu := Nat.le_nth_count Nat.infinite_setOfPred_prime (x + 1)
  rw [hi] at hu
  have := Nat.add_two_le_nth_prime i
  exact ⟨i, by omega, Nat.le_of_lt_succ hl, hu⟩

private noncomputable def block (T : ℝ) (i : ℕ) : Finset ℕ :=
  if T ≤ (gap i : ℝ) then Ico (p i) (p (i + 1)) else ∅

private lemma count_blocks (N : ℕ) {T : ℝ} (ht : 0 < T) :
    (((range N).biUnion (block T)).card : ℝ) ≤
      ((∑ i ∈ range N, gap i ^ 2 : ℕ) : ℝ) / T := by
  calc
    _ ≤ ((∑ i ∈ range N, (block T i).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [Nat.cast_pow, le_div_iff₀ ht]
      unfold block
      split_ifs with h
      · rw [Nat.card_Ico, sq]
        exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      · rw [card_empty, Nat.cast_zero, zero_mul]
        exact sq_nonneg _

private lemma in_block {ε X : ℝ} (he : 0 < ε) (hx : 1 ≤ X)
    {x : ℕ} (hl : √X < (x : ℝ)) (hu : (x : ℝ) ≤ X)
    (bad : ¬ ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)) :
    x ∈ (range ⌊X⌋₊).biUnion (block (X ^ ((1/2 : ℝ) * ε))) := by
  have h1 := (Real.one_le_sqrt.mpr hx).trans_lt hl
  have h2 : 1 < x := by exact_mod_cast h1
  obtain ⟨i, hi, ha, hb⟩ := bracket h2
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (hi.trans_le (Nat.le_floor hu)), ?_⟩
  have hq : (x : ℝ) + (x : ℝ) ^ ε < (p (i + 1) : ℝ) := by
    by_contra! h
    exact bad ⟨p (i + 1), Nat.prime_nth_prime _, by exact_mod_cast hb, h⟩
  have hT : X ^ ((1/2 : ℝ) * ε) ≤ (gap i : ℝ) := by
    have hx0 : 0 ≤ X := zero_le_one.trans hx
    rw [Real.rpow_mul hx0, ← Real.sqrt_eq_rpow, gap, Nat.cast_sub (ha.trans hb.le)]
    have hax : (p i : ℝ) ≤ x := by exact_mod_cast ha
    exact (Real.rpow_le_rpow (Real.sqrt_nonneg X) hl.le he.le).trans (by linarith)
  rw [block, if_pos hT]
  exact mem_Ico.mpr ⟨ha, hb⟩

theorem OMA.solution : OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2.H1 := by
  intro ε X he hx
  let T := X ^ ((1/2 : ℝ) * ε)
  let A := Ioc 0 ⌊√X⌋₊
  let B := (range ⌊X⌋₊).biUnion (block T)
  have ht : 0 < T := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  calc
    _ ≤ (((A ∪ B).card : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (A ∪ B).finite_toSet
      rintro x ⟨h1, hu, bad⟩
      apply mem_union.mpr
      rcases le_or_gt (x : ℝ) (√X) with h | h
      · exact Or.inl (mem_Ioc.mpr ⟨h1, Nat.le_floor h⟩)
      · exact Or.inr (in_block he hx h hu bad)
    _ ≤ (A.card : ℝ) + B.card := by exact_mod_cast card_union_le A B
    _ ≤ _ := by
      refine add_le_add ?_ (count_blocks ⌊X⌋₊ ht)
      simpa only [A, Nat.card_Ioc, Nat.sub_zero] using Nat.floor_le (Real.sqrt_nonneg X)
