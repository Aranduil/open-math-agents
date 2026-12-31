import OMAStatements.S_oeis_a270090

open OMA.S_oeis_a270090 PowerSeries

-- Outside the light cone only the alternating background is visible.
private lemma far (t : ℕ) : ∀ i j : ℤ, t < i.natAbs ∨ t < j.natAbs →
    cell 73 t i j = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro i j h
    simp only [cell]
    simp
    omega
  | succ t ih =>
    intro i j h
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · rw [e,show (t+1)%2=1 by omega]; decide
    · rw [e,show (t+1)%2=0 by omega]; decide

-- At time four the entire deviation from the background vanishes.
private lemma uniform (t : ℕ) (ht : 4 ≤ t) :
    ∀ i j, cell 73 t i j = decide (t%2=1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have check : ∀ i ∈ Finset.Icc (-4:ℤ) 4, ∀ j ∈ Finset.Icc (-4:ℤ) 4,
        cell 73 4 i j = false := by decide +kernel
    intro i j
    by_cases h : 4 < i.natAbs ∨ 4 < j.natAbs
    · exact far 4 i j h
    · exact check i (Finset.mem_Icc.mpr (by omega)) j (Finset.mem_Icc.mpr (by omega))
  | succ t ht ih =>
    intro i j
    simp only [cell,ih]
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · rw [e,show (t+1)%2=1 by omega]; decide
    · rw [e,show (t+1)%2=0 by omega]; decide

private lemma closed (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 4 + 5 * (-1 : ℚ) ^ n + (4 + 8 * (-1 : ℚ) ^ n) * (n : ℚ) + 4 * (-1 : ℚ) ^ n * (n : ℚ) ^ 2 := by
  unfold a onCount
  rcases Nat.even_or_odd n with p|p
  · have := Nat.even_iff.mp p
    simp [uniform n h, uniform (n+1) (by omega),show (n+1)%2=1 by omega,show n%2=0 by omega,p.neg_one_pow] <;> ring
  · have := Nat.odd_iff.mp p
    simp [uniform n h, uniform (n+1) (by omega),show (n+1)%2=0 by omega,show n%2=1 by omega,p.neg_one_pow] <;> ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270090.main := by
  have recu (n : ℕ) (h : 9 ≤ n) : (a n : ℚ) = -a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) - a (n - 5) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+9 := ⟨n-9,by omega⟩
    simp (disch := omega) only [closed, Nat.add_sub_assoc, Nat.reduceSub, pow_add]
    push_cast
    ring
  refine ⟨closed, fun n h p => ?_, fun n h p => ?_, recu, ?_⟩
  · rw [closed n h,p.neg_one_pow]; ring
  · rw [closed n h,p.neg_one_pow]; ring
  · have D (F : ℚ⟦X⟧) : F * ((1-X)^2 * (1+X)^3) =
        F + F*X^1 - C 2*(F*X^2) - C 2*(F*X^3) + F*X^4 + F*X^5 := by
      simp only [map_ofNat]; ring
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
      (map_ofNat C k).symm
    rw [D]
    ext n
    simp only [nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
    by_cases h : 9 ≤ n
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recu n h]
    · have a0 : a 0 = 3 := by decide +kernel
      have a1 : a 1 = 1 := by decide +kernel
      have a2 : a 2 = 35 := by decide +kernel
      have a3 : a 3 = -40 := by decide +kernel
      interval_cases n <;> norm_num [a0,a1,a2,a3,closed]
