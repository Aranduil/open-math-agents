import OMAStatements.S_oeis_a071281_c2

open OMA.S_oeis_a071281_c2

private def formula (i : ℕ) : ℕ :=
  match i % 6 with
  | 0 => 2 * (i / 6)
  | 1 => 3 * (i / 6)
  | 2 => i / 6
  | 3 => 3 * (i / 6) + 1
  | 4 => 2 * (i / 6) + 1
  | _ => 3 * (i / 6) + 2

private lemma thirdEven (i : ℕ) (hi : i % 2 = 0) :
    OMA.S_oeis_a071281_c2.peirce 3 (2*i) =
    OMA.S_oeis_a071281_c2.peirce 2 i := by
  change expandStream 2 (OMA.S_oeis_a071281_c2.peirce 2) (2*i) = _
  have h : (2*i)%4+1<2 := by omega
  have he : (2*i)/4*2+(2*i)%4=i := by omega
  simp only [expandStream, Nat.reduceAdd, if_pos h, he]

private lemma thirdOdd (i : ℕ) (hi : i % 2 = 1) :
    OMA.S_oeis_a071281_c2.peirce 3 (2*i) = Symbol.frac (i/2) 3 := by
  change expandStream 2 (OMA.S_oeis_a071281_c2.peirce 2) (2*i) = _
  have hr : (2*i)%4=2 := by omega
  have he : (2*i)/4=i/2 := by omega
  have hp : ¬ (((i/2+1)*2)%2=1) := by omega
  simp only [expandStream, Nat.reduceAdd, hr, he, hp, if_false, if_true,
    Nat.reduceLT]
  rfl

private lemma second (i : ℕ) (hi : i % 2 = 0) :
    OMA.S_oeis_a071281_c2.peirce 2 i =
    if i%3=2 then OMA.S_oeis_a071281_c2.peirce 1 (i/3)
    else Symbol.frac (i/3) 2 := by
  change expandStream 1 (OMA.S_oeis_a071281_c2.peirce 1) i = _
  have hr : i % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : i % 3
  · have hp : (i/3+1)%2=1 := by omega
    simp [expandStream, h, hp]
  · have hp : ¬ (i/3+1)%2=1 := by omega
    simp [expandStream, h, hp]
  · simp [expandStream, h]

private lemma firstEven (i : ℕ) (hi : i % 2 = 0) :
    OMA.S_oeis_a071281_c2.peirce 1 i = Symbol.frac (i/2) 1 := by
  change (if i%2=0 then Symbol.frac (i/2) 1 else Symbol.sep) = _
  rw [if_pos hi]

private lemma streamFormula (i : ℕ) : numeratorAt 3 i = formula i := by
  have hr : i % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : i % 6
  · rw [numeratorAt, thirdEven i (by omega), second i (by omega), if_neg (by omega)]
    simp only [formula, h]
    change i/3 = 2*(i/6)
    omega
  · rw [numeratorAt, thirdOdd i (by omega)]
    simp only [formula, h]
    change i/2 = 3*(i/6)
    omega
  · rw [numeratorAt, thirdEven i (by omega), second i (by omega), if_pos (by omega),
      firstEven _ (by omega)]
    simp only [formula, h]
    change i/3/2 = i/6
    omega
  · rw [numeratorAt, thirdOdd i (by omega)]
    simp only [formula, h]
    change i/2 = 3*(i/6)+1
    omega
  · rw [numeratorAt, thirdEven i (by omega), second i (by omega), if_neg (by omega)]
    simp only [formula, h]
    change i/3 = 2*(i/6)+1
    omega
  · rw [numeratorAt, thirdOdd i (by omega)]
    simp only [formula, h]
    change i/2 = 3*(i/6)+2
    omega

private def coeffs : List ℕ := [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1]

private lemma weight (i k : ℕ) (h : k ≤ i) :
    (if (i - k) % 6 = 0 then (i - k) / 6 + 1 else 0) =
    (if i % 6 = k % 6 then i / 6 - k / 6 + 1 else 0) := by
  split_ifs <;> omega

private lemma coeffFormula (i : ℕ) : gfCoeff 6 coeffs i = formula i := by
  by_cases hi : i < 12
  · interval_cases i <;> decide
  · unfold gfCoeff
    rw [← Finset.sum_subset (Finset.range_mono (show 12 ≤ i + 1 by omega))]
    · have hw : ∀ k ∈ Finset.range 12,
          coeffs[k]! * (if (i-k) % 6 = 0 then (i-k)/6+1 else 0) =
          coeffs[k]! * (if i % 6 = k % 6 then i/6-k/6+1 else 0) := by
        intro k hk
        rw [weight i k (by have := Finset.mem_range.mp hk; omega)]
      rw [Finset.sum_congr rfl hw]
      have hr : i % 6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases h : i % 6 <;>
        simp [Finset.sum_range_succ, coeffs, formula, h] <;> omega
    · intro k _ hk
      have hk' : coeffs.length ≤ k := by
        have hn : ¬ k < 12 := fun h => hk (Finset.mem_range.mpr h)
        simpa [coeffs] using Nat.le_of_not_gt hn
      rw [show coeffs[k]! = 0 from getElem!_neg coeffs k (Nat.not_lt.mpr hk')]
      exact Nat.zero_mul _

theorem OMA.solution : type_of% @OMA.S_oeis_a071281_c2.main := by
  constructor
  · intro i
    simp only [streamFormula]
    have h6 : (i + 6) % 6 = i % 6 := by omega
    have h12 : (i + 12) % 6 = i % 6 := by omega
    have hr : i % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases h : i % 6 <;> simp only [formula, h6, h12, h] <;> omega
  · intro i
    exact (streamFormula i).trans (coeffFormula i).symm
