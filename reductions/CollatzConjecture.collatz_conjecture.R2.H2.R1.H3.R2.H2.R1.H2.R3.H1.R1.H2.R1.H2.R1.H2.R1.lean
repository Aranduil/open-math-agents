import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
Eliminate 85 of the 450 remaining residue classes modulo `2^13 = 8192`
(18.9% of the surviving residue space): every `n` in those 85 classes has
exactly 12 even iterates among the first 19 iterates of `(3 * n + 1) / 2`,
satisfying `27 * 19 + 10 = 523 ≤ 528 = 44 * 12`. Also drops the duplicate
`n % 2 ≠ 0` binder and splits the surviving `n % 3 ≠ 2` case into `n % 3 = 0`
(`H1`) and `n % 3 = 1` (`H2`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Function CollatzConjecture

private def checkEven : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    if a % 2 = 0 then
      if b % 2 = 0 then checkEven k (a / 2) (b / 2)
      else checkEven k (3 * a) (3 * b + 1)
    else false

private def countEven : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    if a % 2 = 0 then
      if b % 2 = 0 then 1 + countEven k (a / 2) (b / 2)
      else countEven k (3 * a) (3 * b + 1)
    else 0

private lemma step_even (a b q : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    collatzStep (a * q + b) = (a / 2) * q + b / 2 := by
  rw [CollatzConjecture.collatzStep]
  have hev : Even (a * q + b) := by
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha, hb]
    simp
  rw [if_pos hev]
  have ha2 : 2 * (a / 2) = a := by omega
  have hb2 : 2 * (b / 2) = b := by omega
  calc
    (a * q + b) / 2 = ((2 * (a / 2)) * q + 2 * (b / 2)) / 2 := by rw [ha2, hb2]
    _ = (2 * ((a / 2) * q + b / 2)) / 2 := by congr 1; ring
    _ = (a / 2) * q + b / 2 := Nat.mul_div_cancel_left _ (by decide)

private lemma step_odd (a b q : ℕ) (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    collatzStep (a * q + b) = (3 * a) * q + (3 * b + 1) := by
  rw [CollatzConjecture.collatzStep]
  have hnev : ¬ Even (a * q + b) := by
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha]
    simp
    omega
  rw [if_neg hnev]
  ring

private lemma countEven_sound (k a b q : ℕ) (h : checkEven k a b = true) :
    ((Finset.range k).filter (fun i => collatzStep^[i] (a * q + b) % 2 = 0)).card =
      countEven k a b := by
  induction k generalizing a b with
  | zero => simp [countEven]
  | succ k ih =>
    unfold checkEven at h
    unfold countEven
    by_cases ha : a % 2 = 0
    · rw [Finset.card_filter, Finset.sum_range_succ', add_comm]
      have htail : (∑ x ∈ Finset.range k, if collatzStep^[x + 1] (a * q + b) % 2 = 0 then 1 else 0) =
          ((Finset.range k).filter (fun x => collatzStep^[x] (collatzStep (a * q + b)) % 2 = 0)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Function.iterate_succ_apply]
      rw [htail]
      by_cases hb : b % 2 = 0
      · simp only [ha, hb, ↓reduceIte] at h ⊢
        have hpar : collatzStep^[0] (a * q + b) % 2 = 0 := by
          change (a * q + b) % 2 = 0
          rw [Nat.add_mod, Nat.mul_mod, ha, hb]; simp
        rw [if_pos hpar, step_even a b q ha hb, ih (a / 2) (b / 2) h]
      · simp only [ha, hb, ↓reduceIte] at h ⊢
        have hpar : ¬ collatzStep^[0] (a * q + b) % 2 = 0 := by
          change ¬ (a * q + b) % 2 = 0
          rw [Nat.add_mod, Nat.mul_mod, ha]; simp; omega
        rw [if_neg hpar, zero_add, step_odd a b q ha hb, ih (3 * a) (3 * b + 1) h]
    · simp only [ha, ↓reduceIte] at h
      contradiction

private lemma drop_all :
    ∀ r ∈ ([191, 207, 255, 303, 539, 543, 623, 679, 719, 799, 1071, 1135, 1191, 1215, 1247, 1327, 1563, 1567, 1727, 1983, 2015, 2075, 2079, 2095, 2271, 2331, 2431, 2607, 2663, 3039, 3067, 3135, 3455, 3483, 3551, 3687, 3835, 3903, 3967, 4079, 4091, 4159, 4199, 4223, 4251, 4455, 4507, 4859, 4927, 4955, 5023, 5103, 5191, 5275, 5371, 5439, 5607, 5615, 5723, 5787, 5871, 5959, 5979, 6047, 6215, 6375, 6559, 6607, 6631, 6747, 6815, 6983, 7023, 7079, 7259, 7375, 7399, 7495, 7631, 7791, 7847, 7911, 7967, 8047, 8103] : List ℕ),
      r % 2 = 1 ∧ checkEven 19 12288 ((3 * r + 1) / 2) = true ∧
      12 ≤ countEven 19 12288 ((3 * r + 1) / 2) := by
  decide

/-- The `n % 3 = 0` branch after removing the 85 classes modulo `2^13`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 33768 < n → n % 4096 ≠ 27 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823,
      1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675,
      3911, 4063] : List ℕ) →
    n % 8192 ∉ ([191, 207, 255, 303, 539, 543, 623, 679, 719, 799, 1071, 1135, 1191, 1215, 1247, 1327, 1563, 1567, 1727, 1983, 2015, 2075, 2079, 2095, 2271, 2331, 2431, 2607, 2663, 3039, 3067, 3135, 3455, 3483, 3551, 3687, 3835, 3903, 3967, 4079, 4091, 4159, 4199, 4223, 4251, 4455, 4507, 4859, 4927, 4955, 5023, 5103, 5191, 5275, 5371, 5439, 5607, 5615, 5723, 5787, 5871, 5959, 5979, 6047, 6215, 6375, 6559, 6607, 6631, 6747, 6815, 6983, 7023, 7079, 7259, 7375, 7399, 7495, 7631, 7791, 7847, 7911, 7967, 8047, 8103] : List ℕ) →
    n % 3 = 0 →
    ∃ m : ℕ, 27 * m + 10 ≤ 44 * ((Finset.range m).filter
      (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card

/-- The `n % 3 = 1` branch after removing the 85 classes modulo `2^13`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 33768 < n → n % 4096 ≠ 27 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823,
      1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675,
      3911, 4063] : List ℕ) →
    n % 8192 ∉ ([191, 207, 255, 303, 539, 543, 623, 679, 719, 799, 1071, 1135, 1191, 1215, 1247, 1327, 1563, 1567, 1727, 1983, 2015, 2075, 2079, 2095, 2271, 2331, 2431, 2607, 2663, 3039, 3067, 3135, 3455, 3483, 3551, 3687, 3835, 3903, 3967, 4079, 4091, 4159, 4199, 4223, 4251, 4455, 4507, 4859, 4927, 4955, 5023, 5103, 5191, 5275, 5371, 5439, 5607, 5615, 5723, 5787, 5871, 5959, 5979, 6047, 6215, 6375, 6559, 6607, 6631, 6747, 6815, 6983, 7023, 7079, 7259, 7375, 7399, 7495, 7631, 7791, 7847, 7911, 7967, 8047, 8103] : List ℕ) →
    n % 3 = 1 →
    ∃ m : ℕ, 27 * m + 10 ≤ 44 * ((Finset.range m).filter
      (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hnodd _ hgt h4096 h1024 h4096ex h3
  by_cases hd : n % 8192 ∈ ([191, 207, 255, 303, 539, 543, 623, 679, 719, 799, 1071, 1135, 1191, 1215, 1247, 1327, 1563, 1567, 1727, 1983, 2015, 2075, 2079, 2095, 2271, 2331, 2431, 2607, 2663, 3039, 3067, 3135, 3455, 3483, 3551, 3687, 3835, 3903, 3967, 4079, 4091, 4159, 4199, 4223, 4251, 4455, 4507, 4859, 4927, 4955, 5023, 5103, 5191, 5275, 5371, 5439, 5607, 5615, 5723, 5787, 5871, 5959, 5979, 6047, 6215, 6375, 6559, 6607, 6631, 6747, 6815, 6983, 7023, 7079, 7259, 7375, 7399, 7495, 7631, 7791, 7847, 7911, 7967, 8047, 8103] : List ℕ)
  · obtain ⟨hodd, hchk, hcnt⟩ := drop_all (n % 8192) hd
    refine ⟨19, ?_⟩
    have hdiv : 8192 * (n / 8192) + n % 8192 = n := Nat.div_add_mod n 8192
    have hstart : (3 * n + 1) / 2 = 12288 * (n / 8192) + (3 * (n % 8192) + 1) / 2 := by
      have hr2 : 2 * ((3 * (n % 8192) + 1) / 2) = 3 * (n % 8192) + 1 := by omega
      calc
        (3 * n + 1) / 2 = (3 * (8192 * (n / 8192) + n % 8192) + 1) / 2 := by rw [hdiv]
        _ = (2 * (12288 * (n / 8192) + (3 * (n % 8192) + 1) / 2)) / 2 := by
          congr 1; linarith [hr2]
        _ = 12288 * (n / 8192) + (3 * (n % 8192) + 1) / 2 :=
          Nat.mul_div_cancel_left _ (by decide)
    rw [hstart, countEven_sound 19 12288 ((3 * (n % 8192) + 1) / 2) (n / 8192) hchk]
    omega
  · by_cases hm3 : n % 3 = 0
    · exact h1 n hnodd hgt h4096 h1024 h4096ex hd hm3
    · exact h2 n hnodd hgt h4096 h1024 h4096ex hd (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
