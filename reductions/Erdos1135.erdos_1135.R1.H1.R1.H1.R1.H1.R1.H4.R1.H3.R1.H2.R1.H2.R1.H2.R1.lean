import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
Eliminate 61 of the 684 remaining residue classes modulo `2^23 = 8388608`
(8.9% of the surviving residue space): every `n` in those 61 classes drops
strictly below `n` in 37 Collatz steps (14 odd, 23 even, slope `3^14 < 2^23`,
intercept `b < r`). Then split the remaining 623 classes mod `2^23` by bit 23
(`n % 16777216 < 8388608` vs `8388608 ≤ n % 16777216`), separating the two
halves modulo `2^24` where additional drops occur. Also drops the duplicate
`n % 2 ≠ 0` binder from the parent statement.
-/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture Function

private def checkDrop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, r => decide (a < 8388608 ∧ b < r)
  | k + 1, a, b, r =>
    if a % 2 = 0 then
      if b % 2 = 0 then checkDrop k (a / 2) (b / 2) r
      else checkDrop k (3 * a) (3 * b + 1) r
    else false

private lemma step_even (a b q : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    collatzStep (a * q + b) = (a / 2) * q + b / 2 := by
  rw [CollatzConjecture.collatzStep]
  have hev : Even (a * q + b) := by
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha, hb]
    simp
  rw [if_pos hev]
  have ha2 : 2 * (a / 2) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)
  have hb2 : 2 * (b / 2) = b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)
  have hmul : 2 * ((a / 2) * q + b / 2) = a * q + b := by
    calc 2 * ((a / 2) * q + b / 2)
        = (2 * (a / 2)) * q + 2 * (b / 2) := by ring
      _ = a * q + b := by rw [ha2, hb2]
  rw [← hmul]
  exact Nat.mul_div_cancel_left _ (by decide)

private lemma step_odd (a b q : ℕ) (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    collatzStep (a * q + b) = (3 * a) * q + (3 * b + 1) := by
  rw [CollatzConjecture.collatzStep]
  have hnev : ¬ Even (a * q + b) := by
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha]
    simp [hb]
  rw [if_neg hnev]
  ring

private lemma checkDrop_sound (k a b r q : ℕ) (h : checkDrop k a b r = true) :
    collatzStep^[k] (a * q + b) < 8388608 * q + r := by
  induction k generalizing a b with
  | zero =>
    simp only [checkDrop, decide_eq_true_eq] at h
    simp only [Function.iterate_zero, id_eq]
    nlinarith [h.1, h.2]
  | succ k ih =>
    unfold checkDrop at h
    by_cases ha : a % 2 = 0
    · by_cases hb : b % 2 = 0
      · simp only [ha, hb, ↓reduceIte] at h
        rw [Function.iterate_succ_apply, step_even a b q ha hb]
        exact ih (a / 2) (b / 2) h
      · simp only [ha, hb, ↓reduceIte] at h
        rw [Function.iterate_succ_apply, step_odd a b q ha hb]
        exact ih (3 * a) (3 * b + 1) h
    · simp only [ha, ↓reduceIte] at h
      contradiction

private lemma drop_all :
    ∀ r ∈ ([491551, 493887, 494875, 507951, 754223, 1016863, 1032223, 1278279, 1279535, 1280063, 1280831, 1802303, 2065179, 2067783, 2329631, 2576159, 2588999, 2590783, 3113007, 3113023, 3376159, 3378735, 3379231, 3391515, 3640351, 3899423, 3901759, 3915823, 4162095, 4163355, 4164379, 4423727, 4424731, 4686879, 4689951, 4935455, 4949551, 5750811, 5750815, 5999423, 6246175, 6260271, 6523675, 6523931, 6785351, 7048223, 7048751, 7061531, 7307591, 7309375, 7569439, 7571775, 7585839, 7831599, 7831615, 7832111, 7834395, 8097823, 8110111, 8358719, 8359471] : List ℕ),
      checkDrop 37 8388608 r r = true := by
  decide

/-- Lower half modulo `2^24` after removing the 61 dropping classes modulo `2^23`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 301 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 262144 ∈ ([216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791, 245807] : List ℕ) →
    n % 2097152 ∉ ([229407, 229935, 231743, 232255, 233503, 245807, 492079, 493103, 494363, 494623, 495151, 753711, 1003295, 1015839, 1017391, 1018175, 1018911, 1019439, 1019935, 1032239, 1277999, 1278511, 1281055, 1540127, 1540423, 1541151, 1541679, 1542207, 1542463, 1543727, 1544223, 1556527, 1802287, 1802799, 1803823, 1805871, 1818651, 2064415, 2064431, 2064447, 2066751, 2067487, 2068511, 2080799, 2080815] : List ℕ) →
    n % 8388608 ∉ ([491551, 493887, 494875, 507951, 754223, 1016863, 1032223, 1278279, 1279535, 1280063, 1280831, 1802303, 2065179, 2067783, 2329631, 2576159, 2588999, 2590783, 3113007, 3113023, 3376159, 3378735, 3379231, 3391515, 3640351, 3899423, 3901759, 3915823, 4162095, 4163355, 4164379, 4423727, 4424731, 4686879, 4689951, 4935455, 4949551, 5750811, 5750815, 5999423, 6246175, 6260271, 6523675, 6523931, 6785351, 7048223, 7048751, 7061531, 7307591, 7309375, 7569439, 7571775, 7585839, 7831599, 7831615, 7832111, 7834395, 8097823, 8110111, 8358719, 8359471] : List ℕ) →
    n % 16777216 < 8388608 → ∃ k : ℕ, collatzStep^[k] n < n

/-- Upper half modulo `2^24` after removing the 61 dropping classes modulo `2^23`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 301 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 262144 ∈ ([216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791, 245807] : List ℕ) →
    n % 2097152 ∉ ([229407, 229935, 231743, 232255, 233503, 245807, 492079, 493103, 494363, 494623, 495151, 753711, 1003295, 1015839, 1017391, 1018175, 1018911, 1019439, 1019935, 1032239, 1277999, 1278511, 1281055, 1540127, 1540423, 1541151, 1541679, 1542207, 1542463, 1543727, 1544223, 1556527, 1802287, 1802799, 1803823, 1805871, 1818651, 2064415, 2064431, 2064447, 2066751, 2067487, 2068511, 2080799, 2080815] : List ℕ) →
    n % 8388608 ∉ ([491551, 493887, 494875, 507951, 754223, 1016863, 1032223, 1278279, 1279535, 1280063, 1280831, 1802303, 2065179, 2067783, 2329631, 2576159, 2588999, 2590783, 3113007, 3113023, 3376159, 3378735, 3379231, 3391515, 3640351, 3899423, 3901759, 3915823, 4162095, 4163355, 4164379, 4423727, 4424731, 4686879, 4689951, 4935455, 4949551, 5750811, 5750815, 5999423, 6246175, 6260271, 6523675, 6523931, 6785351, 7048223, 7048751, 7061531, 7307591, 7309375, 7569439, 7571775, 7585839, 7831599, 7831615, 7832111, 7834395, 8097823, 8110111, 8358719, 8359471] : List ℕ) →
    8388608 ≤ n % 16777216 → ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 →
    OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hnodd _ h301 h27 h18 h21
  by_cases hd : n % 8388608 ∈ ([491551, 493887, 494875, 507951, 754223, 1016863, 1032223, 1278279, 1279535, 1280063, 1280831, 1802303, 2065179, 2067783, 2329631, 2576159, 2588999, 2590783, 3113007, 3113023, 3376159, 3378735, 3379231, 3391515, 3640351, 3899423, 3901759, 3915823, 4162095, 4163355, 4164379, 4423727, 4424731, 4686879, 4689951, 4935455, 4949551, 5750811, 5750815, 5999423, 6246175, 6260271, 6523675, 6523931, 6785351, 7048223, 7048751, 7061531, 7307591, 7309375, 7569439, 7571775, 7585839, 7831599, 7831615, 7832111, 7834395, 8097823, 8110111, 8358719, 8359471] : List ℕ)
  · refine ⟨37, ?_⟩
    have hok := checkDrop_sound 37 8388608 (n % 8388608) (n % 8388608) (n / 8388608)
      (drop_all _ hd)
    have hdiv : 8388608 * (n / 8388608) + n % 8388608 = n := Nat.div_add_mod n 8388608
    rwa [hdiv] at hok
  · by_cases hbit : n % 16777216 < 8388608
    · exact h1 n hnodd h301 h27 h18 h21 hd hbit
    · exact h2 n hnodd h301 h27 h18 h21 hd (by omega)

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
