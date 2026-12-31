import OMAReductions.R_oeis_a379725_R1_H2_R1_H1_R1

private def cert : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d :: ds => (decide (1 < d) && decide (d < 2 ^ (k + 1) - 1) &&
      decide ((2 ^ (k + 1) - 1) % d = 0)) && cert (k + 1) ds

private lemma cert_sound : ∀ (ds : List ℕ) (k : ℕ), cert k ds = true →
    ∀ j : ℕ, k ≤ j → j < k + ds.length → ¬ (2 ^ (j + 1) - 1).Prime := by
  intro ds
  induction ds with
  | nil =>
    intro k hc j hj hj2
    simp at hj2
    omega
  | cons d ds ih =>
    intro k hc j hj hj2
    simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases he : j = k
    · subst j
      intro hp
      have hdvd : d ∣ 2 ^ (k + 1) - 1 := Nat.dvd_of_mod_eq_zero hc.1.2
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
      · omega
      · omega
    · apply ih (k + 1) hc.2 j (by omega)
      simp only [List.length_cons] at hj2
      omega

private lemma comp {k d : ℕ} (h1 : 1 < d) (h2 : d < 2 ^ (k + 1) - 1)
    (h3 : (2 ^ (k + 1) - 1) % d = 0) : ¬ (2 ^ (k + 1) - 1).Prime := by
  intro hp
  have hdvd : d ∣ 2 ^ (k + 1) - 1 := Nat.dvd_of_mod_eq_zero h3
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

private lemma chunk0 (k : ℕ) (hlo : 151 ≤ k) (hhi : k < 181) :
    ¬ (2 ^ (k + 1) - 1).Prime := by
  exact cert_sound [3, 7, 3, 31, 3, 852133201, 3, 7, 3, 127, 3, 150287, 3, 7, 3, 2349023, 3, 8191, 3, 7, 3, 730753, 3, 31, 3, 7, 3, 359, 3, 43441] 151 (by decide +kernel) k hlo (by simpa using hhi)

private lemma chunk1 (k : ℕ) (hlo : 181 ≤ k) (hhi : k < 211) :
    ¬ (2 ^ (k + 1) - 1).Prime := by
  exact cert_sound [3, 7, 3, 31, 3, 2047, 3, 7, 3, 383, 3, 13821503, 3, 7, 3, 7487, 3, 164504919713, 3, 7, 3, 127, 3, 31, 3, 7, 3, 2047, 3, 15193] 181 (by decide +kernel) k hlo (by simpa using hhi)

private lemma chunk2 (k : ℕ) (hlo : 211 ≤ k) (hhi : k < 241) :
    ¬ (2 ^ (k + 1) - 1).Prime := by
  exact cert_sound [3, 7, 3, 31, 3, 127, 3, 7, 3, 8191, 3, 18287, 3, 7, 3, 26986333437777017, 3, 1504073, 3, 7, 3, 1399, 3, 31, 3, 7, 3, 479, 3, 22000409] 211 (by decide +kernel) k hlo (by simpa using hhi)

private lemma chunk3 (k : ℕ) (hlo : 241 ≤ k) (hhi : k < 271) :
    ¬ (2 ^ (k + 1) - 1).Prime := by
  exact cert_sound [3, 7, 3, 31, 3, 8191, 3, 7, 3, 503, 3, 2047, 3, 7, 3, 535006138814359, 3, 127, 3, 7, 3, 23671, 3, 31, 3, 7, 3, 13822297, 3, 15242475217] 241 (by decide +kernel) k hlo (by simpa using hhi)

private lemma chunk4 (k : ℕ) (hlo : 271 ≤ k) (hhi : k < 301) :
    ¬ (2 ^ (k + 1) - 1).Prime := by
  exact cert_sound [3, 7, 3, 31, 3, 1121297, 3, 7, 3, 80929, 3, 9623, 3, 7, 3, 127, 3, 131071, 3, 7, 3, 40122362455616221971122353, 3, 31, 3, 7, 3, 8191, 3, 127] 271 (by decide +kernel) k hlo (by simpa using hhi)

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a379725_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a379725_R1_H2_R1_H1_R1.H2
  intro k hk1 hk2 hp
  exfalso
  by_cases h0 : k < 181
  · exact chunk0 k (by omega) h0 hp
  by_cases h1 : k < 211
  · exact chunk1 k (by omega) h1 hp
  by_cases h2 : k < 241
  · exact chunk2 k (by omega) h2 hp
  by_cases h3 : k < 271
  · exact chunk3 k (by omega) h3 hp
  exact chunk4 k (by omega) (by omega) hp
