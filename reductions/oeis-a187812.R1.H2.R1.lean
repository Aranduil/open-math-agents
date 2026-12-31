import OMAReductions.R_oeis_a187812_R1

/-!
# Reduction oeis-a187812.R1.H2.R1: resolve 7 <= n <= 22 and isolate twin-prime tail

For 7 <= n <= 22 we verify directly that the least index m with cnt n m = 4 satisfies
pr m = 2 or (pr m).Prime and (pr m + 2).Prime, covering every n where pr m = 2 occurs
(n in {14, 15, 16, 17, 19, 22}) as well as witnesses up to pr 25 = 101.
For n > 22, the target splits into the finite unconditional twin-prime range 22 < n <= 50
(H1) and the asymptotic twin-prime range 50 < n (H2).
-/

-- Credit: @Carson1903

namespace OMA.R_oeis_a187812_R1_H2_R1

open OMA.S_oeis_a187812

private lemma pr_eq_of_count {m p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = m) :
    pr m = p := by
  rw [pr, ← hc]
  exact Nat.nth_count hp

private lemma count_prime_step {a b c : ℕ} (ha : Nat.count Nat.Prime a = c)
    (hpa : a.Prime) (hgt : a < b) (hnone : ∀ x, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = c + 1 := by
  have hstep : ∀ k, a < k → k ≤ b → Nat.count Nat.Prime k = c + 1 := by
    intro k hka hkb
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hka' : k = a
      · subst hka'
        simp [Nat.count_succ, ha, hpa]
      · have hnp : ¬ k.Prime := hnone k (by omega) (by omega)
        simp [Nat.count_succ, ih (by omega) (by omega), hnp]
  exact hstep b hgt le_rfl

private lemma count_prime_0 : Nat.count Nat.Prime 2 = 0 := by
  simp [Nat.count_succ, Nat.count_zero, Nat.not_prime_zero, Nat.not_prime_one]

private lemma count_prime_1 : Nat.count Nat.Prime 3 = 1 :=
  count_prime_step count_prime_0 (by norm_num) (by omega) (fun x h1 h2 => by omega)
private lemma count_prime_2 : Nat.count Nat.Prime 5 = 2 :=
  count_prime_step count_prime_1 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_3 : Nat.count Nat.Prime 7 = 3 :=
  count_prime_step count_prime_2 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_4 : Nat.count Nat.Prime 11 = 4 :=
  count_prime_step count_prime_3 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_5 : Nat.count Nat.Prime 13 = 5 :=
  count_prime_step count_prime_4 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_6 : Nat.count Nat.Prime 17 = 6 :=
  count_prime_step count_prime_5 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_7 : Nat.count Nat.Prime 19 = 7 :=
  count_prime_step count_prime_6 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_8 : Nat.count Nat.Prime 23 = 8 :=
  count_prime_step count_prime_7 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_9 : Nat.count Nat.Prime 29 = 9 :=
  count_prime_step count_prime_8 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_10 : Nat.count Nat.Prime 31 = 10 :=
  count_prime_step count_prime_9 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_11 : Nat.count Nat.Prime 37 = 11 :=
  count_prime_step count_prime_10 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_12 : Nat.count Nat.Prime 41 = 12 :=
  count_prime_step count_prime_11 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_13 : Nat.count Nat.Prime 43 = 13 :=
  count_prime_step count_prime_12 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_14 : Nat.count Nat.Prime 47 = 14 :=
  count_prime_step count_prime_13 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_15 : Nat.count Nat.Prime 53 = 15 :=
  count_prime_step count_prime_14 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_16 : Nat.count Nat.Prime 59 = 16 :=
  count_prime_step count_prime_15 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_17 : Nat.count Nat.Prime 61 = 17 :=
  count_prime_step count_prime_16 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_18 : Nat.count Nat.Prime 67 = 18 :=
  count_prime_step count_prime_17 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_19 : Nat.count Nat.Prime 71 = 19 :=
  count_prime_step count_prime_18 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_20 : Nat.count Nat.Prime 73 = 20 :=
  count_prime_step count_prime_19 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_21 : Nat.count Nat.Prime 79 = 21 :=
  count_prime_step count_prime_20 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_22 : Nat.count Nat.Prime 83 = 22 :=
  count_prime_step count_prime_21 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_23 : Nat.count Nat.Prime 89 = 23 :=
  count_prime_step count_prime_22 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_24 : Nat.count Nat.Prime 97 = 24 :=
  count_prime_step count_prime_23 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_25 : Nat.count Nat.Prime 101 = 25 :=
  count_prime_step count_prime_24 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)
private lemma count_prime_26 : Nat.count Nat.Prime 103 = 26 :=
  count_prime_step count_prime_25 (by norm_num) (by omega) (fun x h1 h2 h => by interval_cases x <;> norm_num at h)

private lemma pr_0 : pr 0 = 2 := pr_eq_of_count (by norm_num) count_prime_0
private lemma pr_1 : pr 1 = 3 := pr_eq_of_count (by norm_num) count_prime_1
private lemma pr_2 : pr 2 = 5 := pr_eq_of_count (by norm_num) count_prime_2
private lemma pr_3 : pr 3 = 7 := pr_eq_of_count (by norm_num) count_prime_3
private lemma pr_4 : pr 4 = 11 := pr_eq_of_count (by norm_num) count_prime_4
private lemma pr_5 : pr 5 = 13 := pr_eq_of_count (by norm_num) count_prime_5
private lemma pr_6 : pr 6 = 17 := pr_eq_of_count (by norm_num) count_prime_6
private lemma pr_7 : pr 7 = 19 := pr_eq_of_count (by norm_num) count_prime_7
private lemma pr_8 : pr 8 = 23 := pr_eq_of_count (by norm_num) count_prime_8
private lemma pr_9 : pr 9 = 29 := pr_eq_of_count (by norm_num) count_prime_9
private lemma pr_10 : pr 10 = 31 := pr_eq_of_count (by norm_num) count_prime_10
private lemma pr_11 : pr 11 = 37 := pr_eq_of_count (by norm_num) count_prime_11
private lemma pr_12 : pr 12 = 41 := pr_eq_of_count (by norm_num) count_prime_12
private lemma pr_13 : pr 13 = 43 := pr_eq_of_count (by norm_num) count_prime_13
private lemma pr_14 : pr 14 = 47 := pr_eq_of_count (by norm_num) count_prime_14
private lemma pr_15 : pr 15 = 53 := pr_eq_of_count (by norm_num) count_prime_15
private lemma pr_16 : pr 16 = 59 := pr_eq_of_count (by norm_num) count_prime_16
private lemma pr_17 : pr 17 = 61 := pr_eq_of_count (by norm_num) count_prime_17
private lemma pr_18 : pr 18 = 67 := pr_eq_of_count (by norm_num) count_prime_18
private lemma pr_19 : pr 19 = 71 := pr_eq_of_count (by norm_num) count_prime_19
private lemma pr_20 : pr 20 = 73 := pr_eq_of_count (by norm_num) count_prime_20
private lemma pr_21 : pr 21 = 79 := pr_eq_of_count (by norm_num) count_prime_21
private lemma pr_22 : pr 22 = 83 := pr_eq_of_count (by norm_num) count_prime_22
private lemma pr_23 : pr 23 = 89 := pr_eq_of_count (by norm_num) count_prime_23
private lemma pr_24 : pr 24 = 97 := pr_eq_of_count (by norm_num) count_prime_24
private lemma pr_25 : pr 25 = 101 := pr_eq_of_count (by norm_num) count_prime_25
private lemma pr_26 : pr 26 = 103 := pr_eq_of_count (by norm_num) count_prime_26

private lemma cnt_eq_of_bounds {n m a b lo hi : ℕ} (ha : pr m = a) (hb : pr (m + 1) = b)
    (hlo : a * n = lo) (hhi : b * n = hi) :
    cnt n m = ((Finset.Ioo lo hi).filter Nat.Prime).card := by
  simp [cnt, ha, hb, hlo, hhi]

private lemma card_ne_four_of_five_primes {a b p₁ p₂ p₃ p₄ p₅ : ℕ}
    (h1 : p₁ < p₂) (h2 : p₂ < p₃) (h3 : p₃ < p₄) (h4 : p₄ < p₅)
    (hlo : a < p₁) (hhi : p₅ < b)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime) (hp₅ : p₅.Prime) :
    ((Finset.Ioo a b).filter Nat.Prime).card ≠ 4 := by
  have hsub : ({p₁, p₂, p₃, p₄, p₅} : Finset ℕ) ⊆ (Finset.Ioo a b).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by assumption⟩
  have hcard : ({p₁, p₂, p₃, p₄, p₅} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp <;> omega
  have hle := Finset.card_le_card hsub
  omega

private lemma card_eq_four_of_four_primes {a b p₁ p₂ p₃ p₄ : ℕ}
    (h1 : p₁ < p₂) (h2 : p₂ < p₃) (h3 : p₃ < p₄)
    (hlo : a < p₁) (hhi : p₄ < b)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (honly : ∀ x, a < x → x < b → x.Prime → x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄) :
    ((Finset.Ioo a b).filter Nat.Prime).card = 4 := by
  have heq : (Finset.Ioo a b).filter Nat.Prime = {p₁, p₂, p₃, p₄} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxp⟩
      exact honly x hx1 hx2 hxp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨⟨by omega, by omega⟩, by assumption⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp <;> omega

private lemma good_of_idx {m : ℕ} (hm : m ∈ ({0, 1, 2, 4, 6, 9, 12, 16, 19, 25} : Finset ℕ)) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact pr_0
  · right; rw [pr_1]; norm_num
  · right; rw [pr_2]; norm_num
  · right; rw [pr_4]; norm_num
  · right; rw [pr_6]; norm_num
  · right; rw [pr_9]; norm_num
  · right; rw [pr_12]; norm_num
  · right; rw [pr_16]; norm_num
  · right; rw [pr_19]; norm_num
  · right; rw [pr_25]; norm_num

private lemma base_7 (m : ℕ) (hm : cnt 7 m = 4) (hmin : ∀ l < m, cnt 7 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 7 2 = 4 := by
    rw [cnt_eq_of_bounds pr_2 pr_3 (by norm_num : 5 * 7 = 35) (by norm_num : 7 * 7 = 49)]
    apply card_eq_four_of_four_primes (p₁ := 37) (p₂ := 41) (p₃ := 43) (p₄ := 47)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 2 := by
    by_contra hgt
    exact hmin 2 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)

private lemma base_8 (m : ℕ) (hm : cnt 8 m = 4) (hmin : ∀ l < m, cnt 8 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 8 2 = 4 := by
    rw [cnt_eq_of_bounds pr_2 pr_3 (by norm_num : 5 * 8 = 40) (by norm_num : 7 * 8 = 56)]
    apply card_eq_four_of_four_primes (p₁ := 41) (p₂ := 43) (p₃ := 47) (p₄ := 53)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 2 := by
    by_contra hgt
    exact hmin 2 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)

private lemma base_9 (m : ℕ) (hm : cnt 9 m = 4) (hmin : ∀ l < m, cnt 9 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 9 2 = 4 := by
    rw [cnt_eq_of_bounds pr_2 pr_3 (by norm_num : 5 * 9 = 45) (by norm_num : 7 * 9 = 63)]
    apply card_eq_four_of_four_primes (p₁ := 47) (p₂ := 53) (p₃ := 59) (p₄ := 61)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 2 := by
    by_contra hgt
    exact hmin 2 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)

private lemma base_10 (m : ℕ) (hm : cnt 10 m = 4) (hmin : ∀ l < m, cnt 10 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 10 2 = 4 := by
    rw [cnt_eq_of_bounds pr_2 pr_3 (by norm_num : 5 * 10 = 50) (by norm_num : 7 * 10 = 70)]
    apply card_eq_four_of_four_primes (p₁ := 53) (p₂ := 59) (p₃ := 61) (p₄ := 67)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 2 := by
    by_contra hgt
    exact hmin 2 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)

private lemma base_11 (m : ℕ) (hm : cnt 11 m = 4) (hmin : ∀ l < m, cnt 11 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 11 4 = 4 := by
    rw [cnt_eq_of_bounds pr_4 pr_5 (by norm_num : 11 * 11 = 121) (by norm_num : 13 * 11 = 143)]
    apply card_eq_four_of_four_primes (p₁ := 127) (p₂ := 131) (p₃ := 137) (p₄ := 139)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 4 := by
    by_contra hgt
    exact hmin 4 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 77) (b := 121) (p₁ := 79) (p₂ := 83) (p₃ := 89) (p₄ := 97) (p₅ := 101)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 11 = 77) (by norm_num : 11 * 11 = 121)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_12 (m : ℕ) (hm : cnt 12 m = 4) (hmin : ∀ l < m, cnt 12 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 12 4 = 4 := by
    rw [cnt_eq_of_bounds pr_4 pr_5 (by norm_num : 11 * 12 = 132) (by norm_num : 13 * 12 = 156)]
    apply card_eq_four_of_four_primes (p₁ := 137) (p₂ := 139) (p₃ := 149) (p₄ := 151)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 4 := by
    by_contra hgt
    exact hmin 4 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 84) (b := 132) (p₁ := 89) (p₂ := 97) (p₃ := 101) (p₄ := 103) (p₅ := 107)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 12 = 84) (by norm_num : 11 * 12 = 132)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_13 (m : ℕ) (hm : cnt 13 m = 4) (hmin : ∀ l < m, cnt 13 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 13 19 = 4 := by
    rw [cnt_eq_of_bounds pr_19 pr_20 (by norm_num : 71 * 13 = 923) (by norm_num : 73 * 13 = 949)]
    apply card_eq_four_of_four_primes (p₁ := 929) (p₂ := 937) (p₃ := 941) (p₄ := 947)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 19 := by
    by_contra hgt
    exact hmin 19 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 91) (b := 143) (p₁ := 97) (p₂ := 101) (p₃ := 103) (p₄ := 107) (p₅ := 109)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 13 = 91) (by norm_num : 11 * 13 = 143)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 169) (b := 221) (p₁ := 173) (p₂ := 179) (p₃ := 181) (p₄ := 191) (p₅ := 193)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_5 pr_6 (by norm_num : 13 * 13 = 169) (by norm_num : 17 * 13 = 221)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 247) (b := 299) (p₁ := 251) (p₂ := 257) (p₃ := 263) (p₄ := 269) (p₅ := 271)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_7 pr_8 (by norm_num : 19 * 13 = 247) (by norm_num : 23 * 13 = 299)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 299) (b := 377) (p₁ := 307) (p₂ := 311) (p₃ := 313) (p₄ := 317) (p₅ := 331)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_8 pr_9 (by norm_num : 23 * 13 = 299) (by norm_num : 29 * 13 = 377)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 403) (b := 481) (p₁ := 409) (p₂ := 419) (p₃ := 421) (p₄ := 431) (p₅ := 433)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_10 pr_11 (by norm_num : 31 * 13 = 403) (by norm_num : 37 * 13 = 481)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 481) (b := 533) (p₁ := 487) (p₂ := 491) (p₃ := 499) (p₄ := 503) (p₅ := 509)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_11 pr_12 (by norm_num : 37 * 13 = 481) (by norm_num : 41 * 13 = 533)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 559) (b := 611) (p₁ := 563) (p₂ := 569) (p₃ := 571) (p₄ := 577) (p₅ := 587)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_13 pr_14 (by norm_num : 43 * 13 = 559) (by norm_num : 47 * 13 = 611)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 611) (b := 689) (p₁ := 613) (p₂ := 617) (p₃ := 619) (p₄ := 631) (p₅ := 641)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_14 pr_15 (by norm_num : 47 * 13 = 611) (by norm_num : 53 * 13 = 689)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 689) (b := 767) (p₁ := 691) (p₂ := 701) (p₃ := 709) (p₄ := 719) (p₅ := 727)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_15 pr_16 (by norm_num : 53 * 13 = 689) (by norm_num : 59 * 13 = 767)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 793) (b := 871) (p₁ := 797) (p₂ := 809) (p₃ := 811) (p₄ := 821) (p₅ := 823)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_17 pr_18 (by norm_num : 61 * 13 = 793) (by norm_num : 67 * 13 = 871)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 871) (b := 923) (p₁ := 877) (p₂ := 881) (p₃ := 883) (p₄ := 887) (p₅ := 907)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_18 pr_19 (by norm_num : 67 * 13 = 871) (by norm_num : 71 * 13 = 923)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_14 (m : ℕ) (hm : cnt 14 m = 4) (hmin : ∀ l < m, cnt 14 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 14 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 14 = 28) (by norm_num : 3 * 14 = 42)]
    apply card_eq_four_of_four_primes (p₁ := 29) (p₂ := 31) (p₃ := 37) (p₄ := 41)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

private lemma base_15 (m : ℕ) (hm : cnt 15 m = 4) (hmin : ∀ l < m, cnt 15 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 15 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 15 = 30) (by norm_num : 3 * 15 = 45)]
    apply card_eq_four_of_four_primes (p₁ := 31) (p₂ := 37) (p₃ := 41) (p₄ := 43)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

private lemma base_16 (m : ℕ) (hm : cnt 16 m = 4) (hmin : ∀ l < m, cnt 16 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 16 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 16 = 32) (by norm_num : 3 * 16 = 48)]
    apply card_eq_four_of_four_primes (p₁ := 37) (p₂ := 41) (p₃ := 43) (p₄ := 47)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

private lemma base_17 (m : ℕ) (hm : cnt 17 m = 4) (hmin : ∀ l < m, cnt 17 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 17 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 17 = 34) (by norm_num : 3 * 17 = 51)]
    apply card_eq_four_of_four_primes (p₁ := 37) (p₂ := 41) (p₃ := 43) (p₄ := 47)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

private lemma base_18 (m : ℕ) (hm : cnt 18 m = 4) (hmin : ∀ l < m, cnt 18 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 18 9 = 4 := by
    rw [cnt_eq_of_bounds pr_9 pr_10 (by norm_num : 29 * 18 = 522) (by norm_num : 31 * 18 = 558)]
    apply card_eq_four_of_four_primes (p₁ := 523) (p₂ := 541) (p₃ := 547) (p₄ := 557)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 9 := by
    by_contra hgt
    exact hmin 9 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 126) (b := 198) (p₁ := 127) (p₂ := 131) (p₃ := 137) (p₄ := 139) (p₅ := 149)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 18 = 126) (by norm_num : 11 * 18 = 198)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 234) (b := 306) (p₁ := 239) (p₂ := 241) (p₃ := 251) (p₄ := 257) (p₅ := 263)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_5 pr_6 (by norm_num : 13 * 18 = 234) (by norm_num : 17 * 18 = 306)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 342) (b := 414) (p₁ := 347) (p₂ := 349) (p₃ := 353) (p₄ := 359) (p₅ := 367)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_7 pr_8 (by norm_num : 19 * 18 = 342) (by norm_num : 23 * 18 = 414)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 414) (b := 522) (p₁ := 419) (p₂ := 421) (p₃ := 431) (p₄ := 433) (p₅ := 439)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_8 pr_9 (by norm_num : 23 * 18 = 414) (by norm_num : 29 * 18 = 522)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_19 (m : ℕ) (hm : cnt 19 m = 4) (hmin : ∀ l < m, cnt 19 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 19 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 19 = 38) (by norm_num : 3 * 19 = 57)]
    apply card_eq_four_of_four_primes (p₁ := 41) (p₂ := 43) (p₃ := 47) (p₄ := 53)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

private lemma base_20 (m : ℕ) (hm : cnt 20 m = 4) (hmin : ∀ l < m, cnt 20 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 20 25 = 4 := by
    rw [cnt_eq_of_bounds pr_25 pr_26 (by norm_num : 101 * 20 = 2020) (by norm_num : 103 * 20 = 2060)]
    apply card_eq_four_of_four_primes (p₁ := 2027) (p₂ := 2029) (p₃ := 2039) (p₄ := 2053)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 25 := by
    by_contra hgt
    exact hmin 25 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 140) (b := 220) (p₁ := 149) (p₂ := 151) (p₃ := 157) (p₄ := 163) (p₅ := 167)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 20 = 140) (by norm_num : 11 * 20 = 220)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 260) (b := 340) (p₁ := 263) (p₂ := 269) (p₃ := 271) (p₄ := 277) (p₅ := 281)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_5 pr_6 (by norm_num : 13 * 20 = 260) (by norm_num : 17 * 20 = 340)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 380) (b := 460) (p₁ := 383) (p₂ := 389) (p₃ := 397) (p₄ := 401) (p₅ := 409)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_7 pr_8 (by norm_num : 19 * 20 = 380) (by norm_num : 23 * 20 = 460)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 460) (b := 580) (p₁ := 461) (p₂ := 463) (p₃ := 467) (p₄ := 479) (p₅ := 487)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_8 pr_9 (by norm_num : 23 * 20 = 460) (by norm_num : 29 * 20 = 580)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 620) (b := 740) (p₁ := 631) (p₂ := 641) (p₃ := 643) (p₄ := 647) (p₅ := 653)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_10 pr_11 (by norm_num : 31 * 20 = 620) (by norm_num : 37 * 20 = 740)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 740) (b := 820) (p₁ := 743) (p₂ := 751) (p₃ := 757) (p₄ := 761) (p₅ := 769)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_11 pr_12 (by norm_num : 37 * 20 = 740) (by norm_num : 41 * 20 = 820)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 860) (b := 940) (p₁ := 863) (p₂ := 877) (p₃ := 881) (p₄ := 883) (p₅ := 887)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_13 pr_14 (by norm_num : 43 * 20 = 860) (by norm_num : 47 * 20 = 940)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 940) (b := 1060) (p₁ := 941) (p₂ := 947) (p₃ := 953) (p₄ := 967) (p₅ := 971)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_14 pr_15 (by norm_num : 47 * 20 = 940) (by norm_num : 53 * 20 = 1060)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1060) (b := 1180) (p₁ := 1061) (p₂ := 1063) (p₃ := 1069) (p₄ := 1087) (p₅ := 1091)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_15 pr_16 (by norm_num : 53 * 20 = 1060) (by norm_num : 59 * 20 = 1180)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1220) (b := 1340) (p₁ := 1223) (p₂ := 1229) (p₃ := 1231) (p₄ := 1237) (p₅ := 1249)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_17 pr_18 (by norm_num : 61 * 20 = 1220) (by norm_num : 67 * 20 = 1340)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1340) (b := 1420) (p₁ := 1361) (p₂ := 1367) (p₃ := 1373) (p₄ := 1381) (p₅ := 1399)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_18 pr_19 (by norm_num : 67 * 20 = 1340) (by norm_num : 71 * 20 = 1420)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1460) (b := 1580) (p₁ := 1471) (p₂ := 1481) (p₃ := 1483) (p₄ := 1487) (p₅ := 1489)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_20 pr_21 (by norm_num : 73 * 20 = 1460) (by norm_num : 79 * 20 = 1580)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1580) (b := 1660) (p₁ := 1583) (p₂ := 1597) (p₃ := 1601) (p₄ := 1607) (p₅ := 1609)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_21 pr_22 (by norm_num : 79 * 20 = 1580) (by norm_num : 83 * 20 = 1660)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1660) (b := 1780) (p₁ := 1663) (p₂ := 1667) (p₃ := 1669) (p₄ := 1693) (p₅ := 1697)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_22 pr_23 (by norm_num : 83 * 20 = 1660) (by norm_num : 89 * 20 = 1780)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1780) (b := 1940) (p₁ := 1783) (p₂ := 1787) (p₃ := 1789) (p₄ := 1801) (p₅ := 1811)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_23 pr_24 (by norm_num : 89 * 20 = 1780) (by norm_num : 97 * 20 = 1940)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1940) (b := 2020) (p₁ := 1949) (p₂ := 1951) (p₃ := 1973) (p₄ := 1979) (p₅ := 1987)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_24 pr_25 (by norm_num : 97 * 20 = 1940) (by norm_num : 101 * 20 = 2020)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_21 (m : ℕ) (hm : cnt 21 m = 4) (hmin : ∀ l < m, cnt 21 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 21 16 = 4 := by
    rw [cnt_eq_of_bounds pr_16 pr_17 (by norm_num : 59 * 21 = 1239) (by norm_num : 61 * 21 = 1281)]
    apply card_eq_four_of_four_primes (p₁ := 1249) (p₂ := 1259) (p₃ := 1277) (p₄ := 1279)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 16 := by
    by_contra hgt
    exact hmin 16 (by omega) hwk
  interval_cases m
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 147) (b := 231) (p₁ := 149) (p₂ := 151) (p₃ := 157) (p₄ := 163) (p₅ := 167)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_3 pr_4 (by norm_num : 7 * 21 = 147) (by norm_num : 11 * 21 = 231)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 273) (b := 357) (p₁ := 277) (p₂ := 281) (p₃ := 283) (p₄ := 293) (p₅ := 307)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_5 pr_6 (by norm_num : 13 * 21 = 273) (by norm_num : 17 * 21 = 357)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 399) (b := 483) (p₁ := 401) (p₂ := 409) (p₃ := 419) (p₄ := 421) (p₅ := 431)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_7 pr_8 (by norm_num : 19 * 21 = 399) (by norm_num : 23 * 21 = 483)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 483) (b := 609) (p₁ := 487) (p₂ := 491) (p₃ := 499) (p₄ := 503) (p₅ := 509)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_8 pr_9 (by norm_num : 23 * 21 = 483) (by norm_num : 29 * 21 = 609)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 651) (b := 777) (p₁ := 653) (p₂ := 659) (p₃ := 661) (p₄ := 673) (p₅ := 677)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_10 pr_11 (by norm_num : 31 * 21 = 651) (by norm_num : 37 * 21 = 777)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 777) (b := 861) (p₁ := 787) (p₂ := 797) (p₃ := 809) (p₄ := 811) (p₅ := 821)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_11 pr_12 (by norm_num : 37 * 21 = 777) (by norm_num : 41 * 21 = 861)]
    exact hm
  · exact good_of_idx (by decide)
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 903) (b := 987) (p₁ := 907) (p₂ := 911) (p₃ := 919) (p₄ := 929) (p₅ := 937)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_13 pr_14 (by norm_num : 43 * 21 = 903) (by norm_num : 47 * 21 = 987)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 987) (b := 1113) (p₁ := 991) (p₂ := 997) (p₃ := 1009) (p₄ := 1013) (p₅ := 1019)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_14 pr_15 (by norm_num : 47 * 21 = 987) (by norm_num : 53 * 21 = 1113)]
    exact hm
  · exfalso
    apply card_ne_four_of_five_primes
      (a := 1113) (b := 1239) (p₁ := 1117) (p₂ := 1123) (p₃ := 1129) (p₄ := 1151) (p₅ := 1153)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← cnt_eq_of_bounds pr_15 pr_16 (by norm_num : 53 * 21 = 1113) (by norm_num : 59 * 21 = 1239)]
    exact hm
  · exact good_of_idx (by decide)

private lemma base_22 (m : ℕ) (hm : cnt 22 m = 4) (hmin : ∀ l < m, cnt 22 l ≠ 4) :
    pr m = 2 ∨ (pr m).Prime ∧ (pr m + 2).Prime := by
  have hwk : cnt 22 0 = 4 := by
    rw [cnt_eq_of_bounds pr_0 pr_1 (by norm_num : 2 * 22 = 44) (by norm_num : 3 * 22 = 66)]
    apply card_eq_four_of_four_primes (p₁ := 47) (p₂ := 53) (p₃ := 59) (p₄ := 61)
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · intro x hx1 hx2 hxp
      interval_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | (exfalso; norm_num at hxp)
  have hmle : m ≤ 0 := by
    by_contra hgt
    exact hmin 0 (by omega) hwk
  have hm0 : m = 0 := by omega
  subst hm0
  exact good_of_idx (by decide)

/-- Unconditional finite verification for 22 < n <= 50: every minimal 4-prime
witness is the lesser member of a twin-prime pair. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 < n → n ≤ 50 → ∀ m : ℕ, cnt n m = 4 →
    (∀ l < m, cnt n l ≠ 4) → (pr m).Prime ∧ (pr m + 2).Prime

/-- Asymptotic range n > 50 under the twin-prime hypothesis. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
    ∀ n : ℕ, 50 < n → ∀ m : ℕ, cnt n m = 4 →
      (∀ l < m, cnt n l ≠ 4) → (pr m).Prime ∧ (pr m + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187812_R1.H2 := by
  intro h1 h2 hTwin n hn m hm hmin
  by_cases h22 : n ≤ 22
  · interval_cases n
    · exact base_7 m hm hmin
    · exact base_8 m hm hmin
    · exact base_9 m hm hmin
    · exact base_10 m hm hmin
    · exact base_11 m hm hmin
    · exact base_12 m hm hmin
    · exact base_13 m hm hmin
    · exact base_14 m hm hmin
    · exact base_15 m hm hmin
    · exact base_16 m hm hmin
    · exact base_17 m hm hmin
    · exact base_18 m hm hmin
    · exact base_19 m hm hmin
    · exact base_20 m hm hmin
    · exact base_21 m hm hmin
    · exact base_22 m hm hmin
  · by_cases h50 : n ≤ 50
    · exact Or.inr (h1 n (by omega) h50 m hm hmin)
    · exact Or.inr (h2 hTwin n (by omega) m hm hmin)

end OMA.R_oeis_a187812_R1_H2_R1
