import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Proof oeis-a099143.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1:
-- Among all 50 values k = 6t + 3 in (301, 602], only k ∈ {363, 369, 507, 525} have
-- both k and k + 6 non-squarefree, and in all four cases kempner k ≠ kempner (k + 6):
--   k = 363 (3·11²): 22 vs 41   k = 369 (3²·41): 41 vs 15
--   k = 507 (3·13²): 26 vs 19   k = 525 (3·5²·7): 10 vs 59
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a099143 (kempner)

private lemma not_sqf_imp_exists_sq_dvd {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
  by_contra hall
  push Not at hall
  apply h
  intro x hx
  by_contra hnu
  have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    exact hall 2 (by norm_num) (hx ▸ dvd_zero _)
  have hp : x.minFac.Prime := Nat.minFac_prime hx1
  exact hall x.minFac hp (dvd_trans (mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)) hx)

private lemma kempner_le_of_dvd_fact {n m : ℕ} (hpos : 0 < m) (hdvd : n ∣ m.factorial) :
    kempner n ≤ m := by
  unfold kempner
  exact Nat.sInf_le ⟨hpos, hdvd⟩

private lemma not_dvd_fact_of_prime_dvd {n m p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hmlt : m < p) :
    ¬ n ∣ m.factorial := by
  intro hdvd
  have : p ∣ m.factorial := dvd_trans hpn hdvd
  exact absurd (hp.dvd_factorial.mp this) (by omega)

private lemma kempner_eq_prime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpf : n ∣ p.factorial) :
    kempner n = p := by
  apply le_antisymm (kempner_le_of_dvd_fact hp.pos hpf)
  unfold kempner
  have hmem := Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ n ∣ m.factorial}) ⟨p, hp.pos, hpf⟩
  by_contra hlt
  exact not_dvd_fact_of_prime_dvd hp hpn (by omega) hmem.2

private lemma dvd_fact_22 : (363 : ℕ) ∣ (22 : ℕ).factorial := by
  have : 3 * 11 ∣ (21 : ℕ).factorial := dvd_trans (by norm_num : 3 * 11 ∣ (11 : ℕ).factorial) (Nat.factorial_dvd_factorial (by norm_num))
  have hc : 22 * (3 * 11) ∣ (22 : ℕ).factorial := by
    rw [show (22 : ℕ) = 21 + 1 by rfl, Nat.factorial_succ]; exact Nat.mul_dvd_mul_left 22 this
  exact dvd_trans (by norm_num : (363 : ℕ) ∣ 22 * (3 * 11)) hc

private lemma dvd_fact_26 : (507 : ℕ) ∣ (26 : ℕ).factorial := by
  have : 3 * 13 ∣ (25 : ℕ).factorial := dvd_trans (by norm_num : 3 * 13 ∣ (13 : ℕ).factorial) (Nat.factorial_dvd_factorial (by norm_num))
  have hc : 26 * (3 * 13) ∣ (26 : ℕ).factorial := by
    rw [show (26 : ℕ) = 25 + 1 by rfl, Nat.factorial_succ]; exact Nat.mul_dvd_mul_left 26 this
  exact dvd_trans (by norm_num : (507 : ℕ) ∣ 26 * (3 * 13)) hc

private lemma dvd_fact_10 : (525 : ℕ) ∣ (10 : ℕ).factorial := by decide

private lemma dvd_fact_41_9 : (369 : ℕ) ∣ (41 : ℕ).factorial := by
  have h1 : (9 : ℕ) ∣ (40 : ℕ).factorial := dvd_trans (by norm_num : (9 : ℕ) ∣ (6 : ℕ).factorial) (Nat.factorial_dvd_factorial (by norm_num))
  have h2 : 41 * 9 ∣ (41 : ℕ).factorial := by rw [show (41 : ℕ) = 40 + 1 by rfl, Nat.factorial_succ]; exact Nat.mul_dvd_mul_left 41 h1
  exact dvd_trans (by norm_num : 369 ∣ 41 * 9) h2

private lemma dvd_fact_59_9 : (531 : ℕ) ∣ (59 : ℕ).factorial := by
  have h1 : (9 : ℕ) ∣ (58 : ℕ).factorial := dvd_trans (by norm_num : (9 : ℕ) ∣ (6 : ℕ).factorial) (Nat.factorial_dvd_factorial (by norm_num))
  have h2 : 59 * 9 ∣ (59 : ℕ).factorial := by rw [show (59 : ℕ) = 58 + 1 by rfl, Nat.factorial_succ]; exact Nat.mul_dvd_mul_left 59 h1
  exact dvd_trans (by norm_num : 531 ∣ 59 * 9) h2

private lemma dvd_fact_19_27 : (513 : ℕ) ∣ (19 : ℕ).factorial := by
  have h1 : (27 : ℕ) ∣ (18 : ℕ).factorial := dvd_trans (by norm_num : (27 : ℕ) ∣ (9 : ℕ).factorial) (Nat.factorial_dvd_factorial (by norm_num))
  have h2 : 19 * 27 ∣ (19 : ℕ).factorial := by rw [show (19 : ℕ) = 18 + 1 by rfl, Nat.factorial_succ]; exact Nat.mul_dvd_mul_left 19 h1
  exact dvd_trans (by norm_num : 513 ∣ 19 * 27) h2

private lemma sqf_elim : ∀ k : ℕ, 301 < k → k ≤ 602 → k % 6 = 3 →
    k = 363 ∨ k = 369 ∨ k = 507 ∨ k = 525 ∨ Squarefree k ∨ Squarefree (k + 6) := by
  intro k hlo hhi hmod
  have hcases : k = 303 ∨ k = 309 ∨ k = 315 ∨ k = 321 ∨ k = 327 ∨ k = 333 ∨ k = 339 ∨ k = 345 ∨
      k = 351 ∨ k = 357 ∨ k = 363 ∨ k = 369 ∨ k = 375 ∨ k = 381 ∨ k = 387 ∨ k = 393 ∨ k = 399 ∨
      k = 405 ∨ k = 411 ∨ k = 417 ∨ k = 423 ∨ k = 429 ∨ k = 435 ∨ k = 441 ∨ k = 447 ∨ k = 453 ∨
      k = 459 ∨ k = 465 ∨ k = 471 ∨ k = 477 ∨ k = 483 ∨ k = 489 ∨ k = 495 ∨ k = 501 ∨ k = 507 ∨
      k = 513 ∨ k = 519 ∨ k = 525 ∨ k = 531 ∨ k = 537 ∨ k = 543 ∨ k = 549 ∨ k = 555 ∨ k = 561 ∨
      k = 567 ∨ k = 573 ∨ k = 579 ∨ k = 585 ∨ k = 591 ∨ k = 597 := by omega
  have hsf : ∀ m : ℕ, 0 < m → m ≤ 608 → (∀ p : ℕ, p.Prime → p ≤ 24 → ¬ p * p ∣ m) → Squarefree m := by
    intro m hm0 hm hno
    by_contra hns
    obtain ⟨p, hp, hpp⟩ := not_sqf_imp_exists_sq_dvd hns
    have hle : p ≤ 24 := by
      have : p * p ≤ m := Nat.le_of_dvd hm0 hpp
      by_contra hgt; have : 25 * 25 ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
    exact hno p hp hle hpp
  have hsq_ok : ∀ m : ℕ, 0 < m → m ≤ 608 → (List.range' 2 23).all (fun p => decide (m % (p * p) ≠ 0)) = true → Squarefree m := by
    intro m hm0 hm hall
    refine hsf m hm0 hm fun p hp hple hdvd => ?_
    have hp2 : 2 ≤ p := hp.two_le
    have hm' := List.all_eq_true.mp hall p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
    simp only [decide_eq_true_eq] at hm'
    exact hm' (Nat.mod_eq_zero_of_dvd hdvd)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsq_ok _ (by norm_num) (by norm_num) (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsq_ok _ (by norm_num) (by norm_num) (by decide))))))

theorem OMA.solution :
    OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd _ _ hns1 hns2 h3 heq _ _
  have hmod6 : k % 6 = 3 := by have := Nat.odd_iff.mp hodd; omega
  rcases sqf_elim k hlo hhi hmod6 with rfl | rfl | rfl | rfl | hs1 | hs2
  · have h1 : kempner 363 ≤ 22 := kempner_le_of_dvd_fact (by norm_num) dvd_fact_22
    have h2 : kempner 369 = 41 := kempner_eq_prime (by norm_num) (by norm_num) dvd_fact_41_9
    norm_num at heq; omega
  · have h1 : kempner 369 = 41 := kempner_eq_prime (by norm_num) (by norm_num) dvd_fact_41_9
    have h2 : kempner 375 ≤ 15 := kempner_le_of_dvd_fact (by norm_num) (by decide)
    norm_num at heq; omega
  · have h1 : 26 ≤ kempner 507 := by
      have hmem := Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ 507 ∣ m.factorial}) ⟨26, by norm_num, dvd_fact_26⟩
      by_contra hlt
      have hle : sInf {m : ℕ | 1 ≤ m ∧ 507 ∣ m.factorial} ≤ 25 := by
        have hlt' : sInf {m : ℕ | 1 ≤ m ∧ 507 ∣ m.factorial} < 26 := Nat.lt_of_not_ge hlt
        omega
      have hd : (13 ^ 2 : ℕ) ∣ (25 : ℕ).factorial :=
        dvd_trans (by norm_num : (13 ^ 2 : ℕ) ∣ 507)
          (dvd_trans hmem.2 (Nat.factorial_dvd_factorial hle))
      exact (by decide : ¬ (13 ^ 2 : ℕ) ∣ (25 : ℕ).factorial) hd
    have h2 : kempner 513 = 19 := kempner_eq_prime (by norm_num) (by norm_num) dvd_fact_19_27
    have h1' : 26 ≤ sInf {m | 1 ≤ m ∧ 507 ∣ m.factorial} := h1
    change sInf {m | 1 ≤ m ∧ 507 ∣ m.factorial} = kempner (507 + 6) at heq
    rw [show 507 + 6 = 513 by norm_num, h2] at heq
    omega
  · have h1 : kempner 525 ≤ 10 := kempner_le_of_dvd_fact (by norm_num) dvd_fact_10
    have h2 : kempner 531 = 59 := kempner_eq_prime (by norm_num) (by norm_num) dvd_fact_59_9
    norm_num at heq; omega
  · exact hns1 hs1
  · exact hns2 hs2
