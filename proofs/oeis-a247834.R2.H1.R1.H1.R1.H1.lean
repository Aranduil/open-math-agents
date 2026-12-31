import OMAReductions.R_oeis_a247834_R2_H1_R1_H1_R1

private lemma primeCounting_lt_of_prime {a b r : ℕ} (hr : r.Prime) (h1 : a < r) (h2 : r ≤ b) :
    a.primeCounting < b.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  have hle1 : Nat.count Nat.Prime (a + 1) ≤ Nat.count Nat.Prime r :=
    Nat.count_monotone Nat.Prime h1
  have hsucc : Nat.count Nat.Prime (r + 1) = Nat.count Nat.Prime r + 1 := by
    rw [Nat.count_succ, if_pos hr]
  have hle2 : Nat.count Nat.Prime (r + 1) ≤ Nat.count Nat.Prime (b + 1) :=
    Nat.count_monotone Nat.Prime (Nat.succ_le_succ h2)
  omega

private def checkDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else if n % d == 0 then false
    else checkDiv n fuel (d + 1)

private def isPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && checkDiv n 75 2

private lemma checkDiv_sound (n fuel d : ℕ) (h : checkDiv n fuel d = true) :
    ∀ m, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => intro m hm1 hm2; omega
  | succ fuel ih =>
    intro m hm1 hm2 hsq hdvd
    unfold checkDiv at h
    split at h
    · nlinarith
    · split at h
      · exact Bool.false_ne_true h
      · rename_i hlt hmod
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · have : n % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
          exact hmod (by simp [this])
        · exact ih (d + 1) h m hgt (by omega) hsq hdvd

private lemma checkDiv_complete {n : ℕ} (hp : n.Prime) :
    ∀ fuel d, 2 ≤ d → checkDiv n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ fuel ih =>
    intro d hd
    unfold checkDiv
    split
    · rfl
    · rename_i hge
      have hdlt : d < n := by nlinarith
      have hndvd : ¬ d ∣ n := fun h => by
        rcases hp.eq_one_or_self_of_dvd d h with rfl | rfl <;> omega
      have hmod : (n % d == 0) = false := by simp [Nat.dvd_iff_mod_eq_zero.not.mp hndvd]
      rw [hmod]
      exact ih (d + 1) (by omega)

private lemma isPrime_of_prime {n : ℕ} (hp : n.Prime) : isPrime n = true := by
  unfold isPrime
  simp [hp.two_le, checkDiv_complete hp]

private lemma prime_of_isPrime {n : ℕ} (hle : n ≤ 5625) (h : isPrime n = true) : n.Prime := by
  unfold isPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 2 + 75 := by nlinarith
  exact checkDiv_sound n 75 2 h.2 n.minFac hm_ge hm_lt hm_sq hm_dvd

private def checkNoPrime (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !isPrime (a + k) && checkNoPrime a k

private lemma checkNoPrime_spec (a : ℕ) :
    ∀ k, checkNoPrime a k = true → ∀ j < k, isPrime (a + j) = false := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    simp only [checkNoPrime, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def tbl : List (ℕ × ℕ × ℕ) :=
  [(5, 7, 13), (7, 11, 19), (11, 13, 37), (13, 17, 47), (17, 19, 71), (19, 23, 83),
   (23, 29, 113), (29, 31, 157), (31, 37, 173), (37, 41, 227), (41, 43, 263), (43, 47, 283),
   (47, 53, 331), (53, 59, 389), (59, 61, 457), (61, 67, 479), (67, 71, 557), (71, 73, 599),
   (73, 79, 631), (79, 83, 709), (83, 89, 757), (89, 97, 853), (97, 101, 967), (101, 103, 1019),
   (103, 107, 1049), (107, 109, 1109), (109, 113, 1151), (113, 127, 1213), (127, 131, 1433),
   (131, 137, 1511), (137, 139, 1607), (139, 149, 1657), (149, 151, 1823)]

private def okEntry (e : ℕ × ℕ × ℕ) : Bool :=
  let (p, q0, r) := e
  decide (p < q0) && checkNoPrime (p + 1) (q0 - p - 1) &&
  isPrime r && decide (r ≤ 5625) && decide (p ^ 3 < r * r) && decide (r * r ≤ p ^ 2 * q0)

private lemma all_ok : tbl.all okEntry = true := by decide

private lemma all_covered :
    ∀ i : Fin 146, isPrime (i.1 + 5) = true → tbl.any (fun e => e.1 == i.1 + 5) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a247834_R2_H1_R1_H1_R1.H1 := by
  intro p q hple hp hq hp5 hpq _
  have hi : p - 5 < 146 := by omega
  have hpeq : p - 5 + 5 = p := by omega
  have hcov := all_covered ⟨p - 5, hi⟩ (by rw [hpeq]; exact isPrime_of_prime hp)
  rw [hpeq] at hcov
  rcases List.any_eq_true.mp hcov with ⟨⟨p0, q0, r⟩, hmem, hp0⟩
  have heqp : p0 = p := by simpa using hp0
  subst heqp
  have hok := List.all_eq_true.mp all_ok (p0, q0, r) hmem
  simp only [okEntry, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hplt, hno⟩, hrb⟩, hrle⟩, hlo⟩, hhi⟩
  have hqge : q0 ≤ q := by
    by_contra hlt
    have hqlt : q < q0 := by omega
    have hfalse := checkNoPrime_spec (p0 + 1) (q0 - p0 - 1) hno (q - p0 - 1) (by omega)
    have hqeq : p0 + 1 + (q - p0 - 1) = q := by omega
    rw [hqeq, isPrime_of_prime hq] at hfalse
    exact absurd hfalse (by decide)
  have hrp : r.Prime := prime_of_isPrime hrle hrb
  have h1 : (p0 ^ 3).sqrt < r := Nat.sqrt_lt'.mpr (by simpa [sq] using hlo)
  have h2 : r ≤ (p0 ^ 2 * q).sqrt :=
    Nat.le_sqrt.mpr (le_trans hhi (Nat.mul_le_mul_left _ hqge))
  exact primeCounting_lt_of_prime hrp h1 h2
