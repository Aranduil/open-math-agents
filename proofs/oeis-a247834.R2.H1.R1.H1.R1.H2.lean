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
  [(151, 157, 1861), (157, 163, 1973), (163, 167, 2083), (167, 173, 2161), (173, 179, 2281),
   (179, 181, 2399), (181, 191, 2437), (191, 193, 2647), (193, 197, 2683), (197, 199, 2767),
   (199, 211, 2819), (211, 223, 3067), (223, 227, 3331), (227, 229, 3433), (229, 233, 3467),
   (233, 239, 3557), (239, 241, 3697), (241, 251, 3761), (251, 257, 3989), (257, 263, 4127),
   (263, 269, 4271), (269, 271, 4421), (271, 277, 4463), (277, 281, 4621), (281, 283, 4721),
   (283, 293, 4783), (293, 307, 5021)]

private def okEntry (e : ℕ × ℕ × ℕ) : Bool :=
  let (p, q0, r) := e
  decide (p < q0) && checkNoPrime (p + 1) (q0 - p - 1) &&
  isPrime r && decide (r ≤ 5625) && decide (p ^ 3 < r * r) && decide (r * r ≤ p ^ 2 * q0)

private lemma all_ok : tbl.all okEntry = true := by decide

private lemma all_covered :
    ∀ i : Fin 75, isPrime (2 * i.1 + 151) = true → tbl.any (fun e => e.1 == 2 * i.1 + 151) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a247834_R2_H1_R1_H1_R1.H2 := by
  intro p q hplo hple hp hq _ hpq _
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2eq <;> omega
  have hi : (p - 151) / 2 < 75 := by omega
  have hpeq : 2 * ((p - 151) / 2) + 151 = p := by omega
  have hcov := all_covered ⟨(p - 151) / 2, hi⟩ (by dsimp only; rw [hpeq]; exact isPrime_of_prime hp)
  dsimp only at hcov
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
