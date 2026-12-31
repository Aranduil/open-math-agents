import OMAReductions.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a034878

private def isPrimeLe1201 (x : ℕ) : Bool :=
  decide (2 ≤ x) && decide (x ≤ 1201) &&
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all (fun d => decide (x = d) || decide (x % d ≠ 0))

private lemma prime_mem_le34 {d : ℕ} (hd : d.Prime) (hle : d ≤ 34) :
    d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
  have : d < 35 := by omega
  interval_cases d <;> first | decide | (exfalso; exact absurd hd (by decide))

private lemma isPrimeLe1201_sound {x : ℕ} (h : isPrimeLe1201 x = true) : x.Prime := by
  simp only [isPrimeLe1201, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨hx2, hxle⟩, hall⟩
  have hx1 : x ≠ 1 := by omega
  have hmp : x.minFac.Prime := Nat.minFac_prime hx1
  by_contra hnp
  have hsq : x.minFac * x.minFac ≤ x := by
    have hlt : x.minFac < x :=
      lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hmp))
    have hdvd : x.minFac ∣ x := Nat.minFac_dvd x
    have hmul : x.minFac * (x / x.minFac) = x := Nat.mul_div_cancel' hdvd
    have hq_gt : 1 < x / x.minFac := by nlinarith [hmp.pos]
    have hle : x.minFac ≤ x / x.minFac :=
      Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hdvd)
    nlinarith
  have hd_le : x.minFac ≤ 34 := by nlinarith
  have hd_mem := prime_mem_le34 hmp hd_le
  rcases hall x.minFac hd_mem with heq | hmod
  · exact hnp (heq ▸ hmp)
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

private def goodPair (a b : ℕ) : Bool :=
  decide (a < b) &&
  (decide (b ≤ (a / 17 + 1) * 17) ||
   decide (b ≤ (a / 19 + 1) * 19) ||
   decide (b ≤ (a / 23 + 1) * 23) ||
   (decide (b ≤ (a / 11 + 2) * 11) && decide (((a / 11 + 1) * 11) % 121 ≠ 0)) ||
   (decide (a = 887) && decide (b = 907)) ||
   (decide (a = 1129) && decide (b = 1151)))

private def checkPrimes : List ℕ → ℕ → Bool
  | [], _ => false
  | [a], e => decide (a = e) && isPrimeLe1201 a
  | a :: b :: rest, e => isPrimeLe1201 a && goodPair a b && checkPrimes (b :: rest) e

private lemma checkPrimes_head_prime {x : ℕ} {xs : List ℕ} {e : ℕ}
    (h : checkPrimes (x :: xs) e = true) : x.Prime := by
  cases xs with
  | nil =>
      simp only [checkPrimes, Bool.and_eq_true] at h
      exact isPrimeLe1201_sound h.2
  | cons y ys =>
      simp only [checkPrimes, Bool.and_eq_true] at h
      exact isPrimeLe1201_sound h.1.1

private lemma checkPrimes_sound :
    ∀ (l : List ℕ) (e : ℕ), checkPrimes l e = true →
      ∀ a₀ rest, l = a₀ :: rest →
      ∀ k d : ℕ, a₀ < k → k < e → 1 ≤ d → d ≤ k →
        (∀ q, k - d < q → q ≤ k → ¬ q.Prime) →
        ∃ a b : ℕ, a ≤ k - d ∧ k < b ∧ goodPair a b = true
  | [], _, h, _, _, _, _, _, _, _, _, _, _ => by simp [checkPrimes] at h
  | [a], e, h, a₀, rest, heq, k, _, hlt1, hlt2, _, _, _ => by
      simp only [checkPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
      cases heq
      omega
  | a :: b :: rest, e, h, a₀, _, heq, k, d, hlt1, hlt2, hd1, hdk, hno => by
      simp only [checkPrimes, Bool.and_eq_true] at h
      rcases h with ⟨⟨ha_p, hgood⟩, hrest⟩
      cases heq
      have ha_prime : a.Prime := isPrimeLe1201_sound ha_p
      have ha_le : a ≤ k - d := by
        by_contra hgt
        exact hno a (by omega) (by omega) ha_prime
      by_cases hkb : k < b
      · exact ⟨a, b, ha_le, hkb, hgood⟩
      · have hb_prime : b.Prime := checkPrimes_head_prime hrest
        have hbk : b < k := by
          by_contra hge
          have hbe : b = k := by omega
          exact hno b (by omega) (by omega) hb_prime
        exact checkPrimes_sound (b :: rest) e hrest b rest rfl k d hbk hlt2 hd1 hdk hno

private def primes1 : List ℕ :=
  [599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677,
   683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883]

private def primes2 : List ℕ :=
  [883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
   997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
   1171, 1181, 1187, 1193, 1201]

private lemma primes1_ok : checkPrimes primes1 883 = true := by decide
private lemma primes2_ok : checkPrimes primes2 1201 = true := by decide

private lemma prime_factorial_dvd_of_isJordanPolya {m p : ℕ}
    (hm : IsJordanPolya m) (hp : p.Prime) (hdvd : p ∣ m) : p.factorial ∣ m := by
  rcases hm with ⟨l, rfl⟩
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by have := hp.two_le; omega)
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons] at hdvd ⊢
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have hle : p ≤ x := hp.dvd_factorial.mp h1
        exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hle) _
      · exact dvd_mul_of_dvd_right (ih h2) _

private lemma exists_mem_dvd_of_dvd_descFactorial {k d q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ k.descFactorial d) : ∃ i < d, q ∣ k - i := by
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff (fun i => k - i)).mp hdvd
  exact ⟨i, Finset.mem_range.mp hi, hqi⟩

private lemma not_sq_dvd_descFactorial {k d q a b : ℕ} (hq : q.Prime)
    (ha : a ≤ k - d) (hb : k < b) (hdk : d ≤ k)
    (hb_le : b ≤ (a / q + 2) * q) (hnsq : ((a / q + 1) * q) % (q * q) ≠ 0) :
    ¬ (q * q ∣ k.descFactorial d) := by
  intro hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  let c : ℕ := (a / q + 1) * q
  have huniq : ∀ i ∈ Finset.range d, q ∣ k - i → k - i = c := by
    intro i hi hqi
    have hi_lt : i < d := Finset.mem_range.mp hi
    rcases hqi with ⟨t, ht⟩
    have hq_pos : 0 < q := hq.pos
    have h1 : a < q * t := by omega
    have h2 : q * t < b := by omega
    have ht1 : a / q + 1 ≤ t := by
      by_contra hlt
      have hle : t ≤ a / q := by omega
      have hmul : q * t ≤ q * (a / q) := Nat.mul_le_mul_left q hle
      have hdiv := Nat.div_add_mod a q
      omega
    have ht2 : t < a / q + 2 := by nlinarith
    have hteq : t = a / q + 1 := by omega
    rw [ht, hteq]
    dsimp only [c]
    ring
  by_cases hex : ∃ i ∈ Finset.range d, q ∣ k - i
  · rcases hex with ⟨i₀, hi₀, hqi₀⟩
    have hprod : (k - i₀) * ∏ i ∈ (Finset.range d).erase i₀, (k - i) =
        ∏ i ∈ Finset.range d, (k - i) :=
      Finset.mul_prod_erase (Finset.range d) (fun i => k - i) hi₀
    rw [← hprod] at hdvd
    have hndvd_rest : ¬ q ∣ ∏ i ∈ (Finset.range d).erase i₀, (k - i) := by
      intro hr
      obtain ⟨j, hj, hqj⟩ := (hq.prime.dvd_finsetProd_iff (fun i => k - i)).mp hr
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hj_lt : j < d := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have hi₀_lt : i₀ < d := Finset.mem_range.mp hi₀
      have h1 : k - j = c := huniq j (Finset.mem_erase.mp hj).2 hqj
      have h2 : k - i₀ = c := huniq i₀ hi₀ hqi₀
      omega
    have hcop : Nat.Coprime (q * q) (∏ i ∈ (Finset.range d).erase i₀, (k - i)) := by
      have hc1 : Nat.Coprime q (∏ i ∈ (Finset.range d).erase i₀, (k - i)) :=
        hq.coprime_iff_not_dvd.mpr hndvd_rest
      exact hc1.mul_left hc1
    have hsq_i₀ : q * q ∣ k - i₀ := hcop.dvd_of_dvd_mul_right hdvd
    rw [huniq i₀ hi₀ hqi₀] at hsq_i₀
    exact hnsq (Nat.mod_eq_zero_of_dvd hsq_i₀)
  · have hq_dvd : q ∣ ∏ i ∈ Finset.range d, (k - i) := dvd_trans (dvd_mul_right q q) hdvd
    obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff (fun i => k - i)).mp hq_dvd
    exact hex ⟨i, hi, hqi⟩

private lemma sq_dvd_factorial (q n : ℕ) (hq : 0 < q) (h2q : 2 * q ≤ n) :
    q * q ∣ Nat.factorial n := by
  have h1 : q ∣ Nat.factorial (2 * q - 1) := Nat.dvd_factorial hq (by omega)
  have h2 : q * q ∣ Nat.factorial (2 * q) := by
    have heq : 2 * q = (2 * q - 1) + 1 := by omega
    rw [heq, Nat.factorial_succ]
    exact mul_dvd_mul ⟨2, by omega⟩ h1
  exact dvd_trans h2 (Nat.factorial_dvd_factorial h2q)

theorem OMA.solution : OMA.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k d hlo hhi _ hd3 h2d hno ⟨p, hp, hpdvd, hp19⟩ hjp
  exfalso
  have hdk : d ≤ k := by omega
  have hp23 : 23 ≤ p := by
    by_contra hlt
    have hcases : p = 20 ∨ p = 21 ∨ p = 22 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by decide)
  have h23fac : Nat.factorial 23 ∣ k.descFactorial d :=
    dvd_trans (Nat.factorial_dvd_factorial hp23) (prime_factorial_dvd_of_isJordanPolya hjp hp hpdvd)
  have hd17 : 17 ∣ k.descFactorial d :=
    dvd_trans (show 17 ∣ Nat.factorial 23 from Nat.dvd_factorial (by decide) (by decide)) h23fac
  have hd19 : 19 ∣ k.descFactorial d :=
    dvd_trans (show 19 ∣ Nat.factorial 23 from Nat.dvd_factorial (by decide) (by decide)) h23fac
  have hd23 : 23 ∣ k.descFactorial d :=
    dvd_trans (show 23 ∣ Nat.factorial 23 from Nat.dvd_factorial (by decide) (by decide)) h23fac
  have hd121 : 11 * 11 ∣ k.descFactorial d :=
    dvd_trans (sq_dvd_factorial 11 23 (by decide) (by decide)) h23fac
  clear h23fac hp23 hp hpdvd hp19
  have h11p : Nat.Prime 11 := isPrimeLe1201_sound (by decide : isPrimeLe1201 11 = true)
  have h17p : Nat.Prime 17 := isPrimeLe1201_sound (by decide : isPrimeLe1201 17 = true)
  have h19p : Nat.Prime 19 := isPrimeLe1201_sound (by decide : isPrimeLe1201 19 = true)
  have h23p : Nat.Prime 23 := isPrimeLe1201_sound (by decide : isPrimeLe1201 23 = true)
  have h47p : Nat.Prime 47 := isPrimeLe1201_sound (by decide : isPrimeLe1201 47 = true)
  have h59p : Nat.Prime 59 := isPrimeLe1201_sound (by decide : isPrimeLe1201 59 = true)
  have h67p : Nat.Prime 67 := isPrimeLe1201_sound (by decide : isPrimeLe1201 67 = true)
  have h883p : Nat.Prime 883 := isPrimeLe1201_sound (by decide : isPrimeLe1201 883 = true)
  have hab : ∃ a b : ℕ, a ≤ k - d ∧ k < b ∧ goodPair a b = true := by
    by_cases hk883 : k < 883
    · exact checkPrimes_sound primes1 883 primes1_ok 599 _ rfl k d (by omega) hk883
        (by omega) (by omega) hno
    · have hk_ne : k ≠ 883 := by
        intro h
        subst h
        exact hno 883 (by omega) (by omega) h883p
      exact checkPrimes_sound primes2 1201 primes2_ok 883 _ rfl k d (by omega) (by omega)
        (by omega) (by omega) hno
  rcases hab with ⟨a, b, ha, hb, hgood⟩
  simp only [goodPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hgood
  rcases hgood with ⟨_, hcases⟩
  rcases hcases with (((((h17 | h19) | h23) | ⟨h11b, h11n⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · obtain ⟨i, hi, hqi⟩ := exists_mem_dvd_of_dvd_descFactorial h17p hd17
    have h17m : (k - i) % 17 = 0 := Nat.mod_eq_zero_of_dvd hqi
    clear * - h17 ha hb hi hdk h17m
    omega
  · obtain ⟨i, hi, hqi⟩ := exists_mem_dvd_of_dvd_descFactorial h19p hd19
    have h19m : (k - i) % 19 = 0 := Nat.mod_eq_zero_of_dvd hqi
    clear * - h19 ha hb hi hdk h19m
    omega
  · obtain ⟨i, hi, hqi⟩ := exists_mem_dvd_of_dvd_descFactorial h23p hd23
    have h23m : (k - i) % 23 = 0 := Nat.mod_eq_zero_of_dvd hqi
    clear * - h23 ha hb hi hdk h23m
    omega
  · exact not_sq_dvd_descFactorial h11p ha hb hdk h11b h11n hd121
  · obtain ⟨i, hi, hqi⟩ := exists_mem_dvd_of_dvd_descFactorial h19p hd19
    have h19m : (k - i) % 19 = 0 := Nat.mod_eq_zero_of_dvd hqi
    have h893 : k - i = 893 := by clear * - ha hb hi hdk h19m; omega
    have h47dvd : 47 ∣ k.descFactorial d := by
      rw [Nat.descFactorial_eq_prod_range]
      have hmem : i ∈ Finset.range d := Finset.mem_range.mpr hi
      exact dvd_trans ⟨19, by rw [h893]; rfl⟩ (Finset.dvd_prod_of_mem (fun j => k - j) hmem)
    have h361 : 19 * 19 ∣ k.descFactorial d :=
      dvd_trans (sq_dvd_factorial 19 47 (by decide) (by decide))
        (prime_factorial_dvd_of_isJordanPolya hjp h47p h47dvd)
    exact not_sq_dvd_descFactorial h19p ha hb hdk
      (by decide : 907 ≤ (887 / 19 + 2) * 19)
      (by decide : ((887 / 19 + 1) * 19) % (19 * 19) ≠ 0) h361
  · obtain ⟨i, hi, hqi⟩ := exists_mem_dvd_of_dvd_descFactorial h17p hd17
    have h17m : (k - i) % 17 = 0 := Nat.mod_eq_zero_of_dvd hqi
    have h1139 : k - i = 1139 := by clear * - ha hb hi hdk h17m; omega
    have h67dvd : 67 ∣ k.descFactorial d := by
      rw [Nat.descFactorial_eq_prod_range]
      have hmem : i ∈ Finset.range d := Finset.mem_range.mpr hi
      exact dvd_trans ⟨17, by rw [h1139]; rfl⟩ (Finset.dvd_prod_of_mem (fun j => k - j) hmem)
    have h59dvd : 59 ∣ k.descFactorial d :=
      dvd_trans (show 59 ∣ Nat.factorial 67 from Nat.dvd_factorial (by decide) (by decide))
        (prime_factorial_dvd_of_isJordanPolya hjp h67p h67dvd)
    obtain ⟨j, hj, h59j⟩ := exists_mem_dvd_of_dvd_descFactorial h59p h59dvd
    have h59m : (k - j) % 59 = 0 := Nat.mod_eq_zero_of_dvd h59j
    clear * - ha hb hj hdk h59m
    omega
