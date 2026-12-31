import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1

private def noDivAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivAux n fuel (d + 1)

private lemma noDivAux_no_dvd (n : ℕ) : ∀ fuel d, 1 ≤ d → noDivAux n fuel d = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n
  | 0, d, _, _, k, hdk, hklt, _ => by omega
  | fuel + 1, d, hd, hnd, k, hdk, hklt, hksq => by
    unfold noDivAux at hnd
    by_cases hgt : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hnd
      by_cases hdvd : (n % d == 0) = true
      · simp only [hdvd] at hnd; exact Bool.noConfusion hnd
      · simp only [hdvd, ↓reduceIte] at hnd
        by_cases hkeq : k = d
        · subst hkeq
          intro h; exact hdvd (by simp [Nat.mod_eq_zero_of_dvd h])
        · exact noDivAux_no_dvd n fuel (d + 1) (by omega) hnd k (by omega) (by omega) hksq

private lemma isPrimeBool_sound (n : ℕ) (h2 : 2 ≤ n) (hnd : noDivAux n n 2 = true) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmlt hdvd => ?_⟩
  by_cases hsq : m * m ≤ n
  · exact noDivAux_no_dvd n n 2 (by omega) hnd m hm2 (by omega) hsq hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra hlt; have : q ≤ 1 := by omega
      interval_cases q <;> omega
    have hqsq : q * q ≤ n := by
      have hqm : q ≤ m := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul (le_of_lt h) (le_of_lt h)
        nlinarith
      nlinarith
    exact noDivAux_no_dvd n n 2 (by omega) hnd q hq2 (by nlinarith) hqsq ⟨m, by linarith⟩

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

private def prodTot : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p - 1) * p ^ (e - 1) * prodTot rest

private def pfOk (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    (decide (prev < p) && decide (1 ≤ e) && noDivAux p p 2) && pfOk p rest

private lemma pfOk_mono {a b : ℕ} (hab : a ≤ b) : ∀ pf, pfOk b pf = true → pfOk a pf = true
  | [], _ => rfl
  | (p, e) :: rest, h => by
    simp only [pfOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨by omega, h.1.1.2⟩, h.1.2⟩, h.2⟩

private lemma coprime_of_pfOk {p : ℕ} (hp : p.Prime) : ∀ pf, pfOk p pf = true →
    Nat.Coprime p (prodPow pf)
  | [], _ => by simp [prodPow]
  | (q, f) :: rest, h => by
    simp only [pfOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpq : p < q := h.1.1.1
    have hq : q.Prime := isPrimeBool_sound q (by have := hp.two_le; omega) h.1.2
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    have hrest : Nat.Coprime p (prodPow rest) :=
      coprime_of_pfOk hp rest (pfOk_mono (by omega) rest h.2)
    simpa [prodPow] using (hcpq.pow_right f).mul_right hrest

private lemma totient_of_pfOk_ge1 : ∀ prev, 1 ≤ prev → ∀ pf, pfOk prev pf = true →
    Nat.totient (prodPow pf) = prodTot pf
  | _, _, [], _ => by simp [prodPow, prodTot]
  | prev, hprev, (p, e) :: rest, h => by
    simp only [pfOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : 1 ≤ e := h.1.1.2
    have hp2 : 2 ≤ p := by have := h.1.1.1; omega
    have hp : p.Prime := isPrimeBool_sound p hp2 h.1.2
    have hcop : Nat.Coprime (p ^ e) (prodPow rest) :=
      (coprime_of_pfOk hp rest h.2).pow_left e
    rw [prodPow, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega),
        totient_of_pfOk_ge1 p (by omega) rest h.2, prodTot, mul_comm (p ^ (e - 1)) (p - 1)]

private def rowOk (r : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let n := r.1; let v := r.2.1; let m := r.2.2.1; let pf := r.2.2.2
  decide (v % 2 = 1) && decide (v < n) && decide (2 ≤ n - v) &&
  decide (prodPow pf = v) && decide ((v - prodTot pf) + 1 + m * (m + 1) = n) &&
  noDivAux (n - v) (n - v) 2 && pfOk 1 pf

private def exclList : List ℕ :=
  ([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
    [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
     326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]

private def witnesses : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (8, 3, 2, [(3, 1)]),
  (14, 3, 3, [(3, 1)]),
  (16, 9, 3, [(3, 2)]),
  (20, 15, 3, [(3, 1), (5, 1)]),
  (22, 3, 4, [(3, 1)]),
  (28, 15, 4, [(3, 1), (5, 1)]),
  (30, 27, 4, [(3, 3)]),
  (32, 3, 5, [(3, 1)]),
  (36, 25, 5, [(5, 2)]),
  (38, 15, 5, [(3, 1), (5, 1)]),
  (40, 21, 5, [(3, 1), (7, 1)]),
  (42, 35, 5, [(5, 1), (7, 1)]),
  (44, 33, 5, [(3, 1), (11, 1)]),
  (46, 39, 5, [(3, 1), (13, 1)]),
  (48, 25, 6, [(5, 2)]),
  (52, 45, 5, [(3, 2), (5, 1)]),
  (54, 35, 6, [(5, 1), (7, 1)]),
  (56, 33, 6, [(3, 1), (11, 1)]),
  (58, 39, 6, [(3, 1), (13, 1)]),
  (62, 51, 6, [(3, 1), (17, 1)]),
  (64, 45, 6, [(3, 2), (5, 1)]),
  (70, 63, 6, [(3, 2), (7, 1)]),
  (72, 55, 7, [(5, 1), (11, 1)]),
  (74, 3, 8, [(3, 1)]),
  (76, 9, 8, [(3, 2)]),
  (78, 75, 6, [(3, 1), (5, 2)]),
  (80, 49, 8, [(7, 2)]),
  (82, 69, 7, [(3, 1), (23, 1)]),
  (84, 81, 7, [(3, 4)]),
  (86, 33, 8, [(3, 1), (11, 1)]),
  (90, 77, 8, [(7, 1), (11, 1)]),
  (92, 75, 7, [(3, 1), (5, 2)]),
  (94, 57, 8, [(3, 1), (19, 1)]),
  (96, 25, 9, [(5, 2)]),
  (98, 69, 8, [(3, 1), (23, 1)]),
  (100, 63, 8, [(3, 2), (7, 1)]),
  (102, 35, 9, [(5, 1), (7, 1)]),
  (104, 87, 8, [(3, 1), (29, 1)]),
  (106, 93, 8, [(3, 1), (31, 1)]),
  (108, 65, 9, [(5, 1), (13, 1)]),
  (110, 51, 9, [(3, 1), (17, 1)]),
  (112, 99, 8, [(3, 2), (11, 1)]),
  (114, 95, 9, [(5, 1), (19, 1)]),
  (116, 69, 9, [(3, 1), (23, 1)]),
  (118, 81, 9, [(3, 4)]),
  (124, 93, 9, [(3, 1), (31, 1)]),
  (126, 55, 10, [(5, 1), (11, 1)]),
  (130, 99, 9, [(3, 2), (11, 1)]),
  (132, 85, 10, [(5, 1), (17, 1)]),
  (134, 123, 9, [(3, 1), (41, 1)]),
  (136, 117, 9, [(3, 2), (13, 1)]),
  (138, 115, 10, [(5, 1), (23, 1)]),
  (144, 35, 11, [(5, 1), (7, 1)]),
  (146, 75, 10, [(3, 1), (5, 2)]),
  (148, 105, 9, [(3, 1), (5, 1), (7, 1)]),
  (150, 77, 11, [(7, 1), (11, 1)]),
  (152, 51, 11, [(3, 1), (17, 1)]),
  (154, 135, 9, [(3, 3), (5, 1)]),
  (156, 95, 11, [(5, 1), (19, 1)])
]

private def covered : Bool :=
  (List.range 150).all fun i =>
    let n := 8 + i
    if n % 2 == 0 && !exclList.contains n then witnesses.any (fun r => r.1 == n) else true

private lemma all_ok : witnesses.all rowOk = true := by decide +kernel
private lemma cov_ok : covered = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi heven hne
  have hi : n - 8 ∈ List.range 150 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp cov_ok (n - 8) hi
  have hadd : 8 + (n - 8) = n := by omega
  have hmod2 : n % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  have hnc : exclList.contains n = false := by
    cases hc : exclList.contains n with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hne
  simp only [hadd, hmod2, beq_self_eq_true, hnc, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.any_eq_true] at hcov
  obtain ⟨r, hrmem, hrn⟩ := hcov
  have hreq : r.1 = n := eq_of_beq hrn
  have hok := List.all_eq_true.mp all_ok r hrmem
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hodd, hlt⟩, hdiff2⟩, hpfv⟩, heq⟩, hnd⟩, hpf⟩
  have htot : r.2.1.totient = prodTot r.2.2.2 := by
    rw [← hpfv]; exact totient_of_pfOk_ge1 1 le_rfl r.2.2.2 hpf
  refine ⟨r.2.1, r.2.2.1, ?_, by rw [← hreq]; exact hlt, ?_, ?_⟩
  · exact Nat.odd_iff.mpr hodd
  · rw [← hreq]; exact isPrimeBool_sound (r.1 - r.2.1) hdiff2 hnd
  · rw [htot, ← hreq]; exact heq
