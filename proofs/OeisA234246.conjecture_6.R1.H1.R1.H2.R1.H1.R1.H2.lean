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
  (158, 69, 11, [(3, 1), (23, 1)]),
  (160, 141, 10, [(3, 1), (47, 1)]),
  (162, 25, 12, [(5, 2)]),
  (164, 15, 12, [(3, 1), (5, 1)]),
  (166, 159, 10, [(3, 1), (53, 1)]),
  (168, 155, 11, [(5, 1), (31, 1)]),
  (170, 33, 12, [(3, 1), (11, 1)]),
  (172, 99, 11, [(3, 2), (11, 1)]),
  (174, 171, 10, [(3, 2), (19, 1)]),
  (176, 165, 9, [(3, 1), (5, 1), (11, 1)]),
  (178, 117, 11, [(3, 2), (13, 1)]),
  (180, 119, 12, [(7, 1), (17, 1)]),
  (182, 141, 11, [(3, 1), (47, 1)]),
  (184, 81, 12, [(3, 4)]),
  (188, 159, 11, [(3, 1), (53, 1)]),
  (190, 153, 11, [(3, 2), (17, 1)]),
  (192, 189, 10, [(3, 3), (7, 1)]),
  (194, 177, 11, [(3, 1), (59, 1)]),
  (196, 165, 10, [(3, 1), (5, 1), (11, 1)]),
  (198, 185, 12, [(5, 1), (37, 1)]),
  (202, 129, 12, [(3, 1), (43, 1)]),
  (208, 69, 13, [(3, 1), (23, 1)]),
  (210, 187, 13, [(11, 1), (17, 1)]),
  (212, 159, 12, [(3, 1), (53, 1)]),
  (214, 105, 12, [(3, 1), (5, 1), (7, 1)]),
  (216, 145, 13, [(5, 1), (29, 1)]),
  (218, 165, 11, [(3, 1), (5, 1), (11, 1)]),
  (220, 147, 12, [(3, 1), (7, 2)]),
  (222, 121, 14, [(11, 2)]),
  (224, 33, 14, [(3, 1), (11, 1)]),
  (226, 123, 13, [(3, 1), (41, 1)]),
  (228, 205, 13, [(5, 1), (41, 1)]),
  (230, 213, 12, [(3, 1), (71, 1)]),
  (232, 195, 11, [(3, 1), (5, 1), (13, 1)]),
  (234, 95, 14, [(5, 1), (19, 1)]),
  (236, 69, 14, [(3, 1), (23, 1)]),
  (238, 225, 11, [(3, 2), (5, 2)]),
  (240, 161, 14, [(7, 1), (23, 1)]),
  (242, 3, 15, [(3, 1)]),
  (244, 231, 11, [(3, 1), (7, 1), (11, 1)]),
  (246, 203, 14, [(7, 1), (29, 1)]),
  (248, 217, 14, [(7, 1), (31, 1)]),
  (250, 99, 14, [(3, 2), (11, 1)]),
  (252, 185, 14, [(5, 1), (37, 1)]),
  (254, 123, 14, [(3, 1), (41, 1)]),
  (256, 195, 12, [(3, 1), (5, 1), (13, 1)]),
  (258, 215, 14, [(5, 1), (43, 1)]),
  (260, 255, 11, [(3, 1), (5, 1), (17, 1)]),
  (262, 225, 12, [(3, 2), (5, 2)]),
  (266, 159, 14, [(3, 1), (53, 1)]),
  (268, 231, 12, [(3, 1), (7, 1), (11, 1)]),
  (270, 161, 15, [(7, 1), (23, 1)]),
  (274, 267, 13, [(3, 1), (89, 1)]),
  (276, 203, 15, [(7, 1), (29, 1)]),
  (278, 217, 15, [(7, 1), (31, 1)]),
  (280, 201, 14, [(3, 1), (67, 1)]),
  (282, 279, 13, [(3, 2), (31, 1)]),
  (284, 255, 12, [(3, 1), (5, 1), (17, 1)]),
  (286, 273, 12, [(3, 1), (7, 1), (13, 1)]),
  (288, 245, 14, [(5, 1), (7, 2)]),
  (290, 141, 15, [(3, 1), (47, 1)]),
  (292, 189, 14, [(3, 3), (7, 1)]),
  (296, 165, 14, [(3, 1), (5, 1), (11, 1)]),
  (298, 285, 12, [(3, 1), (5, 1), (19, 1)]),
  (300, 297, 13, [(3, 3), (11, 1)]),
  (304, 261, 14, [(3, 2), (29, 1)]),
  (306, 253, 16, [(11, 1), (23, 1)])
]

private def covered : Bool :=
  (List.range 150).all fun i =>
    let n := 158 + i
    if n % 2 == 0 && !exclList.contains n then witnesses.any (fun r => r.1 == n) else true

private lemma all_ok : witnesses.all rowOk = true := by decide +kernel
private lemma cov_ok : covered = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi heven hne
  have hi : n - 158 ∈ List.range 150 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp cov_ok (n - 158) hi
  have hadd : 158 + (n - 158) = n := by omega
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
