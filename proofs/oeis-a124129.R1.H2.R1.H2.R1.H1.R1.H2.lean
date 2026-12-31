import OMAReductions.R_oeis_a124129_R1_H2_R1_H2_R1_H1_R1

namespace OMA.P_a124129_H2H1H2

private def noOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (n % d != 0) && noOddDiv n (d + 2) k

private lemma noOddDiv_sound (n d k : ℕ) (h : noOddDiv n d k = true) :
    ∀ j < k, ¬ (d + 2 * j ∣ n) := by
  induction k generalizing d with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [noOddDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro j hj
    cases j with
    | zero =>
      simpa [Nat.dvd_iff_mod_eq_zero] using h.1
    | succ j =>
      have h1 := ih (d + 2) h.2 j (by omega)
      have heq : d + 2 * (j + 1) = d + 2 + 2 * j := by omega
      rwa [heq]

private lemma prime_of_noOddDiv (n k : ℕ) (hn : 3 ≤ n) (hodd : n % 2 ≠ 0)
    (hdiv : noOddDiv n 3 k = true) (hbound : n < (3 + 2 * k) ^ 2) : n.Prime := by
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    exact hodd (Nat.mod_eq_zero_of_dvd hdvd)
  have h3 : 3 ≤ n.minFac := by
    have := hmp.two_le
    omega
  have hmod2 : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hne2
    · exact h1
  have hlt : n.minFac < 3 + 2 * k := by
    by_contra hge
    push_neg at hge
    have : (3 + 2 * k) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  let j := (n.minFac - 3) / 2
  have hj : j < k := by omega
  have heq : 3 + 2 * j = n.minFac := by omega
  exact noOddDiv_sound n 3 k hdiv j hj (heq ▸ hdvd)

private def checkPrime (n k : ℕ) : Bool :=
  decide (3 ≤ n) && (n % 2 != 0) && noOddDiv n 3 k && decide (n < (3 + 2 * k) ^ 2)

private lemma prime_of_checkPrime (n k : ℕ) (h : checkPrime n k = true) : n.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact prime_of_noOddDiv n k h.1.1.1 h.1.1.2 h.1.2 h.2

private def checkEntry (n p0 q0 : ℕ) : Bool :=
  let k := n / 2 + 3
  let mid := (n + 1) * (n + 1)
  decide (p0 ≤ mid) &&
  decide (mid < q0) &&
  decide (q0 - mid < p0 - (n * n + n)) &&
  checkPrime p0 k &&
  checkPrime q0 k

private def checkAll : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p0, q0) :: rest => checkEntry n p0 q0 && checkAll (n + 1) rest

private lemma checkAll_spec (start : ℕ) (L : List (ℕ × ℕ)) (h : checkAll start L = true) :
    ∀ n, start ≤ n → n < start + L.length →
      ∃ p0 q0, p0.Prime ∧ q0.Prime ∧ p0 ≤ (n + 1) ^ 2 ∧ (n + 1) ^ 2 < q0 ∧
        q0 - (n + 1) ^ 2 < p0 - (n ^ 2 + n) := by
  induction L generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons pq rest ih =>
    rcases pq with ⟨p0, q0⟩
    simp only [checkAll, Bool.and_eq_true] at h
    intro n h1 h2
    by_cases heq : n = start
    · subst heq
      have he := h.1
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at he
      refine ⟨p0, q0, prime_of_checkPrime _ _ he.1.2, prime_of_checkPrime _ _ he.2, ?_, ?_, ?_⟩
      · simpa [sq] using he.1.1.1.1
      · simpa [sq] using he.1.1.1.2
      · simpa [sq] using he.1.1.2
    · apply ih (start + 1) h.2 n (by omega)
      simp only [List.length_cons] at h2
      omega

private def table : List (ℕ × ℕ) := [
  (23099, 23117), (23399, 23417), (23689, 23719), (24023, 24029), (24329, 24337),
  (24631, 24659), (24953, 24967), (25261, 25301), (25589, 25601), (25919, 25931),
  (26237, 26249), (26561, 26573), (26893, 26903), (27211, 27239), (27551, 27581),
  (27883, 27893), (28219, 28229), (28559, 28571), (28879, 28901), (29231, 29243),
  (29581, 29587), (29927, 29947), (30271, 30293), (30593, 30631), (30971, 30977),
  (31327, 31333), (31667, 31687), (32029, 32051), (32381, 32401), (32749, 32771),
  (33119, 33149), (33487, 33493), (33851, 33857), (34217, 34231), (34591, 34603),
  (34963, 34981), (35339, 35353), (35677, 35729), (36097, 36107), (36479, 36493),
  (36857, 36871), (37243, 37253), (37633, 37643), (38011, 38039), (38393, 38431),
  (38803, 38821), (39199, 39209), (39581, 39607), (39989, 40009), (40387, 40423),
  (40801, 40813), (41203, 41213), (41611, 41617), (42023, 42043), (42433, 42437),
  (42841, 42853), (43261, 43271), (43669, 43691), (44089, 44101), (44519, 44531),
  (44939, 44953), (45361, 45377), (45779, 45817), (46219, 46229), (46649, 46663),
  (47087, 47093), (47521, 47527), (47951, 47963), (48397, 48407), (48823, 48847),
  (49279, 49297), (49727, 49739), (50159, 50177), (50599, 50627), (51071, 51109),
  (51521, 51539), (51977, 51991), (52433, 52453), (52889, 52901), (53359, 53377),
  (53819, 53831), (54287, 54293), (54751, 54767), (55219, 55229), (55691, 55697),
  (56167, 56171), (56633, 56659), (57119, 57131), (57593, 57601), (58073, 58099),
  (58549, 58567), (59029, 59051), (59513, 59539), (60017, 60029), (60509, 60521),
  (61007, 61027), (61493, 61507), (61991, 62003), (62497, 62501), (62989, 63029),
  (63499, 63521), (64007, 64013), (64513, 64553), (65011, 65027), (65521, 65537),
  (66047, 66067), (66553, 66569), (67079, 67103), (67589, 67601), (68113, 68141),
  (68639, 68659), (69163, 69191), (69691, 69697), (70223, 70229), (70753, 70769),
  (71287, 71293), (71821, 71837), (72353, 72367), (72893, 72901), (73433, 73453),
  (73973, 73999), (74527, 74531), (75041, 75079), (75619, 75629), (76163, 76207),
  (76717, 76733), (77279, 77291), (77839, 77849), (78367, 78401), (78941, 78977),
  (79493, 79531), (80077, 80107), (80651, 80657), (81223, 81233), (81773, 81799),
  (82361, 82373), (82939, 82963), (83497, 83537), (84089, 84121), (84673, 84691),
  (85259, 85297), (85847, 85853), (86423, 86441), (87013, 87037), (87613, 87623),
  (88177, 88211), (88801, 88807), (89399, 89413), (89989, 90001), (90599, 90617)
]

private lemma table_ok : checkAll 151 table = true := by decide +kernel

end OMA.P_a124129_H2H1H2

theorem OMA.solution : OMA.R_oeis_a124129_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n p q hlo hhi _ _ _ _ _ hp_le hq_gt hconsec
  have hlen : OMA.P_a124129_H2H1H2.table.length = 150 := rfl
  obtain ⟨p0, q0, hp0, hq0, hp0_le, hq0_gt, hineq⟩ :=
    OMA.P_a124129_H2H1H2.checkAll_spec 151 OMA.P_a124129_H2H1H2.table
      OMA.P_a124129_H2H1H2.table_ok n (by omega) (by omega)
  have hp0_le_p : p0 ≤ p := by
    by_contra hlt
    push_neg at hlt
    exact hconsec p0 hlt (lt_of_le_of_lt hp0_le hq_gt) hp0
  have hq_le_q0 : q ≤ q0 := by
    by_contra hlt
    push_neg at hlt
    exact hconsec q0 (lt_of_le_of_lt hp_le hq0_gt) hlt hq0
  omega
