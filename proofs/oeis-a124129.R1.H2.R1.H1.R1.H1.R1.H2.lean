import OMAReductions.R_oeis_a124129_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_a124129_H1H1H2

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
  decide (p0 ≤ n * n + n) &&
  decide (n * n + n < q0) &&
  decide (q0 - (n * n + n) ≤ p0 - n * n) &&
  checkPrime p0 k &&
  checkPrime q0 k

private def checkAll : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p0, q0) :: rest => checkEntry n p0 q0 && checkAll (n + 1) rest

private lemma checkAll_spec (start : ℕ) (L : List (ℕ × ℕ)) (h : checkAll start L = true) :
    ∀ n, start ≤ n → n < start + L.length →
      ∃ p0 q0, p0.Prime ∧ q0.Prime ∧ p0 ≤ n ^ 2 + n ∧ n ^ 2 + n < q0 ∧
        q0 - (n ^ 2 + n) ≤ p0 - n ^ 2 := by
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
  (22943, 22961), (23251, 23269), (23561, 23563), (23869, 23873), (24179, 24181),
  (24481, 24499), (24799, 24809), (25121, 25127), (25439, 25447), (25759, 25763),
  (26053, 26083), (26399, 26407), (26731, 26737), (27059, 27061), (27367, 27397),
  (27701, 27733), (28051, 28057), (28387, 28393), (28729, 28751), (29063, 29077),
  (29411, 29423), (29753, 29759), (30097, 30103), (30449, 30467), (30781, 30803),
  (31151, 31153), (31489, 31511), (31859, 31873), (32213, 32233), (32579, 32587),
  (32941, 32957), (33301, 33311), (33647, 33679), (34039, 34057), (34403, 34421),
  (34781, 34807), (35153, 35159), (35531, 35533), (35899, 35911), (36277, 36293),
  (36671, 36677), (37049, 37057), (37441, 37447), (37813, 37831), (38219, 38231),
  (38611, 38629), (38993, 39019), (39397, 39409), (39799, 39821), (40193, 40213),
  (40597, 40609), (40993, 41011), (41411, 41413), (41813, 41843), (42227, 42239),
  (42641, 42643), (43051, 43063), (43457, 43481), (43889, 43891), (44293, 44351),
  (44729, 44741), (45139, 45161), (45569, 45587), (45989, 46021), (46439, 46441),
  (46867, 46877), (47303, 47309), (47741, 47743), (48179, 48187), (48619, 48623),
  (49057, 49069), (49499, 49523), (49943, 49957), (50387, 50411), (50849, 50857),
  (51287, 51307), (51749, 51767), (52201, 52223), (52667, 52673), (53129, 53147),
  (53591, 53593), (54049, 54059), (54521, 54539), (54983, 55001), (55457, 55469),
  (55931, 55933), (56401, 56417), (56873, 56891), (57349, 57367), (57839, 57847),
  (58321, 58337), (58789, 58831), (59281, 59333), (59779, 59791), (60259, 60271),
  (60761, 60763), (61253, 61261), (61751, 61757), (62233, 62273), (62743, 62753),
  (63247, 63277), (63743, 63761), (64237, 64271), (64763, 64781), (65269, 65287),
  (65789, 65809), (66301, 66337), (66821, 66841), (67339, 67343), (67853, 67867),
  (68371, 68389), (68903, 68909), (69431, 69439), (69959, 69991), (70489, 70501),
  (71011, 71023), (71551, 71563), (72091, 72101), (72623, 72643), (73141, 73181),
  (73709, 73721), (74231, 74257), (74797, 74821), (75347, 75353), (75883, 75913),
  (76441, 76463), (77003, 77017), (77557, 77563), (78101, 78121), (78653, 78691),
  (79241, 79259), (79801, 79811), (80369, 80387), (80933, 80953), (81509, 81517),
  (82073, 82129), (82651, 82657), (83231, 83233), (83791, 83813), (84389, 84391),
  (84967, 84977), (85549, 85571), (86137, 86143), (86729, 86743), (87317, 87323),
  (87911, 87917), (88499, 88513), (89101, 89107), (89689, 89753), (90289, 90313)
]

private lemma table_ok : checkAll 151 table = true := by decide +kernel

end OMA.P_a124129_H1H1H2

theorem OMA.solution : OMA.R_oeis_a124129_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n p q hlo hhi _ _ _ _ _ hp_le hq_gt hconsec
  have hlen : OMA.P_a124129_H1H1H2.table.length = 150 := rfl
  obtain ⟨p0, q0, hp0, hq0, hp0_le, hq0_gt, hineq⟩ :=
    OMA.P_a124129_H1H1H2.checkAll_spec 151 OMA.P_a124129_H1H1H2.table
      OMA.P_a124129_H1H1H2.table_ok n (by omega) (by omega)
  have hp0_le_p : p0 ≤ p := by
    by_contra hlt
    push_neg at hlt
    exact hconsec p0 hlt (lt_of_le_of_lt hp0_le hq_gt) hp0
  have hq_le_q0 : q ≤ q0 := by
    by_contra hlt
    push_neg at hlt
    exact hconsec q0 (lt_of_le_of_lt hp_le hq0_gt) hlt hq0
  omega
