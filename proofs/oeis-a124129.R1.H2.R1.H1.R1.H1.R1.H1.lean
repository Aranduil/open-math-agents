import OMAReductions.R_oeis_a124129_R1_H2_R1_H1_R1_H1_R1

/-!
Proof of oeis-a124129.R1.H2.R1.H1.R1.H1.R1.H1: for every n <= 150 and consecutive
primes p, q with 32 <= p, p % 4 = 3, n^2 < p <= n^2 + n < q, we have
q - (n^2 + n) <= p - n^2.

For n <= 5, n^2 + n <= 30 < 32 is vacuous. For each 6 <= n <= 150 we exhibit the
largest prime p_n <= n^2 + n (and verify every integer in (p_n, n^2 + n] is composite),
forcing p = p_n. If p_n % 4 != 3 this contradicts p % 4 = 3; if p_n % 4 = 3 we exhibit
a prime q_n > n^2 + n satisfying q_n - (n^2 + n) <= p_n - n^2, and consecutivity forces
q <= q_n.
-/

namespace A124129H1Proof

private def noDivFrom (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > x then true
    else if x % d == 0 then false
    else noDivFrom x fuel (d + 2)

private def isPrimeFast (x : ℕ) : Bool :=
  if x < 2 then false
  else if x == 2 then true
  else if x % 2 == 0 then false
  else noDivFrom x 80 3

private lemma noDivFrom_true {x : ℕ} : ∀ (fuel d : ℕ),
    noDivFrom x fuel d = true →
    ∀ r : ℕ, d ≤ r → r < d + 2 * fuel → r % 2 = d % 2 → r * r ≤ x → ¬ r ∣ x
  | 0, d, _, r, hlo, hhi, _, _, _ => by omega
  | fuel + 1, d, h, r, hlo, hhi, hpar, hsq, hdvd => by
    unfold noDivFrom at h
    split_ifs at h with hgt hmod
    · have : d * d ≤ r * r := Nat.mul_le_mul hlo hlo
      omega
    · by_cases hrd : r = d
      · subst hrd
        have h0 : x % r = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        simp [h0] at hmod
      · exact noDivFrom_true fuel (d + 2) h r (by omega) (by omega) (by omega) hsq hdvd

private lemma prime_of_isPrimeFast {x : ℕ} (hx : x < 26569) (h : isPrimeFast x = true) :
    x.Prime := by
  unfold isPrimeFast at h
  split_ifs at h with hlt h2 heven
  · have : x = 2 := by simpa using h2
    subst this; exact Nat.prime_two
  · by_contra hnp
    have hr_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
    set r := x.minFac
    have hr_dvd : r ∣ x := Nat.minFac_dvd x
    have hr_sq : r * r ≤ x := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hr_ne2 : r ≠ 2 := by
      intro h2'
      have h2dvd : 2 ∣ x := h2' ▸ hr_dvd
      have : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
      simp [this] at heven
    have hr_odd : r % 2 = 1 := by
      rcases Nat.even_or_odd r with he | ho
      · obtain ⟨t, ht⟩ := he
        have h2r : 2 ∣ r := ⟨t, by omega⟩
        exact (hr_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr_pr).mp h2r).symm).elim
      · obtain ⟨t, ht⟩ := ho; omega
    have hr_ge3 : 3 ≤ r := by have := hr_pr.two_le; omega
    have hr_lt : r < 163 := by nlinarith
    exact noDivFrom_true 80 3 h r hr_ge3 (by omega) (by omega) hr_sq hr_dvd

private lemma noDivFrom_false {x : ℕ} : ∀ (fuel d : ℕ), 2 ≤ d →
    noDivFrom x fuel d = false → ∃ r : ℕ, 2 ≤ r ∧ r * r ≤ x ∧ r ∣ x
  | 0, _, _, h => by simp [noDivFrom] at h
  | fuel + 1, d, hd2, h => by
    unfold noDivFrom at h
    split_ifs at h with hgt hmod
    · have h0 : x % d = 0 := by simpa using hmod
      exact ⟨d, hd2, by omega, Nat.dvd_of_mod_eq_zero h0⟩
    · exact noDivFrom_false fuel (d + 2) (by omega) h

private lemma not_prime_of_isPrimeFast_false {x : ℕ} (h : isPrimeFast x = false) :
    ¬ x.Prime := by
  unfold isPrimeFast at h
  intro hp
  split_ifs at h with hlt h2 heven
  · have := hp.two_le; omega
  · have h0 : x % 2 = 0 := by simpa using heven
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
    have hx2 : x = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2x).symm
    simp [hx2] at h2
  · obtain ⟨r, hr2, hrsq, hrdvd⟩ := noDivFrom_false 80 3 (by decide) h
    have hr_lt : r < x := by nlinarith
    rcases hp.eq_one_or_self_of_dvd r hrdvd with h1 | hself <;> omega

private def allCompRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !isPrimeFast lo && allCompRange (lo + 1) len

private lemma not_prime_of_allCompRange : ∀ (lo len r : ℕ),
    allCompRange lo len = true → lo ≤ r → r < lo + len → ¬ r.Prime
  | _, 0, _, _, hlo, hhi => by omega
  | lo, len + 1, r, h, hlo, hhi => by
    simp only [allCompRange, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases heq : r = lo
    · subst heq
      exact not_prime_of_isPrimeFast_false h.1
    · exact not_prime_of_allCompRange (lo + 1) len r h.2 (by omega) (by omega)

private def checkRow (n pn qn : ℕ) : Bool :=
  let m := n * n + n
  isPrimeFast pn && decide (pn < 26569) &&
  decide (n * n < pn) && decide (pn ≤ m) &&
  allCompRange (pn + 1) (m - pn) &&
  (decide (pn % 4 ≠ 3) ||
    (isPrimeFast qn && decide (qn < 26569) && decide (m < qn) &&
      decide (qn - m ≤ pn - n * n)))

private lemma step_of_checkRow {n pn qn p q : ℕ}
    (hrow : checkRow n pn qn = true)
    (hp : p.Prime) (hp4 : p % 4 = 3)
    (hlo : n ^ 2 < p) (hhi : p ≤ n ^ 2 + n) (hqgt : n ^ 2 + n < q)
    (hconsec : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    q - (n ^ 2 + n) ≤ p - n ^ 2 := by
  dsimp only [checkRow] at hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨hpn_pr, hpn_lt⟩, hpn_lo⟩, hpn_hi⟩, hcomp⟩, htail⟩ := hrow
  have hsq : n ^ 2 = n * n := sq n
  have hpn_prime : pn.Prime := prime_of_isPrimeFast hpn_lt hpn_pr
  have hp_le_pn : p ≤ pn := by
    by_contra hgt
    have h1 : pn + 1 ≤ p := by omega
    have h2 : p < (pn + 1) + (n * n + n - pn) := by omega
    exact not_prime_of_allCompRange (pn + 1) (n * n + n - pn) p hcomp h1 h2 hp
  have hpn_le_p : pn ≤ p := by
    by_contra hlt
    exact hconsec pn (by omega) (by omega) hpn_prime
  have hpeq : p = pn := by omega
  rcases htail with hne3 | ⟨⟨⟨hqn_pr, hqn_lt⟩, hqn_gt⟩, hgap⟩
  · omega
  · have hqn_prime : qn.Prime := prime_of_isPrimeFast hqn_lt hqn_pr
    have hq_le_qn : q ≤ qn := by
      by_contra hgt
      exact hconsec qn (by omega) (by omega) hqn_prime
    omega

private def checkList : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (pn, qn) :: rest => checkRow n pn qn && checkList (n + 1) rest

private lemma step_of_checkList :
    ∀ (start : ℕ) (L : List (ℕ × ℕ)),
      checkList start L = true →
      ∀ n p q : ℕ, start ≤ n → n < start + L.length →
        p.Prime → p % 4 = 3 → n ^ 2 < p → p ≤ n ^ 2 + n → n ^ 2 + n < q →
        (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
        q - (n ^ 2 + n) ≤ p - n ^ 2
  | _, [], _, _, _, _, hlo, hhi, _, _, _, _, _, _ => by simp at hhi; omega
  | start, (pn, qn) :: rest, h, n, p, q, hlo, hhi, hp, hp4, h1, h2, h3, hc => by
    simp only [checkList, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq
      exact step_of_checkRow h.1 hp hp4 h1 h2 h3 hc
    · exact step_of_checkList (start + 1) rest h.2 n p q
        (by omega) (by simp at hhi; omega) hp hp4 h1 h2 h3 hc

private def chunk_0 : List (ℕ × ℕ) := [(41, 43), (53, 59), (71, 73), (89, 97), (109, 113), (131, 137), (151, 157), (181, 191), (199, 211), (239, 241), (271, 277), (293, 307), (337, 347), (379, 383), (419, 421)]
private lemma ok_0 : checkList 6 chunk_0 = true := by decide

private def chunk_1 : List (ℕ × ℕ) := [(461, 463), (503, 509), (547, 557), (599, 601), (647, 653), (701, 709), (751, 757), (811, 821), (863, 877), (929, 937), (991, 997), (1051, 1061), (1117, 1123), (1187, 1193), (1259, 1277)]
private lemma ok_1 : checkList 21 chunk_1 = true := by decide

private def chunk_2 : List (ℕ × ℕ) := [(1327, 1361), (1399, 1409), (1481, 1483), (1559, 1567), (1637, 1657), (1721, 1723), (1801, 1811), (1889, 1901), (1979, 1987), (2069, 2081), (2161, 2179), (2251, 2267), (2351, 2357), (2447, 2459), (2549, 2551)]
private lemma ok_2 : checkList 36 chunk_2 = true := by decide

private def chunk_3 : List (ℕ × ℕ) := [(2647, 2657), (2753, 2767), (2861, 2879), (2969, 2971), (3079, 3083), (3191, 3203), (3301, 3307), (3413, 3433), (3539, 3541), (3659, 3671), (3779, 3793), (3889, 3907), (4027, 4049), (4159, 4177), (4289, 4297)]
private lemma ok_3 : checkList 51 chunk_3 = true := by decide

private def chunk_4 : List (ℕ × ℕ) := [(4421, 4423), (4549, 4561), (4691, 4703), (4817, 4831), (4969, 4973), (5107, 5113), (5237, 5261), (5399, 5407), (5531, 5557), (5693, 5701), (5851, 5857), (5987, 6007), (6151, 6163), (6317, 6323), (6473, 6481)]
private lemma ok_4 : checkList 66 chunk_4 = true := by decide

private def chunk_5 : List (ℕ × ℕ) := [(6637, 6653), (6803, 6823), (6971, 6977), (7129, 7151), (7309, 7321), (7481, 7487), (7649, 7669), (7829, 7841), (8009, 8011), (8179, 8191), (8369, 8377), (8543, 8563), (8741, 8747), (8929, 8933), (9109, 9127)]
private lemma ok_5 : checkList 81 chunk_5 = true := by decide

private def chunk_6 : List (ℕ × ℕ) := [(9311, 9319), (9497, 9511), (9697, 9719), (9887, 9901), (10099, 10103), (10301, 10303), (10501, 10513), (10711, 10723), (10909, 10937), (11119, 11131), (11329, 11351), (11551, 11579), (11743, 11777), (11987, 12007), (12203, 12211)]
private lemma ok_6 : checkList 96 chunk_6 = true := by decide

private def chunk_7 : List (ℕ × ℕ) := [(12421, 12433), (12653, 12659), (12853, 12889), (13109, 13121), (13339, 13367), (13567, 13577), (13799, 13807), (14033, 14051), (14251, 14281), (14519, 14533), (14759, 14767), (14983, 15013), (15241, 15259), (15497, 15511), (15749, 15761)]
private lemma ok_7 : checkList 111 chunk_7 = true := by decide

private def chunk_8 : List (ℕ × ℕ) := [(16001, 16007), (16253, 16267), (16493, 16519), (16763, 16787), (17029, 17033), (17291, 17293), (17551, 17569), (17807, 17827), (18089, 18097), (18353, 18367), (18617, 18637), (18899, 18911), (19181, 19183), (19457, 19463), (19739, 19751)]
private lemma ok_8 : checkList 126 chunk_8 = true := by decide

private def chunk_9 : List (ℕ × ℕ) := [(20021, 20023), (20297, 20323), (20563, 20593), (20879, 20887), (21169, 21179), (21433, 21467), (21751, 21757), (22051, 22063), (22349, 22367), (22643, 22651)]
private lemma ok_9 : checkList 141 chunk_9 = true := by decide

end A124129H1Proof

theorem OMA.solution : OMA.R_oeis_a124129_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n p q hn150 hp32 hp hp4 _ hlo hhi hqgt hconsec
  by_cases hsmall : n ≤ 5
  · have : n ^ 2 + n ≤ 30 := by nlinarith
    omega
  have hdiv : (n - 6) / 15 < 10 := by omega
  match hidx : (n - 6) / 15 with
  | 0 => exact A124129H1Proof.step_of_checkList 6 A124129H1Proof.chunk_0 A124129H1Proof.ok_0 n p q (by omega) (by dsimp [A124129H1Proof.chunk_0]; omega) hp hp4 hlo hhi hqgt hconsec
  | 1 => exact A124129H1Proof.step_of_checkList 21 A124129H1Proof.chunk_1 A124129H1Proof.ok_1 n p q (by omega) (by dsimp [A124129H1Proof.chunk_1]; omega) hp hp4 hlo hhi hqgt hconsec
  | 2 => exact A124129H1Proof.step_of_checkList 36 A124129H1Proof.chunk_2 A124129H1Proof.ok_2 n p q (by omega) (by dsimp [A124129H1Proof.chunk_2]; omega) hp hp4 hlo hhi hqgt hconsec
  | 3 => exact A124129H1Proof.step_of_checkList 51 A124129H1Proof.chunk_3 A124129H1Proof.ok_3 n p q (by omega) (by dsimp [A124129H1Proof.chunk_3]; omega) hp hp4 hlo hhi hqgt hconsec
  | 4 => exact A124129H1Proof.step_of_checkList 66 A124129H1Proof.chunk_4 A124129H1Proof.ok_4 n p q (by omega) (by dsimp [A124129H1Proof.chunk_4]; omega) hp hp4 hlo hhi hqgt hconsec
  | 5 => exact A124129H1Proof.step_of_checkList 81 A124129H1Proof.chunk_5 A124129H1Proof.ok_5 n p q (by omega) (by dsimp [A124129H1Proof.chunk_5]; omega) hp hp4 hlo hhi hqgt hconsec
  | 6 => exact A124129H1Proof.step_of_checkList 96 A124129H1Proof.chunk_6 A124129H1Proof.ok_6 n p q (by omega) (by dsimp [A124129H1Proof.chunk_6]; omega) hp hp4 hlo hhi hqgt hconsec
  | 7 => exact A124129H1Proof.step_of_checkList 111 A124129H1Proof.chunk_7 A124129H1Proof.ok_7 n p q (by omega) (by dsimp [A124129H1Proof.chunk_7]; omega) hp hp4 hlo hhi hqgt hconsec
  | 8 => exact A124129H1Proof.step_of_checkList 126 A124129H1Proof.chunk_8 A124129H1Proof.ok_8 n p q (by omega) (by dsimp [A124129H1Proof.chunk_8]; omega) hp hp4 hlo hhi hqgt hconsec
  | 9 => exact A124129H1Proof.step_of_checkList 141 A124129H1Proof.chunk_9 A124129H1Proof.ok_9 n p q (by omega) (by dsimp [A124129H1Proof.chunk_9]; omega) hp hp4 hlo hhi hqgt hconsec
  | k + 10 => omega
