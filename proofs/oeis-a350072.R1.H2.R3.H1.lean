import OMAReductions.R_oeis_a350072_R1_H2_R3

-- Step oeis-a350072.R1.H2.R3.H1
-- Credit: @BAIPIAOKER (prime predecessor certificate and proof)
-- Uses: @yuka30240's next_value and successor_injective in oeis-a350072.R1.
-- Source: https://oeis.org/A350072

/-!
# Excluding small primes in a closed set

For a prime divisor r of p²+p+1, membership of p forces membership
of the prime immediately before r.  A row (p,r,u) with u positive
uses that implication and a later row ruling out u.  Terminal rows
(p,r,0) violate one of the two residue conditions at p.

Only the starting primes are bounded.  Intermediate primes may be
larger, and the proof places no upper bound on the given set.
-/

open OMA.S_oeis_a350072 (nextPrime)
open OMA.R_oeis_a350072_R1 (next_value successor_injective)

-- Bound the trial divisions independently of the large prime labels.
private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d*d then true else decide (n % d ≠ 0) && trial n fuel (d+1)

private theorem trial_iff (n h d : ℕ) :
    trial n h d = true ↔ ∀ i, d ≤ i → i < d+h → i ≤ Nat.sqrt n → ¬ i ∣ n := by
  induction h generalizing d with
  | zero =>
    apply iff_of_true rfl
    intro i lo hi
    omega
  | succ h ih =>
    rw [trial]
    split
    next hlt =>
      have e : Nat.sqrt n < d := Nat.sqrt_lt.mpr hlt
      exact iff_of_true rfl (by intros; omega)
    next hge =>
      have e : d ≤ Nat.sqrt n := le_of_not_gt (mt Nat.sqrt_lt.mp hge)
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨nd, rest⟩ i lo hi hi'
        by_cases eq : i = d
        · subst i
          exact fun hd => nd (Nat.mod_eq_zero_of_dvd hd)
        · exact rest i (by omega) (by omega) hi'
      · intro all
        exact ⟨fun hd => all d le_rfl (by omega) e (Nat.dvd_of_mod_eq_zero hd),
          fun i lo hi => all i (by omega) (by omega)⟩

-- The largest label is 579883. Checking 2 through 769 suffices below 770².
private abbrev Test (n : ℕ) := 2 ≤ n ∧ trial n 768 2 = true

private theorem test_prime {n : ℕ} (hn : n < 770*770) (h : Test n) : n.Prime := by
  have he : Nat.sqrt n < 770 := Nat.sqrt_lt.mpr hn
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun i lo hi =>
    (trial_iff n 768 2).mp h.2 i lo (by omega) hi⟩

private theorem test_of_prime {n : ℕ} (h : n.Prime) : Test n := by
  exact ⟨h.two_le, (trial_iff n 768 2).mpr fun i lo _ hi =>
    (Nat.prime_def_le_sqrt.mp h).2 i lo hi⟩

private abbrev Consecutive (a r : ℕ) : Prop :=
  a < r ∧ r < 770*770 ∧ Test r ∧ ∀ j ∈ List.range (r-a-1), ¬ Test (a+1+j)

private theorem consecutive_eq {a r : ℕ} (h : Consecutive a r) :
    nextPrime a = r := by
  apply next_value h.1 (test_prime h.2.1 h.2.2.1)
  intro k hk hprime
  obtain ⟨l, u⟩ := Finset.mem_Ioo.mp hk
  apply h.2.2.2 (k - (a + 1)) (List.mem_range.mpr (by omega))
  rw [show a + 1 + (k - (a + 1)) = k by omega]
  exact test_of_prime hprime

private abbrev Row := ℕ × ℕ × ℕ

private abbrev Reason (xs : List Row) (p r u : ℕ) : Prop :=
  (u = 0 ∧ (p % 6 ≠ 5 ∨ (Consecutive p r ∧ r % 6 ≠ 1))) ∨
    (u ∈ xs.map Prod.fst ∧ Test u ∧ Consecutive u r ∧ r ∣ p^2+p+1)

private def valid : List Row → Bool
  | [] => true
  | (p, r, u) :: xs => decide (Reason xs p r u) && valid xs

private theorem exclude (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1)
    (hc : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = r)
    (xs : List Row) (h : valid xs = true) :
    ∀ p ∈ xs.map Prod.fst, p ∉ S := by
  induction xs with
  | nil => simp
  | cons row xs ih =>
    obtain ⟨p, r, u⟩ := row
    rw [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m hm
    rcases List.mem_cons.mp hm with hmp | hm
    · change m = p at hmp
      subst m
      intro hp
      obtain ⟨_, hp5, hr1⟩ := hs p hp
      rcases h.1 with ⟨_, bad | ⟨gap, bad⟩⟩ | ⟨hu, prime, gap, factor⟩
      · exact bad hp5
      · exact bad ((consecutive_eq gap) ▸ hr1)
      · obtain ⟨v, hv, eq⟩ := hc p hp r (test_prime gap.2.1 gap.2.2.1) factor
        have up := test_prime (gap.1.trans gap.2.1) prime
        have vu := successor_injective (hs v hv).1 up (eq.trans (consecutive_eq gap).symm)
        exact ih h.2 u hu (vu ▸ hv)
    · exact ih h.2 m hm

private def certificate : List Row :=
  [(761, 579883, 579881), (701, 492103, 492083), (579881, 13, 11), (492083, 7, 5), (743, 552793, 552791),
   (719, 487, 479), (641, 7, 5), (617, 97, 89), (599, 7, 5), (479, 43, 41),
   (449, 97, 89), (419, 13, 11), (401, 7, 5), (281, 109, 107), (239, 19, 17),
   (197, 19, 17), (113, 13, 11), (107, 7, 5), (101, 10303, 10301), (89, 8011, 8009),
   (59, 3541, 3539), (41, 1723, 1721), (17, 307, 293), (11, 7, 5), (5, 31, 29),
   (552791, 163, 157), (10301, 73, 71), (8009, 6661, 6659), (6659, 31, 29), (3539, 31, 29),
   (1721, 2557, 2551), (683, 66739, 66733), (659, 33457, 33427), (569, 6619, 6607), (521, 31, 29),
   (491, 37, 31), (461, 373, 367), (431, 67, 61), (389, 21673, 21661), (359, 37, 31),
   (347, 1327, 1321), (317, 14401, 14389), (311, 5107, 5101), (293, 86143, 86137), (269, 37, 31),
   (227, 73, 71), (191, 31, 29), (179, 4603, 4597), (149, 31, 29), (137, 37, 31),
   (71, 5113, 5107), (29, 67, 61), (157, 163, 0), (2551, 2557, 0), (66733, 66739, 0),
   (33427, 33457, 0), (6607, 6619, 0), (367, 373, 0), (21661, 21673, 0), (1321, 1327, 0),
   (14389, 14401, 0), (5101, 5107, 0), (86137, 86143, 0), (4597, 4603, 0), (31, 37, 0),
   (5107, 5113, 0), (61, 67, 0), (677, 683, 0), (653, 659, 0), (647, 653, 0),
   (593, 599, 0), (587, 593, 0), (563, 569, 0), (557, 563, 0), (509, 521, 0),
   (503, 509, 0), (467, 479, 0), (443, 449, 0), (383, 389, 0), (353, 359, 0),
   (263, 269, 0), (257, 263, 0), (251, 257, 0), (233, 239, 0), (173, 179, 0),
   (167, 173, 0), (131, 137, 0), (83, 89, 0), (53, 59, 0), (47, 53, 0),
   (23, 29, 0)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_valid : valid certificate = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem covers : ∀ p ∈ List.range 768, p % 6 = 5 → Test p →
    p ∈ certificate.map Prod.fst := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R3.H1 := by
  intro S hs hc m hm
  by_contra! h
  exact exclude S hs hc certificate certificate_valid m
    (covers m (List.mem_range.mpr h) (hs m hm).2.1 (test_of_prime (hs m hm).1)) hm
