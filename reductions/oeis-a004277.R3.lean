import OMAStatements.S_oeis_a004277

/-!
Reduction oeis-a004277.R3 of A004277: 1 together with the positive even numbers.

Credit: @joe-salamy-2

R1 (reductions/oeis-a004277.R1.lean) split the target at gap 100, R2 at 252. This reduction
moves the frontier to 280, and it does not just state it: `H1_holds` below proves that every
positive even number up to 280 really is a difference of two consecutive primes, with an
explicit witness pair for every one of them. Trial division certifies each endpoint prime, and
for every interior number of the interval it certifies a divisor below the integer square root.
Hence only H2, the tail k > 280, remains open.
-/

namespace OMA.R_oeis_a004277_R3

open OMA.S_oeis_a004277

/-- The least prime starting a gap of `2 * (i + 1)`. -/
private def gapStart (i : Fin 140) : ℕ :=
  (#[3, 7, 23, 89, 139, 199, 113, 1831, 523, 887, 1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333, 16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331, 34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603, 265621, 461717, 155921, 544279, 404851, 927869, 1100977, 360653, 604073, 396733, 1444309, 1388483, 1098847, 2238823, 1468277, 370261, 492113, 5845193, 1349533, 1895359, 3117299, 6752623, 1671781, 3851459, 5518687, 1357201, 6958667, 6371401, 3826019, 7621259, 10343761, 11981443, 6034247, 2010733, 13626257, 8421251, 4652353, 17983717, 49269581, 33803689, 39175217, 20285099, 83751121, 37305713, 27915737, 38394127, 52721113, 38089277, 39389989, 17051707, 36271601, 79167733, 147684137, 134065829, 142414669, 123454691, 166726367, 70396393, 46006769, 378043979, 107534587, 112098817, 232423823, 192983851, 20831323, 215949407, 253878403, 202551667, 327966101, 47326693, 122164747, 409866323, 519653371, 895858039, 607010093, 525436489, 189695659, 216668603, 673919143, 391995431, 367876529, 693103639, 555142061, 191912783, 387096133, 630045137, 1202442089, 1872851947, 1316355323, 944192807, 1649328997, 2357881993, 1438779821, 1579306789, 1391048047, 1851255191, 1282463269, 649580171, 4260928601, 1855047163] : Array ℕ)[i.val]!

/-- Trial division up to the integer square root. -/
private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt - 1)).all (fun j => decide (n % (j + 2) ≠ 0))

/-- A divisor below the integer square root. -/
private def compTest (n : ℕ) : Bool :=
  (List.range (n.sqrt - 1)).any (fun j => decide ((j + 2) ∣ n))

private lemma prime_of_test {n : ℕ} (h : primeTest n = true) : Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
  have hj : m - 2 < n.sqrt - 1 := by omega
  have hnd : n % (m - 2 + 2) ≠ 0 := h.2 (m - 2) hj
  rw [Nat.sub_add_cancel hm2] at hnd
  exact hnd (Nat.dvd_iff_mod_eq_zero.mp hdvd)

private lemma not_prime_of_comp {n : ℕ} (h : compTest n = true) (h2 : 2 ≤ n) :
    ¬ Nat.Prime n := by
  intro hp
  simp only [compTest, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨j, hj, hdvd⟩ := h
  have hd2 : 2 ≤ j + 2 := by omega
  have hdlt : j + 2 < n :=
    lt_of_le_of_lt (by omega : j + 2 ≤ n.sqrt) (Nat.sqrt_lt_self (by omega))
  rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd with h1 | hn
  · omega
  · omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
private lemma certificates (i : Fin 140) :
    primeTest (gapStart i) = true ∧
      primeTest (gapStart i + (2 * i.val + 2)) = true ∧
      (List.range (2 * i.val + 1)).all (fun j => compTest (gapStart i + 1 + j)) = true := by
  fin_cases i <;> decide +kernel

/-- Every number strictly inside the interval is composite. -/
private lemma composite_of_all {p k : ℕ} (hp2 : 2 ≤ p)
    (h : (List.range k).all (fun j => compTest (p + 1 + j)) = true) :
    ∀ t : ℕ, p < t → t < p + 1 + k → ¬ Nat.Prime t := by
  intro t h1 h3
  have hm : compTest (p + 1 + (t - p - 1)) = true :=
    List.all_eq_true.mp h (t - p - 1) (List.mem_range.mpr (by omega))
  rw [show p + 1 + (t - p - 1) = t by omega] at hm
  exact not_prime_of_comp hm (by omega)

/-- Two consecutive primes give a prime gap. -/
private lemma gap_of_consecutive_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hnone : ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t) :
    ∃ n : ℕ, primeGap n = q - p := by
  have hleast : IsLeast {t : ℕ | Nat.Prime t ∧ p + 1 ≤ t} q := by
    refine ⟨⟨hq, Nat.succ_le_of_lt hpq⟩, ?_⟩
    intro t ht
    exact le_of_not_gt fun hlt => hnone t (Nat.lt_of_succ_le ht.2) hlt ht.1
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  show Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) - Nat.nth Nat.Prime (Nat.count Nat.Prime p)
      = q - p
  rw [Nat.nth_count hp, ← Nat.count_succ_eq_succ_count hp, Nat.nth_count_eq_sInf,
    hleast.csInf_eq]

private lemma gap_exists (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ 140) :
    ∃ n : ℕ, primeGap n = 2 * m := by
  have hi : m - 1 < 140 := by omega
  set i : Fin 140 := ⟨m - 1, hi⟩ with hi_def
  have hival : i.val = m - 1 := rfl
  obtain ⟨hp, hq, hb⟩ := certificates i
  have hp' : Nat.Prime (gapStart i) := prime_of_test hp
  have hpge : 2 ≤ gapStart i := hp'.two_le
  have hq' : Nat.Prime (gapStart i + (2 * i.val + 2)) := prime_of_test hq
  have hk : 2 * i.val + 2 = 2 * m := by omega
  rw [hk] at hq'
  have hnone := composite_of_all (p := gapStart i) (k := 2 * i.val + 1) hpge hb
  have hnone' : ∀ t : ℕ, gapStart i < t → t < gapStart i + 2 * m → ¬ Nat.Prime t := by
    intro t h1 h2
    exact hnone t h1 (by omega)
  obtain ⟨n, hn⟩ := gap_of_consecutive_primes hp' hq' (by omega) hnone'
  exact ⟨n, hn.trans (by omega)⟩

/-- Every positive even number up to 280 is a gap between consecutive primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → k ≤ 280 → ∃ n : ℕ, primeGap n = k

/-- Every even number above 280 is a gap between consecutive primes. -/
def H2 : Prop := ∀ k : ℕ, 280 < k → Even k → ∃ n : ℕ, primeGap n = k

lemma H1_holds : H1 := by
  intro k hpos heven hle
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ 140 := by omega
  obtain ⟨n, hn⟩ := gap_exists m hm1 hmM
  refine ⟨n, ?_⟩
  rw [hm]
  exact hn.trans (by omega)

lemma nth_odd (m : ℕ) : Odd (Nat.nth Nat.Prime (m + 1)) := by
  have hp := Nat.prime_nth_prime (m + 1)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004277.main := by
  intro h1 h2
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero =>
      left
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    | succ m =>
      right
      have hlt : Nat.nth Nat.Prime (m + 1) < Nat.nth Nat.Prime (m + 1 + 1) :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
      refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
      exact Nat.Odd.sub_odd (nth_odd (m + 1)) (nth_odd m)
  · intro hk
    rcases hk with h | ⟨hpos, hev⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨0, ?_⟩
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    · by_cases hle : k ≤ 280
      · exact h1 k hpos hev hle
      · exact h2 k (by omega) hev

end OMA.R_oeis_a004277_R3
