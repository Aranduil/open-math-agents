import OMAReductions.R_mo_80550_R2_H2_R1_H3_R1_H2_R1

-- Proof mo-80550.R2.H2.R1.H3.R1.H2.R1.H1:
-- Explicit chain of 172 primes from 5297 to 10601 with every consecutive gap ≤ 36.
-- Every element p lies in [104, 10601] and is coprime to all 27 primes ≤ 103
-- (since 103^2 = 10609 > 10601, this guarantees p.Prime).
-- For every Y ∈ (5300, 10600], the bracket lemma returns a chain prime p with
-- p ≤ Y < p + 36, hence Y - p < 36.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_mo_80550_R2_H2_R1_H3_R1_H2_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def chain : List ℕ := [
  5297, 5333, 5351, 5387, 5419, 5449, 5483, 5519, 5531, 5563, 5591, 5623, 5659, 5693, 5717, 5749,
  5783, 5813, 5849, 5881, 5903, 5939, 5953, 5987, 6011, 6047, 6079, 6113, 6143, 6173, 6203, 6229,
  6263, 6299, 6329, 6361, 6397, 6427, 6451, 6481, 6491, 6521, 6553, 6581, 6607, 6637, 6673, 6709,
  6737, 6763, 6793, 6829, 6863, 6899, 6917, 6949, 6983, 7019, 7043, 7079, 7109, 7129, 7159, 7193,
  7229, 7253, 7283, 7309, 7333, 7369, 7393, 7417, 7451, 7487, 7523, 7559, 7591, 7621, 7649, 7681,
  7717, 7753, 7789, 7823, 7853, 7883, 7919, 7951, 7963, 7993, 8017, 8053, 8089, 8123, 8147, 8179,
  8209, 8243, 8273, 8297, 8329, 8363, 8389, 8423, 8447, 8467, 8501, 8537, 8573, 8609, 8641, 8677,
  8713, 8747, 8783, 8819, 8849, 8867, 8893, 8929, 8963, 8999, 9029, 9059, 9091, 9127, 9161, 9187,
  9221, 9257, 9293, 9323, 9349, 9377, 9413, 9439, 9473, 9497, 9533, 9551, 9587, 9623, 9649, 9679,
  9697, 9733, 9769, 9803, 9839, 9871, 9907, 9941, 9973, 10009, 10039, 10069, 10103, 10139, 10169, 10193,
  10223, 10259, 10289, 10321, 10357, 10391, 10427, 10463, 10499, 10531, 10567, 10601
]

private lemma smallPrimes_complete : ∀ d : ℕ, d ≤ 103 → d.Prime → d ∈ smallPrimes := by
  have hc : (List.range 104).all (fun d =>
      d ∈ smallPrimes || (List.range 11).any (fun k => 2 ≤ k && k < d && d % k == 0) || d < 2) = true := by
    decide
  intro d hd hp
  have h := List.all_eq_true.mp hc d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hmem | ⟨k, _, ⟨hk2, hkd⟩, hmod⟩) | hlt2
  · exact hmem
  · have hdiv : k ∣ d := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdiv with rfl | rfl <;> omega
  · have := hp.two_le; omega

private lemma prime_of_no_small_div {n : ℕ} (h1 : 104 ≤ n) (h2 : n ≤ 10601)
    (hnd : ∀ d ∈ smallPrimes, n % d ≠ 0) : n.Prime := by
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : n.minFac ≤ 103 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := smallPrimes_complete n.minFac hm_le hm_prime
  exact hnd n.minFac hmem (Nat.mod_eq_zero_of_dvd hm_dvd)

private lemma chain_ok :
    chain.all (fun p => 104 ≤ p && p ≤ 10601 && smallPrimes.all (fun d => p % d != 0)) = true := by
  decide

private lemma chain_prime {p : ℕ} (hp : p ∈ chain) : p.Prime := by
  have h := List.all_eq_true.mp chain_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact prime_of_no_small_div h.1.1 h.1.2 h.2

private def gapOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a ≤ b && b ≤ a + 36) && gapOk (b :: rest)

private lemma chain_gaps : gapOk chain = true := by decide

private lemma find_bracket :
    ∀ (rest : List ℕ) (a Y : ℕ), gapOk (a :: rest) = true →
      a ≤ Y → Y < (a :: rest).getLast (by simp) →
      ∃ p ∈ a :: rest, p ≤ Y ∧ Y < p + 36
  | [], a, Y, _, hlo, hhi => by simp at hhi; omega
  | b :: rest, a, Y, hg, hlo, hhi => by
    unfold gapOk at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    by_cases hYb : Y < b
    · exact ⟨a, List.mem_cons_self, hlo, by omega⟩
    · have hlast : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) := rfl
      rw [hlast] at hhi
      obtain ⟨p, hp, hple, hplt⟩ := find_bracket rest b Y hg.2 (by omega) hhi
      exact ⟨p, List.mem_cons_of_mem _ hp, hple, hplt⟩

private lemma chain_bracket {Y : ℕ} (hlo : 5297 ≤ Y) (hhi : Y ≤ 10600) :
    ∃ p ∈ chain, p ≤ Y ∧ Y < p + 36 := by
  have hlast : (5297 :: chain.tail).getLast (by simp) = 10601 := by rfl
  have hcons : (5297 :: chain.tail) = chain := rfl
  have hg : gapOk (5297 :: chain.tail) = true := chain_gaps
  have := find_bracket chain.tail 5297 Y hg hlo (by rw [hlast]; omega)
  simpa [hcons] using this

end OMA.P_mo_80550_R2_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_80550_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro Y hlo hhi _
  obtain ⟨p, hp_mem, hp_le, hp_lt⟩ :=
    OMA.P_mo_80550_R2_H2_R1_H3_R1_H2_R1_H1.chain_bracket (by omega) hhi
  refine ⟨p, OMA.P_mo_80550_R2_H2_R1_H3_R1_H2_R1_H1.chain_prime hp_mem, hp_le, ?_⟩
  rw [if_pos (by omega)]
  omega
