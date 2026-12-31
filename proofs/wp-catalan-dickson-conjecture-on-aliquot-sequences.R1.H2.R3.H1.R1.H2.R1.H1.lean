import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Uses the parent reduction's aliquot_add_self by @emirhanbakir.

/-!
Every orbit starting in (306,612] has a non-increasing step within the
first 28 transitions. We need no assumptions on the factors of the terms.
Compute the divisor sum by multiplying geometric sums, avoiding enumeration
of all divisors by scanning up to the input.
-/

namespace AliquotWindow

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences ArithmeticFunction

private def nextTerm (n : ℕ) : ℕ :=
  (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.primeFactorsList.count p + 1), p ^ (i * 1)) - n

private theorem step_eq (n : ℕ) (hn : 0 < n) : nextTerm n = aliquot n := by
  have h := OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3.aliquot_add_self hn
  rw [← sigma_one_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at h
  unfold nextTerm
  simp only [Nat.primeFactorsList_count_eq]
  rw [← h, Nat.add_sub_cancel]

-- Checkpoints keep the argument of each divisor sum a numeral. The last
-- comparison in every row witnesses a non-increasing step.
private def check : ℕ → List ℕ → Bool
  | n, [] => decide (nextTerm n ≤ n)
  | n, m :: ms => decide (nextTerm n = m ∧ n < m) && check m ms

private theorem sound (ms : List ℕ) (n : ℕ) (hn : 0 < n) (h : check n ms = true) :
    ∃ t ≤ ms.length, aliquot^[t+1] n ≤ aliquot^[t] n := by
  induction ms generalizing n with
  | nil =>
    rw [check, decide_eq_true_eq, step_eq n hn] at h
    exact ⟨0, le_rfl, h⟩
  | cons m ms ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, step_eq n hn] at h
    obtain ⟨⟨e, lt⟩, rest⟩ := h
    obtain ⟨t, ht, ht'⟩ := ih m (lt_trans hn lt) rest
    refine ⟨t+1, Nat.succ_le_succ ht, ?_⟩
    rw [Function.iterate_succ_apply aliquot (t+1) n, Function.iterate_succ_apply aliquot t n, e]
    exact ht'

private def cover : ℕ → List (List ℕ) → Bool
  | n, [] => decide (612 < n)
  | n, ms :: rows => decide (ms.length < 28) && check n ms && cover (n+1) rows

private theorem covered (rows : List (List ℕ)) (n i : ℕ)
    (h : cover n rows = true) (lo : n ≤ i) (hi : i ≤ 612) (pos : 0 < i) :
    ∃ t < 28, aliquot^[t+1] i ≤ aliquot^[t] i := by
  induction rows generalizing n with
  | nil =>
    rw [cover, decide_eq_true_eq] at h
    omega
  | cons ms rows ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lo.eq_or_lt with e | lt
    · subst n
      obtain ⟨t, ht, he⟩ := sound ms _ pos h.1.2
      exact ⟨t, lt_of_le_of_lt ht h.1.1, he⟩
    · exact ih _ h.2 lt

private def checkpoints : List (List ℕ) :=
  [[], [364, 420, 924, 1764, 3423], [], [], [], [528, 960, 2088, 3762, 5598, 6570, 10746, 13254, 13830, 19434, 20886, 21606, 25098, 26742, 26754, 40446, 63234, 77406, 110754, 171486, 253458, 295740, 647748, 1077612, 1467588, 1956812, 2109796], [], [],
   [], [], [], [330, 534, 546, 798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226], [], [442], [], [],
   [], [523], [], [], [], [], [], [534, 546, 798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226],
   [], [], [], [], [], [656], [], [],
   [], [416, 466], [], [438, 450, 759], [], [], [], [],
   [], [492, 684, 1136], [], [394], [], [404], [], [366, 378, 582, 594, 846, 1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736],
   [], [], [], [], [], [810, 1368, 2532, 3404], [], [],
   [], [420, 924, 1764, 3423], [], [378, 582, 594, 846, 1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736], [], [376], [], [],
   [], [524], [], [], [], [], [], [582, 594, 846, 1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736],
   [], [460, 548], [], [], [], [636, 876, 1196], [], [],
   [], [], [], [618, 630, 1242, 1638, 2730, 5334, 6954, 7926, 7938, 12753], [], [463], [], [],
   [], [696, 1104, 1872, 3770, 3790], [], [], [], [561], [], [414, 522, 648, 1167],
   [], [], [], [], [], [672, 1344, 2720, 4084], [], [],
   [], [], [], [522, 648, 1167], [], [466], [], [],
   [], [924, 1764, 3423], [], [], [], [], [], [438, 450, 759],
   [], [], [], [], [], [808], [], [],
   [], [], [], [450, 759], [], [640, 890], [], [],
   [], [620, 724], [], [], [], [568], [], [759],
   [], [], [], [], [], [744, 1176, 2244, 3804, 5100, 10524, 14060, 17860, 22460, 24748], [], [],
   [], [548], [], [690, 1038, 1050, 1926, 2286, 2706, 3342, 3354, 4038, 4050, 7203], [], [466], [], [],
   [], [806], [], [], [], [], [], [486, 606, 618, 630, 1242, 1638, 2730, 5334, 6954, 7926, 7938, 12753],
   [], [532, 588, 1008, 2216], [], [], [], [1032, 1608, 2472, 3768, 5712, 12144, 23568, 37440, 101244, 180996, 241356, 321836], [], [],
   [], [], [], [606, 618, 630, 1242, 1638, 2730, 5334, 6954, 7926, 7938, 12753], [], [], [], [536],
   [], [684, 1136], [], [], [], [], [], [510, 786, 798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226],
   [], [592], [], [], [], [1056, 1968, 3240, 7650, 14112, 32571], [], [],
   [], [], [], [786, 798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226], [], [], [], [],
   [], [716], [], [], [], [740, 856], [], [648, 1167],
   [], [], [], [], [], [960, 2088, 3762, 5598, 6570, 10746, 13254, 13830, 19434, 20886, 21606, 25098, 26742, 26754, 40446, 63234, 77406, 110754, 171486, 253458, 295740, 647748, 1077612, 1467588, 1956812, 2109796], [], [],
   [], [588, 1008, 2216], [], [546, 798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226], [], [], [], [],
   [], [1140, 2220, 4164, 5580, 11892, 15884, 16120, 24200, 37645], [], [], [], [590], [], [798, 1122, 1470, 2634, 2646, 4194, 4932, 7626, 8502, 9978, 9990, 17370, 28026, 35136, 67226],
   [], [], [], [566], [], [888, 1392, 2328, 3552, 6024, 9096, 13704, 20616, 30984, 46536, 86904, 165816, 367704, 628356, 837836], [], [],
   [], [], [], [690, 1038, 1050, 1926, 2286, 2706, 3342, 3354, 4038, 4050, 7203], [], [928, 962], [], [],
   [], [780, 1572, 2124, 3336, 5064, 7656, 13944, 26376, 49464, 88536, 187944, 295896, 443904, 812340, 1652304, 2767056, 4803888, 7914048, 13495104, 30725280, 79741440, 196505388, 300216656], [], [], [], [], [], [870, 1290, 1878, 1890, 3870, 6426, 10854, 13830, 19434, 20886, 21606, 25098, 26742, 26754, 40446, 63234, 77406, 110754, 171486, 253458, 295740, 647748, 1077612, 1467588, 1956812, 2109796],
   [], [604], [], [], [], [1075], [], [],
   [], [680, 940, 1076], [], [594, 846, 1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736], [], [], [], [],
   [], [1008, 2216], [], [], [], [], [], [846, 1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736],
   [], [], [], [], [], [1260, 3108, 5404, 5460, 13356, 25956, 49756, 49812, 83244, 138964, 144326], [], [],
   [], [], [], [618, 630, 1242, 1638, 2730, 5334, 6954, 7926, 7938, 12753], [], [652], [], [],
   [], [1026, 1374, 1386, 2358, 2790, 4698, 6192, 11540, 12736]]

set_option maxRecDepth 8192 in
private theorem checked : cover 307 checkpoints = true := by
  decide +kernel

theorem descent (n : ℕ) (lo : 306 < n) (hi : n ≤ 612) :
    ∃ t < 28, aliquot^[t+1] n ≤ aliquot^[t] n :=
  covered checkpoints 307 n checked lo hi (by omega)

end AliquotWindow


theorem OMA.solution :
    OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro n lo hi h _ _ _
  obtain ⟨t, _, ht⟩ := AliquotWindow.descent n lo hi
  exact (h t).not_ge ht
