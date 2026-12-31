import OMAReductions.R_oeis_a159578_R2_H1_R1

/-!
Take M = 301. We exhibit 61 distinct indices m in the block and one
squarefree divisor for each. The last entry in each row is an exclusive
cutoff for the prime enumeration. Both the count and the sum below
that cutoff are computed together, so the certificate does not need
to assume any values of the nth prime.
-/

open Finset OMA.S_oeis_a159578

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 100 then decide (Nat.Prime n) else Nat.gcd n (Nat.factorial 100) == 1

private def tally : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if testPrime n then
      let t := tally n
      (t.1 + 1, t.2 + n)
    else tally n

private theorem testPrime_iff {n : ℕ} (hn : n < 10000) :
    testPrime n = true ↔ n.Prime := by
  unfold testPrime
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [beq_iff_eq]
    constructor
    · intro hg
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hl hd
      have hs : n.sqrt < 100 := Nat.sqrt_lt.mpr hn
      have hd' : m ∣ Nat.factorial 100 := Nat.dvd_factorial (by omega) (by omega)
      have : m ∣ 1 := hg ▸ Nat.dvd_gcd hd hd'
      have := Nat.eq_one_of_dvd_one this
      omega
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

private theorem tally_correct (n : ℕ) (hn : n ≤ 10000) :
    tally n = (Nat.count Nat.Prime n, primeSum (Nat.count Nat.Prime n)) := by
  induction n with
  | zero => simp [tally, primeSum]
  | succ n ih =>
    rw [tally, Nat.count_succ, ih (by omega)]
    have ht := testPrime_iff (show n < 10000 by omega)
    by_cases hp : Nat.Prime n
    · rw [if_pos (ht.mpr hp), if_pos hp]
      simp only [primeSum, sum_range_succ, Nat.nth_count hp]
    · rw [if_neg (mt ht.mp hp), if_neg hp, Nat.add_zero]

private def rows : List (ℕ × ℕ × ℕ) :=
  [(302, 1101, 4448), (306, 1115, 4514), (313, 683, 4640), (314, 771, 4650),
   (317, 813, 4692), (318, 1163, 4722), (319, 831, 4730), (322, 843, 4790),
   (323, 655, 4800), (324, 1011, 4814), (326, 1209, 4872), (331, 767, 4952),
   (335, 831, 5004), (336, 807, 5012), (349, 903, 5262), (358, 1137, 5420),
   (365, 1037, 5522), (368, 1027, 5574), (376, 1397, 5712), (377, 1363, 5738),
   (378, 899, 5744), (379, 1059, 5780), (386, 955, 5868), (409, 1301, 6288),
   (411, 885, 6318), (416, 1531, 6380), (420, 895, 6474), (423, 1585, 6552),
   (427, 965, 6608), (432, 1329, 6702), (437, 1077, 6792), (443, 1293, 6884),
   (446, 1685, 6950), (451, 1141, 7014), (470, 1493, 7412), (472, 1435, 7458),
   (475, 1493, 7500), (485, 1101, 7644), (489, 1015, 7704), (493, 1013, 7790),
   (497, 1059, 7874), (499, 1853, 7902), (502, 1027, 7950), (504, 1355, 8010),
   (506, 1923, 8054), (511, 2005, 8124), (516, 1097, 8232), (525, 1641, 8388),
   (527, 1393, 8430), (529, 1205, 8462), (538, 1921, 8642), (539, 1351, 8664),
   (545, 1977, 8742), (547, 1189, 8780), (555, 1173, 8930), (562, 1435, 9044),
   (564, 2153, 9092), (576, 1257, 9312), (578, 1671, 9342), (582, 1301, 9414),
   (591, 1921, 9548)]

private def indices : List ℕ := rows.map Prod.fst

private theorem distinct_indices : indices.Nodup ∧ indices.length = 61 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ r ∈ rows,
    301 ≤ r.1 ∧ r.1 < 602 ∧ 2 * r.1 ≤ r.2.1 ∧ r.2.1 < 4 * r.1 ∧
    Squarefree r.2.1 ∧ r.2.2 ≤ 10000 ∧ (tally r.2.2).1 = 2 * r.1 ∧
    r.2.1 ∣ (tally r.2.2).2 := by
  decide +kernel

private theorem witness {m : ℕ} (hm : m ∈ indices.toFinset) :
    m ∈ Ico 301 602 ∧ ∃ d ∈ Ico (2 * m) (4 * m), d ∣ primeSum (2 * m) ∧ Squarefree d := by
  obtain ⟨⟨i, d, n⟩, hr, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  change i = m at he
  subst i
  obtain ⟨lo, hi, dl, du, sq, hn, hc, hd⟩ := checked (m, d, n) hr
  refine ⟨mem_Ico.mpr ⟨lo, hi⟩, d, mem_Ico.mpr ⟨dl, du⟩, ?_, sq⟩
  change (tally n).1 = 2 * m at hc
  change d ∣ (tally n).2 at hd
  rw [tally_correct n hn] at hc hd
  rw [← hc]
  exact hd

theorem OMA.solution : OMA.R_oeis_a159578_R2_H1_R1.H1 := by
  intro B hB
  refine ⟨301, by omega, ?_⟩
  let f := fun m : ℕ =>
    ((Ico (2 * m) (4 * m)).filter fun d => d ∣ primeSum (2 * m) ∧ Squarefree d).card
  have sub : indices.toFinset ⊆ Ico 301 602 := fun _ hm => (witness hm).1
  have lower : 61 ≤ ∑ m ∈ Ico 301 602, f m := by
    calc
      61 = indices.toFinset.card :=
        (List.toFinset_card_of_nodup distinct_indices.1 |>.trans distinct_indices.2).symm
      _ = ∑ _m ∈ indices.toFinset, (1 : ℕ) := by simp
      _ ≤ ∑ m ∈ indices.toFinset, f m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨d, hd, hw⟩ := (witness hm).2
        exact card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, hw⟩⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  exact lt_of_lt_of_le (show 301 < 5 * 61 by decide) (Nat.mul_le_mul_left 5 lower)
