import OMAReductions.R_oeis_a384537_R1_H1_R1_H1_R1

open OMA.S_oeis_a384537

namespace DavisSmall

-- Validate a list of prime factors with multiplicities, then encode the
-- distinct factors in order, inserting exactly the exponents above one.
def tokens (l : List ℕ) : List ℕ :=
  l.dedup.flatMap fun p =>
    let e := l.count p
    if 1 < e then [p, e] else [p]

def valid (l : List ℕ) : Bool :=
  l.all (fun p => decide p.Prime) && decide (l.Pairwise (· ≤ ·))

theorem tokens_eq {l : List ℕ} (h : valid l = true) :
    tokens l = factorTokens l.prod := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have he : l = l.prod.primeFactorsList :=
    (Nat.primeFactorsList_unique rfl h.1).eq_of_pairwise' h.2
      (Nat.primeFactorsList_sorted _).pairwise
  have hs : l.prod.primeFactors.sort (· ≤ ·) = l.dedup := by
    have hd : l.dedup.toFinset = l.toFinset := by ext; simp
    rw [← Nat.toFinset_factors, ← he, ← hd]
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_dedup l)).mpr
      (h.2.sublist (List.dedup_sublist l))
  unfold factorTokens tokens
  rw [hs]
  simp_rw [← Nat.primeFactorsList_count_eq, ← he]

def width (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => if t = 0 then 0 else width b k (t / b) + 1

theorem width_eq {b : ℕ} (hb : 1 < b) (k t : ℕ) (ht : t ≤ k) :
    width b k t = (Nat.digits b t).length := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this, width]
  | succ k ih =>
    by_cases hz : t = 0
    · simp [hz, width]
    have hp : 0 < t := by omega
    have hl := Nat.div_lt_self hp hb
    rw [width, if_neg hz, Nat.digits_def' hb hp, List.length_cons, ih _ (by omega)]

def value (b : ℕ) (ts : List ℕ) : ℕ :=
  ts.foldl (fun x t => x * b ^ width b t t + t) 0

theorem value_eq {b : ℕ} (hb : 1 < b) (ts : List ℕ) :
    value b ts = concatenate b ts := by
  unfold value concatenate
  simp_rw [fun t => width_eq hb t t le_rfl]

-- Only bases no larger than a tail token could give that token multiple digits.
def test (l : List ℕ) : Bool :=
  valid l && (decide l.prod.Prime ||
    (decide (2 ≤ (tokens l).length) &&
      (tokens l).tail.all fun t =>
        (List.range (t+1)).all fun b => decide (b < 2) || value b (tokens l) != l.prod))

def rows : List (List ℕ) :=
  [[2], [3], [2,2], [5], [2,3], [7], [2,2,2], [3,3], [2,5], [11],
   [2,2,3], [13], [2,7], [3,5], [2,2,2,2], [17], [2,3,3], [19], [2,2,5], [3,7],
   [2,11], [23], [2,2,2,3], [5,5], [2,13], [3,3,3], [2,2,7], [29], [2,3,5], [31],
   [2,2,2,2,2], [3,11], [2,17], [5,7], [2,2,3,3], [37], [2,19], [3,13], [2,2,2,5], [41],
   [2,3,7], [43], [2,2,11], [3,3,5], [2,23], [47], [2,2,2,2,3], [7,7], [2,5,5], [3,17],
   [2,2,13], [53], [2,3,3,3], [5,11], [2,2,2,7], [3,19], [2,29], [59], [2,2,3,5], [61],
   [2,31], [3,3,7], [2,2,2,2,2,2], [5,13], [2,3,11], [67], [2,2,17], [3,23], [2,5,7], [71],
   [2,2,2,3,3], [73], [2,37], [3,5,5], [2,2,19], [7,11], [2,3,13], [79], [2,2,2,2,5], [3,3,3,3],
   [2,41], [83], [2,2,3,7], [5,17], [2,43], [3,29], [2,2,2,11], [89], [2,3,3,5], [7,13],
   [2,2,23], [3,31], [2,47], [5,19], [2,2,2,2,2,3], [97], [2,7,7], [3,3,11], [2,2,5,5], [101],
   [2,3,17], [103], [2,2,2,13], [3,5,7], [2,53], [107], [2,2,3,3,3], [109], [2,5,11], [3,37],
   [2,2,2,2,7], [113], [2,3,19], [5,23], [2,2,29], [3,3,13], [2,59], [7,17], [2,2,2,3,5], [11,11],
   [2,61], [3,41], [2,2,31], [5,5,5], [2,3,3,7], [127], [2,2,2,2,2,2,2], [3,43], [2,5,13], [131],
   [2,2,3,11], [7,19], [2,67], [3,3,3,5], [2,2,2,17], [137], [2,3,23], [139], [2,2,5,7], [3,47],
   [2,71], [11,13], [2,2,2,2,3,3], [5,29], [2,73], [3,7,7], [2,2,37], [149], [2,3,5,5]]

set_option maxRecDepth 4096 in
theorem covers : rows.map List.prod = List.range' 2 149 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked : rows.all test = true := by decide +kernel

theorem single_digit {n b : ℕ} (hn : n ≤ 150) (hb : IsDavisIn n b) :
    2 ≤ (factorTokens n).length ∧ ∀ t ∈ (factorTokens n).tail, t < b := by
  obtain ⟨hb, hp, hnpr, hv⟩ := hb
  have hm : n ∈ rows.map List.prod := by
    rw [covers, List.mem_range']
    exact ⟨n - 2, by omega, by omega⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp checked l hl
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, hw⟩ := h.2.resolve_left hnpr
  rw [← tokens_eq h.1] at hv ⊢
  refine ⟨hlen, fun t ht => ?_⟩
  by_contra! hle
  have hbad := List.all_eq_true.mp (List.all_eq_true.mp hw t ht) b
    (List.mem_range.mpr (by omega))
  simp [show ¬ b < 2 by omega, value_eq (show 1 < b by omega), hv] at hbad

-- Apply @iamxoghks's change-of-width lemma from R1 to the full interval.
theorem unique_small {n b c : ℕ} (hn : n ≤ 150) (hb : IsDavisIn n b)
    (hc : IsDavisIn n c) : b = c := by
  obtain ⟨hl, hw⟩ := single_digit hn hb
  by_contra hne
  obtain ⟨t, ht, hdiff⟩ := OMA.DavisWidth.exists_changed_tail_width hb hc hl hne
  apply hdiff
  by_cases hz : t = 0
  · simp [hz]
  rw [Nat.digits_of_lt b t hz (hw t ht),
      Nat.digits_of_lt c t hz ((single_digit hn hc).2 t ht)]

end DavisSmall

theorem OMA.solution : OMA.R_oeis_a384537_R1_H1_R1_H1_R1.H1 := by
  intro n b c hn hbc _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc _
  exact hbc.ne (DavisSmall.unique_small hn hb hc)
