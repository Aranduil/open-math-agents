import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a000959

private def evalS : List ℕ → ℕ → ℕ
  | [], i => 2 * i + 1
  | L :: rest, i => evalS rest (i + i / (L - 1))

private def pivots : ℕ → List ℕ
  | 0 => []
  | k + 1 => evalS (pivots k) (k + 1) :: pivots k

private lemma evalS_pivots (k : ℕ) : ∀ i, evalS (pivots k) i = s k i := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    simp only [pivots, evalS, s, ih]

private lemma s_strictMono (k : ℕ) : StrictMono (s k) := by
  induction k with
  | zero =>
    intro a b hab
    simp only [s]
    omega
  | succ k ih =>
    intro a b hab
    apply ih
    have hdiv : a / (s k (k + 1) - 1) ≤ b / (s k (k + 1) - 1) :=
      Nat.div_le_div_right (Nat.le_of_lt hab)
    omega

private lemma s_le_succ (k i : ℕ) : s k i ≤ s (k + 1) i := by
  simpa [s] using (s_strictMono k).monotone (Nat.le_add_right i _)

private lemma s_pivot_lt (k : ℕ) : s k (k + 1) < s (k + 1) (k + 2) :=
  lt_of_lt_of_le (s_strictMono k (Nat.lt_succ_self (k + 1))) (s_le_succ k (k + 2))

private lemma s_pivot_mono {m k : ℕ} (h : m ≤ k) : s m (m + 1) ≤ s k (k + 1) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_of_lt (s_pivot_lt _))

private lemma s_stable {m k i : ℕ} (hmk : m ≤ k) (hi : i + 1 < s m (m + 1)) :
    s k i = s m i := by
  induction hmk with
  | refl => rfl
  | @step k hmk ih =>
    have hlt : i < s k (k + 1) - 1 := by
      have := s_pivot_mono hmk
      omega
    simp only [s, Nat.div_eq_of_lt hlt, add_zero]
    exact ih

private lemma pivot84_ge : 511 ≤ evalS (pivots 84) 85 := by
  decide +kernel

private lemma b2_eq_evalS (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 509) :
    b 2 n = (evalS (pivots 84) n : ℤ) := by
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  simp only [b, h0, h2, ↓reduceIte, lucky]
  have hs : s 84 (84 + 1) ≥ 511 := by
    rw [← evalS_pivots 84 85]
    exact pivot84_ge
  rw [s_stable hlo (by omega), evalS_pivots]

private def diffList : List ℤ → List ℤ
  | a :: b :: rest => |b - a| :: diffList (b :: rest)
  | _ => []

private lemma diffList_length (L : List ℤ) : (diffList L).length = L.length - 1 := by
  match L with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [diffList, List.length_cons, diffList_length (b :: rest)]
    omega

private lemma diffList_getElem (L : List ℤ) (m : ℕ) (hm : m < (diffList L).length) :
    (diffList L)[m] = |L[m + 1]'(by rw [diffList_length] at hm; omega) -
      L[m]'(by rw [diffList_length] at hm; omega)| := by
  match L with
  | [] => simp [diffList] at hm
  | [_] => simp [diffList] at hm
  | a :: b :: rest =>
    cases m with
    | zero => rfl
    | succ m =>
      simpa [diffList] using diffList_getElem (b :: rest) m (by simp [diffList] at hm; omega)

private def accumDiag : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, acc => acc
  | k + 1, row, acc => accumDiag k (diffList row) (List.zipWith (· + ·) acc (row.drop k))

private lemma accumDiag_length (W : ℕ) :
    ∀ k (row acc : List ℤ),
      acc.length = W →
      k + W ≤ row.length →
      (accumDiag k row acc).length = W := by
  intro k
  induction k with
  | zero => intro _ _ hacc _; exact hacc
  | succ k ih =>
    intro row acc hacc hlen
    apply ih
    · simp only [List.length_zipWith, List.length_drop, hacc]; omega
    · rw [diffList_length]; omega

private lemma accumDiag_spec (lo W : ℕ) :
    ∀ k d (row acc : List ℤ)
      (hacc : acc.length = W)
      (hlen : k + W ≤ row.length),
      (∀ m (hm : m < row.length), row[m] = gilbreath (b 2) d (lo + m)) →
      ∀ t (ht : t < W),
        (accumDiag k row acc)[t]'(by rw [accumDiag_length W k row acc hacc hlen]; exact ht) =
          acc[t]'(by omega) +
            ∑ j ∈ Finset.range k, gilbreath (b 2) (d + j) (lo + (k - 1 - j) + t) := by
  intro k
  induction k with
  | zero =>
    intro d row acc hacc _ _ t ht
    simp [accumDiag]
  | succ k ih =>
    intro d row acc hacc hlen hrow t ht
    set acc' := List.zipWith (· + ·) acc (row.drop k)
    have hacc' : acc'.length = W := by
      simp only [acc', List.length_zipWith, List.length_drop, hacc]
      omega
    have hlen' : k + W ≤ (diffList row).length := by
      rw [diffList_length]; omega
    have hrow' : ∀ m (hm : m < (diffList row).length),
        (diffList row)[m] = gilbreath (b 2) (d + 1) (lo + m) := by
      intro m hm
      rw [diffList_getElem row m hm]
      have hm1 : m + 1 < row.length := by rw [diffList_length] at hm; omega
      have hm0 : m < row.length := by omega
      rw [hrow (m + 1) hm1, hrow m hm0]
      simp only [gilbreath, Nat.add_assoc]
    have hval := ih (d + 1) (diffList row) acc' hacc' hlen' hrow' t ht
    simp only [accumDiag]
    rw [hval]
    have hacc'_t : acc'[t]'(by omega) =
        acc[t]'(by omega) + gilbreath (b 2) d (lo + k + t) := by
      simp only [acc', List.getElem_zipWith, List.getElem_drop]
      rw [hrow (k + t) (by omega), ← Nat.add_assoc]
    rw [hacc'_t, add_assoc]
    congr 1
    rw [Finset.sum_range_succ', add_comm (gilbreath (b 2) d (lo + k + t))]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    have h1 : d + 1 + j = d + (j + 1) := by omega
    have h2 : k - 1 - j = k + 1 - 1 - (j + 1) := by omega
    rw [h1, h2]

private def checkLeList : List ℤ → List ℤ → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => decide (a ≤ b) && checkLeList as bs

private lemma checkLeList_spec (xs ys : List ℤ) (h : checkLeList xs ys = true) :
    ∀ t (ht1 : t < xs.length) (ht2 : t < ys.length), xs[t] ≤ ys[t] := by
  induction xs generalizing ys with
  | nil => intro t ht1; simp at ht1
  | cons a as ih =>
    cases ys with
    | nil => intro t _ ht2; simp at ht2
    | cons b bs =>
      simp only [checkLeList, Bool.and_eq_true, decide_eq_true_eq] at h
      intro t ht1 ht2
      cases t with
      | zero => exact h.1
      | succ t => exact ih bs h.2 t (by simpa using ht1) (by simpa using ht2)

private lemma gilbreath_of_check (lo W K : ℕ) (hK : 1 ≤ K) (row0 : List ℤ)
    (hlen0 : row0.length = W + K + 1)
    (hrow0 : ∀ m (hm : m < row0.length), row0[m] = gilbreath (b 2) 0 (lo + m))
    (hcheck : checkLeList ((diffList row0).drop K)
      (accumDiag K (diffList row0) (List.replicate W 2)) = true) :
    ∀ t, t < W →
      gilbreath (b 2) 1 (lo + K + t) ≤
        2 + ∑ j ∈ Finset.range K, gilbreath (b 2) (1 + j) (lo + (K - 1) + t - j) := by
  have hrow1_len : (diffList row0).length = W + K := by
    rw [diffList_length, hlen0]; omega
  have hrow1 : ∀ m (hm : m < (diffList row0).length),
      (diffList row0)[m] = gilbreath (b 2) 1 (lo + m) := by
    intro m hm
    rw [diffList_getElem row0 m hm]
    have hm1 : m + 1 < row0.length := by rw [diffList_length] at hm; omega
    have hm0 : m < row0.length := by omega
    rw [hrow0 (m + 1) hm1, hrow0 m hm0]
    simp only [gilbreath, Nat.add_assoc]
  have hrhs_len : (accumDiag K (diffList row0) (List.replicate W 2)).length = W :=
    accumDiag_length W K (diffList row0) (List.replicate W 2) (by simp) (by omega)
  have hrhs_val :=
    accumDiag_spec lo W K 1 (diffList row0) (List.replicate W 2)
      (by simp) (by omega) hrow1
  have hlhs_len : ((diffList row0).drop K).length = W := by
    simp [hrow1_len]
  intro t ht
  have hle_t := checkLeList_spec _ _ hcheck t (by omega) (by omega)
  have hlhs_t : ((diffList row0).drop K)[t]'(by omega) = gilbreath (b 2) 1 (lo + K + t) := by
    rw [List.getElem_drop, hrow1 (K + t) (by omega), ← Nat.add_assoc]
  have hrhs_t : (accumDiag K (diffList row0) (List.replicate W 2))[t]'(by omega) =
      2 + ∑ j ∈ Finset.range K, gilbreath (b 2) (1 + j) (lo + (K - 1) + t - j) := by
    rw [hrhs_val t ht, List.getElem_replicate]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjlt : j < K := Finset.mem_range.mp hj
    have : lo + (K - 1 - j) + t = lo + (K - 1) + t - j := by omega
    rw [this]
  rw [hlhs_t, hrhs_t] at hle_t
  exact hle_t

private def row0H1 : List ℤ :=
  let piv := pivots 84
  (List.range 162).map (fun m => (evalS piv (190 + m) : ℤ))

private lemma h1_table_ok :
    checkLeList ((diffList row0H1).drop 10)
      (accumDiag 10 (diffList row0H1) (List.replicate 151 2)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H1_R1.H1 := by
  intro i hlo hhi
  have hrow0_len : row0H1.length = 151 + 10 + 1 := by simp [row0H1]
  have hrow0 : ∀ m (hm : m < row0H1.length), row0H1[m] = gilbreath (b 2) 0 (190 + m) := by
    intro m hm
    have hmlt : m < 162 := by omega
    simp only [row0H1, List.getElem_map, List.getElem_range, gilbreath]
    exact (b2_eq_evalS (190 + m) (by omega) (by omega)).symm
  have hmain := gilbreath_of_check 190 151 10 (by omega) row0H1 hrow0_len hrow0 h1_table_ok
    (i - 199) (by omega)
  have heq1 : 190 + 10 + (i - 199) = i + 1 := by omega
  have heq2 : 190 + (10 - 1) + (i - 199) = i := by omega
  rw [heq1, heq2] at hmain
  have hsum_le :
      ∑ j ∈ Finset.range 10, gilbreath (b 2) (1 + j) (i - j) ≤
      ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro j _ _
      have : 1 + j = j + 1 := by omega
      rw [this, gilbreath]
      exact abs_nonneg _
  omega
