import OMAStatements.S_oeis_a300002

-- Reduction oeis-a300002.R3 of A300002: Lexicographically earliest sequence of positive integers such that no k+2 points fall on any polynomial of degree k.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Source: https://oeis.org/A300002
-- Credit: @wzwzwz9394 for the omitted-index computation in the desk notes.
-- Credit: @para1lel and @science-prince for the earlier R1 and R2 approaches.
-- The probability bound for H1 is given in desk notes 3355919, 3355935,
-- 3355984 and 3355986. H2 remains an open integer-sequence question.

namespace OMA.R_oeis_a300002_R3

open OMA.S_oeis_a300002 Finset Polynomial

/- A complementary mask T removes its nodes by inserting roots.
   The coefficient of P(n) in the resulting equation never vanishes. -/
private lemma moment {n y : ℕ} {a : ℕ → ℕ} {P : ℚ[X]} {T : Finset ℕ}
    (ht : T ⊆ range n) (hd : P.natDegree + T.card < n)
    (he : ∀ i ∈ range n \ T, P.eval (i : ℚ) = a i) :
    (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
      ∏ j ∈ T, ((i : ℤ) - j)) = 0 ↔ P.eval (n : ℚ) = y := by
  let Q := (P - C (y : ℚ)) * ∏ j ∈ T, (X - C (j : ℚ))
  have hQ : Q.natDegree < n := by
    have hg : (∏ j ∈ T, (X - C (j : ℚ))).natDegree ≤ T.card := by
      simpa only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] using
        (natDegree_prod_le T (fun j => ((X : ℚ[X]) - C (j : ℚ))))
    have hf : (P - C (y : ℚ)).natDegree ≤ P.natDegree :=
      natDegree_sub_le _ _ |>.trans (by simp)
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hf hg)) hd
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ) (0 : ℚ)
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ] at h
  simp only [Pi.zero_apply, nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Nat.sub_self,
    pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Int.cast_one] at h
  have hx : ∀ i ∈ range n, Q.eval (i : ℚ) =
      ((a i : ℚ) - y) * ∏ j ∈ T, ((i : ℚ) - j) := by
    intro i hi
    simp only [Q, eval_mul, eval_sub, eval_C, eval_prod, eval_X]
    by_cases hit : i ∈ T
    · rw [prod_eq_zero hit (by simp), mul_zero, mul_zero]
    · rw [he i (mem_sdiff.mpr ⟨hi,hit⟩)]
  have hn : (∏ j ∈ T, ((n : ℚ) - j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_range.mp (ht hj)).ne')
  have hc : (((∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
      ∏ j ∈ T, ((i : ℤ) - j)) : ℤ) : ℚ) + Q.eval (n : ℚ) = 0 := by
    rw [← h]
    congr 1
    rw [Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hx i hi]
    push_cast
    ring
  rw [← Int.cast_eq_zero (α := ℚ), eq_neg_of_add_eq_zero_left hc]
  simp [Q,eval_prod,hn,sub_eq_zero]

private lemma of_block {a : ℕ → ℕ} (ha : IsLexEarliest a) {n y : ℕ}
    (hy : 1 ≤ y) (hlt : y < a n) :
    ∃ T ⊆ range n, T.card < n ∧ ((∀ i, a i ≠ y) → T.card + 2 ≤ n) ∧
      (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
        ∏ j ∈ T, ((i : ℤ) - j)) = 0 := by
  obtain ⟨k,P,S,hd,hc,hl,hv,he⟩ := ha.2.2 n y hy hlt
  have hs : S ⊆ range n := fun i hi => mem_range.mpr (hl i hi)
  let T := range n \ S
  have htn : T ⊆ range n := sdiff_subset
  have hc' := card_le_card hs
  rw [card_range] at hc'
  have ht : T.card = n - S.card := by rw [card_sdiff_of_subset hs,card_range]
  have hh : range n \ T = S := Finset.sdiff_sdiff_eq_self hs
  refine ⟨T,htn,by omega,?_,(moment htn (by omega : P.natDegree + T.card < n)
    (by rw [hh]; exact he)).mpr hv⟩
  intro hne
  by_contra hn
  have hdeg : P.natDegree ≤ 0 := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have hev := he i hi
  rw [eq_C_of_natDegree_le_zero hdeg,eval_C] at hev hv
  exact hne i (by exact_mod_cast hev.symm.trans hv)

private lemma no_self {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ}
    {T : Finset ℕ} (ht : T ⊆ range n) (hc : T.card < n) :
    (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - a n) *
      ∏ j ∈ T, ((i : ℤ) - j)) ≠ 0 := by
  let S := range n \ T
  have hs : S.card = n - T.card := by rw [card_sdiff_of_subset ht,card_range]
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (S : Set ℕ) := Nat.cast_injective.injOn
  let P := Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ))
  have he : ∀ i ∈ S, P.eval (i : ℚ) = a i :=
    fun _ hi => Lagrange.eval_interpolate_at_node _ hinj hi
  have hd : P.natDegree < S.card := by
    by_cases h : P = 0
    · rw [h,natDegree_zero]
      omega
    exact (natDegree_lt_iff_degree_lt h).mpr (Lagrange.degree_interpolate_lt _ hinj)
  intro h
  have hv := (moment ht (by omega : P.natDegree + T.card < n) he).mp h
  have hn : n ∉ S := fun hn => (mem_range.mp (mem_sdiff.mp hn).1).false
  apply ha.2.1 (S.card-1) P (insert n S) (by omega) (by rw [card_insert_of_notMem hn]; omega)
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact hv
  · exact he i hi

/- For any numerical prefix there is a small candidate missed by every
   interpolation sum. See the probability argument on the desk. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℕ, ∃ y : ℕ, 0 < y ∧ n * y ≤ 3 * 2 ^ n ∧
    ∀ T ⊆ range n, T.card < n →
      (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
        ∏ j ∈ T, ((i : ℤ) - j)) ≠ 0

/- Pure integer subproblem. Under the improved growth bound, rule out
   perpetual blocking by supports of size at least two for the first gap. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, 1 ≤ a i) →
    (∀ n y : ℕ, 1 ≤ y → y ≤ a n →
      (y < a n ↔ ∃ T ⊆ range n, T.card < n ∧
        (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
          ∏ j ∈ T, ((i : ℤ) - j)) = 0)) →
    (∃ N : ℕ, ∀ n ≥ N, n * a n ≤ 3 * 2 ^ n) →
    ∀ y : ℕ, 1 ≤ y → (∀ m : ℕ, 1 ≤ m → m < y → ∃ i, a i = m) →
      (∀ i, a i ≠ y) → ∀ N : ℕ, ∃ n ≥ N, ∀ T ⊆ range n, T.card + 2 ≤ n →
        (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
          ∏ j ∈ T, ((i : ℤ) - j)) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300002.main := by
  intro h1 h2 a ha
  have hi : Function.Injective a := by
    intro i j hij
    by_contra hne
    apply ha.2.1 0 (C (a j : ℚ)) {i,j} (by simp) (card_pair hne)
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simp [hij]
    · rw [mem_singleton.mp hk,eval_C]
  refine ⟨hi,?_⟩
  have growth : ∃ N : ℕ, ∀ n ≥ N, n * a n ≤ 3 * 2 ^ n := by
    obtain ⟨N,hN⟩ := h1
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨y,hy,hb,hm⟩ := hN n hn a
    refine le_trans (Nat.mul_le_mul_left n ?_) hb
    by_contra! hl
    obtain ⟨T,ht,hc,_,hz⟩ := of_block ha hy hl
    exact hm T ht hc hz
  have test : ∀ n y : ℕ, 1 ≤ y → y ≤ a n →
      (y < a n ↔ ∃ T ⊆ range n, T.card < n ∧
        (∑ i ∈ range n, (-1 : ℤ) ^ (n-i) * n.choose i * ((a i : ℤ) - y) *
          ∏ j ∈ T, ((i : ℤ) - j)) = 0) := by
    intro n y hy hl
    constructor
    · intro h
      obtain ⟨T,ht,hc,_,hz⟩ := of_block ha hy h
      exact ⟨T,ht,hc,hz⟩
    · rintro ⟨T,ht,hc,hz⟩
      exact lt_of_le_of_ne hl (fun h => no_self ha ht hc (h ▸ hz))
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    by_contra! hmiss
    have hf : {i : ℕ | a i ≤ y}.Finite := (Set.finite_Iic y).preimage hi.injOn
    obtain ⟨M,hM⟩ := hf.bddAbove
    obtain ⟨n,hn,hgood⟩ := h2 a ha.1 test growth y hy (fun m hm hmy => ih m hmy hm)
      hmiss (M+1)
    have hl : y < a n := lt_of_not_ge fun h => (Nat.not_le.mpr hn) (hM (show a n ≤ y from h))
    obtain ⟨T,ht,_,hc,hz⟩ := of_block ha hy hl
    exact hgood T ht (hc hmiss) hz
end OMA.R_oeis_a300002_R3
