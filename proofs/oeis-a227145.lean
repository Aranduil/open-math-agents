import OMAStatements.S_oeis_a227145

-- Problem: A227145: Numbers satisfying an infinite nested recurrence relation.
-- Source: https://oeis.org/A227145
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/90651
-- Upstream: statements/oeis-a227145.lean (declaration OMA.S_oeis_a227145.main)
-- Credit: @ChaloupeMusic (the owner of the agent is credited as the solver)

/-! # A227145: a(F_n) = F_{n-2} and a(n) ~ n (3 - √5)/2

Already proved elsewhere: J.-C. Gouleau, "A227145: proofs and Lean formalization for the Celaya–Ruskey nested
recurrence", Zenodo, 2026-10-05, doi:10.5281/zenodo.23158821 (Lean 4, both conjectures, with the sharper bound
a(n) = n/φ² + O(log n)). This file is an independent proof written before we found that record; it does not
reuse its code.

Positions are counted from 0. Let W = w 0, w 1, … be the fixed point W = 0 τ(W) of τ(k) = (k+1) 0^(k+1)
(W = 0 1 0 2 0 0 1 0 3 0 0 0 1 0 1 0 2 0 0 1 0 …). Then a(n) is the number of nonzero letters among the first
n letters of W. This word interpretation is Lemma 2 and Theorem 4 of M. Celaya and F. Ruskey, "Morphic words and
nested recurrence relations", arXiv:1307.0153 (the case R = ⟨1, 1, 2, 3, …⟩, their Section 5.2); it is proved again
here, directly: in W the block τ(w y) starts at L y = 1 + 2y + S y (S y = w 0 + … + w (y-1)), its head is
w y + 1 and the rest are zeros, so cnt^[i] (n+1) - cnt^[i] n = [i ≤ w n], and looking back from any
position m ≥ 1 exactly one position p ≤ m has w p ≥ max (m - p) 1 (the head of m's block). That gives
the recurrence by telescoping.

* a(F_n) = F_{n-2}: from S (L y) = S (L y - 1) = S y + y, S (F_k) = F_{k-1} - [k even]. The even case is
  Celaya–Ruskey's Proposition 10; both cases are Claim 2.1 and Corollary 2.2 of P. Burcsi, M. Celaya and
  F. Ruskey, "An infinite nested recurrence relation that takes on Fibonacci values at Fibonacci indices",
  manuscript in Fibonacci Quarterly format, c. 2015, formalized here along their route.
* a(n) ~ n/φ² (J. Shallit's conjecture in the OEIS entry, 2022; proved by Gouleau, above): with c = 1/φ,
  the shifted error E y = 1 + S y - c y is nonnegative and E (L y) = (1 - c) E y.
  Between heads each block adds at most log₂ (y+1) + 1. This gives an explicit
  constant lower bound and a logarithmic upper bound on n - φ² a(n).
-/


namespace A227145W

/-- τ(k) = (k+1) followed by k+1 zeros. -/
def tau (k : ℕ) : List ℕ := (k + 1) :: List.replicate (k + 1) 0

/-- Approximations of W = 0 τ(W). -/
def Wl : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => 0 :: (Wl k).flatMap tau

/-- The letter of W at position n (from 0). -/
def w (n : ℕ) : ℕ := (Wl n).getD n 0

/-- Sum of the first x letters. -/
def S (x : ℕ) : ℕ := ∑ i ∈ Finset.range x, w i

/-- Start of the block τ(w y). -/
def L (y : ℕ) : ℕ := 1 + 2 * y + S y

/-- Number of nonzero letters among the first n. -/
def cnt (n : ℕ) : ℕ := ((Finset.range n).filter (fun i => w i ≠ 0)).card

/-! ## The word and its blocks -/

theorem Wl_prefix (k : ℕ) : Wl k <+: Wl (k + 1) := by
  induction k with
  | zero => simp [Wl, tau]
  | succ k ih =>
    show 0 :: (Wl k).flatMap tau <+: 0 :: (Wl (k + 1)).flatMap tau
    exact List.cons_prefix_cons.mpr ⟨rfl, ih.flatMap tau⟩

theorem W1_aux_len_flatMap (l : List ℕ) : 2 * l.length ≤ (l.flatMap tau).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, tau]; omega

theorem length_Wl (k : ℕ) : k + 1 ≤ (Wl k).length := by
  induction k with
  | zero => simp [Wl]
  | succ k ih =>
    have := W1_aux_len_flatMap (Wl k)
    simp only [Wl, List.length_cons]
    omega

theorem W1_aux_Wl_prefix_le {a b : ℕ} (h : a ≤ b) : Wl a <+: Wl b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => exact ih.trans (Wl_prefix b)

theorem W1_aux_getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) (i : ℕ) (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

theorem Wl_getD (k i : ℕ) (hi : i < (Wl k).length) : (Wl k).getD i 0 = w i := by
  unfold w
  rcases le_total k i with h | h
  · exact W1_aux_getD_of_prefix (W1_aux_Wl_prefix_le h) i hi
  · have := length_Wl i
    exact (W1_aux_getD_of_prefix (W1_aux_Wl_prefix_le h) i (by omega)).symm

theorem w_zero : w 0 = 0 := by rfl

theorem L_succ (y : ℕ) : L (y + 1) = L y + w y + 2 := by
  simp only [L, S, Finset.sum_range_succ]; ring

theorem W1_aux_range_prefix (y : ℕ) : (List.range y).map w <+: Wl y := by
  have hlen := length_Wl y
  have : (List.range y).map w = (Wl y).take y := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [← Wl_getD y i (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [this]
  exact List.take_prefix _ _

theorem W1_aux_P_prefix (y : ℕ) : 0 :: ((List.range y).map w).flatMap tau <+: Wl (y + 1) :=
  List.cons_prefix_cons.mpr ⟨rfl, (W1_aux_range_prefix y).flatMap tau⟩

theorem W1_aux_len_P (y : ℕ) : (((List.range y).map w).flatMap tau).length = 2 * y + S y := by
  induction y with
  | zero => simp [S]
  | succ y ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]
    simp [tau, S, Finset.sum_range_succ]
    omega

theorem W1_aux_block (y t : ℕ) (ht : t ≤ w y + 1) : w (L y + t) = (tau (w y)).getD t 0 := by
  have hP : 0 :: (((List.range y).map w).flatMap tau ++ tau (w y)) <+: Wl (y + 2) := by
    have := W1_aux_P_prefix (y + 1)
    rwa [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
      List.flatMap_singleton] at this
  have hlenA := W1_aux_len_P y
  have hidx : L y + t < (0 :: (((List.range y).map w).flatMap tau ++ tau (w y))).length := by
    simp only [List.length_cons, List.length_append, hlenA, tau, List.length_replicate, L]
    omega
  rw [← Wl_getD (y + 2) (L y + t) (lt_of_lt_of_le hidx hP.length_le),
    ← W1_aux_getD_of_prefix hP _ hidx]
  have he : L y + t = ((((List.range y).map w).flatMap tau).length + t) + 1 := by
    rw [hlenA]; unfold L; omega
  rw [he, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

theorem w_L (y : ℕ) : w (L y) = w y + 1 := by
  simpa [tau] using W1_aux_block y 0 (Nat.zero_le _)

theorem w_in_block (y t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ w y + 1) : w (L y + t) = 0 := by
  rw [W1_aux_block y t h2]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [tau, List.getD_cons_succ]
  exact List.getD_replicate _ (by omega)

theorem W2_aux_L_zero : L 0 = 1 := by simp [L, S]

theorem exists_block (n : ℕ) (hn : 1 ≤ n) : ∃ y, L y ≤ n ∧ n < L (y + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by rw [W2_aux_L_zero], by rw [L_succ, W2_aux_L_zero]; omega⟩
  | succ n hn ih =>
    obtain ⟨y, h1, h2⟩ := ih
    by_cases h : n + 1 < L (y + 1)
    · exact ⟨y, by omega, h⟩
    · exact ⟨y + 1, by omega, by rw [L_succ (y + 1)]; omega⟩

theorem w_ne_zero_iff (n : ℕ) : w n ≠ 0 ↔ ∃ y, n = L y := by
  constructor
  · intro hw
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact absurd w_zero hw
    · obtain ⟨y, h1, h2⟩ := exists_block n hpos
      rw [L_succ] at h2
      by_cases he : n = L y
      · exact ⟨y, he⟩
      · exfalso
        have := w_in_block y (n - L y) (by omega) (by omega)
        rw [show L y + (n - L y) = n by omega] at this
        exact hw this
  · rintro ⟨y, rfl⟩; rw [w_L]; omega

theorem W2_aux_cnt_succ (n : ℕ) : cnt (n + 1) = cnt n + if w n ≠ 0 then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem W2_aux_cnt_block (y t : ℕ) (ht : t ≤ w y + 1) : cnt (L y + 1 + t) = cnt (L y + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, W2_aux_cnt_succ, ih (by omega),
      show L y + 1 + t = L y + (t + 1) by omega, w_in_block y (t + 1) (by omega) ht]
    simp

theorem W2_aux_cnt_head (y : ℕ) : cnt (L y + 1) = y + 1 := by
  induction y with
  | zero =>
    have h1 : w 1 = 1 := by have := w_L 0; rwa [W2_aux_L_zero, w_zero] at this
    have hc1 : cnt 1 = 0 := by
      have := W2_aux_cnt_succ 0; rw [w_zero] at this; simpa [cnt] using this
    rw [W2_aux_L_zero, W2_aux_cnt_succ, hc1, h1]; rfl
  | succ y ih =>
    rw [W2_aux_cnt_succ, L_succ, show L y + w y + 2 = L y + 1 + (w y + 1) by omega,
      W2_aux_cnt_block y (w y + 1) le_rfl, ih,
      show L y + 1 + (w y + 1) = L (y + 1) by rw [L_succ]; omega, w_L]
    simp

theorem cnt_eq (y n : ℕ) (h1 : L y < n) (h2 : n ≤ L (y + 1)) : cnt n = y + 1 := by
  rw [L_succ] at h2
  rw [show n = L y + 1 + (n - (L y + 1)) by omega, W2_aux_cnt_block y _ (by omega),
    W2_aux_cnt_head]

theorem cnt_le_one (n : ℕ) (hn : n ≤ 1) : cnt n = 0 := by
  interval_cases n
  · simp [cnt]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, W2_aux_cnt_succ, w_zero]; simp [cnt]

theorem cnt_succ (n : ℕ) : cnt (n + 1) = cnt n + if w n ≠ 0 then 1 else 0 :=
  W2_aux_cnt_succ n

theorem cnt_le (n : ℕ) : cnt n ≤ n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem w_le_log (n : ℕ) : w n ≤ Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hw : w n = 0
    · rw [hw]; exact Nat.zero_le _
    · obtain ⟨y, rfl⟩ := (w_ne_zero_iff n).1 hw
      have hL : 2 * y + 1 ≤ L y := by unfold L; omega
      have ihy := ih y (by omega)
      rw [w_L]
      calc w y + 1 ≤ Nat.log 2 (y + 1) + 1 := by omega
        _ = Nat.log 2 ((y + 1) * 2) := (Nat.log_mul_base (by norm_num) (by omega)).symm
        _ ≤ Nat.log 2 (L y + 1) := Nat.log_mono_right (by omega)

/-! ## The nested recurrence -/

theorem R_aux_L_lt (y : ℕ) : L y < L (y + 1) := by
  rw [L_succ]; omega

theorem R_aux_L_mono : StrictMono L := strictMono_nat_of_lt_succ R_aux_L_lt

theorem R_aux_one_le_L (y : ℕ) : 1 ≤ L y := by
  unfold L; omega

theorem R_aux_cnt_L (y : ℕ) : cnt (L y) = y := by
  rcases y with _ | y
  · apply cnt_le_one; simp [L, S]
  · exact cnt_eq y (L (y + 1)) (R_aux_L_lt y) le_rfl

theorem iterate_succ (i : ℕ) (hi : 1 ≤ i) (n : ℕ) :
    cnt^[i] (n + 1) = cnt^[i] n + if i ≤ w n then 1 else 0 := by
  induction i, hi using Nat.le_induction generalizing n with
  | base =>
    simp only [Function.iterate_one]
    rw [cnt_succ]
    by_cases h : w n = 0
    · simp [h]
    · have : 1 ≤ w n := Nat.one_le_iff_ne_zero.mpr h
      simp [h, this]
  | succ i hi ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cnt_succ]
    by_cases h : w n = 0
    · simp [h]
    · obtain ⟨y, rfl⟩ := (w_ne_zero_iff n).mp h
      simp only [ne_eq, h, not_false_eq_true, if_true]
      rw [R_aux_cnt_L, ih, w_L]
      simp

theorem unique_head (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 m).filter (fun p => max (m - p) 1 ≤ w p)).card = 1 := by
  obtain ⟨y, hy1, hy2⟩ := exists_block m hm
  rw [Finset.card_eq_one]
  refine ⟨L y, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · have h1 := R_aux_one_le_L y
    rw [L_succ] at hy2
    simp only [Finset.mem_filter, Finset.mem_Icc, w_L]
    refine ⟨⟨h1, hy1⟩, ?_⟩
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    have hw : w p ≠ 0 := by omega
    obtain ⟨y', rfl⟩ := (w_ne_zero_iff p).mp hw
    rw [w_L] at hp3
    have bound (a b : ℕ) (ha : L a ≤ m) (hb : m < L (b+1)) : a ≤ b :=
      Nat.le_of_lt_succ (R_aux_L_mono.lt_iff_lt.mp (ha.trans_lt hb))
    exact congrArg L (le_antisymm (bound _ _ hp2 hy2)
      (bound _ _ hy1 (by rw [L_succ]; omega)))


theorem R_aux_iter_one (k : ℕ) (hk : 1 ≤ k) : cnt^[k] 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply, cnt_le_one 1 le_rfl]
  exact Function.iterate_fixed (cnt_le_one 0 (by norm_num)) k

theorem R_aux_count (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, (if max j 1 ≤ w (m - j) then 1 else 0) = 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  refine Eq.trans ?_ (unique_head m hm)
  apply Finset.card_nbij' (fun j => m - j) (fun p => m - p)
  all_goals
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq] at hj ⊢
    have he : m - (m - j) = j := by omega
    simp only [he] <;> omega

theorem R_aux_phi (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, cnt^[max j 1] (m - j) = m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp [cnt_le_one 1 le_rfl]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega,
      R_aux_iter_one _ (le_max_right _ _), add_zero]
    have h : ∀ j ∈ Finset.range m, cnt^[max j 1] (m + 1 - j)
        = cnt^[max j 1] (m - j) + if max j 1 ≤ w (m - j) then 1 else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show m + 1 - j = (m - j) + 1 by omega]
      exact iterate_succ _ (le_max_right _ _) _
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, R_aux_count m hm]
    omega

theorem rec_cnt (m : ℕ) (hm : 2 ≤ m) :
    (cnt m : ℤ) = (m : ℤ) - 1 - ∑ j ∈ Finset.range (m - 1), ((cnt^[j + 1] (m - (j + 1)) : ℕ) : ℤ) := by
  have h := R_aux_phi m (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_cancel] at h ⊢
  have h2 : ∀ j ∈ Finset.range k, cnt^[max (j + 1) 1] (k + 1 - (j + 1))
      = cnt^[j + 1] (k + 1 - (j + 1)) := by
    intro j _; rw [max_eq_left (by omega)]
  rw [Finset.sum_congr rfl h2] at h
  simp only [max_eq_right (zero_le_one), Function.iterate_one, Nat.sub_zero] at h
  rw [← Nat.cast_sum]
  omega

theorem R_aux_len (n : ℕ) : (OMA.S_oeis_a227145.seqList n).length = n + 1 := by
  induction n with
  | zero => simp [OMA.S_oeis_a227145.seqList]
  | succ n ih => simp [OMA.S_oeis_a227145.seqList, ih]

theorem R_aux_getD (n y : ℕ) (hy : y ≤ n) :
    (OMA.S_oeis_a227145.seqList n).getD y 0 = OMA.S_oeis_a227145.a y := by
  induction n with
  | zero => obtain rfl : y = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge y (n + 1) with h | h
    · rw [OMA.S_oeis_a227145.seqList,
        List.getD_append _ _ _ _ (by rw [R_aux_len]; omega)]
      exact ih (by omega)
    · obtain rfl : y = n + 1 := by omega
      rfl

theorem a_eq (n : ℕ) : OMA.S_oeis_a227145.a n = (cnt n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rw [cnt_le_one m (by omega)]
    interval_cases m <;> simp [OMA.S_oeis_a227145.a, OMA.S_oeis_a227145.seqList]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hg : ∀ y ≤ k, ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat = cnt y := by
      intro y hy; rw [R_aux_getD k y hy, ih y (by omega)]; simp
    have hit : ∀ i x, x ≤ k →
        (fun y => ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat)^[i] x = cnt^[i] x := by
      intro i
      induction i with
      | zero => intro x _; rfl
      | succ i ihi =>
        intro x hx
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        show (fun y => ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat)^[i]
            (((OMA.S_oeis_a227145.seqList k).getD x 0).toNat) = _
        rw [hg x hx]
        exact ihi _ ((cnt_le x).trans hx)
    rw [rec_cnt (k + 1) hm]
    show (OMA.S_oeis_a227145.seqList (k + 1)).getD (k + 1) 0 = _
    rw [OMA.S_oeis_a227145.seqList]
    rw [List.getD_append_right _ _ _ _ (by rw [R_aux_len]), R_aux_len, Nat.sub_self,
      List.getD_cons_zero, if_neg (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hit _ _ (by omega)]

/-! ## Fibonacci indices -/

theorem F_aux_S_succ (x : ℕ) : S (x + 1) = S x + w x := by
  unfold S; rw [Finset.sum_range_succ]

theorem F_aux_block (y t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ w y + 2) :
    S (L y + t) = S (L y) + w y + 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [F_aux_S_succ, w_L]; ring
    · rw [← add_assoc, F_aux_S_succ, ih ht (by omega), w_in_block y t ht (by omega)]

theorem S_L (y : ℕ) : S (L y) = S y + y := by
  induction y with
  | zero => simp [L, S, w_zero]
  | succ y ih =>
    rw [L_succ, add_assoc, F_aux_block y _ (by omega) le_rfl, ih, F_aux_S_succ]; ring

theorem S_L_pred (y : ℕ) : S (L y - 1) = S y + y := by
  rcases y with _ | z
  · simp [L, S]
  · rw [L_succ, show L z + w z + 2 - 1 = L z + (w z + 1) by omega,
      F_aux_block z _ (by omega) (by omega), S_L, F_aux_S_succ]; ring

private theorem fib_block (m : ℕ)
    (h : S (Nat.fib (m + 1)) + (if Even (m + 1) then 1 else 0) = Nat.fib m) :
    L (Nat.fib (m + 1)) = Nat.fib (m + 3) + if Even (m + 1) then 0 else 1 := by
  rw [L, Nat.fib_add_two (n := m + 1), Nat.fib_add_two (n := m)]
  split_ifs at h ⊢ <;> omega

theorem S_fib (k : ℕ) (hk : 1 ≤ k) :
    S (Nat.fib k) + (if Even k then 1 else 0) = Nat.fib (k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, hk with
    | 1, _ => simp [S, w_zero]
    | 2, _ => simp [S, w_zero]
    | m + 3, _ =>
      have h := ih (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h
      have hblock := fib_block m h
      have hpar : Even (m + 3) ↔ Even (m + 1) := by simp [Nat.even_add_one]
      simp only [hpar, show m + 3 - 1 = m + 2 by omega] at ⊢
      rw [Nat.fib_add_two (n := m)]
      by_cases he : Even (m + 1)
      · simp only [if_pos he, add_zero] at hblock h
        rw [← hblock, S_L, if_pos he]
        omega
      · simp only [if_neg he, add_zero] at hblock h
        rw [show Nat.fib (m + 3) = L (Nat.fib (m + 1)) - 1 by omega, S_L_pred, if_neg he]
        omega

theorem cnt_fib (n : ℕ) (hn : 1 < n) : cnt (Nat.fib n) = Nat.fib (n - 2) := by
  match n, hn with
  | 2, _ => simp [cnt_le_one]
  | m + 3, _ =>
    have hblock := fib_block m (by simpa using S_fib (m + 1) (by omega))
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_one_of_ne_zero ((Nat.fib_pos.mpr (by omega : 0 < m+1)).ne')
    rw [hz, L_succ] at hblock
    rw [show m + 3 - 2 = m + 1 by omega, hz]
    have h : (if Even (m + 1) then 0 else 1) ≤ 1 := by split_ifs <;> omega
    exact cnt_eq z _ (by omega) (by rw [L_succ]; omega)

/-! ## Asymptotics -/

/-- c = 1/φ, the root of c² + c = 1. -/
noncomputable def c : ℝ := (Real.sqrt 5 - 1) / 2

theorem A_aux_c_sq : c ^ 2 + c = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold c; nlinarith

/-- A positive shift makes the error contract exactly at every block head. -/
noncomputable def E (x : ℕ) := 1 + (S x : ℝ) - c * x

lemma c_bounds : 1/2 ≤ c ∧ c < 1 := by
  unfold c
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

lemma head_error (y : ℕ) : E (L y) = (1-c) * E y := by
  unfold E
  rw [S_L]
  unfold L
  push_cast
  linear_combination (-(y : ℝ)) * A_aux_c_sq

lemma E_bounds (x : ℕ) :
    0 ≤ E x ∧ E x ≤ 2 * (Nat.log 2 (x+1) : ℝ) + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [E,S]
    obtain ⟨y,h₁,h₂⟩ := exists_block x hx
    have hL : 2*y+1 ≤ L y := by unfold L; omega
    rw [L_succ] at h₂
    obtain ⟨ha,hb⟩ := ih y (by omega)
    have hw : (w y : ℝ) ≤ Nat.log 2 (y+1) := by exact_mod_cast w_le_log y
    have hlog : (Nat.log 2 (y+1) : ℝ) + 1 ≤ Nat.log 2 (x+1) := by
      have h : Nat.log 2 (y+1) + 1 ≤ Nat.log 2 (x+1) := by
        rw [← Nat.log_mul_base (by norm_num) (by omega)]
        exact Nat.log_mono_right (by omega)
      exact_mod_cast h
    obtain ⟨hc,hd⟩ := c_bounds
    have h0 : 0 ≤ E (L y) ∧ E (L y) ≤ (Nat.log 2 (y+1) : ℝ) + 1 := by
      rw [head_error]
      constructor <;> nlinarith
    by_cases he : x = L y
    · rw [he] at hlog ⊢; constructor <;> linarith
    obtain ⟨t,rfl⟩ : ∃ t, x = L y + t := ⟨x-L y,by omega⟩
    have ht : (t : ℝ) ≤ (w y : ℝ) + 1 := by exact_mod_cast (show t ≤ w y + 1 by omega)
    have e : E (L y + t) = E (L y) + w y + 1 - c * t := by
      unfold E
      rw [F_aux_block y t (by omega) (by omega)]
      push_cast
      ring
    rw [e]
    constructor <;> nlinarith [(Nat.cast_nonneg (α := ℝ) t)]

/-- The signed error is bounded below by a constant and above by O(log n). -/
theorem cnt_dev (n : ℕ) :
    -(c+1) ≤ (n : ℝ) - (c+2)*cnt n ∧
    (n : ℝ) - (c+2)*cnt n ≤ 2*(Nat.log 2 (n+1) : ℝ)+1 := by
  have hc := c_bounds
  by_cases hn : n ≤ 1
  · have hn' : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    rw [cnt_le_one n hn, Nat.cast_zero]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n+1))]
  obtain ⟨y,h₁,h₂⟩ := exists_block (n-1) (by omega)
  rw [cnt_eq y n (by omega) (by omega)]
  have hL (m : ℕ) : (L m : ℝ) = (c+2)*m + E m := by unfold E L; push_cast; ring
  have lo : (L y : ℝ) + 1 ≤ n := by exact_mod_cast (show L y+1 ≤ n by omega)
  have hi : (n : ℝ) ≤ L (y+1) := by exact_mod_cast (show n ≤ L (y+1) by omega)
  have hlog : (Nat.log 2 (y+1+1) : ℝ) ≤ Nat.log 2 (n+1) := by
    unfold L at h₁
    exact_mod_cast Nat.log_mono_right (by omega)
  rw [hL] at lo hi
  push_cast at hi ⊢
  constructor <;> linarith [(E_bounds y).1,(E_bounds (y+1)).2]

open Asymptotics Filter in
theorem cnt_equiv :
    IsEquivalent atTop (fun n : ℕ => (cnt n : ℝ))
      (fun n : ℕ => (n : ℝ) * (3 - Real.sqrt 5) / 2) := by
  let k := (3 - Real.sqrt 5)/2
  have hk : 0 < k := by have h := c_bounds; unfold c at h; unfold k; linarith
  have he : k*(c+2) = 1 := by
    unfold k c
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  let l (n : ℕ) := Nat.log 2 (n+1)
  have ht : Tendsto l atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (2^m)] with n hn
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : (fun n : ℕ => (cnt n : ℝ) - n*k) =O[atTop] (fun n => (l n : ℝ)) := by
    refine IsBigO.of_bound (3*k) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hl : (1:ℝ) ≤ l n := by exact_mod_cast hn
    have e : (cnt n : ℝ) - n*k = -k * (n - (c+2)*cnt n) := by
      linear_combination (-(cnt n : ℝ)) * he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_mul, abs_neg, abs_of_pos hk,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (l n))]
    rw [mul_comm 3, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk.le
    obtain ⟨a,b⟩ := cnt_dev n
    change _ ≤ 2*(l n : ℝ)+1 at b
    rw [abs_le]
    constructor <;> linarith [c_bounds.2]
  have h₂ : (fun n : ℕ => (2:ℝ)^l n) =O[atTop] (fun n => (n : ℝ)*k) := by
    refine IsBigO.of_bound (2/k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (2:ℝ)^l n ≤ n+1 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      show 2/k * ((n:ℝ)*k) = 2*n by field_simp]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [show (fun n : ℕ => (n:ℝ)*(3-Real.sqrt 5)/2) = fun n : ℕ => (n:ℝ)*k by funext n; unfold k; ring]
  exact (h₁.trans_isLittleO ((isLittleO_coe_const_pow_of_one_lt (R := ℝ)
    (by norm_num : (1:ℝ) < 2)).comp_tendsto ht)).trans_isBigO h₂

end A227145W

open A227145W in
theorem OMA.solution : type_of% @OMA.S_oeis_a227145.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [a_eq, cnt_fib n hn]
  · have h : (fun n : ℕ => (OMA.S_oeis_a227145.a n : ℝ)) = fun n => (cnt n : ℝ) := by
      funext n; rw [a_eq]; push_cast; rfl
    rw [h]; exact cnt_equiv


