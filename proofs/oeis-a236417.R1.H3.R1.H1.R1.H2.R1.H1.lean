import OMAReductions.R_oeis_a236417_R1_H3_R1_H1_R1_H2_R1

/-!
Five partition primes (23, 43, 53, 71, 83) suffice on 753, 757, ..., 1501.
Bottom-up dynamic programming evaluates `r 53`, `r 71`, and `r 83` in a single
pass up to 83, using Euler's odd-distinct partition identity for `q`.
-/

-- Credit: @huurou
-- Credit: @lennyRug
-- Credit: @Sovexe
-- Credit: @kumagi
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a236417.R1.H3.R1.lean#L66-L222
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bba6449b86c6593cc62823b40a7529b22b1f54bc/proofs/oeis-a236417.R1.H3.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/90d50c2cf2877425f1fcbfb5cf2291f1c387cdb2/proofs/oeis-a236417.R1.H2.R1.H2.R1.H1.lean

namespace PartitionCover236417H2H1

open OMA.S_oeis_a236417

private def getZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getZero xs i

private theorem getZero_of_ge (xs : List ℕ) :
    ∀ i, xs.length ≤ i → getZero xs i = 0 := by
  induction xs with
  | nil => intro i _; rfl
  | cons _ xs ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i => exact ih i (by simp only [List.length_cons] at hi; omega)

private def revAcc : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

private theorem revAcc_length (xs acc : List ℕ) :
    (revAcc xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp [revAcc]
  | cons x xs ih =>
    simp only [revAcc, ih (x :: acc), List.length_cons]
    omega

private theorem getZero_revAcc (xs acc : List ℕ) :
    ∀ j, j < xs.length + acc.length →
      getZero (revAcc xs acc) j =
        if j < xs.length then getZero xs (xs.length - 1 - j)
        else getZero acc (j - xs.length) := by
  induction xs generalizing acc with
  | nil =>
    intro j _
    simp [revAcc]
  | cons x xs ih =>
    intro j hj
    simp only [revAcc, List.length_cons] at hj ⊢
    rw [ih (x :: acc) j (by simp only [List.length_cons]; omega)]
    split_ifs with h1 h2
    · have heq : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
      rw [heq]; rfl
    · omega
    · have hjeq : j = xs.length := by omega
      subst hjeq
      have hsub1 : xs.length - xs.length = 0 := Nat.sub_self _
      have hsub2 : xs.length + 1 - 1 - xs.length = 0 := by omega
      rw [hsub1, hsub2]; rfl
    · have hsub : j - xs.length = (j - (xs.length + 1)) + 1 := by omega
      rw [hsub]; rfl

private def zeros : ℕ → List ℕ
  | 0 => []
  | n + 1 => 0 :: zeros n

private theorem zeros_length (n : ℕ) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]

private theorem getZero_zeros (n : ℕ) : ∀ i, getZero (zeros n) i = 0 := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def initDP (N : ℕ) : List ℕ := 1 :: zeros N

private def addPartAux (k : ℕ) : List ℕ → List ℕ → List ℕ
  | [], rev => rev
  | a :: rest, rev => addPartAux k rest ((a + getZero rev k) :: rev)

private def addPart (k : ℕ) (dp : List ℕ) : List ℕ :=
  revAcc (addPartAux k dp []) []

private def dpLoop (P : ℕ → Bool) (N : ℕ) : ℕ → List ℕ
  | 0 => initDP N
  | k + 1 =>
    let prev := dpLoop P N k
    if P (k + 1) then addPart k prev else prev

private def S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

private theorem S_zero (P : ℕ → Bool) (n : ℕ) :
    (S P 0 n).card = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : S P 0 0 = Finset.univ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i hi
      have h1 := x.parts_pos hi
      have h2 := Nat.Partition.le_of_mem_parts hi
      omega
    rw [this, Finset.card_univ, Fintype.card_unique]
  · dsimp only [S]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hne : x.parts ≠ 0 := by
      intro h0
      have := x.parts_sum
      rw [h0] at this
      simp at this
      exact h this.symm
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := x.parts_pos hi
    have h2 := (hx i hi).1
    omega

private theorem S_succ (P : ℕ → Bool) (k n : ℕ) :
    (S P (k + 1) n).card = (S P k n).card +
      if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
    (fun x => (k + 1) ∉ x.parts)]
  congr 1
  · congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hk⟩ i hi
      have h3 := h i hi
      refine ⟨?_, h3.2⟩
      have : i ≠ k + 1 := fun e => hk (e ▸ hi)
      omega
    · intro h
      refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
      have := (h _ hk).1
      omega
  · split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hP, hle⟩ := hc
      refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
        ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hx.1 i (Multiset.mem_of_mem_erase hi)
      · intro x hx y hy h
        have := (Equiv.injective _) h
        exact congrArg Subtype.val this
      · intro y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
            = (k + 1) ::ₘ y.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            rw [hp, Multiset.mem_cons] at hi
            rcases hi with rfl | hi
            · exact ⟨le_rfl, hP⟩
            · exact hy i hi
          · rw [not_not, hp]
            exact Multiset.mem_cons_self _ _
        · exact Equiv.apply_symm_apply _ y
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [not_not] at hk
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

private theorem addPartAux_spec (P : ℕ → Bool) (k : ℕ) (hP : P (k + 1) = true)
    (old rev : List ℕ)
    (hrev : ∀ j < rev.length, getZero rev (rev.length - 1 - j) = (S P (k + 1) j).card)
    (hold : ∀ j < old.length, getZero old j = (S P k (rev.length + j)).card) :
    (addPartAux k old rev).length = rev.length + old.length ∧
    ∀ j < rev.length + old.length,
      getZero (addPartAux k old rev) (rev.length + old.length - 1 - j) = (S P (k + 1) j).card := by
  induction old generalizing rev with
  | nil =>
    exact ⟨by simp [addPartAux], by simpa [addPartAux] using hrev⟩
  | cons a rest ih =>
    simp only [addPartAux, List.length_cons]
    have ha : a = (S P k rev.length).card := by
      have h0 := hold 0 (by simp)
      simpa [getZero] using h0
    have hval : a + getZero rev k = (S P (k + 1) rev.length).card := by
      rw [S_succ P k rev.length, ha]
      congr 1
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hidx : rev.length - 1 - (rev.length - (k + 1)) = k := by omega
        have hprev := hrev (rev.length - (k + 1)) (by omega)
        rwa [hidx] at hprev
      · have hlt : ¬ (k + 1 ≤ rev.length) := by
          intro hle
          apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hP, hle⟩
        exact getZero_of_ge rev k (by omega)
    have hrev' : ∀ j < ((a + getZero rev k) :: rev).length,
        getZero ((a + getZero rev k) :: rev) (((a + getZero rev k) :: rev).length - 1 - j) =
          (S P (k + 1) j).card := by
      intro j hj
      simp only [List.length_cons] at hj ⊢
      by_cases hjeq : j = rev.length
      · subst hjeq
        have h0 : rev.length + 1 - 1 - rev.length = 0 := by omega
        rw [h0]
        exact hval
      · have hlt : j < rev.length := by omega
        have hsucc : rev.length + 1 - 1 - j = (rev.length - 1 - j) + 1 := by omega
        rw [hsucc]
        exact hrev j hlt
    have hold' : ∀ j < rest.length,
        getZero rest j = (S P k (((a + getZero rev k) :: rev).length + j)).card := by
      intro j hj
      simp only [List.length_cons]
      have h1 := hold (j + 1) (by simp only [List.length_cons]; omega)
      have hadd : rev.length + (j + 1) = rev.length + 1 + j := by omega
      rwa [hadd] at h1
    obtain ⟨hlen, hspec⟩ := ih ((a + getZero rev k) :: rev) hrev' hold'
    simp only [List.length_cons] at hlen hspec
    refine ⟨by omega, ?_⟩
    intro j hj
    have heq1 : rev.length + (rest.length + 1) - 1 - j =
        rev.length + 1 + rest.length - 1 - j := by omega
    rw [heq1]
    exact hspec j (by omega)

private theorem dpLoop_spec (P : ℕ → Bool) (N k : ℕ) :
    (dpLoop P N k).length = N + 1 ∧
    ∀ j < N + 1, getZero (dpLoop P N k) j = (S P k j).card := by
  induction k with
  | zero =>
    refine ⟨by simp [dpLoop, initDP, zeros_length], ?_⟩
    intro j _
    rw [S_zero P j]
    cases j with
    | zero => rfl
    | succ j => simp [dpLoop, initDP, getZero, getZero_zeros]
  | succ k ih =>
    obtain ⟨hlen, hspec⟩ := ih
    dsimp only [dpLoop]
    split_ifs with hP
    · have haux := addPartAux_spec P k hP (dpLoop P N k) []
        (fun j hj => by simp at hj)
        (fun j hj => by rw [List.length_nil, Nat.zero_add]; exact hspec j (by omega))
      obtain ⟨halen, haspec⟩ := haux
      simp only [List.length_nil, zero_add, hlen] at halen haspec
      refine ⟨by rw [addPart, revAcc_length, halen]; rfl, ?_⟩
      intro j hj
      rw [addPart, getZero_revAcc _ [] j (by simp [halen, hj])]
      simp only [halen, hj, ↓reduceIte]
      exact haspec j hj
    · refine ⟨hlen, ?_⟩
      intro j hj
      rw [S_succ P k j, hspec j hj]
      have hcond : ¬ ((P (k + 1) && decide (k + 1 ≤ j)) = true) := by
        intro hc
        simp only [Bool.and_eq_true] at hc
        exact hP hc.1
      rw [if_neg hcond, add_zero]

private theorem pt_eq_dp (n N : ℕ) (hn : n ≤ N) :
    pt n = getZero (dpLoop (fun _ => true) N N) n := by
  rw [(dpLoop_spec (fun _ => true) N N).2 n (by omega), pt, ← Finset.card_univ]
  congr 1
  ext x
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
  intro i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans hn

private theorem q_eq_dp (n N : ℕ) (hn : n ≤ N) :
    q n = getZero (dpLoop (fun i => i % 2 == 1) N N) n := by
  rw [(dpLoop_spec (fun i => i % 2 == 1) N N).2 n (by omega), q,
    ← Nat.Partition.card_odds_eq_card_distincts]
  congr 1
  ext x
  simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
  constructor
  · intro h i hi
    exact ⟨(Nat.Partition.le_of_mem_parts hi).trans hn, h i hi⟩
  · intro h i hi
    exact (h i hi).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r_vals :
    r 53 = 324811 ∧ r 71 = 4664213 ∧ r 83 = 23236771 := by
  have hcalc :
      let pt83 := dpLoop (fun _ => true) 83 83
      let q83 := dpLoop (fun i => i % 2 == 1) 83 83
      getZero pt83 53 - getZero q83 53 = 324811 ∧
      getZero pt83 71 - getZero q83 71 = 4664213 ∧
      getZero pt83 83 - getZero q83 83 = 23236771 := by
    decide +kernel
  dsimp only at hcalc
  refine ⟨?_, ?_, ?_⟩
  · rw [r, pt_eq_dp 53 83 (by omega), q_eq_dp 53 83 (by omega)]; exact hcalc.1
  · rw [r, pt_eq_dp 71 83 (by omega), q_eq_dp 71 83 (by omega)]; exact hcalc.2.1
  · rw [r, pt_eq_dp 83 83 (by omega), q_eq_dp 83 83 (by omega)]; exact hcalc.2.2

private theorem special_prime (p : ℕ)
    (hp : p = 23 ∨ p = 43 ∨ p = 53 ∨ p = 71 ∨ p = 83) :
    p.Prime ∧ (r p).Prime := by
  obtain ⟨_, h23, h43⟩ := OMA.R_oeis_a236417_R1_H3_R1.small_primes
  obtain ⟨h53, h71, h83⟩ := r_vals
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, h23⟩
  · exact ⟨by norm_num, h43⟩
  · exact ⟨by norm_num, by rw [h53]; norm_num⟩
  · exact ⟨by norm_num, by rw [h71]; norm_num⟩
  · exact ⟨by norm_num, by rw [h83]; norm_num⟩

/-- Strip at most s prime factors, with multiplicity. -/
private def phi : ℕ → ℕ → ℕ
  | 0, n => n
  | s + 1, n =>
    if n ≤ 1 then n else
    let p := n.minFac
    let m := n / p
    (if p ∣ m then p else p - 1) * phi s m

private theorem phi_eq (s n : ℕ) (hn : n < 2 ^ s) : phi s n = n.totient := by
  induction s generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rfl
  | succ s ih =>
    rw [phi]
    split
    · interval_cases n <;> rfl
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : n / n.minFac < 2 ^ s := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [pow_succ] at hn
        exact hn.trans_le (Nat.mul_le_mul_left _ hp.two_le)
      dsimp only
      rw [ih _ hm]
      split
      next h => exact (Nat.totient_mul_of_prime_of_dvd hp h).symm.trans (congrArg Nat.totient hd)
      next h => exact (Nat.totient_mul_of_prime_of_not_dvd hp h).symm.trans (congrArg Nat.totient hd)

-- Row i holds (x, y, e, p) for n = 753 + 4 * i (0 ≤ i < 188).
private def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [
   (105, 81, 2, 43), (645, 7, 3, 53), (665, 3, 4, 53), (37, 91, 2, 43),
   (69, 175, 1, 43), (53, 45, 3, 43), (37, 185, 1, 43), (109, 21, 4, 71),
   (57, 91, 2, 43), (105, 171, 1, 43), (13, 195, 1, 23), (5, 99, 2, 23),
   (21, 195, 1, 23), (33, 193, 1, 43), (33, 97, 2, 43), (15, 399, 0, 23),
   (57, 95, 2, 43), (65, 189, 1, 43), (15, 405, 0, 23), (85, 93, 2, 53),
   (53, 195, 1, 43), (117, 45, 3, 53), (17, 103, 2, 43), (41, 201, 1, 43),
   (35, 407, 0, 43), (13, 105, 2, 23), (25, 13, 5, 43), (21, 105, 2, 23),
   (33, 13, 5, 43), (41, 207, 1, 43), (861, 3, 1, 43), (85, 99, 2, 53),
   (45, 209, 1, 43), (13, 109, 2, 43), (29, 215, 1, 43), (53, 105, 2, 43),
   (855, 21, 0, 43), (37, 27, 4, 43), (5, 225, 1, 23), (25, 221, 1, 43),
   (45, 217, 1, 43), (33, 221, 1, 43), (25, 7, 6, 43), (37, 111, 2, 43),
   (5, 231, 1, 23), (57, 219, 1, 43), (41, 7, 6, 53), (117, 103, 2, 71),
   (57, 111, 2, 43), (37, 57, 3, 43), (903, 25, 0, 53), (117, 105, 2, 53),
   (831, 65, 0, 71), (105, 215, 1, 53), (57, 57, 3, 43), (37, 117, 2, 43),
   (25, 119, 2, 43), (5, 61, 3, 43), (33, 119, 2, 43), (39, 475, 0, 43),
   (57, 117, 2, 43), (5, 31, 4, 43), (13, 247, 1, 43), (51, 477, 0, 43),
   (29, 245, 1, 43), (51, 481, 0, 53), (141, 219, 1, 71), (55, 483, 0, 43),
   (55, 485, 0, 53), (987, 21, 0, 53), (1023, 5, 0, 53), (45, 31, 4, 53),
   (75, 483, 0, 43), (37, 63, 3, 43), (13, 259, 1, 43), (975, 39, 0, 53),
   (21, 259, 1, 43), (29, 129, 2, 43), (57, 63, 3, 43), (1035, 17, 0, 53),
   (33, 65, 3, 43), (13, 133, 2, 43), (41, 65, 3, 53), (21, 133, 2, 43),
   (17, 67, 3, 53), (63, 515, 0, 53), (65, 129, 2, 53), (35, 533, 0, 53),
   (39, 533, 0, 53), (65, 261, 1, 53), (915, 99, 0, 71), (37, 135, 2, 43),
   (35, 543, 0, 43), (39, 543, 0, 43), (37, 273, 1, 43), (35, 549, 0, 43),
   (57, 135, 2, 43), (51, 545, 0, 53), (25, 35, 4, 43), (5, 143, 2, 43),
   (33, 35, 4, 43), (1107, 25, 0, 71), (45, 279, 1, 43), (1155, 5, 0, 43),
   (15, 577, 0, 53), (63, 555, 0, 43), (25, 9, 6, 43), (165, 127, 2, 83),
   (33, 9, 6, 43), (25, 291, 1, 43), (41, 9, 6, 53), (57, 285, 1, 43),
   (147, 527, 0, 83), (29, 147, 2, 43), (61, 287, 1, 71), (5, 151, 2, 53),
   (105, 139, 2, 71), (141, 135, 2, 71), (5, 305, 1, 43), (25, 301, 1, 53),
   (45, 297, 1, 43), (5, 77, 3, 43), (65, 147, 2, 53), (5, 155, 2, 43),
   (25, 153, 2, 43), (17, 309, 1, 43), (33, 153, 2, 43), (1185, 19, 1, 71),
   (41, 153, 2, 53), (177, 273, 1, 83), (25, 39, 4, 43), (45, 77, 3, 53),
   (33, 39, 4, 43), (45, 155, 2, 53), (35, 627, 0, 43), (39, 627, 0, 43),
   (37, 315, 1, 43), (37, 79, 3, 71), (5, 325, 1, 43), (13, 81, 3, 43),
   (57, 157, 2, 71), (21, 81, 3, 43), (13, 327, 1, 43), (93, 77, 3, 71),
   (21, 327, 1, 43), (93, 155, 2, 71), (35, 651, 0, 43), (39, 651, 0, 43),
   (13, 333, 1, 43), (101, 39, 4, 83), (21, 333, 1, 43), (17, 335, 1, 53),
   (69, 323, 1, 71), (51, 657, 0, 53), (25, 21, 5, 43), (15, 679, 0, 53),
   (33, 21, 5, 43), (13, 171, 2, 43), (35, 675, 0, 43), (21, 171, 2, 43),
   (93, 325, 1, 71), (55, 671, 0, 71), (75, 663, 0, 53), (5, 175, 2, 43),
   (57, 169, 2, 71), (61, 169, 2, 83), (13, 351, 1, 43), (35, 693, 0, 43),
   (21, 351, 1, 43), (53, 43, 4, 83), (117, 329, 1, 83), (147, 645, 0, 71),
   (45, 349, 1, 71), (45, 175, 2, 53), (141, 327, 1, 83), (25, 357, 1, 43),
   (51, 703, 0, 71), (33, 357, 1, 43), (25, 45, 4, 43), (5, 183, 2, 43),
   (33, 45, 4, 43), (77, 175, 2, 71), (5, 369, 1, 43), (39, 723, 0, 53),
   (75, 707, 0, 71), (5, 93, 3, 43), (1455, 21, 0, 71), (105, 349, 1, 83)
  ]

private def valid (i : ℕ) : Bool :=
  let (x, y, e, p) := rows.getD i (0, 0, 0, 0)
  let tx := phi 11 x
  let ty := phi 11 y
  let ty2 := 2 ^ e * ty
  decide (x < 2048 ∧ y < 2048 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧
    x + 2 ^ (e + 1) * y = 753 + 4 * i ∧
    (p = 23 ∨ p = 43 ∨ p = 53 ∨ p = 71 ∨ p = 83) ∧
    ((4 ∣ tx ∧ 24 ∣ ty2 ∧ 12 * p = 6 * tx + ty2 + 12) ∨
     (24 ∣ tx ∧ 4 ∣ ty2 ∧ 12 * p = 6 * ty2 + tx + 12)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 188).all valid = true := by
  decide +kernel

end PartitionCover236417H2H1

theorem OMA.solution : OMA.R_oeis_a236417_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 188 ∧ n = 753 + 4 * i :=
    ⟨(n - 753) / 4, by omega, by omega⟩
  have h := List.all_eq_true.mp PartitionCover236417H2H1.checked i (List.mem_range.mpr hi)
  rcases hrow : PartitionCover236417H2H1.rows.getD i (0, 0, 0, 0) with ⟨x, y, e, p⟩
  unfold PartitionCover236417H2H1.valid at h
  rw [hrow] at h
  obtain ⟨hx2048, hy2048, hx, hy, hn, hp_mem, hcond⟩ := of_decide_eq_true h
  have htx : PartitionCover236417H2H1.phi 11 x = x.totient :=
    PartitionCover236417H2H1.phi_eq 11 x (by omega)
  have hty : PartitionCover236417H2H1.phi 11 y = y.totient :=
    PartitionCover236417H2H1.phi_eq 11 y (by omega)
  rw [htx, hty] at hcond
  obtain ⟨hp_prime, hr_prime⟩ := PartitionCover236417H2H1.special_prime p hp_mem
  exact ⟨x, y, e, p, hx, hy, hn, hp_prime, hr_prime, hcond⟩
