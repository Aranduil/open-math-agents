import OMAReductions.R_oeis_a234567_R1_H3_R1_H1_R1

-- Proof of oeis-a234567.R1.H3.R1.H1.R1.H2:
-- Every n in (3000, 3500] is covered by the single prime p = 1297 alone.
-- Reuses PartitionDigits (Kronecker substitution for P 1296) and CoverPrime (Lucas primality
-- certificate for P 1296) from proofs/oeis-a234567.R1.H1.lean (credit: @Coglizer, @prathameshnium,
-- @kimihiro64, @i-kacba), and the prime-factor totient witness verifier from
-- proofs/oeis-a234567.R1.H2.lean (credit: @Coglizer, @physbuzz).

namespace PartitionDigits

open PowerSeries PowerSeries.WithPiTopology

/-- `(-1)^j`. -/
def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/- Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/- The pentagonal series, truncated and evaluated -/

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

lemma eval_trunc (N : ℕ) (x : ℤ) :
    (trunc (N + 1) (pentagonalSeries ℤ)).eval x =
      ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/- Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/- The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (OMA.S_oeis_a234567.P n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [OMA.S_oeis_a234567.P, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

/-- A crude bound: a partition is determined by its part counts. -/
lemma pn_le (n : ℕ) : OMA.S_oeis_a234567.P n ≤ 2 ^ (n + n - 1) := by
  have h1 : OMA.S_oeis_a234567.P n = (Finset.univ : Finset n.Partition).card := by
    simp [OMA.S_oeis_a234567.P]
  have h2 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset n.Partition))
    (t := (Finset.Icc 1 n).finsuppAntidiag n) Nat.Partition.toFinsuppAntidiag
    (fun p _ => Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    ((Nat.Partition.toFinsuppAntidiag_injective n).injOn)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.card_Icc, Nat.add_sub_cancel] at h2
  rw [h1]
  exact h2.trans (Nat.choose_le_two_pow _ _)

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (OMA.S_oeis_a234567.P i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

/- The computation -/

/-- Newton iteration for an inverse modulo `b ^ m`, doubling `m` up to `N + 1`. -/
def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

/-- The degree. -/
def N0 : ℕ := 1296

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 29

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 2592

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 11 1 1

/-- Everything the kernel checks. -/
def cert : Bool :=
  decide (0 ≤ xinv) && decide (xinv < BB) && decide (Ev * xinv % BB = 1)

theorem cert_true : cert = true := by
  decide +kernel

lemma bb_pos : 1 < bb := by decide +kernel

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h

theorem partition_digit (k : ℕ) (hk : k ≤ 1296) :
    OMA.S_oeis_a234567.P k = xinv.toNat / bb ^ k % bb := by
  have hc := cert_true
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  set xn := xinv.toNat with hxn
  have hx : (xn : ℤ) = xinv := Int.toNat_of_nonneg h0
  have hb : (0 : ℤ) < bb := by exact_mod_cast (show 0 < bb by have := bb_pos; omega)
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB, Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  -- the digits of `P(bb)` are the partition numbers
  have hd : ∀ i < N0 + 1,
      0 ≤ (OMA.S_oeis_a234567.P i : ℤ) ∧ (OMA.S_oeis_a234567.P i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : 2 ^ (i + i - 1) < bb := by
      have he : i + i - 1 < 2592 := by
        simp only [N0] at hi
        omega
      exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) he
    exact_mod_cast (pn_le i).trans_lt hlt
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (bb : ℤ) hb (N0 + 1) (fun i => (OMA.S_oeis_a234567.P i : ℤ)) hd
  set Pb := ∑ i ∈ Finset.range (N0 + 1), (OMA.S_oeis_a234567.P i : ℤ) * (bb : ℤ) ^ i with hPb
  -- `P(bb) * E(bb) ≡ 1` and `E(bb) * xinv ≡ 1`, so `P(bb) ≡ xinv`
  have e1 : Pb * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB, Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2, Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : Pb ≡ xinv [ZMOD BB] := by
    calc Pb = Pb * 1 := (mul_one _).symm
      _ ≡ Pb * (Ev * xinv) [ZMOD BB] := (e2.mul_left Pb).symm
      _ = (Pb * Ev) * xinv := by ring
      _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
      _ = xinv := one_mul _
  have hPx : Pb = xinv := by
    have h := e3
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt g0 (hBB ▸ g1), Int.emod_eq_of_lt h0 h1] at h
  -- read off digit `k`
  have hk' : k < N0 + 1 := by simp only [N0]; omega
  have hdig := g2 k hk'
  rw [hPx, ← hx] at hdig
  have hnat : OMA.S_oeis_a234567.P k = xn / bb ^ k % bb := by
    have : ((xn / bb ^ k % bb : ℕ) : ℤ) = (OMA.S_oeis_a234567.P k : ℤ) := by
      push_cast
      exact hdig
    exact_mod_cast this.symm
  exact hnat

theorem value1297 : OMA.S_oeis_a234567.P 1296 = 1398703012615213588677365804960180341 := by
  rw [partition_digit 1296 (by decide)]
  decide +kernel

end PartitionDigits

namespace CoverPrime

-- Lucas certificate helpers adapted from @kimihiro64, with credit to @i-kacba.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350132.R1.H1.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a253176.R1.lean

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor445219909 : Nat.Prime 445219909 := by
  apply primePacked 445219909 6 [2, 2, 3, 7, 47, 112771] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor4452199091 : Nat.Prime 4452199091 := by
  apply primePacked 4452199091 2 [2, 5, 445219909] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact factor445219909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor52453913 : Nat.Prime 52453913 := by
  apply primePacked 52453913 3 [2, 2, 2, 7, 7, 133811] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor104489153 : Nat.Prime 104489153 := by
  apply primePacked 104489153 3 [2, 2, 2, 2, 2, 2, 157, 10399] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor71163550392719465977 : Nat.Prime 71163550392719465977 := by
  apply primePacked 71163550392719465977 10 [2, 2, 2, 3, 541, 52453913, 104489153] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor52453913
    · exact factor104489153
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem prime1297 : Nat.Prime 1398703012615213588677365804960180341 := by
  apply primePacked 1398703012615213588677365804960180341 6 [2, 2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor4452199091
    · exact factor71163550392719465977
  · decide +kernel
  · decide +kernel

end CoverPrime

namespace OMA.TotientCover

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | k + 1, d => if n < d * d then true else (n % d != 0) && trial n k (d + 1)

private theorem trial_sound {n k d : ℕ} (h : trial n k d = true) :
    ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction k generalizing d with
  | zero =>
    have ht : n.sqrt < d := Nat.sqrt_lt.mpr (by simpa [trial] using h)
    intro m hm hs; omega
  | succ k ih =>
    intro m hm hs
    by_cases hd : n < d * d
    · have := Nat.sqrt_lt.mpr hd
      omega
    · simp only [trial, if_neg hd, Bool.and_eq_true, bne_iff_ne] at h
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact fun hn => h.1 (Nat.mod_eq_zero_of_dvd hn)
      · exact ih h.2 _ hlt hs

private def test (n : ℕ) := decide (2 ≤ n) && trial n 26 2

private theorem prime_of_test {n : ℕ} (h : test n = true) : n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, trial_sound h.2⟩

private def evalFactors : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let v := evalFactors ps
    (p * v.1, (if v.1 % p = 0 then p else p - 1) * v.2)

private theorem eval_sound {ps : List ℕ} (h : ps.all test = true) :
    (evalFactors ps).1.totient = (evalFactors ps).2 := by
  induction ps with
  | nil => simp [evalFactors]
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := prime_of_test h.1
    simp only [evalFactors]
    by_cases hd : (evalFactors ps).1 % p = 0
    · rw [if_pos hd, Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd), ih h.2]
    · rw [if_neg hd,
        Nat.totient_mul_of_prime_of_not_dvd hp (fun hdiv => hd (Nat.mod_eq_zero_of_dvd hdiv)),
        ih h.2]

private def Covered (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧ k.totient + m.totient / 2 + 1 = 1297

private abbrev Witness := List ℕ × List ℕ

private def check (n : ℕ) (w : Witness) : Bool :=
  let u := evalFactors w.1
  let v := evalFactors w.2
  decide (0 < u.1 ∧ 3 ≤ v.1 ∧ u.1 + v.1 = n ∧ u.2 + v.2 / 2 + 1 = 1297) &&
    w.1.all test && w.2.all test

private theorem of_check {n : ℕ} {w : Witness} (h : check n w = true) : Covered n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlo, hm, hs, hval⟩, h₁⟩, h₂⟩ := h
  refine ⟨(evalFactors w.1).1, (evalFactors w.2).1, hlo, hm, hs, ?_⟩
  rw [eval_sound h₁, eval_sound h₂]
  exact hval

private def Segment (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n < hi → Covered n

private theorem fromTable (lo len : ℕ) (w : Array Witness)
    (ok : ∀ i : Fin len, check (lo + i.val) (w[i.val]?.getD ([], [])) = true) :
    Segment lo (lo + len) := by
  intro n hl hu
  have hi : n - lo < len := by omega
  have h := of_check (ok ⟨n - lo, hi⟩)
  simpa only [Fin.val_mk, Nat.add_sub_of_le hl] using h

private theorem join {a b c : ℕ} (hl : Segment a b) (hr : Segment b c) : Segment a c := by
  intro n hn hc
  by_cases h : n < b
  · exact hl _ hn h
  · exact hr _ (by omega) hc

private def w3001 : Array Witness := #[([2,5,7,11], [23,97]), ([3,13,19], [7,17,19]), ([2,5,13], [13,13,17]), ([3,17,19], [5,11,37]), ([2,2,2,2,2,67], [3,7,41]), ([3,3,13,13], [3,3,3,5,11]), ([3,7,83], [2,2,2,2,79]), ([2,2,23,29], [2,2,5,17]), ([2,7,7,19], [31,37]), ([2,2,2,2,13,13], [2,3,3,17]), ([29,37], [2,3,17,19]), ([13,29], [5,17,31]), ([2,2,5,7], [13,13,17]), ([2,2,2,2,2,2,37], [2,17,19]), ([2,2,2,2,2,31], [7,17,17]), ([2,2,2,2,13,13], [2,2,2,3,13]), ([2,2,2,2,3,3], [13,13,17]), ([3,19,29], [3,5,7,13]), ([2,29,43], [3,5,5,7]), ([3,5,53], [5,5,89]), ([2,2,19,31], [5,7,19]), ([2,17,79], [2,2,2,2,3,7]), ([3,3,3,5,17], [2,2,2,7,13]), ([3,3,3,7,11], [3,3,3,5,7]), ([5,7,43], [2,2,2,2,5,19]), ([37], [7,7,61]), ([3,17,37], [2,2,3,5,19]), ([2,11,127], [2,3,3,13]), ([2,2,3,13], [13,13,17]), ([3,3,5,43], [3,5,73]), ([2,2,2,7,7,7], [7,41]), ([3,3,3,5,11], [7,13,17]), ([7,13,13], [2,5,5,37]), ([5,11,19], [3,3,13,17]), ([3,3,5,5,11], [2,2,2,2,5,7]), ([2,2,13,53], [2,2,2,5,7]), ([31,37], [2,3,3,3,5,7]), ([3,7,37], [7,17,19]), ([2,2,2,17,19], [5,7,13]), ([2,2,2,2,13,13], [2,2,2,2,3,7]), ([3,5,5,5,7], [2,2,2,2,2,13]), ([3,3,3,3,17], [3,3,5,37]), ([2,2,2,2,11,17], [3,17]), ([2,2,13,53], [2,2,2,2,2,3,3]), ([3,5,5,31], [2,2,2,2,3,3,5]), ([3,19], [7,7,61]), ([3,3,3,3,5,5], [2,7,73]), ([2,13,103], [2,5,37]), ([19,61], [2,3,3,3,5,7]), ([3,3,37], [11,13,19])]
set_option maxRecDepth 5000 in
private theorem b3001 : Segment 3001 3051 := fromTable 3001 50 w3001 (by decide +kernel)
private def w3051 : Array Witness := #[([3,3,5,5,11], [2,2,2,2,2,2,3,3]), ([2,2,23,29], [2,2,2,2,2,2,2,3]), ([2,2,3,3,5], [13,13,17]), ([2,2,2,2,2,71], [2,17,23]), ([3,3,3,5,17], [2,2,2,5,19]), ([2,2,2,2,11,17], [2,2,2,2,2,2]), ([3,17,37], [2,3,3,5,13]), ([7,97], [3,13,61]), ([7,11,19], [2,2,3,7,19]), ([2,2,2,2,11,17], [2,2,17]), ([3,3,3,3,5,5], [2,2,7,37]), ([5,5,13], [7,17,23]), ([3,19,31], [2,2,2,2,3,3,3,3]), ([2,2,2,2,13,13], [2,2,2,3,3,5]), ([2,3,3,7,7], [37,59]), ([2,29,43], [2,2,11,13]), ([3,5,5,5,7], [2,13,17]), ([3,3,3,13], [11,13,19]), ([2,2,2,7,7,7], [5,5,13]), ([5,7,19], [5,13,37]), ([2,31,37], [3,7,37]), ([2,2,2,2,11,17], [2,2,2,2,5]), ([3,5,5,5,7], [2,2,2,2,2,2,7]), ([5,7,31], [3,3,13,17]), ([13,67], [2,2,19,29]), ([2,2,23,29], [2,2,2,3,17]), ([2,17,31], [7,17,17]), ([2,2,2,2,2,2,2,19], [2,17,19]), ([5,13,23], [2,2,2,2,3,3,11]), ([3,3,7,13], [7,17,19]), ([3,3,13,17], [2,2,3,7,13]), ([5,7,29], [3,13,53]), ([2,3,5,7], [13,13,17]), ([3,7,67], [3,13,43]), ([2,2,2,11,31], [3,7,17]), ([3,3,7,17], [5,13,31]), ([3,3,5,5,11], [2,2,3,3,17]), ([2,2,2,2,11,17], [2,2,2,2,2,3]), ([3,3,3,3,5,5], [2,2,2,7,19]), ([3,3,3,7,7], [3,19,31]), ([2,5,5,37], [17,73]), ([2,2,13,53], [2,2,2,2,3,7]), ([7,137], [2,11,97]), ([2,2,2,2,13,13], [2,3,5,13]), ([3,5,5,29], [2,2,2,5,23]), ([3,3,13,13], [3,3,5,5,7]), ([3,19,31], [2,5,7,19]), ([3,3,3,17], [7,13,29]), ([3,3,5,5,11], [2,2,2,2,3,13]), ([3,3,3,5,11], [5,17,19])]
set_option maxRecDepth 5000 in
private theorem b3051 : Segment 3051 3101 := fromTable 3051 50 w3051 (by decide +kernel)
private def w3101 : Array Witness := #[([3,5,5,5,7], [2,2,7,17]), ([3,3,7,23], [3,19,29]), ([2,2,2,2,7,23], [17,31]), ([19,29], [3,23,37]), ([3,5,5,31], [2,2,3,5,13]), ([3,3,7,17], [5,11,37]), ([2,2,2,13,23], [5,11,13]), ([7,37], [7,11,37]), ([3,19,29], [2,2,2,2,7,13]), ([2,29,43], [2,2,2,7,11]), ([19,43], [2,31,37]), ([2,2,2,2,11,17], [2,2,2,3,5]), ([2,31,37], [3,3,7,13]), ([2,29,41], [2,2,2,2,2,23]), ([2,2,2,2,2,2,31], [3,13,29]), ([3,7,19], [11,13,19]), ([2,2,5,53], [11,11,17]), ([2,31,41], [2,2,2,2,2,2,3,3]), ([3,3,7,29], [2,2,17,19]), ([2,2,2,2,2,67], [2,2,2,2,61]), ([2,2,2,2,11,13], [7,7,17]), ([3,3,5,5,7], [7,13,17]), ([2,2,17,31], [5,7,29]), ([2,2,2,2,13,13], [2,2,3,5,7]), ([17,61], [2,2,2,3,3,29]), ([3,3,7,23], [3,13,43]), ([3,7,7,13], [2,2,2,2,2,2,19]), ([17,31], [3,3,17,17]), ([2,2,2,7,7,7], [5,7,11]), ([3,5,7,23], [5,11,13]), ([2,2,3,3,5,5], [23,97]), ([3,3,3,3,17], [3,3,3,5,13]), ([2,7,7,31], [5,19]), ([13,41], [3,3,17,17]), ([3,19,31], [2,2,2,3,3,19]), ([2,2,2,2,2,67], [2,2,2,2,2,31]), ([2,19,61], [3,3,7,13]), ([3,19,23], [3,3,7,29]), ([2,2,2,17,19], [3,5,37]), ([2,2,7,107], [2,2,2,2,3,3]), ([3,3,3,59], [2,2,3,3,43]), ([379], [3,3,307]), ([3,3,3,7,11], [2,2,2,7,19]), ([2,2,2,11,31], [2,2,2,2,2,13]), ([3,5,5,5,7], [2,2,2,5,13]), ([3,13,19], [5,13,37]), ([3,3,5,5,11], [2,2,2,2,2,3,7]), ([2,2,23,29], [2,2,2,2,2,3,5]), ([3,17,31], [2,2,2,2,2,7,7]), ([3,3,5,41], [3,3,5,29])]
set_option maxRecDepth 5000 in
private theorem b3101 : Segment 3101 3151 := fromTable 3101 50 w3101 (by decide +kernel)
private def w3151 : Array Witness := #[([3,3,5,43], [2,2,2,2,2,2,19]), ([2,2,7,107], [2,2,3,13]), ([2,11,73], [7,13,17]), ([3,3,37], [7,13,31]), ([2,7,7,31], [3,3,13]), ([2,2,2,271], [2,2,13,19]), ([3,13,43], [2,2,2,5,37]), ([5,157], [3,7,113]), ([3,3,13,17], [2,3,3,5,13]), ([2,2,2,2,2,2,2,19], [2,2,2,7,13]), ([13,61], [2,2,2,2,2,2,37]), ([2,2,17,37], [2,17,19]), ([2,2,2,7,53], [3,5,13]), ([3,7,59], [5,5,7,11]), ([3,5,5,31], [2,2,2,3,5,7]), ([3,5,7,7], [11,13,17]), ([2,2,2,11,13], [7,17,17]), ([3,7,61], [3,17,37]), ([2,2,2,17,19], [3,3,5,13]), ([2,2,2,11,31], [2,13,17]), ([3,19,31], [2,2,3,3,3,13]), ([3,3,3,13], [7,13,31]), ([2,2,2,7,7,7], [3,11,13]), ([3,3,5,7,7], [3,17,19]), ([2,2,19,31], [3,3,7,13]), ([2,2,2,11,31], [2,2,2,2,2,2,7]), ([3,3,11,19], [2,2,2,2,3,3,3,3]), ([3,5,7,11], [7,17,17]), ([2,13,29], [5,5,97]), ([2,2,7,103], [2,2,2,37]), ([2,5,11,13], [17,103]), ([3,3,37], [7,11,37]), ([3,3,3,5,17], [2,2,2,3,37]), ([2,7,7,31], [2,73]), ([3,5,5,5,7], [2,2,2,2,5,7]), ([3,3,3,31], [3,3,3,3,29]), ([3,13,37], [2,2,2,2,109]), ([13,53], [3,7,7,17]), ([3,3,5,5,11], [2,3,7,17]), ([3,3,5,5,7], [5,17,19]), ([3,3,11,17], [2,2,13,29]), ([2,2,2,17,19], [2,2,2,2,2,19]), ([3,3,13,13], [2,2,2,11,19]), ([3,5,37], [7,13,29]), ([3,3,5,5,11], [2,2,2,2,3,3,5]), ([2,17,71], [2,17,23]), ([3,13,43], [2,2,2,2,5,19]), ([3,13,31], [3,3,13,17]), ([2,2,2,2,2,37], [5,13,31]), ([3,3,3,13], [7,11,37])]
set_option maxRecDepth 5000 in
private theorem b3151 : Segment 3151 3201 := fromTable 3151 50 w3151 (by decide +kernel)
private def w3201 : Array Witness := #[([3,5,5,5,7], [2,2,2,2,2,2,3,3]), ([3,5,31], [7,17,23]), ([3,7,7,13], [2,2,17,19]), ([2,2,2,2,2,2,2,2,2,2,2], [2,2,17,17]), ([3,3,3,5,17], [2,5,7,13]), ([3,3,3,5,7], [7,17,19]), ([3,3,3,5,17], [2,2,2,2,3,19]), ([2,13,101], [2,3,97]), ([2,2,2,7,7,7], [3,5,31]), ([5,7,13], [5,19,29]), ([2,13,19], [11,13,19]), ([17,37], [3,3,7,41]), ([3,3,3,5,17], [2,3,3,3,17]), ([3,3,3,17], [5,19,29]), ([2,2,2,2,7,7], [11,13,17]), ([2,2,7,101], [2,2,97]), ([2,29,37], [3,3,7,17]), ([7,7,17], [3,3,5,53]), ([2,2,2,11,19], [7,13,17]), ([3,7,19], [7,13,31]), ([3,3,5,41], [2,2,2,2,2,43]), ([3,19,23], [3,7,7,13]), ([2,13,37], [7,17,19]), ([3,3,5,13], [7,13,29]), ([7,7,19], [2,31,37]), ([3,3,3,3,5], [7,13,31]), ([2,7,7,29], [5,7,11]), ([2,7,7,31], [2,5,19]), ([3,3,13,13], [2,2,7,61]), ([5,13,19], [3,5,7,19]), ([3,3,3,5,17], [2,2,2,3,3,13]), ([3,3,5,11], [7,17,23]), ([2,2,2,2,31], [7,17,23]), ([3,7,67], [3,3,7,29]), ([2,2,2,2,2,7,13], [17,19]), ([3,7], [5,643]), ([3,5,5,5,7], [2,2,3,3,17]), ([2,29,43], [2,2,2,3,31]), ([2,2,2,7,7,7], [3,3,5,11]), ([3,3,3,3,11], [3,3,3,3,29]), ([2,29,37], [3,5,73]), ([19,29], [3,3,13,23]), ([2,2,7,29], [11,13,17]), ([3,17,19], [5,5,7,13]), ([2,2,2,2,2,2,3,3,3], [37,41]), ([3,19,23], [3,3,5,43]), ([2,2,2,2,2,19], [7,13,29]), ([3,3,3,7], [7,19,23]), ([3,5,5,5,7], [2,2,2,2,3,13]), ([5,7,13], [5,13,43])]
set_option maxRecDepth 5000 in
private theorem b3201 : Segment 3201 3251 := fromTable 3201 50 w3201 (by decide +kernel)
private def w3251 : Array Witness := #[([3,3,11,17], [2,2,2,2,2,7,7]), ([3,7,59], [3,11,61]), ([2,2,2,13,23], [3,7,41]), ([2,7,7,31], [2,2,2,3,3,3]), ([3,3,5,5,11], [2,2,3,5,13]), ([2,31,37], [2,13,37]), ([3,3,13,13], [2,2,2,7,31]), ([3,11,37], [3,7,97]), ([23,37], [2,2,2,7,43]), ([3,3,5,19], [5,13,37]), ([2,19,23], [7,11,31]), ([3,5,5,7], [7,17,23]), ([2,2,2,13,17], [5,13,23]), ([2,2,2,2,2,2,2,5,5], [2,2,2,2,2,2]), ([3,13,41], [2,7,7,17]), ([2,7,7,31], [2,2,3,19]), ([3,3,5,47], [2,2,2,2,2,2,2,3,3]), ([2,2,2,2,2,2,2,5,5], [2,2,17]), ([2,2,2,7,7,7], [3,5,5,7]), ([3,7,61], [3,3,13,17]), ([2,7,7,29], [3,11,13]), ([2,7,7,31], [2,3,3,13]), ([7,13,13], [2,5,11,19]), ([3,7,29], [5,13,41]), ([2,2,19,29], [3,3,7,17]), ([3,7,7,13], [3,5,7,13]), ([2,2,7,59], [5,5,5,13]), ([3,3,37], [5,19,31]), ([3,5,5,29], [2,2,2,2,3,23]), ([2,2,2,2,2,2,2,5,5], [2,2,2,2,5]), ([5,7,43], [2,2,2,2,3,37]), ([3,3,5,31], [3,17,37]), ([3,3,7,29], [2,2,2,2,7,13]), ([5,7,19], [3,3,3,97]), ([3,3,11,19], [2,2,3,3,3,13]), ([2,2,2,2,2,2,37], [2,3,3,3,17]), ([2,2,2,11,19], [5,17,19]), ([2,2,2,11,29], [2,2,2,2,2,23]), ([2,2,2,2,2,2,31], [3,3,5,29]), ([3,5,5,11], [5,17,29]), ([2,2,2,2,7,23], [5,11,13]), ([2,2,2,2,2,67], [2,2,7,41]), ([2,17,37], [5,11,37]), ([2,7,193], [2,2,2,2,37]), ([5,13,23], [2,2,2,3,3,5,5]), ([2,2,2,2,2,2,2,5,5], [2,2,2,2,2,3]), ([3,5,5,5,7], [2,2,2,2,2,3,7]), ([2,29,41], [2,2,2,5,23]), ([17,61], [2,3,13,29]), ([3,3,5,43], [3,5,7,13])]
set_option maxRecDepth 5000 in
private theorem b3251 : Segment 3251 3301 := fromTable 3251 50 w3251 (by decide +kernel)
private def w3301 : Array Witness := #[([2,2,19,31], [3,3,3,5,7]), ([2,2,2,2,2,2,2,5,5], [2,3,17]), ([3,3,3,5,17], [2,2,2,2,3,3,7]), ([2,2,2,11,31], [2,2,2,2,2,2,3,3]), ([3,3,5,47], [2,5,7,17]), ([3,3,7,19], [3,19,37]), ([3,3,11,17], [2,2,2,7,29]), ([2,7,7,31], [2,3,3,3,5]), ([2,2,11,13], [7,17,23]), ([3,5,37], [5,19,29]), ([2,7,41], [7,17,23]), ([2,2,2,17,19], [2,2,2,7,13]), ([2,2,2,2,5,31], [7,7,17]), ([2,29,37], [2,2,2,2,73]), ([3,3,5,5,11], [2,2,2,3,5,7]), ([2,2,2,7,7,7], [2,2,11,13]), ([2,17,43], [5,7,53]), ([2,2,19,31], [2,13,37]), ([3,13,41], [2,2,2,5,43]), ([2,2,2,2,2,2,2,5,5], [2,2,2,3,5]), ([3,3,3,3,5,5], [2,2,2,2,3,3,3,3]), ([2,31,41], [2,2,3,5,13]), ([2,2,5,5,13], [7,17,17]), ([3,3,3,3,3,5], [3,19,37]), ([2,7,7,19], [7,11,19]), ([11,61], [3,3,5,59]), ([2,2,17,19], [5,11,37]), ([7,7,13], [3,3,13,23]), ([5,7,43], [2,2,2,2,2,3,19]), ([5,37], [5,17,37]), ([2,2,2,2,5,41], [3,17]), ([2,2,2,2,2,2,2,17], [2,2,17,17]), ([3,7,89], [2,2,2,3,61]), ([2,2,2,11,29], [2,17,23]), ([2,13,79], [3,7,61]), ([3,3,3,29], [3,23,37]), ([2,7,7,29], [3,3,5,11]), ([2,7,7,29], [2,2,2,2,31]), ([3,5,5,5,7], [2,3,7,17]), ([5,11,19], [3,3,3,5,17]), ([2,2,2,2,2,3,19], [37,41]), ([2,2,2,2,2,2,2,19], [2,5,7,13]), ([5,13,23], [2,2,2,3,7,11]), ([5,13,13], [3,7,7,17]), ([3,5,5,5,7], [2,2,2,2,3,3,5]), ([3,3,7,17], [5,5,7,13]), ([3,3,7,29], [2,2,2,2,5,19]), ([3,3,3,7,7], [3,3,3,3,5,5]), ([3,3,11,17], [2,7,7,17]), ([2,2,2,2,2,2,2,19], [2,3,3,3,17])]
set_option maxRecDepth 5000 in
private theorem b3301 : Segment 3301 3351 := fromTable 3301 50 w3301 (by decide +kernel)
private def w3351 : Array Witness := #[([2,2,2,7,31], [5,17,19]), ([13,29], [5,5,7,17]), ([7,11,19], [2,3,3,3,5,7]), ([3,11,29], [3,17,47]), ([3,3,3,3,5,5], [2,5,7,19]), ([2,2,11,53], [2,2,2,2,2,2,2,2,2,2]), ([2,2,5,31], [7,17,23]), ([2,31,37], [2,2,2,7,19]), ([2,3,89], [5,5,113]), ([2,2,2,7,7,7], [2,2,2,7,11]), ([7,7,17], [2,2,2,2,2,79]), ([2,29,37], [2,2,2,2,2,2,19]), ([3,3,11,19], [2,3,13,19]), ([2,2,2,7,7,7], [2,2,5,31]), ([2,2,2,3,3,3,3], [11,13,19]), ([2,5,307], [2,2,2,37]), ([2,7,13,13], [7,11,13]), ([7,7,17], [3,5,13,13]), ([7,11,13], [2,2,2,2,2,2,37]), ([3,5,7,7], [5,17,31]), ([2,2,2,2,2,7,13], [3,3,3,17]), ([3,3,3,3,17], [3,5,7,19]), ([2,3,3,3,3,11], [37,43]), ([3,3,7], [7,11,43]), ([3,3,3,7,11], [2,2,2,2,3,3,3,3]), ([2,2,2,2,2,2,37], [2,2,2,2,3,3,7]), ([2,2,2,7,43], [3,17,19]), ([3,17,19], [3,11,73]), ([2,2,5,37], [7,13,29]), ([3,5,7,13], [5,13,31]), ([3,19,29], [2,2,2,2,2,2,3,3,3]), ([19,31], [3,7,7,19]), ([2,2,3,3,3,3], [7,19,23]), ([3,3,5,31], [3,3,13,17]), ([2,37], [7,11,43]), ([2,13,97], [2,2,2,2,2,3,3,3]), ([3,3,3,5,17], [2,2,3,7,13]), ([13,37], [3,3,17,19]), ([2,13,29], [5,17,31]), ([3,5,7,23], [3,5,5,13]), ([3,7,7,13], [2,2,2,5,37]), ([2,2,19,31], [2,2,7,37]), ([3,3,11,19], [2,2,2,3,3,3,7]), ([2,2,2,7,7,7], [2,5,5,13]), ([2,7,17], [7,11,41]), ([2,2,13,47], [2,2,2,7,17]), ([7,11,17], [2,2,2,3,3,29]), ([2,2,11,61], [2,3,7,17]), ([2,2,2,2,7,17], [5,13,23]), ([2,2,2,11,31], [2,2,2,2,2,3,7])]
set_option maxRecDepth 5000 in
private theorem b3351 : Segment 3351 3401 := fromTable 3351 50 w3351 (by decide +kernel)
private def w3401 : Array Witness := #[([2,2,3,3,19], [11,13,19]), ([3,3,3,7,7], [3,3,3,7,11]), ([2,2,2,2,2,19], [5,13,43]), ([17,37], [3,5,5,37]), ([3,5,5,5,7], [2,2,3,5,13]), ([2,13,101], [2,2,3,5,13]), ([3,5,7,23], [2,2,2,2,2,31]), ([3,3,7,17], [3,19,41]), ([3,3,3,7,11], [2,5,7,19]), ([3,3,5,19], [5,7,73]), ([2,2,5,7,7], [11,13,17]), ([3,7,17], [5,13,47]), ([2,2,17,31], [3,3,5,29]), ([3,5,5,19], [3,3,13,17]), ([7,13,13], [2,2,2,3,3,31]), ([2,7,7,29], [2,7,41]), ([2,7,13,17], [17,19]), ([3,7,13], [5,17,37]), ([2,3,3,3,13], [11,13,19]), ([3,3,7,19], [3,3,13,19]), ([3,3,13,13], [2,2,5,5,19]), ([2,17,67], [2,2,2,11,13]), ([2,2,2,5,5,7], [7,17,17]), ([2,29,43], [2,3,5,31]), ([2,3,19], [7,11,43]), ([2,2,17,37], [2,5,7,13]), ([2,2,2,2,2,2,2,2,2,5], [3,17,17]), ([2,2,17,37], [2,2,2,2,3,19]), ([3,3,3,3,5,5], [2,2,3,3,3,13]), ([3,5,19], [5,17,37]), ([3,7,7,13], [2,2,2,2,5,19]), ([3,5,73], [3,19,41]), ([2,2,2,5,5,13], [7,7,17]), ([2,2,17,37], [2,3,3,3,17]), ([3,3,3,5,17], [2,2,3,5,19]), ([2,2,5,151], [2,2,2,2,2,13]), ([2,3,3,3,7], [7,19,23]), ([3,3,3,3,3,5], [3,3,13,19]), ([2,13,19], [5,19,31]), ([2,2,2,2,2,2,2,19], [2,2,2,2,3,3,7]), ([2,2,2,37], [5,17,37]), ([2,2,2,11,31], [2,3,7,17]), ([5,7,43], [2,3,17,19]), ([2,2,2,7,7,7], [2,2,5,5,7]), ([5,13,23], [2,3,5,5,13]), ([2,2,2,13,23], [2,17,31]), ([2,2,5,5,19], [7,13,17]), ([2,2,2,17,19], [2,2,2,2,2,3,3,3]), ([2,2,2,2,19], [5,17,37]), ([3,5,11,13], [3,3,5,29])]
set_option maxRecDepth 5000 in
private theorem b3401 : Segment 3401 3451 := fromTable 3401 50 w3401 (by decide +kernel)
private def w3451 : Array Witness := #[([2,7,11,17], [7,7,17]), ([2,2,17,37], [2,2,2,3,3,13]), ([2,5,11,13], [7,17,17]), ([7,97], [3,5,5,37]), ([2,3,17,19], [37,41]), ([3,3,3,37], [3,3,3,7,13]), ([2,2,5,5,31], [3,7,17]), ([2,7,7,29], [2,2,2,7,11]), ([2,7,7,13], [5,19,23]), ([3,3,5,7], [5,17,37]), ([2,2,2,2,2,2,2,2,3,3], [13,89]), ([2,7,7,29], [2,2,5,31]), ([2,2,2,2,2,2,2], [5,23,29]), ([2,2,2,5,5,17], [2,2,2,2,2,2]), ([3,5,5,5,7], [2,2,2,3,5,7]), ([2,5,5,61], [2,2,2,2,2,13]), ([2,2,2,2,2,7,13], [3,5,37]), ([2,2,2,5,5,17], [2,2,17]), ([3,5,7,23], [2,17,31]), ([2,7,199], [2,2,3,3,19]), ([2,5,5,5,13], [13,17]), ([2,2,2,11,29], [2,2,2,5,23]), ([2,2,3,3,3,7], [11,13,19]), ([3,3,3,5,11], [3,3,13,17]), ([5,13,23], [2,2,3,3,5,11]), ([2,2,2,7,7,7], [2,2,3,61]), ([3,3,11,19], [2,2,3,7,19]), ([2,2,2,2,2,2,37], [2,3,5,37]), ([3,17,29], [2,2,2,2,5,5,5]), ([2,2,2,5,5,17], [2,2,2,2,5]), ([2,2,2,3,31], [7,17,23]), ([2,29,41], [2,2,2,2,3,23]), ([3,3,3,7,11], [2,2,3,3,3,13]), ([2,29,43], [2,3,3,5,11]), ([2,2,3,3,67], [29,37]), ([2,2,2,2,2,59], [2,17,47]), ([2,3,3,37], [7,13,31]), ([2,2,2,7,7,7], [2,2,2,3,31]), ([3,19,29], [2,2,3,3,3,17]), ([2,17,73], [2,2,2,2,3,3,7]), ([2,2,2,2,2,2,19], [5,5,7,13]), ([2,7,7,29], [2,5,5,13]), ([2,2,2,2,3,7], [7,11,41]), ([2,2,2,17,19], [2,5,7,13]), ([2,2,2,2,2,5,19], [5,7,13]), ([2,2,2,5,5,17], [2,2,2,2,2,3]), ([2,2,2,2,2,7,13], [3,3,5,13]), ([2,5,5,61], [2,2,2,2,2,2,7]), ([2,2,5,13,13], [7,17]), ([3,5,7,13], [5,7,61])]
set_option maxRecDepth 5000 in
private theorem b3451 : Segment 3451 3501 := fromTable 3451 50 w3451 (by decide +kernel)
private theorem allCases : Segment 3001 3501 := (join (join (join b3001 b3051) (join b3101 (join b3151 b3201))) (join (join b3251 b3301) (join b3351 (join b3401 b3451))))

theorem cover_3001_3500 (n : ℕ) (hl : 3001 ≤ n) (hu : n ≤ 3500) : Covered n :=
  allCases n hl (by omega)

end OMA.TotientCover

theorem OMA.solution : OMA.R_oeis_a234567_R1_H3_R1_H1_R1.H2 := by
  have hp1297 : Nat.Prime 1297 :=
    OMA.R_oeis_a234567_R1.basePrimes_prime 1297 (by decide)
  have hP1296 : (OMA.S_oeis_a234567.P (1297 - 1)).Prime := by
    change Nat.Prime (OMA.S_oeis_a234567.P 1296)
    rw [PartitionDigits.value1297]
    exact CoverPrime.prime1297
  intro n hlo hhi
  obtain ⟨k, m, hk, hm, hkm, hval⟩ := OMA.TotientCover.cover_3001_3500 n (by omega) (by omega)
  exact ⟨k, m, 1297, hk, hm, hkm, hval.symm, hp1297, hP1296⟩
