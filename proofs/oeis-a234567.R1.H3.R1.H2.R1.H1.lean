import OMAReductions.R_oeis_a234567_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @deetilya
-- Adapted from @Coglizer's partition and totient certificates:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234567.R1.H1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234567.R1.H2.lean
-- Partition evaluation adapted from @prathameshnium.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcf3a8555171b84eea3968d0033823ac8bfa497f/proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean (via LTS Wiki)
-- Factor certificates and interval lemmas adapted from @physbuzz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5bdfc4663a2d1dfe1cd46e8f1427a55410e451eb/proofs/OeisA236097.conjecture.R1.H1.lean (via LTS Wiki)

/-!
# A234567, the interval 3500 < n ≤ 7000

Two primes suffice. The table uses 1297 for 1325 sums and 2137 for 2175 sums.
We evaluate P(1296) and P(2136) as digits of one inverse of the truncated
pentagonal series in base 2^4272. Lucas certificates prove their primality.
Finally, each table entry records factorizations of k and m. Checking the
products and the totients recovers both the sum and the selected prime.
-/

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
def N0 : ℕ := 2136

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 37

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 4272

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 12 1 1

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

theorem partition_digit (k : ℕ) (hk : k ≤ 2136) :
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
      have he : i + i - 1 < 4272 := by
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

theorem value2137 : OMA.S_oeis_a234567.P 2136 = 204931453786129197483756438132982529754356479553 := by
  rw [partition_digit 2136 (by decide)]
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor3569539 : Nat.Prime 3569539 := by
  apply primePacked 3569539 3 [2, 3, 7, 37, 2297] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor137507 : Nat.Prime 137507 := by
  apply primePacked 137507 2 [2, 197, 349] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor86078275343 : Nat.Prime 86078275343 := by
  apply primePacked 86078275343 5 [2, 181, 281, 593, 1427] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor174738898946291 : Nat.Prime 174738898946291 := by
  apply primePacked 174738898946291 2 [2, 5, 7, 29, 86078275343] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor86078275343
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor95451915624414925786151647 : Nat.Prime 95451915624414925786151647 := by
  apply primePacked 95451915624414925786151647 5 [2, 3, 19, 34847, 137507, 174738898946291] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor137507
    · exact factor174738898946291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor676129 : Nat.Prime 676129 := by
  apply primePacked 676129 7 [2, 2, 2, 2, 2, 3, 7043] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
private theorem factor527380621 : Nat.Prime 527380621 := by
  apply primePacked 527380621 7 [2, 2, 3, 5, 13, 676129] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor676129
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor9397922666221 : Nat.Prime 9397922666221 := by
  apply primePacked 9397922666221 6 [2, 2, 3, 3, 3, 3, 5, 11, 527380621] (by decide) (by decide)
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
    · norm_num
    · exact factor527380621
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem prime2137 : Nat.Prime 204931453786129197483756438132982529754356479553 := by
  apply primePacked 204931453786129197483756438132982529754356479553 3 [2, 2, 2, 2, 2, 2, 3569539, 9397922666221, 95451915624414925786151647] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor3569539
    · exact factor9397922666221
    · exact factor95451915624414925786151647
  · decide +kernel
  · decide +kernel

end CoverPrime

namespace OMA.TotientCover

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d*d)
  | k+1, d => if n < d*d then true else (n % d != 0) && trial n k (d+1)

private theorem trial_sound {n k d : ℕ} (h : trial n k d = true) :
    ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction k generalizing d with
  | zero =>
    have ht : n.sqrt < d := Nat.sqrt_lt.mpr (by simpa [trial] using h)
    intro m hm hs; omega
  | succ k ih =>
    intro m hm hs
    by_cases hd : n < d*d
    · have := Nat.sqrt_lt.mpr hd
      omega
    · simp only [trial,if_neg hd,Bool.and_eq_true,bne_iff_ne] at h
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact fun hn => h.1 (Nat.mod_eq_zero_of_dvd hn)
      · exact ih h.2 _ hlt hs

private def test (n : ℕ) := decide (2 ≤ n) && trial n 34 2
private theorem prime_of_test {n : ℕ} (h : test n = true) : n.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,trial_sound h.2⟩

private def evalFactors : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | p::ps =>
    let v := evalFactors ps
    (p*v.1, (if v.1 % p = 0 then p else p-1)*v.2)

private theorem eval_sound {ps : List ℕ} (h : ps.all test = true) :
    (evalFactors ps).1.totient = (evalFactors ps).2 := by
  induction ps with
  | nil => simp [evalFactors]
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hp := prime_of_test h.1
    simp only [evalFactors]
    by_cases hd : (evalFactors ps).1 % p = 0
    · rw [if_pos hd,Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd),ih h.2]
    · rw [if_neg hd,Nat.totient_mul_of_prime_of_not_dvd hp (fun hdiv => hd (Nat.mod_eq_zero_of_dvd hdiv)),ih h.2]

private def indices : Finset ℕ := {1297, 2137}

private def Covered (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k + 3 ≤ n ∧
    k.totient + (n - k).totient / 2 + 1 ∈ indices

private abbrev Witness := List ℕ × List ℕ

private def check (n : ℕ) (w : Witness) : Bool :=
  let u := evalFactors w.1
  let v := evalFactors w.2
  decide (0 < u.1 ∧ u.1 + 3 ≤ n ∧ u.1 + v.1 = n) && w.1.all test && w.2.all test &&
    decide (u.2 + v.2 / 2 + 1 ∈ indices)

private theorem of_check {n : ℕ} {w : Witness} (h : check n w = true) : Covered n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi, hs⟩, h₁⟩, h₂⟩, hg⟩ := h
  refine ⟨(evalFactors w.1).1, hlo, hhi, ?_⟩
  have hd : n - (evalFactors w.1).1 = (evalFactors w.2).1 := by omega
  rw [hd, eval_sound h₁, eval_sound h₂]
  exact hg

private def Segment (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n < hi → Covered n

private theorem fromTable (lo len : ℕ) (w : Array Witness)
    (ok : ∀ i : Fin len, check (lo+i.val) (w[i.val]?.getD ([],[])) = true) : Segment lo (lo+len) := by
  intro n hl hu
  have hi : n-lo < len := by omega
  have h := of_check (ok ⟨n-lo,hi⟩)
  simpa only [Fin.val_mk,Nat.add_sub_of_le hl] using h

private theorem join {a b c : ℕ} (hl : Segment a b) (hr : Segment b c) : Segment a c := by
  intro n hn hc
  by_cases h : n < b
  · exact hl _ hn h
  · exact hr _ (by omega) hc

private theorem good_index (p : ℕ) (hp : p ∈ indices) :
    p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime := by
  simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 1296)
    rw [PartitionDigits.value1297]
    exact CoverPrime.prime1297
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 2136)
    rw [PartitionDigits.value2137]
    exact CoverPrime.prime2137

private def w3501 : Array Witness := #[
  ([19,101],[2,7,113]), ([17],[5,17,41]), ([2,3,109],[7,11,37]), ([3,3,73],[3,13,73]),
  ([2,5,17],[5,23,29]), ([3,29,37],[7,41]), ([2,5,7,11],[7,17,23]), ([19,53],[41,61]),
  ([13,61],[2,2,7,97]), ([5,13],[5,13,53]), ([2,29,37],[3,5,7,13]), ([23,73],[3,13,47]),
  ([7,307],[2,2,11,31]), ([7,79],[3,3,7,47]), ([2,5,37],[5,17,37]), ([3,19,59],[3,3,17]),
  ([2,5,13,23],[17,31]), ([7,11,31],[3,13,29]), ([2,17],[5,17,41]), ([271],[3,3,19,19]),
  ([11,13,17],[2,5,109]), ([7,11,23],[17,103]), ([2,5,13,23],[13,41]), ([3,29,37],[5,61]),
  ([2,2,2,5],[5,17,41]), ([2,5,5,61],[2,2,7,17]), ([5,11,19],[2,17,73]), ([13,79],[41,61]),
  ([2,17,43],[3,13,53]), ([31,53],[3,17,37]), ([31,59],[2,23,37]), ([5,283],[29,73]),
  ([2,17,37],[5,5,7,13]), ([2,13,89],[2,2,5,61]), ([2,2,5,37],[5,13,43]), ([3,13,89],[5,13]),
  ([19,37],[2,13,109]), ([7,67],[3,3,11,31]), ([13,73],[2,5,7,37]), ([977],[11,233]),
  ([7,157],[2,3,11,37]), ([17,19],[3,29,37]), ([43,43],[2,7,11,11]), ([3,29,37],[5,5,13]),
  ([2,2,3,5],[5,17,41]), ([3,3,41],[3,3,353]), ([3,17,67],[2,5,13]), ([3,823],[13,83])]
set_option maxRecDepth 5000 in
private theorem b3501 : Segment 3501 3549 := fromTable 3501 48 w3501 (by decide +kernel)

private def w3549 : Array Witness := #[
  ([2,97],[5,11,61]), ([3,5,7],[5,13,53]), ([2,3,3,3,13],[7,11,37]), ([7,11,23],[13,137]),
  ([2,5,17,19],[17,19]), ([5,7,7,13],[3,3,41]), ([7,107],[2,23,61]), ([5,5,19],[3,13,79]),
  ([3,19,59],[2,97]), ([3,19,59],[3,5,13]), ([3,3,3,43],[2,11,109]), ([3,3,269],[17,67]),
  ([5,11,19],[2,2,17,37]), ([13,113],[7,13,23]), ([37,53],[2,3,3,89]), ([5,13,29],[23,73]),
  ([5,13,43],[2,5,7,11]), ([19,29],[3,3,5,67]), ([5,11,19],[2,13,97]), ([13,19],[3,3,3,3,41]),
  ([19,53],[2,3,7,61]), ([5,7,79],[5,7,23]), ([31,59],[2,13,67]), ([13,19],[5,5,7,19]),
  ([11,181],[2,7,113]), ([19,53],[17,151]), ([2,5,13],[5,13,53]), ([5,13,29],[19,89]),
  ([31,59],[2,2,19,23]), ([13,29],[3,11,97]), ([2,11,37],[5,7,79]), ([5,37],[5,7,97]),
  ([2,5,11,29],[17,23]), ([3,11,107],[3,17]), ([2,3,73],[5,17,37]), ([3,3,17,23],[5,13]),
  ([2,2,5,7],[5,13,53]), ([5,271],[23,97]), ([2,7,13,13],[3,11,37]), ([13,83],[13,193]),
  ([5,163],[2,19,73]), ([13,131],[3,17,37]), ([2,7,11,19],[5,7,19]), ([3,17,61],[13,37]),
  ([2,7,17],[5,11,61]), ([13,79],[17,151]), ([2,5,17,19],[5,73]), ([3,23,43],[17,37])]
set_option maxRecDepth 5000 in
private theorem b3549 : Segment 3549 3597 := fromTable 3549 48 w3549 (by decide +kernel)

private def w3597 : Array Witness := #[
  ([7,109],[2,13,109]), ([17,61],[13,197]), ([3,11,107],[2,2,17]), ([29,31],[37,73]),
  ([3,19,59],[2,7,17]), ([23,67],[3,3,229]), ([2,5,11,31],[193]), ([3,29,37],[5,7,11]),
  ([2,3,13,29],[17,79]), ([3,271],[3,7,7,19]), ([5,7,31],[2,13,97]), ([7,53],[3,13,83]),
  ([17,47],[2,5,281]), ([3,3,5,11],[5,7,89]), ([3,13,89],[2,2,5,7]), ([2,13,79],[2,19,41]),
  ([13,53],[2,2,17,43]), ([3,13,83],[13,29]), ([23,79],[2,29,31]), ([2,7,191],[2,3,157]),
  ([2,7,11,13],[5,17,19]), ([31,37],[7,353]), ([2,7,61],[5,7,79]), ([3,11,103],[13,17]),
  ([5,181],[2,2,7,97]), ([3,17,61],[7,73]), ([2,13,61],[3,7,97]), ([13,71],[37,73]),
  ([7,13,13],[2,3,11,37]), ([3,3,257],[13,101]), ([13,53],[2,13,113]), ([11,97],[13,197]),
  ([2,19,31],[3,19,43]), ([3,3,61],[3,13,79]), ([2,5,11,31],[13,17]), ([97],[5,7,101]),
  ([3,11,107],[2,3,17]), ([3,3,13,29],[241]), ([2,5,11,29],[5,89]), ([3,3,31],[3,3,373]),
  ([2,3,97],[5,13,47]), ([3,3,3,11,11],[7,53]), ([2,5,7,43],[17,37]), ([7,67],[3,7,151]),
  ([2,3,3,3,53],[19,41]), ([3,5,31],[3,3,353]), ([2,11,61],[3,13,59]), ([3,19,53],[7,89])]
set_option maxRecDepth 5000 in
private theorem b3597 : Segment 3597 3645 := fromTable 3597 48 w3597 (by decide +kernel)

private def w3645 : Array Witness := #[
  ([2,5,109],[5,7,73]), ([3,23,43],[7,97]), ([2,7,53],[5,7,83]), ([3,29,37],[3,11,13]),
  ([3,3,17,23],[2,5,13]), ([13,109],[7,11,29]), ([13,157],[2,5,7,23]), ([13,107],[7,17,19]),
  ([5,13,43],[2,3,11,13]), ([7,17],[5,7,101]), ([2,19,29],[3,23,37]), ([3,17,61],[5,109]),
  ([5,17,31],[2,7,73]), ([241],[3,17,67]), ([2,3,13,31],[17,73]), ([2,13,79],[2,11,73]),
  ([2,5,7,41],[7,113]), ([17,97],[3,11,61]), ([17,37],[2,37,41]), ([23,37],[29,97]),
  ([2,5,7,13],[5,19,29]), ([5,11,31],[37,53]), ([2,17,37],[3,11,73]), ([3,7,13],[5,7,97]),
  ([3,19,59],[2,3,3,17]), ([29,31],[17,163]), ([2,13,43],[3,23,37]), ([97],[5,5,11,13]),
  ([2,23,31],[3,7,107]), ([5,7,13],[3,29,37]), ([3,3,17,23],[2,2,3,13]), ([277],[3,11,103]),
  ([2,3,3,167],[11,61]), ([73],[5,7,103]), ([2,3,13,31],[13,97]), ([3,3,13,29],[7,41]),
  ([23,29],[2,11,137]), ([3,11,97],[13,37]), ([2,3,11,37],[17,73]), ([19,43],[47,61]),
  ([2,5,17,19],[5,7,13]), ([13,137],[3,5,127]), ([5,13,41],[2,7,73]), ([13,19],[3,31,37]),
  ([2,7,41],[5,7,89]), ([3,11,103],[3,97]), ([3,13,31],[2,17,73]), ([13,137],[3,7,7,13])]
set_option maxRecDepth 5000 in
private theorem b3645 : Segment 3645 3693 := fromTable 3645 48 w3645 (by decide +kernel)

private def w3693 : Array Witness := #[
  ([2,2,5,11,13],[7,7,17]), ([7,17],[5,5,11,13]), ([2,3,19,23],[29,37]), ([7,13],[5,7,103]),
  ([7,107],[2,2,11,67]), ([3,3,13,29],[5,61]), ([17,47],[2,2,5,5,29]), ([5,19],[5,7,103]),
  ([2,5,11,31],[3,97]), ([3,5,7,13],[3,19,41]), ([3,11,37],[2,17,73]), ([7,41],[3,17,67]),
  ([17,107],[2,23,41]), ([7,137],[41,67]), ([2,3,5,73],[37,41]), ([3,11,19],[3,13,79]),
  ([23,31],[2,2,7,107]), ([17,47],[41,71]), ([11,181],[2,2,2,5,43]), ([241],[3,13,89]),
  ([7,97],[2,37,41]), ([3,5,47],[3,17,59]), ([2,19,29],[3,13,67]), ([3,37],[5,7,103]),
  ([2,5,7,7,7],[7,41]), ([7,137],[31,89]), ([19,47],[2,3,3,157]), ([3,7,29],[3,17,61]),
  ([2,3,5,43],[11,13,17]), ([5,61],[3,17,67]), ([5,157],[2,13,113]), ([13,19],[3,19,61]),
  ([2,5,61],[5,7,89]), ([3,3,7,13],[3,3,17,19]), ([3,5,11,13],[2,7,113]), ([17,47],[29,101]),
  ([2,97],[5,7,101]), ([3,5,13],[5,7,101]), ([2,13,43],[3,13,67]), ([3,7,31],[3,13,79]),
  ([11,67],[2,2,7,107]), ([13,53],[3,5,7,29]), ([2,5,7,7,7],[5,61]), ([7,37],[3,19,61]),
  ([2,7,97],[3,13,61]), ([7,13,19],[7,7,41]), ([11,61],[2,2,13,59]), ([13,131],[3,7,97])]
set_option maxRecDepth 5000 in
private theorem b3693 : Segment 3693 3741 := fromTable 3693 48 w3693 (by decide +kernel)

private def w3741 : Array Witness := #[
  ([3,3,151],[2,3,397]), ([13,31],[3,3,7,53]), ([19,43],[2,7,11,19]), ([3,127],[3,19,59]),
  ([17,37],[2,2,19,41]), ([3,19,47],[11,97]), ([2,2,5,7,23],[17,31]), ([5,229],[19,137]),
  ([2,3,7,59],[31,41]), ([7,13,13],[17,151]), ([2,73],[5,7,103]), ([5,13,23],[37,61]),
  ([2,2,37],[5,7,103]), ([73],[3,3,409]), ([37,53],[2,3,13,23]), ([7,127],[47,61]),
  ([5,11,17],[2,17,83]), ([7,41],[3,13,89]), ([5,7,7,13],[2,7,41]), ([13,59],[41,73]),
  ([19,97],[2,7,137]), ([3,3,13,29],[3,3,41]), ([3,7,61],[2,17,73]), ([17,37],[3,5,11,19]),
  ([2,5,37],[5,7,97]), ([7,61],[3,3,7,53]), ([2,5,11,31],[3,7,17]), ([3,109],[3,31,37]),
  ([2,97],[5,5,11,13]), ([3,5,13],[5,5,11,13]), ([19,31],[2,37,43]), ([73],[3,3,3,137]),
  ([2,7,17],[5,7,101]), ([13,59],[31,97]), ([2,5,7,47],[5,97]), ([5,61],[3,13,89]),
  ([17,107],[2,11,89]), ([3,3,13,29],[5,7,11]), ([2,2,3,7,29],[17,79]), ([5,7],[5,7,107]),
  ([3,7,59],[2,31,41]), ([13,109],[5,11,43]), ([5,13,13],[2,13,113]), ([3,13],[5,7,107]),
  ([2,7,79],[3,19,47]), ([3,3,41],[3,17,67]), ([2,7,13],[5,7,103]), ([19,83],[3,11,67])]
set_option maxRecDepth 5000 in
private theorem b3741 : Segment 3741 3789 := fromTable 3741 48 w3741 (by decide +kernel)

private def w3789 : Array Witness := #[
  ([577],[2,2,11,73]), ([3,3,5],[5,7,107]), ([2,2,5,11,17],[3,17]), ([5,7,53],[13,149]),
  ([3,29,37],[2,7,41]), ([3,19,43],[17,79]), ([2,5,19],[5,7,103]), ([13,107],[5,13,37]),
  ([2,2,13],[5,7,107]), ([7,7,19],[47,61]), ([2,13,59],[3,5,151]), ([3,3,11,31],[17,43]),
  ([17,37],[2,2,13,61]), ([5,7,11],[3,17,67]), ([3,7,61],[2,13,97]), ([3,109],[3,19,61]),
  ([23,79],[2,2,7,71]), ([7,41],[3,3,17,23]), ([2,5,7,53],[97]), ([11,67],[37,83]),
  ([2,13,37],[3,13,73]), ([3,3,37],[3,19,61]), ([2,5,151],[3,13,59]), ([7,257],[3,11,61]),
  ([37,47],[2,17,61]), ([3,3,7,59],[97]), ([2,5,7],[5,7,107]), ([3,139],[3,11,103]),
  ([13,59],[2,5,5,61]), ([37,41],[3,13,59]), ([2,13,19],[5,5,7,19]), ([11,79],[13,227]),
  ([2,3,3,13,13],[19,41]), ([3,3,47],[3,11,103]), ([2,3,13],[5,7,107]), ([5,61],[3,3,17,23]),
  ([5,13,19],[2,5,7,37]), ([37],[3,3,421]), ([2,13,31],[3,19,53]), ([13,53],[43,73]),
  ([2,5,7,53],[7,17]), ([3,7,167],[17,19]), ([2,17,19],[5,7,7,13]), ([577],[3,5,7,31]),
  ([2,3,73],[5,7,97]), ([3,89],[3,29,41]), ([2,11,37],[3,19,53]), ([3,3,7,59],[7,17])]
set_option maxRecDepth 5000 in
private theorem b3789 : Segment 3789 3837 := fromTable 3789 48 w3789 (by decide +kernel)

private def w3837 : Array Witness := #[
  ([5,5,5,19],[2,17,43]), ([5,7,7,7],[11,193]), ([2,3,3,13],[5,7,103]), ([3,7,19],[3,31,37]),
  ([3,11,103],[2,13,17]), ([3,29,31],[5,229]), ([2,7,37],[5,5,7,19]), ([13,19],[3,11,109]),
  ([2,73],[3,3,3,137]), ([3,11,13],[3,17,67]), ([37,47],[2,2,17,31]), ([17,41],[23,137]),
  ([7,11,31],[2,17,43]), ([13,53],[29,109]), ([7,97],[2,2,13,61]), ([7,7,29],[11,13,17]),
  ([13,53],[2,2,7,113]), ([19,83],[3,3,11,23]), ([3,3,157],[2,3,11,37]), ([7,37],[3,11,109]),
  ([19,31],[2,2,19,43]), ([3,11,97],[3,3,73]), ([2,3,631],[73]), ([3,3,11,31],[7,113]),
  ([23,37],[2,5,7,43]), ([17,37],[53,61]), ([2,5,7,53],[3,3,17]), ([19,43],[11,277]),
  ([2,17,19],[3,29,37]), ([3,11,97],[5,7,19]), ([13,59],[2,2,5,5,31]), ([17,37],[41,79]),
  ([2,7,73],[3,13,73]), ([3,31,31],[3,7,47]), ([2,3,3,211],[73]), ([3,19,37],[41,43]),
  ([19,41],[2,7,13,17]), ([13,19],[3,3,13,31]), ([2,7,61],[3,19,53]), ([3,7,19],[3,19,61]),
  ([2,2,109],[3,31,37]), ([3,19,37],[29,61]), ([3,3,5,41],[2,3,3,113]), ([7,107],[31,101]),
  ([13,139],[2,17,61]), ([29,43],[5,17,31]), ([2,3,7,29],[5,13,41]), ([11,13],[3,29,43])]
set_option maxRecDepth 5000 in
private theorem b3837 : Segment 3837 3885 := fromTable 3837 48 w3837 (by decide +kernel)

private def w3885 : Array Witness := #[
  ([2,5,7,47],[5,7,17]), ([7],[3,3,431]), ([13,61],[2,7,13,17]), ([3,89],[3,17,71]),
  ([2,3,3,211],[7,13]), ([17,47],[11,281]), ([19,31],[2,13,127]), ([2,29,37],[2,3,3,97]),
  ([2,7],[3,3,431]), ([5,7,47],[13,173]), ([7,107],[2,11,11,13]), ([5,31],[3,29,43]),
  ([11,73],[2,7,13,17]), ([2,2,5,127],[2,7,97]), ([2,241],[3,17,67]), ([13,59],[13,241]),
  ([2,3,5,7,7],[11,13,17]), ([13,109],[5,7,71]), ([7,97],[2,2,2,13,31]), ([13,47],[37,89]),
  ([2,5,7,53],[3,5,13]), ([3,7,173],[3,7,13]), ([2,3,3,3,71],[73]), ([5,37],[3,17,73]),
  ([19,29],[2,23,73]), ([97],[3,31,41]), ([3,3,7,59],[2,97]), ([7,97],[53,61]),
  ([2,2,109],[3,19,61]), ([23,29],[17,191]), ([2,5,73],[5,7,7,13]), ([5,5,7],[3,29,43]),
  ([13,43],[2,23,73]), ([7,97],[41,79]), ([2,3,13,13],[5,7,83]), ([3,23,31],[13,137]),
  ([7,89],[2,17,97]), ([7,37],[3,3,11,37]), ([2,2,89],[3,29,41]), ([3,61],[3,29,43]),
  ([2,3,3,3,71],[7,13]), ([7,13,23],[3,13,47]), ([13,137],[2,29,37]), ([109],[3,19,67]),
  ([2,3,13,41],[17,43]), ([3,3,37],[3,11,109]), ([2,17,31],[3,7,137]), ([7,17],[3,31,41])]
set_option maxRecDepth 5000 in
private theorem b3885 : Segment 3885 3933 := fromTable 3885 48 w3885 (by decide +kernel)

private def w3933 : Array Witness := #[
  ([19,29],[2,19,89]), ([7,97],[3,5,7,31]), ([2,13,19],[3,31,37]), ([11,109],[7,17,23]),
  ([2,5,109],[3,13,73]), ([7,89],[3,5,13,17]), ([13,149],[2,7,11,13]), ([3,439],[43,61]),
  ([13,43],[2,19,89]), ([3,73],[3,17,73]), ([2,19,23],[3,3,11,31]), ([3,439],[37,71]),
  ([2,3,3,3,71],[3,37]), ([5,157],[29,109]), ([3,5,5,19],[2,13,97]), ([3,11,13],[3,3,17,23]),
  ([2,5,73],[3,29,37]), ([3,7,137],[29,37]), ([3,29,37],[2,2,3,61]), ([7,19],[3,19,67]),
  ([2,3,17,31],[7,113]), ([3,109],[3,3,13,31]), ([19,29],[2,2,23,37]), ([11,37],[3,7,13,13]),
  ([3,29,37],[2,3,3,41]), ([17,31],[47,73]), ([2,7,37],[3,31,37]), ([17,67],[7,13,31]),
  ([5,7,79],[2,2,13,23]), ([7,13,19],[7,11,29]), ([13,43],[2,2,23,37]), ([13,41],[47,73]),
  ([2,7,43],[3,19,59]), ([3,3,17],[3,31,41]), ([23,79],[2,5,5,43]), ([5,37],[3,13,97]),
  ([7,11,31],[2,7,113]), ([31,43],[3,3,293]), ([2,13,19],[3,19,61]), ([3,7,11],[3,29,43]),
  ([2,2,7,19],[3,31,37]), ([3,11,61],[37,53]), ([11,61],[2,2,2,7,59]), ([7,61],[3,7,13,13]),
  ([2,2,89],[3,17,71]), ([13,89],[7,13,31]), ([2,7,53],[3,13,83]), ([11,139],[3,19,43])]
set_option maxRecDepth 5000 in
private theorem b3933 : Segment 3933 3981 := fromTable 3933 48 w3933 (by decide +kernel)

private def w3981 : Array Witness := #[
  ([3,11,103],[2,3,97]), ([7,61],[3,3,5,79]), ([2,3,13,43],[17,37]), ([5,13,13],[43,73]),
  ([2,2,61],[3,29,43]), ([3,3,13,19],[41,43]), ([17,103],[2,2,13,43]), ([5,139],[37,89]),
  ([17,47],[2,5,11,29]), ([3,3,19],[3,19,67]), ([2,7,41],[3,17,67]), ([13,29],[3,5,241]),
  ([5,127],[2,23,73]), ([13,47],[17,199]), ([7,7,13],[2,23,73]), ([397],[59,61]),
  ([2,17,43],[3,5,13,13]), ([3,19,31],[23,97]), ([5,181],[2,7,13,17]), ([2,7,139],[2,13,79]),
  ([2,5,7,41],[3,13,29]), ([3,73],[3,13,97]), ([3,17,19],[2,37,41]), ([7,181],[7,17,23]),
  ([5,199],[2,5,7,43]), ([5,13,13],[29,109]), ([2,97],[3,31,41]), ([3,5,13],[3,31,41]),
  ([19,41],[2,5,17,19]), ([3,7,7,23],[17,37]), ([5,7,79],[2,7,89]), ([11,61],[13,257]),
  ([7,277],[2,17,61]), ([7,197],[5,17,31]), ([2,3,19,31],[13,37]), ([3,19,43],[5,313]),
  ([5,127],[2,19,89]), ([7,43],[3,3,7,59]), ([7,7,13],[2,19,89]), ([5,311],[5,17,29]),
  ([13,53],[2,2,7,7,17]), ([13,113],[3,23,37]), ([13,61],[2,5,17,19]), ([11,43],[53,67]),
  ([2,7,79],[3,7,139]), ([3,7,19],[3,3,13,31]), ([2,11,13],[3,29,43]), ([307],[61,61])]
set_option maxRecDepth 5000 in
private theorem b3981 : Segment 3981 4029 := fromTable 3981 48 w3981 (by decide +kernel)

private def w4029 : Array Witness := #[
  ([17,31],[2,17,103]), ([5,5,19],[3,3,5,79]), ([7,79],[2,37,47]), ([421],[23,157]),
  ([11,73],[2,5,17,19]), ([3,7,149],[5,181]), ([13,41],[2,17,103]), ([37],[3,31,43]),
  ([2,109],[3,19,67]), ([3,3,5,7],[3,17,73]), ([2,17,19],[3,3,13,29]), ([3,349],[41,73]),
  ([7,7,13],[2,2,23,37]), ([109],[3,3,19,23]), ([13,43],[2,2,13,67]), ([7,197],[5,13,41]),
  ([2,3,19,31],[7,73]), ([2,2,2,13,17],[2,17,67]), ([19,29],[2,2,2,19,23]), ([7,71],[53,67]),
  ([2,2,7,11],[3,29,43]), ([3,5,83],[3,5,11,17]), ([2,7,17],[3,31,41]), ([3,7,109],[41,43]),
  ([7,97],[2,7,241]), ([3,11,61],[13,157]), ([13,43],[2,2,2,19,23]), ([3,19],[3,31,43]),
  ([2,7,47],[3,11,103]), ([7,17],[3,13,101]), ([29,61],[2,5,229]), ([7,37],[3,7,181]),
  ([2,2,5,43],[3,11,97]), ([3,3,7],[3,31,43]), ([2,2,109],[3,3,13,31]), ([3,7,113],[19,89]),
  ([2,3,3,107],[3,23,31]), ([7,19],[3,3,19,23]), ([2,3,5,97],[13,89]), ([7,67],[59,61]),
  ([3,3,127],[2,7,11,19]), ([3,3,5,89],[5,13]), ([2,5,5,7,11],[13,17]), ([17,37],[11,313]),
  ([2,37],[3,31,43]), ([19,19],[47,79]), ([2,2,19],[3,31,43]), ([409],[19,193])]
set_option maxRecDepth 5000 in
private theorem b4029 : Segment 4029 4077 := fromTable 4029 48 w4029 (by decide +kernel)

private def w4077 : Array Witness := #[
  ([3,29,37],[2,3,11,13]), ([13,101],[5,7,79]), ([2,3,19,31],[5,109]), ([317],[53,71]),
  ([2,5,61],[3,13,89]), ([13,113],[3,13,67]), ([2,3,3,97],[3,19,41]), ([37],[3,19,71]),
  ([2,7,19],[3,19,67]), ([5,11,17],[23,137]), ([2,2,7,13],[3,17,73]), ([3,5,5,53],[113]),
  ([17,31],[2,13,137]), ([73],[3,13,103]), ([2,13,19],[3,11,109]), ([3,3,17],[3,13,101]),
  ([2,5,37],[3,17,73]), ([5,13],[3,17,79]), ([13,41],[2,13,137]), ([5,5],[3,23,59]),
  ([2,3,17,37],[17,19]), ([3,127],[3,3,7,59]), ([7,107],[2,5,5,67]), ([5,11,37],[5,7,59]),
  ([2,3,89],[3,29,41]), ([13,89],[5,19,31]), ([5,7,23],[2,17,97]), ([3,5],[3,29,47]),
  ([2,2,2,2],[3,29,47]), ([3,3,97],[53,61]), ([2,3,61],[3,29,43]), ([7,13],[3,13,103]),
  ([2,2,5],[3,29,47]), ([3,3,7],[3,19,71]), ([2,3,7,79],[13,61]), ([5,19],[3,13,103]),
  ([2,3,19],[3,31,43]), ([13,29],[37,101]), ([2,2,11],[3,23,59]), ([317],[29,131]),
  ([5,17,31],[2,3,13,19]), ([3,19,37],[7,7,41]), ([2,3,5],[3,29,47]), ([3,11,43],[37,73]),
  ([2,37],[3,19,71]), ([7,97],[11,313]), ([2,2,19],[3,19,71]), ([3,19,23],[29,97])]
set_option maxRecDepth 5000 in
private theorem b4077 : Segment 4077 4125 := fromTable 4077 48 w4077 (by decide +kernel)

private def w4125 : Array Witness := #[
  ([31,53],[2,17,73]), ([3,7,89],[37,61]), ([2,3,19,23],[5,7,43]), ([3,37],[3,13,103]),
  ([3,5,73],[2,37,41]), ([5,79],[3,3,5,83]), ([17,29],[2,17,107]), ([3,7,89],[31,73]),
  ([2,97],[3,13,101]), ([3,5,7],[3,17,79]), ([19,89],[2,2,13,47]), ([3,7,7,19],[17,79]),
  ([2,3,11],[3,23,59]), ([3,5,223],[13,61]), ([2,3,17,37],[5,73]), ([5,7,7,7],[5,5,97]),
  ([2,5,5,7,11],[3,97]), ([3,17,31],[13,197]), ([2,3,3,37],[3,19,61]), ([17,17],[3,5,257]),
  ([2,7,37],[3,3,13,31]), ([5,11,13],[47,73]), ([2,2,7,13],[3,13,97]), ([3,5,223],[11,73]),
  ([37,47],[2,5,241]), ([17,19],[43,89]), ([2,109],[3,3,19,23]), ([11,31],[37,103]),
  ([2,5,37],[3,13,97]), ([3,241],[47,73]), ([2,3,89],[3,17,71]), ([97],[3,3,11,41]),
  ([23,37],[2,3,19,29]), ([3,7,53],[3,5,7,29]), ([2,5,13],[3,17,79]), ([3,7,79],[41,61]),
  ([2,3,19],[3,19,71]), ([3,23,31],[7,17,17]), ([2,73],[3,13,103]), ([19,53],[7,11,41]),
  ([31,53],[2,13,97]), ([13,97],[5,7,83]), ([13,37],[2,19,97]), ([13,23],[53,73]),
  ([7,17,17],[2,29,37]), ([3,109],[3,3,7,61]), ([7,113],[2,2,5,13,13]), ([3,7,13,13],[7,89])]
set_option maxRecDepth 5000 in
private theorem b4125 : Segment 4125 4173 := fromTable 4125 48 w4125 (by decide +kernel)

private def w4173 : Array Witness := #[
  ([2,3,3,7],[3,19,71]), ([11,11,13],[3,3,17,17]), ([2,3,7,83],[13,53]), ([223],[59,67]),
  ([2,7,17],[3,13,101]), ([7,17],[3,3,11,41]), ([397],[2,31,61]), ([13,13],[3,7,191]),
  ([19,101],[2,3,13,29]), ([5,103],[19,193]), ([2,3,11,59],[17,17]), ([13,79],[7,11,41]),
  ([13,131],[2,17,73]), ([13,37],[3,5,13,19]), ([13,37],[2,17,109]), ([229],[37,107]),
  ([3,3,79],[2,37,47]), ([3,3,71],[53,67]), ([17,97],[2,31,41]), ([5,73],[43,89]),
  ([2,7,61],[3,3,7,53]), ([13,31],[17,223]), ([3,13,23],[2,17,97]), ([3,199],[59,61]),
  ([7,73],[2,19,97]), ([11,37],[17,223]), ([2,7,13],[3,13,103]), ([7,11,19],[7,17,23]),
  ([3,5,5,53],[2,113]), ([3,17,19],[53,61]), ([5,113],[2,17,107]), ([5,67],[53,73]),
  ([23,37],[2,3,13,43]), ([233],[29,137]), ([2,5,19],[3,13,103]), ([5,7],[3,13,107]),
  ([11,157],[2,17,73]), ([5,283],[5,13,43]), ([19,47],[2,3,7,79]), ([3,13],[3,13,107]),
  ([3,229],[2,41,43]), ([7,13,19],[5,7,71]), ([19,31],[2,7,7,37]), ([7,73],[3,5,13,19]),
  ([7,73],[2,17,109]), ([7,61],[17,223]), ([19,23],[2,31,61]), ([3,7,67],[29,97])]
set_option maxRecDepth 5000 in
private theorem b4173 : Segment 4173 4221 := fromTable 4173 48 w4173 (by decide +kernel)

private def w4221 : Array Witness := #[
  ([7,109],[2,7,13,19]), ([29,43],[5,5,7,17]), ([3,11,97],[2,7,73]), ([13,19],[41,97]),
  ([2,2,13],[3,13,107]), ([193],[37,109]), ([7,17,17],[2,2,19,29]), ([37],[3,11,127]),
  ([2,2,2,7],[3,13,107]), ([5,13,29],[5,7,67]), ([2,3,13,53],[97]), ([3,7,59],[41,73]),
  ([2,3,17,41],[3,17]), ([3,11,67],[7,17,17]), ([397],[2,19,101]), ([7,37],[41,97]),
  ([3,7,167],[2,5,73]), ([5,37],[3,7,193]), ([2,3,37],[3,13,103]), ([2,19,37],[2,13,109]),
  ([2,5,7,11],[3,13,89]), ([281],[17,233]), ([2,5,7],[3,13,107]), ([157],[61,67]),
  ([2,3,13,47],[3,193]), ([3,7,59],[31,97]), ([2,3,11,61],[13,17]), ([3,19],[3,11,127]),
  ([11,157],[2,13,97]), ([31,47],[3,7,7,19]), ([7,67],[2,31,61]), ([3,7,53],[43,73]),
  ([2,3,13,53],[7,17]), ([13,17],[37,109]), ([2,3,5,79],[5,13,29]), ([13,13],[61,67]),
  ([2,3,23,29],[3,5,17]), ([19,73],[3,3,11,29]), ([373],[2,29,67]), ([3,19,47],[3,17,31]),
  ([3,7,43],[2,23,73]), ([31,37],[5,7,89]), ([2,3,3,5],[3,13,107]), ([7,53],[17,229]),
  ([2,37],[3,11,127]), ([29,31],[7,13,37]), ([2,2,19],[3,11,127]), ([5,59],[29,137])]
set_option maxRecDepth 5000 in
private theorem b4221 : Segment 4221 4269 := fromTable 4221 48 w4221 (by decide +kernel)

private def w4269 : Array Witness := #[
  ([2,3,7,13],[3,17,73]), ([5,19,23],[3,5,139]), ([2,3,7,89],[13,41]), ([3,73],[3,7,193]),
  ([5,163],[2,7,13,19]), ([19,61],[5,7,89]), ([19,23],[2,19,101]), ([19,23],[11,349]),
  ([37,43],[2,17,79]), ([137],[41,101]), ([17,37],[2,5,5,73]), ([11,29],[17,233]),
  ([29,59],[2,5,257]), ([5,7,13],[43,89]), ([2,3,3,7,29],[17,37]), ([2,3,17,41],[2,3,17]),
  ([3,7,43],[2,19,89]), ([3,17,43],[7,13,23]), ([2,3,13,53],[3,3,17]), ([109],[3,7,199]),
  ([3,7,59],[2,5,5,61]), ([13,71],[7,13,37]), ([7,107],[2,7,11,23]), ([3,7,41],[47,73]),
  ([11,41],[2,17,113]), ([37],[3,3,11,43]), ([2,13,19],[3,7,181]), ([107],[59,71]),
  ([2,7,17],[3,3,11,41]), ([13,107],[3,3,17,19]), ([2,3,19,23],[3,13,43]), ([3,3,11,23],[7,17,17]),
  ([2,3,3,13,17],[17,19]), ([23,37],[7,17,29]), ([3,13,31],[2,7,13,17]), ([3,109],[41,97]),
  ([2,3,19],[3,11,127]), ([3,19,43],[5,7,53]), ([7,67],[2,19,101]), ([19,29],[13,17,17]),
  ([19,97],[2,3,3,137]), ([3,3,37],[41,97]), ([2,3,19,31],[3,7,37]), ([7,19],[3,7,199]),
  ([2,2,3,11,31],[13,17]), ([11,13],[43,97]), ([5,7,31],[2,5,17,19]), ([13,43],[13,17,17])]
set_option maxRecDepth 5000 in
private theorem b4269 : Segment 4269 4317 := fromTable 4269 48 w4269 (by decide +kernel)

private def w4317 : Array Witness := #[
  ([2,3,11,61],[3,97]), ([3,7,7,11],[37,73]), ([2,7,37],[3,7,181]), ([97],[41,103]),
  ([3,19,23],[2,5,7,43]), ([13,67],[7,17,29]), ([397],[2,13,151]), ([11,13],[37,113]),
  ([13,31],[2,37,53]), ([5,31],[43,97]), ([3,13,79],[2,7,89]), ([5,29],[47,89]),
  ([11,37],[2,37,53]), ([109],[3,3,7,67]), ([2,37],[3,3,11,43]), ([13,13],[23,181]),
  ([2,2,19],[3,3,11,43]), ([3,5,73],[41,79]), ([2,307],[61,61]), ([5,31],[37,113]),
  ([13,127],[2,17,79]), ([3,5,19],[3,7,193]), ([2,2,3,5,59],[17,47]), ([3,103],[29,139]),
  ([11,13,13],[2,17,73]), ([7,17],[41,103]), ([3,3,73],[2,19,97]), ([97],[31,137]),
  ([31,53],[2,7,193]), ([5,5,7],[43,97]), ([5,101],[2,17,113]), ([193],[3,5,277]),
  ([7,61],[2,37,53]), ([3,3,19],[3,7,199]), ([19,43],[2,3,19,31]), ([3,7,23],[53,73]),
  ([2,3,5,19],[3,13,97]), ([3,61],[43,97]), ([2,13,31],[3,7,13,13]), ([5,5,7],[37,113]),
  ([37,47],[2,7,11,17]), ([3,3,19],[53,79]), ([31,53],[2,2,7,97]), ([11,43],[13,13,23]),
  ([2,7,37],[3,3,7,61]), ([19,53],[5,11,61]), ([19,23],[2,13,151]), ([3,61],[37,113])]
set_option maxRecDepth 5000 in
private theorem b4317 : Segment 4317 4365 := fromTable 4317 48 w4317 (by decide +kernel)

private def w4365 : Array Witness := #[
  ([2,3,3,17],[3,3,11,41]), ([7,17],[31,137]), ([5,7,79],[2,3,3,89]), ([37],[61,71]),
  ([13,41],[2,2,7,137]), ([3,7,47],[17,199]), ([2,3,19],[3,3,11,43]), ([5,13],[59,73]),
  ([331],[2,43,47]), ([3,113],[3,5,269]), ([3,7,61],[2,7,13,17]), ([67],[31,139]),
  ([2,3,11,13],[3,3,17,23]), ([3,17,43],[5,19,23]), ([3,199],[2,31,61]), ([37],[43,101]),
  ([11,13,13],[2,13,97]), ([13,79],[5,11,61]), ([19,83],[2,23,61]), ([7,71],[13,13,23]),
  ([3,3,67],[2,31,61]), ([3,23,37],[3,13,47]), ([2,3,3,7,31],[13,37]), ([3,19],[61,71]),
  ([5,103],[2,13,149]), ([3,7,17],[37,109]), ([2,2,3,5,61],[17,43]), ([5,127],[13,17,17]),
  ([2,397],[59,61]), ([3,3,7],[61,71]), ([7,67],[2,13,151]), ([3,3,5,5],[43,97]),
  ([2,3,7,97],[17,19]), ([3,3,37],[3,5,271]), ([2,223],[59,67]), ([3,19],[43,101]),
  ([2,157],[61,67]), ([3,7,11],[43,97]), ([2,107],[59,71]), ([5],[53,83]),
  ([2,37],[61,71]), ([5,17],[29,149]), ([2,2,2],[53,83]), ([7,41],[13,317]),
  ([2,5],[53,83]), ([3,7,149],[3,7,61]), ([2,2,3],[53,83]), ([3,5,7],[59,73])]
set_option maxRecDepth 5000 in
private theorem b4365 : Segment 4365 4413 := fromTable 4365 48 w4365 (by decide +kernel)

private def w4413 : Array Witness := #[
  ([2,2,109],[41,97]), ([29,31],[5,19,37]), ([2,137],[41,101]), ([37],[29,151]),
  ([2,37],[43,101]), ([5,31],[3,7,7,29]), ([2,2,19],[43,101]), ([2,3,17,37],[2,17,19]),
  ([2,17],[41,107]), ([5,13,13],[7,7,73]), ([2,11,13],[3,7,197]), ([3,109],[17,241]),
  ([2,13,13],[61,67]), ([7,7,11],[13,13,23]), ([19,19],[2,19,107]), ([3,3,17,17],[3,3,7,29]),
  ([2,2,2,31],[37,113]), ([3,3,37],[17,241]), ([13,31],[2,2,19,53]), ([7,47],[11,373]),
  ([2,317],[29,131]), ([3,11,13],[3,3,5,89]), ([2,19,19],[47,79]), ([3,19],[29,151]),
  ([2,5,13],[59,73]), ([13,71],[5,19,37]), ([2,233],[29,137]), ([47],[23,191]),
  ([2,97],[31,137]), ([3,3,7],[29,151]), ([2,67],[31,139]), ([3,13,61],[5,7,59]),
  ([2,3,19],[61,71]), ([3,61],[3,7,7,29]), ([2,2,3,5],[41,107]), ([29,43],[3,11,97]),
  ([23,73],[2,5,277]), ([11,11,13],[3,7,137]), ([7,67],[2,11,181]), ([7,13,17],[5,7,83]),
  ([2,37],[29,151]), ([7,157],[5,11,61]), ([2,2,19],[29,151]), ([13,59],[7,17,31]),
  ([2,3,19],[43,101]), ([89],[17,257]), ([2,41,53],[113]), ([157],[13,331])]
set_option maxRecDepth 5000 in
private theorem b4413 : Segment 4413 4461 := fromTable 4413 48 w4413 (by decide +kernel)

private def w4461 : Array Witness := #[
  ([2,7,17],[41,103]), ([3,7,41],[13,277]), ([2,37,59],[97]), ([17,67],[5,5,7,19]),
  ([3,181],[2,37,53]), ([3,7,113],[7,13,23]), ([2,11,13],[37,113]), ([37],[3,7,211]),
  ([2,3,3,7],[43,101]), ([5,11,31],[5,7,79]), ([2,13,19],[41,97]), ([13,13],[13,331]),
  ([2,5,29],[47,89]), ([5,7],[23,193]), ([2,31,71],[73]), ([197],[11,389]),
  ([2,157],[23,181]), ([3,13],[23,193]), ([2,2,7,11],[43,97]), ([3,43],[19,229]),
  ([2,5,31],[43,97]), ([13,89],[5,5,7,19]), ([2,2,5,13],[41,103]), ([3,3,5],[23,193]),
  ([2,37,59],[7,17]), ([2,2,7,7,13],[2,3,17,19]), ([2,47],[23,191]), ([3,19],[3,7,211]),
  ([11,37],[2,13,157]), ([3,3,41],[13,317]), ([2,41,53],[5,29]), ([5,13],[19,233]),
  ([2,31,71],[7,13]), ([3,3,7],[3,7,211]), ([2,7,37],[41,97]), ([3,7,19],[17,241]),
  ([2,31,71],[5,19]), ([13,59],[7,13,41]), ([2,29,31],[37,73]), ([2,13,43],[2,19,89]),
  ([2,13,13],[23,181]), ([3,5,67],[13,269]), ([2,31,41],[37,53]), ([3,19,31],[7,17,23]),
  ([2,37],[3,7,211]), ([23,37],[5,17,43]), ([2,2,19],[3,7,211]), ([7,127],[7,11,47])]
set_option maxRecDepth 5000 in
private theorem b4461 : Segment 4461 4509 := fromTable 4461 48 w4461 (by decide +kernel)

private def w4509 : Array Witness := #[
  ([2,5,7],[23,193]), ([37],[3,3,7,71]), ([13,31],[2,2,13,79]), ([41],[17,263]),
  ([2,31,71],[3,37]), ([3,3,7,17],[11,313]), ([2,37,47],[17,61]), ([3,5,61],[13,277]),
  ([2,3,13],[23,193]), ([3,19,43],[3,13,53]), ([2,31,71],[3,3,13]), ([3,211],[13,13,23]),
  ([2,29,73],[7,41]), ([13,19],[3,3,5,5,19]), ([2,2,3,7],[23,193]), ([11,13],[13,337]),
  ([2,31,67],[7,53]), ([5,11],[17,263]), ([2,23,97],[5,13]), ([5,109],[7,569]),
  ([2,31,59],[13,67]), ([3,19],[3,3,7,71]), ([2,2,3,29],[47,89]), ([3,5,7],[19,233]),
  ([2,23,79],[29,31]), ([7,37],[3,3,5,5,19]), ([2,19,113],[241]), ([5,31],[13,337]),
  ([2,3,61],[43,97]), ([7,13,13],[5,11,61]), ([2,29,73],[5,61]), ([3,79],[13,331]),
  ([2,13,59],[31,97]), ([19,53],[5,7,101]), ([2,19,73],[29,61]), ([2,7,89],[2,17,97]),
  ([2,23,89],[11,41]), ([13,53],[7,19,29]), ([2,37],[3,3,7,71]), ([2,31,71],[2,73]),
  ([2,31,67],[5,79]), ([3,5,13,23],[5,13]), ([29,53],[2,11,137]), ([3,7,23],[13,313]),
  ([2,41],[17,263]), ([17,37],[5,5,157]), ([2,13,79],[41,61]), ([5,5,7],[13,337])]
set_option maxRecDepth 5000 in
private theorem b4509 : Segment 4509 4557 := fromTable 4509 48 w4509 (by decide +kernel)

private def w4557 : Array Witness := #[
  ([17,19],[2,29,73]), ([3,7,113],[5,19,23]), ([2,3,7,107],[5,13]), ([2,37,59],[2,97]),
  ([2,3,79],[61,67]), ([137],[3,5,5,59]), ([2,29,71],[5,89]), ([3,61],[13,337]),
  ([2,29,67],[7,97]), ([2,23,97],[2,2,2,13]), ([2,17,131],[113]), ([31,41],[3,7,157]),
  ([2,17,97],[31,41]), ([5,211],[5,19,37]), ([2,13,89],[37,61]), ([61],[13,347]),
  ([17,31],[2,7,17,17]), ([13,113],[3,3,3,5,23]), ([2,17,103],[29,37]), ([19,61],[3,17,67]),
  ([2,13,89],[31,73]), ([7,11,19],[5,7,89]), ([13,41],[2,7,17,17]), ([17,67],[3,31,37]),
  ([2,2,19,59],[97]), ([19,53],[5,5,11,13]), ([2,31,41],[13,157]), ([2,31,71],[2,7,13]),
  ([2,19,103],[11,61]), ([3,5,13,17],[31,41]), ([17,89],[2,29,53]), ([7,11],[13,347]),
  ([3,5,13,23],[2,2,2,13]), ([3,5,13,23],[3,5,7]), ([2,7,97],[53,61]), ([2,23,97],[2,5,13]),
  ([13,29],[2,2,2,17,31]), ([37],[3,7,7,31]), ([2,2,151],[13,307]), ([97],[11,409]),
  ([2,7,97],[41,79]), ([13,89],[3,31,37]), ([2,17,131],[5,29]), ([5,53],[3,5,17,17]),
  ([2,337],[3,7,11,17]), ([5,13],[13,349]), ([2,2,19,59],[7,17]), ([3,31],[13,347])]
set_option maxRecDepth 5000 in
private theorem b4557 : Segment 4557 4605 := fromTable 4557 48 w4557 (by decide +kernel)

private def w4605 : Array Witness := #[
  ([2,17,127],[7,41]), ([5,5,61],[3,13,79]), ([2,2,3,3,7,17],[17,19]), ([409],[13,17,19]),
  ([2,3,43],[19,229]), ([3,3,11],[13,347]), ([2,17,97],[13,101]), ([3,7,11],[13,337]),
  ([2,3,5,13],[41,103]), ([3,19],[3,7,7,31]), ([17,19],[2,2,29,37]), ([17,67],[3,19,61]),
  ([17,19],[2,19,113]), ([7,17],[11,409]), ([2,29,73],[5,7,11]), ([3,3,7],[3,7,7,31]),
  ([2,2,17,67],[5,13]), ([7,7,29],[3,11,97]), ([13,29],[2,11,193]), ([5,7],[13,353]),
  ([2,13,107],[19,97]), ([3,13,19],[3,5,7,37]), ([2,19,109],[5,97]), ([3,13],[13,353]),
  ([2,11,109],[23,97]), ([19,61],[3,13,89]), ([2,37],[3,7,7,31]), ([11,31],[7,613]),
  ([2,61],[13,347]), ([157],[11,11,37]), ([2,13,137],[29,37]), ([13,19],[3,7,11,19]),
  ([2,3,79],[23,181]), ([3,19,41],[3,13,59]), ([31,47],[2,37,43]), ([5,109],[3,3,5,7,13]),
  ([2,13,13,13],[13,19]), ([97],[3,3,5,101]), ([2,3,7,11],[37,113]), ([7,137],[5,11,67]),
  ([13,29],[2,2,11,97]), ([13,13],[11,11,37]), ([2,13,131],[17,73]), ([7,37],[3,7,11,19]),
  ([2,11,139],[37,43]), ([5,199],[5,17,43]), ([2,13,139],[17,61]), ([3,3,17],[11,409])]
set_option maxRecDepth 5000 in
private theorem b4605 : Segment 4605 4653 := fromTable 4605 48 w4605 (by decide +kernel)

private def w4653 : Array Witness := #[
  ([2,13,13,13],[7,37]), ([3,7,109],[5,11,43]), ([23,79],[2,3,11,43]), ([47],[11,419]),
  ([2,13,151],[17,43]), ([577],[7,11,53]), ([5,73],[2,19,113]), ([3,7,43],[13,17,17]),
  ([2,31,67],[3,13,13]), ([13,59],[5,19,41]), ([2,29,73],[3,11,13]), ([7,17],[3,3,5,101]),
  ([2,13,167],[17,19]), ([31,37],[3,3,17,23]), ([7,43],[2,37,59]), ([37],[11,421]),
  ([2,19,103],[5,151]), ([11,109],[3,13,89]), ([2,3,19],[3,7,7,31]), ([97],[3,5,5,61]),
  ([2,11,31],[13,307]), ([7,157],[5,5,11,13]), ([2,5,43],[3,5,283]), ([13,107],[3,3,5,73]),
  ([283],[2,13,13,13]), ([73],[3,5,307]), ([2,19,113],[5,7,11]), ([3,13,61],[3,13,59]),
  ([2,13,139],[11,97]), ([13,29],[3,5,7,41]), ([11,31],[2,13,167]), ([17,19],[7,7,89]),
  ([2,137],[11,401]), ([2,2,17,67],[2,5,13]), ([7,53],[2,2,13,83]), ([3,19],[11,421]),
  ([5,7,13],[2,29,73]), ([3,7,53],[7,7,73]), ([2,5,31],[13,337]), ([2,5,7,31],[2,13,97]),
  ([2,2,13,89],[5,13]), ([7,17],[3,5,5,61]), ([2,11,157],[17,73]), ([7,13],[3,5,307]),
  ([2,3,31],[13,347]), ([5,157],[7,13,43]), ([17,37],[2,5,11,37]), ([5,19],[3,5,307])]
set_option maxRecDepth 5000 in
private theorem b4653 : Segment 4653 4701 := fromTable 4653 48 w4653 (by decide +kernel)

private def w4701 : Array Witness := #[
  ([2,7,47],[13,311]), ([5,13,13],[7,19,29]), ([241],[2,23,97]), ([17,47],[5,11,71]),
  ([2,37],[11,421]), ([5,5,5,13],[3,13,79]), ([2,13,167],[5,73]), ([73],[3,3,5,103]),
  ([7,97],[2,5,13,31]), ([17,37],[7,11,53]), ([257],[2,17,131]), ([2,19,23],[2,19,101]),
  ([2,11,181],[17,43]), ([3,79],[11,11,37]), ([2,11,211],[73]), ([3,109],[3,7,11,19]),
  ([2,13,173],[3,73]), ([7,13,13],[5,7,101]), ([2,2,5,79],[43,73]), ([2,7,67],[2,31,61]),
  ([2,13,13,13],[3,109]), ([3,3,37],[3,7,11,19]), ([2,13,163],[5,97]), ([3,5,7,29],[23,73]),
  ([2,11,197],[17,23]), ([5,73],[7,7,89]), ([2,11,193],[13,37]), ([3,3,17],[3,5,5,61]),
  ([2,7,7,19],[47,61]), ([5,19],[3,3,5,103]), ([2,2,13,79],[7,89]), ([13,59],[5,13,61]),
  ([2,11,211],[7,13]), ([13,19],[7,641]), ([3,11,19],[2,2,13,79]), ([17,67],[3,11,109]),
  ([19,29],[2,7,13,23]), ([13,71],[5,7,109]), ([2,97],[3,3,5,101]), ([3,11,71],[3,17,47]),
  ([2,3,5,5,29],[17,23]), ([2,2,7,37],[2,17,109]), ([2,7,89],[13,269]), ([2,17,131],[2,5,29]),
  ([13,43],[2,7,13,23]), ([3,37],[3,3,5,103]), ([3,127],[2,37,59]), ([3,7,11,13],[5,349])]
set_option maxRecDepth 5000 in
private theorem b4701 : Segment 4701 4749 := fromTable 4701 48 w4701 (by decide +kernel)

private def w4749 : Array Witness := #[
  ([7,41],[2,23,97]), ([5,229],[5,7,103]), ([2,3,5,151],[13,17]), ([3,29],[3,5,311]),
  ([2,11,211],[3,37]), ([13,89],[3,11,109]), ([2,7,149],[17,157]), ([3,5,7,43],[241]),
  ([2,11,193],[7,73]), ([5,13,13],[7,13,43]), ([2,2,11,107],[3,17]), ([7,97],[7,11,53]),
  ([13,19],[2,37,61]), ([3,19,23],[7,17,29]), ([2,3,3,37],[17,241]), ([3,7,139],[3,3,5,41]),
  ([2,7,11,11],[37,83]), ([17,67],[3,3,13,31]), ([5,61],[2,23,97]), ([3,5,7,23],[13,181]),
  ([2,97],[3,5,5,61]), ([337],[11,13,31]), ([2,13,173],[3,7,13]), ([7,41],[3,5,13,23]),
  ([13,19],[2,31,73]), ([13,53],[5,19,43]), ([2,3,7,19],[41,97]), ([163],[7,659]),
  ([2,2,2,11,53],[113]), ([17,61],[3,29,43]), ([2,2,11,97],[7,73]), ([11,19],[7,653]),
  ([2,73],[3,3,5,103]), ([13,59],[5,11,73]), ([2,19,73],[7,7,41]), ([13,89],[3,3,13,31]),
  ([7,37],[2,31,73]), ([3,5,7,41],[13,37]), ([5,5,13],[2,23,97]), ([3,7,19],[3,7,11,19]),
  ([3,5,37],[2,29,73]), ([5,61],[3,5,13,23]), ([2,157],[11,11,37]), ([3,7,59],[11,17,19]),
  ([2,2,79],[11,11,37]), ([2,2,163],[2,19,109]), ([3,151],[2,13,167]), ([13,13],[7,661])]
set_option maxRecDepth 5000 in
private theorem b4749 : Segment 4749 4797 := fromTable 4749 48 w4749 (by decide +kernel)

private def w4797 : Array Witness := #[
  ([13,23],[2,13,173]), ([3,3,137],[5,23,31]), ([13,31],[2,2,7,157]), ([3,5,7],[3,5,313]),
  ([11,61],[2,5,7,59]), ([3,5,7,43],[7,41]), ([11,37],[2,2,7,157]), ([17,31],[7,13,47]),
  ([2,19,109],[3,13,17]), ([23,37],[5,7,113]), ([2,3,5,157],[97]), ([11,97],[3,29,43]),
  ([7,61],[2,7,313]), ([13,29],[11,13,31]), ([2,5,211],[37,73]), ([409],[7,17,37]),
  ([2,7,17],[3,5,5,61]), ([3,7,89],[5,19,31]), ([2,13,13],[11,11,37]), ([5,7,13],[7,7,89]),
  ([2,7,13],[3,3,5,103]), ([3,5,199],[3,13,47]), ([2,37,53],[3,13,23]), ([19,53],[3,31,41]),
  ([5,127],[2,7,13,23]), ([3,43],[13,19,19]), ([7,7,13],[2,7,13,23]), ([2,11,211],[2,7,13]),
  ([2,5,13],[3,5,313]), ([5,37],[3,7,13,17]), ([13,113],[2,23,73]), ([2,19,47],[2,3,3,13,13]),
  ([2,23,61],[7,17,17]), ([5,167],[5,17,47]), ([3,3,41],[2,23,97]), ([373],[7,7,7,13]),
  ([2,11,43],[13,13,23]), ([3,229],[11,13,29]), ([13,19],[2,2,31,37]), ([3,13,19],[3,3,5,7,13]),
  ([2,2,3,5,79],[97]), ([17,19],[3,5,7,43]), ([2,19,59],[7,7,53]), ([3,7,7],[13,19,19]),
  ([3,109],[2,37,61]), ([2,11,37],[2,2,19,53]), ([197],[2,23,101]), ([3,5,7,37],[7,137])]
set_option maxRecDepth 5000 in
private theorem b4797 : Segment 4797 4845 := fromTable 4797 48 w4797 (by decide +kernel)

private def w4845 : Array Witness := #[
  ([2,7,191],[13,167]), ([3,397],[5,17,43]), ([7,37],[2,2,31,37]), ([109],[7,677]),
  ([3,5,37],[2,19,113]), ([5,7],[3,3,5,107]), ([13,113],[2,19,89]), ([5,17,19],[3,13,83]),
  ([3,109],[2,31,73]), ([3,13],[3,3,5,107]), ([2,29,67],[3,17,19]), ([2,19,23],[2,11,181]),
  ([2,3,17],[3,5,317]), ([3,7,67],[7,17,29]), ([2,19,29],[13,17,17]), ([3,73],[3,7,13,17]),
  ([5,61],[2,2,17,67]), ([13,83],[3,13,97]), ([11,43],[2,5,439]), ([3,79],[7,661]),
  ([2,2,43],[13,19,19]), ([13,47],[5,23,37]), ([3,103],[2,43,53]), ([2,19,113],[2,7,41]),
  ([241],[2,2,13,89]), ([5,157],[5,19,43]), ([2,3,5,5,31],[13,17]), ([7,19],[7,677]),
  ([31,53],[2,5,17,19]), ([2,2,127],[2,37,59]), ([2,13,43],[13,17,17]), ([3,3,13,13],[5,11,61]),
  ([11,73],[2,3,7,97]), ([3,19,37],[3,13,71]), ([3,3,5,13],[2,19,113]), ([5,73],[3,5,7,43]),
  ([2,7,71],[13,13,23]), ([3,19,31],[5,7,89]), ([13,19],[2,2,19,61]), ([3,5,7,43],[3,3,41]),
  ([2,5,7],[3,3,5,107]), ([3,7,101],[5,7,79]), ([2,23,67],[5,19,19]), ([37],[3,3,7,7,11]),
  ([2,2,7,7],[13,19,19]), ([5,5,43],[5,7,109]), ([3,103],[2,29,79]), ([2,17,127],[2,7,41])]
set_option maxRecDepth 5000 in
private theorem b4845 : Segment 4845 4893 := fromTable 4845 48 w4845 (by decide +kernel)

private def w4893 : Array Witness := #[
  ([2,3,13],[3,3,5,107]), ([3,61],[7,673]), ([7,37],[2,2,19,61]), ([11,13],[7,7,97]),
  ([2,11,11,13],[17,103]), ([3,7,53],[5,757]), ([17,37],[2,5,7,61]), ([2,29,71],[2,17,23]),
  ([37,47],[2,3,17,31]), ([13,29],[5,5,181]), ([2,17,107],[5,11,23]), ([67],[7,691]),
  ([23,61],[2,17,103]), ([2,2,3,7,41],[2,17,43]), ([2,7,37],[3,7,11,19]), ([5,31],[7,7,97]),
  ([3,5,53],[2,11,11,17]), ([3,3,19],[7,677]), ([2,11,11,19],[313]), ([7,157],[3,31,41]),
  ([19,73],[2,41,43]), ([3,7,13],[3,7,13,17]), ([7,41],[2,2,13,89]), ([3,5,37],[7,7,89]),
  ([2,3,7,7,13],[3,5,73]), ([5,103],[7,17,37]), ([193],[2,17,139]), ([3,3,13,19],[3,29,31]),
  ([19,29],[2,5,19,23]), ([577],[5,11,79]), ([5,53],[2,17,137]), ([2,5,83],[2,23,89]),
  ([19,73],[2,29,61]), ([3,5,19],[3,7,13,17]), ([3,5,31],[2,23,97]), ([5,5,7],[7,7,97]),
  ([13,43],[2,5,19,23]), ([5,13,13],[5,19,43]), ([3,5,223],[2,13,61]), ([2,5,11,13],[2,17,103]),
  ([5,61],[2,2,13,89]), ([3,11,43],[5,19,37]), ([2,2,3,5,79],[3,5,13]), ([3,61],[7,7,97]),
  ([37,47],[2,3,13,41]), ([2,17,19],[2,2,29,37]), ([13,73],[2,3,5,7,19]), ([397],[7,11,59])]
set_option maxRecDepth 5000 in
private theorem b4893 : Segment 4893 4941 := fromTable 4893 48 w4893 (by decide +kernel)

private def w4941 : Array Witness := #[
  ([2,13,151],[5,7,29]), ([3,7,97],[5,7,83]), ([13,109],[2,41,43]), ([37],[7,701]),
  ([2,7,277],[11,97]), ([19,53],[3,13,101]), ([13,17],[2,17,139]), ([3,3,157],[5,7,101]),
  ([7,97],[2,5,7,61]), ([5,139],[5,23,37]), ([2,3,43],[13,19,19]), ([457],[5,29,31]),
  ([13,19],[2,13,181]), ([3,3,97],[7,11,53]), ([13,109],[2,29,61]), ([3,3,5,7],[3,7,13,17]),
  ([3,3,5,11],[2,23,97]), ([13,89],[3,7,181]), ([2,7,7,7,7],[157]), ([2,283],[2,13,13,13]),
  ([3,5,61],[2,7,17,17]), ([337],[5,5,5,37]), ([149],[2,29,83]), ([157],[11,19,23]),
  ([7,37],[2,13,181]), ([13,47],[5,13,67]), ([7,7,17],[2,3,13,53]), ([2,7,43],[2,37,59]),
  ([2,11,11,19],[7,53]), ([3,7,53],[7,19,29]), ([2,7,7,7,7],[13,13]), ([97],[3,5,5,5,13]),
  ([3,17,19],[2,2,7,11,13]), ([17,37],[5,11,79]), ([137],[2,41,59]), ([13,13],[11,19,23]),
  ([2,5,283],[19,113]), ([3,3,5,5],[7,7,97]), ([2,11,13,13],[13,97]), ([19,23],[7,11,59]),
  ([3,7,23],[2,13,173]), ([17,67],[3,3,7,61]), ([2,7,349],[97]), ([3,7,11],[7,7,97]),
  ([3,11,13],[2,2,17,67]), ([37],[7,7,101]), ([2,3,7,7],[13,19,19]), ([2,13,167],[2,17,19])]
set_option maxRecDepth 5000 in
private theorem b4941 : Segment 4941 4989 := fromTable 4941 48 w4941 (by decide +kernel)

private def w4989 : Array Witness := #[
  ([163],[2,19,127]), ([5,13,29],[3,3,3,5,23]), ([2,2,7],[7,709]), ([17,19],[7,23,29]),
  ([2,11,11,19],[5,79]), ([7,17],[3,5,5,5,13]), ([2,17,67],[11,13,19]), ([7,13,13],[3,31,41]),
  ([2,2,61],[7,7,97]), ([13,41],[5,19,47]), ([2,2,7,167],[17,19]), ([3,241],[7,13,47]),
  ([29,47],[2,17,107]), ([13,29],[5,5,5,37]), ([13,37],[2,7,17,19]), ([2,29,73],[2,5,7,11]),
  ([2,7,349],[7,17]), ([3,19],[7,7,101]), ([2,7,353],[5,13]), ([2,13,19],[2,37,61]),
  ([13,59],[2,3,7,101]), ([3,5,5,7],[3,5,13,23]), ([2,5,37],[3,7,13,17]), ([7,67],[7,11,59]),
  ([2,7,347],[5,31]), ([3,7,79],[5,11,61]), ([2,7,7,47],[409]), ([23,37],[5,7,7,17]),
  ([3,97],[2,17,139]), ([13,89],[3,3,3,11,13]), ([7,97],[2,2,5,7,31]), ([2,13,19],[2,31,73]),
  ([2,5,11,17],[23,137]), ([2,13,29],[2,2,11,97]), ([2,37],[7,7,101]), ([7,97],[5,11,79]),
  ([127],[2,31,79]), ([3,7,53],[7,13,43]), ([7,107],[2,3,23,31]), ([3,3,17],[3,5,5,5,13]),
  ([5,17,23],[2,29,53]), ([5,37],[3,5,17,19]), ([2,31,37],[7,17,23]), ([2,7,37],[2,37,61]),
  ([7,73],[2,7,17,19]), ([5,73],[7,23,29]), ([3,7,19],[2,2,19,61]), ([13,67],[5,7,7,17])]
set_option maxRecDepth 5000 in
private theorem b4989 : Segment 4989 5037 := fromTable 4989 48 w4989 (by decide +kernel)

private def w5037 : Array Witness := #[
  ([2,37,43],[5,7,53]), ([7,157],[3,13,101]), ([2,11,13],[7,7,97]), ([5,7,37],[5,7,107]),
  ([17,19],[2,7,337]), ([3,7,29],[11,13,31]), ([13,19],[2,2,11,109]), ([3,79],[11,19,23]),
  ([2,3,11,19],[17,223]), ([3,5,7,41],[3,13,19]), ([2,7,353],[3,5,7]), ([2,5,73],[2,17,127]),
  ([2,2,2,7,89],[5,13]), ([5,139],[5,13,67]), ([23,79],[2,3,7,7,11]), ([3,89],[3,5,11,29]),
  ([131],[2,23,107]), ([3,3,5,7,13],[7,137]), ([2,19,61],[7,17,23]), ([3,3,13,13],[5,7,101]),
  ([17,103],[2,3,19,29]), ([3,7,109],[3,13,71]), ([2,37,47],[3,17,31]), ([29,31],[3,19,73]),
  ([2,2,7,11],[7,7,97]), ([3,7,67],[5,17,43]), ([2,3,19],[7,7,101]), ([3,73],[3,5,17,19]),
  ([2,31,59],[3,7,67]), ([19,53],[3,3,11,41]), ([109],[2,37,67]), ([3,7,11,13],[5,7,59]),
  ([2,11,11,19],[3,157]), ([3,5,37],[3,5,7,43]), ([7,41],[2,2,2,2,13,23]), ([13,19],[5,5,193]),
  ([2,7,307],[5,5,31]), ([13,29],[7,11,61]), ([13,53],[2,3,17,43]), ([3,5,5,37],[3,13,59]),
  ([13,107],[2,19,97]), ([3,5,43],[11,13,31]), ([2,3,73],[3,7,13,17]), ([2,7,349],[2,97]),
  ([193],[2,2,2,13,47]), ([277],[5,31,31]), ([101],[2,47,53]), ([13,71],[3,19,73])]
set_option maxRecDepth 5000 in
private theorem b5037 : Segment 5037 5085 := fromTable 5037 48 w5037 (by decide +kernel)

private def w5085 : Array Witness := #[
  ([37],[2,2,2,631]), ([13,79],[3,3,11,41]), ([2,13,59],[11,17,19]), ([3,11,67],[3,7,137]),
  ([3,7,43],[2,7,13,23]), ([3,5,5,31],[5,7,79]), ([7,19],[2,37,67]), ([5,13,23],[3,11,109]),
  ([2,2,19,31],[7,17,23]), ([3,11,61],[3,13,79]), ([3,89],[2,2,17,71]), ([13,107],[3,5,13,19]),
  ([13,107],[2,17,109]), ([3,5,79],[7,13,43]), ([97],[2,41,61]), ([2,17,31],[2,7,17,17]),
  ([3,5,23],[2,2,29,41]), ([2,19,23],[2,2,7,151]), ([5,19,19],[2,17,97]), ([3,3,7,23],[5,17,43]),
  ([127],[2,19,131]), ([2,7,37],[2,2,31,37]), ([5,5,5],[2,47,53]), ([2,31,67],[2,3,3,53]),
  ([13,17],[2,2,2,13,47]), ([3,5,103],[5,23,31]), ([3,7,19],[2,2,2,19,31]), ([2,137],[2,41,59]),
  ([2,11,181],[3,13,29]), ([193],[7,19,37]), ([5,7,67],[2,5,277]), ([2,11,197],[2,17,23]),
  ([31,53],[2,3,3,193]), ([5,7],[13,17,23]), ([2,3,61],[7,7,97]), ([5,19,19],[3,5,13,17]),
  ([7,17],[2,41,61]), ([3,13],[13,17,23]), ([109],[2,23,109]), ([5,7,13],[7,23,29]),
  ([2,23,79],[3,7,71]), ([13,19],[7,17,41]), ([2,17,67],[7,11,37]), ([3,3,5],[13,17,23]),
  ([3,3,19],[2,37,67]), ([3,5,19],[3,5,17,19]), ([11,13],[2,2,29,43]), ([157],[5,5,199])]
set_option maxRecDepth 5000 in
private theorem b5085 : Segment 5085 5133 := fromTable 5085 48 w5085 (by decide +kernel)

private def w5133 : Array Witness := #[
  ([3,19,23],[2,3,7,7,13]), ([7,47],[5,31,31]), ([2,2,13],[13,17,23]), ([2,2,17,61],[2,2,13,19]),
  ([3,19,43],[2,17,79]), ([7,37],[7,17,41]), ([2,2,2,7],[13,17,23]), ([3,199],[7,11,59]),
  ([2,2,89],[3,5,11,29]), ([13,17],[7,19,37]), ([5,31],[2,2,29,43]), ([13,13],[5,5,199]),
  ([2,13,13],[11,19,23]), ([3,3,67],[7,11,59]), ([7,19],[2,23,109]), ([157],[7,23,31]),
  ([5,37],[2,2,17,73]), ([29,31],[3,13,109]), ([23,67],[2,5,19,19]), ([2,127],[2,31,79]),
  ([79],[2,43,59]), ([409],[5,13,73]), ([3,3,17],[2,41,61]), ([13,17],[3,5,7,47]),
  ([2,7,11,19],[23,97]), ([5,67],[7,13,53]), ([2,29,43],[5,13,41]), ([13,13],[7,23,31]),
  ([2,3,13],[13,17,23]), ([5,229],[3,13,103]), ([23,59],[2,11,173]), ([3,3,3,23],[7,11,59]),
  ([2,29,31],[7,13,37]), ([2,5,61],[2,2,17,67]), ([2,3,5,13,13],[97]), ([7,137],[3,23,61]),
  ([2,11,11,13],[7,17,17]), ([3,5,43],[5,5,181]), ([3,61],[2,2,29,43]), ([2,43,43],[2,11,67]),
  ([2,3,3,5],[13,17,23]), ([13,71],[3,13,109]), ([5,7,17],[2,2,5,229]), ([2,109],[2,37,67]),
  ([2,3,17,19],[41,79]), ([113],[5,1013]), ([113],[2,17,149]), ([5,11,13],[5,19,47])]
set_option maxRecDepth 5000 in
private theorem b5133 : Segment 5133 5181 := fromTable 5133 48 w5133 (by decide +kernel)

private def w5181 : Array Witness := #[
  ([97],[2,2,31,41]), ([3,229],[5,29,31]), ([3,73],[2,2,17,73]), ([2,101],[2,47,53]),
  ([3,3,19],[2,23,109]), ([3,277],[5,13,67]), ([2,13,29],[11,13,31]), ([19,43],[3,31,47]),
  ([2,3,5,13,13],[7,17]), ([3,7,7,17],[3,3,13,23]), ([2,23,73],[3,13,47]), ([3,5,61],[7,13,47]),
  ([31,41],[2,37,53]), ([7,137],[5,7,11,11]), ([157],[2,11,229]), ([2,97],[2,41,61]),
  ([3,5,13],[2,41,61]), ([3,7,53],[5,19,43]), ([337],[2,11,13,17]), ([2,13,19],[2,13,181]),
  ([109],[2,2,19,67]), ([3,7,101],[3,13,79]), ([7,17],[2,2,31,41]), ([3,7,59],[5,13,61]),
  ([2,2,7,59],[11,17,19]), ([3,109],[7,17,41]), ([13,13],[2,11,229]), ([2,11,193],[2,13,37]),
  ([7,109],[2,3,3,13,19]), ([5,29],[5,1013]), ([5,29],[2,17,149]), ([97],[3,5,11,31]),
  ([67],[2,31,83]), ([17,37],[5,7,131]), ([2,19,89],[3,13,47]), ([5,211],[3,19,73]),
  ([17,79],[2,13,149]), ([3,3,97],[5,11,79]), ([3,7,11],[2,2,29,43]), ([3,5,193],[3,5,5,31]),
  ([2,7,13,19],[41,43]), ([3,139],[5,31,31]), ([2,13,59],[7,17,31]), ([3,5,37],[7,23,29]),
  ([7,19],[2,2,19,67]), ([3,97],[3,5,7,47]), ([13,29],[2,5,5,97]), ([3,79],[7,23,31])]
set_option maxRecDepth 5000 in
private theorem b5181 : Segment 5181 5229 := fromTable 5181 48 w5181 (by decide +kernel)

private def w5229 : Array Witness := #[
  ([5,37],[2,2,13,97]), ([3,3,3,13],[7,17,41]), ([97],[2,17,151]), ([2,79],[2,43,59]),
  ([3,7,131],[2,17,73]), ([7,17],[3,5,11,31]), ([13,101],[2,37,53]), ([5,5,43],[3,19,73]),
  ([3,73],[2,13,193]), ([3,19,31],[3,13,89]), ([13,29],[2,11,13,17]), ([2,7,17],[2,41,61]),
  ([19,29],[2,5,7,67]), ([3,7,47],[5,23,37]), ([7,67],[2,7,11,31]), ([2,31,61],[2,17,43]),
  ([2,2,7,29],[11,13,31]), ([7,7,29],[3,3,5,5,17]), ([5,17],[2,29,89]), ([2,3,151],[2,13,167]),
  ([13,43],[2,5,7,67]), ([3,5,13,19],[3,5,103]), ([2,23,79],[3,7,7,11]), ([13,71],[3,3,13,37]),
  ([7,17],[2,17,151]), ([3,3,5,13],[7,23,29]), ([7,13,19],[2,41,43]), ([61],[5,1039]),
  ([2,7,19,19],[7,29]), ([23,37],[3,13,113]), ([2,13,89],[5,19,31]), ([11,13],[7,17,43]),
  ([2,3,5,61],[47,73]), ([137],[5,5,5,41]), ([137],[2,11,233]), ([7,97],[5,7,131]),
  ([11,13],[2,13,197]), ([3,19,23],[5,7,113]), ([7,13,19],[2,29,61]), ([17,19],[5,23,43]),
  ([2,7,19,19],[5,43]), ([3,5,79],[5,19,43]), ([2,5,7,13],[7,7,89]), ([5,31],[7,17,43]),
  ([11,61],[2,3,13,59]), ([2,11,13],[2,2,29,43]), ([3,79],[2,11,229]), ([13,107],[3,5,7,37])]
set_option maxRecDepth 5000 in
private theorem b5229 : Segment 5229 5277 := fromTable 5229 48 w5229 (by decide +kernel)

private def w5277 : Array Witness := #[
  ([5,31],[2,13,197]), ([3,7,17],[7,19,37]), ([73],[2,19,137]), ([2,67],[2,31,83]),
  ([2,3,79],[11,19,23]), ([2,2,79],[2,13,191]), ([37],[2,43,61]), ([3,3,3,3,5],[7,17,41]),
  ([2,2,7,109],[7,11,29]), ([41],[5,1049]), ([3,3,17],[2,17,151]), ([11,13],[3,5,7,7,7]),
  ([2,157],[5,5,199]), ([5,13,13],[5,7,127]), ([37],[2,37,71]), ([5,5,7],[7,17,43]),
  ([2,19,83],[3,23,31]), ([2,2,3,53],[2,17,137]), ([2,11,13,17],[433]), ([281],[5,17,59]),
  ([7,13],[2,19,137]), ([2,5,31],[2,2,29,43]), ([2,7,19,19],[5,7,7]), ([3,61],[7,17,43]),
  ([5,19],[2,19,137]), ([7,7,19],[3,31,47]), ([3,19],[2,43,61]), ([2,13,13],[2,13,191]),
  ([2,157],[7,23,31]), ([3,7,23],[7,13,53]), ([7,19],[2,13,199]), ([13,67],[3,3,17,29]),
  ([3,3,7],[2,43,61]), ([5,73],[5,23,43]), ([3,19],[2,37,71]), ([37],[5,5,211]),
  ([2,29,31],[5,19,37]), ([3,17,19],[5,11,79]), ([2,17,19],[7,23,29]), ([157],[7,11,67]),
  ([3,37],[2,19,137]), ([13,59],[3,37,41]), ([2,13,19],[5,5,193]), ([2,37],[2,43,61]),
  ([7,73],[2,5,13,37]), ([2,2,19],[2,43,61]), ([3,3,13],[2,19,137]), ([2,3,7,19],[2,31,73])]
set_option maxRecDepth 5000 in
private theorem b5277 : Segment 5277 5325 := fromTable 5277 48 w5277 (by decide +kernel)

private def w5325 : Array Witness := #[
  ([271],[2,7,19,19]), ([3,7,41],[5,19,47]), ([2,5,523],[97]), ([13,13],[7,11,67]),
  ([2,13,13],[7,23,31]), ([2,2,19],[2,37,71]), ([2,17,31],[7,13,47]), ([3,19],[5,5,211]),
  ([7,11,23],[2,13,137]), ([13,23],[5,19,53]), ([2,37,41],[3,13,59]), ([3,7],[5,1063]),
  ([199],[2,7,367]), ([3,3,7],[5,5,211]), ([2,17,37],[7,11,53]), ([3,13,41],[3,29,43]),
  ([3,3,3,5],[2,19,137]), ([3,5,43],[7,11,61]), ([2,11,13,17],[13,37]), ([13,53],[5,7,7,19]),
  ([23,73],[2,3,13,47]), ([19,29],[5,7,137]), ([3,3,5,5],[2,13,197]), ([3,7,11],[7,17,43]),
  ([97],[2,2,13,101]), ([5,17,19],[3,3,5,83]), ([2,2,19],[5,5,211]), ([2,73],[2,19,137]),
  ([31,41],[2,13,157]), ([13,43],[5,7,137]), ([5,109],[2,5,13,37]), ([2,5,29],[2,17,149]),
  ([2,23,37],[5,17,43]), ([2,7,19],[2,2,19,67]), ([2,277],[5,31,31]), ([2,3,19],[2,43,61]),
  ([2,2,61],[7,17,43]), ([3,7,67],[5,7,113]), ([2,13,17],[7,19,37]), ([2,31,61],[2,7,113]),
  ([107],[2,11,239]), ([2,2,3,17],[2,29,89]), ([2,2,2,5,127],[7,41]), ([2,3,19],[2,37,71]),
  ([37],[2,2,31,43]), ([5,67],[5,19,53]), ([7,17],[2,2,13,101]), ([2,3,3,7],[2,43,61])]
set_option maxRecDepth 5000 in
private theorem b5325 : Segment 5325 5373 := fromTable 5325 48 w5325 (by decide +kernel)

private def w5373 : Array Witness := #[
  ([2,13,19],[7,17,41]), ([2,2,3,5,19],[2,29,73]), ([2,2,5,13],[3,5,11,31]), ([3,7,11],[3,5,7,7,7]),
  ([2,13,17],[3,5,7,47]), ([2,3,3,47],[2,2,11,103]), ([31,41],[2,2,13,79]), ([3,5,61],[5,19,47]),
  ([11,41],[2,5,17,29]), ([2,2,7,13],[2,13,193]), ([7,13,23],[2,5,7,47]), ([5,211],[3,3,13,37]),
  ([2,2,2,5,131],[5,29]), ([5,5,7,7],[3,19,73]), ([17,37],[2,3,13,61]), ([2,7,13],[2,19,137]),
  ([3,19],[2,2,31,43]), ([3,5,7,29],[5,7,67]), ([2,13,101],[5,7,79]), ([17,31],[5,7,139]),
  ([5,163],[2,3,7,109]), ([2,2,5,13],[2,17,151]), ([3,3,7],[2,2,31,43]), ([3,79],[7,11,67]),
  ([2,7,37],[7,17,41]), ([13,41],[5,7,139]), ([97],[2,11,241]), ([5,7,13],[5,23,43]),
  ([2,5,5,107],[3,17]), ([5,199],[3,13,113]), ([5,13],[2,17,157]), ([19,43],[3,11,139]),
  ([19,73],[2,7,7,41]), ([2,37],[2,2,31,43]), ([2,11,13,17],[5,109]), ([5,13,19],[3,13,107]),
  ([2,13,79],[5,11,61]), ([3,3,5,37],[5,7,107]), ([2,2,7,19],[7,17,41]), ([37],[5,5,5,43]),
  ([2,2,5,5,53],[113]), ([17,67],[3,3,5,5,19]), ([2,3,5,19],[3,5,17,19]), ([3,3,7,17],[5,11,79]),
  ([2,19,23],[7,11,59]), ([2,5,5,107],[2,2,17]), ([2,17,97],[3,7,101]), ([2,19,101],[2,7,113])]
set_option maxRecDepth 5000 in
private theorem b5373 : Segment 5373 5421 := fromTable 5373 48 w5373 (by decide +kernel)

private def w5421 : Array Witness := #[
  ([7,17],[2,11,241]), ([2,2,3,5,7],[2,41,61]), ([2,3,5,73],[53,61]), ([3,3,11,17],[3,29,43]),
  ([2,2,7,11],[7,17,43]), ([2,17,47],[2,2,3,11,29]), ([2,5,31],[7,17,43]), ([2,3,37],[2,19,137]),
  ([73],[2,2,13,103]), ([5,127],[5,7,137]), ([11,19],[2,7,373]), ([13,19],[5,17,61]),
  ([37],[2,2,19,71]), ([5,13],[7,13,59]), ([5,101],[2,5,17,29]), ([3,5,11,19],[3,13,59]),
  ([5,13],[2,2,17,79]), ([3,3,7],[5,5,5,43]), ([7,31],[2,7,373]), ([5,157],[5,7,7,19]),
  ([2,5,5,103],[3,97]), ([3,3,137],[3,23,61]), ([3,5,7],[2,17,157]), ([7,37],[5,17,61]),
  ([2,2,5,5,53],[5,29]), ([2,3,19],[2,2,31,43]), ([7,13],[2,2,13,103]), ([2,31,61],[2,7,7,17]),
  ([2,37],[5,5,5,43]), ([2,3,7,11],[2,2,29,43]), ([5,19],[2,2,13,103]), ([2,5,5,107],[2,3,17]),
  ([5,5],[2,2,23,59]), ([3,7,109],[3,5,211]), ([3,3,17],[2,11,241]), ([2,3,73],[2,13,193]),
  ([193],[2,2,2,2,7,47]), ([3,3,97],[5,7,131]), ([3,3,7],[2,2,19,71]), ([2,7,19,19],[2,7,29]),
  ([3,11],[2,2,23,59]), ([13,53],[3,37,43]), ([2,7,47],[5,31,31]), ([2,3,7,23],[2,13,173]),
  ([2,3,79],[7,23,31]), ([3,7,83],[3,17,73]), ([3,5],[2,2,29,47]), ([11,67],[3,19,83])]
set_option maxRecDepth 5000 in
private theorem b5421 : Segment 5421 5469 := fromTable 5421 48 w5421 (by decide +kernel)

private def w5469 : Array Witness := #[
  ([163],[2,7,379]), ([5,67],[5,13,79]), ([3,7,29],[2,11,13,17]), ([2,2,5],[2,2,29,47]),
  ([2,157],[7,11,67]), ([3,5,7],[7,13,59]), ([2,2,79],[7,11,67]), ([7,127],[3,11,139]),
  ([2,13,47],[5,23,37]), ([2,5,5],[2,2,23,59]), ([7,47],[2,5,5,103]), ([2,23,79],[2,13,71]),
  ([2,7,67],[7,11,59]), ([2,3,5],[2,2,29,47]), ([2,3,61],[7,17,43]), ([2,7,19,19],[2,5,43]),
  ([2,3,7,59],[31,97]), ([13,107],[3,3,5,7,13]), ([7,17],[2,2,2,11,61]), ([2,13,43],[2,5,19,23]),
  ([2,3,19],[5,5,5,43]), ([2,7,17],[2,2,13,101]), ([19,31],[2,3,19,43]), ([2,7,317],[2,17,31]),
  ([2,5,67],[7,13,53]), ([2,3,11],[2,2,23,59]), ([3,5,43],[2,5,5,97]), ([2,97],[2,11,241]),
  ([2,13,13],[7,11,67]), ([29,31],[3,3,7,73]), ([2,5,13],[7,13,59]), ([3,5,37],[5,23,43]),
  ([2,3,3,7],[5,5,5,43]), ([2,73],[2,2,13,103]), ([3,103],[2,7,7,53]), ([37],[7,11,71]),
  ([2,7,11,31],[17,43]), ([577],[3,31,53]), ([3,5,43],[2,11,13,17]), ([11,13],[5,29,37]),
  ([2,2,5,7],[7,13,59]), ([13,59],[3,3,17,31]), ([2,3,61],[3,5,7,7,7]), ([3,109],[5,17,61]),
  ([151],[2,7,383]), ([3,3,127],[3,31,47]), ([29,43],[2,2,11,97]), ([2,3,3,19],[2,13,199])]
set_option maxRecDepth 5000 in
private theorem b5469 : Segment 5469 5517 := fromTable 5469 48 w5469 (by decide +kernel)

private def w5517 : Array Witness := #[
  ([13,13],[2,2,7,191]), ([113],[5,23,47]), ([2,7,13,29],[241]), ([5,31],[5,29,37]),
  ([2,3,229],[11,13,29]), ([13,71],[3,3,7,73]), ([37],[2,13,211]), ([3,19],[7,11,71]),
  ([2,2,3,13],[7,13,59]), ([3,7,83],[3,13,97]), ([2,11,13,17],[5,7,19]), ([17,67],[3,7,11,19]),
  ([2,2,2,73],[5,23,43]), ([3,3,7],[7,11,71]), ([2,13,41],[5,19,47]), ([3,3,3,43],[3,31,47]),
  ([2,3,109],[7,17,41]), ([2,31,59],[2,2,7,67]), ([2,2,3,5,7],[3,5,11,31]), ([3,3,3,13],[5,17,61]),
  ([2,2,2,3,7],[7,13,59]), ([2,7,13],[2,2,13,103]), ([2,7,17,23],[5,13]), ([5,5,7],[5,29,37]),
  ([2,37],[7,11,71]), ([7,127],[3,3,11,47]), ([3,19],[2,13,211]), ([2,7,73],[2,7,17,19]),
  ([2,3,3,37],[7,17,41]), ([13,89],[3,7,11,19]), ([2,5,13,13],[7,19,29]), ([3,61],[5,29,37]),
  ([3,3,7],[2,13,211]), ([5,29],[5,23,47]), ([3,17,43],[2,23,73]), ([29,43],[3,5,7,41]),
  ([97],[2,2,2,2,11,31]), ([3,17,19],[5,7,131]), ([2,3,7,59],[17,181]), ([3,5,7,31],[3,13,59]),
  ([17,73],[2,2,13,83]), ([17,37],[3,31,53]), ([5,293],[2,23,89]), ([2,37],[2,13,211]),
  ([7,113],[2,3,3,5,53]), ([2,2,19],[2,13,211]), ([2,31,41],[3,19,53]), ([13,59],[3,3,13,41])]
set_option maxRecDepth 5000 in
private theorem b5517 : Segment 5517 5565 := fromTable 5517 48 w5517 (by decide +kernel)

private def w5565 : Array Witness := #[
  ([2,7,13,29],[7,41]), ([7,79],[3,3,557]), ([3,139],[2,5,5,103]), ([3,11,61],[3,3,5,79]),
  ([47],[2,11,251]), ([3,5,103],[5,5,7,23]), ([2,2,7,47],[5,23,37]), ([7,11,17],[3,7,7,29]),
  ([3,3,47],[2,5,5,103]), ([3,73],[3,3,5,7,17]), ([3,17,43],[2,19,89]), ([2,7,19,19],[2,3,3,29]),
  ([5,13],[2,2,2,13,53]), ([7,11,11],[3,19,83]), ([2,7,17,23],[3,5,7]), ([5,11,13],[5,7,139]),
  ([2,3,19],[7,11,71]), ([13,19],[5,11,97]), ([2,7,13,29],[5,61]), ([3,7,19],[5,17,61]),
  ([3,79],[2,2,7,191]), ([3,3,5,41],[3,29,43]), ([3,7,37],[2,5,13,37]), ([3,241],[5,7,139]),
  ([5,37],[2,2,7,193]), ([3,3,5,5],[5,29,37]), ([2,17,19],[5,23,43]), ([2,5,5,103],[2,13,17]),
  ([17],[2,2,2,17,41]), ([7,37],[5,11,97]), ([2,3,5,43],[3,5,7,41]), ([3,7,11],[5,29,37]),
  ([3,5,7,7],[2,11,13,17]), ([7,29],[5,13,83]), ([5,7],[2,2,13,107]), ([2,3,19],[2,13,211]),
  ([17,19],[2,7,13,29]), ([13,29],[5,5,11,19]), ([3,13],[2,2,13,107]), ([2,7,17,23],[2,5,13]),
  ([2,29,43],[3,17,61]), ([2,2,103],[2,7,7,53]), ([7,23],[2,7,389]), ([7,97],[3,31,53]),
  ([31,37],[2,23,97]), ([5,43],[5,13,83]), ([2,7,11,29],[5,229]), ([2,37,47],[2,11,97])]
set_option maxRecDepth 5000 in
private theorem b5565 : Segment 5565 5613 := fromTable 5565 48 w5565 (by decide +kernel)

private def w5613 : Array Witness := #[
  ([13,29],[2,2,7,11,17]), ([2,7,17,23],[2,2,5,7]), ([2,3,5,23],[5,5,197]), ([2,47],[2,11,251]),
  ([5,37],[2,2,2,7,97]), ([13,31],[5,7,149]), ([11,11,13],[2,7,17,17]), ([3,5,7,11],[5,19,47]),
  ([19,61],[2,23,97]), ([11,37],[5,7,149]), ([2,31,41],[3,13,79]), ([2,19,37],[2,3,19,37]),
  ([37],[2,2,11,127]), ([2,13,59],[2,2,3,11,31]), ([5,11,31],[2,37,53]), ([3,7,13],[3,3,5,7,17]),
  ([2,5,23,23],[3,113]), ([5,13],[3,5,7,53]), ([2,113],[5,23,47]), ([31,37],[3,5,13,23]),
  ([2,13,23],[5,19,53]), ([2,5,7],[2,2,13,107]), ([3,19,37],[2,41,43]), ([11,79],[3,7,227]),
  ([2,2,2,29],[5,23,47]), ([2,2,19,53],[2,5,7,23]), ([2,3,139],[5,31,31]), ([5,7,7],[5,13,83]),
  ([3,23,31],[2,17,103]), ([7,61],[5,7,149]), ([5,73],[2,7,13,29]), ([19,61],[3,5,13,23]),
  ([3,19],[2,2,11,127]), ([2,2,19,47],[2,17,61]), ([13,29],[2,5,17,31]), ([13,47],[3,23,73]),
  ([5,283],[2,29,73]), ([5,263],[3,5,17,17]), ([2,11,13],[5,29,37]), ([3,7,71],[3,19,73]),
  ([17,67],[2,37,61]), ([7,101],[3,17,97]), ([13,113],[2,7,13,23]), ([3,3,29],[5,13,83]),
  ([19,29],[2,3,23,37]), ([3,5,7,29],[3,13,67]), ([11,13],[2,2,7,197]), ([2,13,61],[2,3,7,97])]
set_option maxRecDepth 5000 in
private theorem b5613 : Segment 5613 5661 := fromTable 5613 48 w5613 (by decide +kernel)

private def w5661 : Array Witness := #[
  ([2,3,5,11,17],[3,17]), ([13,29],[5,7,151]), ([2,7,13,29],[5,7,11]), ([2,2,19],[2,2,11,127]),
  ([13,43],[2,3,23,37]), ([5,109],[3,3,569]), ([109],[2,7,397]), ([3,3,37],[5,11,97]),
  ([2,2,2,13],[3,5,7,53]), ([5,13],[5,19,59]), ([17],[2,11,257]), ([2,3,11,37],[2,5,17,19]),
  ([2,2,7,11],[5,29,37]), ([7,157],[3,5,5,61]), ([2,5,31],[5,29,37]), ([3,7,101],[3,3,5,79]),
  ([2,3,7,19],[7,17,41]), ([7,137],[3,11,11,13]), ([19,59],[2,43,53]), ([3,5,73],[5,7,131]),
  ([13,19],[2,11,13,19]), ([2,5,5,19],[2,2,7,13,13]), ([13,89],[2,31,73]), ([13,47],[3,19,89]),
  ([2,2,5,37],[5,23,43]), ([3,3,3,13],[5,11,97]), ([13,53],[2,3,7,7,17]), ([2,17],[2,11,257]),
  ([7,7,29],[2,2,11,97]), ([5,5,19],[5,7,149]), ([7,19],[2,7,397]), ([137],[5,11,101]),
  ([7,37],[2,11,13,19]), ([3,5,107],[3,29,47]), ([2,5,29],[5,23,47]), ([2,2,73],[2,2,7,193]),
  ([13,19],[2,5,5,109]), ([3,7,43],[5,7,137]), ([3,61],[2,2,7,197]), ([3,3,197],[3,7,11,17]),
  ([3,23,31],[2,13,137]), ([5,151],[3,17,97]), ([19,59],[2,29,79]), ([2,277],[2,5,5,103]),
  ([7,19],[2,2,7,199]), ([3,19,19],[3,23,67]), ([13,29],[2,5,13,41]), ([2,13,137],[2,29,37])]
set_option maxRecDepth 5000 in
private theorem b5661 : Segment 5661 5709 := fromTable 5661 48 w5661 (by decide +kernel)

private def w5709 : Array Witness := #[
  ([7,37],[2,5,5,109]), ([3,5,7],[5,19,59]), ([97],[2,7,401]), ([3,313],[3,37,43]),
  ([3,11,67],[2,17,103]), ([2,2,3,5],[2,11,257]), ([241],[2,7,17,23]), ([2,37,53],[2,3,13,23]),
  ([31,53],[2,3,7,97]), ([3,19,23],[3,13,113]), ([2,17,67],[3,31,37]), ([13,53],[3,3,13,43]),
  ([2,7,13,13],[5,11,61]), ([5,5,31],[3,17,97]), ([2,3,5,43],[11,13,31]), ([3,331],[3,19,83]),
  ([2,5,71],[5,17,59]), ([3,7,41],[5,7,139]), ([17,67],[2,2,31,37]), ([7,13,13],[3,3,5,101]),
  ([7,181],[2,23,97]), ([5,7],[5,17,67]), ([2,3,61],[5,29,37]), ([5,139],[3,23,73]),
  ([2,13,23],[5,13,79]), ([3,13],[5,17,67]), ([2,5,13],[5,19,59]), ([3,13,41],[3,7,197]),
  ([2,2,3,31],[5,29,37]), ([17,37],[3,13,131]), ([2,2,2,43],[5,13,83]), ([3,3,5],[5,17,67]),
  ([5,127],[2,3,23,37]), ([3,7,71],[3,13,109]), ([7,7,13],[2,3,23,37]), ([17,31],[3,37,47]),
  ([2,2,5,7],[5,19,59]), ([457],[3,41,43]), ([2,2,13],[5,17,67]), ([3,19,23],[3,3,17,29]),
  ([3,3,13,19],[2,41,43]), ([13,41],[3,37,47]), ([2,5,17,31],[13,37]), ([7,181],[3,5,13,23]),
  ([97],[2,2,2,7,101]), ([3,5,103],[3,23,61]), ([2,17,67],[3,19,61]), ([2,2,2,3,73],[2,2,7,11,13])]
set_option maxRecDepth 5000 in
private theorem b5709 : Segment 5709 5757 := fromTable 5709 48 w5709 (by decide +kernel)

private def w5757 : Array Witness := #[
  ([3,3,97],[2,2,3,11,37]), ([3,181],[5,7,149]), ([7,13,23],[2,3,13,47]), ([2,7,13,29],[2,241]),
  ([7,41],[2,7,17,23]), ([97],[5,11,103]), ([2,5,13,41],[433]), ([457],[3,29,61]),
  ([2,5,7],[5,17,67]), ([3,3,5,7,11],[3,13,59]), ([3,3,37],[2,11,13,19]), ([5,139],[3,19,89]),
  ([2,5,13,37],[7,137]), ([5,13,23],[3,3,5,5,19]), ([2,2,109],[5,11,97]), ([13,19],[5,5,13,17]),
  ([2,3,13],[5,17,67]), ([5,193],[3,7,229]), ([17,67],[2,2,19,61]), ([2,109],[2,7,397]),
  ([19,29],[2,3,13,67]), ([3,7,7,11],[3,19,73]), ([5,61],[2,7,17,23]), ([3,5,61],[5,7,139]),
  ([2,5,17,31],[7,73]), ([2,2,7,61],[2,3,7,97]), ([3,3,37],[2,5,5,109]), ([7,17],[5,11,103]),
  ([13,43],[2,3,13,67]), ([13,29],[3,3,601]), ([19,61],[2,2,13,89]), ([7,97],[3,13,131]),
  ([2,3,7,23],[7,13,53]), ([3,7,59],[3,37,41]), ([2,13,89],[3,19,61]), ([2,19,29],[2,5,7,67]),
  ([13,89],[2,2,19,61]), ([13,23],[5,7,157]), ([19,29],[2,2,3,19,23]), ([3,7,83],[3,7,193]),
  ([2,5,19,29],[7,41]), ([5,13,13],[3,13,127]), ([73],[2,7,409]), ([2,7,7,17],[2,3,13,53]),
  ([2,7,29],[5,13,83]), ([13,29],[5,5,7,31]), ([13,43],[2,2,3,19,23]), ([19,29],[3,17,103])]
set_option maxRecDepth 5000 in
private theorem b5757 : Segment 5757 5805 := fromTable 5757 48 w5757 (by decide +kernel)

private def w5805 : Array Witness := #[
  ([2,5,67],[5,13,79]), ([2,433],[2,2,5,13,19]), ([2,11,13,17],[3,3,3,5,7]), ([2,31,53],[2,13,97]),
  ([3,5,13],[2,7,401]), ([17,37],[3,11,157]), ([5,13],[2,13,13,17]), ([13,43],[3,17,103]),
  ([2,31,37],[3,3,17,23]), ([3,7,67],[3,13,113]), ([2,5,19,29],[5,61]), ([13,59],[3,3,3,11,17]),
  ([7,13],[2,7,409]), ([3,3,17],[5,11,103]), ([2,3,7,79],[41,61]), ([5,7],[5,13,89]),
  ([5,19],[2,7,409]), ([5,5,5,7],[3,17,97]), ([2,13,53],[5,7,127]), ([3,13],[5,13,89]),
  ([2,5,43],[5,13,83]), ([2,19,89],[2,2,13,47]), ([11,13],[2,2,7,7,29]), ([13,59],[3,7,241]),
  ([2,137],[5,11,101]), ([3,3,5],[5,13,89]), ([2,5,13,43],[241]), ([2,11,41],[2,5,17,29]),
  ([17,19],[2,5,19,29]), ([3,7,29],[5,5,11,19]), ([2,5,19,29],[5,5,13]), ([2,3,3,73],[2,7,17,19]),
  ([2,2,13],[5,13,89]), ([3,3,5,37],[3,13,107]), ([5,31],[2,2,7,7,29]), ([3,5,79],[5,7,7,19]),
  ([2,5,13,41],[7,73]), ([3,11,19],[5,7,149]), ([3,3,41],[2,7,17,23]), ([3,17,31],[3,7,7,29]),
  ([17,67],[2,13,181]), ([2,2,7,37],[2,5,13,37]), ([5,5,7,11],[2,37,53]), ([2,3,67],[2,7,389]),
  ([3,7,19],[2,5,5,109]), ([2,2,2,13],[2,13,13,17]), ([3,5,7],[2,13,13,17]), ([3,109],[5,5,13,17])]
set_option maxRecDepth 5000 in
private theorem b5805 : Segment 5805 5853 := fromTable 5805 48 w5805 (by decide +kernel)

private def w5853 : Array Witness := #[
  ([2,7,37],[5,11,97]), ([283],[3,3,619]), ([2,5,7],[5,13,89]), ([3,3,101],[3,17,97]),
  ([3,7,7,17],[2,23,73]), ([3,3,37],[5,5,13,17]), ([2,97],[5,11,103]), ([3,5,13],[5,11,103]),
  ([79],[2,7,7,59]), ([3,13,41],[3,7,7,29]), ([2,3,13],[5,13,89]), ([17,67],[3,3,3,5,5,7]),
  ([5,109],[2,2,2,5,7,19]), ([3,7,31],[5,7,149]), ([3,61],[2,2,7,7,29]), ([3,277],[3,23,73]),
  ([2,2,3,7],[5,13,89]), ([3,5,43],[5,5,11,19]), ([5,337],[2,7,13,23]), ([97],[3,5,5,7,11]),
  ([23,67],[2,2,3,19,19]), ([3,5,5,31],[3,7,13,13]), ([5,73],[2,5,19,29]), ([2,5,13],[2,13,13,17]),
  ([2,5,13,43],[7,41]), ([331],[3,43,43]), ([3,7,29],[2,5,17,31]), ([3,5,13,13],[3,5,223]),
  ([2,13,83],[3,17,73]), ([19,53],[3,5,5,5,13]), ([13,109],[2,7,11,29]), ([397],[3,31,59]),
  ([2,5,7,7],[5,13,83]), ([3,7,53],[3,37,43]), ([3,7,37],[2,5,7,73]), ([5,127],[3,17,103]),
  ([13,19],[2,7,13,31]), ([7,7,13],[3,17,103]), ([19,23],[2,3,3,3,101]), ([3,5,7,23],[3,19,61]),
  ([7,17,17],[2,3,3,5,43]), ([19,29],[3,13,137]), ([2,5,13,43],[5,61]), ([2,3,5,7,23],[2,13,41]),
  ([2,19,29],[5,7,137]), ([193],[5,7,163]), ([2,2,5,13,19],[7,137]), ([2,5,109],[2,5,13,37])]
set_option maxRecDepth 5000 in
private theorem b5853 : Segment 5853 5901 := fromTable 5853 48 w5853 (by decide +kernel)

private def w5901 : Array Witness := #[
  ([7,37],[2,7,13,31]), ([17],[5,11,107]), ([2,7,17],[5,11,103]), ([3,257],[3,29,59]),
  ([2,7,11,31],[3,13,29]), ([23,37],[3,5,337]), ([7,179],[2,13,179]), ([3,3,7,11],[5,7,149]),
  ([43],[2,7,419]), ([3,5,7,31],[3,3,5,59]), ([7,79],[2,3,19,47]), ([2,577],[2,3,13,61]),
  ([17,19],[2,5,13,43]), ([5,13,17],[3,7,229]), ([7,7],[2,7,419]), ([2,5,19],[2,7,409]),
  ([3,89],[2,5,5,113]), ([13,71],[3,3,3,5,37]), ([2,17],[5,11,107]), ([2,23,31],[2,3,7,107]),
  ([19,89],[2,3,3,5,47]), ([3,13,43],[3,5,283]), ([19,31],[2,3,7,127]), ([19,23],[3,31,59]),
  ([7,11,19],[2,23,97]), ([13,17],[5,7,163]), ([2,5,17,31],[3,3,73]), ([2,13,19],[2,11,13,19]),
  ([3,3,7,13],[2,5,7,73]), ([3,5,43],[5,7,151]), ([37],[2,7,421]), ([5,11,13],[3,37,47]),
  ([13,31],[2,5,7,79]), ([3,7,89],[3,5,271]), ([3,11,61],[2,37,53]), ([23,37],[3,3,5,113]),
  ([11,37],[2,5,7,79]), ([409],[3,19,97]), ([3,5,31],[2,7,17,23]), ([2,79],[2,7,7,59]),
  ([13,43],[2,3,3,13,23]), ([23,31],[3,3,7,83]), ([2,5,11,53],[113]), ([2,13,19],[2,5,5,109]),
  ([37],[2,2,7,211]), ([3,3,107],[3,11,151]), ([197],[2,5,5,5,23]), ([7,71],[3,23,79])]
set_option maxRecDepth 5000 in
private theorem b5901 : Segment 5901 5949 := fromTable 5901 48 w5901 (by decide +kernel)

private def w5949 : Array Witness := #[
  ([7,13,19],[2,2,5,211]), ([3,5,7,13],[5,7,131]), ([3,19],[2,7,421]), ([2,43],[2,7,419]),
  ([2,19,53],[3,13,101]), ([13,41],[3,13,139]), ([5,73],[2,5,13,43]), ([7,67],[3,31,59]),
  ([7,37],[2,7,11,37]), ([17,19],[5,7,7,23]), ([2,29,31],[3,19,73]), ([2,19,83],[2,23,61]),
  ([2,2,109],[5,5,13,17]), ([2,2,2,61],[2,7,17,23]), ([2,3,5,7,13],[53,61]), ([2,7,7],[2,7,419]),
  ([3,19],[2,2,7,211]), ([11,67],[3,3,7,83]), ([3,5,5,43],[2,3,457]), ([2,37],[2,7,421]),
  ([3,109],[2,7,13,31]), ([3,11,31],[3,17,97]), ([3,3,7],[2,2,7,211]), ([2,3,13,29],[2,5,7,53]),
  ([5,263],[2,17,137]), ([7,157],[3,5,5,5,13]), ([2,5,11,53],[5,29]), ([3,229],[3,41,43]),
  ([2,13,89],[3,3,11,37]), ([3,7,23],[5,7,157]), ([2,13,29],[5,5,11,19]), ([7,7,13],[3,13,137]),
  ([2,3,19,37],[41,43]), ([2,37],[2,2,7,211]), ([2,3,7,19],[5,17,61]), ([7,137],[3,5,5,67]),
  ([2,3,5,7,23],[3,5,7,11]), ([2,3,11,19],[2,2,7,13,13]), ([2,3,19,37],[29,61]), ([2,13,127],[2,17,79]),
  ([2,3,109],[5,11,97]), ([7,7,11],[3,23,79]), ([2,2,229],[5,5,7,29]), ([2,5,19,29],[2,241]),
  ([2,13,79],[3,13,101]), ([3,229],[3,29,61]), ([2,5,13,41],[5,7,19]), ([3,97],[5,7,163])]
set_option maxRecDepth 5000 in
private theorem b5949 : Segment 5949 5997 := fromTable 5949 48 w5949 (by decide +kernel)

private def w5997 : Array Witness := #[
  ([3,3,97],[2,2,3,7,61]), ([211],[3,3,643]), ([19,83],[2,3,11,67]), ([5,73],[5,7,7,23]),
  ([17],[2,2,2,2,2,11,17]), ([2,31,53],[2,2,7,97]), ([31,41],[2,2,7,13,13]), ([2,3,13,19],[2,7,17,19]),
  ([2,19,43],[3,31,47]), ([2,19,83],[2,2,23,31]), ([19,31],[2,3,3,7,43]), ([2,5,73],[2,7,13,29]),
  ([19,53],[2,41,61]), ([337],[3,31,61]), ([2,5,17,31],[3,13,19]), ([3,5,7,23],[3,11,109]),
  ([2,7,17],[3,5,5,7,11]), ([2,19,89],[2,2,2,7,47]), ([37],[2,7,7,61]), ([2,17,37],[2,3,13,61]),
  ([5,127],[2,3,3,13,23]), ([3,11,43],[3,3,7,73]), ([2,13,19],[5,5,13,17]), ([7,107],[3,7,251]),
  ([5,13,23],[2,31,73]), ([2,3,19],[2,2,7,211]), ([2,11,11,13],[3,7,137]), ([3,7,47],[3,23,73]),
  ([3,109],[2,7,11,37]), ([17,31],[3,3,13,47]), ([5,7],[2,2,2,7,107]), ([7,37],[3,3,641]),
  ([13,79],[2,41,61]), ([5,37],[5,7,167]), ([3,13],[2,2,2,7,107]), ([13,41],[3,3,13,47]),
  ([2,13,53],[5,7,7,19]), ([3,7,29],[5,5,7,31]), ([3,19],[2,7,7,61]), ([3,7,59],[3,3,13,41]),
  ([137],[2,2,5,5,59]), ([2,2,2,5,19],[2,7,13,29]), ([2,13,29],[5,7,151]), ([2,31,59],[2,3,397]),
  ([7],[2,7,431]), ([3,5,7,23],[3,3,13,31]), ([3,3],[2,7,431]), ([5,103],[3,19,97])]
set_option maxRecDepth 5000 in
private theorem b5997 : Segment 5997 6045 := fromTable 5997 48 w5997 (by decide +kernel)

private def w6045 : Array Witness := #[
  ([2,2,5,13,23],[5,13]), ([2,2,11,13],[2,7,17,23]), ([2,5,17,31],[3,7,37]), ([2,7],[2,7,431]),
  ([2,29,31],[3,13,109]), ([13,29],[3,31,61]), ([2,2,11,19],[5,7,149]), ([2,37],[2,7,7,61]),
  ([2,2,11,43],[3,19,73]), ([2,2,19],[2,7,7,61]), ([11,97],[2,2,29,43]), ([2,5,11,53],[2,113]),
  ([2,2,7,19],[5,5,13,17]), ([7,13,13],[3,5,5,5,13]), ([2,3,23,31],[13,137]), ([3,7,47],[3,19,89]),
  ([7,61],[2,3,3,313]), ([3,7,17],[5,7,163]), ([3,7,41],[2,3,3,17,17]), ([3,73],[5,7,167]),
  ([2,3,17,43],[23,73]), ([3,7,53],[3,13,127]), ([2,3,11,61],[13,157]), ([11,61],[3,7,257]),
  ([2,7,61],[5,7,149]), ([3,5,43],[5,5,7,31]), ([5,13,29],[2,7,13,23]), ([3,7,53],[3,3,19,29]),
  ([2,3,19,23],[7,17,29]), ([5,103],[3,17,109]), ([5,29],[2,5,593]), ([7,11,11],[3,3,7,83]),
  ([2,3,17,43],[19,89]), ([3,7,41],[3,37,47]), ([3,3,61],[2,5,7,79]), ([2,19,31],[2,3,19,43]),
  ([3,229],[2,3,29,31]), ([2,5,19,29],[2,2,11,13]), ([5,13,23],[2,2,31,37]), ([3,199],[3,31,59]),
  ([2,13,59],[3,37,41]), ([29,31],[3,7,13,19]), ([257],[2,5,11,53]), ([2,3,109],[2,11,13,19]),
  ([31,37],[2,7,353]), ([5,7,13],[5,7,7,23]), ([19,53],[2,2,31,41]), ([2,3,19],[2,7,7,61])]
set_option maxRecDepth 5000 in
private theorem b6045 : Segment 6045 6093 := fromTable 6045 48 w6045 (by decide +kernel)

private def w6093 : Array Witness := #[
  ([2,13,23],[5,7,157]), ([337],[3,19,101]), ([3,11,61],[2,13,157]), ([2,31,47],[2,37,43]),
  ([3,7,19],[2,7,11,37]), ([2,2,13,19],[2,5,7,73]), ([13,19],[2,2,7,11,19]), ([2,17,89],[2,29,53]),
  ([7,157],[2,41,61]), ([2,37,41],[2,2,13,59]), ([3,7,11,11],[2,13,137]), ([7,101],[3,7,257]),
  ([5,29],[2,2,2,5,149]), ([193],[3,3,3,3,73]), ([97],[2,5,601]), ([3,3,3,23],[3,31,59]),
  ([29,43],[2,11,13,17]), ([13,71],[3,7,13,19]), ([7,37],[2,2,7,11,19]), ([2,5,151],[2,3,13,59]),
  ([37],[2,2,7,7,31]), ([3,3,181],[3,5,13,23]), ([2,7,149],[3,17,79]), ([2,7,97],[2,3,13,61]),
  ([19,73],[2,5,11,43]), ([3,7,13],[5,7,167]), ([37,41],[2,3,13,59]), ([2,5,11,53],[2,5,29]),
  ([3,11,61],[2,2,13,79]), ([19,53],[3,5,11,31]), ([313],[2,5,7,83]), ([17,47],[3,5,5,71]),
  ([2,5,17,31],[3,3,5,19]), ([3,3,3,29],[3,13,137]), ([2,7,137],[3,23,61]), ([73],[5,7,173]),
  ([3,7,43],[2,3,13,67]), ([3,5,19],[5,7,167]), ([5,13,23],[2,2,19,61]), ([3,5,61],[3,37,47]),
  ([3,19],[2,2,7,7,31]), ([13,29],[3,19,101]), ([7,167],[2,13,191]), ([5,11,13],[3,13,139]),
  ([13,19],[2,5,19,31]), ([3,5,79],[3,13,127]), ([3,3,7],[2,2,7,7,31]), ([2,5,7,19],[2,5,13,37])]
set_option maxRecDepth 5000 in
private theorem b6093 : Segment 6093 6141 := fromTable 6093 48 w6093 (by decide +kernel)

private def w6141 : Array Witness := #[
  ([19,53],[2,17,151]), ([13,79],[3,5,11,31]), ([5,7,47],[2,13,173]), ([3,241],[3,13,139]),
  ([3,5,37],[2,5,13,43]), ([7,13],[5,7,173]), ([2,13,17],[5,7,163]), ([2,5,7,31],[2,3,3,13,17]),
  ([7,37],[2,5,19,31]), ([5,19],[5,7,173]), ([2,13,53],[3,37,43]), ([17,19],[3,29,67]),
  ([2,5,7,79],[7,89]), ([577],[3,11,13,13]), ([2,7,13,19],[3,29,31]), ([3,7,43],[3,17,103]),
  ([2,23,31],[3,19,83]), ([2,5,5,97],[2,2,3,109]), ([17,61],[2,13,197]), ([139],[3,3,3,223]),
  ([13,79],[2,17,151]), ([37],[5,5,5,7,7]), ([2,3,17,19],[5,5,13,13]), ([2,5,13,43],[2,7,41]),
  ([2,5,67],[5,7,157]), ([3,37],[5,7,173]), ([2,3,7,59],[7,17,31]), ([3,5,7,19],[3,13,107]),
  ([7,97],[2,3,3,5,61]), ([13,53],[3,3,3,7,29]), ([3,3,3,31],[2,3,7,127]), ([3,3,13],[5,7,173]),
  ([2,3,11,67],[17,103]), ([2,2,7,19],[2,7,13,31]), ([13,37],[2,3,13,73]), ([5,103],[3,3,17,37]),
  ([3,181],[2,3,3,313]), ([2,5,11,53],[2,2,3,29]), ([2,13,29],[5,5,7,31]), ([3,3,7,17],[3,13,131]),
  ([7,53],[2,5,7,83]), ([13,23],[3,37,53]), ([7,157],[2,2,31,41]), ([2,3,89],[2,5,5,113]),
  ([7,13,13],[2,41,61]), ([3,79],[3,3,661]), ([2,5,7,83],[13,29]), ([3,3,7],[5,5,5,7,7])]
set_option maxRecDepth 5000 in
private theorem b6141 : Segment 6141 6189 := fromTable 6141 48 w6141 (by decide +kernel)

private def w6189 : Array Witness := #[
  ([11,97],[2,13,197]), ([3,5,37],[5,7,7,23]), ([2,3,3,37],[5,5,13,17]), ([2,13,19],[2,7,11,37]),
  ([5,241],[2,2,29,43]), ([5,73],[3,29,67]), ([7,13,19],[2,7,11,29]), ([2,5,13,41],[2,433]),
  ([97],[2,2,5,5,61]), ([2,2,7,11,17],[2,13,37]), ([2,37],[5,5,5,7,7]), ([2,5,13,43],[2,5,61]),
  ([2,73],[5,7,173]), ([109],[3,3,677]), ([73],[2,5,613]), ([3,5,73],[3,13,131]),
  ([7,73],[2,3,13,73]), ([17,37],[3,11,13,13]), ([7,167],[2,11,229]), ([2,19,29],[2,3,23,37]),
  ([2,331],[3,43,43]), ([2,5,13,43],[2,2,5,31]), ([2,17,61],[3,7,197]), ([11,31],[3,19,103]),
  ([73],[2,2,5,307]), ([13,23],[5,7,13,13]), ([2,5,37],[5,7,167]), ([3,11,23],[3,17,107]),
  ([3,109],[2,5,19,31]), ([5,67],[3,37,53]), ([7,17],[2,2,5,5,61]), ([3,3,5,13],[5,7,7,23]),
  ([241],[2,2,5,13,23]), ([3,241],[3,3,13,47]), ([3,3,37],[2,5,19,31]), ([5,157],[3,7,7,37]),
  ([5,19],[2,5,613]), ([337],[3,13,151]), ([109],[2,7,19,23]), ([3,149],[3,41,47]),
  ([3,19,31],[2,23,97]), ([2,2,7,19],[2,7,11,37]), ([7,13],[2,2,5,307]), ([103],[3,3,3,227]),
  ([7,157],[2,17,151]), ([3,7,79],[3,5,5,61]), ([5,19],[2,2,5,307]), ([2,17,19],[2,5,13,43])]
set_option maxRecDepth 5000 in
private theorem b6189 : Segment 6189 6237 := fromTable 6189 48 w6189 (by decide +kernel)

private def w6237 : Array Witness := #[
  ([2,7,13],[5,7,173]), ([7,61],[3,13,149]), ([5,109],[2,3,13,73]), ([2,5,73],[2,5,19,29]),
  ([7,197],[2,11,13,17]), ([13,59],[3,5,5,73]), ([3,5,73],[2,2,3,3,11,13]), ([3,7,59],[5,7,11,13]),
  ([2,5,19],[5,7,173]), ([3,7,43],[3,13,137]), ([197],[2,5,5,11,11]), ([2,5,19,29],[2,3,3,41]),
  ([3,293],[2,3,5,179]), ([5,67],[5,7,13,13]), ([7,19],[2,7,19,23]), ([3,19,31],[3,5,13,23]),
  ([13,37],[2,2,3,13,37]), ([2,2,181],[2,5,7,79]), ([5,13,29],[2,5,19,23]), ([7,97],[3,11,13,13]),
  ([3,11,67],[2,7,17,17]), ([3,7,89],[3,7,11,19]), ([2,13,47],[3,23,73]), ([2,7,73],[2,3,3,3,97]),
  ([2,2,5,7,43],[241]), ([5,5,43],[3,7,13,19]), ([7,13,23],[2,3,5,139]), ([3,5,103],[3,11,11,13]),
  ([5,7,61],[2,5,7,59]), ([13,29],[3,13,151]), ([7,41],[2,2,5,13,23]), ([2,13,41],[2,3,3,17,17]),
  ([2,2,5,103],[3,23,61]), ([3,7,17],[3,3,3,3,73]), ([2,17,31],[3,37,47]), ([7,137],[3,7,11,23]),
  ([3,3,61],[2,2,3,3,3,53]), ([2,19,101],[2,2,3,7,29]), ([2,3,3,17,17],[29,37]), ([3,5,73],[3,11,157]),
  ([2,3,37],[5,7,173]), ([19,23],[3,3,11,59]), ([13,79],[2,2,13,101]), ([2,31,59],[2,3,19,23]),
  ([17,31],[2,3,7,137]), ([3,7,29],[3,31,61]), ([2,13,41],[3,37,47]), ([5,7,13],[3,29,67])]
set_option maxRecDepth 5000 in
private theorem b6237 : Segment 6237 6285 := fromTable 6237 48 w6237 (by decide +kernel)

private def w6285 : Array Witness := #[
  ([5,61],[2,2,5,13,23]), ([5,5,19],[3,13,149]), ([13,41],[2,3,7,137]), ([3,3,3,17],[3,29,67]),
  ([3,3,19],[2,7,19,23]), ([2,5,13,43],[2,2,5,5,7]), ([3,5,59],[2,3,17,53]), ([2,5,13,41],[2,13,37]),
  ([2,421],[3,23,79]), ([3,5,7,13],[3,31,53]), ([2,5,7,89],[5,13]), ([2,13,113],[2,23,73]),
  ([47],[2,5,5,5,5,5]), ([7,13,13],[3,5,11,31]), ([2,139],[3,3,3,223]), ([2,19,73],[2,41,43]),
  ([29,31],[2,37,73]), ([5,139],[3,3,7,89]), ([193],[2,5,13,47]), ([2,457],[2,5,7,7,11]),
  ([5,5,13],[2,2,5,13,23]), ([3,3,101],[3,7,257]), ([2,2,5,7,43],[7,41]), ([2,23,61],[2,17,103]),
  ([19,53],[2,11,241]), ([7,67],[3,3,11,59]), ([2,3,7,53],[5,19,43]), ([3,43],[3,3,3,229]),
  ([2,3,3,61],[5,7,149]), ([2,2,31],[2,5,619]), ([19,59],[2,7,7,53]), ([2,13,149],[2,3,11,37]),
  ([7,13,13],[2,17,151]), ([3,5,43],[3,31,61]), ([7,17],[2,2,2,5,5,31]), ([2,5,73],[2,5,13,43]),
  ([5,5,7,11],[2,2,7,157]), ([2,7,13],[2,2,5,307]), ([2,5,13,29],[3,23,37]), ([3,151],[3,19,103]),
  ([13,71],[2,37,73]), ([17,19],[3,3,23,29]), ([13,29],[2,5,5,7,17]), ([229],[3,19,107]),
  ([13,79],[2,11,241]), ([3,7,7],[3,3,3,229]), ([13,17],[2,5,13,47]), ([2,3,11,13],[2,7,17,23])]
set_option maxRecDepth 5000 in
private theorem b6285 : Segment 6285 6333 := fromTable 6285 48 w6285 (by decide +kernel)

private def w6333 : Array Witness := #[
  ([5,227],[2,23,113]), ([2,5,7,89],[2,2,2,13]), ([2,5,7,89],[3,5,7]), ([2,109],[2,7,19,23]),
  ([2,13,53],[3,3,19,29]), ([2,7,17],[2,2,5,5,61]), ([3,19,47],[2,2,3,5,61]), ([2,3,5,23],[2,5,5,113]),
  ([2,3,7,109],[41,43]), ([3,5,73],[3,3,11,53]), ([17,19],[2,2,5,7,43]), ([17,31],[3,7,277]),
  ([5,13],[2,2,2,5,157]), ([37],[3,3,701]), ([37],[2,5,631]), ([2,37,47],[2,5,7,41]),
  ([2,3,7,71],[7,13,37]), ([13,29],[3,11,181]), ([3,3,73],[2,3,13,73]), ([2,5,13,41],[2,7,73]),
  ([2,2,7,47],[3,23,73]), ([3,181],[3,13,149]), ([2,19,29],[3,17,103]), ([5,13],[3,3,3,233]),
  ([19,73],[2,5,7,71]), ([7,109],[3,5,373]), ([31,47],[2,3,19,43]), ([3,3,61],[3,13,149]),
  ([2,19,23],[3,31,59]), ([2,13,43],[2,2,3,19,23]), ([3,229],[2,2,3,11,43]), ([2,29,47],[2,17,107]),
  ([2,5,73],[5,7,7,23]), ([3,7,23],[3,37,53]), ([11,41],[2,2,3,17,29]), ([5,73],[3,3,23,29]),
  ([3,19,47],[2,3,3,5,41]), ([2,7,37],[2,2,7,11,19]), ([2,13,43],[3,17,103]), ([3,103],[3,43,47]),
  ([5,37],[2,2,7,13,17]), ([13,53],[3,5,379]), ([19,53],[2,2,2,11,61]), ([337],[3,3,11,61]),
  ([2,3,31,31],[13,47]), ([3,313],[3,7,7,37]), ([2,3,3,349],[97]), ([5,193],[3,5,19,19])]
set_option maxRecDepth 5000 in
private theorem b6333 : Segment 6333 6381 := fromTable 6333 48 w6333 (by decide +kernel)

private def w6381 : Array Witness := #[
  ([7,149],[2,17,157]), ([2,17,37],[2,2,3,7,61]), ([3,7,89],[2,37,61]), ([2,7,19],[2,7,19,23]),
  ([5,73],[2,2,5,7,43]), ([2,5,7,89],[2,2,3,13]), ([37],[2,5,5,127]), ([157],[3,31,67]),
  ([2,3,3,3,113],[7,41]), ([2,5,13],[2,2,5,313]), ([7,79],[2,3,7,139]), ([2,31,61],[2,3,3,5,29]),
  ([3,7,29],[2,2,2,3,241]), ([13],[3,3,709]), ([2,3,19,47],[17,61]), ([3,5,7],[3,3,3,233]),
  ([2,11,43],[3,23,79]), ([3,7,23],[5,7,13,13]), ([3,17,19],[2,3,5,181]), ([13,13],[3,31,67]),
  ([3,97],[2,5,13,47]), ([3,5,43],[3,19,101]), ([3,5,7,29],[2,23,73]), ([13,53],[3,3,5,127]),
  ([2,2,5,7,43],[5,7,11]), ([193],[3,19,109]), ([3,19],[2,5,5,127]), ([3,5,7,7],[3,31,61]),
  ([2,13,53],[3,3,13,43]), ([5,163],[3,5,373]), ([97],[2,7,11,41]), ([5,5,7,7],[3,7,13,19]),
  ([3,3,7],[2,5,5,127]), ([3,3,5,13],[3,29,67]), ([7,149],[2,2,17,79]), ([13,29],[3,3,11,61]),
  ([2,3,1063],[3,13]), ([2,2,3,5,19],[2,7,13,29]), ([2,3,3,353],[5,13]), ([3,11,31],[3,7,257]),
  ([2,29,43],[3,7,11,17]), ([13,23],[3,13,157]), ([5,7,41],[2,2,29,43]), ([2,37],[2,5,5,127]),
  ([2,7,67],[3,31,59]), ([2,2,19],[2,5,5,127]), ([17],[2,5,641]), ([2,3,3,3,17],[2,5,19,29])]
set_option maxRecDepth 5000 in
private theorem b6381 : Segment 6381 6429 := fromTable 6381 48 w6381 (by decide +kernel)

private def w6429 : Array Witness := #[
  ([2,3,3,347],[3,61]), ([31],[3,3,3,3,79]), ([2,5,5,7,17],[13,37]), ([2,5,5,79],[2,17,73]),
  ([7,17],[2,7,11,41]), ([13,17],[3,19,109]), ([3,13,19],[2,3,13,73]), ([2,313],[2,5,7,83]),
  ([2,3,7,113],[19,89]), ([3,11,19],[3,13,149]), ([2,17,37],[3,11,157]), ([2,3,7,19],[2,7,13,31]),
  ([29,31],[2,17,163]), ([2,3,17],[2,2,5,317]), ([13],[2,5,643]), ([3,89],[3,29,71]),
  ([13,31],[2,3,19,53]), ([2,2,7,7,23],[2,3,17,19]), ([29,31],[2,2,19,73]), ([2,5,13,43],[2,3,11,13]),
  ([11,37],[2,3,19,53]), ([3,3,97],[3,11,13,13]), ([3,7],[2,5,643]), ([2,457],[2,3,13,71]),
  ([7,137],[2,41,67]), ([5,7,23],[3,7,269]), ([2,3,11,79],[17,73]), ([2,13],[2,5,643]),
  ([5,211],[2,37,73]), ([5,67],[3,13,157]), ([7,13,19],[2,5,11,43]), ([2,3,3,19],[2,7,19,23]),
  ([2,31],[3,3,3,3,79]), ([3,7,31],[3,13,149]), ([2,5,13,13],[3,37,43]), ([2,31,41],[2,37,53]),
  ([13,71],[2,17,163]), ([2,19,73],[2,2,13,71]), ([3,3,17],[2,7,11,41]), ([3,79],[3,31,67]),
  ([7,61],[2,3,19,53]), ([5,157],[3,5,379]), ([241],[2,5,7,89]), ([2,23,79],[2,3,11,43]),
  ([3,5,19],[2,2,7,13,17]), ([3,5,7,13],[3,13,131]), ([5],[2,5,647]), ([2,3,3,7],[2,5,5,127])]
set_option maxRecDepth 5000 in
private theorem b6429 : Segment 6429 6477 := fromTable 6429 48 w6429 (by decide +kernel)

private def w6477 : Array Witness := #[
  ([23,37],[2,29,97]), ([2,2,2],[2,5,647]), ([2,3,17,43],[7,13,23]), ([2,5],[2,5,647]),
  ([2,13,23],[3,37,53]), ([5,103],[3,3,3,13,17]), ([29,43],[2,2,7,11,17]), ([457],[3,7,7,41]),
  ([2,2,7,29],[3,31,61]), ([2,2,13,13],[2,5,7,83]), ([2,13,41],[3,13,139]), ([2,13,107],[2,17,109]),
  ([5,7,47],[2,2,7,173]), ([2,3,5,13],[2,2,5,5,61]), ([2,5,11,31],[3,13,79]), ([3,5,7,7],[3,19,101]),
  ([2,3,7,59],[5,11,73]), ([11,13],[3,29,73]), ([2,5,5,7,17],[5,109]), ([2,193],[2,5,13,47]),
  ([13,67],[2,29,97]), ([3,7,29],[3,13,151]), ([2,3,3,11,19],[7,17,23]), ([13,23],[3,3,13,53]),
  ([13,107],[2,5,7,73]), ([577],[3,5,5,79]), ([2,3,7,29],[5,7,151]), ([3,97],[3,19,109]),
  ([2,2,2,5,7,23],[5,13]), ([5,31],[3,29,73]), ([31,37],[2,2,2,2,5,67]), ([2,97],[2,7,11,41]),
  ([3,73],[2,5,17,37]), ([2,2,11,67],[2,13,137]), ([2,13,29],[3,19,101]), ([2,19,31],[2,3,7,127]),
  ([2,13,23],[5,7,13,13]), ([2,5,127],[2,2,3,19,23]), ([2,7,7,19],[3,3,11,47]), ([3,5,5,5],[3,23,89]),
  ([7,41],[2,5,7,89]), ([5,157],[3,3,7,7,13]), ([3,17,19],[2,3,5,5,37]), ([13,19],[3,3,17,41]),
  ([19,29],[2,3,5,199]), ([3,5,23],[3,29,71]), ([3,3,13,13],[2,41,61]), ([17,37],[3,3,5,131])]
set_option maxRecDepth 5000 in
private theorem b6477 : Segment 6477 6525 := fromTable 6477 48 w6477 (by decide +kernel)

private def w6525 : Array Witness := #[
  ([3,7,131],[2,3,17,37]), ([5,5,7],[3,29,73]), ([2,2,7,23],[3,37,53]), ([3,3,157],[3,5,11,31]),
  ([2,7,7,11],[3,23,79]), ([5,13,13],[3,5,379]), ([2,3,3,3,113],[3,11,13]), ([7,37],[3,3,17,41]),
  ([2,2,89],[3,29,71]), ([3,61],[3,29,73]), ([5,61],[2,5,7,89]), ([5,67],[3,3,13,53]),
  ([13,29],[2,2,2,2,5,7,11]), ([2,2,2,3,3,89],[2,5,13]), ([2,13,59],[5,7,11,13]), ([2,31,47],[2,7,7,37]),
  ([2,5,7,7,7],[3,17,61]), ([2,19,83],[2,2,7,11,11]), ([2,2,3,3,173],[3,3,5,7]), ([2,3,109],[2,5,19,31]),
  ([2,157],[3,31,67]), ([3,17,19],[3,11,13,13]), ([2,2,79],[3,31,67]), ([13,17],[3,3,19,37]),
  ([3,3,79],[2,3,7,139]), ([193],[3,13,163]), ([19,43],[2,47,61]), ([2,7,17],[2,7,11,41]),
  ([2,11,31],[3,19,103]), ([17,37],[3,5,5,79]), ([5,5,13],[2,5,7,89]), ([2,3,3,37],[2,5,19,31]),
  ([2,229],[3,19,107]), ([3,5,37],[3,3,23,29]), ([2,5,73],[3,29,67]), ([5,13,13],[3,3,5,127]),
  ([3,13,67],[2,2,3,7,47]), ([2,37,43],[2,2,5,13,13]), ([2,3,23,43],[17,37]), ([2,5,7,83],[2,13,29]),
  ([13,31],[2,3,13,79]), ([13,47],[3,5,397]), ([29,31],[2,2,13,109]), ([2,2,5,19],[2,2,7,13,17]),
  ([2,13,13],[3,31,67]), ([3,7,17],[3,19,109]), ([7,137],[2,2,23,61]), ([2,13,137],[2,5,7,43])]
set_option maxRecDepth 5000 in
private theorem b6525 : Segment 6525 6573 := fromTable 6525 48 w6525 (by decide +kernel)

private def w6573 : Array Witness := #[
  ([17,67],[2,11,13,19]), ([157],[3,3,23,31]), ([19,23],[2,3,3,11,31]), ([3,3,5,5],[3,29,73]),
  ([29,43],[2,5,13,41]), ([13,17],[3,13,163]), ([733],[2,37,79]), ([5,7,41],[3,5,7,7,7]),
  ([19,29],[2,3,3,5,67]), ([3,7,11],[3,29,73]), ([2,3,19,37],[5,11,43]), ([11,13],[3,19,113]),
  ([2,5,67],[5,7,13,13]), ([13,13],[3,3,23,31]), ([3,13,41],[2,2,29,43]), ([3,3,5,13],[3,3,23,29]),
  ([7,61],[2,3,13,79]), ([5,157],[3,3,3,5,43]), ([13,89],[2,11,13,19]), ([2,3,13,19],[2,5,7,73]),
  ([751],[2,23,127]), ([3,7,47],[3,3,7,89]), ([2,2,61],[3,29,73]), ([5,31],[3,19,113]),
  ([97],[2,2,5,5,5,13]), ([2,2,3,3,173],[2,5,37]), ([13,29],[2,3,17,61]), ([3,109],[3,3,17,41]),
  ([2,2,97],[3,19,109]), ([2,2,3,7,13],[2,5,19,29]), ([5,211],[2,2,19,73]), ([7,97],[3,5,5,79]),
  ([23,61],[2,3,3,17,17]), ([3,29],[3,41,53]), ([7,67],[2,3,3,11,31]), ([7,149],[3,5,7,53]),
  ([3,7,139],[2,3,3,5,41]), ([2,2,3,3,3,59],[2,7,17]), ([2,5,7,7,13],[241]), ([3,223],[3,7,283]),
  ([2,3,23,43],[7,97]), ([5,13],[3,37,59]), ([5,7,11],[2,5,7,89]), ([13,19],[3,11,193]),
  ([2,13,31],[3,13,149]), ([3,97],[3,3,19,37]), ([7,17],[2,2,5,5,5,13]), ([11,13],[3,17,127])]
set_option maxRecDepth 5000 in
private theorem b6573 : Segment 6573 6621 := fromTable 6573 48 w6573 (by decide +kernel)

private def w6621 : Array Witness := #[
  ([17,47],[2,41,71]), ([2,5,7,83],[2,2,7,29]), ([7,127],[2,47,61]), ([3,61],[3,19,113]),
  ([2,11,37],[3,13,149]), ([5,103],[3,3,7,97]), ([137],[2,5,11,59]), ([7,37],[3,11,193]),
  ([2,13,79],[3,5,5,61]), ([2,7,13,23],[2,2,13,47]), ([2,3,13,37],[5,7,107]), ([5,31],[3,17,127]),
  ([19,61],[2,7,17,23]), ([2,2,2,5,89],[2,29,53]), ([2,2,29],[3,41,53]), ([3,3,13,13],[3,5,11,31]),
  ([2,11,13],[3,29,73]), ([5,97],[3,7,293]), ([2,3,3,157],[3,31,41]), ([37],[3,31,71]),
  ([7,41],[2,3,3,353]), ([2,29,43],[2,2,17,61]), ([2,13,29],[3,13,151]), ([2,5,13,41],[2,3,3,73]),
  ([19,43],[2,2,31,47]), ([2,2,3,3,31],[2,5,7,79]), ([3,89],[2,2,5,11,29]), ([3,97],[3,13,163]),
  ([2,17,19],[3,3,23,29]), ([5,199],[3,5,13,29]), ([2,3,313],[3,37,43]), ([5,5,7],[3,17,127]),
  ([2,2,2,13],[3,37,59]), ([3,5,7],[3,37,59]), ([2,13,17],[3,19,109]), ([2,13,37],[2,3,13,73]),
  ([17,47],[2,29,101]), ([2,2,3,3,167],[2,17,19]), ([37],[2,7,11,43]), ([3,19],[3,31,71]),
  ([2,5,31],[3,29,73]), ([2,3,13,19],[2,2,5,7,37]), ([7,137],[2,2,2,23,31]), ([2,3,7,37],[2,5,7,73]),
  ([7,7,19],[2,47,61]), ([3,3,7],[3,31,71]), ([2,3,19,47],[7,11,17]), ([2,541],[2,3,7,7,19])]
set_option maxRecDepth 5000 in
private theorem b6621 : Segment 6621 6669 := fromTable 6621 48 w6621 (by decide +kernel)

private def w6669 : Array Witness := #[
  ([3,11,19],[2,3,19,53]), ([2,2,5,19],[2,5,17,37]), ([2,3,7,53],[5,7,127]), ([3,7,11],[3,19,113]),
  ([11,109],[2,7,17,23]), ([2,17,107],[2,2,3,11,23]), ([2,5,7,7,13],[5,61]), ([2,37,47],[2,3,13,41]),
  ([2,37],[3,31,71]), ([3,7,71],[3,7,13,19]), ([3,19],[2,7,11,43]), ([5,223],[3,5,7,53]),
  ([2,3,103],[3,43,47]), ([2,2,13,19],[2,3,13,73]), ([2,3,7,89],[5,19,31]), ([3,7,17],[3,3,19,37]),
  ([3,3,7],[2,7,11,43]), ([19,29],[3,5,409]), ([2,2,3,23,23],[3,113]), ([2,3,7,19],[2,5,19,31]),
  ([2,2,5,7],[3,37,59]), ([2,2,7,7,17],[2,23,73]), ([7,7,29],[2,5,17,31]), ([2,3,97],[2,5,13,47]),
  ([2,3,29],[3,41,53]), ([373],[3,7,7,43]), ([13,113],[2,3,13,67]), ([2,37],[2,7,11,43]),
  ([13,37],[2,2,2,3,7,37]), ([5,37],[3,13,167]), ([7,13,19],[2,5,7,71]), ([109],[3,13,13,13]),
  ([2,3,3,19,19],[7,29]), ([3,3,37],[3,11,193]), ([2,3,17,61],[13,37]), ([5,127],[3,7,17,17]),
  ([2,3,79],[3,31,67]), ([7,7,13],[3,7,17,17]), ([17,31],[2,2,3,5,103]), ([3,7,11],[3,17,127]),
  ([7,197],[2,5,13,41]), ([2,29,43],[2,2,2,17,31]), ([2,3,89],[3,29,71]), ([2,241],[2,5,7,89]),
  ([2,3,3,19,19],[5,43]), ([3,7,17],[3,13,163]), ([2,19,23],[3,3,11,59]), ([19,29],[3,3,5,137])]
set_option maxRecDepth 5000 in
private theorem b6669 : Segment 6669 6717 := fromTable 6669 48 w6669 (by decide +kernel)

private def w6717 : Array Witness := #[
  ([2,3,19],[3,31,71]), ([2,2,5,53],[2,3,23,41]), ([13,67],[2,2,2,17,43]), ([3,3,3,13],[3,11,193]),
  ([2,13,23],[3,13,157]), ([11,13],[3,3,17,43]), ([2,2,3,31],[3,29,73]), ([7,19],[3,13,13,13]),
  ([2,3,29,37],[7,41]), ([3,17,31],[3,5,7,7,7]), ([2,11,13],[3,19,113]), ([5,7],[3,23,97]),
  ([2,3,3,7],[3,31,71]), ([2,2,3,3,3],[2,7,11,43]), ([2,157],[3,3,23,31]), ([3,13],[3,23,97]),
  ([2,3,17,61],[7,73]), ([5,31],[3,3,17,43]), ([5,73],[2,5,7,7,13]), ([13,13],[3,11,199]),
  ([5,7,61],[2,3,13,59]), ([3,3,5],[3,23,97]), ([337],[2,3,11,97]), ([13,29],[3,3,7,101]),
  ([7,181],[2,7,17,23]), ([2,2,7,13,13],[2,3,5,67]), ([2,3,29,37],[5,61]), ([3,13,41],[3,5,7,7,7]),
  ([2,2,13],[3,23,97]), ([2,13,43],[2,2,3,7,67]), ([2,3,101],[3,23,89]), ([2,3,3,7],[2,7,11,43]),
  ([2,2,2,7],[3,23,97]), ([2,5,73],[2,2,5,7,43]), ([2,5,31],[3,19,113]), ([2,5,17,31],[2,3,13,19]),
  ([13,59],[2,41,73]), ([5,5,7],[3,3,17,43]), ([5,17],[2,5,23,29]), ([2,31,37],[2,23,97]),
  ([2,3,19,43],[5,7,53]), ([2,3,5,19],[2,2,7,13,17]), ([2,3,5,7],[3,37,59]), ([2,31,53],[2,3,3,193]),
  ([17,19],[2,3,29,37]), ([3,61],[3,3,17,43]), ([2,5,7],[3,23,97]), ([2,137],[2,5,11,59])]
set_option maxRecDepth 5000 in
private theorem b6717 : Segment 6717 6765 := fromTable 6717 48 w6717 (by decide +kernel)

private def w6765 : Array Witness := #[
  ([2,2,2,3,3],[3,23,97]), ([2,2,181],[2,3,19,53]), ([2,13,19],[3,3,17,41]), ([3,29],[3,17,131]),
  ([2,13,17],[3,3,19,37]), ([5,127],[3,5,409]), ([2,3,13],[3,23,97]), ([7,7,13],[3,5,409]),
  ([193],[2,2,5,7,47]), ([3,7,79],[3,5,11,31]), ([7,37],[2,2,3,3,181]), ([2,5,7,79],[2,7,89]),
  ([2,2,3,7],[3,23,97]), ([2,31,53],[2,2,3,3,97]), ([13,29],[2,3,11,97]), ([3,3,3,7],[3,13,13,13]),
  ([13,59],[2,31,97]), ([17,31],[3,3,5,139]), ([2,3,3,5],[3,23,97]), ([2,5,109],[2,3,13,73]),
  ([2,3,13,79],[7,89]), ([3,7,13],[3,13,167]), ([2,5,31],[3,17,127]), ([11,31],[3,7,307]),
  ([7,149],[2,13,13,17]), ([157],[3,3,11,67]), ([2,7,37],[3,3,17,41]), ([13,19],[5,7,11,17]),
  ([2,13,29],[3,3,11,61]), ([2,7,73],[2,2,3,13,37]), ([2,3,97],[3,19,109]), ([2,17,109],[2,3,5,103]),
  ([2,2,29],[3,17,131]), ([3,5,19],[3,13,167]), ([13,89],[2,7,13,31]), ([2,19,59],[2,43,53]),
  ([13,17],[2,2,5,7,47]), ([13,13],[3,3,11,67]), ([5,73],[2,3,29,37]), ([7,37],[5,7,11,17]),
  ([2,2,73],[3,13,167]), ([2,2,2,17],[2,5,23,29]), ([97],[2,5,11,61]), ([277],[3,7,311]),
  ([2,109],[3,13,13,13]), ([3,7,11],[3,3,17,43]), ([13,109],[2,3,29,31]), ([13,59],[3,5,13,31])]
set_option maxRecDepth 5000 in
private theorem b6765 : Segment 6765 6813 := fromTable 6765 48 w6765 (by decide +kernel)

private def w6813 : Array Witness := #[
  ([2,3,7,11],[3,29,73]), ([2,5,19,23],[2,2,13,47]), ([2,3,5,79],[5,7,127]), ([3,13,17],[3,7,293]),
  ([17],[2,2,2,2,5,5,17]), ([2,2,19,31],[2,23,97]), ([7,131],[2,13,227]), ([73],[3,13,173]),
  ([3,11,43],[2,37,73]), ([3,269],[3,5,401]), ([2,3,19,59],[97]), ([2,19,59],[2,29,79]),
  ([2,3,23,47],[3,113]), ([2,13,23],[2,2,3,3,173]), ([2,3,7,137],[29,37]), ([3,3,5,7],[3,13,167]),
  ([7,17],[2,5,11,61]), ([11,31],[3,3,7,103]), ([3,7,29],[2,3,17,61]), ([2,3,7,31],[2,5,7,79]),
  ([2,2,7,17],[3,13,163]), ([2,17],[2,2,2,2,5,5,17]), ([13,59],[2,2,37,41]), ([2,3,7,13],[2,5,17,37]),
  ([17,67],[2,7,11,37]), ([7,13],[3,13,173]), ([3,19,37],[2,5,11,43]), ([2,5,17],[2,5,23,29]),
  ([2,2,19,31],[3,5,13,23]), ([5,19],[3,13,173]), ([2,3,61],[3,17,127]), ([2,37,47],[2,3,3,11,17]),
  ([2,3,19,59],[7,17]), ([3,5,23],[3,11,197]), ([2,3,19,53],[5,7,23]), ([2,13,31],[2,3,19,53]),
  ([2,3,7,23],[3,37,53]), ([2,31,37],[2,2,17,67]), ([2,3,13,83],[13,29]), ([2,23,61],[2,7,17,17]),
  ([2,2,3,19,29],[241]), ([2,5,7,83],[2,2,3,3,29]), ([23,31],[2,37,83]), ([2,11,37],[2,3,19,53]),
  ([2,7,19],[3,13,13,13]), ([3,37],[3,13,173]), ([5,7,37],[2,2,13,107]), ([7,47],[3,7,311])]
set_option maxRecDepth 5000 in
private theorem b6813 : Segment 6813 6861 := fromTable 6813 48 w6813 (by decide +kernel)

private def w6861 : Array Witness := #[
  ([5,223],[2,13,13,17]), ([193],[3,3,3,13,19]), ([3,3,17],[2,5,11,61]), ([3,3,13],[3,13,173]),
  ([2,11,13],[3,3,17,43]), ([2,17,67],[2,2,31,37]), ([2,3,29,37],[3,11,13]), ([2,13,137],[2,3,19,29]),
  ([5,79],[2,3,13,83]), ([3,79],[3,3,11,67]), ([3,97],[2,2,5,7,47]), ([13,23],[3,7,313]),
  ([3,13,19],[2,2,3,7,73]), ([2,2,3,17],[2,5,23,29]), ([2,3,7,139],[17,61]), ([2,3,13,37],[2,3,5,7,19]),
  ([2,2,3,13,41],[13,37]), ([3,3,37],[5,7,11,17]), ([11,67],[2,37,83]), ([2,5,5,13],[2,5,7,89]),
  ([2,157],[3,11,199]), ([3,3,3,5],[3,13,173]), ([2,3,11,97],[13,37]), ([29,31],[3,3,5,7,19]),
  ([2,2,2,3,61],[3,13,139]), ([2,2,181],[2,3,13,79]), ([2,7,37],[3,11,193]), ([2,7,223],[2,7,269]),
  ([2,5,31],[3,3,17,43]), ([13,47],[3,7,13,23]), ([2,3,79],[3,3,23,31]), ([2,37,43],[2,5,7,53]),
  ([2,73],[3,13,173]), ([3,17,19],[3,5,5,79]), ([2,2,37],[3,13,173]), ([3,3,3,13],[5,7,11,17]),
  ([13,19],[2,5,5,7,19]), ([241],[3,7,317]), ([2,3,17,67],[5,13]), ([3,151],[3,7,307]),
  ([7,37],[2,3,3,3,3,41]), ([2,13,89],[2,2,31,37]), ([2,3,23,43],[3,17,19]), ([2,97],[2,5,11,61]),
  ([3,5,13],[2,5,11,61]), ([3,3,149],[3,5,7,53]), ([2,2,3,13,41],[7,73]), ([5,67],[3,7,313])]
set_option maxRecDepth 5000 in
private theorem b6861 : Segment 6861 6909 := fromTable 6861 48 w6861 (by decide +kernel)

private def w6909 : Array Witness := #[
  ([7,37],[2,5,5,7,19]), ([2,2,7,31],[2,3,19,53]), ([19,43],[2,11,277]), ([2,5,5,7,17],[2,13,37]),
  ([2,3,11,97],[7,73]), ([2,17,67],[2,2,19,61]), ([2,3,19,37],[3,29,31]), ([2,13,137],[2,3,13,43]),
  ([97],[2,2,5,11,31]), ([3,5,79],[3,3,7,7,13]), ([5,193],[2,13,229]), ([2,3,19,59],[2,97]),
  ([13,59],[2,17,181]), ([2,31,37],[2,2,13,89]), ([11,19],[2,3,3,373]), ([2,31,41],[2,7,313]),
  ([19,73],[2,3,13,71]), ([2,3,29,37],[2,2,2,61]), ([2,3,7,17],[3,19,109]), ([2,3,3,19,19],[2,5,43]),
  ([2,7,13],[3,13,173]), ([2,5,7,13],[2,2,5,7,43]), ([7,31],[2,3,3,373]), ([2,397],[2,3,3,11,31]),
  ([19,43],[2,2,11,139]), ([2,2,5,53],[2,3,11,89]), ([17,19],[2,2,3,19,29]), ([2,2,7,101],[2,2,13,79]),
  ([2,5,19],[3,13,173]), ([2,3,23,47],[2,2,113]), ([7,17],[2,2,5,11,31]), ([2,3,3,307],[2,7,101]),
  ([3,5,7,23],[2,31,73]), ([3,151],[3,3,7,103]), ([2,3,7,109],[5,11,43]), ([7,41],[3,7,317]),
  ([2,3,61],[3,3,17,43]), ([2,19,61],[2,2,13,89]), ([2,157],[3,3,11,67]), ([2,7,17],[2,5,11,61]),
  ([7,97],[2,3,5,11,19]), ([2,13,89],[2,2,19,61]), ([2,3,73],[3,13,167]), ([2,5,311],[2,17,113]),
  ([3,3,13,19],[2,5,11,43]), ([3,3,47],[3,7,311]), ([5,13],[2,5,13,53]), ([2,7,13,23],[2,5,277])]
set_option maxRecDepth 5000 in
private theorem b6909 : Segment 6909 6957 := fromTable 6909 48 w6909 (by decide +kernel)

private def w6957 : Array Witness := #[
  ([2,3,19,47],[3,13,41]), ([7,13,13],[3,5,5,7,11]), ([2,3,3,7,47],[17,61]), ([3,97],[3,3,3,13,19]),
  ([3,11,43],[2,17,163]), ([5,61],[3,7,317]), ([2,3,17,61],[3,13,19]), ([2,3,19,59],[2,7,17]),
  ([3,379],[2,2,31,47]), ([3,19,23],[3,5,13,29]), ([13,53],[2,43,73]), ([5,13],[3,3,13,59]),
  ([2,3,37],[3,13,173]), ([229],[3,3,7,107]), ([2,13,13],[3,3,11,67]), ([3,7,43],[3,7,17,17]),
  ([3,3,17],[2,2,5,11,31]), ([5,139],[3,7,13,23]), ([5,37],[2,5,7,97]), ([2,13,29],[2,3,17,61]),
  ([3,109],[2,5,5,7,19]), ([3,241],[3,3,5,139]), ([2,3,7,97],[5,7,83]), ([2,5,7,7,13],[2,5,61]),
  ([17,47],[2,11,281]), ([5,5,13],[3,7,317]), ([7,127],[2,11,277]), ([2,7,13,19],[2,41,43]),
  ([2,29,31],[3,7,13,19]), ([2,3,19,59],[2,2,5,13]), ([17],[2,5,17,41]), ([157],[3,3,3,11,23]),
  ([7,11,11],[2,37,83]), ([2,3,17,67],[2,2,3,13]), ([2,3,11,103],[193]), ([2,5,5,19],[2,3,19,53]),
  ([3,5,37],[2,3,29,37]), ([2,2,2,13],[2,5,13,53]), ([3,5,7],[2,5,13,53]), ([2,7,13,19],[2,29,61]),
  ([13,31],[2,3,7,157]), ([2,2,11,19],[2,3,13,79]), ([17,41],[2,23,137]), ([37],[3,11,211])]
set_option maxRecDepth 5000 in
private theorem b6957 : Segment 6957 7001 := fromTable 6957 44 w6957 (by decide +kernel)

private theorem allCases : Segment 3501 7001 :=
  (join
    (join
      (join
        (join
          (join (join b3501 b3549) (join b3597 b3645))
          (join (join b3693 b3741) (join b3789 (join b3837 b3885))))
        (join
          (join (join b3933 b3981) (join b4029 b4077))
          (join (join b4125 b4173) (join b4221 (join b4269 b4317)))))
      (join
        (join
          (join (join b4365 b4413) (join b4461 b4509))
          (join (join b4557 b4605) (join b4653 (join b4701 b4749))))
        (join
          (join (join b4797 b4845) (join b4893 b4941))
          (join (join b4989 b5037) (join b5085 (join b5133 b5181))))))
    (join
      (join
        (join
          (join (join b5229 b5277) (join b5325 b5373))
          (join (join b5421 b5469) (join b5517 (join b5565 b5613))))
        (join
          (join (join b5661 b5709) (join b5757 b5805))
          (join (join b5853 b5901) (join b5949 (join b5997 b6045)))))
      (join
        (join
          (join (join b6093 b6141) (join b6189 b6237))
          (join (join b6285 b6333) (join b6381 (join b6429 b6477))))
        (join
          (join (join b6525 b6573) (join b6621 (join b6669 b6717)))
          (join (join b6765 b6813) (join b6861 (join b6909 b6957)))))))

end OMA.TotientCover

open OMA.TotientCover in
theorem OMA.solution : OMA.R_oeis_a234567_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  obtain ⟨k, hk, hkm, hp⟩ := allCases n (by omega) (by omega)
  exact ⟨k, n - k, _, hk, by omega, by omega, rfl, good_index _ hp⟩
