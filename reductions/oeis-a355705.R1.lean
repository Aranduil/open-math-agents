import OMAStatements.S_oeis_a355705

-- Reduction oeis-a355705.R1 of A355705: Indices k of partition function p where p(k) and p(k) - 2 are twin primes.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a355705_R1

open Finset Real OMA.S_oeis_a355705
open scoped Classical

-- At fixed j, square the sieve cutoff, starting with the larger exponent.
-- Count only the tail 4k > 4^j. The permitted loss from a quarter is
-- 1 / (4 (j + 2)^2). The starting point B may depend on j.
def H1 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    let count := fun u : ℕ =>
      ((Ico (4^j/4 + 1) N).filter fun k =>
        ∀ q : ℕ, q.Prime → q^u ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2).card
    (j + 1) * (j + 3) * count (3 * 2^(j + 1)) ≤ 4 * (j + 2)^2 * count (3 * 2^j)

-- Among the cube-root survivors bound the proportion of products of
-- two primes on the upper side. Prime squares count as products.
def H2 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    let s := (range N).filter fun k =>
      ∀ q : ℕ, q.Prime → q^3 ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2
    9 * (s.filter fun k => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ partNum k = a * b).card ≤ 4 * s.card

-- The separate estimate for the lower side uses the same cutoff p(k)^(1/3).
def H3 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    let s := (range N).filter fun k =>
      ∀ q : ℕ, q.Prime → q^3 ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2
    9 * (s.filter fun k => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ partNum k - 2 = a * b).card ≤ 4 * s.card

-- The k hook partitions have distinct numbers of parts.
lemma index_le_part (k : ℕ) : k ≤ partNum k := by
  let hookPartition (i : Fin k) : Nat.Partition k := {
    parts := (k - i.val) ::ₘ Multiset.replicate i.val 1
    parts_pos := by
      intro j hj
      rcases Multiset.mem_cons.mp hj with h | h
      · omega
      · have := (Multiset.mem_replicate.mp h).2
        omega
    parts_sum := by
      rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega }
  have h : Function.Injective hookPartition := by
    intro i j h
    have e := congrArg (fun a : Nat.Partition k => a.parts.card) h
    simpa [hookPartition, Fin.ext_iff] using e
  simpa [partNum] using Fintype.card_le_of_injective _ h

lemma count_parts {k : ℕ} (p : Nat.Partition k) :
    ∑ i ∈ Icc 1 k, p.parts.count i * i = k := by
  have hh := p.toFinsuppAntidiag_mem_finsuppAntidiag
  rw [Finset.mem_finsuppAntidiag] at hh
  simpa [Nat.Partition.toFinsuppAntidiag, mul_comm] using hh.1

-- Each multiplicity vector contributes q^k in the expanded finite product.
lemma finite_product {q : ℝ} (k : ℕ) (hq : 0 ≤ q) :
    (partNum k : ℝ) * q ^ k ≤ ∏ i ∈ Icc 1 k, ∑ a ∈ range (k + 1), (q ^ i)^a := by
  classical
  let encode (p : Nat.Partition k) (i : ↥(Icc 1 k)) := p.parts.count i.val
  have encode_inj : Function.Injective encode := by
    intro p p' he
    apply Nat.Partition.ext
    ext i
    by_cases hi : i ∈ Icc 1 k
    · exact congrFun he ⟨i, hi⟩
    · have h (a : Nat.Partition k) : i ∉ a.parts :=
        fun e => hi (mem_Icc.mpr ⟨a.parts_pos e, Nat.Partition.le_of_mem_parts e⟩)
      simp [Multiset.count_eq_zero_of_notMem (h p), Multiset.count_eq_zero_of_notMem (h p')]
  have encode_mem (p : Nat.Partition k) :
      encode p ∈ Fintype.piFinset (fun _ : ↥(Icc 1 k) => range (k + 1)) := by
    rw [Fintype.mem_piFinset]
    intro i
    have hm := single_le_sum (f := fun j => p.parts.count j * j)
      (fun j _ => Nat.zero_le _) i.property
    rw [count_parts] at hm
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans
      (Nat.le_mul_of_pos_right _ (mem_Icc.mp i.property).1) hm))
  rw [← prod_attach, attach_eq_univ, prod_univ_sum]
  have hsub : univ.image encode ⊆
      Fintype.piFinset (fun _ : ↥(Icc 1 k) => range (k + 1)) := by
    rintro _ hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact encode_mem p
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (by
    intros; exact prod_nonneg (fun _ _ => by positivity)))
  rw [sum_image encode_inj.injOn]
  suffices ∀ p : Nat.Partition k, (∏ i : ↥(Icc 1 k), (q ^ i.val) ^ (encode p i)) = q^k by
    simp_rw [this]
    simp [partNum]
  intro p
  simp_rw [← pow_mul, encode, mul_comm _ (p.parts.count _)]
  rw [Finset.prod_pow_eq_pow_sum, ← attach_eq_univ,
    sum_attach _ (fun i => p.parts.count i * i), count_parts]

lemma geom_upper {x : ℝ} (hx : 0 ≤ x) (hl : x < 1) (l : ℕ) :
    ∑ a ∈ range l, x^a ≤ (1-x)⁻¹ := by
  rw [geom_sum_eq hl.ne, ← neg_sub (1:ℝ) x, div_neg, ← neg_div, neg_sub, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx _)) (by linarith)

lemma geom_pos_part {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∑ i ∈ Icc 1 k, exp (-x)^i ≤ 1/x := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h2 := geom_upper (exp_pos _).le h1 (k + 1)
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive (fun a => exp (-x)^a) (by decide : 0 ≤ 1)
    (by omega : 1 ≤ k + 1), show Ico 1 (k + 1) = Icc 1 k by ext; simp,
    show Ico 0 1 = {0} by decide] at h2
  simp only [sum_singleton, pow_zero] at h2
  have h3 : (1 - exp (-x))⁻¹ ≤ 1 + 1 / x := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (by
      rw [← exp_neg]; linarith : 0 < 1 - (exp x)⁻¹)]
    field_simp
    linarith [add_one_le_exp x]
  linarith

-- Expand the logarithms, sum over part sizes first and bound the term
-- with exponent n + 1 by t / (n + 1)^2.
lemma log_bound (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ Icc 1 k, -log (1 - exp (-(1/t))^i) ≤ 2 * t := by
  have hq : exp (-(1/t)) < 1 := exp_lt_one_iff.mpr (by simp [ht])
  have hlog : HasSum (fun n : ℕ =>
      ∑ i ∈ Icc 1 k, (exp (-(1/t))^i)^(n + 1) / (n + 1 : ℝ))
      (∑ i ∈ Icc 1 k, -log (1 - exp (-(1/t))^i)) := by
    apply hasSum_sum
    intro i hi
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (by positivity)]
    exact pow_lt_one₀ (exp_pos _).le hq (by have := (mem_Icc.mp hi).1; omega)
  have hz : HasSum (fun n : ℕ => t * (1 / (n + 1 : ℝ)^2)) (t * (π^2/6)) := by
    have hz0 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using hz0.mul_left t
  apply le_trans (hasSum_le _ hlog hz)
  · have : π^2/6 ≤ 2 := by nlinarith [pi_lt_d2, pi_pos]
    nlinarith
  intro n
  rw [← Finset.sum_div]
  have hsum := geom_pos_part (x := (↑n + 1)/t) (by positivity) k
  have e (i : ℕ) : (exp (-(1/t))^i)^(n + 1) = exp (-((n:ℝ) + 1)/t)^i := by
    rw [← pow_mul, mul_comm i, pow_mul, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [e]
  rw [neg_div]
  apply le_trans (div_le_div_of_nonneg_right hsum (by positivity))
  exact le_of_eq (by field_simp)

-- Evaluating at exp(-1/t) gives p(k) <= exp(3t) when k <= t^2.
lemma part_bound (k t : ℕ) (ht : 0 < t) (hk : k ≤ t^2) :
    partNum k < 2^(6 * t) := by
  have ht' : (0:ℝ) < t := by positivity
  let q := exp (-(1/(t:ℝ)))
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by simp [ht'])
  have h : (partNum k : ℝ) * q^k ≤ exp (2 * t) := by
    apply le_trans (finite_product k hq.le)
    apply le_trans _ (exp_le_exp.mpr (log_bound k t ht'))
    rw [Real.exp_sum]
    refine prod_le_prod (fun i hi => sum_nonneg fun a _ => by positivity) ?_
    intro i hi
    have hqi : q^i < 1 := pow_lt_one₀ hq.le hq1 (by have := (mem_Icc.mp hi).1; omega)
    rw [Real.exp_neg, Real.exp_log (sub_pos.mpr hqi)]
    exact geom_upper (pow_nonneg hq.le _) hqi _
  have hi : (k : ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hk
  have hpart : (partNum k : ℝ) ≤ exp (3 * t) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hq k)).mp
    apply le_trans h
    unfold q
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    field_simp
    nlinarith
  have h3 : exp (3 * t) < (2:ℝ)^(6 * t) := by
    rw [mul_comm 3, Real.exp_nat_mul, pow_mul]
    apply pow_lt_pow_left₀ _ (exp_pos _).le ht.ne'
    have hh := exp_one_lt_d9
    have : exp 3 = (exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    apply lt_of_lt_of_le (pow_lt_pow_left₀ hh (exp_pos _).le (by decide : (3:ℕ) ≠ 0))
    norm_num
  exact_mod_cast hpart.trans_lt h3

-- On this whole interval even the smallest prime exceeds the cutoff.
lemma initial (j k : ℕ) (hk : 4 * k ≤ 4^j) : partNum k < 2^(3 * 2^j) := by
  cases j with
  | zero =>
    have : k = 0 := by norm_num at hk; omega
    subst k
    norm_num [partNum]
  | succ j =>
    rw [pow_succ, ← mul_assoc, mul_right_comm]
    apply part_bound k (2^j) (by positivity)
    rw [pow_succ] at hk
    rw [← pow_mul, mul_comm j, pow_mul, show (2:ℕ)^2 = 4 by decide]
    omega

lemma split_card (r N : ℕ) (h : r ≤ N) (f : ℕ → Prop)
    (he : ∀ k < r, f k) :
    ((range N).filter f).card = r + ((Ico r N).filter f).card := by
  have eq : (range N).filter f = range r ∪ (Ico r N).filter f := by
    ext k
    simp only [mem_filter, mem_union, mem_range, mem_Ico]
    by_cases hk : k < r
    · simp [hk, he k hk, hk.trans_le h]
    · simp [hk, le_of_not_gt hk]
  have hd : Disjoint (range r) ((Ico r N).filter f) := by
    rw [disjoint_left]
    intro k hk h'
    exact not_lt_of_ge (mem_Ico.mp (mem_filter.mp h').1).1 (mem_range.mp hk)
  rw [eq, card_union_of_disjoint hd, card_range]

-- Both counts have the same initial block of length r. On their tails
-- the hypothesis compares c at level j + 1 to b at level j.
lemma step_arith (j d r b c : ℕ) (hr : 4^j ≤ 4 * r)
    (h : (j + 1) * (j + 3) * c ≤ 4 * (j + 2)^2 * b)
    (ih : d * 4^(j + 1) * (j + 2) ≤ 8 * (j + 3) * (r + c)) :
    (d + 1) * 4^j * (j + 1) ≤ 8 * (j + 2) * (r + b) := by
  rw [pow_succ] at ih
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (j + 2))
  have h1 := Nat.mul_le_mul_left (j + 1) ih
  have h2 := Nat.mul_le_mul_left (4 * (j + 2) * (j + 1)) hr
  nlinarith only [h1, h2, h, Nat.zero_le (r * j^2), Nat.zero_le (r * j), Nat.zero_le r]

-- Each step adds at least 1/8 to the count scaled by (j + 2)/((j + 1)4^j).
-- Induct on the finite depth d. No threshold uniform in j is needed.
lemma amplify (R : ℕ → ℕ → Prop)
    (start : ∀ j k : ℕ, 4 * k ≤ 4^j → R j k)
    (retain : ∀ j : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      (j + 1) * (j + 3) * ((Ico (4^j/4 + 1) N).filter (R (j + 1))).card ≤
        4 * (j + 2)^2 * ((Ico (4^j/4 + 1) N).filter (R j)).card) :
    ∀ d j : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      d * 4^j * (j + 1) ≤ 8 * (j + 2) * ((range N).filter (R j)).card := by
  intro d
  induction d with
  | zero => exact fun j => ⟨0, fun N _ => by simp⟩
  | succ d ih =>
    intro j
    obtain ⟨M, hm⟩ := ih (j + 1)
    obtain ⟨L, hl⟩ := retain j
    let r := 4^j/4 + 1
    refine ⟨max r (max M L), ?_⟩
    intro N hN
    have hr : r ≤ N := by omega
    have hc : ∀ k < r, 4 * k ≤ 4^j := by unfold r; omega
    have hi := hm N (by omega)
    rw [split_card r N hr (R (j + 1)) (fun k hk => start (j + 1) k
      ((hc k hk).trans (by rw [pow_succ]; omega)))] at hi
    rw [split_card r N hr (R j) (fun k hk => start j k (hc k hk))]
    exact step_arith j d r _ _ (by unfold r; omega) (hl N (by omega)) hi

-- If the cofactor of the least prime were composite, n would be at
-- least the cube of that least prime.
lemma semiprime {n : ℕ} (hn : 2 ≤ n)
    (rough : ∀ q : ℕ, q.Prime → q^3 ≤ n → ¬q ∣ n)
    (hc : ¬n.Prime) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b := by
  let a := n.minFac
  let b := n/a
  have hp : a.Prime := Nat.minFac_prime (by omega)
  have ha := hp.two_le
  have e : a * b = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    rw [e, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  refine ⟨a, b, hp, ?_, e.symm⟩
  by_contra hb
  have hb' : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : b.minFac ∣ n := dvd_trans (Nat.minFac_dvd b) (e ▸ dvd_mul_left b a)
  have hle : a ≤ b.minFac := Nat.minFac_le_of_dvd hb'.two_le hdiv
  have h2 : a^2 ≤ b := (Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) hb)
  apply rough a hp _ (Nat.minFac_dvd n)
  rw [pow_succ', ← e]
  exact Nat.mul_le_mul_left _ h2

lemma many_survivors (h : H1) (C : ℕ) :
    ∃ B : ℕ, ∀ N ≥ B, C ≤ ((range N).filter fun k =>
      ∀ q : ℕ, q.Prime → q^3 ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2).card := by
  let R := fun j k : ℕ =>
    ∀ q : ℕ, q.Prime → q^(3 * 2^j) ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2
  have start : ∀ j k : ℕ, 4 * k ≤ 4^j → R j k := by
    intro j k hk q hq hb
    exact False.elim ((initial j k hk).not_ge
      ((Nat.pow_le_pow_left hq.two_le _).trans hb))
  obtain ⟨B, hb⟩ := amplify R start h (16 * C) 0
  refine ⟨B, fun N hn => ?_⟩
  have hh := hb N hn
  norm_num [R] at hh
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a355705.main := by
  rintro h1 ⟨B, h2⟩ ⟨D, h3⟩
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨A, hA⟩ := many_survivors h1 (9 * (K + 4) + 1)
  let N := max A (max B D)
  let s := (range N).filter fun k =>
    ∀ q : ℕ, q.Prime → q^3 ≤ partNum k → ¬q ∣ partNum k ∧ ¬q ∣ partNum k - 2
  let U := s.filter fun k => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ partNum k = a * b
  let V := s.filter fun k => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ partNum k - 2 = a * b
  have hs : 9 * (K + 4) + 1 ≤ s.card := hA N (by unfold N; omega)
  have hu : 9 * U.card ≤ 4 * s.card := h2 N (by unfold N; omega)
  have hv : 9 * V.card ≤ 4 * s.card := h3 N (by unfold N; omega)
  -- The two exceptional sets cover at most eight ninths of s.
  have h : ¬s ⊆ range (K + 4) ∪ (U ∪ V) := by
    intro he
    have ht := (card_le_card he).trans (card_union_le _ _)
    rw [card_range] at ht
    have hUV := card_union_le U V
    omega
  obtain ⟨k, hk, hbad⟩ := not_subset.mp h
  simp only [mem_union, mem_range, not_or, not_lt] at hbad
  have hk' := hbad.1
  have hn := index_le_part k
  have hr := (mem_filter.mp hk).2
  refine ⟨k, ⟨?_, ?_⟩, by omega⟩
  · by_contra hc
    apply hbad.2.1
    exact mem_filter.mpr ⟨hk, semiprime (by omega : 2 ≤ partNum k)
      (fun q hq hqt => (hr q hq hqt).1) hc⟩
  · by_contra hc
    apply hbad.2.2
    exact mem_filter.mpr ⟨hk, semiprime (by omega : 2 ≤ partNum k - 2)
      (fun q hq hqt => (hr q hq (by omega)).2) hc⟩

end OMA.R_oeis_a355705_R1
