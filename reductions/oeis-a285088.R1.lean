import OMAStatements.S_oeis_a285088

-- Reduction oeis-a285088.R1 of A285088: Numbers n such that the number of partitions of n(n+1)/2 (=A000041(A000217(n))) is prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a285088_R1

open OMA.S_oeis_a285088 Finset Real

lemma part_weight {m : ℕ} (p : Nat.Partition m) :
    ∑ i ∈ Icc 1 m, p.parts.count i * i = m := by
  have hs : p.parts.toFinset ⊆ Icc 1 m := by
    intro i hi
    have h := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos h, Nat.Partition.le_of_mem_parts h⟩
  rw [← Finset.sum_subset hs]
  · simpa [smul_eq_mul, p.parts_sum] using (Finset.sum_multiset_count p.parts).symm
  · intro i _ hi
    simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi)]

lemma count_bound {m : ℕ} (p : Nat.Partition m) (i : ↥(Icc 1 m)) :
    p.parts.count i.val < m + 1 := by
  have h := single_le_sum (f := fun j => p.parts.count j * j)
    (fun j _ => Nat.zero_le _) i.property
  rw [part_weight p] at h
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (mem_Icc.mp i.property).1).trans h)

lemma geom_cap {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) :
    (∑ j : Fin (m + 1), x ^ j.val) ≤ (1-x)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j), ← one_div, le_div_iff₀ (by linarith : 0 < 1-x),
    geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

/-- Encode a partition by its multiplicities. Dropping the total weight constraint
leaves independent geometric sums, one for each possible part size. -/
lemma weighted_count (m : ℕ) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    (partNum m : ℝ) * q ^ m ≤ ∏ i ∈ Icc 1 m, (1 - q ^ i)⁻¹ := by
  classical
  let code : Nat.Partition m → (↥(Icc 1 m) → Fin (m + 1)) :=
    fun p i => ⟨p.parts.count i.val, count_bound p i⟩
  have hi : Function.Injective code := by
    intro p r he
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro i
    by_cases h : i ∈ Icc 1 m
    · exact congrArg Fin.val (congrFun he ⟨i,h⟩)
    have hzero (s : Nat.Partition m) : i ∉ s.parts :=
      fun hs => h (mem_Icc.mpr ⟨s.parts_pos hs, Nat.Partition.le_of_mem_parts hs⟩)
    rw [Multiset.count_eq_zero_of_notMem (hzero p), Multiset.count_eq_zero_of_notMem (hzero r)]
  let rate := fun (i : ↥(Icc 1 m)) (j : Fin (m + 1)) => (q ^ i.val) ^ j.val
  have hprod (p : Nat.Partition m) : (∏ i, rate i (code p i)) = q ^ m := by
    simp only [rate, code, ← pow_mul, prod_pow_eq_pow_sum]
    rw [Finset.sum_coe_sort _ (fun i => i * p.parts.count i)]
    simp_rw [mul_comm _ (p.parts.count _)]
    rw [part_weight p]
  calc
    _ = ∑ p : Nat.Partition m, ∏ i, rate i (code p i) := by simp_rw [hprod]; simp [partNum]
    _ = ∑ b ∈ univ.image code, ∏ i, rate i (b i) := by rw [sum_image hi.injOn]
    _ ≤ ∑ b : ↥(Icc 1 m) → Fin (m + 1), ∏ i, rate i (b i) :=
      sum_le_univ_sum_of_nonneg (fun b => prod_nonneg fun i _ => by unfold rate; positivity)
    _ = ∏ i, ∑ j, rate i j := (Fintype.prod_sum rate).symm
    _ ≤ ∏ i : ↥(Icc 1 m), (1 - q ^ i.val)⁻¹ := by
      apply Finset.prod_le_prod
      · exact fun i _ => sum_nonneg fun j _ => by unfold rate; positivity
      · intro i _
        exact geom_cap (by positivity) (pow_lt_one₀ hq.le hu (by have := (mem_Icc.mp i.property).1; omega)) m
    _ = _ := prod_coe_sort _ (fun i => (1 - q ^ i)⁻¹)

lemma geom_pos_cap (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Icc 1 m, exp (-t) ^ i ≤ 1 / t := by
  have heq : Icc 1 m = Ico 1 (m + 1) := by ext i; simp
  have hlt : exp (-t) < 1 := by rw [exp_lt_one_iff]; linarith
  have he : exp (-t) * t ≤ 1 - exp (-t) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp t) (exp_pos (-t)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  rw [heq, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [pow_add, pow_one]
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (show (∑ j ∈ range m, exp (-t) ^ j) ≤
    (1 - exp (-t))⁻¹ by
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-exp (-t)), geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)) (exp_pos (-t)).le)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ht, one_mul]
  exact he

lemma invsq_cap (m : ℕ) : ∑ j ∈ range m, 1 / ((j : ℝ) + 1)^2 ≤ 2 := by
  suffices ∑ j ∈ range m, 1 / ((j : ℝ) + 1)^2 ≤ 2 - 1 / (m : ℝ) from
    this.trans (sub_le_self _ (by positivity))
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    by_cases hm : m = 0
    · subst m; norm_num
    have h : 1 / ((m : ℝ) + 1)^2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ)+1) := by
      have hpos : (0 : ℝ) < m := by positivity
      field_simp
      linarith
    linarith

/-- Expand each negative logarithm in powers. At order k the sum over part
sizes is bounded by 1/(kt), so the remaining sum costs at most 2/t. -/
lemma log_cap (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Icc 1 m, -log (1 - exp (-t) ^ i) ≤ 2 / t := by
  have hsum : HasSum (fun j : ℕ => ∑ i ∈ Icc 1 m, (exp (-t) ^ i) ^ (j + 1) / ((j : ℝ)+1))
      (∑ i ∈ Icc 1 m, -log (1 - exp (-t) ^ i)) := by
    refine hasSum_sum (f := fun (i j : ℕ) => (exp (-t) ^ i) ^ (j + 1) / ((j : ℝ)+1)) ?_
    intro i hi
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (by positivity)]
    exact pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (by have := (mem_Icc.mp hi).1; omega)
  apply le_of_tendsto' hsum.tendsto_sum_nat
  intro r
  calc
    _ ≤ ∑ j ∈ range r, 1 / ((j : ℝ)+1)^2 / t := by
      apply sum_le_sum
      intro j _
      have hp : (0 : ℝ) < (j : ℝ)+1 := by positivity
      have he (i : ℕ) : (exp (-t) ^ i) ^ (j + 1) = exp (-(((j : ℝ)+1)*t)) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg]
      simp_rw [he]
      rw [← Finset.sum_div]
      apply le_trans (div_le_div_of_nonneg_right (geom_pos_cap m (mul_pos hp ht)) hp.le)
      apply le_of_eq
      field_simp
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (invsq_cap r) ht.le

lemma partNum_pos (m : ℕ) : 0 < partNum m :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩

lemma log_partition_bound (m : ℕ) {t : ℝ} (ht : 0 < t) :
    log (partNum m : ℝ) ≤ (m : ℝ) * t + 2 / t := by
  have hq : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < (partNum m : ℝ) := by exact_mod_cast partNum_pos m
  have h := Real.log_le_log (by positivity) (weighted_count m (exp_pos _) hq)
  have hne (i : ℕ) (hi : i ∈ Icc 1 m) : (1 - exp (-t) ^ i)⁻¹ ≠ 0 := by
    apply ne_of_gt
    apply inv_pos.mpr
    exact sub_pos.mpr (pow_lt_one₀ (exp_pos _).le hq (by have := (mem_Icc.mp hi).1; omega))
  rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow, Real.log_exp, Real.log_prod hne] at h
  simp_rw [Real.log_inv] at h
  linarith [log_cap m ht]

/-- At the triangular index choose t = 2/(n + 1), so the two costs are n and n + 1. -/
lemma log_tri_bound (n : ℕ) :
    log (partNum (n * (n + 1) / 2) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
  have hm : ((n * (n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  refine (log_partition_bound _ (show 0 < (2 : ℝ) / (n + 1 : ℝ) by positivity)).trans ?_
  have hp : (0 : ℝ) < (n : ℝ)+1 := by positivity
  apply le_of_eq
  field_simp
  nlinarith

lemma tri_cap (n : ℕ) (hn : 39 ≤ n) :
    partNum (n * (n + 1) / 2) < (2 ^ (n - 1)) ^ 3 := by
  have hpos : 0 < (partNum (n * (n + 1) / 2) : ℝ) := by exact_mod_cast partNum_pos _
  have hh : (partNum (n * (n + 1) / 2) : ℝ) < (2 ^ (n - 1) : ℝ)^3 := by
    apply (Real.log_lt_log_iff hpos (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    have hn' : (39 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [log_tri_bound n, Real.log_two_gt_d9]
  exact_mod_cast hh

/-- Choose any subset of the parts from 2 to n, and fill the remainder with ones. -/
lemma tri_lower (n : ℕ) :
    2 ^ (n - 1) ≤ partNum (n * (n + 1) / 2) := by
  let m := n * (n + 1) / 2
  let S := (Icc 2 n).powerset
  have hsub (s : ↥S) : s.val ⊆ Icc 2 n := mem_powerset.mp s.property
  have hsum (s : ↥S) : s.val.val.sum ≤ m := by
    rw [sum_val]
    have hs : s.val ⊆ range (n + 1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hsub s hi)).2)
    refine (Finset.sum_le_sum_of_subset (f := id) hs).trans ?_
    simp [id, sum_range_id, m, Nat.mul_comm (n + 1) n]
  let p : ↥S → Nat.Partition m := fun s =>
    { parts := s.val.val + Multiset.replicate (m - s.val.val.sum) 1
      parts_pos := by
        intro i h
        rcases Multiset.mem_add.mp h with hi|hi
        · have := (mem_Icc.mp (hsub s (Finset.mem_val.mp hi))).1
          omega
        · rw [(Multiset.mem_replicate.mp hi).2]
          exact one_pos
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          Nat.add_sub_of_le (hsum s)] }
  have hmem (s : ↥S) (i : ℕ) : i ∈ s.val ↔ i ∈ (p s).parts ∧ 2 ≤ i := by
    constructor
    · intro hi
      exact ⟨Multiset.mem_add.mpr (.inl (Finset.mem_val.mpr hi)), (mem_Icc.mp (hsub s hi)).1⟩
    · rintro ⟨hi,hi2⟩
      rcases Multiset.mem_add.mp hi with h|h
      · exact Finset.mem_val.mp h
      · have := (Multiset.mem_replicate.mp h).2
        omega
  have hinj : Function.Injective p := by
    intro s t h
    apply Subtype.ext
    exact Finset.ext fun i => by rw [hmem, hmem, h]
  have hcard := Fintype.card_le_of_injective p hinj
  rw [Fintype.card_coe, show S = (Icc 2 n).powerset from rfl, card_powerset, Nat.card_Icc,
    show n + 1 - 2 = n - 1 by omega] at hcard
  exact hcard

/-- Starting with n = 2 keeps all logarithms strictly positive. The sum in
the OEIS heuristic diverges by comparison with the harmonic series. -/
lemma mass_growth :
    Filter.Tendsto (fun N : ℕ => ∑ i ∈ range N,
      1 / log (partNum ((i + 2) * (i + 2+1) / 2) : ℝ)) Filter.atTop Filter.atTop := by
  have hl (n : ℕ) : 0 < log (partNum ((n + 2) * (n + 2+1) / 2) : ℝ) := by
    have hp : 1 < partNum ((n + 2) * (n + 2+1) / 2) := by
      refine lt_of_lt_of_le ?_ (tri_lower (n + 2))
      exact one_lt_pow₀ (by norm_num) (by omega)
    exact Real.log_pos (by exact_mod_cast hp)
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => one_div_nonneg.mpr (hl n).le)).mp
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_nonneg_of_le (fun b => by positivity) ?_ (h.mul_left (3 : ℝ))
  intro n
  change 1 / ((n + 2 : ℕ) : ℝ) ≤ 3 * (1 / _)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (hl n)]
  have hbound := log_tri_bound (n + 2)
  push_cast at hbound ⊢
  linarith

/-- Below the cube of the cutoff, any composite surviving the sieve is a
product of two primes above the cutoff, possibly the same prime. -/
lemma rough_split {x y : ℕ} (hy : 1 < y) (hx : 0 < x) (hsize : x < y ^ 3)
    (hs : y < x.minFac) (hc : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y < p ∧ y < q ∧ x = p * q := by
  have hne : x ≠ 1 := by intro e; rw [e, Nat.minFac_one] at hs; omega
  have hp := Nat.minFac_prime hne
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hq; omega)
  have hqne : q ≠ 1 := by
    intro e
    rw [e, mul_one] at hq
    exact hc (hq.symm ▸ hp)
  have hqdiv : q ∣ x := ⟨x.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have hqmin := Nat.minFac_le_of_dvd (Nat.minFac_prime hqne).two_le
    (dvd_trans (Nat.minFac_dvd q) hqdiv)
  have hqy := lt_of_lt_of_le hs hqmin
  refine ⟨x.minFac, q, hp, ?_, hs, hqy.trans_le (Nat.minFac_le hqpos), hq⟩
  by_contra h
  have hsq := Nat.minFac_sq_le_self hqpos h
  have hbig : y ^ 3 ≤ x := by
    calc
      _ = y * y ^ 2 := by ring
      _ ≤ x.minFac * q := Nat.mul_le_mul hs.le ((Nat.pow_le_pow_left hqy.le 2).trans hsq)
      _ = _ := hq.symm
  exact hbig.not_gt hsize

open scoped Classical

/-- A lower estimate along arbitrarily long prefixes for surviving trial division.
Index i corresponds to triangular index i + 2. Composites are allowed. -/
def H1 : Prop :=
  let a := fun i : ℕ => partNum ((i + 2) * (i + 2 + 1) / 2)
  ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧
    (2 / 3 : ℝ) * (∑ i ∈ range N, 1 / log (a i : ℝ)) ≤
      (((range N).filter fun i => 2 ^ (i + 1) < (a i).minFac).card : ℝ)

/-- An upper estimate for representations by two large primes, allowing a square.
Here each index is counted only once. -/
def H2 : Prop :=
  let a := fun i : ℕ => partNum ((i + 2) * (i + 2 + 1) / 2)
  ∃ c : ℝ, c < 2 / 3 ∧ ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    (((range N).filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      2 ^ (i + 1) < p ∧ 2 ^ (i + 1) < q ∧ a i = p * q).card : ℝ) ≤
      c * (∑ i ∈ range N, 1 / log (a i : ℝ))

/-- If all prime values occur by index A, the excess of survivors over
two-prime products is bounded independently of the length of the prefix. -/
lemma sieve_cover (N A : ℕ)
    (hA : ∀ n : ℕ, A < n → ¬ (partNum (n * (n + 1) / 2)).Prime) :
    let a := fun i : ℕ => partNum ((i + 2) * (i + 2 + 1) / 2)
    ((range N).filter fun i => 2 ^ (i + 1) < (a i).minFac).card ≤ A + 39 +
      ((range N).filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        2 ^ (i + 1) < p ∧ 2 ^ (i + 1) < q ∧ a i = p * q).card := by
  intro a
  let s := (range N).filter fun i => 2 ^ (i + 1) < (a i).minFac
  let t := (range N).filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      2 ^ (i + 1) < p ∧ 2 ^ (i + 1) < q ∧ a i = p * q
  have hsub : s ⊆ range (A + 39) ∪ t := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hiN, hr⟩
    by_cases h : i < A + 39
    · exact mem_union_left _ (mem_range.mpr h)
    have hcap : a i < (2 ^ (i + 1)) ^ 3 := by
      have h' := tri_cap (i + 2) (by omega)
      rwa [show i + 2 - 1 = i + 1 by omega] at h'
    exact mem_union_right _ (mem_filter.mpr ⟨hiN, rough_split
      (one_lt_pow₀ (by norm_num) (by omega)) (partNum_pos _) hcap hr (hA (i + 2) (by omega))⟩)
  exact (card_le_card hsub).trans (by simpa only [card_range] using card_union_le (range (A+39)) t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285088.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro A
  by_contra h
  have hA : ∀ n : ℕ, A < n → ¬ (partNum (n * (n + 1) / 2)).Prime := by
    intro n hn hp
    exact h ⟨n, hp, hn⟩
  let a := fun i : ℕ => partNum ((i + 2) * (i + 2 + 1) / 2)
  let M := fun N : ℕ => ∑ i ∈ range N, 1 / log (a i : ℝ)
  let S := fun N : ℕ => ((range N).filter fun i => 2 ^ (i + 1) < (a i).minFac).card
  let B := fun N : ℕ => ((range N).filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      2 ^ (i + 1) < p ∧ 2 ^ (i + 1) < q ∧ a i = p * q).card
  obtain ⟨c, hc, K, hK⟩ := h2
  have hgap : 0 < 2 / 3 - c := sub_pos.mpr hc
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp mass_growth
    (((A : ℝ) + 40) / (2 / 3 - c)))
  obtain ⟨N, hN, hS⟩ := h1 (max K L)
  have hB : (B N : ℝ) ≤ c * M N := hK N (le_trans (le_max_left _ _) hN)
  change (2 / 3 : ℝ) * M N ≤ (S N : ℝ) at hS
  have hM : (A : ℝ) + 40 ≤ M N * (2 / 3 - c) :=
    (div_le_iff₀ hgap).mp (hL N (le_trans (le_max_right _ _) hN))
  have hs : S N ≤ A + 39 + B N := sieve_cover N A hA
  have hd : (S N : ℝ) ≤ A + 39 + (B N : ℝ) := by exact_mod_cast hs
  linarith

end OMA.R_oeis_a285088_R1
