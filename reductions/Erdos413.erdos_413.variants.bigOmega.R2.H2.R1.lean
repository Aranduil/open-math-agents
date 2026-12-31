import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R2

-- Reduction Erdos413.erdos_413.variants.bigOmega.R2.H2.R1
-- of step Erdos413.erdos_413.variants.bigOmega.R2.H2
-- Credit: @granaria

/- Six initial lags (`60`-wheel), a supercritical middle window, and a pure-`ℕ`
squarefree-square `2^(Ω m / 2)` divisor-moment elimination of all tail lags
`j ≥ 10 * (Nat.log 2 k + 1)^2` for every `k ≥ 128`. -/

open ArithmeticFunction
open scoped Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H2_R1

def H1 : Prop :=
  ∀ T K : ℕ, (∃ n : ℕ, T ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Ω (n - j) ≤ j) →
    ∃ k ≥ K, T ≤ 2 ^ k ∧
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun m =>
      (60 * m - 1).Prime ∧ (30 * m - 1).Prime ∧
      Ω (20 * m - 1) ≤ 2 ∧ Ω (15 * m - 1) ≤ 2 ∧
      Ω (12 * m - 1) ≤ 4 ∧ Ω (10 * m - 1) ≤ 4 ∧
      ∀ j ≤ 4 * (Nat.log 2 k + 1), 7 ≤ j → Ω (60 * m - j) ≤ j
    2 * 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) < A.card

def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun m =>
      (60 * m - 1).Prime ∧ (30 * m - 1).Prime ∧
      Ω (20 * m - 1) ≤ 2 ∧ Ω (15 * m - 1) ≤ 2 ∧
      Ω (12 * m - 1) ≤ 4 ∧ Ω (10 * m - 1) ≤ 4 ∧
      ∀ j ≤ 4 * (Nat.log 2 k + 1), 7 ≤ j → Ω (60 * m - j) ≤ j
    let B := A.filter fun m =>
      ∃ j < 10 * (Nat.log 2 k + 1) ^ 2,
        4 * (Nat.log 2 k + 1) < j ∧ j < Ω (60 * m - j)
    2 * B.card ≤ A.card

section

open Finset

private theorem six {m : ℕ} (hm : 1 ≤ m)
    (a : (60 * m - 1).Prime) (b : (30 * m - 1).Prime)
    (c : Ω (20 * m - 1) ≤ 2) (d : Ω (15 * m - 1) ≤ 2)
    (e : Ω (12 * m - 1) ≤ 4) (f : Ω (10 * m - 1) ≤ 4)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) : Ω (60 * m - j) ≤ j := by
  interval_cases j
  · exact (cardFactors_apply_prime a).le
  · rw [show 60 * m - 2 = 2 * (30 * m - 1) by omega,
      cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_two,
      cardFactors_apply_prime b]
  · rw [show 60 * m - 3 = 3 * (20 * m - 1) by omega,
      cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_three]
    omega
  · rw [show 60 * m - 4 = 4 * (15 * m - 1) by omega,
      cardFactors_mul (by decide) (by omega),
      show Ω 4 = 2 from cardFactors_apply_prime_pow (k := 2) Nat.prime_two]
    omega
  · rw [show 60 * m - 5 = 5 * (12 * m - 1) by omega,
      cardFactors_mul (by decide) (by omega), cardFactors_apply_prime (by decide : Nat.Prime 5)]
    omega
  · rw [show 60 * m - 6 = 6 * (10 * m - 1) by omega,
      cardFactors_mul (by decide) (by omega), show Ω 6 = 2 by
        rw [show 6 = 2 * 3 by decide, cardFactors_mul (by decide) (by decide),
          cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]]
    omega

private theorem splitSq {m : ℕ} (hm : 0 < m) :
    ∃ u v : ℕ, m = v ^ 2 * u ∧ Squarefree u := by
  let P := fun v : ℕ => v ^ 2 ∣ m
  let v := Nat.findGreatest P m
  have h : P 1 := by simp [P]
  have hv : 1 ≤ v := Nat.le_findGreatest hm h
  obtain ⟨u, hu⟩ : v ^ 2 ∣ m := Nat.findGreatest_spec hm h
  refine ⟨u, v, hu, ?_⟩
  intro x hx
  have hd : P (v * x) := by
    unfold P
    rw [hu, mul_pow, sq x]
    exact mul_dvd_mul_left _ hx
  have hb : v * x ≤ m := Nat.le_of_dvd hm ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  have he : v * x ≤ v := Nat.le_findGreatest hb hd
  have hx1 : x ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using he) hv
  have hx0 : x ≠ 0 := by
    intro hz
    simp [P, hz, hm.ne'] at hd
  exact Nat.isUnit_iff.mpr (by omega)

private theorem weight {m : ℕ} (hm : 0 < m) :
    ∃ u v : ℕ, m = v ^ 2 * u ∧ 2 ^ (Ω m / 2) ≤ v * u.divisors.card := by
  obtain ⟨u, v, rfl, hs⟩ := splitSq hm
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hm
  have hu := hs.ne_zero
  have he : u.divisors.card = 2 ^ Ω u := by
    rw [Nat.card_divisors hu, cardFactors_apply, ← List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hu).mp hs)]
    change _ = 2 ^ u.primeFactors.card
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hs hp hd]
  have hv' : 2 ^ Ω v ≤ v := by
    rw [cardFactors_apply]
    exact (List.pow_card_le_prod _ _ fun _ h =>
      (Nat.prime_of_mem_primeFactorsList h).two_le).trans_eq (Nat.prod_primeFactorsList hv)
  refine ⟨u, v, rfl, ?_⟩
  rw [cardFactors_mul (pow_ne_zero _ hv) hu, cardFactors_pow, he]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (2 * Ω v + Ω u) / 2 ≤ Ω v + Ω u by omega)).trans
      (by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ hv')

private theorem harmonic (M N : ℕ) :
    ∑ d ∈ Ioc 0 N, M / d ≤ M * (Nat.log 2 N + 1) := by
  have maps : ∀ d ∈ Ioc 0 N, Nat.log 2 d ∈ range (Nat.log 2 N + 1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hd).2))
  rw [← sum_fiberwise_of_maps_to maps, mul_comm M, ← card_range (Nat.log 2 N + 1),
    ← smul_eq_mul, ← sum_const, card_range]
  apply sum_le_sum
  intro i _
  let S := (Ioc 0 N).filter fun d => Nat.log 2 d = i
  have sub : S ⊆ Ico (2 ^ i) (2 ^ (i + 1)) := by
    intro d hd
    obtain ⟨hd0, he⟩ := mem_filter.mp hd
    rw [← he]
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (mem_Ioc.mp hd0).1.ne',
      Nat.lt_pow_succ_log_self (by decide) d⟩
  have hc : S.card ≤ 2 ^ i := by
    apply (card_le_card sub).trans
    rw [Nat.card_Ico, pow_succ]
    omega
  calc
    _ ≤ ∑ _d ∈ S, M / 2 ^ i := sum_le_sum fun d hd =>
      Nat.div_le_div_left (mem_Ico.mp (sub hd)).1 (by positivity)
    _ = S.card * (M / 2 ^ i) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 ^ i * (M / 2 ^ i) := Nat.mul_le_mul_right _ hc
    _ ≤ M := Nat.mul_div_le _ _

-- Count each square divisor v² with weight v, then count divisors of the quotient.
private theorem moment (N : ℕ) :
    ∑ m ∈ Ioc 0 N, 2 ^ (Ω m / 2) ≤ N * (Nat.log 2 N + 1) ^ 2 := by
  let S := Ioc 0 N
  let w := fun m v d : ℕ => if v ^ 2 * d ∣ m then 1 else 0
  have point : ∀ m ∈ S, 2 ^ (Ω m / 2) ≤ ∑ v ∈ S, v * ∑ d ∈ S, w m v d := by
    intro m hm
    obtain ⟨hm, hN⟩ := mem_Ioc.mp hm
    obtain ⟨u, v, rfl, h⟩ := weight hm
    have hv : 0 < v := by
      by_contra! h0
      simp [Nat.eq_zero_of_le_zero h0] at hm
    have hvS : v ∈ S := mem_Ioc.mpr ⟨hv, (Nat.le_of_dvd hm
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))).trans hN⟩
    refine h.trans (le_trans ?_ (single_le_sum (f := fun x => x * ∑ d ∈ S, w (v ^ 2 * u) x d)
      (fun _ _ => Nat.zero_le _) hvS))
    apply Nat.mul_le_mul_left
    unfold w
    rw [sum_boole, Nat.cast_id]
    apply card_le_card
    intro d hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.divisor_le hd).trans ((Nat.le_mul_of_pos_left u (by positivity : 0 < v ^ 2)).trans hN)⟩,
      mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd)⟩
  refine (sum_le_sum point).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ S, (N / v) * (Nat.log 2 N + 1) := by
      apply sum_le_sum
      intro v hv
      rw [← mul_sum, sum_comm, mul_sum]
      apply le_trans _ (harmonic (N / v) N)
      apply sum_le_sum
      intro d _
      unfold w S
      rw [sum_boole, Nat.cast_id, Nat.Ioc_filter_dvd_card_eq_div,
        ← Nat.div_div_eq_div_mul, sq, ← Nat.div_div_eq_div_mul]
      exact (Nat.mul_div_le_mul_div_assoc _ _ _).trans
        (Nat.div_le_div_right (Nat.mul_div_le _ _))
    _ ≤ N * (Nat.log 2 N + 1) ^ 2 := by
      rw [← sum_mul, sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (harmonic N N)

private theorem loss (r J : ℕ) :
    (r - J) * 2 ^ (J / 2) ≤ 2 * 2 ^ (r / 2) := by
  by_cases h : J ≤ r
  · have hs : r - J ≤ 2 * 2 ^ ((r - J) / 2) := by
      have := Nat.lt_two_pow_self (n := (r - J) / 2)
      omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private theorem countTail (N J : ℕ) (D : Finset ℕ)
    (bad : ∀ n ∈ D, 0 < n ∧ n ≤ N ∧
      ∃ j : ℕ, J ≤ j ∧ j ≤ Nat.log 2 n ∧ j < Ω (n - j)) :
    D.card * 2 ^ (J / 2) ≤ 2 * (N * (Nat.log 2 N + 1) ^ 2) := by
  let F := fun m : ℕ => Ico (m + J) (m + Ω m)
  have sub : D ⊆ (Ioc 0 N).biUnion F := by
    intro n hn
    obtain ⟨hp, hN, j, hj, hj', hf⟩ := bad n hn
    have := Nat.log_lt_self 2 hp.ne'
    exact mem_biUnion.mpr ⟨n - j, mem_Ioc.mpr (by omega), mem_Ico.mpr (by omega)⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  apply le_trans _ (Nat.mul_le_mul_left 2 (moment N))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  unfold F
  rw [Nat.card_Ico, Nat.add_sub_add_left]
  exact loss _ _

private theorem scale (i : ℕ) (hi : 7 ≤ i) : 2 * (i + 1) ^ 2 ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith

private theorem tail {k : ℕ} (hk : 128 ≤ k) (D : Finset ℕ)
    (bad : ∀ n ∈ D, 0 < n ∧ n ≤ 2 ^ (k + 1) ∧
      ∃ j : ℕ, 10 * (Nat.log 2 k + 1) ^ 2 ≤ j ∧ j ≤ Nat.log 2 n ∧ j < Ω (n - j)) :
    D.card < 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) := by
  let L := Nat.log 2 k + 1
  have hi : 7 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hl : 8 ≤ L := by unfold L; omega
  have hs : 2 * L ^ 2 ≤ k :=
    (scale _ hi).trans (Nat.pow_log_le_self _ (by omega))
  have small : 8 * (k + 2) ^ 2 < 2 ^ (3 * L ^ 2) := by
    have h : k < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) k
    have h' : k + 2 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc
      _ ≤ 2 ^ 3 * (2 ^ (L + 1)) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h' 2)
      _ = 2 ^ (3 + (L + 1) * 2) := by rw [← pow_mul, ← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have bound := countTail _ _ D bad
  rw [Nat.log_pow (by decide), show 10 * (Nat.log 2 k + 1) ^ 2 / 2 = 5 * L ^ 2 by
    unfold L; omega] at bound
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (5 * L ^ 2))
  calc
    _ ≤ _ := bound
    _ ≤ 2 ^ k * (8 * (k + 2) ^ 2) := by rw [pow_succ]; ring_nf; omega
    _ < 2 ^ k * 2 ^ (3 * L ^ 2) := Nat.mul_lt_mul_of_pos_left small (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      change 2 ^ (k + 3 * L ^ 2) = 2 ^ (k - 2 * L ^ 2 + 5 * L ^ 2)
      congr 1
      omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R2.H2 := by
  rintro h₁ ⟨K₀, h₂⟩ T h4
  obtain ⟨k, hk, hT, ha⟩ := h₁ T (max K₀ 128) h4
  obtain ⟨hk₀, hk'⟩ := max_le_iff.mp hk
  have hb := h₂ k hk₀
  let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun m =>
      (60 * m - 1).Prime ∧ (30 * m - 1).Prime ∧
      Ω (20 * m - 1) ≤ 2 ∧ Ω (15 * m - 1) ≤ 2 ∧
      Ω (12 * m - 1) ≤ 4 ∧ Ω (10 * m - 1) ≤ 4 ∧
      ∀ j ≤ 4 * (Nat.log 2 k + 1), 7 ≤ j → Ω (60 * m - j) ≤ j
  let B := A.filter fun m =>
      ∃ j < 10 * (Nat.log 2 k + 1) ^ 2,
        4 * (Nat.log 2 k + 1) < j ∧ j < Ω (60 * m - j)
  let J := 10 * (Nat.log 2 k + 1) ^ 2
  let D := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n =>
    ∃ j ∈ Finset.Icc J (Nat.log 2 n), j < Ω (n - j)
  have ht : D.card < 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) := by
    apply tail hk'
    intro n hn
    obtain ⟨hi, j, hj, hj'⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    exact ⟨lt_of_lt_of_le (by positivity) hl, hu, j, (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2, hj'⟩
  have big : D.card < (A \ B).card := by
    change 2 * 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) < A.card at ha
    change 2 * B.card ≤ A.card at hb
    rw [Finset.card_sdiff_of_subset (show B ⊆ A from Finset.filter_subset _ _)]
    omega
  have bounds : ∀ m ∈ A, 2 ^ k ≤ 60 * m ∧ 60 * m ≤ 2 ^ (k + 1) := by
    intro m hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    omega
  have good : ∃ m ∈ A \ B, 60 * m ∉ D := by
    by_contra! h
    apply big.not_ge
    apply Finset.card_le_card_of_injOn (fun m => 60 * m) h
    intro x _ y _ he
    change 60 * x = 60 * y at he
    omega
  obtain ⟨m, hm, hd⟩ := good
  obtain ⟨ha', hb'⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hl, hu⟩ := bounds m ha'
  obtain ⟨_, a, b, c, d, e, f, early⟩ := Finset.mem_filter.mp ha'
  have hn : 2 ≤ 60 * m := by
    exact (Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (show 1 ≤ k by omega)).trans hl
  refine ⟨60 * m, hT.trans hl, hn, ?_⟩
  intro j hj hj'
  by_cases h6 : j ≤ 6
  · exact six (by omega) a b c d e f j hj h6
  by_cases he : j ≤ 4 * (Nat.log 2 k + 1)
  · exact early j he (by omega)
  by_contra! fail
  by_cases hJ : j < J
  · exact hb' (Finset.mem_filter.mpr ⟨ha', j, hJ, lt_of_not_ge he, fail⟩)
  · exact hd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, j,
      Finset.mem_Icc.mpr ⟨le_of_not_gt hJ, hj'⟩, fail⟩)

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H2_R1
