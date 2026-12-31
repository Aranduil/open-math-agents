import OMAStatements.S_oeis_a236464

-- Reduction oeis-a236464.R1 of A236464: Primes p with prime(p) + 2 and prime(p) + 6 both prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236464_R1

-- Call x rough if its least prime factor is strictly greater than its cube root.
-- On such x ≥ 2, counting divisors in the interval (∛x, √x] detects composites
-- exactly once. We apply this to the rank and the two shifts of each prime q.
-- The first two estimates concern roughness alone. In both remaining estimates
-- a q with all three coordinates prime contributes zero to each divisor sum.

-- Supply of prime starts with two rough shifts, without restricting the rank.
def H1 : Prop :=
  ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    let X : ℕ := 2 ^ j
    let U := (Finset.Icc 3 X).filter fun q =>
      q.Prime ∧ q + 2 < (q + 2).minFac ^ 3 ∧ q + 6 < (q + 6).minFac ^ 3
    8 * X.primeCounting ^ 3 ≤ X ^ 2 * U.card

-- A lower bound on the fraction of those starts whose rank is also rough.
def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let X : ℕ := 2 ^ j
    let U := (Finset.Icc 3 X).filter fun q =>
      q.Prime ∧ q + 2 < (q + 2).minFac ^ 3 ∧ q + 6 < (q + 6).minFac ^ 3
    let S := U.filter fun q => q.primeCounting < q.primeCounting.minFac ^ 3
    13 * X.primeCounting.primeCounting * U.card ≤ 8 * X.primeCounting * S.card

-- Upper bound on single divisor incidences, counted by coordinate.
def H3 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let X : ℕ := 2 ^ j
    let U := (Finset.Icc 3 X).filter fun q =>
      q.Prime ∧ q + 2 < (q + 2).minFac ^ 3 ∧ q + 6 < (q + 6).minFac ^ 3
    let S := U.filter fun q => q.primeCounting < q.primeCounting.minFac ^ 3
    let D := fun x : ℕ => (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card
    let K := fun q : ℕ => D q.primeCounting + D (q + 2) + D (q + 6)
    2 * X ^ 2 * (∑ q ∈ S, K q) ≤ 35 * (X.primeCounting ^ 2 * X.primeCounting.primeCounting)

-- Lower bound on the second moment relative to the first.
def H4 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let X : ℕ := 2 ^ j
    let U := (Finset.Icc 3 X).filter fun q =>
      q.Prime ∧ q + 2 < (q + 2).minFac ^ 3 ∧ q + 6 < (q + 6).minFac ^ 3
    let S := U.filter fun q => q.primeCounting < q.primeCounting.minFac ^ 3
    let D := fun x : ℕ => (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card
    let K := fun q : ℕ => D q.primeCounting + D (q + 2) + D (q + 6)
    16 * (∑ q ∈ S, K q) ≤ 9 * ∑ q ∈ S, K q ^ 2

lemma count_prime (q : ℕ) (hq : q.Prime) :
    q.primeCounting = Nat.count Nat.Prime q + 1 := by
  change Nat.count Nat.Prime (q + 1) = _
  rw [Nat.count_succ, if_pos hq]

lemma unrank {q : ℕ} (hq : q.Prime) : S_oeis_a236464.prime q.primeCounting = q := by
  rw [S_oeis_a236464.prime, count_prime q hq, Nat.add_sub_cancel, Nat.nth_count hq]

lemma rank {k : ℕ} (hk : 0 < k) : (S_oeis_a236464.prime k).primeCounting = k := by
  rw [S_oeis_a236464.prime, count_prime _ (Nat.prime_nth_prime _),
    Nat.count_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)]
  omega

lemma rank_iff :
    {p : ℕ | p.Prime ∧ (S_oeis_a236464.prime p + 2).Prime ∧ (S_oeis_a236464.prime p + 6).Prime}.Infinite ↔
    {q : ℕ | q.Prime ∧ (q + 2).Prime ∧ (q + 6).Prime ∧ q.primeCounting.Prime}.Infinite := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨p, ⟨hp, h₂, h₆⟩, hpm⟩ := h.exists_gt (m+1)
    have hl : p - 1 ≤ S_oeis_a236464.prime p :=
      Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    exact ⟨S_oeis_a236464.prime p, ⟨Nat.prime_nth_prime _, h₂, h₆, (rank hp.pos).symm ▸ hp⟩, by omega⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨q, ⟨hq, h₂, h₆, hc⟩, hm⟩ := h.exists_gt (S_oeis_a236464.prime m)
    refine ⟨q.primeCounting, ⟨hc, ?_, ?_⟩, ?_⟩
    · rwa [unrank hq]
    · rwa [unrank hq]
    · rw [← unrank hq] at hm
      have hs := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
      have : m - 1 < q.primeCounting - 1 := hs.lt_iff_lt.mp hm
      omega

lemma twoFactors {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3)
    (hn : ¬x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a ^ 2 ∧ x = a * b := by
  have hp := Nat.minFac_prime (n := x) (by omega)
  obtain ⟨b, he⟩ := Nat.minFac_dvd x
  have hb : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    rw [this, mul_zero] at he
    omega
  have hb1 : b ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    exact hn (Nat.prime_def_minFac.mpr ⟨hx, he.symm⟩)
  have h₁ : x.minFac ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le <|
      dvd_trans (Nat.minFac_dvd b) ⟨x.minFac, he.trans (mul_comm _ _)⟩
  have h₂ : b < x.minFac ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le x.minFac)
    calc
      x.minFac * b = x := he.symm
      _ < x.minFac ^ 3 := hr
      _ = x.minFac * x.minFac ^ 2 := by ring
  refine ⟨x.minFac, b, hp, ?_, h₁.trans (Nat.minFac_le hb), h₂, he⟩
  by_contra h
  exact (not_le_of_gt h₂) ((Nat.pow_le_pow_left h₁ 2).trans (Nat.minFac_sq_le_self hb h))

lemma mem_mids {x d : ℕ} :
    d ∈ (x.divisors.filter fun a => a ^ 2 ≤ x ∧ x < a ^ 3) ↔
      (d ∣ x ∧ x ≠ 0) ∧ d ^ 2 ≤ x ∧ x < d ^ 3 := by
  simp only [Finset.mem_filter, Nat.mem_divisors]

lemma primemid {x : ℕ} (hp : x.Prime) :
    (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card = 0 := by
  have h := hp.two_le
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨⟨hdv, _⟩, hl, hu⟩ := mem_mids.mp hd
  rcases (Nat.dvd_prime hp).mp hdv with rfl | rfl <;> nlinarith

lemma compmid {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3)
    (hn : ¬x.Prime) : (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card = 1 := by
  obtain ⟨a, b, ha, hb, hab, hba, he⟩ := twoFactors hx hr hn
  apply Finset.card_eq_one.mpr
  refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · apply mem_mids.mpr
    exact ⟨⟨⟨b, he⟩, by omega⟩, by rw [he, pow_two]; exact Nat.mul_le_mul_left _ hab,
      by rw [he, pow_succ']; exact Nat.mul_lt_mul_of_pos_left hba ha.pos⟩
  intro d hd
  obtain ⟨⟨hdv, _⟩, hl, hu⟩ := mem_mids.mp hd
  have hd2 : 2 ≤ d := by
    by_contra! hh
    have h : d ^ 3 ≤ 1 := (Nat.pow_le_pow_left (show d ≤ 1 by omega) 3).trans (by decide)
    omega
  have hdp : d.Prime := by
    by_contra h
    have hfac : x.minFac ≤ d.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le
        (dvd_trans (Nat.minFac_dvd d) hdv)
    have hpow : x.minFac ^ 2 ≤ d :=
      (Nat.pow_le_pow_left hfac 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have hx1 := Nat.minFac_prime (n := x) (by omega)
    have hcontra : x.minFac ^ 3 ≤ x := calc
      _ ≤ x.minFac ^ 4 := Nat.pow_le_pow_right hx1.pos (by decide)
      _ = (x.minFac ^ 2)^2 := by ring
      _ ≤ d ^ 2 := Nat.pow_le_pow_left hpow 2
      _ ≤ x := hl
    omega
  rw [he] at hdv hl
  rcases hdp.dvd_mul.mp hdv with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hdp ha).mp h
  · have hdb := (Nat.prime_dvd_prime_iff_eq hdp hb).mp h
    subst d
    rw [pow_two] at hl
    exact le_antisymm (Nat.le_of_mul_le_mul_right hl hb.pos) hab

lemma count_mid {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3) :
    (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card ≤ 1 ∧
      ((x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card = 0 ↔ x.Prime) := by
  by_cases h : x.Prime
  · simp [primemid h, h]
  · simp [compmid hx hr h, h]

-- For k composite coordinates, 3 - 4k + k² takes the values 3, 0, -1, 0.
-- Thus the first two moments suffice for a lower bound on the count at zero.
lemma weight_identity (k : ℕ) (hk : k ≤ 3) :
    3 + k ^ 2 + (if k = 2 then 1 else 0) = 4 * k + 3 * (if k = 0 then 1 else 0) := by
  interval_cases k <;> decide

lemma total_identity (s : Finset ℕ) (K : ℕ → ℕ) (h : ∀ i ∈ s, K i ≤ 3) :
    3 * s.card + ∑ i ∈ s, K i ^ 2 + (s.filter (fun i => K i = 2)).card =
      4 * (∑ i ∈ s, K i) + 3 * (s.filter (fun i => K i = 0)).card := by
  have he := Finset.sum_congr (rfl : s = s) (fun i hi => weight_identity (K i) (h i hi))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id] at he
  simpa only [mul_comm s.card] using he

lemma joint_bound {P R X U S : ℕ} (hp : 0 < P) (h₁ : 8 * P ^ 3 ≤ X ^ 2 * U)
    (h₂ : 13 * R * U ≤ 8 * P * S) : 13 * (P ^ 2 * R) ≤ X ^ 2 * S := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * P by positivity)
  calc
    8 * P * (13 * (P ^ 2 * R)) = 13 * R * (8 * P ^ 3) := by ring
    _ ≤ 13 * R * (X ^ 2 * U) := Nat.mul_le_mul_left _ h₁
    _ = X ^ 2 * (13 * R * U) := by ring
    _ ≤ X ^ 2 * (8 * P * S) := Nat.mul_le_mul_left _ h₂
    _ = 8 * P * (X ^ 2 * S) := by ring

-- Write A and C for the first and second sums and T for the count at zero.
-- The overlap estimate gives 27 T ≥ 27 S - 20 A. At the chosen thresholds
-- the margin is 27 · 13 - 20 · (35/2) = 1 in units of D/W.
lemma combine_bounds {S A C U T D W : ℕ} (hm : 3 * S + C + U = 4 * A + 3 * T)
    (h₁ : 13 * D ≤ W * S) (h₂ : 2 * W * A ≤ 35 * D)
    (h₃ : 16 * A ≤ 9 * C) : D ≤ 27 * W * T := by
  have h₄ : 27 * S ≤ 20 * A + 27 * T := by omega
  have h₅ := Nat.mul_le_mul_left W h₄
  rw [mul_add, mul_left_comm W 20, mul_left_comm W 27, mul_left_comm W 27] at h₅
  rw [mul_assoc 2] at h₂
  rw [mul_assoc 27]
  omega

-- Chebyshev's bounds twice give growth of π(X)² π(π(X)) / X².
lemma prime_count_bound {n j : ℕ} (hn : 2 ≤ n) (h : n + 1 ≤ 2 ^ (2 * j)) :
    n ≤ 4 * j * n.primeCounting := by
  have hp : 1 ≤ n.primeCounting :=
    (show 1 ≤ Nat.primeCounting 2 by decide).trans (Nat.monotone_primeCounting hn)
  have he : (n : ℝ) + 1 ≤ 2 ^ (2 * j) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) he
  have hnl := Real.log_le_log (show (0 : ℝ) < n by positivity)
    (show (n : ℝ) ≤ n + 1 by linarith)
  rw [Real.log_pow] at hl
  push_cast at hl
  have hψ := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have hu := mul_le_mul_of_nonneg_left (hnl.trans hl) (Nat.cast_nonneg (α := ℝ) n.primeCounting)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ n.primeCounting by exact_mod_cast hp)
    (show 0 ≤ 2 * (j : ℝ) * Real.log 2 by positivity)
  have res : (n : ℝ) ≤ 4 * (j : ℝ) * n.primeCounting := by
    apply le_of_mul_le_mul_right _ hlog
    linarith
  exact_mod_cast res

lemma scale_bound {X : ℕ} (hx : 4 ≤ X) :
    X ^ 3 ≤ (4 * Nat.log 2 X) ^ 4 * (X.primeCounting ^ 2 * X.primeCounting.primeCounting) := by
  let j := Nat.log 2 X
  have hj : 2 ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have htop : X + 2 ≤ 2 ^ (2 * j) := by
    have ht : X < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) X
    calc
      X + 2 ≤ 2 ^ (j + 1) * 2 := by omega
      _ = 2 ^ (j + 1 + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 2 ≤ X.primeCounting :=
    (show 2 ≤ Nat.primeCounting 4 by decide).trans (Nat.monotone_primeCounting hx)
  have hpu : X.primeCounting ≤ X + 1 := Nat.count_le Nat.Prime
  have h₁ := prime_count_bound (n := X) (j := j) (by omega) (by omega)
  have h₂ := prime_count_bound (n := X.primeCounting) (j := j) hp (by omega)
  calc
    X ^ 3 ≤ (4 * j * X.primeCounting) ^ 3 := Nat.pow_le_pow_left h₁ 3
    _ = ((4 * j) ^ 3 * X.primeCounting ^ 2) * X.primeCounting := by ring
    _ ≤ ((4 * j) ^ 3 * X.primeCounting ^ 2) * (4 * j * X.primeCounting.primeCounting) :=
      Nat.mul_le_mul_left _ h₂
    _ = _ := by unfold j; ring

lemma power_growth (m : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (4 * j) ^ 4 * (27 * m) < 2 ^ j := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (show (1 : ℝ) < 2 by norm_num)).const_mul ((4 : ℝ)^4 * (27 * m))
  rw [mul_zero] at ht
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨J, fun j hj => ?_⟩
  have h := hJ j hj
  change (4 : ℝ)^4 * (27 * m) * (j ^ 4 / (2 : ℝ)^j) < 1 at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  have hu : (4 * (j : ℝ))^4 * (27 * m) < 2 ^ j := by linarith
  exact_mod_cast hu

lemma scale_growth (m : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      let X : ℕ := 2 ^ j
      27 * X ^ 2 * m < X.primeCounting ^ 2 * X.primeCounting.primeCounting := by
  obtain ⟨J, hJ⟩ := power_growth m
  refine ⟨max J 2, fun j hj => ?_⟩
  have hj2 : 2 ≤ j := by omega
  have h₁ := hJ j (by omega)
  have hx : 4 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj2
  have h₂ := scale_bound hx
  rw [Nat.log_pow (by decide : 1 < 2)] at h₂
  let X : ℕ := 2 ^ j
  apply Nat.lt_of_mul_lt_mul_left (a := (4 * j) ^ 4)
  calc
    (4 * j) ^ 4 * (27 * X ^ 2 * m) = ((4 * j) ^ 4 * (27 * m)) * X ^ 2 := by ring
    _ < X * X ^ 2 := Nat.mul_lt_mul_of_pos_right h₁ (by unfold X; positivity)
    _ = X ^ 3 := by ring
    _ ≤ _ := h₂

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a236464.main := by
  intro h₁ h₂ h₃ h₄
  apply rank_iff.mpr
  intro hfin
  obtain ⟨J₂, h₂⟩ := h₂
  obtain ⟨J₃, h₃⟩ := h₃
  obtain ⟨J₄, h₄⟩ := h₄
  obtain ⟨J₀, h₀⟩ := scale_growth hfin.toFinset.card
  obtain ⟨j, hj, hU⟩ := h₁ (J₀ + J₂ + J₃ + J₄ + 2)
  let X : ℕ := 2 ^ j
  let U := (Finset.Icc 3 X).filter fun q =>
    q.Prime ∧ q + 2 < (q + 2).minFac ^ 3 ∧ q + 6 < (q + 6).minFac ^ 3
  let S := U.filter fun q => q.primeCounting < q.primeCounting.minFac ^ 3
  let D := fun x : ℕ => (x.divisors.filter fun d => d ^ 2 ≤ x ∧ x < d ^ 3).card
  let K := fun q : ℕ => D q.primeCounting + D (q + 2) + D (q + 6)
  have hx : 4 ≤ X := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ j by omega)
  have hp : 0 < X.primeCounting :=
    lt_of_lt_of_le (show 0 < Nat.primeCounting 4 by decide) (Nat.monotone_primeCounting hx)
  have hs : 13 * (X.primeCounting ^ 2 * X.primeCounting.primeCounting) ≤ X ^ 2 * S.card :=
    joint_bound (X := X) (U := U.card) hp hU (h₂ j (by omega))
  have hK : ∀ q ∈ S, K q ≤ 3 ∧ (K q = 0 ↔
      q.Prime ∧ (q + 2).Prime ∧ (q + 6).Prime ∧ q.primeCounting.Prime) := by
    intro q hq
    obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hi, hprime, htwo, hsix⟩ := Finset.mem_filter.mp hu
    have hq3 := (Finset.mem_Icc.mp hi).1
    have hπ : 2 ≤ q.primeCounting :=
      (show 2 ≤ Nat.primeCounting 3 by decide).trans (Nat.monotone_primeCounting hq3)
    have hd₀ : D q.primeCounting ≤ 1 ∧ (D q.primeCounting = 0 ↔ q.primeCounting.Prime) :=
      count_mid hπ hr
    have hd₂ : D (q + 2) ≤ 1 ∧ (D (q + 2) = 0 ↔ (q + 2).Prime) :=
      count_mid (by omega) htwo
    have hd₆ : D (q + 6) ≤ 1 ∧ (D (q + 6) = 0 ↔ (q + 6).Prime) :=
      count_mid (by omega) hsix
    unfold K
    rw [← hd₀.2, ← hd₂.2, ← hd₆.2]
    exact ⟨by omega, fun he => ⟨hprime, by omega, by omega, by omega⟩, fun h => by omega⟩
  have hm := total_identity S K (fun q hq => (hK q hq).1)
  have hb := combine_bounds hm hs (h₃ j (by omega)) (h₄ j (by omega))
  have hcard : (S.filter fun q => K q = 0).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqS, he⟩ := Finset.mem_filter.mp hq
    exact hfin.mem_toFinset.mpr ((hK q hqS).2.mp he)
  exact (not_le_of_gt (h₀ j (by omega))) (hb.trans (Nat.mul_le_mul_left _ hcard))

end OMA.R_oeis_a236464_R1

