import OMAStatements.S_mo_414497_c2

namespace OMA414
open Finset

lemma arith (k n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (OMA.S_mo_414497_c2.totientWeight k d : ℝ) * ((n / d : ℕ) : ℝ) ^ k
      = (n.totient : ℝ) ^ k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h1 : (n.totient : ℝ) ^ k =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors, (1 - (((p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) / (p : ℝ) ^ k)) := by
    have h := Nat.totient_eq_mul_prod_factors n
    have h' : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h
      push_cast at this
      exact this
    rw [h', mul_pow, ← prod_pow]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [sub_div, div_self (pow_ne_zero _ hp0), ← div_pow]
    rw [sub_div, div_self hp0]
    simp
  set f := ArithmeticFunction.prodPrimeFactors
    (fun p : ℕ => ((p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) / (p : ℝ) ^ k) with hf
  have h2 : f.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have h3 : ∏ p ∈ n.primeFactors, (1 - (((p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) / (p : ℝ) ^ k))
      = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∏ p ∈ d.primeFactors, (((p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) / (p : ℝ) ^ k) := by
    have hrad : (∏ p ∈ n.primeFactors, p) ≠ 0 :=
      prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hs : Squarefree (∏ p ∈ n.primeFactors, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).2 hpq)
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
    have hpf : (∏ p ∈ n.primeFactors, p).primeFactors = n.primeFactors :=
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
    have h5 := h2.prodPrimeFactors_one_sub_of_squarefree f hs
    rw [hpf] at h5
    have hrn := Nat.prod_primeFactors_dvd n
    calc _ = ∏ p ∈ n.primeFactors, (1 - f p) := by
          refine prod_congr rfl fun p hp => ?_
          have hp' := Nat.prime_of_mem_primeFactors hp
          rw [hf, ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero, hp'.primeFactors, prod_singleton]
      _ = _ := h5
      _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * f d := by
          refine sum_subset (Nat.divisors_subset_of_dvd hn hrn) fun d hd hd' => ?_
          have : ¬ Squarefree d := fun hsq => hd' (Nat.mem_divisors.2 ⟨?_, hrad⟩)
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]; simp
          · rw [← Nat.prod_primeFactors_of_squarefree hsq]
            exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn)
      _ = _ := by
          refine sum_congr rfl fun d hd => ?_
          rw [hf, ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne']
  rw [h1, h3, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  unfold OMA.S_mo_414497_c2.totientWeight
  by_cases hsq : Squarefree d
  · have h4 : ∏ p ∈ d.primeFactors, (p : ℝ) ^ k = (d : ℝ) ^ k := by
      rw [prod_pow]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [Finset.prod_div_distrib, h4, Nat.cast_div hdn hd0, div_pow]
    push_cast
    ring
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

lemma wbound (k a : ℕ) (ha : a ≠ 0) :
    |(OMA.S_mo_414497_c2.totientWeight k a : ℝ)| ≤ (a : ℝ) ^ k := by
  unfold OMA.S_mo_414497_c2.totientWeight
  push_cast
  rw [abs_mul, abs_prod]
  have h1 : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ∏ p ∈ a.primeFactors, |(p : ℝ) ^ k - ((p : ℝ) - 1) ^ k| ≤ (a : ℝ) ^ k := by
    calc _ ≤ ∏ p ∈ a.primeFactors, (p : ℝ) ^ k := by
          refine prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
          have h3 : ((p : ℝ) - 1) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
          have h4 : 0 ≤ ((p : ℝ) - 1) ^ k := pow_nonneg (by linarith) k
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ = ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) ^ k := by rw [prod_pow]; push_cast; rfl
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ k
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.prod_primeFactors_dvd a)
  calc _ ≤ 1 * (a : ℝ) ^ k := mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma dsum (k : ℕ) (y : ℝ) (h0 : 0 < y) (h1 : y < 1) :
    Summable (fun c : ℕ+ × ℕ+ => (OMA.S_mo_414497_c2.totientWeight k c.1 : ℝ) *
      (((c.2 : ℕ) : ℝ) ^ k * y ^ ((c.1 : ℕ) * (c.2 : ℕ)))) := by
  set s := √y with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  have hss : s * s = y := Real.mul_self_sqrt h0.le
  have hn : ‖s‖ < 1 := by rw [Real.norm_of_nonneg hs0.le]; exact hs1
  have hS := summable_pow_mul_geometric_of_norm_lt_one k hn
  have hC : ∀ n : ℕ, (n : ℝ) ^ k * s ^ n ≤ ∑' n : ℕ, (n : ℝ) ^ k * s ^ n := fun n =>
    hS.le_tsum n fun j _ => by positivity
  have hT := (summable_prod_mul_pow 0 hn).mul_left (∑' n : ℕ, (n : ℝ) ^ k * s ^ n)
  refine Summable.of_norm_bounded hT fun c => ?_
  obtain ⟨a, m⟩ := c
  have hw := wbound k a a.ne_zero
  have hc := hC (a * m)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := ((m : ℕ) : ℝ) ^ k * _) (by positivity)]
  calc _ ≤ ((a : ℕ) : ℝ) ^ k * (((m : ℕ) : ℝ) ^ k * y ^ ((a : ℕ) * (m : ℕ))) := by gcongr
    _ = (((a * m : ℕ) : ℝ) ^ k * s ^ ((a : ℕ) * (m : ℕ))) * s ^ ((a : ℕ) * (m : ℕ)) := by
        rw [← hss, mul_pow]; push_cast; ring
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ k * s ^ n) * s ^ ((a : ℕ) * (m : ℕ)) := by gcongr
    _ = _ := by simp

lemma key (k : ℕ) (y : ℝ) (h0 : 0 < y) (h1 : y < 1) :
    Summable (fun a : ℕ => (OMA.S_mo_414497_c2.totientWeight k (a + 1) : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k * y ^ ((a + 1) * (m + 1)))) ∧
      (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k * y ^ (n + 1)) =
        ∑' a : ℕ, (OMA.S_mo_414497_c2.totientWeight k (a + 1) : ℝ) *
          ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k * y ^ ((a + 1) * (m + 1))) := by
  have hD := dsum k y h0 h1
  have hin : ∀ a : ℕ, ∑' m : ℕ+, (OMA.S_mo_414497_c2.totientWeight k a : ℝ) *
      (((m : ℕ) : ℝ) ^ k * y ^ (a * (m : ℕ))) = (OMA.S_mo_414497_c2.totientWeight k a : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k * y ^ (a * (m + 1))) := fun a => by
    rw [tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun m : ℕ => ((m : ℝ) ^ k * y ^ (a * m)))]
  constructor
  · have := hD.prod
    simp only [hin] at this
    exact (summable_pnat_iff_summable_succ (f := fun a : ℕ =>
      (OMA.S_mo_414497_c2.totientWeight k a : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k * y ^ (a * (m + 1))))).1 this
  · have e1 := hD.tsum_prod
    simp only [hin] at e1
    rw [tsum_pnat_eq_tsum_succ (f := fun a : ℕ =>
      (OMA.S_mo_414497_c2.totientWeight k a : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k * y ^ (a * (m + 1))))] at e1
    rw [← e1, ← sigmaAntidiagonalEquivProd.tsum_eq,
      Summable.tsum_sigma (by exact sigmaAntidiagonalEquivProd.summable_iff.2 hD),
      ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n.totient : ℝ) ^ k * y ^ n)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, ← arith k n n.ne_zero]
    simp only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, PNat.mk_coe, Equiv.coe_fn_mk]
    rw [(n : ℕ).divisorsAntidiagonal.sum_coe_sort (fun x : ℕ × ℕ =>
      (OMA.S_mo_414497_c2.totientWeight k x.1 : ℝ) * ((x.2 : ℝ) ^ k * y ^ (x.1 * x.2))),
      Nat.sum_divisorsAntidiagonal (fun a b : ℕ =>
      (OMA.S_mo_414497_c2.totientWeight k a : ℝ) * ((b : ℝ) ^ k * y ^ (a * b))), sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), mul_assoc]

lemma s1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) (q / (1 - q) ^ 2) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rwa [Real.norm_of_nonneg h0.le] : ‖q‖ < 1)).mul_left q
  have e : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) =
      fun m : ℕ => q * (((m + 1).choose 1 : ℕ) * q ^ m) := by
    funext m; rw [Nat.choose_one_right]; ring
  rw [e, show q / (1 - q) ^ 2 = q * (1 / (1 - q) ^ (1 + 1)) by ring]
  exact h

lemma s2 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * q ^ (m + 1)) (q * (1 + q) / (1 - q) ^ 3) := by
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2
    (by rwa [Real.norm_of_nonneg h0.le] : ‖q‖ < 1)).mul_left (2 * q)).sub (s1 q h0 h1)
  have e : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * q ^ (m + 1)) =
      fun m : ℕ => 2 * q * (((m + 2).choose 2 : ℕ) * q ^ m) - ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) := by
    funext m; rw [Nat.cast_choose_two]; push_cast; ring
  have hq : 1 - q ≠ 0 := by linarith
  rw [e, show q * (1 + q) / (1 - q) ^ 3 = 2 * q * (1 / (1 - q) ^ (2 + 1)) - q / (1 - q) ^ 2 by
    field_simp; ring]
  exact h

lemma w1 (a : ℕ) : OMA.S_mo_414497_c2.totientWeight 1 a = ArithmeticFunction.moebius a := by
  simp [OMA.S_mo_414497_c2.totientWeight]

lemma dv (x : ℝ) (c : ℝ) (n : ℕ) : c / x ^ n = c * (x⁻¹) ^ n := by rw [inv_pow, div_eq_mul_inv]

lemma q1 (z : ℝ) (hp : 1 < z) : z⁻¹ / (1 - z⁻¹) ^ 2 = z / (z - 1) ^ 2 := by
  have h1 : z ≠ 0 := by linarith
  have h2 : z - 1 ≠ 0 := by linarith
  rw [show 1 - z⁻¹ = (z - 1) / z by field_simp]
  field_simp

lemma q2 (z : ℝ) (hp : 1 < z) :
    z⁻¹ * (1 + z⁻¹) / (1 - z⁻¹) ^ 3 = z * (z + 1) / (z - 1) ^ 3 := by
  have h1 : z ≠ 0 := by linarith
  have h2 : z - 1 ≠ 0 := by linarith
  rw [show 1 - z⁻¹ = (z - 1) / z by field_simp, show 1 + z⁻¹ = (z + 1) / z by field_simp]
  field_simp

lemma hy (x : ℝ) (hx : 1 < x) : 0 < x⁻¹ ∧ x⁻¹ < 1 :=
  ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hx⟩

lemma hyp (x : ℝ) (hx : 1 < x) (a : ℕ) :
    1 < x ^ (a + 1) ∧ 0 < (x ^ (a + 1))⁻¹ ∧ (x ^ (a + 1))⁻¹ < 1 := by
  have hp : 1 < x ^ (a + 1) := one_lt_pow₀ hx (by omega)
  exact ⟨hp, hy _ hp⟩

lemma hb (y : ℝ) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k * y ^ (n + 1)) := by
  have hn : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ k * y ^ n) 1).2
    (summable_pow_mul_geometric_of_norm_lt_one k hn)

lemma hle (y : ℝ) (h0 : 0 < y) (k n : ℕ) : ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k * y ^ (n + 1) ≤
    (((n + 1 : ℕ) : ℝ)) ^ k * y ^ (n + 1) := by
  have : ((Nat.totient (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_le _
  gcongr

lemma ha (y : ℝ) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) :
    Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k * y ^ (n + 1)) :=
  Summable.of_nonneg_of_le (fun n => by positivity) (hle y h0 k) (hb y h0 h1 k)

lemma hlt (y : ℝ) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) (hk : 1 ≤ k) :
    (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k * y ^ (n + 1)) <
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k * y ^ (n + 1) := by
  refine Summable.tsum_lt_tsum (i := 1) (hle y h0 k) ?_ (ha y h0 h1 k) (hb y h0 h1 k)
  have h2 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have h3 : 0 < y ^ 2 := by positivity
  have h4 : Nat.totient (1 + 1) = 1 := by decide
  rw [h4]
  push_cast
  rw [one_pow]
  norm_num only at *
  exact mul_lt_mul_of_pos_right h2 h3

end OMA414

theorem OMA.solution : type_of% @OMA.S_mo_414497_c2.main := by
  refine ⟨fun x k hx hk => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, h1⟩ := OMA414.hy x hx
    have hK := OMA414.key k x⁻¹ h0 h1
    simp only [OMA414.dv]
    exact ⟨OMA414.ha _ h0 h1 k, OMA414.hb _ h0 h1 k, hK.1, hK.2, OMA414.hlt _ h0 h1 k hk⟩
  · obtain ⟨h0, h1⟩ := OMA414.hy x hx
    have hK := (OMA414.key 1 x⁻¹ h0 h1).2
    simp only [pow_one, OMA414.w1] at hK
    rw [tsum_congr fun n : ℕ => OMA414.dv x ((n + 1).totient : ℝ) (n + 1), hK]
    refine tsum_congr fun a => ?_
    obtain ⟨hp, hp0, hp1⟩ := OMA414.hyp x hx a
    simp only [pow_mul, inv_pow x (a + 1)]
    rw [(OMA414.s1 _ hp0 hp1).tsum_eq, OMA414.q1 _ hp]
  · obtain ⟨h0, h1⟩ := OMA414.hy x hx
    have hK := (OMA414.key 2 x⁻¹ h0 h1).2
    rw [tsum_congr fun n : ℕ => OMA414.dv x (((n + 1).totient : ℝ) ^ 2) (n + 1), hK]
    refine tsum_congr fun a => ?_
    obtain ⟨hp, hp0, hp1⟩ := OMA414.hyp x hx a
    simp only [pow_mul, inv_pow x (a + 1)]
    rw [(OMA414.s2 _ hp0 hp1).tsum_eq, OMA414.q2 _ hp]
