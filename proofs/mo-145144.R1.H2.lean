import OMAReductions.R_mo_145144_R1
import Mathlib

-- Problem: Determine whether if $n$ is a primitive pseudoperfect (semiperfect) number, then $\sigma(n)<2^{\sigma_0(n)}$
-- Upstream: formal-conjectures statements/mo-145144.lean:0 (declaration OMA.S_mo_145144.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea. (1) If n = m k and k > 1, then the imported lemma on non-multiples of k gives
-- k (sigma(m) + 1) <= sigma(n).
-- (2) Order the primes of n so that a_j / E_j decreases, where E_j is the mean exponent in 1 + p + ... + p^a_j, and put
-- U_i = sigma of the product of the first i prime powers, D_i = prod_{j<i} (a_j + 1). The extremal chain has the real
-- number 2^(D_j) in place of the j-th prime and partial products 2^(D_i) - 1. If sigma(n) >= 2^(D_r), take the last i
-- with U_i <= 2^(D_i) - 1. Jensen (log sigma is convex in log p) and Abel summation bound the remaining abundancy
-- factor strictly below 1 + 1 / (2^(D_i) - 1) <= 1 + 1 / U_i, which contradicts (1) for the cut at i.
noncomputable section
open Finset ArithmeticFunction
namespace OMA145

/-- geometric sum -/
abbrev s (a : ℕ) (y : ℝ) : ℝ := ∑ t ∈ range (a + 1), y ^ t
/-- mean exponent -/
def E (a : ℕ) (y : ℝ) : ℝ := (∑ t ∈ range (a + 1), t * y ^ t) / s a y

lemma s_pos (a : ℕ) {y : ℝ} (hy : 0 < y) : 0 < s a y :=
  geom_sum_pos hy.le (Nat.succ_ne_zero a)

lemma E_pos (a : ℕ) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) : 0 < E a y :=
  div_pos (sum_pos' (fun t _ => by positivity) ⟨1, mem_range.mpr (by omega), by simpa⟩) (s_pos a hy)

/-- convexity of `log s` in `log y` -/
lemma convex_ineq (a : ℕ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Real.log (s a y) - Real.log (s a z) ≤ E a y * (Real.log y - Real.log z) := by
  have hsp := s_pos a hy
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (a + 1))
    (w := fun t => y ^ t / s a y) (p := fun t => (z / y) ^ t)
    (fun t _ => (div_pos (pow_pos hy t) hsp).le)
    (by rw [← sum_div]; exact div_self hsp.ne')
    (fun t _ => pow_pos (div_pos hz hy) t)
  have e1 : ∑ t ∈ range (a + 1), y ^ t / s a y * (z / y) ^ t = s a z / s a y := by
    rw [sum_div (f := (z ^ ·))]
    exact sum_congr rfl fun t _ => by rw [div_pow]; field_simp
  have e2 : ∑ t ∈ range (a + 1), y ^ t / s a y * Real.log ((z / y) ^ t) =
      E a y * (Real.log z - Real.log y) := by
    rw [E, sum_div, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [Real.log_pow, Real.log_div hz.ne' hy.ne']
    ring
  simp only [smul_eq_mul, e1, e2, Real.log_div (s_pos a hz).ne' hsp.ne'] at hJ
  linarith

lemma abel (c z : ℕ → ℝ) (i k : ℕ) (hk : i < k) : (∀ j, i ≤ j → j + 1 < k → c (j + 1) ≤ c j) →
    (∀ l, i < l → l ≤ k → 0 ≤ ∑ j ∈ Ico i l, z j) →
    c (k - 1) * ∑ j ∈ Ico i k, z j ≤ ∑ j ∈ Ico i k, c j * z j := by
  induction k, (show i + 1 ≤ k by omega) using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hc hp
    have h2 := hc (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at h2
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), add_tsub_cancel_right]
    nlinarith [ih (by omega) (fun j hj _ => hc j hj (by omega)) fun l hl _ => hp l hl (by omega),
      mul_le_mul_of_nonneg_right h2 (hp k (by omega) (by omega))]

end OMA145
open OMA145

theorem OMA.solution : OMA.R_mo_145144_R1.H2 := by
  intro n hn _ _ _
  by_contra! hcon
  have hn0 := hn.1.1.ne'
  set f := n.factorization
  set r := n.primeFactors.card with hr
  let g := fun p : ℕ => f p / E (f p) p
  let P := n.primeFactors.orderEmbOfFin hr.symm
  let e := Tuple.sort fun i => -g (P i)
  let q : ℕ → ℕ := fun j => if h : j < r then P (e ⟨j, h⟩) else 2
  let a := fun j => f (q j)
  have hq : ∀ j (h : j < r), q j = P (e ⟨j, h⟩) := fun j h => dif_pos h
  have hmem : ∀ j < r, q j ∈ n.primeFactors := fun j h => hq j h ▸ orderEmbOfFin_mem _ _ _
  have hprime : ∀ j, (q j).Prime := fun j => by
    by_cases h : j < r
    · exact Nat.prime_of_mem_primeFactors (hmem j h)
    · simp [q, h, Nat.prime_two]
  have hinj : Set.InjOn q (range r) := fun i hi j hj h => by
    rw [coe_range] at hi hj
    rw [hq i hi, hq j hj] at h
    exact congrArg Fin.val (e.injective (P.injective h))
  have himg : (range r).image q = n.primeFactors := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun j hj => hmem j (mem_range.mp hj))
    (by rw [card_image_of_injOn hinj, card_range])
  have hy : ∀ j, (0 : ℝ) < q j := fun j => mod_cast (hprime j).pos
  have ha : ∀ j < r, 1 ≤ a j := fun j h =>
    (hprime j).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hmem j h))
  set D : ℕ → ℕ := fun i => ∏ j ∈ range i, (a j + 1)
  set U : ℕ → ℝ := fun i => ∏ j ∈ range i, s (a j) (q j) with hU
  have hDs : ∀ i, D (i + 1) = D i * (a i + 1) := fun i => prod_range_succ _ _
  have hUpos : ∀ i, 0 < U i := fun i => prod_pos fun j _ => s_pos _ (hy j)
  have hUσ : ∀ i ≤ r, U i = sigma 1 (∏ j ∈ range i, q j ^ a j) := fun i hi => by
    rw [isMultiplicative_sigma.map_prod, Nat.cast_prod]
    · exact prod_congr rfl fun j _ => by simp [sigma_one_apply_prime_pow (hprime j), s]
    · intro x hx y hy hxy
      have := coe_subset.mpr (range_subset_range.mpr hi)
      exact Nat.coprime_pow_primes _ _ (hprime x) (hprime y) fun h => hxy (hinj (this hx) (this hy) h)
  have hnprod : ∏ j ∈ range r, q j ^ a j = n := by
    rw [← prod_image (f := fun p => p ^ f p) hinj, himg]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hcard : n.divisors.card = D r := by
    rw [Nat.card_divisors hn0, ← himg, prod_image hinj]
  have hW : ∀ i, (0 : ℝ) < 2 ^ D i - 1 := fun i =>
    sub_pos.mpr (one_lt_pow₀ one_lt_two (prod_ne_zero_iff.mpr fun j _ => Nat.succ_ne_zero _))
  -- last index below the extremal chain
  classical
  set i := Nat.findGreatest (fun i => U i ≤ 2 ^ D i - 1) r
  have hiU : U i ≤ 2 ^ D i - 1 :=
    Nat.findGreatest_spec (P := fun i => U i ≤ 2 ^ D i - 1) r.zero_le (by norm_num [U, D])
  have hi' : ∀ k, i < k → k ≤ r → (2 : ℝ) ^ D k - 1 < U k :=
    fun k h1 h2 => not_le.mp (Nat.findGreatest_is_greatest h1 h2)
  have hir : i < r := (Nat.findGreatest_le r).lt_of_ne fun (h : i = r) => by
    have : (2 : ℝ) ^ D r ≤ U r := by
      rw [hUσ r le_rfl, hnprod, ← hcard]; exact_mod_cast hcon
    rw [h] at hiU
    linarith
  set L : ℕ → ℝ := fun j => Real.log (s (a j) (q j)) with hL
  set L' : ℕ → ℝ := fun j => Real.log (s (a j) ((2 : ℝ) ^ D j))
  have sumL : ∀ k, i ≤ k → ∑ j ∈ Ico i k, L j = Real.log (U k) - Real.log (U i) := fun k hk => by
    simp only [hU, hL, sum_Ico_eq_sub _ hk, Real.log_prod fun j _ => (s_pos (a j) (hy j)).ne']
  have sumL' : ∀ k, i ≤ k → ∑ j ∈ Ico i k, L' j =
      Real.log (2 ^ D k - 1) - Real.log (2 ^ D i - 1) := fun k hk => by
    rw [← sum_Ico_sub (fun j => Real.log (2 ^ D j - 1)) hk]
    refine sum_congr rfl fun j _ => eq_sub_of_add_eq ?_
    rw [← Real.log_mul (s_pos (a j) (pow_pos two_pos (D j))).ne' (hW j).ne']
    exact congrArg Real.log (by rw [s, geom_sum_mul, ← pow_mul, hDs])
  have sumD : ∀ k, i ≤ k → ∑ j ∈ Ico i k, a j * Real.log ((2 : ℝ) ^ D j) =
      (D k - D i) * Real.log 2 := fun k hk => by
    rw [sub_mul, ← sum_Ico_sub (fun j => D j * Real.log 2) hk]
    refine sum_congr rfl fun j _ => ?_
    simp only [hDs, Real.log_pow]
    push_cast
    ring
  -- Abel summation
  set c : ℕ → ℝ := fun j => g (q j) - 1 with hc
  have hZ : ∀ l, i < l → l ≤ r → 0 ≤ ∑ j ∈ Ico i l, (L j - L' j) := fun l hl hlr => by
    rw [sum_sub_distrib, sumL l hl.le, sumL' l hl.le]
    linarith [Real.log_le_log (hW l) (hi' l hl hlr).le, Real.log_le_log (hUpos i) hiU]
  have habel := abel c (fun j => L j - L' j) i r hir (fun j _ hj => by
    have := Tuple.monotone_sort (fun i => -g (P i))
      (show (⟨j, by omega⟩ : Fin r) ≤ ⟨j + 1, hj⟩ from Nat.le_succ j)
    simp only [hc, hq j (by omega), hq _ hj]
    exact sub_le_sub_right (neg_le_neg_iff.mp this) 1) hZ
  have hnn : 0 ≤ ∑ j ∈ Ico i r, c j * (L j - L' j) :=
    (mul_nonneg (sub_nonneg.mpr ((one_le_div (E_pos _ (ha _ (by omega)) (hy (r - 1)))).mpr (by
      rw [E, div_le_iff₀ (s_pos _ (hy _)), mul_sum]
      exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)) (pow_pos (hy _) t).le)))
      (hZ r hir le_rfl)).trans habel
  have hterm : ∀ j ∈ Ico i r, L j - a j * Real.log (q j) ≤
      L' j - a j * Real.log ((2 : ℝ) ^ D j) - c j * (L j - L' j) := fun j hj => by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀' (E_pos (a j) (ha j (mem_Ico.mp hj).2) (hy j))).mpr
      (convex_ineq (a j) (hy j) (pow_pos two_pos (D j)))) (Nat.cast_nonneg (α := ℝ) (a j))
    simp only [hc, g]
    linear_combination h
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sumL r hir.le, sumL' r hir.le,
    sumD r hir.le] at hsum
  -- the constraint at `i`
  have hlog : Real.log (U i + 1) + ∑ j ∈ Ico i r, a j * Real.log (q j) ≤ Real.log (U r) := by
    set k := ∏ j ∈ Ico i r, q j ^ a j with hk
    have hk1 : 1 < k := (Nat.one_lt_pow (Nat.ne_of_gt (ha i hir)) (hprime i).one_lt).trans_le
      (single_le_prod' (fun j _ => Nat.one_le_pow _ _ (hprime j).pos) (left_mem_Ico.mpr hir))
    have hmk := (prod_range_mul_prod_Ico _ hir.le).trans hnprod
    have h := OMA.Semiperfect.le_sum_nonmultiples hn hk1 (Dvd.intro_left _ hmk)
    have hσ : k * (sigma 1 (∏ j ∈ range i, q j ^ a j) + 1) ≤ sigma 1 n := by
      set m := ∏ j ∈ range i, q j ^ a j
      have h1 : ∑ d ∈ m.divisors.image (k * ·), d ≤ ∑ d ∈ n.divisors with k ∣ d, d :=
        sum_le_sum_of_subset <| image_subset_iff.mpr fun d hd => mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hmk ▸ mul_comm k m ▸ mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd), hn0⟩,
            dvd_mul_right _ _⟩
      rw [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h, ← mul_sum] at h1
      rw [sigma_one_apply, sigma_one_apply, ← sum_filter_add_sum_filter_not n.divisors (k ∣ ·), mul_add, mul_one]
      exact add_le_add h1 (h.trans (sum_le_sum_of_subset
        (filter_subset_filter _ Nat.properDivisors_subset_divisors)))
    have : Real.log k = ∑ j ∈ Ico i r, a j * Real.log (q j) := by
      rw [hk, Nat.cast_prod, Real.log_prod fun j _ => by have := (hprime j).pos; positivity]
      simp
    rw [← this, ← Real.log_mul (by have := hUpos i; positivity) (by positivity), hUσ i hir.le,
      hUσ r le_rfl, hnprod]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (mul_comm _ _).trans_le hσ)
  have hfin1 : Real.log (2 ^ D r - 1) < D r * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (hW r) (sub_one_lt _)
  have hfin2 : D i * Real.log 2 + Real.log (U i) ≤ Real.log (U i + 1) + Real.log (2 ^ D i - 1) := by
    have := hUpos i
    rw [← Real.log_pow, ← Real.log_mul (by positivity) this.ne',
      ← Real.log_mul (by positivity) (hW i).ne']
    exact Real.log_le_log (by positivity) (by linarith)
  linarith

end
