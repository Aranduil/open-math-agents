import OMAReductions.R_mo_145144_R1



-- Problem: Determine whether if $n$ is a primitive pseudoperfect (semiperfect) number, then $\sigma(n)<2^{\sigma_0(n)}$
-- Upstream: formal-conjectures statements/mo-145144.lean:0 (declaration OMA.S_mo_145144.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea. (1) If n = m k and k > 1, primitivity forces the divisors of n not divisible by k to sum to at least k
-- (chain lemma le_sum_nonmultiples), so k (sigma(m) + 1) <= sigma(n).
-- (2) Order the primes of n so that a_j / E_j decreases, where E_j is the mean exponent in 1 + p + ... + p^a_j, and put
-- U_i = sigma of the product of the first i prime powers, D_i = prod_{j<i} (a_j + 1). The extremal chain has the real
-- number 2^(D_j) in place of the j-th prime and partial products W_i = 2^(D_i) - 1. If sigma(n) >= 2^(D_r), take the
-- last i with U_i <= W_i. Jensen (log sigma is convex in log p) and Abel summation bound the remaining abundancy
-- factor strictly below 1 + 1 / (2^(D_i) - 1) <= 1 + 1 / U_i, which contradicts (1) for the cut at i.
namespace OMA145
open Finset ArithmeticFunction OMA.S_mo_145144

/-- key inequality: `k (σ(m) + 1) ≤ σ(m k)` when `m k` is primitive pseudoperfect -/
lemma split (m k : ℕ) (hk : 1 < k) (hn : PrimitivePseudoperfect (m * k)) :
    k * (sigma 1 m + 1) ≤ sigma 1 (m * k) := by
  rw [sigma_one_apply, sigma_one_apply, mul_add_one, mul_sum,
    ← sum_image (f := fun x => x) (g := (k * ·)) fun a _ b _ => Nat.eq_of_mul_eq_mul_left (by omega),
    ← sum_filter_add_sum_filter_not (m * k).divisors (k ∣ ·)]
  refine add_le_add (sum_le_sum_of_subset (image_subset_iff.mpr fun d hd => ?_))
    ((OMA.Semiperfect.le_sum_nonmultiples hn hk (dvd_mul_left k m)).trans
      (sum_le_sum_of_subset (filter_subset_filter _ Nat.properDivisors_subset_divisors)))
  rw [mem_filter, Nat.mem_divisors]
  exact ⟨⟨mul_comm d k ▸ mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k, hn.1.1.ne'⟩,
    dvd_mul_right _ _⟩

/-- geometric sum -/
noncomputable def s (a : ℕ) (y : ℝ) : ℝ := ∑ t ∈ range (a + 1), y ^ t
/-- mean exponent -/
noncomputable def E (a : ℕ) (y : ℝ) : ℝ := (∑ t ∈ range (a + 1), (t : ℝ) * y ^ t) / s a y

lemma s_pos (a : ℕ) {y : ℝ} (hy : 0 < y) : 0 < s a y :=
  sum_pos (fun t _ => pow_pos hy t) ⟨0, by simp⟩

lemma E_pos (a : ℕ) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) : 0 < E a y :=
  div_pos (sum_pos' (fun t _ => by positivity) ⟨1, mem_range.mpr (by omega), by simpa⟩) (s_pos a hy)

lemma E_le (a : ℕ) {y : ℝ} (hy : 0 < y) : E a y ≤ a := by
  rw [E, div_le_iff₀ (s_pos a hy), s, mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
    (mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)) (by positivity)

/-- convexity of `log s` in `log y` -/
lemma convex_ineq (a : ℕ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Real.log (s a y) - Real.log (s a z) ≤ E a y * (Real.log y - Real.log z) := by
  have hsp := s_pos a hy
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (a + 1))
    (w := fun t => y ^ t / s a y) (p := fun t => (z / y) ^ t)
    (fun t _ => by positivity)
    (by rw [← sum_div]; exact div_self hsp.ne')
    (fun t _ => Set.mem_Ioi.mpr (by positivity))
  have e1 : ∑ t ∈ range (a + 1), y ^ t / s a y * (z / y) ^ t = s a z / s a y := by
    conv_rhs => rw [s, sum_div]
    exact sum_congr rfl fun t _ => by rw [div_pow]; field_simp
  have e2 : ∑ t ∈ range (a + 1), y ^ t / s a y * Real.log ((z / y) ^ t) =
      E a y * (Real.log z - Real.log y) := by
    rw [E, sum_div, sum_mul]
    exact sum_congr rfl fun t _ => by rw [Real.log_pow, Real.log_div hz.ne' hy.ne']; ring
  simp only [smul_eq_mul, e1, e2, Real.log_div (s_pos a hz).ne' hsp.ne'] at hJ
  linarith

lemma abel (c z : ℕ → ℝ) (i k : ℕ) (hk : i < k) (hc : ∀ j, j + 1 < k → c (j + 1) ≤ c j)
    (hp : ∀ l, i < l → l ≤ k → 0 ≤ ∑ j ∈ Ico i l, z j) :
    c (k - 1) * ∑ j ∈ Ico i k, z j ≤ ∑ j ∈ Ico i k, c j * z j := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := mul_le_mul_of_nonneg_right (hc (k - 1) (by omega)) (hp k hk (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    linarith [ih (fun j hj => hc j (by omega)) fun l hl hl' => hp l hl (by omega)]

/-- the analytic comparison -/
lemma main_real (r : ℕ) (y : ℕ → ℝ) (a : ℕ → ℕ) (hy : ∀ j, 0 < y j) (ha : ∀ j < r, 1 ≤ a j)
    (hc : ∀ j, j + 1 < r → (a (j + 1) : ℝ) / E (a (j + 1)) (y (j + 1)) ≤ a j / E (a j) (y j))
    (H : ∀ i, i < r → (∏ j ∈ range i, s (a j) (y j) + 1) * ∏ j ∈ Ico i r, y j ^ a j ≤
      ∏ j ∈ range r, s (a j) (y j)) :
    ∏ j ∈ range r, s (a j) (y j) < 2 ^ (∏ j ∈ range r, (a j + 1)) := by
  classical
  by_contra! hcon
  set D : ℕ → ℕ := fun i => ∏ j ∈ range i, (a j + 1) with hD
  have hDs i : D (i + 1) = D i * (a i + 1) := prod_range_succ _ _
  set U : ℕ → ℝ := fun i => ∏ j ∈ range i, s (a j) (y j) with hU
  set W : ℕ → ℝ := fun i => ∏ j ∈ range i, s (a j) (2 ^ D j) with hW'
  have hW i : W i = 2 ^ D i - 1 := by
    induction i with
    | zero => norm_num [hW', hD]
    | succ i ih =>
      rw [hDs, pow_mul, ← geom_sum_mul, ← ih, mul_comm]
      exact prod_range_succ _ _
  have hUpos i : 0 < U i := prod_pos fun j _ => s_pos _ (hy j)
  have hWpos i : 0 < W i := prod_pos fun j _ => s_pos _ (by positivity)
  -- last index below the extremal chain
  obtain ⟨i, hir, hi, hi'⟩ : ∃ i, i < r ∧ U i ≤ W i ∧ ∀ k, i < k → k ≤ r → W k < U k := by
    have h := Nat.findGreatest_spec (P := fun i => U i ≤ W i) (Nat.zero_le r) le_rfl
    refine ⟨_, (Nat.findGreatest_le r).lt_of_ne fun e => ?_, h,
      fun k hk hkr => not_le.mp (Nat.findGreatest_is_greatest hk hkr)⟩
    simp only [e] at h
    linarith [hW r]
  set z : ℕ → ℝ := fun j => Real.log (s (a j) (y j)) - Real.log (s (a j) (2 ^ D j)) with hz
  have sumz k (hk : i ≤ k) : ∑ j ∈ Ico i k, z j =
      Real.log (U k) - Real.log (W k) - (Real.log (U i) - Real.log (W i)) := by
    have e k : ∑ j ∈ range k, z j = Real.log (U k) - Real.log (W k) := by
      rw [sum_sub_distrib, ← Real.log_prod fun j _ => (s_pos _ (hy j)).ne',
        ← Real.log_prod fun j _ => (s_pos _ (by positivity)).ne']
    rw [sum_Ico_eq_sub _ hk, e, e]
  have hZ k (hk : i < k) (hkr : k ≤ r) : 0 ≤ ∑ j ∈ Ico i k, z j := by
    rw [sumz k hk.le]
    linarith [Real.log_le_log (hWpos k) (hi' k hk hkr).le, Real.log_le_log (hUpos i) hi]
  -- Abel summation
  have hcnn : 1 ≤ (a (r - 1) : ℝ) / E (a (r - 1)) (y (r - 1)) :=
    (one_le_div (E_pos _ (ha _ (by omega)) (hy _))).mpr (E_le _ (hy _))
  have hnn := (mul_nonneg (sub_nonneg.mpr hcnn) (hZ r hir le_rfl)).trans
    (abel (fun j => (a j : ℝ) / E (a j) (y j) - 1) z i r hir
      (fun j hj => sub_le_sub_right (hc j hj) _) hZ)
  have hsum : ∑ j ∈ Ico i r, ((a j : ℝ) / E (a j) (y j) - 1) * z j ≤ ∑ j ∈ Ico i r,
      (a j * Real.log (y j) - (D (j + 1) * Real.log 2 - D j * Real.log 2) - z j) := by
    refine sum_le_sum fun j hj => ?_
    have h : z j ≤ E (a j) (y j) * (Real.log (y j) - D j * Real.log 2) := by
      rw [← Real.log_pow]
      exact convex_ineq _ (hy j) (by positivity)
    rw [sub_mul, one_mul, div_mul_eq_mul_div, hDs]
    refine sub_le_sub_right ((div_le_iff₀ (E_pos _ (ha j (mem_Ico.mp hj).2) (hy j))).mpr ?_) _
    push_cast
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (a j))]
  rw [sum_sub_distrib, sum_sub_distrib, sum_Ico_sub (fun j => (D j : ℝ) * Real.log 2) hir.le,
    sumz r hir.le] at hsum
  -- the constraint at `i`
  have hyprod : 0 < ∏ j ∈ Ico i r, y j ^ a j := prod_pos fun j _ => pow_pos (hy j) _
  have hlog := Real.log_le_log (mul_pos (by linarith [hUpos i]) hyprod) (H i hir)
  rw [Real.log_mul (by linarith [hUpos i]) hyprod.ne',
    Real.log_prod fun j _ => (pow_pos (hy j) _).ne'] at hlog
  simp only [Real.log_pow] at hlog
  change Real.log (U i + 1) + _ ≤ Real.log (U r) at hlog
  have hfin1 : Real.log (W r) < D r * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (hWpos r) (hW r ▸ sub_one_lt _)
  have hfin2 : D i * Real.log 2 + Real.log (U i) ≤ Real.log (U i + 1) + Real.log (W i) := by
    have := hUpos i
    rw [← Real.log_pow, ← Real.log_mul (by positivity) this.ne',
      ← Real.log_mul (by positivity) (hWpos i).ne', hW]
    exact Real.log_le_log (by positivity) (by linarith [hW i])
  linarith

theorem final (n : ℕ) (hn : PrimitivePseudoperfect n) : sigma 1 n < 2 ^ n.divisors.card := by
  classical
  have hn0 : n ≠ 0 := hn.1.1.ne'
  set f := n.factorization with hf
  set r := n.primeFactors.card with hr
  let g (x : ℕ) : ℝ := f x / E (f x) x
  let e := n.primeFactors.equivFin.symm
  let σ := Tuple.sort (α := ℝᵒᵈ) fun i => g (e i)
  let q (j : ℕ) : ℕ := if h : j < r then e (σ ⟨j, h⟩) else 2
  let a (j : ℕ) := f (q j)
  have hq j (h : j < r) : q j = e (σ ⟨j, h⟩) := dif_pos h
  have hmem j (h : j < r) : q j ∈ n.primeFactors := hq j h ▸ Subtype.coe_prop _
  have hp j (h : j < r) := Nat.prime_of_mem_primeFactors (hmem j h)
  have hqpos j : 0 < q j := by
    by_cases h : j < r
    · exact (hp j h).pos
    · simp [q, h]
  have hapos j (h : j < r) : 1 ≤ a j :=
    (hp j h).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hmem j h))
  have hprod (F : ℕ → ℕ) : ∏ j ∈ range r, F (q j) = ∏ x ∈ n.primeFactors, F x := by
    rw [← Fin.prod_univ_eq_prod_range, ← prod_coe_sort n.primeFactors, ← (σ.trans e).prod_comp]
    exact prod_congr rfl fun i _ => congrArg F (hq _ _)
  have hnprod : ∏ j ∈ range r, q j ^ a j = n :=
    (hprod fun x => x ^ f x).trans (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hσ i (hi : i ≤ r) : sigma 1 (∏ j ∈ range i, q j ^ a j) =
      ∏ j ∈ range i, ∑ t ∈ range (a j + 1), q j ^ t := by
    have h j (hj : j ∈ range i) : j < r := (mem_range.mp hj).trans_le hi
    rw [isMultiplicative_sigma.map_prod]
    · exact prod_congr rfl fun j hj => sigma_one_apply_prime_pow (hp j (h j hj))
    · intro x hx y hy hxy
      refine Nat.coprime_pow_primes _ _ (hp x (h x hx)) (hp y (h y hy)) fun c => hxy ?_
      rw [hq x (h x hx), hq y (h y hy)] at c
      exact Fin.val_eq_of_eq ((σ.trans e).injective (Subtype.ext c))
  have hmain := main_real r (fun j => q j) a (fun j => by exact_mod_cast hqpos j) hapos
    (fun j h => by
      change g (q (j + 1)) ≤ g (q j)
      rw [hq _ h, hq j (by omega)]
      exact Tuple.monotone_sort (α := ℝᵒᵈ) (fun i => g (e i))
        (show (⟨j, by omega⟩ : Fin r) ≤ ⟨j + 1, h⟩ from Nat.le_succ j))
    (fun i hi => by
      have hk : 1 < ∏ j ∈ Ico i r, q j ^ a j :=
        (hp i hi).one_lt.trans_le (Nat.le_of_dvd (prod_pos fun j _ => pow_pos (hqpos j) _)
          ((dvd_pow_self _ (Nat.ne_of_gt (hapos i hi))).trans
            (dvd_prod_of_mem _ (mem_Ico.mpr ⟨le_rfl, hi⟩))))
      have hmk := (prod_range_mul_prod_Ico (fun j => q j ^ a j) hi.le).trans hnprod
      have h := split _ _ hk (hmk.symm ▸ hn)
      rw [hmk, hσ i hi.le, ← hnprod, hσ r le_rfl, mul_comm] at h
      simp only [s]
      exact_mod_cast h)
  rw [← hnprod, hσ r le_rfl, hnprod, (Nat.card_divisors hn0).trans (hprod fun x => f x + 1).symm]
  simp only [s] at hmain
  exact_mod_cast hmain

end OMA145

theorem OMA.solution : OMA.R_mo_145144_R1.H1 :=
  fun n hn _ _ _ _ => OMA145.final n hn
