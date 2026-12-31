import OMAStatements.S_oeis_a259148
import Mathlib

-- Problem: A259148: Decimal expansion of phi(exp(-Pi)), where phi(q) = Product_{n>=1} (1-q^n) is the Euler modular function.
-- Upstream: formal-conjectures statements/oeis-a259148.lean:0 (declaration OMA.S_oeis_a259148.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let c(N,k) be the coefficient of x^k in Product_{m=1..N} (1 - x^m). Then
c(N+1,k) = c(N,k) - c(N,k-N-1), so |c(N,k)| ≤ 2^N, c(N,k) = c(k,k) for N ≥ k, and
Sum_k c(N,k) q^k = Product_{n<N} (1 - q^(n+1)) for 0 ≤ q < 1/4. Letting N → ∞ (dominated by
(4q)^k) gives Sum_k A010815(k) q^k = Product_{n≥1} (1 - q^n), used at q = exp(-Pi) < 1/4.
The structure follows the merged proof proofs/oeis-a081362.lean on main (by Shiva Pochampally),
which does the same for Product 1/(1 + x^m); its lemmas are adapted here to the factors 1 - x^m. -/

open Filter Topology

namespace A259148Proof

noncomputable def fac (m : ℕ) : PowerSeries ℤ := 1 - PowerSeries.X ^ m

noncomputable def partialSeries (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, fac m

noncomputable def c (N k : ℕ) : ℝ := (PowerSeries.coeff k (partialSeries N) : ℤ)

lemma partial_step (N : ℕ) :
    partialSeries (N+1) = partialSeries N * (1 - PowerSeries.X ^ (N+1)) := by
  have e : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) :=
    (Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ N+1)).symm
  rw [partialSeries, e, Finset.prod_insert (by simp), mul_comm]
  rfl

lemma recurr (N k : ℕ) :
    c (N+1) k = c N k - (if N+1 ≤ k then c N (k-(N+1)) else 0) := by
  have h := congrArg (PowerSeries.coeff k) (partial_step N)
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow'] at h
  unfold c
  split_ifs at * <;> (try simp only [sub_zero] at h ⊢) <;> exact_mod_cast h

lemma stab {k N : ℕ} (h : k ≤ N) : c N k = c k k := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih => rw [recurr N k, if_neg (by omega), sub_zero, ih]

lemma c_zero (k : ℕ) : c 0 k = if k = 0 then 1 else 0 := by
  simp [c, partialSeries, PowerSeries.coeff_one, apply_ite]

lemma boundAux (N k : ℕ) : |c N k| ≤ (2:ℝ)^N := by
  induction N generalizing k with
  | zero => rw [c_zero]; split <;> simp
  | succ N ih =>
    rw [recurr N k, pow_succ, mul_two]
    refine (abs_sub _ _).trans (add_le_add (ih k) ?_)
    split
    · exact ih _
    · simp

lemma bound (N k : ℕ) : |c N k| ≤ (2:ℝ)^k := by
  by_cases h : k ≤ N
  · rw [stab h]; exact boundAux k k
  exact (boundAux N k).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma major {q : ℝ} (h0 : 0 ≤ q) (N k : ℕ) :
    ‖c N k * q^k‖ ≤ (2*q)^k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), mul_pow]
  exact mul_le_mul_of_nonneg_right (bound N k) (pow_nonneg h0 _)

lemma summ (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 2*q < 1) :
    Summable (fun k => c N k * q^k) := by
  apply (summable_geometric_of_lt_one (by positivity : 0 ≤ 2*q) h4).of_norm_bounded
  exact major h0 N

lemma sum_recurr (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 2*q < 1) :
    (∑' k, c (N+1) k * q^k) = (∑' k, c N k * q^k) * (1 - q^(N+1)) := by
  let m := N+1
  let f (k : ℕ) := (if m ≤ k then c N (k-m) else 0) * q^k
  have hs : HasSum f ((∑' k, c N k * q^k) * q^m) := by
    rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero (fun k hk => by
      simp [f, not_le.mpr (Finset.mem_range.mp hk)]), sub_zero]
    simpa [f, pow_add, ← mul_assoc] using ((summ N h0 h4).hasSum.mul_right (q^m))
  rw [mul_sub, mul_one, ← hs.tsum_eq, ← (summ N h0 h4).tsum_sub hs.summable]
  apply tsum_congr
  intro k
  show c (N+1) k * q^k = c N k * q^k - (if N+1 ≤ k then c N (k-(N+1)) else 0) * q^k
  rw [recurr N k, sub_mul]

lemma sum_formula (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 2*q < 1) :
    (∑' k, c N k * q^k) = ∏ n ∈ Finset.range N, (1 - q^(n+1)) := by
  induction N with
  | zero => simp [c_zero, ite_mul]
  | succ N ih => rw [sum_recurr N h0 h4, ih, Finset.prod_range_succ]

lemma transfer {q : ℝ} (h0 : 0 ≤ q) (h4 : 2*q < 1) :
    (∑' k, c k k * q^k) = ∏' n : ℕ, (1 - q^(n+1)) := by
  have hq1 : q < 1 := by linarith
  have hp : Summable (fun n : ℕ => q^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 hq1)
  have ht := (Real.multipliable_one_add_of_summable hp.neg).hasProd.tendsto_prod_nat
  have hlim : Tendsto (fun N => ∑' k, c N k * q^k) atTop (𝓝 (∑' k, c k k * q^k)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one (by positivity : 0 ≤ 2*q) h4)
    · intro k
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with N hN using by rw [stab hN]
    · exact Eventually.of_forall (major h0)
  simp_rw [sum_formula _ h0 h4] at hlim
  exact tendsto_nhds_unique hlim (by simpa [sub_eq_add_neg] using ht) 

lemma series_product :
    (∑' k : ℕ, (OMA.S_oeis_a259148.A010815 k : ℝ) / Real.exp ((k:ℝ)*Real.pi)) =
    ∏' n : ℕ, (1 - Real.exp (-Real.pi)^(n+1)) := by
  have h4 : 2 * Real.exp (-Real.pi) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp (ne_of_gt Real.pi_pos), Real.pi_gt_three]
  convert transfer (Real.exp_pos (-Real.pi)).le h4 using 1
  apply tsum_congr
  intro k
  simp only [c, partialSeries, fac, OMA.S_oeis_a259148.A010815, Real.exp_neg, Real.exp_nat_mul,
    div_eq_mul_inv, inv_pow]

end A259148Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a259148.main := A259148Proof.series_product
