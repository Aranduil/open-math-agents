import OMAReductions.R_arxiv_2609_28509_R2
-- Credit: @Qwert-ly
import Mathlib

namespace OMA.P_arxiv_2609_28509_R2_H4

open OMA.S_arxiv_2609_28509
open Filter Topology

/-! The Euler product -/

/-- The Euler product `∏ (1 - q^(n+1))` has no zero in the open unit disc. -/
lemma euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
  have h : ∏' n : ℕ, (1 + (fun n : ℕ => -q ^ (n + 1)) n) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro n h0
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h0
      have h2 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rw [← norm_pow, h1, norm_one] at h2
      exact lt_irrefl _ h2
    · simp only [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
  simpa [sub_eq_add_neg] using h

lemma poch_succ (q : ℂ) (n : ℕ) :
    qPochhammer q 1 (n+1) = qPochhammer q 1 n * (1 - q^(n+1)) := by
  simp [qPochhammer, Finset.prod_range_succ]

lemma poch_lim {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (qPochhammer q 1) atTop (𝓝 (∏' n : ℕ, (1 - q ^ (n+1)))) := by
  change Tendsto (fun n => qPochhammer q 1 n) _ _
  simpa only [qPochhammer, one_mul] using
    (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat

lemma poch_bounds {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ n, ‖qPochhammer q 1 n‖ ≤ A) ∧
      ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ A := by
  obtain ⟨D,hD⟩ := (poch_lim hq).norm.bddAbove_range
  obtain ⟨E,hE⟩ := ((poch_lim hq).inv₀ (euler_ne_zero hq)).norm.bddAbove_range
  exact ⟨max 0 (max D E), le_max_left _ _, fun n =>
    (hD (Set.mem_range_self n)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun n => (hE (Set.mem_range_self n)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! Two evaluations by a common recurrence

The limiting value at large shifts fixes the solution. We give a
telescoping certificate for a second, rapidly converging solution.
-/

lemma rr_uniq_zero {q : ℂ} (hq : ‖q‖ < 1) {d : ℕ → ℂ}
    (hd : ∀ k, d k = d (k+1) + q^(k+1) * d (k+2))
    (hlim : Tendsto d atTop (𝓝 0)) (k : ℕ) : d k = 0 := by
  let u : ℂ := (‖q‖ : ℂ)
  have hu : ‖u‖ < 1 := by simpa [u]
  let p := qPochhammer u 1
  let m (n : ℕ) := max ‖d n‖ ‖d (n+1)‖
  have hp (n : ℕ) : 0 < ‖p n‖ :=
    norm_pos_iff.mpr (OMA.R_arxiv_2609_28509_R2.p_ne hu (d := 1) one_pos n)
  have hm (n : ℕ) : 0 ≤ m n := (norm_nonneg _).trans (le_max_left _ _)
  have hmon : Monotone (fun n => m n / ‖p n‖) := by
    refine monotone_nat_of_le_succ ?_
    intro n
    let r := ‖q‖^(n+1)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hlt : r < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have he : ‖p (n+1)‖ = ‖p n‖ * (1-r) := by
      have h : (1 : ℂ) - u^(n+1) = ↑(1-r) := by simp [u,r]
      dsimp [p]
      rw [poch_succ, norm_mul, h, Complex.norm_of_nonneg (by linarith)]
    have hb : m n ≤ (1+r)*m (n+1) := by
      rw [add_mul, one_mul]
      have h₁ : ‖d (n+1)‖ ≤ m (n+1) := le_max_left _ _
      have h₂ : ‖d (n+2)‖ ≤ m (n+1) := le_max_right _ _
      refine max_le ?_ (h₁.trans (le_add_of_nonneg_right (mul_nonneg hr (hm _))))
      rw [hd n]
      refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left h₂ hr
    apply (div_le_div_iff₀ (hp n) (hp (n+1))).mpr
    rw [he, mul_comm ‖p n‖ (1-r), ← mul_assoc]
    calc
      _ ≤ (1+r)*m (n+1) * (1-r) * ‖p n‖ := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hp n).le
        nlinarith [mul_nonneg (sq_nonneg r) (hm (n+1))]
  have ht : Tendsto (fun n => m n / ‖p n‖) atTop (𝓝 0) := by
    have ht' : Tendsto m atTop (𝓝 0) := by
      simpa using hlim.norm.max ((tendsto_add_atTop_iff_nat 1).mpr hlim).norm
    simpa [p] using! ht'.div (poch_lim hu).norm (norm_ne_zero_iff.mpr (euler_ne_zero hu))
  have hv : m k / ‖p k‖ ≤ 0 := hmon.ge_of_tendsto ht k
  have hm0 : m k ≤ 0 := by simpa using (div_le_iff₀ (hp k)).mp hv
  exact norm_le_zero_iff.mp ((le_max_left _ _).trans hm0)

lemma rr_summable {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ => q^(n^2+k*n) / qPochhammer q 1 n) := by
  obtain ⟨A,_,_,hA⟩ := poch_bounds hq
  refine .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right A) ?_
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hq.le (by nlinarith [Nat.zero_le (k*n)]))
    (hA n) (norm_nonneg _) (by positivity)

lemma rr_rec {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    rogersRamanujan q k = rogersRamanujan q (k+1) + q^(k+1)*rogersRamanujan q (k+2) := by
  apply sub_eq_iff_eq_add'.mp
  unfold rogersRamanujan
  rw [← (rr_summable hq k).tsum_sub (rr_summable hq (k+1)),
    ((rr_summable hq k).sub (rr_summable hq (k+1))).tsum_eq_zero_add,
    ← tsum_mul_left]
  simp only [mul_zero, sub_self, zero_add]
  apply tsum_congr
  intro n
  have h := OMA.R_arxiv_2609_28509_R2.p_ne hq (d := 1) one_pos (n+1)
  rw [poch_succ] at h
  have hne := right_ne_zero_of_mul h
  rw [show (n+1)^2+(k+1)*(n+1) = (n+1)^2+k*(n+1)+(n+1) by ring,
    pow_add _ _ (n+1), ← sub_div, ← mul_one_sub, poch_succ, mul_div_mul_right _ _ hne,
    show (n+1)^2+k*(n+1) = k+1 + (n^2+(k+2)*n) by ring, pow_add _ (k+1), mul_div_assoc]

lemma rr_limit {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (rogersRamanujan q) atTop (𝓝 1) := by
  let t (k n : ℕ) := q^(n^2+k*n) / qPochhammer q 1 n
  let g (n : ℕ) := if n = 0 then (1 : ℂ) else 0
  have hg : ∑' n, g n = 1 := by simp [g]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (f := t) (rr_summable hq 0).norm ?_
    (Eventually.of_forall ?_)
  · intro n
    by_cases hn : n = 0
    · simp [hn,t,g,qPochhammer]
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).pow n
    simpa [t,g,hn,pow_add,pow_mul,zero_pow hn] using
      (ht.const_mul (q^(n^2))).div_const (qPochhammer q 1 n)
  · intro k n
    simp only [t, norm_div, norm_pow, zero_mul, add_zero]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_add_right _ _)) (norm_nonneg _)

lemma zero_of_telescope {f g : ℕ → ℂ} (hf : Summable f)
    (h : ∀ n, f n = g n - g (n+1)) (h0 : g 0 = 0)
    (hl : Tendsto g atTop (𝓝 0)) : ∑' n, f n = 0 := by
  apply HasSum.tsum_eq
  apply hf.hasSum_iff_tendsto_nat.mpr
  simp_rw [h, Finset.sum_range_sub', h0]
  simpa using (tendsto_const_nhds (x := (0 : ℂ))).sub hl

lemma rr_polynomial (q t u : ℂ) :
    (1 - u^3*t^6) - t^2*(1-u*t)*(1-(u*q)^3*t^6)
      - u*(t^4*(1-u*t)*(1-u*q*t)*(1-(u*q^2)^3*t^6)) =
    (1-t)*(1+t+u*t^3+q*u^2*t^5-q*u^3*t^6) +
      u^2*t^5*(1-u*t)*(1+q*t+u*(q*t)^3+q*u^2*(q*t)^5-q*u^3*(q*t)^6) := by
  ring

lemma aux_k_step {q : ℂ} {B : ℕ → ℕ → ℂ}
    (hB : ∀ k n, B k n = (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
      qPochhammer q 1 (k+n) / qPochhammer q 1 n) (k n : ℕ) :
    B (k+1) n = B k n * (q^n)^2 * (1 - q^(k+1)*q^n) := by
  rw [hB, hB, show k+1+n = k+n+1 by omega, poch_succ, pow_succ q (k+1),
    mul_pow, ← pow_mul q n 2, show n*2 = 2*n by ring, pow_succ q (k+n), pow_add q k n]
  rw [pow_succ q k]
  ring

lemma aux_n_step {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℕ → ℂ}
    (hB : ∀ k n, B k n = (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
      qPochhammer q 1 (k+n) / qPochhammer q 1 n) (k n : ℕ) :
    B k (n+1) * (1-q^(n+1)) =
      -B k n * (q^(k+1))^2 * (q^n)^5 * (1-q^(k+1)*q^n) := by
  have h := OMA.R_arxiv_2609_28509_R2.p_ne hq (d := 1) one_pos (n+1)
  rw [poch_succ] at h
  have hne := right_ne_zero_of_mul h
  have he : 5*(n+1).choose 2 = 5*n.choose 2 + n*5 := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    ring
  rw [hB, hB, he, pow_add q (5*n.choose 2), pow_mul q n 5,
    pow_succ (-1 : ℂ), mul_add 2 n 1, mul_one, pow_add _ (2*n), ← Nat.add_assoc k,
    poch_succ q (k+n), poch_succ q n, ← mul_div_right_comm, mul_div_mul_right _ _ hne,
    show k+n+1=k+1+n by omega, pow_add q (k+1) n]
  ring

lemma aux_bound {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℕ → ℂ}
    (hB : ∀ k n, B k n = (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
      qPochhammer q 1 (k+n) / qPochhammer q 1 n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k n, ‖B k n‖ ≤ ‖q‖^n*D := by
  obtain ⟨A,hA,hP,hI⟩ := poch_bounds hq
  refine ⟨A*A, by positivity, ?_⟩
  intro k n
  have he : ‖q‖ ^ ((k+1)*(2*n)) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le (k*n)])
  rw [hB, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul ‖q‖ (k+1),
    ← mul_assoc (‖q‖^n)]
  refine mul_le_mul (mul_le_mul ?_ (hP _) (norm_nonneg _) (by positivity))
    (hI n) (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg q) hq.le)).trans he

lemma aux_dom {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ k n, ‖B k n‖ ≤ ‖q‖^n*D) (k n : ℕ) :
    ‖B k n * (1 - (q^(k+1))^3 * (q^n)^6)‖ ≤ ‖q‖^n*D*2 := by
  rw [norm_mul]
  refine mul_le_mul (hb k n) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
  rw [norm_one, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
  have hh : (‖q‖^(k+1))^3 * (‖q‖^n)^6 ≤ 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_one₀ (norm_nonneg _) hq.le
  linarith

lemma aux_limit {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℕ → ℂ}
    (hB : ∀ k n, B k n = (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
      qPochhammer q 1 (k+n) / qPochhammer q 1 n) :
    Tendsto (fun k => ∑' n, B k n * (1 - (q^(k+1))^3 * (q^n)^6)) atTop
      (𝓝 (∏' n : ℕ, (1 - q^(n+1)))) := by
  let J := ∏' n : ℕ, (1 - q^(n+1))
  let g (n : ℕ) := if n = 0 then J else 0
  have hg : ∑' n, g n = J := by simp [g]
  obtain ⟨D,hD,hb⟩ := aux_bound hq hB
  have ht : Tendsto (fun k : ℕ => q^(k+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  change Tendsto _ _ (𝓝 J)
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right D).mul_right 2) ?_
    (Eventually.of_forall (aux_dom hq hD hb))
  intro n
  have hP : Tendsto (fun k => qPochhammer q 1 (k+n)) atTop (𝓝 J) :=
    (tendsto_add_atTop_iff_nat n).mpr (poch_lim hq)
  have ht' := ((((ht.pow (2*n)).const_mul ((-1 : ℂ)^n * q^(5*n.choose 2))).mul hP).div_const
    (qPochhammer q 1 n)).mul (((ht.pow 3).mul_const ((q^n)^6)).const_sub 1)
  simp_rw [hB]
  by_cases hn : n = 0
  · subst n
    simpa [g, qPochhammer] using ht'
  · simpa [g, hn, zero_pow (show 2*n ≠ 0 by positivity)] using ht'

lemma recurrence_certificate (q t u b c d e : ℂ)
    (hc : c = b*t^2*(1-u*t)) (hd : d = c*t^2*(1-u*q*t))
    (he : e*(1-q*t) = -b*u^2*t^5*(1-u*t)) :
    b*(1-u^3*t^6) - c*(1-(u*q)^3*t^6) - u*(d*(1-(u*q^2)^3*t^6)) =
      b*(1-t)*(1+t+u*t^3+q*u^2*t^5-q*u^3*t^6)
        - e*(1-q*t)*(1+q*t+u*(q*t)^3+q*u^2*(q*t)^5-q*u^3*(q*t)^6) := by
  rw [he, hd, hc]
  linear_combination b * rr_polynomial q t u

lemma aux_rec {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℕ → ℂ}
    (hB : ∀ k n, B k n = (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
      qPochhammer q 1 (k+n) / qPochhammer q 1 n) (k : ℕ) :
    let F (j : ℕ) := ∑' n, B j n * (1 - (q^(j+1))^3 * (q^n)^6)
    F k = F (k+1) + q^(k+1)*F (k+2) := by
  obtain ⟨D,hD,hb⟩ := aux_bound hq hB
  let x (j n : ℕ) := B j n * (1 - (q^(j+1))^3 * (q^n)^6)
  have hs (j : ℕ) : Summable (x j) :=
    .of_norm_bounded (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right D).mul_right 2)
      (aux_dom hq hD hb j)
  let u := q^(k+1)
  let P (t : ℂ) := 1+t+u*t^3+q*u^2*t^5-q*u^3*t^6
  let g (n : ℕ) := B k n * (1-q^n) * P (q^n)
  have h0 : g 0 = 0 := by simp [g]
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have htB : Tendsto (B k) atTop (𝓝 0) :=
    (Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (norm_nonneg q) hq).mul_right D) (hb k)).tendsto_atTop_zero
  have hP : Continuous P := by unfold P; fun_prop
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [zero_mul] using!
      (htB.mul (ht.const_sub 1)).mul ((hP.tendsto 0).comp ht)
  have step (n : ℕ) : x k n - x (k+1) n - u*x (k+2) n = g n - g (n+1) := by
    have hd := aux_k_step hB (k+1) n
    have he := aux_n_step hq hB k n
    rw [pow_succ q (k+1)] at hd
    rw [pow_succ' q n] at he
    dsimp only [x, g, P, u]
    rw [pow_succ q (k+1), show k+2+1 = k+1+2 by omega, pow_add q (k+1) 2, pow_succ' q n]
    exact recurrence_certificate q (q^n) (q^(k+1)) _ _ _ _ (aux_k_step hB k n) hd he
  have hsum := zero_of_telescope (((hs k).sub (hs (k+1))).sub ((hs (k+2)).mul_left u))
    step h0 hg
  rw [((hs k).sub (hs (k+1))).tsum_sub ((hs (k+2)).mul_left u),
    (hs k).tsum_sub (hs (k+1)), tsum_mul_left, sub_eq_zero] at hsum
  exact sub_eq_iff_eq_add'.mp hsum

/-- Evaluation at every nonnegative integral shift. -/
lemma rr_aux {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∏' n : ℕ, (1 - q^(n+1))) * rogersRamanujan q k =
      ∑' n : ℕ, (-1)^n * q^(5*n.choose 2) * (q^(k+1))^(2*n) *
        qPochhammer q 1 (k+n) / qPochhammer q 1 n * (1 - (q^(k+1))^3 * (q^n)^6) := by
  let B (j n : ℕ) := (-1)^n * q^(5*n.choose 2) * (q^(j+1))^(2*n) *
      qPochhammer q 1 (j+n) / qPochhammer q 1 n
  let J := ∏' n : ℕ, (1 - q^(n+1))
  let F (j : ℕ) := ∑' n, B j n * (1 - (q^(j+1))^3 * (q^n)^6)
  have hF (j : ℕ) : F j = F (j+1) + q^(j+1)*F (j+2) :=
    aux_rec hq (B := B) (fun _ _ => rfl) j
  have ht : Tendsto F atTop (𝓝 J) := aux_limit hq (B := B) (fun _ _ => rfl)
  apply sub_eq_zero.mp
  refine rr_uniq_zero hq (d := fun j => J * rogersRamanujan q j - F j) ?_ ?_ k
  · intro j
    rw [rr_rec hq j, hF j]
    ring
  · simpa using! ((rr_limit hq).const_mul J).sub ht

lemma rr_G {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q^(n+1))) * rogersRamanujan q 0 =
      ∑' n : ℕ, (-1)^n * q^(5*n.choose 2 + 2*n) * (1 - q^(6*n+3)) := by
  rw [rr_aux hq 0]
  apply tsum_congr
  intro n
  rw [zero_add, zero_add, pow_one, mul_div_cancel_right₀ _
    (OMA.R_arxiv_2609_28509_R2.p_ne hq (d := 1) one_pos n), pow_add, pow_add, ← pow_mul, Nat.mul_comm n 6]
  ring

lemma rr_H {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q^(n+1))) * rogersRamanujan q 1 =
      ∑' n : ℕ, (-1)^n * q^(5*n.choose 2 + 4*n) * (1 - q^(2*n+1)) := by
  let c (n : ℕ) := (-1 : ℂ)^n * q^(5*n.choose 2 + 4*n)
  let v (n : ℕ) := c n * (1-q^(2*n+1))
  let w (n : ℕ) := c n * (1-q^(n+1)) * (1 - (q^2)^3 * (q^n)^6)
  have hw : (∏' n : ℕ, (1 - q^(n+1))) * rogersRamanujan q 1 = ∑' n, w n := by
    rw [rr_aux hq 1]
    apply tsum_congr
    intro n
    dsimp only [w, c]
    rw [Nat.add_comm 1 n, poch_succ, ← pow_mul q (1+1), show (1+1)*(2*n) = 4*n by ring,
      pow_add q (5*n.choose 2)]
    have hn := OMA.R_arxiv_2609_28509_R2.p_ne hq (d := 1) one_pos n
    field_simp
    ring
  have hc : Summable c := by
    refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) ?_
    intro n
    simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hv : Summable v := by
    refine .of_norm_bounded (hc.norm.mul_right 2) ?_
    intro n
    dsimp only [v]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2*n+1)]
  have hw' : Summable w := by
    refine .of_norm_bounded ((hc.norm.mul_right 2).mul_right 2) ?_
    intro n
    have hk (k : ℕ) : ‖1-q^k‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_one]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := k)]
    dsimp only [w]
    rw [← pow_mul, ← pow_mul, ← pow_add, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _)) (hk _)
      (norm_nonneg _) (by positivity)
  let g (n : ℕ) := -c n * q * q^n * (1-q^n)
  have step (n : ℕ) : w n - v n = g n - g (n+1) := by
    have he : 5*(n+1).choose 2 + 4*(n+1) = 5*n.choose 2 + 4*n + n*5 + 4 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      ring
    have hcn : c (n+1) = -c n * (q^n)^5 * q^4 := by
      dsimp only [c]
      rw [he, pow_succ (-1 : ℂ), pow_add _ _ 4, pow_add _ _ (n*5), pow_mul _ n 5]
      ring
    dsimp only [w, v, g]
    rw [hcn, pow_succ q n, pow_succ q (2*n), Nat.mul_comm 2 n, pow_mul q n 2]
    ring
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g] using! (((hc.tendsto_atTop_zero.neg.mul_const q).mul ht).mul (ht.const_sub 1))
  rw [hw]
  apply sub_eq_zero.mp
  rw [← hw'.tsum_sub hv]
  exact zero_of_telescope (hw'.sub hv) step (by simp [g]) hg

/-! The two alternating theta series -/

open Complex Function.Periodic
open scoped Real

lemma signed_nat (n : ℕ) : exp (π * I * (n : ℂ)) = (-1 : ℂ)^n := by
  rw [mul_comm, exp_nat_mul, exp_pi_mul_I]

lemma signed_int_inv (n : ℤ) : exp (π * I * -(n : ℂ)) = exp (π * I * (n : ℂ)) := by
  have h : exp (π * I * -(n : ℂ)) * exp ((n : ℂ)*(2*π*I)) = exp (π*I*n) := by
    rw [← exp_add]
    congr 1
    ring
  simpa only [exp_int_mul_two_pi_mul_I, mul_one] using h

lemma signed_neg_succ (n : ℕ) : exp (π * I * -((n : ℂ)+1)) = -(-1 : ℂ)^n := by
  have h := signed_int_inv ((n : ℤ)+1)
  push_cast at h
  rw [h, mul_add, exp_add, mul_one, signed_nat, exp_pi_mul_I, mul_neg_one]

lemma theta_summable {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    Summable (fun n : ℤ => exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+a)^2/20)) := by
  have h5 : 0 < (5*z).im := by simpa using mul_pos (by norm_num : (0:ℝ) < 5) hz
  have h := (summable_jacobiTheta₂_term_iff ((1+a*z)/2) (5*z)).mpr h5
  refine (h.mul_left (exp (π*I*z*a^2/20))).congr ?_
  intro n
  dsimp only [jacobiTheta₂_term]
  rw [← exp_add, ← exp_add]
  congr 1
  ring

lemma theta_term (z a : ℂ) (n m l : ℕ)
    (hm : (10*(n:ℂ)+a)^2 = a^2 + 40*(m:ℂ))
    (hl : (10*(-((n:ℂ)+1))+a)^2 = a^2 + 40*((m:ℂ)+l)) :
    exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+a)^2/20) +
      exp (π*I*(-((n:ℂ)+1))) * exp (π*I*z*(10*(-((n:ℂ)+1))+a)^2/20) =
        qParam 40 (z*a^2) * ((-1)^n * qParam 1 z ^ m * (1-qParam 1 z ^ l)) := by
  have ht (x : ℂ) :
      exp (π*I*z*(a^2+40*x)/20) = qParam 40 (z*a^2) * exp (x*(2*π*I*z)) := by
    simp only [qParam, ofReal_ofNat, ← exp_add]
    congr 1
    ring
  rw [signed_nat, signed_neg_succ, hm, hl, ht, ht, add_mul (m:ℂ), exp_add,
    exp_nat_mul, exp_nat_mul]
  simp only [qParam, ofReal_one, div_one]
  ring

lemma theta_G {z : ℂ} (hz : 0 < z.im) :
    (∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+(-1))^2/20)) =
      ModularForm.eta z * (qParam 60 (-z) * rogersRamanujan (qParam 1 z) 0) := by
  have h0 := norm_qParam_lt_one one_pos hz
  have h : ModularForm.eta z = qParam 24 z * ∏' n : ℕ, (1 - qParam 1 z ^ (n+1)) := rfl
  have h1 : qParam 24 z * qParam 60 (-z) = qParam 40 (z*(-1)^2) := by
    simp only [qParam, ofReal_ofNat, ← exp_add]
    congr 1
    ring
  rw [h, mul_mul_mul_comm, h1, rr_G h0, ← tsum_mul_left,
    ← (theta_summable hz (-1)).hasSum.nat_add_neg_add_one.tsum_eq]
  apply tsum_congr
  intro n
  push_cast
  apply theta_term
  · push_cast
    rw [Nat.cast_choose_two]
    ring
  · push_cast
    rw [Nat.cast_choose_two]
    ring

lemma theta_H {z : ℂ} (hz : 0 < z.im) :
    (∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+3)^2/20)) =
      ModularForm.eta z * (qParam 60 (11*z) * rogersRamanujan (qParam 1 z) 1) := by
  have h0 := norm_qParam_lt_one one_pos hz
  have h : ModularForm.eta z = qParam 24 z * ∏' n : ℕ, (1 - qParam 1 z ^ (n+1)) := rfl
  have h1 : qParam 24 z * qParam 60 (11*z) = qParam 40 (z*3^2) := by
    simp only [qParam, ofReal_ofNat, ← exp_add]
    congr 1
    ring
  rw [h, mul_mul_mul_comm, h1, rr_H h0, ← tsum_mul_left,
    ← (theta_summable hz 3).hasSum.nat_add_neg_add_one.tsum_eq]
  apply tsum_congr
  intro n
  push_cast
  apply theta_term
  · push_cast
    rw [Nat.cast_choose_two]
    ring
  · push_cast
    rw [Nat.cast_choose_two]
    ring

/-! Inversion via Gaussian Poisson summation -/

lemma im_ne_zero {z : ℂ} (hz : 0 < z.im) : z ≠ 0 :=
  fun h => by rw [h, zero_im] at hz; exact lt_irrefl _ hz

lemma inv_upper {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.mpr (im_ne_zero hz))

lemma poisson_algebra (z a n : ℂ) (hz : z ≠ 0) :
    -π*I*a^2/(20*z) + -π/(5*I/z)*(n+I*(I*(1-a/z)/2))^2 =
      π*I*a*(2*n-1)/10 + π*I*z*(2*n-1)^2/20 := by
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq, I_pow_four]
  ring

lemma theta_poisson {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    (∑' n : ℤ, exp (π*I*n) * exp (π*I*(-1/z)*(10*(n:ℂ)+a)^2/20)) =
      1 / (5*I/z)^(1/2 : ℂ) *
        ∑' n : ℤ, exp (π*I*a*(2*(n:ℂ)-1)/10) * exp (π*I*z*(2*(n:ℂ)-1)^2/20) := by
  have hp : 0 < (5*I/z).re := by
    simp only [div_re, mul_re, mul_im, I_re, I_im, re_ofNat, im_ofNat,
      mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_div, zero_add]
    exact div_pos (by positivity) (normSq_pos.mpr (im_ne_zero hz))
  have he (n : ℤ) :
      exp (π*I*n) * exp (π*I*(-1/z)*(10*(n:ℂ)+a)^2/20) =
        exp (-π*I*a^2/(20*z)) *
        exp (-π*(5*I/z)*(n:ℂ)^2+2*π*(I*(1-a/z)/2)*n) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [tsum_mul_left, tsum_exp_neg_quadratic hp, mul_left_comm, ← tsum_mul_left (a := exp _)]
  congr 1
  apply tsum_congr
  intro n
  rw [← exp_add, ← exp_add, poisson_algebra z a n (im_ne_zero hz)]

lemma poisson_summable {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    Summable (fun n : ℤ => exp (π*I*a*(2*(n:ℂ)-1)/10) * exp (π*I*z*(2*(n:ℂ)-1)^2/20)) := by
  have h5 : 0 < (z/5).im := by simpa using div_pos hz (by norm_num : (0:ℝ) < 5)
  have h := (summable_jacobiTheta₂_term_iff ((a-z)/10) (z/5)).mpr h5
  refine (h.mul_left (exp (π*I*(z/20-a/10)))).congr ?_
  intro n
  dsimp only [jacobiTheta₂_term]
  rw [← exp_add, ← exp_add]
  congr 1
  ring

lemma sum_five {f : ℤ → ℂ} (hs : Summable f) :
    (∑' n, f n) = ∑ j : Fin 5, ∑' n : ℤ, f (n*5+j.val) := by
  let e := (Int.divModEquiv 5).symm
  have h := e.summable_iff.mpr hs
  have ht : Summable (fun p : Fin 5 × ℤ => f (e (p.2,p.1))) := h.prod_symm
  have he := (e.tsum_eq f).symm.trans ((Equiv.prodComm (Fin 5) ℤ).tsum_eq
    (f ∘ e)).symm
  refine he.trans (ht.tsum_prod.trans ?_)
  rw [tsum_fintype]
  simp [e, Int.divModEquiv_symm_apply]

lemma poisson_split {z : ℂ} (hz : 0 < z.im) {a : ℂ}
    (ha : ∀ m : ℤ, exp (π*I*a*m) = exp (π*I*m))
    {θ : ℂ → ℂ} (hθ : ∀ r, θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20)) :
    (∑' n : ℤ, exp (π*I*a*(2*(n:ℂ)-1)/10) * exp (π*I*z*(2*(n:ℂ)-1)^2/20)) =
      ∑ j : Fin 5, exp (π*I*a*(2*(j.val:ℂ)-1)/10) * θ (2*(j.val:ℂ)-1) := by
  rw [sum_five (poisson_summable hz a)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hθ, ← tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  rw [show 2*((n:ℂ)*5+(j.val:ℂ))-1 = 10*n+(2*(j.val:ℂ)-1) by ring,
    show π*I*a*(10*(n:ℂ)+(2*(j.val:ℂ)-1))/10 =
      π*I*a*(2*(j.val:ℂ)-1)/10 + π*I*a*n by ring, exp_add, ha, mul_assoc]

/-! The two-dimensional transformation -/

lemma theta_even {z : ℂ} {θ : ℂ → ℂ}
    (hθ : ∀ r, θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20))
    (r : ℂ) : θ (-r) = θ r := by
  rw [hθ, hθ, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, Int.cast_neg, signed_int_inv]
  rw [show 10*(-(n:ℂ)) + -r = -(10*n+r) by ring, neg_sq]

lemma theta_shift {z : ℂ} {θ : ℂ → ℂ}
    (hθ : ∀ r, θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20))
    (r : ℂ) : θ (r+10) = -θ r := by
  rw [hθ r, hθ, ← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ => exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20)), ← tsum_neg]
  apply tsum_congr
  intro n
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  rw [mul_add (π*I) _ 1, exp_add, mul_one, exp_pi_mul_I,
    show 10*((n:ℂ)+1) + r = 10*n+(r+10) by ring]
  ring

lemma five_terms {z : ℂ} {θ : ℂ → ℂ}
    (hθ : ∀ r, θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20))
    {a : ℂ} (ha : exp (π*I*a) = -1) :
    (∑ j : Fin 5, exp (π*I*a*(2*(j.val:ℂ)-1)/10) * θ (2*(j.val:ℂ)-1)) =
      (exp (π*I*a/10)+exp (-(π*I*a/10))) * θ (-1) +
        (exp (π*I*a*3/10)+exp (-(π*I*a*3/10))) * θ 3 := by
  have h₁ := theta_even hθ 1
  have h₅ := theta_shift hθ (-5)
  have h₇ := theta_shift hθ (-3)
  rw [theta_even hθ 5] at h₅
  rw [theta_even hθ 3] at h₇
  norm_num at h₅ h₇
  have hzero : θ 5 = 0 := by linear_combination h₅ / 2
  have hsign : exp (π*I*a*7/10) = -exp (-(π*I*a*3/10)) := by
    rw [show π*I*a*7/10 = π*I*a + -(π*I*a*3/10) by ring, exp_add, ha, neg_one_mul]
  norm_num [Fin.sum_univ_succ]
  rw [hzero, h₇, hsign, ← h₁]
  simp only [neg_div, exp_neg]
  ring

lemma theta_invert {z : ℂ} (hz : 0 < z.im) {a : ℂ} (ha : exp (π*I*a) = -1)
    {θ : ℂ → ℂ} (hθ : ∀ r, θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20)) :
    (∑' n : ℤ, exp (π*I*n) * exp (π*I*(-1/z)*(10*(n:ℂ)+a)^2/20)) =
      1 / (5*I/z)^(1/2 : ℂ) *
        ((exp (π*I*a/10)+exp (-(π*I*a/10))) * θ (-1) +
         (exp (π*I*a*3/10)+exp (-(π*I*a*3/10))) * θ 3) := by
  have hall (m : ℤ) : exp (π*I*a*m) = exp (π*I*m) := by
    rw [mul_comm _ (m:ℂ), exp_int_mul, ha, mul_comm _ (m:ℂ), exp_int_mul, exp_pi_mul_I]
  rw [theta_poisson hz, poisson_split hz hall hθ, five_terms hθ ha]

lemma trig_square (t : ℂ) (ht : t ≠ 0) (ht₁ : t^10 = -1) (ht₂ : t^2+1 ≠ 0) :
    (t+t⁻¹)^2 + (t^3+(t^3)⁻¹)^2 = 5 := by
  field_simp
  apply mul_right_cancel₀ ht₂
  linear_combination (t^4+t^2+1)*ht₁

lemma coefficient_det :
    (exp (π*I/10) + exp (-(π*I/10)))^2 +
      (exp (π*I*3/10) + exp (-(π*I*3/10)))^2 = 5 := by
  let t := exp (π*I/10)
  have h₃ : exp (π*I*3/10) = t^3 := by
    unfold t
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h₁ : t^10 = -1 := by
    unfold t
    rw [← exp_nat_mul, show (10:ℕ)*(π*I/10) = π*I by push_cast; ring, exp_pi_mul_I]
  have h₂ : t^2+1 ≠ 0 := by
    have hr : 0 < (t^2).re := by
      unfold t
      rw [← exp_nat_mul, exp_re]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      norm_num [Complex.mul_im, Complex.mul_re]
      constructor <;> linarith [Real.pi_pos]
    intro h
    have hh := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hh
    linarith
  rw [exp_neg, exp_neg, h₃]
  exact trig_square t (exp_ne_zero _) h₁ h₂

lemma scaled_eta {z : ℂ} (hz : 0 < z.im) :
    (5*I/z)^(1/2 : ℂ) * ModularForm.eta (-1/z) =
      Complex.sqrt 5 * ModularForm.eta z := by
  have hne := im_ne_zero hz
  have harg : z.arg ≠ π := fun h => hz.ne' (arg_eq_pi_iff.mp h).2
  have hbound : I.arg + z⁻¹.arg ∈ Set.Ioc (-π) π := by
    rw [arg_I, arg_inv, if_neg harg]
    constructor <;> linarith [arg_nonneg_iff.mpr hz.le, arg_le_pi z, Real.pi_pos]
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hmul : (5 : ℂ).arg + (I*z⁻¹).arg ∈ Set.Ioc (-π) π := by
    have h : (5 : ℂ).arg = 0 := by
      simp
    rw [h, zero_add, arg_mul I_ne_zero (inv_ne_zero hne) hbound]
    exact hbound
  have hη : ModularForm.eta (-1 / z) = I.sqrt⁻¹ * (z.sqrt * ModularForm.eta z) :=
    ModularForm.eta_comp_eq_csqrt_I_inv (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  have hf : (5*I/z)^(1/2 : ℂ) * (I.sqrt⁻¹ * z.sqrt) = Complex.sqrt 5 := by
    rw [div_eq_mul_inv, mul_assoc (5 : ℂ), cpow_def_of_ne_zero
      (mul_ne_zero h5 (mul_ne_zero I_ne_zero (inv_ne_zero hne))), log_mul h5
      (mul_ne_zero I_ne_zero (inv_ne_zero hne)) hmul, log_mul I_ne_zero (inv_ne_zero hne) hbound,
      log_inv z harg, sqrt_eq_exp I_ne_zero, sqrt_eq_exp hne, sqrt_eq_exp h5, ← exp_neg,
      ← exp_add, ← exp_add]
    congr 1
    ring
  rw [hη, ← mul_assoc _ z.sqrt, ← mul_assoc, hf]

lemma sqrt_five_sq : Complex.sqrt 5 ^ 2 = 5 := by
  rw [Complex.sqrt, ← cpow_mul_nat]
  norm_num

/-! The alternating determinant of the normalized Rogers functions -/

lemma cancel_eta_factor {z X Y : ℂ} (hz : 0 < z.im)
    (he : ModularForm.eta (-1/z) * X =
      1 / (5*I/z)^(1/2 : ℂ) * (ModularForm.eta z * Y)) :
    Complex.sqrt 5 * X = Y := by
  have hu : (5*I/z)^(1/2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (im_ne_zero hz)))
  apply mul_left_cancel₀ (ModularForm.eta_ne_zero
    (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz))
  rw [← mul_assoc, mul_comm (ModularForm.eta z), ← scaled_eta hz, mul_assoc, he,
    one_div ((5*I/z)^(1/2 : ℂ)), mul_inv_cancel_left₀ hu]

lemma invert_pair {G H : ℂ → ℂ}
    (hG : ∀ z, G z = qParam 60 (-z) * rogersRamanujan (qParam 1 z) 0)
    (hH : ∀ z, H z = qParam 60 (11*z) * rogersRamanujan (qParam 1 z) 1)
    {A B : ℂ} (hA : A = exp (π*I/10)+exp (-(π*I/10)))
    (hB : B = exp (π*I*3/10)+exp (-(π*I*3/10))) {z : ℂ} (hz : 0 < z.im) :
    Complex.sqrt 5 * G (-1/z) = A * G z + B * H z ∧
    Complex.sqrt 5 * H (-1/z) = B * G z - A * H z := by
  let θ (r : ℂ) := ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20)
  have hθ (r : ℂ) : θ r = ∑' n : ℤ, exp (π*I*n) * exp (π*I*z*(10*(n:ℂ)+r)^2/20) := rfl
  have h₁ : θ (-1) = ModularForm.eta z * G z := by rw [hG]; exact theta_G hz
  have h₃ : θ 3 = ModularForm.eta z * H z := by rw [hH]; exact theta_H hz
  have ha : exp (π*I*(-1)) = -1 := by rw [mul_neg_one, exp_neg, exp_pi_mul_I]; norm_num
  have hb : exp (π*I*3) = -1 := by
    convert signed_nat 3 using 1 <;> norm_num
  constructor
  · apply cancel_eta_factor hz
    rw [hG (-1/z), ← theta_G (inv_upper hz), theta_invert hz ha hθ, h₁, h₃, hA, hB]
    simp only [mul_neg_one, neg_mul, neg_div, neg_neg]
    ring
  · have ht : exp (π*I*3*3/10) = -exp (-(π*I/10)) := by
      rw [show π*I*3*3/10 = π*I + -(π*I/10) by ring, exp_add, exp_pi_mul_I, neg_one_mul]
    have ht' : exp (-(π*I*3*3/10)) = -exp (π*I/10) := by
      rw [show -(π*I*3*3/10) = -(π*I)+π*I/10 by ring, exp_add, exp_neg, exp_pi_mul_I,
        inv_neg, inv_one, neg_one_mul]
    apply cancel_eta_factor hz
    rw [hH (-1/z), ← theta_H (inv_upper hz), theta_invert hz hb hθ, h₁, h₃, hA, hB, ht, ht']
    ring

lemma determinant_inv {G H : ℂ → ℂ}
    (hG : ∀ z, G z = qParam 60 (-z) * rogersRamanujan (qParam 1 z) 0)
    (hH : ∀ z, H z = qParam 60 (11*z) * rogersRamanujan (qParam 1 z) 1)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    H (-1/z)*G (-1/w) - G (-1/z)*H (-1/w) = -(H z*G w - G z*H w) := by
  let A := exp (π*I/10)+exp (-(π*I/10))
  let B := exp (π*I*3/10)+exp (-(π*I*3/10))
  have hu : A^2+B^2 = 5 := coefficient_det
  have hz' := invert_pair hG hH (A := A) (B := B) rfl rfl hz
  have hw' := invert_pair hG hH (A := A) (B := B) rfl rfl hw
  apply mul_left_cancel₀ (by norm_num : (5:ℂ) ≠ 0)
  calc
    _ = (Complex.sqrt 5 * H (-1/z)) * (Complex.sqrt 5 * G (-1/w)) -
        (Complex.sqrt 5 * G (-1/z)) * (Complex.sqrt 5 * H (-1/w)) := by
      linear_combination -(H (-1/z)*G (-1/w) - G (-1/z)*H (-1/w)) * sqrt_five_sq
    _ = _ := by
      rw [hz'.1, hz'.2, hw'.1, hw'.2, ← hu]
      ring

lemma phase_add (n : ℝ) (x y : ℂ) :
    qParam n (x+y) = qParam n x * qParam n y := by
  simp only [qParam, mul_add, add_div, exp_add]

lemma phase_int (n : ℤ) : qParam 1 (n:ℂ) = 1 := by
  simp only [qParam, ofReal_one, div_one, mul_comm _ (n:ℂ), exp_int_mul_two_pi_mul_I]

lemma phase60 (n : ℤ) : qParam 60 (60 * (n:ℂ)) = 1 := by
  rw [← phase_int n]
  simp only [qParam, ofReal_ofNat, ofReal_one, div_one]
  congr 1
  ring

lemma phase_translate {x y : ℂ} (m : ℤ) (h : x = y + 60*(m:ℂ)) :
    qParam 60 x = qParam 60 y := by rw [h, phase_add, phase60, mul_one]

lemma determinant_add {G H : ℂ → ℂ}
    (hG : ∀ z, G z = qParam 60 (-z) * rogersRamanujan (qParam 1 z) 0)
    (hH : ∀ z, H z = qParam 60 (11*z) * rogersRamanujan (qParam 1 z) 1)
    (z w : ℂ) (m n : ℤ) (hmn : 5 ∣ m-n) :
    H (z+m)*G (w+n) - G (z+m)*H (w+n) =
      qParam 60 ((11*m-n:ℤ):ℂ) * (H z*G w - G z*H w) := by
  have hg (v : ℂ) (k : ℤ) : G (v+k) = qParam 60 (-(k:ℂ)) * G v := by
    rw [hG, hG, neg_add, phase_add, phase_add 1, phase_int, mul_one]
    ring
  have hh (v : ℂ) (k : ℤ) : H (v+k) = qParam 60 (11*(k:ℂ)) * H v := by
    rw [hH, hH, mul_add, phase_add, phase_add 1, phase_int, mul_one]
    ring
  have he : qParam 60 (-(m:ℂ)+11*n) = qParam 60 (11*m-n) := by
    obtain ⟨k,hk⟩ := hmn
    apply phase_translate (-k)
    have hh' : (m:ℂ)-n = 5*k := by exact_mod_cast hk
    push_cast
    linear_combination -12*hh'
  rw [add_comm (-(m:ℂ))] at he
  rw [hh, hg, hg, hh]
  push_cast
  rw [phase_add] at he
  rw [sub_eq_add_neg (11*(m:ℂ)), phase_add] at he ⊢
  linear_combination -G z * H w * he

lemma phase30 : qParam 60 30 = -1 := by
  unfold qParam
  rw [show (2*π*I*30)/((60:ℝ):ℂ) = π*I by push_cast; ring, exp_pi_mul_I]

lemma phase_level (z : ℂ) :
    qParam 60 (11*z) * qParam 60 (-(31*z)) = qParam 3 (-z) ∧
    qParam 60 (-z) * qParam 60 (11*(31*z)) = qParam 3 (-z) * qParam 1 z ^ 6 ∧
    qParam 1 (31*z) = qParam 1 z ^ 31 := by
  simp only [qParam, ofReal_ofNat, ofReal_one, ← exp_nat_mul, ← exp_add]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> push_cast <;> ring

lemma pair_rules :
    ∃ D : ℂ → ℂ → ℂ,
      (∀ z w, D w z = -D z w) ∧
      (∀ z w : ℂ, 0 < z.im → 0 < w.im → D (-1/z) (-1/w) = -D z w) ∧
      (∀ z w : ℂ, ∀ m n : ℤ, 5 ∣ m-n →
        D (z+m) (w+n) = qParam 60 ((11*m-n:ℤ):ℂ) * D z w) ∧
      ∀ z, D z (31*z) = qParam 3 (-z) *
        (rogersRamanujan (qParam 1 z) 1 * rogersRamanujan (qParam 1 z ^ 31) 0 -
          qParam 1 z ^ 6 * rogersRamanujan (qParam 1 z) 0 * rogersRamanujan (qParam 1 z ^ 31) 1) := by
  let G (z : ℂ) := qParam 60 (-z) * rogersRamanujan (qParam 1 z) 0
  let H (z : ℂ) := qParam 60 (11*z) * rogersRamanujan (qParam 1 z) 1
  refine ⟨fun z w => H z * G w - G z * H w, ?_, ?_, ?_, ?_⟩
  · intro z w
    ring
  · intro z w hz hw
    exact determinant_inv (G := G) (H := H) (fun _ => rfl) (fun _ => rfl) hz hw
  · exact determinant_add (G := G) (H := H) (fun _ => rfl) (fun _ => rfl)
  · intro z
    obtain ⟨h₁,h₂,h₃⟩ := phase_level z
    dsimp only [G,H]
    rw [h₃, mul_mul_mul_comm, h₁, mul_mul_mul_comm (qParam 60 (-z)), h₂]
    ring

/-! Paired transformations

Keep fractions unexpanded during each step. A simultaneous inversion
contributes a sign. Translations by congruent integers modulo five
contribute a single phase, tracked in sixtieths of a turn.
-/

lemma frac_translate {x y : ℂ} (h : 0 < (x/y).im) (m : ℤ) :
    (x+(m:ℂ)*y)/y = x/y + m ∧ 0 < ((x+(m:ℂ)*y)/y).im := by
  have hy : y ≠ 0 := by intro he; simp [he] at h
  rw [add_div, mul_div_cancel_right₀ _ hy]
  simp [h]

section Paired

variable {D : ℂ → ℂ → ℂ}
  (hs : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D (-1/z) (-1/w) = -D z w)
  (ht : ∀ z w : ℂ, ∀ m n : ℤ, 5 ∣ m-n →
    D (z+m) (w+n) = qParam 60 ((11*m-n:ℤ):ℂ) * D z w)

include ht in
lemma pair_shift {x y u v V : ℂ} {k : ℤ}
    (h : 0 < (x/y).im ∧ 0 < (u/v).im ∧ D (x/y) (u/v) = qParam 60 (k:ℂ) * V)
    (m n : ℤ) (hd : 5 ∣ m-n) :
    0 < ((x+m*y)/y).im ∧ 0 < ((u+n*v)/v).im ∧
      D ((x+m*y)/y) ((u+n*v)/v) = qParam 60 ((11*m-n+k:ℤ):ℂ)*V := by
  obtain ⟨hx,hy,he⟩ := h
  obtain ⟨e₁,h₁⟩ := frac_translate hx m
  obtain ⟨e₂,h₂⟩ := frac_translate hy n
  refine ⟨h₁,h₂,?_⟩
  rw [e₁, e₂, ht _ _ _ _ hd, he, ← mul_assoc, ← phase_add, Int.cast_add]

include hs ht in
lemma pair_step {x y u v V : ℂ} {k : ℤ}
    (h : 0 < (x/y).im ∧ 0 < (u/v).im ∧ D (x/y) (u/v) = qParam 60 (k:ℂ) * V)
    (m n : ℤ) (hd : 5 ∣ m-n) :
    0 < ((-y)/(x+m*y)).im ∧ 0 < ((-v)/(u+n*v)).im ∧
      D ((-y)/(x+m*y)) ((-v)/(u+n*v)) = qParam 60 ((30+(11*m-n+k):ℤ):ℂ)*V := by
  obtain ⟨hx,hy,he⟩ := pair_shift ht h m n hd
  have h₁ : (-y)/(x+m*y) = -1 / ((x+m*y)/y) := by rw [neg_div, neg_div, one_div, inv_div]
  have h₂ : (-v)/(u+n*v) = -1 / ((u+n*v)/v) := by rw [neg_div, neg_div, one_div, inv_div]
  rw [h₁,h₂]
  refine ⟨inv_upper hx, inv_upper hy, ?_⟩
  rw [hs _ _ hx hy, he, Int.cast_add (30:ℤ), phase_add 60 ((30:ℤ):ℂ), Int.cast_ofNat, phase30, mul_assoc, neg_one_mul]

end Paired

/-! Simultaneous modular transformations

To treat all cusps, we need a paired transformation for any two
unimodular matrices congruent modulo five. After reducing the first
matrix by the Euclidean algorithm, reduce the second using conjugates
of translation by a multiple of five. Only denominators one and two
are needed as centers for that descent.
-/

lemma small_dvd {a b c d p q : ℤ} (h : a*d-b*c = 1)
    (he : q*a = p*c) : c ∣ q := by
  refine ⟨p*d-q*b, ?_⟩
  linear_combination d*he - q*h

lemma reduce_five_pos {a b c d : ℤ} (h : a*d-b*c = 1) (ha : a ≡ 1 [ZMOD 5] ∨ a ≡ -1 [ZMOD 5])
    (h5 : 5 ∣ c) (hc : 0 < c) :
    ∃ n t k : ℤ, (c + 5*k*t*(c-t*(a+n*c))).natAbs < c.natAbs := by
  let n := -(a/c)
  let r := a+n*c
  have hr : r = a % c := by rw [Int.emod_def]; dsimp [r, n]; ring
  have hl := Int.emod_nonneg a hc.ne'
  have hu := Int.emod_lt_of_pos a hc
  have hc5 := Int.le_of_dvd hc h5
  have h0 : r ≠ 0 := by
    intro he
    have hd : c ∣ (1:ℤ) := small_dvd (p := -n) h (by dsimp [r] at he; linarith)
    have := Int.le_of_dvd one_pos hd
    omega
  have h2 : 2*r ≠ c := by
    intro he
    have hd : c ∣ (2:ℤ) := small_dvd (p := 1-2*n) h (by dsimp [r] at he; linarith)
    have := Int.le_of_dvd (by decide) hd
    omega
  have h3 (m : ℤ) (hm : m = 2 ∨ m = 3) : 5*r ≠ m*c := by
    intro he
    have hd : c ∣ (5:ℤ) := small_dvd (p := m-5*n) h (by dsimp [r] at he; linarith)
    have hc' : c = 5 := le_antisymm (Int.le_of_dvd (by decide) hd) hc5
    change a % 5 = 1 % 5 ∨ a % 5 = -1 % 5 at ha
    rw [hc', hr, hc'] at he
    omega
  have h4 := h3 2 (.inl rfl)
  have h6 := h3 3 (.inr rfl)
  by_cases h₁ : 5*r < 2*c
  · refine ⟨n+1, 1, 1, ?_⟩
    rw [show c+5*1*1*(c-1*(a+(n+1)*c)) = c-5*r by dsimp [r]; ring]
    omega
  by_cases h₂ : 3*c < 5*r
  · refine ⟨n, 1, -1, ?_⟩
    change (c+5*(-1)*1*(c-1*r)).natAbs < c.natAbs
    omega
  by_cases h₃ : 2*r < c
  · refine ⟨n, 2, -1, ?_⟩
    change (c+5*(-1)*2*(c-2*r)).natAbs < c.natAbs
    omega
  · refine ⟨n, 2, 1, ?_⟩
    change (c+5*1*2*(c-2*r)).natAbs < c.natAbs
    omega

lemma reduce_five {a b c d : ℤ} (h : a*d-b*c = 1) (ha : a ≡ 1 [ZMOD 5] ∨ a ≡ -1 [ZMOD 5])
    (h5 : 5 ∣ c) (hc : c ≠ 0) :
    ∃ n t k : ℤ, (c + 5*k*t*(c-t*(a+n*c))).natAbs < c.natAbs := by
  rcases hc.lt_or_gt with hn|hp
  · have hh : (-a)*(-d)-(-b)*(-c) = 1 := by simpa
    have ha' : -a ≡ 1 [ZMOD 5] ∨ -a ≡ -1 [ZMOD 5] := by
      rcases ha with h₁|h₁
      · exact Or.inr h₁.neg
      · exact Or.inl (by simpa using h₁.neg)
    obtain ⟨n,t,k,hk⟩ := reduce_five_pos hh ha' (dvd_neg.mpr h5) (neg_pos.mpr hn)
    refine ⟨n,t,k,?_⟩
    rw [show -c+5*k*t*(-c-t*(-a+n*(-c))) = -(c+5*k*t*(c-t*(a+n*c))) by ring,
      Int.natAbs_neg, Int.natAbs_neg] at hk
    exact hk
  · exact reduce_five_pos h ha h5 hp

lemma unimodular_pos {a b c d : ℤ} (h : a*d-b*c = 1) {z : ℂ} (hz : 0 < z.im) :
    0 < (((a*z+b)/(c*z+d) : ℂ)).im := by
  have hv : ((a:ℂ)*z+b).im * ((c:ℂ)*z+d).re -
      ((a:ℂ)*z+b).re * ((c:ℂ)*z+d).im = z.im := by
    have hr : (a:ℝ)*d-b*c = 1 := by exact_mod_cast h
    simp only [add_im, add_re, mul_im, mul_re, intCast_im, intCast_re]
    linear_combination z.im*hr
  have hn : (c:ℂ)*z+d ≠ 0 := by
    intro he
    rw [he] at hv
    simp at hv
    linarith
  rw [div_im, ← sub_div, hv]
  exact div_pos hz (normSq_pos.mpr hn)

lemma upper_unimodular {a b d : ℤ} (h : a*d = 1) (z : ℂ) :
    ((a:ℂ)*z+b)/d = z+((b*d:ℤ):ℂ) := by
  have h₁ : a = 1 ∨ a = -1 := Int.isUnit_iff.mp ⟨⟨a,d,h,(mul_comm _ _).trans h⟩,rfl⟩
  rcases h₁ with rfl|rfl
  · have hd : d = 1 := by simpa using h
    simp [hd]
  · have hd : d = -1 := by linarith
    simp [hd]
    ring

section Congruence

variable {D : ℂ → ℂ → ℂ}
  (hs : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D (-1/z) (-1/w) = -D z w)
  (ht : ∀ z w : ℂ, ∀ m n : ℤ, 5 ∣ m-n →
    D (z+m) (w+n) = qParam 60 ((11*m-n:ℤ):ℂ) * D z w)

include hs ht

lemma conjugate_five {z x y : ℂ} (hz : 0 < z.im) (hw : 0 < (x/y).im)
    (n t k : ℤ) :
    D z ((x+5*k*(1-n*t)*(y-t*(x+n*y)))/(y+5*k*t*(y-t*(x+n*y)))) =
      qParam 60 ((120-5*k : ℤ):ℂ) * D z (x/y) := by
  have h₀ : 0 < (z/1).im ∧ 0 < (x/y).im ∧
      D (z/1) (x/y) = qParam 60 ((0:ℤ):ℂ) * D z (x/y) := by
    simp [hz, hw, qParam]
  have h₁ := pair_step hs ht h₀ n n (by simp)
  have h₂ := pair_step hs ht h₁ t t (by simp)
  have h₃ := pair_step hs ht h₂ 0 (5*k) (by simp)
  have h₄ := pair_step hs ht h₃ (-t) (-t) (by simp)
  have h₅ := pair_shift ht h₄ (-n) (-n) (by simp)
  have he := h₅.2.2
  push_cast at he ⊢
  ring_nf at he ⊢
  simpa using he

omit hs ht in
lemma cancel_phase {x y : ℂ} {j k : ℤ}
    (h : qParam 60 (j:ℂ) * x = qParam 60 (k:ℂ) * y) :
    x = qParam 60 ((k-j:ℤ):ℂ) * y := by
  have hn : qParam 60 (j:ℂ) ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [h, ← mul_assoc, ← phase_add, Int.cast_sub, add_sub_cancel]

lemma principal_five {a b c d : ℤ} (h : a*d-b*c = 1)
    (ha : a ≡ 1 [ZMOD 5] ∨ a ≡ -1 [ZMOD 5]) (hb : 5 ∣ b) (hc : 5 ∣ c) :
    ∃ j : ℤ, ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      D z ((a*w+b)/(c*w+d)) = qParam 60 (j:ℂ) * D z w := by
  induction hN : c.natAbs using Nat.strong_induction_on generalizing a b c d with | h N ih =>
  by_cases h0 : c = 0
  · subst c
    have hu : a*d = 1 := by simpa using h
    refine ⟨11*0-b*d, fun z w _ _ => ?_⟩
    rw [Int.cast_zero, zero_mul, zero_add, upper_unimodular hu]
    simpa only [Int.cast_zero, add_zero] using
      ht z w 0 (b*d) (by simpa using dvd_mul_of_dvd_left hb d)
  obtain ⟨n,t,k,hsmall⟩ := reduce_five h ha hc h0
  let A (x y : ℤ) := x + 5*k*(1-n*t)*(y-t*(x+n*y))
  let C (x y : ℤ) := y + 5*k*t*(y-t*(x+n*y))
  have hd' : A a c * C b d - A b d * C a c = 1 := by
    dsimp only [A, C]
    linear_combination h
  have ha' : A a c ≡ 1 [ZMOD 5] ∨ A a c ≡ -1 [ZMOD 5] := by
    have e : A a c ≡ a [ZMOD 5] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-k*(1-n*t)*(c-t*(a+n*c)), by dsimp [A]; ring⟩
    exact ha.imp (fun hh => e.trans hh) (fun hh => e.trans hh)
  have hb' : 5 ∣ A b d := dvd_add hb (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right 5 k) _) _)
  have hc' : 5 ∣ C a c := dvd_add hc (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right 5 k) _) _)
  rw [hN] at hsmall
  obtain ⟨j,hj⟩ := ih _ hsmall hd' ha' hb' hc' rfl
  refine ⟨j-(120-5*k), fun z w hz hw => ?_⟩
  apply cancel_phase
  rw [← conjugate_five hs ht hz (unimodular_pos h hw) n t k, ← hj z w hz hw]
  congr 2
  · dsimp only [A]
    push_cast
    ring
  · dsimp only [C]
    push_cast
    ring

lemma paired_upper {a b d p r s u : ℤ} (h : a*d = 1) (h' : p*u-r*s = 1)
    (ha : a ≡ p [ZMOD 5]) (hb : b ≡ r [ZMOD 5])
    (hc : 0 ≡ s [ZMOD 5]) (hd : d ≡ u [ZMOD 5]) :
    ∃ j : ℤ, ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      D ((a*z+b)/d) ((p*w+r)/(s*w+u)) = qParam 60 (j:ℂ) * D z w := by
  let n := b*d
  have h₁ : a = 1 ∨ a = -1 := Int.isUnit_iff.mp ⟨⟨a,d,h,(mul_comm _ _).trans h⟩,rfl⟩
  have h₂ : d*d = 1 := by rcases h₁ with rfl|rfl <;> nlinarith
  have h₃ : p-n*s ≡ 1 [ZMOD 5] ∨ p-n*s ≡ -1 [ZMOD 5] := by
    have h₀ : p-n*s ≡ a [ZMOD 5] := by simpa using ha.symm.sub (hc.symm.mul_left n)
    rcases h₁ with e|e
    · exact Or.inl (e ▸ h₀)
    · exact Or.inr (e ▸ h₀)
  have h₄ : 5 ∣ r-n*u := by
    have h₀ : r-n*u ≡ b-n*d [ZMOD 5] := hb.symm.sub (hd.symm.mul_left n)
    rw [show b-n*d = 0 by dsimp [n]; rw [mul_assoc,h₂]; ring] at h₀
    exact Int.modEq_zero_iff_dvd.mp h₀
  have hdet : (p-n*s)*u-(r-n*u)*s = 1 := by linear_combination h'
  obtain ⟨j,hj⟩ := principal_five hs ht hdet h₃ h₄ (Int.modEq_zero_iff_dvd.mp hc.symm)
  refine ⟨11*n-n+j,fun z w hz hw => ?_⟩
  have he : (p*w+r)/(s*w+u) = ((p-n*s:ℤ)*w+(r-n*u:ℤ))/(s*w+u) + n := by
    have ht' := (frac_translate (unimodular_pos hdet hw) n).1
    rw [← ht']
    congr 1
    push_cast
    ring
  rw [upper_unimodular h,he,ht z _ n n (by simp),hj z w hz hw,
    ← mul_assoc, ← phase_add, Int.cast_add]

lemma paired_unimodular {a b c d p r s u : ℤ} (h : a*d-b*c = 1) (h' : p*u-r*s = 1)
    (ha : a ≡ p [ZMOD 5]) (hb : b ≡ r [ZMOD 5])
    (hc : c ≡ s [ZMOD 5]) (hd : d ≡ u [ZMOD 5]) :
    ∃ j : ℤ, ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      D ((a*z+b)/(c*z+d)) ((p*w+r)/(s*w+u)) = qParam 60 (j:ℂ) * D z w := by
  induction hN : c.natAbs using Nat.strong_induction_on generalizing a b c d p r s u with | h N ih =>
  by_cases h0 : c = 0
  · subst c
    have h₁ : a*d = 1 := by simpa using h
    simpa only [Int.cast_zero, zero_mul, zero_add] using paired_upper hs ht h₁ h' ha hb hc hd
  let n := -(a/c)
  have hsmall : (a+n*c).natAbs < N := by
    rw [show a+n*c = a % c by rw [Int.emod_def]; dsimp [n]; ring, ← hN]
    have := Int.emod_lt a h0
    have := Int.emod_nonneg a h0
    omega
  have h₁ : -c*(b+n*d)-(-d)*(a+n*c) = 1 := by linear_combination h
  have h₂ : -s*(r+n*u)-(-u)*(p+n*s) = 1 := by linear_combination h'
  obtain ⟨j,hj⟩ := ih _ hsmall h₁ h₂ hc.neg hd.neg (ha.add (hc.mul_left n))
    (hb.add (hd.mul_left n)) rfl
  refine ⟨j-(30+(11*n-n+0)),fun z w hz hw => ?_⟩
  apply cancel_phase
  have h₃ := pair_step hs ht (V := D ((a*z+b)/(c*z+d)) ((p*w+r)/(s*w+u))) (k := 0)
    ⟨unimodular_pos h hz, unimodular_pos h' hw, by simp [qParam]⟩ n n (by simp)
  rw [← h₃.2.2, ← hj z w hz hw]
  congr 2 <;> push_cast <;> ring

end Congruence

/-! Exact radial transformation at an arbitrary rational cusp -/

lemma times_level (m : ℤ) : m ≡ 31*m [ZMOD 5] :=
  Int.modEq_iff_dvd.mpr ⟨6*m, by ring⟩

lemma cusp_fraction {a b c d : ℤ} (h : a*d-b*c = 1) (hc : (c:ℂ) ≠ 0)
    {y : ℝ} (hy : 0 < y) {z : ℂ}
    (hz : z = -(d:ℂ)/c+I/((c:ℂ)^2*y)) :
    (a*z+b)/(c*z+d) = (a:ℂ)/c + y*I := by
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hd : (a:ℂ)*d-b*c = 1 := by exact_mod_cast h
  have hh : (c:ℂ)*z+d = I/(c*y) := by rw [hz]; field_simp; ring
  rw [hh, div_eq_iff (div_ne_zero I_ne_zero (mul_ne_zero hc hy')), hz]
  field_simp
  linear_combination -y*c*hd - c*y*I_sq

section AtCusps

variable {D : ℂ → ℂ → ℂ}
  (ha : ∀ z w, D w z = -D z w)
  (hs : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D (-1/z) (-1/w) = -D z w)
  (ht : ∀ z w : ℂ, ∀ m n : ℤ, 5 ∣ m-n →
    D (z+m) (w+n) = qParam 60 ((11*m-n:ℤ):ℂ) * D z w)

include hs ht

lemma cusp_divisible {a b c d s : ℤ} (h : a*d-b*c = 1) (he : c = 31*s) :
    ∃ j : ℤ, ∀ z : ℂ, 0 < z.im →
      let v := (a*z+b)/(c*z+d)
      D v (31*v) = qParam 60 (j:ℂ) * D z (31*z) := by
  have h' : a*d-31*b*s = 1 := by rw [he] at h; linear_combination h
  have hc : c ≡ s [ZMOD 5] := he.symm ▸ (times_level s).symm
  obtain ⟨j,hj⟩ := paired_unimodular hs ht h h' (Int.ModEq.refl _) (times_level b)
    hc (Int.ModEq.refl _)
  refine ⟨j,fun z hz => ?_⟩
  have eq : 31*((a*z+b)/(c*z+d)) =
      (a*(31*z)+(31*b:ℤ))/(s*(31*z)+d) := by
    rw [he, ← mul_div_assoc]
    push_cast
    congr 1 <;> ring
  dsimp only
  rw [eq]
  exact hj z (31*z) hz (by simp [hz])

include ha in
lemma cusp_prime_to {a b c d : ℤ} (h : 31*a*d-b*c = 1) :
    ∃ j : ℤ, ∀ z : ℂ, 0 < z.im →
      let v := (a*(31*z)+b)/(c*(31*z)+(31*d:ℤ))
      D v (31*v) = qParam 60 (j:ℂ) * D z (31*z) := by
  have h' : a*(31*d)-b*c = 1 := by linear_combination h
  obtain ⟨j,hj⟩ := paired_unimodular hs ht h' h (times_level a) (Int.ModEq.refl _)
    (Int.ModEq.refl _) (times_level d).symm
  refine ⟨j+30,fun z hz => ?_⟩
  have eq : 31*((a*(31*z)+b)/(c*(31*z)+(31*d:ℤ))) =
      ((31*a:ℤ)*z+b)/(c*z+d) := by
    push_cast
    rw [show c*(31*z)+31*d = 31*(c*z+d) by ring,
      ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (31:ℂ) ≠ 0)]
    ring
  dsimp only
  rw [eq, hj (31*z) z (by simp [hz]) hz, ha z (31*z), Int.cast_add,
    Int.cast_ofNat, phase_add, phase30]
  ring

include ha in
lemma cusp_rule {a l : ℕ} (hl : 0 < l) (hp : a.Coprime l) :
    ∃ j : ℤ, ∃ x : ℝ, ∀ y : ℝ, 0 < y →
      let v := (a:ℂ)/l+y*I
      let w := (x:ℂ) + ofReal ((Nat.gcd l 31:ℝ)/(31*(l:ℝ)^2*y))*I
      D v (31*v) = qParam 60 (j:ℂ) * D w (31*w) := by
  have hl' : ((l:ℤ):ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  by_cases h : 31 ∣ l
  · obtain ⟨s,he⟩ := h
    have h₁ : (l:ℤ) = 31*s := by exact_mod_cast he
    have h₂ : l.gcd 31 = 31 := by rw [he, Nat.gcd_comm]; simp
    obtain ⟨d,b,hd⟩ := hp.isCoprime
    have hdet : (a:ℤ)*d-(-b)*l = 1 := by linear_combination hd
    obtain ⟨j,hj⟩ := cusp_divisible hs ht hdet h₁
    refine ⟨j, -(d:ℝ)/l, fun y hy => ?_⟩
    dsimp only
    rw [h₂]
    let w : ℂ := ofReal (-(d:ℝ)/l)+ofReal (31/(31*(l:ℝ)^2*y))*I
    have hw : 0 < w.im := by
      simp only [w,add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,zero_mul,add_zero,zero_add]
      positivity
    have hh := cusp_fraction hdet hl' hy (z := w) (by dsimp [w]; push_cast; ring)
    have hh' := hj w hw
    dsimp only at hh'
    rw [hh] at hh'
    simpa only [Int.cast_natCast, Nat.cast_one, Nat.cast_ofNat] using hh'
  · have h₁ := (show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr h
    have h₂ : l.gcd 31 = 1 := h₁.symm
    obtain ⟨d,b,hd⟩ := (Nat.coprime_mul_iff_left.mpr ⟨h₁,hp⟩).isCoprime
    push_cast at hd
    have hdet : 31*(a:ℤ)*d-(-b)*l = 1 := by linear_combination hd
    have hdet' : (a:ℤ)*(31*d)-(-b)*l = 1 := by linear_combination hdet
    obtain ⟨j,hj⟩ := cusp_prime_to ha hs ht hdet
    refine ⟨j, -(d:ℝ)/l, fun y hy => ?_⟩
    dsimp only
    rw [h₂]
    let w : ℂ := ofReal (-(d:ℝ)/l)+ofReal (1/(31*(l:ℝ)^2*y))*I
    have hw : 0 < w.im := by
      simp only [w,add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,zero_mul,add_zero,zero_add]
      positivity
    have hh := cusp_fraction hdet' hl' hy (z := 31*w) (by dsimp [w]; push_cast; ring)
    have hh' := hj w hw
    dsimp only at hh'
    rw [hh] at hh'
    simpa only [Int.cast_natCast, Nat.cast_one, Nat.cast_ofNat] using hh'

end AtCusps

/-! The uniform exponential bound for the classical side -/

lemma radial_phase (x : ℂ) (t n : ℝ) :
    qParam n (x + ofReal (t/(2*π))*I) = qParam n x * ↑(Real.exp (-t/n)) := by
  rw [phase_add]
  congr 1
  rw [qParam, ofReal_exp]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [show 2*(π:ℂ)*I*(t/(2*π)*I) = -t by
    have he : 2*(π:ℂ)*I*(t/(2*π)*I) = (2*(π:ℂ)*(t/(2*π)))*Complex.I^2 := by ring
    rw [he,I_sq]
    field_simp]

lemma remove_radial_factor {f : ℂ → ℂ} {a x u : ℂ} {t T : ℝ}
    (h : let z := a+ofReal (t/(2*π))*I
         let w := x+ofReal (T/(2*π))*I
         qParam 3 (-z)*f (qParam 1 z) = u*(qParam 3 (-w)*f (qParam 1 w))) :
    ↑(Real.exp (-T/3))*f (qParam 1 a * ↑(Real.exp (-t))) =
      (u*qParam 3 (a-x))*↑(Real.exp ((-1/3)*t))*
        f (qParam 1 x * ↑(Real.exp (-T))) := by
  let z := a+ofReal (t/(2*π))*I
  let w := x+ofReal (T/(2*π))*I
  have he : f (qParam 1 z) = u*qParam 3 (z + -w)*f (qParam 1 w) := by
    calc
      _ = qParam 3 z * (qParam 3 (-z)*f (qParam 1 z)) := by
        rw [← mul_assoc, ← phase_add, add_neg_cancel]
        simp [qParam]
      _ = _ := by
        dsimp only at h
        rw [show qParam 3 (-z)*f (qParam 1 z) = u*(qParam 3 (-w)*f (qParam 1 w)) from h,
          phase_add 3 z (-w)]
        ring
  have ez : z + -w = (a-x)+ofReal ((t-T)/(2*π))*I := by dsimp [z,w]; push_cast; ring
  rw [ez, radial_phase (a-x) (t-T) 3, show qParam 1 z = _ from radial_phase a t 1,
    show qParam 1 w = _ from radial_phase x T 1, div_one, div_one] at he
  have hr : (↑(Real.exp (-T/3)):ℂ)*↑(Real.exp (-(t-T)/3)) = ↑(Real.exp ((-1/3)*t)) := by
    rw [← ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [he, ← hr]
  ring

lemma radial_remainder {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (h0 : f 0 = 1)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {d e : ℝ} (he : 0 < e) (hed : e ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖a*↑(Real.exp ((-1/3)*h))*f (b*↑(Real.exp (-(d*h⁻¹)))) -
        a*↑(Real.exp ((-1/3)*h))‖ ≤ M*Real.exp (-e*h⁻¹) := by
  let M := ‖dslope f 0 0‖+1
  let v := fun h : ℝ => b * ↑(Real.exp (-(d*h⁻¹)))
  have hd := he.trans_le hed
  have ht : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (fun h : ℝ => Real.exp (-(d*h⁻¹))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hd)
    simpa only [v, Function.comp_apply, ofReal_zero,mul_zero] using ((continuous_ofReal.tendsto 0).comp hv).const_mul b
  have hM : ∀ᶠ x in 𝓝 (0:ℂ), ‖dslope f 0 x‖ < M :=
    (continuousAt_dslope_same.mpr hf).norm.eventually (gt_mem_nhds (lt_add_one _))
  have hm : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hm,?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually hM] with h hh hx
  have hp : 0 < h := hh
  have hv : f (v h)-1 = v h * dslope f 0 (v h) := by
    simpa only [sub_zero, smul_eq_mul, h0] using (sub_smul_dslope f 0 (v h)).symm
  have h₁ : ‖v h‖ ≤ Real.exp (-e*h⁻¹) := by
    dsimp only [v]
    rw [norm_mul,hb,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hed) (by positivity)
  have h₂ : ‖a*↑(Real.exp ((-1/3)*h))‖ ≤ 1 := by
    rw [norm_mul,ha,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_one_iff]
    linarith
  change ‖a*↑(Real.exp ((-1/3)*h))*f (v h) - a*↑(Real.exp ((-1/3)*h))‖ ≤ _
  rw [← mul_sub_one, hv, norm_mul, norm_mul (v h), mul_comm M]
  exact (mul_le_of_le_one_left (by positivity) h₂).trans
    (mul_le_mul h₁ hx.le (norm_nonneg _) (Real.exp_pos _).le)

lemma classical_at_cusp {f : ℂ → ℂ} {D : ℂ → ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (h0 : f 0 = 1)
    (ha : ∀ z w, D w z = -D z w)
    (hs : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D (-1/z) (-1/w) = -D z w)
    (ht : ∀ z w : ℂ, ∀ m n : ℤ, 5 ∣ m-n →
      D (z+m) (w+n) = qParam 60 ((11*m-n:ℤ):ℂ) * D z w)
    (hD : ∀ z, D z (31*z) = qParam 3 (-z) * f (qParam 1 z))
    {L : ℕ} (hl : 0 < L) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ L) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let q := ξ * (Real.exp (-h) : ℂ)
        let s := Real.exp (-(4 * Real.pi^2 * (Nat.gcd L 31 : ℝ)) / (93 * (L:ℝ)^2 * h))
        ‖(s : ℂ) * f q - a * (Real.exp ((-(1:ℝ)/3)*h) : ℂ)‖ ≤
          M * Real.exp (-((4*π^2/31)/(L:ℝ)^2) * h⁻¹) := by
  obtain ⟨b,_,hb,hb'⟩ := (Complex.isPrimitiveRoot_iff ξ L hl.ne').mp hξ
  obtain ⟨j,x,hj⟩ := cusp_rule ha hs ht hl hb
  let c : ℂ := (b:ℂ)/L
  let a := qParam 60 (j:ℂ) * qParam 3 (c-x)
  let e := (4*π^2/31)/(L:ℝ)^2
  let d := e*(L.gcd 31 : ℝ)
  have hc : qParam 1 c = ξ := by simpa [qParam, c] using hb'
  have hc' : c.im = 0 := by simp [c,div_im]
  have ha' : ‖a‖ = 1 := by simp [a,norm_qParam,hc']
  have hx : ‖qParam 1 x‖ = 1 := by simp [norm_qParam]
  have he : 0 < e := by dsimp [e]; positivity
  have hed : e ≤ d := le_mul_of_one_le_right he.le
    (by exact_mod_cast (Nat.gcd_pos_of_pos_left 31 hl))
  obtain ⟨M,hm,hest⟩ := radial_remainder hf h0 ha' hx he hed
  refine ⟨a,ha',M,hm,?_⟩
  filter_upwards [self_mem_nhdsWithin, hest] with h hh hest'
  have hp : 0 < h := hh
  have hu := hj (h/(2*π)) (by positivity)
  dsimp only at hu
  have ht' : (Nat.gcd L 31:ℝ)/(31*(L:ℝ)^2*(h/(2*π))) = d*h⁻¹/(2*π) := by
    dsimp [d,e]
    field_simp
    ring
  rw [ht', hD, hD] at hu
  have hw := remove_radial_factor (f := f) (a := c) (x := (x:ℂ))
    (t := h) (T := d*h⁻¹) (u := qParam 60 (j:ℂ)) hu
  rw [hc, show -(d*h⁻¹)/3 = -(4*π^2*(L.gcd 31:ℝ))/(93*(L:ℝ)^2*h) by
    dsimp [d,e]; ring] at hw
  dsimp only
  rw [hw]
  exact hest'

/-- This is the fourth hypothesis of the earlier reduction R2, proved
directly with the uniform rate 4π²/31. -/
lemma rr_cusp_estimate :
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L → ∀ ξ : ℂ, IsPrimitiveRoot ξ L →
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let q := ξ * (Real.exp (-h) : ℂ)
        let s := Real.exp (-(4 * Real.pi^2 * (Nat.gcd L 31 : ℝ)) / (93 * (L:ℝ)^2 * h))
        ‖(s : ℂ) * (rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
          q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1) -
          a * (Real.exp ((-(1:ℝ)/3)*h) : ℂ)‖ ≤ M * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹) := by
  obtain ⟨D,ha,hs,ht,hD⟩ := pair_rules
  let f (q : ℂ) := rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
    q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1
  have hf : DifferentiableAt ℂ f 0 :=
    (OMA.R_arxiv_2609_28509_R2.analytic_sums.2 0 (Metric.mem_ball_self one_pos)).differentiableAt
  have h0 : f 0 = 1 := by simp [f,OMA.R_arxiv_2609_28509_R2.at_zero_rr]
  exact ⟨4*π^2/31, by positivity, fun _ hl _ hξ =>
    classical_at_cusp hf h0 ha hs ht hD hl hξ⟩

end OMA.P_arxiv_2609_28509_R2_H4

theorem OMA.solution : OMA.R_arxiv_2609_28509_R2.H4 :=
  OMA.P_arxiv_2609_28509_R2_H4.rr_cusp_estimate
