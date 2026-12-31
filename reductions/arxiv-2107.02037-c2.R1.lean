import OMAStatements.S_arxiv_2107_02037_c2

-- Reduction arxiv-2107.02037-c2.R1 of The Hybrid Euler-Hadamard Product Formula for Dirichlet $L$-functions in $\mathbb{F}_q [T]$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2107_02037_c2_R1

open OMA.S_arxiv_2107_02037_c2 Polynomial Finset
open scoped Classical

/- Write a = |L|^(2k), t = 2k log |P_X|, r = 1 + floor(log₂ deg R)^2.
The first two estimates allow losses of D = 2^r. Cauchy-Schwarz then controls
the Taylor remainders of length 4r, even after weighting by a.
The third estimate tests the two weights against one power of t at a time.
Its tolerances telescope. The scale of the total L-moment need never be known.
Small total prime weight is handled directly by comparing pairs of characters. -/

private lemma exp_tail (m : ℕ) (t : ℝ) :
    |Real.exp t - ∑ i ∈ range m, t^i / (i.factorial : ℝ)| ≤
      Real.exp (2 * |t|) / 2^m := by
  have hs (z : ℝ) : HasSum (fun i : ℕ => z^i / (i.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have ht := (hasSum_nat_add_iff' m).mpr (hs t)
  have hh := (hasSum_nat_add_iff' m).mpr (hs (2 * |t|))
  have hl := hh.div_const ((2:ℝ)^m)
  have hbound (i : ℕ) :
      |t^(i+m) / ((i+m).factorial : ℝ)| ≤
        (2 * |t|)^(i+m) / ((i+m).factorial : ℝ) / (2:ℝ)^m := by
    rw [abs_div, abs_pow, Nat.abs_cast, mul_pow, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm _ ((2:ℝ)^m)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hh' : (Real.exp (2 * |t|) - ∑ i ∈ range m, (2 * |t|)^i / (i.factorial : ℝ)) / 2^m ≤
      Real.exp (2 * |t|) / 2^m := by
    gcongr
    exact sub_le_self _ (sum_nonneg fun _ _ => by positivity)
  rw [abs_le]
  constructor
  · rw [neg_le]
    exact le_trans (hasSum_le (fun i => (neg_le_abs _).trans (hbound i)) ht.neg hl) hh'
  · exact le_trans (hasSum_le (fun i => (le_abs_self _).trans (hbound i)) ht hl) hh'

private lemma taylor_size (m : ℕ) (t : ℝ) :
    |∑ i ∈ range m, t^i / (i.factorial : ℝ)| ≤ Real.exp |t| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_div, abs_pow, Nat.abs_cast] using Real.sum_le_exp_of_nonneg (abs_nonneg t) m


private lemma scaled_CS {ι : Type} (s : Finset ι) (a t : ι → ℝ)
    {D : ℝ} (hD : 1 ≤ D) (ha : ∀ i, 0 ≤ a i)
    (hE : (∑ i ∈ s, Real.exp (4 * |t i|)) ≤ D * (s.card : ℝ))
    (hL : (s.card : ℝ) * (∑ i ∈ s, (a i)^2) ≤ D * (∑ i ∈ s, a i)^2) :
    (∑ i ∈ s, a i * Real.exp (2 * |t i|)) ≤ D * ∑ i ∈ s, a i := by
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have h := sum_mul_sq_le_sq_mul_sq s a (fun i => Real.exp (2 * |t i|))
  have hsq (i : ι) : Real.exp (2 * |t i|) ^ 2 = Real.exp (4 * |t i|) := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  simp_rw [hsq] at h
  have hA := sum_nonneg (s := s) (fun i _ => ha i)
  have hpos : 0 ≤ ∑ i ∈ s, a i * Real.exp (2 * |t i|) :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (Real.exp_pos _).le
  rw [mul_self_le_mul_self_iff hpos (show 0 ≤ D * ∑ i ∈ s, a i by positivity), ← sq, ← sq]
  calc
    _ ≤ _ := h
    _ ≤ (∑ i ∈ s, (a i)^2) * (D * (s.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hE (sum_nonneg fun _ _ => sq_nonneg _)
    _ = D * ((s.card : ℝ) * ∑ i ∈ s, (a i)^2) := by ring
    _ ≤ D * (D * (∑ i ∈ s, a i)^2) := by gcongr
    _ = _ := by ring

private lemma prod_err (x y u v M N c : ℝ)
    (hx : |x| ≤ M) (hv : |v| ≤ N)
    (hu : |x-u| ≤ M / c) (hy : |y-v| ≤ N / c) :
    |x*y - u*v| ≤ 2*M*N/c := by
  calc
    _ ≤ |x*y - x*v| + |x*v - u*v| := abs_sub_le _ _ _
    _ = |x| * |y-v| + |x-u| * |v| := by rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
    _ ≤ M * (N/c) + M/c*N :=
      add_le_add (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
        (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
    _ = _ := by ring

private lemma cancel_poly (m : ℕ) (t : ℝ) :
    |1 - (∑ j ∈ range m, t^j / (j.factorial : ℝ)) *
          (∑ j ∈ range m, (-t)^j / (j.factorial : ℝ))| ≤
      2 * Real.exp (4 * |t|) / 2^m := by
  have h0 : 0 ≤ |t| := abs_nonneg _
  have h2 : |Real.exp t| ≤ Real.exp (2 * |t|) := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith [le_abs_self t]
  have h3 := taylor_size m (-t)
  rw [abs_neg] at h3
  have h4 := exp_tail m (-t)
  rw [abs_neg] at h4
  have h := prod_err _ (Real.exp (-t)) _ _ _ (Real.exp (2*|t|)) _
    h2 (h3.trans (Real.exp_le_exp.mpr (by linarith))) (exp_tail m t) h4
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_assoc, ← Real.exp_add,
    show 2 * |t| + 2 * |t| = 4 * |t| by ring] at h
  exact h


private lemma test_sum {ι : Type} (s : Finset ι) (a u : ι → ℝ) (v : ι → ℕ → ℝ)
    (m : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j < m,
      |(∑ i ∈ s, a i * v i j) * (∑ i ∈ s, u i) -
        (∑ i ∈ s, a i) * (∑ i ∈ s, u i * v i j)| ≤
          b / (j+1 : ℝ) - b / (j+2 : ℝ)) :
    |(∑ i ∈ s, a i * ∑ j ∈ range m, v i j) * (∑ i ∈ s, u i) -
      (∑ i ∈ s, a i) * (∑ i ∈ s, u i * ∑ j ∈ range m, v i j)| ≤ b := by
  have htel : (∑ j ∈ range m, (b / (j+1 : ℝ) - b / (j+2 : ℝ))) =
      b - b / (m+1 : ℝ) := by
    clear h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  have expand (f : ι → ℝ) :
      (∑ i ∈ s, f i * ∑ j ∈ range m, v i j) =
        ∑ j ∈ range m, ∑ i ∈ s, f i * v i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [expand a, expand u, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => h j (mem_range.mp hj)).trans ?_)
  rw [htel]
  exact sub_le_self _ (by positivity)


private lemma paired_sum {ι : Type} (s : Finset ι) (a t : ι → ℝ)
    (m : ℕ) (M : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hM : (∑ i ∈ s, a i * Real.exp (2 * |t i|)) ≤ M) :
    |∑ i ∈ s, a i * Real.exp (t i)| ≤ M ∧
    |∑ i ∈ s, a i * ∑ j ∈ range m, t i ^ j / (j.factorial : ℝ)| ≤ M ∧
    |(∑ i ∈ s, a i * Real.exp (t i)) -
      ∑ i ∈ s, a i * ∑ j ∈ range m, t i ^ j / (j.factorial : ℝ)| ≤ M / 2^m := by
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hM)
    intro i _
    rw [abs_mul, abs_of_nonneg (ha i), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [le_abs_self (t i), abs_nonneg (t i)])) (ha i)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hM)
    intro i _
    rw [abs_mul, abs_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_left ((taylor_size m (t i)).trans
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg (t i)]))) (ha i)
  · rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (div_le_div_of_nonneg_right hM (by positivity : 0 ≤ (2:ℝ)^m))
    rw [Finset.sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (ha i), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (exp_tail _ _) (ha i)

private lemma norm_poly {ι : Type} (s : Finset ι) (t : ι → ℝ)
    (m : ℕ) (D : ℝ) (hE : (∑ i ∈ s, Real.exp (4 * |t i|)) ≤ D * (s.card : ℝ)) :
    |(s.card : ℝ) - ∑ i ∈ s, (∑ j ∈ range m, t i ^ j / (j.factorial : ℝ)) *
          (∑ j ∈ range m, (-t i) ^ j / (j.factorial : ℝ))| ≤
        2 * (D * (s.card : ℝ)) / 2^m := by
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (2:ℝ)^m)
  rw [Finset.mul_sum, Finset.sum_div] at he
  have ht := (sum_le_sum (s := s) (fun i _ => cancel_poly m (t i))).trans he
  have h := (abs_sum_le_sum_abs _ _).trans ht
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] using h


private lemma combine_errors {B Z U V C N A D δ : ℝ}
    (hD : 1 ≤ D) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (h₁ : |N - C| ≤ 2 * (D * N) / D^4)
    (h₂ : |V * U - A * C| ≤ δ * N * A)
    (h₃ : |B * Z - U * V| ≤ 2 * (D * N) * (D * A) / D^4) :
    |N * A - B * Z| ≤ (δ + 4 / D^2) * (N * A) := by
  have hp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have h₄ : |N * A - A * C| ≤ 2 * (D * N) / D^4 * A := by
    rw [mul_comm A C, ← sub_mul, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right h₁ hA
  rw [mul_comm V U, abs_sub_comm] at h₂
  rw [abs_sub_comm] at h₃
  apply (abs_sub_le _ (A*C) _).trans
  apply le_trans (add_le_add h₄ ((abs_sub_le _ (U*V) _).trans (add_le_add h₂ h₃)))
  calc
    _ ≤ 2 * (D * N) / D^4 * A * D +
          (δ * N * A + 2 * (D * N) * (D * A) / D^4) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hD) le_rfl
    _ = _ := by field_simp; ring

private lemma split_estimate {ι : Type} (s : Finset ι) (a t : ι → ℝ)
    (r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ha : ∀ i, 0 ≤ a i)
    (hE : (∑ i ∈ s, Real.exp (4 * |t i|)) ≤ 2^r * (s.card : ℝ))
    (hL : (s.card : ℝ) * (∑ i ∈ s, (a i)^2) ≤ 2^r * (∑ i ∈ s, a i)^2)
    (hT : let m := 4*r
          let u := fun i => ∑ j ∈ range m, t i ^ j / (j.factorial : ℝ)
          ∀ j < m,
            let v := fun i => (-t i)^j / (j.factorial : ℝ)
            let b := δ * (s.card : ℝ) * ∑ i ∈ s, a i
            |(∑ i ∈ s, a i * v i) * (∑ i ∈ s, u i) -
              (∑ i ∈ s, a i) * (∑ i ∈ s, u i * v i)| ≤
              b / (j+1 : ℝ) - b / (j+2 : ℝ)) :
    |(s.card : ℝ) * (∑ i ∈ s, a i) -
      (∑ i ∈ s, Real.exp (t i)) * (∑ i ∈ s, a i * Real.exp (-t i))| ≤
    (δ + 4 / ((2:ℝ)^r)^2) * ((s.card : ℝ) * ∑ i ∈ s, a i) := by
  let D := (2:ℝ)^r
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hA := sum_nonneg (s := s) (fun i _ => ha i)
  have hcs := scaled_CS s a t hD ha hE hL
  have h0 : (∑ i ∈ s, 1 * Real.exp (2 * |t i|)) ≤ D * (s.card : ℝ) := by
    simp only [one_mul]
    exact (sum_le_sum fun i _ => Real.exp_le_exp.mpr
      (by linarith [abs_nonneg (t i)] : 2 * |t i| ≤ 4 * |t i|)).trans hE
  have hp := paired_sum s (fun _ => 1) t (4*r) _ (fun _ => by norm_num) h0
  simp only [one_mul] at hp
  have hn := paired_sum s a (fun i => -t i) (4*r) (D * ∑ i ∈ s, a i) ha
    (by simpa only [abs_neg] using hcs)
  have hprod := prod_err _ _ _ _ _ _ _ hp.1 hn.2.1 hp.2.2 hn.2.2
  have hc := norm_poly s t (4*r) D hE
  have hpow : (2:ℝ)^(4*r) = D^4 := by rw [Nat.mul_comm, pow_mul]
  rw [hpow] at hprod hc
  have hmain := test_sum s a (fun i => ∑ j ∈ range (4*r), t i ^ j / (j.factorial : ℝ))
    (fun i j => (-t i)^j / (j.factorial : ℝ)) (4*r)
    (δ * (s.card : ℝ) * ∑ i ∈ s, a i) (by positivity) hT
  exact combine_errors hD (by positivity) hA hc hmain hprod


private lemma narrow_split {ι : Type} (s : Finset ι) (a t : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {ε : ℝ} (he : 0 < ε)
    (ht : ∀ i, 2 * |t i| ≤ Real.log (1+ε)) :
    |(s.card : ℝ) * (∑ i ∈ s, a i) -
      (∑ i ∈ s, Real.exp (t i)) * (∑ i ∈ s, a i * Real.exp (-t i))| ≤
      ε * ((∑ i ∈ s, Real.exp (t i)) * (∑ i ∈ s, a i * Real.exp (-t i))) := by
  have hp (i j : ι) : Real.exp (t i - t j) ≤ 1 + ε := by
    have h : t i - t j ≤ Real.log (1+ε) := by
      linarith [ht i, ht j, le_abs_self (t i), neg_le_abs (t j)]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by positivity))
  have hm (i j : ι) : |1 - Real.exp (t i - t j)| ≤ ε * Real.exp (t i - t j) := by
    have h := mul_le_mul_of_nonneg_right (hp j i) (Real.exp_pos (t i - t j)).le
    rw [← Real.exp_add, show t j - t i + (t i - t j) = 0 by ring, Real.exp_zero] at h
    rw [abs_le]
    constructor
    · rcases le_total (Real.exp (t i - t j)) 1 with h' | h'
      · linarith [mul_pos he (Real.exp_pos (t i - t j))]
      · nlinarith [hp i j]
    · linarith
  have hpair (i j : ι) :
      |a j - Real.exp (t i) * (a j * Real.exp (-t j))| ≤
        ε * (Real.exp (t i) * (a j * Real.exp (-t j))) := by
    rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg,
        ← mul_one_sub, abs_mul, abs_of_nonneg (ha j), mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hm i j) (ha j)
  have hcard : (s.card : ℝ) * (∑ j ∈ s, a j) = ∑ _i ∈ s, ∑ j ∈ s, a j := by
    rw [sum_const, nsmul_eq_mul]
  rw [hcard, Finset.sum_mul, ← sum_sub_distrib, Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← sum_sub_distrib, Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hpair i j)


-- Exponential moment bound for the short prime sum. No L-values enter.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 0 < k →
    ∃ N : ℕ, ∀ (x : ℕ) (R : K[X]), R.Monic → N ≤ x →
      (Fintype.card K : ℝ) ^ x ≤ (R.natDegree : ℝ) → 0 < phiStar R →
      let I := {χ : DirichletChar R // IsPrimitive χ}
      let t := fun χ : I => ((2*k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖
      (∑ᶠ χ : I, Real.exp (4 * |t χ|)) ≤
        (2 : ℝ) ^ ((Nat.log 2 R.natDegree)^2 + 1) * (phiStar R : ℝ)

-- A bound on concentration, with no cutoff or Euler factor.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 0 < k →
    ∃ N : ℕ, ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
      let I := {χ : DirichletChar R // IsPrimitive χ}
      let a := fun χ : I => ‖Lhalf χ.1‖ ^ (2*k)
      (phiStar R : ℝ) * (∑ᶠ χ : I, (a χ)^2) ≤
        (2 : ℝ) ^ ((Nat.log 2 R.natDegree)^2 + 1) * (∑ᶠ χ : I, a χ)^2

-- Compare individual polynomial tests. Each twist in u*v has degree at most 2*m*x.
-- Only the case of appreciable total prime weight is needed.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 0 < k → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ (x : ℕ) (R : K[X]), R.Monic → N ≤ x →
      (Fintype.card K : ℝ) ^ x ≤ (R.natDegree : ℝ) → 0 < phiStar R →
      δ < (4 * (k : ℝ)) *
        (∑ d ∈ Icc 1 x, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          ∑ j ∈ Icc 1 (x/d), (if P ∣ R then (0 : ℝ) else 1) /
            (j * Real.sqrt (Fintype.card K) ^ (j*d))) →
      let I := {χ : DirichletChar R // IsPrimitive χ}
      let a := fun χ : I => ‖Lhalf χ.1‖ ^ (2*k)
      let t := fun χ : I => ((2*k : ℕ) : ℝ) * (∑ d ∈ Icc 1 x, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          ∑ j ∈ Icc 1 (x/d), χ.1 (AdjoinRoot.mk R P) ^ j /
            ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j*d))).re
      let m := 4 * ((Nat.log 2 R.natDegree)^2 + 1)
      let u := fun χ : I => ∑ i ∈ range m, (t χ)^i / (i.factorial : ℝ)
      ∀ j : ℕ, 0 < j → j < m →
        let v := fun χ : I => (-t χ)^j / (j.factorial : ℝ)
        let b := δ * (phiStar R : ℝ) * (∑ᶠ χ : I, a χ)
        |(∑ᶠ χ : I, a χ * v χ) * (∑ᶠ χ : I, u χ) -
          (∑ᶠ χ : I, a χ) * (∑ᶠ χ : I, u χ * v χ)| ≤
          b / (j+1 : ℝ) - b / (j+2 : ℝ)

variable {K : Type} [Field K] [Fintype K] {R : K[X]}

private lemma px_ne (x : ℕ) (χ : DirichletChar R) : PX x χ ≠ 0 :=
  Complex.exp_ne_zero _

omit [Fintype K] in
private lemma finite_chars (h : 0 < phiStar R) :
    Finite {χ : DirichletChar R // IsPrimitive χ} :=
  Nat.finite_of_card_ne_zero h.ne'

omit [Fintype K] in
private lemma avg_prim (f : DirichletChar R → ℝ) [Fintype {χ : DirichletChar R // IsPrimitive χ}] :
    (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), f χ) =
    ∑ χ : {χ : DirichletChar R // IsPrimitive χ}, f χ.1 := by
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]


private lemma char_norm_one (hR : R.Monic) (χ : DirichletChar R) (A : K[X]) :
    ‖χ (AdjoinRoot.mk R A)‖ ≤ 1 := by
  have : Module.Finite K (AdjoinRoot R) := hR.finite_adjoinRoot
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  by_cases h : IsUnit (AdjoinRoot.mk R A)
  · obtain ⟨u, hu⟩ := h
    rw [← hu]
    let n := Nat.card (AdjoinRoot R)ˣ
    have hn : 0 < n := Nat.card_pos
    have hv : (u : AdjoinRoot R) ^ n = 1 := by
      dsimp [n]
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
    by_contra! hgt
    have hh := one_lt_pow₀ hgt hn.ne'
    rw [← norm_pow, ← map_pow, hv, map_one, norm_one] at hh
    exact lt_irrefl _ hh
  · simp [χ.map_nonunit h]

omit [Fintype K] in
private lemma char_vanish (χ : DirichletChar R) (P : K[X]) (hp : Irreducible P)
    (h : P ∣ R) : χ (AdjoinRoot.mk R P) = 0 := by
  apply χ.map_nonunit
  intro hu
  obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective u
  have hv : R ∣ 1 - P * Q := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_one, map_mul, ← hu, sub_self]
  apply hp.1
  rw [isUnit_iff_dvd_one]
  exact (dvd_sub_left (dvd_mul_right P Q)).mp (h.trans hv)


private lemma prime_mass (hR : R.Monic) (χ : DirichletChar R) (x : ℕ) :
    |Real.log ‖PX x χ‖| ≤
    (∑ d ∈ Icc 1 x, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
      ∑ j ∈ Icc 1 (x/d), (if P ∣ R then (0 : ℝ) else 1) /
        (j * Real.sqrt (Fintype.card K) ^ (j*d))) := by
  unfold PX
  rw [Complex.norm_exp, Real.log_exp]
  refine (Complex.abs_re_le_norm _).trans ?_
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d _ => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun P hp => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun j hj => ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs with h
  · rw [char_vanish χ P (mem_filter.mp hp).2 h, norm_zero,
      zero_pow (by have := (mem_Icc.mp hj).1; omega)]
  · exact pow_le_one₀ (norm_nonneg _) (char_norm_one hR χ P)


private lemma normalize_split (N A B Z ε : ℝ) (hn : 0 < N)
    (h : |N*A - B*Z| ≤ ε * (B*Z)) :
    |A / N - B / N * (Z / N)| ≤ ε * (B / N * (Z / N)) := by
  rw [div_mul_div_comm, show A / N = N * A / (N * N) by field_simp,
      ← sub_div, abs_div, abs_of_pos (mul_pos hn hn), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma relative_split (A B ε η : ℝ) (he : 0 < ε) (ha : 0 ≤ A)
    (hη : η ≤ ε/(1+ε)) (h : |A-B| ≤ η*A) : |A-B| ≤ ε*B := by
  have hq : (1+ε)*|A-B| ≤ ε*A := by
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < 1+ε)).mp
    exact h.trans ((mul_le_mul_of_nonneg_right hη ha).trans_eq (by ring))
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (A-B)) he.le]

private lemma recover_moments (k x : ℕ) {ε : ℝ} (h : 0 < phiStar R)
    [Fintype {χ : DirichletChar R // IsPrimitive χ}]
    (hraw :
      let I := {χ : DirichletChar R // IsPrimitive χ}
      let a := fun χ : I => ‖Lhalf χ.1‖ ^ (2*k)
      let t := fun χ : I => ((2*k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖
      |(phiStar R : ℝ) * (∑ i : I, a i) -
        (∑ i : I, Real.exp (t i)) * (∑ i : I, a i * Real.exp (-t i))| ≤
        ε * ((∑ i : I, Real.exp (t i)) * (∑ i : I, a i * Real.exp (-t i)))) :
    |moment k R - momentP k x R * momentZ k x R| ≤ ε * (momentP k x R * momentZ k x R) := by
  have ht (χ : {χ : DirichletChar R // IsPrimitive χ}) :
      Real.exp (((2*k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖) = ‖PX x χ.1‖ ^ (2*k) := by
    rw [Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr (px_ne _ _))]
  dsimp only at hraw
  simp_rw [Real.exp_neg, ht, ← div_eq_mul_inv, ← div_pow, ← norm_div] at hraw
  unfold moment momentP momentZ
  rw [avg_prim, avg_prim, avg_prim]
  exact normalize_split _ _ _ _ _ (by positivity) hraw

private lemma scale_cutoff (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ Nat.log 2 d →
      (4:ℝ) / ((2:ℝ)^((Nat.log 2 d)^2 + 1))^2 ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨n, fun d hd => ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ he, ← pow_mul]
  exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.log 2 d)]))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2107_02037_c2.main := by
  intro h₁ h₂ h₃ F _ _ k ε he
  by_cases hk : k = 0
  · subst k
    refine ⟨0, fun x Q _ _ _ hp => ?_⟩
    let := finite_chars hp
    let := Fintype.ofFinite {χ : DirichletChar Q // IsPrimitive χ}
    apply recover_moments 0 x hp
    have hn : (phiStar Q : ℝ) =
        ((univ : Finset {χ : DirichletChar Q // IsPrimitive χ}).card : ℝ) := by
      rw [card_univ, ← Nat.card_eq_fintype_card]
      rfl
    rw [hn]
    apply narrow_split univ _ _ (fun i => by positivity) he
    intro i
    simpa using (Real.log_nonneg (show 1 ≤ 1+ε by linarith))
  have hk' := Nat.pos_of_ne_zero hk
  let δ := min (Real.log (1+ε)) (ε / (1+ε) / 2)
  have hd : 0 < δ := lt_min (Real.log_pos (by linarith)) (by positivity)
  obtain ⟨n₁, hE⟩ := h₁ F k hk'
  obtain ⟨n₂, hL⟩ := h₂ F k hk'
  obtain ⟨n₃, hT⟩ := h₃ F k hk' δ hd
  obtain ⟨n₄, hn⟩ := scale_cutoff δ hd
  refine ⟨n₁+n₂+n₃+n₄, ?_⟩
  intro x Q hQ hx hq hp
  have hxd : x ≤ Nat.log 2 Q.natDegree := by
    apply Nat.le_log_of_pow_le (by decide)
    have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq' : Fintype.card F ^ x ≤ Q.natDegree := by exact_mod_cast hq
    exact (Nat.pow_le_pow_left hF x).trans hq'
  let I := {χ : DirichletChar Q // IsPrimitive χ}
  let := finite_chars hp
  let := Fintype.ofFinite I
  let a := fun χ : I => ‖Lhalf χ.1‖ ^ (2*k)
  let t := fun χ : I => ((2*k : ℕ) : ℝ) * Real.log ‖PX x χ.1‖
  let r := (Nat.log 2 Q.natDegree)^2 + 1
  have hcard : (phiStar Q : ℝ) = ((univ : Finset I).card : ℝ) := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have ha (i : I) : 0 ≤ a i := by unfold a; positivity
  apply recover_moments k x hp
  dsimp only
  rw [hcard]
  let M := (∑ d ∈ Icc 1 x, ∑ P ∈ (monicOfDegree F d).filter Irreducible,
      ∑ j ∈ Icc 1 (x/d), (if P ∣ Q then (0 : ℝ) else 1) /
        (j * Real.sqrt (Fintype.card F) ^ (j*d)))
  by_cases hm : 4 * (k : ℝ) * M ≤ δ
  · apply narrow_split univ a t ha he
    intro χ
    have hχ : |Real.log ‖PX x χ.1‖| ≤ M := prime_mass hQ χ.1 x
    have hδ : δ ≤ Real.log (1+ε) := min_le_left _ _
    dsimp only [t]
    rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hχ (Nat.cast_nonneg (α := ℝ) k)]
  have hA : 0 ≤ ∑ i : I, a i := sum_nonneg fun i _ => ha i
  have hsmall : δ + 4 / ((2:ℝ)^r)^2 ≤ ε/(1+ε) := by
    have hδ : δ ≤ ε/(1+ε)/2 := min_le_right _ _
    have hu : 4 / ((2:ℝ)^r)^2 ≤ δ := hn Q.natDegree (by omega)
    linarith
  apply relative_split _ _ _ _ he (mul_nonneg (Nat.cast_nonneg _) hA) hsmall
  apply split_estimate univ a t r δ hd.le ha
  · have H := hE x Q hQ (by omega) hq hp
    dsimp only at H
    rw [finsum_eq_sum_of_fintype, hcard] at H
    exact H
  · have H := hL Q hQ (by have := Nat.log_le_self 2 Q.natDegree; omega) hp
    dsimp only at H
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hcard] at H
    exact H
  · intro m u j hj
    by_cases hj0 : j = 0
    · subst j
      dsimp only
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, sub_self, abs_zero]
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      norm_num
    have H := hT x Q hQ (by omega) hq hp (lt_of_not_ge hm) j (Nat.pos_of_ne_zero hj0) hj
    dsimp only at H
    simp only [finsum_eq_sum_of_fintype, hcard] at H
    dsimp only [u, m, a, t, r, PX]
    simp only [Complex.norm_exp, Real.log_exp]
    exact H

end OMA.R_arxiv_2107_02037_c2_R1
