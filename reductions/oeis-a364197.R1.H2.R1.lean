import OMAReductions.R_oeis_a364197_R1

-- Reduction oeis-a364197.R1.H2.R1 of step oeis-a364197.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A364197
-- Uses the reverse comparison and the escape law of @Qwert-ly (R1).

/-!
# Testing record jumps by the area under sparsely sampled maxima

At indices 9k³ the predicted height is 3k. Keep just the largest height
seen by each of these times. Two one-sided estimates of the sum of these
samples suffice. The tests use the ordinary recurrence on an infinite
sequence, without an out-of-range default.

The proof first recovers pointwise upper bounds by forward differences
of the area. Monotonicity then fills in all intervening times. The reverse
bound in R1 supplies the lower estimate. If the formal table ever makes
an invalid lookup, the escape law instead disposes of the jump count.
-/

namespace OMA.R_oeis_a364197_R1_H2_R1
open OMA.S_oeis_a364197 Filter Finset Asymptotics
open OMA.R_oeis_a364197_R1 (root_cube root_top root_nonneg root_mono root_nonzero
  cubing safe_lookup overflow escape reverse_bound zero_value sparse_of_asymptotic)

def H1 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 0 → (∀ i, b i ^ 2 ≤ 2*i) →
    (∀ i, b (i+1) = b (Nat.dist i (b i ^ 2)) + 1) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (3-ε) * (n:ℝ)^2 ≤
        2 * ∑ k ∈ range n, (((range (9*k^3+1)).sup b : ℕ) : ℝ)

def H2 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 0 → (∀ i, b i ^ 2 ≤ 2*i) →
    (∀ i, b (i+1) = b (Nat.dist i (b i ^ 2)) + 1) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 * (∑ k ∈ range n, (((range (9*k^3+1)).sup b : ℕ) : ℝ)) ≤
        (3+ε) * (n:ℝ)^2

lemma difference (b : ℕ → ℝ) (hb : Monotone b) (n k : ℕ) :
    (k:ℝ)*b n ≤ (∑ j ∈ range (n+k), b j) - ∑ j ∈ range n, b j := by
  rw [sum_range_add, add_sub_cancel_left]
  simpa using sum_le_sum (s := range k) (f := fun _ => b n)
    (g := fun i => b (n+i)) (fun i _ => hb (Nat.le_add_right n i))

lemma slope {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (lo : d*x ≤ y) (hi : y ≤ 2*d*x) (small : y ≤ x)
    (cost : 2*y*z ≤ (3+d^2)*(x+y)^2 - (3-d^2)*x^2) : z ≤ (3+6*d)*x := by
  have e₁ := mul_le_mul_of_nonneg_left (show (x+y)^2 ≤ 4*x^2 by nlinarith) (sq_nonneg d)
  have e₂ := mul_le_mul_of_nonneg_left lo (mul_nonneg hd.le hx)
  have e₃ := mul_le_mul_of_nonneg_right hi hy.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*y by positivity)
  nlinarith only [e₁, e₂, e₃, cost, mul_nonneg (mul_nonneg hd.le hx) hy.le]

lemma sample_bound (b : ℕ → ℝ) (hb : Monotone b)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (low : ∀ᶠ n : ℕ in atTop, (3-d^2)*(n:ℝ)^2 ≤ 2 * ∑ i ∈ range n, b i)
    (high : ∀ᶠ n : ℕ in atTop, 2 * (∑ i ∈ range n, b i) ≤ (3+d^2)*(n:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, b n ≤ (3+6*d)*(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 high
  filter_upwards [low, eventually_ge_atTop N, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/d))] with n hl hn hx
  let k := ⌊d*(n:ℝ)⌋₊ + 1
  have ha : 1 ≤ d*n := by linarith [(div_le_iff₀ hd).mp hx]
  have hk : d*n < (k:ℝ) := by simpa [k] using Nat.lt_floor_add_one (d*(n:ℝ))
  have hb' : (k:ℝ) ≤ 2*d*n := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ d*(n:ℝ) by linarith)]
  refine slope (by positivity) (by linarith) hd hk.le hb' ?_ ?_
  · nlinarith [show 0 ≤ (n:ℝ) by positivity]
  · have hu := hN (n+k) (by omega)
    rw [Nat.cast_add] at hu
    linarith [difference b hb n k]

lemma control (hl : H1) (hu : H2) (hs : OMA.R_oeis_a364197_R1.H1)
    {R : ℕ → ℝ} (hr : ∀ i : ℕ, R i ^ 3 = 3 * i) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℝ, 0 ≤ L ∧ L+1 ≤ η * R n ∧
      ∀ i ≤ n, (a i : ℝ) ≤ R i + L := by
  let d := min (η/4) (1/2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := min_le_right _ _
  have hd'' : 4*d ≤ η := by linarith [show d ≤ η/4 from min_le_left _ _]
  let b := fun k : ℕ => (((range (9*k^3+1)).sup a : ℕ) : ℝ)
  have hb : Monotone b := by
    intro x y h
    have hxy : 9*x^3+1 ≤ 9*y^3+1 := by gcongr
    unfold b
    exact_mod_cast (Finset.sup_mono (f := a) (range_mono hxy))
  have recu := fun i => safe_lookup (hs i)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sample_bound b hb hd hd'
    (hl a zero_value hs recu _ (pow_pos hd 2)) (hu a zero_value hs recu _ (pow_pos hd 2)))
  let C : ℝ := (3+6*d)*((N:ℝ)+1)
  filter_upwards [(root_top hr).eventually (eventually_ge_atTop ((C+1)/(2*d)))] with n hn
  have hC : C + 1 ≤ 2*d*R n := by
    linarith [(div_le_iff₀ (show 0 < 2*d by positivity)).mp hn]
  have rn := root_nonneg hr n
  refine ⟨2*d*R n + C, by unfold C; positivity, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hd'' rn]
  intro i hi
  let k := N + ⌊R i / 3⌋₊ + 1
  have ri := root_nonneg hr i
  have lk : R i ≤ 3*(k:ℝ) := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    linarith [Nat.lt_floor_add_one (R i/3), show 0 ≤ (N:ℝ) by positivity]
  have uk : (k:ℝ) ≤ N + R i / 3 + 1 := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ R i / 3 by positivity)]
  have hix : i ≤ 9*k^3 := by
    have h := cubing.monotone lk
    rw [hr] at h
    exact_mod_cast (show (i:ℝ) ≤ 9*(k:ℝ)^3 by linarith)
  have ham : (a i:ℝ) ≤ b k := by
    have hmem : i ∈ range (9*k^3+1) := mem_range.mpr (by omega)
    unfold b
    exact_mod_cast (Finset.le_sup (f := a) hmem)
  have hmul := mul_le_mul_of_nonneg_left uk (show 0 ≤ 3+6*d by positivity)
  unfold C
  linarith [hN k (by unfold k; omega), mul_le_mul_of_nonneg_left (root_mono hr hi) hd.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e498e5ca764efb2e3f4c4499d6f12aaa1ee6bca3/reductions/oeis-a364197.R1.lean#L321-L351
-- Credit: @Qwert-ly. Adapt the end of forward to the area estimate.
lemma from_area (hlow : H1) (hup : H2) (hs : OMA.R_oeis_a364197_R1.H1)
    {R : ℕ → ℝ} (hR : ∀ n : ℕ, R n ^ 3 = 3 * n) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) R := by
  apply (isEquivalent_iff_tendsto_one (root_nonzero hR)).2
  apply Metric.tendsto_nhds.2
  intro ε he
  let δ := min (ε / 3) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_right _ _
  have hd'' : 2 * δ < ε := by linarith [show δ ≤ ε / 3 from min_le_left _ _]
  filter_upwards [control hlow hup hs hR (show 0 < δ^2 / 8 by positivity),
    (root_top hR).eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨L,hl,hsmall,hupper⟩ := hn
  have hu := hupper n le_rfl
  have hrev := reverse_bound hR hs hd hd' hl n hupper
  have herr : 8*(L+1)/δ ≤ δ * R n := by
    apply (div_le_iff₀ hd).2
    linarith
  have herr' : L ≤ δ * R n := by
    have hsq : δ ^ 2 / 8 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hsq hr.le]
  have hlow : (1-2*δ) * R n ≤ (a n : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+δ by positivity)
    nlinarith [show 0 ≤ δ^2 * R n by positivity]
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hr]
    change _ < (a n : ℝ)
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
    change (a n : ℝ) < _
    nlinarith

lemma escape_sparse (h : ¬ OMA.R_oeis_a364197_R1.H1) : OMA.R_oeis_a364197_R1.H2 := by
  unfold OMA.R_oeis_a364197_R1.H1 at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  intro K
  filter_upwards [eventually_ge_atTop (i+1)] with M hm
  apply le_trans _ (show (range M).card ≤ M by simp)
  apply card_le_card
  intro j hj
  obtain ⟨_,jump,valid,_⟩ := mem_filter.mp hj
  apply mem_range.mpr
  by_contra! late
  let t := (j+1-i)/2
  have he := escape hi t
  have ho := overflow he
  have cases : j+1 = i+2*t ∨ j+1 = i+2*t+1 := by unfold t; omega
  rcases cases with eq|eq
  · rw [eq] at valid
    omega
  · rw [eq, ho] at jump
    omega

theorem main : H1 → H2 → OMA.R_oeis_a364197_R1.H2 := by
  intro hl hu
  by_cases hs : OMA.R_oeis_a364197_R1.H1
  · exact sparse_of_asymptotic root_cube (from_area hl hu hs root_cube)
  · exact escape_sparse hs

end OMA.R_oeis_a364197_R1_H2_R1
