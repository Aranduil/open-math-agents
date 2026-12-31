import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R2

-- Reduction Erdos554.erdos_554.variants.n_eq_two.R2.H2.R2 of step Erdos554.erdos_554.variants.n_eq_two.R2.H2
-- Credit: @para1lel

/-!
# Interpolation for the triangle lower bound in Erdős 554

Let A(k)=R_k(K₃)-1. H1 is the classical product inequality obtained by
using disjoint palettes at the two levels of a lexicographic product.
H2 is the open lower bound only on the powers of two. The subtraction
of one counts vertices of an avoiding colouring, and log(2k) is positive
also at k=1.

The main point is that the exponent and the logarithmic loss are both
preserved. The product of the dyadic block sizes raised to their own
sizes is at least (k/4)^k. Convexity of x log x pays for the successive
splits with one constant loss in the final base.

The finite product inequality also appears in the LTS Wiki under
TriangleLift.product_bound (declaration 2590283, unverified).
-/

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R2
open Filter SimpleGraph

/-- Finite lexicographic product bound with disjoint palettes. -/
def H1 : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j →
    (multicolourGraphRamsey i (completeGraph (Fin 3)) - 1) *
    (multicolourGraphRamsey j (completeGraph (Fin 3)) - 1) ≤
      multicolourGraphRamsey (i+j) (completeGraph (Fin 3)) - 1

/-- The construction need only handle powers of two.
Use log(2k) also at k=1, allowing a uniformly small c. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∃ a > (1/2 : ℝ), ∀ t : ℕ, let k : ℕ := 2^t
    (c*(k:ℝ)^a/Real.log (2*k))^k ≤
      ((multicolourGraphRamsey k (completeGraph (Fin 3)) - 1 : ℕ) : ℝ)

/-- A uniform factor of four in the base pays for all the binary
digits at once. The larger part d pays the cost of this split. -/
theorem split_cost {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (le : r ≤ d) :
    (((d:ℝ)+r)/4)^(d+r) ≤ (d:ℝ)^d*((r:ℝ)/4)^r := by
  have dp : 0 < (d:ℝ) := by positivity
  have rp : 0 < (r:ℝ) := by positivity
  have mid := Real.convexOn_mul_log.2 (show (d:ℝ) ∈ Set.Ici 0 from dp.le)
    (show (r:ℝ) ∈ Set.Ici 0 from rp.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at mid
  rw [show (1/2:ℝ)*d+1/2*r = (d+r)/2 by ring, Real.log_div (by positivity) (by norm_num)] at mid
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num)]
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [Nat.cast_add,h4]
  have h := mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ d by exact_mod_cast le))
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith

private theorem shiftPow (x a : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (x^a)^m = (x^m)^a := by
  rw [←Real.rpow_mul_natCast hx,←Real.rpow_natCast_mul hx,mul_comm]

/-- Interpolate over an initial segment. C is held fixed throughout
the induction, so it can incorporate the log loss at the final scale. -/
theorem interpolate (A : ℕ → ℝ)
    (prod : ∀ i j, 0 < i → 0 < j → A i * A j ≤ A (i+j))
    (N : ℕ) (a C : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (blocks : ∀ t : ℕ, 2^t ≤ N → (C * ((2^t:ℕ):ℝ)^a)^(2^t:ℕ) ≤ A (2^t)) :
    ∀ k : ℕ, 0 < k → k ≤ N → (C * ((k:ℝ)/4)^a)^k ≤ A k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk le
    let d := 2 ^ Nat.log 2 k
    have dp : 0 < d := by unfold d; positivity
    have low : d ≤ k := Nat.pow_log_le_self _ hk.ne'
    have high : k < d*2 := by
      simpa only [pow_succ,d] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    have first : (C*(d:ℝ)^a)^d ≤ A d := blocks _ (low.trans le)
    by_cases eq : k = d
    · rw [eq]
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith [show 0 < (d:ℝ) by positivity]) ha) hc) _) first
    let r := k-d
    have rp : 0 < r := by unfold r; omega
    have rl : r ≤ d := by unfold r; omega
    have kr : k = d+r := by unfold r; omega
    have small : r < k := by omega
    have last := ih r small rp (small.le.trans le)
    have cost := Real.rpow_le_rpow (by positivity) (split_cost dp rp rl) ha
    rw [Real.mul_rpow (by positivity) (by positivity)] at cost
    rw [kr,Nat.cast_add]
    calc
      _ ≤ (C*(d:ℝ)^a)^d * (C*((r:ℝ)/4)^a)^r := by
        rw [mul_pow,mul_pow,mul_pow,shiftPow _ a (by positivity),shiftPow _ a (by positivity),
          shiftPow _ a (by positivity),pow_add,mul_mul_mul_comm (C^d)]
        exact mul_le_mul_of_nonneg_left cost (by positivity)
      _ ≤ A d * A r := mul_le_mul first last (by positivity) (le_trans (by positivity) first)
      _ ≤ A (d+r) := prod d r dp rp

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2.H2 := by
  rintro h ⟨c,hc,a,ha,dya⟩
  let R := fun k => multicolourGraphRamsey k (completeGraph (Fin 3))
  let A := fun k => ((R k - 1 : ℕ) : ℝ)
  have prod (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : A i * A j ≤ A (i+j) := by
    unfold A R
    exact_mod_cast h i j hi hj
  have ha0 : 0 < a := by linarith
  refine ⟨c/(2*(4:ℝ)^a),by positivity,a-1/2,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  have kp : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
  have kpos : (0:ℝ) < k := by linarith
  have lp := Real.log_pos kp
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  let C := c / (2*Real.log k)
  have cpos : 0 < C := by unfold C; positivity
  have blocks (t : ℕ) (ht : 2^t ≤ k) :
      (C * ((2^t:ℕ):ℝ)^a)^(2^t:ℕ) ≤ A (2^t) := by
    let d := 2^t
    have dp : (1:ℝ) ≤ ((d:ℕ):ℝ) :=
      by exact_mod_cast (show 1 ≤ (2:ℕ)^t by exact Nat.one_le_two_pow)
    have dl : ((d:ℕ):ℝ) ≤ k := by exact_mod_cast ht
    have ld : 0 < Real.log (2*(d:ℝ)) := Real.log_pos (by linarith)
    have du : Real.log (2*(d:ℝ)) ≤ 2*Real.log k := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have h₂ := Real.log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ k by exact_mod_cast hk)
      linarith [Real.log_le_log (by linarith : (0:ℝ) < d) dl]
    apply le_trans _ (dya t)
    apply pow_le_pow_left₀ (by positivity)
    unfold C
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ld du
  have final := interpolate A prod k a C ha0.le cpos.le blocks k (by omega) le_rfl
  have e : c/(2*(4:ℝ)^a)*Real.sqrt k*(k:ℝ)^(a-1/2)/Real.log k =
      C*((k:ℝ)/4)^a := by
    rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add kpos,
      show 1/2+(a-1/2) = a by ring,Real.div_rpow kpos.le (by norm_num)]
    unfold C
    ring
  rw [e]
  exact final.trans (by unfold A R; exact_mod_cast Nat.sub_le _ 1)

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R2
