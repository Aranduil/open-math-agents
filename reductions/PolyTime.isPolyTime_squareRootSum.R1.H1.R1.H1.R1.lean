import OMAReductions.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Reduction PolyTime.isPolyTime_squareRootSum.R1.H1.R1.H1.R1
-- Credit: @winsid96

/-!
## Square-root separation from relative cancellation of rational integrals

Replace each root by the integral of x / (x*(1-t)^2 + t^2) on [0,1],
which equals π/2 times the root. The signed difference D of the sums of
these kernels can be put over a positive common denominator. For N terms
its numerator is an integer polynomial of degree at most 2N.

If the signed area is positive, the integral of the squared numerator
is positive. Multiplication by (4N+1)! makes this integral an integer.
Bounding denominators and the transform itself gives an unconditional
lower bound for the absolute area. In particular there is no remaining
separation problem when D is nonnegative on the interval.

It remains to control the ratio of absolute area to signed area for
one sign change and for multiple sign changes. The assumptions only
refer to the integrals of rational functions and their absolute values.
-/

namespace OMA.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1_H1_R1

open Real MeasureTheory

section

theorem kernel_bound {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    1 / 2 ≤ x * (1-t)^2 + t^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (1-t)), sq_nonneg (2*t-1)]

theorem kernel_cont {x : ℝ} (hx : 1 ≤ x) :
    Continuous (fun t : ℝ => x / (x * (1-t)^2 + t^2)) := by
  exact continuous_const.div (by fun_prop) (fun t => by linarith [kernel_bound hx t])

/-- An integral on a fixed interval with a rational integrand. -/
theorem kernel_integral {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (0:ℝ)..1, x / (x * (1-t)^2 + t^2)) = π / 2 * √x := by
  have hx' : 0 < x := by linarith
  have hy : 0 < √x := Real.sqrt_pos.mpr hx'
  have hy2 := Real.sq_sqrt hx'.le
  let g := fun t : ℝ => ((x + 1) * t - x) / √x
  have hd (t : ℝ) : HasDerivAt (fun u => √x * Real.arctan (g u))
      (x / (x * (1-t)^2 + t^2)) t := by
    have h : HasDerivAt g ((x + 1) / √x) t := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' t).const_mul (x+1)).sub_const x).div_const (√x))
    have hd0 : 0 < x * (1-t)^2 + t^2 := by linarith [kernel_bound hx t]
    have he : √x * (1 / (1 + (g t)^2) * ((x+1) / √x)) =
        x / (x * (1-t)^2 + t^2) := by
      dsimp [g]
      rw [div_pow, hy2]
      have hp : 0 < 1 + ((x + 1) * t - x)^2 / x := by positivity
      field_simp
      ring
    rw [← he]
    exact h.arctan.const_mul (√x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => √x * Real.arctan (g t))
    (fun t _ => hd t) ((kernel_cont hx).intervalIntegrable _ _)]
  have h1 : g 1 = (√x)⁻¹ := by simp [g]
  have h0 : g 0 = -√x := by
    simp only [g, mul_zero, zero_sub, neg_div]
    rw [div_eq_iff hy.ne' |>.mpr (show x = √x * √x by rw [← sq, hy2])]
  rw [h1, h0, Real.arctan_inv_of_pos hy, Real.arctan_neg]
  ring

end

section

/-- The rational transform is linear on lists and its integral recovers
the original sum, with the same normalization for every list. -/
theorem list_integral (a : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) :
    Continuous (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum)) ∧
    (∫ t in (0:ℝ)..1, ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum)) = π/2 * (a.map fun n : ℕ => Real.sqrt (n:ℝ)).sum := by
  induction a with
  | nil => simp; exact continuous_const
  | cons x l ih =>
    have hx : (1:ℝ) ≤ x := by exact_mod_cast ha x List.mem_cons_self
    obtain ⟨hc, he⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(kernel_cont hx).add hc, ?_⟩
    rw [intervalIntegral.integral_add ((kernel_cont hx).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), kernel_integral hx, he, mul_add]

open Polynomial

/-- A common integer denominator for the integral of an integer polynomial. -/
theorem integral_grid (p : ℤ[X]) (n : ℕ) (hd : p.natDegree ≤ n) :
    ∃ z : ℤ, ((n+1).factorial : ℝ) *
      (∫ t in (0:ℝ)..1, p.eval₂ (Int.castRingHom ℝ) t) = z := by
  let M := (n+1).factorial
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((M / (i+1) : ℕ) : ℤ), ?_⟩
  simp_rw [eval₂_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun t : ℝ => Int.castRingHom ℝ (p.coeff i) * t ^ i) by
      fun_prop).intervalIntegrable _ _), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i+1 ≤ n+1 := by rw [Finset.mem_range] at hi; omega
  have hdiv : i+1 ∣ M := Nat.dvd_factorial (Nat.succ_pos i) hle
  have he : ((M / (i+1) : ℕ) : ℝ) * ((i:ℝ) + 1) = (M:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Int.cast_mul, Int.cast_natCast]
  change (M:ℝ) * ((p.coeff i:ℝ) * (1 / ((i:ℝ)+1))) = _
  field_simp
  linear_combination -(p.coeff i : ℝ) * he

/-- One quadratic denominator per entry suffices. Both coefficient lists
are integral and the denominator is positive on the whole real axis. -/
theorem clear_list (U : ℕ) (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x ∧ x ≤ U) :
    ∃ p q : ℤ[X], p.natDegree ≤ 2*l.length ∧ q.natDegree ≤ 2*l.length ∧
    ∀ t : ℝ, 0 < q.eval₂ (Int.castRingHom ℝ) t ∧
      p.eval₂ (Int.castRingHom ℝ) t = q.eval₂ (Int.castRingHom ℝ) t * ((l.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) ∧
      (t ∈ Set.Icc (0:ℝ) 1 → q.eval₂ (Int.castRingHom ℝ) t ≤ ((U:ℝ)+1)^l.length ∧
        0 ≤ ((l.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) ∧ ((l.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) ≤ l.length * (2*(U:ℝ))) := by
  induction l with
  | nil => exact ⟨0,1,by simp,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨p,q,hp,hq,hpq⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : (1:ℝ) ≤ x := by exact_mod_cast (h x List.mem_cons_self).1
    have hu : (x:ℝ) ≤ U := by exact_mod_cast (h x List.mem_cons_self).2
    let d : ℤ[X] := C (x:ℤ) * (1-X)^2 + X^2
    have hd : d.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_mul_le.trans ?_
      have he := natDegree_sub_le (1 : ℤ[X]) X
      have hf := natDegree_pow_le (p := (1-X : ℤ[X])) (n := 2)
      simp at he
      rw [natDegree_C]
      omega
    refine ⟨C (x:ℤ)*q+d*p,d*q,?_,?_,?_⟩
    · rw [List.length_cons]
      apply (natDegree_add_le _ _).trans
      refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
      · rw [natDegree_C]
        omega
      · omega
    · rw [List.length_cons]
      exact natDegree_mul_le.trans (by omega)
    intro t
    obtain ⟨h0, he, hb⟩ := hpq t
    have hdt := kernel_bound hx t
    have hpos : 0 < (x:ℝ) * (1-t)^2 + t^2 := by linarith
    simp only [eval₂_add, eval₂_mul, eval₂_C, d, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X,
      Int.coe_castRingHom, Int.cast_natCast, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨mul_pos hpos h0, ?_, ?_⟩
    · rw [he]
      field_simp
    intro ht
    obtain ⟨hq', hlo, hhi⟩ := hb ht
    have hb' : (x:ℝ) * (1-t)^2 + t^2 ≤ (U:ℝ) + 1 := by
      have h1 := ht.1
      have h2 := ht.2
      nlinarith [mul_le_mul_of_nonneg_left (show (1-t)^2 ≤ 1 by nlinarith) (Nat.cast_nonneg (α := ℝ) x)]
    refine ⟨?_, add_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) hlo, ?_⟩
    · rw [pow_succ' ((U:ℝ)+1)]
      exact mul_le_mul hb' hq' h0.le (by positivity)
    have hk : (x:ℝ) / ((x:ℝ)*(1-t)^2 + t^2) ≤ 2*(U:ℝ) := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hdt (Nat.cast_nonneg (α := ℝ) U)]
    push_cast
    linarith

end

section

open Polynomial

/-- An integer polynomial which is nonzero somewhere on the unit interval
has a quantitatively positive squared integral. Here the square lies
below a fixed multiple of the absolute value of a continuous function. -/
theorem energy_grid (p : ℤ[X]) (n : ℕ) (hd : p.natDegree ≤ n)
    (D : ℝ → ℝ) (hc : Continuous D) (M : ℝ)
    (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, (p.eval₂ (Int.castRingHom ℝ) t)^2 ≤ M * |D t|)
    (hp : ∃ t ∈ Set.Icc (0:ℝ) 1, p.eval₂ (Int.castRingHom ℝ) t ≠ 0) :
    1 ≤ ((2*n+1).factorial : ℝ) * (M * (∫ t in (0:ℝ)..1, |D t|)) := by
  let f := fun t : ℝ => (p.eval₂ (Int.castRingHom ℝ) t)^2
  have hf : Continuous f := by
    dsimp [f]
    simp_rw [eval₂_eq_sum_range]
    fun_prop
  have hm : Continuous (fun t => M * |D t|) := continuous_const.mul hc.abs
  have hpos : 0 < ∫ t in (0:ℝ)..1, f t := by
    obtain ⟨t,ht,hn⟩ := hp
    exact intervalIntegral.integral_pos zero_lt_one hf.continuousOn
      (fun x _ => sq_nonneg _) ⟨t,ht,sq_pos_of_ne_zero hn⟩
  obtain ⟨z, hz⟩ := integral_grid (p^2) (2*n)
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))
  simp_rw [eval₂_pow] at hz
  have hzp : (0:ℝ) < z := by rw [← hz]; exact mul_pos (by positivity) hpos
  have hz1 : (1:ℝ) ≤ z := by
    have hz0 : (0:ℤ) < z := by exact_mod_cast hzp
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  rw [← hz] at hz1
  rw [← intervalIntegral.integral_const_mul]
  refine hz1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable _ _) (hm.intervalIntegrable _ _) hle

/-- Uniform separation in absolute integral. The sum without absolute
values can only be much smaller through cancellation across the interval. -/
theorem absolute_mass (U : ℕ) (a b : List ℕ)
    (ha : ∀ x ∈ a, 1 ≤ x ∧ x ≤ U) (hb : ∀ x ∈ b, 1 ≤ x ∧ x ≤ U) :
    let D := (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) - ((b.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum))
    let N := a.length + b.length
    0 < (∫ t in (0:ℝ)..1, D t) →
    1 ≤ ((4*N+1).factorial : ℝ) *
      ((((U:ℝ)+1)^N)^2 * (N * (2*(U:ℝ))) * (∫ t in (0:ℝ)..1, |D t|)) := by
  intro D N hpos
  have hca := (list_integral a (fun x hx => (ha x hx).1)).1
  have hcb := (list_integral b (fun x hx => (hb x hx).1)).1
  have hc : Continuous D := hca.sub hcb
  obtain ⟨p,q,hp,hq,h1⟩ := clear_list U a ha
  obtain ⟨r,s,hr,hs,h2⟩ := clear_list U b hb
  let P := p*s-r*q
  have hd : P.natDegree ≤ 2*N := by
    unfold P N
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have he (t : ℝ) : P.eval₂ (Int.castRingHom ℝ) t =
      q.eval₂ (Int.castRingHom ℝ) t * s.eval₂ (Int.castRingHom ℝ) t * D t := by
    simp only [P, eval₂_sub, eval₂_mul, (h1 t).2.1, (h2 t).2.1, D]
    ring
  rw [show 4*N = 2*(2*N) by omega]
  apply energy_grid P (2*N) hd D hc
  · intro t ht
    obtain ⟨hqt, _, hqa⟩ := h1 t
    obtain ⟨hst, _, hsb⟩ := h2 t
    obtain ⟨hqa, hla, hua⟩ := hqa ht
    obtain ⟨hsb, hlb, hub⟩ := hsb ht
    have hD : |D t| ≤ (N:ℝ) * (2*(U:ℝ)) := by
      dsimp [D,N]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    rw [he, mul_pow, mul_assoc, ← sq_abs (D t), sq |D t|]
    refine mul_le_mul (pow_le_pow_left₀ (mul_pos hqt hst).le ?_ 2)
      (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) (by positivity) (sq_nonneg _)
    rw [show N = a.length + b.length from rfl, pow_add]
    exact mul_le_mul hqa hsb hst.le (by positivity)
  · obtain ⟨t,ht,hd'⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, 0 < D t := by
      by_contra! hn
      have hl := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (0:ℝ))
        zero_le_one (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hn
      exact (not_le.mpr hpos) (by simpa using hl)
    exact ⟨t,ht,by rw [he]; exact (mul_pos (mul_pos (h1 t).1 (h2 t).1) hd').ne'⟩

end

section

theorem interval_size (s : ℕ) :
    let L := 2^(s+6)
    4*L^8 + 64*L^7 + 1 ≤ 2^(8*s+55) := by
  intro L
  have hL : 0 < L := by unfold L; positivity
  have h7 := Nat.pow_le_pow_right hL (show 7 ≤ 8 by decide)
  have h8 : 0 < L^8 := by positivity
  calc
    _ ≤ 128 * L^8 := by omega
    _ = 2^(8*s+55) := by
      change 2^7 * (2^(s+6))^8 = (2:ℕ)^(8*s+55)
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

theorem join_powers (A B N : ℕ) :
    (2^A)^A * (((2^B)^N)^2 * (2^N * (2 * 2^B))) =
      2^(A*A+(B*N*2+(N+(1+B)))) := by
  rw [pow_add 2 (A*A), pow_add 2 (B*N*2), pow_add 2 N, pow_add 2 1, pow_one,
    pow_mul 2 A A, pow_mul 2 (B*N) 2, pow_mul 2 B N]

set_option maxHeartbeats 800000 in
theorem grid_size {s N U : ℕ} (hn : N ≤ 4*s) (hu : U+1 ≤ 2^(8*s+55)) :
    (4*N+1).factorial * (((U+1)^N)^2 * (N * (2*U))) ≤ 2^(1024*(s+1)^2) := by
  let A := 4*N+1
  let B := 8*s+55
  have hf : A.factorial ≤ (2^A)^A :=
    (Nat.factorial_le_pow A).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self : A < 2^A).le A)
  have hb : U ≤ 2^B := (Nat.le_succ U).trans hu
  apply le_trans (Nat.mul_le_mul hf (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu N) 2)
    (Nat.mul_le_mul (Nat.lt_two_pow_self : N < 2^N).le (Nat.mul_le_mul_left 2 hb))))
  rw [join_powers A B N]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hA : A ≤ 16*s+1 := by unfold A; omega
  have h1 := Nat.mul_le_mul hA hA
  have h2 := Nat.mul_le_mul_left B hn
  dsimp [B] at h2 ⊢
  nlinarith only [h1,h2,hn, Nat.zero_le s, Nat.zero_le (s*s)]

theorem absorb_scale {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    1024*(s+1)^2 + (s+1)^(d+1) + 1 ≤ (s+1)^(d+12+1) := by
  have h1 : (s+1)^2 ≤ (s+1)^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (s+1)^(d+1) ≤ (s+1)^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < (s+1)^(d+2) := by positivity
  rw [show d+12+1 = d+2+11 by omega, pow_add (s+1) (d+2) 11]
  exact le_trans (show _ ≤ (s+1)^(d+2) * 1026 by omega)
    (Nat.mul_le_mul_left _ (le_trans (by decide : 1026 ≤ (2:ℕ)^11)
      (Nat.pow_le_pow_left (by omega) 11)))

end

section

/-- Only the ratio of absolute to signed area still needs control. This
argument does not require equality of the two sums of radicands. -/
theorem separation_of_ratio (d : ℕ)
    (s : ℕ) (a b : List ℕ)
    (h₁ : a.length = b.length) (h₂ : a.length ≤ 2*s)
    (h₃ : ∀ x ∈ a ++ b, let L := 2^(s+6); 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7)
    (hr : let D := (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) - ((b.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum))
      0 < (∫ t in (0:ℝ)..1, D t) → (∫ t in (0:ℝ)..1, |D t|) ≤ (2:ℝ)^((s+1)^(d+1)) * (∫ t in (0:ℝ)..1, D t))
    (hlt : (b.map fun n : ℕ => Real.sqrt (n:ℝ)).sum < (a.map fun n : ℕ => Real.sqrt (n:ℝ)).sum) :
    1 ≤ (2:ℝ)^((s+1)^(d+12+1)) * ((a.map fun n : ℕ => Real.sqrt (n:ℝ)).sum - (b.map fun n : ℕ => Real.sqrt (n:ℝ)).sum) := by
  let L : ℕ := 2^(s+6)
  let U := 4*L^8 + 64*L^7
  let N := a.length + b.length
  let D := (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) - ((b.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum))
  let g := (a.map fun n : ℕ => Real.sqrt (n:ℝ)).sum - (b.map fun n : ℕ => Real.sqrt (n:ℝ)).sum
  have hg : 0 < g := sub_pos.mpr hlt
  have hs : 1 ≤ s := by
    by_contra! h
    have h1 : a = [] := List.length_eq_zero_iff.mp (by omega)
    have h2 : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h1,h2] at hlt
  have hh (x : ℕ) (hx : x ∈ a ++ b) : 1 ≤ x ∧ x ≤ U :=
    ⟨le_trans (by change 0 < 4*L^8; unfold L; positivity) (h₃ x hx).1, (h₃ x hx).2⟩
  have ha := fun x (hx : x ∈ a) => hh x (List.mem_append_left b hx)
  have hb := fun x (hx : x ∈ b) => hh x (List.mem_append_right a hx)
  obtain ⟨ca, ea⟩ := list_integral a (fun x hx => (ha x hx).1)
  obtain ⟨cb, eb⟩ := list_integral b (fun x hx => (hb x hx).1)
  have he : (∫ t in (0:ℝ)..1, D t) = π/2 * g := by
    dsimp only [D, g]
    rw [intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _),
      ea, eb, mul_sub]
  have hi : 0 < ∫ t in (0:ℝ)..1, D t := by rw [he]; exact mul_pos (by positivity) hg
  have hmass := absolute_mass U a b ha hb hi
  have hbd : ((4*N+1).factorial : ℝ) * ((((U:ℝ)+1)^N)^2 * ((N:ℝ)*(2*(U:ℝ)))) ≤
      (2:ℝ)^(1024*(s+1)^2) := by
    exact_mod_cast grid_size (N := N) (U := U) (s := s) (by unfold N; omega) (interval_size s)
  let m := 1024*(s+1)^2
  let k := (s+1)^(d+1)
  calc
    1 ≤ (2:ℝ)^m * (∫ t in (0:ℝ)..1, |D t|) := by
      rw [← mul_assoc] at hmass
      exact hmass.trans (mul_le_mul_of_nonneg_right hbd
        (intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg (D t)))
    _ ≤ 2^m * (2^k * (∫ t in (0:ℝ)..1, D t)) :=
      mul_le_mul_of_nonneg_left (hr hi) (by positivity)
    _ ≤ 2^m * (2^k * (2*g)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : π / 2 ≤ 2) hg.le)
          (by positivity)) (by positivity)
    _ = 2^(m+k+1) * g := by rw [pow_succ, pow_add, mul_assoc, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (absorb_scale hs d)) hg.le

end

/-- Cancellation with a single change of sign. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ (s : ℕ) (a b : List ℕ),
    let L := 2^(s+6)
    let D := (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) - ((b.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum))
    a.length = b.length → a.length ≤ 2*s → a.sum = b.sum →
    (∀ x ∈ a ++ b, 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7) →
    0 < (∫ t in (0:ℝ)..1, D t) → (∃ x ∈ Set.Icc (0:ℝ) 1, D x < 0) →
    (¬ ∃ u v w : ℝ, 0 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 1 ∧
        D u * D v < 0 ∧ D v * D w < 0) →
    (∫ t in (0:ℝ)..1, |D t|) ≤ (2:ℝ)^((s+1)^(d+1)) * (∫ t in (0:ℝ)..1, D t)

/-- Cancellation with at least two changes of sign. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ (s : ℕ) (a b : List ℕ),
    let L := 2^(s+6)
    let D := (fun t : ℝ => ((a.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum) - ((b.map (fun x : ℕ => (x:ℝ) / ((x:ℝ) * (1-t)^2 + t^2))).sum))
    a.length = b.length → a.length ≤ 2*s → a.sum = b.sum →
    (∀ x ∈ a ++ b, 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7) →
    0 < (∫ t in (0:ℝ)..1, D t) → (∃ x ∈ Set.Icc (0:ℝ) 1, D x < 0) →
    (∃ u v w : ℝ, 0 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 1 ∧
        D u * D v < 0 ∧ D v * D w < 0) →
    (∫ t in (0:ℝ)..1, |D t|) ≤ (2:ℝ)^((s+1)^(d+1)) * (∫ t in (0:ℝ)..1, D t)

theorem main : H1 → H2 → OMA.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1.H1 := by
  rintro ⟨d₁,h₁⟩ ⟨d₂,h₂⟩
  let d := max d₁ d₂
  refine ⟨d+12, ?_⟩
  intro s a b L he hl hsum hx hlt
  refine separation_of_ratio d s a b he hl hx ?_ hlt
  intro D hi
  have enlarge (j : ℕ) (hj : j ≤ d)
      (h : (∫ t in (0:ℝ)..1, |D t|) ≤ (2:ℝ)^((s+1)^(j+1)) * (∫ t in (0:ℝ)..1, D t)) :
      (∫ t in (0:ℝ)..1, |D t|) ≤ (2:ℝ)^((s+1)^(d+1)) * (∫ t in (0:ℝ)..1, D t) :=
    h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.pow_le_pow_right (by omega : 0 < s+1) (Nat.succ_le_succ hj))) hi.le)
  by_cases hn : ∃ x ∈ Set.Icc (0:ℝ) 1, D x < 0
  · by_cases hz : ∃ u v w : ℝ, 0 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 1 ∧
        D u * D v < 0 ∧ D v * D w < 0
    · exact enlarge d₂ (le_max_right _ _) (h₂ s a b he hl hsum hx hi hn hz)
    · exact enlarge d₁ (le_max_left _ _) (h₁ s a b he hl hsum hx hi hn hz)
  have habs : (∫ t in (0:ℝ)..1, |D t|) = (∫ t in (0:ℝ)..1, D t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact abs_of_nonneg (le_of_not_gt fun h => hn ⟨t,ht,h⟩)
  rw [habs]
  exact le_mul_of_one_le_left hi.le (one_le_pow₀ (by norm_num))


end OMA.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1_H1_R1
