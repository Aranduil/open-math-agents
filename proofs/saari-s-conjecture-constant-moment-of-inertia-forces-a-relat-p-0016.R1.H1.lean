import OMAReductions.R_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016_R1
import Mathlib

/-!
Saari's conjecture under conditions on central configurations, stationary distances or collinearity

Let n ≥ 4, d = 2 or 3, let all masses be positive, and let a solution of the Newtonian n-body problem in
dimension d on a nonempty open interval J have constant moment of inertia about its centre of mass. The
configuration is called central at a time if every acceleration is one common real multiple of the position
relative to the centre of mass, and the mutual distances are called stationary at a time if all their
derivatives vanish at that time. All mutual distances are constant on J if one of the following holds.
(a) At some time in J all mutual distances are stationary and the configuration is central.
(b) d = 2, and at some time in J all mutual distances are stationary and the bodies are not collinear.
(c) The configuration is central at every time in J.
(d) The bodies are collinear at every time in J. The line may turn.

Scope
This proves H1. It does not prove H2, and it does not settle Saari's conjecture. H2 concerns the solutions
with constant moment of inertia for which none of (a) to (d) holds. It is a classical fact, not used below,
that a solution with constant mutual distances in dimension 2 or 3 is a uniform rotation of a central
configuration, which satisfies (a). So H2 amounts to saying that the solutions it concerns do not exist.

Credit
D. Saari made the conjecture in 1970. Parts (b), (c) and (d) are known.
(b) follows, for every n, from D. Saari, Reflections on my conjecture, and several new ones (2005), Theorem 4.1
and Section 4.2. Both that argument and the one below rest on the equality case of Sundman's classical inequality
between inertia, kinetic energy and angular momentum.
(c) is stated by Saari in the same article and by Yu Xiang and Zhang Shiqing, Saari's conjecture and variational
minimal solutions for N-body problems (arXiv 1306.1047, 2013, Corollary 2). They expand the potential in a Fourier
series and use an approximation theorem of Kronecker; the proof below is a different one.
(d) was proved for solutions with nonzero angular momentum, and for all potentials that depend only on the mutual
distances, by F. Diacu, E. Pérez-Chavela and M. Santoprete, Saari's conjecture for the collinear n-body problem
(Trans. Amer. Math. Soc. 357, 2005). For zero angular momentum it follows from F. Diacu, T. Fujiwara,
E. Pérez-Chavela and M. Santoprete, Saari's homographic conjecture of the three-body problem (2008), Theorem 3.
For d = 2 and a configuration that is not collinear, (a) is a case of (b).
Recent preprint: A. Mitra and P. M. Cao, Saari's conjecture for four equal masses in the plane (arXiv 2612.01111,
2026), also treat collinear solutions with zero angular momentum, and state (b) in their setting. For three bodies
in the plane the conjecture is a theorem of R. Moeckel (2005). No priority is claimed.

Outline
Constant inertia makes the potential U and the kinetic energy constant, with 2K = U.
(a) At the given time the acceleration is -l times the centred position x, with l = U/I > 0. The fourth
derivative of U vanishes there. It is a sum of nonnegative terms, and their vanishing gives |v_i - v_j|² =
l |x_i - x_j|² for the velocities v and an eigenvalue equation for v. Hence cos(wt) x + sin(wt) v/w with
w² = l solves Newton's equations with the same initial data and constant distances. Uniqueness finishes.
(b) Stationary distances in a noncollinear plane configuration mean v = wJx with J the quarter turn. So
equality holds in Sundman's inequality at that time, hence at every time, and v = wJx at every time.
(c) Now x is harmonic with constant frequency, so each squared distance is a + p cos s + q sin s. Continue
the constant sum of m_i m_j / |x_i - x_j| to complex s up to the first zero of a squared distance that is not
constant. All terms have positive real part and one of them is unbounded, a contradiction.
(d) All pairs turn at the same rate, and this rate is at most the square root of U/I. The second derivative
of U then shows that the condition in (a) holds at every time.
-/

namespace SaariSplit

section Core

open scoped RealInnerProductSpace
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sym_sum (m : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (Y Z : Fin n → E) :
    ∑ i, ∑ j, m i * m j * (c i j * ⟪Y j - Y i, Z j - Z i⟫) =
      -2 * ∑ i, m i * ⟪Y i, ∑ j, (m j * c i j) • (Z j - Z i)⟫ := by
  have h1 : ∑ i, m i * ⟪Y i, ∑ j, (m j * c i j) • (Z j - Z i)⟫ =
      ∑ i, ∑ j, m i * m j * (c i j * ⟪Y i, Z j - Z i⟫) := by
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]; ring
  have h2 : ∑ i, ∑ j, m i * m j * (c i j * ⟪Y i, Z j - Z i⟫) =
      -∑ i, ∑ j, m i * m j * (c i j * ⟪Y j, Z j - Z i⟫) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hc j i, ← neg_sub (Z j) (Z i), inner_neg_right]; ring
  have h3 : ∑ i, ∑ j, m i * m j * (c i j * ⟪Y j - Y i, Z j - Z i⟫) =
      ∑ i, ∑ j, m i * m j * (c i j * ⟪Y j, Z j - Z i⟫) -
      ∑ i, ∑ j, m i * m j * (c i j * ⟪Y i, Z j - Z i⟫) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [inner_sub_left]; ring
  rw [h1]; linarith

lemma hasDerivAt_inv_norm {R : ℝ → E} {W : E} {t : ℝ} (h : HasDerivAt R W t) (h0 : R t ≠ 0) :
    HasDerivAt (fun s => ‖R s‖⁻¹) (-(⟪R t, W⟫ * ‖R t‖⁻¹ ^ 3)) t := by
  have hp : 0 < ‖R t‖ := norm_pos_iff.2 h0
  have h1 := (h.norm_sq).sqrt (by positivity)
  have h2 : (fun s => √(‖R s‖ ^ 2)) = fun s => ‖R s‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [h2, Real.sqrt_sq hp.le] at h1
  have h3 := h1.fun_inv hp.ne'
  refine h3.congr_deriv ?_
  field_simp

/-- The acceleration `∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)` of body `i` in the configuration `x`; the term `j = i` is zero. -/
noncomputable def acc (m : Fin n → ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, (m j * ‖x j - x i‖⁻¹ ^ 3) • (x j - x i)

noncomputable def jerk (m : Fin n → ℝ) (x v : Fin n → E) (i : Fin n) : E :=
  ∑ j, m j • ((-3 * ⟪x j - x i, v j - v i⟫ * ‖x j - x i‖⁻¹ ^ 5) • (x j - x i)
    + ‖x j - x i‖⁻¹ ^ 3 • (v j - v i))

noncomputable def snap (m : Fin n → ℝ) (x v : Fin n → E) (i : Fin n) : E :=
  ∑ j, m j • ((-3 * (⟪v j - v i, v j - v i⟫ + ⟪x j - x i, acc m x j - acc m x i⟫)
        * ‖x j - x i‖⁻¹ ^ 5 + 15 * ⟪x j - x i, v j - v i⟫ ^ 2 * ‖x j - x i‖⁻¹ ^ 7) • (x j - x i)
    + (-6 * ⟪x j - x i, v j - v i⟫ * ‖x j - x i‖⁻¹ ^ 5) • (v j - v i)
    + ‖x j - x i‖⁻¹ ^ 3 • (acc m x j - acc m x i))

/-- Positions `X` and velocities `V` on `J` with `X' = V`, `V' = acc m X` and `X t i ≠ X t j` for `i ≠ j`. -/
structure Sol (m : Fin n → ℝ) (J : Set ℝ) (X V : ℝ → Fin n → E) : Prop where
  dX : ∀ t ∈ J, ∀ i, HasDerivAt (fun s => X s i) (V t i) t
  dV : ∀ t ∈ J, ∀ i, HasDerivAt (fun s => V s i) (acc m (X t) i) t
  ne : ∀ t ∈ J, ∀ i j, i ≠ j → X t i ≠ X t j

section
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → E}

lemma Sol.dU (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i j : Fin n) :
    HasDerivAt (fun s => ‖X s j - X s i‖⁻¹)
      (-(⟪X t j - X t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3)) t := by
  by_cases hij : j = i
  · subst hij; simpa using hasDerivAt_const t (0:ℝ)
  · exact hasDerivAt_inv_norm ((h.dX t ht j).sub (h.dX t ht i))
      (sub_ne_zero.2 (h.ne t ht j i hij))

lemma Sol.dS (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i j : Fin n) :
    HasDerivAt (fun s => ⟪X s j - X s i, V s j - V s i⟫)
      (⟪V t j - V t i, V t j - V t i⟫ + ⟪X t j - X t i, acc m (X t) j - acc m (X t) i⟫) t := by
  have := HasDerivAt.inner ℝ ((h.dX t ht j).sub (h.dX t ht i)) ((h.dV t ht j).sub (h.dV t ht i))
  rw [add_comm]; exact this

lemma Sol.dA (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i : Fin n) :
    HasDerivAt (fun s => acc m (X s) i) (jerk m (X t) (V t) i) t := by
  unfold acc jerk
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := (((h.dU ht i j).fun_pow 3).const_mul (m j)).fun_smul ((h.dX t ht j).fun_sub (h.dX t ht i))
  refine this.congr_deriv ?_
  simp only [smul_add, smul_smul]
  rw [add_comm]
  congr 1
  congr 1
  push_cast; ring

lemma Sol.dB (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i : Fin n) :
    HasDerivAt (fun s => jerk m (X s) (V s) i) (snap m (X t) (V t) i) t := by
  unfold jerk snap
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hR := (h.dX t ht j).fun_sub (h.dX t ht i)
  have hW := (h.dV t ht j).fun_sub (h.dV t ht i)
  have hu := h.dU ht i j
  have := (((((h.dS ht i j).const_mul (-3)).fun_mul (hu.fun_pow 5)).fun_smul hR).fun_add
    ((hu.fun_pow 3).fun_smul hW)).fun_const_smul (m j)
  refine this.congr_deriv ?_
  congr 1
  push_cast
  module

lemma Sol.dT (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i j : Fin n) :
    HasDerivAt (fun s => ⟪V s j - V s i, V s j - V s i⟫ + ⟪X s j - X s i, acc m (X s) j - acc m (X s) i⟫)
      (3 * ⟪V t j - V t i, acc m (X t) j - acc m (X t) i⟫
        + ⟪X t j - X t i, jerk m (X t) (V t) j - jerk m (X t) (V t) i⟫) t := by
  have hR := (h.dX t ht j).fun_sub (h.dX t ht i)
  have hW := (h.dV t ht j).fun_sub (h.dV t ht i)
  have hA := (h.dA ht j).fun_sub (h.dA ht i)
  have := (HasDerivAt.inner ℝ hW hW).fun_add (HasDerivAt.inner ℝ hR hA)
  refine this.congr_deriv ?_
  linarith [real_inner_comm (V t j - V t i) (acc m (X t) j - acc m (X t) i)]

lemma Sol.dK (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) (i j : Fin n) :
    HasDerivAt (fun s => 3 * ⟪V s j - V s i, acc m (X s) j - acc m (X s) i⟫
        + ⟪X s j - X s i, jerk m (X s) (V s) j - jerk m (X s) (V s) i⟫)
      (3 * ⟪acc m (X t) j - acc m (X t) i, acc m (X t) j - acc m (X t) i⟫
        + 4 * ⟪V t j - V t i, jerk m (X t) (V t) j - jerk m (X t) (V t) i⟫
        + ⟪X t j - X t i, snap m (X t) (V t) j - snap m (X t) (V t) i⟫) t := by
  have hR := (h.dX t ht j).fun_sub (h.dX t ht i)
  have hW := (h.dV t ht j).fun_sub (h.dV t ht i)
  have hA := (h.dA ht j).fun_sub (h.dA ht i)
  have hB := (h.dB ht j).fun_sub (h.dB ht i)
  have := ((HasDerivAt.inner ℝ hW hA).const_mul 3).fun_add (HasDerivAt.inner ℝ hR hB)
  refine this.congr_deriv ?_
  linarith [real_inner_comm (V t j - V t i) (acc m (X t) j - acc m (X t) i)]

lemma deriv_zero_of {f : ℝ → ℝ} {c f' t : ℝ} (hJ : IsOpen J) (ht : t ∈ J) (h0 : ∀ s ∈ J, f s = c)
    (hf : HasDerivAt f f' t) : f' = 0 := by
  have : HasDerivAt f 0 t := (hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hJ.mem_nhds ht) h0)
  exact hf.unique this

end

end Core

section Inst

open scoped RealInnerProductSpace
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → E}

lemma dSum {f : Fin n → Fin n → ℝ → ℝ} {f' : Fin n → Fin n → ℝ} {t : ℝ} (m : Fin n → ℝ)
    (h : ∀ i j, HasDerivAt (f i j) (f' i j) t) :
    HasDerivAt (fun s => ∑ i, ∑ j, m i * m j * f i j s) (∑ i, ∑ j, m i * m j * f' i j) t :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).const_mul _

lemma u_symm (x : Fin n → E) (k : ℕ) (i j : Fin n) :
    ‖x j - x i‖⁻¹ ^ k = ‖x i - x j‖⁻¹ ^ k := by rw [norm_sub_rev]

lemma inner_acc (m : Fin n → ℝ) (x Y : Fin n → E) :
    ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪Y j - Y i, x j - x i⟫) =
      -2 * ∑ i, m i * ⟪Y i, acc m x i⟫ :=
  sym_sum m _ (u_symm x 3) Y x

lemma cube_mul_sq (R : E) : ‖R‖⁻¹ ^ 3 * ⟪R, R⟫ = ‖R‖⁻¹ := by
  rw [real_inner_self_eq_norm_sq]
  by_cases h : ‖R‖ = 0
  · simp [h]
  · field_simp

lemma virial (m : Fin n → ℝ) (x : Fin n → E) :
    ∑ i, ∑ j, m i * m j * ‖x j - x i‖⁻¹ = -2 * ∑ i, m i * ⟪x i, acc m x i⟫ := by
  rw [← inner_acc]
  simp only [cube_mul_sq]

lemma Sol.kinetic (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) :
    ∀ t ∈ J, ∑ i, m i * ⟪V t i, V t i⟫ = -∑ i, m i * ⟪X t i, acc m (X t) i⟫ := by
  have h1 : ∀ t ∈ J, ∑ i, m i * ⟪X t i, V t i⟫ = 0 := by
    intro t ht
    have h2 : HasDerivAt (fun s => ∑ i, m i * ⟪X s i, X s i⟫)
        (∑ i, m i * (⟪X t i, V t i⟫ + ⟪V t i, X t i⟫)) t :=
      HasDerivAt.fun_sum fun i _ =>
        (HasDerivAt.inner ℝ (h.dX t ht i) (h.dX t ht i)).const_mul _
    have h3 := deriv_zero_of hJ ht hI h2
    have h4 : ∑ i, m i * (⟪X t i, V t i⟫ + ⟪V t i, X t i⟫) = 2 * ∑ i, m i * ⟪X t i, V t i⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (X t i) (V t i)]; ring
    linarith
  intro t ht
  have h2 : HasDerivAt (fun s => ∑ i, m i * ⟪X s i, V s i⟫)
      (∑ i, m i * (⟪X t i, acc m (X t) i⟫ + ⟪V t i, V t i⟫)) t :=
    HasDerivAt.fun_sum fun i _ =>
      (HasDerivAt.inner ℝ (h.dX t ht i) (h.dV t ht i)).const_mul _
  have h3 := deriv_zero_of hJ ht h1 h2
  simp only [mul_add, sum_add_distrib] at h3
  linarith

lemma Sol.p1 (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) :
    ∀ t ∈ J, ∑ i, ∑ j, m i * m j * (⟪X t j - X t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3) = 0 := by
  intro t ht
  have hk : ∀ s ∈ J, ∑ i, m i * ⟪V s i, V s i⟫
      - (1/2) * ∑ i, ∑ j, m i * m j * ‖X s j - X s i‖⁻¹ = 0 := by
    intro s hs
    rw [h.kinetic hJ hI s hs, virial]; ring
  have h1 : HasDerivAt (fun s => ∑ i, m i * ⟪V s i, V s i⟫)
      (∑ i, m i * (⟪V t i, acc m (X t) i⟫ + ⟪acc m (X t) i, V t i⟫)) t :=
    HasDerivAt.fun_sum fun i _ =>
      (HasDerivAt.inner ℝ (h.dV t ht i) (h.dV t ht i)).const_mul _
  have h2 := h1.fun_sub ((dSum m (fun i j => h.dU ht i j)).const_mul (1/2))
  have h3 := deriv_zero_of hJ ht hk h2
  have h4 : ∑ i, m i * (⟪V t i, acc m (X t) i⟫ + ⟪acc m (X t) i, V t i⟫)
      = 2 * ∑ i, m i * ⟪V t i, acc m (X t) i⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (V t i) (acc m (X t) i)]; ring
  have h5 := inner_acc m (X t) (V t)
  have h6 : ∑ i, ∑ j, m i * m j * (‖X t j - X t i‖⁻¹ ^ 3 * ⟪V t j - V t i, X t j - X t i⟫)
      = ∑ i, ∑ j, m i * m j * (⟪X t j - X t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [real_inner_comm (V t j - V t i)]; ring
  simp only [mul_neg, sum_neg_distrib] at h3
  rw [h4] at h3; rw [h6] at h5
  linarith

lemma Sol.p2 (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) :
    ∀ t ∈ J, ∑ i, ∑ j, m i * m j *
      ((⟪V t j - V t i, V t j - V t i⟫ + ⟪X t j - X t i, acc m (X t) j - acc m (X t) i⟫)
          * ‖X t j - X t i‖⁻¹ ^ 3
        - 3 * ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) = 0 := by
  intro t ht
  refine deriv_zero_of hJ ht (h.p1 hJ hI) (dSum m fun i j => ?_)
  refine ((h.dS ht i j).fun_mul ((h.dU ht i j).fun_pow 3)).congr_deriv ?_
  push_cast; ring

lemma Sol.p3 (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) :
    ∀ t ∈ J, ∑ i, ∑ j, m i * m j *
      ((3 * ⟪V t j - V t i, acc m (X t) j - acc m (X t) i⟫
        + ⟪X t j - X t i, jerk m (X t) (V t) j - jerk m (X t) (V t) i⟫) * ‖X t j - X t i‖⁻¹ ^ 3
        - 9 * ⟪X t j - X t i, V t j - V t i⟫
          * (⟪V t j - V t i, V t j - V t i⟫ + ⟪X t j - X t i, acc m (X t) j - acc m (X t) i⟫)
          * ‖X t j - X t i‖⁻¹ ^ 5
        + 15 * ⟪X t j - X t i, V t j - V t i⟫ ^ 3 * ‖X t j - X t i‖⁻¹ ^ 7) = 0 := by
  intro t ht
  refine deriv_zero_of hJ ht (h.p2 hJ hI) (dSum m fun i j => ?_)
  refine (((h.dT ht i j).fun_mul ((h.dU ht i j).fun_pow 3)).fun_sub
    ((((h.dS ht i j).fun_pow 2).const_mul 3).fun_mul ((h.dU ht i j).fun_pow 5))).congr_deriv ?_
  push_cast; ring

lemma Sol.p4 (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) {t : ℝ} (ht : t ∈ J)
    (hs : ∀ i j, ⟪X t j - X t i, V t j - V t i⟫ = 0) :
    ∑ i, ∑ j, m i * m j *
      ((3 * ⟪acc m (X t) j - acc m (X t) i, acc m (X t) j - acc m (X t) i⟫
        + 4 * ⟪V t j - V t i, jerk m (X t) (V t) j - jerk m (X t) (V t) i⟫
        + ⟪X t j - X t i, snap m (X t) (V t) j - snap m (X t) (V t) i⟫) * ‖X t j - X t i‖⁻¹ ^ 3
        - 9 * (⟪V t j - V t i, V t j - V t i⟫
            + ⟪X t j - X t i, acc m (X t) j - acc m (X t) i⟫) ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) = 0 := by
  refine deriv_zero_of hJ ht (h.p3 hJ hI) (dSum m fun i j => ?_)
  refine ((((h.dK ht i j).fun_mul ((h.dU ht i j).fun_pow 3)).fun_sub
    ((((h.dS ht i j).const_mul 9).fun_mul (h.dT ht i j)).fun_mul ((h.dU ht i j).fun_pow 5))).fun_add
    ((((h.dS ht i j).fun_pow 3).const_mul 15).fun_mul ((h.dU ht i j).fun_pow 7))).congr_deriv ?_
  rw [hs i j]
  push_cast; ring

lemma Sol.slow (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J) {I : ℝ} (hI0 : 0 < I)
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) {t : ℝ} (ht : t ∈ J) {U : ℝ}
    (hU : ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ = 2 * U)
    (hslow : ∑ i, ∑ j, m i * m j * (⟪V t j - V t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3
      - ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) ≤ 2 * (U ^ 2 / I)) :
    (∀ i, acc m (X t) i = -(U / I) • X t i) ∧
      ∀ i j, ⟪X t j - X t i, V t j - V t i⟫ = 0 := by
  have h2 := h.p2 hJ hI t ht
  have hv := virial m (X t)
  have ha := inner_acc m (X t) (fun i => acc m (X t) i)
  have hIt := hI t ht
  set P := ∑ i, m i * ⟪acc m (X t) i, acc m (X t) i⟫ with hP
  set Q := ∑ i, ∑ j, m i * m j * (⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) with hQ
  have e1 : ∑ i, ∑ j, m i * m j *
      ((⟪V t j - V t i, V t j - V t i⟫ + ⟪X t j - X t i, acc m (X t) j - acc m (X t) i⟫)
          * ‖X t j - X t i‖⁻¹ ^ 3
        - 3 * ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) =
      ∑ i, ∑ j, m i * m j * (⟪V t j - V t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3
      - ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) +
      ∑ i, ∑ j, m i * m j * (‖X t j - X t i‖⁻¹ ^ 3 *
        ⟪acc m (X t) j - acc m (X t) i, X t j - X t i⟫) - 2 * Q := by
    rw [hQ]; simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (acc m (X t) j - acc m (X t) i)]; ring
  have hz : ∑ i, m i * ⟪acc m (X t) i + (U / I) • X t i, acc m (X t) i + (U / I) • X t i⟫ =
      P - U ^ 2 / I := by
    have : ∑ i, m i * ⟪acc m (X t) i + (U / I) • X t i, acc m (X t) i + (U / I) • X t i⟫ =
        P + 2 * (U / I) * ∑ i, m i * ⟪X t i, acc m (X t) i⟫
          + (U / I) ^ 2 * ∑ i, m i * ⟪X t i, X t i⟫ := by
      rw [hP]; simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_comm (X t i) (acc m (X t) i), RCLike.conj_to_real]
      ring
    rw [this, hIt]
    have hx : ∑ i, m i * ⟪X t i, acc m (X t) i⟫ = -U := by linarith
    rw [hx]; field_simp; ring
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_pos (hm i) (hm j)).le (by positivity)
  have hZ0 : ∀ i ∈ univ, 0 ≤ m i *
      ⟪acc m (X t) i + (U / I) • X t i, acc m (X t) i + (U / I) • X t i⟫ :=
    fun i _ => mul_nonneg (hm i).le real_inner_self_nonneg
  have hZs := sum_nonneg hZ0
  have hZe : ∑ i, m i * ⟪acc m (X t) i + (U / I) • X t i, acc m (X t) i + (U / I) • X t i⟫ = 0 := by
    linarith
  have hQe : Q = 0 := by linarith
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have := (sum_eq_zero_iff_of_nonneg hZ0).1 hZe i (mem_univ i)
    have h5 := (mul_eq_zero.1 this).resolve_left (hm i).ne'
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 h5)
  · by_cases hij : i = j
    · subst hij; simp
    have h6 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hm i) (hm j)).le (by positivity))).1 hQe i (mem_univ i)
    have h7 := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (mul_pos (hm i) (hm j)).le (by positivity))).1 h6 j (mem_univ j)
    have h8 := (mul_eq_zero.1 h7).resolve_left (mul_pos (hm i) (hm j)).ne'
    have h9 : ‖X t j - X t i‖⁻¹ ^ 5 ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.ne t ht j i (Ne.symm hij)))))
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h8).resolve_right h9)

end Inst

section Fourth

open scoped RealInnerProductSpace
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → E}

lemma fifth_mul_sq (R : E) : ‖R‖⁻¹ ^ 5 * ⟪R, R⟫ = ‖R‖⁻¹ ^ 3 := by
  rw [real_inner_self_eq_norm_sq]
  by_cases h : ‖R‖ = 0
  · simp [h]
  · field_simp

lemma pair_sum_congr {m : Fin n → ℝ} {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j = g i j) :
    ∑ i, ∑ j, m i * m j * f i j = ∑ i, ∑ j, m i * m j * g i j :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]

lemma pair_sum_lin {m : Fin n → ℝ} (f g : Fin n → Fin n → ℝ) (a b : ℝ) :
    ∑ i, ∑ j, m i * m j * (a * f i j + b * g i j) =
      a * ∑ i, ∑ j, m i * m j * f i j + b * ∑ i, ∑ j, m i * m j * g i j := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Sol.rigid_data (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) {t : ℝ} (ht : t ∈ J) {U l : ℝ}
    (hU : ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ = 2 * U)
    (hA : ∀ i, acc m (X t) i = -l • X t i)
    (hs : ∀ i j, ⟪X t j - X t i, V t j - V t i⟫ = 0) :
    (∀ i, ∑ j, (m j * ‖X t j - X t i‖⁻¹ ^ 3) • (V t j - V t i) = -l • V t i) ∧
      ∀ i j, ⟪V t j - V t i, V t j - V t i⟫ = l * ⟪X t j - X t i, X t j - X t i⟫ := by
  set x := X t with hx
  set v := V t with hv
  set B : Fin n → E := fun i => ∑ j, (m j * ‖x j - x i‖⁻¹ ^ 3) • (v j - v i) with hB
  have hAd : ∀ i j, acc m x j - acc m x i = -l • (x j - x i) := fun i j => by
    rw [hA, hA, smul_sub]
  have hjerk : ∀ i, jerk m x v i = B i := fun i => by
    unfold jerk
    simp only [hs, hB, mul_zero, zero_mul, zero_smul, zero_add, smul_smul]
  set τ : Fin n → Fin n → ℝ := fun i j => ⟪v j - v i, v j - v i⟫ - l * ⟪x j - x i, x j - x i⟫ with hτ
  have hτ' : ∀ i j, ⟪v j - v i, v j - v i⟫ + ⟪x j - x i, acc m x j - acc m x i⟫ = τ i j :=
    fun i j => by rw [hAd, inner_smul_right, hτ]; ring
  have hτs : ∀ i j, τ i j = τ j i := fun i j => by
    simp only [hτ]
    rw [← neg_sub (v i) (v j), ← neg_sub (x i) (x j), inner_neg_neg, inner_neg_neg]
  have hsnap : ∀ i, snap m x v i =
      ∑ j, (m j * (-3 * τ i j * ‖x j - x i‖⁻¹ ^ 5 - l * ‖x j - x i‖⁻¹ ^ 3)) • (x j - x i) := fun i => by
    unfold snap
    refine sum_congr rfl fun j _ => ?_
    rw [hτ', hs, hAd]
    module
  have h2 : ∑ i, ∑ j, m i * m j * (τ i j * ‖x j - x i‖⁻¹ ^ 3) = 0 := by
    rw [← h.p2 hJ hI t ht]
    refine pair_sum_congr fun i j => ?_
    rw [hτ', hs]; ring
  have hWu : ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪v j - v i, v j - v i⟫) = 2 * l * U := by
    have : ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪v j - v i, v j - v i⟫) =
        1 * ∑ i, ∑ j, m i * m j * (τ i j * ‖x j - x i‖⁻¹ ^ 3)
          + l * ∑ i, ∑ j, m i * m j * ‖x j - x i‖⁻¹ := by
      rw [← pair_sum_lin]
      refine pair_sum_congr fun i j => ?_
      rw [hτ]
      linear_combination l * cube_mul_sq (x j - x i)
    rw [this, h2, hU]; ring
  have hVB : ∑ i, m i * ⟪v i, B i⟫ = -(l * U) := by
    have := sym_sum m (fun i j => ‖x j - x i‖⁻¹ ^ 3) (u_symm x 3) v v
    rw [hWu] at this
    simp only [hB]; linarith
  have hVV : ∑ i, m i * ⟪v i, v i⟫ = U := by
    have h3 := h.kinetic hJ hI t ht
    have h4 := virial m x
    rw [hU] at h4
    rw [h3]; linarith
  have T2 : ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪B j - B i, v j - v i⟫) =
      -2 * ∑ i, m i * ⟪B i, B i⟫ :=
    sym_sum m (fun i j => ‖x j - x i‖⁻¹ ^ 3) (u_symm x 3) B v
  have hXD : ∑ i, m i * ⟪x i, snap m x v i⟫ = l * U := by
    have h3 := sym_sum m (fun i j => -3 * τ i j * ‖x j - x i‖⁻¹ ^ 5 - l * ‖x j - x i‖⁻¹ ^ 3)
      (fun i j => by simp only [hτs i j, norm_sub_rev (x j) (x i)]) x x
    simp only [← hsnap] at h3
    have h4 : ∑ i, ∑ j, m i * m j * ((-3 * τ i j * ‖x j - x i‖⁻¹ ^ 5 - l * ‖x j - x i‖⁻¹ ^ 3)
        * ⟪x j - x i, x j - x i⟫) =
        (-3) * ∑ i, ∑ j, m i * m j * (τ i j * ‖x j - x i‖⁻¹ ^ 3)
          + (-l) * ∑ i, ∑ j, m i * m j * ‖x j - x i‖⁻¹ := by
      rw [← pair_sum_lin]
      refine pair_sum_congr fun i j => ?_
      linear_combination (-3 * τ i j) * fifth_mul_sq (x j - x i) - l * cube_mul_sq (x j - x i)
    rw [h4, h2, hU] at h3
    linarith
  have T3 : ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪snap m x v j - snap m x v i, x j - x i⟫) =
      2 * l * (l * U) := by
    rw [inner_acc m x (fun i => snap m x v i), ← hXD, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hA, inner_smul_right, real_inner_comm (x i)]; ring
  have h4 := h.p4 hJ hI ht hs
  have h5 : ∑ i, ∑ j, m i * m j * (τ i j ^ 2 * ‖x j - x i‖⁻¹ ^ 5) * 9 =
      8 * (l ^ 2 * U) - 8 * ∑ i, m i * ⟪B i, B i⟫ := by
    have e : ∑ i, ∑ j, m i * m j *
      ((3 * ⟪acc m x j - acc m x i, acc m x j - acc m x i⟫
        + 4 * ⟪v j - v i, jerk m x v j - jerk m x v i⟫
        + ⟪x j - x i, snap m x v j - snap m x v i⟫) * ‖x j - x i‖⁻¹ ^ 3
        - 9 * (⟪v j - v i, v j - v i⟫
            + ⟪x j - x i, acc m x j - acc m x i⟫) ^ 2 * ‖x j - x i‖⁻¹ ^ 5) =
        3 * l ^ 2 * ∑ i, ∑ j, m i * m j * ‖x j - x i‖⁻¹ +
        4 * ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪B j - B i, v j - v i⟫) +
        ∑ i, ∑ j, m i * m j * (‖x j - x i‖⁻¹ ^ 3 * ⟪snap m x v j - snap m x v i, x j - x i⟫)
        - ∑ i, ∑ j, m i * m j * (τ i j ^ 2 * ‖x j - x i‖⁻¹ ^ 5) * 9 := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hτ', hAd, hjerk, hjerk, inner_smul_left, inner_smul_right,
        real_inner_comm (B j - B i), real_inner_comm (snap m x v j - snap m x v i)]
      simp only [RCLike.conj_to_real]
      linear_combination (3 * l ^ 2 * (m i * m j)) * cube_mul_sq (x j - x i)
    rw [e, hU, T2, T3] at h4
    linarith
  have h6 : ∑ i, m i * ⟪B i + l • v i, B i + l • v i⟫ =
      ∑ i, m i * ⟪B i, B i⟫ - l ^ 2 * U := by
    have : ∑ i, m i * ⟪B i + l • v i, B i + l • v i⟫ =
        ∑ i, m i * ⟪B i, B i⟫ + 2 * l * ∑ i, m i * ⟪v i, B i⟫
          + l ^ 2 * ∑ i, m i * ⟪v i, v i⟫ := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_comm (v i) (B i), RCLike.conj_to_real]
      ring
    rw [this, hVB, hVV]; ring
  have hZ0 : ∀ i ∈ univ, 0 ≤ m i * ⟪B i + l • v i, B i + l • v i⟫ :=
    fun i _ => mul_nonneg (hm i).le real_inner_self_nonneg
  have hT0 : ∀ i ∈ univ, 0 ≤ ∑ j, m i * m j * (τ i j ^ 2 * ‖x j - x i‖⁻¹ ^ 5) * 9 :=
    fun i _ => sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_pos (hm i) (hm j)).le (by positivity)) (by norm_num)
  have hZs := sum_nonneg hZ0
  have hTs := sum_nonneg hT0
  have hZe : ∑ i, m i * ⟪B i + l • v i, B i + l • v i⟫ = 0 := by linarith
  have hTe : ∑ i, ∑ j, m i * m j * (τ i j ^ 2 * ‖x j - x i‖⁻¹ ^ 5) * 9 = 0 := by linarith
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have h7 := (sum_eq_zero_iff_of_nonneg hZ0).1 hZe i (mem_univ i)
    have h8 := inner_self_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (hm i).ne')
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h8
  · by_cases hij : i = j
    · subst hij; simp
    have h7 := (sum_eq_zero_iff_of_nonneg hT0).1 hTe i (mem_univ i)
    have h8 := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
      (mul_nonneg (mul_pos (hm i) (hm j)).le (by positivity)) (by norm_num))).1 h7 j (mem_univ j)
    have h9 : ‖x j - x i‖⁻¹ ^ 5 ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.ne t ht j i (Ne.symm hij)))))
    have hmm := (mul_pos (hm i) (hm j)).ne'
    have h10 : τ i j ^ 2 = 0 := by
      have h12 := (mul_eq_zero.1 h8).resolve_right (by norm_num)
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h12).resolve_left hmm)).resolve_right h9
    have h11 : τ i j = 0 := by simpa using h10
    simp only [hτ] at h11; linarith

lemma const_of_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hJ : IsOpen J) (hc : IsPreconnected J)
    (h : ∀ t ∈ J, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : f s = f t :=
  hJ.is_const_of_deriv_eq_zero hc (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs ht

lemma Sol.kinetic_const (h : Sol m J X V) (hJ : IsOpen J) {I : ℝ}
    (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) :
    ∀ s ∈ J, HasDerivAt (fun s => ∑ i, m i * ⟪V s i, V s i⟫) 0 s := by
  intro s hs'
  have h1 := (dSum m (fun i j => h.dU hs' i j)).const_mul (1/2)
  have h2 := h.p1 hJ hI s hs'
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hJ.mem_nhds hs') fun r hr => ?_)
  · simp only [mul_neg, sum_neg_distrib, h2]; simp
  · have h3 := virial m (X r)
    have h4 := h.kinetic hJ hI r hr
    simp only at h4 ⊢
    rw [h4]; linarith

end Fourth

section Uniq

open scoped RealInnerProductSpace Topology
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Fin n → ℝ} {J : Set ℝ} {X V Y Z : ℝ → Fin n → E}

lemma acc_contDiffAt (m : Fin n → ℝ) (p : (Fin n → E) × (Fin n → E))
    (hp : ∀ i j, i ≠ j → p.1 i ≠ p.1 j) :
    ContDiffAt ℝ 1 (fun p : (Fin n → E) × (Fin n → E) => (p.2, fun i => acc m p.1 i)) p := by
  refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun i => ?_)
  unfold acc
  refine ContDiffAt.sum fun j _ => ?_
  by_cases hij : j = i
  · subst hij; simpa using contDiffAt_const
  have e : ∀ k : Fin n, ContDiffAt ℝ 1 (fun p : (Fin n → E) × (Fin n → E) => p.1 k) p := fun k =>
    ((contDiff_apply ℝ E k).contDiffAt).comp p contDiffAt_fst
  have hR := (e j).sub (e i)
  have hne : p.1 j - p.1 i ≠ 0 := sub_ne_zero.2 (hp j i hij)
  exact (contDiffAt_const.mul (((hR.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).pow 3)).smul hR

lemma Sol.state (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => (X s, V s)) (V t, fun i => acc m (X t) i) t :=
  (hasDerivAt_pi.2 (h.dX t ht)).prodMk (hasDerivAt_pi.2 (h.dV t ht))

lemma Sol.unique (h : Sol m J X V) (h' : Sol m J Y Z) (hJ : IsOpen J) (hc : IsPreconnected J)
    {t₀ : ℝ} (h0 : t₀ ∈ J) (e1 : X t₀ = Y t₀) (e2 : V t₀ = Z t₀) :
    ∀ t ∈ J, X t = Y t := by
  set S : Set ℝ := {t | t ∈ J ∧ (X t, V t) = (Y t, Z t)} with hS
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, he⟩
    obtain ⟨K, N, hN, hL⟩ := (acc_contDiffAt m (X t, V t) (h.ne t ht)).exists_lipschitzOnWith
    have hN' := hN
    rw [he] at hN'
    have := ODE_solution_unique_of_eventually
      (v := fun _ => fun p : (Fin n → E) × (Fin n → E) => (p.2, fun i => acc m p.1 i))
      (s := fun _ => N) (K := K) (t₀ := t)
      (f := fun s => (X s, V s)) (g := fun s => (Y s, Z s))
      (Filter.Eventually.of_forall fun _ => hL)
      ((Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => h.state hs).and
        ((h.state ht).continuousAt hN))
      ((Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => h'.state hs).and
        ((h'.state ht).continuousAt hN')) he
    exact (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => hs).and this
  have hsub : J ⊆ S := by
    refine hc.subset_of_closure_inter_subset hop ⟨t₀, h0, h0, by rw [e1, e2]⟩ ?_
    rintro t ⟨htc, ht⟩
    refine ⟨ht, ?_⟩
    have hf := mem_closure_iff_frequently.1 htc
    exact tendsto_nhds_unique_of_frequently_eq (h.state ht).continuousAt (h'.state ht).continuousAt
      (hf.mono fun s hs => hs.2)
  exact fun t ht => congrArg Prod.fst (hsub ht).2

lemma Sol.rigid (h : Sol m J X V) (hJ : IsOpen J) (hc : IsPreconnected J)
    {t₀ : ℝ} (h0 : t₀ ∈ J) {l : ℝ} (hl : 0 < l)
    (hA : ∀ i, acc m (X t₀) i = -l • X t₀ i)
    (hs : ∀ i j, ⟪X t₀ j - X t₀ i, V t₀ j - V t₀ i⟫ = 0)
    (hB : ∀ i, ∑ j, (m j * ‖X t₀ j - X t₀ i‖⁻¹ ^ 3) • (V t₀ j - V t₀ i) = -l • V t₀ i)
    (hW : ∀ i j, ⟪V t₀ j - V t₀ i, V t₀ j - V t₀ i⟫ = l * ⟪X t₀ j - X t₀ i, X t₀ j - X t₀ i⟫) :
    ∀ t ∈ J, ∀ i j, ‖X t j - X t i‖ = ‖X t₀ j - X t₀ i‖ := by
  set w := √l with hw
  have hwp : 0 < w := Real.sqrt_pos.2 hl
  have hww : w * w = l := Real.mul_self_sqrt hl.le
  let Y : ℝ → Fin n → E := fun t i =>
    Real.cos (w * (t - t₀)) • X t₀ i + (Real.sin (w * (t - t₀)) / w) • V t₀ i
  let Z : ℝ → Fin n → E := fun t i =>
    (-(Real.sin (w * (t - t₀)) * w)) • X t₀ i + Real.cos (w * (t - t₀)) • V t₀ i
  have hYd : ∀ t i j, Y t j - Y t i =
      Real.cos (w * (t - t₀)) • (X t₀ j - X t₀ i) + (Real.sin (w * (t - t₀)) / w) • (V t₀ j - V t₀ i) :=
    fun t i j => by simp only [Y]; module
  have hYn : ∀ t i j, ‖Y t j - Y t i‖ = ‖X t₀ j - X t₀ i‖ := fun t i j => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hYd]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (X t₀ j - X t₀ i) (V t₀ j - V t₀ i), hs, hW, ← hww]
    have := Real.sin_sq_add_cos_sq (w * (t - t₀))
    field_simp
    linear_combination w * ⟪X t₀ j - X t₀ i, X t₀ j - X t₀ i⟫ * this
  have hYa : ∀ t i, acc m (Y t) i = -l • Y t i := fun t i => by
    unfold acc
    simp only [hYn]
    simp only [hYd]
    have : ∀ j, (m j * ‖X t₀ j - X t₀ i‖⁻¹ ^ 3) • (Real.cos (w * (t - t₀)) • (X t₀ j - X t₀ i)
        + (Real.sin (w * (t - t₀)) / w) • (V t₀ j - V t₀ i)) =
        Real.cos (w * (t - t₀)) • ((m j * ‖X t₀ j - X t₀ i‖⁻¹ ^ 3) • (X t₀ j - X t₀ i))
        + (Real.sin (w * (t - t₀)) / w) •
          ((m j * ‖X t₀ j - X t₀ i‖⁻¹ ^ 3) • (V t₀ j - V t₀ i)) := fun j => by module
    simp only [this, sum_add_distrib, ← smul_sum, hB]
    have hA' := hA i
    unfold acc at hA'
    rw [hA']; simp only [Y]; module
  have hlin : ∀ t, HasDerivAt (fun s => w * (s - t₀)) w t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul w
  have hY : Sol m J Y Z := by
    refine ⟨fun t _ i => ?_, fun t _ i => ?_, fun t ht i j hij he => ?_⟩
    · refine (((hlin t).cos.smul_const (X t₀ i)).fun_add
        (((hlin t).sin.div_const w).smul_const (V t₀ i))).congr_deriv ?_
      simp only [Z]
      rw [mul_div_assoc, div_self hwp.ne', mul_one, neg_mul]
    · refine ((((hlin t).sin.mul_const w).fun_neg.smul_const (X t₀ i)).fun_add
        ((hlin t).cos.smul_const (V t₀ i))).congr_deriv ?_
      rw [hYa]; simp only [Y, ← hww, smul_add, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; field_simp
    · have := hYn t i j
      rw [he, sub_self, norm_zero] at this
      exact h.ne t₀ h0 j i (Ne.symm hij) (sub_eq_zero.1 (norm_eq_zero.1 this.symm))
  have hu := h.unique hY hJ hc h0 (by funext i; simp [Y]) (by funext i; simp [Z])
  intro t ht i j
  rw [hu t ht, hYn]

theorem Sol.main_slow (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J) (hc : IsPreconnected J)
    {I : ℝ} (hI0 : 0 < I) (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) {t : ℝ} (ht : t ∈ J)
    {U : ℝ} (hU0 : 0 < U)
    (hU : ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ = 2 * U)
    (hslow : ∑ i, ∑ j, m i * m j * (⟪V t j - V t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3
      - ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) ≤ 2 * (U ^ 2 / I)) :
    ∀ s ∈ J, ∀ i j, ‖X s j - X s i‖ = ‖X t j - X t i‖ := by
  obtain ⟨hA, hs⟩ := h.slow hm hJ hI0 hI ht hU hslow
  obtain ⟨hB, hW⟩ := h.rigid_data hm hJ hI ht hU hA hs
  exact h.rigid hJ hc ht (div_pos hU0 hI0) hA hs hB hW

end Uniq

section Plane

open scoped RealInnerProductSpace Topology
open Finset

variable {n : ℕ}
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)}

/-- The determinant `a 0 * b 1 - a 1 * b 0` of two vectors of the plane. -/
def cr (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

lemma inner2 (a b : EuclideanSpace ℝ (Fin 2)) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma coord {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : HasDerivAt f f' t) (k : Fin 2) : HasDerivAt (fun s => f s k) (f' k) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h)

lemma Sol.angular (h : Sol m J X V) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∑ i, m i * cr (X s i) (V s i)) 0 t := by
  have h1 : HasDerivAt (fun s => ∑ i, m i * cr (X s i) (V s i))
      (∑ i, m i * cr (X t i) (acc m (X t) i)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    unfold cr
    refine ((((coord (h.dX t ht i) 0).fun_mul (coord (h.dV t ht i) 1)).fun_sub
      ((coord (h.dX t ht i) 1).fun_mul (coord (h.dV t ht i) 0))).const_mul (m i)).congr_deriv ?_
    ring
  refine h1.congr_deriv ?_
  have h2 : ∑ i, m i * cr (X t i) (acc m (X t) i) =
      ∑ i, ∑ j, m i * m j * (‖X t j - X t i‖⁻¹ ^ 3 * cr (X t i) (X t j)) := by
    refine sum_congr rfl fun i _ => ?_
    have h3 : ∀ k, acc m (X t) i k = ∑ j, (m j * ‖X t j - X t i‖⁻¹ ^ 3) * (X t j k - X t i k) := by
      intro k; simp [acc]
    unfold cr
    rw [h3, h3, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, ∑ j, m i * m j * (‖X t j - X t i‖⁻¹ ^ 3 * cr (X t i) (X t j)) =
      -∑ i, ∑ j, m i * m j * (‖X t j - X t i‖⁻¹ ^ 3 * cr (X t i) (X t j)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev (X t i) (X t j)]; unfold cr; ring
  rw [h2]; linarith

lemma solve2 {z p q : EuclideanSpace ℝ (Fin 2)} (hd : cr p q ≠ 0) (h1 : z 0 * p 0 + z 1 * p 1 = 0)
    (h2 : z 0 * q 0 + z 1 * q 1 = 0) : z 0 = 0 ∧ z 1 = 0 := by
  unfold cr at hd
  refine ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination q 1 * h1 - p 1 * h2
  · linear_combination p 0 * h2 - q 0 * h1

lemma infinitesimal (hm : ∀ i, 0 < m i) {x v : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : ∑ i, m i • x i = 0) (hv : ∑ i, m i • v i = 0)
    (hs : ∀ i j, ⟪x j - x i, v j - v i⟫ = 0) {a b c : Fin n}
    (hd : cr (x b - x a) (x c - x a) ≠ 0) :
    ∃ w : ℝ, ∀ i, v i 0 = -(w * x i 1) ∧ v i 1 = w * x i 0 := by
  simp only [inner2, PiLp.sub_apply] at hs
  set D := cr (x b - x a) (x c - x a) with hD
  have hD' : D = (x b 0 - x a 0) * (x c 1 - x a 1) - (x b 1 - x a 1) * (x c 0 - x a 0) := by
    simp [hD, cr]
  let w : ℝ := ((v b 0 - v a 0) * (x c 0 - x a 0) + (v b 1 - v a 1) * (x c 1 - x a 1)) / D
  have hw : w * D = (v b 0 - v a 0) * (x c 0 - x a 0) + (v b 1 - v a 1) * (x c 1 - x a 1) :=
    div_mul_cancel₀ _ hd
  rw [hD'] at hw
  have hab := hs a b
  have hac := hs a c
  have hbc := hs b c
  have key : ∀ l, v l 0 - v a 0 + w * (x l 1 - x a 1) = 0 ∧ v l 1 - v a 1 - w * (x l 0 - x a 0) = 0 := by
    have k1 : v b 0 - v a 0 + w * (x b 1 - x a 1) = 0 ∧ v b 1 - v a 1 - w * (x b 0 - x a 0) = 0 := by
      have := solve2 (z := !₂[v b 0 - v a 0 + w * (x b 1 - x a 1), v b 1 - v a 1 - w * (x b 0 - x a 0)])
        hd (by simp; linear_combination hab) (by simp; linear_combination -hw)
      simpa using this
    have k2 : v c 0 - v a 0 + w * (x c 1 - x a 1) = 0 ∧ v c 1 - v a 1 - w * (x c 0 - x a 0) = 0 := by
      have := solve2 (z := !₂[v c 0 - v a 0 + w * (x c 1 - x a 1), v c 1 - v a 1 - w * (x c 0 - x a 0)])
        hd (by simp; linear_combination hab + hac - hbc + hw) (by simp; linear_combination hac)
      simpa using this
    intro l
    have hal := hs a l
    have hbl := hs b l
    have hcl := hs c l
    have := solve2 (z := !₂[v l 0 - v a 0 + w * (x l 1 - x a 1), v l 1 - v a 1 - w * (x l 0 - x a 0)])
      hd (by
        simp
        linear_combination hab + hal - hbl - (x l 0 - x a 0) * k1.1 - (x l 1 - x a 1) * k1.2)
      (by
        simp
        linear_combination hac + hal - hcl - (x l 0 - x a 0) * k2.1 - (x l 1 - x a 1) * k2.2)
    simpa using this
  have hxk : ∀ k, ∑ i, m i * x i k = 0 := fun k => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z k) hx
    simpa using this
  have hvk : ∀ k, ∑ i, m i * v i k = 0 := fun k => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z k) hv
    simpa using this
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) ⟨a, mem_univ a⟩
  have c0 : v a 0 + w * x a 1 = 0 := by
    have : ∑ i, m i * (v a 0 + w * x a 1) = ∑ i, m i * v i 0 + w * ∑ i, m i * x i 1 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      linear_combination -(m i) * (key i).1
    rw [hxk, hvk, ← sum_mul] at this
    simpa [hM.ne'] using this
  have c1 : v a 1 - w * x a 0 = 0 := by
    have : ∑ i, m i * (v a 1 - w * x a 0) = ∑ i, m i * v i 1 - w * ∑ i, m i * x i 0 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      linear_combination -(m i) * (key i).2
    rw [hxk, hvk, ← sum_mul] at this
    simpa [hM.ne'] using this
  exact ⟨w, fun i => ⟨by linear_combination (key i).1 + c0, by linear_combination (key i).2 + c1⟩⟩

theorem Sol.main_plane (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J) (hc : IsPreconnected J)
    {I : ℝ} (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I) {t : ℝ} (ht : t ∈ J)
    (hx : ∑ i, m i • X t i = 0) (hv : ∑ i, m i • V t i = 0)
    (hs : ∀ i j, ⟪X t j - X t i, V t j - V t i⟫ = 0) {a b c : Fin n}
    (hd : cr (X t b - X t a) (X t c - X t a) ≠ 0) :
    ∀ s ∈ J, ∀ i j, ‖X s j - X s i‖ = ‖X t j - X t i‖ := by
  obtain ⟨w, hw⟩ := infinitesimal hm hx hv hs hd
  have hK := h.kinetic_const hJ hI
  have key : ∀ s ∈ J, ∀ i, V s i 0 = -(w * X s i 1) ∧ V s i 1 = w * X s i 0 := by
    intro s hs'
    have e1 : ∑ i, m i * ⟪V s i, V s i⟫ = w ^ 2 * I := by
      rw [const_of_deriv hJ hc hK hs' ht, ← hI t ht, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [inner2, inner2, (hw i).1, (hw i).2]; ring
    have e2 : ∑ i, m i * cr (X s i) (V s i) = w * I := by
      rw [const_of_deriv hJ hc (fun r hr => h.angular hr) hs' ht, ← hI t ht, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [inner2, cr, (hw i).1, (hw i).2]; ring
    have e3 : ∑ i, m i * ((V s i 0 + w * X s i 1) ^ 2 + (V s i 1 - w * X s i 0) ^ 2) = 0 := by
      have : ∑ i, m i * ((V s i 0 + w * X s i 1) ^ 2 + (V s i 1 - w * X s i 0) ^ 2) =
          ∑ i, m i * ⟪V s i, V s i⟫ - 2 * w * ∑ i, m i * cr (X s i) (V s i)
            + w ^ 2 * ∑ i, m i * ⟪X s i, X s i⟫ := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [inner2, inner2, cr]; ring
      rw [this, e1, e2, hI s hs']; ring
    intro i
    have h5 := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hm i).le (by positivity))).1 e3 i (mem_univ i)
    have h6 := (mul_eq_zero.1 h5).resolve_left (hm i).ne'
    constructor
    · nlinarith [sq_nonneg (V s i 0 + w * X s i 1), sq_nonneg (V s i 1 - w * X s i 0)]
    · nlinarith [sq_nonneg (V s i 0 + w * X s i 1), sq_nonneg (V s i 1 - w * X s i 0)]
  intro s hs' i j
  have h7 : ∀ r ∈ J, HasDerivAt (fun r => ‖X r j - X r i‖ ^ 2) 0 r := by
    intro r hr
    refine (((h.dX r hr j).fun_sub (h.dX r hr i)).norm_sq).congr_deriv ?_
    rw [inner2]
    simp only [PiLp.sub_apply, (key r hr j).1, (key r hr j).2, (key r hr i).1, (key r hr i).2]
    ring
  have h8 := const_of_deriv hJ hc h7 hs' ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h8

end Plane

section Harm

open Finset Topology

variable {ι : Type*}

/-- The entire function `a + p cos z + q sin z`. -/
noncomputable def tri (a p q : ℝ) (z : ℂ) : ℂ := a + p * Complex.cos z + q * Complex.sin z

lemma tri_ofReal (a p q x : ℝ) :
    tri a p q (x : ℂ) = ((a + p * Real.cos x + q * Real.sin x : ℝ) : ℂ) := by
  simp [tri]

lemma re_cpow_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s ^ (-(1/2) : ℂ)).re := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs))
  have h2 : (Complex.log s * (-(1/2) : ℂ)).im = -(s.arg / 2) := by
    rw [show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal,
      Complex.log_im]; ring
  rw [h2]
  constructor <;> linarith [Real.pi_pos]

lemma propagate (K : Finset ι) (w a p q : ι → ℝ) (hw : ∀ k ∈ K, 0 < w k) {C : ℝ}
    (hF : ∀ᶠ x in 𝓝 (0:ℝ), ∑ k ∈ K, w k * (a k + p k * Real.cos x + q k * Real.sin x) ^ (-(1/2) : ℝ) = C)
    {D : Set ℂ} (hD : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (hpos : ∀ z ∈ D, ∀ k ∈ K, 0 < (tri (a k) (p k) (q k) z).re) {z : ℂ} (hz : z ∈ D) {k : ι}
    (hk : k ∈ K) {r : ℝ} (hr : tri (a k) (p k) (q k) z = r) : 0 < C ∧ (w k / C) ^ 2 ≤ r := by
  let F : ℂ → ℂ := fun z => ∑ k ∈ K, (w k : ℂ) * (tri (a k) (p k) (q k) z) ^ (-(1/2) : ℂ)
  have hT : ∀ k (z : ℂ), AnalyticAt ℂ (tri (a k) (p k) (q k)) z := fun k z =>
    ((analyticAt_const.add (analyticAt_const.mul (Complex.analyticAt_cos))).add
      (analyticAt_const.mul (Complex.analyticAt_sin)))
  have hFa : AnalyticOnNhd ℂ F D := fun z hz =>
    Finset.analyticAt_fun_sum K fun k hk =>
      analyticAt_const.mul ((hT k z).cpow analyticAt_const (Or.inl (hpos z hz k hk)))
  have hreal : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), F (x : ℂ) = (C : ℂ) := by
    have hp : ∀ᶠ x in 𝓝 (0:ℝ), ∀ k ∈ K, 0 < a k + p k * Real.cos x + q k * Real.sin x := by
      rw [Finset.eventually_all]
      intro k hk
      have hc : ContinuousAt (fun x : ℝ => a k + p k * Real.cos x + q k * Real.sin x) 0 := by fun_prop
      refine hc.eventually (lt_mem_nhds ?_)
      have := hpos 0 h0 k hk
      simpa [tri] using this
    filter_upwards [hF, hp] with x h1 h2
    rw [← h1, Complex.ofReal_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [tri_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow (h2 k hk).le]
    push_cast; rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), F z = C := by
    have ht : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact ht.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently
  have hEq := hFa.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (C:ℂ))
    (fun z _ => analyticAt_const) hD h0 hfreq
  have h1 : F z = C := hEq hz
  have hrp : 0 < r := by have := hpos z hz k hk; rw [hr] at this; simpa using this
  have h2 : ∑ k ∈ K, w k * ((tri (a k) (p k) (q k) z) ^ (-(1/2) : ℂ)).re = C := by
    have := congrArg Complex.re h1
    simpa [F, Complex.re_sum] using this
  have h3 : w k * ((tri (a k) (p k) (q k) z) ^ (-(1/2) : ℂ)).re ≤ C := by
    rw [← h2]
    exact single_le_sum (f := fun k => w k * ((tri (a k) (p k) (q k) z) ^ (-(1/2) : ℂ)).re)
      (fun j hj => (mul_pos (hw j hj) (re_cpow_pos (hpos z hz j hj))).le) hk
  have h4 : ((tri (a k) (p k) (q k) z) ^ (-(1/2) : ℂ)).re = (√r)⁻¹ := by
    rw [hr, show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hrp.le,
      Complex.ofReal_re, Real.rpow_neg hrp.le, Real.sqrt_eq_rpow]
  rw [h4] at h3
  have hs : 0 < √r := Real.sqrt_pos.2 hrp
  have hC : 0 < C := lt_of_lt_of_le (mul_pos (hw k hk) (inv_pos.2 hs)) h3
  refine ⟨hC, ?_⟩
  have h5 : w k / C ≤ √r := by
    rw [div_le_iff₀ hC]
    rw [← div_eq_mul_inv, div_le_iff₀ hs] at h3
    linarith
  calc (w k / C) ^ 2 ≤ √r ^ 2 := by
        have := (div_pos (hw k hk) hC).le
        gcongr
    _ = r := Real.sq_sqrt hrp.le

lemma tri_bound {p q : ℝ} {b : ℝ} (hb : 0 ≤ b) (hpq : p ^ 2 + q ^ 2 = b ^ 2) (x : ℝ) :
    -b ≤ p * Real.cos x + q * Real.sin x := by
  have h : (p * Real.cos x + q * Real.sin x) ^ 2 ≤ b ^ 2 := by
    have := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (p * Real.sin x - q * Real.cos x)]
  exact (abs_le_of_sq_le_sq' h hb).1

lemma exists_phase {p q b : ℝ} (hb : 0 < b) (hpq : p ^ 2 + q ^ 2 = b ^ 2) :
    ∃ x : ℝ, 0 ≤ x ∧ p = -(b * Real.cos x) ∧ q = -(b * Real.sin x) := by
  let z : ℂ := ⟨-p, -q⟩
  have hz : ‖z‖ = b := by
    rw [Complex.norm_def, Complex.normSq_mk, show -p * -p + -q * -q = b ^ 2 by linarith,
      Real.sqrt_sq hb.le]
  refine ⟨z.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg z
    rw [hz] at this
    rw [Real.cos_add_two_pi, this]; simp [z]
  · have := Complex.norm_mul_sin_arg z
    rw [hz] at this
    rw [Real.sin_add_two_pi, this]; simp [z]

lemma tri_re (a p q : ℝ) (z : ℂ) :
    (tri a p q z).re = a + (p * Real.cos z.re + q * Real.sin z.re) * Real.cosh z.im := by
  have h : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  unfold tri
  rw [h, Complex.cos_add_mul_I, Complex.sin_add_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

theorem harm (K : Finset ι) (w a p q : ι → ℝ) (hw : ∀ k ∈ K, 0 < w k) (ha : ∀ k ∈ K, 0 < a k)
    (hpq : ∀ k ∈ K, p k ^ 2 + q k ^ 2 ≤ a k ^ 2) {C : ℝ}
    (h0 : ∀ k ∈ K, 0 < a k + p k)
    (hF : ∀ᶠ x in 𝓝 (0:ℝ), ∑ k ∈ K, w k * (a k + p k * Real.cos x + q k * Real.sin x) ^ (-(1/2) : ℝ) = C) :
    ∀ k ∈ K, p k = 0 ∧ q k = 0 := by
  let b : ι → ℝ := fun k => √(p k ^ 2 + q k ^ 2)
  have hb0 : ∀ k, 0 ≤ b k := fun k => Real.sqrt_nonneg _
  have hb : ∀ k, p k ^ 2 + q k ^ 2 = b k ^ 2 := fun k => (Real.sq_sqrt (by positivity)).symm
  have hba : ∀ k ∈ K, b k ≤ a k := fun k hk => by
    have := hpq k hk
    rw [hb] at this
    exact (sq_le_sq₀ (hb0 k) (ha k hk).le).1 this
  let S : ι → ℝ → ℝ := fun k x => a k + p k * Real.cos x + q k * Real.sin x
  have hSc : ∀ k, Continuous (S k) := fun k => by fun_prop
  have hSn : ∀ k ∈ K, ∀ x, 0 ≤ S k x := fun k hk x => by
    have := tri_bound (hb0 k) (hb k) x
    have := hba k hk
    simp only [S]; linarith
  have hSp : ∀ k ∈ K, ∀ x, 0 ≤ x → 0 < S k x := by
    by_contra! hcon
    obtain ⟨k₁, hk₁, x₁, hx₁, hS₁⟩ := hcon
    let T : Set ℝ := Set.Icc 0 x₁ ∩ ⋃ k ∈ K, {x | S k x = 0}
    have hTc : IsCompact T := isCompact_Icc.inter_right
      (K.finite_toSet.isClosed_biUnion fun k _ => isClosed_eq (hSc k) continuous_const)
    have hTn : T.Nonempty := ⟨x₁, ⟨hx₁, le_rfl⟩, by
      simp only [Set.mem_iUnion]; exact ⟨k₁, hk₁, le_antisymm hS₁ (hSn k₁ hk₁ x₁)⟩⟩
    obtain ⟨y, hyT, hyl⟩ := hTc.exists_isLeast hTn
    obtain ⟨hy1, hy2⟩ := hyT
    simp only [Set.mem_iUnion] at hy2
    obtain ⟨k, hk, hky⟩ := hy2
    have hky' : S k y = 0 := hky
    have hy0 : 0 < y := by
      refine lt_of_le_of_ne hy1.1 fun he => ?_
      have := h0 k hk
      rw [← he] at hky'
      simp [S] at hky'; linarith
    have hlt : ∀ x ∈ Set.Ico 0 y, ∀ j ∈ K, 0 < S j x := fun x hx j hj => by
      refine lt_of_le_of_ne (hSn j hj x) fun he => ?_
      have := hyl (a := x) ⟨⟨hx.1, hx.2.le.trans hy1.2⟩, by
        simp only [Set.mem_iUnion]; exact ⟨j, hj, he.symm⟩⟩
      linarith [hx.2]
    let D : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Ico 0 y
    have hD : IsPreconnected D :=
      isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
    have hD0 : (0:ℂ) ∈ D := ⟨0, ⟨le_rfl, hy0⟩, by simp⟩
    have hDp : ∀ z ∈ D, ∀ j ∈ K, 0 < (tri (a j) (p j) (q j) z).re := by
      rintro _ ⟨x, hx, rfl⟩ j hj
      simp only [tri_ofReal, Complex.ofReal_re]
      exact hlt x hx j hj
    have hge : ∀ x ∈ Set.Ico 0 y, 0 < C ∧ (w k / C) ^ 2 ≤ S k x := fun x hx =>
      propagate K w a p q hw hF hD hD0 hDp ⟨x, hx, rfl⟩ hk (tri_ofReal _ _ _ _)
    have hC := (hge 0 ⟨le_rfl, hy0⟩).1
    have h1 : (w k / C) ^ 2 ≤ S k y := by
      refine ge_of_tendsto (((hSc k).tendsto y).mono_left (nhdsWithin_le_nhds (s := Set.Iio y))) ?_
      filter_upwards [Ico_mem_nhdsLT hy0] with x hx using (hge x hx).2
    rw [hky'] at h1
    have := pow_pos (div_pos (hw k hk) hC) 2
    linarith
  by_contra! hcon
  obtain ⟨k₀, hk₀, hne⟩ := hcon
  obtain ⟨k, hk, hmax⟩ := K.exists_max_image (fun k => b k / a k) ⟨k₀, hk₀⟩
  have hbk₀ : 0 < b k₀ := by
    refine lt_of_le_of_ne (hb0 _) fun he => ?_
    have h1 := hb k₀
    rw [← he] at h1
    have hp0 : p k₀ = 0 := by nlinarith [sq_nonneg (p k₀), sq_nonneg (q k₀)]
    exact hne hp0 (by nlinarith [sq_nonneg (p k₀), sq_nonneg (q k₀)])
  have hbk : 0 < b k := by
    have h1 := hmax k₀ hk₀
    have h2 : 0 < b k / a k := lt_of_lt_of_le (div_pos hbk₀ (ha _ hk₀)) h1
    exact (div_pos_iff_of_pos_right (ha k hk)).1 h2
  obtain ⟨x₀, hx₀, hpx, hqx⟩ := exists_phase hbk (hb k)
  have hcs := Real.sin_sq_add_cos_sq x₀
  have hlt : b k < a k := by
    have h1 := hSp k hk x₀ hx₀
    simp only [S] at h1
    rw [hpx, hqx] at h1
    nlinarith
  obtain ⟨Y, hY0, hYc⟩ : ∃ Y : ℝ, 0 < Y ∧ Real.cosh Y = a k / b k := by
    have h1 : 1 < a k / b k := (one_lt_div hbk).2 hlt
    have h2 : a k / b k ≤ Real.cosh (a k / b k) := by
      have h3 := Real.add_one_le_exp (a k / b k)
      have h4 := Real.quadratic_le_exp_of_nonneg (x := a k / b k) (by linarith)
      rw [Real.cosh_eq]
      have := Real.exp_pos (-(a k / b k))
      nlinarith [sq_nonneg (a k / b k - 1)]
    obtain ⟨Y, hY, hYe⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ a k / b k)
      Real.continuous_cosh.continuousOn (show a k / b k ∈ _ from ⟨by simpa using h1.le, h2⟩)
    refine ⟨Y, lt_of_le_of_ne hY.1 ?_, hYe⟩
    rintro rfl
    rw [Real.cosh_zero] at hYe; linarith
  let D : Set ℂ := Complex.im ⁻¹' Set.Ioo (-Y) Y
  have hD : IsPreconnected D :=
    ((convex_Ioo (-Y) Y).linear_preimage Complex.imLm).isPreconnected
  have hD0 : (0:ℂ) ∈ D := by simp [D, hY0]
  have hDp : ∀ z ∈ D, ∀ j ∈ K, 0 < (tri (a j) (p j) (q j) z).re := by
    intro z hz j hj
    have h1 : Real.cosh z.im < a k / b k := by
      rw [← hYc, Real.cosh_lt_cosh, abs_of_pos hY0]; exact abs_lt.2 hz
    have h2 := hmax j hj
    have h3 := tri_bound (hb0 j) (hb j) z.re
    rw [tri_re]
    have hch := Real.cosh_pos z.im
    have h4 : b j * Real.cosh z.im < a j := by
      rcases (hb0 j).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul]; exact ha j hj
      · have h6 : a k / b k ≤ a j / b j := by
          rw [div_le_div_iff₀ hbk h5]
          rw [div_le_div_iff₀ (ha j hj) (ha k hk)] at h2
          linarith
        have h7 := h1.trans_le h6
        rw [lt_div_iff₀ h5] at h7; linarith
    nlinarith
  have hval : ∀ y : ℝ, tri (a k) (p k) (q k) ((x₀ : ℂ) + y * Complex.I) =
      ((a k - b k * Real.cosh y : ℝ) : ℂ) := by
    intro y
    unfold tri
    rw [Complex.cos_add_mul_I, Complex.sin_add_mul_I, hpx, hqx]
    have : (Complex.sin x₀) ^ 2 + (Complex.cos x₀) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    push_cast
    linear_combination (-(b k : ℂ) * Complex.cosh y) * this
  have hge : ∀ y ∈ Set.Ico 0 Y, 0 < C ∧ (w k / C) ^ 2 ≤ a k - b k * Real.cosh y := fun y hy =>
    propagate K w a p q hw hF hD hD0 hDp (z := (x₀ : ℂ) + y * Complex.I)
      (by simp only [D, Set.mem_preimage]; simp; exact ⟨by linarith [hy.1], hy.2⟩) hk (hval y)
  have hC := (hge 0 ⟨le_rfl, hY0⟩).1
  have h1 : (w k / C) ^ 2 ≤ a k - b k * Real.cosh Y := by
    have hcont : Continuous fun y => a k - b k * Real.cosh y := by fun_prop
    refine ge_of_tendsto ((hcont.tendsto Y).mono_left (nhdsWithin_le_nhds (s := Set.Iio Y))) ?_
    filter_upwards [Ico_mem_nhdsLT hY0] with x hx using (hge x hx).2
  rw [hYc, mul_div_cancel₀ _ hbk.ne', sub_self] at h1
  have := pow_pos (div_pos (hw k hk) hC) 2
  linarith

end Harm

section Central

open scoped RealInnerProductSpace Topology
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → E}

lemma Sol.harmonic (h : Sol m J X V) (hJ : IsOpen J) (hc : IsPreconnected J) {w : ℝ} (hw : 0 < w)
    (hA : ∀ t ∈ J, ∀ i, acc m (X t) i = -(w * w) • X t i) {t : ℝ} (ht : t ∈ J) :
    ∀ s ∈ J, ∀ i, X s i = Real.cos (w * (s - t)) • X t i + (Real.sin (w * (s - t)) / w) • V t i := by
  intro s hs i
  have hlin : ∀ r, HasDerivAt (fun s => w * (s - t)) w r := fun r => by
    simpa using ((hasDerivAt_id r).sub_const t).const_mul w
  have h1 : ∀ r ∈ J, HasDerivAt (fun r => Real.cos (w * (r - t)) • X r i
      - (Real.sin (w * (r - t)) / w) • V r i) 0 r := fun r hr => by
    refine (((hlin r).cos.fun_smul (h.dX r hr i)).fun_sub
      (((hlin r).sin.div_const w).fun_smul (h.dV r hr i))).congr_deriv ?_
    rw [hA r hr, smul_smul, mul_div_assoc, div_self hw.ne',
      show Real.sin (w * (r - t)) / w * -(w * w) = -Real.sin (w * (r - t)) * w by field_simp]
    module
  have h2 : ∀ r ∈ J, HasDerivAt (fun r => (w * Real.sin (w * (r - t))) • X r i
      + Real.cos (w * (r - t)) • V r i) 0 r := fun r hr => by
    refine ((((hlin r).sin.const_mul w).fun_smul (h.dX r hr i)).fun_add
      ((hlin r).cos.fun_smul (h.dV r hr i))).congr_deriv ?_
    rw [hA r hr]
    module
  have e1 := const_of_deriv hJ hc h1 hs ht
  have e2 := const_of_deriv hJ hc h2 hs ht
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, zero_smul, one_smul,
    sub_zero, zero_add] at e1 e2
  rw [← e1, ← e2]
  have h3 := Real.sin_sq_add_cos_sq (w * (s - t))
  have h4 : X s i = (Real.sin (w * (s - t)) ^ 2 + Real.cos (w * (s - t)) ^ 2) • X s i := by
    rw [h3, one_smul]
  have h5 : Real.sin (w * (s - t)) / w * (w * Real.sin (w * (s - t))) = Real.sin (w * (s - t)) ^ 2 := by
    field_simp
  rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, h5, smul_smul]
  conv_lhs => rw [h4]
  module

theorem Sol.main_central (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J) (hc : IsPreconnected J)
    {I : ℝ} (hI0 : 0 < I) (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I)
    (hUp : ∀ t ∈ J, 0 < ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹)
    (hA : ∀ t ∈ J, ∃ l : ℝ, ∀ i, acc m (X t) i = l • X t i) :
    ∀ s ∈ J, ∀ t ∈ J, ∀ i j, ‖X s j - X s i‖ = ‖X t j - X t i‖ := by
  classical
  have hK := h.kinetic_const hJ hI
  have hUc : ∀ s ∈ J, ∀ t ∈ J, ∑ i, ∑ j, m i * m j * ‖X s j - X s i‖⁻¹
      = ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ := by
    intro s hs t ht
    have h1 := const_of_deriv hJ hc hK hs ht
    have h2 := h.kinetic hJ hI s hs
    have h3 := h.kinetic hJ hI t ht
    rw [virial, virial]; linarith
  have key : ∀ t ∈ J, ∀ i j, ⟪X t j - X t i, V t j - V t i⟫ = 0 := by
    intro t ht
    set U := ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ with hU
    have hU0 : 0 < U := hUp t ht
    set w := √(U / 2 / I) with hw
    have hwp : 0 < w := Real.sqrt_pos.2 (by positivity)
    have hww : w * w = U / 2 / I := Real.mul_self_sqrt (by positivity)
    have hA' : ∀ s ∈ J, ∀ i, acc m (X s) i = -(w * w) • X s i := by
      intro s hs i
      obtain ⟨l, hl⟩ := hA s hs
      have h1 := virial m (X s)
      have h2 : ∑ i, m i * ⟪X s i, acc m (X s) i⟫ = l * I := by
        rw [← hI s hs, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hl, inner_smul_right]; ring
      rw [h2, hUc s hs t ht, ← hU] at h1
      rw [hl i, hww]
      congr 1
      field_simp; linarith
    have hX := h.harmonic hJ hc hwp hA' ht
    let R : Fin n × Fin n → E := fun k => X t k.2 - X t k.1
    let W : Fin n × Fin n → E := fun k => V t k.2 - V t k.1
    let K : Finset (Fin n × Fin n) := univ.filter fun k => k.1 ≠ k.2
    let a : Fin n × Fin n → ℝ := fun k => (⟪R k, R k⟫ + ⟪W k, W k⟫ / (w * w)) / 2
    let p : Fin n × Fin n → ℝ := fun k => (⟪R k, R k⟫ - ⟪W k, W k⟫ / (w * w)) / 2
    let q : Fin n × Fin n → ℝ := fun k => ⟪R k, W k⟫ / w
    have hRp : ∀ k ∈ K, 0 < ⟪R k, R k⟫ := fun k hk =>
      real_inner_self_pos.2 (sub_ne_zero.2 (h.ne t ht k.2 k.1 (Ne.symm (mem_filter.1 hk).2)))
    have hWn : ∀ k, 0 ≤ ⟪W k, W k⟫ / (w * w) := fun k =>
      div_nonneg real_inner_self_nonneg (by positivity)
    have hdist : ∀ s ∈ J, ∀ k, ‖X s k.2 - X s k.1‖ ^ 2 =
        a k + p k * Real.cos (2 * (w * (s - t))) + q k * Real.sin (2 * (w * (s - t))) := by
      intro s hs k
      have e : X s k.2 - X s k.1 = Real.cos (w * (s - t)) • R k + (Real.sin (w * (s - t)) / w) • W k := by
        rw [hX s hs, hX s hs]; simp only [R, W]; module
      rw [← real_inner_self_eq_norm_sq, e, Real.cos_two_mul, Real.sin_two_mul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm (R k) (W k), a, p, q]
      have h3 := Real.sin_sq_add_cos_sq (w * (s - t))
      field_simp
      linear_combination (2 * ⟪W k, W k⟫) * h3
    have hfin := harm K (fun k => m k.1 * m k.2) a p q
      (fun k _ => mul_pos (hm _) (hm _))
      (fun k hk => by have := hRp k hk; have := hWn k; simp only [a]; linarith)
      (fun k _ => by
        have hcs := real_inner_mul_inner_self_le (R k) (W k)
        have e : a k ^ 2 - (p k ^ 2 + q k ^ 2) =
            (⟪R k, R k⟫ * ⟪W k, W k⟫ - ⟪R k, W k⟫ * ⟪R k, W k⟫) / (w * w) := by
          simp only [a, p, q]; field_simp; ring
        have := div_nonneg (sub_nonneg.2 hcs) (mul_pos hwp hwp).le
        linarith)
      (C := U)
      (fun k hk => by have := hRp k hk; simp only [a, p]; linarith)
      (by
        have hcont : Filter.Tendsto (fun x : ℝ => t + x / (2 * w)) (𝓝 0) (𝓝 t) := by
          have : ContinuousAt (fun x : ℝ => t + x / (2 * w)) 0 := by fun_prop
          simpa [ContinuousAt] using this
        filter_upwards [hcont.eventually (hJ.mem_nhds ht)] with x hx
        have hxe : 2 * (w * (t + x / (2 * w) - t)) = x := by field_simp; ring
        rw [hU, ← hUc _ hx t ht, ← Finset.sum_product', univ_product_univ]
        rw [← sum_filter_add_sum_filter_not univ (fun k : Fin n × Fin n => k.1 ≠ k.2)]
        rw [sum_eq_zero (s := univ.filter fun k : Fin n × Fin n => ¬ k.1 ≠ k.2), add_zero]
        · refine sum_congr rfl fun k _ => ?_
          have h4 := hdist _ hx k
          rw [hxe] at h4
          rw [← h4, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
        · intro k hk
          have : k.1 = k.2 := not_not.1 (mem_filter.1 hk).2
          rw [this]; simp)
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    have h6 := (hfin (i, j) (mem_filter.2 ⟨mem_univ _, hij⟩)).2
    exact (div_eq_zero_iff.1 h6).resolve_right hwp.ne'
  intro s hs t ht i j
  have h7 : ∀ r ∈ J, HasDerivAt (fun r => ‖X r j - X r i‖ ^ 2) 0 r := by
    intro r hr
    refine (((h.dX r hr j).fun_sub (h.dX r hr i)).norm_sq).congr_deriv ?_
    rw [key r hr]; simp
  have h8 := const_of_deriv hJ hc h7 hs ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h8

end Central

section Coll

open scoped RealInnerProductSpace Topology
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Fin n → ℝ} {J : Set ℝ} {X V : ℝ → Fin n → E}

lemma huygens (m : Fin n → ℝ) (Y : Fin n → E) (h0 : ∑ i, m i • Y i = 0) :
    ∑ i, ∑ j, m i * m j * ⟪Y j - Y i, Y j - Y i⟫ = 2 * (∑ i, m i) * ∑ i, m i * ⟪Y i, Y i⟫ := by
  have h := sym_sum m (fun _ _ => 1) (fun _ _ => rfl) Y Y
  simp only [one_mul, mul_one] at h
  rw [h, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ∑ j, m j • (Y j - Y i) = -((∑ j, m j) • Y i) := by
    simp only [smul_sub, sum_sub_distrib, h0, zero_sub, sum_smul]
  rw [this, inner_neg_right, inner_smul_right]; ring

theorem Sol.main_collinear (h : Sol m J X V) (hm : ∀ i, 0 < m i) (hJ : IsOpen J)
    (hc : IsPreconnected J) {I : ℝ} (hI0 : 0 < I) (hI : ∀ t ∈ J, ∑ i, m i * ⟪X t i, X t i⟫ = I)
    (hx : ∀ t ∈ J, ∑ i, m i • X t i = 0) (hv : ∀ t ∈ J, ∑ i, m i • V t i = 0)
    (hUp : ∀ t ∈ J, 0 < ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹)
    {a b : Fin n} (hab : a ≠ b)
    (hcol : ∀ t ∈ J, ∀ i, ∃ c : ℝ, X t i - X t a = c • (X t b - X t a)) {t : ℝ} (ht : t ∈ J) :
    ∀ s ∈ J, ∀ i j, ‖X s j - X s i‖ = ‖X t j - X t i‖ := by
  let r : ℝ → E := fun s => X s b - X s a
  have hr0 : ∀ s ∈ J, ⟪r s, r s⟫ ≠ 0 := fun s hs =>
    inner_self_ne_zero.2 (sub_ne_zero.2 (h.ne s hs b a hab.symm))
  have hrd : HasDerivAt r (V t b - V t a) t := (h.dX t ht b).fun_sub (h.dX t ht a)
  let f : Fin n → ℝ → ℝ := fun i s => ⟪X s i - X s a, r s⟫ / ⟪r s, r s⟫
  have hf : ∀ s ∈ J, ∀ i, X s i - X s a = f i s • r s := by
    intro s hs i
    obtain ⟨c, hc⟩ := hcol s hs i
    have : f i s = c := by
      simp only [f]; rw [hc, inner_smul_left]
      exact mul_div_cancel_right₀ _ (hr0 s hs)
    rw [this, hc]
  have hfd : ∀ i, ∃ f' : ℝ, HasDerivAt (f i) f' t := fun i =>
    ⟨_, (HasDerivAt.inner ℝ ((h.dX t ht i).fun_sub (h.dX t ht a)) hrd).fun_div
      (HasDerivAt.inner ℝ hrd hrd) (hr0 t ht)⟩
  choose f' hf' using hfd
  have hW : ∀ i, V t i - V t a = f i t • (V t b - V t a) + f' i • r t := by
    intro i
    have h1 := (h.dX t ht i).fun_sub (h.dX t ht a)
    have h2 := ((hf' i).fun_smul hrd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => hf s hs i)
    exact h1.unique h2
  set S := V t b - V t a with hS
  have hRij : ∀ i j, X t j - X t i = (f j t - f i t) • r t := fun i j => by
    rw [← sub_sub_sub_cancel_right _ _ (X t a), hf t ht, hf t ht, sub_smul]
  have hWij : ∀ i j, V t j - V t i = (f j t - f i t) • S + (f' j - f' i) • r t := fun i j => by
    rw [← sub_sub_sub_cancel_right _ _ (V t a), hW, hW]; module
  have hrp : 0 < ⟪r t, r t⟫ := lt_of_le_of_ne real_inner_self_nonneg (hr0 t ht).symm
  let w := (⟪r t, r t⟫ * ⟪S, S⟫ - ⟪r t, S⟫ ^ 2) / ⟪r t, r t⟫ ^ 2
  have hw : ∀ i j, ⟪X t j - X t i, X t j - X t i⟫ * ⟪V t j - V t i, V t j - V t i⟫
      - ⟪X t j - X t i, V t j - V t i⟫ ^ 2 = w * ⟪X t j - X t i, X t j - X t i⟫ ^ 2 := by
    intro i j
    rw [hRij, hWij]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (r t) S, w]
    field_simp
    ring
  set P := ∑ i, ∑ j, m i * m j * ‖X t j - X t i‖⁻¹ with hP
  have hPp : 0 < P := hUp t ht
  have hslow : ∑ i, ∑ j, m i * m j * (⟪V t j - V t i, V t j - V t i⟫ * ‖X t j - X t i‖⁻¹ ^ 3
      - ⟪X t j - X t i, V t j - V t i⟫ ^ 2 * ‖X t j - X t i‖⁻¹ ^ 5) = w * P := by
    rw [hP]; simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h1 := cube_mul_sq (X t j - X t i)
    have h2 := fifth_mul_sq (X t j - X t i)
    linear_combination (m i * m j * ‖X t j - X t i‖⁻¹ ^ 5) * hw i j
      - (m i * m j * ⟪V t j - V t i, V t j - V t i⟫) * h2
      + (m i * m j * w * ⟪X t j - X t i, X t j - X t i⟫) * h2 + (m i * m j * w) * h1
  have hge : ∀ i j, w * ⟪X t j - X t i, X t j - X t i⟫ ≤ ⟪V t j - V t i, V t j - V t i⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    have h1 : 0 < ⟪X t j - X t i, X t j - X t i⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (h.ne t ht j i (Ne.symm hij)))
    refine le_of_mul_le_mul_left ?_ h1
    nlinarith [hw i j, sq_nonneg ⟪X t j - X t i, V t j - V t i⟫]
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) ⟨a, mem_univ a⟩
  have hVV : ∑ i, m i * ⟪V t i, V t i⟫ = P / 2 := by
    rw [h.kinetic hJ hI t ht, hP, virial]; ring
  have hwI : w * I ≤ P / 2 := by
    have h1 := huygens m (X t) (hx t ht)
    have h2 := huygens m (V t) (hv t ht)
    rw [hI t ht] at h1
    rw [hVV] at h2
    have h3 : w * ∑ i, ∑ j, m i * m j * ⟪X t j - X t i, X t j - X t i⟫ ≤
        ∑ i, ∑ j, m i * m j * ⟪V t j - V t i, V t j - V t i⟫ := by
      simp only [mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hge i j) (mul_pos (hm i) (hm j)).le
      linarith
    rw [h1, h2] at h3
    refine le_of_mul_le_mul_left (a := 2 * ∑ i, m i) ?_ (by linarith)
    linarith
  refine h.main_slow hm hJ hc hI0 hI ht (U := P / 2) (by linarith) (by ring) ?_
  rw [hslow]
  have h1 : w ≤ P / 2 / I := (le_div_iff₀ hI0).2 hwI
  have h2 := mul_le_mul_of_nonneg_right h1 hPp.le
  calc w * P ≤ P / 2 / I * P := h2
    _ = 2 * ((P / 2) ^ 2 / I) := by ring

end Coll

section Bridge

open scoped RealInnerProductSpace Topology
open Finset OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

variable {n d : ℕ}

lemma sum_acc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin n → ℝ)
    (x : Fin n → E) : ∑ i, m i • acc m x i = 0 := by
  have h : ∑ i, m i • acc m x i = -∑ i, m i • acc m x i := by
    unfold acc
    simp only [smul_sum]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev (x i) (x j)]
    module
  have h2 : (2:ℝ) • ∑ i, m i • acc m x i = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The position `x i` minus the centre of mass of `x`. -/
noncomputable def cen (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) := x i - centreOfMass m x

lemma cen_sub (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    cen m x j - cen m x i = x j - x i := by unfold cen; abel

lemma acc_cen (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    acc m (cen m x) i = acc m x i := by unfold acc; simp only [cen_sub]

lemma sum_cen {m : Fin n → ℝ} (hM : ∑ i, m i ≠ 0) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i, m i • cen m x i = 0 := by
  unfold cen centreOfMass
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]

lemma newton_acc {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {J : Set ℝ}
    {q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsNewtonianSolution m J q) {t : ℝ} (ht : t ∈ J)
    (i : Fin n) : deriv (deriv q) t i = acc m (q t) i := by
  have h := (hq t ht).2.2.2 i
  have h1 : m i • acc m (q t) i =
      ∑ j ∈ univ.erase i, (m i * m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i) := by
    unfold acc
    rw [smul_sum, ← add_sum_erase _ _ (mem_univ i)]
    simp only [sub_self, smul_zero, zero_add, smul_smul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [inv_pow]; ring
  rw [← h1] at h
  exact smul_right_injective _ (hm i).ne' h

lemma hasDerivAt_cen {m : Fin n → ℝ} {x : ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    {x' : Fin n → EuclideanSpace ℝ (Fin d)} {t : ℝ} (h : HasDerivAt x x' t) (i : Fin n) :
    HasDerivAt (fun s => cen m (x s) i) (cen m x' i) t := by
  have h1 := hasDerivAt_pi.1 h
  unfold cen centreOfMass
  exact (h1 i).fun_sub ((HasDerivAt.fun_sum fun j _ => (h1 j).fun_const_smul (m j)).fun_const_smul _)

lemma toSol {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {J : Set ℝ}
    {q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsNewtonianSolution m J q) :
    Sol m J (fun t => cen m (q t)) (fun t => cen m (deriv q t)) := by
  refine ⟨fun t ht i => hasDerivAt_cen (hq t ht).1.hasDerivAt i, fun t ht i => ?_, fun t ht i j hij he => ?_⟩
  · refine (hasDerivAt_cen (hq t ht).2.1.hasDerivAt i).congr_deriv ?_
    have h1 : deriv (deriv q) t = fun i => acc m (q t) i := funext fun i => newton_acc hm hq ht i
    rw [h1, acc_cen]
    unfold cen centreOfMass
    rw [sum_acc, smul_zero, sub_zero]
  · exact (hq t ht).2.2.1 i j hij (by simpa [cen] using he)

lemma stationary_inner {m : Fin n → ℝ} {J : Set ℝ}
    {q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsNewtonianSolution m J q) {t : ℝ} (ht : t ∈ J)
    (hs : ∀ i j : Fin n, deriv (fun s => dist (q s i) (q s j)) t = 0) (i j : Fin n) :
    ⟪cen m (q t) j - cen m (q t) i, cen m (deriv q t) j - cen m (deriv q t) i⟫ = 0 := by
  rw [cen_sub, cen_sub]
  by_cases hij : j = i
  · subst hij; simp
  have h1 := hasDerivAt_pi.1 (hq t ht).1.hasDerivAt
  have hR := (h1 j).fun_sub (h1 i)
  have hne : q t j - q t i ≠ 0 := sub_ne_zero.2 ((hq t ht).2.2.1 j i hij)
  have hd : DifferentiableAt ℝ (fun s => ‖q s j - q s i‖) t := hR.differentiableAt.norm ℝ hne
  have h0 : HasDerivAt (fun s => ‖q s j - q s i‖) 0 t := by
    have := hs j i
    simp only [dist_eq_norm] at this
    rw [← this]; exact hd.hasDerivAt
  have h2 := hR.norm_sq.unique (h0.fun_pow 2)
  simpa using h2

theorem proof_of_H1 :
    OMA.R_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016_R1.H1 := by
  intro n d hn hd m hm J hJ hoc hne q hq hI hcase
  have hc : IsPreconnected J := hoc.isPreconnected
  have hsol := toSol hm hq
  obtain ⟨t₀, ht₀⟩ := hne
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) ⟨a, mem_univ a⟩
  have hIn : ∀ t ∈ J, ∑ i, m i * ⟪cen m (q t) i, cen m (q t) i⟫ = momentOfInertia m (q t₀) := by
    intro t ht
    rw [← hI t ht t₀ ht₀]
    unfold momentOfInertia cen
    simp only [real_inner_self_eq_norm_sq]
  have hI0 : 0 < momentOfInertia m (q t₀) := by
    rw [← hIn t₀ ht₀]
    have hnn : ∀ i ∈ univ, 0 ≤ m i * ⟪cen m (q t₀) i, cen m (q t₀) i⟫ :=
      fun i _ => mul_nonneg (hm i).le real_inner_self_nonneg
    refine lt_of_le_of_ne (sum_nonneg hnn) fun h0 => ?_
    have hz : ∀ i, cen m (q t₀) i = 0 := fun i => inner_self_eq_zero.1
      ((mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h0.symm i (mem_univ i))).resolve_left (hm i).ne')
    exact hsol.ne t₀ ht₀ a b hab (by simp only [hz])
  have hUp : ∀ t ∈ J, 0 < ∑ i, ∑ j, m i * m j * ‖cen m (q t) j - cen m (q t) i‖⁻¹ := by
    intro t ht
    have hnn : ∀ i j, 0 ≤ m i * m j * ‖cen m (q t) j - cen m (q t) i‖⁻¹ :=
      fun i j => mul_nonneg (mul_pos (hm i) (hm j)).le (inv_nonneg.2 (norm_nonneg _))
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j) ⟨a, mem_univ a, ?_⟩
    refine sum_pos' (fun j _ => hnn a j) ⟨b, mem_univ b, ?_⟩
    exact mul_pos (mul_pos (hm a) (hm b))
      (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (hsol.ne t ht b a hab.symm))))
  have fin : ∀ t ∈ J, (∀ s ∈ J, ∀ i j, ‖cen m (q s) j - cen m (q s) i‖ = ‖cen m (q t) j - cen m (q t) i‖) →
      ∀ i j : Fin n, ∀ s ∈ J, ∀ t ∈ J, dist (q s i) (q s j) = dist (q t i) (q t j) := by
    intro t _ h i j s hs r hr
    have h1 := h s hs j i
    have h2 := h r hr j i
    simp only [cen_sub] at h1 h2
    rw [dist_eq_norm, dist_eq_norm, h1, h2]
  have central : ∀ t ∈ J, (∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) →
      ∃ l : ℝ, ∀ i, acc m (cen m (q t)) i = l • cen m (q t) i := by
    rintro t ht ⟨l, hl⟩
    exact ⟨l, fun i => by rw [acc_cen, ← newton_acc hm hq ht]; exact hl i⟩
  rcases hcase with ⟨t, ht, hs, hcen | ⟨h2, hcol⟩⟩ | hcen | hcol
  · refine fin t ht ?_
    obtain ⟨l, hl⟩ := central t ht hcen
    have hs' := stationary_inner (m := m) hq ht hs
    have hv := virial m (cen m (q t))
    have hlI : ∑ i, m i * ⟪cen m (q t) i, acc m (cen m (q t)) i⟫ = l * momentOfInertia m (q t₀) := by
      rw [← hIn t ht, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hl, inner_smul_right]; ring
    rw [hlI] at hv
    have hUt := hUp t ht
    have hneg : 0 < -l := by
      rw [hv] at hUt
      by_contra hcon
      have := mul_nonneg (show 0 ≤ l by linarith) hI0.le
      linarith
    have hl' : ∀ i, acc m (cen m (q t)) i = -(-l) • cen m (q t) i := fun i => by rw [hl, neg_neg]
    obtain ⟨hB, hW⟩ := hsol.rigid_data hm hJ hIn ht (U := -l * momentOfInertia m (q t₀))
      (by rw [hv]; ring) hl' hs'
    exact hsol.rigid hJ hc ht hneg hl' hs' hB hW
  · subst h2
    refine fin t ht ?_
    have hex : ∃ c, cr (cen m (q t) b - cen m (q t) a) (cen m (q t) c - cen m (q t) a) ≠ 0 := by
      by_contra! hall
      refine hcol ((collinear_iff_of_mem (Set.mem_range_self a)).2 ⟨q t b - q t a, ?_⟩)
      rintro _ ⟨c, rfl⟩
      have h1 := hall c
      simp only [cen_sub] at h1
      have hne : q t b - q t a ≠ 0 := sub_ne_zero.2 ((hq t ht).2.2.1 b a hab.symm)
      have hp : ⟪q t b - q t a, q t b - q t a⟫ ≠ 0 := inner_self_ne_zero.2 hne
      refine ⟨⟪q t b - q t a, q t c - q t a⟫ / ⟪q t b - q t a, q t b - q t a⟫, ?_⟩
      rw [vadd_eq_add, ← sub_eq_iff_eq_add]
      generalize q t b - q t a = u at *
      generalize q t c - q t a = v at *
      rw [inner2] at hp
      unfold cr at h1
      rw [inner2, inner2]
      ext k
      fin_cases k
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
        rw [div_mul_eq_mul_div, eq_div_iff hp]
        linear_combination (-(u 1)) * h1
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        rw [div_mul_eq_mul_div, eq_div_iff hp]
        linear_combination (u 0) * h1
    obtain ⟨c, hd'⟩ := hex
    exact hsol.main_plane hm hJ hc hIn ht (sum_cen hM.ne' _) (sum_cen hM.ne' _)
      (stationary_inner (m := m) hq ht hs) hd'
  · exact fin t₀ ht₀ fun s hs => hsol.main_central hm hJ hc hI0 hIn hUp
      (fun t ht => central t ht (hcen t ht)) s hs t₀ ht₀
  · refine fin t₀ ht₀ (hsol.main_collinear hm hJ hc hI0 hIn (fun t _ => sum_cen hM.ne' _)
      (fun t _ => sum_cen hM.ne' _) hUp hab (fun t ht i => ?_) ht₀)
    simp only [cen_sub]
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_range_self a)).1 (hcol t ht)
    obtain ⟨r, hr⟩ := hv _ (Set.mem_range_self b)
    obtain ⟨r', hr'⟩ := hv _ (Set.mem_range_self i)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add] at hr hr'
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      exact (hq t ht).2.2.1 b a hab.symm (sub_eq_zero.1 hr)
    exact ⟨r' / r, by rw [hr, hr', smul_smul, div_mul_cancel₀ _ hr0]⟩

end Bridge

end SaariSplit

theorem OMA.solution : OMA.R_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016_R1.H1 :=
  SaariSplit.proof_of_H1
