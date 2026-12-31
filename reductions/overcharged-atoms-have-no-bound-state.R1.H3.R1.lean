import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1

-- Reduction overcharged-atoms-have-no-bound-state.R1.H3.R1
-- Credit: @PythonProgrammer77
-- Nam, Conjecture 7. Lenzmann and Lewin, arXiv:1207.6898, Section 4.2.
-- Sum the smoothed angular interaction before discarding the diagonal.

namespace OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1

open OMA.S_overcharged_atoms_have_no_bound_state

-- Consequence of the weighted virial estimate in the parent reduction.
def H1 : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → 1 ≤ N →
    ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ),
    E < 0 → IsEigenfunction (Z : ℝ) E ψ →
    ∀ c : ℝ, (∀ x : Fin N → E3, Function.Injective x →
      c ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then
        inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) → c ≤ N * (Z : ℝ)

-- A purely geometric positivity problem. At radius ratio u, the l-th
-- Legendre coefficient before damping is (l+1)u^l - l u^(l+1).
-- Damping by a^(2*l) makes the diagonal finite.
def H2 : Prop :=
  ∀ (N : ℕ) (x : Fin N → E3), Function.Injective x →
    ∀ a : ℝ, 0 < a → a < 1 →
      a*N*(N - 1/(1-a^2)) ≤
        ∑ i : Fin N, ∑ j : Fin N, if i < j then
          let R := max ‖x i‖ ‖x j‖
          let r := min ‖x i‖ ‖x j‖
          let q := R/a-a*r
          let s := Real.sqrt (‖x i - x j‖^2 - (R-r)^2 + q^2)
          (R+r)/s + (R-r)*q*(R/a+a*r)/s^3
        else 0

-- Remaining spectral range.
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z N : ℕ, 1 ≤ Z → (Z : ℝ) + C < N →
    (N : ℝ) ≤ 2*Z + 2*Real.sqrt Z + 4/5 →
    ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ),
      E < 0 → ¬ IsEigenfunction (Z : ℝ) E ψ

-- Adapted from @kkvirani, reductions/overcharged-atoms-have-no-bound-state.R1.lean
private lemma lenzmann_lewin_pair_identity (x y : E3) :
    inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) =
      ((‖x‖ + ‖y‖) / 2) * (‖x - y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2) := by
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hlhs : inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) =
      ‖x‖ ^ 3 + ‖y‖ ^ 3 - (‖x‖ + ‖y‖) * inner ℝ x y := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [hlhs, hsub]
  ring

-- The two-square argument controls the angular smoothing even at
-- small separation, without differentiating the singular kernel.
lemma compare (A B d s p q : ℝ)
    (hd : 0 < d) (hdA : d ≤ A) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hs : 0 ≤ s) (hshift : s^2 = d^2-p^2+q^2)
    (hB : B^2-s^2 = A^2-d^2) :
    A/s + p*q*B/s^3 ≤ A*(d^2+p^2)/d^3 := by
  have hds : d ≤ s := by nlinarith
  have hs' : 0 < s := hd.trans_le hds
  have hA : 0 < A := hd.trans_le hdA
  have hq := hp.trans hpq
  have hbd : B*d ≤ A*s := by
    have h : (A*s)^2 - (B*d)^2 = (A^2-d^2)*(s^2-d^2) := by
      linear_combination -d^2 * hB
    have nn : 0 ≤ (A^2-d^2)*(s^2-d^2) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    nlinarith [mul_pos hA hs']
  calc
    _ ≤ A/s + p*q*A/(d*s^2) := by
      apply add_le_add le_rfl
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hbd (mul_nonneg hp hq)]
    _ ≤ A/d*(1+p^2/s^2) := by
      have h : d*s+p*q ≤ s^2+p^2 := by
        nlinarith only [sq_nonneg (s-d),sq_nonneg (p-q),hshift]
      field_simp
      linarith only [h]
    _ ≤ A/d*(1+p^2/d^2) := by gcongr
    _ = _ := by field_simp

lemma pair (x y : E3) (hne : x ≠ y) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let R := max ‖x‖ ‖y‖
    let r := min ‖x‖ ‖y‖
    let q := R/a-a*r
    let s := Real.sqrt (‖x-y‖^2-(R-r)^2+q^2)
    (R+r)/s + (R-r)*q*(R/a+a*r)/s^3 ≤
      2 * (inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) / ‖x-y‖ ^ 3) := by
  intro R r q s
  have hR : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  have hr : 0 ≤ r := le_min (norm_nonneg _) (norm_nonneg _)
  have hsum : R+r = ‖x‖+‖y‖ := max_add_min _ _
  have hrR : r ≤ R := (min_le_left ..).trans (le_max_left ..)
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hq : R-r ≤ q := by
    dsimp [q]
    have : R ≤ R/a := (le_div_iff₀ ha).mpr (by nlinarith)
    nlinarith
  have hs : s^2 = ‖x-y‖^2-(R-r)^2+q^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg ‖x-y‖])
  have shift : (R/a+a*r)^2-s^2 = (R+r)^2-‖x-y‖^2 := by
    rw [hs]
    dsimp [q]; field_simp; ring
  have hsq : (R-r)^2 = (‖x‖-‖y‖)^2 := by
    dsimp [R,r]
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h,min_eq_left h]; ring
    · rw [max_eq_left h,min_eq_right h]
  refine (compare (R+r) (R/a+a*r) ‖x-y‖ s (R-r) q hd
    (hsum.symm ▸ norm_sub_le x y) (by linarith) hq (Real.sqrt_nonneg _) hs shift).trans_eq ?_
  rw [lenzmann_lewin_pair_identity,hsq,hsum]
  ring

lemma geometric (pd : H2) (N : ℕ) (x : Fin N → E3)
    (hx : Function.Injective x) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    a*N*(N - 1/(1-a^2))/2 ≤
      ∑ i : Fin N, ∑ j : Fin N, if i < j then
        inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ 2]
  refine (pd N x hx a ha ha1).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact pair (x i) (x j) (hx.ne (ne_of_lt h)) a ha ha1
  · simp

lemma optimize (t n : ℝ) (ht : 1 ≤ t) (hn : 0 < n)
    (hall : ∀ a : ℝ, 0 < a → a < 1 → a*n*(n-1/(1-a^2))/2 ≤ n*t^2) :
    n ≤ 2*t^2 + 2*t + 4/5 := by
  have hp : 0 < t := by linarith
  let a := 2*t/(2*t+1)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one (by positivity : 0 < 2*t+1)).mpr (by linarith)
  have h : n ≤ 2*t^2/a + 1/(1-a^2) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ ha]
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [hall a ha ha1]
  have e : 2*t^2/a = 2*t^2+t := by dsimp [a]; field_simp
  have id : 1/(1-a^2) = (2*t+1)^2/(4*t+1) := by
    have ha2 : 0 < 1-a^2 := by nlinarith
    rw [div_eq_div_iff ha2.ne' (by positivity)]
    dsimp [a]; field_simp; ring
  have last : (2*t+1)^2/(4*t+1) ≤ t+4/5 := by
    rw [div_le_iff₀ (by positivity : 0 < 4*t+1)]
    nlinarith
  rw [e,id] at h
  linarith

lemma countBound (vir : H1) (pd : H2)
    (Z N : ℕ) (hz : 1 ≤ Z) (hn : 1 ≤ N)
    (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (he : E < 0) (eig : IsEigenfunction (Z : ℝ) E ψ) :
    (N : ℝ) ≤ 2*Z + 2*Real.sqrt Z + 4/5 := by
  have hzn : (1:ℝ) ≤ Z := by exact_mod_cast hz
  have ht : 1 ≤ Real.sqrt Z := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hzn
  have sq : (Real.sqrt Z)^2 = (Z:ℝ) := Real.sq_sqrt (by positivity)
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := optimize (Real.sqrt Z) N ht pos (by
    intro a ha ha1
    rw [sq]
    exact vir Z N hz hn E ψ he eig _ (fun x hx => geometric pd N x hx a ha ha1))
  rwa [sq] at h

theorem main : H1 → H2 → H3 → OMA.R_overcharged_atoms_have_no_bound_state_R1.H3 := by
  rintro vir pd ⟨C,hC,h⟩
  refine ⟨C,hC,?_⟩
  intro Z N hz hN _ E ψ he eig
  have hn : 1 ≤ N := by
    have hpos : (0:ℝ) < N := by linarith [(show (0:ℝ) ≤ Z by positivity)]
    exact_mod_cast hpos
  exact h Z N hz hN (countBound vir pd Z N hz hn E ψ he eig) E ψ he eig

end OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1
