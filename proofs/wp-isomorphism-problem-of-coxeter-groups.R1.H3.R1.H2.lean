import OMAReductions.R_wp_isomorphism_problem_of_coxeter_groups_R1_H3_R1
import Mathlib

namespace On13Coxeter

open Matrix Function List

section TitsReal

variable {n : ℕ} (M : CoxeterMatrix (Fin n))

private noncomputable def c (i j : Fin n) : ℝ :=
  if i = j then 1 else if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

private lemma c_diag (i : Fin n) : c M i i = 1 := by
  simp [c]

private lemma c_symm (i j : Fin n) : c M i j = c M j i := by
  unfold c
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), M.symmetric i j]

private noncomputable def lForm (i : Fin n) (v : Fin n → ℝ) : ℝ :=
  ∑ b, c M i b * v b

private noncomputable def reflVec (i : Fin n) (v : Fin n → ℝ) : Fin n → ℝ :=
  v - (2 * lForm M i v) • Pi.single i (1 : ℝ)

private noncomputable def reflMat (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i then 2 * c M i b else 0)

private lemma lForm_single (i k : Fin n) : lForm M i (Pi.single k (1 : ℝ)) = c M i k := by
  simp [lForm, Pi.single_apply]

private lemma lForm_add (i : Fin n) (u v : Fin n → ℝ) :
    lForm M i (u + v) = lForm M i u + lForm M i v := by
  simp [lForm, mul_add, Finset.sum_add_distrib]

private lemma lForm_sub (i : Fin n) (u v : Fin n → ℝ) :
    lForm M i (u - v) = lForm M i u - lForm M i v := by
  simp [lForm, mul_sub, Finset.sum_sub_distrib]

private lemma lForm_smul (i : Fin n) (r : ℝ) (v : Fin n → ℝ) :
    lForm M i (r • v) = r * lForm M i v := by
  simp [lForm, Finset.mul_sum, mul_left_comm]

private lemma reflMat_mulVec (i : Fin n) (v : Fin n → ℝ) :
    reflMat M i *ᵥ v = reflVec M i v := by
  ext a
  simp only [reflMat, Matrix.mulVec, dotProduct, Matrix.of_apply, reflVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, lForm]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  by_cases ha : a = i
  · subst ha; simp [Finset.mul_sum, mul_assoc]
  · simp [ha]

private lemma reflMat_mulVec_single (i k : Fin n) :
    reflMat M i *ᵥ Pi.single k (1 : ℝ) = Pi.single k (1 : ℝ) - (2 * c M i k) • Pi.single i (1 : ℝ) := by
  rw [reflMat_mulVec, reflVec, lForm_single]

private lemma lForm_reflVec (i : Fin n) (v : Fin n → ℝ) :
    lForm M i (reflVec M i v) = -lForm M i v := by
  rw [reflVec, lForm_sub, lForm_smul, lForm_single, c_diag]
  ring

private lemma reflMat_sq (i : Fin n) : reflMat M i * reflMat M i = 1 := by
  ext a b
  have h : (reflMat M i * reflMat M i) *ᵥ Pi.single b (1 : ℝ) = Pi.single b (1 : ℝ) := by
    rw [← Matrix.mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, reflVec, lForm_reflVec, reflVec]
    simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have ha := congrFun h a
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using ha

private lemma reflMat_dihedral (i j : Fin n) :
    (reflMat M i * reflMat M j) ^ M i j = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, reflMat_sq]
  by_cases hm0 : M i j = 0
  · rw [hm0, pow_zero]
  have hm2 : 2 ≤ M i j := by
    have hne1 := M.off_diagonal i j hij
    omega
  set m := M i j
  set θ : ℝ := Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθ_le : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (by exact_mod_cast hm2)
  have hθ_lt : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcij : c M i j = -Real.cos θ := by simp [c, hij, hm0, θ, m]
  have hcji : c M j i = -Real.cos θ := by rw [c_symm, hcij]
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hRi_pair : ∀ x y : ℝ, reflMat M i *ᵥ (x • ei + y • ej) =
      (-x + 2 * Real.cos θ * y) • ei + y • ej := by
    intro x y
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      reflMat_mulVec_single, reflMat_mulVec_single, c_diag, hcij]
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hRj_pair : ∀ x y : ℝ, reflMat M j *ᵥ (x • ei + y • ej) =
      x • ei + (2 * Real.cos θ * x - y) • ej := by
    intro x y
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      reflMat_mulVec_single, reflMat_mulVec_single, c_diag, hcji]
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) - (p.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_inj : Function.Injective z := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have him := congrArg Complex.im h
    simp only [z, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    have hy : y₁ = y₂ := by
      have hmul : (y₁ - y₂) * Real.sin θ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact (hsin_ne h0).elim
    subst hy
    have hre := congrArg Complex.re h
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re] at hre
    exact Prod.ext (by linarith) rfl
  let rot : ℂ := Complex.exp (-((2 * θ : ℝ) : ℂ) * Complex.I)
  have hstep_z : ∀ x y : ℝ,
      let y' := 2 * Real.cos θ * x - y
      let x' := -x + 2 * Real.cos θ * y'
      z (x', y') = rot * z (x, y) := by
    intro x y y' x'
    have hcos : 2 * Complex.cos (θ : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
      have hneg : Complex.exp (-((θ : ℂ) * Complex.I)) =
          Complex.cos θ - Complex.sin θ * Complex.I := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast
        ring
      rw [Complex.exp_mul_I, hneg]
      ring
    have hexp2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hrot : rot = Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      dsimp [rot]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrot2 : rot * Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [hrot, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    dsimp [z, x', y']
    push_cast
    rw [hcos]
    calc
      ((-x : ℂ) + (Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))) *
          ((Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))) * ↑x - ↑y) -
          ((Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))) * ↑x - ↑y) *
            Complex.exp (↑θ * Complex.I))
        = (↑x * (Complex.exp (↑θ * Complex.I) * Complex.exp (-(↑θ * Complex.I)) - 1)) +
            (↑x * Complex.exp (-(↑θ * Complex.I)) - ↑y) * Complex.exp (-(↑θ * Complex.I)) := by ring
      _ = (↑x * Complex.exp (-(↑θ * Complex.I)) - ↑y) * Complex.exp (-(↑θ * Complex.I)) := by
          rw [hexp2, sub_self, mul_zero, zero_add]
      _ = rot * (↑x - ↑y * Complex.exp (↑θ * Complex.I)) := by
          rw [sub_mul, mul_assoc, ← hrot, ← hrot2]
          ring
  have hpow_pair : ∀ (k : ℕ) (x y : ℝ), ∃ xk yk : ℝ,
      ((reflMat M i * reflMat M j) ^ k) *ᵥ (x • ei + y • ej) = xk • ei + yk • ej ∧
      z (xk, yk) = rot ^ k * z (x, y) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact ⟨x, y, by simp, by simp⟩
    | succ k ih =>
      intro x y
      obtain ⟨xk, yk, hvec, hz⟩ := ih x y
      let y' := 2 * Real.cos θ * xk - yk
      let x' := -xk + 2 * Real.cos θ * y'
      refine ⟨x', y', ?_, ?_⟩
      · rw [pow_succ', ← Matrix.mulVec_mulVec, hvec, ← Matrix.mulVec_mulVec,
          hRj_pair, hRi_pair]
      · rw [pow_succ', mul_assoc, ← hz]
        exact hstep_z xk yk
  have hrot_m : rot ^ m = 1 := by
    dsimp [rot]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (-((2 * θ : ℝ) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by
      dsimp [θ]
      push_cast
      field_simp [hm_pos.ne']
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hvec_m : ∀ v : Fin n → ℝ, ((reflMat M i * reflMat M j) ^ m) *ᵥ v = v := by
    intro v
    let α := (lForm M i v + Real.cos θ * lForm M j v) / Real.sin θ ^ 2
    let β := (Real.cos θ * lForm M i v + lForm M j v) / Real.sin θ ^ 2
    let w := v - α • ei - β • ej
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hli : lForm M i w = 0 := by
      dsimp [w]
      rw [lForm_sub, lForm_sub, lForm_smul, lForm_smul, lForm_single, lForm_single, c_diag, hcij]
      dsimp [α, β]
      field_simp [hsin_ne]
      linear_combination (lForm M i v) * hsc
    have hlj : lForm M j w = 0 := by
      dsimp [w]
      rw [lForm_sub, lForm_sub, lForm_smul, lForm_smul, lForm_single, lForm_single, c_diag, hcji]
      dsimp [α, β]
      field_simp [hsin_ne]
      linear_combination (lForm M j v) * hsc
    have hwi : reflMat M i *ᵥ w = w := by
      rw [reflMat_mulVec, reflVec, hli]
      simp
    have hwj : reflMat M j *ᵥ w = w := by
      rw [reflMat_mulVec, reflVec, hlj]
      simp
    have hwk : ∀ k : ℕ, ((reflMat M i * reflMat M j) ^ k) *ᵥ w = w := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, ← Matrix.mulVec_mulVec, hwj, hwi]
    have hv_eq : v = (α • ei + β • ej) + w := by
      dsimp [w]
      abel
    obtain ⟨xm, ym, hpm, hzm⟩ := hpow_pair m α β
    rw [hrot_m, one_mul] at hzm
    have hpair_eq := hz_inj hzm
    have hxm : xm = α := congrArg Prod.fst hpair_eq
    have hym : ym = β := congrArg Prod.snd hpair_eq
    rw [hv_eq, Matrix.mulVec_add, hpm, hxm, hym, hwk m, ← hv_eq]
  ext a b
  have ha := congrFun (hvec_m (Pi.single b 1)) a
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using ha

private lemma reflMat_isLiftable : CoxeterMatrix.IsLiftable M (reflMat M) := by
  intro i j
  exact reflMat_dihedral M i j

private noncomputable def titsRep : M.Group →* Matrix (Fin n) (Fin n) ℝ :=
  M.toCoxeterSystem.lift ⟨reflMat M, reflMat_isLiftable M⟩

private lemma titsRep_simple (i : Fin n) :
    titsRep M (M.simple i) = reflMat M i :=
  M.toCoxeterSystem.lift_apply_simple (reflMat_isLiftable M) i

private def Positive (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ k, 0 ≤ v k

private lemma positive_single (i : Fin n) : Positive (Pi.single i (1 : ℝ)) := by
  refine ⟨?_, fun k => ?_⟩
  · intro h
    have hi := congrFun h i
    simp at hi
  · by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

private lemma positive_linear {u v : Fin n → ℝ} (hu : Positive u) (hv : Positive v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    Positive (a • u + b • v) := by
  refine ⟨?_, fun k => add_nonneg (mul_nonneg ha (hu.2 k)) (mul_nonneg hb (hv.2 k))⟩
  intro h
  rcases hab with ha_pos | hb_pos
  · apply hu.1
    ext k
    have hk := congrFun h k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
    have hzero : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left ha_pos.ne'
  · apply hv.1
    ext k
    have hk := congrFun h k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
    have hzero : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hb_pos.ne'

private lemma alt_action (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      (M i j ≠ 0 → k < M i j → True) ∧
      ((M i j = 0 ∨ k < M i j) →
        titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) *ᵥ
          Pi.single i (1 : ℝ) = a • Pi.single i 1 + b • Pi.single j 1) := by
  by_cases hm0 : M i j = 0
  · have hstep : ∀ k : ℕ,
        titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) *ᵥ
          Pi.single i (1 : ℝ) =
        if Even k then ((k + 1 : ℕ) : ℝ) • Pi.single i 1 + (k : ℝ) • Pi.single j 1
        else (k : ℝ) • Pi.single i 1 + ((k + 1 : ℕ) : ℝ) • Pi.single j 1 := by
      intro k
      induction k with
      | zero =>
        rw [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, map_one, Matrix.one_mulVec]
        simp
      | succ k ih =>
        rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
          ← Matrix.mulVec_mulVec, ih,
          show M.toCoxeterSystem.simple (if Even k then j else i) =
            M.simple (if Even k then j else i) from rfl,
          titsRep_simple]
        have hci : c M i j = -1 := by simp [c, hij, hm0]
        have hcj : c M j i = -1 := by rw [c_symm, hci]
        by_cases hk : Even k
        · have hk1 : ¬ Even (k + 1) := by simp [hk]
          simp only [hk, hk1, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
            reflMat_mulVec_single, c_diag, hcj]
          ext r
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
            Nat.cast_one]
          ring
        · have hk1 : Even (k + 1) := Nat.not_even_iff_odd.mp hk |>.add_one
          simp only [hk, hk1, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
            reflMat_mulVec_single, c_diag, hci]
          ext r
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
            Nat.cast_one]
          ring
    by_cases hk : Even k
    · refine ⟨((k + 1 : ℕ) : ℝ), (k : ℝ), by positivity, by positivity,
        Or.inl (by positivity), fun _ _ => trivial, fun _ => ?_⟩
      simpa [hk] using hstep k
    · refine ⟨(k : ℝ), ((k + 1 : ℕ) : ℝ), by positivity, by positivity,
        Or.inr (by positivity), fun _ _ => trivial, fun _ => ?_⟩
      simpa [hk] using hstep k
  · have hm2 : 2 ≤ M i j := by
      have hne1 := M.off_diagonal i j hij
      omega
    set m := M i j
    set θ : ℝ := Real.pi / (m : ℝ)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
    have hθ_le : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast hm2)
    have hθ_lt : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hci : c M i j = -Real.cos θ := by simp [c, hij, hm0, θ, m]
    have hcj : c M j i = -Real.cos θ := by rw [c_symm, hci]
    have htrig : ∀ t : ℕ,
        2 * Real.cos θ * Real.sin (((t + 1 : ℕ) : ℝ) * θ) - Real.sin ((t : ℝ) * θ) =
          Real.sin (((t + 2 : ℕ) : ℝ) * θ) := by
      intro t
      have h1 : (((t + 2 : ℕ) : ℝ) * θ) = ((t + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((t : ℝ) * θ) = ((t + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    have hstep : ∀ t : ℕ,
        titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j t)) *ᵥ
          Pi.single i (1 : ℝ) =
        if Even t then
          (Real.sin (((t + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single i 1 +
            (Real.sin ((t : ℝ) * θ) / Real.sin θ) • Pi.single j 1
        else
          (Real.sin ((t : ℝ) * θ) / Real.sin θ) • Pi.single i 1 +
            (Real.sin (((t + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single j 1 := by
      intro t
      induction t with
      | zero =>
        rw [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, map_one, Matrix.one_mulVec]
        simp [hsin_pos.ne']
      | succ t ih =>
        rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
          ← Matrix.mulVec_mulVec, ih,
          show M.toCoxeterSystem.simple (if Even t then j else i) =
            M.simple (if Even t then j else i) from rfl,
          titsRep_simple]
        have htri := htrig t
        by_cases ht : Even t
        · have ht1 : ¬ Even (t + 1) := by simp [ht]
          simp only [ht, ht1, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
            reflMat_mulVec_single, c_diag, hcj]
          ext r
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hcalc : 2 * Real.cos θ * (Real.sin (((t + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
              Real.sin ((t : ℝ) * θ) / Real.sin θ =
              Real.sin (((t + 2 : ℕ) : ℝ) * θ) / Real.sin θ := by
            rw [← mul_div_assoc, div_sub_div_same, htri]
          rw [← hcalc]
          ring
        · have ht1 : Even (t + 1) := Nat.not_even_iff_odd.mp ht |>.add_one
          simp only [ht, ht1, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
            reflMat_mulVec_single, c_diag, hci]
          ext r
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hcalc : 2 * Real.cos θ * (Real.sin (((t + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
              Real.sin ((t : ℝ) * θ) / Real.sin θ =
              Real.sin (((t + 2 : ℕ) : ℝ) * θ) / Real.sin θ := by
            rw [← mul_div_assoc, div_sub_div_same, htri]
          rw [← hcalc]
          ring
    by_cases hkm : k < m
    · have hk_nonneg : 0 ≤ Real.sin ((k : ℝ) * θ) / Real.sin θ := by
        apply div_nonneg _ hsin_pos.le
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
        calc (k : ℝ) * θ ≤ m * θ := mul_le_mul_of_nonneg_right hk_le hθ_pos.le
          _ = Real.pi := by dsimp [θ]; field_simp [hm_pos.ne']
      have hk1_pos : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ ∨ k + 1 = m := by
        by_cases heq : k + 1 = m
        · exact Or.inr heq
        · left
          apply div_pos _ hsin_pos
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          have hk1_lt : ((k + 1 : ℕ) : ℝ) < m := by exact_mod_cast lt_of_le_of_ne hkm heq
          calc ((k + 1 : ℕ) : ℝ) * θ < m * θ := mul_lt_mul_of_pos_right hk1_lt hθ_pos
            _ = Real.pi := by dsimp [θ]; field_simp [hm_pos.ne']
      have hk1_nonneg : 0 ≤ Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ := by
        apply div_nonneg _ hsin_pos.le
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hkm
        calc ((k + 1 : ℕ) : ℝ) * θ ≤ m * θ := mul_le_mul_of_nonneg_right hk1_le hθ_pos.le
          _ = Real.pi := by dsimp [θ]; field_simp [hm_pos.ne']
      have hpos_either : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ ∨
          0 < Real.sin ((k : ℝ) * θ) / Real.sin θ := by
        rcases hk1_pos with hpos | heq
        · exact Or.inl hpos
        · right
          have hk_pos : 0 < k := by omega
          apply div_pos _ hsin_pos
          apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hk_pos) hθ_pos)
          have hk_lt : (k : ℝ) < m := by exact_mod_cast hkm
          calc (k : ℝ) * θ < m * θ := mul_lt_mul_of_pos_right hk_lt hθ_pos
            _ = Real.pi := by dsimp [θ]; field_simp [hm_pos.ne']
      by_cases hk : Even k
      · refine ⟨_, _, hk1_nonneg, hk_nonneg, hpos_either, fun _ _ => trivial, fun _ => ?_⟩
        simpa [hk] using hstep k
      · refine ⟨_, _, hk_nonneg, hk1_nonneg, hpos_either.symm, fun _ _ => trivial, fun _ => ?_⟩
        simpa [hk] using hstep k
    · refine ⟨1, 0, by norm_num, by norm_num, Or.inl (by norm_num), fun _ h => (hkm h).elim,
        fun h => ?_⟩
      rcases h with h0 | hlt
      · exact (hm0 h0).elim
      · exact (hkm hlt).elim

private lemma tits_positive :
    ∀ (N : ℕ) (w : M.Group), M.toCoxeterSystem.length w ≤ N →
      ∀ i : Fin n, ¬ M.toCoxeterSystem.IsRightDescent w i →
        Positive (titsRep M w *ᵥ Pi.single i (1 : ℝ)) := by
  classical
  intro N
  induction N with
  | zero =>
    intro w hw i _
    have hw0 : M.toCoxeterSystem.length w = 0 := Nat.eq_zero_of_le_zero hw
    have hw1 : w = 1 := M.toCoxeterSystem.length_eq_zero_iff.mp hw0
    subst hw1
    rw [map_one, Matrix.one_mulVec]
    exact positive_single i
  | succ N ih =>
    intro w hw i hi
    by_cases hw1 : w = 1
    · subst hw1
      rw [map_one, Matrix.one_mulVec]
      exact positive_single i
    obtain ⟨j, hj⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw1
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj
    let cs := M.toCoxeterSystem
    let step : ℕ → Fin n := fun t => if Even t then j else i
    let v : ℕ → M.Group := fun t =>
      Nat.rec w (fun r vr => vr * M.simple (step r)) t
    have hv_zero : v 0 = w := rfl
    have hv_succ : ∀ t : ℕ, v (t + 1) = v t * cs.simple (step t) := fun t => rfl
    have hstop : ∃ t : ℕ, ¬ cs.IsRightDescent (v t) (step t) := by
      by_contra! hall
      have hlen_down : ∀ t : ℕ, cs.length (v t) + t = cs.length w := by
        intro t
        induction t with
        | zero => simp [hv_zero]
        | succ t iht =>
          have hdt := (cs.isRightDescent_iff).mp (hall t)
          rw [hv_succ]
          omega
      have := hlen_down (cs.length w + 1)
      omega
    let k := Nat.find hstop
    have hk_not : ¬ cs.IsRightDescent (v k) (step k) := Nat.find_spec hstop
    have hk_lt : ∀ t < k, cs.IsRightDescent (v t) (step t) := fun t ht =>
      not_not.mp (Nat.find_min hstop ht)
    have hk_pos : 1 ≤ k := by
      by_contra! h0
      have hk0 : k = 0 := by omega
      have h0d : cs.IsRightDescent (v 0) (step 0) := by simpa [v, step] using hj
      exact hk_not (hk0 ▸ h0d)
    have hlen_k : ∀ t ≤ k, cs.length (v t) + t = cs.length w := by
      intro t ht
      induction t with
      | zero => simp [hv_zero]
      | succ t iht =>
        have hdt := (cs.isRightDescent_iff).mp (hk_lt t (by omega))
        rw [hv_succ]
        have := iht (by omega)
        omega
    have hv_eq : ∀ t : ℕ,
        v t * cs.wordProd (CoxeterSystem.alternatingWord i j t) = w := by
      intro t
      induction t with
      | zero => simp [hv_zero, CoxeterSystem.alternatingWord]
      | succ t iht =>
        rw [hv_succ, CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, mul_assoc,
          ← mul_assoc (cs.simple (step t)), show step t = if Even t then j else i from rfl,
          cs.simple_mul_simple_self, one_mul, iht]
    have hvk_not_prev : ¬ cs.IsRightDescent (v k) (step (k - 1)) := by
      have hk1 : k - 1 + 1 = k := by omega
      have hprev := hk_lt (k - 1) (by omega)
      have hvk : v k = v (k - 1) * cs.simple (step (k - 1)) := by
        conv_lhs => rw [← hk1, hv_succ]
      rw [hvk]
      exact (cs.isRightDescent_iff_not_isRightDescent_mul).mp hprev
    have hvk_ni : ¬ cs.IsRightDescent (v k) i := by
      by_cases he : Even k
      · have he1 : ¬ Even (k - 1) := by
          obtain ⟨r, hr⟩ := he
          rw [show k - 1 = 2 * r - 1 by omega]
          intro h
          obtain ⟨q, hq⟩ := h
          omega
        simpa [step, he1] using hvk_not_prev
      · simpa [step, he] using hk_not
    have hvk_nj : ¬ cs.IsRightDescent (v k) j := by
      by_cases he : Even k
      · simpa [step, he] using hk_not
      · have he1 : Even (k - 1) := by
          rcases Nat.not_even_iff_odd.mp he with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        simpa [step, he1] using hvk_not_prev
    have hvk_len : cs.length (v k) ≤ N := by
      have hw' : cs.length w ≤ N + 1 := hw
      have := hlen_k k le_rfl
      omega
    have hk_bound : M i j = 0 ∨ k < M i j := by
      by_cases hm0 : M i j = 0
      · exact Or.inl hm0
      right
      by_contra! hkm
      let m := M i j
      have hm_le : m ≤ k := hkm
      have hvm_len : cs.length (v m) + m = cs.length w := hlen_k m hm_le
      have hws : w * cs.simple i =
          v m * cs.wordProd (CoxeterSystem.alternatingWord i j (m - 1)) := by
        calc
          w * cs.simple i = v m * cs.wordProd (CoxeterSystem.alternatingWord i j m) * cs.simple i := by
            rw [hv_eq m]
          _ = v m * cs.wordProd (CoxeterSystem.alternatingWord j i (m + 1)) := by
            rw [mul_assoc, CoxeterSystem.alternatingWord_succ j i m, cs.wordProd_concat]
          _ = v m * cs.wordProd (CoxeterSystem.alternatingWord i j (m * 2 - (m + 1))) := by
            rw [cs.prod_alternatingWord_eq_prod_alternatingWord_sub j i (m + 1) (by
              rw [M.symmetric]; have := M.off_diagonal i j hij; omega), M.symmetric j i]
          _ = v m * cs.wordProd (CoxeterSystem.alternatingWord i j (m - 1)) := by
            rw [show m * 2 - (m + 1) = m - 1 by omega]
      have hlt : cs.length (w * cs.simple i) < cs.length w := by
        rw [hws]
        calc
          cs.length (v m * cs.wordProd (CoxeterSystem.alternatingWord i j (m - 1)))
            ≤ cs.length (v m) + cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (m - 1))) :=
              cs.length_mul_le _ _
          _ ≤ cs.length (v m) + (CoxeterSystem.alternatingWord i j (m - 1)).length := by
              gcongr
              exact cs.length_wordProd_le _
          _ = cs.length (v m) + (m - 1) := by rw [CoxeterSystem.length_alternatingWord]
          _ < cs.length w := by
              have hne1 := M.off_diagonal i j hij
              omega
      exact hi hlt
    obtain ⟨a, b, ha, hb, hab, _, hvec⟩ := alt_action M i j hij k
    have hpi : Positive (titsRep M (v k) *ᵥ Pi.single i 1) := ih (v k) hvk_len i hvk_ni
    have hpj : Positive (titsRep M (v k) *ᵥ Pi.single j 1) := ih (v k) hvk_len j hvk_nj
    have hw_eq : w = v k * cs.wordProd (CoxeterSystem.alternatingWord i j k) := (hv_eq k).symm
    rw [hw_eq, map_mul, ← Matrix.mulVec_mulVec, hvec hk_bound, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact positive_linear hpi hpj ha hb hab

private lemma titsRep_injective : Function.Injective (titsRep M) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw1
  have hi' : ¬ M.toCoxeterSystem.IsRightDescent (w * M.simple i) i :=
    (M.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := tits_positive M (M.toCoxeterSystem.length (w * M.simple i)) (w * M.simple i)
    le_rfl i hi'
  have hact : titsRep M (w * M.simple i) *ᵥ Pi.single i (1 : ℝ) = -Pi.single i (1 : ℝ) := by
    rw [map_mul, hw, one_mul, titsRep_simple, reflMat_mulVec_single, c_diag]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring
  rw [hact] at hpos
  have hneg := hpos.2 i
  simp only [Pi.neg_apply, Pi.single_eq_same] at hneg
  linarith

end TitsReal

section CyclotomicReduction

private def coxL {n : ℕ} (M : CoxeterMatrix (Fin n)) : ℕ :=
  ∏ p : Fin n × Fin n, if M p.1 p.2 = 0 then 1 else M p.1 p.2

private lemma coxL_pos {n : ℕ} (M : CoxeterMatrix (Fin n)) : 0 < coxL M :=
  Finset.prod_pos fun p _ => by split <;> positivity

private lemma coxL_dvd {n : ℕ} (M : CoxeterMatrix (Fin n)) (i j : Fin n) (hij : M i j ≠ 0) :
    M i j ∣ coxL M := by
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
  have hd := Finset.dvd_prod_of_mem
    (fun p : Fin n × Fin n => if M p.1 p.2 = 0 then 1 else M p.1 p.2) hmem
  simpa [coxL, hij] using hd

private noncomputable def cycZeta (L : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (L : ℂ))

private lemma cycZeta_pow (L : ℕ) (hL : 0 < L) : cycZeta L ^ (2 * L) = 1 := by
  dsimp [cycZeta]
  rw [← Complex.exp_nat_mul]
  have harg : ((2 * L : ℕ) : ℂ) * (Real.pi * Complex.I / (L : ℂ)) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hL.ne']
  rw [harg, Complex.exp_two_pi_mul_I]

private noncomputable def cycSubmod (L : ℕ) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range fun k : Fin (2 * L) => cycZeta L ^ k.val)

private lemma cycZeta_mem_submod (L : ℕ) (hL : 0 < L) (m : ℕ) :
    cycZeta L ^ m ∈ cycSubmod L := by
  have hN : 0 < 2 * L := by omega
  have hmod : m % (2 * L) < 2 * L := Nat.mod_lt m hN
  have hpow_eq : cycZeta L ^ m = cycZeta L ^ (m % (2 * L)) := by
    conv_lhs => rw [← Nat.div_add_mod m (2 * L)]
    rw [pow_add, pow_mul, cycZeta_pow L hL, one_pow, one_mul]
  rw [hpow_eq]
  exact Submodule.subset_span ⟨⟨m % (2 * L), hmod⟩, rfl⟩

private lemma cycSubmod_mul_mem (L : ℕ) (hL : 0 < L) {a b : ℂ}
    (ha : a ∈ cycSubmod L) (hb : b ∈ cycSubmod L) : a * b ∈ cycSubmod L := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro x ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro y ⟨j, rfl⟩
      rw [← pow_add]
      exact cycZeta_mem_submod L hL (i.val + j.val)
    · rw [mul_zero]; exact (cycSubmod L).zero_mem
    · intro u v _ _ hu hv; rw [mul_add]; exact (cycSubmod L).add_mem hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact (cycSubmod L).smul_mem r hu
  · rw [zero_mul]; exact (cycSubmod L).zero_mem
  · intro u v _ _ hu hv; rw [add_mul]; exact (cycSubmod L).add_mem hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact (cycSubmod L).smul_mem r hu

private noncomputable def cycSubring (L : ℕ) (hL : 0 < L) : Subring ℂ where
  carrier := cycSubmod L
  zero_mem' := (cycSubmod L).zero_mem
  one_mem' := by simpa using cycZeta_mem_submod L hL 0
  add_mem' ha hb := (cycSubmod L).add_mem ha hb
  neg_mem' ha := (cycSubmod L).neg_mem ha
  mul_mem' ha hb := cycSubmod_mul_mem L hL ha hb

private lemma cycSubring_finite (L : ℕ) (hL : 0 < L) : Module.Finite ℤ (cycSubring L hL) := by
  let φ : (Fin (2 * L) → ℤ) →ₗ[ℤ] cycSubring L hL :=
    { toFun := fun f => ∑ k : Fin (2 * L), f k • ⟨cycZeta L ^ k.val, cycZeta_mem_submod L hL k.val⟩
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective φ ?_
  rintro ⟨x, hx⟩
  have hx' : x ∈ cycSubmod L := hx
  rw [cycSubmod, Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨f, rfl⟩ := hx'
  refine ⟨f, Subtype.ext ?_⟩
  change ((∑ k : Fin (2 * L),
      f k • (⟨cycZeta L ^ k.val, cycZeta_mem_submod L hL k.val⟩ : cycSubring L hL) :
      cycSubring L hL) : ℂ) = ∑ i : Fin (2 * L), f i • cycZeta L ^ i.val
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => rfl

private noncomputable def twoCR {n : ℕ} (M : CoxeterMatrix (Fin n)) (i b : Fin n) :
    cycSubring (coxL M) (coxL_pos M) :=
  if i = b then 2
  else if M i b = 0 then -2
  else -(⟨cycZeta (coxL M) ^ (coxL M / M i b),
      cycZeta_mem_submod (coxL M) (coxL_pos M) (coxL M / M i b)⟩ +
    ⟨cycZeta (coxL M) ^ (2 * coxL M - coxL M / M i b),
      cycZeta_mem_submod (coxL M) (coxL_pos M) (2 * coxL M - coxL M / M i b)⟩)

private lemma twoCR_coe {n : ℕ} (M : CoxeterMatrix (Fin n)) (i b : Fin n) :
    ((twoCR M i b : cycSubring (coxL M) (coxL_pos M)) : ℂ) = ((2 * c M i b : ℝ) : ℂ) := by
  by_cases hib : i = b
  · have h2 : ((2 : cycSubring (coxL M) (coxL_pos M)) : ℂ) = 2 := by
      simpa using map_ofNat (cycSubring (coxL M) (coxL_pos M)).subtype 2
    rw [twoCR, if_pos hib, c, if_pos hib]
    simp [h2]
  by_cases h0 : M i b = 0
  · have h2 : ((2 : cycSubring (coxL M) (coxL_pos M)) : ℂ) = 2 := by
      simpa using map_ofNat (cycSubring (coxL M) (coxL_pos M)).subtype 2
    rw [twoCR, if_neg hib, if_pos h0, c, if_neg hib, if_pos h0]
    simp [h2]
  have hL_pos : 0 < coxL M := coxL_pos M
  set L := coxL M
  set q := L / M i b
  have hq_mul : M i b * q = L := Nat.mul_div_cancel' (coxL_dvd M i b h0)
  have hq_le : q ≤ L := Nat.div_le_self L (M i b)
  have hq_le_N : q ≤ 2 * L := by omega
  have hζ_ne : cycZeta L ≠ 0 := by
    dsimp [cycZeta]
    exact Complex.exp_ne_zero _
  have hinv : cycZeta L ^ (2 * L - q) = (cycZeta L ^ q)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero q hζ_ne)).mp
    rw [← pow_add, Nat.sub_add_cancel hq_le_N, cycZeta_pow L hL_pos]
  have hζq : cycZeta L ^ q = Complex.exp (((Real.pi / (M i b : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [cycZeta]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hqm : (q : ℂ) * (Real.pi * Complex.I / (L : ℂ)) =
        ((Real.pi / (M i b : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hm0 : ((M i b : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h0
      have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL_pos.ne'
      have hqm_c : (M i b : ℂ) * (q : ℂ) = (L : ℂ) := by exact_mod_cast hq_mul
      push_cast
      field_simp [hm0, hL0]
      rw [← hqm_c]
      ring
    exact hqm
  have hζq_inv : (cycZeta L ^ q)⁻¹ =
      Complex.cos (Real.pi / (M i b : ℝ)) - Complex.sin (Real.pi / (M i b : ℝ)) * Complex.I := by
    rw [hζq, ← Complex.exp_neg,
      show -(((Real.pi / (M i b : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi / (M i b : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hleft : ((twoCR M i b : cycSubring L hL_pos) : ℂ) = -((cycZeta L ^ q : ℂ) + cycZeta L ^ (2 * L - q)) := by
    simp [twoCR, hib, h0, q, L]
  have hright : ((2 * c M i b : ℝ) : ℂ) = ((2 * (-Real.cos (Real.pi / (M i b : ℝ))) : ℝ) : ℂ) := by
    simp [c, hib, h0]
  rw [hleft, hright, hinv, hζq_inv, hζq, Complex.exp_mul_I, ← Complex.ofReal_cos]
  push_cast
  ring

private noncomputable def reflMatR {n : ℕ} (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    Matrix (Fin n) (Fin n) (cycSubring (coxL M) (coxL_pos M)) :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i then twoCR M i b else 0)

private lemma reflMatR_map {n : ℕ} (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    (reflMatR M i).map (cycSubring (coxL M) (coxL_pos M)).subtype =
      (reflMat M i).map Complex.ofReal := by
  ext a b
  simp only [Matrix.map_apply, reflMatR, reflMat, Matrix.of_apply, map_sub]
  have h1 : ((cycSubring (coxL M) (coxL_pos M)).subtype (if a = b then 1 else 0)) =
      Complex.ofReal (if a = b then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  have h2 : ((cycSubring (coxL M) (coxL_pos M)).subtype (if a = i then twoCR M i b else 0)) =
      Complex.ofReal (if a = i then 2 * c M i b else 0) := by
    split_ifs
    · simpa using twoCR_coe M i b
    · simp
  rw [h1, h2, ← Complex.ofReal_sub]

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b
  simp [Matrix.mul_apply]

private lemma map_ofReal_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero =>
    ext a b
    simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, map_ofReal_mul, ih, pow_succ]

private lemma reflMatR_isLiftable {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    CoxeterMatrix.IsLiftable M (reflMatR M) := by
  intro i j
  let sub := (cycSubring (coxL M) (coxL_pos M)).subtype
  have hinj : Function.Injective (sub.mapMatrix (m := Fin n)) := by
    intro A B h
    exact Matrix.ext fun a b => Subtype.ext (congrFun (congrFun h a) b)
  apply hinj
  rw [map_one, map_pow, map_mul]
  change ((reflMatR M i).map sub * (reflMatR M j).map sub) ^ M i j =
    (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [reflMatR_map M i, reflMatR_map M j, ← map_ofReal_mul, ← map_ofReal_pow, reflMat_dihedral M i j]
  ext a b
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private noncomputable def coxRepR {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    M.Group →* Matrix (Fin n) (Fin n) (cycSubring (coxL M) (coxL_pos M)) :=
  M.toCoxeterSystem.lift ⟨reflMatR M, reflMatR_isLiftable M⟩

private lemma coxRepR_map {n : ℕ} (M : CoxeterMatrix (Fin n)) (w : M.Group) :
    (coxRepR M w).map (cycSubring (coxL M) (coxL_pos M)).subtype =
      (titsRep M w).map Complex.ofReal := by
  refine M.toCoxeterSystem.simple_induction
    (p := fun w => (coxRepR M w).map (cycSubring (coxL M) (coxL_pos M)).subtype =
      (titsRep M w).map Complex.ofReal) w ?_ ?_ ?_
  · intro i
    change (coxRepR M (M.toCoxeterSystem.simple i)).map _ =
      (titsRep M (M.simple i)).map Complex.ofReal
    rw [coxRepR, M.toCoxeterSystem.lift_apply_simple, titsRep_simple]
    exact reflMatR_map M i
  · simp only [map_one]
    ext a b
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro x y ihx ihy
    simp only [map_mul]
    have h1 : (coxRepR M x * coxRepR M y).map (cycSubring (coxL M) (coxL_pos M)).subtype =
        (coxRepR M x).map (cycSubring (coxL M) (coxL_pos M)).subtype *
          (coxRepR M y).map (cycSubring (coxL M) (coxL_pos M)).subtype := by
      simpa using ((cycSubring (coxL M) (coxL_pos M)).subtype.mapMatrix (m := Fin n)).map_mul
        (coxRepR M x) (coxRepR M y)
    rw [h1, ihx, ihy, ← map_ofReal_mul]

private lemma coxRepR_injective {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    Function.Injective (coxRepR M) := by
  intro x y hxy
  apply titsRep_injective M
  have hmap : (titsRep M x).map Complex.ofReal = (titsRep M y).map Complex.ofReal := by
    rw [← coxRepR_map M x, ← coxRepR_map M y, hxy]
  ext a b
  exact Complex.ofReal_injective (congrFun (congrFun hmap a) b)

private lemma finite_quotient_of_int_matrix {n d : ℕ} {Γ : Type} [Group Γ]
    (hinf : ¬ Finite Γ) (ψ : Γ →* Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℤ))
    (hψ_inj : Function.Injective ψ) (K : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      K < Nat.card G ∧ ∃ f : Γ →* G, Function.Surjective f := by
  classical
  have h_inf_univ : (Set.univ : Set Γ).Infinite :=
    Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp hinf)
  obtain ⟨T, -, hT_card⟩ := h_inf_univ.exists_subset_card_eq (K + 1)
  obtain ⟨Bmax, hBmax⟩ : ∃ Bmax : ℕ, ∀ g ∈ T, ∀ h ∈ T,
      ∀ a b' : Fin n, ∀ r s : Fin d,
        (ψ g a b' r s - ψ h a b' r s).natAbs ≤ Bmax := by
    refine ⟨T.sup fun g => T.sup fun h =>
      (Finset.univ : Finset (Fin n × Fin n × Fin d × Fin d)).sup fun idx =>
        (ψ g idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 - ψ h idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).natAbs,
      fun g hg h hh a b' r s => ?_⟩
    have h1 : (ψ g a b' r s - ψ h a b' r s).natAbs ≤
        (Finset.univ : Finset (Fin n × Fin n × Fin d × Fin d)).sup fun idx =>
          (ψ g idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 - ψ h idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).natAbs :=
      Finset.le_sup (f := fun idx : Fin n × Fin n × Fin d × Fin d =>
        (ψ g idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 - ψ h idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).natAbs)
        (Finset.mem_univ (a, b', r, s))
    have h2 := Finset.le_sup (f := fun h' =>
      (Finset.univ : Finset (Fin n × Fin n × Fin d × Fin d)).sup fun idx =>
        (ψ g idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 - ψ h' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).natAbs) hh
    have h3 := Finset.le_sup (f := fun g' => T.sup fun h' =>
      (Finset.univ : Finset (Fin n × Fin n × Fin d × Fin d)).sup fun idx =>
        (ψ g' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 - ψ h' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).natAbs) hg
    exact h1.trans (h2.trans h3)
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (Bmax + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  let redRing : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix
  let redMat : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℤ) →*
      Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) (ZMod p)) :=
    (redRing.mapMatrix (m := Fin n)).toMonoidHom
  let φp : Γ →* Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) (ZMod p)) := redMat.comp ψ
  let u : Γ →* (Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) (ZMod p)))ˣ :=
    { toFun := fun g =>
        ⟨φp g, φp g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
          by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [map_mul] }
  refine ⟨u.range, inferInstance, inferInstance, ?_, u.rangeRestrict, u.rangeRestrict_surjective⟩
  have hinj_T : Set.InjOn u.rangeRestrict (T : Set Γ) := by
    intro g hg h hh heq
    have hueq : u g = u h := congrArg Subtype.val heq
    have hφeq : φp g = φp h := congrArg Units.val hueq
    apply hψ_inj
    ext a b' r s
    have hmod : ((ψ g a b' r s : ℤ) : ZMod p) = ((ψ h a b' r s : ℤ) : ZMod p) :=
      congrFun (congrFun (congrFun (congrFun hφeq a) b') r) s
    have hdvd : (p : ℤ) ∣ ψ g a b' r s - ψ h a b' r s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
    have hdvd_nat : p ∣ (ψ g a b' r s - ψ h a b' r s).natAbs := Int.natCast_dvd.mp hdvd
    have hle : (ψ g a b' r s - ψ h a b' r s).natAbs ≤ Bmax := hBmax g hg h hh a b' r s
    have hzero : (ψ g a b' r s - ψ h a b' r s).natAbs = 0 := by
      by_contra hnz
      have hp_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd_nat
      omega
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)
  have hcard_le : T.card ≤ Fintype.card u.range := by
    rw [← Finset.card_image_of_injOn hinj_T]
    exact Finset.card_le_univ _
  rw [Nat.card_eq_fintype_card]
  omega

private lemma finite_quotient_of_infinite {n : ℕ} (M : CoxeterMatrix (Fin n))
    (hinf : ¬ Finite M.Group) (K : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      K < Nat.card G ∧ ∃ f : M.Group →* G, Function.Surjective f := by
  let R := cycSubring (coxL M) (coxL_pos M)
  have : Module.Finite ℤ R := cycSubring_finite (coxL M) (coxL_pos M)
  have : Module.IsTorsionFree ℤ R :=
    Subtype.val_injective.moduleIsTorsionFree R.subtype (fun _ _ => rfl)
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := R)
  let embR : R →+* Matrix (Fin d) (Fin d) ℤ := (Algebra.leftMulMatrix b).toRingHom
  have hembR_inj : Function.Injective embR := Algebra.leftMulMatrix_injective b
  let embMat : Matrix (Fin n) (Fin n) R →* Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℤ) :=
    (embR.mapMatrix (m := Fin n)).toMonoidHom
  have hembMat_inj : Function.Injective embMat := by
    intro A B h
    exact Matrix.ext fun a b' =>
      hembR_inj (by simpa [embMat] using congrFun (congrFun h a) b')
  exact finite_quotient_of_int_matrix hinf (embMat.comp (coxRepR M))
    (hembMat_inj.comp (coxRepR_injective M)) K

end CyclotomicReduction

theorem h2_proof : OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1_H3_R1.H2 := by
  intro m n A B hspec hcase
  exfalso
  rcases hcase with ⟨hAfin, hBinf⟩ | ⟨hAinf, hBfin⟩
  · have : Finite A.Group := hAfin
    obtain ⟨G, _, _, hcard, fB, hfB⟩ := finite_quotient_of_infinite B hBinf (Nat.card A.Group)
    obtain ⟨fA, hfA⟩ := (hspec G).mpr ⟨fB, hfB⟩
    have hle := Nat.card_le_card_of_surjective fA hfA
    omega
  · have : Finite B.Group := hBfin
    obtain ⟨G, _, _, hcard, fA, hfA⟩ := finite_quotient_of_infinite A hAinf (Nat.card B.Group)
    obtain ⟨fB, hfB⟩ := (hspec G).mp ⟨fA, hfA⟩
    have hle := Nat.card_le_card_of_surjective fB hfB
    omega

end On13Coxeter

theorem OMA.solution : OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1_H3_R1.H2 :=
  On13Coxeter.h2_proof
