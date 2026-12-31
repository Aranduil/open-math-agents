import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1

-- Credit: @grosslynne397-ai
-- Source: Knipfer et al., arXiv:2607.07197 (59).
-- The coupled cutoff was proposed by @Magicalliuning in #407062.
-- Sources of the Fourier and marginal identities adapted below (Apache-2.0,
-- copyright 2026 Guillaume Baud and open-math-agents contributors):
-- Source: reductions/two-ququint-maximal-stabilizer-entropy.R3.H2.R1.lean (@Magicalliuning)
-- Source: proofs/two-ququint-maximal-stabilizer-entropy.R3.H2.R1.H1.lean (@GusEllerm)
-- Source: proofs/two-ququint-maximal-stabilizer-entropy.R3.H2.R1.H2.lean (blob b004696614d6738c48cb3eb7cdba2a2e00d0756a)
-- Combine the three lines using disjoint supports in the axis budget and
-- the shift budget separately. The weights 28/3 and 28/25 on the squared
-- deviations allow the endpoint without rounding any of the cutoffs.

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace ThreeLines

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma chi_zero : χ 0 = 1 := by simp [χ]

private lemma norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by simp [χ, norm_omega]

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi]; simp
  have h2 : χ a * χ (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by
    intro h0; have := norm_chi a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  unfold χ ω
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (↑a.val / 5 : ℂ) = ↑k := by
    apply mul_right_cancel₀ hpi
    calc
      (↑a.val / 5 : ℂ) * (2 * ↑Real.pi * Complex.I)
          = ↑a.val * (2 * ↑Real.pi * Complex.I / 5) := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
  have heqR : (a.val : ℝ) / 5 = (k : ℝ) := by
    apply Complex.ofReal_injective; push_cast; exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hlt : a.val < 5 := a.val_lt
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | hp
    · exfalso; apply ha
      have hcast : (a.val : ZMod 5) = 0 := by simp [h0]
      simpa [ZMod.natCast_zmod_val] using hcast
    · exact hp
  omega

private lemma sum_chi_zmod (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero]
  · rw [if_neg ha]
    have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [mul_sum]
      calc
        ∑ t : ZMod 5, χ a * χ (a * t)
            = ∑ t : ZMod 5, χ (a * (t + 1)) :=
              sum_congr rfl fun t _ => by rw [← chi_add]; congr 1; ring
        _ = ∑ t : ZMod 5, χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun _ => rfl
    have hmul : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma sum_chi_dot (z : F2) :
    (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
  have hsplit : (∑ v : F2, χ (dot v z)) =
      (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
    calc
      ∑ v : F2, χ (dot v z)
          = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
            refine Fintype.sum_equiv f2Equiv _ _ fun v => ?_
            simp only [f2Equiv, dot, Fin.sum_univ_two, chi_add]
            rw [mul_comm (v 0), mul_comm (v 1)]
            rfl
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) := Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => by rw [mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz
      funext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma parseval2D (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnsq]
  calc
    ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
        = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
          refine sum_congr rfl fun v _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun w₂ _ => ?_
          rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    _ = ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * ∑ v : F2, χ (dot v (w₁ - w₂)) := by
          rw [sum_comm]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun w₂ _ => (mul_sum _ _ _).symm
    _ = 25 * ∑ w : F2, g w * star (g w) := by
          simp_rw [sum_chi_dot, sub_eq_zero]
          simp [mul_ite, mul_sum, mul_comm]

private lemma row_sum (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) =
      25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  let g : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
  have h1 (v : F2) :
      ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 =
      ‖∑ x : F2, g x * χ (dot v x)‖ ^ 2 := by
    congr 2; refine sum_congr rfl fun x _ => ?_; dsimp only [g, χ]; ring
  simp_rw [h1, parseval2D g]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only [g]; rw [norm_mul, norm_star, mul_pow]

private lemma row_sq (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) =
      25 * (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 +
      25 * ∑ w ∈ (univ : Finset F2).erase 0,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  let g : F2 → ℂ := fun w =>
    ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))
  have hft (v : F2) :
      ((‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℝ) : ℂ) =
      ∑ w : F2, g w * χ (dot v w) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, mul_comm, star_sum, sum_mul]
    have h1 :
        (∑ x : F2, star (star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) *
          ∑ y : F2, star (ψ (y + u)) * ω ^ (dot v y).val * ψ y) =
        ∑ x : F2, ∑ y : F2,
          (star (ψ (y + u)) * ψ y * (ψ (x + u) * star (ψ x))) * χ (dot v (y - x)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [star_mul, star_mul, star_star]
      change star (ψ x) * (star (χ (dot v x)) * ψ (x + u)) *
          (star (ψ (y + u)) * χ (dot v y) * ψ y) = _
      rw [star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    rw [h1]
    have hreidx (x : F2) :
        (∑ y : F2, (star (ψ (y + u)) * ψ y * (ψ (x + u) * star (ψ x))) * χ (dot v (y - x))) =
        ∑ w : F2, (star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))) * χ (dot v w) :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => by
        simp only [Equiv.coe_addLeft, add_sub_cancel_left]).symm
    simp_rw [hreidx]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm
  have hnorm (v : F2) :
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 =
      ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2 := by
    rw [← hft v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm, parseval2D g]
  have hg0 : ‖g 0‖ ^ 2 = (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := by
    have hin : g 0 = ((∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [g]
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [add_zero]
      have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        star (ψ (x + u)) * ψ x * (ψ (x + u) * star (ψ x))
            = (star (ψ (x + u)) * ψ (x + u)) * (star (ψ x) * ψ x) := by ring
        _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hsq]
        _ = ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hg0]
  ring

private lemma row_dev_eq (ψ : F2 → ℂ) (u : F2) :
    let r := fun (z : F2 → ℂ) (u v : F2) =>
      ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let S := (univ : Finset F2).erase 0
    (∑ v : F2, (r ψ u v - 1 / 25) ^ 2) =
      25 * (C u - 1 / 25) ^ 2 +
      25 * ∑ w ∈ S, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  intro r C S
  have hexp (v : F2) : (r ψ u v - 1 / 25) ^ 2 = r ψ u v ^ 2 - (2 / 25) * r ψ u v + 1 / 625 := by
    ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [row_sq ψ u, row_sum ψ u]
  simp only [sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card], nsmul_eq_mul]
  ring


private lemma sum_chi_mul (c : ZMod 5) :
    ∑ b : ZMod 5, χ (b * c) = if c = 0 then 5 else 0 := by
  simpa only [mul_comm c] using sum_chi_zmod c

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

private lemma parseval_zmod5 (g : ZMod 5 → ℂ) :
    ∑ b : ZMod 5, ‖∑ a : ZMod 5, χ (b * a) * g a‖ ^ 2 = 5 * ∑ a : ZMod 5, ‖g a‖ ^ 2 := by
  have hC : (∑ b : ZMod 5, (∑ a : ZMod 5, χ (b * a) * g a) *
      star (∑ a' : ZMod 5, χ (b * a') * g a')) =
      (5 : ℂ) * ∑ a : ZMod 5, g a * star (g a) := by
    have hexp : ∀ b : ZMod 5,
        (∑ a : ZMod 5, χ (b * a) * g a) * star (∑ a' : ZMod 5, χ (b * a') * g a') =
        ∑ a : ZMod 5, ∑ a' : ZMod 5, χ (b * (a - a')) * (g a * star (g a')) := fun b => by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [star_mul, star_chi]
      have hreorder : χ (b * a) * g a * (star (g a') * χ (-(b * a'))) =
          (χ (b * a) * χ (-(b * a'))) * (g a * star (g a')) := by ring
      rw [hreorder, ← chi_add]
      congr 2
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ a' : ZMod 5, (∑ b : ZMod 5, χ (b * (a - a'))) * (g a * star (g a'))
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_eq_single a]
      · simp [chi_zero]
      · intro a' _ hne
        have hsub : a - a' ≠ 0 := sub_ne_zero.mpr hne.symm
        simp [sum_chi_mul, hsub]
      · intro h; exact absurd (Finset.mem_univ a) h
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hre
  simp_rw [norm_sq_eq_re_mul_star]
  exact hre

private lemma cs_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := fun i _ => by
      have : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

private lemma sum_F2_eq (f : F2 → ℂ) :
    ∑ x : F2, f x = ∑ a : ZMod 5, ∑ b : ZMod 5, f ![a, b] := by
  let e : ZMod 5 × ZMod 5 ≃ F2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun x => by
        funext i
        fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  rfl

private lemma purity_swap (ψ : F2 → ℂ) :
    ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2 =
    ∑ b : ZMod 5, ∑ b' : ZMod 5, ‖∑ a : ZMod 5, star (ψ ![a, b]) * ψ ![a, b']‖ ^ 2 := by
  have hC :
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        (∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]) *
        star (∑ b' : ZMod 5, star (ψ ![a, b']) * ψ ![a', b'])) =
      (∑ b : ZMod 5, ∑ b' : ZMod 5,
        (∑ a : ZMod 5, star (ψ ![a, b]) * ψ ![a, b']) *
        star (∑ a' : ZMod 5, star (ψ ![a', b]) * ψ ![a', b'])) := by
    have hL : ∀ a a' : ZMod 5,
        (∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]) *
        star (∑ b' : ZMod 5, star (ψ ![a, b']) * ψ ![a', b']) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) := fun a a' => by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [star_mul, star_star]; ring
    have hR : ∀ b b' : ZMod 5,
        (∑ a : ZMod 5, star (ψ ![a, b]) * ψ ![a, b']) *
        star (∑ a' : ZMod 5, star (ψ ![a', b]) * ψ ![a', b']) =
        ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) := fun b b' => by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [star_mul, star_star]; ring
    simp_rw [hL, hR]
    calc ∑ a, ∑ a', ∑ b, ∑ b', star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b']))
        = ∑ a, ∑ b, ∑ a', ∑ b', star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ a', ∑ b', star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) :=
          Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ b', ∑ a', star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b, ∑ b', ∑ a, ∑ a', star (ψ ![a, b]) * ψ ![a', b] * (ψ ![a, b'] * star (ψ ![a', b'])) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum] at hre
  simp_rw [norm_sq_eq_re_mul_star]
  exact hre

private lemma zmod5_double_eq_zero (a : ZMod 5) : (2 : ZMod 5) * a = 0 ↔ a = 0 := by
  revert a; decide

private lemma zmod5_diag_left1 (s d : ZMod 5) : 3 * (s + d + (s - d)) = s := by
  revert s d; decide

private lemma zmod5_diag_left2 (s d : ZMod 5) : 3 * (s + d - (s - d)) = d := by
  revert s d; decide

private lemma zmod5_diag_right1 (a b : ZMod 5) : 3 * (a + b) + 3 * (a - b) = a := by
  revert a b; decide

private lemma zmod5_diag_right2 (a b : ZMod 5) : 3 * (a + b) - 3 * (a - b) = b := by
  revert a b; decide

private def diagEquiv : ZMod 5 × ZMod 5 ≃ F2 where
  toFun p := ![p.1 + p.2, p.1 - p.2]
  invFun x := (3 * (x 0 + x 1), 3 * (x 0 - x 1))
  left_inv p := by
    rcases p with ⟨s, d⟩
    simp only [Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨zmod5_diag_left1 s d, zmod5_diag_left2 s d⟩
  right_inv x := by
    funext i
    fin_cases i
    · exact zmod5_diag_right1 (x 0) (x 1)
    · exact zmod5_diag_right2 (x 0) (x 1)

private lemma parseval1D (g : ZMod 5 → ℂ) :
    (∑ t : ZMod 5, ‖∑ s : ZMod 5, g s * χ (2 * t * s)‖ ^ 2) = 5 * ∑ s : ZMod 5, ‖g s‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnsq]
  calc
    ∑ t : ZMod 5, (∑ s : ZMod 5, g s * χ (2 * t * s)) * star (∑ s : ZMod 5, g s * χ (2 * t * s))
        = ∑ t : ZMod 5, ∑ s₁ : ZMod 5, ∑ s₂ : ZMod 5,
            g s₁ * star (g s₂) * χ ((2 * (s₁ - s₂)) * t) := by
          refine sum_congr rfl fun t _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun s₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun s₂ _ => ?_
          rw [star_mul, star_chi]
          have harg : (2 * (s₁ - s₂)) * t = 2 * t * s₁ + -(2 * t * s₂) := by ring
          rw [harg, chi_add]
          ring
    _ = ∑ s₁ : ZMod 5, ∑ s₂ : ZMod 5, g s₁ * star (g s₂) * ∑ t : ZMod 5, χ ((2 * (s₁ - s₂)) * t) := by
          rw [sum_comm]
          refine sum_congr rfl fun s₁ _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun s₂ _ => (mul_sum _ _ _).symm
    _ = 5 * ∑ s : ZMod 5, g s * star (g s) := by
          simp_rw [sum_chi_zmod, zmod5_double_eq_zero, sub_eq_zero]
          simp [mul_sum, mul_comm]

private lemma diag_add (s d k : ZMod 5) :
    (![s + d, s - d] : F2) + ![k, k] = ![s + k + d, s + k - d] := by
  funext i; fin_cases i
  · change (s + d) + k = (s + k) + d; ring
  · change (s - d) + k = (s + k) - d; ring

private lemma dot_diag_diag (t s d : ZMod 5) :
    dot ![t, t] ![s + d, s - d] = 2 * t * s := by
  simp only [dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sum_diag_diag (ψ : F2 → ℂ) :
    (∑ k : ZMod 5, ∑ t : ZMod 5,
      ‖∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot ![t, t] x).val * ψ x‖ ^ 2) =
    5 * ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2 := by
  have hinner (k : ZMod 5) :
      (∑ t : ZMod 5, ‖∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot ![t, t] x).val * ψ x‖ ^ 2) =
      5 * ∑ s : ZMod 5, ‖∑ d : ZMod 5, star (ψ ![s + k + d, s + k - d]) * ψ ![s + d, s - d]‖ ^ 2 := by
    let g : ZMod 5 → ℂ := fun s => ∑ d : ZMod 5, star (ψ ![s + k + d, s + k - d]) * ψ ![s + d, s - d]
    have h1 (t : ZMod 5) :
        ‖∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot ![t, t] x).val * ψ x‖ ^ 2 =
        ‖∑ s : ZMod 5, g s * χ (2 * t * s)‖ ^ 2 := by
      congr 2
      calc
        ∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot ![t, t] x).val * ψ x
            = ∑ p : ZMod 5 × ZMod 5,
                star (ψ (![p.1 + p.2, p.1 - p.2] + ![k, k])) *
                  χ (dot ![t, t] ![p.1 + p.2, p.1 - p.2]) * ψ ![p.1 + p.2, p.1 - p.2] :=
              (Fintype.sum_equiv diagEquiv _ _ fun _ => rfl).symm
        _ = ∑ s : ZMod 5, ∑ d : ZMod 5,
              star (ψ ![s + k + d, s + k - d]) * ψ ![s + d, s - d] * χ (2 * t * s) := by
              rw [Fintype.sum_prod_type]
              refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
              rw [diag_add, dot_diag_diag]; ring
        _ = ∑ s : ZMod 5, g s * χ (2 * t * s) := by
              refine sum_congr rfl fun s _ => ?_
              dsimp only [g]
              rw [sum_mul]
    simp_rw [h1, parseval1D g]
    rfl
  simp_rw [hinner, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    ∑ k : ZMod 5, ‖∑ d : ZMod 5, star (ψ ![s + k + d, s + k - d]) * ψ ![s + d, s - d]‖ ^ 2
        = ∑ s' : ZMod 5, ‖∑ d : ZMod 5, star (ψ ![s' + d, s' - d]) * ψ ![s + d, s - d]‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl
    _ = ∑ s' : ZMod 5, ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2 := by
          refine sum_congr rfl fun s' _ => ?_
          rw [← norm_star]
          congr 2
          rw [star_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [star_mul, star_star]

end ThreeLines
open ThreeLines

namespace ThreeLines

-- Cauchy on the 4 zero-shift and 20 nonzero-shift entries of a line.
private lemma budget (r : F2 → F2 → ℝ) (l : ZMod 5 → F2)
    (hl : Function.Injective l) (hz : l 0 = 0) (h0 : r 0 0 = 1)
    (g : ℝ) (hg : (∑ a : ZMod 5, ∑ b : ZMod 5, r (l a) (l b)) = 5 * g) :
    25 * (g - 127 / 325)^2 ≤
      112 / 3 * (∑ b ∈ (univ : Finset (ZMod 5)).erase 0, (r 0 (l b) - 1/26)^2) +
      112 / 5 * (∑ a ∈ (univ : Finset (ZMod 5)).erase 0, ∑ v, (r (l a) v - 1/25)^2) := by
  let N := (univ : Finset (ZMod 5)).erase 0
  let X := ∑ b ∈ N, (r 0 (l b) - 1/26)
  let Y := ∑ a ∈ N, ∑ b : ZMod 5, (r (l a) (l b) - 1/25)
  have n4 : N.card = 4 := by decide
  have n5 : (univ : Finset (ZMod 5)).card = 5 := by decide
  have lin : 5 * (g - 127/325) = X+Y := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)), hz,
      ← add_sum_erase _ _ (mem_univ (0 : ZMod 5)), hz,h0] at hg
    change 1 + (∑ b ∈ N, r 0 (l b)) + (∑ a ∈ N, ∑ b : ZMod 5, r (l a) (l b)) = 5*g at hg
    simp only [X,Y,sum_sub_distrib,sum_const,nsmul_eq_mul,n4,n5]
    push_cast
    linarith
  have first : X^2 ≤ 4 * ∑ b ∈ N, (r 0 (l b) - 1/26)^2 := by
    have h := cs_finset N (fun b => r 0 (l b) - 1/26)
    rw [n4,Nat.cast_ofNat] at h
    exact h
  have second : Y^2 ≤ 20 * ∑ a ∈ N, ∑ v, (r (l a) v - 1/25)^2 := by
    have h := cs_finset (N ×ˢ (univ : Finset (ZMod 5)))
      (fun z => r (l z.1) (l z.2) - 1/25)
    rw [card_product,n4,n5, sum_product, sum_product] at h
    norm_num only [Nat.cast_mul, Nat.cast_ofNat, show (4:ℝ)*5 = 20 by norm_num] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun a _ => ?_
    have le : (∑ v ∈ univ.image l, (r (l a) v - 1/25)^2) ≤
        ∑ v : F2, (r (l a) v - 1/25)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    rwa [sum_image hl.injOn] at le
  change 25 * (g - 127 / 325)^2 ≤
      112 / 3 * (∑ b ∈ N, (r 0 (l b) - 1/26)^2) +
      112 / 5 * (∑ a ∈ N, ∑ v, (r (l a) v - 1/25)^2)
  rw [show 25 * (g - 127 / 325)^2 = (X+Y)^2 by rw [← lin]; ring]
  nlinarith only [first,second,sq_nonneg (25*X-3*Y)]

private def line (i : Fin 3) (a : ZMod 5) : F2 :=
  if i = 0 then ![a,0] else if i = 1 then ![0,a] else ![a,a]

private lemma inj_line (i : Fin 3) : Function.Injective (line i) := by
  intro a b h
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 0

-- A single injection accounts for all three nonzero directions. In particular
-- neither the zero-shift deviation nor a nonzero-shift row can be charged twice.
private lemma collect (f : F2 → ℝ) (hf : ∀ u, 0 ≤ f u)
    (T : Finset F2) (ht : ∀ i a, a ≠ 0 → line i a ∈ T) :
    ∑ i : Fin 3, ∑ a ∈ (univ : Finset (ZMod 5)).erase 0, f (line i a) ≤
    ∑ u ∈ T, f u := by
  let N := (univ : Finset (ZMod 5)).erase 0
  let L := (univ : Finset (Fin 3)) ×ˢ N
  let F := fun p : Fin 3 × ZMod 5 => line p.1 p.2
  have hu : ∀ i j : Fin 3, ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
      line i a = line j b → i = j ∧ a = b := by
    decide
  have hi : Set.InjOn F (L : Set (Fin 3 × ZMod 5)) := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb h
    exact Prod.ext_iff.mpr (hu i j a b (mem_erase.mp (mem_product.mp ha).2).1
      (mem_erase.mp (mem_product.mp hb).2).1 h)
  have sub : L.image F ⊆ T := by
    intro u h
    obtain ⟨⟨i,a⟩,hmL,rfl⟩ := mem_image.mp h
    simp only [L,N,mem_product,mem_univ,true_and,mem_erase,and_true] at hmL
    exact ht i a hmL
  have bound := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun u _ _ => hf u)
  rw [sum_image hi] at bound
  exact (sum_product _ _ (fun p => f (F p))).symm.trans_le bound

set_option maxHeartbeats 900000 in
private theorem coupled (r : F2 → F2 → ℝ) (h0 : r 0 0 = 1) (g h : ℝ)
    (h1 : (∑ a : ZMod 5, ∑ b : ZMod 5, r ![a,0] ![b,0]) = 5*g)
    (h2 : (∑ a : ZMod 5, ∑ b : ZMod 5, r ![0,a] ![0,b]) = 5*g)
    (h3 : (∑ a : ZMod 5, ∑ b : ZMod 5, r ![a,a] ![b,b]) = 5*h)
    (axis : (∑ v ∈ (univ : Finset F2).erase 0, (r 0 v - 1 / 26)^2) < 6/4225)
    (ell : 121 / 5000 ≤ (5 / 2) * (g - 127 / 325)^2 + (5 / 4) * (h - 127 / 325)^2) :
    12/625 ≤ ∑ u ∈ ((univ : Finset F2).erase 0).filter
      (fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1), ∑ v, (r u v - 1/25)^2 := by
  let S := (univ : Finset F2).erase 0
  let A := S.filter (fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1)
  let G : Fin 3 → ℝ := ![g,g,h]
  have hits : ∀ i a, a ≠ 0 → line i a ∈ A := by decide
  have hits' : ∀ i a, a ≠ 0 → line i a ∈ S :=
    fun i a ha => (mem_filter.mp (hits i a ha)).1
  have eq (i : Fin 3) : (∑ a : ZMod 5, ∑ b : ZMod 5, r (line i a) (line i b)) = 5*G i := by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have zero (i : Fin 3) : line i 0 = 0 := by fin_cases i <;> ext j <;> fin_cases j <;> rfl
  have all := sum_le_sum (s := univ) (fun i _ => budget r (line i) (inj_line i) (zero i) h0 (G i) (eq i))
  rw [sum_add_distrib] at all
  conv_rhs at all => rw [← mul_sum, ← mul_sum]
  have cut := collect (fun u => (r 0 u - 1/26)^2) (fun _ => sq_nonneg _) S hits'
  have cost := collect (fun u => ∑ v, (r u v - 1/25)^2)
    (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)) A hits
  have total : (∑ i, 25 * (G i - 127 / 325)^2) ≤
      112/3 * (∑ u ∈ S, (r 0 u - 1/26)^2) +
      112/5 * (∑ u ∈ A, ∑ v, (r u v - 1/25)^2) :=
    all.trans (add_le_add (mul_le_mul_of_nonneg_left cut (by norm_num))
      (mul_le_mul_of_nonneg_left cost (by norm_num)))
  rw [Fin.sum_univ_three] at total
  change 25*(g-127/325)^2 + 25*(g-127/325)^2 + 25*(h-127/325)^2 ≤ _ at total
  change 12/625 ≤ ∑ u ∈ A, ∑ v, (r u v - 1/25)^2
  change (∑ v ∈ S, (r 0 v - 1 / 26)^2) < 6/4225 at axis
  linarith only [total,axis,ell]

end ThreeLines

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1.H1 := by
  unfold OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1.H1
  intro r S A ψ hnorm haxis C V E γ γ₃ hell
  -- Step 1: r ψ 0 0 = 1
  have hr00 : r ψ 0 0 = 1 := by
    have hsum : ∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = (1 : ℂ) := by
      have h1 : ∀ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x =
          ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        simp only [add_zero, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
          pow_zero, mul_one]
        rw [Complex.star_def, mul_comm, Complex.mul_conj']
        push_cast; rfl
      simp_rw [h1, ← Complex.ofReal_sum]
      rw [show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hnorm]
      simp
    simp only [r, hsum, norm_one, one_pow]
  -- Step 2: Axis-1 sum identity: ∑ u₀, ∑ v₀, r ψ ![u₀, 0] ![v₀, 0] = 5 * γ
  have haxis1 : ∑ u₀ : ZMod 5, ∑ v₀ : ZMod 5, r ψ ![u₀, 0] ![v₀, 0] = 5 * γ := by
    have hterm : ∀ u₀ v₀ : ZMod 5,
        r ψ ![u₀, 0] ![v₀, 0] =
        ‖∑ a : ZMod 5, χ (v₀ * a) * (∑ b : ZMod 5, star (ψ ![a + u₀, b]) * ψ ![a, b])‖ ^ 2 := by
      intro u₀ v₀
      simp only [r]
      congr 2
      rw [sum_F2_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hadd : ![a, b] + ![u₀, 0] = ![a + u₀, b] := by
        funext i; fin_cases i <;> simp
      have hdot : dot ![v₀, 0] ![a, b] = v₀ * a := by
        simp [dot, Fin.sum_univ_two]
      rw [hadd, hdot]
      change star (ψ ![a + u₀, b]) * χ (v₀ * a) * ψ ![a, b] = _
      ring
    simp_rw [hterm, parseval_zmod5, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun u₀ => ?_
    change ‖∑ b : ZMod 5, star (ψ ![a + u₀, b]) * ψ ![a, b]‖ ^ 2 =
      ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a + u₀, b]‖ ^ 2
    have hconj : (∑ b : ZMod 5, star (ψ ![a + u₀, b]) * ψ ![a, b]) =
        star (∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a + u₀, b]) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [hconj, norm_star]
  -- Step 3: Axis-2 sum identity: ∑ u₁, ∑ v₁, r ψ ![0, u₁] ![0, v₁] = 5 * γ
  have haxis2 : ∑ u₁ : ZMod 5, ∑ v₁ : ZMod 5, r ψ ![0, u₁] ![0, v₁] = 5 * γ := by
    have hterm : ∀ u₁ v₁ : ZMod 5,
        r ψ ![0, u₁] ![0, v₁] =
        ‖∑ b : ZMod 5, χ (v₁ * b) * (∑ a : ZMod 5, star (ψ ![a, b + u₁]) * ψ ![a, b])‖ ^ 2 := by
      intro u₁ v₁
      simp only [r]
      congr 2
      rw [sum_F2_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : ![a, b] + ![0, u₁] = ![a, b + u₁] := by
        funext i; fin_cases i <;> simp
      have hdot : dot ![0, v₁] ![a, b] = v₁ * b := by
        simp [dot, Fin.sum_univ_two]
      rw [hadd, hdot]
      change star (ψ ![a, b + u₁]) * χ (v₁ * b) * ψ ![a, b] = _
      ring
    simp_rw [hterm, parseval_zmod5, ← Finset.mul_sum]
    congr 1
    dsimp only [γ]
    rw [purity_swap ψ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun u₁ => ?_
    change ‖∑ a : ZMod 5, star (ψ ![a, b + u₁]) * ψ ![a, b]‖ ^ 2 =
      ‖∑ a : ZMod 5, star (ψ ![a, b]) * ψ ![a, b + u₁]‖ ^ 2
    have hconj : (∑ a : ZMod 5, star (ψ ![a, b + u₁]) * ψ ![a, b]) =
        star (∑ a : ZMod 5, star (ψ ![a, b]) * ψ ![a, b + u₁]) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [hconj, norm_star]

  have h3 : (∑ s : ZMod 5, ∑ t : ZMod 5, r ψ ![s,s] ![t,t]) = 5 * γ₃ :=
    sum_diag_diag ψ
  have bound := coupled (r ψ) hr00 γ γ₃ haxis1 haxis2 h3 haxis hell
  have energy : (∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2) = 25 * V + 25 * E := by
    dsimp only [V,E]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun u _ => row_dev_eq ψ u)
  rw [energy] at bound
  linarith only [bound]
