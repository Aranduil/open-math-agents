import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1

-- Credit: @GusEllerm

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

namespace TwoQuquintR3H2R1H1Proof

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
  have h2 : χ a * χ (-a) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by intro h; rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one {c : ZMod 5} (hc : c ≠ 0) : χ c ≠ 1 := by
  intro h
  unfold χ ω at h
  rw [← Complex.exp_nat_mul] at h
  have harg : (c.val : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
      ↑((c.val : ℝ) * (2 * Real.pi / 5)) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hreal : (c.val : ℝ) * (2 * Real.pi / 5) = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul,
      sub_zero, Complex.intCast_re, Complex.intCast_im] at this
    linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrat : (c.val : ℝ) = (k : ℝ) * 5 := by
    have : ((c.val : ℝ) / 5) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by linarith
    have := mul_right_cancel₀ h2pi this
    linarith
  have hint : (c.val : ℤ) = k * 5 := by exact_mod_cast hrat
  have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
  have hlt : c.val < 5 := c.val_lt
  omega

private lemma sum_chi_mul (c : ZMod 5) :
    ∑ b : ZMod 5, χ (b * c) = if c = 0 then (5 : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [chi_zero]
  · simp only [hc, ↓reduceIte]
    have hshift : ∑ b : ZMod 5, χ ((b + 1) * c) = ∑ b : ZMod 5, χ (b * c) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun _ => rfl
    have hmul : ∑ b : ZMod 5, χ ((b + 1) * c) = χ c * ∑ b : ZMod 5, χ (b * c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [add_mul, one_mul, chi_add, mul_comm]
    have heq : (χ c - 1) * ∑ b : ZMod 5, χ (b * c) = 0 := by
      linear_combination hmul.symm.trans hshift
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (chi_ne_one hc))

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

private lemma final_arith (g s01 s02 b1 b2 e : ℝ)
    (h1 : 1 + s01 + b1 = 5 * g) (h2 : 1 + s02 + b2 = 5 * g)
    (hs0 : (s01 + s02 - 8 / 26) ^ 2 < 48 / 4225)
    (hb : (b1 + b2 - 8 / 5) ^ 2 ≤ 40 * e)
    (hg : g ≤ 29 / 100 ∨ 49 / 100 ≤ g) :
    12 / 625 ≤ e := by
  have hδ : -(7 / 65 : ℝ) < s01 + s02 - 8 / 26 ∧ s01 + s02 - 8 / 26 < 7 / 65 := by
    have hsq : (s01 + s02 - 8 / 26) ^ 2 < (7 / 65 : ℝ) ^ 2 := by
      have : (48 / 4225 : ℝ) < (7 / 65 : ℝ) ^ 2 := by norm_num
      linarith
    constructor <;> nlinarith
  rcases hg with hlo | hhi
  · have hgap : b1 + b2 - 8 / 5 ≤ -(9 / 10 : ℝ) := by linarith [hδ.1]
    have hsq : (9 / 10 : ℝ) ^ 2 ≤ (b1 + b2 - 8 / 5) ^ 2 := by nlinarith
    linarith
  · have hgap : (23 / 26 : ℝ) ≤ b1 + b2 - 8 / 5 := by linarith [hδ.2]
    have hsq : (23 / 26 : ℝ) ^ 2 ≤ (b1 + b2 - 8 / 5) ^ 2 := by nlinarith
    linarith

private lemma h1_proof :
    let r := fun (z : F2 → ℂ) (u v : F2) =>
      ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
    let S := (univ : Finset F2).erase 0
    let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
    ∀ ψ, IsNormalized ψ →
      (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
      let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
      (γ ≤ 29 / 100 ∨ 49 / 100 ≤ γ) →
      12 / 625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1 / 25) ^ 2 := by
  intro r S A ψ hnorm haxis γ hγ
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
  -- Step 4: Split off u₀ = 0 and u₁ = 0
  let NZ : Finset (ZMod 5) := univ.erase 0
  let S0_1 : ℝ := ∑ v₀ ∈ NZ, r ψ 0 ![v₀, 0]
  let S0_2 : ℝ := ∑ v₁ ∈ NZ, r ψ 0 ![0, v₁]
  let B1 : ℝ := ∑ u₀ ∈ NZ, ∑ v₀ : ZMod 5, r ψ ![u₀, 0] ![v₀, 0]
  let B2 : ℝ := ∑ u₁ ∈ NZ, ∑ v₁ : ZMod 5, r ψ ![0, u₁] ![0, v₁]
  have hzero_vec : (![0, 0] : F2) = 0 := by funext i; fin_cases i <;> rfl
  have hsplit1 : 1 + S0_1 + B1 = 5 * γ := by
    rw [← haxis1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
    simp only [hzero_vec, hr00, S0_1, B1, NZ]
  have hsplit2 : 1 + S0_2 + B2 = 5 * γ := by
    rw [← haxis2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
    simp only [hzero_vec, hr00, S0_2, B2, NZ]
  -- Step 5: Bound (S0_1 + S0_2 - 8/26)^2 < 48/4225 using 8-element subset of S
  let Q0 : Finset F2 := NZ.image (fun v₀ => ![v₀, 0]) ∪ NZ.image (fun v₁ => ![0, v₁])
  have hQ0_sub : Q0 ⊆ S := by
    intro v hv
    simp only [Q0, Finset.mem_union, Finset.mem_image, NZ, Finset.mem_erase,
      Finset.mem_univ, and_true] at hv
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hv with ⟨v₀, hv₀, rfl⟩ | ⟨v₁, hv₁, rfl⟩
    · intro h0; exact hv₀ (congrFun h0 0)
    · intro h0; exact hv₁ (congrFun h0 1)
  have hQ0_disj : Disjoint (NZ.image (fun v₀ => ![v₀, 0])) (NZ.image (fun v₁ => ![0, v₁])) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, NZ, Finset.mem_erase, Finset.mem_univ, and_true] at hv1 hv2
    obtain ⟨v₀, hv₀, rfl⟩ := hv1
    obtain ⟨v₁, _, heq⟩ := hv2
    exact hv₀ (congrFun heq.symm 0)
  have hinj1 : Function.Injective (fun v₀ : ZMod 5 => (![v₀, 0] : F2)) := fun a b h =>
    congrFun h 0
  have hinj2 : Function.Injective (fun v₁ : ZMod 5 => (![0, v₁] : F2)) := fun a b h =>
    congrFun h 1
  have hQ0_card : Q0.card = 8 := by
    rw [Finset.card_union_of_disjoint hQ0_disj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]
    decide
  have hQ0_sum : ∑ v ∈ Q0, (r ψ 0 v - 1 / 26) = (S0_1 + S0_2) - 8 / 26 := by
    rw [Finset.sum_union hQ0_disj, Finset.sum_image (fun a _ b _ h => hinj1 h),
      Finset.sum_image (fun a _ b _ h => hinj2 h)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, S0_1, S0_2]
    have hNZcard : NZ.card = 4 := by decide
    rw [hNZcard]
    norm_num; ring
  have hS0_cs : ((S0_1 + S0_2) - 8 / 26) ^ 2 < 48 / 4225 := by
    have h1 := cs_finset Q0 (fun v => r ψ 0 v - 1 / 26)
    rw [hQ0_sum, hQ0_card] at h1
    have h2 : ∑ v ∈ Q0, (r ψ 0 v - 1 / 26) ^ 2 ≤ ∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ0_sub fun _ _ _ => sq_nonneg _
    have h3 : (8 : ℝ) * ∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2 < 48 / 4225 := by linarith
    norm_num at h1
    linarith
  -- Step 6: Bound ((B1 + B2) - 8/5)^2 ≤ 40 * ∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2
  let P1 : Finset (F2 × F2) := (NZ ×ˢ (univ : Finset (ZMod 5))).image fun p => (![p.1, 0], ![p.2, 0])
  let P2 : Finset (F2 × F2) := (NZ ×ˢ (univ : Finset (ZMod 5))).image fun p => (![0, p.1], ![0, p.2])
  let P : Finset (F2 × F2) := P1 ∪ P2
  have hinjP1 : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![p.1, 0] : F2), (![p.2, 0] : F2))) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 := congrFun (congrArg Prod.fst h) 0
    have h2 := congrFun (congrArg Prod.snd h) 0
    exact Prod.ext h1 h2
  have hinjP2 : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![0, p.1] : F2), (![0, p.2] : F2))) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 := congrFun (congrArg Prod.fst h) 1
    have h2 := congrFun (congrArg Prod.snd h) 1
    exact Prod.ext h1 h2
  have hP_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [P1, P2, Finset.mem_image, Finset.mem_product, NZ, Finset.mem_erase,
      Finset.mem_univ, and_true] at hx1 hx2
    obtain ⟨⟨a1, _⟩, ha1, rfl⟩ := hx1
    obtain ⟨⟨a2, _⟩, _, heq⟩ := hx2
    exact ha1 (congrFun (congrArg Prod.fst heq).symm 0)
  have hP_sub : P ⊆ A ×ˢ (univ : Finset F2) := by
    intro x hx
    simp only [P, P1, P2, Finset.mem_union, Finset.mem_image, Finset.mem_product, NZ,
      Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true, A, S, Finset.mem_filter,
      Finset.mem_erase]
    rcases hx with ⟨⟨a, b⟩, ha, rfl⟩ | ⟨⟨a, b⟩, ha, rfl⟩
    · refine ⟨fun h0 => ha (congrFun h0 0), Or.inr (Or.inl rfl)⟩
    · refine ⟨fun h0 => ha (congrFun h0 1), Or.inl rfl⟩
  have hP_card : P.card = 40 := by
    rw [Finset.card_union_of_disjoint hP_disj, Finset.card_image_of_injective _ hinjP1,
      Finset.card_image_of_injective _ hinjP2]
    decide
  have hP_sum : ∑ p ∈ P, (r ψ p.1 p.2 - 1 / 25) = (B1 + B2) - 8 / 5 := by
    rw [Finset.sum_union hP_disj, Finset.sum_image (fun a _ b _ h => hinjP1 h),
      Finset.sum_image (fun a _ b _ h => hinjP2 h)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_product, B1, B2]
    have hcard20 : (NZ ×ˢ (univ : Finset (ZMod 5))).card = 20 := by decide
    rw [hcard20]
    norm_num; ring
  have hB_cs : ((B1 + B2) - 8 / 5) ^ 2 ≤ 40 * ∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2 := by
    have h1 := cs_finset P (fun p => r ψ p.1 p.2 - 1 / 25)
    rw [hP_sum, hP_card] at h1
    have h2 : ∑ p ∈ P, (r ψ p.1 p.2 - 1 / 25) ^ 2 ≤
        ∑ p ∈ A ×ˢ (univ : Finset F2), (r ψ p.1 p.2 - 1 / 25) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _
    rw [Finset.sum_product] at h2
    norm_num at h1
    linarith
  -- Step 7: Pure rational arithmetic closes both branches!
  exact final_arith γ S0_1 S0_2 B1 B2 (∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2)
    hsplit1 hsplit2 hS0_cs hB_cs hγ

end TwoQuquintR3H2R1H1Proof

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H1 :=
  TwoQuquintR3H2R1H1Proof.h1_proof
