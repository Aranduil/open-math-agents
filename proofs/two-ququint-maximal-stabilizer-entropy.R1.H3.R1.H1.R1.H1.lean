import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1

-- Proof of two-ququint-maximal-stabilizer-entropy.R1.H3.R1.H1.R1.H1
-- Credit: @GusEllerm
-- Original proof via discrete Wigner Parseval/fourth-moment bijection + 3x3 Gram + cubic moment bounds.

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

namespace OMA.Proof_two_ququint_R1_H3_R1_H1_R1_H1

private noncomputable def χ (t : ZMod 5) : ℂ := ω ^ t.val

private lemma ω_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ω_ne_one : ω ≠ 1 := by
  intro h
  have him : ω.im = (1 : ℂ).im := congrArg Complex.im h
  have hω_im : ω.im = Real.sin (2 * Real.pi / 5) := by
    unfold ω
    have heq : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    ring
  rw [hω_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma ω_ne_zero : ω ≠ 0 := by
  unfold ω
  exact Complex.exp_ne_zero _

private lemma ω_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  have hdiv := (Nat.div_add_mod n 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, ω_pow_five, one_pow, one_mul]

private lemma χ_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ω_pow_mod, pow_add]

private lemma χ_zero : χ 0 = 1 := by
  simp [χ]

private lemma χ_ne_zero (a : ZMod 5) : χ a ≠ 0 :=
  pow_ne_zero _ ω_ne_zero

private lemma star_ω : star ω = ω ^ 4 := by
  have h1 : star ω * ω = 1 := by
    unfold ω
    rw [Complex.star_def, ← Complex.exp_conj]
    rw [← Complex.exp_add]
    have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I / 5) + 2 * ↑Real.pi * Complex.I / 5 = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg, Complex.exp_zero]
  have h2 : ω ^ 4 * ω = 1 := by
    rw [← pow_succ, ω_pow_five]
  exact mul_right_cancel₀ ω_ne_zero (h1.trans h2.symm)

private lemma star_χ (a : ZMod 5) : star (χ a) = χ (-a) := by
  have hmul : star (χ a) * χ a = 1 := by
    unfold χ
    rw [star_pow, star_ω, ← mul_pow, ← pow_succ, ω_pow_five, one_pow]
  have hmul2 : χ (-a) * χ a = 1 := by
    rw [← χ_add, neg_add_cancel, χ_zero]
  exact mul_right_cancel₀ (χ_ne_zero a) (hmul.trans hmul2.symm)

private lemma sum_χ_dot (z : F2) : (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte]
    have hdot : ∀ v : F2, dot v 0 = 0 := fun v => by simp [dot]
    simp only [hdot, χ_zero, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card F2 = 25 := by simp [F2]
    rw [hcard]
    norm_num
  · rw [if_neg hz]
    have hex : ∃ i : Fin 2, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨i, hi⟩ := hex
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let e : F2 := fun j => if j = i then (z i)⁻¹ else 0
    have hde : dot e z = 1 := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp only [e, ↓reduceIte, inv_mul_cancel₀ hi]
      · intro j _ hji; simp [e, hji]
      · intro h; exact absurd (mem_univ i) h
    have hshift : (∑ v : F2, χ (dot v z)) = ω * ∑ v : F2, χ (dot v z) := by
      have heq := Fintype.sum_equiv (Equiv.addRight e)
        (fun v : F2 => χ (dot (v + e) z))
        (fun v : F2 => χ (dot v z))
        (fun _ => rfl)
      rw [Finset.mul_sum]
      calc (∑ v : F2, χ (dot v z))
          = ∑ v : F2, χ (dot (v + e) z) := heq.symm
        _ = ∑ v : F2, ω * χ (dot v z) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hadd : dot (v + e) z = dot e z + dot v z := by
              unfold dot
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Pi.add_apply]
              ring
            have hv1 : (1 : ZMod 5).val = 1 := rfl
            rw [hadd, χ_add, hde]
            simp [χ, hv1]
    have hsub : (ω - 1) * (∑ v : F2, χ (dot v z)) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ω_ne_one)

private noncomputable def wC (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (u - x)) * χ (dot v (2 • x - u)) * ψ x

private lemma wC_re (ψ : F2 → ℂ) (u v : F2) :
    (wC ψ u v).re = (∑ x : F2, star (ψ (u - x)) * ω ^ (dot v (2 • x - u)).val * ψ x).re := rfl

private lemma wC_eq_re (ψ : F2 → ℂ) (u v : F2) : wC ψ u v = ((wC ψ u v).re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def]
  unfold wC
  rw [star_sum]
  refine (Fintype.sum_equiv (Equiv.subLeft u)
    (fun x : F2 => star (star (ψ (u - x)) * χ (dot v (2 • x - u)) * ψ x))
    (fun x : F2 => star (ψ (u - x)) * χ (dot v (2 • x - u)) * ψ x)
    fun x => ?_)
  simp only [Equiv.subLeft_apply, star_mul', star_star, star_χ, sub_sub_cancel]
  have hneg : -(dot v (2 • x - u)) = dot v (2 • (u - x) - u) := by
    unfold dot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hneg]
  ring

private lemma zmod5_two_mul_eq_zero {a : F2} (h : 2 • a = 0) : a = 0 := by
  funext i
  have hi : (2 : ZMod 5) * a i = 0 := by
    have := congrFun h i
    simp only [Pi.smul_apply, Pi.zero_apply] at this
    simpa [nsmul_eq_mul] using this
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa only [Pi.zero_apply] using (mul_eq_zero.mp hi).resolve_left h2

private lemma sum_w_eq (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, (wC ψ u v).re) = 25 := by
  have hC : (∑ u : F2, ∑ v : F2, wC ψ u v) = 25 := by
    have h1 : (∑ u : F2, ∑ v : F2, wC ψ u v) =
        ∑ x : F2, ∑ u : F2, star (ψ (u - x)) * ψ x * ∑ v : F2, χ (dot v (2 • x - u)) := by
      calc (∑ u : F2, ∑ v : F2, wC ψ u v)
          = ∑ u : F2, ∑ x : F2, ∑ v : F2, star (ψ (u - x)) * χ (dot v (2 • x - u)) * ψ x := by
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold wC
            rw [Finset.sum_comm]
        _ = ∑ x : F2, ∑ u : F2, ∑ v : F2, star (ψ (u - x)) * ψ x * χ (dot v (2 • x - u)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum]
    rw [h1]
    have h2 : ∀ x : F2, (∑ u : F2, star (ψ (u - x)) * ψ x * ∑ v : F2, χ (dot v (2 • x - u))) =
        25 * (star (ψ x) * ψ x) := by
      intro x
      simp_rw [sum_χ_dot]
      rw [Finset.sum_eq_single (2 • x)]
      · have hsub : 2 • x - x = x := by
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          ring
        simp only [sub_self, ↓reduceIte, hsub]
        ring
      · intro u _ hne
        have hnz : 2 • x - u ≠ 0 := sub_ne_zero.mpr hne.symm
        rw [if_neg hnz, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h2, ← Finset.mul_sum]
    have hnorm : (∑ x : F2, star (ψ x) * ψ x) = 1 := by
      have hterm : ∀ x : F2, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum]
      exact_mod_cast hψ
    rw [hnorm, mul_one]
  have hre := congrArg Complex.re hC
  simpa using hre

private lemma sum_w_sq_eq (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, (wC ψ u v).re ^ 2) = 25 := by
  have hC : (∑ u : F2, ∑ v : F2, wC ψ u v ^ 2) = 25 := by
    have h1 : ∀ u v : F2, wC ψ u v ^ 2 =
        ∑ x₁ : F2, ∑ x₂ : F2,
          (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
            χ (dot v (2 • (x₁ + x₂ - u))) := by
      intro u v
      rw [sq, wC, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hadd : dot v (2 • x₁ - u) + dot v (2 • x₂ - u) = dot v (2 • (x₁ + x₂ - u)) := by
        unfold dot
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        ring
      calc (star (ψ (u - x₁)) * χ (dot v (2 • x₁ - u)) * ψ x₁) *
              (star (ψ (u - x₂)) * χ (dot v (2 • x₂ - u)) * ψ x₂)
          = (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
              (χ (dot v (2 • x₁ - u)) * χ (dot v (2 • x₂ - u))) := by ring
        _ = _ := by rw [← χ_add, hadd]
    simp_rw [h1]
    have hswap : (∑ u : F2, ∑ v : F2, ∑ x₁ : F2, ∑ x₂ : F2,
        (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
          χ (dot v (2 • (x₁ + x₂ - u)))) =
        ∑ x₁ : F2, ∑ x₂ : F2, ∑ u : F2,
          (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
            ∑ v : F2, χ (dot v (2 • (x₁ + x₂ - u))) := by
      have s1 : ∀ u : F2, (∑ v : F2, ∑ x₁ : F2, ∑ x₂ : F2,
          (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
            χ (dot v (2 • (x₁ + x₂ - u)))) =
          ∑ x₁ : F2, ∑ x₂ : F2,
            (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
              ∑ v : F2, χ (dot v (2 • (x₁ + x₂ - u))) := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [s1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ x₁ x₂ : F2,
        (∑ u : F2, (star (ψ (u - x₁)) * ψ x₁ * star (ψ (u - x₂)) * ψ x₂) *
          ∑ v : F2, χ (dot v (2 • (x₁ + x₂ - u)))) =
        25 * ((star (ψ x₁) * ψ x₁) * (star (ψ x₂) * ψ x₂)) := by
      intro x₁ x₂
      simp_rw [sum_χ_dot]
      rw [Finset.sum_eq_single (x₁ + x₂)]
      · simp only [sub_self, smul_zero, ↓reduceIte, add_sub_cancel_left, add_sub_cancel_right]
        ring
      · intro u _ hne
        have hnz : 2 • (x₁ + x₂ - u) ≠ 0 := fun h => hne (sub_eq_zero.mp (zmod5_two_mul_eq_zero h)).symm
        rw [if_neg hnz, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    have hnorm : (∑ x : F2, star (ψ x) * ψ x) = 1 := by
      have hterm : ∀ x : F2, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum]
      exact_mod_cast hψ
    rw [hnorm]
    ring
  have hre : ((∑ u : F2, ∑ v : F2, wC ψ u v ^ 2).re) = 25 := by
    rw [hC]; norm_num
  have hlhs : (∑ u : F2, ∑ v : F2, wC ψ u v ^ 2).re = ∑ u : F2, ∑ v : F2, (wC ψ u v).re ^ 2 := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    conv_lhs => rw [wC_eq_re ψ u v]
    norm_cast
  linarith

private lemma sum4_prod (A B C D : F2 → ℂ) :
    ((∑ z₁ : F2, A z₁) * (∑ z₂ : F2, B z₂)) * ((∑ z₃ : F2, C z₃) * (∑ z₄ : F2, D z₄)) =
      ∑ z₁ : F2, ∑ z₂ : F2, ∑ z₃ : F2, ∑ z₄ : F2, A z₁ * B z₂ * (C z₃ * D z₄) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₃ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

private lemma sum_w_pow_four_eq (ψ : F2 → ℂ) :
    (∑ u : F2, ∑ v : F2, (wC ψ u v).re ^ 4) = 25 * purity ψ := by
  let cC : F2 → F2 → ℂ := fun a b => ∑ x : F2, star (ψ (x + a)) * χ (dot b x) * ψ x
  -- Express LHS in ℂ as 25 * sum over F2^4
  have hLHS : (∑ u : F2, ∑ v : F2, wC ψ u v ^ 4) =
      25 * ∑ q : F2 × F2 × F2 × F2,
        let u := (3 : ℕ) • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)
        star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
        star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2 := by
    have hpow : ∀ u v : F2, wC ψ u v ^ 4 =
        ∑ q : F2 × F2 × F2 × F2,
          (star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
           star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2) *
          χ (dot v (2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u)) := by
      intro u v
      have h4 : wC ψ u v ^ 4 = (wC ψ u v * wC ψ u v) * (wC ψ u v * wC ψ u v) := by ring
      rw [h4, wC, sum4_prod]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
      have hdot : dot v (2 • x₁ - u) + dot v (2 • x₂ - u) +
          (dot v (2 • x₃ - u) + dot v (2 • x₄ - u)) =
          dot v (2 • (x₁ + x₂ + x₃ + x₄) - 4 • u) := by
        unfold dot
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        ring
      have hχ : χ (dot v (2 • x₁ - u)) * χ (dot v (2 • x₂ - u)) *
          (χ (dot v (2 • x₃ - u)) * χ (dot v (2 • x₄ - u))) =
          χ (dot v (2 • (x₁ + x₂ + x₃ + x₄) - 4 • u)) := by
        rw [← χ_add, ← χ_add, ← χ_add, hdot]
      rw [← hχ]
      ring
    simp_rw [hpow]
    have hswap : (∑ u : F2, ∑ v : F2, ∑ q : F2 × F2 × F2 × F2,
        (star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
         star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2) *
        χ (dot v (2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u))) =
        ∑ q : F2 × F2 × F2 × F2, ∑ u : F2,
          (star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
           star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2) *
          ∑ v : F2, χ (dot v (2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u)) := by
      have s1 : ∀ u : F2, (∑ v : F2, ∑ q : F2 × F2 × F2 × F2,
          (star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
           star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2) *
          χ (dot v (2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u))) =
          ∑ q : F2 × F2 × F2 × F2,
            (star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
             star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2) *
            ∑ v : F2, χ (dot v (2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u)) := by
        intro u; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum ..).symm
      simp_rw [s1]; rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [sum_χ_dot]
    let u0 : F2 := (3 : ℕ) • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)
    have hu0 : 2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u0 = 0 := by
      funext i
      simp only [u0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      have h5 : (2 : ZMod 5) - 4 * 3 = 0 := by decide
      calc (2 : ZMod 5) * (q.1 i + q.2.1 i + q.2.2.1 i + q.2.2.2 i) -
              4 * (3 * (q.1 i + q.2.1 i + q.2.2.1 i + q.2.2.2 i))
          = (2 - 4 * 3) * (q.1 i + q.2.1 i + q.2.2.1 i + q.2.2.2 i) := by ring
        _ = 0 := by rw [h5, zero_mul]
    rw [Finset.sum_eq_single u0]
    · simp only [hu0, ↓reduceIte]; ring
    · intro u _ hne
      have hnz : 2 • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) - 4 • u ≠ 0 := by
        intro h0
        apply hne
        funext i
        have hi0 := congrFun h0 i
        have hiu0 := congrFun hu0 i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi0 hiu0
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi0 hiu0
        have h4 : (4 : ZMod 5) * (u i - u0 i) = 0 := by linear_combination hiu0 - hi0
        have h4ne : (4 : ZMod 5) ≠ 0 := by decide
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)
      rw [if_neg hnz, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  -- Express RHS in ℂ as 25 * sum over F2^4
  have hRHS : (∑ a : F2, ∑ b : F2, ((‖cC a b‖ ^ 4 : ℝ) : ℂ)) =
      25 * ∑ p : F2 × F2 × F2 × F2,
        let a := p.1; let z₁ := p.2.1; let z₂ := p.2.2.1; let z₃ := p.2.2.2
        star (ψ (z₁ + a)) * ψ z₁ * star (ψ (z₂ + a)) * ψ z₂ *
        ψ (z₃ + a) * star (ψ z₃) * ψ (z₁ + z₂ - z₃ + a) * star (ψ (z₁ + z₂ - z₃)) := by
    have hnorm4 : ∀ a b : F2, ((‖cC a b‖ ^ 4 : ℝ) : ℂ) =
        (cC a b * cC a b) * (star (cC a b) * star (cC a b)) := by
      intro a b
      have h2 : ((‖cC a b‖ ^ 2 : ℝ) : ℂ) = cC a b * star (cC a b) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ((‖cC a b‖ ^ 4 : ℝ) : ℂ)
          = ((‖cC a b‖ ^ 2 : ℝ) : ℂ) * ((‖cC a b‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (cC a b * star (cC a b)) * (cC a b * star (cC a b)) := by rw [h2]
        _ = _ := by ring
    simp_rw [hnorm4]
    have hexp : ∀ a b : F2, (cC a b * cC a b) * (star (cC a b) * star (cC a b)) =
        ∑ z₁ : F2, ∑ z₂ : F2, ∑ z₃ : F2, ∑ z₄ : F2,
          (star (ψ (z₁ + a)) * ψ z₁ * star (ψ (z₂ + a)) * ψ z₂ *
           ψ (z₃ + a) * star (ψ z₃) * ψ (z₄ + a) * star (ψ z₄)) *
          χ (dot b (z₁ + z₂ - z₃ - z₄)) := by
      intro a b
      have hsc : star (cC a b) = ∑ x : F2, ψ (x + a) * χ (-(dot b x)) * star (ψ x) := by
        unfold cC
        rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [star_mul', star_star, star_χ]
        try ring
      rw [hsc]; dsimp only [cC]
      rw [sum4_prod]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
        Finset.sum_congr rfl fun z₃ _ => Finset.sum_congr rfl fun z₄ _ => ?_
      have hdot : dot b z₁ + dot b z₂ + (-(dot b z₃) + -(dot b z₄)) =
          dot b (z₁ + z₂ - z₃ - z₄) := by
        unfold dot
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have hχ : χ (dot b z₁) * χ (dot b z₂) * (χ (-(dot b z₃)) * χ (-(dot b z₄))) =
          χ (dot b (z₁ + z₂ - z₃ - z₄)) := by
        rw [← χ_add, ← χ_add, ← χ_add, hdot]
      rw [← hχ]
      ring
    simp_rw [hexp]
    simp only [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    -- Swap b inside z₁, z₂, z₃, z₄
    have hsw : (∑ b : F2, ∑ z₁ : F2, ∑ z₂ : F2, ∑ z₃ : F2, ∑ z₄ : F2,
        (star (ψ (z₁ + a)) * ψ z₁ * star (ψ (z₂ + a)) * ψ z₂ *
         ψ (z₃ + a) * star (ψ z₃) * ψ (z₄ + a) * star (ψ z₄)) *
        χ (dot b (z₁ + z₂ - z₃ - z₄))) =
        ∑ z₁ : F2, ∑ z₂ : F2, ∑ z₃ : F2, ∑ z₄ : F2,
          (star (ψ (z₁ + a)) * ψ z₁ * star (ψ (z₂ + a)) * ψ z₂ *
           ψ (z₃ + a) * star (ψ z₃) * ψ (z₄ + a) * star (ψ z₄)) *
          ∑ b : F2, χ (dot b (z₁ + z₂ - z₃ - z₄)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₄ _ => (Finset.mul_sum ..).symm
    rw [hsw]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun z₃ _ => ?_
    simp_rw [sum_χ_dot]
    rw [Finset.sum_eq_single (z₁ + z₂ - z₃)]
    · simp only [sub_self, ↓reduceIte]; ring
    · intro z₄ _ hne
      have hnz : z₁ + z₂ - z₃ - z₄ ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [hnz]
    · intro h; exact absurd (mem_univ _) h
  -- Bijection between the two F2^4 sums
  let Φ : (F2 × F2 × F2 × F2) ≃ (F2 × F2 × F2 × F2) := {
    toFun := fun p => (p.2.1, p.2.2.1, p.2.1 + p.2.2.1 - p.2.2.2 + p.1, p.2.2.2 + p.1)
    invFun := fun q =>
      let u := (3 : ℕ) • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)
      (u - q.1 - q.2.1, q.1, q.2.1, u - q.2.2.1)
    left_inv := fun ⟨a, z₁, z₂, z₃⟩ => by
      have hu : (3 : ℕ) • (z₁ + z₂ + (z₁ + z₂ - z₃ + a) + (z₃ + a)) = z₁ + z₂ + a := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
        have h32 : (3 : ZMod 5) * 2 = 1 := by decide
        calc (3 : ZMod 5) * (z₁ i + z₂ i + (z₁ i + z₂ i - z₃ i + a i) + (z₃ i + a i))
            = (3 * 2) * (z₁ i + z₂ i + a i) := by ring
          _ = z₁ i + z₂ i + a i := by rw [h32, one_mul]
      dsimp only
      rw [hu]
      ext i <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring
    right_inv := fun ⟨x₁, x₂, x₃, x₄⟩ => by
      dsimp only
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · funext i
        simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      · funext i
        simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
        have h5' : (5 : ZMod 5) = 0 := by decide
        calc (3 : ZMod 5) * (x₁ i + x₂ i + x₃ i + x₄ i) - x₃ i +
              ((3 : ZMod 5) * (x₁ i + x₂ i + x₃ i + x₄ i) - x₁ i - x₂ i)
            = 5 * (x₁ i + x₂ i + x₃ i + x₄ i) + x₄ i := by ring
          _ = x₄ i := by rw [h5', zero_mul, zero_add]
  }
  have hsum_eq :
      (∑ p : F2 × F2 × F2 × F2,
        let a := p.1; let z₁ := p.2.1; let z₂ := p.2.2.1; let z₃ := p.2.2.2
        star (ψ (z₁ + a)) * ψ z₁ * star (ψ (z₂ + a)) * ψ z₂ *
        ψ (z₃ + a) * star (ψ z₃) * ψ (z₁ + z₂ - z₃ + a) * star (ψ (z₁ + z₂ - z₃))) =
      ∑ q : F2 × F2 × F2 × F2,
        let u := (3 : ℕ) • (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)
        star (ψ (u - q.1)) * ψ q.1 * star (ψ (u - q.2.1)) * ψ q.2.1 *
        star (ψ (u - q.2.2.1)) * ψ q.2.2.1 * star (ψ (u - q.2.2.2)) * ψ q.2.2.2 := by
    refine Fintype.sum_equiv Φ _ _ fun ⟨a, z₁, z₂, z₃⟩ => ?_
    have hu : (3 : ℕ) • (z₁ + z₂ + (z₁ + z₂ - z₃ + a) + (z₃ + a)) = z₁ + z₂ + a := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      have h32 : (3 : ZMod 5) * 2 = 1 := by decide
      calc (3 : ZMod 5) * (z₁ i + z₂ i + (z₁ i + z₂ i - z₃ i + a i) + (z₃ i + a i))
          = (3 * 2) * (z₁ i + z₂ i + a i) := by ring
        _ = z₁ i + z₂ i + a i := by rw [h32, one_mul]
    dsimp only [Φ, Equiv.coe_fn_mk]
    rw [hu]
    have h1 : z₁ + z₂ + a - z₁ = z₂ + a := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 : z₁ + z₂ + a - z₂ = z₁ + a := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h3 : z₁ + z₂ + a - (z₁ + z₂ - z₃ + a) = z₃ := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h4 : z₁ + z₂ + a - (z₃ + a) = z₁ + z₂ - z₃ := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [h1, h2, h3, h4]
    ring
  have hCeq : (∑ u : F2, ∑ v : F2, wC ψ u v ^ 4) =
      ∑ a : F2, ∑ b : F2, ((‖cC a b‖ ^ 4 : ℝ) : ℂ) := by
    rw [hLHS, hRHS, hsum_eq]
  have hre := congrArg Complex.re hCeq
  have hlhs : (∑ u : F2, ∑ v : F2, wC ψ u v ^ 4).re = ∑ u : F2, ∑ v : F2, (wC ψ u v).re ^ 4 := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    conv_lhs => rw [wC_eq_re ψ u v]
    norm_cast
  have hrhs : (∑ a : F2, ∑ b : F2, ((‖cC a b‖ ^ 4 : ℝ) : ℂ)).re = 25 * purity ψ := by
    simp only [Complex.re_sum, Complex.ofReal_re, purity, cC, χ]
    ring
  linarith

private lemma gram_bound (f : F2 → F2 → ℝ)
    (h1 : (∑ u : F2, ∑ v : F2, f u v) = 25)
    (h2 : (∑ u : F2, ∑ v : F2, f u v ^ 2) = 25) :
    let S3 := ∑ u : F2, ∑ v : F2, f u v ^ 3
    let S4 := ∑ u : F2, ∑ v : F2, f u v ^ 4
    (S3 - 1) ^ 2 ≤ 24 * (S4 - 1) := by
  intro S3 S4
  let t : ℝ := S3 - 1
  let c : ℝ := (24 - t) / 25
  have hnn : (0 : ℝ) ≤ ∑ u : F2, ∑ v : F2, (24 * f u v ^ 2 - t * f u v - c) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hcard : (∑ _u : F2, ∑ _v : F2, (1 : ℝ)) = 625 := by
    simp [F2]; norm_num
  have hexp : (∑ u : F2, ∑ v : F2, (24 * f u v ^ 2 - t * f u v - c) ^ 2) =
      576 * S4 - 48 * t * S3 + (t ^ 2 - 48 * c) * 25 + 2 * t * c * 25 + c ^ 2 * 625 := by
    have hpt : ∀ u v : F2, (24 * f u v ^ 2 - t * f u v - c) ^ 2 =
        576 * f u v ^ 4 - 48 * t * f u v ^ 3 + (t ^ 2 - 48 * c) * f u v ^ 2 +
        2 * t * c * f u v + c ^ 2 * 1 := fun u v => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcard, h1, h2]
  have hsimp : 576 * S4 - 48 * t * S3 + (t ^ 2 - 48 * c) * 25 + 2 * t * c * 25 + c ^ 2 * 625 =
      24 * (24 * (S4 - 1) - (S3 - 1) ^ 2) := by
    dsimp only [c, t]
    ring
  linarith

lemma h1_core : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1.H1 := by
  intro ψ hψ
  dsimp only
  set w : F2 → F2 → ℝ := fun u v =>
    (∑ x : F2, star (ψ (u - x)) * ω ^ (dot v (2 • x - u)).val * ψ x).re
  set M₃ : ℝ := (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, w u v ^ 3
  set N_w : ℝ := ∑ u : F2, ∑ v : F2, max (-w u v) 0
  have hw_eq : ∀ u v, w u v = (wC ψ u v).re := fun _ _ => rfl
  have hS1 : (∑ u : F2, ∑ v : F2, w u v) = 25 := by
    simp_rw [hw_eq]; exact sum_w_eq ψ hψ
  have hS2 : (∑ u : F2, ∑ v : F2, w u v ^ 2) = 25 := by
    simp_rw [hw_eq]; exact sum_w_sq_eq ψ hψ
  have hS4 : (∑ u : F2, ∑ v : F2, w u v ^ 4) = 25 * purity ψ := by
    simp_rw [hw_eq]; exact sum_w_pow_four_eq ψ
  have hS3 : (∑ u : F2, ∑ v : F2, w u v ^ 3) = 25 * M₃ := by
    dsimp only [M₃]; ring
  have hgram : (25 * M₃ - 1) ^ 2 ≤ 24 * (25 * purity ψ - 1) := by
    have hg := gram_bound w hS1 hS2
    dsimp only at hg
    rw [hS3, hS4] at hg
    exact hg
  have hcard : (∑ _u : F2, ∑ _v : F2, (1 : ℝ)) = 625 := by
    simp [F2]; norm_num
  have hfrom_M3_hi : 29 / 125 ≤ M₃ → (49 / 625 : ℝ) ≤ purity ψ := by
    intro hM
    nlinarith
  have hfrom_M3_lo : M₃ ≤ -19 / 125 → (49 / 625 : ℝ) ≤ purity ψ := by
    intro hM
    nlinarith
  rintro (hNw | hMlo | hMhi | hfloor | hceil)
  · -- Case 1: N_w ≤ 225 / 7 (polynomial Hölder via |w|*(|w|-7/25)^2*(|w|+14/25) ≥ 0)
    have habs_sum : (∑ u : F2, ∑ v : F2, |w u v|) = 25 + 2 * N_w := by
      have hpt : ∀ u v : F2, |w u v| = w u v + 2 * max (-w u v) 0 := fun u v => by
        by_cases h : 0 ≤ w u v
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
        · push Not at h
          rw [abs_of_neg h, max_eq_left (by linarith)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hS1]
    have hnn : (0 : ℝ) ≤ ∑ u : F2, ∑ v : F2,
        |w u v| * (|w u v| - 7 / 25) ^ 2 * (|w u v| + 14 / 25) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        have ha : 0 ≤ |w u v| := abs_nonneg _
        have hsq : 0 ≤ (|w u v| - 7 / 25) ^ 2 := sq_nonneg _
        have hp : 0 ≤ |w u v| + 14 / 25 := by linarith
        exact mul_nonneg (mul_nonneg ha hsq) hp
    have hexp : (∑ u : F2, ∑ v : F2,
        |w u v| * (|w u v| - 7 / 25) ^ 2 * (|w u v| + 14 / 25)) =
        25 * purity ψ - 3 * (7 / 25) ^ 2 * 25 + 2 * (7 / 25) ^ 3 * (25 + 2 * N_w) := by
      have hpt : ∀ u v : F2,
          |w u v| * (|w u v| - 7 / 25) ^ 2 * (|w u v| + 14 / 25) =
          w u v ^ 4 - 3 * (7 / 25) ^ 2 * w u v ^ 2 + 2 * (7 / 25) ^ 3 * |w u v| := fun u v => by
        have hsq : |w u v| ^ 2 = w u v ^ 2 := sq_abs _
        have h4 : |w u v| ^ 4 = w u v ^ 4 := by
          calc |w u v| ^ 4 = (|w u v| ^ 2) ^ 2 := by ring
            _ = (w u v ^ 2) ^ 2 := by rw [hsq]
            _ = w u v ^ 4 := by ring
        calc |w u v| * (|w u v| - 7 / 25) ^ 2 * (|w u v| + 14 / 25)
            = |w u v| ^ 4 - 3 * (7 / 25) ^ 2 * |w u v| ^ 2 + 2 * (7 / 25) ^ 3 * |w u v| := by ring
          _ = _ := by rw [h4, hsq]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hS4, hS2, habs_sum]
    linarith
  · exact hfrom_M3_lo hMlo
  · exact hfrom_M3_hi hMhi
  · -- Case 4: ∀ u v, -((√105 - 5) / 50) ≤ w u v => M₃ ≥ 29 / 125
    apply hfrom_M3_hi
    set α : ℝ := (Real.sqrt 105 - 5) / 50
    have hsq105 : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    have hα_quad : 125 * α ^ 2 + 25 * α = 4 := by
      dsimp only [α]
      nlinarith
    have hsqrt_gt : (10 : ℝ) < Real.sqrt 105 := by
      have : Real.sqrt 100 < Real.sqrt 105 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h100 : Real.sqrt 100 = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hden_pos : (0 : ℝ) < 1 + 25 * α := by dsimp only [α]; linarith
    let c : ℝ := (1 + α) / (1 + 25 * α)
    have hnn : (0 : ℝ) ≤ ∑ u : F2, ∑ v : F2, (w u v + α) * (w u v - c) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (by have := hfloor u v; linarith) (sq_nonneg _)
    have hexp : (∑ u : F2, ∑ v : F2, (w u v + α) * (w u v - c) ^ 2) =
        25 * M₃ + (α - 2 * c) * 25 + (c ^ 2 - 2 * α * c) * 25 + α * c ^ 2 * 625 := by
      have hpt : ∀ u v : F2, (w u v + α) * (w u v - c) ^ 2 =
          w u v ^ 3 + (α - 2 * c) * w u v ^ 2 + (c ^ 2 - 2 * α * c) * w u v +
          α * c ^ 2 * 1 := fun u v => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hS3, hS2, hS1, hcard]
    have hbound : -((α - 2 * c) * 25 + (c ^ 2 - 2 * α * c) * 25 + α * c ^ 2 * 625) =
        25 * (29 / 125) := by
      have hc_eq : c * (1 + 25 * α) = 1 + α := div_mul_cancel₀ _ hden_pos.ne'
      have hmul : (-((α - 2 * c) * 25 + (c ^ 2 - 2 * α * c) * 25 + α * c ^ 2 * 625) -
          25 * (29 / 125)) * (1 + 25 * α) = 0 := by
        have h1 : (1 + 25 * α) * c ^ 2 = (1 + α) * c := by
          calc (1 + 25 * α) * c ^ 2 = (c * (1 + 25 * α)) * c := by ring
            _ = (1 + α) * c := by rw [hc_eq]
        nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden_pos.ne')
    linarith
  · -- Case 5: ∀ u v, w u v ≤ (√145 - 5) / 50 => M₃ ≤ -19 / 125
    apply hfrom_M3_lo
    set β : ℝ := (Real.sqrt 145 - 5) / 50
    have hsq145 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
    have hβ_quad : 125 * β ^ 2 + 25 * β = 6 := by
      dsimp only [β]
      nlinarith
    have hsqrt_gt : (12 : ℝ) < Real.sqrt 145 := by
      have : Real.sqrt 144 < Real.sqrt 145 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h144 : Real.sqrt 144 = 12 := by
        rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hden_pos : (0 : ℝ) < 25 * β - 1 := by dsimp only [β]; linarith
    let c : ℝ := -(1 - β) / (25 * β - 1)
    have hnn : (0 : ℝ) ≤ ∑ u : F2, ∑ v : F2, (β - w u v) * (w u v - c) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (by have := hceil u v; linarith) (sq_nonneg _)
    have hexp : (∑ u : F2, ∑ v : F2, (β - w u v) * (w u v - c) ^ 2) =
        -(25 * M₃) + (β + 2 * c) * 25 - (c ^ 2 + 2 * β * c) * 25 + β * c ^ 2 * 625 := by
      have hpt : ∀ u v : F2, (β - w u v) * (w u v - c) ^ 2 =
          (-1 : ℝ) * w u v ^ 3 + (β + 2 * c) * w u v ^ 2 - (c ^ 2 + 2 * β * c) * w u v +
          β * c ^ 2 * 1 := fun u v => by ring
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hS3, hS2, hS1, hcard]
      ring
    have hbound : ((β + 2 * c) * 25 - (c ^ 2 + 2 * β * c) * 25 + β * c ^ 2 * 625) =
        25 * (-19 / 125) := by
      have hc_eq : c * (25 * β - 1) = -(1 - β) := div_mul_cancel₀ _ hden_pos.ne'
      have hmul : (((β + 2 * c) * 25 - (c ^ 2 + 2 * β * c) * 25 + β * c ^ 2 * 625) -
          25 * (-19 / 125)) * (25 * β - 1) = 0 := by
        have h1 : (25 * β - 1) * c ^ 2 = -(1 - β) * c := by
          calc (25 * β - 1) * c ^ 2 = (c * (25 * β - 1)) * c := by ring
            _ = -(1 - β) * c := by rw [hc_eq]
        nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden_pos.ne')
    linarith

end OMA.Proof_two_ququint_R1_H3_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1.H1 :=
  OMA.Proof_two_ququint_R1_H3_R1_H1_R1_H1.h1_core
