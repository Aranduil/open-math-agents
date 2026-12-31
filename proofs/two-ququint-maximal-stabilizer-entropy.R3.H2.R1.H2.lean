import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1

/-!
# Proof of `two-ququint-maximal-stabilizer-entropy.R3.H2.R1.H2`

Diagonal bipartite purity cutoff `γ₃ ≤ 1/4 ∨ 13/25 ≤ γ₃` on the twelve-shift
three-direction Weyl energy `∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2 ≥ 12/625`.

Using the diagonal bijection `(s, d) ↦ ![s + d, s - d]` on `(ℤ/5ℤ)²`, 1D and 2D Parseval
identities on the four diagonal shifts `D_u = {![k, k] : k ≠ 0} ⊆ A` give exact sums of
`r ψ u v` over the 20-element block `D_u × V_diag` (`v 0 = v 1`, governed by `5 γ₃ - 1 - T_diag`)
and the complementary 80-element block `D_u × V_off` (`v 0 ≠ v 1`, governed by
`5 + 4 T_anti - T_rest - 5 γ₃`). Applying Cauchy-Schwarz to these two blocks and to the
3-way partition `S = S_diag ⊔ S_anti ⊔ S_rest` of the axis hypothesis `< 6/4225` closes
both `γ₃ ≤ 1/4` and `13/25 ≤ γ₃` via a single sum-of-squares completion.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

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

private lemma diag_add (s d k : ZMod 5) :
    (![s + d, s - d] : F2) + ![k, k] = ![s + k + d, s + k - d] := by
  funext i; fin_cases i
  · change (s + d) + k = (s + k) + d; ring
  · change (s - d) + k = (s + k) - d; ring

private lemma dot_diag_diag (t s d : ZMod 5) :
    dot ![t, t] ![s + d, s - d] = 2 * t * s := by
  simp only [dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma dot_anti_diag (t s d : ZMod 5) :
    dot ![t, -t] ![s + d, s - d] = 2 * t * d := by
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

private lemma sum_diag_all (ψ : F2 → ℂ) :
    (∑ k : ZMod 5, ∑ v : F2,
      ‖∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot v x).val * ψ x‖ ^ 2) =
    5 * ∑ t : ZMod 5,
      ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot ![t, -t] x).val * ψ x‖ ^ 2 := by
  have hlhs :
      (∑ k : ZMod 5, ∑ v : F2,
        ‖∑ x : F2, star (ψ (x + ![k, k])) * ω ^ (dot v x).val * ψ x‖ ^ 2) =
      25 * ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
    simp_rw [row_sum, ← mul_sum]
    congr 1
    calc
      ∑ k : ZMod 5, ∑ x : F2, ‖ψ (x + ![k, k])‖ ^ 2 * ‖ψ x‖ ^ 2
          = ∑ k : ZMod 5, ∑ p : ZMod 5 × ZMod 5,
              ‖ψ (![p.1 + p.2, p.1 - p.2] + ![k, k])‖ ^ 2 * ‖ψ ![p.1 + p.2, p.1 - p.2]‖ ^ 2 :=
            sum_congr rfl fun k _ => (Fintype.sum_equiv diagEquiv _ _ fun _ => rfl).symm
      _ = ∑ k : ZMod 5, ∑ s : ZMod 5, ∑ d : ZMod 5,
            ‖ψ ![s + k + d, s + k - d]‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2 := by
            refine sum_congr rfl fun k _ => ?_
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
            rw [diag_add]
      _ = ∑ d : ZMod 5, ∑ s : ZMod 5, ∑ k : ZMod 5,
            ‖ψ ![s + k + d, s + k - d]‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2 := by
            rw [sum_comm]
            conv_lhs => arg 2; ext s; rw [sum_comm]
            rw [sum_comm]
      _ = ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
            refine sum_congr rfl fun d _ => ?_
            have hin (s : ZMod 5) :
                (∑ k : ZMod 5, ‖ψ ![s + k + d, s + k - d]‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2) =
                (∑ s' : ZMod 5, ‖ψ ![s' + d, s' - d]‖ ^ 2) * ‖ψ ![s + d, s - d]‖ ^ 2 := by
              rw [← sum_mul]
              congr 1
              exact Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl
            simp_rw [hin, ← mul_sum, sq]
  have hrhs :
      (∑ t : ZMod 5, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot ![t, -t] x).val * ψ x‖ ^ 2) =
      5 * ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
    let g : ZMod 5 → ℂ := fun d => ((∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ)
    have h1 (t : ZMod 5) :
        ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot ![t, -t] x).val * ψ x‖ ^ 2 =
        ‖∑ d : ZMod 5, g d * χ (2 * t * d)‖ ^ 2 := by
      congr 2
      have hterm (x : F2) :
          star (ψ (x + 0)) * ω ^ (dot ![t, -t] x).val * ψ x =
          ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * χ (dot ![t, -t] x) := by
        simp only [add_zero]
        have hsq : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        calc
          star (ψ x) * ω ^ (dot ![t, -t] x).val * ψ x
              = (star (ψ x) * ψ x) * χ (dot ![t, -t] x) := by dsimp only [χ]; ring
          _ = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * χ (dot ![t, -t] x) := by rw [hsq]
      simp_rw [hterm]
      calc
        ∑ x : F2, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * χ (dot ![t, -t] x)
            = ∑ p : ZMod 5 × ZMod 5,
                ((‖ψ ![p.1 + p.2, p.1 - p.2]‖ ^ 2 : ℝ) : ℂ) *
                  χ (dot ![t, -t] ![p.1 + p.2, p.1 - p.2]) :=
              (Fintype.sum_equiv diagEquiv _ _ fun _ => rfl).symm
        _ = ∑ s : ZMod 5, ∑ d : ZMod 5,
              ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) * χ (2 * t * d) := by
              rw [Fintype.sum_prod_type]
              refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
              rw [dot_anti_diag]
        _ = ∑ d : ZMod 5, ∑ s : ZMod 5,
              ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) * χ (2 * t * d) := sum_comm
        _ = ∑ d : ZMod 5, g d * χ (2 * t * d) := by
              refine sum_congr rfl fun d _ => ?_
              dsimp only [g]
              rw [Complex.ofReal_sum, sum_mul]
    simp_rw [h1, parseval1D g]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

private lemma zero_eq_diag_zero : (0 : F2) = ![0, 0] := by
  funext i; fin_cases i <;> simp

private lemma zero_eq_anti_zero : (0 : F2) = ![0, -(0 : ZMod 5)] := by
  funext i; fin_cases i <;> simp

theorem solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2 := by
  dsimp only [OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2]
  intro ψ hn hax hγ₃
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S : Finset F2 := (univ : Finset F2).erase 0
  let A : Finset F2 := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let D_u : Finset F2 := S.filter fun u => u 0 = u 1
  let V_diag : Finset F2 := univ.filter fun v => v 0 = v 1
  let V_off : Finset F2 := univ.filter fun v => v 0 ≠ v 1
  let S_diag : Finset F2 := S.filter fun v => v 0 = v 1
  let S_anti : Finset F2 := S.filter fun v => v 0 = -v 1
  let S_rest : Finset F2 := S.filter fun v => v 0 ≠ v 1 ∧ v 0 ≠ -v 1
  let γ₃ : ℝ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
    ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
  -- Basic evaluation at (0, 0)
  have hr00 : r ψ 0 0 = 1 := by
    have hx (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, pow_zero, mul_one,
        add_zero]
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    dsimp only [r]
    simp_rw [hx]
    rw [← Complex.ofReal_sum, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn]
    simp
  -- Partition of S into S_diag, S_anti, S_rest
  have hdisj12 : Disjoint S_diag S_anti := by decide
  have hdisj123 : Disjoint (S_diag ∪ S_anti) S_rest := by decide
  have hunionS : S_diag ∪ S_anti ∪ S_rest = S := by decide
  have hcard_Sdiag : S_diag.card = 4 := by decide
  have hcard_Santi : S_anti.card = 4 := by decide
  have hcard_Srest : S_rest.card = 16 := by decide
  have hcard_Du : D_u.card = 4 := by decide
  have hcard_Vdiag : V_diag.card = 5 := by decide
  have hcard_Voff : V_off.card = 20 := by decide
  have hDu_sub : D_u ⊆ A := by decide
  have hdisjV : Disjoint V_diag V_off := by decide
  have hunionV : V_diag ∪ V_off = (univ : Finset F2) := by decide
  -- Define T_diag, T_anti, T_rest and centered deviations d₁, d₂, d₃
  let T_diag : ℝ := ∑ v ∈ S_diag, r ψ 0 v
  let T_anti : ℝ := ∑ v ∈ S_anti, r ψ 0 v
  let T_rest : ℝ := ∑ v ∈ S_rest, r ψ 0 v
  let d₁ : ℝ := T_diag - 4 / 26
  let d₂ : ℝ := T_anti - 4 / 26
  let d₃ : ℝ := T_rest - 16 / 26
  have hsum_d1 : ∑ v ∈ S_diag, (r ψ 0 v - 1 / 26) = d₁ := by
    rw [sum_sub_distrib, sum_const, hcard_Sdiag, nsmul_eq_mul]; dsimp only [d₁, T_diag]; ring
  have hsum_d2 : ∑ v ∈ S_anti, (r ψ 0 v - 1 / 26) = d₂ := by
    rw [sum_sub_distrib, sum_const, hcard_Santi, nsmul_eq_mul]; dsimp only [d₂, T_anti]; ring
  have hsum_d3 : ∑ v ∈ S_rest, (r ψ 0 v - 1 / 26) = d₃ := by
    rw [sum_sub_distrib, sum_const, hcard_Srest, nsmul_eq_mul]; dsimp only [d₃, T_rest]; ring
  have hcs1 : d₁ ^ 2 ≤ 4 * ∑ v ∈ S_diag, (r ψ 0 v - 1 / 26) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S_diag) (f := fun v => r ψ 0 v - 1 / 26)
    rw [hsum_d1, hcard_Sdiag] at h
    norm_num at h
    exact h
  have hcs2 : d₂ ^ 2 ≤ 4 * ∑ v ∈ S_anti, (r ψ 0 v - 1 / 26) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S_anti) (f := fun v => r ψ 0 v - 1 / 26)
    rw [hsum_d2, hcard_Santi] at h
    norm_num at h
    exact h
  have hcs3 : d₃ ^ 2 ≤ 16 * ∑ v ∈ S_rest, (r ψ 0 v - 1 / 26) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S_rest) (f := fun v => r ψ 0 v - 1 / 26)
    rw [hsum_d3, hcard_Srest] at h
    norm_num at h
    exact h
  have hax_split :
      (∑ v ∈ S_diag, (r ψ 0 v - 1 / 26) ^ 2) +
      (∑ v ∈ S_anti, (r ψ 0 v - 1 / 26) ^ 2) +
      (∑ v ∈ S_rest, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 := by
    have hs :
        (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) =
        (∑ v ∈ S_diag, (r ψ 0 v - 1 / 26) ^ 2) +
        (∑ v ∈ S_anti, (r ψ 0 v - 1 / 26) ^ 2) +
        (∑ v ∈ S_rest, (r ψ 0 v - 1 / 26) ^ 2) := by
      rw [← hunionS, sum_union hdisj123, sum_union hdisj12]
    linarith [hax]
  have hd_bound : d₁ ^ 2 / 4 + d₂ ^ 2 / 4 + d₃ ^ 2 / 16 < 6 / 4225 := by
    linarith only [hcs1, hcs2, hcs3, hax_split]
  -- Sum over S of r ψ 0 v
  have hsumS : ∑ v ∈ S, r ψ 0 v = T_diag + T_anti + T_rest := by
    rw [← hunionS, sum_union hdisj123, sum_union hdisj12]
  -- Bijections between ZMod 5 and V_diag / S_diag / D_u / S_anti
  have hsum_Vdiag (u : F2) : ∑ v ∈ V_diag, r ψ u v = ∑ t : ZMod 5, r ψ u ![t, t] := by
    symm
    refine sum_nbij (fun t : ZMod 5 => (![t, t] : F2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t _; simp [V_diag]
    · intro a _ b _ h; exact congrFun h 0
    · intro v hv
      simp only [mem_coe, V_diag, mem_filter, mem_univ, true_and] at hv
      refine ⟨v 0, mem_coe.mpr (mem_univ _), ?_⟩
      funext i; fin_cases i
      · rfl
      · simpa using hv
  have hsum_Du (f : F2 → ℝ) : ∑ u ∈ D_u, f u = ∑ k ∈ (univ : Finset (ZMod 5)).erase 0, f ![k, k] := by
    symm
    refine sum_nbij (fun k : ZMod 5 => (![k, k] : F2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      simp only [mem_erase, ne_eq, mem_univ, and_true] at hk
      simp only [D_u, S, mem_filter, mem_erase, ne_eq, mem_univ, and_true]
      exact ⟨fun h0 => hk (congrFun h0 0), rfl⟩
    · intro a _ b _ h; exact congrFun h 0
    · intro u hu
      simp only [mem_coe, D_u, S, mem_filter, mem_erase, ne_eq, mem_univ, and_true] at hu
      refine ⟨u 0, mem_coe.mpr (mem_erase.mpr ⟨?_, mem_univ _⟩), ?_⟩
      · intro h0; apply hu.1; funext i; fin_cases i
        · exact h0
        · simpa [← hu.2] using h0
      · funext i; fin_cases i
        · rfl
        · simpa using hu.2
  have hsum_Sdiag : ∑ t ∈ (univ : Finset (ZMod 5)).erase 0, r ψ 0 ![t, t] = T_diag := by
    change ∑ t ∈ (univ : Finset (ZMod 5)).erase 0, r ψ 0 ![t, t] = ∑ v ∈ D_u, r ψ 0 v
    exact (hsum_Du (fun v => r ψ 0 v)).symm
  have hsum_Santi : ∑ t ∈ (univ : Finset (ZMod 5)).erase 0, r ψ 0 ![t, -t] = T_anti := by
    refine sum_nbij (fun t : ZMod 5 => (![t, -t] : F2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      simp only [mem_erase, ne_eq, mem_univ, and_true] at ht
      simp only [S_anti, S, mem_filter, mem_erase, ne_eq, mem_univ, and_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
      exact fun h0 => ht (congrFun h0 0)
    · intro a _ b _ h; exact congrFun h 0
    · intro v hv
      simp only [mem_coe, S_anti, S, mem_filter, mem_erase, ne_eq, mem_univ, and_true] at hv
      refine ⟨v 0, mem_coe.mpr (mem_erase.mpr ⟨?_, mem_univ _⟩), ?_⟩
      · intro h0; apply hv.1; funext i; fin_cases i
        · exact h0
        · have hneg : -v 1 = 0 := by rw [← hv.2]; exact h0
          simpa using neg_eq_zero.mp hneg
      · funext i; fin_cases i
        · rfl
        · simp [hv.2]
  -- Exact sum on block 1: D_u × V_diag
  have hblock1 : ∑ p ∈ D_u ×ˢ V_diag, r ψ p.1 p.2 = 5 * γ₃ - 1 - T_diag := by
    rw [sum_product]
    simp_rw [hsum_Vdiag]
    rw [hsum_Du]
    have hall := sum_diag_diag ψ
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5))] at hall
    have hk0 : ∑ t : ZMod 5, r ψ ![0, 0] ![t, t] = 1 + T_diag := by
      rw [← zero_eq_diag_zero, ← add_sum_erase _ _ (mem_univ (0 : ZMod 5)),
        ← zero_eq_diag_zero, hr00, hsum_Sdiag]
    change (∑ t : ZMod 5, r ψ ![0, 0] ![t, t]) +
      ∑ k ∈ (univ : Finset (ZMod 5)).erase 0, ∑ t : ZMod 5, r ψ ![k, k] ![t, t] = 5 * γ₃ at hall
    linarith
  -- Exact sum on D_u × univ
  have hall_Du : ∑ u ∈ D_u, ∑ v : F2, r ψ u v = 4 + 4 * T_anti - T_diag - T_rest := by
    rw [hsum_Du]
    have hall := sum_diag_all ψ
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5))] at hall
    have hk0 : ∑ v : F2, r ψ ![0, 0] v = 1 + T_diag + T_anti + T_rest := by
      rw [← zero_eq_diag_zero, ← add_sum_erase _ _ (mem_univ (0 : F2)), hr00]
      change 1 + ∑ v ∈ S, r ψ 0 v = 1 + T_diag + T_anti + T_rest
      rw [hsumS]; ring
    have hanti : ∑ t : ZMod 5, r ψ 0 ![t, -t] = 1 + T_anti := by
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)), ← zero_eq_anti_zero, hr00, hsum_Santi]
    change (∑ v : F2, r ψ ![0, 0] v) +
      ∑ k ∈ (univ : Finset (ZMod 5)).erase 0, ∑ v : F2, r ψ ![k, k] v =
      5 * ∑ t : ZMod 5, r ψ 0 ![t, -t] at hall
    linarith
  -- Exact sum on block 2: D_u × V_off
  have hblock2 : ∑ p ∈ D_u ×ˢ V_off, r ψ p.1 p.2 = 5 + 4 * T_anti - T_rest - 5 * γ₃ := by
    have hsplit : (∑ u ∈ D_u, ∑ v : F2, r ψ u v) =
        (∑ p ∈ D_u ×ˢ V_diag, r ψ p.1 p.2) + (∑ p ∈ D_u ×ˢ V_off, r ψ p.1 p.2) := by
      rw [sum_product, sum_product, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_union hdisjV, hunionV]
    linarith
  -- Centered block sums D₁, D₂
  let D₁ : ℝ := ∑ p ∈ D_u ×ˢ V_diag, (r ψ p.1 p.2 - 1 / 25)
  let D₂ : ℝ := ∑ p ∈ D_u ×ˢ V_off, (r ψ p.1 p.2 - 1 / 25)
  have hcard1 : (D_u ×ˢ V_diag).card = 20 := by rw [card_product, hcard_Du, hcard_Vdiag]
  have hcard2 : (D_u ×ˢ V_off).card = 80 := by rw [card_product, hcard_Du, hcard_Voff]
  have hD1_eq : D₁ = (5 * γ₃ - 127 / 65) - d₁ := by
    dsimp only [D₁]
    rw [sum_sub_distrib, hblock1, sum_const, hcard1, nsmul_eq_mul]
    dsimp only [d₁]; ring
  have hD2_eq : D₂ = (9 / 5 - 5 * γ₃) + 4 * d₂ - d₃ := by
    dsimp only [D₂]
    rw [sum_sub_distrib, hblock2, sum_const, hcard2, nsmul_eq_mul]
    dsimp only [d₂, d₃]; ring
  -- Cauchy-Schwarz lower bound on the energy over A
  have hE1 : D₁ ^ 2 ≤ 20 * ∑ p ∈ D_u ×ˢ V_diag, (r ψ p.1 p.2 - 1 / 25) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := D_u ×ˢ V_diag) (f := fun p => r ψ p.1 p.2 - 1 / 25)
    rw [show ((D_u ×ˢ V_diag).card : ℝ) = 20 by exact_mod_cast hcard1] at h
    exact h
  have hE2 : D₂ ^ 2 ≤ 80 * ∑ p ∈ D_u ×ˢ V_off, (r ψ p.1 p.2 - 1 / 25) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := D_u ×ˢ V_off) (f := fun p => r ψ p.1 p.2 - 1 / 25)
    rw [show ((D_u ×ˢ V_off).card : ℝ) = 80 by exact_mod_cast hcard2] at h
    exact h
  have hE_ge :
      (∑ p ∈ D_u ×ˢ V_diag, (r ψ p.1 p.2 - 1 / 25) ^ 2) +
      (∑ p ∈ D_u ×ˢ V_off, (r ψ p.1 p.2 - 1 / 25) ^ 2) ≤
      ∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2 := by
    have hsub : (∑ u ∈ D_u, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2) ≤
        ∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hDu_sub fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hsplit : (∑ u ∈ D_u, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2) =
        (∑ p ∈ D_u ×ˢ V_diag, (r ψ p.1 p.2 - 1 / 25) ^ 2) +
        (∑ p ∈ D_u ×ˢ V_off, (r ψ p.1 p.2 - 1 / 25) ^ 2) := by
      rw [sum_product, sum_product, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_union hdisjV, hunionV]
    linarith only [hsub, hsplit]
  -- Pure sum-of-squares completion with multiplier c = 1
  let a₁ : ℝ := 5 * γ₃ - 127 / 65
  let a₂ : ℝ := 9 / 5 - 5 * γ₃
  have hquad1 : a₁ ^ 2 / 24 ≤ D₁ ^ 2 / 20 + d₁ ^ 2 / 4 := by
    have hD1' : D₁ = a₁ - d₁ := hD1_eq
    have hs : 0 ≤ (a₁ - 6 * d₁) ^ 2 := sq_nonneg _
    have hid : D₁ ^ 2 / 20 + d₁ ^ 2 / 4 - a₁ ^ 2 / 24 = (a₁ - 6 * d₁) ^ 2 / 120 := by
      rw [hD1']; ring
    linarith only [hs, hid]
  have hquad2 : a₂ ^ 2 / 160 ≤ D₂ ^ 2 / 80 + d₂ ^ 2 / 4 + d₃ ^ 2 / 16 := by
    have hD2' : D₂ = a₂ + 4 * d₂ - d₃ := hD2_eq
    have hs1 : 0 ≤ (a₂ + 8 * d₂ - 2 * d₃) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (d₂ + d₃) ^ 2 := sq_nonneg _
    have hid : D₂ ^ 2 / 80 + d₂ ^ 2 / 4 + d₃ ^ 2 / 16 - a₂ ^ 2 / 160 =
        (a₂ + 8 * d₂ - 2 * d₃) ^ 2 / 160 + (d₂ + d₃) ^ 2 / 20 := by
      rw [hD2']; ring
    linarith only [hs1, hs2, hid]
  have hlb : a₁ ^ 2 / 24 + a₂ ^ 2 / 160 - 6 / 4225 ≤
      ∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2 := by
    linarith only [hE1, hE2, hE_ge, hd_bound, hquad1, hquad2]
  change γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃ at hγ₃
  rcases hγ₃ with hlo | hhi
  · have ha1 : a₁ ≤ -183 / 260 := by dsimp only [a₁]; linarith only [hlo]
    have ha2 : 11 / 20 ≤ a₂ := by dsimp only [a₂]; linarith only [hlo]
    have hsq1 : (183 / 260 : ℝ) ^ 2 ≤ a₁ ^ 2 := by nlinarith only [ha1]
    have hsq2 : (11 / 20 : ℝ) ^ 2 ≤ a₂ ^ 2 := by nlinarith only [ha2]
    linarith only [hlb, hsq1, hsq2]
  · have ha1 : 42 / 65 ≤ a₁ := by dsimp only [a₁]; linarith only [hhi]
    have ha2 : a₂ ≤ -4 / 5 := by dsimp only [a₂]; linarith only [hhi]
    have hsq1 : (42 / 65 : ℝ) ^ 2 ≤ a₁ ^ 2 := by nlinarith only [ha1]
    have hsq2 : (4 / 5 : ℝ) ^ 2 ≤ a₂ ^ 2 := by nlinarith only [ha2]
    linarith only [hlb, hsq1, hsq2]

end OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2.solution
