import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1

/-!
# Even-Weil `13 × 13` Gram envelope, support-18 IPR floor, and 5-way Wigner spectral split on `R1.H3.R1.H1`
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Substantive reduction of `two-ququint-maximal-stabilizer-entropy.R1.H3.R1.H1` (`16 ≤ |supp ψ| ≤ 18`):
1. Proves inline the exact `13 × 13` Hermitian positive-semidefinite even-Weil Gram representation
   `weilGram ψ = (weilV ψ)ᴴ * weilV ψ` satisfying `Tr(weilGram ψ) = 1` and
   `Tr((weilGram ψ)²) = purity ψ` with exact equality.
2. Deduces the sharp Welch spectral deficit `purity ψ - 1 / 13 = ∑ k, (μ_k - 1 / 13)²`, trapping
   every eigenvalue and Rayleigh quotient of `weilGram ψ` inside `(1 / 25, 37 / 325)` whenever
   `purity ψ < 49 / 625`.
3. Discharges inline (strengthening the parent core without extra hypotheses):
   - exact support-size IPR floor `1 / 18 ≤ ∑ x, ‖ψ x‖⁴` from `|supp ψ| ≤ 18`;
   - quantitative two-sided autocorrelation bounds `1 / 50 < C(u) < 37 / 650` for every `u ≠ 0`;
   - dual `25 × 25` probability self-convolution cap `∀ s, ∑ a, ‖ψ a‖² ‖ψ (s - a)‖² < 37 / 325`.
4. Splits off:
   - `H1`: 5-way discrete Gross Wigner spectral obstruction (mana/negativity `N_w ≤ 225 / 7`,
     cubic tails `M₃ ≤ -19 / 125` or `29 / 125 ≤ M₃`, sharp negative-trough floor
     `-(√105 - 5) / 50 ≤ w`, or sharp positive-peak cap `w ≤ (√145 - 5) / 50`), independently
     provable from `WignerMoments` + `SpectralEnvelope`;
   - `H2`: narrowed `16 ≤ |supp ψ| ≤ 18` core equipped with all inline Weil-Gram bounds and all
     five strict Wigner peak/trough/mana/cubic constraints.
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open scoped Matrix ComplexOrder

noncomputable section

private def χ (a : ZMod 5) : ℂ := ω ^ a.val

private def posRep : Fin 12 → F2
  | 0  => ![0, 1]
  | 1  => ![0, 2]
  | 2  => ![1, 0]
  | 3  => ![1, 1]
  | 4  => ![1, 2]
  | 5  => ![1, 3]
  | 6  => ![1, 4]
  | 7  => ![2, 0]
  | 8  => ![2, 1]
  | 9  => ![2, 2]
  | 10 => ![2, 3]
  | 11 => ![2, 4]

private def halfRep : Fin 13 → F2
  | 0  => ![0, 0]
  | ⟨k + 1, hk⟩ => posRep ⟨k, by omega⟩

private def halfWeight (k : Fin 13) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

private def halfWeightSq (k : Fin 13) : ℝ :=
  if k = 0 then 1 else 2

private def weilV (ψ : F2 → ℂ) : Matrix F2 (Fin 13) ℂ :=
  fun x k => (halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)

private def weilGram (ψ : F2 → ℂ) : Matrix (Fin 13) (Fin 13) ℂ :=
  (weilV ψ)ᴴ * weilV ψ

private def weilEv (ψ : F2 → ℂ) : Fin 13 → ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian.eigenvalues

private lemma zmod5_six : (6 : ZMod 5) = 1 := by decide

private lemma halfWeight_sq (k : Fin 13) : halfWeight k ^ 2 = halfWeightSq k := by
  unfold halfWeight halfWeightSq
  split_ifs
  · norm_num
  · exact Real.sq_sqrt (by norm_num)

private lemma halfWeight_nonneg (k : Fin 13) : 0 ≤ halfWeight k := by
  unfold halfWeight
  split_ifs
  · norm_num
  · exact Real.sqrt_nonneg 2

private def decodeF2 : Option (Fin 12 × Bool) → F2
  | none => ![0, 0]
  | some (j, false) => posRep j
  | some (j, true) => -posRep j

private def encodeF2 (x : F2) : Option (Fin 12 × Bool) :=
  match x 0, x 1 with
  | 0, 0 => none
  | 0, 1 => some (0, false)
  | 0, 2 => some (1, false)
  | 0, 3 => some (1, true)
  | 0, 4 => some (0, true)
  | 1, 0 => some (2, false)
  | 1, 1 => some (3, false)
  | 1, 2 => some (4, false)
  | 1, 3 => some (5, false)
  | 1, 4 => some (6, false)
  | 2, 0 => some (7, false)
  | 2, 1 => some (8, false)
  | 2, 2 => some (9, false)
  | 2, 3 => some (10, false)
  | 2, 4 => some (11, false)
  | 3, 0 => some (7, true)
  | 3, 1 => some (11, true)
  | 3, 2 => some (10, true)
  | 3, 3 => some (9, true)
  | 3, 4 => some (8, true)
  | 4, 0 => some (2, true)
  | 4, 1 => some (6, true)
  | 4, 2 => some (5, true)
  | 4, 3 => some (4, true)
  | 4, 4 => some (3, true)

private lemma decode_encode (x : F2) : decodeF2 (encodeF2 x) = x := by
  have h : ∀ a b : ZMod 5, decodeF2 (encodeF2 ![a, b]) = ![a, b] := by decide
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]; exact h (x 0) (x 1)

private lemma encode_decode (p : Option (Fin 12 × Bool)) : encodeF2 (decodeF2 p) = p := by
  decide +revert

private def equivF2Half : Option (Fin 12 × Bool) ≃ F2 where
  toFun := decodeF2
  invFun := encodeF2
  left_inv := encode_decode
  right_inv := decode_encode

private lemma sum_F2_even_real (f : F2 → ℝ) (heven : ∀ i : F2, f (-i) = f i) :
    (∑ i : F2, f i) = ∑ k : Fin 13, halfWeightSq k * f (halfRep k) := by
  rw [← Equiv.sum_comp equivF2Half f, Fintype.sum_option, Fintype.sum_prod_type]
  have hbool (j : Fin 12) :
      (∑ b : Bool, f (equivF2Half (some (j, b)))) = 2 * f (posRep j) := by
    simp only [Fintype.sum_bool, equivF2Half, Equiv.coe_fn_mk, decodeF2]
    rw [heven (posRep j)]; ring
  simp_rw [hbool]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : equivF2Half none = halfRep 0 := rfl
  have hw0 : halfWeightSq 0 = 1 := rfl
  rw [h0, hw0, one_mul]
  congr 1

private lemma sum_F2_even_complex (f : F2 → ℂ) (heven : ∀ i : F2, f (-i) = f i) :
    (∑ i : F2, f i) = ∑ k : Fin 13, (halfWeightSq k : ℂ) * f (halfRep k) := by
  rw [← Equiv.sum_comp equivF2Half f, Fintype.sum_option, Fintype.sum_prod_type]
  have hbool (j : Fin 12) :
      (∑ b : Bool, f (equivF2Half (some (j, b)))) = 2 * f (posRep j) := by
    simp only [Fintype.sum_bool, equivF2Half, Equiv.coe_fn_mk, decodeF2]
    rw [heven (posRep j)]; ring
  simp_rw [hbool]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : equivF2Half none = halfRep 0 := rfl
  have hw0 : (halfWeightSq 0 : ℂ) = 1 := by simp [halfWeightSq]
  rw [h0, hw0, one_mul]
  congr 1

private def sumDiffEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((3 : ZMod 5) • (q.1 + q.2), (3 : ZMod 5) • (q.1 - q.2))
  left_inv p := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])
  right_inv q := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])

private def diffSumEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((3 : ZMod 5) • (q.2 + q.1), (3 : ZMod 5) • (q.2 - q.1))
  left_inv p := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])
  right_inv q := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])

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
  have hne : χ a ≠ 0 := by intro h0; have := norm_chi a; simp [h0] at this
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
  have hlt : a.val < 5 := ZMod.val_lt a
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  omega

private lemma sum_chi_zmod5 (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  split_ifs with ha
  · subst ha; simp [chi_zero]
  · have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun t => ?_
      change χ a * χ (a * t) = χ (a * (t + 1))
      rw [mul_add, mul_one, chi_add]; ring
    have hsub : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private lemma sum_chi_dot_F2 (d : F2) :
    (∑ v : F2, χ (dot v d)) = if d = 0 then 25 else 0 := by
  have heq : (∑ v : F2, χ (dot v d)) =
      (∑ v0 : ZMod 5, χ (d 0 * v0)) * (∑ v1 : ZMod 5, χ (d 1 * v1)) := by
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : ZMod 5 × ZMod 5 ≃ F2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
    simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, chi_add]
    ring_nf
  rw [heq, sum_chi_zmod5, sum_chi_zmod5]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · have hd : d = 0 := by ext i; fin_cases i <;> assumption
    rw [if_pos h0, if_pos h1, if_pos hd]; norm_num
  · have hd : d ≠ 0 := fun h => h1 (by simp [h])
    rw [if_neg h1, mul_zero, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring

private lemma purity_eq_sum_rect_sq (ψ : F2 → ℂ) :
    purity ψ = ∑ u : F2, ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  have hrow (u : F2) :
      (∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4) =
      25 * ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    let g : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
    let S : F2 → ℂ := fun w => ∑ x : F2, g (x + w) * star (g x)
    have hpt (v : F2) :
        (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℂ) =
        ∑ w : F2, S w * χ (dot v w) := by
      have hterm : (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) =
          ∑ x : F2, g x * χ (dot v x) :=
        sum_congr rfl fun x _ => by simp only [g, χ]; ring
      rw [hterm, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
      simp_rw [mul_sum, star_mul, star_chi]
      have hreidx :
          (∑ x : F2, ∑ y : F2, (g x * χ (dot v x)) * (χ (-dot v y) * star (g y))) =
          ∑ w : F2, ∑ y : F2, (g (y + w) * star (g y)) * χ (dot v w) := by
        rw [sum_comm]
        have hinner (y : F2) :
            (∑ x : F2, (g x * χ (dot v x)) * (χ (-dot v y) * star (g y))) =
            ∑ w : F2, (g (y + w) * star (g y)) * χ (dot v w) := by
          refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun w => ?_).symm
          change (g (y + w) * star (g y)) * χ (dot v w) =
            (g (y + w) * χ (dot v (y + w))) * (χ (-dot v y) * star (g y))
          have hch : χ (dot v (y + w)) * χ (-dot v y) = χ (dot v w) := by
            rw [← chi_add, dot_add_right]; ring_nf
          symm
          calc
            (g (y + w) * χ (dot v (y + w))) * (χ (-dot v y) * star (g y))
                = (g (y + w) * star (g y)) * (χ (dot v (y + w)) * χ (-dot v y)) := by ring
            _ = (g (y + w) * star (g y)) * χ (dot v w) := by rw [hch]
        simp_rw [hinner]
        exact sum_comm
      rw [hreidx]
      exact sum_congr rfl fun w _ => by rw [← sum_mul]
    have hC :
        (∑ v : F2, (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 : ℂ)) =
        (25 : ℂ) * ∑ w : F2, (‖S w‖ ^ 2 : ℂ) := by
      have h4 (v : F2) :
          (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 : ℂ) =
          (∑ w : F2, S w * χ (dot v w)) * star (∑ w : F2, S w * χ (dot v w)) := by
        rw [← hpt v, Complex.star_def, map_pow, Complex.conj_ofReal]; ring
      simp_rw [h4, star_sum, sum_mul, mul_sum, star_mul, star_chi]
      rw [sum_comm]
      have hswap :
          (∑ w₁ : F2, ∑ v : F2, ∑ w₂ : F2,
            S w₁ * χ (dot v w₁) * (χ (-dot v w₂) * star (S w₂))) =
          ∑ w₁ : F2, ∑ w₂ : F2, S w₁ * star (S w₂) * (∑ v : F2, χ (dot v (w₁ - w₂))) := by
        refine sum_congr rfl fun w₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w₂ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        have hch : χ (dot v w₁) * χ (-dot v w₂) = χ (dot v (w₁ - w₂)) := by
          rw [← chi_add, dot_sub_right, sub_eq_add_neg]
        calc
          S w₁ * χ (dot v w₁) * (χ (-dot v w₂) * star (S w₂))
              = S w₁ * star (S w₂) * (χ (dot v w₁) * χ (-dot v w₂)) := by ring
          _ = S w₁ * star (S w₂) * χ (dot v (w₁ - w₂)) := by rw [hch]
      rw [hswap]
      simp_rw [sum_chi_dot_F2]
      have hdiag (w₁ : F2) :
          (∑ w₂ : F2, S w₁ * star (S w₂) * (if w₁ - w₂ = 0 then (25 : ℂ) else 0)) =
          25 * (‖S w₁‖ ^ 2 : ℂ) := by
        rw [Finset.sum_eq_single w₁]
        · simp only [sub_self, ↓reduceIte]
          rw [Complex.star_def, Complex.mul_conj']; ring
        · intro w₂ _ hne
          have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne.symm
          rw [if_neg hsub, mul_zero]
        · intro h; exact absurd (mem_univ w₁) h
      simp_rw [hdiag]
    have hR := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re] at hR
    have hSeq (w : F2) :
        S w = ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, star_mul, star_star]; ring
    simp_rw [hSeq] at hR
    exact hR
  unfold purity
  simp_rw [hrow, ← mul_sum]
  ring

private lemma weilGram_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ((weilGram ψ).trace).re = 1 := by
  have hdiag (k : Fin 13) :
      ((weilGram ψ) k k).re =
      halfWeightSq k * ∑ x : F2, ‖ψ (x + halfRep k)‖ ^ 2 * ‖ψ (x - halfRep k)‖ ^ 2 := by
    simp only [weilGram, Matrix.mul_apply, Matrix.conjTranspose_apply, weilV, Complex.re_sum]
    have hpt (x : F2) :
        (star ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) *
          ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k))).re =
        halfWeightSq k * (‖ψ (x + halfRep k)‖ ^ 2 * ‖ψ (x - halfRep k)‖ ^ 2) := by
      have h1 : star ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) *
          ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) =
          ((‖(halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfWeight_nonneg k), mul_pow, mul_pow, halfWeight_sq k, mul_assoc]
    simp_rw [hpt, ← mul_sum]
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  simp_rw [hdiag]
  have heven : ∀ i : F2,
      (∑ x : F2, ‖ψ (x + -i)‖ ^ 2 * ‖ψ (x - -i)‖ ^ 2) =
      ∑ x : F2, ‖ψ (x + i)‖ ^ 2 * ‖ψ (x - i)‖ ^ 2 := fun i =>
    sum_congr rfl fun x _ => by rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [← sum_F2_even_real (fun i => ∑ x : F2, ‖ψ (x + i)‖ ^ 2 * ‖ψ (x - i)‖ ^ 2) heven]
  rw [sum_comm, ← Fintype.sum_prod_type']
  have hsd := Equiv.sum_comp sumDiffEquiv (fun q : F2 × F2 => ‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2)
  change (∑ p : F2 × F2, ‖ψ (p.1 + p.2)‖ ^ 2 * ‖ψ (p.1 - p.2)‖ ^ 2) =
      ∑ q : F2 × F2, ‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2 at hsd
  rw [hsd, Fintype.sum_prod_type]
  change (∑ x : F2, ∑ y : F2, ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2) = 1
  have hn' : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
  simp_rw [← mul_sum, hn', mul_one]
  exact hn'

private lemma weilGram_trace_sq (ψ : F2 → ℂ) :
    ((weilGram ψ * weilGram ψ).trace).re = purity ψ := by
  have hH : (weilGram ψ).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian
  have htr : ((weilGram ψ * weilGram ψ).trace).re =
      ∑ a : Fin 13, ∑ b : Fin 13, ‖(weilGram ψ) a b‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    have hba : (weilGram ψ) b a = star ((weilGram ψ) a b) := by
      have hh := congrFun (congrFun hH.eq b) a
      simpa [Matrix.conjTranspose_apply] using hh.symm
    rw [hba, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  let B : F2 → F2 → ℂ := fun x i => ψ (x + i) * ψ (x - i)
  let G : F2 → F2 → ℝ := fun i j => ‖∑ x : F2, star (B x i) * B x j‖ ^ 2
  have hEntry (a b : Fin 13) :
      ‖(weilGram ψ) a b‖ ^ 2 = halfWeightSq a * (halfWeightSq b * G (halfRep a) (halfRep b)) := by
    have hval : (weilGram ψ) a b =
        ((halfWeight a * halfWeight b : ℝ) : ℂ) * ∑ x : F2, star (B x (halfRep a)) * B x (halfRep b) := by
      simp only [weilGram, Matrix.mul_apply, Matrix.conjTranspose_apply, weilV, B, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hval, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (halfWeight_nonneg a) (halfWeight_nonneg b)),
      mul_pow, mul_pow, halfWeight_sq a, halfWeight_sq b]
    dsimp only [G]; ring
  simp_rw [hEntry]
  have hB_even (x i : F2) : B x (-i) = B x i := by
    dsimp only [B]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hG_even_r (i j : F2) : G i (-j) = G i j := by dsimp only [G]; simp_rw [hB_even]
  have hG_even_l (i j : F2) : G (-i) j = G i j := by dsimp only [G]; simp_rw [hB_even]
  have hinner (a : Fin 13) :
      (∑ b : Fin 13, halfWeightSq a * (halfWeightSq b * G (halfRep a) (halfRep b))) =
      halfWeightSq a * ∑ j : F2, G (halfRep a) j := by
    rw [← mul_sum, sum_F2_even_real (fun j => G (halfRep a) j) (hG_even_r (halfRep a))]
  simp_rw [hinner]
  have houter_even : ∀ i : F2, (∑ j : F2, G (-i) j) = ∑ j : F2, G i j := fun i =>
    sum_congr rfl fun j _ => hG_even_l i j
  rw [← sum_F2_even_real (fun i => ∑ j : F2, G i j) houter_even, ← Fintype.sum_prod_type']
  have hrot (i j : F2) :
      G i j = ‖∑ x : F2, star (ψ (x + (i + j) + (i - j))) * ψ (x + (i + j)) *
        (ψ (x + (i - j)) * star (ψ x))‖ ^ 2 := by
    dsimp only [G, B]; congr 2
    refine Fintype.sum_equiv (Equiv.addRight (-i)) _ _ fun x => ?_
    change star (ψ (x + i) * ψ (x - i)) * (ψ (x + j) * ψ (x - j)) =
      star (ψ (x + -i + (i + j) + (i - j))) * ψ (x + -i + (i + j)) *
        (ψ (x + -i + (i - j)) * star (ψ (x + -i)))
    simp only [star_mul]
    have h1 : x + -i + (i + j) + (i - j) = x + i := by abel
    have h2 : x + -i + (i + j) = x + j := by abel
    have h3 : x + -i + (i - j) = x - j := by abel
    have h4 : x + -i = x - i := (sub_eq_add_neg x i).symm
    rw [h1, h2, h3, h4]; ring
  have hGeq :
      (∑ p : F2 × F2, G p.1 p.2) =
      ∑ p : F2 × F2, ‖∑ x : F2, star (ψ (x + p.2 + p.1)) * ψ (x + p.2) *
        (ψ (x + p.1) * star (ψ x))‖ ^ 2 := by
    calc
      (∑ p : F2 × F2, G p.1 p.2)
          = ∑ p : F2 × F2, ‖∑ x : F2, star (ψ (x + (p.1 + p.2) + (p.1 - p.2))) *
              ψ (x + (p.1 + p.2)) * (ψ (x + (p.1 - p.2)) * star (ψ x))‖ ^ 2 :=
            sum_congr rfl fun p _ => hrot p.1 p.2
      _ = ∑ q : F2 × F2, ‖∑ x : F2, star (ψ (x + q.2 + q.1)) * ψ (x + q.2) *
              (ψ (x + q.1) * star (ψ x))‖ ^ 2 :=
            Equiv.sum_comp diffSumEquiv
              (fun q : F2 × F2 => ‖∑ x : F2, star (ψ (x + q.2 + q.1)) * ψ (x + q.2) *
                (ψ (x + q.1) * star (ψ x))‖ ^ 2)
  rw [hGeq, Fintype.sum_prod_type (f := fun p : F2 × F2 =>
    ‖∑ x : F2, star (ψ (x + p.2 + p.1)) * ψ (x + p.2) * (ψ (x + p.1) * star (ψ x))‖ ^ 2),
    purity_eq_sum_rect_sq ψ]

private lemma herm13_trace_pow_eq_sum_ev {A : Matrix (Fin 13) (Fin 13) ℂ}
    (hA : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ k : Fin 13, (hA.eigenvalues k) ^ n := by
  let U : Matrix (Fin 13) (Fin 13) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℂ)
  have hspec : A = U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * Uᴴ := by
    intro m
    induction m with
    | zero =>
      have hU1 : U * Uᴴ = 1 := by
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using h
      simp [hU1]
    | succ m ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) *
              Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ (m + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun k : Fin 13 => ((hA.eigenvalues k ^ m : ℝ) : ℂ) * (hA.eigenvalues k : ℂ)) =
                  (fun k : Fin 13 => ((hA.eigenvalues k ^ (m + 1) : ℝ) : ℂ)) := by
                funext k; push_cast; rw [pow_succ]
              rw [hdiag]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

private lemma weilEv_window_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (k₀ : Fin 13) :
    1 / 25 < weilEv ψ k₀ ∧ weilEv ψ k₀ < 37 / 325 := by
  have hsum1 : ∑ k : Fin 13, weilEv ψ k = 1 := by
    have h := herm13_trace_pow_eq_sum_ev (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian 1
    simp only [pow_one] at h
    change ((weilGram ψ).trace).re = ∑ k : Fin 13, weilEv ψ k at h
    rw [weilGram_trace ψ hn] at h; exact h.symm
  have hsum2 : ∑ k : Fin 13, weilEv ψ k ^ 2 = purity ψ := by
    have h := herm13_trace_pow_eq_sum_ev (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian 2
    rw [sq] at h
    change ((weilGram ψ * weilGram ψ).trace).re = ∑ k : Fin 13, weilEv ψ k ^ 2 at h
    rw [weilGram_trace_sq ψ] at h; exact h.symm
  have hdef : purity ψ - 1 / 13 = ∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2 := by
    have hcard : ((univ : Finset (Fin 13)).card : ℝ) = 13 := by norm_num
    have hexp : (∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2) =
        (∑ k : Fin 13, weilEv ψ k ^ 2) - (2 / 13) * (∑ k : Fin 13, weilEv ψ k) +
        ((univ : Finset (Fin 13)).card : ℝ) * (1 / 13 : ℝ) ^ 2 := by
      have hpt (k : Fin 13) : (weilEv ψ k - 1 / 13) ^ 2 =
          weilEv ψ k ^ 2 - (2 / 13) * weilEv ψ k + (1 / 13 : ℝ) ^ 2 := by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [hexp, hsum2, hsum1, hcard]; ring
  let T : Finset (Fin 13) := (univ : Finset (Fin 13)).erase k₀
  have hTcard : (T.card : ℝ) = 12 := by
    have h12 : T.card = 12 := by simp [T]
    exact_mod_cast h12
  have hsumT : ∑ k ∈ T, (weilEv ψ k - 1 / 13) = -(weilEv ψ k₀ - 1 / 13) := by
    have h0 : ∑ k : Fin 13, (weilEv ψ k - 1 / 13) = 0 := by
      rw [sum_sub_distrib, hsum1, sum_const, card_univ, Fintype.card_fin]; norm_num
    rw [← add_sum_erase _ _ (mem_univ k₀)] at h0; linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun k => weilEv ψ k - 1 / 13)
  rw [hTcard, hsumT] at hcs
  have htot : (weilEv ψ k₀ - 1 / 13) ^ 2 + ∑ k ∈ T, (weilEv ψ k - 1 / 13) ^ 2 =
      purity ψ - 1 / 13 := by
    rw [hdef, ← add_sum_erase _ _ (mem_univ k₀)]
  have hsq : (weilEv ψ k₀ - 1 / 13) ^ 2 < (12 / 325 : ℝ) ^ 2 := by nlinarith only [hcs, htot, hbad]
  constructor <;> nlinarith only [hsq]

private lemma weilGram_rayleigh_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (u : Fin 13 → ℂ) (hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1) :
    1 / 25 < (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re ∧
    (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re < 37 / 325 := by
  let hH : (weilGram ψ).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian
  let U : Matrix (Fin 13) (Fin 13) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℂ)
  have hspec : weilGram ψ = U * Matrix.diagonal (fun k => (weilEv ψ k : ℂ)) * Uᴴ := by
    have hev : ∀ k : Fin 13, hH.eigenvalues k = weilEv ψ k := fun _ => rfl
    have h := hH.spectral_theorem
    simpa [U, hev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  let w : Fin 13 → ℂ := Uᴴ *ᵥ u
  have hw_norm : ∑ k : Fin 13, ‖w k‖ ^ 2 = 1 := by
    have h1 : (star w ⬝ᵥ w : ℂ) = star u ⬝ᵥ u := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_conjTranspose, hUU, Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    have hdot (v : Fin 13 → ℂ) : (star v ⬝ᵥ v).re = ∑ k : Fin 13, ‖v k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdot w, hdot u, hu] at hre; exact hre
  have hray : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re = ∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2 := by
    have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) =
        star w ⬝ᵥ (Matrix.diagonal (fun k => (weilEv ψ k : ℂ)) *ᵥ w) := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hC]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    have hm : star (w k) * ((weilEv ψ k : ℂ) * w k) = ((weilEv ψ k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      have : star (w k) * w k = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      calc
        star (w k) * ((weilEv ψ k : ℂ) * w k) = (weilEv ψ k : ℂ) * (star (w k) * w k) := by ring
        _ = (weilEv ψ k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by rw [this]
        _ = ((weilEv ψ k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, Complex.ofReal_re]
  rw [hray]
  have hex : ∃ k₀ : Fin 13, 0 < ‖w k₀‖ ^ 2 := by
    by_contra h; push Not at h
    have h0 : ∑ k : Fin 13, ‖w k‖ ^ 2 ≤ 0 := sum_nonpos fun k _ => h k
    linarith [hw_norm]
  obtain ⟨k₀, hk₀⟩ := hex
  have hlo : (∑ k : Fin 13, (1 / 25 : ℝ) * ‖w k‖ ^ 2) < ∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (weilEv_window_of_lt_49_625 ψ hn hbad k).1.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (weilEv_window_of_lt_49_625 ψ hn hbad k₀).1 hk₀
  have hhi : (∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2) < ∑ k : Fin 13, (37 / 325 : ℝ) * ‖w k‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (weilEv_window_of_lt_49_625 ψ hn hbad k).2.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (weilEv_window_of_lt_49_625 ψ hn hbad k₀).2 hk₀
  rw [← mul_sum, hw_norm, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma evenKernel_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (α : F2 → ℂ)
    (heven : ∀ i : F2, α (-i) = α i) (hα : ∑ i : F2, ‖α i‖ ^ 2 = 1) :
    1 / 25 < ∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 ∧
    (∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2) < 37 / 325 := by
  let u : Fin 13 → ℂ := fun k => (halfWeight k : ℂ) * α (halfRep k)
  have hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1 := by
    have hpt (k : Fin 13) : ‖u k‖ ^ 2 = halfWeightSq k * ‖α (halfRep k)‖ ^ 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (halfWeight_nonneg k),
        mul_pow, halfWeight_sq k]
    simp_rw [hpt]
    have hneven : ∀ i : F2, ‖α (-i)‖ ^ 2 = ‖α i‖ ^ 2 := fun i => by rw [heven i]
    rw [← sum_F2_even_real (fun i => ‖α i‖ ^ 2) hneven]; exact hα
  have hVu (x : F2) : (weilV ψ *ᵥ u) x = ∑ i : F2, α i * ψ (x + i) * ψ (x - i) := by
    have hf_even : ∀ i : F2, α (-i) * ψ (x + -i) * ψ (x - -i) = α i * ψ (x + i) * ψ (x - i) := by
      intro i; rw [heven i, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [sum_F2_even_complex (fun i => α i * ψ (x + i) * ψ (x - i)) hf_even]
    simp only [Matrix.mulVec, dotProduct, weilV, u]
    refine sum_congr rfl fun k _ => ?_
    have hw : (halfWeight k : ℂ) * (halfWeight k : ℂ) = (halfWeightSq k : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, halfWeight_sq k]
    calc
      (halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k) * ((halfWeight k : ℂ) * α (halfRep k))
          = ((halfWeight k : ℂ) * (halfWeight k : ℂ)) *
            (α (halfRep k) * ψ (x + halfRep k) * ψ (x - halfRep k)) := by ring
      _ = (halfWeightSq k : ℂ) * (α (halfRep k) * ψ (x + halfRep k) * ψ (x - halfRep k)) := by rw [hw]
  have hray : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re =
      ∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 := by
    have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) = star (weilV ψ *ᵥ u) ⬝ᵥ (weilV ψ *ᵥ u) := by
      unfold weilGram
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    rw [hC]
    simp only [dotProduct, Pi.star_apply, hVu, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hray]
  exact weilGram_rayleigh_bounds_of_lt_49_625 ψ hn hbad u hu

private lemma autocorr_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (u : F2) (hu : u ≠ 0) :
    1 / 50 < ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ∧
    (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) < 37 / 650 := by
  let v : F2 := (3 : ZMod 5) • u
  have hv : v ≠ 0 := by
    intro h0
    have h2 : (2 : ZMod 5) • v = 0 := by simp [h0]
    have h23 : (2 : ZMod 5) • ((3 : ZMod 5) • u) = u := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
    exact hu (h23 ▸ h2)
  have hne_neg : v ≠ -v := by
    intro h
    have h2 : (2 : ZMod 5) • v = 0 := by
      ext i; have hi := congrFun h i
      simp only [Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have h3 : (3 : ZMod 5) • ((2 : ZMod 5) • v) = v := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
    exact hv (by rw [← h3, h2, smul_zero])
  let c2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let α : F2 → ℂ := fun i => if i = v ∨ i = -v then c2 else 0
  have heven : ∀ i : F2, α (-i) = α i := by
    intro i; dsimp only [α]
    have hiff : (-i = v ∨ -i = -v) ↔ (i = v ∨ i = -v) := by
      constructor <;> rintro (h | h)
      · right; rw [← neg_neg i, h]
      · left; exact neg_inj.mp h
      · right; rw [h]
      · left; rw [h, neg_neg]
    rw [if_congr hiff rfl rfl]
  have hα : ∑ i : F2, ‖α i‖ ^ 2 = 1 := by
    have hpair : (∑ i : F2, ‖α i‖ ^ 2) = ‖α v‖ ^ 2 + ‖α (-v)‖ ^ 2 := by
      rw [← Finset.sum_subset (show ({v, -v} : Finset F2) ⊆ univ from subset_univ _)]
      · rw [Finset.sum_pair hne_neg]
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [α, hi.1, hi.2]
    rw [hpair]
    have hc2 : ‖c2‖ ^ 2 = 1 / 2 := by
      dsimp only [c2]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
    simp only [α, true_or, or_true, ↓reduceIte, hc2]; norm_num
  have hval : (∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2) =
      2 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    have hpt (x : F2) :
        ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 =
        2 * (‖ψ (x + v)‖ ^ 2 * ‖ψ (x - v)‖ ^ 2) := by
      have hsum : (∑ i : F2, α i * ψ (x + i) * ψ (x - i)) =
          (2 * c2) * (ψ (x + v) * ψ (x - v)) := by
        rw [← Finset.sum_subset (show ({v, -v} : Finset F2) ⊆ univ from subset_univ _)]
        · rw [Finset.sum_pair hne_neg]
          simp only [α, true_or, or_true, ↓reduceIte, sub_neg_eq_add, ← sub_eq_add_neg]; ring
        · intro i _ hi
          simp only [mem_insert, mem_singleton, not_or] at hi
          simp [α, hi.1, hi.2]
      rw [hsum, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
      have h2c : ‖(2 : ℂ)‖ ^ 2 * ‖c2‖ ^ 2 = 2 := by
        dsimp only [c2]
        rw [Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [h2c]
    simp_rw [hpt, ← mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (-v)) _ _ fun x => ?_
    change ‖ψ (x + v)‖ ^ 2 * ‖ψ (x - v)‖ ^ 2 = ‖ψ ((x + -v) + u)‖ ^ 2 * ‖ψ (x + -v)‖ ^ 2
    have h2v : v + v = u := by
      ext i; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
    have h1 : x + -v + u = x + v := by rw [← h2v]; abel
    have h2 : x + -v = x - v := (sub_eq_add_neg x v).symm
    rw [h1, h2]
  have hb := evenKernel_bounds_of_lt_49_625 ψ hn hbad α heven hα
  rw [hval] at hb
  constructor <;> linarith [hb.1, hb.2]

private lemma selfConv_lt_37_325_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (s : F2) :
    ∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2 < 37 / 325 := by
  let x₀ : F2 := (3 : ZMod 5) • s
  have h2x0 : 2 • x₀ = s := by
    ext i; simp only [x₀, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring_nf; simp [zmod5_six]
  let w : F2 → ℂ := Pi.single x₀ (1 : ℂ)
  have hw : ∑ x : F2, ‖w x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x₀]
    · simp [w]
    · intro x _ hne; simp [w, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (mem_univ x₀) h
  let z : Fin 13 → ℂ := (weilV ψ)ᴴ *ᵥ w
  set nz : ℝ := ∑ k : Fin 13, ‖z k‖ ^ 2
  have hval : nz = ∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2 := by
    have hk (k : Fin 13) :
        ‖z k‖ ^ 2 = halfWeightSq k * (‖ψ (x₀ + halfRep k)‖ ^ 2 * ‖ψ (x₀ - halfRep k)‖ ^ 2) := by
      have hdot : z k = star (weilV ψ x₀ k) := by
        simp only [z, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single x₀]
        · simp [w]
        · intro x _ hne; simp [w, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (mem_univ x₀) h
      rw [hdot, norm_star, weilV, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfWeight_nonneg k), mul_pow, mul_pow, halfWeight_sq k, mul_assoc]
    change (∑ k : Fin 13, ‖z k‖ ^ 2) = _
    simp_rw [hk]
    have heven : ∀ i : F2, ‖ψ (x₀ + -i)‖ ^ 2 * ‖ψ (x₀ - -i)‖ ^ 2 =
        ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2 := fun i => by
      rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [← sum_F2_even_real (fun i => ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2) heven]
    refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun i => ?_
    change ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2 = ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (s - (x₀ + i))‖ ^ 2
    have hsub : s - (x₀ + i) = x₀ - i := by
      rw [← h2x0]
      ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hsub]
  rw [← hval]
  by_cases hnz : nz = 0
  · rw [hnz]; norm_num
  have hnz_pos : 0 < nz := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hnz)
  have hinner : (nz : ℂ) = star w ⬝ᵥ (weilV ψ *ᵥ z) := by
    have h1 : (nz : ℂ) = star z ⬝ᵥ z := by
      simp only [nz, dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [h1]
    have hz : star z = star w ᵥ* weilV ψ := by
      dsimp only [z]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hz, ← Matrix.dotProduct_mulVec]
  have hcs_norm : nz ^ 2 ≤ ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 := by
    have hle1 : nz ≤ ∑ x : F2, ‖w x‖ * ‖(weilV ψ *ᵥ z) x‖ := by
      have hn1 : nz = ‖(nz : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hnz_pos.le]
      rw [hn1, hinner]
      calc
        ‖star w ⬝ᵥ (weilV ψ *ᵥ z)‖
            = ‖∑ x : F2, star (w x) * (weilV ψ *ᵥ z) x‖ := rfl
        _ ≤ ∑ x : F2, ‖star (w x) * (weilV ψ *ᵥ z) x‖ := norm_sum_le _ _
        _ = ∑ x : F2, ‖w x‖ * ‖(weilV ψ *ᵥ z) x‖ :=
              sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => ‖w x‖) (fun x => ‖(weilV ψ *ᵥ z) x‖)
    rw [hw, one_mul] at hcs
    exact (pow_le_pow_left₀ hnz_pos.le hle1 2).trans hcs
  let u : Fin 13 → ℂ := fun k => ((1 / Real.sqrt nz : ℝ) : ℂ) * z k
  have hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1 := by
    have hpt (k : Fin 13) : ‖u k‖ ^ 2 = (1 / nz) * ‖z k‖ ^ 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, div_pow, one_pow, Real.sq_sqrt hnz_pos.le]
    simp_rw [hpt, ← mul_sum]
    change (1 / nz) * nz = 1; field_simp [hnz]
  have hVz_eq : ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 = nz * (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re := by
    have h1 : ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 = (star z ⬝ᵥ (weilGram ψ *ᵥ z)).re := by
      have hC : (star z ⬝ᵥ (weilGram ψ *ᵥ z) : ℂ) = star (weilV ψ *ᵥ z) ⬝ᵥ (weilV ψ *ᵥ z) := by
        unfold weilGram
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hC]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re = (1 / nz) * (star z ⬝ᵥ (weilGram ψ *ᵥ z)).re := by
      have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) =
          ((1 / nz : ℝ) : ℂ) * (star z ⬝ᵥ (weilGram ψ *ᵥ z)) := by
        have hsc : u = ((1 / Real.sqrt nz : ℝ) : ℂ) • z := rfl
        have hstar_u : star u = ((1 / Real.sqrt nz : ℝ) : ℂ) • star z := by funext k; simp [u]
        rw [hstar_u, hsc, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
        have hsq : (1 / Real.sqrt nz) * (1 / Real.sqrt nz) = 1 / nz := by
          rw [← sq, div_pow, one_pow, Real.sq_sqrt hnz_pos.le]
        rw [hsq]
      rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, h2]; field_simp [hnz]
  have hray := (weilGram_rayleigh_bounds_of_lt_49_625 ψ hn hbad u hu).2
  rw [hVz_eq] at hcs_norm
  nlinarith only [hcs_norm, hray, hnz_pos]

open Classical in
private lemma ipr_ge_inv_18_of_supp_le_18 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hsupp : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 18) :
    (1 / 18 : ℝ) ≤ ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hsum1 : ∑ x ∈ S, ‖ψ x‖ ^ 2 = 1 := by
    rw [← hn]
    refine Finset.sum_subset (subset_univ _) fun x _ hx => ?_
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hx
    simp [hx]
  have hsum2 : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 = ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2 := by
    refine Finset.sum_subset (subset_univ _) fun x _ hx => ?_
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hx
    simp [hx]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => ‖ψ x‖ ^ 2)
  rw [hsum1, hsum2, one_pow] at hcs
  have hcard : (S.card : ℝ) ≤ 18 := by exact_mod_cast hsupp
  have hnn : 0 ≤ ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [hcs, hcard, hnn]

/-- 5-way discrete Gross Wigner spectral obstruction (mana/negativity floor, two-sided cubic
moment tails, sharp negative-trough floor, and sharp positive-peak cap). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let w := fun u v : F2 =>
      (∑ x : F2, star (ψ (u - x)) * ω ^ (dot v (2 • x - u)).val * ψ x).re
    let M₃ := (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, w u v ^ 3
    let N_w := ∑ u : F2, ∑ v : F2, max (-w u v) 0
    (N_w ≤ 225 / 7 ∨
      M₃ ≤ -19 / 125 ∨
      29 / 125 ≤ M₃ ∨
      (∀ u v : F2, -((Real.sqrt 105 - 5) / 50) ≤ w u v) ∨
      (∀ u v : F2, w u v ≤ (Real.sqrt 145 - 5) / 50)) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Narrowed support-sparse `16 ≤ |supp ψ| ≤ 18` core equipped with inline `13 × 13` even-Weil
Gram autocorrelation bounds, dual probability self-convolution cap, support IPR floor `≥ 1/18`,
and all five strict discrete Wigner peak/trough/mana/cubic constraints. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let c := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let M := fun a b : ZMod 5 => ∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
      ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
        ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2
    let w := fun u v : F2 =>
      (∑ x : F2, star (ψ (u - x)) * ω ^ (dot v (2 • x - u)).val * ψ x).re
    let M₃ := (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, w u v ^ 3
    let N_w := ∑ u : F2, ∑ v : F2, max (-w u v) 0
    16 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 18 →
    (1 / 18 : ℝ) ≤ c → c < (37 / 325 : ℝ) →
    c ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), C u ^ 2 < (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → (1 / 50 : ℝ) < C u ∧ C u < (37 / 650 : ℝ)) →
    (∀ s : F2, (∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2) < (37 / 325 : ℝ)) →
    (∀ a b : ZMod 5, M a b < (37 / 325 : ℝ)) →
    (25 * c - 1) ^ 2 + ∑ a : ZMod 5, ∑ b : ZMod 5, (25 * M a b - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) < γ → γ < (13 / 25 : ℝ) →
    225 / 7 < N_w → -19 / 125 < M₃ → M₃ < 29 / 125 →
    (∃ u v : F2, w u v < -((Real.sqrt 105 - 5) / 50)) →
    (∃ u v : F2, (Real.sqrt 145 - 5) / 50 < w u v) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1.H1 := by
  intro h1 h2 ψ hn hs16 hs18 hc_hi hQ _ hMub hVar hγ_lo hγ_hi _ _
  by_cases hgood : (49 / 625 : ℝ) ≤ purity ψ
  · exact hgood
  have hbad : purity ψ < 49 / 625 := lt_of_not_ge hgood
  let w := fun u v : F2 =>
    (∑ x : F2, star (ψ (u - x)) * ω ^ (dot v (2 • x - u)).val * ψ x).re
  let M₃ := (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, w u v ^ 3
  let N_w := ∑ u : F2, ∑ v : F2, max (-w u v) 0
  by_cases hw_obs :
      N_w ≤ 225 / 7 ∨
      M₃ ≤ -19 / 125 ∨
      29 / 125 ≤ M₃ ∨
      (∀ u v : F2, -((Real.sqrt 105 - 5) / 50) ≤ w u v) ∨
      (∀ u v : F2, w u v ≤ (Real.sqrt 145 - 5) / 50)
  · exact h1 ψ hn hw_obs
  push Not at hw_obs
  obtain ⟨hNw, hMlo, hMhi, htr, hpk⟩ := hw_obs
  have hc_lo : (1 / 18 : ℝ) ≤ ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2 :=
    ipr_ge_inv_18_of_supp_le_18 ψ hn hs18
  have hac : ∀ u : F2, u ≠ 0 →
      (1 / 50 : ℝ) < ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ∧
      (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) < (37 / 650 : ℝ) :=
    fun u hu => autocorr_bounds_of_lt_49_625 ψ hn hbad u hu
  have hsc : ∀ s : F2, (∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2) < (37 / 325 : ℝ) :=
    fun s => selfConv_lt_37_325_of_lt_49_625 ψ hn hbad s
  exact h2 ψ hn hs16 hs18 hc_lo hc_hi hQ hac hsc hMub hVar hγ_lo hγ_hi
    hNw hMlo hMhi htr hpk

end
end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1
