import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1
import Mathlib

/-!
# Tightened `c`-window, exact Parseval purity bridge, Wigner-moment and diagonal-bipartite reduction of `R2.H2.R1.H3.R1.H3`
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).
Source: Knipfer et al., arXiv:2607.07197, Eq. (59). Parent reduction: `R2.H2.R1.H3.R1` (#403612).

Proves inline:
1. The exact tightened diagonal-weight window `113 / 1625 < c < 137 / 1625` directly from
   `25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625` (sharpening `1 / 25 < c < 37 / 325` by 3×).
2. The exact two-ququint Parseval bridge `49 / 625 ≤ purity ψ → D - V ≤ E` (establishing that the
   energy inequality `D - V ≤ E` in `R2.H2.R1.H3.R1.H3` is equivalent to the global stabilizer-purity
   bound `49 / 625 ≤ (1 / 25) * ∑ u, ∑ v, ‖⟨ψ | W_{u,v} | ψ⟩‖⁴`).

Splits the remaining sub-5.01% core `R2.H2.R1.H3.R1.H3` into three clean subgoals:
- `H1`: Sharp Wigner-moment obstruction (mana `wignerNeg ≤ 225 / 7`, cubic moment
  `wignerM3 ≤ -19 / 125 ∨ 29 / 125 ≤ wignerM3`, or sharp uniform Wigner floor
  `∀ r₀ r₁, -(√105 - 5) / 50 ≤ w(r₀, r₁)`).
- `H2`: Diagonal symplectic bipartition cutoff (`γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃` for
  `γ₃ = ∑ s, ∑ s', ‖∑ d, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2`).
- `H3`: The strictly narrowed open analytic core inside all of the above windows simultaneously
  (keeping the parent parity floor `1 - 2√(24/25) < w(r₀, r₁)` alongside the new upper-negative
  floor witness `∃ r₀ r₁, w(r₀, r₁) < -(√105 - 5) / 50`).
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1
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
    (∑ x : ZMod 5, χ (a * x)) = if a = 0 then 5 else 0 := by
  split_ifs with h
  · subst h; simp [chi_zero, ZMod.card]
  · have hshift : χ a * ∑ x : ZMod 5, χ (a * x) = ∑ x : ZMod 5, χ (a * x) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod 5)) _ _ fun x => ?_
      simp only [Equiv.coe_addLeft, ← chi_add]; congr 1; ring
    have hmul0 : (χ a - 1) * ∑ x : ZMod 5, χ (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (chi_ne_one h))

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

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
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => (mul_sum _ _ _).symm
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; simp; norm_num
  · rw [if_neg hz]
    by_cases h0 : z 0 = 0
    · have h1 : z 1 ≠ 0 := by
        intro h1; apply hz; funext i; fin_cases i <;> simpa using ‹_›
      simp [h0, h1]
    · simp [h0]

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

private lemma row_sum_sq (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) =
      25 * ∑ w : F2, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  let h : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
  let g : F2 → ℂ := fun w => ∑ x : F2, h (x + w) * star (h x)
  have hr (v : F2) :
      ((‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : F2, g w * χ (dot v w) := by
    have h1 : (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) =
        ∑ x : F2, h x * χ (dot v x) :=
      sum_congr rfl fun x _ => by dsimp only [h, χ]; ring
    rw [h1, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [← Complex.star_def, star_sum, sum_mul]
    calc
      (∑ y : F2, h y * χ (dot v y) * ∑ x : F2, star (h x * χ (dot v x)))
          = ∑ x : F2, ∑ y : F2, h y * star (h x) * χ (dot v (y - x)) := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
      _ = ∑ x : F2, ∑ w : F2, h (x + w) * star (h x) * χ (dot v w) := by
            refine sum_congr rfl fun x _ => ?_
            refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_).symm
            simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      _ = ∑ w : F2, g w * χ (dot v w) := by
            rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            dsimp only [g]; rw [sum_mul]
  have hnorm (v : F2) :
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 =
        ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2 := by
    rw [← hr v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hnorm, parseval2D g]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  congr 2
  refine sum_congr rfl fun x _ => ?_
  dsimp only [h]; rw [star_mul, star_star]; ring

private lemma sum_C_all (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
  rw [sum_comm]
  have h1 : (∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) =
      (∑ x : F2, ‖ψ x‖ ^ 2) * (∑ y : F2, ‖ψ y‖ ^ 2) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, mul_comm]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  rw [h1, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn, one_mul]

/-- Exact Parseval identity linking `purity ψ` to `(D, V, E)` on `R2.H2.R1.H3.R1.H3`. -/
private lemma purity_sub_49_625_eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    (1 / 25 : ℝ) * (∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) - 49 / 625 =
      E + V - D := by
  intro S C c V D E
  simp_rw [row_sum_sq]
  have hfac : (1 / 25 : ℝ) * (∑ u : F2, 25 * ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
      ∑ u : F2, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    rw [← mul_sum]; ring
  rw [hfac]
  have hnorm_C (u : F2) :
      ‖∑ x : F2, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))‖ ^ 2 = C u ^ 2 := by
    have hpt (x : F2) : star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x)) =
        ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [add_zero]
      have ha : star (ψ (x + u)) * ψ (x + u) = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hb : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul]; linear_combination (ψ x * star (ψ x)) * ha + ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * hb
    simp_rw [hpt, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hnorm_Cw (w : F2) :
      ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 = C w ^ 2 := by
    have hpt (x : F2) : star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x)) =
        ((‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [add_zero, add_zero]
      have ha : star (ψ (x + w)) * ψ (x + w) = ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hb : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul]; linear_combination (ψ x * star (ψ x)) * ha + ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) * hb
    simp_rw [hpt, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hsplit : (∑ u : F2, ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
      c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
    have hu0 : (∑ w : F2, ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2) =
        c ^ 2 + ∑ w ∈ S, C w ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
      simp_rw [hnorm_Cw]; rfl
    have hus : (∑ u ∈ S, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
        (∑ u ∈ S, C u ^ 2) + E := by
      have hrow (u : F2) : (∑ w : F2,
          ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
          C u ^ 2 + ∑ w ∈ S,
            ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
        rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hnorm_C u]
      simp_rw [hrow, sum_add_distrib]; rfl
    rw [hu0, hus]; ring
  have hsumS : ∑ u ∈ S, C u = 1 - c := by
    have h := sum_C_all ψ hn
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))] at h
    change c + ∑ u ∈ S, C u = 1 at h
    linarith only [h]
  have hcardS : (S.card : ℝ) = 24 := by
    have : S.card = 24 := by simp [S, F2, ZMod.card]
    exact_mod_cast this
  have hV_id : 2 * (∑ u ∈ S, C u ^ 2) = V + (1 - c) ^ 2 / 12 := by
    have hexp : ∑ u ∈ S, (C u - (1 - c) / 24) ^ 2 =
        (∑ u ∈ S, C u ^ 2) - 2 * ((1 - c) / 24) * (∑ u ∈ S, C u) + S.card * ((1 - c) / 24) ^ 2 := by
      calc
        ∑ u ∈ S, (C u - (1 - c) / 24) ^ 2
            = ∑ u ∈ S, (C u ^ 2 - 2 * ((1 - c) / 24) * C u + ((1 - c) / 24) ^ 2) :=
              sum_congr rfl fun u _ => by ring
        _ = (∑ u ∈ S, C u ^ 2) - ∑ u ∈ S, 2 * ((1 - c) / 24) * C u +
              ∑ _u ∈ S, ((1 - c) / 24) ^ 2 := by rw [sum_add_distrib, sum_sub_distrib]
        _ = _ := by rw [← mul_sum, sum_const, nsmul_eq_mul]
    rw [hsumS, hcardS] at hexp
    dsimp only [V]
    linarith only [hexp]
  rw [hsplit, hV_id]
  dsimp only [D]
  ring

/-- Tightened diagonal-weight window `113/1625 < c < 137/1625` from `25/24 * (c - 1/13)^2 + V/2 < 6/105625`. -/
private lemma tight_c_window (c V : ℝ) (hV : 0 ≤ V)
    (hwin : 25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625) :
    113 / 1625 < c ∧ c < 137 / 1625 := by
  have hsq : (c - 1 / 13) ^ 2 < (12 / 1625 : ℝ) ^ 2 := by
    have : (12 / 1625 : ℝ) ^ 2 = 144 / 2640625 := by norm_num
    linarith only [hwin, hV, this]
  have habs : |c - 1 / 13| < 12 / 1625 := by
    nlinarith [sq_abs (c - 1 / 13), abs_nonneg (c - 1 / 13), hsq]
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  constructor <;> linarith only [hlo, hhi]

/-- Sharp Wigner-moment obstruction: Wigner mana `wignerNeg ≤ 225/7`, cubic moment
`M₃ ∉ (-19/125, 29/125)`, or sharp uniform Wigner floor `∀ r₀ r₁, -(√105 - 5)/50 ≤ w r₀ r₁`. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let w := fun r₀ r₁ : F2 =>
      (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re
    let M₃ := (1 / 25 : ℝ) * ∑ r₀ : F2, ∑ r₁ : F2, w r₀ r₁ ^ 3
    let N_w := ∑ r₀ : F2, ∑ r₁ : F2, max (-w r₀ r₁) 0
    (N_w ≤ 225 / 7 ∨ M₃ ≤ -19 / 125 ∨ 29 / 125 ≤ M₃ ∨
      (∀ r₀ r₁ : F2, -(Real.sqrt 105 - 5) / 50 ≤ w r₀ r₁)) →
    49 / 625 ≤ (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2

/-- Diagonal symplectic bipartition cutoff: `γ₃ ≤ 1/4 ∨ 13/25 ≤ γ₃` forces `49/625 ≤ purity ψ`. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    (γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃) →
    49 / 625 ≤ (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2

/-- Narrowed open core inside `R2.H2.R1.H3.R1.H3` with tightened `c ∈ (113/1625, 137/1625)`,
Wigner mana `> 225/7`, cubic moment `M₃ ∈ (-19/125, 29/125)`, two-sided Wigner minimum window
`1 - 2√(24/25) < min w < -(√105 - 5)/50`, and both standard and diagonal bipartite purities in `(1/4, 13/25)`. -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let W := fun u v : F2 =>
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2
    let A := ∑ v ∈ S, W 0 v
    let sym := fun Q : F2 → F2 => Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    let diag := ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2,
      ‖star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ ![a', b]) * ψ ![a, b]‖ ^ 2
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    let w := fun r₀ r₁ : F2 =>
      (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re
    let M₃ := (1 / 25 : ℝ) * ∑ r₀ : F2, ∑ r₁ : F2, w r₀ r₁ ^ 3
    let N_w := ∑ r₀ : F2, ∑ r₁ : F2, max (-w r₀ r₁) 0
    25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625 →
    113 / 1625 < c →
    c < 137 / 1625 →
    (∀ Q, sym Q → A ≤ ∑ v ∈ S, W v (Q v)) →
    (∀ Q R, sym Q → sym R → A ≤ ∑ v ∈ S, W (Q v) (R (Q v) - v)) →
    E < (501 / 10000 : ℝ) * diag →
    (c ≤ 1 / 13 → E < (123 / 2500 : ℝ) * diag) →
    1 / 4 < γ →
    γ < 13 / 25 →
    1 / 4 < γ₃ →
    γ₃ < 13 / 25 →
    225 / 7 < N_w →
    -19 / 125 < M₃ →
    M₃ < 29 / 125 →
    (∀ r₀ r₁ : F2, 1 - 2 * Real.sqrt (24 / 25) < w r₀ r₁) →
    (∃ r₀ r₁ : F2, w r₀ r₁ < -(Real.sqrt 105 - 5) / 50) →
    49 / 625 ≤ (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H3 := by
  intro hwig hdiag hcore ψ hn S W A sym C c V D E diag γ hwin h1 h2 h501 h492 hγlo hγhi hw0
  have hbridge : (1 / 25 : ℝ) * (∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) - 49 / 625 =
      E + V - D := purity_sub_49_625_eq ψ hn
  suffices hpur : 49 / 625 ≤ (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 by
    linarith only [hbridge, hpur]
  have hV0 : 0 ≤ V := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hclo, hchi⟩ := tight_c_window c V hV0 hwin
  let w := fun r₀ r₁ : F2 =>
    (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re
  let M₃ := (1 / 25 : ℝ) * ∑ r₀ : F2, ∑ r₁ : F2, w r₀ r₁ ^ 3
  let N_w := ∑ r₀ : F2, ∑ r₁ : F2, max (-w r₀ r₁) 0
  let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
    ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
  by_cases hw : N_w ≤ 225 / 7 ∨ M₃ ≤ -19 / 125 ∨ 29 / 125 ≤ M₃ ∨
      (∀ r₀ r₁ : F2, -(Real.sqrt 105 - 5) / 50 ≤ w r₀ r₁)
  · exact hwig ψ hn hw
  push Not at hw
  rcases hw with ⟨hN, hMlo, hMhi, hneg⟩
  by_cases hg3 : γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃
  · exact hdiag ψ hn hg3
  push Not at hg3
  exact hcore ψ hn hwin hclo hchi h1 h2 h501 h492 hγlo hγhi hg3.1 hg3.2 hN hMlo hMhi hw0 hneg

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1
