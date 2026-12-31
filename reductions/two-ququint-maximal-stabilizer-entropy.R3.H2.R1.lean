import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3
import Mathlib

/-!
# Three-direction Parseval energy and dual bipartite entanglement reduction of R3.H2
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).
Source: Knipfer et al., arXiv:2607.07197 (59), reducing R3.H2 (#400576).

On the twelve nonzero shifts `A = {u ≠ 0 : u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1}` (300 Weyl labels)
of `R3.H2`, two-dimensional Parseval on the frequency variable `v` yields the exact identity
  `∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2 = 25 * V_A + 25 * E_A`,
where `V_A = ∑ u ∈ A, (C u - 1/25)^2` is the 3-direction autocorrelation variance and `E_A ≥ 0`
is the 3-direction fourth-order phase-coherence energy.

Inline consequences proved without extra hypotheses:
1. The axis hypothesis `∑_{v ≠ 0} (r ψ 0 v - 1/26)^2 < 6/4225` automatically traps the
   fourth-moment collision probability `c = ∑ ‖ψ x‖^4` inside `(113/1625, 137/1625)`.
2. Either `12/15625 ≤ V_A` or `12/15625 ≤ E_A` closes `R3.H2` immediately.

The remaining domain splits into three subgoals:
- `H1`: standard bipartite purity cutoff `γ ≤ 29/100 ∨ 49/100 ≤ γ` (using the two axis lines
  `u 0 = 0` and `u 1 = 0`, sharper than the full-table `[1/4, 13/25]` window);
- `H2`: diagonal bipartite purity cutoff `γ₃ ≤ 1/4 ∨ 13/25 ≤ γ₃` (using the third line
  `u 0 = u 1` and the diagonal bipartition `(s+d, s-d)`);
- `H3`: the doubly-constrained 3-direction open core `113/1625 < c < 137/1625`,
  `29/100 < γ < 49/100`, `1/4 < γ₃ < 13/25`, `V_A < 12/15625`, `E_A < 12/15625`.
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1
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

def H1 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ →
    (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
    (γ ≤ 29 / 100 ∨ 49 / 100 ≤ γ) →
    12 / 625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1 / 25) ^ 2

def H2 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ →
    (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    (γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃) →
    12 / 625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1 / 25) ^ 2

def H3 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ →
    (∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2) < 6 / 4225 →
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V_A := ∑ u ∈ A, (C u - 1 / 25) ^ 2
    let E_A := ∑ u ∈ A, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
    let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
    113 / 1625 < c → c < 137 / 1625 →
    29 / 100 < γ → γ < 49 / 100 →
    1 / 4 < γ₃ → γ₃ < 13 / 25 →
    V_A < 12 / 15625 → E_A < 12 / 15625 →
    12 / 15625 ≤ V_A + E_A

theorem main : H1 → H2 → H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R3.H2 := by
  intro h1 h2 h3 ψ hn hax
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  let c := C 0
  let V_A := ∑ u ∈ A, (C u - 1 / 25) ^ 2
  let E_A := ∑ u ∈ A, ∑ w ∈ S,
    ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
  let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2
  let γ₃ := ∑ s : ZMod 5, ∑ s' : ZMod 5,
    ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2
  by_cases hγ : γ ≤ 29 / 100 ∨ 49 / 100 ≤ γ
  · exact h1 ψ hn hax hγ
  by_cases hγ₃ : γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃
  · exact h2 ψ hn hax hγ₃
  push Not at hγ hγ₃
  -- Exact 3-direction Parseval decomposition
  have hA_eq : (∑ u ∈ A, ∑ v : F2, (r ψ u v - 1 / 25) ^ 2) = 25 * V_A + 25 * E_A := by
    have hpt (u : F2) : (∑ v : F2, (r ψ u v - 1 / 25) ^ 2) =
        25 * (C u - 1 / 25) ^ 2 +
        25 * ∑ w ∈ S, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 :=
      row_dev_eq ψ u
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    rfl
  have hV_nn : 0 ≤ V_A := sum_nonneg fun _ _ => sq_nonneg _
  have hE_nn : 0 ≤ E_A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases hV : 12 / 15625 ≤ V_A
  · rw [hA_eq]; linarith
  by_cases hE : 12 / 15625 ≤ E_A
  · rw [hA_eq]; linarith
  push Not at hV hE
  -- Automatic c-window from hax < 6 / 4225
  have hr00 : r ψ 0 0 = 1 := by
    have hx (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, pow_zero, mul_one,
        add_zero]
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    dsimp only [r]
    simp_rw [hx]
    rw [← Complex.ofReal_sum, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn]
    simp
  have hsum0 : ∑ v ∈ S, r ψ 0 v = 25 * c - 1 := by
    have hall := row_sum ψ 0
    have hc_eq : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = c := rfl
    rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hc_eq] at hall
    have hr00' : ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 2 = 1 := hr00
    rw [hr00'] at hall
    change ∑ v ∈ S, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 2 = 25 * c - 1
    linarith
  have hScard : (S.card : ℝ) = 24 := by
    have : S.card = 24 := by simp [S, F2, ZMod.card]
    exact_mod_cast this
  have hsum_dev : ∑ v ∈ S, (r ψ 0 v - 1 / 26) = 25 * c - 25 / 13 := by
    rw [sum_sub_distrib, hsum0, sum_const, nsmul_eq_mul, hScard]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => r ψ 0 v - 1 / 26)
  rw [hScard, hsum_dev] at hcs
  have hc_sq : (25 * c - 25 / 13) ^ 2 < (12 / 65 : ℝ) ^ 2 := by
    have hax' : ∑ v ∈ S, (r ψ 0 v - 1 / 26) ^ 2 < 6 / 4225 := hax
    nlinarith
  have hc_lo : 113 / 1625 < c := by nlinarith
  have hc_hi : c < 137 / 1625 := by nlinarith
  have hcore := h3 ψ hn hax hc_lo hc_hi hγ.1 hγ.2 hγ₃.1 hγ₃.2 hV hE
  rw [hA_eq]
  linarith

end OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1
