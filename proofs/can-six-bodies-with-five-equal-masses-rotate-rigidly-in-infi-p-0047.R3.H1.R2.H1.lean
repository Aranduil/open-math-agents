import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R2
import Mathlib

/-!
# Proof of can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R3.H1.R2.H1

Every equiradial planar 6-body central configuration with the sixth body at the
origin and five unit masses on a circle must place those five masses at the
vertices of a regular pentagon. Sorting the five circle angles yields five
positive consecutive arcs whose tangential equilibrium equations involve the
strictly decreasing function `g α = cos (α / 2) / sin (α / 2) ^ 2` on `(0, 2π)`.
Comparing the equations around the smallest arc forces all five arcs to equal
`2π / 5`, so every such configuration is obtained from one of the `5!` labelled
unit regular pentagons by a scaled rotation.
-/

namespace OMA.P_can_six_bodies_R3_H1_R2_H1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

private noncomputable def g (α : ℝ) : ℝ :=
  Real.cos (α / 2) / (Real.sin (α / 2)) ^ 2

private lemma g_two_pi_sub (α : ℝ) : g (2 * Real.pi - α) = -g α := by
  unfold g
  rw [show (2 * Real.pi - α) / 2 = Real.pi - α / 2 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma g_strictAnti {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 2 * Real.pi) :
    g β < g α := by
  unfold g
  let x := α / 2
  let y := β / 2
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hyπ : y < Real.pi := by dsimp [y]; linarith
  have hxy : x < y := by dsimp [x, y]; linarith
  have hxπ : x < Real.pi := lt_trans hxy hyπ
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hcos : Real.cos y < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx0.le, hxπ.le⟩ ⟨hy0.le, hyπ.le⟩ hxy
  by_cases hy : y ≤ Real.pi / 2
  · have hcy : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hy⟩
    have hsin : Real.sin x < Real.sin y :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hy⟩ hxy
    have hsq : Real.sin x ^ 2 < Real.sin y ^ 2 := by nlinarith
    have h1 : Real.cos y / Real.sin y ^ 2 ≤ Real.cos y / Real.sin x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : Real.cos y / Real.sin x ^ 2 < Real.cos x / Real.sin x ^ 2 :=
      div_lt_div_of_pos_right hcos (by positivity)
    exact lt_of_le_of_lt h1 h2
  · by_cases hx : Real.pi / 2 ≤ x
    · have hcx : Real.cos x ≤ 0 := by
        rw [← neg_neg (Real.cos x), ← Real.cos_pi_sub]
        have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - x) ⟨by linarith, by linarith⟩
        linarith
      have hcy : Real.cos y < 0 := lt_of_lt_of_le hcos hcx
      have hsin : Real.sin y < Real.sin x := by
        rw [← Real.sin_pi_sub y, ← Real.sin_pi_sub x]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)
      have hsq : Real.sin y ^ 2 < Real.sin x ^ 2 := by nlinarith
      have h1 : Real.cos y / Real.sin y ^ 2 < Real.cos y / Real.sin x ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : Real.cos y / Real.sin x ^ 2 < Real.cos x / Real.sin x ^ 2 :=
        div_lt_div_of_pos_right hcos (by positivity)
      exact lt_trans h1 h2
    · push Not at hy hx
      have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx⟩
      have hcy : Real.cos y < 0 := by
        rw [← neg_neg (Real.cos y), ← Real.cos_pi_sub]
        have := Real.cos_pos_of_mem_Ioo (x := Real.pi - y) ⟨by linarith, by linarith⟩
        linarith
      have hneg : Real.cos y / Real.sin y ^ 2 < 0 := div_neg_of_neg_of_pos hcy (by positivity)
      have hpos : 0 < Real.cos x / Real.sin x ^ 2 := div_pos hcx (by positivity)
      exact lt_trans hneg hpos

private lemma g_anti {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 2 * Real.pi) :
    g β ≤ g α := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (g_strictAnti hα hlt hβ).le

private lemma le_of_g_le {α β : ℝ} (hα2 : α < 2 * Real.pi)
    (hβ : 0 < β) (hg : g β ≤ g α) : α ≤ β := by
  by_contra h
  push Not at h
  exact (g_strictAnti hβ h hα2).not_ge hg

private lemma arcs_equal_of_min {a0 a1 a2 a3 a4 : ℝ}
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4)
    (hsum : a0 + a1 + a2 + a3 + a4 = 2 * Real.pi)
    (m1 : a0 ≤ a1) (m2 : a0 ≤ a2) (m3 : a0 ≤ a3) (m4 : a0 ≤ a4)
    (e0 : g a0 + g (a0 + a1) = g a4 + g (a3 + a4))
    (e1 : g a1 + g (a1 + a2) = g a0 + g (a4 + a0))
    (e2 : g a2 + g (a2 + a3) = g a1 + g (a0 + a1)) :
    a0 = a1 ∧ a0 = a2 ∧ a0 = a3 ∧ a0 = a4 := by
  have hg4 : g a4 ≤ g a0 := g_anti h0 m4 (by linarith)
  have hle1 : a3 + a4 ≤ a0 + a1 :=
    le_of_g_le (by linarith) (by linarith) (by linarith)
  have hg1 : g a1 ≤ g a0 := g_anti h0 m1 (by linarith)
  have hle2 : a1 + a2 ≤ a4 + a0 :=
    le_of_g_le (by linarith) (by linarith) (by linarith)
  have ha2 : a2 = a0 := by linarith
  have ha3 : a3 = a0 := by linarith
  have ha4 : a4 = a1 := by linarith
  rw [ha2, ha3] at e2
  have ha1 : a0 = a1 := by
    rcases m1.eq_or_lt with h | hlt
    · exact h
    · exfalso
      have c1 : g a1 < g a0 := g_strictAnti h0 hlt (by linarith)
      have c2 : g (a0 + a1) < g (a0 + a0) :=
        g_strictAnti (by linarith) (by linarith) (by linarith)
      linarith
  exact ⟨ha1, ha2.symm, ha3.symm, ha1.trans ha4.symm⟩

private lemma arcs_equal {a0 a1 a2 a3 a4 : ℝ}
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4)
    (hsum : a0 + a1 + a2 + a3 + a4 = 2 * Real.pi)
    (e0 : g a0 + g (a0 + a1) = g a4 + g (a3 + a4))
    (e1 : g a1 + g (a1 + a2) = g a0 + g (a4 + a0))
    (e2 : g a2 + g (a2 + a3) = g a1 + g (a0 + a1))
    (e3 : g a3 + g (a3 + a4) = g a2 + g (a1 + a2))
    (e4 : g a4 + g (a4 + a0) = g a3 + g (a2 + a3)) :
    a0 = 2 * Real.pi / 5 ∧ a1 = 2 * Real.pi / 5 ∧ a2 = 2 * Real.pi / 5 ∧
    a3 = 2 * Real.pi / 5 ∧ a4 = 2 * Real.pi / 5 := by
  have hall : a0 = a1 ∧ a0 = a2 ∧ a0 = a3 ∧ a0 = a4 := by
    have hmin : (a0 ≤ a1 ∧ a0 ≤ a2 ∧ a0 ≤ a3 ∧ a0 ≤ a4) ∨
        (a1 ≤ a2 ∧ a1 ≤ a3 ∧ a1 ≤ a4 ∧ a1 ≤ a0) ∨
        (a2 ≤ a3 ∧ a2 ≤ a4 ∧ a2 ≤ a0 ∧ a2 ≤ a1) ∨
        (a3 ≤ a4 ∧ a3 ≤ a0 ∧ a3 ≤ a1 ∧ a3 ≤ a2) ∨
        (a4 ≤ a0 ∧ a4 ≤ a1 ∧ a4 ≤ a2 ∧ a4 ≤ a3) := by
      let f : Fin 5 → ℝ := ![a0, a1, a2, a3, a4]
      obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      fin_cases k
      · exact Or.inl ⟨hk 1 (Finset.mem_univ _), hk 2 (Finset.mem_univ _),
          hk 3 (Finset.mem_univ _), hk 4 (Finset.mem_univ _)⟩
      · exact Or.inr (Or.inl ⟨hk 2 (Finset.mem_univ _), hk 3 (Finset.mem_univ _),
          hk 4 (Finset.mem_univ _), hk 0 (Finset.mem_univ _)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hk 3 (Finset.mem_univ _), hk 4 (Finset.mem_univ _),
          hk 0 (Finset.mem_univ _), hk 1 (Finset.mem_univ _)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk 4 (Finset.mem_univ _), hk 0 (Finset.mem_univ _),
          hk 1 (Finset.mem_univ _), hk 2 (Finset.mem_univ _)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk 0 (Finset.mem_univ _), hk 1 (Finset.mem_univ _),
          hk 2 (Finset.mem_univ _), hk 3 (Finset.mem_univ _)⟩)))
    rcases hmin with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩ |
        ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩
    · exact arcs_equal_of_min h0 h1 h2 h3 h4 hsum m1 m2 m3 m4 e0 e1 e2
    · obtain ⟨c1, c2, c3, c4⟩ := arcs_equal_of_min h1 h2 h3 h4 h0 (by linarith) m1 m2 m3 m4 e1 e2 e3
      exact ⟨c4.symm, c4.symm.trans c1, c4.symm.trans c2, c4.symm.trans c3⟩
    · obtain ⟨c1, c2, c3, c4⟩ := arcs_equal_of_min h2 h3 h4 h0 h1 (by linarith) m1 m2 m3 m4 e2 e3 e4
      exact ⟨c3.symm.trans c4, c3.symm, c3.symm.trans c1, c3.symm.trans c2⟩
    · obtain ⟨c1, c2, c3, c4⟩ := arcs_equal_of_min h3 h4 h0 h1 h2 (by linarith) m1 m2 m3 m4 e3 e4 e0
      exact ⟨c2.symm.trans c3, c2.symm.trans c4, c2.symm, c2.symm.trans c1⟩
    · obtain ⟨c1, c2, c3, c4⟩ := arcs_equal_of_min h4 h0 h1 h2 h3 (by linarith) m1 m2 m3 m4 e4 e0 e1
      exact ⟨c1.symm.trans c2, c1.symm.trans c3, c1.symm.trans c4, c1.symm⟩
  obtain ⟨c1, c2, c3, c4⟩ := hall
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma vec2_eq_polar (v : Vec2) (R : ℝ) (hR : 0 < R) (hn : ‖v‖ = R) :
    ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧
      v 0 = R * Real.cos θ ∧ v 1 = R * Real.sin θ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = R := by
    have hsq : ‖z‖ ^ 2 = R ^ 2 := by
      rw [← hn, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
  · have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, hz_norm] at h
    exact h.symm
  · have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, hz_norm] at h
    exact h.symm

private lemma tangent_term {R θ η α : ℝ} (hR : 0 < R) (hα0 : 0 < α) (hα2 : α < 2 * Real.pi)
    (hdiff : η - θ = α ∨ η - θ = α - 2 * Real.pi)
    {p qv : Vec2} (hp0 : p 0 = R * Real.cos θ) (hp1 : p 1 = R * Real.sin θ)
    (hq0 : qv 0 = R * Real.cos η) (hq1 : qv 1 = R * Real.sin η) :
    (1 / ‖qv - p‖ ^ 3) * inner ℝ (!₂[-Real.sin θ, Real.cos θ] : Vec2) (qv - p) =
      (1 / (4 * R ^ 2)) * g α := by
  have hcos : Real.cos (η - θ) = Real.cos α := by
    rcases hdiff with h | h <;> rw [h]
    exact Real.cos_sub_two_pi α
  have hsin : Real.sin (η - θ) = Real.sin α := by
    rcases hdiff with h | h <;> rw [h]
    exact Real.sin_sub_two_pi α
  have hs_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnorm : ‖qv - p‖ = 2 * R * Real.sin (α / 2) := by
    have hsq : ‖qv - p‖ ^ 2 = (2 * R * Real.sin (α / 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hq0, hq1, hp0, hp1]
      have h1 : Real.cos (η - θ) = Real.cos η * Real.cos θ + Real.sin η * Real.sin θ :=
        Real.cos_sub η θ
      have h2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
        have := Real.cos_two_mul' (α / 2)
        rw [show 2 * (α / 2) = α by ring] at this
        linarith [Real.sin_sq_add_cos_sq (α / 2)]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq η + R ^ 2 * Real.sin_sq_add_cos_sq θ +
        2 * R ^ 2 * h1 - 2 * R ^ 2 * hcos - 2 * R ^ 2 * h2
    have hpos : 0 ≤ 2 * R * Real.sin (α / 2) := by positivity
    nlinarith [norm_nonneg (qv - p)]
  have hinn : inner ℝ (!₂[-Real.sin θ, Real.cos θ] : Vec2) (qv - p) =
      2 * R * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hq0, hq1, hp0, hp1, RCLike.inner_apply, conj_trivial]
    have h1 : Real.sin (η - θ) = Real.sin η * Real.cos θ - Real.cos η * Real.sin θ :=
      Real.sin_sub η θ
    have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      have := Real.sin_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      exact this
    linear_combination -R * h1 + R * hsin + R * h2
  rw [hnorm, hinn, g]
  have hRne : R ≠ 0 := hR.ne'
  have hsne : Real.sin (α / 2) ≠ 0 := hs_pos.ne'
  field_simp
  ring

private noncomputable def pentagon (τ : Equiv.Perm (Fin 5)) : Fin 6 → Vec2 :=
  fun i =>
    if h : i.val < 5 then
      !₂[Real.cos ((τ ⟨i.val, h⟩).val * (2 * Real.pi / 5)),
         Real.sin ((τ ⟨i.val, h⟩).val * (2 * Real.pi / 5))]
    else 0

private noncomputable def rotScale (R θ : ℝ) (hR : R ≠ 0) : Vec2 ≃ₗ[ℝ] Vec2 where
  toFun v := !₂[R * (Real.cos θ * v 0 - Real.sin θ * v 1),
                R * (Real.sin θ * v 0 + Real.cos θ * v 1)]
  invFun v := !₂[(Real.cos θ * v 0 + Real.sin θ * v 1) / R,
                 (-Real.sin θ * v 0 + Real.cos θ * v 1) / R]
  map_add' u v := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' c v := by
    ext k
    fin_cases k <;> simp <;> ring
  left_inv v := by
    ext k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      (field_simp; ring_nf; rw [Real.sin_sq]; ring)
  right_inv v := by
    ext k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      (field_simp; ring_nf; rw [Real.sin_sq]; ring)

end OMA.P_can_six_bodies_R3_H1_R2_H1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open OMA.P_can_six_bodies_R3_H1_R2_H1

theorem OMA.solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R2.H1 := by
  intro μ _
  refine ⟨Set.range pentagon, Set.finite_range pentagon, ?_⟩
  intro q hq hq5 heq
  set R := ‖q 0‖
  have hnorm5 : ∀ i : Fin 5, ‖q i.castSucc‖ = R := fun i =>
    heq i.castSucc 0 (Fin.castSucc_ne_last i) (by decide)
  have hR : 0 < R := norm_pos_iff.mpr (fun h =>
    (by decide : (0 : Fin 6) ≠ 5) (hq.1 (h.trans hq5.symm)))
  have hpol : ∀ i : Fin 5, ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧
      q i.castSucc 0 = R * Real.cos θ ∧ q i.castSucc 1 = R * Real.sin θ :=
    fun i => vec2_eq_polar (q i.castSucc) R hR (hnorm5 i)
  choose φ hφ_lo hφ_hi hφ0 hφ1 using hpol
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hqeq : q i.castSucc = q j.castSucc := by
      ext k
      fin_cases k
      · simp [hφ0, hij]
      · simp [hφ1, hij]
    exact Fin.castSucc_injective 5 (hq.1 hqeq)
  let σ : Equiv.Perm (Fin 5) := Tuple.sort φ
  let ψ : Fin 5 → ℝ := fun k => φ (σ k)
  have hψ_strict : StrictMono ψ :=
    (Tuple.monotone_sort φ).strictMono_of_injective (hφ_inj.comp σ.injective)
  have hψ_lo : -Real.pi < ψ 0 := hφ_lo (σ 0)
  have hψ_hi : ψ 4 ≤ Real.pi := hφ_hi (σ 4)
  have hψ01 : ψ 0 < ψ 1 := hψ_strict (by decide)
  have hψ12 : ψ 1 < ψ 2 := hψ_strict (by decide)
  have hψ23 : ψ 2 < ψ 3 := hψ_strict (by decide)
  have hψ34 : ψ 3 < ψ 4 := hψ_strict (by decide)
  set a0 := ψ 1 - ψ 0
  set a1 := ψ 2 - ψ 1
  set a2 := ψ 3 - ψ 2
  set a3 := ψ 4 - ψ 3
  set a4 := ψ 0 + 2 * Real.pi - ψ 4
  have ha0 : 0 < a0 := by linarith
  have ha1 : 0 < a1 := by linarith
  have ha2 : 0 < a2 := by linarith
  have ha3 : 0 < a3 := by linarith
  have ha4 : 0 < a4 := by linarith
  have hsum : a0 + a1 + a2 + a3 + a4 = 2 * Real.pi := by ring
  obtain ⟨ω, _, hforce⟩ := hq.2.2.2
  have htang : ∀ k : Fin 5,
      ∑ l ∈ Finset.univ.erase k,
        (1 / ‖q (σ l).castSucc - q (σ k).castSucc‖ ^ 3) *
          inner ℝ (!₂[-Real.sin (ψ k), Real.cos (ψ k)] : Vec2)
            (q (σ l).castSucc - q (σ k).castSucc) = 0 := by
    intro k
    let v : Vec2 := !₂[-Real.sin (ψ k), Real.cos (ψ k)]
    have hvp : inner ℝ v (q (σ k).castSucc) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
        hφ0 (σ k), hφ1 (σ k), RCLike.inner_apply, conj_trivial]
      ring
    have hfull : ∑ j : Fin 6,
        (mass μ j / ‖q j - q (σ k).castSucc‖ ^ 3) • (q j - q (σ k).castSucc) =
        -(ω ^ 2) • q (σ k).castSucc := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ((σ k).castSucc)), hforce]
      simp
    have hinner := congrArg (fun w => inner ℝ v w) hfull
    rw [inner_sum, real_inner_smul_right, hvp, mul_zero] at hinner
    rw [Fin.sum_univ_castSucc] at hinner
    have h5 : inner ℝ v ((mass μ (Fin.last 5) / ‖q (Fin.last 5) - q (σ k).castSucc‖ ^ 3) •
        (q (Fin.last 5) - q (σ k).castSucc)) = 0 := by
      change inner ℝ v ((mass μ 5 / ‖q 5 - q (σ k).castSucc‖ ^ 3) •
        (q 5 - q (σ k).castSucc)) = 0
      rw [hq5, zero_sub, smul_neg, inner_neg_right, real_inner_smul_right, hvp, mul_zero, neg_zero]
    rw [h5, add_zero] at hinner
    rw [← Equiv.sum_comp σ (fun i : Fin 5 =>
      inner ℝ v ((mass μ i.castSucc / ‖q i.castSucc - q (σ k).castSucc‖ ^ 3) •
        (q i.castSucc - q (σ k).castSucc)))] at hinner
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hinner
    simp only [sub_self, smul_zero, inner_zero_right, add_zero] at hinner
    refine Eq.trans ?_ hinner
    apply Finset.sum_congr rfl
    intro l _
    rw [real_inner_smul_right]
    have hm : mass μ (σ l).castSucc = 1 := if_pos (σ l).isLt
    rw [hm]
  have hterm : ∀ (k l : Fin 5) (α : ℝ), 0 < α → α < 2 * Real.pi →
      (ψ l - ψ k = α ∨ ψ l - ψ k = α - 2 * Real.pi) →
      (1 / ‖q (σ l).castSucc - q (σ k).castSucc‖ ^ 3) *
        inner ℝ (!₂[-Real.sin (ψ k), Real.cos (ψ k)] : Vec2)
          (q (σ l).castSucc - q (σ k).castSucc) = (1 / (4 * R ^ 2)) * g α :=
    fun k l α h1 h2 hd => tangent_term hR h1 h2 hd (hφ0 (σ k)) (hφ1 (σ k)) (hφ0 (σ l)) (hφ1 (σ l))
  have hfactor : (1 : ℝ) / (4 * R ^ 2) ≠ 0 := by positivity
  have e0 : g a0 + g (a0 + a1) = g a4 + g (a3 + a4) := by
    have h := htang 0
    have hsum4 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
    rw [hsum4] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm 0 1 a0 ha0 (by linarith) (Or.inl rfl),
      hterm 0 2 (a0 + a1) (by linarith) (by linarith) (Or.inl (by ring)),
      hterm 0 3 (2 * Real.pi - (a3 + a4)) (by linarith) (by linarith) (Or.inl (by linarith)),
      hterm 0 4 (2 * Real.pi - a4) (by linarith) (by linarith) (Or.inl (by linarith)),
      g_two_pi_sub, g_two_pi_sub] at h
    have h0' : (1 / (4 * R ^ 2)) * (g a0 + g (a0 + a1) - g (a3 + a4) - g a4) = 0 := by linarith
    have h0'' := (mul_eq_zero.mp h0').resolve_left hfactor
    linarith
  have e1 : g a1 + g (a1 + a2) = g a0 + g (a4 + a0) := by
    have h := htang 1
    have hsum4 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
    rw [hsum4] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm 1 0 (2 * Real.pi - a0) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 1 2 a1 ha1 (by linarith) (Or.inl rfl),
      hterm 1 3 (a1 + a2) (by linarith) (by linarith) (Or.inl (by ring)),
      hterm 1 4 (2 * Real.pi - (a4 + a0)) (by linarith) (by linarith) (Or.inl (by linarith)),
      g_two_pi_sub, g_two_pi_sub] at h
    have h1' : (1 / (4 * R ^ 2)) * (g a1 + g (a1 + a2) - g a0 - g (a4 + a0)) = 0 := by linarith
    have h1'' := (mul_eq_zero.mp h1').resolve_left hfactor
    linarith
  have e2 : g a2 + g (a2 + a3) = g a1 + g (a0 + a1) := by
    have h := htang 2
    have hsum4 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
    rw [hsum4] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm 2 0 (2 * Real.pi - (a0 + a1)) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 2 1 (2 * Real.pi - a1) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 2 3 a2 ha2 (by linarith) (Or.inl rfl),
      hterm 2 4 (a2 + a3) (by linarith) (by linarith) (Or.inl (by ring)),
      g_two_pi_sub, g_two_pi_sub] at h
    have h2' : (1 / (4 * R ^ 2)) * (g a2 + g (a2 + a3) - g a1 - g (a0 + a1)) = 0 := by linarith
    have h2'' := (mul_eq_zero.mp h2').resolve_left hfactor
    linarith
  have e3 : g a3 + g (a3 + a4) = g a2 + g (a1 + a2) := by
    have h := htang 3
    have hsum4 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
    rw [hsum4] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm 3 0 (a3 + a4) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 3 1 (2 * Real.pi - (a1 + a2)) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 3 2 (2 * Real.pi - a2) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 3 4 a3 ha3 (by linarith) (Or.inl rfl),
      g_two_pi_sub, g_two_pi_sub] at h
    have h3' : (1 / (4 * R ^ 2)) * (g a3 + g (a3 + a4) - g a2 - g (a1 + a2)) = 0 := by linarith
    have h3'' := (mul_eq_zero.mp h3').resolve_left hfactor
    linarith
  have e4 : g a4 + g (a4 + a0) = g a3 + g (a2 + a3) := by
    have h := htang 4
    have hsum4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
    rw [hsum4] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm 4 0 a4 ha4 (by linarith) (Or.inr (by linarith)),
      hterm 4 1 (a4 + a0) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 4 2 (2 * Real.pi - (a2 + a3)) (by linarith) (by linarith) (Or.inr (by linarith)),
      hterm 4 3 (2 * Real.pi - a3) (by linarith) (by linarith) (Or.inr (by linarith)),
      g_two_pi_sub, g_two_pi_sub] at h
    have h4' : (1 / (4 * R ^ 2)) * (g a4 + g (a4 + a0) - g a3 - g (a2 + a3)) = 0 := by linarith
    have h4'' := (mul_eq_zero.mp h4').resolve_left hfactor
    linarith
  obtain ⟨ea0, ea1, ea2, ea3, _⟩ := arcs_equal ha0 ha1 ha2 ha3 ha4 hsum e0 e1 e2 e3 e4
  have hψ_eq : ∀ k : Fin 5, ψ k = ψ 0 + (k.val : ℝ) * (2 * Real.pi / 5) := by
    intro k
    fin_cases k <;> simp <;> linarith
  refine ⟨pentagon σ.symm, ⟨σ.symm, rfl⟩, rotScale R (ψ 0) hR.ne', ?_⟩
  intro i
  by_cases hi : i.val < 5
  · let i5 : Fin 5 := ⟨i.val, hi⟩
    have hi_eq : i5.castSucc = i := Fin.ext rfl
    have hφi : φ i5 = ψ 0 + ((σ.symm i5).val : ℝ) * (2 * Real.pi / 5) := by
      have h1 := hψ_eq (σ.symm i5)
      simpa [ψ] using h1
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, pentagon, dif_pos hi, rotScale, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← Real.cos_add, ← hφi, ← hφ0 i5, hi_eq]
    · simp only [Fin.mk_one, pentagon, dif_pos hi, rotScale, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← Real.sin_add, ← hφi, ← hφ1 i5, hi_eq]
  · have hi5 : i = 5 := Fin.ext (by omega)
    subst hi5
    simp only [pentagon, show ¬ ((5 : Fin 6).val < 5) by decide, dite_false, map_zero, hq5]
