import OMAStatements.S_arxiv_2608_30571_c2
import Mathlib

namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

/-! ### One- and two-variable facts -/

theorem quad_zero_pos {δ β φ : ℝ} (hδ : δ < 0) (hφ : 0 < φ) :
    ∃ s : ℝ, 0 < s ∧ δ * s ^ 2 + β * s + φ = 0 := by
  set T := 1 + (|β| + φ) / (-δ) with hT
  have hδ' : 0 < -δ := by linarith
  have hT1 : 1 ≤ T := by
    have : 0 ≤ (|β| + φ) / (-δ) := by positivity
    linarith
  have hTv : (-δ) * T = -δ + |β| + φ := by
    rw [hT, mul_add, mul_div_cancel₀ _ hδ'.ne']; ring
  have hneg : δ * T ^ 2 + β * T + φ ≤ 0 := by
    have h1 : δ * T ^ 2 = -((-δ + |β| + φ) * T) := by rw [← hTv]; ring
    have h2 : β * T ≤ |β| * T := by gcongr; exact le_abs_self β
    have h3 : φ ≤ φ * T := by nlinarith
    rw [h1]
    nlinarith
  have hc : ContinuousOn (fun s : ℝ => δ * s ^ 2 + β * s + φ) (Set.Icc 0 T) := by fun_prop
  have := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ T) hc
  obtain ⟨s, hs, h0⟩ := this ⟨hneg, by simpa using hφ.le⟩
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, h0⟩
  rintro rfl
  simp at h0
  linarith

theorem quad_zero_neg {δ β φ : ℝ} (hδ : δ < 0) (hφ : 0 < φ) :
    ∃ s : ℝ, s < 0 ∧ δ * s ^ 2 + β * s + φ = 0 := by
  obtain ⟨s, hs, h⟩ := quad_zero_pos (β := -β) hδ hφ
  exact ⟨-s, by linarith, by linarith [h]⟩

theorem quartic_neg {c c3 c2 c1 c0 : ℝ} (hc : c < 0) :
    ∃ T : ℝ, 0 ≤ T ∧ c * T ^ 4 + c3 * T ^ 3 + c2 * T ^ 2 + c1 * T + c0 < 0 := by
  set S := |c3| + |c2| + |c1| + |c0| with hS
  have hc' : 0 < -c := by linarith
  set T := 1 + S / (-c) with hT
  have hS0 : 0 ≤ S := by positivity
  have hT1 : 1 ≤ T := by
    have : 0 ≤ S / (-c) := by positivity
    linarith
  have hTv : (-c) * T = -c + S := by
    rw [hT, mul_add, mul_div_cancel₀ _ hc'.ne']; ring
  refine ⟨T, by linarith, ?_⟩
  have h2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
  have h1 : T ≤ T ^ 3 := by simpa using pow_le_pow_right₀ hT1 (show 1 ≤ 3 by norm_num)
  have h0 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have e3 : c3 * T ^ 3 ≤ |c3| * T ^ 3 := by gcongr; exact le_abs_self _
  have e2 : c2 * T ^ 2 ≤ |c2| * T ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by gcongr)
  have e1 : c1 * T ≤ |c1| * T ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by gcongr)
  have e0 : c0 ≤ |c0| * T ^ 3 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h0)
  have e4 : c * T ^ 4 = -((-c + S) * T ^ 3) := by rw [← hTv]; ring
  have : c * T ^ 3 < 0 := by nlinarith
  rw [e4]
  nlinarith

/-- Two conics: `p` is positive at the origin and negative far along the first axis, `r` vanishes
at the origin, is linear along the first axis and is not linear. They have a common zero. -/
theorem conic {α h k β γ p₀ N1 N2 ρ : ℝ} (hα : α < 0) (hp : 0 < p₀) (hρ : ρ ≠ 0)
    (hN : N1 ≠ 0 ∨ N2 ≠ 0) : ∃ s t : ℝ,
      α * s ^ 2 + 2 * h * s * t + k * t ^ 2 + 2 * β * s + 2 * γ * t + p₀ = 0 ∧
      2 * N1 * s * t + N2 * t ^ 2 + 2 * ρ * s = 0 := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  -- the common zeros on the curve `s = - N2 t² / (2 (N1 t + ρ))`
  have key : ∀ T : ℝ,
      (α * (N2 * T ^ 2 / 2) ^ 2 - 2 * h * (N2 * T ^ 2 / 2) * T * (N1 * T + ρ)
        + (k * T ^ 2 + 2 * γ * T + p₀) * (N1 * T + ρ) ^ 2
        - 2 * β * (N2 * T ^ 2 / 2) * (N1 * T + ρ) < 0) → N2 ≠ 0 →
      ∃ s t : ℝ, α * s ^ 2 + 2 * h * s * t + k * t ^ 2 + 2 * β * s + 2 * γ * t + p₀ = 0 ∧
        2 * N1 * s * t + N2 * t ^ 2 + 2 * ρ * s = 0 := by
    intro T hT hN2
    set φ : ℝ → ℝ := fun T => α * (N2 * T ^ 2 / 2) ^ 2 - 2 * h * (N2 * T ^ 2 / 2) * T * (N1 * T + ρ)
        + (k * T ^ 2 + 2 * γ * T + p₀) * (N1 * T + ρ) ^ 2
        - 2 * β * (N2 * T ^ 2 / 2) * (N1 * T + ρ) with hφ
    have hc : Continuous φ := by fun_prop
    have h0 : 0 < φ 0 := by simp only [hφ]; nlinarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := T) hc.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (φ 0) (φ T) from
        Set.mem_uIcc.mpr (Or.inr ⟨le_of_lt hT, h0.le⟩))
    have hne : N1 * t + ρ ≠ 0 := by
      intro hz
      have ht' : α * (N2 * t ^ 2 / 2) ^ 2 = 0 := by
        have := ht
        simp only [hφ, hz] at this
        linarith
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hρ (by simpa using hz)
      have : N2 * t ^ 2 / 2 ≠ 0 := by positivity
      have : 0 < (N2 * t ^ 2 / 2) ^ 2 := by positivity
      nlinarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (N1 * t + ρ) = -(N2 * t ^ 2 / 2) :=
      ⟨-(N2 * t ^ 2 / 2) / (N1 * t + ρ), div_mul_cancel₀ _ hne⟩
    refine ⟨s, t, ?_, by linear_combination 2 * hs⟩
    have h1 : (α * s ^ 2 + 2 * h * s * t + k * t ^ 2 + 2 * β * s + 2 * γ * t + p₀)
        * (N1 * t + ρ) ^ 2 = 0 := by
      have ht' := ht
      simp only [hφ] at ht'
      linear_combination ht' + (α * (s * (N1 * t + ρ) - N2 * t ^ 2 / 2)
        + 2 * h * t * (N1 * t + ρ) + 2 * β * (N1 * t + ρ)) * hs
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hne)
  by_cases hN1 : N1 = 0
  · have hN2 : N2 ≠ 0 := by tauto
    subst hN1
    have hlead : α * (N2 / 2) ^ 2 < 0 := by
      have : 0 < (N2 / 2) ^ 2 := by positivity
      nlinarith
    obtain ⟨T, -, hT⟩ := quartic_neg (c3 := -(h * N2 * ρ)) (c2 := k * ρ ^ 2 - β * N2 * ρ)
      (c1 := 2 * γ * ρ ^ 2) (c0 := p₀ * ρ ^ 2) hlead
    refine key T ?_ hN2
    calc _ = α * (N2 / 2) ^ 2 * T ^ 4 + -(h * N2 * ρ) * T ^ 3 + (k * ρ ^ 2 - β * N2 * ρ) * T ^ 2
          + 2 * γ * ρ ^ 2 * T + p₀ * ρ ^ 2 := by ring
      _ < 0 := hT
  · by_cases hN2 : N2 = 0
    · subst hN2
      set T := -ρ / N1 with hTdef
      have hT : N1 * T + ρ = 0 := by rw [hTdef]; field_simp; ring
      by_cases hpos : 0 < k * T ^ 2 + 2 * γ * T + p₀
      · obtain ⟨s, -, hs⟩ := quad_zero_pos (β := 2 * h * T + 2 * β) hα hpos
        exact ⟨s, T, by linarith, by linear_combination (2 * s) * hT⟩
      · have hc : Continuous fun t : ℝ => k * t ^ 2 + 2 * γ * t + p₀ := by fun_prop
        obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := T) hc.continuousOn
          (show (0 : ℝ) ∈ Set.uIcc _ _ from
            Set.mem_uIcc.mpr (Or.inr ⟨not_lt.mp hpos, by simpa using hp.le⟩))
        exact ⟨0, t, by simpa using ht, by ring⟩
    · set T := -ρ / N1 with hTdef
      have hT : N1 * T + ρ = 0 := by rw [hTdef]; field_simp; ring
      refine key T ?_ hN2
      rw [hT]
      have hT0 : T ≠ 0 := by rw [hTdef]; exact div_ne_zero (neg_ne_zero.mpr hρ) hN1
      have : 0 < (N2 * T ^ 2 / 2) ^ 2 := by positivity
      nlinarith

/-! ### Two functions on a connected space -/

section Plane

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]

theorem ivt {φ : X → ℝ} (hφ : Continuous φ) {x y : X} (hx : φ x ≤ 0) (hy : 0 ≤ φ y) :
    ∃ z, φ z = 0 :=
  mem_range_of_exists_le_of_exists_ge hφ ⟨x, hx⟩ ⟨y, hy⟩

/-- A connected set of nonzero vectors of the plane, no two of them opposite, lies in a half
plane: version with a base point on the first axis. -/
theorem half_base {P Q : X → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (h0 : ∀ x, ¬ (P x = 0 ∧ Q x = 0))
    (hopp : ∀ x y t, 0 < t → ¬ (P y = -t * P x ∧ Q y = -t * Q x))
    {x₀ : X} (hP0 : 0 < P x₀) (hQ0 : Q x₀ = 0) :
    ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧ ∀ x, 0 ≤ l * P x + m * Q x := by
  have hQz : ∀ x, Q x = 0 → 0 < P x := by
    intro x hx
    by_contra hneg
    have hne : P x ≠ 0 := fun h => h0 x ⟨h, hx⟩
    have hlt : P x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
    refine hopp x₀ x (-P x / P x₀) (div_pos (by linarith) hP0) ⟨by field_simp, by rw [hx, hQ0]; ring⟩
  have hord : ∀ x y, 0 < Q x → Q y < 0 → P x * Q y ≤ P y * Q x := by
    intro x y hx hy
    by_contra hlt
    push Not at hlt
    set Δ := P x * Q y - P y * Q x with hΔ
    have hΔ0 : 0 < Δ := by linarith
    obtain ⟨z, hz⟩ := ivt (φ := fun z => max (P z * Q y - P y * Q z) (P x * Q z - P z * Q x))
      (by fun_prop) (x := x₀) (y := x)
      (by
        apply max_le
        · rw [hQ0]; nlinarith
        · rw [hQ0]; nlinarith)
      (le_max_of_le_left hΔ0.le)
    rcases max_choice (P z * Q y - P y * Q z) (P x * Q z - P z * Q x) with hm | hm
    · have ha : P z * Q y - P y * Q z = 0 := by rw [← hm]; exact hz
      have hb : P x * Q z - P z * Q x ≤ 0 := (le_max_right _ _).trans hz.le
      obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β * Δ = P x * Q z - P z * Q x ∧ β ≤ 0 :=
        ⟨_, div_mul_cancel₀ _ hΔ0.ne', div_nonpos_of_nonpos_of_nonneg hb hΔ0.le⟩
      have e1 : P z = β * P y := by
        apply mul_right_cancel₀ hΔ0.ne'
        linear_combination (P x) * ha - (P y) * hβ + (P z) * hΔ
      have e2 : Q z = β * Q y := by
        apply mul_right_cancel₀ hΔ0.ne'
        linear_combination (Q x) * ha - (Q y) * hβ + (Q z) * hΔ
      rcases hβ0.lt_or_eq with hlt' | heq
      · exact hopp y z (-β) (by linarith) ⟨by rw [e1]; ring, by rw [e2]; ring⟩
      · exact h0 z ⟨by rw [e1, heq]; ring, by rw [e2, heq]; ring⟩
    · have ha : P x * Q z - P z * Q x = 0 := by rw [← hm]; exact hz
      have hb : P z * Q y - P y * Q z ≤ 0 := (le_max_left _ _).trans hz.le
      obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β * Δ = P z * Q y - P y * Q z ∧ β ≤ 0 :=
        ⟨_, div_mul_cancel₀ _ hΔ0.ne', div_nonpos_of_nonpos_of_nonneg hb hΔ0.le⟩
      have e1 : P z = β * P x := by
        apply mul_right_cancel₀ hΔ0.ne'
        linear_combination (P y) * ha - (P x) * hβ + (P z) * hΔ
      have e2 : Q z = β * Q x := by
        apply mul_right_cancel₀ hΔ0.ne'
        linear_combination (Q y) * ha - (Q x) * hβ + (Q z) * hΔ
      rcases hβ0.lt_or_eq with hlt' | heq
      · exact hopp x z (-β) (by linarith) ⟨by rw [e1]; ring, by rw [e2]; ring⟩
      · exact h0 z ⟨by rw [e1, heq]; ring, by rw [e2, heq]; ring⟩
  by_cases hpos : ∃ x, 0 < Q x
  · by_cases hneg : ∃ y, Q y < 0
    · obtain ⟨x1, hx1⟩ := hpos
      obtain ⟨y1, hy1⟩ := hneg
      obtain ⟨c, hc1, hc2⟩ := exists_between_of_forall_le
        (s := {r | ∃ y, Q y < 0 ∧ r = P y / Q y}) (t := {r | ∃ x, 0 < Q x ∧ r = P x / Q x})
        ⟨_, y1, hy1, rfl⟩ ⟨_, x1, hx1, rfl⟩ (by
          rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
          rw [div_le_iff_of_neg hy, div_mul_eq_mul_div, div_le_iff₀ hx]
          exact hord x y hx hy)
      refine ⟨1, -c, by simp, fun x => ?_⟩
      rcases lt_trichotomy (Q x) 0 with h | h | h
      · have := hc1 ⟨x, h, rfl⟩
        rw [div_le_iff_of_neg h] at this
        linarith
      · rw [h]; linarith [hQz x h]
      · have := hc2 ⟨x, h, rfl⟩
        rw [le_div_iff₀ h] at this
        linarith
    · push Not at hneg
      exact ⟨0, 1, by simp, fun x => by linarith [hneg x]⟩
  · push Not at hpos
    exact ⟨0, -1, by simp, fun x => by linarith [hpos x]⟩

theorem half [Nonempty X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x, ¬ (f x = 0 ∧ g x = 0))
    (hopp : ∀ x y t, 0 < t → ¬ (f y = -t * f x ∧ g y = -t * g x)) :
    ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧ ∀ x, 0 ≤ l * f x + m * g x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set p := f x₀ with hp
  set q := g x₀ with hq
  have hN : 0 < p ^ 2 + q ^ 2 := by
    by_contra h
    have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact h0 x₀ ⟨hp0, hq0⟩
  have rec1 : ∀ r s r' s' : ℝ, p * r + q * s = p * r' + q * s' → p * s - q * r = p * s' - q * r' →
      r = r' ∧ s = s' := by
    intro r s r' s' h1 h2
    constructor
    · have : (p ^ 2 + q ^ 2) * (r - r') = 0 := by linear_combination p * h1 - q * h2
      rcases mul_eq_zero.mp this with h | h <;> linarith
    · have : (p ^ 2 + q ^ 2) * (s - s') = 0 := by linear_combination q * h1 + p * h2
      rcases mul_eq_zero.mp this with h | h <;> linarith
  obtain ⟨l, m, hlm, h⟩ := half_base (P := fun x => p * f x + q * g x)
    (Q := fun x => p * g x - q * f x) (by fun_prop) (by fun_prop)
    (fun x ⟨h1, h2⟩ => h0 x (rec1 _ _ 0 0 (by linarith) (by linarith)))
    (fun x y t ht ⟨h1, h2⟩ => hopp x y t ht (rec1 _ _ _ _ (by linarith) (by linarith)))
    (x₀ := x₀) (by rw [← hp, ← hq]; nlinarith) (by rw [← hp, ← hq]; ring)
  refine ⟨l * p - m * q, l * q + m * p, ?_, fun x => by linarith [h x]⟩
  intro h'
  rw [Prod.mk.injEq] at h'
  apply hlm
  have e1 : (p ^ 2 + q ^ 2) * l = 0 := by linear_combination p * h'.1 + q * h'.2
  have e2 : (p ^ 2 + q ^ 2) * m = 0 := by linear_combination p * h'.2 - q * h'.1
  rw [Prod.mk.injEq]
  exact ⟨(mul_eq_zero.mp e1).resolve_left hN.ne', (mul_eq_zero.mp e2).resolve_left hN.ne'⟩

end Plane

end QQ

namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

/-! ### Quadratic functions -/

section Quad

variable {m : Type} [Fintype m]

theorem symm_dot {A : Matrix m m ℝ} (hA : A.IsSymm) (x y : m → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem quad_add {A : Matrix m m ℝ} (hA : A.IsSymm) (a : m → ℝ) (a₀ : ℝ) (x d : m → ℝ) :
    quad A a a₀ (x + d) = d ⬝ᵥ (A *ᵥ d) + 2 * ((A *ᵥ x + a) ⬝ᵥ d) + quad A a a₀ x := by
  unfold quad
  have h := symm_dot hA x d
  have h2 : (A *ᵥ x) ⬝ᵥ d = d ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [h, h2]
  ring

theorem quad_line {A : Matrix m m ℝ} (hA : A.IsSymm) (a : m → ℝ) (a₀ : ℝ) (x d : m → ℝ) (s : ℝ) :
    quad A a a₀ (x + s • d)
      = (d ⬝ᵥ (A *ᵥ d)) * s ^ 2 + (2 * ((A *ᵥ x + a) ⬝ᵥ d)) * s + quad A a a₀ x := by
  rw [quad_add hA]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem quad_plane {A : Matrix m m ℝ} (hA : A.IsSymm) (a : m → ℝ) (a₀ : ℝ) (x d e : m → ℝ)
    (s t : ℝ) :
    quad A a a₀ (x + (s • d + t • e))
      = (d ⬝ᵥ (A *ᵥ d)) * s ^ 2 + 2 * (d ⬝ᵥ (A *ᵥ e)) * s * t + (e ⬝ᵥ (A *ᵥ e)) * t ^ 2
        + 2 * ((A *ᵥ x + a) ⬝ᵥ d) * s + 2 * ((A *ᵥ x + a) ⬝ᵥ e) * t + quad A a a₀ x := by
  rw [quad_add hA]
  have h := symm_dot hA e d
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [h]
  ring

theorem quad_comb (A B : Matrix m m ℝ) (a b : m → ℝ) (a₀ b₀ l k : ℝ) (x : m → ℝ) :
    quad (l • A + k • B) (l • a + k • b) (l * a₀ + k * b₀) x
      = l * quad A a a₀ x + k * quad B b b₀ x := by
  unfold quad
  simp only [add_mulVec, smul_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

theorem quad_sub (A B : Matrix m m ℝ) (a b : m → ℝ) (a₀ b₀ l k : ℝ) (x : m → ℝ) :
    quad (l • A - k • B) (l • a - k • b) (l * a₀ - k * b₀) x
      = l * quad A a a₀ x - k * quad B b b₀ x := by
  have := quad_comb A B a b a₀ b₀ l (-k) x
  simp only [neg_smul, ← sub_eq_add_neg, neg_mul] at this
  exact this

theorem symm_comb {A B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (l k : ℝ) :
    (l • A + k • B).IsSymm := (hA.smul l).add (hB.smul k)

theorem symm_sub {A B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (l k : ℝ) :
    (l • A - k • B).IsSymm := (hA.smul l).sub (hB.smul k)

theorem quad_cont (A : Matrix m m ℝ) (a : m → ℝ) (a₀ : ℝ) : Continuous (quad A a a₀) := by
  unfold quad
  simp only [dotProduct, mulVec]
  fun_prop

/-- A symmetric matrix with zero quadratic form is zero. -/
theorem eq_zero_of_form [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsSymm)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) = 0) : A = 0 := by
  have h2 : ∀ x y, x ⬝ᵥ (A *ᵥ y) = 0 := by
    intro x y
    have h1 := h (x + y)
    simp only [mulVec_add, dotProduct_add, add_dotProduct] at h1
    rw [h x, h y, symm_dot hA y x] at h1
    linarith
  ext i j
  have := h2 (Pi.single i 1) (Pi.single j 1)
  simpa using this

/-! ### The matrix test for positivity -/

theorem psd_iff {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.PosSemidef ↔ ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h x; simpa using h.2 x
  · intro h
    refine ⟨?_, fun x => by simpa using h x⟩
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA

theorem symm_of_psd {A : Matrix m m ℝ} (hA : A.PosSemidef) : A.IsSymm := by
  have := hA.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- A quadratic function that is bounded below by 0 has a nonnegative form. -/
theorem form_nonneg {A : Matrix m m ℝ} (hA : A.IsSymm) {a : m → ℝ} {a₀ : ℝ}
    (h : ∀ x, 0 ≤ quad A a a₀ x) (y : m → ℝ) : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨s, -, hs⟩ := quad_zero_pos (β := 2 * ((A *ᵥ 0 + a) ⬝ᵥ y))
    (φ := quad A a a₀ 0 + 1) hneg (by linarith [h 0])
  have := h (0 + s • y)
  rw [quad_line hA] at this
  linarith

/-- If `a` is not in the range of the symmetric matrix `A`, some kernel vector sees it. -/
theorem range_or_ker [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsSymm) (a : m → ℝ) :
    (∃ w, A *ᵥ w = a) ∨ ∃ y, A *ᵥ y = 0 ∧ a ⬝ᵥ y ≠ 0 := by
  by_cases h : a ∈ LinearMap.range A.mulVecLin
  · obtain ⟨w, hw⟩ := h
    exact Or.inl ⟨w, by simpa using hw⟩
  · right
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem h
    set y : m → ℝ := fun i => φ (Pi.single i 1) with hy
    have hφy : ∀ x, φ x = x ⬝ᵥ y := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (x i) : m → ℝ) = x i • Pi.single i 1 := by
        rw [← Pi.single_smul]; simp
      rw [this, map_smul, smul_eq_mul]
    refine ⟨y, ?_, by rw [← hφy]; exact hφ⟩
    have h0 : ∀ x, x ⬝ᵥ (A *ᵥ y) = 0 := by
      intro x
      rw [symm_dot hA, dotProduct_comm, ← hφy]
      have := hle ⟨x, rfl⟩
      simpa using this
    have := h0 (A *ᵥ y)
    exact dotProduct_self_eq_zero.mp this

theorem quad_min {A : Matrix m m ℝ} (hA : A.IsSymm) {a w : m → ℝ} (a₀ : ℝ)
    (hw : A *ᵥ w = -a) (x : m → ℝ) :
    quad A a a₀ x = (x - w) ⬝ᵥ (A *ᵥ (x - w)) + (a ⬝ᵥ w + a₀) := by
  have h := quad_add hA a a₀ w (x - w)
  rw [add_sub_cancel, hw] at h
  rw [h]
  have : quad A a a₀ w = a ⬝ᵥ w + a₀ := by
    unfold quad
    rw [hw, dotProduct_neg, dotProduct_comm w a]
    ring
  rw [this]
  simp

theorem posTest_iff [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsSymm) (a : m → ℝ) (a₀ : ℝ) :
    PosTest A a a₀ ↔ ∀ x, 0 < quad A a a₀ x := by
  constructor
  · rintro ⟨hpsd, w, hw, hpos⟩ x
    rw [quad_min hA a₀ hw]
    have := (psd_iff hA).mp hpsd (x - w)
    linarith
  · intro h
    refine ⟨(psd_iff hA).mpr (form_nonneg hA fun x => (h x).le), ?_⟩
    rcases range_or_ker hA (-a) with ⟨w, hw⟩ | ⟨y, hy, hya⟩
    · refine ⟨w, hw, ?_⟩
      have := h w
      rw [quad_min hA a₀ hw] at this
      simpa using this
    · exfalso
      rw [neg_dotProduct] at hya
      have hya' : a ⬝ᵥ y ≠ 0 := fun h => hya (by rw [h]; simp)
      have := h (0 + (-(quad A a a₀ 0) / (2 * (a ⬝ᵥ y))) • y)
      rw [quad_line hA, hy] at this
      simp only [dotProduct_zero, mulVec_zero, zero_add, zero_mul] at this
      have e : 2 * (a ⬝ᵥ y) * (-(quad A a a₀ 0) / (2 * (a ⬝ᵥ y))) = -(quad A a a₀ 0) := by
        field_simp
      rw [e] at this
      linarith

/-- At a zero of a nonnegative quadratic function the gradient vanishes. -/
theorem grad_zero {A : Matrix m m ℝ} (hA : A.IsSymm) {a : m → ℝ} {a₀ : ℝ}
    (h : ∀ x, 0 ≤ quad A a a₀ x) {u : m → ℝ} (hu : quad A a a₀ u = 0) : A *ᵥ u = -a := by
  have hd : ∀ d, (A *ᵥ u + a) ⬝ᵥ d = 0 := by
    intro d
    set q := d ⬝ᵥ (A *ᵥ d) with hq
    set r := (A *ᵥ u + a) ⬝ᵥ d with hr
    have hq0 : 0 ≤ q := form_nonneg hA h d
    have := h (u + (-r / (q + 1)) • d)
    rw [quad_line hA, hu, ← hq, ← hr] at this
    have e : q * (-r / (q + 1)) ^ 2 + 2 * r * (-r / (q + 1)) + 0
        = -(r ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
      field_simp; ring
    rw [e, neg_div] at this
    have h1 : 0 ≤ r ^ 2 * (q + 2) / (q + 1) ^ 2 := by positivity
    have h2 : r ^ 2 * (q + 2) / (q + 1) ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
      · linarith
    · have : 0 < (q + 1) ^ 2 := by positivity
      linarith
  have := hd (A *ᵥ u + a)
  rw [dotProduct_self_eq_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- Zeros of a nonnegative quadratic function. -/
theorem zero_iff {A : Matrix m m ℝ} (hA : A.IsSymm) {a : m → ℝ} {a₀ : ℝ}
    (h : ∀ x, 0 ≤ quad A a a₀ x) {u : m → ℝ} (hu : quad A a a₀ u = 0) (y : m → ℝ) :
    quad A a a₀ (u + y) = 0 ↔ A *ᵥ y = 0 := by
  have hg := grad_zero hA h hu
  constructor
  · intro h1
    have := grad_zero hA h h1
    rw [mulVec_add, hg] at this
    simpa using this
  · intro h1
    rw [quad_add hA, h1, hg, hu]
    simp

end Quad

section Restrict

variable {n k : ℕ}

theorem quad_restrict {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (c : Fin n → ℝ) (c₀ : ℝ)
    (u : Fin n → ℝ) (U : Matrix (Fin n) (Fin k) ℝ) (y : Fin k → ℝ) :
    quad (Uᵀ * C * U) (Uᵀ *ᵥ (C *ᵥ u + c)) (quad C c c₀ u) y = quad C c c₀ (u + U *ᵥ y) := by
  rw [quad_add hC]
  conv_lhs => unfold quad
  have e1 : y ⬝ᵥ ((Uᵀ * C * U) *ᵥ y) = (U *ᵥ y) ⬝ᵥ (C *ᵥ (U *ᵥ y)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e2 : (Uᵀ *ᵥ (C *ᵥ u + c)) ⬝ᵥ y = (C *ᵥ u + c) ⬝ᵥ (U *ᵥ y) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [e1, e2]
  rfl

theorem posTestOn_iff {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (c : Fin n → ℝ) (c₀ : ℝ)
    (u : Fin n → ℝ) (U : Matrix (Fin n) (Fin k) ℝ) :
    PosTestOn C c c₀ u U ↔ ∀ y, 0 < quad C c c₀ (u + U *ᵥ y) := by
  unfold PosTestOn
  have hs : (Uᵀ * C * U).IsSymm := by
    unfold IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hC.eq, Matrix.mul_assoc]
  rw [posTest_iff hs]
  simp only [quad_restrict hC]

/-- Every subspace is the column space of a matrix. -/
theorem exists_span (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Set.range U.mulVec = (W : Set (Fin n → ℝ)) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ g), ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact (g y).2
  · intro hx
    refine ⟨x, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    have := LinearMap.congr_fun hg ⟨x, hx⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at this ⊢
    rw [this]

end Restrict

end QQ

namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

section Core

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The key lemma. If `P` vanishes at `u` and `v`, `Q` has opposite signs there, and `P` and `Q`
have no common zero, then the quadratic part of `Q` is a multiple of that of `P`, and `P` is
positive where `Q - ζ P` vanishes. -/
theorem core_neg {C E : Matrix m m ℝ} (hC : C.IsSymm) (hE : E.IsSymm) (c e : m → ℝ) (c₀ e₀ : ℝ)
    (h0 : ∀ x, ¬ (quad C c c₀ x = 0 ∧ quad E e e₀ x = 0)) {u v : m → ℝ}
    (hPu : quad C c c₀ u = 0) (hPv : quad C c c₀ v = 0)
    (hQu : 0 < quad E e e₀ u) (hQv : quad E e e₀ v < 0)
    (hα : (v - u) ⬝ᵥ (C *ᵥ (v - u)) < 0) :
    ∃ ζ : ℝ, E = ζ • C ∧ ∀ x, quad E e e₀ x = ζ * quad C c c₀ x → 0 < quad C c c₀ x := by
  set d := v - u with hd
  set α := d ⬝ᵥ (C *ᵥ d) with hαdef
  set ζ := (d ⬝ᵥ (E *ᵥ d)) / α with hζ
  set N := (1 : ℝ) • E + (-ζ) • C with hN
  set r := (1 : ℝ) • e + (-ζ) • c with hr
  set r₀ := (1 : ℝ) * e₀ + (-ζ) * c₀ with hr0
  have hNs : N.IsSymm := symm_comb hE hC _ _
  have hR : ∀ x, quad N r r₀ x = quad E e e₀ x - ζ * quad C c c₀ x := by
    intro x
    rw [hN, hr, hr0, quad_comb]
    ring
  have hNd : d ⬝ᵥ (N *ᵥ d) = 0 := by
    rw [hN]
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [← hαdef, hζ]
    have := hα.ne
    field_simp
    ring
  have huv : u + (1 : ℝ) • d = v := by rw [hd]; simp
  -- the point of the segment where `Q - ζ P` vanishes
  set s₀ := quad E e e₀ u / (quad E e e₀ u - quad E e e₀ v) with hs0
  have hden : 0 < quad E e e₀ u - quad E e e₀ v := by linarith
  have hs0pos : 0 < s₀ := div_pos hQu hden
  have hs0lt : s₀ < 1 := by rw [hs0, div_lt_one hden]; linarith
  have hs0v : s₀ * (quad E e e₀ u - quad E e e₀ v) = quad E e e₀ u :=
    div_mul_cancel₀ _ hden.ne'
  set p := u + s₀ • d with hp
  have hPp : 0 < quad C c c₀ p := by
    have h1 := quad_line hC c c₀ u d 1
    rw [huv, hPv, hPu, ← hαdef] at h1
    rw [hp, quad_line hC, hPu, ← hαdef]
    have h2 : 2 * ((C *ᵥ u + c) ⬝ᵥ d) = -α := by linarith
    rw [h2]
    have : 0 < (-α) * (s₀ * (1 - s₀)) :=
      mul_pos (by linarith) (mul_pos hs0pos (by linarith))
    linarith
  have hRp : quad N r r₀ p = 0 := by
    have h1 := quad_line hNs r r₀ u d 1
    rw [huv, hNd, hR, hR, hPu, hPv] at h1
    rw [hp, quad_line hNs, hNd, hR, hPu]
    linear_combination (-s₀) * h1 - hs0v
  set ρ := (N *ᵥ p + r) ⬝ᵥ d with hρ
  have hρ0 : ρ ≠ 0 := by
    intro h
    have h1 := quad_line hNs r r₀ p d (1 - s₀)
    have h2 : p + (1 - s₀) • d = v := by rw [hp, ← huv]; module
    rw [h2, hNd, ← hρ, h, hRp, hR, hPv] at h1
    linarith
  have hcl : ∀ y, (N *ᵥ p + r) ⬝ᵥ y = 0 → d ⬝ᵥ (N *ᵥ y) = 0 ∧ y ⬝ᵥ (N *ᵥ y) = 0 := by
    intro y hy
    by_contra hcon
    obtain ⟨s, t, h1, h2⟩ := conic (h := d ⬝ᵥ (C *ᵥ y)) (k := y ⬝ᵥ (C *ᵥ y))
      (β := (C *ᵥ p + c) ⬝ᵥ d) (γ := (C *ᵥ p + c) ⬝ᵥ y) hα hPp hρ0
      (N1 := d ⬝ᵥ (N *ᵥ y)) (N2 := y ⬝ᵥ (N *ᵥ y)) (by tauto)
    have hP := quad_plane hC c c₀ p d y s t
    have hR' := quad_plane hNs r r₀ p d y s t
    rw [hNd, hy, hRp, ← hρ] at hR'
    rw [← hαdef] at hP
    have hP0 : quad C c c₀ (p + (s • d + t • y)) = 0 := by rw [hP]; linarith
    refine h0 _ ⟨hP0, ?_⟩
    have := hR (p + (s • d + t • y))
    rw [hR', hP0] at this
    linarith
  have hN0 : N = 0 := by
    apply eq_zero_of_form hNs
    intro x
    set κ := (N *ᵥ p + r) ⬝ᵥ x / ρ with hκ
    set y := x - κ • d with hy
    have hy0 : (N *ᵥ p + r) ⬝ᵥ y = 0 := by
      rw [hy, dotProduct_sub, dotProduct_smul, ← hρ, hκ, smul_eq_mul]
      field_simp
      ring
    obtain ⟨h1, h2⟩ := hcl y hy0
    have hx : x = κ • d + y := by rw [hy]; module
    have h3 := symm_dot hNs y d
    rw [hx]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [h3, h1, h2, hNd]
    ring
  refine ⟨ζ, ?_, ?_⟩
  · have : E - ζ • C = 0 := by rw [← hN0, hN]; module
    exact sub_eq_zero.mp this
  · intro x hx
    by_contra hneg
    push Not at hneg
    set y := x - p with hy
    have hxy : p + (1 : ℝ) • y = x := by rw [hy]; module
    have hρy : (N *ᵥ p + r) ⬝ᵥ y = 0 := by
      have h1 := quad_line hNs r r₀ p y 1
      rw [hxy, hRp, hR, hx, hN0] at h1
      rw [hN0]
      simp only [zero_mulVec, dotProduct_zero] at h1 ⊢
      linarith
    have hc : Continuous fun t : ℝ => quad C c c₀ (p + t • y) :=
      (quad_cont C c c₀).comp (by fun_prop)
    obtain ⟨t, ht⟩ := ivt hc (x := 1) (y := 0) (by rw [hxy]; exact hneg) (by simpa using hPp.le)
    refine h0 _ ⟨ht, ?_⟩
    have h1 := quad_line hNs r r₀ p y t
    rw [hρy, hRp, hR, ht, hN0] at h1
    simp only [zero_mulVec, dotProduct_zero] at h1
    linarith

theorem quad_neg (C : Matrix m m ℝ) (c : m → ℝ) (c₀ : ℝ) (x : m → ℝ) :
    quad (-C) (-c) (-c₀) x = -quad C c c₀ x := by
  unfold quad
  simp only [neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

theorem core {C E : Matrix m m ℝ} (hC : C.IsSymm) (hE : E.IsSymm) (c e : m → ℝ) (c₀ e₀ : ℝ)
    (h0 : ∀ x, ¬ (quad C c c₀ x = 0 ∧ quad E e e₀ x = 0)) {u v : m → ℝ}
    (hPu : quad C c c₀ u = 0) (hPv : quad C c c₀ v = 0)
    (hQu : 0 < quad E e e₀ u) (hQv : quad E e e₀ v < 0) :
    ∃ ζ : ℝ, E = ζ • C ∧
      (((v - u) ⬝ᵥ (C *ᵥ (v - u)) < 0 ∧
          ∀ x, quad E e e₀ x = ζ * quad C c c₀ x → 0 < quad C c c₀ x) ∨
        (0 < (v - u) ⬝ᵥ (C *ᵥ (v - u)) ∧
          ∀ x, quad E e e₀ x = ζ * quad C c c₀ x → quad C c c₀ x < 0)) := by
  rcases lt_trichotomy ((v - u) ⬝ᵥ (C *ᵥ (v - u))) 0 with h | h | h
  · obtain ⟨ζ, h1, h2⟩ := core_neg hC hE c e c₀ e₀ h0 hPu hPv hQu hQv h
    exact ⟨ζ, h1, Or.inl ⟨h, h2⟩⟩
  · exfalso
    have huv : u + (1 : ℝ) • (v - u) = v := by simp
    have h1 := quad_line hC c c₀ u (v - u) 1
    rw [huv, hPv, hPu, h] at h1
    have hP : ∀ s : ℝ, quad C c c₀ (u + s • (v - u)) = 0 := by
      intro s
      rw [quad_line hC, hPu, h]
      linear_combination (-s) * h1
    have hc : Continuous fun t : ℝ => quad E e e₀ (u + t • (v - u)) :=
      (quad_cont E e e₀).comp (by fun_prop)
    obtain ⟨t, ht⟩ := ivt hc (x := 1) (y := 0) (by rw [huv]; exact hQv.le)
      (by simpa using hQu.le)
    exact h0 _ ⟨hP t, ht⟩
  · obtain ⟨ζ, h1, h2⟩ := core_neg (C := -C) hC.neg hE (-c) e (-c₀) e₀
      (fun x hx => h0 x ⟨by have := hx.1; rw [quad_neg] at this; linarith, hx.2⟩)
      (by rw [quad_neg, hPu, neg_zero]) (by rw [quad_neg, hPv, neg_zero]) hQu hQv
      (by rw [neg_mulVec, dotProduct_neg]; linarith)
    refine ⟨-ζ, by rw [h1]; module, Or.inr ⟨h, fun x hx => ?_⟩⟩
    have := h2 x (by rw [quad_neg, hx]; ring)
    rw [quad_neg] at this
    linarith

end Core

section Str

variable {n : ℕ}

/-- The common structure behind the separation conditions: `k = quad D d d₀` is positive on the
hyperplane `2 cᵀx + h₀ = 0`, and its form takes a negative value. -/
def Str (D : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (d₀ : ℝ) (c : Fin n → ℝ) (h₀ : ℝ) : Prop :=
  c ≠ 0 ∧ (∀ x, 2 * (c ⬝ᵥ x) + h₀ = 0 → 0 < quad D d d₀ x) ∧ ∃ y, y ⬝ᵥ (D *ᵥ y) < 0

variable {D : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {d₀ : ℝ} {c : Fin n → ℝ} {h₀ : ℝ}

theorem dot_self_pos (hc : c ≠ 0) : 0 < c ⬝ᵥ c := by
  have h1 : 0 ≤ c ⬝ᵥ c := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h1 fun h => hc (dotProduct_self_eq_zero.mp h.symm)

theorem base_pt (hc : c ≠ 0) (h₀ : ℝ) :
    2 * (c ⬝ᵥ ((-h₀ / (2 * (c ⬝ᵥ c))) • c)) + h₀ = 0 := by
  have := (dot_self_pos hc).ne'
  rw [dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem str_ker (hD : D.IsSymm) (hc : c ≠ 0)
    (hpos : ∀ x, 2 * (c ⬝ᵥ x) + h₀ = 0 → 0 < quad D d d₀ x) (y : Fin n → ℝ) (hy : c ⬝ᵥ y = 0) :
    0 ≤ y ⬝ᵥ (D *ᵥ y) := by
  by_contra hneg
  push Not at hneg
  set x₀ := (-h₀ / (2 * (c ⬝ᵥ c))) • c with hx0
  have hb := base_pt hc h₀
  rw [← hx0] at hb
  obtain ⟨s, -, hs⟩ := quad_zero_pos (β := 2 * ((D *ᵥ x₀ + d) ⬝ᵥ y)) hneg (hpos x₀ hb)
  have h1 := hpos (x₀ + s • y) (by
    rw [dotProduct_add, dotProduct_smul s, hy]; simpa using hb)
  rw [quad_line hD, hs] at h1
  exact lt_irrefl _ h1

theorem str_sides (hD : D.IsSymm) (h : Str D d d₀ c h₀) (κ : ℝ) :
    (∃ x, quad D d d₀ x + κ * (2 * (c ⬝ᵥ x) + h₀) = 0 ∧ 0 < 2 * (c ⬝ᵥ x) + h₀) ∧
      ∃ x, quad D d d₀ x + κ * (2 * (c ⬝ᵥ x) + h₀) = 0 ∧ 2 * (c ⬝ᵥ x) + h₀ < 0 := by
  obtain ⟨hc, hpos, y, hy⟩ := h
  have hcy : c ⬝ᵥ y ≠ 0 := fun h0 => absurd (str_ker hD hc hpos y h0) (not_le.mpr hy)
  set x₀ := (-h₀ / (2 * (c ⬝ᵥ c))) • c with hx0
  have hb := base_pt hc h₀
  rw [← hx0] at hb
  have hh : ∀ s : ℝ, 2 * (c ⬝ᵥ (x₀ + s • y)) + h₀ = 2 * (c ⬝ᵥ y) * s := by
    intro s
    rw [dotProduct_add, dotProduct_smul s, smul_eq_mul]
    linear_combination hb
  have hk : ∀ s : ℝ, quad D d d₀ (x₀ + s • y) + κ * (2 * (c ⬝ᵥ (x₀ + s • y)) + h₀)
      = (y ⬝ᵥ (D *ᵥ y)) * s ^ 2 + (2 * ((D *ᵥ x₀ + d) ⬝ᵥ y) + κ * (2 * (c ⬝ᵥ y))) * s
        + quad D d d₀ x₀ := by
    intro s
    rw [hh, quad_line hD]
    ring
  obtain ⟨s1, hs1, e1⟩ := quad_zero_pos (β := 2 * ((D *ᵥ x₀ + d) ⬝ᵥ y) + κ * (2 * (c ⬝ᵥ y))) hy
    (hpos x₀ hb)
  obtain ⟨s2, hs2, e2⟩ := quad_zero_neg (β := 2 * ((D *ᵥ x₀ + d) ⬝ᵥ y) + κ * (2 * (c ⬝ᵥ y))) hy
    (hpos x₀ hb)
  rcases lt_or_gt_of_ne hcy with hlt | hgt
  · exact ⟨⟨x₀ + s2 • y, by rw [hk, e2], by rw [hh]; nlinarith⟩,
      ⟨x₀ + s1 • y, by rw [hk, e1], by rw [hh]; nlinarith⟩⟩
  · exact ⟨⟨x₀ + s1 • y, by rw [hk, e1], by rw [hh]; positivity⟩,
      ⟨x₀ + s2 • y, by rw [hk, e2], by rw [hh]; nlinarith⟩⟩

/-- On top of nonnegativity on a hyperplane, a negative value of the form means exactly one
negative eigenvalue. -/
theorem oneNeg_iff (hD : D.IsSymm) (hker : ∀ y, c ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (D *ᵥ y)) :
    OneNeg D ↔ ∃ y, y ⬝ᵥ (D *ᵥ y) < 0 := by
  have hH : D.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hD
  set w : Fin n → Fin n → ℝ := fun i => (hH.eigenvectorBasis i).ofLp with hw
  have hon : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    have h1 := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [star_trivial] at h1
    rw [hw]
    rw [h1]
    simp [eq_comm]
  have hev : ∀ i, D *ᵥ w i = hH.eigenvalues i • w i := fun i => hH.mulVec_eigenvectorBasis i
  constructor
  · rintro ⟨hD', hcard⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hi' : hH.eigenvalues i < 0 := by
      have : i ∈ Finset.univ.filter fun i => hD'.eigenvalues i < 0 := by rw [hi]; simp
      exact (Finset.mem_filter.mp this).2
    refine ⟨w i, ?_⟩
    rw [hev, dotProduct_smul, hon]
    simpa using hi'
  · rintro ⟨y, hy⟩
    refine ⟨hH, ?_⟩
    have hex : ∃ i, hH.eigenvalues i < 0 := by
      by_contra hcon
      push Not at hcon
      have : D.PosSemidef := hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i => hcon i
      exact absurd ((psd_iff hD).mp this y) (not_le.mpr hy)
    obtain ⟨i, hi⟩ := hex
    have hci : ∀ j, hH.eigenvalues j < 0 → c ⬝ᵥ w j ≠ 0 := by
      intro j hj h0
      have := hker (w j) h0
      rw [hev, dotProduct_smul, hon] at this
      simp at this
      linarith
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hij
      have h1 := hker ((c ⬝ᵥ w j) • w i - (c ⬝ᵥ w i) • w j) (by
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring)
      simp only [mulVec_sub, mulVec_smul, hev, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hon] at h1
      simp only [hij, Ne.symm hij, if_true, if_false] at h1
      have h2 : 0 < (c ⬝ᵥ w j) ^ 2 := by have := hci j hj; positivity
      have h3 : 0 < (c ⬝ᵥ w i) ^ 2 := by have := hci i hi; positivity
      nlinarith [mul_pos h2 (neg_pos.mpr hi), mul_pos h3 (neg_pos.mpr hj)]
    · rintro rfl; exact hi

/-- The matrix version of the common structure. -/
theorem str_iff (hD : D.IsSymm) (hc : c ≠ 0) :
    ((∀ x, 2 * (c ⬝ᵥ x) + h₀ = 0 → 0 < quad D d d₀ x) ∧ ∃ y, y ⬝ᵥ (D *ᵥ y) < 0) ↔
      OneNeg D ∧ ∃ (k : ℕ) (V : Matrix (Fin n) (Fin k) ℝ),
        Set.range V.mulVec = {y | c ⬝ᵥ y = 0} ∧
        PosTestOn D d d₀ ((-h₀ / (2 * (c ⬝ᵥ c))) • c) V := by
  have hb := base_pt hc h₀
  constructor
  · rintro ⟨hpos, hy⟩
    refine ⟨(oneNeg_iff hD (str_ker hD hc hpos)).mpr hy, ?_⟩
    obtain ⟨V, hV⟩ := exists_span (LinearMap.ker (dotProductBilin ℝ ℝ c))
    have hV' : Set.range V.mulVec = {y | c ⬝ᵥ y = 0} := by
      rw [hV]; ext y; simp
    refine ⟨n, V, hV', ?_⟩
    rw [posTestOn_iff hD]
    intro z
    apply hpos
    have : c ⬝ᵥ (V *ᵥ z) = 0 := by
      have h1 : V *ᵥ z ∈ Set.range V.mulVec := ⟨z, rfl⟩
      rw [hV'] at h1; exact h1
    rw [dotProduct_add, this, add_zero]
    exact hb
  · rintro ⟨hone, k, V, hV, htest⟩
    rw [posTestOn_iff hD] at htest
    have hpos : ∀ x, 2 * (c ⬝ᵥ x) + h₀ = 0 → 0 < quad D d d₀ x := by
      intro x hx
      have h1 : x - (-h₀ / (2 * (c ⬝ᵥ c))) • c ∈ Set.range V.mulVec := by
        rw [hV]
        show c ⬝ᵥ _ = 0
        rw [dotProduct_sub]
        linarith
      obtain ⟨z, hz⟩ := h1
      have := htest z
      have hz' : V *ᵥ z = x - (-h₀ / (2 * (c ⬝ᵥ c))) • c := hz
      rw [hz', add_sub_cancel] at this
      exact this
    exact ⟨hpos, (oneNeg_iff hD (str_ker hD hc hpos)).mp hone⟩

end Str

end QQ

namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

section Assembly

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ} {a₀ b₀ : ℝ}

/-- An affine quadratic function. -/
theorem quad_zero_mat (b : Fin n → ℝ) (b₀ : ℝ) (x : Fin n → ℝ) :
    quad 0 b b₀ x = 2 * (b ⬝ᵥ x) + b₀ := by
  unfold quad; simp

/-- On a segment between two zeros of a nonnegative quadratic function it vanishes, so another
continuous function without common zero keeps its sign on the zero set. -/
theorem zero_set_sign {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {q : Fin n → ℝ} {q₀ : ℝ}
    (hnn : ∀ x, 0 ≤ quad Q q q₀ x) {M : (Fin n → ℝ) → ℝ} (hM : Continuous M)
    (h0 : ∀ x, quad Q q q₀ x = 0 → M x ≠ 0) :
    (∀ x, quad Q q q₀ x = 0 → 0 < M x) ∨ ∀ x, quad Q q q₀ x = 0 → M x < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, hMu⟩, v, hv, hMv⟩ := hcon
  have hline : ∀ s : ℝ, quad Q q q₀ (u + s • (v - u)) = 0 := by
    intro s
    have h1 : Q *ᵥ (v - u) = 0 := (zero_iff hQ hnn hu _).mp (by simpa using hv)
    refine (zero_iff hQ hnn hu _).mpr ?_
    rw [mulVec_smul, h1, smul_zero]
  have hc : Continuous fun s : ℝ => M (u + s • (v - u)) := hM.comp (by fun_prop)
  obtain ⟨s, hs⟩ := ivt hc (x := 0) (y := 1) (by simpa using hMu) (by simpa using hMv)
  exact h0 _ (hline s) hs

/-! ### Separation -/

/-- Lemma 1 of the paper. -/
theorem separates_iff (g : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ)) :
    Separates g S ↔ (∀ x ∈ S, g x ≠ 0) ∧ (∃ x ∈ S, g x < 0) ∧ ∃ x ∈ S, 0 < g x := by
  constructor
  · rintro ⟨L₁, L₂, ⟨x, hx⟩, ⟨y, hy⟩, rfl, h1, h2⟩
    refine ⟨?_, ⟨x, Or.inl hx, h1 x hx⟩, y, Or.inr hy, h2 y hy⟩
    rintro z (hz | hz)
    · exact (h1 z hz).ne
    · exact (h2 z hz).ne'
  · rintro ⟨h0, ⟨x, hx, hx'⟩, y, hy, hy'⟩
    refine ⟨{z ∈ S | g z < 0}, {z ∈ S | 0 < g z}, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ?_,
      fun u hu => hu.2, fun u hu => hu.2⟩
    ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      rcases lt_or_gt_of_ne (h0 z hz) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩

/-- The pairs `(σ, τ)` of Theorem 10. -/
def StrPair (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (a₀ b₀ σ τ : ℝ) : Prop :=
  (σ, τ) ≠ (0, 0) ∧ σ • A + τ • B = 0 ∧
    Str (τ • A - σ • B) (τ • a - σ • b) (τ * a₀ - σ * b₀) (σ • a + τ • b) (σ * a₀ + τ * b₀)

theorem sq_pos_of_pair {σ τ : ℝ} (h : (σ, τ) ≠ (0, 0)) : 0 < σ ^ 2 + τ ^ 2 := by
  by_contra hcon
  apply h
  rw [Prod.mk.injEq]
  constructor <;> nlinarith [sq_nonneg σ, sq_nonneg τ]

/-- An opposite pair of values and no common zero give the structure. -/
theorem strPair_of_opp (hA : A.IsSymm) (hB : B.IsSymm)
    (h0 : ∀ x, ¬ (quad A a a₀ x = 0 ∧ quad B b b₀ x = 0)) {u v : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : quad A a a₀ v = -t * quad A a a₀ u) (hg : quad B b b₀ v = -t * quad B b b₀ u) :
    ∃ σ τ, StrPair A B a b a₀ b₀ σ τ := by
  set p := quad A a a₀ u with hp
  set q := quad B b b₀ u with hq
  have hN : 0 < p ^ 2 + q ^ 2 := sq_pos_of_pair fun h => by
    rw [Prod.mk.injEq] at h; exact h0 u h
  -- `P = q f - p g` vanishes at `u`, `v`, and `Q = p f + q g` has opposite signs there
  have hP : ∀ x, quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) x
      = q * quad A a a₀ x - p * quad B b b₀ x := quad_sub A B a b a₀ b₀ q p
  have hQ : ∀ x, quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) x
      = p * quad A a a₀ x + q * quad B b b₀ x := quad_comb A B a b a₀ b₀ p q
  have hnc : ∀ x, ¬ (quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) x = 0 ∧
      quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) x = 0) := by
    rintro x ⟨h1, h2⟩
    rw [hP] at h1
    rw [hQ] at h2
    refine h0 x ⟨?_, ?_⟩
    · have : (p ^ 2 + q ^ 2) * quad A a a₀ x = 0 := by linear_combination q * h1 + p * h2
      exact (mul_eq_zero.mp this).resolve_left hN.ne'
    · have : (p ^ 2 + q ^ 2) * quad B b b₀ x = 0 := by linear_combination q * h2 - p * h1
      exact (mul_eq_zero.mp this).resolve_left hN.ne'
  have hQu : 0 < quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) u := by
    rw [hQ, ← hp, ← hq]; nlinarith
  have hQv : quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) v < 0 := by
    rw [hQ, hf, hg]; nlinarith [mul_pos ht hN]
  have hPu : quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) u = 0 := by
    rw [hP, ← hp, ← hq]; ring
  have hPv : quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) v = 0 := by
    rw [hP, hf, hg]; ring
  obtain ⟨ζ, hE, hcase⟩ := core (symm_sub hA hB q p) (symm_comb hA hB p q) _ _ _ _ hnc
    hPu hPv hQu hQv
  set w := v - u with hw
  have hwE : w ⬝ᵥ ((p • A + q • B) *ᵥ w) = ζ * (w ⬝ᵥ ((q • A - p • B) *ᵥ w)) := by
    rw [hE, smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hwE
  -- both signs are covered by `(σ, τ) = ε (p - ζ q, q + ζ p)`
  have sgnCase : ∀ ε : ℝ, ε ≠ 0 →
      ε * (w ⬝ᵥ ((q • A - p • B) *ᵥ w)) < 0 →
      (∀ x, quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) x
        = ζ * quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) x →
        0 < ε * quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) x) →
      StrPair A B a b a₀ b₀ (ε * (p - ζ * q)) (ε * (q + ζ * p)) := by
    intro ε hε hneg hpos
    have h1 : ∀ x, 2 * (((ε * (p - ζ * q)) • a + (ε * (q + ζ * p)) • b) ⬝ᵥ x)
        + (ε * (p - ζ * q) * a₀ + ε * (q + ζ * p) * b₀)
        = ε * (quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) x
          - ζ * quad (q • A - p • B) (q • a - p • b) (q * a₀ - p * b₀) x) := by
      intro x
      have hz : (ε * (p - ζ * q)) • A + (ε * (q + ζ * p)) • B = 0 := by
        have : (ε * (p - ζ * q)) • A + (ε * (q + ζ * p)) • B
            = ε • ((p • A + q • B) - ζ • (q • A - p • B)) := by module
        rw [this, ← hE, sub_self, smul_zero]
      rw [← quad_zero_mat, ← hz, quad_comb, hP, hQ]
      ring
    refine ⟨?_, ?_, ?_, ?_, w, ?_⟩
    · intro h
      rw [Prod.mk.injEq] at h
      have e1 := (mul_eq_zero.mp h.1).resolve_left hε
      have e2 := (mul_eq_zero.mp h.2).resolve_left hε
      have : p ^ 2 + q ^ 2 = 0 := by linear_combination p * e1 + q * e2
      linarith
    · have : (ε * (p - ζ * q)) • A + (ε * (q + ζ * p)) • B
          = ε • ((p • A + q • B) - ζ • (q • A - p • B)) := by module
      rw [this, ← hE, sub_self, smul_zero]
    · intro hc
      have e1 := h1 u
      have e2 := h1 v
      rw [hc, hPu] at e1
      rw [hc, hPv] at e2
      simp only [zero_dotProduct] at e1 e2
      have : ε * (quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) u
          - quad (p • A + q • B) (p • a + q • b) (p * a₀ + q * b₀) v) = 0 := by
        linear_combination e2 - e1
      have := (mul_eq_zero.mp this).resolve_left hε
      linarith
    · intro x hx
      rw [h1] at hx
      have hx' := (mul_eq_zero.mp hx).resolve_left hε
      have h2 := hpos x (by linarith)
      rw [quad_sub]
      rw [hP, hQ] at hx'
      rw [hP] at h2
      have : ε * (q + ζ * p) * quad A a a₀ x - ε * (p - ζ * q) * quad B b b₀ x
          = (1 + ζ ^ 2) * (ε * (q * quad A a a₀ x - p * quad B b b₀ x)) := by
        linear_combination (ε * ζ) * hx'
      rw [this]
      positivity
    · simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hneg ⊢
      have : ε * (q + ζ * p) * (w ⬝ᵥ (A *ᵥ w)) - ε * (p - ζ * q) * (w ⬝ᵥ (B *ᵥ w))
          = (1 + ζ ^ 2) * (ε * (q * (w ⬝ᵥ (A *ᵥ w)) - p * (w ⬝ᵥ (B *ᵥ w)))) := by
        linear_combination (ε * ζ) * hwE
      rw [this]
      have : 0 < 1 + ζ ^ 2 := by positivity
      nlinarith
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, sgnCase 1 one_ne_zero (by linarith) fun x hx => by linarith [h2 x hx]⟩
  · exact ⟨_, _, sgnCase (-1) (by norm_num) (by linarith) fun x hx => by linarith [h2 x hx]⟩

theorem c3_opp (h : C3 (quad A a a₀) (quad B b b₀)) :
    (∀ x, ¬ (quad A a a₀ x = 0 ∧ quad B b b₀ x = 0)) ∧
      ∃ u v t, 0 < t ∧ quad A a a₀ v = -t * quad A a a₀ u ∧
        quad B b b₀ v = -t * quad B b b₀ u := by
  rcases h with h | h
  · obtain ⟨h0, ⟨x, hx, hx'⟩, y, hy, hy'⟩ := (separates_iff _ _).mp h
    refine ⟨fun z hz => h0 z hz.2 hz.1, y, x, -quad A a a₀ x / quad A a a₀ y,
      div_pos (by linarith) hy', ?_, ?_⟩
    · field_simp
    · rw [Set.mem_ofPred_eq] at hx hy; rw [hx, hy]; ring
  · obtain ⟨h0, ⟨x, hx, hx'⟩, y, hy, hy'⟩ := (separates_iff _ _).mp h
    refine ⟨fun z hz => h0 z hz.1 hz.2, y, x, -quad B b b₀ x / quad B b b₀ y,
      div_pos (by linarith) hy', ?_, ?_⟩
    · rw [Set.mem_ofPred_eq] at hx hy; rw [hx, hy]; ring
    · field_simp

theorem c3_of_strPair (hA : A.IsSymm) (hB : B.IsSymm) {σ τ : ℝ}
    (h : StrPair A B a b a₀ b₀ σ τ) : C3 (quad A a a₀) (quad B b b₀) := by
  obtain ⟨hne, hzero, hstr⟩ := h
  have hN := sq_pos_of_pair hne
  have hh : ∀ x, 2 * ((σ • a + τ • b) ⬝ᵥ x) + (σ * a₀ + τ * b₀)
      = σ * quad A a a₀ x + τ * quad B b b₀ x := by
    intro x
    rw [← quad_zero_mat, ← hzero, quad_comb]
  have hk : ∀ x, quad (τ • A - σ • B) (τ • a - σ • b) (τ * a₀ - σ * b₀) x
      = τ * quad A a a₀ x - σ * quad B b b₀ x := quad_sub A B a b a₀ b₀ τ σ
  have h0 : ∀ x, ¬ (quad A a a₀ x = 0 ∧ quad B b b₀ x = 0) := by
    rintro x ⟨h1, h2⟩
    have := hstr.2.1 x (by rw [hh, h1, h2]; ring)
    rw [hk, h1, h2] at this
    linarith
  have hsides := str_sides (symm_sub hA hB τ σ) hstr
  by_cases hτ : τ = 0
  · subst hτ
    have hσ : σ ≠ 0 := fun h => hne (by rw [h])
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hsides 0
    rw [hh, hk] at hx hy
    rw [hh] at hx' hy'
    have gx : quad B b b₀ x = 0 := by
      have : σ * quad B b b₀ x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hσ
    have gy : quad B b b₀ y = 0 := by
      have : σ * quad B b b₀ y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hσ
    left
    rw [separates_iff]
    refine ⟨fun z hz hz' => h0 z ⟨hz', hz⟩, ?_⟩
    rcases lt_or_gt_of_ne hσ with hs | hs
    · exact ⟨⟨x, gx, by nlinarith⟩, y, gy, by nlinarith⟩
    · refine ⟨⟨y, gy, ?_⟩, x, gx, ?_⟩
      · by_contra hc; push Not at hc; nlinarith
      · by_contra hc; push Not at hc; nlinarith
  · obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hsides (σ / τ)
    rw [hh, hk] at hx hy
    rw [hh] at hx' hy'
    have key : ∀ z, τ * quad A a a₀ z - σ * quad B b b₀ z
        + σ / τ * (σ * quad A a a₀ z + τ * quad B b b₀ z) = 0 → quad A a a₀ z = 0 := by
      intro z hz
      have : (σ ^ 2 + τ ^ 2) * quad A a a₀ z = 0 := by
        field_simp at hz
        linear_combination hz
      exact (mul_eq_zero.mp this).resolve_left hN.ne'
    have fx := key x hx
    have fy := key y hy
    rw [fx] at hx'
    rw [fy] at hy'
    right
    rw [separates_iff]
    refine ⟨fun z hz hz' => h0 z ⟨hz, hz'⟩, ?_⟩
    rcases lt_or_gt_of_ne hτ with hs | hs
    · exact ⟨⟨x, fx, by nlinarith⟩, y, fy, by nlinarith⟩
    · refine ⟨⟨y, fy, ?_⟩, x, fx, ?_⟩
      · by_contra hc; push Not at hc; nlinarith
      · by_contra hc; push Not at hc; nlinarith

/-- Theorem 10. -/
theorem c3_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    C3 (quad A a a₀) (quad B b b₀) ↔ C31 A B a b a₀ b₀ := by
  have h1 : C3 (quad A a a₀) (quad B b b₀) ↔ ∃ σ τ, StrPair A B a b a₀ b₀ σ τ := by
    constructor
    · intro h
      obtain ⟨h0, u, v, t, ht, hf, hg⟩ := c3_opp h
      exact strPair_of_opp hA hB h0 ht hf hg
    · rintro ⟨σ, τ, h⟩; exact c3_of_strPair hA hB h
  rw [h1]
  constructor
  · rintro ⟨σ, τ, hne, hz, hc, hstr⟩
    exact ⟨σ, τ, hne, hz, hc, (str_iff (symm_sub hA hB τ σ) hc).mp hstr⟩
  · rintro ⟨σ, τ, hne, hz, hc, hstr⟩
    exact ⟨σ, τ, hne, hz, hc, (str_iff (symm_sub hA hB τ σ) hc).mpr hstr⟩

/-! ### Theorem 5 -/

theorem exists_mul_of_dep {l m l' m' : ℝ} (h : (l, m) ≠ (0, 0)) (hd : l * m' = l' * m) :
    ∃ t, l' = t * l ∧ m' = t * m := by
  have hN := sq_pos_of_pair h
  refine ⟨(l' * l + m' * m) / (l ^ 2 + m ^ 2), ?_, ?_⟩
  · field_simp; linear_combination (-m) * hd
  · field_simp; linear_combination l * hd

theorem thm5 (hA : A.IsSymm) (hB : B.IsSymm) :
    (¬ ∃ x, quad A a a₀ x = 0 ∧ quad B b b₀ x = 0) ↔
      ExactlyOne (C1 (quad A a a₀) (quad B b b₀)) (C2 (quad A a a₀) (quad B b b₀))
        (C3 (quad A a a₀) (quad B b b₀)) := by
  have cf := quad_cont A a a₀
  have cg := quad_cont B b b₀
  set f := quad A a a₀ with hf
  set g := quad B b b₀ with hg
  constructor
  · intro hno
    have h0 : ∀ x, ¬ (f x = 0 ∧ g x = 0) := fun x hx => hno ⟨x, hx⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hopp : ∃ x y t, 0 < t ∧ f y = -t * f x ∧ g y = -t * g x
      · obtain ⟨x, y, t, ht, h1, h2⟩ := hopp
        obtain ⟨σ, τ, h⟩ := strPair_of_opp hA hB h0 ht h1 h2
        exact Or.inr (Or.inr (c3_of_strPair hA hB h))
      · obtain ⟨l, m, hlm, hnn⟩ := half cf cg h0 fun x y t ht h => hopp ⟨x, y, t, ht, h⟩
        have hN := sq_pos_of_pair hlm
        by_cases hpos : ∀ x, 0 < l * f x + m * g x
        · exact Or.inl ⟨l, m, hlm, hpos⟩
        push Not at hpos
        obtain ⟨z, hz⟩ := hpos
        have hz0 : l * f z + m * g z = 0 := le_antisymm hz (hnn z)
        have hsign := zero_set_sign (symm_comb hA hB l m) (q := l • a + m • b)
          (q₀ := l * a₀ + m * b₀) (fun x => by rw [quad_comb]; exact hnn x)
          (M := fun x => m * f x - l * g x) (by fun_prop) (by
            intro x hx hx'
            rw [quad_comb] at hx
            refine h0 x ⟨?_, ?_⟩
            · have : (l ^ 2 + m ^ 2) * f x = 0 := by linear_combination l * hx + m * hx'
              exact (mul_eq_zero.mp this).resolve_left hN.ne'
            · have : (l ^ 2 + m ^ 2) * g x = 0 := by linear_combination m * hx - l * hx'
              exact (mul_eq_zero.mp this).resolve_left hN.ne')
        simp only [quad_comb] at hsign
        by_cases huniq : ∀ l' m' : ℝ, (l', m') ≠ (0, 0) → (∀ x, 0 ≤ l' * f x + m' * g x) →
            ∃ t : ℝ, 0 < t ∧ l' = t * l ∧ m' = t * m
        · exact Or.inr (Or.inl ⟨l, m, hlm, hnn, ⟨z, hz0⟩, huniq, hsign⟩)
        left
        push Not at huniq
        obtain ⟨l', m', hlm', hnn', hnot⟩ := huniq
        by_cases hd : l * m' = l' * m
        · obtain ⟨t, ht1, ht2⟩ := exists_mul_of_dep hlm hd
          have ht : t < 0 := by
            rcases lt_trichotomy t 0 with h | h | h
            · exact h
            · exact absurd (by rw [ht1, ht2, h]; simp) hlm'
            · exact absurd ht2 (hnot t h ht1)
          have hall : ∀ x, l * f x + m * g x = 0 := by
            intro x
            have h1 := hnn' x
            rw [ht1, ht2] at h1
            have h2 := hnn x
            nlinarith
          rcases hsign with h | h
          · refine ⟨m, -l, ?_, fun x => by linarith [h x (hall x)]⟩
            intro h'; rw [Prod.mk.injEq] at h'
            exact hlm (by rw [h'.1, neg_eq_zero.mp h'.2])
          · refine ⟨-m, l, ?_, fun x => by linarith [h x (hall x)]⟩
            intro h'; rw [Prod.mk.injEq] at h'
            exact hlm (by rw [h'.2, neg_eq_zero.mp h'.1])
        · refine ⟨l + l', m + m', ?_, ?_⟩
          · intro h'; rw [Prod.mk.injEq] at h'
            apply hd
            linear_combination l * h'.2 - m * h'.1
          · intro x
            have h1 := hnn x
            have h2 := hnn' x
            rcases h1.lt_or_eq with h | h
            · linarith
            rcases h2.lt_or_eq with h3 | h3
            · linarith
            exfalso
            have hdet : l * m' - l' * m ≠ 0 := sub_ne_zero.mpr hd
            refine h0 x ⟨?_, ?_⟩
            · have : (l * m' - l' * m) * f x = 0 := by linear_combination m * h3 - m' * h
              exact (mul_eq_zero.mp this).resolve_left hdet
            · have : (l * m' - l' * m) * g x = 0 := by linear_combination l' * h - l * h3
              exact (mul_eq_zero.mp this).resolve_left hdet
    · rintro ⟨⟨l', m', hlm', hpos⟩, l, m, hlm, hnn, ⟨z, hz⟩, huniq, -⟩
      obtain ⟨t, ht, e1, e2⟩ := huniq l' m' hlm' fun x => (hpos x).le
      have := hpos z
      rw [e1, e2] at this
      have h2 : t * l * f z + t * m * g z = 0 := by linear_combination t * hz
      linarith
    · rintro ⟨⟨l, m, hlm, hpos⟩, h3⟩
      obtain ⟨-, u, v, t, ht, e1, e2⟩ := c3_opp h3
      have h1 := hpos u
      have h2 := hpos v
      rw [← hf] at e1
      rw [← hg] at e2
      rw [e1, e2] at h2
      nlinarith
    · rintro ⟨⟨l, m, hlm, hnn, -, -, hsign⟩, h3⟩
      obtain ⟨-, u, v, t, ht, e1, e2⟩ := c3_opp h3
      rw [← hf] at e1
      rw [← hg] at e2
      have h1 := hnn u
      have h2 := hnn v
      have e3 : l * f v + m * g v = -t * (l * f u + m * g u) := by rw [e1, e2]; ring
      have e4 : m * f v - l * g v = -t * (m * f u - l * g u) := by rw [e1, e2]; ring
      have hu0 : l * f u + m * g u = 0 := by nlinarith
      have hv0 : l * f v + m * g v = 0 := by rw [e3, hu0]; ring
      rcases hsign with h | h
      · have h5 := h u hu0
        have h6 := h v hv0
        nlinarith
      · have h5 := h u hu0
        have h6 := h v hv0
        nlinarith
  · rintro ⟨h | h | h, -⟩ ⟨x, hx1, hx2⟩
    · obtain ⟨l, m, -, hpos⟩ := h
      have := hpos x
      rw [hx1, hx2] at this
      linarith
    · obtain ⟨l, m, -, -, -, -, hsign⟩ := h
      rcases hsign with h | h
      · have := h x (by rw [hx1, hx2]; ring)
        rw [hx1, hx2] at this; linarith
      · have := h x (by rw [hx1, hx2]; ring)
        rw [hx1, hx2] at this; linarith
    · exact (c3_opp h).1 x ⟨hx1, hx2⟩

end Assembly

end QQ

namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

section Finsler

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ} {a₀ b₀ : ℝ}

theorem quad_const (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (c₀ r : ℝ) (x : Fin n → ℝ) :
    quad C c (c₀ - r) x = quad C c c₀ x - r := by
  unfold quad; ring

theorem f3_core (hA : A.IsSymm) (hB : B.IsSymm)
    (h0 : ∀ x, ¬ (quad A a a₀ x ≤ 0 ∧ quad B b b₀ x = 0)) {u v : Fin n → ℝ}
    (hu : 0 < quad B b b₀ u) (hv : quad B b b₀ v < 0)
    (hr : quad A a a₀ u * (-quad B b b₀ v) + quad A a a₀ v * quad B b b₀ u ≤ 0) :
    B = 0 ∧ Str A a a₀ b b₀ := by
  have hden : 0 < quad B b b₀ u - quad B b b₀ v := by linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ * (quad B b b₀ u - quad B b b₀ v)
      = quad A a a₀ u - quad A a a₀ v := ⟨_, div_mul_cancel₀ _ hden.ne'⟩
  obtain ⟨r, hr0, hrle⟩ : ∃ r : ℝ, r * (quad B b b₀ u - quad B b b₀ v)
      = quad A a a₀ u * (-quad B b b₀ v) + quad A a a₀ v * quad B b b₀ u ∧ r ≤ 0 :=
    ⟨_, div_mul_cancel₀ _ hden.ne', div_nonpos_of_nonpos_of_nonneg hr hden.le⟩
  set C := (1 : ℝ) • A - ζ • B with hC
  set c := (1 : ℝ) • a - ζ • b with hc
  set c₀ := (1 : ℝ) * a₀ - ζ * b₀ - r with hc0
  have hCs : C.IsSymm := symm_sub hA hB 1 ζ
  have hF : ∀ x, quad C c c₀ x = quad A a a₀ x - ζ * quad B b b₀ x - r := by
    intro x
    rw [hC, hc, hc0, quad_const, quad_sub]
    ring
  have hpos : ∀ x, quad B b b₀ x = 0 → 0 < quad C c c₀ x := by
    intro x hx
    have : 0 < quad A a a₀ x := by
      by_contra hcon
      exact h0 x ⟨not_lt.mp hcon, hx⟩
    rw [hF, hx]
    linarith
  have hFu : quad C c c₀ u = 0 := by
    rw [hF]
    apply mul_right_cancel₀ hden.ne'
    linear_combination (-(quad B b b₀ u)) * hζ - hr0
  have hFv : quad C c c₀ v = 0 := by
    rw [hF]
    apply mul_right_cancel₀ hden.ne'
    linear_combination (-(quad B b b₀ v)) * hζ - hr0
  obtain ⟨ζ', hBC, -⟩ := core hCs hB c b c₀ b₀
    (fun x hx => by have := hpos x hx.2; rw [hx.1] at this; exact lt_irrefl _ this) hFu hFv hu hv
  set d := v - u with hd
  have huv : u + (1 : ℝ) • d = v := by rw [hd]; simp
  have hvu : ∀ s : ℝ, v + s • d = u + (1 + s) • d := by intro s; rw [← huv]; module
  set α := d ⬝ᵥ (C *ᵥ d) with hα
  have hline : ∀ s : ℝ, quad C c c₀ (u + s • d) = α * (s * (s - 1)) := by
    intro s
    have h1 := quad_line hCs c c₀ u d 1
    rw [huv, hFv, hFu, ← hα] at h1
    rw [quad_line hCs, hFu, ← hα]
    linear_combination (-s) * h1
  have hBd : d ⬝ᵥ (B *ᵥ d) = ζ' * α := by
    rw [hBC, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hαneg : α < 0 := by
    have hcont : ContinuousOn (fun s : ℝ => quad B b b₀ (u + s • d)) (Set.Icc 0 1) :=
      ((quad_cont B b b₀).comp (by fun_prop)).continuousOn
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by show quad B b b₀ (u + (1 : ℝ) • d) ≤ 0; rw [huv]; exact hv.le, by simpa using hu.le⟩)
    have h1 := hpos _ hs0
    rw [hline] at h1
    have : s * (s - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith [hs.2])
    by_contra hcon
    push Not at hcon
    nlinarith
  have hζ' : ζ' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne (mul_ne_zero hne hαneg.ne) with h | h
    · obtain ⟨s, hs, e⟩ := quad_zero_neg (β := 2 * ((B *ᵥ u + b) ⬝ᵥ d)) h hu
      have h1 := hpos (u + s • d) (by rw [quad_line hB, hBd]; exact e)
      rw [hline] at h1
      nlinarith [mul_pos_of_neg_of_neg hs (show s - 1 < 0 by linarith)]
    · obtain ⟨s, hs, e⟩ := quad_zero_pos (β := -(2 * ((B *ᵥ v + b) ⬝ᵥ d)))
        (neg_lt_zero.mpr h) (neg_pos.mpr hv)
      have h1 := hpos (v + s • d) (by rw [quad_line hB, hBd]; linarith)
      rw [hvu, hline] at h1
      nlinarith [mul_pos (show 0 < 1 + s by linarith) hs]
  have hB0 : B = 0 := by rw [hBC, hζ', zero_smul]
  refine ⟨hB0, ?_, ?_, d, ?_⟩
  · intro hb0
    have h1 : ∀ x, quad B b b₀ x = b₀ := by
      intro x; rw [hB0, quad_zero_mat, hb0]; simp
    rw [h1] at hu hv
    linarith
  · intro x hx
    by_contra hcon
    exact h0 x ⟨not_lt.mp hcon, by rw [hB0, quad_zero_mat]; exact hx⟩
  · have : C = A := by rw [hC, hB0]; simp
    rw [this] at hα
    rw [← hα]; exact hαneg

theorem f3_iff_str (hA : A.IsSymm) (hB : B.IsSymm) :
    F3 (quad A a a₀) (quad B b b₀) ↔ B = 0 ∧ Str A a a₀ b b₀ := by
  unfold F3
  rw [separates_iff]
  constructor
  · rintro ⟨h0, ⟨x, hx, hx'⟩, y, hy, hy'⟩
    rw [Set.mem_ofPred_eq] at hx hy
    refine f3_core hA hB (fun z hz => h0 z hz.1 hz.2) hy' hx' ?_
    have h1 : quad A a a₀ y * (-quad B b b₀ x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hy (by linarith)
    have h2 : quad A a a₀ x * quad B b b₀ y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hy'.le
    linarith
  · rintro ⟨rfl, hstr⟩
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := str_sides hA hstr 0
    simp only [quad_zero_mat]
    refine ⟨fun z hz hz' => ?_, ⟨y, ?_, hy'⟩, x, ?_, hx'⟩
    · exact absurd (hstr.2.1 z hz') (not_lt.mpr hz)
    · rw [Set.mem_ofPred_eq]; linarith
    · rw [Set.mem_ofPred_eq]; linarith

/-- Theorem 9. -/
theorem f3_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    F3 (quad A a a₀) (quad B b b₀) ↔ F31 A B a b a₀ b₀ := by
  rw [f3_iff_str hA hB]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (str_iff hA h2).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (str_iff hA h2).mpr h3⟩

theorem thm6 (hA : A.IsSymm) (hB : B.IsSymm) (hp : ∃ x, 0 < quad B b b₀ x)
    (hq : ∃ x, quad B b b₀ x < 0) :
    (¬ ∃ x, quad A a a₀ x ≤ 0 ∧ quad B b b₀ x = 0) ↔
      ExactlyOne (F1 (quad A a a₀) (quad B b b₀)) (F2 (quad A a a₀) (quad B b b₀))
        (F3 (quad A a a₀) (quad B b b₀)) := by
  have cg := quad_cont B b b₀
  set f := quad A a a₀ with hf
  set g := quad B b b₀ with hg
  constructor
  · intro hno
    have h0 : ∀ x, ¬ (f x ≤ 0 ∧ g x = 0) := fun x hx => hno ⟨x, hx⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hcross : ∃ x y, 0 < g x ∧ g y < 0 ∧ f x * (-g y) + f y * g x < 0
      · obtain ⟨x, y, hx, hy, h⟩ := hcross
        exact Or.inr (Or.inr ((f3_iff_str hA hB).mpr (f3_core hA hB h0 hx hy h.le)))
      · push Not at hcross
        obtain ⟨p, hp⟩ := hp
        obtain ⟨q, hq⟩ := hq
        obtain ⟨ξ, h1, h2⟩ := exists_between_of_forall_le
          (s := {r | ∃ x, 0 < g x ∧ r = -f x / g x}) (t := {r | ∃ y, g y < 0 ∧ r = -f y / g y})
          ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩ (by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
            rw [le_div_iff_of_neg hy, div_mul_eq_mul_div, le_div_iff₀ hx]
            linarith [hcross x y hx hy])
        have hnn : ∀ x, 0 ≤ f x + ξ * g x := by
          intro x
          rcases lt_trichotomy (g x) 0 with h | h | h
          · have := h2 ⟨x, h, rfl⟩
            rw [le_div_iff_of_neg h] at this
            linarith
          · have : 0 < f x := by
              by_contra hc; exact h0 x ⟨not_lt.mp hc, h⟩
            rw [h]; linarith
          · have := h1 ⟨x, h, rfl⟩
            rw [div_le_iff₀ h] at this
            linarith
        by_cases hpos : ∀ x, 0 < f x + ξ * g x
        · exact Or.inl ⟨ξ, hpos⟩
        push Not at hpos
        obtain ⟨z, hz⟩ := hpos
        have hz0 : f z + ξ * g z = 0 := le_antisymm hz (hnn z)
        by_cases huniq : ∀ ξ' : ℝ, (∀ x, 0 ≤ f x + ξ' * g x) → ξ' = ξ
        · have hsign := zero_set_sign (symm_comb hA hB 1 ξ) (q := (1 : ℝ) • a + ξ • b)
            (q₀ := 1 * a₀ + ξ * b₀)
            (fun x => by rw [quad_comb, one_mul]; exact hnn x) (M := g) cg (by
              intro x hx hx'
              rw [quad_comb, one_mul, ← hg, hx'] at hx
              exact h0 x ⟨by rw [hf]; linarith, hx'⟩)
          simp only [quad_comb] at hsign
          simp only [one_mul] at hsign
          exact Or.inr (Or.inl ⟨ξ, hnn, ⟨z, hz0⟩, huniq, hsign⟩)
        · left
          push Not at huniq
          obtain ⟨ξ', hnn', hne⟩ := huniq
          refine ⟨(ξ + ξ') / 2, fun x => ?_⟩
          have h1 := hnn x
          have h2 := hnn' x
          rcases h1.lt_or_eq with h | h
          · linarith
          rcases h2.lt_or_eq with h3 | h3
          · linarith
          exfalso
          have h4 : (ξ' - ξ) * g x = 0 := by linear_combination h - h3
          have h5 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne)
          exact h0 x ⟨by rw [h5] at h; linarith, h5⟩
    · rintro ⟨⟨ξ', hpos⟩, ξ, hnn, ⟨z, hz⟩, huniq, -⟩
      have := huniq ξ' fun x => (hpos x).le
      have h1 := hpos z
      rw [this] at h1
      linarith
    · rintro ⟨⟨ξ, hpos⟩, h3⟩
      obtain ⟨-, ⟨x, hx, hx'⟩, y, hy, hy'⟩ := (separates_iff _ _).mp h3
      rw [Set.mem_ofPred_eq] at hx hy
      have h1 := hpos x
      have h2 := hpos y
      rcases le_or_gt 0 ξ with h | h
      · nlinarith
      · nlinarith
    · rintro ⟨⟨ξ, hnn, -, -, hsign⟩, h3⟩
      obtain ⟨-, ⟨x, hx, hx'⟩, y, hy, hy'⟩ := (separates_iff _ _).mp h3
      rw [Set.mem_ofPred_eq] at hx hy
      have h1 := hnn x
      have h2 := hnn y
      have hx0 : 0 ≤ -ξ := by
        by_contra hc
        push Not at hc
        nlinarith
      have hy0 : 0 ≤ ξ := by
        by_contra hc
        push Not at hc
        nlinarith
      have hξ : ξ = 0 := by linarith
      rw [hξ] at h1 h2 hsign
      have ex : f x + 0 * g x = 0 := by linarith
      have ey : f y + 0 * g y = 0 := by linarith
      rcases hsign with h | h
      · linarith [h x ex]
      · linarith [h y ey]
  · rintro ⟨h | h | h, -⟩ ⟨x, hx1, hx2⟩
    · obtain ⟨ξ, hpos⟩ := h
      have := hpos x
      rw [hx2] at this
      linarith
    · obtain ⟨ξ, hnn, -, -, hsign⟩ := h
      have h1 := hnn x
      rw [hx2] at h1
      have ex : f x + ξ * g x = 0 := by rw [hx2]; linarith
      rcases hsign with h | h
      · linarith [h x ex]
      · linarith [h x ex]
    · exact ((separates_iff _ _).mp h).1 x hx1 hx2

end Finsler

/-! ### Pencils -/

section Pencil

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ} {a₀ b₀ : ℝ}

theorem bord_symm (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) : (bord A a a₀).IsSymm := by
  unfold bord
  apply IsSymm.fromBlocks hA
  · ext i j; simp
  · ext i j; simp

theorem bord_form (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (a₀ : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Sum.elim x (fun _ : Unit => t) ⬝ᵥ (bord A a a₀ *ᵥ Sum.elim x (fun _ : Unit => t))
      = x ⬝ᵥ (A *ᵥ x) + 2 * t * (a ⬝ᵥ x) + a₀ * t ^ 2 := by
  unfold bord
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have e1 : replicateCol Unit a *ᵥ (fun _ : Unit => t) = t • a := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  have e2 : replicateRow Unit a *ᵥ x = fun _ => a ⬝ᵥ x := by
    ext i; simp [mulVec, dotProduct]
  have e3 : (of fun _ _ : Unit => a₀) *ᵥ (fun _ : Unit => t) = fun _ => a₀ * t := by
    ext i; simp [mulVec, dotProduct]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [e1, e2, e3, dotProduct_add, dotProduct_smul, dotProduct_comm x a]
  simp [dotProduct]
  ring

theorem bord_psd (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) :
    (bord A a a₀).PosSemidef ↔ ∀ x, 0 ≤ quad A a a₀ x := by
  rw [psd_iff (bord_symm hA a a₀)]
  constructor
  · intro h x
    have := h (Sum.elim x fun _ => 1)
    rw [bord_form] at this
    unfold quad
    linarith
  · intro h z
    have hz : z = Sum.elim (fun i => z (Sum.inl i)) (fun _ : Unit => z (Sum.inr ())) := by
      ext i; rcases i with i | i <;> rfl
    rw [hz, bord_form]
    set x := fun i => z (Sum.inl i)
    set t := z (Sum.inr ())
    by_cases ht : t = 0
    · rw [ht]
      have := form_nonneg hA h x
      linarith
    · have h1 := h (t⁻¹ • x)
      unfold quad at h1
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
      have h2 := mul_nonneg (sq_nonneg t) h1
      have e : t ^ 2 * (t⁻¹ * (t⁻¹ * (x ⬝ᵥ (A *ᵥ x))) + 2 * (t⁻¹ * (a ⬝ᵥ x)) + a₀)
          = x ⬝ᵥ (A *ᵥ x) + 2 * t * (a ⬝ᵥ x) + a₀ * t ^ 2 := by
        field_simp
      rw [e] at h2
      exact h2

theorem bord_comb (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (a₀ b₀ l m : ℝ) :
    l • bord A a a₀ + m • bord B b b₀
      = bord (l • A + m • B) (l • a + m • b) (l * a₀ + m * b₀) := by
  unfold bord
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem mem_pencil₂ (hA : A.IsSymm) (hB : B.IsSymm) (p : ℝ × ℝ) :
    p ∈ pencil₂ A B a b a₀ b₀ ↔ ∀ x, 0 ≤ p.1 * quad A a a₀ x + p.2 * quad B b b₀ x := by
  unfold pencil₂
  rw [Set.mem_ofPred_eq, bord_comb, bord_psd (symm_comb hA hB _ _)]
  simp only [quad_comb]

theorem mem_pencil₁ (hA : A.IsSymm) (hB : B.IsSymm) (ξ : ℝ) :
    ξ ∈ pencil₁ A B a b a₀ b₀ ↔ ∀ x, 0 ≤ quad A a a₀ x + ξ * quad B b b₀ x := by
  unfold pencil₁
  have h := bord_comb A B a b a₀ b₀ 1 ξ
  rw [one_smul] at h
  rw [Set.mem_ofPred_eq, h, bord_psd (symm_comb hA hB _ _)]
  simp only [quad_comb]
  simp only [one_mul]

theorem relint_extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {p q : E}
    (hp : p ∈ intrinsicInterior ℝ K) (hq : q ∈ K) : ∃ ε : ℝ, 0 < ε ∧ p + ε • (p - q) ∈ K := by
  obtain ⟨y, hy, hyp⟩ := mem_intrinsicInterior.mp hp
  have hq' : q ∈ affineSpan ℝ K := subset_affineSpan ℝ K hq
  have hp' : p ∈ affineSpan ℝ K := hyp ▸ y.2
  set γ : ℝ → affineSpan ℝ K := fun s =>
    ⟨AffineMap.lineMap p q (-s), AffineMap.lineMap_mem _ hp' hq'⟩ with hγ
  have hγc : Continuous γ := by
    apply Continuous.subtype_mk
    exact AffineMap.lineMap_continuous.comp continuous_neg
  have h0 : γ 0 = y := by
    apply Subtype.ext
    simp [hγ, hyp]
  have hn : γ ⁻¹' (interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))) ∈ nhds (0 : ℝ) :=
    hγc.continuousAt.preimage_mem_nhds (by rw [h0]; exact isOpen_interior.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have h1 : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have h1' : γ (ε / 2) ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := hball h1
  have h2' : γ (ε / 2) ∈ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := interior_subset h1'
  have h2 : (γ (ε / 2) : E) ∈ K := h2'
  refine ⟨ε / 2, by linarith, ?_⟩
  have : (γ (ε / 2) : E) = p + (ε / 2) • (p - q) := by
    simp only [hγ, AffineMap.lineMap_apply_module']
    module
  rwa [this] at h2

theorem pencil₂_convex (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ (pencil₂ A B a b a₀ b₀) := by
  intro p hp q hq s t hs ht _
  rw [mem_pencil₂ hA hB] at hp hq ⊢
  intro x
  have h1 := mul_nonneg hs (hp x)
  have h2 := mul_nonneg ht (hq x)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

theorem pencil₁_convex (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ (pencil₁ A B a b a₀ b₀) := by
  intro p hp q hq s t hs ht hst
  rw [mem_pencil₁ hA hB] at hp hq ⊢
  intro x
  have h1 := mul_nonneg hs (hp x)
  have h2 := mul_nonneg ht (hq x)
  have h3 : (s + t) * quad A a a₀ x = quad A a a₀ x := by rw [hst, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Theorem 13. -/
theorem c1_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    C1 (quad A a a₀) (quad B b b₀) ↔ C11 A B a b a₀ b₀ := by
  constructor
  · rintro ⟨l, m, hlm, hpos⟩
    have hq : (l, m) ∈ pencil₂ A B a b a₀ b₀ :=
      (mem_pencil₂ hA hB _).mpr fun x => (hpos x).le
    refine ⟨fun h => hlm (by rw [h] at hq; exact hq), fun p hp => ?_⟩
    rw [posTest_iff (symm_comb hA hB _ _)]
    intro x
    rw [quad_comb]
    obtain ⟨ε, hε, hmem⟩ := relint_extend hp hq
    have h1 := (mem_pencil₂ hA hB _).mp hmem x
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at h1
    have h2 := mul_pos hε (hpos x)
    have h3 : 0 < (1 + ε) * (p.1 * quad A a a₀ x + p.2 * quad B b b₀ x) := by linarith
    exact (mul_pos_iff_of_pos_left (by linarith)).mp h3
  · rintro ⟨-, h⟩
    have h0 : ((0, 0) : ℝ × ℝ) ∈ pencil₂ A B a b a₀ b₀ :=
      (mem_pencil₂ hA hB _).mpr fun x => by simp
    obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior (pencil₂_convex hA hB) ⟨_, h0⟩
    have h1 := (posTest_iff (symm_comb hA hB _ _) _ _).mp (h p hp)
    simp only [quad_comb] at h1
    refine ⟨p.1, p.2, ?_, h1⟩
    intro h2
    rw [Prod.mk.injEq] at h2
    have := h1 0
    rw [h2.1, h2.2] at this
    simp at this

/-- Theorem 14. -/
theorem f1_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    F1 (quad A a a₀) (quad B b b₀) ↔ F11 A B a b a₀ b₀ := by
  have hcomb : ∀ ξ x, quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) x
      = quad A a a₀ x + ξ * quad B b b₀ x := by
    intro ξ x
    have := quad_comb A B a b a₀ b₀ 1 ξ x
    simpa only [one_smul, one_mul] using this
  have hsym : ∀ ξ : ℝ, (A + ξ • B).IsSymm := fun ξ => hA.add (hB.smul ξ)
  constructor
  · rintro ⟨ξ₀, hpos⟩
    have hq : ξ₀ ∈ pencil₁ A B a b a₀ b₀ := (mem_pencil₁ hA hB _).mpr fun x => (hpos x).le
    refine ⟨⟨_, hq⟩, fun ξ hξ => ?_⟩
    rw [posTest_iff (hsym ξ)]
    intro x
    rw [hcomb]
    obtain ⟨ε, hε, hmem⟩ := relint_extend hξ hq
    have h1 := (mem_pencil₁ hA hB _).mp hmem x
    simp only [smul_eq_mul] at h1
    have h2 := mul_pos hε (hpos x)
    have h3 : 0 < (1 + ε) * (quad A a a₀ x + ξ * quad B b b₀ x) := by linarith
    exact (mul_pos_iff_of_pos_left (by linarith)).mp h3
  · rintro ⟨hne, h⟩
    obtain ⟨ξ, hξ⟩ := Set.Nonempty.intrinsicInterior (pencil₁_convex hA hB) hne
    have h1 := (posTest_iff (hsym ξ) _ _).mp (h ξ hξ)
    simp only [hcomb] at h1
    exact ⟨ξ, h1⟩

/-- The set of zeros of a nonnegative quadratic function, and the sign test on it. -/
theorem sign_on_zeros {Q M : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hM : M.IsSymm)
    {q r : Fin n → ℝ} {q₀ r₀ : ℝ} (hnn : ∀ x, 0 ≤ quad Q q q₀ x) {u : Fin n → ℝ}
    (hu : quad Q q q₀ u = 0) {k : ℕ} {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : Set.range U.mulVec = {y | Q *ᵥ y = 0}) :
    PosTestOn M r r₀ u U ↔ ∀ x, quad Q q q₀ x = 0 → 0 < quad M r r₀ x := by
  rw [posTestOn_iff hM]
  constructor
  · intro h x hx
    have h1 : Q *ᵥ (x - u) = 0 := (zero_iff hQ hnn hu _).mp (by simpa using hx)
    have h2 : x - u ∈ Set.range U.mulVec := by rw [hU]; exact h1
    obtain ⟨y, hy⟩ := h2
    have hy' : U *ᵥ y = x - u := hy
    have := h y
    rwa [hy', add_sub_cancel] at this
  · intro h y
    apply h
    rw [zero_iff hQ hnn hu]
    have : U *ᵥ y ∈ Set.range U.mulVec := ⟨y, rfl⟩
    rw [hU] at this
    exact this

theorem value_at {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {q u : Fin n → ℝ} (q₀ : ℝ)
    (hu : Q *ᵥ u = -q) : quad Q q q₀ u = q ⬝ᵥ u + q₀ := by
  rw [quad_min hQ q₀ hu]; simp

theorem exists_ker (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Set.range U.mulVec = {y | Q *ᵥ y = 0} := by
  obtain ⟨U, hU⟩ := exists_span (LinearMap.ker Q.mulVecLin)
  exact ⟨U, by rw [hU]; ext y; simp⟩

/-- The strict Finsler question when `g ≥ 0`. -/
theorem finsler_nonneg (hA : A.IsSymm) (hB : B.IsSymm) (hnn : ∀ x, 0 ≤ quad B b b₀ x) :
    (¬ ∃ x, quad A a a₀ x ≤ 0 ∧ quad B b b₀ x = 0) ↔
      ∀ u, B *ᵥ u = -b → b ⬝ᵥ u + b₀ = 0 →
        ∀ (k : ℕ) (U : Matrix (Fin n) (Fin k) ℝ), Set.range U.mulVec = {y | B *ᵥ y = 0} →
          PosTestOn A a a₀ u U := by
  constructor
  · intro h u h1 h2 k U hU
    rw [sign_on_zeros hB hA hnn (by rw [value_at hB b₀ h1]; exact h2) hU]
    intro x hx
    by_contra hc
    exact h ⟨x, not_lt.mp hc, hx⟩
  · rintro h ⟨x, hx1, hx2⟩
    have h1 := grad_zero hB hnn hx2
    obtain ⟨U, hU⟩ := exists_ker B
    have h2 := h x h1 (by rw [← value_at hB b₀ h1]; exact hx2) n U hU
    rw [sign_on_zeros hB hA hnn hx2 hU] at h2
    exact absurd (h2 x hx2) (not_lt.mpr hx1)

/-- Theorem 11. -/
theorem c2_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    C2 (quad A a a₀) (quad B b b₀) ↔ C21 A B a b a₀ b₀ := by
  have hM1 : ∀ l m x, quad (m • A - l • B) (m • a - l • b) (m * a₀ - l * b₀) x
      = m * quad A a a₀ x - l * quad B b b₀ x := fun l m x => quad_sub A B a b a₀ b₀ m l x
  have hM2 : ∀ l m x, quad (l • B - m • A) (l • b - m • a) (l * b₀ - m * a₀) x
      = l * quad B b b₀ x - m * quad A a a₀ x := fun l m x => quad_sub B A b a b₀ a₀ l m x
  constructor
  · rintro ⟨l, m, hlm, hnn, ⟨u, hu⟩, huniq, hsign⟩
    have hQ := symm_comb hA hB l m
    have hnn' : ∀ x, 0 ≤ quad (l • A + m • B) (l • a + m • b) (l * a₀ + m * b₀) x := by
      intro x; rw [quad_comb]; exact hnn x
    have hu' : quad (l • A + m • B) (l • a + m • b) (l * a₀ + m * b₀) u = 0 := by
      rw [quad_comb]; exact hu
    have hgrad := grad_zero hQ hnn' hu'
    refine ⟨l, m, hlm, ?_, u, hgrad, by rw [← value_at hQ _ hgrad]; exact hu', ?_⟩
    · ext p
      rw [mem_pencil₂ hA hB]
      constructor
      · intro hp
        by_cases hp0 : p = (0, 0)
        · exact ⟨0, le_rfl, by rw [hp0]; simp⟩
        · obtain ⟨t, ht, e1, e2⟩ := huniq p.1 p.2 hp0 hp
          exact ⟨t, ht.le, Prod.ext e1 e2⟩
      · rintro ⟨t, ht, rfl⟩ x
        have := mul_nonneg ht (hnn x)
        simp only
        linarith
    · obtain ⟨U, hU⟩ := exists_ker (l • A + m • B)
      refine ⟨n, U, hU, ?_⟩
      rcases hsign with h | h
      · left
        rw [sign_on_zeros hQ (symm_sub hA hB m l) hnn' hu' hU]
        intro x hx
        rw [quad_comb] at hx
        rw [hM1]; exact h x hx
      · right
        rw [sign_on_zeros hQ (symm_sub hB hA l m) hnn' hu' hU]
        intro x hx
        rw [quad_comb] at hx
        rw [hM2]; linarith [h x hx]
  · rintro ⟨l, m, hlm, hpen, u, hgrad, hval, k, U, hU, htest⟩
    have hQ := symm_comb hA hB l m
    have hmem : (l, m) ∈ pencil₂ A B a b a₀ b₀ := by
      rw [hpen]; exact ⟨1, zero_le_one, by simp⟩
    have hnn := (mem_pencil₂ hA hB _).mp hmem
    simp only at hnn
    have hnn' : ∀ x, 0 ≤ quad (l • A + m • B) (l • a + m • b) (l * a₀ + m * b₀) x := by
      intro x; rw [quad_comb]; exact hnn x
    have hu' : quad (l • A + m • B) (l • a + m • b) (l * a₀ + m * b₀) u = 0 := by
      rw [value_at hQ _ hgrad]; exact hval
    refine ⟨l, m, hlm, hnn, ⟨u, by rw [← quad_comb]; exact hu'⟩, ?_, ?_⟩
    · intro l' m' hne hnn2
      have : (l', m') ∈ pencil₂ A B a b a₀ b₀ := (mem_pencil₂ hA hB _).mpr hnn2
      rw [hpen] at this
      obtain ⟨t, ht, e⟩ := this
      rw [Prod.mk.injEq] at e
      refine ⟨t, lt_of_le_of_ne ht ?_, e.1, e.2⟩
      rintro rfl
      exact hne (by rw [e.1, e.2]; simp)
    · rcases htest with h | h
      · left
        rw [sign_on_zeros hQ (symm_sub hA hB m l) hnn' hu' hU] at h
        intro x hx
        have := h x (by rw [quad_comb]; exact hx)
        rwa [hM1] at this
      · right
        rw [sign_on_zeros hQ (symm_sub hB hA l m) hnn' hu' hU] at h
        intro x hx
        have := h x (by rw [quad_comb]; exact hx)
        rw [hM2] at this
        linarith

/-- Theorem 12. -/
theorem f2_iff (hA : A.IsSymm) (hB : B.IsSymm) :
    F2 (quad A a a₀) (quad B b b₀) ↔ F21 A B a b a₀ b₀ := by
  have hcomb : ∀ ξ x, quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) x
      = quad A a a₀ x + ξ * quad B b b₀ x := by
    intro ξ x
    have := quad_comb A B a b a₀ b₀ 1 ξ x
    simpa only [one_smul, one_mul] using this
  have hsym : ∀ ξ : ℝ, (A + ξ • B).IsSymm := fun ξ => hA.add (hB.smul ξ)
  constructor
  · rintro ⟨ξ, hnn, ⟨u, hu⟩, huniq, hsign⟩
    have hnn' : ∀ x, 0 ≤ quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) x := by
      intro x; rw [hcomb]; exact hnn x
    have hu' : quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) u = 0 := by rw [hcomb]; exact hu
    have hgrad := grad_zero (hsym ξ) hnn' hu'
    refine ⟨ξ, ?_, u, hgrad, by rw [← value_at (hsym ξ) _ hgrad]; exact hu', ?_⟩
    · ext ξ'
      rw [mem_pencil₁ hA hB, Set.mem_singleton_iff]
      exact ⟨huniq ξ', fun h => by rw [h]; exact hnn⟩
    · obtain ⟨U, hU⟩ := exists_ker (A + ξ • B)
      refine ⟨n, U, hU, ?_⟩
      rcases hsign with h | h
      · left
        rw [sign_on_zeros (hsym ξ) hB hnn' hu' hU]
        intro x hx
        rw [hcomb] at hx
        exact h x hx
      · right
        rw [sign_on_zeros (hsym ξ) hB.neg hnn' hu' hU]
        intro x hx
        rw [hcomb] at hx
        rw [quad_neg]; linarith [h x hx]
  · rintro ⟨ξ, hpen, u, hgrad, hval, k, U, hU, htest⟩
    have hmem : ξ ∈ pencil₁ A B a b a₀ b₀ := by rw [hpen]; rfl
    have hnn := (mem_pencil₁ hA hB _).mp hmem
    have hnn' : ∀ x, 0 ≤ quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) x := by
      intro x; rw [hcomb]; exact hnn x
    have hu' : quad (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀) u = 0 := by
      rw [value_at (hsym ξ) _ hgrad]; exact hval
    refine ⟨ξ, hnn, ⟨u, by rw [← hcomb]; exact hu'⟩, ?_, ?_⟩
    · intro ξ' h
      have : ξ' ∈ pencil₁ A B a b a₀ b₀ := (mem_pencil₁ hA hB _).mpr h
      rw [hpen] at this
      exact this
    · rcases htest with h | h
      · left
        rw [sign_on_zeros (hsym ξ) hB hnn' hu' hU] at h
        intro x hx
        exact h x (by rw [hcomb]; exact hx)
      · right
        rw [sign_on_zeros (hsym ξ) hB.neg hnn' hu' hU] at h
        intro x hx
        have := h x (by rw [hcomb]; exact hx)
        rw [quad_neg] at this
        linarith

end Pencil

end QQ


namespace QQ

open Matrix OMA.S_arxiv_2608_30571_c2

section Rule

theorem psd_ker {m : Type} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosSemidef) {y : m → ℝ}
    (hy : y ⬝ᵥ (A *ᵥ y) = 0) : A *ᵥ y = 0 := by
  have hs := symm_of_psd hA
  have h1 : ∀ x, quad A 0 0 x = x ⬝ᵥ (A *ᵥ x) := by intro x; unfold quad; simp
  have := grad_zero hs (a := 0) (a₀ := 0) (fun x => by rw [h1]; exact (psd_iff hs).mp hA x)
    (u := y) (by rw [h1]; exact hy)
  simpa using this

/-! #### The determinant of a pencil without common kernel -/

open Polynomial in
/-- The matrix `H + X K` over the polynomials. -/
noncomputable def polyMat {k : ℕ} (H K : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ[X] :=
  of fun i j => C (H i j) + X * C (K i j)

open Polynomial in
theorem eval_polyMat {k : ℕ} (H K : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    (polyMat H K).det.eval t = (H + t • K).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [polyMat]
  ring

open Polynomial in
theorem polyMat_det_ne {k : ℕ} {H K : Matrix (Fin k) (Fin k) ℝ} (hH : H.PosSemidef) (hK : K.IsSymm)
    (hker : ∀ x, H *ᵥ x = 0 → K *ᵥ x = 0 → x = 0) : (polyMat H K).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  set x : ℕ → Fin k → ℝ := fun i j => (v j).coeff i with hx
  have h0 : H *ᵥ x 0 = 0 := by
    ext i
    have h1 := congrArg (fun p => coeff p 0) (congrFun hMv i)
    simpa [polyMat, mulVec, dotProduct, add_mul, mul_assoc, finset_sum_coeff, hx] using h1
  have hsucc : ∀ d, H *ᵥ x (d + 1) + K *ᵥ x d = 0 := by
    intro d
    ext i
    have h1 := congrArg (fun p => coeff p (d + 1)) (congrFun hMv i)
    simpa [polyMat, mulVec, dotProduct, add_mul, mul_assoc, finset_sum_coeff, hx,
      Finset.sum_add_distrib] using h1
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    ext j i
    exact congrFun (hcon i) j
  classical
  set i₀ := Nat.find hex with hi
  have hne : x i₀ ≠ 0 := Nat.find_spec hex
  have hHa : H *ᵥ x i₀ = 0 := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · rw [h]; exact h0
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have h1 : x d = 0 := by
        by_contra hc
        exact Nat.find_min hex (m := d) (by omega) hc
      have h2 := hsucc d
      rw [h1, mulVec_zero, add_zero] at h2
      rw [hd]; exact h2
  have h1 := hsucc i₀
  have h2 := hsucc (i₀ + 1)
  have hHs := symm_of_psd hH
  have e1 : x (i₀ + 1) ⬝ᵥ (H *ᵥ x (i₀ + 1)) = 0 := by
    have a1 := congrArg (fun z => x (i₀ + 1) ⬝ᵥ z) h1
    have a2 := congrArg (fun z => x i₀ ⬝ᵥ z) h2
    simp only [dotProduct_add, dotProduct_zero] at a1 a2
    rw [symm_dot hHs, hHa, dotProduct_zero, zero_add] at a2
    rw [symm_dot hK, a2, add_zero] at a1
    exact a1
  have e2 := psd_ker hH e1
  rw [e2, zero_add] at h1
  exact hne (hker _ hHa h1)

theorem roots_finite {k : ℕ} {H K : Matrix (Fin k) (Fin k) ℝ} (hH : H.PosSemidef) (hK : K.IsSymm)
    (hker : ∀ x, H *ᵥ x = 0 → K *ᵥ x = 0 → x = 0) : {t : ℝ | (H + t • K).det = 0}.Finite := by
  have h := Polynomial.finite_setOf_isRoot (polyMat_det_ne hH hK hker)
  refine h.subset fun t ht => ?_
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_polyMat]
  exact ht

theorem circle_finite {k : ℕ} {P Q : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hker : ∀ x, P *ᵥ x = 0 → Q *ᵥ x = 0 → x = 0) {l m : ℝ} (hlm : (l, m) ≠ (0, 0))
    (hpsd : (l • P + m • Q).PosSemidef) :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ (p.1 • P + p.2 • Q).det = 0}.Finite := by
  have hN := sq_pos_of_pair hlm
  set N := l ^ 2 + m ^ 2 with hNdef
  set H := l • P + m • Q with hH
  set K := l • Q - m • P with hK
  have hKs : K.IsSymm := symm_sub hQ hP l m
  have e1 : N • P = l • H - m • K := by rw [hNdef, hH, hK]; module
  have e2 : N • Q = m • H + l • K := by rw [hNdef, hH, hK]; module
  have hker' : ∀ x, H *ᵥ x = 0 → K *ᵥ x = 0 → x = 0 := by
    intro x h1 h2
    apply hker x
    · have := congrArg (fun M => M *ᵥ x) e1
      simp only [smul_mulVec, sub_mulVec, h1, h2, smul_zero, sub_zero] at this
      exact (smul_eq_zero.mp this).resolve_left hN.ne'
    · have := congrArg (fun M => M *ᵥ x) e2
      simp only [smul_mulVec, add_mulVec, h1, h2, smul_zero, add_zero] at this
      exact (smul_eq_zero.mp this).resolve_left hN.ne'
  have hroots := roots_finite hpsd hKs hker'
  -- coordinates with respect to `H`, `K`
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => ((l * q.1 - m * q.2) / N, (m * q.1 + l * q.2) / N) with hφ
  set R := {t : ℝ | (H + t • K).det = 0} with hR
  have hfin : (φ '' ((fun z : ℝ × ℝ => (z.2 * √(N / (1 + z.1 ^ 2)),
      z.1 * (z.2 * √(N / (1 + z.1 ^ 2))))) '' (R ×ˢ {1, -1}) ∪
      {((0 : ℝ), √N), ((0 : ℝ), -√N)})).Finite :=
    (((hroots.prod (Set.toFinite _)).image _).union (Set.toFinite _)).image _
  refine hfin.subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hdet⟩
  simp only at hxy hdet
  set α := x * l + y * m with hα
  set β := y * l - x * m with hβ
  have hab : α ^ 2 + β ^ 2 = N := by
    rw [hα, hβ, hNdef]; linear_combination (l ^ 2 + m ^ 2) * hxy
  refine ⟨(α, β), ?_, ?_⟩
  · by_cases h0 : α = 0
    · right
      have hb : β ^ 2 = √N ^ 2 := by rw [Real.sq_sqrt hN.le, ← hab, h0]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h | h
      · left; rw [h0, h]
      · right; rw [h0, h]; rfl
    · left
      have hcomb : α • (H + (β / α) • K) = N • (x • P + y • Q) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ h0, hα, hβ, hNdef, hH, hK]
        module
      have hr : (H + (β / α) • K).det = 0 := by
        have h1 := congrArg det hcomb
        rw [det_smul, det_smul, hdet, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ h0)
      have hsq : N / (1 + (β / α) ^ 2) = α ^ 2 := by
        rw [← hab]
        have : 0 < α ^ 2 := by positivity
        field_simp
      rcases lt_or_gt_of_ne h0 with h | h
      · refine ⟨(β / α, -1), ⟨hr, by simp⟩, ?_⟩
        simp only
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg h]
        ext
        · simp
        · simp only; field_simp
      · refine ⟨(β / α, 1), ⟨hr, by simp⟩, ?_⟩
        simp only
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos h]
        ext
        · simp
        · simp only; field_simp
  · simp only [hφ, hα, hβ]
    ext
    · simp only
      rw [div_eq_iff hN.ne', hNdef]; ring
    · simp only
      rw [div_eq_iff hN.ne', hNdef]; ring

/-! #### Reduction to the complement of the common kernel -/

variable {m : Type} [Fintype m] [DecidableEq m] {F G : Matrix m m ℝ} {k : ℕ}
  {S : Matrix m (Fin k) ℝ}

theorem exists_reduces (F G : Matrix m m ℝ) :
    ∃ (k : ℕ) (S : Matrix m (Fin k) ℝ), Reduces F G S := by
  let W : Submodule ℝ (m → ℝ) :=
    { carrier := {z | ∀ y, F *ᵥ y = 0 → G *ᵥ y = 0 → z ⬝ᵥ y = 0}
      add_mem' := fun {u v} hu hv y h1 h2 => by rw [add_dotProduct, hu y h1 h2, hv y h1 h2, add_zero]
      zero_mem' := fun y _ _ => zero_dotProduct y
      smul_mem' := fun c {u} hu y h1 h2 => by rw [smul_dotProduct, hu y h1 h2, smul_zero] }
  let e := (Module.finBasis ℝ W).equivFun.symm
  refine ⟨_, LinearMap.toMatrix' (W.subtype ∘ₗ e.toLinearMap), ?_, ?_⟩
  · intro x y hxy
    simp only [LinearMap.toMatrix'_mulVec] at hxy
    exact e.injective (Subtype.ext hxy)
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.toMatrix'_mulVec]
      exact (e x).2
    · intro hz
      refine ⟨e.symm ⟨z, hz⟩, ?_⟩
      simp [LinearMap.toMatrix'_mulVec]

theorem reduced_form (M : Matrix m m ℝ) (S : Matrix m (Fin k) ℝ) (y : Fin k → ℝ) :
    y ⬝ᵥ ((Sᵀ * M * S) *ᵥ y) = (S *ᵥ y) ⬝ᵥ (M *ᵥ (S *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem symm_red {M : Matrix m m ℝ} (hM : M.IsSymm) (S : Matrix m (Fin k) ℝ) :
    (Sᵀ * M * S).IsSymm := by
  unfold IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- Every vector splits into a part in the range of `S` and a common null vector. -/
theorem split (hF : F.IsSymm) (hG : G.IsSymm) (hS : Reduces F G S) (z : m → ℝ) :
    ∃ y r, z = S *ᵥ y + r ∧ F *ᵥ r = 0 ∧ G *ᵥ r = 0 := by
  obtain ⟨hinj, hrange⟩ := hS
  have hT : IsUnit (Sᵀ * S).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h
    have h1 : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = 0 := by
      have := congrArg (fun w => v ⬝ᵥ w) hv0
      simp only [dotProduct_zero] at this
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
      exact this
    have h2 := dotProduct_self_eq_zero.mp h1
    exact hv (hinj (by rw [h2]; exact (mulVec_zero S).symm))
  set y := (Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ z) with hy
  set r := z - S *ᵥ y with hr
  have h1 : Sᵀ *ᵥ r = 0 := by
    rw [hr, mulVec_sub, mulVec_mulVec, hy, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec,
      sub_self]
  have h2 : ∀ w ∈ Set.range S.mulVec, w ⬝ᵥ r = 0 := by
    rintro _ ⟨w, rfl⟩
    change (S *ᵥ w) ⬝ᵥ r = 0
    rw [← vecMul_transpose, ← dotProduct_mulVec, h1, dotProduct_zero]
  have h3 : ∀ M : Matrix m m ℝ, M.IsSymm → (∀ w, F *ᵥ w = 0 → G *ᵥ w = 0 → M *ᵥ w = 0) →
      M *ᵥ r = 0 := by
    intro M hM hker
    apply dotProduct_self_eq_zero.mp
    have h4 : M *ᵥ (M *ᵥ r) ∈ Set.range S.mulVec := by
      rw [hrange]
      intro w hw1 hw2
      rw [dotProduct_comm, symm_dot hM, hker w hw1 hw2, dotProduct_zero]
    have h5 := h2 _ h4
    rw [dotProduct_comm, symm_dot hM] at h5
    exact h5
  exact ⟨y, r, by rw [hr]; abel, h3 F hF fun w h _ => h, h3 G hG fun w _ h => h⟩

theorem red_ker (hF : F.IsSymm) (hG : G.IsSymm) (hS : Reduces F G S) (y : Fin k → ℝ)
    (h1 : (Sᵀ * F * S) *ᵥ y = 0) (h2 : (Sᵀ * G * S) *ᵥ y = 0) : y = 0 := by
  have key : ∀ M : Matrix m m ℝ, M.IsSymm → (∀ w, F *ᵥ w = 0 → G *ᵥ w = 0 → M *ᵥ w = 0) →
      (Sᵀ * M * S) *ᵥ y = 0 → M *ᵥ (S *ᵥ y) = 0 := by
    intro M hM hker h
    apply dotProduct_self_eq_zero.mp
    obtain ⟨u, r, hu, hr1, hr2⟩ := split hF hG hS (M *ᵥ (S *ᵥ y))
    have h3 := congrArg (fun v => (M *ᵥ (S *ᵥ y)) ⬝ᵥ v) hu
    rw [h3, dotProduct_add, dotProduct_comm _ r, symm_dot hM r, hker r hr1 hr2,
      dotProduct_zero, add_zero, dotProduct_comm, ← vecMul_transpose S u, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, h, dotProduct_zero]
  have e1 := key F hF (fun w h _ => h) h1
  have e2 := key G hG (fun w _ h => h) h2
  have h3 : S *ᵥ y ∈ Set.range S.mulVec := ⟨y, rfl⟩
  rw [hS.2] at h3
  have h4 := dotProduct_self_eq_zero.mp (h3 _ e1 e2)
  exact hS.1 (by rw [h4]; exact (mulVec_zero S).symm)

theorem psd_red (hF : F.IsSymm) (hG : G.IsSymm) (hS : Reduces F G S) {M : Matrix m m ℝ}
    (hM : M.IsSymm) (hker : ∀ w, F *ᵥ w = 0 → G *ᵥ w = 0 → M *ᵥ w = 0) :
    M.PosSemidef ↔ (Sᵀ * M * S).PosSemidef := by
  rw [psd_iff hM, psd_iff (symm_red hM S)]
  constructor
  · intro h y; rw [reduced_form]; exact h _
  · intro h z
    obtain ⟨y, r, rfl, h1, h2⟩ := split hF hG hS z
    have h3 := hker r h1 h2
    have := h y
    rw [reduced_form] at this
    rw [mulVec_add, h3, add_zero, add_dotProduct, symm_dot hM r, h3, dotProduct_zero, add_zero]
    exact this

/-- The boundary of the positive semidefinite set of an affine family of matrices. -/
theorem frontier_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hF : F.IsSymm) (hG : G.IsSymm) (hS : Reduces F G S) (M : E → Matrix m m ℝ)
    (hMs : ∀ p, (M p).IsSymm) (hMc : Continuous M)
    (hMa : ∀ p q (s : ℝ), M (p + s • (q - p)) = M p + s • (M q - M p))
    (hker : ∀ p w, F *ᵥ w = 0 → G *ᵥ w = 0 → M p *ᵥ w = 0)
    (hker' : ∀ w, (∀ p, M p *ᵥ w = 0) → F *ᵥ w = 0 ∧ G *ᵥ w = 0)
    (hclosed : IsClosed {p | (M p).PosSemidef}) :
    frontier {p | (M p).PosSemidef} = {p | (M p).PosSemidef ∧ (Sᵀ * M p * S).det = 0} := by
  rw [hclosed.frontier_eq]
  ext p
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  constructor
  · intro hint
    by_contra hdet
    apply hint
    have hpd : (Sᵀ * M p * S).PosDef :=
      ((psd_red hF hG hS (hMs p) (hker p)).mp hp).posDef_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hpos : ∀ y : Fin k → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((Sᵀ * M p * S) *ᵥ y) := by
      intro y hy
      simpa using hpd.dotProduct_mulVec_pos hy
    have hcont : Continuous fun z : E × (Fin k → ℝ) => z.2 ⬝ᵥ ((Sᵀ * M z.1 * S) *ᵥ z.2) := by
      have h1 : Continuous fun z : E × (Fin k → ℝ) => Sᵀ * M z.1 * S :=
        (continuous_const.matrix_mul (hMc.comp continuous_fst)).matrix_mul continuous_const
      exact continuous_snd.dotProduct (h1.matrix_mulVec continuous_snd)
    have hev := (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
      (x₀ := p) (P := fun q y => 0 < y ⬝ᵥ ((Sᵀ * M q * S) *ᵥ y)) (by
        intro y hy
        have hy0 : y ≠ 0 := by
          rintro rfl
          simp at hy
        exact hcont.continuousAt.eventually_const_lt (hpos y hy0))
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hev] with q hq
    rw [psd_red hF hG hS (hMs q) (hker q), psd_iff (symm_red (hMs q) S)]
    intro y
    by_cases hy : y = 0
    · rw [hy]; simp
    · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have h1 := hq (‖y‖⁻¹ • y) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
      have h2 : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
      exact ((mul_pos_iff_of_pos_left h2).mp ((mul_pos_iff_of_pos_left h2).mp h1)).le
  · intro hdet hint
    obtain ⟨y, hy, hy0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    apply hy
    set w := S *ᵥ y with hw
    have hw0 : w ⬝ᵥ (M p *ᵥ w) = 0 := by rw [hw, ← reduced_form, hy0, dotProduct_zero]
    have hall : ∀ q, M q *ᵥ w = 0 := by
      intro q
      have hc : Continuous fun s : ℝ => p + s • (q - p) := by fun_prop
      have hn : (fun s : ℝ => p + s • (q - p)) ⁻¹' {p | (M p).PosSemidef} ∈ nhds (0 : ℝ) :=
        hc.continuousAt.preimage_mem_nhds (by
          rw [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.mp hint)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
      have hp1 : (M (p + (ε / 2) • (q - p))).PosSemidef := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      have hp2 : (M (p + (-(ε / 2)) • (q - p))).PosSemidef := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
      have g1 := (psd_iff (hMs _)).mp hp1 w
      have g2 := (psd_iff (hMs _)).mp hp2 w
      rw [hMa] at g1 g2
      simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_sub, smul_eq_mul, hw0] at g1 g2
      have g3 : w ⬝ᵥ (M (p + (ε / 2) • (q - p)) *ᵥ w) = 0 := by
        rw [hMa]
        simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
          dotProduct_sub, smul_eq_mul, hw0]
        linarith
      have g4 := psd_ker hp1 g3
      have g5 := psd_ker hp hw0
      rw [hMa, add_mulVec, smul_mulVec, sub_mulVec, g5, zero_add, sub_zero] at g4
      exact (smul_eq_zero.mp g4).resolve_left (by positivity)
    obtain ⟨h1, h2⟩ := hker' w hall
    exact red_ker hF hG hS y (by rw [← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_zero])
      (by rw [← mulVec_mulVec, ← mulVec_mulVec, h2, mulVec_zero])

end Rule

/-- Section 7 of the paper. -/
theorem pencilRule {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) : PencilRule A B a b a₀ b₀ := by
  have hF := bord_symm hA a a₀
  have hG := bord_symm hB b b₀
  have hc2 : IsClosed (pencil₂ A B a b a₀ b₀) := by
    have : pencil₂ A B a b a₀ b₀
        = ⋂ x, {p : ℝ × ℝ | 0 ≤ p.1 * quad A a a₀ x + p.2 * quad B b b₀ x} := by
      ext p; rw [mem_pencil₂ hA hB, Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  have hc1 : IsClosed (pencil₁ A B a b a₀ b₀) := by
    have : pencil₁ A B a b a₀ b₀
        = ⋂ x, {ξ : ℝ | 0 ≤ quad A a a₀ x + ξ * quad B b b₀ x} := by
      ext p; rw [mem_pencil₁ hA hB, Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  refine ⟨⟨hc2, pencil₂_convex hA hB⟩, ⟨hc1, pencil₁_convex hA hB⟩, exists_reduces _ _, ?_⟩
  intro k S hS
  set F := bord A a a₀ with hFd
  set G := bord B b b₀ with hGd
  have hkerS := red_ker hF hG hS
  have er2 : ∀ l m : ℝ, Sᵀ * (l • F + m • G) * S = l • (Sᵀ * F * S) + m • (Sᵀ * G * S) := by
    intro l m
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have er1 : ∀ ξ : ℝ, Sᵀ * (F + ξ • G) * S = Sᵀ * F * S + ξ • (Sᵀ * G * S) := by
    intro ξ
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine frontier_family hF hG hS (fun p : ℝ × ℝ => p.1 • F + p.2 • G)
      (fun p => symm_comb hF hG _ _) (by fun_prop) ?_ ?_ ?_ hc2
    · intro p q s
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      module
    · intro p w h1 h2
      simp only [add_mulVec, smul_mulVec, h1, h2, smul_zero, add_zero]
    · intro w h
      exact ⟨by simpa using h (1, 0), by simpa using h (0, 1)⟩
  · intro hne
    have h0 : ((0, 0) : ℝ × ℝ) ∈ pencil₂ A B a b a₀ b₀ :=
      (mem_pencil₂ hA hB _).mpr fun x => by simp
    obtain ⟨p, hp, hp0⟩ : ∃ p ∈ pencil₂ A B a b a₀ b₀, p ≠ (0, 0) := by
      by_contra hcon
      push Not at hcon
      exact hne (Set.eq_singleton_iff_unique_mem.mpr ⟨h0, hcon⟩)
    simp only [er2]
    refine circle_finite (symm_red hF S) (symm_red hG S) hkerS (l := p.1) (m := p.2) hp0 ?_
    rw [← er2]
    refine (psd_red hF hG hS (symm_comb hF hG _ _) ?_).mp hp
    intro w h1 h2
    simp only [add_mulVec, smul_mulVec, h1, h2, smul_zero, add_zero]
  · refine frontier_family hF hG hS (fun ξ : ℝ => F + ξ • G)
      (fun ξ => hF.add (hG.smul ξ)) (by fun_prop) ?_ ?_ ?_ hc1
    · intro p q s
      simp only [smul_eq_mul]
      module
    · intro p w h1 h2
      simp only [add_mulVec, smul_mulVec, h1, h2, smul_zero, add_zero]
    · intro w h
      have h1 : F *ᵥ w = 0 := by simpa using h 0
      have h2 := h 1
      rw [one_smul, add_mulVec, h1, zero_add] at h2
      exact ⟨h1, h2⟩
  · rintro ⟨ξ₀, hξ₀⟩
    have hsym : (F + ξ₀ • G).IsSymm := hF.add (hG.smul ξ₀)
    have hpsd : (Sᵀ * (F + ξ₀ • G) * S).PosSemidef := by
      refine (psd_red hF hG hS hsym ?_).mp hξ₀
      intro w h1 h2
      simp only [add_mulVec, smul_mulVec, h1, h2, smul_zero, add_zero]
    have h1 := roots_finite hpsd (symm_red hG S) (by
      intro x hx1 hx2
      refine hkerS x ?_ hx2
      rw [er1, add_mulVec, smul_mulVec, hx2, smul_zero, add_zero] at hx1
      exact hx1)
    refine (h1.image fun t => ξ₀ + t).subset fun ξ hξ => ⟨ξ - ξ₀, ?_, by ring⟩
    rw [Set.mem_ofPred_eq] at hξ ⊢
    rw [← hξ, er1, er1]
    congr 1
    module

end QQ

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571_c2.main := by
  intro n A B a b a₀ b₀ hA hB
  exact ⟨QQ.thm5 hA hB, QQ.thm6 hA hB, QQ.c1_iff hA hB, QQ.c2_iff hA hB, QQ.c3_iff hA hB,
    QQ.f1_iff hA hB, QQ.f2_iff hA hB, QQ.f3_iff hA hB,
    QQ.pencilRule hA hB a b a₀ b₀, QQ.finsler_nonneg hA hB,
    fun k u U => QQ.posTestOn_iff hA a a₀ u U⟩
