import OMAStatements.S_mo_315866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315866.main := by
  constructor
  · intro x hx
    simp [OMA.S_mo_315866.cubicGrad, funext_iff, Fin.forall_fin_succ] at hx ⊢
    obtain ⟨h0 | h0, h1, h⟩ := hx <;> simp [h0] at h1 <;> simp [*]
  · let φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
      .pi ![.proj 0, .proj 1, -(.proj 1), .proj 2, 0]
    have hE (v : Fin 3 → ℂ) :
        OMA.S_mo_315866.cubicThreefold (φ v) = v 0 ^ 2 * v 1 + v 2 ^ 3 := by
      simp [OMA.S_mo_315866.cubicThreefold, φ]
      ring
    refine ⟨φ ![0, 1, 0], φ, fun h => one_ne_zero (α := ℂ) (congrFun h 1), (hE _).trans (by simp),
      fun v w h => ?_, ⟨_, rfl⟩, fun v => ?_, ?_⟩
    · ext i
      fin_cases i
      exacts [congrFun h 0, congrFun h 1, congrFun h 3]
    · simp [Fin.sum_univ_five, OMA.S_mo_315866.cubicGrad, φ]
    · rintro ⟨L₁, L₂, L₃, hL⟩
      have hF v := (hE v).symm.trans (hL v)
      have key (L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (h : ∀ v, L v = 0 → v 0 ^ 2 * v 1 + v 2 ^ 3 = 0) :
          L (Pi.single 0 1) = 0 := by
        have := h (L (Pi.single 0 1) • Pi.single 2 1 - L (Pi.single 2 1) • Pi.single 0 1)
          (by simp [mul_comm])
        simpa using this
      have h := hF (Pi.single 0 1 + Pi.single 1 1)
      simp [key L₁ fun v h => by simp [hF, h], key L₂ fun v h => by simp [hF, h],
        key L₃ fun v h => by simp [hF, h], ← hF] at h
