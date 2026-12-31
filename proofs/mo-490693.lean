import OMAStatements.S_mo_490693
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

open OMA.S_mo_490693

namespace OMA.P_mo_490693

lemma entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (i j : Fin n) :
    (Matrix.diagonal d * X * Matrix.diagonal (fun k => (d k)⁻¹)) i j =
      (d i * (d j)⁻¹) * X i j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]

end OMA.P_mo_490693

open OMA.P_mo_490693

theorem OMA.solution : type_of% @OMA.S_mo_490693.main := by
  intro n X htri hX
  constructor
  · intro hinv
    have hex : ∃ i j, X i j ≠ 0 := by
      by_contra h
      apply hX
      ext i j
      exact not_not.mp (fun hij => h ⟨i, j, hij⟩)
    obtain ⟨a, b, hab⟩ := hex
    have hba : b < a := lt_of_not_ge (fun h => hab (htri a b h))
    refine ⟨a, b, hba, hab, ?_⟩
    intro i j hdiff
    by_contra hij
    have hji : j < i := lt_of_not_ge (fun h => hij (htri i j h))
    have member (k : Fin n) (hk : k = a ∨ k = b) : i = k ∨ j = k := by
      by_contra h
      have hi : i ≠ k := fun e => h (Or.inl e)
      have hj : j ≠ k := fun e => h (Or.inr e)
      let d : Fin n → ℂ := fun t => if t = k then -1 else 1
      have hd (t : Fin n) : d t ≠ 0 := by
        dsimp [d]
        split <;> norm_num
      obtain ⟨lam, hlam⟩ := hinv d hd
      have weight (u v : Fin n) (huv : X u v ≠ 0) : d u * (d v)⁻¹ = lam := by
        apply mul_right_cancel₀ huv
        rw [← entry]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M u v) hlam
      have h₁ := weight a b hab
      have h₂ := weight i j hij
      have heq := h₁.trans h₂.symm
      rcases hk with rfl | rfl
      · norm_num [d, hi, hj, hba.ne] at heq
      · norm_num [d, hi, hj, hba.ne.symm] at heq
    have ha := member a (Or.inl rfl)
    have hb := member b (Or.inr rfl)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  · rintro ⟨a, b, _, _, hzero⟩ d _
    refine ⟨d a * (d b)⁻¹, ?_⟩
    ext i j
    rw [entry]
    change (d i * (d j)⁻¹) * X i j = (d a * (d b)⁻¹) * X i j
    by_cases hi : i = a
    · by_cases hj : j = b
      · subst i
        subst j
        rfl
      · simp [hzero i j (Or.inr hj)]
    · simp [hzero i j (Or.inl hi)]
