import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
-- The companion matrix sends the first basis vector to the second.
-- Its square on the same vector determines the trace and determinant.
open Matrix
open scoped Classical MatrixGroups

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1.H3 := by
  intro G _ S u ℓ hl e inj act good a realize d hd
  have : Fact ℓ.Prime := ⟨hl⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![0, -d; 1, 1]
  let g := GeneralLinearGroup.mkOfDetNeZero A (by simpa [A,det_fin_two] using hd)
  obtain ⟨σ,hσ⟩ := act g
  have action (v) : u σ (e v) = e (A *ᵥ v) := hσ v
  let x : Fin 2 → ZMod ℓ := ![1,0]
  have order : ℓ • e x = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul, map_zero]
  obtain ⟨p,hp,rel⟩ := realize _ order σ
  rw [action, action, ← map_zsmul, ← map_add, ← map_zsmul] at rel
  have eq := inj rel
  rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), ← Int.cast_smul_eq_zsmul (ZMod ℓ),
    Int.cast_natCast] at eq
  have ax : A *ᵥ x = ![0,1] := by
    ext i
    fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have ay : A *ᵥ ![0,1] = ![-d,1] := by
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  rw [ax, ay] at eq
  have r := congrFun eq 0
  have t := congrFun eq 1
  simp [x] at r t
  refine ⟨p,hp,?_,?_⟩
  · linear_combination r
  · exact t.symm
