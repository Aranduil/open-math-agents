import OMAReductions.R_arxiv_2603_24915_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open Matrix
open scoped Classical
noncomputable section

namespace MatrixOrbits

abbrev M (K : Type) := Matrix (Fin 2) (Fin 2) K
variable {K : Type} [Field K]

def D (d : K) : M K := !![1,0;0,d]

lemma pivot (X : M K) (h : X 0 0 ≠ 0) :
    ∃ A B : M K, A.det = 1 ∧ B.det = 1 ∧ A * X * B = D X.det := by
  let A : M K := !![(X 0 0)⁻¹,0;-X 1 0,X 0 0]
  let B : M K := !![1,-(X 0 0)⁻¹ * X 0 1;0,1]
  refine ⟨A,B,by simp [A,det_fin_two,h],by simp [B,det_fin_two],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,B,D,det_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> (try field_simp) <;> ring

lemma rotate (X : M K) (h : X ≠ 0) :
    ∃ A B : M K, A.det = 1 ∧ B.det = 1 ∧ (A * X * B) 0 0 ≠ 0 := by
  let R : M K := !![0,1;-1,0]
  let S : M K := !![0,-1;1,0]
  have hr : R.det = 1 := by simp [R,det_fin_two]
  have hs : S.det = 1 := by simp [S,det_fin_two]
  by_cases p : X 0 0 = 0
  · by_cases q : X 0 1 = 0
    · by_cases r : X 1 0 = 0
      · have s : X 1 1 ≠ 0 := by
          intro he
          apply h
          ext i j
          fin_cases i <;> fin_cases j <;> simp [p,q,r,he]
        exact ⟨R,S,hr,hs,by simpa [R,S,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using s⟩
      · exact ⟨R,1,hr,det_one,by simpa [R,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using r⟩
    · exact ⟨1,S,det_one,hs,by simpa [S,Matrix.mul_apply,Fin.sum_univ_two] using q⟩
  · exact ⟨1,1,det_one,det_one,by simpa using p⟩

end MatrixOrbits

open MatrixOrbits

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H4_R1_H1_R1.H4 := by
  intro ℓ hp
  let : Fact ℓ.Prime := ⟨hp⟩
  let reps : Finset (M (ZMod ℓ)) := Finset.univ.image D
  refine ⟨insert 0 reps, ?_, ?_⟩
  · apply (Finset.card_insert_le _ _).trans
    have : reps.card ≤ ℓ := by simpa [ZMod.card] using
      (Finset.card_image_le (s := Finset.univ) (f := (D : ZMod ℓ → M (ZMod ℓ))))
    exact Nat.add_le_add_right this 1
  intro X
  by_cases h : X = 0
  · exact ⟨0,by simp,1,1,det_one,det_one,by simp [h]⟩
  obtain ⟨R,S,hr,hs,hn⟩ := rotate X h
  obtain ⟨A,B,ha,hb,he⟩ := pivot (R * X * S) hn
  refine ⟨D ((R * X * S).det), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    A*R,S*B,by simp [det_mul,ha,hr],by simp [det_mul,hs,hb],?_⟩
  simpa only [mul_assoc] using he
