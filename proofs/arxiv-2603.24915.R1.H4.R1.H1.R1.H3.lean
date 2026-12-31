import OMAReductions.R_arxiv_2603_24915_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open Matrix
open scoped Classical
noncomputable section

namespace Intertwining
variable {K : Type} [Field K]
abbrev M (K : Type) := Matrix (Fin 2) (Fin 2) K
def syl (A B X : M K) := A * X + X * B - A.trace • X

lemma quadratic (A : M K) : A * A = A.trace • A - A.det • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two,trace_fin_two] <;> ring

lemma match_syl (A B : M K) (hd : A.det = B.det) (ht : A.trace = B.trace) (X : M K) :
    A * syl A B X = syl A B X * B := by
  unfold syl
  rw [mul_sub,mul_add,sub_mul,add_mul,← mul_assoc,← mul_assoc,
    mul_assoc X B B,quadratic A,quadratic B,sub_mul,mul_sub,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,one_mul,mul_one,hd,ht]
  abel

lemma injection (A B : M K) (hd : A.det = B.det) (ht : A.trace = B.trace) :
    ∃ f : (Fin 2 → K) → M K, Function.Injective f ∧ ∀ w, A * f w = f w * B := by
  by_cases a : ∃ i j, i ≠ j ∧ A i j ≠ 0
  · obtain ⟨i,j,h,n⟩ := a
    let X := fun w : Fin 2 → K => Matrix.of (fun r k : Fin 2 => if r = j then w k else 0)
    refine ⟨fun w => syl A B (X w), ?_, fun _ => match_syl A B hd ht _⟩
    intro v w e
    funext k
    apply mul_left_cancel₀ n
    have eq := congrArg (fun Y : M K => Y i k) e
    simpa [syl,X,Matrix.mul_apply,h] using eq
  push Not at a
  by_cases b : ∃ i j, i ≠ j ∧ B i j ≠ 0
  · obtain ⟨i,j,h,n⟩ := b
    let X := fun w : Fin 2 → K => Matrix.of (fun k r : Fin 2 => if r = i then w k else 0)
    refine ⟨fun w => syl A B (X w), ?_, fun _ => match_syl A B hd ht _⟩
    intro v w e
    funext k
    apply mul_right_cancel₀ n
    have eq := congrArg (fun Y : M K => Y k j) e
    simpa [syl,X,Matrix.mul_apply,Ne.symm h] using eq
  push Not at b
  have a0 := a 0 1 (by decide)
  have a1 := a 1 0 (by decide)
  have b0 := b 0 1 (by decide)
  have b1 := b 1 0 (by decide)
  simp only [det_fin_two,a0,a1,b0,b1,zero_mul,sub_zero] at hd
  simp only [trace_fin_two] at ht
  have e : (A 0 0 - B 0 0) * (A 0 0 - B 1 1) = 0 := by
    linear_combination A 0 0 * ht - hd
  rcases mul_eq_zero.mp e with e|e
  · have p := sub_eq_zero.mp e
    have q : A 1 1 = B 1 1 := by rw [p] at ht; exact add_left_cancel ht
    refine ⟨fun w => !![w 0,0;0,w 1], ?_, ?_⟩
    · intro v w he
      funext i
      have eq := congrArg (fun Y : M K => Y i i) he
      fin_cases i <;> simpa using eq
    · intro w
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,a0,a1,b0,b1,p,q] <;> ring
  · have p := sub_eq_zero.mp e
    have q : A 1 1 = B 0 0 := by rw [p,add_comm] at ht; exact add_right_cancel ht
    refine ⟨fun w => !![0,w 0;w 1,0], ?_, ?_⟩
    · intro v w he
      funext i
      fin_cases i
      · exact congrArg (fun Y : M K => Y 0 1) he
      · exact congrArg (fun Y : M K => Y 1 0) he
    · intro w
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,a0,a1,b0,b1,p,q] <;> ring

end Intertwining

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H4_R1_H1_R1.H3 := by
  intro ℓ hp A B hd h
  let : Fact ℓ.Prime := ⟨hp⟩
  have ht : A.trace = B.trace := by
    simp [trace_fin_two,det_fin_two] at h hd ⊢
    linear_combination hd - h
  obtain ⟨f,hf,hg⟩ := Intertwining.injection A B hd ht
  let g : (Fin 2 → ZMod ℓ) → {X : Matrix (Fin 2) (Fin 2) (ZMod ℓ) // A*X=X*B} :=
    fun w => ⟨f w,hg w⟩
  have e : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card] using
    Nat.card_le_card_of_injective g e
