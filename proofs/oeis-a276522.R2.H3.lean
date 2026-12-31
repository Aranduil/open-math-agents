import OMAReductions.R_oeis_a276522_R2
import Mathlib

open OMA.S_oeis_a276522

/-
# A single offset pair represents both sides of a center
Credit: @retiredrats
Source: https://oeis.org/A276522

The strict half-width condition puts both reflected primes in the same
band for the original integer logarithm, including at the first scale.
-/

namespace Centered

lemma dual {A x : ℕ} (p : ∃ j : ℕ, A = 3^j) (r : 2*x<A)
    (lo : (A-x).Prime) (hi : (A+x).Prime) :
    inA274987 (A-x) ∧ inA274987 (A+x) := by
  obtain ⟨j,rfl⟩ := p
  have l : Nat.log 3 (2*(3^j-x)-1)=j :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ 3 j];omega)
  have h : Nat.log 3 (2*(3^j+x)-1)=j :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ 3 j];omega)
  refine ⟨⟨lo,?_⟩,⟨hi,?_⟩⟩
  · rw [l,show 2*3^j-(3^j-x)=3^j+x by omega]
    exact hi
  · rw [h,show 2*3^j-(3^j+x)=3^j-x by omega]
    exact lo

end Centered

theorem OMA.solution : OMA.R_oeis_a276522_R2.H3 := by
  intro A B c x y d ha hb ax by_ ap am bp bm signs n side
  obtain ⟨l,r⟩ := Centered.dual ha ax ap am
  obtain ⟨u,v⟩ := Centered.dual hb by_ bp bm
  have diff : c*(B-y)+c*y=c*B := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have plus : c*(B+y) = c*B+c*y := Nat.mul_add _ _ _
  rcases signs with h|h|h <;> rcases side with e|e
  · exact ⟨_,_,l,u,by omega⟩
  · exact ⟨_,_,r,v,by omega⟩
  · exact ⟨_,_,l,v,by omega⟩
  · exact ⟨_,_,r,u,by omega⟩
  · exact ⟨_,_,r,u,by omega⟩
  · exact ⟨_,_,l,v,by omega⟩
