import OMAStatements.S_oeis_a290935_c2
import Mathlib

-- Reduction oeis-a290935-c2.R1 of Sun's twin-prime four-square conjecture.
-- Credit: @thatoneguy006
-- The seven listed witnesses are from Sun's OEIS entry. Thanks to @isaiahadams7
-- for the numerical audit and for noting the two unit vectors at zero.

namespace OMA.R_oeis_a290935_c2_R1

open OMA.S_oeis_a290935_c2

/-- For a twin centre 6k only z and w remain to be chosen. The two residuals are x² and y². -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ Listed n →
    ∃ k z w : ℕ, (6*k+1).Prime ∧ (6*k-1).Prime ∧
      3*k ≤ 3*n+1+z^2+2*w^2 ∧ n+2*z^2+3*w^2 ≤ 3*k ∧
      IsSquare (3*n+1+z^2+2*w^2 - 3*k) ∧ IsSquare (3*k - (n+2*z^2+3*w^2))

/-- Seek a different twin centre only when neither cyclic shift gives a new tuple
    and the first centre admits just one pair of last coordinates. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ Listed n →
    let fits := fun k z w : ℕ =>
      3*k ≤ 3*n+1+z^2+2*w^2 ∧ n+2*z^2+3*w^2 ≤ 3*k ∧
      IsSquare (3*n+1+z^2+2*w^2 - 3*k) ∧ IsSquare (3*k - (n+2*z^2+3*w^2))
    ∀ k z w : ℕ, (6*k+1).Prime → (6*k-1).Prime → fits k z w →
      (2*n+1 = 3*z^2+w^2 → 3*k = n+3*z^2+3*w^2) →
      (3*k = n+z^2+5*w^2 → z = w) →
      (∀ a b : ℕ, fits k a b → a = z ∧ b = w) →
      ∃ j a b : ℕ, j ≠ k ∧ (6*j+1).Prime ∧ (6*j-1).Prime ∧ fits j a b

lemma recover (n k z w : ℕ) (upper : (6*k+1).Prime) (lower : (6*k-1).Prime)
    (h : 3*k ≤ 3*n+1+z^2+2*w^2 ∧ n+2*z^2+3*w^2 ≤ 3*k ∧
      IsSquare (3*n+1+z^2+2*w^2 - 3*k) ∧ IsSquare (3*k - (n+2*z^2+3*w^2))) :
    ∃ x y : ℕ, Represents n (x,y,z,w) ∧
      x^2 + 3*y^2 + 5*z^2 + 7*w^2 = 6*k+1 ∧ y^2 + n + 2*z^2 + 3*w^2 = 3*k := by
  obtain ⟨lx,ly,⟨x,hx⟩,⟨y,hy⟩⟩ := h
  rw [← pow_two] at hx hy
  have eqx : x^2 + 3*k = 3*n+1+z^2+2*w^2 := by omega
  have eqy : y^2 + n + 2*z^2 + 3*w^2 = 3*k := by omega
  have weight : x^2 + 3*y^2 + 5*z^2 + 7*w^2 = 6*k+1 := by omega
  refine ⟨x, y, ⟨by omega, ?_, ?_⟩, weight, eqy⟩
  · rw [weight]
    exact upper
  · rw [weight, show 6*k+1-2 = 6*k-1 by omega]
    exact lower

lemma rotateFirst (n x y z w : ℕ) (rep : Represents n (x,y,z,w))
    (balance : x^2+y^2 = 2*z^2) : Represents n (z,x,y,w) := by
  obtain ⟨total,hp,hm⟩ := rep
  have wt : z^2+3*x^2+5*y^2+7*w^2 = x^2+3*y^2+5*z^2+7*w^2 := by omega
  exact ⟨by omega, by rw [wt]; exact hp, by rw [wt]; exact hm⟩

lemma rotateLast (n x y z w : ℕ) (rep : Represents n (x,y,z,w))
    (balance : y^2+z^2 = 2*w^2) : Represents n (x,w,y,z) := by
  obtain ⟨total,hp,hm⟩ := rep
  have wt : x^2+3*w^2+5*y^2+7*z^2 = x^2+3*y^2+5*z^2+7*w^2 := by omega
  exact ⟨by omega, by rw [wt]; exact hp, by rw [wt]; exact hm⟩

lemma listedWitness (n : ℕ) (listed : Listed n) : ∃ v, Represents n v := by
  simp only [Listed, Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,0,1,1), by norm_num [Represents]⟩
  · exact ⟨(2,0,2,1), by norm_num [Represents]⟩
  · exact ⟨(3,1,0,1), by norm_num [Represents]⟩
  · exact ⟨(3,2,3,1), by norm_num [Represents]⟩
  · exact ⟨(1,0,1,5), by norm_num [Represents]⟩
  · exact ⟨(1,3,5,2), by norm_num [Represents]⟩
  · exact ⟨(7,3,7,4), by norm_num [Represents]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290935_c2.main := by
  intro findCenter otherCenter n
  by_cases listed : Listed n
  · exact ⟨listedWitness n listed, fun _ => listed⟩
  by_cases large : 2 < n
  · obtain ⟨k,z,w,upper,lower,fits⟩ := findCenter n large listed
    obtain ⟨x,y,rep,weight,eqy⟩ := recover n k z w upper lower fits
    refine ⟨⟨(x,y,z,w),rep⟩, ?_⟩
    rintro ⟨v,_,unique⟩
    have same (u) (hu : Represents n u) : u = (x,y,z,w) :=
      (unique u hu).trans (unique _ rep).symm
    have total : 2*n+1 = x^2+y^2+z^2+w^2 := rep.1
    have left : 2*n+1 = 3*z^2+w^2 → 3*k = n+3*z^2+3*w^2 := by
      intro test
      have rot := same _ (rotateFirst n x y z w rep (by omega))
      have yz : y = z := congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.2.1) rot
      rw [yz] at eqy
      omega
    have right : 3*k = n+z^2+5*w^2 → z = w := by
      intro test
      have rot := same _ (rotateLast n x y z w rep (by omega))
      exact congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.2.2) rot
    have searchAgain := otherCenter n large listed k z w upper lower fits left right
    have second : ∃ j a b : ℕ, j ≠ k ∧ (6*j+1).Prime ∧ (6*j-1).Prime ∧
        3*j ≤ 3*n+1+a^2+2*b^2 ∧ n+2*a^2+3*b^2 ≤ 3*j ∧
        IsSquare (3*n+1+a^2+2*b^2 - 3*j) ∧ IsSquare (3*j - (n+2*a^2+3*b^2)) := by
      apply searchAgain
      intro a b hab
      obtain ⟨i,j,hij,_,_⟩ := recover n k a b upper lower hab
      have eqn := same _ hij
      exact ⟨congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.2.1) eqn,
        congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.2.2) eqn⟩
    obtain ⟨j,a,b,ne,hp,hm,hab⟩ := second
    obtain ⟨c,d,alt,wt,_⟩ := recover n j a b hp hm hab
    have eqn := same _ alt
    simp only [Prod.mk.injEq] at eqn
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eqn
    exact (ne (by omega)).elim
  · have small : n = 0 ∨ n = 2 := by
      have one : n ≠ 1 := by rintro rfl; exact listed (by simp [Listed])
      omega
    rcases small with rfl | rfl
    · have a : Represents 0 (0,0,1,0) := by norm_num [Represents]
      have b : Represents 0 (0,0,0,1) := by norm_num [Represents]
      refine ⟨⟨_,a⟩, ?_⟩
      rintro ⟨v,_,uniq⟩
      have bad := (uniq _ a).trans (uniq _ b).symm
      simp at bad
    · have a : Represents 2 (0,1,0,2) := by norm_num [Represents]
      have b : Represents 2 (0,2,0,1) := by norm_num [Represents]
      refine ⟨⟨_,a⟩, ?_⟩
      rintro ⟨v,_,uniq⟩
      have bad := (uniq _ a).trans (uniq _ b).symm
      simp at bad

end OMA.R_oeis_a290935_c2_R1
