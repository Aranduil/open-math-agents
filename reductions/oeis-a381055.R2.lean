import OMAStatements.S_oeis_a381055

/-!
# A381055: a multiscale parity test and orbit merging

Credit: @retiredrats
Source: https://oeis.org/A381055

In an accelerated step T, take the compulsory halving immediately after
an odd step. A first counterexample ordered by absolute value must fail
every available contraction test, not just a test at a fixed modulus.
For the remaining starts, it suffices to merge anywhere with an orbit
starting at a smaller nonzero magnitude. The cycle 1,4,-2 handles
either order of arrival at the meeting point.

H3 is still open. The quantitative sparsity estimate for the starts
surviving a single scale appears in the proof of H1.
-/

namespace OMA.R_oeis_a381055_R2

open OMA.S_oeis_a381055 Finset

def H1 : Prop :=
  let T := fun x : ℤ => if x%2=0 then -x/2 else -(3*x+1)/2
  ∀ (x : ℤ) (k : ℕ), 1 ≤ k → 2*256^k ≤ x.natAbs →
    (∑ i ∈ range (8*k), if T^[i] x % 2 = 0 then 0 else 1 : ℕ) ≤ 5*k →
    ∃ j : ℕ, j ≤ 16*k ∧ a^[j] x ≠ 0 ∧ (a^[j] x).natAbs < x.natAbs

def H2 : Prop :=
  ∀ x : ℤ, x ≠ 0 → x.natAbs < 512 → ∃ j : ℕ, a^[j] x = 1

def H3 : Prop :=
  let T := fun x : ℤ => if x%2=0 then -x/2 else -(3*x+1)/2
  ∀ x : ℤ, 512 ≤ x.natAbs →
    (∀ k : ℕ, 1 ≤ k → 2*256^k ≤ x.natAbs →
      5*k < (∑ i ∈ range (8*k), if T^[i] x % 2 = 0 then 0 else 1 : ℕ)) →
    ∃ (y : ℤ) (i j : ℕ), y ≠ 0 ∧ y.natAbs < x.natAbs ∧ a^[i] x = a^[j] y

theorem merge (x y : ℤ) (i j : ℕ) (e : a^[i] x = a^[j] y)
    (hy : ∃ t : ℕ, a^[t] y = 1) : ∃ k : ℕ, a^[k] x = 1 := by
  obtain ⟨t,ht⟩ := hy
  have cycle (q : ℕ) : a^[3*q] 1 = 1 := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,show a^[3] 1=1 by decide]
      exact ih
  refine ⟨(3*j+t-j)+i,?_⟩
  rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,
    show 3*j+t-j+j=3*j+t by omega,Function.iterate_add_apply,ht,cycle]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a381055.main := by
  intro h₁ h₂ h₃ x hx
  let T := fun x : ℤ => if x%2=0 then -x/2 else -(3*x+1)/2
  generalize hn : x.natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases small : x.natAbs < 512
    · exact h₂ x hx small
    by_cases bad : ∀ k : ℕ, 1 ≤ k → 2*256^k ≤ x.natAbs →
        5*k < (∑ i ∈ range (8*k), if T^[i] x % 2 = 0 then 0 else 1 : ℕ)
    · obtain ⟨y,i,j,hy,lt,e⟩ := h₃ x (by omega) bad
      exact merge x y i j e (ih y.natAbs (by omega) y hy rfl)
    push Not at bad
    obtain ⟨k,hk,hb,ho⟩ := bad
    obtain ⟨j,_,hy,lt⟩ := h₁ x k hk hb ho
    obtain ⟨t,e⟩ := ih (a^[j] x).natAbs (by omega) (a^[j] x) hy rfl
    exact ⟨t+j,by rw [Function.iterate_add_apply,e]⟩

end OMA.R_oeis_a381055_R2
