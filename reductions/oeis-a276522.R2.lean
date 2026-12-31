import OMAStatements.S_oeis_a276522
import Mathlib

/-
# A276522 via four sumsets of centered prime pairs

Credit: @retiredrats
Source: https://oeis.org/A276522
See also https://oeis.org/A274987 and https://oeis.org/A276069
The finite part in R1 is due to @hafidh561. The present calculation
uses independent certificates. @vavo previously checked unrestricted
decompositions by bitsets outside Lean and considered fixed bands.

Here one only needs the two bands with centers P and aP, P = 3^k,
a = 1 or 3. Together with the coefficient c = 1 or 2 this gives four
sumsets at each scale. It suffices to cover even distances up to one
third of the combined center. Each witness gives two decompositions by
reflection without changing either band. H1 handles all small inputs,
H2 selects a scale with room at both ends, H3 gives the two witnesses,
and H4 is the remaining additive problem.
-/

namespace OMA.R_oeis_a276522_R2
open OMA.S_oeis_a276522

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 1062882 →
    (¬ HasDecomposition n ↔ n ∈ ([1,2,3,4,5,7,32,52,55,61,128,194,214,244,292,334,388,
      782,902,992,1414,1571,1712,1916,2551] : List ℕ))

def H2 : Prop :=
  ∀ n c : ℕ, 1062882 ≤ n → (c=1 ∨ c=2) →
    ∃ k a : ℕ, 12 ≤ k ∧ (a=1 ∨ a=3) ∧
      2*((a+c)*3^k) ≤ 3*n ∧ 3*n ≤ 4*((a+c)*3^k)

def H3 : Prop :=
  ∀ A B c x y d : ℕ, (∃ j : ℕ, A = 3^j) → (∃ k : ℕ, B = 3^k) →
    2*x < A → 2*y < B → (A-x).Prime → (A+x).Prime →
    (B-y).Prime → (B+y).Prime →
    (x+c*y=d ∨ x=d+c*y ∨ c*y=d+x) →
    ∀ n : ℕ, n+d=A+c*B ∨ n=A+c*B+d →
      ∃ p q : ℕ, inA274987 p ∧ inA274987 q ∧ n=p+c*q

def H4 : Prop :=
  ∀ k a c d : ℕ, 12 ≤ k → (a=1 ∨ a=3) → (c=1 ∨ c=2) →
    d%2=0 → 3*d ≤ (a+c)*3^k →
    ∃ x y : ℕ, 2*x < a*3^k ∧ 2*y < 3^k ∧
      (a*3^k-x).Prime ∧ (a*3^k+x).Prime ∧
      (3^k-y).Prime ∧ (3^k+y).Prime ∧
      (x+c*y=d ∨ x=d+c*y ∨ c*y=d+x)

lemma distance (n C : ℕ) (p : n%2=C%2) (lo : 2*C≤3*n) (hi : 3*n≤4*C) :
    ∃ d : ℕ, d%2=0 ∧ 3*d≤C ∧ (n+d=C ∨ n=C+d) := by
  rcases le_total n C with h|h
  · exact ⟨C-n,by omega,by omega,.inl (Nat.add_sub_of_le h)⟩
  · exact ⟨n-C,by omega,by omega,.inr (Nat.add_sub_of_le h).symm⟩

lemma tail (bands : H2) (reflect_ : H3) (cover : H4) (n : ℕ)
    (large : 1062882 ≤ n) : HasDecomposition n := by
  let c := coefficient n
  have hc : c=1 ∨ c=2 := by unfold c coefficient;split <;> simp
  obtain ⟨k,a,hk,ha,lo,hi⟩ := bands n c large hc
  have odd : 3^k%2=1 := by rw [Nat.pow_mod];simp
  have parity : n%2=((a+c)*3^k)%2 := by
    rw [Nat.mul_mod,odd,mul_one,Nat.mod_mod]
    unfold c coefficient
    split <;> omega
  obtain ⟨d,hd,le,side⟩ := distance n _ parity lo hi
  obtain ⟨x,y,l,r,p,q,u,v,g⟩ := cover k a c d hk ha hc hd le
  have A : ∃ j : ℕ, a*3^k=3^j := by
    rcases ha with rfl|rfl
    · exact ⟨k,one_mul _⟩
    · exact ⟨k+1,(pow_succ' _ k).symm⟩
  rw [add_mul] at side
  exact reflect_ _ _ c x y d A ⟨k,rfl⟩ l r p q u v g n side

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a276522.main := by
  intro small bands refl_ cover
  ext n
  change (0<n ∧ ¬HasDecomposition n) ↔ _
  by_cases hn : 0 < n ∧ n < 1062882
  · rw [and_iff_right hn.1,small n hn.1 hn.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
  · constructor
    · rintro ⟨p,bad⟩
      exact False.elim (bad (tail bands refl_ cover n (by omega)))
    · intro mem
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
      omega

end OMA.R_oeis_a276522_R2
