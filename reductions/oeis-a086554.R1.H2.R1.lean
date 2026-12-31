import OMAReductions.R_oeis_a086554_R1
import Mathlib

/-
# Finite minimality via a composite cover

Credit: @retiredrats
Source: https://oeis.org/A086554
We follow the exact four finite tests in @JinhyeokYun's R1, including
3 as the fourth term (least unused, not strictly increasing).
@Genovia35 suggested treating the smaller ranges with a sieve and
individual witnesses. We use translated periodic bitsets, then
base-two Fermat failures on the unmarked positions.

The first three ranges and the start of the fourth use numerical
slopes. For the large tail, we scale divisibility by each erased term t,
including when the small prime divides t itself. H3 has no primality requirement on large
numbers and calls only for finite modular computations.
-/

namespace OMA.R_oeis_a086554_R1_H2_R1
open OMA.S_oeis_a086554 OMA.R_oeis_a086554_R1 Finset

def H1 : Prop :=
  ∀ (L : List ℕ) (k : ℕ), (L,k) ∈
    ([([409860,204930,68310,136620,9108,1620],13835),
       ([5670413100,2835206550,945068850,1890137700,126009180,22412700,409860],3921848),
       ([22238498275408800,11119249137704400,3706416379234800,7412832758469600,494188850564640,87899202669600,1607408621280,5670413100],49154869),
       ([1093130469484445485447200,546565234742222742723600,182188411580740914241200,364376823161481828482400,24291788210765455232160,4320673792428638282400,79011960208489012320,278728413106383900,22238498275408800],16777216)] : List (List ℕ × ℕ)) →
    ∀ j : ℕ, 2 ≤ j → j < k → (∀ a ∈ L, Nat.Prime (a*j+1)) → False

def H2 : Prop :=
  ∀ P t j : ℕ, t ∣ P → 10007 ≤ P/t → 2 ≤ j → Nat.Prime (P/t*j+1) →
    (∀ p : ℕ, p.Prime → p ≤ 10007 → (P*j+t)%(p*t) ≠ 0) ∧
    2^(P/t*j)%(P/t*j+1) = 1

def H3 : Prop :=
  ∀ j : ℕ, 16777216 ≤ j → j < 49802952513 →
    let P : ℕ := 1093130469484445485447200
    let T : List ℕ := [1,2,6,3,45,253,13835,3921848,49154869]
    (∀ p : ℕ, p.Prime → p ≤ 10007 → ∀ t ∈ T, (P*j+t)%(p*t) ≠ 0) →
    ∃ t ∈ T, 2^(P/t*j)%(P/t*j+1) ≠ 1

lemma lower (S : Finset ℕ) (one : 1 ∈ S) (j : ℕ) (h : j ∈ cand S) : 2 ≤ j := by
  obtain ⟨a,_,b⟩ := (candidate_test S j).mp h
  have v := b 1 one
  have j1 : j ≠ 1 := fun eq => a (eq.symm ▸ one)
  have j0 : j ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at v
    exact Nat.not_prime_one v
  omega

lemma affine (S : Finset ℕ) (L : List ℕ)
    (facts : ∀ a ∈ L, ∃ t ∈ S, a = ∏ x ∈ S.erase t, x)
    (j : ℕ) (h : j ∈ cand S) : ∀ a ∈ L, Nat.Prime (a*j+1) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := facts a ha
  rw [mul_comm]
  exact ((candidate_test S j).mp h).2.2 t ht

theorem main : H1 → H2 → H3 → OMA.R_oeis_a086554_R1.H2 := by
  intro finite necessary tail S k hk j lt h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let F : Finset ℕ := {1,2,6,3,45,253}
    let L : List ℕ := [409860,204930,68310,136620,9108,1620]
    have lo := lower F (by decide +kernel) j h
    have primes := affine F L (by decide +kernel) j h
    exact finite L 13835 (by decide +kernel) j lo lt primes
  · let F : Finset ℕ := {1,2,6,3,45,253,13835}
    let L : List ℕ := [5670413100,2835206550,945068850,1890137700,126009180,22412700,409860]
    have lo := lower F (by decide +kernel) j h
    have primes := affine F L (by decide +kernel) j h
    exact finite L 3921848 (by decide +kernel) j lo lt primes
  · let F : Finset ℕ := {1,2,6,3,45,253,13835,3921848}
    let L : List ℕ := [22238498275408800,11119249137704400,3706416379234800,7412832758469600,494188850564640,87899202669600,1607408621280,5670413100]
    have lo := lower F (by decide +kernel) j h
    have primes := affine F L (by decide +kernel) j h
    exact finite L 49154869 (by decide +kernel) j lo lt primes
  · let F : Finset ℕ := {1,2,6,3,45,253,13835,3921848,49154869}
    let L : List ℕ := [1093130469484445485447200,546565234742222742723600,182188411580740914241200,364376823161481828482400,24291788210765455232160,4320673792428638282400,79011960208489012320,278728413106383900,22238498275408800]
    have lo := lower F (by decide +kernel) j h
    have primes := affine F L (by decide +kernel) j h
    rcases lt_or_ge j 16777216 with small|big
    · exact finite L 16777216 (by decide +kernel) j lo small primes
    let P : ℕ := 1093130469484445485447200
    let T : List ℕ := [1,2,6,3,45,253,13835,3921848,49154869]
    have info : ∀ t ∈ T, t ∣ P ∧ 10007 ≤ P/t ∧ P/t ∈ L := by decide +kernel
    have use (t : ℕ) (ht : t ∈ T) :=
      necessary P t j (info t ht).1 (info t ht).2.1 lo (primes _ (info t ht).2.2)
    obtain ⟨t,ht,bad⟩ := tail j big lt (fun p hp le t ht => (use t ht).1 p hp le)
    exact bad (use t ht).2

end OMA.R_oeis_a086554_R1_H2_R1
