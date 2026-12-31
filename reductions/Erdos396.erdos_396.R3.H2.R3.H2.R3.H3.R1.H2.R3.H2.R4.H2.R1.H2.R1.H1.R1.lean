import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1

open Nat
open Nat Finset
open Nat Finset

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ n : ℕ, k<n ∧
    (∀ p : ℕ,p.Prime → p≤k → ∃ t u r : ℕ,0<u ∧ k<p^t ∧ p^t≤p*(k+1) ∧ r<p^t ∧ n=p^t*u+r ∧
      (∑ i∈range (k+1),(if i=r then t+padicValNat p u else padicValNat p (r-i+(i-r)))) ≤
        padicValNat p (centralBinom u)+padicValNat p (centralBinom r)+
        (if p^t≤2*r then padicValNat p (2*u+1) else 0)) ∧
    (∀ p : ℕ,p.Prime → k<p → ∀ i e u : ℕ,i≤k → 0<e → 0<u → ¬p∣u → n=p^e*u+i →
      e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0))

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ n : ℕ, k<n ∧
    (∀ p : ℕ,p.Prime → p≤k → ∃ t u r : ℕ,0<u ∧ k<p^t ∧ p^t≤p*(k+1) ∧ r<p^t ∧ n=p^t*u+r ∧
      (∑ i∈range (k+1),(if i=r then t+padicValNat p u else padicValNat p (r-i+(i-r)))) ≤
        padicValNat p (centralBinom u)+padicValNat p (centralBinom r)+
        (if p^t≤2*r then padicValNat p (2*u+1) else 0)) ∧
    (∀ p : ℕ,p.Prime → k<p → ∀ i e u : ℕ,i≤k → 0<e → 0<u → ¬p∣u → n=p^e*u+i →
      e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1
