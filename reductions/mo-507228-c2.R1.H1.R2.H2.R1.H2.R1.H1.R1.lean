import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1
-- Scott Patterson with OpenAI Codex. Split by residue after multiplying by the inverse of seven.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H1_R1
open Finset
def H1 : Prop :=
  let k : ℕ := 12
  let T : ℕ := 19800000
  ∀ z : ℕ, 0 ≤ z*5657143%T%18 → z*5657143%T%18 ≤ 4 →
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]
def H2 : Prop :=
  let k : ℕ := 12
  let T : ℕ := 19800000
  ∀ z : ℕ, 5 ≤ z*5657143%T%18 → z*5657143%T%18 ≤ 8 →
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]
def H3 : Prop :=
  let k : ℕ := 12
  let T : ℕ := 19800000
  ∀ z : ℕ, 9 ≤ z*5657143%T%18 → z*5657143%T%18 ≤ 13 →
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]
def H4 : Prop :=
  let k : ℕ := 12
  let T : ℕ := 19800000
  ∀ z : ℕ, 14 ≤ z*5657143%T%18 → z*5657143%T%18 ≤ 17 →
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro x y w u
  refine ⟨19800000,by decide,?_⟩
  intro z _
  by_cases h : z*5657143%19800000%18 ≤ 4
  · exact x z (by omega) h
  by_cases i : z*5657143%19800000%18 ≤ 8
  · exact y z (by omega) i
  by_cases j : z*5657143%19800000%18 ≤ 13
  · exact w z (by omega) j
  exact u z (by omega) (by omega)
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H1_R1
