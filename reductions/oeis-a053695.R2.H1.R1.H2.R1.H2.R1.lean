import OMAReductions.R_oeis_a053695_R2_H1_R1_H2_R1

/-!
Refine H2 at m = 642.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 321 < m → m ≤ 642 → let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    let T := fun x : ℕ => ((Finset.Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card
    ∀ j : ℕ, 2 ≤ j → j ≤ 8*m →
      (90*m)^j * (∑ x ∈ F, (16:ℕ)^(8*m-S x) * (T x).choose j) ≤
        m * 2^(m/20) * w.choose j * (∑ x ∈ F, (16:ℕ)^(8*m-S x))

def H2 : Prop :=
  ∀ m : ℕ, 642 < m → let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    let T := fun x : ℕ => ((Finset.Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card
    ∀ j : ℕ, 2 ≤ j → j ≤ 8*m →
      (90*m)^j * (∑ x ∈ F, (16:ℕ)^(8*m-S x) * (T x).choose j) ≤
        m * 2^(m/20) * w.choose j * (∑ x ∈ F, (16:ℕ)^(8*m-S x))

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 642
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1
