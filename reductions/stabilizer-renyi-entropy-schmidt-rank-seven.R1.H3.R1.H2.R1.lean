import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1
import Mathlib
namespace OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H2_R1
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let L i j k := B (fun p => let m := M p; Complex.normSq (m 0 i*m j k-m 0 j*m i k+m 0 k*m i j)) / 3
    let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
    let V := max (T 1-2) 0
    let P p i j := Complex.normSq (M p i j)
    let u := B fun p => P p 0 1*(1-P p 0 1)
    10*V ≤ 21*u

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let L i j k := B (fun p => let m := M p; Complex.normSq (m 0 i*m j k-m 0 j*m i k+m 0 k*m i j)) / 3
    let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
    let V := max (T 1-2) 0
    let W := max (T 1+T 2-4) (V/2)
    let P p i j := Complex.normSq (M p i j)
    let D p := P p 0 1+P p 0 2
    let v := B fun p => D p*(1-D p)
    15*max W V ≤ 128*v

def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let P p i j := Complex.normSq (M p i j)
    let D p := P p 0 1+P p 0 2
    let v := B fun p => D p*(1-D p)
    let S := B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
    S ≤ 5+17*v

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1.H2 := by
  intro one both six n hn U hu
  exact ⟨one n hn U hu,both n hn U hu,six n hn U hu⟩
end OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H2_R1
