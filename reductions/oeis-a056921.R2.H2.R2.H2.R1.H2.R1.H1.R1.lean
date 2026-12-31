import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H1_R1

open Matrix OMA.S_oeis_a056921

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → p % 4 = 3 →
    (((List.range' 1 ((p - 1) / 2)).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
     ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) 0 1 ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → p % 4 = 3 →
    (((List.range' 1 ((p - 1) / 2)).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
     ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) 0 1 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H1_R1
