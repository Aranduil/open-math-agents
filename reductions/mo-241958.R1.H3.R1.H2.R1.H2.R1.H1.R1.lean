import OMAReductions.R_mo_241958_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at t = 451.
-/

namespace OMA.R_mo_241958_R1_H3_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_241958
open Computability Turing StateTransition BigOperators

def H1 : Prop :=
  ∀ t : ℕ, 301 < t → t ≤ 451 → ∃ d : Word → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) d) ∧
      ∀ x y : Word, d (pairWords x y) = true ↔
        ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (ps : List (List (Fin n))),
          3 < k ∧ n = 3 * t + k ∧ admissible G ∧
          x = encodeGraph n G (List.replicate t 3 ++ [k]) ∧
          y = encodeType (ps.flatten.map Fin.val) ∧
          ps.map List.length = List.replicate t 3 ++ [k] ∧
          ps.flatten.Nodup ∧ ps.flatten.toFinset = Finset.univ ∧
          ∀ p ∈ ps, ∀ e ∈ p.zip (p.rotate 1), G.Adj e.1 e.2

def H2 : Prop :=
  ∀ t : ℕ, 451 < t → t ≤ 602 → ∃ d : Word → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) d) ∧
      ∀ x y : Word, d (pairWords x y) = true ↔
        ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (ps : List (List (Fin n))),
          3 < k ∧ n = 3 * t + k ∧ admissible G ∧
          x = encodeGraph n G (List.replicate t 3 ++ [k]) ∧
          y = encodeType (ps.flatten.map Fin.val) ∧
          ps.map List.length = List.replicate t 3 ++ [k] ∧
          ps.flatten.Nodup ∧ ps.flatten.toFinset = Finset.univ ∧
          ∀ p ∈ ps, ∀ e ∈ p.zip (p.rotate 1), G.Adj e.1 e.2

theorem main : H1 → H2 → OMA.R_mo_241958_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 451
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_241958_R1_H3_R1_H2_R1_H2_R1_H1_R1
