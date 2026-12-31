import OMAReductions.R_mo_428490_c2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_428490_c2_R1_H1

open OMA.S_mo_428490_c2

def SMod (a s0 m : ℤ) : ℕ → ℤ
  | 0 => s0 % m
  | i + 1 => V a.natAbs (SMod a s0 m i) % m

lemma V_modEq_pair (m x y : ℤ) (h : x ≡ y [ZMOD m]) :
    ∀ k : ℕ, V k x ≡ V k y [ZMOD m] ∧ V (k + 1) x ≡ V (k + 1) y [ZMOD m]
  | 0 => ⟨Int.ModEq.rfl, h⟩
  | k + 1 =>
    let ⟨hk0, hk1⟩ := V_modEq_pair m x y h k
    ⟨hk1, (h.mul hk1).sub hk0⟩

lemma S_modEq_SMod (a s0 m : ℤ) : ∀ i : ℕ, S a s0 i ≡ SMod a s0 m i [ZMOD m]
  | 0 => (Int.mod_modEq s0 m).symm
  | i + 1 =>
    let hi := S_modEq_SMod a s0 m i
    ((V_modEq_pair m _ _ hi a.natAbs).1).trans (Int.mod_modEq _ m).symm

lemma case_prime_eq (a : ℤ) (p q : ℕ) (heq : (N a p).natAbs = q) (hp : q.Prime) :
    test a 7 3 (p : ℤ) p → (N a p).natAbs.Prime :=
  fun _ => heq ▸ hp

lemma case_not_test (a : ℤ) (p : ℕ)
    (hne : SMod a 7 (N a p) (p - 1) % N a p ≠ V (idx a (p : ℤ)) 3 % N a p) :
    test a 7 3 (p : ℤ) p → (N a p).natAbs.Prime := by
  intro htest
  exfalso
  exact hne ((S_modEq_SMod a 7 (N a p) (p - 1)).symm.trans htest)

theorem sol : OMA.R_mo_428490_c2_R1.H1 := by
  intro p hp hp3 hp13
  rcases hp with ⟨k, rfl⟩
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨case_prime_eq 2 3 3 (by decide +kernel) (by norm_num),
           case_prime_eq (-2) 3 7 (by decide +kernel) (by norm_num)⟩
  · exact ⟨case_prime_eq 2 5 11 (by decide +kernel) (by norm_num),
           case_prime_eq (-2) 5 31 (by decide +kernel) (by norm_num)⟩
  · exact ⟨case_prime_eq 2 7 43 (by decide +kernel) (by norm_num),
           case_prime_eq (-2) 7 127 (by decide +kernel) (by norm_num)⟩
  · exact ⟨case_not_test 2 9 (by decide +kernel),
           case_not_test (-2) 9 (by decide +kernel)⟩
  · exact ⟨case_prime_eq 2 11 683 (by decide +kernel) (by norm_num),
           case_not_test (-2) 11 (by decide +kernel)⟩
  · exact ⟨case_prime_eq 2 13 2731 (by decide +kernel) (by norm_num),
           case_prime_eq (-2) 13 8191 (by decide +kernel) (by norm_num)⟩

end OMA.P_mo_428490_c2_R1_H1

theorem OMA.solution : OMA.R_mo_428490_c2_R1.H1 := by
  exact OMA.P_mo_428490_c2_R1_H1.sol
