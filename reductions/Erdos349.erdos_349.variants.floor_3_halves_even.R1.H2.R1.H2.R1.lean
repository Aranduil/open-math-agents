import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1
import Mathlib

/-!
Threshold split for H2 of Erdos349.erdos_349.variants.floor_3_halves_even.R1.H2.R1 at
N = 40. For each N ≤ 40 an explicit number of steps k reaches a value ≡ 1 mod 4
(checked by kernel evaluation). The leftover is the same statement for N > 40.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 40 → ∃ k : ℕ,
    ((fun a : ℕ => 3 * a / 2)^[k] (3 ^ N / 2 ^ (N + 1) + 1)) % 4 = 1

def H2 : Prop :=
  ∀ N : ℕ, 40 < N → ∃ k : ℕ,
    ((fun a : ℕ => 3 * a / 2)^[k] (3 ^ N / 2 ^ (N + 1) + 1)) % 4 = 1

theorem H1_holds : H1 := by
  intro N hN
  interval_cases N
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨17, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 40 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1_H2_R1
