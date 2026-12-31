import OMAStatements.S_oeis_a319506_c2
import Mathlib

/-!
# Reduction oeis-a319506-c2.R1

Split all three conjectures at `k = 40`. `H1` is the finite range `k ≤ 40` of each of the three
conjuncts; it is proved below as `H1_holds` with explicit prime witnesses for every `k`, checked by
`norm_num`. `H2` is the open range `40 < k` of each conjunct.
-/

namespace OMA.R_oeis_a319506_c2_R1

open OMA.S_oeis_a319506_c2

/-- The three conjectures for `k ≤ 40`. -/
def H1 : Prop :=
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 →
      HasPair (T (2 * k - 1)) (T (2 * k + 1)) ∧ HasPair (T (2 * k)) (T (2 * (k + 1)))) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 40 → HasMul 2 (T (k - 1)) (T k) ∨ HasMul 3 (T (k - 1)) (T k)) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 40 → HasMul 3 (T (2 * k - 1)) (T (2 * k)))

/-- The three conjectures for `40 < k`. -/
def H2 : Prop :=
    (∀ k : ℕ, 40 < k →
      HasPair (T (2 * k - 1)) (T (2 * k + 1)) ∧ HasPair (T (2 * k)) (T (2 * (k + 1)))) ∧
    (∀ k : ℕ, 40 < k → HasMul 2 (T (k - 1)) (T k) ∨ HasMul 3 (T (k - 1)) (T k)) ∧
    (∀ k : ℕ, 40 < k → HasMul 3 (T (2 * k - 1)) (T (2 * k)))

theorem partA : ∀ k : ℕ, 1 ≤ k → k ≤ 40 →
    HasPair (T (2 * k - 1)) (T (2 * k + 1)) ∧ HasPair (T (2 * k)) (T (2 * (k + 1))) := by
  intro k h1 h2
  interval_cases k
  · exact ⟨⟨3, 2, by norm_num [T]⟩, ⟨2, 3, by norm_num [T]⟩⟩
  · exact ⟨⟨5, 3, by norm_num [T]⟩, ⟨7, 5, by norm_num [T]⟩⟩
  · exact ⟨⟨11, 7, by norm_num [T]⟩, ⟨13, 11, by norm_num [T]⟩⟩
  · exact ⟨⟨17, 11, by norm_num [T]⟩, ⟨19, 13, by norm_num [T]⟩⟩
  · exact ⟨⟨23, 17, by norm_num [T]⟩, ⟨29, 19, by norm_num [T]⟩⟩
  · exact ⟨⟨37, 23, by norm_num [T]⟩, ⟨41, 29, by norm_num [T]⟩⟩
  · exact ⟨⟨47, 31, by norm_num [T]⟩, ⟨53, 37, by norm_num [T]⟩⟩
  · exact ⟨⟨61, 41, by norm_num [T]⟩, ⟨71, 47, by norm_num [T]⟩⟩
  · exact ⟨⟨79, 53, by norm_num [T]⟩, ⟨89, 59, by norm_num [T]⟩⟩
  · exact ⟨⟨97, 67, by norm_num [T]⟩, ⟨107, 71, by norm_num [T]⟩⟩
  · exact ⟨⟨127, 79, by norm_num [T]⟩, ⟨127, 89, by norm_num [T]⟩⟩
  · exact ⟨⟨139, 97, by norm_num [T]⟩, ⟨151, 101, by norm_num [T]⟩⟩
  · exact ⟨⟨163, 109, by norm_num [T]⟩, ⟨179, 127, by norm_num [T]⟩⟩
  · exact ⟨⟨191, 127, by norm_num [T]⟩, ⟨211, 137, by norm_num [T]⟩⟩
  · exact ⟨⟨223, 149, by norm_num [T]⟩, ⟨233, 157, by norm_num [T]⟩⟩
  · exact ⟨⟨251, 167, by norm_num [T]⟩, ⟨269, 179, by norm_num [T]⟩⟩
  · exact ⟨⟨281, 191, by norm_num [T]⟩, ⟨307, 199, by norm_num [T]⟩⟩
  · exact ⟨⟨317, 211, by norm_num [T]⟩, ⟨337, 223, by norm_num [T]⟩⟩
  · exact ⟨⟨353, 239, by norm_num [T]⟩, ⟨373, 251, by norm_num [T]⟩⟩
  · exact ⟨⟨397, 263, by norm_num [T]⟩, ⟨419, 277, by norm_num [T]⟩⟩
  · exact ⟨⟨431, 293, by norm_num [T]⟩, ⟨457, 307, by norm_num [T]⟩⟩
  · exact ⟨⟨479, 317, by norm_num [T]⟩, ⟨499, 331, by norm_num [T]⟩⟩
  · exact ⟨⟨521, 347, by norm_num [T]⟩, ⟨541, 367, by norm_num [T]⟩⟩
  · exact ⟨⟨569, 379, by norm_num [T]⟩, ⟨593, 397, by norm_num [T]⟩⟩
  · exact ⟨⟨613, 409, by norm_num [T]⟩, ⟨641, 431, by norm_num [T]⟩⟩
  · exact ⟨⟨673, 443, by norm_num [T]⟩, ⟨691, 461, by norm_num [T]⟩⟩
  · exact ⟨⟨719, 479, by norm_num [T]⟩, ⟨743, 499, by norm_num [T]⟩⟩
  · exact ⟨⟨773, 521, by norm_num [T]⟩, ⟨809, 541, by norm_num [T]⟩⟩
  · exact ⟨⟨827, 557, by norm_num [T]⟩, ⟨857, 571, by norm_num [T]⟩⟩
  · exact ⟨⟨887, 593, by norm_num [T]⟩, ⟨919, 613, by norm_num [T]⟩⟩
  · exact ⟨⟨947, 631, by norm_num [T]⟩, ⟨977, 653, by norm_num [T]⟩⟩
  · exact ⟨⟨1009, 673, by norm_num [T]⟩, ⟨1049, 701, by norm_num [T]⟩⟩
  · exact ⟨⟨1087, 719, by norm_num [T]⟩, ⟨1109, 739, by norm_num [T]⟩⟩
  · exact ⟨⟨1151, 761, by norm_num [T]⟩, ⟨1181, 787, by norm_num [T]⟩⟩
  · exact ⟨⟨1213, 809, by norm_num [T]⟩, ⟨1249, 829, by norm_num [T]⟩⟩
  · exact ⟨⟨1279, 853, by norm_num [T]⟩, ⟨1319, 877, by norm_num [T]⟩⟩
  · exact ⟨⟨1361, 907, by norm_num [T]⟩, ⟨1399, 929, by norm_num [T]⟩⟩
  · exact ⟨⟨1427, 953, by norm_num [T]⟩, ⟨1471, 977, by norm_num [T]⟩⟩
  · exact ⟨⟨1511, 1009, by norm_num [T]⟩, ⟨1543, 1031, by norm_num [T]⟩⟩
  · exact ⟨⟨1583, 1061, by norm_num [T]⟩, ⟨1621, 1087, by norm_num [T]⟩⟩

theorem partB : ∀ k : ℕ, 3 ≤ k → k ≤ 40 → HasMul 2 (T (k - 1)) (T k) ∨ HasMul 3 (T (k - 1)) (T k) := by
  intro k h1 h2
  interval_cases k
  · exact Or.inl ⟨2, by norm_num [T]⟩
  · exact Or.inl ⟨5, by norm_num [T]⟩
  · exact Or.inl ⟨7, by norm_num [T]⟩
  · exact Or.inr ⟨7, by norm_num [T]⟩
  · exact Or.inl ⟨11, by norm_num [T]⟩
  · exact Or.inl ⟨17, by norm_num [T]⟩
  · exact Or.inl ⟨19, by norm_num [T]⟩
  · exact Or.inl ⟨23, by norm_num [T]⟩
  · exact Or.inl ⟨29, by norm_num [T]⟩
  · exact Or.inl ⟨37, by norm_num [T]⟩
  · exact Or.inl ⟨41, by norm_num [T]⟩
  · exact Or.inl ⟨47, by norm_num [T]⟩
  · exact Or.inl ⟨53, by norm_num [T]⟩
  · exact Or.inl ⟨61, by norm_num [T]⟩
  · exact Or.inl ⟨71, by norm_num [T]⟩
  · exact Or.inl ⟨79, by norm_num [T]⟩
  · exact Or.inl ⟨89, by norm_num [T]⟩
  · exact Or.inl ⟨97, by norm_num [T]⟩
  · exact Or.inl ⟨107, by norm_num [T]⟩
  · exact Or.inr ⟨79, by norm_num [T]⟩
  · exact Or.inl ⟨127, by norm_num [T]⟩
  · exact Or.inl ⟨139, by norm_num [T]⟩
  · exact Or.inl ⟨151, by norm_num [T]⟩
  · exact Or.inl ⟨163, by norm_num [T]⟩
  · exact Or.inl ⟨179, by norm_num [T]⟩
  · exact Or.inl ⟨191, by norm_num [T]⟩
  · exact Or.inl ⟨211, by norm_num [T]⟩
  · exact Or.inl ⟨223, by norm_num [T]⟩
  · exact Or.inl ⟨233, by norm_num [T]⟩
  · exact Or.inl ⟨251, by norm_num [T]⟩
  · exact Or.inl ⟨269, by norm_num [T]⟩
  · exact Or.inl ⟨281, by norm_num [T]⟩
  · exact Or.inl ⟨307, by norm_num [T]⟩
  · exact Or.inl ⟨317, by norm_num [T]⟩
  · exact Or.inl ⟨337, by norm_num [T]⟩
  · exact Or.inl ⟨353, by norm_num [T]⟩
  · exact Or.inl ⟨373, by norm_num [T]⟩
  · exact Or.inl ⟨397, by norm_num [T]⟩

theorem partC : ∀ k : ℕ, 2 ≤ k → k ≤ 40 → HasMul 3 (T (2 * k - 1)) (T (2 * k)) := by
  intro k h1 h2
  interval_cases k
  · exact ⟨3, by norm_num [T]⟩
  · exact ⟨7, by norm_num [T]⟩
  · exact ⟨11, by norm_num [T]⟩
  · exact ⟨17, by norm_num [T]⟩
  · exact ⟨23, by norm_num [T]⟩
  · exact ⟨31, by norm_num [T]⟩
  · exact ⟨41, by norm_num [T]⟩
  · exact ⟨53, by norm_num [T]⟩
  · exact ⟨67, by norm_num [T]⟩
  · exact ⟨79, by norm_num [T]⟩
  · exact ⟨97, by norm_num [T]⟩
  · exact ⟨109, by norm_num [T]⟩
  · exact ⟨127, by norm_num [T]⟩
  · exact ⟨149, by norm_num [T]⟩
  · exact ⟨167, by norm_num [T]⟩
  · exact ⟨191, by norm_num [T]⟩
  · exact ⟨211, by norm_num [T]⟩
  · exact ⟨239, by norm_num [T]⟩
  · exact ⟨263, by norm_num [T]⟩
  · exact ⟨293, by norm_num [T]⟩
  · exact ⟨317, by norm_num [T]⟩
  · exact ⟨347, by norm_num [T]⟩
  · exact ⟨379, by norm_num [T]⟩
  · exact ⟨409, by norm_num [T]⟩
  · exact ⟨443, by norm_num [T]⟩
  · exact ⟨479, by norm_num [T]⟩
  · exact ⟨521, by norm_num [T]⟩
  · exact ⟨557, by norm_num [T]⟩
  · exact ⟨593, by norm_num [T]⟩
  · exact ⟨631, by norm_num [T]⟩
  · exact ⟨673, by norm_num [T]⟩
  · exact ⟨719, by norm_num [T]⟩
  · exact ⟨761, by norm_num [T]⟩
  · exact ⟨809, by norm_num [T]⟩
  · exact ⟨853, by norm_num [T]⟩
  · exact ⟨907, by norm_num [T]⟩
  · exact ⟨953, by norm_num [T]⟩
  · exact ⟨1009, by norm_num [T]⟩
  · exact ⟨1061, by norm_num [T]⟩

theorem H1_holds : H1 := ⟨partA, partB, partC⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319506_c2.main := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases h : k ≤ 40
    · exact a1 k hk h
    · exact a2 k (by omega)
  · by_cases h : k ≤ 40
    · exact b1 k hk h
    · exact b2 k (by omega)
  · by_cases h : k ≤ 40
    · exact c1 k hk h
    · exact c2 k (by omega)

end OMA.R_oeis_a319506_c2_R1
