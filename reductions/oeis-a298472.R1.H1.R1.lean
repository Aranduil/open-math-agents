import OMAReductions.R_oeis_a298472_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a298472_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (_root_.OMA.S_oeis_a298472.IsNontrivialBinomial n ∧ _root_.OMA.S_oeis_a298472.IsNontrivialBinomial (n - 1)) →
      (n = 21 ∨ n = 36 ∨ n = 56 ∨ n = 253 ∨ n = 496 ∨ n = 561 ∨ n = 1771 ∨ n = 2926 ∨
      n = 3655 ∨ n = 5985 ∨ n = 26335 ∨ n = 2895621 ∨ n = 2919736 ∨ n = 6471003 ∨
      n = 21474181 ∨ n = 48792381 ∨ n = 346700278 ∨ n = 402073903 ∨ n = 1260501229261 ∨
      n = 12864662659597529)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (_root_.OMA.S_oeis_a298472.IsNontrivialBinomial n ∧ _root_.OMA.S_oeis_a298472.IsNontrivialBinomial (n - 1)) →
      (n = 21 ∨ n = 36 ∨ n = 56 ∨ n = 253 ∨ n = 496 ∨ n = 561 ∨ n = 1771 ∨ n = 2926 ∨
      n = 3655 ∨ n = 5985 ∨ n = 26335 ∨ n = 2895621 ∨ n = 2919736 ∨ n = 6471003 ∨
      n = 21474181 ∨ n = 48792381 ∨ n = 346700278 ∨ n = 402073903 ∨ n = 1260501229261 ∨
      n = 12864662659597529)

theorem main : H1 → H2 → OMA.R_oeis_a298472_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a298472_R1_H1_R1
