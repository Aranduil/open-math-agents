import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ) →
    (0xfffffffffffff7ffffffffffffffffffdb511958d5491a51dd10db581d511f58dfffdbffffffdfffffffdf7dffdfffff450004044004050044004504040005043f773f5ffd771f7ff75f3e53ff37ff5f8fbffbaf9f29ff9bffaf9fbb9faffebb774436d6075447d636d4465635524694ffd7cfddcfd7ff5dc7dffdd7cf94ffcd088a00080880080a0088008a0808000aee7ebffaee3effeebe7ca7fe6ffebe7eff7df7ff7fffff7fff6fffffff7fffff01141010001411140010110010140110635524694774436d6075447d636d44657fff6fffffff7fffffff7df7ff7fffffb03aa23eb1b6a232b1aa9234a3ba21b6ff7fffff7fff6fffffff7fffffff7df77ff75f3e53ff37ff5f3f773f5ffd771f000404400405004400450404000504458000a088a00080880080a0088008a080 : ℕ).testBit (([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ) →
    (0xfffffffffffff7ffffffffffffffffffdb511958d5491a51dd10db581d511f58dfffdbffffffdfffffffdf7dffdfffff450004044004050044004504040005043f773f5ffd771f7ff75f3e53ff37ff5f8fbffbaf9f29ff9bffaf9fbb9faffebb774436d6075447d636d4465635524694ffd7cfddcfd7ff5dc7dffdd7cf94ffcd088a00080880080a0088008a0808000aee7ebffaee3effeebe7ca7fe6ffebe7eff7df7ff7fffff7fff6fffffff7fffff01141010001411140010110010140110635524694774436d6075447d636d44657fff6fffffff7fffffff7df7ff7fffffb03aa23eb1b6a232b1aa9234a3ba21b6ff7fffff7fff6fffffff7fffffff7df77ff75f3e53ff37ff5f3f773f5ffd771f000404400405004400450404000504458000a088a00080880080a0088008a080 : ℕ).testBit (([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
