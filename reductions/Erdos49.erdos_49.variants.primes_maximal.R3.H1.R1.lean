import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R3
import Mathlib

/-! Sub-split of `Erdos49.erdos_49.variants.primes_maximal.R3.H1`: kernel check for `n ≤ 200`, open tail above. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1

private theorem block_0 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 24) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro h0 _; exact absurd h0 (by decide)
  · intro h0 _; exact absurd h0 (by decide)
  · intro h0 _; exact absurd h0 (by decide)
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 3) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 5) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 7) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 11) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 13) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 17) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 19) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 23) h1
  · intro _ _; decide +kernel

private theorem block_25 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 49) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 29) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 31) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 37) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 41) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 43) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 47) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel

private theorem block_50 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 74) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 53) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 59) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 61) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 67) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 71) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 73) h1
  · intro _ _; decide +kernel

private theorem block_75 (n : ℕ) (hlo : 75 ≤ n) (hhi : n ≤ 99) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 79) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 83) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 89) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 97) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel

private theorem block_100 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 124) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 101) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 103) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 107) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 109) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 113) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel

private theorem block_125 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 149) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 127) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 131) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 137) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 139) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 149) h1

private theorem block_150 (n : ℕ) (hlo : 150 ≤ n) (hhi : n ≤ 174) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 151) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 157) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 163) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 167) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 173) h1
  · intro _ _; decide +kernel

private theorem block_175 (n : ℕ) (hlo : 175 ≤ n) (hhi : n ≤ 199) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 179) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 181) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 191) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 193) h1
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 197) h1
  · intro _ _; decide +kernel
  · intro _ h1; exact absurd (by norm_num : Nat.Prime 199) h1

private theorem block_200 (n : ℕ) (hlo : 200 ≤ n) (hhi : n ≤ 200) :
    2 < n → ¬ n.Prime → n.totient.primeCounting < n.primeCounting := by
  interval_cases n
  · intro _ _; decide +kernel

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 2 < n → ¬ n.Prime →
  n.totient.primeCounting < n.primeCounting

def H2 : Prop := ∀ n : ℕ, 200 < n → 2 < n → ¬ n.Prime →
  n.totient.primeCounting < n.primeCounting

theorem H1_holds : H1 := by
  intro n hhi h0 h1
  rcases Nat.lt_or_ge n 25 with g24 | g24
  · exact block_0 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 50 with g49 | g49
  · exact block_25 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 75 with g74 | g74
  · exact block_50 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 100 with g99 | g99
  · exact block_75 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 125 with g124 | g124
  · exact block_100 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 150 with g149 | g149
  · exact block_125 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 175 with g174 | g174
  · exact block_150 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 200 with g199 | g199
  · exact block_175 n (by omega) (by omega) h0 h1
  exact block_200 n (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3.H1 := by
  intro hA hB n h0 h1
  by_cases hle : n ≤ 200
  · exact hA n hle h0 h1
  · exact hB n (by omega) h0 h1

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1
