import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1
import Mathlib

/-! Sub-split of `Erdos49.erdos_49.variants.primes_maximal.R2.H2.R1.H1`: explicit witnesses for `c ≤ 300`, open tail above. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1_H1_R1

private theorem block_0 (c : ℕ) (hlo : 0 ≤ c) (hhi : c ≤ 24) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro h0 _ _; exact absurd h0 (by decide)
  · intro h0 _ _; exact absurd h0 (by decide)
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 2) h1
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 3) h1
  · intro _ _ h2; exact absurd ⟨2, by norm_num, by norm_num⟩ h2
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 5) h1
  · intro _ _ _; exact ⟨3, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 7) h1
  · intro _ _ _; exact ⟨5, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ h2; exact absurd ⟨3, by norm_num, by norm_num⟩ h2
  · intro _ _ _; exact ⟨5, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 11) h1
  · intro _ _ _; exact ⟨5, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 13) h1
  · intro _ _ _; exact ⟨7, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 17) h1
  · intro _ _ _; exact ⟨7, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 19) h1
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨13, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 23) h1
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_25 (c : ℕ) (hlo : 25 ≤ c) (hhi : c ≤ 49) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ h2; exact absurd ⟨5, by norm_num, by norm_num⟩ h2
  · intro _ _ _; exact ⟨13, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨19, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨13, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 29) h1
  · intro _ _ _; exact ⟨11, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 31) h1
  · intro _ _ _; exact ⟨17, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨23, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨17, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨13, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 37) h1
  · intro _ _ _; exact ⟨19, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨17, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 41) h1
  · intro _ _ _; exact ⟨13, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 43) h1
  · intro _ _ _; exact ⟨23, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨23, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 47) h1
  · intro _ _ _; exact ⟨17, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ h2; exact absurd ⟨7, by norm_num, by norm_num⟩ h2

private theorem block_50 (c : ℕ) (hlo : 50 ≤ c) (hhi : c ≤ 74) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨23, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 53) h1
  · intro _ _ _; exact ⟨19, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 59) h1
  · intro _ _ _; exact ⟨17, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 61) h1
  · intro _ _ _; exact ⟨31, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨23, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 67) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨47, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 71) h1
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 73) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_75 (c : ℕ) (hlo : 75 ≤ c) (hhi : c ≤ 99) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 79) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 83) h1
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨43, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 89) h1
  · intro _ _ _; exact ⟨29, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨47, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨47, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 97) h1
  · intro _ _ _; exact ⟨43, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_100 (c : ℕ) (hlo : 100 ≤ c) (hhi : c ≤ 124) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 101) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 103) h1
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 107) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 109) h1
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 113) h1
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ h2; exact absurd ⟨11, by norm_num, by norm_num⟩ h2
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_125 (c : ℕ) (hlo : 125 ≤ c) (hhi : c ≤ 149) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨101, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨37, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 127) h1
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 131) h1
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨109, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 137) h1
  · intro _ _ _; exact ⟨47, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 139) h1
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨71, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨113, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 149) h1

private theorem block_150 (c : ℕ) (hlo : 150 ≤ c) (hhi : c ≤ 174) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨41, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 151) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 157) h1
  · intro _ _ _; exact ⟨79, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨107, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨137, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 163) h1
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 167) h1
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ h2; exact absurd ⟨13, by norm_num, by norm_num⟩ h2
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨109, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 173) h1
  · intro _ _ _; exact ⟨59, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_175 (c : ℕ) (hlo : 175 ≤ c) (hhi : c ≤ 199) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 179) h1
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 181) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨163, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨109, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 191) h1
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 193) h1
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 197) h1
  · intro _ _ _; exact ⟨61, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 199) h1

private theorem block_200 (c : ℕ) (hlo : 200 ≤ c) (hhi : c ≤ 224) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨137, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨101, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨173, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨163, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨103, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨137, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨181, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨53, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 211) h1
  · intro _ _ _; exact ⟨107, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨107, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨173, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨181, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨109, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨193, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 223) h1
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_225 (c : ℕ) (hlo : 225 ≤ c) (hhi : c ≤ 249) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨113, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 227) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 229) h1
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨113, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 233) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨191, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨157, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 239) h1
  · intro _ _ _; exact ⟨67, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 241) h1
  · intro _ _ _; exact ⟨113, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨163, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨173, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨223, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨167, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_250 (c : ℕ) (hlo : 250 ≤ c) (hhi : c ≤ 274) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨101, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 251) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨223, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨131, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨131, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 257) h1
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨223, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨173, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨131, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 263) h1
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨211, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨109, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨179, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨137, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 269) h1
  · intro _ _ _; exact ⟨73, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 271) h1
  · intro _ _ _; exact ⟨131, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨137, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_275 (c : ℕ) (hlo : 275 ≤ c) (hhi : c ≤ 299) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨211, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 277) h1
  · intro _ _ _; exact ⟨139, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨181, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 281) h1
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 283) h1
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨127, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨241, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨97, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ h2; exact absurd ⟨17, by norm_num, by norm_num⟩ h2
  · intro _ _ _; exact ⟨113, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨193, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ h1 _; exact absurd (by norm_num : Nat.Prime 293) h1
  · intro _ _ _; exact ⟨89, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨233, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨181, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨149, by norm_num, by decide +kernel, by norm_num⟩
  · intro _ _ _; exact ⟨269, by norm_num, by decide +kernel, by norm_num⟩

private theorem block_300 (c : ℕ) (hlo : 300 ≤ c) (hhi : c ≤ 300) :
    1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  interval_cases c
  · intro _ _ _; exact ⟨83, by norm_num, by decide +kernel, by norm_num⟩

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → 1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → 1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c

theorem H1_holds : H1 := by
  intro c hhi h0 h1 h2
  rcases Nat.lt_or_ge c 25 with g24 | g24
  · exact block_0 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 50 with g49 | g49
  · exact block_25 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 75 with g74 | g74
  · exact block_50 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 100 with g99 | g99
  · exact block_75 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 125 with g124 | g124
  · exact block_100 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 150 with g149 | g149
  · exact block_125 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 175 with g174 | g174
  · exact block_150 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 200 with g199 | g199
  · exact block_175 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 225 with g224 | g224
  · exact block_200 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 250 with g249 | g249
  · exact block_225 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 275 with g274 | g274
  · exact block_250 c (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge c 300 with g299 | g299
  · exact block_275 c (by omega) (by omega) h0 h1 h2
  exact block_300 c (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1.H1 := by
  intro hA hB c h0 h1 h2
  by_cases hle : c ≤ 300
  · exact hA c hle h0 h1 h2
  · exact hB c (by omega) h0 h1 h2

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1_H1_R1
