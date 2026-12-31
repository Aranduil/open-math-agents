import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([2047,2887,3695,3775,3943,4031,4095,4123,4319,4655,4719,5343,5823,6079,6171,6247,6367,6503,6555,6703,6847,7015,7103,7167,7195,7487,7579,7727,8095,8191] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0xffffffffffffffffffffffffffffffff4c4c4c5040505c504c5c5c500c5c5c5004c4c4c5040505c504c5c5c500c5c5c57141317171403171714131313141014126262820282e28262e2e28062e2e282617171413131314101417141317171403ffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5c98b8b8a018b8b8a0989898a080a0b8a0080a0b8a098b8b8a018b8b8a0989898a5c504c5c5c500c5c5c504c4c4c504050b8a098b8b8a018b8b8a0989898a080a0820282e28262e2e28062e2e282626262080a0b8a098b8b8a018b8b8a0989898a5c5c500c5c5c504c4c4c5040505c504c410141714131717140317171413131310505c504c5c5c500c5c5c504c4c4c504b8a018b8b8a0989898a080a0b8a098b8b8a018b8b8a0989898a080a0b8a098b88b8b8a018b8b8a0989898a080a0b8a0962e2e282626262820282e28262e2e2805c500c5c5c504c4c4c5040505c504c5c8b8a018b8b8a0989898a080a0b8a098bfffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2efffffffffffffffffffffffffbffffffc4c4c5040505c504c5c5c500c5c5c504a0989898a080a0b8a098b8b8a018b8b840505c504c5c5c500c5c5c504c4c4c50ffffffffffffffefffffffffffffffff (128 * L.idxOf (n % 8192) + n % 1048576 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([2047,2887,3695,3775,3943,4031,4095,4123,4319,4655,4719,5343,5823,6079,6171,6247,6367,6503,6555,6703,6847,7015,7103,7167,7195,7487,7579,7727,8095,8191] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0xffffffffffffffffffffffffffffffff4c4c4c5040505c504c5c5c500c5c5c5004c4c4c5040505c504c5c5c500c5c5c57141317171403171714131313141014126262820282e28262e2e28062e2e282617171413131314101417141317171403ffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5c98b8b8a018b8b8a0989898a080a0b8a0080a0b8a098b8b8a018b8b8a0989898a5c504c5c5c500c5c5c504c4c4c504050b8a098b8b8a018b8b8a0989898a080a0820282e28262e2e28062e2e282626262080a0b8a098b8b8a018b8b8a0989898a5c5c500c5c5c504c4c4c5040505c504c410141714131717140317171413131310505c504c5c5c500c5c5c504c4c4c504b8a018b8b8a0989898a080a0b8a098b8b8a018b8b8a0989898a080a0b8a098b88b8b8a018b8b8a0989898a080a0b8a0962e2e282626262820282e28262e2e2805c500c5c5c504c4c4c5040505c504c5c8b8a018b8b8a0989898a080a0b8a098bfffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2efffffffffffffffffffffffffbffffffc4c4c5040505c504c5c5c500c5c5c504a0989898a080a0b8a098b8b8a018b8b840505c504c5c5c500c5c5c504c4c4c50ffffffffffffffefffffffffffffffff (128 * L.idxOf (n % 8192) + n % 1048576 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
