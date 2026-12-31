import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1

/-!
# Finite prime sieves for prepending threes

For a prime suffix p with d decimal digits, the candidate N at prefix length k satisfies
3N + 10^d = 10^(d+k) + 3p. Modulo a prime q at least seven, q divides N precisely when
the two sides without 3N are congruent. The phase j = d+k may be evaluated even at j < d.
Such a phase can be lifted to arbitrarily large positive prefix lengths.

H1 concerns actual prime witnesses for the first 377 prime indices. H2 tests every prime
divisor through one million for every prime suffix in this range of divisor sizes. H3
characterizes the fixed finite sieve, including a prime candidate that is itself within
the sieve. H4 concerns the remaining larger sieves and suffixes for which every phase
from zero to d has a divisor.

The length-zero obstruction for a prime suffix was observed by @xJayyman in note 695120.
-/
-- Credit: @rongou
-- uses note #695120

namespace OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1
open OeisA242775

/-- Every prime suffix from seven to 2592 has an actual prime concatenation. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p < 2593 →
    ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime

/-- A bounded positive prefix avoids every prime divisor through one million. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 1000000 →
    ∃ k : ℕ, 0 < k ∧ k ≤ 270 ∧ ∀ q : ℕ, q.Prime → q ≤ 1000000 → ¬q ∣ concatThrees k p

/-- For a fixed sieve, a survivor is either a small prime itself or belongs to a coprime
phase in one period. Every coprime phase lifts to arbitrarily large genuine lengths. -/
def H3 : Prop :=
  ∀ (p B : ℕ), p.Prime → 7 ≤ p →
    let d := max 1 (Nat.digits 10 p).length
    ((∃ k : ℕ, 0 < k ∧ ∀ q : ℕ, q.Prime → q ≤ B → q < concatThrees k p → ¬q ∣ concatThrees k p) ↔
      (∃ k : ℕ, 0 < k ∧ concatThrees k p ≤ B ∧ (concatThrees k p).Prime) ∨
      ∃ j < B.factorial, ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ B → ¬(10^j+3*p ≡ 10^d [MOD q])) ∧
    (∀ j : ℕ, (∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ B → ¬(10^j+3*p ≡ 10^d [MOD q])) →
      ∀ T : ℕ, ∃ k > T, ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ concatThrees k p)

/-- The open finite-cover problem after eliminating the certified ranges and virtual phases. -/
def H4 : Prop :=
  ∀ (p B : ℕ), p.Prime → 2593 ≤ p → 1000000 < B → p ≤ B →
    let d := max 1 (Nat.digits 10 p).length
    (∀ j ≤ d, ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ≤ B ∧ (10^j+3*p ≡ 10^d [MOD q])) →
    (∃ k : ℕ, 0 < k ∧ concatThrees k p ≤ B ∧ (concatThrees k p).Prime) ∨
    ∃ j < B.factorial, ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ B → ¬(10^j+3*p ≡ 10^d [MOD q])

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA242775_conjecture_R1_H2_R1.H1 := by
  intro finite small orbit remaining p hp large B
  have seven : 7≤p := by omega
  let d := max 1 (Nat.digits 10 p).length
  have spec := orbit p B hp seven
  by_cases known : p<2593
  · obtain ⟨k,hk,prime⟩ := finite p hp seven known
    refine ⟨k,hk,?_⟩
    intro q hq _ proper div
    rcases prime.eq_one_or_self_of_dvd q div with h | h <;> have z := hq.one_lt <;> omega
  by_cases anchor : ∃ j≤d,∀ q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^d [MOD q])
  · obtain ⟨j,_,good⟩ := anchor
    obtain ⟨k,hk,clear⟩ := spec.2 j good 0
    exact ⟨k,hk,fun q hq hB _ => clear q hq hB⟩
  have hit (j : ℕ) (hj : j≤d) :
      ∃q : ℕ,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q]) := by
    by_contra no
    exact anchor ⟨j,hj,fun q hq h7 hB congr => no ⟨q,hq,h7,hB,congr⟩⟩
  obtain ⟨q,hq,h7,hB,congr⟩ := hit d le_rfl
  have div : q∣3*p := by simpa only [Nat.add_sub_cancel_left] using congr.symm.dvd'
  have qp := (hq.dvd_mul.mp div).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  have pB : p≤B := by
    rcases hp.eq_one_or_self_of_dvd q qp with h | h <;> omega
  by_cases low : B≤1000000
  · obtain ⟨k,hk,_,clear⟩ := small p hp seven (pB.trans low)
    exact ⟨k,hk,fun t ht h _ => clear t ht (h.trans low)⟩
  · exact spec.1.mpr (remaining p B hp (by omega) (by omega) pB hit)

end OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1
