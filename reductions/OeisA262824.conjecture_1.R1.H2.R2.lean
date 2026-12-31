import OMAReductions.R_OeisA262824_conjecture_1_R1

-- Reduction OeisA262824.conjecture_1.R1.H2.R2 of step OeisA262824.conjecture_1.R1.H2
-- Credit: @hafidh561
-- The finite range n <= 32768 is proved here by a kernel-evaluated bitset (copied technique
-- from the merged reduction OeisA262824.conjecture_1.R2). The tail n > 32768 is split by
-- coefficient: H1 for m = 3, 4 and H2 for m = 5, 6.

namespace OMA.R_OeisA262824_conjecture_1_R1_H2_R2

def H1 : Prop := ∀ m ∈ ({3,4} : Finset ℕ), ∀ n : ℕ, 32768 < n → 0 < n →
    (∀ d : ℕ, 2 ≤ d → ¬ d^6 ∣ n) →
    (m = 6 → ∀ s q : ℕ, q ≤ 2*s^4 →
      (∀ p ∈ q.primeFactors, p % 4 = 3 → Even (padicValNat p q)) →
      n ≠ 24*s^6 + 36*s^2*q) →
    ∃ w x y z : ℕ, n = w^2 + x^3 + 2*y^3 + m*z^3

def H2 : Prop := ∀ m ∈ ({5,6} : Finset ℕ), ∀ n : ℕ, 32768 < n → 0 < n →
    (∀ d : ℕ, 2 ≤ d → ¬ d^6 ∣ n) →
    (m = 6 → ∀ s q : ℕ, q ≤ 2*s^4 →
      (∀ p ∈ q.primeFactors, p % 4 = 3 → Even (padicValNat p q)) →
      n ≠ 24*s^6 + 36*s^2*q) →
    ∃ w x y z : ℕ, n = w^2 + x^3 + 2*y^3 + m*z^3

theorem bitWitness (L : List ℕ) (f : ℕ → ℕ) (seed i : ℕ)
    (h : (L.foldr (fun u acc => (seed <<< f u) ||| acc) 0).testBit i = true) :
    ∃ u, f u ≤ i ∧ seed.testBit (i - f u) = true := by
  induction L with
  | nil => simp at h
  | cons u us ih =>
    simp only [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun p => ⟨u, p⟩) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small (m n : ℕ) (hm : m ∈ ({3,4,5,6} : Finset ℕ)) (hn : n ≤ 32768) :
    ∃ w x y z : ℕ, n = w^2 + x^3 + 2*y^3 + m*z^3 := by
  let addLayer (count : ℕ) (f : ℕ → ℕ) (seed : ℕ) :=
    (List.range count).foldr (fun u acc => (seed <<< f u) ||| acc) 0
  let squares := addLayer 182 (fun w => w^2) 1
  let first := addLayer 33 (fun x => x^3) squares
  let second := addLayer 26 (fun y => 2*y^3) first
  let allTerms := addLayer 23 (fun z => m*z^3) second
  have checkBits : allTerms % 2^32769 = 2^32769 - 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  have hbit := congrArg (fun a : ℕ => a.testBit n) checkBits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    show decide (n < 32769) = true by simp [show n < 32769 by omega],
    Bool.true_and] at hbit
  obtain ⟨z,hz,bz⟩ := bitWitness _ _ _ _ hbit
  obtain ⟨y,hy,by'⟩ := bitWitness _ _ _ _ bz
  obtain ⟨x,hx,bx⟩ := bitWitness _ _ _ _ by'
  obtain ⟨w,hw,bw⟩ := bitWitness _ _ _ _ bx
  change (1 : ℕ).testBit (n - m*z^3 - 2*y^3 - x^3 - w^2) = true at bw
  have last : n - m*z^3 - 2*y^3 - x^3 - w^2 < 1 := by
    have hb := Nat.testBit_two_pow_sub_one 1 (n - m*z^3 - 2*y^3 - x^3 - w^2)
    change (1 : ℕ).testBit _ = _ at hb
    rw [hb, decide_eq_true_eq] at bw
    exact bw
  exact ⟨w,x,y,z,by omega⟩

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_1_R1.H2 := by
  intro h1 h2 m hm n hn hprim h6
  by_cases hN : n ≤ 32768
  · exact small m n hm hN
  · have hlt : 32768 < n := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h1 3 (by simp) n hlt hn hprim h6
    · exact h1 4 (by simp) n hlt hn hprim h6
    · exact h2 5 (by simp) n hlt hn hprim h6
    · exact h2 6 (by simp) n hlt hn hprim h6

end OMA.R_OeisA262824_conjecture_1_R1_H2_R2
