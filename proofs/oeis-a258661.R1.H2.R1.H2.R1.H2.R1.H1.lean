import OMAReductions.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a258661_R1_H2_R1_H2_R1_H2_R1_H1

def P : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

def spikes (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := spikes d k
    if 202000 < d * 2 ^ k then w else w ||| (w <<< (d * 2 ^ k))

theorem spikes_bit (d k i : ℕ) (hi : i < 2 ^ k) (hb : d * i ≤ 202000) :
    (spikes d k).testBit (d * i) = true := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [spikes]
  | succ k ih =>
    rw [pow_succ] at hi
    rw [spikes]
    by_cases h : i < 2 ^ k
    · have hw := ih i h hb
      split
      · exact hw
      · simp [Nat.testBit_or, hw]
    · have hl : d * 2 ^ k ≤ d * i := Nat.mul_le_mul_left d (by omega)
      rw [if_neg (by omega), Nat.testBit_or]
      have hw := ih (i - 2 ^ k) (by omega) (by rw [Nat.mul_sub]; omega)
      rw [Nat.mul_sub] at hw
      simp [Nat.testBit_shiftLeft, hl, hw]

def sieve : List ℕ → ℕ
  | [] => 0
  | d :: ds => spikes d 18 ||| sieve ds

def bad : ℕ := sieve (List.range' 2 448)

theorem sieve_bit (ds : List ℕ) (d i : ℕ) (hd : d ∈ ds) (hi : i < 2 ^ 18)
    (hb : d * i ≤ 202000) : (sieve ds).testBit (d * i) = true := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    rw [sieve, Nat.testBit_or]
    rcases List.mem_cons.mp hd with h | h
    · subst a
      simp [spikes_bit d 18 i hi hb]
    · simp [ih h]

theorem bad_bit (q : ℕ) (hlo : 2 ≤ q) (hhi : q ≤ 202000) (hn : ¬ q.Prime) :
    bad.testBit q = true := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  rw [pow_two] at hs
  have hd := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hu : q.minFac < 450 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hm : q.minFac ∈ List.range' 2 448 := List.mem_range'_1.mpr ⟨hd, by omega⟩
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hi : q / q.minFac < 2 ^ 18 := by
    have := Nat.div_le_self q q.minFac
    omega
  have ht := sieve_bit _ _ _ hm hi (by rw [he]; exact hhi)
  rw [he] at ht
  exact ht

def hits : List ℕ → ℕ
  | [] => spikes 1 17
  | p :: ps => (bad >>> (101000 - p * p)) &&& hits ps

theorem P_spec : ∀ p ∈ P, Nat.Prime p ∧ p * p ≤ 60000 := by decide +kernel

theorem hits_bit (ps : List ℕ) (i : ℕ) (hi : i ≤ 101000)
    (hp : ∀ p ∈ ps, p * p ≤ 60000)
    (hn : ∀ p ∈ ps, ¬ Nat.Prime (101000 + i - p * p)) :
    (hits ps).testBit i = true := by
  induction ps with
  | nil =>
    simpa [hits] using spikes_bit 1 17 i (by omega) (by omega)
  | cons p ps ih =>
    have hb := hp p (by simp)
    have hq := bad_bit (101000 + i - p * p) (by omega) (by omega) (hn p (by simp))
    have hr := ih (fun r h => hp r (List.mem_cons_of_mem _ h))
      (fun r h => hn r (List.mem_cons_of_mem _ h))
    rw [hits, Nat.testBit_and, Nat.testBit_shiftRight]
    rw [Bool.and_eq_true]
    refine ⟨?_, hr⟩
    convert hq using 2 <;> omega

theorem certificate : (spikes 6 15 &&& hits P) % (2 ^ 101001) = 0 := by
  decide +kernel

end OMA.P_oeis_a258661_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a258661_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1.H1
  intro n hlo hhi hmod
  obtain ⟨k, rfl, hk⟩ : ∃ k, n = 101000 + 6 * k ∧ k ≤ 16833 :=
    ⟨(n - 101000) / 6, by omega, by omega⟩
  by_contra hn
  have hall : ∀ p ∈ P, ¬ Nat.Prime (101000 + 6 * k - p * p) := by
    intro p hp hq
    obtain ⟨hpr, hb⟩ := P_spec p hp
    apply hn
    unfold OMA.S_oeis_a258661.Rep
    refine ⟨p, 101000 + 6 * k - p * p, hpr, hq, ?_⟩
    rw [pow_two]
    omega
  have hh := hits_bit P (6 * k) (by omega) (fun p hp => (P_spec p hp).2) hall
  have hs := spikes_bit 6 15 k (by omega) (by omega)
  have hc := congrArg (fun m : ℕ => m.testBit (6 * k)) certificate
  simp [Nat.testBit_mod_two_pow, Nat.testBit_and, hs, hh, show 6 * k < 101001 by omega] at hc
