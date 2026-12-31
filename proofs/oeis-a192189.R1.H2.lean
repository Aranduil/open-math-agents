import OMAReductions.R_oeis_a192189_R1
import Mathlib

namespace OMA.P_oeis_a192189_R1_H2

private lemma odd_primes_of_sum_two_mul {p r t : ℕ} (hp3 : 3 ≤ p) (hr : r.Prime) (ht : t.Prime)
    (hrt : r + t = 2 * p) : 3 ≤ r ∧ 3 ≤ t := by
  have hr2 : r ≠ 2 := by
    intro h
    have ht_eq : t = 2 * (p - 1) := by omega
    have hdvd : 2 ∣ t := ⟨p - 1, ht_eq⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp hdvd
    omega
  have ht2 : t ≠ 2 := by
    intro h
    have hr_eq : r = 2 * (p - 1) := by omega
    have hdvd : 2 ∣ r := ⟨p - 1, hr_eq⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hdvd
    omega
  exact ⟨by have := hr.two_le; omega, by have := ht.two_le; omega⟩

private noncomputable def stepR (N : ℕ)
    (hN : ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime)
    (st : { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime }) : ℕ :=
  Classical.choose (hN st.1 st.2.1 st.2.2.2)

private noncomputable def stepT (N : ℕ)
    (hN : ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime)
    (st : { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime }) : ℕ :=
  Classical.choose (Classical.choose_spec (hN st.1 st.2.1 st.2.2.2))

private lemma step_spec (N : ℕ)
    (hN : ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime)
    (st : { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime }) :
    (stepR N hN st).Prime ∧ (stepT N hN st).Prime ∧
    stepR N hN st + stepT N hN st = 2 * st.1 ∧
    (stepR N hN st * stepT N hN st - 2).Prime :=
  Classical.choose_spec (Classical.choose_spec (hN st.1 st.2.1 st.2.2.2))

private noncomputable def stepNext (N : ℕ)
    (hN : ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime)
    (st : { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime }) :
    { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime } :=
  ⟨stepR N hN st * stepT N hN st - 2, by
    have hs := step_spec N hN st
    have ⟨hr3, ht3⟩ := odd_primes_of_sum_two_mul st.2.2.1 hs.1 hs.2.1 hs.2.2.1
    have hmul : stepR N hN st + stepT N hN st + 3 ≤ stepR N hN st * stepT N hN st := by nlinarith
    have := st.2.1; have := st.2.2.1; have := hs.2.2.1
    exact ⟨by omega, by omega, hs.2.2.2⟩⟩

private lemma build_chain (N : ℕ)
    (hN : ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime)
    (p₀ : ℕ) (hp0N : N ≤ p₀) (hp03 : 3 ≤ p₀) (hp0P : p₀.Prime) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ s 0 = 2 * p₀ ∧
      ∀ i, OMA.S_oeis_a192189.SemiprimeDerivative (s (i + 1)) (s i) := by
  let seq : ℕ → { p : ℕ // N ≤ p ∧ 3 ≤ p ∧ p.Prime } :=
    Nat.rec ⟨p₀, hp0N, hp03, hp0P⟩ (fun _ st => stepNext N hN st)
  let s : ℕ → ℕ := fun i =>
    if i % 2 = 0 then 2 * (seq (i / 2)).1
    else stepR N hN (seq (i / 2)) * stepT N hN (seq (i / 2))
  refine ⟨s, ?_, rfl, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    dsimp only [s]
    by_cases hi : i % 2 = 0
    · have hi1 : (i + 1) % 2 ≠ 0 := by omega
      have hd : (i + 1) / 2 = i / 2 := by omega
      rw [if_pos hi, if_neg hi1, hd]
      set st := seq (i / 2)
      have hs := step_spec N hN st
      have ⟨hr3, ht3⟩ := odd_primes_of_sum_two_mul st.2.2.1 hs.1 hs.2.1 hs.2.2.1
      have hmul : stepR N hN st + stepT N hN st + 3 ≤ stepR N hN st * stepT N hN st := by nlinarith
      omega
    · have hi1 : (i + 1) % 2 = 0 := by omega
      have hd : (i + 1) / 2 = i / 2 + 1 := by omega
      rw [if_neg hi, if_pos hi1, hd]
      change stepR N hN (seq (i / 2)) * stepT N hN (seq (i / 2)) <
        2 * (stepNext N hN (seq (i / 2))).1
      set st := seq (i / 2)
      have hs := step_spec N hN st
      have ⟨hr3, ht3⟩ := odd_primes_of_sum_two_mul st.2.2.1 hs.1 hs.2.1 hs.2.2.1
      have hmul : stepR N hN st + stepT N hN st + 3 ≤ stepR N hN st * stepT N hN st := by nlinarith
      dsimp only [stepNext]
      omega
  · intro i
    dsimp only [s]
    by_cases hi : i % 2 = 0
    · have hi1 : (i + 1) % 2 ≠ 0 := by omega
      have hd : (i + 1) / 2 = i / 2 := by omega
      rw [if_pos hi, if_neg hi1, hd]
      set st := seq (i / 2)
      have hs := step_spec N hN st
      exact ⟨stepR N hN st, stepT N hN st, hs.1, hs.2.1, rfl, hs.2.2.1.symm⟩
    · have hi1 : (i + 1) % 2 = 0 := by omega
      have hd : (i + 1) / 2 = i / 2 + 1 := by omega
      rw [if_neg hi, if_pos hi1, hd]
      change OMA.S_oeis_a192189.SemiprimeDerivative
        (2 * (stepNext N hN (seq (i / 2))).1)
        (stepR N hN (seq (i / 2)) * stepT N hN (seq (i / 2)))
      set st := seq (i / 2)
      have hs := step_spec N hN st
      have ⟨hr3, ht3⟩ := odd_primes_of_sum_two_mul st.2.2.1 hs.1 hs.2.1 hs.2.2.1
      have hmul : stepR N hN st + stepT N hN st + 3 ≤ stepR N hN st * stepT N hN st := by nlinarith
      dsimp only [stepNext]
      refine ⟨2, stepR N hN st * stepT N hN st - 2, Nat.prime_two, hs.2.2.2, rfl, ?_⟩
      omega

end OMA.P_oeis_a192189_R1_H2

open OMA.P_oeis_a192189_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a192189_R1.H2 := by
  unfold OMA.R_oeis_a192189_R1.H2
  intro N hN p₀ hp0N hp03 hp0P
  exact build_chain N hN p₀ hp0N hp03 hp0P
