import OMAReductions.R_oeis_a066426_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
The inequality holds throughout the interval, without either restriction on
prime factors. To evaluate totients in the kernel, remove one prime factor at a
time. Every composite below 625 has a prime factor below 25.
-/

namespace ShiftFifteen

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def pick (n : ℕ) : ℕ :=
  (smallPrimes.find? fun p => n % p == 0).getD n

private theorem pick_spec {n : ℕ} (hn : 1 < n) (hb : n < 625) :
    (pick n).Prime ∧ pick n ∣ n := by
  unfold pick
  cases e : smallPrimes.find? (fun p => n % p == 0) with
  | some p =>
    have h := List.mem_of_find?_eq_some e
    have found := List.find?_some e
    have hd : n % p = 0 := eq_of_beq found
    change p.Prime ∧ p ∣ n
    refine ⟨?_, Nat.dvd_of_mod_eq_zero hd⟩
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | none =>
    change n.Prime ∧ n ∣ n
    refine ⟨?_, dvd_refl _⟩
    by_contra bad
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) bad
    have hlt : n.minFac < 25 := by nlinarith
    have table : ∀ i : Fin 25, Nat.Prime i.val → i.val ∈ smallPrimes := by decide +kernel
    have hm : n.minFac ∈ smallPrimes := table ⟨_, hlt⟩ (Nat.minFac_prime (by omega))
    exact List.find?_eq_none.mp e _ hm (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))

private def phi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, n =>
    if n = 1 then 1 else
      let p := pick n
      let m := n / p
      (if m % p = 0 then p else p - 1) * phi d m

private theorem correct (d n : ℕ) (pos : 0 < n) (hb : n < 625) (bd : n ≤ 2 ^ d) :
    phi d n = n.totient := by
  induction d generalizing n with
  | zero =>
    have : n = 1 := by rw [pow_zero] at bd; omega
    simp [this, phi]
  | succ d ih =>
    by_cases e : n = 1
    · simp [phi, e]
    rw [phi, if_neg e]
    let p := pick n
    let m := n / p
    obtain ⟨hp, dv⟩ := pick_spec (by omega : 1 < n) hb
    have he : p * m = n := Nat.mul_div_cancel' dv
    have hl : 2 * m ≤ n := (Nat.mul_le_mul_right m hp.two_le).trans_eq he
    have hm : 0 < m := Nat.pos_of_ne_zero fun f => by rw [f, mul_zero] at he; omega
    rw [pow_succ] at bd
    change (if m % p = 0 then p else p - 1) * phi d m = n.totient
    rw [ih m hm (by omega) (by omega)]
    calc
      _ = (p * m).totient := by
        by_cases h : p ∣ m
        · rw [if_pos (Nat.mod_eq_zero_of_dvd h)]
          exact (Nat.totient_mul_of_prime_of_dvd hp h).symm
        · rw [if_neg (mt Nat.dvd_of_mod_eq_zero h)]
          exact (Nat.totient_mul_of_prime_of_not_dvd hp h).symm
      _ = n.totient := by rw [he]

private theorem checked (j : Fin 7) : ∀ i : Fin 43,
    let k := 302 + 43 * j.val + i.val
    phi 10 (15 + k) ≠ phi 10 15 + phi 10 k := by
  fin_cases j <;> decide +kernel

end ShiftFifteen

open ShiftFifteen

theorem OMA.solution : OMA.R_oeis_a066426_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _ _
  let j : Fin 7 := ⟨(k - 302) / 43, by omega⟩
  let i : Fin 43 := ⟨(k - 302) % 43, by omega⟩
  have e : 302 + 43 * j.val + i.val = k := by dsimp [j, i]; omega
  have h := checked j i
  dsimp only at h
  rw [e, correct 10 (15 + k) (by omega) (by omega) (by omega),
      correct 10 15 (by decide) (by decide) (by decide),
      correct 10 k (by omega) (by omega) (by omega)] at h
  exact h
