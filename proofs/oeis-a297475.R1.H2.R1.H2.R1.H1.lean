import OMAReductions.R_oeis_a297475_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a297475

/- Write the least preimage as 5^(e+1) * y. An odd totient of y would
let us drop y completely, giving a preimage only 5/4 times k. -/
private theorem eight_dvd {k : ℕ} (hm : sInf (S k) ∈ S k)
    (hlarge : 3*k < 2*sInf (S k)) (hf : 5 ∣ sInf (S k)) : 8 ∣ k := by
  have hp : Nat.Prime 5 := by decide
  obtain ⟨e, y, hy, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.1.ne' 5 hp.ne_one
  cases e with
  | zero =>
    rw [pow_zero, one_mul] at eq
    rw [eq] at hf
    exact (hy hf).elim
  | succ e =>
    have h := hm.2
    rw [eq, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hy).pow_left _),
      Nat.totient_prime_pow_succ hp] at h
    rcases Nat.even_or_odd y.totient with ⟨m,hm'⟩ | ho
    · refine ⟨5^e * m, ?_⟩
      rw [← h, hm']
      norm_num
      ring
    · rw [Nat.totient_eq_one_iff.mpr (Nat.odd_totient_iff.mp ho), mul_one] at h
      have hz : 5^(e+1) ∈ S k :=
        ⟨by positivity, (Nat.totient_prime_pow_succ hp e).trans h⟩
      have le := Nat.sInf_le hz
      rw [pow_succ] at le
      norm_num at h
      omega

/- For each remaining k, try preimages a*q with q prime. Once a is
chosen the only possible q coprime to a is k / φ(a) + 1. -/
private theorem small_preimage :
    ∀ i : Fin 38,
      let k := 304 + 8*i.val
      (3 ∣ k ∨ 5 ∣ k) →
      ∃ a ∈ ({1, 5, 7, 13, 25} : Finset ℕ),
        let q := k / a.totient + 1
        0 < a*q ∧ q.Prime ∧ a.Coprime q ∧ a.totient * (q-1) = k ∧ 2*(a*q) ≤ 3*k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a297475_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi hk hlarge _ hd hf _
  have hc := hk.1
  have hm := Nat.sInf_mem (Set.nonempty_of_ncard_ne_zero (s := S k) (by omega))
  have h8 := eight_dvd hm hlarge hf
  let i : Fin 38 := ⟨(k - 304) / 8, by omega⟩
  have he : 304 + 8*i.val = k := by dsimp [i]; omega
  have h := small_preimage i
  dsimp only at h
  rw [he] at h
  obtain ⟨a, _, hpos, hq, hcop, htot, hle⟩ := h hd
  have hz : a * (k / a.totient + 1) ∈ S k := by
    refine ⟨hpos, ?_⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime hq, htot]
  have := Nat.sInf_le hz
  omega
