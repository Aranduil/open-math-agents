import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1_H1

-- For the numbers tested below, every proper least prime factor is at most 29.
private def sieve (n : ℕ) : Bool :=
  (List.range 28).all fun d => n % (d + 2) != 0

private theorem sieve_prime {n : ℕ} (lo : 2 ≤ n) (hi : n < 900) (hs : sieve n) :
    n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d h₂ hd hdvd
  have hu := (Nat.sqrt_lt.mpr hi : n.sqrt < 30)
  have h := List.all_eq_true.mp hs (d - 2) (List.mem_range.mpr (by omega))
  have hn : n % (d - 2 + 2) ≠ 0 := by simpa using h
  rw [Nat.sub_add_cancel h₂] at hn
  exact hn (Nat.mod_eq_zero_of_dvd hdvd)

-- The first orientation suffices for every odd center, even without
-- the compositeness, nondivisibility and small-prime filters.
private theorem blocks (b : Fin 20) : ∀ i : Fin 10, ∃ j : Fin 22,
    let m := 403 + 2 * (10 * b.val + i.val)
    let k := j.val + 1
    sieve (m - 2 * k) ∧ sieve (m + 4 * k) ∧ k.Coprime m := by
  fin_cases b <;> decide +kernel

theorem bounded_displacement (m : ℕ) (lo : 401 < m) (hi : m ≤ 802) (odd : m % 2 = 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 22 ∧ k.Coprime m ∧
      97 < m - 2 * k ∧ (m - 2 * k).Prime ∧ (m + 4 * k).Prime := by
  let b : Fin 20 := ⟨((m - 403) / 2) / 10, by omega⟩
  let i : Fin 10 := ⟨((m - 403) / 2) % 10, by omega⟩
  obtain ⟨j, hj⟩ := blocks b i
  have hm : 403 + 2 * (10 * b.val + i.val) = m := by dsimp [b, i]; omega
  dsimp only at hj
  rw [hm] at hj
  exact ⟨j.val + 1, by omega, by omega, hj.2.2, by omega,
    sieve_prime (by omega) (by omega) hj.1, sieve_prime (by omega) (by omega) hj.2.1⟩

end OMA.P_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi odd _ _ _
  obtain ⟨k, hk, _, hc, hp⟩ :=
    OMA.P_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1_H1.bounded_displacement m lo hi odd
  exact ⟨k, hk, hc, Or.inl hp⟩
