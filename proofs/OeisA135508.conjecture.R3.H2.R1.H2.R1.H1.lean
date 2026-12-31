import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H2_R1

/-!
For a composite m in the given interval its least prime factor q is
less than 25. For each possible q, choose a prime s at most 83 such that
s minus two is not prime and s plus two is a multiple of q. This works
independently of the number of prime factors of m and of primality of m + 2.
-/

private def companion (q : ℕ) : ℕ :=
  match q with
  | 2 => 2
  | 3 => 37
  | 5 => 3
  | 7 => 47
  | 11 => 53
  | 13 => 11
  | 17 => 83
  | 19 => 17
  | 23 => 67
  | _ => 0

private lemma companion_spec : ∀ q : Fin 25, q.val.Prime →
    let s := companion q.val
    s.Prime ∧ s ≤ 83 ∧ ¬ (s - 2).Prime ∧ q.val ∣ s + 2 := by
  decide

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hcomposite _ _ _
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsmall : m.minFac < 25 := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hcomposite
    nlinarith
  obtain ⟨hp, hle, hn, hd⟩ := companion_spec ⟨m.minFac, hsmall⟩ hq
  exact ⟨m.minFac, companion m.minFac, hq, Nat.minFac_dvd m, hp,
    lt_of_le_of_lt hle (by omega), hn, hd⟩
