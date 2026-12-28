import OMAStatements.S_oeis_a227284

theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by simp, 199, fun i hi => by interval_cases i <;> norm_num⟩, fun d ⟨hd, p, hp⟩ => ?_⟩
  by_contra! hlt
  have h0 : p.Prime := by simpa using hp 0
  have h9 : 9 ≤ p := by
    by_contra! h
    exact Nat.not_prime_mul h0.ne_one (by omega : 1 + d ≠ 1) (by rw [mul_add, mul_one]; exact hp p h)
  have key : ∀ q, q.Prime ∧ q < 9 → q ∣ d := fun q ⟨hq, hq'⟩ => by
    have := Fact.mk hq
    by_contra h
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ ((ZMod.val_lt (-p / d : ZMod q)).trans hq'))).1 (by
      simp [← ZMod.natCast_eq_zero_iff, div_mul_cancel₀ _ ((ZMod.natCast_eq_zero_iff _ _).not.2 h)])
    omega
  have := key 2 (by decide)
  have := key 3 (by decide)
  have := key 5 (by decide)
  have := key 7 (by decide)
  omega
