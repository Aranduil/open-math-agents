import OMAReductions.R_oeis_a223893_R1_H2_R2_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

open Finset

/- For the upper bound on triples it suffices to count pairs of factors
together with a shift 0 or 2.  Once these are specified, the remaining
summand is determined.  We can even keep diagonal pairs in this count. -/
private def smallPairs : Finset (ℕ × ℕ) :=
  (range 20 ×ˢ range 40).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 ^ 2 < z.1 ^ 3 ∧
      z.1 * z.2 % 2 = 1 ∧ z.1 * z.2 < 400

private def slots (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (smallPairs ×ˢ ({0, 2} : Finset ℕ)).filter fun z =>
    let y := n - (z.1.1 * z.1.2 + z.2)
    2 < y ∧ y % 2 = 1 ∧ y ^ 2 < y.minFac ^ 5

private theorem checked :
    ∀ i : Fin 100,
      let N := 202 + 2 * i.val
      let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
      let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
      let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
      N * D N * D (N-2) * (2 * (slots N).card) ≤
        R.card^2 * (A N * D (N-2) + A (N-2) * D N) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a223893_R1_H2_R2_H2_R1.H1 := by
  intro N lo hi he
  let i : Fin 100 := ⟨(N - 202) / 2, by omega⟩
  have hn : 202 + 2 * i.val = N := by dsimp [i]; omega
  have h := checked i
  dsimp only at h
  rw [hn] at h
  refine le_trans ?_ h
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  let decode := fun z : (ℕ × ℕ) × ℕ => (z.1, N - (z.1.1 * z.1.2 + z.2))
  refine le_trans (card_le_card (t := (slots N).image decode) ?_) card_image_le
  rintro ⟨⟨p,q⟩,y⟩ hmem
  obtain ⟨_, ⟨⟨_, hy, odd, yo, _, hs⟩, hp, hq, hpq, hpow, hf⟩⟩ := mem_filter.mp hmem
  dsimp only at hs hpow odd hf hy yo hpq hp hq
  have hprod : p * q < 400 := by omega
  have pl : p < 20 := by
    by_contra! hb
    have := Nat.mul_le_mul hb (hb.trans hpq)
    omega
  have ql : q < 40 := by
    by_contra! hb
    by_cases h10 : 10 ≤ p
    · have := Nat.mul_le_mul h10 hb
      omega
    · have := Nat.pow_le_pow_left hb 2
      have := Nat.pow_le_pow_left (show p ≤ 9 by omega) 3
      omega
  have hm : (p,q) ∈ smallPairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr pl, mem_range.mpr ql⟩,
      hp, hq, hpq, hpow, odd, hprod⟩
  obtain ⟨s, hshift, hval⟩ : ∃ s ∈ ({0, 2} : Finset ℕ), N - (p*q+s) = y := by
    rcases hs with h0 | h2
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  refine mem_image.mpr ⟨((p,q),s), mem_filter.mpr ⟨mem_product.mpr ⟨hm,hshift⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [hval]
    exact ⟨hy, yo, hf⟩
  · exact Prod.ext rfl hval
