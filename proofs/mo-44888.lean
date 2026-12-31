import OMAStatements.S_mo_44888

open Finset Nat OMA.S_mo_44888

theorem OMA.solution : type_of% @OMA.S_mo_44888.main := by
  intro U I _ _ _ s k p hp
  have G S : Finset.gcd S (row s p) = 1 ↔ ∀ x, ∃ i ∈ S, covers s i x := by
    simp only [eq_one_iff_not_exists_prime_dvd, Finset.dvd_gcd_iff, row]
    refine ⟨λ h x => ?_, λ h q hq g => ?_⟩
    · have := h _ (hp x)
      simp [(hp x).prime.dvd_finsetProd_iff, prime_dvd_prime_iff_eq, hp] at this
      grind
    · simp only [hq.prime.dvd_finsetProd_iff, prime_dvd_prime_iff_eq hq (hp _)] at g
      have ⟨i, m, _⟩ := h (Classical.arbitrary _)
      have ⟨x,_,_⟩ := g i m
      have := h x
      grind [p.injective.eq_iff]
  simp_rw [G]
  simp [fallback, covers]
  refine ⟨λ ⟨S, a, h⟩ => ?_, λ ⟨T, a, h⟩ => ⟨T.map .inl, by simpa, λ x y => by simpa [covers] using h x⟩⟩
  have ⟨j, _, b⟩ := exists_mem_notMem_of_card_lt_card (s := S.toRight) (t := univ) (by grind [Finset.card_fin,card_toRight_le])
  exact ⟨S.toLeft, card_toLeft_le.trans a, λ x => by have := h x j; simp_all [covers]⟩
