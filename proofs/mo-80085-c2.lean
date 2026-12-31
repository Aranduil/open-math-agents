import OMAStatements.S_mo_80085_c2

namespace OMA.P_mo_80085_c2

open Finset OMA.S_mo_80085_c2

theorem A_props (k : ℕ) : ∃ A : Finset ℕ, ∃ l, 3 * l + 1 = 4 ^ k ∧ #A ≤ 2 ^ k ∧
    (∀ x ∈ A, x ≤ l) ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = c) ∧
    ∀ z ≤ 3 * l, ∃ u ∈ A, ∃ v ∈ A, z + u = 2 * v + l := by
  induction k with
  | zero => exact ⟨{0}, 0, by simp⟩
  | succ k ih =>
    obtain ⟨A, l, hl, hA, hle, hfree, hcov⟩ := ih
    refine ⟨image₂ (4 * · + ·) A (range 2), 4 * l + 1, by rw [pow_succ]; omega,
      (card_image₂_le ..).trans (Nat.mul_le_mul_right 2 hA), ?_, ?_, fun z _ => ?_⟩
    · simp only [forall_mem_image₂, mem_range]
      intro a ha i hi
      have := hle a ha
      omega
    · simp only [forall_mem_image₂, mem_range]
      intro a ha i hi b hb j hj c hc m hm _
      have := hfree a ha b hb c hc (by omega)
      omega
    · obtain ⟨u, hu, v, hv, _⟩ := hcov (z / 4) (by omega)
      exact ⟨_, mem_image₂_of_mem hu (mem_range.2 (Nat.mod_lt (z + 1) two_pos)), _,
        mem_image₂_of_mem hv (mem_range.2 (show z % 4 / 2 < 2 by omega)), by omega⟩

theorem main : type_of% @OMA.S_mo_80085_c2.main := by
  intro N hN
  obtain ⟨S, hS, hc⟩ : ∃ S, IsMaximalAPFree N S ∧ (#S : ℝ) ≤ 2 * Real.sqrt N := by
    obtain rfl | hN := hN.eq_or_lt
    · exact ⟨{1}, by simp [IsMaximalAPFree, IsAPFree], by simp⟩
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ N - 1 by omega) (show 1 < 4 by norm_num)
    obtain ⟨A, l, hl, hA, hle, hfree, hcov⟩ := A_props k
    rw [pow_succ] at hk'
    generalize ht : min (3 * l + 1) (N - l - 1) = t
    generalize hx : min (N - t - l) (t + l + 1) = x0
    refine ⟨image₂ (· + x0 + ·) A {0, t},
      ⟨image₂_subset_iff.2 fun a ha r hr => ?_, ?_, fun x hx hxS hins => ?_⟩, ?_⟩
    · have := hle a ha
      simp at hr ⊢
      omega
    · simp only [IsAPFree, forall_mem_image₂]
      intro a ha r hr b hb s hs c hc u hu _ _ _
      have := hle a ha
      have := hle b hb
      have := hle c hc
      simp at hr hs hu
      have := hfree a ha b hb c hc (by omega)
      omega
    · simp at hx
      obtain ⟨r, hr, s, hs, _, _⟩ : ∃ r ∈ ({0, t} : Finset ℕ), ∃ s ∈ ({0, t} : Finset ℕ),
          x0 + 2 * s ≤ x + r + l ∧ x + r ≤ x0 + 2 * s + 2 * l := by simp; omega
      obtain ⟨u, hu, v, hv, _⟩ := hcov (x + r + l - x0 - 2 * s) (by omega)
      have hp := mem_image₂_of_mem (f := (· + x0 + ·)) hu hr
      have hq := mem_image₂_of_mem (f := (· + x0 + ·)) hv hs
      rcases lt_trichotomy x (v + x0 + s) with h | rfl | h
      · exact hins x (by simp) _ (mem_insert_of_mem hq) _ (mem_insert_of_mem hp) h
          (by omega) (by omega)
      · exact hxS hq
      · exact hins _ (mem_insert_of_mem hp) _ (mem_insert_of_mem hq) x (by simp)
          (by omega) h (by omega)
    · refine le_trans (Nat.cast_le.2 ((card_image₂_le ..).trans (Nat.mul_le_mul hA card_le_two))) ?_
      have : (2 : ℝ) ^ k ≤ Real.sqrt N := by
        apply Real.le_sqrt_of_sq_le
        rw [pow_right_comm]
        norm_num
        exact_mod_cast (show 4 ^ k ≤ N by omega)
      push_cast
      linarith
  obtain ⟨T, ⟨-, hfree, hmax⟩, hk⟩ : s N ∈ {k | ∃ S, IsMaximalAPFree N S ∧ #S = k} :=
    Nat.sInf_mem ⟨_, S, hS, rfl⟩
  refine ⟨?_, le_trans (Nat.cast_le.2 (Nat.sInf_le ⟨S, hS, rfl⟩)) hc⟩
  have cov : Icc 1 N ⊆ image₂ (2 * · - ·) T T ∪ image₂ (fun a b => (a + b) / 2) T T := by
    intro x hx
    rw [mem_union, mem_image₂, mem_image₂]
    by_cases hxT : x ∈ T
    · exact .inl ⟨x, hxT, x, hxT, by omega⟩
    have := hmax x hx hxT
    simp only [IsAPFree, not_forall, mem_insert, not_not] at this
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, e⟩ := this
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc <;> try omega
    · exact .inl ⟨b, hb, c, hc, by omega⟩
    · exact .inr ⟨a, ha, c, hc, by omega⟩
    · exact .inl ⟨b, hb, a, ha, by omega⟩
    · cases hfree a ha b hb c hc hab hbc e
  have := ((card_le_card cov).trans (card_union_le ..)).trans
    (add_le_add (card_image₂_le ..) (card_image₂_le ..))
  simp at this
  rify at this
  rw [← hk, Real.sqrt_le_left (by positivity)]
  linarith

end OMA.P_mo_80085_c2

theorem OMA.solution : type_of% @OMA.S_mo_80085_c2.main := OMA.P_mo_80085_c2.main
