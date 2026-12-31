-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1
/-! Count the progression using injectivity of its positive-step parametrization. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1.H1 := by
  intro S k
  by_cases hk : k ≤ 1
  · exact ⟨fun _ => Or.inl hk, fun _ _ _ _ => hk⟩
  rw [or_iff_right hk]
  constructor
  · rintro hfree ⟨a, d, hd, hterms⟩
    let I : Set ℕ := {i | (i : ℕ∞) < k}
    let f : ℕ → ℕ := fun i => a + i * d
    have hinj : Function.Injective f := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hcard : I.encard = k := by
      cases k using ENat.recTopCoe with
      | top => simp [I, Set.encard_univ]
      | coe m =>
        have heq : I = ↑(Finset.range m) := by ext i; simp [I]
        rw [heq, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    apply hk (hfree (f '' I) ?_ ⟨a, d, ?_, ?_⟩)
    · rintro _ ⟨i, hi, rfl⟩
      exact hterms i hi
    · change (f '' I).encard = k
      rw [hinj.encard_image, hcard]
    · ext x
      simp [f, I]
  · rintro h t hsub ⟨a, d, hcard, heq⟩
    by_cases hd : d = 0
    · subst d
      rw [← hcard]
      change t.encard ≤ 1
      apply (Set.encard_le_encard (t := {a}) ?_).trans (Set.encard_singleton a).le
      rw [heq]
      rintro _ ⟨i, _, rfl⟩
      simp
    · exact False.elim (h ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi =>
        hsub (heq ▸ ⟨i, hi, rfl⟩)⟩)
