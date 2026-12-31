import OMAStatements.S_mo_337929

open OMA.S_mo_337929 Projectivization Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  refine ⟨fun p => by simp [glAct], fun A B => ind fun _ _ => (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp⟩,
    fun A => ⟨fun h => ?_, fun ⟨c, hc⟩ => ind fun v hv =>
      (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, by simp [hc]⟩⟩⟩
  have hs (v) (hv : v ≠ 0) : ∃ c : ℂˣ, c • v = A.val *ᵥ v :=
    (mk_eq_mk_iff ℂ _ _ _ _).1 (h (mk ℂ v hv))
  choose c hc using fun j : Fin n => hs (Pi.single j 1) (by simp)
  have hA : A.val = diagonal fun j => (c j : ℂ) :=
    ext_of_mulVec_single fun j => by simp [← hc j, Units.smul_def, ← Pi.single_smul]
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd⟩ := hs 1 one_ne_zero
  simp [hA, funext_iff, mulVec_diagonal, Units.smul_def] at hd
  exact ⟨d, by simp [hA, ← hd, smul_one_eq_diagonal]⟩
