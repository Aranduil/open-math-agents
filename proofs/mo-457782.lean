import OMAStatements.S_mo_457782
open OMA.S_mo_457782
theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  intro k L _ _ _ _
  classical
  let m (l : L) : Characters k L := ⟨AddMonoidAlgebra.single l 1, by
    refine ⟨by simp, fun i j => ?_⟩
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all <;> grind⟩
  have hsur : Function.Surjective m := by
    rintro ⟨f,hc,hd⟩
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
      by_contra! h
      simp [show f.coeff = 0 from Finsupp.ext h] at hc
    refine ⟨i, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_))⟩
    by_cases hij : i = j
    · subst j
      have hh : f.coeff i * f.coeff i = f.coeff i * 1 := by simpa using hd i i
      simp [m, mul_left_cancel₀ hi hh]
    · have hh := hd i j
      simp [hij, hi] at hh
      simp [m, hij, hh]
  exact ⟨.ofBijective m ⟨fun i j h => AddMonoidAlgebra.single_left_injective one_ne_zero (congrArg Subtype.val h), hsur⟩,
    fun _ => rfl, fun i j => by change AddMonoidAlgebra.single (i+j) (1:k) = .single i 1 * .single j 1; simp⟩
