import OMAStatements.S_mo_152726
open OMA.S_mo_152726
def g : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
def h : GL (Fin 2) (ZMod 3) := ⟨!![1, 0; 0, 2], !![1, 0; 0, 2], by decide, by decide⟩
lemma g_mem : g ∈ Gamma 2 1 3 := by
  intro i hi
  have : i = 0 := Fin.ext (by omega)
  subst this
  decide
lemma h_mem : h ∈ Gamma 2 1 3 := by
  intro i hi
  have : i = 0 := Fin.ext (by omega)
  subst this
  decide
lemma gh_ne : g * h ≠ h * g := by
  intro e
  have := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) e
  revert this
  decide
lemma comm_target (x y : Multiplicative (Fin 1 → ZMod 3) × GL (Fin (2 - 1)) (ZMod 3)) :
    x * y = y * x := by
  refine Prod.ext (mul_comm _ _) ?_
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152726.main) := by
  intro hall
  obtain ⟨e⟩ := hall 3 2 1 (by norm_num) le_rfl (by norm_num)
  apply gh_ne
  have h1 : (⟨g, g_mem⟩ : Gamma 2 1 3) * ⟨h, h_mem⟩ = ⟨h, h_mem⟩ * ⟨g, g_mem⟩ := by
    apply e.injective
    rw [map_mul, map_mul, comm_target]
  exact congrArg Subtype.val h1
