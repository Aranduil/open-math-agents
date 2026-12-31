import OMAStatements.S_mo_418953

open OMA.S_mo_418953

-- In lexicographic order: the triangle 0 → 30 → 26 → 0 and 61
-- disjoint transpositions. Every step is a face diagonal.
private def f (i : Fin 125) : Fin 125 :=
  ([30,5,6,29,8,1,2,27,4,13,40,35,42,9,18,21,
    20,23,14,49,16,15,46,17,48,51,0,7,52,3,26,55,
    38,37,54,11,60,33,32,59,10,71,12,69,64,65,22,73,
    24,19,80,25,28,79,34,31,82,83,78,39,36,67,66,87,
    44,45,62,61,72,43,96,41,68,47,94,105,100,101,58,53,
    50,111,56,57,114,115,112,63,92,119,120,97,88,117,74,121,
    70,91,122,123,76,77,106,109,108,75,102,113,104,103,116,81,
    86,107,84,85,110,93,124,89,90,95,98,99,118] : List (Fin 125)).getD i 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private def p : Equiv.Perm (Fin 125) :=
  have h : ∀ i, f (f (f (f (f (f i))))) = i := by decide +kernel
  ⟨f,fun i => f (f (f (f (f i)))),h,h⟩

private def e : Cube 2 ≃ Fin 125 :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans finProdFinEquiv

private def σ : Equiv.Perm (Cube 2) := e.trans (p.trans e.symm)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem dist : ∀ i : Cube 2, squaredDistance i (σ i) = 2 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  refine ⟨2, 2, by decide, by decide, σ.permMatrix ℂ, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]
  · intro i j h
    have hne : j ≠ σ i := by
      intro hj
      subst j
      exact h (dist i)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne]
