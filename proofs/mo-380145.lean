import OMAStatements.S_mo_380145

namespace OMA.S_mo_380145

lemma conv_cons (x y : Letter) (xs ys : List Letter) :
    convolution (x :: xs) (y :: ys) = (some x, some y) :: convolution xs ys := by
  simp [convolution, List.zipWithAll]

lemma conv_rep (k : ℕ) (x y : Letter) (xs ys : List Letter) :
    convolution (List.replicate k x ++ xs) (List.replicate k y ++ ys)
      = List.replicate k (some x, some y) ++ convolution xs ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, conv_cons, ih]

def U (i j : ℕ) : List Letter :=
  [.one] ++ List.replicate i .aInv ++ List.replicate j .bInv ++ [.one]
def V (i j : ℕ) : List Letter :=
  [.one] ++ List.replicate i .bInv ++ List.replicate j .aInv ++ [.one]

lemma conv_UV (i j : ℕ) : convolution (U i j) (V i j) =
    ((some .one, some .one) :: List.replicate i (some .aInv, some .bInv)) ++
      (List.replicate j (some .bInv, some .aInv) ++ [(some .one, some .one)]) := by
  simp only [U, V, conv_cons, List.cons_append, List.nil_append, List.append_assoc, conv_rep]
  simp [convolution, List.zipWithAll]

end OMA.S_mo_380145

open OMA.S_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hnf, hinv, hM⟩
  obtain ⟨σ, _, M, hM⟩ := hM .one
  let f : ℕ → σ := fun i => M.evalFrom M.start
    ((some .one, some .one) :: List.replicate i (some .aInv, some .bInv))
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hacc : convolution (U j j) (V j j) ∈ M.accepts := by
    rw [hM]
    refine ⟨?_,?_,?_⟩
    · convert hnf (-(j:ℤ)) (-j) using 1
      simp [U, normalForm, power]
      cases j <;> simp
    · convert hinv _ (hnf j j) using 1
      simp [V, normalForm, power, inverseWord, Letter.inv, List.map_replicate]
    · simp [U,V,wordValue, Letter.value, List.sum_replicate]
  have hacc2 : convolution (U i j) (V i j) ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, conv_UV, DFA.evalFrom_of_append] at hacc ⊢
    change M.evalFrom (f i) _ ∈ _
    rwa [hf]
  have h := ((hM _ _).mp hacc2).2.2
  simp [U,V,wordValue, Letter.value, List.sum_replicate] at h
  omega
