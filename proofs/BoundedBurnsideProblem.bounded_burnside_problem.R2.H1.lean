import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R2

-- Credit: @GusEllerm
-- Credit: @sashaMSU
-- Source: ART.exists_overlapFree_binary from the parent reduction, adapted there
-- from BurnsideART by Elias Judin and Stefano Rocca.

theorem OMA.solution : OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R2.H1 := by
  obtain ⟨s,hs⟩ := ART.exists_overlapFree_binary
  let letter (i : ℕ) : Fin 2 × Bool := (if s i then 1 else 0, true)
  let w (n : ℕ) := List.ofFn fun i : Fin n => letter i.val
  let x (n : ℕ) := FreeGroup.mk (w n)
  have reduced (n) : (x n).toWord = w n := by
    have r : FreeGroup.IsReduced (w n) := by
      apply List.isChain_iff_getElem.mpr
      intro i hi _
      simp only [w, List.getElem_ofFn, letter]
    exact FreeGroup.toWord_mk.trans r.reduce_eq
  have length (n) : (x n).toWord.length = n := by simp [reduced,w]
  have inj : Function.Injective x := by
    intro m n e
    simpa only [length] using congrArg (fun y : FreeGroup (Fin 2) => y.toWord.length) e
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩ B ne occ
  rw [reduced] at occ
  obtain ⟨u,v,e⟩ := occ
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc] at e
  have pos := List.length_pos_iff.mpr ne
  obtain ⟨j,hj,diff⟩ := hs u.length B.length pos
  have total := congrArg List.length e
  simp only [w, List.length_ofFn, List.length_append] at total
  have read (i : ℕ) (hi : i < 3 * B.length) :
      some (letter (u.length+i)) = (B ++ (B ++ (B ++ v)))[i]? := by
    have h := congrArg (fun l => l[u.length+i]?) e
    simpa only [List.getElem?_append_right (Nat.le_add_right u.length i),
      Nat.add_sub_cancel_left, w, List.getElem?_ofFn, dif_pos (show u.length+i < n by omega)]
      using h.symm
  have h := read (B.length+j) (by omega)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
  have k := read j (by omega)
  rw [← List.append_assoc B B (B ++ v), List.getElem?_append_left (by simp; omega)] at k
  rw [← List.append_assoc B B v, List.getElem?_append_left (by simp; omega)] at h
  have eq := Option.some.inj (k.trans h.symm)
  rw [← Nat.add_assoc] at eq
  have faith : ∀ a b : Bool, (if a then (1 : Fin 2) else 0) =
      (if b then (1 : Fin 2) else 0) → a = b := by decide
  exact diff (faith _ _ (congrArg Prod.fst eq))

