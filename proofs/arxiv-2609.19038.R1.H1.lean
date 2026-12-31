import OMAReductions.R_arxiv_2609_19038_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2609.19038.R1.H1`: KST Borel 3-coloring compression for `n = 1`

Let `c` be a finite Borel coloring of the graph of `f`, and let `S` be the set of points whose color
is the least one occurring infinitely often along their forward orbit. The set `S` is Borel, and
since that least color is invariant along orbits, every orbit reaches `S`, while `x, f x ∈ S` forces
`f x = x`. Color a point by `2` if it lies in `S`, and otherwise by the parity of its hitting time
to `S`.
-/

open Filter in
theorem OMA.solution : OMA.R_arxiv_2609_19038_R1.H1 := by
  classical
  intro X _ _ _ _ f hf ⟨k, c, hc⟩
  let d x := (c x : ℕ)
  have hd : Measurable d := Measurable.of_discrete.comp (measurable_to_countable' hc)
  have hex : ∀ x, ∃ i, ∃ᶠ n in atTop, d (f^[n] x) = i := fun x => by
    by_contra! h
    have ⟨n, hn⟩ := (eventually_all.2 fun a : Fin k => h a).exists
    exact hn _ rfl
  have inv : ∀ m x, Nat.find (hex (f^[m] x)) = Nat.find (hex x) := fun m x =>
    Nat.find_congr' fun {_} => by
      simp_rw [← Function.iterate_add_apply]
      conv_rhs => rw [← map_add_atTop_eq_nat m, frequently_map]
  let S := {x | d x = Nat.find (hex x)}
  have hS : MeasurableSet S := measurableSet_eq_fun hd <| measurable_find hex fun i => by
    simp only [frequently_atTop]
    exact measurableSet_setOfPred.2 (by fun_prop)
  have hh : ∀ x, ∃ m, f^[m] x ∈ S := fun x =>
    (Nat.find_spec (hex x)).exists.imp fun m h => h.trans (inv m x).symm
  let T x := Nat.find (hh x)
  have h0 x : T x = 0 ↔ x ∈ S := Nat.find_eq_zero (hh x)
  have hT : Measurable T := measurable_find hh fun m => hS.preimage (hf.iterate m)
  let col (t : ℕ) : Fin 3 := ⟨if t = 0 then 2 else t % 2, by split_ifs <;> omega⟩
  have key : ∀ x, x ≠ f x → col (T x) ≠ col (T (f x)) := fun x hx => by
    simp only [col, Ne, Fin.ext_iff]
    by_cases hxS : x ∈ S
    · have := mt (h0 (f x)).1 fun h =>
        c.valid ⟨hx, .inl ⟨0, rfl⟩⟩ <| Fin.ext <| hxS.trans <| (inv 1 x).symm.trans h.symm
      have := (h0 x).2 hxS
      split_ifs; omega
    · have : T x = T (f x) + 1 := Nat.find_comp_succ _ (hh _) hxS
      split_ifs <;> omega
  refine ⟨.mk (fun x => col (T x)) fun ⟨hne, h⟩ => ?_, fun a =>
    hT (.of_discrete (s := col ⁻¹' {a}))⟩
  obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := h
  exacts [key _ hne, (key _ hne.symm).symm]
