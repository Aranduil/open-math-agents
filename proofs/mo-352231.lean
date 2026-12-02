import OMAStatements.S_mo_352231

-- Credit: @Aranduil
open TopologicalSpace Cardinal OMA.S_mo_352231
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  classical
  intro X Y _ _
  let Data := Σ P : Opens Y → Opens X, ∀ x : X, profileFiber P x
  let build (z : Data) : C(X, Y) := {
    toFun := fun x => (z.2 x).val
    continuous_toFun := by
      apply continuous_def.mpr
      intro U hU
      have he : (fun x => (z.2 x).val) ⁻¹' U = (z.1 ⟨U, hU⟩ : Set X) := by
        ext x
        exact (z.2 x).property ⟨U, hU⟩
      rw [he]
      exact (z.1 ⟨U, hU⟩).isOpen }
  have inj : Function.Injective build := by
    rintro ⟨P, v⟩ ⟨Q, w⟩ hmap
    have hx (x : X) : (v x).val = (w x).val := DFunLike.congr_fun hmap x
    have hp : P = Q := by
      funext U
      ext x
      exact ((v x).property U).symm.trans (by rw [hx x]; exact (w x).property U)
    subst Q
    have hv : v = w := funext (fun x => Subtype.ext (hx x))
    cases hv
    rfl
  have sur : Function.Surjective build := by
    intro f
    let P (U : Opens Y) : Opens X := ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage f.continuous⟩
    refine ⟨⟨P, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩, ?_⟩
    rfl
  calc
    #(C(X, Y)) = #Data := Cardinal.mk_congr (Equiv.ofBijective build ⟨inj, sur⟩).symm
    _ = _ := by simp only [Data, Cardinal.mk_sigma, Cardinal.mk_pi]
