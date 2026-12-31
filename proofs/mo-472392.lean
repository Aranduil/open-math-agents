import OMAStatements.S_mo_472392
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

open OMA.S_mo_472392 in
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_472392.main := by
  refine ⟨fun R _ C m z hz => ?_, fun R _ H π _ _ _ _ hH hπ => ?_,
    ⟨inferInstance, ?_⟩, fun H2 H3 A _ twist assocL assocR hur2 hur3 h2 h3 htwist hL hR μ hμ =>
    ⟨h2 (funext fun ⟨a, b⟩ => by rw [htwist, hμ, hμ, mul_comm]),
      h3 (funext fun ⟨a, b, c⟩ => by simp [hL, hR, hμ, mul_assoc])⟩⟩
  · let := C.addCommGroup
    let := C.module
    let D : ConnectiveComplex R :=
      ⟨fun n => C.obj n × (PLift (n = 2*m+2) → R), fun _ => inferInstance, fun _ => inferInstance,
        fun n => ((C.d n).coprod
          (if h : n = 2*m+1 then .smulRight (.proj ⟨by omega⟩) (h ▸ z) else 0)).prod 0,
        fun n p => by
          refine Prod.ext ?_ rfl
          simp [C.d_comp_d]
          split_ifs
          · obtain rfl : n = 2*m := by omega
            simp [hz]; rfl
          · simp; rfl⟩
    have hE : ∀ n ≠ 2*m+2, IsEmpty (PLift (n = 2*m+2)) := fun n h => ⟨fun a => h a.down⟩
    let e n (h : n ≠ 2*m+2) : cycles D n ≃ₗ[R] cycles C n :=
      have := hE n h
      (LinearEquiv.ofEq _ _ (by
        obtain _|k := n
        · rfl
        · ext
          simp [cycles, D, show k ≠ 2*m+1 by omega])).trans (.ofSubmodule' .prodUnique _)
    refine ⟨D, fun n h1 h2 => ?_, ?_⟩
    · have := hE n h2
      refine ⟨Submodule.Quotient.equiv _ _ (e n h2).symm ?_⟩
      ext y
      rw [Submodule.mem_map_equiv]
      exact ⟨fun ⟨a, ha⟩ => ⟨(a, 0), Prod.ext (by simp [D]; exact ha) (Subsingleton.elim _ _)⟩,
        fun ⟨p, hp⟩ => ⟨p.1, show _ = y.1.1 by simpa [D, h1] using congrArg Prod.fst hp⟩⟩
    · have h : 2*m+1 ≠ 2*m+2 := by omega
      have := hE _ h
      refine ⟨Submodule.mapQ _ _ (e _ h).symm.toLinearMap
        (fun x ⟨a, ha⟩ => ⟨(a, 0), Prod.ext (by simp [D]; exact ha) (Subsingleton.elim _ _)⟩),
        LinearMap.range_eq_top.1 (by simp [Submodule.range_mapQ]), ?_⟩
      ext u
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      simp [Submodule.mem_span_singleton, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine ⟨fun ⟨p, hp⟩ => ⟨p.2 ⟨rfl⟩, -p.1, ?_⟩,
        fun ⟨r, y, hy⟩ => ⟨(-y, fun _ => r), Prod.ext ?_ (Subsingleton.elim _ _)⟩⟩
      · have := congrArg Prod.fst hp
        simp [D] at this
        simp [← show _ = x.1 from this]
      · show _ = x.1
        simp [D, hy]
  · have hs a b (h : Odd a ∨ Odd b) :
        Subsingleton (TensorProduct R (H a) (π b)) ∧ Subsingleton (H a →ₗ[R] π b) := by
      cases h.imp (hH a) (hπ b) <;> exact ⟨inferInstance, inferInstance⟩
    refine ⟨fun n _ => ⟨fun _ _ => funext fun p => (hs _ _ (by have := p.2; grind)).1.elim _ _⟩,
      fun t => (hs _ _ (by grind)).2, fun s t r _ _ _ => by grind, fun s t r _ d => ?_⟩
    by_cases h : Odd s ∨ Odd t <;> [have := (hs _ _ h).2; have := (hs (s+r) (t+r-1) (by grind)).2] <;>
      exact Subsingleton.elim _ _
  · let S (n : ℕ) : AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ) := ⨅ _ : Odd n, ⊥
    let f : Matrix (Fin 2) (Fin 2) ℤ →+ _ →+ _ := 2 • AddMonoidHom.mul - AddMonoidHom.mul.flip
    have hodd : ∀ n, Odd n → Subsingleton (S n) := fun n h => by
      simp [S, h]; infer_instance
    have hS : ∀ i j (x : S i) (y : S j), f x y ∈ S (i+j) := fun i j x y =>
      AddSubgroup.mem_iInf.2 fun h => by
        obtain h | h : Odd i ∨ Odd j := by grind
        · have := hodd _ h; simp [Subsingleton.elim x 0]
        · have := hodd _ h; simp [Subsingleton.elim y 0]
    let a : S 2 := ⟨!![0, 1; 0, 0], by simp [S]⟩
    let b : S 2 := ⟨!![0, 0; 1, 0], by simp [S]⟩
    refine ⟨fun n => S n, fun _ => inferInstance, ⟨1, by simp [S]⟩,
      fun i j => .mk' (fun x => ((f x).comp (S j).subtype).codRestrict (S (i+j)) (hS i j x))
        fun _ _ => by ext : 2; simp; rfl,
      hodd, fun n x => ?_,
      fun n x => Subtype.ext (by simp [f, two_smul]),
      ⟨a, b, fun h => by simpa [a, b, f, Matrix.mul_apply, two_smul] using congrArg (·.1 0 0) h⟩,
      ⟨a, a, b, fun h => by simpa [a, b, f, Matrix.mul_apply, two_smul] using congrArg (·.1 0 1) h⟩⟩
    suffices ∀ m (h : m = n) (y : S m), y.1 = x.1 → h ▸ y = x from
      this _ _ _ (by simp [f, two_smul])
    rintro _ rfl _
    exact Subtype.ext
