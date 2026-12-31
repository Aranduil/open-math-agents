import OMAStatements.S_mo_212920

/-
Crux. M = MappingPathPullback f g deforms into the triples with constant
path, keeping such triples inside that subspace. The first stage corrects
the initial lift in the fiber, and the second stage uses the lift while
shortening the path by s ↦ max t s. The subspace of constant paths is
identified with A through the pullback property.
-/

section

open CategoryTheory ContinuousMap
open OMA.S_mo_212920
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_212920.main := by
  intro A B A' B' i j f g h hf
  let M := MappingPathPullback f g
  let c := comparison h
  have hc (x : A) : f (i x) = g (j x) := ConcreteCategory.congr_hom h.w x
  let b : C(M, B) := ⟨fun z => z.1.1, by fun_prop⟩
  let a : C(M, A') := ⟨fun z => z.1.2.1, by fun_prop⟩
  let H : C(I × M, B') := ⟨fun z => z.2.1.2.2 z.1, by unfold M; fun_prop⟩
  obtain ⟨L, hL, K, hK₀, hK₁, hK⟩ := hf (.of M) b H (fun z => z.2.1)
  let tail := (H.comp ⟨fun z : (I × M) × I => (max z.1.1 z.2, z.1.2), by fun_prop⟩).curry
  let V : C(I × M, M) :=
    ⟨fun z => ⟨(L z, z.2.1.2.1, tail z),
      (congrArg z.2.1.2.2 (max_eq_left unitInterval.nonneg')).trans (hL z.1 z.2).symm,
      (congrArg z.2.1.2.2 (max_eq_right unitInterval.le_one')).trans z.2.2.2⟩, by unfold M; fun_prop⟩
  have hR : HomotopicWith (.id M) (V.curry 1)
      fun k => ∀ x s, (k (c x)).1.2.2 s = g (k (c x)).1.2.1 :=
    .trans (g := V.curry 0)
      ⟨⟨⟨⟨fun z => ⟨(K z, z.2.1.2), z.2.2.1.trans (hK z.1 z.2).symm, z.2.2.2⟩, by unfold M; fun_prop⟩,
        fun z => Subtype.ext (Prod.ext (hK₀ z) rfl),
        fun z => Subtype.ext (Prod.ext (hK₁ z) (Prod.ext rfl (ContinuousMap.ext fun s =>
          congrArg z.1.2.2 (max_eq_right unitInterval.nonneg').symm)))⟩,
        fun _ x _ => hc x⟩⟩
      ⟨⟨⟨V, fun _ => rfl, fun _ => rfl⟩, fun _ x _ => hc x⟩⟩
  obtain ⟨R⟩ := hR
  let N : Set M := {z | ∀ s, z.1.2.2 s = g z.1.2.1}
  have hN (z : N) : f (b z) = g (a z) := z.1.2.1.symm.trans (z.2 0)
  let q := h.lift (TopCat.ofHom (b.restrict N)) (TopCat.ofHom (a.restrict N)) (TopCat.ext hN)
  have hqi (z : N) : (q ≫ i) z = b z := by simp [q]
  have hqj (z : N) : (q ≫ j) z = a z := by simp [q]
  have hcq (z : N) : c (q z) = z :=
    Subtype.ext (Prod.ext (hqi z) (Prod.ext (hqj z) (ContinuousMap.ext fun s =>
      (congrArg f (hqi z)).trans ((hN z).trans (z.2 s).symm))))
  let E : C(M, N) := ⟨fun z => ⟨V (1, z), fun s =>
    (congrArg z.1.2.2 (max_eq_left unitInterval.le_one')).trans z.2.2⟩, by fun_prop⟩
  let T : C(I × A, N) := ⟨fun z => ⟨R (z.1, c z.2), R.prop z.1 z.2⟩, by fun_prop⟩
  refine ⟨⟨c, q.hom.comp E, ⟨.symm ⟨q.hom.comp T, fun x => ?_,
    fun x => congrArg q.hom (Subtype.ext (R.apply_one (c x)))⟩⟩,
    ⟨.symm ⟨R.toContinuousMap, R.apply_zero,
      fun z => (R.apply_one z).trans (hcq (E z)).symm⟩⟩⟩, rfl⟩
  exact (congrArg q.hom (Subtype.ext (R.apply_zero (c x)))).trans
    (Limits.Types.ext_of_isPullback (h.map (forget TopCat)) (hqi ⟨c x, fun _ => hc x⟩) (hqj _))

end
