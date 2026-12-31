import OMAStatements.S_mo_342206
-- Source: https://mathoverflow.net/questions/342206
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52db821c1739c63e6fe462024dc523af949a5b70/proofs/mo-342206.lean
-- The vertex x_0 of a compatible family satisfies x_0 = l (r x_0), by testing leastness at the 1-simplex (l r x_0, x_0).
-- For the counterexample: every s ⊆ Bool or its complement is a lower set, and g s = g s * h s = h s once g, h agree on the complement.
open OMA.S_mo_342206

theorem OMA.solution : type_of% @OMA.S_mo_342206.main := by
  constructor
  · intro U X _ _ l r h
    have T (x : Tot r) n i : (x.1 n).1 i = l (r ((x.1 0).1 0)) := by
      let u := (x.1 0).1 0
      have a n i : u ≤ (x.1 n).1 i := (x.2 0 n (OrderHom.const _ i)).1 0
      have g n i (w : Cech r n) (k : u ≤ w.1 i) : x.1 n ≤ w :=
        (x.2 0 n (OrderHom.const _ i)).2 fun j => by rwa [Fin.fin_one_eq_zero j]
      have z : u ≤ l (r u) := (a 1 0).trans (g 1 1
        ⟨![l (r u), u], by simp [Fin.forall_fin_two, h.u_l_u_eq_u]⟩ le_rfl 0)
      exact (g n i ⟨fun _ => _, fun _ _ => rfl⟩ z i).antisymm ((h.l_u_le _).trans (a n i))
    have left (s : Function.Surjective r) : Function.LeftInverse r l := by
      intro y
      obtain ⟨u, rfl⟩ := s y
      exact h.u_l_u_eq_u u
    have I : IsEffectiveEpi l r ↔ Function.Surjective r := by
      refine ⟨fun ⟨e, k⟩ y => ⟨l y, e.injective (Subtype.ext (funext fun n =>
        Subtype.ext (funext fun i => by rw [k, k, h.l_u_l_eq_l])))⟩, fun s => ?_⟩
      exact ⟨{ toFun y := ⟨fun n => ⟨fun _ => l y, fun _ _ => rfl⟩, fun m n φ =>
                 ⟨fun _ => le_rfl, fun w k i => (h ..).2 (w.2 (φ 0) i ▸ (h ..).1 (k 0))⟩⟩
               invFun x := r ((x.1 0).1 0)
               left_inv := left s
               right_inv x := Subtype.ext (funext fun n => Subtype.ext (funext fun i => (T x n i).symm))
               map_rel_iff' := ⟨fun k => ((h ..).1 (k 0 0)).trans_eq (left s _),
                 fun k _ _ => h.monotone_l k⟩ }, fun _ _ _ => rfl⟩
    have C : IsEffectiveEpi l r ↔ Conservative l := I.trans
      ⟨fun s _ _ _ e => (left s).injective e,
       fun c y => ⟨l y, (c _ _ (h.le_u_l y) (h.l_u_l_eq_l y).symm).symm⟩⟩
    refine ⟨?_, fun x => ⟨_, T x⟩, C, I, fun c => C.2 fun x y k e => k.antisymm (c _ _ e.ge)⟩
    exact fun m n φ => ⟨fun x => ⟨fun i => ⨅ w : {w // x ≤ Cech.pull r φ w}, w.1.1 i,
      fun i j => by simp only [h.u_iInf, fun w : Cech r n => w.2 i j]⟩,
      fun x w => ⟨fun k i => (le_iInf fun v => v.2 i).trans (k (φ i)),
        fun k i => iInf_le_of_le ⟨w, k⟩ le_rfl⟩⟩
  · refine ⟨LowerSet Bool, Set Bool, inferInstance, inferInstance,
      ⟨⟨⟨(↑), LowerSet.coe_inf⟩, LowerSet.coe_top⟩,
        fun S => by simp [LowerSet.coe_sSup, Set.sSup_eq_sUnion, Set.sUnion_image]⟩,
      fun _ _ _ e => SetLike.coe_injective e, fun s => ?_, fun Q _ _ _ g h G H e => funext fun s => ?_⟩
    · have ⟨a, e⟩ := s {true}
      simpa using e.le (a.lower (Bool.false_le true) (e.ge rfl))
    · -- Agreement on the complement forces agreement on the missing set.
      have E {g h : Set Bool → Q} (G : IsQuantaleHom g) (H : IsQuantaleHom h)
          {s} (e : g sᶜ = h sᶜ) : g s = g s * h s := by
        have b := G.map_sSup ∅
        conv_lhs =>
          rw [← mul_one (g s), ← H.map_one, ← sup_compl_eq_top (x:=s), ← sSup_pair,
            H.map_sSup, Set.image_pair, mul_sSup_distrib, iSup_pair, ← e, ← G.map_mul, inf_compl_eq_bot]
        simp_all
      have : IsLowerSet s ∨ IsLowerSet sᶜ := by
        simp [IsLowerSet]
        tauto
      obtain a|a := this
      · exact e ⟨s, a⟩
      · have e := e ⟨_, a⟩
        rw [E G H e, mul_comm, ← E H G e.symm]
