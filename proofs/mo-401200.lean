import OMAStatements.S_mo_401200

section
open OMA.S_mo_401200 Set ContinuousMap
open scoped unitInterval

namespace OMA.P_mo_401200

private noncomputable def c (z : ℂ) : I := projIcc 0 1 zero_le_one z.re
private def w (t : ℝ) : ℝ := min 1 (3 * min t (1 - t))
private def u (t : ℝ) : ℝ := max 0 (min 1 (3 * t - 1))

private lemma key (t : ℝ) : w t = 1 ∨ u t = 0 ∨ u t = 1 := by
  unfold w u
  grind

variable {n : ℕ} (s : Set (Fin n → ℂ))

private def Z : Set (ℂ × (Fin n → ℂ)) := {p | p.2 ∈ s ∨ p.1 = 0 ∨ p.1 = 1}

private noncomputable def f : C(Suspension s, Z s) :=
  ⟨Quot.lift (Sum.elim
      (fun p => ⟨(u p.2, w p.2 • p.1.1), by rcases key p.2 with h | h | h <;> simp [Z, h]⟩)
      (fun b => ⟨(cond b 1 0, 0), by cases b <;> simp [Z]⟩))
    (by rintro _ _ (x | x) <;> ext1 <;> norm_num [w, u]),
    by unfold w u; fun_prop⟩

open Classical in
private noncomputable def g (q : Z s) : Suspension s :=
  if h : q.1.2 ∈ s then Quot.mk _ (.inl (⟨_, h⟩, c q.1.1))
  else Quot.mk _ (.inr (decide (q.1.1 = 1)))

private lemma g_pole (q : Z s) (b : Bool) (h : q.1.1 = cond b 1 0) : g s q = Quot.mk _ (.inr b) := by
  unfold g
  split_ifs <;> cases b <;> simp [h, c]
  exacts [Quot.sound (.lower _), Quot.sound (.upper _)]

private lemma g_cyl (q : Z s) (x : s) (h : q.1.2 = x ∨ q.1.1 = 0 ∨ q.1.1 = 1) :
    g s q = Quot.mk _ (.inl (x, c q.1.1)) := by
  rcases h with h | h | h
  · simp [g, h]
  · simp [g_pole s q false h, h, c]
    exact (Quot.sound (.lower x)).symm
  · simp [g_pole s q true h, h, c]
    exact (Quot.sound (.upper x)).symm

private lemma line (f g : C(Z s, Z s)) (h : ∀ y (a : I), (1 - (a : ℝ)) • (f y).1 + (a : ℝ) • (g y).1 ∈ Z s) :
    f.Homotopic g :=
  ⟨⟨⟨fun p => ⟨_, h p.2 p.1⟩, by fun_prop⟩, by simp, by simp⟩⟩

private noncomputable def e (hs : IsClosed s) : HomotopyEquiv (Suspension s) (Z s) where
  toFun := f s
  invFun := ⟨g s, by
    have hB (b : Bool) : IsClosed {q : Z s | q.1.1 = cond b 1 0} := isClosed_eq (by fun_prop) continuous_const
    have cB (b : Bool) : ContinuousOn (g s) {q | q.1.1 = cond b 1 0} :=
      continuousOn_const.congr fun q => g_pole s q b
    have cA : ContinuousOn (g s) {q | q.1.2 ∈ s} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine .congr ?_ fun q => (dif_pos q.2).symm
      unfold c; fun_prop
    rw [← continuousOn_univ]
    exact (cA.union_of_isClosed ((cB false).union_of_isClosed (cB true) (hB _) (hB _))
      (hs.preimage (by fun_prop)) ((hB _).union (hB _))).mono fun q _ => q.2⟩
  left_inv := by
    let K : C((s × I) × I, Suspension s) := ⟨fun p => Quot.mk _ (.inl (p.1.1, c ((1 - p.2) * u p.1.2 + p.2 * p.1.2 : ℝ))),
      by unfold c u; fun_prop⟩
    let H : C(Suspension s, C(I, Suspension s)) :=
      ⟨Quot.lift (Sum.elim K.curry fun b => .const I (Quot.mk _ (.inr b))) (by
          rintro _ _ (x | x) <;> ext a <;> norm_num [K, u, c] <;> exact Quot.sound (by constructor)),
        by fun_prop⟩
    refine ⟨⟨H.uncurry.comp .prodSwap, fun q => ?_, fun q => ?_⟩⟩ <;> rcases q with ⟨⟨x, t⟩ | b⟩
    · refine Eq.trans ?_ (g_cyl s _ x ?_).symm
      · simp [H, K, f]
      · rcases key t with h | h | h <;> simp [f, h]
    · exact (g_pole s _ b rfl).symm
    · simp [H, K]
      simp [c, projIcc_val]
    · rfl
  right_inv := by
    let m : C(Z s, Z s) := ⟨fun q => ⟨(u (c q.1.1), q.1.2), by
      obtain h | h | h := q.2 <;> norm_num [Z, h, u, c]⟩, by unfold u c; fun_prop⟩
    refine (line s _ m fun q a => ?_).trans (line s m _ fun q a => ?_)
    · have : (f s (g s q)).1 = ((u (c q.1.1) : ℂ), w (c q.1.1) • q.1.2) := by
        unfold g
        split_ifs with h
        · rfl
        · obtain h' | h' := q.2.resolve_left h <;> norm_num [f, h', c, u, w]
      erw [this]
      obtain h | h | h := key (c q.1.1)
      · simp [m, h, ← add_smul, ← add_mul]
        exact (m q).2
      all_goals norm_num [Z, m, h]
    · obtain h | h | h := q.2 <;> norm_num [Z, m, h, u, c, ← add_smul]

end OMA.P_mo_401200

theorem OMA.solution : type_of% @OMA.S_mo_401200.main :=
  fun n F => by
    refine ⟨n + 1, (fun p => MvPolynomial.rename Fin.succ p * (.X 0 * (.X 0 - 1))) '' F,
      ⟨(OMA.P_mo_401200.e _ ?_).trans ((Fin.consEquivL ℂ fun _ => ℂ).toHomeomorph.subtype fun x => ?_).toHomotopyEquiv⟩⟩
    · simp only [zeroLocus, ofPred_forall]
      exact isClosed_biInter fun p _ => isClosed_eq p.continuous_eval continuous_const
    · by_cases h : x.1 = 0 ∨ x.1 = 1 <;>
        simp [OMA.P_mo_401200.Z, h, zeroLocus, MvPolynomial.eval_rename, Function.comp_def, sub_eq_zero]

end
