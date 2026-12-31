import OMAStatements.S_mo_360429

-- Source: https://mathoverflow.net/questions/360429
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b29896391d78046159de074f5e844d0790a26131/proofs/mo-360429.lean

namespace OMA.P_mo_360429

open OMA.S_mo_360429 DirectSum TrivSqZeroExt

private abbrev T (d : ℕ) := TrivSqZeroExt ℤ (Fin (min d 1) → ℤ)

private def Ad (d i : ℕ) : Submodule ℤ (T d) where
  carrier := {x | (i ≠ 0 → x.fst = 0) ∧ (i ≠ d → x.snd = 0)}
  add_mem' ha hb := ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

private lemma Ad_bot (d i : ℕ) (h0 : i ≠ 0) (hd : i ≠ d) : Ad d i = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx => by ext <;> simp [hx.1 h0, hx.2 hd]

private def dec (d : ℕ) : T d →+ ⨁ i, Ad d i :=
  AddMonoidHom.mk' (fun x =>
      of (fun i => Ad d i) 0 ⟨inl x.fst, fun h => absurd rfl h, fun _ => rfl⟩ +
      of (fun i => Ad d i) d ⟨inr x.snd, fun _ => rfl, fun h => absurd rfl h⟩) fun x y => by
    rw [add_add_add_comm, ← map_add, ← map_add]
    congr 2

private instance (d : ℕ) : GradedAlgebra (Ad d) where
  __ := Decomposition.ofAddHom (Ad d) (dec d)
    (AddMonoidHom.ext fun x => by simp [dec, inl_fst_add_inr_snd_eq])
    (DirectSum.addHom_ext fun i z => DirectSum.ext fun k => Subtype.ext <| by
      -- Outside its support each component already vanishes.
      have hf := z.2.1
      have hs := z.2.2
      simp [dec, coe_of_apply, apply_ite Subtype.val]
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [apply_ite fst, apply_ite snd] <;> grind)
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨ai, ad⟩ := ha
    obtain ⟨bj, bd⟩ := hb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all

private lemma gen0 (d : ℕ) (x : Ad d 0) : x.1 = x.1.fst • (1 : T d) := by
  refine TrivSqZeroExt.ext (by simp) (funext fun j => ?_)
  simp [x.2.2 (by have := j.2; omega)]

private def g (d k : ℕ) : T d := if k = 0 then 1 else inr 1

private lemma g_gen (d k : ℕ) (hk : k = 0 ∨ k = d) :
    g d k ∈ Ad d k ∧ ∀ x ∈ Ad d k, ∃ c : ℤ, x = c • g d k := by
  by_cases h : k = 0
  · subst h
    exact ⟨SetLike.GradedOne.one_mem, fun x hx => ⟨x.fst, gen0 d ⟨x, hx⟩⟩⟩
  · obtain rfl := hk.resolve_left h
    rw [g, if_neg h]
    refine ⟨⟨fun _ => rfl, fun h => absurd rfl h⟩, fun x hx => ?_⟩
    have : Unique (Fin (min k 1)) := ⟨⟨⟨0, by omega⟩⟩, fun a => Fin.ext (by omega)⟩
    exact ⟨x.snd default, TrivSqZeroExt.ext (by simp [hx.1 h]) (funext fun j => by
      simp [Subsingleton.elim j default])⟩

private lemma g_inj (d : ℕ) (a b : ℤ) (h : a • g d d = b • g d d) : a = b := by
  by_cases hd : d = 0
  · simpa [g, hd] using congrArg fst h
  · simpa [g, hd] using congrFun (congrArg snd h) ⟨0, by omega⟩

private def pda (d : ℕ) : IntPoincareDualityAlgebra d where
  R := T d
  A := Ad d
  finite := inferInstanceAs (Module.Finite ℤ (ℤ × (Fin (min d 1) → ℤ)))
  top_deg i hi := Ad_bot d i (by omega) (by omega)
  graded_comm := by
    intro i j a b ha hb
    by_cases h : i * j = 0
    · rw [h, pow_zero, one_smul, mul_comm]
    · obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp h
      have : a * b = 0 := by ext <;> simp [ha.1 hi, hb.1 hj]
      rw [mul_comm, this, smul_zero]
  connected := ⟨fun a b h => by simpa using congrArg (fun x : Ad d 0 => x.1.fst) h,
    fun x => ⟨x.1.fst, Subtype.ext (gen0 d x).symm⟩⟩
  duality i hi := by
    by_cases h : i = 0 ∨ i = d
    · have hg : g d i * g d (d - i) = g d d := by rcases h with rfl | rfl <;> simp [g]
      obtain ⟨gi, hgi⟩ := g_gen d i h
      obtain ⟨gj, hgj⟩ := g_gen d (d - i) (by omega)
      refine ⟨fun a a' e => ?_, fun φ => ?_⟩
      · obtain ⟨α, hα⟩ := hgi a a.2
        obtain ⟨β, hβ⟩ := hgi a' a'.2
        have : a.1 * g d (d - i) = a'.1 * g d (d - i) := congrArg (fun f => (f ⟨_, gj⟩).1) e
        rw [hα, hβ, smul_mul_assoc, smul_mul_assoc, hg] at this
        exact Subtype.ext (by rw [hα, hβ, g_inj d _ _ this])
      · obtain ⟨c, hc⟩ := (g_gen d d (.inr rfl)).2 _ (φ ⟨_, gj⟩).2
        refine ⟨c • ⟨_, gi⟩, LinearMap.ext fun b => Subtype.ext ?_⟩
        obtain ⟨β, hβ⟩ := hgj b b.2
        obtain rfl : b = β • ⟨_, gj⟩ := Subtype.ext hβ
        rw [map_smul φ]
        change c • g d i * β • g d (d - i) = β • (φ ⟨_, gj⟩).1
        rw [hc, smul_mul_smul_comm, hg, mul_comm, mul_smul]
    · rw [not_or] at h
      have := Submodule.subsingleton_iff_eq_bot.mpr (Ad_bot d i h.1 h.2)
      have := Submodule.subsingleton_iff_eq_bot.mpr (Ad_bot d (d - i) (by omega) (by omega))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

private lemma top_equiv {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (eEnd : ℤ ≃ₗ[ℤ] Module.End ℤ M) : Nonempty (M ≃ₗ[ℤ] ℤ) := by
  have : Module.IsTorsionFree ℤ (Module.End ℤ M) :=
    eEnd.symm.injective.moduleIsTorsionFree eEnd.symm (map_smul eEnd.symm)
  let N := Submodule.torsion ℤ M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  obtain ⟨n, hn, hn0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := ℤ) (M := M))
  have he : n • (LinearMap.id - s ∘ₗ N.mkQ) = 0 := LinearMap.ext fun x =>
    have hx : x - s (N.mkQ x) ∈ N :=
      (Submodule.Quotient.eq N).mp (LinearMap.congr_fun hs (N.mkQ x)).symm
    congrArg Subtype.val (Submodule.mem_annihilator.mp hn ⟨_, hx⟩ trivial)
  rw [smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hn0), sub_eq_zero] at he
  have : Module.IsTorsionFree ℤ M := Function.Injective.moduleIsTorsionFree N.mkQ
    (Function.LeftInverse.injective (g := s) fun x => (LinearMap.congr_fun he x).symm) (map_smul _)
  have h := eEnd.finrank_eq
  rw [Module.finrank_self, Module.finrank_linearMap] at h
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self, Nat.eq_one_of_mul_eq_one_right h.symm])⟩

end OMA.P_mo_360429

theorem OMA.solution : type_of% @OMA.S_mo_360429.main :=
  ⟨fun d => ⟨OMA.P_mo_360429.pda d⟩, fun d P => by
    have (i : ℕ) : Module.Finite ℤ (P.A i) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have eZero : ℤ ≃ₗ[ℤ] P.A 0 := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℤ (P.A 0) ⟨1, SetLike.GradedOne.one_mem⟩) P.connected
    obtain ⟨e⟩ := OMA.P_mo_360429.top_equiv
      (eZero.trans (LinearEquiv.ofBijective _ (P.duality 0 d.zero_le)))
    have htf (i : ℕ) : Module.IsTorsionFree ℤ (P.A i) := by
      by_cases hi : i ≤ d
      · have : Module.IsTorsionFree ℤ (P.A d) := e.injective.moduleIsTorsionFree e (map_smul e)
        let f := LinearEquiv.ofBijective _ (P.duality i hi)
        exact f.injective.moduleIsTorsionFree f (map_smul f)
      · rw [P.top_deg i (by omega)]
        infer_instance
    have : Module.Free ℤ P.R := .of_equiv (DirectSum.decomposeLinearEquiv P.A).symm
    exact ⟨inferInstance, this, fun i => ⟨htf i, inferInstance⟩, ⟨e⟩⟩⟩
