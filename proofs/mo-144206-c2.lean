import OMAStatements.S_mo_144206_c2

namespace OMA.P_mo_144206_c2

open CategoryTheory OMA.S_mo_144206_c2 TrivSqZeroExt

universe v u

theorem fgd_field (K : Type u) [Field K] : FiniteGlobalDimension K :=
  ⟨0, fun M => (projective_iff_hasProjectiveDimensionLE_zero _).1
    ((IsProjective.iff_projective M).1 (.of_basis (Module.Basis.ofVectorSpace K M)))⟩

theorem isTilting_of_equiv {R : Type u} [Ring R] (T : ModuleCat.{u} R) (e : R ≃ₗ[R] T) :
    IsTilting T := by
  have : Module.Projective R T := .of_equiv e
  have : Projective T := (IsProjective.iff_projective T).1 this
  refine ⟨.equiv e, ⟨0, (projective_iff_hasProjectiveDimensionLE_zero _).1 this⟩, fun i hi => ?_,
    0, fun | 0 => T | _ + 1 => .of R PUnit, e, fun _ => 0, ?_, ?_, e.injective,
    fun y => ⟨fun _ => e.surjective y, fun _ => rfl⟩,
    fun _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩
  · cases i
    · omega
    · exact Abelian.Ext.subsingleton_of_projective T T _
  · rintro (_ | i)
    exacts [⟨1, .pi fun _ => .id, .proj 0, rfl⟩, ⟨0, 0, 0, LinearMap.ext fun _ => rfl⟩]
  · rintro (_ | i) h
    exacts [absurd h (Nat.lt_irrefl 0), inferInstanceAs (Subsingleton PUnit)]

theorem two {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (G : ℤ → Submodule R M) (n : ℤ)
    (h : IsCompl (G n) (G (n + 1))) (h0 : ∀ i, i ≠ n → i ≠ n + 1 → G i = ⊥) :
    DirectSum.IsInternal G := by
  have key (a b : ℤ) (hab : Disjoint (G a) (G b)) (hz : ∀ i, i ≠ a → i ≠ b → G i = ⊥) :
      Disjoint (G a) (⨆ (j) (_ : j ≠ a), G j) :=
    hab.mono_right <| iSup₂_le fun j hj => by
      obtain rfl | hj' := eq_or_ne j b
      exacts [le_rfl, (hz j hj hj').trans_le bot_le]
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (top_le_iff.1 (h.sup_eq_top.ge.trans (sup_le (le_iSup G _) (le_iSup G _))))
  obtain rfl | ha := eq_or_ne i n
  · exact key _ _ h.disjoint h0
  obtain rfl | hb := eq_or_ne i (n + 1)
  · exact key _ _ h.disjoint.symm fun j a b => h0 j b a
  exact h0 i ha hb ▸ disjoint_bot_left

variable (k : Type v) [Field k] (B : Type u) [Ring B] [Algebra k B]

abbrev D := TrivSqZeroExt B B

def gS (n i : ℤ) : Submodule k (D B) where
  carrier := {x | (i ≠ n → x.fst = 0) ∧ (i ≠ n + 1 → x.snd = 0)}
  add_mem' h h' := ⟨fun a => by simp [h.1 a, h'.1 a], fun a => by simp [h.2 a, h'.2 a]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x h := ⟨fun a => by simp [h.1 a], fun a => by simp [h.2 a]⟩

theorem intS (n : ℤ) : DirectSum.IsInternal (gS k B n) := by
  refine two _ n ⟨Submodule.disjoint_def.2 fun x h h' => ext (h'.1 (by omega)) (h.2 (by omega)),
    Submodule.codisjoint_iff_exists_add_eq.2 fun x => ⟨inl x.fst, inr x.snd,
      ⟨fun h => absurd rfl h, fun _ => rfl⟩, ⟨fun _ => rfl, fun h => absurd rfl h⟩,
      inl_fst_add_inr_snd_eq x⟩⟩
    fun i h h' => eq_bot_iff.2 fun x hx => ext (hx.1 h) (hx.2 h')

theorem mul_mem_gS {n i j : ℤ} {x y : D B} (hx : x ∈ gS k B 0 i) (hy : y ∈ gS k B n j) :
    x * y ∈ gS k B n (i + j) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain rfl | hi := eq_or_ne i 0
  · simp [hy.1 (by omega)]
  · simp [hx.1 hi]
  · simp [hx.2 (by omega), hy.2 (by omega)]
  · by_cases hj : j = n
    · simp [hx.1 hi, hx.2 (by omega)]
    · simp [hx.1 hi, hy.1 hj]

noncomputable instance gA : GradedAlgebra (gS k B 0) :=
  { (intS k B 0).chooseDecomposition _ with
    one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
    mul_mem := fun _ _ _ _ => mul_mem_gS k B }

def free (n : ℤ) : GrMod (gS k B 0) where
  carrier := D B
  gr i := (gS k B n i).toAddSubgroup
  isInternal := intS k B n
  smul_mem := mul_mem_gS k B

abbrev modB : Module (D B) B := .compHom B (fstHom ℕ B B : D B →+* B)

def grB (i : ℤ) : Submodule ℤ B := if i = 0 then ⊤ else ⊥

theorem mem_grB {i : ℤ} {x : B} : x ∈ grB B i ↔ (i ≠ 0 → x = 0) := by
  unfold grB
  split_ifs <;> simp [*]

def TB : GrMod (gS k B 0) :=
  letI := modB B
  { carrier := B
    gr := fun i => (grB B i).toAddSubgroup
    isInternal := two (grB B) 0 isCompl_top_bot fun _ h _ => if_neg h
    smul_mem := fun {i j a m} ha hm => (mem_grB B).2 fun h => by
      change a.fst * m = (0 : B)
      by_cases hi : i = 0
      · rw [(mem_grB B).1 hm (by omega), mul_zero]
      · rw [ha.1 hi, zero_mul] }

def iT : (TB k B).carrier →ₗ[D B] D B :=
  ⟨⟨fun b => inr (b : B), inr_add B⟩, fun a (x : B) =>
    show inr (a.fst * x) = a * inr x from ext (by simp) (by simp)⟩

def aug : D B →ₗ[D B] (TB k B).carrier := ⟨⟨fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem ex : Function.Exact (iT k B) (aug k B) := fun y =>
  ⟨fun h => ⟨y.snd, ext (Eq.symm h) rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩

theorem exZ : Function.Exact (iT k B ∘ₗ aug k B) (aug k B) :=
  (Function.Surjective.comp_exact_iff_exact (p := aug k B) fun b => ⟨inl b, rfl⟩).2 (ex k B)

def res : GrRes (TB k B) where
  P n := free k B n
  projective _ := inferInstanceAs (Module.Projective (D B) (D B))
  d _ := iT k B ∘ₗ aug k B
  ε := aug k B
  d_gr _ _ _ hm := ⟨fun _ => rfl, fun h => hm.1 (by omega)⟩
  ε_gr _ _ hm := (mem_grB B).2 fun h => hm.1 (by omega)
  surjective b := ⟨inl b, rfl⟩
  exact_zero := exZ k B
  exact_succ _ := (Function.Injective.comp_exact_iff_exact inr_injective).2 (exZ k B)

theorem selfOrth (i : ℕ) (j : ℤ) (h : (i : ℤ) ≠ j) : (res k B).ExtVanishes (TB k B) j i := by
  have key (f : D B →ₗ[D B] (TB k B).carrier) (hf : IsGrHom (M := free k B i) (N := TB k B) j f) :
      f = 0 := LinearMap.ext fun x => by
    have h1 : f 1 = 0 := (mem_grB B).1
      (hf i (1 : D B) ⟨fun h => absurd rfl h, fun _ => rfl⟩) (sub_ne_zero.2 h)
    simpa [h1] using f.map_smul x 1
  cases i
  exacts [fun f hf _ => key f hf,
    fun f hf _ => ⟨0, fun _ _ _ => zero_mem _, (key f hf).trans (LinearMap.zero_comp _).symm⟩]

noncomputable def zeroEquiv : gS k B 0 0 ≃ₐ[k] B where
  toFun x := x.1.fst
  invFun b := ⟨inl b, fun h => absurd rfl h, fun _ => rfl⟩
  left_inv x := Subtype.ext (ext rfl (x.2.2 (by omega)).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem isKoszul [Module.Finite k B] (hB : FiniteGlobalDimension B) :
    IsKoszul (gS k B 0) (TB k B) where
  positive i hi := eq_bot_iff.2 fun x hx => ext (hx.1 (by omega)) (hx.2 (by omega))
  locallyFinite _ :=
    have : Module.Finite k (D B) := inferInstanceAs (Module.Finite k (B × B))
    inferInstance
  gldim_zero := by
    obtain ⟨n, hn⟩ := hB
    refine ⟨n, fun M => ?_⟩
    let e := (zeroEquiv k B).symm.toRingEquiv
    let _ : Module B M := .compHom M (e : B →+* gS k B 0 0)
    have := hn (.of B M)
    let _ := RingHomInvPair.of_ringEquiv e
    let _ := RingHomInvPair.of_ringEquiv e.symm
    exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := .of B M) e
      { AddEquiv.refl M with map_smul' := fun _ _ => rfl } n
  concentrated _ hi := congrArg Submodule.toAddSubgroup (if_neg hi)
  tilting := isTilting_of_equiv _ { zeroEquiv k B with map_smul' := fun _ _ => rfl }
  selfOrthogonal := ⟨res k B, selfOrth k B⟩

include k in
theorem not_fgd_D [Nontrivial B] : ¬ FiniteGlobalDimension (D B) := fun ⟨n, hn⟩ => by
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (iT k B) (aug k B) (LinearMap.ext fun _ => rfl))
    (ex k B) inr_injective fun b => ⟨inl b, rfl⟩
  have key (m : ℕ) : ¬ HasProjectiveDimensionLT (ModuleCat.of (D B) (TB k B).carrier) (m + 1) := by
    induction m with
    | zero =>
      intro h
      have := (IsProjective.iff_projective (ModuleCat.of (D B) (TB k B).carrier)).2
        (projective_iff_hasProjectiveDimensionLT_one.2 h)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property (aug k B) .id fun b => ⟨inl b, rfl⟩
      let t : (TB k B).carrier := (1 : B)
      have h1 : (s t).fst = (1 : B) := LinearMap.congr_fun hs t
      have h2 := congrArg snd (s.map_smul (inr 1 : D B) t)
      rw [show (inr 1 : D B) • t = 0 from zero_mul (1 : B), map_zero] at h2
      simp [h1] at h2
    | succ m ih =>
      exact fun h => ih ((hS.hasProjectiveDimensionLT_X₃_iff m
        (inferInstanceAs (Projective (ModuleCat.of (D B) (D B))))).1 h)
  exact key n (hn _)

end OMA.P_mo_144206_c2

theorem OMA.solution : type_of% @OMA.S_mo_144206_c2.main :=
  by
  refine ⟨fun h => ?_, fun k _ B _ _ _ _ hB =>
    ⟨OMA.P_mo_144206_c2.D B, _, _, _, OMA.P_mo_144206_c2.gA k B, OMA.P_mo_144206_c2.TB k B,
      ⟨OMA.P_mo_144206_c2.zeroEquiv k B⟩, OMA.P_mo_144206_c2.isKoszul k B hB,
      OMA.P_mo_144206_c2.not_fgd_D k B⟩⟩
  have key := fun (K : Type _) [Field K] (L : Type _) [Field L] (e : K ≃+* L) => show False by
    let _ := e.toRingHom.toAlgebra
    have : Module.Finite K L := .of_surjective (Algebra.linearMap K L) e.surjective
    exact OMA.P_mo_144206_c2.not_fgd_D K L
      (h _ _ _ _ (OMA.P_mo_144206_c2.isKoszul K L (OMA.P_mo_144206_c2.fgd_field L)))
  exact key (ULift ℚ) (ULift ℚ) (ULift.ringEquiv.trans ULift.ringEquiv.symm)
