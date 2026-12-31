import OMAStatements.S_mo_336568_c2

namespace OMA.P_mo_336568_c2

open OMA.S_mo_336568_c2

/-! ### Part 1: Ideal Dictionary over Noetherian Integral Domains -/

private lemma ideal_isTFRank1 {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥) : IsTFRank1 R I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    refine ⟨⟨⟨x, hxI⟩, 0, fun h => hx0 ?_⟩⟩
    exact congrArg Subtype.val h
  · intro r m hr hrm
    have hv : r * m.1 = 0 := congrArg Subtype.val hrm
    have hm0 : m.1 = 0 := (mul_eq_zero.mp hv).resolve_left hr
    exact Subtype.ext hm0
  · intro x y
    by_cases hx : x = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      simp [hx]
    · have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
      refine ⟨y.1, x.1, Or.inr hx1, ?_⟩
      apply Subtype.ext
      change y.1 * x.1 = x.1 * y.1
      ring

private lemma exists_ideal_equiv_of_isTFRank1 {R : Type} [CommRing R] [IsDomain R]
    {M : Type} [AddCommGroup M] [Module R M] (hM : IsTFRank1 R M) :
    ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] I) := by
  obtain ⟨hfin, hnt, htf, hr1⟩ := hM
  have : Nontrivial M := hnt
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hrel : ∀ g : M, ∃ a b : R, b ≠ 0 ∧ a • m₀ = b • g := by
    intro g
    by_cases hg : g = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hg]⟩
    · obtain ⟨a, b, hab, heq⟩ := hr1 m₀ g
      have hb : b ≠ 0 := by
        intro hb0
        have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
        have ham0 : a • m₀ = 0 := by simpa [hb0] using heq
        exact hm₀ (htf a m₀ ha ham0)
      exact ⟨a, b, hb, heq⟩
  classical
  let af : M → R := fun g => Classical.choose (hrel g)
  let bf : M → R := fun g => Classical.choose (Classical.choose_spec (hrel g))
  have hbf : ∀ g : M, bf g ≠ 0 := fun g =>
    (Classical.choose_spec (Classical.choose_spec (hrel g))).1
  have habf : ∀ g : M, af g • m₀ = bf g • g := fun g =>
    (Classical.choose_spec (Classical.choose_spec (hrel g))).2
  let B : R := ∏ g ∈ s, bf g
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hbf g
  have huniq : ∀ c₁ c₂ : R, c₁ • m₀ = c₂ • m₀ → c₁ = c₂ := by
    intro c₁ c₂ hc
    by_contra hne
    have hsub : (c₁ - c₂) • m₀ = 0 := by rw [sub_smul, hc, sub_self]
    exact hm₀ (htf (c₁ - c₂) m₀ (sub_ne_zero.mpr hne) hsub)
  have hex : ∀ m : M, ∃ c : R, B • m = c • m₀ := by
    intro m
    have hm_mem : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm_mem
    · intro g hg
      have hBg : B = (∏ h ∈ s.erase g, bf h) * bf g :=
        (Finset.prod_erase_mul s bf hg).symm
      refine ⟨(∏ h ∈ s.erase g, bf h) * af g, ?_⟩
      rw [hBg, mul_smul, ← habf g, mul_smul]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      exact ⟨cx + cy, by rw [smul_add, hcx, hcy, add_smul]⟩
    · rintro r x _ ⟨cx, hcx⟩
      exact ⟨r * cx, by rw [smul_comm, hcx, mul_smul]⟩
  let φFun : M → R := fun m => Classical.choose (hex m)
  have hφFun : ∀ m : M, B • m = φFun m • m₀ := fun m => Classical.choose_spec (hex m)
  let φ : M →ₗ[R] R :=
    { toFun := φFun
      map_add' := fun x y => by
        apply huniq
        calc
          φFun (x + y) • m₀ = B • (x + y) := (hφFun (x + y)).symm
          _ = B • x + B • y := smul_add B x y
          _ = φFun x • m₀ + φFun y • m₀ := by rw [hφFun x, hφFun y]
          _ = (φFun x + φFun y) • m₀ := (add_smul _ _ _).symm
      map_smul' := fun r x => by
        apply huniq
        simp only [RingHom.id_apply, smul_eq_mul]
        calc
          φFun (r • x) • m₀ = B • (r • x) := (hφFun (r • x)).symm
          _ = r • (B • x) := smul_comm B r x
          _ = r • (φFun x • m₀) := by rw [hφFun x]
          _ = (r * φFun x) • m₀ := (mul_smul r (φFun x) m₀).symm }
  have hφ_spec : ∀ m : M, B • m = φ m • m₀ := hφFun
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1 : B • (x - y) = 0 := by
      rw [smul_sub, hφ_spec x, hφ_spec y, hxy, sub_self]
    exact sub_eq_zero.mp (htf B (x - y) hB h1)
  have hφ_m₀ : φ m₀ = B := huniq (φ m₀) B (hφ_spec m₀).symm
  refine ⟨LinearMap.range φ, ?_, ⟨LinearEquiv.ofInjective φ hφ_inj⟩⟩
  intro hbot
  have hmem : B ∈ LinearMap.range φ := ⟨m₀, hφ_m₀⟩
  rw [hbot] at hmem
  exact hB hmem

private lemma part1 :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      (∀ I : Ideal R, I ≠ ⊥ → IsTFRank1 R I) ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M],
        IsTFRank1 R M → ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] I)) := by
  intro R _ _ _
  exact ⟨fun I hI => ideal_isTFRank1 I hI, fun _ _ _ hM => exists_ideal_equiv_of_isTFRank1 hM⟩

/-! ### Part 2: Exact Dedekind Domain Criterion -/

private lemma list_sum_map_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun j : Fin (a :: t).length => f ((a :: t).get j)).symm

private lemma projective_of_dedekind_ideal {R : Type} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) (hI : I ≠ ⊥) : Module.Projective R I := by
  let K := FractionRing R
  have hI_ne : (I : FractionalIdeal (nonZeroDivisors R) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have hmul : (I : FractionalIdeal (nonZeroDivisors R) K) *
      (I : FractionalIdeal (nonZeroDivisors R) K)⁻¹ = 1 :=
    (isDedekindDomain_iff_mul_inv_cancel (K := K)).mp inferInstance _ hI_ne
  have h1 : (1 : K) ∈ (I : FractionalIdeal (nonZeroDivisors R) K) *
      (I : FractionalIdeal (nonZeroDivisors R) K)⁻¹ := by
    rw [hmul]
    exact FractionalIdeal.one_mem_one (nonZeroDivisors R)
  have hex : ∃ l : List (I × K),
      (∀ p ∈ l, p.2 ∈ (I : FractionalIdeal (nonZeroDivisors R) K)⁻¹) ∧
      (l.map fun p => algebraMap R K p.1.1 * p.2).sum = 1 := by
    refine FractionalIdeal.mul_induction_on h1 ?_ ?_
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hx
      exact ⟨[(⟨a, ha⟩, y)], by simp [hy], by simp⟩
    · rintro x y ⟨l₁, hl₁, hs₁⟩ ⟨l₂, hl₂, hs₂⟩
      refine ⟨l₁ ++ l₂, fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), ?_⟩
      simp [hs₁, hs₂]
  obtain ⟨l, hl_mem, hl_sum⟩ := hex
  have hsum_fin : ∑ j : Fin l.length, algebraMap R K (l.get j).1.1 * (l.get j).2 = 1 := by
    rw [← hl_sum, list_sum_map_eq_fin_sum]
  have hmem_one : ∀ (j : Fin l.length) (x : I),
      (l.get j).2 * algebraMap R K x.1 ∈ (1 : FractionalIdeal (nonZeroDivisors R) K) := by
    intro j x
    have hj := hl_mem (l.get j) (List.get_mem l j)
    exact (FractionalIdeal.mem_inv_iff hI_ne).mp hj _
      (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors R) x.2)
  classical
  let coeffFun : Fin l.length → I → R := fun j x =>
    Classical.choose ((FractionalIdeal.mem_one_iff (S := nonZeroDivisors R)).mp (hmem_one j x))
  have hcoeff : ∀ (j : Fin l.length) (x : I),
      algebraMap R K (coeffFun j x) = (l.get j).2 * algebraMap R K x.1 := fun j x =>
    Classical.choose_spec
      ((FractionalIdeal.mem_one_iff (S := nonZeroDivisors R)).mp (hmem_one j x))
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let sec : I →ₗ[R] (Fin l.length → R) :=
    { toFun := fun x j => coeffFun j x
      map_add' := fun x y => by
        ext j
        apply hinj
        simp only [Pi.add_apply, map_add, hcoeff]
        change (l.get j).2 * algebraMap R K (x.1 + y.1) = _
        rw [map_add, mul_add]
      map_smul' := fun r x => by
        ext j
        apply hinj
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hcoeff]
        change (l.get j).2 * algebraMap R K (r * x.1) = _
        rw [map_mul]
        ring }
  let proj : (Fin l.length → R) →ₗ[R] I :=
    { toFun := fun v => ∑ j : Fin l.length, v j • (l.get j).1
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hsplit : proj.comp sec = LinearMap.id := by
    ext x
    change (∑ j : Fin l.length, coeffFun j x • (l.get j).1).1 = x.1
    apply hinj
    rw [Submodule.coe_sum, map_sum]
    calc
      ∑ j : Fin l.length, algebraMap R K (coeffFun j x • (l.get j).1).1
          = ∑ j : Fin l.length, algebraMap R K (coeffFun j x) * algebraMap R K (l.get j).1.1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            change algebraMap R K (coeffFun j x * (l.get j).1.1) = _
            rw [map_mul]
      _ = ∑ j : Fin l.length, ((l.get j).2 * algebraMap R K x.1) * algebraMap R K (l.get j).1.1 := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcoeff]
      _ = (∑ j : Fin l.length, algebraMap R K (l.get j).1.1 * (l.get j).2) * algebraMap R K x.1 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = algebraMap R K x.1 := by rw [hsum_fin, one_mul]
  exact Module.Projective.of_split sec proj hsplit

private lemma ideal_invertible_of_projective {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊥) (hP : Module.Projective R I) :
    ∃ L : FractionalIdeal (nonZeroDivisors R) (FractionRing R),
      (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) * L = 1 := by
  let K := FractionRing R
  have : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Projective R I := hP
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R I
  obtain ⟨sec, hsplit⟩ := Module.projective_lifting_property s LinearMap.id hs
  let a : Fin n → I := fun j => s (Pi.single j 1)
  let f : Fin n → (I →ₗ[R] R) := fun j => (LinearMap.proj j).comp sec
  have hrecon : ∀ x : I, ∑ j : Fin n, f j x * (a j).1 = x.1 := by
    intro x
    have hx : s (sec x) = x := LinearMap.congr_fun hsplit x
    have hvec : sec x = ∑ j : Fin n, f j x • Pi.single j (1 : R) := by
      ext k
      simp [f, Finset.sum_apply, Pi.single_apply]
    have hsum : ∑ j : Fin n, f j x • a j = x := by
      calc
        ∑ j : Fin n, f j x • a j = s (∑ j : Fin n, f j x • Pi.single j (1 : R)) := by
          simp [map_sum, map_smul, a]
        _ = s (sec x) := by rw [← hvec]
        _ = x := hx
    have hval := congrArg Subtype.val hsum
    simpa [Submodule.coe_sum] using hval
  obtain ⟨x₀_val, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let x₀ : I := ⟨x₀_val, hx₀_mem⟩
  have hx₀_map : algebraMap R K x₀.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hx₀_ne
  let q : Fin n → K := fun j => algebraMap R K (f j x₀) / algebraMap R K x₀.1
  have hqf : ∀ (j : Fin n) (x : I), q j * algebraMap R K x.1 = algebraMap R K (f j x) := by
    intro j x
    have hsmul : x₀.1 • x = x.1 • x₀ := by
      apply Subtype.ext
      change x₀.1 * x.1 = x.1 * x₀.1
      ring
    have hf_eq : x₀.1 * f j x = x.1 * f j x₀ := by
      have h := congrArg (f j) hsmul
      rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h
      exact h
    have hmap : algebraMap R K x₀.1 * algebraMap R K (f j x) =
        algebraMap R K x.1 * algebraMap R K (f j x₀) := by
      rw [← map_mul, ← map_mul, hf_eq]
    apply mul_left_cancel₀ hx₀_map
    dsimp only [q]
    calc
      algebraMap R K x₀.1 * (algebraMap R K (f j x₀) / algebraMap R K x₀.1 * algebraMap R K x.1)
          = (algebraMap R K x₀.1 * (algebraMap R K (f j x₀) / algebraMap R K x₀.1)) *
            algebraMap R K x.1 := by ring
      _ = algebraMap R K (f j x₀) * algebraMap R K x.1 := by rw [mul_div_cancel₀ _ hx₀_map]
      _ = algebraMap R K x.1 * algebraMap R K (f j x₀) := mul_comm _ _
      _ = algebraMap R K x₀.1 * algebraMap R K (f j x) := hmap.symm
  have hsum_one : ∑ j : Fin n, algebraMap R K (a j).1 * q j = 1 := by
    apply mul_right_cancel₀ hx₀_map
    rw [one_mul, Finset.sum_mul]
    calc
      ∑ j : Fin n, algebraMap R K (a j).1 * q j * algebraMap R K x₀.1
          = ∑ j : Fin n, algebraMap R K (a j).1 * (q j * algebraMap R K x₀.1) := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, algebraMap R K (a j).1 * algebraMap R K (f j x₀) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hqf j x₀]
      _ = algebraMap R K (∑ j : Fin n, f j x₀ * (a j).1) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_comm]
      _ = algebraMap R K x₀.1 := by rw [hrecon x₀]
  let L : FractionalIdeal (nonZeroDivisors R) K := FractionalIdeal.spanFinset R Finset.univ q
  refine ⟨L, le_antisymm ?_ ?_⟩
  · refine FractionalIdeal.mul_le.mpr ?_
    intro x hx y hy
    obtain ⟨rx, hrx, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hx
    have hy_span : y ∈ Submodule.span R (q '' (Finset.univ : Finset (Fin n))) := by
      have : y ∈ (L : Submodule R K) := hy
      rwa [FractionalIdeal.spanFinset_coe] at this
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
    · rintro z ⟨j, _, rfl⟩
      rw [mul_comm, hqf j ⟨rx, hrx⟩]
      exact (FractionalIdeal.mem_one_iff (S := nonZeroDivisors R)).mpr ⟨f j ⟨rx, hrx⟩, rfl⟩
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hu
  · refine FractionalIdeal.one_le.mpr ?_
    rw [← hsum_one]
    refine Submodule.sum_mem _ fun j _ => ?_
    have ha_mem : algebraMap R K (a j).1 ∈
        (I : FractionalIdeal (nonZeroDivisors R) K) :=
      FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors R) (a j).2
    have hq_mem : q j ∈ L := by
      change q j ∈ (L : Submodule R K)
      rw [FractionalIdeal.spanFinset_coe]
      exact Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
    exact FractionalIdeal.mul_mem_mul ha_mem hq_mem

private lemma part2 :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      IsDedekindDomain R ↔
        (∀ (M : Type) [AddCommGroup M] [Module R M],
          IsTFRank1 R M → Module.Projective R M) := by
  intro R _ _ _
  constructor
  · intro hDed M _ _ hM
    have : IsDedekindDomain R := hDed
    obtain ⟨I, hI, ⟨e⟩⟩ := exists_ideal_equiv_of_isTFRank1 hM
    have : Module.Projective R I := projective_of_dedekind_ideal I hI
    exact Module.Projective.of_equiv' e.symm
  · intro hall
    let K := FractionRing R
    refine (isDedekindDomain_iff_mul_inv_cancel (K := K)).mpr ?_
    intro J hJ
    obtain ⟨a, I, ha, hJ_eq⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (K := K) J
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      apply hJ
      rw [hJ_eq, hbot, FractionalIdeal.coeIdeal_bot, mul_zero, FractionalIdeal.bot_eq_zero]
    have hProj : Module.Projective R I := hall I (ideal_isTFRank1 I hI_ne)
    obtain ⟨L, hIL⟩ := ideal_invertible_of_projective I hI_ne hProj
    have ha_map : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
    refine (FractionalIdeal.mul_inv_cancel_iff K).mpr
      ⟨FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * L, ?_⟩
    rw [hJ_eq]
    calc
      FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a)⁻¹ *
          (I : FractionalIdeal (nonZeroDivisors R) K) *
          (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * L)
          = (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a)⁻¹ *
              FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a)) *
            ((I : FractionalIdeal (nonZeroDivisors R) K) * L) := by ring
      _ = 1 * 1 := by
            rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha_map,
              FractionalIdeal.spanSingleton_one, hIL]
      _ = 1 := one_mul 1

/-! ### Part 3: UFD Primitive Ideals, Duals, and Reflexivity Criterion -/

private def IsPrimitiveIdeal {R : Type} [CommRing R] (K : Ideal R) : Prop :=
  ∀ d : R, (∀ x ∈ K, d ∣ x) → IsUnit d

private lemma primitive_ne_bot {R : Type} [CommRing R] [IsDomain R] {K : Ideal R}
    (hK : IsPrimitiveIdeal K) : K ≠ ⊥ := by
  intro hbot
  have h0 : IsUnit (0 : R) := hK 0 fun x hx => by
    rw [hbot] at hx
    rw [Ideal.mem_bot.mp hx]
  exact not_isUnit_zero h0

private lemma primitive_top {R : Type} [CommRing R] : IsPrimitiveIdeal (⊤ : Ideal R) := by
  intro d hd
  exact isUnit_of_dvd_one (hd 1 Submodule.mem_top)

private lemma ideal_mul_span_singleton_equiv {R : Type} [CommRing R] [IsDomain R]
    {g : R} (hg : g ≠ 0) (K : Ideal R) :
    Nonempty (K ≃ₗ[R] ↥(Ideal.span {g} * K)) := by
  let φ : K →ₗ[R] ↥(Ideal.span {g} * K) :=
    { toFun := fun y =>
        ⟨g * y.1, Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g)) y.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change g * (x.1 + y.1) = g * x.1 + g * y.1
        ring
      map_smul' := fun r x => by
        apply Subtype.ext
        change g * (r * x.1) = r * (g * x.1)
        ring }
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hval : g * x.1 = g * y.1 := congrArg Subtype.val hxy
    exact Subtype.ext (mul_left_cancel₀ hg hval)
  · intro z
    have hz : z.1 ∈ K * Ideal.span {g} := by rw [mul_comm]; exact z.2
    obtain ⟨y, hy, hyz⟩ := Ideal.mem_mul_span_singleton.mp hz
    refine ⟨⟨y, hy⟩, ?_⟩
    apply Subtype.ext
    change g * y = z.1
    rw [mul_comm]
    exact hyz

private lemma ideal_span_singleton_equiv_ring {R : Type} [CommRing R] [IsDomain R]
    {g : R} (hg : g ≠ 0) : Nonempty (↥(Ideal.span ({g} : Set R)) ≃ₗ[R] R) := by
  have h1 : Ideal.span ({g} : Set R) = Ideal.span {g} * (⊤ : Ideal R) := by
    rw [Ideal.mul_top]
  obtain ⟨e1⟩ := ideal_mul_span_singleton_equiv hg (⊤ : Ideal R)
  let eTop : (⊤ : Ideal R) ≃ₗ[R] R := Submodule.topEquiv
  have e2 : ↥(Ideal.span {g} * (⊤ : Ideal R)) ≃ₗ[R] ↥(Ideal.span ({g} : Set R)) :=
    LinearEquiv.ofEq _ _ h1.symm
  exact ⟨(e1.trans e2).symm.trans eTop⟩

private lemma ufd_ideal_factor_primitive {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ (g : R) (K : Ideal R), g ≠ 0 ∧ IsPrimitiveIdeal K ∧ I = Ideal.span {g} * K := by
  classical
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  change Ideal.span (s : Set R) = I at hs
  let g : R := s.gcd id
  have hg_dvd_mem : ∀ x ∈ I, g ∣ x := by
    intro x hx
    have hle : Ideal.span (s : Set R) ≤ Ideal.span {g} := by
      refine Ideal.span_le.mpr fun y hy => Ideal.mem_span_singleton.mpr ?_
      exact Finset.gcd_dvd hy
    rw [hs] at hle
    exact Ideal.mem_span_singleton.mp (hle hx)
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hI
    rw [eq_bot_iff]
    intro x hx
    have h0 : (0 : R) ∣ x := by simpa [hg0] using hg_dvd_mem x hx
    simpa using zero_dvd_iff.mp h0
  let K : Ideal R := Submodule.comap (LinearMap.mulLeft R g) I
  have hI_eq : I = Ideal.span {g} * K := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, rfl⟩ := hg_dvd_mem x hx
      have hyK : y ∈ K := hx
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g)) hyK
    · refine Ideal.mul_le.mpr fun a ha b hb => ?_
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hgb : g * b ∈ I := hb
      have heq : g * r * b = r * (g * b) := by ring
      rw [heq]
      exact I.mul_mem_left r hgb
  have hK_prim : IsPrimitiveIdeal K := by
    intro d hd
    have hgd : g * d ∣ g := by
      refine Finset.dvd_gcd fun x hx => ?_
      have hxI : x ∈ I := by rw [← hs]; exact Ideal.subset_span hx
      obtain ⟨y, rfl⟩ := hg_dvd_mem x hxI
      have hyK : y ∈ K := hxI
      exact mul_dvd_mul_left g (hd y hyK)
    obtain ⟨u, hu⟩ := hgd
    have hdu : d * u = 1 := by
      apply mul_left_cancel₀ hg_ne
      calc
        g * (d * u) = g * d * u := by ring
        _ = g := hu.symm
        _ = g * 1 := (mul_one g).symm
    exact isUnit_iff_exists_inv.mpr ⟨u, hdu⟩
  exact ⟨g, K, hg_ne, hK_prim, hI_eq⟩

private lemma ufd_dvd_of_dvd_mul_primitive {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {K : Ideal R} (hK : IsPrimitiveIdeal K)
    {a b : R} (hb : b ≠ 0) (hdvd : ∀ y ∈ K, b ∣ a * y) : b ∣ a := by
  obtain ⟨v, u, d, huv, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors b hb a
  have hd : d ≠ 0 := left_ne_zero_of_mul hb
  have hv_unit : IsUnit v := hK v fun y hy => by
    have h1 : d * v ∣ d * (u * y) := by simpa [mul_assoc] using hdvd y hy
    have h2 : v ∣ u * y := (mul_dvd_mul_iff_left hd).mp h1
    exact huv.dvd_of_dvd_mul_left h2
  exact mul_dvd_mul_left d hv_unit.dvd

private lemma ufd_dual_of_primitive {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {g : R} {K I : Ideal R}
    (hK : IsPrimitiveIdeal K) (hI : I = Ideal.span {g} * K) (f : I →ₗ[R] R) :
    ∃! c : R, ∀ (y : R) (hy : g * y ∈ I), f ⟨g * y, hy⟩ = c * y := by
  have hK_ne : K ≠ ⊥ := primitive_ne_bot hK
  obtain ⟨y₀, hy₀K, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
  have hmem_of_K : ∀ y ∈ K, g * y ∈ I := fun y hy => by
    rw [hI]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g)) hy
  have hgy₀ : g * y₀ ∈ I := hmem_of_K y₀ hy₀K
  have hcross : ∀ (y : R) (hy : g * y ∈ I),
      y₀ * f ⟨g * y, hy⟩ = y * f ⟨g * y₀, hgy₀⟩ := by
    intro y hy
    have hsmul : y₀ • (⟨g * y, hy⟩ : I) = y • (⟨g * y₀, hgy₀⟩ : I) := by
      apply Subtype.ext
      change y₀ * (g * y) = y * (g * y₀)
      ring
    have h := congrArg f hsmul
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hdvd : y₀ ∣ f ⟨g * y₀, hgy₀⟩ := by
    refine ufd_dvd_of_dvd_mul_primitive hK hy₀_ne fun y hyK => ?_
    refine ⟨f ⟨g * y, hmem_of_K y hyK⟩, ?_⟩
    rw [mul_comm, ← hcross y (hmem_of_K y hyK)]
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_, ?_⟩
  · intro y hy
    apply mul_left_cancel₀ hy₀_ne
    calc
      y₀ * f ⟨g * y, hy⟩ = y * f ⟨g * y₀, hgy₀⟩ := hcross y hy
      _ = y * (y₀ * c) := by rw [hc]
      _ = y₀ * (c * y) := by ring
  · intro c' hc'
    have h1 := hc' y₀ hgy₀
    apply mul_right_cancel₀ hy₀_ne
    rw [← h1, hc, mul_comm]

private lemma ufd_isReflexive_ideal_imp_equiv_ring {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    {I : Ideal R} (hI : I ≠ ⊥) (hRefl : IsReflexive R I) : Nonempty (I ≃ₗ[R] R) := by
  obtain ⟨g, K, hg, hK, hI_eq⟩ := ufd_ideal_factor_primitive I hI
  have hK_ne : K ≠ ⊥ := primitive_ne_bot hK
  obtain ⟨y₀, hy₀K, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
  have hgy₀ : g * y₀ ∈ I := by
    rw [hI_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g)) hy₀K
  classical
  let coeffOf : Module.Dual R I → R := fun f =>
    Classical.choose (ufd_dual_of_primitive hK hI_eq f).exists
  have hcoeffOf : ∀ (f : Module.Dual R I) (y : R) (hy : g * y ∈ I),
      f ⟨g * y, hy⟩ = coeffOf f * y := fun f =>
    Classical.choose_spec (ufd_dual_of_primitive hK hI_eq f).exists
  let Φ : Module.Dual R (Module.Dual R I) :=
    { toFun := coeffOf
      map_add' := fun f₁ f₂ => by
        apply mul_right_cancel₀ hy₀_ne
        have h12 := hcoeffOf (f₁ + f₂) y₀ hgy₀
        have h1 := hcoeffOf f₁ y₀ hgy₀
        have h2 := hcoeffOf f₂ y₀ hgy₀
        rw [← h12, LinearMap.add_apply, h1, h2, add_mul]
      map_smul' := fun r f => by
        apply mul_right_cancel₀ hy₀_ne
        have hrf := hcoeffOf (r • f) y₀ hgy₀
        have hf := hcoeffOf f y₀ hgy₀
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← hrf, LinearMap.smul_apply, smul_eq_mul, hf, mul_assoc] }
  obtain ⟨x, hx⟩ := hRefl.2 Φ
  have hx_mul : x.1 ∈ K * Ideal.span {g} := by rw [mul_comm, ← hI_eq]; exact x.2
  obtain ⟨y, hyK, hyx⟩ := Ideal.mem_mul_span_singleton.mp hx_mul
  have hsub : Φ I.subtype = g := by
    apply mul_right_cancel₀ hy₀_ne
    have h1 := hcoeffOf I.subtype y₀ hgy₀
    change coeffOf I.subtype * y₀ = g * y₀
    rw [← h1]
    rfl
  have hval : I.subtype x = Φ I.subtype := by
    have := LinearMap.congr_fun hx I.subtype
    simpa [Module.Dual.eval_apply] using this
  have hgy : g * y = g * 1 := by
    calc
      g * y = y * g := mul_comm g y
      _ = x.1 := hyx
      _ = I.subtype x := rfl
      _ = Φ I.subtype := hval
      _ = g := hsub
      _ = g * 1 := (mul_one g).symm
  have hy1 : y = 1 := mul_left_cancel₀ hg hgy
  have h1K : (1 : R) ∈ K := hy1 ▸ hyK
  have hK_top : K = ⊤ := Ideal.eq_top_of_isUnit_mem K h1K isUnit_one
  have hI_span : I = Ideal.span {g} := by rw [hI_eq, hK_top, Ideal.mul_top]
  obtain ⟨e⟩ := ideal_span_singleton_equiv_ring hg
  exact ⟨(LinearEquiv.ofEq I (Ideal.span {g}) hI_span).trans e⟩

private lemma part3 :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
      (M : Type) [AddCommGroup M] [Module R M],
      IsTFRank1 R M →
        (Module.Projective R M ↔ IsReflexive R M) ∧
        (IsReflexive R M ↔ Nonempty (M ≃ₗ[R] R)) := by
  intro R _ _ _ _ M _ _ hM
  have h12 : Module.Projective R M → IsReflexive R M := by
    intro hP
    have : Module.Finite R M := hM.1
    have : Module.Projective R M := hP
    exact Module.bijective_dual_eval R M
  have h23 : IsReflexive R M → Nonempty (M ≃ₗ[R] R) := by
    intro hRefl
    obtain ⟨I, hI, ⟨e⟩⟩ := exists_ideal_equiv_of_isTFRank1 hM
    have : Module.IsReflexive R M := ⟨hRefl⟩
    have : Module.IsReflexive R I := Module.equiv e
    obtain ⟨eI⟩ := ufd_isReflexive_ideal_imp_equiv_ring hI (Module.bijective_dual_eval R I)
    exact ⟨e.trans eI⟩
  have h31 : Nonempty (M ≃ₗ[R] R) → Module.Projective R M := by
    rintro ⟨e⟩
    exact Module.Projective.of_equiv' e.symm
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-! ### Part 4: UFD Ideal Isomorphism Characterization & `Spec Z[X]` -/

private lemma ufd_ideal_equiv_iff {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    {g₁ g₂ : R} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {K₁ K₂ I J : Ideal R}
    (hK₁ : IsPrimitiveIdeal K₁) (hK₂ : IsPrimitiveIdeal K₂)
    (hI : I = Ideal.span {g₁} * K₁) (hJ : J = Ideal.span {g₂} * K₂) :
    Nonempty (I ≃ₗ[R] J) ↔ K₁ = K₂ := by
  constructor
  · rintro ⟨e⟩
    let f : I →ₗ[R] R := J.subtype.comp e.toLinearMap
    obtain ⟨c, hc, _⟩ := ufd_dual_of_primitive hK₁ hI f
    have hmemI : ∀ y ∈ K₁, g₁ * y ∈ I := fun y hy => by
      rw [hI]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g₁)) hy
    have hmemJ_of_K₁ : ∀ y ∈ K₁, c * y ∈ J := by
      intro y hy
      have hcy : c * y = (e ⟨g₁ * y, hmemI y hy⟩).1 := (hc y (hmemI y hy)).symm
      rw [hcy]
      exact (e ⟨g₁ * y, hmemI y hy⟩).2
    have hJ_eq_c : J = Ideal.span {c} * K₁ := by
      refine le_antisymm ?_ ?_
      · intro z hz
        let x : I := e.symm ⟨z, hz⟩
        have hx_mul : x.1 ∈ K₁ * Ideal.span {g₁} := by rw [mul_comm, ← hI]; exact x.2
        obtain ⟨y, hyK₁, hyx⟩ := Ideal.mem_mul_span_singleton.mp hx_mul
        have hgy : g₁ * y = x.1 := by rw [mul_comm]; exact hyx
        have hmem_gy : g₁ * y ∈ I := hgy ▸ x.2
        have hx_eq : (⟨g₁ * y, hmem_gy⟩ : I) = x := Subtype.ext hgy
        have hz_eq : z = c * y := by
          have he_apply : e ⟨g₁ * y, hmem_gy⟩ = ⟨z, hz⟩ := by
            rw [hx_eq]
            exact e.apply_symm_apply ⟨z, hz⟩
          have h1 := hc y hmem_gy
          have h2 : f ⟨g₁ * y, hmem_gy⟩ = z := congrArg Subtype.val he_apply
          rw [← h2, h1]
        rw [hz_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hyK₁
      · refine Ideal.mul_le.mpr fun a ha y hy => ?_
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        have hcy : c * y ∈ J := hmemJ_of_K₁ y hy
        have heq : c * r * y = r * (c * y) := by ring
        rw [heq]
        exact J.mul_mem_left r hcy
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hK₂_ne : K₂ ≠ ⊥ := primitive_ne_bot hK₂
      obtain ⟨y₂, hy₂K, hy₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₂_ne
      have hmem : g₂ * y₂ ∈ J := by
        rw [hJ]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g₂)) hy₂K
      rw [hJ_eq_c, hc0, Ideal.span_singleton_zero, Ideal.bot_mul] at hmem
      exact mul_ne_zero hg₂ hy₂_ne hmem
    have hc_dvd_g₂ : c ∣ g₂ := by
      refine ufd_dvd_of_dvd_mul_primitive hK₂ hc_ne fun y hy => ?_
      have hmem : g₂ * y ∈ K₁ * Ideal.span {c} := by
        rw [mul_comm, ← hJ_eq_c, hJ]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g₂)) hy
      obtain ⟨z, _, hzc⟩ := Ideal.mem_mul_span_singleton.mp hmem
      exact ⟨z, by rw [mul_comm c z]; exact hzc.symm⟩
    have hg₂_dvd_c : g₂ ∣ c := by
      refine ufd_dvd_of_dvd_mul_primitive hK₁ hg₂ fun y hy => ?_
      have hmem : c * y ∈ K₂ * Ideal.span {g₂} := by
        rw [mul_comm, ← hJ, hJ_eq_c]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hy
      obtain ⟨z, _, hzg⟩ := Ideal.mem_mul_span_singleton.mp hmem
      exact ⟨z, by rw [mul_comm g₂ z]; exact hzg.symm⟩
    obtain ⟨u, hu⟩ := hg₂_dvd_c
    obtain ⟨v, hv⟩ := hc_dvd_g₂
    have huv : u * v = 1 := by
      apply mul_left_cancel₀ hg₂
      calc
        g₂ * (u * v) = (g₂ * u) * v := by ring
        _ = c * v := by rw [← hu]
        _ = g₂ := hv.symm
        _ = g₂ * 1 := (mul_one g₂).symm
    have hvu : v * u = 1 := by rw [mul_comm]; exact huv
    ext y
    constructor
    · intro hy
      have hmem : c * y ∈ K₂ * Ideal.span {g₂} := by
        rw [mul_comm, ← hJ]
        exact hmemJ_of_K₁ y hy
      obtain ⟨z, hzK₂, hzg⟩ := Ideal.mem_mul_span_singleton.mp hmem
      have hEq : g₂ * (u * y) = g₂ * z := by
        calc
          g₂ * (u * y) = (g₂ * u) * y := by ring
          _ = c * y := by rw [← hu]
          _ = z * g₂ := hzg.symm
          _ = g₂ * z := mul_comm z g₂
      have huy : u * y = z := mul_left_cancel₀ hg₂ hEq
      have hmem2 : v * (u * y) ∈ K₂ := K₂.mul_mem_left v (huy ▸ hzK₂)
      simpa [← mul_assoc, hvu] using hmem2
    · intro hy
      have hmem : g₂ * y ∈ K₁ * Ideal.span {c} := by
        rw [mul_comm, ← hJ_eq_c, hJ]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g₂)) hy
      obtain ⟨z, hzK₁, hzc⟩ := Ideal.mem_mul_span_singleton.mp hmem
      have hEq : c * (v * y) = c * z := by
        calc
          c * (v * y) = (c * v) * y := by ring
          _ = g₂ * y := by rw [← hv]
          _ = z * c := hzc.symm
          _ = c * z := mul_comm z c
      have hvy : v * y = z := mul_left_cancel₀ hc_ne hEq
      have hmem2 : u * (v * y) ∈ K₁ := K₁.mul_mem_left u (hvy ▸ hzK₁)
      simpa [← mul_assoc, huv] using hmem2
  · intro hK_eq
    subst hK_eq
    obtain ⟨e1⟩ := ideal_mul_span_singleton_equiv hg₁ K₁
    obtain ⟨e2⟩ := ideal_mul_span_singleton_equiv hg₂ K₁
    have eI : I ≃ₗ[R] ↥(Ideal.span {g₁} * K₁) := LinearEquiv.ofEq I _ hI
    have eJ : ↥(Ideal.span {g₂} * K₁) ≃ₗ[R] J := LinearEquiv.ofEq _ J hJ.symm
    exact ⟨eI.trans (e1.symm.trans (e2.trans eJ))⟩

private lemma ufd_primitive_mul {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {K₁ K₂ : Ideal R}
    (hK₁ : IsPrimitiveIdeal K₁) (hK₂ : IsPrimitiveIdeal K₂) :
    IsPrimitiveIdeal (K₁ * K₂) := by
  intro d hd
  by_contra hd_nu
  have hd_ne : d ≠ 0 := by
    intro hd0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (primitive_ne_bot hK₁)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (primitive_ne_bot hK₂)
    have h0 : (0 : R) ∣ x * y := by simpa [hd0] using hd (x * y) (Ideal.mul_mem_mul hx hy)
    exact mul_ne_zero hx0 hy0 (zero_dvd_iff.mp h0)
  obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hnot_all₁ : ¬ ∀ x ∈ K₁, π ∣ x := fun h => hπ_prime.not_isUnit (hK₁ π h)
  push Not at hnot_all₁
  obtain ⟨x₀, hx₀K₁, hπ_ndvd_x₀⟩ := hnot_all₁
  have hall₂ : ∀ y ∈ K₂, π ∣ y := by
    intro y hy
    have hmul : π ∣ x₀ * y := hπ_dvd.trans (hd (x₀ * y) (Ideal.mul_mem_mul hx₀K₁ hy))
    exact (hπ_prime.dvd_or_dvd hmul).resolve_left hπ_ndvd_x₀
  exact hπ_prime.not_isUnit (hK₂ π hall₂)

private lemma ideal_mul_ne_bot {R : Type} [CommRing R] [IsDomain R] {I J : Ideal R}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  intro hbot
  have hmem : x * y ∈ I * J := Ideal.mul_mem_mul hx hy
  rw [hbot] at hmem
  exact mul_ne_zero hx0 hy0 hmem

private lemma fin_prod_ideal_ne_bot {R : Type} [CommRing R] [IsDomain R] :
    ∀ (k : ℕ) (f : Fin k → Ideal R), (∀ i, f i ≠ ⊥) → (∏ i : Fin k, f i) ≠ ⊥ := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact top_ne_bot
  | succ k ih =>
    intro f hf
    rw [Fin.prod_univ_succ]
    exact ideal_mul_ne_bot (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

/-! ### Properties of `primeMaxIdeal p = (p, X)` in `Z[X]` -/

private lemma mem_primeMaxIdeal_iff (p : ℕ) (f : Polynomial ℤ) :
    f ∈ primeMaxIdeal p ↔ (p : ℤ) ∣ f.coeff 0 := by
  constructor
  · intro hf
    have hle : primeMaxIdeal p ≤ Ideal.comap (Polynomial.evalRingHom (0 : ℤ))
        (Ideal.span {(p : ℤ)}) := by
      refine Ideal.span_le.mpr ?_
      rintro g (rfl | rfl)
      · simp
      · simp
    have hmem : (p : ℤ) ∣ Polynomial.eval 0 f := by
      simpa [Ideal.mem_comap, Ideal.mem_span_singleton] using hle hf
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hmem
  · rintro ⟨k, hk⟩
    have hdiv : Polynomial.X * f.divX + Polynomial.C (f.coeff 0) = f :=
      Polynomial.X_mul_divX_add f
    rw [← hdiv]
    refine Ideal.add_mem _ ?_ ?_
    · have hX : Polynomial.X ∈ primeMaxIdeal p :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact Ideal.mul_mem_right f.divX _ hX
    · have hp : Polynomial.C (p : ℤ) ∈ primeMaxIdeal p :=
        Ideal.subset_span (Set.mem_insert _ _)
      rw [hk, map_mul]
      exact Ideal.mul_mem_right (Polynomial.C k) _ hp

private lemma primeMaxIdeal_ne_bot (p : ℕ) : primeMaxIdeal p ≠ ⊥ := by
  intro hbot
  have hX : Polynomial.X ∈ primeMaxIdeal p :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [hbot] at hX
  exact Polynomial.X_ne_zero hX

private lemma primeMaxIdeal_isMaximal {p : ℕ} (hp : Nat.Prime p) :
    (primeMaxIdeal p).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  let ev : Polynomial ℤ →+* ZMod p :=
    (Int.castRingHom (ZMod p)).comp (Polynomial.evalRingHom (0 : ℤ))
  have hker : RingHom.ker ev = primeMaxIdeal p := by
    ext f
    rw [RingHom.mem_ker, mem_primeMaxIdeal_iff]
    simp only [ev, RingHom.comp_apply, Polynomial.coe_evalRingHom, eq_intCast,
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff 0) p
  have hsurj : Function.Surjective ev := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨Polynomial.C k, by simp [ev]⟩
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective ev hsurj

private lemma primeMaxIdeal_isPrimitive {p : ℕ} (hp : Nat.Prime p) :
    IsPrimitiveIdeal (primeMaxIdeal p) := by
  intro d hd
  have hd_p : d ∣ Polynomial.C (p : ℤ) :=
    hd (Polynomial.C (p : ℤ)) (Ideal.subset_span (Set.mem_insert _ _))
  have hd_X : d ∣ Polynomial.X :=
    hd Polynomial.X (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hp_ne : Polynomial.C (p : ℤ) ≠ 0 := by
    simp [hp.ne_zero]
  have hdeg : d.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hd_p hp_ne
    simpa using hle
  have hd_eq : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨q, hq⟩ := hd_X
  have hcoeff1 : d.coeff 0 * q.coeff 1 = 1 := by
    have := congrArg (fun r : Polynomial ℤ => r.coeff 1) hq
    rw [hd_eq, Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at this
    exact this.symm
  have hunit_k : IsUnit (d.coeff 0) := isUnit_iff_exists_inv.mpr ⟨q.coeff 1, hcoeff1⟩
  rw [hd_eq]
  exact hunit_k.map Polynomial.C

private lemma X_not_mem_primeMaxIdeal_sq {p : ℕ} (hp : Nat.Prime p) :
    Polynomial.X ∉ primeMaxIdeal p * primeMaxIdeal p := by
  have hdvd : ∀ f ∈ primeMaxIdeal p * primeMaxIdeal p, (p : ℤ) ∣ f.coeff 1 := by
    intro f hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have ha0 : (p : ℤ) ∣ a.coeff 0 := (mem_primeMaxIdeal_iff p a).mp ha
      have hb0 : (p : ℤ) ∣ b.coeff 0 := (mem_primeMaxIdeal_iff p b).mp hb
      have hmul1 : (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp
      rw [hmul1]
      exact dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_right hb0 _)
    · intro x y hx hy
      rw [Polynomial.coeff_add]
      exact dvd_add hx hy
  intro hX
  have hp1 : (p : ℤ) ∣ (1 : ℤ) := by
    simpa [Polynomial.coeff_X_one] using hdvd Polynomial.X hX
  have hp1_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
  exact hp.ne_one (Nat.eq_one_of_dvd_one hp1_nat)

private lemma primeMaxIdeal_not_projective {p : ℕ} (hp : Nat.Prime p) :
    ¬ Module.Projective (Polynomial ℤ) (primeMaxIdeal p) := by
  intro hProj
  have htf := ideal_isTFRank1 (primeMaxIdeal p) (primeMaxIdeal_ne_bot p)
  have h3 := part3 (Polynomial ℤ) (primeMaxIdeal p) htf
  have hfree : Nonempty (primeMaxIdeal p ≃ₗ[Polynomial ℤ] Polynomial ℤ) :=
    h3.2.mp (h3.1.mp hProj)
  let eTop : Polynomial ℤ ≃ₗ[Polynomial ℤ] (⊤ : Ideal (Polynomial ℤ)) := Submodule.topEquiv.symm
  obtain ⟨e⟩ := hfree
  have hEqTop : primeMaxIdeal p = ⊤ :=
    (ufd_ideal_equiv_iff (g₁ := (1 : Polynomial ℤ)) (g₂ := (1 : Polynomial ℤ))
      one_ne_zero one_ne_zero (primeMaxIdeal_isPrimitive hp) primitive_top
      (by simp) (by simp)).mp ⟨e.trans eTop⟩
  exact (primeMaxIdeal_isMaximal hp).ne_top hEqTop

private lemma primeMaxIdeal_atom {p : ℕ} (hp : Nat.Prime p)
    (J₁ J₂ : Ideal (Polynomial ℤ)) (hJ₁ : J₁ ≠ ⊥) (hJ₂ : J₂ ≠ ⊥)
    (he : Nonempty (↥(J₁ * J₂) ≃ₗ[Polynomial ℤ] primeMaxIdeal p)) :
    Nonempty (J₁ ≃ₗ[Polynomial ℤ] Polynomial ℤ) ∨
      Nonempty (J₂ ≃ₗ[Polynomial ℤ] Polynomial ℤ) := by
  obtain ⟨g₁, K₁, hg₁, hK₁, hJ₁_eq⟩ := ufd_ideal_factor_primitive J₁ hJ₁
  obtain ⟨g₂, K₂, hg₂, hK₂, hJ₂_eq⟩ := ufd_ideal_factor_primitive J₂ hJ₂
  have hprod_eq : J₁ * J₂ = Ideal.span {g₁ * g₂} * (K₁ * K₂) := by
    rw [hJ₁_eq, hJ₂_eq, ← Ideal.span_singleton_mul_span_singleton]
    ring
  have hKmul : K₁ * K₂ = primeMaxIdeal p :=
    (ufd_ideal_equiv_iff (mul_ne_zero hg₁ hg₂) one_ne_zero
      (ufd_primitive_mul hK₁ hK₂) (primeMaxIdeal_isPrimitive hp)
      hprod_eq (by simp)).mp he
  have hmax : (primeMaxIdeal p).IsMaximal := primeMaxIdeal_isMaximal hp
  have hprime : (primeMaxIdeal p).IsPrime := hmax.isPrime
  have hle_or : K₁ ≤ primeMaxIdeal p ∨ K₂ ≤ primeMaxIdeal p :=
    hprime.mul_le.mp (le_of_eq hKmul)
  have hother_top : ∀ A B : Ideal (Polynomial ℤ),
      A * B = primeMaxIdeal p → A ≤ primeMaxIdeal p → B = ⊤ := by
    intro A B hAB hA
    by_contra hB
    obtain ⟨M, hM_max, hBM⟩ := Ideal.exists_le_maximal B hB
    have hIp_le_M : primeMaxIdeal p ≤ M := by
      rw [← hAB]
      exact Ideal.mul_le_right.trans hBM
    have hIp_eq_M : primeMaxIdeal p = M := hmax.eq_of_le hM_max.ne_top hIp_le_M
    have hB_le : B ≤ primeMaxIdeal p := hIp_eq_M ▸ hBM
    have hsq : primeMaxIdeal p ≤ primeMaxIdeal p * primeMaxIdeal p := by
      calc
        primeMaxIdeal p = A * B := hAB.symm
        _ ≤ primeMaxIdeal p * primeMaxIdeal p := Ideal.mul_mono hA hB_le
    have hX : Polynomial.X ∈ primeMaxIdeal p :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact X_not_mem_primeMaxIdeal_sq hp (hsq hX)
  rcases hle_or with hK₁_le | hK₂_le
  · right
    have hK₂_top : K₂ = ⊤ := hother_top K₁ K₂ hKmul hK₁_le
    have hJ₂_span : J₂ = Ideal.span {g₂} := by rw [hJ₂_eq, hK₂_top, Ideal.mul_top]
    obtain ⟨e⟩ := ideal_span_singleton_equiv_ring hg₂
    exact ⟨(LinearEquiv.ofEq J₂ _ hJ₂_span).trans e⟩
  · left
    have hK₁_top : K₁ = ⊤ := hother_top K₂ K₁ (by rw [mul_comm]; exact hKmul) hK₂_le
    have hJ₁_span : J₁ = Ideal.span {g₁} := by rw [hJ₁_eq, hK₁_top, Ideal.mul_top]
    obtain ⟨e⟩ := ideal_span_singleton_equiv_ring hg₁
    exact ⟨(LinearEquiv.ofEq J₁ _ hJ₁_span).trans e⟩

private lemma primeMaxIdeal_noniso {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) : IsEmpty (primeMaxIdeal p ≃ₗ[Polynomial ℤ] primeMaxIdeal q) := by
  refine ⟨fun e => ?_⟩
  have heq : primeMaxIdeal p = primeMaxIdeal q :=
    (ufd_ideal_equiv_iff (g₁ := (1 : Polynomial ℤ)) (g₂ := (1 : Polynomial ℤ))
      one_ne_zero one_ne_zero (primeMaxIdeal_isPrimitive hp) (primeMaxIdeal_isPrimitive hq)
      (by simp) (by simp)).mp ⟨e⟩
  have hCp : Polynomial.C (p : ℤ) ∈ primeMaxIdeal q := by
    rw [← heq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hdvd_int : (q : ℤ) ∣ (p : ℤ) := by
    simpa using (mem_primeMaxIdeal_iff q (Polynomial.C (p : ℤ))).mp hCp
  have hdvd_nat : q ∣ p := Int.natCast_dvd_natCast.mp hdvd_int
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd_nat).symm

private lemma ufd_ideal_mul_free_equiv {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hfree : Nonempty (I ≃ₗ[R] R)) :
    Nonempty (↥(I * J) ≃ₗ[R] J) := by
  obtain ⟨g, K, hg, hK, hI_eq⟩ := ufd_ideal_factor_primitive I hI
  let eTop : R ≃ₗ[R] (⊤ : Ideal R) := Submodule.topEquiv.symm
  obtain ⟨e⟩ := hfree
  have hK_top : K = ⊤ :=
    (ufd_ideal_equiv_iff hg one_ne_zero hK primitive_top hI_eq (by simp)).mp ⟨e.trans eTop⟩
  have hIJ : I * J = Ideal.span {g} * J := by rw [hI_eq, hK_top, Ideal.mul_top]
  obtain ⟨eMul⟩ := ideal_mul_span_singleton_equiv hg J
  exact ⟨(LinearEquiv.ofEq (I * J) _ hIJ).trans eMul.symm⟩

private lemma prod_equiv_primeMaxIdeal_exists {p : ℕ} (hp : Nat.Prime p) :
    ∀ (k : ℕ) (f : Fin k → Ideal (Polynomial ℤ)), (∀ i, f i ≠ ⊥) →
      Nonempty (↥(∏ i : Fin k, f i) ≃ₗ[Polynomial ℤ] primeMaxIdeal p) →
      ∃ i : Fin k, Nonempty (f i ≃ₗ[Polynomial ℤ] primeMaxIdeal p) := by
  intro k
  induction k with
  | zero =>
    intro f _ he
    exfalso
    obtain ⟨e⟩ := he
    have hprod : (∏ i : Fin 0, f i) = (⊤ : Ideal (Polynomial ℤ)) := by
      simp [Ideal.one_eq_top]
    let e1 : Polynomial ℤ ≃ₗ[Polynomial ℤ] primeMaxIdeal p :=
      Submodule.topEquiv.symm.trans ((LinearEquiv.ofEq _ _ hprod.symm).trans e)
    exact primeMaxIdeal_not_projective hp (Module.Projective.of_equiv' e1)
  | succ k ih =>
    intro f hf he
    have hprod : (∏ i : Fin (k + 1), f i) = f 0 * ∏ i : Fin k, f i.succ := Fin.prod_univ_succ f
    have htail_ne : (∏ i : Fin k, f i.succ) ≠ ⊥ :=
      fin_prod_ideal_ne_bot k (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨e⟩ := he
    have he' : Nonempty (↥(f 0 * ∏ i : Fin k, f i.succ) ≃ₗ[Polynomial ℤ] primeMaxIdeal p) :=
      ⟨(LinearEquiv.ofEq _ _ hprod.symm).trans e⟩
    rcases primeMaxIdeal_atom hp (f 0) (∏ i : Fin k, f i.succ) (hf 0) htail_ne he' with
      hfree0 | hfreetail
    · obtain ⟨emul⟩ := ufd_ideal_mul_free_equiv (hf 0) hfree0
      obtain ⟨e'⟩ := he'
      obtain ⟨i, hi⟩ := ih (fun i => f i.succ) (fun i => hf i.succ) ⟨emul.symm.trans e'⟩
      exact ⟨i.succ, hi⟩
    · obtain ⟨emul⟩ := ufd_ideal_mul_free_equiv htail_ne hfreetail
      obtain ⟨e'⟩ := he'
      have ecomm : ↥(f 0 * ∏ i : Fin k, f i.succ) ≃ₗ[Polynomial ℤ]
          ↥((∏ i : Fin k, f i.succ) * f 0) :=
        LinearEquiv.ofEq _ _ (mul_comm _ _)
      exact ⟨0, ⟨(ecomm.trans emul).symm.trans e'⟩⟩

private lemma part4 :
    (∀ (M : Type) [AddCommGroup M] [Module (Polynomial ℤ) M],
        IsTFRank1 (Polynomial ℤ) M → Module.Projective (Polynomial ℤ) M →
          Nonempty (M ≃ₗ[Polynomial ℤ] Polynomial ℤ)) ∧
      (∀ p : ℕ, Nat.Prime p →
        primeMaxIdeal p ≠ ⊥ ∧
        IsTFRank1 (Polynomial ℤ) (primeMaxIdeal p) ∧
        ¬ Module.Projective (Polynomial ℤ) (primeMaxIdeal p) ∧
        (∀ J₁ J₂ : Ideal (Polynomial ℤ), J₁ ≠ ⊥ → J₂ ≠ ⊥ →
          Nonempty (↥(J₁ * J₂) ≃ₗ[Polynomial ℤ] primeMaxIdeal p) →
          Nonempty (J₁ ≃ₗ[Polynomial ℤ] Polynomial ℤ) ∨
            Nonempty (J₂ ≃ₗ[Polynomial ℤ] Polynomial ℤ))) ∧
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
        IsEmpty (primeMaxIdeal p ≃ₗ[Polynomial ℤ] primeMaxIdeal q)) ∧
      (∀ S : Finset (Ideal (Polynomial ℤ)), (∀ I ∈ S, I ≠ ⊥) →
        ∃ p : ℕ, Nat.Prime p ∧
          ∀ (k : ℕ) (f : Fin k → Ideal (Polynomial ℤ)), (∀ i, f i ∈ S) →
            IsEmpty (↥(∏ i : Fin k, f i) ≃ₗ[Polynomial ℤ] primeMaxIdeal p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ hM hP
    have h3 := part3 (Polynomial ℤ) M hM
    exact h3.2.mp (h3.1.mp hP)
  · intro p hp
    exact ⟨primeMaxIdeal_ne_bot p, ideal_isTFRank1 (primeMaxIdeal p) (primeMaxIdeal_ne_bot p),
      primeMaxIdeal_not_projective hp, primeMaxIdeal_atom hp⟩
  · intro p q hp hq hpq
    exact primeMaxIdeal_noniso hp hq hpq
  · intro S hS
    classical
    let pickPrime : Ideal (Polynomial ℤ) → ℕ := fun I =>
      if h : ∃ p : ℕ, Nat.Prime p ∧ Nonempty (I ≃ₗ[Polynomial ℤ] primeMaxIdeal p) then
        Classical.choose h
      else 0
    let P : Finset ℕ := S.image pickPrime
    obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (P.sup id + 1)
    refine ⟨p, hp, ?_⟩
    intro k f hf
    refine ⟨fun e => ?_⟩
    have hf_ne : ∀ i, f i ≠ ⊥ := fun i => hS (f i) (hf i)
    obtain ⟨i, hi⟩ := prod_equiv_primeMaxIdeal_exists hp k f hf_ne ⟨e⟩
    have hex_p : ∃ q : ℕ, Nat.Prime q ∧ Nonempty (f i ≃ₗ[Polynomial ℤ] primeMaxIdeal q) :=
      ⟨p, hp, hi⟩
    have hpick : pickPrime (f i) = Classical.choose hex_p := dif_pos hex_p
    have hq_spec := Classical.choose_spec hex_p
    obtain ⟨eq_iso⟩ := hq_spec.2
    obtain ⟨ep_iso⟩ := hi
    have hqp : Classical.choose hex_p = p := by
      by_contra hne
      exact (primeMaxIdeal_noniso hq_spec.1 hp hne).false (eq_iso.symm.trans ep_iso)
    have hp_mem : p ∈ P := by
      rw [← hqp, ← hpick]
      exact Finset.mem_image_of_mem pickPrime (hf i)
    have hle_sup : p ≤ P.sup id := Finset.le_sup (f := id) hp_mem
    omega

end OMA.P_mo_336568_c2

theorem OMA.solution : type_of% @OMA.S_mo_336568_c2.main :=
  ⟨OMA.P_mo_336568_c2.part1, OMA.P_mo_336568_c2.part2,
    OMA.P_mo_336568_c2.part3, OMA.P_mo_336568_c2.part4⟩
