import OMAStatements.S_mo_396309_c2

namespace OMA.P_mo_396309_c2

open Polynomial OMA.S_mo_396309_c2

section theta

variable {R : Type} [CommRing R]

/-- The value distribution of a function, as an element of the monoid algebra. -/
noncomputable def th {α : Type} [Fintype α] (f : α → R) : AddMonoidAlgebra ℕ R :=
  ∑ x, AddMonoidAlgebra.single (f x) 1

lemma th_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → R) (g : β → R)
    (h : ∀ x, g (e x) = f x) : th f = th g :=
  Fintype.sum_equiv e _ _ (fun x => by rw [h])

lemma th_mul {α β : Type} [Fintype α] [Fintype β] (f : α → R) (g : β → R) :
    th f * th g = th (fun z : α × β => f z.1 + g z.2) := by
  unfold th
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [AddMonoidAlgebra.single_mul_single]

lemma th_map {α : Type} [Fintype α] (c : R) (f : α → R) :
    AddMonoidAlgebra.mapDomainRingHom ℕ (AddMonoidHom.mulLeft c) (th f) = th (fun x => c * f x) := by
  unfold th
  rw [map_sum]
  simp

lemma th_count {α : Type} [Fintype α] (f : α → R) :
    (th f).coeff 0 = Nat.card {x // f x = 0} := by
  classical
  unfold th
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp [Finsupp.single_apply]

variable [Fintype R]

/-- The distribution of `u x²`. -/
noncomputable def q (u : R) : AddMonoidAlgebra ℕ R := th (fun x : R => u * x ^ 2)

lemma q_sq (u s : R) (hs : IsUnit s) : q (u * s ^ 2) = q u := by
  obtain ⟨s, rfl⟩ := hs
  refine th_equiv (Units.mulLeft s) _ _ (fun x => ?_)
  simp only [Units.mulLeft_apply]
  ring

lemma q_pair {u v w s t : R} (hw : IsUnit w) (h : u * s ^ 2 + v * t ^ 2 = w) :
    q u * q v = q w * q (u * v * w) := by
  obtain ⟨w', hw'⟩ := hw
  have hi : (↑w'⁻¹ : R) * w = 1 := by rw [← hw']; simp
  unfold q
  rw [th_mul, th_mul]
  symm
  refine th_equiv
    { toFun := fun z : R × R => (s * z.1 - v * t * z.2, t * z.1 + u * s * z.2)
      invFun := fun z : R × R => (↑w'⁻¹ * (u * s * z.1 + v * t * z.2), ↑w'⁻¹ * (s * z.2 - t * z.1))
      left_inv := ?_
      right_inv := ?_ } _ _ ?_
  · rintro ⟨x, y⟩
    ext
    · simp only
      linear_combination (↑w'⁻¹ * x) * h + x * hi
    · simp only
      linear_combination (↑w'⁻¹ * y) * h + y * hi
  · rintro ⟨x, y⟩
    ext
    · simp only
      linear_combination (↑w'⁻¹ * x) * h + x * hi
    · simp only
      linear_combination (↑w'⁻¹ * y) * h + y * hi
  · rintro ⟨x, y⟩
    simp only [Equiv.coe_fn_mk]
    subst h
    ring

/-- Two units represent every unit. -/
def Rep (R : Type) [CommRing R] : Prop :=
  ∀ u v w : R, IsUnit u → IsUnit v → IsUnit w → ∃ s t, u * s ^ 2 + v * t ^ 2 = w

lemma q_mul (hR : Rep R) {u v : R} (hu : IsUnit u) (hv : IsUnit v) : q u * q v = q 1 * q (u * v) := by
  obtain ⟨s, t, h⟩ := hR u v 1 hu hv isUnit_one
  simpa using q_pair isUnit_one h

lemma prod_q (hR : Rep R) : ∀ (m : ℕ) (d : Fin (m + 1) → R), (∀ i, IsUnit (d i)) →
    ∃ D, IsUnit D ∧ ∏ i, q (d i) = q 1 ^ m * q D := by
  intro m
  induction m with
  | zero => intro d hd; exact ⟨d 0, hd 0, by simp⟩
  | succ m ih =>
    intro d hd
    obtain ⟨D, hD, h⟩ := ih (fun i => d i.succ) (fun i => hd _)
    refine ⟨d 0 * D, (hd 0).mul hD, ?_⟩
    rw [Fin.prod_univ_succ, h, pow_succ]
    calc _ = q 1 ^ m * (q (d 0) * q D) := by ring
      _ = _ := by rw [q_mul hR (hd 0) hD]; ring

lemma q_two (hR : Rep R) {D : R} (hD : IsUnit D) : q D ^ 2 = q 1 ^ 2 := by
  have := q_sq 1 D hD
  rw [one_mul] at this
  rw [sq, q_mul hR hD hD, ← sq D, this, sq]

lemma exists_scale (hR : Rep R) (k : ℕ) {α : Type} [Fintype α] (f : α → R) (d : Fin (2 * k + 1) → R)
    (hd : ∀ i, IsUnit (d i)) (h : th f = ∏ i, q (d i)) :
    ∃ c : R, IsUnit c ∧ th (fun x => c * f x) = q 1 ^ (2 * k + 1) := by
  obtain ⟨D, hD, h'⟩ := prod_q hR _ d hd
  obtain ⟨D, rfl⟩ := hD
  refine ⟨↑D⁻¹, Units.isUnit _, ?_⟩
  rw [← th_map, h, h', pow_mul, ← q_two hR D.isUnit, ← pow_mul, ← pow_succ, map_pow]
  congr 1
  unfold q
  rw [th_map]
  simp

end theta

section diag

variable {R : Type} [CommRing R] [IsLocalRing R] [Fintype R]

lemma exists_unit_value (h2 : IsUnit (2 : R)) {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Free R V] [Nontrivial V] (B : LinearMap.BilinForm R V) (hs : ∀ x y, B x y = B y x)
    (hb : Function.Bijective B) : ∃ x, IsUnit (B x x) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x y, ¬ IsUnit (B x y) := by
    intro x y hu
    have e : 2 * B x y = B (x + y) (x + y) + (-(B x x) + -(B y y)) := by
      simp only [map_add, LinearMap.add_apply]
      rw [hs y x]; ring
    have n1 : B (x + y) (x + y) + (-(B x x) + -(B y y)) ∈ nonunits R :=
      IsLocalRing.nonunits_add (hcon _) (IsLocalRing.nonunits_add
        (by simpa [nonunits] using hcon x) (by simpa [nonunits] using hcon y))
    exact n1 (e ▸ h2.mul hu)
  let b := Module.Free.chooseBasis R V
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨y, hy⟩ := hb.2 (b.coord i)
  apply h1 y (b i)
  rw [hy]
  simp

lemma diag (h2 : IsUnit (2 : R)) : ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Free R V] [Fintype V] (B : LinearMap.BilinForm R V), Module.finrank R V = m →
    (∀ x y, B x y = B y x) → Function.Bijective B →
    ∃ d : Fin m → R, (∀ i, IsUnit (d i)) ∧ th (fun x => B x x) = ∏ i, q (d i) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ _ _ B hr hs hb
    have : IsEmpty (Module.Free.ChooseBasisIndex R V) := by
      rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex, hr]
    have : Subsingleton V := (Module.Free.chooseBasis R V).repr.toEquiv.subsingleton
    refine ⟨fun _ => 1, fun i => i.elim0, ?_⟩
    unfold th
    rw [Fintype.sum_eq_single (0 : V) (fun x hx => absurd (Subsingleton.elim x 0) hx)]
    simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    intro V _ _ _ _ _ B hr hs hb
    classical
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := R) (by omega)
    obtain ⟨x, u, hu⟩ := exists_unit_value h2 B hs hb
    have hi : (↑u⁻¹ : R) * B x x = 1 := by rw [← hu]; simp
    let W := LinearMap.ker (B x)
    let pr : V →ₗ[R] W := LinearMap.codRestrict W
      (LinearMap.id - (LinearMap.toSpanSingleton R V x).comp ((↑u⁻¹ : R) • B x)) (by
        intro v
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
        linear_combination (- B x v) * hi)
    have hpr : ∀ v, (pr v : V) = v - ((↑u⁻¹ : R) * B x v) • x := fun v => rfl
    have hW : ∀ w : W, B x w = 0 := fun w => w.2
    have hprW : ∀ w : W, pr w = w := by
      intro w; ext; rw [hpr, hW]; simp
    have : Module.Projective R W := Module.Projective.of_split W.subtype pr (by
      ext w; simp [hprW])
    have : Module.Finite R W := Module.Finite.of_surjective pr (fun w => ⟨w, hprW w⟩)
    have : Module.Free R W := Module.free_of_flat_of_isLocalRing
    let e : V ≃ₗ[R] R × W := LinearEquiv.ofLinearMap
      (((↑u⁻¹ : R) • B x).prod pr)
      ((LinearMap.toSpanSingleton R V x).coprod W.subtype)
      (by
        apply LinearMap.ext
        rintro ⟨a, w⟩
        have h1 : (↑u⁻¹ : R) * B x (a • x + w) = a := by
          rw [map_add, hW, map_smul, smul_eq_mul]; linear_combination a * hi
        refine Prod.ext ?_ (Subtype.ext ?_)
        · exact h1
        · change ((pr (a • x + (w : V)) : W) : V) = w
          rw [hpr, h1]
          abel)
      (by
        apply LinearMap.ext
        intro v
        simp [hpr])
    have hrk : Module.finrank R W = m := by
      have := e.finrank_eq
      rw [Module.finrank_prod, Module.finrank_self] at this
      omega
    let B' : LinearMap.BilinForm R W := (B.compl₁₂ W.subtype W.subtype)
    have hB' : ∀ v w : W, B' v w = B v w := fun v w => rfl
    have hbW : Function.Bijective B' := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro w hw
        have : B w = 0 := by
          ext v
          have h1 : B' w (pr v) = 0 := by rw [hw]; rfl
          rw [hB', hpr, map_sub, map_smul, hs w x, hW] at h1
          simpa using h1
        ext
        exact (injective_iff_map_eq_zero B).mp hb.1 _ this
      · intro f
        obtain ⟨y, hy⟩ := hb.2 (f.comp pr)
        refine ⟨pr y, ?_⟩
        ext w
        rw [hB', hpr, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hW, hy]
        simp [hprW]
    obtain ⟨d, hd, h⟩ := ih W B' hrk (fun v w => hs _ _) hbW
    refine ⟨Fin.cons (B x x) d, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using ⟨u, hu⟩
      · simpa using hd
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h, q, th_mul]
      symm
      refine th_equiv e.symm.toEquiv _ _ ?_
      rintro ⟨a, w⟩
      have : e.symm.toEquiv (a, w) = a • x + w := by
        simp [e]
      rw [this]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB']
      rw [hs w x, hW]
      ring

end diag

section zmod

variable {p n : ℕ}

lemma unit_iff (hp : p.Prime) (hn : 1 ≤ n) (x : ZMod (p ^ n)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x ≠ 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ZMod (p ^ n)) = x := ⟨x.val, by simp⟩
  rw [ZMod.isUnit_iff_coprime, map_natCast, Ne, ZMod.natCast_eq_zero_iff,
    Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma nil_of (hp : p.Prime) (hn : 1 ≤ n) (x : ZMod (p ^ n))
    (h : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x = 0) : IsNilpotent x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ZMod (p ^ n)) = x := ⟨x.val, by simp⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  refine ⟨n, ?_⟩
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h n

lemma isLocal (hp : p.Prime) (hn : 1 ≤ n) : IsLocalRing (ZMod (p ^ n)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  simp only [mem_nonunits_iff, unit_iff hp hn, not_not] at *
  rw [map_add, ha, hb, add_zero]

lemma two_unit (hp : p.Prime) (h2 : 2 < p) (n : ℕ) : IsUnit (2 : ZMod (p ^ n)) := by
  have := (ZMod.isUnit_iff_coprime 2 (p ^ n)).mpr
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)))
  simpa using this

/-- Lifting: if `u s² ≡ a` modulo `p` with `u s` a unit, then `u s'² = a` is solvable. -/
lemma lift (hp : p.Prime) (h2 : 2 < p) (hn : 1 ≤ n) (u s a : ZMod (p ^ n)) (hu : IsUnit u) (hs : IsUnit s)
    (h : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) (u * s ^ 2 - a) = 0) :
    ∃ s', u * s' ^ 2 = a := by
  obtain ⟨r, ⟨_, hr⟩, _⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero
    (P := (C u * X ^ 2 - C a : (ZMod (p ^ n))[X])) (x := s)
    (by simpa using nil_of hp hn _ h)
    (by
      have : IsUnit (u * (2 * s)) := hu.mul ((two_unit hp h2 n).mul hs)
      simpa [derivative_X_pow, one_add_one_eq_two] using this)
  exact ⟨r, by simpa [sub_eq_zero] using hr⟩

lemma rep (hp : p.Prime) (h2 : 2 < p) (hn : 1 ≤ n) : Rep (ZMod (p ^ n)) := by
  intro u v w hu hv hw
  have : Fact p.Prime := ⟨hp⟩
  set π := ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) with hπ
  have hu' := (unit_iff hp hn u).mp hu
  have hv' := (unit_iff hp hn v).mp hv
  have hw' := (unit_iff hp hn w).mp hw
  rw [← hπ] at hu' hv' hw'
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p)
    (f := C (π u) * X ^ 2 + C 0 * X + C (- π w)) (g := C (π v) * X ^ 2 + C 0 * X + C 0)
    (degree_quadratic hu') (degree_quadratic hv')
    (by rw [ZMod.card]; rcases hp.eq_two_or_odd with h | h <;> omega)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_mul, add_zero] at hab
  obtain ⟨s, rfl⟩ := ZMod.castHom_surjective (dvd_pow_self p (by omega : n ≠ 0)) a
  obtain ⟨t, rfl⟩ := ZMod.castHom_surjective (dvd_pow_self p (by omega : n ≠ 0)) b
  rw [← hπ] at hab
  by_cases hs : π s = 0
  · have ht : π t ≠ 0 := by
      intro ht
      rw [hs, ht] at hab
      apply hw'
      linear_combination - hab
    obtain ⟨t', h'⟩ := lift hp h2 hn v t (w - u * s ^ 2) hv ((unit_iff hp hn t).mpr ht) (by
      rw [← hπ]; simp only [map_sub, map_mul, map_pow]; linear_combination hab)
    exact ⟨s, t', by rw [h']; ring⟩
  · obtain ⟨s', h'⟩ := lift hp h2 hn u s (w - v * t ^ 2) hu ((unit_iff hp hn s).mpr hs) (by
      rw [← hπ]; simp only [map_sub, map_mul, map_pow]; linear_combination hab)
    exact ⟨s', t, by rw [h']; ring⟩

lemma symm_case (hp : p.Prime) (h2 : 2 < p) (hn : 1 ≤ n) (k : ℕ)
    (B₁ B₂ : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)))
    (h₁ : ∀ x y, B₁ x y = B₁ y x) (h₂ : ∀ x y, B₂ x y = B₂ y x)
    (b₁ : Function.Bijective B₁) (b₂ : Function.Bijective B₂) : zeroCount B₁ = zeroCount B₂ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := isLocal hp hn
  have key : ∀ B : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)),
      (∀ x y, B x y = B y x) → Function.Bijective B →
      zeroCount B = (q (1 : ZMod (p ^ n)) ^ (2 * k + 1)).coeff 0 := by
    intro B hs hb
    obtain ⟨d, hd, h⟩ := diag (two_unit hp h2 n) (2 * k + 1) _ B (by simp) hs hb
    obtain ⟨c, hc, h'⟩ := exists_scale (rep hp h2 hn) k _ d hd h
    rw [← h', th_count, zeroCount]
    simp only [hc.mul_right_eq_zero]
  rw [key B₁ h₁ b₁, key B₂ h₂ b₂]

end zmod

section negative

variable {R : Type} [CommRing R] [Finite R] [Nontrivial R]

open Matrix in
lemma negative (h2 : IsUnit (2 : R)) (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∀ B₁ B₂ : LinearMap.BilinForm R (Fin (2 * k + 1) → R),
      Function.Bijective B₁ → Function.Bijective B₂ → zeroCount B₁ = zeroCount B₂ := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let e : Fin 3 ⊕ Fin m ⊕ Fin m ≃ Fin (2 * (m + 1) + 1) := Fintype.equivFinOfCardEq (by simp; ring)
  have key : ∀ A : Matrix (Fin 3) (Fin 3) R, IsUnit A.det →
      ∃ B : LinearMap.BilinForm R (Fin (2 * (m + 1) + 1) → R), Function.Bijective B ∧
        zeroCount B = Nat.card {x : Fin 3 → R // x ⬝ᵥ A *ᵥ x = 0} * Nat.card (Fin m ⊕ Fin m → R) := by
    intro A hA
    have hN (y : Fin 3 ⊕ Fin m ⊕ Fin m → R) : y ⬝ᵥ fromBlocks A 0 0 (J (Fin m) R) *ᵥ y =
        (y ∘ Sum.inl) ⬝ᵥ A *ᵥ (y ∘ Sum.inl) := by
      simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, mul_comm]
    let M := (Matrix.fromBlocks A 0 0 (Matrix.J (Fin m) R)).submatrix e.symm e.symm
    have hM : IsUnit M := by
      rw [Matrix.isUnit_submatrix_equiv, Matrix.isUnit_fromBlocks_zero₁₂]
      simp only [Matrix.isUnit_iff_isUnit_det]
      exact ⟨hA, Matrix.isUnit_det_J _ _⟩
    refine ⟨(dotProductEquiv R _).toLinearMap ∘ₗ M.vecMulLinear,
      (dotProductEquiv R _).bijective.comp ⟨Matrix.vecMul_injective_of_isUnit hM,
        Matrix.vecMul_surjective_iff_isUnit.mpr hM⟩, ?_⟩
    rw [← Nat.card_prod]
    refine Nat.card_congr (((e.symm.arrowCongr (Equiv.refl R)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).subtypeEquiv
      (fun x => ?_) |>.trans Equiv.prodSubtypeFstEquivSubtypeProd)
    simp [M, ← dotProduct_mulVec, submatrix_mulVec_equiv, dotProduct_comp_equiv_symm, hN]
    rfl
  obtain ⟨B₁, b₁, h₁⟩ := key !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by simp [Matrix.det_fin_three])
  obtain ⟨B₂, b₂, h₂⟩ := key !![0, 1, 1; 1, 0, 1; -1, -1, 0] (by simp [Matrix.det_fin_three, ← two_mul, h2])
  have := h B₁ B₂ b₁ b₂
  rw [h₁, h₂] at this
  have := Nat.eq_of_mul_eq_mul_right Nat.card_pos this
  simp [mulVec, dotProduct, Fin.sum_univ_three] at this
  refine this.not_lt ?_
  classical
  have := Fintype.ofFinite R
  let t (x : Fin 3 → R) := Function.invFun (fun y => x 0 * y + y * x 0 + x 2 * x 2) 0
  let f (x : Fin 3 → R) := Function.update x 1 (x 1 - t x)
  have hf : Function.Injective f := Function.LeftInverse.injective (g := fun y => Function.update y 1 (y 1 + t y))
    fun x => by ext i; fin_cases i <;> simp [f, t, Function.update]
  simp only [Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem
    (Subtype.map f fun x hx => by
      have := Function.invFun_eq (f := fun y => x 0 * y + y * x 0 + x 2 * x 2) (b := 0) ⟨_, hx⟩
      simp [f, t]
      linear_combination hx - this)
    (Subtype.map_injective _ hf) (b := ⟨![0, 0, 1], by simp⟩) ?_
  rintro ⟨⟨x, hx⟩, h⟩
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h2 := congrFun (congrArg Subtype.val h) 2
  simp [f, Function.update] at h0 h2
  simp [h0, h2] at hx

end negative

end OMA.P_mo_396309_c2

open OMA.P_mo_396309_c2 OMA.S_mo_396309_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_396309_c2.main := by
  intro p hp h2 n hn k
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := isLocal hp hn
  refine ⟨fun hk => negative (two_unit hp h2 n) k hk, fun B₁ B₂ h₁ h₂ b₁ b₂ => symm_case hp h2 hn k B₁ B₂ h₁.eq h₂.eq b₁ b₂, ?_⟩
  intro B₁ B₂ b₁ b₂
  have e : ∀ B : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)),
      zeroCount B = zeroCount (B + LinearMap.flip B) := by
    intro B
    unfold zeroCount
    simp only [LinearMap.add_apply, LinearMap.flip_apply, ← two_mul,
      (two_unit hp h2 n).mul_right_eq_zero]
  rw [e B₁, e B₂]
  exact symm_case hp h2 hn k _ _ (fun x y => by simp [add_comm]) (fun x y => by simp [add_comm]) b₁ b₂
