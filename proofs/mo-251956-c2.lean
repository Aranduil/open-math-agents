import OMAStatements.S_mo_251956_c2

namespace OMA.S_mo_251956_c2

noncomputable section

open Finset
open scoped Pointwise

variable {G : Type} [Group G]

section Actions

variable {M : Type} [AddCommGroup M]

private def FreeAway (a : G →* Module.End ℤ M) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ x : M, a g x = x → x = 0

private lemma act_mul (a : G →* Module.End ℤ M) (g h : G) (x : M) :
    a (g * h) x = a g (a h x) := by
  rw [map_mul, Module.End.mul_apply]

private lemma act_one (a : G →* Module.End ℤ M) (x : M) :
    a 1 x = x := by
  rw [map_one, Module.End.one_apply]

private def subAct (a : G →* Module.End ℤ M) (S : Submodule ℤ M)
    (hs : ∀ g : G, ∀ x ∈ S, a g x ∈ S) : G →* Module.End ℤ S where
  toFun g := (a g).restrict (hs g)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (act_one a x.val)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (act_mul a g h x.val)

private lemma subAct_free (a : G →* Module.End ℤ M) (ha : FreeAway a)
    (S : Submodule ℤ M) (hs : ∀ g : G, ∀ x ∈ S, a g x ∈ S) :
    FreeAway (subAct a S hs) := by
  intro g hg x hx
  exact Subtype.ext (ha g hg x.val (congrArg Subtype.val hx))

private def asAut (a : G →* Module.End ℤ M) : G →* MulAut (Multiplicative M) where
  toFun g := AddEquiv.toMultiplicative
    { toFun := a g
      invFun := a g⁻¹
      left_inv := fun x => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun x => by rw [← act_mul, mul_inv_cancel, act_one]
      map_add' := map_add (a g) }
  map_one' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd (act_one a x.toAdd)
  map_mul' g h := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd (act_mul a g h x.toAdd)

private lemma finite_action [Finite M] [Nontrivial M] (a : G →* Module.End ℤ M)
    (ha : FreeAway a) : IsFrobeniusComplement G := by
  refine ⟨Multiplicative M, inferInstance, inferInstance, inferInstance, asAut a, ?_⟩
  intro g hg x hx
  exact congrArg Multiplicative.ofAdd (ha g hg x.toAdd (congrArg Multiplicative.toAdd hx))

variable [Fintype G]

private def cyc (a : G →* Module.End ℤ M) (g : G) : Module.End ℤ M :=
  ∑ i ∈ range (Fintype.card G), a (g ^ i)

private lemma cyc_fixed (a : G →* Module.End ℤ M) (g : G) (x : M) :
    a g (cyc a g x) = cyc a g x := by
  let f := fun i : ℕ => a (g ^ i) x
  have h := (sum_range_succ' f (Fintype.card G)).symm.trans
    (sum_range_succ f (Fintype.card G))
  have he : f (Fintype.card G) = f 0 := by
    dsimp only [f]
    rw [pow_card_eq_one, pow_zero]
  rw [he] at h
  unfold cyc
  rw [LinearMap.sum_apply, map_sum]
  simp only [f, pow_succ', act_mul] at h
  exact add_right_cancel h

private lemma cyc_zero (a : G →* Module.End ℤ M) (ha : FreeAway a)
    (g : G) (hg : g ≠ 1) : cyc a g = 0 :=
  LinearMap.ext fun x => ha g hg _ (cyc_fixed a g x)

private lemma cyc_of_fixed (a : G →* Module.End ℤ M) (g : G) (x : M)
    (hx : a g x = x) : cyc a g x = Fintype.card G • x := by
  have hi (i : ℕ) : a (g ^ i) x = x := by
    induction i with
    | zero => rw [pow_zero, act_one]
    | succ i ih => rw [pow_succ, act_mul, hx, ih]
  unfold cyc
  simp only [LinearMap.sum_apply, hi, sum_const, card_range]

end Actions

section Matrices

variable [Fintype G] {R : Type} [Field R] {n : ℕ}

private def matrixAct (b : G →* Matrix (Fin n) (Fin n) R) :
    G →* Module.End ℤ (Fin n → R) where
  toFun g := (b g).mulVecLin.restrictScalars ℤ
  map_one' := by
    apply LinearMap.ext
    intro x
    change (b 1).mulVec x = x
    rw [map_one, Matrix.one_mulVec]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (b (g * h)).mulVec x = (b g).mulVec ((b h).mulVec x)
    rw [map_mul, Matrix.mulVec_mulVec]

private lemma matrix_free (hd : (Fintype.card G : R) ≠ 0)
    (b : G →* Matrix (Fin n) (Fin n) R)
    (hb : ∀ g : G, g ≠ 1 → ∑ i ∈ range (Fintype.card G), b (g ^ i) = 0) :
    FreeAway (matrixAct b) := by
  intro g hg x hx
  have h := cyc_of_fixed (matrixAct b) g x hx
  unfold cyc at h
  rw [LinearMap.sum_apply] at h
  change (∑ i ∈ range (Fintype.card G), (b (g ^ i)).mulVec x) = _ at h
  rw [← Matrix.sum_mulVec, hb g hg, Matrix.zero_mulVec] at h
  apply (smul_eq_zero_iff_right hd).mp
  rw [Nat.cast_smul_eq_nsmul, ← h]

-- Transport the zero sums through the matrix algebra and a change of coefficients.
set_option maxHeartbeats 400000 in
private lemma change_field (R : Type) [Field R] (hd : (Fintype.card G : R) ≠ 0)
    {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M]
    [Nontrivial M] (a : G →* Module.End ℤ M) (ha : FreeAway a) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : G →* Matrix (Fin n) (Fin n) R, FreeAway (matrixAct b) := by
  let n := Module.finrank ℤ M
  let t := LinearMap.toMatrixAlgEquiv (Module.finBasis ℤ M)
  let u : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) R :=
    (Int.castRingHom R).mapMatrix
  let b : G →* Matrix (Fin n) (Fin n) R :=
    { toFun := fun g => u (t (a g))
      map_one' := by simp only [map_one]
      map_mul' := fun g h => by simp only [map_mul] }
  refine ⟨n, Module.finrank_pos, b, matrix_free hd b ?_⟩
  intro g hg
  change (∑ i ∈ range (Fintype.card G), u (t (a (g ^ i)))) = 0
  rw [← map_sum u, ← map_sum t, show (∑ i ∈ range (Fintype.card G), a (g ^ i)) = 0 from
    cyc_zero a ha g hg, map_zero, map_zero]

private lemma lattice_to_complex {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    [Module.IsTorsionFree ℤ M] [Nontrivial M] (a : G →* Module.End ℤ M)
    (ha : FreeAway a) : HasFreeComplexRepresentation G := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨n, hn, b, hb⟩ := change_field ℂ hd a ha
  exact ⟨n, hn, b.toHomUnits, fun g hg x hx => hb g hg x hx⟩

private lemma lattice_to_finite {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    [Module.IsTorsionFree ℤ M] [Nontrivial M] (a : G →* Module.End ℤ M)
    (ha : FreeAway a) : IsFrobeniusComplement G := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (Fintype.card G + 1)
  letI : Fact p.Prime := ⟨hprime⟩
  letI : NeZero p := ⟨hprime.ne_zero⟩
  have hd : (Fintype.card G : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt Fintype.card_pos hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨n, hn, b, hb⟩ := change_field (ZMod p) hd a ha
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact finite_action (matrixAct b) hb

private lemma orbit_lattice {M : Type} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    [Nontrivial M] (a : G →* Module.End ℤ M) (ha : FreeAway a) :
    IsFrobeniusComplement G := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  let s := Set.range (fun g : G => a g v)
  let L := Submodule.span ℤ s
  have hvL : v ∈ L := Submodule.subset_span (show v ∈ s from ⟨1, act_one a v⟩)
  have hs (g : G) : ∀ x ∈ L, a g x ∈ L := by
    change L ≤ L.comap (a g)
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change a g (a h v) ∈ Submodule.span ℤ s
    exact Submodule.subset_span (show a g (a h v) ∈ s from ⟨g * h, act_mul a g h v⟩)
  letI : Module.Finite ℤ L :=
    Module.Finite.span_of_finite ℤ (Set.finite_range fun g : G => a g v)
  letI : Nontrivial L := ⟨⟨⟨v, hvL⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩
  exact lattice_to_finite (subAct a L hs) (subAct_free a ha L hs)

private lemma forward (h : HasFreeComplexRepresentation G) : IsFrobeniusComplement G := by
  obtain ⟨n, hn, b, hb⟩ := h
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : G →* Matrix (Fin n) (Fin n) ℂ := (Units.coeHom _).comp b
  exact orbit_lattice (matrixAct c) (fun g hg x hx => hb g hg x hx)

end Matrices

section Saturation

variable {L W : Type} [AddCommGroup L] [AddCommGroup W]

-- The submodules of vectors sent into S by multiplication by r^k increase with k.
private lemma stabilize_division [IsNoetherian ℤ W] (S : Submodule ℤ W) (r : ℤ) :
    ∃ k : ℕ, ∀ y : W, r ^ (k + 1) • y ∈ S → r ^ k • y ∈ S := by
  let D : ℕ → Submodule ℤ W :=
    fun k => S.comap ((r ^ k) • (LinearMap.id : Module.End ℤ W))
  have hD : Monotone D := by
    apply monotone_nat_of_le_succ
    intro k y hy
    change r ^ k • y ∈ S at hy
    change r ^ (k + 1) • y ∈ S
    rw [pow_succ', mul_smul]
    exact S.smul_mem r hy
  let d : ℕ →o Submodule ℤ W := ⟨D, hD⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ W) d
  refine ⟨k, ?_⟩
  change ∀ y ∈ d (k + 1), y ∈ d k
  rw [hk (k + 1) (by omega)]
  exact fun _ h => h

private lemma nonzero_kernel [IsNoetherian ℤ W] (A : L →ₗ[ℤ] W) (r : ℤ)
    (h : ∀ k : ℕ, ∃ x : L, (∀ z : L, x ≠ r • z) ∧ ∃ y : W, A x = r ^ k • y) :
    Nontrivial (LinearMap.ker A) := by
  obtain ⟨k, hk⟩ := stabilize_division (LinearMap.range A) r
  obtain ⟨x, hx, y, hy⟩ := h (k + 1)
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (hk y (LinearMap.mem_range.mpr ⟨x, hy⟩))
  have hm : x - r • z ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hy, hz, pow_succ', mul_smul, sub_self]
  exact ⟨⟨⟨_, hm⟩, 0, fun he => hx z (sub_eq_zero.mp (congrArg Subtype.val he))⟩⟩

variable [Fintype G]

-- All translates are included so the kernel is invariant.
private def tests (a : G →* Module.End ℤ L) :
    L →ₗ[ℤ] ({g : G // g ≠ 1} × G → L) :=
  LinearMap.pi (R := ℤ) (φ := fun _ : {g : G // g ≠ 1} × G => L)
    fun i => (cyc a i.1.val).comp (a i.2)

private lemma tests_eq (a : G →* Module.End ℤ L) (x : L)
    (i : {g : G // g ≠ 1} × G) :
    tests a x i = cyc a i.1.val (a i.2 x) := rfl

private lemma tests_stable (a : G →* Module.End ℤ L) (g : G)
    (x : L) (hx : x ∈ LinearMap.ker (tests a)) :
    a g x ∈ LinearMap.ker (tests a) := by
  rw [LinearMap.mem_ker] at hx ⊢
  funext i
  rw [tests_eq, ← act_mul]
  exact congrFun hx (i.1, i.2 * g)

private lemma tests_free [Module.IsTorsionFree ℤ L] (a : G →* Module.End ℤ L) :
    FreeAway (subAct a (LinearMap.ker (tests a)) (tests_stable a)) := by
  intro g hg x hx
  have h0 : cyc a g (a 1 x.val) = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) (⟨g, hg⟩, 1)
  have h1 : a g x.val = x.val := congrArg Subtype.val hx
  rw [act_one, cyc_of_fixed a g x.val h1, ← Nat.cast_smul_eq_nsmul ℤ] at h0
  have hd : (Fintype.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Subtype.ext ((smul_eq_zero_iff_right hd).mp h0)

private lemma tests_commute (a : G →* Module.End ℤ L) (T : Module.End ℤ L)
    (ht : ∀ g : G, ∀ x : L, T (a g x) = a g (T x))
    (x : L) (i : {g : G // g ≠ 1} × G) :
    tests a (T x) i = T (tests a x i) := by
  rw [tests_eq, tests_eq, ← ht]
  unfold cyc
  simp only [LinearMap.sum_apply, map_sum, ht]

-- At every step a test value divided by the current power is still fixed by g.
private lemma improve_tests [Module.IsTorsionFree ℤ L] (a : G →* Module.End ℤ L)
    (r : ℤ) (hr : r ≠ 0) (T : Module.End ℤ L)
    (ht : ∀ g : G, ∀ x : L, T (a g x) = a g (T x))
    (hf : ∀ g : G, g ≠ 1 → ∀ x : L, a g x = x → ∃ y : L, T x = r • y)
    (k : ℕ) (x : L) (y : {g : G // g ≠ 1} × G → L)
    (hy : tests a x = r ^ k • y) :
    ∃ z : {g : G // g ≠ 1} × G → L, tests a (T x) = r ^ (k + 1) • z := by
  have step (i : {g : G // g ≠ 1} × G) : ∃ z : L, T (y i) = r • z := by
    apply hf i.1.val i.1.property
    apply (smul_right_inj (pow_ne_zero k hr)).mp
    have he : tests a x i = r ^ k • y i := congrFun hy i
    rw [← map_smul, ← he, tests_eq]
    exact cyc_fixed _ _ _
  choose z hz using step
  refine ⟨z, ?_⟩
  funext i
  change tests a (T x) i = r ^ (k + 1) • z i
  have he : tests a x i = r ^ k • y i := congrFun hy i
  rw [tests_commute a T ht, he, map_smul, hz, pow_succ, mul_smul]

set_option maxHeartbeats 400000 in
private lemma lift_criterion [Module.Finite ℤ L] [Module.IsTorsionFree ℤ L]
    (a : G →* Module.End ℤ L) (r : ℤ) (hr : r ≠ 0) (T : Module.End ℤ L)
    (ht : ∀ g : G, ∀ x : L, T (a g x) = a g (T x))
    (hf : ∀ g : G, g ≠ 1 → ∀ x : L, a g x = x → ∃ y : L, T x = r • y)
    (P : L → Prop) (hP : ∃ x, P x) (hT : ∀ x, P x → P (T x))
    (hp : ∀ x, P x → ∀ z : L, x ≠ r • z) : HasFreeComplexRepresentation G := by
  have aux (k : ℕ) :
      ∃ x, P x ∧ ∃ y : {g : G // g ≠ 1} × G → L, tests a x = r ^ k • y := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := hP
      exact ⟨x, hx, tests a x, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨x, hx, y, hy⟩ := ih
      exact ⟨T x, hT x hx, improve_tests a r hr T ht hf k x y hy⟩
  letI : Nontrivial (LinearMap.ker (tests a)) := by
    apply nonzero_kernel (tests a) r
    intro k
    obtain ⟨x, hx, hy⟩ := aux k
    exact ⟨x, hp x hx, hy⟩
  exact lattice_to_complex _ (tests_free a)

end Saturation

section Regular

variable (G) (D : Type) [AddCommGroup D]

private def shift : G →* Module.End ℤ (G → D) where
  toFun g := LinearMap.pi (R := ℤ) (φ := fun _ : G => D)
    fun h => LinearMap.proj (R := ℤ) (φ := fun _ : G => D) (g⁻¹ * h)
  map_one' := by
    apply LinearMap.ext
    intro x
    funext h
    change x ((1 : G)⁻¹ * h) = x h
    rw [inv_one, one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext j
    change x ((g * h)⁻¹ * j) = x (h⁻¹ * (g⁻¹ * j))
    rw [mul_inv_rev, mul_assoc]

variable {G D} {V : Type} [AddCommGroup V]

private def induce (F : (G → D) →ₗ[ℤ] D) : Module.End ℤ (G → D) :=
  LinearMap.pi (R := ℤ) (φ := fun _ : G => D) fun g => F.comp (shift G D g⁻¹)

private lemma induce_apply (F : (G → D) →ₗ[ℤ] D) (x : G → D) (g : G) :
    induce F x g = F (shift G D g⁻¹ x) := rfl

private lemma induce_commute (F : (G → D) →ₗ[ℤ] D) (g : G) (x : G → D) :
    induce F (shift G D g x) = shift G D g (induce F x) := by
  funext h
  change F (shift G D h⁻¹ (shift G D g x)) = F (shift G D (g⁻¹ * h)⁻¹ x)
  rw [← act_mul, mul_inv_rev, inv_inv]

variable [Fintype G]

private def assemble (b : G →* Module.End ℤ V) (q : D →ₗ[ℤ] V) :
    (G → D) →ₗ[ℤ] V :=
  ∑ g : G, (b g).comp (q.comp (LinearMap.proj (R := ℤ) (φ := fun _ : G => D) g))

private lemma assemble_apply (b : G →* Module.End ℤ V) (q : D →ₗ[ℤ] V) (x : G → D) :
    assemble b q x = ∑ g : G, b g (q (x g)) := by
  simp only [assemble, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private lemma assemble_surj (b : G →* Module.End ℤ V) (q : D →ₗ[ℤ] V)
    (hq : Function.Surjective q) : Function.Surjective (assemble b q) := by
  classical
  intro v
  obtain ⟨w, rfl⟩ := hq v
  refine ⟨fun g => if g = 1 then w else 0, ?_⟩
  rw [assemble_apply, sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [if_pos rfl, act_one]
  · intro g _ hg
    rw [if_neg hg, map_zero, map_zero]

private lemma assemble_shift (b : G →* Module.End ℤ V) (q : D →ₗ[ℤ] V)
    (g : G) (x : G → D) :
    assemble b q (shift G D g x) = b g (assemble b q x) := by
  rw [assemble_apply, assemble_apply, map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  change b g (b h (q (x h))) = b (g * h) (q (x (g⁻¹ * (g * h))))
  rw [inv_mul_cancel_left, act_mul]

private lemma assemble_induce (b : G →* Module.End ℤ V) (q : D →ₗ[ℤ] V)
    (F : (G → D) →ₗ[ℤ] D) (hF : q.comp F = assemble b q) (x : G → D) :
    assemble b q (induce F x) = Fintype.card G • assemble b q x := by
  have hf (y : G → D) : q (F y) = assemble b q y := LinearMap.congr_fun hF y
  calc
    _ = ∑ _g : G, assemble b q x := by
      rw [assemble_apply]
      apply sum_congr rfl
      intro g _
      rw [induce_apply, hf, assemble_shift, ← act_mul, mul_inv_cancel, act_one]
    _ = _ := by rw [sum_const, card_univ]

private lemma induce_divisible (b : G →* Module.End ℤ V) (hb : FreeAway b)
    (q : D →ₗ[ℤ] V) (r : ℤ) (hq : ∀ w, q w = 0 → ∃ z : D, w = r • z)
    (F : (G → D) →ₗ[ℤ] D) (hF : q.comp F = assemble b q)
    (g : G) (hg : g ≠ 1) (x : G → D) (hx : shift G D g x = x) :
    ∃ y : G → D, induce F x = r • y := by
  have h0 : assemble b q x = 0 := by
    apply hb g hg
    rw [← assemble_shift, hx]
  have aux (h : G) : ∃ z : D, induce F x h = r • z := by
    apply hq
    change (q.comp F) (shift G D h⁻¹ x) = 0
    rw [hF, assemble_shift, h0, map_zero]
  choose y hy using aux
  exact ⟨y, funext hy⟩

-- Lifting the assembly map and taking all its translates produces an equivariant
-- endomorphism. Its effect after assembly is multiplication by the group order.
set_option maxHeartbeats 400000 in
private lemma lift_action [Module.Finite ℤ D] [Module.IsTorsionFree ℤ D]
    [Nontrivial V] (b : G →* Module.End ℤ V) (hb : FreeAway b)
    (q : D →ₗ[ℤ] V) (hs : Function.Surjective q)
    (r : ℤ) (hr : r ≠ 0) (hq : ∀ w, q w = 0 → ∃ z : D, w = r • z)
    (h0 : ∀ v : V, r • v = 0) (hd : ∀ v : V, v ≠ 0 → Fintype.card G • v ≠ 0) :
    HasFreeComplexRepresentation G := by
  obtain ⟨F, hF⟩ := Module.projective_lifting_property q (assemble b q) hs
  refine lift_criterion (shift G D) r hr (induce F) (induce_commute F)
    (induce_divisible b hb q r hq F hF) (fun x => assemble b q x ≠ 0) ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨x, hx⟩ := assemble_surj b q hs v
    exact ⟨x, fun he => hv (hx.symm.trans he)⟩
  · intro x hx
    rw [assemble_induce b q F hF]
    exact hd _ hx
  · intro x hx z he
    apply hx
    rw [he, map_smul, h0]

end Regular

section Reduction

variable {p n : ℕ}

private def reduceVec (p n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) :=
  LinearMap.pi (R := ℤ) (φ := fun _ : Fin n => ZMod p) fun i =>
    (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap.comp
      (LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => ℤ) i)

private lemma reduceVec_surj (p n : ℕ) : Function.Surjective (reduceVec p n) := by
  intro x
  refine ⟨fun i => (ZMod.cast (x i) : ℤ), ?_⟩
  funext i
  exact ZMod.intCast_zmod_cast (x i)

private lemma reduceVec_ker (x : Fin n → ℤ) (hx : reduceVec p n x = 0) :
    ∃ y : Fin n → ℤ, x = (p : ℤ) • y := by
  have h (i : Fin n) : ∃ z : ℤ, x i = (p : ℤ) * z := by
    have hi : (x i : ZMod p) = 0 := congrFun hx i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) p).mp hi
  choose y hy using h
  refine ⟨y, ?_⟩
  funext i
  change x i = (p : ℤ) • y i
  rw [smul_eq_mul, hy]

variable [Fintype G] {V : Type} [AddCommGroup V] [Nontrivial V]

set_option maxHeartbeats 400000 in
private lemma lift_coordinates [hp : Fact p.Prime] [Module (ZMod p) V]
    (hd : ¬p ∣ Fintype.card G) (e : V ≃ₗ[ZMod p] (Fin n → ZMod p))
    (b : G →* Module.End ℤ V) (hb : FreeAway b) :
    HasFreeComplexRepresentation G := by
  let q := (e.symm.toLinearMap.restrictScalars ℤ).comp (reduceVec p n)
  have hs : Function.Surjective q := by
    intro v
    obtain ⟨x, hx⟩ := reduceVec_surj p n (e v)
    refine ⟨x, ?_⟩
    change e.symm (reduceVec p n x) = v
    rw [hx, e.symm_apply_apply]
  have hr : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine lift_action b hb q hs p hr ?_ ?_ ?_
  · intro x hx
    apply reduceVec_ker
    apply e.symm.injective
    rw [map_zero]
    exact hx
  · intro v
    rw [Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  · intro v hv
    have hd' : (Fintype.card G : ZMod p) ≠ 0 :=
      fun he => hd ((ZMod.natCast_eq_zero_iff _ _).mp he)
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hd' hv

-- Coordinates over a prime field; the module structure is passed explicitly.
private lemma zmod_coordinates {q : ℕ} [Fact q.Prime] {W : Type} [AddCommGroup W]
    [Module (ZMod q) W] [Module.Finite (ZMod q) W] :
    ∃ m : ℕ, Nonempty (W ≃ₗ[ZMod q] (Fin m → ZMod q)) :=
  ⟨_, ⟨(Module.finBasis (ZMod q) W).equivFun⟩⟩

private lemma lift_elementary [Finite V] [Fact p.Prime] (hd : ¬p ∣ Fintype.card G)
    (hv : ∀ v : V, p • v = 0) (b : G →* Module.End ℤ V) (hb : FreeAway b) :
    HasFreeComplexRepresentation G := by
  letI inst : Module (ZMod p) V := AddCommGroup.zmodModule hv
  haveI hf : Module.Finite (ZMod p) V := Module.Finite.of_finite
  obtain ⟨m, ⟨e⟩⟩ := @zmod_coordinates p _ V _ inst hf
  exact lift_coordinates hd e b hb

end Reduction

section Counting

open MulAction

variable [Fintype G] {X : Type} [MulAction G X]

private lemma orbit_divisibility [Fintype X] [Nonempty X]
    (h : ∀ g : G, g ≠ 1 → ∃! x : X, g • x = x) :
    Fintype.card G ∣ Fintype.card X - 1 := by
  classical
  letI : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  letI : ∀ g : G, Fintype (fixedBy X g) := fun _ => Fintype.ofFinite _
  let c := fun g : G => Fintype.card (fixedBy X g)
  have h1 : c 1 = Fintype.card X := by
    unfold c
    rw [← Nat.card_eq_fintype_card, fixedBy_one_eq_univ, Nat.card_univ,
      Nat.card_eq_fintype_card]
  have hc (g : G) (hg : g ∈ univ.erase (1 : G)) : c g = 1 := by
    obtain ⟨x, hx, hu⟩ := h g (ne_of_mem_erase hg)
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨x, hx⟩, fun y => Subtype.ext (hu y.val y.property)⟩
  have he : (∑ g : G, c g) = Fintype.card X - 1 + Fintype.card G := by
    rw [← add_sum_erase univ c (mem_univ 1), h1, sum_const_nat hc, mul_one,
      card_erase_of_mem (mem_univ _), card_univ]
    have hx : 0 < Fintype.card X := Fintype.card_pos
    have hg : 0 < Fintype.card G := Fintype.card_pos
    omega
  apply Nat.dvd_add_self_right.mp
  rw [← he]
  change Fintype.card G ∣ ∑ g : G, Fintype.card (fixedBy X g)
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group G X]
  exact dvd_mul_left _ _

-- These points are the image of the nonidentity elements when each has
-- a unique fixed point. Their number is therefore strictly below the group order.
private def exceptional (G X : Type) [Group G] [MulAction G X] : SubMulAction G X where
  carrier := {x | ∃ g : G, g ≠ 1 ∧ g • x = x}
  smul_mem' := by
    intro t x hx
    obtain ⟨g, hg, h⟩ := hx
    refine ⟨t * g * t⁻¹, fun he => hg (conj_eq_one_iff.mp he), ?_⟩
    rw [mul_smul, inv_smul_smul, mul_smul, h]

private lemma exceptional_unique
    (h : ∀ g : G, g ≠ 1 → ∃! x : X, g • x = x)
    (g : G) (hg : g ≠ 1) : ∃! x : exceptional G X, g • x = x := by
  obtain ⟨x, hx, hu⟩ := h g hg
  exact ⟨⟨x, g, hg, hx⟩, Subtype.ext hx,
    fun y hy => Subtype.ext (hu y.val (congrArg Subtype.val hy))⟩

private lemma exceptional_small [Fintype (exceptional G X)]
    (h : ∀ g : G, g ≠ 1 → ∃! x : X, g • x = x) :
    Fintype.card (exceptional G X) < Fintype.card G := by
  classical
  have he (g : {g : G // g ≠ 1}) : ∃ x : exceptional G X, g.val • x = x :=
    (exceptional_unique h g.val g.property).exists
  choose f hf using he
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨g, hg, hx⟩ := x.property
    refine ⟨⟨g, hg⟩, ?_⟩
    exact (exceptional_unique h g hg).unique (hf ⟨g, hg⟩) (Subtype.ext hx)
  have ht : Fintype.card {g : G // g ≠ 1} < Fintype.card G :=
    Fintype.card_subtype_lt (p := fun g : G => g ≠ 1) (x := 1) (fun hn => hn rfl)
  exact lt_of_le_of_lt (Fintype.card_le_of_surjective f hs) ht

private lemma common_fixed [Finite X] [Nonempty X]
    (h : ∀ g : G, g ≠ 1 → ∃! x : X, g • x = x) :
    ∃ x : X, ∀ g : G, g • x = x := by
  classical
  by_cases hn : ∃ g : G, g ≠ 1
  · obtain ⟨g, hg⟩ := hn
    obtain ⟨x, hx, _⟩ := exceptional_unique h g hg
    letI : Nonempty (exceptional G X) := ⟨x⟩
    letI : Fintype (exceptional G X) := Fintype.ofFinite _
    have hd := orbit_divisibility (exceptional_unique h)
    have hl := exceptional_small h
    have hc : Fintype.card (exceptional G X) ≤ 1 := by
      by_contra! hc
      have hp : 0 < Fintype.card (exceptional G X) - 1 := by omega
      have ht : Fintype.card (exceptional G X) - 1 < Fintype.card G := by omega
      exact Nat.not_dvd_of_pos_of_lt hp ht hd
    exact ⟨x.val, fun t => congrArg Subtype.val (Fintype.card_le_one_iff.mp hc (t • x) x)⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    refine ⟨x, fun g => ?_⟩
    have hg : g = 1 := by
      by_contra hh
      exact hn ⟨g, hh⟩
    rw [hg, one_smul]

end Counting

section SylowAction

variable {N : Type} [Group N] {p : ℕ}

private lemma transport_sylow (φ : MulAut N) (x : N) (P : Sylow p N) :
    φ • (x • P) = φ x • (φ • P) := by
  have he : φ * MulAut.conj x = MulAut.conj (φ x) * φ := by
    apply MulEquiv.ext
    intro y
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  change φ • (MulAut.conj x • P) = MulAut.conj (φ x) • (φ • P)
  rw [← mul_smul, ← mul_smul, he]

private lemma twisted_injective (φ : MulAut N) (h : MonoidHom.FixedPointFree φ) :
    Function.Injective (fun x : N => x⁻¹ * φ x) := by
  intro x y he
  apply inv_inj.mp
  apply MonoidHom.FixedPointFree.commutatorMap_injective (φ := φ) h
  simpa only [MonoidHom.commutatorMap_apply, div_eq_mul_inv, map_inv, inv_inv] using he

private lemma closed_preimage {X : Type} [Finite X] (f : X → X)
    (hf : Function.Injective f) (s : Set X) (hs : ∀ x ∈ s, f x ∈ s)
    (x : X) (hx : f x ∈ s) : x ∈ s := by
  let k : s → s := fun y => ⟨f y.val, hs _ y.property⟩
  have hk : Function.Injective k := fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hk ⟨f x, hx⟩
  have he : y.val = x := hf (congrArg Subtype.val hy)
  rw [← he]
  exact y.property

variable [Finite N] [Fact p.Prime]

private lemma sylow_exists (φ : MulAut N) (h : MonoidHom.FixedPointFree φ) :
    ∃ P : Sylow p N, φ • P = P := by
  let P : Sylow p N := default
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq N (φ • P) P
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective (twisted_injective φ h) z
  have he : φ x = x * z := inv_mul_eq_iff_eq_mul.mp hx
  refine ⟨x • P, ?_⟩
  rw [transport_sylow, he, mul_smul, hz]

-- The bijection x ↦ x⁻¹ * φ x preserves the stabilizer of P. Any x carrying
-- P to a second fixed point has image in this stabilizer, so it fixes P too.
private lemma sylow_unique (φ : MulAut N) (h : MonoidHom.FixedPointFree φ)
    (P Q : Sylow p N) (hP : φ • P = P) (hQ : φ • Q = Q) : Q = P := by
  let s : Set N := {x | x • P = P}
  have hs (x : N) (hx : x • P = P) : (x⁻¹ * φ x) • P = P := by
    have he : φ x • P = P := by
      have hu := transport_sylow φ x P
      rw [hx, hP] at hu
      exact hu.symm
    rw [mul_smul, he, inv_smul_eq_iff, hx]
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq N P Q
  have he : φ x • P = Q := by
    have hu := transport_sylow φ x P
    rw [hx, hP, hQ] at hu
    exact hu.symm
  have hm : (x⁻¹ * φ x) • P = P := by
    rw [mul_smul, he, ← hx, inv_smul_smul]
  have hx' : x • P = P := closed_preimage _ (twisted_injective φ h) s hs x hm
  exact hx.symm.trans hx'

private lemma invariant_sylow [Fintype G] (φ : G →* MulAut N)
    (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g)) :
    ∃ P : Sylow p N, ∀ g : G, φ g • P = P := by
  letI : MulAction G (Sylow p N) := MulAction.compHom (Sylow p N) φ
  have hu (g : G) (hg : g ≠ 1) : ∃! P : Sylow p N, g • P = P := by
    obtain ⟨P, hP⟩ := sylow_exists (p := p) (φ g) (h g hg)
    exact ⟨P, hP, fun Q hQ => sylow_unique (φ g) (h g hg) P Q hP hQ⟩
  exact common_fixed hu

end SylowAction

section Restriction

variable {N : Type} [Group N]

private def restrictAut (φ : G →* MulAut N) (H : Subgroup N)
    (hs : ∀ g : G, ∀ x ∈ H, φ g x ∈ H) : G →* MulAut H where
  toFun g :=
    { toFun := fun x => ⟨φ g x, hs g x x.property⟩
      invFun := fun x => ⟨φ g⁻¹ x, hs g⁻¹ x x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change φ g⁻¹ (φ g x.val) = x.val
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        change φ g (φ g⁻¹ x.val) = x.val
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun x y => Subtype.ext (map_mul (φ g) x.val y.val) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change φ 1 x.val = x.val
    rw [map_one, MulAut.one_apply]
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change φ (g * k) x.val = φ g (φ k x.val)
    rw [map_mul, MulAut.mul_apply]

private lemma restrict_free (φ : G →* MulAut N)
    (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g))
    (H : Subgroup N) (hs : ∀ g : G, ∀ x ∈ H, φ g x ∈ H) (g : G) (hg : g ≠ 1) :
    MonoidHom.FixedPointFree (restrictAut φ H hs g) := by
  intro x hx
  exact Subtype.ext (h g hg x.val (congrArg Subtype.val hx))

private lemma center_free (φ : G →* MulAut N)
    (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g))
    (g : G) (hg : g ≠ 1) :
    MonoidHom.FixedPointFree (((MulAut.characteristic (Subgroup.center N)).comp φ) g) := by
  intro x hx
  exact Subtype.ext (h g hg x.val (congrArg Subtype.val hx))

private lemma sylow_stable {p : ℕ} (φ : G →* MulAut N) (P : Sylow p N)
    (hP : ∀ g : G, φ g • P = P) (g : G) (x : N) (hx : x ∈ P.toSubgroup) :
    φ g x ∈ P.toSubgroup := by
  have he : φ g • P.toSubgroup = P.toSubgroup :=
    congrArg Sylow.toSubgroup (hP g)
  have hm := Subgroup.smul_mem_pointwise_smul x (φ g) P.toSubgroup hx
  rw [he] at hm
  exact hm

end Restriction

section FiniteKernel

variable [Fintype G]

private lemma prime_avoids_order {N : Type} [Group N] [Fintype N]
    (φ : G →* MulAut N) (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Fintype.card N) : ¬p ∣ Fintype.card G := by
  letI : MulAction G N := MulAction.compHom N φ
  have hu (g : G) (hg : g ≠ 1) : ∃! x : N, g • x = x :=
    ⟨1, map_one (φ g), h g hg⟩
  intro he
  have hf := Nat.dvd_trans he (orbit_divisibility hu)
  apply hp.not_dvd_one
  apply (Nat.dvd_add_iff_right hf).mpr
  have hn : 0 < Fintype.card N := Fintype.card_pos
  rw [show Fintype.card N - 1 + 1 = Fintype.card N by omega]
  exact hd

variable {A : Type} [CommGroup A]

private def additiveAct (φ : G →* MulAut A) : G →* Module.End ℤ (Additive A) where
  toFun g := (MulEquiv.toAdditive (φ g)).toAddMonoidHom.toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    change Additive.ofMul (φ 1 x.toMul) = x
    rw [map_one, MulAut.one_apply, ofMul_toMul]
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    change Additive.ofMul (φ (g * k) x.toMul) = Additive.ofMul (φ g (φ k x.toMul))
    rw [map_mul, MulAut.mul_apply]

private lemma additive_free (φ : G →* MulAut A)
    (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g)) :
    FreeAway (additiveAct φ) := by
  intro g hg x hx
  exact Additive.ext (h g hg x.toMul (congrArg Additive.toMul hx))

private lemma lift_torsion {M : Type} [AddCommGroup M] [Finite M]
    (a : G →* Module.End ℤ M) (ha : FreeAway a) {p : ℕ} [Fact p.Prime]
    (hd : ¬p ∣ Fintype.card G) (x : M) (hne : x ≠ 0) (hx : p • x = 0) :
    HasFreeComplexRepresentation G := by
  let S := LinearMap.ker ((p : ℤ) • (LinearMap.id : Module.End ℤ M))
  have mem (y : M) : y ∈ S ↔ p • y = 0 := by
    change (p : ℤ) • y = 0 ↔ p • y = 0
    rw [Nat.cast_smul_eq_nsmul]
  have hs (g : G) (y : M) (hy : y ∈ S) : a g y ∈ S := by
    rw [mem, ← map_nsmul, (mem y).mp hy, map_zero]
  letI : Nontrivial S :=
    ⟨⟨⟨x, (mem x).mpr hx⟩, 0, fun he => hne (congrArg Subtype.val he)⟩⟩
  have hp (y : S) : p • y = 0 := Subtype.ext ((mem y.val).mp y.property)
  exact lift_elementary hd hp (subAct a S hs) (subAct_free a ha S hs)

private lemma abelian_kernel [Finite A] [Nontrivial A] (φ : G →* MulAut A)
    (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g)) :
    HasFreeComplexRepresentation G := by
  letI : Fintype A := Fintype.ofFinite _
  have hc : 1 < Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hc)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hd
  refine lift_torsion (additiveAct φ) (additive_free φ h) (prime_avoids_order φ h hp hd)
    (Additive.ofMul x) ?_ ?_
  · intro he
    have he' : x = 1 := ofMul_eq_zero.mp he
    rw [he', orderOf_one] at hx
    exact hp.ne_one hx.symm
  · rw [← ofMul_pow, ← hx, pow_orderOf_eq_one, ofMul_one]

open scoped IsMulCommutative in
private lemma p_kernel {N : Type} [Group N] [Finite N] [Nontrivial N]
    {p : ℕ} [Fact p.Prime] (hn : IsPGroup p N)
    (φ : G →* MulAut N) (h : ∀ g : G, g ≠ 1 → MonoidHom.FixedPointFree (φ g)) :
    HasFreeComplexRepresentation G := by
  letI : Nontrivial (Subgroup.center N) := hn.center_nontrivial
  exact abelian_kernel ((MulAut.characteristic (Subgroup.center N)).comp φ) (center_free φ h)

private lemma backward (h : IsFrobeniusComplement G) : HasFreeComplexRepresentation G := by
  obtain ⟨N, instG, instF, instN, φ, hf⟩ := h
  have hc : 1 < Nat.card N := Finite.one_lt_card
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hc)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := invariant_sylow (p := p) φ hf
  letI : Nontrivial P.toSubgroup :=
    P.toSubgroup.nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hd)
  have hs := sylow_stable φ P hP
  exact p_kernel P.isPGroup' (restrictAut φ P.toSubgroup hs) (restrict_free φ hf P.toSubgroup hs)

end FiniteKernel

end

theorem main_proof : ∀ (G : Type) [Group G] [Finite G],
    HasFreeComplexRepresentation G ↔ IsFrobeniusComplement G := by
  intro G _ _
  letI : Fintype G := Fintype.ofFinite G
  exact ⟨forward, backward⟩

end OMA.S_mo_251956_c2

theorem OMA.solution : type_of% @OMA.S_mo_251956_c2.main := OMA.S_mo_251956_c2.main_proof
