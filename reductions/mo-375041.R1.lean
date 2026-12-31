import OMAStatements.S_mo_375041

-- Reduction mo-375041.R1 of Are the finite quantum permutation groups, weakly group-theoretical?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_375041_R1

open OMA.S_mo_375041
open scoped TensorProduct
open Module (finrank)

/-!
Use strong induction on the dimension. A least-degree generating matrix either yields
two proper coefficient Hopf algebras, or has connected support. In the latter case the
regular trace determines the orbit index and bounds every full matrix quotient.

The index viewpoint and the small-index threshold are motivated by S. Palcoux,
Permutation algebras in fusion categories and weak group-theoreticity,
https://hexagonmath.org/2612.00061v2, especially Theorems A and B and section 10.
The categorical implications below are hypotheses. The rank and descent arguments
are proved here directly for the Hopf algebra in the question.
-/

-- The classical case and descent by a nontrivial central Hopf subalgebra.
def H1 : Prop :=
  ∀ (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K],
    IsQuantumPermGroup K →
    (∀ (L : Type) [HopfCStarAlgebra L] [FiniteDimensional ℂ L] (f : K →ₐc[ℂ] L),
      Function.Surjective f → finrank ℂ L < finrank ℂ K →
      (∀ x, f (star x) = star (f x)) →
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) →
      IsWeaklyGroupTheoretical (FinComod L)) →
    ((∀ x y : K, x * y = y * x) ∨ (∃ (B : Type) (_ : HopfCStarAlgebra B) (_ : FiniteDimensional ℂ B) (f : B →ₐc[ℂ] K),
      1 < finrank ℂ B ∧ Function.Injective f ∧
      (∀ x, f (star x) = star (f x)) ∧ ∀ x y, f x * y = y * f x)) →
    IsWeaklyGroupTheoretical (FinComod K)

-- Closure under a binary join. Both proper inputs already come with
-- nilpotent Morita partners, as do all strictly smaller Hopf quotients.
def H2 : Prop :=
  ∀ (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K],
    IsQuantumPermGroup K →
    (∀ (L : Type) [HopfCStarAlgebra L] [FiniteDimensional ℂ L] (f : K →ₐc[ℂ] L),
      Function.Surjective f → finrank ℂ L < finrank ℂ K →
      (∀ x, f (star x) = star (f x)) →
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) →
      IsWeaklyGroupTheoretical (FinComod L)) →
    ¬ (∀ x y : K, x * y = y * x) →
    ¬ (∃ (B : Type) (_ : HopfCStarAlgebra B) (_ : FiniteDimensional ℂ B) (f : B →ₐc[ℂ] K),
      1 < finrank ℂ B ∧ Function.Injective f ∧
      (∀ x, f (star x) = star (f x)) ∧ ∀ x y, f x * y = y * f x) →
    let P := fun S : Subalgebra ℂ K =>
      ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →ₐc[ℂ] K),
        finrank ℂ A < finrank ℂ K ∧ IsQuantumPermGroup A ∧
        IsWeaklyGroupTheoretical (FinComod A) ∧ Function.Injective f ∧ f.toAlgHom.range = S ∧ ∀ x, f (star x) = star (f x)
    ∀ S T : Subalgebra ℂ K, P S → P T → S ⊔ T = ⊤ →
    IsWeaklyGroupTheoretical (FinComod K)

-- Connected generating action of small index. The index bound follows the
-- range studied in S. Palcoux, hexagon:2612.00061v2, Theorem B.
def H3 : Prop :=
  ∀ (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K],
    ¬ (∀ x y : K, x * y = y * x) →
    ∀ (n q : ℕ) (u : Matrix (Fin n) (Fin n) K),
    4 ≤ n → 2 ≤ q → finrank ℂ K = n * q →
    (∀ i j, u i j ≠ 0) →
    (∀ i j, finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u i j))) = q) →
    (∀ d (f : K →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ), Function.Surjective f →
      d ≤ q ∧ (d = q → ∀ i, f (u i i) = 0)) →
    (∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j) →
    (∀ i j k, j ≠ k → u i j * u i k = 0) →
    (∀ i j k, i ≠ k → u i j * u k j = 0) →
    (∀ i, ∑ j, u i j = 1) →
    (∀ j, ∑ i, u i j = 1) →
    (∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j) →
    (∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0) →
    (∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i) →
    Algebra.adjoin ℂ (Set.range (Function.uncurry u)) = ⊤ →
    q ≤ 7 → IsWeaklyGroupTheoretical (FinComod K)

-- The remaining connected case has no such proper generating pair and
-- no nontrivial central Hopf subalgebra. The degree restriction below
-- concerns all surjections of algebras, without any coalgebra condition.
def H4 : Prop :=
  ∀ (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K],
    let P := fun S : Subalgebra ℂ K =>
      ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →ₐc[ℂ] K),
        finrank ℂ A < finrank ℂ K ∧ IsQuantumPermGroup A ∧
        Function.Injective f ∧ f.toAlgHom.range = S ∧ ∀ x, f (star x) = star (f x)
    (∀ S T, P S → P T → S ⊔ T ≠ ⊤) →
    (∀ (L : Type) [HopfCStarAlgebra L] [FiniteDimensional ℂ L] (f : K →ₐc[ℂ] L),
      Function.Surjective f → finrank ℂ L < finrank ℂ K →
      (∀ x, f (star x) = star (f x)) →
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) →
      IsWeaklyGroupTheoretical (FinComod L)) →
    ¬ (∃ (B : Type) (_ : HopfCStarAlgebra B) (_ : FiniteDimensional ℂ B) (f : B →ₐc[ℂ] K),
      1 < finrank ℂ B ∧ Function.Injective f ∧
      (∀ x, f (star x) = star (f x)) ∧ ∀ x y, f x * y = y * f x) →
    ¬ (∀ x y : K, x * y = y * x) →
    ∀ (n q : ℕ) (u : Matrix (Fin n) (Fin n) K),
    4 ≤ n → 8 ≤ q → finrank ℂ K = n * q →
    (∀ i j, u i j ≠ 0) →
    (∀ i j, finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u i j))) = q) →
    (∀ d (f : K →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ), Function.Surjective f →
      d ≤ q ∧ (d = q → ∀ i, f (u i i) = 0)) →
    (∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j) →
    (∀ i j k, j ≠ k → u i j * u i k = 0) →
    (∀ i j k, i ≠ k → u i j * u k j = 0) →
    (∀ i, ∑ j, u i j = 1) →
    (∀ j, ∑ i, u i j = 1) →
    (∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j) →
    (∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0) →
    (∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i) →
    Algebra.adjoin ℂ (Set.range (Function.uncurry u)) = ⊤ →
    IsWeaklyGroupTheoretical (FinComod K)

variable {K : Type} [HopfCStarAlgebra K]
variable {n : ℕ} (u : Matrix (Fin n) (Fin n) K)

-- In the coproduct of a vanishing entry, multiply in the first factor
-- to isolate a single summand. A linear functional detects its first leg.
lemma magic_support
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (he : ∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hs : ∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i) :
    Equivalence (fun i j => u i j ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h := he i i
    simp [hi] at h
  · intro i j hij hji
    apply hij
    rw [← hs j i, hji, map_zero]
  · intro i j l hij hjl hil
    have h := hd i l
    rw [hil, map_zero] at h
    have hh := congrArg ((LinearMap.mul ℂ K (u i j)).rTensor K) h
    rw [map_zero, map_sum, Finset.sum_eq_single j] at hh
    · simp only [LinearMap.rTensor_tmul, LinearMap.mul_apply', (hp i j).2] at hh
      obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℂ (u i j) (norm_ne_zero_iff.mpr hij)
      have h' := congrArg ((TensorProduct.lid ℂ K).toLinearMap ∘ₗ φ.toLinearMap.rTensor K) hh
      simp [hφ] at h'
      exact (smul_ne_zero (norm_ne_zero_iff.mpr hij) hjl) h'.symm
    · intro k _ hkj
      simp [hr i j k hkj.symm]
    · simp

lemma magic_row_independent
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (i : Fin n) (hn : ∀ j, u i j ≠ 0) :
    LinearIndependent ℂ (u i) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  have h := congrArg (fun x => x * u i j) hf
  rw [Finset.sum_mul, Finset.sum_eq_single j, zero_mul, smul_mul_assoc, (hp i j).2] at h
  · exact (smul_eq_zero.mp h).resolve_right (hn j)
  · intro k _ hkj
    rw [smul_mul_assoc, hr i k j hkj, smul_zero]
  · simp

lemma magic_subsum {m : ℕ} (e : Fin m ↪ Fin n)
    {A : Type} [AddCommMonoid A] (f : Fin n → A)
    (hs : ∀ j, f j ≠ 0 → j ∈ Set.range e) :
    ∑ j, f (e j) = ∑ j, f j := by
  classical
  rw [← Finset.sum_map, Fintype.sum_subset]
  intro i hi
  obtain ⟨j, rfl⟩ := hs i hi
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

-- Reindex any invariant subset. All discarded summands vanish.
lemma magic_block
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hc : ∀ i j k, i ≠ k → u i j * u k j = 0)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (hcs : ∀ j, ∑ i, u i j = 1)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (he : ∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hs : ∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i)
    {m : ℕ} (e : Fin m ↪ Fin n) (hclosed : ∀ i k, u (e i) k ≠ 0 → k ∈ Set.range e) :
    let v := u.submatrix e e
    (∀ i j, star (v i j) = v i j ∧ v i j * v i j = v i j) ∧
    (∀ i j k, j ≠ k → v i j * v i k = 0) ∧
    (∀ i j k, i ≠ k → v i j * v k j = 0) ∧
    (∀ i, ∑ j, v i j = 1) ∧
    (∀ j, ∑ i, v i j = 1) ∧
    (∀ i j, Coalgebra.comul (R := ℂ) (v i j) = ∑ k, v i k ⊗ₜ[ℂ] v k j) ∧
    (∀ i j, Coalgebra.counit (R := ℂ) (v i j) = if i = j then 1 else 0) ∧
    (∀ i j, HopfAlgebra.antipode ℂ (v i j) = v j i) := by
  have hsupp := magic_support u hp hr hd he hs
  refine ⟨fun i j => hp _ _, fun i j k h => hr _ _ _ (e.injective.ne h),
    fun i j k h => hc _ _ _ (e.injective.ne h), ?_, ?_, ?_, ?_, fun i j => hs _ _⟩
  · intro i
    exact (magic_subsum e (u (e i)) (hclosed i)).trans (hrs _)
  · intro j
    exact (magic_subsum e (fun k => u k (e j)) fun k h =>
      hclosed j k (hsupp.symm h)).trans (hcs _)
  · intro i j
    refine (hd (e i) (e j)).trans (magic_subsum e
      (fun k => u (e i) k ⊗ₜ[ℂ] u k (e j)) ?_).symm
    intro k h
    apply hclosed i k
    intro hz
    exact h (by simp [hz])
  · intro i j
    simpa only [Matrix.submatrix_apply, e.injective.eq_iff] using he (e i) (e j)

-- A missing coefficient separates one orbit and its nonempty complement.
lemma magic_partition
    (heq : Equivalence (fun i j => u i j ≠ 0))
    (hz : ¬ ∀ i j, u i j ≠ 0) :
    ∃ (m l : ℕ) (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n),
      0 < m ∧ m < n ∧ 0 < l ∧ l < n ∧
      (∀ i k, u (e i) k ≠ 0 → k ∈ Set.range e) ∧
      (∀ i k, u (f i) k ≠ 0 → k ∈ Set.range f) ∧
      (∀ i j, u (e i) (e j) ≠ 0) ∧
      (∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) := by
  classical
  push Not at hz
  obtain ⟨i,j,hij⟩ := hz
  let P := fun k => u i k ≠ 0
  have hi : P i := heq.refl _
  have hj : ¬ P j := fun h => h hij
  let a := (Fintype.equivFin {k // P k}).symm
  let b := (Fintype.equivFin {k // ¬ P k}).symm
  let e := a.toEmbedding.trans (Function.Embedding.subtype P)
  let f := b.toEmbedding.trans (Function.Embedding.subtype (fun k => ¬ P k))
  have h1 (k) : k ∈ Set.range e ↔ P k := by
    constructor
    · rintro ⟨x, rfl⟩
      exact (a x).property
    · intro hk
      exact ⟨a.symm ⟨k,hk⟩, congrArg Subtype.val (a.apply_symm_apply _)⟩
  have h2 (k) : k ∈ Set.range f ↔ ¬ P k := by
    constructor
    · rintro ⟨x, rfl⟩
      exact (b x).property
    · intro hk
      exact ⟨b.symm ⟨k,hk⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩
  refine ⟨_, _, e, f, Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩, ?_,
    Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_subtype_lt (p := P) hj
  · simpa only [Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun k => ¬ P k) (not_not.mpr hi)
  · exact fun x k h => (h1 k).mpr (heq.trans (a x).property h)
  · exact fun x k h => (h2 k).mpr fun hk => (b x).property (heq.trans hk (heq.symm h))
  · exact fun x y => heq.trans (heq.symm (a x).property) (a y).property
  · intro k
    rw [h1, h2]
    exact em _

lemma magic_join (hg : Algebra.adjoin ℂ (Set.range (Function.uncurry u)) = ⊤)
    {m l : ℕ} (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n)
    (h1 : ∀ i k, u (e i) k ≠ 0 → k ∈ Set.range e)
    (h2 : ∀ i k, u (f i) k ≠ 0 → k ∈ Set.range f)
    (hcover : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) :
    Algebra.adjoin ℂ (Set.range (Function.uncurry (u.submatrix e e))) ⊔
      Algebra.adjoin ℂ (Set.range (Function.uncurry (u.submatrix f f))) = ⊤ := by
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,j⟩, rfl⟩
  let A := Algebra.adjoin ℂ (Set.range (Function.uncurry (u.submatrix e e)))
  let B := Algebra.adjoin ℂ (Set.range (Function.uncurry (u.submatrix f f)))
  change u i j ∈ A ⊔ B
  by_cases hx : u i j = 0
  · rw [hx]
    exact Subalgebra.zero_mem _
  rcases hcover i with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · obtain ⟨b,rfl⟩ := h1 a j hx
    exact (show A ≤ A ⊔ B from le_sup_left) <| Algebra.subset_adjoin (Set.mem_range_self (f := Function.uncurry (u.submatrix e e)) (a,b))
  · obtain ⟨b,rfl⟩ := h2 a j hx
    exact (show B ≤ A ⊔ B from le_sup_right) <| Algebra.subset_adjoin (Set.mem_range_self (f := Function.uncurry (u.submatrix f f)) (a,b))

-- In degree three, complete two entries in distinct rows and columns
-- to a transversal p, q, r. The sum identities give pq = pr = qr = qp.
lemma magic_small
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hc : ∀ i j k, i ≠ k → u i j * u k j = 0)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (hcs : ∀ j, ∑ i, u i j = 1)
    (hg : Algebra.adjoin ℂ (Set.range (Function.uncurry u)) = ⊤)
    (hn : n ≤ 3) :
    ∀ x y : K, x * y = y * x := by
  have hcomm (i j k l : Fin n) : Commute (u i j) (u k l) := by
    by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · rw [hjl]
      · exact (hr i j l hjl).trans (hr i l j (Ne.symm hjl)).symm
    by_cases hjl : j = l
    · subst l
      exact (hc i j k hik).trans (hc k j i (Ne.symm hik)).symm
    have hn' : 2 ≤ n := by omega
    rcases (show n = 2 ∨ n = 3 by omega) with h | h
    · subst n
      have h1 : ∑ t, u k t = u k j + u k l := by
        rw [Fin.sum_univ_two]
        fin_cases j <;> fin_cases l <;> first | rfl | exact add_comm _ _ | contradiction
      rw [hrs] at h1
      have h2 := congrArg (fun x => u i j * x) h1
      have h3 := congrArg (fun x => x * u i j) h1
      simp only [mul_one, mul_add, hc i j k hik, zero_add] at h2
      simp only [one_mul, add_mul, hc k j i (Ne.symm hik), zero_add] at h3
      exact h2.symm.trans h3
    · subst n
      have hthird (x y : Fin 3) (h : x ≠ y) :
          ∃ z, x ≠ z ∧ y ≠ z ∧ ({x,y,z} : Finset _) = Finset.univ := by
        revert x y
        decide
      obtain ⟨p, hip, hkp, hp⟩ := hthird i k hik
      obtain ⟨q, hjq, hlq, hq⟩ := hthird j l hjl
      have heq (f : Fin 3 → K) (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
          (h : ({x,y,z} : Finset _) = Finset.univ) : ∑ a, f a = f x + f y + f z := by
        rw [← h, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]
      have hrow (a) := (heq (u a) j l q hjl hjq hlq hq).symm.trans (hrs a)
      have hcol (b) := (heq (fun a => u a b) i k p hik hip hkp hp).symm.trans (hcs b)
      have hpq := congrArg (fun t => u i j * t) ((hrow k).trans (hcol q).symm)
      simp only [mul_add, hc i j k hik, hr i j q hjq, zero_add] at hpq
      have hqr := congrArg (fun t => t * u p q) ((hcol j).trans (hrow k).symm)
      simp only [add_mul, hr p j q hjq, hc k q p hkp, add_zero] at hqr
      have hrp := congrArg (fun t => u k l * t) ((hrow p).trans (hcol j).symm)
      simp only [mul_add, hc k l p hkp, hr k l j (Ne.symm hjl), add_zero] at hrp
      exact (add_right_cancel (hpq.trans (add_comm _ _))).trans ((add_right_cancel
        (hqr.trans (add_comm _ _))).trans (add_left_cancel (hrp.trans (add_comm _ _))))
  have hall (z : K) (hz : ∀ i j, Commute z (u i j)) (x : K) : Commute z x := by
    have hx : x ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry u)) := by rw [hg]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem _ hm =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hm
      exact hz i j
    | algebraMap r => exact (Algebra.commutes r z).symm
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
  exact fun x y => hall x (fun i j => (hall _ (hcomm i j) x).symm) y

-- At index one, one row already spans K.
lemma magic_classical (hn : 0 < n)
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hnz : ∀ i j, u i j ≠ 0) (he : n = Module.finrank ℂ K) :
    ∀ x y : K, x * y = y * x := by
  let i : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨i⟩
  have h := (magic_row_independent u hp hr i (hnz i)).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, he])
  have hm (x : K) : x ∈ Submodule.span ℂ (Set.range (u i)) := by
    rw [h]
    exact Submodule.mem_top
  have hcomm (j : Fin n) (x : K) : Commute (u i j) x := by
    induction hm x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      by_cases h : j = k
      · rw [h]
      · exact (hr i j k h).trans (hr i k j (Ne.symm h)).symm
    | zero => exact Commute.zero_right _
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | smul a _ _ hx => exact hx.smul_right a
  intro x y
  change Commute x y
  induction hm x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hcomm j y
  | zero => exact Commute.zero_left _
  | add _ _ _ _ ha hb => exact ha.add_left hb
  | smul a _ _ hx => exact hx.smul_left a

-- For a full matrix quotient of size at least two the counit cannot
-- factor through it. Lift diagonal units using products of commutators.
lemma matrix_counit_kernel {d : ℕ} (hd : 2 ≤ d)
    (f : K →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hf : Function.Surjective f) :
    ∃ z : K, f z = 0 ∧ Coalgebra.counit (R := ℂ) z = 1 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have unit (a : Fin d) : ∃ x : K, f x = Matrix.single a a 1 ∧ Coalgebra.counit (R := ℂ) x = 0 := by
    obtain ⟨b,hba⟩ := exists_ne a
    obtain ⟨x,hx⟩ := hf (Matrix.single a b 1)
    obtain ⟨y,hy⟩ := hf (Matrix.single b a 1)
    obtain ⟨z,hz⟩ := hf (Matrix.single a a 1)
    refine ⟨(x*y - y*x)*z, ?_, ?_⟩
    · rw [map_mul, map_sub, map_mul, map_mul, hx, hy, hz, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, sub_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hba]
      simp
    · rw [Bialgebra.counit_mul, map_sub, Bialgebra.counit_mul, Bialgebra.counit_mul,
        mul_comm (Coalgebra.counit (R := ℂ) x), sub_self, zero_mul]
  choose x hx he using unit
  refine ⟨1 - ∑ i, x i, ?_, ?_⟩
  · simp only [map_sub, map_one, map_sum, hx, Matrix.sum_single_one, sub_self]
  · simp [map_sub, Bialgebra.counit_one, he]

variable [FiniteDimensional ℂ K]

-- The Hopf canonical map sends x ⊗ y to Δ(x)(1 ⊗ y).
-- Surjectivity follows by first lifting x ⊗ 1 using the antipode.
lemma magic_galois :
    ∃ T : (K ⊗[ℂ] K) ≃ₗ[ℂ] (K ⊗[ℂ] K), ∀ x y : K,
      T (x ⊗ₜ[ℂ] y) = Coalgebra.comul (R := ℂ) x * (1 ⊗ₜ[ℂ] y) := by
  let d : K →ₗ[ℂ] K ⊗[ℂ] K := Coalgebra.comul
  let s := HopfAlgebra.antipode ℂ (A := K)
  let g : K →ₗ[ℂ] K ⊗[ℂ] K := TensorProduct.mk ℂ K K 1
  let T := LinearMap.mul' ℂ (K ⊗[ℂ] K) ∘ₗ TensorProduct.map d g
  have ht (x y : K) : T (x ⊗ₜ[ℂ] y) = d x * (1 ⊗ₜ[ℂ] y) := by
    simp [T, g]
  let M := (LinearMap.mul' ℂ K).lTensor K
  let a := (TensorProduct.assoc ℂ K K K).toLinearMap
  have h1 : T ∘ₗ s.lTensor K = M ∘ₗ (s.lTensor K).lTensor K ∘ₗ a ∘ₗ d.rTensor K := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, ht, LinearMap.rTensor_tmul]
    induction d x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, add_mul, hu, hv]
    | tmul u v => simp [a, M, Algebra.TensorProduct.tmul_mul_tmul]
  have h2 : T ∘ₗ s.lTensor K ∘ₗ d = (TensorProduct.mk ℂ K K).flip 1 := by
    rw [← LinearMap.comp_assoc, h1]
    have hco : a ∘ₗ d.rTensor K ∘ₗ d = d.lTensor K ∘ₗ d := by
      ext x
      exact Coalgebra.coassoc_apply x
    simp only [LinearMap.comp_assoc, hco]
    have h : M ∘ₗ (s.lTensor K).lTensor K ∘ₗ d.lTensor K =
        (Algebra.linearMap ℂ K).lTensor K ∘ₗ (Coalgebra.counit (R := ℂ) (A := K)).lTensor K := by
      unfold M s d
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
        HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.lTensor_comp]
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.comp_assoc _ _ M, h]
    ext x
    simp [d]
  have h3 (z : K ⊗[ℂ] K) (y : K) :
      T (z * (1 ⊗ₜ[ℂ] y)) = T z * (1 ⊗ₜ[ℂ] y) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_mul, hu, hv]
    | tmul u v => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht, mul_assoc]
  have hsurj : Function.Surjective T := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero T⟩
    | add u v hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u+v, map_add T u v⟩
    | tmul x y =>
      refine ⟨s.lTensor K (d x) * (1 ⊗ₜ[ℂ] y), ?_⟩
      rw [h3, show T (s.lTensor K (d x)) = x ⊗ₜ[ℂ] 1 from LinearMap.congr_fun h2 x]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩, ht⟩

-- Conjugate left multiplication on the first leg by the canonical map.
-- Taking traces gives the quadratic relation for the regular ranks.
lemma magic_trace_equation
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (i j : Fin n) :
    let t := LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K
    (∑ k, t (u i k) * t (u k j)) = t (u i j) * (Module.finrank ℂ K : ℂ) := by
  obtain ⟨T, hT⟩ := magic_galois (K := K)
  let L := LinearMap.mul ℂ K
  let B := TensorProduct.map (L (u i j)) (LinearMap.id (R := ℂ) (M := K))
  let A := ∑ k, TensorProduct.map (L (u i k)) (L (u k j))
  have hm (x y : K) (z : K ⊗[ℂ] K) :
      TensorProduct.map (L x) (L y) z = (x ⊗ₜ[ℂ] y) * z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, mul_add, hv, hw]
    | tmul v w => rw [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]; rfl
  have heq : T.toLinearMap ∘ₗ B = A ∘ₗ T.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change T ((u i j * x) ⊗ₜ[ℂ] y) = A (T (x ⊗ₜ[ℂ] y))
    rw [hT, hT, Bialgebra.comul_mul, hd, mul_assoc, Finset.sum_mul]
    simp only [A, LinearMap.sum_apply, hm]
  have heq' : A = T.toLinearMap ∘ₗ (B ∘ₗ T.symm.toLinearMap) := by
    rw [← LinearMap.comp_assoc, heq, LinearMap.comp_assoc, T.comp_symm, LinearMap.comp_id]
  have htr : LinearMap.trace ℂ (K ⊗[ℂ] K) A = LinearMap.trace ℂ (K ⊗[ℂ] K) B := by
    rw [heq', LinearMap.trace_comp_comm', LinearMap.comp_assoc, T.symm_comp, LinearMap.comp_id]
  simp only [A, B, map_sum, LinearMap.trace_tensorProduct', LinearMap.trace_id] at htr
  exact htr

lemma magic_trace_rank (p : K) (hp : p * p = p) :
    LinearMap.trace ℂ K (LinearMap.mul ℂ K p) =
      ↑(Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K p))) := by
  let f := LinearMap.mul ℂ K p
  have h : f.rangeRestrict ∘ₗ f.range.subtype = LinearMap.id := by
    ext x
    obtain ⟨x, y, rfl⟩ := x
    change p * (p * y) = p * y
    rw [← mul_assoc, hp]
  change LinearMap.trace ℂ K (f.range.subtype ∘ₗ f.rangeRestrict) = _
  rw [LinearMap.trace_comp_comm', h, LinearMap.trace_id]

-- For connected support, equality at a column maximum forces the entire
-- column to be constant. This gives the regular rank form of the index
-- identity (compare Palcoux, hexagon:2612.00061v2, Theorem A).
lemma magic_balanced
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (hcs : ∀ j, ∑ i, u i j = 1)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (hn : ∀ i j, u i j ≠ 0) (i j : Fin n) :
    Module.finrank ℂ K =
      n * Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u i j))) := by
  let R := fun a b => Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u a b)))
  let D := Module.finrank ℂ K
  let t := LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K
  have ht (a b : Fin n) : t (u a b) = (R a b : ℂ) := magic_trace_rank _ (hp a b).2
  have h1 : t 1 = (D : ℂ) := by
    have h : LinearMap.mul ℂ K 1 = LinearMap.id := by ext; simp
    rw [show t 1 = LinearMap.trace ℂ K (LinearMap.mul ℂ K 1) from rfl, h, LinearMap.trace_id]
  have hpos (a b : Fin n) : 0 < R a b := by
    apply Module.finrank_pos_iff.mpr
    let x : LinearMap.range (LinearMap.mul ℂ K (u a b)) := ⟨u a b, 1, mul_one _⟩
    exact ⟨x, 0, fun h => hn a b (congrArg Subtype.val h)⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => R k j)
    ⟨i, Finset.mem_univ _⟩
  have hr : ∑ k, R l k = D := by
    have h := congrArg t (hrs l)
    simp only [map_sum, ht, h1] at h
    exact_mod_cast h
  have hc : ∑ k, R k j = D := by
    have h := congrArg t (hcs j)
    simp only [map_sum, ht, h1] at h
    exact_mod_cast h
  have he : ∑ k, R l k * R k j = R l j * D := by
    have h : ∑ k, t (u l k) * t (u k j) = t (u l j) * (D : ℂ) := magic_trace_equation u hd l j
    simp only [ht] at h
    exact_mod_cast h
  have hsum : ∑ k, R l k * R k j = ∑ k, R l k * R l j := by
    rw [he, ← Finset.sum_mul, hr, mul_comm]
  have hconst (k : Fin n) : R k j = R l j := by
    apply Nat.eq_of_mul_eq_mul_left (hpos l k)
    exact (Finset.sum_eq_sum_iff_of_le (fun k hk => Nat.mul_le_mul_left (R l k) (hl k hk))).mp
      hsum k (Finset.mem_univ _)
  change D = n * R i j
  rw [← hc]
  simp [hconst]

-- A nonzero row of the image of p makes pK surject onto the row space.
-- At equal dimension this is injective, forcing the counit of p to vanish.
lemma matrix_row_bound {d q : ℕ} (hq : 2 ≤ q) (p : K)
    (hrank : Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K p)) = q)
    (f : K →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hf : Function.Surjective f) (hne : f p ≠ 0) :
    d ≤ q ∧ (d = q → Coalgebra.counit (R := ℂ) p = 0) := by
  have hex : ∃ a b, f p a b ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨a,b,hab⟩ := hex
  let S := LinearMap.range (LinearMap.mul ℂ K p)
  let g : S →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x => f x.val a
      map_add' := by intro x y; simp; rfl
      map_smul' := by intro c x; simp; rfl }
  have hsurj : Function.Surjective g := by
    intro r
    obtain ⟨x,hx⟩ := hf (Matrix.of fun i j => if i = b then r j / f p a b else 0)
    refine ⟨⟨p*x, x, rfl⟩, ?_⟩
    funext j
    change f (p*x) a j = r j
    rw [map_mul, hx, Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [hab, mul_div_cancel₀]
    · intro i _ hi
      simp [hi]
    · simp
  have hdim : Module.finrank ℂ (Fin d → ℂ) = d := by rw [Module.finrank_pi, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [← hdim, ← hrank]
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  · intro hd
    have hinj : Function.Injective g :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hrank.trans (hd.symm.trans hdim.symm))).mpr hsurj
    obtain ⟨z,hz,he⟩ := matrix_counit_kernel (hd.symm ▸ hq) f hf
    have hzero : (⟨p*z, z, rfl⟩ : S) = 0 := by
      apply hinj
      rw [map_zero]
      change f (p*z) a = 0
      rw [map_mul, hz, mul_zero]
      rfl
    have h : p*z = 0 := congrArg Subtype.val hzero
    simpa only [Bialgebra.counit_mul, he, mul_one, map_zero] using
      congrArg (Coalgebra.counit (R := ℂ) (A := K)) h

lemma magic_degree_bound {q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (he : ∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hrank : ∀ i j, Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u i j))) = q) :
    (∀ d (f : K →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ), Function.Surjective f →
      d ≤ q ∧ (d = q → ∀ i, f (u i i) = 0)) := by
  intro d f hf
  constructor
  · by_cases hd : d = 0
    · omega
    let i : Fin n := ⟨0,hn⟩
    have hnz : ∃ j, f (u i j) ≠ 0 := by
      by_contra! h
      have h1 := congrArg f (hrs i)
      rw [map_sum, map_one] at h1
      let a : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      have h2 := congrArg (fun M => M a a) h1
      simp [h] at h2
    obtain ⟨j, hj⟩ := hnz
    exact (matrix_row_bound hq _ (hrank i j) f hf hj).1
  · intro hd i
    by_contra h
    have heq := (matrix_row_bound hq _ (hrank i i) f hf h).2 hd
    simp [he] at heq

-- A Hopf quotient inherits the action, possibly with smaller orbits.
lemma magic_image {L : Type} [HopfCStarAlgebra L] [FiniteDimensional ℂ L]
    (h : IsQuantumPermGroup K) (f : K →⋆ₐ[ℂ] L) (hf : Function.Surjective f)
    (hΔ : ∀ x, TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) (f x))
    (hε : ∀ x, Coalgebra.counit (R := ℂ) x = Coalgebra.counit (R := ℂ) (f x))
    (hS : ∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) :
    IsQuantumPermGroup L := by
  obtain ⟨m,hm,v,hp,hr,hc,hrs,hcs,hd,he,hs,hg⟩ := h
  let w := v.map f
  have hw (i j) : w i j = f (v i j) := rfl
  refine ⟨m,hm,w,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [hw, ← map_star, ← map_mul, (hp i j).1, (hp i j).2]
    exact ⟨rfl,rfl⟩
  · intro i j k hjk
    rw [hw, hw, ← map_mul, hr i j k hjk, map_zero]
  · intro i j k hik
    rw [hw, hw, ← map_mul, hc i j k hik, map_zero]
  · intro i
    simp only [hw, ← map_sum, hrs, map_one]
  · intro j
    simp only [hw, ← map_sum, hcs, map_one]
  · intro i j
    rw [hw, ← hΔ, hd, map_sum]
    exact Finset.sum_congr rfl fun k _ => TensorProduct.map_tmul _ _ _ _
  · intro i j
    rw [hw, ← hε, he]
  · intro i j
    rw [hw, hw, ← hS, hs]
  · have him : Set.range (Function.uncurry w) = f.toAlgHom '' Set.range (Function.uncurry v) :=
      Set.range_comp f.toAlgHom _
    rw [him, ← AlgHom.map_adjoin, hg]
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x, Algebra.mem_top, rfl⟩

-- Restriction to a stable star subalgebra. Verify coassociativity after
-- the injective map into the ambient tensor cube, and the antipode
-- identities after the inclusion into the ambient algebra.
set_option maxHeartbeats 1400000 in
lemma magic_restrict (B : StarSubalgebra ℂ K)
    (hd : ∀ x : B, Coalgebra.comul (R := ℂ) (x : K) ∈
      (Algebra.TensorProduct.map B.toSubalgebra.val B.toSubalgebra.val).range)
    (hs : ∀ x : B, HopfAlgebra.antipode ℂ (x : K) ∈ B) :
    ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →⋆ₐ[ℂ] K),
      Function.Injective f ∧ f.toAlgHom.range = B.toSubalgebra ∧
      (∀ x, TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) (f x)) ∧
      (∀ x, Coalgebra.counit (R := ℂ) x = Coalgebra.counit (R := ℂ) (f x)) ∧
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) := by
  let f : B →ₐ[ℂ] K := B.toSubalgebra.val
  let l := f.toLinearMap
  let g := Algebra.TensorProduct.map f f
  have hi : Function.Injective l := Subtype.val_injective
  have h2 : Function.Injective g := TensorProduct.map_injective_of_flat_flat l l hi hi
  let d := (AlgEquiv.ofInjective g h2).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom ℂ K).comp f).codRestrict g.range hd)
  let e := (Coalgebra.counit (R := ℂ) (A := K)) ∘ₗ l
  have hmap (x : B) :
      TensorProduct.map l l (d x) = Coalgebra.comul (R := ℂ) (x : K) := by
    exact congrArg Subtype.val ((AlgEquiv.ofInjective g h2).apply_symm_apply
      (⟨Coalgebra.comul (R := ℂ) (x : K), hd x⟩ : g.range))
  have ha : (TensorProduct.assoc ℂ B B B).toLinearMap ∘ₗ d.toLinearMap.rTensor B ∘ₗ d.toLinearMap =
      d.toLinearMap.lTensor B ∘ₗ d.toLinearMap := by
    let L := TensorProduct.map l (TensorProduct.map l l)
    have hl : Function.Injective L := TensorProduct.map_injective_of_flat_flat _ _ hi h2
    have hL : L ∘ₗ (TensorProduct.assoc ℂ B B B).toLinearMap ∘ₗ d.toLinearMap.rTensor B =
        (TensorProduct.assoc ℂ K K K).toLinearMap ∘ₗ
        (Coalgebra.comul (R := ℂ) (A := K)).rTensor K ∘ₗ TensorProduct.map l l := by
      apply TensorProduct.ext'
      intro x y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        show Coalgebra.comul (R := ℂ) (l x) = TensorProduct.map l l (d.toLinearMap x) from (hmap x).symm]
      induction d.toLinearMap x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
      | tmul u v => rfl
    have hR : L ∘ₗ d.toLinearMap.lTensor B =
        (Coalgebra.comul (R := ℂ) (A := K)).lTensor K ∘ₗ TensorProduct.map l l := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, L, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, hmap]
      rfl
    ext x
    apply hl
    change (L ∘ₗ (TensorProduct.assoc ℂ B B B).toLinearMap ∘ₗ d.toLinearMap.rTensor B) (d x) =
      (L ∘ₗ d.toLinearMap.lTensor B) (d x)
    rw [hL, hR]
    simp only [LinearMap.comp_apply, hmap, LinearEquiv.coe_coe, Coalgebra.coassoc_apply]
  have hr : e.rTensor B ∘ₗ d.toLinearMap = (TensorProduct.mk ℂ ℂ B) 1 := by
    let R := TensorProduct.map (LinearMap.id (R := ℂ) (M := ℂ)) l
    have hR : R ∘ₗ e.rTensor B =
        (Coalgebra.counit (R := ℂ) (A := K)).rTensor K ∘ₗ TensorProduct.map l l := by
      apply TensorProduct.ext'
      intro x y
      rfl
    ext x
    apply TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := ℂ) (M := ℂ)) l
      Function.injective_id hi
    change (R ∘ₗ e.rTensor B) (d x) = (1 : ℂ) ⊗ₜ[ℂ] (x : K)
    rw [hR, LinearMap.comp_apply, hmap, Coalgebra.rTensor_counit_comul]
  have hl : e.lTensor B ∘ₗ d.toLinearMap = (TensorProduct.mk ℂ B ℂ).flip 1 := by
    let L := TensorProduct.map l (LinearMap.id (R := ℂ) (M := ℂ))
    have hL : L ∘ₗ e.lTensor B =
        (Coalgebra.counit (R := ℂ) (A := K)).lTensor K ∘ₗ TensorProduct.map l l := by
      apply TensorProduct.ext'
      intro x y
      rfl
    ext x
    apply TensorProduct.map_injective_of_flat_flat l (LinearMap.id (R := ℂ) (M := ℂ))
      hi Function.injective_id
    change (L ∘ₗ e.lTensor B) (d x) = (x : K) ⊗ₜ[ℂ] (1 : ℂ)
    rw [hL, LinearMap.comp_apply, hmap, Coalgebra.lTensor_counit_comul]
  let : FiniteDimensional ℂ B := FiniteDimensional.of_injective l hi
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let : CStarAlgebra B := { }
  let : Coalgebra ℂ B :=
    { comul := d.toLinearMap
      counit := e
      coassoc := ha
      rTensor_counit_comp_comul := hr
      lTensor_counit_comp_comul := hl }
  let s := ((HopfAlgebra.antipode ℂ (A := K)) ∘ₗ l).codRestrict B.toSubalgebra.toSubmodule hs
  let : HopfCStarAlgebra B :=
    { counit_one := Bialgebra.counit_one (R := ℂ) (A := K)
      mul_compr₂_counit := by
        ext x y
        exact Bialgebra.counit_mul (R := ℂ) (x : K) (y : K)
      comul_one := map_one d
      mul_compr₂_comul := by
        ext x y
        exact map_mul d x y
      antipode := s
      mul_antipode_rTensor_comul := by
        have h : l ∘ₗ LinearMap.mul' ℂ B ∘ₗ s.rTensor B =
            LinearMap.mul' ℂ K ∘ₗ (HopfAlgebra.antipode ℂ (A := K)).rTensor K ∘ₗ
              TensorProduct.map l l := by
          apply TensorProduct.ext'
          intro x y
          rfl
        ext x
        change (l ∘ₗ LinearMap.mul' ℂ B ∘ₗ s.rTensor B) (d x) =
          algebraMap ℂ K (Coalgebra.counit (R := ℂ) (x : K))
        rw [h, LinearMap.comp_apply, LinearMap.comp_apply, hmap,
          HopfAlgebra.mul_antipode_rTensor_comul_apply]
      mul_antipode_lTensor_comul := by
        have h : l ∘ₗ LinearMap.mul' ℂ B ∘ₗ s.lTensor B =
            LinearMap.mul' ℂ K ∘ₗ (HopfAlgebra.antipode ℂ (A := K)).lTensor K ∘ₗ
              TensorProduct.map l l := by
          apply TensorProduct.ext'
          intro x y
          rfl
        ext x
        change (l ∘ₗ LinearMap.mul' ℂ B ∘ₗ s.lTensor B) (d x) =
          algebraMap ℂ K (Coalgebra.counit (R := ℂ) (x : K))
        rw [h, LinearMap.comp_apply, LinearMap.comp_apply, hmap,
          HopfAlgebra.mul_antipode_lTensor_comul_apply]
      comul_star := by
        intro x
        have h (z : B ⊗[ℂ] B) : TensorProduct.map l l (star z) = star (TensorProduct.map l l z) := by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => rw [star_add, map_add, map_add, star_add, hu, hv]
          | tmul u v => rfl
        apply h2
        change TensorProduct.map l l (d (star x)) = TensorProduct.map l l (star (d x))
        rw [hmap, h, hmap]
        exact HopfCStarAlgebra.comul_star (x : K)
      counit_star := fun x => HopfCStarAlgebra.counit_star (x : K) }
  refine ⟨B, inferInstance, inferInstance, B.subtype, hi, ?_, hmap, fun _ => rfl, fun _ => rfl⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

-- The magic relations imply the required stability on the generators.
lemma magic_subalgebra
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (hs : ∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i) :
    ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →⋆ₐ[ℂ] K),
      Function.Injective f ∧ f.toAlgHom.range = Algebra.adjoin ℂ (Set.range (Function.uncurry u)) ∧
      (∀ x, TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) (f x)) ∧
      (∀ x, Coalgebra.counit (R := ℂ) x = Coalgebra.counit (R := ℂ) (f x)) ∧
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) := by
  let C := Algebra.adjoin ℂ (Set.range (Function.uncurry u))
  have hm (i j) : u i j ∈ C := Algebra.subset_adjoin (Set.mem_range_self (f := Function.uncurry u) (i,j))
  have hstar {x : K} (hx : x ∈ C) : star x ∈ C := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i,j⟩, rfl⟩ := hx
      change star (u i j) ∈ C
      rw [(hp i j).1]
      exact hm i j
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      exact C.smul_mem C.one_mem _
    | add _ _ _ _ hx hy => rw [star_add]; exact C.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [star_mul]; exact C.mul_mem hy hx
  let B : StarSubalgebra ℂ K := ⟨C, hstar⟩
  apply magic_restrict B
  · intro x
    let g := Algebra.TensorProduct.map B.toSubalgebra.val B.toSubalgebra.val
    change (Bialgebra.comulAlgHom ℂ K) x.val ∈ g.range
    suffices C ≤ g.range.comap (Bialgebra.comulAlgHom ℂ K) from this x.property
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change Coalgebra.comul (R := ℂ) (u i j) ∈ g.range
    rw [hd]
    apply Subalgebra.sum_mem
    intro k _
    exact ⟨(⟨u i k, hm i k⟩ : B) ⊗ₜ[ℂ] (⟨u k j, hm k j⟩ : B), rfl⟩
  · rintro ⟨x,hx⟩
    change x ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry u)) at hx
    change HopfAlgebra.antipode ℂ x ∈ C
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i,j⟩, rfl⟩ := hx
      change HopfAlgebra.antipode ℂ (u i j) ∈ C
      rw [hs]
      exact hm j i
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
      exact C.smul_mem C.one_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [HopfAlgebra.antipode_mul_antidistrib]; exact C.mul_mem hy hx

-- Lift the matrix to its own coefficient algebra and prove it generates.
set_option maxHeartbeats 800000 in
lemma magic_lift (hn : 0 < n)
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hc : ∀ i j k, i ≠ k → u i j * u k j = 0)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (hcs : ∀ j, ∑ i, u i j = 1)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (he : ∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hs : ∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i)
    (hproper : Algebra.adjoin ℂ (Set.range (Function.uncurry u)) ≠ ⊤) :
    ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →⋆ₐ[ℂ] K),
      Module.finrank ℂ A < Module.finrank ℂ K ∧ IsQuantumPermGroup A ∧
      Function.Injective f ∧ f.toAlgHom.range = Algebra.adjoin ℂ (Set.range (Function.uncurry u)) ∧
      (∀ x, TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) (f x)) ∧
      (∀ x, Coalgebra.counit (R := ℂ) x = Coalgebra.counit (R := ℂ) (f x)) ∧
      (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) := by
  obtain ⟨A, hA, hF, f, hi, hgen, hΔ, hε, hS⟩ := magic_subalgebra u hp hd hs
  let l := f.toAlgHom.toLinearMap
  have hi' : Function.Injective l := hi
  have hlt : Module.finrank ℂ A < Module.finrank ℂ K := by
    rw [← LinearMap.finrank_range_of_inj hi']
    apply Submodule.finrank_lt
    intro h
    apply hproper
    rw [← hgen]
    apply top_unique
    intro x _
    change x ∈ LinearMap.range l
    rw [h]
    exact Submodule.mem_top
  refine ⟨A, hA, hF, f, hlt, ?_, hi, hgen, hΔ, hε, hS⟩
  have hm (i j) : ∃ a, f a = u i j := by
    change u i j ∈ f.toAlgHom.range
    rw [hgen]
    exact Algebra.subset_adjoin (Set.mem_range_self (f := Function.uncurry u) (i,j))
  choose a ha using hm
  let v := Matrix.of a
  have hv (i j) : f (v i j) = u i j := ha i j
  refine ⟨n, hn, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · apply hi
      rw [map_star, hv, (hp i j).1]
    · apply hi
      rw [map_mul, hv, (hp i j).2]
  · intro i j k h
    apply hi
    rw [map_mul, hv, hv, hr i j k h, map_zero]
  · intro i j k h
    apply hi
    rw [map_mul, hv, hv, hc i j k h, map_zero]
  · intro i
    apply hi
    simp only [map_sum, hv, hrs, map_one]
  · intro j
    apply hi
    simp only [map_sum, hv, hcs, map_one]
  · intro i j
    apply TensorProduct.map_injective_of_flat_flat l l hi' hi'
    have hv' (i j) : l (v i j) = u i j := hv i j
    rw [show TensorProduct.map l l (Coalgebra.comul (R := ℂ) (v i j)) =
        Coalgebra.comul (R := ℂ) (f (v i j)) from hΔ _, hv, hd]
    simp only [map_sum, TensorProduct.map_tmul, hv']
  · intro i j
    rw [hε, hv, he]
  · intro i j
    apply hi
    rw [hS, hv, hv, hs]
  · apply Subalgebra.map_injective (f := f.toAlgHom) hi
    have him : f.toAlgHom '' Set.range (Function.uncurry v) = Set.range (Function.uncurry u) := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨i,j⟩, rfl⟩, rfl⟩
        exact ⟨(i,j), (hv i j).symm⟩
      · rintro ⟨⟨i,j⟩, rfl⟩
        exact ⟨_, ⟨(i,j), rfl⟩, hv i j⟩
    rw [AlgHom.map_adjoin, him, ← hgen]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, Algebra.mem_top, rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩

lemma magic_proper (hn : 0 < n)
    (hp : ∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j)
    (hr : ∀ i j k, j ≠ k → u i j * u i k = 0)
    (hc : ∀ i j k, i ≠ k → u i j * u k j = 0)
    (hrs : ∀ i, ∑ j, u i j = 1)
    (hcs : ∀ j, ∑ i, u i j = 1)
    (hd : ∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j)
    (he : ∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hs : ∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i)
    (hproper : Algebra.adjoin ℂ (Set.range (Function.uncurry u)) ≠ ⊤) :
    let P := fun S : Subalgebra ℂ K =>
      ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →ₐc[ℂ] K),
        Module.finrank ℂ A < Module.finrank ℂ K ∧ IsQuantumPermGroup A ∧
        Function.Injective f ∧ f.toAlgHom.range = S ∧ ∀ x, f (star x) = star (f x)
    P (Algebra.adjoin ℂ (Set.range (Function.uncurry u))) := by
  obtain ⟨A, hA, hF, f, hlt, hQ, hi, hgen, hΔ, hε, -⟩ :=
    magic_lift u hn hp hr hc hrs hcs hd he hs hproper
  let g : A →ₐc[ℂ] K :=
    { toLinearMap := f.toAlgHom.toLinearMap
      counit_comp := LinearMap.ext fun x => (hε x).symm
      map_comp_comul := LinearMap.ext hΔ
      map_one' := map_one f
      map_mul' := map_mul f }
  exact ⟨A, hA, hF, g, hlt, hQ, hi, hgen, map_star f⟩

-- Choose least degree. A disconnected action would be the join of two
-- proper quantum permutation algebras, since neither block can be faithful.
set_option maxHeartbeats 800000 in
lemma magic_connected (h : IsQuantumPermGroup K) :
    let P := fun S : Subalgebra ℂ K =>
      ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →ₐc[ℂ] K),
        Module.finrank ℂ A < Module.finrank ℂ K ∧ IsQuantumPermGroup A ∧
        Function.Injective f ∧ f.toAlgHom.range = S ∧ ∀ x, f (star x) = star (f x)
    (∀ S T, P S → P T → S ⊔ T ≠ ⊤) →
    ∃ (m : ℕ) (_ : 0 < m) (v : Matrix (Fin m) (Fin m) K),
      (∀ i j, v i j ≠ 0) ∧
    (∀ i j, star (v i j) = v i j ∧ v i j * v i j = v i j) ∧
    (∀ i j k, j ≠ k → v i j * v i k = 0) ∧
    (∀ i j k, i ≠ k → v i j * v k j = 0) ∧
    (∀ i, ∑ j, v i j = 1) ∧
    (∀ j, ∑ i, v i j = 1) ∧
    (∀ i j, Coalgebra.comul (R := ℂ) (v i j) = ∑ k, v i k ⊗ₜ[ℂ] v k j) ∧
    (∀ i j, Coalgebra.counit (R := ℂ) (v i j) = if i = j then 1 else 0) ∧
    (∀ i j, HopfAlgebra.antipode ℂ (v i j) = v j i) ∧
    Algebra.adjoin ℂ (Set.range (Function.uncurry v)) = ⊤ := by
  intro P hjoin
  let Q := fun n : ℕ => ∃ (_ : 0 < n) (u : Matrix (Fin n) (Fin n) K),
    (∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j) ∧
    (∀ i j k, j ≠ k → u i j * u i k = 0) ∧
    (∀ i j k, i ≠ k → u i j * u k j = 0) ∧
    (∀ i, ∑ j, u i j = 1) ∧
    (∀ j, ∑ i, u i j = 1) ∧
    (∀ i j, Coalgebra.comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j) ∧
    (∀ i j, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0) ∧
    (∀ i j, HopfAlgebra.antipode ℂ (u i j) = u j i) ∧
    Algebra.adjoin ℂ (Set.range (Function.uncurry u)) = ⊤
  classical
  have hex : ∃ n, Q n := h
  let m := Nat.find hex
  obtain ⟨hm, v, hp, hr, hc, hrs, hcs, hd, he, hs, hg⟩ := Nat.find_spec hex
  refine ⟨m, hm, v, ?_, hp, hr, hc, hrs, hcs, hd, he, hs, hg⟩
  by_contra hz
  obtain ⟨a,b,e,f,ha,ham,hb,hbm,h1,h2,-,hcover⟩ :=
    magic_partition v (magic_support v hp hr hd he hs) hz
  have hblock (r : ℕ) (k : Fin r ↪ Fin m) (hpos : 0 < r) (hlt : r < m)
      (hk : ∀ i j, v (k i) j ≠ 0 → j ∈ Set.range k) :
      P (Algebra.adjoin ℂ (Set.range (Function.uncurry (v.submatrix k k)))) := by
    obtain ⟨p',r',c',rs',cs',d',e',s'⟩ := magic_block v hp hr hc hrs hcs hd he hs k hk
    apply magic_proper (v.submatrix k k) hpos p' r' c' rs' cs' d' e' s'
    intro hgen
    exact (Nat.not_le.mpr hlt) (Nat.find_min' hex
      ⟨hpos, v.submatrix k k, p',r',c',rs',cs',d',e',s',hgen⟩)
  exact hjoin _ _ (hblock a e ha ham h1) (hblock b f hb hbm h2)
    (magic_join v hg e f h1 h2 hcover)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_375041.main := by
  intro h₁ h₂ h₃ h₄
  classical
  suffices h : ∀ d : ℕ, ∀ (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K],
      Module.finrank ℂ K = d → IsQuantumPermGroup K →
      IsWeaklyGroupTheoretical (FinComod K) by
    intro K inst fin
    exact h _ K rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K inst fin hdim hK
    have hquot :
      (∀ (L : Type) [HopfCStarAlgebra L] [FiniteDimensional ℂ L] (f : K →ₐc[ℂ] L),
        Function.Surjective f → Module.finrank ℂ L < Module.finrank ℂ K →
        (∀ x, f (star x) = star (f x)) →
        (∀ x, f (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (f x)) →
        IsWeaklyGroupTheoretical (FinComod L)) := by
      intro L hL fL f hf hlt hstar hS
      let g : K →⋆ₐ[ℂ] L := ⟨f.toAlgHom, hstar⟩
      exact ih _ (hlt.trans_eq hdim) L rfl
        (magic_image hK g hf (CoalgHomClass.map_comp_comul_apply f)
          (fun x => (CoalgHomClass.counit_comp_apply f x).symm) hS)
    by_cases hcom : ∀ x y : K, x * y = y * x
    · exact h₁ K hK hquot (.inl hcom)
    by_cases hcent : (∃ (B : Type) (_ : HopfCStarAlgebra B) (_ : FiniteDimensional ℂ B) (f : B →ₐc[ℂ] K),
      1 < Module.finrank ℂ B ∧ Function.Injective f ∧
      (∀ x, f (star x) = star (f x)) ∧ ∀ x y, f x * y = y * f x)
    · exact h₁ K hK hquot (.inr hcent)
    let P := fun S : Subalgebra ℂ K =>
      ∃ (A : Type) (_ : HopfCStarAlgebra A) (_ : FiniteDimensional ℂ A) (f : A →ₐc[ℂ] K),
        Module.finrank ℂ A < Module.finrank ℂ K ∧ IsQuantumPermGroup A ∧
        Function.Injective f ∧ f.toAlgHom.range = S ∧ ∀ x, f (star x) = star (f x)
    by_cases hj : ∀ S T, P S → P T → S ⊔ T ≠ ⊤
    · obtain ⟨n, hn, u, hne, hp, hr, hc, hrs, hcs, hd, he, hs, hg⟩ :=
        magic_connected hK hj
      have hn4 : 4 ≤ n := by
        by_contra! h
        exact hcom (magic_small u hr hc hrs hcs hg (by omega))
      let i : Fin n := ⟨0, hn⟩
      let q := Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u i i)))
      have heq : Module.finrank ℂ K = n * q :=
        magic_balanced u hp hrs hcs hd hne i i
      have hq : 2 ≤ q := by
        have hpos : 0 < Module.finrank ℂ K := by
          have : Nontrivial K := ⟨u i i, 0, hne i i⟩
          exact Module.finrank_pos
        by_contra! h
        rcases (show q = 0 ∨ q = 1 by omega) with h0|h1
        · rw [heq, h0, mul_zero] at hpos
          exact (Nat.lt_irrefl _) hpos
        · rw [h1, mul_one] at heq
          exact hcom (magic_classical u hn hp hr hne heq.symm)
      have hbal (a b) : Module.finrank ℂ (LinearMap.range (LinearMap.mul ℂ K (u a b))) = q :=
        Nat.eq_of_mul_eq_mul_left hn ((magic_balanced u hp hrs hcs hd hne a b).symm.trans heq)
      have hdeg := magic_degree_bound u hq hn hrs he hbal
      rcases Nat.lt_or_ge q 8 with hlow | hhigh
      · exact h₃ K hcom n q u hn4 hq heq hne hbal hdeg hp hr hc hrs hcs hd he hs hg (by omega)
      · exact h₄ K hj hquot hcent hcom n q u hn4 hhigh heq hne hbal hdeg hp hr hc hrs hcs hd he hs hg
    · push Not at hj
      obtain ⟨S,T,⟨A,aA,fA,f,al,aq,ai,ar,astar⟩,⟨B,aB,fB,g,bl,bq,bi,br,bstar⟩,hst⟩ := hj
      exact h₂ K hK hquot hcom hcent S T
        ⟨A,aA,fA,f,al,aq,ih _ (al.trans_eq hdim) A rfl aq,ai,ar,astar⟩
        ⟨B,aB,fB,g,bl,bq,ih _ (bl.trans_eq hdim) B rfl bq,bi,br,bstar⟩ hst

end OMA.R_mo_375041_R1
