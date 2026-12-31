import OMAStatements.S_mo_477448
import Mathlib

/-!
Right translations preserve the finite-dimensional span of the translated coordinates.
The upper central series forces every irreducible polynomial representation to be trivial,
so a basis adapted to a filtration by trivial quotients gives upper unitriangular matrices.
Evaluating a translated coordinate at the group identity is a linear function of the matrix entries.
-/

open scoped Polynomial commutatorElement
open MvPolynomial Module

namespace OMA.Mo477448

private def Affine (n : ℕ) := Fin n → ℝ

private def IsPoly {n : ℕ} (f : Affine n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, ∀ (x : Affine n), eval x p = f x

private lemma isPoly_const {n : ℕ} (r : ℝ) : IsPoly (n := n) (fun _ => r) :=
  ⟨C r, fun _ => eval_C _⟩

private lemma isPoly_add {n : ℕ} {f g : Affine n → ℝ}
    (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by rw [map_add, hp, hq]⟩

private lemma isPoly_smul {n : ℕ} {f : Affine n → ℝ}
    (r : ℝ) (hf : IsPoly f) : IsPoly (fun x => r * f x) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨C r * p, fun x => ?_⟩
  rw [map_mul, hp x, show eval x (C r) = r from eval_C r]

private lemma isPoly_subst {n : ℕ} {ι : Type*} (p : MvPolynomial ι ℝ)
    (f : Affine n → ι → ℝ) (hf : ∀ i, IsPoly (fun x => f x i)) :
    IsPoly (fun x => eval (f x) p) := by
  choose q hq using hf
  refine ⟨aeval q p, fun x => ?_⟩
  change aeval x (aeval q p) = aeval (f x) p
  rw [comp_aeval_apply q (aeval x)]
  apply congrArg (fun y => aeval y p)
  funext i
  exact hq i x

private lemma isPoly_comp {n : ℕ} {f : Affine n → ℝ}
    (hf : IsPoly f) (g : Affine n → Affine n)
    (hg : ∀ i, IsPoly (fun x => g x i)) : IsPoly (f ∘ g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := isPoly_subst p g hg
  exact ⟨q, fun x => (hq x).trans (hp (g x))⟩

private lemma isPoly_line {n : ℕ} {f : Affine n → ℝ} (hf : IsPoly f)
    (a b : Fin n → ℝ) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (fun i => a i + t * (b i - a i)) := by
  obtain ⟨p, hp⟩ := hf
  let q (i : Fin n) : ℝ[X] := Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  refine ⟨aeval q p, fun t => ?_⟩
  refine Eq.trans ?_ (hp (fun i => a i + t * (b i - a i)))
  change Polynomial.aeval t (aeval q p) = aeval (fun i => a i + t * (b i - a i)) p
  rw [comp_aeval_apply q (Polynomial.aeval t)]
  simp [q]

section PolynomialAlgebra

variable {E : Type*} [Ring E] [Algebra ℝ E]

private noncomputable def evalCentral (t : ℝ) : E[X] →+* E :=
  Polynomial.eval₂RingHom' (RingHom.id E) (algebraMap ℝ E t)
    (fun a => (Algebra.commute_algebraMap_left t a).symm)

private lemma evalCentral_sum (P : E[X]) {N : ℕ} (hN : P.natDegree < N) (t : ℝ) :
    evalCentral t P = ∑ k ∈ Finset.range N, t ^ k • P.coeff k := by
  change Polynomial.eval₂ (RingHom.id E) _ P = _
  rw [Polynomial.eval₂_eq_sum_range' _ hN]
  simp only [RingHom.id_apply, Algebra.smul_def, map_pow]
  exact Finset.sum_congr rfl fun k _ => (Algebra.commute_algebraMap_left _ _).pow_left _ |>.eq.symm

omit [Algebra ℝ E] in
private lemma coeff_sum_monomial_range (c : ℕ → E) (N k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (c j)).coeff k =
      if k < N then c k else 0 := by
  classical
  simp [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

private lemma linear_coeff_eq_zero (P : E[X]) (l : E →ₗ[ℝ] ℝ)
    (h : ∀ t : ℝ, l (evalCentral t P) = 0) : ∀ k, l (P.coeff k) = 0 := by
  let N := P.natDegree + 1
  let q : ℝ[X] := ∑ j ∈ Finset.range N, Polynomial.monomial j (l (P.coeff j))
  have hq : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    convert (Set.infinite_univ : (Set.univ : Set ℝ).Infinite) using 1
    ext t
    have hh := h t
    rw [evalCentral_sum P (N := N) (by exact Nat.lt_succ_self _) t] at hh
    simpa [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm, smul_eq_mul] using hh
  intro k
  by_cases hk : k < N
  · have hh := congrArg (fun q : ℝ[X] => q.coeff k) hq
    change q.coeff k = (0 : ℝ[X]).coeff k at hh
    rw [Polynomial.coeff_zero, show q.coeff k = _ from coeff_sum_monomial_range _ _ _ , if_pos hk] at hh
    exact hh
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k), map_zero]

end PolynomialAlgebra

section Representation

variable {n : ℕ} {V : Type} [Group (Affine n)] [AddCommGroup V] [Module ℝ V]

private def PolyRep (ρ : Representation ℝ (Affine n) V) : Prop :=
  ∀ (v : V) (l : V →ₗ[ℝ] ℝ), IsPoly (fun x => l (ρ x v))

private noncomputable def endCoord {d : ℕ} (b : Basis (Fin d) ℝ V)
    (i j : Fin d) : Module.End ℝ V →ₗ[ℝ] ℝ :=
  (b.coord i).comp (LinearMap.applyₗ (R := ℝ) (b j))

private lemma endCoord_injective {d : ℕ} (b : Basis (Fin d) ℝ V) {A B : Module.End ℝ V}
    (h : ∀ i j, endCoord b i j A = endCoord b i j B) : A = B := by
  apply b.ext
  intro j
  apply b.equivFun.injective
  funext i
  exact h i j

private lemma endPoly_of_entries {d : ℕ} (b : Basis (Fin d) ℝ V) (f : ℝ → Module.End ℝ V)
    (h : ∀ i j, ∃ p : ℝ[X], ∀ t, p.eval t = endCoord b i j (f t)) :
    ∃ p : (Module.End ℝ V)[X], ∀ t, evalCentral t p = f t := by
  classical
  choose q hq using h
  let N := (Finset.univ : Finset (Fin d × Fin d)).sup (fun ij => (q ij.1 ij.2).natDegree) + 1
  have hN (i j : Fin d) : (q i j).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : Fin d × Fin d => (q ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j)))
  let A (k : ℕ) : Module.End ℝ V := b.constr ℝ fun j => b.equivFun.symm fun i => (q i j).coeff k
  have hA (i j : Fin d) (k : ℕ) : endCoord b i j (A k) = (q i j).coeff k := by
    change b.equivFun (A k (b j)) i = _
    rw [show A k (b j) = b.equivFun.symm (fun i => (q i j).coeff k) from b.constr_basis ℝ _ _]
    rw [LinearEquiv.apply_symm_apply]
  let p : (Module.End ℝ V)[X] := ∑ k ∈ Finset.range N, Polynomial.monomial k (A k)
  have hp : p.natDegree < N := by
    have hpos : 0 < N := Nat.zero_lt_succ _
    suffices p.natDegree ≤ N - 1 by omega
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have : ¬ k < N := by omega
    change (∑ j ∈ Finset.range N, Polynomial.monomial j (A j)).coeff k = 0
    rw [coeff_sum_monomial_range, if_neg this]
  refine ⟨p, fun t => endCoord_injective b (fun i j => ?_)⟩
  rw [evalCentral_sum p hp, ← hq]
  rw [Polynomial.eval_eq_sum_range' (hN i j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpk : p.coeff k = A k :=
    (coeff_sum_monomial_range A N k).trans (if_pos (Finset.mem_range.mp hk))
  rw [hpk, hA, mul_comm]

private lemma endPoly_ext {d : ℕ} (b : Basis (Fin d) ℝ V) {P Q : (Module.End ℝ V)[X]}
    (h : ∀ t, evalCentral t P = evalCentral t Q) : P = Q := by
  apply Polynomial.ext
  intro k
  apply endCoord_injective b
  intro i j
  have hz : ∀ t, endCoord b i j (evalCentral t (P - Q)) = 0 := by
    intro t
    rw [map_sub, h, sub_self, map_zero]
  have hk := linear_coeff_eq_zero (P - Q) (endCoord b i j) hz k
  simpa only [Polynomial.coeff_sub, map_sub, sub_eq_zero] using hk

end Representation

open OMA.S_mo_477448

section GroupLaw

variable {n : ℕ} [law : Group (Affine n)]

private def PolyMap (f : Affine n → Affine n) : Prop := ∀ i, IsPoly (fun x => f x i)

omit law in
private lemma polyMap_id : PolyMap (id : Affine n → Affine n) :=
  fun i => ⟨X i, fun _ => eval_X i⟩

omit law in
private lemma polyMap_const (y : Affine n) : PolyMap (fun _ => y) :=
  fun i => isPoly_const (y i)

private lemma polyMap_mul (h : PolynomialGroupLaw n law) {f g : Affine n → Affine n}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun x => f x * g x) := by
  obtain ⟨p, _, hp, _⟩ := h
  intro i
  have H (j : Fin n ⊕ Fin n) : IsPoly (fun x => Sum.elim (f x) (g x) j) := by
    cases j with
    | inl j => exact hf j
    | inr j => exact hg j
  obtain ⟨q, hq⟩ := isPoly_subst (p i) _ H
  exact ⟨q, fun x => (hq x).trans (hp (f x) (g x) i)⟩

private lemma polyMap_inv (h : PolynomialGroupLaw n law) {f : Affine n → Affine n}
    (hf : PolyMap f) : PolyMap (fun x => (f x)⁻¹) := by
  obtain ⟨_, p, _, hp⟩ := h
  intro i
  obtain ⟨q, hq⟩ := isPoly_subst (p i) f hf
  exact ⟨q, fun x => (hq x).trans (hp (f x) i)⟩

private lemma polyMap_commutator (h : PolynomialGroupLaw n law) (x : Affine n) :
    PolyMap (fun y : Affine n => ⁅x, y⁆) := by
  simp only [commutatorElement_def]
  exact polyMap_mul h (polyMap_mul h (polyMap_mul h (polyMap_const x) polyMap_id)
    (polyMap_const x⁻¹)) (polyMap_inv h polyMap_id)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private def Invariant (ρ : Representation ℝ (Affine n) V) (W : Submodule ℝ V) : Prop :=
  ∀ g, W ≤ W.comap (ρ g)

private lemma commuting_injective (ρ : Representation ℝ (Affine n) V)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    {A : Module.End ℝ V} (hA : ∀ g, Commute A (ρ g)) (hne : A ≠ 0) : Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  by_contra hk
  have hi : Invariant ρ (LinearMap.ker A) := by
    intro g v hv
    change A v = 0 at hv
    change A (ρ g v) = 0
    have H := LinearMap.congr_fun (hA g).eq v
    change A (ρ g v) = ρ g (A v) at H
    rw [H, hv, map_zero]
  have ht := hs _ hi hk
  apply hne
  ext v
  have hv : v ∈ LinearMap.ker A := ht.symm ▸ Submodule.mem_top
  exact hv

/-- A polynomial curve of invertible operators in the commutant of an irreducible
representation is constant when its inverse is polynomial. -/
private lemma commuting_curve_constant [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (f g : ℝ → Module.End ℝ V) (hfg : ∀ t, f t * g t = 1)
    (hc : ∀ t x, Commute (f t) (ρ x))
    (hf : ∀ v (l : V →ₗ[ℝ] ℝ), ∃ p : ℝ[X], ∀ t, p.eval t = l (f t v))
    (hg : ∀ v (l : V →ₗ[ℝ] ℝ), ∃ p : ℝ[X], ∀ t, p.eval t = l (g t v)) :
    ∀ t, f t = f 0 := by
  let b := Module.finBasis ℝ V
  obtain ⟨P, hP⟩ := endPoly_of_entries b f (fun i j => hf (b j) (b.coord i))
  obtain ⟨Q, hQ⟩ := endPoly_of_entries b g (fun i j => hg (b j) (b.coord i))
  have hPQ : P * Q = 1 :=
    endPoly_ext b fun t => by simpa only [map_mul, map_one, hP, hQ] using hfg t
  have hcomm (x : Affine n) : Commute P (Polynomial.C (ρ x)) := by
    apply endPoly_ext b
    intro t
    change evalCentral t (P * Polynomial.C (ρ x)) = evalCentral t (Polynomial.C (ρ x) * P)
    have hC : evalCentral t (Polynomial.C (ρ x)) = ρ x := Polynomial.eval₂_C _ _
    simpa only [map_mul, hC, hP] using (hc t x).eq
  have hc' (x : Affine n) : Commute P.leadingCoeff (ρ x) := by
    have hh := congrArg (fun p : (Module.End ℝ V)[X] => p.coeff P.natDegree) (hcomm x).eq
    change _ = _
    simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree] using hh
  have hinj := commuting_injective ρ hs hc'
    (Polynomial.leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hPQ))
  have hlead : P.leadingCoeff * Q.leadingCoeff ≠ 0 := by
    intro hh
    apply Polynomial.leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hPQ)
    ext v
    apply hinj
    simpa only [Module.End.mul_apply, LinearMap.zero_apply, map_zero] using LinearMap.congr_fun hh v
  have hd := Polynomial.natDegree_mul' hlead
  rw [hPQ, Polynomial.natDegree_one] at hd
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
  intro t
  have hC (s : ℝ) : evalCentral s (Polynomial.C (P.coeff 0)) = P.coeff 0 :=
    Polynomial.eval₂_C _ _
  rw [← hP t, ← hP 0, hconst]
  exact (hC t).trans (hC 0).symm

private lemma commuting_polyMap_constant [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (h : PolynomialGroupLaw n law) {f : Affine n → Affine n} (hf : PolyMap f)
    (hc : ∀ x y, Commute (ρ (f x)) (ρ y)) (a b : Affine n) : ρ (f b) = ρ (f a) := by
  let line (t : ℝ) : Affine n := fun i => a i + t * (b i - a i)
  have hl (v : V) (l : V →ₗ[ℝ] ℝ) {k : Affine n → Affine n} (hk : PolyMap k) :
      ∃ p : ℝ[X], ∀ t, p.eval t = l (ρ (k (line t)) v) :=
    isPoly_line (isPoly_comp (hρ v l) k hk) a b
  have H := commuting_curve_constant ρ hs (fun t => ρ (f (line t)))
    (fun t => ρ (f (line t))⁻¹) (fun t => by rw [← map_mul, mul_inv_cancel, map_one])
    (fun t => hc (line t)) (fun v l => hl v l hf)
    (fun v l => hl v l (polyMap_inv h hf)) 1
  have h0 : line 0 = a := by
    funext i
    simp [line]
  have h1 : line 1 = b := by
    funext i
    simp [line]
  simpa only [h0, h1] using H

/-- At each step of the upper central series, a commutator has image in the commutant.
Varying its second argument along a line from the identity makes that image constant. -/
private lemma irreducible_trivial [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n)) : ∀ x, ρ x = 1 := by
  have hc (k : ℕ) : ∀ x ∈ Subgroup.upperCentralSeries (Affine n) k, ∀ y, Commute (ρ x) (ρ y) := by
    induction k with
    | zero =>
      intro x hx y
      have : x = 1 := by simpa only [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] using hx
      simp [this]
    | succ k ih =>
      intro x hx y
      have hm := Subgroup.mem_upperCentralSeries_succ_iff.mp hx
      have H := commuting_polyMap_constant ρ hρ hs h (polyMap_commutator h x)
        (fun z => ih _ (hm z)) 1 y
      simp only [commutatorElement_one_right, map_one] at H
      calc
        ρ x * ρ y = ρ (x * y) := (map_mul ρ _ _).symm
        _ = ρ (⁅x, y⁆ * (y * x)) := by simp [commutatorElement_def, mul_assoc]
        _ = ρ y * ρ x := by rw [map_mul, H, one_mul, map_mul]
  obtain ⟨k, hk⟩ := hn.nilpotent'
  have ht (x : Affine n) : x ∈ Subgroup.upperCentralSeries (Affine n) k := hk.symm ▸ Subgroup.mem_top x
  intro x
  simpa only [id_eq, map_one] using
    commuting_polyMap_constant ρ hρ hs h polyMap_id (fun a => hc k a (ht a)) 1 x

end GroupLaw

section Triangularization

variable {n : ℕ} [law : Group (Affine n)]
  {V : Type} [AddCommGroup V] [Module ℝ V]

private lemma polyRep_subrepresentation (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : PolyRep (ρ.subrepresentation W hW) := by
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  intro v l
  have H := hρ (v : V) (l.comp (W.projectionOnto Q hQ))
  obtain ⟨p, hp⟩ := H
  refine ⟨p, fun x => (hp x).trans ?_⟩
  exact congrArg l (W.projectionOnto_apply_left hQ ((ρ.subrepresentation W hW) x v))

private lemma polyRep_quotient (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : PolyRep (ρ.quotient W hW) := by
  intro v l
  obtain ⟨u, rfl⟩ := W.mkQ_surjective v
  exact hρ u (l.comp W.mkQ)

private lemma exists_trivial_submodule [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n)) :
    ∃ W : Submodule ℝ V, (∃ v : W, v ≠ 0) ∧ ∀ x (v : W), ρ x v = (v : V) := by
  let S : Set (Submodule ℝ V) := {W | Invariant ρ W ∧ W ≠ ⊥}
  obtain ⟨W, ⟨hW, hne⟩, hmin⟩ := IsArtinian.set_has_minimal S
    ⟨⊤, fun _ _ _ => Submodule.mem_top, top_ne_bot⟩
  obtain ⟨v, hv, hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw : (⟨v, hv⟩ : W) ≠ 0 := fun hh => hnv (congrArg Subtype.val hh)
  let : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, hw⟩⟩
  let τ := ρ.subrepresentation W hW
  have hs : ∀ U, Invariant τ U → U ≠ ⊥ → U = ⊤ := by
    intro U hU hUn
    by_contra ht
    apply hmin (U.map W.subtype)
    · refine ⟨?_, ?_⟩
      · intro x u hu
        obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.mp hu
        exact Submodule.mem_map.mpr ⟨τ x w, hU x hw', rfl⟩
      · intro hh
        apply hUn
        apply Submodule.map_injective_of_injective W.subtype_injective
        simpa using hh
    · have hlt : U.map W.subtype < (⊤ : Submodule ℝ W).map W.subtype :=
        (Submodule.map_lt_map_iff_of_injective W.subtype_injective).mpr (lt_top_iff_ne_top.mpr ht)
      simpa using hlt
  have ht := irreducible_trivial τ (polyRep_subrepresentation ρ hρ W hW) hs h hn
  exact ⟨W, ⟨⟨v, hv⟩, hw⟩, fun x u => congrArg Subtype.val (LinearMap.congr_fun (ht x) u)⟩

private lemma exists_triangular_basis (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n))
    (d : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hd : finrank ℝ V = d) (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℝ V), ∀ x i j, j ≤ i →
      b.repr (ρ x (b j)) i = if i = j then 1 else 0 := by
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hz : d = 0
    · exact ⟨0, Module.finBasisOfFinrankEq ℝ V (hd.trans hz), fun _ i => i.elim0⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (hd ▸ Nat.pos_of_ne_zero hz)
    obtain ⟨W, ⟨w, hw⟩, hfix⟩ := exists_trivial_submodule ρ hρ h hn
    have : Nontrivial W := ⟨⟨w, 0, hw⟩⟩
    have hW : Invariant ρ W := by
      intro x v hv
      change ρ x v ∈ W
      rwa [hfix x ⟨v, hv⟩]
    let τ := ρ.quotient W hW
    have hlt : finrank ℝ (V ⧸ W) < d := by
      have hh := W.finrank_quotient_add_finrank (R := ℝ)
      have hp : 0 < finrank ℝ W := Module.finrank_pos
      omega
    obtain ⟨r, c, hc⟩ := ih _ hlt rfl τ (polyRep_quotient ρ hρ W hW)
    obtain ⟨Q, hQ⟩ := W.exists_isCompl
    let a := Module.finBasis ℝ W
    let e := W.quotientEquivOfIsCompl Q hQ
    let F := W.prodEquivOfIsCompl Q hQ
    let b₀ := (a.prod (c.map e)).map F
    let b := b₀.reindex finSumFinEquiv
    have hbl (i : Fin (finrank ℝ W)) : b₀ (Sum.inl i) = (a i : V) := by
      simp [b₀, F]
    have hbr (i : Fin r) : b₀ (Sum.inr i) = (e (c i) : V) := by
      simp [b₀, F]
    have hrepr (v : V) (i : Fin r) : b₀.repr v (Sum.inr i) = c.repr (W.mkQ v) i := by
      have hv : v = ((F.symm v).1 : V) + ((F.symm v).2 : V) := by
        simpa [F] using (F.apply_symm_apply v).symm
      have hm : W.mkQ v = e.symm (F.symm v).2 := by
        conv_lhs => rw [hv]
        simp [e, Submodule.Quotient.mk_eq_zero]
      rw [hm]
      simp [b₀]
    refine ⟨_, b, fun x i j hij => ?_⟩
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [b, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.repr_reindex_apply,
      Equiv.apply_eq_iff_eq]
    cases j with
    | inl j =>
      have hfj : ρ x (b₀ (Sum.inl j)) = b₀ (Sum.inl j) := by
        rw [hbl]
        exact hfix x (a j)
      rw [hfj, Basis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
    | inr j =>
      cases i with
      | inl i =>
        simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.le_iff_val_le_val,
          Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | inr i =>
        simp only [finSumFinEquiv_apply_right, Fin.le_iff_val_le_val, Fin.val_natAdd,
          Nat.add_le_add_iff_left] at hij
        rw [hrepr, hbr]
        have hmk : W.mkQ (e (c j) : V) = c j := by
          exact e.symm_apply_apply (c j)
        change c.repr (τ x (W.mkQ (e (c j) : V))) i = _
        rw [hmk]
        simpa only [Sum.inr.injEq] using hc x i j hij

end Triangularization

section Translations

variable {n : ℕ} [law : Group (Affine n)]

private def translate : Representation ℝ (Affine n) (Affine n → ℝ) where
  toFun x :=
    { toFun := fun f y => f (y * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f y
    change f (y * 1) = f y
    rw [mul_one]
  map_mul' x z := by
    ext f y
    change f (y * (x * z)) = f (y * x * z)
    rw [mul_assoc]

omit law in
private def coordinate (i : Option (Fin n)) (x : Affine n) : ℝ :=
  i.elim 1 (fun j => x j)

private def translationSpace : Submodule ℝ (Affine n → ℝ) :=
  Submodule.span ℝ (Set.range fun xi : Affine n × Option (Fin n) => translate xi.1 (coordinate xi.2))

private lemma translate_invariant :
    Invariant (translate (law := law)) (translationSpace (law := law)) := by
  intro x
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨y, i⟩, rfl⟩
  change translate x (translate y (coordinate i)) ∈ translationSpace
  rw [← Module.End.mul_apply, ← map_mul]
  exact Submodule.subset_span ⟨(x * y, i), rfl⟩

omit law in
/-- Expand in the variables of the translating point, treating the other variables as coefficients. -/
private lemma coefficient_expansion (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃ (s : Finset (Fin n →₀ ℕ)) (a : (Fin n →₀ ℕ) → Affine n → ℝ),
      ∀ (x y : Affine n), eval (Sum.elim y x) p = ∑ k ∈ s, (k.prod fun i e => x i ^ e) * a k y := by
  let R : MvPolynomial (Fin n ⊕ Fin n) ℝ →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) :=
    (sumRingEquiv ℝ (Fin n) (Fin n)).toRingHom.comp (rename Sum.swap).toRingHom
  have hR (x y : Fin n → ℝ) : (eval₂Hom (eval y) x).comp R = eval (Sum.elim y x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [R]
    · intro i
      cases i <;> simp [R]
  refine ⟨(R p).support, fun k y => eval y (coeff k (R p)), fun x y => ?_⟩
  have he : eval (Sum.elim y x) p = eval₂Hom (eval y) x (R p) :=
    (RingHom.congr_fun (hR x y) p).symm
  rw [he]
  conv_lhs => rw [(R p).as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (eval₂Hom_monomial (eval y) x k (coeff k (R p))).trans (mul_comm _ _)

private lemma exists_translation_expansion (h : PolynomialGroupLaw n law) :
    ∃ (s : Option (Fin n) → Finset (Fin n →₀ ℕ))
      (a : Option (Fin n) → (Fin n →₀ ℕ) → Affine n → ℝ),
      ∀ i (x : Affine n), translate x (coordinate i) =
        ∑ k ∈ s i, (k.prod fun j e => x j ^ e) • a i k := by
  obtain ⟨p, _, hp, _⟩ := h
  have H (i : Option (Fin n)) : ∃ q : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      ∀ (x y : Affine n), eval (Sum.elim y x) q = coordinate i (y * x) := by
    cases i with
    | none => exact ⟨C 1, fun _ _ => eval_C _⟩
    | some j => exact ⟨p j, fun x y => hp y x j⟩
  choose q hq using H
  choose s a ha using fun i => coefficient_expansion (q i)
  refine ⟨s, a, fun i x => ?_⟩
  funext y
  change coordinate i (y * x) = _
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hq i x y).symm.trans (ha i x y)

private lemma poly_linear_translate (s : Finset (Fin n →₀ ℕ)) (a : (Fin n →₀ ℕ) → Affine n → ℝ)
    (i : Option (Fin n))
    (ha : ∀ (x : Affine n), translate x (coordinate i) = ∑ k ∈ s, (k.prod fun j e => x j ^ e) • a k)
    (l : (Affine n → ℝ) →ₗ[ℝ] ℝ) : IsPoly (fun x => l (translate x (coordinate i))) := by
  refine ⟨∑ k ∈ s, monomial k (l (a k)), fun x => ?_⟩
  change eval x _ = l (translate x (coordinate i))
  rw [ha x]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (eval_monomial (f := x)).trans (mul_comm _ _)

private lemma embedding (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n)) :
    ∃ m : ℕ, 0 < m ∧ HasUnitriangularEmbedding n m law := by
  classical
  obtain ⟨s, a, ha⟩ := exists_translation_expansion h
  let W := translationSpace (law := law)
  let B : Finset (Affine n → ℝ) := Finset.univ.biUnion fun i => (s i).image (a i)
  let U := Submodule.span ℝ (B : Set (Affine n → ℝ))
  have hWU : W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, i⟩, rfl⟩
    change translate x (coordinate i) ∈ U
    rw [ha]
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hk⟩
  let : FiniteDimensional ℝ U := FiniteDimensional.span_finset (K := ℝ) (s := B)
  let : FiniteDimensional ℝ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hWU) (Submodule.inclusion_injective hWU)
  let ρ := translate.subrepresentation W translate_invariant
  have hρ : PolyRep ρ := by
    intro v l
    obtain ⟨Q, hQ⟩ := W.exists_isCompl
    let l' := l.comp (W.projectionOnto Q hQ)
    have hrestrict (x : Affine n) :
        l' (translate x (v : Affine n → ℝ)) = l (ρ x v) :=
      congrArg l (W.projectionOnto_apply_left hQ (ρ x v))
    suffices H : IsPoly (fun x => l' (translate x (v : Affine n → ℝ))) by
      obtain ⟨p, hp⟩ := H
      exact ⟨p, fun x => (hp x).trans (hrestrict x)⟩
    refine Submodule.span_induction
      (p := fun v _ => IsPoly (fun x => l' (translate x v))) ?_ ?_ ?_ ?_ v.2
    · rintro _ ⟨⟨y, i⟩, rfl⟩
      have H := poly_linear_translate (s i) (a i) i (ha i) l'
      have H' := isPoly_comp H (fun x : Affine n => x * y) (polyMap_mul h polyMap_id (polyMap_const y))
      obtain ⟨p, hp⟩ := H'
      refine ⟨p, fun x => (hp x).trans ?_⟩
      change l' (translate (x * y) (coordinate i)) = _
      rw [map_mul, Module.End.mul_apply]
    · simpa only [map_zero] using isPoly_const (n := n) 0
    · intro u v _ _ hu hv
      simpa only [map_add] using isPoly_add hu hv
    · intro r u _ hu
      simpa only [map_smul, smul_eq_mul] using isPoly_smul r hu
  obtain ⟨m, b, hb⟩ := exists_triangular_basis h hn (finrank ℝ W) rfl ρ hρ
  have hcoord (i : Option (Fin n)) : coordinate i ∈ W := by
    have H : translate (1 : Affine n) (coordinate i) ∈ W :=
      Submodule.subset_span (by exact ⟨(1, i), rfl⟩)
    rw [map_one] at H
    exact H
  let v (i : Option (Fin n)) : W := ⟨coordinate i, hcoord i⟩
  have hm : 0 < m := by
    by_contra hzero
    have hm : m = 0 := by omega
    let : IsEmpty (Fin m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    have hh : v none = 0 := b.equivFun.injective (Subsingleton.elim _ _)
    have H := congrArg (fun w : W => w.val (1 : Affine n)) hh
    exact one_ne_zero H
  let A (x : Affine n) := LinearMap.toMatrixAlgEquiv b (ρ x)
  have hA (x : Affine n) (i j : Fin m) : A x i j = b.repr (ρ x (b j)) i :=
    LinearMap.toMatrixAlgEquiv_apply b (ρ x) i j
  have hp (i j : Fin m) : IsPoly (fun x => A x i j) := by
    obtain ⟨p, hp⟩ := hρ (b j) (b.coord i)
    exact ⟨p, fun x => (hp x).trans (hA x i j).symm⟩
  choose entry hentry using hp
  have hentry' (x : Affine n) : matrixMap entry x = A x := by
    ext i j
    exact hentry i j x
  -- The value at the identity of the translate of the i-th coordinate is the i-th coordinate.
  let l : W →ₗ[ℝ] ℝ := (LinearMap.proj (1 : Affine n)).comp W.subtype
  let recover (i : Fin n) : MvPolynomial (Fin m × Fin m) ℝ :=
    ∑ k : Fin m × Fin m, C (l (b k.1) * b.repr (v (some i)) k.2) * X k
  refine ⟨m, hm, entry, recover, ?_, ?_, ?_, ?_⟩
  · change ∀ x : Affine n, IsUnitriangular (matrixMap entry x)
    intro x
    rw [hentry' x]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change j < i at hij
      rw [hA, hb x i j (le_of_lt hij), if_neg (ne_of_gt hij)]
    · rw [hA, hb x i i le_rfl, if_pos rfl]
  · change matrixMap entry (1 : Affine n) = 1
    rw [hentry' (1 : Affine n)]
    simp [A]
  · change ∀ x y : Affine n, matrixMap entry (x * y) = matrixMap entry x * matrixMap entry y
    intro x y
    rw [hentry' (x * y), hentry' x, hentry' y]
    simp [A]
  · change ∀ (x : Affine n) (i : Fin n), eval (fun ij => matrixMap entry x ij.1 ij.2) (recover i) = x i
    intro x i
    rw [hentry' x]
    have hv : l (ρ x (v (some i))) = x i := by
      change ((1 : Affine n) * x) i = x i
      rw [one_mul]
    rw [← hv]
    simp only [recover, map_sum, map_mul, eval_C, eval_X]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [← b.sum_repr (v (some i))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← b.sum_repr (ρ x (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA]
    ring

end Translations

end OMA.Mo477448

theorem OMA.solution : type_of% @OMA.S_mo_477448.main := by
  intro n groupLaw hp hn
  let : Group (OMA.Mo477448.Affine n) := groupLaw
  exact OMA.Mo477448.embedding hp hn
