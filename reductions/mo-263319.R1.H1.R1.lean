import OMAReductions.R_mo_263319_R1
-- Credit: @Qwert-ly

/-!
# Quasi-logarithms from class functions

For a class function F, write W(u)(x) for the derivative of F at x along u*x.
Let B(u,v) be the derivative of W(u) at the identity along v. We solve
  B(u,L(x)) = W(u)(x) - W(u)(1)
in a lifted tangent basis. The special fibre controls the determinant. Formal
smoothness yields the basis lifts and identifies the first-order ideal.
Differentiating conjugation invariance twice proves equivariance.

The two inputs are existence of F over the residue field with nondegenerate B,
and lifting regular class functions. Neither requires choosing coordinates for L.
-/

namespace OMA.R_mo_263319_R1_H1_R1
open OMA.S_mo_263319 OMA.R_mo_263319_R1.TorusClosure MvPolynomial
noncomputable section

variable {R K : Type} [CommRing R] [Field K] {n : ℕ}

/-- Lift the identity map of the smooth quotient through an arbitrary power
of its defining ideal. The resulting substitution fixes the model. -/
lemma retract_pow (I : Ideal (Coord n R)) [Algebra.Smooth R (Coord n R ⧸ I)]
    (N : ℕ) (hN : 0 < N) :
    ∃ s : Fin n × Fin n → Coord n R, (∀ i, s i - X i ∈ I) ∧
      ∀ p ∈ I, bind₁ s p ∈ I ^ N := by
  have le : I ^ N ≤ I := Ideal.pow_le_self hN.ne'
  let q := Ideal.Quotient.mkₐ R (I ^ N)
  let b := Ideal.Quotient.mkₐ R I
  let a := Ideal.Quotient.factorₐ R le
  have ha : Function.Surjective a := Ideal.Quotient.factor_surjective le
  have hn : IsNilpotent (RingHom.ker a.toRingHom) := by
    refine ⟨N, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor le) ^ N = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  let u := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R _) a ha hn
  choose s hs using fun i : Fin n × Fin n => Ideal.Quotient.mk_surjective
    (u (b (X i)))
  have e : q.comp (bind₁ s) = u.comp b := by
    ext i
    rw [AlgHom.comp_apply, bind₁_X_right]
    exact hs i
  refine ⟨s, fun i => Ideal.Quotient.eq.mp ?_, fun p hp => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · change a (Ideal.Quotient.mk (I ^ N) (s i)) = b (X i)
    rw [hs]
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ a ha hn _
  · change q.comp (bind₁ s) p = 0
    rw [e, AlgHom.comp_apply, show b p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

lemma differential (R : Type) [CommRing R] (n : ℕ) :
    ∃ D : Mat n R →ₗ[R] Coord n R →ₗ[R] R,
      ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p) := by
  let x := fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2
  let d (v : Mat n R) : Coord n R →ₗ[R] R :=
    ∑ i : Fin n × Fin n, v i.1 i.2 • ((aeval x).toLinearMap.comp (pderiv i).toLinearMap)
  have h (v : Mat n R) (p : Coord n R) :
      d v p = ∑ i : Fin n × Fin n, v i.1 i.2 * eval x (pderiv i p) := by
    simp only [d, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, aeval_eq_eval, smul_eq_mul]
    rfl
  refine ⟨⟨⟨d, ?_⟩, ?_⟩, h⟩
  · intro v w
    apply LinearMap.ext
    intro p
    simp only [h, Matrix.add_apply, add_mul, Finset.sum_add_distrib, LinearMap.add_apply]
  · intro r v
    apply LinearMap.ext
    intro p
    simp only [h, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, LinearMap.smul_apply]

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd

lemma diff_var (v : Mat n R) (i : Fin n × Fin n) : D v (X i) = v i.1 i.2 := by
  rw [hd]
  simp [Pi.single_apply, apply_ite]

lemma diff_const (v : Mat n R) (r : R) : D v (C r) = 0 := by
  simp [hd]

lemma diff_sq (v : Mat n R) (p : Coord n R)
    (hp : p ∈ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2) ^ 2) : D v p = 0 := by
  rw [sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    simp [hd, Derivation.leibniz, RingHom.mem_ker.mp ha, RingHom.mem_ker.mp hb]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

lemma diff_map {A : Type} [CommRing A] (φ : R →+* A)
    {E : Mat n A →ₗ[A] Coord n A →ₗ[A] A}
    (he : ∀ v p, E v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n A) j.1 j.2) (pderiv i p))
    (v : Mat n R) (p : Coord n R) : E (v.map φ) (map φ p) = φ (D v p) := by
  have e : (fun j : Fin n × Fin n => (1 : Mat n A) j.1 j.2) =
      φ ∘ (fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2) := by
    funext j
    exact congrArg (fun M => M j.1 j.2)
      (Matrix.map_one (n := Fin n) φ (map_zero _) (map_one _)).symm
  simp only [he, hd, pderiv_map, e, eval_specialize, map_sum, map_mul, Matrix.map_apply]

lemma diff_subst (s : Fin n × Fin n → Coord n R)
    (hs : ∀ i, eval (fun j => (1 : Mat n R) j.1 j.2) (s i) = (1 : Mat n R) i.1 i.2)
    (v : Mat n R) (p : Coord n R) :
    D v (bind₁ s p) = D (Matrix.of fun a b => D v (s (a,b))) p := by
  let x := fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2
  have hm : (RingHom.ker (eval x)).map (bind₁ s) ≤ RingHom.ker (eval x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change eval x (bind₁ s f) = 0
    rw [← aeval_eq_eval, aeval_bind₁]
    simp only [aeval_eq_eval, show (fun i => eval x (s i)) = x from funext hs]
    exact hf
  have ht := Ideal.mem_map_of_mem (bind₁ s) (taylor_linear x p)
  rw [Ideal.map_pow] at ht
  have h := diff_sq hd v _ (pow_le_pow_left' hm 2 ht)
  simp only [map_sub, map_sum, map_smul, bind₁_X_right, bind₁_C_right, diff_const hd,
    sub_zero, sub_eq_zero, smul_eq_mul] at h
  rw [h, hd]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd


lemma first_order (I : Ideal (Coord n R)) [Algebra.Smooth R (Coord n R ⧸ I)]
    (hi : I ≤ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2))
    (p : Coord n R) (hp : eval (fun j => (1 : Mat n R) j.1 j.2) p = 0)
    (h : ∀ v, (∀ q ∈ I, D v q = 0) → D v p = 0) :
    p ∈ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2) ^ 2 ⊔ I := by
  let x := fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2
  obtain ⟨s, hs, ht⟩ := retract_pow I 2 (by decide)
  have e (i) : eval x (s i) = x i := by
    have he := RingHom.mem_ker.mp (hi (hs i))
    rwa [map_sub, eval_X, sub_eq_zero] at he
  have hg (v : Mat n R) : D v (bind₁ s p) = 0 := by
    rw [diff_subst hd s e]
    apply h
    intro q hq
    rw [← diff_subst hd s e v]
    exact diff_sq hd v _ (pow_le_pow_left' hi 2 (ht q hq))
  have hv (i : Fin n × Fin n) : eval x (pderiv i (bind₁ s p)) = 0 := by
    classical
    have hh := hg (Matrix.of fun a b => if (a,b) = i then 1 else 0)
    rw [hd] at hh
    simpa [ite_mul, x] using hh
  have hw := taylor_linear x (bind₁ s p)
  have he : eval x (bind₁ s p) = 0 := by
    rw [← aeval_eq_eval, aeval_bind₁]
    simp only [aeval_eq_eval, show (fun i => eval x (s i)) = x from funext e]
    exact hp
  simp only [hv, he, map_zero, sub_zero, zero_smul, Finset.sum_const_zero] at hw
  exact Submodule.mem_sup.mpr ⟨_,hw,_,I.neg_mem (subst_mod I s hs p),by abel⟩

lemma lift_direction (I : Ideal (Coord n R)) [Algebra.Smooth R (Coord n R ⧸ I)]
    (hi : I ≤ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2))
    (g : R →+* K) (hg : Function.Surjective g)
    (y : Mat n K) (hy : Tangent (points I g) y) :
    ∃ v : Mat n R, v.map g = y ∧ ∀ p ∈ I, D v p = 0 := by
  obtain ⟨E, he⟩ := differential K n
  obtain ⟨s, hs, ht⟩ := retract_pow I 2 (by decide)
  have e (i) : eval (fun j => (1 : Mat n R) j.1 j.2) (s i) = (1 : Mat n R) i.1 i.2 := by
    have hh := RingHom.mem_ker.mp (hi (hs i))
    rwa [map_sub, eval_X, sub_eq_zero] at hh
  choose w hw using fun a b => hg (y a b)
  let u := Matrix.of w
  have hu : u.map g = y := Matrix.ext hw
  refine ⟨Matrix.of fun a b => D u (s (a,b)), ?_, fun p hp => ?_⟩
  · ext a b
    have h : E y (map g (s (a,b) - X (a,b))) = 0 := by
      rw [he]
      apply hy
      intro z hz
      rw [eval_map]
      exact hz _ (hs _)
    rw [map_sub, map_sub, map_X, diff_var he, sub_eq_zero, ← hu, diff_map hd g he] at h
    exact h.trans (hw a b)
  · rw [← diff_subst hd s e u]
    exact diff_sq hd u _ (pow_le_pow_left' hi 2 (ht p hp))

omit hd in
lemma smooth_change (f : R →+* K) (I : Ideal (Coord n R))
    [Algebra.Smooth R (Coord n R ⧸ I)] :
    Algebra.Smooth K (Coord n K ⧸ I.map (map f)) := by
  let := f.toAlgebra
  exact Algebra.Smooth.of_equiv (A := TensorProduct R K (Coord n R ⧸ I)) (quotientBase K I).some

lemma diff_ideal (v : Mat n R) (S : Set (Coord n R))
    (hi : Ideal.span S ≤ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2))
    (h : ∀ a ∈ S, D v a = 0) : ∀ q ∈ Ideal.span S, D v q = 0 := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem a ha => exact h _ ha
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul b a ha ih =>
    have hz := RingHom.mem_ker.mp (hi ha)
    rw [hd] at ih
    rw [smul_eq_mul, hd]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hz,
      zero_mul, add_zero, mul_left_comm _ (eval _ b), ← Finset.mul_sum, ih, mul_zero]

/-- First-order membership in a smooth ideal can be tested on the reduced
geometric fibre. Use a lift through a power large enough to absorb the
nilpotence exponent in the Nullstellensatz. -/
lemma tangent_of_equations [IsAlgClosed K] (f : R →+* K) (I : Ideal (Coord n R))
    [Algebra.Smooth R (Coord n R ⧸ I)] (hone : 1 ∈ points I f)
    (v : Mat n R) (hv : ∀ p ∈ I, D v p = 0) : Tangent (points I f) (v.map f) := by
  let J := I.map (map f)
  have hJ : Algebra.Smooth K (Coord n K ⧸ J) :=
    smooth_change f I
  have hG : points J (RingHom.id K) = points I f := by
    unfold J
    rw [points_extend, RingHom.id_comp]
  let x := fun j : Fin n × Fin n => (1 : Mat n K) j.1 j.2
  have hi : J ≤ RingHom.ker (eval x) := by
    rw [← hG] at hone
    exact fun q hq => hone q hq
  obtain ⟨E, he⟩ := differential K n
  have hj : ∀ q ∈ J, E (v.map f) q = 0 := by
    unfold J Ideal.map at hi ⊢
    refine diff_ideal he (v.map f) _ hi ?_
    rintro _ ⟨p,hp,rfl⟩
    rw [diff_map hd f he, hv p hp, map_zero]
  intro p hp
  rw [← he]
  have hr : p ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [aeval_eq_eval]
    apply hp (Matrix.of fun a b => z (a,b))
    rw [← hG]
    exact mem_zeroLocus_iff.mp hz
  obtain ⟨m, hm⟩ := hr
  obtain ⟨s,hs,ht⟩ := retract_pow J (2*m+1) (by omega)
  have hh := ht _ hm
  rw [map_pow] at hh
  have hz := diff_sq he (v.map f) _ (power_reflect x 2 m _
    (pow_le_pow_left' hi _ hh))
  have hw := hj _ (subst_mod J s hs p)
  rwa [map_sub, hz, zero_sub, neg_eq_zero] at hw

end

open IsDiscreteValuationRing in
lemma detect_integral [IsDomain R] [IsDiscreteValuationRing R]
    (g : R →+* K) (hu : ∀ a, g a ≠ 0 ↔ IsUnit a)
    (P : Mat n R → Prop) (hp : ∀ a : R, a ≠ 0 → ∀ v, P (a • v) → P v)
    (hz : ∀ v, P v → v.map g = 0) (v : Mat n R) (hv : P v) : v = 0 := by
  by_contra hn
  have he : ∃ i j, v i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := he
  let s := Set.range (fun t : Fin n × Fin n => addVal R (v t.1 t.2))
  obtain ⟨_,⟨⟨a,b⟩,rfl⟩,hm⟩ := wellFounded_lt.has_min s ⟨_,(i,j),rfl⟩
  have h (c d) : v a b ∣ v c d :=
    addVal_le_iff_dvd.mp (le_of_not_gt (hm _ ⟨(c,d),rfl⟩))
  have ha : v a b ≠ 0 := by
    intro e
    exact hij (zero_dvd_iff.mp (e ▸ h i j))
  choose w hw using h
  have hw' : v = v a b • Matrix.of w := Matrix.ext hw
  have h1 : w a b = 1 := mul_left_cancel₀ ha ((hw a b).symm.trans (mul_one _).symm)
  have he' := hz _ (hp _ ha _ (hw' ▸ hv : P (v a b • Matrix.of w)))
  exact ((hu _).mpr (show IsUnit (w a b) by rw [h1]; exact isUnit_one))
    (congrArg (fun M => M a b) he')

lemma left_gradient (F : Coord n R) :
    ∃ W : Mat n R →ₗ[R] Coord n R, ∀ v, W v =
      ∑ i : Fin n × Fin n, (∑ j, v i.1 j • (X (j,i.2) : Coord n R)) * pderiv i F := by
  let w (v : Mat n R) := ∑ i : Fin n × Fin n,
    (∑ j, v i.1 j • (X (j,i.2) : Coord n R)) * pderiv i F
  refine ⟨⟨⟨w, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro a b
    simp only [w, Matrix.add_apply, add_smul, Finset.sum_add_distrib, add_mul]
  · intro r a
    simp only [w, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_mul_assoc]

lemma gradient_map {A : Type} [CommRing A] (φ : R →+* A) (F : Coord n R)
    {W : Mat n R →ₗ[R] Coord n R} (hw : ∀ v, W v =
      ∑ i : Fin n × Fin n, (∑ j, v i.1 j • (X (j,i.2) : Coord n R)) * pderiv i F)
    {V : Mat n A →ₗ[A] Coord n A} (hv : ∀ v, V v =
      ∑ i : Fin n × Fin n, (∑ j, v i.1 j • (X (j,i.2) : Coord n A)) * pderiv i (map φ F))
    (v : Mat n R) : V (v.map φ) = map φ (W v) := by
  simp only [hv, hw, Matrix.map_apply, smul_eq_C_mul, map_sum, map_mul, map_C,
    map_X, pderiv_map]

lemma invert_pairing {d : ℕ} (A : Mat d R) (h : IsUnit A.det)
    (w : Fin d → Coord n R) :
    ∃ z : Fin d → Coord n R,
      (∀ i, ∑ j, A i j • z j = w i) ∧
      ∀ x : Fin n × Fin n → R, (∀ i, eval x (w i) = 0) → ∀ i, eval x (z i) = 0 := by
  refine ⟨fun j => ∑ k, A⁻¹ j k • w k, fun i => ?_, fun x hx i => ?_⟩
  · simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A h]
    simp [Matrix.one_apply, ite_smul]
  · simp [smul_eq_C_mul, hx]

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd


lemma build_coords {d : ℕ} (I : Ideal (Coord n R)) [Algebra.Smooth R (Coord n R ⧸ I)]
    (hi : I ≤ RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2))
    (Y : Fin d → Mat n R) (hy : ∀ i, ∀ p ∈ I, D (Y i) p = 0)
    (w : Fin d → Coord n R)
    (hn : ∀ v, (∀ p ∈ I, D v p = 0) → (∀ i, D v (w i) = 0) → v = 0)
    (hu : IsUnit (Matrix.of fun i j => D (Y j) (w i)).det) :
    let x := fun i : Fin n × Fin n => (1 : Mat n R) i.1 i.2
    ∃ z : Fin d → Coord n R,
      (∀ i, ∑ j, D (Y j) (w i) • z j = w i - C (eval x (w i))) ∧
      ∀ i : Fin n × Fin n, (∑ j, Y j i.1 i.2 • z j) - (X i - C (x i)) ∈
        RingHom.ker (eval x) ^ 2 ⊔ I := by
  intro x
  obtain ⟨z,hz,h0⟩ := invert_pairing _ hu (fun i => w i - C (eval x (w i)))
  have h0' := h0 x (by simp)
  refine ⟨z,hz, fun i => first_order hd I hi _ ?_ ?_⟩
  · change eval x _ = 0
    simp [smul_eq_C_mul, h0']
  intro v hv
  have e : (∑ j, D v (z j) • Y j) - v = 0 := by
    apply hn
    · intro p hp
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hy _ _ hp, hv _ hp, smul_zero, Finset.sum_const_zero, sub_zero]
    · intro a
      have hh : ∑ j, D (Y j) (w a) • z j = w a - C (eval x (w a)) := hz a
      apply_fun D v at hh
      simp only [map_sum, map_smul, map_sub, diff_const hd, sub_zero] at hh
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, sub_eq_zero]
      exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans hh
  have he := congrArg (fun M => M i.1 i.2) (sub_eq_zero.mp e)
  simp only [Matrix.sum_apply, Matrix.smul_apply] at he
  simp only [map_sub, map_sum, map_smul, diff_var hd, diff_const hd, sub_zero, sub_eq_zero]
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans he

end

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd

lemma diff_at (s : Fin n × Fin n → Coord n R)
    (y : Fin n × Fin n → R)
    (hs : ∀ i, eval (fun j => (1 : Mat n R) j.1 j.2) (s i) = y i)
    (v : Mat n R) (p : Coord n R) :
    D v (bind₁ s p) = ∑ i, D v (s i) * eval y (pderiv i p) := by
  let x := fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2
  have hm : (RingHom.ker (eval y)).map (bind₁ s) ≤ RingHom.ker (eval x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change eval x (bind₁ s f) = 0
    rw [← aeval_eq_eval, aeval_bind₁]
    simp only [aeval_eq_eval, show (fun i => eval x (s i)) = y from funext hs]
    exact hf
  have ht := Ideal.mem_map_of_mem (bind₁ s) (taylor_linear y p)
  rw [Ideal.map_pow] at ht
  have h := diff_sq hd v _ (pow_le_pow_left' hm 2 ht)
  simp only [map_sub, map_sum, map_smul, bind₁_X_right, bind₁_C_right, diff_const hd,
    sub_zero, sub_eq_zero, smul_eq_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _


lemma pull_linear (L : Mat n R →ₗ[R] Mat n R) (p : Coord n R) :
    ∃ q : Coord n R,
      (∀ z : Mat n R, eval (fun i => z i.1 i.2) q =
        eval (fun i => L z i.1 i.2) p) ∧
      ∀ v, D v q = ∑ i : Fin n × Fin n, L v i.1 i.2 *
        eval (fun j => L 1 j.1 j.2) (pderiv i p) := by
  let e (i : Fin n × Fin n) : Mat n R := Matrix.of fun a b => if i = (a,b) then 1 else 0
  have he (v : Mat n R) : ∑ i : Fin n × Fin n, v i.1 i.2 • e i = v := by
    ext a b
    simp [e, Matrix.sum_apply]
  have hl (v : Mat n R) (i : Fin n × Fin n) :
      ∑ j : Fin n × Fin n, L (e j) i.1 i.2 * v j.1 j.2 = L v i.1 i.2 := by
    have h := congrArg (fun M => L M i.1 i.2) (he v)
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply] at h
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  let s (i : Fin n × Fin n) : Coord n R := ∑ j, L (e j) i.1 i.2 • X j
  have hs (z : Mat n R) (i) : eval (fun j => z j.1 j.2) (s i) = L z i.1 i.2 := by
    simp only [s, smul_eq_C_mul, map_sum, map_mul, eval_C, eval_X, hl]
  refine ⟨bind₁ s p, fun z => ?_, fun v => ?_⟩
  · rw [← aeval_eq_eval, aeval_bind₁]
    simp only [aeval_eq_eval, hs]
  · rw [diff_at hd s _ (hs 1)]
    simp only [s, map_sum, map_smul, diff_var hd, smul_eq_mul, hl]

end

section
variable {D : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
include hd


lemma tangent_pull {G : Set (Mat n K)} (v : Mat n K) (hv : Tangent G v)
    (L : Mat n K →ₗ[K] Mat n K) (hl : L 1 = 1)
    (p q : Coord n K)
    (h : ∀ x ∈ G, eval (fun i => L x i.1 i.2) p = eval (fun i => x i.1 i.2) q) :
    D (L v) p = D v q := by
  obtain ⟨r,hr,hr'⟩ := pull_linear hd L p
  have e : D v (r - q) = 0 := by
    rw [hd]
    apply hv
    intro x hx
    rw [map_sub, hr, h x hx, sub_self]
  rw [map_sub, hr', hl, sub_eq_zero] at e
  rw [hd]
  exact e

lemma tangent_transform {G : Set (Mat n K)} (v : Mat n K) (hv : Tangent G v)
    (L : Mat n K →ₗ[K] Mat n K) (hl : L 1 = 1) (hg : ∀ x ∈ G, L x ∈ G) :
    Tangent G (L v) := by
  intro p hp
  rw [← hd, tangent_pull hd v hv L hl p 0 (fun x hx => by rw [hp _ (hg _ hx), map_zero]),
    map_zero]

lemma grad_conj {G : Set (Mat n K)} (law : GroupLaw G)
    (F : Coord n K) (hf : ∀ t ∈ G, ∀ x ∈ G,
      eval (fun i => (t*x*t.adjugate) i.1 i.2) F = eval (fun i => x i.1 i.2) F)
    {W : Mat n K →ₗ[K] Coord n K} (hw : ∀ v, W v =
      ∑ i : Fin n × Fin n, (∑ j, v i.1 j • (X (j,i.2) : Coord n K)) * pderiv i F)
    (t : Mat n K) (ht : t ∈ G) (x : Mat n K) (hx : x ∈ G)
    (v : Mat n K) (hv : Tangent G v) :
    eval (fun i => (t*x*t.adjugate) i.1 i.2) (W (t*v*t.adjugate)) =
      eval (fun i => x i.1 i.2) (W v) := by
  let L : Mat n K →ₗ[K] Mat n K :=
    ⟨⟨fun z => t * (z*x) * t.adjugate, fun a b => by simp [add_mul,mul_add]⟩,
      fun r a => by simp⟩
  let M : Mat n K →ₗ[K] Mat n K :=
    ⟨⟨fun z => z*x, fun a b => add_mul a b x⟩, fun r a => Matrix.smul_mul r a x⟩
  obtain ⟨p,hp,hp'⟩ := pull_linear hd L F
  obtain ⟨q,hq,hq'⟩ := pull_linear hd M F
  have he : D v (p-q) = 0 := by
    rw [hd]
    apply hv
    intro z hz
    rw [map_sub,hp,hq,sub_eq_zero]
    exact hf t ht _ (law.2.2 z hz x hx)
  have hmul : (t*v*t.adjugate)*(t*x*t.adjugate) = L v := by
    change _ = t*(v*x)*t.adjugate
    simp only [← mul_assoc]
    rw [mul_assoc _ t.adjugate t, Matrix.adjugate_mul, (law.2.1 _ ht).1, one_smul, mul_one]
  have ew (a b : Mat n K) : eval (fun i => a i.1 i.2) (W b) =
      ∑ i : Fin n × Fin n, (b*a) i.1 i.2 * eval (fun j => a j.1 j.2) (pderiv i F) := by
    simp only [hw, map_sum, map_mul, smul_eq_C_mul, eval_C, eval_X, Matrix.mul_apply]
  rw [map_sub, hp', hq', sub_eq_zero, show L 1 = t*x*t.adjugate by simp [L],
    show M 1 = x by simp [M]] at he
  simp only [ew, hmul]
  exact he

end

section
variable {D : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
include hd


lemma tangent_sum {d : ℕ} {G : Set (Mat n K)} {Y : Fin d → Mat n K}
    (hy : ∀ i, Tangent G (Y i)) (c : Fin d → K) : Tangent G (∑ i, c i • Y i) := by
  intro p hp
  have h (i) : D (Y i) p = 0 := (hd _ _).trans (hy i p hp)
  simp only [← hd, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    h, smul_zero, Finset.sum_const_zero]

omit hd in
lemma tangent_unique {d : ℕ} {G : Set (Mat n K)} (Y : Fin d → Mat n K)
    (hs : ∀ v, Tangent G v → ∃ c : Fin d → K, v = ∑ i, c i • Y i)
    (w : Fin d → Coord n K)
    (hu : IsUnit (Matrix.of fun i j => D (Y j) (w i)).det)
    (v a : Mat n K) (hv : Tangent G v) (ha : Tangent G a)
    (h : ∀ i, D v (w i) = D a (w i)) : v = a := by
  obtain ⟨c,rfl⟩ := hs v hv
  obtain ⟨b,rfl⟩ := hs a ha
  suffices c = b by rw [this]
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  funext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using h i
end

section
variable {D : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
include hd


lemma equivariant {d : ℕ} {G : Set (Mat n K)} (law : GroupLaw G)
    (Y : Fin d → Mat n K) (hy : ∀ i, Tangent G (Y i))
    (hs : ∀ v, Tangent G v → ∃ c : Fin d → K, v = ∑ i, c i • Y i)
    (W : Mat n K →ₗ[K] Coord n K)
    (hu : IsUnit (Matrix.of fun i j => D (Y j) (W (Y i))).det)
    (hw : ∀ t ∈ G, ∀ x ∈ G, ∀ v, Tangent G v →
      eval (fun i => (t*x*t.adjugate) i.1 i.2) (W (t*v*t.adjugate)) =
        eval (fun i => x i.1 i.2) (W v))
    (L : Mat n K → Mat n K) (hl : ∀ x ∈ G, Tangent G (L x))
    (he : ∀ x ∈ G, ∀ i, D (L x) (W (Y i)) =
      eval (fun j => x j.1 j.2) (W (Y i)) -
      eval (fun j => (1 : Mat n K) j.1 j.2) (W (Y i))) :
    ∀ t ∈ G, ∀ x ∈ G, L (t*x*t.adjugate) = t * L x * t.adjugate := by
  have h (x) (hx : x ∈ G) (v) (hv : Tangent G v) : D (L x) (W v) =
      eval (fun j => x j.1 j.2) (W v) - eval (fun j => (1 : Mat n K) j.1 j.2) (W v) := by
    obtain ⟨c,rfl⟩ := hs v hv
    simp only [map_sum, map_smul, he x hx, smul_sub, Finset.sum_sub_distrib]
    simp only [smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]
  intro t ht x hx
  obtain ⟨dt,ha⟩ := law.2.1 t ht
  let A : Mat n K →ₗ[K] Mat n K :=
    ⟨⟨fun z => t*z*t.adjugate, fun a b => by simp [add_mul,mul_add]⟩,
      fun r a => by simp⟩
  let B : Mat n K →ₗ[K] Mat n K :=
    ⟨⟨fun z => t.adjugate*z*t, fun a b => by simp [add_mul,mul_add]⟩,
      fun r a => by simp⟩
  have hA : A 1 = 1 := by simp [A, Matrix.mul_adjugate, dt]
  have hB : B 1 = 1 := by simp [B, Matrix.adjugate_mul, dt]
  have hAg : ∀ z ∈ G, A z ∈ G := fun z hz => law.2.2 _ (law.2.2 t ht z hz) _ ha
  have hBg : ∀ z ∈ G, B z ∈ G := fun z hz => law.2.2 _ (law.2.2 _ ha z hz) _ ht
  have hab (v) : A (B v) = v := by
    change t * (t.adjugate*v*t) * t.adjugate = v
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_adjugate, dt, one_smul, one_mul,
      mul_assoc, Matrix.mul_adjugate, dt, one_smul, mul_one]
  refine tangent_unique Y hs (fun i => W (Y i)) hu _ _ (hl _ (hAg _ hx))
    (tangent_transform hd _ (hl x hx) A hA hAg) ?_
  intro i
  have hb := tangent_transform hd _ (hy i) B hB hBg
  have hh (z) (hz : z ∈ G) : eval (fun j => A z j.1 j.2) (W (Y i)) =
      eval (fun j => z j.1 j.2) (W (B (Y i))) := by
    have hv : eval (fun j => A z j.1 j.2) (W (A (B (Y i)))) = _ :=
      hw t ht z hz _ hb
    rwa [hab] at hv
  have h1 := hh 1 law.1
  rw [hA] at h1
  change D (L (A x)) _ = D (A (L x)) _
  rw [he _ (hAg _ hx), tangent_pull hd _ (hl x hx) A hA _ _ hh,
    h x hx _ hb, hh x hx, h1]

end

section
variable {D : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
include hd


lemma span_after_extension (f : R →+* K) (I : Ideal (Coord n R))
    {d : ℕ} (Y : Fin d → Mat n R) (z : Fin d → Coord n R)
    (hc : ∀ i : Fin n × Fin n, (∑ j, Y j i.1 i.2 • z j) -
      (X i - C ((1 : Mat n R) i.1 i.2)) ∈
        RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2) ^ 2 ⊔ I)
    (v : Mat n K) (hv : Tangent (points I f) v) :
    ∃ c : Fin d → K, v = ∑ i, c i • (Y i).map f := by
  refine ⟨fun i => D v (map f (z i)), ?_⟩
  ext a b
  have h := OMA.R_mo_263319_R1.TorusSmall.order_change f I
    (fun i => ∑ j, Y j i.1 i.2 • z j) hc (a,b)
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp h
  have hq' : D v q = 0 := by
    rw [hd]
    apply hv
    intro x hx
    rw [← RingHom.id_comp f, ← points_extend] at hx
    exact hx _ hq
  apply_fun D v at he
  have hmap (r : R) (P : Coord n R) : map f (r • P) = f r • map f P := by
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
  simp only [map_add, diff_sq hd v _ hp, hq', add_zero, map_sub, map_sum,
    hmap, map_smul, diff_var hd, diff_const hd, sub_zero, eq_comm (a := (0 : K)),
    sub_eq_zero] at he
  rw [Matrix.sum_apply]
  exact he.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end

/-- On the special fibre, a class function whose translated differential
has nonsingular derivative on the Lie algebra. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p], p.Prime →
  ∀ (n : ℕ), 0 < n → ∀ G : Set (Mat n k),
    GroupLaw G → ReductiveFiber G → VeryGood G p →
    ∃ F : Coord n k,
      (∀ t ∈ G, ∀ x ∈ G, eval (fun i => (t*x*t.adjugate) i.1 i.2) F =
        eval (fun i => x i.1 i.2) F) ∧
      let W := fun v : Mat n k => ∑ i : Fin n × Fin n,
        (∑ j, v i.1 j • (X (j,i.2) : Coord n k)) * pderiv i F
      let B := fun u v : Mat n k => ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n k) j.1 j.2) (pderiv i (W u))
      ∀ v, Tangent G v → (∀ u, Tangent G u → B u v = 0) → v = 0

/-- Base change for regular class functions. Equality on the
special fibre is taken in its coordinate algebra. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R], IsDiscreteValuationRing R →
  HenselianLocalRing R →
  ∀ (K k : Type) [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
    (f : R →+* K), Function.Injective f →
    ∀ g : R →+* k, Function.Surjective g → (∀ x, g x ≠ 0 ↔ IsUnit x) →
    ∀ (n : ℕ), 0 < n → ∀ I : Ideal (Coord n R),
      Algebra.Smooth R (Coord n R ⧸ I) →
      GroupLaw (points I f) → ReductiveFiber (points I f) →
      GroupLaw (points I g) → ReductiveFiber (points I g) →
      ∀ F : Coord n k, (∀ t ∈ points I g, ∀ x ∈ points I g,
        eval (fun i => (t*x*t.adjugate) i.1 i.2) F = eval (fun i => x i.1 i.2) F) →
      ∃ P : Coord n R, map g P - F ∈ I.map (map g) ∧
        ∀ t ∈ points I f, ∀ x ∈ points I f,
          eval (fun i => (t*x*t.adjugate) i.1 i.2) (map f P) =
          eval (fun i => x i.1 i.2) (map f P)

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd


lemma pairing_map {d : ℕ} (f : R →+* K)
    {E : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (he : ∀ v p, E v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
    (Y : Fin d → Mat n R) (W : Mat n R →ₗ[R] Coord n R)
    (V : Mat n K →ₗ[K] Coord n K)
    (hv : ∀ v, V (v.map f) = map f (W v)) :
    f (Matrix.of fun i j => D (Y j) (W (Y i))).det =
      (Matrix.of fun i j => E ((Y j).map f) (V ((Y i).map f))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hv,
    diff_map hd f he]

lemma generic_result [IsAlgClosed K] (f : R →+* K) (I : Ideal (Coord n R))
    [Algebra.Smooth R (Coord n R ⧸ I)] (law : GroupLaw (points I f))
    {d : ℕ} (Y : Fin d → Mat n R) (hy : ∀ i, ∀ p ∈ I, D (Y i) p = 0)
    (W : Mat n R →ₗ[R] Coord n R) (V : Mat n K →ₗ[K] Coord n K)
    (hv : ∀ v, V (v.map f) = map f (W v))
    (hw : ∀ t ∈ points I f, ∀ x ∈ points I f, ∀ v, Tangent (points I f) v →
      eval (fun i => (t*x*t.adjugate) i.1 i.2) (V (t*v*t.adjugate)) =
        eval (fun i => x i.1 i.2) (V v))
    (hu : IsUnit (Matrix.of fun i j => D (Y j) (W (Y i))).det)
    (z : Fin d → Coord n R)
    (hz : ∀ i, ∑ j, D (Y j) (W (Y i)) • z j = W (Y i) -
      C (eval (fun j => (1 : Mat n R) j.1 j.2) (W (Y i))))
    (hc : ∀ i : Fin n × Fin n, (∑ j, Y j i.1 i.2 • z j) -
      (X i - C ((1 : Mat n R) i.1 i.2)) ∈
        RingHom.ker (eval fun j => (1 : Mat n R) j.1 j.2) ^ 2 ⊔ I) :
    let G := points I f
    let L := fun x : Mat n K => Matrix.of fun a b =>
      eval₂ f (fun j => x j.1 j.2) (∑ i, Y i a b • z i)
    (∀ x ∈ G, Tangent G (L x)) ∧
      ∀ t ∈ G, ∀ x ∈ G, L (t*x*t.adjugate) = t * L x * t.adjugate := by
  intro G L
  obtain ⟨E, he⟩ := differential K n
  let y := fun i => (Y i).map f
  have ht (i) : Tangent G (y i) := tangent_of_equations hd f I law.1 _ (hy i)
  have hu' := hu.map f
  rw [pairing_map hd f he Y W V hv] at hu'
  let r (x : Mat n K) := eval₂Hom f (fun j : Fin n × Fin n => x j.1 j.2)
  have hl (x) : L x = ∑ i, r x (z i) • y i := by
    ext a b
    change r x (∑ i, Y i a b • z i) = _
    simp only [map_sum, smul_eq_C_mul, map_mul, r, eval₂Hom_C, Matrix.sum_apply,
      Matrix.smul_apply, y, Matrix.map_apply, smul_eq_mul, mul_comm]
  have hm (x) (_ : x ∈ G) : Tangent G (L x) := by
    rw [hl]
    exact tangent_sum he ht _
  refine ⟨hm,equivariant he law y ht (span_after_extension he f I Y z hc)
    V hu' hw L hm ?_⟩
  intro x _ i
  have hh := congrArg (r x) (hz i)
  simp only [smul_eq_C_mul, map_sum, map_mul, map_sub, r, eval₂Hom_C] at hh
  have h1 : (fun j : Fin n × Fin n => (1 : Mat n K) j.1 j.2) =
      f ∘ (fun j : Fin n × Fin n => (1 : Mat n R) j.1 j.2) := by
    funext j
    exact congrArg (fun M => M j.1 j.2)
      (Matrix.map_one (n := Fin n) f (map_zero _) (map_one _)).symm
  rw [hl, show V (y i) = _ from hv (Y i), h1, eval_specialize, eval_map]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    y, diff_map hd f he]
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans hh

end

section
variable {D : Mat n R →ₗ[R] Coord n R →ₗ[R] R}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n R) j.1 j.2) (pderiv i p))
include hd


lemma detect_pairing [IsDomain R] [IsDiscreteValuationRing R] [IsAlgClosed K]
    (g : R →+* K) (hu : ∀ a, g a ≠ 0 ↔ IsUnit a)
    (I : Ideal (Coord n R)) [Algebra.Smooth R (Coord n R ⧸ I)]
    (hone : 1 ∈ points I g) {d : ℕ} (w : Fin d → Coord n R)
    {E : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (he : ∀ v p, E v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
    (h : ∀ v, Tangent (points I g) v → (∀ i, E v (map g (w i)) = 0) → v = 0)
    (v) (hv : ∀ p ∈ I, D v p = 0) (hw : ∀ i, D v (w i) = 0) : v = 0 := by
  let P (a : Mat n R) := (∀ p ∈ I, D a p = 0) ∧ (∀ i, D a (w i) = 0)
  refine detect_integral g hu P ?_ ?_ v ⟨hv,hw⟩
  · intro a ha b hb
    simp only [P, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
      ha, false_or] at hb
    exact hb
  · intro b hb
    apply h _ (tangent_of_equations hd g I hone b hb.1)
    intro i
    rw [diff_map hd g he, hb.2, map_zero]

end

section
variable {D : Mat n K →ₗ[K] Coord n K →ₗ[K] K}
    (hd : ∀ v p, D v p = ∑ i : Fin n × Fin n, v i.1 i.2 *
        eval (fun j => (1 : Mat n K) j.1 j.2) (pderiv i p))
include hd


lemma choose_frame (G : Set (Mat n K)) (V : Mat n K →ₗ[K] Coord n K)
    (h : ∀ v, Tangent G v → (∀ u, Tangent G u → D v (V u) = 0) → v = 0) :
    ∃ (d : ℕ) (Y : Fin d → Mat n K), (∀ i, Tangent G (Y i)) ∧
      (Matrix.of fun i j => D (Y j) (V (Y i))).det ≠ 0 ∧
      ∀ v, Tangent G v → (∀ i, D v (V (Y i)) = 0) → v = 0 := by
  let T : Submodule K (Mat n K) :=
    { carrier := {v | Tangent G v}
      zero_mem' := by
        intro p _
        rw [← hd, map_zero, LinearMap.zero_apply]
      add_mem' := by
        intro a b ha hb p hp
        rw [← hd, map_add, LinearMap.add_apply, hd, hd, ha p hp, hb p hp, add_zero]
      smul_mem' := by
        intro r a ha p hp
        rw [← hd, map_smul, LinearMap.smul_apply, hd, ha p hp, smul_zero] }
  let d := Module.finrank K T
  let b := Module.finBasis K T
  let Y : Fin d → Mat n K := fun i => (b i).val
  have hs (v : Mat n K) (hv : Tangent G v) (hz : ∀ i, D v (V (Y i)) = 0) :
      v = 0 := by
    apply h v hv
    intro u hu
    let w : T := ⟨u,hu⟩
    have e : (∑ i, b.repr w i • Y i) = u := by
      have h' := congrArg T.subtype (b.sum_repr w)
      simp only [map_sum, map_smul] at h'
      exact h'
    rw [← e]
    simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]
  refine ⟨d,Y,fun i => (b i).property,?_,hs⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  let z := fun a : Fin d → K => ∑ i, a i • b i
  have eq : z x - z y = 0 := by
    apply Subtype.ext
    change T.subtype (z x - z y) = 0
    refine hs (T.subtype (z x - z y)) (z x - z y).property ?_
    intro i
    simp only [z, map_sub, map_sum, map_smul, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, sub_eq_zero]
    have e := congrFun he i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at e
    have flip (a : Fin d → K) :
        (∑ j, a j • D (T.subtype (b j)) (V (Y i))) = ∑ j, D (Y j) (V (Y i)) * a j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [flip, flip]
    exact e
  have e := congrArg b.equivFun (sub_eq_zero.mp eq)
  have hz (a : Fin d → K) : z a = b.equivFun.symm a := (b.equivFun_symm_apply a).symm
  simpa only [hz, LinearEquiv.apply_symm_apply] using e

end

lemma adjust_class (f : R →+* K) {k : Type} [Field k] (g : R →+* k)
    (hg : Function.Surjective g) (I : Ideal (Coord n R))
    (law : GroupLaw (points I f)) (F : Coord n k) (P : Coord n R)
    (hp : map g P - F ∈ I.map (map g))
    (h : ∀ t ∈ points I f, ∀ x ∈ points I f,
      eval (fun i => (t*x*t.adjugate) i.1 i.2) (map f P) =
      eval (fun i => x i.1 i.2) (map f P)) :
    ∃ Q : Coord n R, map g Q = F ∧ ∀ t ∈ points I f, ∀ x ∈ points I f,
      eval (fun i => (t*x*t.adjugate) i.1 i.2) (map f Q) =
      eval (fun i => x i.1 i.2) (map f Q) := by
  obtain ⟨q,hq,eq⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective g hg)).mp hp
  refine ⟨P-q, by rw [map_sub, eq]; abel, fun t ht x hx => ?_⟩
  have e (z) (hz : z ∈ points I f) : eval (fun i => z i.1 i.2) (map f q) = 0 := by
    rw [eval_map]
    exact hz q hq
  rw [map_sub, map_sub, map_sub, h t ht x hx, e _ hx,
    e _ (law.2.2 _ (law.2.2 _ ht _ hx) _ (law.2.1 _ ht).2)]

theorem main : H1 → H2 → OMA.R_mo_263319_R1.H1 := by
  intro h₁ h₂ R _ _ hR hH K k _ _ _ _ f hf g hg hunit p _ hp n hn I hs
    law red law' red' good
  obtain ⟨F,hF,hB⟩ := h₁ k p hp n hn _ law' red' good
  obtain ⟨Q,hQ,hcQ⟩ := h₂ R hR hH K k f hf g hg hunit n hn I hs law red law' red' F hF
  obtain ⟨P,rfl,hP⟩ := adjust_class f g hg I law F Q hQ hcQ
  let := f.toAlgebra
  have hi := identity_section (K := K) hf I law.1
  obtain ⟨D,hd⟩ := differential R n
  obtain ⟨E,he⟩ := differential k n
  obtain ⟨W,hw⟩ := left_gradient P
  obtain ⟨V,hv⟩ := left_gradient (map g P)
  obtain ⟨T,ht⟩ := left_gradient (map f P)
  obtain ⟨d,y,hy,hm,hsep⟩ := choose_frame he (points I g) V (by
    intro v h H
    apply hB v h
    intro u hu
    have hh := H u hu
    rw [he, hv] at hh
    exact hh)
  choose Y hY hY' using fun i => lift_direction hd I hi g hg _ (hy i)
  have hv' := gradient_map g P hw hv
  have hu : IsUnit (Matrix.of fun i j => D (Y j) (W (Y i))).det := by
    rw [← hunit, pairing_map hd g he Y W V hv']
    simp only [hY]
    exact hm
  have hdet : ∀ v, Tangent (points I g) v →
      (∀ i, E v (map g (W (Y i))) = 0) → v = 0 := by
    intro v hv0 h
    apply hsep v hv0
    intro i
    have hh := h i
    rw [← hv', hY] at hh
    exact hh
  obtain ⟨z,hz,hc⟩ := build_coords hd I hi Y hY' (fun i => W (Y i))
    (detect_pairing hd g hunit I law'.1 _ he hdet) hu
  obtain ⟨A,ha⟩ := differential K n
  exact ⟨fun i => ∑ j, Y j i.1 i.2 • z j, hc, generic_result hd f I law Y hY' W T
    (gradient_map f P hw ht) (grad_conj ha law _ hP ht) hu z hz hc⟩

end
end OMA.R_mo_263319_R1_H1_R1
