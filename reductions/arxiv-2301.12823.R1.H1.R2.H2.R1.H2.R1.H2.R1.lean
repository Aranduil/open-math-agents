import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Frobenius on prime torsion via specialization

The three geometric hypotheses at the end concern only positive characteristic.
The proof uses specialization twice. First, evaluation at the affine points
specializes the generic point of the curve. This proves finiteness of prime
torsion in characteristic zero. Second, reduction of algebraic integers along
any sequence of primes tending to infinity gives an equivariant injection on
this finite group. This second argument needs no uniform integrality bound.
-/

namespace OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
open NumberField WeierstrassCurve WeierstrassCurve.Affine Filter Polynomial
open scoped Classical
noncomputable section

section Fractions
variable {R F I : Type} [CommRing R] [IsDomain R] [Field F] {K : I → Type} [∀ i, Field (K i)]
  {L : Filter I} {r : (i : I) → F → K i}

/-- Fix one fraction for each field element. Any other representation gives
the same value eventually, since each fixed nonzero denominator survives. -/
theorem specializeFractions (f : R →+* F) (hf : Function.Injective f)
    (sur : ∀ x : F, ∃ a b : R, b ≠ 0 ∧ f a / f b = x)
    (g : ∀ i, R →+* K i) (hn : ∀ a : R, a ≠ 0 → ∀ᶠ i in L, g i a ≠ 0) :
    ∃ r : (i : I) → F → K i, ((∀ z : ℤ, ∀ᶠ i in L, r i z = (z : K i)) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x-y) = r i x - r i y) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x*y) = r i x * r i y) ∧
      (∀ x : F, x ≠ 0 → ∀ᶠ i in L, r i x ≠ 0)) ∧
      ∀ a : R, ∀ᶠ i in L, r i (f a) = g i a := by
  have sur1 := sur
  choose a b hb he using sur1
  let r := fun i x => g i (a x) / g i (b x)
  have frac (c d : R) (hd : d ≠ 0) :
      ∀ᶠ i in L, r i (f c / f d) = g i c / g i d := by
    let x := f c / f d
    have e : a x * d = c * b x := by
      apply hf
      rw [map_mul, map_mul]
      exact (div_eq_div_iff ((map_ne_zero_iff f hf).mpr (hb x))
        ((map_ne_zero_iff f hf).mpr hd)).mp (he x)
    filter_upwards [hn d hd, hn _ (hb x)] with i hi hj
    exact (div_eq_div_iff hj hi).mpr (by rw [← map_mul, ← map_mul, e])
  have reg (c : R) : ∀ᶠ i in L, r i (f c) = g i c := by
    simpa using frac c 1 one_ne_zero
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, reg⟩
  · intro z
    simpa using reg z
  · intro x y
    obtain ⟨c,d,hd,rfl⟩ := sur x
    obtain ⟨u,v,hv,rfl⟩ := sur y
    have e := frac (c*v-d*u) (d*v) (mul_ne_zero hd hv)
    simp only [map_sub, map_mul] at e
    rw [div_sub_div _ _ ((map_ne_zero_iff f hf).mpr hd) ((map_ne_zero_iff f hf).mpr hv)]
    filter_upwards [e, frac c d hd, frac u v hv, hn d hd, hn v hv] with i h i1 i2 nd nv
    rw [h, i1, i2, div_sub_div _ _ nd nv]
  · intro x y
    obtain ⟨c,d,hd,rfl⟩ := sur x
    obtain ⟨u,v,hv,rfl⟩ := sur y
    have e := frac (c*u) (d*v) (mul_ne_zero hd hv)
    simp only [map_mul] at e
    rw [div_mul_div_comm]
    filter_upwards [e, frac c d hd, frac u v hv] with i h i1 i2
    rw [h, i1, i2, div_mul_div_comm]
  · intro x hx
    obtain ⟨c,d,hd,rfl⟩ := sur x
    have hc : c ≠ 0 := by rintro rfl; simp at hx
    filter_upwards [frac c d hd, hn c hc, hn d hd] with i h h1 h2
    rw [h]
    exact div_ne_zero h1 h2

end Fractions

section Transfer
variable {F I : Type} [Field F] {K : I → Type} [∀ i, Field (K i)]
  {L : Filter I} {r : (i : I) → F → K i} {x y : F} {u v : ∀ i, K i}

namespace Specializes
variable (s : ((∀ z : ℤ, ∀ᶠ i in L, r i z = (z : K i)) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x-y) = r i x - r i y) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x*y) = r i x * r i y) ∧
      (∀ x : F, x ≠ 0 → ∀ᶠ i in L, r i x ≠ 0)))
include s

lemma eq (x y : F) : ∀ᶠ i in L, r i x = r i y ↔ x = y := by
  by_cases e : x = y
  · simp [e]
  filter_upwards [s.2.1 x y, s.2.2.2 _ (sub_ne_zero.mpr e)] with i h hn
  rw [h] at hn
  simp [e, sub_ne_zero.mp hn]

lemma diff (hx : ∀ᶠ i in L, r i x = u i) (hy : ∀ᶠ i in L, r i y = v i) :
    ∀ᶠ i in L, r i (x-y) = u i - v i := by
  filter_upwards [hx, hy, s.2.1 x y] with i a b c
  rw [c, a, b]

lemma prod (hx : ∀ᶠ i in L, r i x = u i) (hy : ∀ᶠ i in L, r i y = v i) :
    ∀ᶠ i in L, r i (x*y) = u i * v i := by
  filter_upwards [hx, hy, s.2.2.1 x y] with i a b c
  rw [c, a, b]

lemma zero : ∀ᶠ i in L, r i 0 = 0 := by simpa using s.1 0
lemma one : ∀ᶠ i in L, r i 1 = 1 := by simpa using s.1 1

lemma neg (hx : ∀ᶠ i in L, r i x = u i) : ∀ᶠ i in L, r i (-x) = -u i := by
  simpa using Specializes.diff s (Specializes.zero s) hx

lemma sum (hx : ∀ᶠ i in L, r i x = u i) (hy : ∀ᶠ i in L, r i y = v i) :
    ∀ᶠ i in L, r i (x+y) = u i + v i := by
  simpa using Specializes.diff s hx (Specializes.neg s hy)

lemma quot (hx : ∀ᶠ i in L, r i x = u i) (hy : ∀ᶠ i in L, r i y = v i) :
    ∀ᶠ i in L, r i (x/y) = u i / v i := by
  by_cases e : y = 0
  · subst y
    filter_upwards [hy, (Specializes.zero s)] with i h z
    rw [← h,z,div_zero,div_zero,z]
  filter_upwards [hx, hy, s.2.2.1 (x/y) y, s.2.2.2 y e] with i a b c n
  rw [div_mul_cancel₀ _ e, a] at c
  rw [← b]
  exact (eq_div_iff n).mpr c.symm

lemma two : ∀ᶠ i in L, r i 2 = 2 := by simpa using s.1 2
lemma three : ∀ᶠ i in L, r i 3 = 3 := by simpa using s.1 3
end Specializes

omit [Field F] [∀ i, Field (K i)] in
lemma selfT (L : Filter I) (r : (i : I) → F → K i) (a : F) :
    ∀ᶠ i in L, r i a = r i a := Eventually.of_forall fun _ => rfl

variable (W : WeierstrassCurve ℤ) (s : ((∀ z : ℤ, ∀ᶠ i in L, r i z = (z : K i)) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x-y) = r i x - r i y) ∧
      (∀ x y : F, ∀ᶠ i in L, r i (x*y) = r i x * r i y) ∧
      (∀ x : F, x ≠ 0 → ∀ᶠ i in L, r i x ≠ 0)))
include s

lemma transferNeg (hx : ∀ᶠ i in L, r i x = u i) (hy : ∀ᶠ i in L, r i y = v i) :
    ∀ᶠ i in L, r i ((W.baseChange F).toAffine.negY x y) = (W.baseChange (K i)).toAffine.negY (u i) (v i) :=
  Specializes.diff s (Specializes.diff s (Specializes.neg s hy) (Specializes.prod s (s.1 W.a₁) hx)) (s.1 W.a₃)

lemma transferEqn (h : (W.baseChange F).toAffine.Nonsingular x y) :
    ∀ᶠ i in L, (W.baseChange (K i)).toAffine.Equation (r i x) (r i y) := by
  have hx := selfT L r x
  have hy := selfT L r y
  have a := Specializes.sum s (Specializes.sum s (Specializes.prod s hy hy)
      (Specializes.prod s (Specializes.prod s (s.1 W.a₁) hx) hy))
    (Specializes.prod s (s.1 W.a₃) hy)
  have b := Specializes.sum s (Specializes.sum s (Specializes.sum s (Specializes.prod s (Specializes.prod s hx hx) hx)
    (Specializes.prod s (s.1 W.a₂) (Specializes.prod s hx hx))) (Specializes.prod s (s.1 W.a₄) hx)) (s.1 W.a₆)
  have he := (equation_iff ..).mp h.1
  simp only [pow_succ, pow_zero, one_mul] at he
  filter_upwards [a,b] with i ha hb
  rw [equation_iff]
  simp only [pow_succ, pow_zero, one_mul]
  exact ha.symm.trans ((congrArg (r i) he).trans hb)

lemma transferSlope (x y z w : F) :
    ∀ᶠ i in L, r i ((W.baseChange F).toAffine.slope x z y w) =
      (W.baseChange (K i)).toAffine.slope (r i x) (r i z) (r i y) (r i w) := by
  have hx := selfT L r x
  have hy := selfT L r y
  have a := Specializes.quot s (Specializes.diff s hy (selfT L r w)) (Specializes.diff s hx (selfT L r z))
  have b := Specializes.quot s (Specializes.diff s (Specializes.sum s (Specializes.sum s
    (Specializes.prod s (Specializes.three s) (Specializes.prod s hx hx))
    (Specializes.prod s (Specializes.prod s (Specializes.two s) (s.1 W.a₂)) hx)) (s.1 W.a₄))
    (Specializes.prod s (s.1 W.a₁) hy))
    (Specializes.diff s hy (transferNeg W s hx hy))
  filter_upwards [Specializes.eq s x z, Specializes.eq s y ((W.baseChange F).toAffine.negY z w),
    transferNeg W s (selfT L r z) (selfT L r w), a, b, (Specializes.zero s)] with i e d n h k l
  rw [n] at d
  simp only [Affine.slope,e,d,sq]
  split
  · split
    · exact l
    · exact k
  · exact h

variable (good : ∀ᶠ i in L, (W.baseChange (K i)).toAffine.Δ ≠ 0)
include good

/-- A specialization preserves each fixed sum eventually. For a fixed point
and integer, whether the multiple vanishes is eventually constant. -/
theorem pointSpecialization :
    ∃ R : (i : I) → (W.baseChange F).toAffine.Point → (W.baseChange (K i)).toAffine.Point,
      (∀ i, R i 0 = 0) ∧
      (∀ x y (h : (W.baseChange F).toAffine.Nonsingular x y), ∀ᶠ i in L,
        ∃ h' : (W.baseChange (K i)).toAffine.Nonsingular (r i x) (r i y), R i (.some x y h) = .some _ _ h') ∧
      (∀ P, ∀ᶠ i in L, R i P = 0 ↔ P = 0) ∧
      (∀ P Q, ∀ᶠ i in L, R i (P+Q) = R i P + R i Q) ∧
      (∀ P (n : ℕ), ∃ D : Prop, ∀ᶠ i in L, n • R i P = 0 ↔ D) := by
  let R (i : I) (P : (W.baseChange F).toAffine.Point) : (W.baseChange (K i)).toAffine.Point :=
    match P with
    | .zero => 0
    | .some a b _ =>
      if h : (W.baseChange (K i)).toAffine.Nonsingular (r i a) (r i b) then .some _ _ h else 0
  have redSome {x y : F} (h : (W.baseChange F).toAffine.Nonsingular x y) :
      ∀ᶠ i in L, ∃ h' : (W.baseChange (K i)).toAffine.Nonsingular (r i x) (r i y),
        R i (.some x y h) = .some _ _ h' := by
    filter_upwards [good, transferEqn W s h] with i hd he
    have hn := (equation_iff_nonsingular_of_Δ_ne_zero hd).mp he
    exact ⟨hn, dif_pos hn⟩

  have redZero (P : (W.baseChange F).toAffine.Point) :
      ∀ᶠ i in L, R i P = 0 ↔ P = 0 := by
    cases P with
    | zero => exact Eventually.of_forall fun _ => iff_of_true rfl rfl
    | some x y h =>
      filter_upwards [redSome h] with i hi
      obtain ⟨h',e⟩ := hi
      rw [e]
      exact iff_of_false (Point.some_ne_zero _) (Point.some_ne_zero _)

  have redAdd (P Q : (W.baseChange F).toAffine.Point) :
      ∀ᶠ i in L, R i (P+Q) = R i P + R i Q := by
    cases P with
    | zero => simp [← Point.zero_def, show ∀ i, R i 0 = 0 from fun _ => rfl]
    | some x y h =>
      cases Q with
      | zero => simp [← Point.zero_def, show ∀ i, R i 0 = 0 from fun _ => rfl]
      | some z w k =>
        have hn := transferNeg W s (selfT L r z) (selfT L r w)
        have common : ∀ᶠ i in L, (r i x = r i z ∧ r i y = (W.baseChange (K i)).toAffine.negY (r i z) (r i w)) ↔
            (x = z ∧ y = (W.baseChange F).toAffine.negY z w) := by
          filter_upwards [Specializes.eq s x z,
            Specializes.eq s y ((W.baseChange F).toAffine.negY z w), hn] with i a b c
          rw [a, ← c,b]
        by_cases e : x = z ∧ y = (W.baseChange F).toAffine.negY z w
        · rw [Point.add_of_Y_eq e.1 e.2]
          filter_upwards [redSome h,redSome k,common] with i a b c
          obtain ⟨_,a⟩ := a
          obtain ⟨_,b⟩ := b
          rw [a,b,Point.add_of_Y_eq (c.mpr e).1 (c.mpr e).2]
        rw [Point.add_some e]
        have t := transferSlope W s x y z w
        have Xr := Specializes.diff s (Specializes.diff s (Specializes.diff s
          (Specializes.sum s (Specializes.prod s t t) (Specializes.prod s (s.1 W.a₁) t))
          (s.1 W.a₂)) (selfT L r x)) (selfT L r z)
        have Yr := transferNeg W s Xr (Specializes.sum s
          (Specializes.prod s t (Specializes.diff s Xr (selfT L r x))) (selfT L r y))
        filter_upwards [redSome h,redSome k,common,
          redSome (nonsingular_add h k e),Xr,Yr] with i a b c d u v
        obtain ⟨_,a⟩ := a
        obtain ⟨_,b⟩ := b
        obtain ⟨_,d⟩ := d
        rw [a,b,d,Point.add_some (mt c.mp e),Point.some.injEq]
        simp only [addY, negAddY, addX, sq]
        exact ⟨u,v⟩

  have redNat (P : (W.baseChange F).toAffine.Point) (n : ℕ) :
      ∀ᶠ i in L, R i (n • P) = n • R i P := by
    induction n with
    | zero => simp only [zero_smul]; exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,redAdd (n • P) P] with i a b
      rw [succ_nsmul,succ_nsmul,b,a]
  refine ⟨R,fun _ => rfl,fun _ _ => redSome,redZero,redAdd,?_⟩
  intro P n
  refine ⟨n • P = 0,?_⟩
  filter_upwards [redZero (n • P),redNat P n] with i a b
  rwa [b] at a
end Transfer

section Generic
open Affine.CoordinateRing
variable {F : Type} [Field F] {V : Affine F}

lemma xFiber (V : Affine F) (x : F) :
    {P : V.Point | P.xRep 0 = x}.Finite := by
  by_cases he : ∃ y, V.Nonsingular x y
  · obtain ⟨y,h⟩ := he
    apply (Set.finite_singleton (0 : V.Point) |>.insert (.some x y h) |>.insert (-.some x y h)).subset
    rintro (_ | ⟨u,v,k⟩) hx
    · simp [← Point.zero_def]
    change u = x at hx
    rcases (Point.X_eq_iff (h₁ := k) (h₂ := h)).mp hx with a|a
    · simp [a]
    · simp [a]
  · apply (Set.finite_singleton (0 : V.Point)).subset
    rintro (_ | ⟨u,v,k⟩) hx
    · exact rfl
    change u = x at hx
    subst u
    exact (he ⟨v,k⟩).elim

/-- The norm of a nonzero affine function is a nonzero polynomial in x.
Each root accounts for at most two affine points. The evaluator at infinity
can be arbitrary because the filter ignores any single point. -/
lemma evaluation (z : V.CoordinateRing →+* F) :
    ∃ g : V.Point → V.CoordinateRing →+* F,
      (∀ x y (h : V.Nonsingular x y),
        g (.some x y h) (CoordinateRing.mk V (C X)) = x ∧
        g (.some x y h) (CoordinateRing.mk V X) = y) ∧
      (∀ a : V.CoordinateRing, a ≠ 0 → ∀ᶠ P in cofinite, g P a ≠ 0) := by
  let atPoint {x y : F} (h : V.Nonsingular x y) : V.CoordinateRing →+* F :=
    AdjoinRoot.lift (evalRingHom x) y (by
      rw [← show evalRingHom x (C y) = y from eval_C, eval₂_at_apply]
      exact h.1)

  have atX {x y : F} (h : V.Nonsingular x y) (p : F[X]) :
      atPoint h (CoordinateRing.mk V (C p)) = p.eval x := by
    unfold atPoint CoordinateRing.mk
    rw [AdjoinRoot.lift_mk, eval₂_C]
    rfl

  have atY {x y : F} (h : V.Nonsingular x y) :
      atPoint h (CoordinateRing.mk V X) = y := by
    unfold atPoint CoordinateRing.mk
    rw [AdjoinRoot.lift_mk, eval₂_X]

  have root_norm {x y : F} (h : V.Nonsingular x y) (a : V.CoordinateRing)
      (ha : atPoint h a = 0) : (Algebra.norm F[X] a).IsRoot x := by
    obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq a
    rw [IsRoot.def, ← atX h]
    change atPoint h (AdjoinRoot.of V.polynomial _) = 0
    rw [coe_norm_smul_basis]
    rw [CoordinateRing.smul, CoordinateRing.smul, mul_one, ← map_mul (CoordinateRing.mk V),
      ← map_add (CoordinateRing.mk V)] at ha
    rw [map_mul, map_mul, ha, zero_mul]

  let g (P : V.Point) : V.CoordinateRing →+* F :=
    match P with
    | .zero => z
    | .some _ _ h => atPoint h
  refine ⟨g, ?_, ?_⟩
  · exact fun _ _ h => ⟨(atX h X).trans eval_X,atY h⟩
  intro a ha
  let : Module.Finite F[X] V.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis V)
  have hn : Algebra.norm F[X] a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hf := (finite_setOfPred_isRoot hn).preimage' (f := fun P : V.Point => P.xRep 0)
    (fun x _ => xFiber V x)
  apply eventually_cofinite.mpr
  apply (hf.insert 0).subset
  rintro (_ | ⟨x,y,h⟩) hp
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ (root_norm h a (not_not.mp hp))

end Generic

lemma delta (W : WeierstrassCurve ℤ) (F : Type) [Field F] :
    (W.baseChange F).toAffine.Δ = (W.Δ : F) := W.map_Δ (algebraMap ℤ F)

section Finiteness
variable (W : WeierstrassCurve ℤ) {F : Type} [Field F] [CharZero F]
open Affine.CoordinateRing

lemma genericEquation (hd : W.Δ ≠ 0) :
    let V := (W.baseChange F).toAffine
    let f := algebraMap V.CoordinateRing V.FunctionField
    (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.Nonsingular
      (f (CoordinateRing.mk V (C X))) (f (CoordinateRing.mk V X)) := by
  intro V f
  let j := ((f.comp (CoordinateRing.mk V)).comp C).comp (C : F →+* F[X])
  have : CharZero V.FunctionField := ⟨by
    intro a b h
    have e : j (a : F) = j (b : F) := by rw [map_natCast,map_natCast]; exact h
    exact Nat.cast_injective (R := F) (j.injective e)⟩
  have hd' : (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.Δ ≠ 0 := by
    rw [delta]
    exact_mod_cast hd
  apply (equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  rw [equation_iff']
  have h : CoordinateRing.mk V V.polynomial = 0 := AdjoinRoot.mk_self
  have k := congrArg f h
  simp only [Affine.polynomial, map_sub, map_add, map_mul, map_pow, map_zero] at k
  have cc (a : ℤ) : f (CoordinateRing.mk V (C (C (a : F)))) =
      (a : V.FunctionField) := by simp
  have c1 : f (CoordinateRing.mk V (C (C V.a₁))) =
      (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.a₁ := cc W.a₁
  have c2 : f (CoordinateRing.mk V (C (C V.a₂))) =
      (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.a₂ := cc W.a₂
  have c3 : f (CoordinateRing.mk V (C (C V.a₃))) =
      (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.a₃ := cc W.a₃
  have c4 : f (CoordinateRing.mk V (C (C V.a₄))) =
      (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.a₄ := cc W.a₄
  have c6 : f (CoordinateRing.mk V (C (C V.a₆))) =
      (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.a₆ := cc W.a₆
  rw [c1,c2,c3,c4,c6,add_mul, ← add_assoc] at k
  exact k

/-- The generic point detects the kernel away from finitely many points.
If the kernel were cofinite, translating by Q would give an intersection
between two disjoint cosets. -/
lemma finite_kernel (hd : W.Δ ≠ 0) (n : ℕ) (Q : (W.baseChange F).toAffine.Point) (hq : n • Q ≠ 0) :
    {P : (W.baseChange F).toAffine.Point | n • P = 0}.Finite := by
  let V := (W.baseChange F).toAffine
  by_cases fin : Finite V.Point
  · exact Set.toFinite _
  have : Infinite V.Point := ⟨fin⟩
  have hq0 : Q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨z⟩ : Nonempty (V.CoordinateRing →+* F) := by
    cases Q with
    | zero => exact (hq0 rfl).elim
    | some x y h => exact ⟨AdjoinRoot.lift (f := V.polynomial) (evalRingHom x) y (by
        rw [← show evalRingHom x (C y) = y from eval_C, eval₂_at_apply]
        exact h.1)⟩
  let f := algebraMap V.CoordinateRing V.FunctionField
  have sur (x : V.FunctionField) : ∃ a b : V.CoordinateRing, b ≠ 0 ∧ f a / f b = x := by
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective V.CoordinateRing x
    exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp hb,h⟩
  obtain ⟨g,ev,hn⟩ := evaluation (V := V) z
  obtain ⟨r,s,reg⟩ := specializeFractions (K := fun _ : V.Point => F) f
    (IsFractionRing.injective _ _) sur g hn
  have good : ∀ᶠ _ : V.Point in cofinite, V.Δ ≠ 0 := Eventually.of_forall fun _ => by
    rw [delta]; exact_mod_cast hd
  obtain ⟨R,_,redSome,_,_,redNat⟩ := pointSpecialization W s good
  let G : (@WeierstrassCurve.baseChange ℤ _ W V.FunctionField _ (Ring.toIntAlgebra _)).toAffine.Point :=
    .some _ _ (genericEquation (F := F) W hd)
  have generic : ∀ᶠ P in cofinite, R P G = P := by
    filter_upwards [eventually_cofinite_ne (0 : V.Point),
      redSome _ _ (genericEquation (F := F) W hd),
      reg (CoordinateRing.mk V (C X)), reg (CoordinateRing.mk V X)] with P hn he a b
    obtain ⟨_,he⟩ := he
    cases P with
    | zero => exact (hn rfl).elim
    | some x y h =>
      unfold G
      rw [he, Point.some.injEq]
      exact ⟨a.trans (ev x y h).1, b.trans (ev x y h).2⟩
  obtain ⟨D,d⟩ := redNat G n
  have stable : ∀ᶠ P : V.Point in cofinite, n • P = 0 ↔ D := by
    filter_upwards [generic,d] with P h a
    rwa [h] at a
  by_cases e : D
  · have other := (Equiv.addRight Q).injective.tendsto_cofinite.eventually stable
    obtain ⟨P,h,k⟩ := (stable.and other).exists
    have hp : n • (P+Q) = 0 := k.mpr e
    rw [smul_add, h.mpr e,zero_add] at hp
    exact (hq hp).elim
  · simpa [e,eventually_cofinite] using stable

lemma twoCoordinates (V : Affine F) (hd : V.Δ ≠ 0) (x t : F)
    (ht : t ^ 2 = V.twoTorsionPolynomial.toPoly.eval x) :
    ∃ y, V.Nonsingular x y ∧ y - V.negY x y = t := by
  refine ⟨(t - V.a₁*x - V.a₃)/2, ?_, by unfold negY; ring⟩
  rw [← equation_iff_nonsingular_of_Δ_ne_zero hd, equation_iff]
  simp [twoTorsionPolynomial, Cubic.toPoly,b₂,b₄,b₆] at ht
  linear_combination ht / 4

/-- For an odd prime use a nonzero point of order two as the witness
outside the kernel. For two use an x-coordinate off the branch locus. -/
lemma finite_torsion [IsAlgClosed F] (hd : W.Δ ≠ 0) {n : ℕ} (pr : n.Prime) :
    {P : (W.baseChange F).toAffine.Point | n • P = 0}.Finite := by
  let V := (W.baseChange F).toAffine
  have hd' : V.Δ ≠ 0 := by rw [delta]; exact_mod_cast hd
  have deg : V.twoTorsionPolynomial.toPoly.degree = 3 :=
    Cubic.degree_of_a_ne_zero (by change (4 : F) ≠ 0; norm_num)
  rcases pr.eq_two_or_odd with rfl|odd
  · have hn : V.twoTorsionPolynomial.toPoly ≠ 0 := by
      intro h
      rw [h, degree_zero] at deg
      simp at deg
    obtain ⟨x,hx⟩ := (finite_setOfPred_isRoot hn).exists_notMem
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (V.twoTorsionPolynomial.toPoly.eval x)
      (show 0 < 2 by decide)
    obtain ⟨y,h,hy⟩ := twoCoordinates V hd' x t ht
    apply finite_kernel W hd 2 (.some x y h)
    have ne : y ≠ V.negY x y := by
      intro e
      rw [sub_eq_zero.mpr e] at hy
      exact hx (show V.twoTorsionPolynomial.toPoly.eval x = 0 by rw [← ht, ← hy]; norm_num)
    rw [two_smul, Point.add_self_of_Y_ne ne]
    exact Point.some_ne_zero _
  · obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (show V.twoTorsionPolynomial.toPoly.degree ≠ 0 by
      rw [deg]; norm_num)
    obtain ⟨y,h,hy⟩ := twoCoordinates V hd' x 0 (by rw [IsRoot.def] at hx; rw [hx]; norm_num)
    apply finite_kernel W hd n (.some x y h)
    obtain ⟨k,hk⟩ := Nat.odd_iff.mpr odd
    rw [hk, add_smul, one_smul, mul_comm 2, mul_smul, two_smul,
      Point.add_self_of_Y_eq (sub_eq_zero.mp hy), smul_zero,zero_add]
    exact Point.some_ne_zero _
end Finiteness

section Arithmetic
variable {F : Type} [Field F] [CharZero F]
  {K : ℕ → Type} [∀ i, Field (K i)]
  (p : ℕ → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
  (hp : Tendsto p atTop atTop)
  (q : ∀ i, 𝓞 F →+* K i) (alg : ∀ x : F, IsAlgebraic ℤ x)

omit [CharZero F] in
include alg in
lemma clearDen (x : F) : ∃ d : ℤ, d ≠ 0 ∧ ∃ a : 𝓞 F,
    algebraMap (𝓞 F) F a = d * x := by
  obtain ⟨d,hd,h⟩ := (alg x).exists_integral_multiple
  rw [zsmul_eq_mul] at h
  exact ⟨d,hd,⟨_,h⟩,rfl⟩

omit [∀ i, Fact (p i).Prime] in
include hp in
lemma goodInt (d : ℤ) (hd : d ≠ 0) : ∀ᶠ i in atTop, (d : K i) ≠ 0 := by
  filter_upwards [hp.eventually (eventually_gt_atTop d.natAbs)] with i hi
  intro h
  have hle := Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff (K i) (p i) d).mp h) hd
  simp only [Int.natAbs_natCast] at hle
  omega

include hp alg in
lemma specializeNumbers (τ : ℕ → F ≃ₐ[ℚ] F)
    (ht : ∀ i (a : 𝓞 F), q i (τ i • a) = q i a ^ p i) :
    ∃ r : (i : ℕ) → F → K i, ((∀ z : ℤ, ∀ᶠ i in atTop, r i z = (z : K i)) ∧
      (∀ x y : F, ∀ᶠ i in atTop, r i (x-y) = r i x - r i y) ∧
      (∀ x y : F, ∀ᶠ i in atTop, r i (x*y) = r i x * r i y) ∧
      (∀ x : F, x ≠ 0 → ∀ᶠ i in atTop, r i x ≠ 0)) ∧
      ∀ x y : F, ∀ᶠ i in atTop, τ i x = y → r i y = (r i x) ^ p i := by
  let f := algebraMap (𝓞 F) F
  have inj : Function.Injective f := fun _ _ h => RingOfIntegers.ext h
  have sur (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ f a / f b = x := by
    obtain ⟨d,hd,a,ha⟩ := clearDen alg x
    refine ⟨a,d,?_,?_⟩
    · intro h
      have e := congrArg f h
      rw [map_intCast,map_zero] at e
      exact hd (Int.cast_eq_zero.mp e)
    · change f a = _ at ha
      rw [ha,map_intCast,mul_comm,mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hd)]
  have nonzero (a : 𝓞 F) (ha : a ≠ 0) : ∀ᶠ i in atTop, q i a ≠ 0 := by
    obtain ⟨d,hd,b,hb⟩ := clearDen alg (f a)⁻¹
    have e : b*a = d := by
      apply inj
      change f b = _ at hb
      rw [map_mul,hb,mul_assoc,inv_mul_cancel₀ ((map_ne_zero_iff _ inj).mpr ha),mul_one,map_intCast]
    filter_upwards [goodInt (K := K) p hp d hd] with i h
    intro he
    apply h
    rw [← map_intCast (q i), ← e, map_mul,he,mul_zero]
  obtain ⟨r,s,reg⟩ := specializeFractions (K := K) f inj sur q nonzero
  refine ⟨r,s,?_⟩
  intro x y
  obtain ⟨d,hd,a,ha⟩ := clearDen alg x
  obtain ⟨c,hc,b,hb⟩ := clearDen alg y
  change f a = _ at ha
  change f b = _ at hb
  have tx := Specializes.prod s (s.1 d) (selfT atTop r x)
  have ty := Specializes.prod s (s.1 c) (selfT atTop r y)
  filter_upwards [tx,ty,reg a,reg b,goodInt (K := K) p hp d hd,
    goodInt (K := K) p hp c hc] with i hx hy ea eb nd nc he
  have e : (c : 𝓞 F) * (τ i • a) = d * b := by
    apply inj
    rw [map_mul,map_mul,map_intCast,map_intCast,hb]
    change (c : F) * τ i (f a) = _
    rw [ha,map_mul,map_intCast,he]
    ring
  have h := congrArg (q i) e
  rw [map_mul,map_mul,map_intCast,map_intCast,ht,← ea,← eb,ha,hb,hx,hy,mul_pow] at h
  have fd : (d : K i) ^ p i = d := map_intCast (frobenius (K i) (p i)) d
  rw [fd,mul_left_comm (c : K i)] at h
  exact (mul_left_cancel₀ nc (mul_left_cancel₀ nd h)).symm

include hp alg in
/- Along any sequence of compatible residue maps in characteristics tending
to infinity, the reductions eventually give injective additive maps on all
prime torsion points at once, intertwining the two actions. -/
theorem goodReduction [IsAlgClosed F] (τ : ℕ → F ≃ₐ[ℚ] F)
    (ht : ∀ i (a : 𝓞 F), q i (τ i • a) = q i a ^ p i)
    (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) {n : ℕ} (pr : n.Prime) :
    let T := (n • AddMonoidHom.id (W.baseChange F).toAffine.Point).ker
    ∀ᶠ i in atTop, ∃ f : T →+ (W.baseChange (K i)).toAffine.Point, Function.Injective f ∧
      ∀ P Q : T, Point.map (W' := W) (τ i).toAlgHom P.val = Q.val →
        f Q = Point.map (W' := W) (frobenius (K i) (p i)).toIntAlgHom (f P) := by
  intro T
  have : Finite T := (finite_torsion (F := F) W hd pr).to_subtype
  obtain ⟨r,s,coord⟩ := specializeNumbers p hp q alg τ ht
  have gd : ∀ᶠ i in atTop, (W.baseChange (K i)).toAffine.Δ ≠ 0 := by
    simp only [delta]
    exact goodInt p hp _ hd
  obtain ⟨R,z,some,zero,add,_⟩ := pointSpecialization W s gd
  have comp (P Q : (W.baseChange F).toAffine.Point) :
      ∀ᶠ i in atTop, Point.map (W' := W) (τ i).toAlgHom P = Q →
        R i Q = Point.map (W' := W) (frobenius (K i) (p i)).toIntAlgHom (R i P) := by
    cases P with
    | zero =>
      refine Eventually.of_forall fun i e => ?_
      subst Q
      rw [← Point.zero_def,map_zero,z,map_zero]
    | some x y h =>
      cases Q with
      | zero =>
        refine Eventually.of_forall fun i e => ?_
        rw [Point.map_some] at e
        exact (Point.some_ne_zero _ e).elim
      | some u v k =>
        filter_upwards [coord x u,coord y v,some _ _ h,some _ _ k] with i a b c d e
        obtain ⟨_,c⟩ := c
        obtain ⟨_,d⟩ := d
        rw [Point.map_some,Point.some.injEq] at e
        rw [d,c,Point.map_some,Point.some.injEq]
        exact ⟨a e.1,b e.2⟩
  have h1 : ∀ᶠ i in atTop, ∀ P Q : T, R i (P.val+Q.val) = R i P.val + R i Q.val :=
    eventually_all.mpr fun P => eventually_all.mpr fun Q => add P.val Q.val
  have h2 : ∀ᶠ i in atTop, ∀ P : T, R i P.val = 0 ↔ P.val = 0 :=
    eventually_all.mpr fun P => zero P.val
  have h3 : ∀ᶠ i in atTop, ∀ P Q : T, Point.map (W' := W) (τ i).toAlgHom P.val = Q.val →
      R i Q.val = Point.map (W' := W) (frobenius (K i) (p i)).toIntAlgHom (R i P.val) :=
    eventually_all.mpr fun P => eventually_all.mpr fun Q => comp P.val Q.val
  filter_upwards [h1,h2,h3] with i ha hz he
  refine ⟨AddMonoidHom.mk' (fun P : T => R i P.val) ha, ?_, he⟩
  rw [injective_iff_map_eq_zero]
  exact fun P h => Subtype.ext ((hz P).mp h)
end Arithmetic

/- The three remaining geometric inputs concern an algebraically closed field
   of characteristic p. The two determinants are independent of the choice
   of integral lifts of the matrix entries. -/

def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], 3 < p →
    ¬ (p : ℤ) ∣ W.Δ → ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K],
    ∀ n : ℕ, n.Prime → n < p →
      ∃ P Q : (W.baseChange K).toAffine.Point, n • P = 0 ∧ n • Q = 0 ∧
        ∀ R : (W.baseChange K).toAffine.Point, n • R = 0 →
          ∃ a b : ℤ, R = a • P + b • Q

def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], 3 < p →
    ¬ (p : ℤ) ∣ W.Δ → ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K],
    ∀ n : ℕ, n.Prime → n < p →
      ∀ P Q : (W.baseChange K).toAffine.Point, n • P = 0 → n • Q = 0 →
        (∀ R : (W.baseChange K).toAffine.Point, n • R = 0 →
          ∃ a b : ℤ, R = a • P + b • Q) →
        let f := Point.map (W' := W) (frobenius K p).toIntAlgHom
        ∀ a b c d : ℤ, f P = a • P + b • Q → f Q = c • P + d • Q →
          (n : ℤ) ∣ a*d - b*c - p

def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], 3 < p →
    ¬ (p : ℤ) ∣ W.Δ → ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K],
    ∀ n : ℕ, n.Prime → n < p →
      ∀ P Q : (W.baseChange K).toAffine.Point, n • P = 0 → n • Q = 0 →
        (∀ R : (W.baseChange K).toAffine.Point, n • R = 0 →
          ∃ a b : ℤ, R = a • P + b • Q) →
        let f := Point.map (W' := W) (frobenius K p).toIntAlgHom
        ∀ a b c d : ℤ, f P = a • P + b • Q → f Q = c • P + d • Q →
          (n : ℤ) ∣ (1-a)*(1-d) - b*c - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ)

lemma characteristic {G : Type} [AddCommGroup G] (f : G →+ G) (P Q : G)
    (a b c d : ℤ) (h : f P = a • P + b • Q) (k : f Q = c • P + d • Q)
    (u v : ℤ) :
    let R := u • P + v • Q
    f (f R) + (a*d-b*c) • R = (a+d) • f R := by
  intro R
  have hP : f (f P) + (a*d-b*c) • P = (a+d) • f P := by
    rw [h,map_add,map_zsmul,map_zsmul,h,k]
    module
  have hQ : f (f Q) + (a*d-b*c) • Q = (a+d) • f Q := by
    rw [k,map_add,map_zsmul,map_zsmul,h,k]
    module
  unfold R
  simp only [map_add,map_zsmul]
  rw [eq_sub_of_add_eq hP,eq_sub_of_add_eq hQ]
  module

lemma geometric (h1 : H1) (h2 : H2) (h3 : H3)
    (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (hd : ¬ (p : ℤ) ∣ W.Δ) (K : Type) [Field K] [CharP K p] [IsAlgClosed K]
    (n : ℕ) (pr : n.Prime) (lt : n < p)
    (R : (W.baseChange K).toAffine.Point) (hr : n • R = 0) :
    let f := Point.map (W' := W) (frobenius K p).toIntAlgHom
    f (f R) + (p : ℤ) • R =
      ((p : ℤ) + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ)) • f R := by
  intro f
  obtain ⟨P,Q,hP,hQ,gen⟩ := h1 W p hp hd K n pr lt
  obtain ⟨a,b,h⟩ := gen (f P) (by rw [← map_nsmul,hP,map_zero])
  obtain ⟨c,d,k⟩ := gen (f Q) (by rw [← map_nsmul,hQ,map_zero])
  obtain ⟨u,v,e⟩ := gen R hr
  have det := h2 W p hp hd K n pr lt P Q hP hQ gen a b c d h k
  have det' := h3 W p hp hd K n pr lt P Q hP hQ gen a b c d h k
  let N : ℤ := Nat.card (W.baseChange (ZMod p)).toAffine.Point
  have tr : (n : ℤ) ∣ (a+d) - (p+1-N) := by
    convert! dvd_sub det det' using 1
    unfold N
    ring
  have same (x y : ℤ) (dxy : (n : ℤ) ∣ x-y) (S : (W.baseChange K).toAffine.Point)
      (hs : n • S = 0) : x • S = y • S := by
    obtain ⟨m,e'⟩ := dxy
    rw [← sub_eq_zero, ← sub_smul,e',mul_comm,mul_smul,natCast_zsmul,hs,smul_zero]
  rw [← same _ _ det R hr, ← same _ _ tr (f R) (by rw [← map_nsmul,hr,map_zero]), e]
  exact characteristic f P Q a b c d h k u v

lemma pullback {G D : Type} [AddCommGroup G] [AddCommGroup D] (n : ℕ)
    (u : G →+ G) (v : D →+ D) (p t : ℤ)
    (law : ∀ X : D, n • X = 0 → v (v X) + p • X = t • v X) :
    let T := (n • AddMonoidHom.id G).ker
    ∀ f : T →+ D, Function.Injective f →
      (∀ P Q : T, u P.val = Q.val → f Q = v (f P)) →
      ∀ P : G, n • P = 0 → u (u P) + p • P = t • u P := by
  intro T f inj inter P hP
  let A : T := ⟨P,hP⟩
  have hQ : n • u P = 0 := by rw [← map_nsmul,hP,map_zero]
  let B : T := ⟨u P,hQ⟩
  have hR : n • u (u P) = 0 := by rw [← map_nsmul,hQ,map_zero]
  let C : T := ⟨u (u P),hR⟩
  have hA : n • A = 0 := Subtype.ext hP
  have e : C + p • A = t • B := by
    apply inj
    rw [map_add,map_zsmul,map_zsmul,inter B C rfl,inter A B rfl]
    exact law (f A) (by rw [← map_nsmul,hA,map_zero])
  exact congrArg Subtype.val e

lemma eventualLaw (h1 : H1) (h2 : H2) (h3 : H3)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (alg : ∀ x : F, IsAlgebraic ℤ x)
    {K : ℕ → Type} [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    (p : ℕ → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
    (hp : Tendsto p atTop atTop) (q : ∀ i, 𝓞 F →+* K i) (τ : ℕ → F ≃ₐ[ℚ] F)
    (ht : ∀ i (a : 𝓞 F), q i (τ i • a) = q i a ^ p i)
    (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) {n : ℕ} (pr : n.Prime) :
    ∀ᶠ i in atTop, ∀ P : (W.baseChange F).toAffine.Point, n • P = 0 →
      let u := Point.map (W' := W) (τ i).toAlgHom
      u (u P) + (p i : ℤ) • P =
        ((p i : ℤ) + 1 - (Nat.card (W.baseChange (ZMod (p i))).toAffine.Point : ℤ)) • u P := by
  filter_upwards [goodReduction p hp q alg τ ht W hd pr, hp.eventually (eventually_gt_atTop 3),
    hp.eventually (eventually_gt_atTop n),hp.eventually (eventually_gt_atTop W.Δ.natAbs)]
    with i r gt lt big
  have nd : ¬ (p i : ℤ) ∣ W.Δ := by
    intro h
    have e := Int.natAbs_le_of_dvd_ne_zero h hd
    simp only [Int.natAbs_natCast] at e
    omega
  obtain ⟨f,inj,inter⟩ := r
  exact pullback n (Point.map (W' := W) (τ i).toAlgHom)
    (Point.map (W' := W) (frobenius (K i) (p i)).toIntAlgHom) _ _
    (geometric h1 h2 h3 W (p i) gt nd (K i) n pr lt) f inj inter

lemma residueField {F : Type} [Field F] [CharZero F] {p : ℕ} [Fact p.Prime]
    (τ : F ≃ₐ[ℚ] F) (m : Ideal (𝓞 F)) (hm : m.IsPrime) (hp : (p : 𝓞 F) ∈ m)
    (h : ∀ x : 𝓞 F, τ • x - x ^ p ∈ m) :
    ∃ (K : Type) (_field : Field K) (_closed : IsAlgClosed K) (_cp : CharP K p)
      (q : 𝓞 F →+* K), ∀ a : 𝓞 F, q (τ • a) = q a ^ p := by
  let D := 𝓞 F ⧸ m
  let K := AlgebraicClosure (FractionRing D)
  let j := (algebraMap (FractionRing D) K).comp (algebraMap D (FractionRing D))
  let q := j.comp (Ideal.Quotient.mk m)
  have ker (x : 𝓞 F) (hx : x ∈ m) : q x = 0 :=
    (congrArg j (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _)
  have cp : CharP K p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q]
    exact ker _ hp
  refine ⟨K,inferInstance,inferInstance,cp,q,?_⟩
  intro a
  have e := ker _ (h a)
  rwa [map_sub,map_pow,sub_eq_zero] at e

/-- A failure for arbitrarily large primes gives a sequence contradicting
the eventual identity. We may enlarge each residue domain to an algebraically
closed field because the target relation is tested after an injection. -/
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 W hd n pr
  by_contra! bad
  choose p prime big τ hτ P killed ne using bad
  have : ∀ i, Fact (p i).Prime := prime
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono big tendsto_id
  have res (i : ℕ) :
      ∃ (K : Type) (_field : Field K) (_closed : IsAlgClosed K) (_cp : CharP K (p i))
        (q : 𝓞 (AlgebraicClosure ℚ) →+* K),
          ∀ a : 𝓞 (AlgebraicClosure ℚ), q (τ i • a) = q a ^ p i := by
    obtain ⟨m,hm,hp',h⟩ := hτ i
    exact residueField (τ i) m hm hp' h
  choose K field closed cp q ht using res
  have alg (x : AlgebraicClosure ℚ) : IsAlgebraic ℤ x := by
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr
    exact (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
  obtain ⟨i,hi⟩ := (eventualLaw h1 h2 h3 alg (K := K) p hp q τ ht W hd pr).exists
  exact ne i (hi (P i) (killed i))

end
end OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
