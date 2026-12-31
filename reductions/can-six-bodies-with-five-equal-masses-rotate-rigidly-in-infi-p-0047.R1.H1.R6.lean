import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Equal masses: completion of four positions relative to the center of mass.
-- Extension of the four-point argument. New results: ratios, pinThird, threeFixed.
-- Uses my one-edge reduction. New: polynomialRow, affineRow and fromLine.
-- New here: implicitRow, fourthMoment and fromFourth.
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R6

-- Finite squared speeds from my submission #397903.
open Topology
open Polynomial Algebra Filter
open TrivSqZeroExt
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

private theorem smoothField (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

-- Lift the identity through dual numbers over ℝ[X], with X acting by w + ε.
private theorem tangent {K : Type} [Field K] [Algebra ℝ K] (w : K)
    (hw : Transcendental ℝ w) :
    ∃ D : K →+ K, D w = 1 ∧ (∀ r : ℝ, D (algebraMap ℝ K r) = 0) ∧
      ∀ a b, D (a * b) = a * D b + b * D a := by
  let : Algebra ℝ[X] K := (aeval w : ℝ[X] →ₐ[ℝ] K).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap ℝ[X] K) := transcendental_iff_injective.mp hw
  let F := FractionRing ℝ[X]
  let : Algebra F K := (IsFractionRing.lift (K := F) hi).toAlgebra
  let : IsScalarTower ℝ[X] F K := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hi p).symm
  let : FormallySmooth ℝ[X] F := .of_isLocalization (nonZeroDivisors ℝ[X])
  let := smoothField F K
  let := FormallySmooth.comp ℝ[X] F K
  let T := TrivSqZeroExt K K
  let z : T := ⟨w, 1⟩
  let : Algebra ℝ[X] T := (aeval z : ℝ[X] →ₐ[ℝ] T).toRingHom.toAlgebra
  let g : T →ₐ[ℝ[X]] K := {
    (fstHom ℝ K K).toRingHom with
    commutes' := fun p => (aeval_algHom_apply (fstHom ℝ K K) z p).symm }
  have hg : Function.Surjective g := fun a => ⟨⟨a,0⟩, rfl⟩
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker g.toRingHom)).trans (le_bot_iff.mp ?_)
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = (0 : TrivSqZeroExt K K)
    dsimp [T] at a b ha hb ⊢
    exact TrivSqZeroExt.ext (by rw [fst_mul, ha, zero_mul]; rfl) (by rw [snd_mul, ha, hb]; simp)
  let f := FormallySmooth.liftOfSurjective (AlgHom.id ℝ[X] K) g hg hn
  have hf (a : K) : (f a).fst = a :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id ℝ[X] K) g hg hn a
  have hc (p : ℝ[X]) : f (aeval w p) = aeval z p := f.commutes p
  refine ⟨⟨⟨fun a => (f a).snd, by simp⟩, fun a b => by simp only [map_add]; rfl⟩, ?_, ?_, ?_⟩
  · have h := hc X
    rw [aeval_X, aeval_X] at h
    exact congrArg snd h
  · intro r
    have h := hc (C r)
    rw [aeval_C, aeval_C] at h
    exact congrArg snd h
  · intro a b
    change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, snd_mul, hf, hf]
    change a * (f b).snd + (f a).snd * b = _
    rw [mul_comm _ b]

-- A polynomial cannot vanish on an ultrafilter-large part of an injective sequence.
private theorem infiniteSpeed (w : ℕ → ℝ) (hw : Function.Injective w)
    [Algebra ℝ Hyperreal] (L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal) (hL : ∀ a, L a = Hyperreal.ofSeq a) :
    Transcendental ℝ (L w) := by
  rintro ⟨p,hp,h⟩
  rw [aeval_algHom_apply, hL] at h
  have he : ∀ᶠ n in hyperfilter ℕ, (aeval w p : ℕ → ℝ) n = 0 :=
    (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ)) (f := aeval w p) (g := fun _ => 0)).mp h
  have hf := (finite_setOfPred_isRoot hp).preimage hw.injOn
  obtain ⟨n,hn,hne⟩ := (he.and (((show ∀ᶠ n in cofinite, n ∉ w ⁻¹' {x | p.IsRoot x} from by simpa [Filter.mem_cofinite] using hf).filter_mono
    (Nat.hyperfilter_le_atTop.trans Nat.cofinite_eq_atTop.ge)))).exists
  apply hne
  change p.eval (w n) = 0
  rw [← coe_aeval_eq_eval, ← show (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n) w = w n from rfl,
    aeval_algHom_apply]
  exact hn

-- Pair the two orientations of each edge in one coordinate.
private theorem testCoord {K : Type} [Field K] (m x : Fin 6 → K)
    (d : Fin 6 → Fin 6 → K) (w : K) (hs : ∀ i j, d i j = d j i)
    (hf : ∀ i, ∑ j, m j * d i j ^ 3 * (x j - x i) = -w * x i)
    (v : Fin 6 → K) :
    ∑ i, ∑ j, m i * m j * d i j ^ 3 * ((x j - x i) * (v j - v i)) =
      2 * w * ∑ i, m i * (x i * v i) := by
  let T := fun i j => m i * v i * (m j * d i j ^ 3 * (x j - x i))
  have row (i) : ∑ j, T i j = -w * (m i * (x i * v i)) := by
    dsimp [T]
    rw [← Finset.mul_sum, hf]
    ring
  have pair (i j) : m i * m j * d i j ^ 3 * ((x j - x i) * (v j - v i)) =
      -(T i j + T j i) := by
    dsimp [T]
    rw [hs i j]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  simp_rw [row, ← Finset.mul_sum]
  ring

private theorem invRate {K : Type} [Field K] [CharZero K] (D : K →+ K)
    (hm : ∀ a b, D (a * b) = a * D b + b * D a) (ho : D 1 = 0)
    (x y d : K) (h : d ^ 2 * (x ^ 2 + y ^ 2) = 1) :
    D d = -(d ^ 3 * (x * D x + y * D y)) := by
  have e := congrArg D h
  simp only [pow_two, hm, map_add, ho] at e
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  linear_combination d * e - 2 * D d * h

private theorem noVariation {K : Type} [Field K] [CharZero K] (m x y : Fin 6 → K)
    (d : Fin 6 → Fin 6 → K) (w : K) (hs : ∀ i j, d i j = d j i)
    (hd : ∀ i, d i i = 0)
    (hr : ∀ i j, i ≠ j → d i j ^ 2 * ((x j - x i)^2 + (y j - y i)^2) = 1)
    (hi : ∑ i, m i * (x i ^ 2 + y i ^ 2) = 1)
    (hx : ∀ i, ∑ j, m j * d i j ^ 3 * (x j - x i) = -w * x i)
    (hy : ∀ i, ∑ j, m j * d i j ^ 3 * (y j - y i) = -w * y i)
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + b * D a)
    (ho : D 1 = 0) (hc : ∀ i, D (m i) = 0) (hw : D w = 1) : False := by
  have test (u v : Fin 6 → K) :
      ∑ i, ∑ j, m i * m j * d i j ^ 3 *
        ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) =
        2 * w * ∑ i, m i * (x i * u i + y i * v i) := by
    simp only [mul_add, Finset.sum_add_distrib, testCoord m x d w hs hx u,
      testCoord m y d w hs hy v]
  -- Test against positions, then against their formal derivatives.
  have vir : ∑ i, ∑ j, m i * m j * d i j = 2 * w := by
    have e := test x y
    simp only [← sq, hi, mul_one] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [hd]
    linear_combination -m i * m j * d i j * hr i j h
  have rate : ∑ i, m i * (x i * D (x i) + y i * D (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    rw [mul_zero, ← ho, ← hi, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two, hm, hc, map_add]
    ring
  have dv := congrArg D vir
  rw [two_mul, map_add, hw, map_sum] at dv
  have eq := test (fun i => D (x i)) (fun i => D (y i))
  rw [rate, mul_zero] at eq
  have z : (1 : K) + 1 = -0 := by
    rw [← dv, ← eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [hd]
    have r := invRate D hm ho _ _ _ (hr i j h)
    rw [map_sub, map_sub] at r
    rw [hm, hm, hc, hc, r]
    ring
  norm_num at z

-- Lift the scalar equations pointwise, then map them into the ultrapower.
private theorem finiteSquared (μ : ℝ) :
    {w : ℝ | ∃ q, IsCentralConfig μ q ∧ ∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let w : ℕ → ℝ := fun n => (e n).val
  have hw : Function.Injective w := fun _ _ h => e.injective (Subtype.ext h)
  choose q hq hf using fun n => (e n).property
  let m : Fin 6 → ℕ → ℝ := fun i _ => mass μ i
  let x : Fin 2 → Fin 6 → ℕ → ℝ := fun k i n => q n i k
  let d : Fin 6 → Fin 6 → ℕ → ℝ := fun i j n => ‖q n j - q n i‖⁻¹
  have norm (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have force (k : Fin 2) (i : Fin 6) :
      ∑ j, m j * d i j ^ 3 * (x k j - x k i) = -w * x k i := by
    funext n
    have a := congrArg (EuclideanSpace.proj k : Vec2 →L[ℝ] ℝ) (hf n i)
    simp only [map_sum, map_smul, map_sub, smul_eq_mul] at a
    simpa [Finset.sum_apply, m, d, x, div_eq_mul_inv, inv_pow, EuclideanSpace.proj] using a
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  obtain ⟨D, hwD, hc, hm⟩ := tangent (L w) (infiniteSpeed w hw L (fun _ => rfl))
  have fe (k : Fin 2) (i : Fin 6) : ∑ j, L (m j) * L (d i j) ^ 3 *
      (L (x k j) - L (x k i)) = -L w * L (x k i) := by
    simpa only [map_sum, map_mul, map_pow, map_sub, map_neg] using congrArg L (force k i)
  refine noVariation (L ∘ m) (L ∘ x 0) (L ∘ x 1) (fun i j => L (d i j)) (L w)
    ?_ ?_ ?_ ?_ (fe 0) (fe 1) D hm ?_ (fun i => hc (mass μ i)) hwD
  · intro i j
    apply congrArg L
    funext n
    dsimp [d]
    rw [norm_sub_rev]
  · intro i
    have a : d i i = 0 := by funext n; simp [d]
    rw [a, map_zero]
  · intro i j hij
    have a : d i j ^ 2 * ((x 0 j - x 0 i)^2 + (x 1 j - x 1 i)^2) = 1 := by
      funext n
      have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hq n).1.ne hij.symm))
      have b := inv_mul_cancel₀ (pow_ne_zero 2 h)
      rw [← inv_pow, norm] at b
      exact b
    simpa only [Function.comp_apply, map_mul, map_pow, map_add, map_sub, map_one] using congrArg L a
  · have a : ∑ i, m i * (x 0 i ^ 2 + x 1 i ^ 2) = 1 := by
      funext n
      simpa [Finset.sum_apply, m, x, norm] using (hq n).2.2.1
    simpa only [Function.comp_apply, map_sum, map_mul, map_pow, map_add, map_one] using congrArg L a
  · simpa using hc 1
-- Eliminate p = xy, with x and y the distances to the two missing bodies.
private theorem pairRoots (s c f : ℝ) (hs : 0 < s) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      x^2+y^2 = s → (x^2+c)/x^3+(y^2+c)/y^3 = f →
      x^2 ∈ S ∧ y^2 ∈ S := by
  classical
  let P : ℝ[X] := C (f^2)*X^6 - (C s+2*X)*(X^2+C c*(C s-X))^2
  have hn : P ≠ 0 := by
    intro e
    by_cases h : c = 0
    · have a := congrArg (Polynomial.eval (1 : ℝ)) e
      have b := congrArg (Polynomial.eval (-1 : ℝ)) e
      norm_num [P,h] at a b
      linarith
    have a := congrArg (Polynomial.eval (0 : ℝ)) e
    simp [P,h,hs.ne'] at a
  let Q := fun p : ℝ => (X : ℝ[X])^2-C s*X+C (p^2)
  let T : Set ℝ := ↑P.roots.toFinset
  have ft : T.Finite := Finset.finite_toSet _
  refine ⟨⋃ p ∈ T, (↑(Q p).roots.toFinset : Set ℝ),
    ft.biUnion (fun p _ => Finset.finite_toSet _),?_⟩
  intro x y hx hy eq force
  have id : f*(x*y)^3 = (x+y)*((x*y)^2+c*(s-x*y)) := by
    rw [← force,← eq]
    field_simp
    ring
  have t : x*y ∈ T := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change P.eval (x*y) = 0
    simp only [P,eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_sub,eval_ofNat]
    rw [show (x*y)^6 = ((x*y)^3)^2 by ring,← mul_pow,id,mul_pow,
      show (x+y)^2 = s+2*(x*y) by linarith,sub_self]
  have nq : Q (x*y) ≠ 0 := by
    intro e
    have a := congrArg (Polynomial.eval (0 : ℝ)) e
    simp [Q,hx.ne',hy.ne'] at a
  constructor <;> apply Set.mem_biUnion t <;> apply Multiset.mem_toFinset.mpr <;>
    apply (Polynomial.mem_roots nq).mpr <;>
    simp [Polynomial.IsRoot,Q,← eq] <;> ring

private theorem unitMass (i : Fin 6) : mass 1 i = 1 := by simp [mass]

private theorem splitSix {E : Type} [AddCommMonoid E] (F : Fin 6 → E) :
    ∑ i, F i = F 0 + F 1 + F 2 + F 3 + (F 4 + F 5) := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem pairForce (a b F : Vec2) (c : ℝ)
    (hc : inner ℝ a b = c) (hf : (1/‖a‖^3) • a + (1/‖b‖^3) • b = F) :
    (‖a‖^2+c)/‖a‖^3 + (‖b‖^2+c)/‖b‖^3 = inner ℝ F (a+b) := by
  rw [← hf,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm a b,hc]
  ring

theorem fourFixed (p : Fin 6 → Vec2) (w : ℝ) :
    {d | ∃ q, IsCentralConfig 1 q ∧ (∀ i : Fin 6, i < 4 → q i = p i) ∧
      (∀ i, ∑ j : Fin 6, (mass 1 j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      d = squaredDistanceVector q}.Finite := by
  classical
  let U := -(p 0+p 1+p 2+p 3)
  let M := 1-(‖p 0‖^2+‖p 1‖^2+‖p 2‖^2+‖p 3‖^2)
  let s := fun i => M + 2*‖p i‖^2 - 2*inner ℝ U (p i)
  let c := fun i => (‖U-p i-p i‖^2-s i)/2
  let G := fun i j => (1/‖p j-p i‖^3) • (p j-p i)
  let F := fun i => -w • p i - (G i 0+G i 1+G i 2+G i 3)
  let f := fun i => inner ℝ (F i) (U-p i-p i)
  have ex (i : Fin 6) : ∃ S : Set ℝ, S.Finite ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      x^2+y^2 = s i → (x^2+c i)/x^3+(y^2+c i)/y^3 = f i →
      x^2 ∈ S ∧ y^2 ∈ S := by
    by_cases h : 0 < s i
    · exact pairRoots _ _ _ h
    refine ⟨∅,Set.finite_empty,?_⟩
    intro x y hx hy e
    exact (h (e ▸ (show 0 < x^2+y^2 by positivity))).elim
  choose S hs using ex
  let T := (⋃ i, S i) ∪ Set.range (fun ij : Fin 6 × Fin 6 => ‖p ij.1-p ij.2‖^2) ∪
    {2*M-‖U‖^2}
  have ft : T.Finite := ((Set.finite_iUnion (fun i => (hs i).1)).union
    (Set.finite_range _)).union (Set.finite_singleton _)
  let := ft.fintype
  refine (Set.finite_range (fun v : PairIdx → T => fun i => (v i : ℝ))).subset ?_
  rintro _ ⟨q,hq,hp,hf,rfl⟩
  have sum : q 4+q 5 = U := by
    have e := hq.2.1
    rw [splitSix] at e
    simp only [unitMass,one_smul,hp 0 (by decide),hp 1 (by decide),
      hp 2 (by decide),hp 3 (by decide)] at e
    exact eq_neg_of_add_eq_zero_right e
  have inertia : ‖q 4‖^2+‖q 5‖^2 = M := by
    have e := hq.2.2.1
    rw [splitSix] at e
    simp only [unitMass,one_mul,hp 0 (by decide),hp 1 (by decide),
      hp 2 (by decide),hp 3 (by decide)] at e
    unfold M
    linarith
  have atRow (i : Fin 6) (hi : i < 4) :
      ‖q 4-q i‖^2 ∈ S i ∧ ‖q 5-q i‖^2 ∈ S i := by
    have v : q 4-q i + (q 5-q i) = U-p i-p i := by rw [← sum,hp i hi]; abel
    have a : ‖q 4-q i‖^2 + ‖q 5-q i‖^2 = s i := by
      unfold s
      rw [← sum,← inertia,hp i hi,norm_sub_sq_real,norm_sub_sq_real,inner_add_left]
      ring
    have b : inner ℝ (q 4-q i) (q 5-q i) = c i := by
      unfold c
      rw [← v,norm_add_sq_real,← a]
      ring
    have g := hf i
    rw [splitSix] at g
    simp only [unitMass,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),
      hp 3 (by decide)] at g
    have gg : (1/‖q 4-q i‖^3) • (q 4-q i) + (1/‖q 5-q i‖^3) • (q 5-q i) = F i := by
      unfold F G
      rw [← hp i hi]
      exact eq_sub_of_add_eq' g
    apply (hs i).2 _ _ (norm_sub_pos_iff.mpr (hq.1.ne (by omega)))
      (norm_sub_pos_iff.mpr (hq.1.ne (by omega))) a
    rw [pairForce _ _ _ _ b gg,v]
  have mem (ij : PairIdx) : squaredDistanceVector q ij ∈ T := by
    obtain ⟨⟨i,j⟩,h⟩ := ij
    change i < j at h
    change ‖q i-q j‖^2 ∈ T
    by_cases hj : j < 4
    · rw [hp i (by omega),hp j hj]
      exact .inl (.inr ⟨(i,j),rfl⟩)
    by_cases hi : i < 4
    · rw [norm_sub_rev]
      apply Or.inl
      apply Or.inl
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      rcases (show j = 4 ∨ j = 5 by omega) with rfl | rfl
      · exact (atRow i hi).1
      · exact (atRow i hi).2
    have ei : i = 4 := by omega
    have ej : j = 5 := by omega
    apply Or.inr
    change ‖q i-q j‖^2 = 2*M-‖U‖^2
    rw [ei,ej,← sum,← inertia,norm_sub_sq_real,norm_add_sq_real]
    ring
  exact ⟨fun i => ⟨_,mem i⟩,rfl⟩

-- No angular speed needs to be prescribed.
theorem finiteCompletions (p : Fin 6 → Vec2) :
    {d | ∃ q, IsCentralConfig 1 q ∧ (∀ i : Fin 6, i < 4 → q i = p i) ∧
      d = squaredDistanceVector q}.Finite := by
  refine ((finiteSquared 1).biUnion (fun w _ => fourFixed p w)).subset ?_
  rintro _ ⟨q,hq,eq,rfl⟩
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i : Fin 6) : ∑ j : Fin 6,
      (mass 1 j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(ω ^ 2) • q i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa using hf i
  exact Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ ⟨q,hq,eq,force,rfl⟩

private theorem relabel {q : Fin 6 → Vec2} (h : IsCentralConfig 1 q)
    (u : Equiv.Perm (Fin 6)) : IsCentralConfig 1 (q ∘ u) := by
  obtain ⟨inj,cm,unit,ω,pos,hf⟩ := h
  refine ⟨inj.comp u.injective,?_,?_,ω,pos,?_⟩
  · simp only [unitMass,one_smul,Function.comp_apply] at cm ⊢
    exact (Equiv.sum_comp u q).trans cm
  · simp only [unitMass,one_mul,Function.comp_apply] at unit ⊢
    exact (Equiv.sum_comp u (fun i => ‖q i‖^2)).trans unit
  intro i
  let F := fun j => (1 / ‖q j-q (u i)‖^3) • (q j-q (u i))
  have a : ∑ j, F j = -(ω^2) • q (u i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (u i))]
    simpa [F,unitMass] using hf (u i)
  have b := (Equiv.sum_comp u F).trans a
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at b
  simpa [F,unitMass] using b

private theorem back (u : Equiv.Perm (Fin 6)) :
    ∃ B : (PairIdx → ℝ) → PairIdx → ℝ, ∀ q : Fin 6 → Vec2,
      B (squaredDistanceVector (q ∘ u)) = squaredDistanceVector q := by
  let idx := fun ij : PairIdx =>
    if h : u.symm ij.val.1 < u.symm ij.val.2 then
      (⟨(u.symm ij.val.1,u.symm ij.val.2),h⟩ : PairIdx)
    else ⟨(u.symm ij.val.2,u.symm ij.val.1),lt_of_le_of_ne (le_of_not_gt h)
      (u.symm.injective.ne (ne_of_lt ij.property).symm)⟩
  refine ⟨fun d i => d (idx i),?_⟩
  intro q
  funext i
  dsimp [idx]
  split <;> simp [squaredDistanceVector,norm_sub_rev]


-- Two distances y coincide, the third x differs. Clear denominators in
-- the squared norm of y^3 F - W, where W is the sum of the three offsets.
private theorem ratios (s : ℝ) (W F : Vec2) (hs : 0 < s) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      x^2 + 2*y^2 = s →
      ‖y^3 • F - W‖^2 = (y^3/x^3-1)^2*x^2 → x/y ∈ T := by
  classical
  let D : ℝ[X] := 2+X^2
  let H : ℝ[X] := X^4*(C (s^3*‖F‖^2)+D^3*C (‖W‖^2)) -
    (1-X^3)^2*C s*D^2
  let P := H^2-4*X^8*C (s^3)*D^3*C ((inner ℝ F W)^2)
  have hn : P ≠ 0 := by
    intro e
    have a := congrArg (Polynomial.eval (0 : ℝ)) e
    norm_num [P,H,D,hs.ne'] at a
  refine ⟨↑P.roots.toFinset,Finset.finite_toSet _,?_⟩
  intro x y hx hy e h
  let t := x/y
  let d := 2+t^2
  have ht : 0 < t := by unfold t; positivity
  have xt : x = t*y := (div_mul_cancel₀ _ hy.ne').symm
  have sd : s = d*y^2 := by
    rw [← e,xt]
    unfold d
    ring
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < y^3),
    real_inner_smul_left,xt] at h
  have e1 : t^4*(y^6*‖F‖^2+‖W‖^2)-(1-t^3)^2*y^2 =
      2*t^4*y^3*inner ℝ F W := by
    field_simp at h
    linarith only [h]
  have e2 : H.eval t = 2*t^4*y^3*inner ℝ F W*d^3 := by
    have de : D.eval t = d := by simp [D,d]
    simp only [H,eval_mul,eval_pow,eval_sub,eval_add,eval_one,eval_X,eval_C,de,sd]
    linear_combination d^3*e1
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  change P.eval t = 0
  have de : D.eval t = d := by simp [D,d]
  simp only [P,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_X,eval_C,e2,de,sd]
  ring

private theorem pinThird (s : ℝ) (W F : Vec2) :
    ∃ T : Set Vec2, T.Finite ∧ ∀ a b c : Vec2, 0 < ‖a‖ → 0 < ‖b‖ →
      ‖b‖ = ‖c‖ → ‖a‖ ≠ ‖b‖ → a+b+c = W →
      ‖a‖^2+‖b‖^2+‖c‖^2 = s →
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F → a ∈ T := by
  by_cases hs : 0 < s
  swap
  · refine ⟨∅,Set.finite_empty,?_⟩
    intro a b c ha hb _ _ _ e
    exact (hs (e ▸ (show 0 < ‖a‖^2+‖b‖^2+‖c‖^2 by positivity))).elim
  obtain ⟨T,ft,ht⟩ := ratios s W F hs
  let y := fun t : ℝ => Real.sqrt (s/(2+t^2))
  let v := fun t : ℝ => ((y t)^3/(t*y t)^3-1)⁻¹ • ((y t)^3 • F-W)
  refine ⟨v '' T,ft.image v,?_⟩
  intro a b c ha hb bc ab sum eq force
  rw [← bc] at eq force
  have E : ‖a‖^2+2*‖b‖^2 = s := by linarith
  have k : ‖b‖^3 • F-W = (‖b‖^3/‖a‖^3-1) • a := by
    rw [← force,← sum,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
      mul_one_div,mul_one_div,div_self (by positivity : ‖b‖^3 ≠ 0),one_smul,one_smul,
      sub_smul,one_smul]
    abel
  have n : ‖b‖^3/‖a‖^3-1 ≠ 0 := by
    intro h
    have e := (div_eq_one_iff_eq (by positivity : ‖a‖^3 ≠ 0)).mp (sub_eq_zero.mp h)
    exact ab ((pow_left_inj₀ ha.le hb.le (by decide : (3:ℕ) ≠ 0)).mp e.symm)
  have yt : y (‖a‖/‖b‖) = ‖b‖ := by
    unfold y
    conv => rhs; rw [← Real.sqrt_sq hb.le]
    congr 1
    field_simp
    linarith only [E]
  refine ⟨‖a‖/‖b‖,ht _ _ ha hb E ?_,?_⟩
  · rw [k,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  · unfold v
    rw [yt,div_mul_cancel₀ _ hb.ne',k,inv_smul_smul₀ n]
private theorem rowIdentity (q : Fin 6 → Vec2) (c : Fin 6 → ℝ)
    (hc : ∑ j, c j • q j = 0) (i : Fin 6) :
    ∑ j, c j * ‖q j - q i‖ ^ 2 =
      (∑ j, c j * ‖q j‖ ^ 2) + (∑ j, c j) * ‖q i‖ ^ 2 := by
  have h := congrArg (fun z => inner ℝ z (q i)) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  have z : ∑ j, c j * (2 * inner ℝ (q j) (q i)) = 0 := by
    simp_rw [mul_left_comm (c _) 2, ← Finset.mul_sum, h, mul_zero]
  linarith


private theorem splitThree {E : Type} [AddCommMonoid E] (F : Fin 6 → E) :
    ∑ i, F i = F 0 + F 1 + F 2 + (F 3 + F 4 + F 5) := by
  simp [Fin.sum_univ_succ,add_assoc]

-- At any of the fixed positions exactly two equal distances to the
-- remaining bodies suffice. The exceptional (third) label need not be known.
theorem threeFixed (p : Fin 6 → Vec2) :
    ∃ T : Set Vec2, T.Finite ∧
    ∀ q, IsCentralConfig 1 q → (∀ i : Fin 6, i < 3 → q i = p i) →
    ∀ i : Fin 6, i < 3 →
      let x := ‖q 3-q i‖
      let y := ‖q 4-q i‖
      let z := ‖q 5-q i‖
      ((y = z ∧ x ≠ y) ∨ (x = z ∧ y ≠ x) ∨ (x = y ∧ z ≠ x)) →
      ∃ j : Fin 6, 3 ≤ j ∧ q j ∈ T := by
  let d := fun i j => p j-p i
  let G := fun i j => (1/‖d i j‖^3) • d i j
  let W := fun i => -(6:ℝ) • p i - (d i 0+d i 1+d i 2)
  let F := fun (w : ℝ) i => -w • p i - (G i 0+G i 1+G i 2)
  let s := fun i => 1+6*‖p i‖^2-(‖d i 0‖^2+‖d i 1‖^2+‖d i 2‖^2)
  choose T hT using fun (w : ℝ) (i : Fin 6) => pinThird (s i) (W i) (F w i)
  refine ⟨_,(finiteSquared 1).biUnion (fun w _ => Set.finite_iUnion
    (fun i => (hT w i).1.image (fun a => a + p i))),?_⟩
  intro q hq hp i hi x y z cases
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (k : Fin 6) : ∑ j : Fin 6,
      (mass 1 j / ‖q j - q k‖ ^ 3) • (q j - q k) = -(ω ^ 2) • q k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simpa using hf k
  let a := fun j => q j-q i
  let g := fun j => (1/‖a j‖^3) • a j
  have sum : a 3+a 4+a 5 = W i := by
    have cm := hq.2.1
    simp only [unitMass,one_smul] at cm
    have e : ∑ j, (q j-q i) = -(6:ℝ) • q i := by
      rw [Finset.sum_sub_distrib,cm]
      simp [neg_smul,← Nat.cast_smul_eq_nsmul ℝ]
    rw [splitThree,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold W d
    rw [← hp i hi] -- also affects the target anchor
    exact eq_sub_of_add_eq' e
  have inertia : ‖a 3‖^2+‖a 4‖^2+‖a 5‖^2 = s i := by
    have e := rowIdentity q (mass 1) hq.2.1 i
    rw [hq.2.2.1,splitThree] at e
    simp only [unitMass,one_mul,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at e
    unfold s d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have fieldEq : g 3+g 4+g 5 = F (ω^2) i := by
    have e := force i
    rw [splitThree] at e
    simp only [unitMass,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold F G d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have pos (j : Fin 6) (hj : 3 ≤ j) : 0 < ‖a j‖ :=
    norm_sub_pos_iff.mpr (hq.1.ne (by omega))
  have useT (j : Fin 6) (_hj : 3 ≤ j) (h : a j ∈ T (ω^2) i) :
      q j ∈ ⋃ w ∈ {w : ℝ | ∃ q, IsCentralConfig 1 q ∧ ∀ i : Fin 6, ∑ j : Fin 6,
        (mass 1 j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i},
          ⋃ k, (fun v => v + p k) '' T w k := by
    refine Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ (Set.mem_iUnion.mpr ⟨i,a j,h,?_⟩)
    simp [a,← hp i hi]
  have pin := (hT (ω^2) i).2
  rcases cases with ⟨bc,ab⟩ | ⟨ac,ba⟩ | ⟨ab,ca⟩
  · exact ⟨3,le_rfl,useT 3 le_rfl (pin _ _ (a 5) (pos 3 le_rfl) (pos 4 (by decide))
      bc ab sum inertia fieldEq)⟩
  · refine ⟨4,by decide,useT 4 (by decide) (pin _ _ (a 5) (pos 4 (by decide))
      (pos 3 le_rfl) ac ba ?_ ?_ ?_)⟩
    · rw [add_comm (a 4)]; exact sum
    · rw [add_comm (‖a 4‖^2)]; exact inertia
    · change g 4+g 3+g 5 = _
      rw [add_comm (g 4)]; exact fieldEq
  · refine ⟨5,by decide,useT 5 (by decide) (pin _ _ (a 4) (pos 5 (by decide))
      (pos 3 le_rfl) ab ca ?_ ?_ ?_)⟩
    · rw [← sum]; abel
    · rw [← inertia]; ring
    · change g 5+g 3+g 4 = _
      rw [← fieldEq]; abel
private theorem planar (W U c : Vec2) :
    ‖W‖^2 * (inner ℝ U c)^2 - 2*inner ℝ W U*inner ℝ W c*inner ℝ U c +
      ‖U‖^2*(inner ℝ W c)^2 = ‖c‖^2*(‖W‖^2*‖U‖^2-(inner ℝ W U)^2) := by
  simp [EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two,Real.norm_eq_abs]
  ring

private theorem project (W U a b c : Vec2) (D Y Z B L J K N E G R x : ℝ)
    (hy : Y ≠ 0) (ya : ‖a‖ = x) (yb : D*‖b‖ = Y) (zc : D*‖c‖ = Z)
    (s : a+b+c = W) (f : B • b = Y^3 • (Z^3 • U - L • c))
    (j : J = Y^3*L-B) (k : K = 2*Y^4*D^2*Z^3*L)
    (n : N = Y^4*(D^2*Z^6*‖U‖^2+L^2*Z^2)-B^2)
    (e : E = D^2*(B^2*x^2-B^2*‖W‖^2+2*B*Y^3*Z^3*inner ℝ W U-Y^6*Z^6*‖U‖^2)-J^2*Z^2)
    (g : G = 2*D^2*J*B) (r : R = K*E+2*D^2*J*Y^3*Z^3*N) :
    N = K*inner ℝ U c ∧ R = G*K*inner ℝ W c := by
  have n1 := congrArg (fun v => D^2*‖v‖^2) f
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right] at n1
  have hN : N = K*inner ℝ U c := by
    rw [n,k]
    apply mul_left_cancel₀ (pow_ne_zero 2 hy)
    linear_combination -n1 + B^2 * (congrArg (fun t => t^2) yb) -
      Y^6*L^2 * (congrArg (fun t => t^2) zc)
  have va : B • a = B • W - (Y^3*Z^3) • U + J • c := by
    rw [← s,j,smul_add,smul_add,f,smul_sub,smul_smul,smul_smul,sub_smul]
    abel
  have n2 := congrArg (fun v => D^2*‖v‖^2) va
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ya] at n2
  have hE : E = G*inner ℝ W c - 2*D^2*J*Y^3*Z^3*inner ℝ U c := by
    rw [e,g]
    linear_combination n2 + J^2*(congrArg (fun t => t^2) zc)
  refine ⟨hN,?_⟩
  rw [r,hN,hE]
  ring

private theorem param (y z r : ℝ) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r)
    (h : y^2+z^2=r^2) :
    ∃ t : ℝ, (1+t^2)*y=2*r*t ∧ (1+t^2)*z=r*(1-t^2) := by
  refine ⟨y/(r+z),?_,?_⟩
  · field_simp
    linarith only [h]
  · field_simp
    linear_combination (r+z)*h

private theorem scaleForce (a b c F : Vec2) (x D Y Z : ℝ)
    (ha : ‖a‖ = x) (hb : D*‖b‖ = Y) (hc : D*‖c‖ = Z)
    (hx : 0 < x) (pb : 0 < ‖b‖) (pc : 0 < ‖c‖)
    (f : (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F) :
    ((x^3*D^3-Y^3)*Z^3) • b =
    Y^3 • (Z^3 • (x^3 • F - (a+b+c)) - (x^3*D^3-Z^3) • c) := by
  rw [← f,ha,← hb,← hc]
  ext i
  simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

private theorem vanish (W U c : Vec2) (D Z K N G R : ℝ)
    (zc : D*‖c‖ = Z) (h : N = K*inner ℝ U c ∧ R = G*K*inner ℝ W c) :
    D^2*(‖W‖^2*(G*N)^2-2*inner ℝ W U*R*(G*N)+‖U‖^2*R^2) -
      Z^2*(G*K)^2*(‖W‖^2*‖U‖^2-(inner ℝ W U)^2) = 0 := by
  rw [← zc,h.1,h.2]
  linear_combination D^2*(G*K)^2*(planar W U c)

-- W is the known sum of the three displacement vectors. F is the residual force.
-- One prescribed distance x suffices for finiteness of both remaining distances.
theorem oneDistance (W F : Vec2) (x s : ℝ) (hw : W ≠ 0) :
    {yz : ℝ × ℝ | ∃ a b c : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖ = x ∧ ‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F ∧
      yz = (‖b‖,‖c‖)}.Finite := by
  classical
  by_cases pos : 0 < x ∧ 0 < s
  swap
  · apply Set.finite_empty.subset
    rintro _ ⟨a,b,c,pa,pb,pc,rfl,rfl,_⟩
    exact (pos ⟨pa,by positivity⟩).elim
  obtain ⟨hx,hs⟩ := pos
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  let U := x^3 • F - W
  let D : ℝ[X] := 1+X^2
  let Y : ℝ[X] := 2*C r*X
  let Z : ℝ[X] := C r*(1-X^2)
  let B := (C (x^3)*D^3-Y^3)*Z^3
  let L := C (x^3)*D^3-Z^3
  let J := Y^3*L-B
  let K := 2*Y^4*D^2*Z^3*L
  let N := Y^4*(D^2*Z^6*C (‖U‖^2)+L^2*Z^2)-B^2
  let E := D^2*(B^2*C (x^2)-B^2*C (‖W‖^2)+2*B*Y^3*Z^3*C (inner ℝ W U)-
    Y^6*Z^6*C (‖U‖^2))-J^2*Z^2
  let G := 2*D^2*J*B
  let R := K*E+2*D^2*J*Y^3*Z^3*N
  let P := D^2*(C (‖W‖^2)*(G*N)^2-2*C (inner ℝ W U)*R*(G*N)+C (‖U‖^2)*R^2) -
    Z^2*(G*K)^2*C (‖W‖^2*‖U‖^2-(inner ℝ W U)^2)
  have hn : P ≠ 0 := by
    intro e
    have q := congrArg (Polynomial.eval (0 : ℝ)) e
    simp [P,R,G,K,N,J,B,D,Y,Z,hx.ne',hr.ne',hw] at q
  let T : Set ℝ := ↑P.roots.toFinset
  have ft : T.Finite := Finset.finite_toSet _
  refine (ft.image (fun t => (Y.eval t / D.eval t,Z.eval t / D.eval t))).subset ?_
  rintro _ ⟨a,b,c,pa,pb,pc,ha,eq,sum,f,rfl⟩
  obtain ⟨t,yt,zt⟩ := param _ _ r pb pc hr (eq.trans (Real.sq_sqrt hs.le).symm)
  have dt : 0 < D.eval t := by simp [D]; positivity
  have yb : D.eval t*‖b‖ = Y.eval t := by simpa [D,Y] using yt
  have zc : D.eval t*‖c‖ = Z.eval t := by simpa [D,Z] using zt
  refine ⟨t,?_,by dsimp only; rw [← yb,← zc,mul_div_cancel_left₀ _ dt.ne',mul_div_cancel_left₀ _ dt.ne']⟩
  have h := project W U a b c (D.eval t) (Y.eval t) (Z.eval t) (B.eval t) (L.eval t)
    (J.eval t) (K.eval t) (N.eval t) (E.eval t) (G.eval t) (R.eval t) x
    (by rw [← yb]; positivity) ha yb zc sum
    (by
      have g := scaleForce a b c F x _ _ _ ha yb zc hx pb pc f
      rw [sum] at g
      simpa only [B,L,eval_sub,eval_mul,eval_pow,eval_C] using g)
    (by simp only [J,eval_sub,eval_mul,eval_pow])
    (by simp only [K,eval_mul,eval_pow,eval_ofNat])
    (by simp only [N,eval_add,eval_sub,eval_mul,eval_pow,eval_C])
    (by simp only [E,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat])
    (by simp only [G,eval_mul,eval_pow,eval_ofNat])
    (by simp only [R,eval_add,eval_mul,eval_pow,eval_ofNat])
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  change P.eval t = 0
  simp only [P,eval_mul,eval_sub,eval_add,eval_C,eval_pow,eval_ofNat]
  exact vanish W U c _ _ _ _ _ _ zc h

private theorem circle (W : Vec2) (z t : ℝ) (hw : W ≠ 0) :
    {c : Vec2 | ‖c‖ = z ∧ inner ℝ W c = t}.Finite := by
  let det := fun c : Vec2 => W 0*c 1-W 1*c 0
  have id (c : Vec2) : (det c)^2+(inner ℝ W c)^2 = ‖W‖^2*‖c‖^2 := by
    simp [det,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two,Real.norm_eq_abs]
    ring
  let v := Real.sqrt (‖W‖^2*z^2-t^2)
  have f : (det '' {c : Vec2 | ‖c‖ = z ∧ inner ℝ W c = t}).Finite := by
    apply (Set.finite_singleton (-v) |>.insert v).subset
    rintro _ ⟨c,⟨hc,he⟩,rfl⟩
    have eq : v = |det c| := by
      unfold v
      rw [← hc,← he,← id,add_sub_cancel_right,Real.sqrt_sq_eq_abs]
    change det c = v ∨ det c = -v
    rw [eq]
    rcases le_total 0 (det c) with a|a
    · exact .inl (abs_of_nonneg a).symm
    · exact .inr (by rw [abs_of_nonpos a,neg_neg])
  apply Set.Finite.of_finite_image f
  intro c hc d hd e
  have h := id (c-d)
  rw [inner_sub_right,hc.2,hd.2,sub_self,show det (c-d) = 0 by
    simp only [det,PiLp.sub_apply] at e ⊢
    linarith only [e]] at h
  by_contra n
  have hp := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr n)))
  linarith

private theorem fixedLengths (W F : Vec2) (x y z : ℝ) (hw : W ≠ 0) :
    {c : Vec2 | ∃ a b : Vec2, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ‖a‖ = x ∧ ‖b‖ = y ∧ ‖c‖ = z ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F}.Finite := by
  let U := x^3 • F - W
  let B := (x^3*1^3-y^3)*z^3
  let L := x^3*1^3-z^3
  let J := y^3*L-B
  let K := 2*y^4*1^2*z^3*L
  let N := y^4*(1^2*z^6*‖U‖^2+L^2*z^2)-B^2
  let E := 1^2*(B^2*x^2-B^2*‖W‖^2+2*B*y^3*z^3*inner ℝ W U-y^6*z^6*‖U‖^2)-J^2*z^2
  let G := 2*1^2*J*B
  let R := K*E+2*1^2*J*y^3*z^3*N
  apply (circle W z (R/(G*K)) hw).subset
  rintro c ⟨a,b,hx,hy,hz,xy,xz,yz,ha,hb,hc,s,f⟩
  have diff (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (h : a ≠ b) : a^3-b^3 ≠ 0 :=
    sub_ne_zero.mpr (fun e => h ((pow_left_inj₀ pa.le pb.le (by decide : (3:ℕ) ≠ 0)).mp e))
  have bn : B ≠ 0 := by simpa [B] using mul_ne_zero (diff x y hx hy xy) (pow_ne_zero 3 hz.ne')
  have ln : L ≠ 0 := by simpa [L] using diff x z hx hz xz
  have jn : J ≠ 0 := by
    rw [show J = x^3*(y^3-z^3) by unfold J B L; ring]
    exact mul_ne_zero (pow_ne_zero 3 hx.ne') (diff y z hy hz yz)
  have nz : G*K ≠ 0 := by unfold G K; positivity
  have fb := scaleForce a b c F x 1 y z ha (by simpa using hb) (by simpa using hc) hx
    (hb.symm ▸ hy) (hc.symm ▸ hz) f
  rw [s] at fb
  have h := project W U a b c 1 y z B L J K N E G R x hy.ne' ha
    (by simpa using hb) (by simpa using hc) s fb rfl rfl rfl rfl rfl rfl
  exact ⟨hc,(eq_div_iff nz).mpr (by rw [h.2,mul_comm])⟩

theorem oneEdge (W F : Vec2) (x s : ℝ) (hw : W ≠ 0) :
    {c : Vec2 | ∃ a b : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖ ≠ ‖b‖ ∧ ‖a‖ ≠ ‖c‖ ∧ ‖b‖ ≠ ‖c‖ ∧ ‖a‖ = x ∧
      ‖a‖^2+‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F}.Finite := by
  refine ((oneDistance W F x (s-x^2) hw).biUnion (fun yz _ =>
    fixedLengths W F x yz.1 yz.2 hw)).subset ?_
  rintro c ⟨a,b,ha,hb,hc,ab,ac,bc,rfl,e,h,f⟩
  exact Set.mem_biUnion (x := (‖b‖,‖c‖)) ⟨a,b,c,ha,hb,hc,rfl,by linarith,h,f,rfl⟩
    ⟨a,b,ha,hb,hc,ab,ac,bc,rfl,rfl,rfl,h,f⟩

private theorem bisectors (a b c u v : Vec2)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u1 : ‖a-u‖ = ‖b-u‖) (u2 : ‖a-u‖ = ‖c-u‖)
    (v1 : ‖a-v‖ = ‖b-v‖) (v2 : ‖a-v‖ = ‖c-v‖) : u = v := by
  by_contra ne
  let W := v-u
  let d := fun x : Vec2 => W 0*x 1-W 1*x 0
  have id (x : Vec2) : (d x)^2+(inner ℝ W x)^2 = ‖W‖^2*‖x‖^2 := by
    simp [d,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two,Real.norm_eq_abs]
    ring
  have pw : 0 < ‖W‖ := norm_sub_pos_iff.mpr (Ne.symm ne)
  have aux (x y : Vec2) (n : x ≠ y) (e : ‖x-u‖ = ‖y-u‖) (f : ‖x-v‖ = ‖y-v‖) :
      d (x-u) = -d (y-u) := by
    have h : inner ℝ W (x-u) = inner ℝ W (y-u) := by
      have g : ‖(x-u)-W‖^2 = ‖(y-u)-W‖^2 := by
        unfold W
        rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,f]
      rw [norm_sub_sq_real (x-u) W,norm_sub_sq_real (y-u) W,e,real_inner_comm W (x-u),
        real_inner_comm W (y-u)] at g
      linarith
    have q := id (x-u)
    rw [h,e] at q
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (d (x-u))^2 = (d (y-u))^2 by
      linarith only [q,id (y-u)]) with eq|eq
    · have h0 := id ((x-u)-(y-u))
      rw [inner_sub_right,h,sub_self,show d ((x-u)-(y-u)) = 0 by
        simp only [d,PiLp.sub_apply] at eq ⊢
        linarith only [eq],sub_sub_sub_cancel_right] at h0
      exfalso
      linarith only [h0,mul_pos (sq_pos_of_pos pw) (sq_pos_of_pos (norm_sub_pos_iff.mpr n))]
    · exact eq
  have e := aux a b ab u1 v1
  have f := aux a c ac u2 v2
  have g := aux b c bc (u1.symm.trans u2) (v1.symm.trans v2)
  have t := id ((a-u)-(b-u))
  have ih : inner ℝ W (a-u) = inner ℝ W (b-u) := by
    have k : ‖(a-u)-W‖^2 = ‖(b-u)-W‖^2 := by
      unfold W
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,v1]
    rw [norm_sub_sq_real (a-u) W,norm_sub_sq_real (b-u) W,u1,real_inner_comm W (a-u),
      real_inner_comm W (b-u)] at k
    linarith
  rw [inner_sub_right,ih,sub_self,show d ((a-u)-(b-u)) = 0 by
    simp only [d,PiLp.sub_apply] at e f g ⊢
    linarith only [e,f,g],sub_sub_sub_cancel_right] at t
  linarith only [t,mul_pos (sq_pos_of_pos pw) (sq_pos_of_pos (norm_sub_pos_iff.mpr ab))]

theorem available {q : Fin 6 → Vec2} (hq : Function.Injective q)
    (bad : ∀ i : Fin 6, i < 3 →
      let x := ‖q 3-q i‖
      let y := ‖q 4-q i‖
      let z := ‖q 5-q i‖
      ¬ ((y = z ∧ x ≠ y) ∨ (x = z ∧ y ≠ x) ∨ (x = y ∧ z ≠ x))) :
    ∃ i : Fin 6, i < 3 ∧ q 3-q i+(q 4-q i)+(q 5-q i) ≠ 0 ∧
      ‖q 3-q i‖ ≠ ‖q 4-q i‖ ∧ ‖q 3-q i‖ ≠ ‖q 5-q i‖ ∧ ‖q 4-q i‖ ≠ ‖q 5-q i‖ := by
  let W := fun i => q 3-q i+(q 4-q i)+(q 5-q i)
  have unique (i j) (hi : W i = 0) (hj : W j = 0) : i = j := by
    have e : (3:ℝ) • (q i-q j) = 0 := by
      rw [show (3:ℝ) • (q i-q j) = W j-W i by unfold W; module,hi,hj,sub_zero]
    exact hq (sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num)))
  have two : ∃ i j : Fin 6, i < 3 ∧ j < 3 ∧ i ≠ j ∧ W i ≠ 0 ∧ W j ≠ 0 := by
    by_cases h : W 0 = 0
    · exact ⟨1,2,by decide,by decide,by decide,fun e => absurd (unique _ _ h e) (by decide),
        fun e => absurd (unique _ _ h e) (by decide)⟩
    by_cases k : W 1 = 0
    · exact ⟨0,2,by decide,by decide,by decide,h,fun e => absurd (unique _ _ k e) (by decide)⟩
    exact ⟨0,1,by decide,by decide,by decide,h,k⟩
  obtain ⟨i,j,hi,hj,ij,wi,wj⟩ := two
  by_contra fail
  have eq (k) (hk : k < 3) (wk : W k ≠ 0) :
      ‖q 3-q k‖ = ‖q 4-q k‖ ∧ ‖q 3-q k‖ = ‖q 5-q k‖ := by
    have a := bad k hk
    dsimp only at a
    have b := fun x y z => fail ⟨k,hk,wk,x,y,z⟩
    by_cases xy : ‖q 3-q k‖ = ‖q 4-q k‖
    · exact ⟨xy,Classical.byContradiction fun xz => a (.inr (.inr ⟨xy,Ne.symm xz⟩))⟩
    have xz : ‖q 3-q k‖ ≠ ‖q 5-q k‖ := fun e => a (.inr (.inl ⟨e,Ne.symm xy⟩))
    exact (b xy xz (fun yz => a (.inl ⟨yz,xy⟩))).elim
  have u := eq i hi wi
  have v := eq j hj wj
  exact ij (hq (bisectors _ _ _ _ _ (hq.ne (by decide)) (hq.ne (by decide))
    (hq.ne (by decide)) u.1 u.2 v.1 v.2))

private theorem extendRoot {R : Type} [CommRing R] (S : Subring R)
    (x y : R) (hx : x^2 ∈ S) (hy : y ∈ S)
    (no : ∀ a ∈ S, y*a ≠ 1) :
    ∃ T : Subring R, S ≤ T ∧ x ∈ T ∧ ∀ a ∈ T, y*a ≠ 1 := by
  let T : Subring R := {
    carrier := {u | ∃ a ∈ S, ∃ b ∈ S, u = a + b*x}
    zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by ring⟩
    one_mem' := ⟨1,S.one_mem,0,S.zero_mem,by ring⟩
    neg_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact ⟨-a,S.neg_mem ha,-b,S.neg_mem hb,by ring⟩
    add_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      exact ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,by ring⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      exact ⟨a*c+b*d*x^2,S.add_mem (S.mul_mem ha hc) (S.mul_mem (S.mul_mem hb hd) hx),
        a*d+b*c,S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc),by ring⟩ }
  refine ⟨T,fun a ha => ⟨a,ha,0,S.zero_mem,by ring⟩,⟨0,S.zero_mem,1,S.one_mem,by ring⟩,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩ e
  apply no (a+a-y*(a^2-b^2*x^2))
    (S.sub_mem (S.add_mem ha ha) (S.mul_mem hy
      (S.sub_mem (S.pow_mem ha 2) (S.mul_mem (S.pow_mem hb 2) hx))))
  linear_combination (1-y*(a-b*x))*e

private theorem specialize {ι : Type} (x y z : ι → ℝ)
    (p q : ℝ[X]) (hx : ∀ i, (x i)^2 = p.eval (y i)) (hz : ∀ i, (z i)^2 = q.eval (y i))
    (inf : (Set.range y).Infinite) :
    ∃ S : Subring (ι → ℝ), x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      (∀ a : ℝ[X], (fun i => a.eval (y i)) ∈ S) ∧ ∀ a ∈ S, y*a ≠ 1 := by
  let A : Subring (ι → ℝ) := {
    carrier := {f | ∃ P : ℝ[X], ∀ i, f i = P.eval (y i)}
    zero_mem' := ⟨0,by simp⟩
    one_mem' := ⟨1,by simp⟩
    add_mem' := by
      rintro a b ⟨P,hP⟩ ⟨Q,hQ⟩
      exact ⟨P+Q,by intro i; simp [hP,hQ]⟩
    mul_mem' := by
      rintro a b ⟨P,hP⟩ ⟨Q,hQ⟩
      exact ⟨P*Q,by intro i; simp [hP,hQ]⟩
    neg_mem' := by
      rintro a ⟨P,hP⟩
      exact ⟨-P,by intro i; simp [hP]⟩ }
  have hy : y ∈ A := ⟨X,by simp⟩
  have no : ∀ a ∈ A, y*a ≠ 1 := by
    rintro a ⟨P,hP⟩ e
    have ep : X*P-1 = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply inf.mono
      rintro _ ⟨i,rfl⟩
      change (X*P-1).IsRoot (y i)
      simp only [Polynomial.IsRoot,eval_sub,eval_mul,eval_X,eval_one,← hP,sub_eq_zero]
      exact congrFun e i
    have := congrArg (Polynomial.eval (0 : ℝ)) ep
    simp at this
  obtain ⟨B,hB,xb,nb⟩ := extendRoot A x y ⟨p,hx⟩ hy no
  obtain ⟨S,hS,zs,ns⟩ := extendRoot B z y (hB ⟨q,hz⟩) (hB hy) nb
  exact ⟨S,hS xb,hS (hB hy),zs,fun a => hS (hB ⟨a,fun _ => rfl⟩),ns⟩

-- If both other squared lengths depend polynomially on y, then at least
-- one polynomial must vanish at zero for infinitely many y to occur.
theorem polynomialRow {ι : Type} (a b c : ι → Vec2) (W F : Vec2)
    (p q : ℝ[X]) (hw : W ≠ 0) (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0)
    (pa : ∀ i, 0 < ‖a i‖) (pb : ∀ i, 0 < ‖b i‖) (pc : ∀ i, 0 < ‖c i‖)
    (xa : ∀ i, ‖a i‖^2 = p.eval ‖b i‖) (zc : ∀ i, ‖c i‖^2 = q.eval ‖b i‖)
    (sum : ∀ i, a i+b i+c i = W)
    (force : ∀ i, (1/‖a i‖^3) • a i + (1/‖b i‖^3) • b i + (1/‖c i‖^3) • c i = F) :
    (Set.range (fun i => ‖b i‖)).Finite := by
  classical
  by_contra inf
  obtain ⟨S,hsx,hsy,hsz,allP,no⟩ := specialize (fun i => ‖a i‖) (fun i => ‖b i‖)
    (fun i => ‖c i‖) p q xa zc inf
  let x : S := ⟨_,hsx⟩
  let y : S := ⟨_,hsy⟩
  let z : S := ⟨_,hsz⟩
  let C₀ : ℝ →+* S := {
    toFun := fun t => ⟨fun _ => t,by simpa using allP (C t)⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  have nu : y ∈ nonunits S := by
    intro hy
    obtain ⟨v,hv⟩ := hy.exists_right_inv
    exact no _ v.property (congrArg Subtype.val hv)
  obtain ⟨I,hI,hy⟩ := exists_max_ideal_of_mem_nonunits nu
  let : I.IsMaximal := hI
  let := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have zero : φ y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have cn (t : ℝ) (ht : t ≠ 0) : φ (C₀ t) ≠ 0 :=
    (map_ne_zero_iff (φ.comp C₀) (φ.comp C₀).injective).mpr ht
  have nz (t : S) (P : ℝ[X]) (P0 : P.eval 0 ≠ 0)
      (e : ∀ i, t.val i ^ 2 = P.eval ‖b i‖) : φ t ≠ 0 := by
    let r : S := ⟨_,allP P.divX⟩
    have h : t^2 = r*y+C₀ (P.eval 0) := by
      apply Subtype.ext
      funext i
      change t.val i ^ 2 = P.divX.eval ‖b i‖ * ‖b i‖ + P.eval 0
      rw [e]
      have g := congrArg (Polynomial.eval ‖b i‖) (Polynomial.divX_mul_X_add P)
      simpa only [eval_add,eval_mul,eval_C,eval_X,coeff_zero_eq_eval_zero] using g.symm
    intro ht
    have g := congrArg φ h
    simp [zero,ht] at g
    exact cn _ P0 g.symm
  have xn := nz x p hp xa
  have zn := nz z q hq zc
  have wn := cn (‖W‖^2) (by simp [hw])
  have two : φ (2:S) ≠ 0 := by simpa only [map_ofNat] using cn 2 (by norm_num)
  let w := C₀ (‖W‖^2)
  let u := x^6*C₀ (‖F‖^2)-2*x^3*C₀ (inner ℝ F W)+w
  let v := x^3*C₀ (inner ℝ W F)-w
  let B := (x^3-y^3)*z^3
  let L := x^3-z^3
  let J := y^3*L-B
  let K := 2*y^4*z^3*L
  let N := y^4*(z^6*u+L^2*z^2)-B^2
  let E := B^2*x^2-B^2*w+2*B*y^3*z^3*v-y^6*z^6*u-J^2*z^2
  let G := 2*J*B
  let R := K*E+2*J*y^3*z^3*N
  have poly : w*(G*N)^2-2*v*R*(G*N)+u*R^2-z^2*(G*K)^2*(w*u-v^2) = 0 := by
    apply Subtype.ext
    funext i
    let U := ‖a i‖^3 • F - W
    let ev := (Pi.evalRingHom (fun _ : ι => ℝ) i).comp S.subtype
    have eu : ev u = ‖U‖^2 := by
      change ‖a i‖^6*‖F‖^2-2*‖a i‖^3*inner ℝ F W+‖W‖^2 = _
      unfold U
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖a i‖^3),real_inner_smul_left]
      ring
    have evv : ev v = inner ℝ W U := by
      change ‖a i‖^3*inner ℝ W F-‖W‖^2 = _
      unfold U
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have ex : ev x = ‖a i‖ := rfl
    have ey : ev y = ‖b i‖ := rfl
    have ez : ev z = ‖c i‖ := rfl
    have ew : ev w = ‖W‖^2 := rfl
    have h := project W U (a i) (b i) (c i) 1 ‖b i‖ ‖c i‖ (ev B) (ev L)
      (ev J) (ev K) (ev N) (ev E) (ev G) (ev R) ‖a i‖ (pb i).ne' rfl
      (one_mul _) (one_mul _) (sum i)
      (by
        have g := scaleForce _ _ _ _ _ 1 _ _ rfl (one_mul _) (one_mul _) (pa i) (pb i) (pc i) (force i)
        rw [sum i] at g
        simpa [B,L,ex,ey,ez,U] using g)
      (by simp only [J,map_sub,map_mul,map_pow,ey])
      (by simp only [K,map_mul,map_pow,map_ofNat,ey,ez,one_pow,mul_one])
      (by simp only [N,map_mul,map_add,map_sub,map_pow,ey,ez,eu,one_pow,one_mul])
      (by simp only [E,map_mul,map_add,map_sub,map_pow,map_ofNat,ex,ey,ez,eu,ew,evv,one_pow,one_mul])
      (by simp only [G,map_mul,map_ofNat,one_pow,mul_one])
      (by simp only [R,map_mul,map_pow,map_add,map_ofNat,ey,ez,one_pow,mul_one])
    change ev (w*(G*N)^2-2*v*R*(G*N)+u*R^2-z^2*(G*K)^2*(w*u-v^2)) = 0
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,ew,eu,evv,ez]
    simpa only [one_pow,one_mul] using vanish W U (c i) 1 _ _ _ _ _ (one_mul _) h
  have bn : φ B ≠ 0 := by simp [B,zero,xn,zn]
  have kk : φ K = 0 := by simp [K,zero]
  have rr : φ R = 0 := by simp [R,kk,zero]
  have nn : φ N ≠ 0 := by simp [N,zero,bn]
  have gg : φ G ≠ 0 := by
    have jj : φ J ≠ 0 := by simp [J,zero,bn]
    exact (by rw [show G = 2*J*B from rfl,map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero two jj) bn)
  have last := congrArg φ poly
  simp only [map_zero,map_mul,map_add,map_sub,map_pow,rr,kk,mul_zero,zero_mul,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,add_zero] at last
  exact mul_ne_zero wn (pow_ne_zero 2 (mul_ne_zero gg nn)) last

private theorem rowChart {ι : Type} (a b c : ι → Vec2) (W F : Vec2)
    (s m d : ℝ) (hw : W ≠ 0) (hd : d ≠ 0) (hs : s-d ≠ 0)
    (pa : ∀ i, 0 < ‖a i‖) (pb : ∀ i, 0 < ‖b i‖) (pc : ∀ i, 0 < ‖c i‖)
    (eq : ∀ i, ‖a i‖^2 = m*‖b i‖^2+d)
    (sq : ∀ i, ‖a i‖^2+‖b i‖^2+‖c i‖^2 = s)
    (sum : ∀ i, a i+b i+c i = W)
    (force : ∀ i, (1/‖a i‖^3) • a i + (1/‖b i‖^3) • b i + (1/‖c i‖^3) • c i = F) :
    (Set.range (fun i => ‖a i‖)).Finite ∧ (Set.range (fun i => ‖b i‖)).Finite := by
  let p : ℝ[X] := C m*X^2+C d
  let q : ℝ[X] := C s-X^2-p
  have ep (i) : ‖a i‖^2 = p.eval ‖b i‖ := by simpa [p] using eq i
  have zc (i) : ‖c i‖^2 = q.eval ‖b i‖ := by
    simp only [q,eval_sub,eval_C,eval_pow,eval_X,← ep]
    linarith only [sq i]
  have h := polynomialRow a b c W F p q hw (by simpa [p] using hd)
    (by simpa [p,q] using hs) pa pb pc ep zc sum force
  refine ⟨(h.image (fun t => Real.sqrt (p.eval t))).subset ?_,h⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,by dsimp only; rw [← ep,Real.sqrt_sq (pa i).le]⟩

private theorem ratioChart {ι : Type} (a b c : ι → Vec2) (W F : Vec2)
    (s m : ℝ) (hw : W ≠ 0)
    (pa : ∀ i, 0 < ‖a i‖) (pb : ∀ i, 0 < ‖b i‖) (pc : ∀ i, 0 < ‖c i‖)
    (eq : ∀ i, ‖a i‖^2 = m*‖b i‖^2)
    (sq : ∀ i, ‖a i‖^2+‖b i‖^2+‖c i‖^2 = s)
    (sum : ∀ i, a i+b i+c i = W)
    (force : ∀ i, (1/‖a i‖^3) • a i + (1/‖b i‖^3) • b i + (1/‖c i‖^3) • c i = F) :
    (Set.range (fun i => ‖a i‖)).Finite ∧ (Set.range (fun i => ‖c i‖)).Finite := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let _ := h
    exact ⟨Set.finite_range _,Set.finite_range _⟩
  | inr h =>
    obtain ⟨j⟩ := h
    have hm : 0 < m := pos_of_mul_pos_left ((eq j) ▸ sq_pos_of_pos (pa j)) (sq_nonneg _)
    have hs : 0 < s := by rw [← sq j]; exact add_pos (add_pos (sq_pos_of_pos (pa j)) (sq_pos_of_pos (pb j))) (sq_pos_of_pos (pc j))
    apply rowChart a c b W F s (-m/(1+m)) (m*s/(1+m)) hw (by positivity)
    · rw [show s-m*s/(1+m) = s/(1+m) by field_simp; ring]
      positivity
    · exact pa
    · exact pc
    · exact pb
    · intro i
      field_simp
      linear_combination eq i + m*(sq i)
    · intro i; linarith only [sq i]
    · intro i; rw [← sum i]; abel
    · intro i; rw [← force i]; abel

-- Every affine line in the plane of fixed sum of squared distances
-- contains only finitely many admissible triples. A vertical line is
-- already covered by oneDistance (or by swapping the first two labels).
theorem affineRow (W F : Vec2) (s m d : ℝ) (hw : W ≠ 0) :
    {x : ℝ | ∃ a b c : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖^2 = m*‖b‖^2+d ∧ ‖a‖^2+‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F ∧ x = ‖a‖}.Finite := by
  classical
  let I := {x : ℝ | ∃ a b c : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖^2 = m*‖b‖^2+d ∧ ‖a‖^2+‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F ∧ x = ‖a‖}
  choose a b c h using fun i : I => i.property
  have pa := fun i => (h i).1
  have pb := fun i => (h i).2.1
  have pc := fun i => (h i).2.2.1
  have eq := fun i => (h i).2.2.2.1
  have sq := fun i => (h i).2.2.2.2.1
  have sum := fun i => (h i).2.2.2.2.2.1
  have f := fun i => (h i).2.2.2.2.2.2.1
  suffices ha : (Set.range (fun i => ‖a i‖)).Finite by
    exact ha.subset fun x hx => ⟨⟨x,hx⟩,(h ⟨x,hx⟩).2.2.2.2.2.2.2.symm⟩
  by_cases hd : d = 0
  · exact (ratioChart a b c W F s m hw pa pb pc
      (fun i => by simpa [hd] using eq i) sq sum f).1
  by_cases hs : s-d = 0
  · refine (ratioChart c b a W F s (-m-1) hw pc pb pa ?_ ?_ ?_ ?_).2
    · intro i; linarith only [sq i,eq i,hs]
    · intro i; linarith only [sq i]
    · intro i; rw [← sum i]; abel
    · intro i; rw [← f i]; abel
  exact (rowChart a b c W F s m d hw hd hs pa pb pc eq sq sum f).1

theorem fromLine (p : Fin 6 → Vec2) (S : Set (ℝ × ℝ)) (fs : S.Finite) :
    ∃ T : Set Vec2, T.Finite ∧
    ∀ q, IsCentralConfig 1 q → (∀ i : Fin 6, i < 3 → q i = p i) →
    ∀ i : Fin 6, i < 3 → q 3-q i+(q 4-q i)+(q 5-q i) ≠ 0 →
      ‖q 3-q i‖ ≠ ‖q 4-q i‖ → ‖q 3-q i‖ ≠ ‖q 5-q i‖ → ‖q 4-q i‖ ≠ ‖q 5-q i‖ →
      (∃ l ∈ S, ‖q 3-q i‖^2 = l.1*‖q 4-q i‖^2+l.2) → q 5 ∈ T := by
  let d := fun i j => p j-p i
  let G := fun i j => (1/‖d i j‖^3) • d i j
  let W := fun i => -(6:ℝ) • p i - (d i 0+d i 1+d i 2)
  let F := fun (w : ℝ) i => -w • p i - (G i 0+G i 1+G i 2)
  let s := fun i => 1+6*‖p i‖^2-(‖d i 0‖^2+‖d i 1‖^2+‖d i 2‖^2)
  let I := {i : Fin 6 | W i ≠ 0}
  have fi : I.Finite := Set.toFinite _
  refine ⟨_,(finiteSquared 1).biUnion (fun w _ => fi.biUnion (fun i hi =>
    fs.biUnion (fun l _ => (affineRow (W i) (F w i) (s i) l.1 l.2 hi).biUnion (fun x _ => (oneEdge (W i) (F w i) x (s i) hi).image
      (fun a => a + p i))))),?_⟩
  intro q hq hp i hi nz ab ac bc x
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (k : Fin 6) : ∑ j : Fin 6,
      (mass 1 j / ‖q j - q k‖ ^ 3) • (q j - q k) = -(ω ^ 2) • q k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simpa using hf k
  let a := fun j => q j-q i
  let g := fun j => (1/‖a j‖^3) • a j
  have sum : a 3+a 4+a 5 = W i := by
    have cm := hq.2.1
    simp only [unitMass,one_smul] at cm
    have e : ∑ j, (q j-q i) = -(6:ℝ) • q i := by
      rw [Finset.sum_sub_distrib,cm]
      simp [neg_smul,← Nat.cast_smul_eq_nsmul ℝ]
    rw [splitThree,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold W d
    rw [← hp i hi] -- also affects the target anchor
    exact eq_sub_of_add_eq' e
  have inertia : ‖a 3‖^2+‖a 4‖^2+‖a 5‖^2 = s i := by
    have e := rowIdentity q (mass 1) hq.2.1 i
    rw [hq.2.2.1,splitThree] at e
    simp only [unitMass,one_mul,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at e
    unfold s d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have fieldEq : g 3+g 4+g 5 = F (ω^2) i := by
    have e := force i
    rw [splitThree] at e
    simp only [unitMass,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold F G d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have pos (j : Fin 6) (hj : 3 ≤ j) : 0 < ‖a j‖ :=
    norm_sub_pos_iff.mpr (hq.1.ne (by omega))
  have wi : i ∈ I := by
    change W i ≠ 0
    rw [← sum]
    exact nz
  obtain ⟨l,hl,e⟩ := x
  refine Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ (Set.mem_biUnion wi
    (Set.mem_biUnion hl (Set.mem_biUnion (x := ‖a 3‖)
      ⟨a 3,a 4,a 5,pos 3 le_rfl,pos 4 (by decide),pos 5 (by decide),e,inertia,sum,fieldEq,rfl⟩
      ⟨a 5,⟨a 3,a 4,pos 3 le_rfl,pos 4 (by decide),pos 5 (by decide),
      ab,ac,bc,rfl,inertia,sum,fieldEq⟩,?_⟩)))
  simp [a,← hp i hi]

private theorem integralSpecialize {ι : Type} (x y z : ι → ℝ)
    (s : ℝ) (P : Polynomial ℝ[X]) (hm : P.Monic)
    (eq : ∀ i, P.eval₂ (evalRingHom (y i)) ((x i)^2) = 0)
    (sq : ∀ i, (x i)^2+(y i)^2+(z i)^2 = s)
    (inf : (Set.range y).Infinite) :
    ∃ S : Subring (ι → ℝ), x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      (∀ a : ℝ[X], (fun i => a.eval (y i)) ∈ S) ∧ ∀ a ∈ S, y*a ≠ 1 := by
  let A : ℝ[X] →+* (ι → ℝ) := RingHom.pi (fun i => evalRingHom (y i))
  let := A.toAlgebra
  have iy : IsIntegral ℝ[X] y := by
    have e : y = algebraMap ℝ[X] (ι → ℝ) X := by
      funext i
      change y i = eval (y i) X
      simp
    rw [e]
    exact isIntegral_algebraMap
  have ix : IsIntegral ℝ[X] (x^2) := by
    refine ⟨P,hm,?_⟩
    funext i
    let ev := Pi.evalRingHom (fun _ : ι => ℝ) i
    change ev (P.eval₂ A (x^2)) = 0
    rw [hom_eval₂]
    exact eq i
  have iz : IsIntegral ℝ[X] (z^2) := by
    have e : z^2 = algebraMap ℝ[X] (ι → ℝ) (C s) - x^2 - y^2 := by
      funext i
      change (z i)^2 = eval (y i) (C s) - (x i)^2 - (y i)^2
      rw [eval_C]
      linarith only [sq i]
    rw [e]
    exact (isIntegral_algebraMap.sub ix).sub (iy.pow 2)
  let S := integralClosure ℝ[X] (ι → ℝ)
  refine ⟨S.toSubring,IsIntegral.of_pow (by decide : 0 < 2) ix,iy,
    IsIntegral.of_pow (by decide : 0 < 2) iz,fun a => S.algebraMap_mem a,?_⟩
  have hker : RingHom.ker (algebraMap ℝ[X] S) ≤ RingHom.ker (evalRingHom (0:ℝ)) := by
    intro f hf
    have e : f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply inf.mono
      rintro _ ⟨i,rfl⟩
      change eval (y i) f = 0
      exact congrArg (fun t : S => t.val i) (RingHom.mem_ker.mp hf)
    simp [e]
  have sur : Function.Surjective (evalRingHom (0:ℝ)) := fun a => ⟨C a,eval_C⟩
  let : (RingHom.ker (evalRingHom (0:ℝ))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ sur
  obtain ⟨J,hJ,hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  have hX : algebraMap ℝ[X] S X ∈ J := by
    change X ∈ J.comap (algebraMap ℝ[X] S)
    rw [hc]
    exact RingHom.mem_ker.mpr (by simp)
  intro a ha e
  have prod : (⟨a,ha⟩ : S) * algebraMap ℝ[X] S X = 1 := by
    apply Subtype.ext
    funext i
    change a i * eval (y i) X = 1
    rw [eval_X,mul_comm]
    exact congrFun e i
  exact hJ.ne_top ((Ideal.eq_top_iff_one _).mpr (prod ▸ J.mul_mem_left (⟨a,ha⟩ : S) hX))

-- An implicit curve of arbitrary degree. Exclude both endpoints of y = 0.
theorem implicitRow {ι : Type} (a b c : ι → Vec2) (W F : Vec2)
    (s : ℝ) (P : Polynomial ℝ[X]) (hw : W ≠ 0) (hm : P.Monic)
    (h0 : P.eval₂ (evalRingHom (0:ℝ)) 0 ≠ 0)
    (hs : P.eval₂ (evalRingHom (0:ℝ)) s ≠ 0)
    (pa : ∀ i, 0 < ‖a i‖) (pb : ∀ i, 0 < ‖b i‖) (pc : ∀ i, 0 < ‖c i‖)
    (eq : ∀ i, P.eval₂ (evalRingHom ‖b i‖) (‖a i‖^2) = 0)
    (sq : ∀ i, ‖a i‖^2+‖b i‖^2+‖c i‖^2 = s)
    (sum : ∀ i, a i+b i+c i = W)
    (force : ∀ i, (1/‖a i‖^3) • a i + (1/‖b i‖^3) • b i + (1/‖c i‖^3) • c i = F) :
    (Set.range (fun i => ‖b i‖)).Finite := by
  classical
  by_contra inf
  obtain ⟨S,hsx,hsy,hsz,allP,no⟩ := integralSpecialize (fun i => ‖a i‖) (fun i => ‖b i‖)
    (fun i => ‖c i‖) s P hm eq sq inf
  let x : S := ⟨_,hsx⟩
  let y : S := ⟨_,hsy⟩
  let z : S := ⟨_,hsz⟩
  let C₀ : ℝ →+* S := {
    toFun := fun t => ⟨fun _ => t,by simpa using allP (C t)⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  have nu : y ∈ nonunits S := by
    intro hy
    obtain ⟨v,hv⟩ := hy.exists_right_inv
    exact no _ v.property (congrArg Subtype.val hv)
  obtain ⟨I,hI,hy⟩ := exists_max_ideal_of_mem_nonunits nu
  let : I.IsMaximal := hI
  let := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have zero : φ y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have cn (t : ℝ) (ht : t ≠ 0) : φ (C₀ t) ≠ 0 :=
    (map_ne_zero_iff (φ.comp C₀) (φ.comp C₀).injective).mpr ht

  let ρ : ℝ[X] →+* S := {
    toFun := fun t => ⟨_,allP t⟩
    map_zero' := by ext i; change eval _ 0 = (0:ℝ); simp
    map_one' := by ext i; change eval _ 1 = (1:ℝ); simp
    map_add' := by intro a b; ext i; exact eval_add
    map_mul' := by intro a b; ext i; exact eval_mul }
  have fac : φ.comp ρ = (φ.comp C₀).comp (evalRingHom (0:ℝ)) := by
    ext t
    · change φ (ρ (C t)) = φ (C₀ (eval 0 (C t)))
      rw [eval_C]
      have h : ρ (C t) = C₀ t := by
        apply Subtype.ext
        funext i
        exact eval_C
      rw [h]
    · have h : ρ X = y := by
        apply Subtype.ext
        funext i
        exact eval_X
      simp [h,zero]
  have liftEq : P.eval₂ ρ (x^2) = 0 := by
    apply Subtype.ext
    funext i
    let ev := (Pi.evalRingHom (fun _ : ι => ℝ) i).comp S.subtype
    change ev (P.eval₂ ρ (x^2)) = 0
    rw [hom_eval₂]
    exact eq i
  have avoid (t : ℝ) (ht : P.eval₂ (evalRingHom (0:ℝ)) t ≠ 0) :
      φ (x^2) ≠ φ (C₀ t) := by
    intro e
    have h := congrArg φ liftEq
    rw [hom_eval₂,fac,e,map_zero] at h
    apply cn _ ht
    change (φ.comp C₀) _ = _
    rw [hom_eval₂]
    exact h
  have xn : φ x ≠ 0 := by
    intro e
    apply avoid _ h0
    simp [e]
  have zn : φ z ≠ 0 := by
    intro e
    have a1 : x^2+y^2+z^2 = C₀ s := by
      apply Subtype.ext
      funext i
      exact sq i
    apply avoid _ hs
    rw [← a1,map_add,map_add,map_pow φ y,map_pow φ z,e,zero]
    ring
  have wn := cn (‖W‖^2) (by simp [hw])
  have two : φ (2:S) ≠ 0 := by simpa only [map_ofNat] using cn 2 (by norm_num)
  let w := C₀ (‖W‖^2)
  let u := x^6*C₀ (‖F‖^2)-2*x^3*C₀ (inner ℝ F W)+w
  let v := x^3*C₀ (inner ℝ W F)-w
  let B := (x^3-y^3)*z^3
  let L := x^3-z^3
  let J := y^3*L-B
  let K := 2*y^4*z^3*L
  let N := y^4*(z^6*u+L^2*z^2)-B^2
  let E := B^2*x^2-B^2*w+2*B*y^3*z^3*v-y^6*z^6*u-J^2*z^2
  let G := 2*J*B
  let R := K*E+2*J*y^3*z^3*N
  have poly : w*(G*N)^2-2*v*R*(G*N)+u*R^2-z^2*(G*K)^2*(w*u-v^2) = 0 := by
    apply Subtype.ext
    funext i
    let U := ‖a i‖^3 • F - W
    let ev := (Pi.evalRingHom (fun _ : ι => ℝ) i).comp S.subtype
    have eu : ev u = ‖U‖^2 := by
      change ‖a i‖^6*‖F‖^2-2*‖a i‖^3*inner ℝ F W+‖W‖^2 = _
      unfold U
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖a i‖^3),real_inner_smul_left]
      ring
    have evv : ev v = inner ℝ W U := by
      change ‖a i‖^3*inner ℝ W F-‖W‖^2 = _
      unfold U
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have ex : ev x = ‖a i‖ := rfl
    have ey : ev y = ‖b i‖ := rfl
    have ez : ev z = ‖c i‖ := rfl
    have ew : ev w = ‖W‖^2 := rfl
    have h := project W U (a i) (b i) (c i) 1 ‖b i‖ ‖c i‖ (ev B) (ev L)
      (ev J) (ev K) (ev N) (ev E) (ev G) (ev R) ‖a i‖ (pb i).ne' rfl
      (one_mul _) (one_mul _) (sum i)
      (by
        have g := scaleForce _ _ _ _ _ 1 _ _ rfl (one_mul _) (one_mul _) (pa i) (pb i) (pc i) (force i)
        rw [sum i] at g
        simpa [B,L,ex,ey,ez,U] using g)
      (by simp only [J,map_sub,map_mul,map_pow,ey])
      (by simp only [K,map_mul,map_pow,map_ofNat,ey,ez,one_pow,mul_one])
      (by simp only [N,map_mul,map_add,map_sub,map_pow,ey,ez,eu,one_pow,one_mul])
      (by simp only [E,map_mul,map_add,map_sub,map_pow,map_ofNat,ex,ey,ez,eu,ew,evv,one_pow,one_mul])
      (by simp only [G,map_mul,map_ofNat,one_pow,mul_one])
      (by simp only [R,map_mul,map_pow,map_add,map_ofNat,ey,ez,one_pow,mul_one])
    change ev (w*(G*N)^2-2*v*R*(G*N)+u*R^2-z^2*(G*K)^2*(w*u-v^2)) = 0
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,ew,eu,evv,ez]
    simpa only [one_pow,one_mul] using vanish W U (c i) 1 _ _ _ _ _ (one_mul _) h
  have bn : φ B ≠ 0 := by simp [B,zero,xn,zn]
  have kk : φ K = 0 := by simp [K,zero]
  have rr : φ R = 0 := by simp [R,kk,zero]
  have nn : φ N ≠ 0 := by simp [N,zero,bn]
  have gg : φ G ≠ 0 := by
    have jj : φ J ≠ 0 := by simp [J,zero,bn]
    exact (by rw [show G = 2*J*B from rfl,map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero two jj) bn)
  have last := congrArg φ poly
  simp only [map_zero,map_mul,map_add,map_sub,map_pow,rr,kk,mul_zero,zero_mul,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,add_zero] at last
  exact mul_ne_zero wn (pow_ne_zero 2 (mul_ne_zero gg nn)) last

-- The squared distances already have fixed sum s. Fixing their
-- second moment gives a monic quadratic relation, with two branches.
theorem fourthMoment (W F : Vec2) (s k : ℝ) (hw : W ≠ 0) :
    {x : ℝ | ∃ a b c : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖^4+‖b‖^4+‖c‖^4 = k ∧ ‖a‖^2+‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F ∧ x = ‖a‖}.Finite := by
  classical
  let I := {x : ℝ | ∃ a b c : Vec2, 0 < ‖a‖ ∧ 0 < ‖b‖ ∧ 0 < ‖c‖ ∧
      ‖a‖^4+‖b‖^4+‖c‖^4 = k ∧ ‖a‖^2+‖b‖^2+‖c‖^2 = s ∧ a+b+c = W ∧
      (1/‖a‖^3) • a + (1/‖b‖^3) • b + (1/‖c‖^3) • c = F ∧ x = ‖a‖}
  change I.Finite
  by_cases ne : I.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp ne]
    exact Set.finite_empty
  obtain ⟨x,hx⟩ := ne
  have pos : 0 < (s^2-k)/2 := by
    obtain ⟨a,b,c,pa,pb,pc,rfl,rfl,_⟩ := hx
    ring_nf
    positivity
  choose a b c h using fun i : I => i.property
  have pa := fun i => (h i).1
  have pb := fun i => (h i).2.1
  have pc := fun i => (h i).2.2.1
  have eq := fun i => (h i).2.2.2.1
  have sq := fun i => (h i).2.2.2.2.1
  have sum := fun i => (h i).2.2.2.2.2.1
  have f := fun i => (h i).2.2.2.2.2.2.1
  let A : ℝ[X] := X^2-C s
  let B : ℝ[X] := X^4-C s*X^2+C ((s^2-k)/2)
  let P : Polynomial ℝ[X] := X^2+(C A*X+C B)
  have hm : P.Monic := by
    apply monic_X_pow_add
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le A) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have ev (t u : ℝ) : P.eval₂ (evalRingHom t) u =
      u^2+((t^2-s)*u+(t^4-s*t^2+(s^2-k)/2)) := by
    simp only [P,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    change u^2+(A.eval t*u+B.eval t) = _
    simp [A,B]
  have h0 : P.eval₂ (evalRingHom (0:ℝ)) 0 ≠ 0 := by
    rw [ev]; convert pos.ne' using 1; ring
  have hs : P.eval₂ (evalRingHom (0:ℝ)) s ≠ 0 := by
    rw [ev]; convert pos.ne' using 1; ring
  have e (i : I) : P.eval₂ (evalRingHom ‖a i‖) (‖b i‖^2) = 0 := by
    rw [ev,← eq i,← sq i]
    ring
  have fin := implicitRow b a c W F s P hw hm h0 hs pb pa pc e
    (fun i => by linarith only [sq i]) (fun i => by rw [← sum i]; abel)
    (fun i => by rw [← f i]; abel)
  exact fin.subset fun x hx => ⟨⟨x,hx⟩,(h ⟨x,hx⟩).2.2.2.2.2.2.2.symm⟩

theorem fromFourth (p : Fin 6 → Vec2) (S : Set ℝ) (fs : S.Finite) :
    ∃ T : Set Vec2, T.Finite ∧
    ∀ q, IsCentralConfig 1 q → (∀ i : Fin 6, i < 3 → q i = p i) →
    ∀ i : Fin 6, i < 3 → q 3-q i+(q 4-q i)+(q 5-q i) ≠ 0 →
      ‖q 3-q i‖ ≠ ‖q 4-q i‖ → ‖q 3-q i‖ ≠ ‖q 5-q i‖ → ‖q 4-q i‖ ≠ ‖q 5-q i‖ →
      ‖q 3-q i‖^4+‖q 4-q i‖^4+‖q 5-q i‖^4 ∈ S → q 5 ∈ T := by
  let d := fun i j => p j-p i
  let G := fun i j => (1/‖d i j‖^3) • d i j
  let W := fun i => -(6:ℝ) • p i - (d i 0+d i 1+d i 2)
  let F := fun (w : ℝ) i => -w • p i - (G i 0+G i 1+G i 2)
  let s := fun i => 1+6*‖p i‖^2-(‖d i 0‖^2+‖d i 1‖^2+‖d i 2‖^2)
  let I := {i : Fin 6 | W i ≠ 0}
  have fi : I.Finite := Set.toFinite _
  refine ⟨_,(finiteSquared 1).biUnion (fun w _ => fi.biUnion (fun i hi =>
    fs.biUnion (fun l _ => (fourthMoment (W i) (F w i) (s i) l hi).biUnion (fun x _ => (oneEdge (W i) (F w i) x (s i) hi).image
      (fun a => a + p i))))),?_⟩
  intro q hq hp i hi nz ab ac bc x
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (k : Fin 6) : ∑ j : Fin 6,
      (mass 1 j / ‖q j - q k‖ ^ 3) • (q j - q k) = -(ω ^ 2) • q k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simpa using hf k
  let a := fun j => q j-q i
  let g := fun j => (1/‖a j‖^3) • a j
  have sum : a 3+a 4+a 5 = W i := by
    have cm := hq.2.1
    simp only [unitMass,one_smul] at cm
    have e : ∑ j, (q j-q i) = -(6:ℝ) • q i := by
      rw [Finset.sum_sub_distrib,cm]
      simp [neg_smul,← Nat.cast_smul_eq_nsmul ℝ]
    rw [splitThree,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold W d
    rw [← hp i hi] -- also affects the target anchor
    exact eq_sub_of_add_eq' e
  have inertia : ‖a 3‖^2+‖a 4‖^2+‖a 5‖^2 = s i := by
    have e := rowIdentity q (mass 1) hq.2.1 i
    rw [hq.2.2.1,splitThree] at e
    simp only [unitMass,one_mul,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at e
    unfold s d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have fieldEq : g 3+g 4+g 5 = F (ω^2) i := by
    have e := force i
    rw [splitThree] at e
    simp only [unitMass,hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)] at e
    unfold F G d
    rw [← hp i hi]
    exact eq_sub_of_add_eq' e
  have pos (j : Fin 6) (hj : 3 ≤ j) : 0 < ‖a j‖ :=
    norm_sub_pos_iff.mpr (hq.1.ne (by omega))
  have wi : i ∈ I := by
    change W i ≠ 0
    rw [← sum]
    exact nz
  refine Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ (Set.mem_biUnion wi
    (Set.mem_biUnion x (Set.mem_biUnion (x := ‖a 3‖)
      ⟨a 3,a 4,a 5,pos 3 le_rfl,pos 4 (by decide),pos 5 (by decide),rfl,inertia,sum,fieldEq,rfl⟩
      ⟨a 5,⟨a 3,a 4,pos 3 le_rfl,pos 4 (by decide),pos 5 (by decide),
      ab,ac,bc,rfl,inertia,sum,fieldEq⟩,?_⟩)))
  simp [a,← hp i hi]

-- It is enough to cover one triple per shape, allowing arbitrary labels.
def H1 : Prop :=
  ∃ P : Set (Fin 6 → Vec2), P.Finite ∧ ∀ d ∈ distanceSet 1,
    ∃ p ∈ P, ∃ q, IsCentralConfig 1 q ∧ (∀ i : Fin 6, i < 3 → q i = p i) ∧
      ∃ u : Equiv.Perm (Fin 6), d = squaredDistanceVector (q ∘ u)

-- A finite collection of lines or fourth moments. The vertex can vary.
def H2 : Prop :=
  ∀ p : Fin 6 → Vec2, ∃ S : Set (ℝ × ℝ), ∃ K : Set ℝ, S.Finite ∧ K.Finite ∧
    ∀ q, IsCentralConfig 1 q → (∀ i : Fin 6, i < 3 → q i = p i) →
      (∀ i : Fin 6, i < 3 →
      let x := ‖q 3-q i‖
      let y := ‖q 4-q i‖
      let z := ‖q 5-q i‖
      ¬ ((y = z ∧ x ≠ y) ∨ (x = z ∧ y ≠ x) ∨ (x = y ∧ z ≠ x))) →
      ∃ i : Fin 6, i < 3 ∧ q 3-q i+(q 4-q i)+(q 5-q i) ≠ 0 ∧
      ‖q 3-q i‖ ≠ ‖q 4-q i‖ ∧ ‖q 3-q i‖ ≠ ‖q 5-q i‖ ∧ ‖q 4-q i‖ ≠ ‖q 5-q i‖ ∧
      ((∃ l ∈ S, ‖q 3-q i‖^2 = l.1*‖q 4-q i‖^2+l.2) ∨
       ‖q 3-q i‖^4+‖q 4-q i‖^4+‖q 5-q i‖^4 ∈ K)

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H1 := by
  classical
  rintro ⟨P,fp,hp⟩ h2
  have total (p : Fin 6 → Vec2) : ∃ T : Set Vec2, T.Finite ∧
      ∀ q, IsCentralConfig 1 q → (∀ i : Fin 6, i < 3 → q i = p i) →
        ∃ j : Fin 6, 3 ≤ j ∧ q j ∈ T := by
    obtain ⟨A,fa,ha⟩ := threeFixed p
    obtain ⟨S,K,fs,fk,hs⟩ := h2 p
    obtain ⟨B,fb,hb⟩ := fromLine p S fs
    obtain ⟨D,fd,hd⟩ := fromFourth p K fk
    refine ⟨A ∪ (B ∪ D),fa.union (fb.union fd),?_⟩
    intro q hq e
    by_cases h : ∃ j : Fin 6, 3 ≤ j ∧ q j ∈ A
    · obtain ⟨j,hj,t⟩ := h
      exact ⟨j,hj,Or.inl t⟩
    obtain ⟨i,hi,nz,ab,ac,bc,line⟩ := hs q hq e (fun i hi z => h (ha q hq e i hi z))
    exact ⟨5,by decide,Or.inr (line.imp (hb q hq e i hi nz ab ac bc) (hd q hq e i hi nz ab ac bc))⟩
  choose T ht using total
  choose B hb using back
  let F := fun (p : Fin 6 → Vec2) (t : Vec2) (i : Fin 6) => if i = 3 then t else p i
  change (distanceSet 1).Finite
  refine (fp.biUnion (fun p _ => (ht p).1.biUnion (fun t _ =>
    Set.finite_iUnion (fun u : Equiv.Perm (Fin 6) =>
      (finiteCompletions (F p t)).image (B u))))).subset ?_
  intro d hd
  obtain ⟨p,hp',q,hq,e,u,rfl⟩ := hp d hd
  obtain ⟨j,hj,t⟩ := (ht p).2 q hq e
  let v := Equiv.swap (3 : Fin 6) j
  have same (i : Fin 6) (hi : i < 4) : (q ∘ v) i = F p (q j) i := by
    by_cases h : i = 3
    · simp [v,F,h]
    simp only [Function.comp_apply,v,Equiv.swap_apply_of_ne_of_ne h (by omega : i ≠ j),
      F,if_neg h,e i (by omega)]
  refine Set.mem_biUnion hp' (Set.mem_biUnion t (Set.mem_iUnion.mpr
    ⟨v.trans u.symm,squaredDistanceVector (q ∘ v),⟨q ∘ v,relabel hq v,same,rfl⟩,?_⟩))
  have a : (q ∘ u) ∘ (v.trans u.symm) = q ∘ v := by funext i; simp
  exact a ▸ hb (v.trans u.symm) (q ∘ u)
end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R6
