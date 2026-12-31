import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Algebra.Polynomial.RingDivision

-- Credit: @jobiweiss
-- Extends my radical descent in #402507 and speed and mass arguments in #397903 and #401786.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1_H2_R1
open Topology Polynomial Algebra Filter TrivSqZeroExt
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

-- A quadratic extension in coordinates, including its inverse operation.
private theorem quadraticStep {K : Type} [Field K] (F : Subfield K)
    (a : K) (ha : a ∉ F) (hs : a^2 ∈ F) :
    ∃ G : Subfield K, F ≤ G ∧ a ∈ G ∧
      ∀ x ∈ G, ∃ y ∈ F, ∃ z ∈ F, x = y + a*z := by
  let G : Subfield K := {
    carrier := {x | ∃ y ∈ F, ∃ z ∈ F, x = y + a*z}
    zero_mem' := ⟨0,F.zero_mem,0,F.zero_mem,by ring⟩
    one_mem' := ⟨1,F.one_mem,0,F.zero_mem,by ring⟩
    add_mem' := by
      rintro _ _ ⟨y,h,z,g,rfl⟩ ⟨u,i,v,j,rfl⟩
      exact ⟨y+u,F.add_mem h i,z+v,F.add_mem g j,by ring⟩
    neg_mem' := by
      rintro _ ⟨y,h,z,g,rfl⟩
      exact ⟨-y,F.neg_mem h,-z,F.neg_mem g,by ring⟩
    mul_mem' := by
      rintro _ _ ⟨y,h,z,g,rfl⟩ ⟨u,i,v,j,rfl⟩
      exact ⟨y*u+a^2*(z*v),F.add_mem (F.mul_mem h i) (F.mul_mem hs (F.mul_mem g j)),
        y*v+z*u,F.add_mem (F.mul_mem h j) (F.mul_mem g i),by ring⟩
    inv_mem' := by
      rintro _ ⟨y,h,z,g,rfl⟩
      by_cases hn : y + a*z = 0
      · exact ⟨0,F.zero_mem,0,F.zero_mem,by simp [hn]⟩
      have ne : y - a*z ≠ 0 := by
        intro e
        have ez : z ≠ 0 := by intro t; simp [t] at e; simp [e,t] at hn
        apply ha
        rw [show a = y/z from (eq_div_iff ez).mpr (sub_eq_zero.mp e).symm]
        exact F.div_mem h g
      have hd : y^2 - a^2*z^2 ∈ F := F.sub_mem (F.pow_mem h 2) (F.mul_mem hs (F.pow_mem g 2))
      refine ⟨_,F.div_mem h hd,_,F.div_mem (F.neg_mem g) hd,?_⟩
      rw [show y^2 - a^2*z^2 = (y+a*z)*(y-a*z) by ring]
      field_simp
      ring }
  exact ⟨G,fun x h => ⟨x,h,0,F.zero_mem,by ring⟩,⟨0,F.zero_mem,1,F.one_mem,by ring⟩,
    fun _ h => h⟩

-- Positivity forbids cancellation of the terms in the nontrivial square class.
private theorem descend {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type} (x : ι → K) (s : Finset ι) (F : Subfield K)
    (hn : ∀ i ∈ s, 0 ≤ x i) (hs : ∀ i ∈ s, x i ^ 2 ∈ F)
    (ht : ∑ i ∈ s, x i ∈ F) : ∀ i ∈ s, x i ∈ F := by
  classical
  have rest (L : Subfield K) {a b : K} (ha : a ∈ L) (hb : a+b ∈ L) : b ∈ L := by
    simpa using L.sub_mem hb ha
  have both (L : Subfield K) {i : ι} {t : Finset ι} (h : x i ∈ L) (g : ∀ j ∈ t, x j ∈ L) : ∀ j ∈ insert i t, x j ∈ L := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact h
    exact g j e
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at ht
    have le := Finset.subset_insert i s
    have hn' := fun j hj => hn j (le hj)
    by_cases h : x i ∈ F
    · have h' := ih F hn' (fun j hj => hs j (le hj)) (rest F h ht)
      exact both F h h'
    obtain ⟨G,fg,hg,rep⟩ := quadraticStep F (x i) h (hs i (Finset.mem_insert_self _ _))
    have hg' := ih G hn' (fun j hj => fg (hs j (le hj))) (rest G hg (fg ht))
    have all : ∀ j ∈ insert i s, x j ∈ G := both G hg hg'
    let B := (insert i s).filter fun j => x j ∉ F
    have ne : x i ≠ 0 := fun e => h (e.symm ▸ F.zero_mem)
    have pos : 0 < ∑ j ∈ B, x j := Finset.sum_pos'
      (fun j hj => hn j (Finset.mem_filter.mp hj).1)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,h⟩,
        lt_of_le_of_ne (hn i (Finset.mem_insert_self _ _)) ne.symm⟩
    have total : ∑ j ∈ B, x j ∈ F := by
      rw [← Finset.sum_insert hi, ← Finset.sum_filter_add_sum_filter_not
        (insert i s) (fun j => x j ∈ F)] at ht
      exact rest F (F.sum_mem (fun j hj => (Finset.mem_filter.mp hj).2)) ht
    have quotient : (∑ j ∈ B, x j) / x i ∈ F := by
      rw [Finset.sum_div]
      apply F.sum_mem
      intro j hj
      obtain ⟨hj',out⟩ := Finset.mem_filter.mp hj
      obtain ⟨y,hy,z,hz,e⟩ := rep _ (all j hj')
      have hy0 : y = 0 := by
        by_contra ny
        have nz : z ≠ 0 := by intro t; apply out; simpa [e,t] using hy
        have d : 2*y*z ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ny) nz
        apply h
        have t := F.div_mem (F.sub_mem (F.sub_mem (hs j hj') (F.pow_mem hy 2))
          (F.mul_mem (hs i (Finset.mem_insert_self _ _)) (F.pow_mem hz 2)))
          (F.mul_mem (F.mul_mem (show (2 : K) ∈ F by simp) hy) hz)
        convert t using 1
        apply (eq_div_iff d).mpr
        rw [e]
        ring
      rw [e,hy0,zero_add,mul_div_cancel_left₀ _ ne]
      exact hz
    exfalso
    apply h
    convert F.div_mem total quotient using 1
    field_simp

-- A transcendental squared length cannot have a rational square root.
private theorem parity {K : Type} [Field K] [Algebra ℝ K] (x y : K)
    (ht : Transcendental ℝ x) (hy : y^2 = x) :
    y ∉ IntermediateField.adjoin ℝ ({x} : Set K) := by
  intro h
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff ℝ y).mp h
  have hi := transcendental_iff_injective.mp ht
  have hx : x ≠ 0 := by
    intro e
    have a : (X : ℝ[X]) = 0 := hi (by simp [e])
    exact X_ne_zero a
  have hq : aeval x q ≠ 0 := by
    intro hq
    apply hx
    rw [← hy,he,hq]; simp
  have nq : q ≠ 0 := by intro e; exact hq (by rw [e,map_zero])
  have eq : p^2 = (X : ℝ[X]) * q^2 := by
    apply hi
    rw [map_pow,map_mul,aeval_X,map_pow,← (eq_div_iff hq).mp he,mul_pow,hy]
  have e := congrArg natDegree eq
  rw [natDegree_pow,natDegree_mul X_ne_zero (pow_ne_zero 2 nq),natDegree_X,natDegree_pow] at e
  omega

private theorem smoothField (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

-- Lift the identity through dual numbers over ℝ[X], with X acting by w + ε.
private theorem tangent {𝕜 K : Type} [Field 𝕜] [CharZero 𝕜] [Field K] [Algebra 𝕜 K] (w : K)
    (hw : Transcendental 𝕜 w) :
    ∃ D : K →+ K, D w = 1 ∧ (∀ r : 𝕜, D (algebraMap 𝕜 K r) = 0) ∧
      ∀ a b, D (a * b) = a * D b + b * D a := by
  let : Algebra 𝕜[X] K := (aeval w : 𝕜[X] →ₐ[𝕜] K).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap 𝕜[X] K) := transcendental_iff_injective.mp hw
  let F := FractionRing 𝕜[X]
  let : Algebra F K := (IsFractionRing.lift (K := F) hi).toAlgebra
  let : IsScalarTower 𝕜[X] F K := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hi p).symm
  let : FormallySmooth 𝕜[X] F := .of_isLocalization (nonZeroDivisors 𝕜[X])
  let := smoothField F K
  let := FormallySmooth.comp 𝕜[X] F K
  let T := TrivSqZeroExt K K
  let z : T := ⟨w, 1⟩
  let : Algebra 𝕜[X] T := (aeval z : 𝕜[X] →ₐ[𝕜] T).toRingHom.toAlgebra
  let g : T →ₐ[𝕜[X]] K := {
    (fstHom 𝕜 K K).toRingHom with
    commutes' := fun p => (aeval_algHom_apply (fstHom 𝕜 K K) z p).symm }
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
  let f := FormallySmooth.liftOfSurjective (AlgHom.id 𝕜[X] K) g hg hn
  have hf (a : K) : (f a).fst = a :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id 𝕜[X] K) g hg hn a
  have hc (p : 𝕜[X]) : f (aeval w p) = aeval z p := f.commutes p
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

private theorem massRate {K : Type} [Field K] [CharZero K] (m x y : Fin 6 → K)
    (d : Fin 6 → Fin 6 → K) (w : K) (hs : ∀ i j, d i j = d j i)
    (hd : ∀ i, d i i = 0)
    (hr : ∀ i j, i ≠ j → d i j ^ 2 * ((x j - x i)^2 + (y j - y i)^2) = 1)
    (hi : ∑ i, m i * (x i ^ 2 + y i ^ 2) = 1)
    (hx : ∀ i, ∑ j, m j * d i j ^ 3 * (x j - x i) = -w * x i)
    (hy : ∀ i, ∑ j, m j * d i j ^ 3 * (y j - y i) = -w * y i)
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + b * D a)
    (ho : D 1 = 0) (hc : ∀ i, D (m i) = if i = 5 then 1 else 0) :
    2 * D w = 2 * (∑ j, m j * d 5 j) + w * (x 5 ^ 2 + y 5 ^ 2) := by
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
  have rate : x 5 ^ 2 + y 5 ^ 2 + 2 * (∑ i, m i * (x i * D (x i) + y i * D (y i))) = 0 := by
    have e := congrArg D hi
    rw [map_sum, ho] at e
    have split (i) : D (m i * (x i ^ 2 + y i ^ 2)) =
        (if i = 5 then x i ^ 2 + y i ^ 2 else 0) +
          2 * (m i * (x i * D (x i) + y i * D (y i))) := by
      simp only [pow_two, hm, hc, map_add]
      split <;> ring
    simpa only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.mul_sum] using e
  have dv := congrArg D vir
  rw [two_mul, map_add, map_sum] at dv
  have eq := test (fun i => D (x i)) (fun i => D (y i))
  have split (i j) : D (m i * m j * d i j) =
      (if i = 5 then m j * d 5 j else 0) + (if j = 5 then m i * d 5 i else 0) -
      m i * m j * d i j ^ 3 * ((x j - x i) * (D (x j) - D (x i)) +
        (y j - y i) * (D (y j) - D (y i))) := by
    by_cases h : i = j
    · subst j
      by_cases g : i = 5
      · subst i; simp [hd]
      simp [hd,g]
    have r := invRate D hm ho _ _ _ (hr i j h)
    rw [map_sub,map_sub] at r
    rw [hm,hm,hc,hc,r]
    by_cases a : i = 5 <;> by_cases b : j = 5 <;>
      simp only [a,b, ↓reduceIte] <;> try ring1
    all_goals rw [hs i 5]; ring
  simp only [map_sum, split, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, eq] at dv
  rw [Finset.sum_comm (f := fun i j => if i = (5 : Fin 6) then m j * d 5 j else 0)] at dv
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at dv
  linear_combination -dv - w * rate

-- Both families must be measured by the same derivation, fixing all real constants.
private theorem liftRate {K : Type} [Field K] [CharZero K] (μ w : ℕ → ℝ) (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig (μ n) (q n))
    (hf : ∀ n i, ∑ j : Fin 6, (mass (μ n) j / ‖q n j - q n i‖ ^ 3) • (q n j - q n i) =
      -(w n) • q n i)
    (L : (ℕ → ℝ) →+* K)
    (D : K →+ K) (hμ : D (L μ) = 1) (ho : D 1 = 0)
    (hm : ∀ a b, D (a * b) = a * D b + b * D a) :
    2 * D (L w) = L (fun n => 2 * (∑ j, mass (μ n) j * ‖q n j - q n 5‖⁻¹) +
      w n * ‖q n 5‖ ^ 2) := by
  let m : Fin 6 → ℕ → ℝ := fun i n => mass (μ n) i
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
  have fe (k : Fin 2) (i : Fin 6) : ∑ j, L (m j) * L (d i j) ^ 3 *
      (L (x k j) - L (x k i)) = -L w * L (x k i) := by
    simpa only [map_sum, map_mul, map_pow, map_sub, map_neg] using congrArg L (force k i)
  have dm (i : Fin 6) : D (L (m i)) = if i = 5 then 1 else 0 := by
    by_cases h : i = 5
    · subst i
      have g : m 5 = μ := by funext n; simp [m,mass]
      rw [g, hμ, if_pos rfl]
    have g : m i = 1 := by
      have hlt : i.val < 5 := by omega
      funext n; simp [m,mass,hlt]
    rw [g,map_one,ho,if_neg h]
  refine Eq.trans (massRate (L ∘ m) (L ∘ x 0) (L ∘ x 1) (fun i j => L (d i j)) (L w)
    ?_ ?_ ?_ ?_ (fe 0) (fe 1) D hm ho dm) ?_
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
  · have eq : (fun n => 2 * (∑ j, mass (μ n) j * ‖q n j - q n 5‖⁻¹) +
          w n * ‖q n 5‖ ^ 2) =
        2 * (∑ j, m j * d 5 j) + w * (x 0 5 ^ 2 + x 1 5 ^ 2) := by
      funext n
      simp [Finset.sum_apply,m,d,x,norm]
    rw [eq]
    simp only [Function.comp_apply,map_add,map_mul,map_ofNat,map_sum,map_pow]

-- An infinite supply of exceptions would give two families at the same
-- squared speed, hence the same derivative with respect to the mass.
private theorem exceptional :
    {μ : ℝ | ∃ (w : ℝ) (p q : Fin 6 → Vec2),
      IsCentralConfig μ p ∧ IsCentralConfig μ q ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖p j - p i‖ ^ 3) • (p j - p i) = -w • p i) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 ≠
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let μ : ℕ → ℝ := fun n => (e n).val
  have hi : Function.Injective μ := fun _ _ h => e.injective (Subtype.ext h)
  choose w p q hp hq fp fq ne using fun n => (e n).property
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  obtain ⟨D, hd, hc, hm⟩ := tangent (L μ) (infiniteSpeed μ hi L (fun _ => rfl))
  have ho : D 1 = 0 := by simpa using hc 1
  have a := liftRate μ w p hp fp L.toRingHom D hd ho hm
  have b := liftRate μ w q hq fq L.toRingHom D hd ho hm
  have ev := (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ))
    (f := fun n => 2 * (∑ j, mass (μ n) j * ‖p n j - p n 5‖⁻¹) + w n * ‖p n 5‖^2)
    (g := fun n => 2 * (∑ j, mass (μ n) j * ‖q n j - q n 5‖⁻¹) + w n * ‖q n 5‖^2)).mp (a.symm.trans b)
  obtain ⟨n,hn⟩ := ev.exists
  exact ne n hn

private theorem exceptionalAlgebraic (μ : ℝ) (h : ∃ (w : ℝ) (p q : Fin 6 → Vec2),
      IsCentralConfig μ p ∧ IsCentralConfig μ q ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖p j - p i‖ ^ 3) • (p j - p i) = -w • p i) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 ≠
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2) : IsAlgebraic ℚ μ := by
  by_contra ht
  obtain ⟨D,hd,hc,hm⟩ := tangent μ (show Transcendental ℚ μ from ht)
  obtain ⟨w,p,q,hp,hq,fp,fq,ne⟩ := h
  have ho : D 1 = 0 := by simpa using hc 1
  let L := Pi.evalRingHom (fun _ : ℕ => ℝ) 0
  have a := liftRate (fun _ => μ) (fun _ => w) (fun _ => p) (fun _ => hp) (fun _ => fp) L D hd ho hm
  have b := liftRate (fun _ => μ) (fun _ => w) (fun _ => q) (fun _ => hq) (fun _ => fq) L D hd ho hm
  exact ne (a.symm.trans b)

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


-- A missing square root forces a quadratic subextension.
theorem degreeTwo {K : Type} [Field K] (B : Subfield K)
    (E : IntermediateField B K) (y : K) (hy : y ∈ E) (hs : y ^ 2 ∈ B)
    (hn : y ∉ B) : 2 ∣ Module.finrank B E := by
  let a : B := ⟨y ^ 2,hs⟩
  let p : Polynomial B := X ^ 2 - C a
  have hm : p.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval y p = 0 := by
    rw [show p = X ^ 2 - C a from rfl, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hi : IsIntegral B y := ⟨p,hm,he⟩
  let D := IntermediateField.adjoin B ({y} : Set K)
  have hdiv : Module.finrank B D ∣ Module.finrank B E :=
    IntermediateField.finrank_dvd_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr hy)
  have hne : Module.finrank B D ≠ 1 := by
    intro h
    have mem : y ∈ D := IntermediateField.mem_adjoin_simple_self B y
    rw [IntermediateField.finrank_eq_one_iff.mp h, IntermediateField.mem_bot] at mem
    obtain ⟨b,hb⟩ := mem
    exact hn (hb ▸ b.property : y ∈ B)
  have hd : Module.finrank B D = 2 := by
    have le := Polynomial.natDegree_le_of_dvd (minpoly.dvd B y he) hm.ne_zero
    have hp : p.natDegree = 2 := natDegree_X_pow_sub_C
    have hd' : Module.finrank B D = (minpoly B y).natDegree := IntermediateField.adjoin.finrank hi
    have pos := minpoly.natDegree_pos hi
    omega
  rwa [hd] at hdiv

-- Every finite extension containing the indicated squares has even degree.
-- For an infinite extension Lean's finrank is zero.
theorem evenDegree {ι : Type} [Fintype ι] (o : ι) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (d : ι → ℕ → ℝ) (hd : ∀ i n, 0 ≤ d i n)
    (t : ℕ → ℝ) (ht : Function.Injective t) (ho : ∀ n, d o n ^ 2 = t n)
    (c k : ℝ) (he : ∀ n, ∑ i, m i * (d i n)⁻¹ = c + k * ∑ i, m i * d i n ^ 2) :
    letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
    let B := (IntermediateField.adjoin ℝ ({Hyperreal.ofSeq t} : Set Hyperreal)).toSubfield
    ∀ E : IntermediateField B Hyperreal, (∀ i, Hyperreal.ofSeq (d i) ^ 2 ∈ E) →
      2 ∣ Module.finrank B E := by
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  let B := (IntermediateField.adjoin ℝ ({L t} : Set Hyperreal)).toSubfield
  intro _ E sq
  let F := E.toSubfield
  let u (r : ℝ) : ℕ → ℝ := fun _ => r
  have hc (r : ℝ) : L (u r) ∈ F :=
    E.algebraMap_mem (⟨L (u r), (IntermediateField.adjoin ℝ {L t}).algebraMap_mem r⟩ : B)
  let x (i : ι) := L (u (m i)) * (L (d i))⁻¹
  have hp (i : ι) : 0 < L (u (m i)) := by
    change 0 < (↑(m i) : Hyperreal)
    exact_mod_cast hm i
  have hn (i : ι) : 0 ≤ x i := by
    apply mul_nonneg (hp i).le
    apply inv_nonneg.mpr
    exact Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall (hd i))
  have hs (i : ι) : x i ^ 2 ∈ F := by
    unfold x
    rw [mul_pow,inv_pow]
    exact F.mul_mem (F.pow_mem (hc _) _) (F.inv_mem (sq i))
  have eq : ∑ i, u (m i) * (d i)⁻¹ = u c + u k * ∑ i, u (m i) * d i ^ 2 := by
    funext n
    simpa [Finset.sum_apply,u] using he n
  have h := congrArg L eq
  simp only [map_sum,map_mul,map_add,map_pow,show ∀ a, L a⁻¹ = (L a)⁻¹ from fun _ => rfl] at h
  have sum : ∑ i, x i ∈ F := by
    unfold x
    rw [h]
    exact F.add_mem (hc _) (F.mul_mem (hc _) (F.sum_mem fun i _ => F.mul_mem (hc _) (sq i)))
  have hh := F.div_mem (descend x Finset.univ F (fun i _ => hn i) (fun i _ => hs i)
    sum o (Finset.mem_univ _)) (hc (m o))
  unfold x at hh
  rw [mul_comm,mul_div_cancel_right₀ _ (hp o).ne'] at hh
  have oo : d o ^ 2 = t := funext ho
  have ho' : L (d o) ^ 2 = L t := by rw [← map_pow,oo]
  have hy : L (d o) ∈ F := by simpa using F.inv_mem hh
  apply degreeTwo B E (L (d o)) hy
  · rw [ho']
    exact IntermediateField.mem_adjoin_simple_self ℝ _
  · exact parity (L t) (L (d o)) (infiniteSpeed t ht L (fun _ => rfl)) ho'

private theorem finiteCurve {α ι : Type} [Fintype ι] (P : α → Prop) (x : α → ℝ)
    (o : ι) (m : ι → ℝ) (hm : ∀ i, 0 < m i) (d : ι → α → ℝ)
    (hd : ∀ i q, 0 ≤ d i q) (ho : ∀ q, d o q ^ 2 = x q)
    (c k : ℝ) (he : ∀ q, P q → ∑ i, m i * (d i q)⁻¹ = c + k * ∑ i, m i * d i q ^ 2)
    (step : ∀ Q : ℕ → α, (∀ n, P (Q n)) → Function.Injective (x ∘ Q) →
      ∃ e : ℕ → ℕ, Function.Injective e ∧
        letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
        let B := (IntermediateField.adjoin ℝ
          ({Hyperreal.ofSeq (fun n => x (Q (e n)))} : Set Hyperreal)).toSubfield
        ∃ E : IntermediateField B Hyperreal, Odd (Module.finrank B E) ∧
          ∀ i, Hyperreal.ofSeq (fun n => d i (Q (e n))) ^ 2 ∈ E) :
    {z : ℝ | ∃ q, P q ∧ x q = z}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose Q hQ eq using fun n => (e n).property
  have hi : Function.Injective (x ∘ Q) := by
    intro i j h
    exact e.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  obtain ⟨f,hf,E,hodd,hs⟩ := step Q hQ hi
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
    (evenDegree o m hm (fun i n => d i (Q (f n))) (fun i n => hd i _)
      (x ∘ Q ∘ f) (hi.comp hf) (fun n => ho _) c k (fun n => he _ (hQ _)) E hs)) hodd

private theorem test {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    (r : Fin 6 → Vec2) :
    (∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i)) =
    2 * w * ∑ i, mass μ i * inner ℝ (q i) (r i) := by
  let T := fun i j => mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
    inner ℝ (q j - q i) (r i)
  have row (i : Fin 6) : ∑ j, T i j = -w * (mass μ i * inner ℝ (q i) (r i)) := by
    have force : ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -w • q i := by
      exact hf i
    calc
      _ = mass μ i * inner ℝ (∑ j, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i)) (r i) := by
        rw [sum_inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [T]
        rw [real_inner_smul_left]
        ring
      _ = _ := by rw [force, real_inner_smul_left]; ring
  have pair (i j : Fin 6) : mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i) = -(T i j + T j i) := by
    dsimp [T]
    rw [norm_sub_rev (q i) (q j), inner_sub_right, ← neg_sub (q j) (q i), inner_neg_left]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  simp_rw [row, ← Finset.mul_sum]
  ring

private theorem combine (μ : ℝ) (l : Fin 6) (P : (Fin 6 → Vec2) → Prop)
    (level : ∀ w : ℝ, {x : ℝ | ∃ q, (IsCentralConfig μ q ∧
      ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      P q ∧ ‖q l - q 5‖^2 = x}.Finite) :
    {x : ℝ | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q l - q 5‖^2 = x}.Finite := by
  refine ((finiteSquared μ).biUnion (fun w _ => level w)).subset ?_
  rintro _ ⟨q,hq,hp,rfl⟩
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i : Fin 6) : ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(ω ^ 2) • q i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa using hf i
  exact Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ ⟨q,⟨hq,force⟩,hp,rfl⟩


private theorem finiteLocal {K : Set (Fin 6 → Vec2)} {q : Fin 6 → Vec2}
    (f : (Fin 6 → Vec2) → ℝ) (hf : Continuous f)
    (S : Set ℝ) (hs : S.Finite) (h : ∀ᶠ r in 𝓝[K] q, f r ∈ S) :
    ∀ᶠ r in 𝓝[K] q, f r = f q := by
  have hn := (hs.sdiff (t := {f q})).isClosed.isOpen_compl
  have he : f q ∈ (S \ {f q})ᶜ := by simp
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds
    ((show ContinuousAt f q from hf.continuousAt) (hn.mem_nhds he))] with r hr hne
  exact Classical.byContradiction fun e => hne ⟨hr,e⟩

-- Only masses in the finite set of exceptional can satisfy the witnesses in H1.
def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → IsAlgebraic ℚ μ → ∀ w : ℝ,
    (∃ p q : Fin 6 → Vec2, IsCentralConfig μ p ∧ IsCentralConfig μ q ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖p j - p i‖ ^ 3) • (p j - p i) = -w • p i) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 ≠
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2) →
    ∀ l : Fin 6, l < 5 → ∀ Q : ℕ → Fin 6 → Vec2,
    (∀ n, IsCentralConfig μ (Q n) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖Q n j - Q n i‖ ^ 3) • (Q n j - Q n i) = -w • Q n i)) →
    Function.Injective (fun n => ‖Q n l - Q n 5‖ ^ 2) →
    ∃ e : ℕ → ℕ, Function.Injective e ∧
      letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
      let B := (IntermediateField.adjoin ℝ
        ({Hyperreal.ofSeq (fun n => ‖Q (e n) l - Q (e n) 5‖ ^ 2)} : Set Hyperreal)).toSubfield
      ∃ E : IntermediateField B Hyperreal, Odd (Module.finrank B E) ∧
        ∀ ij : Fin 6 × Fin 6, Hyperreal.ofSeq (fun n => ‖Q (e n) ij.1 - Q (e n) ij.2‖) ^ 2 ∈ E

def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ w u : ℝ,
    ∀ l : Fin 6, l < 5 → ∀ Q : ℕ → Fin 6 → Vec2,
    (∀ n, IsCentralConfig μ (Q n) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖Q n j - Q n i‖ ^ 3) • (Q n j - Q n i) = -w • Q n i) ∧
      2 * (∑ j, mass μ j * ‖Q n j - Q n 5‖⁻¹) + w * ‖Q n 5‖^2 = u) →
    Function.Injective (fun n => ‖Q n l - Q n 5‖ ^ 2) →
    ∃ e : ℕ → ℕ, Function.Injective e ∧
      letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
      let B := (IntermediateField.adjoin ℝ
        ({Hyperreal.ofSeq (fun n => ‖Q (e n) l - Q (e n) 5‖ ^ 2)} : Set Hyperreal)).toSubfield
      ∃ E : IntermediateField B Hyperreal, Odd (Module.finrank B E) ∧
        ∀ i : Fin 6, Hyperreal.ofSeq (fun n => ‖Q (e n) i - Q (e n) 5‖) ^ 2 ∈ E

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1.H2 := by
  classical
  intro h1 h2 μ hlt q _ p hp
  have hμ : 0 < μ := by linarith
  let l := p.val.1
  have hl : l < 5 := hp ▸ p.property
  let N (_ : Fin 6 → Vec2) := True
  let x (q : Fin 6 → Vec2) := ‖q l - q 5‖ ^ 2
  have hm (i : Fin 6) : 0 < mass μ i := by unfold mass; split <;> positivity
  have fin : {z : ℝ | ∃ q, IsCentralConfig μ q ∧ N q ∧ x q = z}.Finite := by
    apply combine μ l N
    intro w
    let W (q : Fin 6 → Vec2) := IsCentralConfig μ q ∧
      ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i
    let U (q : Fin 6 → Vec2) := 2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2
    let P (q : Fin 6 → Vec2) := W q ∧ N q
    suffices h : {z : ℝ | ∃ q, P q ∧ x q = z}.Finite by
      exact h.subset (by rintro _ ⟨q,hq,hn,rfl⟩; exact ⟨q,⟨hq,hn⟩,rfl⟩)
    by_cases bad : ∃ p q, W p ∧ W q ∧ U p ≠ U q
    · obtain ⟨p,q,hp,hq,ne⟩ := bad
      have step := h1 μ hlt
        (exceptionalAlgebraic μ ⟨w,p,q,hp.1,hq.1,hp.2,hq.2,ne⟩)
        w ⟨p,q,hp.1,hq.1,hp.2,hq.2,ne⟩
      refine finiteCurve P x ((l,5) : Fin 6 × Fin 6) (fun ij => mass μ ij.2 * mass μ ij.1)
        (fun ij => mul_pos (hm _) (hm _)) (fun ij r => ‖r ij.1 - r ij.2‖)
        (fun _ _ => norm_nonneg _) (fun _ => rfl) (2*w) 0 ?_ ?_
      · intro r hr
        have vir := test hr.1.2 r
        have eq (m a : ℝ) : m / a ^ 3 * a ^ 2 = m * a⁻¹ := by
          by_cases h : a = 0
          · simp [h]
          field_simp
        simp_rw [real_inner_self_eq_norm_sq, hr.1.1.2.2.1, mul_one, eq] at vir
        rw [zero_mul,add_zero,Fintype.sum_prod_type,Finset.sum_comm]
        exact vir
      · intro Q hQ hi
        exact step l hl Q (fun n => (hQ n).1) hi
    by_cases hex : ∃ p, W p
    · obtain ⟨p,hp⟩ := hex
      have hu (q) (hq : P q) : U q = U p := by
        by_contra ne
        exact bad ⟨q,p,hq.1,hp,ne⟩
      let M := ∑ j, mass μ j
      have hM : 0 < M := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
      refine finiteCurve P x l (mass μ) hm (fun i r => ‖r i - r 5‖)
        (fun _ _ => norm_nonneg _) (fun _ => rfl) ((U p + w/M)/2) (-w/(2*M)) ?_ ?_
      · intro r hr
        rw [rowIdentity r _ hr.1.1.2.1 5,hr.1.1.2.2.1,← hu r hr]
        unfold U
        change _ = _ + _ * (1 + M * _)
        field_simp
        ring
      · intro Q hQ hi
        exact h2 μ hlt w (U p) l hl Q
          (fun n => ⟨(hQ n).1.1,(hQ n).1.2,hu _ (hQ n)⟩) hi
    exact Set.finite_empty.subset (by rintro _ ⟨q,hq,_⟩; exact (hex ⟨q,hq.1⟩).elim)
  simp only [squaredDistanceVector,hp]
  apply finiteLocal (K := {r | IsCentralConfig μ r}) (q := q) x (by unfold x; fun_prop) _ fin
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨r,hr,trivial,rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1_H2_R1
