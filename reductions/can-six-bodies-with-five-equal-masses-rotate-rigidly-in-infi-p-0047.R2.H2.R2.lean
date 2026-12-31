import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Credit: @jobiweiss
-- Radial constraint obtained by varying the sixth mass.
-- The field and virial arguments extend my proof #397903.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R2

open Polynomial Algebra Filter TrivSqZeroExt
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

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
-- Exact positive remainder of the tangent inequality for inverse square root.
private theorem tangentGap (a b m : ℝ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    0 ≤ m / b - m / a + m / (2 * a ^ 3) * (b ^ 2 - a ^ 2) ∧
    (m / b - m / a + m / (2 * a ^ 3) * (b ^ 2 - a ^ 2) = 0 → b = a) := by
  rw [show m / b - m / a + m / (2 * a ^ 3) * (b ^ 2 - a ^ 2) =
    m * (b - a)^2 * (b + 2 * a) / (2 * b * a ^ 3) by field_simp; ring]
  refine ⟨by positivity, ?_⟩
  intro h
  by_contra hn
  have hpos : 0 < (b - a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  exact (show 0 < m * (b - a)^2 * (b + 2 * a) / (2 * b * a ^ 3) by positivity).ne' h

-- The common value yields a strict supporting linear functional at each point.
private theorem support {μ w : ℝ} (hμ : 0 < μ) {p q : Fin 6 → Vec2}
    (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q)
    (hs : 2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 =
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2)
    (k : Fin 6) (hne : ‖p k - p 5‖^2 ≠ ‖q k - q 5‖^2) :
    0 < ∑ j, mass μ j * ((‖p j - p 5‖⁻¹)^3 - w / (5 + μ)) *
      (‖q j - q 5‖^2 - ‖p j - p 5‖^2) := by
  let a := fun j => ‖p j - p 5‖
  let b := fun j => ‖q j - q 5‖
  let m := mass μ
  have hm (j) : 0 < m j := by unfold m mass; split <;> positivity
  let g := fun j => 2 * (m j * (b j)⁻¹ - m j * (a j)⁻¹) +
    m j * ((a j)⁻¹)^3 * (b j ^ 2 - a j ^ 2)
  have nn (j) : 0 ≤ g j ∧ (g j = 0 → a j ^ 2 = b j ^ 2) := by
    by_cases hj : j = 5
    · subst j; simp [g,a,b]
    have ha : 0 < a j := norm_sub_pos_iff.mpr (hp.1.ne hj)
    have hb : 0 < b j := norm_sub_pos_iff.mpr (hq.1.ne hj)
    obtain ⟨hl,he⟩ := tangentGap _ _ _ ha hb (hm j)
    have eq : g j = 2 * (m j / b j - m j / a j + m j / (2 * a j ^ 3) * (b j ^ 2 - a j ^ 2)) := by
      unfold g
      field_simp
    rw [eq]
    exact ⟨by linarith, fun h => congrArg (fun z : ℝ => z^2) (he (by linarith)).symm⟩
  have pos : 0 < ∑ j, g j := Finset.sum_pos' (fun j _ => (nn j).1)
    ⟨k,Finset.mem_univ _,lt_of_le_of_ne (nn k).1 (fun h => hne ((nn k).2 h.symm))⟩
  have total : ∑ j, m j = 5 + μ := by norm_num [m,mass,Fin.sum_univ_succ]; ring
  have ap := rowIdentity p m hp.2.1 5
  have aq := rowIdentity q m hq.2.1 5
  change (∑ j, m j * a j ^ 2) = _ at ap
  change (∑ j, m j * b j ^ 2) = _ at aq
  rw [total, show ∑ j, m j * ‖p j‖^2 = 1 from hp.2.2.1] at ap
  rw [total, show ∑ j, m j * ‖q j‖^2 = 1 from hq.2.2.1] at aq
  let t := w / (5 + μ)
  have tw : t * (5 + μ) = w := div_mul_cancel₀ _ (by positivity)
  have s (j) : m j * (((a j)⁻¹)^3 - t) * (b j ^ 2 - a j ^ 2) =
      g j + 2 * (m j * (a j)⁻¹ - m j * (b j)⁻¹) -
        t * (m j * b j ^ 2 - m j * a j ^ 2) := by unfold g; ring
  change 0 < ∑ j, m j * (((a j)⁻¹)^3 - t) * (b j ^ 2 - a j ^ 2)
  simp only [s, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ap, aq]
  change 2 * (∑ j, m j * (a j)⁻¹) + w * ‖p 5‖^2 =
      2 * (∑ j, m j * (b j)⁻¹) + w * ‖q 5‖^2 at hs
  rw [← tw] at hs
  linarith only [pos,hs]

-- No three distinct radial vectors on an affine line can carry the same
-- corrected radial energy and squared speed. The proof uses a strict support
-- inequality based at the middle configuration.
private theorem curved {μ w : ℝ} (hμ : 0 < μ)
    (Q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (Q n))
    (hs : ∀ n m, 2 * (∑ j, mass μ j * ‖Q n j - Q n 5‖⁻¹) + w * ‖Q n 5‖^2 =
      2 * (∑ j, mass μ j * ‖Q m j - Q m 5‖⁻¹) + w * ‖Q m 5‖^2)
    (x : ℕ → ℝ) (hx : Function.Injective x)
    (h0 : ∀ n, ‖Q n 0 - Q n 5‖^2 = x n)
    (aff : ∀ j, ∃ a b : ℝ, ∀ n, ‖Q n j - Q n 5‖^2 = a * x n + b) : False := by
  choose a b hab using aff
  have middle (i j k : ℕ) (hij : x i < x j) (hjk : x j < x k) : False := by
    let W := fun l => mass μ l * ((‖Q j l - Q j 5‖⁻¹)^3 - w / (5 + μ))
    have test (n : ℕ) (hne : x j ≠ x n) : 0 < (∑ l, W l * a l) * (x n - x j) := by
      have h := support hμ (hq j) (hq n) (hs j n) 0 (by rw [h0,h0]; exact hne)
      refine lt_of_lt_of_eq h ?_
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      change W l * (‖Q n l - Q n 5‖^2 - ‖Q j l - Q j 5‖^2) = _
      rw [hab,hab]
      ring
    have pos := pos_of_mul_pos_left (test k hjk.ne) (sub_pos.mpr hjk).le
    exact (mul_neg_of_pos_of_neg pos (sub_neg.mpr hij)).not_ge (test i hij.ne').le
  have ne01 := hx.ne (by decide : (0 : ℕ) ≠ 1)
  have ne02 := hx.ne (by decide : (0 : ℕ) ≠ 2)
  have ne12 := hx.ne (by decide : (1 : ℕ) ≠ 2)
  rcases lt_or_gt_of_ne ne01 with h|h
  · rcases lt_or_gt_of_ne ne12 with g|g
    · exact middle _ _ _ h g
    rcases lt_or_gt_of_ne ne02 with e|e
    · exact middle _ _ _ e g
    exact middle _ _ _ e h
  rcases lt_or_gt_of_ne ne02 with g|g
  · exact middle _ _ _ h g
  rcases lt_or_gt_of_ne ne12 with e|e
  · exact middle _ _ _ e g
  exact middle _ _ _ e h

-- Thin the sequence successively. Finitely many affine tests therefore suffice.
private theorem thinning {α : Type} (P : α → Prop) (x : α → ℝ) (y : Fin 6 → α → ℝ)
    (step : ∀ i, ∀ Q : ℕ → α, (∀ n, P (Q n)) → Function.Injective (x ∘ Q) →
      ∃ (a b : ℝ) (e : ℕ → ℕ), Function.Injective e ∧
        ∀ n, y i (Q (e n)) = a * x (Q (e n)) + b)
    (Q : ℕ → α) (hq : ∀ n, P (Q n)) (hi : Function.Injective (x ∘ Q))
    (S : Finset (Fin 6)) :
    ∃ R : ℕ → α, (∀ n, P (R n)) ∧ Function.Injective (x ∘ R) ∧
      ∀ i ∈ S, ∃ a b : ℝ, ∀ n, y i (R n) = a * x (R n) + b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Q,hq,hi,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨R,hr,hin,aff⟩ := ih
    obtain ⟨a,b,e,he,eq⟩ := step i R hr hin
    refine ⟨R ∘ e,fun n => hr _,hin.comp he,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact ⟨a,b,eq⟩
    obtain ⟨c,d,hcd⟩ := aff j hs
    exact ⟨c,d,fun n => hcd _⟩

-- A fixed value of the centre norm, and a fixed partition into at most
-- two radial classes, put the entire squared-radius vector on a line.
private theorem shells {μ z : ℝ} (Q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (Q n)) (hz : ∀ n, ‖Q n 5‖ ^ 2 = z)
    (mask : Fin 6 → Bool) (other : ℕ → ℝ)
    (hr : ∀ n j, j ≠ 5 → ‖Q n j - Q n 5‖^2 =
      if mask j then ‖Q n 0 - Q n 5‖^2 else other n) :
    ∀ j, ∃ a b : ℝ, ∀ n, ‖Q n j - Q n 5‖^2 = a * ‖Q n 0 - Q n 5‖^2 + b := by
  let x := fun n => ‖Q n 0 - Q n 5‖^2
  let A := fun j : Fin 6 => if j = 5 then (0 : ℝ) else if mask j then 1 else 0
  let B := fun j : Fin 6 => if j = 5 then (0 : ℝ) else if mask j then 0 else 1
  have rep (n j) : mass μ j * ‖Q n j - Q n 5‖^2 = A j * x n + B j * other n := by
    by_cases hj : j = 5
    · simp [hj,A,B]
    have lt : j.val < 5 := by omega
    rw [hr n j hj]
    cases h : mask j <;> simp [A,B,x,hj,h,mass,lt]
  let a := ∑ j, A j
  let b := ∑ j, B j
  let c := 1 + (∑ j, mass μ j) * z
  have eq (n) : a * x n + b * other n = c := by
    have e := rowIdentity (Q n) (mass μ) (hq n).2.1 5
    rw [(hq n).2.2.1,hz] at e
    simpa only [rep, Finset.sum_add_distrib, ← Finset.sum_mul] using e
  intro j
  by_cases hj : j = 5
  · exact ⟨0,0,fun n => by simp [hj]⟩
  by_cases h : mask j = true
  · exact ⟨1,0,fun n => by simp [hr n j hj,h]⟩
  have bp : 0 < b := Finset.sum_pos' (fun i _ => by unfold B; split_ifs <;> norm_num)
    ⟨j,Finset.mem_univ _,by simp [B,hj,h]⟩
  refine ⟨-a/b,c/b,fun n => ?_⟩
  rw [hr n j hj,if_neg h]
  change other n = -a/b * x n + c/b
  field_simp
  linarith only [eq n]

private theorem lineFinite {μ w : ℝ} (hμ : 0 < μ) (P : (Fin 6 → Vec2) → Prop)
    (hc : ∀ q, P q → IsCentralConfig μ q)
    (energy : ∀ p q, P p → P q →
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 =
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2)
    (aff : ∀ Q : ℕ → Fin 6 → Vec2, (∀ n, P (Q n)) →
      Function.Injective (fun n => ‖Q n 0 - Q n 5‖^2) →
      ∀ j, ∃ a b : ℝ, ∀ n, ‖Q n j - Q n 5‖^2 = a * ‖Q n 0 - Q n 5‖^2 + b) :
    {x : ℝ | ∃ q, P q ∧ ‖q 0 - q 5‖^2 = x}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose Q hQ he using fun n => (e n).property
  have hi : Function.Injective (fun n => ‖Q n 0 - Q n 5‖^2) := by
    intro i j h
    exact e.injective (Subtype.ext ((he i).symm.trans (h.trans (he j))))
  exact curved hμ Q (fun n => hc _ (hQ n)) (fun i j => energy _ _ (hQ i) (hQ j))
    _ hi (fun _ => rfl) (aff Q hQ hi)

-- A directly solved subclass: two shells, any prescribed centre norm, and
-- one common corrected energy at this speed. The partition may vary.
private theorem twoShellFinite {μ w : ℝ} (hμ : 0 < μ) (z : ℝ)
    (P : (Fin 6 → Vec2) → Prop) (hc : ∀ q, P q → IsCentralConfig μ q)
    (energy : ∀ p q, P p → P q →
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 =
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2) :
    {x : ℝ | ∃ q, P q ∧ ‖q 5‖^2 = z ∧
      (∃ b : ℝ, ∀ j : Fin 6, j ≠ 5 → ‖q j - q 5‖^2 = ‖q 0 - q 5‖^2 ∨ ‖q j - q 5‖^2 = b) ∧
      ‖q 0 - q 5‖^2 = x}.Finite := by
  classical
  let S := fun mask : Fin 6 → Bool => fun q : Fin 6 → Vec2 =>
    P q ∧ ‖q 5‖^2 = z ∧ ∃ b : ℝ, ∀ j : Fin 6, j ≠ 5 → ‖q j - q 5‖^2 =
      if mask j then ‖q 0 - q 5‖^2 else b
  have one (mask) : {x : ℝ | ∃ q, S mask q ∧ ‖q 0 - q 5‖^2 = x}.Finite := by
    refine lineFinite (w := w) hμ (S mask) (fun q h => hc q h.1)
      (fun p q hp hq => energy p q hp.1 hq.1) ?_
    intro Q hQ _
    choose b hb using fun n => (hQ n).2.2
    exact shells Q (fun n => hc _ (hQ n).1) (fun n => (hQ n).2.1) mask b hb
  refine (Set.finite_iUnion one).subset ?_
  rintro _ ⟨q,hq,hz,⟨b,hb⟩,rfl⟩
  refine Set.mem_iUnion.mpr ⟨fun j => decide (‖q j - q 5‖^2 = ‖q 0 - q 5‖^2),
    q, ⟨hq,hz,b,?_⟩,rfl⟩
  intro j hj
  simp only [decide_eq_true_eq]
  split
  · assumption
  · exact (hb j hj).resolve_left (by assumption)

private theorem combine (μ : ℝ) (P : (Fin 6 → Vec2) → Prop)
    (level : ∀ w : ℝ, {x : ℝ | ∃ q, (IsCentralConfig μ q ∧
      ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      P q ∧ ‖q 0 - q 5‖^2 = x}.Finite) :
    {x : ℝ | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q 0 - q 5‖^2 = x}.Finite := by
  refine ((finiteSquared μ).biUnion (fun w _ => level w)).subset ?_
  rintro _ ⟨q,hq,hp,rfl⟩
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i : Fin 6) : ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(ω ^ 2) • q i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa using hf i
  exact Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ ⟨q,⟨hq,force⟩,hp,rfl⟩

-- Unconditional. The same exceptional set works simultaneously for every
-- prescribed centre norm, every labelling of the shells and every speed.
private theorem twoShellResult :
    ∃ B : Set ℝ, B.Finite ∧ (∀ μ ∈ B, IsAlgebraic ℚ μ) ∧
      ∀ μ : ℝ, 0 < μ → μ ∉ B → ∀ z : ℝ,
      {x : ℝ | ∃ q, IsCentralConfig μ q ∧
        (‖q 5‖^2 = z ∧ ∃ b : ℝ, ∀ j : Fin 6, j ≠ 5 →
          ‖q j - q 5‖^2 = ‖q 0 - q 5‖^2 ∨ ‖q j - q 5‖^2 = b) ∧
        ‖q 0 - q 5‖^2 = x}.Finite := by
  refine ⟨_,exceptional,exceptionalAlgebraic,?_⟩
  intro μ hμ hn z
  apply combine
  intro w
  let K := fun q : Fin 6 → Vec2 => IsCentralConfig μ q ∧
    ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i
  have s := twoShellFinite (w := w) hμ z K (fun _ h => h.1)
    (fun p q hp hq => Classical.byContradiction fun e =>
      hn ⟨w,p,q,hp.1,hq.1,hp.2,hq.2,e⟩)
  refine s.subset ?_
  rintro _ ⟨q,hq,⟨hz,hs⟩,rfl⟩
  exact ⟨q,hq,hz,hs,rfl⟩

-- Exceptional speeds can occur only at the finite algebraic set proved above.
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → IsAlgebraic ℚ μ → ∀ w : ℝ,
    let K := fun q : Fin 6 → Vec2 => IsCentralConfig μ q ∧
      ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i
    (∃ p q, K p ∧ K q ∧
      2 * (∑ j, mass μ j * ‖p j - p 5‖⁻¹) + w * ‖p 5‖^2 ≠
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2) →
    {x : ℝ | ∃ q, K q ∧ ‖q 0 - q 5‖^2 = x}.Finite

-- It suffices to find one infinite affine subsequence in the chosen two
-- coordinates. The subsequence and line may depend on the second label.
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ (w u : ℝ) (j : Fin 6), j ≠ 0 → j ≠ 5 →
    ∀ Q : ℕ → Fin 6 → Vec2,
    (∀ n, IsCentralConfig μ (Q n)) →
    (∀ n i, ∑ k : Fin 6, (mass μ k / ‖Q n k - Q n i‖ ^ 3) • (Q n k - Q n i) =
      -w • Q n i) →
    (∀ n, 2 * (∑ k, mass μ k * ‖Q n k - Q n 5‖⁻¹) + w * ‖Q n 5‖^2 = u) →
    (∀ n, Q n 5 = 0 → ¬ ∃ b : ℝ, ∀ k : Fin 6, k ≠ 5 →
      ‖Q n k - Q n 5‖^2 = ‖Q n 0 - Q n 5‖^2 ∨ ‖Q n k - Q n 5‖^2 = b) →
    Function.Injective (fun n => ‖Q n 0 - Q n 5‖^2) →
    (∀ n m : ℕ, n ≠ m →
      0 < ∑ k, mass μ k * ((‖Q n k - Q n 5‖⁻¹)^3 - w / (5 + μ)) *
        (‖Q m k - Q m 5‖^2 - ‖Q n k - Q n 5‖^2)) →
    ∃ (a b : ℝ) (e : ℕ → ℕ), Function.Injective e ∧
      ∀ n, ‖Q (e n) j - Q (e n) 5‖^2 = a * ‖Q (e n) 0 - Q (e n) 5‖^2 + b


theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2.H2 := by
  classical
  intro ex reg μ hμ
  have fixedLevel (w : ℝ) :
      {x : ℝ | ∃ q, (IsCentralConfig μ q ∧
        ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
        ‖q 0 - q 5‖^2 = x}.Finite := by
    classical
    let K := fun q : Fin 6 → Vec2 => IsCentralConfig μ q ∧
        ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i
    let U := fun q : Fin 6 → Vec2 =>
      2 * (∑ j, mass μ j * ‖q j - q 5‖⁻¹) + w * ‖q 5‖^2
    by_cases bad : ∃ p q, K p ∧ K q ∧ U p ≠ U q
    · obtain ⟨p,q,hp,hq,hne⟩ := bad
      have alg := exceptionalAlgebraic μ ⟨w,p,q,hp.1,hq.1,hp.2,hq.2,hne⟩
      exact ex μ hμ alg w ⟨p,q,hp,hq,hne⟩
    have en (p q) (hp : K p) (hq : K q) : U p = U q :=
      Classical.byContradiction fun h => bad ⟨p,q,hp,hq,h⟩
    let simple := fun q : Fin 6 → Vec2 => ∃ b : ℝ, ∀ j : Fin 6, j ≠ 5 →
      ‖q j - q 5‖^2 = ‖q 0 - q 5‖^2 ∨ ‖q j - q 5‖^2 = b
    let P := fun q => K q ∧ (q 5 = 0 → ¬ simple q)
    let y := fun j (q : Fin 6 → Vec2) => ‖q j - q 5‖^2
    have curvedPart : {x : ℝ | ∃ q, P q ∧ ‖q 0 - q 5‖^2 = x}.Finite := by
      classical
      by_contra hinf
      let e := Set.Infinite.natEmbedding _ hinf
      choose Q hQ he using fun n => (e n).property
      have hi : Function.Injective (y 0 ∘ Q) := by
        intro i j h
        exact e.injective (Subtype.ext ((he i).symm.trans (h.trans (he j))))
      have step : ∀ i, ∀ R : ℕ → Fin 6 → Vec2, (∀ n, P (R n)) → Function.Injective (y 0 ∘ R) →
          ∃ (a b : ℝ) (f : ℕ → ℕ), Function.Injective f ∧
            ∀ n, y i (R (f n)) = a * y 0 (R (f n)) + b := by
        intro i R hR inj
        by_cases h : i = 0
        · exact ⟨1,0,id,Function.injective_id,by simp [h]⟩
        by_cases g : i = 5
        · exact ⟨0,0,id,Function.injective_id,by simp [g,y]⟩
        exact reg μ hμ w (U (R 0)) i h g R (fun n => (hR n).1.1) (fun n => (hR n).1.2)
          (fun n => en _ _ (hR n).1 (hR 0).1) (fun n => (hR n).2) inj
          (fun n m ne => support (w := w) hμ (hR n).1.1 (hR m).1.1
            (en _ _ (hR n).1 (hR m).1) 0 (inj.ne ne))
      obtain ⟨R,hr,hin,aff⟩ := thinning P (y 0) y step Q hQ hi Finset.univ
      exact curved (w := w) hμ R (fun n => (hr n).1.1)
        (fun n m => en _ _ (hr n).1 (hr m).1) _ hin (fun _ => rfl) (fun j => aff j (Finset.mem_univ _))
    have small := twoShellFinite (w := w) hμ 0 K (fun _ h => h.1) en
    refine (small.union curvedPart).subset ?_
    rintro _ ⟨q,hq,rfl⟩
    by_cases h : q 5 = 0 ∧ simple q
    · exact Or.inl ⟨q,hq,by simp [h.1],h.2,rfl⟩
    exact Or.inr ⟨q,⟨hq,fun a b => h ⟨a,b⟩⟩,rfl⟩
  have fin := combine μ (fun _ => True) (fun w => by
    refine (fixedLevel w).subset ?_
    rintro _ ⟨q,hq,_,rfl⟩
    exact ⟨q,hq,rfl⟩)
  let S := fin.toFinset
  refine ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a), ?_⟩
  intro q hq
  have h : ‖q 0 - q 5‖^2 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨q,hq,trivial,rfl⟩
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero h (by simp)

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R2
