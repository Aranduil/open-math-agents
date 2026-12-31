import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Nonuniform case from my PR #405169. The new equiradial argument follows finiteNonuniform.
-- Centered configurations. Reuses my fixed-profile lemmas from #401638 and #404207.
-- Two-shell exclusion and classification from my #404816.
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R3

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
private theorem test {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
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
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa using hf i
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

-- The virial identity turns speed finiteness into finiteness of potential levels.
private theorem levels (μ : ℝ) :
    {u : ℝ | ∃ q, IsCentralConfig μ q ∧
      u = ∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖}.Finite := by
  refine ((finiteSquared μ).image (fun x => 2 * x)).subset ?_
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  refine ⟨ω^2, ⟨q,hq,?_⟩, ?_⟩
  · intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa using hf i
  have vir := test hf q
  have eq (m x : ℝ) : m / x ^ 3 * x ^ 2 = m / x := by
    by_cases h : x = 0
    · simp [h]
    field_simp
  simp_rw [real_inner_self_eq_norm_sq, hq.2.2.1, mul_one, eq] at vir
  exact vir.symm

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

-- A symmetric hollow five-by-five array annihilating the constant and weight
-- vectors is determined by the entry joining the two distinguished vertices.
private theorem eliminateFive (a b x y z A B C D E F G H I : ℝ)
    (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (s0 : A + B + C = 0) (s1 : D + E + F = 0)
    (s2 : A + D + G + H = 0) (s3 : B + E + G + I = 0) (s4 : C + F + H + I = 0)
    (t0 : x*A + y*B + z*C = 0) (t1 : x*D + y*E + z*F = 0)
    (t2 : a*A + b*D + y*G + z*H = 0)
    (t3 : a*B + b*E + x*G + z*I = 0)
    (t4 : a*C + b*F + x*H + y*I = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∧ G = 0 ∧ H = 0 ∧ I = 0 := by
  have g : G = C + F := by linarith
  have h : H = B + E := by linarith
  have i : I = A + D := by linarith
  have m : 2 * (x-y) * (x-z) * I = 0 := by
    linear_combination x*t2 + y*t3 + z*t4 - a*t0 - b*t1 +
      2*x*(t0+t1) - 2*x*(y+z)*(s0+s1) +
      (2*x^2-2*x*(y+z))*i - 2*x*y*g - 2*x*z*h
  have iz := (mul_eq_zero.mp m).resolve_left (mul_ne_zero
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hxz))
  have hz : (y-z) * H = 0 := by linear_combination t0+t1 - z*(s0+s1) + (y-z)*h + (x-z)*i - (x-z)*iz
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hyz)
  have gz : G = 0 := by linarith
  have az : (a-b) * A = 0 := by linear_combination t2 - y*gz - z*hz' + b*i - b*iz
  have az' := (mul_eq_zero.mp az).resolve_left (sub_ne_zero.mpr hab)
  have bz : (y-z) * B = 0 := by linear_combination t0 - z*s0 - (x-z)*az'
  have bz' := (mul_eq_zero.mp bz).resolve_left (sub_ne_zero.mpr hyz)
  exact ⟨az',bz',by linarith,by linarith,by linarith,by linarith,gz,hz',iz⟩

private theorem pin (c : Fin 6 → ℝ) (u : Equiv.Perm (Fin 6)) (hu : u 5 = 5)
    (hab : c (u 0) ≠ c (u 1)) (hxy : c (u 2) ≠ c (u 3))
    (hxz : c (u 2) ≠ c (u 4)) (hyz : c (u 3) ≠ c (u 4))
    (L : Fin 6 → Fin 6 → ℝ) (sym : ∀ i j, L i j = L j i) (diag : ∀ i, L i i = 0)
    (last : ∀ i, L i 5 = 0) (first : L (u 0) (u 1) = 0)
    (s : ∀ i, ∑ j, L i j = 0) (t : ∀ i, ∑ j, c j * L i j = 0) :
    ∀ i j, L i j = 0 := by
  let M := fun i j => L (u i) (u j)
  let v := fun i => c (u i)
  have ss (i) : ∑ j, M i j = 0 := (Equiv.sum_comp u (L (u i))).trans (s _)
  have tt (i) : ∑ j, v j * M i j = 0 :=
    (Equiv.sum_comp u (fun j => c j * L (u i) j)).trans (t _)
  have d (i) : M i i = 0 := diag _
  have l (i) : M i 5 = 0 := by simp [M, hu, last]
  have r (i) : M 5 i = 0 := (sym _ _).trans (l i)
  have f : M 0 1 = 0 := first
  have e (i j) : M i j = M j i := sym _ _
  have zero := eliminateFive (v 0) (v 1) (v 2) (v 3) (v 4)
    (M 0 2) (M 0 3) (M 0 4) (M 1 2) (M 1 3) (M 1 4) (M 2 3) (M 2 4) (M 3 4)
    hab hxy hxz hyz
  have ans : M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 0 4 = 0 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧
      M 1 4 = 0 ∧ M 2 3 = 0 ∧ M 2 4 = 0 ∧ M 3 4 = 0 := by
    have rows (g : Fin 6 → ℝ) : ∑ j, g j = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
      simp [Fin.sum_univ_succ, add_assoc]
    have ss0 := ss 0
    have ss1 := ss 1
    have ss2 := ss 2
    have ss3 := ss 3
    have ss4 := ss 4
    have tt0 := tt 0
    have tt1 := tt 1
    have tt2 := tt 2
    have tt3 := tt 3
    have tt4 := tt 4
    simp only [rows, e 1 0, e 2 0, e 2 1, e 3 0, e 3 1, e 3 2, e 4 0, e 4 1, e 4 2, e 4 3, d, l, f, mul_zero, zero_add, add_zero] at ss0 ss1 ss2 ss3 ss4 tt0 tt1 tt2 tt3 tt4
    apply zero
    · exact ss0
    · exact ss1
    · exact ss2
    · exact ss3
    · exact ss4
    · exact tt0
    · exact tt1
    · exact tt2
    · exact tt3
    · exact tt4
  obtain ⟨a,b,c',d',g,h,k,m,n⟩ := ans
  intro i j
  obtain ⟨i,rfl⟩ := u.surjective i
  obtain ⟨j,rfl⟩ := u.surjective j
  change M i j = 0
  fin_cases i <;> fin_cases j <;> simp [d,l,r,f,a,b,c',d',g,h,k,m,n,e 1 0, e 2 0, e 2 1, e 3 0, e 3 1, e 3 2, e 4 0, e 4 1, e 4 2, e 4 3]

-- Strict convexity rules out any middle point among three distinct points
-- of the same potential level on an affine line in squared distance space.
private theorem strictLevel {μ : ℝ} (hμ : 0 < μ) (p q r : Fin 6 → Vec2)
    (ip : Function.Injective p) (iq : Function.Injective q) (ir : Function.Injective r)
    (same : ∀ s ∈ ({p,r} : Set (Fin 6 → Vec2)),
      (∑ i, ∑ j, mass μ i * mass μ j / ‖s j - s i‖) =
      ∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (aff : ∀ i j, a * (‖p j - p i‖^2 - ‖q j - q i‖^2) +
        b * (‖r j - r i‖^2 - ‖q j - q i‖^2) = 0) :
    ∀ i j, ‖p j - p i‖^2 = ‖q j - q i‖^2 := by
  let V := fun (s : Fin 6 → Vec2) i j => mass μ i * mass μ j / ‖s j - s i‖
  let G := fun i j => a * (V p i j - V q i j) + b * (V r i j - V q i j)
  have total : ∑ i, ∑ j, G i j = 0 := by
    dsimp [G,V]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      same p (by simp), same r (by simp), sub_self, mul_zero, add_zero]
  have hm (i) : 0 < mass μ i := by unfold mass; split <;> positivity
  have pair (i j) : 0 ≤ G i j ∧ (G i j = 0 → ‖p j - p i‖^2 = ‖q j - q i‖^2) := by
    by_cases h : j = i
    · subst j; simp [G,V]
    have hq := norm_sub_pos_iff.mpr (iq.ne h)
    have m := mul_pos (hm i) (hm j)
    obtain ⟨hp, he⟩ := tangentGap _ _ _ hq (norm_sub_pos_iff.mpr (ip.ne h)) m
    have hr := (tangentGap _ _ _ hq (norm_sub_pos_iff.mpr (ir.ne h)) m).1
    have eq := congrArg (fun x => mass μ i * mass μ j / (2 * ‖q j - q i‖ ^ 3) * x) (aff i j)
    dsimp [G,V]
    have nn := mul_nonneg hb hr
    constructor
    · linarith only [mul_nonneg ha.le hp, nn, eq]
    intro hz
    apply congrArg (fun t : ℝ => t^2)
    apply he
    apply (mul_left_cancel₀ ha.ne')
    linarith only [mul_nonneg ha.le hp, nn, eq, hz]
  intro i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg fun l _ => (pair k l).1)).mp total i (Finset.mem_univ _)
  exact (pair i j).2 ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => (pair i k).1)).mp row j (Finset.mem_univ _))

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

private theorem constraints {μ : ℝ} {v : Fin 6 → ℝ} {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (hz : q 5 = 0) (hv : ∀ i, ‖q i - q 5‖^2 = v i) :
    let c := fun j => mass μ j / (Real.sqrt (v j)) ^ 3
    (∀ i, ∑ j, ‖q j - q i‖^2 = (∑ j, v j) + (∑ _ : Fin 6, (1:ℝ)) * v i) ∧
    (∀ i, ∑ j, c j * ‖q j - q i‖^2 = (∑ j, c j * v j) + (∑ j, c j) * v i) := by
  intro c
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have a : ∑ j, (1:ℝ) • q j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hq.2.1
    intro j _
    by_cases h : j = 5
    · simp [h,hz]
    have hj : j.val < 5 := by omega
    simp [mass,hj]
  have b : ∑ j, c j • q j = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (5 : Fin 6))]
    simpa [c, ← hv, hz] using hf 5
  simp only [hz,sub_zero] at hv
  constructor
  · intro i
    simpa only [one_mul,hv] using rowIdentity q (fun _ => 1) a i
  · intro i
    simpa only [hv] using rowIdentity q c b i

private theorem twoValues {α : Type} (S : Set α) (x y : α → ℝ)
    (mid : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, x p ≤ x q → x q ≤ x r → y p = y q ∨ y q = y r) :
    (y '' S).Finite := by
  by_cases h : ∃ p ∈ S, ∃ q ∈ S, y p ≠ y q
  · obtain ⟨p,hp,q,hq,hne⟩ := h
    have pair (a) (ha : a ∈ S) (b) (hb : b ∈ S) (hne : y a ≠ y b) (le : x a ≤ x b) :
        (y '' S).Finite := by
      refine (Set.finite_singleton (y b) |>.insert (y a)).subset ?_
      rintro _ ⟨r,hr,rfl⟩
      change y r = y a ∨ y r = y b
      rcases le_total (x r) (x a) with e|e
      · exact Or.inl ((mid r hr a ha b hb e le).resolve_right hne)
      rcases le_total (x b) (x r) with g|g
      · exact Or.inr ((mid a ha b hb r hr le g).resolve_left hne).symm
      exact (mid a ha r hr b hb e g).imp Eq.symm id
    rcases le_total (x p) (x q) with e|e
    · exact pair _ hp _ hq hne e
    exact pair _ hq _ hp hne.symm e
  apply Set.Subsingleton.finite
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact Classical.byContradiction fun hn => h ⟨p,hp,q,hq,hn⟩

private theorem centered {μ : ℝ} (hμ : 0 < μ) (v : Fin 6 → ℝ)
    (u : Equiv.Perm (Fin 6)) (hu : u 5 = 5)
    (good : let c := fun j => mass μ j / (Real.sqrt (v j)) ^ 3
            c (u 0) ≠ c (u 1) ∧ c (u 2) ≠ c (u 3) ∧
            c (u 2) ≠ c (u 4) ∧ c (u 3) ≠ c (u 4)) (s t : Fin 6) :
    ((fun q : Fin 6 → Vec2 => ‖q s - q t‖^2) ''
      {q | IsCentralConfig μ q ∧ q 5 = 0 ∧ ∀ i, ‖q i - q 5‖ ^ 2 = v i}).Finite := by
  let c := fun j => mass μ j / (Real.sqrt (v j)) ^ 3
  let P := fun q : Fin 6 → Vec2 => ∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖
  let K := {q | IsCentralConfig μ q ∧ q 5 = 0 ∧ ∀ i, ‖q i - q 5‖ ^ 2 = v i}
  let x := fun q : Fin 6 → Vec2 => ‖q (u 1) - q (u 0)‖^2
  let y := fun q : Fin 6 → Vec2 => ‖q s - q t‖^2
  have one (w : ℝ) : (y '' {q ∈ K | P q = w}).Finite := by
    apply twoValues _ x
    rintro p ⟨hp,ep⟩ q ⟨hq,eq⟩ r ⟨hr,er⟩ le ge
    have aff (a b : ℝ) (zero : a * (x p - x q) + b * (x r - x q) = 0) :
        ∀ i j, a * (‖p j - p i‖^2 - ‖q j - q i‖^2) +
          b * (‖r j - r i‖^2 - ‖q j - q i‖^2) = 0 := by
      let L := fun i j => a * (‖p j - p i‖^2 - ‖q j - q i‖^2) +
          b * (‖r j - r i‖^2 - ‖q j - q i‖^2)
      have cp := constraints hp.1 hp.2.1 hp.2.2
      have cq := constraints hq.1 hq.2.1 hq.2.2
      have cr := constraints hr.1 hr.2.1 hr.2.2
      obtain ⟨hab,hxy,hxz,hyz⟩ := good
      refine pin c u hu hab hxy hxz hyz L ?_ ?_ ?_ zero ?_ ?_
      · intro i j
        dsimp [L]
        rw [norm_sub_rev (p j), norm_sub_rev (q j), norm_sub_rev (r j)]
      · intro i; simp [L]
      · intro i
        dsimp [L]
        rw [norm_sub_rev (p 5), norm_sub_rev (q 5), norm_sub_rev (r 5),
          hp.2.2, hq.2.2, hr.2.2]
        ring
      · intro i
        simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, cp.1, cq.1, cr.1, sub_self, mul_zero, add_zero]
      · intro i
        have mult (z a b x y t : ℝ) : z * (a*(x-t) + b*(y-t)) = a*(z*x-z*t)+b*(z*y-z*t) := by ring
        dsimp [L,c]
        simp_rw [mult, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, cp.2, cq.2, cr.2]
        ring
    rcases ge.eq_or_lt with he|hl
    · right
      have h := aff 0 1 (by rw [he]; ring)
      have z := h t s
      unfold y
      linarith
    left
    have same : ∀ z ∈ ({p,r} : Set (Fin 6 → Vec2)), P z = P q := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro z (rfl|rfl)
      · exact ep.trans eq.symm
      · exact er.trans eq.symm
    exact strictLevel hμ p q r hp.1.1 hq.1.1 hr.1.1 same (x r - x q) (x q - x p)
      (sub_pos.mpr hl) (sub_nonneg.mpr le) (aff _ _ (by ring)) t s
  refine ((levels μ).biUnion (fun w _ => one w)).subset ?_
  rintro _ ⟨q,hq,rfl⟩
  exact Set.mem_biUnion ⟨q,hq.1,rfl⟩ ⟨q,⟨hq,rfl⟩,rfl⟩

-- Householder reflections align one further label while preserving those aligned.
open scoped InnerProductSpace
theorem align (p q : Fin 6 → Vec2) (hp : p 5 = 0) (hq : q 5 = 0)
    (d : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) (s : Finset (Fin 6)) :
    ∃ A : Vec2 ≃ₗᵢ[ℝ] Vec2, ∀ i ∈ s, A (p i) = q i := by
  have n (i) : ‖p i‖ = ‖q i‖ := by
    have e := d i 5
    rw [hp,hq,sub_zero,sub_zero] at e
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt e
  have g (i j) : inner ℝ (p i) (p j) = inner ℝ (q i) (q j) := by
    have e := d i j
    rw [norm_sub_sq_real,norm_sub_sq_real,n,n] at e
    linarith
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,hA⟩ := ih
    let K := (ℝ ∙ (A (p i) - q i))ᗮ
    refine ⟨A.trans K.reflection, ?_⟩
    intro j hj
    change K.reflection (A (p j)) = q j
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact Submodule.reflection_sub ((A.norm_map _).trans (n _))
    apply Eq.trans _ (hA j hs)
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_left,A.inner_map_map,hA j hs,g,sub_self]

private theorem recover {μ : ℝ} {p q : Fin 6 → Vec2}
    (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q)
    (zp : p 5 = 0) (zq : q 5 = 0) (e : (fun q : Fin 6 → Vec2 => fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) p = (fun q : Fin 6 → Vec2 => fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) q) : (fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) p = (fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) q := by
  have E (i : Fin 4) := congrFun e i
  have a := hp.2.2.1
  have b := hq.2.2.1
  simp [Fin.sum_univ_succ, mass, zp,zq] at a b
  have e0 : ‖p 0‖^2 = ‖q 0‖^2 := E 0
  have e1 : ‖p 1‖^2 = ‖q 1‖^2 := E 1
  have e2 : ‖p 2‖^2 = ‖q 2‖^2 := E 2
  have e3 : ‖p 3‖^2 = ‖q 3‖^2 := E 3
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · change ‖p 4‖^2 = ‖q 4‖^2
    linarith
  · change ‖p 5‖^2 = ‖q 5‖^2
    rw [zp,zq]

theorem fourFibre (μ : ℝ) (hm : 0 < μ) (v : Fin 4 → ℝ) :
    ((fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2) '' {q ∈ {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
      (∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧ ‖q (u 0)‖^2 ≠ ‖q (u 1)‖^2 ∧
        ‖q (u 2)‖^2 ≠ ‖q (u 3)‖^2 ∧ ‖q (u 2)‖^2 ≠ ‖q (u 4)‖^2 ∧ ‖q (u 3)‖^2 ≠ ‖q (u 4)‖^2)} | (fun q : Fin 6 → Vec2 => fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) q = v}).Finite := by
  let S := {q ∈ {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
      (∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧ ‖q (u 0)‖^2 ≠ ‖q (u 1)‖^2 ∧
        ‖q (u 2)‖^2 ≠ ‖q (u 3)‖^2 ∧ ‖q (u 2)‖^2 ≠ ‖q (u 4)‖^2 ∧ ‖q (u 3)‖^2 ≠ ‖q (u 4)‖^2)} | (fun q : Fin 6 → Vec2 => fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) q = v}
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · change ((fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2) '' S).Finite
    simp [h]
  obtain ⟨u,hu,ha,hb,hc,hd⟩ := hp.1.2.2
  let c := fun j => mass μ j / (Real.sqrt ((fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) p j)) ^ 3
  have one (i : Fin 6) (hi : i ≠ 5) : mass μ (u i) = 1 := by
    have ne : u i ≠ 5 := fun e => hi (u.injective (e.trans hu.symm))
    exact if_pos (by omega)
  have diff (i j : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5)
      (e : (fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) p (u i) ≠ (fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) p (u j)) : c (u i) ≠ c (u j) := by
    intro eq
    simp only [c,one i hi,one j hj,Real.sqrt_sq (norm_nonneg _),one_div,
      inv_inj,pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (3:ℕ) ≠ 0)] at eq
    exact e (congrArg (fun z : ℝ => z^2) eq)
  have fin (e : Fin 6 × Fin 6) : ((fun q => (fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2) q e) '' S).Finite := by
    apply (centered hm ((fun q : Fin 6 → Vec2 => fun i => ‖q i‖^2) p) u hu
      ⟨diff _ _ (by decide) (by decide) ha,diff _ _ (by decide) (by decide) hb,
       diff _ _ (by decide) (by decide) hc,diff _ _ (by decide) (by decide) hd⟩ e.1 e.2).subset
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨q,⟨hq.1.1,hq.1.2.1,?_⟩,rfl⟩
    intro i
    rw [hq.1.2.1,sub_zero]
    exact congrFun (recover hq.1.1 hp.1.1 hq.1.2.1 hp.1.2.1 (hq.2.trans hp.2.symm)) i
  apply (Set.Finite.pi' fin).subset
  rintro _ ⟨q,hq,rfl⟩ e
  exact ⟨q,hq,rfl⟩

private theorem gram (a b c : Vec2) :
    (‖c‖^2 * inner ℝ a b - inner ℝ a c * inner ℝ b c)^2 =
    (‖c‖^2 * ‖a‖^2 - (inner ℝ a c)^2) * (‖c‖^2 * ‖b‖^2 - (inner ℝ b c)^2) := by
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.norm_eq_abs]
  ring

private theorem injCube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : 1 / a^3 = 1 / b^3) : a = b := by
  simpa only [one_div, inv_inj, pow_left_inj₀ ha hb (by decide : (3:ℕ) ≠ 0)] using e

private theorem equi {x y z : Vec2} (s : x + y + z = 0)
    (e : ‖x‖ = ‖y‖) (f : ‖x‖ = ‖z‖) :
    2 * inner ℝ x y = -‖x‖^2 := by
  have h : x + y = -z := eq_neg_of_add_eq_zero_left s
  have p := congrArg (fun w : Vec2 => ‖w‖^2) h
  simp only [norm_add_sq_real,norm_neg,← e,← f] at p
  linarith

private theorem torque {x y z a : Vec2} {μ w : ℝ} (s : x + y + z = 0)
    (e : ‖x‖ = ‖y‖) (f : ‖x‖ = ‖z‖)
    (force : ∑ j : Fin 6, (mass μ j / ‖(![a,-a,x,y,z,0] j : Vec2) - x‖^3) •
      (![a,-a,x,y,z,0] j - x) = w • x) :
    inner ℝ a x = 0 ∨ inner ℝ a y = inner ℝ a z := by
  have h := equi s e f
  have k := equi (show x + z + y = 0 by rw [add_right_comm,s]) f e
  have d : ‖y - x‖ = ‖z - x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_comm x y,real_inner_comm x z,← e,← f]
    linarith
  have t : inner ℝ x (y-z) = 0 := by rw [inner_sub_right]; linarith
  have g := congrArg (fun v => inner ℝ v (y-z)) force
  simp [Fin.sum_univ_succ,mass,d,inner_add_left,real_inner_smul_left,inner_sub_left,
    inner_neg_left,t] at g
  have yz : inner ℝ y (y-z) + inner ℝ z (y-z) = 0 := by
    rw [← inner_add_left,show y+z = -x by
      apply eq_neg_of_add_eq_zero_left; rw [add_comm,← add_assoc,s],inner_neg_left,t,neg_zero]
  have p : (1 / ‖a-x‖^3 - 1 / ‖-a-x‖^3) * inner ℝ a (y-z) = 0 := by
    rw [eq_neg_of_add_eq_zero_left yz] at g
    simp only [one_div]
    linarith
  rcases mul_eq_zero.mp p with u|u
  · left
    have r := congrArg (fun v : ℝ => v^2)
      (injCube (norm_nonneg _) (norm_nonneg _) (sub_eq_zero.mp u))
    simp only [norm_sub_sq_real,norm_neg,inner_neg_left] at r
    linarith
  · exact Or.inr (sub_eq_zero.mp (by rwa [inner_sub_right] at u))

private theorem impossible {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hz : q 5 = 0) (a b x y z : Fin 6)
    (ma : mass μ a = 1) (mb : mass μ b = 1)
    (mx : mass μ x = 1) (my : mass μ y = 1) (mz : mass μ z = 1)
    (na : q a ≠ 0) (nx : q x ≠ 0)
    (ab : q a + q b = 0) (s : q x + q y + q z = 0)
    (e : ‖q x‖ = ‖q y‖) (f : ‖q x‖ = ‖q z‖)
    (rows : ∀ F : Fin 6 → Vec2, ∑ i, F i =
      F a + F b + (F x + (F y + F z)) + F 5) : False := by
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i j k : Fin 6) (mi : mass μ i = 1) (mj : mass μ j = 1) (mk : mass μ k = 1)
      (perm : ∀ F : Fin 6 → Vec2, F x + (F y + F z) = F i + (F j + F k))
      (s' : q i + q j + q k = 0) (e' : ‖q i‖ = ‖q j‖) (f' : ‖q i‖ = ‖q k‖) :
      inner ℝ (q a) (q i) = 0 ∨ inner ℝ (q a) (q j) = inner ℝ (q a) (q k) := by
    have r : ∑ l : Fin 6, (mass μ l / ‖q l - q i‖^3) • (q l - q i) = -(ω^2) • q i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),hf]
      simp
    rw [rows,perm (fun l => (mass μ l / ‖q l - q i‖^3) • (q l - q i)),ma,mb,mi,mj,mk,hz,eq_neg_of_add_eq_zero_right ab] at r
    apply torque (μ := μ) (w := -(ω^2)) s' e' f'
    simpa [Fin.sum_univ_succ, show mass μ 5 = μ by rfl, add_assoc,
      show mass μ 0 = 1 by rfl, show mass μ 1 = 1 by rfl, show mass μ 2 = 1 by rfl,
      show mass μ 3 = 1 by rfl, show mass μ 4 = 1 by rfl] using r
  have p := force x y z mx my mz (fun _ => rfl) s e f
  have t := force y z x my mz mx (fun F => by ac_rfl)
    (by rw [← s]; ac_rfl) (e.symm.trans f) e.symm
  have u := force z x y mz mx my (fun F => by ac_rfl)
    (by rw [← s]; ac_rfl) f.symm (f.symm.trans e)
  have h := congrArg (fun w => inner ℝ (q a) w) s
  simp only [inner_add_right,inner_zero_right] at h
  have r : inner ℝ (q a) (q x) = 0 ∧ inner ℝ (q a) (q y) = 0 := by
    rcases p with p|p <;> rcases t with t|t <;> rcases u with u|u <;>
      constructor <;> linarith only [p,t,u,h]
  have g := gram (q x) (q y) (q a)
  rw [real_inner_comm (q a) (q x),real_inner_comm (q a) (q y),r.1,r.2,← e,
    show inner ℝ (q x) (q y) = -(‖q x‖^2)/2 by linarith [equi s e f]] at g
  have pos : 0 < ‖q a‖^4 * ‖q x‖^4 :=
    mul_pos (pow_pos (norm_pos_iff.mpr na) _) (pow_pos (norm_pos_iff.mpr nx) _)
  linarith only [g,pos]

private theorem partitionBad {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hz : q 5 = 0) (S T : Finset (Fin 6)) (dis : Disjoint S T)
    (un : S ∪ T = Finset.univ.erase 5)
    (ss : (∑ i ∈ S, q i) = 0) (st : (∑ i ∈ T, q i) = 0)
    (small : S.card = 2) (large : T.card = 3)
    (eq : ∀ i ∈ T, ∀ j ∈ T, ‖q i‖ = ‖q j‖) : False := by
  have ne (i) (hi : i ∈ S ∪ T) : i ≠ 5 := (Finset.mem_erase.mp (un ▸ hi)).1
  have m (i) (hi : i ∈ S ∪ T) : mass μ i = 1 := by
    have := ne i hi
    exact if_pos (by omega)
  have nz (i) (hi : i ∈ S ∪ T) : q i ≠ 0 :=
    fun h => ne i hi (hq.1 (h.trans hz.symm))
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp small
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp large
  simp [ab] at ss
  simp [xy,xz,yz,← add_assoc] at st
  refine impossible hq hz a b x y z (m _ (by simp)) (m _ (by simp)) (m _ (by simp))
    (m _ (by simp)) (m _ (by simp)) (nz _ (by simp)) (nz _ (by simp)) ss st
    (eq _ (by simp) _ (by simp)) (eq _ (by simp) _ (by simp)) ?_
  intro F
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (5 : Fin 6)),← un,Finset.sum_union dis]
  simp [ab,xy,xz,yz]

-- No centered configuration with exactly two occupied positive radii.
theorem thirdRadius {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hz : q 5 = 0) (i j : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5) (h : ‖q i‖ ≠ ‖q j‖) :
    ∃ k : Fin 6, k ≠ 5 ∧ ‖q k‖ ≠ ‖q i‖ ∧ ‖q k‖ ≠ ‖q j‖ := by
  classical
  by_contra! bad
  let U := Finset.univ.erase (5 : Fin 6)
  let S := U.filter (fun k => ‖q k‖ = ‖q i‖)
  let T := U.filter (fun k => ¬ ‖q k‖ = ‖q i‖)
  have un : S ∪ T = U := Finset.filter_union_filter_not_eq _ _
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
  have es (k) (hk : k ∈ S) : ‖q k‖ = ‖q i‖ := (Finset.mem_filter.mp hk).2
  have et (k) (hk : k ∈ T) : ‖q k‖ = ‖q j‖ :=
    bad k (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2
  have m (k) (hk : k ∈ U) : mass μ k = 1 := by
    have := (Finset.mem_erase.mp hk).1
    exact if_pos (by omega)
  have cm : (∑ k ∈ S, q k) + (∑ k ∈ T, q k) = 0 := by
    rw [← Finset.sum_union dis,un]
    have p := hq.2.1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (5 : Fin 6)),hz,smul_zero,add_zero] at p
    refine Eq.trans (Finset.sum_congr rfl ?_) p
    intro k hk
    rw [m k hk,one_smul]
  let F := fun k => (mass μ k / ‖q k‖^3) • q k
  have shell (A : Finset (Fin 6)) (l : Fin 6) (sub : A ⊆ U)
      (e : ∀ k ∈ A, ‖q k‖ = ‖q l‖) :
      ∑ k ∈ A, F k = (1 / ‖q l‖^3) • ∑ k ∈ A, q k := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [F,m k (sub hk),e k hk]
  obtain ⟨w,_,hf⟩ := hq.2.2.2
  have fc : ∑ k ∈ U, F k = 0 := by simpa [U,F,hz] using hf 5
  rw [← un,Finset.sum_union dis,shell S i (fun _ a => (Finset.mem_filter.mp a).1) es,
    shell T j (fun _ a => (Finset.mem_filter.mp a).1) et,
    eq_neg_of_add_eq_zero_right cm,smul_neg,← sub_eq_add_neg,← sub_smul] at fc
  have ss := (smul_eq_zero.mp fc).resolve_left
    (sub_ne_zero.mpr (fun z => h (injCube (norm_nonneg _) (norm_nonneg _) z)))
  have st : ∑ k ∈ T, q k = 0 := by simpa [ss] using cm
  have count (A : Finset (Fin 6)) (sub : A ⊆ U) (hne : A.Nonempty)
      (sum : ∑ k ∈ A, q k = 0) : 2 ≤ A.card := by
    have := Finset.card_pos.mpr hne
    by_contra lt
    obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    rw [Finset.sum_singleton] at sum
    exact (Finset.mem_erase.mp (sub (Finset.mem_singleton_self _))).1 (hq.1 (sum.trans hz.symm))
  have p := count S (fun _ a => (Finset.mem_filter.mp a).1) ⟨i,by simp [S,U,hi]⟩ ss
  have r := count T (fun _ a => (Finset.mem_filter.mp a).1) ⟨j,by simp [T,U,hj,h.symm]⟩ st
  have card : S.card + T.card = 5 := by rw [← Finset.card_union_of_disjoint dis,un]; decide
  by_cases a : S.card = 2
  · exact partitionBad hq hz S T dis un ss st a (by omega)
      (fun k hk l hl => (et k hk).trans (et l hl).symm)
  exact partitionBad hq hz T S dis.symm ((Finset.union_comm _ _).trans un) st ss
    (by omega) (by omega) (fun k hk l hl => (es k hk).trans (es l hl).symm)

private theorem reorder (i j k : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5) (hk : k ≠ 5)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧ u 2 = i ∧ u 3 = j ∧ u 4 = k := by
  let a := Equiv.swap (2 : Fin 6) i
  have a2 : a 2 = i := Equiv.swap_apply_left _ _
  have a5 : a 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  let b := a.trans (Equiv.swap (a 3) j)
  have b2 : b 2 = i := by
    exact (Equiv.swap_apply_of_ne_of_ne (a.injective.ne (by decide : (2:Fin 6) ≠ 3))
      (by rw [a2]; exact ij : a 2 ≠ j)).trans a2
  have b3 : b 3 = j := Equiv.swap_apply_left _ _
  have b5 : b 5 = 5 := by
    exact (Equiv.swap_apply_of_ne_of_ne (a.injective.ne (by decide : (5:Fin 6) ≠ 3))
      (by rw [a5]; exact hj.symm : a 5 ≠ j)).trans a5
  refine ⟨b.trans (Equiv.swap (b 4) k), ?_, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · exact (Equiv.swap_apply_of_ne_of_ne (b.injective.ne (by decide : (5:Fin 6) ≠ 4))
      (by rw [b5]; exact hk.symm : b 5 ≠ k)).trans b5
  · exact (Equiv.swap_apply_of_ne_of_ne (b.injective.ne (by decide : (2:Fin 6) ≠ 4))
      (by rw [b2]; exact ik : b 2 ≠ k)).trans b2
  · exact (Equiv.swap_apply_of_ne_of_ne (b.injective.ne (by decide : (3:Fin 6) ≠ 4))
      (by rw [b3]; exact jk : b 3 ≠ k)).trans b3

theorem classify {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q) (hz : q 5 = 0)
    (bad : ¬ ∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧
      ‖q (u 0)‖ ≠ ‖q (u 1)‖ ∧ ‖q (u 2)‖ ≠ ‖q (u 3)‖ ∧
      ‖q (u 2)‖ ≠ ‖q (u 4)‖ ∧ ‖q (u 3)‖ ≠ ‖q (u 4)‖) :
    (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) ∨
    (∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧ ‖q (u 2)‖ ≠ ‖q (u 3)‖ ∧
      ‖q (u 2)‖ ≠ ‖q (u 4)‖ ∧ ‖q (u 3)‖ ≠ ‖q (u 4)‖ ∧
      ‖q (u 0)‖ = ‖q (u 1)‖ ∧
      (‖q (u 0)‖ = ‖q (u 2)‖ ∨ ‖q (u 0)‖ = ‖q (u 3)‖ ∨ ‖q (u 0)‖ = ‖q (u 4)‖)) := by
  by_cases same : ∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖
  · exact Or.inl same
  right
  push Not at same
  obtain ⟨i,j,hi,hj,d⟩ := same
  obtain ⟨k,hk,p,r⟩ := thirdRadius hq hz i j hi hj d
  obtain ⟨u,h,a,b,c⟩ := reorder i j k hi hj hk (by rintro rfl; exact d rfl)
    (by rintro rfl; exact p rfl) (by rintro rfl; exact r rfl)
  have x : ‖q (u 2)‖ ≠ ‖q (u 3)‖ := by rwa [a,b]
  have y : ‖q (u 2)‖ ≠ ‖q (u 4)‖ := by rw [a,c]; exact p.symm
  have z : ‖q (u 3)‖ ≠ ‖q (u 4)‖ := by rw [b,c]; exact r.symm
  have eq : ‖q (u 0)‖ = ‖q (u 1)‖ := by
    by_contra ne
    exact bad ⟨u,h,ne,x,y,z⟩
  refine ⟨u,h,x,y,z,eq,?_⟩
  by_contra! no
  let t := Equiv.swap (0 : Fin 6) 2
  apply bad
  refine ⟨t.trans u,?_,?_,?_,?_,?_⟩
  · exact (congrArg u (show t 5 = 5 by decide)).trans h
  · change ‖q (u (t 0))‖ ≠ ‖q (u (t 1))‖
    rw [show t 0 = 2 by decide,show t 1 = 1 by decide,← eq]
    exact no.1.symm
  · change ‖q (u (t 2))‖ ≠ ‖q (u (t 3))‖
    rw [show t 2 = 0 by decide,show t 3 = 3 by decide]
    exact no.2.1
  · change ‖q (u (t 2))‖ ≠ ‖q (u (t 4))‖
    rw [show t 2 = 0 by decide,show t 4 = 4 by decide]
    exact no.2.2
  · change ‖q (u (t 3))‖ ≠ ‖q (u (t 4))‖
    rw [show t 3 = 3 by decide,show t 4 = 4 by decide]
    exact z


-- Secant slope of u ↦ u^(-3/2), evaluated at 1 and x².
private theorem slope (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a < b) :
    1/b^3 + 1/(b*(1+b)) < 1/a^3 + 1/(a*(1+a)) := by
  apply add_lt_add
  · exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h ha.le (by decide))
  · exact one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul h (by linarith) (by positivity) (by positivity))

private theorem strict (a b c d t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (ht : t ≠ 0) (hn : t*a^2 ≠ c^2)
    (p : d^2-c^2 = t*(b^2-a^2)) (ne : b ≠ a) :
    0 < (t*(t*a^2-c^2)) * (c^5*(1/d^3-1/c^3)-t*a^5*(1/b^3-1/a^3)) := by
  let H := fun x : ℝ => 1/x^3 + 1/(x*(1+x))
  have id (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x^5*(1/y^3-1/x^3) = -(y^2-x^2)*H (y/x) := by
    dsimp [H]
    field_simp
    ring
  have n : b^2-a^2 ≠ 0 := sub_ne_zero.mpr (fun z =>
    ne ((pow_left_inj₀ hb.le ha.le two_ne_zero).mp z))
  have e : (d/c)^2 - (b/a)^2 = (t*a^2-c^2)*(b^2-a^2)/(a^2*c^2) := by
    field_simp
    linear_combination a^2*p
  have k := mul_ne_zero (sub_ne_zero.mpr hn) n
  rw [id c d hc hd,mul_assoc t (a^5),id a b ha hb,p,
    show t*(t*a^2-c^2)*(-(t*(b^2-a^2))*H (d/c)-t*(-(b^2-a^2)*H (b/a))) =
      t^2*((t*a^2-c^2)*(b^2-a^2))*(H (b/a)-H (d/c)) by ring]
  rcases k.lt_or_gt with l|l
  · have v : d/c < b/a := by
      have z := div_neg_of_neg_of_pos l (show 0 < a^2*c^2 by positivity)
      have := sub_neg.mp (e.trans_lt z)
      exact lt_of_not_ge (fun j => this.not_ge (pow_le_pow_left₀ (by positivity) j 2))
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) l)
      (sub_neg.mpr (slope _ _ (by positivity) (by positivity) v))
  · have v : b/a < d/c := by
      have := sub_pos.mp (e.symm ▸ (div_pos l (show 0 < a^2*c^2 by positivity)) :
        0 < (d/c)^2 - (b/a)^2)
      exact lt_of_not_ge (fun j => this.not_ge (pow_le_pow_left₀ (by positivity) j 2))
    exact mul_pos (mul_pos (sq_pos_of_ne_zero ht) l)
      (sub_pos.mpr (slope _ _ (by positivity) (by positivity) v))

private theorem sameSide (a b c d e f t X Y Z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ht : t ≠ 0) (hn : t*c^2 ≠ f^2) (p : d^2-f^2 = t*(a^2-c^2)) (q : e^2-f^2 = t*(b^2-c^2))
    (s : X+Y+Z = 0) (u : 1/a^3*X + 1/b^3*Y + 1/c^3*Z = 0)
    (v : 1/d^3*X + 1/e^3*Y + 1/f^3*Z = 0) (side : 0 < X*Y) : a = c ∧ b = c := by
  let G := fun x y : ℝ => (t*(t*c^2-f^2))*(f^5*(1/y^3-1/f^3)-t*c^5*(1/x^3-1/c^3))
  have g : X*G a d + Y*G b e = 0 := by
    dsimp [G]
    linear_combination (t*(t*c^2-f^2))*(f^5*v-t*c^5*u-(f^5*(1/f^3)-t*c^5*(1/c^3))*s)
  have m : a ≠ c → 0 < G a d := strict _ _ _ _ _ hc ha hf hd ht hn p
  have n : b ≠ c → 0 < G b e := strict _ _ _ _ _ hc hb hf he ht hn q
  have ma : 0 ≤ G a d := by
    by_cases h : a = c
    · have eq := (pow_left_inj₀ hd.le hf.le two_ne_zero).mp (show d^2=f^2 by rw [h] at p; linarith)
      simp [G,h,eq]
    exact (m h).le
  have nb : 0 ≤ G b e := by
    by_cases h : b = c
    · have eq := (pow_left_inj₀ he.le hf.le two_ne_zero).mp (show e^2=f^2 by rw [h] at q; linarith)
      simp [G,h,eq]
    exact (n h).le
  constructor
  · by_contra h
    linarith only [congrArg (fun w : ℝ => w*Y) g,mul_pos side (m h),mul_nonneg (sq_nonneg Y) nb]
  · by_contra h
    linarith only [congrArg (fun w : ℝ => w*X) g,mul_pos side (n h),mul_nonneg (sq_nonneg X) ma]

private theorem scalar (a b c d e f t X Y Z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ht : t ≠ 0) (hn : t*c^2 ≠ f^2) (p : d^2-f^2 = t*(a^2-c^2)) (q : e^2-f^2 = t*(b^2-c^2))
    (s : X+Y+Z = 0) (u : 1/a^3*X + 1/b^3*Y + 1/c^3*Z = 0)
    (v : 1/d^3*X + 1/e^3*Y + 1/f^3*Z = 0) :
    X = 0 ∨ Y = 0 ∨ a = b := by
  by_cases hx : X = 0
  · exact Or.inl hx
  by_cases hy : Y = 0
  · exact Or.inr (Or.inl hy)
  right; right
  by_cases hz : Z = 0
  · rw [hz,add_zero] at s
    rw [hz,mul_zero,add_zero,eq_neg_of_add_eq_zero_right s,mul_neg,← sub_eq_add_neg,← sub_mul] at u
    have h := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right hx)
    simpa only [one_div,inv_inj,pow_left_inj₀ ha.le hb.le (by decide : (3:ℕ) ≠ 0)] using h
  by_cases xy : 0 < X*Y
  · have h := sameSide a b c d e f t X Y Z ha hb hc hd he hf ht hn p q s u v xy
    exact h.1.trans h.2.symm
  by_cases xz : 0 < X*Z
  · exact (sameSide a c b d f e t X Z Y ha hc hb hd hf he ht (by intro h; apply hn; linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) xz).1
  have yz : 0 < Y*Z := by
    have h := mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt xy) (mul_ne_zero hx hy))
      (lt_of_le_of_ne (le_of_not_gt xz) (mul_ne_zero hx hz))
    apply pos_of_mul_pos_right _ (sq_nonneg X)
    nlinarith only [h]
  exact (sameSide b c a e f d t Y Z X hb hc ha he hf hd ht (by intro h; apply hn; linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) yz).1.symm

-- The squared distances from the two singleton bodies are affinely
-- related. The zero-intercept case would make the radii coincide.
private theorem axis (a b : Vec2) (r : ℝ) (hr : 0 < r)
    (pa : 0 < ‖a‖) (pb : 0 < ‖b‖) (ar : ‖a‖ ≠ r) (br : ‖b‖ ≠ r)
    (eq : (1/‖a‖^3 - 1/r^3) • a + (1/‖b‖^3 - 1/r^3) • b = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ b = t • a ∧ t*‖a‖^2 ≠ r^2 ∨ b = a := by
  let A := 1/‖a‖^3 - 1/r^3
  let B := 1/‖b‖^3 - 1/r^3
  have bn : B ≠ 0 := by
    intro e
    apply br
    simpa only [one_div,inv_inj,pow_left_inj₀ pb.le hr.le (by decide : (3:ℕ) ≠ 0)]
      using sub_eq_zero.mp e
  let t := -(A/B)
  have h : b = t • a := by
    apply (smul_right_injective _ bn)
    dsimp [t]
    rw [smul_smul,mul_neg,mul_div_cancel₀ _ bn,neg_smul]
    exact eq_neg_of_add_eq_zero_right eq
  have n : t ≠ 0 := by intro z; rw [h,z,zero_smul,norm_zero] at pb; exact lt_irrefl _ pb
  refine ⟨t,?_⟩
  by_cases one : t = 1
  · right; simpa [one] using h
  left
  refine ⟨n,one,h,?_⟩
  intro z
  have pos : 0 < t := pos_of_mul_pos_left (z.symm ▸ sq_pos_of_pos hr : 0 < t*‖a‖^2) (sq_nonneg _)
  have v := congrArg norm h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos] at v
  have M : (1/‖a‖^3 - 1/r^3) + t*(1/‖b‖^3 - 1/r^3) = 0 := by
    change A + (-(A/B))*B = 0
    rw [neg_mul,div_mul_cancel₀ _ bn,add_neg_cancel]
  have te : t = r^2/‖a‖^2 := (eq_div_iff (by positivity)).mpr z
  rw [v,te] at M
  field_simp at M
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ar))
    (show 0 < ‖a‖^2 + ‖a‖*r + r^2 by positivity)
  linarith only [M,hp]

private theorem plane (a x y : Vec2) :
    ‖a‖^2 * inner ℝ x y = inner ℝ a x * inner ℝ a y +
      inner ℝ (!₂[-a 1,a 0] : Vec2) x * inner ℝ (!₂[-a 1,a 0] : Vec2) y := by
  simp [EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two,Real.norm_eq_abs]
  ring

private theorem three (a b x y z v : Vec2) (t : ℝ)
    (ht : t ≠ 0) (one : t ≠ 1) (eq : b = t • a)
    (nr : t*‖a‖^2 ≠ ‖x‖^2) (xy : ‖x‖ = ‖y‖) (xz : ‖x‖ = ‖z‖)
    (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z) (bx : b ≠ x) (byy : b ≠ y) (bz : b ≠ z)
    (s : inner ℝ v x + inner ℝ v y + inner ℝ v z = 0)
    (u : 1/‖x-a‖^3*inner ℝ v x + 1/‖y-a‖^3*inner ℝ v y + 1/‖z-a‖^3*inner ℝ v z = 0)
    (w : 1/‖x-b‖^3*inner ℝ v x + 1/‖y-b‖^3*inner ℝ v y + 1/‖z-b‖^3*inner ℝ v z = 0) :
    inner ℝ v x = 0 ∨ inner ℝ v y = 0 ∨ inner ℝ a x = inner ℝ a y := by
  have aff (l : Vec2) (h : ‖x‖ = ‖l‖) :
      ‖l-b‖^2-t*‖l-a‖^2 = (1-t)*(‖x‖^2-t*‖a‖^2) := by
    rw [eq,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs,h]
    ring
  have diff : t*‖z-a‖^2 ≠ ‖z-b‖^2 := by
    intro e
    exact mul_ne_zero (sub_ne_zero.mpr one.symm) (sub_ne_zero.mpr nr.symm)
      ((aff z xz).symm.trans (sub_eq_zero.mpr e.symm))
  have pos (i j : Vec2) (h : j ≠ i) : 0 < ‖i-j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have p := scalar _ _ _ _ _ _ t _ _ _ (pos _ _ ax) (pos _ _ ay) (pos _ _ az)
    (pos _ _ bx) (pos _ _ byy) (pos _ _ bz) ht diff
    (by linarith only [aff x rfl,aff z xz]) (by linarith only [aff y xy,aff z xz]) s u w
  refine p.imp_right (Or.imp_right ?_)
  intro d
  have r := congrArg (fun l : ℝ => l^2) d
  simp only [norm_sub_sq_real,xy,real_inner_comm a x,real_inner_comm a y] at r
  linarith

-- Both singletons are on the axis. The other bodies off that axis all
-- have the same axial coordinate.
theorem projected {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q) (hz : q 5 = 0)
    (u : Equiv.Perm (Fin 6)) (hu : u 5 = 5)
    (ar : ‖q (u 0)‖ ≠ ‖q (u 2)‖) (br : ‖q (u 1)‖ ≠ ‖q (u 2)‖)
    (xy : ‖q (u 2)‖ = ‖q (u 3)‖) (xz : ‖q (u 2)‖ = ‖q (u 4)‖) :
    let a := q (u 0)
    let v : Vec2 := !₂[-a 1,a 0]
    ∀ i j, inner ℝ v (q i) = 0 ∨ inner ℝ v (q j) = 0 ∨
      inner ℝ a (q i) = inner ℝ a (q j) := by
  intro a v
  let b := q (u 1)
  let x := q (u 2)
  let y := q (u 3)
  let z := q (u 4)
  have m (i : Fin 6) (hi : i ≠ 5) : mass μ (u i) = 1 := by
    have ne : u i ≠ 5 := fun h => hi (u.injective (h.trans hu.symm))
    exact if_pos (by omega)
  have nz (i : Fin 6) (hi : i ≠ 5) : 0 < ‖q (u i)‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hi (u.injective (hq.1 (h.trans (by rw [hu,hz]))))
  have rows (F : Fin 6 → Vec2) : ∑ i, F i =
      F (u 0) + F (u 1) + (F (u 2) + F (u 3) + F (u 4)) + F (u 5) := by
    rw [← Equiv.sum_comp u F]
    simp [Fin.sum_univ_succ,add_assoc]
  have sum : a+b+(x+y+z) = 0 := by
    have h := hq.2.1
    rw [rows] at h
    simpa only [m 0 (by decide),m 1 (by decide),m 2 (by decide),m 3 (by decide),
      m 4 (by decide),hu,hz,smul_zero,add_zero,one_smul] using h
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i) :
      (1/‖a-q i‖^3) • (a-q i) + (1/‖b-q i‖^3) • (b-q i) +
      ((1/‖x-q i‖^3) • (x-q i) + (1/‖y-q i‖^3) • (y-q i) +
        (1/‖z-q i‖^3) • (z-q i)) + (μ/‖0-q i‖^3) • (0-q i) = -(ω^2) • q i := by
    have h : ∑ l : Fin 6, (mass μ l / ‖q l - q i‖^3) • (q l - q i) = -(ω^2) • q i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),hf]
      simp
    rw [rows] at h
    simpa only [m 0 (by decide),m 1 (by decide),m 2 (by decide),m 3 (by decide),
      m 4 (by decide),hu,hz,show mass μ 5 = μ by rfl] using h
  have eq : (1/‖a‖^3-1/‖x‖^3) • a + (1/‖b‖^3-1/‖x‖^3) • b = 0 := by
    have g := force 5
    change ‖x‖ = ‖y‖ at xy
    change ‖x‖ = ‖z‖ at xz
    simp only [hz,sub_zero,smul_zero,add_zero,← xy,← xz,← smul_add,
      eq_neg_of_add_eq_zero_right sum,smul_neg] at g
    rw [sub_smul,sub_smul]
    rw [smul_add] at g
    rw [← g]
    abel
  obtain ⟨t,ht⟩ := axis a b ‖x‖ (nz 2 (by decide)) (nz 0 (by decide)) (nz 1 (by decide)) ar br eq
  have neq (i j : Fin 6) (h : i ≠ j) : q (u i) ≠ q (u j) := hq.1.ne (u.injective.ne h)
  obtain ⟨tn,to',bt,nr⟩ := ht.resolve_right (neq 1 0 (by decide))
  have va : inner ℝ v a = 0 := by
    simp [v,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  have vb : inner ℝ v b = 0 := by rw [bt,real_inner_smul_right,va,mul_zero]
  have s := congrArg (fun l => inner ℝ v l) sum
  simp only [inner_add_right,va,vb,zero_add,inner_zero_right] at s
  have tang (i) (hi : inner ℝ v (q i) = 0) :
      1/‖x-q i‖^3*inner ℝ v x + 1/‖y-q i‖^3*inner ℝ v y + 1/‖z-q i‖^3*inner ℝ v z = 0 := by
    have h := congrArg (fun l => inner ℝ v l) (force i)
    simpa only [inner_add_right,real_inner_smul_right,inner_sub_right,inner_zero_right,
      hi,va,vb,sub_zero,mul_zero,zero_add,add_zero] using h
  have h := tang (u 0) va
  have k := tang (u 1) vb
  have p := three a b x y z v t tn to' bt nr xy xz (neq 0 2 (by decide)) (neq 0 3 (by decide))
    (neq 0 4 (by decide)) (neq 1 2 (by decide)) (neq 1 3 (by decide)) (neq 1 4 (by decide)) s h k
  have r := three a b x z y v t tn to' bt nr xz xy (neq 0 2 (by decide)) (neq 0 4 (by decide))
    (neq 0 3 (by decide)) (neq 1 2 (by decide)) (neq 1 4 (by decide)) (neq 1 3 (by decide))
    (by rwa [add_right_comm]) (by rw [add_right_comm]; exact h) (by rw [add_right_comm]; exact k)
  have l := three a b y z x v t tn to' bt (by change t*‖a‖^2 ≠ ‖q (u 3)‖^2; rw [← xy]; exact nr)
    (xy.symm.trans xz) xy.symm (neq 0 3 (by decide)) (neq 0 4 (by decide)) (neq 0 2 (by decide))
    (neq 1 3 (by decide)) (neq 1 4 (by decide)) (neq 1 2 (by decide))
    (by rw [add_comm,← add_assoc,s]) (by rw [add_comm,← add_assoc]; exact h)
    (by rw [add_comm,← add_assoc]; exact k)
  have all (i) : inner ℝ v (q i) = 0 ∨ q i = x ∨ q i = y ∨ q i = z := by
    obtain ⟨i,rfl⟩ := u.surjective i
    fin_cases i
    · exact Or.inl va
    · exact Or.inl vb
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (by change inner ℝ v (q (u 5)) = 0; rw [hu,hz,inner_zero_right])
  have flip (i j : Vec2) (e : inner ℝ v i = 0 ∨ inner ℝ v j = 0 ∨ inner ℝ a i = inner ℝ a j) :
      inner ℝ v j = 0 ∨ inner ℝ v i = 0 ∨ inner ℝ a j = inner ℝ a i :=
    e.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun g => Or.inr (Or.inr g.symm)))
  have rp := flip _ _ p
  have rr := flip _ _ r
  have rl := flip _ _ l
  intro i j
  rcases all i with hi|hi|hi|hi
  · exact Or.inl hi
  all_goals
    rw [hi]
    rcases all j with hj|hj|hj|hj
    · exact Or.inr (Or.inl hj)
    all_goals rw [hj]
  all_goals first | exact Or.inr (Or.inr rfl) | exact p | exact r | exact l | exact rp | exact rr | exact rl

private theorem determine (P Q V W : Fin 6 → ℝ)
    (ps : ∑ i, P i = 0) (qs : ∑ i, Q i = 0)
    (p : ∀ i j, V i = 0 ∨ V j = 0 ∨ P i = P j)
    (q : ∀ i j, W i = 0 ∨ W j = 0 ∨ Q i = Q j)
    (norms : ∀ i, P i ^ 2 + V i ^ 2 = Q i ^ 2 + W i ^ 2)
    (code : ∀ i, (V i = 0 ↔ W i = 0) ∧ (0 ≤ P i ↔ 0 ≤ Q i) ∧ (0 ≤ V i ↔ 0 ≤ W i)) :
    ∀ i, P i = Q i ∧ V i = W i := by
  have sq (a b : ℝ) (e : a^2 = b^2) (sign : 0 ≤ a ↔ 0 ≤ b) : a = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact h
    rcases le_or_gt 0 a with l|l
    · linarith [sign.mp l]
    · linarith [not_le.mp (mt sign.mpr l.not_ge)]
  have axial (i) (hi : V i = 0) : P i = Q i := by
    apply sq _ _ _ (code i).2.1
    simpa [hi,(code i).1.mp hi] using norms i
  intro i
  have eq : P i = Q i := by
    by_cases h : V i = 0
    · exact axial i h
    have pos (j) : 0 ≤ (P i-Q i)*(P j-Q j) := by
      by_cases k : V j = 0
      · simp [axial j k]
      have a := ((p i j).resolve_left h).resolve_left k
      have b := ((q i j).resolve_left (mt (code i).1.mpr h)).resolve_left (mt (code j).1.mpr k)
      rw [a,b]
      exact mul_self_nonneg _
    have z : ∑ j, (P i-Q i)*(P j-Q j) = 0 := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,ps,qs,sub_zero,mul_zero]
    have w := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp z i (Finset.mem_univ _)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp w)
  exact ⟨eq,sq _ _ (by linarith only [norms i,congrArg (fun r : ℝ => r^2) eq]) (code i).2.2⟩

theorem axisFibre (μ : ℝ) (k : Fin 6) (hk : k ≠ 5) (w : Fin 4 → ℝ) :
    ((fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2) ''
      {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
        (fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) = w ∧
        (let a := q k
         let v : Vec2 := !₂[-a 1,a 0]
         ∀ i j, inner ℝ v (q i) = 0 ∨ inner ℝ v (q j) = 0 ∨
           inner ℝ a (q i) = inner ℝ a (q j))}).Finite := by
  classical
  let P := fun (q : Fin 6 → Vec2) i => inner ℝ (q k) (q i)
  let V := fun (q : Fin 6 → Vec2) i => inner ℝ (!₂[-q k 1,q k 0] : Vec2) (q i)
  let code := fun (q : Fin 6 → Vec2) i =>
    (decide (V q i = 0),decide (0 ≤ P q i),decide (0 ≤ V q i))
  let T := {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
        (fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) = w ∧
        ∀ i j, V q i = 0 ∨ V q j = 0 ∨ P q i = P q j}
  let D := fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2
  have ps (q) (h : q ∈ T) : ∑ i, P q i = 0 := by
    have z : ∑ i, q i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) h.1.2.1
      intro i _
      by_cases a : i = 5
      · simp [a,h.2.1]
      simp [mass,show i.val < 5 by omega]
    simp only [P,← inner_sum,z,inner_zero_right]
  have fd (p q) (hp : p ∈ T) (hq : q ∈ T) (c : code p = code q) : D p = D q := by
    have r (i) : ‖p i‖^2 = ‖q i‖^2 :=
      congrFun (recover hp.1 hq.1 hp.2.1 hq.2.1 (hp.2.2.1.trans hq.2.2.1.symm)) i
    have g (a : Fin 6 → Vec2) (i j) : ‖a k‖^2 * inner ℝ (a i) (a j) =
        P a i * P a j + V a i * V a j := plane _ _ _
    have n (i) : P p i ^2 + V p i ^2 = P q i ^2 + V q i ^2 := by
      rw [sq,sq,sq,sq,← g,← g,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,r k,r i]
    have b := determine _ _ _ _ (ps p hp) (ps q hq) hp.2.2.2 hq.2.2.2 n
      (fun i => by simpa [code] using congrFun c i)
    funext e
    obtain ⟨i,j⟩ := e
    have ne : q k ≠ 0 := fun h => hk (hq.1.1 (h.trans hq.2.1.symm))
    have same : inner ℝ (p i) (p j) = inner ℝ (q i) (q j) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))
      rw [g,← r k,g,(b i).1,(b i).2,(b j).1,(b j).2]
    dsimp [D]
    rw [norm_sub_sq_real,norm_sub_sq_real,r i,r j,same]
  have fc : (code '' T).Finite := Set.toFinite _
  obtain ⟨S,hs,fs,eq⟩ := fc.exists_subset_finite_image_eq (Set.Subset.refl _)
  apply (fs.image D).subset
  rintro _ ⟨q,hq,rfl⟩
  have m : code q ∈ code '' S := by rw [eq]; exact ⟨q,hq,rfl⟩
  obtain ⟨p,hp,e⟩ := m
  exact ⟨p,hp,fd p q (hs hp) hq e⟩

-- Every nonuniform centered profile has a finite distance fibre.
theorem nonuniformFibre (μ : ℝ) (hm : 0 < μ) (w : Fin 4 → ℝ) :
    ((fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2) ''
      {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
        (fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) = w ∧
        ¬ (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖)}).Finite := by
  classical
  have K : {k : Fin 6 | k ≠ 5}.Finite := Set.toFinite _
  apply ((fourFibre μ hm w).union (K.biUnion (fun k hk => axisFibre μ k hk w))).subset
  rintro _ ⟨q,⟨hq,hz,hw,diff⟩,rfl⟩
  by_cases good : ∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧
      ‖q (u 0)‖ ≠ ‖q (u 1)‖ ∧ ‖q (u 2)‖ ≠ ‖q (u 3)‖ ∧
      ‖q (u 2)‖ ≠ ‖q (u 4)‖ ∧ ‖q (u 3)‖ ≠ ‖q (u 4)‖
  · left
    obtain ⟨u,h,a,b,c,d⟩ := good
    refine ⟨q,⟨⟨hq,hz,u,h,?_⟩,hw⟩,rfl⟩
    simpa only [ne_eq,pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] using
      (show _ ∧ _ ∧ _ ∧ _ from And.intro a (And.intro b (And.intro c d)))
  right
  obtain ⟨u,hu,x,y,z,e,r⟩ := (classify hq hz good).resolve_left diff
  suffices ∃ t : Equiv.Perm (Fin 6), t 5 = 5 ∧
      ‖q (t 0)‖ ≠ ‖q (t 2)‖ ∧ ‖q (t 1)‖ ≠ ‖q (t 2)‖ ∧
      ‖q (t 2)‖ = ‖q (t 3)‖ ∧ ‖q (t 2)‖ = ‖q (t 4)‖ by
    obtain ⟨t,h,a,b,c,d⟩ := this
    have ne : t 0 ≠ 5 := fun H => (by decide : (0 : Fin 6) ≠ 5) (t.injective (H.trans h.symm))
    exact Set.mem_biUnion (show t 0 ∈ {k : Fin 6 | k ≠ 5} from ne)
      ⟨q,⟨hq,hz,hw,projected hq hz t h a b c d⟩,rfl⟩
  rcases r with r|r|r
  · let t : Equiv.Perm (Fin 6) := (Equiv.swap 0 3).trans (Equiv.swap 1 4)
    refine ⟨t.trans u,?_⟩
    simp only [Equiv.trans_apply,show t 0 = 3 by decide,show t 1 = 4 by decide,show t 2 = 2 by decide,show t 3 = 0 by decide,show t 4 = 1 by decide,show t 5 = 5 by decide]
    exact ⟨hu,x.symm,y.symm,r.symm,r.symm.trans e⟩
  · let t : Equiv.Perm (Fin 6) := (Equiv.swap 0 2).trans (Equiv.swap 1 4)
    refine ⟨t.trans u,?_⟩
    simp only [Equiv.trans_apply,show t 0 = 2 by decide,show t 1 = 4 by decide,show t 2 = 0 by decide,show t 3 = 3 by decide,show t 4 = 1 by decide,show t 5 = 5 by decide]
    exact ⟨hu,x.trans_eq r.symm,z.symm.trans_eq r.symm,r,e⟩
  · let t : Equiv.Perm (Fin 6) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    refine ⟨t.trans u,?_⟩
    simp only [Equiv.trans_apply,show t 0 = 2 by decide,show t 1 = 3 by decide,show t 2 = 0 by decide,show t 3 = 1 by decide,show t 4 = 4 by decide,show t 5 = 5 by decide]
    exact ⟨hu,y.trans_eq r.symm,z.trans_eq r.symm,e,r⟩

theorem finiteNonuniform (μ : ℝ) (hm : 0 < μ) (V : Set (Fin 4 → ℝ)) (hv : V.Finite) :
    ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
      ∀ q, IsCentralConfig μ q → q 5 = 0 →
      ¬ (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) →
      (fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) ∈ V →
      ∃ p ∈ S, ∃ A : Vec2 ≃ₗᵢ[ℝ] Vec2, ∀ i, A (p i) = q i := by
  let T := {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
    ¬ (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) ∧
    (fun i : Fin 4 => ‖q (i.castLE (by decide))‖^2) ∈ V}
  let D := fun q : Fin 6 → Vec2 => fun e : Fin 6 × Fin 6 => ‖q e.1 - q e.2‖^2
  have f : (D '' T).Finite := by
    apply (hv.biUnion (fun w _ => nonuniformFibre μ hm w)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact Set.mem_biUnion hq.2.2.2 ⟨q,⟨hq.1,hq.2.1,rfl,hq.2.2.1⟩,rfl⟩
  obtain ⟨S,hs,fs,eq⟩ := f.exists_subset_finite_image_eq (Set.Subset.refl _)
  refine ⟨S,fs,?_⟩
  intro q hq z n h
  have mem : D q ∈ D '' S := by rw [eq]; exact ⟨q,⟨hq,z,n,h⟩,rfl⟩
  obtain ⟨p,hp,e⟩ := mem
  obtain ⟨A,a⟩ := align p q (hs hp).2.1 z (fun i j => congrFun e (i,j)) Finset.univ
  exact ⟨p,hp,A,fun i => a i (Finset.mem_univ _)⟩

open Real

-- The tangential force kernel decreases strictly between collisions.
private theorem falling (K : ℝ → ℝ) (hk : ∀ t, K t = sin t / (√(2 - 2*cos t))^3)
    {x y : ℝ} (px : 0 < x) (py : y < 2*π) (lt : x < y) : K y < K x := by
  have half (t : ℝ) (p : 0 < t) (u : t < 2*π) :
      K t = cos (t/2) / (4 * sin (t/2)^2) := by
    have s := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith)
    have e : 2 - 2*cos t = (2 * sin (t/2))^2 := by
      have c := cos_two_mul (t/2)
      rw [show 2*(t/2) = t by ring] at c
      nlinarith [sin_sq_add_cos_sq (t/2)]
    have b := sin_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at b
    rw [hk,e,Real.sqrt_sq (by positivity),b]
    field_simp
    ring
  have sx := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi (show 0 < y/2 by linarith) (by linarith)
  have c := strictAntiOn_cos (show x/2 ∈ Set.Icc 0 π by constructor <;> linarith)
    (show y/2 ∈ Set.Icc 0 π by constructor <;> linarith) (by linarith)
  have pos : 0 < 1 + cos (x/2)*cos (y/2) := by
    nlinarith [sin_sq_add_cos_sq (x/2),sin_sq_add_cos_sq (y/2),
      sq_nonneg (cos (x/2)+cos (y/2)),sq_pos_of_pos sx,sq_pos_of_pos sy]
  rw [half x px (by linarith),half y (by linarith) py,
      div_lt_div_iff₀ (by positivity) (by positivity),sin_sq,sin_sq]
  linarith only [mul_pos (sub_pos.mpr c) pos]

private theorem compareGap (K : ℝ → ℝ) (hk : ∀ t, K t = sin t / (√(2 - 2*cos t))^3)
    {x y : ℝ} (px : -2*π < x) (py : y < 2*π) (lt : x < y)
    (s : 0 < x ∨ y < 0) : K y < K x := by
  rcases s with h|h
  · exact falling K hk h py lt
  have r := falling K hk (show 0 < -y by linarith) (show -x < 2*π by linarith) (by linarith)
  simpa only [hk,sin_neg,cos_neg,neg_div,neg_lt_neg_iff] using r

-- Maximum displacement: all four terms in the row at the maximizer
-- change in the same direction. Equality of the sums forces equality termwise.
private theorem uniqueAngles (K : ℝ → ℝ) (hk : ∀ t, K t = sin t / (√(2 - 2*cos t))^3)
    (θ β : Fin 5 → ℝ) (ht : StrictMono θ) (hb : StrictMono β)
    (rt : ∀ i j, -2*π < θ j - θ i) (rb : ∀ i j, β j - β i < 2*π)
    (ft : ∀ i, ∑ j, K (θ j - θ i) = 0)
    (fb : ∀ i, ∑ j, K (β j - β i) = 0) :
    ∀ i j, θ j - θ i = β j - β i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => θ j - β j)
    Finset.univ_nonempty
  have cmp (j) (h : θ j - θ i < β j - β i) : K (β j - β i) < K (θ j - θ i) := by
    apply compareGap K hk (rt i j) (rb i j) h
    rcases lt_trichotomy i j with l|l|l
    · exact Or.inl (sub_pos.mpr (ht l))
    · subst j; simp at h
    · exact Or.inr (sub_neg.mpr (hb l))
  have le (j) : θ j - θ i ≤ β j - β i := by
    have d := hi j (Finset.mem_univ _)
    linarith
  have m (j) (_ : j ∈ Finset.univ) : K (β j - β i) ≤ K (θ j - θ i) := by
    rcases (le j).eq_or_lt with e|e
    · rw [e]
    exact (cmp j e).le
  have same := (Finset.sum_eq_sum_iff_of_le m).mp ((fb i).trans (ft i).symm)
  have eq (j) : θ j - θ i = β j - β i :=
    (le j).eq_or_lt.resolve_right fun h => (cmp j h).ne (same j (Finset.mem_univ _))
  intro k j
  linarith only [eq k,eq j]

private theorem pentagon (K : ℝ → ℝ) (hk : ∀ t, K t = sin t / (√(2 - 2*cos t))^3)
    (θ : Fin 5 → ℝ) (ht : StrictMono θ) (rt : ∀ i j, -2*π < θ j - θ i)
    (ft : ∀ i, ∑ j, K (θ j - θ i) = 0) :
    ∀ i j, θ j - θ i = (j.val : ℝ) * (2*π/5) - (i.val : ℝ) * (2*π/5) := by
  let a := 2*π/5
  let β := fun i : Fin 5 => (i.val : ℝ) * a
  have pa : 0 < a := by unfold a; positivity
  have mono : StrictMono β := by
    intro i j h
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) pa
  have bound (i j) : β j - β i < 2*π := by
    have h : (j.val : ℝ) < 5 := by exact_mod_cast j.isLt
    have p := mul_lt_mul_of_pos_right h pa
    have n : 0 ≤ (i.val : ℝ) * a := by positivity
    unfold β; unfold a at *
    linarith
  apply uniqueAngles K hk θ β ht mono rt bound ft
  have odd (x) : K (-x) = -K x := by simp only [hk,sin_neg,cos_neg,neg_div]
  have rev (x) : K (2*π - x) = -K x := by
    rw [show 2*π-x = -x+2*π by ring,← odd]
    simp only [hk,sin_add_two_pi,cos_add_two_pi]
  have zero : K 0 = 0 := by simp [hk]
  have four : K (4*a) = -K a := by rw [show 4*a = 2*π-a by unfold a; ring,rev]
  have three' : K (3*a) = -K (2*a) := by rw [show 3*a = 2*π-2*a by unfold a; ring,rev]
  intro i
  fin_cases i
  · change ∑ j, K (β j - β 0) = 0
    rw [show (∑ j, K (β j - β 0)) = K (β 0 - β 0) + K (β 1 - β 0) + K (β 2 - β 0) + K (β 3 - β 0) + K (β 4 - β 0) by simp [Fin.sum_univ_succ,add_assoc]]
    rw [show β 0 - β 0 = 0 by norm_num [β]]
    rw [show β 1 - β 0 = a by norm_num [β]]
    rw [show β 2 - β 0 = 2*a by norm_num [β]]
    rw [show β 3 - β 0 = 3*a by norm_num [β]]
    rw [show β 4 - β 0 = 4*a by norm_num [β]]
    simp only [zero,four,three']
    ring
  · change ∑ j, K (β j - β 1) = 0
    rw [show (∑ j, K (β j - β 1)) = K (β 0 - β 1) + K (β 1 - β 1) + K (β 2 - β 1) + K (β 3 - β 1) + K (β 4 - β 1) by simp [Fin.sum_univ_succ,add_assoc]]
    rw [show β 0 - β 1 = -(a) by norm_num [β]]
    rw [show β 1 - β 1 = 0 by norm_num [β]]
    rw [show β 2 - β 1 = a by norm_num [β]; ring]
    rw [show β 3 - β 1 = 2*a by norm_num [β]; ring]
    rw [show β 4 - β 1 = 3*a by norm_num [β]; ring]
    simp only [zero,odd,three']
    ring
  · change ∑ j, K (β j - β 2) = 0
    rw [show (∑ j, K (β j - β 2)) = K (β 0 - β 2) + K (β 1 - β 2) + K (β 2 - β 2) + K (β 3 - β 2) + K (β 4 - β 2) by simp [Fin.sum_univ_succ,add_assoc]]
    rw [show β 0 - β 2 = -(2*a) by norm_num [β]]
    rw [show β 1 - β 2 = -(a) by norm_num [β]; ring]
    rw [show β 2 - β 2 = 0 by norm_num [β]]
    rw [show β 3 - β 2 = a by norm_num [β]; ring]
    rw [show β 4 - β 2 = 2*a by norm_num [β]; ring]
    simp only [zero,odd]
    ring
  · change ∑ j, K (β j - β 3) = 0
    rw [show (∑ j, K (β j - β 3)) = K (β 0 - β 3) + K (β 1 - β 3) + K (β 2 - β 3) + K (β 3 - β 3) + K (β 4 - β 3) by simp [Fin.sum_univ_succ,add_assoc]]
    rw [show β 0 - β 3 = -(3*a) by norm_num [β]]
    rw [show β 1 - β 3 = -(2*a) by norm_num [β]; ring]
    rw [show β 2 - β 3 = -(a) by norm_num [β]; ring]
    rw [show β 3 - β 3 = 0 by norm_num [β]]
    rw [show β 4 - β 3 = a by norm_num [β]; ring]
    simp only [zero,odd,three']
    ring
  · change ∑ j, K (β j - β 4) = 0
    rw [show (∑ j, K (β j - β 4)) = K (β 0 - β 4) + K (β 1 - β 4) + K (β 2 - β 4) + K (β 3 - β 4) + K (β 4 - β 4) by simp [Fin.sum_univ_succ,add_assoc]]
    rw [show β 0 - β 4 = -(4*a) by norm_num [β]]
    rw [show β 1 - β 4 = -(3*a) by norm_num [β]; ring]
    rw [show β 2 - β 4 = -(2*a) by norm_num [β]; ring]
    rw [show β 3 - β 4 = -(a) by norm_num [β]; ring]
    rw [show β 4 - β 4 = 0 by norm_num [β]]
    simp only [zero,odd,four,three']
    ring

private theorem polar (x : Vec2) :
    ∃ t : ℝ, -π < t ∧ t ≤ π ∧ x 0 = ‖x‖ * cos t ∧ x 1 = ‖x‖ * sin t := by
  let z : ℂ := ⟨x 0,x 1⟩
  have n : ‖z‖ = ‖x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_sq_eq]
    simp [z,
      Fin.sum_univ_two,Real.norm_eq_abs,pow_two]
  exact ⟨z.arg,Complex.neg_pi_lt_arg _,Complex.arg_le_pi _,
    by rw [← n,Complex.norm_mul_cos_arg],by rw [← n,Complex.norm_mul_sin_arg]⟩

private theorem chord (x y : Vec2) (a b r : ℝ) (pr : 0 < r)
    (x0 : x 0 = r*cos a) (x1 : x 1 = r*sin a)
    (y0 : y 0 = r*cos b) (y1 : y 1 = r*sin b) :
    ‖y-x‖ = r*√(2-2*cos (b-a)) ∧
    inner ℝ (!₂[-x 1,x 0] : Vec2) y = r^2*sin (b-a) := by
  constructor
  · apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    rw [mul_pow,Real.sq_sqrt (by linarith [cos_le_one (b-a)]),cos_sub]
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,x0,x1,y0,y1]
    linear_combination r^2*(sin_sq_add_cos_sq a) + r^2*(sin_sq_add_cos_sq b)
  · simp [PiLp.inner_apply,Fin.sum_univ_two,x0,x1,y0,y1,sin_sub]
    ring

-- The angular coordinates are exactly those of a regular pentagon.
theorem pentagonal {μ : ℝ} {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (hz : q 5 = 0)
    (same : ∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) :
    ∃ (u : Equiv.Perm (Fin 5)) (α : ℝ), ∀ i : Fin 5,
      q (u i).castSucc 0 = √(1/5) * cos (α + (i.val : ℝ) * (2*π/5)) ∧
      q (u i).castSucc 1 = √(1/5) * sin (α + (i.val : ℝ) * (2*π/5)) := by
  let r : ℝ := √(1/5)
  have pr : 0 < r := by unfold r; positivity
  let p := fun i : Fin 5 => q i.castSucc
  have mass1 (i : Fin 5) : mass μ i.castSucc = 1 := if_pos i.isLt
  have radii (i : Fin 5) : ‖p i‖ = r := by
    have e := hq.2.2.1
    rw [Fin.sum_univ_castSucc,show Fin.last 5 = 5 by rfl,hz,norm_zero] at e
    have a (j : Fin 5) : ‖q j.castSucc‖ = ‖p i‖ :=
      same j.castSucc i.castSucc (Fin.castSucc_ne_last j) (Fin.castSucc_ne_last i)
    simp only [mass1,a,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at e
    norm_num at e
    unfold r
    rw [← show ‖p i‖ ^2 = 1/5 by linarith,Real.sqrt_sq (norm_nonneg _)]
  choose θ lo hi X Y using fun i => polar (p i)
  simp_rw [radii] at X Y
  have inj : Function.Injective θ := by
    intro i j h
    have e : p i = p j := by
      ext k
      fin_cases k
      · exact (X i).trans (by rw [h,← X]; rfl)
      · exact (Y i).trans (by rw [h,← Y]; rfl)
    exact Fin.castSucc_injective _ (hq.1 e)
  let K := fun t : ℝ => sin t / (√(2 - 2*cos t))^3
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have row (i : Fin 5) : ∑ j, K (θ j - θ i) = 0 := by
    let v : Vec2 := !₂[-p i 1,p i 0]
    have zero : inner ℝ v (p i) = 0 := by
      simp [v,PiLp.inner_apply,Fin.sum_univ_two]
      ring
    have f : ∑ j : Fin 6, (mass μ j / ‖q j - p i‖^3) • (q j - p i) = -(ω^2) • p i := by
      unfold p
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.castSucc),hf]
      simp
    rw [Fin.sum_univ_castSucc,show Fin.last 5 = 5 by rfl,hz] at f
    have g := congrArg (fun w => inner ℝ v w) f
    simp only [inner_add_right,inner_sum,real_inner_smul_right,inner_sub_right,
      inner_zero_right,zero,sub_zero,mul_zero,add_zero,mass1] at g
    apply Eq.trans _ (show r * (∑ j, 1/‖p j - p i‖^3 * inner ℝ v (p j)) = 0 by rw [show
      (∑ j, 1/‖p j - p i‖^3 * inner ℝ v (p j)) = 0 from g,mul_zero])
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨d,h⟩ := chord (p i) (p j) (θ i) (θ j) r pr (X i) (Y i) (X j) (Y j)
    unfold v K
    rw [d,h,mul_pow,div_mul_eq_div_div]
    field_simp
  let u := Tuple.sort θ
  have mono : StrictMono (θ ∘ u) :=
    (Tuple.monotone_sort θ).strictMono_of_injective (inj.comp u.injective)
  have h := pentagon K (fun _ => rfl) _ mono
    (fun i j => by simp only [Function.comp_apply]; linarith [lo (u j),hi (u i)])
    (fun i => (Equiv.sum_comp u (fun j => K (θ j - θ (u i)))).trans (row _))
  refine ⟨u,θ (u 0),?_⟩
  intro i
  have e := h 0 i
  simp only [Function.comp_apply,Fin.val_zero,Nat.cast_zero,zero_mul,sub_zero] at e
  have d : θ (u i) = θ (u 0) + (i.val : ℝ) * (2*π/5) := by linarith
  exact ⟨(X _).trans (by rw [d]),(Y _).trans (by rw [d])⟩

-- One reference pentagon for each labeling suffices.
theorem uniformFinite :
  ∀ μ : ℝ, 0 < μ → ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig μ q → q 5 = 0 →
      (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i := by
  intro μ _
  let r : ℝ := √(1/5)
  let t := fun i : Fin 5 => (i.val : ℝ) * (2*π/5)
  let ref := fun u : Equiv.Perm (Fin 5) => fun i : Fin 6 =>
    if h : i.val < 5 then
      let a := t (u.symm ⟨i.val,h⟩)
      (!₂[r*cos a, r*sin a] : Vec2)
    else 0
  refine ⟨Set.range ref,Set.finite_range _,?_⟩
  intro q hq hz same
  obtain ⟨u,α,h⟩ := pentagonal hq hz same
  have pz : ref u 5 = 0 := rfl
  have p (i : Fin 5) : ref u (u i).castSucc = !₂[r*cos (t i),r*sin (t i)] := by
    simp [ref]
  have g (i j : Fin 6) : inner ℝ (ref u i) (ref u j) = inner ℝ (q i) (q j) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change inner ℝ (ref u 5) _ = inner ℝ (q 5) _
      rw [pz,hz,inner_zero_left,inner_zero_left]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · change inner ℝ _ (ref u 5) = inner ℝ _ (q 5)
      rw [pz,hz,inner_zero_right,inner_zero_right]
    obtain ⟨a,rfl⟩ := u.surjective k
    obtain ⟨b,rfl⟩ := u.surjective l
    have e : cos ((α+t a)-(α+t b)) = cos (t a-t b) := by ring_nf
    rw [cos_sub,cos_sub] at e
    rw [p,p]
    simp [r,PiLp.inner_apply,Fin.sum_univ_two,(h a).1,(h a).2,(h b).1,(h b).2]
    unfold t at *
    linear_combination -((√5)⁻¹)^2 * e
  have n (i) : ‖ref u i‖^2 = ‖q i‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using g i i
  have d (i j) : ‖ref u i - ref u j‖^2 = ‖q i - q j‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,n,n,g]
  obtain ⟨A,H⟩ := align (ref u) q pz hz d Finset.univ
  exact ⟨ref u,⟨u,rfl⟩,A.toLinearEquiv,fun i => H i (Finset.mem_univ _)⟩
private lemma relabel {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (σ : Equiv.Perm (Fin 6)) (hσ : σ 5 = 5) : IsCentralConfig μ (q ∘ σ) := by
  have hm (i : Fin 6) : mass μ (σ i) = mass μ i := by
    have h : σ i = 5 ↔ i = 5 := by
      simpa only [hσ] using (σ.injective.eq_iff : σ i = σ 5 ↔ i = 5)
    have hlt (k : Fin 6) : k.val < 5 ↔ k ≠ 5 := by omega
    simp only [mass, hlt, ne_eq, h]
  obtain ⟨hinj, hcm, hmoi, ω, hω, hf⟩ := hq
  refine ⟨hinj.comp σ.injective, ?_, ?_, ω, hω, ?_⟩
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i • q i)).trans hcm
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i * ‖q i‖ ^ 2)).trans hmoi
  · intro i
    refine Eq.trans ?_ (hf (σ i))
    refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff] using hj
    · exact fun _ _ _ _ h => σ.injective h
    · intro j hj
      obtain ⟨k, rfl⟩ := σ.surjective j
      exact ⟨k, by simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff]
        using hj, rfl⟩
    · intro j _
      simp only [Function.comp_apply, hm]

-- All nonuniform shapes are controlled by a single scalar image.
theorem oneRadius (μ : ℝ) (hm : 0 < μ)
    (finite : ((fun q : Fin 6 → Vec2 => ‖q 0‖^2) ''
      {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
        ¬ (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖)}).Finite) :
    ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
      ∀ q, IsCentralConfig μ q → q 5 = 0 →
        ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i := by
  let V := (fun q : Fin 6 → Vec2 => ‖q 0‖^2) ''
      {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
        ¬ (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖)}
  have fv : {w : Fin 4 → ℝ | ∀ i, w i ∈ V}.Finite :=
    Set.Finite.pi' (fun _ => finite)
  obtain ⟨S,fs,a⟩ := uniformFinite μ hm
  obtain ⟨T,ft,b⟩ := finiteNonuniform μ hm _ fv
  refine ⟨S ∪ T,fs.union ft,?_⟩
  intro q hq z
  by_cases h : ∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖
  · obtain ⟨p,hp,e⟩ := a q hq z h
    exact ⟨p,Or.inl hp,e⟩
  have mem (i : Fin 4) : ‖q (i.castLE (by decide : 4 ≤ 6))‖^2 ∈ V := by
    let j : Fin 6 := i.castLE (by decide)
    have ne : j ≠ 5 := by
      intro e
      have l : j.val < 4 := i.isLt
      rw [e] at l
      exact (by decide : ¬ (5 : Fin 6).val < 4) l
    let σ := Equiv.swap (0 : Fin 6) j
    have e : σ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) ne.symm
    have inv (k) : σ (σ k) = k := Equiv.swap_apply_self _ _ _
    have n (k) (nk : k ≠ 5) : σ k ≠ 5 := fun d => nk (σ.injective (d.trans e.symm))
    refine ⟨q ∘ σ,⟨relabel hq σ e,by simp [e,z],?_⟩,?_⟩
    · intro same
      apply h
      intro k l nk nl
      simpa only [Function.comp_apply,inv] using same (σ k) (σ l) (n k nk) (n l nl)
    · simp [σ,j]
  obtain ⟨p,hp,A,e⟩ := b q hq z h mem
  exact ⟨p,Or.inr hp,A.toLinearEquiv,e⟩

-- A repeated outer radius, with the regular pentagon already removed.
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ((fun q : Fin 6 → Vec2 => ‖q 0‖^2) ''
    {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
      (¬ ∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → ‖q i‖ = ‖q j‖) ∧
      ∃ i j : Fin 6, i ≠ 5 ∧ j ≠ 5 ∧ i ≠ j ∧ ‖q i‖ = ‖q j‖}).Finite

-- Five distinct outer radii.
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ((fun q : Fin 6 → Vec2 => ‖q 0‖^2) ''
    {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
      ∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → i ≠ j → ‖q i‖ ≠ ‖q j‖}).Finite

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.H1 := by
  intro h1 h2 μ hm
  apply oneRadius μ hm
  apply ((h1 μ hm).union (h2 μ hm)).subset
  rintro _ ⟨q,⟨hq,hz,h⟩,rfl⟩
  by_cases r : ∃ i j : Fin 6, i ≠ 5 ∧ j ≠ 5 ∧ i ≠ j ∧ ‖q i‖ = ‖q j‖
  · exact Or.inl ⟨q,⟨hq,hz,h,r⟩,rfl⟩
  exact Or.inr ⟨q,⟨hq,hz,fun i j a b c e => r ⟨i,j,a,b,c,e⟩⟩,rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R3
