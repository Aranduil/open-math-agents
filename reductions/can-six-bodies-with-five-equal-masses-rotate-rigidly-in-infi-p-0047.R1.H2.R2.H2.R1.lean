import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R1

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

private theorem fixedCentre {μ : ℝ} (hμ : 0 < μ) {q p : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (hp : IsCentralConfig μ p)
    (h : ∀ i, ‖p i - p 5‖ ^ 2 = ‖q i - q 5‖ ^ 2) :
    ‖p 5‖^2 = ‖q 5‖^2 := by
  have a := rowIdentity p (mass μ) hp.2.1 5
  have b := rowIdentity q (mass μ) hq.2.1 5
  simp_rw [h,hp.2.2.1] at a
  rw [hq.2.2.1] at b
  have hm : 0 < ∑ j, mass μ j := Finset.sum_pos
    (fun j _ => by unfold mass; split <;> positivity) Finset.univ_nonempty
  exact mul_left_cancel₀ hm.ne' (by linarith)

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

private theorem finiteLocal {K : Set (Fin 6 → Vec2)} {q : Fin 6 → Vec2}
    (f : (Fin 6 → Vec2) → ℝ) (hf : Continuous f)
    (S : Set ℝ) (hs : S.Finite) (h : ∀ᶠ r in 𝓝[K] q, f r ∈ S) :
    ∀ᶠ r in 𝓝[K] q, f r = f q := by
  have hn := (hs.sdiff (t := {f q})).isClosed.isOpen_compl
  have he : f q ∈ (S \ {f q})ᶜ := by simp
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds
    ((show ContinuousAt f q from hf.continuousAt) (hn.mem_nhds he))] with r hr hne
  exact Classical.byContradiction fun e => hne ⟨hr,e⟩

-- Gram determinant for three planar vectors.
private theorem gram (a b c : Vec2) :
    (‖c‖^2 * inner ℝ a b - inner ℝ a c * inner ℝ b c)^2 =
    (‖c‖^2 * ‖a‖^2 - (inner ℝ a c)^2) * (‖c‖^2 * ‖b‖^2 - (inner ℝ b c)^2) := by
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.norm_eq_abs]
  ring

-- Away from the centre, two scalar projections determine the pair locally.
private theorem offCentre {K : Set (Fin 6 → Vec2)} {q : Fin 6 → Vec2}
    (hn : q 5 ≠ 0)
    (h : ∀ᶠ r in 𝓝[K] q, ‖r 5‖ ^ 2 = ‖q 5‖ ^ 2 ∧
      ‖r 0 - r 5‖^2 = ‖q 0 - q 5‖^2 ∧ ‖r 1 - r 5‖^2 = ‖q 1 - q 5‖^2 ∧
      ‖r 0‖^2 = ‖q 0‖^2 ∧ ‖r 1‖^2 = ‖q 1‖^2) :
    ∀ᶠ r in 𝓝[K] q, ‖r 0 - r 1‖^2 = ‖q 0 - q 1‖^2 := by
  let f := fun r : Fin 6 → Vec2 => ‖r 5‖^2 * inner ℝ (r 0) (r 1) -
      inner ℝ (r 0) (r 5) * inner ℝ (r 1) (r 5)
  have aux : ∀ᶠ r in 𝓝[K] q, inner ℝ (r 0) (r 5) = inner ℝ (q 0) (q 5) ∧
      inner ℝ (r 1) (r 5) = inner ℝ (q 1) (q 5) := by
    filter_upwards [h] with r hr
    simp only [norm_sub_sq_real] at hr
    constructor <;> linarith
  have fe : ∀ᶠ r in 𝓝[K] q, f r = f q := by
    apply finiteLocal f (by unfold f; fun_prop) {f q, -f q} (by simp)
    filter_upwards [h, aux] with r hr ha
    have e : (f r)^2 = (f q)^2 := by
      unfold f
      rw [gram, gram, hr.1, hr.2.2.2.1, hr.2.2.2.2, ha.1, ha.2]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  filter_upwards [h, aux, fe] with r hr ha he
  unfold f at he
  rw [hr.1, ha.1, ha.2] at he
  have z := mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (sub_left_inj.mp he)
  rw [norm_sub_sq_real, norm_sub_sq_real, hr.2.2.2.1, hr.2.2.2.2, z]

-- Only the individual distances to the centre of mass are needed off centre.
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ v : Fin 6 → ℝ,
    let K := {q | IsCentralConfig μ q ∧
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
      ∀ i, ‖q i - q 5‖ ^ 2 = v i}
    ∀ q ∈ K, q 5 ≠ 0 → ∀ᶠ r in 𝓝[K] q,
      ‖r 0‖^2 = ‖q 0‖^2 ∧ ‖r 1‖^2 = ‖q 1‖^2

-- Remaining centred strata. The five unit weights cannot be partitioned
-- into an unequal pair and a triple of pairwise distinct weights.
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ v : Fin 6 → ℝ,
    let K := {q | IsCentralConfig μ q ∧
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
      ∀ i, ‖q i - q 5‖ ^ 2 = v i}
    let c := fun j => mass μ j / (Real.sqrt (v j)) ^ 3
    (¬ ∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧
      c (u 0) ≠ c (u 1) ∧ c (u 2) ≠ c (u 3) ∧
      c (u 2) ≠ c (u 4) ∧ c (u 3) ≠ c (u 4)) →
    ∀ q ∈ K, q 5 = 0 → ∀ᶠ r in 𝓝[K] q, ‖r 0 - r 1‖ ^ 2 = ‖q 0 - q 1‖ ^ 2

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2.H2 := by
  classical
  intro off repeated μ hμ hlt v K q hq
  have center (r) (hr : r ∈ K) : ‖r 5‖^2 = ‖q 5‖^2 :=
    fixedCentre hμ hq.1 hr.1 fun i => (hr.2.2 i).trans (hq.2.2 i).symm
  by_cases hz : q 5 = 0
  · let c := fun j => mass μ j / (Real.sqrt (v j)) ^ 3
    by_cases good : ∃ u : Equiv.Perm (Fin 6), u 5 = 5 ∧
      c (u 0) ≠ c (u 1) ∧ c (u 2) ≠ c (u 3) ∧
      c (u 2) ≠ c (u 4) ∧ c (u 3) ≠ c (u 4)
    · obtain ⟨u,hu,good⟩ := good
      refine finiteLocal _ (by fun_prop) _ (centered hμ v u hu good 0 1) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have z := center r hr
      simp [hz] at z
      exact ⟨r,⟨hr.1,z,hr.2.2⟩,rfl⟩
    exact repeated μ hμ hlt v good q hq hz
  apply offCentre hz
  filter_upwards [self_mem_nhdsWithin, off μ hμ hlt v q hq hz] with r hr he
  exact ⟨center r hr, (hr.2.2 0).trans (hq.2.2 0).symm,
    (hr.2.2 1).trans (hq.2.2 1).symm, he⟩
end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R1
