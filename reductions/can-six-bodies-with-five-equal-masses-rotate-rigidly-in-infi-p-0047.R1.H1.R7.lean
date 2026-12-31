import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R7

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

-- Common pole obstruction. Multiplying each radical by its denominator
-- makes it integral, so a specialization exists even for dependent radicals.
theorem commonPole {ι J : Type} (t : ι → ℂ) (E : Finset J)
    (u : ι → J → ℂ) (P D : J → ℂ[X]) (L : ℂ) (hL : L ≠ 0)
    (hp : ∀ j ∈ E, (P j).eval 0 ≠ 0) (hd : ∀ j ∈ E, (D j).eval 0 = 0)
    (eq : ∀ i j, j ∈ E → (P j).eval (t i) * (u i j)^2 = (D j).eval (t i))
    (level : ∀ i, ∑ j ∈ E, u i j = L) : (Set.range t).Finite := by
  classical
  by_contra inf
  let A : ℂ[X] →+* (ι → ℂ) := RingHom.pi (fun i => evalRingHom (t i))
  let := A.toAlgebra
  let S := integralClosure ℂ[X] (ι → ℂ)
  let ρ := algebraMap ℂ[X] S
  have hker : RingHom.ker ρ ≤ RingHom.ker (evalRingHom (0:ℂ)) := by
    intro f hf
    have e : f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono _ inf
      rintro _ ⟨i,rfl⟩
      change eval (t i) f = 0
      exact congrArg (fun r : S => r.val i) (RingHom.mem_ker.mp hf)
    simp [e]
  have sur : Function.Surjective (evalRingHom (0:ℂ)) := fun a => ⟨C a,eval_C⟩
  let : (RingHom.ker (evalRingHom (0:ℂ))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ sur
  obtain ⟨I,hI,hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  have test (p : ℂ[X]) : ρ p ∈ I ↔ p.eval 0 = 0 := by
    change p ∈ I.comap (algebraMap ℂ[X] S) ↔ _
    rw [hc]
    exact RingHom.mem_ker
  let B := ∏ j ∈ E, P j
  have member (j : J) (hj : j ∈ E) :
      ∃ r : S, r ∈ I ∧ ∀ i, r.val i = B.eval (t i) * u i j := by
    let v := fun i => (P j).eval (t i) * u i j
    have sq : v^2 = algebraMap ℂ[X] (ι → ℂ) (P j * D j) := by
      funext i
      change ((P j).eval (t i) * u i j)^2 = (P j * D j).eval (t i)
      rw [eval_mul,← eq i j hj]
      ring
    have hv : IsIntegral ℂ[X] v := by
      apply IsIntegral.of_pow (by decide : 0 < 2)
      rw [sq]
      exact isIntegral_algebraMap
    let r : S := ⟨v,hv⟩
    have ri : r ∈ I := by
      apply hI.isPrime.mem_of_pow_mem 2
      rw [show r^2 = ρ (P j*D j) from Subtype.ext sq,test,eval_mul,hd j hj,mul_zero]
    let Q := ∏ k ∈ E.erase j, P k
    refine ⟨ρ Q*r,I.mul_mem_left _ ri,?_⟩
    intro i
    change Q.eval (t i) * ((P j).eval (t i)*u i j) = _
    rw [← mul_assoc,← eval_mul,show Q*P j = B from E.prod_erase_mul P hj]
  have all (j : J) : ∃ r : S, r ∈ I ∧ (j ∈ E → ∀ i, r.val i = B.eval (t i) * u i j) := by
    by_cases h : j ∈ E
    · obtain ⟨r,a,b⟩ := member j h
      exact ⟨r,a,fun _ => b⟩
    exact ⟨0,I.zero_mem,fun e => (h e).elim⟩
  choose r hr using all
  have total : ∑ j ∈ E, r j = ρ (B*C L) := by
    apply Subtype.ext
    funext i
    let ev := (Pi.evalRingHom (fun _ : ι => ℂ) i).comp S.val.toRingHom
    change ev (∑ j ∈ E, r j) = eval (t i) (B*C L)
    rw [map_sum,eval_mul,eval_C,← level i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (hr j).2 hj i
  have last : ρ (B*C L) ∈ I := total ▸ I.sum_mem (fun j _ => (hr j).1)
  rw [test,eval_mul,eval_C] at last
  apply mul_ne_zero _ hL last
  unfold B
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr hp

theorem poleFamily {ι : Type} (μ : ℝ) (hm : 0 < μ) (Q : ι → Fin 6 → Vec2)
    (hq : ∀ i, IsCentralConfig μ (Q i)) (t : ι → ℂ)
    (E : Finset (Fin 6 × Fin 6)) (hne : E.Nonempty)
    (P D : Fin 6 × Fin 6 → ℂ[X]) (hp : ∀ j ∈ E, (P j).eval 0 ≠ 0)
    (hd : ∀ j ∈ E, (D j).eval 0 = 0)
    (ne : ∀ j ∈ E, j.1 ≠ j.2)
    (fixed : ∀ i k (j : Fin 6 × Fin 6), j ∉ E → ‖Q i j.2 - Q i j.1‖ = ‖Q k j.2 - Q k j.1‖)
    (curve : ∀ i j, j ∈ E → (P j).eval (t i) =
      (D j).eval (t i) * (‖Q i j.2 - Q i j.1‖ : ℂ)^2) :
    (Set.range t).Finite := by
  classical
  let m := fun j : Fin 6 × Fin 6 => mass μ j.1 * mass μ j.2
  let u := fun (i : ι) (j : Fin 6 × Fin 6) => m j / ‖Q i j.2 - Q i j.1‖
  let energy := fun i => ∑ j, u i j
  have fe : (Set.range energy).Finite := by
    refine (levels μ).subset ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨Q i,hq i,?_⟩
    unfold energy
    rw [Fintype.sum_prod_type]
  have per (w : ℝ) (hw : w ∈ Set.range energy) :
      (Set.range fun i : {i // energy i = w} => t i.val).Finite := by
    obtain ⟨k,rfl⟩ := hw
    let L := ∑ j ∈ E, u k j
    have mp (a : Fin 6) : 0 < mass μ a := by unfold mass; split <;> positivity
    have pos : 0 < L := Finset.sum_pos (fun j hj => div_pos (mul_pos (mp _) (mp _))
      (norm_sub_pos_iff.mpr ((hq k).1.ne (ne j hj).symm))) hne
    apply commonPole _ E (fun i j => (u i.val j : ℂ)) P (fun j => D j * C ((m j:ℂ)^2))
      (L:ℂ) (by exact_mod_cast pos.ne') hp
    · intro j hj
      simp [hd j hj]
    · intro i j hj
      have nz : (‖Q i.val j.2 - Q i.val j.1‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_sub_pos_iff.mpr ((hq i.val).1.ne (ne j hj).symm)).ne'
      simp only [u,Complex.ofReal_div,eval_mul,eval_C,curve i.val j hj]
      field_simp
    · intro i
      rw [← Complex.ofReal_sum]
      apply congrArg Complex.ofReal
      have he : ∑ j ∈ Eᶜ, u i.val j = ∑ j ∈ Eᶜ, u k j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [u,fixed i.val k j (Finset.mem_compl.mp hj)]
      have a := E.sum_add_sum_compl (u i.val)
      have b := E.sum_add_sum_compl (u k)
      have e : ∑ j, u i.val j = ∑ j, u k j := i.property
      unfold L
      linarith only [a,b,e,he]
  refine (fe.biUnion per).subset ?_
  rintro _ ⟨i,rfl⟩
  exact Set.mem_biUnion (x := energy i) ⟨i,rfl⟩ ⟨⟨i,rfl⟩,rfl⟩

-- No ellipse in squared-distance space can contain infinitely many distinct shapes.
theorem ellipse {ι : Type} (μ : ℝ) (hm : 0 < μ) (Q : ι → Fin 6 → Vec2)
    (hq : ∀ i, IsCentralConfig μ (Q i)) (x y : ι → ℝ)
    (circle : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (a b c : Fin 6 × Fin 6 → ℝ)
    (form : ∀ i (j : Fin 6 × Fin 6), ‖Q i j.2 - Q i j.1‖^2 =
      a j + b j * x i + c j * y i) :
    (Set.range fun i => squaredDistanceVector (Q i)).Finite := by
  classical
  let t := fun i => (x i : ℂ) + (y i : ℂ) * Complex.I
  let E := Finset.univ.filter (fun j : Fin 6 × Fin 6 => j.1 ≠ j.2 ∧ (b j ≠ 0 ∨ c j ≠ 0))
  have fixed (i k : ι) (j : Fin 6 × Fin 6) (hj : j ∉ E) :
      ‖Q i j.2 - Q i j.1‖ = ‖Q k j.2 - Q k j.1‖ := by
    by_cases h : j.1 = j.2
    · simp [h]
    simp [E,h] at hj
    have e := form i j
    rw [hj.1,hj.2] at e
    have f := form k j
    rw [hj.1,hj.2] at f
    simp only [zero_mul] at e f
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (e.trans f.symm)
  by_cases hn : E.Nonempty
  · let P := fun j => C (a j : ℂ)*X + C (b j : ℂ)*(X^2+1)*C (1/2) -
        C (c j : ℂ)*C Complex.I*(X^2-1)*C (1/2)
    have ft : (Set.range t).Finite := by
      apply poleFamily μ hm Q hq t E hn P (fun _ => X) _ _ _ fixed
      · intro i j _
        have h₁ : t i ^ 2 + 1 = 2 * (x i : ℂ) * t i := by
          apply Complex.ext <;> simp [t,pow_two] <;> nlinarith only [circle i]
        have h₂ : Complex.I * (t i ^ 2 - 1) = -2 * (y i : ℂ) * t i := by
          apply Complex.ext <;> simp [t,pow_two] <;> nlinarith only [circle i]
        simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_one,
          ← Complex.ofReal_pow,form i j]
        push_cast
        linear_combination (b j : ℂ)/2 * h₁ - (c j : ℂ)/2 * h₂
      · intro j hj he
        simp [P] at he
        have r := congrArg Complex.re he
        have s := congrArg Complex.im he
        norm_num at r s
        rcases (Finset.mem_filter.mp hj).2.2 with h|h
        · exact h (by linarith)
        · exact h (by linarith)
      · simp
      · exact fun _ hj => (Finset.mem_filter.mp hj).2.1
    refine (ft.image (fun z : ℂ => fun p : PairIdx =>
      a p.val + b p.val * z.re + c p.val * z.im)).subset ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨t i,⟨i,rfl⟩,?_⟩
    funext p
    dsimp only [squaredDistanceVector]
    rw [norm_sub_rev,form i p.val]
    simp [t]
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    apply Set.Subsingleton.finite
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
    funext p
    dsimp only [squaredDistanceVector]
    rw [norm_sub_rev, fixed i k p.val (by simp [hn]), norm_sub_rev]

-- Each position is a fixed offset plus a vector rotated through a shared angle.
theorem rotatingOffsets {ι : Type} (μ : ℝ) (hm : 0 < μ) (Q : ι → Fin 6 → Vec2)
    (hq : ∀ i, IsCentralConfig μ (Q i)) (x y : ι → ℝ)
    (circle : ∀ i, x i ^ 2 + y i ^ 2 = 1) (u v : Fin 6 → Vec2)
    (hx : ∀ i k, Q i k 0 = u k 0 + x i * v k 0 - y i * v k 1)
    (hy : ∀ i k, Q i k 1 = u k 1 + y i * v k 0 + x i * v k 1) :
    (Set.range fun i => squaredDistanceVector (Q i)).Finite := by
  let d := fun (f : Fin 6 → Vec2) (j : Fin 6 × Fin 6) (k : Fin 2) => f j.2 k - f j.1 k
  apply ellipse μ hm Q hq x y circle
    (fun j => d u j 0 ^ 2 + d u j 1 ^ 2 + d v j 0 ^ 2 + d v j 1 ^ 2)
    (fun j => 2 * (d u j 0 * d v j 0 + d u j 1 * d v j 1))
    (fun j => 2 * (d u j 1 * d v j 0 - d u j 0 * d v j 1))
  intro i j
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,hx,hy,d]
  linear_combination ((v j.2 0 - v j.1 0)^2 + (v j.2 1 - v j.1 1)^2) * circle i


-- Plane charts with orthonormal directions and origin at the closest point.
def H1 : Prop :=
  ∃ S : Set ((Fin 6 × Fin 6 → ℝ) × (Fin 6 × Fin 6 → ℝ) × (Fin 6 × Fin 6 → ℝ)),
    S.Finite ∧ ∀ q, IsCentralConfig 1 q → ∃ p ∈ S, ∃ x y : ℝ,
      (∀ j : Fin 6 × Fin 6, ‖q j.2 - q j.1‖^2 = p.1 j + p.2.1 j*x + p.2.2 j*y) ∧
      (∑ j : Fin 6 × Fin 6, ‖q j.2 - q j.1‖^4) =
        (∑ j : Fin 6 × Fin 6, (p.1 j)^2) + x^2 + y^2

-- Finitely many values of the fourth moment of all ordered distances.
def H2 : Prop :=
  {w : ℝ | ∃ q, IsCentralConfig 1 q ∧ w = ∑ j : Fin 6 × Fin 6, ‖q j.2 - q j.1‖^4}.Finite

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H1 := by
  classical
  rintro ⟨S,fs,hs⟩ hw
  change (distanceSet 1).Finite
  unfold H2 at hw
  let T := fun (p : (Fin 6 × Fin 6 → ℝ) × (Fin 6 × Fin 6 → ℝ) × (Fin 6 × Fin 6 → ℝ)) (w : ℝ) =>
    {z : (Fin 6 → Vec2) × ℝ × ℝ // IsCentralConfig 1 z.1 ∧
      (∀ j : Fin 6 × Fin 6, ‖z.1 j.2 - z.1 j.1‖^2 = p.1 j + p.2.1 j*z.2.1 + p.2.2 j*z.2.2) ∧
      w = (∑ j : Fin 6 × Fin 6, (p.1 j)^2) + z.2.1^2 + z.2.2^2}
  have per (p) (_ : p ∈ S) (w : ℝ) :
      (Set.range fun i : T p w => squaredDistanceVector i.val.1).Finite := by
    let r := Real.sqrt (w - ∑ j, (p.1 j)^2)
    let x := fun i : T p w => i.val.2.1
    let y := fun i : T p w => i.val.2.2
    have e (i : T p w) : x i ^ 2 + y i ^ 2 = r^2 := by
      unfold r
      unfold x y; rw [Real.sq_sqrt] <;> nlinarith [i.property.2.2]
    let X₀ := fun i => if r = 0 then 1 else x i / r
    let Y₀ := fun i => if r = 0 then 0 else y i / r
    apply ellipse 1 one_pos (fun i : T p w => i.val.1) (fun i => i.property.1) X₀ Y₀ _
      p.1 (fun j => p.2.1 j*r) (fun j => p.2.2 j*r)
    · intro i j
      rw [i.property.2.1 j]
      change _ + _ * x i + _ * y i = _
      by_cases h : r = 0
      · have a : x i = 0 := by nlinarith [e i]
        have b : y i = 0 := by nlinarith [e i]
        simp [h,a,b]
      simp only [X₀,Y₀,if_neg h]
      field_simp
    · intro i
      by_cases h : r = 0
      · simp [X₀,Y₀,h]
      simp only [X₀,Y₀,if_neg h,div_pow,← add_div,e i,div_self (pow_ne_zero 2 h)]
  refine (fs.biUnion (fun p hp => hw.biUnion (fun w _ => per p hp w))).subset ?_
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨p,hp,x,y,f,g⟩ := hs q hq
  exact Set.mem_biUnion hp (Set.mem_biUnion (x := ∑ j : Fin 6 × Fin 6, ‖q j.2 - q j.1‖^4)
    ⟨q,hq,rfl⟩ ⟨⟨(q,x,y),hq,f,g⟩,rfl⟩)
end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R7
