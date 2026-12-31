import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R9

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

-- An implicit equation for a scaled squared reciprocal distance.
-- The leading term survives at zero and the lower terms vanish there.
theorem algebraicPole {ι J : Type} (t : ι → ℂ) (E : Finset J)
    (u : ι → J → ℂ) (P : J → ℂ[X]) (n : J → ℕ) (g : J → ℂ[X][X])
    (L : ℂ) (hL : L ≠ 0) (hp : ∀ j ∈ E, (P j).eval 0 ≠ 0)
    (deg : ∀ j ∈ E, (C X * g j).degree < (n j : WithBot ℕ))
    (eq : ∀ i j, j ∈ E →
      let z := ((P j).eval (t i) * u i j)^2
      z ^ n j = t i * (g j).eval₂ (evalRingHom (t i)) z)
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
    have rel : (v^2)^n j = algebraMap ℂ[X] (ι → ℂ) X * aeval (v^2) (g j) := by
      funext i
      let ev := Pi.evalRingHom (fun _ : ι => ℂ) i
      change ev ((v^2)^n j) = ev (algebraMap ℂ[X] (ι → ℂ) X * aeval (v^2) (g j))
      rw [map_mul,aeval_def,hom_eval₂]
      have eh : ev.comp (algebraMap ℂ[X] (ι → ℂ)) = evalRingHom (t i) := rfl
      rw [eh,show ev (algebraMap ℂ[X] (ι → ℂ) X) = t i from eval_X]
      exact eq i j hj
    have hv : IsIntegral ℂ[X] v := by
      apply IsIntegral.of_pow (by decide : 0 < 2)
      refine ⟨X ^ n j - C X * g j, monic_X_pow_sub (deg j hj), ?_⟩
      rw [← aeval_def,map_sub,map_pow,aeval_X,map_mul,aeval_C,rel,sub_self]
    let r : S := ⟨v,hv⟩
    have ri : r ∈ I := by
      have re : (r^2)^n j = ρ X * aeval (r^2) (g j) := by
        apply (show Function.Injective S.val from fun _ _ h => Subtype.ext h)
        rw [map_mul,← aeval_algHom_apply,map_pow,map_pow]
        exact rel
      apply hI.isPrime.mem_of_pow_mem 2
      apply hI.isPrime.mem_of_pow_mem (n j)
      rw [re]
      exact I.mul_mem_right _ ((test X).mpr eval_X)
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

theorem algebraicFamily {ι : Type} (μ : ℝ) (hm : 0 < μ) (Q : ι → Fin 6 → Vec2)
    (hq : ∀ i, IsCentralConfig μ (Q i)) (t : ι → ℂ)
    (E : Finset (Fin 6 × Fin 6)) (hne : E.Nonempty)
    (P : Fin 6 × Fin 6 → ℂ[X]) (n : Fin 6 × Fin 6 → ℕ)
    (g : Fin 6 × Fin 6 → ℂ[X][X]) (hp : ∀ j ∈ E, (P j).eval 0 ≠ 0)
    (deg : ∀ j ∈ E, (C X * g j).degree < (n j : WithBot ℕ))
    (ne : ∀ j ∈ E, j.1 ≠ j.2)
    (fixed : ∀ i k (j : Fin 6 × Fin 6), j ∉ E → ‖Q i j.2 - Q i j.1‖ = ‖Q k j.2 - Q k j.1‖)
    (curve : ∀ i j, j ∈ E →
      let z := ((P j).eval (t i) *
        ((mass μ j.1 * mass μ j.2 / ‖Q i j.2 - Q i j.1‖ : ℝ) : ℂ))^2
      z ^ n j = t i * (g j).eval₂ (evalRingHom (t i)) z) :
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
    refine algebraicPole (fun i : {i // energy i = energy k} => t i.val) E (fun i j => (u i.val j : ℂ)) P n g
      (L:ℂ) (by exact_mod_cast pos.ne') hp deg ?_ ?_
    · intro i j hj
      exact curve i.val j hj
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

theorem algebraicShapes {ι : Type} (μ : ℝ) (hm : 0 < μ) (Q : ι → Fin 6 → Vec2)
    (hq : ∀ i, IsCentralConfig μ (Q i)) (t : ι → ℂ)
    (E : Finset (Fin 6 × Fin 6)) (hne : E.Nonempty)
    (P : Fin 6 × Fin 6 → ℂ[X]) (n : Fin 6 × Fin 6 → ℕ)
    (g : Fin 6 × Fin 6 → ℂ[X][X]) (hp : ∀ j ∈ E, (P j).eval 0 ≠ 0)
    (deg : ∀ j ∈ E, (C X * g j).degree < (n j : WithBot ℕ))
    (ne : ∀ j ∈ E, j.1 ≠ j.2)
    (fixed : ∀ i k (j : Fin 6 × Fin 6), j ∉ E → ‖Q i j.2 - Q i j.1‖ = ‖Q k j.2 - Q k j.1‖)
    (reg : ∀ i j, j ∈ E → (P j).eval (t i) ≠ 0)
    (curve : ∀ i j, j ∈ E →
      let z := ((P j).eval (t i) *
        ((mass μ j.1 * mass μ j.2 / ‖Q i j.2 - Q i j.1‖ : ℝ) : ℂ))^2
      z ^ n j = t i * (g j).eval₂ (evalRingHom (t i)) z) :
    (Set.range fun i => squaredDistanceVector (Q i)).Finite := by
  classical
  have ft := algebraicFamily μ hm Q hq t E hne P n g hp deg ne fixed curve
  have one (j : Fin 6 × Fin 6) : (Set.range fun i => ‖Q i j.2 - Q i j.1‖^2).Finite := by
    by_cases hj : j ∈ E
    · let f := X ^ n j - C X * g j
      have mono : f.Monic := monic_X_pow_sub (deg j hj)
      let m := ((mass μ j.1 * mass μ j.2 : ℝ) : ℂ)
      let rootsAt := fun b : ℂ => {z : ℂ | (f.map (evalRingHom b)).IsRoot z}
      have fr (b : ℂ) : (rootsAt b).Finite :=
        finite_setOfPred_isRoot (mono.map (evalRingHom b)).ne_zero
      refine (ft.biUnion (fun b _ => (fr b).image
        (fun z => (((P j).eval b * m)^2 / z).re))).subset ?_
      rintro _ ⟨i,rfl⟩
      let d := ‖Q i j.2 - Q i j.1‖
      let z := ((P j).eval (t i) * (m / (d : ℂ)))^2
      refine Set.mem_biUnion (x := t i) ⟨i,rfl⟩ ⟨z,?_,?_⟩
      · change eval z (f.map (evalRingHom (t i))) = 0
        rw [eval_map]
        unfold f
        rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,sub_eq_zero]
        have e := curve i j hj
        simp only [Complex.ofReal_div] at e
        rw [show (evalRingHom (t i)) X = t i from eval_X]
        exact e
      · have mp (k : Fin 6) : 0 < mass μ k := by unfold mass; split <;> positivity
        have mn : m ≠ 0 := by
          unfold m
          exact_mod_cast (mul_pos (mp j.1) (mp j.2)).ne'
        have pn := reg i j hj
        have dn : (d : ℂ) ≠ 0 := by
          unfold d
          exact_mod_cast (norm_sub_pos_iff.mpr ((hq i).1.ne (ne j hj).symm)).ne'
        have recov : ((P j).eval (t i) * m)^2 / z = (d : ℂ)^2 := by
          unfold z
          field_simp
        change (((P j).eval (t i) * m)^2 / z).re = d^2
        rw [recov,← Complex.ofReal_pow,Complex.ofReal_re]
    · apply Set.Subsingleton.finite
      rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
      exact congrArg (fun r : ℝ => r^2) (fixed i k j hj)
  let A := fun p : PairIdx => Set.range fun i => ‖Q i p.val.2 - Q i p.val.1‖^2
  have fa : ∀ p, (A p).Finite := fun p => one p.val
  refine (Set.Finite.pi' fa).subset ?_
  rintro _ ⟨i,rfl⟩ p
  exact ⟨i,congrArg (fun r : ℝ => r^2) (norm_sub_rev _ _)⟩


-- The case of a prescribed pair distance.
def H1 : Prop :=
  ∀ p : PairIdx, ∀ r : ℝ, {d ∈ distanceSet 1 | d p = r}.Finite

-- A common specialization on a subfamily when no fibre is infinite.
def H2 : Prop :=
  ∀ S : Set (PairIdx → ℝ), S ⊆ distanceSet 1 → S.Infinite →
    (∀ p : PairIdx, ∀ r : ℝ, {d ∈ S | d p = r}.Finite) →
    ∃ Q : ℕ → Fin 6 → Vec2, ∃ t : ℕ → ℂ, ∃ P : Fin 6 × Fin 6 → ℂ[X],
    ∃ n : Fin 6 × Fin 6 → ℕ, ∃ g : Fin 6 × Fin 6 → ℂ[X][X],
      (∀ i, IsCentralConfig 1 (Q i) ∧ squaredDistanceVector (Q i) ∈ S) ∧
      Function.Injective (fun i => squaredDistanceVector (Q i)) ∧
      ∀ j : Fin 6 × Fin 6, j.1 ≠ j.2 →
        (P j).eval 0 ≠ 0 ∧ (C X * g j).degree < (n j : WithBot ℕ) ∧
        ∀ i, (P j).eval (t i) ≠ 0 ∧
          let z := ((P j).eval (t i) * ((1 / ‖Q i j.2 - Q i j.1‖ : ℝ) : ℂ))^2
          z ^ n j = t i * (g j).eval₂ (evalRingHom (t i)) z

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H1 := by
  classical
  intro hf hs
  change (distanceSet 1).Finite
  by_contra inf
  obtain ⟨Q,t,P,n,g,hq,inj,h⟩ := hs _ (Set.Subset.refl _) inf hf
  let E := Finset.univ.filter (fun j : Fin 6 × Fin 6 => j.1 ≠ j.2)
  have ne (j) (hj : j ∈ E) : j.1 ≠ j.2 := (Finset.mem_filter.mp hj).2
  have hn : E.Nonempty := ⟨(0,1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩⟩
  apply (Set.infinite_range_of_injective inj)
  refine algebraicShapes 1 one_pos Q (fun i => (hq i).1) t E hn P n g
    (fun j hj => (h j (ne j hj)).1) (fun j hj => (h j (ne j hj)).2.1) ne ?_
    (fun i j hj => ((h j (ne j hj)).2.2 i).1) ?_
  · intro i k j hj
    have e : j.1 = j.2 := by simpa [E] using hj
    simp [e]
  · intro i j hj
    simpa only [mass,ite_self,one_mul] using ((h j (ne j hj)).2.2 i).2
end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R9
