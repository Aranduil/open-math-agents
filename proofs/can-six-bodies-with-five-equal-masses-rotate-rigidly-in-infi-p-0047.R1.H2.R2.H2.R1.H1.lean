import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R1

-- Step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5aa1bb9557e14b2f2b305be3b6e4e49094c8222/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R1.lean

/-!
# Local constancy of squared norms in a prescribed family

The labelled squared distances have finite image at fixed radii about body 5.
As in our companion step R1.H2.R2.H2.R1.H2, continuity gives relative local
constancy, now for the whole distance vector. Each body's squared norm then
follows by summing its squared distances with mass weights. In particular,
this applies to the two indicated bodies when body 5 is off centre.

The SixStar argument below is adapted from @EHRobinson's proof of R1.H2.R1.H2
(https://github.com/lefttosolve2/open-math-agents/pull/402779), with the
fixed-speed simplification by @thatoneguy006. Its acknowledgements follow.

Credit. The method of excluding infinite families by a valuation with a pole of one
distance is used in the reduction R1.H3.R2 of this problem by @Magicalliuning, from which the
separation lemma is taken. The normalisation identity is related to R1.H2.R2 by
@jobiweiss, who also proved the finiteness of the angular parameters (step R2.H2.R1.H1).
That statement is proved again here in another way. For equal masses finiteness is known by a
computer-assisted proof (M. Moczurad and P. Zgliczynski, arXiv 1812.07279). No priority is
claimed.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/proofs/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R1.H2.lean
namespace SixStar
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter
noncomputable section

section Bounds

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

-- Here t is inverse distance. Across a strict separation of scales, the
-- z-component of the force is bounded by the smaller z in the valuation.
private lemma crossBound {x y X Y t : K} (hx : v x * v y = 1)
    (hX : v X * v Y = 1) (hlt : v x < v X)
    (ht : t ^ 2 * ((X - x) * (Y - y)) = 1) :
    v (t ^ 3 * (X - x)) ≤ v x := by
  have hy : 0 < v y := by
    by_contra! h
    rw [le_antisymm h zero_le, mul_zero] at hx
    exact zero_ne_one hx
  have hY : v Y < v y := by
    by_contra! he
    exact (mul_lt_mul_of_pos_right hlt hy).not_ge
      ((mul_le_mul_of_nonneg_left he zero_le).trans (hX.le.trans hx.ge))
  have h := congrArg v ht
  rw [map_mul, map_one, map_pow, map_mul, v.map_sub_eq_of_lt_left hlt,
    v.map_sub_eq_of_lt_right hY, ← mul_assoc] at h
  have e := mul_right_cancel₀ hy.ne' (h.trans hx.symm)
  have small : v t ≤ 1 := by
    by_contra! bad
    have le : 1 ≤ v t ^ 2 := one_le_pow₀ bad.le
    exact hlt.not_ge (by simpa only [one_mul, e] using mul_le_mul_of_nonneg_right le (show 0 ≤ v X from zero_le))
  rw [map_mul, map_pow, v.map_sub_eq_of_lt_left hlt, pow_succ', mul_assoc, e]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right small (show 0 ≤ v x from zero_le)

private lemma cancelInside (s : Finset (Fin 5)) (f : Fin 5 → Fin 5 → K)
    (anti : ∀ i j, f i j = -f j i) (two : (2 : K) ≠ 0) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  have e : (∑ i ∈ s, ∑ j ∈ s, f i j) = -(∑ i ∈ s, ∑ j ∈ s, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti j i
  refine (mul_eq_zero.mp (show (2 : K) * (∑ i ∈ s, ∑ j ∈ s, f i j) = 0 from ?_)).resolve_left two
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp e

-- Sum at the smallest scale before estimating, so even unbounded
-- internal forces cancel. The constant b is minus L times the anchor.
private lemma anchorBound (z w : Fin 5 → K) (t : Fin 5 → Fin 5 → K)
    (a : Fin 5 → K) (b : K)
    (nat : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    (hz : ∀ i, v (z i) * v (w i) = 1)
    (hs : ∀ i j, t i j = t j i)
    (ht : ∀ i j, i ≠ j → t i j ^ 2 * ((z j - z i) * (w j - w i)) = 1)
    (ha : ∀ i, v (a i) ≤ 1)
    (hf : ∀ i, ∑ j, t i j ^ 3 * (z j - z i) = a i * z i + b) :
    ∀ i, v b ≤ v (z i) := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => v (z i))
    Finset.univ_nonempty
  let s := Finset.univ.filter fun i => v (z i) = v (z k)
  have hn : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let f := fun i j => t i j ^ 3 * (z j - z i)
  have anti (i j) : f i j = -f j i := by
    dsimp [f]
    rw [hs i j, ← mul_neg, neg_sub]
  have row (i) : (∑ j ∈ s, f i j) + ∑ j ∈ sᶜ, f i j = a i * z i + b :=
    (Finset.sum_add_sum_compl s (f i)).trans (hf i)
  have total : (∑ i ∈ s, ((∑ j ∈ sᶜ, f i j) - a i * z i)) = (s.card : K) * b := by
    have e := Finset.sum_congr (s₁ := s) rfl (fun i _ => row i)
    have two : (2 : K) ≠ 0 := by
      have h := nat 2 (by decide)
      rw [Nat.cast_ofNat] at h
      intro e2
      rw [e2, map_zero] at h
      exact zero_ne_one h
    rw [Finset.sum_add_distrib, cancelInside s f anti two, zero_add,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at e
    rw [Finset.sum_sub_distrib, e, add_sub_cancel_left]
  intro i
  apply le_trans _ (hk i (Finset.mem_univ _))
  rw [← one_mul (v b), ← nat s.card (Finset.card_pos.mpr hn).ne', ← map_mul, ← total]
  apply v.map_sum_le
  intro l hl
  have el : v (z l) = v (z k) := (Finset.mem_filter.mp hl).2
  rw [sub_eq_add_neg]
  apply (v.map_add _ _).trans
  apply max_le
  · apply v.map_sum_le
    intro j hj
    have ne : v (z j) ≠ v (z k) := fun e => (Finset.mem_compl.mp hj)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
    have lt : v (z l) < v (z j) := by rw [el]; exact (hk j (Finset.mem_univ _)).lt_of_ne ne.symm
    exact (crossBound v (hz l) (hz j) lt (ht l j (fun e => by subst j; exact lt_irrefl _ lt))).trans el.le
  · rw [v.map_neg, map_mul, el]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha l) (show 0 ≤ v (z k) from zero_le)

end Bounds

def AtSpeed (μ L : ℝ) (q : Fin 6 → Vec2) : Prop :=
  ∀ i : Fin 6, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -L • q i

private def axis (u : ℂ) : Vec2 →ₗ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + u * (x 1 : ℂ)
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

private lemma axes (x : Vec2) : axis Complex.I x * axis (-Complex.I) x = (↑(‖x‖ ^ 2) : ℂ) := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  rw [hn, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  change ((x 0 : ℂ) + Complex.I * x 1) * ((x 0 : ℂ) + -Complex.I * x 1) = _
  linear_combination -(x 1 : ℂ) ^ 2 * Complex.I_sq

private def spoke (q : Fin 6 → Vec2) (i : Fin 5) := q i.castSucc - q 5

private lemma outer {μ L : ℝ} {q : Fin 6 → Vec2} (h : AtSpeed μ L q)
    (u : ℂ) (i : Fin 5) :
    ∑ j : Fin 5, (↑(‖q j.castSucc - q i.castSucc‖⁻¹) : ℂ) ^ 3 *
      (axis u (spoke q j) - axis u (spoke q i)) =
      (↑(μ * (‖spoke q i‖⁻¹) ^ 3 - L) : ℂ) * axis u (spoke q i) +
        (-↑L) * axis u (q 5) := by
  have g := congrArg (axis u) (h i.castSucc)
  have hm (j : Fin 5) : mass μ j.castSucc = 1 := if_pos j.isLt
  have hl : mass μ 5 = μ := by simp [mass]
  have last : Fin.last 5 = 5 := rfl
  rw [map_sum, Fin.sum_univ_castSucc] at g
  simp only [hm, hl, last, map_smul, Complex.real_smul, div_eq_mul_inv,
    one_mul, ← inv_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, map_sub] at g
  rw [norm_sub_rev (q 5) (q i.castSucc)] at g
  simp only [spoke, map_sub, sub_sub_sub_cancel_right, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination g

private lemma originSquare (j : Fin 6) {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q) :
    ∑ i, mass μ i * ‖q i - q j‖ ^ 2 = 1 + (∑ i, mass μ i) * ‖q j‖ ^ 2 := by
  have h := congrArg (fun x => inner ℝ x (q j)) hq.2.1
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  have row (i : Fin 6) : mass μ i * ‖q i - q j‖ ^ 2 =
      mass μ i * ‖q i‖ ^ 2 + mass μ i * ‖q j‖ ^ 2 - 2 * (mass μ i * inner ℝ (q i) (q j)) := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [row]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq.2.2.1, ← Finset.sum_mul,
    ← Finset.mul_sum, h, mul_zero, sub_zero]

private lemma sameOrigin (j : Fin 6) {μ : ℝ} (hμ : 0 < μ) {q p : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (hp : IsCentralConfig μ p)
    (h : ∀ i, ‖q i - q j‖ ^ 2 = ‖p i - p j‖ ^ 2) :
    ‖q j‖ ^ 2 = ‖p j‖ ^ 2 := by
  have m : 0 < ∑ i, mass μ i := Finset.sum_pos
    (fun i _ => by unfold mass; split <;> positivity) Finset.univ_nonempty
  have e := originSquare j hq
  simp_rw [h] at e
  rw [originSquare j hp] at e
  exact (mul_left_cancel₀ m.ne' (add_left_cancel e)).symm

-- Valuation separation from the reduction R1.H3.R2 of this problem by @Magicalliuning.
private lemma separate {f : ℕ → ℂ} (hf : Function.Injective f) :
    ∃ V : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) ℂ),
      (∀ z : ℂ, Germ.const z ∈ V) ∧
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) f) ∉ V := by
  let U := (hyperfilter ℕ : Filter ℕ)
  let K := Germ U ℂ
  let x : K := Germ.coeRingHom U f
  have hx (z : ℂ) : x ≠ Germ.const z := by
    intro h
    have eq : ∀ᶠ n in U, f n = z := (Germ.coe_eq (f := f) (g := fun _ => z)).mp h
    have ne : ∀ᶠ n in U, f n ≠ z := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton z).preimage hf.injOn
    obtain ⟨_, he, hn⟩ := (eq.and ne).exists
    exact hn he
  let : Algebra ℂ K := ((Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℂ)).toAlgebra
  let A := integralClosure ℂ K
  have out : x ∉ A.toSubring := by
    intro h
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := A)).2 ⟨x,h⟩
    exact hx z (congrArg (fun a : A => (a : K)) hz.symm)
  have : IsIntegrallyClosedIn A.toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn A K)
  obtain ⟨V,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact ⟨V, fun z => hv (A.algebraMap_mem z), hn⟩


private abbrev ExtC := Germ (hyperfilter ℕ : Filter ℕ) ℂ

private def liftC : (ℕ → ℂ) →+* ExtC := Germ.coeRingHom _
private def scal : ℂ →+* ExtC := liftC.comp (Pi.constRingHom ℕ ℂ)

private def Z (q : ℕ → Fin 6 → Vec2) (u : ℂ) (i : Fin 5) : ℕ → ℂ :=
  fun n => axis u (spoke (q n) i)

private def B (q : ℕ → Fin 6 → Vec2) (u : ℂ) : ℕ → ℂ :=
  fun n => axis u (q n 5)

private def T (q : ℕ → Fin 6 → Vec2) (i j : Fin 5) : ℕ → ℂ :=
  fun n => ↑(‖q n j.castSucc - q n i.castSucc‖⁻¹)

private lemma prodAxes (p : Fin 6 → Vec2) (i j : Fin 5) :
    (axis Complex.I (spoke p j) - axis Complex.I (spoke p i)) *
    (axis (-Complex.I) (spoke p j) - axis (-Complex.I) (spoke p i)) =
      (↑(‖p j.castSucc - p i.castSucc‖ ^ 2) : ℂ) := by
  rw [← map_sub, ← map_sub, axes, spoke, spoke, sub_sub_sub_cancel_right]

private lemma normLift (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, Function.Injective (q n))
    (i j : Fin 5) (hne : i ≠ j) :
    liftC (T q i j) ^ 2 * ((liftC (Z q Complex.I j) - liftC (Z q Complex.I i)) *
      (liftC (Z q (-Complex.I) j) - liftC (Z q (-Complex.I) i))) = 1 := by
  have h : T q i j ^ 2 * ((Z q Complex.I j - Z q Complex.I i) *
      (Z q (-Complex.I) j - Z q (-Complex.I) i)) = 1 := by
    funext n
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      ((hq n).ne (Fin.castSucc_injective _ |>.ne hne.symm)))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, T, Z, prodAxes]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hn), Complex.ofReal_one]
  simpa only [map_mul, map_sub, map_pow, map_one] using congrArg liftC h

private lemma forceLift {μ L : ℝ} (q : ℕ → Fin 6 → Vec2) (hf : ∀ n, AtSpeed μ L (q n))
    (hr : ∀ n (i : Fin 5), ‖spoke (q n) i‖ = ‖spoke (q 0) i‖)
    (u : ℂ) (i : Fin 5) :
    ∑ j : Fin 5, liftC (T q i j) ^ 3 * (liftC (Z q u j) - liftC (Z q u i)) =
      scal (↑(μ * (‖spoke (q 0) i‖⁻¹) ^ 3 - L)) * liftC (Z q u i) +
        scal (-↑L) * liftC (B q u) := by
  let c := Pi.constRingHom ℕ ℂ
  have e : ∑ j : Fin 5, T q i j ^ 3 * (Z q u j - Z q u i) =
      c (↑(μ * (‖spoke (q 0) i‖⁻¹) ^ 3 - L)) * Z q u i + c (-↑L) * B q u := by
    funext n
    have g := outer (hf n) u i
    rw [hr n] at g
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.add_apply, T, Z, B]
    exact g
  have eq := congrArg liftC e
  simp only [map_sum, map_mul, map_pow, map_sub, map_add] at eq
  exact eq

-- When the anchor has nonzero fixed squared norm, both bounds are sharp.
private lemma chordBound {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (x y : Fin 5 → K) {b c : K}
    (hc : v b * v c = 1) (h : ∀ i, v (x i) * v (y i) = 1)
    (hx : ∀ i, v b ≤ v (x i)) (hy : ∀ i, v c ≤ v (y i)) (i j : Fin 5) :
    v ((x j - x i) * (y j - y i)) ≤ 1 := by
  have eq (k) : v (x k) = v b ∧ v (y k) = v c := by
    have pb : 0 < v b := by
      by_contra! bad
      rw [le_antisymm bad zero_le, zero_mul] at hc
      exact zero_ne_one hc
    have pc : 0 < v c := by
      by_contra! bad
      rw [le_antisymm bad zero_le, mul_zero] at hc
      exact zero_ne_one hc
    constructor
    · apply le_antisymm _ (hx k)
      apply le_of_mul_le_mul_right _ pc
      exact (mul_le_mul_of_nonneg_left (hy k) zero_le).trans ((h k).le.trans hc.ge)
    · apply le_antisymm _ (hy k)
      apply le_of_mul_le_mul_left _ pb
      exact (mul_le_mul_of_nonneg_right (hx k) zero_le).trans ((h k).le.trans hc.ge)
  rw [map_mul, ← hc]
  apply mul_le_mul' _ _
  · rw [sub_eq_add_neg]
    exact (v.map_add _ _).trans (max_le (eq j).1.le (by rw [v.map_neg, (eq i).1]))
  · rw [sub_eq_add_neg]
    exact (v.map_add _ _).trans (max_le (eq j).2.le (by rw [v.map_neg, (eq i).2]))

private lemma noPole {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (q n))
    (hf : ∀ n, AtSpeed μ L (q n)) (h0 : q 0 5 ≠ 0)
    (hr : ∀ n i, ‖q n i - q n 5‖ ^ 2 = ‖q 0 i - q 0 5‖ ^ 2)
    (i j : Fin 5) (hinj : Function.Injective
      (fun n => ‖q n j.castSucc - q n i.castSucc‖ ^ 2)) : False := by
  let f : ℕ → ℂ := fun n => ↑(‖q n j.castSucc - q n i.castSucc‖ ^ 2)
  obtain ⟨V, hv, out⟩ := separate (show Function.Injective f from
    Complex.ofReal_injective.comp hinj)
  let v := V.valuation
  have small (z : ℂ) : v (scal z) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv z)
  have unit (z : ℂ) (hz : z ≠ 0) : v (scal z) = 1 := by
    apply le_antisymm (small _)
    have h := mul_le_mul_of_nonneg_left (small z⁻¹) (show 0 ≤ v (scal z) from zero_le)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one, mul_one] at h
    exact h
  have nat (k : ℕ) (hk : k ≠ 0) : v (k : ExtC) = 1 := by
    simpa only [map_natCast] using unit (k : ℂ) (Nat.cast_ne_zero.mpr hk)
  let x := fun u k => liftC (Z q u k)
  let b := fun u => scal (-↑L) * liftC (B q u)
  have r (n : ℕ) (k : Fin 5) : ‖spoke (q n) k‖ = ‖spoke (q 0) k‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (hr n k.castSucc)
  have hw (k : Fin 5) : v (x Complex.I k) * v (x (-Complex.I) k) = 1 := by
    have ne : k.castSucc ≠ (5 : Fin 6) := fun e => k.isLt.ne (congrArg Fin.val e)
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hq 0).1.ne ne))
    have e : Z q Complex.I k * Z q (-Complex.I) k =
        Pi.constRingHom ℕ ℂ (↑(‖spoke (q 0) k‖ ^ 2)) := by
      funext n
      simp only [Pi.mul_apply, Z, axes, r]
      rfl
    dsimp only [x]
    rw [← map_mul, ← map_mul, e]
    exact unit _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hn))
  have hb : v (b Complex.I) * v (b (-Complex.I)) = 1 := by
    have e : B q Complex.I * B q (-Complex.I) = Pi.constRingHom ℕ ℂ (↑(‖q 0 5‖ ^ 2)) := by
      funext n
      simp only [Pi.mul_apply, B, axes, sameOrigin 5 hμ (hq n) (hq 0) (hr n)]
      rfl
    dsimp only [b]
    rw [map_mul, map_mul, unit _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hL.ne')),
      one_mul, one_mul, ← map_mul, ← map_mul, e]
    exact unit _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h0)))
  let t := fun a d => liftC (T q a d)
  have symm (a d) : t a d = t d a := by
    apply congrArg liftC
    funext n
    simp only [T, norm_sub_rev (q n d.castSucc) (q n a.castSucc)]
  have he := normLift q (fun n => (hq n).1)
  have bound (u w : ℂ) (h : ∀ a, v (x u a) * v (x w a) = 1)
      (hd : ∀ a d, a ≠ d → t a d ^ 2 *
        ((x u d - x u a) * (x w d - x w a)) = 1) :
      ∀ a, v (b u) ≤ v (x u a) :=
    anchorBound v _ _ _ _ _ nat h symm hd (fun _ => small _) (forceLift q hf r u)
  have bx := bound _ _ hw he
  have by' := bound (-Complex.I) Complex.I (fun a => (mul_comm _ _).trans (hw a))
    (fun a d had => by rw [mul_comm (_ - _) (_ - _)]; exact he a d had)
  have e : f = (Z q Complex.I j - Z q Complex.I i) * (Z q (-Complex.I) j - Z q (-Complex.I) i) :=
    funext fun n => (prodAxes (q n) i j).symm
  apply out
  apply (V.valuation_le_one_iff _).mp
  change v (liftC f) ≤ 1
  rw [e, map_mul liftC, map_sub, map_sub]
  exact chordBound v _ _ hb hw bx by' i j

def starRadii (q : Fin 6 → Vec2) (i : Fin 6) : ℝ := ‖q i - q 5‖ ^ 2

def Fibres : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ r : Fin 6 → ℝ,
    (squaredDistanceVector '' {q | IsCentralConfig μ q ∧
      ∀ i, ‖q i - q 5‖ ^ 2 = r i}).Finite

end
end SixStar


namespace SixStar.PB
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open TrivSqZeroExt
noncomputable section

variable {F K : Type} [Field F] [Field K]

-- A first-order perturbation of the base ring extends to K if the
-- extension is formally smooth. Use the perturbation for the algebra
-- structure on the dual numbers, keeping the usual one on K.
private lemma extendDual {R : Type} [CommRing R] [Algebra R K]
    [Algebra.FormallySmooth R K] (p : R →+* TrivSqZeroExt K K)
    (hp : ∀ a, (p a).fst = algebraMap R K a) :
    ∃ f : K →+* TrivSqZeroExt K K, (∀ z, (f z).fst = z) ∧
      ∀ a, f (algebraMap R K a) = p a := by
  let : Algebra R (TrivSqZeroExt K K) := p.toAlgebra
  let g : TrivSqZeroExt K K →ₐ[R] K :=
    { (fstHom K K K).toRingHom with commutes' := hp }
  have hs : Function.Surjective g := fun z => ⟨inl z, rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq K K⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g hs hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) g hs hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma smoothBasis [Algebra F K] [CharZero K] {ι : Type} {v : ι → K}
    (h : IsTranscendenceBasis F v) :
    Algebra.FormallySmooth (Algebra.adjoin F (Set.range v)) K := by
  let E := IntermediateField.adjoin F (Set.range v)
  have : Algebra.IsAlgebraic E K := h.isAlgebraic_field
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have : Algebra.FormallySmooth (Algebra.adjoin F (Set.range v)) E :=
    .of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp _ E _

-- Give every basis element derivative one. We will only use the
-- derivative of the specified element.
private lemma moveBasis [Algebra F K] [CharZero K] {ι : Type} {v : ι → K}
    (h : IsTranscendenceBasis F v) :
    ∃ f : K →+* TrivSqZeroExt K K, (∀ z, (f z).fst = z) ∧
      (∀ a : F, (f (algebraMap F K a)).snd = 0) ∧ ∀ i, (f (v i)).snd = 1 := by
  let R := Algebra.adjoin F (Set.range v)
  let w : ι → TrivSqZeroExt K K := fun i => (v i, 1)
  let p : R →ₐ[F] TrivSqZeroExt K K := (MvPolynomial.aeval w).comp h.1.repr
  have hp (a : R) : (p a).fst = algebraMap R K a := by
    change fstHom F K K (MvPolynomial.aeval w (h.1.repr a)) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact h.1.aeval_repr a
  have : Algebra.FormallySmooth R K := smoothBasis h
  obtain ⟨f,hf,he⟩ := extendDual p.toRingHom hp
  refine ⟨f,hf,?_,?_⟩
  · intro a
    have e : f (algebraMap F K a) = p (algebraMap F R a) := he (algebraMap F R a)
    exact congrArg TrivSqZeroExt.snd (e.trans (p.commutes a))
  · intro i
    have e := he (h.1.aevalEquiv (MvPolynomial.X i))
    change f (MvPolynomial.aeval v (MvPolynomial.X i)) =
      MvPolynomial.aeval w (h.1.aevalEquiv.symm (h.1.aevalEquiv (MvPolynomial.X i))) at e
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at e
    exact congrArg TrivSqZeroExt.snd e

theorem vary [Algebra F K] [CharZero K] {x : K} (hx : Transcendental F x) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      (∀ c : F, D (algebraMap F K c) = 0) ∧ D x = 1 := by
  have hi : AlgebraicIndepOn F id {x} :=
    (algebraicIndependent_singleton_iff (R := F) (x := fun i : ({x} : Set K) => (i : K))
      ⟨x,rfl⟩).mpr hx
  obtain ⟨s,hs,h⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨f,hf,hc,hv⟩ := moveBasis h
  refine ⟨(sndHom K K).toAddMonoidHom.comp f.toAddMonoidHom, ?_, hc, hv ⟨x,hs rfl⟩⟩
  intro a b
  change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
  rw [map_mul, snd_mul, hf, hf]
  exact congrArg (a * (f b).snd + ·) (mul_comm (f a).snd b)

end

noncomputable section

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

-- Test the equations against arbitrary coordinate vectors (u,v).
-- Both orientations appear, so no division by two is needed.
private lemma test (m x y : ι → K) (d : ι → ι → K) (L : K)
    (sym : ∀ i j, d i j = d j i)
    (fx : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (x j - x i) = -L * x i)
    (fy : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (y j - y i) = -L * y i)
    (u v : ι → K) :
    ∑ i, ∑ j, m i * m j * (d i j)⁻¹ ^ 3 *
      ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) =
      2 * L * ∑ i, m i * (x i * u i + y i * v i) := by
  let A := fun i j => -m i * (m j * (d i j)⁻¹ ^ 3 * (x j - x i) * u i +
    m j * (d i j)⁻¹ ^ 3 * (y j - y i) * v i)
  have row (i) : ∑ j, A i j = L * (m i * (x i * u i + y i * v i)) := by
    dsimp only [A]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      fx, fy]
    ring
  calc
    _ = ∑ i, ∑ j, (A i j + A j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [A]
      rw [sym j i]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => A j i), ← two_mul]
      simp_rw [row]
      rw [← Finset.mul_sum, mul_assoc]

variable (D : K →+ K) (prod : ∀ a b, D (a * b) = a * D b + b * D a)

include prod in
private lemma derivOne : D 1 = 0 := by
  have e := prod 1 1
  simp only [one_mul] at e
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [add_zero]; exact e.symm)

variable [CharZero K]

include prod in
private lemma reciprocal (x y d : K) (hd : d ^ 2 = x ^ 2 + y ^ 2) :
    D d⁻¹ = -d⁻¹ ^ 3 * (x * D x + y * D y) := by
  by_cases h : d = 0
  · simp [h]
  have h1 := derivOne D prod
  have e := congrArg D hd
  simp only [sq, map_add, prod] at e
  have h2 : d * D d = x * D x + y * D y := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination e
  have h3 := prod d d⁻¹
  rw [mul_inv_cancel₀ h, h1] at h3
  apply mul_left_cancel₀ h
  rw [← h2, eq_neg_of_add_eq_zero_left h3.symm]
  field_simp

-- The derivative of the inertia vanishes, so the derivative of the
-- potential vanishes by the same test identity that gives the virial.
include prod in
theorem stationary (m x y : ι → K) (d : ι → ι → K) (L : K)
    (dm : ∀ i, D (m i) = 0)
    (inertia : ∑ i, m i * (x i ^ 2 + y i ^ 2) = 1)
    (sym : ∀ i j, d i j = d j i)
    (dist : ∀ i j, d i j ^ 2 = (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (fx : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (x j - x i) = -L * x i)
    (fy : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (y j - y i) = -L * y i) :
    D L = 0 := by
  have weight (i) (a : K) : D (m i * a) = m i * D a := by rw [prod, dm, mul_zero, add_zero]
  have one := derivOne D prod
  have tangent : ∑ i, m i * (x i * D (x i) + y i * D (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [mul_zero, ← one, ← inertia, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight, map_add, sq, sq, prod, prod]
    ring
  have virial : ∑ i, ∑ j, m i * m j * (d i j)⁻¹ = 2 * L := by
    have e := test m x y d L sym fx fy x y
    simp only [← sq, inertia, mul_one] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← dist]
    by_cases h : d i j = 0
    · simp [h]
    field_simp
  have e := test m x y d L sym fx fy (D ∘ x) (D ∘ y)
  simp only [Function.comp_apply, tangent, mul_zero] at e
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [mul_zero, two_mul, ← map_add, ← two_mul, ← virial, ← neg_zero, ← e]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, weight, weight, reciprocal D prod _ _ _ (dist i j), map_sub, map_sub]
  ring

end

open Filter
noncomputable section
abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev K := Germ U ℝ
def liftR : (ℕ → ℝ) →+* K := Germ.coeRingHom U
def constantR : ℝ →+* K := liftR.comp (Pi.constRingHom ℕ ℝ)

-- In an injective sequence, any nonzero polynomial vanishes at
-- only finitely many terms. Its value at the germ cannot be zero.
theorem moveParameter {L : ℕ → ℝ} (hi : Function.Injective L) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      (∀ c, D (constantR c) = 0) ∧ D (liftR L) = 1 := by
  let : Algebra ℝ K := constantR.toAlgebra
  have : CharZero K := charZero_of_injective_ringHom constantR.injective
  let j : (ℕ → ℝ) →ₐ[ℝ] K := { liftR with commutes' := fun _ => rfl }
  have ht : Transcendental ℝ (j L) := by
    rintro ⟨p,hp,he⟩
    rw [Polynomial.aeval_algHom_apply] at he
    have hz : ∀ᶠ n in U, p.IsRoot (L n) := by
      have e : ∀ᶠ n in U, Polynomial.aeval L p n = 0 :=
        (Germ.coe_eq (f := Polynomial.aeval L p) (g := fun _ => 0)).mp he
      exact e.mono fun n hn => by rw [Polynomial.aeval_fn_apply] at hn; exact hn
    have hn : ∀ᶠ n in U, ¬ p.IsRoot (L n) := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [not_not]
      exact (Polynomial.finite_setOfPred_isRoot hp).preimage hi.injOn
    exact (hz.and hn).exists.elim fun _ h => h.2 h.1
  exact vary ht

end
end SixStar.PB

namespace SixStar
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter
noncomputable section


namespace PB
private lemma square (z : Vec2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

private lemma coordinate {μ L : ℝ} {q : Fin 6 → Vec2} (h : AtSpeed μ L q)
    (k : Fin 2) (i : Fin 6) :
    ∑ j, mass μ j * ‖q j - q i‖⁻¹ ^ 3 * (q j k - q i k) = -L * q i k := by
  have e := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) k) (h i)
  simp only [map_sum, map_smul, map_sub, smul_eq_mul, div_eq_mul_inv, ← inv_pow] at e
  exact e

private lemma noSequence {μ : ℝ} {L : ℕ → ℝ} (hi : Function.Injective L)
    (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (q n))
    (hf : ∀ n, AtSpeed μ (L n) (q n)) : False := by
  have : CharZero K := charZero_of_injective_ringHom constantR.injective
  obtain ⟨D,prod,dc,dl⟩ := moveParameter hi
  let m := fun i => Pi.constRingHom ℕ ℝ (mass μ i)
  let x := fun (k : Fin 2) (i : Fin 6) (n : ℕ) => q n i k
  let d := fun (i j : Fin 6) (n : ℕ) => ‖q n j - q n i‖
  have inertia : ∑ i, m i * (x 0 i ^ 2 + x 1 i ^ 2) = 1 := by
    funext n
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply]
    have e := (hq n).2.2.1
    simp_rw [square] at e
    exact e
  have sym (i j) : d i j = d j i := funext fun _ => norm_sub_rev _ _
  have dist (i j) : d i j ^ 2 = (x 0 j - x 0 i) ^ 2 + (x 1 j - x 1 i) ^ 2 := by
    funext n
    exact square (q n j - q n i)
  have force (k : Fin 2) (i : Fin 6) :
      ∑ j, liftR (m j) * (liftR (d i j))⁻¹ ^ 3 *
        (liftR (x k j) - liftR (x k i)) = -liftR L * liftR (x k i) := by
    have e : ∑ j, m j * (d i j)⁻¹ ^ 3 * (x k j - x k i) = -L * x k i := by
      funext n
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply,
        Pi.sub_apply, Pi.neg_apply]
      exact coordinate (hf n) k i
    have g := congrArg liftR e
    simp only [map_sum, map_mul, map_pow, map_sub, map_neg] at g
    exact g
  have h := stationary D prod (fun i => liftR (m i)) (fun i => liftR (x 0 i))
    (fun i => liftR (x 1 i)) (fun i j => liftR (d i j)) (liftR L)
    (fun i => dc (mass μ i))
    (by simpa only [map_sum, map_mul, map_pow, map_add, map_one] using congrArg liftR inertia)
    (fun i j => congrArg liftR (sym i j))
    (fun i j => by simpa only [map_pow, map_add, map_sub] using congrArg liftR (dist i j))
    (force 0) (force 1)
  exact zero_ne_one (h.symm.trans dl)

private lemma finiteParameters (μ : ℝ) :
    {L : ℝ | ∃ q, IsCentralConfig μ q ∧ AtSpeed μ L q}.Finite := by
  by_contra h
  let g := Set.Infinite.natEmbedding _ h
  choose q hq hf using fun n => (g n).property
  exact noSequence (L := fun n => (g n).val) (Subtype.val_injective.comp g.injective) q hq hf

end PB


end
end SixStar

namespace SixStar
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

-- At fixed speed the two complex axes satisfy these equations over the
-- field of germs. The proof first treats an arbitrary valued field.
def weight (s : ℝ) : ℝ := (s⁻¹) ^ 3

structure System {K : Type} [Field K] (C : ℝ →+* K) (μ L : ℝ)
    (r : Fin 5 → ℝ) (t : Fin 5 → Fin 5 → K) (x y : Fin 5 → K) : Prop where
  pos : ∀ i, 0 < r i
  prod : ∀ i, x i * y i = C (r i ^ 2)
  symm : ∀ i j, t i j = t j i
  chord : ∀ i j, i ≠ j → t i j ^ 2 * ((x j - x i) * (y j - y i)) = 1
  sx : ∑ i, x i = 0
  sy : ∑ i, y i = 0
  wx : ∑ i, C (weight (r i)) * x i = 0
  wy : ∑ i, C (weight (r i)) * y i = 0
  fx : ∀ i, ∑ j, t i j ^ 3 * (x j - x i) = C (μ * weight (r i) - L) * x i
  fy : ∀ i, ∑ j, t i j ^ 3 * (y j - y i) = C (μ * weight (r i) - L) * y i

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {r : Fin 5 → ℝ} {t : Fin 5 → Fin 5 → K} {x y : Fin 5 → K}

def Trivial (v : Valuation K Γ) (C : ℝ →+* K) : Prop :=
  ∀ a : ℝ, a ≠ 0 → v (C a) = 1

lemma Trivial.le (h : Trivial v C) (a : ℝ) : v (C a) ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  exact (h a ha).le

lemma Trivial.small {g : Γ} (h : Trivial v C) (a : ℝ) {u : K} (hu : v u < g) :
    v (C a * u) < g := by
  rw [map_mul]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (h.le a) zero_le).trans
    (one_mul _).le) hu

lemma Trivial.eq (h : Trivial v C) {a b : ℝ} (hab : v (C a - C b) < 1) : a = b := by
  rw [← map_sub] at hab
  exact sub_eq_zero.mp (Classical.byContradiction fun ne => hab.ne (h _ ne))

lemma sum5 {M : Type} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + (f 3 + f 4) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  simp only [add_assoc]

lemma System.flip (h : System C μ L r t x y) : System C μ L r t y x := by
  refine ⟨h.pos, fun i => (mul_comm _ _).trans (h.prod i), h.symm, ?_,
    h.sy, h.sx, h.wy, h.wx, h.fy, h.fx⟩
  intro i j hij
  rw [mul_comm (_ - _) (_ - _)]
  exact h.chord i j hij

lemma System.permute (h : System C μ L r t x y) (e : Equiv.Perm (Fin 5)) :
    System C μ L (r ∘ e) (fun i j => t (e i) (e j)) (x ∘ e) (y ∘ e) := by
  refine ⟨fun i => h.pos _, fun i => h.prod _, fun i j => h.symm _ _,
    fun i j hij => h.chord _ _ (e.injective.ne hij),
    (Equiv.sum_comp e x).trans h.sx, (Equiv.sum_comp e y).trans h.sy,
    (Equiv.sum_comp e (fun i => C (weight (r i)) * x i)).trans h.wx,
    (Equiv.sum_comp e (fun i => C (weight (r i)) * y i)).trans h.wy, ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp e (fun j => t (e i) j ^ 3 * (x j - x (e i)))).trans (h.fx _)
  · intro i
    exact (Equiv.sum_comp e (fun j => t (e i) j ^ 3 * (y j - y (e i)))).trans (h.fy _)

lemma System.unit (h : System C μ L r t x y) (hc : Trivial v C) (i) :
    v (x i) * v (y i) = 1 := by
  rw [← map_mul, h.prod, hc _ (pow_ne_zero _ (h.pos _).ne')]

lemma valPos {a b : Γ} (h : a * b = 1) : 0 < a := by
  refine lt_of_le_of_ne zero_le ?_
  intro e
  rw [← e, zero_mul] at h
  exact zero_ne_one h

lemma opposite {a b c d : Γ} (h : a * b = 1) (k : c * d = 1) (ha : a ≤ c) :
    d ≤ b := by
  apply le_of_mul_le_mul_left _ (valPos h)
  exact (mul_le_mul_of_nonneg_right ha zero_le).trans (k.le.trans h.ge)

lemma oppositeLt {a b c d : Γ} (h : a * b = 1) (k : c * d = 1) (ha : a < c) :
    d < b := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a from zero_le)
  exact (mul_lt_mul_of_pos_right ha (valPos ((mul_comm _ _).trans k))).trans_eq
    (k.trans h.symm)

structure Split (v : Valuation K Γ) (x : Fin 5 → K) : Prop where
  lo : v (x 0) ≤ v (x 1)
  mid : v (x 1) ≤ v (x 2)
  gap : v (x 2) < v (x 3)
  hi : v (x 3) = v (x 4)

lemma splitOfSorted (v : Valuation K Γ) (x : Fin 5 → K)
    (hs : ∑ i, x i = 0) (hm : Monotone (v ∘ x)) (hg : v (x 2) < v (x 4)) :
    Split v x := by
  have h₀ : v (x 0) ≤ v (x 1) := hm (by decide : (0 : Fin 5) ≤ 1)
  have h₁ : v (x 1) ≤ v (x 2) := hm (by decide : (1 : Fin 5) ≤ 2)
  have e : v (x 3) = v (x 4) := by
    rw [sum5] at hs
    have h' : v (x 3 + x 4) < v (x 4) := by
      rw [eq_neg_of_add_eq_zero_right hs, v.map_neg]
      exact v.map_add_lt (v.map_add_lt ((h₀.trans h₁).trans_lt hg) (h₁.trans_lt hg)) hg
    by_contra! bad
    have lt : v (x 3) < v (x 4) :=
      lt_of_le_of_ne (hm (by decide : (3 : Fin 5) ≤ 4)) bad
    exact h'.ne (v.map_add_eq_of_lt_right lt)
  exact ⟨h₀,h₁,hg.trans_eq e.symm,e⟩

-- Sort the five valuations. If the median is already maximal, swap
-- axes and reverse the order. A pole rules out all five being equal.
lemma arrange (h : System C μ L r t x y) (hc : Trivial v C)
    (i j : Fin 5) (pole : 1 < v ((x j - x i) * (y j - y i))) :
    ∃ (e : Equiv.Perm (Fin 5)) (z w : Fin 5 → K),
      System C μ L (r ∘ e) (fun a b => t (e a) (e b)) z w ∧ Split v z := by
  let e := Tuple.sort (v ∘ x)
  have hm : Monotone (v ∘ (x ∘ e)) := Tuple.monotone_sort (v ∘ x)
  by_cases g : v (x (e 2)) < v (x (e 4))
  · exact ⟨e, _, _, h.permute e, splitOfSorted v _ (h.permute e).sx hm g⟩
  have gap : v (x (e 0)) < v (x (e 2)) := by
    by_contra! he
    have same (k) : v (x k) = v (x (e 0)) := by
      obtain ⟨l,rfl⟩ := e.surjective k
      exact le_antisymm ((show v (x (e l)) ≤ v (x (e 4)) from hm (by omega : l ≤ 4)).trans
        ((le_of_not_gt g).trans he)) (hm (by omega : (0 : Fin 5) ≤ l))
    apply pole.not_ge
    rw [map_mul, ← h.unit hc 0]
    exact mul_le_mul' (v.map_sub_le ((same j).trans (same 0).symm).le
      ((same i).trans (same 0).symm).le) (v.map_sub_le
      (opposite (h.unit hc 0) (h.unit hc j) ((same 0).trans (same j).symm).le)
      (opposite (h.unit hc 0) (h.unit hc i) ((same 0).trans (same i).symm).le))
  let d := Fin.revPerm.trans e
  have hy : Monotone (v ∘ (y ∘ d)) := by
    intro a b hab
    exact opposite (h.unit hc (d b)) (h.unit hc (d a)) (hm (Fin.rev_le_rev.mpr hab))
  exact ⟨d, _, _, h.flip.permute d, splitOfSorted v _ (h.flip.permute d).sx hy
    (oppositeLt (h.unit hc (e 0)) (h.unit hc (e 2)) gap)⟩

-- Strict version of the cross estimate, for both endpoints.
lemma across {u w U W t : K} (hu : v u * v w = 1) (hU : v U * v W = 1)
    (hlt : v u < v U) (ht : t ^ 2 * ((U - u) * (W - w)) = 1) :
    v t < 1 ∧ v (t ^ 3 * (U - u)) < v u := by
  have hw := oppositeLt hu hU hlt
  have h := congrArg v ht
  rw [map_mul, map_one, map_pow, map_mul, v.map_sub_eq_of_lt_left hlt,
    v.map_sub_eq_of_lt_right hw, ← mul_assoc] at h
  have e := mul_right_cancel₀ (valPos ((mul_comm _ _).trans hu)).ne' (h.trans hu.symm)
  have small : v t < 1 := by
    by_contra! bad
    have le : 1 ≤ v t ^ 2 := one_le_pow₀ bad
    exact hlt.not_ge (by simpa only [one_mul, e] using
      mul_le_mul_of_nonneg_right le (show 0 ≤ v U from zero_le))
  refine ⟨small, ?_⟩
  rw [map_mul, map_pow, v.map_sub_eq_of_lt_left hlt, pow_succ', mul_assoc, e]
  simpa only [one_mul] using mul_lt_mul_of_pos_right small (valPos hu)

lemma pairSmall (h : System C μ L r t x y) (s : Split v x) :
    v (x 3 + x 4) < v (x 3) := by
  have e := h.sx
  rw [sum5] at e
  rw [eq_neg_of_add_eq_zero_right e, v.map_neg]
  exact v.map_add_lt (v.map_add_lt ((s.lo.trans s.mid).trans_lt s.gap)
    (s.mid.trans_lt s.gap)) s.gap

lemma weightInj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : weight a = weight b) :
    a = b :=
  inv_injective ((pow_left_inj₀ (inv_pos.mpr ha).le
    (inv_pos.mpr hb).le (by decide : 3 ≠ 0)).mp e)

lemma pairEqual (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x) :
    r 3 = r 4 := by
  have p : v (C (weight (r 3)) * x 3 + C (weight (r 4)) * x 4) < v (x 3) := by
    have e := h.wx
    rw [sum5] at e
    rw [eq_neg_of_add_eq_zero_right e, v.map_neg]
    exact v.map_add_lt (v.map_add_lt (hc.small _ ((s.lo.trans s.mid).trans_lt s.gap))
      (hc.small _ (s.mid.trans_lt s.gap))) (hc.small _ s.gap)
  have e : weight (r 3) = weight (r 4) := by
    have g := v.map_sub_lt p (hc.small (weight (r 4)) (pairSmall h s))
    rw [mul_add, add_sub_add_right_eq_sub, ← sub_mul, ← map_sub, map_mul] at g
    by_contra bad
    rw [hc _ (sub_ne_zero.mpr bad), one_mul] at g
    exact lt_irrefl _ g
  exact weightInj (h.pos 3) (h.pos 4) e

lemma pairSquare (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) :
    v ((x 4 - x 3) * (y 4 - y 3) - C ((2 * r 3) ^ 2)) < 1 := by
  have e : (x 4 - x 3) * (y 4 - y 3) - C ((2 * r 3) ^ 2) =
      -((x 3 + x 4) * (y 3 + y 4)) := by
    have p := h.prod 4
    rw [← hr] at p
    rw [mul_pow, map_mul, map_pow C 2, map_ofNat]
    linear_combination 2 * h.prod 3 + 2 * p
  rw [e, v.map_neg, map_mul, ← h.unit hc 3]
  have hy := opposite (h.unit hc 3) (h.unit hc 4) s.hi.le
  exact (mul_le_mul_of_nonneg_left (v.map_add_le le_rfl hy) zero_le).trans_lt
    (mul_lt_mul_of_pos_right (pairSmall h s) (valPos (h.flip.unit hc 3)))

lemma inverseUnit {u D : K} {H : ℝ} (hc : Trivial v C) (hH : 0 < H)
    (hd : v (D - C (H ^ 2)) < 1) (hu : u ^ 2 * D = 1) : v u = 1 := by
  have e := hc _ (pow_ne_zero 2 hH.ne')
  have d := v.map_eq_of_sub_lt (hd.trans_eq e.symm)
  have p := congrArg v hu
  rw [map_mul, map_pow, d, e, mul_one, map_one] at p
  exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (p.trans (one_pow _).symm)

lemma external (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (j : Fin 5) (hj : v (x 3) ≤ v (x j)) :
    v (t j 0 ^ 3 * (x 0 - x j) + t j 1 ^ 3 * (x 1 - x j) +
      t j 2 ^ 3 * (x 2 - x j)) < v (x 2) := by
  have term (i : Fin 5) (hi : v (x i) ≤ v (x 2)) :
      v (t j i ^ 3 * (x i - x j)) < v (x 2) := by
    have l := hi.trans_lt (s.gap.trans_le hj)
    have ne : i ≠ j := fun e => l.ne (congrArg (v ∘ x) e)
    have p := (across (h.unit hc i) (h.unit hc j) l (h.chord i j ne)).2
    rw [h.symm j i, map_mul, v.map_sub_swap]
    rw [← map_mul]
    exact p.trans_le hi
  exact v.map_add_lt (v.map_add_lt (term 0 (s.lo.trans s.mid)) (term 1 s.mid)) (term 2 le_rfl)

-- The pair interaction has full size, so its coefficient cannot vanish.
lemma coeffNe (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : μ * weight (r 3) - L ≠ 0 := by
  have hu := inverseUnit hc (mul_pos (by norm_num : (0 : ℝ) < 2) (h.pos 3))
    (pairSquare h hc s hr) (h.chord 3 4 (by decide))
  have two : v (2 : K) = 1 := by
    simpa only [map_ofNat] using hc 2 (by norm_num)
  have hd : v (x 4 - x 3) = v (x 3) := by
    have g : v (2 * x 3) = v (x 3) := by rw [map_mul, two, one_mul]
    rw [show x 4 - x 3 = (x 3 + x 4) - 2 * x 3 by ring,
      v.map_sub_eq_of_lt_right ((pairSmall h s).trans_eq g.symm), g]
  intro bad
  have f := h.fx 3
  rw [sum5, bad, map_zero, zero_mul, sub_self, mul_zero, zero_add] at f
  have p := external h hc s 3 le_rfl
  rw [eq_neg_of_add_eq_zero_left f, v.map_neg, map_mul, map_pow, hu,
    one_pow, one_mul, hd] at p
  exact s.gap.not_ge p.le

-- Sum the pair equations before estimating. Their internal force
-- cancels, and the centre of mass gives the complementary sum.
lemma sumSmall (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : v (x 0 + x 1 + x 2) < v (x 2) := by
  have a := h.fx 3
  have b := h.fx 4
  rw [sum5, sub_self, mul_zero, zero_add] at a
  rw [sum5, ← hr, sub_self, mul_zero, add_zero, h.symm 4 3,
    ← neg_sub (x 4) (x 3), mul_neg] at b
  have p := v.map_add_lt (external h hc s 3 le_rfl) (external h hc s 4 s.hi.le)
  rw [eq_sub_of_add_eq a, eq_sub_of_add_eq b, sub_neg_eq_add,
    sub_add_add_cancel, ← mul_add, map_mul, hc _ (coeffNe h hc s hr), one_mul] at p
  have z := h.sx
  rw [sum5] at z
  rw [eq_neg_of_add_eq_zero_left z, v.map_neg]
  exact p

structure Balanced (v : Valuation K Γ) (x : Fin 5 → K) : Prop where
  first : v (x 0) = v (x 1)
  second : v (x 1) = v (x 2)
  small : v (x 0 + x 1 + x 2) < v (x 2)

lemma balance (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : Balanced v x ∧ Balanced v y := by
  have px := sumSmall h hc s hr
  have py : v (y 0 + y 1 + y 2) < v (y 2) := by
    have z := h.sy
    rw [sum5] at z
    rw [eq_neg_of_add_eq_zero_left z, v.map_neg]
    exact v.map_add_lt (oppositeLt (h.unit hc 2) (h.unit hc 3) s.gap)
      (oppositeLt (h.unit hc 2) (h.unit hc 4) (s.gap.trans_eq s.hi))
  have a : v (x 1) = v (x 2) := by
    by_contra bad
    have l := s.mid.lt_of_ne bad
    exact px.ne (v.map_add_eq_of_lt_right (v.map_add_lt (s.lo.trans_lt l) l))
  have b : v (y 0) = v (y 1) := by
    have l := opposite (h.unit hc 0) (h.unit hc 1) s.lo
    have k := opposite (h.unit hc 1) (h.unit hc 2) s.mid
    by_contra bad
    rw [add_assoc, v.map_add_eq_of_lt_left
      (v.map_add_lt (l.lt_of_ne (Ne.symm bad)) (k.trans_lt (l.lt_of_ne (Ne.symm bad))))] at py
    exact py.not_ge (k.trans l)
  exact ⟨⟨le_antisymm s.lo (opposite (h.flip.unit hc 0) (h.flip.unit hc 1) b.le), a, px⟩,
    ⟨b, le_antisymm (opposite (h.unit hc 2) (h.unit hc 1) a.ge)
      (opposite (h.unit hc 1) (h.unit hc 2) a.le), py⟩⟩

end PA
end
end SixStar

namespace SixStar
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {r : Fin 5 → ℝ} {t : Fin 5 → Fin 5 → K} {x y : Fin 5 → K}

-- Work modulo elements of size strictly less than one, without choosing
-- representatives in a separate residue field.
lemma productSmall {A B D E : K} {X Y : Γ} (hu : X * Y = 1)
    (ha : v (A + D) < X) (hb : v (B + E) < Y) (hd : v D ≤ X) (he : v B ≤ Y) :
    v (A * B - D * E) < 1 := by
  rw [show A * B - D * E = (A + D) * B - D * (B + E) by ring]
  apply v.map_sub_lt
  · rw [map_mul, ← hu]
    exact (mul_le_mul_of_nonneg_left he zero_le).trans_lt
      (mul_lt_mul_of_pos_right ha (valPos ((mul_comm _ _).trans hu)))
  · rw [map_mul, ← hu]
    exact (mul_le_mul_of_nonneg_right hd zero_le).trans_lt
      (mul_lt_mul_of_pos_left hb (valPos hu))

lemma Balanced.bound (b : Balanced v x) (i : Fin 5) (hi : i ≤ 2) : v (x i) ≤ v (x 2) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (b.first.trans b.second).le
  · exact b.second.le
  · exact le_rfl

def TripleOrder (K : Type) [Field K] (i j k : Fin 5) : Prop :=
  ∀ f : Fin 5 → K, f i + f j + f k = f 0 + f 1 + f 2

lemma linearSmall (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (b : Balanced v x) {i j k : Fin 5} (o : TripleOrder K i j k) :
    v (C (weight (r j) - weight (r i)) * x j +
      C (weight (r k) - weight (r i)) * x k) < v (x 2) := by
  have f := h.wx
  have g := h.sx
  rw [sum5, ← hr, ← mul_add, ← o (fun l => C (weight (r l)) * x l)] at f
  rw [sum5] at g
  rw [eq_neg_of_add_eq_zero_right g] at f
  have p : C (weight (r j) - weight (r i)) * x j +
      C (weight (r k) - weight (r i)) * x k =
      C (weight (r 3) - weight (r i)) * (x 0 + x 1 + x 2) := by
    simp only [map_sub]
    rw [← o x] at f ⊢
    linear_combination f
  rw [p]
  exact hc.small _ b.small

def EqualSquares (a b c : ℝ) : Prop :=
  ((weight b - weight a) * b) ^ 2 = ((weight c - weight a) * c) ^ 2

-- With each choice of base i, multiply the reduced linear relations
-- on the two axes. The surviving products are real constants.
lemma squares (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (bx : Balanced v x) (by' : Balanced v y)
    {i j k : Fin 5} (o : TripleOrder K i j k) (hj : j ≤ 2) (hk : k ≤ 2) :
    EqualSquares (r i) (r j) (r k) := by
  have bound (z : Fin 5 → K) (b : Balanced v z) (l : Fin 5) (hl : l ≤ 2) :
      v (C (weight (r l) - weight (r i)) * z l) ≤ v (z 2) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hc.le _) zero_le).trans
      ((one_mul _).le.trans (b.bound l hl))
  have p := productSmall (h.unit hc 2) (linearSmall h hc hr bx o)
    (linearSmall h.flip hc hr by' o) (bound x bx k hk) (bound y by' j hj)
  have e (l : Fin 5) : C (weight (r l) - weight (r i)) * x l *
      (C (weight (r l) - weight (r i)) * y l) =
      C (((weight (r l) - weight (r i)) * r l) ^ 2) := by
    rw [mul_mul_mul_comm, ← sq, h.prod, ← map_pow, ← map_mul, ← mul_pow]
  rw [e j, e k] at p
  exact hc.eq p

lemma maxEqual {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (p : EqualSquares a b c) (q : EqualSquares b c a) :
    a = b ∧ b = c := by
  have nn (s : ℝ) (hs : 0 < s) (sa : s ≤ a) : 0 ≤ (weight s - weight a) * s :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (inv_pos.mpr ha).le
      (inv_anti₀ hs sa) _)) hs.le
  have eq := (pow_left_inj₀ (nn b hb ba) (nn c hc ca) (by decide : 2 ≠ 0)).mp p
  have decreasing (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s < t) :
      (weight t - weight a) * t < (weight s - weight a) * s := by
    have form (x : ℝ) (hx : 0 < x) : (weight x - weight a) * x =
        (x ^ 2)⁻¹ - weight a * x := by
      rw [sub_mul, weight, pow_succ, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one, inv_pow]
    rw [form _ ht, form _ hs]
    exact sub_lt_sub (inv_strictAnti₀ (sq_pos_of_pos hs)
      (pow_lt_pow_left₀ st hs.le (by decide : 2 ≠ 0)))
      (mul_lt_mul_of_pos_left st (pow_pos (inv_pos.mpr ha) 3))
  have bc : b = c := by
    rcases lt_trichotomy b c with l|e|l
    · exact False.elim ((decreasing _ _ hb hc l).ne eq.symm)
    · exact e
    · exact False.elim ((decreasing _ _ hc hb l).ne eq)
  unfold EqualSquares at q
  rw [← bc, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)] at q
  have w := (mul_eq_zero.mp (sq_eq_zero_iff.mp q.symm)).resolve_right ha.ne'
  exact ⟨weightInj ha hb (sub_eq_zero.mp w), bc⟩

lemma allEqual {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p : EqualSquares a b c) (q : EqualSquares b c a) (s : EqualSquares c a b) :
    a = b ∧ b = c := by
  rcases (show (b ≤ a ∧ c ≤ a) ∨ (c ≤ b ∧ a ≤ b) ∨ (a ≤ c ∧ b ≤ c) by
    rcases le_total a b with l|l
    · rcases le_total b c with e|e
      · exact Or.inr (Or.inr ⟨l.trans e,e⟩)
      · exact Or.inr (Or.inl ⟨e,l⟩)
    · rcases le_total a c with e|e
      · exact Or.inr (Or.inr ⟨e,l.trans e⟩)
      · exact Or.inl ⟨l,e⟩) with ⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  · exact maxEqual ha hb hc l m p q
  · obtain ⟨bc,ca⟩ := maxEqual hb hc ha l m q s
    exact ⟨(bc.trans ca).symm,bc⟩
  · obtain ⟨ca,ab⟩ := maxEqual hc ha hb l m s p
    exact ⟨ab,(ca.trans ab).symm⟩

lemma tripleEqual (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (bx : Balanced v x) (by' : Balanced v y) : r 0 = r 1 ∧ r 1 = r 2 :=
  allEqual (h.pos 0) (h.pos 1) (h.pos 2)
    (squares h hc hr bx by' (fun _ => rfl) (by decide) (by decide))
    (squares h hc hr bx by' (fun f => by ac_rfl) (by decide) (by decide))
    (squares h hc hr bx by' (fun f => by ac_rfl) (by decide) (by decide))

lemma triangleSquare (h : System C μ L r t x y) (hc : Trivial v C)
    (bx : Balanced v x) (by' : Balanced v y) {i j k : Fin 5}
    (o : TripleOrder K i j k) (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
    {S : ℝ} (ri : r i = S) (rj : r j = S) (rk : r k = S) :
    v ((x j - x i) * (y j - y i) - C ((Real.sqrt 3 * S) ^ 2)) < 1 := by
  have px := bx.small
  have py := by'.small
  rw [← o x] at px
  rw [← o y] at py
  have p := productSmall (h.unit hc 2) px py (bx.bound k hk)
    (v.map_add_le (by'.bound i hi) (by'.bound j hj))
  have e : (x j - x i) * (y j - y i) - C ((Real.sqrt 3 * S) ^ 2) =
      -((x i + x j) * (y i + y j) - x k * y k) := by
    have a := h.prod i
    have b := h.prod j
    have c := h.prod k
    rw [ri] at a
    rw [rj] at b
    rw [rk] at c
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), map_mul, map_ofNat]
    linear_combination 2 * a + 2 * b - c
  rw [e, v.map_neg]
  exact p

lemma signedInverse {u D : K} {H : ℝ} (hc : Trivial v C) (hH : 0 < H)
    (hd : v (D - C (H ^ 2)) < 1) (hu : u ^ 2 * D = 1) :
    ∃ a : ℝ, a ≤ H⁻¹ ∧ v (u - C a) < 1 := by
  have g := inverseUnit hc hH hd hu
  have e : (u - C H⁻¹) * (u - C (-H⁻¹)) =
      -(u ^ 2 * C ((H ^ 2)⁻¹) * (D - C (H ^ 2))) := by
    have w : C ((H ^ 2)⁻¹) * C (H ^ 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hH.ne'), map_one]
    rw [map_neg, sub_neg_eq_add, mul_comm (_ - _) (_ + _), ← sq_sub_sq, ← map_pow, inv_pow]
    linear_combination C ((H ^ 2)⁻¹) * hu - u ^ 2 * w
  have p : v ((u - C H⁻¹) * (u - C (-H⁻¹))) < 1 := by
    rw [e, v.map_neg, map_mul, map_mul, map_pow, g, one_pow,
      hc _ (inv_ne_zero (pow_ne_zero _ hH.ne')), one_mul, one_mul]
    exact hd
  rw [map_mul] at p
  by_cases l : v (u - C H⁻¹) < 1
  · exact ⟨_,le_rfl,l⟩
  refine ⟨-H⁻¹, neg_le_self (inv_pos.mpr hH).le, ?_⟩
  by_contra! bad
  exact p.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt l) bad)

def edges {M : Type} [Add M] (a : Fin 5 → Fin 5 → M) : M :=
  a 3 4 + (a 0 1 + a 0 2 + a 1 2) +
    ((a 0 3 + a 0 4) + (a 1 3 + a 1 4) + (a 2 3 + a 2 4))

lemma twiceEdges (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 0) :
    ∑ i, ∑ j, t i j = 2 * edges t := by
  simp only [sum5, hd, hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1,
    hs 3 2, hs 4 2, hs 4 3, zero_add, add_zero, two_mul, edges]
  ac_rfl

-- Test the five outer force equations against the other axis.
-- This gives the outer potential without using the inertia equation.
lemma virial (h : System C μ L r t x y) (hd : ∀ i, t i i = 0) :
    edges t = C (-(∑ i, (μ * weight (r i) - L) * r i ^ 2)) := by
  let f := fun i j => y i * (t i j ^ 3 * (x j - x i))
  have pair (i j) : t i j = -(f i j + f j i) := by
    dsimp only [f]
    by_cases e : i = j
    · subst j
      simp [hd]
    rw [h.symm j i]
    linear_combination -t i j * h.chord i j e
  have row (i) : ∑ j, f i j = C ((μ * weight (r i) - L) * r i ^ 2) := by
    dsimp only [f]
    rw [← Finset.mul_sum, h.fx, map_mul C (_ - _), ← h.prod]
    ring
  have two : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using C.injective.ne (by norm_num : (2 : ℝ) ≠ 0)
  apply mul_left_cancel₀ two
  rw [← twiceEdges h.symm hd]
  simp only [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  simp only [row, map_neg, map_sum, two_mul, neg_add]

lemma crossSum (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x) :
    v ((t 0 3 + t 0 4) + (t 1 3 + t 1 4) + (t 2 3 + t 2 4)) < 1 := by
  have row (i : Fin 5) (hi : v (x i) ≤ v (x 2)) : v (t i 3 + t i 4) < 1 := by
    have term (j : Fin 5) (hj : v (x 3) ≤ v (x j)) : v (t i j) < 1 := by
      have l := hi.trans_lt (s.gap.trans_le hj)
      have ne : i ≠ j := fun e => l.ne (congrArg (v ∘ x) e)
      exact (across (h.unit hc i) (h.unit hc j) l (h.chord i j ne)).1
    exact v.map_add_lt (term 3 le_rfl) (term 4 s.hi.le)
  exact v.map_add_lt (v.map_add_lt (row 0 (s.lo.trans s.mid)) (row 1 s.mid)) (row 2 le_rfl)

lemma addSmall {a b : K} {p q : ℝ} (ha : v (a - C p) < 1) (hb : v (b - C q) < 1) :
    v (a + b - C (p + q)) < 1 := by
  rw [map_add, add_sub_add_comm]
  exact v.map_add_lt ha hb

lemma reducedBound (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (a : ℝ) (ha : edges t = C a) :
    r 3 = r 4 ∧ r 0 = r 1 ∧ r 1 = r 2 ∧
      a ≤ (2 * r 3)⁻¹ + 3 * (Real.sqrt 3 * r 0)⁻¹ := by
  have hr := pairEqual h hc s
  obtain ⟨bx,by'⟩ := balance h hc s hr
  obtain ⟨ab,bc⟩ := tripleEqual h hc hr bx by'
  refine ⟨hr,ab,bc,?_⟩
  obtain ⟨p,hp,ep⟩ := signedInverse hc (mul_pos (by norm_num : (0 : ℝ) < 2) (h.pos 3))
    (pairSquare h hc s hr) (h.chord 3 4 (by decide))
  have pos : 0 < Real.sqrt 3 * r 0 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (h.pos 0)
  have side (i j k : Fin 5) (ne : i ≠ j) (o : TripleOrder K i j k)
      (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
      (ri : r i = r 0) (rj : r j = r 0) (rk : r k = r 0) :=
    signedInverse hc pos (triangleSquare h hc bx by' o hi hj hk ri rj rk) (h.chord i j ne)
  have ac := ab.trans bc
  obtain ⟨u,hu,eu⟩ := side 0 1 2 (by decide) (fun _ => rfl)
    (by decide) (by decide) (by decide) rfl ab.symm ac.symm
  obtain ⟨w,hw,ew⟩ := side 0 2 1 (by decide) (fun f => by ac_rfl)
    (by decide) (by decide) (by decide) rfl ac.symm ab.symm
  obtain ⟨z,hz,ez⟩ := side 1 2 0 (by decide) (fun f => by ac_rfl)
    (by decide) (by decide) (by decide) ab.symm ac.symm rfl
  have e : a = p + (u + w + z) := by
    apply hc.eq
    rw [← ha, edges, add_sub_right_comm]
    exact v.map_add_lt (addSmall ep (addSmall (addSmall eu ew) ez)) (crossSum h hc s)
  rw [e]
  linarith only [hp,hu,hw,hz]

-- Real comparison, using the tangent inequality separately on the three sides.
lemma tangent {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    3 * H ^ 2 - a ^ 2 ≤ 2 * H ^ 3 * a⁻¹ := by
  apply le_of_mul_le_mul_right _ ha
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have h := mul_nonneg (sq_nonneg (a - H))
    (add_pos ha (mul_pos (by norm_num : (0 : ℝ) < 2) hH)).le
  linarith only [h]

lemma reciprocalSum {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H)
    (g : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * H ^ 2) :
    3 * H⁻¹ ≤ a⁻¹ + b⁻¹ + c⁻¹ := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * H ^ 3 by positivity)
  have e : 2 * H ^ 3 * (3 * H⁻¹) = 6 * H ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith only [g, tangent ha hH, tangent hb hH, tangent hc hH]

lemma triangleReal (a b c : Vec2) (S : ℝ) (ha : ‖a‖ = S) (hb : ‖b‖ = S) (hc : ‖c‖ = S) :
    ‖b - a‖ ^ 2 + ‖c - a‖ ^ 2 + ‖c - b‖ ^ 2 ≤ 3 * (Real.sqrt 3 * S) ^ 2 := by
  have p := sq_nonneg ‖c + b + a‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, ha, hb, hc] at p
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, ha, hb, hc,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [p]

def recip (p : Fin 5 → Vec2) (i j : Fin 5) : ℝ := ‖p j - p i‖⁻¹

lemma strictBound (p : Fin 5 → Vec2) (hi : Function.Injective p)
    (hn : ∀ i, ‖p i‖ = r i) (hp : ∀ i, 0 < r i)
    (hr : r 3 = r 4) (hab : r 0 = r 1) (hbc : r 1 = r 2) :
    (2 * r 3)⁻¹ + 3 * (Real.sqrt 3 * r 0)⁻¹ < edges (recip p) := by
  have pos (i j : Fin 5) (ne : i ≠ j) : 0 < ‖p j - p i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne ne.symm))
  have cross (i j : Fin 5) (ne : i ≠ j) : 0 < recip p i j := inv_pos.mpr (pos i j ne)
  have pair : (2 * r 3)⁻¹ ≤ recip p 3 4 := by
    apply inv_anti₀ (pos 3 4 (by decide))
    apply (norm_sub_le _ _).trans
    rw [hn, hn, ← hr, two_mul]
  have triple : 3 * (Real.sqrt 3 * r 0)⁻¹ ≤ recip p 0 1 + recip p 0 2 + recip p 1 2 :=
    reciprocalSum (pos 0 1 (by decide)) (pos 0 2 (by decide)) (pos 1 2 (by decide))
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hp 0))
      (triangleReal _ _ _ _ (hn 0) ((hn 1).trans hab.symm) ((hn 2).trans (hab.trans hbc).symm))
  apply lt_of_le_of_lt (add_le_add pair triple)
  exact lt_add_of_pos_right _ (add_pos (add_pos
    (add_pos (cross 0 3 (by decide)) (cross 0 4 (by decide)))
    (add_pos (cross 1 3 (by decide)) (cross 1 4 (by decide))))
    (add_pos (cross 2 3 (by decide)) (cross 2 4 (by decide))))

end PA
end
end SixStar

namespace SixStar
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

open Filter


private def cc : ℝ →+* ExtC := scal.comp Complex.ofRealHom

private lemma sums {μ L : ℝ} {p : Fin 6 → Vec2}
    (hp : IsCentralConfig μ p) (hf : AtSpeed μ L p) (h0 : p 5 = 0) (u : ℂ) :
    (∑ i, axis u (spoke p i)) = 0 ∧
    (∑ i, (↑(weight ‖spoke p i‖) : ℂ) * axis u (spoke p i)) = 0 := by
  have hm (i : Fin 5) : mass μ i.castSucc = 1 := if_pos i.isLt
  have last : Fin.last 5 = 5 := rfl
  constructor
  · have g := hp.2.1
    rw [Fin.sum_univ_castSucc] at g
    simp only [hm, last, h0, smul_zero, one_smul, add_zero] at g
    simp only [spoke, h0, sub_zero, ← map_sum, g, map_zero]
  · have g := congrArg (axis u) (hf 5)
    rw [map_sum, Fin.sum_univ_castSucc] at g
    simp only [last, sub_self, smul_zero, map_zero, add_zero, hm, h0, sub_zero,
      map_smul, Complex.real_smul, one_div, ← inv_pow] at g
    simp only [spoke, h0, sub_zero, weight]
    exact g

private lemma liftSystem {μ L : ℝ} (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (q n)) (hf : ∀ n, AtSpeed μ L (q n))
    (h0 : ∀ n, q n 5 = 0)
    (hr : ∀ n (i : Fin 5), ‖spoke (q n) i‖ = ‖spoke (q 0) i‖) :
    System cc μ L (fun i => ‖spoke (q 0) i‖) (fun i j => liftC (T q i j))
      (fun i => liftC (Z q Complex.I i)) (fun i => liftC (Z q (-Complex.I) i)) := by
  have su (u : ℂ) : ∑ i, liftC (Z q u i) = 0 := by
    have e : ∑ i, Z q u i = 0 := by
      funext n
      rw [Finset.sum_apply]
      exact (sums (hq n) (hf n) (h0 n) u).1
    rw [← map_sum, e, map_zero]
  have sw (u : ℂ) : ∑ i, cc (weight ‖spoke (q 0) i‖) * liftC (Z q u i) = 0 := by
    let c := Pi.constRingHom ℕ ℂ
    have e : ∑ i, c (↑(weight ‖spoke (q 0) i‖)) * Z q u i = 0 := by
      funext n
      have g := (sums (hq n) (hf n) (h0 n) u).2
      simp only [hr] at g
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact g
    have p := congrArg liftC e
    simp only [map_sum, map_mul, map_zero] at p
    exact p
  have row (u : ℂ) (i : Fin 5) :
      ∑ j, liftC (T q i j) ^ 3 * (liftC (Z q u j) - liftC (Z q u i)) =
        cc (μ * weight ‖spoke (q 0) i‖ - L) * liftC (Z q u i) := by
    have b : B q u = 0 := by funext n; simp [B, h0]
    rw [forceLift q hf hr, b, map_zero, mul_zero, add_zero]
    rfl
  refine ⟨?_, ?_, ?_, normLift q (fun n => (hq n).1), su _, su _, sw _, sw _, row _, row _⟩
  · intro i
    have ne : i.castSucc ≠ (5 : Fin 6) := fun e => i.isLt.ne (congrArg Fin.val e)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hq 0).1.ne ne))
  · intro i
    have e : Z q Complex.I i * Z q (-Complex.I) i =
        Pi.constRingHom ℕ ℂ (↑(‖spoke (q 0) i‖ ^ 2)) := by
      funext n
      simp only [Pi.mul_apply, Z, axes, hr]
      rfl
    rw [← map_mul, e]
    rfl
  · intro i j
    apply congrArg liftC
    funext n
    simp only [T, norm_sub_rev (q n j.castSucc) (q n i.castSucc)]

-- An equality of germs yields an actual member of the sequence with
-- exactly that real potential, in the order selected by the valuation.
private lemma witness (q : ℕ → Fin 6 → Vec2) (e : Equiv.Perm (Fin 5)) (a : ℝ)
    (he : edges (fun i j => liftC (T q (e i) (e j))) = cc a) :
    ∃ n, edges (recip (fun i => spoke (q n) (e i))) = a := by
  let f := edges (fun i j => T q (e i) (e j))
  have h : liftC f = cc a := by
    simpa only [f, edges, map_add] using he
  have ev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = (↑a : ℂ) :=
    (Germ.coe_eq (f := f) (g := fun _ => (↑a : ℂ))).mp h
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨n, Complex.ofReal_injective ?_⟩
  simp only [edges, recip, spoke, sub_sub_sub_cancel_right, Complex.ofReal_add]
  exact hn

private lemma centredNoPole {μ L : ℝ} (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (q n)) (hf : ∀ n, AtSpeed μ L (q n))
    (h0 : ∀ n, q n 5 = 0)
    (hr : ∀ n i, ‖q n i - q n 5‖ ^ 2 = ‖q 0 i - q 0 5‖ ^ 2)
    (i j : Fin 5) (hinj : Function.Injective
      (fun n => ‖q n j.castSucc - q n i.castSucc‖ ^ 2)) : False := by
  let f : ℕ → ℂ := fun n => ↑(‖q n j.castSucc - q n i.castSucc‖ ^ 2)
  obtain ⟨V,hv,out⟩ := separate (show Function.Injective f from
    Complex.ofReal_injective.comp hinj)
  let v := V.valuation
  have small (z : ℂ) : v (scal z) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv z)
  have hc : Trivial v cc := by
    intro z hz
    change v (scal (↑z)) = 1
    apply le_antisymm (small (↑z))
    have h := mul_le_mul_of_nonneg_left (small (↑z : ℂ)⁻¹)
      (show 0 ≤ v (scal (↑z)) from zero_le)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz),
      map_one, map_one, mul_one] at h
    exact h
  have r (n : ℕ) (k : Fin 5) : ‖spoke (q n) k‖ = ‖spoke (q 0) k‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (hr n k.castSucc)
  have hs := liftSystem q hq hf h0 r
  have pole : 1 < v (liftC f) := by
    exact lt_of_not_ge (fun h => out ((V.valuation_le_one_iff _).mp h))
  have factor : f = (Z q Complex.I j - Z q Complex.I i) *
      (Z q (-Complex.I) j - Z q (-Complex.I) i) :=
    funext fun n => (prodAxes (q n) i j).symm
  rw [factor, map_mul liftC, map_sub, map_sub] at pole
  obtain ⟨e,z,w,g,s⟩ := arrange hs hc i j pole
  have hd (k : Fin 5) : liftC (T q (e k) (e k)) = 0 := by
    have d : T q (e k) (e k) = 0 := by funext n; simp [T]
    rw [d, map_zero]
  have he := virial g hd
  obtain ⟨hab,hcd,hde,le⟩ := reducedBound g hc s _ he
  obtain ⟨n,hn⟩ := witness q e _ he
  have inj : Function.Injective (fun k => spoke (q n) (e k)) := by
    intro a b eq
    exact e.injective (Fin.castSucc_injective _ ((hq n).1 (sub_left_inj.mp eq)))
  exact le.not_gt ((strictBound _ inj (fun k => r n (e k)) g.pos hab hcd hde).trans_eq hn)

end PA

/-- At fixed angular speed, an infinite fibre forces infinitely many squared
distances for some pair. The prescribed radii also fix the norm of body 5. -/
private theorem finiteAtSpeed {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (r : Fin 6 → ℝ) :
    (squaredDistanceVector '' {q | IsCentralConfig μ q ∧
      AtSpeed μ L q ∧ starRadii q = r}).Finite := by
  classical
  let s := {q | IsCentralConfig μ q ∧ AtSpeed μ L q ∧ starRadii q = r}
  have pair (i j : Fin 5) :
      ((fun q : Fin 6 → Vec2 => ‖q j.castSucc - q i.castSucc‖ ^ 2) '' s).Finite := by
    by_contra bad
    let g := Set.Infinite.natEmbedding _ bad
    choose q hq he using fun n => (g n).property
    have inj : Function.Injective (fun n => ‖q n j.castSucc - q n i.castSucc‖ ^ 2) := by
      intro m n h
      apply g.injective
      apply Subtype.ext
      rw [← he m, ← he n]
      exact h
    have hr (n : ℕ) (k : Fin 6) : ‖q n k - q n 5‖ ^ 2 = ‖q 0 k - q 0 5‖ ^ 2 :=
      congrFun ((hq n).2.2.trans (hq 0).2.2.symm) k
    have hc (n) := (hq n).1
    have hf (n) := (hq n).2.1
    by_cases h0 : q 0 5 = 0
    · have hz (n) : q n 5 = 0 := by
        simpa [h0] using sameOrigin 5 hμ (hc n) (hc 0) (hr n)
      exact PA.centredNoPole q hc hf hz hr i j inj
    · exact noPole hμ hL q hc hf h0 hr i j inj
  let D := fun p : PairIdx => (fun q => squaredDistanceVector q p) '' s
  have finite (p : PairIdx) : (D p).Finite := by
    rcases p with ⟨⟨i,j⟩,hij⟩
    by_cases hj : j = 5
    · subst j
      apply (Set.finite_singleton (r i)).subset
      rintro _ ⟨q,hq,rfl⟩
      exact congrFun hq.2.2 i
    have hj' : j.val ≠ 5 := fun e => hj (Fin.ext e)
    have hb : j.val < 5 := by omega
    have ha : i.val < 5 := lt_trans hij hb
    exact pair ⟨j.val,hb⟩ ⟨i.val,ha⟩
  apply (Set.Finite.pi' finite).subset
  rintro _ ⟨q,hq,rfl⟩ p
  exact ⟨q,hq,rfl⟩

theorem fibres : Fibres := by
  classical
  intro μ hμ r
  let U := {L : ℝ | (∃ q, IsCentralConfig μ q ∧ AtSpeed μ L q) ∧ 0 < L}
  have hu : U.Finite := (PB.finiteParameters μ).subset (fun _ h => h.1)
  apply (hu.biUnion fun L hL => finiteAtSpeed hμ hL.2 r).subset
  rintro _ ⟨q,⟨hq,hr⟩,rfl⟩
  obtain ⟨ω,hω,hforce⟩ := hq.2.2.2
  have hf : AtSpeed μ (ω ^ 2) q := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hforce]
    simp only [sub_self, smul_zero, add_zero]
  have mem : ω ^ 2 ∈ U := ⟨⟨q,hq,hf⟩,sq_pos_of_pos hω⟩
  exact Set.mem_biUnion mem ⟨q,⟨hq,hf,funext hr⟩,rfl⟩

end
end SixStar

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter Topology

-- The relative neighbourhood argument is due to @jobiweiss in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5aa1bb9557e14b2f2b305be3b6e4e49094c8222/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R1.lean#L550-L558
private theorem finiteLocal {K : Set (Fin 6 → Vec2)} {q : Fin 6 → Vec2}
    (f : (Fin 6 → Vec2) → PairIdx → ℝ) (hf : Continuous f)
    (S : Set (PairIdx → ℝ)) (hs : S.Finite) (h : ∀ᶠ r in 𝓝[K] q, f r ∈ S) :
    ∀ᶠ r in 𝓝[K] q, f r = f q := by
  have hn := (hs.sdiff (t := {f q})).isClosed.isOpen_compl
  have he : f q ∈ (S \ {f q})ᶜ := by simp
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds
    ((show ContinuousAt f q from hf.continuousAt) (hn.mem_nhds he))] with r hr hne
  exact Classical.byContradiction fun e => hne ⟨hr,e⟩

theorem OMA.solution : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R1.H1 := by
  intro μ hμ _ v K q hq _
  have fixed : ∀ᶠ r in 𝓝[K] q, squaredDistanceVector r = squaredDistanceVector q := by
    refine finiteLocal squaredDistanceVector ?_ _ (SixStar.fibres μ hμ v) ?_
    · apply continuous_pi
      intro e
      change Continuous (fun r : Fin 6 → Vec2 => ‖r e.1.1 - r e.1.2‖ ^ 2)
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨r, ⟨hr.1, hr.2.2⟩, rfl⟩
  filter_upwards [self_mem_nhdsWithin, fixed] with r hr he
  have row (a b : Fin 6) : ‖r a - r b‖ ^ 2 = ‖q a - q b‖ ^ 2 := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact congrFun he ⟨(a,b),h⟩
    · simp
    · rw [norm_sub_rev (r a) (r b), norm_sub_rev (q a) (q b)]
      exact congrFun he ⟨(b,a),h⟩
  exact ⟨SixStar.sameOrigin 0 hμ hr.1 hq.1 (fun a => row a 0),
    SixStar.sameOrigin 1 hμ hr.1 hq.1 (fun a => row a 1)⟩
