import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R2
import Mathlib

/-!
Zero flux on benzenoids with reflection cuts

For every benzenoid satisfying the following condition and every skew real phase
function on ordered pairs of lattice vertices, the sum of the absolute values of
the eigenvalues of the magnetic Hückel matrix is at most its value at zero phase.

There must be a proper two-colouring and a symmetric marking of vertex pairs.
Each marked edge must cross a cut pairing the two sides with opposite colours,
preserving adjacency and marks within the sides. All edges crossing that cut
must join partners with a true-coloured endpoint on the left. The unmarked edges
must form a forest, witnessed by natural heights that differ across those edges
and give each vertex at most one lower neighbour along them.

Scope

This proves H1. It settles neither H2 nor the whole conjecture.

Credit

E. H. Lieb used the reflection method in The Flux-Phase of the Half-Filled Band
(1994). N. Macris and B. Nachtergaele proved a canonical flux theorem under
reflection hypotheses in On the flux phase conjecture at half-filling: an improved
proof (1996). Their Theorem 1.4 already implies zero-flux optimality for a central
cell with six straight arms of alternating positive lengths. Verification of the
geometric hypotheses for these examples is on paper only.
No priority is claimed.

Outline

A diagonal change of basis removes the phases on the unmarked forest.
For each positive t, compare the moduli of the determinants of tI + iA.
A block determinant inequality bounds the squared modulus by the product
for the two copies obtained by reflecting either side and clearing the cut.
Among maximisers over a finite set of phase arrays, minimise the sum of squares.
Any nonzero entry would give a reflected maximiser with a smaller sum.
A logarithmic comparison using an explicit antiderivative gives the trace bound.
-/

namespace FluxMirror

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A cut whose two sides have the same induced edges and markings.
Every crossing edge joins corresponding vertices, with the same colour on the left. -/
structure Mirror (E F : V → V → Prop) (s : V → Bool) (u v : V) where
  n : ℕ
  e : Fin n ⊕ Fin n ≃ V
  edges : ∀ i j, E (e (.inl i)) (e (.inl j)) ↔ E (e (.inr i)) (e (.inr j))
  marks : ∀ i j, F (e (.inl i)) (e (.inl j)) ↔ F (e (.inr i)) (e (.inr j))
  colours : ∀ i, s (e (.inr i)) = !(s (e (.inl i)))
  cut : ∀ i j, E (e (.inl i)) (e (.inr j)) → i = j ∧ s (e (.inl i)) = true
  hit : ∃ i j, (u = e (.inl i) ∧ v = e (.inr j)) ∨ (v = e (.inl i) ∧ u = e (.inr j))

section Forest

variable (E F : V → V → Prop) (h : V → ℕ)

omit [DecidableEq V] in
private lemma forestPotential
    (sym : ∀ u v, E u v → E v u) (fs : ∀ u v, F u v → F v u)
    (step : ∀ u v, E u v → ¬ F u v → h u ≠ h v)
    (uniq : ∀ u v w, E u v → ¬ F u v → h v < h u →
      E u w → ¬ F u w → h w < h u → v = w)
    (p : V → V → ℝ) (hp : ∀ u v, p v u = -p u v) :
    ∃ g : V → ℝ, ∀ u v, E u v → ¬ F u v → p u v = g u - g v := by
  classical
  have aux : ∀ n : ℕ, ∃ g : V → ℝ,
      ∀ u v, h u < n → E u v → ¬ F u v → h v < h u → p u v = g u - g v := by
    intro n
    induction n with
    | zero => exact ⟨0, fun u v hu => by omega⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      let P := fun u v => E u v ∧ ¬ F u v ∧ h v < h u
      let f := fun u => if hx : ∃ v, P u v then p u hx.choose + g hx.choose else 0
      refine ⟨fun u => if h u < n then g u else f u, ?_⟩
      intro u v hn he hf hv
      dsimp only
      rw [if_pos (show h v < n by omega)]
      split
      · exact hg u v (by omega) he hf hv
      · have hx : ∃ w, P u w := ⟨v, he, hf, hv⟩
        have hw := hx.choose_spec
        have heq := uniq u hx.choose v hw.1 hw.2.1 hw.2.2 he hf hv
        simp [f, dif_pos hx, heq]
  obtain ⟨g, hg⟩ := aux (Finset.univ.sup h + 1)
  have hb (u : V) : h u < Finset.univ.sup h + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ u))
  refine ⟨g, ?_⟩
  intro u v he hf
  rcases lt_or_gt_of_ne (step u v he hf) with hl | hg'
  · rw [hp v u, hg v u (hb v) (sym u v he) (fun h' => hf (fs v u h')) hl, neg_sub]
  · exact hg u v (hb u) he hf hg'

end Forest

noncomputable section
open scoped Classical

def magnetic (E : V → V → Prop) (p : V → V → ℝ) : Matrix V V ℂ :=
  fun u v => if E u v then Complex.exp (Complex.I * p u v) else 0

omit [Fintype V] [DecidableEq V] in
private theorem herm (E : V → V → Prop) (sym : ∀ u v, E u v → E v u)
    (p : V → V → ℝ) (hp : ∀ u v, p v u = -p u v) : (magnetic E p).IsHermitian := by
  show (magnetic E p)ᴴ = magnetic E p
  ext u v
  simp only [conjTranspose_apply, magnetic, show E v u ↔ E u v from ⟨sym v u, sym u v⟩]
  split
  · simp [hp u v, ← Complex.exp_conj]
  · simp

private theorem gauge (E : V → V → Prop) (p : V → V → ℝ) (g : V → ℝ)
    (q : V → V → ℝ) (hq : ∀ u v, E u v → q u v = p u v - g u + g v) :
    traceAbs (magnetic E q) = traceAbs (magnetic E p) := by
  let D := diagonal (fun i => Complex.exp (Complex.I * g i))
  let B := diagonal (fun i => Complex.exp (-(Complex.I * g i)))
  have hd : D * B = 1 := by
    unfold D B
    rw [diagonal_mul_diagonal]
    simp [← Complex.exp_add, diagonal_one]
  have hm : magnetic E q = B * magnetic E p * D := by
    ext i j
    simp only [D, B, mul_diagonal, diagonal_mul, magnetic]
    split
    next he =>
      rw [hq i j he, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp
  unfold traceAbs
  rw [hm, charpoly_mul_comm, ← mul_assoc, hd, one_mul]

section Reflection
open scoped Matrix ComplexOrder

private lemma eval_norm (A : Matrix V V ℂ) (ha : A.IsHermitian) (z : ℂ) :
    ‖(z • (1 : Matrix V V ℂ) - A).det‖ = ∏ i, ‖z - (ha.eigenvalues i : ℂ)‖ := by
  have hh : z • (1 : Matrix V V ℂ) = scalar V z := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, scalar, h]
  rw [hh, ← Matrix.eval_charpoly, ha.charpoly_eq, Polynomial.eval_prod, norm_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rfl

private lemma one_add_bound (A : Matrix V V ℂ) (ha : A.PosSemidef) :
    1 ≤ ‖(1 + A).det‖ := by
  have h := eval_norm A ha.isHermitian (-1)
  rw [neg_smul, one_smul, show (-1 : Matrix V V ℂ) - A = -(1 + A) by abel, det_neg, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul] at h
  rw [h]
  refine Finset.one_le_prod ?_
  intro i _
  have hi := ha.eigenvalues_nonneg i
  rw [show (-1 : ℂ) - (ha.isHermitian.eigenvalues i : ℂ) =
    -((1 + ha.isHermitian.eigenvalues i : ℝ) : ℂ) by push_cast; ring,
    norm_neg, Complex.norm_of_nonneg (by linarith)]
  linarith

private lemma det_increase (A J : Matrix V V ℂ) (ha : A.PosSemidef) :
    ‖A.det‖ ≤ ‖(A + Jᴴ * J).det‖ := by
  by_cases h : IsUnit A.det
  · have eq : A + Jᴴ * J = A * (1 + A⁻¹ * Jᴴ * J) := by
      rw [mul_add, mul_one, ← mul_assoc A, ← mul_assoc A, mul_nonsing_inv _ h, one_mul]
    rw [eq, det_mul, det_one_add_mul_comm, ← mul_assoc J, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_add_bound _
      (ha.inv.mul_mul_conjTranspose_same J))
  · rw [isUnit_iff_ne_zero, not_ne_iff] at h
    rw [h, norm_zero]
    exact norm_nonneg _

private lemma gram_bound (A B : Matrix V V ℂ) :
    ‖(1 + Aᴴ * B).det‖ ^ 2 ≤ ‖(1 + Aᴴ * A).det‖ * ‖(1 + Bᴴ * B).det‖ := by
  let G := 1 + Aᴴ * A
  let C := 1 + Aᴴ * B
  let Z := G⁻¹ * C
  have hG : G.PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self A)
  have hz : G * Z = C := by
    unfold Z
    rw [← mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG.isUnit), one_mul]
  have hid : (1 + Bᴴ * B) - Zᴴ * G * Z =
      (1 - Z)ᴴ * (1 - Z) + (B - A * Z)ᴴ * (B - A * Z) := by
    have hh : Zᴴ * G = Cᴴ := by
      rw [← hz, conjTranspose_mul G Z, hG.isHermitian.eq]
    have h1 : Zᴴ * G * Z = Zᴴ * C := by rw [mul_assoc, hz]
    have h2 : Zᴴ * G * Z = Cᴴ * Z := by rw [hh]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul]
    calc
      _ = 1 + Bᴴ * B - Zᴴ * C - Cᴴ * Z + Zᴴ * G * Z := by
        rw [← h1, ← h2]
        abel
      _ = _ := by
        unfold C G
        simp only [conjTranspose_add, conjTranspose_one, conjTranspose_mul,
          conjTranspose_conjTranspose]
        noncomm_ring
  have hd : ‖(Zᴴ * G * Z).det‖ ≤ ‖(1 + Bᴴ * B).det‖ := by
    have hpos := hG.posSemidef.conjTranspose_mul_mul_same Z
    have hsum : 1 + Bᴴ * B = Zᴴ * G * Z + (1 - Z)ᴴ * (1 - Z) +
        (B - A * Z)ᴴ * (B - A * Z) := by
      rw [add_assoc, ← hid]
      abel
    rw [hsum]
    exact (det_increase _ (1 - Z) hpos).trans
      (det_increase _ (B - A * Z) (hpos.add (posSemidef_conjTranspose_mul_self _)))
  change ‖C.det‖ ^ 2 ≤ ‖G.det‖ * _
  rw [← hz, det_mul, norm_mul, mul_pow]
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star] at hd
  calc
    _ = ‖G.det‖ * (‖Z.det‖ * ‖G.det‖ * ‖Z.det‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)

private lemma block_factor (X Y L R : Matrix V V ℂ)
    (hx : IsUnit X.det) (hy : IsUnit Y.det) :
    (fromBlocks X (Lᴴ * R) (-(Rᴴ * L)) Y).det =
      X.det * Y.det * (1 + (L * X⁻¹ * Lᴴ) * (R * Y⁻¹ * Rᴴ)).det := by
  let _ : Invertible X := ((isUnit_iff_isUnit_det _).mpr hx).invertible
  have hi : ⅟X = X⁻¹ := by
    calc
      _ = ⅟X * (X * X⁻¹) := by rw [mul_nonsing_inv _ hx, mul_one]
      _ = _ := by rw [← mul_assoc, invOf_mul_self, one_mul]
  rw [det_fromBlocks₁₁, hi, neg_mul, neg_mul, sub_neg_eq_add]
  have h : Y + Rᴴ * L * X⁻¹ * (Lᴴ * R) =
      Y * (1 + Y⁻¹ * Rᴴ * (L * X⁻¹ * Lᴴ * R)) := by
    rw [mul_add, mul_one, ← mul_assoc Y, ← mul_assoc Y, mul_nonsing_inv _ hy, one_mul]
    simp only [mul_assoc]
  rw [h, det_mul, ← mul_assoc, det_one_add_mul_comm (Y⁻¹ * Rᴴ)]
  simp only [mul_assoc]

private lemma block_reflect (X Y L R : Matrix V V ℂ)
    (hx : IsUnit X.det) (hy : IsUnit Y.det) :
    ‖(fromBlocks X (Lᴴ * R) (-(Rᴴ * L)) Y).det‖ ^ 2 ≤
    ‖(fromBlocks X (Lᴴ * L) (-(Lᴴ * L)) Xᴴ).det‖ *
    ‖(fromBlocks Yᴴ (Rᴴ * R) (-(Rᴴ * R)) Y).det‖ := by
  have hx' : IsUnit Xᴴ.det := by rw [det_conjTranspose]; exact hx.map (starRingEnd ℂ)
  have hy' : IsUnit Yᴴ.det := by rw [det_conjTranspose]; exact hy.map (starRingEnd ℂ)
  rw [block_factor _ _ _ _ hx hy, block_factor _ _ _ _ hx hx', block_factor _ _ _ _ hy' hy]
  have h := gram_bound (L * X⁻¹ * Lᴴ)ᴴ (R * Y⁻¹ * Rᴴ)
  simp only [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    mul_assoc] at h
  simp only [det_conjTranspose, norm_mul, norm_star, mul_pow, mul_assoc]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ ‖X.det‖ ^ 2 * ‖Y.det‖ ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring

end Reflection

section Coulson

open Filter Topology Set

private def kernel (a t : ℝ) := Real.log (1 + (a / t) ^ 2)

private def prim (a t : ℝ) := t * kernel a t + 2 * a * Real.arctan (t / a)

private lemma prim_deriv (a t : ℝ) (ht : 0 < t) :
    HasDerivAt (prim a) (kernel a t) t := by
  by_cases ha : a = 0
  · subst a
    unfold prim kernel
    simpa using (hasDerivAt_const t (0 : ℝ))
  have hd := hasDerivAt_id' t
  have h1 := ((((hasDerivAt_const t a).div hd ht.ne').pow 2).const_add 1).log
    (show 1 + (a / t) ^ 2 ≠ 0 by positivity)
  have h2 := ((Real.hasDerivAt_arctan _).comp t (hd.div_const a)).const_mul (2 * a)
  have hh := (hd.mul h1).add h2
  have eq (d : ℝ) (hd' : HasDerivAt (prim a) d t) (h : kernel a t = d) :
      HasDerivAt (prim a) (kernel a t) t := h.symm ▸ hd'
  refine eq _ hh ?_
  change kernel a t = 1 * kernel a t +
    t * (((2 : ℕ) : ℝ) * (a / t) ^ (2 - 1 : ℕ) * ((0 * t - a * 1) / t ^ 2) /
      (1 + (a / t) ^ 2)) + 2 * a * (1 / (1 + (t / a) ^ 2) * (1 / a))
  rw [one_mul, add_assoc]
  conv_lhs => rw [← add_zero (kernel a t)]
  congr 1
  norm_num
  field_simp
  ring

private lemma prim_zero (a : ℝ) :
    Tendsto (prim a) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = 0
  · subst a
    unfold prim kernel
    simp
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := h.mul (((h.pow 2).add (tendsto_const_nhds (x := a ^ 2))).log
    (show (0 : ℝ) ^ 2 + a ^ 2 ≠ 0 by positivity))
  have h₂ := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h₃ := ((Real.continuous_arctan.tendsto _).comp (h.div_const a)).const_mul (2 * a)
  have ht := (h₁.sub (h₂.const_mul 2)).add h₃
  simp only [zero_mul, mul_zero, sub_zero, zero_div, Real.arctan_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  change t * Real.log (t ^ 2 + a ^ 2) - 2 * (t * Real.log t) + 2 * a * Real.arctan (t / a) = prim a t
  unfold prim kernel
  rw [show 1 + (a / t) ^ 2 = (t ^ 2 + a ^ 2) / t ^ 2 by field_simp,
    Real.log_div (by positivity) (by positivity), Real.log_pow]
  simp only [Nat.cast_ofNat]
  ring

private lemma prim_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (prim a) atTop (𝓝 (a * Real.pi)) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    unfold prim kernel
    simp
  have h₁ : Tendsto (fun t : ℝ => t * kernel a t) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => a^2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht.le (Real.log_nonneg (by nlinarith [sq_nonneg (a / t)]))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + (a / t)^2 by positivity)
      rw [add_sub_cancel_left] at hh
      exact (mul_le_mul_of_nonneg_left hh ht.le).trans_eq (by field_simp)
  have harc : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h₂ := (harc.comp (tendsto_id.atTop_div_const h)).const_mul (2 * a)
  rw [show a * Real.pi = 0 + 2 * a * (Real.pi / 2) by ring]
  exact h₁.add h₂

omit [DecidableEq V] in
private lemma sum_comparison (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hle : ∀ t, 0 < t → ∑ i, kernel (a i) t ≤ ∑ i, kernel (b i) t) :
    ∑ i, a i ≤ ∑ i, b i := by
  let f := fun t => (∑ i, prim (b i) t) - ∑ i, prim (a i) t
  have hd (t) (ht : 0 < t) :
      HasDerivAt f ((∑ i, kernel (b i) t) - ∑ i, kernel (a i) t) t :=
    (HasDerivAt.fun_sum (fun i _ => prim_deriv (b i) t ht)).sub
      (HasDerivAt.fun_sum (fun i _ => prim_deriv (a i) t ht))
  have hm : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hle t (interior_subset ht))
  have hz : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (tendsto_finsetSum Finset.univ (fun i _ => prim_zero (b i))).sub
      (tendsto_finsetSum Finset.univ (fun i _ => prim_zero (a i)))
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ f t := by
    apply le_of_tendsto hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with x hx hx'
    exact hm hx ht (le_of_lt hx')
  have htop : Tendsto f atTop (𝓝 ((∑ i, b i) * Real.pi - (∑ i, a i) * Real.pi)) := by
    simp only [Finset.sum_mul]
    exact (tendsto_finsetSum Finset.univ (fun i _ => prim_top (b i) (hb i))).sub
      (tendsto_finsetSum Finset.univ (fun i _ => prim_top (a i) (ha i)))
  have hnn := ge_of_tendsto htop ((eventually_gt_atTop 0).mono hp)
  exact (mul_le_mul_iff_left₀ Real.pi_pos).mp (sub_nonneg.mp hnn)

end Coulson

section Spectral

private def shifted (A : Matrix V V ℂ) (t : ℝ) :=
  (t : ℂ) • (1 : Matrix V V ℂ) + Complex.I • A

private theorem norm_det_sq (A : Matrix V V ℂ) (ha : A.IsHermitian) (t : ℝ) :
    ‖(shifted A t).det‖ ^ 2 = ∏ i, (t ^ 2 + (ha.eigenvalues i) ^ 2) := by
  have he : shifted A t = (-Complex.I) •
      (((t : ℂ) * Complex.I) • (1 : Matrix V V ℂ) - A) := by
    rw [smul_sub, smul_smul, show -Complex.I * (t * Complex.I) = (t : ℂ) by
      rw [neg_mul, mul_left_comm, Complex.I_mul_I]; ring, neg_smul, sub_neg_eq_add]
    rfl
  rw [he, det_smul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    eval_norm A ha, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private theorem shifted_unit (A : Matrix V V ℂ) (ha : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    IsUnit (shifted A t).det := by
  have hp : 0 < ‖(shifted A t).det‖ ^ 2 := by
    rw [norm_det_sq A ha]
    exact Finset.prod_pos fun i _ => by positivity
  exact isUnit_iff_ne_zero.mpr fun he => by simp [he] at hp

private lemma log_identity (A : Matrix V V ℂ) (ha : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    (∑ i, kernel |ha.eigenvalues i| t) =
      Real.log (‖(shifted A t).det‖ ^ 2) - ∑ _i : V, Real.log (t ^ 2) := by
  rw [norm_det_sq A ha, Real.log_prod (fun i _ => by positivity), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Real.log_div (by positivity) (by positivity)]
  unfold kernel
  rw [div_pow, sq_abs]
  congr 1
  field_simp

private theorem spectral_le (A B : Matrix V V ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ t : ℝ, 0 < t → ‖(shifted A t).det‖ ≤ ‖(shifted B t).det‖) :
    traceAbs A ≤ traceAbs B := by
  have hs (M : Matrix V V ℂ) (hm : M.IsHermitian) :
      traceAbs M = ∑ i, |hm.eigenvalues i| := by
    simp [traceAbs, hm.roots_charpoly_eq_eigenvalues, Multiset.map_map,
      Finset.sum_map_val]
  rw [hs A ha, hs B hb]
  apply sum_comparison _ _ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  intro t ht
  rw [log_identity A ha t ht, log_identity B hb t ht]
  exact sub_le_sub (Real.log_le_log
    (pow_pos (norm_pos_iff.mpr (shifted_unit A ha t ht).ne_zero) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2)) le_rfl

end Spectral

private def signC (b : Bool) : ℂ := if b then 1 else -1

private def twist (s : V → Bool) (A : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  (t : ℂ) • (1 : Matrix V V ℂ) + diagonal (fun i => signC (s i)) * A

private lemma twist_det (E : V → V → Prop) (s : V → Bool)
    (hs : ∀ i j, E i j → s i ≠ s j) (p : V → V → ℝ) (t : ℝ) :
    (twist s (magnetic E p) t).det = (shifted (magnetic E p) t).det := by
  let d := fun i => if s i then (1 : ℂ) else Complex.I
  have hm : twist s (magnetic E p) t * diagonal d =
      diagonal d * shifted (magnetic E p) t := by
    unfold twist shifted
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    congr 1
    ext i j
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, magnetic]
    split
    next he =>
      have h := hs i j he
      cases hi : s i <;> cases hj : s j <;> simp [d, signC, hi, hj] at h ⊢
      all_goals ring_nf <;> simp [Complex.I_sq]
    · simp
  have hdet := congrArg Matrix.det hm
  rw [det_mul, det_mul, mul_comm _ (shifted _ _).det] at hdet
  refine mul_right_cancel₀ ?_ hdet
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by unfold d; split <;> simp)

private lemma twist_adj (E : V → V → Prop) (s : V → Bool)
    (hs : ∀ i j, E i j → s i ≠ s j) (p : V → V → ℝ)
    (ha : (magnetic E p).IsHermitian) (t : ℝ) :
    (twist s (magnetic E p) t)ᴴ = twist (fun i => !(s i)) (magnetic E p) t := by
  unfold twist
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t,
    conjTranspose_mul, ha.eq, diagonal_conjTranspose]
  congr 1
  ext i j
  simp only [mul_diagonal, diagonal_mul, magnetic, Pi.star_apply]
  split
  next he =>
    have h := hs i j he
    cases hi : s i <;> cases hj : s j <;> simp [hi, hj, signC] at h ⊢
  · simp

private def score (E : V → V → Prop) (s : V → Bool) (t : ℝ) (p : V → V → ℝ) :=
  ‖(twist s (magnetic E p) t).det‖

private def copies {n : ℕ} (e : Fin n ⊕ Fin n ≃ V) (a : Fin n → V)
    (p : V → V → ℝ) (x y : V) : ℝ :=
  match e.symm x, e.symm y with
  | .inl i, .inl j => p (a i) (a j)
  | .inr i, .inr j => p (a i) (a j)
  | _, _ => 0

private def pull {ι : Type} {α : Type} (a : ι → V) (p : V → V → α) :=
  fun i j => p (a i) (a j)

section Cut

variable {E F : V → V → Prop} {s : V → Bool} {u v : V}
variable (m : Mirror E F s u v)

private def left := m.e ∘ Sum.inl
private def right := m.e ∘ Sum.inr

private def bridge (p : V → V → ℝ) : Matrix (Fin m.n) (Fin m.n) ℂ :=
  diagonal (fun i => magnetic E p (left m i) (right m i))

private def half (p : V → V → ℝ) (t : ℝ) :=
  twist (s ∘ left m) (magnetic (pull (left m) E) (pull (left m) p)) t

private def other (p : V → V → ℝ) (t : ℝ) :=
  twist (s ∘ right m) (magnetic (pull (right m) E) (pull (right m) p)) t

omit [Fintype V] [DecidableEq V] in
private lemma bridge_mul (p : V → V → ℝ) :
    (bridge m 0)ᴴ * bridge m p = bridge m p ∧
    (bridge m p)ᴴ * bridge m p = bridge m 0 := by
  constructor <;> unfold bridge <;> rw [diagonal_conjTranspose, diagonal_mul_diagonal] <;>
    congr 1 <;> funext i <;> simp only [Pi.star_apply, magnetic] <;> split
  all_goals simp [← Complex.exp_conj, ← Complex.exp_add]

private lemma score_blocks (sym : ∀ x y, E x y → E y x)
    (p : V → V → ℝ) (hp : ∀ x y, p y x = -p x y) (t : ℝ) :
    score E s t p = ‖(fromBlocks (half m p t) (bridge m p)
      (-(bridge m p)ᴴ) (other m p t)).det‖ := by
  unfold score
  rw [← det_submatrix_equiv_self m.e]
  congr 2
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases he : E (m.e (.inl i)) (m.e (.inl j)) <;>
        simp [half, twist, one_apply, magnetic, diagonal_mul, pull, left, he]
    | inr j =>
      simp only [submatrix_apply, twist, Matrix.add_apply, Matrix.smul_apply, one_apply,
        Equiv.apply_eq_iff_eq, reduceCtorEq, if_false, smul_zero, zero_add, diagonal_mul, fromBlocks_apply₁₂,
        bridge, diagonal_apply, left, right, Function.comp_apply]
      by_cases he : E (m.e (.inl i)) (m.e (.inr j))
      · obtain ⟨rfl, hc⟩ := m.cut i j he
        simp [hc, signC]
      · by_cases hij : i = j
        · subst j
          simp [magnetic, he]
        · simp [magnetic, he, hij]
  | inr i =>
    cases j with
    | inr j =>
      by_cases he : E (m.e (.inr i)) (m.e (.inr j)) <;>
        simp [other, twist, one_apply, magnetic, diagonal_mul, pull, right, he]
    | inl j =>
      simp only [submatrix_apply, twist, Matrix.add_apply, Matrix.smul_apply, one_apply,
        Equiv.apply_eq_iff_eq, reduceCtorEq, if_false, smul_zero, zero_add, diagonal_mul, fromBlocks_apply₂₁,
        Matrix.neg_apply, conjTranspose_apply, bridge, diagonal_apply, left, right, Function.comp_apply]
      have h := herm E sym p hp
      have h' := h.apply (m.e (.inr i)) (m.e (.inl j))
      by_cases he : E (m.e (.inl j)) (m.e (.inr i))
      · obtain ⟨rfl, hc⟩ := m.cut j i he
        simp [m.colours, hc, signC, h']
      · have hn := mt (sym _ _) he
        by_cases hij : j = i
        · subst i
          simp [magnetic, he, hn]
        · simp [magnetic, hn, hij]

private theorem reflect_score (sym : ∀ x y, E x y → E y x)
    (hs : ∀ x y, E x y → s x ≠ s y)
    (p : V → V → ℝ) (hp : ∀ x y, p y x = -p x y) (t : ℝ) (ht : 0 < t) :
    score E s t p ^ 2 ≤ score E s t (copies m.e (left m) p) *
      score E s t (copies m.e (right m) p) := by
  have hem : pull (right m) E = pull (left m) E := by
    funext i j
    exact propext (m.edges i j).symm
  have hsm : s ∘ right m = fun i => !(s (left m i)) := funext m.colours
  have hunit (a : Fin m.n → V) :
      IsUnit (twist (s ∘ a) (magnetic (pull a E) (pull a p)) t).det := by
    rw [twist_det (pull a E) (s ∘ a) (fun i j => hs (a i) (a j))]
    exact shifted_unit _ (herm (pull a E) (fun i j => sym (a i) (a j)) (pull a p)
      (fun i j => hp (a i) (a j))) t ht
  have hc (a : Fin m.n → V) :
      score E s t (copies m.e a p) =
        ‖(fromBlocks (half m (copies m.e a p) t) (bridge m 0)
        (-(bridge m 0)ᴴ) (other m (copies m.e a p) t)).det‖ := by
    have hp' : ∀ x y, copies m.e a p y x = -copies m.e a p x y := by
      intro x y
      unfold copies
      cases m.e.symm x <;> cases m.e.symm y
      · exact hp _ _
      · simp
      · simp
      · exact hp _ _
    have hd : bridge m (copies m.e a p) = bridge m 0 := by
      simp [bridge, magnetic, copies, left, right]
    rw [score_blocks m sym _ hp' t, hd]
  have hc' (a : Fin m.n → V) :
      pull (left m) (copies m.e a p) = pull a p ∧
      pull (right m) (copies m.e a p) = pull a p := by
    constructor <;> funext i j <;> simp [pull, copies, left, right]
  have hadj (a : Fin m.n → V) :
      (twist (s ∘ left m) (magnetic (pull (left m) E) (pull a p)) t)ᴴ =
      twist (s ∘ right m) (magnetic (pull (right m) E) (pull a p)) t := by
    rw [hem, hsm]
    exact twist_adj _ _ (fun i j => hs (left m i) (left m j)) _
      (herm _ (fun i j => sym (left m i) (left m j)) _ (fun i j => hp (a i) (a j))) _
  have hg := block_reflect (half m p t) (other m p t) (bridge m 0) (bridge m p)
    (hunit (left m)) (hunit (right m))
  have hd := (bridge_mul m p).1
  have hd' : (bridge m p)ᴴ * bridge m 0 = (bridge m p)ᴴ := by
    simpa using congrArg Matrix.conjTranspose hd
  have hzero : (bridge m 0)ᴴ = bridge m 0 := by
    unfold bridge
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply, magnetic]
    split <;> simp
  rw [hd, hd', (bridge_mul m 0).1, (bridge_mul m p).2] at hg
  rw [score_blocks m sym _ hp t, hc, hc]
  unfold half other at hg ⊢
  rw [(hc' _).1, (hc' _).2, (hc' _).1, (hc' _).2, hzero]
  rw [hadj (left m), ← hadj (right m), conjTranspose_conjTranspose] at hg
  rw [← hadj (right m)]
  exact hg

end Cut

section Maximize

private def mass (p : V → V → ℝ) := ∑ i, ∑ j, (p i j) ^ 2

omit [DecidableEq V] in
private lemma mass_split {n : ℕ} (e : Fin n ⊕ Fin n ≃ V) (p : V → V → ℝ) :
    mass p = mass (pull (e ∘ Sum.inl) p) + mass (pull (e ∘ Sum.inr) p) +
      (∑ i, ∑ j, (p (e (.inl i)) (e (.inr j))) ^ 2) +
      ∑ i, ∑ j, (p (e (.inr i)) (e (.inl j))) ^ 2 := by
  have h (f : V → ℝ) : ∑ x, f x = (∑ i, f (e (.inl i))) + ∑ i, f (e (.inr i)) := by
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  unfold mass pull
  simp only [h, Finset.sum_add_distrib, Function.comp_apply]
  ring

omit [DecidableEq V] in
private lemma mass_decrease {E F : V → V → Prop} {s : V → Bool} {u v : V}
    (m : Mirror E F s u v) (p : V → V → ℝ) (hp : ∀ i j, p j i = -p i j) (hn : p u v ≠ 0) :
    mass (copies m.e (left m) p) + mass (copies m.e (right m) p) < mass p + mass p := by
  have hcopy (a : Fin m.n → V) : mass (copies m.e a p) = 2 * mass (pull a p) := by
    rw [mass_split m.e]
    simp [copies, mass, pull, two_mul]
  have hh : 0 < ∑ i, ∑ j, (p (m.e (.inl i)) (m.e (.inr j))) ^ 2 := by
    obtain ⟨i,j,hh⟩ := m.hit
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero ?_⟩⟩
    rcases hh with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · rwa [← hu, ← hv]
    · rwa [← hv, ← hu, hp u v, neg_ne_zero]
  have hh' : 0 ≤ ∑ i, ∑ j, (p (m.e (.inr i)) (m.e (.inl j))) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hcopy, hcopy, mass_split m.e p]
  unfold left right
  linarith

private def valid (E F : V → V → Prop) (S : Finset ℝ) (p : V → V → ℝ) :=
  (∀ i j, p i j ∈ S) ∧ (∀ i j, p j i = -p i j) ∧
    ∀ i j, p i j ≠ 0 → E i j ∧ F i j

omit [Fintype V] [DecidableEq V] in
private lemma valid_copy {E F : V → V → Prop} {s : V → Bool} {u v : V}
    (m : Mirror E F s u v) {S : Finset ℝ} (hz : 0 ∈ S) {p : V → V → ℝ}
    (hp : valid E F S p) (a : Fin m.n → V) (ha : a = left m ∨ a = right m) :
    valid E F S (copies m.e a p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold copies
    cases m.e.symm x <;> cases m.e.symm y
    · exact hp.1 _ _
    · exact hz
    · exact hz
    · exact hp.1 _ _
  · intro x y
    unfold copies
    cases m.e.symm x <;> cases m.e.symm y
    · exact hp.2.1 _ _
    · simp
    · simp
    · exact hp.2.1 _ _
  · intro x y
    obtain ⟨i,rfl⟩ := m.e.surjective x
    obtain ⟨j,rfl⟩ := m.e.surjective y
    cases i <;> cases j <;> simp only [copies, Equiv.symm_apply_apply, ne_eq]
    · intro hn
      obtain ⟨he,hf⟩ := hp.2.2 _ _ hn
      rcases ha with rfl | rfl
      · exact ⟨he,hf⟩
      · exact ⟨(m.edges _ _).mpr he, (m.marks _ _).mpr hf⟩
    · simp
    · simp
    · intro hn
      obtain ⟨he,hf⟩ := hp.2.2 _ _ hn
      rcases ha with rfl | rfl
      · exact ⟨(m.edges _ _).mp he, (m.marks _ _).mp hf⟩
      · exact ⟨he,hf⟩

private theorem maximize (E F : V → V → Prop) (s : V → Bool)
    (sym : ∀ x y, E x y → E y x) (hs : ∀ x y, E x y → s x ≠ s y)
    (cover : ∀ u v, E u v → F u v → Nonempty (Mirror E F s u v))
    (p : V → V → ℝ) (hp : ∀ i j, p j i = -p i j)
    (hsupp : ∀ i j, p i j ≠ 0 → E i j ∧ F i j) (t : ℝ) (ht : 0 < t) :
    score E s t p ≤ score E s t 0 := by
  let S := insert (0 : ℝ) (Finset.univ.image (fun ij : V × V => p ij.1 ij.2))
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  let W := Finset.univ.image (fun q : V → V → S => fun i j => (q i j : ℝ))
  let U := W.filter (valid E F S)
  have mem (q : V → V → ℝ) : q ∈ U ↔ valid E F S q := by
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    exact Finset.mem_image.mpr ⟨fun i j => ⟨q i j, h.1 i j⟩, Finset.mem_univ _, rfl⟩
  have hpu : p ∈ U := (mem _).mpr ⟨fun i j => Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩), hp, hsupp⟩
  let d := score E s t
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image U d ⟨p,hpu⟩
  let M := U.filter (fun r => d r = d q)
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image M mass
    ⟨q, Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨hru,hrq⟩ := Finset.mem_filter.mp hr
  have hrv := (mem _).mp hru
  suffices r = 0 by
    change d p ≤ d 0
    rw [← this, hrq]
    exact hmax p hpu
  by_contra hne
  obtain ⟨u,v,huv⟩ : ∃ u v, r u v ≠ 0 := by
    by_contra! h
    exact hne (funext fun i => funext (h i))
  obtain ⟨he,hf⟩ := hrv.2.2 u v huv
  obtain ⟨m⟩ := cover u v he hf
  let a := copies m.e (left m) r
  let b := copies m.e (right m) r
  have ha : a ∈ U := (mem _).mpr (valid_copy m hz hrv _ (.inl rfl))
  have hb : b ∈ U := (mem _).mpr (valid_copy m hz hrv _ (.inr rfl))
  have hm : d q ^ 2 ≤ d a * d b := by
    rw [← hrq]
    exact reflect_score m sym hs r hrv.2.1 t ht
  have hn (x) : 0 ≤ d x := norm_nonneg _
  have hma := hmax a ha
  have hmb := hmax b hb
  have ea : d a = d q := by
    refine le_antisymm hma (le_of_not_gt ?_)
    intro hh
    exact (not_lt_of_ge hm) (by
      rw [sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmb (hn a))
        (mul_lt_mul_of_pos_right hh ((hn a).trans_lt hh)))
  have eb : d b = d q := by
    refine le_antisymm hmb (le_of_not_gt ?_)
    intro hh
    exact (not_lt_of_ge hm) (by
      rw [sq, ea]
      exact mul_lt_mul_of_pos_left hh ((hn b).trans_lt hh))
  exact (mass_decrease m r hrv.2.1 huv).not_ge (add_le_add
    (hmin a (Finset.mem_filter.mpr ⟨ha, ea⟩)) (hmin b (Finset.mem_filter.mpr ⟨hb, eb⟩)))

end Maximize

/-- A phase-specific version also applies if the unmarked graph has cycles,
provided the phases there are differences of a single potential. -/
theorem marked_le (E F : V → V → Prop) (s : V → Bool)
    (sym : ∀ x y, E x y → E y x) (hs : ∀ x y, E x y → s x ≠ s y)
    (hm : ∀ u v, E u v → F u v → Nonempty (Mirror E F s u v))
    (p : V → V → ℝ) (hp : ∀ i j, p j i = -p i j)
    (g : V → ℝ) (hg : ∀ i j, E i j → ¬ F i j → p i j = g i - g j) :
    traceAbs (magnetic E p) ≤ traceAbs (magnetic E 0) := by
  let q := fun i j => if E i j then p i j - g i + g j else 0
  have hq (i j) : q j i = -q i j := by
    simp only [q, show E j i ↔ E i j from ⟨sym j i, sym i j⟩]
    split
    · rw [hp i j]
      ring
    · simp
  have hsup (i j) (hn : q i j ≠ 0) : E i j ∧ F i j := by
    by_cases he : E i j
    · refine ⟨he, ?_⟩
      by_contra hc
      apply hn
      simp only [q, if_pos he, hg i j he hc]
      ring
    · simp [q, he] at hn
  rw [← gauge E p g q (fun i j he => if_pos he)]
  refine spectral_le _ _ (herm E sym q hq) (herm E sym 0 (by simp)) ?_
  intro t ht
  rw [← twist_det E s hs, ← twist_det E s hs]
  exact maximize E F s sym hs hm q hq hsup t ht

theorem proved : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R2.H1 := by
  intro H _ hc θ hθ
  obtain ⟨s, F, h, hs, hf, hm, hd, hu⟩ := hc
  let E := fun u v : verts H => IsEdge H u v
  let p := fun u v : verts H => θ u v
  have sym : ∀ u v, E u v → E v u := by
    intro u v he
    unfold E IsEdge
    rw [Finset.inter_comm]
    exact ⟨he.1.symm, he.2⟩
  have mirrors : ∀ u v, E u v → F u v → Nonempty (Mirror E F s u v) := by
    intro u v he hF
    obtain ⟨n, e, edges, marks, colours, cut, hit⟩ := hm u v he hF
    exact ⟨⟨n, e, edges, marks, colours, cut, hit⟩⟩
  have hp : ∀ i j, p j i = -p i j := fun i j => hθ i j
  obtain ⟨g, hg⟩ := forestPotential E F h sym hf hd hu p hp
  exact marked_le E F s sym hs mirrors p hp g hg

end
end FluxMirror

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R2.H1 := FluxMirror.proved
