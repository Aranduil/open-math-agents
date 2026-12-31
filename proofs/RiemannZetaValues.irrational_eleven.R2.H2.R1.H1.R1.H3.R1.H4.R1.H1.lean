import OMAReductions.R_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H3_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b81c9ac3996f05c7ebbdca6f2e237138854d2a93/proofs/RiemannZetaValues.transcendental_three.R2.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- Credit: @laurilehtinen (original port), @huurou (adaptation to this step).
-- Changed the import and the H1 reference in OMA.solution.
/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
open scoped Often
namespace Emb
lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩
lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))
lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)
variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
private theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩
public def descend : qbar →+* closureAt p := (exists_desc p κ).choose
public def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩
@[simp] public lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl
lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec
lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)
lemma galois_onto (σ : qbar →+* closureAt p) :
    ∃ g, galois p κ g = ⟨p, σ⟩ := by
  obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
  exact ⟨g, rfl⟩
lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]
lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)
lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => if_neg h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl
end Emb
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Finset Matrix Polynomial
open MatrixApprox
variable {ι R K : Type*} {n : ℕ}
section Vander
variable [CommSemiring R] (z : ι → R)
public def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)
theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl
theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _
end Vander
theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]
theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl
section Interp
variable [Field K] [Fintype ι] {z : ι → K}
open Classical in
public def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j
theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!
theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)
theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]
theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i
public def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz
end Interp
theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)
section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub
private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this
private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k
theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _
theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _
open Real (exp)
theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)
end Abv
open Real (exp)
section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}
theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)
public structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖
theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this
theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)
theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le
variable [Fintype ι]
theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]
theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)
theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2
end Norm
end OAI.NumberTheory.Transcendence.Grid
end
end
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Mv ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MvPolynomial
variable {B ι K : Type*} [Fintype B] [Fintype ι]
public def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)
theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl
theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)
section
variable [Field K]
open Classical in
public def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin (Fintype.card ι), monomial (toExp e) (∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b))
variable (z : B → ι → K) (i : B → ι)
theorem coeff_toExp_mvL (e : B → Fin (Fintype.card ι)) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]
theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin (Fintype.card ι), toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])
theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < (Fintype.card ι) := by
  have hn : 0 < (Fintype.card ι) := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt
theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * ((Fintype.card ι) - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt
theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin (Fintype.card ι), x b ^ j.val * lagrange (Fintype.card ι) (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl
variable {z}
theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin (Fintype.card ι), z b (j b) ^ k.val * lagrange (Fintype.card ι) (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander (Fintype.card ι) (z b) * lagrange (Fintype.card ι) (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]
theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)
end
open Real (exp)
theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * ((Fintype.card ι) * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Samples ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix
namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}
theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le
theorem sum_norm_eval_mvL [DecidableEq B] (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    ∑ i : B → ι, ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+3) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => norm_eval_mvL hz ht hx i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact (congrArg exp (by ring)).le
end Grid
namespace Compiler.Samples
variable {A B S T : Type}
public def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p
section
variable {W : S → B → ℂ} {x : B → ℂ} {d : ℕ} {h h' : ℝ} [Fintype S] [Fintype T]
theorem Recovers.mono {d' : ℕ} (r : Recovers d h W x) (hd : d' ≤ d) (hh : h ≤ h') :
    Recovers d' h' W x := by
  obtain ⟨a, ha, he⟩ := r
  exact ⟨a, ha.trans (Real.exp_le_exp.mpr hh), fun p hp => he p (hp.trans hd)⟩
theorem Recovers.trans {V : T → B → ℂ}
    (r : Recovers d h W x) (s : ∀ i, Recovers d h' V (W i)) :
    Recovers d (h+h') V x := by
  obtain ⟨a, ha, he⟩ := r
  choose b hb hf using s
  refine ⟨fun j => ∑ i, a i * b i j, ?_, ?_⟩
  · rw [Real.exp_add]
    refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg h'))
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
  · intro p hp
    rw [he p hp]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hf i p hp]
    simp only [Finset.mul_sum, mul_assoc]
theorem Recovers.point (i : S) : Recovers d 0 W (W i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · simp [apply_ite norm]
  · simp
variable [Fintype B]
theorem Resolves.recovers (r : Resolves d h W) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    Recovers d (h + card B * (d : ℝ) * t) W x :=
  r _ ht x hx
theorem Resolves.mono (r : Resolves d h W) (hh : h ≤ h') : Resolves d h' W :=
  fun _ ht _ hx => (r.recovers ht hx).mono le_rfl (by gcongr)
theorem Resolves.of_comp (f : T → S) (r : Resolves d h (W ∘ f)) : Resolves d h W := by
  intro t ht x hx
  exact ((r.recovers ht hx).trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)
omit [Fintype B] in
theorem Recovers.map (r : Recovers d h W x)
    (f : (B → ℂ) → (A → ℂ)) (g : A → MvPolynomial B ℂ)
    (hd : ∀ i, (g i).totalDegree ≤ 1)
    (hf : ∀ z i, eval z (g i) = f z i) :
    Recovers d h (f ∘ W) (f x) := by
  obtain ⟨a, ha, he⟩ := r
  refine ⟨a, ha, fun p hp => ?_⟩
  have e (z) : eval z (bind₁ g p) = eval (f z) p := by
    calc
      _ = eval (fun i => eval z (g i)) p := eval₂Hom_bind₁ ..
      _ = _ := by rw [show (fun i => eval z (g i)) = f z from funext (hf z)]
  rw [← e, he _ ((totalDegree_bind₁_le hd p).trans (by simpa using hp))]
  simp only [e, Function.comp_apply]
theorem Resolves.reindex [Fintype A] (r : Resolves d h W) (e : B ≃ A) :
    Resolves d h (fun i => W i ∘ e.symm) := by
  intro t ht z hz
  have s := (r.recovers (x := z ∘ e) ht (fun b => hz _)).map
    (fun q => q ∘ e.symm) (fun i => X (e.symm i))
    (by simp) (by simp)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    Fintype.card_congr e] at s
  exact s
theorem Recovers.affine (r : Recovers d h W x) (M : Matrix A B ℂ) (c : A → ℂ) :
    Recovers d h (fun i => M *ᵥ W i + c) (M *ᵥ x + c) :=
  Recovers.map r (fun z => M *ᵥ z + c) (PolyAction.affine M c)
    (PolyAction.totalDegree_affine_le M c) (PolyAction.eval_affine M c)
omit [Fintype B] in
theorem Recovers.of_comp (f : T → S) (r : Recovers d h (W ∘ f) x) : Recovers d h W x :=
  (r.trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)
theorem Resolves.prod [Fintype A] {V : S → T → A → ℂ}
    (r : Resolves d h W) (s : ∀ i, Resolves d h' (V i)) :
    Resolves d (h+h') (fun i : S × T => Sum.elim (W i.1) (V i.1 i.2)) := by
  intro t ht z hz
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz' : Sum.elim x y = z := funext (by rintro (_|_) <;> rfl)
  have r' := (r.recovers (x := x) ht (fun b => hz _)).map (fun p => Sum.elim p y)
    (Sum.elim X (fun a => C (y a))) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
  rw [hz'] at r'
  rw [Fintype.card_sum, Nat.cast_add]
  rw [show h+h' + ((card B : ℝ) + card A) * d * t =
    (h + card B * (d : ℝ) * t) + (h' + card A * (d : ℝ) * t) by ring]
  refine r'.trans (fun i => Recovers.of_comp (Prod.mk i) ?_)
  exact ((s i).recovers (x := y) ht (fun a => hz _)).map (Sum.elim (W i))
    (Sum.elim (fun b => C (W i b)) X) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
theorem Resolves.inv_of_affine [DecidableEq B] {M : Matrix B B ℂ} {c : B → ℂ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hd : 1 ≤ d) :
    ∃ N : Matrix B B ℂ, N * M = 1 := by
  have lift (x : B → ℂ) : ∃ y, M *ᵥ y = x := by
    have hx (b) : ‖(x+c) b‖ ≤ exp ‖x+c‖ :=
      (norm_le_pi_norm (x+c) b).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    obtain ⟨a, -, he⟩ := r _ (norm_nonneg _) _ hx
    refine ⟨∑ i, a i • W i, ?_⟩
    rw [Matrix.mulVec_sum]
    ext b
    have hp : (X b - C (c b)).totalDegree ≤ d :=
      (totalDegree_sub ..).trans (by simpa using hd)
    simpa [Matrix.mulVec_smul] using (he _ hp).symm
  let Id : Matrix B B ℂ := 1
  choose y hy using (fun b => lift (fun i => Id i b))
  refine ⟨Matrix.of (fun i b => y b i), mul_eq_one_comm.mpr ?_⟩
  ext i b
  exact congrFun (hy b) i
theorem Resolves.of_affine (M : Matrix B B ℂ) (c : B → ℂ) {u : ℝ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hu : 0 ≤ u)
    (hM : ∀ i j, ‖M i j‖ ≤ exp u) (hc : ∀ i, ‖c i‖ ≤ exp u) :
    Resolves d (h + card B * (d : ℝ) * (u + card B)) W := by
  classical
  intro t ht z hz
  have norm (b : B) : ‖(M *ᵥ z + c) b‖ ≤ exp (u+t+card B) := by
    have hs : ‖(M *ᵥ z) b‖ ≤ card B * exp (u+t) := by
      change ‖∑ j, M b j * z j‖ ≤ _
      have hj (j) : ‖M b j * z j‖ ≤ exp (u+t) := by
        rw [norm_mul, Real.exp_add]
        exact mul_le_mul (hM b j) (hz j) (norm_nonneg _) (Real.exp_nonneg _)
      simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
    have hc' := (hc b).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ht))
    refine (norm_add_le _ _).trans ((add_le_add hs hc').trans ?_)
    rw [Real.exp_add (u+t), mul_comm (exp (u+t))]
    simpa [add_mul] using mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (card B : ℝ)) (Real.exp_nonneg (u+t))
  have rr := r.recovers (by positivity) norm
  rw [show h + card B * (d : ℝ) * (u + card B) + card B * (d : ℝ) * t =
    h + card B * (d : ℝ) * (u+t+card B) by ring]
  by_cases hd : d = 0
  · obtain ⟨a, ha, he⟩ := rr
    refine ⟨a, ha, fun p hp => ?_⟩
    have g := he p hp
    rw [totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)] at g ⊢
    simpa only [eval_C] using g
  · obtain ⟨N, hN⟩ := r.inv_of_affine (by omega)
    have g := rr.affine N (-(N *ᵥ c))
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec,
      add_neg_cancel_right] at g
    exact g
end
open Grid
theorem resolves_grid [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
    {z : B → ι → ℂ} {h : ℝ} (hz : ∀ b, Tame h (z b)) {d : ℕ} (hd : d < card ι) :
    Resolves d (card B * (((d : ℝ)+1) * (2*h+3))) (fun i : B → ι => fun b => z b (i b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (d+1)) ≤ card ι by rw [Fintype.card_fin]; exact hd)
  let u (b) := z b ∘ e
  have hu (b) : Tame h (u b) :=
    ⟨(hz b).nonneg, fun i => (hz b).norm_le (e i),
      fun i j ne => (hz b).sep (e i) (e j) (e.injective.ne ne)⟩
  apply Resolves.of_comp (fun i : B → Fin (d+1) => e ∘ i)
  intro t ht x hx
  refine ⟨fun i => eval x (mvL u i), ?_, ?_⟩
  · have g := sum_norm_eval_mvL hu ht hx
    rw [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_add (card B : ℝ), ← mul_assoc _ (d : ℝ)] at g
    exact g
  · intro p hp
    have deg (b : B) : degreeOf b p < card (Fin (d+1)) := by
      rw [Fintype.card_fin]
      exact ((degreeOf_le_totalDegree p b).trans hp).trans_lt (Nat.lt_succ_self d)
    rw [← eval_mvL_interp (fun b => (hu b).injective) deg x]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
end Compiler.Samples
namespace Grid
theorem exists_uniform_tame {K ι B : Type*} [NormedField K] [Finite ι] [Finite B]
    {z : B → ι → K} (hz : ∀ b, Function.Injective (z b)) :
    ∃ h : ℝ, ∀ b, Tame h (z b) := by
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i : B × ι => ‖z i.1 i.2‖)).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range
    (fun i : B × ι × ι => -Real.log ‖z i.1 i.2.1 - z i.1 i.2.2‖)).bddAbove
  refine ⟨max 0 (max u v), fun b => ⟨le_max_left _ _, fun i => ?_, fun i j hij => ?_⟩⟩
  · refine le_trans ?_ (Real.add_one_le_exp _)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact ((hu ⟨(b,i), rfl⟩).trans (le_max_left u v)).trans (le_max_right ..)
  · rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr
      (sub_ne_zero.mpr ((hz b).ne hij))), neg_le]
    exact ((hv ⟨(b,i,j), rfl⟩).trans (le_max_right u v)).trans (le_max_right ..)
theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt
theorem tame_natCast (n : ℕ) : Tame n (fun i : Fin n => (i.val : ℂ)) where
  nonneg := by positivity
  norm_le i := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr i.isLt.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  sep i j h := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    (norm_natCast_sub_ge_one _ _ (mt Fin.ext h))
public def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n
theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)
theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
end Grid
namespace Compiler.Samples
open Grid
variable {A B S T : Type}
theorem Resolves.lower [Fintype B] [Fintype S] {W : S → B → ℂ} {d D : ℕ} {h : ℝ}
    (r : Resolves D h W) (hd : d ≤ D) :
    Resolves d (h + card B * (((d : ℝ)+1) * (2*(d+1 : ℝ)+3))) W := by
  classical
  have rg := resolves_grid (B := B) (fun _ => unitPoint_tame (d+1))
    (d := d) (by simp)
  rw [Nat.cast_add, Nat.cast_one] at rg
  intro t ht x hx
  refine ((rg.recovers ht hx).trans (h' := h) (fun i => ?_)).mono le_rfl (by linarith)
  exact (r.recovers (x := fun b => unitPoint (d+1) (i b)) (t := 0) le_rfl
    (fun b => by rw [Real.exp_zero]; exact unitPoint_norm _)).mono hd (by simp)
private theorem submodule_param [Fintype B] (V : Submodule ℂ (B → ℂ)) (d : ℕ)
    (h : Module.finrank ℂ V ≤ d) :
    ∃ M : Matrix B (Fin d) ℂ, ∀ x ∈ V, ∃ y, M *ᵥ y = x := by
  let e := (Module.finBasis ℂ V).equivFun
  let p : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  refine ⟨LinearMap.toMatrix' (V.subtype.comp (e.symm.toLinearMap.comp p)), ?_⟩
  intro x hx
  let y := Function.extend (Fin.castLE h) (e ⟨x,hx⟩) (fun _ => 0)
  refine ⟨y, ?_⟩
  have py : p y = e ⟨x,hx⟩ := funext fun i =>
    (Fin.castLE_injective h).extend_apply (e ⟨x,hx⟩) (fun _ => 0) i
  rw [LinearMap.toMatrix'_mulVec]
  change (e.symm (p y) : B → ℂ) = x
  rw [py, e.symm_apply_apply]
variable {G : Type} {W : S → B → ℂ} {d : ℕ} {g : ℝ}
theorem covered_of_submodules [Fintype B] [Fintype G]
    (V : G → Submodule ℂ (B → ℂ)) (c : G → B → ℂ)
    (h : ∀ j, Module.finrank ℂ (V j) ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j, W i - c j ∈ V j) :
    Covered d g W := by
  choose M hM using (fun j => submodule_param (V j) d (h j))
  refine ⟨G, inferInstance, count, M, c, fun i => ?_⟩
  obtain ⟨j, hj⟩ := cover i
  obtain ⟨y, hy⟩ := hM j _ hj
  exact ⟨j, y, (sub_eq_iff_eq_add.mp hy.symm)⟩
theorem covered_of_rank [Fintype B] [Fintype G] [Fintype A]
    (M : G → Matrix B A ℂ) (c : G → B → ℂ)
    (h : ∀ j, (M j).rank ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j x, W i = M j *ᵥ x + c j) :
    Covered d g W := by
  apply covered_of_submodules (fun j => (M j).mulVecLin.range) c h count
  intro i
  obtain ⟨j, x, hx⟩ := cover i
  exact ⟨j, x, (sub_eq_iff_eq_add.mpr hx).symm⟩
theorem Covered.mono [Fintype B] (r : Covered d g W) {d' : ℕ} {g' : ℝ}
    (hd : d ≤ d') (hg : g ≤ g') :
    Covered d' g' W := by
  obtain ⟨G, f, count, M, c, cover⟩ := r
  refine covered_of_rank M c (fun j => ?_) (count.trans hg) cover
  exact le_trans (by simpa using Matrix.rank_le_card_width (M j)) hd
theorem Covered.comp (r : Covered d g W) (f : T → S) :
    Covered d g (W ∘ f) := by
  obtain ⟨G, fin, count, M, c, cover⟩ := r
  exact ⟨G, fin, count, M, c, fun i => cover (f i)⟩
theorem covered_of_hyperplanes [Fintype B]
    (f : B → ℂ) (hf : f ≠ 0) (vals : Finset ℂ) (count : (vals.card : ℝ) ≤ g)
    (cover : ∀ i, f ⬝ᵥ W i ∈ vals) :
    Covered (card B - 1) g W := by
  classical
  let L := dotProductBilin ℂ ℂ f
  have surj : Function.Surjective L := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine ⟨Pi.single i (x / f i), ?_⟩
    change f ⬝ᵥ _ = x
    rw [dotProduct_single, mul_div_cancel₀]
    exact hi
  choose c hc using surj
  refine covered_of_submodules (fun _ : vals => L.ker) (fun x => c x) (fun _ => ?_)
    (by simpa using count) (fun i => ⟨⟨L (W i), cover i⟩, ?_⟩)
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun x => ⟨c x, hc x⟩), finrank_top, Module.finrank_self,
      Module.finrank_pi] at h
    omega
  · change L (W i - c (L (W i))) = 0
    rw [map_sub, hc, sub_self]
end Compiler.Samples
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Rank ===
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem perm_mat (e : n ≃ m) : (perm K e).mat = basisMap K e := rfl
@[simp] theorem perm_inv (e : n ≃ m) : (perm K e).inv = basisMap K e.symm := rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem map_mat (σ : F) : (G.map σ).mat = G.mat.map σ := rfl
@[simp] theorem map_inv (σ : F) : (G.map σ).inv = G.inv.map σ := rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem kronecker_mat (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).mat = G.mat ⊗ₖ H.mat := rfl
@[simp] theorem kronecker_inv (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).inv = G.inv ⊗ₖ H.inv := rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem transpose_mat (G : Coord m n K) : G.transpose.mat = G.matᵀ := rfl
@[simp] theorem transpose_inv (G : Coord m n K) : G.transpose.inv = G.invᵀ := rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem ofUnits_mat [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).mat = U := rfl
@[simp] theorem ofUnits_inv [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).inv = (↑U⁻¹) := rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal_mat (G : ι → Coord m n K) : (blockDiagonal G).mat = Matrix.blockDiagonal (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal_inv (G : ι → Coord m n K) : (blockDiagonal G).inv = Matrix.blockDiagonal (fun i => (G i).inv) := rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal'_mat (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).mat = Matrix.blockDiagonal' (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal'_inv (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).inv = Matrix.blockDiagonal' (fun i => (G i).inv) := rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem diagonal_mat [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).mat = Matrix.diagonal f := rfl
@[simp] theorem diagonal_inv [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).inv = Matrix.diagonal fun i => (f i)⁻¹ := rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem reindex_mat (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).mat = Matrix.reindex e f G.mat := rfl
@[simp] theorem reindex_inv (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).inv = Matrix.reindex f e G.inv := rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
public def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
public def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
public def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.KroneckerRank ===
section
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem piKronecker_mat (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).mat = MatrixApprox.piKronecker (fun i => (G i).mat) := rfl
@[simp] theorem piKronecker_inv (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).inv = MatrixApprox.piKronecker (fun i => (G i).inv) := rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Algebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open scoped Kronecker
open PolyAction
variable {R K : Type}
lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl
lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl
section Blocks
variable {I J L S U V W : Type}
public def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)
lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl
lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u
section
variable [Semiring R]
lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl
lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]
lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl
lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]
lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]
variable [DecidableEq S]
lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl
variable [Fintype S] [Fintype V]
lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]
lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]
lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl
end
end Blocks
variable {e : Layout} [CommRing R]
public def point (z : e.B → R) (μ : e.Memory → R) : e.MonIdx → R :=
  evalVec e.deg (Sum.elim z μ)
lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x
lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _
lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]
lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]
lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]
lemma regPoint_eq (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]
lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring
lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]
section Map
variable [CommRing K] (φ : R →+* K)
public def Control.map (ctl : e.Control R) : e.Control K where
  speed b a := φ ∘ ctl.speed b a
  pen := ctl.pen.map φ
public def Machine.map (m : e.Machine R) : e.Machine K :=
  { m with η := fun i => φ ∘ m.η i
           move := fun v a => (m.move v a).map φ
           ctl := m.ctl.map φ }
lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]
lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]
lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]
namespace Machine
variable (m : e.Machine R)
lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl
lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])
lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]
lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _
end Machine
variable (w : e.WorldData) (z : e.SampleData)
lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..
lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp
public def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j
lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl
end Map
public structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x.perm y.perm → Eq.{1} x.aff y.aff → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x y ↔ Eq.{1} x.perm y.perm ∧ Eq.{1} x.aff y.aff := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext _h0 _h1⟩
public def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]
private lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl
lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]
lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]
lemma reg_shift (d : e.B → R) :
    reg (AGL.shift d) = shiftMat d := by
  simp [reg_apply, shiftMat]
namespace Gauge
variable (g h : e.Gauge R)
public instance : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩
public instance : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩
public instance : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩
@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl
public instance : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)
section Representation
variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)
public def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]
lemma repr_def : repr ρ g = routed g.perm (fun s => ρ (g.aff s)) := rfl
end Representation
public def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g
lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl
@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := _root_.map_one _
lemma mat_mul : (g * h).mat = g.mat * h.mat := _root_.map_mul _ _ _
@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp
end Gauge
public abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R
section Twist
variable (g h : e.Gauge R) (A : e.FullMat R)
public def twist : e.FullMat R := g.mat * A * h⁻¹.mat
lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]
@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]
@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]
@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]
lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]
lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]
public def MatchAt (B : e.FullMat R) (t : e.Sector) : Prop :=
  ∀ s, reg (g.aff s) * blk A s t =
    blk B (g.perm s) (h.perm t) * reg (h.aff t)
variable {g h A} {B : e.FullMat R} {t : e.Sector}
lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp
lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s
lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]
end Twist
public abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R
public def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)
lemma worn_worn (g h : e.Dress R) (ops) :
    worn g (worn h ops) = worn (g * h) ops :=
  funext fun _ => twist_twist ..
@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _
lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl
lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..
public abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
public def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val
lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]
lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]
@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]
public def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)
omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]
lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp
public def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }
@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]
public structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)
namespace Alignment
variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)
public def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }
lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]
public def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i
public def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)
public def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩
@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl
@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl
section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a
lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl
lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']
lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp
end
lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]
end Alignment
public def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]
public def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Clock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open Real (exp log)
open MatrixApprox
variable {e : Layout}
lemma one_le_s (e : Layout) : 1 ≤ (e.s : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt e.valid.b_pos).trans e.valid.b_le
lemma log_cardB (e : Layout) : log (Fintype.card e.B) ≤ e.s :=
  (Real.log_le_self (by positivity)).trans (by exact_mod_cast e.valid.b_le)
public structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹
variable {w : e.WorldData} {R : ℝ}
namespace Net
variable (f : Net w R)
public def chart (v : Bool) (j : e.J) : GL e.B ℂ :=
  w.P v * glCast ℂ (f.F v j)
public def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j
public def hop (v : Bool) (i j : e.J) : GL e.B ℂ :=
  f.chart (!v) i * (f.chart v j)⁻¹
public def move (v : Bool) (a : e.B) : e.MoveMat ℂ :=
  w.fromFrames v f.F (f.U v a)
public structure Local (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  step : m.move = f.move
include f
lemma range_one : 1 ≤ R := e.one_le_s.trans f.wide
lemma log_le : log (Fintype.card e.B) ≤ R := e.log_cardB.trans f.wide
lemma bound_chart (v j) : GLBound (3*R) (f.chart v j) :=
  ((f.valid.P_bound v).mul (f.bounded v j).complex).mono (by linarith [f.wide, f.log_le])
lemma port_eq {v a i j} (h : f.U v a i j ≠ 0) :
    f.port (!v) i = f.port v j := by
  rw [port, port, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  simpa only [map_mul, map_inv] using (f.active v a i j h).symm
lemma hop_eq (v i j) :
    f.hop v i j = w.action v (f.F (!v) i * (f.F v j)⁻¹) := by
  simp [hop, chart, World.action, mul_assoc]
lemma blk_move (v a i j) :
    blk (f.move v a) i j = f.U v a i j • registerMat e (f.hop v i j).val := by
  rw [hop_eq]
  rfl
lemma blk_step {m} (hm : f.Local m) (v a s t) :
    blk (m.op (.step v a)) s t =
      if s.1 = t.1 then f.U v a s.2 t.2 • registerMat e (f.hop v s.2 t.2).val
      else 0 := by
  rw [Machine.op, blk_copied, hm.step, blk_move]
end Net
lemma exists_net {u precision} (hw : w.Valid) (hr : (e.s : ℝ) ≤ R)
    (h : w.LocalAt u R precision) :
    ∃ f : Net w R, ∀ v a,
      Near (e.moveRank e.B e.J) (-precision) (w.atPlace refHom u v a) (f.move v a) := by
  obtain ⟨F, hf, hu⟩ := h
  choose U hU hn using hu
  exact ⟨⟨F, U, hr, hf, hw, hU⟩, hn⟩
public def Machine.nudge (m : e.Machine ℂ) (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) :
    e.Machine ℂ :=
  { m with tagLabel := fun i => m.tagLabel i + reduce e.n (d i)
           η := fun i => m.η i - P • frac e.n (d i) }
lemma Net.Local.nudge {f : Net w R} {m} (hm : f.Local m) (P d) :
    f.Local (m.nudge P d) :=
  ⟨hm.handle, hm.r, hm.step⟩
namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)
public def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))
public def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)
public def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))
public def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]
public def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp
public def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩
lemma bound_jump (v s) : VecSmall (-8 * R) (frac e.n (jump f d v s)) := by
  rw [jump, frac_gsmul]
  exact ((sawVec_bound _ _).gsmul (f.bounded v s.2).complex).mono (by linarith [f.log_le])
lemma bound_offset (v s) : VecSmall 0 (offset f d v s) :=
  ((bound_jump f d v s).gsmul (f.valid.P_bound v)).neg.mono (by
    linarith [f.wide, f.log_le, f.range_one])
lemma offset_eq (v s) :
    offset f d v s = -(f.chart v s.2 •
      frac e.n (sawVec (10 * R) (tick d (f.port v s.2) s.1))) := by
  rw [offset, jump, frac_gsmul, Net.chart, mul_smul]
lemma perm_fst (v s) :
    (perm f d v s).1 = slot d R (f.port v s.2) s.1 := rfl
@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl
lemma perm_u (v s) :
    (perm f d v s).1.u =
      s.1.u + (w.handle v s.2)⁻¹ • reduce e.n (jump f d v s) := by
  rw [jump, reduce_gsmul, ← mul_smul]
  have h : (w.handle v s.2)⁻¹ * glCast e.Z (f.F v s.2) = (f.port v s.2)⁻¹ := by
    simp [Net.port]
  rw [h]
  rfl
@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl
@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl
@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl
variable {m : e.Machine ℂ} (hm : f.Local m)
public def Safe (m : e.Machine ℂ) (a : e.Inst) (t : e.Sector) : Prop :=
  MatchAt (dress f d a.dst) (dress f d a.src)
    (m.op a) ((m.nudge (w.P false) d).op a) t
lemma write (m : e.Machine ℂ) (t) : Safe f d m .write t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  apply point_ext; intro z μ
  simp only [Inst.dst, Inst.src, dress_aff, Equiv.Perm.one_apply,
    ← mulVec_mulVec, reg_point, write_point, AGL.act_shift]
  rw [add_right_comm]
  rfl
include hm
lemma step (v i t) : Safe f d m (.step v i) t := by
  intro s
  simp only [Inst.src, Inst.dst, dress_aff, dress_perm, f.blk_step hm,
    f.blk_step (hm.nudge _ _), perm_snd, perm_fst]
  by_cases hu : f.U v i s.2 t.2 = 0
  · simp [hu]
  have hp := f.port_eq hu
  simp only [hp, Equiv.apply_eq_iff_eq]
  split
  case isFalse => simp
  rename_i hst
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, regPoint_eq, AGL.act_shift, mulVec_add,
    ← gsmul]
  rw [offset_eq, offset_eq, hst, hp, Net.hop, mul_smul, mul_smul]
  simp
lemma perm_position (v s) :
    m.position v (perm f d v s) = m.position v s + reduce e.n (jump f d v s) := by
  simp only [Machine.position, hm.handle, perm_u, perm_snd, ← gsmul,
    smul_add, smul_inv_smul]
lemma scan_at (b i t)
    (he : ((m.position true (perm f d true t) m.r).val : ℤ) =
      (m.position true t m.r).val + jump f d true t m.r) :
    Safe f d m (.scan b i) t := by
  let πt := perm f d true t
  have hc : m.scanCarry b i πt = m.scanCarry b i t + jump f d true t m.r := by
    have hx : ((m.position true πt m.r).val : ℂ) =
        ((m.position true t m.r).val : ℂ) + jump f d true t m.r := by
      exact_mod_cast he
    rw [Machine.scanCarry, Machine.scanCarry, hx,
        show πt.1.guess = t.1.guess from rfl]
    abel
  have hr (x : e.B → ℂ) : (w.P true • x) m.r = x m.r := by
    rw [hm.r]; exact f.valid.reader x
  have hd : (e.n : ℂ) * offset f d true t m.r = -(jump f d true t m.r : ℂ) := by
    rw [offset, Pi.neg_apply, hr, mul_neg, cast_mul_frac]
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  change reg (AGL.shift (offset f d true t)) * m.scanMat b i t =
    m.scanMat b i πt * reg (AGL.shift (offset f d true t))
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, Machine.scan_point, AGL.act_shift]
  rw [Pi.add_apply, mul_add, hd, hc]
  rw [add_add_add_comm _ (- _), neg_add_cancel, add_zero]
lemma scan (b i) :
    Mostly (exp (-R)) (Safe f d m (.scan b i)) := by
  have hv := mostly_val (perm f d true)
    (fun t => m.position true t m.r)
    (fun t => jump f d true t m.r)
    (fun t => congrFun (perm_position f d hm true t) m.r)
    (by simp)
    (δ := exp (-8 * R))
    (fun t => by simpa only [norm_frac] using bound_jump f d true t m.r)
  exact (hv.imp (scan_at f d hm b i)).mono (Real.exp_le_exp.mpr (by linarith [f.range_one]))
lemma pulse_tick (b t) :
    tick d (f.port false t.2) (m.pulsePerm b t).1 =
      tick d (f.port false t.2) t.1 +
      reduce e.n ((f.F false t.2)⁻¹ • signed b (d t.1.tag)) := by
  rw [tick, tick, Machine.pulsePerm_S, Machine.pulsePerm_tag, hm.handle,
    add_mulVec, smul_add, reduce_gsmul, reduce_signed, map_inv]
  rw [add_right_inj]
  rw [Net.port, mul_smul]
  cases b <;> simp only [signed_false, signed_true, neg_mulVec, ← gsmul, smul_neg, smul_inv_smul]
lemma pulse_at (b t)
    (he : jump f d false (m.pulsePerm b t) = jump f d false t + signed b (d t.1.tag)) :
    Safe f d m (.pulse b) t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  simp only [Inst.src, Inst.dst]
  refine match_routed ?_ ?_
  · simp only [dress_perm]
    refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
    · rw [Machine.pulsePerm_u, perm_u, perm_u, he, Machine.pulsePerm_u]
      simp only [Machine.nudge, perm_snd, Machine.pulsePerm_j,
        show (perm f d false t).1.tag = t.1.tag from rfl, hm.handle, reduce_add, reduce_signed,
        ← gsmul, smul_add, smul_signed, signed_add]
      abel
    · rw [Machine.pulsePerm_S]
      change (m.pulsePerm b t).1.S = _
      rw [Machine.pulsePerm_S]
      rfl
  · apply point_ext
    intro z μ
    simp only [dress_aff, dress_perm, ← mulVec_mulVec, reg_point, shift_point, AGL.act_shift,
      Machine.nudge, show (perm f d false t).1.tag = t.1.tag from rfl]
    rw [offset, he, frac_add, frac_signed, smul_add, smul_signed, offset]
    apply congrArg (fun z => point z μ)
    cases b <;> simp only [signed_false, signed_true] <;> abel
lemma pulse (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (b) :
    Mostly (exp (-R)) (Safe f d m (.pulse b)) := by
  have logb := f.log_le
  have hr := f.range_one
  refine Mostly.mono (Mostly.imp (mostly_sawVec (r := 10 * R) (by linarith)
    (s := -50 * R) (m.pulsePerm b)
    (fun t => tick d (f.port false t.2) t.1)
    (fun t => (f.F false t.2)⁻¹ • signed b (d t.1.tag))
    (fun t => pulse_tick f d hm b t)
    (fun t => rfl)
    ?_) ?_) (Real.exp_le_exp.mpr (by linarith))
  · intro t
    rw [frac_gsmul, frac_signed]
    exact (((hd _).signed b).gsmul (f.bounded false t.2).inv.complex).mono (by linarith)
  · intro t ht
    apply pulse_at f d hm
    rw [jump, ht, Machine.pulsePerm_j, smul_add, smul_inv_smul]
    rfl
lemma safe (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (a : e.Inst) :
    Mostly (exp (-R)) (Safe f d m a) := by
  cases a with
  | step v i => exact mostly_all (by positivity) (step f d hm v i)
  | scan b i => exact scan f d hm b i
  | write => exact mostly_all (by positivity) (write f d m)
  | pulse b => exact pulse f d hm hd b
end ClockShift
lemma lowRank_of_match {K : Type} [Field K] {A B : e.FullMat K} {g h : e.Gauge K} {δ : ℝ}
    (hm : Mostly δ (MatchAt g h A B)) :
    LowRank (δ * Fintype.card e.Full) (twist g h A - B) := by
  obtain ⟨s, hs, hm⟩ := hm
  let bad : Finset e.Full := (s.map h.perm.toEmbedding) ×ˢ Finset.univ
  refine (LowRank.of_cols (· ∈ bad) ?_).mono ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ hj
    obtain ⟨t, rfl⟩ := h.perm.surjective j
    have ht : t ∉ s := fun ht => hj (Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (congrFun (congrFun ((hm t ht).twist_eq i) u) v)
  · rw [Fintype.card_coe, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    unfold bad
    rw [Finset.card_product, Finset.card_map, Finset.card_univ, Nat.cast_mul]
    gcongr
public structure Gauge.Tame {K : Type} [NormedField K] (g : e.Gauge K) (r : ℝ) : Prop where
  linear (s) : GLBound r (g.aff s).lin
  offset (s) : VecSmall r (g.aff s).offset
  offsetInv (s) : VecSmall r (g.aff s)⁻¹.offset
namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}
lemma mono (hg : g.Tame r) (hrq : r ≤ q) : g.Tame q where
  linear s := (hg.linear s).mono hrq
  offset s := (hg.offset s).mono hrq
  offsetInv s := (hg.offsetInv s).mono hrq
lemma inv (hg : g.Tame r) : g⁻¹.Tame r where
  linear s := (hg.linear _).inv
  offset s := hg.offsetInv _
  offsetInv s := by rw [Gauge.aff_inv, inv_inv]; exact hg.offset _
lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← _root_.map_inv]; exact VecSmall.zero
lemma one : (1 : e.Gauge K).Tame 0 :=
  of_linear (fun _ => 1) (fun _ => GLBound.one) (fun _ => rfl)
lemma of_shift (hr : 0 ≤ r) (x : e.Sector → e.B → K) (hb : ∀ s, VecSmall r (x s))
    (ha : ∀ s, g.aff s = AGL.shift (x s)) : g.Tame r where
  linear s := by rw [ha]; exact GLBound.one.mono hr
  offset s := by rw [ha]; exact hb s
  offsetInv s := by rw [ha, ← AGL.shift_neg]; exact (hb s).neg
lemma mul (hg : g.Tame r) (hh : h.Tame q) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (g*h).Tame (r + q + 2 * e.s) := by
  have logb := e.log_cardB
  have hs := e.one_le_s
  constructor
  · intro i
    exact ((hg.linear _).mul (hh.linear _)).mono (by linarith)
  · intro i
    exact (((hh.offset i).gsmul (hg.linear _)).add (hg.offset _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
  · intro i
    rw [Gauge.aff_mul, _root_.mul_inv_rev]
    exact (((hg.offsetInv _).gsmul (hh.linear _).inv).add (hh.offsetInv _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
end Gauge.Tame
lemma tiny_nudge {m} {f : Net w R} (hm : f.Local m)
    {d} (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) :
    ∃ g : e.Dress ℂ, (∀ v, (g v).Tame 0) ∧
      ∀ a, LowRank (exp (-R) * Fintype.card e.Full)
        (worn g m.op a - (m.nudge (w.P false) d).op a) :=
  ⟨ClockShift.dress f d,
    fun v => Gauge.Tame.of_shift le_rfl _ (ClockShift.bound_offset f d v) (fun _ => rfl),
    fun a => lowRank_of_match (ClockShift.safe f d hm hd a)⟩
public structure Lifts (m : e.Machine ℂ) (R : ℝ) where
  x : e.SampleIdx → e.B → ℤ
  lifts : ∀ i, reduce e.n (x i) = m.tagLabel i
  bounded : ∀ i, VecSmall R (frac e.n (x i))
public def Lifts.point {m : e.Machine ℂ} (l : Lifts m R) (P : GL e.B ℂ)
    (i : e.SampleIdx) : e.B → ℂ :=
  SumPoint P e.n (m.η i) (l.x i)
public def Tile.addend {r} (t : e.Tile r) (b : Bool) (W : e.B → ℂ) : e.B → ℂ :=
  (glCast ℂ t.frame)⁻¹ • signed b W + fun i => (t.carry i : ℂ)
public def flatBlock (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (W : e.B → ℂ) :
    e.Inst → Matrix e.MonIdx e.MonIdx ℂ
  | .step .. => 1
  | .write => writeMat ((P * glCast ℂ t.frame)⁻¹.val * m.ctl.pen)
  | .pulse b => shiftMat (t.addend b W)
  | .scan b a => readMat (m.scanM b a * (glCast ℂ t.frame).val)
      ((e.n * ((t.carry m.r : ℂ) - t.guess.val)) • m.ctl.speed b a)
namespace Net
variable (f : Net w R)
public def liftPort (v : Bool) (s : e.Sector) : e.B → ℤ :=
  vals (f.port v s.2 • s.1.u)
public def flat : e.Dress ℂ :=
  fun v => ⟨1, fun s => ⟨(f.chart v s.2)⁻¹, frac e.n (f.liftPort v s)⟩⟩
lemma act_flat (v s z) :
    ((f.flat v).aff s).act z = (f.chart v s.2)⁻¹ • z + frac e.n (f.liftPort v s) := rfl
lemma tame_flat (v) : (f.flat v).Tame (5 * R) := by
  have hr := f.range_one
  constructor
  · exact fun s => (f.bound_chart v s.2).inv.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by linarith)
  · intro s
    rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul (f.bound_chart v s.2).inv.inv).neg.mono (by
      linarith [f.log_le])
lemma flat_worn (m : e.Machine ℂ) (a s t) :
    blk (worn f.flat m.op a) s t =
      reg ((f.flat a.dst).aff s) * blk (m.op a) s t * reg ((f.flat a.src).aff t)⁻¹ :=
  blk_twist (f.flat a.dst) (f.flat a.src) (m.op a) s t
lemma flat_eq (m : e.Machine ℂ) (a s t) {B}
    (h : reg ((f.flat a.dst).aff s) * blk (m.op a) s t =
      B * reg ((f.flat a.src).aff t)) :
    blk (worn f.flat m.op a) s t = B := by
  rw [flat_worn, h, mul_assoc, ← _root_.map_mul]; simp
lemma carried (v j) {x : e.B → ℤ} (hx : VecSmall (6 * R) (frac e.n x))
    (g : e.Carry) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j ∧ τ.carry = excess e.n x ∧ τ.guess = g := by
  have hr := f.range_one
  refine ⟨⟨f.F v j, excess e.n x, g, (f.bounded v j).mono (by linarith),
      (excess_bound hx).mono ?_⟩, rfl, rfl, rfl⟩
  rw [max_eq_right (by linarith : 0 ≤ 6 * R)]
  linarith
lemma blank (v j) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j := by
  obtain ⟨τ, hτ, -⟩ := f.carried v j (x := 0) (by rw [frac_zero]; exact VecSmall.zero)
    (Classical.ofNonempty)
  exact ⟨τ, hτ⟩
variable {m : e.Machine ℂ} (l : Lifts m R)
public def Colored (a : e.Inst) : Prop :=
  ∀ s t, blk (m.op a) s t ≠ 0 → s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a
lemma colored_write : f.Colored l .write := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  obtain ⟨τ, hτ⟩ := f.blank false t.2
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, if_pos rfl, flatBlock, hτ, one_smul]
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, write_point, reg_point, act_flat, smul_add, Inst.dst, Inst.src]
  rw [add_right_comm]
  rfl
variable (hm : f.Local m)
include hm
lemma colored_step (v i) : f.Colored l (.step v i) := by
  intro s t h
  rw [f.blk_step hm] at h
  have hst : s.1 = t.1 := by by_contra hn; simp [hn] at h
  have hu : f.U v i s.2 t.2 ≠ 0 := by intro hn; simp [hn] at h
  obtain ⟨τ, -⟩ := f.blank v t.2
  refine ⟨by rw [hst], τ, f.U v i s.2 t.2, ?_⟩
  apply f.flat_eq
  rw [f.blk_step hm, if_pos hst, flatBlock, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  apply congrArg (f.U v i s.2 t.2 • ·)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, regPoint_eq, reg_point, reg_point, act_flat, act_flat, Inst.dst,
    Inst.src, ← gsmul, hop, mul_smul, inv_smul_smul, liftPort, liftPort, f.port_eq hu, hst]
lemma colored_scan (b a) : f.Colored l (.scan b a) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.F true t.2 • f.liftPort true t
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_gsmul]
    exact ((vals_bound _).gsmul (f.bounded true t.2).complex).mono (by
      linarith [f.log_le, f.range_one])
  have hx' : reduce e.n x = m.position true t := by
    unfold x
    rw [reduce_gsmul, liftPort, reduce_vals, port, mul_smul, smul_inv_smul,
      Machine.position, hm.handle]
    rfl
  obtain ⟨τ, hτ, hc, hg⟩ := f.carried true t.2 hx (t.1.guess b a)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, if_pos rfl, flatBlock, hτ, hc, hg, one_smul]
  apply point_ext; intro z μ
  have hr (y : e.B → ℂ) : (w.P true • y) m.r = y m.r := by
    rw [hm.r]; exact f.valid.reader y
  have hz : glCast ℂ (f.F true t.2) • (((f.flat true).aff t).act z) =
      SumPoint (w.P true) e.n z x := by
    unfold x
    rw [act_flat, chart, _root_.mul_inv_rev, mul_smul, smul_add, smul_inv_smul, sumPoint_def,
      frac_gsmul]
  rw [Inst.dst, Inst.src, ← mulVec_mulVec, ← mulVec_mulVec, Machine.scan_point, reg_point,
    reg_point, read_point, ← mulVec_mulVec, ← gsmul, hz, Machine.scanM_mulVec,
    scan_read m b a hr hx', mul_add, add_smul]
lemma colored_pulse (b) : f.Colored l (.pulse b) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = m.pulsePerm b t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.liftPort false t + (f.F false t.2)⁻¹ • signed b (l.x t.1.tag)
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_add, frac_gsmul, frac_signed]
    exact ((vals_bound _).add (((l.bounded _).signed b).gsmul (f.bounded false t.2).inv.complex)).mono
      (by
        rw [← max_add_add_right]
        apply max_le <;> linarith [f.log_le, f.range_one])
  have hx' : f.liftPort false (m.pulsePerm b t) = vals (reduce e.n x) := by
    unfold x
    rw [reduce_add, reduce_gsmul, reduce_signed, l.lifts, map_inv,
      liftPort, liftPort, reduce_vals, Machine.pulsePerm_j, Machine.pulsePerm_u, hm.handle,
      smul_add, smul_signed, ← gsmul]
    rw [port, mul_smul, mul_smul, smul_inv_smul, smul_signed]
  obtain ⟨τ, hτ, hc, -⟩ := f.carried false t.2 hx (Classical.ofNonempty)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, if_pos rfl, flatBlock, one_smul]
  have he : (fun i => (τ.carry i : ℂ)) =
      frac e.n (f.liftPort false (m.pulsePerm b t)) - frac e.n x := by
    rw [hx', hc]
    exact funext (cast_excess x)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_point, reg_point, reg_point, shift_point,
    Inst.dst, Inst.src, act_flat, act_flat, Machine.pulsePerm_j, Tile.addend, hτ, he]
  apply congrArg (fun z => point z μ)
  unfold x
  simp only [chart, Lifts.point, sumPoint_def, frac_add, frac_gsmul, frac_signed,
    signed_add, smul_add, smul_signed, _root_.mul_inv_rev, map_inv, mul_smul]
  abel
lemma flat_colored (a s t) (h : blk (worn f.flat m.op a) s t ≠ 0) :
    s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a := by
  have h0 : blk (m.op a) s t ≠ 0 := fun he => h (by rw [flat_worn, he, mul_zero, zero_mul])
  suffices f.Colored l a from this s t h0
  cases a with
  | write => exact f.colored_write l
  | step v i => exact f.colored_step l hm v i
  | scan b a => exact f.colored_scan l hm b a
  | pulse b => exact f.colored_pulse l hm b
end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Costs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)
variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}
section Blocks
lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a
lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _
lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _
lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _
lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]
variable [DecidableEq S]
lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z
lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _
lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z
lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]
end Blocks
public def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K
lemma fee_one : Fee K 1 := .inl rfl
lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num
public def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2
lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]
lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge
lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x
lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)
lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)
public def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)
lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j
lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)
lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero
lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)
lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)
public structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen
lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩
namespace Machine
public structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)
lemma Small.mono (h : m.Small a b) {d} (ha : a ≤ c) (hb : b ≤ d) : m.Small c d :=
  ⟨fun _ => (h.eta _).mono ha, h.ctl.mono ha, fun _ _ => (h.move _ _).mono hb⟩
public def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)
lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)
lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)
end Machine
lemma shift_sub {x y : e.B → K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : VecSmall a x) (hxy : VecSmall (-b) (y - x)) :
    MatSmall (e.deg * (a+3) - b) (shiftMat x - shiftMat y) := by
  have hy : VecSmall (a+1) y := by
    simpa [max_eq_right (show -b ≤ a by linarith)] using hxy.add hx
  have hB := Real.one_le_exp (show 0 ≤ a+2 by linarith)
  have aux {z : e.B → K} (hz : VecSmall (a+1) z) (i : e.JointIdx) :
      (∑ j, ‖(1 : Matrix e.JointIdx e.JointIdx K) i j‖) +
        ‖Sum.elim z (0 : e.Memory → K) i‖ ≤ exp (a+2) := by
    apply le_trans (add_le_add le_rfl (small_elim hz .zero i))
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg (a+1))
    rw [← Real.exp_add, add_assoc] at h
    norm_num at h
    linarith [Real.one_le_exp (show 0 ≤ a+1 by linarith)]
  intro i j
  rw [Matrix.sub_apply, norm_sub_rev, shiftMat, shiftMat]
  refine le_trans (norm_affMat_sub_le_of_sum hB (Real.exp_nonneg (-b)) (aux hy)
    (aux (hx.mono (by linarith))) ?_ i j) ?_
  · rintro (k|k)
    · simpa using hxy k
    · simpa using Real.exp_nonneg (-b)
  · rw [show (e.deg:ℝ) * (a+3) - b = (e.deg + e.deg * (a+2)) + -b by ring,
      Real.exp_add _ (-b), Real.exp_add (e.deg:ℝ), Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp (e.deg:ℝ)]
    · omega
namespace Machine
public def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)
variable {r p r' p' : ℝ}
lemma Approx.symm (h : Approx r p m m') : Approx r p m' m :=
  fun i => (h i).symm
lemma Approx.mono (h : Approx r p m m') (hr : r ≤ r') (hp : p' ≤ p) :
    Approx r' p' m m' :=
  fun i => (h i).mono hr (neg_le_neg hp)
lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)
end Machine
public def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full
lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity
lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring
namespace Machine
variable {p : ℝ}
lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _
lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero
lemma approx
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hx : ∀ s, VecSmall a (m.η s)) (he : ∀ s, VecSmall (-b) (m'.η s - m.η s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcst : p + e.deg * (a+3) ≤ b) :
    Approx e.dust p m m' := by
  refine approx_of_shift hl hh hr hc hm fun s v =>
    (shift_sub ha hb ((hx s).signed v) ?_).mono (by linarith)
  have h : signed v (-m.η s) = - signed v (m.η s) := by cases v <;> rfl
  simpa [sub_eq_add_neg, signed_add, h] using (he s).signed v
end Machine
lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Ideal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)
section Play
variable {S U V W : Type} [Fintype U] [Fintype V]
public def Sends (A : Matrix (S × V) (S × U) ℂ) (s : S) (x : U → ℂ) (t : S) (y : V → ℂ) : Prop :=
  Plays Aᵀ s x t y
namespace Sends
variable {A : Matrix (S × V) (S × U) ℂ} {s t : S} {x : U → ℂ} {y : V → ℂ}
lemma one [DecidableEq (S × U)] (s : S) (x : U → ℂ) : Sends 1 s x s x := by
  rw [Sends, transpose_one]
  exact Plays.one _ _
lemma then_mul [Fintype S] (h : Sends A s x t y)
    {B : Matrix (S × W) (S × V) ℂ} {u z} (h' : Sends B t y u z) :
    Sends (B * A) s x u z := by
  rw [Sends, transpose_mul]
  exact Plays.mul h h'
variable [DecidableEq S]
omit [Fintype V]
lemma iff_blk :
    Sends A s x t y ↔ ∀ i, blk A i s *ᵥ x = if i = t then y else 0 := by
  constructor
  · intro h i
    funext j
    have e := Plays.coeff h i j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
  · intro h i j
    have e := congrFun (h i) j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
lemma route (p : Equiv.Perm S) (B : S → Matrix V U ℂ) (h : B s *ᵥ x = y) :
    Sends (routed p B) s x (p s) y := by
  rw [iff_blk]
  intro i
  rw [blk_routed]
  split
  · exact h
  · simp
end Sends
end Play
variable {e : Layout}
lemma sends_gauge (g : e.Gauge ℂ) (s z μ) :
    Sends g.mat s (point z μ) (g.perm s) (point ((g.aff s).act z) μ) :=
  Sends.route g.perm (fun s => reg (g.aff s)) (reg_point ..)
public structure Paths (w : e.WorldData) where
  T : e.B → GL e.B ℤ
  p : e.B → Equiv.Perm e.J
  L : Matrix e.B e.B ℂ
  bound_T : ∀ a, GLBound e.s (T a)
  bound_L : MatSmall e.s L
  reads_ok : L * reads w.r T = 1
  transport (a j) : w.handle true (p a j) = glCast e.Z (T a) * w.handle false j
  valid : w.Valid
namespace Paths
variable {w : e.WorldData} (f : Paths w)
public def move : Bool → e.B → e.MoveMat ℂ
  | false, a => w.ideal false (f.T a) (f.p a)
  | true, a => w.ideal true (f.T a)⁻¹ (f.p a).symm
public def Simulated (u : w.Param → ℂ) : Prop :=
  ∀ v a, Near (e.moveRank e.B e.J) (-e.goodPrec) (w.atPlace refHom u v a) (f.move v a)
lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a
public def Tdr (a : e.B) := w.action false (f.T a)
public def perm (a : e.B) : Equiv.Perm e.Sector :=
  Equiv.prodCongr (Equiv.refl _) (f.p a)
lemma copied_ideal (v) (T : GL e.B ℤ) (p : Equiv.Perm e.J) :
    copied (w.ideal v T p) =
      routed (Equiv.prodCongr (Equiv.refl e.Slot) p)
        (fun _ => registerMat e (w.action v T).val) := by
  ext ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,x⟩
  by_cases h : s = t <;> simp [copied, World.ideal, routed, h]
variable (M : Matrix e.B e.B ℂ)
public def memoryGain : Bool → Matrix e.Memory e.B ℂ
  | false => Matrix.fromRows M (-1)
  | true => Matrix.fromRows (-M) 0
public def dial : e.Control ℂ where
  speed b a i := (memoryGain M b * f.L) i a / e.n
  pen := (w.P false).val
lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)
public def gain (b : Bool) (Z : e.B → ℂ) (a : e.B) : e.Memory → ℂ :=
  ((e.n : ℂ) * (glCast ℂ (f.T a) • Z) w.r) • (f.dial M).speed b a
lemma sum_gain (b Z) : ∑ a, f.gain M b Z a = memoryGain M b *ᵥ Z := by
  have h := show (memoryGain M b * f.L) *ᵥ (reads w.r f.T *ᵥ Z) = memoryGain M b *ᵥ Z by
    rw [mulVec_mulVec, Matrix.mul_assoc, f.reads_ok, Matrix.mul_one]
  rw [← h]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((e.n : ℂ) * (reads w.r f.T *ᵥ Z) a) * ((memoryGain M b * f.L) i a / e.n) =
    (memoryGain M b * f.L) i a * (reads w.r f.T *ᵥ Z) a
  have hn : (e.n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e.n
  rw [mul_comm (e.n : ℂ), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]
public structure Ideal (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  move : m.move = f.move
  ctl : m.ctl = f.dial M
public structure Correct (m : e.Machine ℂ) (s : e.Sector) (b : Bool) (x : e.B → ℤ) : Prop where
  lift : reduce e.n x = m.position false s
  guess (a) : (s.1.guess b a).val = excess e.n (f.T a • x) w.r
namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
include hi
lemma sends_out (a s z μ) :
    Sends (m.op (.step false a)) s (point z μ)
      (f.perm a s) (point (f.Tdr a • z) μ) := by
  rw [Machine.op, hi.move, Paths.move, copied_ideal]
  exact Sends.route _ _ (regPoint_eq ..)
lemma sends_return (a s z μ) :
    Sends (m.op (.step true a)) (f.perm a s) (point (f.Tdr a • z) μ)
      s (point z μ) := by
  have h : w.action true (f.T a)⁻¹ = (f.Tdr a)⁻¹ := by
    simp [Tdr, World.action, mul_assoc]
  rw [Machine.op, hi.move, Paths.move, copied_ideal, h]
  generalize he : (f.perm a) s = t
  rw [← (f.perm a).symm_apply_apply s, he]
  apply Sends.route
  rw [regPoint_eq, ← gsmul, inv_smul_smul]
variable {s : e.Sector} {b : Bool} {x : e.B → ℤ}
lemma sends_scan (hc : f.Correct m s b x) (a z μ) :
    Sends (m.op (.scan b a)) (f.perm a s) (point (f.Tdr a • z) μ)
      (f.perm a s)
      (point (f.Tdr a • z) (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  rw [Machine.op]
  apply Sends.route
  have hx : reduce e.n (f.T a • x) = m.position true (f.perm a s) := by
    rw [reduce_gsmul, hc.lift, Machine.position, Machine.position, hi.handle]
    change glCast e.Z (f.T a) • (w.handle false s.2 • s.1.u) =
      w.handle true (f.p a s.2) • s.1.u
    rw [f.transport, mul_smul]
  have hp (y : e.B → ℂ) : (w.P (!false) • y) m.r = y m.r := by
    rw [hi.r]; exact f.valid.reader y
  rw [Machine.scan_point, scan_read m b a hp hx, hi.r,
    show (f.perm a s).1 = s.1 from rfl, hc.guess, sub_self, add_zero, Tdr,
    sumPoint_action, hi.ctl]
  rfl
lemma sends_scanList (hc : f.Correct m s b x) (a z μ) :
    Sends (m.run (scanList b a)) s (point z μ)
      s (point z (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  simp only [scanList, Machine.run_cons, Machine.run_nil, mul_one]
  exact ((hi.sends_out a s z μ).then_mul (hi.sends_scan hc a z μ)).then_mul
    (hi.sends_return a s z _)
lemma sends_many (hc : f.Correct m s b x) (z μ) (l : List e.B) (hl : l.Nodup) :
    Sends (m.run (l.flatMap (scanList b))) s (point z μ)
      s (point z (μ + ∑ a ∈ l.toFinset, f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Machine.run_nil, List.toFinset_nil, Finset.sum_empty, add_zero]
    exact Sends.one _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Machine.run_append, List.toFinset_cons,
      Finset.sum_insert (by simpa), add_comm (f.gain M b _ a), ← add_assoc]
    exact (ih hl).then_mul (hi.sends_scanList hc a z _)
end Ideal
public def place (w : e.WorldData) (x : e.B → ℤ) (Z : e.B → ℂ) : e.B → ℂ :=
  w.P false • (Z - frac e.n x)
lemma sumPoint_place (x Z) :
    SumPoint (w.P false) e.n (place w x Z) x = Z := by simp [sumPoint_def, place]
namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
  {s : e.Sector} {x : e.B → ℤ}
include hi
lemma sweep {b} (hc : f.Correct m s b x) (Z μ) :
    Sends (m.run (e.sweepList b)) s (point (place w x Z) μ)
      s (point (place w x Z) (μ + memoryGain M b *ᵥ Z)) := by
  simpa only [sweepList, Finset.toList_toFinset, sumPoint_place, sum_gain] using
    hi.sends_many hc (place w x Z) μ Finset.univ.toList (Finset.nodup_toList _)
lemma write (s x Z p q) :
    Sends (m.op .write) s (point (place w x Z) (Sum.elim p q))
      s (point (place w x (Z+q)) (Sum.elim p q)) := by
  rw [Machine.op, hi.ctl]
  apply Sends.route
  rw [write_point, Sum.elim_comp_inr]
  unfold place
  rw [add_sub_right_comm, smul_add]
  rfl
omit hi in
lemma pulse_pair (w : e.WorldData) (m : e.Machine ℂ) (s : e.Sector) (x y Z) :
    let t := m.pulsePerm false s
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    let z := place w x Z
    let z' := place w (x+y) (Z+W)
    (∀ μ, Sends (m.op (.pulse false)) s (point z μ) t (point z' μ)) ∧
    (∀ μ, Sends (m.op (.pulse true)) t (point z' μ) s (point z μ)) := by
  intro t W z z'
  have hz : z' = z + m.η s.1.tag := by
    unfold z z' W place
    simp only [sumPoint_def, frac_add, smul_sub, smul_add, smul_inv_smul]
    abel
  constructor
  · intro μ
    rw [Machine.op]
    apply Sends.route
    rw [shift_point, signed_false, hz]
  · intro μ
    have hst : m.pulsePerm true t = s := m.pulsePerm_cancel _
    rw [Machine.op]
    conv => arg 4; rw [← hst]
    apply Sends.route
    rw [shift_point, signed_true, show t.1.tag = s.1.tag from rfl, hz, add_neg_cancel_right]
lemma execution {y}
    (hc : f.Correct m s false x)
    (hc' : f.Correct m (m.pulsePerm false s) true (x+y))
    (v p q) :
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    Sends m.full s (point (place w x (-v)) (Sum.elim p q))
      s (point (place w x q) (Sum.elim (p - M *ᵥ W) v)) := by
  intro W
  let Z := -v + q
  have hw := hi.write s x (-v) p q
  have h1 := hi.sweep hc Z (Sum.elim p q)
  have e1 : Sum.elim p q + memoryGain M false *ᵥ Z = Sum.elim (p + M *ᵥ Z) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, one_mulVec, ← Sum.elim_add_add,
      show q + -Z = v by unfold Z; abel]
  rw [e1] at h1
  obtain ⟨hp, hp'⟩ := pulse_pair w m s x y Z
  have h2 := hi.sweep hc' (Z+W) (Sum.elim (p + M *ᵥ Z) v)
  have e2 : Sum.elim (p + M *ᵥ Z) v + memoryGain M true *ᵥ (Z+W) =
      Sum.elim (p - M *ᵥ W) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, zero_mulVec, mulVec_add M Z W,
      ← Sum.elim_add_add, add_zero]
    exact congrArg (fun u => Sum.elim u v) (by abel)
  rw [e2] at h2
  have hw' := hi.write s x Z (p - M *ᵥ W) v
  rw [show Z + v = q by unfold Z; abel] at hw'
  simp only [Machine.full, recipe, Machine.run_append, Machine.run_cons,
    Machine.run_nil, mul_one, mul_assoc]
  exact ((((hw.then_mul h1).then_mul (hp _)).then_mul h2).then_mul (hp' _)).then_mul hw'
end Ideal
end Paths
public abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J
public abbrev Aux (e : Layout) := e.Idle × e.Guess
public def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)
public def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)
public def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)
public def sectorEquiv (e : Layout) : e.Sector ≃ e.SampleIdx × e.Aux where
  toFun s := (s.1.tag, aux s)
  invFun p := form p.1 p.2
@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl
lemma sum_sector {X : Type} [AddCommMonoid X] (f : e.Sector → X) :
    ∑ s, f s = ∑ t : e.SampleIdx, ∑ q : e.Aux, f (form t q) := by
  rw [← Equiv.sum_comp e.sectorEquiv.symm f, Fintype.sum_prod_type]
  rfl
namespace Paths
public def posLift (w : e.WorldData) (i : e.Idle) : e.B → ℤ :=
  vals (w.handle false i.2.2 • i.1)
public def guesses {w : e.WorldData} (f : Paths w) (i : e.Idle) (y : e.B → ℤ)
    (hy : VecSmall e.s (frac e.n y)) :
    {g : e.Guess // ∀ b a, (g b a).val =
      excess e.n (f.T a • (if b then posLift w i + y else posLift w i)) w.r} := by
  let u (b : Bool) := if b then posLift w i + y else posLift w i
  suffices h : ∀ b a, ‖excess e.n (f.T a • u b) w.r‖ ≤ exp (5 * e.s) from
    ⟨fun b a => mkCarry e (h b a), fun _ _ => rfl⟩
  have hs := e.one_le_s
  intro b a
  have hp : VecSmall 0 (frac e.n (posLift w i)) := vals_bound _
  have hu : VecSmall ((e.s : ℝ) + 1) (frac e.n (u b)) := by
    cases b
    · exact hp.mono (by positivity)
    · unfold u; rw [if_pos rfl, frac_add]
      exact (hp.add hy).mono (by rw [max_eq_right (by positivity : (0:ℝ) ≤ e.s)])
  have hv : VecSmall (4*e.s) (frac e.n (f.T a • u b)) := by
    rw [frac_gsmul]
    exact (hu.gsmul (f.bound_T a).complex).mono (by linarith [e.log_cardB])
  exact (excess_bound hv).mono (by rw [← max_add_add_right]; apply max_le <;> linarith) w.r
public def output (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨(w.P false)⁻¹, frac e.n (posLift w (idle s))⟩
public def encoder (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨-w.P false, -(w.P false • frac e.n (posLift w (idle s)))⟩
lemma act_output (w : e.WorldData) (s Z) :
    ((output w).aff s).act (place w (posLift w (idle s)) Z) = Z :=
  sumPoint_place (w := w) _ _
lemma act_encoder (w : e.WorldData) (s v) :
    ((encoder w).aff s).act v = place w (posLift w (idle s)) (-v) := by
  simp only [encoder, place, smul_sub, smul_neg, AGL.act, Units.val_neg, neg_mulVec]
  rfl
lemma output_tame {w : e.WorldData} (hw : w.Valid) : (output w).Tame (5 * e.s) := by
  have h := (hw.P_bound false).inv
  have hs := e.one_le_s
  constructor
  · exact fun _ => h.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by positivity)
  · intro s; rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul h.inv).neg.mono (by linarith [e.log_cardB])
lemma encoder_tame {w : e.WorldData} (hw : w.Valid) : (encoder w).Tame (5 * e.s) := by
  have h := hw.P_bound false
  have hs := e.one_le_s
  have hn : GLBound e.s (-w.P false) := by
    constructor
    · exact h.mat.neg
    · rw [_root_.inv_neg]
      exact h.inv.mat.neg
  have hv (s : e.Sector) : VecSmall (2 * e.s) ((encoder w).aff s).offset :=
    ((vals_bound _).gsmul h).neg.mono (by linarith [e.log_cardB])
  constructor
  · exact fun _ => hn.mono (by linarith)
  · exact fun s => (hv s).mono (by linarith)
  · intro s; rw [AGL.offset_inv]
    exact ((hv s).gsmul hn.inv).neg.mono (by linarith [e.log_cardB])
variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)
public def pick (l : Lifts m e.s) : (e.Idle × e.SampleIdx) ↪ e.Sector where
  toFun u := form u.2 (u.1, (f.guesses u.1 (l.x u.2) (l.bounded u.2)).val)
  inj' _ _ h := Prod.ext (congrArg idle h) (congrArg (fun s : e.Sector => s.1.tag) h)
lemma pick_tag (l : Lifts m e.s) (i t) : (f.pick l (i,t)).1.tag = t := rfl
variable {f} {M : Matrix e.B e.B ℂ}
lemma Ideal.sends (hi : f.Ideal M m) (l : Lifts m e.s) (i t v p q) :
    let s := f.pick l (i,t)
    Sends (twist (output w) (encoder w)⁻¹ m.full)
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  let x := posLift w i
  have hx : reduce e.n x = m.position false s := by
    rw [Machine.position, hi.handle]
    exact reduce_vals _
  have hg := (f.guesses i (l.x t) (l.bounded t)).property
  have hc : f.Correct m s false x := ⟨hx, hg false⟩
  have hc' : f.Correct m (m.pulsePerm false s) true (x + l.x t) := by
    refine ⟨?_, hg true⟩
    rw [Machine.position_pulsePerm, reduce_add, hx, l.lifts]
    rfl
  have he := sends_gauge (encoder w) s v (Sum.elim p q)
  rw [act_encoder] at he
  have ho := sends_gauge (output w) s (place w (posLift w (idle s)) q)
    (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)
  rw [act_output] at ho
  rw [twist, inv_inv, mul_assoc]
  exact (he.then_mul (hi.execution hc hc' v p q)).then_mul ho
end Paths
public def mask (T : Finset e.SampleIdx) : e.FullMat ℂ :=
  diagonal (fun i => if i.1.1.tag ∈ T then 1 else 0)
lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]
lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]
lemma mask_bound (T : Finset e.SampleIdx) : MatSmall 0 (mask T) := by
  apply MatSmall.diagonal; intro i
  split <;> simp
lemma blk_mask (T : Finset e.SampleIdx) (A : e.FullMat ℂ) (i j) :
    blk (A * mask T) i j = if j.1.tag ∈ T then blk A i j else 0 := by
  ext
  rw [blk_apply, mul_mask]
  split <;> rfl
lemma Paths.Ideal.sends_mask {w : e.WorldData} {f : Paths w} {M m}
    (hi : f.Ideal M m) (l : Lifts m e.s) {T : Finset e.SampleIdx} (i) {t} (ht : t ∈ T) (v p q) :
    let s := f.pick l (i,t)
    Sends (twist (Paths.output w) (Paths.encoder w)⁻¹ (m.full * mask T))
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  rw [Sends.iff_blk]
  intro j
  have h := Sends.iff_blk.mp (hi.sends l i t v p q) j
  have hb (A) : blk (twist (Paths.output w) (Paths.encoder w)⁻¹ A) j s =
      reg ((Paths.output w).aff j) * blk A j s * reg ((Paths.encoder w)⁻¹.aff s)⁻¹ :=
    blk_twist (Paths.output w) (Paths.encoder w)⁻¹ A j s
  rw [hb, blk_mask, if_pos (show s.1.tag ∈ T from ht), ← hb]
  exact h
section Mixer
open scoped Kronecker
public def sampleMatrix (L : Matrix e.SampleIdx e.SampleIdx ℂ) :
    Matrix e.Sector e.Sector ℂ :=
  Matrix.of fun i j => if aux i = aux j then L i.1.tag j.1.tag else 0
public def mixer (L : Matrix e.SampleIdx e.SampleIdx ℂ) : e.FullMat ℂ :=
  sampleMatrix L ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx ℂ)
lemma mixer_bound {r} {L : Matrix e.SampleIdx e.SampleIdx ℂ}
    (h : MatSmall r L) : MatSmall r (mixer L) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [mixer, sampleMatrix, kroneckerMap_apply, of_apply, Matrix.one_apply]
  split
  · split
    · rw [mul_one]; exact h ..
    · simpa using (Real.exp_pos r).le
  · simpa using (Real.exp_pos r).le
variable (L R : Matrix e.SampleIdx e.SampleIdx ℂ) (A : e.FullMat ℂ)
lemma mixer_left (i j u v) :
    blk (mixer L * A) (form i u) (form j v) =
      ∑ k, L i k • blk A (form k u) (form j v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single u]
  · simp
  · intro q h
    simp [Ne.symm h]
lemma mixer_right (i j u v) :
    blk (A * mixer R) (form i u) (form j v) =
      ∑ k, R k j • blk A (form i u) (form k v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single v]
  · simp
  · intro q h
    simp [h]
end Mixer
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Resample ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix Grid MatrixApprox MvPolynomial
variable {B : Type} [Fintype B]
variable {D d : ℕ} {h : ℝ}
variable {x : B → Fin D → ℂ} {y : B → Fin d → ℂ}
private def kernel (x : B → Fin D → ℂ) (y : B → Fin d → ℂ) :
    Matrix (B → Fin d) (B → Fin D) ℂ :=
  .of fun i j => eval (fun b => y b (i b)) (mvL x j)
private lemma equation [DecidableEq B]
    (hx : ∀ b, Function.Injective (x b)) (hy : ∀ b, Function.Injective (y b))
    (f : MvPolynomial B ℂ) (hf : f.totalDegree + d ≤ D) (i j : B → Fin d) :
    ∑ t : B → Fin D, kernel x y i t * eval (fun b => x b (t b)) f * kernel y x t j
      = if i = j then eval (fun b => y b (i b)) f else 0 := by
  have deg (b : B) : degreeOf b (f * mvL y j) < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    apply (degreeOf_mul_le ..).trans_lt
    refine lt_of_lt_of_le ?_ hf
    apply add_lt_add_of_le_of_lt (degreeOf_le_totalDegree ..)
    simpa only [Fintype.card_fin] using degreeOf_mvL y j b
  have H := eval_mvL_interp hx deg (fun b => y b (i b))
  simp only [map_mul, eval_mvL_grid _ hy, mul_ite, mul_one, mul_zero] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro t _
  simp only [kernel, of_apply]
  ac_rfl
private lemma kernel_small {A : ℕ} (ha : 2 ≤ A) (hb : Fintype.card B ≤ A)
    (hh : 1 ≤ h) (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) (hD : D ≤ A) :
    MatSmall ((A : ℝ)^6 * h) (kernel x y) := by
  have hn : 0 ≤ h := zero_le_one.trans hh
  intro i j
  refine (norm_eval_mvL hx hn (fun b => (hy b).norm_le (i b)) j).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin]
  calc
    _ ≤ A * ((A:ℝ) * (4*h) + (A:ℝ)*h) := by
      gcongr
      · linarith only [hh]
      · omega
    _ = (A:ℝ)^2 * 5 * h := by ring
    _ ≤ (A:ℝ)^2 * (A:ℝ)^4 * h := by
      have : (5:ℝ) ≤ (A:ℝ)^4 := (show (5:ℝ) ≤ 2^4 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) _)
      gcongr
    _ = _ := by ring
theorem resample [DecidableEq B]
    (hD : 2 ≤ D) (hb : Fintype.card B ≤ D) (hh : 1 ≤ h) (hd : d + d ≤ D)
    (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) :
    ∃ (L : Matrix (B → Fin d) (B → Fin D) ℂ) (R : Matrix (B → Fin D) (B → Fin d) ℂ),
      MatSmall ((D : ℝ)^6 * h) L ∧ MatSmall ((D : ℝ)^6 * h) R ∧
      ∀ f : MvPolynomial B ℂ, f.totalDegree ≤ D / 2 → ∀ i j,
        ∑ t : B → Fin D, L i t * eval (fun b => x b (t b)) f * R t j
          = if i = j then eval (fun b => y b (i b)) f else 0 := by
  refine ⟨_, _, kernel_small hD hb hh hx hy le_rfl,
    kernel_small hD hb hh hy hx (by omega), fun f hf =>
    equation (fun b => (hx b).injective) (fun b => (hy b).injective) f (by omega)⟩
end OAI.NumberTheory.Transcendence.Mobile
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Polynomial ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)
variable {e : Layout}
public abbrev Coeff (e : Layout) := MvPolynomial e.B ℂ
public abbrev PBlock (e : Layout) := Matrix e.MonIdx e.MonIdx e.Coeff
public structure BlockDeg (k : ℕ) (A : e.PBlock) : Prop where
  triangular : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree
  row : ∀ m n, (A m n).totalDegree ≤ m.val.degree * k
namespace BlockDeg
variable {A B : e.PBlock} {k l : ℕ}
lemma zero : BlockDeg k (0 : e.PBlock) where
  triangular := by simp
  row := by simp
lemma add (ha : BlockDeg k A) (hb : BlockDeg k B) : BlockDeg k (A+B) where
  triangular m n h := by
    by_cases h' : A m n = 0
    · exact hb.triangular m n (by simpa [h'] using h)
    · exact ha.triangular m n h'
  row m n := (MvPolynomial.totalDegree_add ..).trans (max_le (ha.row m n) (hb.row m n))
lemma sum {I : Type} [Fintype I] {A : I → e.PBlock} (h : ∀ i, BlockDeg k (A i)) :
    BlockDeg k (∑ i, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)
lemma mul (ha : BlockDeg k A) (hb : BlockDeg l B) : BlockDeg (k+l) (A*B) where
  triangular m n h := by
    rw [mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hb.triangular _ _ (right_ne_zero_of_mul hi)).trans
      (ha.triangular _ _ (left_ne_zero_of_mul hi))
  row m n := by
    rw [mul_apply, Nat.mul_add]
    apply (MvPolynomial.totalDegree_finsetSum ..).trans
    apply Finset.sup_le; intro i _
    by_cases h : A m i = 0
    · simp [h]
    · exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add (ha.row ..)
        ((hb.row ..).trans (Nat.mul_le_mul_right l (ha.triangular _ _ h))))
lemma base (A : Matrix e.MonIdx e.MonIdx ℂ)
    (h : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree) :
    BlockDeg k (A.map C) where
  triangular m n h' := h m n (by intro he; simp [he] at h')
  row := by simp
lemma shift {z : e.B → e.Coeff} (hz : ∀ i, (z i).totalDegree ≤ k) :
    BlockDeg k (shiftMat z) where
  triangular _ _ h := degree_le_of_affMat h
  row m n := by
    rw [shiftMat, affMat]
    apply totalDegree_subMat_le
    intro i
    apply coeff_affine_prop (fun f => totalDegree f ≤ k) (by simp)
    · intro j
      rw [Matrix.one_apply]
      split <;> simp
    · cases i <;> simp [hz]
end BlockDeg
public def shiftPoly (A : Matrix e.B e.B ℂ) (b : Bool) (c : e.B → ℂ) : e.PBlock :=
  shiftMat (affine (signed b A) c)
lemma shiftPoly_deg (A : Matrix e.B e.B ℂ) (b c) :
    BlockDeg 1 (shiftPoly A b c) :=
  BlockDeg.shift (totalDegree_affine_le _ _)
lemma eval_shiftPoly (A : Matrix e.B e.B ℂ) (b c) (x : e.B → ℂ) :
    (shiftPoly A b c).map (eval x) = shiftMat (signed b (A *ᵥ x) + c) := by
  rw [shiftPoly, map_shiftMat]
  congr 1
  funext i
  rw [Function.comp_apply, eval_affine]
  cases b <;> simp [neg_mulVec]
lemma eval_const {I J : Type} (A : Matrix I J ℂ) (x : e.B → ℂ) :
    (A.map C).map (eval x) = A := by ext; simp
lemma expands_of_colored {S B U V : Type} {W : S → B → ℂ}
    {K : Kernel B V U} {A : Matrix (S × V) (S × U) ℂ}
    (h : ∀ i j, blk A i j ≠ 0 → W i = W j ∧
      ∃ (t : K.Tag) (c : ℂ), blk A i j = c • (K.ker t).map (eval (W j))) :
    Expands W K A := by
  classical
  have he (i j : S) : ∃ f : K.Tag → ℂ, (∀ t, f t ≠ 0 → W i = W j) ∧
      ∀ v u, blk A i j v u = ∑ t, f t * eval (W i) (K.ker t v u) := by
    by_cases hz : blk A i j = 0
    · exact ⟨fun _ => 0, by simp, by simp [hz]⟩
    obtain ⟨hw, t, c, hb⟩ := h i j hz
    exact ⟨fun x => if t = x then c else 0, fun _ _ => hw, by simp [hb, ite_mul, hw]⟩
  choose f hf heq using he
  exact ⟨fun t => Matrix.of (fun i j => f i j t), fun t i j => hf i j t, heq⟩
lemma flat_poly (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (a) :
    ∃ Q : e.PBlock, (∀ i j, (Q i j).totalDegree ≤ e.deg) ∧
      ∀ W, Q.map (eval W) = flatBlock m P t W a := by
  cases a
  case pulse b =>
    refine ⟨shiftPoly (glCast ℂ t.frame)⁻¹.val b (fun i => t.carry i), ?_, ?_⟩
    · intro i j
      exact ((shiftPoly_deg ..).row i j).trans (by simpa using i.le)
    · intro W
      rw [eval_shiftPoly, flatBlock, Tile.addend, smul_signed, gsmul]
  all_goals
    simp only [flatBlock]
    refine ⟨Matrix.map _ C, ?_, fun W => eval_const _ W⟩
    simp
namespace Net
variable {w : e.WorldData} {R : ℝ} (f : Net w R) {m : e.Machine ℂ}
lemma opcode_expands (l : Lifts m R) (hm : f.Local m) (a) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg e.deg ∧
      K.size = Fintype.card (e.Tile (7 * R)) ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K (worn f.flat m.op a) := by
  choose Q hq he using fun t : e.Tile (7 * R) => flat_poly m (w.P false) t a
  refine ⟨⟨_, Q⟩, hq, rfl, expands_of_colored ?_⟩
  intro i j h
  obtain ⟨hw, t, c, hb⟩ := f.flat_colored l hm a i j h
  rw [← he] at hb
  exact ⟨congrArg _ hw, t, c, hb⟩
lemma flat_expands (l : Lifts m R) (hm : f.Local m) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg (e.recipe.length * e.deg) ∧
      K.size = (Fintype.card (e.Tile (7 * R))) ^ e.recipe.length ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K
        (twist (f.flat false) (f.flat false) m.full) := by
  rw [twist_full]
  generalize e.recipe = li
  induction li with
  | nil =>
    simp only [List.length_nil, zero_mul, pow_zero, List.map_nil, List.prod_nil]
    exact ⟨Kernel.constant _ 1, Kernel.constant_lowDeg _ _, Kernel.size_constant .., Expands.one⟩
  | cons a li ih =>
    obtain ⟨K, dk, sk, hk⟩ := f.opcode_expands l hm a
    obtain ⟨L, dl, sl, hl⟩ := ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ e.deg]
    exact ⟨_, dk.mul dl, by rw [Kernel.size_mul, sk, sl, pow_succ'], hk.mul hl⟩
end Net
public abbrev Points (e : Layout) := e.SampleIdx → e.B → ℂ
public def Machine.playfield (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ) (W : e.Points) :
    e.Machine ℂ :=
  { m with tagLabel := 0
           η := fun i => N *ᵥ W i }
public def Slices (k : ℕ) (A : e.Points → e.FullMat ℂ) : Prop :=
  ∀ u v : e.Aux, ∃ Q : e.PBlock,
    BlockDeg k Q ∧
    ∀ W i j, blk (A W) (form i u) (form j v) =
      if i = j then Q.map (eval (W j)) else 0
lemma Slices.mul {k l} {A B : e.Points → e.FullMat ℂ}
    (hA : Slices k A) (hB : Slices l B) : Slices (k+l) (fun W => A W * B W) := by
  intro u v
  choose P dp hp using fun w => hA u w
  choose Q dq hq using fun w => hB w v
  refine ⟨∑ w, P w * Q w, BlockDeg.sum (fun w => (dp w).mul (dq w)), ?_⟩
  intro W i j
  rw [blk_mul, sum_sector, Finset.sum_comm]
  simp only [hp, hq, hMul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split
  · simp only [← RingHom.mapMatrix_apply, _root_.map_sum, _root_.map_mul]
  · simp
lemma slices_of {k} {A : e.Points → e.FullMat ℂ}
    (h : ∀ u v : e.Aux, ∃ (p : Prop) (_ : Decidable p) (Q : e.PBlock),
      BlockDeg k Q ∧
      ∀ W i j, blk (A W) (form i u) (form j v) =
        if i = j ∧ p then Q.map (eval (W j)) else 0) :
    Slices k A := by
  intro u v
  obtain ⟨p, _, Q, dq, hq⟩ := h u v
  by_cases hp : p
  · exact ⟨Q, dq, by simp [hq, hp]⟩
  · exact ⟨0, BlockDeg.zero, by simp [hq, hp]⟩
lemma form_eq_iff (i j : e.SampleIdx) (u v) :
    form i u = form j v ↔ i = j ∧ u = v :=
  (e.sectorEquiv.symm.injective.eq_iff (a := (i,u)) (b := (j,v))).trans (by simp)
lemma slices_one : Slices 0 (fun _ : e.Points => 1) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, Matrix.map 1 C, BlockDeg.base 1 ?_, ?_⟩
  · intro i j h
    have : i = j := by by_contra he; simp [he] at h
    subst i; exact le_rfl
  · intro W i j
    simp only [blk_one, form_eq_iff, eval_const]
public instance k_pos : NeZero e.k := by
  have : (0:ℝ) < e.k := (Real.exp_pos _).trans_le e.valid.k_ge
  exact ⟨by exact_mod_cast this.ne'⟩
public instance deg_pos : NeZero (e.D e.B) := by
  constructor
  have hb := e.valid.b_pos
  have hk := NeZero.pos e.k
  unfold Config.D
  positivity
namespace Machine
variable (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ)
lemma slices_write : Slices 0 (fun W => (m.playfield N W).op .write) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (writeMat m.ctl.pen).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl
lemma slices_scan (b a) : Slices 0 (fun W => (m.playfield N W).op (.scan b a)) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (m.scanMat b a (form (fun _ => 0) v)).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl
lemma slices_pulse (b) : Slices 1 (fun W => (m.playfield N W).op (.pulse b)) := by
  apply slices_of
  intro u v
  let v' := aux ((m.playfield N 0).pulsePerm b (form (fun _ => 0) v))
  refine ⟨u = v', inferInstance, shiftPoly N b 0, shiftPoly_deg N b 0, ?_⟩
  intro W i j
  have e' : (m.playfield N W).pulsePerm b (form j v) = form j v' := rfl
  simp only [op, blk_routed, e', form_eq_iff, eval_shiftPoly, add_zero]
  rfl
variable {m} {w : e.WorldData} {R : ℝ} {f : Net w R}
    (h : m.move = f.move)
include h
lemma slices_step (s a) : Slices 0 (fun W => (m.playfield N W).op (.step s a)) := by
  apply slices_of
  intro u v
  let t : e.SampleIdx := fun _ => 0
  let P := blk (m.move s a) (form t u).2 (form t v).2
  refine ⟨(form t u).1 = (form t v).1, inferInstance, P.map C, BlockDeg.base _ ?_, ?_⟩
  · intro i j hp
    unfold P at hp
    rw [h, Net.blk_move, Matrix.smul_apply, smul_eq_mul] at hp
    exact degree_le_of_affMat (right_ne_zero_of_mul hp)
  · intro W i j
    have e' : (form i u).1 = (form j v).1 ↔ i = j ∧ (form t u).1 = (form t v).1 := by
      simp [form]
    simp only [op, blk_copied, e', eval_const]
    rfl
lemma slices_sweep (b) : Slices 0 (fun W => (m.playfield N W).run (e.sweepList b)) := by
  unfold sweepList
  generalize (Finset.univ : Finset e.B).toList = li
  induction li with
  | nil => exact slices_one
  | cons a li ih =>
    exact (slices_step N h true a).mul
      ((slices_scan m N b a).mul ((slices_step N h false a).mul ih))
lemma slices : Slices 2 (fun W => (m.playfield N W).full) := by
  simp only [full, recipe, run_append, run_cons, run_nil, mul_one]
  exact (((((slices_write m N).mul (slices_pulse m N true)).mul
    (slices_sweep N h true)).mul (slices_pulse m N false)).mul
    (slices_sweep N h false)).mul (slices_write m N)
end Machine
open MatrixApprox
public def edge (e : Layout) : ℕ := 20 * Fintype.card e.B * e.k
lemma deg_eq (e : Layout) : e.deg = 10 * e.edge := by unfold deg Config.D edge; ring
public abbrev SubSamples (e : Layout) := e.B → Fin e.edge
public def front1 (e : Layout) : Fin e.edge ↪ Fin e.deg :=
  Fin.castLEEmb (by rw [e.deg_eq]; omega)
public def front (e : Layout) : e.SubSamples ↪ e.SampleIdx where
  toFun i := e.front1 ∘ i
  inj' _ _ h := funext (fun _ => e.front1.injective (congrFun h _))
public def keep (e : Layout) : Finset e.SampleIdx := Finset.univ.map e.front
lemma front_kept (e : Layout) (i) : e.front i ∈ e.keep := by
  simp [keep]
public def Lattice (h : ℝ) (W : e.Points) : Prop :=
  ∃ z : e.B → Fin e.deg → ℂ, (∀ b, Grid.Tame h (z b)) ∧ W = fun i b => z b (i b)
namespace Lattice
variable {W : e.Points} {h : ℝ}
lemma mono (hw : Lattice h W) {r} (hr : h ≤ r) : Lattice r W := by
  obtain ⟨z, hz, he⟩ := hw
  exact ⟨z, fun b => (hz b).mono hr, he⟩
lemma bound (hw : Lattice h W) (i) : VecSmall h (W i) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact fun b => (hz b).norm_le _
lemma exists_standard (e : Layout) : ∃ W : e.Points, Lattice e.deg W :=
  ⟨_, (show Lattice _ (fun i b => ((i b).val : ℂ)) from
    ⟨_, fun _ => Grid.tame_natCast _, rfl⟩)⟩
lemma small_grid (hw : Lattice h W) :
    ∃ z : e.B → Fin e.edge → ℂ,
      (∀ b, Grid.Tame h (z b)) ∧ ∀ i, W (e.front i) = fun b => z b (i b) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨fun b => z b ∘ e.front1, fun b =>
    ⟨(hz b).nonneg, fun _ => (hz b).norm_le _,
      fun _ _ ne => (hz b).sep _ _ (e.front1.injective.ne ne)⟩, fun _ => rfl⟩
lemma solves (hw : Lattice h W) {d} (hd : d < e.edge) :
    Compiler.Samples.Resolves d (Fintype.card e.B * (((d:ℝ)+1) * (2*h+3))) (W ∘ e.front) := by
  obtain ⟨z, hz, he⟩ := hw.small_grid
  rw [Function.comp_def]
  simp_rw [he]
  exact Compiler.Samples.resolves_grid hz (by simpa)
lemma resampling {Y : e.Points} (hw : Lattice h W) (hy : Lattice h Y) (hh : 1 ≤ h) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      ∀ f : e.Coeff, f.totalDegree ≤ e.deg / 2 → ∀ i j,
        ∑ t, L i t * eval (W t) f * R t j =
          if j ∈ e.keep ∧ i = j then eval (Y i) f else 0 := by
  have hl : 20 * Fintype.card e.B ≤ e.edge :=
    Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hs := e.valid.b_pos
  have hd := e.deg_eq
  obtain ⟨z, hz, he⟩ := hw
  obtain ⟨y, hy, he'⟩ := hy.small_grid
  obtain ⟨A, B, ha, hb, hab⟩ := Mobile.resample (by omega) (by omega) hh (by omega) hz hy
  let L : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun i t => Function.extend e.front (fun j => A j t) (fun _ => 0) i
  let R : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun t i => Function.extend e.front (B t) (fun _ => 0) i
  have ba i t : L (e.front i) t = A i t :=
    e.front.injective.extend_apply (fun j => A j t) (fun _ => 0) i
  have bb i t : R t (e.front i) = B t i :=
    e.front.injective.extend_apply (B t) (fun _ => 0) i
  have za i (hi : ¬∃ j, e.front j = i) t : L i t = 0 :=
    Function.extend_apply' (fun j => A j t) (fun _ => 0) i hi
  have zb i (hi : ¬∃ j, e.front j = i) t : R t i = 0 :=
    Function.extend_apply' (B t) (fun _ => 0) i hi
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro i t
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [ba]; exact ha i t
    · rw [za i hi, norm_zero]; positivity
  · intro t i
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [bb]; exact hb t i
    · rw [zb i hi, norm_zero]; positivity
  · intro f hf i j
    by_cases hj : ∃ a, e.front a = j
    · obtain ⟨j, rfl⟩ := hj
      by_cases hi : ∃ a, e.front a = i
      · obtain ⟨i, rfl⟩ := hi
        simp [ba, bb, he, he', front_kept, hab f hf]
      · have : i ≠ e.front j := fun h => hi ⟨j,h.symm⟩
        simp [za i hi, this]
    · have : j ∉ e.keep := by simp [keep]; exact fun a ha => hj ⟨a,ha⟩
      simp [zb j hj, this]
end Lattice
public def LowRows (A B : e.FullMat ℂ) : Prop :=
  ∀ i j m n, m.val.degree ≤ 2 * e.edge → blk A i j m n = blk B i j m n
lemma Slices.mix {A : e.Points → e.FullMat ℂ} (ha : Slices 2 A)
    {W Y : e.Points} {h : ℝ} (hh : 1 ≤ h)
    (hw : Lattice h W) (hy : Lattice h Y) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      LowRows (mixer L * A W * mixer R) (A Y * mask e.keep) := by
  obtain ⟨L, R, hl, hr, he⟩ := hw.resampling hy hh
  refine ⟨L, R, hl, hr, ?_⟩
  suffices ∀ i j u v (m n : e.MonIdx), m.val.degree ≤ 2 * e.edge →
      blk (mixer L * A W * mixer R) (form i u) (form j v) m n =
      blk (A Y * mask e.keep) (form i u) (form j v) m n from
    fun s t => this s.1.tag t.1.tag (aux s) (aux t)
  intro i j u v m n hm
  obtain ⟨Q, dq, hq⟩ := ha u v
  rw [mixer_right, blk_mask]
  simp only [form_tag, mixer_left, hq, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (R _ _)]
  rw [he (Q m n) ((dq.row m n).trans (by have := e.deg_eq; omega))]
  by_cases h : j ∈ e.keep
  · by_cases hij : i = j <;> simp [h, hij]
  · simp [h]
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Rect ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction.Rect
open Matrix
open scoped Kronecker
variable {I J K R : Type*}
open Classical in
public def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id
section
variable [Semiring R]
lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]
lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]
lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]
lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]
lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]
lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]
lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]
lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]
end
variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}
lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
public def fuse (h : a+b ≤ d) : Mon σ a × Mon τ b ↪ Mon (σ ⊕ τ) d where
  toFun mn := ⟨mn.1.val.sumElim mn.2.val, by
    rw [degree_sumElim]
    exact (add_le_add mn.1.le mn.2.le).trans h⟩
  inj' := by
    intro p q e
    have : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
      Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (congrArg Mon.val e)
    exact Prod.ext (Mon.ext (congrArg Prod.fst this)) (Mon.ext (congrArg Prod.snd this))
lemma degree_fuse (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val.degree = mn.1.val.degree + mn.2.val.degree :=
  degree_sumElim _ _
public def split : Mon (σ ⊕ τ) d ↪ Mon σ d × Mon τ d where
  toFun m :=
    let p := Finsupp.sumFinsuppEquivProdFinsupp m.val
    have h : p.1.degree + p.2.degree ≤ d := by
      rw [← degree_sumElim, show p.1.sumElim p.2 = m.val from
        Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _]
      exact m.le
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  inj' := by
    intro m m' e
    apply Mon.ext
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (congrArg (Prod.map Mon.val Mon.val) e)
public def ev [CommMonoid R] (a b : ℕ) (x : σ → R) (y : τ → R)
    (mn : Mon σ a × Mon τ b) : R :=
  evalVec a x mn.1 * evalVec b y mn.2
section
variable [CommSemiring R]
private lemma fuse_apply (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val = mn.1.val.sumElim mn.2.val := rfl
lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse_apply, ev, evalVec_prod, Fintype.prod_sum_type]
lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type, Finsupp.sumElim]
lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]
end
lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  let S : Matrix (Mon σ a × Mon τ b) (Mon (σ ⊕ τ) (a + b)) K := select K (fuse le_rfl)
  have : A * S = B * S := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, S, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext i j
  rw [← mul_select_apply A (fuse le_rfl), ← mul_select_apply B (fuse le_rfl)]
  exact congrFun (congrFun this i) (fuse le_rfl j)
end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker Polynomial PowerSeries
variable {K I J S T : Type}
section Pack
variable [CommSemiring K]
public def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)
theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl
public def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom
public def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)
theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..
@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl
theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..
variable {n : ℕ}
public def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)
theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dif_neg (not_lt.mpr hk)]
@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]
theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm
end Pack
section Conv
open PowerSeries
variable [CommSemiring K] {n m l : ℕ}
theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]
theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))
theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)
theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk
theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)
theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']
theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by
  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, if_neg (by omega)]
    · rfl
@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)
theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp
@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]
theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp
public def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul
theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..
public def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)
theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl
theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl
theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]
theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j
theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl
end Conv
section Shift
open Polynomial
variable [CommSemiring K] {n m : ℕ}
public def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)
@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl
@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp
theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]
theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..
theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl
theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()
theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))
theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]
@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]
variable [Fintype I] [DecidableEq I]
theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact shiftMatrix_mulVec m x (A i j) (h i j) k
theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)
end Shift
section Trim
variable [CommRing K] (m n : ℕ)
@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]
@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]
theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]
theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]
@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]
end Trim
section Layout
variable {X Y P Q U : Type}
theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl
@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _
theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm
theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm
theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]
theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp
theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)
theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ (1 : Matrix X X K)) ⊗ₖ (1 : Matrix P P K)) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one]
end Layout
namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl
theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]
theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]
theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]
end Tape
section Memory
variable {P Q : Type}
public def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)
theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ (1 : Matrix P P K)) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ (1 : Matrix Q Q K))) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl
end Memory
section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)
theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]
theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]
theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]
theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp
theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]
end Map
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Endpoint ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor
variable (e : Layout)
public abbrev Y (d) := Mon e.B d
public abbrev M (d) := Mon e.Memory d
public abbrev State (d) := e.Sector × e.Y d
public abbrev Port (d) := e.Y d × e.M d
public abbrev Band (d) := e.Sector × e.Port d
lemma edge2_le : e.edge + e.edge ≤ e.deg := by rw [e.deg_eq]; omega
variable (R : Type) [CommRing R]
public def head : Matrix e.MonIdx (e.Port e.deg) R :=
  select R Rect.split
public def tail : Matrix (e.Port e.edge) e.MonIdx R :=
  select R (fuse e.edge2_le)
public def entry : Matrix e.Full (e.Band e.deg) R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.head R
public def exit : Matrix (e.Band e.edge) e.Full R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.tail R
public def beginIdx : e.Full ↪ e.Band e.deg :=
  (Function.Embedding.refl _).prodMap Rect.split
public def endIdx : e.Band e.edge ↪ e.Full :=
  (Function.Embedding.refl _).prodMap (fuse e.edge2_le)
lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl
lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl
public abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩
variable {e R}
public def rectified (A : e.FullMat R) : Matrix (e.Band e.edge) (e.Band e.deg) R :=
  e.exit R * A * e.entry R
public def formatted (A : e.FullMat R) : Gate e.ports R :=
  layout (rectified A)ᵀ
lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl
lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl
lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl
variable {K : Type} {r a : ℝ}
lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le
lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)
lemma LowRows.formatted {A B : e.FullMat ℂ} (h : LowRows A B) :
    formatted A = formatted B := by
  suffices e.exit ℂ * A = e.exit ℂ * B by simp [Layout.formatted, rectified, this]
  ext ⟨i,u,v⟩ ⟨j,n⟩
  rw [exit_select, select_mul_apply, select_mul_apply]
  exact h i j (fuse _ (u,v)) n (by rw [degree_fuse, two_mul]; exact add_le_add u.le v.le)
lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x
lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x
lemma reads_rectified {A : e.FullMat ℂ} {s w}
    (h : ∀ v x t, Sends A s (point v (Sum.elim x t)) s (point t (Sum.elim (x - w) v))) :
    Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val s w := by
  intro v x t
  have h₀ : Sends (e.entry ℂ) s (ev _ _ v (Sum.elim x t)) s (point v (Sum.elim x t)) := by
    rw [entry, kron_as_routed]
    exact Sends.route _ _ (head_ev _ _)
  have h₁ : Sends (e.exit ℂ) s (point t (Sum.elim (x - w) v)) s
      (ev _ _ t (Sum.elim (x - w) v)) := by
    rw [exit, kron_as_routed]
    exact Sends.route _ _ (tail_point _ _)
  exact h₀.then_mul ((h v x t).then_mul h₁)
lemma expands_rectified {W : e.Sector → e.B → ℂ} {A : e.FullMat ℂ} {κ d}
    (h : Expands W κ A) (hd : κ.LowDeg d) :
    ∃ κ', Expands W κ' (rectified A)ᵀ ∧ κ'.LowDeg d ∧ κ'.size = κ.size := by
  have hw (i j : e.Sector) (hn : (1 : Matrix _ _ ℂ) i j ≠ 0) : W i = W j := by
    simp [Matrix.one_apply] at hn
    exact congrArg W hn
  refine ⟨_, (((Expands.kron _ _ hw).mul h).mul (Expands.kron _ _ hw)).transpose,
    (((Kernel.constant_lowDeg _ _).mul hd).mul (Kernel.constant_lowDeg _ _)).transpose.mono
      (by simp), by simp⟩
public def Vertical {d} (X : Matrix (e.Band d) (e.Band d) R) : Prop :=
  ∃ L, layout X = L ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)
public def Slides (X : e.FullMat R) : Prop :=
  (∃ H : Matrix (e.Band e.deg) (e.Band e.deg) R, Vertical H ∧ X * e.entry R = e.entry R * H) ∧
  (∃ T : Matrix (e.Band e.edge) (e.Band e.edge) R, Vertical T ∧ e.exit R * X = T * e.exit R)
lemma slides_sector (X : Matrix e.Sector e.Sector R) :
    Slides (X ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx R)) := by
  constructor <;>
    refine ⟨_, ⟨_, MumfordTate.L.layout_tensor_one X⟩, ?_⟩
  · simp [entry, ← mul_kronecker_mul]
  · simp [exit, ← mul_kronecker_mul]
public def regPort (d) (f : AGL e.B R) : Matrix (e.Port d) (e.Port d) R :=
  (AGL.sym d f).val ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)
lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _
lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]
lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl
public def setup (e : Layout) : Setup where
  B := e.B
  H := e.B
  I := e.Idle
  k := e.k
  Λ := (e.s : ℝ) ^ 3
  L := (e.k : ℝ) ^ 10 * e.ℓ
section
variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}
public def Down (G : Strategy e.setup) (t r : ℝ) (A : e.FullMat K) : Prop :=
  G.toGame.lost t r (formatted A)
lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr
lemma Down.add_rank (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.add_rank h (formatted_rank hx) hr
lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq]
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ
lemma Down.wear (h : Down G t r A) (g g') : Down G t r (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _)
lemma Down.unwear {g g'} (h : Down G t r (twist g g' A)) : Down G t r A := by
  simpa only [twist_cancel] using h.wear g⁻¹ g'⁻¹
end
variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}
public def CloseDown (G : Strategy e.setup) (t r p : ℝ) (A : e.FullMat K) : Prop :=
  ∃ B, Down G t r B ∧ MatSmall (-p) (A - B)
lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.add_rank hca hr, hc⟩
lemma CloseDown.mono (h : CloseDown G t r p A) {t' r' p'}
    (ht : t' ≤ t) (hr : r' ≤ r) (hp : p' ≤ p) : CloseDown G t' r' p' A := by
  obtain ⟨C,hc,ha⟩ := h
  exact ⟨_, hc.mono ht hr, ha.mono (neg_le_neg hp)⟩
lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr
public def volume (e : Layout) : ℝ := Fintype.card e.Full
public def bits (e : Layout) : ℝ := Real.log e.volume
lemma CloseDown.sides (h : CloseDown G t r p A) {L R : e.FullMat K} {p'}
    (hl : Slides L) (hr : Slides R)
    (ml : MatSmall a L) (mr : MatSmall a R) (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' (L * A * R) := by
  obtain ⟨_,hc,ha⟩ := h
  refine ⟨_, hc.sides hl hr, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact ((ml.mul ha).mul mr).mono (by unfold bits volume at hp; linarith)
lemma CloseDown.transfer (h : CloseDown G t r p A) (he : formatted A = formatted B) :
    CloseDown G t r p B := by
  obtain ⟨C,hc,ha⟩ := h
  refine ⟨B - (A-C), ?_, by simpa using ha⟩
  rw [Down, formatted_sub, formatted_sub, he, sub_sub_cancel]
  exact hc
lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩
lemma CloseDown.obstruction {A : e.FullMat ℂ} {q}
    (h : CloseDown G 0 0 (e.setup.threshold q) A)
    (demo : e.setup.Demonstration (rectified A)ᵀ q) : False := by
  obtain ⟨_,hx,ha⟩ := h.surface
  exact G.good demo ha.near.symm hx
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Trail ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix MatrixApprox Compiler
open Real (exp log)
variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}
public def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits
public def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)
lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity
lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith
lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl
lemma near_undress {A B : e.FullMat K} {g h : e.Gauge K}
    (hn : Near r (-p) (twist g h A) B) (hg : g.Tame a) (hh : h.Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : Near r (-p') A (twist g⁻¹ h⁻¹ B) := by
  rw [← twist_cancel g h A]
  refine ((hn.mul_left (hg.inv.small ha)).mul_right (hh.inv.inv.small ha)).mono le_rfl ?_
  unfold dye bits volume at hp
  linarith
variable [CharZero K]
public def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod
lemma Down.trail_after (h : Down G t R m'.full) (hn : Machine.Approx r p m m') :
    Trail G t R r p m :=
  ⟨m'.op, hn, h⟩
namespace Trail
lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩
lemma close (h : Trail G t R r p m) (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : r' + e.recipe.length*r ≤ R) (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    CloseDown G t r' p' m.full := by
  obtain ⟨ops,hn,hd⟩ := h
  exact hd.near (near_full hm ha hn hpr hp).symm hr
lemma approx (h : Trail G t R r p m') {d q} (hn : Machine.Approx d q m m')
    (hr : d + r ≤ r') (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    Trail G t R r' p' m := by
  obtain ⟨ops,h',hd⟩ := h
  refine ⟨ops, fun i => ((hn i).trans (h' i)).mono hr ?_, hd⟩
  rw [← max_add_add_right]; apply max_le <;> linarith
lemma wear (h : Trail G t R r p m') {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r + d ≤ r') (hp : p' + e.dye a ≤ p) :
    Trail G t R r' p' m := by
  obtain ⟨ops,hn,hd⟩ := h
  refine ⟨worn g⁻¹ ops, fun i => ?_, ?_⟩
  · have he' := (he i).neg
    rw [neg_sub] at he'
    exact near_undress (((hn i).symm.trans_lowRank he').symm.mono hr le_rfl) (hg _) (hg _) ha hp
  · rw [← walk_recipe.twist_prod]
    exact hd.wear _ _
lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp
end Trail
lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)
lemma CloseDown.rank {A B : e.FullMat K} (h : CloseDown G t r p A)
    {d} (he : LowRank d (A - B)) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨_, hc.add_rank he.neg hr, by rwa [show B - (C + -(A-B)) = A-C by abel]⟩
lemma CloseDown.push (h : CloseDown G t r p m.full) {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r' + e.recipe.length*d ≤ r) (hp : p' + e.dye a ≤ p) :
    CloseDown G t r' p' m'.full := by
  refine (h.wear (hg false) (hg false) ha hp).rank ?_ hr
  rw [twist_full]
  exact LowRank.list_prod_sub (fun i _ => he i)
lemma CloseDown.mix {A B : e.FullMat ℂ} (h : CloseDown G t r p A)
    {L R} (hl : MatSmall a L) (hr : MatSmall a R)
    (he : LowRows (mixer L * A * mixer R) B)
    (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' B := by
  refine (h.sides ?_ ?_ (mixer_bound hl) (mixer_bound hr) hp).transfer he.formatted
  · exact slides_sector _
  · exact slides_sector _
lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z
variable {w : e.WorldData} {u : w.Param → ℂ}
lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩
lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)
lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _
public structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points
namespace Tray
variable (v : e.Tray)
public def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩
public def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)
public def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move
public def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move
lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩
lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩
lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf
lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩
public def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩
lemma localized_nudge (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr
public def clean (P M : GL e.B ℂ) (X : e.Points) : e.Tray :=
  ⟨0, fun i => (P * M⁻¹) • X i⟩
lemma clean_slices (P M : GL e.B ℂ) (f : Net w R) (ctl) :
    Slices 2 (fun X => ((clean P M X).localized f ctl).full) :=
  Machine.slices (m := (clean P M 0).localized f ctl) (f := f) (P * M⁻¹).val ((clean P M 0).localized_local f ctl).step
public def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i
lemma Realizes.mono {v : e.Tray} {P M X} (h : v.Realizes P M X a) {b} (ha : a ≤ b) :
    v.Realizes P M X b :=
  let ⟨x,h1,h2,h3⟩ := h
  ⟨x,h1,fun i => (h2 i).mono ha,h3⟩
lemma clean_realizes (P M : GL e.B ℂ) (X : e.Points) (a) :
    (clean P M X).Realizes P M.val X a := by
  refine ⟨fun _ => 0, fun i => reduce_zero _, fun i => ?_, fun i => ?_⟩
  · rw [frac_zero]; exact VecSmall.zero
  · simp [clean, ← gsmul, sumPoint_def, frac_zero, mul_smul]
lemma Realizes.clean {v : e.Tray} {P M : GL e.B ℂ} {X} (h : v.Realizes P M.val X a) :
    ∃ d, (∀ i, VecSmall a (frac e.n (d i))) ∧ v.nudge P d = Tray.clean P M X := by
  obtain ⟨x,hx,hb,he⟩ := h
  refine ⟨fun i => -x i, fun i => by rw [frac_neg]; exact (hb i).neg, ?_⟩
  unfold nudge Tray.clean
  congr 1
  · funext i
    rw [reduce_neg, hx, add_neg_cancel]
    rfl
  · funext i
    rw [frac_neg, ← he]
    simp [← gsmul, sumPoint_def, mul_smul, smul_add]
lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))
end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Scales ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
public class Big (e : Layout) : Prop where
  large : exp 100 ≤ e.s
variable (e : Layout) [Big e]
lemma large : exp 100 ≤ e.s := Big.large
lemma s_ge_big : (10 ^ 20 : ℝ) ≤ e.s := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2p : (2 : ℝ) ^ 100 ≤ exp 100 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 100
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  exact le_trans (by norm_num) (h2p.trans e.large)
lemma s_pos : (0 : ℝ) < e.s := lt_of_lt_of_le (by norm_num) e.s_ge_big
lemma one_le_s' : (1 : ℝ) ≤ e.s := le_trans (by norm_num) e.s_ge_big
lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large, e.valid.k_ge⟩
lemma k_ge_exp_s1000 : exp ((e.s:ℝ)^1000) ≤ e.k := e.valid.k_ge
lemma s_pow_le_k (m : ℕ) (hm : m ≤ 1000) : (e.s : ℝ) ^ m ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  have h1 : (e.s : ℝ) ^ m ≤ (e.s : ℝ) ^ 1000 := pow_le_pow_right₀ hs1 hm
  have h2 : (e.s : ℝ) ^ 1000 ≤ exp ((e.s : ℝ) ^ 1000) := by linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 1000)]
  exact h1.trans (h2.trans e.valid.k_ge)
lemma k_ge_big : (10 ^ 20 : ℝ) ≤ e.k :=
  e.s_ge_big.trans (by simpa using e.s_pow_le_k 1 (by omega))
lemma one_le_k : (1 : ℝ) ≤ e.k := le_trans (by norm_num) e.k_ge_big
lemma k_pos_real : (0 : ℝ) < e.k := lt_of_lt_of_le (by norm_num) e.k_ge_big
lemma s1000_le_log_k : (e.s : ℝ) ^ 1000 ≤ log e.k := by
  rw [← Real.log_exp ((e.s : ℝ) ^ 1000)]
  exact Real.log_le_log (Real.exp_pos _) e.valid.k_ge
lemma exp_s3_le_k : exp ((e.s : ℝ) ^ 3) ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans e.valid.k_ge
lemma exp_s100_le_k : exp ((e.s : ℝ) ^ 100) ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans e.valid.k_ge
lemma k_pow_11_le_ell : (e.k : ℝ) ^ 11 ≤ e.ℓ := by
  have h1 : 11 ≤ Fintype.card e.B + 10 := by have := e.valid.b_pos; omega
  exact (pow_le_pow_right₀ e.one_le_k h1).trans e.valid.ell_ge
lemma ellScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ :=
  ⟨e.large, e.valid.k_ge, (one_le_pow₀ e.one_le_k).trans e.k_pow_11_le_ell⟩
lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large, e.valid.k_ge, e.ellScale.2.2, e.valid.b_pos, e.valid.b_le⟩
lemma ell_pos : 0 < e.ℓ := lt_of_lt_of_le zero_lt_one e.ellScale.2.2
lemma b_le_s_real : (Fintype.card e.B : ℝ) ≤ e.s := by exact_mod_cast e.valid.b_le
lemma one_le_b_real : (1 : ℝ) ≤ Fintype.card e.B := by exact_mod_cast e.valid.b_pos
lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]
omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos
lemma idle_size :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  push_cast
  have hn_pos : (0 : ℝ) ≤ e.n := Nat.cast_nonneg _
  have h1 : (((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B) ≤
      exp ((Fintype.card e.B * Fintype.card e.B : ℕ) * e.ℓ) := by
    rw [← pow_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn_pos e.valid.n_le _
  have h2 : (e.n : ℝ) ^ Fintype.card e.B ≤ exp ((Fintype.card e.B : ℕ) * e.ℓ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn_pos e.valid.n_le _
  have hprod : (e.n : ℝ) ^ Fintype.card e.B *
      (((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B * (Fintype.card e.J : ℝ)) ≤
      exp ((Fintype.card e.B : ℕ) * e.ℓ) *
      (exp ((Fintype.card e.B * Fintype.card e.B : ℕ) * e.ℓ) * exp e.ℓ) := by
    gcongr; exact e.cardJ
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB : (Fintype.card e.B : ℝ) ≤ e.s := e.b_le_s_real
  have hs3 : 1 + (e.s : ℝ) ^ 2 + e.s ≤ e.k := by
    have hsq := e.s_pow_le_k 3 (by omega)
    have hs := e.s_ge_big
    nlinarith [sq_nonneg ((e.s : ℝ) - 1)]
  push_cast
  have hbb : (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) ≤ (e.s : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul hB hB (by positivity) e.s_pos.le
  have hcoef : 1 + (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) + (Fintype.card e.B : ℝ) ≤ e.k := by
    linarith
  have := mul_le_mul_of_nonneg_right hcoef e.ell_pos.le
  linarith
lemma setup_valid : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    have hB := e.b_le_s_real
    have hs := e.s_ge_big
    nlinarith [sq_nonneg (e.s : ℝ)]
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    rw [← pow_mul]
    exact (pow_le_pow_right₀ e.one_le_s' (by omega)).trans e.s1000_le_log_k
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    have h1 : (e.k : ℝ) ^ (Fintype.card e.B + 1) ≤ e.ℓ :=
      (pow_le_pow_right₀ e.one_le_k (by omega)).trans e.valid.ell_ge
    have h2 : log (Fintype.card e.Idle) ≤ e.k * e.ℓ := by
      have hi : (0 : ℝ) < Fintype.card e.Idle := by exact_mod_cast e.idle_pos
      simpa [Real.log_exp] using Real.log_le_log hi e.idle_size
    have hk : (100 : ℝ) ≤ e.k := le_trans (by norm_num) e.k_ge_big
    have hk10 : 20 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := by
      have h2' : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      nlinarith
    have hkl : 10 * (e.ℓ + e.k * e.ℓ) ≤ 20 * (e.k : ℝ) * e.ℓ := by
      have := mul_le_mul_of_nonneg_right e.one_le_k e.ell_pos.le
      nlinarith
    have hkl2 : 20 * (e.k : ℝ) * e.ℓ ≤ (e.k : ℝ) ^ 10 * e.ℓ :=
      mul_le_mul_of_nonneg_right hk10 e.ell_pos.le
    linarith
omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]
omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega
lemma format_aux (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.deg + 1 : ℝ)^m) ≤ exp ((e.s:ℝ)^3 / 2) * (e.k:ℝ)^m := by
  calc
    _ ≤ ((e.s:ℝ)^2 * e.k)^m := by
      gcongr
      change (200 * Fintype.card e.B * e.k : ℕ) + (1 : ℝ) ≤ (e.s : ℝ) ^ 2 * e.k
      push_cast
      have hB := e.b_le_s_real
      have hs := e.s_ge_big
      have hk := e.one_le_k
      have h1 : 200 * (Fintype.card e.B : ℝ) + 1 ≤ (e.s : ℝ) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 e.k_pos_real.le
      nlinarith
    _ ≤ _ := by
      rw [mul_pow]; gcongr
      rw [← pow_mul]
      have hlog : (2 * m : ℝ) * log e.s ≤ (e.s : ℝ) ^ 3 / 2 := by
        have hm' : (m : ℝ) ≤ 3 * e.s := by exact_mod_cast hm
        have hls : log e.s ≤ e.s := log_le_self_of_pos e.s_pos
        have hs := e.s_ge_big
        have h2m : (2 * m : ℝ) ≤ 6 * e.s := by linarith
        have hlog_nn : 0 ≤ log e.s := Real.log_nonneg e.one_le_s'
        have hmul : (2 * m : ℝ) * log e.s ≤ 6 * e.s * e.s :=
          mul_le_mul h2m hls hlog_nn (by positivity)
        nlinarith [sq_nonneg (e.s : ℝ)]
      have hpow : (e.s : ℝ) ^ (2 * m) = exp ((2 * m : ℝ) * log e.s) := by
        rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log e.s_pos]
      rw [hpow]
      exact Real.exp_le_exp.mpr hlog
lemma format_mon (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X := by
  calc
    _ ≤ (d + 1 : ℝ)^Fintype.card X := by exact_mod_cast Mon.card_le X d
    _ ≤ (e.deg + 1 : ℝ)^Fintype.card X := by gcongr
    _ ≤ _ := (e.format_aux _ hm).trans (by gcongr; linarith [pow_nonneg e.s_pos.le 3])
lemma format_Y {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card e.B :=
  e.format_mon _ hd (by have := e.valid.b_le; omega)
lemma format_joint :
    (Fintype.card e.MonIdx : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^(3 * Fintype.card e.B) := by
  rw [← joint_card]
  exact e.format_mon _ le_rfl (by rw [joint_card]; gcongr; exact e.valid.b_le)
lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  have hr : (0 : ℝ) < exp (5 * e.s : ℝ) := Real.exp_pos _
  have hcr : (e.carryRadius : ℝ) ≤ exp (5 * e.s : ℝ) + 1 := by
    unfold carryRadius
    exact (Int.ceil_lt_add_one _).le
  have hbase : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ≤ exp (6 * e.s : ℝ) := by
    have hnn : 0 ≤ e.carryRadius + 1 - -e.carryRadius := by
      unfold carryRadius
      have : (0 : ℤ) ≤ ⌈exp (5 * e.s : ℝ)⌉ := Int.ceil_nonneg hr.le
      omega
    have hcast : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) =
        ((e.carryRadius + 1 - -e.carryRadius : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    push_cast
    have h1 : (2 : ℝ) * (exp (5 * e.s : ℝ) + 1) + 1 ≤ exp (e.s : ℝ) * exp (5 * e.s : ℝ) := by
      have he : (10 : ℝ) ≤ exp (e.s : ℝ) := by
        have := e.s_ge_big; linarith [Real.add_one_le_exp (e.s : ℝ)]
      have he5 : (1 : ℝ) ≤ exp (5 * e.s : ℝ) := Real.one_le_exp (by positivity)
      nlinarith
    have h2 : exp (e.s : ℝ) * exp (5 * e.s : ℝ) = exp (6 * e.s : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hpow : (((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ^ Fintype.card e.B) ^ 2 ≤
      exp (6 * e.s : ℝ) ^ (2 * Fintype.card e.B) := by
    rw [← pow_mul, mul_comm (Fintype.card e.B) 2]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hcast2 : ((((e.carryRadius + 1 - -e.carryRadius).toNat ^ Fintype.card e.B) ^ 2 : ℕ) : ℝ) =
      (((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ^ Fintype.card e.B) ^ 2 := by push_cast; rfl
  rw [hcast2]
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  nlinarith [sq_nonneg (e.s : ℝ)]
lemma format_sector :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)
lemma format_volume :
    e.volume ≤ exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle *
      (e.k:ℝ)^(4 * Fintype.card e.B) := by
  rw [volume, Fintype.card_prod, Nat.cast_mul]
  refine le_trans (mul_le_mul e.format_sector e.format_joint (by positivity) (by positivity)) ?_
  rw [two_mul, Real.exp_add, show 4 * Fintype.card e.B = Fintype.card e.B + 3 * Fintype.card e.B by omega, pow_add]
  exact le_of_eq (by ring)
omit [Big e] in
lemma slot_pos : 0 < Fintype.card e.Slot := by
  rw [Fintype.card_congr e.slotEquiv]
  exact Fintype.card_pos
omit [Big e] in
lemma volume_pos : 0 < e.volume := by
  have := Fintype.card_pos_iff.mp e.slot_pos
  unfold volume
  exact Nat.cast_pos.mpr Fintype.card_pos
lemma bit_cap : e.volume ≤ exp ((e.k:ℝ)^2*e.ℓ) := by
  refine e.format_volume.trans ?_
  have h1 : exp (2 * (e.s : ℝ) ^ 3) * Fintype.card e.Idle * (e.k : ℝ) ^ (4 * Fintype.card e.B) ≤
      exp (2 * (e.s : ℝ) ^ 3) * exp (e.k * e.ℓ) * exp (4 * (Fintype.card e.B : ℝ) * log e.k) := by
    have hpow : (e.k : ℝ) ^ (4 * Fintype.card e.B) = exp (4 * (Fintype.card e.B : ℝ) * log e.k) := by
      rw [show 4 * (Fintype.card e.B : ℝ) = ((4 * Fintype.card e.B : ℕ) : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log e.k_pos_real]
    rw [hpow]
    gcongr
    exact e.idle_size
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs3 : 2 * (e.s : ℝ) ^ 3 ≤ e.k * e.ℓ := by
    have hsk := e.s_pow_le_k 4 (by omega)
    have hs := e.s_ge_big
    have hl := e.ellScale.2.2
    have h2s : 2 * (e.s : ℝ) ^ 3 ≤ e.k := by nlinarith [sq_nonneg (e.s : ℝ)]
    nlinarith
  have h4b : 4 * (Fintype.card e.B : ℝ) * log e.k ≤ e.k * e.ℓ := by
    have hlk : log e.k ≤ e.k := log_le_self_of_pos e.k_pos_real
    have hB : 4 * (Fintype.card e.B : ℝ) ≤ e.ℓ := by
      have h1' : (Fintype.card e.B : ℝ) ≤ e.s := e.b_le_s_real
      have h2' : 4 * (e.s : ℝ) ≤ e.k := by have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
      have h3' : (e.k : ℝ) ≤ e.ℓ := (le_self_pow₀ e.one_le_k (by norm_num : 11 ≠ 0)).trans e.k_pow_11_le_ell
      linarith
    exact mul_le_mul hB hlk (Real.log_nonneg e.one_le_k) e.ell_pos.le |>.trans_eq (mul_comm _ _)
  have hk := e.k_ge_big
  have hkl : 3 * (e.k : ℝ) * e.ℓ ≤ (e.k : ℝ) ^ 2 * e.ℓ := by
    have : 3 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 2 := by nlinarith
    nlinarith [e.ell_pos]
  linarith
lemma bit_size : e.bits ≤ (e.k:ℝ)^2*e.ℓ := by
  simpa [bits] using Real.log_le_log e.volume_pos e.bit_cap
omit [Big e] in
lemma move_bits : log (Fintype.card (e.J × e.MonIdx)) ≤ e.bits := by
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [volume, Nat.cast_le, Fintype.card_prod e.Sector, Fintype.card_prod e.Slot,
    Fintype.card_prod, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ e.slot_pos
public def quota : ℝ := (e.k:ℝ)^10 * e.ℓ
lemma sectors_quota : (Fintype.card e.Sector : ℝ) ≤ exp e.quota := by
  apply le_trans (b := e.volume)
  · rw [volume, Nat.cast_le, Fintype.card_prod e.Sector]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · refine e.bit_cap.trans (Real.exp_le_exp.mpr ?_)
    unfold quota
    have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 10 by omega)
    exact mul_le_mul_of_nonneg_right this e.ell_pos.le
private lemma mon_quota (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp e.quota := by
  refine (e.format_mon X hd hm).trans ?_
  have hpow : (e.k : ℝ) ^ Fintype.card X = exp ((Fintype.card X : ℝ) * log e.k) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log e.k_pos_real, Real.rpow_natCast]
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold quota
  have hX : (Fintype.card X : ℝ) ≤ 3 * e.s := by exact_mod_cast hm
  have hlk : log e.k ≤ e.k := log_le_self_of_pos e.k_pos_real
  have hs3 : (e.s : ℝ) ^ 3 ≤ e.k := e.s_pow_le_k 3 (by omega)
  have h3s : 3 * (e.s : ℝ) ≤ e.k := by have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
  have h1 : (Fintype.card X : ℝ) * log e.k ≤ (e.k : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (hX.trans h3s) hlk (Real.log_nonneg e.one_le_k) e.k_pos_real.le
  have hk := e.k_ge_big
  have hk10 : (e.k : ℝ) + (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
    have : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
    nlinarith
  have := mul_le_mul_of_nonneg_left e.ellScale.2.2 (pow_nonneg e.k_pos_real.le 10)
  linarith
lemma Y_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by have := e.valid.b_le; omega)
lemma M_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.M d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by rw [mem_card]; have := e.valid.b_le; omega)
lemma quota_pos : 0 < e.quota := by
  unfold quota; have := e.k_pos_real; have := e.ell_pos; positivity
lemma degree_lt_edge : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < 20 * Fintype.card e.B * e.k
  have hb := e.valid.b_pos
  have hk : 0 < e.k := by exact_mod_cast e.k_pos_real
  nlinarith
omit [Big e] in
lemma edge_le_deg : e.edge ≤ e.deg := by rw [e.deg_eq]; omega
lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ (e.k:ℝ)^20 * e.ℓ
  unfold quota
  rw [← pow_mul, ← pow_mul]
  have hs3030 : (e.s : ℝ) ^ 3030 * 2 ≤ (e.k : ℝ) ^ 10 := by
    have h1 : (e.s : ℝ) ^ 1000 ≤ e.k := e.s_pow_le_k 1000 le_rfl
    have h2 : ((e.s : ℝ) ^ 1000) ^ 4 ≤ (e.k : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    rw [← pow_mul] at h2
    have h3 : (e.s : ℝ) ^ 3030 * 2 ≤ (e.s : ℝ) ^ 4000 := by
      have hs := e.s_ge_big
      have hle : (e.s : ℝ) ^ 3031 ≤ (e.s : ℝ) ^ 4000 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have : (e.s : ℝ) ^ 3030 * 2 ≤ (e.s : ℝ) ^ 3030 * e.s := by gcongr; linarith
      rw [← pow_succ] at this
      exact this.trans hle
    have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
    exact h3.trans (h2.trans h4)
  have hmul := mul_le_mul_of_nonneg_right hs3030 (mul_nonneg (pow_nonneg e.k_pos_real.le 10) e.ell_pos.le)
  have heq1 : (e.s : ℝ) ^ (3 * 10 * 101) * ((e.k : ℝ) ^ 10 * e.ℓ + (e.k : ℝ) ^ 10 * e.ℓ) =
      ((e.s : ℝ) ^ 3030 * 2) * ((e.k : ℝ) ^ 10 * e.ℓ) := by ring
  have heq2 : (e.k : ℝ) ^ 10 * ((e.k : ℝ) ^ 10 * e.ℓ) = (e.k : ℝ) ^ 20 * e.ℓ := by ring
  linarith
public def chip : ℝ := e.recipe.length * e.dust
omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg
lemma chips_fit :
    (e.maxDepth + 2) * (4 * e.chip) ≤ e.setup.budget := by
  change (_ + _) * (4 * (e.recipe.length * (e.rankRatio * e.volume))) ≤
    exp (-(((e.s:ℝ)^3)^12)) * Fintype.card e.Idle *
      (e.k:ℝ)^(2 * (Fintype.card e.B + Fintype.card e.B))
  rw [show 2 * (Fintype.card e.B + Fintype.card e.B) = 4 * Fintype.card e.B by omega]
  calc
    _ ≤ (e.maxDepth + 2) * (4 * (e.recipe.length * (e.rankRatio *
        (exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B))))) := by
        have hr : 0 ≤ e.rankRatio := Real.exp_nonneg _
        have hd : 0 ≤ e.maxDepth := Real.exp_nonneg _
        gcongr
        exact e.format_volume
    _ = ((e.maxDepth + 2) * 4 * e.recipe.length * e.rankRatio * exp (2 * (e.s:ℝ)^3)) *
        Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B) := by simp only [mul_assoc]
    _ ≤ _ := by
      gcongr
      rw [recipe_length]
      unfold Config.maxDepth Config.rankRatio
      have hmd : exp (2 * (e.s : ℝ) ^ 2) + 2 ≤ exp (3 * (e.s : ℝ) ^ 2) := by
        have h1 : (2 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := by
          have hs := e.s_ge_big; nlinarith [Real.add_one_le_exp (2 * (e.s : ℝ) ^ 2)]
        have h2 : (3 : ℝ) ≤ exp ((e.s : ℝ) ^ 2) := by
          have hs := e.s_ge_big; nlinarith [Real.add_one_le_exp ((e.s : ℝ) ^ 2)]
        have h3 : exp (3 * (e.s : ℝ) ^ 2) = exp (2 * (e.s : ℝ) ^ 2) * exp ((e.s : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (2 * (e.s : ℝ) ^ 2)]
      have hrec : 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) ≤ exp (e.s : ℝ) := by
        push_cast
        have hB := e.b_le_s_real
        have hs := e.s_ge_big
        have h1 : 4 * (6 * (e.s : ℝ) + 4) ≤ (e.s : ℝ) ^ 2 := by nlinarith
        have h2 : (e.s : ℝ) ^ 2 ≤ exp (e.s : ℝ) := by
          have := Real.pow_div_factorial_le_exp (e.s : ℝ) e.s_pos.le 3
          norm_num [Nat.factorial] at this
          nlinarith
        nlinarith
      have hprod : (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) *
          exp (-(e.s : ℝ) ^ 50) * exp (2 * (e.s : ℝ) ^ 3) ≤
          exp (3 * (e.s : ℝ) ^ 2) * exp (e.s : ℝ) * exp (-(e.s : ℝ) ^ 50) * exp (2 * (e.s : ℝ) ^ 3) := by
        have : (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) =
            (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) := by ring
        rw [this]
        have hmul : (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) ≤
            exp (3 * (e.s : ℝ) ^ 2) * exp (e.s : ℝ) :=
          mul_le_mul hmd hrec (by positivity) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)) (Real.exp_nonneg _)
      refine hprod.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← pow_mul]
      apply Real.exp_le_exp.mpr
      have hs := e.s_ge_big
      have h36 : (e.s : ℝ) ^ 36 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h2 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h1 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 49 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 49 by omega)
      have h50 : (e.s : ℝ) ^ 50 = (e.s : ℝ) * (e.s : ℝ) ^ 49 := by rw [← pow_succ']
      have h36' : (e.s : ℝ) ^ (3 * 12) = (e.s : ℝ) ^ 36 := by norm_num
      rw [h36']
      nlinarith [pow_pos e.s_pos 49]
public def cap : ℝ := (e.k:ℝ)^3 * e.ℓ
lemma cap_pos : 0 < e.cap := by
  unfold cap; have := e.k_pos_real; have := e.ell_pos; positivity
lemma bits_le_quota : e.bits ≤ e.quota := by
  refine e.bit_size.trans ?_
  unfold quota
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by omega)) e.ell_pos.le
lemma toll_le {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  unfold deg Config.D cap padding quota
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have hk := e.k_ge_big
  have hl := e.ell_pos
  have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
  have hdeg : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by
    have : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
    nlinarith
  have hinner : (e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1 ≤
      2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have h1 : 5 * (e.s : ℝ) + 2 + 3 * (Fintype.card e.B : ℝ) ≤ 10 * (e.k : ℝ) := by linarith
    have h2 : (e.ℓ + 10 * (e.k : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ := by
      have hk3 : 11 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_k (by omega)
        nlinarith
      nlinarith [e.ellScale.2.2]
    linarith
  have hmul : 200 * (Fintype.card e.B : ℝ) * e.k *
      ((e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1) ≤
      (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) :=
    mul_le_mul hdeg hinner (by positivity) (by positivity)
  have h5 : (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) ≤ (e.k : ℝ) ^ 10 * e.ℓ / 10 := by
    have hk5 : 4000 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have : (e.k : ℝ) ^ 6 = (e.k : ℝ) * (e.k : ℝ) ^ 5 := by ring
      nlinarith [pow_pos e.k_pos_real 5]
    have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
    linarith
  exact hmul.trans h5
lemma dye_le {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := by
    refine e.bit_size.trans ?_
    unfold quota
    have hk := e.k_ge_big
    have hk10 : 10 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      nlinarith [pow_pos e.k_pos_real 2]
    have := mul_le_mul_of_nonneg_right hk10 e.ell_pos.le
    linarith
  unfold dye; linarith [e.toll_le h, e.quota_pos]
lemma shift_le : e.deg * (e.cap + 3) ≤ e.quota := by
  unfold deg Config.D cap quota
  push_cast
  have hB := e.b_le_s_real
  have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
  have hk := e.k_ge_big
  have hdeg : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by
    have : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
    nlinarith
  have hcap3 : (e.k : ℝ) ^ 3 * e.ℓ + 3 ≤ 2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have : (3 : ℝ) ≤ (e.k : ℝ) ^ 3 * e.ℓ := by
      have : (3 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
      nlinarith [e.ellScale.2.2]
    linarith
  have hmul := mul_le_mul hdeg hcap3 (by have := e.ell_pos; positivity) (by positivity)
  have h5 : 200 * (e.k : ℝ) ^ 2 * (2 * (e.k : ℝ) ^ 3 * e.ℓ) ≤ (e.k : ℝ) ^ 10 * e.ℓ := by
    have hk5 : 400 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have : (e.k : ℝ) ^ 6 = (e.k : ℝ) * (e.k : ℝ) ^ 5 := by ring
      nlinarith [pow_pos e.k_pos_real 5]
    have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
    linarith
  exact hmul.trans h5
lemma gas_le {a : ℝ} (h : e.quota ≤ a) : e.gas a ≤ (e.s:ℝ)^2 * a := by
  unfold gas
  rw [recipe_length]
  have hq : 2 ≤ e.quota := by
    unfold quota
    have hk : (2 : ℝ) ≤ (e.k : ℝ) ^ 10 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 10 by omega); linarith [e.k_ge_big]
    nlinarith [e.ellScale.2.2]
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have ha : 0 ≤ a := by linarith
  have hinner : a + e.bits + 2 ≤ 3 * a := by linarith [e.bits_le_quota]
  have hlen : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * 3 ≤ (e.s : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hmul : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * (a + e.bits + 2) ≤
      ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * (3 * a) := by gcongr
  have hmul2 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * 3 * a ≤ (e.s : ℝ) ^ 2 * a :=
    mul_le_mul_of_nonneg_right hlen ha
  linarith
lemma toll_to_quota {a : ℝ} (h : a ≤ e.cap) : e.toll a 1 ≤ e.quota :=
  (e.toll_le h).trans (by linarith [e.quota_pos])
lemma ell_le_cap : e.ℓ ≤ e.cap := by
  unfold cap
  have : (1 : ℝ) ≤ (e.k : ℝ) ^ 3 := one_le_pow₀ e.one_le_k
  nlinarith [e.ell_pos]
lemma s_le_ell : 10*(e.s:ℝ) ≤ e.ℓ := by
  have hs : 10 * (e.s : ℝ) ≤ e.k := by
    have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
  have hk : (e.k : ℝ) ≤ e.ℓ := (le_self_pow₀ e.one_le_k (by norm_num : 11 ≠ 0)).trans e.k_pow_11_le_ell
  linarith
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  unfold quota Config.goodPrec
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by omega)) e.ell_pos.le
lemma Machine.Small.opBound {e : Layout} [Big e]
    {K : Type} [NormedField K] {m : e.Machine K} {a : ℝ}
    (h : m.Small e.cap a) (ha : e.quota ≤ a) :
    m.OpBound a :=
  h.ops fee_one e.cap_pos.le ((e.toll_to_quota le_rfl).trans ha) le_rfl
private lemma alphabet_cost :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  have hlog_tile : log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
      ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * e.frameBound + 5) + (5 * e.s + 5) := by
    by_cases hc : (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) = 0
    · rw [hc, Real.log_zero]; unfold Config.frameBound; positivity
    · have hpos : 0 < (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
      simpa [Real.log_exp] using Real.log_le_log hpos h
  have hpow : log ((Fintype.card (e.Tile (7 * e.frameBound)) ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ) =
      ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hpow]
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have hnn : 0 ≤ ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hbound : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
      (e.s : ℝ) ^ 210 := by
    unfold Config.frameBound at hlog_tile
    have h1 : ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * (e.s : ℝ) ^ 200 + 5) + (5 * e.s + 5) ≤
        20 * (e.s : ℝ) ^ 202 := by
      have hb2 : (Fintype.card e.B : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hB hB (by positivity) e.s_pos.le
      have h200 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 200 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 200 by omega)
      have h202 : (e.s : ℝ) ^ 202 = (e.s : ℝ) ^ 2 * (e.s : ℝ) ^ 200 := by ring
      have h200' : (1 : ℝ) ≤ (e.s : ℝ) ^ 200 := one_le_pow₀ e.one_le_s'
      have h2' : (1 : ℝ) ≤ (e.s : ℝ) ^ 2 := one_le_pow₀ e.one_le_s'
      have hprod1 : ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * (e.s : ℝ) ^ 200 + 5) ≤
          (2 * (e.s : ℝ) ^ 2) * (8 * (e.s : ℝ) ^ 200) := by
        apply mul_le_mul
        · nlinarith
        · nlinarith
        · positivity
        · positivity
      nlinarith
    have h2 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) ≤ 10 * e.s := by push_cast; linarith
    have h3 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
        (10 * e.s) * (20 * (e.s : ℝ) ^ 202) :=
      mul_le_mul h2 (hlog_tile.trans h1) (Real.log_natCast_nonneg _) (by positivity)
    have h4 : (10 * e.s) * (20 * (e.s : ℝ) ^ 202) = 200 * (e.s : ℝ) ^ 203 := by ring
    have h5 : 200 * (e.s : ℝ) ^ 203 ≤ (e.s : ℝ) ^ 210 := by
      have : (e.s : ℝ) ^ 204 ≤ (e.s : ℝ) ^ 210 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have : (e.s : ℝ) ^ 204 = (e.s : ℝ) * (e.s : ℝ) ^ 203 := by ring
      nlinarith [pow_pos e.s_pos 203]
    linarith
  have hpow4 : (((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ)) ^ 4 ≤
      ((e.s : ℝ) ^ 210) ^ 4 := pow_le_pow_left₀ hnn hbound 4
  rw [← pow_mul] at hpow4
  exact hpow4.trans ((pow_le_pow_right₀ e.one_le_s' (by omega)).trans e.s1000_le_log_k)
private lemma degree_cost :
    ((e.recipe.length * e.deg : ℕ) : ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  rw [recipe_length]
  unfold deg Config.D
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have h1 : (6 * (Fintype.card e.B : ℝ) + 4) * (200 * (Fintype.card e.B : ℝ)) ≤ (e.s : ℝ) ^ 3 := by
    have ha1 : 6 * (Fintype.card e.B : ℝ) + 4 ≤ 10 * e.s := by linarith
    have ha2 : 200 * (Fintype.card e.B : ℝ) ≤ 200 * e.s := by linarith
    have hmul := mul_le_mul ha1 ha2 (by positivity) (by positivity)
    nlinarith [sq_nonneg (e.s : ℝ)]
  have h2 : (e.s : ℝ) ^ 3 ≤ exp ((e.s : ℝ) ^ 3) := by linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) e.k_pos_real.le
  linarith
private lemma plane_cost :
    e.planeCount * (e.k:ℝ)^(Fintype.card e.B - 1) ≤
      exp (((Fintype.card e.B : ℝ) - ((e.s:ℝ)^3)⁻¹) * log e.k) := by
  have hk : 0 < (e.k:ℝ) := e.k_pos_real
  have hk' : 0 ≤ log e.k := Real.log_natCast_nonneg _
  rw [Config.planeCount, ← Real.rpow_natCast, ← Real.rpow_add hk,
    Real.rpow_def_of_pos hk, mul_comm (log _), Nat.cast_sub e.valid.b_pos]
  gcongr
  have hs := e.s_ge_big
  have hinv : ((e.s : ℝ) ^ 3)⁻¹ ≤ (e.s : ℝ)⁻¹ :=
    inv_anti₀ e.s_pos (by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 3 by omega))
  linarith
lemma down_terminal {e : Layout} [Big e] (G : Strategy e.setup)
    {w : e.WorldData} {f : Net w e.frameBound} {m : e.Machine ℂ}
    (hm : f.Local m)
    (l : Lifts m e.frameBound)
    {g : e.B → ℂ} (hg : g ≠ 0) {vals : Finset ℂ}
    (hv : (vals.card : ℝ) ≤ e.planeCount)
    (hc : ∀ i, g ⬝ᵥ l.point (w.P false) i ∈ vals)
    {t r} (ht : t ≤ 1) (hr : r ≤ e.setup.budget) :
    Down G t r m.full := by
  obtain ⟨_,hd,hsize,h⟩ := f.flat_expands l hm
  obtain ⟨_,h',hd',he⟩ := expands_rectified h hd
  refine Down.unwear (g := f.flat false) (g' := f.flat false) ?_
  exact G.terminal_of_expands h' e.format_sector (e.format_Y e.edge_le_deg)
    (e.format_Y le_rfl) hd' e.degree_cost
    (by rw [he,hsize]; exact e.alphabet_cost)
    (Compiler.Samples.covered_of_hyperplanes g hg vals hv (fun s => hc s.1.tag))
    (Nat.sub_le ..) e.plane_cost ht hr
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Good ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}
section Demo
lemma demo_obstruction {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by
    unfold quota
    rw [le_div_iff₀ e.k_pos_real]
    have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 10 by omega)
    nlinarith [e.ell_pos]
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    unfold deg Config.D quota
    push_cast
    have hB := e.b_le_s_real
    have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
    have hk := e.k_ge_big
    have h1 : 200 * (Fintype.card e.B : ℝ) * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
      have h3 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have hmul : 200 * (Fintype.card e.B : ℝ) ≤ (e.k : ℝ) ^ 2 := by nlinarith
      have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg e.k_pos_real.le 2)
      have heq : (e.k : ℝ) ^ 2 * (e.k : ℝ) ^ 2 = (e.k : ℝ) ^ 4 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left e.ellScale.2.2 (pow_nonneg e.k_pos_real.le 10)
    linarith
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      unfold quota
      have hd : (e.setup.degree : ℝ) + 1 ≤ (e.edge : ℝ) := by exact_mod_cast e.degree_lt_edge
      have hB := e.b_le_s_real
      have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
      have hk := e.k_ge_big
      have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have hedge : (e.edge : ℝ) ≤ 20 * (e.k : ℝ) ^ 2 := by
        unfold edge; push_cast; nlinarith
      have h1 : ((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3) ≤ 20 * (e.k : ℝ) ^ 2 * (5 * e.ℓ) := by
        have h2l : 2 * e.ℓ + 3 ≤ 5 * e.ℓ := by linarith [e.ellScale.2.2]
        exact mul_le_mul (hd.trans hedge) h2l (by linarith [e.ell_pos]) (by positivity)
      have h2 : (Fintype.card e.B : ℝ) * (((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3)) ≤
          e.k * (20 * (e.k : ℝ) ^ 2 * (5 * e.ℓ)) :=
        mul_le_mul hB' h1 (by have := e.ell_pos; positivity) e.k_pos_real.le
      have h3 : 100 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := by
        have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h4' : (e.k : ℝ) ^ 4 = (e.k : ℝ) * (e.k : ℝ) ^ 3 := by ring
        nlinarith [pow_pos e.k_pos_real 3]
      have h4 := mul_le_mul_of_nonneg_right h3 e.ell_pos.le
      linarith)
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota
    stateIn := e.Y_quota e.edge_le_deg
    stateOut := e.Y_quota le_rfl
    memIn := e.M_quota e.edge_le_deg
    memOut := e.M_quota le_rfl
  }
variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}
lemma ideal_obstruction
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hd : CloseDown G 0 0 (e.goodPrec/4) ((v.ideal f M).full * mask T)) : False := by
  obtain ⟨pick,hp⟩ := hr.sends (f := f) ht
  refine demo_obstruction hx hp (hd.wear (Paths.output_tame f.valid)
    (Paths.encoder_tame f.valid).inv (by positivity) ?_)
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  have ht := e.threshold_le
  have hdye := e.dye_le hc
  unfold Config.goodPrec quota at *
  have hk := e.k_ge_big
  have h1 : (e.k : ℝ) ^ 20 + (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 / 4 := by
    have h20 : (e.k : ℝ) ^ 20 ≤ (e.k : ℝ) ^ 999 := pow_le_pow_right₀ e.one_le_k (by omega)
    have h10 : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 999 := pow_le_pow_right₀ e.one_le_k (by omega)
    have h1000 : (e.k : ℝ) ^ 1000 = (e.k : ℝ) * (e.k : ℝ) ^ 999 := by rw [← pow_succ']
    nlinarith [pow_pos e.k_pos_real 999]
  have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
  linarith
lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by
    unfold cap
    have hk := e.k_ge_big
    have hk3 : (100 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    have hs := e.s_le_ell
    nlinarith [e.ell_pos])
lemma ideal_bound (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota hc)⟩ le_rfl
lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by
    unfold Config.goodPrec
    have : (100 : ℝ) ≤ (e.k : ℝ) ^ 1000 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 1000 by omega); linarith [e.k_ge_big]
    nlinarith [e.ellScale.2.2]
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le le_rfl).trans (by
    unfold Config.goodPrec quota
    have hs : (e.s : ℝ) ^ 2 ≤ e.k := e.s_pow_le_k 2 (by omega)
    have hk := e.k_ge_big
    have h1 : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 := by
      have h12 : (e.k : ℝ) ^ 12 ≤ (e.k : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_k (by omega)
      have h11 : 4 * (e.k : ℝ) ^ 11 ≤ (e.k : ℝ) ^ 12 := by
        have : (e.k : ℝ) ^ 12 = (e.k : ℝ) * (e.k : ℝ) ^ 11 := by ring
        nlinarith [pow_pos e.k_pos_real 11]
      have : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ 4 * (e.k : ℝ) * (e.k : ℝ) ^ 10 := by
        have := mul_le_mul_of_nonneg_right hs (pow_nonneg e.k_pos_real.le 10); linarith
      have : 4 * (e.k : ℝ) * (e.k : ℝ) ^ 10 = 4 * (e.k : ℝ) ^ 11 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith)
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))
end Demo
variable {z : e.SampleData}
public def Victory (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) : Prop :=
  ∃ u y ctl, ¬ Down G 0 (4*e.chip) (load w z refHom u y ctl).full
lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _
variable {F U : ℝ}
lemma Tray.clean_bound {M} (hw : w.Valid) (hm : GLBound (B := e.B) (K := ℂ) e.ℓ M)
    {Y} (hy : Lattice e.ℓ Y) (i) :
    VecSmall e.cap ((Tray.clean (w.P false) M Y).η i) :=
  ((hy.bound i).gsmul ((hw.P_bound false).mul hm.inv)).mono
    (by
    unfold cap
    have hlog : log (Fintype.card e.B : ℝ) ≤ e.s :=
      (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
    have hs := e.s_le_ell
    have hk := e.k_ge_big
    have hk3 : (100 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    nlinarith [e.ell_pos])
lemma amplify_obstruction (h : e.ValidAmp F U)
    {v : e.Tray} {u} {f : Paths w} (hf : f.Simulated u)
    (hloc : w.LocalAt u F ((e.k:ℝ)^100*U))
    {M : GL e.B ℂ} (hm : GLBound e.ℓ M)
    {X} (hx : Lattice U X)
    (hr : v.Realizes (w.P false) M.val X (-100 * F))
    (hb : (v.actual w (f.dial M.val) u).OpBound U)
    (hd : Down G 0 (4*e.chip) (v.actual w (f.dial M.val) u).full) : False := by
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans h.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by
    unfold quota; exact le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.one_le_k)).trans hq
  have hU : 1 ≤ U := e.ellScale.2.2.trans hell
  let ctl := f.dial M.val
  obtain ⟨g,hg⟩ := Tray.find_net f.valid (by
    have h1 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 250 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 250 by omega)
    exact h1.trans h.frame) hloc
  have h1 : CloseDown G 0 (3*e.chip) ((e.k:ℝ)^80*U) (v.localized g ctl).full := by
    refine hd.near ((hg v ctl).full hb (by linarith only [hU]) le_rfl ?_ ?_) ?_
    · have := e.k_pos_real; positivity
    · have hgas := e.gas_le hq
      have hs : (e.s : ℝ) ^ 2 ≤ e.k := e.s_pow_le_k 2 (by omega)
      have hk := e.k_ge_big
      have h1 : (e.k : ℝ) ^ 80 + (e.s : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 100 := by
        have h80 : (e.k : ℝ) ^ 80 ≤ (e.k : ℝ) ^ 99 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h1' : (e.k : ℝ) ≤ (e.k : ℝ) ^ 99 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 99 by omega)
        have h100 : (e.k : ℝ) ^ 100 = (e.k : ℝ) * (e.k : ℝ) ^ 99 := by rw [← pow_succ']
        nlinarith [pow_pos e.k_pos_real 99]
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ U by linarith)
      linarith
    · unfold chip; exact le_of_eq (by ring)
  let v' := Tray.clean (w.P false) M
  have h2 : CloseDown G 0 (2*e.chip) ((e.k:ℝ)^60*U) ((v' X).localized g ctl).full := by
    obtain ⟨d,hd',he⟩ := hr.clean
    obtain ⟨_,ht,hchange⟩ := v.localized_nudge g ctl hd' (by
      exact (pow_le_pow_right₀ e.one_le_s' (by omega)).trans h.frame)
    rw [he] at hchange
    refine h1.push ht le_rfl hchange ?_ ?_
    · unfold chip; exact le_of_eq (by ring)
    · have hdye : e.dye 0 ≤ U := (e.dye_le e.cap_pos.le).trans hq
      have hk := e.k_ge_big
      have h1 : (e.k : ℝ) ^ 60 + 1 ≤ (e.k : ℝ) ^ 80 := by
        have h60 : (e.k : ℝ) ^ 60 ≤ (e.k : ℝ) ^ 79 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h1' : (1 : ℝ) ≤ (e.k : ℝ) ^ 79 := one_le_pow₀ e.one_le_k
        have h80 : (e.k : ℝ) ^ 80 = (e.k : ℝ) * (e.k : ℝ) ^ 79 := by rw [← pow_succ']
        nlinarith
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ U by linarith)
      linarith
  obtain ⟨Y,hy⟩ : ∃ Y : e.Points, Lattice e.ℓ Y := by
    obtain ⟨Y,hy⟩ := Lattice.exists_standard e
    exact ⟨Y,hy.mono (by
      unfold deg Config.D
      have hB := e.b_le_s_real
      have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
      have hk := e.k_ge_big
      have h1 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        push_cast; have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
        have : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_pos e.k_pos_real 2]
      have h2 : (e.k : ℝ) ^ 3 ≤ e.ℓ :=
        (pow_le_pow_right₀ e.one_le_k (by omega)).trans e.k_pow_11_le_ell
      exact h1.trans h2)⟩
  have h3 : CloseDown G 0 (2*e.chip) e.goodPrec (((v' Y).localized g ctl).full * mask e.keep) := by
    obtain ⟨_,_,hl,hr,hrows⟩ := (Tray.clean_slices (w.P false) M g ctl).mix hU hx (hy.mono hell)
    refine h2.mix hl hr hrows ?_
    have hbits : e.bits ≤ U := e.bits_le_quota.trans hq
    have hamp := h.ample
    unfold deg Config.D
    have hB := e.b_le_s_real
    have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
    have hk := e.k_ge_big
    have hdeg3 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      push_cast; have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_pos e.k_pos_real 2]
    have hdeg6 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 18 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg3 6
      rwa [← pow_mul] at h
    have hU0 : 0 ≤ U := by linarith
    have h60 : 1 + 2 * (e.k : ℝ) ^ 18 + 2 ≤ (e.k : ℝ) ^ 60 := by
      have h18 : (e.k : ℝ) ^ 18 ≤ (e.k : ℝ) ^ 59 := pow_le_pow_right₀ e.one_le_k (by omega)
      have h1' : (1 : ℝ) ≤ (e.k : ℝ) ^ 59 := one_le_pow₀ e.one_le_k
      have h60' : (e.k : ℝ) ^ 60 = (e.k : ℝ) * (e.k : ℝ) ^ 59 := by rw [← pow_succ']
      nlinarith
    have hmul1 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6 * U ≤ (e.k : ℝ) ^ 18 * U :=
      mul_le_mul_of_nonneg_right hdeg6 hU0
    have hmul2 := mul_le_mul_of_nonneg_right h60 hU0
    linarith
  have hback := (hg (v' Y) ctl).mono le_rfl
    (show e.goodPrec ≤ _ by
      have hk := e.one_le_k
      have h1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 100 := one_le_pow₀ hk
      exact h.ample.trans (le_mul_of_one_le_left (by linarith) h1))
  exact executed_obstruction hf hy (Tray.clean_realizes ..) (Finset.Subset.refl _) hm.mat
    (Tray.clean_bound f.valid hm hy) hback h3
lemma victory_amp (G : Strategy e.setup) (ha : e.ValidAmp F U) (hw : w.Valid)
    (h : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U) : Victory G w z := by
  obtain ⟨u,h,hu,hloc⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw h
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M.val, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans ha.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by
    unfold quota; exact le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.one_le_k)).trans hq
  have hl : Lattice U X :=
    ⟨grid, fun b => ⟨e.ell_pos.le.trans hell,
      fun j => (hg b j).trans (Real.exp_le_exp.mpr hell), hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M.val X (-100 * F) :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  exact amplify_obstruction ha hf hloc hm hl hr
    (Machine.Small.opBound ⟨hv,f.dial_cap hm.mat,hu⟩ hq) hd
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Steps ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith
variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]
public def LostAll (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) (t r : ℝ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : qbar →+* K) u y ctl, Down G t r (load w z σ u y ctl).full
public def LocalStep (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData)
    (t r : ℝ) (σ : qbar →+* K) : Prop :=
  ∀ {u y}, UnitBound u → UnitBound y →
    (∀ i, VecSmall (e.k * e.ℓ) (z.atPlace σ y i)) →
    ∀ ctl, Trail G t r (4*e.dust) (e.stepPrec w.H / 2) (load w z σ u y ctl)
variable [Big e]
lemma one_le_quota (e : Layout) [Big e] : 1 ≤ e.quota := by
  unfold quota; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ e.one_le_k) e.ellScale.2.2
lemma charge_floor (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge
lemma precision_room (hw : w.Valid) : 100 * e.quota ≤ e.stepPrec w.H := by
  unfold Config.stepPrec
  have h1 : (100 : ℝ) ≤ exp ((e.s : ℝ) ^ 10) := by
    have hs := e.s_ge_big
    have h10 : (100 : ℝ) ≤ (e.s : ℝ) ^ 10 := by
      have := pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 10 by omega); linarith
    linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 10)]
  exact mul_le_mul h1 (charge_floor hw) e.quota_pos.le (Real.exp_nonneg _)
lemma prec_nonneg (hw : w.Valid) : 0 ≤ e.stepPrec w.H := by
  linarith [precision_room hw, e.quota_pos]
lemma bridge_step (hw : w.Valid)
    {σ : qbar →+* K} (h : Bridge w w' z z' σ) (hl : LostAll G w' z' t r) :
    LocalStep G w z t r σ := by
  intro u y hu hy hb ctl
  obtain ⟨τ,D,g,⟨hD,ho,p,hh,hm⟩,hlabel,hs⟩ := h
  obtain ⟨u',hm⟩ := hm _ hu
  obtain ⟨y',hs⟩ := hs _ hy
  let n := (load w z σ u y ctl).cross w' p D g
  have hnb (i) : VecSmall e.cap (n.η i) := ((hb i).gsmul (hD false)).mono
    (by
    unfold cap
    have hb1 : log (Fintype.card e.B : ℝ) ≤ e.s := (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
    have h1 : e.k * e.ℓ + e.ℓ + log (Fintype.card e.B : ℝ) ≤ 3 * (e.k : ℝ) * e.ℓ := by
      have h1a : (e.ℓ : ℝ) ≤ e.k * e.ℓ := by nlinarith [e.one_le_k, e.ell_pos]
      have h2a : (e.s : ℝ) ≤ e.k * e.ℓ := by linarith [e.s_le_ell, e.ell_pos]
      linarith
    have hk3 : 3 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 3 by omega); have := e.k_ge_big; nlinarith
    nlinarith [e.ell_pos])
  have happrox : Machine.Approx e.dust (e.stepPrec w.H - 2*e.quota) n
      (load w' z' τ u' y' n.ctl) := by
    refine Machine.approx (funext hlabel).symm rfl rfl rfl ?_ hnb hs e.cap_pos.le
      (prec_nonneg hw) (by linarith only [e.shift_le, e.quota_pos])
    intro v i
    exact near_pushMove (hm v i) (hD v) e.ell_pos.le (by
      linarith only [e.toll_to_quota e.ell_le_cap, e.move_bits.trans e.bits_le_quota])
  obtain ⟨_,ha,he⟩ := cross_op hh ho z σ u y ctl
  have ht := (hl τ u' y' n.ctl).trail_after happrox
  refine (ht.align he ?_ e.ell_pos.le ?_).mono (by linarith only [e.dust_nonneg]) le_rfl
  · exact fun v => Gauge.Tame.of_linear (fun _ => D v) (fun _ => hD v) (ha v)
  · linarith only [e.dye_le e.ell_le_cap, precision_room hw, e.quota_pos]
variable {σ : GQ} {g : GL e.B e.Z}
public def marked (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z) (y : z.Param → ℂ) : e.Tray :=
  ⟨fun i => g.val *ᵥ z.label i, z.atPlace (conjHom σ) y⟩
lemma via_local (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  intro u y hu hy hb ctl
  obtain ⟨u',_,hu',ha,he⟩ := remark_op hr z hu y ctl
  have hloc : w.LocalAt u' e.frameBound (e.stepPrec w.H) := hl _ hu'
  obtain ⟨f,hf⟩ := Tray.find_net hw (by
    unfold Config.frameBound
    simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 200 by omega)) hloc
  have ht := cont y hy hb ctl u' f (fun v => hf v ctl)
  have ht' : Trail G t r (4*e.dust) (e.stepPrec w.H - 6*e.quota)
      (remarked w z σ g u' y ctl) := by
    refine ht.approx (hf (marked z σ g y) ctl) ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  refine ht'.align he (a := 0) ?_ le_rfl ?_
  · intro b
    exact Gauge.Tame.of_linear (fun _ => 1) (fun _ => GLBound.one) (fun s => by simp [ha])
  · linarith only [e.dye_le e.cap_pos.le, precision_room hw, e.quota_pos]
lemma terminal_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Terminal z (w.P false) σ g) (ht : t ≤ 1) (hbudget : r ≤ e.setup.budget) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v _ ctl _ f _
  obtain ⟨x,_,_,hx,hb,hg,hv,hc⟩ := h y hy
  have hd := down_terminal G (v.localized_local f ctl) ⟨x,hx,hb⟩ hg hv hc ht hbudget
  exact hd.trail_after (fun _ => (Near.refl _ _).mono (by linarith only [e.dust_nonneg]) le_rfl)
private lemma nudge_bound (hw : w.Valid) {v : e.Tray} (hv : ∀ i, VecSmall (e.k * e.ℓ) (v.η i))
    {d} (hd : ∀ i, VecSmall (-100 * e.frameBound) (frac e.n (d i))) (i) :
    VecSmall e.cap ((v.nudge (w.P false) d).η i) := by
  refine ((hv i).sub ((hd i).gsmul (hw.P_bound false))).mono ?_
  unfold cap Config.frameBound
  have hlog : log (Fintype.card e.B : ℝ) ≤ e.s :=
    (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
  have h1 : e.k * e.ℓ ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hk := e.k_ge_big
    have : 2 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 3 by omega); nlinarith
    nlinarith [e.ell_pos]
  have h2 : ((e.s : ℝ) + -100 * (e.s : ℝ) ^ 200 + log (Fintype.card e.B : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hfb : (0 : ℝ) ≤ (e.s : ℝ) ^ 200 := by positivity
    have hl : e.ℓ ≤ (e.k : ℝ) ^ 3 * e.ℓ / 4 := by
      have hk := e.k_ge_big
      have : (4 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
      nlinarith [e.ell_pos]
    linarith [e.s_le_ell]
  have hmax : max (e.k * e.ℓ) ((e.s : ℝ) + -100 * (e.s : ℝ) ^ 200 + log (Fintype.card e.B : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 :=
    max_le h1 h2
  have h1le : (1 : ℝ) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hk := e.k_ge_big
    have : (2 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    nlinarith [e.ellScale.2.2]
  linarith [e.s_le_ell]
lemma arch_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Tiny z z' (w.P false) w.H σ g) (hlost : LostAll G w z' t r) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v hv ctl u f hf
  obtain ⟨y',d,hlabel,hd,heta⟩ := h y hy
  have hb (i) : VecSmall (-100 * e.frameBound) (frac e.n (d i)) :=
    fun j => (hd i j).trans (by
      unfold Config.tiny Config.frameBound
      apply Real.exp_le_exp.mpr
      have hs := e.s_ge_big
      have h200 : (e.s : ℝ) ^ 200 ≤ (e.s : ℝ) ^ 249 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h250 : (e.s : ℝ) ^ 250 = (e.s : ℝ) * (e.s : ℝ) ^ 249 := by rw [← pow_succ']
      nlinarith [pow_pos e.s_pos 249])
  let v' := v.nudge (w.P false) d
  have ht1 : Trail G t r e.dust (e.stepPrec w.H - e.quota) (v'.actual w ctl u) := by
    apply (hlost refHom u y' ctl).trail_after
    refine Machine.approx (funext hlabel) rfl rfl rfl ?_ (nudge_bound hw hv hb) heta
      e.cap_pos.le (prec_nonneg hw) (by linarith only [e.shift_le])
    exact fun _ _ => (Near.refl _ _).mono
      (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  have ht2 : Trail G t r (2*e.dust) (e.stepPrec w.H - 2*e.quota) (v'.localized f ctl) := by
    refine ht1.approx (hf v').symm ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  obtain ⟨_,hg,he⟩ := v.localized_nudge f ctl hb (by
      unfold Config.frameBound
      exact pow_le_pow_right₀ e.one_le_s' (by omega))
  refine ht2.wear hg le_rfl he ?_ ?_
  · exact le_of_eq (by ring)
  · linarith only [e.dye_le e.cap_pos.le, e.one_le_quota]
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb
private lemma thin {P : Emb qbar → Prop} {δ c M : ℝ}
    {k : Emb qbar → ℝ}
    (lk : light k) (mk : c * δ ≤ mean qbar k) (nk : ∀ v, 0 ≤ k v)
    (hk : ∀ v, 0 < k v → k v = c ∧ P v)
    {d : Emb qbar → ℝ} (ld : light d) (nd : ∀ v, 0 ≤ d v)
    (md : mean qbar d ≤ M * δ / 2) (hc : 0 ≤ c) (hm : 0 < M) :
    ∃ j : Emb qbar → ℝ, light j ∧ c * δ / 2 ≤ mean qbar j ∧ (∀ v, 0 ≤ j v) ∧
      ∀ v, 0 < j v → d v ≤ M ∧ j v = c ∧ P v := by
  let j := {v | d v ≤ M}.indicator k
  have lj : light j := lk.indicator _
  have nj (v) : 0 ≤ j v := Set.indicator_nonneg (fun v _ => nk v) _
  refine ⟨j, lj, ?_, nj, ?_⟩
  · have aux (v) : M * (k v - j v) ≤ c * d v := by
      by_cases h : d v ≤ M
      · simpa [j,h] using mul_nonneg hc (nd v)
      · have hk' : k v ≤ c :=
          (le_or_gt (k v) 0).elim (fun h => h.trans hc) (fun h => (hk v h).1.le)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (show _ ≤ c by linarith [nj v]) hm.le |>.trans
          (mul_le_mul_of_nonneg_right (not_le.mp h).le hc)
    have := mean_mono ((lk.sub lj).const_mul M) (ld.const_mul c) aux
    rw [mean_const_mul, mean_sub, mean_const_mul] at this
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left md hc, mul_le_mul_of_nonneg_left mk hm.le]
  · intro v hv
    by_cases h : d v ≤ M
    · have e : j v = k v := by simp [j,h]
      rw [e] at hv ⊢
      exact ⟨h, hk v hv⟩
    · simp [j,h] at hv
variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}
public def Apt {K : Type} [NormedField K] (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* K) (d : ℝ) : Prop :=
  ∀ x, UnitBound x → (family w z σ x).Small (e.ℓ * d) (w.H * d)
variable [Big e]
lemma apt_weights (hw : w.Valid) (hz : z.Valid) :
    ∃ d : Emb qbar → ℝ, light d ∧ mean qbar d ≤ 3 ∧ (∀ v, v.arch 1 ≤ d v) ∧
      ∀ v, Apt w z v.cHom (d v) := by
  obtain ⟨h,lh,nh,mh,hh⟩ := hw.height
  obtain ⟨k,lk,nk,mk,hk⟩ := hz
  have hpos : 0 < w.H := e.quota_pos.trans_le (charge_floor hw)
  have epos := e.ell_pos
  let d (v : Emb qbar) := v.arch 1 + w.H⁻¹ * h v + e.ℓ⁻¹ * k v
  have bounds (v) : v.arch 1 ≤ d v ∧ h v ≤ w.H * d v ∧ k v ≤ e.ℓ * d v := by
    have hp := mul_nonneg (inv_nonneg.mpr hpos.le) (nh v)
    have kp := mul_nonneg (inv_nonneg.mpr epos.le) (nk v)
    have ap := v.arch_nonneg zero_le_one
    rw [← inv_mul_le_iff₀ hpos, ← inv_mul_le_iff₀ epos]
    unfold d
    constructor
    · linarith only [hp, kp]
    constructor <;> linarith only [ap, hp, kp]
  refine ⟨d, ((light_arch _).add (lh.const_mul _)).add (lk.const_mul _), ?_,
    fun v => (bounds v).1, ?_⟩
  · have bh : w.H⁻¹ * mean qbar h ≤ 1 := by rwa [inv_mul_le_iff₀ hpos, mul_one]
    have bk : e.ℓ⁻¹ * mean qbar k ≤ 1 := by rwa [inv_mul_le_iff₀ epos, mul_one]
    unfold d
    rw [mean_add, mean_add, mean_arch, mean_const_mul, mean_const_mul]
    linarith only [bh, bk]
  · intro v x hx
    obtain ⟨_,bh,bk⟩ := bounds v
    have hb := Real.one_le_exp ((nk v).trans bk)
    exact {
      eta i := VecSmall.mono (hk v (fun i => x (.sample i)) (fun _ => hx _) i) bk
      ctl := ⟨fun v i j => (hx (.speed v i j)).trans hb, fun i j => (hx (.pen i j)).trans hb⟩
      move p a := (hh v (fun i => x (.move i)) (fun _ => hx _) p a).mono bh
    }
lemma family_height (hw : w.Valid) {v : Emb qbar} {d : ℝ} (hb : v.arch 1 ≤ d)
    (hd : Apt w z v.cHom d) {x} (hx : UnitBound x) :
    MatSmall ((e.s:ℝ)^2*w.H*d) (family w z v.cHom x).full := by
  have h0 := (v.arch_nonneg zero_le_one).trans hb
  have hfee : Fee (completedAt v.base) (v.arch 1) := by
    unfold arch
    split
    · exact fee_one
    · rename_i h
      exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
  have hq := charge_floor hw
  have ht : e.toll (e.ℓ*d) (v.arch 1) ≤ w.H*d := by
    apply le_trans (b := e.toll e.ℓ 1 * d)
    · unfold toll
      simp only [mul_assoc, add_mul, one_mul]
      have := e.padding_nonneg
      gcongr
    · exact mul_le_mul_of_nonneg_right ((e.toll_to_quota e.ell_le_cap).trans hq) h0
  have h := (hd x hx).ops hfee (mul_nonneg e.ell_pos.le h0) ht le_rfl
  refine (h.full hfee).mono ?_
  change e.recipe.length * (_ + e.bits * _) ≤ _
  have hc : e.bits * v.arch 1 ≤ w.H*d := mul_le_mul (e.bits_le_quota.trans hq) hb
    (v.arch_nonneg zero_le_one) (e.quota_pos.le.trans hq)
  apply le_trans (b := e.recipe.length * (w.H*d + w.H*d))
  · gcongr
  rw [← two_mul, ← mul_assoc, mul_assoc _ w.H d, recipe_length]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (e.quota_pos.le.trans hq) h0)
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  nlinarith
lemma close_family {K : Type} [NormedField K] [CharZero K] {σ : qbar →+* K}
    (hw : w.Valid) {d : ℝ} (hb : d ≤ exp ((e.s:ℝ)^3)) (hd : Apt w z σ d)
    (h : LocalStep G w z t (r+4*e.chip) σ) {x} (hx : UnitBound x) :
    CloseDown G t r (e.stepPrec w.H/4) (family w z σ x).full := by
  have ha : e.ℓ*d ≤ e.k*e.ℓ := by
    have hd : d ≤ e.k := hb.trans e.exp_s3_le_k
    nlinarith [e.ell_pos]
  have hpos := e.quota_pos.trans_le (charge_floor hw)
  have hg : e.quota ≤ w.H * exp ((e.s:ℝ)^3) :=
    (charge_floor hw).trans (le_mul_of_one_le_right hpos.le (Real.one_le_exp (by positivity)))
  have hs := hd x hx
  have ht : Trail G t (r+4*e.chip) (4*e.dust) (e.stepPrec w.H/2) (family w z σ x) :=
    h (u := fun i => x (.move i)) (y := fun i => x (.sample i))
      (fun _ => hx _) (fun _ => hx _) (fun i => (hs.eta i).mono ha) (family w z σ x).ctl
  have hOp := (hs.mono (ha.trans (by
      unfold cap
      have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega)
      nlinarith [e.ell_pos]))
    (mul_le_mul_of_nonneg_left hb hpos.le)).opBound hg
  refine ht.close hOp (e.quota_pos.le.trans hg) ?_ (by linarith only [prec_nonneg hw]) ?_
  · rw [chip, mul_left_comm]
  · have hgas := e.gas_le hg
    unfold Config.stepPrec
    have hs := e.s_ge_big
    have h1 : (e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3) ≤ exp ((e.s : ℝ) ^ 10) / 4 := by
      have hs2 : (e.s : ℝ) ^ 2 ≤ exp ((e.s : ℝ) ^ 3) := by
        have h23 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_s' (by omega)
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
      have h4 : (4 : ℝ) ≤ exp ((e.s : ℝ) ^ 3) := by
        have : (4 : ℝ) ≤ (e.s : ℝ) ^ 3 := by
          have := pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 3 by omega); linarith
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
      have hprod : 4 * ((e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3)) ≤ exp ((e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 3)) := by
        have h1' := mul_le_mul_of_nonneg_right hs2 (Real.exp_nonneg ((e.s : ℝ) ^ 3))
        exact mul_le_mul h4 h1' (by positivity) (Real.exp_nonneg _)
      have h3 : exp ((e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 3)) = exp (3 * (e.s : ℝ) ^ 3) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h310 : 3 * (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 10 := by
        have h9 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
        have h10 : (e.s : ℝ) ^ 10 = (e.s : ℝ) * (e.s : ℝ) ^ 9 := by rw [← pow_succ']
        nlinarith [pow_pos e.s_pos 9]
      linarith [Real.exp_le_exp.mpr h310]
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
public def tick (e : Layout) := exp (-((e.s:ℝ)^3))
omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _
private lemma pay (hw : w.Valid) {a b : ℝ} (ha : a ≤ 3)
    (hb : (e.stepPrec w.H/4) * e.mass / 2 ≤ b) :
    e.setup.cost * (e.setup.L + (e.s:ℝ)^2*w.H*a) ≤ e.tick * b := by
  change (((e.s:ℝ)^3)^10)^100 * (e.quota + _) ≤ _
  have hpos := e.quota_pos.le.trans (charge_floor hw)
  apply le_trans (b := (((e.s:ℝ)^3)^10)^100 * (w.H + (e.s:ℝ)^2*w.H*3))
  · gcongr
    exact charge_floor hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hb e.tick_nonneg)
  unfold Config.stepPrec
  have base :
      (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
        e.tick * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
    unfold tick Config.mass
    rw [← pow_mul, ← pow_mul]
    have hs := e.s_ge_big
    have hpow : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ exp ((e.s : ℝ) ^ 5) := by
      have h1 : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ (e.s : ℝ) ^ 3005 := by
        have h2 : (1 + (e.s : ℝ) ^ 2 * 3) ≤ 4 * (e.s : ℝ) ^ 2 := by nlinarith
        have h3 : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ 32 * (e.s : ℝ) ^ 3002 := by
          have := mul_le_mul_of_nonneg_left h2 (pow_nonneg e.s_pos.le 3000)
          have : (e.s : ℝ) ^ 3000 * (4 * (e.s : ℝ) ^ 2) = 4 * (e.s : ℝ) ^ 3002 := by ring
          linarith
        have h4 : 32 * (e.s : ℝ) ^ 3002 ≤ (e.s : ℝ) ^ 3005 := by
          have : (e.s : ℝ) ^ 3003 ≤ (e.s : ℝ) ^ 3005 := pow_le_pow_right₀ e.one_le_s' (by omega)
          have : (e.s : ℝ) ^ 3003 = (e.s : ℝ) * (e.s : ℝ) ^ 3002 := by rw [← pow_succ']
          nlinarith [pow_pos e.s_pos 3002]
        linarith
      have hlog : (3005 : ℝ) * log e.s ≤ (e.s : ℝ) ^ 5 := by
        have hls := log_le_self_of_pos e.s_pos
        have h4 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 4 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 4 by omega)
        have h5 : (e.s : ℝ) ^ 5 = (e.s : ℝ) * (e.s : ℝ) ^ 4 := by rw [← pow_succ']
        nlinarith [pow_pos e.s_pos 4]
      have hsp : (e.s : ℝ) ^ 3005 = exp ((3005 : ℝ) * log e.s) := by
        rw [show (3005 : ℝ) = ((3005 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log e.s_pos]
      exact h1.trans (by rw [hsp]; exact Real.exp_le_exp.mpr hlog)
    have hrhs : exp (-(e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 10) / 4 * exp (-(e.s : ℝ) ^ 2) / 2) =
        exp ((e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2) / 8 := by
      have : exp (-(e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 10) * exp (-(e.s : ℝ) ^ 2) =
          exp ((e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    rw [hrhs, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hexp : (e.s : ℝ) ^ 5 ≤ (e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2 := by
      have h5 : (e.s : ℝ) ^ 5 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h2 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h10 : (e.s : ℝ) ^ 10 = (e.s : ℝ) * (e.s : ℝ) ^ 9 := by rw [← pow_succ']
      nlinarith [pow_pos e.s_pos 9]
    have h8 : ((e.s : ℝ) ^ (3 * 10 * 100) * (1 + (e.s : ℝ) ^ 2 * 3)) * 8 =
        8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) := by ring
    linarith [hpow.trans (Real.exp_le_exp.mpr hexp)]
  convert mul_le_mul_of_nonneg_right base hpos using 1 <;> ring
omit [Big e] in
private lemma eval_family {K : Type} [Field K] (σ : qbar →+* K) (x : Param w z → K) :
    (formatted (polyMachine w z).full).map (MvPolynomial.eval₂Hom σ x) =
      formatted (family w z σ x).full := by
  rw [map_formatted, Machine.map_full, eval_polyMachine]
lemma paid (hw : w.Valid) (hz : z.Valid) (ht : 0 ≤ t) (ht' : t + e.tick ≤ 1)
    (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    (h : Often e.mass fun a =>
      LocalStep G w z (t + e.tick) (r + 4*e.chip) (κ.comp a.toRingHom)) :
    LostAll G w z t r := by
  obtain ⟨d,ld,md,bd,hd⟩ := apt_weights hw hz
  have nd (v : Emb qbar) := (v.arch_nonneg zero_le_one).trans (bd v)
  have hp : 0 ≤ e.stepPrec w.H/4 := by linarith only [prec_nonneg hw]
  obtain ⟨k,lk,mk,nk,hk⟩ := h.alloc p κ hp
  have bm : mean qbar d ≤ exp ((e.s:ℝ)^3) * e.mass / 2 :=
    md.trans (by
      unfold Config.mass
      rw [← Real.exp_add]
      have hs := e.s_ge_big
      have h1 : (6 : ℝ) ≤ exp ((e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2) := by
        have h23 : (e.s : ℝ) ^ 3 = (e.s : ℝ) * (e.s : ℝ) ^ 2 := by rw [← pow_succ']
        have : (6 : ℝ) ≤ (e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2 := by nlinarith [pow_pos e.s_pos 2]
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2)]
      linarith)
  obtain ⟨j,lj,mj,nj,hj⟩ := thin lk mk nk hk ld nd bm hp (Real.exp_pos _)
  intro K _ _ σ u y ctl
  rw [Down, ← family_pack, ← eval_family]
  refine G.toGame.step_poly _ _ j ht (le_add_of_nonneg_right e.tick_nonneg) ht'
    (ld.const_mul ((e.s:ℝ)^2 * w.H)) lj ?_ nj ?_ ?_ ?_ σ _
  · exact fun v => mul_nonneg (mul_nonneg (sq_nonneg _)
      (e.quota_pos.le.trans (charge_floor hw))) (nd v)
  · rw [mean_const_mul, add_sub_cancel_left]
    exact pay hw md mj
  · intro v x hx
    rw [eval_family]
    exact formatted_small (family_height hw (bd v) (hd v) hx)
  · intro v hv x hx
    obtain ⟨hb,he,a,ha,hv⟩ := hj v hv
    have hs : LocalStep G w z (t+e.tick) (r+4*e.chip) v.cHom := by
      subst v
      rw [cHom_galois]
      exact ha
    rw [he,eval_family]
    exact (close_family hw hb (hd v) hs hx).surface
lemma lost_on_collapse (G : Strategy e.setup)
    {d : ℕ} (h : Collapse w z d)
    (ht : 0 ≤ t)
    (htick : t + (d+1)*e.tick ≤ 1)
    (hchip : r + (d+1)*(4*e.chip) ≤ e.setup.budget) :
    w.Valid ∧ LostAll G w z t r := by
  induction d generalizing w z t r with
  | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul] at htick hchip
      rw [Collapse] at h
      obtain ⟨hw,hz,hl,ho⟩ := h
      refine ⟨hw, paid hw hz ht htick none refHom (ho.mono le_rfl ?_)⟩
      rintro _ ⟨_,hr,he⟩
      exact terminal_step hw hl hr he htick hchip
  | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((_+1)*_), ← add_assoc] at htick hchip
      have ht' : t + e.tick ≤ 1 := le_trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) e.tick_nonneg)) htick
      have go {w' z'} (h' : Collapse w' z' d) :
          LostAll G w' z' (t+e.tick) (r+4*e.chip) :=
        (ih h' (add_nonneg ht e.tick_nonneg) htick hchip).2
      rw [Collapse] at h
      obtain ⟨hw,hz,h⟩ := h
      refine ⟨hw, ?_⟩
      rcases h with ⟨hl,ho⟩ | ⟨p,hp,σ,ho⟩
      · refine paid hw hz ht ht' none refHom (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hr,he,hc⟩
        exact arch_step hw hl hr he (go hc)
      · refine paid hw hz ht ht' (some ⟨p,hp.out⟩) σ (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hb,hc⟩
        exact bridge_step hw hb (go hc)
private lemma obstruction [Compiler.Principle]
    (hv : ∀ G : Strategy e.setup, w.Valid → Victory G w z)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    ¬ Collapse w z d := by
  intro h
  obtain ⟨G⟩ := Compiler.Principle.strategy _ e.setup_valid
  have hc : 4*e.chip + (d+1)*(4*e.chip) ≤ e.setup.budget :=
    le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) e.chip_nonneg]) e.chips_fit
  have ht : 0 + (d+1)*e.tick ≤ 1 := by
    unfold Config.maxDepth at hd
    unfold tick
    have hs := e.s_ge_big
    have h1 : (d : ℝ) + 1 ≤ exp (2 * (e.s : ℝ) ^ 2) + 1 := by linarith
    have h2 : exp (2 * (e.s : ℝ) ^ 2) + 1 ≤ exp ((e.s : ℝ) ^ 3) := by
      have h23 : (e.s : ℝ) ^ 3 = (e.s : ℝ) * (e.s : ℝ) ^ 2 := by rw [← pow_succ']
      have hdiff : 2 * (e.s : ℝ) ^ 2 + 1 ≤ (e.s : ℝ) ^ 3 := by nlinarith [pow_pos e.s_pos 2]
      have h2e : exp (2 * (e.s : ℝ) ^ 2) * 2 ≤ exp (2 * (e.s : ℝ) ^ 2 + 1) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      have h1e : (1 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      linarith [Real.exp_le_exp.mpr hdiff]
    have h3 : ((d : ℝ) + 1) * exp (-(e.s : ℝ) ^ 3) ≤ exp ((e.s : ℝ) ^ 3) * exp (-(e.s : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  obtain ⟨hw,hlose⟩ := lost_on_collapse G h le_rfl ht hc
  obtain ⟨u,y,ctl,hwin⟩ := hv G hw
  exact hwin (hlose refHom u y ctl)
lemma no_collapse [Compiler.Principle]
    (hw : w.Good) (hz : z.Good (w.P false))
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory G h hw hz) hd
lemma no_collapse_amp [Compiler.Principle]
    {F U} (ha : e.ValidAmp F U) (hw : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory_amp G ha h hw hz) hd
end OAI.NumberTheory.Transcendence.Mobile.Layout
namespace OAI.NumberTheory.Transcendence.Mobile
theorem AmpPrinciple.assemblyStep [Compiler.Principle] : AmpPrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc F U ha J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse_amp (e := e) ha hw hz hd
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
theorem MobilePrinciple.assemblyStep [Compiler.Principle] : MobilePrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse (e := e) hw hz hd

end OAI.NumberTheory.Transcendence.Mobile
end

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  fun hC => @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep hC
