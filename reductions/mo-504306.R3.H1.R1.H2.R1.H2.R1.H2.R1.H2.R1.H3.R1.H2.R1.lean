import OMAReductions.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

private lemma finsum_le_finsum {α : Type*} {f g : α → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  classical
  let S := (hf.union hg).toFinset
  have hs : Function.support f ⊆ ↑S := fun x hx => ((hf.union hg).mem_toFinset).mpr (Or.inl hx)
  have ht : Function.support g ⊆ ↑S := fun x hx => ((hf.union hg).mem_toFinset).mpr (Or.inr hx)
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset _ ht]
  exact Finset.sum_le_sum fun x _ => h x

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Module
variable {K : Type} [Field K] [NumberField K]
variable {I : Type}
public def Marks (r : ℕ) (x : I → K) : Prop :=
  ∀ v : FinPlace K,
    (v.abv r = 1 ∧ ∀ i, x i ≠ 0 → v.abv (x i) = 1) ∨
    v.abv r = (v.resPrime.val : ℝ)⁻¹
private lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  refine le_antisymm (v.isNonarchimedean.apply_natCast_le_one)
    (le_of_not_gt fun hv => h ?_)
  rw [← v.natCast_mem, ← v.abv_lt_one_iff, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_natCast]
  exact hv
private lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  left
  refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
  intro i hi
  have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
  simp only [map_mul, abv_one v hv, one_mul] at h'
  refine le_antisymm (h' (.inl i)) ?_
  have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
  rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''
public lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      height (r : K) ≤ finrank ℚ K * (2 * ∑ i, height (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
section
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Filter
public def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j
variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]
public structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)
namespace Witness
variable {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ}
  {I : Type} {x : I → K} (W : Witness u eval H x)
public instance wfieldN : ∀ i, Field (W.N i) := W.fieldN
public instance wnfN : ∀ i, NumberField (W.N i) := W.nfN
public instance wgroup : Group W.G := W.group
public instance wfin : Fintype W.G := W.fin
public instance wfieldE : Field W.E := W.fieldE
public instance wcharE : CharZero W.E := W.charE
public instance wfgE : Algebra.EssFiniteType ℚ W.E := W.fgE
public instance wact : MulSemiringAction W.G W.E := W.act
public instance wfieldL : Field W.L := W.fieldL
public instance wcharL : CharZero W.L := W.charL
public instance walg : Algebra W.L W.E := W.alg
public instance wfinite : FiniteDimensional W.L W.E := W.finite
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt (fun z => (v.map_neg z).symm)
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Module
section Closure
open IntermediateField
variable (F : Type) [Field F] [NumberField F]
private lemma bound_closure :
    finrank ℚ (normalClosure ℚ F ℂ) ≤ finrank ℚ F ^ finrank ℚ F := by
  have hr (σ : F →ₐ[ℚ] ℂ) : finrank ℚ σ.fieldRange = finrank ℚ F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure ℚ F ℂ =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[ℚ] ℂ).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[ℚ] ℂ => σ.fieldRange)
public structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [galois : IsGalois ℚ N]
  emb : F →+* N
  bound : finrank ℚ N ≤ finrank ℚ F ^ finrank ℚ F
public instance cloField (c : Closure F) : Field c.N := c.field
public instance cloNf (c : Closure F) : NumberField c.N := c.nf
public instance cloGal (c : Closure F) : IsGalois ℚ c.N := c.galois
public lemma exists_closure : Nonempty (Closure F) := by
  let N := normalClosure ℚ F ℂ
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : IsNormalClosure ℚ F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal ℚ N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite ℚ (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩)).toRingHom
    bound := bound_closure F
  }⟩
end Closure
variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

public structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G (Ultrafield u N)]
  rep : G → ∀ i, N i →+* N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : (Ultrafield u N)) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] (e : ∀ i, F i →+* N i)
    (x : (Ultrafield u N)) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map e a = Ultrafield.map e a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map e)
public instance symGrp (c : Symmetry u N) : Group c.G := c.group
public instance symFin (c : Symmetry u N) : Fintype c.G := c.fin
public instance symAct (c : Symmetry u N) : MulSemiringAction c.G (Ultrafield u N) := c.act
noncomputable section
private abbrev galPi := ∀ i, N i ≃ₐ[ℚ] N i

private def pointwise (f : (galPi N)) : (Ultrafield u N) →+* (Ultrafield u N) :=
  Ultrafield.map fun i => (f i).toAlgHom.toRingHom
private def hom : (galPi N) →* ((Ultrafield u N) ≃+* (Ultrafield u N)) :=
  letI : MulSemiringAction (galPi N) (Ultrafield u N) := {
    smul := fun f => pointwise u N f
    one_smul := by
      rintro x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise _ _ 1 _ = _
      rw [pointwise, Ultrafield.map_mk]
      rfl
    mul_smul := by
      intro f g x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise u N _ _ = pointwise u N f (pointwise u N g _)
      simp only [pointwise, Ultrafield.map_mk]
      rfl
    smul_zero := fun f => map_zero (pointwise u N f)
    smul_add := fun f => map_add (pointwise u N f)
    smul_one := fun f => map_one (pointwise u N f)
    smul_mul := fun f => map_mul (pointwise u N f)
  }
  MulSemiringAction.toRingAut (galPi N) _
private lemma hom_apply (f : (galPi N)) (x) :
    hom u N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  Ultrafield.map_mk _ _

private lemma hom_congr {f g : (galPi N)} (h : ∀ᶠ i in u, f i = g i) :
    hom u N f = hom u N g := by
  ext x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
  rw [hom_apply, hom_apply]
  exact Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => by rw [hi])
variable [∀ i, IsGalois ℚ (N i)]
private lemma finite_range {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) : Finite (MonoidHom.range (hom u N)) := by
  by_contra! h
  let a (k : Fin (r + 1)) : (MonoidHom.range (hom u N)) := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))
private lemma test_fixing {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [CharZero F] (e : F →+* K) (x : K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.toRatAlgHom.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩
public lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) :
    Nonempty (Symmetry u N) := by
  have := finite_range u N hr
  choose f hf using fun g : (MonoidHom.range (hom u N)) => g.property
  refine ⟨{
    G := (MonoidHom.range (hom u N))
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom.toRingHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u N σ, σ, rfl⟩ (fun a => ?_)
      change hom u N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      simp only [Ultrafield.map_mk, hom_apply, hσ]
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy
end
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
section Stable
open IntermediateField
private lemma stable {U G : Type} [Field U] [CharZero U] [Group G] [Finite G]
    [MulSemiringAction G U] (θ : G → K →+* U)
    (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (r : U) (hr : ∀ g : G, g • r = r)
    (B : Subfield U) (hθB : ∀ g x, θ g x ∈ B) (hrB : r ∈ B) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      (∀ g x, θ g x ∈ E) ∧ r ∈ E ∧ E ≤ B := by
  let σ g := (θ g).toRatAlgHom
  let F := (⨆ g, (σ g).fieldRange) ⊔ adjoin ℚ {r}
  have hfg : F.FG := by
    refine fg_sup (fg_iSup fun g => ?_) (fg_adjoin_of_finite (Set.finite_singleton r))
    rw [← essFiniteType_iff]
    let e : K ≃ₐ[ℚ] (σ g).fieldRange := AlgEquiv.ofInjectiveField (σ g)
    exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  let E := F.toSubfield
  have hθE g x : θ g x ∈ E := by
    have : (σ g).fieldRange ≤ F := (le_iSup (fun g => (σ g).fieldRange) g).trans le_sup_left
    exact this ⟨x, rfl⟩
  have hrE : r ∈ E := by
    have : adjoin ℚ {r} ≤ F := le_sup_right
    exact this (subset_adjoin _ _ rfl)
  have least (C : Subfield U) (h : ∀ g x, θ g x ∈ C) (hc : r ∈ C) : E ≤ C := by
    have hq (q : ℚ) : algebraMap ℚ U q ∈ C := by
      change (q : U) ∈ C
      rw [← map_ratCast C.subtype]
      exact (q : C).property
    change F ≤ C.toIntermediateField hq
    refine sup_le (iSup_le fun g => ?_)
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc))
    rintro _ ⟨x, rfl⟩
    exact h _ _
  refine ⟨E, essFiniteType_iff.mpr hfg, ⟨?_⟩, hθE, hrE, least B hθB hrB⟩
  intro g y hy
  refine least (E.comap (MulSemiringAction.toRingHom G U g)) ?_ ?_ hy
  · intro h x
    change g • θ h x ∈ E
    rw [hθ]
    apply hθE
  · change g • r ∈ E
    rw [hr]
    exact hrE
end Stable
variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) :
    ∃ r : ι → ℕ, (∀ i, 0 < r i) ∧ (∀ i, Marks (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite I
  have hb a : Ultrafield.mk (fun i => tests (x i) a) ∈ Ultrafield.bddHeight h := by
    rcases a with (⟨g, j⟩ | ⟨g, g', j⟩)
    · exact hx g j
    · change Ultrafield.mk ((fun i => x i g j) - fun i => x i g' j) ∈ _
      rw [map_sub]
      exact sub_mem (hx _ _) (hx _ _)
  choose C hC using fun a => Ultrafield.mk_mem_bddHeight.mp (hb a)
  choose r hr hm hh using fun i => exists_marker (tests (x i))
  refine ⟨r, hr, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨d * (2 * ∑ a, C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  refine (hh i).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (Nat.cast_le.mpr (hd i))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hi a) (by norm_num))
    ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => height_nonneg _)
variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}
private noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)
variable (eval H)
private lemma of_data (x : I → K)
    (S : Symmetry u N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* (Ultrafield u N)) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →+* N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ι → ℕ) (r_pos : ∀ i, 0 < r i)
    (marks : ∀ i, Marks (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness u eval H x) := by
  let t : (Ultrafield u N) := Ultrafield.mk (fun i => (r i : N i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, map_natCast]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
    r_pos := r_pos
    marks := marks
    E := E
    φ := E.subtype
    small z := Ultrafield.mem_bddHeight.mp (hE z.property)
    θ g := (θ g).codRestrict E (hθE g)
    smul_θ g h z := Subtype.ext (hθ g h z)
    rep_θ := rep
    rel_inv := ?_
    L := L
    fixed z := ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
    rat := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map (emb g) a = Ultrafield.map (emb g) a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      simpa only [Ultrafield.map_mk, rep] using hh (Ultrafield.mk (eval y))
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Rat.castHom (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩
variable {eval H} [Finite I]
private lemma of_closure [∀ i, IsGalois ℚ (N i)] (e : ∀ i, F i →+* N i)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u N hd
  let θ₀ := (Ultrafield.map e).comp (ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G (Ultrafield u N) g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map e (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hr, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hr hm hrB
public lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank ℚ (F i) ≤ d)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Filter Function Module
variable {K : Type} [Field K] [NumberField K]
section
lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl
lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')
lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _
lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step
lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl
section Penalty
variable {I A : Type}
lemma penalty_nonneg (v : Place K) (f : I → K) : 0 ≤ penalty v f := by
  unfold penalty
  split
  · exact le_rfl
  · exact step_nonneg v
lemma penalty_le (v : Place K) (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg v
  · exact le_rfl
lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := if_pos h
lemma penalty_of_nonunit {v : Place K} {f : I → K} (h : ¬ ∀ i, v.abv (f i) = 1) :
    penalty v f = step v := if_neg h
lemma finiteSupport_penalty [Finite I] [Finite A] {f : A → I → K}
    (hf : ∀ a i, f a i ≠ 0) (sel : Place K → A) :
    HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a i, v.abv (f a i) = 1 :=
    eventually_all.2 fun a => eventually_all.2 fun i => Place.eventually_one (hf a i)
  exact eventually_cofinite.mp (h.mono fun v hv => penalty_of_unit (hv (sel v)))
lemma finiteSupport_log [Finite A] (f : A → K) (sel : Place K → A) :
    HasFiniteSupport (fun v : Place K => Real.log (v.abv (f (sel v)))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a, Real.log (v.abv (f a)) = 0 :=
    eventually_all.2 fun a => Place.eventually_log (f a)
  exact eventually_cofinite.mp (h.mono fun v hv => hv (sel v))
end Penalty

public def ram : Place K → ℝ
  | .inf _ => 0
  | .fin v => (v.e - 1 : ℕ) * step v.place
lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)
lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]
end 
section Different
open NumberField FractionalIdeal

private lemma diff_ne : ((differentIdeal ℤ (𝓞 K)) : FracIdeal K) ≠ 0 :=
  coeIdeal_ne_zero.2 differentIdeal_ne_bot
private lemma diff_le (v : FinPlace K) : (differentIdeal ℤ (𝓞 K)) ≤ v.asIdeal ^ (v.e - 1) := by
  have hp := Ideal.under_ne_bot ℤ v.ne_bot
  apply Ideal.dvd_iff_le.1
  apply pow_sub_one_dvd_differentIdeal ℤ _ _ hp
  rw [Ideal.dvd_iff_le, FinPlace.e, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'
private lemma ram_le (v : FinPlace K) : ram v.place ≤ -Real.log (v.radius (differentIdeal ℤ (𝓞 K))) := by
  have hd := Real.log_le_log (v.radius_pos diff_ne)
    (v.radius_mono ((coeIdeal_le_coeIdeal K).mpr (diff_le v)))
  have hn : (v.asIdeal : FracIdeal K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log] at hd
  exact (neg_neg _).symm.le.trans (neg_le_neg hd)
private lemma ram_zero_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ram v.place = 0 := by
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  exact le_antisymm (by simpa only [hv, Real.log_one, neg_zero] using ram_le v)
    (ram_nonneg _)
public lemma finiteSupport_ram : HasFiniteSupport (ram (K := K)) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr ram_zero_cofinite)
public lemma ram_sum_le :
    ∑ᶠ v : Place K, v.weight * ram v ≤ Real.log |discr K| / finrank ℚ K := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] at hd
  rw [hd, div_eq_mul_inv, finsum_mul]
  apply finsum_le_finsum
  · exact eventually_cofinite.mp <| ram_zero_cofinite.mono fun v hv => mul_eq_zero_of_right _ hv
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
    simp only [hv, Real.log_one, mul_zero, neg_zero, zero_mul]
  · intro v
    refine (mul_le_mul_of_nonneg_left (ram_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl
end Different
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
section
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
variable {ι : Type} {u : Ultrafilter ι}
namespace Controlled
variable {α : ι → Type} {ρ c d : (Σ i, α i) → ℝ}
lemma zero : Controlled u ρ (fun _ ↦ 0) :=
  ⟨0, le_rfl, by simp⟩
lemma mono (hc : Controlled u ρ c)
    (h : ∀ᶠ i in u, ∀ x, |d ⟨i, x⟩| ≤ |c ⟨i, x⟩|) :
    Controlled u ρ d := by
  obtain ⟨C, nC, hC⟩ := hc
  exact ⟨C, nC, (h.and hC).mono fun _ hi x ↦ (hi.1 x).trans (hi.2 x)⟩
lemma abs (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ |c z|) :=
  hc.mono (by simp)
lemma neg (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ - c z) :=
  hc.mono (by simp)
lemma add (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z + d z) := by
  obtain ⟨C, nC, hC⟩ := hc
  obtain ⟨D, nD, hD⟩ := hd
  refine ⟨C + D, add_nonneg nC nD, ?_⟩
  filter_upwards [hC, hD] with i hc hd x
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc _) (hd _))
lemma sub (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z - d z) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg
lemma const_mul (a : ℝ) (hc : Controlled u ρ c) :
    Controlled u ρ (fun z ↦ a * c z) := by
  obtain ⟨C, nC, hC⟩ := hc
  refine ⟨|a| * C, mul_nonneg (abs_nonneg _) nC, hC.mono fun i hi x ↦ ?_⟩
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hi _) (abs_nonneg _)
variable {J : Type*} [Fintype J] {f : J → (Σ i, α i) → ℝ}
lemma sum (hf : ∀ j, Controlled u ρ (f j)) : Controlled u ρ (fun z ↦ ∑ j, f j z) := by
  choose C nC hC using hf
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ nC j), ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ hi j x)
lemma cases (hf : ∀ j, Controlled u ρ (f j))
    (h : ∀ᶠ i in u, ∀ x, d ⟨i, x⟩ = 0 ∨ ∃ j, |d ⟨i, x⟩| ≤ |f j ⟨i, x⟩|) :
    Controlled u ρ d := by
  apply (sum fun j ↦ (hf j).abs).mono
  filter_upwards [h] with i hi x
  rcases hi x with hz|⟨j, hj⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hj.trans ((Finset.single_le_sum (f := fun j ↦ |f j ⟨i, x⟩|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _))
lemma select (hf : ∀ j, Controlled u ρ (f j)) (g : (Σ i, α i) → J) :
    Controlled u ρ (fun z ↦ f (g z) z) :=
  cases hf (Eventually.of_forall fun _ _ ↦ Or.inr ⟨_, le_rfl⟩)
lemma iSup [Nonempty J] (hf : ∀ j, Controlled u ρ (f j)) :
    Controlled u ρ (fun z ↦ ⨆ j, f j z) := by
  apply cases hf
  exact Eventually.of_forall fun i x ↦ Or.inr
    ((exists_eq_ciSup_of_finite (f := fun j ↦ f j ⟨i, x⟩)).imp fun j hj ↦ by rw [hj])
end Controlled
public def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d
namespace Ticks
variable {d x : ℝ}
lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)
end Ticks
section NumberField
variable {K : Type} [Field K] [NumberField K]
lemma step_nonneg (w : Place K) : 0 ≤ step w := by
  cases w with
  | inf _ => exact le_rfl
  | fin v => exact Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)
lemma step_comap {L : Type} [Field L] [NumberField L] (f : K →+* L) (w : Place L) :
    step (w.comap f) = step w := by simp [step]
lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩
lemma ticks_rat (w : Place ℚ) (x : ℚ) : Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h ↦ (lt_irrefl (0 : ℝ) h).elim
  | fin v =>
    have he : v.e = 1 := (mul_eq_one.mp (Place.fin v).rat_deg).1
    exact (show Real.log v.resPrime.val / v.e = step (.fin v) by rw [he]; simp [step]) ▸
      ticks_fin v x
lemma ticks_ratCast (w : Place K) (x : ℚ) : Ticks (step w) (w.abv (x : K)) := by
  have h := ticks_rat (w.comap (algebraMap ℚ K)) x
  rw [step_comap, Place.abv_comap] at h
  exact h
end NumberField
variable {F : Type} [Field F] {h : ι → ℝ} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N}
    (L : ArithmeticLimit u h N φ)

lemma step_lim {v : L.V} (hv : 0 < L.τ v) :
    Tendsto (fun z ↦ step z.2 / L.scl z) (L.spot v) (𝓝 (L.τ v)) :=
  (L.τ_lim v).resolve_right (fun h ↦ hv.ne' h.1)
lemma eventual_fin {v : L.V} (hv : 0 < L.τ v) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, ¬ z.2.IsInf := by
  filter_upwards [(L.step_lim hv).eventually (lt_mem_nhds hv)] with z hz h
  simp [step, show z.2.base = none from h] at hz
lemma ticks_of_limit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t))
    (htick : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    Ticks t (L.G.abs v x) := by
  intro ht
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    ((L.val_lim v hX).div hd ht.ne') (by
      filter_upwards [hd.eventually (lt_mem_nhds ht), htick] with z hz hi
      obtain ⟨n, hn⟩ := hi ((div_pos_iff_of_pos_right (L.scl_pos z)).mp hz)
      exact ⟨n, (eq_div_iff hz.ne').mpr (by dsimp only; rw [hn, mul_div_assoc])⟩)
  exact ⟨n, (div_eq_iff ht.ne').mp hn.symm⟩
lemma ticks_rational {K : Type} [Field K] {σ : K →+* F}
    (hσ : RationalImage u φ σ) (v : L.V) (x : K) :
    Ticks (L.τ v) (L.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hσ x
  exact fun ht ↦ L.ticks_of_limit v hX (d := fun z ↦ step z.2) (L.step_lim ht)
    (Eventually.of_forall fun _ ↦ ticks_ratCast _ _) ht
lemma eventual_pos (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, 0 < z.2.abv (X z.1) :=
  ((L.proj v).eventually (Ultrafield.mk_ne_zero.mp
    (hX ▸ (map_ne_zero φ).mpr hx))).mono fun z hz ↦ z.2.abv.pos hz
lemma eventual_unit_of_lt (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (ht : |Real.log (L.G.abs v x)| < t)
    (hd : ∀ᶠ z in L.spot v, t ≤ d z / L.scl z)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 := by
  filter_upwards [L.eventual_pos v hX hx, hd, htick,
    (L.val_lim v hX).abs.eventually (gt_mem_nhds ht)] with z hp hz hi h
  rw [abs_div, abs_of_pos (L.scl_pos z)] at h
  exact not_not.mp fun hn ↦ ((div_lt_div_iff_of_pos_right (L.scl_pos z)).mp
    (h.trans_le hz)).not_ge (hi.le_abs_log hp hn)
lemma eventual_nonunit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    (hne : L.G.abs v x ≠ 1) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) ≠ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, Ultrafield.mk_eq_zero] at hX
    filter_upwards [(L.proj v).eventually hX] with z hz
    simp [hz]
  have hl : Real.log (L.G.abs v x) ≠ 0 :=
    fun e ↦ hne (by rw [← Real.exp_log ((L.G.abs v).pos hx), e, Real.exp_zero])
  filter_upwards [(L.val_lim v hX).eventually (compl_singleton_mem_nhds hl)] with z hz h
  exact hz (by simp [h])
lemma eventual_unit_iff (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t)) (ht : 0 < t)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 ↔ L.G.abs v x = 1 := by
  by_cases he : L.G.abs v x = 1
  · have hx : x ≠ 0 := by rintro rfl; simp at he
    simp only [he, iff_true]
    obtain ⟨r, rp, hr⟩ := exists_between ht
    exact L.eventual_unit_of_lt v hX hx (by simpa [he] using rp)
      (hd.eventually (le_mem_nhds hr)) htick
  · simpa only [he, iff_false] using L.eventual_nonunit v hX he
lemma total_limit {c} (hc : Controlled u L.ρ c) {g : L.V → ℝ}
    (hg : ∀ v, Tendsto (fun z ↦ c z / L.scl z) (L.spot v) (𝓝 (g v))) :
    Integrable g L.G.μ ∧
    Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
      (𝓝 (∫ v, g v ∂L.G.μ)) := by
  obtain ⟨g', hint, hg', ht⟩ := L.integral hc
  have he : g = g' := funext fun v ↦ tendsto_nhds_unique (hg v) (hg' v)
  exact he.symm ▸ And.intro hint ht
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Module Function OAI.NumberTheory.Transcendence.Arith
section Stage
variable {K I A : Type} [Field K] [NumberField K]
public def price (v : Place K) (r : ℕ) (x : I → K) : ℝ :=
  min (ram v + penalty v x) |Real.log (v.abv r)|
public lemma price_nonneg (v : Place K) (r : ℕ) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (ram_nonneg _) (penalty_nonneg _ _)) (abs_nonneg _)
private lemma price_support (r : ℕ) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (r : K)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)
public def income (f : A → I → K) (J : A → K) (sel : Place K → A) : ℝ :=
  ∑ᶠ v : Place K, v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))
private def cost (r : ℕ) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))
private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : ℕ) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * cost r f J sel (v.comap e)) + income f J sel ≤
      Real.log |NumberField.discr K| / finrank ℚ K := by
  have hs : HasFiniteSupport (cost r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * cost r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  refine le_trans ?_ ram_sum_le
  refine finsum_le_finsum (hc.add hi) (finiteSupport_ram.mul_right _) ?_
  intro v
  rw [← mul_add, cost, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le
end Stage
namespace Witness
open MeasureTheory Topology
open ArithmeticLimit (Controlled)
variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
public abbrev Site := Σ i, Place (W.N i)
include W in
public lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi
variable [∀ i, NumberField (F i)]
public def base (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1)
public lemma abv_base (g : W.G) (z : W.Site) (y : F z.1) :
    (W.base g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..
variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)
public def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.base g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)
variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)
private def charge (z : W.Site) : ℝ :=
  cost (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.base g z)
private lemma control [Fintype A] : Controlled u ℓ.ρ (W.charge f J sel g) := by
  unfold charge cost
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_base, map_natCast]
  · simp_rw [abv_base]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.base g z))
private lemma charge_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.charge f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.base g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [charge, cost, hz, abv_base, sub_div, sub_add_cancel]
variable [Fintype A] [Finite D]
public lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.charge_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i) (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h
variable {k}
variable {ι : Type*}
lemma li_dlog_iff [CharZero K] {x : ι → K} :
    LinearIndependent K (dlog k ∘ x) ↔ AlgebraicIndependent k x := by
  constructor
  · intro h
    have hne (i) : x i ≠ 0 := by
      intro hn
      exact h.ne_zero i (by simp [hn])
    rw [ai_iff_li_differential]
    let u := fun i => Units.mk0 _ (hne i)
    have he : (D k K) ∘ x = u • (dlog k ∘ x) :=
      funext fun _ => (self_smul_dlog _ _).symm
    rw [he]
    exact h.units_smul u
  · intro h
    exact (ai_iff_li_differential.mp h).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (h.ne_zero i)))
variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]
lemma exists_extend_dual (f : Ω[K⁄k] →ₗ[K] L) :
    ∃ g : Ω[L⁄k] →ₗ[L] L, ∀ w, g (KaehlerDifferential.map k k K L w) = f w := by
  obtain ⟨d, hd⟩ := extend_derivation (E := L) (f.compDer (D k K))
  refine ⟨d.liftKaehlerDifferential, fun w => ?_⟩
  have htop : w ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    trivial
  induction htop using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, rfl⟩ := hw
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hd x
  | zero => simp
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul, LinearMap.map_smul_of_tower]
lemma li_map_iff {x : ι → Ω[K⁄k]} :
    LinearIndependent L (KaehlerDifferential.map k k K L ∘ x) ↔ LinearIndependent K x := by
  constructor
  · intro h
    refine LinearIndependent.of_comp (KaehlerDifferential.map k k K L) (h.restrict_scalars ?_)
    simpa [Algebra.smul_def] using (algebraMap K L).injective
  · intro h
    rw [li_iff_dual]
    intro y
    obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap h y
    obtain ⟨g, hg⟩ := exists_extend_dual L f
    exact ⟨g, fun i => (hg _).trans (hf i)⟩
omit [CharZero L] in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x
lemma dlog_mem_span_iff {x : L} :
    dlog k x ∈ Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) ↔
    IsAlgebraic K x := by
  change _ ∈ Submodule.span _ (Set.range (dlog k ∘ (algebraMap K L))) ↔ _
  rw [Set.range_comp, span_dlog_eq, dlog_mem_dSpan_iff, ← ker_relative, LinearMap.mem_ker, map_D]
  exact OAI.NumberTheory.Transcendence.Fields.D_eq_zero
variable (k K)
lemma span_dlog_of_algebraic [Algebra.IsAlgebraic K L] :
    Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) = ⊤ := by
  apply top_unique
  rw [← span_dlog, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (dlog_mem_span_iff L).mpr (Algebra.IsAlgebraic.isAlgebraic _)
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.TangentExtension
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]
lemma dual_ext {M : Type*} [AddCommGroup M] [Module N M] {f g : Ω[N⁄k] →ₗ[N] M}
    (h : ∀ x, f (dlog k (algebraMap K N x)) = g (dlog k (algebraMap K N x))) :
    f = g := by
  apply LinearMap.ext_on (span_dlog_of_algebraic k K N)
  rintro _ ⟨x, rfl⟩
  exact h x
open Module
omit [Algebra.IsAlgebraic K N] in
private theorem exists_dual (f : Dual K Ω[K⁄k]) :
    ∃ g : Dual N Ω[N⁄k], ∀ x, g (dlog k (algebraMap K N x)) =
      algebraMap K N (f (dlog k x)) := by
  obtain ⟨g, hg⟩ := exists_extend_dual N ((Algebra.linearMap K N).comp f)
  exact ⟨g, fun x => by rw [← map_dlog, hg]; rfl⟩
public def extendDual : Dual K Ω[K⁄k] →ₗ[K] Dual N Ω[N⁄k] where
  toFun f := (exists_dual k K N f).choose
  map_add' f g := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.add_apply, (exists_dual k K N _).choose_spec]
  map_smul' r f := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.smul_apply, (exists_dual k K N _).choose_spec, Algebra.smul_def]
lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x
lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]
variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]
lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Module
variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

section
open KaehlerDifferential
variable (E)
public def extend : (Derivation ℚ L L) →ₗ[L] Dual E Ω[E⁄ℚ] :=
  (extendDual ℚ L E).comp (linearMapEquivDerivation ℚ L).symm.toLinearMap
lemma extend_D (d : (Derivation ℚ L L)) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]
lemma extend_dlog (d : (Derivation ℚ L L)) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]
variable {E}
public def logdet (d : I → (Derivation ℚ L L)) (x : I → E) : E :=
  (Matrix.of fun i j => extend E (d i) (dlog ℚ (x j))).det
lemma logdet_map (σ : E →ₐ[L] E) (d : I → (Derivation ℚ L L)) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm
end
section Determinant
variable {K : Type} [Field K] [CharZero K]
private lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → (Derivation ℚ L L), (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl
private lemma detect (m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → (Derivation ℚ L L), m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]
variable [Algebra K E]
omit [CharZero E] in
private lemma eval_det (b : Basis I K Ω[K⁄ℚ]) (P : I → Ω[K⁄ℚ] →ₗ[K] E)
    (x : I → Ω[K⁄ℚ]) :
    (Matrix.of fun i j => P i (b j)).det * algebraMap K E (b.det x) =
      (Matrix.of fun i j => P i (x j)).det := by
  rw [Basis.det_apply, (algebraMap K E).map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (x j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.of_apply, map_smul, Algebra.smul_def, mul_comm]
  rfl
end Determinant
variable {K : Type} [Field K] [CharZero K]
private lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap L (fun _ : I => (Derivation ℚ L L)) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)
variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]
section Trace
variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
public def conjugate (g : G) : E →ₐ[L] E where
  __ := MulSemiringAction.toRingHom G E g
  commutes' x := (fixed _).mpr ⟨x, rfl⟩ g
include fixed in
omit [CharZero L] [CharZero E] [FiniteDimensional L E] in
private lemma trace : ∃ t : E →ₗ[L] L, ∀ z, algebraMap L E (t z) = ∑ g : G, g • z := by
  let f : E →ₗ[L] E := ∑ g : G, (conjugate fixed g).toLinearMap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
    (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
  refine ⟨p.comp f, fun z => ?_⟩
  have hf : f z = ∑ g : G, g • z := LinearMap.sum_apply _ _ _
  rw [LinearMap.comp_apply, ← hf]
  have hfix (g : G) : g • f z = f z := by
    rw [hf, Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z)
  obtain ⟨x, hx⟩ := (fixed _).mp hfix
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hp x)
include fixed in
omit [CharZero L] [FiniteDimensional L E] [Fintype I] [DecidableEq I] in
private lemma tensor_norm {P : Type} [AddCommGroup P] [Module L P]
    (s : MultilinearMap L (fun _ : I => P) E) (hs : ∃ d, s d ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => P) L, m ≠ 0 ∧
      ∀ d, algebraMap L E (m d) =
        ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
  obtain ⟨t, ht⟩ := trace fixed
  let m : MultilinearMap L (fun _ : Σ _ : G, I => P) L :=
    t.compMultilinearMap ((MultilinearMap.mkPiAlgebra L G E).compMultilinearMap
      fun g => (conjugate fixed g).toLinearMap.compMultilinearMap s)
  have hm d : algebraMap L E (m d) =
      ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
    change algebraMap L E (t (∏ g : G, g • s (fun i => d ⟨g, i⟩))) = _
    rw [ht]
    simp only [Finset.smul_prod', mul_smul]
  refine ⟨m, ?_, hm⟩
  intro h
  obtain ⟨d, hd⟩ := hs
  have eq (h : G) : (∏ g : G, (h * g) • s d) = ∏ g : G, g • s d :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun g => g • s d)
  have hm' := hm (fun p => d p.2)
  simp only [h, zero_apply, map_zero, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hm'
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Finset.prod_ne_zero_iff.mpr ?_) hm'.symm
  exact fun g _ => (map_ne_zero (conjugate fixed g)).mpr hd
end Trace
public lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => (Derivation ℚ L L)) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set (Derivation ℚ L L)) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → (Derivation ℚ L L), (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → (Derivation ℚ L L)) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Transcendence.Deep.Gauss.Core
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Polynomial
namespace Gauss
open scoped NNReal
section Fractions
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
include hv in
public def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b
@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl
theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L : Type*} [Field L]
public def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))
theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
public def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)
theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _
@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)
end Fractions
section Polynomial
variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)
theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i
variable (hv : IsNonarchimedean v)
public def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k : Type*} [Field k]
section
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
public def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)
theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _
@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _
@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]
@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a
@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp
@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f
end
variable {Ω : Type*} [NormedField Ω]
public structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι : k →+* Ω} {x : Ω}
public def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (ι a) (ι b)
@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl
variable [IsUltrametricDist Ω]
theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)
theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)
end Gauss
namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx
theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this
omit hx in
theorem transcendental [Algebra k Ω] (hx : IsGauss (algebraMap k Ω) x) :
    Transcendental k x :=
  transcendental_iff_injective.2 hx.eval_injective
theorem ne_zero : x ≠ 0 := norm_pos_iff.mp (hx.norm_eq_one.symm ▸ zero_lt_one)
public def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective
@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _
@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]
@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]
@[simp] theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a
variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']
theorem restrict (j : k' →+* k) : IsGauss (ι.comp j) x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using hx.norm_coeff_le (f.map j) i
omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩
theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx
variable [IsUltrametricDist Ω]
theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩
theorem norm_eval (f : k[X]) (v : AbsoluteValue k ℝ) (he : ∀ a, ‖ι a‖ = v a) :
    ‖f.eval₂ ι x‖ = f.gaussNorm v 1 :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [hx.norm_eval_le_iff, Gauss.gaussNorm_le_iff, he]
theorem norm_evalRat (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (he : ∀ a, ‖ι a‖ = v a) (f : RatFunc k) : ‖hx.evalRat f‖ = gaussAbs v hv f := by
  rw [← f.num_div_denom]
  simp only [map_div₀, evalRat_polynomial, gaussAbs_polynomial, norm_div, hx.norm_eval _ v he]
omit hx in
theorem of_multiples (h : ‖x‖ = 1)
    (hgood : ∀ f : k[X], f ≠ 0 → ∃ g : k[X], g ≠ 0 ∧ f ∣ g ∧
      ∀ i, ‖ι (g.coeff i)‖ ≤ ‖g.eval₂ ι x‖) :
    IsGauss ι x := by
  refine ⟨h, fun f i ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, hne, ⟨g, rfl⟩, hfg⟩ := hgood f hf
  let v := Gauss.polyAbs (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have hv (p : k[X]) := (Gauss.gaussNorm_le_iff (Gauss.pullAbs ι) (f := p)).mp le_rfl
  apply le_trans (hv f i)
  apply le_of_mul_le_mul_right _ (v.pos (right_ne_zero_of_mul hne))
  change v f * v g ≤ _
  rw [← map_mul]
  apply le_trans ((Gauss.gaussNorm_le_iff (Gauss.pullAbs ι)).mpr hfg)
  rw [eval₂_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Gauss.norm_eval_le h.le g (hv g)) (norm_nonneg _)
theorem extend [Algebra k k'] [Algebra.IsAlgebraic k k']
    (j : k' →+* Ω) (hj : j.comp (algebraMap k k') = ι) : IsGauss j x := by
  subst ι
  apply of_multiples hx.norm_eq_one
  intro f hf
  obtain ⟨g, hg, h⟩ := exists_dvd_map_of_isAlgebraic (R := k) hf
  refine ⟨_, ?_, h, fun i ↦ ?_⟩
  · exact Polynomial.map_ne_zero hg
  · rw [coeff_map, eval₂_map]
    exact hx.norm_coeff_le g i
omit [IsUltrametricDist Ω] in
theorem pow {n : ℕ} (hn : 0 < n) : IsGauss ι (x ^ n) := by
  refine ⟨by simp [norm_pow, hx.norm_eq_one], fun f i ↦ ?_⟩
  have h := hx.norm_coeff_le (expand k n f) (i * n)
  rw [coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn] at h
  change ‖ι _‖ ≤ ‖(f.comp (X ^ n)).eval₂ ι x‖ at h
  rwa [eval₂_comp, eval₂_pow, eval₂_X] at h
omit hx in
theorem of_pow {n : ℕ} (hx : IsGauss ι (x ^ n)) (hn : 0 < n) : IsGauss ι x := by
  have h := hx.norm_eq_one
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h
  apply of_multiples h
  intro f hf
  have ha : IsAlgebraic k (AdjoinRoot.root f) :=
    ⟨f, hf, (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self⟩
  obtain ⟨g, hg, hĝ⟩ := ha.pow n
  refine ⟨expand k n g, (expand_ne_zero hn).2 hg, ?_, fun i ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    change (aeval (AdjoinRoot.root f)) (g.comp (X ^ n)) = 0
    rwa [aeval_comp, map_pow, aeval_X]
  · rw [coeff_expand hn]
    split
    · change ‖ι _‖ ≤ ‖(g.comp (X ^ n)).eval₂ ι x‖
      rw [eval₂_comp, eval₂_pow, eval₂_X]
      exact hx.norm_coeff_le _ _
    · simp
omit [IsUltrametricDist Ω] in
theorem inv : IsGauss ι x⁻¹ := by
  refine ⟨by simp [hx.norm_eq_one], fun f i ↦ ?_⟩
  let := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
  rw [← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,
    hx.norm_eq_one, inv_one, one_pow, mul_one]
  simpa only [coeff_reverse, revAt_invol] using
    hx.norm_coeff_le f.reverse (revAt f.natDegree i)
end IsGauss
theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i
namespace Gauss
theorem coeff_interleave {A : Type*} [CommSemiring A] {n : ℕ} (f : Fin n → A[X])
    (i : Fin n) (m : ℕ) :
    (∑ j, expand A n (f j) * X ^ (j : ℕ)).coeff (m * n + i) = (f i).coeff m := by
  have hn : 0 < n := i.pos
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn]
  · intro j _ h
    rw [coeff_mul_X_pow']
    split
    case isTrue hj =>
      rw [coeff_expand hn, if_neg]
      rintro ⟨q, hq⟩
      have h' : m * n + (i : ℕ) = q * n + j := by
        rw [Nat.mul_comm q, ← hq, Nat.sub_add_cancel hj]
      have := congrArg (· % n) h'
      simp [Nat.mod_eq_of_lt] at this
      exact h (Fin.ext this.symm)
    case isFalse => rfl
  · simp
end Gauss
namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}
theorem norm_component_polynomial_le
    (hx : IsGauss ι x) (g : Fin n → k[X]) (i : Fin n) :
    ‖(g i).eval₂ ι (x ^ n)‖ ≤ ‖∑ j, (g j).eval₂ ι (x ^ n) * x ^ (j : ℕ)‖ := by
  rw [(hx.pow i.pos).norm_eval_le_iff]
  intro m
  rw [← Gauss.coeff_interleave g]
  refine le_trans (hx.norm_coeff_le _ _) (le_of_eq (congrArg norm ?_))
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X]
  congr 1
  change ((g j).comp (X ^ n)).eval₂ ι x = _
  rw [eval₂_comp, eval₂_pow, eval₂_X]
theorem norm_component_rat_le
    (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → RatFunc k) (i : Fin n) :
    ‖(hx.pow hn).evalRat (g i)‖ ≤
      ‖∑ j, (hx.pow hn).evalRat (g j) * x ^ (j : ℕ)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  choose f hf using hb
  have hmul (j : Fin n) :
      b.1.eval₂ ι (x ^ n) * (hx.pow hn).evalRat (g j) = (f j).eval₂ ι (x ^ n) := by
    rw [← (hx.pow hn).evalRat_polynomial, ← (hx.pow hn).evalRat_polynomial,
      hf, Algebra.smul_def, map_mul]
  have hpos : 0 < ‖b.1.eval₂ ι (x ^ n)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (hx.pow hn).eval_injective).mpr
      (nonZeroDivisors.ne_zero b.property))
  apply le_of_mul_le_mul_left _ hpos
  rw [← norm_mul, ← norm_mul, hmul, Finset.mul_sum]
  simp_rw [← mul_assoc, hmul]
  exact hx.norm_component_polynomial_le f i
theorem norm_component_le (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → Ω)
    (hg : ∀ j, g j ∈ closure (Set.range (hx.pow hn).evalRat)) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖ := by
  have h : g ∈ closure (Set.univ.pi fun _ ↦ Set.range (hx.pow hn).evalRat) := by
    rw [closure_pi_set]
    exact fun j _ ↦ hg j
  refine closure_minimal
    (t := {g : Fin n → Ω | ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) h
  rintro c hc
  choose u hu using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simp_rw [← hu]
  exact hx.norm_component_rat_le hn u i
end IsGauss
theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX
theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X
end OAI.NumberTheory.Transcendence
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.UnitCriterion
section
section
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}
public structure OrderMap (O : ValuationSubring K) (ord : K → κ) : Prop where
  vanishes : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]
private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)
open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dif_neg (Units.ne_zero _), Units.mk0_val]
    exact he a
open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this
lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))
end Dlog
lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
section
section
open KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry
variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)
include hw
private theorem det_integral (M : Matrix ι ι N) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ (∀ i, (∀ j, w (M i j) < 1) → w M.det < 1) := by
  let v := OAI.NumberTheory.Transcendence.Gauss.toValuation w hw
  let O := v.valuationSubring
  let A : Matrix ι ι O := Matrix.of fun i j => ⟨M i j, h i j⟩
  let red := IsLocalRing.residue O
  have zero (x : O) : red x = 0 ↔ w x < 1 :=
    (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff N v)
  have he : (A.det : N) = M.det := (algebraMap O N).map_det A
  rw [← he]
  refine ⟨A.det.property, fun i hi => ?_⟩
  rw [← zero, red.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => (zero (A i j)).mpr (hi j))
private theorem det_rank_one
    (M : Matrix ι ι N) (d c : ι → N) (t : N) (ht : 0 < w t) (hlt : w t < 1)
    (hd : ∀ i, w (d i) ≤ 1) (hc : ∀ j, w (c j) ≤ 1)
    (hM : ∀ i j, w (M i j - c j * (t⁻¹ * d i)) ≤ 1) :
    w M.det ≤ (w t)⁻¹ ∧ ((∀ j, w (c j) < 1) → w M.det < (w t)⁻¹) := by
  have ht0 : t ≠ 0 := fun h => (ne_of_gt ht) (by rw [h, map_zero])
  let A := Matrix.of fun i j => M i j - c j * (t⁻¹ * d i)
  let B := Matrix.of fun i (_ : Unit) => -d i
  let C := Matrix.of fun (_ : Unit) j => c j
  let T := Matrix.of fun (_ _ : Unit) => t
  let : Invertible T := {
    invOf := Matrix.of fun _ _ => t⁻¹
    invOf_mul_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
    mul_invOf_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
  }
  have he : A - B * ⅟ T * C = M := by
    rw [show ⅟ T = Matrix.of (fun _ _ => t⁻¹) from rfl]
    ext i j
    simp [Matrix.mul_apply, A, B, C, mul_comm]
  have h := det_integral w hw (Matrix.fromBlocks A B C T) (by
    rintro (i|i) (j|j)
    · exact hM i j
    · change w (-d i) ≤ _
      rw [w.map_neg]
      exact hd _
    · exact hc _
    · exact hlt.le)
  have ht' : T.det = t := Matrix.det_unique T
  rw [Matrix.det_fromBlocks₂₂, ht', he, map_mul] at h
  rw [← one_div, le_div_iff₀' ht, lt_div_iff₀' ht]
  refine ⟨h.1, fun hstrict => h.2 (.inr ()) ?_⟩
  rintro (j|j)
  · exact hstrict _
  · exact hlt
variable {k : Type} [Field k] [Algebra k N]
private theorem bound_span (f : Ω[N⁄k] →ₗ[N] N) (S : Set Ω[N⁄k])
    (hf : ∀ v ∈ S, w (f v) ≤ 1) {v : Ω[N⁄k]}
    (hv : v ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring S) :
    w (f v) ≤ 1 := by
  induction hv using Submodule.span_induction with
  | mem x h => exact hf x h
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul a _ _ hx =>
    rw [← IsScalarTower.algebraMap_smul N, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) a.property).trans hx
variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]
private theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)
theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1
omit hw [CharZero N] in
private theorem dlog_zpow_aux {x : N} (hx : x ≠ 0) (n : ℤ) :
    dlog k (x ^ n) = n • dlog k x := by
  unfold dlog
  rw [Derivation.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub₀ hx, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]
private theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul,
      add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh
theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩
open Polynomial in
omit [CharZero N] [Algebra.IsAlgebraic K N] in
theorem det_etale
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N)
    (ha : ∀ j, w (a j) = 1)
    (het : ∀ j, ∃ p : K[X], aeval (a j) p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧
      w (aeval (a j) (derivative p)) = 1) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  refine (det_integral w hw _ ?_).1
  intro i j
  rw [Matrix.of_apply, dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, ha, inv_one, one_mul]
  obtain ⟨p, hp, hc, hd⟩ := het j
  let d := (f i).compDer (D k N)
  have h := d.apply_aeval_eq (a j) p
  rw [hp, map_zero, smul_eq_mul] at h
  change w (d (a j)) ≤ 1
  rw [← one_mul (w _), ← hd, ← map_mul, eq_neg_of_add_eq_zero_right h.symm, w.map_neg, hd]
  rw [p.as_sum_support, map_sum, map_sum, map_sum]
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  change (∑ _ ∈ _, _) ∈ O
  apply sum_mem
  intro n _
  rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
    smul_eq_mul]
  exact mul_mem (pow_mem (show a j ∈ O from (ha j).le) _) (hf _ _ (hc n))
end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits
section
section
namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry
open MulAction Polynomial
theorem orbit_etale {N : Type*} [Field N] (w : AbsoluteValue N ℝ)
    (hw : IsNonarchimedean w) (K : Type*) [Field K] [Algebra K N]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G N]
    (hfix : ∀ x, (∀ g : G, g • x = x) → x ∈ Set.range (algebraMap K N))
    (a : N) (ha : ∀ g : G, w (g • a) ≤ 1)
    (hunit : ∀ g : G, a ≠ g • a → w (a - g • a) = 1) :
    ∃ p : K[X], aeval a p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧ w (aeval a (derivative p)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp : p.map _ = prodXSubSMul G N a⟩ :=
    (mem_map_range (p := prodXSubSMul G N a) (algebraMap K N)).mpr (fun n =>
      hfix _ (fun g => prodXSubSMul.coeff G N a g n))
  let x := ofQuotientStabilizer G a
  have eq : prodXSubSMul G N a = ∏ g, (X - C (x g)) := rfl
  refine ⟨p, by rw [aeval_def, ← eval_map, hp, prodXSubSMul.eval], ?_, ?_⟩
  · let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
    have hx (g) : x g ∈ O := QuotientGroup.induction_on g ha
    let q : O[X] := ∏ g, (X - C (⟨x g, hx g⟩ : O))
    have hq : q.map (algebraMap O N) = prodXSubSMul G N a := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eq]
      rfl
    intro n
    rw [← coeff_map, hp, ← hq, coeff_map]
    exact (q.coeff n).property
  · rw [aeval_def, ← eval_map, ← derivative_map, hp, eq]
    let e : G ⧸ stabilizer G a := QuotientGroup.mk (1 : G)
    have he : x e = a := one_smul G a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, map_prod]
    apply Finset.prod_eq_one
    intro g hg
    have hn : g ≠ e := (Finset.mem_erase.mp hg).1
    have hn' : a ≠ x g := he ▸ ((injective_ofQuotientStabilizer G a).ne hn.symm)
    obtain ⟨h, hh : h • a = x g⟩ := ofQuotientStabilizer_mem_orbit G a g
    rw [← hh] at hn' ⊢
    exact hunit h hn'
end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Topology OAI.NumberTheory.Transcendence.Arith

section Stage
variable {K I : Type} [Field K] [NumberField K]
private lemma ram_step : ∀ v : Place K, ram v + step v = (ArithmeticLimit.step) v
  | .inf _ => add_zero _
  | .fin v => ram_add_step v
private lemma price_eq {v : Place K} {r : ℕ} (hm : Real.log (v.abv r) = -(ArithmeticLimit.step) v)
    (x : I → K) :
    price v r x = ram v + penalty v x := by
  apply min_eq_left
  rw [hm, abs_neg, abs_of_nonneg (ArithmeticLimit.step_nonneg v), ← ram_step]
  exact add_le_add le_rfl (penalty_le _ _)
private lemma round_ram {v : Place K} {x : K} (h : Real.log (v.abv x) < (ArithmeticLimit.step) v) :
    Real.log (v.abv x) ≤ ram v := by
  cases v with
  | inf _ => exact h.le
  | fin v =>
    obtain ⟨n, hn : Real.log (v.place.abv x) = n * step v.place⟩ :=
      ArithmeticLimit.ticks_fin v x (step_fin_pos v)
    rw [← ram_step, hn] at h
    rw [hn]
    let m := v.e - 1
    change (n : ℝ) * step v.place < m * step v.place + step v.place at h
    rw [← add_one_mul, mul_lt_mul_iff_left₀ (step_fin_pos v)] at h
    have : n < m + 1 := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    exact_mod_cast Int.le_of_lt_add_one this
end Stage
namespace Witness
variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)



public lemma trivial_rat (q : ℚ) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (algebraMap ℚ W.E q) ≤ 1 := by
  change (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (q : W.E) ≤ 1
  rw [Rat.cast_def, map_div₀, ℓ.trivial_nat _ _ q.den_ne_zero, div_one]
  exact (ℓ.G.nonarch v).apply_intCast_le_one
public def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, ((ArithmeticLimit.τ ℓ v) = 0 ∨ (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = 1) → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d z / z)) ≤ 1}
private lemma ball_integral {d} (hd : d ∈ W.ball ℓ v)
    (z) (hz : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) ≤ 1) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (extend W.E d (KaehlerDifferential.D ℚ W.E ((algebraMap (Witness.L W) (Witness.E W)) z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) y) = 1) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (z + 1)) = 1 := by
    rw [map_add, map_one, (ℓ.G.nonarch v).add_eq_right_of_lt, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1
private def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (tests (fun g j => W.θ g (x j)) a) = 1
private def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (W.r z.1)) = -(ArithmeticLimit.step) z.2
private lemma test_rep (a : W.G × I ⊕ W.G × W.G × I) :
    Ultrafield.mk (fun i => tests (fun g j => W.emb g i (eval (x j) i)) a) =
      W.φ (tests (fun g j => W.θ g (x j)) a) := by
  rcases a with (⟨g, j⟩ | ⟨g, h, j⟩)
  · exact W.rep_θ _ _
  · simp only [tests, map_sub W.φ, ← W.rep_θ, ← map_sub Ultrafield.mk]
    rfl
private lemma dichotomy (hv : 0 < (ArithmeticLimit.τ ℓ v)) : W.Clean ℓ v ∨ W.Marked ℓ v := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  unfold Clean at h
  push Not at h
  obtain ⟨a, hne, hbad⟩ := h
  filter_upwards [ℓ.eventual_fin hv, ℓ.eventual_pos v (W.test_rep a) hne,
    ℓ.eventual_nonunit v (W.test_rep a) hbad]
  rintro ⟨i, u⟩ hu hpos hfail
  cases u with
  | inf _ => exact False.elim (hu rfl)
  | fin u =>
    rcases W.marks i u with hm | hm
    · exact False.elim (hfail (hm.2 a ((map_ne_zero _).mp hpos.ne')))
    · rw [Place.abv_fin, hm, Real.log_inv]
      rfl
private lemma uniformizer (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) = Real.exp (-(ArithmeticLimit.τ ℓ v)) := by
  have he : Real.log ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t)) = -(ArithmeticLimit.τ ℓ v) := by
    refine tendsto_nhds_unique (ℓ.val_lim v W.marker) ((ℓ.step_lim hv).neg.congr' ?_)
    filter_upwards [hm] with z hz
    simp only [hz, neg_div]
  have hpos : 0 < (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) := by
    refine lt_of_le_of_ne (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).nonneg _) (fun hw => ?_)
    rw [← hw, Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he, Real.exp_log hpos]
private lemma powers (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (z : W.L) (hz : z ≠ 0) :
    ∃ n : ℤ, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) ^ n := by
  obtain ⟨n, hn⟩ := ℓ.ticks_rational W.rat v z hv
  refine ⟨-n, ?_⟩
  rw [W.uniformizer ℓ v hv hm]
  apply Real.log_injOn_pos (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).pos ((map_ne_zero _).mpr hz)) (zpow_pos (Real.exp_pos _) _)
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg, neg_mul_neg, hn]
variable {D : Type} (g : W.G)
section Price
variable [∀ i, NumberField (F i)] {y : D → K} {p : ℝ}
private lemma marked_price (hm : W.Marked ℓ v) :
    ∀ᶠ z : W.Site in ℓ.spot v, Real.log ((W.base g z).abv (W.r z.1)) =
      -(ArithmeticLimit.step) (W.base g z) := by
  filter_upwards [hm] with z hz
  rw [abv_base, map_natCast, hz, base, ArithmeticLimit.step_comap]
private lemma pays_nonunit (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {j : D} (hj : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y j)) ≠ 1) :
    p = (ArithmeticLimit.τ ℓ v) := by
  refine tendsto_nhds_unique hp ((ℓ.step_lim hv).congr' ?_)
  filter_upwards [W.marked_price ℓ v g hm, ℓ.eventual_nonunit v (W.rep_θ g (y j)) hj]
    with z hz hbad
  have : ¬ ∀ i, (W.base g z).abv (eval (y i) z.1) = 1 := by
    intro he
    exact hbad ((W.abv_base g z _).symm.trans (he j))
  rw [price_eq hz, penalty_of_nonunit this, ram_step, base, ArithmeticLimit.step_comap]
private lemma pays_round (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {a : W.E}
    (ha : ∀ h : W.G, (∀ z, h • W.θ g z = W.θ g z) → h • a = a)
    (hlt : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a < Real.exp (ArithmeticLimit.τ ℓ v)) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a ≤ Real.exp p := by
  rcases le_or_gt ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a) 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := W.rel_inv g a ha
  have hl := ℓ.val_lim v hb
  rw [← Real.log_lt_iff_lt_exp h] at hlt
  rw [← Real.log_le_iff_le_exp h]
  apply le_of_tendsto_of_tendsto hl hp
  filter_upwards [hl.eventually_lt (ℓ.step_lim hv) hlt, W.marked_price ℓ v g hm] with z hz hm'
  have hb' : Real.log ((W.base g z).abv (b z.1)) < (ArithmeticLimit.step) (W.base g z) := by
    rw [abv_base, base, ArithmeticLimit.step_comap]
    exact (div_lt_div_iff_of_pos_right (ℓ.scl_pos z)).mp hz
  rw [← abv_base, price_eq hm']
  exact div_le_div_of_nonneg_right
    ((round_ram hb').trans (le_add_of_nonneg_right (penalty_nonneg _ _)))
    (ℓ.scl_pos z).le
end Price
variable [Fintype D] [DecidableEq D]
private lemma clean_bound (hc : W.Clean ℓ v) (hx : ∀ i, x i ≠ 0) (j : D → I)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ 1 := by
  have unit h i : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ h (x i)) = 1 :=
    hc (.inl (h, i)) ((map_ne_zero _).mpr (hx i))
  apply DlogIsometry.det_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L _
    (fun i => W.ball_integral ℓ v (hd i)) _ (fun k => unit g (j k))
  intro k
  apply DlogIsometry.orbit_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L W.G (fun z => (W.fixed z).mp)
  · intro h
    rw [W.smul_θ, unit]
  · intro h
    rw [W.smul_θ]
    exact fun hne => hc (.inr (g, h * g, j k)) (sub_ne_zero.mpr hne)
variable [∀ i, NumberField (F i)]
private lemma marked_bound (h : DlogIsometry) (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    {y : D → K} {p} (hp : W.Pays ℓ v g y p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (y k))) ≤ Real.exp p := by
  have ht := W.uniformizer ℓ v hv hm
  have bounds := DlogIsometry.det_discrete (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h
    (W.trivial_rat ℓ v) W.t (by rw [ht]; exact Real.exp_pos _)
    (by rw [ht, Real.exp_lt_one_iff, neg_lt_zero]; exact hv)
    (W.powers ℓ v hv hm)
    (fun k => extend W.E (d k))
    (fun k => W.ball_integral ℓ v (hd k))
    (fun k => W.θ g (y k))
  rw [ht, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ k, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y k)) = 1
  · refine W.pays_round ℓ v g hv hm hp ?_ (bounds.2 hu)
    intro h he
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun k => he (y k))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    rw [W.pays_nonunit ℓ v g hv hm hp hk]
    exact bounds.1
public lemma spot_bound (h : DlogIsometry) (hx : ∀ i, x i ≠ 0) (j : D → I)
    {p} (hp : W.Pays ℓ v g (fun k => x (j k)) p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ Real.exp p := by
  have hnonneg : 1 ≤ Real.exp p :=
    Real.one_le_exp (ge_of_tendsto' hp fun z => div_nonneg (price_nonneg ..) (ℓ.scl_pos z).le)
  rcases (ℓ.τ_nonneg v).eq_or_lt with hv | hv
  · refine le_trans ?_ hnonneg
    apply DlogIsometry.det_log (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h (W.trivial_rat ℓ v)
    intro k z
    rw [extend_dlog]
    exact hd k z (Or.inl hv.symm)
  · rcases W.dichotomy ℓ v hv with hc | hm
    · exact (W.clean_bound ℓ v g hc hx j d hd).trans hnonneg
    · exact W.marked_bound ℓ v g h hv hm hp d hd
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter MeasureTheory Module OAI.NumberTheory.Transcendence.Arith
section Dimension
variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField
private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]
end Dimension
private lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)
public theorem boundedDegreeJacobianBound (hiso : DlogIsometry) (hlim : ArithmeticLimitTheorem)
    (htensor : TensorBound) : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval heval hdeg H hH hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply no_bad
  intro sel bad
  obtain ⟨W⟩ := exists_witness heval hdeg hH hsmall (fun p : A × I => f p.1 p.2)
  have := countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := finite_der W.L W.E
  obtain ⟨ℓ, hj⟩ := hlim u H W.N W.φ hH W.small
  obtain ⟨steps, jac⟩ := hj (algebraMap W.L W.E) W.rat
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  refine neg.not_ge (htensor W.L ℓ.V ℚ G ℓ.τ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g hiso (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.MeasureTheory.WeakLimit
section
noncomputable section
namespace OAI.MeasureTheory.WeakLimit
open _root_.MeasureTheory Filter Topology
section
variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)
include cone_pos cone_some
variable [CompactSpace Y]
private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported
private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]
end
variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]
section
public structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z
public def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))
public def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))
end
variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)
private def cone : PointedCone ℝ C(Y, ℝ) where
  carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
  add_mem' := by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩
private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩
private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩
variable [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
public theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h
end OAI.MeasureTheory.WeakLimit
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Places
section
section
noncomputable section
open Filter Set MeasureTheory Topology
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)
public structure Weights (X : Type) where
  val : X → ℝ
  fin : Function.HasFiniteSupport val
  nn : ∀ x, 0 ≤ val x
  total : ∑ᶠ x, val x = 1
public abbrev Spot := {v : Ultrafilter (Σ i, α i) // v.map Sigma.fst = u}
variable {u α}
lemma Spot.tendsto_fst (v : Spot u α) : Tendsto (Sigma.fst (β := α)) v.val u :=
  le_of_eq (congrArg (fun w : Ultrafilter ι ↦ (w : Filter ι)) v.prop)
private lemma map_cont {X Y : Type} (f : X → Y) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v ↦ ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)
local instance : CompactSpace (Spot u α) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (map_cont _) continuous_const).isCompact
open OAI.MeasureTheory
private lemma Weights.mul_fin {X : Type} (w : Weights X) (f : X → ℝ) :
    Function.HasFiniteSupport (fun x ↦ w.val x * f x) :=
  w.fin.subset (Function.support_mul_subset_left ..)
private def Weights.stage {X : Type} [TopologicalSpace X] (w : Weights X) : WeakLimit.Stage X where
  mean :=
   { toFun := fun f ↦ ∑ᶠ x, w.val x * f x
     map_add' := fun f g ↦ by
       rw [← finsum_add_distrib (w.mul_fin f) (w.mul_fin g)]
       exact finsum_congr fun x ↦ mul_add ..
     map_smul' := fun r f ↦ by
       change (∑ᶠ x, w.val x * (r * f x)) = r * _
       rw [mul_finsum]
       exact finsum_congr fun x ↦ mul_left_comm .. }
  const c := by
    change ∑ᶠ x, w.val x * c = _
    rw [← finsum_mul, w.total, one_mul]
  good := Set.univ
  upper f := by
    let y := ∑ᶠ x, w.val x * f x
    change ∃ x ∈ Set.univ, y ≤ f x
    by_contra! h
    have : 0 < ∑ᶠ x, w.val x * (y - f x) := by
      have : ∃ x, 0 < w.val x := by
        by_contra! h'
        have := w.total
        simp_rw [show ∀ x, w.val x = 0 from fun x ↦ (h' x).antisymm (w.nn x)] at this
        simp at this
      exact finsum_pos (fun x ↦ mul_nonneg (w.nn x) (sub_nonneg.mpr (h x trivial).le))
        (this.imp fun x hx ↦ mul_pos hx (sub_pos.mpr (h x trivial))) (w.mul_fin _)
    simp only [mul_sub] at this
    rw [finsum_sub_distrib (w.mul_fin _) (w.mul_fin _), ← finsum_mul, w.total, one_mul] at this
    exact lt_irrefl y (sub_pos.mp this)
private lemma exists_continuous_limit (f : (Σ i, α i) → ℝ) (C : ℝ)
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) :
    ∃ g : C(Spot u α, ℝ), ∀ v : Spot u α, Tendsto f v.val (𝓝 (g v)) := by
  let X := Icc (-|C|) |C|
  let f' : _ → X := fun a ↦ ⟨max (-|C|) (min |C| (f a)), le_max_left ..,
    max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  let g : C(Spot u α, ℝ) := ⟨fun v ↦ (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp continuous_subtype_val)⟩
  refine ⟨g, fun v ↦ ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_⟩
  filter_upwards [v.tendsto_fst.eventually h] with a ha
  have ⟨h1, h2⟩ := abs_le.mp ((ha a.snd).trans (le_abs_self C))
  change max _ (min _ (f a)) = f a
  rw [min_eq_right h2, max_eq_right h1]
theorem exists_spot_measure [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (w : ∀ i, Weights (α i)) :
    ∃ μ : Measure (Spot u α), IsProbabilityMeasure μ ∧
      ∀ (f : (Σ i, α i) → ℝ) (C : ℝ), (∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) →
      ∃ g : Spot u α → ℝ, Continuous g ∧ Integrable g μ ∧
        (∀ v : Spot u α, Tendsto f v.val (𝓝 (g v))) ∧
        Tendsto (fun i ↦ ∑ᶠ x, (w i).val x * f ⟨i, x⟩) u (𝓝 (∫ v, g v ∂μ)) := by
  let : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  let : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  let L : (∀ i, α i) → Spot u α := fun x ↦ ⟨u.map fun i ↦ ⟨i, x i⟩,
    (Ultrafilter.map_map ..).trans (Ultrafilter.map_id _)⟩
  obtain ⟨μ, hμ, ht, -⟩ := WeakLimit.exists_measure (fun i ↦ (w i).stage) u L isClosed_univ (by simp)
  refine ⟨μ, hμ, fun f C h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_continuous_limit f C h
  refine ⟨g, g.continuous, ?_, hg, ?_⟩
  · refine (integrable_const C).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_tendsto (hg v).norm ((v.tendsto_fst.eventually h).mono fun a ha ↦ ha a.snd)
  exact ht g (fun i ↦ ⟨fun x ↦ f ⟨i, x⟩, continuous_of_discreteTopology⟩)
    (fun x ↦ (hg (L x)).comp tendsto_map)
private def Weights.mix {X : Type} (p q : Weights X) : Weights X where
  val x := (p.val x + q.val x) / 2
  fin := (p.fin.union q.fin).subset (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, Set.mem_union, ne_eq, not_not, not_or] at *
    simp [hx])
  nn x := div_nonneg (add_nonneg (p.nn x) (q.nn x)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← finsum_mul, finsum_add_distrib p.fin q.fin, p.total, q.total]
    norm_num
private lemma Weights.exists_mix {X : Type} (p : ℕ → Weights X) (n : ℕ) :
    ∃ q : Weights X, ∀ m < n, ∀ x, (p m).val x ≤ 2 ^ (m+1) * q.val x := by
  induction n generalizing p with
  | zero => exact ⟨p 0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun i ↦ p (i+1))
    refine ⟨(p 0).mix q, fun m hm x ↦ ?_⟩
    cases m with
    | zero => simp only [mix, zero_add, pow_one]; linarith [q.nn x]
    | succ m =>
      refine (hq m (by omega) x).trans ?_
      rw [pow_succ _ (m+1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mix]
      linarith [(p 0).nn x]
private lemma Weights.exists_normalize {X : Type} [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : Function.HasFiniteSupport f) :
    ∃ p : Weights X, ∀ x, f x = (∑ᶠ y, f y) * p.val x := by
  classical
  by_cases h : ∃ x, 0 < f x
  · let t := ∑ᶠ y, f y
    have ht : 0 < t := finsum_pos hf h hf'
    refine ⟨⟨fun x ↦ f x * t⁻¹, hf'.subset (Function.support_mul_subset_left ..),
      fun x ↦ mul_nonneg (hf x) (by positivity), ?_⟩, ?_⟩
    · rw [← finsum_mul, mul_inv_cancel₀ ht.ne']
    intro x
    change f x = t * (f x * t⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
  · have he : ∀ x, f x = 0 := fun x ↦ le_antisymm (le_of_not_gt (fun hx ↦ h ⟨x, hx⟩)) (hf x)
    let x := Classical.arbitrary X
    exact ⟨⟨fun y ↦ if y = x then 1 else 0,
      (Set.finite_singleton x).subset (by simp [Set.subset_def]), fun y ↦ by split <;> norm_num,
      by rw [finsum_eq_single _ x (fun y hy ↦ if_neg hy), if_pos rfl]⟩, by simp [he]⟩
private lemma exists_density [∀ i, Nonempty (α i)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (w : ∀ i, Weights (α i)) (ρ : (Σ i, α i) → ℝ), (∀ z, 0 ≤ ρ z) ∧
      (∀ᶠ i in u, ∀ x, (w i).val x = b ⟨i, x⟩ * ρ ⟨i, x⟩ / h i) ∧
      ∀ j, Controlled u ρ (c j) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let f i j (x : α i) := b ⟨i, x⟩ * |c j ⟨i, x⟩|
  have fn i j x : 0 ≤ f i j x := mul_nonneg (pos _).le (abs_nonneg _)
  have ff i j : Function.HasFiniteSupport (f i j) :=
    (fin j i).subset fun x hx hz ↦ hx (by simp [f, hz])
  choose q hq using fun i j ↦ Weights.exists_normalize (f i j) (fn i j) (ff i j)
  choose w hw using fun i ↦ Weights.exists_mix (fun m ↦ q i (e m)) ⌊h i⌋₊
  let ρ (z : Σ i, α i) := |h z.fst| * (w z.fst).val z.snd / b z
  refine ⟨w, ρ, fun z ↦ div_nonneg (mul_nonneg (abs_nonneg _) ((w _).nn _)) (pos _).le, ?_, ?_⟩
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with i hi x
    simp only [ρ, mul_div_cancel₀ _ (pos ⟨i, x⟩).ne', abs_of_pos hi]
    field_simp
  intro j
  obtain ⟨m, rfl⟩ := he j
  obtain ⟨C, hC⟩ := bd (e m)
  refine ⟨2^(m+1) * |C|, by positivity, ?_⟩
  filter_upwards [hC, (tendsto_nat_floor_atTop.comp hlim).eventually
    (eventually_gt_atTop m)] with i hCi hi x
  apply (mul_le_mul_iff_right₀ (pos ⟨i, x⟩)).mp
  calc
    _ = _ := hq i (e m) x
    _ ≤ (|C| * |h i|) * (2^(m+1) * (w i).val x) := by
      exact mul_le_mul (hCi.trans (by rw [← abs_mul]; exact le_abs_self _))
        (hw i m hi x) ((q _ _).nn _) (by positivity)
    _ = _ := by
      simp only [ρ]
      field_simp [(pos ⟨i, x⟩).ne']
theorem exists_scaled_measure [∀ i, Nonempty (α i)]
    [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (ρ s : (Σ i, α i) → ℝ) (μ : Measure (Spot u α)), IsProbabilityMeasure μ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ s z) ∧ (∀ z, 0 < s z) ∧
      (∀ j, Controlled u ρ (c j)) ∧
      ∀ d, Controlled u ρ d →
        ∃ g : Spot u α → ℝ, Integrable g μ ∧
          (∀ v : Spot u α, Tendsto (fun z ↦ d z / s z) v.val (𝓝 (g v))) ∧
          Tendsto (fun i ↦ (∑ᶠ x, b ⟨i, x⟩ * d ⟨i, x⟩) / h i) u
            (𝓝 (∫ v, g v ∂μ)) := by
  obtain ⟨w, ρ, nρ, hw, ctrl⟩ := exists_density h hlim b pos c fin bd
  let s z := if 0 < ρ z then ρ z else 1
  have ge z : ρ z ≤ s z := by unfold s; split <;> linarith
  have gt z : 0 < s z := by unfold s; split <;> linarith
  obtain ⟨μ, hμ, ht⟩ := exists_spot_measure (u := u) w
  refine ⟨ρ, s, μ, hμ, nρ, ge, gt, ctrl, ?_⟩
  rintro d ⟨C, nC, hC⟩
  obtain ⟨g, -, hint, hlim, hglobal⟩ := ht (fun z ↦ d z / s z) C (by
    filter_upwards [hC] with i hi x
    rw [abs_div, abs_of_pos (gt _), div_le_iff₀ (gt _)]
    exact (hi x).trans (mul_le_mul_of_nonneg_left (ge _) nC))
  refine ⟨g, hint, hlim, hglobal.congr' ?_⟩
  filter_upwards [hC, hw] with i hi hm
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun x ↦ ?_
  rw [hm]
  rcases (nρ ⟨i, x⟩).eq_or_lt with hz|hp
  · have hd := hi x
    rw [← hz, mul_zero, abs_nonpos_iff] at hd
    simp [hd]
  · rw [show s ⟨i, x⟩ = ρ ⟨i, x⟩ from if_pos hp, div_eq_mul_inv]
    field_simp
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
section NumberField
variable {K : Type} [Field K] [NumberField K]
public lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))
end NumberField
variable {ι F : Type} [Field F] {u : Ultrafilter ι} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)]


private lemma makeAbs (φ : F →+* Ultrafield u N)
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) (v : (Spot u (fun i ↦ Place (N i)))) (l : F → ℝ)
    (h : ∀ {x X}, Ultrafield.mk X = φ x →
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x)))
    (hn : ∀ n : ℕ, l n = 0) :
    ∃ a : AbsoluteValue F ℝ, IsNonarchimedean a ∧
      (∀ x, Real.log (a x) = l x) ∧ ∀ n : ℕ, n ≠ 0 → a (n : F) = 1 := by
  classical
  let f x := if x = 0 then 0 else Real.exp (l x)
  have ht {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ z.2.abv (X z.1) ^ (s z)⁻¹) v.val (𝓝 (f x)) := by
    unfold f
    split
    next hx =>
      subst x
      rw [map_zero, Ultrafield.mk_eq_zero] at hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [v.tendsto_fst.eventually hX] with z hz
      rw [hz, map_zero, Real.zero_rpow (inv_ne_zero (hs z).ne')]
    next hx =>
      refine (h hX).rexp.congr' ?_
      have : Ultrafield.mk (u := u) X ≠ 0 := hX ▸ (map_ne_zero φ).mpr hx
      filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_ne_zero.mp this)] with z hz
      rw [Real.rpow_def_of_pos (z.2.abv.pos hz), div_eq_mul_inv]
  let := φ.charZero
  have nneg x : 0 ≤ f x := by unfold f; split <;> positivity
  have trivial (n : ℕ) (hne : n ≠ 0) : f (n : F) = 1 := by simp [f, hn, hne]
  have hrep x := ht (Ultrafield.mk_rep (φ x))
  have nonarch : IsNonarchimedean f := by
    intro x y
    have h2 := ht (show Ultrafield.mk ((2 : ℕ) : ∀ i, N i) = φ ((2 : ℕ) : F) by
      rw [map_natCast, map_natCast])
    rw [trivial 2 (by decide)] at h2
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul ((hrep x).max (hrep y))
    rw [max_self, one_mul] at hr
    refine le_of_tendsto_of_tendsto' (ht (X := (φ x).rep + (φ y).rep) (by simp))
      hr (fun z ↦ ?_)
    exact (rpow_add _ _ _ (inv_nonneg.mpr (hs z).le)).trans (by rw [Real.one_rpow]; rfl)
  refine ⟨⟨⟨f, ?_⟩, nneg, fun x ↦ by simp [f], fun _ _ ↦ nonarch.add_le nneg⟩,
    nonarch, ?_, trivial⟩
  · intro x y
    refine tendsto_nhds_unique (ht (X := (φ x).rep * (φ y).rep) (by simp))
      (((hrep x).mul (hrep y)).congr fun z ↦ ?_)
    rw [Pi.mul_apply, map_mul, Real.mul_rpow (z.2.abv.nonneg _) (z.2.abv.nonneg _)]
  · intro x
    change Real.log (f x) = _
    by_cases hx : x = 0
    · simpa [hx, f] using (hn 0).symm
    simp [f, hx]
private lemma makeTau [MeasurableSpace (Spot u (fun i ↦ Place (N i)))] [BorelSpace (Spot u (fun i ↦ Place (N i)))]
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) :
    ∃ τ : (Spot u (fun i ↦ Place (N i))) → ℝ, (∀ v, 0 ≤ τ v) ∧ Measurable τ ∧
      ∀ v : (Spot u (fun i ↦ Place (N i))),
        Tendsto (fun z ↦ step z.2 / s z) v.val (𝓝 (τ v)) ∨
        τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / s z) v.val atTop := by
  let f z := ENNReal.ofReal (step z.2 / s z)
  let g (v : (Spot u (fun i ↦ Place (N i)))) := Ultrafilter.extend f v.val
  refine ⟨fun v ↦ (g v).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend f).comp
      continuous_subtype_val).measurable, fun v ↦ ?_⟩
  have h : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : g v = ⊤
  · simp only [ht] at h ⊢
    refine Or.inr ⟨rfl, tendsto_atTop.2 fun r ↦ ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr ↦ (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z ↦
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (hs z).le))
public theorem construct [Countable F] (h : ι → ℝ) (φ : F →+* Ultrafield u N)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    Nonempty (ArithmeticLimit u h N φ) := by
  let := borel (Spot u (fun i ↦ Place (N i)))
  have : BorelSpace (Spot u (fun i ↦ Place (N i))) := ⟨rfl⟩
  have : ∀ i, Nonempty (Place (N i)) := fun i ↦ ⟨.inf (Classical.arbitrary _)⟩
  let c : F ⊕ ℕ → ((Σ i, Place (N i))) → ℝ := Sum.elim
    (fun x z ↦ Real.log (z.2.abv ((φ x).rep z.1)))
    (fun n z ↦ h z.1 * Real.log (z.2.abv (n : N z.1)))
  have fin : ∀ j i, Function.HasFiniteSupport (fun w ↦ c j ⟨i, w⟩) := by
    rintro (x|n) i
    · exact Place.hasFiniteSupport_log ((φ x).rep i)
    · exact (Place.hasFiniteSupport_log (n : N i)).subset (Function.support_mul_subset_right ..)
  obtain ⟨ρ, s, μ, -, nρ, -, hs, ctrl, integral⟩ :=
    exists_scaled_measure h hl (fun z : ((Σ i, Place (N i))) ↦ z.2.weight) (fun _ ↦ Place.weight_pos _) c fin (by
      rintro (x|n)
      · obtain ⟨C, hC⟩ := bd x
        refine ⟨2*C, ?_⟩
        filter_upwards [hC] with i hi
        simp only [c, Sum.elim_inl, mul_assoc]
        rw [abs_log_sum ((φ x).rep i)]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · refine ⟨2 * height (n : ℚ), ?_⟩
        filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
        simp only [c, Sum.elim_inr, abs_mul, abs_of_nonneg hi,
          mul_left_comm _ (h i), ← mul_finsum]
        rw [abs_log_sum (n : N i), ← height_map (algebraMap ℚ (N i)) (n : ℚ),
          map_natCast, mul_comm])
  choose l hint hlog hglob using fun x ↦ integral _ (ctrl (.inl x))
  have hlog' (v : (Spot u (fun i ↦ Place (N i)))) {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x v)) := by
    refine (hlog x v).congr' ?_
    filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
    rw [hz]
    rfl
  have hn (v : (Spot u (fun i ↦ Place (N i)))) (n : ℕ) : l n v = 0 := by
    obtain ⟨_, -, ht, -⟩ := integral _ (ctrl (.inr n))
    refine tendsto_nhds_unique (hlog' v (X := (n : ∀ i, N i)) (by simp))
      (((ht v).div_atTop (hl.comp v.tendsto_fst)).congr' ?_)
    filter_upwards [(hl.comp v.tendsto_fst).eventually (eventually_gt_atTop 0)] with z hz
    simp only [Function.comp_apply, c, Sum.elim_inr, Pi.natCast_apply] at hz ⊢
    rw [div_right_comm, mul_div_cancel_left₀ _ hz.ne']
  choose a hna ha hat using fun v ↦ makeAbs φ s hs v (fun x ↦ l x v) (hlog' v) (hn v)
  obtain ⟨τ, hτ, hm, ht⟩ := makeTau (u := u) s hs
  have hint' x : Integrable (fun v ↦ Real.log (a v x)) μ := by simpa only [ha] using hint x
  have prod x : ∫ v, Real.log (a v x) ∂μ = 0 := by
    simp only [ha]
    exact tendsto_nhds_unique (hglob x) (by
      refine tendsto_const_nhds.congr fun i ↦ ?_
      simp only [c, Sum.elim_inl]
      rw [Place.product_formula ((φ x).rep i), zero_div])
  refine ⟨⟨(Spot u (fun i ↦ Place (N i))), ⟨μ, a, hna, hint', prod, .inl inferInstance⟩, Subtype.val,
    fun v ↦ v.tendsto_fst, s, hs, τ, hτ, hm, ht, ρ, nρ, ?_, ?_, hat, fun hc ↦ integral _ hc⟩⟩
  · intro x X hX
    obtain ⟨C, nC, hC⟩ := ctrl (.inl x)
    refine ⟨C, nC, ?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX, hC] with i hi hi' w
    simpa only [hi, c, Sum.elim_inl] using hi' w
  · intro v x X hX
    change Tendsto _ _ (𝓝 (Real.log (a v x)))
    rw [ha]
    exact hlog' v hX
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry
namespace ArithmeticLimit
open Boundary
variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N}

private lemma weighted_rat [NumberField K] (f : Place ℚ → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap (algebraMap ℚ K))) = ∑ᶠ w, f w := by
  by_cases hf : Function.HasFiniteSupport f
  · simpa only [Place.rat_weight, one_mul] using Place.weighted_comap (algebraMap ℚ K) hf
  rw [finsum_of_infinite_support hf]
  refine finsum_of_infinite_support fun hg ↦ hf
    ((hg.image (Place.comap (algebraMap ℚ K))).subset ?_)
  intro v hv
  obtain ⟨w, rfl⟩ := Place.comap_surjective (algebraMap ℚ K) v
  exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩
private def under (z : ((Σ i, Place (N i)))) : Place ℚ := z.2.comap (algebraMap ℚ _)
variable (L : ArithmeticLimit u h N φ)
private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ι → Place ℚ → A → ℝ) (g : L.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ w, c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u L.ρ (fun z ↦ c z.1 (under z) a))
    (hlim : ∀ v a, Tendsto (fun z ↦ c z.1 (under z) a / L.scl z)
      (L.spot v) (𝓝 (g v a))) :
    ∫ v, (⨆ a, g v a) ∂L.G.μ ≤ 0 := by
  have ht v : Tendsto (fun z ↦ (⨆ a, c z.1 (under z) a) / L.scl z)
      (L.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz ↦
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (L.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a ↦ (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he ↦ le_of_tendsto
    (L.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_rat (fun w ↦ ⨆ a, c i w a)]
  choose sel hs using fun w ↦ exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w ↦ (hs w).symm)).trans_le (hi' sel)
section Charge
variable {I : Type} [Fintype I]
private lemma under_abv (z : ((Σ i, Place (N i)))) (x : ℚ) :
    (under z).abv x = z.2.abv (x : N z.1) :=
  Place.abv_comap ..
private lemma charge_under (z : ((Σ i, Place (N i)))) (y : I → ℚ) :
    charge (under z) y =
      if ∀ j, z.2.abv (y j : N z.1) = 1 then 0 else step z.2 := by
  have eq (w : Place ℚ) : charge w y = if ∀ j, w.abv (y j) = 1 then 0 else step w := by
    cases w with
    | inf _ => exact (ite_self 0).symm
    | fin _ => simp [charge, step]; congr
  simp only [eq, under_abv]
  rw [under, step_comap]
variable {y : I → F} {Y : I → ι → ℚ}
    (hY : ∀ j, Ultrafield.mk (fun i ↦ (Y j i : N i)) = φ (y j))
    (hy : ∀ j, y j ≠ 0)
include hY hy
private lemma charge_ctrl :
    Controlled u L.ρ (fun z ↦ charge (under z) (fun j ↦ Y j z.1)) := by
  apply Controlled.cases (fun j ↦ L.ctrl (hY j))
  have : ∀ᶠ i in u, ∀ j, (Y j i : N i) ≠ 0 := eventually_all.mpr fun j ↦
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [this] with i hi w
  rw [charge_under]
  split
  · exact Or.inl rfl
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [abs_of_nonneg (step_nonneg _)]
    exact Or.inr ⟨j, (ticks_ratCast _ _).le_abs_log (w.abv.pos (hi j)) hj⟩
private lemma charge_lim (v : L.V) :
    Tendsto (fun z ↦ charge (under z) (fun j ↦ Y j z.1) / L.scl z) (L.spot v)
      (𝓝 (if ∀ j, L.G.abs v (y j) = 1 then 0 else L.τ v)) := by
  simp only [charge_under]
  have htick j : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v,
      Ticks (step z.2) (z.2.abv (Y j z.1 : N z.1)) :=
    Eventually.of_forall fun _ ↦ ticks_ratCast _ _
  rcases L.τ_lim v with ht|⟨hz, ht⟩
  · rcases (L.τ_nonneg v).eq_or_lt with hz|hp
    · rw [← hz] at ht ⊢
      rw [ite_self]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun z ↦ ?_) (fun z ↦ ?_)
      · refine div_nonneg ?_ (L.scl_pos _).le
        split
        · exact le_rfl
        · exact step_nonneg _
      · refine div_le_div_of_nonneg_right ?_ (L.scl_pos _).le
        split
        · exact step_nonneg _
        · exact le_rfl
    · have he := eventually_all.mpr fun j ↦ L.eventual_unit_iff v (hY j) ht hp (htick j)
      by_cases hall : ∀ j, L.G.abs v (y j) = 1
      · rw [if_pos hall]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with z hz
        rw [if_pos (fun j ↦ (hz j).mpr (hall j)), zero_div]
      · rw [if_neg hall]
        refine ht.congr' ?_
        filter_upwards [he] with z hz
        rw [if_neg (fun h ↦ hall (fun j ↦ (hz j).mp (h j)))]
  · rw [hz, ite_self]
    have he := eventually_all.mpr fun j ↦ L.eventual_unit_of_lt v (hY j) (hy j)
      (lt_add_one _) (ht.eventually (eventually_ge_atTop _)) (htick j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with z hz
    rw [if_pos hz, zero_div]
end Charge
private lemma exists_germ_hom (σ : K →+* F) (ev : K → ι → ℚ)
    (he : ∀ x, Ultrafield.mk (fun i ↦ (ev x i : N i)) = φ (σ x)) :
    ∃ ψ : K →+* Germ (u : Filter ι) ℚ, ∀ x, ψ x = (ev x : Germ (u : Filter ι) ℚ) := by
  let f := Ultrafield.map (u := u) (fun i ↦ algebraMap ℚ (N i))
  let g (x : K) := Ultrafield.mk (u := u) (ev x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (he x)
  let r : K →+* Ultrafield u (fun _ ↦ ℚ) :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ ↦ f.injective (by simp [hg])
      map_mul' := fun _ _ ↦ f.injective (by simp [hg]) }
  exact ⟨(Ultrafield.germEquiv u ℚ).toRingHom.comp r, fun x ↦ Ultrafield.germEquiv_mk ..⟩
private lemma steps (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).Steps L.τ := by
  refine ⟨L.τ_meas.aemeasurable, Eventually.of_forall L.τ_nonneg,
    Eventually.of_forall fun v x ↦ ?_⟩
  change Real.log (L.G.abs v (σ x)) ≤ 0 ∨ L.τ v ≤ Real.log (L.G.abs v (σ x))
  rcases le_or_gt (Real.log (L.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((L.G.abs v).nonneg _)).mp hp
    exact (L.ticks_rational hσ v x).le_abs_log (one_pos.trans h) h.ne'
private lemma logJac [CharZero K] (r : RationalLogJacobianBound)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i)
    (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).LogJac ℚ L.τ := by
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k ↦ dlog ℚ (y a k))
  let s := σ.comp E.val.toRingHom
  have hs : RationalImage u φ s := fun e ↦ hσ (e : K)
  choose ev he using hs
  obtain ⟨ψ, hψ⟩ := exists_germ_hom s ev he
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height (ev e i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (s e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (he e)] with i hi hi'
    rw [← height_map (algebraMap ℚ (N i))]
    rwa [← hi'] at hi
  let c i (w : Place ℚ) a := Real.log (w.abv (ev (j a) i)) -
    charge w (fun k ↦ ev (y a k) i)
  let g v a := Real.log (L.G.abs v (s (j a))) -
    if (∀ k, L.G.abs v (s (y a k)) = 1) then 0 else L.τ v
  have hy' a k : s (y a k) ≠ 0 := (map_ne_zero s).mpr (hy a k)
  refine L.max_transfer hl c g
    (r ι u h hl E ψ ev hψ bd' I x hx hx' b A y j (fun _ ↦ rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (L.ctrl (he (j a))).sub (L.charge_ctrl (fun k ↦ he (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (L.val_lim v (he (j a))).sub (L.charge_lim (fun k ↦ he (y a k)) (hy' a) v)
end ArithmeticLimit
public theorem arithLimitTheorem (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨L⟩ := ArithmeticLimit.construct h φ hl bd
  exact ⟨L, fun σ hσ ↦ ⟨L.steps σ hσ, L.logJac r hl bd σ hσ⟩⟩
end OAI.NumberTheory.Vojta.Geometry
end
end

open OAI.NumberTheory.Vojta.Geometry

namespace OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
def H1 : Prop := DlogIsometry ∧ TensorBound
def H2 : Prop := OAI.NumberTheory.ABC.FiniteObstruction → Boundary.RationalLogJacobianBound

theorem main : H1 → H2 → OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun ht hr ho => ArithmeticJacobian.boundedDegreeJacobianBound ht.1
    (arithLimitTheorem (hr ho)) ht.2
end OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
