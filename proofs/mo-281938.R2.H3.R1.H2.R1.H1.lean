import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Shared.Grid.Carry
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Carry
open Fintype
variable {X ι : Type*} {n : ℕ}
public def low (q : ℕ) (a : ZMod n) : ℤ := (a.val : ℤ) % q
theorem low_nonneg {q : ℕ} (hq : 0 < q) (a : ZMod n) : 0 ≤ low q a :=
  Int.emod_nonneg _ (by omega)
theorem low_lt {q : ℕ} (hq : 0 < q) (a : ZMod n) : low q a < q :=
  Int.emod_lt_of_pos _ (by omega)
variable [NeZero n]
theorem low_self (a : ZMod n) : low n a = a.val :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.val_lt)
private def score (q : ℕ) (a : ZMod n) : ℤ :=
  2 * a.val + low q a
private theorem gap {m d : ℤ} (hd : -m < d) (hv : m ∣ d) : d = 0 ∨ m ≤ d := by
  rcases lt_trichotomy d 0 with h | h | h
  · have := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hv)
    omega
  · exact .inl h
  · exact .inr (Int.le_of_dvd h hv)
private theorem score_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) {d : ℤ} (hd : 0 ≤ d) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * d + score q a - score q b := by
  unfold score
  have dv : (n : ℤ) ∣ (a.val : ℤ) + d - b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have hb := b.val_lt
  have hb' := low_lt hq b
  have ha := low_nonneg hq a
  rcases gap (by omega) dv with h|h
  · have dv' : (q : ℤ) ∣ low q a + d - low q b := by
      rw [show low q a + d - low q b =
        (b.val - low q b) - (a.val - low q a) by omega]
      exact dvd_sub Int.dvd_self_sub_emod Int.dvd_self_sub_emod
    rcases gap (by omega) dv' with g|g <;> split_ifs <;> omega
  · split_ifs <;> omega
private def bias (q : ℕ) (a : ZMod n) (d : ℤ) :=
  if 0 ≤ d then score q a else -(score q a)
private theorem bias_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) (d : ℤ) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * |d| + bias q a d - bias q b d := by
  by_cases hd : 0 ≤ d
  · simpa [bias, hd, abs_of_nonneg hd] using score_bound hq hqn a b hd he
  · rw [abs_of_neg (not_le.mp hd), bias, bias, if_neg hd, if_neg hd]
    have := score_bound hq hqn b a (d := -d) (by omega) (by rw [← he]; simp)
    split_ifs at * <;> omega
variable [Fintype X]
theorem one (π : Equiv.Perm X) (a : X → ZMod n) (d : X → ℤ)
    (hπ : ∀ x, a (π x) = a x + d x) (hδ : ∀ x, d (π x) = d x)
    {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    {r : ℝ} (hd : ∀ x, 3 * |(d x : ℝ)| ≤ r * q) :
    (card {x // low q (a x) + d x ≠ low q (a (π x))} : ℝ) ≤ r * card X := by
  let b x : ℝ := bias q (a x) (d x)
  have h x : ((if low q (a x) + d x ≠ low q (a (π x)) then 1 else 0) : ℝ) * q ≤
      r * q + b x - b (π x) := by
    refine le_trans ?_ (sub_le_sub_right (add_le_add_left (hd x) (b x)) (b (π x)))
    simp only [b, hδ, ne_eq, ite_not, ite_mul, zero_mul, one_mul]
    exact_mod_cast bias_bound hq hqn (a x) _ _ (hπ x).symm
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Equiv.sum_comp π b,
    Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_left_comm (card X : ℝ), ← mul_assoc] at hs
  rw [← Finset.sum_filter] at hs
  simpa [card_subtype] using
    le_of_mul_le_mul_right hs (by positivity)
theorem many [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hqn : ∀ i, q i ≤ n)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * q i)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, low (q i) (a (π x) i) = low (q i) (a x i) + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X := by
  let Bad i := {x // low (q i) (a x i) + d x i ≠ low (q i) (a (π x) i)}
  have hb i : (card (Bad i) : ℝ) ≤ r * card X :=
    one π _ _ (fun x => hπ x i) (fun x => congrFun (hδ x) i)
      (hq i) (hqn i) (fun x => hd x i)
  have hs (x : {x // ¬ P x}) : ∃ y : Σ i, Bad i, y.2.val = x.val := by
    have ht := mt (hP x) x.property
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨⟨i, x, Ne.symm hi⟩, rfl⟩
  choose f hf using hs
  have hf' : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf, ← hf, he]
  refine (Nat.cast_le.mpr (card_le_of_injective f hf')).trans ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
theorem many_full [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * n)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, ((a (π x) i).val : ℤ) = (a x i).val + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X :=
  many π a d hπ hδ (fun _ => n) (fun _ => NeZero.pos _) (fun _ => le_rfl) hd
    (by simpa only [low_self])
end OAI.NumberTheory.Transcendence.Carry
end
end
end

-- Shared.Grid.Vandermonde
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

-- Shared.MvPolynomial.CoeffsSubring
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end
end

-- Shared.MvPolynomial.Hasse
section
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
public def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]
theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
public def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
public def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]
@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
public def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
end
end

-- MatrixApprox.Taylor
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix PowerSeries Metric Filter
open scoped Topology
open Real (exp log)
variable {R a : ℝ}
theorem taylor_error_one (hR : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ exp a) (N : ℕ) :
    ‖f 1 - f 0 - ∑ k : Fin N, coeff (k.val + 1) (taylorSeries 0 f)‖ ≤
      exp (a - N * log R) := by
  have hR0 : 0 < R := by linarith
  have h : (1 : ℂ) ∈ ball 0 R := by simp; linarith
  have hs := hasSum_taylorSeries hf.differentiableOn h
  simp only [sub_zero, one_pow, mul_one] at hs
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries,
      ← Fin.sum_univ_eq_sum_range, add_comm _ (f 0), ← sub_sub] at ht
  have hg : HasSum (fun n => exp a / R^N / 2 * (1 / 2)^n) (exp (a - N * log R)) := by
    convert! (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (exp a / R^N / 2) using 1
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hR0]
    ring
  refine ht.norm_le_of_bounded hg fun n =>
    (norm_coeff_taylorSeries_le hR0 hf hb _).trans ?_
  rw [pow_add, pow_succ, mul_comm (R^n), ← div_div, ← div_div, one_div, inv_pow,
      ← div_eq_mul_inv]
  gcongr
variable {m n q : Type*} [Fintype n] [Fintype q]
theorem lowRank_taylor {K : Type*} [Field K] [CharZero K]
    {F : Matrix m n K⟦X⟧}
    (G : Matrix m q K⟦X⟧) (H : Matrix q n K⟦X⟧)
    (h : ∀ i j, PowerSeries.derivative K (F i j) = (G * H) i j) (N : ℕ) :
    LowRank (Fintype.card q * (N : ℝ))
      (Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j))) := by
  let A : Matrix m (q × Fin N) K := Matrix.of fun i l =>
    ∑ k : Fin N, coeff k.val (G i l.1 * X ^ l.2.val) / (k.val + 1 : K)
  let B : Matrix (q × Fin N) n K := Matrix.of fun l j => coeff l.2.val (H l.1 j)
  suffices A * B = Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j)) by
    rw [← this]
    simpa using LowRank.mul A B
  ext i j
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rewrite [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k.val), ← coeff_derivative, h,
      Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (coeff_mul_jet N k (G i a) (H a j)).symm
theorem near_of_deriv {F : ℂ → Matrix m n ℂ}
    (hR : 2 ≤ R) (hf : ∀ i j, DiffContOnCl ℂ (fun z => F z i j) (ball 0 R))
    (hb : ∀ z ∈ sphere 0 R, MatSmall a (F z))
    {G : ℂ → Matrix m q ℂ} {H : ℂ → Matrix q n ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) 0)
    (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hd : ∀ i j, deriv (fun z => F z i j) =ᶠ[𝓝 0] fun z => (G z * H z) i j) (N : ℕ) :
    Near (Fintype.card q * (N : ℝ)) (a - N * log R) (F 1) (F 0) := by
  refine ⟨_, lowRank_taylor
    (F := Matrix.of fun i j => taylorSeries 0 (fun z => F z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => G z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => H z i j)) ?_ N,
    fun i j => taylor_error_one hR (hf i j) (fun z hz => hb z hz i j) N⟩
  intro i j
  rw [Matrix.of_apply, ← taylorSeries_deriv, taylorSeries_congr (hd i j)]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [taylorSeries_fun_sum (f := fun k z => G z i k * H z k j)
    (fun k _ => (hG i k).mul (hH k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_fun_mul (hG i k) (hH k j)
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- Exponential.Braid.Clean
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open MatrixApprox
open scoped Classical in
public def Ported {X I M Z K R : Type}
    (slot : M → K) (read : K → I → R) (b : ℝ)
    (g : X → Matrix (I × M × Z) (I × M × Z) ℂ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), logCard P ≤ b ∧
  ∃ (U : P → X → R → Matrix M M ℂ) (V : P → Matrix Z Z ℂ),
    ∀ x i' m' z' i m z, g x (i', m', z') (i, m, z) =
      if i' = i ∧ slot m' = slot m then
        ∑ p, U p x (read (slot m) i) m' m * V p z' z
      else 0
public def CleanNear (s n : ℕ) (a N r h : ℝ)
    {S X Y : Type} [Fintype S] (ga : X → Matrix S S ℂ) (gb : Y → Matrix S S ℂ) : Prop :=
  ∃ (I M Z K : Type) (_ : Fintype I) (_ : Fintype M) (_ : Fintype Z)
      (slot : M → K) (L : Mask n I K),
    logCard I ≤ N * (1 + (s : ℝ) ^ (-30 : ℤ)) ∧
    logCard M ≤ N / (s : ℝ)^30 ∧
    L.Valid s a N ∧
    ∃ (A : X → Matrix (I × M × Z) (I × M × Z) ℂ)
      (B : Y → Matrix (I × M × Z) (I × M × Z) ℂ)
      (g₀ g₁ g₂ : Coord (I × M × Z) S ℂ),
      Ported slot L.front (√N / (s : ℝ)^30) A ∧
      Ported (fun _ => ()) (fun _ => L.back) (√N / (s : ℝ)^30) B ∧
      (∀ x, Near r h (ga x) (g₁.inv * A x * g₀.mat)) ∧
      (∀ y, Near r h (gb y) (g₂.inv * B y * g₁.mat))
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Braid.Slip
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public structure Slip (n : ℕ) where
  t : ℕ
  H : ℕ
  [nz_t : NeZero t]
  [nz_H : NeZero H]
  lo : n ≤ t^2 * H
  hi : t^2 * H ≤ n + H
namespace Slip
public noncomputable instance _inst_fa91_nz_t_1 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.t := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_t
public noncomputable instance _inst_fa91_nz_H_2 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_H
public abbrev Digit (n : ℕ) := ZMod n × ZMod n
variable {n : ℕ} (s : Slip n)
public def L := s.t * s.H
public def span := s.L + 3*s.H
public instance : NeZero s.L := by unfold L; infer_instance
public instance : NeZero s.span := ⟨by
  unfold span
  have := NeZero.ne s.L
  omega⟩
public abbrev Coarse := Fin s.t × Fin (s.t^2)
public abbrev Front := s.Coarse × Fin s.span
public abbrev Last := Fin (s.t^2) × Fin (s.t * s.span)
public abbrev Chord := Fin s.H
theorem card_front : Nat.card s.Front = s.t^2 * (s.t * s.span) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring
theorem card_last : Nat.card s.Last = Nat.card s.Front := by
  rw [card_front, Nat.card_prod, Nat.card_fin, Nat.card_fin]
variable [NeZero n]
private def block (x : ZMod n) : Fin s.t :=
  ⟨x.val / s.L, (Nat.div_lt_iff_lt_mul (NeZero.pos s.L)).mpr <| by
    have e : s.t * s.L = s.t^2 * s.H := by unfold L; ring
    exact (x.val_lt.trans_le s.lo).trans_eq e.symm⟩
private def low (x : ZMod n) : Fin s.L :=
  ⟨x.val % s.L, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem block_low (x : ZMod n) :
    (s.L : ZMod n) * (s.block x).val + (s.low x).val = x := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  change ((↑(s.L * (x.val / s.L) + x.val % s.L)) : ZMod n) = x
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
private def key (y : ZMod n) : Fin (s.t^2) :=
  ⟨y.val / s.H, (Nat.div_lt_iff_lt_mul (NeZero.pos s.H)).mpr (y.val_lt.trans_le s.lo)⟩
private def lo₂ (y : ZMod n) : Fin s.H :=
  ⟨y.val % s.H, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem key_lo (y : ZMod n) :
    (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val = y := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  exact Eq.trans (congrArg _ (Nat.div_add_mod _ _)) (ZMod.natCast_zmod_val _)
private def shift (k : Fin (s.t^2)) (b : ZMod n) : ℕ :=
  (s.lo₂ b).val +
    if s.t^2 ≤ k.val + (s.key b).val then s.t^2 * s.H - n else 0
private theorem shift_lt (k : Fin (s.t^2)) (b : ZMod n) :
    s.shift k b < 2*s.H := by
  have h := s.hi
  unfold shift
  split <;> omega
private theorem shifted (y b : ZMod n) :
    (s.H : ZMod n) * (s.key y + s.key b).val + (s.lo₂ y).val + s.shift (s.key y) b =
      y + b := by
  calc
    _ = (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val +
        ((s.H : ZMod n) * (s.key b).val + (s.lo₂ b).val) := by
      rw [shift, Fin.val_add_eq_ite]
      split
      · rename_i h
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_sub s.lo,
          ZMod.natCast_self, Nat.cast_mul]
        ring
      · rw [Nat.cast_add, Nat.add_zero]
        ring
    _ = _ := by rw [key_lo, key_lo]
variable (x m : Digit n)
private def coarse : s.Coarse :=
  (s.block (x.1 + m.1), s.key x.2 + s.key m.2)
private def i : Fin s.L := s.low (x.1 + m.1)
public def v : s.Chord := s.lo₂ x.2
private def b : ℕ := s.shift (s.key x.2) m.2
private def u : ℕ :=
  ((s.L : ZMod n) * (s.coarse x m).1.val - m.1).val
private theorem masked_first :
    (s.L : ZMod n) * (s.coarse x m).1.val + (s.i x m).val = x.1 + m.1 :=
  s.block_low _
private theorem unrotate :
    (s.u x m : ZMod n) + (s.i x m).val = x.1 := by
  rw [u, ZMod.natCast_zmod_val, sub_add_eq_add_sub, masked_first, add_sub_cancel_right]
public def oa : s.Front :=
  (s.coarse x m,
    ⟨(s.i x m).val + 3*s.H - ((s.v x).val + s.b x m), by
      exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right (s.i x m).isLt _)⟩)
private theorem oa_eq :
    (s.oa x m).2.val + ((s.v x).val + s.b x m) = (s.i x m).val + 3*s.H := by
  have hb : s.b x m < 2*s.H := s.shift_lt _ _
  have hv : (s.v x).val < s.H := (s.v x).isLt
  exact Nat.sub_add_cancel (by omega)
public def ra : s.Front :=
  (s.coarse x m, ⟨(s.i x m).val, (s.i x m).isLt.trans_le (Nat.le_add_right ..)⟩)
public def rt : s.Last :=
  (s.key x.2, ⟨s.u x m + (s.i x m).val + (s.v x).val, by
    have hu : s.u x m < n := ZMod.val_lt _
    have hv : (s.v x).val < s.H := (s.v x).isLt
    have hl : s.H ≤ s.L := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    have hr : s.t * s.span = s.t^2 * s.H + 3*s.L := by unfold span L; ring
    have := s.lo
    omega⟩)
public def read (p q : s.Front) : Digit n :=
  (s.L * (p.1.1.val : ZMod n) + q.2.val,
   s.H * (p.1.2.val : ZMod n) + (q.2.val + (↑(3*s.H : ℕ) : ZMod n) - p.2.val))
public def recover (p : s.Chord) (q : s.Last) : Digit n :=
  ((q.2.val : ZMod n) - p.val, s.H * (q.1.val : ZMod n) + p.val)
theorem read_ok :
    s.read (s.oa x m) (s.ra x m) = x + m := by
  refine Prod.ext (s.masked_first x m) ?_
  change s.H * ((s.key x.2 + s.key m.2).val : ZMod n) +
      ((s.i x m).val + (↑(3*s.H : ℕ) : ZMod n) - (s.oa x m).2.val) = x.2 + m.2
  rw [← Nat.cast_add, ← oa_eq, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
    ← add_assoc]
  exact s.shifted x.2 m.2
theorem recover_ok : s.recover (s.v x) (s.rt x m) = x := by
  refine Prod.ext ?_ (s.key_lo _)
  change ((↑(s.u x m + (s.i x m).val + (s.v x).val) : ZMod n)) - (s.v x).val = _
  rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
  exact s.unrotate x m
private def atO : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 + 2 * (s.v x).val * s.u x m
private def atR : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 - 2 * (s.i x m).val * s.b x m
private def atA (p q : s.Front) : ℝ :=
  -2 * ((p.2.val : ℝ) - 3 * s.H) * q.2.val
private def atT (p : s.Chord) (q : s.Last) : ℝ :=
  -2 * p.val * q.2.val
private theorem key_eq {x y m : Digit n}
    (hc : s.coarse x m = s.coarse y m) : s.key x.2 = s.key y.2 :=
  add_right_cancel (congrArg Prod.snd hc)
private def gap (x y m : Digit n) : ℝ :=
  ((s.i x m).val - ((s.i y m).val : ℝ))^2 +
  ((s.v x).val - ((s.v y).val : ℝ))^2
private theorem scores_add (x y m : Digit n) (hc : s.coarse x m = s.coarse y m) :
    s.atO x m + s.atR y m + s.atA (s.oa x m) (s.ra y m) + s.atT (s.v x) (s.rt y m) =
      s.gap x y m := by
  have hb : s.b y m = s.b x m := by unfold b; rw [s.key_eq hc]
  have hu : s.u x m = s.u y m := by unfold u; rw [hc]
  unfold atO atR atA atT gap
  have he := congrArg (Nat.cast (R := ℝ)) (s.oa_eq x m)
  push_cast at he
  rw [hb, hu, eq_sub_of_add_eq he]
  simp only [ra, rt, Nat.cast_add]
  ring
private theorem gap_pos {x y m : Digit n} (hc : s.coarse x m = s.coarse y m)
    (hne : x ≠ y) : 0 < s.gap x y m := by
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  obtain ⟨hi,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  have hi' : (s.i x m).val = (s.i y m).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv' : (s.lo₂ x.2).val = (s.lo₂ y.2).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  apply hne
  apply Prod.ext
  · apply add_right_cancel (b := m.1)
    rw [← s.masked_first x m, ← s.masked_first y m, hc, hi']
  · rw [← s.key_lo x.2, ← s.key_lo y.2, hv', s.key_eq hc]
open Filter Topology
private def monom (t score : ℝ) : ℂ := Real.exp (-t * score)
private theorem monom_add (t a b : ℝ) : monom t (a+b) = monom t a * monom t b := by
  simp [monom, mul_add, Real.exp_add]
public def kernelO (t : ℝ) (x m : Digit n) := monom t (s.atO x m)
public def kernelR (t : ℝ) (y m : Digit n) := monom t (s.atR y m)
public def kernelA (t : ℝ) (a : Digit n) (p q : s.Front) :=
  if p.1 = q.1 ∧ a = s.read p q then monom t (s.atA p q) else 0
public def kernelT (t : ℝ) (z : Digit n) (p : s.Chord) (q : s.Last) :=
  if z = s.recover p q then monom t (s.atT p q) else 0
private theorem vanish {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => monom t c) atTop (𝓝 0) := by
  simpa only [monom, neg_mul, Complex.ofReal_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).ofReal
theorem protocol (x y a z m : Digit n) :
    Tendsto
      (fun t => s.kernelO t x m * s.kernelR t y m *
        s.kernelA t a (s.oa x m) (s.ra y m) *
        s.kernelT t z (s.v x) (s.rt y m))
      atTop (𝓝 (if y = x ∧ a = x + m ∧ z = x then 1 else 0)) := by
  unfold kernelO kernelR kernelA kernelT
  by_cases hy : y = x
  · subst y
    have h : (s.oa x m).1 = (s.ra x m).1 := rfl
    simp only [read_ok, recover_ok, h, true_and]
    by_cases ha : a = x + m
    · by_cases hz : z = x
      · simp only [ha, hz, and_self, ite_true, ← monom_add, s.scores_add _ _ _ rfl]
        simp [gap, monom]
      · simp [hz]
    · simp [ha]
  rw [if_neg (fun h => hy h.1)]
  split_ifs
  · rename_i hc _
    have h : s.coarse x m = s.coarse y m := hc.1
    simp only [← monom_add, s.scores_add _ _ _ h]
    exact vanish (s.gap_pos h (Ne.symm hy))
  all_goals simp
theorem chord_bound (ht : 2 ≤ s.t) :
    logCard s.Chord ≤ Real.log n - 2 * Real.log s.t + 1 / (s.t : ℝ) := by
  have ht' : (2 : ℝ) ≤ s.t := by exact_mod_cast ht
  have htp : (0 : ℝ) < s.t := by linarith
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hhi : (s.t : ℝ)^2 * s.H ≤ n + (s.H : ℝ) := by exact_mod_cast s.hi
  have hsmall : (s.H : ℝ) * s.t ≤ n := by
    have h : (s.t : ℝ) + 1 ≤ (s.t : ℝ)^2 := by nlinarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right h hH.le, hhi]
  have ht2 := pow_pos htp 2
  have key := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht2 hH) hn)
  rw [Real.log_div (mul_pos ht2 hH).ne' hn.ne', Real.log_mul ht2.ne' hH.ne',
    Real.log_pow] at key
  have h' : (s.t : ℝ)^2 * s.H / n - 1 ≤ 1 / s.t := by
    rw [div_sub_one hn.ne', div_le_div_iff₀ hn htp]
    linarith only [mul_le_mul_of_nonneg_right hhi htp.le, hsmall]
  rw [logCard_fin]
  push_cast at key
  linarith only [key, h']
theorem front_bound (ht : 2 ≤ s.t) :
    logCard s.Front ≤ Real.log n + 2 * Real.log s.t + 4 / (s.t : ℝ) := by
  have htp : (0 : ℝ) < s.t := Nat.cast_pos.mpr (NeZero.pos _)
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 0 < (s.t : ℝ) + 3 := by positivity
  have key := Real.log_le_sub_one_of_pos (div_pos h htp)
  rw [Real.log_div h.ne' htp.ne', div_sub_one htp.ne', add_sub_cancel_left] at key
  have chord := s.chord_bound ht
  rw [logCard_fin] at chord
  have eq : (Nat.card s.Front : ℝ) = (s.t : ℝ)^3 * (s.t + 3) * s.H := by
    rw [card_front, span, L]
    push_cast
    ring
  rw [logCard, eq, Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) h.ne', Real.log_pow]
  push_cast
  linarith only [key, chord, show (1 : ℝ)/s.t + 3/s.t = 4/s.t by ring]
omit [NeZero n] in
theorem logCard_last : logCard s.Last = logCard s.Front := by
  rw [logCard, card_last, logCard]
theorem exists_slip (N : ℝ) (hN : 2 ≤ N)
    (big : 8 * Real.log N ≤ Real.log n) :
    ∃ s : Slip n, 2 ≤ s.t ∧ N ≤ s.t ∧ Real.log s.t ≤ 2 * Real.log N := by
  have hp : 0 < N := by linarith
  let t := ⌈N⌉₊
  have hNt : N ≤ t := Nat.le_ceil _
  have ht : (0 : ℝ) < t := hp.trans_le hNt
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N^2 by
    exact (Nat.ceil_lt_add_one hp.le).le.trans (by nlinarith only [hN]))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have tle : (t : ℝ)^4 ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos ht _) hn, Real.log_pow]
    push_cast
    linarith only [big, hlog]
  have tle' : t^2 * t^2 ≤ n := by
    rw [← pow_add]
    exact_mod_cast tle
  have ht' : 0 < t := by exact_mod_cast ht
  let s : Slip n := {
    t
    H := n / (t^2) + 1
    nz_t := ⟨ht'.ne'⟩
    lo := (Nat.lt_mul_div_succ n (pow_pos ht' 2)).le
    hi := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le ..)
        (Nat.le.step ((Nat.le_div_iff_mul_le (pow_pos ht' 2)).mpr tle'))
  }
  exact ⟨s, show 2 ≤ t by exact_mod_cast hN.trans hNt, hNt, hlog⟩
end Slip
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Shared.MvPolynomial.Sum
section
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun d => coeff d p ∈ s) d h, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end
end

-- Exponential.Braid.Scene
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
public structure Scene where
  o : Plane
  t : Plane
  w : Plane
  a : Plane
  b : Plane
  r : Plane
  u : Plane
  v : Plane
  p : Plane
namespace Scene
variable (g : Scene)
public def wa := perim3 g.o g.a g.t
public def wb := perim3 g.o g.b g.t
public def wr := perim3 g.o g.r g.t
public structure Good (h d : ℝ) : Prop where
  dist_ot_le : dist g.o g.t ≤ 5
  dist_wt : dist g.w g.t = 5
  dist_wa : dist g.w g.a = 3
  dist_wb : dist g.w g.b = 4
  dist_ab : dist g.a g.b = 1
  dist_bt : dist g.b g.t = 1
  dist_at : dist g.a g.t = 2
  spine : dist g.o g.u + dist g.u g.v + dist g.v g.t = dist g.o g.t
  port_a : dist g.a g.u ≤ 10 * h
  port_b : dist g.b g.v ≤ 10 * h
  work : dist g.o g.a + dist g.a g.r + dist g.r g.b + dist g.b g.t
    ≤ dist g.o g.t + 100 * h^2
  split : dist g.o g.r + dist g.r g.b = dist g.o g.b
  gap : g.wr + d * h^2 ≤ g.wb
  detour : dist g.a g.r + dist g.r g.t ≤ 2 + 50 * d^2 * h^2
  op : 1 ≤ dist g.o g.p
  rough : dist g.o g.p + dist g.p g.t = dist g.o g.t
  rough_fee : dist g.w g.o + dist g.o g.p + dist g.p g.a ≤ 3 + 300 * h^2
theorem chord_le_wa : dist g.o g.t ≤ g.wa := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.a g.t]
theorem chord_le_wb : dist g.o g.t ≤ g.wb := by
  unfold wb perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.b g.t]
theorem chord_le_wr : dist g.o g.t ≤ g.wr := by
  unfold wr perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.r g.t]
variable {g} {h d : ℝ}
theorem Good.wb_le_wa (H : g.Good h d) : g.wb ≤ g.wa := by
  unfold wa wb perim3
  linarith only [H.dist_ab, H.dist_at, H.dist_bt, dist_triangle g.o g.a g.b]
theorem Good.wa_le (H : g.Good h d) : g.wa ≤ dist g.o g.t + 50 * h^2 := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.a g.r g.b, H.dist_ab, H.dist_bt, H.dist_at, H.work]
theorem Good.rough_fee_b (H : g.Good h d) :
    dist g.w g.o + dist g.o g.p + dist g.p g.b ≤ 4 + 300 * h^2 := by
  linarith only [H.rough_fee, H.dist_ab, dist_triangle g.p g.a g.b]
private def pt (x y : ℝ) : Plane := !₂[x,y]
private def secant (t : ℝ) : ℝ := √(1 + t^2)
private theorem secant_bounds (t : ℝ) :
    1 ≤ secant t ∧ secant t ≤ 1 + t^2 / 2 := by
  unfold secant
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · linarith only [sq_nonneg t]
  · linarith only [sq_nonneg (t^2)]
private theorem dist_pt {x y u v : ℝ} :
    dist (pt x y) (pt u v) = √((x - u)^2 + (y - v)^2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
private theorem flat {x y z : ℝ} (hz : 0 ≤ z) (hx : y - x = z) :
    dist (pt x 0) (pt y 0) = z := by
  rw [dist_comm, dist_pt, hx, sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq hz]
private theorem slope_dist {x y u v L t : ℝ} (hL : 0 ≤ L)
    (he : (x - u)^2 + (y - v)^2 = L^2 * (1 + t^2)) :
    dist (pt x y) (pt u v) = L * secant t := by
  rw [dist_pt, he, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  rfl
private theorem cap_dist {x y u v L e : ℝ} (hL : 1/2 ≤ L) (he : 0 ≤ e)
    (heq : (x - u)^2 + (y - v)^2 = L^2 + e) :
    dist (pt x y) (pt u v) ≤ L + e := by
  rw [dist_pt, heq]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [hL, he], by
    linarith only [mul_le_mul_of_nonneg_right hL he, sq_nonneg e]⟩
private theorem port_dist (hh : 0 ≤ h) {x c : ℝ}
    (hc : c^2 ≤ 100) :
    dist (pt x 0) (pt x (c * h)) ≤ 10 * h := by
  rw [dist_pt]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h)]⟩
private theorem secant_four (hh2 : h^2 ≤ 1/100) :
    1 + 4 * h^2 ≤ secant (4*h) := by
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg h, mul_le_mul_of_nonneg_right hh2 (sq_nonneg h)]
set_option maxHeartbeats 800000 in
theorem exists_good (hh : 0 ≤ h) (hh' : h ≤ 1/10)
    (hd : 0 ≤ d) (hd' : d ≤ 1/10) : ∃ g : Scene, g.Good h d := by
  let g : Scene := {
    o := pt 0 (-12*h)
    t := pt 4 0
    w := pt (-1) 0
    a := pt 2 0
    b := pt 3 0
    r := pt (3-d) (-4*d*h)
    u := pt 2 (-6*h)
    v := pt 3 (-3*h)
    p := pt 1 (-9*h)
  }
  have ot : dist g.o g.t = 4 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ou : dist g.o g.u = 2 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have uv : dist g.u g.v = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have vt : dist g.v g.t = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have op : dist g.o g.p = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have pt' : dist g.p g.t = 3 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ob : dist g.o g.b = 3 * secant (4*h) := slope_dist (by norm_num) (by ring)
  have orb : dist g.o g.r = (3-d) * secant (4*h) :=
    slope_dist (by linarith only [hd']) (by ring)
  have rb : dist g.r g.b = d * secant (4*h) := slope_dist hd (by ring)
  have oa : dist g.o g.a = 2 * secant (6*h) := slope_dist (by norm_num) (by ring)
  have ar : dist g.a g.r ≤ 1 - d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd']) (by positivity) (by ring)
  have rt : dist g.r g.t ≤ 1 + d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd]) (by positivity) (by ring)
  have wo : dist g.w g.o = 1 * secant (12*h) := slope_dist (by norm_num) (by ring)
  have pa : dist g.p g.a = 1 * secant (9*h) := slope_dist (by norm_num) (by ring)
  have bt : dist g.b g.t = 1 := flat (by norm_num) (by ring)
  obtain ⟨h3, h3'⟩ := secant_bounds (3*h)
  have hn := sq_nonneg h
  have hh2 : h^2 ≤ 1/100 := by nlinarith only [hh, hh']
  have dh₁ := mul_nonneg hd hn
  have dh₂ := mul_le_mul_of_nonneg_right hd' hn
  have dh₃ := mul_le_mul_of_nonneg_right hd' dh₁
  refine ⟨g, {
    dist_ot_le := ?_
    dist_wt := flat (by norm_num) (by ring)
    dist_wa := flat (by norm_num) (by ring)
    dist_wb := flat (by norm_num) (by ring)
    dist_ab := flat (by norm_num) (by ring)
    dist_bt := bt
    dist_at := flat (by norm_num) (by ring)
    spine := by rw [ou, uv, vt, ot]; ring
    port_a := port_dist hh (by norm_num)
    port_b := port_dist hh (by norm_num)
    work := ?_
    split := by rw [orb, rb, ob]; ring
    gap := ?_
    detour := ?_
    op := by rw [op, one_mul]; exact h3
    rough := by rw [op, pt', ot]; ring
    rough_fee := ?_
  }⟩
  · linarith only [ot, h3', hh2]
  · rw [oa, rb, ot, bt]
    linarith only [h3, (secant_bounds (6*h)).2, ar,
      mul_le_mul_of_nonneg_left (secant_bounds (4*h)).2 hd, hn, dh₂, dh₃]
  · unfold wr wb perim3
    rw [orb, ob, bt]
    linarith only [mul_le_mul_of_nonneg_left (secant_four hh2) hd, rt, dh₁, dh₃]
  · linarith only [ar, rt, mul_nonneg (sq_nonneg d) hn]
  · rw [wo, op, pa]
    linarith only [(secant_bounds (12*h)).2, h3', (secant_bounds (9*h)).2, hn]
end Scene
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Instructions.Kernel
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
open Matrix MatrixApprox
open Real (exp log)
public def pascal (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  Matrix.of fun i j => (P + i.val + j.val).choose j.val
public def tailTr (P : ℕ) (a : ℤ) : Matrix (Fin P) (Fin P) ℤ :=
  (translateMat (P + P) (P + P) a).submatrix (Fin.natAdd P) (Fin.natAdd P)
public def pascalInv (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  tailTr P (-1) * (translateMat P P (-1))ᵀ
theorem tail_mul (P : ℕ) : tailTr P (-1) * tailTr P 1 = 1 := by
  have hh : translateMat (P + P) (P + P) (-1 : ℤ) * translateMat _ (P + P) 1 = 1 := by
    rw [translateMat_mul le_rfl, neg_add_cancel, translateMat_zero]
  ext i j
  have h := congrFun (congrFun hh (Fin.natAdd P i)) (Fin.natAdd P j)
  rw [Matrix.mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add] at h
  · simpa [Matrix.mul_apply, tailTr, Matrix.one_apply, Fin.ext_iff] using h
  · intro k _
    rw [translateMat_apply, Nat.choose_eq_zero_of_lt]
    · simp
    · simp; omega
theorem pascal_factor (P : ℕ) :
    pascal P = (translateMat P P 1)ᵀ * tailTr P 1 := by
  ext i j
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, tailTr, submatrix_apply,
    translateMat_apply, one_pow, mul_one, Fin.val_natAdd]
  norm_cast
  rw [add_comm P, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (P + j.val).choose (P + k))]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt) ?_ ?_
  · intro k hk
    have : j.val < k := by simpa [Nat.succ_le_iff] using (Finset.mem_sdiff.mp hk).2
    rw [Nat.choose_eq_zero_of_lt (by omega : P + j.val<P + k), mul_zero]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [← Nat.choose_symm (by omega : P + k ≤ P + j.val), Nat.add_sub_add_left]
theorem pascalInv_mul (P : ℕ) : pascalInv P * pascal P = 1 := by
  rw [pascal_factor, pascalInv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (tailTr P 1),
      ← transpose_mul, translateMat_mul le_rfl, add_neg_cancel, translateMat_zero,
      transpose_one, Matrix.one_mul, tail_mul]
theorem choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ exp n := by
  calc
    _ ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
    _ ≤ exp 1 ^ n := by
      gcongr
      exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    _ = exp n := by rw [← Real.exp_nat_mul, mul_one]
theorem pascalInv_small (P : ℕ) :
    MatSmall (4 * P) ((pascalInv P).map (Int.castRingHom ℂ)) := by
  have h (n : ℕ) : MatSmall n ((translateMat n n (-1)).map (Int.castRingHom ℂ)) := by
    intro i j
    simp [translateMat_apply, norm_pow]
    exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  have hp : MatSmall ((P + P : ℕ) : ℝ) ((tailTr P (-1)).map (Int.castRingHom ℂ)) :=
    (h (P + P)).submatrix (Fin.natAdd P) (Fin.natAdd P)
  rw [pascalInv, Matrix.map_mul, transpose_map]
  refine (hp.mul (h P).transpose).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {F : Type*} [Field F]
public def trunc (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial
public def entry (i j : ℕ) (d : ℤ) (w : F) : F :=
  (i + j).choose j * (d : F)⁻¹ ^ (i + j + 1) * trunc (i + j) (-d * w)
theorem trunc_zero (n : ℕ) : trunc n (0 : F) = 1 := by
  simp [trunc, Finset.sum_range_succ']
theorem trunc_succ (n : ℕ) (z : F) :
    trunc (n + 1) z = trunc n z + z^(n + 1) / (n + 1).factorial :=
  Finset.sum_range_succ _ _
theorem norm_trunc (n : ℕ) (z : ℂ) : ‖trunc n z‖ ≤ exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _
private theorem trunc_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (trunc n) (trunc n z - z^n / n.factorial) z := by
  induction n with
  | zero => unfold trunc; simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    rw [trunc_succ, add_sub_cancel_right]
    rw [show trunc (n + 1) = (fun x : ℂ => trunc n x + x^(n + 1) / (n + 1).factorial)
          from funext (trunc_succ n)]
    convert! ih.add ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
    ring
private theorem entry_deriv (i j : ℕ) {d : ℤ} (hd : d ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (d * w) * entry i j d w)
      (Complex.exp (d * z) * ((-z)^i / i.factorial) * ((-z)^j / j.factorial)) z := by
  unfold entry
  have h (b : ℂ) : HasDerivAt (fun w => b * w) b z := by
    simpa using (hasDerivAt_id' z).const_mul b
  convert! (h d).cexp.mul (((trunc_deriv (i + j) _).comp z (h (-d))).const_mul
    ((i + j).choose j * (d : ℂ)⁻¹ ^ (i + j + 1))) using 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Function.comp_apply, ← Nat.choose_symm_add, Nat.cast_add_choose]
  rw [inv_pow, pow_succ]
  field_simp [Nat.factorial_ne_zero]
  ring
theorem norm_entry (i j : ℕ) {d : ℤ} {a : ℝ} (hd : exp a ≤ |(d : ℝ)|) (w : ℂ) :
    ‖entry i j d w‖ ≤
      exp (i + j + (i + j + 1) * (-a) + ‖(d:ℂ) * w‖) := by
  apply norm_mul_le_exp
  · apply norm_mul_le_exp
    · rw [Complex.norm_natCast, ← Nat.cast_add i j]
      exact choose_le_exp ..
    · rw [norm_pow, norm_inv, Complex.norm_intCast, ← Nat.cast_add i j,
          ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_neg]
      gcongr
  · exact (norm_trunc ..).trans_eq (by rw [neg_mul, norm_neg])
variable {K : Type*} (u : K → ℕ)
public def shift (k l : K) : ℤ := u k + 1 - (u l : ℤ)
theorem shift_self (k : K) : shift u k k = 1 := by unfold shift; ring
public def Far : Prop := ∀ k l, k ≠ l → exp 20 ≤ |(shift u k l : ℝ)|
variable {u} in
theorem Far.abs (h : Far u) (k l : K) : exp 0 ≤ |(shift u k l : ℝ)| := by
  by_cases hk : k = l
  · simp [hk, shift_self]
  exact (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 20)).trans (h k l hk)
variable {u} in
theorem Far.ne (h : Far u) (k l : K) : shift u k l ≠ 0 := by
  intro he
  have := h.abs k l
  norm_num [he] at this
variable (P : ℕ)
public abbrev Jet (K : Type*) (P : ℕ) := Fin P × K
public def base (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => entry (P + i.1.val) j.1.val (shift u i.2 j.2) w
public def raw (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => ∑ t, (pascalInv P i.1 t : F) * base u P w (t, i.2) j
public def twist (w : ℂ) (A : Matrix (Jet K P) (Jet K P) ℂ) :
    Matrix (Jet K P) (Jet K P) ℂ :=
  Matrix.of fun i j => Complex.exp (shift u i.2 j.2 * w) * A i j
theorem twist_zero (A : Matrix (Jet K P) (Jet K P) ℂ) : twist u P 0 A = A := by
  ext; simp [twist]
theorem raw_map {L : Type*} [Field L] (σ : F →+* L) (w : F) :
    (raw u P w).map σ = raw u P (σ w) := by
  ext; simp [raw, base, entry, trunc]
section
variable [Fintype K] [DecidableEq K]
variable (K F) in
public def normMat : Matrix (Jet K P) (Jet K P) F :=
  Matrix.blockDiagonal fun _ => (pascalInv P).map (Int.castRingHom F)
omit [Fintype K] in
theorem normMat_small : MatSmall (4 * P) (normMat ℂ K P) := by
  intro i j
  rw [normMat, Matrix.blockDiagonal_apply]
  split
  · exact pascalInv_small P _ _
  · simpa using (Real.exp_pos (4 * P)).le
theorem twist_raw (w : ℂ) :
    twist u P w (raw u P w) = normMat ℂ K P * twist u P w (base u P w) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single i.2]
  · simp only [normMat, blockDiagonal_apply, twist, of_apply, raw, ↓reduceIte,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro l hl
    simp [normMat, blockDiagonal_apply, Ne.symm hl]
end
theorem raw_match (k : K) (i j : Fin P) :
    raw u P (0 : F) (i, k) (j, k) = if i = j then 1 else 0 := by
  have h := congrArg (fun M => (M i j : ℤ)) (pascalInv_mul P)
  apply_fun (Int.cast : ℤ → F) at h
  simpa [raw, base, shift_self, entry, trunc_zero, pascal, Matrix.one_apply,
    Matrix.mul_apply, apply_ite Int.cast] using h
theorem norm_base {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖base u P w i j‖ ≤ exp ((3 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_entry (P + i.1.val) j.1.val hd w).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have hi : (i.1.val : ℝ) ≤ P := Nat.cast_le.mpr i.1.isLt.le
  have hj : (j.1.val : ℝ) ≤ P := Nat.cast_le.mpr j.1.isLt.le
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1.val, Nat.cast_nonneg (α := ℝ) j.1.val]
theorem norm_raw {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖raw u P w i j‖ ≤ exp ((8 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_sum_le_exp (fun t => norm_mul_le_exp
    (b := (3 - a) * P + ‖shift u i.2 j.2 * w‖) (pascalInv_small P i.1 t)
    (norm_base u P ha w (t, i.2) j hd))).trans
  rw [Fintype.card_fin]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {u} in
theorem pure_small [DecidableEq K] (h : Far u) :
    MatSmall (-(P : ℝ)) (raw u P (0 : ℂ) - 1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hk : k = l
  · subst l
    simpa [raw_match] using (Real.exp_pos (-(P : ℝ))).le
  · rw [if_neg (by simp [hk]), sub_zero]
    apply (norm_raw u P (by norm_num : (0 : ℝ) ≤ 20) 0 (i, k) (j, l) (h k l hk)).trans
    rw [mul_zero, norm_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)
private def path (w z : ℂ) : Matrix (Jet K P) (Jet K P) ℂ :=
  twist u P (w * z) (base u P (w * z))
variable {u} in
private theorem path_deriv (h : Far u) (w : ℂ) (i j : Jet K P) (z : ℂ) :
    HasDerivAt (fun z => path u P w z i j)
      (Complex.exp (shift u i.2 j.2 * (w * z)) *
       ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial) *
       ((-(w * z))^j.1.val / j.1.val.factorial) * w) z :=
  (entry_deriv _ _ (h.ne _ _) (w * z)).comp z
    (show HasDerivAt (fun z => w * z) w z by simpa using (hasDerivAt_id' z).const_mul w)
variable {P u} [Fintype K]
private theorem near_path (h : Far u) (hp : 2 ≤ P) {w : ℂ} {c : ℝ}
    (hc : ∀ k l, ‖shift u k l * w‖ ≤ c) (N : ℕ) :
    Near N ((3 + 2 * c) * P - N * log P) (path u P w 1) (path u P w 0) := by
  let G (z : ℂ) : Matrix (Jet K P) Unit ℂ := Matrix.of fun i _ =>
    Complex.exp ((u i.2 + 1 : ℂ) * (w * z)) *
      ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial)
  let H (z : ℂ) : Matrix Unit (Jet K P) ℂ := Matrix.of fun _ j =>
    Complex.exp (-(u j.2 : ℂ) * (w * z)) *
      ((-(w * z))^j.1.val / j.1.val.factorial) * w
  nth_rw 1 [show (N : ℝ) = (Fintype.card Unit : ℝ) * N from by simp]
  refine near_of_deriv (G := G) (H := H) (by exact_mod_cast hp) ?_ ?_ ?_ ?_ ?_ N
  · intro i j
    exact Differentiable.diffContOnCl (fun z => (path_deriv P h w i j z).differentiableAt)
  · intro z hz i j
    have hz' : ‖z‖ = P := by simpa using hz
    apply (norm_mul_le_exp (Complex.norm_exp_le_exp_norm _)
      (norm_base u P le_rfl (w * z) i j (h.abs ..))).trans
    rw [← mul_assoc, norm_mul, hz']
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hc i.2 j.2) (Nat.cast_nonneg (α := ℝ) P)]
  · intro i j; dsimp [G]; fun_prop
  · intro i j; dsimp [H]; fun_prop
  · intro i j
    apply Filter.Eventually.of_forall
    intro z
    beta_reduce
    rw [(path_deriv P h w i j z).deriv, Matrix.mul_apply, Fintype.sum_unique]
    simp only [G, H, of_apply, shift]
    push_cast
    rw [sub_eq_add_neg, add_mul (_+1), Complex.exp_add]
    ring
theorem analytic_bounds (h : Far u) (w : ℂ) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatSmall (C * P) (raw u P w) ∧ ∀ N : ℕ,
      Near N (C * P - N * log P) (twist u P w (raw u P w)) (raw u P 0) := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun x : K × K => ‖shift u x.1 x.2 * w‖)).bddAbove
  have hc' k l : ‖shift u k l * w‖ ≤ |c| :=
    (hc (Set.mem_range_self (k, l))).trans (le_abs_self _)
  refine ⟨8 + 2*|c| + Fintype.card K, fun P hp => ?_⟩
  constructor
  · intro i j
    apply (norm_raw u P le_rfl w i j (h.abs ..)).trans
    apply Real.exp_le_exp.mpr
    have : (2:ℝ) ≤ P := by exact_mod_cast hp
    nlinarith [hc' i.2 j.2, abs_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
  · intro N
    have hn := near_path h hp hc' N
    rw [path, path, mul_zero, mul_one] at hn
    rw [← twist_zero u P (raw u P 0), twist_raw, twist_raw]
    refine (hn.mul_left (normMat_small P)).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [Real.log_le_self (show 0 ≤ (P:ℝ) * Fintype.card K by positivity)]
end OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
end
end
end

-- Exponential.Braid.Spec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Arith MatrixApprox
public structure Shape where
  A : Type
  B : Type
  U : Type
  X : Type
  Y : Type
  R : Type
  V : Type
  [finA : Fintype A]
  [finB : Fintype B]
  [finU : Fintype U]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finR : Fintype R]
  [finV : Fintype V]
  [neA : Nonempty A]
  [neB : Nonempty B]
  [neU : Nonempty U]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  [neR : Nonempty R]
  [neV : Nonempty V]
  sendA : A → X → R
  sendB : B → Y → V
namespace Shape
public noncomputable instance _inst_0645_finA_1 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finA
public noncomputable instance _inst_0645_finB_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finB
public noncomputable instance _inst_0645_finU_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finU
public noncomputable instance _inst_0645_finX_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finX
public noncomputable instance _inst_0645_finY_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finY
public noncomputable instance _inst_0645_finR_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finR
public noncomputable instance _inst_0645_finV_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finV
public noncomputable instance _inst_0645_neA_8 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neA
public noncomputable instance _inst_0645_neB_9 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neB
public noncomputable instance _inst_0645_neU_10 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neU
public noncomputable instance _inst_0645_neX_11 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neX
public noncomputable instance _inst_0645_neY_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neY
public noncomputable instance _inst_0645_neR_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neR
public noncomputable instance _inst_0645_neV_14 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neV
variable (P : Shape)
public abbrev Msg := P.A × P.B × P.U
public def N : ℝ := logCard P.A + logCard P.B
public structure Valid (s n : ℕ) : Prop where
  size : (s : ℝ)^30 ≤ P.N
  digits : Real.log P.N ≤ Real.log n / (s : ℝ)^30
  rails : logCard P.X + logCard P.Y ≤ 10 * P.N
  returnA : logCard P.R ≤ logCard P.X + (s : ℝ) ^ (-30 : ℤ)
  returnB : logCard P.V ≤ logCard P.Y + (s : ℝ) ^ (-30 : ℤ)
open scoped Classical in
public def Reach (r h : ℝ) {S : Type} [Fintype S]
    (ga : P.X → Matrix S S ℂ) (gb : P.Y → Matrix S S ℂ) : Prop :=
  ∃ (A : P.X → Matrix S S ℂ) (B : P.Y → Matrix S S ℂ),
    (∀ x, LowRank r (A x - ga x)) ∧
    (∀ y, LowRank r (B y - gb y)) ∧
    ∃ (α : P.A → ℂ) (β : P.B → ℂ) (γ : P.Msg → P.X → P.Y → ℂ)
      (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ),
      ∀ (o o' : P.Msg) x x' y y' a b,
        P.sendA a x = P.sendA o'.1 x' →
        P.sendB b y = P.sendB o'.2.1 y' →
        ‖α a * β b * γ o' x' y' * (j * B y * A x * i) o' o -
          (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ Real.exp h
end Shape
open Filter
public def NoBraid : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop,
    ∀ (n : ℕ) [NeZero n] (P : Shape), P.Valid s n →
    ∀ (S : Type) [Fintype S] [Nonempty S], Nat.card S = Nat.card P.Msg →
      logCard S ≤ D ^ (0.0001 : ℝ) →
    ∀ (A : P.X → Matrix S S qbar) (B : P.Y → Matrix S S qbar),
      affineHeight (fun i : P.X × S × S => A i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      affineHeight (fun i : P.Y × S × S => B i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      P.Reach ((s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (-(D ^ (0.1 : ℝ)))
        (fun x => (A x).map (↑)) (fun y => (B y).map (↑)) →
      ¬ Often (1 / s) (fun σ =>
        let a x := (A x).map (fun z => (σ z : ℂ))
        let b y := (B y).map (fun z => (σ z : ℂ))
        (∀ x, MatSmall ((s : ℝ)^200 * D) (a x)) ∧
        (∀ y, MatSmall ((s : ℝ)^200 * D) (b y)) ∧
        CleanNear s n (logCard P.A) P.N
          ((s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-((s : ℝ)^2000000 * D)) a b)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Instructions.Ported
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
open scoped Classical
variable {X Y I M Z K R : Type} {slot : M → K} {read : K → I → R} {b b' : ℝ}
  {f g : X → Matrix (I × M × Z) (I × M × Z) ℂ}
theorem mono (h : Ported slot read b g) (hb : b ≤ b') :
    Ported slot read b' g := by
  obtain ⟨P, inst, ne, hb', rest⟩ := h
  exact ⟨P, inst, ne, hb'.trans hb, rest⟩
theorem precomp (h : Ported slot read b g) (a : Y → X) :
    Ported slot read b (fun y => g (a y)) := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  exact ⟨P, inst, ne, hb, fun p y => U p (a y), V, fun y => h (a y)⟩
theorem relax [Nonempty I] {K' R' : Type} {slot' : M → K'} {read' : K' → I → R'}
    (h : Ported slot read b g)
    (hs : ∀ m' m, slot m' = slot m → slot' m' = slot' m)
    (hr : ∀ m i' i, read' (slot' m) i' = read' (slot' m) i →
      read (slot m) i' = read (slot m) i) :
    Ported slot' read' b g := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  refine ⟨P, inst, ne, hb, fun p x r => Matrix.of fun m' m =>
    if slot m' = slot m then
      U p x (read (slot m) (Function.invFun (read' (slot' m)) r)) m' m
    else 0, V, ?_⟩
  intro x i' m' z' i m z
  rw [h]
  by_cases h₁ : i' = i
  · by_cases h₂ : slot m' = slot m
    · simp only [h₁, h₂, hs m' m h₂, and_self, ↓reduceIte, Matrix.of_apply]
      rw [hr m _ i (Function.invFun_eq ⟨i, rfl⟩)]
    · simp [h₂]
  · simp [h₁]
theorem one [DecidableEq I] [DecidableEq M] [DecidableEq Z] :
    Ported slot read 0
      (fun _ : X => (1 : Matrix (I × M × Z) (I × M × Z) ℂ)) := by
  refine ⟨Unit, inferInstance, inferInstance, logCard_unit.le,
    fun _ _ _ => 1, fun _ => 1, ?_⟩
  intros
  simp [Matrix.one_apply]
  grind
section mul
variable [Fintype I] [Fintype M] [Fintype Z]
theorem mul (hf : Ported slot read b f) (hg : Ported slot read b' g) :
    Ported slot read (b + b') (fun x => f x * g x) := by
  obtain ⟨P, instP, neP, hP, A, C, hf⟩ := hf
  obtain ⟨Q, instQ, neQ, hQ, B, D, hg⟩ := hg
  refine ⟨P × Q, inferInstance, inferInstance,
    (logCard_prod P Q).le.trans (add_le_add hP hQ),
    fun p x r => Matrix.of fun m' m =>
      ∑ n, if slot n = slot m then A p.1 x r m' n * B p.2 x r n m else 0,
    fun p => C p.1 * D p.2, ?_⟩
  intro x i' m' z' i m z
  beta_reduce
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  swap
  · intro j hj
    rw [Fintype.sum_prod_type]
    simp [hg, hj]
  rw [Fintype.sum_prod_type]
  split_ifs with h
  swap
  · apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro t _
    rw [hf, hg]
    split_ifs <;> grind
  rcases h with ⟨rfl, hm⟩
  simp only [Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf, hg, Fintype.sum_prod_type]
  by_cases hn : slot n = slot m
  · simp only [hm, hn, and_self, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · simp [hn]
theorem list_prod [DecidableEq I] [DecidableEq M] [DecidableEq Z]
    {ι : Type*} {g : ι → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {b : ι → ℝ} {l : List ι}
    (hg : ∀ i ∈ l, Ported slot read (b i) (g i)) :
    Ported slot read (l.map b).sum
      (fun x => (l.map (fun i => g i x)).prod) := by
  induction l with
  | nil => simpa using (one (slot := slot) (read := read) (X := X) (Z := Z))
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul (hg i (by simp)) (ih fun j hj => hg j (by simp [hj]))
end mul
theorem mux {J : Type} [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq J]
    {g : K → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {g' : X → Matrix (I × (K × M) × J × Z) (I × (K × M) × J × Z) ℂ}
    (hg : ∀ k, Ported (fun _ => ()) (fun _ => read k) b (g k))
    (h : ∀ x i' k' m' j' z' i k m j z,
      g' x (i', (k', m'), j', z') (i, (k, m), j, z) =
        if k' = k ∧ j' = j then g k x (i', m', z') (i, m, z) else 0) :
    Ported Prod.fst read (logCard K + b) g' := by
  choose P inst ne hb U V hu using hg
  have : Nonempty (Sigma P) := by
    let k : K := Classical.arbitrary _
    exact ⟨⟨k, Classical.choice (ne k)⟩⟩
  refine ⟨Sigma P, inferInstance, inferInstance, ?_,
    fun p x r => Matrix.of fun m' m =>
      if p.1 = m.1 then U p.1 p.2 x r m'.2 m.2 else 0,
    fun p => Matrix.of fun z' z =>
      if z'.1 = z.1 then V p.1 p.2 z'.2 z.2 else 0, ?_⟩
  · rw [logCard_le_iff_le_exp, Nat.card_sigma, Nat.cast_sum, Real.exp_add, exp_logCard,
        @Nat.card_eq_fintype_card K, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => logCard_le_iff_le_exp.mp (hb k)
  · rintro x i' ⟨k', m'⟩ ⟨j', z'⟩ i ⟨k, m⟩ ⟨j, z⟩
    rw [h, hu, Fintype.sum_sigma, Fintype.sum_eq_single k]
    · by_cases hk : k' = k
      · by_cases hj : j' = j
        · simp [hk, hj]
        · simp [hj]
      · simp [hk]
    · intro a ha
      simp [ha]
theorem shift {read : I → R} [Fintype K] [Nonempty K] [DecidableEq I] [DecidableEq M]
    {g : X → Matrix (I × (K × M) × Z) (I × (K × M) × Z) ℂ}
    (v : Matrix (K × Z) (K × Z) ℂ)
    (h : ∀ x i' k' m' z' i k m z,
      g x (i', (k', m'), z') (i, (k, m), z) =
        if i' = i ∧ m' = m then v (k', z') (k, z) else 0) :
    Ported (fun _ => ()) (fun _ => read) (2 * logCard K) g := by
  refine ⟨K × K, inferInstance, inferInstance, by rw [logCard_prod, two_mul],
    fun p _ _ => Matrix.of fun m' m =>
      if p = (m'.1, m.1) ∧ m'.2 = m.2 then 1 else 0,
    fun p => Matrix.of fun z' z => v (p.1, z') (p.2, z), ?_⟩
  rintro x i' ⟨k', m'⟩ z' i ⟨k, m⟩ z
  rw [h, Fintype.sum_eq_single (k', k)]
  · by_cases hm : m' = m <;> simp [hm]
  · intro p hp
    simp [hp]
end OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
end
end
end

-- Exponential.Instructions.Defs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open MatrixApprox
section
variable {S : Type*} [Fintype S] [d : DecidableEq S]
public def flat (β : ℂ) (w : S → ℕ) (l : ℕ) : Coord S S ℂ where
  mat := Matrix.diagonal fun i => (Complex.exp β ^ l) ^ w i
  inv := Matrix.diagonal fun i => ((Complex.exp β ^ l) ^ w i)⁻¹
  mat_inv := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
  inv_mat := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
end
variable {B : Probe.Board}
public def colPhase (κ : (ZMod B.n)ˣ) (i : B.Island) (c : B.Col)
    (x : B.Arg i) (r : B.Reads i) : ℂ :=
  ZMod.stdAddChar
    (κ.val * ∑ a : B.Row, ∑ j : B.I i, ((x (a,c) j).val : ZMod B.n) * r (a,c) j)
public structure Columns (B : Probe.Board) where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [neS : Nonempty S]
  wt : S → ℕ
  raw : (i : B.Island) → B.Slot → B.Col → B.Arg i → Matrix S S qbar
  Aux : Type
  Spine : Type
  [finAux : Fintype Aux]
  [finSpine : Fintype Spine]
  [decAux : DecidableEq Aux]
  [decSpine : DecidableEq Spine]
  [neAux : Nonempty Aux]
  [neSpine : Nonempty Spine]
namespace Columns
public noncomputable instance _inst_4d69_finS_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finS
public noncomputable instance _inst_4d69_decS_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decS
public noncomputable instance _inst_4d69_neS_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neS
public noncomputable instance _inst_4d69_finAux_4 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finAux
public noncomputable instance _inst_4d69_finSpine_5 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finSpine
public noncomputable instance _inst_4d69_decAux_6 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decAux
public noncomputable instance _inst_4d69_decSpine_7 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decSpine
public noncomputable instance _inst_4d69_neAux_8 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neAux
public noncomputable instance _inst_4d69_neSpine_9 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neSpine
variable (C : Columns B)
public abbrev Labels := B.Sig × C.Aux × C.Spine
public abbrev Basis := Coord C.Labels C.S ℂ
public def gauge (β : ℂ) (G : C.Basis) (l : ℕ) : C.Basis :=
  G.comp (flat β C.wt l)
public def express (β : ℂ) (G : C.Basis) (i : B.Island) (k : B.Slot)
    (A : Matrix C.S C.S ℂ) : Matrix C.Labels C.Labels ℂ :=
  let g := C.gauge β G (B.pos i k)
  g.change g A
public def ideal (pad : B.Pad) (κ : (ZMod B.n)ˣ) (i : B.Island) (k : B.Slot)
    (c : B.Col) (x : B.Arg i) : Matrix C.Labels C.Labels ℂ :=
  Matrix.diagonal (fun z => colPhase κ i c x (B.reads pad i k z.1))
public def rankBudget : ℝ := Fintype.card C.S / (B.b : ℝ)^600
public def Reference (β : qbar) (D : ℝ) : Prop :=
  ∃ (pad : B.Pad) (κ : (ZMod B.n)ˣ) (G : C.Basis),
    B.Reference pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c x, Near C.rankBudget (-(D ^ (0.99 : ℝ)))
      (C.express β G i k ((C.raw i k c x).map (fun a => (a : ℂ))))
      (C.ideal pad κ i k c x)
public def Saving (β : qbar) (D : ℝ) (σ : GQ) : Prop :=
  σ β = β ∧
  (∀ i k c x, MatSmall (D / (B.b : ℝ)^600)
    ((C.raw i k c x).map (fun a => (σ a : ℂ)))) ∧
  ∃ (pad : B.Pad) (G : C.Basis),
    B.Masked pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c, ∃ clean : B.Arg i → Matrix C.Labels C.Labels ℂ,
      Braid.Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
      ∀ x, Near C.rankBudget (-((B.b : ℝ)^1000 * D))
        (C.express β G i k ((C.raw i k c x).map (fun a => (σ a : ℂ))))
        (clean x)
public structure Valid (β : qbar) (wtMax : ℕ) (D : ℝ) : Prop where
  wt_le : ∀ j, C.wt j ≤ wtMax
  size : logCard C.S ≤ D ^ (0.00001 : ℝ)
  aux_size : logCard C.Aux ≤ B.r * (B.b : ℝ)^200
  height : ∀ i k c, Arith.affineHeight
    (fun z : B.Arg i × C.S × C.S => C.raw i k c z.1 z.2.1 z.2.2) ≤ D / (B.b : ℝ)^600
  reference : C.Reference β D
  saving : Arith.Often (1 / (B.s : ℝ)) (C.Saving β D)
end Columns
open Filter
public def NoColumn : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Probe.Board, s = B.s → B.Valid →
    ∀ (β : qbar) (wtMax : ℕ), ∀ᶠ D : ℝ in atTop, ∀ C : Columns B,
      ¬ C.Valid β wtMax D
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- MatrixApprox.DFT
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
variable (G : Type*) [Fintype G] [AddCommGroup G]
public def dft : Coord (AddChar G ℂ) G ℂ where
  mat := .of fun ξ x => ξ x
  inv := .of fun x ξ => ξ (-x) / card G
  mat_inv := by
    intro
    ext ξ η
    simp only [mul_apply, of_apply, one_apply, ← mul_div_assoc, ← Finset.sum_div,
      ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero, ite_div, card_ne_zero]
  inv_mat := by
    intro
    ext x y
    simp only [mul_apply, of_apply, one_apply, div_mul_eq_mul_div, ← Finset.sum_div,
      ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero, ite_div, card_ne_zero]
theorem dft_mat_apply (ξ x) : (dft G).mat ξ x = ξ x := rfl
theorem dft_inv_apply (x : G) (ξ : AddChar G ℂ) :
    (dft G).inv x ξ = ξ (-x) / card G := rfl
theorem dft_small : (dft G).Small 0 :=
  ⟨fun ξ x => by simp [dft_mat_apply],
   fun x ξ => by
      rw [dft_inv_apply, norm_div, AddChar.norm_apply, Complex.norm_natCast, Real.exp_zero]
      exact one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast (card_pos (α := G))) |>.trans (by simp)⟩
variable {G}
theorem dft_change_add [DecidableEq (AddChar G ℂ)] (u : G) :
    (dft G).change (dft G) (basisMap ℂ (· + u)) = diagonal (fun ξ => ξ u) := by
  rw [Coord.change_eq_iff_comm, mul_basisMap]
  ext ξ x
  simp [dft_mat_apply, AddChar.map_add_eq_mul, mul_comm]
theorem dft_change_diagonal [DecidableEq G] (χ : AddChar G ℂ) :
    (dft G).change (dft G) (diagonal (fun x => χ x)) = basisMap ℂ (· - χ) := by
  rw [Coord.change_eq_iff_comm]
  let e := Equiv.addRight χ
  have he : (· - χ) = (e.symm : AddChar G ℂ → _) := funext fun _ => sub_eq_add_neg _ _
  rw [he, basisMap_mul]
  ext ξ x
  simp [dft_mat_apply, e, AddChar.add_apply]
variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (AddChar G ℂ)]
theorem dft_change_idle_weight [DecidableEq G] (u : G) (w : I → ℂ) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F
        (basisMap ℂ (fun x : G × I => (x.1 + u, x.2)) * diagonal (fun x => w x.2)) =
      diagonal (fun x => x.1 u * w x.2) := by
  dsimp only
  rw [Coord.change_eq_iff_comm, ← Matrix.mul_assoc, mul_basisMap]
  ext ⟨ξ,i⟩ ⟨x,j⟩
  simp [dft_mat_apply, AddChar.map_add_eq_mul, one_apply]
  split_ifs with h
  · subst j; ring
  · ring
theorem dft_change_idle (u : G) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F (basisMap ℂ (fun x : G × I => (x.1 + u, x.2))) =
      diagonal (fun x => x.1 u) := by
  classical
  simpa using dft_change_idle_weight u (fun _ : I => 1)
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- Exponential.Readout.Defs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe MatrixApprox
open Arith
public abbrev Slots (B : Board) (Aux : Type) :=
  (B.Ia → ZMod B.n) × (B.Ib → ZMod B.n) × Aux
section
variable (B : Board) (a : ZMod B.n → ℂ) (D : ℝ) {S : Type} [Fintype S]
public def Reference (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  let r := (B.s : ℝ)^(-2000000 : ℤ) * Nat.card S
  let h := -(D ^ (0.9 : ℝ))
  ∃ (Aux : Type) (_ : Fintype Aux) (_ : DecidableEq Aux)
      (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ),
    (∀ x, Near r h (g₁.change g₀ (ga x))
      (Matrix.diagonal (fun i => ∏ j, a (i.1 j) ^ (x j).val))) ∧
    (∀ y, Near r h (g₂.change g₁ (gb y))
      (Matrix.diagonal (fun i => ∏ j, a (i.2.1 j) ^ (y j).val)))
public def Save (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  (∀ x, MatSmall ((B.s : ℝ)^200 * D) (ga x)) ∧
  (∀ y, MatSmall ((B.s : ℝ)^200 * D) (gb y)) ∧
  Braid.CleanNear B.s B.n B.payloadA B.N
    ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card S) (-((B.s : ℝ)^2000000 * D)) ga gb
end
open Filter
public def NoApprox : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ a : ZMod B.n → ℂ, Function.Injective a → (∀ z, ‖a z‖ = 1) →
    ∀ᶠ D : ℝ in atTop, ∀ (S : Type) [Fintype S] [Nonempty S],
      logCard S ≤ D ^ (0.0001 : ℝ) →
      ∀ (A : B.RailA → Matrix S S qbar) (C : B.RailB → Matrix S S qbar),
      affineHeight (fun i : B.RailA × S × S => A i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      affineHeight (fun i : B.RailB × S × S => C i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      Reference B a D (fun x => (A x).map (↑)) (fun y => (C y).map (↑)) →
      ¬ Often (1 / B.s) (fun σ => Save B D
        (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ))))
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- Shared.PolyAction.Triangular
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
section shift
variable [DecidableEq σ]
lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]
lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl
lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]
lemma affMat_shift_apply (b : σ → R) (m n : Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val : R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..
@[simp] lemma affMat_shift_diag (b : σ → R) (m : Mon σ d) :
    affMat d 1 b m m = 1 := by
  simp [affMat_shift_apply]
lemma affMat_shift_eq_zero (b : σ → R) {m n : Mon σ d} (h : ¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0 := by
  rw [affMat_shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]
lemma affMat_shift_of_degree_le (b : σ → R) {m n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z, hz⟩ := exists_add_of_le hn
  rw [hz, map_add] at h
  have hz0 := (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0, add_zero] at hz
  exact hmn (Mon.ext hz)
end shift
variable [Fintype τ]
lemma affMat_of_degree_le (M : Matrix τ σ R) (b : τ → R) {m : Mon τ d} {n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n := by
  classical
  have hmul := affMat_mul d 1 b M 0
  rw [Matrix.one_mul, Matrix.mulVec_zero, zero_add] at hmul
  rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [affMat_shift_diag, one_mul]
  · intro k _ hkm
    by_cases hk : affMat d M 0 k n = 0
    · rw [hk, mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)), if_neg (Ne.symm hkm),
      zero_mul]
  simp
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- Exponential.Braid.View
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
variable {X Y Z : Type}
public structure View (X : Type) where
  ok : X → Prop
  rel : Plane → X → X → Prop
namespace View
variable {V W U : View X} {s t : Plane}
public def original (L : Layout Plane X) : View X := ⟨fun _ => True, L.rel⟩
public def Has (V : View X) (s : Plane) (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, V.ok x → V.ok y → V.rel s x y → f x = f y
public structure More (W V : View X) : Prop where
  ok ⦃x⦄ : W.ok x → V.ok x
  rel ⦃s x y⦄ : W.rel s x y → V.rel s x y
theorem More.refl (V : View X) : V.More V :=
  ⟨fun _ => id, fun _ _ _ => id⟩
theorem More.trans (w : W.More V) (v : V.More U) : W.More U :=
  ⟨fun _ h => v.ok (w.ok h), fun _ _ _ h => v.rel (w.rel h)⟩
variable {f : X → Y} {g : X → Z}
theorem Has.more (hf : V.Has s f) (w : W.More V) : W.Has s f :=
  fun _ _ hx hy h => hf (w.ok hx) (w.ok hy) (w.rel h)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)
theorem Has.map (hf : V.Has s f) (a : Y → Z) : V.Has s (fun x => a (f x)) :=
  fun _ _ hx hy h => congrArg a (hf hx hy h)
theorem Has.fst {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).1) :=
  hf.map _
theorem Has.snd {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).2) :=
  hf.map _
theorem Has.congr (hf : V.Has s f) {g : X → Y} (h : ∀ x, V.ok x → f x = g x) :
    V.Has s g :=
  fun _ _ hx hy e => (h _ hx).symm.trans ((hf hx hy e).trans (h _ hy))
public def add (V : View X) (M : Layout Plane Y) : View (X × Y) :=
  ⟨fun z => V.ok z.1, fun s x y => V.rel s x.1 y.1 ∧ M.rel s x.2 y.2⟩
theorem Has.up (hf : V.Has s f) {M : Layout Plane Z} :
    (V.add M).Has s (fun x => f x.1) :=
  fun _ _ hx hy h => hf hx hy h.1
theorem has_of_at (V : View X) {M : Layout Plane Y} {a : Y → Z} (ha : M.At s a) :
    (V.add M).Has s (fun x => a x.2) :=
  fun _ _ _ _ h => ha _ _ h.2
theorem has_snd (V : View X) (s : Plane) (Y : Type) :
    (V.add (Layout.atom s Y)).Has s Prod.snd :=
  fun _ _ _ _ h => h.2 rfl
public def assuming (V : View X) (p : X → Prop) : View X :=
  ⟨fun x => V.ok x ∧ p x, V.rel⟩
theorem assuming_more (V : View X) (p : X → Prop) : (V.assuming p).More V :=
  ⟨fun _ h => h.1, fun _ _ _ => id⟩
public def plus (V : View X) (M : Layout Plane Y) (f : X → Y) : View X where
  ok := V.ok
  rel s x y := V.rel s x y ∧ M.rel s (f x) (f y)
theorem plus_more (V : View X) (M : Layout Plane Y) (f : X → Y) :
    (V.plus M f).More V :=
  ⟨fun _ => id, fun _ _ _ h => h.1⟩
theorem plus_has (V : View X) (s : Plane) (f : X → Y) :
    (V.plus (Layout.atom s Y) f).Has s f :=
  fun _ _ _ _ h => h.2 rfl
public structure Model (V : View X) (L : Layout Plane Y) (G : Y → ℂ) (k : Y → X) : Prop where
  ok ⦃y⦄ : G y ≠ 0 → V.ok (k y)
  rel ⦃s x y⦄ : G x ≠ 0 → G y ≠ 0 → L.rel s x y → V.rel s (k x) (k y)
end View
public structure Bill (V : View X) (F : X → ℂ) (p : ℝ) : Prop where
  bound : ∀ ⦃Y⦄ [Finite Y] {L G k} {r : ℝ}, V.Model L G k → TP L G r →
    TP L (fun y : Y => G y * F (k y)) (r + p / Real.log 2)
variable {V W : View X} {F H : X → ℂ} {p q : ℝ}
namespace Bill
theorem mono (h : Bill V F p) (hp : p ≤ q) : Bill V F q := by
  constructor
  intro _ _ _ _ _ _ hk hg
  exact (h.bound hk hg).mono (by gcongr)
theorem congr (h : Bill V F p) (e : ∀ x, V.ok x → F x = H x) : Bill V H p := by
  constructor
  intro _ _ _ G _ _ hk hg
  refine (h.bound hk hg).congr fun y => ?_
  by_cases he : G y = 0
  · rw [he, zero_mul, zero_mul]
  · rw [e _ (hk.ok he)]
theorem pull {U : View Y} (h : Bill V F p) (k : Y → X)
    (ho : ∀ y, U.ok y → V.ok (k y))
    (hr : ∀ s x y, U.ok x → U.ok y → U.rel s x y → V.rel s (k x) (k y)) :
    Bill U (fun y => F (k y)) p := by
  constructor
  intro _ _ _ _ u _ hu hg
  exact h.bound (k := k ∘ u) ⟨fun _ e => ho _ (hu.ok e), fun _ _ _ ex ey e =>
    hr _ _ _ (hu.ok ex) (hu.ok ey) (hu.rel ex ey e)⟩ hg
theorem more (h : Bill V F p) (w : W.More V) : Bill W F p :=
  h.pull id (fun _ h => w.ok h) (fun _ _ _ _ _ h => w.rel h)
theorem constant (V : View X) (a : ℂ) : Bill V (fun _ => a) 0 := by
  constructor
  intro Y _ L _ _ _ _ hg
  rw [zero_div]
  exact hg.mul (TP.const L a)
theorem mul_if (h : Bill V F p) {c : X → Prop} (hc : ∀ x, V.ok x → F x ≠ 0 → c x)
    (h' : Bill (V.assuming c) H q) : Bill V (fun x => F x * H x) (p + q) := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.assuming c).Model L (fun y => G y * F (k y)) k := by
    constructor
    · intro y h
      obtain ⟨hy,hf⟩ := mul_ne_zero_iff.mp h
      exact ⟨hk.ok hy, hc _ (hk.ok hy) hf⟩
    · intro _ _ _ hx hy e
      exact hk.rel (mul_ne_zero_iff.mp hx).1 (mul_ne_zero_iff.mp hy).1 e
  rw [add_div, ← add_assoc]
  exact (h'.bound hm (h.bound hk hg)).congr fun _ => mul_assoc ..
theorem mul (h : Bill V F p) (h' : Bill V H q) : Bill V (fun x => F x * H x) (p + q) :=
  h.mul_if (c := fun _ => True) (by simp) (h'.more (V.assuming_more _))
theorem prod {I : Type*} {s : Finset I} {F : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Bill V (F i) (p i)) :
    Bill V (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact constant _ _
  · rename_i ih
    exact h.1.mul ih
theorem sum [Fintype Y] (M : Layout Plane Y) {F : X → Y → ℂ}
    (h : Bill (V.add M) (fun z => F z.1 z.2) p) :
    Bill V (fun x => ∑ y, F x y) p := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.add M).Model (L.prod M) (fun z => G z.1) (fun z => (k z.1, z.2)) :=
    ⟨fun _ h => hk.ok h, fun _ _ _ hx hy e => ⟨hk.rel hx hy e.1, e.2⟩⟩
  exact (h.bound hm (hg.pull (L.local_fst M))).contract.congr
    fun x => (Finset.mul_sum Finset.univ (F (k x)) (G x)).symm
open scoped Classical
theorem tell [Finite Y] (M : Layout Plane Y) (f : X → Y)
    (h : Bill (V.add M) (fun z => if f z.1 = z.2 then 1 else 0) p)
    (h' : Bill (V.plus M f) F q) :
    Bill V F (p + q) := by
  let := Fintype.ofFinite Y
  refine (sum M (F := fun x y => (if f x = y then 1 else 0) * F x) ?_).congr
    (fun x _ => by simp)
  refine h.mul_if (c := fun z => f z.1 = z.2) (by simp) ?_
  refine h'.pull Prod.fst (fun _ h => h.1) ?_
  intro _ x y hx hy e
  refine ⟨e.1, ?_⟩
  rw [hx.2, hy.2]
  exact e.2
variable {L : Layout Plane X}
private theorem extend (L : Layout Plane X) (M : Layout Plane Y) (c : X → Prop) (f : X → Y)
    (hf : ∀ s x y, c x → c y → L.rel s x y → M.rel s (f x) (f y)) :
    ∃ g, L.Local M g ∧ ∀ x, c x → g x = f x := by
  have (s) (a : L.Leg s) : ∃ y, ∀ x, c x → L.coord s x = a → M.rel s y (f x) := by
    by_cases h : ∃ x, c x ∧ L.coord s x = a
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨f x, fun _ hy e => hf s _ _ hx hy ((L.coord_eq_iff ..).mp e.symm)⟩
    · exact ⟨f a.out, fun _ hy e => (h ⟨_, hy, e⟩).elim⟩
  choose r hr using this
  choose g hg using fun x => M.glue (f x) (fun s => r s (L.coord s x))
  refine ⟨g, ?_, ?_⟩
  · intro s x y e
    apply M.trans (hg x s)
    rw [(L.coord_eq_iff ..).mpr e]
    exact M.symm (hg y s)
  · intro x hx
    exact M.separate fun s => M.trans (hg x s) (hr s _ x hx rfl)
theorem of_tp [Finite X] (h : TP L F (p / Real.log 2)) :
    Bill (View.original L) F p := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g,ha,he⟩ := extend M L (fun y => G y ≠ 0) k (fun _ _ _ hx hy e => hk.rel hx hy e)
  refine (hg.mul (h.pull ha)).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]
theorem tp [Finite X] (h : Bill (View.original L) F p) : TP L F (p / Real.log 2) := by
  have hm : (View.original L).Model L (fun _ => 1) id :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => id⟩
  simpa only [one_mul, id_eq, zero_add] using h.bound hm (TP.const _ _)
theorem of_has {s : Plane} (h : V.Has s F) : Bill V F 0 := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g, ha, he⟩ := extend M (Layout.atom s ℂ) (fun y => G y ≠ 0) (F ∘ k) (by
    rintro _ _ _ hx hy e rfl
    exact h (hk.ok hx) (hk.ok hy) (hk.rel hx hy e))
  rw [zero_div]
  refine (hg.mul ((M.local_atom_iff ..).mp ha).tp).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]; rfl
theorem mul_has (h : Bill V F p) {s : Plane} (g : V.Has s H) :
    Bill V (fun x => F x * H x) p :=
  (h.mul (of_has g)).mono (add_zero _).le
theorem eq [Finite Y] {s t : Plane} {f g : X → Y}
    (hf : V.Has s f) (hg : V.Has t g) :
    Bill V (fun x => if f x = g x then 1 else 0) (dist s t * logCard Y) := by
  have hu : Bill (View.original (Layout.wire s t Y)) (wire Y ℂ) (dist s t * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact tp_wire s t Y
  refine hu.pull (fun x => (f x, g x)) (fun _ _ => trivial) ?_
  intro _ _ _ hx hy e
  constructor
  · rintro rfl
    exact hf hx hy e
  · rintro rfl
    exact hg hx hy e
theorem send [Finite Y] {s : Plane} {f : X → Y}
    (hf : V.Has s f) (t : Plane)
    (k : ∀ W : View X, W.More V → W.Has t f → Bill W F p) :
    Bill V F (dist s t * logCard Y + p) :=
  tell (Layout.atom t Y) f (eq hf.up (V.has_snd t Y))
    (k _ (V.plus_more ..) (V.plus_has ..))
theorem kernel [Finite Y] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → Z → ℂ) :
    Bill V (fun x => H (f x) (g x)) (dist s t * logCard Y) := by
  rw [← add_zero (dist s t * _)]
  exact send hf t fun _ w h => of_has ((h.pair (hg.more w)).map fun z => H z.1 z.2)
theorem factor {I : Type} [Fintype I] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → I → ℂ) (K : Z → I → ℂ) :
    Bill V (fun x => ∑ i, H (f x) i * K (g x) i) (dist s t * logCard I) := by
  refine sum (Layout.atom s I) ?_
  rw [← zero_add (dist s t * _)]
  exact (of_has ((hf.up.pair (V.has_snd s I)).map fun z => H z.1 z.2)).mul
    (kernel (V.has_snd s I) hg.up fun i z => K z i)
theorem check {s : Plane} {c : X → Prop} (hc : V.Has s c)
    (k : ∀ W : View X, W.More V → (∀ x, W.ok x → c x) → Bill W F p) :
    Bill V (fun x => (if c x then 1 else 0) * F x) p :=
  ((of_has (hc.map fun b => if b then 1 else 0)).mul_if (by simp)
    (k _ (V.assuming_more c) (fun _ h => h.2))).mono (zero_add _).le
end Bill
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Readout.Decoder
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe MatrixApprox
public def send {m U : ℕ} {I : Type} (a : I → Fin m) (x : I → Fin U) : I → Fin (U + m) :=
  fun i => ⟨(x i).val + (a i).val, Nat.add_lt_add (x i).isLt (a i).isLt⟩
variable (B : Board)
public abbrev plan (U : Type) [Fintype U] [Nonempty U] : Braid.Shape where
  A := B.PayloadA
  B := B.PayloadB
  U := U
  X := B.RailA
  Y := B.RailB
  R := B.Ia → Fin (B.U + B.m)
  V := B.Ib → Fin (B.U + B.m)
  sendA := send
  sendB := send
theorem plan_valid (hv : B.Valid) (U : Type) [Fintype U] [Nonempty U] :
    (plan B U).Valid B.s B.n := by
  have hs : (1:ℝ) ≤ B.s := by exact_mod_cast NeZero.one_le
  have hU : (0:ℝ) < B.U := Nat.cast_pos.mpr (NeZero.pos _)
  have ret (I : Type) [Finite I] (hI : Nat.card I ≤ Nat.card B.Ia + Nat.card B.Ib) :
      logCard (I → Fin (B.U + B.m)) ≤ logCard (I → Fin B.U) + (B.s : ℝ)^(-30 : ℤ) := by
    rw [← sub_le_iff_le_add', logCard_fun, logCard_fun, ← mul_sub,
      logCard_fin, logCard_fin, Nat.cast_add, ← Real.log_div (by positivity) hU.ne']
    refine le_trans ?_ (hv.m_tiny.trans (zpow_le_zpow_right₀ hs (by decide)))
    rw [mul_div_assoc]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((B.U:ℝ)+B.m)/B.U by positivity)
    rw [add_div, div_self hU.ne', add_sub_cancel_left] at h
    rw [add_div, div_self hU.ne']
    exact mul_le_mul_of_nonneg (by exact_mod_cast hI) h (by positivity) (by positivity)
  refine ⟨?_, hv.log_N, ?_, ?_, ?_⟩
  · exact (pow_le_pow_right₀ hs (by decide : 30 ≤ 100000000)).trans hv.N_s
  · change _ ≤ 10 * B.N
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) hv.N_pos.le)
    simp only [Board.RailA, Board.RailB, Board.N, Board.payloadA, Board.payloadB,
      Board.PayloadA, Board.PayloadB, logCard_fun, logCard_fin, ← add_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.log_U (by positivity)
  · exact ret _ (Nat.le_add_right ..)
  · exact ret _ (Nat.le_add_left ..)
public abbrev Idle (L Aux : Type) := (B.Ia → L) × (B.Ib → L) × Aux
section Labels
variable {B} {L Aux : Type} [Fintype L] [Nonempty L] [Fintype Aux] [Nonempty Aux]
public def encode (e : ZMod B.n ≃ Fin B.m × L) :
    Slots B Aux ≃ (plan B (Idle B L Aux)).Msg where
  toFun s :=
    (fun j => (e (s.1 j)).1, fun j => (e (s.2.1 j)).1,
      fun j => (e (s.1 j)).2, fun j => (e (s.2.1 j)).2, s.2.2)
  invFun o :=
    (fun j => e.symm (o.1 j, o.2.2.1 j),
      fun j => e.symm (o.2.1 j, o.2.2.2.1 j), o.2.2.2.2)
  left_inv := by intro; simp
  right_inv := by intro; simp
end Labels
open Real (exp)
section Block
variable {m U : ℕ} {I : Type} [Fintype I]
public def normCost (k : I → Fin m) : ℝ := ∑ i, ((k i).val:ℝ)^2
public def cross (k : I → Fin m) (x : I → Fin U) : ℝ :=
  ∑ i, 2 * ((k i).val : ℝ) * (x i).val
public def cap (m U : ℕ) : ℝ := (m:ℝ)^2 + 2 * m * U
theorem normCost_nonneg (k : I → Fin m) : 0 ≤ normCost k := by unfold normCost; positivity
theorem costs_le (k : I → Fin m) (x : I → Fin U) :
    normCost k + cross k x ≤ Nat.card I * cap m U := by
  rw [normCost, cross, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ((k i).val:ℝ) ≤ m := by exact_mod_cast (k i).isLt.le
  have : ((x i).val:ℝ) ≤ U := by exact_mod_cast (x i).isLt.le
  unfold cap
  gcongr
public def gap (a k : I → Fin m) : ℝ :=
  ∑ i, (((a i).val : ℝ) - (k i).val)^2
theorem gap_nonneg (a k : I → Fin m) : 0 ≤ gap a k := by unfold gap; positivity
theorem gap_ge {a k : I → Fin m} (h : a ≠ k) : 1 ≤ gap a k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold gap
  apply le_trans _ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hi with h|h
  · have : ((a i).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast (show (a i).val+1 ≤ _ from h)
    nlinarith
  · have : ((k i).val:ℝ)+1 ≤ (a i).val := by exact_mod_cast (show (k i).val+1 ≤ _ from h)
    nlinarith
theorem cost_identity {a k : I → Fin m} {x x' : I → Fin U} (h : send a x = send k x') :
    normCost a + cross k x - (normCost k + cross k x') = gap a k := by
  simp only [normCost, cross, gap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((x i).val:ℝ) + (a i).val = (x' i).val + (k i).val := by
    exact_mod_cast (congrArg Fin.val (congrFun h i))
  linear_combination 2 * ((k i).val:ℝ) * he
omit [Fintype I] in
theorem send_injective (a : I → Fin m) : Function.Injective (send (U := U) a) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h i)))
public def center (t : ℝ) (a : I → Fin m) : ℂ := exp (-t * normCost a)
theorem norm_center (t : ℝ) (a : I → Fin m) :
    ‖center t a‖ = exp (-t * normCost a) :=
  Complex.norm_of_nonneg (Real.exp_pos _).le
end Block
public def totalCap : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cap B.m B.U
section Two
variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}
public def normProfile (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ) : Prop :=
  ∀ o x y, ‖φ o x y‖ = exp (-t * (cross o.1 x + cross o.2.1 y))
public def endpoint (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ)
    (o : (Braid.Shape.Msg (plan B U))) (x : B.RailA) (y : B.RailB) : ℂ :=
  (center t o.1 * center t o.2.1 * φ o x y)⁻¹
variable {φ : (plan B U).Msg → B.RailA → B.RailB → ℂ}
theorem norm_endpoint (h : normProfile t φ) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖endpoint t φ o x y‖ =
      exp (t * (normCost o.1 + cross o.1 x + (normCost o.2.1 + cross o.2.1 y))) := by
  rw [endpoint, norm_inv, norm_mul, norm_mul, norm_center, norm_center, h,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
  congr 1; ring
theorem prefactor_le (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖center t a * center t b * endpoint t φ o x y‖ ≤ exp (t * totalCap B) := by
  rw [norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  refine (add_le_of_nonpos_left (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg a))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg b)))).trans ?_
  rw [totalCap, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (costs_le ..) (costs_le ..)) ht
open scoped Classical in
theorem decoder (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o o' : (Braid.Shape.Msg (plan B U))) x x' y y'
    (hx : send a x = send o'.1 x') (hy : send b y = send o'.2.1 y') :
    ‖center t a * center t b * endpoint t φ o' x' y' *
        (if o = o' then φ o' x y else 0) -
      (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ exp (-t) := by
  by_cases hno : o ≠ o'
  · simpa [hno] using (Real.exp_pos (-t)).le
  push Not at hno
  subst o'
  rw [if_pos rfl]
  split
  · next hall =>
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hall
      rw [endpoint, mul_right_comm, mul_inv_cancel₀, sub_self, norm_zero]
      · exact (Real.exp_pos _).le
      rw [← norm_ne_zero_iff, norm_mul, norm_mul, norm_center, norm_center, h]
      positivity
  · next hn =>
      have hgap : 1 ≤ gap a o.1 + gap b o.2.1 := by
        by_cases ha : a = o.1
        · by_cases hb : b = o.2.1
          · subst a b
            exact False.elim (hn ⟨rfl, send_injective _ hx, send_injective _ hy, rfl, rfl⟩)
          exact (gap_ge hb).trans (le_add_of_nonneg_left (gap_nonneg ..))
        exact (gap_ge ha).trans (le_add_of_nonneg_right (gap_nonneg ..))
      rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h, h,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      rw [← cost_identity hx, ← cost_identity hy] at hgap
      linarith only [mul_le_mul_of_nonneg_left hgap ht]
end Two
section Pair
variable {S W X Y : Type} [Fintype S] [Fintype W] {r h : ℝ}
open Matrix
private theorem repair (gL gR : Coord W S ℂ)
    {A : Matrix S S ℂ} {A₀ : Matrix W W ℂ}
    (hA : Near r h (gL.change gR A) A₀) :
    ∃ A', LowRank r (A' - A) ∧ Near 0 h A₀ (gL.change gR A') := by
  classical
  obtain ⟨Z, e, d⟩ := hA.symm.corrected
  refine ⟨gL.inv * Z * gR.mat, ?_, ?_⟩
  · have h' := (d.mul_left gL.inv).mul_right gR.mat
    rwa [Matrix.mul_sub, Matrix.sub_mul, Coord.change, ← Matrix.mul_assoc gL.inv,
      ← Matrix.mul_assoc gL.inv, gL.inv_mat, Matrix.one_mul,
      Matrix.mul_assoc A, gR.inv_mat, Matrix.mul_one] at h'
  · rw [Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gL.mat_inv, Matrix.one_mul,
      Matrix.mul_assoc, gR.mat_inv, Matrix.mul_one]
    exact e.near
private theorem pair_read
    {ga : X → Matrix S S ℂ} {gb : Y → Matrix S S ℂ}
    {a : X → Matrix W W ℂ} {b : Y → Matrix W W ℂ}
    (hh : h ≤ 0)
    (ha : ∀ x, MatSmall 0 (a x)) (hb : ∀ y, MatSmall 0 (b y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (a x))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (b y)) :
    ∃ (A : X → Matrix S S ℂ) (C : Y → Matrix S S ℂ),
      (∀ x, LowRank r (A x - ga x)) ∧
      (∀ y, LowRank r (C y - gb y)) ∧
      ∀ x y, MatSmall (h + logCard W + 2)
        (g₂.mat * C y * A x * g₀.inv - b y * a x) := by
  classical
  choose A ra ea using fun x => repair _ _ (hga x)
  choose C rc ec using fun y => repair _ _ (hgb y)
  refine ⟨A, C, ra, rc, fun x y => ?_⟩
  have h' := ((ec y).mul (ea x) (hb y) (ha x)).symm
  rw [add_zero, add_zero, zero_add, max_eq_left (show h + h ≤ h by linarith),
    max_self, Coord.change, Coord.change] at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ g₁.inv,
    g₁.inv_mat, Matrix.mul_one] at h'
  rw [logCard_eq_log_fintype_card]
  exact h'.small
end Pair
section Reach
variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}
variable {S W : Type} [Fintype S] [Fintype W] [DecidableEq W] {r h H : ℝ}
open Matrix
private theorem retarget {p : Prop} {d d' : Decidable p} {x : ℂ} {c : ℝ}
    (h : ‖x - @ite ℂ p d 1 0‖ ≤ c) : ‖x - @ite ℂ p d' 1 0‖ ≤ c :=
  Subsingleton.elim d d' ▸ h
omit [Fintype W] in
private theorem diagonal_bound {I : Type} [Fintype I] {k : W → I → Fin B.m}
    (ht : 0 ≤ t) {amp : (I → Fin B.U) → W → ℂ}
    (ha : ∀ x w, ‖amp x w‖ = exp (-t * cross (k w) x))
    (x : I → Fin B.U) : MatSmall 0 (diagonal (amp x)) := by
  apply MatSmall.diagonal
  intro w
  rw [ha, Real.exp_le_exp]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
  unfold cross
  positivity
private theorem reach_aux (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard W + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (e : W ≃ (plan B U).Msg)
    {a : B.RailA → W → ℂ} {b : B.RailB → W → ℂ}
    (ha : ∀ x w, ‖a x w‖ = exp (-t * cross (e w).1 x))
    (hb : ∀ y w, ‖b y w‖ = exp (-t * cross (e w).2.1 y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (diagonal (a x)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (diagonal (b y))) :
    (plan B U).Reach r H ga gb := by
  classical
  obtain ⟨A, C, ra, rc, err⟩ := pair_read hh (diagonal_bound ht ha)
    (diagonal_bound ht hb) _ _ _ hga hgb
  let φ (o : (plan B U).Msg) (x : B.RailA) (y : B.RailB) :=
    b y (e.symm o) * a x (e.symm o)
  have profile : normProfile t φ := by
    intro o x y
    dsimp [φ]
    rw [ norm_mul, ha, hb, Equiv.apply_symm_apply, mul_add, Real.exp_add, mul_comm]
  refine ⟨A, C, ra, rc, center t, center t, endpoint t φ,
    g₀.inv.submatrix id e.symm, g₂.mat.submatrix e.symm id, ?_⟩
  intro o o' x x' y y' k l hx hy
  have herr' := err x y (e.symm o') (e.symm o)
  have entry :
      (diagonal (b y) * diagonal (a x)) (e.symm o') (e.symm o) =
        if o = o' then φ o' x y else 0 := by
    rw [diagonal_mul_diagonal, diagonal_apply]
    split
    · rename_i he
      rw [if_pos (e.symm.injective he).symm]
    · rename_i he
      rw [if_neg (fun hc => he (congrArg _ hc.symm))]
  rw [Matrix.sub_apply, entry] at herr'
  have bound := norm_add_le_exp
    (norm_mul_le_exp (prefactor_le ht profile k l o' x' y') herr')
    (decoder ht profile k l o o' _ _ _ _ hx hy)
  rw [mul_sub, ← add_sub_assoc, sub_add_cancel] at bound
  have hfinal := bound.trans (Real.exp_le_exp.mpr (show _ ≤ H by
    rw [← max_add_add_right]
    exact max_le herr hprec))
  exact retarget hfinal
end Reach
section Final
variable {B} {L Aux S : Type} [Fintype L] [Nonempty L]
  [Fintype Aux] [Nonempty Aux] [DecidableEq Aux] [Fintype S]
open Matrix
theorem reach (e : ZMod B.n ≃ Fin B.m × L)
    {b : ZMod B.n → ℂ} {t h r H : ℝ}
    (hb : ∀ z, ‖b z‖ = exp (-t * (2 * (e z).1.val)))
    (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard (Slots B Aux) + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x))
      (diagonal (fun i => ∏ j, b (i.1 j) ^ (x j).val)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y))
      (diagonal (fun i => ∏ j, b (i.2.1 j) ^ (y j).val))) :
    (plan B (Idle B L Aux)).Reach r H ga gb := by
  refine reach_aux ht hh hprec herr (encode e) ?_ ?_ _ _ _ hga hgb
  all_goals
    intro x w
    rw [norm_prod, cross, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, hb, ← Real.exp_nat_mul, mul_comm, mul_assoc]
    rfl
end Final
open Grid
variable {ι : Type}
theorem exists_tame [Finite ι] {a : ι → ℂ}
    (hi : Function.Injective a) (ha : ∀ z, ‖a z‖ = 1) : ∃ h, Tame h a := by
  obtain ⟨h, hh⟩ := (Set.finite_range (fun p : ι × ι => -Real.log ‖a p.1 - a p.2‖)).bddAbove
  refine ⟨max h 0, le_max_right _ _, fun z => ?_, fun z z' hne => ?_⟩
  · rw [ha]
    exact Real.one_le_exp (le_max_right _ _)
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hne))
    rw [← Real.le_log_iff_exp_le hp]
    exact neg_le.mpr ((hh (Set.mem_range_self (z, z'))).trans (le_max_left _ _))
private theorem sep_radial {r s : ℝ} {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖x - y‖ ≤ exp 1 * ‖r * x - s * y‖ := by
  have hr' := Complex.norm_of_nonneg hr
  have hs' := Complex.norm_of_nonneg hs
  rw [← hr', ← norm_mul, mul_sub]
  rw [hr']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s * y) _).trans ?_
  have hh := abs_norm_sub_norm_le ((r:ℂ) * x) (s * y)
  rw [norm_mul, norm_mul, hr', hs', hx, hy, mul_one, mul_one] at hh
  rw [← sub_mul, norm_mul, hy, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact (add_le_add_right hh _).trans (by
    rw [← two_mul]
    gcongr
    exact (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1))
theorem choose_nodes {a : ι → ℂ} {h t : ℝ} {m : ℕ}
    (ha : ∀ z, ‖a z‖ = 1) (htm : Tame h a) (ht : 0 ≤ t) (k : ι → Fin m) :
    ∃ b : ι → ℂ, Tame (h + 1 + t * (2 * m)) b ∧
      ∀ z, ‖b z‖ = exp (-t * (2 * (k z).val)) := by
  let e z := -t * (2 * (k z).val)
  let b z := (exp (e z) : ℂ) * a z
  have hb z : ‖b z‖ = exp (e z) := by
    dsimp [b]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ha, mul_one]
  have hh := htm.nonneg
  refine ⟨b, ⟨by positivity, fun z => ?_, fun z z' hne => ?_⟩, hb⟩
  · rw [hb, Real.exp_le_exp]
    refine le_trans (b := 0) ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
  · rw [← mul_le_mul_iff_right₀ (Real.exp_pos 1)]
    refine le_trans ?_ (sep_radial (ha z) (ha z') (Real.exp_pos (e z)).le
      (Real.exp_pos (e z')).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (htm.sep _ _ hne) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp [e]
    have : ((k z).val:ℝ) ≤ m := by exact_mod_cast (k z).isLt.le
    linarith only [mul_le_mul_of_nonneg_left this ht]
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- Exponential.Lift.Completion
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open PolyAction MvPolynomial Matrix
public structure Book where
  σ : Type
  τ : Type
  [finY : Fintype σ]
  [finZ : Fintype τ]
  [decY : DecidableEq σ]
  [decZ : DecidableEq τ]
  d : ℕ
  m : ℕ
  [pos : NeZero m]
namespace Book
public noncomputable instance _inst_25ef_finY_1 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → Fintype.{0} self.σ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.finY
public noncomputable instance _inst_25ef_finZ_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → Fintype.{0} self.τ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.finZ
public noncomputable instance _inst_25ef_decY_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → DecidableEq.{1} self.σ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.decY
public noncomputable instance _inst_25ef_decZ_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → DecidableEq.{1} self.τ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.decZ
public noncomputable instance _inst_25ef_pos_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.pos
variable (b : Book)
public abbrev Lower := Mon b.σ b.d
public abbrev Pages := b.τ → Fin b.m
public abbrev Leaf := b.Lower × b.Pages
public def powers (p : b.Leaf) : b.σ ⊕ b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1.val fun i => (p.2 i).val)
public def wt (z : b.Pages) := ∑ i, (z i).val
@[simp] lemma powers_inl (p : b.Leaf) (i) : b.powers p (.inl i) = p.1.val i := rfl
@[simp] lemma powers_inr (p : b.Leaf) (i) : b.powers p (.inr i) = (p.2 i).val := rfl
lemma powers_injective : Function.Injective b.powers := by
  intro p q h
  refine Prod.ext (Mon.ext (Finsupp.ext fun i => ?_)) (funext fun i => Fin.ext ?_)
  · rw [← powers_inl, ← powers_inl, h]
  · rw [← powers_inr, ← powers_inr, h]
lemma degree_powers (p : b.Leaf) :
    (b.powers p).degree = p.1.val.degree + b.wt p.2 := by
  simp [Finsupp.degree_eq_sum, wt, Fintype.sum_sum_type]
lemma powers_surj (a : b.σ ⊕ b.τ →₀ ℕ) (ha : a.degree ≤ b.d)
    (hm : ∀ i, a (.inr i) < b.m) : a ∈ Set.range b.powers := by
  let a' : b.σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a (.inl i)
  have hae : a'.degree ≤ b.d := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at ha
    exact le_trans (Nat.le_add_right ..) ha
  exact ⟨(⟨a', hae⟩, fun i => ⟨_, hm i⟩), Finsupp.ext fun i => by cases i <;> rfl⟩
public abbrev Good (p : b.Leaf) := (b.powers p).degree ≤ b.d
public def weight (p : b.Leaf) := if b.Good p then b.wt p.2 else 0
section Operations
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (A : Matrix b.σ b.σ R) (ℓ : Matrix b.τ b.σ R)
  (t : R) (u : b.σ → R) (v : b.τ → R)
public def lin : Matrix (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) R :=
  fromBlocks A 0 ℓ (t • 1)
public def raw : Matrix b.Leaf b.Leaf R :=
  subMat b.powers b.powers (affine (b.lin A ℓ t) (Sum.elim u v))
public def act : Matrix b.Leaf b.Leaf R :=
  .of fun p q => if b.Good p then b.raw A ℓ t u v p q else (1 : Matrix _ _ R) p q
lemma support {p : b.Leaf} (hp : b.Good p) :
    ∀ n ∈ (monoEval (b.powers p) (affine (b.lin A ℓ t) (Sum.elim u v))).support,
      n.degree ≤ b.d ∧ n ∈ Set.range b.powers := by
  intro n hn
  let r (a c : b.σ ⊕ b.τ →₀ ℕ) :=
    c.degree ≤ a.degree ∧ ∀ i, c (.inr i) ≤ a (.inr i)
  have h : r (b.powers p) n := by
    refine mem_support_monoEval_affine_rel r (by simp [r]) ?_ ?_ (by simp [r]) hn
    · rintro a a' c c' ⟨ha, hc⟩ ⟨ha', hc'⟩
      exact ⟨by simpa using add_le_add ha ha', fun i => add_le_add (hc i) (hc' i)⟩
    · refine fun i j hij => ⟨by simp, ?_⟩
      cases j with
      | inl => simp [Finsupp.single_apply]
      | inr j =>
        have : i = Sum.inr j := by
          cases i <;> contrapose! hij <;> simp_all [lin, one_apply]
        simp [this]
  have hd := h.1.trans hp
  exact ⟨hd, b.powers_surj _ hd fun i =>
    (h.2 i).trans_lt (by rw [powers_inr]; exact (p.2 i).isLt)⟩
lemma act_good {p : b.Leaf} (hp : b.Good p) (q) :
    b.act A ℓ t u v p q = b.raw A ℓ t u v p q := if_pos hp
lemma act_bad {p : b.Leaf} (hp : ¬ b.Good p) (q) :
    b.act A ℓ t u v p q = (1 : Matrix _ _ R) p q := if_neg hp
section Comp
variable (A' : Matrix b.σ b.σ R) (ℓ' : Matrix b.τ b.σ R)
  (t' : R) (u' : b.σ → R) (v' : b.τ → R)
lemma lin_mul :
    b.lin A ℓ t * b.lin A' ℓ' t' =
    b.lin (A * A') (ℓ * A' + t • ℓ') (t * t') := by
  simp [lin, fromBlocks_multiply, smul_smul]
  rw [mul_comm t]
lemma lin_comp :
    b.lin A ℓ t *ᵥ Sum.elim u' v' + Sum.elim u v =
    Sum.elim (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  funext i
  cases i <;> simp [lin, fromBlocks_mulVec, Function.comp_def, smul_mulVec]
lemma raw_mul {p : b.Leaf} (hp : b.Good p) (q) :
    (b.raw A ℓ t u v * b.raw A' ℓ' t' u' v') p q =
    b.raw (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) p q := by
  unfold raw
  rw [subMat_mul_apply_of_support b.powers_injective
    (fun n hn => (b.support _ _ _ _ _ hp n hn).2)]
  simp_rw [bind₁_affine_affine, lin_mul, lin_comp]
lemma act_mul :
    b.act A ℓ t u v * b.act A' ℓ' t' u' v' =
    b.act (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  ext p q
  by_cases hp : b.Good p
  · rw [act_good _ _ _ _ _ _ hp, ← raw_mul _ _ _ _ _ _ _ _ _ _ _ hp, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_good _ _ _ _ _ _ hp]
    by_cases hk : b.raw A ℓ t u v p k = 0
    · simp [hk]
    rw [act_good _ _ _ _ _ _ (show b.Good k from
      (b.support A ℓ t u v hp _ (mem_support_iff.mpr hk)).1)]
  · rw [mul_apply]
    simp [b.act_bad _ _ _ _ _ hp, one_apply]
end Comp
lemma lin_one : b.lin (1 : Matrix _ _ R) 0 1 = 1 := by
  simp [lin]
lemma act_one : b.act (1 : Matrix _ _ R) 0 1 0 0 = 1 := by
  have he : Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 := funext fun i => by cases i <;> rfl
  ext p q
  simp [act, raw, he, lin_one, subMat_X _ b.powers_injective]
lemma map_lin (φ : R →+* S) :
    (b.lin A ℓ t).map φ = b.lin (A.map φ) (ℓ.map φ) (φ t) := by
  ext i j
  cases i <;> cases j <;> simp [lin, one_apply]
  split_ifs <;> simp
lemma map_raw (φ : R →+* S) :
    (b.raw A ℓ t u v).map φ =
    b.raw (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  have he : φ ∘ Sum.elim u v = Sum.elim (φ ∘ u) (φ ∘ v) :=
    funext fun i => by cases i <;> rfl
  simp_rw [raw, map_subMat, map_affine, map_lin, he]
lemma map_act (φ : R →+* S) :
    (b.act A ℓ t u v).map φ =
    b.act (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  ext p q
  simp only [act, Matrix.map_apply, of_apply]
  split_ifs
  · exact congrFun (congrFun (b.map_raw A ℓ t u v φ) p) q
  · simp [one_apply]
public def H := b.act A 0 1 0 0
public def X := b.act 1 ℓ 1 0 0
public def Y := b.act 1 0 1 u 0
public def Z := b.act 1 0 1 0 v
public def scale := b.act 1 0 t 0 0
@[simp] lemma H_one : b.H (1 : Matrix b.σ b.σ R) = 1 :=
  b.act_one
lemma H_mul (A' : Matrix b.σ b.σ R) :
    b.H A * b.H A' = b.H (A * A') := by
  simp [H, act_mul]
lemma map_H (φ : R →+* S) :
    (b.H A).map φ = b.H (A.map φ) := by
  simp [H, map_act, Function.comp_def]
  rfl
@[simp] lemma X_zero : b.X (0 : Matrix b.τ b.σ R) = 1 :=
  b.act_one
lemma X_mul (ℓ' : Matrix b.τ b.σ R) :
    b.X ℓ * b.X ℓ' = b.X (ℓ + ℓ') := by
  simp [X, act_mul]
lemma map_X (φ : R →+* S) :
    (b.X ℓ).map φ = b.X (ℓ.map φ) := by
  simp [X, map_act, Function.comp_def]
  rfl
@[simp] lemma Y_zero : b.Y (0 : b.σ → R) = 1 :=
  b.act_one
lemma Y_mul (u' : b.σ → R) :
    b.Y u * b.Y u' = b.Y (u + u') := by
  simp [Y, act_mul, add_comm]
lemma map_Y (φ : R →+* S) :
    (b.Y u).map φ = b.Y (φ ∘ u) := by
  simp [Y, map_act, Function.comp_def]
  rfl
@[simp] lemma Z_zero : b.Z (0 : b.τ → R) = 1 :=
  b.act_one
lemma Z_mul (v' : b.τ → R) :
    b.Z v * b.Z v' = b.Z (v + v') := by
  simp [Z, act_mul, add_comm]
lemma map_Z (φ : R →+* S) :
    (b.Z v).map φ = b.Z (φ ∘ v) := by
  simp [Z, map_act, Function.comp_def]
  rfl
@[simp] lemma scale_one : b.scale (1 : R) = 1 :=
  b.act_one
lemma scale_mul (t' : R) :
    b.scale t * b.scale t' = b.scale (t * t') := by
  simp [scale, act_mul]
lemma map_scale (φ : R →+* S) :
    (b.scale t).map φ = b.scale (φ t) := by
  simp [scale, map_act, Function.comp_def]
  rfl
lemma X_H : b.X ℓ * b.H A = b.H A * b.X (ℓ * A) := by
  simp [X, H, act_mul]
lemma H_Y : b.H A * b.Y u = b.Y (A *ᵥ u) * b.H A := by
  simp [Y, H, act_mul]
lemma X_Y :
    b.X ℓ * b.Y u = b.Y u * b.X ℓ * b.Z (ℓ *ᵥ u) := by
  simp [X, Y, Z, act_mul]
lemma Z_X : b.Z v * b.X ℓ = b.X ℓ * b.Z v := by
  simp [Z, X, act_mul]
lemma Z_Y : b.Z v * b.Y u = b.Y u * b.Z v := by
  simp [Z, Y, act_mul]
lemma Z_H : b.Z v * b.H A = b.H A * b.Z v := by
  simp [Z, H, act_mul]
lemma scale_X : b.scale t * b.X ℓ = b.X (t • ℓ) * b.scale t := by
  simp [scale, X, act_mul]
lemma scale_Y : b.scale t * b.Y u = b.Y u * b.scale t := by
  simp [scale, Y, act_mul]
lemma scale_H : b.scale t * b.H A = b.H A * b.scale t := by
  simp [scale, H, act_mul]
lemma scale_Z : b.scale t * b.Z v = b.Z (t • v) * b.scale t := by
  simp [scale, Z, act_mul]
lemma scale_eq : b.scale t = diagonal fun p => t ^ b.weight p := by
  ext p q
  rw [scale, diagonal_apply]
  by_cases hp : b.Good p
  · have hl : b.lin 1 0 t = diagonal (Sum.elim (fun _ => 1) fun _ => t) := by
      ext i j
      cases i <;> cases j <;> simp [lin, diagonal_apply, one_apply]
    rw [b.act_good _ _ _ _ _ hp, raw, subMat_apply, hl,
        show Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 by ext i; cases i <;> rfl,
        monoEval_affine_diagonal, coeff_monomial_apply, weight, if_pos hp]
    simp [b.powers_injective.eq_iff, monoEval_prod, Fintype.prod_sum_type,
      Finset.prod_pow_eq_pow_sum, wt]
  · rw [b.act_bad _ _ _ _ _ hp, weight, if_neg hp, pow_zero, one_apply]
lemma Z_good {p : b.Leaf} (hp : b.Good p) (q : b.Leaf) :
    b.Z v p q = (1 : Matrix _ _ R) p.1 q.1 *
      ∏ i, (((p.2 i).val.choose (q.2 i).val : R) *
        v i ^ ((p.2 i).val - (q.2 i).val)) := by
  have h :=
    coeff_monoEval_affine_shift_prod (0 : b.σ → R) p.1.val q.1.val
  change affMat b.d 1 0 p.1 q.1 = _ at h
  rw [affMat_one] at h
  rw [Z, b.act_good _ _ _ _ _ hp, raw, subMat_apply, lin_one,
    coeff_monoEval_affine_shift_prod, Fintype.prod_sum_type, h]
  rfl
end Operations
section Complexity
lemma totalDegree_H_le {R I : Type*} [CommSemiring R] {r : ℕ}
    {A : Matrix b.σ b.σ (MvPolynomial I R)} (hA : ∀ i j, (A i j).totalDegree ≤ r) (p q) :
    (b.H A p q).totalDegree ≤ b.d * r := by
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (totalDegree_subMat_le _ _ (d := r) (fun i => ?_) _ _).trans
      (Nat.mul_le_mul_right _ hp)
    refine coeff_affine_prop (fun p => totalDegree p ≤ r) (by simp) (fun j => ?_)
      (by cases i <;> simp)
    cases i <;> cases j <;> simp [lin, hA, one_apply]
    split_ifs <;> simp
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp
lemma norm_H_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {r : ℝ} (hr : 1 ≤ r)
    {A : Matrix b.σ b.σ R} (hA : ∀ i j, ‖A i j‖ ≤ r) (p q) :
    ‖b.H A p q‖ ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) ^ b.d := by
  have hr0 := zero_le_one.trans hr
  have hbase : 1 ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hr
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (norm_subMat_le (zero_le_one.trans hbase)
      (norm_affine_le (fun i j => ?_) (fun i => by cases i <;> simp [hr0])) _ _ _ _).trans
      (pow_le_pow_right₀ hbase hp)
    cases i <;> cases j <;> simp [lin, one_apply, hA, hr0]
    split_ifs <;> simp [hr, hr0]
  · refine le_trans ?_ (one_le_pow₀ hbase)
    rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp
end Complexity
section Waste
open Fintype
lemma wt_le (z : b.Pages) : b.wt z ≤ card b.τ * b.m :=
  (Finset.sum_le_sum (fun i _ => (z i).isLt.le)).trans (by simp)
private lemma shell (d k z : ℕ) (hz : z ≤ d) :
    ((d+k).choose k - (d-z+k).choose k) * d ≤
      z * k * (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d+k.succ).choose k.succ ≤
        (d-z+k.succ).choose k.succ + z * (d+k).choose k := by
      induction z with
      | zero => simp
      | succ z ih =>
        specialize ih (by omega)
        apply ih.trans
        rw [show d-z+k.succ = (d-z.succ+k.succ).succ by omega,
          Nat.choose_succ_succ, Nat.succ_mul]
        have := Nat.choose_le_choose k (show d-z.succ+k.succ ≤ d+k by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc
      _ ≤ (z * (d+k).choose k) * (d+k).succ :=
        Nat.mul_le_mul (Nat.sub_le_iff_le_add'.mpr h) (by omega)
      _ = z * ((d+k).succ * (d+k).choose k) := by ac_rfl
      _ = _ := by
        rw [Nat.succ_eq_add_one, Nat.add_one_mul_choose_eq]
        rw [add_assoc]
        ac_rfl
private lemma lower_count (z : ℕ) (hz : z ≤ b.d) :
    (card b.Lower - card (Mon b.σ (b.d-z))) * b.d ≤
      z * card b.σ * card b.Lower := by
  unfold Lower
  rw [Mon.card, Mon.card]
  exact shell _ _ z hz
lemma bad_count (hz : card b.τ * b.m ≤ b.d) :
    card {p // ¬ b.Good p} * b.d ≤
      (card b.τ * b.m * card b.σ) * card b.Leaf := by
  let z := card b.τ * b.m
  let g (m : Mon b.σ (b.d-z)) : b.Lower := ⟨m.val, m.le.trans (Nat.sub_le ..)⟩
  let f (p : Mon b.σ (b.d-z) × b.Pages) : {p // b.Good p} := ⟨(g p.1, p.2), by
    rw [Good, degree_powers]
    exact (Nat.add_le_add p.1.le (b.wt_le p.2)).trans (Nat.sub_add_cancel hz).le⟩
  have hg : Function.Injective g := fun _ _ e => Mon.ext (congrArg (@Mon.val b.σ b.d) e)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (hg (congrArg (·.val.1) e)) (congrArg (·.val.2) e)
  have h := card_le_of_injective f hf
  rw [card_subtype_compl, card_prod]
  rw [card_prod] at h
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h (card b.Lower * card b.Pages))).trans
  rw [← Nat.sub_mul, mul_right_comm, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (b.lower_count z hz)
public def waste : ℝ := card {p // ¬ b.Good p} / (card b.Leaf : ℝ)
lemma waste_nonneg : 0 ≤ b.waste := by unfold waste; positivity
lemma waste_le (hd : 0 < b.d) (hz : card b.τ * b.m ≤ b.d) :
    b.waste ≤ (card b.τ * b.m * card b.σ : ℝ) / b.d := by
  unfold waste
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr card_pos) (by positivity)]
  exact_mod_cast b.bad_count hz
end Waste
private def pagesPow (z : b.Pages) : b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (z i).val
lemma H_good {R : Type*} [CommSemiring R] (A : Matrix b.σ b.σ R) {p : b.Leaf}
    (hp : b.Good p) (q) :
    b.H A p q = affMat b.d A 0 p.1 q.1 * (1 : Matrix _ _ R) p.2 q.2 := by
  rw [H, b.act_good _ _ _ _ _ hp, raw, subMat_apply]
  let f := affine (b.lin A 0 1) (Sum.elim 0 0)
  let e := sumAlgEquiv R b.σ b.τ
  have hl (i) : e (f (.inl i)) = MvPolynomial.map C (affine A 0 i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e]
  have hr (i) : e (f (.inr i)) = C (MvPolynomial.X i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e, one_apply]
  change coeff (b.powers q) (monoEval (b.powers p) f) = _
  have h :
      e (monoEval (b.powers p) f) = MvPolynomial.map C (monoEval p.1.val (affine A 0)) *
        C (monoEval (b.pagesPow p.2) MvPolynomial.X) := by
    simp only [monoEval_prod, map_mul, map_prod, map_pow, Fintype.prod_sum_type,
      powers_inl, powers_inr, hl, hr]
    rfl
  have hi : Function.Injective b.pagesPow := by
    intro z z' hz
    have hz' := Finsupp.equivFunOnFinite.symm.injective hz
    exact funext fun i => Fin.ext (congrFun hz' i)
  dsimp only [e] at h
  have he : b.powers q = q.1.val.sumElim (b.pagesPow q.2) := by
    ext i
    cases i <;> rfl
  erw [he, ← coeff_coeff_sumAlgEquiv, h, mul_comm, coeff_C_mul_apply, coeff_map_apply,
    mul_comm, coeff_C_mul_apply,
    monoEval_X, coeff_monomial_apply, affMat_apply, one_apply]
  simp [hi.eq_iff]
end Book
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- Shared.Grid.Disk
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Matrix MatrixApprox
open scoped Kronecker
variable {m : ℕ}
public def shift {R : Type*} [CommSemiring R] (m : ℕ) (z : R) :=
  (translateMat m m z)ᵀ
theorem shift_apply {R : Type*} [CommSemiring R] (z : R) (i j : Fin m) :
    shift m z i j = i.val.choose j.val * z ^ (i.val - j.val) :=
  translateMat_apply ..
theorem shift_pow {R : Type*} [CommSemiring R] (z x : R) (i : Fin m) :
    ∑ j, shift m z i j * x ^ j.val = (x + z) ^ i.val := by
  have h := congrFun (congrFun (translateMat_mul (ℓ := m) (show m ≤ m from le_rfl) x z)
    (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin m)) i
  simp only [mul_apply, translateMat_apply, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero] at h
  simpa [shift_apply, mul_comm] using h
public structure Disk (m : ℕ) (Pad Label : Type*) [DecidableEq Pad] [Fintype Label] where
  tag : Label → Pad
  val : Label → ℂ
  card (i : Pad) : Fintype.card {x // tag x = i} = m
  separates {x y} : tag x = tag y → val x = val y → x = y
namespace Disk
variable {Pad Label : Type*} [DecidableEq Pad] [Fintype Label] (D : Disk m Pad Label)
public abbrev Fiber (i : Pad) := {x // D.tag x = i}
public abbrev node (i : Pad) : D.Fiber i → ℂ := D.val ∘ Subtype.val
theorem injective (i : Pad) : Function.Injective (D.node i) :=
  fun x y e => Subtype.ext (D.separates (x.property.trans y.property.symm) e)
public def fiberCoord (i : Pad) : Coord (Fin m) (D.Fiber i) ℂ :=
  (vanderCoord (D.card i) (D.injective i)).transpose
variable [Fintype Pad]
public def coord : Coord (Fin m × Pad) Label ℂ :=
  (Coord.blockDiagonal' D.fiberCoord).reindex
    ((Equiv.sigmaEquivProd Pad _).trans (.prodComm ..))
    (Equiv.sigmaFiberEquiv D.tag)
theorem coord_apply (u : Fin m × Pad) (x : Label) :
    D.coord.mat u x = if u.2 = D.tag x then D.val x ^ u.1.val else 0 := by
  rcases u with ⟨j,i⟩
  change blockDiagonal' (fun i => (D.fiberCoord i).mat) ⟨i,j⟩ ⟨D.tag x, ⟨x, rfl⟩⟩ =
    if i = D.tag x then _ else _
  split_ifs with h
  · subst i
    rw [blockDiagonal'_apply_eq]; rfl
  · rw [blockDiagonal'_apply, dif_neg h]
theorem small {h : ℝ} (ht : ∀ i, Tame h (D.node i)) :
    D.coord.Small (m * (2 * h + 1)) := by
  apply Coord.Small.reindex
  exact Coord.blockDiagonal'_small fun i => ((ht i).small_coord (D.card i)).transpose
theorem action_col (z : ℂ) (A : Matrix Pad Pad ℂ) (x : Label) (u : Fin m × Pad) :
    ((shift m z ⊗ₖ A) * D.coord.mat) u x =
      (D.val x + z) ^ u.1.val * A u.2 (D.tag x) := by
  rw [mul_apply, Fintype.sum_prod_type, ← shift_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [coord_apply]
  ring
theorem rankErr_weight [DecidableEq Label] (z : ℂ)
    (σ : Pad → Pad) (w : Pad → ℂ) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm
        (shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)))
      (basisMap ℂ move * diagonal (w ∘ D.tag)) := by
  have h : RankErr ε ((shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)) * D.coord.mat)
      (D.coord.mat * (basisMap ℂ move * diagonal (w ∘ D.tag))) := by
    refine RankErr.of_cols (fun x => ¬ good x) (fun u x hx => ?_) hle
    have hg := not_not.mp hx
    rw [D.action_col, ← Matrix.mul_assoc, mul_basisMap,
      mul_diagonal, mul_diagonal, basisMap_apply, submatrix_apply, id_eq, D.coord_apply,
      htag x hg, hval x hg]
    split_ifs <;> simp
  have h' := h.mul_left D.coord.inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc D.coord.inv D.coord.mat, Coord.inv_mat,
    Matrix.one_mul] at h'
  exact h'
theorem rankErr (z : ℂ)
    (σ : Pad → Pad) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm (shift m z ⊗ₖ basisMap ℂ σ))
      (basisMap ℂ move) := by
  classical
  have h := D.rankErr_weight z σ (fun _ => 1) move good htag hval hle
  simp only [Function.comp_def, diagonal_one, Matrix.mul_one] at h
  exact h
end Disk
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- Exponential.Readout.Final
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MatrixApprox Matrix
section
variable {K Z : Type*} [Field K] [Fintype Z] [DecidableEq Z] {n : ℕ} {z w : Z → K}
lemma shift_vander (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (k : ℕ) (i j : Fin n) (h : k + j.val < n) :
    let V := vanderCoord hc hz
    V.symm.change V.symm (diagonal fun s => z s ^ k) i j =
      (1 : Matrix (Fin n) (Fin n) K) i ⟨k + j.val, h⟩ := by
  intro V
  rw [← V.inv_mat, Coord.change, Matrix.mul_assoc, Coord.symm_mat,
    Coord.symm_inv, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
  rw [diagonal_mul]
  exact (pow_add (z s) k j.val).symm
theorem rank_deform (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (hw : Function.Injective w) (k : ℕ) :
    let G := (vanderCoord hc hw).comp (vanderCoord hc hz).symm
    LowRank k (G.change G (diagonal fun s => z s ^ k) - diagonal fun s => w s ^ k) := by
  let V := vanderCoord hc hz
  let W := vanderCoord hc hw
  have hr : LowRank k
      (V.symm.change V.symm (diagonal fun s => z s ^ k) -
        W.symm.change W.symm (diagonal fun s => w s ^ k)) := by
    refine (LowRank.of_cols (fun j => n ≤ k + j.val) ?_).mono ?_
    · intro i j h
      rw [Matrix.sub_apply, shift_vander hc hz k i j (lt_of_not_ge h),
        shift_vander hc hw k i j (lt_of_not_ge h), sub_self]
    · rw [Nat.cast_le]
      let f (j : {j : Fin n // n ≤ k + j.val}) : Fin k := ⟨n - (j.1.val + 1), by omega⟩
      have hf : Function.Injective f := by
        intro i j e
        simp [f] at e
        exact Subtype.ext (Fin.ext (by omega))
      simpa using Fintype.card_le_of_injective f hf
  have hr' := hr.change W W
  rw [Coord.change_sub, W.change_symm_change, ← Coord.comp_change] at hr'
  exact hr'
end
section
variable {I X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
public def Move (r h : ℝ) (a b : I → X → ℂ) : Prop :=
  ∃ G : Coord X X ℂ, G.Small h ∧
    ∀ i, LowRank (r * Fintype.card X) (G.change G (diagonal (a i)) - diagonal (b i))
variable {r r' h h' : ℝ} {a b : I → X → ℂ} {a' b' : I → Y → ℂ}
lemma Move.refl (a : I → X → ℂ) : Move 0 0 a a := by
  refine ⟨.refl .., Coord.refl_small, fun _ => ?_⟩
  rw [Coord.refl_change, sub_self, zero_mul]
  exact LowRank.zero
lemma Move.mono (H : Move r h a b) (hr : r ≤ r') (hh : h ≤ h') :
    Move r' h' a b := by
  obtain ⟨G, hg, he⟩ := H
  exact ⟨G, hg.mono hh, fun i => (he i).mono (by gcongr)⟩
lemma Move.prod (H : Move r h a b) (H' : Move r' h' a' b') :
    Move (r + r') (h + h')
      (fun i (p : X × Y) => a i p.1 * a' i p.2)
      (fun i p => b i p.1 * b' i p.2) := by
  obtain ⟨G, hg, he⟩ := H
  obtain ⟨G', hg', he'⟩ := H'
  refine ⟨G.kronecker G', hg.kronecker hg', fun i => ?_⟩
  rw [← diagonal_kronecker_diagonal, ← diagonal_kronecker_diagonal, Coord.kronecker_change]
  refine ((he i).kronecker_sub_kronecker (he' i)).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)
lemma Move.pi {J : Type*} [Fintype J] [DecidableEq J] {u v : J → I → X → ℂ}
    (H : ∀ j, Move r h (u j) (v j)) :
    Move (Nat.card J * r) (Nat.card J * h)
      (fun i (p : J → X) => ∏ j, u j i (p j)) (fun i p => ∏ j, v j i (p j)) := by
  choose G hg he using H
  refine ⟨Coord.piKronecker G, ?_, fun i => ?_⟩
  · simpa [Nat.card_eq_fintype_card] using Coord.piKronecker_small hg
  · beta_reduce
    rw [← show piKVec (fun j => u j i) = fun p => ∏ j, u j i (p j) from rfl,
      ← show piKVec (fun j => v j i) = fun p => ∏ j, v j i (p j) from rfl,
      ← piKronecker_diagonal, ← piKronecker_diagonal, Coord.piKronecker_change]
    simpa [Nat.card_eq_fintype_card] using piKronecker_lowRank_rel (fun j => he j i)
public def cost (n : ℕ) (h h' : ℝ) : ℝ :=
  n * (2 * h' + 1) + n * (2 * h + 1) + Real.log n
lemma Move.power [Nonempty X] {z w : X → ℂ} {n U : ℕ}
    (hc : Fintype.card X = n) (hz : Tame h z) (hw : Tame h' w) (k : I → Fin U) :
    Move ((U : ℝ) / n) (cost n h h')
      (fun i s => z s ^ (k i).val) (fun i s => w s ^ (k i).val) := by
  refine ⟨_, ?_, fun i => (rank_deform hc hz.injective hw.injective (k i).val).mono ?_⟩
  · simpa [cost] using (hw.small_coord hc).comp (hz.small_coord hc).symm
  · rw [← hc, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (k i).isLt.le
end
end OAI.NumberTheory.Transcendence.Grid
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe Grid MatrixApprox Matrix
section
variable (B : Board) {Aux : Type}
private def phases (a : ZMod B.n → ℂ) (i : B.RailA × B.RailB) (s : Slots B Aux) : ℂ :=
  (∏ j, a (s.1 j) ^ (i.1 j).val) * ∏ j, a (s.2.1 j) ^ (i.2 j).val
private def price (h h' : ℝ) : ℝ :=
  (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cost B.n h h'
private theorem phases_move [Fintype Aux] [DecidableEq Aux] (hv : B.Valid)
    {a b : ZMod B.n → ℂ} {h h' : ℝ} (ha : Tame h a) (hb : Tame h' b) :
    Move ((B.s : ℝ) ^ (-3000000 : ℤ)) (price B h h')
      (phases (Aux := Aux) B a) (phases B b) := by
  have m := (Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.1 j)).prod
      ((Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.2 j)).prod
        (Move.refl fun _ (_ : Aux) => 1))
  simp only [mul_one, add_zero, ← add_mul] at m
  exact m.mono (by rw [← mul_div_assoc]; exact hv.U_tiny) le_rfl
private theorem phases_a (a : ZMod B.n → ℂ) (x : B.RailA) :
    phases (Aux := Aux) B a (x, 0) = fun i => ∏ j, a (i.1 j) ^ (x j).val := by
  funext i
  simp [phases]
private theorem phases_b (a : ZMod B.n → ℂ) (y : B.RailB) :
    phases (Aux := Aux) B a (0, y) = fun i => ∏ j, a (i.2.1 j) ^ (y j).val := by
  funext i
  simp [phases]
private theorem rank_room {s : ℝ} (hs : 2 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    s ^ (-2000000 : ℤ) * c + s ^ (-3000000 : ℤ) * c ≤ s ^ (-1000000 : ℤ) * c := by
  have hs1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  calc
    _ ≤ s ^ (-2000000 : ℤ) + s ^ (-2000000 : ℤ) :=
      add_le_add le_rfl (zpow_le_zpow_right₀ hs1 (by decide))
    _ ≤ s ^ (-1999999 : ℤ) := by
      rw [← mul_two, show (-1999999 : ℤ) = -2000000 + 1 by decide, zpow_add_one₀ hs0.ne']
      exact mul_le_mul_of_nonneg_left hs (zpow_nonneg hs0.le _)
    _ ≤ _ := zpow_le_zpow_right₀ hs1 (by decide)
open Filter
private def T (D : ℝ) : ℝ := D ^ (0.1 : ℝ) + 1
private def fee (h D : ℝ) : ℝ := price B h (h + 1 + T D * (2 * B.m))
private def error (h D : ℝ) : ℝ :=
  2 * fee B h D - D ^ (0.9 : ℝ) + 2 * T D
private theorem absorb (K c : ℝ) :
    ∀ᶠ D : ℝ in atTop, K * T D + c ≤ D ^ (0.9 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.8)).eventually
      (eventually_ge_atTop (K + |K + c|))] with D hD h
  have h1 : 1 ≤ D ^ (0.1 : ℝ) := Real.one_le_rpow hD (by norm_num)
  unfold T
  rw [show (0.9:ℝ) = 0.8 + 0.1 by norm_num, Real.rpow_add (zero_lt_one.trans_le hD)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans h1))
  linarith [(le_abs_self (K+c)).trans (le_mul_of_one_le_right (abs_nonneg _) h1)]
private theorem room (h : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      0 ≤ T D ∧ D ^ (0.0001 : ℝ) ≤ T D ∧ error B h D ≤ 0 ∧
      T D * totalCap B + (error B h D + T D + 2) + 1 ≤ -(D ^ (0.1 : ℝ)) := by
  let K : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * B.n * 4 * B.m
  let c := price B h (h + 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    absorb (totalCap B + 2 * K + 4) (2 * c + 2)] with D hD hb
  have he : fee B h D = K * T D + c := by
    unfold fee K c price cost
    ring
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : 0 ≤ D ^ (0.1 : ℝ) := by positivity
  have ht : 0 ≤ T D := by unfold T; positivity
  refine ⟨ht, (Real.rpow_le_rpow_of_exponent_le hD ?_).trans
    (le_add_of_nonneg_right zero_le_one), ?_⟩
  · norm_num
  · have hn : 0 ≤ T D * totalCap B := by unfold totalCap cap; positivity
    unfold error
    rw [he]
    unfold T at *
    constructor <;> linarith
private theorem retarget_final
    {S W : Type} [Fintype S] [Fintype W] {D h : ℝ}
    (hv : B.Valid) (hsize : logCard W ≤ T D)
    {G : Coord W W ℂ} (hg : G.Small (fee B h D))
    {M : Matrix S S ℂ} {g g' : Coord W S ℂ} {A A' : Matrix W W ℂ}
    (hp : Near ((B.s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-(D ^ (0.9 : ℝ))) (g.change g' M) A)
    (hm : LowRank ((B.s : ℝ) ^ (-3000000 : ℤ) * Fintype.card W) (G.change G A - A')) :
    Near ((B.s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (error B h D)
      ((G.comp g).change (G.comp g') M) A' := by
  rw [Coord.comp_change]
  refine ((hp.change hg hg).trans_lowRank hm).mono ?_ ?_
  · rw [g.card, Nat.card_eq_fintype_card]
    exact rank_room (by exact_mod_cast hv.s_low) (Nat.cast_nonneg _)
  · rw [logCard, Nat.card_eq_fintype_card] at hsize
    unfold error
    linarith only [hsize]
end
open Filter
theorem assemblyStepReadout (hnb : Braid.NoBraid) : NoApprox := by
  filter_upwards [hnb] with s hs
  intro B eq hv a hi ha
  subst s
  obtain ⟨h, htame⟩ := exists_tame hi ha
  obtain ⟨ℓ, hℓ⟩ := hv.m_dvd
  have : NeZero ℓ := ⟨fun h0 => NeZero.ne B.n (by simpa [h0] using hℓ)⟩
  let e : ZMod B.n ≃ Fin B.m × Fin ℓ := Fintype.equivOfCardEq (by
    simpa [ZMod.card] using hℓ)
  filter_upwards [hs, room B h] with D hn ⟨ht, hd, he, hp⟩
  intro S _ _ hsize A C hA hC href
  obtain ⟨Aux, _, _, g₀, g₁, g₂, px, py⟩ := href
  have hc : Nat.card (Slots B Aux) = Nat.card S := by
    simpa [Nat.card_eq_fintype_card] using g₀.card
  have : Nonempty Aux := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp ((g₀.card).symm ▸ (Fintype.card_pos (α := S)) :
      0 < Fintype.card (Slots B Aux))
    exact ⟨u.2.2⟩
  refine hn B.n _ (plan_valid B hv (Idle B (Fin ℓ) Aux)) S
    (hc.symm.trans (Nat.card_congr (encode e))) hsize A C hA hC ?_
  obtain ⟨b, hb, hb'⟩ := choose_nodes ha htame ht (fun z => (e z).1)
  obtain ⟨G, hg, hm⟩ := phases_move B (Aux := Aux) hv htame hb
  have hw : logCard (Slots B Aux) ≤ T D := by
    rw [logCard, hc]
    exact hsize.trans hd
  refine reach e hb' ht he (by unfold T; linarith only) (le_trans (by gcongr) hp)
    (G.comp g₀) (G.comp g₁) (G.comp g₂) (fun x => ?_) (fun y => ?_)
  · apply retarget_final B hv hw hg (px x)
    simpa only [phases_a] using hm (x, 0)
  · apply retarget_final B hv hw hg (py y)
    simpa only [phases_b] using hm (0, y)
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- Exponential.Probe.Numeric
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter
open Real (exp log)
public def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])
namespace Board
public def width (e : ℕ) : ℕ := 2 * e^2 + e + 1
theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr
public structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s
theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4
public structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
public abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)
theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]
theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]
namespace Plan
variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P
theorem s1 : 1 ≤ ((B.s : ℝ)) := by linarith only [P.abs]
theorem s0 : 0 < ((B.s : ℝ)) := zero_lt_one.trans_le P.s1
theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : ((B.s : ℝ))^k ≤ ((B.b : ℝ)) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)
theorem sb : ((B.s : ℝ)) ≤ ((B.b : ℝ)) := (pow_one ((B.s : ℝ))).symm.trans_le (P.sbPow (by decide))
theorem sb6 : 6 * ((B.s : ℝ)) ≤ ((B.b : ℝ)) := calc
  _ ≤ ((B.s : ℝ))^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ ((B.b : ℝ)) := P.sbPow (by decide)
theorem b1 : 1 ≤ ((B.b : ℝ)) := P.s1.trans P.sb
theorem b2 : 2 ≤ ((B.b : ℝ)) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < ((B.b : ℝ)) := zero_lt_one.trans_le P.b1
theorem bmono {i j : ℕ} (h : i ≤ j) : ((B.b : ℝ))^i ≤ ((B.b : ℝ))^j := pow_le_pow_right₀ P.b1 h
theorem bExp : ((B.b : ℝ))^10610 ≤ exp ((B.s : ℝ)) :=
  (pow_le_pow_left₀ P.b0.le (show ((B.b : ℝ)) ≤ ((B.s : ℝ))^C by exact_mod_cast P.b_high) 10610).trans P.room
theorem pay_low : ((B.b : ℝ))^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1
theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low
theorem rail_low : ((B.b : ℝ))^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1
theorem last_low : ((B.b : ℝ))^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1
theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)
theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)
theorem n_low : ((B.b : ℝ))^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le
theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)
theorem nHigh : log B.n ≤ ((B.b : ℝ))^101 := calc
  _ ≤ ((B.b : ℝ))^100 * (6 * ((B.s : ℝ))) := by
    have h : ((B.b : ℝ))^50 * (2 * ((B.s : ℝ))) ≤ ((B.b : ℝ))^100 * (2 * ((B.s : ℝ))) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ ((B.b : ℝ)) 100]; gcongr; exact P.sb6
theorem gap : log B.n - log B.m ≤ ((B.b : ℝ))^60 := calc
  _ ≤ ((B.b : ℝ))^50 * (4 * ((B.s : ℝ))) := by linarith only [P.rail.2, P.last.2]
  _ ≤ ((B.b : ℝ))^51 := by rw [pow_succ ((B.b : ℝ)) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)
theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + (((B.s : ℝ))^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * ((B.s : ℝ))^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : ((B.s : ℝ))^30 * 4 ≤ ((B.s : ℝ))^100 := calc
    _ ≤ ((B.s : ℝ))^31 := by rw [pow_succ ((B.s : ℝ)) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * (((B.s : ℝ))^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * ((B.s : ℝ))^30 * 2 ≤ log B.m := calc
    _ ≤ ((B.b : ℝ))^60 * ((B.b : ℝ)) * ((B.b : ℝ)) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = ((B.b : ℝ))^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]
theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)
theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width
theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le
omit P in
theorem cells_eq : ((Nat.card B.Cell : ℝ)) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]
omit P in
theorem cells_ge : 1 ≤ ((Nat.card B.Cell : ℝ)) :=
  Nat.one_le_cast.mpr Nat.card_pos
theorem cells_le : ((Nat.card B.Cell : ℝ)) ≤ ((B.b : ℝ))^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' ((B.b : ℝ)) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)
theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring
omit P in
theorem args_ge :
    ((Nat.card B.Cell : ℝ)) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)
theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ ((B.b : ℝ))^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ ((B.b : ℝ)) + ((B.b : ℝ)) := by exact_mod_cast hw
  have hh : ((B.b : ℝ)) + ((B.b : ℝ)) ≤ ((B.b : ℝ))^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)
omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]
theorem total_ge : ((Nat.card B.Cell : ℝ)) * ((B.b : ℝ))^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)
theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge
theorem total_s : ((B.s : ℝ))^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ ((B.b : ℝ))^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)
theorem total_le : B.N ≤ ((B.b : ℝ))^10610 := calc
  _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ))^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)
theorem log_total : log B.N ≤ log B.n / ((B.s : ℝ))^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log ((B.b : ℝ)) * ((B.s : ℝ))^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ ((B.b : ℝ))*((B.b : ℝ))*((B.b : ℝ)) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = ((B.b : ℝ))^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low
theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ((B.b : ℝ))^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ (((B.s : ℝ))^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ)) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp ((B.s : ℝ)) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)
theorem sig_le : logCard B.Sig ≤ B.N * (1 + (((B.s : ℝ))^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar
theorem follows :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / ((B.s : ℝ))^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + (((B.s : ℝ))^30)⁻¹) := by
      have ha : B.payloadA = ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))
theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ ((B.s : ℝ)) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }
theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)
theorem saving_rate :
    (width e : ℝ) * (2*((B.s : ℝ))) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ ((B.s : ℝ)) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * ((B.s : ℝ)) := by ring
    _ ≤ ((B.s : ℝ)) * log 2 * ((B.s : ℝ)) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * ((B.s : ℝ))^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring
theorem saving :
    B.N / ((B.s : ℝ))^2 ≤ ((Nat.card B.Cell : ℝ)) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : ((B.b : ℝ))^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*((B.s : ℝ))) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) * (r * (2*((B.s : ℝ)))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((Nat.card B.Cell : ℝ)) * (r*d) * (width e * (2*((B.s : ℝ)))) := by ring
    _ ≤ ((Nat.card B.Cell : ℝ)) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring
omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr
theorem pad_capacity :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * ((B.s : ℝ))^30 ≤ exp ((B.s : ℝ)) := by
  have hc := card_index_le ((show 3 ≤ ((B.s : ℝ)) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ ((B.b : ℝ))^10501 * (((B.b : ℝ))^101 * (((B.b : ℝ))*((B.b : ℝ)))) * ((B.b : ℝ)) := by
      have ht : (Nat.card B.M : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = ((B.b : ℝ))^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp
theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, ((B.s : ℝ)) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < ((B.b : ℝ)) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : ((B.b : ℝ)) < ((B.b : ℝ))^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp ((B.s : ℝ)))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity
end Plan
theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
end Board
theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- Exponential.Braid.Run
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
theorem one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (Real.log_le_log (by norm_num) hx)
  rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h]
namespace Shape
variable (P : Shape)
public abbrev Rail := P.X × P.Y
public abbrev Panel :=
  (P.A × P.A × P.A) ×
  (P.B × P.B × P.B) ×
  (P.U × P.U) × (P.Rail × P.Rail)
public def layout (g : Scene) : Layout Plane P.Panel :=
  (Layout.triple g.o g.a g.t P.A).prod <|
  (Layout.triple g.o g.b g.t P.B).prod <|
  (Layout.wire g.o g.t P.U).prod (Layout.wire g.w g.t P.Rail)
public def goal : P.Panel → ℂ :=
  tmul (triple P.A ℂ) (tmul (triple P.B ℂ) (tmul (wire P.U ℂ) (wire P.Rail ℂ)))
public def aim (g : Scene) : ℝ :=
  g.wa * logCard P.A + (g.wb * logCard P.B +
    (dist g.o g.t * logCard P.U + dist g.w g.t * logCard P.Rail))
theorem isTarget (g : Scene) :
    IsTarget (P.layout g) P.goal (P.aim g / Real.log 2) := by
  unfold layout goal aim
  simp only [add_div, mul_div_assoc]
  exact (IsTarget.triple ..).prod <|
    (IsTarget.triple ..).prod ((IsTarget.wire ..).prod (IsTarget.wire ..))
namespace Panel
variable {P} (z : P.Panel)
public def o : P.Msg := (z.1.1, z.2.1.1, z.2.2.1.1)
public def t : P.Msg := (z.1.2.2, z.2.1.2.2, z.2.2.1.2)
public def a : P.A := z.1.2.1
public def b : P.B := z.2.1.2.1
public def w : P.Rail := z.2.2.2.1
public def out : P.Rail := z.2.2.2.2
public def Right : Prop :=
  z.o = z.t ∧ z.w.1 = z.out.1 ∧ z.w.2 = z.out.2 ∧
    z.a = z.o.1 ∧ z.b = z.o.2.1
theorem goal_eq : P.goal z = if z.Right then 1 else 0 := by
  simp only [Right, o, t, a, b, w, out, Prod.mk.injEq]
  unfold goal tmul wire triple
  simp [← ite_and, Prod.ext_iff, eq_comm, and_comm, and_left_comm, and_assoc]
public def Pass : Prop :=
  P.sendA z.a z.w.1 = P.sendA z.t.1 z.out.1 ∧
    P.sendB z.b z.w.2 = P.sendB z.t.2.1 z.out.2
theorem pass (h : z.Right) : z.Pass := by
  rcases h with ⟨ht,hw₁,hw₂,ha,hb⟩
  rw [Pass, hw₁, hw₂, ha, hb, ht]
  exact ⟨rfl,rfl⟩
public def assemble (o t : P.Msg) (a : P.A) (b : P.B) (w out : P.Rail) : P.Panel :=
  ((o.1, a, t.1), (o.2.1, b, t.2.1), (o.2.2, t.2.2), (w, out))
theorem assemble_center : assemble z.o z.t z.a z.b z.w z.out = z := rfl
end Panel
public abbrev Frames := P.A ⊕ P.B ⊕ P.Msg × P.Rail
public abbrev Frame (K : Type) := P.Frames → K
public abbrev Gate (K : Type) := P.Rail → Matrix P.Msg P.Msg K
section
variable {K K' : Type} [CommSemiring K] [CommSemiring K']
public def run (f : P.Frame K) (G : P.Gate K) (z : P.Panel) : K :=
  if z.Pass then
    f (.inl z.a) * f (.inr (.inl z.b)) * f (.inr (.inr (z.t,z.out))) *
      G z.w z.t z.o
  else 0
theorem run_map (σ : K →+* K') (f : P.Frame K) (G : P.Gate K) (z : P.Panel) :
    σ (P.run f G z) = P.run (σ ∘ f) (fun w => (G w).map σ) z := by
  by_cases h : z.Pass <;> simp [run,h]
theorem run_add (f : P.Frame K) (G G' : P.Gate K) :
    P.run f (G + G') = P.run f G + P.run f G' := by
  funext z
  by_cases h : z.Pass <;> simp [run,h,mul_add]
end
open Panel
public abbrev view (g : Scene) := View.original (P.layout g)
theorem has_o (g : Scene) : (P.view g).Has g.o o :=
  fun _ _ _ _ h => Prod.ext (h.1.1 rfl)
    (Prod.ext (h.2.1.1 rfl) (h.2.2.1.1 rfl))
theorem has_t (g : Scene) : (P.view g).Has g.t t :=
  fun _ _ _ _ h => Prod.ext (h.1.2.2 rfl)
    (Prod.ext (h.2.1.2.2 rfl) (h.2.2.1.2 rfl))
theorem has_w (g : Scene) : (P.view g).Has g.w w :=
  fun _ _ _ _ h => h.2.2.2.1 rfl
theorem has_out (g : Scene) : (P.view g).Has g.t out :=
  fun _ _ _ _ h => h.2.2.2.2 rfl
theorem has_a (g : Scene) : (P.view g).Has g.a a :=
  fun _ _ _ _ h => h.1.2.1 rfl
theorem has_b (g : Scene) : (P.view g).Has g.b b :=
  fun _ _ _ _ h => h.2.1.2.1 rfl
theorem supp_layout (g : Scene) :
    (P.layout g).supp ⊆ {g.o, g.t, g.a, g.b, g.w} := by
  rintro s ⟨x, y, h⟩
  contrapose! h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨ho,ht,ha,hb,hw⟩
  simp [layout, Layout.triple, Layout.wire, ho,ht,ha,hb,hw]
public def eps (s : ℕ) : ℝ := (s : ℝ) ^ (-30 : ℤ)
public def delta (s : ℕ) : ℝ := ((s : ℝ)^3)⁻¹
public def h : ℝ := (√P.N)⁻¹
public structure Regime (g : Scene) (s n : ℕ) : Prop
    extends P.Valid s n, g.Good P.h (delta s) where
  large : 1000000 ≤ (s : ℝ)
variable {g : Scene} {s n : ℕ}
theorem eps_eq : eps s = ((s : ℝ)^30)⁻¹ := by
  rw [eps, zpow_neg, zpow_ofNat]
theorem eps_nonneg : 0 ≤ eps s := by rw [eps_eq]; positivity
private theorem ten_le_sqrt (h : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    10 ≤ √P.N := by
  have hs' : (1 : ℝ) ≤ s := by linarith
  apply Real.le_sqrt_of_sq_le
  calc
    10 ^ 2 ≤ (s : ℝ)^1 := by linarith
    _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ hs' (by decide)
    _ ≤ P.N := h.size
theorem h_nonneg : 0 ≤ P.h := by unfold h; positivity
theorem valid_h_le (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    P.h ≤ 1 / 10 := by
  rw [h, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (P.ten_le_sqrt H hs)
theorem delta_nonneg : 0 ≤ delta s := by unfold delta; positivity
theorem delta_le (hs : 1000000 ≤ (s : ℝ)) : delta s ≤ 1/10 := by
  rw [delta, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hs' : (2+1:ℝ) ≤ s := by linarith
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs' _)
theorem exists_regime (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    ∃ g : Scene, P.Regime g s n := by
  obtain ⟨g,hg⟩ := Scene.exists_good P.h_nonneg (P.valid_h_le H hs) delta_nonneg (delta_le hs)
  exact ⟨g, H, hg, hs⟩
theorem logCard_msg : logCard P.Msg = P.N + logCard P.U := by
  rw [logCard_prod, logCard_prod, N, add_assoc]
theorem logCard_panel :
    logCard P.Panel = 2 * logCard P.Msg + P.N + 2 * logCard P.Rail := by
  simp only [Panel, Msg, Rail, logCard_prod, N]
  ring
theorem N_le_msg : P.N ≤ logCard P.Msg := by
  rw [P.logCard_msg]
  exact le_add_of_nonneg_right (logCard_nonneg _)
variable {P} (R : P.Regime g s n)
include R
namespace Regime
theorem one_le : (1 : ℝ) ≤ s := by linarith only [R.large]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le R.one_le
theorem h_le : P.h ≤ 1/10 := P.valid_h_le R.toValid R.large
theorem N_pos : 0 < P.N := (pow_pos R.pos _).trans_le R.size
theorem eps_le : eps s ≤ 1 := by
  rw [eps_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ R.one_le)
theorem h_mul : P.h * √P.N = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.mpr R.N_pos).ne'
theorem sq_mul : P.h^2 * P.N = 1 := by
  rw [← Real.sq_sqrt R.N_pos.le, ← mul_pow, R.h_mul, one_pow]
theorem rail_bound : logCard P.Rail ≤ 10 * P.N := by
  rw [logCard_prod]
  exact R.rails
theorem panel_bound : logCard P.Panel ≤ 23 * logCard P.Msg := by
  linarith only [P.logCard_panel, P.N_le_msg, R.rail_bound]
theorem aim_eq : P.aim g =
    5 * logCard P.Rail + dist g.o g.t * logCard P.Msg +
      (g.wa - dist g.o g.t) * logCard P.A + (g.wb - dist g.o g.t) * logCard P.B := by
  rw [aim, R.dist_wt, P.logCard_msg, N]
  ring
theorem le_aim : 5 * logCard P.Rail + dist g.o g.t * logCard P.Msg ≤ P.aim g := by
  rw [R.aim_eq]
  have ha := mul_nonneg (sub_nonneg.mpr g.chord_le_wa) (logCard_nonneg P.A)
  have hb := mul_nonneg (sub_nonneg.mpr g.chord_le_wb) (logCard_nonneg P.B)
  linarith only [ha,hb]
theorem expensive (F : P.Panel → ℂ) :
    Bill (P.view g) F (P.aim g + 2 * P.N) := by
  apply Bill.mono
  · apply Bill.send (P.has_o g) g.t
    intro _ i ho
    apply Bill.send ((P.has_w g).more i) g.t
    intro _ j hw
    apply Bill.send ((P.has_a g).more (j.trans i)) g.t
    intro _ k ha
    apply Bill.send ((P.has_b g).more (k.trans (j.trans i))) g.t
    intro _ l hb
    have LK := l.trans k
    have LKJ := LK.trans j
    have all := LKJ.trans i
    exact Bill.of_has
      (((ho.more LKJ).pair (((P.has_t g).more all).pair
        ((ha.more l).pair (hb.pair ((hw.more LK).pair ((P.has_out g).more all)))))).map
        fun z => F (assemble z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2))
  · rw [R.dist_wt, R.dist_at, R.dist_bt, N]
    linarith only [R.le_aim, logCard_nonneg P.B]
theorem finish {q : ℝ} {U : View P.Panel} (u : U.More (P.view g))
    (hx : U.Has g.a (fun z => z.w.1)) (hy : U.Has g.b (fun z => z.w.2))
    (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : Bill U (fun z => G z.w z.t z.o) q) :
    Bill U (P.run f G) (2 * logCard P.X + logCard P.Y + 3 * eps s + q) := by
  have ha := (P.has_a g).more u
  have hb := (P.has_b g).more u
  have ht := (P.has_t g).more u
  have hw := (P.has_out g).more u
  let sA (z : P.A × P.X) := P.sendA z.1 z.2
  let sB (z : P.B × P.Y) := P.sendB z.1 z.2
  have hA := Bill.eq ((ha.pair hx).map sA) ((ht.fst.pair hw.fst).map sA)
  have hB := Bill.eq ((hb.pair hy).map sB) ((ht.snd.fst.pair hw.snd).map sB)
  have h := ((hA.mul hB).mul_has (ha.map fun a => f (.inl a))).mul_has
    (hb.map fun b => f (.inr (.inl b)))
  refine (((h.mul_has ((ht.pair hw).map fun z => f (.inr (.inr z)))).mul hcore).congr ?_).mono ?_
  · intro z _
    simp [run, Pass, sA, sB, ite_mul, ← ite_and, and_comm]; congr 1
  · rw [R.dist_at, R.dist_bt, eps]
    linarith only [R.returnA, R.returnB]
theorem direct {q : ℝ} (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : ∀ U : View P.Panel, U.Has g.o o → U.Has g.t t →
      U.Has g.a (fun z => z.w.1) → U.Has g.b (fun z => z.w.2) →
      Bill U (fun z => G z.w z.t z.o) q) :
    Bill (P.view g) (P.run f G) (5 * logCard P.Rail + 3 * eps s + q) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g).fst g.a
    intro _ i hx
    apply Bill.send ((P.has_w g).snd.more i) g.b
    intro _ j hy
    exact R.finish (j.trans i) (hx.more j) hy _ _
      (hcore _ ((P.has_o g).more (j.trans i)) ((P.has_t g).more (j.trans i)) (hx.more j) hy)
  · rw [R.dist_wa, R.dist_wb, show logCard P.Rail = _ from logCard_prod _ _]
    exact le_of_eq (by ring)
private theorem rough_factor {I : Type} [Fintype I]
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w))
      (P.aim g + 4000 + dist g.o g.p * (logCard I - logCard P.Msg)) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g) g.o
    intro _ j wo
    apply Bill.send wo g.p
    intro U k wp
    have core : Bill U (fun z => (A z.w * B z.w) z.t z.o)
        (dist g.t g.p * logCard P.Msg + dist g.p g.o * logCard I) := by
      refine Bill.send ((P.has_t g).more (k.trans j)) g.p fun _ i tp => ?_
      exact Bill.factor (tp.pair (wp.more i))
        ((((P.has_o g).more j).pair wo).more (i.trans k))
        (fun z i => A z.2 z.1 i) (fun z i => B z.2 i z.1)
    apply Bill.send wp.fst g.a
    intro _ u hx
    apply Bill.send (wp.snd.more u) g.b
    intro _ v hy
    exact R.finish ((v.trans u).trans (k.trans j)) (hx.more v) hy _ _ (core.more (v.trans u))
  · rw [dist_comm g.t, dist_comm g.p g.o]
    have hc := R.le_aim
    have hr := mul_le_mul_of_nonneg_left R.rail_bound (sq_nonneg P.h)
    rw [← R.rough] at hc
    rw [show logCard P.Rail = _ from logCard_prod _ _] at hc hr ⊢
    linarith only [mul_le_mul_of_nonneg_right R.rough_fee (logCard_nonneg P.X),
      mul_le_mul_of_nonneg_right R.toGood.rough_fee_b (logCard_nonneg P.Y),
      hc, hr, R.sq_mul, R.eps_le]
theorem crude (f : P.Frame ℂ) (G : P.Gate ℂ) :
    Bill (P.view g) (P.run f G) (P.aim g + 4000) := by
  simpa using R.rough_factor f G (fun _ => 1)
theorem rough_drop {I : Type} [Fintype I]
    (tiny : logCard I ≤ logCard P.Msg - 50000 * Real.log s)
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w)) (P.aim g - 10000 * Real.log s) := by
  refine (R.rough_factor f A B).mono ?_
  have hlog : 1 ≤ Real.log s := one_le_log (by linarith only [R.large])
  have ht : logCard I - logCard P.Msg ≤ 0 := by linarith only [hlog, tiny]
  linarith only [mul_le_mul_of_nonpos_right R.op ht, hlog, tiny]
theorem rank_tiny {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg - 50000 * Real.log s := by
  have hs := R.pos
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := P.Msg))
  rw [logCard_fin]
  rcases Nat.eq_zero_or_pos ⌊r⌋₊ with h0|hp
  · rw [h0, Nat.cast_zero, Real.log_zero, sub_nonneg]
    calc
      50000 * Real.log s ≤ (s : ℝ) * s := by
        gcongr
        · linarith only [R.large]
        · linarith only [Real.log_le_sub_one_of_pos hs]
      _ = _ ^ 2 := (pow_two _).symm
      _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ R.one_le (by decide)
      _ ≤ _ := R.size.trans P.N_le_msg
  · have k := Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.floor_le hr).trans h)
    rw [Real.log_mul (by positivity) hm.ne', Real.log_zpow] at k
    push_cast at k
    rw [logCard]
    linarith only [k]
theorem absorb {c : ℝ} (hc : c ≤ 1000000) {a b : ℤ} (e : a < b) :
    c * (s : ℝ)^a ≤ (s : ℝ)^b := by
  calc
    _ ≤ (s : ℝ)^1 * (s : ℝ)^a :=
      mul_le_mul_of_nonneg_right (by simpa using hc.trans R.large) (by positivity)
    _ = (s : ℝ)^(1+a) := by rw [zpow_add₀ R.pos.ne', zpow_one, pow_one]
    _ ≤ _ := zpow_le_zpow_right₀ R.one_le (by omega)
omit R in
private theorem exp_neg_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x/2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by nlinarith only [hx,h]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp x) (by linarith only [h]))
private theorem merge_exp :
    Real.exp (-( (s : ℝ)^(-7 : ℤ) / 100)) +
      Real.exp (-(10000 * Real.log s / 100)) ≤
        Real.exp (-( (s : ℝ)^(-8 : ℤ) / 100)) := by
  have hs := R.pos
  have h0 : (s : ℝ)^(-7 : ℤ) ≤ 1 := (zpow_le_zpow_right₀ R.one_le
    (by decide : (-7:ℤ) ≤ 0)).trans_eq (zpow_zero _)
  have h1 := exp_neg_bound (x := (s : ℝ)^(-7 : ℤ) / 100)
    (by positivity) (by linarith only [h0])
  have h2 : -(10000 * Real.log s / 100) = Real.log ((s : ℝ)^(-100 : ℤ)) := by
    rw [Real.log_zpow]
    push_cast
    ring
  rw [h2, Real.exp_log (by positivity)]
  linarith only [h1, Real.add_one_le_exp (-( (s : ℝ)^(-8 : ℤ) / 100)),
    R.absorb (c := 400) (by norm_num) (by decide : (-100:ℤ) < -7),
    R.absorb (c := 4) (by norm_num) (by decide : (-8:ℤ) < -7)]
omit R in
private theorem pulled (w d : ℝ) :
    (2 : ℝ)^(((w - d) / Real.log 2) / 100) =
      Real.exp (w/100) * Real.exp (-(d/100)) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp
  ring
theorem merge (hw : Width (P.layout g).supp 100) {F H : P.Panel → ℂ}
    (hf : Bill (P.view g) F (P.aim g - (s : ℝ)^(-7 : ℤ)))
    (hh : Bill (P.view g) H (P.aim g - 10000 * Real.log s)) :
    Bill (P.view g) (F + H) (P.aim g - (s : ℝ)^(-8 : ℤ)) := by
  let T (b : Bool) := if b then F else H
  let d (b : Bool) := if b then (s : ℝ)^(-7 : ℤ) else 10000 * Real.log s
  have h (b) : TP (P.layout g) (T b) ((P.aim g - d b) / Real.log 2) := by
    cases b
    · exact hh.tp
    · exact hf.tp
  exact Bill.of_tp ((TP.sum_sharp hw (by norm_num) h (by
    rw [Fintype.sum_bool, pulled, pulled, pulled, ← mul_add]
    exact mul_le_mul_of_nonneg_left R.merge_exp (by positivity))).congr (fun _ => by simp [T]))
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Lift.Weyl
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker
public structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]
namespace Layout
public noncomputable instance _inst_6ce7_pos_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.pos
public noncomputable instance _inst_6ce7_finV_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finV
public noncomputable instance _inst_6ce7_decV_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decV
public noncomputable instance _inst_6ce7_finT_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finT
public noncomputable instance _inst_6ce7_decT_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decT
public noncomputable instance _inst_6ce7_finRow_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finRow
public noncomputable instance _inst_6ce7_decRow_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decRow
public noncomputable instance _inst_6ce7_finCol_8 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finCol
public noncomputable instance _inst_6ce7_decCol_9 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decCol
public noncomputable instance _inst_6ce7_finPad_10 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finPad
public noncomputable instance _inst_6ce7_decPad_11 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decPad
public noncomputable instance _inst_6ce7_nePad_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), Nonempty.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.nePad
public noncomputable instance _inst_6ce7_mpos_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.mpos
variable (L : Layout)
public abbrev Cell := L.Col × L.Row
public abbrev Axis := L.Col × L.V
public abbrev Lens := L.Row × L.T
public abbrev Zn := ZMod L.n
public abbrev XDir (R : Type*) := Matrix L.Lens L.V R
public abbrev YDir (R : Type*) := Matrix L.V L.Col R
public abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
public abbrev Shear (R : Type*) := Matrix L.Row L.V R
public abbrev XY := L.XDir L.Zn × L.YDir L.Zn
public abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }
public abbrev Leaf := L.book.Leaf
public abbrev PadAll := L.Cell → L.Pad
public abbrev Reg := L.Leaf × L.PadAll
public abbrev Shell (H : Type) := L.XY × H
public abbrev State (H : Type) := L.Reg × L.Shell H
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_state (H : Type) [DecidableEq H] : DecidableEq (L.State H) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_state (H : Type) [Fintype H] : Fintype (L.State H) := inferInstance
public abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R
variable {H : Type} {R S : Type*}
public def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1
public def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)
public structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y
section Blocks
variable [CommSemiring R] [CommSemiring S]
public def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1
public def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z
public def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1
public def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z
lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]
lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl
lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm
variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)
lemma map_hBlock (φ : R →+* S) :
    (L.hBlock a).map φ = L.hBlock (a.map φ) := by
  simp [hBlock, map_kronecker, Book.map_H]
lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]
lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]
@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]
lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]
@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]
lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]
lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]
lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]
variable {p} (hp : L.PadRep p)
include hp
lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]
lemma zBlock_zero : L.zBlock p 0 0 = 1 := by
  simp [zBlock, L.padAll_zero hp]
lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]
lemma zBlock_mul :
    L.zBlock p z w * L.zBlock p z' w' = L.zBlock p (z + z') (w + w') := by
  simp [zBlock, ← mul_kronecker_mul, Book.Z_mul, L.padAll_add hp]
lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]
lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]
end Blocks
public def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
public def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
public def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ
@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl
@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl
@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl
section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)
public def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r
public def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v
lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]
lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]
end
section Inflate
public def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl
public def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)
variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)
lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [one_apply]
lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]
end Inflate
open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _
lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _
section Sense
variable {α : Type}
public def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0
lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]
public def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]
lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct, cell]
end Sense
public structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p
namespace System
variable {L} (S : System L)
public def turn := L.repeatRows S.twist
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
public def lin : Matrix L.V L.V ℂ := S.C.val * (Matrix.map a.val (Int.castRingHom ℂ)) * S.C⁻¹.val
public def shear : L.Shear ℂ := L.sense S.ℓ * (Matrix.map x (Int.castRingHom ℂ)) * S.C⁻¹.val
public def liftY := S.C.val * (Matrix.map y (Int.castRingHom ℂ))
public def liftZ := L.sense S.ℓ * (Matrix.map z (Int.castRingHom ℂ))
public def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * f.val
public def HB := L.hBlock (S.lin a)
public def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * u) (S.shear x)
public def YB := L.yBlock (S.liftY y)
public def ZB := L.zBlock S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) (S.liftZ z)
lemma lin_one : S.lin 1 = 1 := by simp [lin]
lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]
lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]
@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]
lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]
@[simp] lemma ZB_zero : S.ZB 0 = 1 := by simp [ZB, liftZ, L.zBlock_zero S.padRep]
lemma ZB_mul : S.ZB z * S.ZB z' = S.ZB (z + z') := by
  simp [ZB, liftZ, zBlock_mul, Matrix.map_add, Matrix.mul_add, S.padRep]
variable (u : L.YDir L.Zn)
@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]
lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]
lemma XB_YB :
    S.XB x (u + (Matrix.map y (Int.castRingHom L.Zn))) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ ((Matrix.map y (Int.castRingHom L.Zn)))]
  apply xBlock_yBlock
  exact S.padRep
lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep
lemma XB_HB :
    S.XB x ((Matrix.map a.val (Int.castRingHom L.Zn)) * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]
lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]
end System
public def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))
public def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y
namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
public def permX :=
  L.advX fun h => S.dx x (F h)
variable [DecidableEq H]
public def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)
public def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)
public def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z
public def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a
lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]
lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl
@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]
@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]
@[simp] lemma Z_zero : S.Z H 0 = 1 := by
  unfold Z; simp only [ZB_zero]
  exact blockDiagonal_one
@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one
variable [Fintype H]
lemma Z_mul : S.Z H z * S.Z H z' = S.Z H (z + z') := by
  rw [Z, Z, ← blockDiagonal_mul, Z]
  exact congrArg blockDiagonal (funext fun _ => S.ZB_mul z z')
lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl
lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)
lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]
lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]
lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : (Matrix.map a.val (Int.castRingHom L.Zn)) = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]
lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]
end System
namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)
public def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2
public def wire := L.inflate (S.bare c a)
lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    simp [bare, HB, hBlock, he, one_apply]
  · rw [if_neg he]
    simp [he]
lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]
end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- Exponential.Probe.Primes
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
open Polynomial Filter
open Real (exp log)
section PolynomialValues
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩
end PolynomialValues
section Support
open IntermediateField
variable (E : Type*) [Field E] [NumberField E]
theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩
end Support
section Euler
public def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
variable {d : ℕ}
theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))
theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))
theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)
end Euler
theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn
end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
theorem Windows.assemblyStep : Windows := PrimeArgument.windows
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- Exponential.Lift.Grid
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox Fintype
open scoped Kronecker
lemma Book.rank_waste (b : Book)
    {A B : Matrix b.Leaf b.Leaf ℂ}
    (h : ∀ i j, b.Good i → A i j = B i j) :
    RankErr b.waste A B := by
  refine RankErr.of_rows (fun i => ¬ b.Good i) (by simpa only [not_not] using h) ?_
  rw [Book.waste, div_mul_cancel₀ _ (by positivity)]
lemma Book.rank_Z (b : Book) (w : b.τ → ℂ) :
    RankErr b.waste (b.Z w)
      (1 ⊗ₖ piKronecker (fun i => Grid.shift b.m (w i))) := by
  refine b.rank_waste (fun i j hi => ?_)
  simp [b.Z_good _ hi, piKronecker_apply, Grid.shift_apply]
namespace Layout
variable (L : Layout)
public abbrev Line := Fin L.m × L.Pad
public abbrev Model (D : Type) := L.book.Lower × (L.Cell → D)
public def joinReg : L.Model L.Line ≃ L.Reg where
  toFun := fun (a,x) => ((a,fun c => (x c).1),fun c => (x c).2)
  invFun := fun ((a,n),p) => (a,fun c => (n c,p c))
  left_inv _ := rfl
  right_inv _ := rfl
variable {D : Type}
public def onCells (a : L.Cell → Matrix D D ℂ) : Matrix (L.Model D) (L.Model D) ℂ :=
  1 ⊗ₖ piKronecker a
lemma onCells_apply (a : L.Cell → Matrix D D ℂ) (i j) :
    L.onCells a i j = if i.1 = j.1 then ∏ c, a c (i.2 c) (j.2 c) else 0 := by
  simp [onCells, one_apply, piKronecker_apply]
lemma onCells_diagonal [DecidableEq D] (w : L.Cell → D → ℂ) :
    L.onCells (fun c => diagonal (w c)) = diagonal (fun i => ∏ c, w c (i.2 c)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [onCells_apply, diagonal_apply, Finset.prod_ite_zero, ← funext_iff, ite_and]
variable [Fintype D] (g : Coord L.Line D ℂ)
public def modelGrid : Coord (L.Model L.Line) (L.Model D) ℂ :=
  (Coord.refl ℂ _).kronecker (Coord.piKronecker fun _ => g)
public def grid : Coord L.Reg (L.Model D) ℂ :=
  (L.modelGrid g).reindex L.joinReg (.refl _)
lemma grid_small {e : ℝ} (h : g.Small e) :
    (L.grid g).Small (card L.Cell * e) := by
  have hp := Coord.piKronecker_small (fun _ : L.Cell => h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rw [grid, modelGrid, ← zero_add (_ * _)]
  exact (Coord.refl_small.kronecker hp).reindex _ _
lemma grid_symm :
    (L.grid g).symm =
      ((Coord.refl ℂ _).kronecker
        (Coord.piKronecker fun _ : L.Cell => g.symm)).reindex (.refl _) L.joinReg := rfl
lemma grid_decode (a : L.Cell → Matrix L.Line L.Line ℂ) :
    (L.grid g).symm.change (L.grid g).symm (reindex L.joinReg L.joinReg (L.onCells a)) =
      L.onCells fun c => g.symm.change g.symm (a c) := by
  rw [grid_symm, Coord.reindex_change, reindex_refl_refl, onCells, Coord.kronecker_change,
    Coord.refl_change, Coord.piKronecker_change, onCells]
namespace System
variable {L} (S : L.System)
public def step (v : L.T → ℤ) : Matrix L.Line L.Line ℂ :=
  Grid.shift L.m (S.ℓ ⬝ᵥ fun i => v i) ⊗ₖ S.p (S.twist.val *ᵥ fun i => v i)
variable (z : L.ZDir ℤ)
lemma step_cell (c : L.Cell) :
    S.step (L.cell z c) =
      Grid.shift L.m ((S.liftZ z).vec c) ⊗ₖ
        S.p (L.cell (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) c) := by
  rw [step, turn, cell_repeatRows]
  have h : (S.liftZ z).vec c = S.ℓ ⬝ᵥ fun i => (L.cell z c i : ℤ) :=
    L.sense_mul _ _ _ _
  rw [h]
  rfl
lemma ZB_rank :
    RankErr L.book.waste (S.ZB z)
      (reindex L.joinReg L.joinReg (L.onCells fun c => S.step (L.cell z c))) := by
  rw [ZB, zBlock]
  have hr := (L.book.rank_Z (S.liftZ z).vec).kronecker_right
    (L.padAll S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))))
  refine (congrArg (RankErr _ _) ?_).mp hr
  ext ⟨⟨a,n⟩,p⟩ ⟨⟨b,m⟩,q⟩
  simp [padAll, piKronecker_apply, onCells, joinReg, step_cell,
    Finset.prod_mul_distrib, mul_assoc]
lemma decode_ZB (e : ℝ) {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.grid g).symm.change (L.grid g).symm (S.ZB z)) (L.onCells w) := by
  refine ((S.ZB_rank z).change _ _).trans ?_
  rw [grid_decode]
  have hp := RankErr.piKronecker h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  exact hp.kronecker_left _
end System
public def refBasis (H : Type) [DecidableEq H] [Fintype H] :
    Coord (L.State H) (L.Model D × L.Shell H) ℂ :=
  Coord.blockDiagonal fun _ => L.grid g
variable (H : Type) [DecidableEq H] [Fintype H]
lemma refBasis_small {e : ℝ} (h : g.Small e) :
    (L.refBasis g H).Small (card L.Cell * e) :=
  Coord.blockDiagonal_small fun _ => L.grid_small g h
namespace System
variable {L}
lemma decode_Z (S : L.System) (z : L.ZDir ℤ) (e : ℝ)
    {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.refBasis g H).symm.change (L.refBasis g H).symm (S.Z H z))
      (blockDiagonal fun _ => L.onCells w) := by
  rw [refBasis, blockDiagonal_symm, Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => S.decode_ZB g z e h
end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- Exponential.Lift.Tile
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
open Matrix MatrixApprox Fintype
public structure Chart (L : Layout) (H : Type) where
  tile : H → GL L.V ℤ
  F : H → GL L.V L.Zn
  q : L.V → ℕ
  positive : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ L.n
namespace Chart
variable {L : Layout} {H : Type} (C : L.Chart H) (S : L.System)
public def center (h : H) :=
  GeneralLinearGroup.map (Int.castRingHom L.Zn) (C.tile h)⁻¹ * C.F h
lemma center_val (h) :
    (C.center h).val = (Matrix.map (C.tile h)⁻¹.val (Int.castRingHom L.Zn)) * (C.F h).val := rfl
lemma center_inv_val (h) :
    (C.center h)⁻¹.val = (C.F h)⁻¹.val * (Matrix.map (C.tile h).val (Int.castRingHom L.Zn)) := by
  rw [center, _root_.mul_inv_rev, map_inv, inv_inv]
  rfl
variable (s : L.Shell H)
public def yLoc : L.YDir L.Zn := (C.center s.2).val * s.1.2
public def lo : L.YDir ℤ :=
  .of fun i j => Carry.low (C.q i) (C.yLoc s i j)
public def hi : L.YDir L.Zn := C.yLoc s - (Matrix.map (C.lo s) (Int.castRingHom L.Zn))
public def xLoc : L.XDir L.Zn := S.turn⁻¹.val * s.1.1 * (C.center s.2)⁻¹.val
public def repX : L.XDir ℤ := (C.xLoc S s).map fun z => (z.val : ℤ)
lemma lo_lt (i j) : (C.lo s i j).natAbs < C.q i := by
  have := Carry.low_lt (C.positive i) (C.yLoc s i j)
  have := Carry.low_nonneg (C.positive i) (C.yLoc s i j)
  rw [lo, of_apply]
  omega
lemma hi_add_lo :
    C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn)) = C.yLoc s := sub_add_cancel ..
public def here : Coord L.Reg L.Reg ℂ :=
  .ofRightInv
    (S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)))
    (S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹)) (by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul,
        add_neg_cancel, System.XB_zero, Matrix.one_mul,
        ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_neg_cancel, System.YB_zero,
        Matrix.one_mul, System.HB_mul, mul_inv_cancel, System.HB_one])
lemma here_mat :
    (C.here S s).mat =
      S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)) := rfl
lemma here_inv :
    (C.here S s).inv =
      S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹) := rfl
public def edge (j i : H) := C.tile j * (C.tile i)⁻¹
private lemma undo {t : L.Shell H} {a b}
    (e : a * (C.here S s).mat = (C.here S t).mat * b) :
    (C.here S t).symm.change (C.here S s).symm a = b := by
  symm
  rw [← Coord.change_eq_iff, Coord.change_eq_iff_comm]
  exact e.symm
lemma here_edge (t : L.Shell H) (hs : t.1 = s.1) (hc : C.center t.2 = C.center s.2) :
    (C.here S t).symm.change (C.here S s).symm (S.HB (C.edge t.2 s.2)) = 1 := by
  apply undo
  rw [here_mat, here_mat, ← Matrix.mul_assoc, System.HB_mul, edge,
    inv_mul_cancel_right, Matrix.mul_one]
  simp only [hi, lo, yLoc, repX, xLoc, hs, hc]
variable (y : L.YDir ℤ)
public def yStep (h : H) := (C.tile h)⁻¹.val * y
lemma yLoc_permY :
    C.yLoc (L.permY C.F y s) = C.yLoc s + (Matrix.map (C.yStep y s.2) (Int.castRingHom L.Zn)) := by
  simp [yLoc, permY, dy, yStep, center_val, Matrix.mul_add, Matrix.map_mul,
    Matrix.mul_assoc, -Int.coe_castRingHom]
public abbrev GoodY (y : L.YDir ℤ) (s : L.Shell H) :=
  C.lo (L.permY C.F y s) = C.lo s + C.yStep y s.2
lemma badY_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    (card {s // ¬ C.GoodY y s} : ℝ) ≤ card L.Axis * r * card (L.Shell H) := by
  refine Carry.many (L.permY C.F y) (fun s => (C.yLoc s).vec) (fun s => (C.yStep y s.2).vec)
    ?_ (fun _ => rfl) (fun i => C.q i.2) (fun _ => C.positive _) (fun _ => C.upper _)
    (fun _ _ => hr ..) ?_
  · intro s i
    rw [yLoc_permY]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)
lemma here_Y (hs : C.GoodY y s) :
    (C.here S (L.permY C.F y s)).symm.change (C.here S s).symm (S.YB y) = 1 := by
  have hhi : C.hi (L.permY C.F y s) = C.hi s := by
    rw [hi, yLoc_permY, hs, Matrix.map_add, add_sub_add_right_eq_sub, hi]
    exact _root_.map_add _
  have e : S.YB y * S.HB (C.tile s.2) = S.HB (C.tile s.2) * S.YB (C.yStep y s.2) := by
    rw [System.HB_YB, yStep, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  apply undo
  rw [here_mat, here_mat, hhi, hs, Matrix.mul_one, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_comm]
  rfl
variable (x : L.XDir ℤ)
public def xStep (h : H) := x * (C.tile h).val
lemma xLoc_permX :
    C.xLoc S (S.permX C.F x s) = C.xLoc S s + (Matrix.map (C.xStep x s.2) (Int.castRingHom L.Zn)) := by
  simp only [xLoc, center_inv_val]
  simp [System.permX, System.dx, xStep, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
public abbrev GoodX (x : L.XDir ℤ) (s : L.Shell H) :=
  C.repX S (S.permX C.F x s) = C.repX S s + C.xStep x s.2
lemma badX_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n) :
    (card {s // ¬ C.GoodX S x s} : ℝ) ≤ card (L.V × L.Lens) * r * card (L.Shell H) := by
  refine Carry.many_full (S.permX C.F x) (fun s => (C.xLoc S s).vec)
    (fun s => (C.xStep x s.2).vec) ?_ (fun _ => rfl) (fun _ _ => hr ..) ?_
  · intro s i
    rw [xLoc_permX]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)
public def kick (x : L.XDir ℤ) (s : L.Shell H) := C.xStep x s.2 * C.lo s
lemma here_X (hs : C.GoodX S x s) :
    (C.here S (S.permX C.F x s)).symm.change (C.here S s).symm
      (S.XB x ((C.F s.2).val * s.1.2)) = S.ZB (C.kick x s) := by
  have e : (C.F s.2).val * s.1.2 =
      (Matrix.map (C.tile s.2).val (Int.castRingHom L.Zn)) * (C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn))) := by
    rw [hi_add_lo, yLoc, center_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv]
    simp
  apply undo
  rw [here_mat, here_mat, hs, e, ← Matrix.mul_assoc, System.XB_HB, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.XB _ _), System.XB_YB]
  simp only [Matrix.mul_assoc]
  rw [System.ZB_XB, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul, add_comm]
  rw [← Matrix.mul_assoc x]
  rfl
variable [Fintype H] [DecidableEq H]
variable {M : Type} [Fintype M] [DecidableEq M] (g : Coord L.Reg M ℂ)
public def basis : Coord (L.State H) (M × L.Shell H) ℂ :=
  Coord.blockDiagonal fun t => (C.here S t).comp g
lemma decode_Y {r : ℝ} (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    RankErr (card L.Axis * r)
      ((C.basis S g).symm.change (C.basis S g).symm (S.Y C.F y))
      (route (L.permY C.F y) (fun _ => 1)) := by
  rw [basis, blockDiagonal_symm, System.Y_eq, blockDiagonal_change_route, ← add_zero (_ * r)]
  refine route_good _ _ (C.badY_count y hr) le_rfl (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
    C.here_Y S t y ht, Coord.change_one]
  exact RankErr.refl _
omit [DecidableEq M] in
lemma decode_X {r e : ℝ} (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n)
    (he : 0 ≤ e) {w : L.Shell H → Matrix M M ℂ}
    (hw : ∀ s, RankErr e (g.symm.change g.symm (S.ZB (C.kick x s))) (w s)) :
    RankErr (card (L.V × L.Lens) * r + e)
      ((C.basis S g).symm.change (C.basis S g).symm (S.X C.F x))
      (route (S.permX C.F x) w) := by
  rw [basis, blockDiagonal_symm, System.X_eq, blockDiagonal_change_route]
  refine route_good _ _ (C.badX_count S x hr) he (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change, C.here_X S t x ht]
  exact hw t
lemma decode_wire (c : Matrix H H ℂ)
    (hc : ∀ j i, c j i ≠ 0 → C.center j = C.center i) :
    (C.basis S g).symm.change (C.basis S g).symm (S.wire c C.edge) =
      (.of fun (b,t) (a,s) => if t.1 = s.1 ∧ b = a then c t.2 s.2 else 0) := by
  refine block_ext fun t s => ?_
  rw [basis, blockDiagonal_symm, blockAt_blockDiagonal_change, System.blockAt_wire]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    by_cases h : c t.2 s.2 = 0
    · rw [h, zero_smul, Coord.change_zero]
      ext
      simp [h]
    · rw [Coord.change_smul, Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
        C.here_edge S s t he (hc _ _ h), Coord.change_one]
      ext
      simp [he, one_apply]
  · rw [if_neg he, Coord.change_zero]
    ext
    simp [he]
end Chart
end OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
end
end
end

-- Exponential.Braid.Channel
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
variable {X : Type} {V : View X} {F : X → ℂ} {p : ℝ}
namespace Bill
open Filter Topology in
theorem limit {G : ℝ → X → ℂ} (ht : ∀ x, Tendsto (fun t => G t x) atTop (𝓝 (F x)))
    (h : ∀ t, Bill V (G t) p) : Bill V F p := by
  constructor
  intro Y _ L H k r hk hr
  exact (isClosed_tp L _).mem_of_tendsto
    (f := fun t y => H y * G t (k y)) (b := atTop)
    (tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.mul (ht (k y)))
    (Eventually.of_forall fun t => (h t).bound hk hr)
theorem broadcast {T : Set Plane} (hT : T.Finite) {w : ℝ} (hw : Width T w)
    {Y : Type} [Finite Y] {f : X → Y}
    {s : Plane} (hf : V.Has s f) (hs : s ∈ T)
    (k : ∀ W : View X, W.More V → (∀ t ∈ T, W.Has t f) → Bill W F p) :
    Bill V F (w * logCard Y + p) := by
  let := hT.fintype
  let site : Option T → Plane := fun o => Option.elim o s Subtype.val
  let tuple (z : X × (T → Y)) : Option T → Y := fun o => Option.elim o (f z.1) z.2
  refine tell (Layout.shared Subtype.val Y) (fun x (_ : T) => f x) ?_
    (k _ (V.plus_more ..) (fun t h _ _ _ _ e => e.2 ⟨t, h⟩ rfl))
  have hb : Bill (View.original (Layout.shared site Y)) (shared _ _ _) (w * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact hw.tp site (by rintro (_|t); exact hs; exact t.2) Y
  refine (hb.pull tuple (fun _ _ => trivial) ?_).congr ?_
  · rintro _ x y hx hy e (_|t) rfl
    · exact hf hx hy e.1
    · exact e.2 t rfl
  · intro z _
    simp [shared, tuple, Option.forall, funext_iff]
    grind
end Bill
theorem Bill.duo {A B C : Type} [Finite A] [Finite B]
    {s t u : Plane} {x : X → A} {y : X → B} {z : X → C}
    (hx : V.Has s x) (hy : V.Has t y) (hz : V.Has u z)
    (K : C → A → B → ℂ) :
    Bill V (fun q => K (z q) (x q) (y q))
      (dist s u * logCard A + dist t u * logCard B) := by
  exact send hx u fun _ i hx' =>
    kernel (hy.more i) ((hz.more i).pair hx') (fun y zx => K zx.1 zx.2 y)
variable {n : ℕ}
namespace Slip
variable [NeZero n]
private def fee (u : Slip n) (o a r t : Plane) :=
  (dist o a + dist a r + dist r t) * logCard u.Front + dist o t * logCard u.Chord
variable {o a r t : Plane}
private theorem single (u : Slip n) {x y w z m : X → Digit n}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (fee u o a r t) := by
  refine Bill.limit (fun q => u.protocol ..) ?_
  intro b
  have ho := hx.pair hmo
  have hr := hy.pair hmr
  have hb := (Bill.of_has (ho.map (Function.uncurry (u.kernelO b)))).mul_has
    (hr.map (Function.uncurry (u.kernelR b)))
  have h₁ := Bill.duo (ho.map (Function.uncurry u.oa)) (hr.map (Function.uncurry u.ra))
    hw (u.kernelA b)
  have h₂ := Bill.duo (hx.map u.v) (hr.map (Function.uncurry u.rt)) hz (u.kernelT b)
  refine ((hb.mul h₁).mul h₂).mono ?_
  rw [fee, dist_comm r a, u.logCard_last]
  exact le_of_eq (by ring)
variable {e : ℕ}
private theorem stack (u : Slip n) {x y w z m : X → Digs n e}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (e * fee u o a r t) := by
  let c (i : Fin e) (d : Digs n e) := d i
  refine ((Bill.prod (s := Finset.univ) fun i _ =>
    u.single (hx.map (c i)) (hy.map (c i)) (hw.map (c i)) (hz.map (c i))
      (hmo.map (c i)) (hmr.map (c i))).mono (by simp)).congr ?_
  intro q _
  rw [Finset.prod_boole]
  simp [funext_iff, c, forall_and]
private theorem relay (u : Slip n) {x m : X → Digs n e}
    (hx : V.Has o x) (hmo : V.Has o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has a (fun q => x q + m q) →
      W.Has r x → W.Has t x → Bill W F p) :
    Bill V F (e * fee u o a r t + p) := by
  let T := Layout.triple r a t (Digs n e)
  refine Bill.tell T (fun q => (x q, x q + m q, x q)) ?_
    (k _ (V.plus_more ..) (fun _ _ _ _ h => h.2.2.1 rfl)
      (fun _ _ _ _ h => h.2.1 rfl) (fun _ _ _ _ h => h.2.2.2 rfl))
  have hy : (V.add T).Has r (fun q => q.2.1) := fun _ _ _ _ h => h.2.1 rfl
  have hw : (V.add T).Has a (fun q => q.2.2.1) := fun _ _ _ _ h => h.2.2.1 rfl
  have hz : (V.add T).Has t (fun q => q.2.2.2) := fun _ _ _ _ h => h.2.2.2 rfl
  refine (u.stack hx.up hy hw hz hmo.up hmr.up).congr ?_
  rintro ⟨q, y, w, z⟩ _
  simp [eq_comm]
end Slip
namespace Shape
public def τ (s : ℕ) : ℝ := (s : ℝ)^(-6 : ℤ)
public def rate (P : Shape) (g : Scene) (s : ℕ) := g.wa + 1000 * τ s * P.h^2
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
theorem τ_nonneg : 0 ≤ τ s := by unfold τ; positivity
theorem τ_eq_sq : τ s = (delta s)^2 := by
  rw [τ, zpow_neg, zpow_ofNat, delta, inv_pow, ← pow_mul]
include R
namespace Regime
theorem eps_le_τ : eps s ≤ τ s :=
  zpow_le_zpow_right₀ R.one_le (by decide)
theorem τ_le : τ s ≤ 1 :=
  (zpow_le_zpow_right₀ R.one_le (by decide : (-6:ℤ) ≤ 0)).trans_eq (zpow_zero _)
omit R in
private theorem route_est {d c w h τ L T v front chord : ℝ}
    (hd₀ : 0 ≤ d) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hT₀ : 0 ≤ T) (hv₀ : 0 ≤ v)
    (hh : h ≤ 1/100) (hτ : τ ≤ 1) (hc : c ≤ 5) (hw : w ≤ c + 50 * h)
    (hd : d + c ≤ 2 * w + 50 * τ * h)
    (wide : 1 ≤ τ * L) (hT : T ≤ 2 * τ * L) (hv : v ≤ h)
    (hf : front ≤ L + 2 * T + 4 * v)
    (hg : chord ≤ L - 2 * T + v) :
    d * front + c * chord ≤ (w + 1000 * τ * h) * (2 * L) := by
  have gd : d - c ≤ 150 * h := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_right hτ hh₀]
  have gd' : 4 * d + c ≤ 60 := by linarith only [gd, hc, hh]
  have gT := mul_le_mul gd hT hT₀ (by positivity)
  have gv := mul_le_mul gd' hv hv₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hf hd₀, mul_le_mul_of_nonneg_left hg hc₀,
    mul_le_mul_of_nonneg_right hd hL, gT, gv, hh₀, mul_le_mul_of_nonneg_right wide hh₀]
variable [NeZero n]
private theorem slip {r : Plane} (hr : r = g.b ∨ r = g.r) :
    ∃ u : Slip n, u.fee g.o g.a r g.t ≤ P.rate g s * (2 * Real.log n) := by
  have hs : (8:ℝ) ≤ (s : ℝ)^30 := by
    exact le_trans (by linarith only [R.large])
      (pow_le_pow_right₀ R.one_le (by decide : 1 ≤ 30))
  have hN : (8:ℝ) ≤ P.N := hs.trans R.size
  have hone : 1 ≤ Real.log P.N := one_le_log (by linarith only [hN])
  have hL := Real.log_natCast_nonneg n
  have big : 8 * Real.log P.N ≤ Real.log n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hone)).trans
      ((le_div_iff₀ (pow_pos R.pos _)).mp R.digits)
  obtain ⟨u, hu, ht, hT⟩ := Slip.exists_slip P.N (by linarith only [hN]) big
  have hw : Real.log P.N ≤ τ s * Real.log n :=
    le_trans (by rw [eps_eq, ← div_eq_inv_mul]; exact R.digits)
      (mul_le_mul_of_nonneg_right R.eps_le_τ hL)
  refine ⟨u, route_est (v := 1 / u.t) (by positivity) dist_nonneg (sq_nonneg _) hL
    (Real.log_natCast_nonneg u.t) (by positivity) ?_
    R.τ_le R.dist_ot_le R.toGood.wa_le ?_
    (hone.trans hw) (by linarith only [hT, hw]) ?_ ?_ (u.chord_bound hu)⟩
  · nlinarith only [R.h_le, P.h_nonneg]
  · rw [Scene.wa, perim3, dist_comm g.t g.o, R.dist_at, τ_eq_sq]
    rcases hr with rfl|rfl
    · linarith only [R.dist_ab, R.dist_bt, mul_nonneg (sq_nonneg (delta s)) (sq_nonneg P.h)]
    · linarith only [R.detour]
  · rw [h, inv_pow, Real.sq_sqrt R.N_pos.le, ← one_div]
    exact one_div_le_one_div_of_le R.N_pos ht
  · rw [← mul_div_assoc, mul_one]
    exact u.front_bound hu
theorem relay {r : Plane} (hr : r = g.b ∨ r = g.r)
    {e : ℕ} {x m : X → Digs n e}
    (hx : V.Has g.o x) (hmo : V.Has g.o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => x q + m q) →
      W.Has r x → W.Has g.t x → Bill W F p) :
    Bill V F (P.rate g s * logCard (Digs n e) + p) := by
  obtain ⟨u, h⟩ := R.slip hr
  refine (u.relay hx hmo hmr k).mono ?_
  rw [logCard_digs, mul_left_comm]
  gcongr
end Regime
end Shape
variable {I K : Type}
public def Mask.follow (L : Mask n I K) := logCard (Digs n L.e) + logCard (Digs n L.f)
namespace Shape
public def channel (P : Shape) (g : Scene) (s : ℕ) (L : Mask n I K) :=
  g.wb * logCard L.C + g.wr * logCard L.D + P.rate g s * L.follow
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
include R
namespace Regime
theorem width : Width (P.layout g).supp 100 := by
  refine ((width_polygon (n := 4) ![g.o, g.t, g.a, g.b, g.w]).subset
    ((P.supp_layout g).trans ?_)).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim, Fin.sum_univ_succ]
    rw [dist_comm g.t g.a, dist_comm g.b g.w]
    linarith only [R.dist_ab, R.dist_at, R.dist_wb, R.dist_wt, R.dist_ot_le,
      dist_triangle g.w g.t g.o, dist_comm g.o g.t]
theorem quad : Width {g.o, g.r, g.b, g.t} g.wb := by
  have h := width_quad g.o g.r g.b g.t
  rw [R.split] at h
  exact h
theorem transmit [NeZero n] (L : Mask n I K) {i : X → I} {j : X → K}
    (hi : V.Has g.o i) (ho : V.Has g.o j) (hr : V.Has g.r j) (hb : V.Has g.b j)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => L.front (j q) (i q)) →
      W.Has g.b (fun q => L.back (i q)) → W.Has g.t i → Bill W F p) :
    Bill V F (P.channel g s L + p) := by
  rw [channel, Mask.follow, mul_add]
  simp only [add_assoc]
  refine Bill.broadcast (by simp) R.quad (hi.map L.c) (by simp) fun _ u hc => ?_
  refine Bill.broadcast (by simp) (width_triangle g.o g.r g.t)
    ((hi.more u).map L.d) (by simp) fun _ v hd => ?_
  have vu := v.trans u
  have cb := (hc g.b (by simp)).more v
  let μ := Function.uncurry L.μ
  refine R.relay (.inl rfl) ((hi.more vu).map L.E)
    (((ho.pair (hi.map L.c)).more vu).map μ)
    (((hb.more vu).pair cb).map μ)
    fun _ w ae be te => ?_
  let ν (z : K × L.C × L.D) := L.ν z.1 z.2.1 z.2.2
  have rr := ((hc g.r (by simp)).more v).pair (hd g.r (by simp))
  refine R.relay (.inr rfl) ((hi.more (w.trans vu)).map L.F)
    (((ho.pair ((hi.map L.c).pair (hi.map L.d))).map ν).more (w.trans vu))
    ((((hr.more vu).pair rr).map ν).more w)
    fun _ z af _ tf => ?_
  have zw := z.trans w
  refine k _ (zw.trans vu) ((ae.more z).pair af) ((cb.more zw).pair (be.more z)) ?_
  have ct := (hc g.t (by simp)).more (zw.trans v)
  have dt := (hd g.t (by simp)).more zw
  exact fun _ _ hx hy e => L.inj (ct.pair (dt.pair ((te.more z).pair tf)) hx hy e)
variable {L : Mask n I K} (H : L.Valid s (logCard P.A) P.N)
include H
private theorem gain :
    (s : ℝ)^(-5 : ℤ) ≤ (g.wb - g.wr) * logCard L.D := by
  calc
    _ = delta s / (s : ℝ)^2 := by
      rw [delta, zpow_neg, zpow_ofNat, show 5 = (3:ℕ)+2 from rfl, pow_add, mul_inv,
        div_eq_mul_inv]
    _ = (delta s * P.h^2) * (P.N / (s : ℝ)^2) := by
      rw [← mul_div_assoc, mul_assoc, R.sq_mul, mul_one]
    _ ≤ (delta s * P.h^2) * logCard L.D :=
      mul_le_mul_of_nonneg_left H.saving (mul_nonneg delta_nonneg (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [R.gap]) (logCard_nonneg _)
omit R in
private theorem follow_le : L.follow ≤ logCard P.A + P.N * eps s := by
  rw [eps_eq, ← div_eq_mul_inv]
  exact H.budget
private theorem detour_loss :
    1000 * τ s * P.h^2 * L.follow ≤ 2000 * τ s := by
  have a : logCard P.A ≤ P.N := le_add_of_nonneg_right (logCard_nonneg _)
  have hf : L.follow ≤ 2 * P.N := by
    linarith only [a, follow_le H, mul_le_mul_of_nonneg_left R.eps_le R.N_pos.le]
  have ht : 0 ≤ τ s := τ_nonneg
  calc
    _ ≤ 1000 * τ s * P.h^2 * (2 * P.N) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 2000 * τ s * (P.h^2 * P.N) := by ring
    _ = _ := by rw [R.sq_mul, mul_one]
omit H in
private theorem overhead {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 50 * P.h^2)
    (hx : x ≤ P.N * eps s) : c * x ≤ 50 * eps s := by
  calc
    _ ≤ c * (P.N * eps s) := mul_le_mul_of_nonneg_left hx hc
    _ ≤ (50 * P.h^2) * (P.N * eps s) :=
      mul_le_mul_of_nonneg_right hc' (mul_nonneg R.N_pos.le eps_nonneg)
    _ = _ := by rw [mul_assoc, ← mul_assoc (P.h^2), R.sq_mul, one_mul]
omit H in
theorem wb_le : g.wb ≤ 10 := by
  have h : P.h^2 ≤ 1/100 := by nlinarith only [P.h_nonneg, R.h_le]
  linarith only [R.toGood.wb_le_wa, R.toGood.wa_le, R.dist_ot_le, h]
theorem channel_bound (hi : logCard I ≤ P.N * (1 + eps s)) :
    P.channel g s L ≤ dist g.o g.t * logCard I +
      (g.wa - g.wb) * logCard P.A + (g.wb - dist g.o g.t) * P.N +
      110 * eps s + 2000 * τ s - (s : ℝ)^(-5 : ℤ) := by
  have hpad : logCard L.C + logCard L.D + L.follow ≤ logCard I + eps s := by
    rw [Mask.follow, ← add_assoc]
    exact H.padding
  have hc := g.chord_le_wb
  have hw : 0 ≤ g.wb := dist_nonneg.trans hc
  have h₁ : (g.wa - g.wb) * (L.follow - logCard P.A) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr R.toGood.wb_le_wa) (by linarith only [R.toGood.wa_le, hc])
      (by linarith only [follow_le H])
  have h₂ : (g.wb - dist g.o g.t) * (logCard I - P.N) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr hc) (by linarith only [R.toGood.wb_le_wa, R.toGood.wa_le])
      (by linarith only [hi])
  rw [channel, rate]
  have hwε := mul_le_mul_of_nonneg_right R.wb_le (eps_nonneg (s := s))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hpad hw, hwε, R.gain H, R.detour_loss H]
omit H in
private theorem margin :
    233 * eps s + 2000 * τ s + (s : ℝ)^(-7 : ℤ) ≤ (s : ℝ)^(-5 : ℤ) := by
  have k : 2234 * τ s ≤ (s : ℝ)^(-5 : ℤ) := R.absorb (by norm_num) (by decide)
  have h : (s : ℝ)^(-7 : ℤ) ≤ τ s := zpow_le_zpow_right₀ R.one_le (by decide)
  linarith only [h, k, R.eps_le_τ]
theorem channel_budget {m z : ℝ} (hi : logCard I ≤ P.N * (1 + eps s))
    (hm : m ≤ P.N / (s : ℝ)^30) (hd : logCard P.Msg = logCard I + (m + z)) :
    5 * logCard P.Rail + 3 * eps s +
      (((dist g.o g.t + 100 * P.h^2) * m + P.channel g s L) +
        (dist g.o g.t * z + 20 * eps s))
      ≤ P.aim g - (s : ℝ)^(-7 : ℤ) := by
  have hu : (50 * P.h^2) * m ≤ 50 * eps s :=
    R.overhead (by positivity) le_rfl (by rw [eps_eq, ← div_eq_mul_inv]; exact hm)
  have hv := R.channel_bound H hi
  rw [N] at hv
  rw [R.aim_eq, hd]
  linarith only [hu, hv, R.margin]
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Instructions.KernelHeight
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Arith Emb
open Real (exp log)
variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
theorem Arith.Emb.Budget.exists_factorial (D : ℕ) :
    ∃ f : Emb F → ℝ, Budget f (D * log D) ∧
      ∀ v : Emb F, ∀ k ≤ D, v.abv (k.factorial : F)⁻¹ ≤ exp (f v) := by
  have ha : 0 ≤ D * log D := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hb (v : Emb F) (n : ℕ) (hn : n ≤ D.factorial) :
      v.abv n ≤ exp (v.arch (D * log D)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hn.trans (Nat.factorial_le_pow D))
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) (Real.le_exp_log _) _)
  refine ⟨_, (Budget.arch ha).sub_log (fun v => hb v D.factorial le_rfl), ?_⟩
  intro v k hk
  obtain ⟨n,hn⟩ := Nat.factorial_dvd_factorial hk
  have hle : n ≤ D.factorial := Nat.le_of_dvd D.factorial_pos (by rw [hn]; simp)
  have hd : (D.factorial : F) ≠ 0 := by exact_mod_cast D.factorial_ne_zero
  rw [show (k.factorial : F)⁻¹ = n / (D.factorial : F) by
    field_simp [Nat.factorial_ne_zero]
    rw [hn,Nat.cast_mul]]
  exact v.abv_div_le (hb v n hle) _
namespace Exponential.Instructions.Kernel
open MatrixApprox
variable {K W : Type*} [Finite K] [Finite W]
theorem height_bound (u : K → ℕ) (w : W → F) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatHeight (C * P + 3 * P * log P) (fun x => raw u P (w x)) := by
  let z (x : K × K) := (shift u x.1 x.2 : F)⁻¹
  let y (x : W × K × K) := -(shift u x.2.1 x.2.2 : F) * w x.1
  refine ⟨11 + 3 * (affineHeight z + affineHeight y + log 3), fun P hP => ?_⟩
  let D := 3 * P
  obtain ⟨f, hf, hfac⟩ := Budget.exists_factorial (F := F) D
  have hb := (Budget.logsAff (Set.finite_range z)).const_mul (Nat.cast_nonneg D)
  have ht := (Budget.logsAff (Set.finite_range y)).const_mul (Nat.cast_nonneg D)
  have hd := Budget.arch (K := F) (Nat.cast_nonneg D)
  have hg := (hd.add hb).add (hd.add (ht.add hf))
  refine ⟨_, ((Budget.arch (Nat.cast_nonneg P)).add
    ((Budget.arch (by positivity : 0 ≤ 4*(P : ℝ))).add hg)).mono ?_, ?_⟩
  · have : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [show (D : ℝ) = 3*P from by simp [D], Real.log_mul (by norm_num) this.ne']
    exact le_of_eq (by ring)
  have he (r : ℝ) : r ≤ exp r := by linarith [Real.add_one_le_exp r]
  intro v x i j
  simp only [raw, base, entry, trunc, Matrix.of_apply]
  apply v.abv_sum_le_of_card
  · rw [Finset.card_univ,Fintype.card_fin]
    exact he _
  intro t _
  apply v.abv_mul_le
  · apply v.abv_intCast_le
    rw [← Complex.norm_intCast]
    exact pascalInv_small P i.1 t
  have hle : P + t.val + j.1.val + 1 ≤ D := by unfold D; omega
  apply v.abv_mul_le
  · apply v.abv_mul_le
    · rw [← Int.cast_natCast]
      apply v.abv_intCast_le
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (by exact_mod_cast (Nat.le_of_succ_le hle)))
    · exact (v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range z) (i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (v.logsAff_nonneg (Set.finite_range z))))
  · apply v.abv_sum_le_of_card
    · rw [Finset.card_range]
      exact (Nat.cast_le.mpr hle).trans (he _)
    intro k hk
    have hk' := (Finset.mem_range.mp hk).le.trans hle
    rw [div_eq_mul_inv]
    exact v.abv_mul_le
      ((v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range y) (x,i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk')
          (v.logsAff_nonneg (Set.finite_range y)))))
      (hfac v k hk')
end Exponential.Instructions.Kernel
end OAI.NumberTheory.Transcendence
end
end
end

-- Exponential.Lift.Budget
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox PolyAction Fintype
open Real (log exp)
open scoped Kronecker
namespace MatrixApprox
open Arith Emb
variable {K m n I J X Y σ τ : Type*}
variable {a b : ℝ}
public inductive Pin [Zero K] [One K] (A : Matrix m n K) : K → Prop where
  | zero : Pin A 0
  | one : Pin A 1
  | entry (i j) : Pin A (A i j)
public inductive ViaAffine (σ τ : Type*) [Fintype σ] (d : ℕ) [CommSemiring K] (A : Matrix m n K) :
    K → Prop where
  | zero : ViaAffine σ τ d A 0
  | one : ViaAffine σ τ d A 1
  | coeff (M : Matrix τ σ K) (u : τ → K)
    (_ : ∀ i j, Pin A (M i j)) (_ : ∀ i, Pin A (u i)) (p q) :
    ViaAffine σ τ d A (affMat d M u p q)
variable [Fintype σ] {d : ℕ}
lemma MatSmall.viaAffine [NormedField K] {A : Matrix m n K} {B : Matrix I J K}
    (h : MatSmall a A) (ha : 0 ≤ a) (hb : ∀ i j, ViaAffine σ τ d A (B i j)) :
    MatSmall (d * (log (card σ + 1) + a)) B := by
  have ha1 := Real.one_le_exp ha
  have hh {z} (hz : Pin A z) : ‖z‖ ≤ exp a := by
    cases hz
    · rw [norm_zero]; exact Real.exp_nonneg _
    · rw [norm_one]; exact ha1
    · apply h
  intro i j
  have hz := hb i j
  generalize B i j = z at *
  cases hz with
  | zero => rw [norm_zero]; exact Real.exp_nonneg _
  | one =>
    rw [norm_one]
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by simp)) ha)
  | coeff M u hM hu p q =>
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact norm_affMat_le ha1 (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q
variable [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma MatHeight.viaAffine {A : X → Matrix m n K} {B : X → Matrix I J K}
    (h : MatHeight a A) (hb : ∀ x i j, ViaAffine σ τ d (A x) (B x i j)) :
    MatHeight (d * (log (card σ + 1) + a)) B := by
  obtain ⟨f,hf,h⟩ := h
  have hn : 0 ≤ log (card σ + 1) := Real.log_nonneg (by simp)
  have g := ((Budget.arch hn).add hf).const_mul (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,g, fun v x i j => ?_⟩
  have hv := Real.one_le_exp (hf.nonneg v)
  have hh {z} (hz : Pin (A x) z) : v.abv z ≤ exp (f v) := by
    cases hz
    · rw [map_zero]; exact Real.exp_nonneg _
    · rw [map_one]; exact hv
    · apply h
  have hz := hb x i j
  generalize B x i j = z at *
  cases hz with
  | zero => rw [map_zero]; exact Real.exp_nonneg _
  | one => rw [map_one]; exact Real.one_le_exp (g.nonneg v)
  | coeff M u hM hu p q =>
    simp only [Real.exp_nat_mul, arch]
    split
    · rw [Real.exp_add, Real.exp_log (by positivity)]
      refine seminorm_affMat_le (by simp) (one_le_mul_of_one_le_of_one_le (by simp) hv)
        (fun i => ?_) p q
      rw [add_mul, one_mul]
      refine add_le_add ?_ (hh (hu i))
      exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hh (hM i j))).trans (by simp)
    · rw [zero_add]
      exact seminorm_affMat_nonarch_le (v.isNonarchimedean ‹_›) (by simp)
        hv (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q
lemma MatHeight.sumElim {A : X → Matrix m n K} {B : Y → Matrix m n K}
    (h : MatHeight a A) (h' : MatHeight b B) : MatHeight (a+b) (Sum.elim A B) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨_,hf.add hg, ?_⟩
  rintro v (x|y) i j
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v y i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
end MatrixApprox
namespace Exponential.Lift
variable {m n K : Type*} [CommSemiring K]
namespace Book
variable (b : Book)
public abbrev Via (A : Matrix m n K) :=
  ViaAffine (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) b.d A
lemma via_act {A : Matrix m n K}
    {g : Matrix b.σ b.σ K} {ℓ : Matrix b.τ b.σ K} {t : K}
    {u : b.σ → K} {v : b.τ → K}
    (hg : ∀ i j, Pin A (g i j)) (hℓ : ∀ i j, Pin A (ℓ i j)) (ht : Pin A t)
    (hu : ∀ i, Pin A (u i)) (hv : ∀ i, Pin A (v i))
    (p q) : b.Via A (b.act g ℓ t u v p q) := by
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp]
    by_cases h : b.raw g ℓ t u v p q = 0
    · rw [h]; exact .zero
    have hq := (b.support g ℓ t u v hp (b.powers q) (MvPolynomial.mem_support_iff.mpr h)).1
    refine ViaAffine.coeff (b.lin g ℓ t) (Sum.elim u v) ?_ ?_ ⟨_,hp⟩ ⟨_,hq⟩
    · rintro (i|i) (j|j)
      · exact hg i j
      · exact Pin.zero
      · exact hℓ i j
      · simp [lin, one_apply]; split <;> [exact ht; exact Pin.zero]
    · rintro (i|i) <;> [exact hu i; exact hv i]
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split
    · exact .one
    · exact .zero
end Book
namespace Layout
variable (L : Layout) {H : Type} [DecidableEq H]
private lemma pin_one {a : Type*} [DecidableEq a] {A : Matrix m n K} (i j : a) :
    Pin A ((1 : Matrix a a K) i j) := by
  rw [one_apply]; split <;> [exact .one; exact .zero]
private lemma pin_copies {a : Type*} [DecidableEq a] {A : Matrix m n K}
    (i : a × m) (j : a × n) : Pin A ((1 ⊗ₖ A) i j) := by
  simp [one_apply]
  split <;> [exact .entry ..; exact .zero]
lemma via_rawX {p : L.PadRule K}
    (hp : ∀ z i j, L.padAll p z i j = 0 ∨ L.padAll p z i j = 1)
    (dx : H → L.XDir L.Zn) (r : L.Shear K) (i j) :
    L.book.Via r (L.rawX p dx r i j) := by
  rw [rawX, route_apply]
  split
  · rw [xBlock, kroneckerMap_apply]
    rcases hp (dx j.2.2 * j.2.1.2) i.1.2 j.1.2 with h | h
    · rw [h, mul_zero]; exact .zero
    rw [h, mul_one]
    apply L.book.via_act pin_one pin_copies .one (fun _ => Pin.zero) (fun _ => Pin.zero)
  · exact .zero
lemma via_rawY (dy : H → L.YDir L.Zn) (v : L.YDir K) (i j) :
    L.book.Via v (L.rawY dy v i j) := by
  rw [rawY, route_apply]
  simp [yBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_one (fun _ _ => Pin.zero) .one _ (fun _ => Pin.zero)
    exact fun k => Pin.entry k.2 k.1
  all_goals exact .zero
lemma System.via_refH {L : Layout} (S : L.System) (a : GL L.V ℤ) (g : Equiv.Perm H) (i j) :
    L.book.Via (S.lin a) (S.refH a g i j) := by
  rw [System.refH, route_apply]
  simp [HB, hBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_copies (fun _ _ => Pin.zero) .one
      (fun _ => Pin.zero) (fun _ => Pin.zero)
  all_goals exact .zero
lemma card_XY :
    card L.XY = L.n ^ (card L.Lens * card L.V + card L.V * card L.Col) := by
  rw [card_prod, pow_add, card_congr (Matrix.of (m := L.Lens)).symm,
    card_congr (Matrix.of (m := L.V)).symm]
  simp only [card_fun, Zn, ZMod.card, pow_mul']
end Layout
end Exponential.Lift
end OAI.NumberTheory.Transcendence
end
end
end

-- Exponential.Lift.Config
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix
public structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000
namespace Config
variable (P : Config)
lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2
public def pages : ℕ := P.B.n ^ Fintype.card P.B.W
public instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩
public abbrev V := Mon P.s.ι P.s.d
public abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
public abbrev T := P.Key × P.V
public abbrev Pad := P.B.M → ZMod P.B.n
public abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages
public abbrev Zn := ZMod P.B.n
public abbrev H := P.deck.H
public abbrev Spine (m : ℕ) := P.H × Fin m
public abbrev Aux := P.L.book.Lower × P.L.XY
public abbrev State (m : ℕ) := P.L.State (P.Spine m)
public abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
public abbrev Model := P.L.Model P.B.Label
public abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m
public def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl
public def wt {m} (t : P.State m) := P.L.book.weight t.1.1
public def wtMax := Fintype.card P.L.Cell * P.pages
lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _
public def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
public def rate := (P.A : ℝ)⁻¹
lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity
lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity
public def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊
section Carrier
public abbrev Gal := GK P.s.F
public def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)
lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl
public def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))
lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl
public def e : P.V → ℤ := evalVec P.s.d 0
public def w : P.V → ℤ := evalVec P.s.d P.s.x
lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _
lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]
public def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x
@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl
public def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩
public def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)
lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]
lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]
public def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)
lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl
public def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
public def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)
lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl
lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl
public def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..
public def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper
public def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F
variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)
lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..
lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]
lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = (Matrix.map (P.move b).val (Int.castRingHom P.Zn)) * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl
lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]
end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- Exponential.Braid.Product
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox
open scoped Classical
public structure Program (P : Shape) (s n : ℕ) where
  I : Type
  M : Type
  Z : Type
  K : Type
  A : Type
  B : Type
  [finI : Fintype I]
  [finM : Fintype M]
  [finZ : Fintype Z]
  [finA : Fintype A]
  [finB : Fintype B]
  [neI : Nonempty I]
  [neM : Nonempty M]
  [neZ : Nonempty Z]
  [neA : Nonempty A]
  [neB : Nonempty B]
  slot : M → K
  mask : Mask n I K
  dim : logCard P.Msg = logCard (I × M × Z)
  label : logCard I ≤ P.N * (1 + eps s)
  work : logCard M ≤ P.N / (s : ℝ)^30
  valid : mask.Valid s (logCard P.A) P.N
  portA : logCard A ≤ √P.N / (s : ℝ)^30
  portB : logCard B ≤ √P.N / (s : ℝ)^30
variable {P : Shape} {s n : ℕ} {g : Scene}
namespace Program
public noncomputable instance _inst_ddcc_finI_1 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finI
public noncomputable instance _inst_ddcc_finM_2 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finM
public noncomputable instance _inst_ddcc_finZ_3 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finZ
public noncomputable instance _inst_ddcc_finA_4 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finA
public noncomputable instance _inst_ddcc_finB_5 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finB
public noncomputable instance _inst_ddcc_neI_6 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neI
public noncomputable instance _inst_ddcc_neM_7 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neM
public noncomputable instance _inst_ddcc_neZ_8 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neZ
public noncomputable instance _inst_ddcc_neA_9 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neA
public noncomputable instance _inst_ddcc_neB_10 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neB
variable (D : Program P s n)
public abbrev Row := D.M × D.Z
public abbrev State := D.I × D.Row
public abbrev Path := D.State × D.Row × D.Row × D.B × D.A
namespace Path
variable {D} (p : D.Path)
public def start : D.State := p.1
public def i : D.I := p.1.1
public def m₀ : D.M := p.1.2.1
public def z₀ : D.Z := p.1.2.2
public def m₁ : D.M := p.2.1.1
public def z₁ : D.Z := p.2.1.2
public def m₂ : D.M := p.2.2.1.1
public def z₂ : D.Z := p.2.2.1.2
public def b : D.B := p.2.2.2.1
public def a : D.A := p.2.2.2.2
end Path
public abbrev Front := Digs n D.mask.e × Digs n D.mask.f
public abbrev Back := D.mask.C × Digs n D.mask.e
public inductive Key where
  | enter : D.State → P.Msg → Key
  | exit : P.Msg → D.State → Key
  | front : D.A → P.X → D.Front → D.M → D.M → Key
  | back : D.B → P.Y → D.Back → D.M → D.M → Key
  | spineA : D.A → D.Z → D.Z → Key
  | spineB : D.B → D.Z → D.Z → Key
section Gate
variable {k k' : Type} [CommSemiring k] [CommSemiring k'] (q : D.Key → k)
public def spine (p : D.Path) :=
  q (.spineA p.a p.z₁ p.z₀) * q (.spineB p.b p.z₂ p.z₁)
public def office (w : P.Rail) (t : P.Msg) (p : D.Path) :=
  (if D.slot p.m₁ = D.slot p.m₀ then 1 else 0) *
  (q (.front p.a w.1 (D.mask.front (D.slot p.m₀) p.i) p.m₁ p.m₀) *
   q (.back p.b w.2 (D.mask.back p.i) p.m₂ p.m₁) *
   q (.exit t (p.i, p.m₂, p.z₂)))
public def term (w : P.Rail) (t o : P.Msg) (p : D.Path) :=
  D.office q w t p * D.spine q p * q (.enter p.start o)
public def gate : P.Gate k := fun w =>
  Matrix.of fun t o => ∑ p, D.term q w t o p
theorem gate_map (f : k →+* k') (w : P.Rail) :
    (D.gate q w).map f = D.gate (f ∘ q) w := by
  ext t o
  simp [gate, term, office, spine, apply_ite f]
end Gate
theorem size : logCard P.Msg = logCard D.I + (logCard D.M + logCard D.Z) := by
  rw [D.dim, logCard_prod, logCard_prod]
variable (R : P.Regime g s n)
include R
theorem paths : logCard D.Path ≤ 5 * logCard P.Msg := by
  have hs : (1 : ℝ) ≤ (s : ℝ)^30 := one_le_pow₀ R.one_le
  have hv : √P.N / (s : ℝ)^30 ≤ logCard P.Msg := calc
    _ ≤ √P.N := div_le_self (by positivity) hs
    _ ≤ P.N := Real.sqrt_le_left R.N_pos.le |>.mpr (le_self_pow₀ (hs.trans R.size) (by decide))
    _ ≤ _ := P.N_le_msg
  conv_lhs => simp only [Path, State, Row, logCard_prod]
  linarith only [D.size, logCard_nonneg D.I, D.portA.trans hv, D.portB.trans hv]
open Tensor
private theorem vertical {x y : Plane} (hd : dist x y ≤ 10 * P.h) {T : Type}
    (hw : logCard T ≤ √P.N / (s : ℝ)^30) :
    dist x y * logCard T ≤ 10 * eps s := calc
  _ ≤ 10 * P.h * (√P.N / (s : ℝ)^30) :=
    mul_le_mul hd hw (logCard_nonneg _) (dist_nonneg.trans hd)
  _ = _ := by rw [eps_eq, mul_assoc, ← mul_div_assoc, R.h_mul, one_div]
variable (q : D.Key → ℂ)
section
variable {X : Type} {V : View X} {p : X → D.Path}
private theorem spine_bill
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (h₀ : V.Has g.o (fun x => (p x).z₀))
    (h₁ : V.Has g.u (fun x => (p x).z₁))
    (h₂ : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.spine q (p x)) (dist g.o g.t * logCard D.Z + 20 * eps s) := by
  apply Bill.mono
  · apply Bill.send hb g.v
    intro _ u hb'
    exact (Bill.duo (ha.more u) (h₀.more u) (h₁.more u)
      (fun z a y => q (.spineA a z y))).mul
      (Bill.duo (h₂.more u) (h₁.more u) hb' (fun b y z => q (.spineB b y z)))
  · rw [dist_comm g.t g.v, ← R.spine]
    linarith only [vertical R R.port_a D.portA, vertical R R.port_b D.portB]
private theorem office_bill [NeZero n] {w : X → P.Rail} {t : X → P.Msg}
    (hx : V.Has g.a (fun x => (w x).1))
    (hy : V.Has g.b (fun x => (w x).2))
    (ht : V.Has g.t t)
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (hi : V.Has g.o (fun x => (p x).i))
    (h₀ : V.Has g.o (fun x => (p x).m₀))
    (h₁ : V.Has g.a (fun x => (p x).m₁))
    (h₂ : V.Has g.t (fun x => (p x).m₂))
    (hz : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.office q (w x) (t x) (p x))
      ((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) := by
  apply Bill.mono
  · apply Bill.send h₀ g.a
    intro _ i a₀
    apply Bill.send (h₁.more i) g.r
    intro _ j r₁
    apply Bill.send r₁ g.b
    intro _ k b₁
    have kji := k.trans (j.trans i)
    apply Bill.send (h₂.more kji) g.b
    intro _ l b₂
    have af := (((h₁.more i).pair a₀).more ((l.trans k).trans j))
    unfold office
    apply Bill.check (af.map fun z => D.slot z.1 = D.slot z.2)
    intro _ m he
    have ml := m.trans l
    have all := ml.trans kji
    apply R.transmit D.mask (hi.more all) ((h₀.more all).map D.slot)
      (((r₁.more (ml.trans k)).map D.slot).congr he)
      (((b₁.more ml).map D.slot).congr he)
    intro _ u ha' hb' ht'
    have last := u.trans all
    have fa := (((ha.pair hx).more last).pair (ha'.pair (af.more (u.trans m)))).map
      fun z => q (.front z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have bf := (b₂.pair (b₁.more l)).more (u.trans m)
    have fb := (((hb.pair hy).more last).pair (hb'.pair bf)).map
      fun z => q (.back z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have ft := ((ht.more last).pair (ht'.pair ((h₂.pair hz).more last))).map
      fun z => q (.exit z.1 z.2)
    exact ((Bill.of_has fa).mul_has fb).mul_has ft
  · rw [dist_comm g.t g.b]
    linarith only [mul_le_mul_of_nonneg_right R.work (logCard_nonneg D.M)]
end
theorem price [NeZero n] (f : P.Frame ℂ) :
    Bill (P.view g) (P.run f (D.gate q)) (P.aim g - (s : ℝ)^(-7 : ℤ)) := by
  have hcore : ∀ V : View P.Panel, V.Has g.o (fun z => z.o) → V.Has g.t (fun z => z.t) →
      V.Has g.a (fun z => z.w.1) → V.Has g.b (fun z => z.w.2) →
      Bill V (fun z => D.gate q z.w z.t z.o)
        (((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) +
          (dist g.o g.t * logCard D.Z + 20 * eps s)) := by
    intro V ho ht hx hy
    let aux : Layout Plane D.Path :=
      (Layout.atom g.o _).prod <|
      ((Layout.atom g.a _).prod (Layout.atom g.u _)).prod <|
      (Layout.atom g.t _).prod <|
      (Layout.atom g.b _).prod (Layout.atom g.a _)
    change Bill V (fun z => ∑ p : D.Path,
      D.office q z.w z.t p * D.spine q p * q (.enter p.start z.o)) _
    refine Bill.sum aux ?_
    let W := V.add aux
    have h₀ : W.Has g.o (fun z => z.2.start) := fun _ _ _ _ h => h.2.1 rfl
    have hm : W.Has g.a (fun z => z.2.m₁) := fun _ _ _ _ h => h.2.2.1.1 rfl
    have hz : W.Has g.u (fun z => z.2.z₁) := fun _ _ _ _ h => h.2.2.1.2 rfl
    have h₂ : W.Has g.t (fun z => (z.2.m₂, z.2.z₂)) := fun _ _ _ _ h => h.2.2.2.1 rfl
    have hb : W.Has g.b (fun z => z.2.b) := fun _ _ _ _ h => h.2.2.2.2.1 rfl
    have ha : W.Has g.a (fun z => z.2.a) := fun _ _ _ _ h => h.2.2.2.2.2 rfl
    have h1 := D.office_bill R q (p := Prod.snd) (w := fun z => z.1.w)
      hx.up hy.up ht.up ha hb h₀.fst h₀.snd.fst hm h₂.fst h₂.snd
    have h2 := D.spine_bill R q ha hb h₀.snd.snd hz h₂.snd
    exact (h1.mul h2).mul_has ((h₀.pair ho.up).map fun z => q (.enter z.1 z.2))
  exact Bill.mono (R.direct f (D.gate q) hcore) (R.channel_budget D.valid D.label D.work D.size)
omit R
private theorem collapse (F : D.State → ℂ) (i : D.I) (h : ∀ i' r, i' ≠ i → F (i', r) = 0) :
    ∑ c, F c = ∑ r, F (i, r) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact fun _ _ hi => Finset.sum_eq_zero fun _ _ => h _ _ hi
  · simp
private theorem expand (w : P.Rail)
    {A B : Matrix D.State D.State ℂ}
    (ha : ∀ i' m' z' i m z, A (i', m', z') (i, m, z) =
      if i' = i ∧ D.slot m' = D.slot m then
        ∑ p, q (.front p w.1 (D.mask.front (D.slot m) i) m' m) * q (.spineA p z' z)
      else 0)
    (hb : ∀ i' m' z' i m z, B (i', m', z') (i, m, z) =
      if i' = i then
        ∑ p, q (.back p w.2 (D.mask.back i) m' m) * q (.spineB p z' z)
      else 0)
    {i : Matrix D.State P.Msg ℂ} {j : Matrix P.Msg D.State ℂ}
    (hi : ∀ c o, i c o = q (.enter c o)) (hj : ∀ t c, j t c = q (.exit t c)) :
    j * B * A * i = D.gate q w := by
  ext t o
  simp only [gate, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, m, z⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [ha, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m', z'⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [hb, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m'', z''⟩ _
  rw [hi, hj, hb, if_pos rfl, ha, Fintype.sum_prod_type]
  simp only [term, office, spine, Path.a, Path.b, Path.i, Path.start, Path.m₀, Path.m₁, Path.m₂,
    Path.z₀, Path.z₁, Path.z₂, true_and]
  by_cases hslot : D.slot m' = D.slot m
  · simp only [hslot, ↓reduceIte, one_mul]
    rw [Finset.mul_sum (a := q _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hslot]
end Program
variable {S : Type} [Fintype S]
theorem CleanNear.fit {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
    {r err cap : ℝ}
    (h : CleanNear s n (logCard P.A) P.N r err a b)
    (dim : Nat.card S = Nat.card P.Msg) (lo : err ≤ cap)
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ}
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) :
    ∃ (D : Program P s n) (q : D.Key → ℂ), ∀ w : P.Rail,
      Near (2*r) (err + cap + 3 * logCard S + 2)
        (j * b w.2 * a w.1 * i) (D.gate q w) := by
  obtain ⟨I, M, Z, K, _, _, _, slot, mask, label, work, valid, A, B, g₀, g₁, g₂,
    ⟨Pa, _, _, portA, u, v, hu⟩, ⟨Pb, _, _, portB, u', v', hu'⟩, ea, eb⟩ := h
  have hd : Nat.card P.Msg = Nat.card (I × M × Z) := by
    rw [← dim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, g₀.card]
  obtain ⟨e⟩ := Finite.card_eq.mp hd
  let c := e (Classical.ofNonempty)
  let D : Program P s n := {
    I, M, Z, K, A := Pa, B := Pb, slot, mask
    neI := ⟨c.1⟩, neM := ⟨c.2.1⟩, neZ := ⟨c.2.2⟩
    dim := logCard_congr e
    label, work, valid, portA, portB }
  let q : D.Key → ℂ
    | .enter l o => (g₀.mat * i) l o
    | .exit t l => (j * g₂.inv) t l
    | .front p x h m' m => u p x h m' m
    | .back p y h m' m => u' p y h m' m
    | .spineA p z' z => v p z' z
    | .spineB p z' z => v' p z' z
  refine ⟨D, q, fun w => ?_⟩
  have prod := ((((eb w.2).mul (ea w.1) (hb _) (ha _)).mul_left hj).mul_right hi)
  have eq :
      j * ((g₂.inv * B w.2 * g₁.mat) * (g₁.inv * A w.1 * g₀.mat)) * i =
        (j * g₂.inv) * B w.2 * A w.1 * (g₀.mat * i) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g₁.mat, g₁.mat_inv, Matrix.one_mul]
  simp only [and_true] at hu'
  rw [eq, D.expand q w (hu w.1) (hu' w.2) (fun _ _ => rfl) (fun _ _ => rfl)] at prod
  rw [Matrix.mul_assoc j, two_mul]
  refine prod.mono le_rfl ?_
  rw [max_eq_left (max_le (add_comm cap err).le (add_le_add le_rfl lo)),
    logCard, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Instructions.Scales
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
public def delta (B : Board) : ℝ := ((B.b : ℝ)^500)⁻¹
public def cap (B : Board) : ℝ := (B.s : ℝ)^2
public def rate (B : Board) : ℝ := (B.s : ℝ)^3000000
public def bandwidth (B : Board) : ℝ := (B.b : ℝ)^3000
public def fee (D : ℝ) : ℝ := D ^ (0.0001 : ℝ)
public def prec (D : ℝ) : ℝ := D ^ (0.99 : ℝ)
public def share (B : Board) (D : ℝ) : ℝ := prec D / (2 * cap B)
public def tiny (B : Board) (D : ℝ) : ℝ := D / (B.b : ℝ)^600
public def anchor (B : Board) (k : B.Slot) : ℕ := k.val * B.stride
public structure Large (B : Board) : Prop extends B.Valid where
  s_large : (10000 : ℝ) ≤ B.s
public structure Ready (B : Board) (β : qbar) (w : ℕ) (D : ℝ) (P : ℕ) : Prop extends Large B where
  D_one : 1 ≤ D
  P_two : 2 ≤ P
  prec_P : 2 * prec D ≤ P
  prec_lower : 2 * D ^ (0.9 : ℝ) ≤ prec D
  fee_lower : D ^ (0.00001 : ℝ) + log P + log B.L + 5 ≤ fee D
  fee_share : fee D ≤ delta B * share B D
  fee_tiny : fee D ≤ tiny B D
  flat_bound (k) (n : ℕ) : n ≤ B.ib →
    ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D
  kernel_height : MatHeight (10 * D)
    (fun a : Fin (w+1) => Kernel.raw (anchor B) P (β * a.val))
  kernel_approx {a : ℕ} : a ≤ w →
    let z := (β : ℂ) * a
    let κ := Kernel.raw (anchor B) P z
    MatSmall D κ ∧
    Near (10 * rate B * P) (-(4 * rate B * D))
      (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0)
variable {B : Board}
theorem bs_one : (1 : ℝ) ≤ B.s := by exact_mod_cast (NeZero.one_le : 1 ≤ B.s)
theorem bb_one : (1 : ℝ) ≤ B.b := by exact_mod_cast (NeZero.one_le : 1 ≤ B.b)
theorem bs_pos : 0 < (B.s : ℝ) := one_pos.trans_le bs_one
theorem bb_pos : 0 < (B.b : ℝ) := one_pos.trans_le bb_one
theorem rate_one : 1 ≤ rate B := one_le_pow₀ bs_one
theorem rate_pos : 0 < rate B := lt_of_lt_of_le one_pos rate_one
theorem cap_one : 1 ≤ cap B := one_le_pow₀ bs_one
theorem cap_pos : 0 < cap B := lt_of_lt_of_le one_pos cap_one
theorem delta_pos : 0 < delta B := inv_pos.mpr (pow_pos bb_pos _)
theorem bandwidth_pos : 0 < bandwidth B := pow_pos bb_pos _
theorem delta_le : delta B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ bb_one)
namespace Large
variable (h : Large B)
include h
theorem L_b : (B.L : ℝ) ≤ B.b := by
  exact_mod_cast h.L_eq.le.trans h.b_low
theorem rate_sq : rate B ^ 2 ≤ B.L := by
  rw [rate, ← pow_mul, h.L_eq, Nat.cast_pow]
  exact pow_le_pow_right₀ bs_one (by decide)
theorem rate_b : rate B ≤ B.b :=
  (le_self_pow₀ rate_one (by decide : 2 ≠ 0)).trans (h.rate_sq.trans h.L_b)
theorem s_b : (B.s : ℝ) ≤ B.b :=
  (le_self_pow₀ bs_one (by decide : 3000000 ≠ 0)).trans h.rate_b
theorem b_large : (10000 : ℝ) ≤ B.b := h.s_large.trans h.s_b
theorem far : Kernel.Far (anchor B) := by
  have he : exp 20 ≤ (3 : ℝ)^20 := by
    rw [← mul_one (20 : ℝ), ← Nat.cast_ofNat, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb : exp 20 + 1 ≤ B.stride :=
    (add_le_add_left he 1).trans (by
      exact_mod_cast (show 3^20 + 1 ≤ 10^1000 by calc 3^20 + 1 ≤ 10^20 := by norm_num
        _ ≤ 10^1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans h.stride_low)
  have step (k l : B.Slot) (hk : k < l) :
      (anchor B k : ℝ) + B.stride ≤ anchor B l := by
    unfold anchor
    exact_mod_cast (Nat.succ_mul k.val B.stride).symm.le.trans
      (Nat.mul_le_mul_right B.stride (Fin.mk_lt_mk.mp hk))
  intro k l hkl
  unfold Kernel.shift
  push_cast
  rcases lt_or_gt_of_ne hkl with hk | hk
  · exact le_trans (by linarith [step _ _ hk]) (neg_le_abs _)
  · exact le_trans (by linarith [step _ _ hk]) (le_abs_self _)
end Large
open Filter
private def jetOrder (D : ℝ) : ℕ := ⌈D / log D⌉₊
private theorem log_small {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * log D ≤ D ^ r := by
  filter_upwards [eventually_ge_atTop 0,
    ((isLittleO_log_rpow_atTop hr).const_mul_left c).eventuallyLE] with D hD h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hD r), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h
private theorem pow_small {r s : ℝ} (h : r < s) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * D ^ r ≤ D ^ s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop c)]
      with D hD h
  rw [Real.rpow_sub hD] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD r)).mp h
private theorem jetOrder_bound (c : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      2 ≤ P ∧ 2 * prec D ≤ P ∧ (P : ℝ) ≤ D ∧ c * P ≤ D ∧
        D ≤ 2 * P * log P ∧ P * log P ≤ 2 * D := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*c)),
    log_small (show (0:ℝ) < 1 - 0.99 by norm_num) 2]
    with D hD hL hc hlog
  have dp : 0 < D := one_pos.trans_le hD
  have lp : 0 < log D := by linarith
  let P := jetOrder D
  have h1 : 1 ≤ prec D := Real.one_le_rpow hD (by norm_num)
  have h2 : D ≤ P * log D := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hp : 2 * prec D ≤ P := by
    rw [Real.rpow_sub dp, Real.rpow_one, ← prec, le_div_iff₀ (by linarith)] at hlog
    exact le_of_mul_le_mul_right (by linarith) lp
  have hP : (2:ℝ) ≤ P := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have hu : P * log D ≤ 2 * D := by
    have : (P:ℝ) - 1 ≤ D / log D :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg dp.le lp.le)).le
    rw [le_div_iff₀ lp] at this
    linarith [Real.log_le_self dp.le]
  have hPD : (P:ℝ) ≤ D := by linarith [mul_le_mul_of_nonneg_left hL pp.le]
  refine ⟨by exact_mod_cast hP, hp, hPD, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc pp.le]
  · have hh : prec D ≤ P := by linarith
    have hl := Real.log_le_log (by linarith) hh
    rw [prec, Real.log_rpow dp] at hl
    have : log D ≤ 2 * log P := by linarith
    linarith [mul_le_mul_of_nonneg_left this pp.le]
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log pp hPD) pp.le).trans hu
private theorem approx_ev (h : Large B) (z : ℂ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      let κ := Kernel.raw (anchor B) P z
      MatSmall D κ ∧
      Near (10 * rate B * P) (-(4 * rate B * D))
        (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0) := by
  obtain ⟨c, hc⟩ := Kernel.analytic_bounds h.far z
  filter_upwards [eventually_ge_atTop 0, jetOrder_bound c] with D hD hP
  obtain ⟨hp, _, _, hcp, hl, -⟩ := hP
  let N : ℕ := 10 * B.s^3000000 * jetOrder D
  have he : (N : ℝ) = 10 * rate B * jetOrder D := by simp [N, rate]
  refine ⟨(hc _ hp).1.mono hcp, ((hc _ hp).2 N).mono he.le ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (rate_one (B := B)) hD,
    mul_le_mul_of_nonneg_left hl (rate_pos (B := B)).le]
private theorem fee_ev (B : Board) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (0.00001 : ℝ) + log D + log B.L + 5 ≤ fee D ∧
      fee D ≤ delta B * share B D ∧
      fee D ≤ tiny B D := by
  filter_upwards [
    pow_small (show (0.00001 : ℝ) < 0.0001 by norm_num) 3,
    log_small (show 0 < (0.0001 : ℝ) by norm_num) 3,
    (tendsto_rpow_atTop (show 0 < (0.0001 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (3 * (log B.L + 5))),
    pow_small (show (0.0001 : ℝ) < 0.99 by norm_num) (2 * cap B / delta B),
    pow_small (show (0.0001 : ℝ) < 1 by norm_num) ((B.b : ℝ)^600)]
    with D h1 h2 h3 h4 h5
  unfold fee share prec tiny
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) cap_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ delta_pos] at h4
    linarith
  · rw [le_div_iff₀ (pow_pos bb_pos _), mul_comm]
    rwa [Real.rpow_one] at h5
theorem Large.ready (h : Large B) (β : qbar) (w : ℕ) :
    ∀ᶠ D in atTop, ∃ P, Ready B β w D P := by
  obtain ⟨c, hc⟩ := Kernel.height_bound (anchor B) (fun a : Fin (w+1) => β * a.val)
  have hf : ∀ᶠ D in atTop, ∀ k n, n ≤ B.ib →
      ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D :=
    eventually_all.mpr fun k =>
      (eventually_all_finite (Set.finite_Iic B.ib)).mpr fun n _ =>
        (tendsto_id.atTop_div_const (pow_pos bb_pos 600)).eventually (eventually_ge_atTop _)
  have ha := eventually_all.mpr fun a : Fin (w+1) => approx_ev h ((β : ℂ) * a.val)
  filter_upwards [eventually_ge_atTop 1, jetOrder_bound c,
    pow_small (show (0.9 : ℝ) < 0.99 by norm_num) 2, fee_ev B, hf, ha]
    with D hD hj he hfee hflat happ
  obtain ⟨hp, hP, hPD, hcp, _, hu⟩ := hj
  refine ⟨jetOrder D, h, hD, hp, hP, he, ?_, hfee.2.1, hfee.2.2, hflat,
    (hc _ hp).mono ?_, fun {a} ha => happ ⟨a, Nat.lt_succ_of_le ha⟩⟩
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hPD
    linarith only [hl, hfee.1]
  · linarith
namespace Large
variable (h : Large B)
include h
theorem log_slot : logCard B.Slot ≤ B.b := by
  rw [logCard, Nat.card_fin]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans h.L_b
theorem delta_col : delta B * B.c = 1 := by
  rw [delta, h.c_eq, Nat.cast_pow, inv_mul_cancel₀ (pow_pos bb_pos _).ne']
theorem port_col :
    logCard B.Slot + (B.b : ℝ)^2000 ≤ delta B * bandwidth B := by
  have h₁ := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 2000 ≠ 0))
  calc
    _ ≤ (B.b : ℝ) ^ 2000 * B.b := by nlinarith [h.b_large, pow_pos (bb_pos (B := B)) 2000]
    _ ≤ (B.b : ℝ) ^ 2500 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ = _ := by
      rw [delta, bandwidth, eq_inv_mul_iff_mul_eq₀ (pow_pos bb_pos _).ne', ← pow_add]
theorem rank_col : rate B / (B.b : ℝ)^600 ≤ delta B := by
  rw [delta, ← one_div, div_le_div_iff₀ (pow_pos bb_pos _) (pow_pos bb_pos _), one_mul]
  calc
    _ ≤ (B.b : ℝ) * B.b^500 :=
      mul_le_mul_of_nonneg_right h.rate_b (pow_pos bb_pos _).le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ bb_one (by decide)
theorem Nlower : 2 * (B.b : ℝ)^10599 ≤ B.N := by
  have hN := h.N_low
  rw [h.c_eq, h.r_eq] at hN
  push_cast at hN
  rwa [mul_assoc 2, ← pow_add, mul_assoc 2, ← pow_add] at hN
theorem port_last :
    cap B * bandwidth B ≤ √B.N / (B.s : ℝ)^30 := by
  rw [le_div_iff₀ (pow_pos bs_pos _)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ((B.b : ℝ)^2 * B.b^3000 * B.b^30)^2 := by
      unfold cap bandwidth
      gcongr <;> exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem memory_last :
    logCard B.Slot + B.r * (B.b : ℝ)^200 ≤ B.N / (B.s : ℝ)^30 := by
  rw [h.r_eq, le_div_iff₀ (pow_pos bs_pos _)]
  push_cast
  rw [mul_assoc 2, ← pow_add]
  calc
    _ ≤ (B.b : ℝ)^10201 * B.b^30 := by
      gcongr
      · have hb := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 10200 ≠ 0))
        rw [show 10000 + 200 = 10200 by rfl]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ B.b by linarith [h.b_large])
          (pow_pos (bb_pos (B := B)) 10200).le]
      · exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by rw [← pow_add]; exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem margin : cap B + 20 + (B.s : ℝ)^2000000 ≤ rate B := by
  have h₁ := le_self_pow₀ (bs_one (B := B)) (by decide : 2000000 ≠ 0)
  have h₂ : cap B ≤ (B.s : ℝ)^2000000 := pow_le_pow_right₀ bs_one (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h.s_large (pow_pos (bs_pos (B := B)) 2000000).le
  apply le_trans _ (show (B.s : ℝ)^2000001 ≤ rate B from pow_le_pow_right₀ bs_one (by decide))
  linarith [h.s_large]
theorem cap_extra : cap B + 20 ≤ (B.s : ℝ)^200 := by
  have h₁ := mul_le_mul_of_nonneg_left h.s_large (cap_pos (B := B)).le
  apply le_trans _ (show (B.s : ℝ)^3 ≤ (B.s : ℝ)^200 from pow_le_pow_right₀ bs_one (by decide))
  rw [pow_succ, ← cap]
  linarith [cap_one (B := B)]
end Large
namespace Ready
variable {β : qbar} {w P : ℕ} {D : ℝ} (h : Ready B β w D P)
include h
theorem Dpos : 0 < D := one_pos.trans_le h.D_one
theorem rate_mul : D ≤ rate B * D := le_mul_of_one_le_left h.Dpos.le rate_one
theorem tiny_pos : 0 < tiny B D := div_pos h.Dpos (pow_pos bb_pos _)
theorem tiny_D : tiny B D ≤ D := div_le_self h.Dpos.le (one_le_pow₀ bb_one)
theorem fee_D : fee D ≤ D := h.fee_tiny.trans h.tiny_D
theorem fee_one : 1 ≤ fee D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_one : 1 ≤ prec D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_D : prec D ≤ D := by
  nth_rw 2 [← Real.rpow_one D]
  exact Real.rpow_le_rpow_of_exponent_le h.D_one (by norm_num)
theorem share_pos : 0 < share B D :=
  div_pos (one_pos.trans_le h.prec_one) (mul_pos (by norm_num) cap_pos)
theorem share_ge : fee D ≤ share B D :=
  h.fee_share.trans (mul_le_of_le_one_left h.share_pos.le delta_le)
theorem room :
    (B.b + 1000) * tiny B D ≤ delta B * D := by
  calc
    _ ≤ (B.b : ℝ)^100 * tiny B D := by
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact le_trans (by nlinarith [h.b_large])
        (pow_le_pow_right₀ bb_one (by decide : 2 ≤ 100))
    _ = _ := by
      rw [tiny, delta, show 600 = 100 + 500 by rfl, pow_add,
          mul_comm (_ ^ 100) (_ ^ 500), ← div_div, mul_div_cancel₀ _ (pow_pos bb_pos _).ne',
          inv_mul_eq_div]
theorem room' : 1000 * tiny B D ≤ delta B * D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb_pos.le) h.tiny_pos.le).trans h.room
theorem tiny_D' : 1000 * tiny B D ≤ D :=
  h.room'.trans (mul_le_of_le_one_left h.Dpos.le delta_le)
end Ready
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- Exponential.Lift.Signals
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)
public def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩
public def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0
public def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)
public def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v
lemma cell_x (u) (y : P.L.YDir ℤ) (c) :
    P.L.cell (P.x i k u * y) c = P.select i k (u c.2) *ᵥ y.col c.1 := rfl
lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]
lemma cast_select (u) :
    (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]
lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]
lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * (Matrix.map (P.x i k u) (Int.castRingHom R))).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v
lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]
lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [mul_apply, atKey, Groups.glCopies_val_apply]
  by_cases h : q = p <;> simp [h]
lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      (Matrix.map (P.select i k u) (Int.castRingHom R)) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]
lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * (Matrix.map (P.x i k u) (Int.castRingHom R)) =
      (Matrix.map (P.x i k u) (Int.castRingHom R)) * A.val := by
  ext ⟨a,t⟩ v
  change _ = ((Matrix.map (P.select i k (u a)) (Int.castRingHom R)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  rfl
public def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)
lemma cast_arg (u v) :
    (Int.castRingHom R ∘ (P.arg i u v)) =
      ∑ j, (u j : R) • ((Matrix.map (P.s.M i j) (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v)) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]
lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    (Int.castRingHom R ∘ (A *ᵥ v)) = (Matrix.map A (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v) :=
  funext ((Int.castRingHom R).map_mulVec A v)
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) :
    l ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) = r ⬝ᵥ (Int.castRingHom R ∘ (P.arg i u v)) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]
lemma arg_w_mod (u) :
    (Int.castRingHom P.Zn ∘ (P.arg i u P.w)) = P.κ.val • (Int.castRingHom P.Zn ∘ u) := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]
lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]
public def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v
public def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* (Matrix.map (P.B.T i k) (Int.castRingHom R)) ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) v
lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) =
      E ⬝ᵥ (Int.castRingHom R ∘ (P.offset i k u v)) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl
public def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) v
public def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹
public def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))
public def cyc (σ : P.Gal) := modCyc P.B.n σ.val
public def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))
lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
public def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom
lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]
public structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)
public def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]
public def freq (m : P.Mode) := P.cyc m.σ * m.τ
lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]
lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) =
        m.τ.val * (m.pad i t ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he
variable (E : P.B.W → ℂ) (σ : P.Gal)
public def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _
lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      (Matrix.map (P.x i k u) (Int.castRingHom P.Zn)) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Braid.Sample
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox Arith Tensor Tensor.Dual
namespace Sample
public abbrev Poly := MvPolynomial ℂ qbar
public abbrev free : ℂ → Poly := MvPolynomial.X
public abbrev coeff : qbar →+* Poly := MvPolynomial.C
public abbrev embed : qbar →+* ℂ := qbar.val.toRingHom
public def actual : Poly →+* ℂ := MvPolynomial.eval₂Hom embed id
theorem actual_free (z : ℂ) : actual (free z) = z :=
  MvPolynomial.eval₂Hom_X' ..
theorem actual_coeff (z : qbar) : actual (coeff z) = z :=
  MvPolynomial.eval₂Hom_C ..
public abbrev Grid (x : ℂ → qbar) := ∀ z, IsOfFinOrder (x z)
public abbrev eval (x : ℂ → qbar) := MvPolynomial.eval x
theorem eval_coeff (x : ℂ → qbar) (z : qbar) : eval x (coeff z) = z :=
  MvPolynomial.eval_C ..
public def Bound (v : Emb qbar) (p : Poly) (a : ℝ) :=
  ∀ ⦃x⦄, Grid x → v.abv (eval x p) ≤ Real.exp a
variable {v : Emb qbar} {p q : Poly} {a b : ℝ}
namespace Bound
theorem mono (h : Bound v p a) (e : a ≤ b) : Bound v p b :=
  fun _ hx => (h hx).trans (Real.exp_le_exp.mpr e)
theorem zero : Bound v 0 a := by
  intro x _
  rw [map_zero, map_zero]
  exact (Real.exp_pos _).le
theorem one : Bound v 1 0 := by
  intro x _
  simp
theorem mul (h : Bound v p a) (k : Bound v q b) : Bound v (p*q) (a+b) := by
  intro x hx
  rw [map_mul]
  exact v.abv_mul_le (h hx) (k hx)
theorem mul₀ (h : Bound v p 0) (k : Bound v q a) : Bound v (p*q) a :=
  (h.mul k).mono (zero_add _).le
theorem add (h : Bound v p a) (k : Bound v q a) :
    Bound v (p+q) (v.arch (Real.log 2) + a) := by
  intro x hx
  rw [map_add]
  exact v.abv_add_le (h hx) (k hx)
theorem sum {I : Type} [Fintype I] {p : I → Poly} (h : ∀ i, Bound v (p i) a) :
    Bound v (∑ i, p i) (v.arch (logCard I) + a) := by
  intro x hx
  rw [map_sum, logCard, Nat.card_eq_fintype_card]
  exact v.abv_sum_le (fun i _ => h i hx)
theorem matMul {I J K : Type} [Fintype J]
    {A : Matrix I J Poly} {B : Matrix J K Poly}
    (h : ∀ i j, Bound v (A i j) a) (k : ∀ j t, Bound v (B j t) b)
    (i : I) (t : K) :
    Bound v ((A * B) i t) (v.arch (logCard J) + (a+b)) :=
  sum (fun j => (h i j).mul (k j t))
theorem coeff {z : qbar} (h : v.abv z ≤ Real.exp a) : Bound v (coeff z) a := by
  intro x _
  rw [eval_coeff]
  exact h
theorem free (z : ℂ) : Bound v (free z) 0 := by
  intro x hx
  rw [show eval x (Sample.free z) = x z from MvPolynomial.eval_X .., Real.exp_zero,
    ← v.norm_hom]
  have h : IsOfFinOrder (v.hom (x z)) := v.hom.toMonoidHom.isOfFinOrder (hx z)
  exact h.norm_eq_one.le
end Bound
public def archAt (σ : qbar →+* ℂ) : Emb qbar := ⟨none, σ⟩
theorem archAt_arch (σ : qbar →+* ℂ) (a : ℝ) : (archAt σ).arch a = a :=
  if_pos rfl
theorem grid_free {x : ℂ → qbar} (hx : Grid x) (σ : qbar →+* ℂ) (z : ℂ) :
    ‖(σ.comp (eval x)) (free z)‖ ≤ Real.exp 0 :=
  Bound.free (v := archAt σ) z hx
theorem packet_of_poly {I : Type} {L : Layout Plane I} {price B : ℝ} (T : I → Poly)
    (ht : ∀ i v, Bound v (T i) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ : Poly →+* ℂ, TP L (σ ∘ T) price) :
    actual ∘ T ∈ packet L B price := by
  refine mem_packet_of_grid T ?_ id
  intro x hx
  refine ⟨?_, ?_, fun σ => hc (σ.comp _)⟩
  · intro i
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, if_neg hv, Real.exp_zero] using! ht i v hx
  · intro σ i
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [archAt_arch] using! ht i (archAt σ) hx
variable {P : Shape}
public def sample (f : P.Frame ℂ) (G : P.Gate Poly) : P.Panel → Poly :=
  P.run (free ∘ f) G
theorem bound_sample (f : P.Frame ℂ) {G : P.Gate Poly}
    (h : ∀ w t o, Bound v (G w t o) a) (z : P.Panel) :
    Bound v (sample f G z) a := by
  rw [sample, run]
  split
  · exact (((Bound.free _).mul₀ (Bound.free _)).mul₀ (Bound.free _)).mul₀ (h ..)
  · exact Bound.zero
public def spec (G : P.Gate Poly) (σ : Poly →+* ℂ) : P.Gate ℂ :=
  fun w => (G w).map σ
theorem spec_add (G H : P.Gate Poly) (σ : Poly →+* ℂ) :
    spec (G+H) σ = spec G σ + spec H σ := by
  funext w
  exact Matrix.ext (fun i j => map_add σ _ _)
theorem map_sample (f : P.Frame ℂ) (G : P.Gate Poly) (σ : Poly →+* ℂ) :
    σ ∘ sample f G = P.run (σ ∘ free ∘ f) (spec G σ) :=
  funext (P.run_map σ _ G)
theorem actual_sample (f : P.Frame ℂ) (G : P.Gate Poly) :
    actual ∘ sample f G = P.run f (spec G actual) := by
  rw [map_sample, show actual ∘ free ∘ f = f from funext (fun _ => actual_free _)]
theorem height_sample (f : P.Frame ℂ) {G : P.Gate Poly} {d : Emb qbar → ℝ} {H : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (d v)) (budget : Emb.Budget d H)
    {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f G) ≤ H :=
  budget.affineHeight_le (fun v z => bound_sample f (h v) z hx)
theorem packet_sample (f : P.Frame ℂ) {G : P.Gate Poly} {g : Scene} {B price : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ F, Bill (P.view g) (P.run F (spec G σ)) price) :
    P.run f (spec G actual) ∈ packet (P.layout g) B (price / Real.log 2) := by
  rw [← actual_sample]
  refine packet_of_poly _ (fun z v => bound_sample f (h v) z) ?_
  intro σ
  rw [map_sample]
  exact (hc σ _).tp
theorem actual_mat {I J : Type} (A : Matrix I J ℂ) :
    (A.map free).map actual = A :=
  Matrix.ext (fun _ _ => actual_free _)
theorem low {H : P.Gate ℂ} {r : ℝ} (h : ∀ w, LowRank r (H w)) :
    ∃ G : P.Gate Poly, spec G actual = H ∧
      (∀ σ w, LowRank r (spec G σ w)) ∧
      ∀ v w t o, Bound v (G w t o) (v.arch (logCard (Fin ⌊r⌋₊))) := by
  choose A B hmul using fun w => (h w).factor_fin
  refine ⟨fun w => (A w).map free * (B w).map free, ?_, ?_, ?_⟩
  · funext w
    rw [spec, Matrix.map_mul, actual_mat, actual_mat, hmul]
  · intro σ w
    rw [spec, Matrix.map_mul]
    refine (LowRank.mul ..).mono ?_
    rw [Fintype.card_fin]
    exact Nat.floor_le (h w).nonneg
  · intro v w t o
    exact (Bound.matMul (fun _ _ => Bound.free _) (fun _ _ => Bound.free _) t o).mono
      (by rw [add_zero, add_zero])
end Sample
open Sample
variable {P : Shape} {g : Scene} {s n : ℕ}
namespace Shape
public def cut (P : Shape) (s : ℕ) := (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg
namespace Regime
variable (R : P.Regime g s n)
include R
theorem packet_crude (f : P.Frame ℂ) (H : P.Gate ℂ) {B : ℝ} (hB : 0 ≤ B) :
    P.run f H ∈ packet (P.layout g) B ((P.aim g + 4000) / Real.log 2) := by
  let G : P.Gate Poly := fun w => (H w).map free
  have he : spec G actual = H := funext (fun _ => actual_mat _)
  rw [← he]
  exact packet_sample f (fun v _ _ _ => (Bound.free _).mono (v.arch_nonneg (by positivity)))
    (fun _ _ => R.crude ..)
variable {r : ℝ}
theorem fin_bound (hr : 0 ≤ r) (hc : r ≤ P.cut s) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg := by
  linarith only [R.rank_tiny hr hc, Real.log_nonneg R.one_le]
theorem rough_rank (f : P.Frame ℂ) {H : P.Gate ℂ} (hc : r ≤ P.cut s)
    (h : ∀ w, LowRank r (H w)) :
    Bill (P.view g) (P.run f H) (P.aim g - 10000 * Real.log s) := by
  have hr := (h Classical.ofNonempty).nonneg
  choose A B e using fun w => (h w).factor_fin
  have : (fun w => A w * B w) = H := funext e
  rw [← this]
  exact R.rough_drop (R.rank_tiny hr hc) f A B
variable (D : Program P s n)
private theorem bound_clean (q : D.Key → ℂ) (v : Emb qbar) (w : P.Rail) (t o : P.Msg) :
    Bound v (D.gate (free ∘ q) w t o) (v.arch (5 * logCard P.Msg)) := by
  refine (Bound.sum (a := 0) ?_).mono (by rw [add_zero]; exact v.arch_mono (D.paths R))
  intro p
  rw [Program.term, Program.office, Program.spine]
  repeat' with_reducible apply Bound.mul₀
  · split
    · exact Bound.one
    · exact Bound.zero
  all_goals exact Bound.free _
theorem packet_clean [NeZero n] (q : D.Key → ℂ) (f : P.Frame ℂ) {H : P.Gate ℂ}
    (hc : r ≤ P.cut s) (h : ∀ w, LowRank r (H w))
    {B : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B) :
    P.run f (D.gate q + H) ∈
      packet (P.layout g) B ((P.aim g - (s : ℝ)^(-8 : ℤ)) / Real.log 2) := by
  obtain ⟨G, hG, lowG, bG⟩ := low h
  let T := D.gate (free ∘ q)
  have m (σ : Poly →+* ℂ) : spec T σ = D.gate (σ ∘ free ∘ q) :=
    funext (fun _ => D.gate_map ..)
  have e : spec (T + G) actual = D.gate q + H := by
    rw [spec_add, m, hG, show actual ∘ free ∘ q = q from funext (fun _ => actual_free _)]
  rw [← e]
  refine packet_sample f ?_ ?_
  · intro v w t o
    have hc' : logCard (Fin ⌊r⌋₊) ≤ 5 * logCard P.Msg := by
      linarith only [R.fin_bound (h w).nonneg hc, logCard_nonneg P.Msg]
    exact ((R.bound_clean D q v w t o).add ((bG v w t o).mono (v.arch_mono hc'))).mono
      (by rw [← v.arch_add]; exact v.arch_mono hB)
  · intro σ f
    rw [spec_add, m, P.run_add]
    exact R.merge R.width (D.price R _ f) (R.rough_rank f hc (lowG σ))
end Regime
public def benchmark (P : Shape) (g : Scene) := P.aim g / Real.log 2
public def discount (s : ℕ) := (s : ℝ)^(-8 : ℤ)
theorem discount_nonneg : 0 ≤ discount s := by unfold discount; positivity
theorem half_le_log : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
theorem log_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem crude_price :
    (P.aim g + 4000) / Real.log 2 ≤ P.benchmark g + 10000 := by
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [half_le_log]
theorem discount_price :
    (P.aim g - discount s) / Real.log 2 ≤ P.benchmark g - discount s := by
  rw [benchmark, sub_div]
  exact sub_le_sub_left (le_div_self discount_nonneg (by positivity) log_le_one) _
variable {S : Type} [Fintype S]
public def model (P : Shape) {K : Type} [CommSemiring K]
    (a : P.X → Matrix S S K) (b : P.Y → Matrix S S K)
    (i : Matrix S P.Msg K) (j : Matrix P.Msg S K) (J : P.Gate K) : P.Gate K :=
  fun w => j * b w.2 * a w.1 * i + J w
section Complex
variable {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
theorem Reach.model_exists {r err : ℝ} (h : P.Reach r err a b) :
    ∃ (f : P.Frame ℂ) (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ) (J : P.Gate ℂ),
      (∀ w, LowRank (2*r) (J w)) ∧
      ∀ z, ‖P.goal z - P.run f (P.model a b i j J) z‖ ≤ Real.exp err := by
  classical
  obtain ⟨A, B, ha, hb, α, β, γ, i, j, h⟩ := h
  let J : P.Gate ℂ := fun w => j * (B w.2 * A w.1 - b w.2 * a w.1) * i
  let f : P.Frame ℂ := Sum.elim α (Sum.elim β (fun z => γ z.1 z.2.1 z.2.2))
  refine ⟨f, i, j, J, ?_, ?_⟩
  · intro w
    rw [two_mul]
    exact (((hb _).mul_sub_mul (ha _)).mul_left j).mul_right i
  · have e : P.model a b i j J = fun w => j * B w.2 * A w.1 * i := by
      funext w
      simp [model, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    intro z
    rw [z.goal_eq, norm_sub_rev, run]
    by_cases hp : z.Pass
    · rw [if_pos hp]
      specialize h z.o _ _ _ _ _ _ _ hp.1 hp.2
      unfold Panel.Right
      split
      · rename_i hr
        rw [if_pos hr] at h
        exact h
      · rename_i hr
        rw [if_neg hr] at h
        exact h
    · rw [if_neg hp, if_neg (fun hr => hp (z.pass hr)), sub_self, norm_zero]
      exact (Real.exp_pos _).le
theorem run_close {f : P.Frame ℂ} {H G : P.Gate ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp 0) (hc : ∀ w, MatSmall e (H w - G w)) (z : P.Panel) :
    ‖P.run f H z - P.run f G z‖ ≤ Real.exp e := by
  rw [run, run]
  split
  · rw [← mul_sub, ← Matrix.sub_apply]
    exact (norm_mul_le_exp
      (norm_mul_le_exp (norm_mul_le_exp (hf _) (hf _)) (hf _)) (hc ..)).trans
      (by simp)
  · simpa using (Real.exp_pos e).le
theorem Regime.close_model [NeZero n] (R : P.Regime g s n)
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ} {J : P.Gate ℂ} {f : P.Frame ℂ}
    (dim : Nat.card S = Nat.card P.Msg)
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) (hf : ∀ l, ‖f l‖ ≤ Real.exp 0)
    {r r' e cap : ℝ}
    (hJ : ∀ w, LowRank r (J w))
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    (cl : CleanNear s n (logCard P.A) P.N r' e a b) (he : e ≤ cap)
    (hc : r + 2*r' ≤ P.cut s)
    {B Q : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ packet (P.layout g) B (P.benchmark g - discount s),
      ∀ z, ‖P.run f (P.model a b i j J) z - U z‖ ≤ (2:ℝ) ^ (-Q) := by
  obtain ⟨D, q, h⟩ := cl.fit dim he ha hb hi hj
  unfold Near at h
  choose X low small using h
  have hJX (w) : LowRank (r + 2*r') ((J+X) w) := (hJ w).add (low w)
  refine ⟨_, packet_mono le_rfl discount_price (R.packet_clean D q f hc hJX hB), ?_⟩
  intro z
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine run_close hf (fun w => ?_) z
  rw [model, Pi.add_apply, Pi.add_apply, add_comm (J w) (X w), ← add_assoc,
    add_sub_add_right_eq_sub, ← sub_sub]
  exact (small w).mono hQ
end Complex
variable (a : P.X → Matrix S S qbar) (b : P.Y → Matrix S S qbar)
  (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ)
public def template (J : P.Gate Poly) : P.Gate Poly :=
  P.model (fun x => (a x).map coeff) (fun y => (b y).map coeff) (i.map free) (j.map free) J
theorem spec_template (J : P.Gate Poly)
    {σ : Poly →+* ℂ} {ι : qbar →+* ℂ} (h : ∀ z, σ (coeff z) = ι z) :
    spec (template a b i j J) σ =
      P.model (fun x => (a x).map ι) (fun y => (b y).map ι)
        ((i.map free).map σ) ((j.map free).map σ) (spec J σ) := by
  have m (A : Matrix S S qbar) : (A.map coeff).map σ = A.map ι :=
    Matrix.ext (fun _ _ => h _)
  funext w
  rw [spec, template, model, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, m, m]
  · rfl
  · exact map_add σ
public abbrev stack {X : Type} (a : X → Matrix S S qbar) :=
  fun t : X × S × S => a t.1 t.2.1 t.2.2
theorem height_template {h : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    {J : P.Gate Poly}
    (hJ : ∀ v w t o, Bound v (J w t o) (v.arch (logCard S)))
    (f : P.Frame ℂ) {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f (template a b i j J)) ≤
      Real.log 2 + 3 * logCard S + 2 * h := by
  have a_fin := Set.finite_range (stack a)
  have b_fin := Set.finite_range (stack b)
  have ba := (Emb.Budget.logsAff a_fin).mono ha
  have bb := (Emb.Budget.logsAff b_fin).mono hb
  have bs := Emb.Budget.arch (K := qbar) (logCard_nonneg S)
  have tinc := bs.add ((bs.add ((bs.add (Emb.Budget.zero.add bb)).add ba)).add Emb.Budget.zero)
  have total := (Emb.Budget.arch (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add tinc
  refine height_sample _ ?_ (total.mono (le_of_eq (by ring))) hx
  intro v w t o
  rw [template, model, Matrix.add_apply]
  refine Bound.add (Bound.matMul (Bound.matMul (Bound.matMul ?_ ?_) ?_) ?_ _ _) ?_
  · exact fun _ _ => Bound.free _
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff b_fin (w.2, k, l))
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff a_fin (w.1, k, l))
  · exact fun _ _ => Bound.free _
  · exact (hJ v w t o).mono (by linarith only [ba.nonneg v, bb.nonneg v, bs.nonneg v])
theorem Regime.sample_witness [NeZero n]
    (R : P.Regime g s n)
    (dim : Nat.card S = Nat.card P.Msg)
    {r r' err e h cap B H δ Q : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    (reach : P.Reach r err (fun x => (a x).map (↑)) (fun y => (b y).map (↑)))
    (save : Often δ (fun σ =>
      let a' x := (a x).map (fun z => (σ z : ℂ))
      let b' y := (b y).map (fun z => (σ z : ℂ))
      (∀ x, MatSmall cap (a' x)) ∧
      (∀ y, MatSmall cap (b' y)) ∧
      CleanNear s n (logCard P.A) P.N r' e a' b'))
    (he : e ≤ cap) (hr' : 0 ≤ r')
    (hc : 2*r + 2*r' ≤ P.cut s)
    (hB₀ : 0 ≤ B)
    (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hH : Real.log 2 + 3 * logCard S + 2 * h ≤ H)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ zcl {V | ∃ T, Saving (P.layout g) B (P.benchmark g + 10000)
          (P.benchmark g - discount s) H δ Q T ∧ (fun z => (T z : ℂ)) = V},
      ∀ z, ‖P.goal z - U z‖ ≤ Real.exp err := by
  obtain ⟨f, i, j, M, hM, near⟩ := reach.model_exists
  obtain ⟨J, hJ, lowJ, boundJ⟩ := low hM
  let G := template a b i j J
  refine ⟨actual ∘ sample f G, mem_zcl_of_map_grid embed (sample f G) _
    (fun _ => infinite_roots qbar) ?_ id, ?_⟩
  swap
  · rw [actual_sample, spec_template (ι := embed) _ _ _ _ _ actual_coeff,
      actual_mat, actual_mat, hJ]
    exact near
  intro x hx
  refine ⟨eval x ∘ sample f G, ⟨?_, ?_, ?_⟩, rfl⟩
  · change (embed.comp (eval x)) ∘ sample f G ∈ _
    rw [map_sample]
    exact packet_mono le_rfl crude_price (R.packet_crude _ _ hB₀)
  · have hm := R.fin_bound (hM Classical.ofNonempty).nonneg (by linarith only [hc, hr'])
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]] at hm
    exact (height_template _ _ _ _ ha hb
      (fun v w t o => (boundJ v w t o).mono (v.arch_mono hm)) f hx).trans hH
  · refine save.mono le_rfl ?_
    rintro σ ⟨ha', hb', cl⟩
    let ι := embed.comp σ.toAlgHom.toRingHom
    let φ := ι.comp (eval x)
    change ∃ U ∈ packet (P.layout g) _ _, ∀ z, ‖(φ ∘ sample f G) z - U z‖ ≤ _
    have maps (z) : φ (coeff z) = ι z := congrArg ι (eval_coeff x z)
    rw [map_sample, spec_template _ _ _ _ _ maps]
    exact R.close_model dim (fun _ _ => grid_free hx ι _) (fun _ _ => grid_free hx ι _)
      (fun _ => grid_free hx ι _) (lowJ φ) ha' hb' cl he hc hB hQ
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- Exponential.Instructions.Gates
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
public structure Model (B : Board) where
  β : qbar
  w : ℕ
  D : ℝ
  P : ℕ
  h : Ready B β w D P
  C : Columns B
  valid : C.Valid β w D
  pad : B.Pad
  κ : (ZMod B.n)ˣ
  basis : C.Basis
  uniform : B.Reference pad
  basis_small : basis.Small (tiny B D)
  col_ref : ∀ i k c x, Near C.rankBudget (-prec D)
    (C.express β basis i k ((C.raw i k c x).map (fun a => (a : ℂ))))
    (C.ideal pad κ i k c x)
namespace Model
variable {B : Board} (M : Model B)
public abbrev J := Kernel.Jet B.Slot M.P
public abbrev State := M.C.S × M.J
public abbrev Mark := M.C.Labels × M.J
public instance nz_P : NeZero M.P := ⟨ne_of_gt (lt_of_lt_of_le (by decide) M.h.P_two)⟩
public abbrev Aux := B.Slot × M.C.Aux
public abbrev Spine := Fin M.P × M.C.Spine
public abbrev PortMark := B.Sig × M.Aux × M.Spine
set_option synthInstance.maxSize 512 in
public instance _inst_dec_mark : DecidableEq M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_mark : Fintype M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_dec_pmark : DecidableEq M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_pmark : Fintype M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_dec_state : DecidableEq M.State := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_state : Fintype M.State := inferInstance
public def shuffle : M.Mark ≃ M.PortMark where
  toFun
    | ((s,a,z),j,k) => (s,(k,a),j,z)
  invFun
    | (s,(k,a),j,z) => ((s,a,z),j,k)
  left_inv _ := rfl
  right_inv _ := rfl
public def relabel (A : Matrix M.Mark M.Mark ℂ) : Matrix M.PortMark M.PortMark ℂ :=
  Matrix.reindex M.shuffle M.shuffle A
theorem relabel_mul (A C : Matrix M.Mark M.Mark ℂ) :
    M.relabel (A * C) = M.relabel A * M.relabel C := by
  exact MatrixApprox.reindex_mul M.shuffle M.shuffle M.shuffle A C
theorem relabel_one : M.relabel 1 = 1 := MatrixApprox.reindex_one _
public abbrev Register (B : Board) := (i : B.Island) → B.Reads i
public def visible (m : M.Mark) : Register B :=
  fun i => B.reads M.pad i m.2.2 m.1.1
public def gauge (G : M.C.Basis) (n : ℕ) : Coord M.Mark M.State ℂ :=
  Coord.blockDiagonal (fun j : M.J => M.C.gauge M.β G (anchor B j.2 + n))
public def refEmb : qbar →+* ℂ := qbar.val.toRingHom
public def transform (e : qbar →+* ℂ) (G : M.C.Basis) (m n : ℕ)
    (A : Matrix M.State M.State qbar) : Matrix M.Mark M.Mark ℂ :=
  (M.gauge G n).change (M.gauge G m) (A.map e)
theorem transform_mul (e : qbar →+* ℂ) (G : M.C.Basis) (m n p : ℕ)
    (A C : Matrix M.State M.State qbar) :
    M.transform e G m p (A * C) = M.transform e G n p A * M.transform e G m n C := by
  unfold transform
  rw [Matrix.map_mul]
  exact Coord.change_mul ..
theorem transform_one (e : qbar →+* ℂ) (G : M.C.Basis) (m : ℕ) :
    M.transform e G m m 1 = 1 := by
  rw [transform, Matrix.map_one, Coord.change_one] <;> simp
public structure Save where
  emb : qbar →+* ℂ
  basis : M.C.Basis
  pad : B.Pad
  fix : emb M.β = M.β
  small : basis.Small (tiny B M.D)
  raw_small : ∀ i k c x,
    MatSmall (tiny B M.D) ((M.C.raw i k c x).map emb)
  col : ∀ i k c, ∃ clean : B.Arg i → Matrix M.C.Labels M.C.Labels ℂ,
    Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
    ∀ x, Near M.C.rankBudget (-((B.b : ℝ)^1000 * M.D))
      (M.C.express M.β basis i k ((M.C.raw i k c x).map emb))
      (clean x)
public inductive Mode
  | front | back
variable {X : Type}
public def allBack (pad : B.Pad) (z : B.Sig) (i : Fin B.ib) (k : B.Slot) :=
  B.reads pad (some i) k z
public def Ports (pad : B.Pad) (mode : Mode) (b : ℝ)
    (clean : X → Matrix M.Mark M.Mark ℂ) : Prop :=
  match mode with
  | .front => Ported Prod.fst (B.reads pad none) b (fun x => M.relabel (clean x))
  | .back => Ported (fun _ => ()) (fun _ => allBack pad) b (fun x => M.relabel (clean x))
public def rank : ℝ := Fintype.card M.State / rate B
public def mCost (c : ℝ) : ℝ := c * M.D - fee M.D
public def refCost (c : ℝ) : ℝ := c * share B M.D - fee M.D
public def diag (f : Register B → ℂ) : Matrix M.Mark M.Mark ℂ :=
  Matrix.diagonal (fun m => f (M.visible m))
public def Runs (mode : Mode) (m n : ℕ) (f : X → Register B → ℂ) (c : ℝ) : Prop :=
  (∀ x, MatSmall (M.refCost c) (M.diag (f x))) ∧
  ∃ A : X → Matrix M.State M.State qbar,
    MatHeight (M.mCost c) A ∧
    (∀ x, Near (c * M.rank) (M.refCost c - prec M.D)
      (M.transform refEmb M.basis m n (A x)) (M.diag (f x))) ∧
    ∀ s : M.Save,
      (∀ x, MatSmall (M.mCost c) (M.transform s.emb s.basis m n (A x))) ∧
      ∃ clean : X → Matrix M.Mark M.Mark ℂ,
        M.Ports s.pad mode (c * bandwidth B) clean ∧
        ∀ x, Near (c * M.rank) (M.mCost c - rate B * M.D)
          (M.transform s.emb s.basis m n (A x)) (clean x)
theorem rank_pos : 0 < M.rank :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) rate_pos
theorem refCost_mono : Monotone M.refCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.share_pos.le) _
theorem mCost_mono : Monotone M.mCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.Dpos.le) _
theorem ref_delta : 0 ≤ M.refCost (delta B) :=
  sub_nonneg.mpr M.h.fee_share
theorem m_delta : 100 * tiny B M.D ≤ M.mCost (delta B) := by
  unfold mCost
  linarith [M.h.fee_tiny, M.h.room', M.h.tiny_pos]
theorem m_delta_nonneg : 0 ≤ M.mCost (delta B) :=
  (mul_nonneg (by norm_num) M.h.tiny_pos.le).trans M.m_delta
theorem log_state :
    log (Fintype.card M.State) + 5 ≤ fee M.D := by
  rw [← Nat.card_eq_fintype_card, ← logCard, logCard_prod, logCard_prod]
  have hs := M.valid.size
  unfold logCard at *
  rw [Nat.card_fin, Nat.card_fin]
  linarith [M.h.fee_lower]
theorem log_mark : log (Fintype.card M.Mark) + 5 ≤ fee M.D := by
  rw [(M.gauge M.basis 0).card]
  exact M.log_state
theorem log_S : log (Fintype.card M.C.S) ≤ fee M.D := by
  have he : (Fintype.card M.C.S : ℝ) ≤ Fintype.card M.State := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) he).trans
    (by linarith [M.log_state])
theorem diag_mul (f g : Register B → ℂ) :
    M.diag (f * g) = M.diag f * M.diag g :=
  (Matrix.diagonal_mul_diagonal _ _).symm
theorem diag_one : M.diag 1 = 1 := Matrix.diagonal_one
variable {M} {mode : Mode}
namespace Ports
variable {pad : B.Pad} {a b : ℝ}
  {A C : X → Matrix M.Mark M.Mark ℂ}
theorem mono (h : M.Ports pad mode a A) (he : a ≤ b) : M.Ports pad mode b A := by
  cases mode <;> simp only [Model.Ports] at * <;> exact Ported.mono h he
theorem mul (h : M.Ports pad mode a A) (h' : M.Ports pad mode b C) :
    M.Ports pad mode (a + b) (fun x => A x * C x) := by
  cases mode <;> simp only [Model.Ports, relabel_mul] <;> exact Ported.mul h h'
set_option synthInstance.maxSize 512 in
theorem one : M.Ports pad mode 0 (fun _ : X => 1) := by
  cases mode <;> simp only [Model.Ports, relabel_one] <;> exact Ported.one
end Ports
namespace Runs
variable {m n p : ℕ} {a b : ℝ} {f g : X → Register B → ℂ}
theorem mono (h : M.Runs mode m n f a) (he : a ≤ b) : M.Runs mode m n f b := by
  have hr := mul_le_mul_of_nonneg_right he M.rank_pos.le
  have hs := M.mCost_mono he
  have ht := M.refCost_mono he
  obtain ⟨hd,A,ha,href,hsv⟩ := h
  refine ⟨fun x => (hd x).mono ht, A, ha.mono hs,
    fun x => (href x).mono hr (sub_le_sub_right ht _), fun s => ?_⟩
  obtain ⟨hc,C,hp,h⟩ := hsv s
  exact ⟨fun x => (hc x).mono hs, C,
    hp.mono (mul_le_mul_of_nonneg_right he bandwidth_pos.le),
    fun x => (h x).mono hr (sub_le_sub_right hs _)⟩
theorem mul (h : M.Runs mode n p f a) (h' : M.Runs mode m n g b) :
    M.Runs mode m p (f * g) (a + b) := by
  obtain ⟨hd,A,ha,hr,hs⟩ := h
  obtain ⟨hd',C,ha',hr',hs'⟩ := h'
  refine ⟨fun x => ?_, fun x => A x * C x, (ha.mul ha').mono ?_, fun x => ?_, fun s => ?_⟩
  · rw [Pi.mul_apply, diag_mul]
    exact ((hd x).mul (hd' x)).mono (by unfold refCost; linarith only [M.log_mark])
  · unfold mCost
    linarith only [M.log_state]
  · beta_reduce
    rw [add_mul, M.transform_mul _ _ _ n, Pi.mul_apply, diag_mul]
    refine ((hr x).symm.mul_precision (hr' x).symm (hd x) (hd' x)
      (zero_le_one.trans M.h.prec_one)).symm.mono le_rfl ?_
    unfold refCost
    linarith only [M.log_mark]
  · obtain ⟨hc,U,hp,h⟩ := hs s
    obtain ⟨hc',V,hp',h'⟩ := hs' s
    simp only [add_mul, M.transform_mul _ _ _ n]
    refine ⟨fun x => ((hc x).mul (hc' x)).mono ?_, _, hp.mul hp',
      fun x => ((h x).mul_precision (h' x) (hc x) (hc' x)
        (mul_nonneg rate_pos.le M.h.Dpos.le)).mono le_rfl ?_⟩
    all_goals unfold mCost; linarith only [M.log_mark]
theorem one : M.Runs mode m m (1 : X → Register B → ℂ) (delta B) := by
  have hr := mul_nonneg (delta_pos (B := B)).le M.rank_pos.le
  refine ⟨fun x => ?_, fun _ => 1, MatHeight.one.mono M.m_delta_nonneg,
    fun x => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, diag_one]
    exact MatSmall.one.mono M.ref_delta
  · simp only [transform_one, Pi.one_apply, diag_one]
    exact (Near.refl ..).mono hr le_rfl
  · simp only [transform_one]
    exact ⟨fun _ => MatSmall.one.mono M.m_delta_nonneg,
      _, Ports.one.mono (mul_nonneg delta_pos.le bandwidth_pos.le),
      fun _ => (Near.refl ..).mono hr le_rfl⟩
theorem prod {ι : Type} {f : ι → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode m m (f i) a) (t : Finset ι) :
    M.Runs mode m m (∏ i ∈ t, f i) (t.card * a + delta B) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_add] using (one (X := X) (M := M) (mode := mode) (m := m))
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm _ a, add_assoc]
    exact (h i).mul ih
theorem chain {f : Fin n → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode i.val (i.val + 1) (f i) a) :
    M.Runs mode 0 n (∏ i, f i) (n * a + delta B) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul, zero_add]
    exact one
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, Nat.cast_succ, add_mul, one_mul,
        add_comm _ a, add_assoc]
    exact (h (Fin.last n)).mul (ih fun i => h i.castSucc)
end Runs
variable (M)
theorem flat_small (k : B.Slot) {n : ℕ} (hn : n ≤ B.ib) :
    (flat M.β M.C.wt (anchor B k + n)).Small (tiny B M.D) := by
  let x := anchor B k + n
  let f (i : M.C.S) := (Complex.exp (M.β : ℂ) ^ x) ^ (M.C.wt i)
  have he (i : M.C.S) :
      ‖f i‖ = exp ((M.β : ℂ).re * x * M.C.wt i) := by
    rw [mul_comm _ (M.C.wt i : ℝ), mul_comm _ (x : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
    simp [f, Complex.norm_exp]
  have h (i : M.C.S) : |(M.β : ℂ).re * x * M.C.wt i| ≤ tiny B M.D := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ M.C.wt i by positivity)]
    refine le_trans ?_ (M.h.flat_bound k n hn)
    gcongr
    · exact Complex.abs_re_le_norm _
    · exact M.valid.wt_le i
  constructor
  · exact MatSmall.diagonal (f := f) fun i => by
      rw [he]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))
  · exact MatSmall.diagonal (f := fun i => (f i)⁻¹) fun i => by
      rw [norm_inv, he, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h i))
theorem gauge_small {G : M.C.Basis} (h : G.Small (tiny B M.D)) {n : ℕ} (hn : n ≤ B.ib) :
    (M.gauge G n).Small (3 * tiny B M.D) :=
  Coord.blockDiagonal_small fun j => (h.comp (M.flat_small j.2 hn)).mono
    (by linarith [M.log_S, M.h.fee_tiny])
theorem transform_small {s : M.Save} {m n : ℕ} (hm : m ≤ B.ib) (hn : n ≤ B.ib)
    {A : Matrix M.State M.State qbar} {a : ℝ} (h : MatSmall a (A.map s.emb)) :
    MatSmall (a + 8 * tiny B M.D) (M.transform s.emb s.basis m n A) :=
  (h.change (M.gauge_small s.small hn) (M.gauge_small s.small hm)).mono
    (by linarith [M.log_state, M.h.fee_tiny])
public def depth (i : B.Island) : ℕ := i.elim 0 (fun j => j.val + 1)
public def route (i : B.Island) : Mode := i.elim .front (fun _ => .back)
theorem depth_le (i : B.Island) : depth i ≤ B.ib := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt
theorem ports_route {i : B.Island} {pad : B.Pad} {a : ℝ}
    {clean : X → Matrix M.Mark M.Mark ℂ}
    (h : Ported Prod.fst (B.reads pad i) a (fun x => M.relabel (clean x))) :
    M.Ports pad (route i) a clean := by
  cases i with
  | none => exact h
  | some j =>
    exact h.relax (slot' := fun _ => ()) (read' := fun _ => allBack pad)
      (fun _ _ _ => rfl) (fun _ _ _ he => congrFun (congrFun he j) _)
section Column
variable (i : B.Island) (c : B.Col)
public def readCol (y : B.Arg i) : Matrix M.State M.State qbar :=
  Matrix.blockDiagonal (fun j : M.J => M.C.raw i j.2 c y)
theorem readCol_height : MatHeight (M.mCost (delta B)) (M.readCol i c) := by
  have h k : MatHeight (tiny B M.D) (M.C.raw i k c) :=
    matHeight_iff.mpr (M.valid.height ..)
  refine (MatHeight.collect h ?_).mono ?_
  swap
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mCost]
    linarith only [M.h.room, M.h.fee_tiny, M.h.tiny_pos,
      mul_le_mul_of_nonneg_right M.h.L_b M.h.tiny_pos.le]
  · intro y u v
    rw [readCol, Matrix.blockDiagonal_apply]
    split
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · simp
theorem readCol_map (y : B.Arg i) (e : qbar →+* ℂ) :
    (M.readCol i c y).map e =
      Matrix.blockDiagonal (fun j : M.J => (M.C.raw i j.2 c y).map e) := by
  ext
  simp only [readCol, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split <;> simp
theorem col_rank :
    ∑ _ : M.J, M.C.rankBudget ≤ delta B * M.rank := by
  rw [rank, Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Columns.rankBudget, ← mul_div_assoc (delta B), le_div_iff₀ rate_pos]
  have e := mul_le_mul_of_nonneg_right M.h.rank_col
    (show (0:ℝ) ≤ Fintype.card M.C.S * Fintype.card M.J by positivity)
  convert e using 1
  ring
theorem readCol_near {y : B.Arg i} {e : qbar →+* ℂ} {G : M.C.Basis} {a : ℝ}
    {clean : B.Slot → Matrix M.C.Labels M.C.Labels ℂ}
    (h : ∀ k, Near M.C.rankBudget a
      (M.C.express M.β G i k ((M.C.raw i k c y).map e))
      (clean k)) :
    Near (delta B * M.rank) a
      (M.transform e G (depth i) (depth i) (M.readCol i c y))
      (Matrix.blockDiagonal fun j : M.J => clean j.2) := by
  rw [transform, readCol_map, gauge, Coord.blockDiagonal_change]
  exact (Near.blockDiagonal (fun j : M.J => h j.2)).mono M.col_rank le_rfl
theorem runCol (arg : X → B.Arg i) :
    M.Runs (route i) (depth i) (depth i)
      (fun x r => colPhase M.κ i c (arg x) (r i)) (delta B) := by
  refine ⟨fun x => MatSmall.diagonal (fun m => ?_), _,
    (M.readCol_height i c).precomp arg, fun x => ?_, fun s => ?_⟩
  · simpa [colPhase, AddChar.norm_apply] using Real.one_le_exp M.ref_delta
  · have H := M.readCol_near i c (e := refEmb) (fun k => M.col_ref i k c (arg x))
    unfold Columns.ideal at H
    rw [Matrix.blockDiagonal_diagonal] at H
    exact H.mono le_rfl (by linarith only [M.ref_delta])
  · choose clean hPort hNear using fun k => s.col i k c
    refine ⟨fun x => ?_,
      fun x => Matrix.blockDiagonal fun j => clean j.2 (arg x),
      M.ports_route ?_, fun x => ?_⟩
    · have ht : MatSmall (tiny B M.D) ((M.readCol i c (arg x)).map s.emb) := by
        rw [readCol_map]
        exact MatSmall.blockDiagonal (fun _ => s.raw_small _ _ _ _)
      exact (M.transform_small (depth_le i) (depth_le i) ht).mono
        (by linarith [M.m_delta, M.h.tiny_pos])
    · refine (Ported.mux (fun k => (hPort k).precomp arg) ?_).mono M.h.port_col
      intro x a' k' m' j' z' a k m j z
      change Matrix.blockDiagonal (fun j : M.J => clean j.2 (arg x))
        ((a',m',z'),j',k') ((a,m,z),j,k) = _
      by_cases hk : k' = k <;>
        simp [Matrix.blockDiagonal_apply, hk]
    · refine (M.readCol_near i c (fun k => hNear k (arg x))).mono le_rfl ?_
      have h : rate B ≤ (B.b : ℝ)^1000 := M.h.rate_b.trans (le_self_pow₀ bb_one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h M.h.Dpos.le, M.m_delta_nonneg]
end Column
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- Exponential.Lift.Sense
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype
public abbrev Nodes := P.B.W → P.Zn
public def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)
public def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)
public def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)
lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))
public def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)
lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl
public def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val
public abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)
variable {E : P.B.W → ℂ} (hE : P.Sep E)
public def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h
public def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm
lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))
public abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n
lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ o)) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ o))) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel ((Int.castRingHom P.Zn ∘ o))
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ (Int.castRingHom ℂ ∘ o)
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i
variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)
public def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))))
lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.offset i k u v)))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ (P.offset i k u v))) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w
public def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)
lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have := P.dust_pos
  unfold fee; positivity
public abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))
public def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)
set_option synthInstance.maxSize 1024 in
public def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))
public def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))
lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Braid.Obstruction
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape Tensor Tensor.Dual Filter
public def L (D : ℝ) := D ^ (0.0001 : ℝ)
public def precision (D : ℝ) := D ^ (0.1 : ℝ)
public def θ (s : ℕ) := ((s : ℝ)^20)⁻¹
public def B (D : ℝ) := (L D)^2
public def H (s : ℕ) (D : ℝ) := (s : ℝ)^101 * D
public def Q (s : ℕ) (D : ℝ) := (s : ℝ)^300 * D
public structure Scales (s : ℕ) (D : ℝ) : Prop where
  big : 10^10 ≤ (s : ℝ)
  lo : 1 ≤ D
  wide : (s : ℝ) ≤ L D
theorem eventually_scales :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop, Scales s D := by
  filter_upwards [eventually_ge_atTop (10^10)] with s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually
      (eventually_ge_atTop (s : ℝ))] with D lo w
  exact ⟨by exact_mod_cast hs, lo, w⟩
variable {s : ℕ} {D : ℝ} (h : Scales s D)
include h
namespace Scales
theorem one_le : 1 ≤ (s : ℝ) := by linarith only [h.big]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le h.one_le
theorem Dpos : 0 < D := zero_lt_one.trans_le h.lo
theorem Lone : 1 ≤ L D := h.one_le.trans h.wide
theorem Lpos : 0 < L D := h.pos.trans_le h.wide
theorem precision_le : precision D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem L_le : L D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.0001:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem precision_pos : 0 < precision D := Real.rpow_pos_of_pos h.Dpos _
theorem B_big : 10000 ≤ B D :=
  le_trans (by linarith only [h.big, h.wide]) (le_self_pow₀ h.Lone (by decide))
theorem B_room : 23 * L D ≤ Real.log 2 * B D := by
  have hl : 46 ≤ L D := by linarith only [h.big, h.wide]
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right hl h.Lpos.le,
    mul_le_mul_of_nonneg_right half_le_log (sq_nonneg (L D))]
theorem discount_pos : 0 < discount s := zpow_pos h.pos _
theorem discount_le : discount s ≤ 1 :=
  (zpow_le_zpow_right₀ h.one_le (by decide : (-8:ℤ) ≤ 0)).trans_eq (zpow_zero _)
theorem θpos : 0 < θ s := inv_pos.mpr (pow_pos h.pos _)
theorem θle : θ s ≤ 1/4 := by
  rw [θ, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [h.big]) (le_self_pow₀ h.one_le (by decide))
theorem rate : 10^4 * √(θ s) * 10000 ≤ discount s := by
  have hs := h.pos
  rw [θ, Real.sqrt_inv, show (20:ℕ) = 10*2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity), discount, zpow_neg, zpow_ofNat]
  field_simp
  have hsq : (s : ℝ) ≤ (s : ℝ)^2 := le_self_pow₀ h.one_le (by decide)
  linarith only [hsq, h.big]
theorem ref_room :
    10^10 * B D * B D / discount s ≤ precision D * θ s := by
  have hl := h.Lpos
  have hs := h.pos
  rw [θ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
    discount, zpow_neg, zpow_ofNat, div_inv_eq_mul, B]
  calc
    _ ≤ L D * (L D)^2 * (L D)^2 * (L D)^8 * (L D)^20 := by
        gcongr
        · exact h.big.trans h.wide
        · exact h.wide
        · exact h.wide
    _ = (L D)^33 := by ring
    _ ≤ _ := by
      rw [L, precision, ← Real.rpow_mul_natCast h.Dpos.le]
      exact Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num)
theorem H_lower : D ≤ H s D :=
  le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
theorem Hpos : 0 < H s D := h.Dpos.trans_le h.H_lower
theorem Qpos : 0 < Q s D := mul_pos (pow_pos h.pos _) h.Dpos
theorem save_room :
    10^10 * B D * B D / discount s + 10^4 * H s D ≤ (1/s) * Q s D * θ s := by
  have c := h.ref_room.trans ((mul_le_of_le_one_right h.precision_pos.le
    (h.θle.trans (by norm_num))).trans (h.precision_le.trans h.H_lower))
  have hs := h.pos
  calc
    _ ≤ (1 + 10^4) * H s D := by rw [add_mul, one_mul]; gcongr
    _ ≤ (s : ℝ) * H s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Hpos.le
    _ = (s : ℝ)^102 * D := by rw [H]; ring
    _ ≤ (s : ℝ)^279 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
    _ = _ := by rw [Q, θ]; field_simp
theorem height {l : ℝ} (hl : l ≤ L D) :
    Real.log 2 + 3*l + 2 * ((s : ℝ)^100 * D) ≤ H s D := by
  have b : D ≤ (s : ℝ)^100 * D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have k : (6:ℝ) ≤ s := by linarith only [h.big]
  rw [H]
  linarith only [b, mul_le_mul_of_nonneg_right k (h.Dpos.le.trans b),
    log_le_one, hl.trans h.L_le, h.lo]
theorem save_precision {l : ℝ} (hl : l ≤ L D) :
    - ((s : ℝ)^2000000 * D) + (s : ℝ)^200 * D + 3*l + 2 ≤ Real.log 2 * -Q s D := by
  have a : D ≤ Q s D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have b : (s : ℝ)^200 * D ≤ Q s D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  have k : 7 * Q s D ≤ (s : ℝ)^2000000 * D := calc
    _ ≤ (s : ℝ) * Q s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Qpos.le
    _ = (s : ℝ)^301 * D := by rw [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  linarith only [a, b, k, hl.trans h.L_le, h.lo, mul_le_mul_of_nonneg_right log_le_one h.Qpos.le]
theorem ref_precision :
    Real.exp (-(D ^ (0.1 : ℝ))) ≤ (2 : ℝ) ^ (-precision D) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_left h.precision_pos.le log_le_one
end Scales
variable {P : Shape} {g : Scene} {n : ℕ} (R : P.Regime g s n)
include R
omit h in
theorem cut_room :
    2 * ((s : ℝ)^(-1000000 : ℤ) * Nat.card P.Msg) +
      2 * ((s : ℝ)^(-2000000 : ℤ) * Nat.card P.Msg) ≤ P.cut s := by
  rw [cut, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [R.absorb (c := 4) (by norm_num) (by decide : (-1000000:ℤ) < -50000),
    R.absorb (c := 4) (by norm_num) (by decide : (-2000000:ℤ) < -50000)]
variable (small : logCard P.Msg ≤ L D)
include small
theorem format_room : (Nat.card P.Panel : ℝ) ≤ (2:ℝ) ^ B D := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact logCard_le_iff_le_exp.mp
    (R.panel_bound.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans h.B_room))
theorem cost_room (T : P.Panel → ℂ) :
    TP (P.layout g) T (P.benchmark g + B D) := by
  refine (R.expensive T).tp.mono ?_
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [P.N_le_msg, small, h.B_room, h.Lone]
omit h R small
theorem NoBraid.assemblyStep [Transfer] : NoBraid := by
  filter_upwards [eventually_scales] with s hs
  filter_upwards [hs] with D h
  intro n _ P valid S _ _ dim small A C ha hc reach save
  obtain ⟨g, R⟩ := P.exists_regime valid (by linarith only [h.big])
  have msg : logCard P.Msg ≤ L D := by
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]]
    exact small
  have hD := h.Dpos
  obtain ⟨U, hU, near⟩ := R.sample_witness (B := B D) (H := H s D) (Q := Q s D)
    A C dim ha hc reach save
    (le_trans (neg_nonpos.mpr (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
      (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
    (mul_nonneg (zpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
    (by rw [dim]; exact cut_room R)
    (by linarith only [h.B_big])
    (by linarith only [h.B_room, msg, log_le_one, h.Lone])
    (h.height small) (h.save_precision small)
  exact Transfer.obstruction (P.isTarget g) R.width
    (by linarith only [h.B_big]) (format_room h R msg)
    h.discount_pos h.discount_le (by norm_num) h.B_big (cost_room h R msg)
    h.θpos h.θle h.rate h.Hpos.le (by positivity) h.Qpos.le h.precision_pos.le
    h.save_room h.ref_room hU (fun z => (near z).trans h.ref_precision)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end

-- Exponential.Instructions.Stitch
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
open scoped Kronecker
namespace Model
variable {B : Board} (M : Model B)
section multiplex
variable {S J K : Type} [DecidableEq S] [Zero K]
public def mux (f : S → Matrix J J K) : Matrix (S × J) (S × J) K :=
  Matrix.reindex (Equiv.prodComm J S) (Equiv.prodComm J S) (Matrix.blockDiagonal f)
theorem mux_apply (f : S → Matrix J J K) (i j : S × J) :
    mux f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 :=
  Matrix.blockDiagonal_apply f i.swap j.swap
end multiplex
public def step : Matrix M.State M.State qbar :=
  mux (fun i => Kernel.raw (anchor B) M.P (M.β * M.C.wt i))
public def jump : Matrix M.Mark M.Mark ℂ :=
  (1 : Matrix M.C.Labels M.C.Labels ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)
theorem step_height : SmallHeight (10 * M.D) M.step := by
  change MatHeight _ _
  refine M.h.kernel_height.restrict ?_
  intro _ i j
  rw [step, mux_apply]
  split
  · exact fun _ => ⟨⟨_, Nat.lt_succ_of_le (M.valid.wt_le i.1)⟩, _, _, rfl⟩
  · simp
public def freq (i : M.C.S) : ℂ := (M.β : ℂ) * M.C.wt i
public def radial (n : ℕ) : Coord M.State M.State ℂ :=
  Coord.diagonal (fun i => Complex.exp ((anchor B i.2.2 + n) * M.freq i.1))
    (fun _ => Complex.exp_ne_zero _)
public def level (G : M.C.Basis) : Coord M.Mark M.State ℂ :=
  G.kronecker (Coord.refl ℂ M.J)
theorem gauge_factor (G : M.C.Basis) (n : ℕ) :
    M.gauge G n = (M.level G).comp (M.radial n) := by
  have he (j : M.J) : flat (M.β : ℂ) M.C.wt (anchor B j.2 + n) =
      Coord.diagonal (fun i => Complex.exp ((anchor B j.2 + n) * M.freq i))
      (fun _ => Complex.exp_ne_zero _) := by
    apply Coord.ext
    dsimp [flat, Coord.diagonal]
    congr 1
    funext i
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_add, freq]
    congr 1
    ring
  unfold gauge Columns.gauge level radial
  simp_rw [he]
  rw [Coord.kronecker_refl, Coord.blockDiagonal_comp, Coord.blockDiagonal_diagonal]
variable {e : qbar →+* ℂ}
theorem step_map (he : e M.β = M.β) :
    M.step.map e = mux (fun i => Kernel.raw (anchor B) M.P (M.freq i)) := by
  ext i j
  rw [Matrix.map_apply, step, mux_apply, mux_apply]
  split
  · rw [← Matrix.map_apply (f := e), Kernel.raw_map, map_mul, map_natCast, he, freq]
  · exact map_zero e
theorem step_small (he : e M.β = M.β) : MatSmall M.D (M.step.map e) := by
  rw [M.step_map he]
  exact (MatSmall.blockDiagonal
    (fun i => (M.h.kernel_approx (M.valid.wt_le i)).1)).reindex _ _
public def twisted (i : M.C.S) : Matrix M.J M.J ℂ :=
  Kernel.twist (anchor B) M.P (M.freq i)
    (Kernel.raw (anchor B) M.P (M.freq i))
theorem radial_step (n : ℕ) (he : e M.β = M.β) :
    (M.radial (n+1)).change (M.radial n) (M.step.map e) = mux M.twisted := by
  rw [M.step_map he]
  ext ⟨i,j⟩ ⟨i',j'⟩
  unfold radial
  rw [Coord.diagonal_change_apply, mux_apply, mux_apply]
  dsimp only
  split
  next h =>
    subst i'
    rw [mul_right_comm, ← Complex.exp_neg, ← Complex.exp_add, twisted,
        Kernel.twist, Matrix.of_apply, Kernel.shift]
    push_cast
    congr 2
    ring
  · simp
theorem step_rank :
    ∑ _ : M.C.S, (10 * rate B * M.P) ≤ 10 * M.rank := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rank,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc 10, le_div_iff₀ rate_pos]
  convert mul_le_mul_of_nonneg_left M.h.rate_sq
    (show 0 ≤ (Fintype.card M.C.S : ℝ) * 10 * M.P by positivity) using 1 <;> ring
theorem twisted_near :
    Near (10 * M.rank) (-(4 * rate B * M.D)) (mux M.twisted)
      ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) := by
  have he : ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) =
      mux (fun _ => Kernel.raw (anchor B) M.P 0) := by
    ext i j
    simp [mux_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he]
  have h (i : M.C.S) :
      Near (10 * rate B * M.P) (-(4 * rate B * M.D))
        (M.twisted i) (Kernel.raw (anchor B) M.P 0) :=
    (M.h.kernel_approx (M.valid.wt_le i)).2
  exact ((Near.blockDiagonal h).reindex _ _).mono M.step_rank le_rfl
theorem step_near (n : ℕ) (he : e M.β = M.β) {G : M.C.Basis} (hG : G.Small (tiny B M.D)) :
    Near (100 * M.rank) (-(2 * rate B * M.D))
      (M.transform e G n (n+1) M.step) M.jump := by
  have hL : (M.level G).Small (tiny B M.D) := by
    rw [level, Coord.kronecker_refl]
    exact Coord.blockDiagonal_small fun _ => hG
  have h := M.twisted_near.change hL hL
  rw [level, Coord.kronecker_change, Coord.change_one, Coord.refl_change] at h
  rw [transform, M.gauge_factor, M.gauge_factor, Coord.comp_change, M.radial_step _ he]
  exact h.mono (by linarith [M.rank_pos]) (by
    linarith only [M.log_state, M.h.fee_tiny, M.h.tiny_D', M.h.rate_mul, M.h.D_one])
theorem jump_near : Near 0 (-(M.P : ℝ)) M.jump 1 := by
  apply MatSmall.near
  intro i j
  rw [Matrix.sub_apply, jump, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  have h := Kernel.pure_small M.P M.h.far i.2 j.2
  rw [Matrix.sub_apply, Matrix.one_apply] at h
  by_cases hij : i.1 = j.1
  · simpa [Prod.ext_iff, hij] using h
  · simp [Prod.ext_iff, hij, (Real.exp_pos _).le]
theorem step_reference (n : ℕ) :
    Near (100 * M.rank) (-prec M.D)
      (M.transform refEmb M.basis n (n+1) M.step) 1 := by
  have h := (M.step_near n (e := refEmb) rfl M.basis_small).trans M.jump_near
  rw [add_zero] at h
  refine h.mono le_rfl ?_
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [M.h.rate_mul, M.h.prec_D, M.h.D_one]
  · linarith only [M.h.prec_P, M.h.prec_one]
variable {X : Type}
theorem jump_ports (pad : B.Pad) :
    M.Ports pad .back (100 * bandwidth B) (fun _ : X => M.jump) := by
  let v : Matrix (B.Slot × M.Spine) (B.Slot × M.Spine) ℂ :=
    Matrix.of fun i j => if i.2.2 = j.2.2 then
      Kernel.raw (anchor B) M.P 0 (i.2.1,i.1) (j.2.1,j.1) else 0
  simp only [Ports]
  refine (Ported.shift v ?_).mono ?_
  · rintro _ s' k' a' ⟨j',z'⟩ s k a ⟨j,z⟩
    change M.jump ((s',a',z'),j',k') ((s,a,z),j,k) = _
    rw [jump, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hz : z' = z <;> simp [hz,v]
  · have hb : (B.b : ℝ) ≤ bandwidth B := le_self_pow₀ bb_one (by decide)
    linarith [M.h.log_slot, M.h.b_large]
theorem runStep {n : ℕ} (hn : n < B.ib) :
    M.Runs .back n (n+1) (1 : X → Register B → ℂ) 100 := by
  have href : 0 ≤ M.refCost 100 := M.ref_delta.trans (M.refCost_mono
    (delta_le.trans (by norm_num)))
  have hmacro : 10 * M.D ≤ M.mCost 100 := by
    unfold mCost
    linarith [M.h.fee_D, M.h.D_one]
  refine ⟨fun _ => ?_, fun _ => M.step, M.step_height.const.mono hmacro,
    fun _ => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, M.diag_one]
    exact MatSmall.one.mono href
  · rw [Pi.one_apply, M.diag_one]
    exact (M.step_reference n).mono le_rfl (by linarith)
  · refine ⟨fun _ => (M.transform_small hn.le hn (M.step_small s.fix)).mono ?_,
      _, M.jump_ports _, fun _ => (M.step_near n s.fix s.small).mono le_rfl ?_⟩
    · linarith [M.h.tiny_D, M.h.D_one]
    · linarith [M.h.rate_mul, M.h.D_one]
public def rootPhase {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) : ℂ :=
  ZMod.stdAddChar (κ.val * x)
theorem rootPhase_norm {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) :
    ‖rootPhase κ x‖ = 1 := AddChar.norm_apply _ _
public def query (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (r i j.1 j.2) ^ (x j).val
theorem query_eq (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) :
    M.query i x r = ∏ c, colPhase M.κ i c (Function.curry x) (r i) := by
  rw [query, Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
  have h {T : Type} (s : Finset T) (f : T → ZMod B.n) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    classical
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  simp only [colPhase, Finset.mul_sum, Function.curry, rootPhase, h,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm]
theorem rootPhase_inj {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) : Function.Injective (rootPhase κ) :=
  fun _ _ h => κ.isUnit.mul_right_inj.mp (ZMod.injective_stdAddChar h)
theorem runQuery (i : B.Island) (f : X → B.Cell × B.I i → Fin B.U) :
    M.Runs (route i) (depth i) (depth i) (fun x => M.query i (f x)) 2 := by
  let arg x := Function.curry (f x)
  let inst c x (r : Register B) := colPhase M.κ i c (arg x) (r i)
  have e : (fun x => M.query i (f x)) = ∏ c, inst c := by
    funext x r
    simp [Finset.prod_apply, query_eq, inst, arg]
  rw [e]
  refine (Runs.prod (fun c => M.runCol i c arg) Finset.univ).mono ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_comm, M.h.delta_col]
  linarith [delta_le (B := B)]
public def valsA (r : Register B) (j : B.Ia) := r none j.1 j.2
public def valsB (r : Register B) (j : B.Ib) := r (some j.1) j.2.1 j.2.2
public def phaseA (x : B.RailA) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsA r j) ^ (x j).val
public def phaseB (x : B.RailB) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsB r j) ^ (x j).val
theorem runA : M.Runs .front 0 0 M.phaseA (cap B) :=
  (M.runQuery none (fun x => x)).mono (by unfold cap; nlinarith [M.h.s_large])
theorem runB : M.Runs .back 0 B.ib M.phaseB (cap B) := by
  let arg (i : Fin B.ib) (x : B.RailB) := fun j => x ⟨i,j⟩
  let inst i x := M.query (some i) (arg i x)
  have e : M.phaseB = ∏ i, inst i := by
    funext x r
    rw [phaseB, Fintype.prod_sigma, Finset.prod_apply, Finset.prod_apply]
    rfl
  have h (i : Fin B.ib) : M.Runs .back i.val (i.val+1) (inst i) (2+100) := by
    rw [← mul_one (inst i)]
    exact Runs.mul (M.runQuery (some i) (arg i)) (M.runStep i.isLt)
  rw [e]
  apply (Runs.chain h).mono
  have hib : (B.ib : ℝ) ≤ B.s := by exact_mod_cast M.h.ib_le
  unfold cap
  nlinarith [M.h.s_large, delta_le (B := B)]
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- Exponential.Lift.Letters
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_labels (m : ℕ) : Fintype (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_labels (m : ℕ) : DecidableEq (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_state (m : ℕ) : Fintype (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_state (m : ℕ) : DecidableEq (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_shell (m : ℕ) : Fintype (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_shell (m : ℕ) : DecidableEq (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_model : Fintype P.Model := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_model : DecidableEq P.Model := inferInstance
public structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col
public instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)
public abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i
variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
public def pos := P.B.pos d.i d.k
public def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)
public def dirX := P.x d.i d.k (P.coeff d a b)
public def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0
public def dirY := signed b (P.insertY d P.e)
public def aim := P.insertY d P.w
lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]
lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _
lemma dirY_true : P.dirY d true = -P.dirY d false := rfl
section
variable {R : Type*} [CommRing R]
lemma cast_insertY (v) :
    (Matrix.map (P.insertY d v) (Int.castRingHom R)) = P.insertY d ((Int.castRingHom R ∘ v)) := by
  ext
  simp [insertY]
lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [mul_apply, insertY, h, mulVec, dotProduct]
  · simp [mul_apply, insertY, h]
lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * (Matrix.map (P.dirY d b) (Int.castRingHom R)) =
      (Matrix.map (P.dirY d b) (Int.castRingHom R)) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp
end
lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]
lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]
public inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter
public instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)
public def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]
lemma word_length : word.length = 8 := rfl
public def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod
lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]
lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp
public abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
public abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
public abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ
public def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b
public def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)
lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]
lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]
public abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)
public abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)
lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A
public def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)
lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl
variable {E}
public def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)
lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Instructions.Obstruction
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe Braid Readout MatrixApprox
namespace Model
variable {B : Board} (M : Model B)
public abbrev Raw := Matrix M.State M.State qbar
public abbrev Gate := Matrix M.Mark M.Mark ℂ
theorem rank_le :
    cap B * M.rank ≤ (B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State := by
  rw [rank, ← mul_div_assoc, Nat.card_eq_fintype_card, zpow_neg,
      zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ rate_pos (pow_pos bs_pos _),
      mul_comm (cap B), mul_assoc, cap, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bs_one (by decide)) (Nat.cast_nonneg _)
theorem refCost_le :
    M.refCost (cap B) - prec M.D ≤ -(M.D ^ (0.9 : ℝ)) := by
  rw [refCost, share, ← div_div, mul_div_cancel₀ _ cap_pos.ne']
  linarith [M.h.prec_lower, M.h.fee_one]
theorem mCost_le :
    M.mCost (cap B) ≤ (B.s : ℝ)^100 * M.D :=
  sub_le_self _ (zero_le_one.trans M.h.fee_one) |>.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bs_one (by decide)) M.h.Dpos.le)
public def glue (a : B.Ia → ZMod B.n) (b : B.Ib → ZMod B.n) : Register B
  | none, c, i => a (c,i)
  | some j, c, i => b ⟨j,c,i⟩
theorem glue_vals (r : Register B) : glue (valsA r) (valsB r) = r := by
  funext i
  cases i <;> rfl
public def group {t : ℕ} (e : B.Slot → B.Sig ≃ Register B × Fin t) :
    M.Mark ≃ Slots B (M.C.Aux × M.C.Spine × M.J × Fin t) where
  toFun
    | ((s,a,z),j) =>
      let r := e j.2 s
      (valsA r.1, valsB r.1, a, z, j, r.2)
  invFun
    | (x,y,a,z,j,u) => (((e j.2).symm (glue x y, u), a, z), j)
  left_inv := by
    rintro ⟨⟨s,a,z⟩, j⟩
    simp [glue_vals]
  right_inv := by
    rintro ⟨x,y,a,z,j,u⟩
    simp
    exact ⟨rfl,rfl⟩
public def rename {T : Type} [Fintype T] (e : M.Mark ≃ T) (G : M.C.Basis) (n : ℕ) :
    Coord T M.State ℂ := (Coord.perm ℂ e).comp (M.gauge G n)
public def refNear (n : ℕ) (A : M.Raw) (f : Register B → ℂ) : Prop :=
  Near (cap B * M.rank) (M.refCost (cap B) - prec M.D)
    (M.transform refEmb M.basis 0 n A) (M.diag f)
theorem ref_rename {T : Type} [Fintype T] [DecidableEq T] (e : M.Mark ≃ T)
    {n : ℕ} {A : M.Raw} {f : Register B → ℂ} (h : M.refNear n A f)
    {d : T → ℂ} (hd : ∀ m, f (M.visible m) = d (e m)) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State) (-(M.D ^ (0.9 : ℝ)))
      ((M.rename e M.basis n).change (M.rename e M.basis 0) (A.map refEmb))
      (Matrix.diagonal d) := by
  have he : Matrix.reindex e e (M.diag f) = Matrix.diagonal d := by
    ext
    simp [diag, Matrix.diagonal_apply, hd]
  rw [← he, rename, rename, Coord.comp_change, Coord.perm_change]
  exact (Near.reindex h e e).mono M.rank_le M.refCost_le
set_option synthInstance.maxSize 512 in
theorem reference {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ x, M.refNear 0 (A x) (M.phaseA x))
    (hc : ∀ y, M.refNear B.ib (C y) (M.phaseB y)) :
    Reference B (rootPhase M.κ) M.D
      (fun x => (A x).map refEmb) (fun y => (C y).map refEmb) := by
  obtain ⟨t, _, he⟩ := M.uniform
  choose e he using he
  have hr (m : M.Mark) : M.visible m = (e m.2.2 m.1.1).1 :=
    funext fun i => (he _ _ i).symm
  let g := M.rename (M.group e) M.basis
  refine ⟨_, inferInstance, inferInstance, g 0, g 0, g B.ib,
    fun x => M.ref_rename _ (ha x) ?_, fun y => M.ref_rename _ (hc y) ?_⟩
  all_goals intro m; rw [hr]; rfl
public def saving (s : M.Save) {X : Type} (mode : Mode) (n : ℕ)
    (A : X → M.Raw) : Prop :=
  (∀ x, MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n (A x))) ∧
  ∃ clean : X → M.Gate,
    M.Ports s.pad mode (cap B * bandwidth B) clean ∧
    ∀ x, Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n (A x)) (clean x)
theorem untransform_small (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw}
    (h : MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n A)) :
    MatSmall ((B.s : ℝ)^200 * M.D) (A.map s.emb) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  refine h'.mono ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.cap_extra M.h.Dpos.le]
public def renamed (s : M.Save) := M.rename M.shuffle s.basis
theorem untransform_near (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw} {C : M.Gate}
    (h : Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n A) C) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State)
      (-((B.s : ℝ)^2000000 * M.D))
      (A.map s.emb)
      ((M.renamed s n).inv * M.relabel C * (M.renamed s 0).mat) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  have eq : (M.gauge s.basis n).symm.change (M.gauge s.basis 0).symm C =
      (M.renamed s n).symm.change (M.renamed s 0).symm (M.relabel C) := by
    rw [← Coord.change_eq_iff]
    unfold renamed rename
    rw [Coord.comp_change, Coord.change_symm_change, Coord.perm_change]
    rfl
  rw [eq] at h'
  refine h'.mono M.rank_le ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.margin M.h.Dpos.le]
theorem save (s : M.Save) (hs : B.Masked s.pad)
    {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : M.saving s .front 0 A)
    (hc : M.saving s .back B.ib C) :
    Readout.Save B M.D
      (fun x => (A x).map s.emb) (fun y => (C y).map s.emb) := by
  obtain ⟨mask, hv, hf, hb⟩ := hs
  obtain ⟨ha, a, pa, ra⟩ := ha
  obtain ⟨hc, c, pc, rc⟩ := hc
  have hz := Nat.zero_le B.ib
  refine ⟨fun x => M.untransform_small s hz (ha x),
    fun y => M.untransform_small s le_rfl (hc y),
    B.Sig, M.Aux, M.Spine, B.Slot, inferInstance, inferInstance, inferInstance,
    Prod.fst, mask, M.h.logCard_sig, ?_, hv,
    fun x => M.relabel (a x), fun y => M.relabel (c y),
    M.renamed s 0, M.renamed s 0, M.renamed s B.ib, ?_, ?_,
    fun x => M.untransform_near s hz (ra x),
    fun y => M.untransform_near s le_rfl (rc y)⟩
  · rw [logCard_prod]
    exact (add_le_add le_rfl M.valid.aux_size).trans M.h.memory_last
  · simp only [Ports] at pa
    exact (pa.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => hf _ _ _ h)
  · simp only [Ports] at pc
    exact (pc.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => funext fun i => funext fun k => hb i k _ _ h)
theorem save_often {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ s, M.saving s .front 0 A) (hc : ∀ s, M.saving s .back B.ib C) :
    Arith.Often (1 / B.s) (fun σ => Readout.Save B M.D
      (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ)))) := by
  refine M.valid.saving.mono le_rfl ?_
  rintro σ ⟨hfix, hraw, pad, G, hp, hg, hcol⟩
  let s : M.Save :=
    ⟨refEmb.comp σ.toRingEquiv.toRingHom, G, pad,
      congrArg (fun z : qbar => (z : ℂ)) hfix, hg, hraw, hcol⟩
  exact M.save s hp (ha s) (hc s)
theorem size : logCard M.State ≤ M.D ^ (0.0001 : ℝ) := by
  rw [logCard, Nat.card_eq_fintype_card, ← fee]
  linarith [M.log_state]
end Model
open Filter Model
theorem NoColumn.assemblyStep (stop : Readout.NoApprox) : NoColumn := by
  unfold Readout.NoApprox at stop
  unfold NoColumn
  filter_upwards [stop, eventually_ge_atTop 10000] with s hs hsize
  rintro B rfl hB β w
  have large : Large B := ⟨hB, by exact_mod_cast hsize⟩
  have hu := eventually_all.mpr (fun κ : (ZMod B.n)ˣ =>
    hs B rfl hB _ (rootPhase_inj κ) (rootPhase_norm κ))
  filter_upwards [hu, large.ready β w] with D hd hr
  intro C hv
  obtain ⟨P,hp⟩ := hr
  obtain ⟨pad,κ,G,h1,h2,h3⟩ := hv.reference
  let M : Model B := ⟨β,w,D,P,hp,C,hv,pad,κ,G,h1,h2,h3⟩
  obtain ⟨_,a,ha,ra,sa⟩ := M.runA
  obtain ⟨_,b,hb,rb,sb⟩ := M.runB
  have : NeZero P := M.nz_P
  exact hd M.κ M.State M.size a b
    (ha.mono M.mCost_le).affineHeight_le
    (hb.mono M.mCost_le).affineHeight_le
    (M.reference ra rb)
    (M.save_often sa sb)
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end

-- Exponential.Lift.Save
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
instance _inst_dec_aux : DecidableEq P.Aux := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_aux : Fintype P.Aux := inferInstance
open Fintype
def localY (h : P.H) (xy : P.L.XY) := (P.tile h).val * P.baseChart.lo (xy,h)
structure Tight : Prop where
  hits (d : P.Addr) (a : d.Arg) :
    P.Hits d.i d.k (P.coeff d a false) (P.aim d)
  kick (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (xy : P.L.XY) :
    P.Hits d.i d.k (P.coeff d a b) (P.localY h xy)
  x (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n
  y (d : P.Addr) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window
  xFee : card (P.V × P.L.Lens) * P.dust + P.fee ≤ P.rate
  yFee : card P.L.Axis * P.dust ≤ P.rate
  fee : P.fee ≤ P.rate
abbrev Wire (m : ℕ) := Bool → Matrix (P.Spine m) (P.Spine m) ℂ
variable (m : ℕ) (E : P.B.W → ℂ) (M : P.Mode)
variable (w : P.Wire m) (d : P.Addr)
def saveMotion (b : Bool) := (P.sys E M.σ).wire (w b) (P.chart m M.σ).edge
def Respects :=
  ∀ b j i, w b j i ≠ 0 → (P.chart m M.σ).center j = (P.chart m M.σ).center i
def saveDecoder {E} (hE : P.Sep E) : P.Decoder m :=
  P.decoder m ((P.chart m M.σ).basis (P.sys E M.σ) (P.sonde hE M))
def head (j : P.Spine m) : P.H :=
  P.deck.gal M.σ j.1
abbrev Ported (cost : ℝ) (f : d.Arg → P.ModelMat m) :=
  Braid.Ported (fun _ => ()) (fun _ => P.B.reads M.pad d.i d.k) cost f
section Slide
def slide (go : P.H → P.L.XY → P.L.XY)
    (phase : P.H → P.L.XY → P.B.Reads d.i → ℂ) : P.ModelMat m :=
  P.parade m (route
    (fun s => (go (P.head m M s.2) s.1, s.2))
    (fun s => diagonal (fun z => phase (P.head m M s.2) s.1
      (P.B.reads M.pad d.i d.k (z.2 ∘ Prod.swap)))))
lemma sig_swap_injective :
    Function.Injective (fun i : P.B.Sig => i ∘ Prod.swap) :=
  fun _ _ h => funext fun c => congrFun h c.swap
lemma port_slide (go : d.Arg → P.H → P.L.XY → P.L.XY)
    (phase : d.Arg → P.H → P.L.XY → P.B.Reads d.i → ℂ) :
    P.Ported m M d (logCard P.H)
      (fun a => P.slide m M d (go a) (phase a)) := by
  refine ⟨P.H, inferInstance, inferInstance, le_rfl,
    (fun h a r => .of fun u' u =>
      if u' = (u.1, go a h u.2) then phase a h u.2 r else 0),
    (fun h => .of fun j' j => if h = P.head m M j ∧ j' = j then 1 else 0), ?_⟩
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  rw [Fintype.sum_eq_single (P.head m M j)]
  swap
  · intro h hn; simp [hn]
  simp only [of_apply, slide, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    route_apply, diagonal_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true,
    true_and, mul_ite, mul_one, mul_zero]
  by_cases h : i' = i
  · subst i'
    simp only [and_true, ↓reduceIte, ← ite_and]
    exact if_congr (and_assoc.trans (and_comm.trans and_assoc)) rfl rfl
  · simp [h]
def serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) : P.ModelMat m :=
  P.parade m (.of fun (z',s') (z,s) =>
    if s'.1 = s.1 ∧ z' = z then v s'.2 s.2 else 0)
lemma port_serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) :
    P.Ported m M d (logCard P.H) (fun _ => P.serve m v) := by
  refine ⟨Unit, inferInstance, inferInstance, ?_, fun _ _ _ => 1, fun _ => v, ?_⟩
  · rw [logCard_unit]; exact logCard_nonneg _
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  simp only [serve, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    of_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true, one_apply,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1⟩⟩ rfl rfl
end Slide
variable (a : d.Arg)
def plan : Letter → P.ModelMat m
  | .X b => P.slide m M d
      (fun h xy => (xy.1 + (P.sys E M.σ).dx (P.dirX d a b) (P.frame h), xy.2))
      (fun h xy => P.response M d.i (P.coeff d a b) (P.localY h xy))
  | .Y b => P.slide m M d
      (fun h xy => (xy.1, xy.2 + P.L.dy (P.frame h) (P.dirY d b)))
      (fun _ _ _ => 1)
  | .H b => P.serve m (w b)
lemma port_plan (l) :
    P.Ported m M d (logCard P.H) (fun a => P.plan m E M w d a l) := by
  cases l <;> simp only [plan]
  case X => exact P.port_slide ..
  case Y => exact P.port_slide ..
  case H => exact P.port_serve ..
lemma port_play :
    P.Ported m M d (8 * logCard P.H) (fun a => play (P.plan m E M w d a)) := by
  rw [← play_count]
  exact Braid.Ported.list_prod (g := fun l a => P.plan m E M w d a l)
    (fun l _ => P.port_plan ..)
variable {E}
lemma save_decode (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) (l) :
    RankErr P.rate
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (P.cmd m E M.σ d a (P.saveMotion m E M w) l))
      (P.plan m E M w d a l) := by
  rw [saveDecoder, decode]
  cases l
  case H b =>
    rw [cmd, saveMotion, Chart.decode_wire _ _ _ _ (hw b), plan, serve]
    exact (RankErr.refl _).mono P.rate_pos.le
  case Y b =>
    rw [cmd, plan, slide]
    simp only [diagonal_one]
    apply RankErr.reindex
    exact ((P.chart m M.σ).decode_Y (P.sys E M.σ) (P.dirY d b) (P.sonde hE M)
      (fun _ _ _ => ht.y d b _ _ _)).mono ht.yFee
  case X b =>
    rw [cmd, plan, slide]
    apply RankErr.reindex
    apply RankErr.mono _ ht.xFee
    let act (s : P.Shell m) :=
      P.diagResponse M d.i d.k (P.coeff d a b) (P.localY (P.head m M s.2) s.1)
    refine (P.chart m M.σ).decode_X (P.sys E M.σ) (P.dirX d a b) (P.sonde hE M)
      (fun _ _ _ => ht.x d a b _ _ _) P.fee_nonneg (w := act) (fun s => ?_)
    rw [Chart.kick, Chart.xStep, Matrix.mul_assoc]
    exact P.sense hE M _ _ _ _ (ht.kick d a b (P.head m M s.2) s.1)
lemma save_decodes (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) :
    RankErr (8 * P.rate)
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (play (P.cmd m E M.σ d a (P.saveMotion m E M w))))
      (play (P.plan m E M w d a)) := by
  rw [← play_count, play, play, Coord.change_list_prod]
  exact RankErr.list_prod fun _ _ => P.save_decode m M w d a hE hw ht _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Lift.Drive
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
def rep : AGL P.s.ι ℂ →* Matrix P.L.Leaf P.L.Leaf ℂ where
  toFun g := P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d g).val)
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [_root_.map_mul, Units.val_mul, Book.H_mul, ← mul_kronecker_mul, Matrix.one_mul]
def repCost := P.B.n ^ (P.B.b ^ 5)
abbrev Instrument (m : ℕ) := Gate P.s.V P.deck P.rep 1 P.cost P.A P.repCost m
lemma rep_dR (E) (σ) (g : AGL P.s.ι ℤ) :
    P.rep (P.s.V.dR g) =
      P.L.book.H (1 ⊗ₖ (P.sys E σ).lin (AGL.sym P.s.d g)) := by
  have he : P.s.V.dR g =
      AGL.linear P.s.V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear P.s.V.P)⁻¹ := rfl
  change P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d (P.s.V.dR g)).val) = _
  rw [he, _root_.map_mul, _root_.map_mul, map_inv, ← AGL.map_sym]
  rfl
open Fintype
abbrev Band (m : ℕ) := P.deck.State m P.L.Leaf
def std (m : ℕ) (b : Bool) : Matrix (P.Band m) (P.Band m) ℂ :=
  P.deck.ideal P.s.V P.rep m (P.pulse b).1
def shiftBand (m : ℕ) (σ : P.Gal) : Equiv.Perm (P.Band m) :=
  .prodCongr (.prodCongr (P.deck.gal σ) (.refl _)) (.refl _)
variable {m : ℕ} (g : P.Instrument m) (E : P.B.W → ℂ) (b : Bool)
def mech : P.GateMat m qbar := P.L.inflate (g.mat (P.pulse b))
lemma mat_gal (σ : P.Gal) :
    (g.mat (P.pulse b)).map (P.emb σ) =
      reindex (P.shiftBand m σ).symm (P.shiftBand m σ).symm
        ((g.mat (P.pulse b)).map qbar.val) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  exact congrArg (qbar.val) (g.invariant _ σ h' i' j' h i j)
lemma mat_ref :
    MatSmall (-(m : ℝ))
      ((g.mat (P.pulse b)).map qbar.val - P.std m b) := by
  simpa only [std, Nat.cast_one, one_mul] using g.ref (P.pulse b)
lemma mech_small (σ : P.Gal) {t : ℝ} (h : MatSmall t (P.std m b)) :
    MatSmall (max (-(m : ℝ)) t + 1) ((P.mech g b).map (P.emb σ)) := by
  rw [mech, map_inflate, mat_gal]
  have hm := (P.mat_ref g b).add h
  rw [sub_add_cancel] at hm
  exact P.L.small_inflate (hm.reindex _ _)
def rel (m : ℕ) : ℝ := P.rate * card (P.State m)
lemma rel_nonneg : 0 ≤ P.rel m := mul_nonneg P.rate_pos.le (by positivity)
lemma std_eq :
    P.std m b = (P.sys E 1).bare (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  simp only [std, Deck.ideal, System.bare, of_apply, basisMap_apply]
  rw [P.rep_dR E 1, move]
  simp [jump]
lemma ref_wire :
    P.refMotion m E b =
      (P.sys E 1).wire (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) :=
  System.refH_wire ..
lemma near_ref :
    Near (P.rel m) (-(m : ℝ)) ((P.mech g b).map (P.emb 1)) (P.refMotion m E b) := by
  rw [mech, map_inflate, ref_wire, System.wire, ← std_eq]
  apply near_inflate
  exact (P.mat_ref g b).near.mono (mul_nonneg P.rate_pos.le (by positivity)) le_rfl
variable (M : P.Mode)
private lemma locate (A : Matrix (P.Band m) (P.Band m) ℂ)
    (hA : P.deck.Localizes P.s.V P.rep P.A A) :
    ∃ c : Matrix (P.Spine m) (P.Spine m) ℂ,
      (∀ j i, c j i ≠ 0 →
        (P.chart m M.σ).center j = (P.chart m M.σ).center i) ∧
      reindex (P.shiftBand m M.σ).symm (P.shiftBand m M.σ).symm A =
        (P.sys E M.σ).bare c (P.chart m M.σ).edge := by
  choose c hc hc' using (fun j i : P.Spine m =>
    hA (P.deck.gal M.σ j.1) j.2 (P.deck.gal M.σ i.1) i.2)
  refine ⟨.of c, fun j i hn => ?_, ?_⟩
  · rw [chart_center, chart_center, hc j i hn]
  · ext ⟨j',k'⟩ ⟨j,k⟩
    refine (hc' j' j k' k).trans ?_
    rw [P.rep_dR E M.σ, _root_.map_mul, map_inv]
    rfl
lemma near_save :
    ∃ w : P.Wire m, P.Respects m M w ∧
      ∀ b, Near (P.rel m) (-(P.A * (m : ℝ)))
        ((P.mech g b).map (P.emb M.σ)) (P.saveMotion m E M w b) := by
  choose A loc near using (fun b => g.loc (P.pulse b) P.A2 le_rfl (P.pulse b).2)
  choose c hc he using (fun b => P.locate E M _ (loc b))
  refine ⟨c, hc, fun b => ?_⟩
  rw [mech, map_inflate, mat_gal, saveMotion, System.wire, ← he]
  apply near_inflate
  rw [rate, mul_comm, ← div_eq_mul_inv]
  exact (near b).reindex _ _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Lift.Raw
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
section Flat
variable (d : P.Addr)
def signal := Complex.exp P.s.β ^ P.pos d
def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)
def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1
variable {m : ℕ}
lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]
lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]
lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]
lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]
lemma grad_wire (S : P.L.System) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, System.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, System.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]
lemma grad_Y (S : P.L.System) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, System.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, System.YB, level_yBlock]
lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]
end Flat
section Readout
variable {R S : Type*} [CommRing R] [CommRing S]
def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * (Matrix.map (P.dirX d a b) (Int.castRingHom R))
lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : ((Matrix.map (P.dirX d a b) (Int.castRingHom R))).map φ = (Matrix.map (P.dirX d a b) (Int.castRingHom S)) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val
end Readout
variable (m : ℕ)
def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  (Matrix.map (P.dirX d a b) (Int.castRingHom P.Zn)) * (P.frame j.1).val
def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)
def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom qbar)))
variable (u : P.T → qbar)
def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)
def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)
variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [System.X]
  simp_rw [dirX, sys_dx]
  rfl
lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [System.Y, System.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]
lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))).map (P.emb σ) = (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]
abbrev taps := P.emb 1 ∘ u
lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]
lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Lift.Build
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype Instructions
def price (m : ℕ) : ℝ := (P.B.b : ℝ)^1200 * m
def allowance (m : ℕ) : ℝ := P.price m / (P.B.b : ℝ)^600
def token (m : ℕ) : ℝ := m / 1000
structure Timed (m : ℕ) : Prop where
  tight : P.Tight
  aux : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200
  ports : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000
  rate : 16 * P.rate ≤ ((P.B.b : ℝ)^600)⁻¹
  length : 1000 ≤ (m : ℝ)
  dim : Real.log (card (P.State m)) ≤ token m
  size : logCard (P.State m) ≤ P.price m ^ (0.00001 : ℝ)
  spend : (m : ℝ) ≤ P.allowance m
  refCost : P.price m ^ (0.99 : ℝ) ≤ m / 2
  saveCost : (P.B.b : ℝ)^1000 * P.price m ≤ P.A * (m : ℝ) / 2
  grad (d) : (P.grad d m).Small (token m)
  std (b) : MatSmall (token m) (P.std m b)
  y (d b) :
    MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))))
structure Tuned (m : ℕ) (u : P.T → qbar) (E : P.B.W → ℂ) : Prop where
  sep : P.Sep E
  ref : (P.refDecoder m sep).Small (token m)
  save (M) : (P.saveDecoder m M sep).Small (token m)
  x (M : P.Mode) (d a b) :
    MatSmall (token m) ((P.mechX m u d a b).map (P.emb M.σ))
  error (M : P.Mode) (d a b) :
    MatSmall (-(P.A * (m : ℝ)))
      ((P.grad d m).change (P.grad d m) ((P.mechX m u d a b).map (P.emb M.σ)) -
        (P.sys E M.σ).X (P.F m M.σ) (P.dirX d a b))
variable {m : ℕ}
def Affordable (u : P.T → qbar) (g : P.Instrument m) : Prop :=
  ∀ d, affineHeight (fun x : d.Arg × P.State m × P.State m => P.raw u g d x.1 x.2.1 x.2.2)
    ≤ P.allowance m
variable {P} {u : P.T → qbar} {E : P.B.W → ℂ}
  (T : P.Timed m) (U : P.Tuned m u E)
include T in
lemma Timed.token_one : 1 ≤ token m := by unfold token; linarith [T.length]
include T in
lemma Timed.token_le : token m ≤ P.allowance m := by
  refine le_trans ?_ T.spend
  unfold token; linarith [T.length]
variable (g : P.Instrument m) (M : P.Mode) (d : P.Addr) (a : d.Arg)
include T U
lemma small_letter (l) :
    MatSmall (2 * token m) ((P.letter u g d a l).map (P.emb M.σ)) := by
  have le : token m ≤ 2 * token m := by linarith [T.token_one]
  cases l
  case X => rw [letter]; exact (U.x M _ _ _).mono le
  case Y =>
    rw [letter, P.map_mechY m E, exact_Y]
    exact (T.y _ _).mono le
  case H b =>
    rw [letter]
    refine (P.mech_small g b M.σ (T.std b)).mono ?_
    rw [max_eq_right (by linarith [T.token_one, T.length])]
    linarith [T.token_one]
lemma small_raw :
    MatSmall (P.allowance m) ((P.raw u g d a).map (P.emb M.σ)) := by
  rw [play_map, play]
  refine (MatSmall.list_prod (fun l _ => small_letter T U g M d a l)).mono ?_
  rw [word_length]
  have := T.dim
  unfold token at *
  linarith only [this, T.length, T.spend]
lemma simulate
    (motion : Bool → P.GateMat m ℂ) (v : ℝ)
    (vlo : (m : ℝ) ≤ v) (vhi : v ≤ P.A * (m : ℝ))
    (comm : ∀ b, (P.grad d m).change (P.grad d m) (motion b) = motion b)
    (hH : ∀ b, Near (P.rel m) (-v) ((P.mech g b).map (P.emb M.σ)) (motion b))
    (G : P.Decoder m) (hG : G.Small (token m))
    (w : P.ModelMat m)
    (hw : RankErr (8 * P.rate) (G.change G (play (P.cmd m E M.σ d a motion))) w) :
    Near (card (P.State m) / (P.B.b : ℝ)^600) (-(v / 2))
      ((G.comp (P.grad d m)).change (G.comp (P.grad d m))
        ((P.raw u g d a).map (P.emb M.σ))) w := by
  let f l := (P.grad d m).change (P.grad d m) ((P.letter u g d a l).map (P.emb M.σ))
  have hf (l) : MatSmall (6 * token m) (f l) :=
    ((small_letter T U g M d a l).change (T.grad d) (T.grad d)).mono (by linarith only [T.dim])
  have hn (l) : Near (P.rel m) (6 * token m - v) (f l) (P.cmd m E M.σ d a motion l) := by
    unfold f
    cases l
    case X b =>
      rw [letter, cmd]
      exact (U.error M d a b).near.mono P.rel_nonneg (by linarith only [vhi, T.token_one])
    case Y b =>
      rw [letter, cmd, P.map_mechY m E, grad_Y]
      exact (Near.refl _ _).mono P.rel_nonneg le_rfl
    case H b =>
      rw [letter, cmd, ← comm]
      exact ((hH b).change (T.grad d) (T.grad d)).mono le_rfl (by linarith only [T.dim, T.token_one])
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans vlo
  rw [Coord.comp_change, play_map, play, Coord.change_list_prod]
  refine (((Near.list_prod hv (fun l _ => hn l) (fun l _ => hf l)).change hG hG).trans_lowRank
    hw.low).mono ?_ ?_
  · rw [G.card, rel, word_length]
    push_cast
    calc
      _ = card (P.State m) * (16 * P.rate) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left T.rate (by positivity)
  · rw [word_length]
    have := T.dim
    unfold token at *
    linarith only [this, T.length, vlo]
omit T U
lemma A_mul_ge (P : Config) (m : ℕ) : (m : ℝ) ≤ P.A * (m : ℝ) :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.Apos)
variable [NeZero m]
def columns (u : P.T → qbar) (g : P.Instrument m) : Columns P.B where
  S := P.State m
  wt := P.wt
  raw i k c := P.raw u g ⟨i,k,c⟩
  Aux := P.Aux
  Spine := P.Spine m
include T U
lemma reference :
    (columns u g).Reference P.s.β (P.price m) := by
  refine ⟨P.pad, P.κ, P.refDecoder m U.sep, P.refPad, U.ref.mono T.token_le, ?_⟩
  intro i k c x
  let d : P.Addr := ⟨i,k,c⟩
  have hs := simulate T U g P.home d x (P.refMotion m E) m le_rfl (P.A_mul_ge m)
    (fun b => by rw [ref_wire, grad_wire])
    (fun b => P.near_ref g E b)
    _ U.ref _ ((P.ref_decodes m d x U.sep (T.tight.hits d x)).mono
      (T.tight.fee.trans (by linarith only [P.rate_pos])))
  exact hs.mono le_rfl (neg_le_neg T.refCost)
lemma saving (hm : P.B.Masked M.pad) :
    (columns u g).Saving P.s.β (P.price m) M.σ.val := by
  refine ⟨(mem_GK _).mp M.fixed _ P.s.β_mem, fun i k c x => small_raw T U g M ⟨i,k,c⟩ x,
    M.pad, P.saveDecoder m M U.sep, hm, (U.save M).mono T.token_le, ?_⟩
  obtain ⟨w, hw, hH⟩ := P.near_save g E M
  intro i k c
  let d : P.Addr := ⟨i,k,c⟩
  refine ⟨fun x => play (P.plan m E M w d x),
    Braid.Ported.mono (P.port_play m E M w d) T.ports, fun x => ?_⟩
  have hs := simulate T U g M d x (P.saveMotion m E M w) (P.A * (m : ℝ)) (P.A_mul_ge m) le_rfl
    (fun b => by rw [saveMotion, grad_wire]) hH
    _ (U.save M) _ (P.save_decodes m M w d x U.sep hw T.tight)
  exact hs.mono le_rfl (neg_le_neg T.saveCost)
lemma valid_columns (hu : P.Affordable u g) :
    (columns u g).Valid P.s.β P.wtMax (P.price m) where
  wt_le := P.wt_le
  size := T.size
  aux_size := T.aux
  height i k c := hu ⟨i,k,c⟩
  reference := reference T U g
  saving := by
    rw [one_div]
    apply Often.mono P.saves le_rfl
    rintro σ ⟨h,h',pad,τ,hm,hr⟩
    exact saving T U g ⟨⟨σ,h'⟩,h,pad,τ,hr⟩ hm
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- Exponential.Lift.Issue
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker
variable (P : Config)
section
abbrev α := P.s.α
def seedTap : P.T → ℂ
  | (⟨i,k,j⟩,v) => P.s.u i k j v
lemma C_map :
    P.C.val.map P.α.ι = affMat P.s.d (P.s.V.P.val.map P.α.ι) 0 :=
  map_affMat_linear _ _ P.α.ι.toRingHom
lemma solder (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.α.ι (P.signal d) • P.readX P.seedTap d a b =
      P.readX (P.link P.s.ev) d a b * P.C⁻¹.val.map P.α.ι := by
  suffices h :
      P.α.ι (P.signal d) • (P.readX P.seedTap d a b * P.C.val.map P.α.ι) =
      P.readX (P.link P.s.ev) d a b by
    rw [← h, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one, Matrix.mul_one] <;> simp
  ext i v
  refine congrFun (show P.α.ι (P.signal d) •
    ((P.readX P.seedTap d a b).row i ᵥ* P.C.val.map P.α.ι) =
    (P.readX (P.link P.s.ev) d a b).row i from ?_) v
  rw [signal, _root_.map_pow, C_map]
  rw [readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (P.s.law _ _ j)
structure Feed where
  u : P.T → P.α.s.portableAlg
  E : ℕ → P.B.W → ℂ
  repU (t) : P.α.Rep (fun r => P.α.s.portableSpec r (u t)) (P.seedTap t)
  field (t) : ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r (u t) : ℂ) ∈ P.s.K
  repE (i) : P.α.Rep (fun r => E r i) (P.s.ev i)
lemma exists_feed : Nonempty P.Feed := by
  have tap (t : P.T) :
      ∃ z : P.α.s.portableAlg,
        P.α.Rep (fun r => P.α.s.portableSpec r z) (P.seedTap t) ∧
        ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r z : ℂ) ∈ P.s.K := by
    obtain ⟨⟨i,k,j⟩,v⟩ := t
    obtain ⟨x, hx, hr, hf⟩ := P.s.u_light i k j v
    obtain ⟨y, hy, he⟩ := hx.light'.floating.portable
    refine ⟨⟨y,hy⟩, hr.congr' he.symm, (he.and hf).mono fun r h => ?_⟩
    have e : (y r : ℂ) = x r := h.1
    exact show (y r : ℂ) ∈ P.s.K from e.symm ▸ h.2
  choose u hu hf using tap
  choose E hE using fun i => P.α.exists_rep (P.s.ev i)
  exact ⟨u, fun r i => E i r, hu, hf, hE⟩
lemma rep_sense {l : ℕ → P.T → ℂ} {l₀ : P.T → ℂ}
    (hl : ∀ t, P.α.Rep (fun r => l r t) (l₀ t))
    (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r => (P.L.sense (l r) * (Matrix.map x (Int.castRingHom ℂ))) i j)
      ((P.L.sense l₀ * (Matrix.map x (Int.castRingHom ℂ))) i j) := by
  simp_rw [P.L.sense_mul, dotProduct]
  apply Scale.rep_sum
  intro t _
  exact (hl t).mul (P.α.rep_qbar (x (i,t) j))
namespace Feed
variable {P} (f : P.Feed)
def wireTap (r : ℕ) := P.α.s.portableSpec r ∘ f.u
lemma stable :
    ∀ᶠ r in P.α.ultra, ∀ M : P.Mode, P.emb M.σ ∘ f.wireTap r = P.taps (f.wireTap r) :=
  (eventually_all.mpr f.field).mono fun r h M =>
    funext fun t =>
      congrArg qbar.val ((mem_GK _).mp M.fixed (f.wireTap r t) (h t))
lemma rep_link (t : P.T) :
    P.α.Rep (fun r => P.link (f.E r) t) (P.link P.s.ev t) := by
  obtain ⟨⟨i,k,j⟩,v⟩ := t
  simp only [link, vecMul, dotProduct]
  apply Scale.rep_sum
  intro a _
  apply Scale.Rep.mul _ (P.α.rep_qbar (P.s.M i j a v))
  apply Scale.rep_sum
  intro w _
  exact (f.repE w).mul (P.α.rep_qbar (P.B.T i k w a))
lemma rep_exact (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r =>
      (P.L.sense (P.link (f.E r)) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val) i j)
      ((P.L.sense (P.link P.s.ev) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val.map P.α.ι) i j) := by
  apply Scale.rep_sum
  intro k _
  exact (P.rep_sense f.rep_link x i k).mul (P.α.rep_const _)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
def heard (r : ℕ) := P.readX (P.taps (f.wireTap r)) d a b
lemma rep_heard (i j) :
    P.α.Rep (fun r => f.heard d a b r i j) (P.readX P.seedTap d a b i j) :=
  P.rep_sense f.repU _ _ _
end Feed
lemma rep_xBlock (p : P.L.PadRule ℂ) (z)
    {x : ℕ → P.L.Shear ℂ} {x₀ : P.L.Shear ℂ}
    (hx : ∀ i j, P.α.Rep (fun r => x r i j) (x₀ i j)) (i j) :
    P.α.Rep (fun r => P.L.xBlock p z (x r) i j)
      (P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ i j) := by
  let x' : P.L.Shear P.α.s.mildRing := of fun i j => ⟨_, (hx i j).mild⟩
  let p' := fun t => (p t).map P.α.s.mildConst
  have hres :
      (P.L.xBlock p' z x').map P.α.residue.toRingHom =
        P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ := by
    rw [map_xBlock]
    refine congrArg₂ (fun q y => P.L.xBlock q z y) ?_ ?_
    · exact funext fun t => Matrix.ext fun _ _ => P.α.valSeq_const _
    · exact Matrix.ext fun i j => (hx i j).2
  rw [← hres, map_apply]
  apply (P.α.rep_residue _).congr
  intro r
  exact congrFun (congrFun (P.L.map_xBlock p' z x' (P.α.s.mildSpec r).toRingHom) i) j
namespace Feed
variable {P} (f : P.Feed) (d : P.Addr) (a : d.Arg) (b : Bool)
lemma mild_heard (p z i j) :
    P.α.s.Mild (fun r => P.L.xBlock p z (f.heard d a b r) i j) :=
  (P.rep_xBlock p z (f.rep_heard d a b) i j).mild
lemma residual (p z i j) :
    P.α.s.Tiny (fun r =>
      P.L.xBlock p z (P.signal d • f.heard d a b r) i j -
      P.L.xBlock p z (P.target (f.E r) d a b) i j) := by
  have hs (i j) :
      P.α.Rep (fun r => (P.signal d • f.heard d a b r) i j)
        ((P.α.ι (P.signal d) • P.readX P.seedTap d a b) i j) :=
    (P.α.rep_const (P.signal d)).mul (f.rep_heard d a b i j)
  rw [P.solder d a b] at hs
  exact ((P.rep_xBlock p z hs i j).eq_iff_tiny
    (P.rep_xBlock p z (f.rep_exact (P.dirX d a b)) i j)).mp rfl
lemma height_xBlock (p z i j) :
    P.α.s.HeightO (fun r =>
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) i j) := by
  let p' := fun t => (p t).map (algebraMap qbar P.α.s.portableAlg)
  let N := P.L.xBlock p' z (P.readX f.u d a b)
  have he (r) :
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) =
      N.map (P.α.s.portableSpec r).toRingHom := by
    rw [map_xBlock, map_readX]
    rfl
  simp_rw [he]
  exact (P.α.s.portableSpec_portable (N i j)).height
end Feed
end
section
open Fintype Real
def length (n : ℕ × ℕ) := n.1 * P.α.h n.2
abbrev tick (n : ℕ × ℕ) := token (P.length n)
abbrev along : Filter (ℕ × ℕ) := atTop.curry P.α.ultra
lemma length_top : Tendsto P.length P.along atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (P.α.pos n.2))
    (tendsto_fst.mono_left curry_le_prod)
lemma tick_top : Tendsto P.tick P.along atTop :=
  (tendsto_natCast_atTop_atTop.comp P.length_top).atTop_div_const (by norm_num)
lemma along_ultra : Tendsto Prod.snd P.along P.α.s.U :=
  tendsto_snd.mono_left curry_le_prod
lemma tick_nonneg (n) : 0 ≤ P.tick n := by unfold tick token; positivity
lemma tick_gain (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, c * P.α.s.B n.2 ≤ P.tick n / d := by
  rw [along, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*d*c))]
    with k hk
  exact Eventually.of_forall fun r => by
    rw [le_div_iff₀ hd, tick, token, le_div_iff₀ (by norm_num)]
    simp only [Scale.s_B, length, Nat.cast_mul]
    calc
      _ = 1000*d*c * (P.α.h r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
lemma tick_for_mild {x : ℕ → ℂ} (hx : P.α.s.Mild x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (P.tick n / d) := by
  obtain ⟨c, _, h⟩ := P.α.s.mild_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact hn.trans (exp_le_exp.mpr hle)
lemma tick_for_sep {x : ℕ → ℂ} (hx : ¬ P.α.s.Tiny x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, exp (-(P.tick n / d)) ≤ ‖x n.2‖ := by
  obtain ⟨c, _, h⟩ := P.α.s.not_tiny_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact le_trans (exp_le_exp.mpr (by rwa [neg_mul, neg_le_neg_iff])) hn
lemma tiny_along {x : ℕ → ℂ} (hx : P.α.s.Tiny x) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (-(P.A * (P.length n : ℝ))) := by
  rw [along, eventually_curry_iff]
  exact Eventually.of_forall fun k => by
    simpa only [Scale.s_U, Scale.s_B, neg_mul, mul_assoc, length, Nat.cast_mul]
      using P.α.s.tiny_iff.mp hx (P.A * (k : ℝ))
lemma ev_sep : P.Sep P.s.ev := by
  intro x y h
  have he := linearIndependent_iffₛ.mp P.s.ev_indep
    (fun i => ((x i).val : ℚ)) (fun i => ((y i).val : ℚ)) (by
      simpa only [Rat.cast_natCast, Rat.smul_def, node, dotProduct, mul_comm] using h)
  funext i
  exact ZMod.val_injective _ (by exact_mod_cast he i)
namespace Feed
variable {P} (f : P.Feed)
lemma rep_node (x : P.Nodes) :
    P.α.Rep (fun r => P.node (f.E r) x) (P.node P.s.ev x) := by
  apply Scale.rep_sum
  intro i _
  exact (f.repE i).mul (P.α.rep_qbar (x i).val)
lemma tame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, Grid.Tame (P.tick n / d) (P.node (f.E n.2)) := by
  have hu := eventually_all.mpr fun x => P.tick_for_mild (f.rep_node x).mild hd
  have hl :
      ∀ᶠ n in P.along, ∀ x y : P.Nodes, x ≠ y →
        exp (-(P.tick n / d)) ≤ ‖P.node (f.E n.2) x - P.node (f.E n.2) y‖ := by
    simp only [eventually_all]
    exact fun x y h => P.tick_for_sep
      (mt ((f.rep_node x).eq_iff_tiny (f.rep_node y)).mpr (P.ev_sep.ne h)) hd
  exact (hu.and hl).mono fun n h => ⟨div_nonneg (P.tick_nonneg _) hd.le, h.1, h.2⟩
private lemma soaks (P : Config) (c d : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in P.along, c * (P.tick n / e) + d ≤ P.tick n / 3 := by
  obtain ⟨e, he⟩ := exists_gt (max (6*c) 0)
  obtain ⟨he, ep⟩ := max_lt_iff.mp he
  refine ⟨e, ep, ?_⟩
  filter_upwards [P.tick_top.eventually (eventually_ge_atTop (6*d))] with n hn
  have h : 6*c * (P.tick n / e) ≤ P.tick n := by
    rw [← mul_div_assoc, div_le_iff₀ ep, mul_comm _ e]
    exact mul_le_mul_of_nonneg_right he.le (P.tick_nonneg _)
  linarith
lemma sonde_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2), ∀ M, (P.sonde he M).Small (P.tick n / 3) := by
  obtain ⟨e, ep, h⟩ := soaks P (card P.L.Cell * (P.pages * 2))
    (card P.L.Cell * (P.pages + log (card P.B.Label)))
  filter_upwards [h, f.tame ep] with n hn ht
  refine ⟨ht.injective, fun M =>
    (P.L.grid_small _ (P.wave_small ht.injective ht (P.freq M))).mono ?_⟩
  exact le_trans (le_of_eq (by ring)) hn
section Gauge
variable (a : GL P.T P.Zn) (c : P.Znˣ)
private def exactSys (r : ℕ) : P.L.System where
  C := P.C
  ℓ := P.link (f.E r)
  twist := a
  p := P.padC c
  padRep := P.padC_rep c
private abbrev MildMat (P : Config) (g : ℕ → Matrix P.L.Reg P.L.Reg ℂ) :=
  ∀ i j, P.α.s.Mild (fun r => g r i j)
private lemma mild_mat_mul {g h} (hg : MildMat P g) (hh : MildMat P h) :
    MildMat P (fun r => g r * h r) := by
  intro i j
  apply ExpScale.mild_sum
  exact fun k _ => (hg i k).mul (hh k j)
private lemma mild_XB (x y) :
    MildMat P (fun r => (f.exactSys a c r).XB x y) :=
  fun i j => (P.rep_xBlock (P.padC c)
    ((P.L.repeatRows a).val * (Matrix.map x (Int.castRingHom P.Zn)) * y) (f.rep_exact x) i j).mild
private lemma mild_HB (g) :
    MildMat P (fun r => (f.exactSys a c r).HB g) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).HB g i j)
private lemma mild_YB (y) :
    MildMat P (fun r => (f.exactSys a c r).YB y) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).YB y i j)
private lemma here_eventually (s : P.L.Shell P.H) :
    ∀ᶠ n in P.along, (P.baseChart.here (f.exactSys a c n.2) s).Small (P.tick n / 3) := by
  let g r := P.baseChart.here (f.exactSys a c r) s
  let x := P.baseChart.repX (f.exactSys a c 0) s
  have h : MildMat P (fun r => (g r).mat) := mild_mat_mul (f.mild_HB a c (P.tile s.2))
    (mild_mat_mul (f.mild_YB a c (P.baseChart.lo s)) (f.mild_XB a c x (P.baseChart.hi s)))
  have h' : MildMat P (fun r => (g r).inv) := mild_mat_mul (f.mild_XB a c (-x) (P.baseChart.hi s))
    (mild_mat_mul (f.mild_YB a c (-P.baseChart.lo s)) (f.mild_HB a c (P.tile s.2)⁻¹))
  have low (m) (hm : MildMat P m) :
      ∀ᶠ n in P.along, MatSmall (P.tick n / 3) (m n.2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => P.tick_for_mild (hm i j) (by norm_num)
  exact ((low _ h).and (low _ h')).mono fun _ h => ⟨h.1,h.2⟩
end Gauge
lemma gauges_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2),
      (P.refDecoder (P.length n) he).Small (P.tick n) ∧
      ∀ M, (P.saveDecoder (P.length n) M he).Small (P.tick n) := by
  have hr := eventually_all.mpr fun a => eventually_all.mpr fun c =>
    eventually_all.mpr (f.here_eventually a c)
  filter_upwards [f.sonde_ok, hr,
    P.tick_top.eventually (eventually_ge_atTop (3 * log (card P.L.Reg)))] with n hg hn hd
  obtain ⟨he, hs⟩ := hg
  refine ⟨he, ?_, fun M => ?_⟩
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small fun _ => (hs P.home).mono (by linarith [P.tick_nonneg n])
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    have hl :
        ((P.chart _ M.σ).here (P.sys (f.E n.2) M.σ) s).Small (P.tick n / 3) :=
      hn (P.twist M.σ) (P.cyc M.σ) (s.1, P.head _ M s.2)
    exact (hl.comp (hs M)).mono (by linarith)
lemma tune :
    ∀ᶠ n in P.along, P.Tuned (P.length n) (f.wireTap n.2) (f.E n.2) := by
  have low :
      ∀ᶠ n in P.along, ∀ c z d a b, MatSmall (P.tick n)
        (P.L.xBlock (P.padC c) z (f.heard d a b n.2)) := by
    simp only [MatSmall, eventually_all]
    intro c z d a b i j
    simpa using P.tick_for_mild (f.mild_heard d a b (P.padC c) z i j) one_pos
  have err :=
    eventually_all.mpr fun c => eventually_all.mpr fun z => eventually_all.mpr fun d =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    P.tiny_along (f.residual d a b (P.padC c) z i j)
  filter_upwards [P.along_ultra.eventually f.stable, f.gauges_ok, low, err]
    with n h hg hl he
  obtain ⟨sep, h₁, h₂⟩ := hg
  refine ⟨sep, h₁, h₂, fun M d a b => ?_, fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (h M)]
    apply MatSmall.route
    exact fun _ => hl _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (h M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact he _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _
end Feed
end
section
open Instructions Real
private lemma tick_matHeight {X m n : Type} [Fintype X] [Fintype m] [Fintype n]
    (g : ℕ → X → Matrix m n qbar)
    (h : ∀ x i j, P.α.s.HeightO (fun r => g r x i j)) :
    ∀ᶠ n in P.along, MatHeight (P.tick n) (g n.2) := by
  obtain ⟨c, _, hc⟩ := P.α.s.isBigO_B_iff.mp
    (ExpScale.affineHeightO (fun z : X × m × n => h z.1 z.2.1 z.2.2))
  filter_upwards [P.along_ultra.eventually hc, P.tick_gain c one_pos] with k hk he
  exact matHeight_iff.mpr ((le_abs_self _).trans (hk.trans (by simpa using he)))
private lemma height_magnetX (f : P.Feed) :
    ∀ᶠ n in P.along, ∀ d b,
      MatHeight (P.tick n) (fun a => P.mechX (P.length n) (f.wireTap n.2) d a b) := by
  simp only [eventually_all]
  intro d b
  let g r (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (f.wireTap r) d x.1 b)
  filter_upwards [P.tick_matHeight g (fun _ => f.height_xBlock _ _ _ _ _)] with n hn
  refine hn.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp
private lemma height_magnetY :
    ∀ᶠ n in P.along, ∀ d b, SmallHeight (P.tick n) (P.mechY (P.length n) d b) := by
  simp only [eventually_all]
  intro d b
  filter_upwards [P.tick_matHeight
    (fun _ (_ : Unit) => P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))))
    (fun _ _ _ => P.α.s.heightO_const _)] with n hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp
structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep
variable {P} (W : P.CanIssue)
include W
set_option synthInstance.maxSize 1024 in
private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _
private lemma issue (f : P.Feed) :
    ∀ᶠ n in P.along, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price (P.length n)) := by
  have instr : ∀ᶠ m in atTop, Nonempty (P.Instrument m) :=
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono
      fun _ h => P.works.gate W.cost h.1 h.2 W.rep
  filter_upwards [P.height_magnetX f, P.height_magnetY, f.tune,
    P.length_top.eventually (eventually_gt_atTop 0), P.length_top.eventually W.timed,
    P.length_top.eventually instr] with n hX hY U hz T hg
  have : NeZero (P.length n) := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : P.tick n ≤ P.allowance (P.length n) / 16 := by
    unfold tick token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance (P.length n) / 16)
      (fun a => P.letter (f.wireTap n.2) g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]
lemma CanIssue.frequent :
    ∃ᶠ D in atTop, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax D := by
  obtain ⟨f⟩ := P.exists_feed
  have hp : Tendsto (P.price ∘ P.length) P.along atTop :=
    (tendsto_natCast_atTop_atTop.comp P.length_top).const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  intro h
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp ((issue W f).and (hp.eventually h))).exists
  obtain ⟨r,h₁,h₂⟩ := hk.exists
  exact h₂ h₁
end
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end

-- Exponential.Lift.Close
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker
variable (P : Config)
private lemma self_le_exp_real (x : ℝ) : x ≤ exp x := by
  linarith [add_one_le_exp x]
private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  linarith [add_one_le_exp (1 : ℝ)]
private lemma log_two_le_one : log (2 : ℝ) ≤ 1 :=
  (log_le_iff_le_exp (by norm_num)).mpr two_le_exp_one
private lemma b_ge_100000 : 100000 ≤ P.B.b := by
  have h1 : (100000 : ℝ) ≤ (2 : ℝ) ^ 17 := by norm_num
  have h2 : (2 : ℝ) ^ 17 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ 1000 ≤ exp 1000 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one 1000
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  exact_mod_cast (h1.trans (h2.trans (h3.trans P.large)))
private lemma b_real_ge_100000 : (100000 : ℝ) ≤ (P.B.b : ℝ) := by
  exact_mod_cast P.b_ge_100000
private lemma b_real_ge_one : (1 : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_pos_real : (0 : ℝ) < (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_nat_pow_mono {m n : ℕ} (h : m ≤ n) : P.B.b ^ m ≤ P.B.b ^ n :=
  Nat.pow_le_pow_right (by have := P.b_ge_100000; omega) h
private lemma b_pow_mono {m n : ℕ} (h : m ≤ n) :
    (P.B.b : ℝ) ^ m ≤ (P.B.b : ℝ) ^ n :=
  pow_le_pow_right₀ P.b_real_ge_one h
private lemma b_pow_le_exp (k : ℕ) :
    (P.B.b : ℝ) ^ k ≤ exp ((k : ℝ) * (P.B.b : ℝ)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (self_le_exp_real _) k
private lemma log_b_le : log (P.B.b : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [log_le_sub_one_of_pos P.b_pos_real]
lemma pop : 0 < P.B.n := NeZero.pos _
lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W
lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i
lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon
lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι
lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq
lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  calc
    card P.B.Col * card P.V ≤ P.B.b ^ 500 * P.B.b := by
      rw [P.cardCol]; exact Nat.mul_le_mul_left _ P.cardV
    _ = P.B.b ^ 501 := by ring
    _ ≤ P.B.b ^ 502 := P.b_nat_pow_mono (by omega)
lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * P.B.r ≤ _
  rw [P.cardCol, P.valid.r_eq]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.b ^ 500 * (2 * P.B.b ^ 10000) = 2 * P.B.b ^ 10500 := by ring
    _ ≤ P.B.b * P.B.b ^ 10500 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10501 := by ring
    _ ≤ P.B.b ^ 10502 := P.b_nat_pow_mono (by omega)
lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by omega) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ = (P.B.ib + 1) * (P.B.b * P.B.b) := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
    _ ≤ (2 * P.B.b) * (P.B.b * P.B.b) := by
      have : P.B.ib + 1 ≤ 2 * P.B.b := by omega
      exact Nat.mul_le_mul_right _ this
    _ ≤ (P.B.b * P.B.b) * (P.B.b * P.B.b) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb2)
    _ = P.B.b ^ 4 := by ring
    _ ≤ P.B.b ^ 5 := P.b_nat_pow_mono (by omega)
lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.r * (card P.Key * card P.V) ≤ (2 * P.B.b ^ 10000) * (P.B.b ^ 5 * P.B.b) := by
      rw [P.valid.r_eq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul P.cardKey P.cardV)
    _ = 2 * P.B.b ^ 10006 := by ring
    _ ≤ P.B.b * P.B.b ^ 10006 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10007 := by ring
    _ ≤ P.B.b ^ 10010 := P.b_nat_pow_mono (by omega)
lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq
lemma pages_pos : 0 < P.pages := NeZero.pos _
lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)
lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  unfold pages
  rw [Nat.cast_pow, log_pow]
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have hn : 0 ≤ log (P.B.n : ℝ) := log_natCast_nonneg _
  calc
    (card P.B.W : ℝ) * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul hW P.valid.n_high hn (by positivity)
    _ = (P.B.b : ℝ) ^ 102 := by ring
    _ ≤ (P.B.b : ℝ) ^ 103 := P.b_pow_mono (by omega)
lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  have hd_pos : (0 : ℝ) < (P.degree : ℝ) := by exact_mod_cast P.degree_pos
  have hdeg1 : (P.degree : ℝ) + 1 ≤ 2 * (P.degree : ℝ) := by
    have : (1 : ℝ) ≤ (P.degree : ℝ) := by exact_mod_cast P.degree_pos
    linarith
  have hlog : log ((P.degree : ℝ) + 1) ≤ log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by
    calc
      log ((P.degree : ℝ) + 1) ≤ log (2 * (P.degree : ℝ)) :=
        log_le_log (by positivity) hdeg1
      _ = log 2 + log (P.degree : ℝ) := log_mul (by norm_num) hd_pos.ne'
      _ = log 2 + (log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ)) := by
        rw [P.powerPage, Nat.cast_mul, Nat.cast_pow,
          log_mul (by exact_mod_cast P.pages_pos.ne') (pow_pos P.b_pos_real _).ne', log_pow]
        norm_num
      _ = log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by ring
  have hb := P.b_real_ge_100000
  have hb2 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 103 := by
    have h1 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith
    exact h1.trans (P.b_pow_mono (by omega))
  have hb104 : 2 * (P.B.b : ℝ) ^ 103 ≤ (P.B.b : ℝ) ^ 104 := by
    have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 103)
    have h2 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 103 = (P.B.b : ℝ) ^ 104 := by ring
    linarith
  linarith [hlog, log_two_le_one, P.pages_log, P.log_b_le]
lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  have hcard : (card (Mon P.L.Axis P.degree) : ℝ) ≤ ((P.degree : ℝ) + 1) ^ card P.L.Axis := by
    exact_mod_cast Mon.card_le P.L.Axis P.degree
  have hpos : (0 : ℝ) < (card (Mon P.L.Axis P.degree) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Mon P.L.Axis P.degree)
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have hlog0 : 0 ≤ log ((P.degree : ℝ) + 1) := log_nonneg (by linarith [show (0 : ℝ) ≤ P.degree by positivity])
  calc
    log (card (Mon P.L.Axis P.degree)) ≤ log (((P.degree : ℝ) + 1) ^ card P.L.Axis) :=
      log_le_log hpos hcard
    _ = (card P.L.Axis : ℝ) * log ((P.degree : ℝ) + 1) := log_pow ..
    _ ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 104 := mul_le_mul hAx P.degree_log hlog0 (by positivity)
    _ = (P.B.b : ℝ) ^ 606 := by ring
    _ ≤ (P.B.b : ℝ) ^ 610 := P.b_pow_mono (by omega)
lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hCol : (card P.B.Col : ℝ) = (P.B.b : ℝ) ^ 500 := by exact_mod_cast P.cardCol
  have h1 : (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    calc
      (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10010 * (P.B.b : ℝ) :=
        mul_le_mul hLens hV (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 10011 := by ring
  have h2 : (card P.V : ℝ) * (card P.B.Col : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    rw [hCol]
    calc
      (card P.V : ℝ) * (P.B.b : ℝ) ^ 500 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 500 :=
        mul_le_mul_of_nonneg_right hV (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 501 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10011 := P.b_pow_mono (by omega)
  have hsum : ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) ≤
      2 * (P.B.b : ℝ) ^ 10011 := by
    push_cast; linarith
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log (P.B.n : ℝ)
        ≤ (2 * (P.B.b : ℝ) ^ 10011) * (P.B.b : ℝ) ^ 101 :=
          mul_le_mul hsum P.valid.n_high (log_natCast_nonneg _) (by positivity)
    _ = 2 * (P.B.b : ℝ) ^ 10112 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10112 := mul_le_mul_of_nonneg_right hb2 (by positivity)
    _ = (P.B.b : ℝ) ^ 10113 := by ring
    _ ≤ (P.B.b : ℝ) ^ 10120 := P.b_pow_mono (by omega)
lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ) ^ 200 := by
  rw [logCard_prod, P.valid.r_eq]
  push_cast
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h2 : (P.B.b : ℝ) ^ 10120 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h3 : (2 : ℝ) * (P.B.b : ℝ) ^ 10000 * (P.B.b : ℝ) ^ 200 = 2 * (P.B.b : ℝ) ^ 10200 := by ring
  linarith [P.lower_log, P.xy_log]
lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change logCard P.L.book.Lower + (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ _
  have hCell : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hprod : (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10605 := by
    calc
      (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 103 :=
        mul_le_mul hCell P.pages_log (log_natCast_nonneg _) (by positivity)
      _ = (P.B.b : ℝ) ^ 10605 := by ring
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10605 := P.b_pow_mono (by omega)
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  have h2 : 2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) ^ 10610 := by
    calc
      2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10605 :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = (P.B.b : ℝ) ^ 10606 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10610 := P.b_pow_mono (by omega)
  linarith [P.lower_log]
lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ) ^ 2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  have hpos : (0 : ℝ) < (card P.deck.H : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P.deck.H)
  have hcard : (card P.deck.H : ℝ) ≤ ((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost := by
    exact_mod_cast P.works.card
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]
    push_cast
    linarith [P.log_b_le]
  have h5000 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 101 := by
    have h1 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
    exact h1.trans (P.b_pow_mono (by omega))
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have hlogH : log (card P.deck.H : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 102 := by
    calc
      log (card P.deck.H : ℝ) ≤ log (((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost) :=
        log_le_log hpos hcard
      _ = (P.cost : ℝ) * (log (P.B.n : ℝ) + log (P.A : ℝ)) := by
        rw [log_pow, log_mul (by exact_mod_cast P.pop.ne') (by exact_mod_cast P.Apos.ne')]
      _ ≤ (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 101) := by
        apply mul_le_mul hcost _ (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (by positivity)
        linarith [P.valid.n_high]
      _ = 2 * (P.B.b : ℝ) ^ 102 := by ring
  have hb16 : (16 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    8 * log (card P.deck.H : ℝ) ≤ 16 * (P.B.b : ℝ) ^ 102 := by linarith
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 102 := mul_le_mul_of_nonneg_right hb16 (by positivity)
    _ = (P.B.b : ℝ) ^ 103 := by ring
    _ ≤ (P.B.b : ℝ) ^ 2000 := P.b_pow_mono (by omega)
lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 105 = (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 100 := by ring
    _ ≤ (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) :=
      mul_le_mul_of_nonneg_left P.valid.n_low (by positivity)
lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul_of_nonneg_left P.valid.n_high (by positivity)
    _ = (P.B.b : ℝ) ^ 106 := by ring
    _ ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
lemma rep_nat : 2 ≤ P.repCost := by
  unfold repCost
  have hn2 : 2 ≤ P.B.n := P.valid.m_low.trans (P.valid.m_lt_U.trans P.valid.U_lt_n).le
  have hb5 : 1 ≤ P.B.b ^ 5 := Nat.one_le_pow 5 P.B.b (NeZero.pos _)
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (P.B.b ^ 5) := Nat.pow_le_pow_right (by omega) hb5
    _ ≤ P.B.n ^ (P.B.b ^ 5) := Nat.pow_le_pow_left hn2 _
private lemma exp_b105_le_repCost : exp ((P.B.b : ℝ) ^ 105) ≤ (P.repCost : ℝ) := by
  have hpos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  exact (le_log_iff_exp_le hpos).mp P.rep_lower
lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  have hall : P.allowance m = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
    unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    field_simp
  rw [hall]
  have hrep_pos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]; push_cast; linarith [P.log_b_le]
  have hlog : log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤ 3 * (P.B.b : ℝ) ^ 107 := by
    rw [log_mul (mul_ne_zero (by exact_mod_cast P.pop.ne') hrep_pos.ne') (by exact_mod_cast P.Apos.ne'),
      log_mul (by exact_mod_cast P.pop.ne') hrep_pos.ne']
    have h1 : (P.B.b : ℝ) ^ 101 ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
    have h2 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 107 := by
      have : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
      exact this.trans (P.b_pow_mono (by omega))
    linarith [P.valid.n_high, P.rep_upper]
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have h48 : 48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) ^ 600 := by
    calc
      48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 108 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 109 := by ring
      _ ≤ (P.B.b : ℝ) ^ 600 := P.b_pow_mono (by omega)
  have hlog_nn : 0 ≤ log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) := by
    apply log_nonneg
    have h1 : (1 : ℝ) ≤ (P.B.n : ℝ) := by exact_mod_cast P.pop
    have h2 : (1 : ℝ) ≤ (P.repCost : ℝ) := by
      exact_mod_cast Nat.le_trans (by omega : 1 ≤ 2) P.rep_nat
    have h3 : (1 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast P.Apos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have h1 : (P.cost : ℝ) * (m : ℝ) * log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤
      (3 * (P.B.b : ℝ) ^ 108) * (m : ℝ) := by
    have hc := mul_le_mul hcost hlog hlog_nn (by positivity)
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) * (3 * (P.B.b : ℝ) ^ 107) * (m : ℝ) =
        3 * (P.B.b : ℝ) ^ 108 * (m : ℝ) by ring]
  have h2 := mul_le_mul_of_nonneg_right h48 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  linarith
def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d
open scoped MvPolynomialNorm
lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]
lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ) ^ 3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hd : P.s.d ≤ P.B.b := P.s.d_le
    calc
      ((card P.s.ι : ℝ) + 1) ^ P.s.d ≤ (2 * (P.B.b : ℝ)) ^ P.s.d :=
        pow_le_pow_left₀ (by positivity) hi _
      _ ≤ (2 * (P.B.b : ℝ)) ^ P.B.b := pow_le_pow_right₀ (by linarith [P.b_real_ge_one]) hd
      _ ≤ exp (2 * (P.B.b : ℝ)) ^ P.B.b :=
        pow_le_pow_left₀ (by positivity) (self_le_exp_real _) _
      _ = exp ((P.B.b : ℝ) * (2 * (P.B.b : ℝ))) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 3) := by
        apply exp_le_exp.mpr
        have h2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
        have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
        linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ)) = 2 * (P.B.b : ℝ) ^ 2 by ring]
  · rw [norm_zero]; exact exp_nonneg _
lemma complexity : SmallRep P.repCost P.rep := by
  have hdeg_exp : (P.degree : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) := by
    have h1 : (P.degree : ℝ) + 1 ≤ exp ((P.B.b : ℝ) ^ 104) :=
      (log_le_iff_le_exp (by positivity)).mp P.degree_log
    linarith
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    calc
      logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := P.leaf_log
      _ ≤ exp ((10610 : ℝ) * (P.B.b : ℝ)) := by simpa using P.b_pow_le_exp 10610
      _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
        apply exp_le_exp.mpr
        have h1 : 10610 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
        exact h1.trans (P.b_pow_mono (by omega))
      _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * P.s.d ≤ P.repCost
    have hreal : ((P.degree * P.s.d : ℕ) : ℝ) ≤ (P.repCost : ℝ) := by
      push_cast
      have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
      calc
        (P.degree : ℝ) * (P.s.d : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) * exp (P.B.b : ℝ) :=
          mul_le_mul hdeg_exp (hd.trans (self_le_exp_real _)) (by positivity) (by positivity)
        _ = exp ((P.B.b : ℝ) ^ 104 + (P.B.b : ℝ)) := (exp_add ..).symm
        _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by simpa using P.b_pow_mono (show 1 ≤ 104 by decide)
          have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
            linarith
          linarith
        _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
    exact_mod_cast hreal
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ) ^ 4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 10502 :=
          (Nat.cast_le.mpr P.cardAxis).trans (by exact_mod_cast P.b_nat_pow_mono (show 502 ≤ 10502 by decide))
        have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
        have h1 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := one_le_pow₀ P.b_real_ge_one
        have hsum : ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
          push_cast
          have h3 : 3 * (P.B.b : ℝ) ^ 10502 ≤ (P.B.b : ℝ) ^ 10503 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 10502)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10502 = (P.B.b : ℝ) ^ 10503 := by ring
            linarith
          linarith
        calc
          ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)
              ≤ (P.B.b : ℝ) ^ 10503 * exp ((P.B.b : ℝ) ^ 3) := by gcongr
          _ ≤ exp ((10503 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 3) := by
              gcongr; simpa using P.b_pow_le_exp 10503
          _ = exp (10503 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 3) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1' : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
                have : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2' : 2 * (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 4 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 3)
                have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 3 = (P.B.b : ℝ) ^ 4 := by ring
                linarith
              linarith
      _ = exp ((P.degree : ℝ) * (P.B.b : ℝ) ^ 4) := (exp_nat_mul ..).symm
      _ ≤ exp (P.repCost : ℝ) := by
        apply exp_le_exp.mpr
        calc
          (P.degree : ℝ) * (P.B.b : ℝ) ^ 4
              ≤ exp ((P.B.b : ℝ) ^ 104) * exp (4 * (P.B.b : ℝ)) :=
                mul_le_mul hdeg_exp (by simpa using P.b_pow_le_exp 4) (by positivity) (by positivity)
          _ = exp ((P.B.b : ℝ) ^ 104 + 4 * (P.B.b : ℝ)) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
            apply exp_le_exp.mpr
            have h4 : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by
              have : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
              linarith
            linarith
          _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]
lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ) ^ 4) := by
    rw [Int.norm_eq_abs]
    have hsm : |((P.deck.tile P.A h).coord k : ℝ)| ≤ (P.A : ℝ) ^ P.cost := by
      have h1 := P.works.small P.A2 le_rfl h k
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    calc
      |((P.deck.tile P.A h).coord k : ℝ)| ≤ ((P.B.b : ℝ) ^ 5000) ^ P.cost := by
        simpa [P.Aeq] using hsm
      _ = (P.B.b : ℝ) ^ (5000 * P.cost) := (pow_mul ..).symm
      _ ≤ (P.B.b : ℝ) ^ (5000 * P.B.b) := P.b_pow_mono (Nat.mul_le_mul_left 5000 P.cost_le)
      _ ≤ exp ((5000 * P.B.b : ℕ) * (P.B.b : ℝ)) := P.b_pow_le_exp (5000 * P.B.b)
      _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
        apply exp_le_exp.mpr
        push_cast
        have h1 : 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (5000 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
          have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
          linarith [show 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) = 5000 * (P.B.b : ℝ) ^ 2 by ring]
        exact h1.trans (P.b_pow_mono (by omega))
  have ho : 1 ≤ exp ((P.B.b : ℝ) ^ 4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hbase : ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4) ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
      calc
        ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4)
            ≤ exp (2 * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 4) := by
              gcongr; exact hi.trans (self_le_exp_real _)
        _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 4) := (exp_add ..).symm
        _ ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 4 := by
                have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              linarith
    calc
      ((card P.s.ι + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d
          ≤ exp (2 * (P.B.b : ℝ) ^ 4) ^ P.s.d := pow_le_pow_left₀ (by positivity) hbase _
      _ = exp ((P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4)) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 8) := by
          apply exp_le_exp.mpr
          have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
          have h1 : (P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4) ≤ 2 * (P.B.b : ℝ) ^ 5 := by
            have := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 4)
            linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 4) = 2 * (P.B.b : ℝ) ^ 5 by ring]
          have h2 : 2 * (P.B.b : ℝ) ^ 5 ≤ (P.B.b : ℝ) ^ 6 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 5)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 5 = (P.B.b : ℝ) ^ 6 := by ring
            linarith
          exact h1.trans (h2.trans (P.b_pow_mono (by omega)))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩
lemma window_bounds :
    exp ((P.B.b : ℝ) ^ 20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ) ^ 21) := by
  unfold window
  constructor
  · rw [Nat.cast_min]
    refine le_min ?_ (Nat.le_ceil _)
    have h1 : (P.B.b : ℝ) ^ 20 ≤ log (P.B.n : ℝ) :=
      (P.b_pow_mono (show 20 ≤ 100 by decide)).trans P.valid.n_low
    exact (le_log_iff_exp_le (by exact_mod_cast P.pop)).mp h1
  · rw [Nat.cast_min]
    refine (min_le_right ..).trans ?_
    have h1 : (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) + 1 :=
      (Nat.ceil_lt_add_one (exp_pos _).le).le
    have h2 : (1 : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) := one_le_exp (by positivity)
    calc
      (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ 2 * exp ((P.B.b : ℝ) ^ 20) := by linarith
      _ ≤ exp 1 * exp ((P.B.b : ℝ) ^ 20) := by gcongr; exact two_le_exp_one
      _ = exp (1 + (P.B.b : ℝ) ^ 20) := (exp_add ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 21) := by
        apply exp_le_exp.mpr
        have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 20 := one_le_pow₀ P.b_real_ge_one
        have h2' : 2 * (P.B.b : ℝ) ^ 20 ≤ (P.B.b : ℝ) ^ 21 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 20)
          have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 20 = (P.B.b : ℝ) ^ 21 := by ring
          linarith
        linarith
lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs, dust]
  have hUpos : (0 : ℝ) < (P.B.U : ℝ) := by exact_mod_cast NeZero.pos P.B.U
  have hUn : (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) ≤ (P.B.n : ℝ) := by
    have hlog : log ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50)) ≤ log (P.B.n : ℝ) := by
      rw [log_mul hUpos.ne' (exp_pos _).ne', log_exp]
      linarith [P.valid.U_gap]
    exact (log_le_log_iff (by positivity) (by exact_mod_cast P.pop)).mp hlog
  have hfac : 3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40) ≤ exp ((P.B.b : ℝ) ^ 50) := by
    calc
      3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)
          ≤ exp 3 * exp ((30000 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 40) := by
            gcongr
            · exact self_le_exp_real 3
            · simpa using P.b_pow_le_exp 30000
      _ = exp (3 + 30000 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 40) := by
            simp only [← exp_add]
      _ ≤ exp ((P.B.b : ℝ) ^ 50) := by
            apply exp_le_exp.mpr
            have h1 : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 40 := by
              have : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 40 ≤ (P.B.b : ℝ) ^ 50 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 40)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 40 = (P.B.b : ℝ) ^ 41 := by ring
              have h41 : (P.B.b : ℝ) ^ 41 ≤ (P.B.b : ℝ) ^ 50 := P.b_pow_mono (by omega)
              linarith
            linarith
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  calc
    3 * ‖z‖ * (P.B.b : ℝ) ^ 30000
        ≤ 3 * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40)) * (P.B.b : ℝ) ^ 30000 := by gcongr
    _ = (P.B.U : ℝ) * (3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) := by gcongr
    _ ≤ (P.B.n : ℝ) := hUn
lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))
section
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le
lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp
lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hfac : (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)
          ≤ (P.B.b : ℝ) * (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by gcongr
      _ ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr <;> exact self_le_exp_real _
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
          apply exp_le_exp.mpr
          have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 40 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h40 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
            linarith
          linarith
  calc
    (card P.V : ℝ) * ((card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * 1) * exp ((P.B.b : ℝ) ^ 8))
        = (P.B.U : ℝ) * ((card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]
lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [dust, inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000
        ≤ 3 * (P.B.b : ℝ) ^ 30001 * exp ((P.B.b : ℝ) ^ 8) := by
          have h1 : 3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000 =
              3 * (card P.V : ℝ) * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 8) := by ring
          rw [h1]
          have h2 : 3 * (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30000 = 3 * (P.B.b : ℝ) ^ 30001 := by ring
          rw [← h2]
          gcongr
    _ ≤ exp 3 * exp ((30001 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr
          · exact self_le_exp_real 3
          · simpa using P.b_pow_le_exp 30001
    _ = exp (3 + 30001 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]
    _ ≤ exp ((P.B.b : ℝ) ^ 20) := by
          apply exp_le_exp.mpr
          have h1 : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 20 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h20 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 20 := P.b_pow_mono (by omega)
            linarith
          linarith
    _ ≤ (P.window : ℝ) := P.window_bounds.1
lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hl (k) : ‖P.baseChart.lo (xy, h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy, h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    (card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * (P.window : ℝ))
        ≤ exp (P.B.b : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 21)) := by
          gcongr
          · exact hV.trans (self_le_exp_real _)
          · exact P.window_bounds.2
    _ = exp ((P.B.b : ℝ) + (P.B.b : ℝ) ^ 8 + (P.B.b : ℝ) ^ 21) := by
          simp only [← exp_add]; ring_nf
    _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 21 := by simpa using P.b_pow_mono (show 1 ≤ 21 by decide)
          have h8 : (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 21 := P.b_pow_mono (by omega)
          have h3 : 3 * (P.B.b : ℝ) ^ 21 ≤ (P.B.b : ℝ) ^ 25 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 21)
            have h22 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 21 = (P.B.b : ℝ) ^ 22 := by ring
            have h25 : (P.B.b : ℝ) ^ 22 ≤ (P.B.b : ℝ) ^ 25 := P.b_pow_mono (by omega)
            linarith
          linarith
lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    calc
      (P.B.b : ℝ) ^ P.s.d ≤ (P.B.b : ℝ) ^ P.B.b := P.b_pow_mono P.s.d_le
      _ ≤ exp ((P.B.b : ℝ) * (P.B.b : ℝ)) := P.b_pow_le_exp P.B.b
      _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
        apply exp_le_exp.mpr
        rw [← sq]
        exact P.b_pow_mono (by omega)
  · rw [norm_zero]; exact exp_nonneg _
lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ) ^ 25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    have hfac : (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
        (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) ≤ exp ((P.B.b : ℝ) ^ 30) := by
      calc
        (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))
            ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) := by
              gcongr
              · exact hI.trans (self_le_exp_real _)
              · exact hV.trans (self_le_exp_real _)
        _ = exp (3 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 25) := by
              simp only [← exp_add]; ring_nf
        _ ≤ exp ((P.B.b : ℝ) ^ 30) := by
              apply exp_le_exp.mpr
              have h1 : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 25 := by
                have : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2 : 2 * (P.B.b : ℝ) ^ 25 ≤ (P.B.b : ℝ) ^ 30 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 25)
                have h26 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 25 = (P.B.b : ℝ) ^ 26 := by ring
                have h30 : (P.B.b : ℝ) ^ 26 ≤ (P.B.b : ℝ) ^ 30 := P.b_pow_mono (by omega)
                linarith
              linarith
    calc
      (card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * ((card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))))
          = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
              (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))) := by ring
      _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30) := by gcongr
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  have hfac : (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))
          ≤ exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) := by
            gcongr; exact hI.trans (self_le_exp_real _)
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 30) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
            apply exp_le_exp.mpr
            have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 30 := by
              have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 30 ≤ (P.B.b : ℝ) ^ 40 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 30)
              have h31 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30 = (P.B.b : ℝ) ^ 31 := by ring
              have h40 : (P.B.b : ℝ) ^ 31 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
              linarith
            linarith
  calc
    (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30)))
        = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
end
lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    rw [P.powerPage, mul_comm P.pages]
    exact Nat.mul_le_mul_right _ (P.cardCell.trans (P.b_nat_pow_mono (by omega)))
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  rw [P.powerPage, dust, Nat.cast_mul, Nat.cast_pow]
  have hp_pos : (0 : ℝ) < (P.pages : ℝ) := by exact_mod_cast P.pages_pos
  have hb0 := P.b_pos_real
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have h1 : (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 ≤ (P.B.b : ℝ) ^ 50000 := by
    calc
      (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000
          ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 30000 := by gcongr
      _ = (P.B.b : ℝ) ^ 41004 := by ring
      _ ≤ (P.B.b : ℝ) ^ 50000 := P.b_pow_mono (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
  linarith [show (card P.L.Cell : ℝ) * (P.pages : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 =
      (P.pages : ℝ) * ((card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000) by ring]
lemma fee_small : P.fee ≤ P.rate / 2 := by
  unfold fee
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have h1 : P.L.book.waste + (card P.L.Cell : ℝ) * ((card P.B.W : ℝ) * P.dust) ≤
      (1 + (P.B.b : ℝ) ^ 10503) * P.dust := by
    have hprod : (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
      calc
        (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) :=
          mul_le_mul hCe hW (by positivity) (by positivity)
        _ = (P.B.b : ℝ) ^ 10503 := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod P.dust_pos.le
    linarith [P.waste_small]
  refine h1.trans ?_
  have hb0 := P.b_pos_real
  rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := one_le_pow₀ P.b_real_ge_one
  calc
    (1 + (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2)
        ≤ (2 * (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr; linarith
    _ = 4 * (P.B.b : ℝ) ^ 15503 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15503 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
    _ = (P.B.b : ℝ) ^ 15504 := by ring
    _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    have h1 : (card P.V : ℝ) * (card P.L.Lens : ℝ) * P.dust ≤ P.rate / 2 := by
      have hb0 := P.b_pos_real
      rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
      have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
      calc
        (card P.V : ℝ) * (card P.L.Lens : ℝ) * ((P.B.b : ℝ) ^ 5000 * 2)
            ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10010 * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr
        _ = 2 * (P.B.b : ℝ) ^ 15011 := by ring
        _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15011 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 15012 := by ring
        _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
    push_cast
    linarith [P.fee_small]
  yFee := by
    have hb0 := P.b_pos_real
    rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
    calc
      (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 5000 ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 5000 := by gcongr
      _ = (P.B.b : ℝ) ^ 5502 := by ring
      _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)
lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)
set_option synthInstance.maxSize 1024 in
lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩
set_option synthInstance.maxSize 1024 in
lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) (Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) i j)] with m h
  exact MatSmall.route (fun _ => h) _
lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _
def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H
lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring
lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  let Kdim : ℝ := 2000 * (P.staticCost + log 2000)
  let Ksize : ℝ := max 1 (|P.staticCost| + 200000)
  let Kref : ℝ := (2 * (P.B.b : ℝ) ^ 1200) ^ 100
  let M0 : ℝ := max 1000 (max Kdim (max (Ksize ^ 200000) Kref))
  filter_upwards [P.grad_small, P.std_small, P.y_small,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M0)] with m hg hs hy hm
  have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left ..) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat : 0 < m := by exact_mod_cast hm_pos
  have : NeZero m := ⟨hm_nat.ne'⟩
  refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
  · have hb0 := P.b_pos_real
    rw [rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      16 * (P.B.b : ℝ) ^ 600 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
      _ = (P.B.b : ℝ) ^ 601 := by ring
      _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
  · exact hm1000
  · rw [← logCard_eq_log_fintype_card, P.state_log, token]
    have hlogm : log (m : ℝ) ≤ log 2000 + (m : ℝ) / 2000 := by
      have heq : (m : ℝ) = 2000 * ((m : ℝ) / 2000) := by ring
      rw [heq, log_mul (by norm_num) (by positivity)]
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / 2000 by positivity)]
    have hKdim : Kdim ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_max_right ..)) hm
    dsimp only [Kdim] at hKdim
    linarith
  · rw [P.state_log]
    have hKsize1 : (1 : ℝ) ≤ Ksize := le_max_left ..
    have hKsize_pos : 0 < Ksize := by linarith
    have hm_size : Ksize ^ 200000 ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    let y : ℝ := (m : ℝ) ^ (0.000005 : ℝ)
    have hy_pos : 0 < y := rpow_pos_of_pos hm_pos _
    have hy_ge : Ksize ≤ y := by
      have h1 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) ≤ y :=
        rpow_le_rpow (by positivity) hm_size (by norm_num)
      have h2 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) = Ksize := by
        rw [← rpow_natCast, ← rpow_mul hKsize_pos.le]
        norm_num
      rwa [h2] at h1
    have hy1 : 1 ≤ y := hKsize1.trans hy_ge
    have hlogm : log (m : ℝ) ≤ 200000 * y := by
      have hly : log y ≤ y := by linarith [log_le_sub_one_of_pos hy_pos]
      rw [show log y = (0.000005 : ℝ) * log (m : ℝ) from log_rpow hm_pos _] at hly
      linarith
    have hstatic : P.staticCost ≤ |P.staticCost| * y :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
    have hyy : y * y = (m : ℝ) ^ (0.00001 : ℝ) := by
      dsimp only [y]
      rw [← rpow_add hm_pos]
      norm_num
    have hprice : (m : ℝ) ≤ P.price m := by
      unfold price
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
    calc
      P.staticCost + log (m : ℝ) ≤ (|P.staticCost| + 200000) * y := by linarith
      _ ≤ Ksize * y := mul_le_mul_of_nonneg_right (le_max_right ..) hy_pos.le
      _ ≤ y * y := mul_le_mul_of_nonneg_right hy_ge hy_pos.le
      _ = (m : ℝ) ^ (0.00001 : ℝ) := hyy
      _ ≤ P.price m ^ (0.00001 : ℝ) := rpow_le_rpow (by positivity) hprice (by norm_num)
  · unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    have hall : (P.B.b : ℝ) ^ 1200 * (m : ℝ) / (P.B.b : ℝ) ^ 600 = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
      field_simp
    rw [hall]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
  · unfold price
    have hm_ref : Kref ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    have hB12 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := one_le_pow₀ P.b_real_ge_one
    have hB12_rpow : ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := by
      simpa using rpow_le_rpow_of_exponent_le hB12 (show (0.99 : ℝ) ≤ 1 by norm_num)
    have hm01 : 2 * (P.B.b : ℝ) ^ 1200 ≤ (m : ℝ) ^ (0.01 : ℝ) := by
      have h1 : (Kref) ^ (0.01 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) :=
        rpow_le_rpow (by positivity) hm_ref (by norm_num)
      have h2 : (Kref) ^ (0.01 : ℝ) = 2 * (P.B.b : ℝ) ^ 1200 := by
        dsimp only [Kref]
        rw [← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    rw [mul_rpow (by positivity) (by positivity)]
    calc
      ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)
          ≤ (P.B.b : ℝ) ^ 1200 * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right hB12_rpow (by positivity)
      _ ≤ ((m : ℝ) ^ (0.01 : ℝ) / 2) * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) ^ (0.01 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)) / 2 := by ring
      _ = (m : ℝ) / 2 := by rw [← rpow_add hm_pos]; norm_num
  · unfold price
    rw [P.Aeq, Nat.cast_pow]
    have h2 : 2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) ^ 5000 := by
      calc
        2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2200 :=
          mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 2201 := by ring
        _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) ^ 1000 * ((P.B.b : ℝ) ^ 1200 * (m : ℝ)) =
        (P.B.b : ℝ) ^ 2200 * (m : ℝ) by ring]
lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩
end Config
open Probe Instructions Filter
private lemma le_pow_of_pos (b k : ℕ) (hb : 0 < b) (hk : 1 ≤ k) : b ≤ b ^ k := by
  simpa using Nat.pow_le_pow_right hb hk
theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by omega) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost, hcost, hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by
    have hb2_real : (2 : ℝ) ≤ (B.b : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 1 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
      exact h1.trans (h2.trans large)
    have hb2 : 2 ≤ B.b := by exact_mod_cast hb2_real
    exact hb2.trans (le_pow_of_pos B.b 5000 (NeZero.pos B.b) (by omega))
  obtain ⟨deck, works⟩ := hdeck hn hA
  let P : Config := ⟨B, v, large, S, κ, ha, pad, href, hs, A, rfl, hA, cost, hcost, deck, works, _, rfl⟩
  obtain ⟨_, ⟨C, hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

theorem OMA.solution : OMA.R_mo_281938_R2_H3_R1_H2_R1.H1 := by
  intro hTransfer
  have hWindows : OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
    @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep
  have hSupply : OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
    @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
      hWindows
  have hNoBraid : OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
    @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
      hTransfer
  have hNoApprox : OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
    @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
      hNoBraid
  have hNoColumn : OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
    @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
      hNoApprox
  have hNoLift : OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
    @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
      hNoColumn
  have hNoPacket : OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
    @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
      hSupply hNoLift
  exact hNoPacket
